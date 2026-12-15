#include <algorithm>
#include <array>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using namespace std;

struct Transition {
    int write, move, state;
};

struct Machine {
    int id;
    string text;
    array<array<Transition, 2>, 6> transitions;

    Machine(int id, const string& text) : id(id), text(text) {
        if (text.size() != 41) throw runtime_error("invalid machine length");
        for (int state = 0; state < 6; ++state) {
            if (state != 5 && text[state * 7 + 6] != '_')
                throw runtime_error("invalid state separator");
            for (int bit = 0; bit < 2; ++bit) {
                string op = text.substr(state * 7 + bit * 3, 3);
                if (op == "---") transitions[state][bit] = {0, 0, -1};
                else {
                    if ((op[0] != '0' && op[0] != '1') ||
                        (op[1] != 'L' && op[1] != 'R') || op[2] < 'A' || op[2] > 'F')
                        throw runtime_error("invalid transition");
                    transitions[state][bit] = {op[0] - '0', op[1] == 'L' ? -1 : 1, op[2] - 'A'};
                }
            }
        }
    }
};

struct BlockExit {
    int state, word, steps;
    bool far;
};

static int reversed_word(int word, int width) {
    int reverse = 0;
    while (width--) {
        reverse = (reverse << 1) | (word & 1);
        word >>= 1;
    }
    return reverse;
}

static BlockExit block_exit(const Machine& machine, int word, int width, int state, int side, int head = 0) {
    int steps = 0;
    for (; steps < 2048; ++steps) {
        auto op = machine.transitions[state][(word >> head) & 1];
        if (op.state < 0) return {-1, word, steps + 1, false};
        word = (word & ~(1 << head)) | (op.write << head);
        state = op.state;
        head += side ? op.move : -op.move;
        if (head < 0 || head == width) return {state, word, steps + 1, head == width};
    }
    return {-2, word, steps, false};
}

struct Counts {
    uint64_t base, slope;
    bool operator==(const Counts&) const = default;
};

struct Run {
    int word;
    Counts count;
    bool operator==(const Run&) const = default;
};

struct Configuration {
    int state = 0, side = 1;
    array<vector<Run>, 2> tape;
    bool operator==(const Configuration&) const = default;
};

using Wide = __uint128_t;

static string decimal(Wide value) {
    string digits;
    do {
        digits += char('0' + value % 10);
        value /= 10;
    } while (value);
    reverse(digits.begin(), digits.end());
    return digits;
}

struct Sweeps {
    const Machine& machine;
    int width;
    unordered_map<int, BlockExit> cache;

    int step(Configuration& configuration, Wide& raw_steps) {
        auto& source = configuration.tape[configuration.side];
        int word = source.empty() ? 0 : source.back().word;
        int key = (word * 6 + configuration.state) * 2 + configuration.side;
        auto entry = cache.find(key);
        if (entry == cache.end()) {
            entry = cache.emplace(key, block_exit(machine, word, width, configuration.state,
                                                  configuration.side)).first;
        }
        auto result = entry->second;
        if (result.state < 0) {
            raw_steps += result.steps;
            return result.state == -1 ? -1 : 0;
        }
        bool sweep = result.far && result.state == configuration.state;
        Counts count{1, 0};
        if (source.empty()) {
            if (sweep) return -2;
        } else if (sweep || source.back().count == count) {
            count = source.back().count;
            source.pop_back();
        } else {
            if (source.back().count.base <= 1) return 0;
            --source.back().count.base;
        }

        raw_steps += Wide(count.base) * result.steps;
        int destination_side = result.far ? 1 - configuration.side : configuration.side;
        auto& destination = configuration.tape[destination_side];
        int output = result.far ? reversed_word(result.word, width) : result.word;
        if (!destination.empty() && destination.back().word == output) {
            auto& size = destination.back().count;
            if (size.base > UINT64_MAX - count.base || size.slope > UINT64_MAX - count.slope)
                return 0;
            size.base += count.base;
            size.slope += count.slope;
        } else if (output || !destination.empty()) {
            destination.push_back({output, count});
        }
        configuration.state = result.state;
        configuration.side = 1 - destination_side;
        return 1;
    }
};

static uint64_t shape_key(const Configuration& configuration) {
    uint64_t key = configuration.state * 2 + configuration.side + 1;
    for (const auto& stack : configuration.tape) {
        for (const auto& run : stack) key = (key ^ uint64_t(run.word + 1)) * 1099511628211ULL;
        key = (key ^ 65537) * 1099511628211ULL;
    }
    return key;
}

static bool affine_candidate(Configuration& earlier, const Configuration& later) {
    if (earlier.state != later.state || earlier.side != later.side) return false;
    for (int side = 0; side < 2; ++side) {
        if (earlier.tape[side].size() != later.tape[side].size()) return false;
        for (size_t i = 0; i < earlier.tape[side].size(); ++i) {
            auto& first = earlier.tape[side][i];
            const auto& last = later.tape[side][i];
            if (first.word != last.word || first.count.base > last.count.base) return false;
            first.count.slope = last.count.base - first.count.base;
        }
    }
    return true;
}

static void save(const string& output, const string& family, const Machine& machine,
                 const string& body) {
    ofstream file(output + "/" + to_string(machine.id) + "." + family + ".cert");
    if (!file) throw runtime_error("cannot write certificate");
    file << family << ' ' << machine.id << ' ' << machine.text << '\n' << body;
    if (!file) throw runtime_error("certificate write failed");
}

static bool affine_return(const Configuration& expected, const Configuration& result) {
    if (expected.state != result.state || expected.side != result.side) return false;
    bool known_multiplier = false;
    uint64_t multiplier = 0;
    for (int side = 0; side < 2; ++side) {
        if (expected.tape[side].size() != result.tape[side].size()) return false;
        for (size_t i = 0; i < expected.tape[side].size(); ++i) {
            const auto& first = expected.tape[side][i];
            const auto& last = result.tape[side][i];
            if (first.word != last.word || first.count.base != last.count.base) return false;
            if (first.count.slope == 0) {
                if (last.count.slope != 0) return false;
            } else {
                uint64_t scale = last.count.slope / first.count.slope;
                if (last.count.slope % first.count.slope || (known_multiplier && scale != multiplier))
                    return false;
                multiplier = scale;
                known_multiplier = true;
            }
        }
    }
    return true;
}

static bool search_sweeps(const Machine& machine, int width, uint64_t budget, const string& output, bool history) {
    Sweeps engine{machine, width, {}};
    Configuration configuration;
    struct Anchor { uint64_t event; Configuration configuration; };
    array<unordered_map<uint64_t, Anchor>, 3> anchors;
    Wide raw_steps = 0;
    size_t peak_runs = 0;
    uint64_t event = 0, affine_attempts = 0, symbolic_events = 0;
    string result = "budget";
    for (; event < budget; ++event) {
        size_t runs = configuration.tape[0].size() + configuration.tape[1].size();
        peak_runs = max(peak_runs, runs);
        if (runs > 1000000) {
            result = "run-limit";
            break;
        }
        if (runs <= (history ? 32 : 16)) {
            uint64_t key = shape_key(configuration);
            int levels = history ? 3 : 1;
            for (int level = 0; level < levels; ++level) {
                auto& snapshots = anchors[level];
                auto entry = snapshots.find(key);
                uint64_t period = entry == snapshots.end() ? 0 : event - entry->second.event;
                uint64_t max_period = 2048ULL << (level * 3);
                if (period > 0 && period <= max_period && symbolic_events < budget) {
                    auto symbolic = entry->second.configuration;
                    if (affine_candidate(symbolic, configuration)) {
                        ++affine_attempts;
                        auto expected = symbolic;
                        for (auto& stack : expected.tape)
                            for (auto& run : stack) run.count.base += run.count.slope;
                        Wide ignored = 0;
                        uint64_t offset = 0;
                        while (offset < period && engine.step(symbolic, ignored) == 1) ++offset;
                        symbolic_events += offset + 1;
                        if (offset == period && affine_return(expected, symbolic)) {
                            save(output, "sweeps", machine, "affine " + to_string(width) + " " +
                                 to_string(entry->second.event) + " " + to_string(period) + "\n");
                            result = "candidate-affine";
                            break;
                        }
                    }
                }
                uint64_t interval = level == 0 ? 0 : max_period / 8;
                if (entry == snapshots.end() || period >= interval) {
                    if (snapshots.size() == 16384) snapshots.clear();
                    snapshots.insert_or_assign(key, Anchor{event, configuration});
                }
            }
        }
        if (result == "candidate-affine") break;
        int step_result = engine.step(configuration, raw_steps);
        if (step_result == -1 || step_result == -2) {
            result = step_result == -1 ? "candidate-halt" : "candidate-escape";
            save(output, "sweeps", machine, result.substr(10) + " " + to_string(width) +
                " " + to_string(event) + " " + decimal(raw_steps) + "\n");
            break;
        }
        if (step_result == 0) {
            result = "block-or-count-limit";
            break;
        }
    }
    cout << "B\t" << machine.id << '\t' << width << '\t' << result << '\t' << event << '\t'
         << decimal(raw_steps) << '\t' << peak_runs << '\t' << affine_attempts << '\t'
         << symbolic_events << '\n';
    return result.starts_with("candidate");
}

struct OrbitPrefixes {
    int depth;
    array<vector<uint64_t>, 2> frequencies;
    array<array<bool, 256>, 2> factors{};

    explicit OrbitPrefixes(int depth) : depth(depth) {
        for (auto& counts : frequencies) counts.resize(2 << depth);
    }
};

static OrbitPrefixes sample_orbit(const Machine& machine, int depth, int steps) {
    OrbitPrefixes samples(depth);
    vector<uint8_t> tape(2 * (steps + 100) + 3);
    int state = 0;
    int head = steps + 101;
    for (int step = 0; step < steps; ++step) {
        if (step % 251 == 0) {
            for (int side = 0; side < 2; ++side) {
                int factor = 0;
                for (int offset = 95; offset >= 0; --offset) {
                    int cell = tape[side ? head + offset : head - 1 - offset];
                    factor = ((factor << 1) | cell) & 255;
                    if (offset <= 88) samples.factors[side][factor] = true;
                }
            }
        }
        if (step % 31 == 0) {
            for (int side = 0; side < 2; ++side) {
                int prefix = 1;
                for (int offset = 0; offset < depth; ++offset) {
                    prefix = (prefix << 1) | tape[side ? head + offset : head - 1 - offset];
                    ++samples.frequencies[side][prefix];
                }
            }
        }
        auto transition = machine.transitions[state][tape[head]];
        if (transition.state < 0) break;
        tape[head] = transition.write;
        state = transition.state;
        head += transition.move;
    }
    return samples;
}

static vector<string> prefix_code(const vector<uint64_t>& frequency, int leaves) {
    vector<string> words{"0", "1"};
    vector<int> prefixes{2, 3};
    while (int(words.size()) < leaves) {
        size_t best = words.size();
        uint64_t best_score = 0;
        for (size_t i = 0; i < words.size(); ++i) {
            int child = prefixes[i] * 2;
            if (words[i].size() >= 8 || size_t(child + 1) >= frequency.size()) continue;
            uint64_t score = frequency[child] + frequency[child + 1];
            score = 2 * min(frequency[child], frequency[child + 1]) + score / 8;
            if (score > best_score) {
                best_score = score;
                best = i;
            }
        }
        if (best == words.size()) break;
        int child = prefixes[best] * 2;
        string word = words[best];
        words[best] += '0';
        prefixes[best] = child;
        words.push_back(word + '1');
        prefixes.push_back(child + 1);
    }
    return words;
}

struct StackDfa {
    struct Node {
        array<int, 2> next{-1, -1};
        int suffix = 0;
    };

    vector<Node> nodes{Node{}};
    int blank = 0;

    void insert(int prefix) {
        int node = 0;
        while (prefix > 1) {
            int bit = prefix & 1;
            if (nodes[node].next[bit] < 0) {
                nodes[node].next[bit] = nodes.size();
                nodes.push_back(Node{});
            }
            node = nodes[node].next[bit];
            prefix >>= 1;
        }
    }

    void complete() {
        deque<int> pending;
        for (int bit = 0; bit < 2; ++bit) {
            int& child = nodes[0].next[bit];
            if (child < 0) child = 0;
            else pending.push_back(child);
        }
        while (!pending.empty()) {
            int current = pending.front();
            pending.pop_front();
            for (int bit = 0; bit < 2; ++bit) {
                int suffix = nodes[nodes[current].suffix].next[bit];
                int& child = nodes[current].next[bit];
                if (child < 0) child = suffix;
                else {
                    nodes[child].suffix = suffix;
                    pending.push_back(child);
                }
            }
        }
        while (nodes[blank].next[0] != blank) blank = nodes[blank].next[0];
    }

    void guard_factors(const array<bool, 256>& factors, int factor_width) {
        int first = 1 << factor_width;
        vector<bool> observed(first);
        observed[0] = true;
        for (int factor = 0; factor < 256; ++factor)
            if (factors[factor]) observed[factor & (first - 1)] = true;

        vector<Node> previous = move(nodes);
        nodes.assign(previous.size() * (first / 2) + 1, Node{});
        int sink = nodes.size() - 1;
        nodes[sink].next = {sink, sink};
        blank *= first / 2;
        for (size_t state = 0; state < previous.size(); ++state) {
            for (int suffix = 0; suffix < first / 2; ++suffix) {
                for (int bit = 0; bit < 2; ++bit) {
                    int factor = suffix * 2 + bit;
                    nodes[state * (first / 2) + suffix].next[bit] = observed[factor] ?
                        previous[state].next[bit] * (first / 2) + (factor & (first / 2 - 1)) : sink;
                }
            }
        }
        trim();
    }

    void count_ones(int modulus) {
        vector<Node> previous = move(nodes);
        nodes.assign(previous.size() * modulus, Node{});
        for (size_t state = 0; state < previous.size(); ++state)
            for (int count = 0; count < modulus; ++count)
                for (int bit = 0; bit < 2; ++bit)
                    nodes[state * modulus + count].next[bit] =
                        previous[state].next[bit] * modulus + (count + bit) % modulus;
        blank *= modulus;
    }

    void trim() {
        vector<int> index(nodes.size(), -1);
        vector<int> reach{blank};
        index[blank] = 0;
        for (size_t i = 0; i < reach.size(); ++i)
            for (int next : nodes[reach[i]].next)
                if (index[next] < 0) {
                    index[next] = reach.size();
                    reach.push_back(next);
                }
        vector<Node> trimmed;
        for (int state : reach)
            trimmed.push_back({{index[nodes[state].next[0]], index[nodes[state].next[1]]}, 0});
        nodes = move(trimmed);
        blank = 0;
    }

    int push(int state, int word, int width) const {
        for (int shift = width - 1; shift >= 0; --shift)
            state = nodes[state].next[(word >> shift) & 1];
        return state;
    }
};

struct Token {
    int word, width;
    vector<vector<int>> predecessors;
};

struct PushdownEdge {
    int source, label, target;
};

struct PushdownGraph {
    struct Vertex {
        array<vector<int>, 3> outgoing;
        vector<int> epsilon_predecessors;
    };

    vector<Vertex> vertices;
    unordered_set<uint64_t> known_edges;
    vector<PushdownEdge> pending;

    void add(int source, int label, int target) {
        uint64_t key = (uint64_t(source) << 32) | (uint64_t(target) << 2) | label;
        if (!known_edges.insert(key).second) return;
        vertices[source].outgoing[label].push_back(target);
        if (label == 2) vertices[target].epsilon_predecessors.push_back(source);
        pending.push_back({source, label, target});
    }

    void propagate(PushdownEdge edge) {
        if (edge.label == 2) {
            for (int label = 0; label < 2; ++label) {
                size_t count = vertices[edge.target].outgoing[label].size();
                for (size_t index = 0; index < count; ++index)
                    add(edge.source, label, vertices[edge.target].outgoing[label][index]);
            }
        } else {
            for (int predecessor : vertices[edge.source].epsilon_predecessors)
                add(predecessor, edge.label, edge.target);
        }
    }
};

static bool search_pushdown(const Machine& machine, const StackDfa& summary,
                            const vector<Token>& summarized_tokens, const vector<Token>& exact_tokens,
                            int exact_side, size_t budget, int depth, int contexts,
                            const string& output, int feature) {
    int summarized_side = 1 - exact_side;
    int summaries = summary.nodes.size();
    int control_count = summaries * 12;
    int blank_tail = control_count;
    PushdownGraph graph;
    graph.vertices.resize(control_count + 1);
    vector<pair<int, int>> read_stages(control_count + 1, {-1, 0});
    unordered_map<uint64_t, int> read_nodes, write_nodes;
    array<array<BlockExit, 6>, 512> exact_exits{};
    array<bool, 512> exact_leaf{};
    for (const auto& token : exact_tokens) {
        int prefix = (1 << token.width) | reversed_word(token.word, token.width);
        exact_leaf[prefix] = true;
        for (int state = 0; state < 6; ++state)
            exact_exits[prefix][state] = block_exit(machine, token.word, token.width, state, exact_side);
    }
    vector<array<BlockExit, 6>> summarized_exits;
    for (const auto& token : summarized_tokens) {
        array<BlockExit, 6> exits;
        for (int state = 0; state < 6; ++state)
            exits[state] = block_exit(machine, token.word, token.width, state, summarized_side);
        summarized_exits.push_back(exits);
    }

    auto control = [&](int state, int side, int stack) {
        return (state * 2 + side) * summaries + stack;
    };
    auto stage_node = [&](unordered_map<uint64_t, int>& nodes, int control, int prefix) {
        uint64_t key = uint64_t(control) * 512 + prefix;
        auto [entry, inserted] = nodes.try_emplace(key, graph.vertices.size());
        if (inserted) {
            graph.vertices.emplace_back();
            read_stages.emplace_back(-1, 0);
        }
        return entry->second;
    };
    auto prepend = [&](int successor, int word, int width, int tail) {
        int node = successor;
        int prefix = 1;
        for (int offset = 0; offset < width; ++offset) {
            int bit = word >> offset & 1;
            prefix = (prefix << 1) | bit;
            int next = stage_node(write_nodes, successor, prefix);
            graph.add(node, bit, next);
            node = next;
        }
        graph.add(node, 2, tail);
    };
    graph.add(control(0, 1, summary.blank), 2, blank_tail);
    graph.add(blank_tail, 0, blank_tail);
    vector<bool> processed_left(control_count);
    string outcome = "candidate-closed";
    size_t explored = 0;
    while (!graph.pending.empty()) {
        if (graph.known_edges.size() > budget) {
            outcome = "edge-limit";
            break;
        }
        auto edge = graph.pending.back();
        graph.pending.pop_back();
        ++explored;
        graph.propagate(edge);
        if (edge.label == 2 || edge.source == blank_tail) continue;
        int source = edge.source, prefix = 1;
        if (source >= control_count) {
            tie(source, prefix) = read_stages[edge.source];
            if (source < 0) continue;
        }
        int state = source / (2 * summaries);
        int side = source / summaries % 2;
        int summarized_state = source % summaries;
        if (side == exact_side) {
            prefix = (prefix << 1) | edge.label;
            if (!exact_leaf[prefix]) {
                int stage = stage_node(read_nodes, source, prefix);
                read_stages[stage] = {source, prefix};
                graph.add(stage, 2, edge.target);
                continue;
            }
            auto exit = exact_exits[prefix][state];
            if (exit.state < 0) {
                outcome = exit.state == -1 ? "abstract-halt" : "block-limit";
                break;
            }
            int width = 0;
            for (int remaining = prefix; remaining > 1; remaining >>= 1) ++width;
            if (exit.far) {
                int written = reversed_word(exit.word, width);
                int next_summary = summary.push(summarized_state, written, width);
                prepend(control(exit.state, exact_side, next_summary), 0, 0, edge.target);
            } else {
                prepend(control(exit.state, summarized_side, summarized_state),
                        exit.word, width, edge.target);
            }
        } else if (!processed_left[source]) {
            processed_left[source] = true;
            for (size_t index = 0; index < summarized_tokens.size(); ++index) {
                const auto& token = summarized_tokens[index];
                const auto& predecessors = token.predecessors[summarized_state];
                if (predecessors.empty()) continue;
                auto exit = summarized_exits[index][state];
                if (exit.state < 0) {
                    outcome = exit.state == -1 ? "abstract-halt" : "block-limit";
                    break;
                }
                for (int predecessor : predecessors) {
                    if (exit.far) {
                        prepend(control(exit.state, summarized_side, predecessor),
                                reversed_word(exit.word, token.width), token.width, source);
                    } else {
                        int next_summary = summary.push(predecessor, exit.word, token.width);
                        prepend(control(exit.state, exact_side, next_summary), 0, 0, source);
                    }
                }
            }
            if (outcome != "candidate-closed") break;
        }
    }
    if (outcome == "candidate-closed") {
        string body = to_string(exact_side) + " " + to_string(budget) + "\n";
        for (int side = 0; side < 2; ++side) {
            const auto& tokens = side == exact_side ? exact_tokens : summarized_tokens;
            body += to_string(tokens.size());
            for (const auto& token : tokens) {
                body += " ";
                for (int i = 0; i < token.width; ++i) body += char('0' + (token.word >> i & 1));
            }
            body += "\n";
            if (side == exact_side) body += "1 0\n0 0\n";
            else {
                body += to_string(summaries) + " " + to_string(summary.blank) + "\n";
                for (const auto& node : summary.nodes)
                    body += to_string(node.next[0]) + " " + to_string(node.next[1]) + "\n";
            }
        }
        save(output, "pushdown", machine, body);
    }
    cout << "P\t" << machine.id << '\t' << depth << '/' << contexts << '/' << exact_side << '/' << feature
         << '\t' << outcome << '\t' << explored << '\t' << graph.known_edges.size()
         << '\t' << graph.vertices.size() << '\t' << summaries << '\n';
    return outcome == "candidate-closed";
}

static bool search_tokens(const Machine& machine, const OrbitPrefixes& samples, int depth,
                          int contexts, int leaves, size_t budget, const string& output, bool pushdown, int feature, bool window) {
    array<StackDfa, 2> stacks;
    array<vector<Token>, 2> tokens;
    array<vector<string>, 2> codes;
    for (int side = 0; side < 2; ++side) {
        const auto& frequencies = samples.frequencies[side];
        vector<int> prefixes(1 << depth);
        iota(prefixes.begin(), prefixes.end(), 1 << depth);
        sort(prefixes.begin(), prefixes.end(), [&](int first, int second) {
            return frequencies[first] != frequencies[second] ?
                frequencies[first] > frequencies[second] : first < second;
        });
        stacks[side].insert(1 << depth);
        for (int i = 0; i < min(contexts, int(prefixes.size())); ++i)
            if (frequencies[prefixes[i]]) stacks[side].insert(prefixes[i]);
        stacks[side].complete();
        if (feature > 0) stacks[side].guard_factors(samples.factors[side], feature);
        if (feature < 0) stacks[side].count_ones(-feature);

        codes[side] = prefix_code(frequencies, leaves);
        for (const auto& bits : codes[side]) {
            int word = 0;
            for (size_t i = 0; i < bits.size(); ++i) word |= (bits[i] - '0') << i;
            Token token{word, int(bits.size()), vector<vector<int>>(stacks[side].nodes.size())};
            for (int predecessor = 0; predecessor < int(stacks[side].nodes.size()); ++predecessor)
                token.predecessors[stacks[side].push(predecessor, token.word, token.width)].push_back(predecessor);
            tokens[side].push_back(move(token));
        }
    }

    if (pushdown) {
        for (int exact_side = 0; exact_side < 2; ++exact_side)
            if (search_pushdown(machine, stacks[1 - exact_side], tokens[1 - exact_side],
                                tokens[exact_side], exact_side, budget, depth, contexts, output, feature)) return true;
        return false;
    }

    struct Position { int state, side; array<int, 2> stack; };
    vector<Position> positions;
    unordered_set<uint64_t> seen;
    auto discover = [&](const Position& position) {
        uint64_t key = (position.state * 2 + position.side);
        for (int side = 0; side < 2; ++side)
            key = key * stacks[side].nodes.size() + position.stack[side];
        if (seen.insert(key).second) positions.push_back(position);
    };

    discover({0, 1, {stacks[0].blank, stacks[1].blank}});
    string result = "candidate-closed";
    size_t explored = 0;
    uint64_t edges = 0;
    array<vector<array<BlockExit, 6>>, 2> exits;
    for (int side = 0; side < 2; ++side) {
        for (const auto& token : tokens[side]) {
            array<BlockExit, 6> table;
            for (int state = 0; state < 6; ++state)
                table[state] = block_exit(machine, token.word, token.width, state, side);
            exits[side].push_back(table);
        }
    }
    vector<BlockExit> window_exits;
    if (window) {
        for (const auto& left : tokens[0]) {
            for (const auto& right : tokens[1]) {
                int word = reversed_word(left.word, left.width) | (right.word << left.width);
                for (int state = 0; state < 6; ++state)
                    for (int side = 0; side < 2; ++side)
                        window_exits.push_back(block_exit(machine, word, left.width + right.width,
                                                          state, 1, left.width - (side == 0)));
            }
        }
    }
    for (; explored < positions.size(); ++explored) {
        auto position = positions[explored];
        if (window) {
            for (size_t left_index = 0; left_index < tokens[0].size(); ++left_index) {
                const auto& left = tokens[0][left_index];
                const auto& left_predecessors = left.predecessors[position.stack[0]];
                if (left_predecessors.empty()) continue;
                for (size_t right_index = 0; right_index < tokens[1].size(); ++right_index) {
                    const auto& right = tokens[1][right_index];
                    const auto& right_predecessors = right.predecessors[position.stack[1]];
                    if (right_predecessors.empty()) continue;
                    auto exit = window_exits[((left_index * tokens[1].size() + right_index) * 6 +
                                             position.state) * 2 + position.side];
                    if (exit.state < 0) {
                        result = exit.state == -1 ? "abstract-halt" : "block-limit";
                        break;
                    }
                    int width = left.width + right.width;
                    int output_side = exit.far ? 0 : 1;
                    int word = exit.far ? reversed_word(exit.word, width) : exit.word;
                    edges += left_predecessors.size() * right_predecessors.size();
                    if (edges > 100 * budget) {
                        result = "edge-limit";
                        break;
                    }
                    for (int left_state : left_predecessors) {
                        for (int right_state : right_predecessors) {
                            Position successor{exit.state, 1 - output_side, {left_state, right_state}};
                            successor.stack[output_side] = stacks[output_side].push(
                                successor.stack[output_side], word, width);
                            discover(successor);
                        }
                    }
                    if (positions.size() > budget) {
                        result = "position-limit";
                        break;
                    }
                }
                if (result != "candidate-closed") break;
            }
            if (result != "candidate-closed") break;
            continue;
        }
        int side = position.side;
        for (size_t index = 0; index < tokens[side].size(); ++index) {
            const auto& token = tokens[side][index];
            const auto& predecessors = token.predecessors[position.stack[side]];
            if (predecessors.empty()) continue;
            auto exit = exits[side][index][position.state];
            if (exit.state < 0) {
                result = exit.state == -1 ? "abstract-halt" : "block-limit";
                break;
            }
            edges += predecessors.size();
            for (int predecessor : predecessors) {
                auto successor = position;
                successor.state = exit.state;
                successor.stack[side] = predecessor;
                int output_side = exit.far ? 1 - side : side;
                successor.side = 1 - output_side;
                int word = exit.far ? reversed_word(exit.word, token.width) : exit.word;
                successor.stack[output_side] = stacks[output_side].push(
                    successor.stack[output_side], word, token.width);
                discover(successor);
                if (positions.size() > budget) {
                    result = "position-limit";
                    break;
                }
            }
            if (result != "candidate-closed") break;
        }
        if (result != "candidate-closed") break;
    }

    if (result == "candidate-closed") {
        string body = to_string(positions.size()) + "\n";
        for (int side = 0; side < 2; ++side) {
            body += to_string(codes[side].size());
            for (const auto& token : codes[side]) body += " " + token;
            body += "\n" + to_string(stacks[side].nodes.size()) + " " +
                to_string(stacks[side].blank) + "\n";
            for (const auto& node : stacks[side].nodes)
                body += to_string(node.next[0]) + " " + to_string(node.next[1]) + "\n";
        }
        for (const auto& position : positions) {
            body += to_string(position.state) + " " + to_string(position.side) + " " +
                to_string(position.stack[0]) + " " + to_string(position.stack[1]) + "\n";
        }
        save(output, window ? "window" : "tokens", machine, body);
    }
    cout << (window ? "W" : "A") << '\t' << machine.id << '\t' << depth << '/' << contexts << '/' << leaves << '/' << feature << '\t'
         << result << '\t' << explored << '\t' << positions.size() << '\t'
         << edges << '\t' << stacks[0].nodes.size() << '\t' << stacks[1].nodes.size() << '\n';
    return result == "candidate-closed";
}

int main(int argc, char** argv) {
    try {
        if (argc != 9) throw runtime_error(
            "usage: decider A|B|P|W input output shard shards sweep-events context-budget profile");
        string family = argv[1], output = argv[3], profile = argv[8];
        int single_width = 0;
        if (family == "B" && profile.starts_with("width-")) {
            string width_text = profile.substr(6);
            single_width = stoi(width_text);
            if (single_width < 1 || single_width > 16 || width_text != to_string(single_width))
                throw runtime_error("invalid sweep width");
        } else if ((family != "A" && family != "B" && family != "P" && family != "W") ||
                   (profile != "base" && profile != "deep" &&
                    !(family == "B" ? profile == "history" : profile == "features"))) {
            throw runtime_error("invalid family or profile");
        }
        int shard = stoi(argv[4]), shards = stoi(argv[5]);
        if (shards < 1 || shard < 0 || shard >= shards) throw runtime_error("invalid shard");
        uint64_t sweep_events = stoull(argv[6]), context_budget = stoull(argv[7]);
        ifstream input(argv[2]);
        if (!input) throw runtime_error("cannot open input");
        int id;
        int row = 0;
        string specification;
        unordered_set<int> ids;
        while (input >> id) {
            if (!(input >> specification) || !ids.insert(id).second)
                throw runtime_error("invalid input row");
            if (row++ % shards != shard || id == 373) continue;
            Machine machine(id, specification);
            if (family != "B") {
                auto samples = sample_orbit(machine, profile == "base" ? 11 : 15,
                                           profile == "base" ? 120000 : 500000);
                vector<array<int, 3>> settings = profile == "base" ?
                    vector<array<int, 3>>{{6, 32, 8}, {8, 64, 12}, {11, 128, 16}} :
                    vector<array<int, 3>>{{9, 256, 10}, {12, 512, 16}, {15, 1024, 24}};
                if (profile == "features") {
                    for (int feature : {6, 8, -2, -3})
                        if (search_tokens(machine, samples, 7, 48, 12, context_budget,
                                          output, family == "P", feature, family == "W")) break;
                } else {
                    for (auto [depth, contexts, leaves] : settings)
                        if (search_tokens(machine, samples, depth, contexts, leaves, context_budget,
                                          output, family == "P", 0, family == "W")) break;
                }
            } else {
                auto widths = profile == "base" ? vector<int>{4, 6, 9, 12} :
                                                vector<int>{5, 7, 8, 10, 11, 13, 16};
                if (single_width) widths = {single_width};
                for (int width : widths)
                    if (search_sweeps(machine, width, sweep_events, output, profile == "history")) break;
            }
            cout.flush();
        }
        if (!input.eof()) throw runtime_error("invalid input");
    } catch (const exception& error) {
        cerr << error.what() << '\n';
        return 1;
    }
    return 0;
}
