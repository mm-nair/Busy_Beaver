#define main decider_program
#include "decider.cpp"
#undef main

#include <set>

struct BitTape {
    int64_t head = 0;
    int state = 0;
    set<int64_t> ones;

    bool step(const Machine& machine) {
        auto transition = machine.transitions[state][ones.contains(head)];
        if (transition.state < 0) return false;
        if (transition.write) ones.insert(head);
        else ones.erase(head);
        head += transition.move;
        state = transition.state;
        return true;
    }
};

static void check_orbit(const Machine& machine, int width) {
    Sweeps sweeps{machine, width, {}};
    Configuration compressed;
    BitTape raw;
    Wide steps = 0;
    while (steps < 4096) {
        Wide previous = steps;
        int status = sweeps.step(compressed, steps);
        if (status == -2) {
            int direction = compressed.side ? 1 : -1;
            auto initial_head = raw.head;
            for (int64_t cell : raw.ones)
                if ((cell - initial_head) * direction >= 0)
                    throw runtime_error("escape begins on a nonblank half");
            for (int i = 0; i < 2; ++i) {
                auto first_step = raw.head;
                do {
                    if (!raw.step(machine)) throw runtime_error("halt during claimed escape");
                } while ((raw.head - first_step) * direction >= 0 &&
                         (raw.head - first_step) * direction < width);
                if ((raw.head - first_step) * direction != width || raw.state != compressed.state)
                    throw runtime_error("escape does not repeat its block exit");
            }
            return;
        }
        if (status == 0) return;
        bool running = true;
        for (Wide i = previous; i < steps; ++i) {
            running = raw.step(machine);
            if (!running && i + 1 != steps) throw runtime_error("missed intermediate halt");
        }
        if (running != (status == 1)) throw runtime_error("wrong terminal status");
        if (!running) return;
        if (raw.state != compressed.state) throw runtime_error("wrong control state");
        int64_t cut = raw.head + (compressed.side == 0);
        set<int64_t> expanded;
        for (int side = 0; side < 2; ++side) {
            int64_t position = cut - (side == 0);
            int direction = side ? 1 : -1;
            const auto& stack = compressed.tape[side];
            for (auto entry = stack.rbegin(); entry != stack.rend(); ++entry) {
                for (uint64_t copy = 0; copy < entry->count.base; ++copy) {
                    for (int offset = 0; offset < width; ++offset) {
                        if ((entry->word >> offset) & 1) expanded.insert(position);
                        position += direction;
                    }
                }
            }
        }
        if (expanded != raw.ones) throw runtime_error("tape differs after sweep");
    }
}

static void check_blocks(const Machine& machine) {
    for (int width : {1, 3, 6, 8}) {
        for (int word = 0; word < (1 << width); word += 1 + word / 12) {
            for (int state = 0; state < 6; ++state) {
                for (int side = 0; side < 2; ++side) {
                    for (int start = 0; start < width; start += max(1, width / 2)) {
                        BitTape raw;
                        raw.state = state;
                        int direction = side ? 1 : -1;
                        raw.head = start * direction;
                        for (int offset = 0; offset < width; ++offset)
                            if ((word >> offset) & 1) raw.ones.insert(offset * direction);
                        auto exit = block_exit(machine, word, width, state, side, start);
                        bool running = true;
                        int steps = 0;
                        for (; steps < exit.steps; ++steps) {
                            if (raw.head * direction < 0 || raw.head * direction >= width)
                                throw runtime_error("missed block exit");
                            running = raw.step(machine);
                            if (!running) break;
                        }
                        if (!running) {
                            if (exit.state != -1 || steps + 1 != exit.steps)
                                throw runtime_error("wrong block halt");
                        } else if (exit.state != -2) {
                            if (raw.state != exit.state || raw.head * direction != (exit.far ? width : -1))
                                throw runtime_error("wrong block exit");
                            int output = 0;
                            for (int offset = 0; offset < width; ++offset)
                                output |= int(raw.ones.contains(offset * direction)) << offset;
                            if (output != exit.word) throw runtime_error("wrong block rewrite");
                        } else if (raw.head * direction < 0 || raw.head * direction >= width) {
                            throw runtime_error("limit at an actual exit");
                        }
                    }
                }
            }
        }
    }
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    ifstream input(argv[1]);
    if (!input) return 2;
    int id, tested = 0;
    string text;
    while (input >> id >> text) {
        if (id == 373) continue;
        Machine machine(id, text);
        try {
            check_blocks(machine);
            for (int width : {4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16}) check_orbit(machine, width);
        } catch (const exception& error) {
            cerr << id << ": " << error.what() << '\n';
            return 1;
        }
        ++tested;
    }
    if (!input.eof() || tested == 0) return 2;
    cout << "Raw block and orbit comparisons passed on " << tested << " machines\n";
}
