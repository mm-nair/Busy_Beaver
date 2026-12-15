import argparse
from collections import deque
from functools import cache
from itertools import product
from pathlib import Path
import re


def require(condition, message):
    if not condition:
        raise ValueError(message)


def machine_table(specification):
    require(re.fullmatch(r"(?:[01][LR][A-F]|---){2}(?:_(?:[01][LR][A-F]|---){2}){5}",
                         specification), "malformed machine")
    return tuple(tuple(group[offset:offset + 3] for offset in (0, 3))
                 for group in specification.split("_"))


def finite_block_runner(table):
    @cache
    def run(state, side, word, head=0):
        cells = list(word)
        seen = set()
        while 0 <= head < len(cells):
            configuration = state, head, tuple(cells)
            if configuration in seen:
                return "loop", len(seen)
            seen.add(configuration)
            opcode = table[state][int(cells[head])]
            if opcode == "---":
                return "halt", len(seen)
            cells[head] = opcode[0]
            head += 1 if (opcode[1] == "R") == bool(side) else -1
            state = ord(opcode[2]) - ord("A")
        return (state, head == len(cells), "".join(cells)), len(seen)
    return run


def read_stack(reader):
    number, *words = next(reader).split()
    require(int(number) == len(set(words)) == len(words) and words, "invalid token count")
    require(all(re.fullmatch(r"[01]{1,8}", word) for word in words), "invalid token")
    depth = max(map(len, words))
    for bits in product("01", repeat=depth):
        prefix = "".join(bits)
        require(sum(prefix.startswith(word) for word in words) == 1,
                "token code must partition all bit prefixes")
    size, blank = map(int, next(reader).split())
    require(0 <= blank < size, "invalid blank DFA state")
    transitions = [tuple(map(int, next(reader).split())) for _ in range(size)]
    require(all(len(row) == 2 and all(0 <= dest < size for dest in row)
                for row in transitions), "invalid DFA row")
    require(transitions[blank][0] == blank, "blank padding changes DFA state")
    return words, transitions, blank


def push(dfa, start, word):
    for bit in reversed(word):
        start = dfa[start][int(bit)]
    return start


def verify_tokens(table, reader, window=False):
    count = int(next(reader))
    stacks = [read_stack(reader), read_stack(reader)]
    positions = {tuple(map(int, next(reader).split())) for _ in range(count)}
    require(len(positions) == count, "duplicate abstract position")
    require((0, 1, stacks[0][2], stacks[1][2]) in positions, "missing initial position")
    run = finite_block_runner(table)
    inverse = []
    for words, dfa, _ in stacks:
        by_state = [[] for _ in dfa]
        for word, state in product(words, range(len(dfa))):
            by_state[push(dfa, state, word)].append((word, state))
        inverse.append(by_state)
    for state, side, left, right in positions:
        require(0 <= state < 6 and side in (0, 1), "invalid control")
        require(0 <= left < len(stacks[0][1]) and 0 <= right < len(stacks[1][1]),
                "invalid stack state")
        source = (left, right)
        if window:
            for (left_word, left_tail), (right_word, right_tail) in product(
                    inverse[0][left], inverse[1][right]):
                outcome, _ = run(state, 1, left_word[::-1] + right_word,
                                 len(left_word) - (side == 0))
                require(outcome != "halt", "reachable window halt")
                if outcome == "loop":
                    continue
                next_state, exit_right, output = outcome
                output_side = 0 if exit_right else 1
                tails = [left_tail, right_tail]
                tails[output_side] = push(stacks[output_side][1], tails[output_side],
                                          output[::-1] if exit_right else output)
                require((next_state, 1 - output_side, *tails) in positions,
                        "window position set is not closed")
            continue
        for word, tail in inverse[side][source[side]]:
            outcome, _ = run(state, side, word)
            require(outcome != "halt", "reachable abstract halt")
            if outcome == "loop":
                continue
            next_state, far, output = outcome
            destination = list(source)
            destination[side] = tail
            output_side = 1 - side if far else side
            destination[output_side] = push(stacks[output_side][1], destination[output_side],
                                            output[::-1] if far else output)
            require((next_state, 1 - output_side, *destination) in positions,
                    "abstract position set is not closed")
    return f"NON-HALT, {count} closed token positions"


def verify_pushdown(table, reader):
    exact_side, generator_budget = map(int, next(reader).split())
    require(exact_side in (0, 1) and generator_budget > 0, "invalid pushdown parameters")
    stacks = [read_stack(reader), read_stack(reader)]
    summarized_side = 1 - exact_side
    summarized_words, dfa, blank = stacks[summarized_side]
    exact_words = stacks[exact_side][0]
    require(len(stacks[exact_side][1]) == 1, "unexpected DFA on exact half")
    run = finite_block_runner(table)

    def control(state, side, summary):
        return (state, side, summary)

    bad = ("bad",)
    epsilon = ""
    rules = []
    for state, summary in product(range(6), range(len(dfa))):
        source = control(state, exact_side, summary)
        for word in exact_words:
            outcome, _ = run(state, exact_side, word)
            if outcome == "halt":
                target, written = bad, ""
            elif outcome == "loop":
                continue
            else:
                next_state, far, output = outcome
                target = (control(next_state, exact_side, push(dfa, summary, output[::-1]))
                          if far else control(next_state, summarized_side, summary))
                written = "" if far else output
            rules.append((source, word, target, written))
        for word in summarized_words:
            source = control(state, summarized_side, push(dfa, summary, word))
            outcome, _ = run(state, summarized_side, word)
            if outcome == "halt":
                target, written = bad, ""
            elif outcome == "loop":
                continue
            else:
                next_state, far, output = outcome
                target = (control(next_state, summarized_side, summary)
                          if far else control(next_state, exact_side, push(dfa, summary, output)))
                written = output[::-1] if far else ""
            rules.append((source, "", target, written))

    edges = {(bad, "0"): {bad}, (bad, "1"): {bad}}
    initial = control(0, 1, blank)

    while True:
        @cache
        def epsilon_reachable(vertex):
            seen = {vertex}
            pending = deque([vertex])
            while pending:
                for target in edges.get((pending.popleft(), epsilon), ()):
                    if target not in seen:
                        pending.append(target)
                        seen.add(target)
            return seen

        @cache
        def destinations(vertex, word):
            if not word:
                return epsilon_reachable(vertex)
            return {target for middle in epsilon_reachable(vertex)
                    for successor in edges.get((middle, word[0]), ())
                    for target in destinations(successor, word[1:])}

        reachable_on_zeros = {initial}
        pending = deque([initial])
        while pending:
            vertex = pending.popleft()
            require(bad not in epsilon_reachable(vertex), "pushdown predecessor accepts blank tape")
            for successor in destinations(vertex, "0"):
                if successor not in reachable_on_zeros:
                    reachable_on_zeros.add(successor)
                    pending.append(successor)

        additions = set()
        for source, consumed, target, written in rules:
            for destination in destinations(target, written):
                last = source
                for index, bit in enumerate(consumed[:-1], 1):
                    middle = (source, consumed[:index])
                    additions.add((last, bit, middle))
                    last = middle
                label = consumed[-1:] if consumed else epsilon
                if destination not in edges.get((last, label), ()):
                    additions.add((last, label, destination))
        if not additions:
            break
        before = sum(map(len, edges.values()))
        for source, label, target in additions:
            edges.setdefault((source, label), set()).add(target)
        after = sum(map(len, edges.values()))
        if after == before:
            break
        require(after <= max(500_000, 4 * generator_budget), "independent saturation budget exceeded")
    return f"NON-HALT, {sum(map(len, edges.values()))} backward-saturation edges"


class Tape:
    def __init__(self, width, run):
        self.width = width
        self.run = run
        self.state = 0
        self.side = 1
        self.halves = [[], []]
        self.steps = 0

    def event(self):
        active = self.halves[self.side]
        blank = "0" * self.width
        word, base, slope = active[-1] if active else (blank, 1, 0)
        outcome, steps = self.run(self.state, self.side, word)
        if outcome in ("halt", "loop"):
            self.steps += steps
            return outcome
        state, far, output = outcome
        if far and state == self.state:
            if not active:
                return "escape"
            active.pop()
        else:
            if active:
                if base == 1:
                    require(slope == 0, "parameter-dependent single-pop branch")
                    active.pop()
                else:
                    active[-1] = word, base - 1, slope
            base, slope = 1, 0
        destination = self.halves[1 - self.side if far else self.side]
        produced = output[::-1] if far else output
        if destination and destination[-1][0] == produced:
            _, previous_base, previous_slope = destination.pop()
            destination.append((produced, base + previous_base, slope + previous_slope))
        elif destination or produced != blank:
            destination.append((produced, base, slope))
        self.steps += steps * base
        self.state = state
        if not far:
            self.side = 1 - self.side
        return "continue"

    def advance(self, count):
        for _ in range(count):
            require(self.event() == "continue", "unexpected terminal event")

    def shape(self):
        return self.state, self.side, tuple(tuple(word for word, _, _ in half)
                                            for half in self.halves)


def verify_sweeps(table, reader):
    kind, width, entry, detail = next(reader).split()
    width, entry, detail = map(int, (width, entry, detail))
    require(1 <= width <= 16 and entry >= 0 and detail >= 0, "invalid sweep parameters")
    tape = Tape(width, finite_block_runner(table))
    tape.advance(entry)
    if kind in ("halt", "escape"):
        require(tape.event() == kind and tape.steps == detail, "terminal claim failed replay")
        if kind == "halt":
            return f"HALT, undefined transition on attempt {detail}"
        return f"NON-HALT, blank-tail escape after {detail} transitions"
    require(kind == "affine" and detail > 0, "invalid sweep certificate kind")
    shape = tape.shape()
    initial_halves = [half.copy() for half in tape.halves]
    tape.advance(detail)
    require(tape.shape() == shape, "affine cycle changes the tape shape")
    symbolic = []
    for initial_half, later_half in zip(initial_halves, tape.halves):
        half = []
        for (word, first, _), (_, later, _) in zip(initial_half, later_half):
            require(later >= first, "affine cycle has a negative starting slope")
            half.append((word, first, later - first))
        symbolic.append(half)
    tape.halves = [half.copy() for half in symbolic]
    tape.advance(detail)
    require(tape.shape() == shape, "symbolic replay changes the tape shape")
    multiplier = None
    for initial_half, final_half in zip(symbolic, tape.halves):
        for (_, start, slope), (_, end, final_slope) in zip(initial_half, final_half):
            require(end == start + slope, "symbolic replay has the wrong constant term")
            if not slope:
                require(final_slope == 0, "symbolic replay changes a constant run")
            else:
                scale, remainder = divmod(final_slope, slope)
                require(remainder == 0 and (multiplier is None or scale == multiplier),
                        "symbolic replay has no common integer multiplier")
                multiplier = scale
    return f"NON-HALT, {detail}-event affine return with map n → {(multiplier or 0)}n + 1"


def load_machines(path):
    machines = {}
    for line in path.read_text().splitlines():
        number, specification = line.split()
        number = int(number)
        require(number not in machines, f"duplicate machine {number}")
        machine_table(specification)
        machines[number] = specification
    return machines


def verify(path, machines):
    with path.open() as file:
        reader = iter(file)
        family, number, specification = next(reader).split()
        number = int(number)
        require(number != 373 and machines.get(number) == specification, "machine does not match input")
        table = machine_table(specification)
        if family in ("tokens", "window"):
            result = verify_tokens(table, reader, window=family == "window")
        elif family == "pushdown":
            result = verify_pushdown(table, reader)
        elif family == "sweeps":
            result = verify_sweeps(table, reader)
        else:
            raise ValueError("unknown certificate family")
        require(next(reader, None) is None, "trailing certificate data")
        return number, result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("input", type=Path)
    parser.add_argument("certificates", type=Path, nargs="*")
    args = parser.parse_args()
    machines = load_machines(args.input)
    for path in args.certificates:
        try:
            number, result = verify(path, machines)
        except (ValueError, IndexError, StopIteration) as error:
            parser.exit(1, f"{path}: rejected: {error}\n")
        print(f"{number}\t{result}\t{path}")
    print(f"Verified {len(args.certificates)} certificates")


if __name__ == "__main__":
    main()
