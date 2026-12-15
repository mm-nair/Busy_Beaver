import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from counter_rounds import (
    TABLE,
    blocks_of_ones,
    collect_extension_events,
    run_to_next_extension,
    trailing_ones,
)


def split_event(snapshot):
    tail = trailing_ones(snapshot)
    return snapshot[: len(snapshot) - tail], tail


def increment(word, tail_length):
    outcome, steps, result = run_to_next_extension(TABLE, word + "1" * tail_length, 5000000)
    if outcome != "EXTENSION":
        return None
    new_word, new_tail = split_event(result)
    return new_word, new_tail, steps


def main():
    events = collect_extension_events(TABLE, 400000)
    start_word, _ = split_event(events[20][1])
    iterations = int(sys.argv[1])
    word = start_word
    previous_blocks = None
    width = sum(block + 1 for block in blocks_of_ones(word))
    violations = []
    history = []
    for iteration in range(iterations):
        step = increment(word, 13)
        if step is None:
            violations.append((iteration, "no-extension"))
            break
        word, tail, steps = step
        blocks = blocks_of_ones(word)
        history.append(word)
        if tail != 16:
            violations.append((iteration, "tail", tail))
        if previous_blocks is not None and not blocks > previous_blocks:
            violations.append((iteration, "not-lexicographically-increasing", previous_blocks, blocks))
        if any(block % 2 == 0 for block in blocks[1:]):
            violations.append((iteration, "even-block", blocks))
        if blocks[-2:] != [5, 1]:
            violations.append((iteration, "suffix", blocks))
        if sum(block + 1 for block in blocks) != width:
            violations.append((iteration, "width", sum(block + 1 for block in blocks)))
        previous_blocks = blocks
    print("iterations", len(history), "violations", len(violations))
    for violation in violations[:5]:
        print(violation)
    print("last blocks", blocks_of_ones(history[-1]) if history else None)
    for j in range(0, 7):
        direct = increment(start_word, 13 + 3 * j)
        iterated = start_word
        for _ in range(2 ** j):
            iterated = increment(iterated, 13)[0]
        print("j", j, "round steps", direct[2], "equals 2^j increments", direct[0] == iterated)


if __name__ == "__main__":
    main()
