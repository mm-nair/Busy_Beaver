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


def main():
    events = collect_extension_events(TABLE, 5000000)
    first_index = int(sys.argv[2])
    first_word, first_tail = split_event(events[first_index][1])
    print("start event", first_index, "time", events[first_index][0], "tail", first_tail, "blocks", blocks_of_ones(first_word))
    rank_of = {}
    word = first_word
    orbit = [word]
    rank_of[word] = 0
    for iteration in range(int(sys.argv[1])):
        outcome, steps, result = run_to_next_extension(TABLE, word + "1" * 13, 5000000)
        if outcome != "EXTENSION":
            print("stop", iteration, outcome)
            break
        word, tail = split_event(result)
        if tail != 16:
            print("orbit leaves regular form at increment", iteration + 1, "tail", tail, blocks_of_ones(word))
            break
        orbit.append(word)
        rank_of[word] = iteration + 1
    print("regular orbit length", len(orbit), "last blocks", blocks_of_ones(orbit[-1]))
    for index, (time, snapshot) in enumerate(events):
        word, tail = split_event(snapshot)
        if word in rank_of:
            print("event", index, "time", time, "tail", tail, "rank", rank_of[word], "expected 2^((tail-16)/3)-1:", 2 ** ((tail - first_tail) // 3) - 1)
        else:
            print("event", index, "time", time, "tail", tail, "word not in regular orbit", blocks_of_ones(word)[:6])


if __name__ == "__main__":
    main()
