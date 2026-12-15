import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tm import parse

TABLE = "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---"
EXTENSION_STATE = 3


def blocks_of_ones(tape_string):
    return [len(list(group)) for symbol, group in itertools.groupby(tape_string) if symbol == "1"]


def trailing_ones(tape_string):
    return len(tape_string) - len(tape_string.rstrip("1"))


def tape_string_of(tape):
    low = min(tape)
    high = max(tape)
    return "".join(str(tape.get(index, 0)) for index in range(low, high + 1))


def collect_extension_events(table, step_limit):
    transitions = parse(table)
    tape = {}
    position = 0
    state = 0
    step = 0
    furthest = 0
    events = []
    while step < step_limit:
        rule = transitions[(state, tape.get(position, 0))]
        tape[position] = rule[0]
        position += rule[1]
        state = rule[2]
        step += 1
        if position > furthest:
            furthest = position
            if state == EXTENSION_STATE:
                events.append((step, tape_string_of(tape)))
    return events


def run_to_next_extension(table, start_tape_string, step_limit):
    transitions = parse(table)
    tape = {index: int(symbol) for index, symbol in enumerate(start_tape_string)}
    position = len(start_tape_string)
    state = EXTENSION_STATE
    furthest = position
    step = 0
    while step < step_limit:
        rule = transitions[(state, tape.get(position, 0))]
        if rule is None:
            return ("HALT", step, None)
        tape[position] = rule[0]
        position += rule[1]
        state = rule[2]
        step += 1
        if position > furthest:
            furthest = position
            if state == EXTENSION_STATE:
                return ("EXTENSION", step, tape_string_of(tape))
    return ("LIMIT", step, None)


def main():
    event_index = int(sys.argv[1])
    tail_length = int(sys.argv[2])
    iterations = int(sys.argv[3])
    events = collect_extension_events(TABLE, 400000)
    _, snapshot = events[event_index]
    counter_word = snapshot[: len(snapshot) - trailing_ones(snapshot)]
    for iteration in range(iterations):
        outcome, steps, result = run_to_next_extension(
            TABLE, counter_word + "1" * tail_length, 5000000
        )
        if outcome != "EXTENSION":
            print(iteration, outcome, steps)
            return
        counter_word = result[: len(result) - trailing_ones(result)]
        print(iteration, steps, blocks_of_ones(counter_word))


if __name__ == "__main__":
    main()
