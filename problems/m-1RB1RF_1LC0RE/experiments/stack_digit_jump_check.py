import json
import sys

from stack_digit_collision_probe import append_run, pop_digit, scan_once, scan_to_interaction, take_twos


def scan_by_visit_counts(runs):
    remaining = runs[::-1]
    leading_twos = take_twos(remaining)
    markers = []
    while remaining and remaining[-1][0] in (1, 3):
        digit = pop_digit(remaining)
        phase = 0 if digit == 3 else 2
        if digit == 1 and remaining and remaining[-1][0] == 0:
            pop_digit(remaining)
            phase = 1
        markers.append((phase, take_twos(remaining)))
    allowed_visits = 0 if remaining else None
    for phase, gap in reversed(markers):
        own_limit = 3 * gap + 2 - phase
        if allowed_visits is None:
            allowed_visits = own_limit
        else:
            outgoing_offset = (phase + 2) % 3
            allowed_visits = min(own_limit, 3 * allowed_visits + 2 - outgoing_offset)
    if allowed_visits is None:
        return None, runs
    output = []
    append_run(output, 2, leading_twos + allowed_visits)
    visits = allowed_visits
    for phase, gap in markers:
        consumed, next_phase = divmod(phase + visits, 3)
        assert consumed <= gap
        append_run(output, 3 if next_phase == 0 else 1)
        if next_phase == 1:
            append_run(output, 0)
        append_run(output, 2, gap - consumed)
        visits = (visits + (phase + 2) % 3) // 3
    assert not remaining or visits == 0
    for digit, count in reversed(remaining):
        append_run(output, digit, count)
    return allowed_visits + 1, scan_once(output)


def verify_saved_transition(path):
    with open(path) as source:
        transition = json.load(source)
    runs = [tuple(run) for run in transition["before"]]
    elapsed, output = scan_by_visit_counts(runs)
    assert elapsed == transition["elapsed"]
    assert output == [tuple(run) for run in transition["after"]]
    assert (elapsed, output) == scan_to_interaction(runs)
    print("Saved transition verified by backward visit bounds.")


if __name__ == "__main__":
    verify_saved_transition(sys.argv[1])
