from itertools import groupby, product


def append_run(runs, digit, count=1):
    if count == 0:
        return
    if runs and runs[-1][0] == digit:
        count += runs.pop()[1]
    runs.append((digit, count))


def pop_digit(runs):
    if not runs:
        return None
    digit, count = runs.pop()
    append_run(runs, digit, count - 1)
    return digit


def scan_once(runs):
    remaining = runs[::-1]
    prefix = []
    while remaining and remaining[-1][0] in (2, 3):
        prefix.append(remaining.pop())
    terminator = pop_digit(remaining)
    if terminator not in (None, 0, 1):
        return None
    output = []
    if terminator == 0:
        append_run(output, 3)
        last = pop_digit(prefix)
        if last is not None:
            append_run(output, 2)
        for digit, count in prefix:
            append_run(output, digit, count)
        increments = 2 + (last == 3)
    else:
        append_run(output, 2)
        for digit, count in prefix:
            if digit == 2:
                append_run(output, 2, count)
            else:
                for _ in range(count):
                    append_run(output, 1)
                    append_run(output, 0)
        increments = int(terminator == 1)
    if increments:
        head = pop_digit(remaining)
        append_run(output, (head if head is not None else -1) + increments)
    for digit, count in reversed(remaining):
        append_run(output, digit, count)
    return output


def take_twos(remaining):
    if remaining and remaining[-1][0] == 2:
        return remaining.pop()[1]
    return 0


def scan_to_interaction(runs):
    remaining = runs[::-1]
    leading_twos = take_twos(remaining)
    first_visit = 1
    period = 1
    markers = []
    interaction = None
    while remaining and remaining[-1][0] in (1, 3):
        digit = pop_digit(remaining)
        phase = 0 if digit == 3 else 2
        if digit == 1 and remaining and remaining[-1][0] == 0:
            pop_digit(remaining)
            phase = 1
        gap = take_twos(remaining)
        collision = first_visit + (2 - phase + 3 * gap) * period
        interaction = collision if interaction is None else min(interaction, collision)
        markers.append((phase, gap, first_visit, period))
        first_visit += (-phase % 3) * period
        period *= 3
    if remaining:
        interaction = first_visit if interaction is None else min(interaction, first_visit)
    if interaction is None:
        return None, runs
    elapsed = interaction - 1
    output = []
    append_run(output, 2, leading_twos + elapsed)
    for phase, gap, first_visit, period in markers:
        visits = max(0, (elapsed - first_visit) // period + 1)
        consumed, phase = divmod(phase + visits, 3)
        append_run(output, 3 if phase == 0 else 1)
        if phase == 1:
            append_run(output, 0)
        append_run(output, 2, gap - consumed)
    for digit, count in reversed(remaining):
        append_run(output, digit, count)
    return interaction, scan_once(output)


def check_short_inputs():
    for length in range(7):
        for digits in product(range(5), repeat=length):
            runs = [(digit, len(list(group))) for digit, group in groupby(digits)]
            interaction, expected = scan_to_interaction(runs)
            if interaction is None:
                assert all(digit == 2 for digit, _ in runs)
            else:
                for _ in range(interaction):
                    runs = scan_once(runs)
                assert runs == expected, digits


def check_gap_counterexample():
    initial = [(3, 1), (2, 4), (3, 1), (2, 7), (3, 1), (1, 1)]
    direct = initial
    for _ in range(14_980):
        direct = scan_once(direct)
        assert direct is not None
    assert scan_once(direct) is None
    accelerated = initial
    total = 0
    while accelerated is not None:
        elapsed, accelerated = scan_to_interaction(accelerated)
        assert elapsed is not None
        total += elapsed
        assert total <= 14_981
    assert total == 14_981


def check_tail_reset_counterexample():
    initial = [
        (3, 1), (2, 82), (3, 1), (2, 217), (3, 1), (2, 445),
        (3, 1), (2, 40), (3, 1), (1, 1),
    ]
    expected = [(3, 1), (2, 449), (3, 1), (2, 433), (3, 1), (2, 35), (1, 1)]
    direct = initial
    for step in range(258):
        direct = scan_once(direct)
        assert direct is not None
        assert step == 257 or direct[0][0] != 3
    assert direct == expected
    accelerated = initial
    elapsed = 0
    for _ in range(5):
        steps, accelerated = scan_to_interaction(accelerated)
        assert steps is not None
        elapsed += steps
    assert elapsed == 258
    assert accelerated == expected


def check_return_gaps(interactions):
    runs = [(0, 1)]
    returns = 0
    for index in range(interactions):
        elapsed, runs = scan_to_interaction(runs)
        if elapsed is None or runs is None:
            print("Terminal event", index, elapsed, runs)
            return
        if runs[0][0] == 3:
            returns += 1
            assert all(digit != 3 or count == 1 for digit, count in runs)
            assert all(digit in (2, 3) for digit, _ in runs[:-1])
            assert all(count % 3 == 1 for (digit, count), (following, _) in zip(runs, runs[1:])
                       if digit == 2 and following == 3)
    print(f"Checked {returns} returns across {interactions} interactions.")


if __name__ == "__main__":
    check_short_inputs()
    check_gap_counterexample()
    check_tail_reset_counterexample()
    check_return_gaps(20_000)
