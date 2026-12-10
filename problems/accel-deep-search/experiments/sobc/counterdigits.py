import re
import sys


def decode(bits):
    if not bits.startswith("1110") or not bits.endswith("1111111"):
        return None
    body = bits[4:-7]
    if len(body) % 12:
        return None
    words = [body[i:i + 12] for i in range(0, len(body), 12)]
    if not all(re.fullmatch(r"1[01]111[01]1[01]111[01]", w) for w in words):
        return None
    for upper, lower in zip(words, words[1:]):
        if upper[11] == lower[1]:
            return None
    if words[0][1] != "1" or words[-1][11] != "0":
        return None
    high = [(4 * int(w[5]) + 2 * int(w[7]) + int(w[11]) - 4) % 8 for w in words[:-1]]
    low = (2 * int(words[-1][5]) + int(words[-1][7]) + 2) % 4
    value = 0
    for digit in high:
        value = value * 8 + digit
    return value * 4 + low, len(words)


if __name__ == "__main__":
    previous = None
    failures = 0
    for line in open(sys.argv[1]):
        fields = line.split()
        if len(fields) < 4 or fields[1] == "noP" or int(fields[0]) % 12 != 1:
            continue
        bounce, fuel, wall, bits = int(fields[0]), int(fields[2]), int(fields[4]), fields[-1]
        decoded = decode(bits)
        if decoded is None:
            print("undecodable", bounce, bits)
            failures += 1
            continue
        value, width = decoded
        if previous and previous[2] == width and previous[1] - 1 != value:
            print("not a decrement", bounce, previous, value)
            failures += 1
        if previous and previous[2] != width:
            print("event", bounce, "fuel", fuel, "digits", width, "start value", value, "max", 4 * 8 ** (width - 1) - 1, "wall", wall)
        previous = (bounce, value, width, wall)
    print("failures", failures)
