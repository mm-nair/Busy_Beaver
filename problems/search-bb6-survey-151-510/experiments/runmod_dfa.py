import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from far_sat import verify


def build(modulus_ones, modulus_zeros):
    index = {}
    states = [("S", 0)]
    for remainder in range(modulus_ones):
        states.append((1, remainder))
    for remainder in range(modulus_zeros):
        states.append((0, remainder))
    for position, state in enumerate(states):
        index[state] = position
    delta = [[0] * len(states), [0] * len(states)]
    for state in states:
        for symbol in range(2):
            if state == ("S", 0):
                following = ("S", 0) if symbol == 0 else (1, 1 % modulus_ones)
            else:
                last, remainder = state
                if symbol == last:
                    modulus = modulus_ones if last == 1 else modulus_zeros
                    following = (last, (remainder + 1) % modulus)
                else:
                    modulus = modulus_ones if symbol == 1 else modulus_zeros
                    following = (symbol, 1 % modulus)
            delta[symbol][index[state]] = index[following]
    return len(states), delta


def main():
    table = sys.argv[1]
    limit = int(sys.argv[2])
    closed = []
    for modulus_ones in range(1, limit + 1):
        for modulus_zeros in range(1, limit + 1):
            size, delta = build(modulus_ones, modulus_zeros)
            ok, _ = verify(table, size, delta, None)
            if ok:
                closed.append((modulus_ones, modulus_zeros, size))
    print("closed DFAs:", closed)


if __name__ == "__main__":
    main()
