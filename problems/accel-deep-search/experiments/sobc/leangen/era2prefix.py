import sys


def prefix(r, extra_fuel=0):
    runs = [15, 3, 3, 1, 13, 3, 1] + [1, 9] * r + [1, 5, 1, 1]
    return "0".join("1" * x for x in runs) + "0" + "111110" * extra_fuel


if __name__ == "__main__":
    print("0000" + prefix(int(sys.argv[1]), int(sys.argv[2])) + "11101111111011101111111")
