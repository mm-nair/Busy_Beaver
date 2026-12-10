import sys, time
a, L, X = 1, [], 0
N = int(sys.argv[1]); rep = int(sys.argv[2])
best = None
t0 = time.time()
for n in range(N):
    if X >= 3 and ((X + 5) & (X + 4)) == 0:
        print("HALT-ERA", n, "X+5 = 2^", (X + 5).bit_length() - 1, flush=True)
        break
    if X % 2 == 0:
        k = X >> 1
        if L:
            a, X = L.pop() + 2, a + 3 * k + 3
        else:
            a, X = 1, a + 3 * k + 3
    elif X == 1:
        a, X = a + 2, 2
    else:
        k = X >> 1
        L.append(a + 2 * k)
        a, X = 2, k - 2
    if n % rep == 0:
        print(n, "bits(X)", X.bit_length(), "|L|", len(L), "secs", int(time.time() - t0), flush=True)
else:
    print("no halting era in", N, "eras")
