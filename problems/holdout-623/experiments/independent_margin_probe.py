import math, sys
def drain_margin(a, b, d):
    hm = None; um = None; under = 0
    while b > 0:
        j, r = divmod(b - 1, 3)
        if r == 0:
            hm = a if hm is None else min(hm, a)
            if a == 0: return None, hm, um, under
            a, b, d = a - 1, j, d + 6*j + 7
        elif r == 1:
            um = a if um is None else min(um, a)
            if a == 0: b, d = j, d + 6*j + 7; under += 1
            else: a, b, d = a - 1, j + 1, d + 6*j + 5
        else:
            a, b, d = a + 1, j, d + 6*j + 9
    return (a, d), hm, um, under

def step(x, d):
    if x == 0 and d % 2 == 1: return ((d-1)//2, 14), None, None, 0, 'B'
    if d % 2 == 1 and 2*x >= d+5: args, kind = (2*x-d-5, d+3, 5), 'C'
    elif d % 2 == 1: args, kind = (d+4-2*x, 2*x-1, 3), 'T'
    elif 2*x >= d+2: args, kind = (2*x-d-2, d+2, 2), 'C'
    else: args, kind = (d+1-2*x, 2*x+1, 0), 'T'
    r, hm, um, under = drain_margin(*args)
    if r is None: return None, hm, um, under, kind
    return (r[0]//2, r[1]), hm, um, under, kind

N = int(sys.argv[1])
x, d = 0, 7
rec = None
unders = []
for t in range(N):
    M = 4*x + d
    nxt, hm, um, under, kind = step(x, d)
    if nxt is None: print('HALT at', t); break
    if under: unders.append((t, under))
    if hm is not None and hm > 0:
        lm = math.log2(hm) if hm > 0 else -1
        ratio = lm - math.log2(M)
        if rec is None or ratio < rec:
            rec = ratio
            print(f't={t:6d} kind={kind} bitsM={M.bit_length():6d} margin={hm if hm < 10**6 else "2^%.1f" % lm:>12} log2(margin/M)={ratio:8.2f}  t*margin/M={t*2**ratio:.3g}')
    elif hm == 0:
        print('margin 0 at', t)
    x, d = nxt
print('underflow steps:', unders[:20], len(unders))
print('final bits', (4*x+d).bit_length())
