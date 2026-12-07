import sys
TM = {(0,0):(1,1,1),(0,1):(0,-1,4),(1,0):(0,1,2),(1,1):(1,1,2),(2,0):(0,1,3),(2,1):(1,-1,0),
      (3,0):(1,-1,3),(3,1):(0,-1,0),(4,0):(1,-1,5),(4,1):(1,-1,2),(5,0):None,(5,1):(0,-1,0)}

def raw_D_states(max_steps):
    tape = {}
    pos = 0; st = 0; out = []
    lo = hi = 0
    for step in range(max_steps):
        if st == 3 and all(tape.get(i,0)==0 for i in range(lo, pos)):
            cells = [tape.get(i,0) for i in range(pos, hi+1)]
            while cells and cells[-1]==0: cells.pop()
            s = ''.join(map(str,cells))
            import re
            m = re.fullmatch(r'((?:10)+)0(1*)', s)
            if m:
                out.append((step, len(m.group(1))//2 - 1, len(m.group(2))))
            elif re.fullmatch(r'(?:10)+', s + '0') and s:
                pass
        sym = tape.get(pos,0)
        tr = TM[(st,sym)]
        if tr is None:
            return out, ('HALT', step)
        w, dr, ns = tr
        tape[pos] = w; pos += dr; st = ns
        lo = min(lo,pos); hi = max(hi,pos)
    return out, ('RUN', max_steps)

def drainBSingle(a, b, d):
    while b > 0:
        j, r = divmod(b - 1, 3)
        if r == 0:
            if a == 0: return None
            a, b, d = a - 1, j, d + 6*j + 7
        elif r == 1:
            if a == 0: b, d = j, d + 6*j + 7
            else: a, b, d = a - 1, j + 1, d + 6*j + 5
        else:
            a, b, d = a + 1, j, d + 6*j + 9
    return (a, d)

def highLevelNext(a, d):
    def evalA(a, k, m):
        while True:
            j, r = k // 3, k % 3
            if r == 2: return (a+1, j, m)
            if a == 0:
                return None if r == 0 else (0, j, m)
            if r == 0: return (a-1, j, m+2)
            a, k, m = a-1, j, m + 2*j + 3
    def drainB(a, b, d):
        while b > 0:
            res = evalA(a, b-1, d + 2*b + 3)
            if res is None: return None
            a, b, d = res
        return (a, d)
    if a == 0:
        return drainB(d+1, 2, 2) if d % 2 else (d, 7)
    if d % 2 == 1 and a >= d + 5: return drainB(a-d-5, d+3, 5)
    if d % 2 == 0 and a >= d + 3: return drainB(a-d-2, d+2, 2)
    if a % 2 == 1 and a <= d + 2 + d % 2: return None
    if a % 2 == 0 and a == d + 2: return drainB(0, a, 2)
    if a % 2 == 0 and d % 2 == 1: return drainB(d+4-a, a-1, 3)
    res = evalA(d+1-a, a, 2*a+5)
    return None if res is None else drainB(*res)

def evenNext(x, d):
    if x == 0 and d % 2 == 1: return ((d-1)//2, 14)
    if d % 2 == 1 and 2*x >= d+5: r = drainBSingle(2*x-d-5, d+3, 5)
    elif d % 2 == 1: r = drainBSingle(d+4-2*x, 2*x-1, 3)
    elif 2*x >= d+2: r = drainBSingle(2*x-d-2, d+2, 2)
    else: r = drainBSingle(d+1-2*x, 2*x+1, 0)
    if r is None: return None
    assert r[0] % 2 == 0
    return (r[0]//2, r[1])

if __name__ == '__main__':
    raw, status = raw_D_states(3_000_000)
    print('raw', status, 'D-visits', len(raw))
    print('raw first', raw[:12])
    s = (0, 7); hl = [s]
    for _ in range(12):
        s = highLevelNext(*s); hl.append(s)
    print('HL ', hl)
    e = (0, 7); ev = [e]
    for _ in range(12):
        e = evenNext(*e); ev.append(e)
    print('EV ', [(2*x, d) for x, d in ev])
    a, d = 0, 7; x, dd = 0, 7
    for t in range(3000):
        h = highLevelNext(a, d); ee = evenNext(x, dd)
        assert h == (2*ee[0], ee[1]), t
        a, d = h; x, dd = ee
    print('HL vs EV agree 3000 steps; bits', (4*x+dd).bit_length())
