#!/usr/bin/env python3
"""
Parallel SAT-based Two-DFA CTL and Symmetric FAR non-halting prover for BB(6) holdouts.
Zero external Python dependencies (stdlib only + kissat/cadical binary).

Every SAT certificate is independently re-verified by an exact forward-closure checker
before being accepted and written as a Lean-ready JSON artifact.
"""
import argparse
import concurrent.futures
import json
import os
import subprocess
import sys
import tempfile
import time


def parse_tm(spec: str):
    t = {}
    for q, row in enumerate(spec.split("_")):
        for b in range(2):
            tok = row[3 * b : 3 * b + 3]
            if "-" in tok:
                t[(q, b)] = None
            else:
                t[(q, b)] = (int(tok[0]), 1 if tok[1] == "R" else -1, ord(tok[2]) - 65)
    return t


def concrete_config(spec: str, steps: int):
    t = parse_tm(spec)
    tape = {}
    pos = 0
    st = 0
    for n in range(steps):
        b = tape.get(pos, 0)
        tr = t[(st, b)]
        if tr is None:
            return ("HALT", n, None, None, None)
        w, d, ns = tr
        tape[pos] = w
        pos += d
        st = ns
    ks = [k for k, v in tape.items() if v]
    lo = min(ks + [pos])
    hi = max(ks + [pos])
    left = [tape.get(i, 0) for i in range(lo, pos)]
    right = [tape.get(i, 0) for i in range(hi, pos, -1)]
    return ("OK", left, st, tape.get(pos, 0), right)


def add_bfs_symbreak(n: int, d_map, new_var, cl):
    """Exact BFS canonicalization symmetry breaking for an n-state binary DFA."""
    for p in range(n):
        for a in range(2):
            cl.append([d_map[(p, a, x)] for x in range(n)])
            for x in range(n):
                for y in range(x + 1, n):
                    cl.append([-d_map[(p, a, x)], -d_map[(p, a, y)]])
    cl.append([d_map[(0, 0, 0)]])
    par = {}
    for k in range(1, n):
        for j in range(2 * k):
            par[(k, j)] = new_var()
        cl.append([par[(k, j)] for j in range(2 * k)])
        for j in range(2 * k):
            for j2 in range(j + 1, 2 * k):
                cl.append([-par[(k, j)], -par[(k, j2)]])
            pj, aj = divmod(j, 2)
            cl.append([-par[(k, j)], d_map[(pj, aj, k)]])
            for j2 in range(j):
                p2, a2 = divmod(j2, 2)
                cl.append([-par[(k, j)], -d_map[(p2, a2, k)]])
    for k in range(1, n - 1):
        for j in range(2 * k):
            for j2 in range(2 * (k + 1)):
                if j2 < j:
                    cl.append([-par[(k, j)], -par[(k + 1, j2)]])


def encode_ctl(spec: str, nL: int, nR: int, start_steps: int, cnf_path: str):
    t = parse_tm(spec)
    cfg = concrete_config(spec, start_steps)
    if cfg[0] == "HALT":
        return ("HALT", cfg[1], None, None, None)
    _, left, s0, a0, right = cfg

    nv = [0]

    def new():
        nv[0] += 1
        return nv[0]

    dL = {(p, a, p2): new() for p in range(nL) for a in range(2) for p2 in range(nL)}
    dR = {(q, a, q2): new() for q in range(nR) for a in range(2) for q2 in range(nR)}
    acc = {(p, s, a, q): new() for p in range(nL) for s in range(6) for a in range(2) for q in range(nR)}
    cl = []

    add_bfs_symbreak(nL, dL, new, cl)
    add_bfs_symbreak(nR, dR, new, cl)

    # Seed the exact configuration at step `start_steps`
    ends = []
    for n, d_map, word in ((nL, dL, left), (nR, dR, right)):
        ch = [[new() for _ in range(n)] for _ in range(len(word) + 1)]
        cl.append([ch[0][0]])
        for i, bit in enumerate(word):
            for p in range(n):
                for p2 in range(n):
                    cl.append([-ch[i][p], -d_map[(p, bit, p2)], ch[i + 1][p2]])
        ends.append(ch[-1])
    for pL in range(nL):
        for pR in range(nR):
            cl.append([-ends[0][pL], -ends[1][pR], acc[(pL, s0, a0, pR)]])

    # Closure & non-halting constraints
    for s in range(6):
        for a in range(2):
            tr = t[(s, a)]
            if tr is None:
                for p in range(nL):
                    for q in range(nR):
                        cl.append([-acc[(p, s, a, q)]])
                continue
            b, dr, s2 = tr
            for p in range(nL):
                for q in range(nR):
                    A = acc[(p, s, a, q)]
                    if dr == 1:
                        for a2 in range(2):
                            for q2 in range(nR):
                                for p2 in range(nL):
                                    cl.append([-A, -dR[(q2, a2, q)], -dL[(p, b, p2)], acc[(p2, s2, a2, q2)]])
                    else:
                        for a2 in range(2):
                            for p2 in range(nL):
                                for q2 in range(nR):
                                    cl.append([-A, -dL[(p2, a2, p)], -dR[(q, b, q2)], acc[(p2, s2, a2, q2)]])

    with open(cnf_path, "w") as f:
        f.write(f"p cnf {nv[0]} {len(cl)}\n")
        for c in cl:
            f.write(" ".join(map(str, c)) + " 0\n")
    return ("OK", dL, dR, acc, (left, s0, a0, right))


def verify_ctl(spec: str, tL, tR, nL: int, nR: int, start_steps: int):
    t = parse_tm(spec)
    cfg = concrete_config(spec, start_steps)
    if cfg[0] == "HALT":
        return False, "halted_before_seed"
    _, left, s0, a0, right = cfg
    if tL[(0, 0)] != 0 or tR[(0, 0)] != 0:
        return False, "blank_not_fixed"
    p0 = 0
    for bit in left:
        p0 = tL[(p0, bit)]
    q0 = 0
    for bit in right:
        q0 = tR[(q0, bit)]
    preL = {(p, a): [p2 for p2 in range(nL) if tL[(p2, a)] == p] for p in range(nL) for a in range(2)}
    preR = {(q, a): [q2 for q2 in range(nR) if tR[(q2, a)] == q] for q in range(nR) for a in range(2)}
    start = (p0, s0, a0, q0)
    seen = {start}
    stack = [start]
    while stack:
        p, s, a, q = stack.pop()
        tr = t[(s, a)]
        if tr is None:
            return False, f"halt_reachable:{(p, s, a, q)}"
        b, dr, s2 = tr
        if dr == 1:
            p2 = tL[(p, b)]
            for a2 in range(2):
                for q2 in preR[(q, a2)]:
                    nxt = (p2, s2, a2, q2)
                    if nxt not in seen:
                        seen.add(nxt)
                        stack.append(nxt)
        else:
            q2 = tR[(q, b)]
            for a2 in range(2):
                for p2 in preL[(p, a2)]:
                    nxt = (p2, s2, a2, q2)
                    if nxt not in seen:
                        seen.add(nxt)
                        stack.append(nxt)
    return True, len(seen)


def encode_far(spec: str, m: int, cnf_path: str):
    t = parse_tm(spec)
    nv = [0]

    def new():
        nv[0] += 1
        return nv[0]

    D = {(x, b, y): new() for x in range(m) for b in range(2) for y in range(m)}
    Acc = {(q, a, s): new() for q in range(6) for a in range(m) for s in range(m)}
    cl = []

    add_bfs_symbreak(m, D, new, cl)
    cl.append([Acc[(0, 0, 0)]])

    T_cache = {}

    def getT(w, c):
        if (w, c) in T_cache:
            return T_cache[(w, c)]
        V = [[new() for _ in range(m)] for _ in range(m)]
        for x in range(m):
            for z in range(m):
                for r in range(m):
                    cl.append([-D[(x, w, z)], -D[(z, c, r)], V[x][r]])
        T_cache[(w, c)] = V
        return V

    for (q, b), tr in t.items():
        X1 = [[new() for _ in range(m)] for _ in range(m)]
        for a in range(m):
            for s in range(m):
                for x in range(m):
                    cl.append([-Acc[(q, a, s)], -D[(x, b, s)], X1[a][x]])
        if tr is None:
            for a in range(m):
                for x in range(m):
                    cl.append([-X1[a][x]])
            continue
        w, d, q2 = tr
        if d == 1:
            for a in range(m):
                for x in range(m):
                    for a2 in range(m):
                        cl.append([-X1[a][x], -D[(a, w, a2)], Acc[(q2, a2, x)]])
        else:
            for c in range(2):
                X2 = [[new() for _ in range(m)] for _ in range(m)]
                for a in range(m):
                    for y in range(m):
                        for x in range(m):
                            cl.append([-X1[a][x], -D[(y, c, a)], X2[y][x]])
                V = getT(w, c)
                for y in range(m):
                    for x in range(m):
                        for r in range(m):
                            cl.append([-X2[y][x], -V[x][r], Acc[(q2, y, r)]])

    with open(cnf_path, "w") as f:
        f.write(f"p cnf {nv[0]} {len(cl)}\n")
        for c in cl:
            f.write(" ".join(map(str, c)) + " 0\n")
    return D, Acc


def verify_far(spec: str, m: int, delta):
    t = parse_tm(spec)
    if delta[0][0] != 0:
        return False, "blank_not_fixed"
    pre = [[[x for x in range(m) if delta[b][x] == y] for y in range(m)] for b in range(2)]
    seen = {(0, 0, 0)}
    stack = [(0, 0, 0)]
    while stack:
        q, a, s = stack.pop()
        for b in range(2):
            xs = pre[b][s]
            if not xs:
                continue
            tr = t[(q, b)]
            if tr is None:
                return False, f"halt_reachable:{(q, a, s)}"
            w, d, q2 = tr
            for x in xs:
                if d == 1:
                    nxt = (q2, delta[w][a], x)
                    if nxt not in seen:
                        seen.add(nxt)
                        stack.append(nxt)
                else:
                    for c in range(2):
                        for y in pre[c][a]:
                            nxt = (q2, y, delta[c][delta[w][x]])
                            if nxt not in seen:
                                seen.add(nxt)
                                stack.append(nxt)
    return True, len(seen)


def run_sat(solver: str, cnf_path: str, timeout: int):
    cmd = [solver, "-q", f"--time={timeout}", cnf_path]
    if "cadical" in os.path.basename(solver):
        cmd = [solver, "-q", "-t", str(timeout), cnf_path]
    try:
        r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True, timeout=timeout + 30)
        out = r.stdout
    except subprocess.TimeoutExpired:
        return "TIMEOUT", None
    if "s SATISFIABLE" in out:
        pos_vars = set()
        for line in out.splitlines():
            if line.startswith("v "):
                for tok in line.split()[1:]:
                    v = int(tok)
                    if v > 0:
                        pos_vars.add(v)
        return "SAT", pos_vars
    if "s UNSATISFIABLE" in out:
        return "UNSAT", None
    return "UNKNOWN", None


def run_job(task):
    kind, label, spec, p1, p2, start_steps, timeout, solver, outdir = task
    t0 = time.time()
    fd, cnf_path = tempfile.mkstemp(prefix=f"bb6_{kind}_{label}_", suffix=".cnf")
    os.close(fd)
    try:
        if kind == "CTL":
            enc = encode_ctl(spec, p1, p2, start_steps, cnf_path)
            if enc[0] == "HALT":
                return (kind, label, spec, f"{p1}x{p2}@{start_steps}", "HALT", time.time() - t0, f"step={enc[1]}")
            _, dL, dR, _, _ = enc
            status, pos = run_sat(solver, cnf_path, timeout)
            dt = time.time() - t0
            if status == "SAT":
                tL = {(p, a): next(p2_ for p2_ in range(p1) if dL[(p, a, p2_)] in pos) for p in range(p1) for a in range(2)}
                tR = {(q, a): next(q2_ for q2_ in range(p2) if dR[(q, a, q2_)] in pos) for q in range(p2) for a in range(2)}
                ok, info = verify_ctl(spec, tL, tR, p1, p2, start_steps)
                if ok:
                    cert = {
                        "kind": "CTL",
                        "label": label,
                        "machine": spec,
                        "nL": p1,
                        "nR": p2,
                        "start_steps": start_steps,
                        "closure_size": info,
                        "dL": [tL[(p, a)] for p in range(p1) for a in range(2)],
                        "dR": [tR[(q, a)] for q in range(p2) for a in range(2)],
                    }
                    cert_path = os.path.join(outdir, f"CERT_CTL_{label}_{p1}x{p2}.json")
                    with open(cert_path, "w") as f:
                        json.dump(cert, f, indent=2)
                    return (kind, label, spec, f"{p1}x{p2}@{start_steps}", "SOLVED_NONHALT", dt, f"closure={info}")
                return (kind, label, spec, f"{p1}x{p2}@{start_steps}", "VERIFY_FAIL", dt, str(info))
            return (kind, label, spec, f"{p1}x{p2}@{start_steps}", status, dt, "")
        else:
            D, _ = encode_far(spec, p1, cnf_path)
            status, pos = run_sat(solver, cnf_path, timeout)
            dt = time.time() - t0
            if status == "SAT":
                delta = [[next(y for y in range(p1) if D[(x, b, y)] in pos) for x in range(p1)] for b in range(2)]
                ok, info = verify_far(spec, p1, delta)
                if ok:
                    cert = {
                        "kind": "FAR",
                        "label": label,
                        "machine": spec,
                        "m": p1,
                        "closure_size": info,
                        "delta0": delta[0],
                        "delta1": delta[1],
                    }
                    cert_path = os.path.join(outdir, f"CERT_FAR_{label}_m{p1}.json")
                    with open(cert_path, "w") as f:
                        json.dump(cert, f, indent=2)
                    return (kind, label, spec, f"m={p1}", "SOLVED_NONHALT", dt, f"closure={info}")
                return (kind, label, spec, f"m={p1}", "VERIFY_FAIL", dt, str(info))
            return (kind, label, spec, f"m={p1}", status, dt, "")
    finally:
        if os.path.exists(cnf_path):
            os.remove(cnf_path)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--targets", required=True)
    ap.add_argument("--outdir", required=True)
    ap.add_argument("--solver", default="kissat")
    ap.add_argument("--workers", type=int, default=16)
    ap.add_argument("--ctl-sizes", default="9,10,11,12,13,14")
    ap.add_argument("--far-sizes", default="7,8,9,10,11,12")
    ap.add_argument("--start-steps", type=int, default=2000)
    ap.add_argument("--timeout", type=int, default=1800)
    args = ap.parse_args()

    os.makedirs(args.outdir, exist_ok=True)
    targets = []
    with open(args.targets) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split()
            targets.append((parts[0], parts[1]))

    ctl_sizes = [int(x) for x in args.ctl_sizes.split(",") if x.strip()]
    far_sizes = [int(x) for x in args.far_sizes.split(",") if x.strip()]

    tasks = []
    # Interleave smaller sizes first so quick hits surface immediately
    for m in far_sizes:
        for label, spec in targets:
            tasks.append(("FAR", label, spec, m, 0, 0, args.timeout, args.solver, args.outdir))
    for n in ctl_sizes:
        for label, spec in targets:
            tasks.append(("CTL", label, spec, n, n, args.start_steps, args.timeout, args.solver, args.outdir))

    print(f"Launching {len(tasks)} SAT tasks across {args.workers} workers (solver={args.solver}, timeout={args.timeout}s)...", flush=True)
    summary_path = os.path.join(args.outdir, "summary.tsv")
    with open(summary_path, "w") as sf:
        sf.write("kind\tlabel\tmachine\tparams\tstatus\tseconds\tinfo\n")
        with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
            for res in ex.map(run_job, tasks):
                kind, label, spec, params, status, dt, info = res
                line = f"{kind}\t{label}\t{spec}\t{params}\t{status}\t{dt:.1f}\t{info}"
                sf.write(line + "\n")
                sf.flush()
                if status in ("SOLVED_NONHALT", "HALT", "VERIFY_FAIL") or status == "UNSAT":
                    print(f"[{status}] {kind} #{label} {params} ({dt:.1f}s) {info}", flush=True)


if __name__ == "__main__":
    main()
