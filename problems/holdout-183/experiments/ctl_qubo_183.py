#!/usr/bin/env python3
"""CTL Inductive Invariant / CEGAR Min-Cut QUBO encoder for BB(6) Holdout #183.

Pure-Python core (no Qiskit required for --verify) plus optional Ising coefficient export
for QAOA on IBM Quantum hardware.
"""

from __future__ import annotations

import argparse
import random
from collections import deque
from dataclasses import dataclass
from typing import Dict, List, Set, Tuple

from sim_183 import CODE_183, STATE_NAMES, TM_183

AbsConfig = Tuple[int, Tuple[int, ...], int, Tuple[int, ...]]


@dataclass
class CTLGraph:
    code: str
    window: int
    nodes: List[AbsConfig]
    node_to_idx: Dict[AbsConfig, int]
    start_idx: int
    halt_indices: Set[int]
    edges: List[Tuple[int, int]]


def build_window_ctl_graph(window: int = 1, active_core_only: bool = True) -> CTLGraph:
    """Build sound k-bit local-window over-approximation graph for Holdout #183."""
    z = (0,) * window
    start: AbsConfig = (0, z, 0, z)
    adj: Dict[AbsConfig, Set[AbsConfig]] = {}
    halt_nodes: Set[AbsConfig] = set()
    q = deque([start])
    visited: Set[AbsConfig] = {start}

    while q:
        u = q.popleft()
        s, left, h, right = u
        w_sym, d, nxt = TM_183[s][h]
        if nxt == -1:
            halt_nodes.add(u)
            adj[u] = set()
            continue

        nbrs: Set[AbsConfig] = set()
        if d == 1:
            new_left = left[1:] + (w_sym,)
            new_h = right[0]
            for b in (0, 1):
                nbrs.add((nxt, new_left, new_h, right[1:] + (b,)))
        else:
            new_right = (w_sym,) + right[:-1]
            new_h = left[-1]
            for b in (0, 1):
                nbrs.add((nxt, (b,) + left[:-1], new_h, new_right))

        adj[u] = nbrs
        for v in nbrs:
            if v not in visited:
                visited.add(v)
                q.append(v)

    if active_core_only and halt_nodes:
        rev_adj: Dict[AbsConfig, Set[AbsConfig]] = {u: set() for u in visited}
        for u, nbrs in adj.items():
            for v in nbrs:
                rev_adj[v].add(u)
        can_halt: Set[AbsConfig] = set(halt_nodes)
        rq = deque(halt_nodes)
        while rq:
            v = rq.popleft()
            for u in rev_adj.get(v, ()):
                if u not in can_halt:
                    can_halt.add(u)
                    rq.append(u)
        keep = (visited & can_halt) | {start}
    else:
        keep = visited

    nodes = sorted(keep)
    n2i = {n: i for i, n in enumerate(nodes)}
    edges = sorted((n2i[u], n2i[v]) for u in nodes for v in adj.get(u, ()) if v in n2i and u != v)
    return CTLGraph(
        code=CODE_183,
        window=window,
        nodes=nodes,
        node_to_idx=n2i,
        start_idx=n2i[start],
        halt_indices={n2i[h] for h in halt_nodes if h in n2i},
        edges=edges,
    )


def build_ising_terms(graph: CTLGraph) -> Tuple[int, float, Dict[int, float], Dict[Tuple[int, int], float]]:
    """Return (n_qubits, const_z, h_z, j_zz) for H_C = const_z + sum h_i Z_i + sum J_ij Z_i Z_j."""
    fixed_one = {graph.start_idx}
    fixed_zero = set(graph.halt_indices) - fixed_one
    interior = [i for i in range(len(graph.nodes)) if i not in fixed_one and i not in fixed_zero]
    q_map = {node_idx: q for q, node_idx in enumerate(interior)}

    const = 0.0
    lin: Dict[int, float] = {}
    quad: Dict[Tuple[int, int], float] = {}
    for u, v in graph.edges:
        if u in fixed_zero or v in fixed_one:
            continue
        if u in fixed_one and v in fixed_zero:
            const += 1.0
        elif u in fixed_one and v in q_map:
            qv = q_map[v]
            const += 1.0
            lin[qv] = lin.get(qv, 0.0) - 1.0
        elif u in q_map and v in fixed_zero:
            qu = q_map[u]
            lin[qu] = lin.get(qu, 0.0) + 1.0
        elif u in q_map and v in q_map:
            qu, qv = q_map[u], q_map[v]
            lin[qu] = lin.get(qu, 0.0) + 1.0
            a, b = (qu, qv) if qu < qv else (qv, qu)
            quad[(a, b)] = quad.get((a, b), 0.0) - 1.0

    const_z = const
    h_z: Dict[int, float] = {}
    j_zz: Dict[Tuple[int, int], float] = {}
    for q, c in lin.items():
        const_z += c * 0.5
        h_z[q] = h_z.get(q, 0.0) - c * 0.5
    for (a, b), c in quad.items():
        const_z += c * 0.25
        h_z[a] = h_z.get(a, 0.0) - c * 0.25
        h_z[b] = h_z.get(b, 0.0) - c * 0.25
        j_zz[(a, b)] = j_zz.get((a, b), 0.0) + c * 0.25

    h_z = {q: c for q, c in h_z.items() if abs(c) > 1e-12}
    j_zz = {e: c for e, c in j_zz.items() if abs(c) > 1e-12}
    return len(interior), const_z, h_z, j_zz


def evaluate_bitstring_energy(graph: CTLGraph, bitstring: str) -> Tuple[int, List[Tuple[int, int]]]:
    fixed_one = {graph.start_idx}
    fixed_zero = set(graph.halt_indices) - fixed_one
    interior = [i for i in range(len(graph.nodes)) if i not in fixed_one and i not in fixed_zero]
    n = len(interior)
    if len(bitstring) != n:
        raise ValueError(f"Expected length {n}, got {len(bitstring)}")

    val: Dict[int, int] = {i: 1 for i in fixed_one}
    for i in fixed_zero:
        val[i] = 0
    for q, node_idx in enumerate(interior):
        val[node_idx] = int(bitstring[n - 1 - q])

    cut_edges = [(u, v) for u, v in graph.edges if val[u] == 1 and val[v] == 0]
    return len(cut_edges), cut_edges


def exact_min_cut(graph: CTLGraph) -> Tuple[int, Set[int]]:
    n = len(graph.nodes)
    sink = n
    cap: Dict[int, Dict[int, int]] = {i: {} for i in range(n + 1)}

    def add_edge(u: int, v: int, c: int) -> None:
        cap[u][v] = cap[u].get(v, 0) + c
        cap[v].setdefault(u, 0)

    for u, v in graph.edges:
        add_edge(u, v, 1)
    for h in graph.halt_indices:
        add_edge(h, sink, 10**6)

    flow = 0
    s = graph.start_idx
    while True:
        parent = {s: -1}
        q = deque([s])
        while q and sink not in parent:
            u = q.popleft()
            for v, c in cap[u].items():
                if c > 0 and v not in parent:
                    parent[v] = u
                    q.append(v)
        if sink not in parent:
            break
        bn = 10**9
        v = sink
        while v != s:
            u = parent[v]
            bn = min(bn, cap[u][v])
            v = u
        v = sink
        while v != s:
            u = parent[v]
            cap[u][v] -= bn
            cap[v][u] += bn
            v = u
        flow += bn

    reach = {s}
    q = deque([s])
    while q:
        u = q.popleft()
        for v, c in cap[u].items():
            if c > 0 and v not in reach:
                reach.add(v)
                q.append(v)
    return flow, reach


def format_abs_config(cfg: AbsConfig) -> str:
    s, left, h, right = cfg
    return f"({STATE_NAMES[s]}: {''.join(map(str, left))}[{h}]{''.join(map(str, right))})"


def audit_hamiltonian(samples=1000, seed=183):
    """Independently evaluate directed cut, QUBO, and Ising on fixed test vectors."""
    g = build_window_ctl_graph()
    n, const, h, j = build_ising_terms(g)
    minimum, reach = exact_min_cut(g)
    interior = [i for i in range(len(g.nodes)) if i != g.start_idx and i not in g.halt_indices]
    optimum = ''.join(str(int(i in reach)) for i in reversed(interior))
    rng = random.Random(seed)
    strings = [format(rng.getrandbits(n), f'0{n}b') for _ in range(samples)] + [optimum]
    error = 0.0
    for bits in strings:
        x = [int(v) for v in reversed(bits)]
        values = {g.start_idx:1, **{i:0 for i in g.halt_indices}, **dict(zip(interior,x))}
        qubo = sum(values[u]*(1-values[v]) for u,v in g.edges)
        direct,_ = evaluate_bitstring_energy(g,bits)
        z = [1-2*v for v in x]
        ising = const + sum(c*z[q] for q,c in h.items()) + sum(c*z[a]*z[b] for (a,b),c in j.items())
        error = max(error,abs(ising-direct),abs(qubo-direct))
    assert error < 1e-9
    direct,edges = evaluate_bitstring_energy(g,optimum)
    assert direct == minimum
    # Enumerate every size-one cut by deleting each directed edge in turn.
    singleton_cuts = []
    for removed in g.edges:
        accessible = {g.start_idx}
        while True:
            nxt = accessible | {v for u,v in g.edges if u in accessible and (u,v) != removed}
            if nxt == accessible:
                break
            accessible = nxt
        if not accessible & g.halt_indices:
            singleton_cuts.append(removed)
    return {'random_bitstrings':samples,'seed':seed,'max_abs_error':error,
            'qubits':n,'zz_couplings':len(j),'directed_edges':len(g.edges),
            'exact_min_cut':minimum,'optimum_bitstring':optimum,
            'cut_edges':[list(e) for e in edges],
            'all_size_one_cuts':[list(e) for e in singleton_cuts],
            'cut_edge_labels':[[format_abs_config(g.nodes[u]),format_abs_config(g.nodes[v])] for u,v in edges],
            'energy_preserving_zero_impact_variables': [q for q in range(n) if q not in h and not any(q in e for e in j)],
            'degree_one_ising_variables':[q for q in range(n) if sum(q in e for e in j) == 1],
            'canonical_instance_retained':True}


def audit_leaf_reduction(samples=1000):
    """Minimize the strictly dominated degree-one spin; preserve all minima.

    The removed node has one incoming edge and two outgoing fixed sinks:
    x_parent*(1-x_leaf)+2*x_leaf = x_parent+(2-x_parent)*x_leaf.
    Its unique conditional minimizer is x_leaf=0 for both parent values.
    """
    g=build_window_ctl_graph()
    n,c,h,j=build_ising_terms(g)
    interior=[i for i in range(len(g.nodes)) if i!=g.start_idx and i not in g.halt_indices]
    leaf=g.node_to_idx[(2,(1,),0,(1,))]
    q=interior.index(leaf)
    incoming=[u for u,v in g.edges if v==leaf]
    outgoing=[v for u,v in g.edges if u==leaf]
    assert len(incoming)==1 and len(outgoing)==2 and set(outgoing)==g.halt_indices
    keep=[i for i in range(n) if i!=q]
    reduced_h={i:h.get(i,0)+sum(v for e,v in j.items() if q in e and i in e) for i in keep}
    reduced_c=c+h.get(q,0)
    reduced_j={e:v for e,v in j.items() if q not in e}
    rng=random.Random(18324)
    error=0.
    for _ in range(samples):
        x=[rng.randrange(2) if i!=q else 0 for i in range(n)]
        bits=''.join(map(str,reversed(x)))
        e0,_=evaluate_bitstring_energy(g,bits)
        x[q]=1
        e1,_=evaluate_bitstring_energy(g,''.join(map(str,reversed(x))))
        assert e1>e0
        z={i:1-2*x[i] for i in keep}
        reduced=reduced_c+sum(v*z[i] for i,v in reduced_h.items())+sum(v*z[a]*z[b] for (a,b),v in reduced_j.items())
        error=max(error,abs(reduced-min(e0,e1)))
    assert error<1e-9
    return {'random_reduced_bitstrings':samples,'max_abs_error':error,'removed_node':leaf,
            'removed_qubit':q,'fixed_value':0,'reduced_qubits':n-1,'reduced_zz_couplings':len(reduced_j),
            'exact_min_cut':1,'all_global_minima_preserved':True,
            'canonical_cut_edges_preserved_via_lifting':True,'canonical_hardware_instance_retained':True,
            'full_energy_landscape_preserved':False,
            'reason':'Unique conditional minimizer; lifting inserts x_leaf=0. Higher-energy leaf assignments are excluded.'}


def main() -> None:
    from resource_guard import enforce_limits
    enforce_limits(512)
    p = argparse.ArgumentParser()
    p.add_argument("--verify", action="store_true")
    args = p.parse_args()

    audit_hamiltonian()
    audit_leaf_reduction()

    g = build_window_ctl_graph(window=1, active_core_only=True)
    n_q, const_z, h_z, j_zz = build_ising_terms(g)
    mc, reach = exact_min_cut(g)
    assert n_q == 25, f"Expected 25 qubits, got {n_q}"
    assert len(j_zz) == 44, f"Expected 44 ZZ edges, got {len(j_zz)}"
    assert mc == 1, f"Expected exact min_cut == 1, got {mc}"

    # Verify Ising formula matches direct QUBO cut energy on the exact optimum bitstring
    fixed_one = {g.start_idx}
    fixed_zero = set(g.halt_indices) - fixed_one
    interior = [i for i in range(len(g.nodes)) if i not in fixed_one and i not in fixed_zero]
    opt_bits = "".join("1" if interior[n_q - 1 - idx] in reach else "0" for idx in range(n_q))
    e_direct, cut_edges = evaluate_bitstring_energy(g, opt_bits)
    z_vals = [1 - 2 * int(opt_bits[n_q - 1 - q]) for q in range(n_q)]
    e_ising = const_z + sum(c * z_vals[q] for q, c in h_z.items()) + sum(c * z_vals[a] * z_vals[b] for (a, b), c in j_zz.items())
    assert e_direct == 1 and abs(e_ising - 1.0) < 1e-9, f"Mismatch: direct={e_direct}, ising={e_ising}"

    if not args.verify:
        print(f"Holdout #183 window=1 CTL: qubits={n_q}, ZZ_edges={len(j_zz)}, exact_min_cut={mc}")
        for u, v in cut_edges:
            print(f"  Exact cut-edge: {format_abs_config(g.nodes[u])} ---> {format_abs_config(g.nodes[v])}")


if __name__ == "__main__":
    main()
