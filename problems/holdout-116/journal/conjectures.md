# Conjectures — BB(6) Holdout #116

- **`CONJ-001`** `[CONJECTURE]`: Every state reachable from `C0(0, 3)` has even `a`, and every reachable `C1` state has odd `c`. Brute-force closure fails for the naive parity predicate (`experiments/invsearch2.py`): `C1(a, b, c)` exits to `C0` with odd `a` exactly where the matching `C0(a, b)` would halt. So the invariant is equivalent to the absence of that coincidence and cannot be proved by parity alone.
- **`CONJ-002`** `[CONJECTURE]`: The machine halts iff some doubling chain ends exactly on the edge `b = 2a + 1`. Halting starts from `C0(0, B)` are `B = 2^(n+3) - 2n - 7`, a power-of-two coincidence like the `POW` criteria of Problems S2 and S4.
