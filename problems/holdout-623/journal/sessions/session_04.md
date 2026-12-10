# Session 04 — Harmless-Underflow Trichotomy, Universal 2-Era Growth & Unconditional CTL Impossibility

## Goals Addressed
1. Extend harmless-underflow recovery (`6x₁ + 6 ≤ d₁`) to era-level halting analysis and characterize the exact arithmetic trichotomy at `a = 0`.
2. Establish sharp universal multi-era exponential mass growth without zero-underflow assumptions and compute the exact backward `eraNext` halting basin on bounded mass domains.
3. Test stateful automata (Two-DFA CTL, MSB base-3 prefixes, binary/ternary digit sums, 2-adic valuations) along the specific orbit of `evenStart = .D 0 7` and prove exact structural obstructions where applicable.

## Key Mathematical Discoveries & Lean 4 Formalizations (`formal/Holdout623/GrowthAndAutomata.lean`)
1. **Exact $v_3(b + 1)$ Trichotomy & Zero Harmless Underflows in Halting Eras**:
   - Proved `drainB_zero_pow3_mul_reduce` and `drainB_zero_pow3_trichotomy`: writing $b + 1 = 3^m u$ ($3 \nmid u$) classifies `drainB 0 b d` into harmless completion ($u = 1$), fatal halt ($u \equiv 2 \pmod 3$), or immediate bounce-back recovery to `drainB 1 q d''` ($u \ge 4, u \equiv 1 \pmod 3$).
   - Proved `eraNext_eq_some_of_harmless_underflow`, `cascadeRun_eq_none_imp_pure_zero_underflow`, and `eraNext_eq_none_imp_noUnderflowAt`: harmless underflows land directly in the Turnaround cone (`IsCascadeState = false`), so **zero harmless underflows can ever occur anywhere inside a halting era**.
   - Proved `garden_of_eden_zero_zero` and `evenStart_unique_predecessor` (`.D 0 0` is the unique predecessor of `.D 0 7` and is globally Garden-of-Eden).
2. **Universal $Q$-Monotonicity & Sharp 2-Era Exponential Growth**:
   - Proved `drainB_two_a_add_d_ge` ($2a + 3b + d \le 2a' + d'$ across all micro-steps including harmless underflows), `eraNext_turnaround_bounds`, `eraNext_two_step_exponential_growth` ($3\,\mathrm{evenMass}(s_0) + 15 \le 2\,\mathrm{evenMass}(s_2)$), and `era_even_steps_exp_growth` ($3^k M_0 \le 2^k M_{2k}$).
3. **Universal 2D Halting Density & Unconditional Impossibility of Two-DFA CTL Certificates (`FAIL-008`)**:
   - Proved `exists_halt_mod_pow3` and `halt1_dense_mod2D`: 1-step halting states populate every $(r_x \bmod M, r_d \bmod M)$ congruence class arbitrarily far out ($x \ge N, d \ge N$).
   - Proved `orbit_reaches_large_both_of_nonhalt`, `ctlCheck_target_eq_false`, and `ctlCheck_target568_eq_false`: **no** Two-DFA regular closed tape language certificate (`BusyBeaver.CtlCert.ctlCheck`) of any finite state count $(n_L, n_R) \in \mathbb{N}^2$ exists for either `#623` or `#568`.
4. **Reproducible Probes (`experiments/automata_and_basin_probe.py`, `experiments/msb_and_close_approach_probe.py`)**:
   - Computed exact backward `eraNext` basin up to $M \le 8000$ (`9,954 / 5,341,333 = 0.186%` turnaround states, contracting by $\approx 1/2$ per backward era) and verified specific-orbit saturation of MSB base-3 prefixes (`72/72` for $k=2$), digit sums (`36/36` mod 6, `81/81` mod 9), and reciprocal-linear close-approach scaling $t \cdot |2x_t - d_t| / M_t \ge 0.097$ across $10 \le t \le 4000$.
