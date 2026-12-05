import Holdout623.Parity

namespace Holdout623

open BusyBeaver
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

/-! ## Mass Conservation Law and Strict Lyapunov Acyclicity -/

/-- **Theorem (`THM-MASS-CONSERVATION` for `evalA`)**:
Whenever `evalA a k m = some (a', b', d')`, `2 * a' + 3 * b' + d'` equals either
`2 * a + k + m` (no underflow) or `2 * a + k + m - 1` (underflow at `a = 0, k % 3 = 1`). -/
theorem evalA_mass_conservation (a : ℕ) : ∀ (k m a' b' d' : ℕ),
    evalA a k m = some (a', b', d') →
    (2 * a' + 3 * b' + d' = 2 * a + k + m) ∨
    (2 * a' + 3 * b' + d' + 1 = 2 * a + k + m) := by
  induction a with
  | zero =>
    intro k m a' b' d' hev
    rw [evalA] at hev
    simp only [↓reduceIte] at hev
    split_ifs at hev with h2 h0
    · injection hev with hp
      rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
      rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
      left; omega
    · injection hev with hp
      rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
      rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
      right; omega
  | succ a ih =>
    intro k m a' b' d' hev
    rw [evalA] at hev
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hev
    split_ifs at hev with h2 h0
    · injection hev with hp
      rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
      rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
      left; omega
    · injection hev with hp
      rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
      rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
      left; omega
    · have hk1 : k % 3 = 1 := by omega
      rcases ih (k / 3) (m + 2 * (k / 3) + 3) a' b' d' hev with h_exact | h_under
      · left; omega
      · right; omega

/-- Non-strict mass lower bound `2 * a' + d' ≥ 2 * a + 3 * b + d` for all `b : ℕ`. -/
theorem drainB_mass_ge_zero (b : ℕ) : ∀ (a d a' d' : ℕ),
    drainB a b d = some (.D a' d') →
    2 * a' + d' ≥ 2 * a + 3 * b + d := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a d a' d' hdr
    rw [drainB] at hdr
    split_ifs at hdr with hb0
    · injection hdr with hs
      cases hs
      omega
    · rcases hev : evalA a (b - 1) (d + 2 * b + 3) with _ | ⟨a₁, b₁, d₁⟩
      · rw [hev] at hdr
        cases hdr
      · rw [hev, Option.bind_some] at hdr
        dsimp only at hdr
        split_ifs at hdr with hlt
        have hm := evalA_mass_conservation a (b - 1) (d + 2 * b + 3) a₁ b₁ d₁ hev
        have hih := ih b₁ hlt a₁ d₁ a' d' hdr
        omega

/-- Strict mass lower bound `2 * a' + d' ≥ 2 * a + 3 * b + d + 1` whenever `b ≥ 1`. -/
theorem drainB_mass_ge_pos {b a d a' d' : ℕ}
    (hb : b ≥ 1) (hdr : drainB a b d = some (.D a' d')) :
    2 * a' + d' ≥ 2 * a + 3 * b + d + 1 := by
  rw [drainB] at hdr
  have hb0 : ¬ (b = 0) := by omega
  simp only [hb0, ↓reduceIte] at hdr
  rcases hev : evalA a (b - 1) (d + 2 * b + 3) with _ | ⟨a₁, b₁, d₁⟩
  · rw [hev] at hdr
    cases hdr
  · rw [hev, Option.bind_some] at hdr
    dsimp only at hdr
    split_ifs at hdr with hlt
    have hm := evalA_mass_conservation a (b - 1) (d + 2 * b + 3) a₁ b₁ d₁ hev
    have hih := drainB_mass_ge_zero b₁ a₁ d₁ a' d' hdr
    omega

/-- **Theorem (`THM-STRICT-LYAPUNOV`)**:
Every defined transition of `highLevelNext` strictly increases `M(a, d) = 2 * a + d` by at least 5:
`2 * a' + d' ≥ 2 * a + d + 5`. -/
theorem highLevelNext_mass_strict_mono {a d a' d' : ℕ}
    (hnext : highLevelNext (.D a d) = some (.D a' d')) :
    2 * a' + d' ≥ 2 * a + d + 5 := by
  dsimp [highLevelNext] at hnext
  split_ifs at hnext with h1 h2 h3 h4 h5 h6 h7
  · have hm := drainB_mass_ge_pos (by decide) hnext
    omega
  · injection hnext with hs
    cases hs
    omega
  · have hm := drainB_mass_ge_pos (by omega) hnext
    omega
  · have hm := drainB_mass_ge_pos (by omega) hnext
    omega
  · have hm := drainB_mass_ge_pos (by omega) hnext
    omega
  · have ha2 : a ≥ 2 := by omega
    have hm := drainB_mass_ge_pos (by omega) hnext
    omega
  · have ha2 : a ≥ 2 := by omega
    have had : a ≤ d := by omega
    rcases hev : evalA (d + 1 - a) a (2 * a + 5) with _ | ⟨a₁, b₁, d₁⟩
    · rw [hev] at hnext
      cases hnext
    · rw [hev, Option.bind_some] at hnext
      have hm1 := evalA_mass_conservation (d + 1 - a) a (2 * a + 5) a₁ b₁ d₁ hev
      have hm2 := drainB_mass_ge_zero b₁ a₁ d₁ a' d' hnext
      omega

private theorem iterate_bind_hl_none (n : ℕ) :
    (Option.bind · highLevelNext)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Option.bind_none, ih]

/-- Exact `n`-step lower bound `2 * a₂ + d₂ ≥ 2 * a₁ + d₁ + 5 * n` along `highLevelNext`. -/
theorem highLevel_reachesIn_mass_growth : ∀ {n : ℕ} {a₁ d₁ a₂ d₂ : ℕ},
    CollatzReachesIn highLevelNext n (.D a₁ d₁) (.D a₂ d₂) →
    2 * a₂ + d₂ ≥ 2 * a₁ + d₁ + 5 * n
  | 0, _, _, _, _, h => by
    simp only [CollatzReachesIn, Function.iterate_zero, id_eq, Option.some.injEq] at h
    injection h with ha hd
    omega
  | n + 1, a₁, d₁, a₂, d₂, h => by
    unfold CollatzReachesIn at h
    rw [Function.iterate_succ_apply, Option.bind_some] at h
    rcases hnext : highLevelNext (.D a₁ d₁) with _ | ⟨a', d'⟩
    · rw [hnext, iterate_bind_hl_none] at h
      cases h
    · rw [hnext] at h
      have hstep := highLevelNext_mass_strict_mono hnext
      have hih := highLevel_reachesIn_mass_growth h
      omega

/-- **Corollary (`COR-NO-PERIODIC-CYCLES`)**:
`highLevelNext` has no closed cycles of any positive length from any configuration `s`. -/
theorem highLevelNext_acyclic (s : HighLevelState) :
    ¬ CollatzReachesPlus highLevelNext s s := by
  rcases s with ⟨a, d⟩
  rintro ⟨n, hn_pos, hreach⟩
  have hgrow := highLevel_reachesIn_mass_growth hreach
  omega

end Holdout623
