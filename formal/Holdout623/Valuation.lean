import Holdout623.Era

/-!
# Valuation Congruences, Global Finite Branching & Universal Modular Surjectivity

This module investigates 2-adic/3-adic valuation structure, global Archimedean preimage bounds, and
modular/profinite separation for BB(6) Holdout #623 (`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA`):

1. **Exact 2-Adic Sublattice Congruences (`theta_mod_four_law`)**:
   Across all `b : ℕ`, `(theta b + 2 * b + 2 * roundsL b) % 4 = 0`
   (equivalently `theta b ≡ 2 * (roundsL b - b) [MOD 4]`), characterizing the exact index-8 2-adic
   sublattice cut out by `(b, theta b, deltaA b, roundsL b)` alongside
   `theta b = 2 * roundsL b - 2 * deltaA b` and `deltaA b ≡ b (mod 2)`.
2. **Global Archimedean Finite-Branching Bound (`predecessor_no_underflow_of_lt_cone`,
   `evenNext_unique_predecessor_per_cone_of_lt`)**:
   Every state `.D x' d'` (halting or non-halting) outside the post-underflow recovery cone
   (`d' < 6 * x' + 6` and `d' ≠ 14`) admits *zero* underflowing predecessors and has **at most one
   Cascade predecessor and at most one Turnaround predecessor** across all of `EvenState`
   (global in-degree `≤ 2`).
3. **Universal 2D Modular / Profinite Surjectivity Obstruction (`psi_surjective_mod`,
   `tauCas_surjective_mod`, `evenNext_surjective_mod2D`)**:
   Using `{1, 3}`-ternary digit perturbations (`Δ_i ψ = 2 * (3 ^ (i + 1) - 2)`), multiplicative
   orders of `3 mod Q`, and pure-`Nat` pigeonhole surjectivity, we prove that `psi`, `tauCas`, and
   zero-underflow `evenNext` hit **every** 2D residue class `(x' % M₁, d' % M₂)` for **all** moduli
   `M₁, M₂ ≥ 1`. Consequently, **no pure modular or `p`-adic congruence invariant on `EvenState`
   modulo any integer `M ≥ 1` can separate reachable states from halting targets** (`FAIL-006`).
-/

namespace Holdout623

open BusyBeaver
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

/-! ## 1. Exact 2-Adic Sublattice Congruences -/

/-- **Theorem (`THM-2ADIC-THETA-MOD4`)**:
For every `b : ℕ`, `(theta b + 2 * b + 2 * roundsL b) % 4 = 0`
(equivalently `theta b ≡ 2 * (roundsL b - b) [MOD 4]`). Together with
`theta b = 2 * roundsL b - 2 * deltaA b` and `deltaA b ≡ b (mod 2)`, this cuts out the exact
2-adic sublattice of `(b, theta b, deltaA b, roundsL b)`. -/
theorem theta_mod_four_law (b : ℕ) :
    (theta b + 2 * b + 2 * roundsL b) % 4 = 0 := by
  have hmc := theta_eq_two_roundsL_sub_deltaA b
  have hdp := deltaA_parity b
  generalize theta b = th at hmc ⊢
  generalize roundsL b = L at hmc ⊢
  generalize deltaA b = da at hmc hdp
  omega

/-! ## 2. Global Archimedean Finite-Branching Bound (`d' < 6 * x' + 6`) -/

/-- **Theorem (`THM-LT-CONE-NO-UNDERFLOW-PREDECESSOR`)**:
Any state `.D x' d'` (halting or non-halting) with `d' < 6 * x' + 6` lies strictly outside the
post-underflow recovery cone `6 * x' + 6 ≤ d'`, so *every* predecessor `s₀` with
`evenNext s₀ = some (.D x' d')` executes with zero internal underflows (`NoUnderflowAt s₀`). -/
theorem predecessor_no_underflow_of_lt_cone {s₀ : EvenState} {x' d' : ℕ}
    (hlt : d' < 6 * x' + 6)
    (hstep : evenNext s₀ = some (.D x' d')) :
    NoUnderflowAt s₀ := by
  by_contra hunder
  rcases s₀ with ⟨x₀, d₀⟩
  unfold NoUnderflowAt at hunder
  dsimp only at hunder
  dsimp [evenNext] at hstep
  split_ifs at hunder hstep with h1 h2 h3 h4
  · exact hunder trivial
  · have hge := (drainBEven_post_underflow_safe (by omega) (by omega) hstep).1
    omega
  · have hge := (drainBEven_post_underflow_safe (by omega) (by omega) hstep).1
    omega
  · have hge := (drainBEven_post_underflow_safe (by omega) (by omega) hstep).1
    omega
  · have hge := (drainBEven_post_underflow_safe (by omega) (by omega) hstep).1
    omega

private theorem eq_of_drainBEven_noUnderflow_gen {α₁ α₂ β₁ β₂ δ x' d' : ℕ}
    (hp₁ : α₁ % 2 = β₁ % 2) (hp₂ : α₂ % 2 = β₂ % 2)
    (hm₁ : minA β₁ ≤ α₁) (hm₂ : minA β₂ ≤ α₂)
    (hpar_β : β₁ % 2 = β₂ % 2)
    (hs₁ : drainBEven α₁ β₁ δ = some (.D x' d'))
    (hs₂ : drainBEven α₂ β₂ δ = some (.D x' d')) :
    α₁ = α₂ ∧ β₁ = β₂ := by
  unfold drainBEven at hs₁ hs₂
  obtain ⟨hdr₁, hnn₁, _⟩ := drainB_eq_of_ge_minA β₁ α₁ δ hm₁
  obtain ⟨hdr₂, hnn₂, _⟩ := drainB_eq_of_ge_minA β₂ α₂ δ hm₂
  rw [hdr₁] at hs₁; rw [hdr₂] at hs₂
  simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₁ hs₂
  have hβ_eq : β₁ = β₂ := psi_injective_of_parity hpar_β (by omega)
  subst hβ_eq
  have hd_par := deltaA_parity β₁
  generalize deltaA β₁ = del at hs₁ hs₂ hnn₁ hnn₂ hd_par
  exact ⟨by omega, rfl⟩

/-- **Theorem (`THM-GLOBAL-INDEGREE-LE-TWO-OUTSIDE-RECOVERY-CONE`)**:
Every state `.D x' d'` (halting or non-halting) satisfying `d' < 6 * x' + 6` and `d' ≠ 14`
— which includes the *entire* Cascade cone and every Turnaround state with `d' < 6 * x' + 6` —
has **at most one Cascade predecessor and at most one Turnaround predecessor** across all of
`EvenState` (hence global in-degree `≤ 2`). -/
theorem evenNext_unique_predecessor_per_cone_of_lt {x' d' x₁ d₁ x₂ d₂ : ℕ}
    (hlt : d' < 6 * x' + 6)
    (hd14 : d' ≠ 14)
    (hs₁ : evenNext (.D x₁ d₁) = some (.D x' d'))
    (hs₂ : evenNext (.D x₂ d₂) = some (.D x' d'))
    (hcone : IsCascadeState (.D x₁ d₁) = IsCascadeState (.D x₂ d₂)) :
    x₁ = x₂ ∧ d₁ = d₂ := by
  have hno₁ := predecessor_no_underflow_of_lt_cone hlt hs₁
  have hno₂ := predecessor_no_underflow_of_lt_cone hlt hs₂
  have hcone_iff :
      ((d₁ % 2 = 1 ∧ 2 * x₁ ≥ d₁ + 5) ∨ (d₁ % 2 = 0 ∧ 2 * x₁ ≥ d₁ + 2)) ↔
      ((d₂ % 2 = 1 ∧ 2 * x₂ ≥ d₂ + 5) ∨ (d₂ % 2 = 0 ∧ 2 * x₂ ≥ d₂ + 2)) := by
    dsimp [IsCascadeState] at hcone
    rcases Nat.mod_two_eq_zero_or_one d₁ with hd10 | hd11 <;>
      rcases Nat.mod_two_eq_zero_or_one d₂ with hd20 | hd21
    · simp [hd10, hd20] at hcone ⊢; omega
    · simp [hd10, hd21] at hcone ⊢; omega
    · simp [hd11, hd20] at hcone ⊢; omega
    · simp [hd11, hd21] at hcone ⊢; omega
  have hpar₁ : d' % 2 = (if (d₁ % 2 = 1 ∧ 2 * x₁ ≥ d₁ + 5) ∨ (d₁ % 2 = 0 ∧ 2 * x₁ ≥ d₁ + 2)
      then d₁ % 2 else 1 - d₁ % 2) := by
    unfold NoUnderflowAt at hno₁; dsimp only at hno₁
    dsimp [evenNext] at hs₁
    split_ifs at hno₁ hs₁ with ha₁ ha₂ ha₃ ha₄
    · simp only [Option.some.injEq, EvenState.D.injEq] at hs₁; exact absurd hs₁.2.symm hd14
    · unfold drainBEven at hs₁
      rw [(drainB_eq_of_ge_minA _ _ _ hno₁).1] at hs₁
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₁
      have hp := psi_parity (d₁ + 3)
      have hd_eq := hs₁.2; clear hs₁ hno₁
      generalize psi (d₁ + 3) = p at hd_eq hp
      split_ifs <;> omega
    · unfold drainBEven at hs₁
      rw [(drainB_eq_of_ge_minA _ _ _ hno₁).1] at hs₁
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₁
      have hp := psi_parity (2 * x₁ - 1)
      have hd_eq := hs₁.2; clear hs₁ hno₁
      generalize psi (2 * x₁ - 1) = p at hd_eq hp
      split_ifs <;> omega
    · unfold drainBEven at hs₁
      rw [(drainB_eq_of_ge_minA _ _ _ hno₁).1] at hs₁
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₁
      have hp := psi_parity (d₁ + 2)
      have hd_eq := hs₁.2; clear hs₁ hno₁
      generalize psi (d₁ + 2) = p at hd_eq hp
      split_ifs <;> omega
    · unfold drainBEven at hs₁
      rw [(drainB_eq_of_ge_minA _ _ _ hno₁).1] at hs₁
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₁
      have hp := psi_parity (2 * x₁ + 1)
      have hd_eq := hs₁.2; clear hs₁ hno₁
      generalize psi (2 * x₁ + 1) = p at hd_eq hp
      split_ifs <;> omega
  have hpar₂ : d' % 2 = (if (d₂ % 2 = 1 ∧ 2 * x₂ ≥ d₂ + 5) ∨ (d₂ % 2 = 0 ∧ 2 * x₂ ≥ d₂ + 2)
      then d₂ % 2 else 1 - d₂ % 2) := by
    unfold NoUnderflowAt at hno₂; dsimp only at hno₂
    dsimp [evenNext] at hs₂
    split_ifs at hno₂ hs₂ with hb₁ hb₂ hb₃ hb₄
    · simp only [Option.some.injEq, EvenState.D.injEq] at hs₂; exact absurd hs₂.2.symm hd14
    · unfold drainBEven at hs₂
      rw [(drainB_eq_of_ge_minA _ _ _ hno₂).1] at hs₂
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₂
      have hp := psi_parity (d₂ + 3)
      have hd_eq := hs₂.2; clear hs₂ hno₂
      generalize psi (d₂ + 3) = p at hd_eq hp
      split_ifs <;> omega
    · unfold drainBEven at hs₂
      rw [(drainB_eq_of_ge_minA _ _ _ hno₂).1] at hs₂
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₂
      have hp := psi_parity (2 * x₂ - 1)
      have hd_eq := hs₂.2; clear hs₂ hno₂
      generalize psi (2 * x₂ - 1) = p at hd_eq hp
      split_ifs <;> omega
    · unfold drainBEven at hs₂
      rw [(drainB_eq_of_ge_minA _ _ _ hno₂).1] at hs₂
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₂
      have hp := psi_parity (d₂ + 2)
      have hd_eq := hs₂.2; clear hs₂ hno₂
      generalize psi (d₂ + 2) = p at hd_eq hp
      split_ifs <;> omega
    · unfold drainBEven at hs₂
      rw [(drainB_eq_of_ge_minA _ _ _ hno₂).1] at hs₂
      simp only [Option.map_some, Option.some.injEq, EvenState.D.injEq] at hs₂
      have hp := psi_parity (2 * x₂ + 1)
      have hd_eq := hs₂.2; clear hs₂ hno₂
      generalize psi (2 * x₂ + 1) = p at hd_eq hp
      split_ifs <;> omega
  unfold NoUnderflowAt at hno₁ hno₂; dsimp only at hno₁ hno₂
  dsimp [evenNext] at hs₁ hs₂
  split_ifs at hno₁ hs₁ with ha₁ ha₂ ha₃ ha₄ <;>
    split_ifs at hno₂ hs₂ with hb₁ hb₂ hb₃ hb₄
  all_goals
    try (simp only [Option.some.injEq, EvenState.D.injEq] at hs₁; exact absurd hs₁.2.symm hd14)
    try (simp only [Option.some.injEq, EvenState.D.injEq] at hs₂; exact absurd hs₂.2.symm hd14)
  · obtain ⟨hα, hβ⟩ := eq_of_drainBEven_noUnderflow_gen (by clear hno₁ hno₂ hs₁ hs₂; omega)
      (by clear hno₁ hno₂ hs₁ hs₂; omega) hno₁ hno₂ (by clear hno₁ hno₂ hs₁ hs₂; omega) hs₁ hs₂
    omega
  · exfalso; clear hno₁ hno₂ hs₁ hs₂; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; clear hno₁ hno₂ hs₁ hs₂; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; clear hno₁ hno₂ hs₁ hs₂; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; clear hno₁ hno₂ hs₁ hs₂; split_ifs at hpar₁ hpar₂ <;> omega
  · obtain ⟨hα, hβ⟩ := eq_of_drainBEven_noUnderflow_gen (by clear hno₁ hno₂ hs₁ hs₂; omega)
      (by clear hno₁ hno₂ hs₁ hs₂; omega) hno₁ hno₂ (by clear hno₁ hno₂ hs₁ hs₂; omega) hs₁ hs₂
    omega
  · exfalso; clear hno₁ hno₂ hs₁ hs₂; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; clear hno₁ hno₂ hs₁ hs₂; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; clear hno₁ hno₂ hs₁ hs₂; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; clear hno₁ hno₂ hs₁ hs₂; split_ifs at hpar₁ hpar₂ <;> omega
  · obtain ⟨hα, hβ⟩ := eq_of_drainBEven_noUnderflow_gen (by clear hno₁ hno₂ hs₁ hs₂; omega)
      (by clear hno₁ hno₂ hs₁ hs₂; omega) hno₁ hno₂ (by clear hno₁ hno₂ hs₁ hs₂; omega) hs₁ hs₂
    omega
  · exfalso; clear hno₁ hno₂ hs₁ hs₂; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; clear hno₁ hno₂ hs₁ hs₂; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; clear hno₁ hno₂ hs₁ hs₂; split_ifs at hpar₁ hpar₂ <;> omega
  · exfalso; clear hno₁ hno₂ hs₁ hs₂; split_ifs at hpar₁ hpar₂ <;> omega
  · obtain ⟨hα, hβ⟩ := eq_of_drainBEven_noUnderflow_gen (by clear hno₁ hno₂ hs₁ hs₂; omega)
      (by clear hno₁ hno₂ hs₁ hs₂; omega) hno₁ hno₂ (by clear hno₁ hno₂ hs₁ hs₂; omega) hs₁ hs₂
    omega

/-! ## 3. Universal 2D Profinite / Modular Surjectivity Obstruction -/

private def vAllDistinct : List ℕ → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ vAllDistinct xs

private theorem vLength_erase_of_mem {a : ℕ} : ∀ {l : List ℕ}, a ∈ l → l.length = (l.erase a).length + 1
  | [], h => nomatch h
  | b :: bs, h => by
    rw [List.erase_cons]
    by_cases hab : b == a
    · simp [hab]
    · simp only [hab, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hne : a ≠ b := by intro heq; subst heq; simp at hab
      have hmem : a ∈ bs := by
        rcases List.mem_cons.mp h with rfl | hm
        · exact absurd rfl hne
        · exact hm
      have ih := vLength_erase_of_mem hmem
      omega

private theorem vMem_erase_of_ne {a x : ℕ} (hne : x ≠ a) : ∀ {l : List ℕ}, x ∈ l → x ∈ l.erase a
  | [], h => nomatch h
  | b :: bs, h => by
    rw [List.erase_cons]
    by_cases hab : b == a
    · simp only [hab, ↓reduceIte]
      have hba : b = a := beq_iff_eq.mp hab
      rcases List.mem_cons.mp h with rfl | hm
      · exact absurd hba hne
      · exact hm
    · simp only [hab, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rcases List.mem_cons.mp h with rfl | hm
      · exact Or.inl rfl
      · exact Or.inr (vMem_erase_of_ne hne hm)

private theorem vLength_le_of_allDistinct_subset : ∀ (s t : List ℕ),
    vAllDistinct s → (∀ x ∈ s, x ∈ t) → s.length ≤ t.length
  | [], _, _, _ => Nat.zero_le _
  | a :: s', t, ⟨hnotmem, hdist⟩, hsub => by
    have ha : a ∈ t := hsub a (List.mem_cons_self ..)
    have hlen : t.length = (t.erase a).length + 1 := vLength_erase_of_mem ha
    have hsub' : ∀ x ∈ s', x ∈ t.erase a := by
      intro x hx
      have hne : x ≠ a := by intro heq; subst heq; exact hnotmem hx
      exact vMem_erase_of_ne hne (hsub x (List.mem_cons_of_mem a hx))
    have ih := vLength_le_of_allDistinct_subset s' (t.erase a) hdist hsub'
    simp only [List.length_cons]
    omega

private def descMap (f : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => f k :: descMap f k

private theorem descMap_length (f : ℕ → ℕ) : ∀ n, (descMap f n).length = n
  | 0 => rfl
  | k + 1 => by simp [descMap, descMap_length f k]

private theorem mem_descMap_iff {f : ℕ → ℕ} {x : ℕ} : ∀ {n}, x ∈ descMap f n ↔ ∃ i < n, f i = x
  | 0 => by simp [descMap]
  | k + 1 => by
    simp only [descMap, List.mem_cons, mem_descMap_iff]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨k, by omega, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases eq_or_ne i k with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr ⟨i, by omega, rfl⟩

private theorem descMap_allDistinct_of_inj {f : ℕ → ℕ} : ∀ {n : ℕ},
    (∀ i j, i < j → j < n → f i ≠ f j) → vAllDistinct (descMap f n)
  | 0, _ => trivial
  | k + 1, hinj => by
    refine ⟨?_, descMap_allDistinct_of_inj (fun i j hij hjk => hinj i j hij (by omega))⟩
    intro hmem
    obtain ⟨i, hik, heq⟩ := mem_descMap_iff.mp hmem
    exact hinj i k hik (by omega) heq

private theorem nat_pow3_pos : ∀ n : ℕ, 1 ≤ 3 ^ n
  | 0 => by decide
  | k + 1 => by have h := nat_pow3_pos k; rw [Nat.pow_succ]; omega

private theorem nat_pow3_odd : ∀ n : ℕ, (3 ^ n) % 2 = 1
  | 0 => by decide
  | k + 1 => by have h := nat_pow3_odd k; rw [Nat.pow_succ]; omega

private theorem dvd_sub_of_dvd {g x y : ℕ} (hx : g ∣ x) (hy : g ∣ y) : g ∣ (x - y) := by
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  exact ⟨a - b, (Nat.mul_sub_left_distrib g a b).symm⟩

private theorem mod_eq_imp_dvd_sub {a b Q : ℕ} (hle : a ≤ b) (hmod : a % Q = b % Q) :
    Q ∣ (b - a) := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · simp at hmod; subst hmod; simp
  · have ha := (Nat.div_add_mod a Q).symm
    have hb := (Nat.div_add_mod b Q).symm
    have hrem_lt : b % Q < Q := Nat.mod_lt b (by omega)
    have hdiv_le : a / Q ≤ b / Q := by
      by_contra hgt
      have h1 : b / Q + 1 ≤ a / Q := by omega
      have hmul : Q * (b / Q + 1) ≤ Q * (a / Q) := Nat.mul_le_mul_left Q h1
      have hexp : Q * (b / Q + 1) = Q * (b / Q) + Q := by ring
      omega
    refine ⟨b / Q - a / Q, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    have hmul_le : Q * (a / Q) ≤ Q * (b / Q) := Nat.mul_le_mul_left Q hdiv_le
    omega

private theorem strip3 : ∀ (M : ℕ), 1 ≤ M → ∃ a Q : ℕ, M = 3 ^ a * Q ∧ 1 ≤ Q ∧ Q % 3 ≠ 0 := by
  intro M hM
  induction M using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm3 : m % 3 = 0
    · obtain ⟨a, Q, heq, hQ1, hQ3⟩ := ih (m / 3) (by omega) (by omega)
      refine ⟨a + 1, Q, ?_, hQ1, hQ3⟩
      calc m = 3 * (m / 3) := by omega
        _ = 3 * (3 ^ a * Q) := by rw [heq]
        _ = (3 ^ a * 3) * Q := by ring
        _ = 3 ^ (a + 1) * Q := by rw [← Nat.pow_succ]
    · exact ⟨0, m, by simp, hM, hm3⟩

private theorem coprime_three_pow_of_mod3_ne {Q : ℕ} (hQ3 : Q % 3 ≠ 0) :
    ∀ u : ℕ, Nat.Coprime Q (3 ^ u)
  | 0 => Nat.coprime_one_right Q
  | u + 1 => by
    rw [Nat.pow_succ]
    refine Nat.Coprime.mul_right (coprime_three_pow_of_mod3_ne hQ3 u) ?_
    rw [Nat.Coprime]
    have hd3 : Nat.gcd Q 3 ∣ 3 := Nat.gcd_dvd_right Q 3
    have hdQ : Nat.gcd Q 3 ∣ Q := Nat.gcd_dvd_left Q 3
    have hle : Nat.gcd Q 3 ≤ 3 := Nat.le_of_dvd (by decide) hd3
    have hpos : 1 ≤ Nat.gcd Q 3 := Nat.gcd_pos_of_pos_right Q (by decide)
    rcases (by omega : Nat.gcd Q 3 = 1 ∨ Nat.gcd Q 3 = 2 ∨ Nat.gcd Q 3 = 3) with h1 | h2 | h3
    · exact h1
    · rw [h2] at hd3; rcases hd3 with ⟨k, hk⟩; omega
    · rw [h3] at hdQ; rcases hdQ with ⟨q, hq⟩; omega

private theorem exists_pow3_dvd_sub_one {Q : ℕ} (hQ1 : 1 ≤ Q) (hQ3 : Q % 3 ≠ 0) :
    ∃ P : ℕ, 1 ≤ P ∧ Q ∣ (3 ^ P - 1) := by
  let f : ℕ → ℕ := fun i => (3 ^ i) % Q
  have hnot_inj : ¬ (∀ i j, i < j → j < Q + 1 → f i ≠ f j) := by
    intro hinj
    have hdist := descMap_allDistinct_of_inj hinj
    have hsub : ∀ x ∈ descMap f (Q + 1), x ∈ List.range Q := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_descMap_iff.mp hx
      exact List.mem_range.mpr (Nat.mod_lt _ hQ1)
    have hlen := vLength_le_of_allDistinct_subset (descMap f (Q + 1)) (List.range Q) hdist hsub
    rw [descMap_length, List.length_range] at hlen
    omega
  have hex : ∃ i j, i < j ∧ j < Q + 1 ∧ f i = f j := by
    by_contra hnone
    apply hnot_inj
    intro i j hij hj heq
    exact hnone ⟨i, j, hij, hj, heq⟩
  obtain ⟨u, v, huv, _, hfeq⟩ := hex
  let P := v - u
  refine ⟨P, by omega, ?_⟩
  have hv_eq : v = u + P := by omega
  have hle_pow : 3 ^ u ≤ 3 ^ v := Nat.pow_le_pow_right (by decide) (by omega)
  have hdvd_diff : Q ∣ (3 ^ v - 3 ^ u) := mod_eq_imp_dvd_sub hle_pow hfeq
  have hfac : 3 ^ v - 3 ^ u = 3 ^ u * (3 ^ P - 1) := by
    rw [hv_eq, Nat.pow_add, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hfac] at hdvd_diff
  exact (coprime_three_pow_of_mod3_ne hQ3 u).dvd_of_dvd_mul_left hdvd_diff

private theorem dvd_pow3_mul_sub_one {Q P : ℕ} (hdvd : Q ∣ (3 ^ P - 1)) :
    ∀ s : ℕ, Q ∣ (3 ^ (s * P) - 1)
  | 0 => by simp
  | s + 1 => by
    have ih := dvd_pow3_mul_sub_one hdvd s
    have hmul_eq : (s + 1) * P = s * P + P := Nat.succ_mul s P
    rw [hmul_eq, Nat.pow_add]
    have h1 : 1 ≤ 3 ^ (s * P) := nat_pow3_pos (s * P)
    have h2 : 1 ≤ 3 ^ P := nat_pow3_pos P
    have hsplit : 3 ^ (s * P) * 3 ^ P - 1 = 3 ^ (s * P) * (3 ^ P - 1) + (3 ^ (s * P) - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have hle : 3 ^ (s * P) ≤ 3 ^ (s * P) * 3 ^ P := Nat.le_mul_of_pos_right _ h2
      omega
    rw [hsplit]
    exact Nat.dvd_add (dvd_mul_of_dvd_right hdvd _) ih

/-- Evaluates a `{1, 3}`-ternary digit list (`false ↦ 1`, `true ↦ 3`, LSB at head) from top seed `z0`. -/
def evalWord13 (z0 : ℕ) : List Bool → ℕ
  | [] => z0
  | false :: ds => 3 * evalWord13 z0 ds + 1
  | true :: ds => 3 * evalWord13 z0 ds + 3

private theorem evalWord13_parity (z0 : ℕ) : ∀ ds : List Bool,
    evalWord13 z0 ds % 2 = (z0 + ds.length) % 2
  | [] => by simp [evalWord13]
  | false :: ds => by
    have ih := evalWord13_parity z0 ds
    simp only [evalWord13, List.length_cons]
    omega
  | true :: ds => by
    have ih := evalWord13_parity z0 ds
    simp only [evalWord13, List.length_cons]
    omega

private theorem evalWord13_ge_of_len2 (z0 : ℕ) : ∀ ds : List Bool,
    2 ≤ ds.length → 4 ≤ evalWord13 z0 ds
  | [], h => by simp at h
  | [_], h => by simp at h
  | b0 :: b1 :: ds, _ => by
    have h1 : 1 ≤ evalWord13 z0 (b1 :: ds) := by
      cases b1 <;> simp [evalWord13]
    cases b0
    · dsimp [evalWord13]; omega
    · dsimp [evalWord13]; omega

private theorem evalWord13_flip_bit (z0 : ℕ) (suf : List Bool) : ∀ pre : List Bool,
    evalWord13 z0 (pre ++ true :: suf) =
      evalWord13 z0 (pre ++ false :: suf) + 2 * 3 ^ pre.length
  | [] => by simp [evalWord13]
  | false :: pre => by
    have ih := evalWord13_flip_bit z0 suf pre
    simp only [List.cons_append, evalWord13, List.length_cons, Nat.pow_succ]
    omega
  | true :: pre => by
    have ih := evalWord13_flip_bit z0 suf pre
    simp only [List.cons_append, evalWord13, List.length_cons, Nat.pow_succ]
    omega

private theorem theta_evalWord13_flip_bit (z0 : ℕ) (suf : List Bool) : ∀ pre : List Bool,
    theta (evalWord13 z0 (pre ++ true :: suf)) + 4 =
      theta (evalWord13 z0 (pre ++ false :: suf))
  | [] => by
    simp only [List.nil_append, evalWord13, theta_3j3, theta_3j1]
  | false :: pre => by
    have ih := theta_evalWord13_flip_bit z0 suf pre
    simp only [List.cons_append, evalWord13, theta_3j1]
    omega
  | true :: pre => by
    have ih := theta_evalWord13_flip_bit z0 suf pre
    simp only [List.cons_append, evalWord13, theta_3j3]
    exact ih

private theorem psi_evalWord13_flip_bit (z0 : ℕ) (pre suf : List Bool) :
    psi (evalWord13 z0 (pre ++ true :: suf)) =
      psi (evalWord13 z0 (pre ++ false :: suf)) + 2 * (3 ^ (pre.length + 1) - 2) := by
  unfold psi
  have hb := evalWord13_flip_bit z0 suf pre
  have hth := theta_evalWord13_flip_bit z0 suf pre
  have hp : 1 ≤ 3 ^ pre.length := nat_pow3_pos pre.length
  have hpow : 3 ^ (pre.length + 1) = 3 * 3 ^ pre.length := by rw [Nat.pow_succ]; ring
  omega

private def blockTail (P : ℕ) : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, 0 => (false :: List.replicate (P - 1) false) ++ blockTail P k 0
  | k + 1, t + 1 => (true :: List.replicate (P - 1) false) ++ blockTail P k t

private theorem blockTail_length {P : ℕ} (hP : 1 ≤ P) : ∀ k t,
    (blockTail P k t).length = k * P
  | 0, _ => by simp [blockTail]
  | k + 1, 0 => by
    simp only [blockTail, List.length_append, List.length_cons, List.length_replicate,
      blockTail_length hP k 0]
    have : (P - 1 + 1) = P := by omega
    rw [this, Nat.succ_mul]; omega
  | k + 1, t + 1 => by
    simp only [blockTail, List.length_append, List.length_cons, List.length_replicate,
      blockTail_length hP k t]
    have : (P - 1 + 1) = P := by omega
    rw [this, Nat.succ_mul]; omega

private theorem blockTail_step_decomp {P : ℕ} (hP : 1 ≤ P) : ∀ k t, t < k →
    ∃ pre suf : List Bool,
      pre.length = t * P ∧
      blockTail P k (t + 1) = pre ++ true :: suf ∧
      blockTail P k t = pre ++ false :: suf
  | 0, _, ht => by omega
  | k + 1, 0, _ => by
    refine ⟨[], List.replicate (P - 1) false ++ blockTail P k 0, by simp, ?_, ?_⟩ <;>
      simp [blockTail]
  | k + 1, t + 1, ht => by
    obtain ⟨pre, suf, hlen, h1, h0⟩ := blockTail_step_decomp hP k t (by omega)
    refine ⟨(true :: List.replicate (P - 1) false) ++ pre, suf, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_replicate, hlen]
      have : P - 1 + 1 = P := by omega
      rw [this, Nat.succ_mul]; omega
    · simp only [blockTail, h1, List.append_assoc]
    · simp only [blockTail, h0, List.append_assoc]

private def wordFamily (P a M t : ℕ) : List Bool :=
  List.replicate ((a + 1) * P) false ++ blockTail P M t

private theorem coprime_linear_surjective {δ M : ℕ} (hM : 1 ≤ M) (hcop : Nat.Coprime δ M)
    (D : ℕ) (hD : D < M) :
    ∃ t < M, (t * δ) % M = D := by
  let f : ℕ → ℕ := fun t => (t * δ) % M
  have hinj : ∀ i j, i < j → j < M → f i ≠ f j := by
    intro i j hij hjM heq
    have hle : i * δ ≤ j * δ := Nat.mul_le_mul_right δ (by omega)
    have hdvd : M ∣ (j * δ - i * δ) := mod_eq_imp_dvd_sub hle heq
    rw [← Nat.sub_mul] at hdvd
    have hdvd_sub : M ∣ (j - i) := hcop.symm.dvd_of_dvd_mul_right hdvd
    have hle_M : M ≤ j - i := Nat.le_of_dvd (by omega) hdvd_sub
    omega
  by_contra hno
  have hnotmem : D ∉ descMap f M := by
    intro hmem
    obtain ⟨t, htM, heq⟩ := mem_descMap_iff.mp hmem
    exact hno ⟨t, htM, heq⟩
  have hdist : vAllDistinct (D :: descMap f M) := ⟨hnotmem, descMap_allDistinct_of_inj hinj⟩
  have hsub : ∀ x ∈ D :: descMap f M, x ∈ List.range M := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact List.mem_range.mpr hD
    · obtain ⟨t, _, rfl⟩ := mem_descMap_iff.mp hmem
      exact List.mem_range.mpr (Nat.mod_lt _ hM)
  have hlen := vLength_le_of_allDistinct_subset (D :: descMap f M) (List.range M) hdist hsub
  rw [List.length_cons, descMap_length, List.length_range] at hlen
  omega

/-- **Theorem (`THM-PSI-UNIVERSAL-MODULAR-SURJECTIVITY`)**:
Despite having Archimedean natural density `≤ 1/3` (`psi b ≥ 3 * b`), `psi : ℕ → ℕ` is
**profinite-surjective onto every parity-matched residue class modulo `2 * M` for ALL `M ≥ 1`**:
for every `M ≥ 1` and `r : ℕ`, there exists `b ≥ 4` with `b % 2 = r % 2` and
`psi b % (2 * M) = r % (2 * M)` (hence `psi b % M = r % M`). -/
theorem psi_surjective_mod (M : ℕ) (hM : 1 ≤ M) (r : ℕ) :
    ∃ b : ℕ, 4 ≤ b ∧ b % 2 = r % 2 ∧ psi b % (2 * M) = r % (2 * M) := by
  obtain ⟨a, Q, hMQ, hQ1, hQ3⟩ := strip3 M hM
  obtain ⟨P, hP1, hdvdP⟩ := exists_pow3_dvd_sub_one hQ1 hQ3
  let Nlen := (a + 1) * P + M * P
  let z0 := (r + Nlen) % 2
  let bSeq : ℕ → ℕ := fun t => evalWord13 z0 (wordFamily P a M t)
  let δ := 3 ^ ((a + 1) * P + 1) - 2
  have hδ_pos : 7 ≤ δ := by
    dsimp [δ]
    have h2 : 2 ≤ (a + 1) * P + 1 := by
      have : 1 ≤ (a + 1) * P := Nat.mul_pos (by omega) hP1
      omega
    have hp : 3 ^ 2 ≤ 3 ^ ((a + 1) * P + 1) := Nat.pow_le_pow_right (by decide) h2
    omega
  have hstep_mod : ∀ s : ℕ,
      (2 * (3 ^ ((a + 1 + s) * P + 1) - 2)) % (2 * M) = (2 * δ) % (2 * M) := by
    intro s
    have hexp : (a + 1 + s) * P + 1 = ((a + 1) * P + 1) + s * P := by ring
    have hpow_mul : 3 ^ ((a + 1 + s) * P + 1) = 3 ^ ((a + 1) * P + 1) * 3 ^ (s * P) := by
      rw [hexp, Nat.pow_add]
    have hdvd_3a : 3 ^ a ∣ 3 ^ ((a + 1) * P + 1) := by
      have ha_le : a ≤ (a + 1) * P + 1 := by
        have h1 : a + 1 ≤ (a + 1) * P := Nat.le_mul_of_pos_right (a + 1) hP1
        omega
      refine ⟨3 ^ ((a + 1) * P + 1 - a), ?_⟩
      rw [← Nat.pow_add, Nat.add_sub_of_le ha_le]
    have hdvd_Q : Q ∣ (3 ^ (s * P) - 1) := dvd_pow3_mul_sub_one hdvdP s
    have hdvd_M : M ∣ 3 ^ ((a + 1) * P + 1) * (3 ^ (s * P) - 1) := by
      rw [hMQ]
      exact mul_dvd_mul hdvd_3a hdvd_Q
    obtain ⟨K, hK⟩ := hdvd_M
    have hbase_ge : 2 ≤ 3 ^ ((a + 1) * P + 1) := by dsimp [δ] at hδ_pos; omega
    have hs_pos : 1 ≤ 3 ^ (s * P) := nat_pow3_pos (s * P)
    have hdiff_eq : 3 ^ ((a + 1 + s) * P + 1) - 2 = δ + M * K := by
      rw [hpow_mul]
      have hdist : 3 ^ ((a + 1) * P + 1) * (3 ^ (s * P) - 1) =
          3 ^ ((a + 1) * P + 1) * 3 ^ (s * P) - 3 ^ ((a + 1) * P + 1) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      rw [hK] at hdist
      have hle_ab : 3 ^ ((a + 1) * P + 1) ≤ 3 ^ ((a + 1) * P + 1) * 3 ^ (s * P) :=
        Nat.le_mul_of_pos_right _ hs_pos
      dsimp [δ]
      generalize 3 ^ ((a + 1) * P + 1) * 3 ^ (s * P) = B at hdist hle_ab ⊢
      generalize 3 ^ ((a + 1) * P + 1) = A at hbase_ge hdist hle_ab ⊢
      generalize M * K = MK at hdist ⊢
      omega
    rw [hdiff_eq]
    have hmul2 : 2 * (δ + M * K) = 2 * δ + K * (2 * M) := by ring
    rw [hmul2, Nat.add_mul_mod_self_right]
  have hpsi_iter : ∀ t ≤ M, psi (bSeq t) % (2 * M) = (psi (bSeq 0) + t * (2 * δ)) % (2 * M) := by
    intro t htM
    induction t with
    | zero => simp
    | succ k ih =>
      have ihk := ih (by omega)
      obtain ⟨pre_t, suf_t, hlen_t, hbt1, hbt0⟩ := blockTail_step_decomp hP1 M k (by omega)
      let fullPre := List.replicate ((a + 1) * P) false ++ pre_t
      have hw1 : wordFamily P a M (k + 1) = fullPre ++ true :: suf_t := by
        dsimp [wordFamily, fullPre]; rw [hbt1, List.append_assoc]
      have hw0 : wordFamily P a M k = fullPre ++ false :: suf_t := by
        dsimp [wordFamily, fullPre]; rw [hbt0, List.append_assoc]
      have hlen_full : fullPre.length = (a + 1 + k) * P := by
        dsimp [fullPre]
        rw [List.length_append, List.length_replicate, hlen_t]
        ring
      have hflip : psi (bSeq (k + 1)) =
          psi (bSeq k) + 2 * (3 ^ ((a + 1 + k) * P + 1) - 2) := by
        dsimp [bSeq]
        rw [hw1, hw0, psi_evalWord13_flip_bit, hlen_full]
      rw [hflip, Nat.add_mod, ihk, hstep_mod k, ← Nat.add_mod]
      have hring : psi (bSeq 0) + k * (2 * δ) + 2 * δ = psi (bSeq 0) + (k + 1) * (2 * δ) := by ring
      rw [hring]
  have hcop : Nat.Coprime δ M := by
    rw [hMQ]
    apply Nat.Coprime.mul_right
    · rw [Nat.Coprime]
      let g := Nat.gcd δ (3 ^ a)
      have hg_δ : g ∣ δ := Nat.gcd_dvd_left δ (3 ^ a)
      have hg_3a : g ∣ 3 ^ a := Nat.gcd_dvd_right δ (3 ^ a)
      have ha_le : a ≤ (a + 1) * P + 1 := by
        have h1 : a + 1 ≤ (a + 1) * P := Nat.le_mul_of_pos_right (a + 1) hP1
        omega
      have h3a_add2 : 3 ^ a ∣ (δ + 2) := by
        have hsub2 : δ + 2 = 3 ^ ((a + 1) * P + 1) := by dsimp [δ] at hδ_pos ⊢; omega
        rw [hsub2]
        refine ⟨3 ^ ((a + 1) * P + 1 - a), ?_⟩
        rw [← Nat.pow_add, Nat.add_sub_of_le ha_le]
      have hg_2 : g ∣ 2 := by
        have hsum : g ∣ (δ + 2) := Nat.dvd_trans hg_3a h3a_add2
        have h2eq : 2 = (δ + 2) - δ := by omega
        rw [h2eq]
        exact dvd_sub_of_dvd hsum hg_δ
      have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by decide) hg_2
      have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right δ (nat_pow3_pos a)
      have hodd3a : (3 ^ a) % 2 = 1 := nat_pow3_odd a
      rcases (by omega : g = 1 ∨ g = 2) with h1 | h2
      · exact h1
      · obtain ⟨q3, hq3⟩ := hg_3a
        rw [h2] at hq3
        rw [hq3] at hodd3a
        omega
    · rw [Nat.Coprime]
      let g := Nat.gcd δ Q
      have hg_δ : g ∣ δ := Nat.gcd_dvd_left δ Q
      have hg_Q : g ∣ Q := Nat.gcd_dvd_right δ Q
      have hQ_sub1 : Q ∣ (δ - 1) := by
        have h1eq : δ - 1 = 3 * (3 ^ ((a + 1) * P) - 1) := by
          dsimp [δ] at hδ_pos ⊢
          have hp1 : 1 ≤ 3 ^ ((a + 1) * P) := nat_pow3_pos ((a + 1) * P)
          have hps : 3 ^ ((a + 1) * P + 1) = 3 * 3 ^ ((a + 1) * P) := by
            rw [Nat.pow_succ]; ring
          omega
        rw [h1eq]
        exact dvd_mul_of_dvd_right (dvd_pow3_mul_sub_one hdvdP (a + 1)) 3
      have hg_1 : g ∣ 1 := by
        have hsub : g ∣ (δ - 1) := Nat.dvd_trans hg_Q hQ_sub1
        have h1eq : 1 = δ - (δ - 1) := by omega
        rw [h1eq]
        exact dvd_sub_of_dvd hg_δ hsub
      exact Nat.eq_one_of_dvd_one hg_1
  have hlen_t : ∀ t, (wordFamily P a M t).length = Nlen := by
    intro t
    dsimp [wordFamily, Nlen]
    rw [List.length_append, List.length_replicate, blockTail_length hP1]
  have hb_par : ∀ t, bSeq t % 2 = r % 2 := by
    intro t
    dsimp [bSeq]
    rw [evalWord13_parity, hlen_t]
    dsimp [z0]
    omega
  have hp0_par : psi (bSeq 0) % 2 = r % 2 := by
    have hp := psi_parity (bSeq 0)
    have hb0 := hb_par 0
    omega
  let diff2M := (r % (2 * M) + 2 * M - psi (bSeq 0) % (2 * M)) % (2 * M)
  have hdiff_even : diff2M % 2 = 0 := by
    dsimp [diff2M]
    have hlt0 : psi (bSeq 0) % (2 * M) < 2 * M := Nat.mod_lt _ (by omega)
    have hmod2_p0 : (psi (bSeq 0) % (2 * M)) % 2 = psi (bSeq 0) % 2 :=
      Nat.mod_mod_of_dvd _ ⟨M, rfl⟩
    have hmod2_r : (r % (2 * M)) % 2 = r % 2 :=
      Nat.mod_mod_of_dvd _ ⟨M, rfl⟩
    have hmod2_d : diff2M % 2 =
        (r % (2 * M) + 2 * M - psi (bSeq 0) % (2 * M)) % 2 :=
      Nat.mod_mod_of_dvd _ ⟨M, rfl⟩
    omega
  have hdiff_lt : diff2M / 2 < M := by
    have hlt : diff2M < 2 * M := Nat.mod_lt _ (by omega)
    omega
  obtain ⟨t, htM, ht_mod⟩ := coprime_linear_surjective hM hcop (diff2M / 2) hdiff_lt
  refine ⟨bSeq t, ?_, hb_par t, ?_⟩
  · dsimp [bSeq]
    apply evalWord13_ge_of_len2
    rw [hlen_t]
    dsimp [Nlen]
    have h1 : 1 ≤ (a + 1) * P := Nat.mul_pos (by omega) hP1
    have h2 : 1 ≤ M * P := Nat.mul_pos hM hP1
    omega
  · rw [hpsi_iter t (by omega)]
    have h2mul : (2 * (t * δ)) % (2 * M) = diff2M := by
      have hdiv := (Nat.div_add_mod (t * δ) M).symm
      rw [ht_mod] at hdiv
      have h2eq : 2 * (t * δ) = (2 * (diff2M / 2)) + (t * δ / M) * (2 * M) := by
        calc 2 * (t * δ) = 2 * (M * (t * δ / M) + diff2M / 2) := by rw [← hdiv]
          _ = (2 * (diff2M / 2)) + (t * δ / M) * (2 * M) := by ring
      rw [h2eq, Nat.add_mul_mod_self_right]
      have h2d : 2 * (diff2M / 2) = diff2M := by omega
      have hlt : diff2M < 2 * M := Nat.mod_lt _ (by omega)
      rw [h2d, Nat.mod_eq_of_lt hlt]
    have hlin : t * (2 * δ) = 2 * (t * δ) := by ring
    rw [hlin, Nat.add_mod, h2mul]
    dsimp [diff2M]
    rw [Nat.add_mod_mod, Nat.mod_add_mod]
    have hlt0 : psi (bSeq 0) % (2 * M) < 2 * M := Nat.mod_lt _ (by omega)
    have hlt_r : r % (2 * M) < 2 * M := Nat.mod_lt _ (by omega)
    have hsum_eq : psi (bSeq 0) % (2 * M) + (r % (2 * M) + 2 * M - psi (bSeq 0) % (2 * M)) =
        r % (2 * M) + 1 * (2 * M) := by omega
    rw [← Nat.mod_add_mod, hsum_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_r]

/-- **Corollary (`THM-TAUCAS-MODULAR-SURJECTIVITY`)**:
The autonomous cascade tripling map `tauCas` is surjective onto every parity-matched residue class
modulo `2 * M` for all `M ≥ 1`. -/
theorem tauCas_surjective_mod (M : ℕ) (hM : 1 ≤ M) (r : ℕ) :
    ∃ d : ℕ, d % 2 = r % 2 ∧ tauCas d % (2 * M) = r % (2 * M) := by
  rcases Nat.mod_two_eq_zero_or_one r with hr0 | hr1
  · let tgt := r + 2 * M - 2
    obtain ⟨b, hb4, hb_par, hpsi_mod⟩ := psi_surjective_mod M hM tgt
    have hb_even : b % 2 = 0 := by dsimp [tgt] at hb_par; omega
    refine ⟨b - 2, by omega, ?_⟩
    have hd_even : (b - 2) % 2 = 0 := by omega
    have htau_eq : tauCas (b - 2) = psi b + 2 := by
      unfold tauCas
      simp [hd_even, show b - 2 + 2 = b by omega]
    rw [htau_eq]
    have h2 : (psi b + 2) % (2 * M) = (tgt + 2) % (2 * M) := by
      rw [Nat.add_mod, hpsi_mod, ← Nat.add_mod]
    rw [h2]
    have htgt2 : tgt + 2 = r + 1 * (2 * M) := by dsimp [tgt]; omega
    rw [htgt2, Nat.add_mul_mod_self_right]
  · let tgt := r + 6 * M - 5
    obtain ⟨b, hb4, hb_par, hpsi_mod⟩ := psi_surjective_mod M hM tgt
    have hb_even : b % 2 = 0 := by dsimp [tgt] at hb_par; omega
    refine ⟨b - 3, by omega, ?_⟩
    have hd_odd : (b - 3) % 2 = 1 := by omega
    have htau_eq : tauCas (b - 3) = psi b + 5 := by
      unfold tauCas
      simp [hd_odd, show b - 3 + 3 = b by omega]
    rw [htau_eq]
    have h5 : (psi b + 5) % (2 * M) = (tgt + 5) % (2 * M) := by
      rw [Nat.add_mod, hpsi_mod, ← Nat.add_mod]
    rw [h5]
    have htgt5 : tgt + 5 = r + 3 * (2 * M) := by dsimp [tgt]; omega
    rw [htgt5, Nat.add_mul_mod_self_right]

/-- **Theorem (`THM-NO-MODULAR-INVARIANT-EXCLUSION`)**:
For *every* pair of positive moduli `M₁, M₂ ≥ 1` and *every* target state `.D x_t d_t : EvenState`
(in particular every halting target), there exists a zero-underflow Cascade configuration `.D x d`
whose 1-step successor `.D x' d'` matches `.D x_t d_t` simultaneously modulo `M₁` and `M₂`:
`x' % M₁ = x_t % M₁ ∧ d' % M₂ = d_t % M₂`.
Hence no modular or `p`-adic congruence partition of `EvenState` can exclude halting targets. -/
theorem evenNext_surjective_mod2D {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (x_t d_t : ℕ) :
    ∃ x d x' d' : ℕ,
      IsCascadeState (.D x d) = true ∧
      NoUnderflowAt (.D x d) ∧
      evenNext (.D x d) = some (.D x' d') ∧
      x' % M₁ = x_t % M₁ ∧
      d' % M₂ = d_t % M₂ := by
  obtain ⟨d, _, htau⟩ := tauCas_surjective_mod M₂ hM₂ d_t
  let x₀ := d + minA (d + 3) + minA (d + 2) + 5
  have hc₀ : IsCascadeState (.D x₀ d) = true := by
    dsimp [IsCascadeState, x₀]
    rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
    · simp [hd0]; omega
    · simp [hd1]; omega
  have hno₀ : NoUnderflowAt (.D x₀ d) := by
    unfold NoUnderflowAt; dsimp only [x₀]
    generalize minA (d + 3) = m3
    generalize minA (d + 2) = m2
    generalize minA (2 * (d + m3 + m2 + 5) - 1) = m1
    generalize minA (2 * (d + m3 + m2 + 5) + 1) = m0
    split_ifs <;> omega
  rcases hn₀ : evenNext (.D x₀ d) with _ | ⟨x₁, d₁⟩
  · exact absurd hn₀ (evenNext_ne_none_of_noUnderflowAt hno₀)
  · have hiter1 : (Option.bind · evenNext)^[1] (some (.D x₀ d)) = some (.D x₁ d₁) := by
      simp [hn₀]
    have hall1 : ∀ k < 1, ∀ sk, (Option.bind · evenNext)^[k] (some (.D x₀ d)) = some sk →
        IsCascadeState sk = true ∧ NoUnderflowAt sk := by
      intro k hk sk hsk
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hsk
      subst hsk
      exact ⟨hc₀, hno₀⟩
    obtain ⟨hd₁_tau, _, hshift⟩ := cascadeIter_shift_x 1 hall1 hiter1
    simp only [Function.iterate_one] at hd₁_tau
    let t := x_t + M₁ * (x₁ + 1) - x₁
    have hx_add : x₁ + t = x_t + (x₁ + 1) * M₁ := by
      dsimp [t]
      have hge : x₁ ≤ x_t + M₁ * (x₁ + 1) := by
        have : 1 * (x₁ + 1) ≤ M₁ * (x₁ + 1) := Nat.mul_le_mul_right _ hM₁
        omega
      have hcomm : M₁ * (x₁ + 1) = (x₁ + 1) * M₁ := Nat.mul_comm _ _
      omega
    refine ⟨x₀ + t, d, x₁ + t, d₁, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [IsCascadeState, x₀]
      rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
      · simp [hd0]; omega
      · simp [hd1]; omega
    · unfold NoUnderflowAt; dsimp only [x₀]
      generalize minA (d + 3) = m3
      generalize minA (d + 2) = m2
      generalize minA (2 * (d + m3 + m2 + 5 + t) - 1) = m1
      generalize minA (2 * (d + m3 + m2 + 5 + t) + 1) = m0
      split_ifs <;> omega
    · have hs := hshift t
      simpa using hs
    · rw [hx_add, Nat.add_mul_mod_self_right]
    · rw [hd₁_tau]
      have hm1 : tauCas d % M₂ = (tauCas d % (2 * M₂)) % M₂ :=
        (Nat.mod_mod_of_dvd _ ⟨2, by ring⟩).symm
      have hm2 : d_t % M₂ = (d_t % (2 * M₂)) % M₂ :=
        (Nat.mod_mod_of_dvd _ ⟨2, by ring⟩).symm
      rw [hm1, hm2, htau]

end Holdout623
