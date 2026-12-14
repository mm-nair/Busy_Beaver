import BusyBeaver.BB6.Accelerations.StackReduction.M_1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_HHH0RB

namespace AccelDeepSearch

open BusyBeaver

theorem bindIter_none {S : Type} (f : S → Option S) (n : ℕ) :
    (Option.bind · f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

theorem bindIter_none_of_le {S : Type} (f : S → Option S) {x : Option S} {n m : ℕ}
    (h : (Option.bind · f)^[n] x = none) (hnm : n ≤ m) :
    (Option.bind · f)^[m] x = none := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [Nat.add_comm, Function.iterate_add_apply, h, bindIter_none]

theorem collatzHalts_iff_of_sim {S T : Type} (f : S → Option S) (g : T → Option T) (emb : T → S)
    (hsome : ∀ t t', g t = some t' →
      ∃ k, 0 < k ∧ (Option.bind · f)^[k] (some (emb t)) = some (emb t'))
    (hnone : ∀ t, g t = none → ∃ k, (Option.bind · f)^[k] (some (emb t)) = none)
    (t₀ : T) : CollatzHalts f (emb t₀) ↔ CollatzHalts g t₀ := by
  have track : ∀ n t, (Option.bind · g)^[n] (some t₀) = some t →
      ∃ K, n ≤ K ∧ (Option.bind · f)^[K] (some (emb t₀)) = some (emb t) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simp only [Function.iterate_zero, id, Option.some.injEq] at ht
      exact ⟨0, le_refl 0, by rw [ht]; rfl⟩
    | succ n ih =>
      intro t ht
      rw [Function.iterate_succ_apply'] at ht
      cases hgn : (Option.bind · g)^[n] (some t₀) with
      | none => rw [hgn] at ht; exact absurd ht (by simp)
      | some t₁ =>
        rw [hgn] at ht
        obtain ⟨K₁, hK₁, hF₁⟩ := ih t₁ hgn
        obtain ⟨k, hk, hF⟩ := hsome t₁ t ht
        refine ⟨k + K₁, by omega, ?_⟩
        rw [Function.iterate_add_apply, hF₁, hF]
  constructor
  · intro ⟨N, hN⟩
    by_contra hg
    have hall : ∀ n, ∃ t, (Option.bind · g)^[n] (some t₀) = some t := by
      intro n
      cases h : (Option.bind · g)^[n] (some t₀) with
      | none => exact absurd ⟨n, by rw [h]; rfl⟩ hg
      | some t => exact ⟨t, rfl⟩
    obtain ⟨t, ht⟩ := hall N
    obtain ⟨K, hK, hF⟩ := track N t ht
    have := bindIter_none_of_le f (Option.isNone_iff_eq_none.mp hN) hK
    rw [hF] at this
    exact absurd this (by simp)
  · intro ⟨N, hN⟩
    have key : ∀ n, (Option.bind · g)^[n] (some t₀) = none → CollatzHalts f (emb t₀) := by
      intro n
      induction n with
      | zero => intro h; exact absurd h (by simp)
      | succ n ih =>
        intro h
        rw [Function.iterate_succ_apply'] at h
        cases hgn : (Option.bind · g)^[n] (some t₀) with
        | none => exact ih hgn
        | some t =>
          rw [hgn] at h
          obtain ⟨K, -, hF⟩ := track n t hgn
          obtain ⟨k, hk⟩ := hnone t h
          refine ⟨k + K, ?_⟩
          rw [Function.iterate_add_apply, hF, hk]
          rfl
    exact key N (Option.isNone_iff_eq_none.mp hN)

theorem collatzHalts_of_step {S : Type} (g : S → Option S) {s s' : S} (h : g s = some s')
    (h' : CollatzHalts g s') : CollatzHalts g s := by
  obtain ⟨n, hn⟩ := h'
  refine ⟨n + 1, ?_⟩
  rw [Function.iterate_succ_apply]
  show ((Option.bind · g)^[n] (g s)).isNone
  rw [h]
  exact hn

namespace M1RB0LE

open BusyBeaver.M_1RB0LE_1LB1RC_0RF0RD_1RE0LA_1LA1RE_HHH0RB

structure Era where
  a : ℕ
  L : List ℕ
  X : ℕ

def Era.toState (e : Era) : State := .C e.a e.L [e.X, 0]

def eraNext (e : Era) : Option Era :=
  if e.X % 2 = 0 then
    some ⟨(bump2 e.L).1, (bump2 e.L).2, e.a + 3 * (e.X / 2) + 3⟩
  else if e.X = 1 then some ⟨e.a + 2, e.L, 2⟩
  else if e.X = 3 then none
  else some ⟨2, (e.a + 2 * (e.X / 2)) :: e.L, e.X / 2 - 2⟩

def eraStart : Era := ⟨1, [], 0⟩

theorem start_eq : start = eraStart.toState := rfl

theorem next_sub2 (a x y : ℕ) (L : List ℕ) :
    next (.C a L [x + 2, y]) = some (.C (a + 2) L [x, y + 1]) := rfl

theorem iter_sub2 (j : ℕ) : ∀ (a x y : ℕ) (L : List ℕ),
    (Option.bind · next)^[j] (some (.C a L [x + 2 * j, y])) =
      some (.C (a + 2 * j) L [x, y + j]) := by
  induction j with
  | zero => intro a x y L; rfl
  | succ j ih =>
    intro a x y L
    rw [Function.iterate_succ_apply]
    have hx : x + 2 * (j + 1) = (x + 2 * j) + 2 := by omega
    rw [hx]
    show (Option.bind · next)^[j] (next (.C a L [(x + 2 * j) + 2, y])) = _
    rw [next_sub2, ih]
    have h1 : a + 2 + 2 * j = a + 2 * (j + 1) := by omega
    have h2 : y + 1 + j = y + (j + 1) := by omega
    rw [h1, h2]

theorem next_zero (a k : ℕ) (L : List ℕ) :
    next (.C a L [0, k]) = some (.C (bump2 L).1 (bump2 L).2 [a + k + 3, 0]) := rfl

theorem next_one_zero (a : ℕ) (L : List ℕ) :
    next (.C a L [1, 0]) = some (.C (a + 2) L [2, 0]) := rfl

theorem next_one_one (a : ℕ) (L : List ℕ) : next (.C a L [1, 1]) = none := rfl

theorem next_one_big (a j : ℕ) (L : List ℕ) :
    next (.C a L [1, j + 2]) = some (.C 2 (a :: L) [j, 0]) := rfl

theorem iter_tail (k a x₀ y X : ℕ) (L : List ℕ) (x : Option State)
    (hX : X = x₀ + 2 * k) (h : next (.C (a + 2 * k) L [x₀, y + k]) = x) :
    (Option.bind · next)^[1 + k] (some (.C a L [X, y])) = x := by
  subst hX
  rw [Function.iterate_add_apply, iter_sub2]
  exact h

theorem era_sim (e : Era) :
    (∀ e', eraNext e = some e' →
      ∃ k, 0 < k ∧ (Option.bind · next)^[k] (some e.toState) = some e'.toState) ∧
    (eraNext e = none → ∃ k, (Option.bind · next)^[k] (some e.toState) = none) := by
  obtain ⟨a, L, X⟩ := e
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' X
  · have hev : (2 * k) % 2 = 0 := by omega
    have hdiv : 2 * k / 2 = k := by omega
    refine ⟨fun e' he' => ⟨1 + k, by omega, ?_⟩, fun h => ?_⟩
    · simp only [eraNext, hev, ↓reduceIte, hdiv, Option.some.injEq] at he'
      subst he'
      simp only [Era.toState]
      rw [iter_tail k a 0 0 (2 * k) L _ (by omega) (next_zero (a + 2 * k) (0 + k) L)]
      simp only [Option.some.injEq, State.C.injEq, List.cons.injEq, true_and, and_true]
      omega
    · simp [eraNext, hev] at h
  · rcases k with _ | _ | j
    · refine ⟨fun e' he' => ⟨1, by omega, ?_⟩, fun h => ?_⟩
      · simp [eraNext] at he'
        subst he'
        rfl
      · simp [eraNext] at h
    · refine ⟨fun e' he' => ?_, fun _ => ⟨1 + 1, ?_⟩⟩
      · simp [eraNext] at he'
      · simp only [Era.toState]
        exact iter_tail 1 a 1 0 _ L none (by omega) rfl
    · have hod : (2 * (j + 1 + 1) + 1) % 2 = 1 := by omega
      have hdiv : (2 * (j + 1 + 1) + 1) / 2 = j + 1 + 1 := by omega
      have hX1 : 2 * (j + 1 + 1) + 1 ≠ 1 := by omega
      have hX3 : 2 * (j + 1 + 1) + 1 ≠ 3 := by omega
      have hne : ¬ (1 = 0) := by omega
      refine ⟨fun e' he' => ⟨1 + (j + 2), by omega, ?_⟩, fun h => ?_⟩
      · simp only [eraNext, hod, hX1, hX3, hdiv, hne, ↓reduceIte, Option.some.injEq] at he'
        subst he'
        simp only [Era.toState]
        rw [iter_tail (j + 2) a 1 0 _ L (some (.C 2 ((a + 2 * (j + 2)) :: L) [j, 0])) (by omega)
          (by rw [Nat.zero_add]; exact next_one_big (a + 2 * (j + 2)) j L)]
        simp only [Option.some.injEq, State.C.injEq, List.cons.injEq, true_and, and_true]
        omega
      · simp [eraNext, hX3] at h

theorem collatzHalts_iff_era :
    CollatzHalts next start ↔ CollatzHalts eraNext eraStart := by
  rw [start_eq]
  exact collatzHalts_iff_of_sim next eraNext Era.toState
    (fun e e' h => (era_sim e).1 e' h) (fun e h => (era_sim e).2 h) eraStart

theorem eraNext_eq_none_iff (e : Era) : eraNext e = none ↔ e.X = 3 := by
  obtain ⟨a, L, X⟩ := e
  simp only [eraNext]
  constructor
  · intro h
    by_contra hX
    split_ifs at h
  · intro h
    have hX : X = 3 := h
    subst hX
    simp

theorem collatzHalts_of_pow (m : ℕ) (hm : 3 ≤ m) :
    ∀ e : Era, e.X + 5 = 2 ^ m → CollatzHalts eraNext e := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro e he
    have hX : e.X = 3 := by norm_num at he; omega
    exact ⟨1, by simp [(eraNext_eq_none_iff e).mpr hX]⟩
  | succ m hm ih =>
    intro e he
    obtain ⟨a, L, X⟩ := e
    simp only at he
    have h8 : 8 ≤ 2 ^ m := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hodd : X % 2 = 1 := by omega
    have hX1 : X ≠ 1 := by omega
    have hX3 : X ≠ 3 := by omega
    have hstep : eraNext ⟨a, L, X⟩ = some ⟨2, (a + 2 * (X / 2)) :: L, X / 2 - 2⟩ := by
      simp [eraNext, hodd, hX1, hX3]
    refine collatzHalts_of_step eraNext hstep (ih _ ?_)
    simp only
    omega

theorem collatzHalts_era_iff_pow :
    CollatzHalts eraNext eraStart ↔
      ∃ n e m, 3 ≤ m ∧ (Option.bind · eraNext)^[n] (some eraStart) = some e ∧
        e.X + 5 = 2 ^ m := by
  constructor
  · intro ⟨N, hN⟩
    have key : ∀ n, (Option.bind · eraNext)^[n] (some eraStart) = none →
        ∃ n e m, 3 ≤ m ∧ (Option.bind · eraNext)^[n] (some eraStart) = some e ∧
          e.X + 5 = 2 ^ m := by
      intro n
      induction n with
      | zero => intro h; exact absurd h (by simp)
      | succ n ih =>
        intro h
        rw [Function.iterate_succ_apply'] at h
        cases hgn : (Option.bind · eraNext)^[n] (some eraStart) with
        | none => exact ih hgn
        | some e =>
          rw [hgn] at h
          have hX : e.X = 3 := (eraNext_eq_none_iff e).mp h
          exact ⟨n, e, 3, le_refl 3, hgn, by rw [hX]; norm_num⟩
    exact key N (Option.isNone_iff_eq_none.mp hN)
  · intro ⟨n, e, m, hm, hn, he⟩
    obtain ⟨k, hk⟩ := collatzHalts_of_pow m hm e he
    refine ⟨k + n, ?_⟩
    rw [Function.iterate_add_apply, hn]
    exact hk

theorem isHalt_iff_pow_two :
    IsHalt target ↔
      ∃ n e m, 3 ≤ m ∧ (Option.bind · eraNext)^[n] (some eraStart) = some e ∧
        e.X + 5 = 2 ^ m := by
  rw [isHalt_iff_acceleration, collatzHalts_iff_era, collatzHalts_era_iff_pow]

end M1RB0LE

end AccelDeepSearch
