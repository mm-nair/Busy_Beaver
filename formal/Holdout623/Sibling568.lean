import BusyBeaver.Basic
import BusyBeaver.Bridge
import BusyBeaver.Calculi.CtlCertificate
import BusyBeaver.BB6.Accelerations.FixedArityReduction.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA
import Holdout623.Parity

/-!
# Exact Equivalence and Shared Acceleration for Sibling Holdout #568

Holdout #568 (`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---1LC`, seed `127966`) and Holdout #623
(`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA`, seed `133227`) have identical transitions on 11 of
12 `(state, symbol)` pairs, differing only on `(F, 1)`:
- `#623`: `(F, 1) → 0LA` (1 step to `(l <{{A}} 0 >> r)`),
- `#568`: `(F, 1) → 1LC` (which, whenever `l = l' << 0`, steps in 3 transitions
  `1LC → 0RD → 0LA` to the *exact same* configuration `(l' <{{A}} 0 >> r)`).

Upstream `BusyBeaver/BB6/Accelerations/FixedArityReduction/README.md` noted #568 as excluded pending
Lean formalization of its regular-language guard (`busycoq` `TM106`). Here we construct a minimized
22-state two-DFA guarded certificate (`dL568`, `dR568`, `acc568`) that simultaneously covers `init []`
and all `D_cfg a b c d` (`c ≤ 1`), kernel-verified via `decide`, establishing:

1. `IsCryptid target` (#623) and `IsCryptid target568` (#568),
2. `IsClosedPatternSet target568 ps` and `HasCollatzReduction target568`,
3. `IsValidAcceleration target568 evenStart evenEncode evenNext` (unifying #568 and #623 onto the
   exact same 5-branch single-exit-gate Collatz-like map `evenNext`),
4. `IsHalt target568 ↔ IsHalt target` and `IsDoesNotHalt target568 ↔ IsDoesNotHalt target`.
-/

namespace Holdout623

open Turing BusyBeaver SixState
open BusyBeaver.M_1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_HHH0LA

/-- Sibling BB(6) holdout #568 (`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---1LC`, seed `127966`). -/
def machine568 : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---1LC"

abbrev target568 : Machine (Fin 2) (Fin 6) := machine568.toBB

/-- `IsCryptid` certificate for Holdout #623 (`ps.length = 1 ≤ 16`). -/
theorem isCryptid_623 : IsCryptid target :=
  ⟨ps, by decide, is_closed_pattern_set.1, is_closed_pattern_set.2⟩

/-! ## Minimized 22-State Guarded Two-DFA Certificate -/

def dL568 (p : Fin 22) (b : Fin 2) : Fin 22 :=
  match p.val, b.val with
  | 0, 0 => 0 | 0, _ => 1
  | 1, 0 => 2 | 1, _ => 3
  | 2, 0 => 4 | 2, _ => 5
  | 3, 0 => 6 | 3, _ => 7
  | 4, 0 => 8 | 4, _ => 9
  | 5, 0 => 2 | 5, _ => 10
  | 6, 0 => 11 | 6, _ => 9
  | 7, 0 => 6 | 7, _ => 12
  | 8, 0 => 8 | 8, _ => 8
  | 9, 0 => 13 | 9, _ => 14
  | 10, 0 => 15 | 10, _ => 16
  | 11, 0 => 8 | 11, _ => 8
  | 12, 0 => 6 | 12, _ => 12
  | 13, 0 => 8 | 13, _ => 8
  | 14, 0 => 8 | 14, _ => 17
  | 15, 0 => 11 | 15, _ => 9
  | 16, 0 => 18 | 16, _ => 19
  | 17, 0 => 11 | 17, _ => 9
  | 18, 0 => 11 | 18, _ => 9
  | 19, 0 => 6 | 19, _ => 20
  | 20, 0 => 15 | 20, _ => 21
  | 21, 0 => 18 | 21, _ => 19
  | _, _ => 0

def dR568 (p : Fin 22) (b : Fin 2) : Fin 22 :=
  match p.val, b.val with
  | 0, 0 => 0 | 0, _ => 1
  | 1, 0 => 2 | 1, _ => 3
  | 2, 0 => 4 | 2, _ => 5
  | 3, 0 => 6 | 3, _ => 7
  | 4, 0 => 8 | 4, _ => 9
  | 5, 0 => 10 | 5, _ => 11
  | 6, 0 => 4 | 6, _ => 12
  | 7, 0 => 13 | 7, _ => 7
  | 8, 0 => 14 | 8, _ => 14
  | 9, 0 => 15 | 9, _ => 16
  | 10, 0 => 17 | 10, _ => 18
  | 11, 0 => 19 | 11, _ => 14
  | 12, 0 => 15 | 12, _ => 16
  | 13, 0 => 4 | 13, _ => 5
  | 14, 0 => 14 | 14, _ => 14
  | 15, 0 => 17 | 15, _ => 18
  | 16, 0 => 4 | 16, _ => 8
  | 17, 0 => 14 | 17, _ => 14
  | 18, 0 => 20 | 18, _ => 21
  | 19, 0 => 17 | 19, _ => 5
  | 20, 0 => 17 | 20, _ => 18
  | 21, 0 => 14 | 21, _ => 14
  | _, _ => 0

theorem hL568 : dL568 0 0 = 0 := rfl
theorem hR568 : dR568 0 0 = 0 := rfl

def accRowMask (q a p : ℕ) : ℕ :=
  match q, a, p with
  | 0, 0, 0 => 0x23ad55 | 0, 0, 1 => 0x21bfaa | 0, 0, 2 => 0x2a555 | 0, 0, 3 => 0xb7ef
  | 0, 0, 5 => 0x21bfaa | 0, 0, 6 => 0x8004 | 0, 0, 7 => 0xb7ef | 0, 0, 9 => 0x1202
  | 0, 0, 10 => 0x13aa | 0, 0, 12 => 0xb7ef | 0, 0, 15 => 0x8004 | 0, 0, 16 => 0xa545
  | 0, 0, 17 => 0x8004 | 0, 0, 18 => 0x8004 | 0, 0, 19 => 0xb7ef | 0, 0, 20 => 0x13aa
  | 0, 0, 21 => 0xa545
  | 0, 1, 0 => 0x12840 | 0, 1, 1 => 0x53a60 | 0, 1, 2 => 0x12800 | 0, 1, 3 => 0x53aea
  | 0, 1, 5 => 0x12040 | 0, 1, 7 => 0x128ca | 0, 1, 9 => 0x12040 | 0, 1, 10 => 0x53aea
  | 0, 1, 12 => 0x128ca | 0, 1, 16 => 0x1288a | 0, 1, 19 => 0x12040 | 0, 1, 20 => 0x128ca
  | 0, 1, 21 => 0x1288a
  | 1, 0, 1 => 0x19b6ff | 1, 0, 3 => 0x12b0 | 1, 0, 5 => 0x19b6ff | 1, 0, 7 => 0x12bb
  | 1, 0, 9 => 0x1202 | 1, 0, 10 => 0x12b0 | 1, 0, 12 => 0x12bb | 1, 0, 16 => 0x10
  | 1, 0, 19 => 0x12bb | 1, 0, 20 => 0x12bb | 1, 0, 21 => 0x10
  | 1, 1, 1 => 0x51220 | 1, 1, 3 => 0xd32ff | 1, 1, 5 => 0x10000 | 1, 1, 7 => 0x920df
  | 1, 1, 10 => 0xd32ff | 1, 1, 12 => 0x920df | 1, 1, 14 => 0x51 | 1, 1, 16 => 0x920df
  | 1, 1, 19 => 0x10000 | 1, 1, 20 => 0x920df | 1, 1, 21 => 0x920df
  | 2, 0, 0 => 0x50a20 | 2, 0, 1 => 0x10a00 | 2, 0, 2 => 0x53aef | 2, 0, 3 => 0x200
  | 2, 0, 5 => 0x10a00 | 2, 0, 6 => 0x12045 | 2, 0, 7 => 0x12acf | 2, 0, 10 => 0x200
  | 2, 0, 12 => 0x12acf | 2, 0, 15 => 0x12045 | 2, 0, 16 => 0x12acf | 2, 0, 17 => 0x1204d
  | 2, 0, 18 => 0x12044 | 2, 0, 19 => 0x12acf | 2, 0, 20 => 0x200 | 2, 0, 21 => 0x12acf
  | 2, 1, 0 => 0x41220 | 2, 1, 1 => 0x1220 | 2, 1, 2 => 0xc32ff | 2, 1, 3 => 0x18b674
  | 2, 1, 5 => 0x1220 | 2, 1, 6 => 0x820df | 2, 1, 7 => 0x18b6ff | 2, 1, 10 => 0x1200
  | 2, 1, 12 => 0x12ab | 2, 1, 13 => 0x51 | 2, 1, 14 => 0x200 | 2, 1, 15 => 0x820df
  | 2, 1, 16 => 0x18b6ff | 2, 1, 19 => 0x12ab | 2, 1, 20 => 0x1200 | 2, 1, 21 => 0x12ab
  | 3, 0, 0 => 0x8b | 3, 0, 1 => 0x88 | 3, 0, 2 => 0x8a | 3, 0, 3 => 0x8a
  | 3, 0, 4 => 0x8b | 3, 0, 5 => 0x88 | 3, 0, 6 => 0x8b | 3, 0, 7 => 0x8a
  | 3, 0, 10 => 0x88 | 3, 0, 11 => 0x8b | 3, 0, 12 => 0x8a | 3, 0, 15 => 0x8a
  | 3, 0, 16 => 0x8a | 3, 0, 17 => 0x8a | 3, 0, 18 => 0x8b | 3, 0, 19 => 0x8a
  | 3, 0, 20 => 0x88 | 3, 0, 21 => 0x8a
  | 3, 1, 0 => 0x18b6ff | 3, 1, 1 => 0x88 | 3, 1, 2 => 0x12b0 | 3, 1, 3 => 0x88
  | 3, 1, 4 => 0x18b6ff | 3, 1, 5 => 0x80 | 3, 1, 6 => 0x12bb | 3, 1, 7 => 0x88
  | 3, 1, 10 => 0x88 | 3, 1, 11 => 0x1202 | 3, 1, 12 => 0x88 | 3, 1, 14 => 0x88
  | 3, 1, 15 => 0x10 | 3, 1, 16 => 0x88 | 3, 1, 18 => 0x12bb | 3, 1, 19 => 0x80
  | 3, 1, 20 => 0x88 | 3, 1, 21 => 0x88
  | 4, 0, 0 => 0x80010 | 4, 0, 1 => 0x80010 | 4, 0, 5 => 0x80010
  | 4, 1, 0 => 0x188410 | 4, 1, 1 => 0x18a454 | 4, 1, 2 => 0x10 | 4, 1, 3 => 0x82054
  | 4, 1, 4 => 0x10 | 4, 1, 5 => 0x18a454 | 4, 1, 6 => 0x10 | 4, 1, 7 => 0x82054
  | 4, 1, 10 => 0x82054 | 4, 1, 12 => 0x82054 | 4, 1, 15 => 0x10 | 4, 1, 16 => 0x10
  | 4, 1, 17 => 0x10 | 4, 1, 18 => 0x10 | 4, 1, 19 => 0x82054 | 4, 1, 20 => 0x82054
  | 4, 1, 21 => 0x10
  | 5, 0, 0 => 0x220
  | 5, 1, 0 => 0x220 | 5, 1, 2 => 0x220
  | _, _, _ => 0

def acc568 (p : Fin 22) (s : Fin 6) (a : Fin 2) (q : Fin 22) : Bool :=
  (accRowMask s.val a.val p.val).testBit q.val

def guardedRowOk (M : Machine (Fin 2) (Fin 6)) (p : Fin 22) (s : Fin 6) (a : Fin 2) (q : Fin 22) : Bool :=
  if acc568 p s a q then
    (if s == F && a == 1 then
      (List.finRange 22).all fun p' => dL568 p' 1 != p
    else true) &&
    match M s a with
    | none => true
    | some (none, _) => false
    | some (some s', Stmt.write b Dir.right) =>
      (List.finRange 2).all fun a' => (List.finRange 22).all fun q' =>
        if dR568 q' a' == q then acc568 (dL568 p b) s' a' q' else true
    | some (some s', Stmt.write b Dir.left) =>
      (List.finRange 2).all fun a' => (List.finRange 22).all fun p' =>
        if dL568 p' a' == p then acc568 p' s' a' (dR568 q b) else true
  else true

def guardedCtlCheck (M : Machine (Fin 2) (Fin 6)) : Bool :=
  acc568 0 default default 0 &&
  (List.finRange 22).all fun p =>
    (List.finRange 6).all fun s =>
      (List.finRange 2).all fun a =>
        (List.finRange 22).all fun q =>
          guardedRowOk M p s a q

theorem guardedCtlCheck_623 : guardedCtlCheck target = true := by decide

theorem guardedCtlCheck_568 : guardedCtlCheck target568 = true := by decide

/-! ## Inductive Invariant and Guard Soundness -/

def guardedInv (c : Cfg (Fin 2) (Fin 6)) : Prop :=
  ∃ s, c.q = some s ∧
    acc568 (CtlCert.readBlank dL568 hL568 c.tape.left) s c.tape.head
      (CtlCert.readBlank dR568 hR568 c.tape.right) = true

theorem guardedInv_init : guardedInv (init []) :=
  ⟨default, rfl, by decide⟩

private theorem guardedRowOk_of_check {M : Machine (Fin 2) (Fin 6)}
    (hchk : guardedCtlCheck M = true) (p : Fin 22) (s : Fin 6) (a : Fin 2) (q : Fin 22) :
    guardedRowOk M p s a q = true := by
  simp only [guardedCtlCheck, Bool.and_eq_true] at hchk
  have h1 := List.all_eq_true.mp hchk.2 p (List.mem_finRange _)
  have h2 := List.all_eq_true.mp h1 s (List.mem_finRange _)
  have h3 := List.all_eq_true.mp h2 a (List.mem_finRange _)
  exact List.all_eq_true.mp h3 q (List.mem_finRange _)

theorem guardedInv_step {M : Machine (Fin 2) (Fin 6)} (hchk : guardedCtlCheck M = true)
    {c c' : Cfg (Fin 2) (Fin 6)} (hc : guardedInv c) (hstep : step M c = some c') :
    guardedInv c' := by
  obtain ⟨s, hq, hacc⟩ := hc
  obtain ⟨q0, ⟨a, L, R⟩⟩ := c
  simp only at hq hacc
  subst hq
  have hrow := guardedRowOk_of_check hchk
    (CtlCert.readBlank dL568 hL568 L) s a (CtlCert.readBlank dR568 hR568 R)
  simp only [guardedRowOk, hacc, ↓reduceIte, Bool.and_eq_true] at hrow
  have htr := hrow.2
  simp only [step] at hstep
  cases hM : M s a with
  | none =>
    rw [hM] at hstep
    cases hstep
  | some r =>
    obtain ⟨sOpt, stmt⟩ := r
    rw [hM, Option.map_some] at hstep
    cases sOpt with
    | none =>
      rw [hM] at htr
      exact absurd htr Bool.false_ne_true
    | some s' =>
      cases stmt with
      | write b dir =>
        cases dir with
        | right =>
          rw [hM] at htr
          injection hstep with hc'
          subst hc'
          refine ⟨s', rfl, ?_⟩
          dsimp [Tape.write, Tape.move]
          have h1 := List.all_eq_true.mp htr R.head (List.mem_finRange _)
          have h2 := List.all_eq_true.mp h1 (CtlCert.readBlank dR568 hR568 R.tail) (List.mem_finRange _)
          have hcondR : (dR568 (CtlCert.readBlank dR568 hR568 R.tail) R.head ==
              CtlCert.readBlank dR568 hR568 R) = true := by
            rw [beq_iff_eq, ← CtlCert.readBlank_cons dR568 hR568, ListBlank.cons_head_tail]
          simp only [hcondR, ↓reduceIte] at h2
          simpa only [CtlCert.readBlank_cons] using h2
        | left =>
          rw [hM] at htr
          injection hstep with hc'
          subst hc'
          refine ⟨s', rfl, ?_⟩
          dsimp [Tape.write, Tape.move]
          have h1 := List.all_eq_true.mp htr L.head (List.mem_finRange _)
          have h2 := List.all_eq_true.mp h1 (CtlCert.readBlank dL568 hL568 L.tail) (List.mem_finRange _)
          have hcondL : (dL568 (CtlCert.readBlank dL568 hL568 L.tail) L.head ==
              CtlCert.readBlank dL568 hL568 L) = true := by
            rw [beq_iff_eq, ← CtlCert.readBlank_cons dL568 hL568, ListBlank.cons_head_tail]
          simp only [hcondL, ↓reduceIte] at h2
          simpa only [CtlCert.readBlank_cons] using h2

theorem guardedInv_multiStep {M : Machine (Fin 2) (Fin 6)} (hchk : guardedCtlCheck M = true) :
    ∀ {n : ℕ} {c c' : Cfg (Fin 2) (Fin 6)},
      guardedInv c → multiStep M c n = some c' → guardedInv c'
  | 0, _, _, hc, hm => by
    simp only [multiStep, Function.iterate_zero, id_eq, Option.some.injEq] at hm
    exact hm ▸ hc
  | n + 1, c, c', hc, hm => by
    have hm' : Option.bind (multiStep M c n) (step M) = some c' := by
      rw [← hm, multiStep, multiStep, Function.iterate_succ_apply']
    cases hmid : multiStep M c n with
    | none =>
      rw [hmid] at hm'
      cases hm'
    | some cm =>
      rw [hmid, Option.bind_some] at hm'
      exact guardedInv_step hchk (guardedInv_multiStep hchk hc hmid) hm'

/-- Every configuration satisfying `guardedInv` in state `F` reading `1` has `0` immediately to its left. -/
theorem guardedInv_F1_left_zero {L R : ListBlank (Fin 2)}
    (hc : guardedInv ⟨some F, ⟨1, L, R⟩⟩) :
    L.head = 0 := by
  obtain ⟨s, hs, hacc⟩ := hc
  injection hs with hs'
  subst hs'
  have hrow := guardedRowOk_of_check guardedCtlCheck_623
    (CtlCert.readBlank dL568 hL568 L) F 1 (CtlCert.readBlank dR568 hR568 R)
  simp only [guardedRowOk, hacc, ↓reduceIte, Bool.and_eq_true] at hrow
  have hguard := hrow.1
  simp only [beq_self_eq_true, and_self, ↓reduceIte] at hguard
  have hp := List.all_eq_true.mp hguard (CtlCert.readBlank dL568 hL568 L.tail) (List.mem_finRange _)
  have hcons : dL568 (CtlCert.readBlank dL568 hL568 L.tail) L.head =
      CtlCert.readBlank dL568 hL568 L := by
    rw [← CtlCert.readBlank_cons dL568 hL568, ListBlank.cons_head_tail]
  by_cases h0 : L.head = 0
  · exact h0
  · exfalso
    have h1 : L.head = 1 := by omega
    rw [h1] at hcons
    rw [hcons, bne_self_eq_false] at hp
    exact Bool.false_ne_true hp

/-! ## Membership of All `D_cfg a b c d` (`c ≤ 1`) in `guardedInv` -/

private def inS1 (q : Fin 22) : Bool := q == 0 || q == 1 || q == 3 || q == 7
private def inS110 (q : Fin 22) : Bool :=
  q == 0 || q == 1 || q == 2 || q == 3 || q == 6 || q == 7 || q == 11 || q == 13 || q == 16
private def inS10 (q : Fin 22) : Bool :=
  q == 0 || q == 1 || q == 2 || q == 3 || q == 5 || q == 6 || q == 7 || q == 9 ||
  q == 11 || q == 12 || q == 13 || q == 16 || q == 18

private theorem s1_step : ∀ q : Fin 22, inS1 q = true → inS1 (dR568 q 1) = true := by decide
private theorem s1_to_s110_c0 : ∀ q : Fin 22, inS1 q = true → inS110 q = true := by decide
private theorem s1_to_s110_c1 : ∀ q : Fin 22, inS1 q = true → inS110 (dR568 q 0) = true := by decide
private theorem s110_step :
    ∀ q : Fin 22, inS110 q = true → inS110 (dR568 (dR568 (dR568 q 0) 1) 1) = true := by decide
private theorem s110_to_s10 : ∀ q : Fin 22, inS110 q = true → inS10 q = true := by decide
private theorem s10_step :
    ∀ q : Fin 22, inS10 q = true → inS10 (dR568 (dR568 q 0) 1) = true := by decide
private theorem s10_seed :
    ∀ (a : Fin 2) (q' : Fin 22), inS10 (dR568 q' a) = true → acc568 0 D a q' = true := by decide

private theorem readBlank_pow_1 : ∀ d : ℕ,
    inS1 (CtlCert.readBlank dR568 hR568 ((([1] : List (Fin 2)) ^ d) +> default)) = true
  | 0 => by decide
  | d + 1 => by
    change inS1 (CtlCert.readBlank dR568 hR568 ((1 :: (([1] : List (Fin 2)) ^ d)) +> default)) = true
    rw [ListBlank.append_cons, CtlCert.readBlank_cons]
    exact s1_step _ (readBlank_pow_1 d)

private theorem readBlank_pow_0_1 (c d : ℕ) (hc : c ≤ 1) :
    inS110 (CtlCert.readBlank dR568 hR568
      ((([0] : List (Fin 2)) ^ c) +> ((([1] : List (Fin 2)) ^ d) +> default))) = true := by
  have hc_cases : c = 0 ∨ c = 1 := by omega
  rcases hc_cases with rfl | rfl
  · exact s1_to_s110_c0 _ (readBlank_pow_1 d)
  · change inS110 (CtlCert.readBlank dR568 hR568
      ((0 :: []) +> ((([1] : List (Fin 2)) ^ d) +> default))) = true
    rw [ListBlank.append_cons, CtlCert.readBlank_cons]
    exact s1_to_s110_c1 _ (readBlank_pow_1 d)

private theorem readBlank_pow_110 : ∀ (b : ℕ) {r : ListBlank (Fin 2)},
    inS110 (CtlCert.readBlank dR568 hR568 r) = true →
    inS110 (CtlCert.readBlank dR568 hR568 ((([1, 1, 0] : List (Fin 2)) ^ b) +> r)) = true
  | 0, _, hr => hr
  | b + 1, r, hr => by
    change inS110 (CtlCert.readBlank dR568 hR568
      ((1 :: 1 :: 0 :: (([1, 1, 0] : List (Fin 2)) ^ b)) +> r)) = true
    simp only [ListBlank.append_cons, CtlCert.readBlank_cons]
    exact s110_step _ (readBlank_pow_110 b hr)

private theorem readBlank_pow_10 : ∀ (a : ℕ) {r : ListBlank (Fin 2)},
    inS10 (CtlCert.readBlank dR568 hR568 r) = true →
    inS10 (CtlCert.readBlank dR568 hR568 ((([1, 0] : List (Fin 2)) ^ a) +> r)) = true
  | 0, _, hr => hr
  | a + 1, r, hr => by
    change inS10 (CtlCert.readBlank dR568 hR568
      ((1 :: 0 :: (([1, 0] : List (Fin 2)) ^ a)) +> r)) = true
    simp only [ListBlank.append_cons, CtlCert.readBlank_cons]
    exact s10_step _ (readBlank_pow_10 a hr)

/-- Every `D_cfg a b c d` with `c ≤ 1` satisfies `guardedInv`. -/
theorem guardedInv_D_cfg (a b c d : ℕ) (hc : c ≤ 1) : guardedInv (D_cfg a b c d) := by
  unfold D_cfg Cfg.headRight guardedInv
  set R := (([1, 0] : List (Fin 2)) ^ a) +>
    ((([1, 1, 0] : List (Fin 2)) ^ b) +>
      ((([0] : List (Fin 2)) ^ c) +> ((([1] : List (Fin 2)) ^ d) +> default)))
  have hR : inS10 (CtlCert.readBlank dR568 hR568 R) = true :=
    readBlank_pow_10 a (s110_to_s10 _ (readBlank_pow_110 b (readBlank_pow_0_1 c d hc)))
  have hcons : dR568 (CtlCert.readBlank dR568 hR568 R.tail) R.head =
      CtlCert.readBlank dR568 hR568 R := by
    rw [← CtlCert.readBlank_cons dR568 hR568, ListBlank.cons_head_tail]
  have hL0 : CtlCert.readBlank dL568 hL568 default = 0 := rfl
  refine ⟨D, rfl, ?_⟩
  dsimp only
  rw [hL0]
  exact s10_seed R.head (CtlCert.readBlank dR568 hR568 R.tail) (hcons.symm ▸ hR)

/-! ## Raw Bisimulation Between `#623` (`target`) and `#568` (`target568`) -/

theorem step_isNone_568_iff_623 (c : Cfg (Fin 2) (Fin 6)) :
    (step target568 c).isNone ↔ (step target c).isNone := by
  rcases c with ⟨_ | s, ⟨a, L, R⟩⟩
  · rfl
  · fin_cases s <;> fin_cases a <;> rfl

private theorem step_568_eq_623_of_ne_F1 {c : Cfg (Fin 2) (Fin 6)}
    (hne : ¬ (c.q = some F ∧ c.tape.head = 1)) :
    step target568 c = step target c := by
  rcases c with ⟨_ | s, ⟨a, L, R⟩⟩
  · rfl
  · fin_cases s <;> fin_cases a <;> first | rfl | exact False.elim (hne ⟨rfl, rfl⟩)

private theorem target_F1 : target F 1 = some (some A, Stmt.write 0 Dir.left) := by decide
private theorem target568_F1 : target568 F 1 = some (some C, Stmt.write 1 Dir.left) := by decide
private theorem target568_C0 : target568 C 0 = some (some D, Stmt.write 0 Dir.right) := by decide
private theorem target568_D1 : target568 D 1 = some (some A, Stmt.write 0 Dir.left) := by decide

private theorem step_F1_623_and_568 {L R : ListBlank (Fin 2)} (hL : L.head = 0) :
    step target ⟨some F, ⟨1, L, R⟩⟩ = some ⟨some A, ⟨0, L.tail, R.cons 0⟩⟩ ∧
    step target568 ⟨some F, ⟨1, L, R⟩⟩ = some ⟨some C, ⟨0, L.tail, R.cons 1⟩⟩ ∧
    step target568 ⟨some C, ⟨0, L.tail, R.cons 1⟩⟩ = some ⟨some D, ⟨1, L.tail.cons 0, R⟩⟩ ∧
    multiStep target568 ⟨some F, ⟨1, L, R⟩⟩ 3 = some ⟨some A, ⟨0, L.tail, R.cons 0⟩⟩ := by
  have h623 : step target ⟨some F, ⟨1, L, R⟩⟩ = some ⟨some A, ⟨0, L.tail, R.cons 0⟩⟩ := by
    simp only [step, target_F1, Option.map_some, Tape.write, Tape.move, hL]
  have hs1 : step target568 ⟨some F, ⟨1, L, R⟩⟩ = some ⟨some C, ⟨0, L.tail, R.cons 1⟩⟩ := by
    simp only [step, target568_F1, Option.map_some, Tape.write, Tape.move, hL]
  have hs2 : step target568 ⟨some C, ⟨0, L.tail, R.cons 1⟩⟩ =
      some ⟨some D, ⟨1, L.tail.cons 0, R⟩⟩ := by
    simp only [step, target568_C0, Option.map_some, Tape.write, Tape.move,
      ListBlank.head_cons, ListBlank.tail_cons]
  have hs3 : step target568 ⟨some D, ⟨1, L.tail.cons 0, R⟩⟩ =
      some ⟨some A, ⟨0, L.tail, R.cons 0⟩⟩ := by
    simp only [step, target568_D1, Option.map_some, Tape.write, Tape.move,
      ListBlank.head_cons, ListBlank.tail_cons]
  refine ⟨h623, hs1, hs2, ?_⟩
  change Option.bind (Option.bind (Option.bind (some _) (step target568)) (step target568))
    (step target568) = _
  rw [Option.bind_some, hs1, Option.bind_some, hs2, Option.bind_some, hs3]

private theorem multiStep_none (M : Machine (Fin 2) (Fin 6)) :
    ∀ k : ℕ, (Option.bind · (step M))^[k] none = none
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, Option.bind_none, multiStep_none M k]

private theorem multiStep_succ_left (M : Machine (Fin 2) (Fin 6)) (c : Cfg (Fin 2) (Fin 6))
    (n : ℕ) :
    multiStep M c (n + 1) = Option.bind (step M c) (fun c₁ => multiStep M c₁ n) := by
  unfold multiStep
  rw [Function.iterate_succ_apply, Option.bind_some]
  cases step M c with
  | none => exact multiStep_none M n
  | some _ => rfl

private theorem multiStep_append {M : Machine (Fin 2) (Fin 6)} {m n : ℕ}
    {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h1 : multiStep M c₁ m = some c₂) (h2 : multiStep M c₂ n = some c₃) :
    multiStep M c₁ (m + n) = some c₃ := by
  unfold multiStep at h1 h2 ⊢
  rw [Nat.add_comm m n, Function.iterate_add_apply, h1]
  exact h2

/-- Single-step forward simulation from `#623` to `#568` under `guardedInv`. -/
theorem step_623_to_reachesPlus_568 {c c' : Cfg (Fin 2) (Fin 6)}
    (hc : guardedInv c) (hs : step target c = some c') :
    c [target568]⊢⁺ c' := by
  by_cases hF1 : c.q = some F ∧ c.tape.head = 1
  · rcases c with ⟨q0, ⟨a, L, R⟩⟩
    rcases hF1 with ⟨rfl, rfl⟩
    have hL := guardedInv_F1_left_zero hc
    obtain ⟨h623, _, _, h568⟩ := step_F1_623_and_568 (R := R) hL
    rw [h623] at hs
    injection hs with hc'
    subst hc'
    exact ⟨3, by omega, h568⟩
  · rw [← step_568_eq_623_of_ne_F1 hF1] at hs
    exact ⟨1, by omega, hs⟩

theorem multiStep_623_to_reachesStar_568 :
    ∀ {n : ℕ} {c c' : Cfg (Fin 2) (Fin 6)},
      guardedInv c → multiStep target c n = some c' → ReachesStar target568 c c'
  | 0, _, _, _, hm => by
    simp only [multiStep, Function.iterate_zero, id_eq, Option.some.injEq] at hm
    subst hm
    exact ⟨0, rfl⟩
  | n + 1, c, c', hc, hm => by
    have hm' : Option.bind (multiStep target c n) (step target) = some c' := by
      rw [← hm, multiStep, multiStep, Function.iterate_succ_apply']
    cases hmid : multiStep target c n with
    | none =>
      rw [hmid] at hm'
      cases hm'
    | some cm =>
      rw [hmid, Option.bind_some] at hm'
      obtain ⟨m₁, hm₁⟩ := multiStep_623_to_reachesStar_568 hc hmid
      have hcm := guardedInv_multiStep guardedCtlCheck_623 hc hmid
      obtain ⟨m₂, _, hm₂⟩ := step_623_to_reachesPlus_568 hcm hm'
      exact ⟨m₁ + m₂, multiStep_append hm₁ hm₂⟩

theorem reachesPlus_623_to_568 {c c' : Cfg (Fin 2) (Fin 6)}
    (hc : guardedInv c) (hp : c [target]⊢⁺ c') :
    c [target568]⊢⁺ c' := by
  rcases hp with ⟨n, hn, hm⟩
  rcases n with _ | n'
  · omega
  · have hm' := hm
    rw [multiStep_succ_left] at hm'
    cases hs1 : step target c with
    | none =>
      rw [hs1] at hm'
      cases hm'
    | some c₁ =>
      rw [hs1, Option.bind_some] at hm'
      obtain ⟨m₁, hm₁_pos, hm₁⟩ := step_623_to_reachesPlus_568 hc hs1
      have hc₁ := guardedInv_step guardedCtlCheck_623 hc hs1
      obtain ⟨m₂, hm₂⟩ := multiStep_623_to_reachesStar_568 hc₁ hm'
      exact ⟨m₁ + m₂, by omega, multiStep_append hm₁ hm₂⟩

theorem reachesStar_623_to_568 {c c' : Cfg (Fin 2) (Fin 6)}
    (hc : guardedInv c) (hs : c [target]⊢* c') :
    c [target568]⊢* c' := by
  rcases hs with ⟨n, hn⟩
  exact multiStep_623_to_reachesStar_568 hc hn

/-! ## Reverse Halting Simulation (`#568 → #623`) -/

private theorem multiStep_split {M : Machine (Fin 2) (Fin 6)} {m n : ℕ}
    {c₁ c₂ c₃ : Cfg (Fin 2) (Fin 6)}
    (h1 : multiStep M c₁ m = some c₂) (h12 : multiStep M c₁ (m + n) = some c₃) :
    multiStep M c₂ n = some c₃ := by
  unfold multiStep at h1 h12 ⊢
  rw [Nat.add_comm m n, Function.iterate_add_apply, h1] at h12
  exact h12

private theorem halt_568_to_623_aux (k : ℕ) :
    ∀ {c cfg : Cfg (Fin 2) (Fin 6)},
      guardedInv c →
      multiStep target568 c k = some cfg →
      (step target568 cfg).isNone →
      ∃ cfg', ReachesStar target c cfg' ∧ (step target cfg').isNone := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro c cfg hc hms hnone
    rcases k with _ | k₁
    · simp only [multiStep, Function.iterate_zero, id_eq, Option.some.injEq] at hms
      subst hms
      exact ⟨c, ⟨0, rfl⟩, (step_isNone_568_iff_623 c).mp hnone⟩
    · by_cases hF1 : c.q = some F ∧ c.tape.head = 1
      · rcases c with ⟨q0, ⟨a, L, R⟩⟩
        rcases hF1 with ⟨rfl, rfl⟩
        have hL := guardedInv_F1_left_zero hc
        obtain ⟨h623, hs1, hs2, h568⟩ := step_F1_623_and_568 (R := R) hL
        have hk3 : k₁ + 1 ≥ 3 := by
          by_contra hlt
          have hk_cases : k₁ = 0 ∨ k₁ = 1 := by omega
          rcases hk_cases with rfl | rfl
          · have hm1 : multiStep target568 ⟨some F, ⟨1, L, R⟩⟩ 1 =
                some ⟨some C, ⟨0, L.tail, R.cons 1⟩⟩ := hs1
            rw [hm1] at hms
            injection hms with hcfg
            subst hcfg
            cases hnone
          · have hm2 : multiStep target568 ⟨some F, ⟨1, L, R⟩⟩ 2 =
                some ⟨some D, ⟨1, L.tail.cons 0, R⟩⟩ := by
              change Option.bind (step target568 ⟨some F, ⟨1, L, R⟩⟩) (step target568) = _
              rw [hs1, Option.bind_some, hs2]
            rw [hm2] at hms
            injection hms with hcfg
            subst hcfg
            cases hnone
        have hrem : multiStep target568 ⟨some A, ⟨0, L.tail, R.cons 0⟩⟩ (k₁ + 1 - 3) = some cfg := by
          have heq : 3 + (k₁ + 1 - 3) = k₁ + 1 := by omega
          have hms' := hms
          rw [← heq] at hms'
          exact multiStep_split h568 hms'
        have hc3 := guardedInv_multiStep guardedCtlCheck_568 hc h568
        obtain ⟨cfg', ⟨n', hn'⟩, hnone'⟩ := ih (k₁ + 1 - 3) (by omega) hc3 hrem hnone
        refine ⟨cfg', ⟨n' + 1, ?_⟩, hnone'⟩
        have h1 : multiStep target ⟨some F, ⟨1, L, R⟩⟩ 1 =
            some ⟨some A, ⟨0, L.tail, R.cons 0⟩⟩ := h623
        simpa only [Nat.add_comm 1 n'] using multiStep_append h1 hn'
      · have hm1 := hms
        rw [multiStep_succ_left] at hm1
        cases hs1 : step target568 c with
        | none =>
          rw [hs1] at hm1
          cases hm1
        | some c₁ =>
          rw [hs1, Option.bind_some] at hm1
          have hs623 : step target c = some c₁ := by
            rw [← step_568_eq_623_of_ne_F1 hF1, hs1]
          have hc₁ := guardedInv_step guardedCtlCheck_568 hc hs1
          obtain ⟨cfg', ⟨n', hn'⟩, hnone'⟩ := ih k₁ (by omega) hc₁ hm1 hnone
          refine ⟨cfg', ⟨n' + 1, ?_⟩, hnone'⟩
          have h1 : multiStep target c 1 = some c₁ := hs623
          simpa only [Nat.add_comm 1 n'] using multiStep_append h1 hn'

/-! ## Main Equivalence, Cryptid, and Shared Acceleration Theorems for `#568` -/

/-- **Theorem (`THM-568-EQUIV-HALT`)**:
Holdout #568 (`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---1LC`) halts from the blank tape if and only if
Holdout #623 (`1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA`) halts from the blank tape. -/
theorem isHalt_568_iff_623 : IsHalt target568 ↔ IsHalt target := by
  constructor
  · rintro ⟨cfg, ⟨k, hk⟩, hnone⟩
    exact halt_568_to_623_aux k guardedInv_init hk hnone
  · rintro ⟨cfg, hr, hnone⟩
    exact ⟨cfg, reachesStar_623_to_568 guardedInv_init hr, (step_isNone_568_iff_623 cfg).mpr hnone⟩

private theorem isNotHalt_iff_not_isHalt (M : Machine (Fin 2) (Fin 6)) :
    IsNotHalt M ↔ ¬ IsHalt M := by
  constructor
  · intro hnh ⟨cfg, hr, hnone⟩
    have hs := hnh cfg hr
    rw [Option.isNone_iff_eq_none] at hnone
    simp [hnone] at hs
  · intro hn cfg hr
    cases hs : step M cfg with
    | none => exact False.elim (hn ⟨cfg, hr, by simp [hs]⟩)
    | some _ => rfl

/-- **Theorem (`THM-568-EQUIV-NONHALT`)**:
Holdout #568 never halts from the blank tape if and only if Holdout #623 never halts. -/
theorem isDoesNotHalt_568_iff_623 : IsDoesNotHalt target568 ↔ IsDoesNotHalt target := by
  change IsNotHalt target568 ↔ IsNotHalt target
  rw [isNotHalt_iff_not_isHalt, isNotHalt_iff_not_isHalt, isHalt_568_iff_623]

/-- **Theorem (`THM-568-CLOSED-PS`)**:
The 1-pattern closed tape family `ps` of #623 is also a closed pattern set for #568. -/
theorem is_closed_pattern_set_568 : IsClosedPatternSet target568 ps := by
  obtain ⟨⟨cfg₀, hinit, hin₀⟩, hclosed⟩ := is_closed_pattern_set
  refine ⟨⟨cfg₀, reachesStar_623_to_568 guardedInv_init hinit, hin₀⟩, ?_⟩
  intro cfg hin
  have hinv_cfg : guardedInv cfg := by
    rcases hin with ⟨entry, hmem, vars, rfl, hcond⟩
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hmem
    subst hmem
    simp only [evalVarCond] at hcond
    exact guardedInv_D_cfg (vars 0) (vars 1) (vars 2) (vars 3) (by omega)
  obtain ⟨cfg', hplus, hout⟩ := hclosed cfg hin
  refine ⟨cfg', reachesPlus_623_to_568 hinv_cfg hplus, ?_⟩
  rcases hout with hin' | hnone
  · exact Or.inl hin'
  · exact Or.inr ((step_isNone_568_iff_623 cfg').mpr hnone)

/-- `HasCollatzReduction` for Holdout #568 (previously excluded in upstream `cryptids`). -/
theorem has_collatz_reduction_568 : HasCollatzReduction target568 :=
  ⟨ps, is_closed_pattern_set_568⟩

/-- `IsCryptid` for Holdout #568 (`ps.length = 1 ≤ 16`). -/
theorem isCryptid_568 : IsCryptid target568 :=
  ⟨ps, by decide, is_closed_pattern_set_568.1, is_closed_pattern_set_568.2⟩

/-- `highLevelNext` is a valid Collatz-like acceleration for Holdout #568. -/
theorem is_valid_highLevel_acceleration_568 :
    IsValidAcceleration target568 highLevelStart highLevelEncode highLevelNext where
  init_reaches :=
    reachesStar_623_to_568 guardedInv_init is_valid_highLevel_acceleration.init_reaches
  step_some := by
    intro s s' hs
    rcases s with ⟨a, d⟩
    exact reachesPlus_623_to_568 (guardedInv_D_cfg (a + 1) 0 1 d (by omega))
      (is_valid_highLevel_acceleration.step_some (.D a d) s' hs)
  step_none := by
    intro s hs
    rcases s with ⟨a, d⟩
    obtain ⟨cfg', hr, hnone⟩ := is_valid_highLevel_acceleration.step_none (.D a d) hs
    exact ⟨cfg', reachesStar_623_to_568 (guardedInv_D_cfg (a + 1) 0 1 d (by omega)) hr,
      (step_isNone_568_iff_623 cfg').mpr hnone⟩

/-- **Theorem (`THM-568-EVEN-REDUCTION`)**:
`evenStart`, `evenEncode`, and `evenNext` form a valid Collatz-like acceleration of Holdout #568,
unifying #568 and #623 onto the exact same 5-branch single-exit-gate map `evenNext`. -/
theorem is_valid_even_acceleration_568 :
    IsValidAcceleration target568 evenStart evenEncode evenNext where
  init_reaches :=
    reachesStar_623_to_568 guardedInv_init is_valid_even_acceleration.init_reaches
  step_some := by
    intro s s' hs
    rcases s with ⟨x, d⟩
    exact reachesPlus_623_to_568 (guardedInv_D_cfg (2 * x + 1) 0 1 d (by omega))
      (is_valid_even_acceleration.step_some (.D x d) s' hs)
  step_none := by
    intro s hs
    rcases s with ⟨x, d⟩
    obtain ⟨cfg', hr, hnone⟩ := is_valid_even_acceleration.step_none (.D x d) hs
    exact ⟨cfg', reachesStar_623_to_568 (guardedInv_D_cfg (2 * x + 1) 0 1 d (by omega)) hr,
      (step_isNone_568_iff_623 cfg').mpr hnone⟩

end Holdout623
