import BusyBeaver.BB6.Accelerations.OdometerReduction.M_1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RBHHH

namespace Odom1RB1RF.StackDigitScan

open BusyBeaver.Stack
open BusyBeaver.M_1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RBHHH

inductive ScanResult where
  | atOneOrEnd (digits : List ℕ)
  | atZero (digits : List ℕ)

def extendScan (carry digitIsThree : Bool) : ScanResult → ScanResult
  | .atOneOrEnd digits => .atOneOrEnd (if digitIsThree then 1 :: 0 :: digits else 2 :: digits)
  | .atZero digits => .atZero ((if carry then 2 else 1) :: bumpHead digits)

def digitScan : Bool → List ℕ → Option ScanResult
  | _, [] => some (.atOneOrEnd [])
  | carry, 0 :: digits => some (.atZero (if carry then bumpHead (bumpHead digits) else bumpHead digits))
  | _, 1 :: digits => some (.atOneOrEnd (bumpHead digits))
  | carry, 2 :: digits => (digitScan false digits).map (extendScan carry false)
  | carry, 3 :: digits => (digitScan true digits).map (extendScan carry true)
  | _, _ :: _ => none

private def finishScan (carry : Bool) (bits : List Bool) : ScanResult → HighLevelState
  | .atOneOrEnd digits => .E (if carry then retHL true bits (0 :: 0 :: digits)
                              else retHL false bits (0 :: digits))
  | .atZero digits => .E (if carry then retHL false bits (0 :: bumpHead digits)
                          else retHL true bits digits)

private theorem scanHL_eq_digitScan (digits : List ℕ) (carry : Bool) (bits : List Bool) :
    scanHL carry bits digits = (digitScan carry digits).map (finishScan carry bits) := by
  induction digits generalizing carry bits with
  | nil => cases carry <;> rfl
  | cons digit digits ih =>
    rcases digit with _ | _ | _ | _ | digit
    all_goals cases carry <;> first | rfl | skip
    all_goals change scanHL _ _ digits = ((digitScan _ digits).map _).map _
    all_goals rw [ih]
    all_goals first
      | cases digitScan false digits with
        | none => rfl
        | some result => cases result <;> rfl
      | cases digitScan true digits with
        | none => rfl
        | some result => cases result <;> rfl

def nextDigits (digits : List ℕ) : Option HighLevelState :=
  (digitScan false digits).map fun result => match result with
    | .atOneOrEnd digits => .E (2 :: digits)
    | .atZero digits => .E (3 :: bumpHead digits)

theorem highLevelNext_eq_nextDigits (digits : List ℕ) :
    highLevelNext (.E digits) = nextDigits digits := by
  rw [highLevelNext, scanHL_eq_digitScan]
  unfold nextDigits
  cases digitScan false digits with
  | none => rfl
  | some result => cases result <;> rfl

private theorem digitScan_twos_one (twos : ℕ) (tail : List ℕ) :
    digitScan false (List.replicate twos 2 ++ 1 :: tail) =
      some (.atOneOrEnd (List.replicate twos 2 ++ bumpHead tail)) := by
  induction twos with
  | zero => rfl
  | succ twos ih =>
    simp only [List.replicate_succ, List.cons_append]
    change (digitScan false _).map _ = _
    rw [ih]
    rfl

private theorem next_twos_one (twos : ℕ) (tail : List ℕ) :
    highLevelNext (.E (List.replicate twos 2 ++ 1 :: tail)) =
      some (.E (List.replicate (twos + 1) 2 ++ bumpHead tail)) := by
  rw [highLevelNext_eq_nextDigits, nextDigits, digitScan_twos_one, List.replicate_succ]
  rfl

private theorem digitScan_twos_four (twos : ℕ) :
    digitScan false (List.replicate twos 2 ++ [4]) = none := by
  induction twos with
  | zero => rfl
  | succ twos ih =>
    simp only [List.replicate_succ, List.cons_append]
    change (digitScan false _).map _ = none
    rw [ih]
    rfl

abbrev scanSteps (steps : ℕ) := (Option.bind · highLevelNext)^[steps]

private theorem consume_zeros (zeros twos : ℕ) :
    scanSteps zeros (some (.E (List.replicate twos 2 ++ 1 :: (List.replicate zeros 0 ++ [3])))) =
      some (.E (List.replicate (twos + zeros) 2 ++ [1, 3])) := by
  induction zeros generalizing twos with
  | zero => rfl
  | succ zeros ih =>
    rw [scanSteps, Function.iterate_succ_apply, Option.bind_some, next_twos_one]
    rw [@List.replicate_succ ℕ 0 zeros, List.cons_append]
    simpa only [scanSteps, bumpHead, Nat.add_assoc, Nat.add_comm 1 zeros] using ih (twos + 1)

theorem arbitrarily_delayed_halt (zeros : ℕ) :
    let start := some (HighLevelState.E (1 :: (List.replicate zeros 0 ++ [3])))
    scanSteps (zeros + 1) start = some (.E (List.replicate (zeros + 1) 2 ++ [4])) ∧
      scanSteps (zeros + 2) start = none := by
  dsimp only
  have last := consume_zeros zeros 0
  simp only [List.replicate_zero, List.nil_append, Nat.zero_add] at last
  have penultimate : scanSteps (zeros + 1) (some (.E (1 :: (List.replicate zeros 0 ++ [3])))) =
      some (.E (List.replicate (zeros + 1) 2 ++ [4])) := by
    rw [scanSteps, Function.iterate_succ_apply', ← scanSteps, last, Option.bind_some, next_twos_one]
    rfl
  exact ⟨penultimate, by
    rw [scanSteps, Function.iterate_succ_apply', ← scanSteps, penultimate, Option.bind_some,
      highLevelNext_eq_nextDigits, nextDigits, digitScan_twos_four]
    rfl⟩

end Odom1RB1RF.StackDigitScan
