import BusyBeaver.Basic
import BusyBeaver.Bridge
import BusyBeaver.Cert

namespace M1RB1LF1LC1RD

open BusyBeaver Turing

def machine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC"

abbrev target : Machine (Fin 2) (Fin 6) := machine.toBB

def macroRDefs : List Cert.RDef := [
  .prove ⟨⟨5, true, [⟨[1], ⟨3, []⟩⟩, ⟨[0], ⟨1, []⟩⟩, ⟨[1], ⟨0, [1]⟩⟩], [⟨[1, 1, 0], ⟨2, [0, 1]⟩⟩]⟩, ⟨5, true, [⟨[1], ⟨3, []⟩⟩, ⟨[0], ⟨1, []⟩⟩, ⟨[1], ⟨3, [1]⟩⟩], [⟨[1, 1, 0], ⟨1, [0, 1]⟩⟩]⟩, true, false⟩
    [.rw false 0 .splitF, .rw false 0 .unpack, .step, .rw true 0 .splitF, .rw true 0 .unpack, .step, .rw true 0 .splitF, .rw true 0 .unpack, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .rw false 0 .splitF, .rw false 0 .unpack, .step, .step, .rw true 0 .merge, .rw true 0 .merge, .rw true 2 .merge, .rw true 2 .merge, .rw true 2 .merge, .rw false 0 (.pack 3), .rw false 0 .merge, .done],
  .iter 0 ⟨5, true, [⟨[1], ⟨3, []⟩⟩, ⟨[0], ⟨1, []⟩⟩, ⟨[1], ⟨0, [1]⟩⟩], [⟨[1, 1, 0], ⟨1, [0, 1]⟩⟩]⟩ 1 [3, 0],
  .prove ⟨⟨2, true, [⟨[0], ⟨2, []⟩⟩, ⟨[1], ⟨2, [3]⟩⟩, ⟨[0, 1, 1], ⟨2, []⟩⟩], [⟨[0], ⟨6, []⟩⟩]⟩, ⟨2, true, [⟨[0], ⟨2, []⟩⟩, ⟨[1], ⟨11, [3]⟩⟩], [⟨[0], ⟨3, []⟩⟩]⟩, true, false⟩
    [.rw false 0 .splitF, .rw false 0 .unpack, .step, .rw false 0 .splitF, .rw false 0 .unpack, .step, .rw false 0 .splitF, .rw false 0 .unpack, .step, .step, .step, .rw true 0 .splitF, .rw true 0 .unpack, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .rw true 0 .splitF, .step, .rw true 0 .splitF, .step, .rw true 0 (.group 3), .shift, .rw true 0 .splitF, .rw true 0 .unpack, .step, .rw true 3 .splitF, .rw true 3 .unpack, .rw true 0 .merge, .rw true 0 .merge, .rw true 2 .merge, .rw false 1 (.pack 3), .rw false 0 .merge, .rw false 1 (.pack 3), .rw false 0 .merge, .app 1 [⟨2, []⟩, ⟨1, [1]⟩], .rw false 0 .unpack, .step, .rw true 0 .splitF, .rw true 0 .unpack, .step, .rw true 0 .splitF, .rw true 0 .unpack, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .rw true 0 .merge, .rw true 1 .merge, .rw true 1 .merge, .rw true 1 .merge, .rw true 1 .merge, .rw true 1 .merge, .rw true 1 .merge, .rw true 2 .zdrop, .done],
  .prove ⟨⟨2, true, [⟨[0], ⟨2, []⟩⟩, ⟨[1], ⟨2, [3]⟩⟩, ⟨[0, 1, 1], ⟨1, []⟩⟩, ⟨[0], ⟨1, []⟩⟩], [⟨[0], ⟨6, []⟩⟩]⟩, ⟨2, true, [⟨[0], ⟨2, []⟩⟩, ⟨[1], ⟨9, [3]⟩⟩], [⟨[0], ⟨3, []⟩⟩]⟩, true, false⟩
    [.rw false 0 .splitF, .rw false 0 .unpack, .step, .rw false 0 .splitF, .rw false 0 .unpack, .step, .rw false 0 .splitF, .rw false 0 .unpack, .step, .step, .step, .rw true 0 .splitF, .rw true 0 .unpack, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .rw true 0 .splitF, .step, .rw true 0 .splitF, .step, .rw true 0 (.group 3), .shift, .rw true 0 .unpack, .step, .rw true 0 .merge, .rw true 0 .merge, .rw true 2 (.zins [1]), .rw false 1 (.pack 3), .rw false 0 .merge, .rw false 1 (.pack 3), .rw false 0 .merge, .app 1 [⟨0, []⟩, ⟨1, [1]⟩], .rw false 0 .unpack, .step, .rw true 0 .splitF, .rw true 0 .unpack, .step, .rw true 0 .splitF, .rw true 0 .unpack, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .step, .rw true 0 .merge, .rw true 1 .merge, .rw true 1 .merge, .rw true 1 .merge, .rw true 1 .merge, .rw true 1 .merge, .rw true 1 .merge, .done]]

def absorbRule : Cert.Rule := ⟨⟨2, true, [⟨[0], ⟨2, []⟩⟩, ⟨[1], ⟨2, [3]⟩⟩, ⟨[0, 1, 1], ⟨2, []⟩⟩], [⟨[0], ⟨6, []⟩⟩]⟩, ⟨2, true, [⟨[0], ⟨2, []⟩⟩, ⟨[1], ⟨11, [3]⟩⟩], [⟨[0], ⟨3, []⟩⟩]⟩, true, false⟩

def mergeRule : Cert.Rule := ⟨⟨2, true, [⟨[0], ⟨2, []⟩⟩, ⟨[1], ⟨2, [3]⟩⟩, ⟨[0, 1, 1], ⟨1, []⟩⟩, ⟨[0], ⟨1, []⟩⟩], [⟨[0], ⟨6, []⟩⟩]⟩, ⟨2, true, [⟨[0], ⟨2, []⟩⟩, ⟨[1], ⟨9, [3]⟩⟩], [⟨[0], ⟨3, []⟩⟩]⟩, true, false⟩

theorem macroRDefs_isSome : (Cert.buildRules target [] macroRDefs).isSome = true := by
  decide

theorem ruleOK_of_getElem {k : ℕ} {r : Cert.Rule}
    (h : (Cert.buildRules target [] macroRDefs).bind (fun rs => rs[k]?) = some r) :
    Cert.RuleOK target r := by
  cases hb : Cert.buildRules target [] macroRDefs with
  | none => rw [hb] at h; cases h
  | some rs =>
    rw [hb] at h
    exact Cert.buildRules_sound target macroRDefs [] rs (by simp) hb r
      (List.mem_of_getElem? h)

theorem absorbRule_ok : Cert.RuleOK target absorbRule :=
  ruleOK_of_getElem (k := 2) (by rfl)

theorem mergeRule_ok : Cert.RuleOK target mergeRule :=
  ruleOK_of_getElem (k := 3) (by rfl)

theorem absorb_reachesPlus (t : ℕ) (tl tr : ListBlank (Fin 2)) :
    ReachesPlus target (absorbRule.lhs.den (fun _ => t) tl tr)
      (absorbRule.rhs.den (fun _ => t) tl tr) :=
  (absorbRule_ok (fun _ => t) tl tr (fun h => by simp [absorbRule] at h)).2 rfl

theorem merge_reachesPlus (t : ℕ) (tl tr : ListBlank (Fin 2)) :
    ReachesPlus target (mergeRule.lhs.den (fun _ => t) tl tr)
      (mergeRule.rhs.den (fun _ => t) tl tr) :=
  (mergeRule_ok (fun _ => t) tl tr (fun h => by simp [mergeRule] at h)).2 rfl

end M1RB1LF1LC1RD
