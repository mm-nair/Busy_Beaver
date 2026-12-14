import M1RB0RE.Sweep

namespace M1RB0RE

open BusyBeaver SixState Turing

def holdoutMachine : ConjectureMachines.Machine 6 2 :=
  load_rle_machine% "1RB0RE_1LC0RA_0LD1LB_1LA1LE_0LB0LF_1LD---"

abbrev holdout : Machine (Fin 2) (Fin 6) :=
  holdoutMachine.toBB

def mirrorCfg (c : Cfg (Fin 2) (Fin 6)) : Cfg (Fin 2) (Fin 6) :=
  ⟨c.q, ⟨c.tape.1, c.tape.3, c.tape.2⟩⟩

theorem step_mirrorCfg (c : Cfg (Fin 2) (Fin 6)) :
    step target (mirrorCfg c) = (step holdout c).map mirrorCfg := by
  rcases c with ⟨_ | ⟨_ | _ | _ | _ | _ | _ | q, hq⟩, ⟨⟨_ | _ | h, hh⟩, l, r⟩⟩ <;>
    rfl

theorem multiStep_mirrorCfg (n : ℕ) (c : Cfg (Fin 2) (Fin 6)) :
    multiStep target (mirrorCfg c) n = (multiStep holdout c n).map mirrorCfg := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [multiStep_succ, multiStep_succ, step_mirrorCfg]
    rcases step holdout c with _ | c'
    · rfl
    · exact ih c'

theorem mirrorCfg_init : mirrorCfg (init []) = init [] := rfl

theorem isNotHalt_holdout_of_mirror (h : IsNotHalt target) : IsNotHalt holdout := by
  intro cfg ⟨n, hn⟩
  have hm : multiStep target (init []) n = some (mirrorCfg cfg) := by
    have := multiStep_mirrorCfg n (init [])
    rw [hn, mirrorCfg_init] at this
    exact this
  have hs := h (mirrorCfg cfg) ⟨n, hm⟩
  rw [step_mirrorCfg, Option.isSome_map] at hs
  exact hs

end M1RB0RE
