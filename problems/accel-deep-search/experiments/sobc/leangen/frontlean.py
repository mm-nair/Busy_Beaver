import sys
from sobcgen import chain_lemma, lean_list
from tickgen import tick_lemmas, ZERO_ROT, TAIL
from frontgen import front_sequence

X0 = "[1, 1, 1, 1]"
Y0 = "[1, 1, 0, 1, 1, 1, 0, 1]"
X7 = "[0, 1, 1, 1]"
Y7 = "[0, 1, 1, 1, 1, 1, 1, 1]"


def rl(s):
    return lean_list(list(s[::-1]))


fronts, why = front_sequence(16, 40)
assert len(fronts) == 18
out = ["import AccelDeepSearch.SobcGeneral", "", "namespace AccelDeepSearch.Sobc", "", "open BusyBeaver SixState Turing", ""]
chains = {}
bodies = []
for i in range(17):
    segs = [("lit", fronts[i] + "1111"), ("blk", ZERO_ROT, "z"), ("lit", "101110" + TAIL)]
    used, text_, start, target = tick_lemmas(f"front_tick{i}", segs, ["z", "k"])
    chains.update(used)
    bodies.append(text_)
for n, args in sorted(chains.items()):
    out.append(chain_lemma(n, *args).replace("theorem chain", "theorem fchain"))
for b in bodies:
    out.append(b.replace(" chainL_", " fchainL_").replace(" chainR_", " fchainR_"))
for i in range(18):
    out.append(f"def frontR{i} : List (Fin 2) := {rl(fronts[i])}\n")
for i in range(17):
    out.append(f'''theorem front_step{i} (l : ListBlank (Fin 2)) (z k : ℕ) :
    (cfgN (l <+ frontR{i}) (List.replicate z 0) 0 k) [target]⊢⁺
      (cfgN (l <+ frontR{i + 1}) (List.replicate z 7) 3 (k + 2)) := by
  have h := front_tick{i} z k l
  have e1 : ((l <+ frontR{i}) <+ counterN (List.replicate z 0) 0) =
      (l <+ ((tailR ++ [0, 1, 1, 1, 0, 1]) ++ (({X0} ++ {Y0}) ^ z ++ ({X0} ++ frontR{i})))) := by
    rw [ListBlank.append_append]
    congr 1
    unfold counterN headN
    rw [show List.replicate z 0 = List.replicate z 0 ++ [] by simp, digitsR_replicate, digitsR]
    have hr := rot_pow {X0} {Y0} frontR{i} z
    simp only [List.append_assoc, List.append_nil] at hr ⊢
    rw [show lowR 0 = [0, 1, 1, 1, 0, 1] ++ {X0} from rfl, show chunkR 0 = {Y0} ++ {X0} from rfl]
    simp only [List.append_assoc]
    rw [hr]
  have e2 : ((l <+ frontR{i + 1}) <+ counterN (List.replicate z 7) 3) =
      (l <+ ((tailR ++ [0, 1, 1, 1, 1, 1]) ++ (({X7} ++ {Y7}) ^ z ++ ({X7} ++ frontR{i + 1})))) := by
    rw [ListBlank.append_append]
    congr 1
    unfold counterN headN
    rw [show List.replicate z 7 = List.replicate z 7 ++ [] by simp, digitsR_replicate, digitsR]
    have hr := rot_pow {X7} {Y7} frontR{i + 1} z
    simp only [List.append_assoc, List.append_nil] at hr ⊢
    rw [show lowR 3 = [0, 1, 1, 1, 1, 1] ++ {X7} from rfl, show chunkR 7 = {Y7} ++ {X7} from rfl]
    simp only [List.append_assoc]
    rw [hr]
  unfold cfgN
  rw [e1, e2, split3 l (tailR ++ [0, 1, 1, 1, 0, 1]), split3 l (tailR ++ [0, 1, 1, 1, 1, 1])]
  exact h
''')
out.append("end AccelDeepSearch.Sobc\n")
open(sys.argv[1], "w").write("\n".join(out))
