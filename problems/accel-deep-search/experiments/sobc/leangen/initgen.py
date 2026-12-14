import sys
from sobcgen import TABLE, STATES, lean_list
from tickgen import HEADER


def config(tape, pos, st):
    ones = [p for p in tape if tape[p] == 1]
    lo = min(ones + [pos])
    hi = max(ones + [pos])
    left = [tape.get(p, 0) for p in range(pos - 1, lo - 1, -1)]
    while left and left[-1] == 0:
        left.pop()
    right = [tape.get(p, 0) for p in range(pos, hi + 1)]
    while right and right[-1] == 0:
        right.pop()
    lexpr = f"((default : ListBlank (Fin 2)) <+ {lean_list(left)})" if left else "(default : ListBlank (Fin 2))"
    rexpr = f"({lean_list(right)} +> (default : ListBlank (Fin 2)))" if right else "(default : ListBlank (Fin 2))"
    return f"({lexpr} {{{{{STATES[st]}}}}}> {rexpr})"


def generate(total, chunk, out):
    tape = {}
    pos = 0
    st = 0
    cfgs = [config(tape, pos, st)]
    marks = [0]
    for k in range(1, total + 1):
        b = tape.get(pos, 0)
        v, d, ns = TABLE[(st, b)]
        tape[pos] = v
        pos += d
        st = ns
        if k % chunk == 0 or k == total:
            cfgs.append(config(tape, pos, st))
            marks.append(k)
    with open(out, "w") as f:
        f.write(HEADER.replace("namespace AccelDeepSearch.Sobc", "namespace AccelDeepSearch.Sobc").replace("import BusyBeaver.Basic\nimport BusyBeaver.Bridge\n", "import AccelDeepSearch.SobcTick\n").split("def machine")[0])
        for i in range(len(cfgs) - 1):
            f.write(f"set_option maxHeartbeats 40000000 in\nset_option maxRecDepth 200000 in\ntheorem init_seg{i} :\n    {cfgs[i]} [target]⊢⁺\n      {cfgs[i + 1]} := by\n  bb_steps\n\n")
        f.write("theorem init_reaches_tick_start :\n")
        f.write(f"    (init [] : Cfg (Fin 2) (Fin 6)) [target]⊢⁺\n      {cfgs[-1]} := by\n")
        f.write("  have h_init : (init [] : Cfg (Fin 2) (Fin 6)) = ((default : ListBlank (Fin 2)) {{A}}> (default : ListBlank (Fin 2))) := rfl\n")
        f.write("  rw [h_init]\n")
        expr = "init_seg0"
        for i in range(1, len(cfgs) - 1):
            expr = f"({expr}.trans init_seg{i})"
        f.write(f"  exact {expr}\n\nend AccelDeepSearch.Sobc\n")


if __name__ == "__main__":
    generate(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3])
