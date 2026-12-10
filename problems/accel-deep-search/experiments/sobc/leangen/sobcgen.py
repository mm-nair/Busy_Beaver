import sys

TM = "1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC"
STATES = "ABCDEF"


def parse(tm):
    table = {}
    for i, group in enumerate(tm.split("_")):
        for b in range(2):
            t = group[3 * b:3 * b + 3]
            table[(i, b)] = None if t[2] == "-" else (int(t[0]), 1 if t[1] == "R" else -1, ord(t[2]) - 65)
    return table


TABLE = parse(TM)


def cells(s):
    return [int(c) for c in s]


def text(c):
    return "".join(map(str, c))


def chain(state, word, direction):
    c = list(word)
    size = len(c)
    pos = 0 if direction == 1 else size - 1
    st = state
    n = 0
    while 0 <= pos < size:
        tr = TABLE[(st, c[pos])]
        if tr is None:
            return None
        v, d, ns = tr
        c[pos] = v
        pos += d
        st = ns
        n += 1
        if n > 500:
            return None
    if (1 if pos >= size else -1) != direction or st != state:
        return None
    return c


class Tape:
    def __init__(self, segments, head_segment, head_offset, state):
        self.segs = [list(s) if s[0] == "lit" else list(s) for s in segments]
        for s in self.segs:
            if s[0] == "lit":
                s[1] = cells(s[1]) if isinstance(s[1], str) else list(s[1])
            else:
                s[1] = cells(s[1]) if isinstance(s[1], str) else list(s[1])
        self.si = head_segment
        self.off = head_offset
        self.state = state

    def snapshot(self):
        return [(s[0], text(s[1])) + ((s[2],) if s[0] == "blk" else ()) for s in self.segs], self.si, self.off, STATES[self.state]


def lean_list(c):
    return "([" + ", ".join(str(x) for x in c) + "] : List (Fin 2))"


def block_pow(word_rev, var):
    return f"({lean_list(word_rev)} ^ {var})"


def left_expr(segs, upto_seg, upto_off):
    expr = "l"
    for i in range(upto_seg):
        s = segs[i]
        if s[0] == "lit":
            if s[1]:
                expr = f"({expr} <+ {lean_list(s[1][::-1])})"
        else:
            expr = f"({expr} <+ {block_pow(s[1][::-1], s[2])})"
    if upto_off is not None:
        s = segs[upto_seg]
        part = s[1][:upto_off]
        if part:
            expr = f"({expr} <+ {lean_list(part[::-1])})"
    return expr


def right_expr(segs, from_seg, from_off):
    parts = []
    if from_off is not None:
        s = segs[from_seg]
        part = s[1][from_off:]
        if part:
            parts.append(lean_list(part))
        start = from_seg + 1
    else:
        start = from_seg
    for i in range(start, len(segs)):
        s = segs[i]
        if s[0] == "lit":
            if s[1]:
                parts.append(lean_list(s[1]))
        else:
            parts.append(block_pow(s[1], s[2]))
    expr = "default"
    for p in reversed(parts):
        expr = f"({p} +> {expr})"
    return expr


def render(snap, form):
    segs, si, off, st = snap
    segs = [(s[0], cells(s[1])) + ((s[2],) if s[0] == "blk" else ()) for s in segs]
    if segs and segs[-1][0] == "lit":
        last = list(segs[-1][1])
        keep = (off + 1) if (form == "on" and si == len(segs) - 1) else 0
        while len(last) > keep and last[-1] == 0:
            last.pop()
        if form == "on" and si == len(segs) - 1 and len(last) == off + 1 and last[-1] == 0:
            last.pop()
        segs[-1] = ("lit", last)
    if form == "on":
        return f"({left_expr(segs, si, off)} {{{{{st}}}}}> {right_expr(segs, si, off)})"
    if form == "enterL":
        return f"({left_expr(segs, si + 1, None)} <{{{{{st}}}}} {right_expr(segs, si + 1, None)})"
    if form == "afterL":
        return f"({left_expr(segs, si, None)} <{{{{{st}}}}} {right_expr(segs, si, None)})"
    if form == "exitR":
        return f"({left_expr(segs, si, None)} {{{{{st}}}}}> {right_expr(segs, si, None)})"
    if form == "afterR":
        return f"({left_expr(segs, si + 1, None)} {{{{{st}}}}}> {right_expr(segs, si + 1, None)})"
    raise ValueError(form)


def run(tape, stop, max_steps=10 ** 6):
    events = [("start", tape.snapshot(), "on")]
    segs = tape.segs
    used = {}
    steps = 0
    while True:
        s = segs[tape.si]
        if s[0] != "lit":
            raise RuntimeError("head inside block")
        if tape.off < 0 or tape.off >= len(s[1]):
            raise RuntimeError("bad offset")
        b = s[1][tape.off]
        tr = TABLE[(tape.state, b)]
        if tr is None:
            events.append(("halt", tape.snapshot(), "on"))
            return events, used
        v, d, ns = tr
        s[1][tape.off] = v
        tape.off += d
        tape.state = ns
        steps += 1
        if steps > max_steps:
            raise RuntimeError("too many steps")
        if tape.off >= len(s[1]):
            if tape.si == len(segs) - 1:
                s[1].append(0)
                if stop(tape, "extend"):
                    events.append(("end", tape.snapshot(), "on"))
                    return events, used
                continue
            j = tape.si + 1
            if segs[j][0] == "blk":
                events.append(("exitR", (tape.snapshot()[0], j, None, STATES[tape.state]), "exitR"))
                out = chain(tape.state, segs[j][1], 1)
                if out is None:
                    raise RuntimeError("no right chain over block %d in state %s" % (j, STATES[tape.state]))
                name = "chainR_%s_%s" % (STATES[tape.state], text(segs[j][1]))
                used[name] = (STATES[tape.state], 1, text(segs[j][1]), text(out))
                segs[j][1] = out
                events.append(("chainR", (tape.snapshot()[0], j, None, STATES[tape.state]), "afterR", name, j))
                if j + 1 >= len(segs):
                    segs.append(["lit", []])
                if segs[j + 1][0] != "lit":
                    raise RuntimeError("adjacent blocks")
                if not segs[j + 1][1]:
                    segs[j + 1][1].append(0)
                tape.si = j + 1
                tape.off = 0
            else:
                tape.si = j
                tape.off = 0
        elif tape.off < 0:
            if tape.si == 0:
                raise RuntimeError("fell into symbolic left context")
            j = tape.si - 1
            if segs[j][0] == "blk":
                events.append(("enterL", (tape.snapshot()[0], j, None, STATES[tape.state]), "enterL"))
                out = chain(tape.state, segs[j][1], -1)
                if out is None:
                    raise RuntimeError("no left chain over block %d in state %s" % (j, STATES[tape.state]))
                name = "chainL_%s_%s" % (STATES[tape.state], text(segs[j][1]))
                used[name] = (STATES[tape.state], -1, text(segs[j][1]), text(out))
                segs[j][1] = out
                events.append(("chainL", (tape.snapshot()[0], j, None, STATES[tape.state]), "afterL", name, j))
                if j == 0 or segs[j - 1][0] != "lit" or not segs[j - 1][1]:
                    raise RuntimeError("block without literal on its left")
                tape.si = j - 1
                tape.off = len(segs[j - 1][1]) - 1
            else:
                tape.si = j
                tape.off = len(segs[j][1]) - 1


def chain_lemma(name, state, direction, word, out):
    if direction == 1:
        a = lean_list(list(word))
        b = lean_list(list(out[::-1]))
        return f"""theorem {name} (k : ℕ) (l r : ListBlank (Fin 2)) :
    (l {{{{{state}}}}}> (({a} ^ k) +> r)) [target]⊢* ((l <+ ({b} ^ k)) {{{{{state}}}}}> r) := by
  induction k generalizing l r with
  | zero => bb_refl
  | succ k ih =>
    have h1 : (l {{{{{state}}}}}> (({a} ^ (k + 1)) +> r)) [target]⊢⁺
        (({b} +> l) {{{{{state}}}}}> (({a} ^ k) +> r)) := by
      rw [ListBlank.append_pow_succ]
      bb_steps
    have h2 := ih ({b} +> l) r
    rw [ListBlank.append_pow_succ'] at h2
    exact (h1.trans_star h2).to_star
"""
    a = lean_list(list(word[::-1]))
    b = lean_list(list(out))
    return f"""theorem {name} (k : ℕ) (l r : ListBlank (Fin 2)) :
    ((l <+ ({a} ^ k)) <{{{{{state}}}}} r) [target]⊢* (l <{{{{{state}}}}} (({b} ^ k) +> r)) := by
  induction k generalizing l r with
  | zero => bb_refl
  | succ k ih =>
    have h1 : ((l <+ ({a} ^ (k + 1))) <{{{{{state}}}}} r) [target]⊢⁺
        ((l <+ ({a} ^ k)) <{{{{{state}}}}} ({b} +> r)) := by
      rw [ListBlank.append_pow_succ]
      bb_steps
    have h2 := ih l ({b} +> r)
    rw [ListBlank.append_pow_succ'] at h2
    exact (h1.trans_star h2).to_star
"""


def macro_lemma(name, variables, events, start_form="on", end_form="on"):
    binders = " ".join(f"({v} : ℕ)" for v in variables)
    first = render(events[0][1], events[0][2])
    last = render(events[-1][1], events[-1][2])
    lines = [f"theorem {name} {binders} (l : ListBlank (Fin 2)) :",
             f"    {first} [target]⊢⁺",
             f"      {last} := by"]
    pieces = []
    for idx in range(len(events) - 1):
        a, b = events[idx], events[idx + 1]
        h = f"h{idx}"
        if b[0] in ("chainL", "chainR"):
            segs, j = b[1][0], b[4]
            segs = [(s[0], cells(s[1])) + ((s[2],) if s[0] == "blk" else ()) for s in segs]
            var = segs[j][2]
            left = left_expr(segs, j, None)
            right = right_expr(segs, j + 1, None)
            lines.append(f"  have {h} := {b[3]} {var} {left} {right}")
            pieces.append((h, "star"))
        else:
            lines.append(f"  have {h} : {render(a[1], a[2])} [target]⊢⁺ {render(b[1], b[2])} := by")
            lines.append("    bb_steps")
            pieces.append((h, "plus"))
    expr, kind = pieces[0]
    for h, kd in pieces[1:]:
        if kind == "plus" and kd == "plus":
            expr = f"({expr}.trans {h})"
        elif kind == "plus" and kd == "star":
            expr = f"({expr}.trans_star {h})"
        elif kind == "star" and kd == "plus":
            expr = f"({expr}.trans_plus {h})"
            kind = "plus"
        else:
            expr = f"({expr}.trans {h})"
    if kind == "star":
        raise RuntimeError("macro lemma has no literal step")
    lines.append(f"  exact {expr}")
    return "\n".join(lines) + "\n"
