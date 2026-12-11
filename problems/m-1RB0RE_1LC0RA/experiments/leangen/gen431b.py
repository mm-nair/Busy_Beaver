import re
import sys

TM = "1LB0LE_1RC0LA_0RD1RB_1RA1RE_0RB0RF_1RD---"
STATES = "ABCDEF"
RIGHT = ["default"]
LEFT = ["l"]
WATCH = [None]
STOPLEFT = [False]
CARRYL = [False]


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
    expr = LEFT[0]
    trim = LEFT[0] == "default"
    for i in range(upto_seg):
        s = segs[i]
        if s[0] == "lit":
            c = list(s[1])
            if trim:
                while c and c[0] == 0:
                    c.pop(0)
            if c:
                expr = f"({expr} <+ {lean_list(c[::-1])})"
                trim = False
        else:
            expr = f"({expr} <+ {block_pow(s[1][::-1], s[2])})"
            trim = False
    if upto_off is not None:
        s = segs[upto_seg]
        part = list(s[1][:upto_off])
        if trim:
            while part and part[0] == 0:
                part.pop(0)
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
    expr = RIGHT[0]
    for p in reversed(parts):
        expr = f"({p} +> {expr})"
    return expr


def render(snap, form):
    segs, si, off, st = snap
    segs = [(s[0], cells(s[1])) + ((s[2],) if s[0] == "blk" else ()) for s in segs]
    if segs and segs[-1][0] == "lit" and RIGHT[0] == "default":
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
    if form == "afterCR":
        return render((snap[0], snap[1] + 1, snap[2], snap[3]), "on")
    if form == "fellL":
        return f"({LEFT[0]} <{{{{{st}}}}} {right_expr(segs, 0, None)})"
    if form == "afterR":
        return f"({left_expr(segs, si + 1, None)} {{{{{st}}}}}> {right_expr(segs, si + 1, None)})"
    raise ValueError(form)


class ChainFail(RuntimeError):
    def __init__(self, msg, events, used):
        RuntimeError.__init__(self, msg)
        self.events = events
        self.used = used


def carry_right(state, c, word):
    t = list(c) + list(word)
    d = len(c)
    size = len(t)
    pos = d
    st = state
    n = 0
    while 0 <= pos < size:
        tr = TABLE[(st, t[pos])]
        if tr is None:
            return None
        v, dd, ns = tr
        t[pos] = v
        pos += dd
        st = ns
        n += 1
        if n > 2000:
            return None
    if pos < size or st != state or t[size - d:] != list(c):
        return None
    return t[:size - d]


def carry_left(state, word, c):
    t = list(word) + list(c)
    w = len(word)
    pos = w - 1
    st = state
    n = 0
    while 0 <= pos < len(t):
        tr = TABLE[(st, t[pos])]
        if tr is None:
            return None
        v, dd, ns = tr
        t[pos] = v
        pos += dd
        st = ns
        n += 1
        if n > 2000:
            return None
    if pos >= 0 or st != state or t[:len(c)] != list(c):
        return None
    return t[len(c):]


def peel_var(v):
    m = re.fullmatch(r"\((\w+) \+ (\d+)\)", v)
    if not m or int(m.group(2)) < 1:
        return None
    p = int(m.group(2)) - 1
    return "(%s + %d)" % (m.group(1), p) if p > 0 else "(%s + 0)" % m.group(1)


def run(tape, stop, max_steps=10 ** 6, allow_peel=False):
    events = [("start", tape.snapshot(), "on")]
    tape.peels_pending = 0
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
            events.append(("halt", tape.snapshot(), "on", tape.peels_pending))
            return events, used
        v, d, ns = tr
        s[1][tape.off] = v
        tape.off += d
        tape.state = ns
        steps += 1
        if WATCH[0] is not None and 0 <= tape.off < len(s[1]) and WATCH[0](tape):
            events.append(("end", tape.snapshot(), "on", tape.peels_pending))
            tape.peels_pending = 0
            return events, used
        if steps > max_steps:
            raise RuntimeError("too many steps")
        if tape.off >= len(s[1]):
            if tape.si == len(segs) - 1:
                if RIGHT[0] != "default":
                    if WATCH[0] is not None and WATCH[0](tape):
                        events.append(("end", tape.snapshot(), "on", tape.peels_pending))
                        tape.peels_pending = 0
                        return events, used
                    raise RuntimeError("fell into symbolic right context")
                s[1].append(0)
                if stop(tape, "extend"):
                    events.append(("end", tape.snapshot(), "on", tape.peels_pending))
                    tape.peels_pending = 0
                    return events, used
                continue
            j = tape.si + 1
            if segs[j][0] == "blk":
                events.append(("exitR", (tape.snapshot()[0], j, None, STATES[tape.state]), "exitR", tape.peels_pending))
                tape.peels_pending = 0
                out = chain(tape.state, segs[j][1], 1)
                if out is None:
                    done = False
                    for d in range(1, 13):
                        if d > len(s[1]):
                            break
                        c = s[1][len(s[1]) - d:]
                        o = carry_right(tape.state, c, segs[j][1])
                        if o is None:
                            continue
                        events.pop()
                        s[1] = s[1][:len(s[1]) - d]
                        segs.insert(j, ["lit", list(c)])
                        j += 1
                        events.append(("exitR", (tape.snapshot()[0], j, None, STATES[tape.state]), "exitR"))
                        name = "carryR_%s_%s_%s" % (STATES[tape.state], text(c), text(segs[j][1]))
                        used[name] = ("carryR", STATES[tape.state], text(c), text(segs[j][1]), text(o))
                        segs[j][1] = list(o)
                        if j + 1 >= len(segs):
                            segs.append(["lit", []])
                        segs[j + 1][1][0:0] = list(c)
                        del segs[j - 1]
                        j -= 1
                        if len(segs[j + 1][1]) == d:
                            segs[j + 1][1].append(0)
                        tape.si = j + 1
                        tape.off = d
                        events.append(("carryR", (tape.snapshot()[0], j, d, STATES[tape.state]), "afterCR", name, j, d))
                        done = True
                        break
                    if done:
                        continue
                    if allow_peel and peel_var(segs[j][2]):
                        ev=events.pop()
                        tape.peels_pending = ev[3] if len(ev) > 3 else 0
                        segs[j][2] = peel_var(segs[j][2])
                        word = list(segs[j][1])
                        cur = segs[tape.si][1]
                        start = len(cur)
                        cur.extend(word)
                        tape.off = start
                        tape.peels_pending += 1
                        continue
                    raise ChainFail("no right chain over block %d in state %s var %s" % (j, STATES[tape.state], segs[j][2]), events, used)
                name = "chainR_%s_%s" % (STATES[tape.state], text(segs[j][1]))
                used[name] = (STATES[tape.state], 1, text(segs[j][1]), text(out))
                segs[j][1] = out
                events.append(("chainR", (tape.snapshot()[0], j, None, STATES[tape.state]), "afterR", name, j))
                if j + 1 >= len(segs):
                    segs.append(["lit", []])
                if segs[j + 1][0] != "lit":
                    raise RuntimeError("adjacent blocks")
                if not segs[j + 1][1]:
                    if RIGHT[0] != "default" and j + 1 == len(segs) - 1:
                        tape.si = j + 1
                        tape.off = 0
                        if WATCH[0] is not None and WATCH[0](tape):
                            events.append(("end", tape.snapshot(), "on", tape.peels_pending))
                            tape.peels_pending = 0
                            return events, used
                        raise RuntimeError("fell into symbolic right context")
                    segs[j + 1][1].append(0)
                tape.si = j + 1
                tape.off = 0
                if WATCH[0] is not None and WATCH[0](tape):
                    events.append(("end", tape.snapshot(), "on", tape.peels_pending))
                    tape.peels_pending = 0
                    return events, used
            else:
                tape.si = j
                tape.off = 0
                if WATCH[0] is not None and WATCH[0](tape):
                    events.append(("end", tape.snapshot(), "on", tape.peels_pending))
                    tape.peels_pending = 0
                    return events, used
        elif tape.off < 0:
            if tape.si == 0:
                if LEFT[0] == "default" and segs[0][0] == "lit":
                    segs[0][1].insert(0, 0)
                    tape.off = 0
                    continue
                if STOPLEFT[0]:
                    events.append(("fellL", (tape.snapshot()[0], 0, None, STATES[tape.state]), "fellL", tape.peels_pending))
                    return events, used
                raise RuntimeError("fell into symbolic left context")
            j = tape.si - 1
            if segs[j][0] == "blk":
                events.append(("enterL", (tape.snapshot()[0], j, None, STATES[tape.state]), "enterL", tape.peels_pending))
                saved_peels = tape.peels_pending
                tape.peels_pending = 0
                out = chain(tape.state, segs[j][1], -1)
                if out is None and CARRYL[0]:
                    cur = segs[tape.si][1]
                    found = None
                    for d in range(1, 13):
                        if d > len(cur):
                            break
                        o = carry_left(tape.state, segs[j][1], cur[:d])
                        if o is not None:
                            found = (d, o)
                            break
                    if found is not None and j >= 1 and segs[j - 1][0] == "lit" and segs[j - 1][1]:
                        d, o = found
                        events.pop()
                        c = list(cur[:d]); rest = list(cur[d:])
                        si0 = tape.si
                        segs[si0] = ["lit", c]
                        segs.insert(si0 + 1, ["lit", rest])
                        events.append(("enterL", (tape.snapshot()[0], j, None, STATES[tape.state]), "enterL", saved_peels))
                        name = "carryL_%s_%s_%s" % (STATES[tape.state], text(segs[j][1]), text(c))
                        used[name] = ("carryL", STATES[tape.state], text(segs[j][1]), text(c), text(o))
                        var = segs[j][2]
                        leftstr = left_expr([(x[0], list(x[1])) + ((x[2],) if x[0] == "blk" else ()) for x in segs], j, None)
                        rightstr = right_expr([(x[0], list(x[1])) + ((x[2],) if x[0] == "blk" else ()) for x in segs], si0 + 1, None)
                        segs[j], segs[si0] = ["lit", c], ["blk", list(o), var]
                        events.append(("carryL", (tape.snapshot()[0], j, None, STATES[tape.state]), "afterL", name, var, leftstr, rightstr))
                        if not segs[si0 + 1][1]:
                            del segs[si0 + 1]
                        tape.si = j - 1
                        tape.off = len(segs[j - 1][1]) - 1
                        continue
                if out is None and allow_peel and peel_var(segs[j][2]):
                    events.pop()
                    tape.peels_pending = saved_peels
                    segs[j][2] = peel_var(segs[j][2])
                    word = list(segs[j][1])
                    segs[tape.si][1][0:0] = word
                    tape.off = len(word) - 1
                    tape.peels_pending += 1
                    continue
                if out is None:
                    raise RuntimeError("no left chain over block %d in state %s var %s" % (j, STATES[tape.state], segs[j][2]))
                name = "chainL_%s_%s" % (STATES[tape.state], text(segs[j][1]))
                used[name] = (STATES[tape.state], -1, text(segs[j][1]), text(out))
                segs[j][1] = out
                events.append(("chainL", (tape.snapshot()[0], j, None, STATES[tape.state]), "afterL", name, j))
                if j == 0 or segs[j - 1][0] != "lit" or not segs[j - 1][1]:
                    raise RuntimeError("block without literal on its left")
                tape.si = j - 1
                tape.off = len(segs[j - 1][1]) - 1
                if WATCH[0] is not None and WATCH[0](tape):
                    events.append(("end", tape.snapshot(), "on", tape.peels_pending))
                    tape.peels_pending = 0
                    return events, used
            else:
                tape.si = j
                tape.off = len(segs[j][1]) - 1
                if WATCH[0] is not None and WATCH[0](tape):
                    events.append(("end", tape.snapshot(), "on", tape.peels_pending))
                    tape.peels_pending = 0
                    return events, used


def chain_lemma(name, state, direction, word, out=None, extra=None):
    if state == "carryL":
        st, w, c, o = direction, word, out, extra
        Wr = lean_list(list(cells(w))[::-1])
        C = lean_list(cells(c))
        O = lean_list(cells(o))
        return f"""theorem {name} (k : ℕ) (l r : ListBlank (Fin 2)) :
    ((l <+ ({Wr} ^ k)) <{{{{{st}}}}} ({C} +> r)) [target]⊢* (l <{{{{{st}}}}} ({C} +> (({O} ^ k) +> r))) := by
  induction k generalizing r with
  | zero => bb_refl
  | succ k ih =>
    have h1 : ((l <+ ({Wr} ^ (k + 1))) <{{{{{st}}}}} ({C} +> r)) [target]⊢⁺
        ((l <+ ({Wr} ^ k)) <{{{{{st}}}}} ({C} +> ({O} +> r))) := by
      rw [ListBlank.append_pow_succ]
      bb_steps
    have h2 := ih ({O} +> r)
    rw [ListBlank.append_pow_succ'] at h2
    exact (h1.trans_star h2).to_star
"""
    if state == "carryR":
        st, c, w, o = direction, word, out, extra
        C = lean_list(list(c[::-1]))
        W = lean_list(list(w))
        O = lean_list(list(o[::-1]))
        return f"""theorem {name} (k : ℕ) (l r : ListBlank (Fin 2)) :
    ((l <+ {C}) {{{{{st}}}}}> (({W} ^ k) +> r)) [target]⊢* (((l <+ ({O} ^ k)) <+ {C}) {{{{{st}}}}}> r) := by
  induction k generalizing l r with
  | zero => bb_refl
  | succ k ih =>
    have h1 : ((l <+ {C}) {{{{{st}}}}}> (({W} ^ (k + 1)) +> r)) [target]⊢⁺
        (((l <+ {O}) <+ {C}) {{{{{st}}}}}> (({W} ^ k) +> r)) := by
      rw [ListBlank.append_pow_succ]
      bb_steps
    have h2 := ih (l <+ {O}) r
    rw [ListBlank.append_pow_succ'] at h2
    exact (h1.trans_star h2).to_star
"""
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
    rb = " (r : ListBlank (Fin 2))" if RIGHT[0] == "r" else ""
    lb = " (l : ListBlank (Fin 2))" if LEFT[0] == "l" else ""
    lines = [f"theorem {name} {binders}{lb}{rb} :",
             f"    {first} [target]⊢⁺",
             f"      {last} := by"]
    pieces = []
    for idx in range(len(events) - 1):
        a, b = events[idx], events[idx + 1]
        h = f"h{idx}"
        if b[0] == "carryL":
            lines.append(f"  have {h} := {b[3]} {b[4]} {b[5]} {b[6]}")
            pieces.append((h, "star"))
            continue
        if b[0] == "carryR":
            segs0 = a[1][0]
            segs0 = [(x[0], cells(x[1])) + ((x[2],) if x[0] == "blk" else ()) for x in segs0]
            jb = a[1][1]
            var = segs0[jb][2]
            left = left_expr(segs0, jb - 1, None)
            right = right_expr(segs0, jb + 1, None)
            lines.append(f"  have {h} := {b[3]} {var} {left} {right}")
            pieces.append((h, "star"))
            continue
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
            npeel = b[3] if len(b) > 3 and isinstance(b[3], int) else 0
            lines.append("    try simp only [ListBlank.append_pow_succ]")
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
