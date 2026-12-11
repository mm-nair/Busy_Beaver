import argparse
import math
import sys

from qiskit import QuantumCircuit, transpile
from qiskit.circuit.library import DiagonalGate
from qiskit.primitives import StatevectorSampler

TM = "1RB0LE_0RC0RA_1LD0LC_1LA0LB_1RA1LF_---0LC"
STATES = "ABCDEF"


def parse(tm):
    table = {}
    for i, group in enumerate(tm.split("_")):
        for b in range(2):
            t = group[3 * b:3 * b + 3]
            table[(i, b)] = None if t[2] == "-" else (int(t[0]), 1 if t[1] == "R" else -1, ord(t[2]) - 65)
    return table


def halts_inside(table, cells, start_state, start_pos, max_steps):
    tape = list(cells)
    pos = start_pos
    state = start_state
    for _ in range(max_steps):
        if not 0 <= pos < len(tape):
            return False
        tr = table[(state, tape[pos])]
        if tr is None:
            return True
        write, move, nxt = tr
        tape[pos] = write
        pos += move
        state = nxt
    return False


def marked_windows(width, start_state, start_pos, max_steps):
    table = parse(TM)
    marked = []
    for value in range(2 ** width):
        cells = [(value >> (width - 1 - i)) & 1 for i in range(width)]
        if halts_inside(table, cells, start_state, start_pos, max_steps):
            marked.append(value)
    return marked


def grover_circuit(width, marked):
    signs = [1.0] * (2 ** width)
    for value in marked:
        signs[value] = -1.0
    oracle = DiagonalGate(signs)
    diffusion_signs = [1.0] * (2 ** width)
    diffusion_signs[0] = -1.0
    reflect_zero = DiagonalGate(diffusion_signs)
    iterations = max(1, int(math.floor(math.pi / 4 * math.sqrt(2 ** width / max(1, len(marked))))))
    qc = QuantumCircuit(width)
    qc.h(range(width))
    for _ in range(iterations):
        qc.append(oracle, range(width))
        qc.h(range(width))
        qc.append(reflect_zero, range(width))
        qc.h(range(width))
    qc.measure_all()
    return qc, iterations


def bitstring_to_value(bits):
    return int(bits, 2)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--width", type=int, default=6)
    parser.add_argument("--state", default="B")
    parser.add_argument("--pos", type=int, default=2)
    parser.add_argument("--steps", type=int, default=40)
    parser.add_argument("--shots", type=int, default=2000)
    parser.add_argument("--ibm-backend", default="")
    args = parser.parse_args()

    marked = marked_windows(args.width, STATES.index(args.state), args.pos, args.steps)
    print(f"machine {TM}")
    print(f"question: {args.width}-cell windows from which state {args.state} at cell {args.pos} halts within {args.steps} steps without leaving the window")
    print(f"classical answer: {len(marked)} of {2 ** args.width} windows -> {[format(v, f'0{args.width}b') for v in marked]}")
    if not marked:
        print("no marked windows; Grover search has nothing to find")
        return

    qc, iterations = grover_circuit(args.width, marked)
    print(f"Grover iterations: {iterations}")

    if args.ibm_backend:
        from qiskit_ibm_runtime import QiskitRuntimeService, SamplerV2
        service = QiskitRuntimeService()
        backend = service.backend(args.ibm_backend)
        tqc = transpile(qc, backend=backend, optimization_level=3)
        job = SamplerV2(mode=backend).run([tqc], shots=args.shots)
        print(f"submitted IBM job {job.job_id()} on {args.ibm_backend}")
        counts = job.result()[0].data.meas.get_counts()
    else:
        counts = StatevectorSampler().run([qc], shots=args.shots).result()[0].data.meas.get_counts()

    hits = sum(c for bits, c in counts.items() if bitstring_to_value(bits) in set(marked))
    top = sorted(counts.items(), key=lambda kv: -kv[1])[:8]
    print(f"top outcomes: {top}")
    print(f"fraction of shots on classically marked windows: {hits / args.shots:.3f} (uniform guessing gives {len(marked) / 2 ** args.width:.3f})")


if __name__ == "__main__":
    sys.exit(main())
