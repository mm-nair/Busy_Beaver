import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import resource
import subprocess
import time

from verify import load_machines, require, verify


PASSES = (
    ("A", "base", 0, 400_000),
    ("A", "features", 0, 250_000),
    ("P", "base", 0, 200_000),
    ("P", "features", 0, 250_000),
    ("W", "base", 0, 250_000),
    ("W", "deep", 0, 250_000),
    ("B", "base", 1_000_000, 0),
    ("B", "deep", 3_000_000, 0),
    ("B", "history", 1_000_000, 0),
)


def benchmark_pass(binary, source, output, machines, workers, plan):
    family, profile, events, positions = plan
    directory = output / f"{family}-{profile}"
    directory.mkdir()

    def run_shard(shard):
        log = directory / f"shard-{shard}.tsv"
        with log.open("w") as stream:
            subprocess.run([binary, family, source, directory, str(shard), str(workers),
                            str(events), str(positions), profile], stdout=stream, check=True)
        return log

    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    started = time.monotonic()
    with ThreadPoolExecutor(max_workers=workers) as executor:
        logs = list(executor.map(run_shard, range(workers)))
    elapsed = time.monotonic() - started
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    cpu = after.ru_utime - before.ru_utime + after.ru_stime - before.ru_stime
    counters = Counter()
    seen = set()
    candidates = set()
    best = (0, 0, 0)
    for log in logs:
        for line in log.read_text().splitlines():
            engine, number, setting, status, _, work, *_ = line.split("\t")
            number = int(number)
            require(engine == family, f"unexpected engine {engine}")
            counters[status] += 1
            seen.add(number)
            if status.startswith("candidate"):
                candidates.add(number)
            if family == "B" and status == "budget":
                best = max(best, (int(work), number, int(setting)))
    require(seen == machines.keys() - {373}, "benchmark coverage mismatch")

    verdicts = {}
    for certificate in sorted(directory.glob("*.cert")):
        number, verdict = verify(certificate, machines)
        require(number not in verdicts, f"duplicate candidate for machine {number}")
        verdicts[number] = verdict
        print(f"{family}/{profile}\t{number}\t{verdict}\t{certificate}", flush=True)
    require(candidates == verdicts.keys(), "candidate logs do not match certificates")
    print(f"{family}/{profile}\t{len(seen)} machines\t{dict(sorted(counters.items()))}"
          f"\t{len(verdicts)} verified\t{elapsed:.2f}s elapsed\t{cpu:.2f}s child CPU", flush=True)
    if best[0]:
        print(f"Longest budgeted sweep run\t{best[1]}\twidth {best[2]}\t{best[0]} raw steps",
              flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("binary", type=Path)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--workers", type=int, default=8)
    parser.add_argument("--pass", dest="selected", choices=[f"{f}-{p}" for f, p, _, _ in PASSES],
                        action="append")
    args = parser.parse_args()
    require(args.workers > 0, "worker count must be positive")
    machines = load_machines(args.input)
    args.output.mkdir()
    for plan in PASSES:
        if args.selected is None or f"{plan[0]}-{plan[1]}" in args.selected:
            benchmark_pass(args.binary.resolve(), args.input.resolve(), args.output,
                           machines, args.workers, plan)


if __name__ == "__main__":
    main()
