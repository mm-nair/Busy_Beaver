"""Process and descendant resource limits shared by all #183 experiments.

Install before numerical imports. RLIMIT_AS is stronger than an RSS limit;
the monitor enforces the aggregate descendant limit with 256 MiB headroom.
"""
from __future__ import annotations

import atexit
import gc
import json
import os
from pathlib import Path
import resource
import threading
import time

MIB = 1024**2
_guard = None


class MemoryGuard:
    def __init__(self, limit_mib=8192, total_mib=10240):
        hard = resource.getrlimit(resource.RLIMIT_AS)[1]
        limit = min(limit_mib*MIB, hard) if hard != resource.RLIM_INFINITY else limit_mib*MIB
        resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
        for key in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
                    'NUMEXPR_NUM_THREADS', 'RAYON_NUM_THREADS'):
            os.environ[key] = '1'
        os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
        import sys
        sys.dont_write_bytecode = True
        self.root = os.getpid()
        self.total_limit = total_mib
        self.single_limit = limit_mib
        self.peak_total_mib = 0.0
        self.peak_process_mib = 0.0
        self.peak_swap_mib = 0.0
        self.samples = 0
        self.stop = threading.Event()
        self.lock = threading.Lock()
        self.started = time.monotonic()
        self.sample()
        self.thread = threading.Thread(target=self._watch, daemon=True)
        self.thread.start()
        atexit.register(self.close)

    def _processes(self):
        # /proc does not require psutil, numpy, network, or a particular Python.
        entries = {}
        for p in Path('/proc').iterdir():
            if not p.name.isdigit():
                continue
            try:
                data = p.joinpath('status').read_text()
                fields = {}
                for line in data.splitlines():
                    k, _, v = line.partition(':')
                    if k in ('PPid', 'VmRSS', 'VmSwap'):
                        fields[k] = int(v.split()[0])
                entries[int(p.name)] = fields
            except (FileNotFoundError, ProcessLookupError, PermissionError):
                continue
        family = {self.root}
        while True:
            nxt = family | {p for p,d in entries.items() if d.get('PPid') in family}
            if nxt == family:
                break
            family = nxt
        return [(p, entries[p]) for p in family if p in entries]

    def sample(self):
        family = self._processes()
        rss = [d.get('VmRSS', 0)/1024 for _,d in family]
        swap = sum(d.get('VmSwap', 0)/1024 for _,d in family)
        total, largest = sum(rss), max(rss, default=0)
        # Native simulator calls may retain the GIL; ru_maxrss captures their
        # high-water mark even when the Python sampling thread cannot run.
        own_high_water=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024
        with self.lock:
            self.samples += 1
            self.peak_total_mib = max(self.peak_total_mib, total, own_high_water)
            self.peak_process_mib = max(self.peak_process_mib, largest,
                                      own_high_water)
            self.peak_swap_mib = max(self.peak_swap_mib, swap)
        if total >= self.total_limit-256 or largest >= self.single_limit-64 or swap > 0:
            os.write(2, f'Resource guard stopped process tree: total={total:.1f} MiB, max={largest:.1f}, swap={swap:.1f}\n'.encode())
            for p,_ in family:
                if p != self.root:
                    try:
                        os.kill(p, 9)
                    except ProcessLookupError:
                        pass
            os._exit(90)

    def _watch(self):
        while not self.stop.wait(0.1):
            self.sample()

    def report(self):
        gc.collect()
        self.sample()
        with self.lock:
            return {'peak_total_mib':round(self.peak_total_mib,3),
                    'peak_process_mib':round(self.peak_process_mib,3),
                    'peak_swap_mib':round(self.peak_swap_mib,3),
                    'samples':self.samples,'poll_interval_seconds':0.1,
                    'rlimit_as_mib':self.single_limit,'total_limit_mib':self.total_limit,
                    'elapsed_seconds':round(time.monotonic()-self.started,3)}

    def close(self):
        self.stop.set()


def enforce_limits(limit_mib=8192):
    global _guard
    if _guard is None:
        _guard = MemoryGuard(limit_mib)
    return _guard


def write_json(path, data):
    p = Path(path)
    p.parent.mkdir(parents=True, exist_ok=True)
    tmp = p.with_suffix(p.suffix+'.tmp')
    tmp.write_text(json.dumps(data, indent=2, sort_keys=True, allow_nan=False)+'\n')
    tmp.replace(p)
