#!/usr/bin/env python3
"""Run one Lake build with single-thread compilers (at most --jobs at once, default 1) and a CPU cap.

Only a temporary toolchain view and this invocation's environment are changed.
Lake keeps its normal dependency traces; its existing cache is not bypassed.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]

WRAPPER = r'''#!/usr/bin/env python3
import fcntl, json, math, resource, subprocess, sys, time
from pathlib import Path
real = REAL_COMPILER
state = Path(STATE_PATH)
jobs = JOBS
lock = state.with_suffix('.lock')            # guards the state file (short critical sections)

def take_slot():
    # one of `jobs` compiler slots; with jobs == 1 the compilers run one at a time, as before
    while True:
        for i in range(jobs):
            f = state.with_suffix('.slot%d' % i).open('a')
            try:
                fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
                return f
            except BlockingIOError:
                f.close()
        time.sleep(0.1)

slot = take_slot()
with lock.open('a') as guard:
    fcntl.flock(guard, fcntl.LOCK_EX)
    data = json.loads(state.read_text())
    if data['cpu_seconds'] >= data['max_cpu_seconds']:
        data.setdefault('denied_commands', []).append(sys.argv[1:])
        state.write_text(json.dumps(data, indent=2) + '\n')
        print('Serial build CPU budget reached; see ' + str(state), file=sys.stderr)
        sys.exit(78)
    seconds_left = max(1, math.ceil(data['max_cpu_seconds'] - data['cpu_seconds']))
before = resource.getrusage(resource.RUSAGE_CHILDREN)
started = time.monotonic()
# LEAN_NUM_THREADS alone is not a compiler thread-count flag. Every compiler stays on one
# thread (-j1); `jobs` only bounds how many single-thread compilers run at once.
compiler_args = ['-j1', *sys.argv[1:]]
# Check inside a long compiler invocation too: a boundary-only cap permits
# one tactic run to consume the entire remaining session allowance.
def limit_compiler_cpu():
    resource.setrlimit(resource.RLIMIT_CPU, (seconds_left, seconds_left))
import os
# Lake runs with LEAN_NUM_THREADS = jobs (its own scheduler); each compiler gets 1 again
result = subprocess.run([real, *compiler_args], preexec_fn=limit_compiler_cpu,
                        env=dict(os.environ, LEAN_NUM_THREADS='1'))
after = resource.getrusage(resource.RUSAGE_CHILDREN)
used = after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime
with lock.open('a') as guard:
    fcntl.flock(guard, fcntl.LOCK_EX)
    data = json.loads(state.read_text())
    data['cpu_seconds'] += used
    data['compilers'].append({'args': compiler_args, 'exit_code': result.returncode,
                             'cpu_seconds': used, 'wall_seconds': time.monotonic() - started})
    state.write_text(json.dumps(data, indent=2) + '\n')
slot.close()
sys.exit(result.returncode)
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('targets', nargs='+')
    parser.add_argument('--max-cpu-seconds', type=float, default=180)
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('--jobs', type=int, default=int(os.environ.get('BUILD_SERIAL_JOBS', '1')),
                        help='single-thread compilers allowed at once (default 1, or BUILD_SERIAL_JOBS); '
                             'user instruction 24 Nov 2026: acceptance root builds run in parallel')
    parser.add_argument('--check-cache', action='store_true',
                        help='Check targets without allowing any rebuild')
    args = parser.parse_args()
    prefix = Path(subprocess.check_output(['lean', '--print-prefix'], text=True).strip())
    report = args.report.resolve()
    report.parent.mkdir(parents=True, exist_ok=True)
    view = report.parent / (report.stem + '-toolchain')
    (view / 'bin').mkdir(parents=True, exist_ok=True)
    for entry in prefix.iterdir():
        if entry.name != 'bin' and not (view / entry.name).exists():
            (view / entry.name).symlink_to(entry, target_is_directory=entry.is_dir())
    for entry in (prefix / 'bin').iterdir():
        if entry.name != 'lean' and not (view / 'bin' / entry.name).exists():
            (view / 'bin' / entry.name).symlink_to(entry)
    wrapper = WRAPPER.replace('REAL_COMPILER', repr(str(prefix / 'bin' / 'lean')))
    wrapper = wrapper.replace('STATE_PATH', repr(str(report)))
    wrapper = wrapper.replace('JOBS', str(max(1, args.jobs)))
    (view / 'bin' / 'lean').write_text(wrapper)
    (view / 'bin' / 'lean').chmod(0o755)
    report.write_text(json.dumps({'targets': args.targets, 'max_cpu_seconds': args.max_cpu_seconds, 'jobs': args.jobs,
                                 'cpu_seconds': 0, 'compilers': [], 'status': 'RUNNING'}, indent=2) + '\n')
    # Lake is a Lean program: LEAN_NUM_THREADS sizes its own task pool, so with 1 it schedules one
    # module at a time whatever the compiler slots allow (24 Nov 2026). The wrapper resets it to 1
    # for every compiler, which also runs with -j1.
    env = dict(os.environ, LEAN_NUM_THREADS=str(max(1, args.jobs)), LAKE_OVERRIDE_LEAN='true',
               LEAN_SYSROOT=str(view))
    options = ['--no-build'] if args.check_cache else ['--fail-fast']
    result = subprocess.run(['lake', *options, 'build', *args.targets], cwd=ROOT, env=env)
    data = json.loads(report.read_text())
    if result.returncode == 0:
        status = 'PASSED'
    elif data.get('denied_commands') and all(c['exit_code'] == 0 for c in data['compilers']):
        status = 'CPU_BUDGET_REACHED'
    else:
        status = 'FAILED'
    data.update(status=status, exit_code=result.returncode)
    report.write_text(json.dumps(data, indent=2) + '\n')
    raise SystemExit(result.returncode)


if __name__ == '__main__':
    main()
