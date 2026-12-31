"""Exhaustive ASYNC model check of alg4 on small grids (all interleavings of Look / colour change / Move
events, stale snapshots, all adversarial frame choices).  usage: python async4.py H"""
import sys, time
from model import async_check
from alg4 import rule, INIT
H = int(sys.argv[1])
for m in range(3, H + 1):
    for n in range(3, H + 1):
        t = time.time(); s = async_check(rule, INIT, m, n)
        print(m, n, {k: v for k, v in s.items() if k not in ('bad', 'cyc')}, round(time.time() - t, 2), flush=True)
