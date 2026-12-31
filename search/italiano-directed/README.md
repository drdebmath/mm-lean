# Algorithm 2 of Italiano–Pattanayak–Sharma (JPDC 2025), simulated

Referee check of hub task 2 (13 Nov 2026); report: `ownscratch/hub-audit-2026-11-13.md`, item 2.

* `sim.py` — macro-step simulator of Algorithms 1 and 2 (phases explore / retrace1 / retrace2,
  ranks, rootPorts, subsumption); options for each ambiguous reading (rank, rootPort update, merge).
* `family.py` — the student's family (`Δ_out = 2`, `k = n = 3t − 1`), t = 2..8, four readings.
  Erase reading: rounds 37, 130, 304, 583, 991, 1552, 2290 (rounds/k² grows linearly in t).
* `random_runs.py SEED SECONDS` — random strongly connected digraphs, rooted and general starts.

Run: `python3 family.py`, `python3 random_runs.py 1 90` (under 2 CPU-minutes total).
