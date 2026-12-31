Terminating ring exploration under SSYNC when 10 | n (proof/ring-exclusive-multiple-10.md).
Python: .venv/bin/python.  C: cc -O2 -o peel peel.c

Algorithm and checks (used in the report)
  explore.py      gap words, readings, lambda (lexmax reading), lexmax mover, simultaneous moves
  rules.py        rule_star = phase A of the algorithm (R*); also the exploratory rule1/special
  overrides.py    the three small-ring overrides (n = 10, 13) and rule_with_overrides
  mc.py           SSYNC model check of phase A on gap words (towers, deadlocks, cycles)
  run2.py K a b   model check of R* for a <= n < b, gcd(n, K) = 1
  run3.py n ...   model check of R* + overrides (K = 7)
  lamcheck.py K b Lemmas 1-2 sanity check: only peel moves can fail to increase lambda
  horizon.py a b  worst number of moves from a peel configuration until lambda grows (K = 7)
  peel.c          all-n check of the peel lemma via the compression argument
                    ./peel 7 6 compressed 0 25   (out7.txt)
                    ./peel 9 7 compressed 0 29   (out9.txt, about 90 s)
                    ./peel 5 6 compressed 0 25   (out5.txt)
                    ./peel K T sum N / dump N     (cross-checks)
  dumpcmp.py      peel.c's rule == rules.rule_star on every word of given sums
  algo.py, gapkey.py  node-level implementation of the whole algorithm (phases A, B, C)
  crosscheck.py   algo.py == gap-level rule on every tower-free configuration; simulates B, C

Exploratory (how the rule was found): run1.py, hard.py, reach_special.py, override.py,
search10.py (finds the n = 10 overrides).
  phaseBC.py      phases B and C for K = 5, 7, 9 (after the referee fix F1 in algo.py)
