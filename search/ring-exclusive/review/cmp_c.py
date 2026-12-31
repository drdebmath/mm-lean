"""Compare the referee's rule.py with the authors' word5.c ("dump N") on every gap word of sum N."""
import sys, subprocess
from rule import classify, Flag
def mine(g):
    n = sum(g) + 5
    p = [0]
    for i in range(4): p.append(p[-1] + g[i] + 1)
    name, pr = classify(frozenset(p), n)
    out = set()
    for u, ts in pr.items():
        i = p.index(u)
        for t in ts:
            d = 1 if (t - u) % n == 1 else -1
            out.add((i, d))
    return out
def main():
  tot = bad = 0
  for N in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
      txt = subprocess.run(["./w5", "dump", str(N)], capture_output=True, text=True).stdout
      for line in txt.splitlines():
          a, b = line.split(":")
          g = tuple(map(int, a.split()))
          theirs = {tuple(map(int, x.split(","))) for x in b.split()}
          tot += 1
          if mine(g) != theirs:
              bad += 1
              if bad < 10: print("DIFF", g, mine(g), theirs)
  print("words compared", tot, "differences", bad)
if __name__ == "__main__": main()
