"""Random words from the compressed family (values up to 9+4*13) compared between rule.py and word5.c."""
import random, subprocess
from cmp_c import mine
random.seed(1)
ws = []
while len(ws) < 200000:
    m = random.randint(2, 5)
    v = [random.randint(0, 9)]
    for _ in range(m - 1): v.append(v[-1] + random.randint(1, 13))
    g = [random.choice(v) for _ in range(5)]
    for i, x in enumerate(v): g[random.randrange(5)] = x if random.random() < 0.3 else g[random.randrange(5)]
    if len(set(g)) > 1 and sum(g) >= 7: ws.append(tuple(g))
inp = "\n".join(" ".join(map(str, g)) for g in ws)
txt = subprocess.run(["./w5s", "stdin"], input=inp, capture_output=True, text=True).stdout
bad = 0
for line in txt.splitlines():
    a, b = line.split(":"); g = tuple(map(int, a.split()))
    theirs = {tuple(map(int, x.split(","))) for x in b.split()}
    if mine(g) != theirs:
        bad += 1; print("DIFF", g)
print("random words", len(ws), "differences", bad)
