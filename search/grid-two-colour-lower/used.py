"""Views of v1 used on the grids where it works (designated start), and the FIX string."""
import v1
from tsim import run, show
used = set(); bad = []
for m in range(3, 14):
    for n in range(4, 14):
        st, t, x, vis = run(m, n, v1.start(m, n), v1.T, used=used)
        if st != 'ok': bad.append((m, n))
print('bad', bad)
print('unused entries', sorted(set(v1.T) - used))
print('used views outside T (stay):', sorted(used - set(v1.T)))
T = {k: v1.T[k] for k in v1.T if k in used}
print(show(T))
