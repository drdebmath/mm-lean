"""Extent of the meeting phases (canonical frame), to bound the torus sides
above which the plane analysis is exact."""
import itertools
from macro3 import run
from macro2 import S0, XAPP, T, classify
from macro import step
W = H = 0; ex = 0
for dy in [0, 2, -2, 4]:
    start = tuple(sorted(S0 + [(XAPP, dy)]))
    st = [start]; seen = {start}
    while st:
        c = st.pop()
        W = max(W, max(p[0] for p in c) - min(p[0] for p in c))
        H = max(H, max(p[1] for p in c) - min(p[1] for p in c))
        if classify(c)[0] == 'EXIT':
            ex = max(ex, max(p[0] for p in c if p != classify(c)[3])); continue
        for n in step(T, c):
            n = tuple(sorted(n))
            if n not in seen: seen.add(n); st.append(n)
print('max x-spread', W, 'max y-spread', H, 'max exit x of a triple robot', ex)
