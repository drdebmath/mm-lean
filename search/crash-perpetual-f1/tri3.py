import alg1, final
a, b, c = alg1.F(1), alg1.Bc(1), alg1.S1
alg1.decide = final.make(a, b, c)
n = 3
start = ((0, 1, 2), (a, b, c), None)
seen = {start}; st = [start]; G = {}
while st:
    s = st.pop(); G[s] = alg1.succ(n, s)
    for t in G[s]:
        if t not in seen: seen.add(t); st.append(t)
def rot(s):  # canonical up to rotation
    pos, col, cr = s
    return min((tuple((p - k) % 3 for p in pos), col, cr) for k in range(3))
canon = {}
for s in G:
    canon.setdefault(rot(s), set()).update(rot(t) for t in G[s])
for s in sorted(canon, key=str):
    print(s, "->", sorted(canon[s], key=str))
