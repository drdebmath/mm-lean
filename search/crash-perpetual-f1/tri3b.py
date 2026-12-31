import alg1, final
a, b, c = alg1.F(1), alg1.Bc(1), alg1.S1
alg1.decide = final.make(a, b, c)
n = 3
s0 = ((0, 1, 2), (a, b, c), None)
# no crash: one round
print("no crash:", [x for x in alg1.succ(n, s0) if x[2] is None])
for i in range(3):
    nxt = [x for x in alg1.succ(n, s0) if x[2] == i]
    print("crash of", i, "->", nxt)
    s = nxt[0]
    for t in range(7):
        succ = alg1.succ(n, s)
        assert len(succ) == 1, succ
        s = next(iter(succ)); print("   ", s[0])
