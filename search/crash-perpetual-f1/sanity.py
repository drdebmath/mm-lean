import alg1
n = 8
s = ((0, 0, 1), (alg1.F(0), alg1.S1, alg1.Bc(0)), None)
for t in range(10):
    print(t, s[0], s[1])
    nxt = [x for x in alg1.succ(n, s) if x[2] is None]
    assert len(nxt) == 1, nxt
    s = nxt[0]
# broken variant: spare never becomes F (S3 disabled) -> must FAIL
orig = alg1.decide
def broken(cr, Cm, C0, Cp):
    r = orig(cr, Cm, C0, Cp)
    if cr[0] == 'S': return [(cr, mv) for (c, mv) in r if c[0] == 'S'] or [(cr, 0)]
    return r
alg1.decide = broken
print("broken S:", alg1.check(8))
alg1.decide = orig
# a crash-free check only (no crashes) must be ok too
print("original n=30:", alg1.check(30))
