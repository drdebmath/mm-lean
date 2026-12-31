"""Mutation tests: weaken one rule of LWR and check that the referee's simulator finds a failure."""
import sys, random, time, inspect, types
sys.path.insert(0, '.')
import lwr_sim as L

MUT = {
 'rule2-always-reverse': ("if (not self.parked) and (not self.frozen) and failed_base:", "if (not self.parked) and (not self.frozen):"),
 'Y-never-stops-bouncing-when-informed': ("(self.beta > self.s or self.informed())", "(self.beta > self.s)"),
 'helper-P=2n': ("P = 6 * self.n", "P = 2 * self.n"),
 'no-W-reversal': ("self.d = -self.d; self.phi = 1", "self.phi = 1"),
 'pc-deadline-3n': ("t >= self.tI + 12 * self.n", "t >= self.tI + 3 * self.n"),
}
def run_mut(name, budget, seed=1):
    old, new = MUT[name]
    src = inspect.getsource(L)
    assert old in src, name
    mod = types.ModuleType('m'); exec(src.replace(old, new), mod.__dict__)
    rng = random.Random(seed); t0 = time.time(); runs = 0; bad = []
    while time.time() - t0 < budget:
        n = rng.randint(3, 16)
        k = rng.randrange(6)
        adv = [mod.Keeper(rng, eps=rng.choice([0, 0.05]), seekcatch=rng.random() < 0.3), mod.Starve(rng.randrange(2), 0.05), mod.OneMover(),
               mod.Symmetric(), mod.Mixed(rng.choice([1, 5, 30]), rng),
               mod.StarveThenKeep(rng.randrange(2), rng, eps=rng.choice([0, 0.02]))][k]
        pa, pb = rng.randrange(n), rng.randrange(n)
        sig = (1, rng.choice((1, -1)))
        if k == 3: pa = rng.randrange(n); pb = (-pa) % n; sig = (1, -1)
        out = mod.run(n, (pa, pb), sig, adv, rng=random.Random(rng.random()), tmax=3000 * n)
        runs += 1
        if 'err' in out:
            bad.append((n, type(adv).__name__, out.get('err'), out.get('why')))
            if len(bad) >= 3: break
    print(name, 'runs', runs, 'failures found', len(bad), bad[:2], flush=True)
if __name__ == '__main__':
    for m in (sys.argv[2:] or MUT): run_mut(m, float(sys.argv[1]))
