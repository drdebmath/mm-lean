import sys, random
sys.path.insert(0, '.')
import alg_sim
from alg_sim import simulate, SmartAdv, RandomAdv, Agent

orig_term = Agent.terminate
def term(self):
    print(f"   TERM {self.name} mode={self.mode} n={self.n} pc={self.pc and self.pc['role']}")
    return orig_term(self)
Agent.terminate = term
orig_mp = Agent.start_mp
def smp(self, t, snap, kind, in_B):
    print(f"   t={t} {self.name} MP {kind} inB={in_B} informed={self.n}")
    return orig_mp(self, t, snap, kind, in_B)
Agent.start_mp = smp

n = int(sys.argv[1]); pa = int(sys.argv[2]); pb = int(sys.argv[3]); s = int(sys.argv[4]); seed = int(sys.argv[5])
out = simulate(n, (pa, pb), (1, s), SmartAdv(noise=0.3), rng=random.Random(seed))
print(out)
