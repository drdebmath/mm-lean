# Emit the Lean certificates of group C (MobilityMatters/Survey/EvacuationRows/NearMajorityCerts.lean).
import io, contextlib, sys
with contextlib.redirect_stdout(io.StringIO()):
    import certs
from certs import result, find_leg, tau_of, rho
from fractions import Fraction as Fr
def q(x):
    x = Fr(x)
    return f"({x.numerator} / {x.denominator} : ℝ)" if x.denominator != 1 else f"({x.numerator} : ℝ)"
out = []
names = []
for sigma, plist in result.items():
    side = "same" if sigma == 1 else "opp"
    for pi, (lo, hi, sigs) in enumerate(plist):
        for F, (wit, legs) in sigs.items():
            al, be, W = tau_of(sigma, wit)
            j = wit[0]
            gp = []; ll = []; t0 = []; t1 = []; p0 = []; dr = []
            for k in range(3):
                if k in legs:
                    D = find_leg(k, *legs[k])
                    gp.append(legs[k][0]); ll.append(legs[k][1])
                    t0.append(D['t']); t1.append(D['t'] + D['len']); p0.append(D['p']); dr.append(D['dir'])
                else:
                    gp.append(0); ll.append(0); t0.append(0); t1.append(0); p0.append(0); dr.append(0)
            fr = "none" if F is None else f"some {F}"
            nm = f"cert_{side}_{pi}_{'n' if F is None else F}"
            names.append((sigma, pi, F, nm))
            out.append(f"""theorem {nm} (lam : ℝ) (h1 : {q(lo)} ≤ lam) (h2 : lam ≤ {q(hi)}) (g : ℤ) (hg : -5 ≤ g) :
    Good ({q(sigma)} * lam * (-ρ) ^ g) (({fr} : Option (Fin 3)).map (rel g)) := by
  apply good_of_cert g hg _ lam (by norm_num) (by linarith) _ {j} (by decide) ({q(al)} + {q(be)} * lam)
    (by linarith) ![{', '.join(str(x) for x in gp)}] ![{', '.join(str(x) for x in ll)}]
    ![{', '.join(q(x) for x in t0)}] ![{', '.join(q(x) for x in t1)}]
    ![{', '.join(q(x) for x in p0)}] ![{', '.join(q(x) for x in dr)}]
  · intro k hk; fin_cases k <;> (try simp at hk) <;> legval
  · intro k hk; fin_cases k <;> (try simp at hk) <;> refine ⟨?_, ?_⟩ <;> simp <;> linarith
  · intro k hk; fin_cases k <;> (try simp at hk) <;> rw [abs_le] <;> constructor <;>
      simp [Rb] <;> linarith
  · simp; ring
""")
print("\n".join(out))
