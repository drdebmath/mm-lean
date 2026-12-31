"""Emit Lean definitions and lemmas for the two certificates."""
import sympy as sp
from poly import s, p
from emit_lean import emit

def block(name, g, gstr):
    n, den, used_z, body = emit(name, g)
    zargs = " ".join("z%d" % j for j in used_z)
    zhyps = " ".join("(hz%d : 0 ≤ z%d)" % (j, j) for j in used_z)
    zinst = " ".join("((3 / 40 : ℝ) ^ %d - e ^ %d)" % (j, j) for j in used_z)
    zproofs = " ".join("(hz %d)" % j for j in used_z)
    out = []
    out.append("/-- The Bernstein certificate of the cofactor for the %s bound of `π / 2 - u`\n(degree %d in `s`; `t` stands for `1 - s`, `z j` for `(3/40) ^ j - e ^ j`). -/" % (name.lower(), n))
    out.append("def cert%s (s t e %s : ℝ) : ℝ :=\n%s\n" % (name, zargs, body))
    out.append("theorem cert%s_nonneg (s t e %s : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (he : 0 ≤ e)\n    %s :\n    0 ≤ cert%s s t e %s := by\n  unfold cert%s\n  positivity\n" % (name, zargs, zhyps, name, zargs, name))
    out.append("theorem poly%s (s e : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 3 / 40) :\n    L s (3 / 2 + e) (%s) ^ 2 ≤\n      4 * q1 s (3 / 2 + e) * (1 + s) * M s (3 / 2 + e) (%s) ^ 2 := by" % (name, gstr, gstr))
    out.append("  have ht : 0 ≤ 1 - s := by linarith")
    out.append("  have hz : ∀ j : ℕ, 0 ≤ (3 / 40 : ℝ) ^ j - e ^ j :=\n    fun j => sub_nonneg.2 (pow_le_pow_left₀ he0 he1 j)")
    out.append("  have hc := cert%s_nonneg s (1 - s) e %s\n    hs0 ht he0 %s" % (name, zinst, zproofs))
    out.append("  have key : %d * (4 * q1 s (3 / 2 + e) * (1 + s) * M s (3 / 2 + e) (%s) ^ 2 -\n      L s (3 / 2 + e) (%s) ^ 2) =\n      s * (1 - s) * cert%s s (1 - s) e %s := by\n    unfold L M q1 h1 A1 B3 cert%s\n    ring" % (den, gstr, gstr, name, zinst, name))
    out.append("  have hprod := mul_nonneg (mul_nonneg hs0 ht) hc\n  linarith\n")
    return "\n".join(out)

if __name__ == "__main__":
    print(block("Upper", p, "3 / 2 + e"))
    print(block("Lower", p - s + (2 - p)*s**2, "3 / 2 + e - s + (2 - (3 / 2 + e)) * s ^ 2"))
