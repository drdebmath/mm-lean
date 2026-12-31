module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07

@[expose] public section

/-!
# Shared proof of `nd8_3` for the hypercube round-robin cube lassos

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8 (support lemma only).

| Source | Lean name | Status |
| --- | --- | --- |
| support for the cube of `y` along `a, b, e` | `nd8_3_gen` | PROVED |

Eight files each define a local `nd8` (code `n` of the cube of `y` along `a, b, e`) and prove that
code `3` is `flipR (flipR y b) a`.  The proof only uses that code `3` has bits `a = 1`, `b = 1`,
`e = 0`, so it is stated once for the offset formula with those bits as hypotheses.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Nd83

open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (flipR)

/-- **Code `3` of the cube of `y` along `a, b, e`** is `y` flipped along `b` and then `a`: the
node `fun l => y l ⊕ (offset of bits t0 t1 t2)` with `t0 = t1 = true`, `t2 = false`. -/
theorem nd8_3_gen {d : ℕ} (y : Fin d → Bool) (a b e : Fin d) (t0 t1 t2 : Bool)
    (h0 : t0 = true) (h1 : t1 = true) (h2 : t2 = false) :
    (fun l : Fin d => xor (y l) (xor (decide (l = a) && t0)
      (xor (decide (l = b) && t1) (decide (l = e) && t2)))) = flipR (flipR y b) a := by
  subst h0 h1 h2
  funext l
  simp only [flipR]
  cases y l <;> cases decide (l = a) <;> cases decide (l = b) <;> cases decide (l = e) <;> rfl

end MobilityMatters.Survey.GatheringObliviousGraphs.Nd83
