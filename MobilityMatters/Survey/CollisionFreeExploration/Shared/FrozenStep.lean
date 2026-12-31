module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.Shared.Helpers13

@[expose] public section

/-!
# The frozen-agent excursion step, abstracted over the excursion invariant

The `two_radius_2` lemma files each carry a local copy of the excursion invariant `CycInv` and its
round lemma `cyc_step`. The proof that one excursion round keeps the invariant while the other
agent stays on the designated base `y` is the same in every copy. It is stated here once, with the
invariant and its two facts (position clause, round lemma) as parameters; each file instantiates it.

| Source | Lean name | Status |
|---|---|---|
| `TwoRadius2Algo` handshake (Papin2026Deterministic, Def. 4.1, p. 5), shared proof of `frozen_step` | `frozen_step_abs` | PROVED |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.FrozenStep

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run

/-- One excursion round while the other agent `Q` is on the base `y` that `P` designated.
`Inv` is the excursion invariant at round `r` with `fOther = false`, `Next fo` the invariant at
round `r + 1`. The hypotheses `hpos` (position clause of `Inv`), `hocc` (occupancy of a walk to `y`
reads the position of `Q`) and `hstep` (the round lemma `cyc_step`) are supplied by the caller. -/
theorem frozen_step_abs (w : CFInstance) (r : ℕ) (P Q : Fin w.k) (c : ℕ) (b x y : Fin w.g.n)
    (wv wvx : List ℕ) (hwl : wv.length ≤ 2) (hwe : w.g.endNode b wv = some y)
    (hxl : wvx.length ≤ 2) (hxe : w.g.endNode x wvx = some y)
    (Inv : Prop) (Next : Bool → Prop)
    (hpos : Inv → (st w r P).pos = if 3 ≤ c % 5 then x else b)
    (hocc : ∀ (ws : List ℕ) (z : Fin w.g.n), ws.length ≤ 2 →
      w.g.endNode (st w r P).pos ws = some z →
      occAt (viewOf w r P) ws = decide ((st w r Q).pos = z))
    (hstep : ((decide (4 ≤ c) || decide (3 ≤ c % 5)) && (false ||
      (if decide (3 ≤ c % 5) then !(occAt (viewOf w r P) wvx)
        else !(occAt (viewOf w r P) wv)))) = false → Inv →
      Next (false || (if decide (3 ≤ c % 5) then !(occAt (viewOf w r P) wvx)
        else !(occAt (viewOf w r P) wv))))
    (h : Inv) (hQ : (st w r Q).pos = y) : Next false := by
  have hoff : (if decide (3 ≤ c % 5) then !(occAt (viewOf w r P) wvx)
      else !(occAt (viewOf w r P) wv)) = false := by
    have hp := hpos h
    by_cases h3 : 3 ≤ c % 5
    · rw [ite_eq_left h3] at hp
      rw [hocc wvx y hxl (by rw [hp]; exact hxe)]
      simp [h3, hQ]
    · rw [ite_eq_right h3] at hp
      rw [hocc wv y hwl (by rw [hp]; exact hwe)]
      simp [h3, hQ]
  have := hstep (by rw [hoff]; simp) h
  rwa [hoff] at this

end MobilityMatters.Survey.CollisionFreeExploration.FrozenStep
