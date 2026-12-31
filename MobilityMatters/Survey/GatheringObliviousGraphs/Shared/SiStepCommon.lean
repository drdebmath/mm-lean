module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers08

@[expose] public section

/-!
# One round in the 3-cube, shared by two hypercube round-robin `P3` files

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8 (the same proof step as in
`HypercubeUPath3StarIn.lean` and `HypercubeUPath3StarSideWSide.lean`, which each had a copy under
the prefixes `si_` and `sw_`).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, proof step | `siStepCommon` | PROVED |

The statement is stated for abstract data (the node map `cN` of the 3-cube, the six frames `frC`,
the local-word operations) with the two facts about them that the copies proved: a view is
determined by the permuted set of differences, and a move along a coordinate is the xor with a unit
word.  Each file instantiates it with its own definitions (`si_step`, `sw_step`).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SiStepCommon

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers08

/-- Local words of the 3-cube. -/
abbrev SV := Bool × Bool × Bool

/-- **One round in the 3-cube**: the abstract form of `si_step` and `sw_step`. -/
theorem siStepCommon {d k M : ℕ} (u : HRule) (cN : SV → SWd d)
    (frC : Fin 6 → Equiv.Perm (Fin d)) (crd : Fin 3 → Fin d) (pv : Fin 6 → SV → SV)
    (vx : SV → SV → SV) (unitV : Fin 3 → SV) (img : Fin 6 → Fin 3 → Fin 3)
    (destOk : Option (Fin 3) → Fin 6 → SV → SV → Bool)
    (hviewc : ∀ {k₁ k₂ : ℕ} (s : Fin k₁ → SV) (s' : Fin k₂ → SV) (v v' : SV) (f f' : Fin 6),
      (∀ q : SV, (∃ r, pv f (vx v (s r)) = q) ↔ (∃ r, pv f' (vx v' (s' r)) = q)) →
      hview .none (fun r => cN (s r)) (cN v) (frC f) =
        hview .none (fun r => cN (s' r)) (cN v') (frC f'))
    (hdc : ∀ (v : SV) (f : Fin 6) (m : Fin 3),
      hdest (cN v) (frC f) (some (crd m)) = cN (vx v (unitV (img f m))))
    (hno : ∀ f v w, destOk none f v w = true → w = v)
    (hso : ∀ m f v w, destOk (some m) f v w = true → w = vx v (unitV (img f m)))
    (cc : Fin M → Fin 3 → SV) (cv : Fin M → SV) (ans : Fin M → Option (Fin 3))
    (hrule : ∀ j, u.move d (hview .none (fun r => cN (cc j r)) (cN (cv j)) (frC 0)) =
      (ans j).map crd)
    (s : Fin k → SV) (act : Fin k) (f : Fin 6) (j : Fin M) (w : SV) (s' : Fin k → SV)
    (hocc : ∀ q, (∃ r, pv f (vx (s act) (s r)) = q) ↔ (∃ r, pv 0 (vx (cv j) (cc j r)) = q))
    (hw : destOk (ans j) f (s act) w = true) (hs' : Function.update s act w = s') :
    (fun r => cN (s' r)) = Function.update (fun r => cN (s r)) act
      (hdest (cN (s act)) (frC f) (u.move d (hview .none
        (fun r => cN (s r)) (cN (s act)) (frC f)))) := by
  rw [hviewc s (cc j) (s act) (cv j) f 0 hocc, hrule j, ← hs']
  generalize ans j = m at hw ⊢
  cases m with
  | none =>
    have hw' : w = s act := hno f _ _ hw
    subst hw'
    funext r
    by_cases hr : r = act
    · subst hr; simp [hdest]
    · simp [Function.update_of_ne hr]
  | some m =>
    have hw' : w = vx (s act) (unitV (img f m)) := hso m f _ _ hw
    change _ = Function.update (fun r => cN (s r)) act
      (hdest (cN (s act)) (frC f) (some (crd m)))
    rw [hdc, ← hw']
    funext r
    by_cases hr : r = act
    · subst hr; simp
    · simp [Function.update_of_ne hr]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SiStepCommon
