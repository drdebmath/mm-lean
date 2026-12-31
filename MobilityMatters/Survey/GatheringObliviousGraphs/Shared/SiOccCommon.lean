module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers08

@[expose] public section

/-!
# Occupied frame words and the node `p` of the 3-cube, shared by three hypercube round-robin `P3` files

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8 (the same proof steps in
`HypercubeUPath3StarIn.lean`, `HypercubeUPath3StarSideWSide.lean` and
`HypercubeUPath3StarSideWStayZSidePOnto.lean`, under the prefixes `si_`, `sw_`, `zp_`).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, proof step | `occCommon` (`si_occ_iff`, `sw_occ_iff`, `zp_occ_iff`) | PROVED |
| Corollary 1 p.8, proof step | `cNabCommon` (`sw_cNab`, `zp_cNab`) | PROVED |

`occCommon` is stated for abstract data (node map, frames, embedding, local-word operations) with the
one fact the copies proved first (`*_D_cube`).  `cNabCommon` is the Boolean identity behind the
local word `110`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SiOccCommon

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers08

/-- **Occupied frame words in the 3-cube**, for abstract data: given the difference fact `hD`,
the frame word `ζ` is the image of an occupied node iff it is the embedding of a permuted local
difference of some robot. -/
theorem occCommon {d k : ℕ} (cN : Bool × Bool × Bool → SWd d)
    (frC : Fin 6 → Equiv.Perm (Fin d)) (emb : Bool × Bool × Bool → SWd d)
    (pv : Fin 6 → Bool × Bool × Bool → Bool × Bool × Bool)
    (vx : Bool × Bool × Bool → Bool × Bool × Bool → Bool × Bool × Bool)
    (hD : ∀ (f : Fin 6) (v w : Bool × Bool × Bool),
      (fun j => xor (cN v (frC f j)) (cN w (frC f j))) = emb (pv f (vx v w)))
    (s : Fin k → Bool × Bool × Bool) (v : Bool × Bool × Bool) (f : Fin 6) (ζ : SWd d) :
    (∃ r, cN (s r) = hframe (cN v) (frC f) ζ) ↔
      ∃ q, (∃ r, pv f (vx v (s r)) = q) ∧ emb q = ζ := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨_, ⟨r, rfl⟩, ?_⟩
    rw [← hD f v (s r)]
    exact (eq_hframe_iff _ _ _ _).1 hr
  · rintro ⟨q, ⟨r, rfl⟩, hq⟩
    refine ⟨r, (eq_hframe_iff _ _ _ _).2 ?_⟩
    rw [hD f v (s r)]
    exact hq

/-- The Boolean identity behind the local word `110` being `flipR (flipR y a) b`. -/
theorem cNabCommon {d : ℕ} (y : SWd d) (a b e l : Fin d) :
    xor (y l) (xor (true && decide (l = a)) (xor (true && decide (l = b)) (false && decide (l = e))))
      = xor (xor (y l) (decide (l = a))) (decide (l = b)) := by
  generalize y l = p
  generalize decide (l = a) = q
  generalize decide (l = b) = r
  generalize decide (l = e) = s
  revert p q r s
  decide

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SiOccCommon
