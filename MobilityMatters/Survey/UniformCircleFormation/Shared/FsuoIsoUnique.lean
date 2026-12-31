module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry

@[expose] public section

/-!
# Shared: order isomorphisms agreeing at one point agree everywhere

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.11 pp. 66–67, Thm 5.4.3 pp. 73–75 (helper) | `ucf_iso_unique` | PROVED |

Replaces the identical proofs `fsuo_iso_unique` (AsyncFiveSymUnlockedOrdLanding, AsyncFiveSymUnlockedOrdSatisfied)
and `msf_iso_unique` (AsyncManyLinkSymFinish), which are now thin applications.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Two clockwise order isomorphisms of a non-co-radial set `S` onto `T` that agree at one
point `e ∈ S` agree on all of `S`: both send the clockwise sequence from `e` to the clockwise
sequence of `T` from their common image. -/
theorem ucf_iso_unique {S T : Finset P} (hC : ¬ IsCoRadial S) {f g : P → P}
    (hf : IsOrderIso S T f) (hg : IsOrderIso S T g) {e : P} (he : e ∈ S) (hfe : f e = g e) :
    ∀ x ∈ S, f x = g x := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := mlg_seq_surj hC he hx
  rw [mlg_seq_iso hf he, mlg_seq_iso hg he, hfe]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
