module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

@[expose] public section

/-!
# Shared: moving along a coordinate in a frame

| Source | Lean name | Status |
| --- | --- | --- |
| helper for [Cicerone2025Gathering] Corollary 1 p.8 (hypercube lower bounds) | `zf_some` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfSome

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- In the frame `π`, the move `some i` from `p` goes to `p` with the coordinate `π i` flipped. -/
theorem zf_some {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    hdest p π (some i) = flipR p (π i) := by
  funext j
  have he : (π.symm j = i) ↔ j = π i := by
    constructor
    · intro h
      simpa only [Equiv.apply_symm_apply] using congrArg π h
    · rintro rfl
      exact π.symm_apply_apply i
  simp only [hdest, hframe, unitW, flipR, he]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.ZfSome
