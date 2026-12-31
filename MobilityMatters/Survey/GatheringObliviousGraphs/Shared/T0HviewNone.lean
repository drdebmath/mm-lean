module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr

@[expose] public section

/-!
# Shared helper: the view without multiplicity detection on the hypercube

Source: factored out of five identical copies (`t0_hview_none`, `qf_hview_none`,
`rb_hview_none`, `rs_hview_none`, `xb_hview_none`) in the `HypercubeUPath3EndOutHigh…` files
supporting [Cicerone2025Gathering] Corollary 1 p.8.

| Source | Lean name | Status |
| --- | --- | --- |
| helper: a node of the view without multiplicity detection is `1` iff occupied | `hview_none` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.T0HviewNone

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- Without multiplicity detection a node of the view is `1` iff it is occupied. -/
theorem hview_none {d k : ℕ} (c : Fin k → Fin d → Bool) (p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) (z : Fin d → Bool) :
    hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 := by
  show min (hcount c (hframe p π z)) 1 = _
  unfold hcount
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    have : 0 < (Finset.univ.filter (fun j => c j = hframe p π z)).card :=
      Finset.card_pos.mpr ⟨r, by simp [hr]⟩
    omega
  · have : Finset.univ.filter (fun j => c j = hframe p π z) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun r _ hr => h ⟨r, hr⟩)
    simp [this]

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.T0HviewNone
