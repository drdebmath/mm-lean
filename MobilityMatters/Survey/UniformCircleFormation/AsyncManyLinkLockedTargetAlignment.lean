module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkConcordance
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkTargetEquivariance
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLockedGeom

@[expose] public section

/-!
# Target alignment on the smallest enclosing circle

Flocchini2017Uniform, §4.1, pp. 25–27. This module handles the geometric
target-map conditions used in the all-SEC case of Proposition 4.1.16.

The occupied-axis witness (`lct_axis_exists_target`, now in `AsyncCircleLockedGeom`) is built as in
`acc_exists_target`: the order isomorphism
from a point `x₀` on an axis onto the regular `n`-gon through `x₀` fixes every point on an
axis, because such points are concordant with `x₀` (`lss_axis_concordant`, subtask #1042).
The unoccupied-axis witness and the angular cut are `lac_unoccupied_exists` and `lac_cut`
(subtask #1043). Transport across an analogy class uses the symmetry frame of `mlg_iso`, the
equivariance `lte_equivariant` (subtask #1044), `frame_injective` and `sameSector_frame`.
Only `lct_unoccupied_axis_cut` is stated in this file; hub task 6477 moved the other two results to
`AsyncCircleLockedGeom`, which this module re-exports.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1, pp. 25–26, occupied and unoccupied axes | `lct_axis_exists_target` | PROVED (now in `AsyncCircleLockedGeom`) |
| Prop. 4.1.16, p. 27, cut at an unoccupied axis | `lct_unoccupied_axis_cut` | PROVED |
| Remark 4.1.13 and Prop. 4.1.16, pp. 26–27 | `lct_transport` | PROVED (now in `AsyncCircleLockedGeom`) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- With no fixed target, an unoccupied axis gives a common angular origin for the
clockwise enumeration of the robots and their respective targets. -/
theorem lct_unoccupied_axis_cut {S : Finset P} (hv : IsValid S)
    (hsec : ∀ x ∈ S, OnSEC S x) {τ : P → P} (hτ : IsTargetMap S τ)
    (hfix : ∀ x ∈ S, τ x ≠ x) :
    ∃ a : P, ∀ x ∈ S, ∀ y ∈ S,
      cw (center S) a x < cw (center S) a y ↔
        cw (center S) a (τ x) < cw (center S) a (τ y) := by
  exact lac_cut hv hsec hτ hfix

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
