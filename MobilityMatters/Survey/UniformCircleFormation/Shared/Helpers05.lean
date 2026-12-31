module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases

@[expose] public section

/-!
# ASYNC uniform circle formation: shared helpers of batch 05

Cleanup of task #4625: one copy of helper statements that several UniformCircleFormation files
proved separately. No survey row is touched.

| Source | Lean name | Status |
| --- | --- | --- |
| (helper) `cross v (k • w) = k * cross v w` | `ucf_cross_smul_right` | PROVED |
| (helper) `cross u v = -cross v u` | `ucf_cross_swap` | PROVED |
| (helper) the reflection in a line is an involution | `ucf_reflect_reflect` | PROVED |
| (helper) the class of Move All to SEC lies in the set | `selectC_subset` | PROVED |
| (helper) a cautious job excludes Half-disk sets | `ucf_not_halfDisk_of_cautiousJob` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- `cross` is homogeneous in its second argument. -/
theorem ucf_cross_smul_right (v w : P) (k : ℝ) : cross v (k • w) = k * cross v w := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `cross` is antisymmetric. -/
theorem ucf_cross_swap (u v : P) : cross u v = -cross v u := by
  simp only [cross]
  ring

/-- The reflection in a line through `c` is an involution. -/
theorem ucf_reflect_reflect (c v x : P) (hv : dot v v ≠ 0) :
    reflect c v (reflect c v x) = x := by
  set k := 2 * dot (x - c) v / dot v v with hk
  have h1 : reflect c v x - c = k • v - (x - c) := by unfold reflect; rw [← hk]; abel
  have h2 : 2 * dot (reflect c v x - c) v / dot v v = k := by
    rw [h1, hk]
    simp only [dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hv ⊢
    have hv2 : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 ≠ 0 := by convert hv using 1; ring
    field_simp
    ring
  show c + (2 * dot (reflect c v x - c) v / dot v v) • v - (reflect c v x - c) = x
  rw [h2, h1]
  abel

/-- The class of Move All to SEC consists of points of the set. -/
theorem selectC_subset (S : Finset P) : selectC S ⊆ S := by
  have hext : ∀ (cls : P → Finset P), (∀ e, cls e ⊆ S) → ∀ C, extClass cls S = some C →
      C ⊆ S := by
    intro cls hcls C hC
    unfold extClass at hC
    split_ifs at hC with h
    cases hC
    obtain ⟨⟨e, -, he⟩, -, -⟩ := Classical.choose_spec h
    rw [he]
    exact hcls e
  have hpick : ∀ Q, pickClass S Q ⊆ S := by
    intro Q
    unfold pickClass
    split_ifs
    · exact Finset.filter_subset _ _
    · exact Finset.empty_subset _
  unfold selectC
  split <;> (try split_ifs at *) <;>
    first
    | exact hpick _
    | exact hext (strongClass S) (fun e => Finset.filter_subset _ _) _ ‹_›
    | exact hext (analogyClass S) (fun e => Finset.filter_subset _ _) _ ‹_›

/-- A cautious job excludes Half-disk sets (Algorithm UCF). -/
theorem ucf_not_halfDisk_of_cautiousJob {S M : Finset P} {dir : Bool}
    (h : cautiousJob stdWalker stdFinish S = some (dir, M)) : ¬ IsHalfDisk S := by
  unfold cautiousJob at h
  dsimp only at h
  intro hH
  split_ifs at h

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
