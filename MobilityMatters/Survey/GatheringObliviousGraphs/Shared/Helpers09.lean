module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr

@[expose] public section

/-!
# Shared helpers for the hypercube round-robin proofs (cleanup batch 09)

One copy of the helper statements that were proved, under different names, in the files of the
`P₃` cases (`HypercubeUPath3EndOutHighCStayY0ZB`, `...YAZAT0`, `...YAZATA`, `...YAZATB`,
`HypercubeUPath3EndOutHighCOutTNSafety`, `...TNCycle`, `...TFQOutRCentreBX`,
`HypercubeUPath3EndOutQ3`).  This file imports only `Models.HypercubeRr`.  The monotonicity of the
free coordinates, shared by the `A_H` descent, is `HypercubeAH.free_mono` in `HypercubeAHCube.lean`.

| Lean name | Status |
| --- | --- |
| `xor_cancel_left` (cancelling a left `xor` on `Bool`) | PROVED |
| `hview_none_eq_ite` (a node is `1` iff occupied, no multiplicity) | PROVED |
| `not_solves_of` (a never-gathered execution refutes the rule) | PROVED |
| `hframe_comp`, `hframe_inj`, `hframe_unitW`, `hcount_map`, `hview_map` (cube automorphisms) | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Helpers09

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- Cancelling a common left `xor` on `Bool`. -/
theorem xor_cancel_left (x : Bool) {p q : Bool} (h : xor x p = xor x q) : p = q := by
  cases x <;> cases p <;> cases q <;> simp_all

/-- Without multiplicity detection a node of the view is `1` iff it is occupied. -/
theorem hview_none_eq_ite {d k : ℕ} (c : Fin k → Fin d → Bool) (p : Fin d → Bool)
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

/-- **A never-gathered execution refutes the rule.**  If `e` is an execution of the rule `u`
under the round-robin axes `Models.axes_hypercube_rr` and in no round are all robots on one node,
then `u` does not solve the instance: `hSolves` demands `Gathers e.pos` of every execution. -/
theorem not_solves_of {d k : ℕ} {hd : 1 ≤ d} {hk : 1 ≤ k} {st : Fin k → Fin d → Bool}
    {u : HRule} (e : HExecution Models.axes_hypercube_rr ⟨d, hd, k, hk, st⟩ u)
    (h : ∀ t, ¬ Gathered (e.pos t)) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, st⟩ :=
  fun hs => not_gathers_of_forall h (hs.2 e)

/-- Frames compose: the frame `σ * π` at the image `φ p` is `φ` after the frame `π` at `p`. -/
theorem hframe_comp {d : ℕ} (y p : Fin d → Bool) (σ π : Equiv.Perm (Fin d))
    (z : Fin d → Bool) : hframe (hframe y σ p) (σ * π) z = hframe y σ (hframe p π z) := by
  funext i
  have h : (σ * π).symm i = π.symm (σ.symm i) := by
    rw [Equiv.symm_apply_eq]
    simp [Equiv.Perm.mul_apply]
  simp only [hframe, h, Bool.xor_assoc]

/-- The automorphism `z ↦ y ⊕ σ z` is injective. -/
theorem hframe_inj {d : ℕ} (y : Fin d → Bool) (σ : Equiv.Perm (Fin d)) :
    Function.Injective (hframe y σ) := by
  intro x x' h
  funext i
  have h1 := congrFun h (σ i)
  simp only [hframe, Equiv.symm_apply_apply] at h1
  revert h1
  cases y (σ i) <;> cases x i <;> cases x' i <;> decide

/-- The image of a unit word: the neighbour of `y` along `σ j` (`flipR y (σ j)` in the files
that use it). -/
theorem hframe_unitW {d : ℕ} (y : Fin d → Bool) (σ : Equiv.Perm (Fin d)) (j : Fin d) :
    hframe y σ (unitW j) = fun l => xor (y l) (decide (l = σ j)) := by
  funext i
  simp [hframe, unitW, Equiv.symm_apply_eq]

/-- Counting robots commutes with an injective map of the nodes. -/
theorem hcount_map {d k : ℕ} (f : (Fin d → Bool) → (Fin d → Bool))
    (hf : Function.Injective f) (c : Fin k → (Fin d → Bool)) (x : Fin d → Bool) :
    hcount (fun j => f (c j)) (f x) = hcount c x := by
  simp only [hcount, hf.eq_iff]

/-- The view of the image configuration at `φ p` through `σ * π` is the original view. -/
theorem hview_map {d k : ℕ} (μ : Common.Multiplicity) (y : Fin d → Bool)
    (σ π : Equiv.Perm (Fin d)) (c : Fin k → (Fin d → Bool)) (p : Fin d → Bool) :
    hview μ (fun j => hframe y σ (c j)) (hframe y σ p) (σ * π) = hview μ c p π := by
  funext z
  simp only [hview]
  rw [hframe_comp, hcount_map _ (hframe_inj y σ) c]

end MobilityMatters.Survey.GatheringObliviousGraphs.Helpers09
