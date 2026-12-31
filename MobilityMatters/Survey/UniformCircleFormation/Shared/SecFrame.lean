module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.TssThetaEqCw
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupTssEqOfCw
public import MobilityMatters.Survey.UniformCircleFormation.Shared.TssGapLtPi

@[expose] public section

/-!
# Uniform circle formation: circle isometries as frames, and sets recovered from `α`

Source: elementary plane geometry (no paper statement); supports [Flocchini2017Uniform] (arXiv
version), §4.1, Proposition 4.1.4. The definitions and the theorem were stated identically in
`AsyncCircleSecSymmetry` (`tssFrame`, `tssRot`, `tssRef`, `tss_same_alpha`) and
`AsyncManyLinkGeometry` (`mlgFrame`, `mlgRot`, `mlgRef`, `mlg_same_alpha`) (cleanup task #6732);
the old names are now reducible names (`abbrev`) or thin applications of the shared ones.

| Source | Lean name | Status |
| --- | --- | --- |
| helper: the frame `z ↦ c + R (z - c)` of an orthogonal `R` | `secFrame` | DEFINED |
| helper: rotation / reflection carrying `u` to `w` | `secRot`, `secRef` | DEFINED |
| helper: sets on one circle, not in a half-disk, with equal `α` from a common point are equal | `ucf_same_alpha` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- The frame `z ↦ c + R (z - c)` of an orthogonal matrix `R`, with unit scale. -/
noncomputable def secFrame (c : P) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (hR : R.transpose * R = 1) : Frame where
  origin := c - WithLp.toLp 2 (R.transpose.mulVec c.ofLp)
  scale := 1
  scale_pos := one_pos
  R := R
  orthogonal := hR

/-- The rotation carrying `u` to `w` (`|u| = |w| ≠ 0`). -/
noncomputable def secRot (u w : P) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![dot u w / dot u u, -(cross u w / dot u u); cross u w / dot u u, dot u w / dot u u]

/-- The reflection carrying `u` to `w` (`|u| = |w| ≠ 0`). -/
noncomputable def secRef (u w : P) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(u.ofLp 0 * w.ofLp 0 - u.ofLp 1 * w.ofLp 1) / dot u u,
      (u.ofLp 1 * w.ofLp 0 + u.ofLp 0 * w.ofLp 1) / dot u u;
    (u.ofLp 1 * w.ofLp 0 + u.ofLp 0 * w.ofLp 1) / dot u u,
      -((u.ofLp 0 * w.ofLp 0 - u.ofLp 1 * w.ofLp 1) / dot u u)]

/-- If `A'` and `A` have the same centre, are both non-co-radial and not half-disks, all their points lie at distance `ρ` from `center A`, have the same cardinality, at least two points, share the base point `y` (`y ∈ A` and `y ∈ A'`), and `alphaSeq A' y = alphaSeq A y`, then `A' = A`. The proof walks the clockwise successor sequences from `y`, using `ucf_gap_lt_pi` and `ucf_theta_eq_cw` to match successors step by step. -/
theorem ucf_same_alpha {A A' : Finset P} {y : P} {ρ : ℝ} (hc : center A' = center A)
    (hCA : ¬ IsCoRadial A) (hCA' : ¬ IsCoRadial A') (hHA : ¬ IsHalfDisk A)
    (hHA' : ¬ IsHalfDisk A') (hrA : ∀ z ∈ A, ‖z - center A‖ = ρ)
    (hrA' : ∀ z ∈ A', ‖z - center A‖ = ρ) (hcard : A'.card = A.card) (h2 : 2 ≤ A.card)
    (hy : y ∈ A) (hy' : y ∈ A') (hal : alphaSeq A' y = alphaSeq A y) : A' = A := by
  have hstep : ∀ i, i ≤ A.card → cwSeq A' y i = cwSeq A y i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have hpi := ih (by omega)
      rw [fc_seq_succ, fc_seq_succ, hpi]
      set p := cwSeq A y i with hpdef
      have hp : p ∈ A := fc_seq_mem hy i
      have hp' : p ∈ A' := by rw [← hpi]; exact fc_seq_mem hy' i
      have heA : (A.erase p).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hp]; omega
      have heA' : (A'.erase p).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hp']; omega
      obtain ⟨hqm, -⟩ := fc_next_spec heA
      obtain ⟨hqm', -⟩ := fc_next_spec heA'
      have hq := Finset.mem_of_mem_erase hqm
      have hq' := Finset.mem_of_mem_erase hqm'
      have hpc : p ≠ center A := fc_ne_center hCA hp hq (Finset.ne_of_mem_erase hqm).symm
      have hqc : cwNext A p ≠ center A := fc_ne_center hCA hq hp (Finset.ne_of_mem_erase hqm)
      have hqc' : cwNext A' p ≠ center A := by
        rw [← hc]; exact fc_ne_center hCA' hq' hp' (Finset.ne_of_mem_erase hqm')
      have hg := ucf_gap_lt_pi hCA hHA hp heA
      have hg' := ucf_gap_lt_pi hCA' hHA' hp' heA'
      rw [hc] at hg'
      have hlen : i < (alphaSeq A' y).length := by simp [alphaSeq, hcard]; omega
      have he := List.getElem_of_eq hal hlen
      simp only [alphaSeq, List.getElem_ofFn] at he
      rw [fc_seq_succ, fc_seq_succ, hpi] at he
      rw [← hpdef] at he
      have ht : theta A' p (cwNext A' p) = theta A p (cwNext A' p) := by
        unfold theta; rw [hc]
      rw [ht, ucf_theta_eq_cw A hpc hqc' hg'.le, ucf_theta_eq_cw A hpc hqc hg.le] at he
      exact ucf_eq_of_cw (by rw [hrA _ hq, hrA' _ hq']) he.symm |>.symm
  have hsub : A ⊆ A' := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := ucf_seq_surj hCA hy hz
    rw [← hstep i hi.le]
    exact fc_seq_mem hy' i
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard])).symm

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
