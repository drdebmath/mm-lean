module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortDepart

@[expose] public section

/-!
# The disk does not move between the turn and the first effective Look

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.6, pp. 61–62 | `halfShort_handoff_disk` | PROVED |

The two antipodal anchors `c ± R v` of the line are still in the set (the mover was strictly inside
`SED/3`, so it is neither), and every point of the set is in the closed disk `(c, R)`: the other
robots are where they were and the mover is on the chord from its `SED/3` start to the nominal
`SEC/3` turn point.  `halfShort_disk_of_diameter` then gives the same centre and radius.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- An anchor `c ± ρ v` with `‖v‖ = 1` is at distance `ρ` from `c`. -/
theorem hsho_anchor_dist (c v : P) (ρ : ℝ) (hv : ‖v‖ = 1) (hρ : 0 ≤ ρ) (s : ℝ)
    (hs : s = 1 ∨ s = -1) : dist (c + (s * ρ) • v) c = ρ := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hρ]
  rcases hs with rfl | rfl <;> simp

theorem halfShort_handoff_disk {n : ℕ} {target : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n target)) (t2 : ℕ)
    {t : ℕ} {v : P} {i : Fin n} {q : P} (hturn : HalfShortTurn r t v 2 i q)
    (hpos : ∀ j, j ≠ i → r.posAt t2 j = r.posAt t j)
    (hseg : r.posAt t2 i ∈ segment ℝ (r.posAt t i) (pcPend r t i))
    (hne : r.posAt t2 i ≠ r.posAt t i)
    (hcfg : cfgAt r t2 = insert (r.posAt t2 i) ((cfgAt r t).erase (r.posAt t i))) :
    center (cfgAt r t2) = center (cfgAt r t) ∧ radius (cfgAt r t2) = radius (cfgAt r t) := by
  -- `hpos` and `hne` are implied by `hcfg` for this conclusion
  have _hpos := hpos
  have _hne := hne
  have L := hturn.line
  set S := cfgAt r t with hS
  set c := center S
  set ρ := radius S
  have hρ : 0 < ρ := L.radius_pos
  have hsed := isSED_center (S := S) ⟨_, L.left_mem⟩
  -- the mover's start and every point of its chord are in the closed ball `(c, ρ/3)`
  have hp : r.posAt t i ∈ Metric.closedBall c (ρ / 3) := Metric.mem_closedBall.2 hturn.inside
  have hq : q ∈ Metric.closedBall c (ρ / 3) :=
    Metric.mem_closedBall.2 (le_of_eq hturn.nominal.1)
  have hpend : pcPend r t i ∈ Metric.closedBall c (ρ / 3) :=
    (convex_closedBall c (ρ / 3)).segment_subset hp hq hturn.pending
  have hy : r.posAt t2 i ∈ Metric.closedBall c (ρ / 3) :=
    (convex_closedBall c (ρ / 3)).segment_subset hp hpend hseg
  have hy' : dist (r.posAt t2 i) c ≤ ρ / 3 := Metric.mem_closedBall.1 hy
  have hp' : dist (r.posAt t i) c ≤ ρ / 3 := Metric.mem_closedBall.1 hp
  have hl : dist (c - ρ • v) c = ρ := by
    have := hsho_anchor_dist c v ρ L.unit_axis hρ.le (-1) (Or.inr rfl)
    rwa [neg_one_mul, neg_smul, ← sub_eq_add_neg] at this
  have hr : dist (c + ρ • v) c = ρ := by
    have := hsho_anchor_dist c v ρ L.unit_axis hρ.le 1 (Or.inl rfl)
    rwa [one_mul] at this
  have keep : ∀ z ∈ S, dist z c = ρ → z ∈ cfgAt r t2 := by
    intro z hz hd
    rw [hcfg]
    refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, hz⟩)
    rintro rfl
    linarith
  have hdisk : ∀ x ∈ cfgAt r t2, dist x c ≤ ρ := by
    intro x hx
    rw [hcfg, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · linarith
    · exact hsed.1 x (Finset.mem_of_mem_erase hx)
  exact halfShort_disk_of_diameter L.unit_axis hρ (keep _ L.left_mem hl)
    (keep _ L.right_mem hr) hdisk

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
