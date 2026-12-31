module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfShortDepart
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupChrInt3Between

@[expose] public section

/-!
# Every robot at the first effective Look is frozen or on an early radial leg

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Lemma 5.3.6, pp. 61–62 | `halfShort_handoff_radial` | PROVED |
| geometry (strict convexity of the closed disk `SED/3`) | `hhr_int3_between` | PROVED |

Robots other than the mover have `pcPend = posAt`.  For the mover, either it already reached its
pending end (first disjunct) or it is strictly inside the chord from its `SED/3` start to the
nominal `SEC/3` turn point `q`: strict convexity gives `InInt3`, `q` is on `SEC/3` of the same
disk, the pending end is on `[y, q]`, and the sector hypothesis `hsame` (supplied by
`halfShort_handoff_sameSector`) gives the sector condition, so `EarlyRadial` holds.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A point strictly inside a segment with both ends in the closed disk `SED/3` is in its
interior. -/
theorem hhr_int3_between {S : Finset P} {x d y : P} (hx : InSED3 S x) (hd : InSED3 S d)
    (hy : y ∈ segment ℝ x d) (hyx : y ≠ x) (hyd : y ≠ d) : InInt3 S y :=
  MobilityMatters.Survey.UniformCircleFormation.Shared.int3_between_shared hx hd hy hyx hyd

theorem halfShort_handoff_radial {n : ℕ} {target : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n target)) (t2 : ℕ)
    {t : ℕ} {v : P} {i : Fin n} {q : P} (hturn : HalfShortTurn r t v 2 i q)
    (hpend : ∀ j, j ≠ i → pcPend r t2 j = r.posAt t2 j)
    (hpendi : pcPend r t2 i = pcPend r t i)
    (hseg : r.posAt t2 i ∈ segment ℝ (r.posAt t i) (pcPend r t i))
    (hne : r.posAt t2 i ≠ r.posAt t i)
    (hcfg : cfgAt r t2 = insert (r.posAt t2 i) ((cfgAt r t).erase (r.posAt t i)))
    (hcenter : center (cfgAt r t2) = center (cfgAt r t))
    (hradius : radius (cfgAt r t2) = radius (cfgAt r t))
    (hoff : cross v (r.posAt t2 i - center (cfgAt r t)) ≠ 0)
    (hsame : SameSector (center (cfgAt r t2)) ((cfgAt r t2).erase (r.posAt t2 i))
      (r.posAt t2 i) q) :
    ∀ j, pcPend r t2 j = r.posAt t2 j ∨
      EarlyRadial (cfgAt r t2) (r.posAt t2 j) (pcPend r t2 j) := by
  intro j
  by_cases hj : j = i
  · rw [hj]
    by_cases hyd : r.posAt t2 i = pcPend r t i
    · left
      rw [hpendi]
      exact hyd.symm
    · right
      rw [hpendi]
      have hx : InSED3 (cfgAt r t) (r.posAt t i) := hturn.inside
      have hq : OnSEC3 (cfgAt r t) q := by
        obtain ⟨h, _⟩ := hturn.nominal
        exact h
      have hqb : q ∈ Metric.closedBall (center (cfgAt r t)) (radius (cfgAt r t) / 3) :=
        Metric.mem_closedBall.2 (le_of_eq hq)
      have hxb : r.posAt t i ∈ Metric.closedBall (center (cfgAt r t)) (radius (cfgAt r t) / 3) :=
        Metric.mem_closedBall.2 hx
      have hdb := (convex_closedBall (center (cfgAt r t)) (radius (cfgAt r t) / 3)).segment_subset
        hxb hqb hturn.pending
      have hd : InSED3 (cfgAt r t) (pcPend r t i) := Metric.mem_closedBall.1 hdb
      have hint := hhr_int3_between hx hd hseg hne hyd
      refine ⟨?_, ?_, q, ?_, ?_, hsame⟩
      · intro h
        apply hoff
        rw [hcenter] at h
        rw [h, sub_self]
        simp [cross]
      · unfold InInt3 at hint ⊢
        rw [hcenter, hradius]
        exact hint
      · unfold OnSEC3 at hq ⊢
        rw [hcenter, hradius]
        exact hq
      · exact mem_segment_iff_wbtw.2
          ((mem_segment_iff_wbtw.1 hturn.pending).trans_left_right (mem_segment_iff_wbtw.1 hseg))
  · left
    exact hpend j hj

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
