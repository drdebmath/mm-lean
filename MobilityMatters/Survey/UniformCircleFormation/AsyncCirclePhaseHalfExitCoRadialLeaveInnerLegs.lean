module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCoRadialStill

@[expose] public section

/-!
# Uniform circle formation in ASYNC: inner pending ends at the first non-Co-radial time after the Half-disk exit

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.5 pp. 59-61 and Lemma 5.3.6 pp. 61-63
(the hand-off from the Half-disk exit `t4` to the first non-Co-radial time `t1`). Subtask B of
hub #5150.

Every pending end is the robot's position, or lies on a segment from the position to a point of
the closed `SED/3` of the (fixed) disk at `t4`. At `t4` this follows from the classification of
`HalfExitAt`; a fresh Look in the Co-radial phase stays, moves to `antiFoot` or turns to a point
of `SEC/3` (`crStill_dest_cases`); other events keep the pending end and move the robot towards
it. At `t1` an inner robot therefore has its pending end in the closed `SED/3` (convexity).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6 p. 63 / Lemma 5.3.5 pp. 59-61, inner legs at `t1` | `half_exit_coRadial_leave_inner_legs` | PROVED |
| helper: `antiFoot` lies in the closed `SED/3` | `hil_antiFoot_dist` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- `antiFoot S x` lies in the closed `SED/3` when the radius is nonnegative. -/
theorem hil_antiFoot_dist (S : Finset P) (x : P) (hR : 0 ≤ radius S) :
    dist (antiFoot S x) (center S) ≤ radius S / 3 := by
  by_cases hx : x = center S
  · change dist (center S + (radius S / 3 / dist x (center S)) • (x - center S)) (center S) ≤ _
    rw [hx, sub_self, smul_zero, add_zero, dist_self]
    linarith
  · change dist (center S + (radius S / 3 / dist x (center S)) • (x - center S)) (center S) ≤ _
    rw [pc_radial_dist (dist_pos.mpr hx) (by linarith)]

/-- The radius of a configuration is nonnegative. -/
theorem hil_radius_nonneg {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (t : ℕ) (i : Fin n) :
    0 ≤ radius (cfgAt r t) :=
  dist_nonneg.trans ((isSED_center ⟨_, rif_mem r t i⟩).1 _ (rif_mem r t i))

/-- Leg-target propagation from `HalfExitAt` to `t1`, given the disk-fixed/class-exclusion
hypothesis `hdisk`: every pending end is its current position or lies on a segment from the
current position to a point of `SED/3`, so an inner robot at `t1` has an inner pending end. -/
theorem half_exit_coRadial_leave_inner_legs {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) {t4 t1 : ℕ}
    (hx : HalfExitAt r t4) (h41 : t4 ≤ t1)
    (hco : ∀ t, t4 ≤ t → t < t1 → IsCoRadial (cfgAt r t))
    (hnco : ¬ IsCoRadial (cfgAt r t1))
    (hdisk : ∀ u, t4 ≤ u → u ≤ t1 →
      center (cfgAt r u) = center (cfgAt r t4) ∧ radius (cfgAt r u) = radius (cfgAt r t4) ∧
      (u < t1 → ¬ IsCentral (cfgAt r u) ∧ ¬ IsHalfDisk (cfgAt r u) ∧
        ¬ IsPreRegular (cfgAt r u) ∧ ¬ IsRegular (cfgAt r u))) :
    ∀ i, dist (r.posAt t1 i) (center (cfgAt r t1)) < radius (cfgAt r t1) / 3 →
      dist (pcPend r t1 i) (center (cfgAt r t1)) ≤ radius (cfgAt r t1) / 3 := by
  classical
  set c := center (cfgAt r t4) with hc
  set R := radius (cfgAt r t4) with hRdef
  let Pinv : ℕ → Fin n → Prop := fun u i =>
    pcPend r u i = r.posAt u i ∨
      ∃ q, dist q c ≤ R / 3 ∧ pcPend r u i ∈ segment ℝ (r.posAt u i) q
  have hbase : ∀ i, Pinv t4 i := by
    intro i
    obtain ⟨-, -, hcls, -⟩ := hx
    rcases hcls i with h | h | ⟨h | h, -⟩ | h
    · exact Or.inl h
    · obtain ⟨-, -, q, hq, hd, -⟩ := h
      exact Or.inr ⟨q, le_of_eq hq, hd⟩
    · obtain ⟨-, ⟨q, hq, hd, -⟩, -, -⟩ := h
      exact Or.inr ⟨q, le_of_eq hq, hd⟩
    · obtain ⟨-, hd, -, -⟩ := h
      exact Or.inr ⟨_, hd, right_mem_segment ℝ _ _⟩
    · obtain ⟨e, -, -, -, -, hd⟩ := h
      exact Or.inr ⟨_, hil_antiFoot_dist _ e (hil_radius_nonneg r t4 i), hd⟩
  have hstep : ∀ u, t4 ≤ u → u < t1 → ∀ i, Pinv u i → Pinv (u + 1) i := by
    intro u hu hut i hP
    by_cases hl : r.ev u = .look i ∧ (r.state u).phase i = .idle
    · obtain ⟨hpos, -, D, hD, τ, hpend⟩ := pc_look hT r u i hl.2 hl.1
      obtain ⟨hcu, hRu, hcls⟩ := hdisk u hu hut.le
      obtain ⟨hcen, hhalf, hpre, hreg⟩ := hcls hut
      have hseg : pcPend r (u + 1) i ∈ segment ℝ (r.posAt (u + 1) i) D := by
        rw [hpend, hpos]
        exact stopPoint_mem_segment _ _ _ _
      rcases crStill_dest_cases hreg hpre hcen hhalf (hco u hu hut) hD with h | h | ⟨-, hturn⟩
      · left
        rw [h, ← hpos] at hseg
        exact rif_seg_self hseg
      · right
        refine ⟨D, ?_, hseg⟩
        have := hil_antiFoot_dist (cfgAt r u) (r.posAt u i) (hil_radius_nonneg r u i)
        rw [h]
        rwa [hcu, hRu] at this
      · right
        refine ⟨D, ?_, hseg⟩
        have h1 : dist D (center (cfgAt r u)) = radius (cfgAt r u) / 3 := hturn.1
        rw [hcu, hRu] at h1
        exact le_of_eq h1
    · obtain ⟨hnew, hpos⟩ := pc_other r u i hl
      rcases hP with h | ⟨q, hq, hpq⟩
      · left
        rw [h] at hpos
        rw [hnew, h, rif_seg_self hpos]
      · right
        refine ⟨q, hq, ?_⟩
        rw [hnew]
        exact mem_segment_iff_wbtw.mpr
          ((mem_segment_iff_wbtw.mp hpq).trans_left_right (mem_segment_iff_wbtw.mp hpos))
  have hall : ∀ k, t4 + k ≤ t1 → ∀ i, Pinv (t4 + k) i := by
    intro k
    induction k with
    | zero => intro _ i; simpa using hbase i
    | succ k ih =>
      intro hk i
      exact hstep (t4 + k) (Nat.le_add_right _ _) (by omega) i (ih (by omega) i)
  intro i hin
  obtain ⟨hc1, hR1, -⟩ := hdisk t1 h41 le_rfl
  rw [hc1, hR1] at hin ⊢
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h41
  have hP : Pinv t1 i := by
    have := hall k (by omega) i
    rwa [← hk] at this
  rcases hP with h | ⟨q, hq, hpq⟩
  · rw [h]; exact hin.le
  · exact rif_seg_le hin.le hq hpq

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
