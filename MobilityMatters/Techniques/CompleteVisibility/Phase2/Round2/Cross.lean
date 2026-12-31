module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2Contract
public import Mathlib.Analysis.Convex.Side
public import MobilityMatters.Techniques.CompleteVisibility.Phase2.Anchor

@[expose] public section

/-!
# Phase 2, round 2 (hub task #2073 split): the scout height is positive and every ray to an off-side robot crosses the side line close to the scout

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), pp. 332, 339–342 | `dc_cross` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

theorem dc_cross {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (i : Fin k) (hi : D.scout i) :
    0 < (D.sideEdge i).height (D.state 2 i).1 ∧
    ∀ j, (D.sideEdge i).height (p j) < 0 → ∀ X ∈ segment ℝ (D.state 2 i).1 (p j),
      (D.sideEdge i).height X = 0 → ∀ l, l ≠ i → (D.sideEdge i).height (p l) = 0 →
        2 * |(D.sideEdge i).along X - (D.sideEdge i).along (p i)| <
          |(D.sideEdge i).along (p l) - (D.sideEdge i).along (p i)| := by
  classical
  let e := D.sideEdge i
  let q := (D.state 2 i).1
  let h := D.scoutHeight i
  let distances : Set ℝ := {d | ∃ m, D.near i m ∧ d = dist (p i) (p m)}
  let ratio (m : Fin k) := scYg D i m / (2 * (scYg D i m + |scXg D i m| + scEg D i m))
  let ratios : Set ℝ := {r | ∃ m, 0 < scYg D i m ∧ r = ratio m}
  have hdFinite : distances.Finite := (Set.finite_range (fun m => dist (p i) (p m))).subset (by
    rintro _ ⟨m, -, rfl⟩
    exact ⟨m, rfl⟩)
  have hrFinite : ratios.Finite := (Set.finite_range ratio).subset (by
    rintro _ ⟨m, -, rfl⟩
    exact ⟨m, rfl⟩)
  obtain ⟨m, -, hm⟩ := hi.2
  obtain ⟨c, -, hc⟩ := an_corner_neg D (D.edgeAt i)
  have infMem (S : Set ℝ) (hS : S.Finite) (hne : S.Nonempty) : sInf S ∈ S := by
    obtain ⟨v, hv, hmin⟩ := hS.toFinset.exists_min_image id (by simpa using hne)
    have hleast : IsLeast S v := ⟨hS.mem_toFinset.mp hv, fun u hu =>
      hmin u (hS.mem_toFinset.mpr hu)⟩
    rw [hleast.csInf_eq]
    exact hleast.1
  have hdMem : sInf distances ∈ distances :=
    infMem distances hdFinite ⟨_, m, hm, rfl⟩
  have hrMem : sInf ratios ∈ ratios :=
    infMem ratios hrFinite ⟨_, c, neg_pos.mpr hc, rfl⟩
  have hdPos : 0 < sInf distances := by
    obtain ⟨m, hm, heq⟩ := hdMem
    rw [heq]
    exact dist_pos.mpr (fun he => hm.1 (sc_inj D he))
  have hrPos : 0 < sInf ratios := by
    obtain ⟨m, hm, heq⟩ := hrMem
    rw [heq]
    have he := sc_Eg_nonneg D i m
    unfold ratio
    positivity
  have hh : h = sInf distances * sInf ratios := sc_scoutHeight D i
  have hhPos : 0 < h := hh ▸ mul_pos hdPos hrPos
  have hiHeight : e.height (p i) = 0 := (sc_side D hi.1).1
  have hq : q = p i + h • e.n := by
    simp [q, h, e, Phase2Layout.state, hi.1, hi]
  have hqHeight : e.height q = h := by
    rw [hq, an_normal_shift, hiHeight, real_inner_self_eq_norm_sq, e.unit_n]
    ring
  have hqAlong : e.along q = e.along (p i) := by
    rw [hq]
    unfold Phase2Edge.along
    rw [show p i + h • e.n - p e.a = (p i - p e.a) + h • e.n by abel,
      inner_add_right, real_inner_smul_right, e.orthogonal, mul_zero, add_zero]
  refine ⟨hqHeight.symm ▸ hhPos, ?_⟩
  intro j hj X hX hXHeight l hli hlHeight
  change e.height (p j) < 0 at hj
  change e.height X = 0 at hXHeight
  change e.height (p l) = 0 at hlHeight
  change 2 * |e.along X - e.along (p i)| < |e.along (p l) - e.along (p i)|
  let y := scYg D i j
  let x := scXg D i j
  let denom := y + |x| + scEg D i j
  have hy : 0 < y := neg_pos.mpr hj
  have hdenom : |x| < denom := by
    dsimp [denom]
    linarith [sc_Eg_nonneg D i j]
  have hdenomPos : 0 < denom := lt_of_le_of_lt (abs_nonneg x) hdenom
  have hrLe : sInf ratios ≤ y / (2 * denom) :=
    csInf_le hrFinite.bddBelow ⟨j, hy, rfl⟩
  have hhLe : h * (2 * denom) ≤ sInf distances * y := by
    have hb := mul_le_mul_of_nonneg_left hrLe hdPos.le
    rw [← hh, ← mul_div_assoc] at hb
    exact (le_div_iff₀ (by positivity)).mp hb
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hX
  have hzero : a * h + b * (-y) = 0 := by
    rw [show -y = e.height (p j) from neg_neg _, ← hqHeight, ← an_height_comb e q (p j) a b hab, hcomb, hXHeight]
  have hbPos : 0 < b := by
    by_contra! hnb
    have hbZero : b = 0 := le_antisymm hnb hb
    have haOne : a = 1 := by linarith
    simp [hbZero, haOne, ne_of_gt hhPos] at hzero
  have hby : b * y ≤ h := by
    have hah := mul_le_mul_of_nonneg_right (show a ≤ 1 by linarith) hhPos.le
    nlinarith only [hzero, hah]
  have hbBound : 2 * b * denom ≤ sInf distances := by
    have hmul := mul_le_mul_of_nonneg_right hby (show 0 ≤ 2 * denom by positivity)
    apply le_of_mul_le_mul_right _ hy
    calc
      (2 * b * denom) * y = (b * y) * (2 * denom) := by ring
      _ ≤ h * (2 * denom) := hmul
      _ ≤ sInf distances * y := hhLe
  have hXAlong : e.along X - e.along (p i) = b * x := by
    rw [← hcomb, an_along_comb e q (p j) a b hab, hqAlong]
    change a * e.along (p i) + b * e.along (p j) - e.along (p i) =
      b * (e.along (p j) - e.along (p i))
    linear_combination e.along (p i) * hab
  have hcross : 2 * |e.along X - e.along (p i)| < sInf distances := by
    rw [hXAlong, abs_mul, abs_of_nonneg hb, ← mul_assoc]
    exact (mul_lt_mul_of_pos_left hdenom (by positivity)).trans_le hbBound
  obtain ⟨m, hmi, hmSeen, hmSeg⟩ := exists_sees_on_segment p (sc_inj D) i l hli.symm
  obtain ⟨s, t, hs, ht, hst, hmComb⟩ := hmSeg
  have hmHeight : e.height (p m) = 0 := by
    rw [← hmComb, an_height_comb e (p i) (p l) s t hst, hiHeight, hlHeight]
    ring
  have hmNear : D.near i m := ⟨hmi.symm, hmHeight, hmSeen⟩
  have hmDist : dist (p i) (p m) = t * |e.along (p l) - e.along (p i)| := by
    rw [dist_comm, dist_eq_norm, seg_sub_aux hst hmComb,
      sc_on_line D hi.1 (p l) hlHeight, norm_smul, Real.norm_of_nonneg ht,
      norm_smul, Real.norm_eq_abs, e.unit_u, mul_one]
  refine hcross.trans_le ((csInf_le hdFinite.bddBelow ⟨m, hmNear, rfl⟩).trans ?_)
  rw [hmDist]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
