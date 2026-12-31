module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCoRadialStill
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfExitCoRadialLeaveInnerDisk
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import MobilityMatters.Survey.UniformCircleFormation.Shared.HxeArgPos
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FinishOrderTransport

@[expose] public section

/-!
# Half-disk exit, perpetual Co-radial phase: the swarm comes to rest

Source: [Flocchini2017Uniform] (arXiv version), procedure Co-radial p. 36, Lemma 5.3.5 pp. 59-61,
applied at the time `t4` of Lemma 5.3.6 p. 63 (hub #5143, piece A of #4857).

The progress argument of `coRadial_eventually_still` uses only three fields of the Co-radial path
invariant (`away`, `overlap`, `root_endpoint`), the fixed disk and the excluded classes; it never
uses that the start is frozen. `HXStillInv` collects exactly these facts against the reference time
`t0` (roots = rays of the positions at `t0`), and `hx_eventually_still` / `hx_frozen_of_inv` repeat
the argument from them, so that a non-frozen start such as the Half-disk exit `t4` can use it.

The ray facts (`HXRayInv`) come from the path invariant `HXJ`: every residual path is radial, a
Co-radial turn started after `t4` (recorded with the angular gap `g` of its start and the radial
order on its ray), or the unfinished non-radial leg of `t4`; two path points on one ray are on
their roots, in the order of the roots. A fresh turn by `minGap / 3` keeps clear of every other
path (`hxj_wide`): radial paths lie on occupied rays, an earlier turn by `g' / 3` keeps more than
`minGap / 3` by the triangle inequality, a started leg of `t4` lies inside `SED/3` co-radial with
no robot and blocks every turn (branch 1 of procedure Co-radial), and an unstarted leg is kept wide
by `TurnsWide` (`hx_cone_seg`) or, on the ray of the turning robot, contradicts `MoversClosest`
and the radial order.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.5 pp. 59-61 (progress, any start) | `hx_eventually_still` | PROVED |
| Lemma 5.3.5 pp. 59-61 (frozen, not Central, not Half-disk) | `hx_frozen_of_inv` | PROVED |
| Lemma 5.3.6 p. 63 (no robot crosses a line through two antipodal `SEC` robots) | `hx_seg_side_rays` | PROVED |
| Lemma 5.3.6 p. 63 (a closed half-disk of the robots on `SEC` has `SEC` robots on both rays of its line) | `hx_sec_ray` | PROVED |
| Lemma 5.3.6 p. 63 (not Half-disk kept by the `SEC` robots and the sides of antipodal lines) | `hx_not_half` | PROVED |
| Lemma 5.3.5 pp. 59-61 (disk, classes and `away` after the exit, from `HXDInv` of hub #5170) | `hx_hxd_all` | PROVED |
| Lemma 5.3.5 pp. 59-61 (frozen, not Central, not Half-disk, from the ray facts) | `hx_frozen_of_rays` | PROVED |
| Procedure Co-radial p. 36 (destinations, guards of a turn) | `hx_dest_cases` | PROVED |
| Lemma 5.3.5 p. 60 (a turn by `minGap / 3` meets no other ray: segment outside a cone of half-angle `< π/2`) | `hx_cone_seg` | PROVED |
| Lemma 5.3.4 / 5.3.6 (an `EarlyRadial` leg of a non-Half-disk set meets no other robot's ray) | `hx_er_free` | PROVED |
| Lemma 5.3.5 pp. 59-61 (path classes: radial, Co-radial turn after `t4`, unfinished leg of `t4`; overlap and radial order) | `HXRadial`, `HXTurn`, `HXLegData`, `HXLeg`, `HXJ` | DEFINITION |
| Lemma 5.3.5 p. 60 (the invariant at the exit, from `HalfExitAt`: `TurnsApart`, disjoint legs) | `hxj_base` | PROVED |
| Lemma 5.3.5 pp. 60-61 (a turning robot keeps more than `minGap / 3` from every other path: triangle inequality, `TurnsWide`, `MoversClosest`, blocking legs inside `SED/3`) | `hxj_wide` | PROVED |
| Procedure Co-radial p. 36 (destinations with the branch of a radial move) | `hx_dest_cases'` | PROVED |
| Lemma 5.3.5 pp. 59-61 (one event keeps the invariant; every time after `t4`) | `hxj_step`, `hxj_all` | PROVED |
| Lemma 5.3.5 pp. 59-61 (ray facts from the invariant) | `hxj_ray` | PROVED |
| Flocchini2017Uniform, Lemma 5.3.5 pp. 59-61 at the Half-disk exit of Lemma 5.3.6 p. 63 | `half_exit_coRadial_still` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- The facts of the Co-radial phase that the progress argument of Lemma 5.3.5 (pp. 59-61) needs at
time `t`, measured against a reference time `t0` (the roots of the robots are the rays of their
positions at `t0`, `S = cfgAt r t0`): the disk is that of `t0`, the configuration is not Regular,
Pre-regular, Central or Half-disk, no residual path meets the centre, a robot co-radial with another
robot is on its root, and a path that leaves its root meets the root only at the robot's position.
The start `t0` need not be frozen. -/
structure HXStillInv {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t0 t : ℕ) : Prop where
  fixed_c : center (cfgAt r t) = center (cfgAt r t0)
  fixed_R : radius (cfgAt r t) = radius (cfgAt r t0)
  not_reg : ¬ IsRegular (cfgAt r t)
  not_pre : ¬ IsPreRegular (cfgAt r t)
  not_central : ¬ IsCentral (cfgAt r t)
  not_half : ¬ IsHalfDisk (cfgAt r t)
  away : ∀ i q, q ∈ segment ℝ (r.posAt t i) (pcPend r t i) → q ≠ center (cfgAt r t0)
  overlap : ∀ i j, i ≠ j → CoRadialRay (cfgAt r t0) (r.posAt t i) (r.posAt t j) →
    CoRadialRay (cfgAt r t0) (r.posAt t0 i) (r.posAt t i)
  root_endpoint : ∀ i, ∀ q ∈ segment ℝ (r.posAt t i) (pcPend r t i),
    ¬ CoRadialRay (cfgAt r t0) (r.posAt t0 i) q →
    ∀ q' ∈ segment ℝ (r.posAt t i) (pcPend r t i), CoRadialRay (cfgAt r t0) (r.posAt t0 i) q' →
      q' = r.posAt t i

/-- Lemma 5.3.5 (progress part, pp. 59-61) from any start `t0`: if the run stays Co-radial for ever
and `HXStillInv r t0 t` holds at every `t ≥ t0`, then from some time `T` on every robot stays at one
point and its pending *Move* ends there. Same argument as `coRadial_eventually_still`
(`crStill_dest_cases`, `crStill_turn_radial`, `crStill_radial_tail`), without a frozen start. -/
theorem hx_eventually_still {n : ℕ} {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hF : r.Fair) {t0 : ℕ}
    (hco : ∀ t, t0 ≤ t → IsCoRadial (cfgAt r t))
    (hinv : ∀ t, t0 ≤ t → HXStillInv r t0 t) :
    ∃ T, t0 ≤ T ∧ ∀ t, T ≤ t → ∀ i, r.posAt t i = r.posAt T i ∧ pcPend r t i = r.posAt T i := by
  classical
  let S := cfgAt r t0
  let onRoot (t : ℕ) (i : Fin n) := CoRadialRay S (r.posAt t0 i) (r.posAt t i)
  have hmem : ∀ t i, r.posAt t i ∈ cfgAt r t := fun t i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have haway : ∀ t, t0 ≤ t → ∀ i, r.posAt t i ≠ center S := fun t ht i =>
    (hinv t ht).away i _ (left_mem_segment ℝ _ _)
  have hoffStep : ∀ t, t0 ≤ t → ∀ i, ¬ onRoot t i → ¬ onRoot (t + 1) i := by
    intro t ht i hoff hnext
    by_cases hl : r.ev t = .look i ∧ (r.state t).phase i = .idle
    · have hp := (pc_look hT r t i hl.2 hl.1).1
      exact hoff (by simpa only [onRoot, hp] using hnext)
    · have hp := (pc_other r t i hl).2
      have he := (hinv t ht).root_endpoint i (r.posAt t i)
        (left_mem_segment ℝ _ _) hoff (r.posAt (t + 1) i) hp hnext
      exact hoff (by simpa only [onRoot, he] using hnext)
  have hoff : ∀ u v, t0 ≤ u → u ≤ v → ∀ i, ¬ onRoot u i → ¬ onRoot v i := by
    intro u v hu huv i hi
    have hoffAdd : ∀ k : ℕ, ¬ onRoot (u + k) i := by
      intro k
      induction k with
      | zero => simpa only [Nat.add_zero] using hi
      | succ k ih => exact hoffStep (u + k) (by omega) i ih
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le huv
    rw [hk]
    exact hoffAdd k
  have hsettle : ∀ i, ∃ u, t0 ≤ u ∧ ∀ v, u ≤ v → (onRoot v i ↔ onRoot u i) := by
    intro i
    by_cases h : ∀ v, t0 ≤ v → onRoot v i
    · exact ⟨t0, le_rfl, fun v hv => ⟨fun _ => h t0 le_rfl, fun _ => h v hv⟩⟩
    · push Not at h
      obtain ⟨u, hu, hi⟩ := h
      exact ⟨u, hu, fun v hv =>
        ⟨fun h => (hoff u v hu hv i hi h).elim, fun h => (hi h).elim⟩⟩
  choose U hU using hsettle
  let B := max t0 (Finset.univ.sup U)
  have h0B : t0 ≤ B := le_max_left _ _
  have hUB : ∀ i, U i ≤ B := fun i =>
    (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)
  have hlook : ∀ t, B ≤ t → ∀ i, r.ev t = .look i → (r.state t).phase i = .idle →
      r.posAt (t + 1) i = r.posAt t i ∧ (r.state (t + 1)).phase i ≠ .idle ∧
      ∃ D : P, ∃ τ : ℝ, (D = r.posAt t i ∨ D = antiFoot (cfgAt r t) (r.posAt t i)) ∧
        pcPend r (t + 1) i = stopPoint (r.posAt t i) D τ 1 := by
    intro t ht i hev hid
    have h0t := h0B.trans ht
    have hpath := hinv t h0t
    have hct := (hinv t h0t).fixed_c
    obtain ⟨hpos, hbusy, D, hD, τ, hpend⟩ := pc_look hT r t i hid hev
    refine ⟨hpos, hbusy, D, τ, ?_, hpend⟩
    rcases crStill_dest_cases hpath.not_reg hpath.not_pre hpath.not_central hpath.not_half (hco t h0t) hD with
      h | h | ⟨hpt, hturn⟩
    · exact Or.inl h
    · exact Or.inr h
    · have hw : ∃ y ∈ cfgAt r t, r.posAt t i ≠ y ∧ CoRadialRay (cfgAt r t) (r.posAt t i) y := by
        exact hpt
      obtain ⟨y, hy, hxy, hray⟩ := hw
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      have hij : i ≠ j := fun h => hxy (congrArg (r.posAt t) h)
      have hrayS : CoRadialRay S (r.posAt t i) (r.posAt t j) := by
        change SameRay ℝ (r.posAt t i - center S) (r.posAt t j - center S)
        simpa only [CoRadialRay, hct] using hray
      have hroot : onRoot t i := hpath.overlap i j hij hrayS
      obtain ⟨c, htc, harrival⟩ := pc_arrives r hF t i hbusy
      have hroot' : onRoot (c + 1) i :=
        ((hU i).2 _ (by have := (hUB i).trans ht; omega)).2
          (((hU i).2 t ((hUB i).trans ht)).1 hroot)
      let q := pcPend r (t + 1) i
      have hqroot : CoRadialRay S (r.posAt t0 i) q := by
        simpa only [onRoot, harrival, q] using hroot'
      have hqaway : q ≠ center S :=
        (hinv (t + 1) (by omega)).away i q (right_mem_segment ℝ _ _)
      have hxs : r.posAt t i ≠ center (cfgAt r t) := by
        rw [hct]
        exact haway t h0t i
      have hqs : q ≠ center (cfgAt r t) := by rw [hct]; exact hqaway
      have hqray : CoRadialRay (cfgAt r t) (r.posAt t i) q := by
        change SameRay ℝ (r.posAt t i - center (cfgAt r t)) (q - center (cfgAt r t))
        rw [hct]
        have hr : CoRadialRay S (r.posAt t0 i) (r.posAt t i) := hroot
        have hnonzero : r.posAt t0 i - center S ≠ 0 :=
          sub_ne_zero.mpr (haway t0 le_rfl i)
        exact hr.symm.trans hqroot (fun h => absurd h hnonzero)
      by_cases hqx : q = r.posAt t i
      · left
        rcases stopPoint_reaches_or_far (r.posAt t i) D τ 1 with h | h
        · exact h.symm.trans (hpend.symm.trans hqx)
        · rw [← hpend, show pcPend r (t + 1) i = r.posAt t i from hqx, dist_self] at h
          norm_num at h
      · right
        have hR := (dist_pos.mpr hxs).trans_le
          ((isSED_center ⟨_, hmem t i⟩).1 _ (hmem t i))
        have hqseg : q ∈ segment ℝ (r.posAt t i) D := by
          dsimp only [q]
          rw [hpend]
          exact stopPoint_mem_segment _ _ _ _
        exact crStill_turn_radial hxs hR hturn hqseg hqx hqs hqray
  have hstill : ∀ i, ∃ A, B ≤ A ∧ ∀ t, A ≤ t →
      r.posAt t i = r.posAt A i ∧ pcPend r t i = r.posAt A i := by
    intro i
    refine crStill_radial_tail r hF i B ?_ ?_ (fun t ht => hlook t ht i)
    · intro t ht
      rw [(hinv t (h0B.trans ht)).fixed_c]
      exact haway t (h0B.trans ht) i
    · intro t ht
      have h1 := hinv t (h0B.trans ht)
      have h2 := hinv B h0B
      exact ⟨h1.fixed_c.trans h2.fixed_c.symm, h1.fixed_R.trans h2.fixed_R.symm⟩
  choose A hA using hstill
  let T := max B (Finset.univ.sup A)
  refine ⟨T, h0B.trans (le_max_left _ _), fun t ht i => ?_⟩
  have hAi : A i ≤ Finset.univ.sup A := Finset.le_sup (Finset.mem_univ i)
  have hAT : A i ≤ T := hAi.trans (le_max_right _ _)
  obtain ⟨hp, hpend⟩ := (hA i).2 t (hAT.trans ht)
  exact ⟨hp.trans ((hA i).2 T hAT).1.symm, hpend.trans ((hA i).2 T hAT).1.symm⟩


/-- From `HXStillInv` at every time after `t0` and a perpetual Co-radial phase: some time `T ≥ t0` is
frozen, not Central and not Half-disk (Lemma 5.3.5, pp. 59-61). -/
theorem hx_frozen_of_inv {n : ℕ} {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hF : r.Fair) {t0 : ℕ}
    (hco : ∀ t, t0 ≤ t → IsCoRadial (cfgAt r t))
    (hinv : ∀ t, t0 ≤ t → HXStillInv r t0 t) :
    ∃ T, t0 ≤ T ∧ FrozenAt r T ∧ ¬ IsCentral (cfgAt r T) ∧ ¬ IsHalfDisk (cfgAt r T) := by
  obtain ⟨T, hT0, hst⟩ := hx_eventually_still hT r hF hco hinv
  exact ⟨T, hT0, (pc_frozen_iff r T).2 fun i => (hst T le_rfl i).2,
    (hinv T hT0).not_central, (hinv T hT0).not_half⟩

/-! ## Not Half-disk after the exit: no robot crosses a line through two antipodal `SEC` robots -/

/-- `cross v` is affine along a segment. -/
theorem hx_cross_comb (v p d c : P) {s t : ℝ} (hst : s + t = 1) :
    cross v (s • p + t • d - c) = s * cross v (p - c) + t * cross v (d - c) := by
  obtain rfl : t = 1 - s := by linarith
  simp only [cross, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A segment that starts strictly left of the line `v` and never meets the line stays strictly
left of it. -/
theorem hx_seg_side {v p d c : P} (hp : 0 < cross v (p - c))
    (hline : ∀ q ∈ segment ℝ p d, cross v (q - c) ≠ 0) :
    ∀ q ∈ segment ℝ p d, 0 < cross v (q - c) := by
  have hd : 0 < cross v (d - c) := by
    by_contra hneg
    push Not at hneg
    have hD : 0 < cross v (p - c) - cross v (d - c) := by linarith
    have hs : -cross v (d - c) / (cross v (p - c) - cross v (d - c)) +
        cross v (p - c) / (cross v (p - c) - cross v (d - c)) = 1 := by
      rw [← add_div, div_eq_one_iff_eq hD.ne']; ring
    apply hline _ ⟨_, _, div_nonneg (by linarith) hD.le, div_nonneg hp.le hD.le, hs, rfl⟩
    rw [hx_cross_comb v p d c hs]
    field_simp
    ring
  rintro q ⟨s, t, hs, ht, hst, rfl⟩
  rw [hx_cross_comb v p d c hst]
  rcases hs.lt_or_eq with hs | hs
  · nlinarith
  · subst hs
    have : t = 1 := by linarith
    subst this; linarith

/-- For a nonzero vector `v : P`, the self-dot product `dot v v` is nonzero. The hypothesis `hv : v ≠ 0` is essential: the statement is false for `v = 0`. -/
theorem hx_dot_self_ne {v : P} (hv : v ≠ 0) : dot v v ≠ 0 := by
  intro h
  apply hv
  have h0 : v.ofLp 0 = 0 := by simp only [dot] at h; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
  have h1 : v.ofLp 1 = 0 := by simp only [dot] at h; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
  ext i; fin_cases i
  · simpa using h0
  · simpa using h1

/-- On the line of `v ≠ 0`, a vector is the multiple `dot v w / dot v v` of `v`. -/
theorem hx_line_smul {v w : P} (hv : v ≠ 0) (hc : cross v w = 0) :
    w = (dot v w / dot v v) • v := by
  have hvv := hx_dot_self_ne hv
  simp only [cross] at hc
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
    field_simp
    simp only [dot]
    linear_combination (-(v.ofLp 1)) * hc
  · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul]
    field_simp
    simp only [dot]
    linear_combination (v.ofLp 0) * hc

/-- For a nonzero vector `w : P`, the self-dot product `dot w w` is strictly positive. The hypothesis `hw : w ≠ 0` is essential: `dot 0 0 = 0`. -/
theorem hx_dot_pos_of_ne {w : P} (hw : w ≠ 0) :
    0 < dot w w := by
  rcases (hx_dot_self_ne hw).lt_or_gt with h | h
  · exfalso; simp only [dot] at h; nlinarith [sq_nonneg (w.ofLp 0), sq_nonneg (w.ofLp 1)]
  · exact h

/-- A nonzero vector on the line of `v` is on the ray of `v` or of `-v`. -/
theorem hx_line_ray {v w : P} (hv : v ≠ 0) (hc : cross v w = 0) (hw : w ≠ 0) :
    SameRay ℝ w v ∨ SameRay ℝ w (-v) := by
  have hw' := hx_line_smul hv hc
  rcases lt_trichotomy (dot v w / dot v v) 0 with h | h | h
  · right
    rw [hw', show (dot v w / dot v v) • v = (-(dot v w / dot v v)) • (-v) by
      rw [neg_smul, smul_neg, neg_neg]]
    exact SameRay.sameRay_nonneg_smul_left (-v) (by linarith)
  · exfalso; apply hw; rw [hw', h, zero_smul]
  · left; rw [hw']; exact SameRay.sameRay_nonneg_smul_left v h.le

/-- A segment that starts strictly left of the line `v`, avoids the centre `c` and meets neither
the ray of `a` (on the side of `v`) nor the ray of `b` (on the side of `-v`) stays strictly left of
the line. Used for the robots on either side of an antipodal pair of `SEC` robots. -/
theorem hx_seg_side_rays {v p d c a b : P} (hv : v ≠ 0) (hp : 0 < cross v (p - c))
    (haway : ∀ q ∈ segment ℝ p d, q ≠ c)
    (ha : SameRay ℝ (a - c) v) (hb : SameRay ℝ (b - c) (-v))
    (hrays : ∀ q ∈ segment ℝ p d, ¬ SameRay ℝ (q - c) (a - c) ∧ ¬ SameRay ℝ (q - c) (b - c)) :
    ∀ q ∈ segment ℝ p d, 0 < cross v (q - c) := by
  refine hx_seg_side hp fun q hq h0 => ?_
  have hq0 : q - c ≠ 0 := sub_ne_zero.mpr (haway q hq)
  rcases hx_line_ray hv h0 hq0 with h | h
  · exact (hrays q hq).1 (h.trans ha.symm fun h' => absurd h' hv)
  · exact (hrays q hq).2 (h.trans hb.symm fun h' => absurd h' (neg_ne_zero.mpr hv))

/-- Small positive numbers: for finitely many points with `0 < f e`, some `ε > 0` has
`ε * |g e| < f e` for all of them. -/
theorem hx_small_pos (F : Finset P) (f g : P → ℝ) (hf : ∀ e ∈ F, 0 < f e) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ e ∈ F, ε * |g e| < f e := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a F ha ih =>
    obtain ⟨ε, hε, hF⟩ := ih fun e he => hf e (Finset.mem_insert_of_mem he)
    have hfa := hf a (Finset.mem_insert_self a F)
    refine ⟨min ε (f a / (|g a| + 1)), lt_min hε (div_pos hfa (by positivity)), ?_⟩
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · calc min ε (f e / (|g e| + 1)) * |g e| ≤ f e / (|g e| + 1) * |g e| :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
        _ < f e := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith [abs_nonneg (g e)]
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)) (hF e he)

/-- The dot product of the vector with coordinates `x` and `y`, `WithLp.toLp 2 ![x, y]`, with `w : P` is `x * w.ofLp 0 + y * w.ofLp 1`. No hypothesis on `x`, `y` or `w` is needed. -/
theorem hx_dot_mk (x y : ℝ) (w : P) :
    dot (WithLp.toLp 2 ![x, y]) w = x * w.ofLp 0 + y * w.ofLp 1 := by
  simp [dot]

/-- If every robot on `SEC` is weakly right of the line `v` through the centre, then each ray of
the line (`σ • v`, `σ = ±1`) holds a robot on `SEC`: otherwise the disk could be moved
(`rif_move`). -/
theorem hx_sec_ray {S : Finset P} (hS : S.Nonempty) (hR : 0 < radius S) {v : P} (hv : v ≠ 0)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hext : ∀ e ∈ S, OnSEC S e → cross v (e - center S) ≤ 0) :
    ∃ a ∈ S, OnSEC S a ∧ SameRay ℝ (a - center S) (σ • v) ∧ a ≠ center S := by
  classical
  by_contra hno
  push Not at hno
  set c := center S
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσabs : ∀ x : ℝ, σ * x ≤ |x| := fun x => by
    rcases hσ with rfl | rfl
    · simpa using le_abs_self x
    · simpa using neg_le_abs x
  let F := (S.filter fun e => OnSEC S e ∧ cross v (e - c) < 0)
  obtain ⟨ε, hε, hF⟩ := hx_small_pos F (fun e => -cross v (e - c)) (fun e => dot v (e - c))
    (fun e he => by have := (Finset.mem_filter.mp he).2.2; linarith)
  let d : P := WithLp.toLp 2 ![v.ofLp 1 - σ * ε * v.ofLp 0, -v.ofLp 0 - σ * ε * v.ofLp 1]
  have hdd : ∀ w, dot d w = -cross v w - ε * (σ * dot v w) := by
    intro w; simp [d, cross, dot]; ring
  refine rif_move (isSED_center hS) (d := d) fun e he hon => ?_
  have hon' : OnSEC S e := hon
  have he0 : e ≠ c := by
    intro h; rw [OnSEC, h, dist_self] at hon'; linarith
  rw [hdd]
  rcases (hext e he hon').lt_or_eq with hlt | heq
  · have h1 := hF e (Finset.mem_filter.mpr ⟨he, hon', hlt⟩)
    have h2 := hσabs (dot v (e - c))
    nlinarith
  · have hw := hx_line_smul hv heq
    have hvv := hx_dot_pos_of_ne hv
    rcases lt_trichotomy (σ * dot v (e - c)) 0 with h | h | h
    · rw [heq]; nlinarith
    · exfalso; apply he0; apply sub_eq_zero.mp
      have : dot v (e - c) = 0 := by
        rcases hσ with rfl | rfl <;> linarith
      rw [hw, this, zero_div, zero_smul]
    · exfalso; apply he0; apply hno e he hon'
      rw [hw, show (dot v (e - c) / dot v v) • v = (σ * dot v (e - c) / dot v v) • (σ • v) by
        rw [smul_smul]; congr 1; field_simp; rw [sq, hσ2, mul_one]]
      exact SameRay.sameRay_nonneg_smul_left _ (div_pos h hvv).le

/-- Not Half-disk is kept when the robots on `SEC` stay, the disk is the same, and no robot
crosses a line through two antipodal robots on `SEC` (`side`: if a robot is strictly left of such
a line at the reference time, some robot is strictly left of it now). Used for
`HXStillInv.not_half`. -/
theorem hx_not_half {S T : Finset P} (hS : S.Nonempty) (hR : 0 < radius S)
    (hc : center T = center S) (hext : ∀ e ∈ S, OnSEC S e → e ∈ T) (hh : ¬ IsHalfDisk S)
    (side : ∀ v a b, v ≠ 0 → a ∈ S → OnSEC S a → SameRay ℝ (a - center S) v → a ≠ center S →
      b ∈ S → OnSEC S b → SameRay ℝ (b - center S) (-v) → b ≠ center S →
      ∀ x ∈ S, 0 < cross v (x - center S) → ∃ y ∈ T, 0 < cross v (y - center S)) :
    ¬ IsHalfDisk T := by
  rintro ⟨v, hv0, hv⟩
  have hv' : ∀ y ∈ T, cross v (y - center S) ≤ 0 := fun y hy => by rw [← hc]; exact hv y hy
  have hext' : ∀ e ∈ S, OnSEC S e → cross v (e - center S) ≤ 0 :=
    fun e he hon => hv' e (hext e he hon)
  obtain ⟨a, haS, haon, ha, ha0⟩ := hx_sec_ray hS hR hv0 (Or.inl rfl) hext'
  obtain ⟨b, hbS, hbon, hb, hb0⟩ := hx_sec_ray hS hR hv0 (Or.inr rfl) hext'
  rw [one_smul] at ha
  rw [neg_one_smul] at hb
  apply hh
  refine ⟨v, hv0, fun x hx => ?_⟩
  by_contra hpos
  push Not at hpos
  obtain ⟨y, hy, hy'⟩ := side v a b hv0 haS haon ha ha0 hbS hbon hb hb0 x hx hpos
  exact absurd (hv' y hy) (not_le.mpr hy')

/-! ## Reduction to the two ray facts

The fixed disk, the excluded classes and `away` come from the invariant `HXDInv` of
`AsyncCirclePhaseHalfExitCoRadialLeaveInnerDisk` (hub #5170), which holds at every time of a
perpetual Co-radial phase after the exit (`hxd_base`, `hxd_step`). What remains of `HXStillInv` are
the two facts about the rays of the robots at `t4` collected in `HXRayInv`. -/

/-- The ray facts of the Co-radial phase after `t0` (roots = rays of the positions at `t0`): a robot
co-radial with another robot is on its root, and a residual path that leaves its root meets the
root only at the robot's position (Lemma 5.3.5, pp. 59-61: a robot that has left its ray is never
co-radial again). -/
structure HXRayInv {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t0 t : ℕ) : Prop where
  overlap : ∀ i j, i ≠ j → CoRadialRay (cfgAt r t0) (r.posAt t i) (r.posAt t j) →
    CoRadialRay (cfgAt r t0) (r.posAt t0 i) (r.posAt t i)
  root_endpoint : ∀ i, ∀ q ∈ segment ℝ (r.posAt t i) (pcPend r t i),
    ¬ CoRadialRay (cfgAt r t0) (r.posAt t0 i) q →
    ∀ q' ∈ segment ℝ (r.posAt t i) (pcPend r t i), CoRadialRay (cfgAt r t0) (r.posAt t0 i) q' →
      q' = r.posAt t i

/-- `HXDInv` (hub #5170) at every time of a perpetual Co-radial phase after the Half-disk exit. -/
theorem hx_hxd_all {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) {t4 : ℕ}
    (hx : HalfExitAt r t4) (hco : ∀ t, t4 ≤ t → IsCoRadial (cfgAt r t)) :
    ∀ t, t4 ≤ t → HXDInv r t4 t := by
  have hR : 0 < radius (cfgAt r t4) := by
    have hm := rif_mem r t4 ⟨0, by omega⟩
    have hne : r.posAt t4 ⟨0, by omega⟩ ≠ center (cfgAt r t4) := by
      intro h
      apply hx.1
      unfold IsCentral
      rw [← h]
      exact hm
    exact (dist_pos.2 hne).trans_le ((isSED_center ⟨_, hm⟩).1 _ hm)
  have hk : ∀ k, HXDInv r t4 (t4 + k) := by
    intro k
    induction k with
    | zero => rw [Nat.add_zero]; exact hxd_base hn hI hx hR
    | succ k ih => exact hxd_step hn hT r hI hx.2.1 hR ih (hco (t4 + k) (by omega))
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact hk k

/-- Lemma 5.3.5 (pp. 59-61) at the Half-disk exit, from the ray facts: if the run stays Co-radial
after `t4` and `HXRayInv r t4 t` holds at every `t ≥ t4`, some time `T ≥ t4` is frozen, not Central
and not Half-disk. -/
theorem hx_frozen_of_rays {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t4 : ℕ}
    (hx : HalfExitAt r t4) (hco : ∀ t, t4 ≤ t → IsCoRadial (cfgAt r t))
    (hray : ∀ t, t4 ≤ t → HXRayInv r t4 t) :
    ∃ T, t4 ≤ T ∧ FrozenAt r T ∧ ¬ IsCentral (cfgAt r T) ∧ ¬ IsHalfDisk (cfgAt r T) := by
  refine hx_frozen_of_inv hT r hF hco fun t ht => ?_
  have hd := hx_hxd_all hn hT r hI hx hco t ht
  obtain ⟨hc, hR⟩ := hxd_disk hn hd
  obtain ⟨hcen, hhalf, hpre, hreg⟩ := hxd_classes hn hI hd hx.2.1 (hco t ht)
  exact ⟨hc, hR, hreg, hpre, hcen, hhalf, fun i q hq => hd.away i q hq,
    (hray t ht).overlap, (hray t ht).root_endpoint⟩

/-- The destinations of procedure Co-radial (p. 36) with the guards of a turn: the robot stays,
moves radially to `antiFoot S x`, or turns by `minGap S / 3`, and then it is `ClosestCoRadial`, in
`SED/3`, and no robot is inside `SED/3` and co-radial with no other robot (branch 1 is not active).
The last fact is what keeps turns away from the pending legs of `t4` that start inside `SED/3`. -/
theorem hx_dest_cases {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {S : Finset P} {x D : P}
    (hreg : ¬ IsRegular S) (hpre : ¬ IsPreRegular S)
    (hcentral : ¬ IsCentral S) (hhalf : ¬ IsHalfDisk S) (hco : IsCoRadial S) (hx : x ∈ S)
    (hD : D ∈ genDest W Fs Cr S x) :
    D = x ∨ D = antiFoot S x ∨
      (ClosestCoRadial S x ∧ InSED3 S x ∧ (∀ y ∈ S, ¬ (¬ IsCoRadialPt S y ∧ InInt3 S y)) ∧
        D ∈ turnPts S x (minGap S / 3)) := by
  have hstep : genStep W Fs Cr S x = coRadialDest S x := by
    simp [genStep, hreg, hpre, hcentral, hhalf, hco]
  rw [genDest, hstep, orStay] at hD
  by_cases hne : (coRadialDest S x).Nonempty
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hne)] at hD
    unfold coRadialDest at hD
    by_cases h1 : ∃ y ∈ S, ¬ IsCoRadialPt S y ∧ InInt3 S y
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hD
      by_cases h1' : ¬ IsCoRadialPt S x ∧ InInt3 S x
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1')] at hD; exact Or.inr (Or.inl (Set.mem_singleton_iff.mp hD))
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1')] at hD; exact Or.inl (Set.mem_singleton_iff.mp hD)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hD
      by_cases h2 : ∃ y ∈ S, ClosestCoRadial S y ∧ ¬ InSED3 S y
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hD
        by_cases h2' : ClosestCoRadial S x ∧ ¬ InSED3 S x
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h2')] at hD; exact Or.inr (Or.inl (Set.mem_singleton_iff.mp hD))
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2')] at hD; exact Or.inl (Set.mem_singleton_iff.mp hD)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hD
        by_cases h3 : ClosestCoRadial S x
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at hD
          refine Or.inr (Or.inr ⟨h3, ?_, fun y hy hh => h1 ⟨y, hy, hh⟩, hD⟩)
          by_contra hs
          exact h2 ⟨x, hx, h3, hs⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)] at hD; exact Or.inl (Set.mem_singleton_iff.mp hD)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hD; exact Or.inl (Set.mem_singleton_iff.mp hD)

/-- For nonzero `w` and `v` and an angle `α` with `0 < α` and `α < Real.pi / 2`, the angle between `w` and `v` is at most `α` exactly when `Real.cos α * |cross w v| ≤ Real.sin α * dot w v`. The bounds on `α` keep `Real.sin α` and `Real.cos α` positive, and `hw` and `hv` make the angle and the norm product well-behaved. -/
theorem hxc_angle_iff {w v : P} (hw : w ≠ 0) (hv : v ≠ 0) {α : ℝ} (hα0 : 0 < α)
    (hα : α < Real.pi / 2) :
    InnerProductGeometry.angle w v ≤ α ↔
      Real.cos α * |cross w v| ≤ Real.sin α * dot w v := by
  set θ := InnerProductGeometry.angle w v with hθ
  have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg w v
  have hθπ : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi w v
  have hX : 0 < ‖w‖ * ‖v‖ := mul_pos (norm_pos_iff.2 hw) (norm_pos_iff.2 hv)
  have hc := InnerProductGeometry.cos_angle_mul_norm_mul_norm w v
  have hs := InnerProductGeometry.sin_angle_mul_norm_mul_norm w v
  rw [← hθ] at hc hs
  rw [inner_eq_dot] at hc
  rw [inner_eq_dot, inner_eq_dot, inner_eq_dot] at hs
  have hpd := hxd_par_dot w v v
  have hsq : dot w w * dot v v - dot w v * dot w v = cross w v * cross w v := by
    linarith
  rw [hsq, Real.sqrt_mul_self_eq_abs] at hs
  have key : Real.sin (α - θ) * (‖w‖ * ‖v‖) =
      Real.sin α * dot w v - Real.cos α * |cross w v| := by
    rw [Real.sin_sub, ← hc, ← hs]; ring
  constructor
  · intro h
    have : 0 ≤ Real.sin (α - θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    nlinarith
  · intro h
    by_contra hlt
    push Not at hlt
    have : Real.sin (α - θ) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    nlinarith

/-- If `w ≠ 0`, `cross w v = 0` (so `v` lies on the line through `w`), and `0 ≤ dot w v`, then `v = 0` or `v` lies on the ray of `w`, as stated by `SameRay ℝ v w`. The nonnegativity of `dot w v` rules out the opposite ray. -/
theorem hxc_ray {w v : P} (hw : w ≠ 0) (hc : cross w v = 0) (hd : 0 ≤ dot w v) :
    v = 0 ∨ SameRay ℝ v w := by
  rcases hd.eq_or_lt with h | h
  · exact Or.inl (hxd_eq_zero hw hc h.symm)
  · right
    refine hxd_line_sameRay (v := w) (s := 1) hc (hxd_cross_self w) ?_ ?_
    · linarith
    · have := hxd_dot_self_pos hw; linarith

/-- Let `w ≠ 0`, `0 < s`, and let the `ε`-signed cross products against `w` satisfy `0 < ε * cross w (x - c)` at `x` and `ε * cross w (y - c) ≤ 0` at `y`. If also `hfx` and `hfy` bound `s * dot w (· - c) - k * (ε * cross w (· - c))` below by `0` at `x` and `y` respectively, then some `z` on the segment from `x` to `y` is either `c` itself or lies on the ray of `w` from `c`, as stated by `SameRay ℝ (z - c) w`. -/
theorem hxc_core {c w x y : P} (hw : w ≠ 0) {s k ε : ℝ} (hs : 0 < s)
    (hx : 0 < ε * cross w (x - c)) (hy : ε * cross w (y - c) ≤ 0)
    (hfx : 0 ≤ s * dot w (x - c) - k * (ε * cross w (x - c)))
    (hfy : 0 ≤ s * dot w (y - c) - k * (ε * cross w (y - c))) :
    ∃ z ∈ segment ℝ x y, z = c ∨ SameRay ℝ (z - c) w := by
  set Bx := cross w (x - c)
  set By := cross w (y - c)
  have hD : 0 < ε * Bx - ε * By := by linarith
  set D := ε * Bx - ε * By
  set σ := -(ε * By) / D with hσ
  set τ := ε * Bx / D with hτ
  have hσ0 : 0 ≤ σ := div_nonneg (by linarith) hD.le
  have hτ0 : 0 ≤ τ := div_nonneg hx.le hD.le
  have hst : σ + τ = 1 := by
    rw [hσ, hτ, ← add_div]; field_simp; ring
  refine ⟨σ • x + τ • y, ⟨σ, τ, hσ0, hτ0, hst, rfl⟩, ?_⟩
  have hsub := hxd_seg_sub (c := c) hst (rfl : σ • x + τ • y = _)
  have hB : cross w (σ • x + τ • y - c) = 0 := by
    rw [hsub, hxd_cross_comb, hσ, hτ]
    field_simp
    ring
  have hA : 0 ≤ dot w (σ • x + τ • y - c) := by
    rw [hsub, hxd_dot_comb]
    have h1 : σ * Bx + τ * By = 0 := by rw [hsub, hxd_cross_comb] at hB; exact hB
    have h2 : 0 ≤ σ * (s * dot w (x - c) - k * (ε * Bx)) +
        τ * (s * dot w (y - c) - k * (ε * By)) :=
      add_nonneg (mul_nonneg hσ0 hfx) (mul_nonneg hτ0 hfy)
    have h3 : s * (σ * dot w (x - c) + τ * dot w (y - c)) ≥ 0 := by
      have : s * (σ * dot w (x - c) + τ * dot w (y - c)) =
          σ * (s * dot w (x - c) - k * (ε * Bx)) +
          τ * (s * dot w (y - c) - k * (ε * By)) + k * ε * (σ * Bx + τ * By) := by ring
      rw [this, h1]; linarith
    by_contra hneg
    push Not at hneg
    nlinarith
  rcases hxc_ray hw hB hA with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr h

/-- If `ε` is `1` or `-1` and `0 < ε * B`, then `ε * B = |B|`; hence the failure `¬ k * |B| ≤ s * A` of `hbad` gives the strict inequality `s * A - k * (ε * B) < 0`. -/
theorem hxc_bad {s k ε A B : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hbad : ¬ k * |B| ≤ s * A) (hB : 0 < ε * B) : s * A - k * (ε * B) < 0 := by
  rcases hε with rfl | rfl
  · rw [abs_of_pos (by linarith)] at hbad; push Not at hbad; linarith
  · rw [abs_of_neg (by linarith)] at hbad; push Not at hbad; linarith

/-- If `u ≠ c` and `0 < α < Real.pi / 2`, and both endpoints satisfy `α < EuclideanGeometry.angle u c a` and `α < EuclideanGeometry.angle u c b`, then every point `q` on the segment from `a` to `b` still satisfies `α < EuclideanGeometry.angle u c q`, provided `hoff` says no point of the segment is `c` or lies on the ray of `u - c` from `c`. -/
theorem hx_cone_seg {c u a b : P} (hu : u ≠ c) {α : ℝ} (hα0 : 0 < α) (hα : α < Real.pi / 2)
    (ha : α < EuclideanGeometry.angle u c a) (hb : α < EuclideanGeometry.angle u c b)
    (hoff : ∀ q ∈ segment ℝ a b, q ≠ c ∧ ¬ SameRay ℝ (q - c) (u - c)) :
    ∀ q ∈ segment ℝ a b, α < EuclideanGeometry.angle u c q := by
  intro q hq
  by_contra hle
  push Not at hle
  have hw : u - c ≠ 0 := sub_ne_zero.2 hu
  have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hk : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα⟩
  have hiff : ∀ p ∈ segment ℝ a b, (EuclideanGeometry.angle u c p ≤ α ↔
      Real.cos α * |cross (u - c) (p - c)| ≤ Real.sin α * dot (u - c) (p - c)) := by
    intro p hp
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
    exact hxc_angle_iff hw (sub_ne_zero.2 (hoff p hp).1) hα0 hα
  have hamem := left_mem_segment ℝ a b
  have hbmem := right_mem_segment ℝ a b
  have hQ := (hiff q hq).1 hle
  have hA : ¬ _ := fun h => (not_le.2 ha) ((hiff a hamem).2 h)
  have hB : ¬ _ := fun h => (not_le.2 hb) ((hiff b hbmem).2 h)
  -- produce a contradiction point
  suffices hz : ∃ z ∈ segment ℝ a b, z = c ∨ SameRay ℝ (z - c) (u - c) by
    obtain ⟨z, hz, h | h⟩ := hz
    · exact (hoff z hz).1 h
    · exact (hoff z hz).2 h
  set s := Real.sin α
  set k := Real.cos α
  set w := u - c
  rcases eq_or_ne (cross w (q - c)) 0 with h0 | h0
  · refine ⟨q, hq, ?_⟩
    rw [h0, abs_zero, mul_zero] at hQ
    have : 0 ≤ dot w (q - c) := by
      by_contra hn; push Not at hn; nlinarith
    rcases hxc_ray hw h0 this with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr h
  obtain ⟨ε, hε, hεB, hεabs⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * cross w (q - c) ∧
      |cross w (q - c)| = ε * cross w (q - c) := by
    rcases h0.lt_or_gt with h | h
    · exact ⟨-1, Or.inr rfl, by linarith, by rw [abs_of_neg h]; ring⟩
    · exact ⟨1, Or.inl rfl, by linarith, by rw [abs_of_pos h]; ring⟩
  have hGq : 0 ≤ s * dot w (q - c) - k * (ε * cross w (q - c)) := by
    rw [← hεabs]; linarith
  obtain ⟨σ, τ, hσ, hτ, hst, rfl⟩ := id hq
  have hsub := hxd_seg_sub (c := c) hst (rfl : σ • a + τ • b = _)
  have hGcomb : s * dot w (σ • a + τ • b - c) - k * (ε * cross w (σ • a + τ • b - c)) =
      σ * (s * dot w (a - c) - k * (ε * cross w (a - c))) +
      τ * (s * dot w (b - c) - k * (ε * cross w (b - c))) := by
    rw [hsub, hxd_dot_comb, hxd_cross_comb]; ring
  have hsubset : ∀ p ∈ segment ℝ a b, segment ℝ (σ • a + τ • b) p ⊆ segment ℝ a b :=
    fun p hp => (convex_segment a b).segment_subset hq hp
  by_cases hGa : 0 ≤ s * dot w (a - c) - k * (ε * cross w (a - c))
  · have hBa : ε * cross w (a - c) ≤ 0 := by
      by_contra hn; push Not at hn
      have := hxc_bad hε hA hn; linarith
    obtain ⟨z, hz, hz'⟩ := hxc_core hw hs hεB hBa hGq hGa
    exact ⟨z, hsubset a hamem hz, hz'⟩
  · push Not at hGa
    have hGb : 0 ≤ s * dot w (b - c) - k * (ε * cross w (b - c)) := by
      by_contra hn; push Not at hn
      have : σ * (s * dot w (a - c) - k * (ε * cross w (a - c))) +
          τ * (s * dot w (b - c) - k * (ε * cross w (b - c))) < 0 := by
        rcases hσ.eq_or_lt with h | h
        · subst h; simp at hst; subst hst; linarith
        · nlinarith
      linarith
    have hBb : ε * cross w (b - c) ≤ 0 := by
      by_contra hn; push Not at hn
      have := hxc_bad hε hB hn; linarith
    obtain ⟨z, hz, hz'⟩ := hxc_core hw hs hεB hBb hGq hGb
    exact ⟨z, hsubset b hbmem hz, hz'⟩

/-- The vector from `c` to `p` as a complex number. -/
noncomputable def hxe_z (c p : P) : ℂ := ⟨(p - c).ofLp 0, (p - c).ofLp 1⟩

/-- The complex number `hxe_z c p`, whose real and imaginary parts are the coordinates of `p - c`, is nonzero whenever `p ≠ c`. -/
theorem hxe_cplx_ne {c p : P} (hp : p ≠ c) : hxe_z c p ≠ 0 := by
  intro h
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp only [hxe_z, Complex.zero_re, Complex.zero_im] at h0 h1
  apply hp
  rw [← sub_eq_zero]
  ext i; fin_cases i
  · simpa using h0
  · simpa using h1

/-- The vector from `c` to itself is zero, so `hxe_z c c = 0`. -/
theorem hxe_z_self (c : P) : hxe_z c c = 0 := by
  apply Complex.ext <;> simp [hxe_z]

/-- `hxe_z c ·` is affine in its second argument: if `p + q = 1`, then `hxe_z c (p • x + q • d) = (p : ℂ) * hxe_z c x + (q : ℂ) * hxe_z c d`. No nondegeneracy hypothesis on `x`, `d` or `c` is needed. -/
theorem hxe_z_comb (c x d : P) {p q : ℝ} (hpq : p + q = 1) :
    hxe_z c (p • x + q • d) = (p : ℂ) * hxe_z c x + (q : ℂ) * hxe_z c d := by
  apply Complex.ext
  · simp [hxe_z]
    linear_combination (c.ofLp 0) * hpq
  · simp [hxe_z]
    linear_combination (c.ofLp 1) * hpq

/-- If `e ≠ c` and `p ≠ c`, the sine of the clockwise angle `cw c e p` from `e` to `p` around `c`, scaled by the lengths `‖hxe_z c e‖` and `‖hxe_z c p‖` of the vectors from `c`, equals `-cross (e - c) (p - c)`. The hypotheses ensure both vectors from `c` are nonzero. -/
theorem hxe_sin_cw {c e p : P} (he : e ≠ c) (hp : p ≠ c) :
    Real.sin (cw c e p) * (‖hxe_z c e‖ * ‖hxe_z c p‖) = -cross (e - c) (p - c) := by
  set ze : ℂ := hxe_z c e with hze
  set zp : ℂ := hxe_z c p with hzp
  have hze0 : ze ≠ 0 := hxe_cplx_ne he
  have hzp0 : zp ≠ 0 := hxe_cplx_ne hp
  have hne : 0 < ‖ze‖ := norm_pos_iff.2 hze0
  have hnp : 0 < ‖zp‖ := norm_pos_iff.2 hzp0
  have hs : Real.sin (cw c e p) = Real.sin (argAt c e - argAt c p) := by
    unfold cw
    rw [toIcoMod, zsmul_eq_mul]
    exact Real.sin_sub_int_mul_two_pi _ _
  rw [hs, Real.sin_sub]
  have hae : argAt c e = Complex.arg ze := rfl
  have hap : argAt c p = Complex.arg zp := rfl
  rw [hae, hap, Complex.sin_arg, Complex.sin_arg, Complex.cos_arg hze0, Complex.cos_arg hzp0]
  field_simp
  simp only [hze, hzp, hxe_z, cross]
  ring

/-- On `[π, 2π)` the clockwise angle puts `e` weakly on the negative side of `c - b`. -/
theorem hxe_cross_nonpos {c b e : P} (hb : b ≠ c) (he : e ≠ c) (h1 : Real.pi ≤ cw c b e) :
    cross (c - b) (e - c) ≤ 0 := by
  obtain ⟨-, h2⟩ := ucf_cw_mem c b e
  have hs : Real.sin (cw c b e) ≤ 0 := by
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := cw c b e - Real.pi) (by linarith)
      (by linarith)
    rw [Real.sin_sub_pi] at this
    linarith
  have key := hxe_sin_cw hb he
  have n1 := norm_pos_iff.2 (hxe_cplx_ne hb)
  have n2 := norm_pos_iff.2 (hxe_cplx_ne he)
  have hneg : cross (c - b) (e - c) = - cross (b - c) (e - c) := by
    simp only [cross, PiLp.sub_apply]; ring
  have := mul_nonpos_of_nonpos_of_nonneg hs (mul_pos n1 n2).le
  linarith

theorem hxe_half {S : Finset P} {b : P} (hb : b ≠ center S) (hcen : ¬ IsCentral S)
    (h : ∀ s ∈ S, s = b ∨ Real.pi ≤ cw (center S) b s) : IsHalfDisk S := by
  refine ⟨center S - b, sub_ne_zero.2 (Ne.symm hb), fun s hs => ?_⟩
  rcases h s hs with rfl | h1
  · simp only [cross, PiLp.sub_apply]; ring_nf; rfl
  · have hsc : s ≠ center S := fun h0 => hcen (show center S ∈ S from h0 ▸ hs)
    exact hxe_cross_nonpos hb hsc h1

theorem hxe_cw_of_mul {c x y : P} {Q : ℂ} (hx : x ≠ c) (hQ : Q ≠ 0)
    (h : hxe_z c y = hxe_z c x * Q) :
    cw c x y = toIcoMod Real.two_pi_pos 0 (-Complex.arg Q) :=
  fot_cw_of_mul hx hQ h

theorem hxe_arg_pos {c y e : P} {κ : ℝ} (hκ : 0 < κ) (h : y - c = κ • (e - c)) :
    argAt c y = argAt c e :=
  ucf_arg_pos hκ h

/-- Along a chord `[b, d]` spanning a clockwise angle below `π`, points stay off `c` and their
clockwise angle from `b` is at most that of `d`. -/
theorem hxe_chord {c b d : P} (hb : b ≠ c) (hd : d ≠ c) (hlt : cw c b d < Real.pi) :
    ∀ y ∈ segment ℝ b d, y ≠ c ∧ cw c b y ≤ cw c b d := by
  have hX : hxe_z c b ≠ 0 := hxe_cplx_ne hb
  have hD : hxe_z c d ≠ 0 := hxe_cplx_ne hd
  obtain ⟨ω, hXD⟩ : ∃ ω, hxe_z c b * ω = hxe_z c d :=
    ⟨(hxe_z c b)⁻¹ * hxe_z c d, by
      linear_combination hxe_z c d * mul_inv_cancel₀ hX⟩
  have hω0 : ω ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hXD
    exact hD hXD.symm
  have hβω := hxe_cw_of_mul hb hω0 hXD.symm
  have hargω : Complex.arg ω ≤ 0 := by
    by_contra h
    have h' : 0 < Complex.arg ω := not_le.1 h
    rw [ucf_tm_neg (by linarith [Complex.arg_le_pi ω]) (by linarith)] at hβω
    linarith [Complex.arg_le_pi ω]
  have hβ : cw c b d = -Complex.arg ω := by
    rw [hβω]
    exact ucf_tm_nonneg (by linarith) (by linarith [Complex.neg_pi_lt_arg ω, Real.pi_pos])
  have hωpos : ω.im < 0 ∨ (ω.im = 0 ∧ 0 < ω.re) := by
    rcases lt_trichotomy ω.im 0 with h | h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      rcases lt_trichotomy ω.re 0 with h' | h' | h'
      · have := Complex.arg_eq_pi_iff.2 ⟨h', h⟩
        linarith [Real.pi_pos]
      · exact absurd (Complex.ext (by simp [h']) (by simp [h])) hω0
      · exact h'
    · have h1 := Complex.arg_nonneg_iff.2 h.le
      have h2 := Complex.arg_eq_zero_iff.1 (le_antisymm hargω h1)
      linarith [h2.2]
  rintro y ⟨p, q, hp, hq, hpq, rfl⟩
  have hre : ((p : ℂ) + (q : ℂ) * ω).re = p + q * ω.re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
  have him : ((p : ℂ) + (q : ℂ) * ω).im = q * ω.im := by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, zero_add]
  have hQ : ((p : ℂ) + (q : ℂ) * ω).im < 0 ∨
      (((p : ℂ) + (q : ℂ) * ω).im = 0 ∧ 0 < ((p : ℂ) + (q : ℂ) * ω).re) := by
    rw [hre, him]
    rcases eq_or_lt_of_le hq with hq0 | hqpos
    · right
      rw [← hq0]
      exact ⟨by ring, by linarith⟩
    · rcases hωpos with h | ⟨h, h'⟩
      · exact Or.inl (mul_neg_of_pos_of_neg hqpos h)
      · right
        rw [h, mul_zero]
        exact ⟨rfl, by have := mul_pos hqpos h'; linarith⟩
  have hQ0 : ((p : ℂ) + (q : ℂ) * ω) ≠ 0 := by
    intro h0
    rw [h0] at hQ
    simp at hQ
  have hy : hxe_z c (p • b + q • d) = hxe_z c b * ((p : ℂ) + (q : ℂ) * ω) := by
    rw [hxe_z_comb _ _ _ hpq, ← hXD]; ring
  have hyc : p • b + q • d ≠ c := by
    intro h0
    have h1 : hxe_z c (p • b + q • d) = 0 := by rw [h0]; exact hxe_z_self _
    rw [hy] at h1
    exact mul_ne_zero hX hQ0 h1
  have hcw := hxe_cw_of_mul hb hQ0 hy
  rw [ucf_tm_nonneg (by
      rcases hQ with h | ⟨h, h'⟩
      · linarith [Complex.arg_neg_iff.2 h]
      · linarith [(Complex.arg_eq_zero_iff.2 ⟨h'.le, h⟩)])
    (by linarith [Complex.neg_pi_lt_arg ((p : ℂ) + (q : ℂ) * ω), Real.pi_pos])] at hcw
  have hQR : ω * ((p : ℂ) * ω⁻¹ + q) = (p : ℂ) + (q : ℂ) * ω := by
    linear_combination (p : ℂ) * mul_inv_cancel₀ hω0
  have hR0 : ((p : ℂ) * ω⁻¹ + q) ≠ 0 := by
    intro h0
    apply hQ0
    rw [← hQR, h0, mul_zero]
  have hRim' : ((p : ℂ) * ω⁻¹ + q).im = p * (-ω.im / Complex.normSq ω) := by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.inv_im]
  have hωim : ω.im ≤ 0 := by rcases hωpos with h | ⟨h, -⟩ <;> linarith
  have hRim : 0 ≤ ((p : ℂ) * ω⁻¹ + q).im := by
    rw [hRim']
    exact mul_nonneg hp (div_nonneg (by linarith) (Complex.normSq_nonneg ω))
  have hRarg := Complex.arg_nonneg_iff.2 hRim
  have hsum := Complex.arg_mul hω0 hR0
    ⟨by linarith [Complex.neg_pi_lt_arg ω], by linarith [Complex.arg_le_pi ((p : ℂ) * ω⁻¹ + q)]⟩
  rw [hQR] at hsum
  refine ⟨hyc, ?_⟩
  rw [hcw, hβ]
  linarith

theorem hx_er_free {S : Finset P} {x d : P} (h : EarlyRadial S x d) (_hx : x ∈ S)
    (hcen : ¬ IsCentral S) (hhalf : ¬ IsHalfDisk S) (hR : 0 < radius S) :
    ∀ y ∈ segment ℝ x d, y ≠ x → ∀ z ∈ S, z ≠ x → ¬ SameRay ℝ (y - center S) (z - center S) := by
  intro y hy _ z hz hzx hsr
  obtain ⟨hxc, -, q, hq, hdq, hsec⟩ := h
  have hqc : q ≠ center S := by
    intro h0
    have : dist q (center S) = radius S / 3 := hq
    rw [h0, dist_self] at this
    linarith
  have hzc : z ≠ center S := fun h0 => hcen (show center S ∈ S from h0 ▸ hz)
  have hyseg : y ∈ segment ℝ x q :=
    (convex_segment x q).segment_subset (left_mem_segment ℝ x q) hdq hy
  have hzE : z ∈ S.erase x := Finset.mem_erase.2 ⟨hzx, hz⟩
  have hcw : y ≠ center S → ∀ p, cw (center S) p y = cw (center S) p z := by
    intro hyc p
    have harg : argAt (center S) y = argAt (center S) z := by
      obtain ⟨r1, r2, h1, h2, heq⟩ := hsr.exists_pos (sub_ne_zero.2 hyc) (sub_ne_zero.2 hzc)
      have : y - center S = (r2 / r1) • (z - center S) := by
        rw [div_eq_inv_mul, mul_smul, ← heq, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
      exact hxe_arg_pos (div_pos h2 h1) this
    unfold cw; rw [harg]
  rcases hsec with h1 | h2
  · have hlt : cw (center S) x q < Real.pi := by
      by_contra hge
      apply hhalf
      refine hxe_half hxc hcen fun s hs => ?_
      by_cases hsx : s = x
      · exact Or.inl hsx
      · have := h1 s (Finset.mem_erase.2 ⟨hsx, hs⟩)
        exact Or.inr (by linarith [not_lt.1 hge])
    obtain ⟨hyc, hle⟩ := hxe_chord hxc hqc hlt y hyseg
    have := h1 z hzE
    rw [← hcw hyc x] at this
    linarith
  · have hlt : cw (center S) q x < Real.pi := by
      by_contra hge
      apply hhalf
      refine hxe_half hqc hcen fun s hs => Or.inr ?_
      by_cases hsx : s = x
      · rw [hsx]; exact not_lt.1 hge
      · have := h2 s (Finset.mem_erase.2 ⟨hsx, hs⟩)
        linarith [not_lt.1 hge]
    rw [segment_symm] at hyseg
    obtain ⟨hyc, hle⟩ := hxe_chord hqc hxc hlt y hyseg
    have := h2 z hzE
    rw [← hcw hyc q] at this
    linarith

/-! ## The path-level invariant of the Co-radial phase after the Half-disk exit

Measured against the exit time `t4` (centre `c = center (cfgAt r t4)`, roots = rays of the
positions at `t4`). Every residual path is radial, a Co-radial turn started after `t4` (with the
angular data of its start), or the unfinished non-radial leg of `t4`. Two path points on one ray
are both on their roots (`ov`), in the radial order of the roots (`ord`). -/

/-- Points of a segment from `x` towards a point `d` of the ray of `x` lie on the ray of `x`. -/
theorem hxr_seg_ray {c x d w : P} (hd : SameRay ℝ (d - c) (x - c)) (hw : w ∈ segment ℝ x d) :
    SameRay ℝ (x - c) (w - c) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hw
  rw [hxd_seg_sub (c := c) hst rfl]
  exact (SameRay.nonneg_smul_right (SameRay.refl _) hs).add_right (hd.symm.nonneg_smul_right ht)

/-- A segment that leaves the ray of its start `x` and avoids `c` meets that ray only at `x`. -/
theorem hxr_seg_root {c x d q : P} (hns : ¬ SameRay ℝ (d - c) (x - c))
    (haway : ∀ y ∈ segment ℝ x d, y ≠ c) (hq : q ∈ segment ℝ x d)
    (hr : SameRay ℝ (x - c) (q - c)) : q = x := by
  have hx : x ≠ c := haway x (left_mem_segment ℝ x d)
  have hqc : q ≠ c := haway q hq
  by_contra hne
  obtain ⟨k, -, hkq⟩ := crStill_ray_scale hr hx hqc
  obtain ⟨m, hm⟩ := crStill_segment_line hq hne hkq
  rcases le_or_gt 0 m with h0 | h0
  · apply hns
    rw [hm]
    exact SameRay.sameRay_nonneg_smul_left _ h0
  · have hden : 0 < 1 - m := by linarith
    have hs : (-m / (1 - m)) + 1 / (1 - m) = 1 := by field_simp; ring
    apply haway ((-m / (1 - m)) • x + (1 / (1 - m)) • d)
      ⟨_, _, div_nonneg (by linarith) hden.le, div_nonneg zero_le_one hden.le, hs, rfl⟩
    apply sub_eq_zero.mp
    rw [hxd_seg_sub (c := c) hs rfl, hm, smul_smul, ← add_smul]
    have : -m / (1 - m) + 1 / (1 - m) * m = 0 := by field_simp; ring
    rw [this, zero_smul]

theorem hxr_angle_left {c a b z : P} (h : SameRay ℝ (a - c) (b - c)) (ha : a ≠ c) (hb : b ≠ c) :
    EuclideanGeometry.angle a c z = EuclideanGeometry.angle b c z := by
  obtain ⟨k, hk, hkb⟩ := crStill_ray_scale h ha hb
  simp only [EuclideanGeometry.angle, vsub_eq_sub]
  rw [hkb, InnerProductGeometry.angle_smul_left_of_pos _ _ hk]

theorem hxr_angle_right {c a b z : P} (h : SameRay ℝ (a - c) (b - c)) (ha : a ≠ c) (hb : b ≠ c) :
    EuclideanGeometry.angle z c a = EuclideanGeometry.angle z c b := by
  rw [EuclideanGeometry.angle_comm, hxr_angle_left h ha hb, EuclideanGeometry.angle_comm]

theorem hxr_angle_zero {c a b : P} (ha : a ≠ c) (hb : b ≠ c) :
    EuclideanGeometry.angle a c b = 0 ↔ SameRay ℝ (a - c) (b - c) := by
  simp only [EuclideanGeometry.angle, vsub_eq_sub]
  constructor
  · intro h
    obtain ⟨-, r, hr, hrb⟩ := InnerProductGeometry.angle_eq_zero_iff.mp h
    rw [hrb]
    exact SameRay.sameRay_pos_smul_right _ hr
  · intro h
    obtain ⟨k, hk, hkb⟩ := crStill_ray_scale h ha hb
    exact InnerProductGeometry.angle_eq_zero_iff.mpr ⟨sub_ne_zero.mpr ha, k, hk, hkb⟩

theorem hxr_ray_dist {c a b : P} {k : ℝ} (hk : 0 < k) (h : b - c = k • (a - c)) :
    dist b c = k * dist a c := by
  rw [dist_eq_norm, h, norm_smul, Real.norm_of_nonneg hk.le, ← dist_eq_norm]

/-- Two points on one ray at the same distance from `c` are equal. -/
theorem hxr_ray_eq {c a b : P} (h : SameRay ℝ (a - c) (b - c)) (ha : a ≠ c) (hb : b ≠ c)
    (hd : dist a c = dist b c) : a = b := by
  obtain ⟨k, hk, hkb⟩ := crStill_ray_scale h ha hb
  have hdb := hxr_ray_dist hk hkb
  have hpos := dist_pos.mpr ha
  have h1 : (k - 1) * dist a c = 0 := by linarith
  have hk1 : k = 1 := by
    rcases mul_eq_zero.mp h1 with h | h
    · linarith
    · linarith
  rw [hk1, one_smul] at hkb
  exact (sub_left_inj.mp hkb).symm

theorem hxr_seg_sub {a b x y : P} (hx : x ∈ segment ℝ a b) (hy : y ∈ segment ℝ a b) :
    segment ℝ x y ⊆ segment ℝ a b :=
  (convex_segment a b).segment_subset hx hy

/-- If `p` lies between `y` and `e`, and `q` between `p` and `e`, then `p` lies between `y`
and `q`. -/
theorem hxr_seg_mid {y p e q : P} (hp : p ∈ segment ℝ y e) (hq : q ∈ segment ℝ p e) :
    p ∈ segment ℝ y q := by
  rw [mem_segment_iff_wbtw] at *
  exact (Wbtw.trans_left_right hp.symm hq.symm).symm

theorem hxr_seg_anti {y p e : P} (hp : p ∈ segment ℝ y e) (hy : y ∈ segment ℝ p e) : p = y := by
  rw [mem_segment_iff_wbtw] at hp hy
  exact ((wbtw_swap_left_iff ℝ e).mp ⟨hp, hy⟩).symm

theorem hxr_open_lt {c x d p : P} {ρ : ℝ} (hρ : 0 < ρ) (hx : dist x c ≤ ρ) (hd : dist d c ≤ ρ)
    (hxd : x ≠ d) (hp : p ∈ segment ℝ x d) (hpx : p ≠ x) (hpd : p ≠ d) : dist p c < ρ := by
  have h := (strictConvex_closedBall ℝ c ρ).openSegment_subset (Metric.mem_closedBall.mpr hx)
    (Metric.mem_closedBall.mpr hd) hxd (mem_openSegment_of_ne_left_right (Ne.symm hpx)
      (Ne.symm hpd) hp)
  rw [interior_closedBall c hρ.ne'] at h
  exact Metric.mem_ball.mp h

/-- Radial order from disjoint convex paths: if `xi, q ∈ A` and `xj, q' ∈ B` lie on one ray,
`A`, `B` are disjoint and `xi` is closer than `xj`, then `q` is closer than `q'`. -/
theorem hxr_ord_disj {c xi q xj q' : P} {A B : Set P} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hAB : Disjoint A B) (hxi : xi ∈ A) (hq : q ∈ A) (hxj : xj ∈ B) (hq' : q' ∈ B)
    (h1 : SameRay ℝ (xi - c) (q - c)) (h2 : SameRay ℝ (xi - c) (xj - c))
    (h3 : SameRay ℝ (xi - c) (q' - c))
    (hxi0 : xi ≠ c) (hq0 : q ≠ c) (hxj0 : xj ≠ c) (hq'0 : q' ≠ c)
    (hlt : dist xi c < dist xj c) : dist q c < dist q' c := by
  by_contra hle
  push Not at hle
  obtain ⟨k1, hk1, e1⟩ := crStill_ray_scale h1 hxi0 hq0
  obtain ⟨k2, hk2, e2⟩ := crStill_ray_scale h2 hxi0 hxj0
  obtain ⟨k3, hk3, e3⟩ := crStill_ray_scale h3 hxi0 hq'0
  have ha := dist_pos.mpr hxi0
  rw [hxr_ray_dist hk2 e2] at hlt
  rw [hxr_ray_dist hk1 e1, hxr_ray_dist hk3 e3] at hle
  have hk2' : 1 < k2 := by nlinarith
  have hk31 : k3 ≤ k1 := by nlinarith
  rcases le_or_gt k2 k1 with h21 | h21
  · have hk1' : 1 < k1 := by linarith
    have hden : 0 < k1 - 1 := by linarith
    have hs : (k1 - k2) / (k1 - 1) + (k2 - 1) / (k1 - 1) = 1 := by field_simp; ring
    have hmem : ((k1 - k2) / (k1 - 1)) • xi + ((k2 - 1) / (k1 - 1)) • q ∈ A :=
      hA.segment_subset hxi hq ⟨_, _, div_nonneg (by linarith) hden.le,
        div_nonneg (by linarith) hden.le, hs, rfl⟩
    have heq : ((k1 - k2) / (k1 - 1)) • xi + ((k2 - 1) / (k1 - 1)) • q = xj := by
      rw [← sub_eq_zero, show ∀ a b : P, a - b = (a - c) - (b - c) from fun a b => by abel,
        sub_eq_zero]
      rw [hxd_seg_sub (c := c) hs rfl, e1, e2, smul_smul, ← add_smul]
      congr 1
      field_simp
      ring
    rw [heq] at hmem
    exact Set.disjoint_left.mp hAB hmem hxj
  · have hden : 0 < k2 - k3 := by linarith
    have hs : (k1 - k3) / (k2 - k3) + (k2 - k1) / (k2 - k3) = 1 := by field_simp; ring
    have hmem : ((k1 - k3) / (k2 - k3)) • xj + ((k2 - k1) / (k2 - k3)) • q' ∈ B :=
      hB.segment_subset hxj hq' ⟨_, _, div_nonneg (by linarith) hden.le,
        div_nonneg (by linarith) hden.le, hs, rfl⟩
    have heq : ((k1 - k3) / (k2 - k3)) • xj + ((k2 - k1) / (k2 - k3)) • q' = q := by
      rw [← sub_eq_zero, show ∀ a b : P, a - b = (a - c) - (b - c) from fun a b => by abel,
        sub_eq_zero]
      rw [hxd_seg_sub (c := c) hs rfl, e1, e2, e3, smul_smul, smul_smul, ← add_smul]
      congr 1
      field_simp
      ring
    rw [heq] at hmem
    exact Set.disjoint_left.mp hAB hq hmem

/-- The residual path of robot `j` after `t` events stays on the ray of its position. -/
def HXRadial {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t4 t : ℕ) (j : Fin n) : Prop :=
  SameRay ℝ (pcPend r t j - center (cfgAt r t4)) (r.posAt t j - center (cfgAt r t4))

/-- The residual path of robot `j` lies on a Co-radial turn `y → D` by `g / 3` (procedure
Co-radial, p. 36), started on the root of `j` at a time when every robot on its root was at angle
`0` or at least `g` from `y`, and every other robot on the ray of `y` was farther from the centre
by the order of the roots. -/
def HXTurn {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t4 t : ℕ) (j : Fin n) : Prop :=
  ∃ y D : P, ∃ g : ℝ,
    SameRay ℝ (r.posAt t4 j - center (cfgAt r t4)) (y - center (cfgAt r t4)) ∧
    ¬ SameRay ℝ (D - center (cfgAt r t4)) (y - center (cfgAt r t4)) ∧
    (∀ q ∈ segment ℝ y D, q ≠ center (cfgAt r t4)) ∧
    0 < g ∧ g ≤ Real.pi ∧ EuclideanGeometry.angle y (center (cfgAt r t4)) D = g / 3 ∧
    r.posAt t j ∈ segment ℝ y (pcPend r t j) ∧ pcPend r t j ∈ segment ℝ y D ∧
    (∀ k, k ≠ j →
      SameRay ℝ (r.posAt t4 k - center (cfgAt r t4)) (r.posAt t k - center (cfgAt r t4)) →
      EuclideanGeometry.angle y (center (cfgAt r t4)) (r.posAt t k) = 0 ∨
        g ≤ EuclideanGeometry.angle y (center (cfgAt r t4)) (r.posAt t k)) ∧
    (∀ k, k ≠ j →
      SameRay ℝ (r.posAt t4 k - center (cfgAt r t4)) (r.posAt t k - center (cfgAt r t4)) →
      SameRay ℝ (r.posAt t k - center (cfgAt r t4)) (y - center (cfgAt r t4)) →
      dist (r.posAt t4 j) (center (cfgAt r t4)) < dist (r.posAt t4 k) (center (cfgAt r t4)))

/-- A non-radial leg `x → d` of the Half-disk exit (`HalfLateral`, `HalfInner` or `EarlyRadial`):
both ends in `SED/3`, avoiding the centre, and every point past `x` co-radial with no other
robot. -/
def HXLegData (S : Finset P) (x d : P) : Prop :=
  InSED3 S x ∧ InSED3 S d ∧ ¬ SameRay ℝ (d - center S) (x - center S) ∧
    (∀ y ∈ segment ℝ x d, y ≠ center S) ∧
    ∀ y ∈ segment ℝ x d, y ≠ x → ∀ z ∈ S, z ≠ x → ¬ SameRay ℝ (y - center S) (z - center S)

/-- The residual path of robot `j` is the unfinished rest of its non-radial leg of `t4`. -/
def HXLeg {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t4 t : ℕ) (j : Fin n) : Prop :=
  pcPend r t j = pcPend r t4 j ∧ r.posAt t j ∈ segment ℝ (r.posAt t4 j) (pcPend r t4 j) ∧
    HXLegData (cfgAt r t4) (r.posAt t4 j) (pcPend r t4 j)

/-- The path invariant of Lemma 5.3.5 (pp. 59-61) after the Half-disk exit `t4`. -/
structure HXJ {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t4 t : ℕ) : Prop where
  ov : ∀ i j, i ≠ j → ∀ q ∈ segment ℝ (r.posAt t i) (pcPend r t i),
    ∀ q' ∈ segment ℝ (r.posAt t j) (pcPend r t j),
    SameRay ℝ (q - center (cfgAt r t4)) (q' - center (cfgAt r t4)) →
    SameRay ℝ (r.posAt t4 i - center (cfgAt r t4)) (q - center (cfgAt r t4)) ∧
    SameRay ℝ (r.posAt t4 j - center (cfgAt r t4)) (q' - center (cfgAt r t4))
  ord : ∀ i j, i ≠ j → ∀ q ∈ segment ℝ (r.posAt t i) (pcPend r t i),
    ∀ q' ∈ segment ℝ (r.posAt t j) (pcPend r t j),
    SameRay ℝ (q - center (cfgAt r t4)) (q' - center (cfgAt r t4)) →
    dist (r.posAt t4 i) (center (cfgAt r t4)) < dist (r.posAt t4 j) (center (cfgAt r t4)) →
    dist q (center (cfgAt r t4)) < dist q' (center (cfgAt r t4))
  cls : ∀ j, HXRadial r t4 t j ∨ HXTurn r t4 t j ∨ HXLeg r t4 t j

theorem hxj_x0_ne {n : ℕ} {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    {t4 : ℕ} (hc4 : ¬ IsCentral (cfgAt r t4)) (j : Fin n) :
    r.posAt t4 j ≠ center (cfgAt r t4) := by
  intro h
  apply hc4
  unfold IsCentral
  rw [← h]
  exact rif_mem r t4 j

/-- A root point of a residual path: the robot itself is on its root, and the point is on the ray
of its position. -/
theorem hxj_root_pos {n : ℕ} {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    {t4 t : ℕ} (hc4 : ¬ IsCentral (cfgAt r t4)) (hd : HXDInv r t4 t) {j : Fin n}
    (hcl : HXRadial r t4 t j ∨ HXTurn r t4 t j ∨ HXLeg r t4 t j)
    {q : P} (hq : q ∈ segment ℝ (r.posAt t j) (pcPend r t j))
    (hr : SameRay ℝ (r.posAt t4 j - center (cfgAt r t4)) (q - center (cfgAt r t4))) :
    SameRay ℝ (r.posAt t4 j - center (cfgAt r t4)) (r.posAt t j - center (cfgAt r t4)) ∧
      SameRay ℝ (r.posAt t j - center (cfgAt r t4)) (q - center (cfgAt r t4)) := by
  set c := center (cfgAt r t4)
  have hx0 : r.posAt t4 j - c ≠ 0 := sub_ne_zero.mpr (hxj_x0_ne hc4 j)
  have hqc : q - c ≠ 0 := sub_ne_zero.mpr (hd.away j q hq)
  rcases hcl with hrad | ⟨y, D, g, hy, hns, haw, -, -, -, hpos, hpend, -, -⟩ |
      ⟨hpe, hpos, -, -, hns, haw, -⟩
  · have h1 := hxr_seg_ray hrad hq
    exact ⟨hr.trans h1.symm fun h => absurd h hqc, h1⟩
  · have hqyD : q ∈ segment ℝ y D :=
      hxr_seg_sub (hxr_seg_sub (left_mem_segment ℝ y D) hpend hpos) hpend hq
    have hyq : SameRay ℝ (y - c) (q - c) := hy.symm.trans hr fun h => absurd h hx0
    have hqy := hxr_seg_root hns haw hqyD hyq
    subst hqy
    have := hxr_seg_anti hpos hq
    rw [this]
    exact ⟨hy, SameRay.refl _⟩
  · rw [hpe] at hq
    have hq0 : q ∈ segment ℝ (r.posAt t4 j) (pcPend r t4 j) :=
      hxr_seg_sub hpos (right_mem_segment ℝ _ _) hq
    have hqx := hxr_seg_root hns haw hq0 hr
    subst hqx
    have := hxr_seg_anti hpos hq
    rw [this]
    exact ⟨SameRay.refl _, SameRay.refl _⟩

/-- The ray facts from the path invariant. -/
theorem hxj_ray {n : ℕ} {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    {t4 t : ℕ} (hc4 : ¬ IsCentral (cfgAt r t4)) (hd : HXDInv r t4 t) (hj : HXJ r t4 t) :
    HXRayInv r t4 t := by
  set c := center (cfgAt r t4)
  refine ⟨fun i j hij h => (hj.ov i j hij _ (left_mem_segment ℝ _ _) _
    (left_mem_segment ℝ _ _) h).1, ?_⟩
  intro i q hq hqn q' hq' hq'r
  obtain ⟨h1, h2⟩ := hxj_root_pos hc4 hd (hj.cls i) hq' hq'r
  rcases hj.cls i with hrad | ⟨y, D, g, hy, hns, haw, -, -, -, hpos, hpend, -, -⟩ |
      ⟨hpe, hpos, -, -, hns, haw, -⟩
  · exfalso
    apply hqn
    have hpc : r.posAt t i - c ≠ 0 := sub_ne_zero.mpr (hd.away i _ (left_mem_segment ℝ _ _))
    exact h1.trans (hxr_seg_ray hrad hq) fun h => absurd h hpc
  · have hqyD : q' ∈ segment ℝ y D :=
      hxr_seg_sub (hxr_seg_sub (left_mem_segment ℝ y D) hpend hpos) hpend hq'
    have hx0 : r.posAt t4 i - c ≠ 0 := sub_ne_zero.mpr (hxj_x0_ne hc4 i)
    have hqy := hxr_seg_root hns haw hqyD (hy.symm.trans hq'r fun h => absurd h hx0)
    subst hqy
    exact (hxr_seg_anti hpos hq').symm
  · rw [hpe] at hq'
    have hq0 : q' ∈ segment ℝ (r.posAt t4 i) (pcPend r t4 i) :=
      hxr_seg_sub hpos (right_mem_segment ℝ _ _) hq'
    have hqx := hxr_seg_root hns haw hq0 hq'r
    subst hqx
    exact (hxr_seg_anti hpos hq').symm

/-- The class of every path at the exit `t4`: radial, or a non-radial leg of the exit. -/
theorem hxj_cls_base {n : ℕ} {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    {t4 : ℕ} (hx : HalfExitAt r t4) (hR : 0 < radius (cfgAt r t4)) (hd : HXDInv r t4 t4)
    (j : Fin n) : HXRadial r t4 t4 j ∨ HXLeg r t4 t4 j := by
  set S := cfgAt r t4 with hS
  set c := center S with hc
  by_cases hrad : HXRadial r t4 t4 j
  · exact Or.inl hrad
  right
  have haw : ∀ y ∈ segment ℝ (r.posAt t4 j) (pcPend r t4 j), y ≠ c := fun y hy => hd.away j y hy
  refine ⟨rfl, left_mem_segment ℝ _ _, ?_⟩
  rcases hx.2.2.1 j with hfz | her | ⟨hli, -⟩ | hrf
  · exfalso
    apply hrad
    show SameRay ℝ (pcPend r t4 j - c) (r.posAt t4 j - c)
    rw [hfz]
  · have her' := her
    obtain ⟨-, hint, q, hq3, hdq, -⟩ := her
    have hx3 : InSED3 S (r.posAt t4 j) := le_of_lt hint
    exact ⟨hx3, rif_seg_le hx3 (le_of_eq hq3) hdq, hrad, haw,
      hx_er_free her' (rif_mem r t4 j) hx.1 hx.2.1 hR⟩
  · rcases hli with ⟨hx3, ⟨q, hq3, hdq, -⟩, -, hfree⟩ | ⟨hx3, hd3, -, hfree⟩
    · exact ⟨hx3, rif_seg_le hx3 (le_of_eq hq3) hdq, hrad, haw, hfree⟩
    · exact ⟨hx3, hd3, hrad, haw, hfree⟩
  · exfalso
    apply hrad
    obtain ⟨e, -, -, -, hxe, hdm⟩ := hrf
    have haf : antiFoot S e - c = (radius S / 3 / dist e c) • (e - c) := by
      simp only [antiFoot, hc, add_sub_cancel_left]
    have hk : 0 ≤ radius S / 3 / dist e c := div_nonneg (by linarith) dist_nonneg
    have h1 : SameRay ℝ (antiFoot S e - c) (r.posAt t4 j - c) := by
      rw [haf]
      exact hxe.symm.nonneg_smul_left hk
    exact (hxr_seg_ray h1 hdm).symm

/-- The path invariant at the exit `t4`. -/
theorem hxj_base {n : ℕ} {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    (hI : ∀ t, Function.Injective (r.posAt t)) {t4 : ℕ} (hx : HalfExitAt r t4)
    (hR : 0 < radius (cfgAt r t4)) (hd : HXDInv r t4 t4) : HXJ r t4 t4 := by
  set S := cfgAt r t4 with hS
  set c := center S with hc
  have hcl := hxj_cls_base hx hR hd
  have hqc : ∀ j, ∀ q ∈ segment ℝ (r.posAt t4 j) (pcPend r t4 j), q - c ≠ 0 :=
    fun j q hq => sub_ne_zero.mpr (hd.away j q hq)
  have hLR : ∀ i j, i ≠ j → HXLeg r t4 t4 i → HXRadial r t4 t4 j →
      ∀ q ∈ segment ℝ (r.posAt t4 i) (pcPend r t4 i),
      ∀ q' ∈ segment ℝ (r.posAt t4 j) (pcPend r t4 j),
      SameRay ℝ (q - c) (q' - c) →
      SameRay ℝ (r.posAt t4 i - c) (q - c) ∧ SameRay ℝ (r.posAt t4 j - c) (q' - c) := by
    intro i j hij hli hrj q hq q' hq' h
    have hj' := hxr_seg_ray hrj hq'
    refine ⟨?_, hj'⟩
    by_cases hqx : q = r.posAt t4 i
    · rw [hqx]
    · exfalso
      obtain ⟨-, -, -, -, -, -, hfree⟩ := hli
      exact hfree q hq hqx (r.posAt t4 j) (rif_mem r t4 j) (fun h => hij (hI t4 h).symm)
        (h.trans hj'.symm fun h => absurd h (hqc j q' hq'))
  have hov : ∀ i j, i ≠ j → ∀ q ∈ segment ℝ (r.posAt t4 i) (pcPend r t4 i),
      ∀ q' ∈ segment ℝ (r.posAt t4 j) (pcPend r t4 j),
      SameRay ℝ (q - c) (q' - c) →
      SameRay ℝ (r.posAt t4 i - c) (q - c) ∧ SameRay ℝ (r.posAt t4 j - c) (q' - c) := by
    intro i j hij q hq q' hq' h
    rcases hcl i with hri | hli <;> rcases hcl j with hrj | hlj
    · exact ⟨hxr_seg_ray hri hq, hxr_seg_ray hrj hq'⟩
    · exact (hLR j i hij.symm hlj hri q' hq' q hq h.symm).symm
    · exact hLR i j hij hli hrj q hq q' hq' h
    · exact absurd h (hx.2.2.2.2.1 i j hij hli.2.2.2.2.1 hlj.2.2.2.2.1 q hq q' hq')
  refine ⟨hov, ?_, fun j => (hcl j).elim Or.inl fun h => Or.inr (Or.inr h)⟩
  intro i j hij q hq q' hq' h hlt
  obtain ⟨hiq, hjq'⟩ := hov i j hij q hq q' hq' h
  have h3 : SameRay ℝ (r.posAt t4 i - c) (q' - c) := hiq.trans h fun h0 => absurd h0 (hqc i q hq)
  exact hxr_ord_disj (convex_segment _ _) (convex_segment _ _) (hx.2.2.2.2.2.2.1 i j hij)
    (left_mem_segment ℝ _ _) hq (left_mem_segment ℝ _ _) hq' hiq
    (h3.trans hjq'.symm fun h0 => absurd h0 (hqc j q' hq')) h3
    (hxj_x0_ne hx.1 i) (hd.away i q hq) (hxj_x0_ne hx.1 j) (hd.away j q' hq') hlt

/-- One robot whose pending end is kept and whose position advances on its path keeps its class,
provided every robot advances on its path. -/
theorem hxj_cls_shrink {n : ℕ} {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    {t4 t : ℕ} (hc4 : ¬ IsCentral (cfgAt r t4)) (hd : HXDInv r t4 t) (hd' : HXDInv r t4 (t + 1))
    (hj : HXJ r t4 t)
    (hpos : ∀ k, r.posAt (t + 1) k ∈ segment ℝ (r.posAt t k) (pcPend r t k))
    {j : Fin n} (hpe : pcPend r (t + 1) j = pcPend r t j) :
    HXRadial r t4 (t + 1) j ∨ HXTurn r t4 (t + 1) j ∨ HXLeg r t4 (t + 1) j := by
  set c := center (cfgAt r t4) with hc
  have hpc : ∀ k, r.posAt t k - c ≠ 0 :=
    fun k => sub_ne_zero.mpr (hd.away k _ (left_mem_segment ℝ _ _))
  have hpc' : ∀ k, r.posAt (t + 1) k - c ≠ 0 :=
    fun k => sub_ne_zero.mpr (hd'.away k _ (left_mem_segment ℝ _ _))
  have hmono : ∀ k, SameRay ℝ (r.posAt t4 k - c) (r.posAt (t + 1) k - c) →
      SameRay ℝ (r.posAt t4 k - c) (r.posAt t k - c) ∧
        SameRay ℝ (r.posAt t k - c) (r.posAt (t + 1) k - c) :=
    fun k h => hxj_root_pos hc4 hd (hj.cls k) (hpos k) h
  rcases hj.cls j with hrad | ⟨y, D, g, hy, hns, haw, hg, hgπ, hang, hposj, hpend, hA, hO⟩ |
      ⟨hpe4, hposj, hleg⟩
  · left
    have hrad' : SameRay ℝ (pcPend r t j - c) (r.posAt t j - c) := hrad
    show SameRay ℝ (pcPend r (t + 1) j - c) (r.posAt (t + 1) j - c)
    rw [hpe]
    exact hrad'.trans (hxr_seg_ray hrad' (hpos j)) fun h => absurd h (hpc j)
  · right; left
    refine ⟨y, D, g, hy, hns, haw, hg, hgπ, hang, ?_, by rw [hpe]; exact hpend, ?_, ?_⟩
    · rw [hpe]
      exact hxr_seg_sub hposj (right_mem_segment ℝ _ _) (hpos j)
    · intro k hkj hk
      obtain ⟨h1, h2⟩ := hmono k hk
      rw [← hxr_angle_right h2 (sub_ne_zero.mp (hpc k)) (sub_ne_zero.mp (hpc' k))]
      exact hA k hkj h1
    · intro k hkj hk hky
      obtain ⟨h1, h2⟩ := hmono k hk
      exact hO k hkj h1 (h2.trans hky fun h => absurd h (hpc' k))
  · right; right
    refine ⟨hpe.trans hpe4, ?_, hleg⟩
    have := hpos j
    rw [hpe4] at this
    exact hxr_seg_sub hposj (right_mem_segment ℝ _ _) this

/-- Every robot keeps its pending end and advances on its path: the invariant is kept. -/
theorem hxj_shrink_all {n : ℕ} {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)}
    {t4 t : ℕ} (hc4 : ¬ IsCentral (cfgAt r t4)) (hd : HXDInv r t4 t) (hd' : HXDInv r t4 (t + 1))
    (hj : HXJ r t4 t)
    (hsh : ∀ k, pcPend r (t + 1) k = pcPend r t k ∧
      r.posAt (t + 1) k ∈ segment ℝ (r.posAt t k) (pcPend r t k)) :
    HXJ r t4 (t + 1) := by
  have hsub : ∀ k, segment ℝ (r.posAt (t + 1) k) (pcPend r (t + 1) k) ⊆
      segment ℝ (r.posAt t k) (pcPend r t k) := fun k => by
    rw [(hsh k).1]
    exact hxr_seg_sub (hsh k).2 (right_mem_segment ℝ _ _)
  exact ⟨fun i j hij q hq q' hq' h => hj.ov i j hij q (hsub i hq) q' (hsub j hq') h,
    fun i j hij q hq q' hq' h => hj.ord i j hij q (hsub i hq) q' (hsub j hq') h,
    fun j => hxj_cls_shrink hc4 hd hd' hj (fun k => (hsh k).2) (hsh j).1⟩

/-- One robot `i` starts a new path, every other robot keeps its pending end and advances: the
invariant is kept if the new path meets the old paths of the others as the invariant asks. -/
theorem hxj_assemble {n : ℕ} {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)}
    {t4 t : ℕ} (hc4 : ¬ IsCentral (cfgAt r t4)) (hd : HXDInv r t4 t) (hd' : HXDInv r t4 (t + 1))
    (hj : HXJ r t4 t) {i : Fin n}
    (hoth : ∀ k, k ≠ i → pcPend r (t + 1) k = pcPend r t k ∧
      r.posAt (t + 1) k ∈ segment ℝ (r.posAt t k) (pcPend r t k))
    (hposi : r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) (pcPend r t i))
    (hpair : ∀ k, k ≠ i → ∀ q ∈ segment ℝ (r.posAt (t + 1) i) (pcPend r (t + 1) i),
      ∀ q' ∈ segment ℝ (r.posAt t k) (pcPend r t k),
      SameRay ℝ (q - center (cfgAt r t4)) (q' - center (cfgAt r t4)) →
      (SameRay ℝ (r.posAt t4 i - center (cfgAt r t4)) (q - center (cfgAt r t4)) ∧
        SameRay ℝ (r.posAt t4 k - center (cfgAt r t4)) (q' - center (cfgAt r t4))) ∧
      (dist (r.posAt t4 i) (center (cfgAt r t4)) < dist (r.posAt t4 k) (center (cfgAt r t4)) →
        dist q (center (cfgAt r t4)) < dist q' (center (cfgAt r t4))) ∧
      (dist (r.posAt t4 k) (center (cfgAt r t4)) < dist (r.posAt t4 i) (center (cfgAt r t4)) →
        dist q' (center (cfgAt r t4)) < dist q (center (cfgAt r t4))))
    (hcli : HXRadial r t4 (t + 1) i ∨ HXTurn r t4 (t + 1) i ∨ HXLeg r t4 (t + 1) i) :
    HXJ r t4 (t + 1) := by
  have hpos : ∀ k, r.posAt (t + 1) k ∈ segment ℝ (r.posAt t k) (pcPend r t k) := fun k => by
    by_cases hki : k = i
    · subst hki; exact hposi
    · exact (hoth k hki).2
  have hsub : ∀ k, k ≠ i → segment ℝ (r.posAt (t + 1) k) (pcPend r (t + 1) k) ⊆
      segment ℝ (r.posAt t k) (pcPend r t k) := fun k hki => by
    rw [(hoth k hki).1]
    exact hxr_seg_sub (hoth k hki).2 (right_mem_segment ℝ _ _)
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab q hq q' hq' h
    by_cases ha : a = i
    · subst ha
      exact (hpair b (Ne.symm hab) q hq q' (hsub b (Ne.symm hab) hq') h).1
    · by_cases hb : b = i
      · subst hb
        exact (hpair a ha q' hq' q (hsub a ha hq) h.symm).1.symm
      · exact hj.ov a b hab q (hsub a ha hq) q' (hsub b hb hq') h
  · intro a b hab q hq q' hq' h hlt
    by_cases ha : a = i
    · subst ha
      exact (hpair b (Ne.symm hab) q hq q' (hsub b (Ne.symm hab) hq') h).2.1 hlt
    · by_cases hb : b = i
      · subst hb
        exact (hpair a ha q' hq' q (hsub a ha hq) h.symm).2.2 hlt
      · exact hj.ord a b hab q (hsub a ha hq) q' (hsub b hb hq') h hlt
  · intro k
    by_cases hki : k = i
    · subst hki; exact hcli
    · exact hxj_cls_shrink hc4 hd hd' hj hpos (hoth k hki).1

/-- `hx_dest_cases` with the branch of a radial move to `antiFoot`: a robot inside `SED/3`
co-radial with no other robot (branch 1), or a closest co-radial robot outside `SED/3`
(branch 2). -/
theorem hx_dest_cases' {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {S : Finset P} {x D : P}
    (hreg : ¬ IsRegular S) (hpre : ¬ IsPreRegular S)
    (hcentral : ¬ IsCentral S) (hhalf : ¬ IsHalfDisk S) (hco : IsCoRadial S) (hx : x ∈ S)
    (hD : D ∈ genDest W Fs Cr S x) :
    D = x ∨ (D = antiFoot S x ∧ ((¬ IsCoRadialPt S x ∧ InInt3 S x) ∨
        (ClosestCoRadial S x ∧ ¬ InSED3 S x))) ∨
      (ClosestCoRadial S x ∧ InSED3 S x ∧ (∀ y ∈ S, ¬ (¬ IsCoRadialPt S y ∧ InInt3 S y)) ∧
        D ∈ turnPts S x (minGap S / 3)) := by
  have hstep : genStep W Fs Cr S x = coRadialDest S x := by
    simp [genStep, hreg, hpre, hcentral, hhalf, hco]
  rw [genDest, hstep, orStay] at hD
  by_cases hne : (coRadialDest S x).Nonempty
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hne)] at hD
    unfold coRadialDest at hD
    by_cases h1 : ∃ y ∈ S, ¬ IsCoRadialPt S y ∧ InInt3 S y
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hD
      by_cases h1' : ¬ IsCoRadialPt S x ∧ InInt3 S x
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1')] at hD
        exact Or.inr (Or.inl ⟨Set.mem_singleton_iff.mp hD, Or.inl h1'⟩)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1')] at hD
        exact Or.inl (Set.mem_singleton_iff.mp hD)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hD
      by_cases h2 : ∃ y ∈ S, ClosestCoRadial S y ∧ ¬ InSED3 S y
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hD
        by_cases h2' : ClosestCoRadial S x ∧ ¬ InSED3 S x
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h2')] at hD
          exact Or.inr (Or.inl ⟨Set.mem_singleton_iff.mp hD, Or.inr h2'⟩)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2')] at hD
          exact Or.inl (Set.mem_singleton_iff.mp hD)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hD
        by_cases h3 : ClosestCoRadial S x
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)] at hD
          refine Or.inr (Or.inr ⟨h3, ?_, fun y hy hh => h1 ⟨y, hy, hh⟩, hD⟩)
          by_contra hs
          exact h2 ⟨x, hx, h3, hs⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)] at hD
          exact Or.inl (Set.mem_singleton_iff.mp hD)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hD
    exact Or.inl (Set.mem_singleton_iff.mp hD)

/-- Lemma 5.3.5 (pp. 59-61), the angular core: when the robot `i` at `p` makes a Co-radial turn
(closest on its ray, branch 1 inactive, `g = minGap > 0`), every point of every other residual path
is on the ray of `p` or at angle more than `g / 3` from `p`. Radial paths sit on occupied rays;
an earlier turn by `g'/3` keeps more than `g/3` by the triangle inequality; a started leg of `t4`
is inside `SED/3` off every ray and blocks the turn; an unstarted leg is kept wide by `TurnsWide`
(`hx_cone_seg`), or is on the ray of `p` and contradicts `MoversClosest` and the radial order. -/
theorem hxj_wide {n : ℕ} {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    (hI : ∀ t, Function.Injective (r.posAt t)) {t4 t : ℕ} (hx : HalfExitAt r t4)
    (hR : 0 < radius (cfgAt r t4))
    (hcen : center (cfgAt r t) = center (cfgAt r t4))
    (hrad : radius (cfgAt r t) = radius (cfgAt r t4))
    (hd : HXDInv r t4 t) (hj : HXJ r t4 t) {i : Fin n}
    (hcl : ClosestCoRadial (cfgAt r t) (r.posAt t i))
    (hblk : ∀ y ∈ cfgAt r t, ¬ (¬ IsCoRadialPt (cfgAt r t) y ∧ InInt3 (cfgAt r t) y))
    (hg : 0 < minGap (cfgAt r t)) (hgπ : minGap (cfgAt r t) ≤ Real.pi)
    (hgap : ∀ z ∈ cfgAt r t,
      EuclideanGeometry.angle (r.posAt t i) (center (cfgAt r t4)) z = 0 ∨
        minGap (cfgAt r t) ≤ EuclideanGeometry.angle (r.posAt t i) (center (cfgAt r t4)) z)
    (hroot : SameRay ℝ (r.posAt t4 i - center (cfgAt r t4)) (r.posAt t i - center (cfgAt r t4))) :
    ∀ k, k ≠ i → ∀ q' ∈ segment ℝ (r.posAt t k) (pcPend r t k),
      EuclideanGeometry.angle (r.posAt t i) (center (cfgAt r t4)) q' = 0 ∨
        minGap (cfgAt r t) / 3 < EuclideanGeometry.angle (r.posAt t i) (center (cfgAt r t4)) q' := by
  set c := center (cfgAt r t4) with hc
  set g := minGap (cfgAt r t) with hgdef
  set p := r.posAt t i with hp
  have hpc : ∀ k, r.posAt t k ≠ c := fun k => hd.away k _ (left_mem_segment ℝ _ _)
  have hpc0 : ∀ k, r.posAt t k - c ≠ 0 := fun k => sub_ne_zero.mpr (hpc k)
  -- positions on one ray are on their roots
  have hovp : ∀ a b, a ≠ b → SameRay ℝ (r.posAt t a - c) (r.posAt t b - c) →
      SameRay ℝ (r.posAt t4 a - c) (r.posAt t a - c) ∧
        SameRay ℝ (r.posAt t4 b - c) (r.posAt t b - c) := fun a b hab h =>
    hj.ov a b hab _ (left_mem_segment ℝ _ _) _ (left_mem_segment ℝ _ _) h
  -- the turning robot is the closest of its ray
  have hclose : ∀ m, m ≠ i → SameRay ℝ (p - c) (r.posAt t m - c) →
      dist p c < dist (r.posAt t m) c := fun m hmi h => by
    have := hcl.2 (r.posAt t m) (rif_mem r t m)
      ⟨fun h' => hmi (hI t h').symm, by rw [hcen]; exact h⟩
    rwa [hcen] at this
  have hgk : ∀ k, EuclideanGeometry.angle p c (r.posAt t k) = 0 ∨
      g ≤ EuclideanGeometry.angle p c (r.posAt t k) := fun k => hgap _ (rif_mem r t k)
  intro k hki q' hq'
  have hq'c : q' ≠ c := hd.away k q' hq'
  rcases hj.cls k with hrk | ⟨y, D, g', hy, hns, haw, hg', hg'π, hang, hposk, hpend, hA, hO⟩ |
      ⟨hpe4, hposk, hx3, hd3, hns, haw, hfree⟩
  · -- radial path
    have h1 := hxr_seg_ray hrk hq'
    rw [← hxr_angle_right h1 (hpc k) hq'c]
    rcases hgk k with h | h
    · exact Or.inl h
    · right; linarith
  · -- an earlier turn
    have hyc : y ≠ c := haw y (left_mem_segment ℝ y D)
    have hlt : EuclideanGeometry.angle y c D < Real.pi / 2 := by
      rw [hang]; linarith [Real.pi_pos]
    have hq'yD : q' ∈ segment ℝ y D :=
      hxr_seg_sub (hxr_seg_sub (left_mem_segment ℝ y D) hpend hposk) hpend hq'
    have hpyD : r.posAt t k ∈ segment ℝ y D := hxr_seg_sub (left_mem_segment ℝ y D) hpend hposk
    have hq'D := (hxd_turn_seg hyc hq'yD hlt).2
    have hmid : r.posAt t k ∈ segment ℝ y q' := hxr_seg_mid hposk hq'
    have hq'lt : EuclideanGeometry.angle y c q' < Real.pi / 2 := lt_of_le_of_lt hq'D hlt
    have hpq' := (hxd_turn_seg hyc hmid hq'lt).2
    have hpD := (hxd_turn_seg hyc hpyD hlt).2
    by_cases hpk : SameRay ℝ (p - c) (r.posAt t k - c)
    · exfalso
      obtain ⟨-, hk⟩ := hovp i k (Ne.symm hki) hpk
      have hky : r.posAt t k = y :=
        hxr_seg_root hns haw hpyD (hy.symm.trans hk fun h => absurd h
          (sub_ne_zero.mpr (hxj_x0_ne hx.1 k)))
      have h1 := hO i (Ne.symm hki) hroot (by rw [← hky]; exact hpk)
      have h2 := hclose k hki hpk
      have h3 := hj.ord k i hki _ (left_mem_segment ℝ _ _) _ (left_mem_segment ℝ _ _) hpk.symm h1
      linarith
    · have hpa : g ≤ EuclideanGeometry.angle p c (r.posAt t k) := by
        rcases hgk k with h | h
        · exact absurd ((hxr_angle_zero (hpc i) (hpc k)).mp h) hpk
        · exact h
      right
      rcases hA i (Ne.symm hki) hroot with h0 | hA'
      · have hyp : SameRay ℝ (y - c) (p - c) := (hxr_angle_zero hyc (hpc i)).mp h0
        rw [hxr_angle_left hyp.symm (hpc i) hyc]
        rw [hxr_angle_left hyp.symm (hpc i) hyc] at hpa
        linarith
      · have t1 := EuclideanGeometry.angle_le_angle_add_angle c p q' y
        have t2 := EuclideanGeometry.angle_le_angle_add_angle c p y (r.posAt t k)
        rw [EuclideanGeometry.angle_comm p c y] at t1 t2
        rw [EuclideanGeometry.angle_comm q' c y] at t1
        rw [hang] at hq'D hpD
        linarith
  · -- the leg of `t4`
    rw [hpe4] at hq'
    have hx0i : r.posAt t4 i - c ≠ 0 := sub_ne_zero.mpr (hxj_x0_ne hx.1 i)
    have hxd : r.posAt t4 k ≠ pcPend r t4 k := fun h => hns (by rw [h])
    by_cases hpd : r.posAt t k = pcPend r t4 k
    · rw [hpd] at hq'
      have hq'e := rif_seg_self hq'
      rw [hq'e, ← hpd]
      rcases hgk k with h | h
      · exact Or.inl h
      · right; linarith
    by_cases hpx : r.posAt t k = r.posAt t4 k
    · rw [hpx] at hq'
      have hmemx : r.posAt t4 k ∈ cfgAt r t := by rw [← hpx]; exact rif_mem r t k
      by_cases hb : ¬ IsCoRadialPt (cfgAt r t) (r.posAt t4 k) ∧ InInt3 (cfgAt r t) (r.posAt t4 k)
      · exact absurd hb (hblk _ hmemx)
      have hprem : ¬ InInt3 (cfgAt r t4) (r.posAt t4 k) ∨ IsCoRadialPt (cfgAt r t4) (r.posAt t4 k) := by
        rcases not_and_or.mp hb with h | h
        · right
          obtain ⟨w, hw, hne, hsr⟩ := not_not.mp h
          obtain ⟨m, rfl⟩ := rif_cfg r t hw
          have hkm : k ≠ m := fun h' => hne (by rw [← hpx, h'])
          rw [hcen, ← hpx] at hsr
          obtain ⟨-, hm⟩ := hovp k m hkm hsr
          refine ⟨r.posAt t4 m, rif_mem r t4 m, fun h' => hkm (hI t4 h'), ?_⟩
          rw [← hpx]
          exact hsr.trans hm.symm fun h' => absurd h' (hpc0 m)
        · left
          intro h'
          apply h
          show dist _ (center (cfgAt r t)) < radius (cfgAt r t) / 3
          rw [hcen, hrad]
          exact h'
      by_cases hpx' : SameRay ℝ (p - c) (r.posAt t4 k - c)
      · exfalso
        have hcoR4 : IsCoRadialPt (cfgAt r t4) (r.posAt t4 k) :=
          ⟨r.posAt t4 i, rif_mem r t4 i, fun h => hki (hI t4 h),
            hpx'.symm.trans hroot.symm fun h => absurd h (hpc0 i)⟩
        have hMC := hx.2.2.2.2.2.2.2 k (Ne.symm hxd) hcoR4
        have h1 : dist (r.posAt t4 k) c < dist (r.posAt t4 i) c :=
          hMC.2 _ (rif_mem r t4 i) ⟨fun h => hki (hI t4 h),
            hpx'.symm.trans hroot.symm fun h => absurd h (hpc0 i)⟩
        have h2 := hclose k hki (by rw [hpx]; exact hpx')
        have h3 := hj.ord k i hki _ (left_mem_segment ℝ _ _) _ (left_mem_segment ℝ _ _)
          (by rw [hpx]; exact hpx'.symm) h1
        linarith
      · have hz : ¬ SameRay ℝ (r.posAt t4 i - c) (r.posAt t4 k - c) :=
          fun h => hpx' (hroot.symm.trans h fun h' => absurd h' hx0i)
        have hTW := hx.2.2.2.2.2.1 k hprem hns (r.posAt t4 i) (rif_mem r t4 i) hz
        simp only [theta] at hTW
        rw [hxr_angle_right hroot (sub_ne_zero.mp hx0i) (hpc i),
          hxr_angle_right hroot (sub_ne_zero.mp hx0i) (hpc i)] at hTW
        rw [EuclideanGeometry.angle_comm (r.posAt t4 k) c p,
          EuclideanGeometry.angle_comm (pcPend r t4 k) c p] at hTW
        have hpxa : g ≤ EuclideanGeometry.angle p c (r.posAt t4 k) := by
          rcases hgk k with h | h
          · rw [hpx] at h
            exact absurd ((hxr_angle_zero (hpc i) (by rw [← hpx]; exact hpc k)).mp h) hpx'
          · rwa [hpx] at h
        right
        refine hx_cone_seg (hpc i) (by linarith) (by linarith [Real.pi_pos]) (by linarith)
          (by linarith) ?_ q' hq'
        intro q hq
        refine ⟨haw q hq, fun hs => ?_⟩
        by_cases hqx : q = r.posAt t4 k
        · rw [hqx] at hs
          exact hpx' hs.symm
        · exact hfree q hq hqx (r.posAt t4 i) (rif_mem r t4 i) (fun h => hki (hI t4 h).symm)
            (hs.trans hroot.symm fun h => absurd h (hpc0 i))
    · exfalso
      have hlt : dist (r.posAt t k) c < radius (cfgAt r t4) / 3 :=
        hxr_open_lt (by linarith) hx3 hd3 hxd hposk hpx hpd
      have hnco : ¬ IsCoRadialPt (cfgAt r t) (r.posAt t k) := by
        rintro ⟨w, hw, hne, hsr⟩
        obtain ⟨m, rfl⟩ := rif_cfg r t hw
        have hkm : k ≠ m := fun h => hne (by rw [h])
        rw [hcen] at hsr
        obtain ⟨hk, -⟩ := hovp k m hkm hsr
        exact hpx (hxr_seg_root hns haw hposk hk)
      exact hblk _ (rif_mem r t k) ⟨hnco, by
        show dist _ (center (cfgAt r t)) < radius (cfgAt r t) / 3
        rw [hcen, hrad]
        exact hlt⟩

/-- One event of a Co-radial configuration after the exit keeps the path invariant (Lemma 5.3.5,
pp. 59-61). -/
theorem hxj_step {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target)) (hI : ∀ t, Function.Injective (r.posAt t))
    {t4 : ℕ} (hx : HalfExitAt r t4) (hR : 0 < radius (cfgAt r t4)) {t : ℕ}
    (hd : HXDInv r t4 t) (hd' : HXDInv r t4 (t + 1)) (hco : IsCoRadial (cfgAt r t))
    (hj : HXJ r t4 t) : HXJ r t4 (t + 1) := by
  set c := center (cfgAt r t4) with hc
  obtain ⟨hcen, hrad⟩ := hxd_disk hn hd
  obtain ⟨hcent, hhalf, hpre, hreg⟩ := hxd_classes hn hI hd hx.2.1 hco
  have hc4 := hx.1
  have hpc : ∀ k, r.posAt t k ≠ c := fun k => hd.away k _ (left_mem_segment ℝ _ _)
  have hpc0 : ∀ k, r.posAt t k - c ≠ 0 := fun k => sub_ne_zero.mpr (hpc k)
  by_cases hL : ∃ i, r.ev t = .look i ∧ (r.state t).phase i = .idle
  swap
  · refine hxj_shrink_all hc4 hd hd' hj fun k => pc_other r t k fun h => hL ⟨k, h⟩
  obtain ⟨i, hev, hid⟩ := hL
  have hoth : ∀ k, k ≠ i → pcPend r (t + 1) k = pcPend r t k ∧
      r.posAt (t + 1) k ∈ segment ℝ (r.posAt t k) (pcPend r t k) := fun k hki =>
    pc_other r t k fun h => hki (by have h1 := h.1; rw [hev] at h1; cases h1; rfl)
  obtain ⟨hposi, -, D, hD, τ, hpendi⟩ := pc_look hT r t i hid hev
  have hold : pcPend r t i = r.posAt t i := crStill_idle_pend r t i hid
  have hposi' : r.posAt (t + 1) i ∈ segment ℝ (r.posAt t i) (pcPend r t i) := by
    rw [hposi]; exact left_mem_segment ℝ _ _
  have hpos : ∀ k, r.posAt (t + 1) k ∈ segment ℝ (r.posAt t k) (pcPend r t k) := fun k => by
    by_cases hki : k = i
    · subst hki; exact hposi'
    · exact (hoth k hki).2
  set p := r.posAt t i with hp
  have hsD : pcPend r (t + 1) i ∈ segment ℝ p D := by
    rw [hpendi]; exact stopPoint_mem_segment _ _ _ _
  have hNew : segment ℝ (r.posAt (t + 1) i) (pcPend r (t + 1) i) ⊆ segment ℝ p D := by
    rw [hposi]; exact hxr_seg_sub (left_mem_segment ℝ _ _) hsD
  -- positions on one ray are on their roots
  have hovp : ∀ a b, a ≠ b → SameRay ℝ (r.posAt t a - c) (r.posAt t b - c) →
      SameRay ℝ (r.posAt t4 a - c) (r.posAt t a - c) ∧
        SameRay ℝ (r.posAt t4 b - c) (r.posAt t b - c) := fun a b hab h =>
    hj.ov a b hab _ (left_mem_segment ℝ _ _) _ (left_mem_segment ℝ _ _) h
  have hpi : p ∈ segment ℝ (r.posAt t i) (pcPend r t i) := left_mem_segment ℝ _ _
  rcases hx_dest_cases' hreg hpre hcent hhalf hco (rif_mem r t i) hD with hstay | ⟨haf, hbr⟩ |
      ⟨hcl, -, hblk, hDt⟩
  · -- stay
    refine hxj_shrink_all hc4 hd hd' hj fun k => ?_
    by_cases hki : k = i
    · subst hki
      refine ⟨?_, hposi'⟩
      rw [hpendi, hold, hstay, crStill_stop_self]
    · exact hoth k hki
  · -- radial move to `antiFoot`
    have hR3 : antiFoot (cfgAt r t) p = c + (radius (cfgAt r t4) / 3 / dist p c) • (p - c) := by
      rw [antiFoot, hcen, hrad]
    have hrq : ∀ q ∈ segment ℝ (r.posAt (t + 1) i) (pcPend r (t + 1) i),
        ∃ l : ℝ, 0 < l ∧ q - c = l • (p - c) ∧ dist q c ≤ max (dist p c) (radius (cfgAt r t4) / 3) :=
      fun q hq => hxd_radial (hpc i) hR (by rw [← hR3, ← haf]; exact hNew hq)
    have hray : ∀ q ∈ segment ℝ (r.posAt (t + 1) i) (pcPend r (t + 1) i),
        SameRay ℝ (p - c) (q - c) ∧ q - c ≠ 0 := fun q hq => by
      obtain ⟨l, hl, hql, -⟩ := hrq q hq
      rw [hql]
      exact ⟨SameRay.sameRay_pos_smul_right _ hl, smul_ne_zero hl.ne' (hpc0 i)⟩
    refine hxj_assemble hc4 hd hd' hj hoth hposi' ?_ ?_
    · intro k hki q hq q' hq' hs
      obtain ⟨hpq, hq0⟩ := hray q hq
      have hpq' : SameRay ℝ (p - c) (q' - c) := hpq.trans hs fun h => absurd h hq0
      obtain ⟨hi, hk⟩ := hj.ov i k (Ne.symm hki) p hpi q' hq' hpq'
      have hroot : SameRay ℝ (r.posAt t4 i - c) (q - c) := hi.trans hpq fun h => absurd h (hpc0 i)
      obtain ⟨hk1, hk2⟩ := hxj_root_pos hc4 hd (hj.cls k) hq' hk
      have hpk : SameRay ℝ (p - c) (r.posAt t k - c) :=
        hpq'.trans hk2.symm fun h => absurd h (sub_ne_zero.mpr (hd.away k q' hq'))
      refine ⟨⟨hroot, hk⟩, ?_⟩
      rcases hbr with ⟨hnco, -⟩ | ⟨hcl, hout⟩
      · exfalso
        apply hnco
        exact ⟨r.posAt t k, rif_mem r t k, fun h => hki (hI t h).symm, by rw [hcen]; exact hpk⟩
      · have hclose : dist p c < dist (r.posAt t k) c := by
          have := hcl.2 (r.posAt t k) (rif_mem r t k)
            ⟨fun h => hki (hI t h).symm, by rw [hcen]; exact hpk⟩
          rwa [hcen] at this
        have hqp : dist q c ≤ dist p c := by
          obtain ⟨-, -, -, hle⟩ := hrq q hq
          have hout' : radius (cfgAt r t4) / 3 < dist p c := by
            have := not_le.mp hout
            rwa [hcen, hrad] at this
          rwa [max_eq_left hout'.le] at hle
        refine ⟨fun hlt => ?_, fun hlt => ?_⟩
        · have := hj.ord i k (Ne.symm hki) p hpi q' hq' hpq' hlt
          linarith
        · exfalso
          have := hj.ord k i hki _ (left_mem_segment ℝ _ _) p hpi hpk.symm hlt
          linarith
    · left
      obtain ⟨l, hl, hql, -⟩ := hrq _ (right_mem_segment ℝ _ _)
      show SameRay ℝ (pcPend r (t + 1) i - c) (r.posAt (t + 1) i - c)
      rw [hql, hposi]
      exact SameRay.sameRay_nonneg_smul_left _ hl.le
  · -- a Co-radial turn
    set g := minGap (cfgAt r t) with hg
    have hθD : EuclideanGeometry.angle p c D = g / 3 := by
      have := hDt.2
      simp only [theta, hcen] at this
      exact this
    have hgpos : 0 < g := by
      by_contra hle
      apply hhalf
      refine ⟨p - center (cfgAt r t), sub_ne_zero.mpr (by rw [hcen]; exact hpc i),
        fun z hz => ?_⟩
      have hzc : z ≠ c := by
        intro h
        have h' : center (cfgAt r t4) = z := h.symm
        apply hcent; unfold IsCentral; rw [hcen, h']; exact hz
      have h0 : EuclideanGeometry.angle p c z = 0 := by
        by_contra hne
        have hpos := lt_of_le_of_ne (EuclideanGeometry.angle_nonneg _ _ _) (Ne.symm hne)
        have := (hxd_gap (rif_mem r t i) hz (by simp only [theta, hcen]; exact hpos)).1
        exact hle this
      obtain ⟨k, hk, hkz⟩ := crStill_ray_scale ((hxr_angle_zero (hpc i) hzc).mp h0) (hpc i) hzc
      rw [hcen, hkz, rif_cross_smul, hxd_cross_self, mul_zero]
    have hgπ : g ≤ Real.pi := hxd_gap_le_pi _
    have hgap : ∀ z ∈ cfgAt r t, EuclideanGeometry.angle p c z = 0 ∨
        g ≤ EuclideanGeometry.angle p c z := fun z hz => by
      rcases (EuclideanGeometry.angle_nonneg p c z).lt_or_eq with h | h
      · right
        have := (hxd_gap (rif_mem r t i) hz (by simp only [theta, hcen]; exact h)).2
        simpa only [theta, hcen] using this
      · exact Or.inl h.symm
    have hroot : SameRay ℝ (r.posAt t4 i - c) (p - c) := by
      obtain ⟨w, hw, hne, hsr⟩ := hcl.1
      obtain ⟨m, rfl⟩ := rif_cfg r t hw
      rw [hcen] at hsr
      exact (hovp i m (fun h => hne (by rw [h])) hsr).1
    have hlt : EuclideanGeometry.angle p c D < Real.pi / 2 := by
      rw [hθD]; linarith [Real.pi_pos]
    have haw : ∀ q ∈ segment ℝ p D, q ≠ c := fun q hq => by
      have := hxd_turn_away (S := cfgAt r t) (by rw [hcen]; exact hpc i) hDt.2 q hq
      rwa [hcen] at this
    have hDc : D ≠ c := haw D (right_mem_segment ℝ _ _)
    have hns : ¬ SameRay ℝ (D - c) (p - c) := fun h => by
      have := (hxr_angle_zero (hpc i) hDc).mpr h.symm
      rw [hθD] at this
      linarith
    have hwide := hxj_wide hI hx hR hcen hrad hd hj hcl hblk hgpos hgπ hgap hroot
    have hsmall : ∀ q ∈ segment ℝ p D, q ≠ p →
        0 < EuclideanGeometry.angle p c q ∧ EuclideanGeometry.angle p c q ≤ g / 3 := by
      intro q hq hqp
      refine ⟨lt_of_le_of_ne (EuclideanGeometry.angle_nonneg _ _ _) fun h => hqp ?_, ?_⟩
      · exact hxr_seg_root hns haw hq ((hxr_angle_zero (hpc i) (haw q hq)).mp h.symm)
      · rw [← hθD]; exact (hxd_turn_seg (hpc i) hq hlt).2
    refine hxj_assemble hc4 hd hd' hj hoth hposi' ?_ ?_
    · intro k hki q hq q' hq' hs
      by_cases hqp : q = p
      · rw [hqp] at hs ⊢
        exact ⟨hj.ov i k (Ne.symm hki) p hpi q' hq' hs,
          hj.ord i k (Ne.symm hki) p hpi q' hq' hs,
          hj.ord k i hki q' hq' p hpi hs.symm⟩
      · exfalso
        obtain ⟨h1, h2⟩ := hsmall q (hNew hq) hqp
        have heq := hxr_angle_right (z := p) hs (haw q (hNew hq)) (hd.away k q' hq')
        rcases hwide k hki q' hq' with h | h <;> rw [← heq] at h <;> linarith
    · right; left
      refine ⟨p, D, g, hroot, hns, haw, hgpos, hgπ, hθD, ?_, ?_, ?_, ?_⟩
      · rw [hposi]; exact left_mem_segment ℝ _ _
      · exact hsD
      · intro k hki hk
        obtain ⟨h1, h2⟩ := hxj_root_pos hc4 hd (hj.cls k) (hpos k) hk
        rw [← hxr_angle_right h2 (hpc k) (hd'.away k _ (left_mem_segment ℝ _ _))]
        exact hgap _ (rif_mem r t k)
      · intro k hki hk hkp
        obtain ⟨h1, h2⟩ := hxj_root_pos hc4 hd (hj.cls k) (hpos k) hk
        have hkp' : SameRay ℝ (r.posAt t k - c) (p - c) :=
          h2.trans hkp fun h => absurd h (sub_ne_zero.mpr (hd'.away k _ (left_mem_segment ℝ _ _)))
        have hclose : dist p c < dist (r.posAt t k) c := by
          have := hcl.2 (r.posAt t k) (rif_mem r t k)
            ⟨fun h => hki (hI t h).symm, by rw [hcen]; exact hkp'.symm⟩
          rwa [hcen] at this
        by_contra hge
        push Not at hge
        rcases hge.lt_or_eq with hlt' | heq
        · have := hj.ord k i hki _ (left_mem_segment ℝ _ _) p hpi hkp' hlt'
          linarith
        · have hx0 : SameRay ℝ (r.posAt t4 i - c) (r.posAt t4 k - c) :=
            (hroot.trans hkp'.symm fun h => absurd h (sub_ne_zero.mpr (hpc i))).trans h1.symm
              fun h => absurd h (hpc0 k)
          exact hki (hI t4 (hxr_ray_eq hx0 (hxj_x0_ne hc4 i) (hxj_x0_ne hc4 k) heq.symm)).symm

/-- The path invariant holds at every time of a perpetual Co-radial phase after the exit. -/
theorem hxj_all {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) {t4 : ℕ}
    (hx : HalfExitAt r t4) (hco : ∀ t, t4 ≤ t → IsCoRadial (cfgAt r t)) :
    ∀ t, t4 ≤ t → HXJ r t4 t := by
  have hR : 0 < radius (cfgAt r t4) := by
    have hm := rif_mem r t4 ⟨0, by omega⟩
    exact (dist_pos.2 (hxj_x0_ne hx.1 ⟨0, by omega⟩)).trans_le ((isSED_center ⟨_, hm⟩).1 _ hm)
  have hd := hx_hxd_all hn hT r hI hx hco
  have hk : ∀ k, HXJ r t4 (t4 + k) := by
    intro k
    induction k with
    | zero => rw [Nat.add_zero]; exact hxj_base hI hx hR (hd t4 le_rfl)
    | succ k ih =>
      have h1 : t4 ≤ t4 + k := Nat.le_add_right _ _
      have h2 : t4 ≤ t4 + k + 1 := Nat.le_succ_of_le h1
      exact hxj_step hn hT r hI hx hR (t := t4 + k) (hd _ h1) (hd _ h2) (hco _ h1) ih
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact hk k

/-- Lemma 5.3.5 (pp. 59-61) from a non-frozen Half-disk exit time `t4`: if the configuration stays
Co-radial at every time after `t4`, then some later time is frozen, not Central and not Half-disk
(so `co_radial_freezes` applies there). -/
theorem half_exit_coRadial_still {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t4 : ℕ}
    (hx : HalfExitAt r t4) (hco : ∀ t, t4 ≤ t → IsCoRadial (cfgAt r t)) :
    ∃ T, t4 ≤ T ∧ FrozenAt r T ∧ ¬ IsCentral (cfgAt r T) ∧ ¬ IsHalfDisk (cfgAt r T) := by
  refine hx_frozen_of_rays hn hT r hI hF hx hco fun t ht => ?_
  exact hxj_ray hx.1 (hx_hxd_all hn hT r hI hx hco t ht) (hxj_all hn hT r hI hx hco t ht)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
