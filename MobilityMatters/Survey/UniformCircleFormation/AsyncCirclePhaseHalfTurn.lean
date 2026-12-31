module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseRadial
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInv
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfTurnStart
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfTurnLeaves
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

@[expose] public section

/-!
# Uniform circle formation in ASYNC: lateral moves leave Half-disk (Lemma 5.3.6, pp. 62-63)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.6 pp. 61-63. Subtask of hub #1298
(parent piece `half_disk_freezes`, AsyncCirclePhaseHalfExit), within #1230.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6 pp. 62-63, t3 to t4 | `half_lateral_exit` | PROVED (from #4938, #4939, both done) |
| engine: residual legs (`halfPath`, in HalfDefs) satisfy the #1080 path laws | `halfPath_laws` | PROVED |
| Lemma 5.3.6 p. 62, first exit: non-radial legs apart | `halfExit_turnsApart` | PROVED |
| Lemma 5.3.6 p. 62, first exit: the turn from `SEC/3` (or from a co-radial robot) stays wide of the other rays | `halfExit_turnsWide` | PROVED |
| Lemma 5.3.6 p. 62, first exit gives t4 (classification, clean legs when not Co-radial, moving co-radial robots closest on their rays) | `halfExit_at` | PROVED |
| Lemma 5.3.6 pp. 62-63, Half-disk prefix to the first exit | `halfPath_disj_step`, `halfTurn_first_exit` | PROVED |
| Lemma 5.3.6 p. 62, the #1080 invariant at t3 | `halfFilled_inv_start` | PROVED in subtask #4938 (AsyncCirclePhaseHalfTurnStart) |
| Lemma 5.3.6 p. 62, the lateral moves leave Half-disk (fairness) | `half_turn_leaves` | PROVED in subtask #4939 (AsyncCirclePhaseHalfTurnLeaves) |

`TurnsWide` at the exit (repair of 19 Dec 2026 for #4857): the only non-radial leg that starts
outside the open `SED/3` is the waiting `π/3` turn of `CentralHalfWaitingTurn` (class-2 legs start
inside `SED/3`, class-4 and singleton legs are radial), so simultaneous turns from `SEC/3` do not
occur at the first exit. For another robot `z`: on the side of the turn, `z` is the unique robot
there, within `π/3` of the antipode, so `theta x z ≥ 2π/3` and the angle triangle inequality with
`theta x d ≤ π/3` gives the bound; on the closed other side with `theta x z ≤ π/2`, `theta d z ≥
theta x z` (`ht_angle_mono`); with `theta x z > π/2`, the triangle inequality again.

Imports (coordinator ruling for #963 integration, 19 Dec 2026): `AsyncCircleLookCentralHalfInv`
is permitted here for the path invariant and its exit laws; the subtask files `...HalfTurnStart`
and `...HalfTurnLeaves` import `AsyncCirclePhaseHalfDefs` (and `...LookCentralHalfInv`), never
this file, so there is no reverse import. The depth separates constructing the path invariant
(Start), proving eventual departure (Leaves) and consuming the exit (this file).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- The residual legs `halfPath r` satisfy all the `CentralHalfPathLaws` fields for the run `r` and the rules `W`, `Fs`, `Cr`, provided `hT` says that `target` is a `GenSpec` for those rules. Thus each `halfPath r u i` (the segment from `r.posAt u i` to its pending end `pcPend r u i`) contains the current position, is a singleton when robot `i` is idle, is a singleton for every `i` exactly when the run is frozen at `u`, shrinks from `u` to `u + 1` except at a look of an idle robot, and at such a look the next leg lies in the segment from the unchanged position to a destination in `genDest W Fs Cr (cfgAt r u) (r.posAt u i)`; the `moving` and `looked` cases give the segment form from the pending destination. -/
theorem halfPath_laws {n : ℕ} {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target)) :
    CentralHalfPathLaws r W Fs Cr (halfPath r) :=
  hq_path_laws hT r

/-- A pending end on the segment to the point of `SEC/3` on the robot's own ray is radial. -/
theorem halfPath_radial_of_antiFoot {S : Finset P} {x d : P} (hS : 0 ≤ radius S)
    (hd : d ∈ segment ℝ x (antiFoot S x)) :
    SameRay ℝ (d - center S) (x - center S) := by
  obtain ⟨a, b, ha, hb, -, he⟩ := rif_seg_ray (c := center S) (p := x) (q := d)
    (k := radius S / 3 / dist x (center S)) (by simpa [antiFoot] using hd)
  rw [he]
  exact SameRay.sameRay_nonneg_smul_left _ (by positivity)

/-- At the first Half-disk exit of the invariant of #1080, the non-radial legs are angularly
apart (`TurnsApart`): a non-radial leg belongs to a robot co-radial with no other robot
(class 2) or to the unique waiting turn. -/
theorem halfExit_turnsApart {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) {u : ℕ}
    (hI : Function.Injective (r.posAt u)) (hex : CentralHalfExit r (halfPath r) u) :
    TurnsApart r u := by
  obtain ⟨-, -, hR, -, hray, havoid, a, b, s, -, hcls⟩ := hex
  have key : ∀ i, ¬ SameRay ℝ (pcPend r u i - center (cfgAt r u))
      (r.posAt u i - center (cfgAt r u)) →
      ¬ IsCoRadialPt (cfgAt r u) (r.posAt u i) ∨ i = s := by
    intro i hni
    rcases hcls i with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, h⟩
    · have hm : pcPend r u i ∈ halfPath r u i := right_mem_segment ℝ _ _
      rw [h, Set.mem_singleton_iff] at hm
      exact absurd (by rw [hm]) hni
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (halfPath_radial_of_antiFoot hR.le (h (right_mem_segment ℝ _ _))) hni
  intro i j hij hni hnj y hy y' hy' hyy'
  obtain ⟨h1, h2⟩ := hray i j hij y hy y' hy' hyy'
  have hy0 : y - center (cfgAt r u) ≠ 0 := sub_ne_zero.mpr (havoid i y hy)
  have hy'0 : y' - center (cfgAt r u) ≠ 0 := sub_ne_zero.mpr (havoid j y' hy')
  have h3 : SameRay ℝ (y - center (cfgAt r u)) (r.posAt u j - center (cfgAt r u)) :=
    hyy'.trans h2.symm (fun h => absurd h hy'0)
  have hij' : SameRay ℝ (r.posAt u i - center (cfgAt r u)) (r.posAt u j - center (cfgAt r u)) :=
    h1.trans h3 (fun h => absurd h hy0)
  have hne : r.posAt u i ≠ r.posAt u j := fun h => hij (hI h)
  rcases key i hni with hi | rfl
  · exact hi ⟨_, rif_mem r u j, hne, hij'⟩
  · rcases key j hnj with hj | rfl
    · exact hj ⟨_, rif_mem r u i, Ne.symm hne, hij'.symm⟩
    · exact hij rfl

/-- The cross product with a fixed first argument `v` distributes over the affine combination `a • X + b • Y` with `a + b = 1`, relative to the origin `o`: the left side uses the single vector `a • X + b • Y - o`, and the right side is the same combination of the cross products with `X - o` and `Y - o`. -/
theorem ht_cross_mix (v X Y o : P) {a b : ℝ} (hab : a + b = 1) :
    cross v (a • X + b • Y - o) = a * cross v (X - o) + b * cross v (Y - o) := by
  have hb : b = 1 - a := by linarith
  subst hb
  simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Negating the first argument negates the cross product: `cross (-v) p = - cross v p` for all points `v` and `p`. -/
theorem ht_cross_neg (v p : P) : cross (-v) p = - cross v p := by
  simp only [cross, PiLp.neg_apply]; ring

/-- Negating the second argument negates the cross product: `cross v (-p) = - cross v p` for all points `v` and `p`. -/
theorem ht_cross_neg_right (v p : P) : cross v (-p) = - cross v p := by
  simp only [cross, PiLp.neg_apply]; ring

/-- A segment from the open side of the line `v` to its closed other side meets the line. -/
theorem ht_cross_cut {v X Y o : P} (hX : 0 < cross v (X - o)) (hY : cross v (Y - o) ≤ 0) :
    ∃ p ∈ segment ℝ X Y, cross v (p - o) = 0 := by
  have hd : 0 < cross v (X - o) - cross v (Y - o) := by linarith
  have hsum : -cross v (Y - o) / (cross v (X - o) - cross v (Y - o)) +
      cross v (X - o) / (cross v (X - o) - cross v (Y - o)) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hd.ne']; ring
  refine ⟨(-cross v (Y - o) / (cross v (X - o) - cross v (Y - o))) • X +
      (cross v (X - o) / (cross v (X - o) - cross v (Y - o))) • Y,
    ⟨_, _, div_nonneg (by linarith) hd.le, div_nonneg hX.le hd.le, hsum, rfl⟩, ?_⟩
  rw [ht_cross_mix v X Y o hsum]
  ring

/-- Points on one ray from the centre have the same `antiFoot`. -/
theorem ht_antiFoot_eq {S : Finset P} {p e : P} (hp : p ≠ center S) (he : e ≠ center S)
    (h : SameRay ℝ (p - center S) (e - center S)) : antiFoot S p = antiFoot S e := by
  have hn : ‖p - center S‖ • (e - center S) = ‖e - center S‖ • (p - center S) :=
    h.norm_smul_eq
  have hp0 : ‖p - center S‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp)
  have he0 : ‖e - center S‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)
  unfold antiFoot
  rw [dist_eq_norm, dist_eq_norm]
  congr 1
  calc (radius S / 3 / ‖p - center S‖) • (p - center S)
      = (radius S / 3 / (‖p - center S‖ * ‖e - center S‖)) •
          (‖e - center S‖ • (p - center S)) := by
        rw [smul_smul]; congr 1; field_simp
    _ = (radius S / 3 / (‖p - center S‖ * ‖e - center S‖)) •
          (‖p - center S‖ • (e - center S)) := by rw [hn]
    _ = (radius S / 3 / ‖e - center S‖) • (e - center S) := by
        rw [smul_smul]; congr 1; field_simp

/-- `theta` is the unoriented angle at the centre. -/
theorem ht_theta_eq (S : Finset P) (a b : P) :
    theta S a b = InnerProductGeometry.angle (a - center S) (b - center S) := rfl

/-- Triangle inequality for the angle `theta S` at the centre of `SED(S)`: the angular separation of `a` and `c` is at most the sum of the separations of `a` and `b` and of `b` and `c`. -/
theorem ht_theta_tri (S : Finset P) (a b c : P) : theta S a c ≤ theta S a b + theta S b c := by
  rw [ht_theta_eq, ht_theta_eq, ht_theta_eq]
  exact InnerProductGeometry.angle_le_angle_add_angle _ _ _

/-- The angle from the antipode of `x` to `z` complements the angle from `x` to `z`: `theta S (antipode S x) z = Real.pi - theta S x z`, since `antipode S x` is the reflection of `x` across `center S`. -/
theorem ht_theta_antipode (S : Finset P) (x z : P) :
    theta S (antipode S x) z = Real.pi - theta S x z := by
  rw [ht_theta_eq, ht_theta_eq, antipode,
    show center S - (x - center S) - center S = -(x - center S) by abel]
  exact InnerProductGeometry.angle_neg_left _ _

/-- If the direction from `center S` to `z` is not on the same ray as the direction from `center S` to `x` (that is, `¬ SameRay ℝ (z - center S) (x - center S)`), then the angular separation `theta S x z` is strictly positive. -/
theorem ht_theta_pos {S : Finset P} {x z : P}
    (h : ¬ SameRay ℝ (z - center S) (x - center S)) : 0 < theta S x z := by
  rw [ht_theta_eq]
  refine lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) (fun h0 => h ?_)
  obtain ⟨-, l, hl, he⟩ := InnerProductGeometry.angle_eq_zero_iff.mp h0.symm
  rw [he]
  exact SameRay.sameRay_nonneg_smul_left _ hl.le

/-- From a point `X` on the line `w`, a point `D` strictly on one side is at least as far in angle from a
point `Z` on the closed other side as `X` is, when `Z` is within a right angle of `X`. -/
theorem ht_angle_mono {w X D Z : P} (hw : w ≠ 0) (hX : X ≠ 0) (hD : D ≠ 0) (hZ : Z ≠ 0)
    (hwX : cross w X = 0) (hwD : 0 < cross w D) (hwZ : cross w Z ≤ 0) (h1 : 0 ≤ dot X Z) :
    InnerProductGeometry.angle X Z ≤ InnerProductGeometry.angle D Z := by
  have h2 : cross X D * cross X Z ≤ 0 := by
    have hab : cross w D * cross w Z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hwD.le hwZ
    rw [hts_par hw hwX, cross_smul_left, cross_smul_left]
    calc _ = (dot w X / dot w w) ^ 2 * (cross w D * cross w Z) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hab
  have hid : dot X X * dot D Z = dot X D * dot X Z + cross X D * cross X Z := by
    simp only [dot, cross]; ring
  have hle : dot X D ≤ ‖X‖ * ‖D‖ := by rw [← inner_eq_dot]; exact real_inner_le_norm X D
  have hnX : 0 < ‖X‖ := norm_pos_iff.mpr hX
  have hnD : 0 < ‖D‖ := norm_pos_iff.mpr hD
  have hnZ : 0 < ‖Z‖ := norm_pos_iff.mpr hZ
  rw [hts_dot_self] at hid
  have k0 := mul_le_mul_of_nonneg_right hle h1
  have k1 : ‖X‖ * (‖X‖ * dot D Z) ≤ ‖X‖ * (‖D‖ * dot X Z) := by nlinarith
  have k2 := le_of_mul_le_mul_left k1 hnX
  unfold InnerProductGeometry.angle
  rw [inner_eq_dot, inner_eq_dot]
  apply Real.arccos_le_arccos
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right k2 hnZ.le]

/-- Lemma 5.3.6 p. 62 (the first Half-disk exit `t4`): the non-radial legs starting outside the open
`SED/3` stay wide of the other occupied rays (`TurnsWide`). Such a leg is the waiting `π/3` turn
into the side holding one robot, within `π/3` of the antipode. -/
theorem halfExit_turnsWide {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) {u : ℕ}
    (hex : CentralHalfExit r (halfPath r) u) : TurnsWide r u := by
  obtain ⟨-, -, hR, -, -, havoid, a, b, s, -, hcls⟩ := hex
  have hxo : ∀ i, r.posAt u i ≠ center (cfgAt r u) :=
    fun i => havoid i _ (left_mem_segment ℝ _ _)
  intro i hni3 hnrad z hz hnz
  obtain ⟨j, rfl⟩ := rif_cfg r u hz
  have hpm : pcPend r u i ∈ halfPath r u i := right_mem_segment ℝ _ _
  rcases hcls i with h | ⟨hnc, hint, -⟩ | ⟨hsi, hw⟩ | ⟨-, -, -, hsub⟩
  · rw [h, Set.mem_singleton_iff] at hpm
    rw [hpm] at hnrad
    exact absurd SameRay.rfl hnrad
  · rcases hni3 with h | h
    · exact absurd hint h
    · exact absurd h hnc
  · subst hsi
    obtain ⟨hline, -, -, w, hwv, hq, _k, -, huniq, hanti⟩ := hw
    have hdne : pcPend r u i ≠ r.posAt u i := by
      intro h; rw [h] at hnrad; exact hnrad SameRay.rfl
    obtain ⟨hDpos, hxd⟩ := hq _ hpm hdne
    have hw0 : cross w (r.posAt u i - center (cfgAt r u)) = 0 := by
      rcases hwv with rfl | rfl
      · exact hline
      · rw [ht_cross_neg, hline, neg_zero]
    have hwne : w ≠ 0 := by
      rcases hwv with rfl | rfl
      · exact sub_ne_zero.mpr (hxo a)
      · exact neg_ne_zero.mpr (sub_ne_zero.mpr (hxo a))
    have hpos := ht_theta_pos hnz
    have htri := ht_theta_tri (cfgAt r u) (r.posAt u i) (pcPend r u i) (r.posAt u j)
    by_cases hside : 0 < cross w (r.posAt u j - center (cfgAt r u))
    · obtain rfl := huniq j hside
      rw [ht_theta_antipode] at hanti
      linarith [Real.pi_pos]
    · push Not at hside
      by_cases hdot : 0 ≤ dot (r.posAt u i - center (cfgAt r u)) (r.posAt u j - center (cfgAt r u))
      · have hmono := ht_angle_mono hwne (sub_ne_zero.mpr (hxo i))
          (sub_ne_zero.mpr (havoid i _ hpm)) (sub_ne_zero.mpr (hxo j)) hw0 hDpos hside hdot
        rw [← ht_theta_eq, ← ht_theta_eq] at hmono
        linarith
      · have h2 : Real.pi / 2 < theta (cfgAt r u) (r.posAt u i) (r.posAt u j) := by
          rw [ht_theta_eq]
          exact InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle.mp
            (by rw [inner_eq_dot]; linarith)
        linarith
  · exact absurd (halfPath_radial_of_antiFoot hR.le (hsub hpm)) hnrad

/-- Lemma 5.3.6 p. 62 (the first Half-disk exit `t4`): the certified first exit of the #1080
invariant, for the residual legs `halfPath`, gives `HalfExitAt`. Frozen robots stay; inner robots
co-radial with no other robot and the waiting turn give `HalfInner` legs; the radial transfer of the
closest robot of a principal ray gives a `HalfRefill` leg towards the anchor of its ray; when the set
is not Co-radial every robot is frozen or inner, the anchors stay, and the legs are clean. The
disjoint residual legs `hD` are passed through (coordinator ruling of 19 Dec 2026 for #4857). -/
theorem halfExit_at {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) {u : ℕ}
    (hI : Function.Injective (r.posAt u)) (hex : CentralHalfExit r (halfPath r) u)
    (hD : ∀ i j, i ≠ j → Disjoint (halfPath r u i) (halfPath r u j)) :
    HalfExitAt r u := by
  have hTA := halfExit_turnsApart r hI hex
  have hTW := halfExit_turnsWide r hex
  obtain ⟨hH, hC, hR, -, hray, havoid, a, b, s, hab, hcls⟩ := hex
  have hxo : ∀ i, r.posAt u i ≠ center (cfgAt r u) :=
    fun i => havoid i _ (left_mem_segment ℝ _ _)
  have hne : ∀ i j, i ≠ j → r.posAt u i ≠ r.posAt u j := fun i j hij h => hij (hI h)
  have hco : ∀ i j, i ≠ j → ∀ q ∈ halfPath r u i,
      SameRay ℝ (q - center (cfgAt r u)) (r.posAt u j - center (cfgAt r u)) →
      IsCoRadialPt (cfgAt r u) (r.posAt u i) := by
    intro i j hij q hq h
    obtain ⟨h1, -⟩ := hray i j hij q hq _ (left_mem_segment ℝ _ _) h
    have hq0 : q - center (cfgAt r u) ≠ 0 := sub_ne_zero.mpr (havoid i q hq)
    exact ⟨_, rif_mem r u j, hne i j hij, h1.trans h (fun h0 => absurd h0 hq0)⟩
  have hb : r.posAt u b - center (cfgAt r u) = -(r.posAt u a - center (cfgAt r u)) := by
    rw [hab.2.2, neg_neg]
  have h3 : ∀ i, pcPend r u i = r.posAt u i ∨
      EarlyRadial (cfgAt r u) (r.posAt u i) (pcPend r u i) ∨
      ((HalfLateral (cfgAt r u) (r.posAt u i) (pcPend r u i) ∨
          HalfInner (cfgAt r u) (r.posAt u i) (pcPend r u i)) ∧
        (¬ InInt3 (cfgAt r u) (r.posAt u i) → IsCoRadialPt (cfgAt r u) (r.posAt u i))) ∨
      HalfRefill (cfgAt r u) (r.posAt u i) (pcPend r u i) := by
    intro i
    have hpm : pcPend r u i ∈ halfPath r u i := right_mem_segment ℝ _ _
    have hxm : r.posAt u i ∈ halfPath r u i := left_mem_segment ℝ _ _
    rcases hcls i with h | ⟨hnc, hint, hsub⟩ | ⟨hsi, hw⟩ | ⟨hcl, hline, -, hsub⟩
    · left
      rw [h] at hpm
      exact hpm
    · refine Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨hsub hxm, hsub hpm, fun y hy => havoid i y hy, ?_⟩,
        fun h => absurd hint h⟩))
      intro y hy _ z hz hzx hsr
      obtain ⟨j, rfl⟩ := rif_cfg r u hz
      exact hnc (hco i j (fun h => hzx (by rw [h])) y hy hsr)
    · subst hsi
      obtain ⟨hline, hcl, hsub, w, hwv, hq, -⟩ := hw
      have hw0 : cross w (r.posAt u i - center (cfgAt r u)) = 0 := by
        rcases hwv with rfl | rfl
        · exact hline
        · rw [ht_cross_neg, hline, neg_zero]
      refine Or.inr (Or.inr (Or.inl ⟨Or.inr ⟨hsub hxm, hsub hpm,
        fun y hy => havoid i y hy, ?_⟩, fun _ => hcl.1⟩))
      intro y hy hyx z hz hzx hsr
      obtain ⟨j, rfl⟩ := rif_cfg r u hz
      obtain ⟨h1, -⟩ := hray i j (fun h => hzx (by rw [h])) y hy _ (left_mem_segment ℝ _ _) hsr
      obtain ⟨l, -, hl⟩ := h1.exists_nonneg_left (sub_ne_zero.mpr (hxo i))
      have hpos := (hq y hy hyx).1
      rw [← hl, rif_cross_smul, hw0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    · right; right; right
      have hv0 : r.posAt u a - center (cfgAt r u) ≠ 0 := sub_ne_zero.mpr (hxo a)
      have hsame : ∀ e, OnSEC (cfgAt r u) (r.posAt u e) →
          SameRay ℝ (r.posAt u i - center (cfgAt r u)) (r.posAt u e - center (cfgAt r u)) →
          HalfRefill (cfgAt r u) (r.posAt u i) (pcPend r u i) := by
        intro e hse hsr
        refine ⟨_, rif_mem r u e, ?_, hse, hsr, ?_⟩
        · intro hei
          obtain ⟨y, hy, hcw⟩ := hcl.1
          have h1 := hcl.2 y hy hcw
          have h2 := (isSED_center ⟨_, hy⟩).1 y hy
          unfold OnSEC at hse
          rw [hei] at hse
          linarith
        · rw [← ht_antiFoot_eq (hxo i) (hxo e) hsr]
          exact hsub hpm
      by_cases ha : SameRay ℝ (r.posAt u i - center (cfgAt r u))
          (r.posAt u a - center (cfgAt r u))
      · exact hsame a hab.1 ha
      · obtain ⟨c, hc, hc'⟩ := c5s_opp hv0 (by simp only [cross]; ring) hline hv0
          (sub_ne_zero.mpr (hxo i)) ha
        apply hsame b hab.2.1
        rw [hb, hc']
        exact SameRay.sameRay_nonneg_smul_right _ hc.le
  have h4 : ¬ IsCoRadial (cfgAt r u) →
      LegsClean (center (cfgAt r u)) (r.posAt u) (pcPend r u) := by
    intro hnco y hy
    have hy' : ∀ i, y i ∈ halfPath r u i := hy
    have hcr : ∀ i j, i ≠ j → ∀ q ∈ halfPath r u i,
        ¬ SameRay ℝ (q - center (cfgAt r u)) (r.posAt u j - center (cfgAt r u)) :=
      fun i j hij q hq h => hnco ⟨_, rif_mem r u i, hco i j hij q hq h⟩
    refine ⟨fun i => havoid i _ (hy' i), fun i j hij hsr => ?_, ?_⟩
    · obtain ⟨-, h2⟩ := hray i j hij _ (hy' i) _ (hy' j) hsr
      have hj0 : y j - center (cfgAt r u) ≠ 0 := sub_ne_zero.mpr (havoid j _ (hy' j))
      exact hcr i j hij _ (hy' i) (hsr.trans h2.symm (fun h => absurd h hj0))
    · rintro ⟨v, hv, hle⟩
      have hfix : ∀ e, OnSEC (cfgAt r u) (r.posAt u e) → y e = r.posAt u e := by
        intro e he
        rcases hcls e with h | ⟨-, hint, -⟩ | ⟨-, hw⟩ | ⟨hcl, -⟩
        · have hm := hy' e
          rw [h] at hm
          exact hm
        · unfold InInt3 at hint
          unfold OnSEC at he
          linarith
        · exact absurd ⟨_, rif_mem r u s, hw.2.1.1⟩ hnco
        · exact absurd ⟨_, rif_mem r u e, hcl.1⟩ hnco
      have hva : cross v (r.posAt u a - center (cfgAt r u)) = 0 := by
        have h1 := hle a
        have h2 := hle b
        rw [hfix a hab.1] at h1
        rw [hfix b hab.2.1, hb, ht_cross_neg_right] at h2
        linarith
      obtain ⟨i, hi⟩ : ∃ i, 0 < cross v (r.posAt u i - center (cfgAt r u)) := by
        by_contra hno
        push Not at hno
        exact hH ⟨v, hv, fun z hz => by obtain ⟨i, rfl⟩ := rif_cfg r u hz; exact hno i⟩
      obtain ⟨p, hps, hp0⟩ := ht_cross_cut hi (hle i)
      have hp : p ∈ halfPath r u i :=
        (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) (hy' i) hps
      have hpo : p - center (cfgAt r u) ≠ 0 := sub_ne_zero.mpr (havoid i p hp)
      have hia : i ≠ a := fun h => by rw [h] at hi; linarith
      have hib : i ≠ b := fun h => by rw [h, hb, ht_cross_neg_right] at hi; linarith
      by_cases hs : SameRay ℝ (p - center (cfgAt r u)) (r.posAt u a - center (cfgAt r u))
      · exact hcr i a hia p hp hs
      · obtain ⟨c, hc, hc'⟩ := c5s_opp hv hva hp0 (sub_ne_zero.mpr (hxo a)) hpo hs
        apply hcr i b hib p hp
        rw [hb, hc']
        exact SameRay.sameRay_nonneg_smul_right _ hc.le
  have hM : MoversClosest r u := by
    intro i hne hcoi
    rcases hcls i with h | ⟨hnc, -⟩ | ⟨hsi, hw⟩ | ⟨hcl, -⟩
    · have hpm : pcPend r u i ∈ halfPath r u i := right_mem_segment ℝ _ _
      rw [h, Set.mem_singleton_iff] at hpm
      exact absurd hpm hne
    · exact absurd hcoi hnc
    · subst hsi
      exact hw.2.1
    · exact hcl
  exact ⟨hC, hH, h3, h4, hTA, hTW, hD, hM⟩

/-- One event keeps the residual legs pairwise disjoint inside the Half-disk prefix: the fresh leg
is safe (`centralHalf_inv_safe`), the other legs shrink (`pc_other`). -/
theorem halfPath_disj_step {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target)) {start s : ℕ}
    (hinv : CentralHalfInv r (halfPath r) start s)
    (hD : ∀ i j, i ≠ j → Disjoint (halfPath r s i) (halfPath r s j)) :
    ∀ i j, i ≠ j → Disjoint (halfPath r (s + 1) i) (halfPath r (s + 1) j) :=
  hq_disj_step hn hT r hinv hD

/-- Lemma 5.3.6 pp. 62-63, from `t3` to the first exit `t4`: if the #1080 invariant holds at `t3`
for the residual legs, with disjoint legs, and the run leaves Half-disk, the first exit is a time
`t4` with `HalfExitAt`. -/
theorem halfTurn_first_exit {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) {t3 : ℕ}
    (hinv : CentralHalfInv r (halfPath r) t3 t3)
    (hD : ∀ i j, i ≠ j → Disjoint (halfPath r t3 i) (halfPath r t3 j))
    (hleave : ∃ t, t3 ≤ t ∧ ¬ IsHalfDisk (cfgAt r t)) :
    ∃ t4, t3 ≤ t4 ∧ HalfExitAt r t4 := by
  classical
  have laws := halfPath_laws hT r
  have hex : ∃ k, ¬ IsHalfDisk (cfgAt r (t3 + k)) := by
    obtain ⟨t, ht, h⟩ := hleave
    exact ⟨t - t3, by rwa [Nat.add_sub_cancel' ht]⟩
  have hspec := Nat.find_spec hex
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := by
    apply Nat.exists_eq_succ_of_ne_zero
    intro h0
    rw [h0, Nat.add_zero] at hspec
    exact hspec hinv.2.1
  have hpre : ∀ j, j ≤ k → CentralHalfInv r (halfPath r) t3 (t3 + j) ∧
      ∀ i i', i ≠ i' → Disjoint (halfPath r (t3 + j) i) (halfPath r (t3 + j) i') := by
    intro j
    induction j with
    | zero => intro _; exact ⟨hinv, hD⟩
    | succ j ih =>
      intro hj
      rw [← Nat.add_assoc]
      obtain ⟨hI1, hD1⟩ := ih (by omega)
      have hD2 := halfPath_disj_step hn hT r hI1 hD1
      have hhalf : IsHalfDisk (cfgAt r (t3 + j + 1)) := by
        have hm := Nat.find_min hex (show j + 1 < Nat.find hex by omega)
        rw [← Nat.add_assoc] at hm
        exact not_not.mp hm
      refine ⟨centralHalf_inv_step hn r (halfPath r) laws t3 (t3 + j) ?_ hI1 hhalf, hD2⟩
      intro u hu1 hu2
      rcases Nat.eq_or_lt_of_le hu1 with rfl | h
      · exact hD1
      · obtain rfl : u = t3 + j + 1 := by omega
        exact hD2
  obtain ⟨hIk, hDk⟩ := hpre k le_rfl
  have hDk1 := halfPath_disj_step hn hT r hIk hDk
  have hout : ¬ IsHalfDisk (cfgAt r (t3 + k + 1)) := by
    rw [hk, ← Nat.add_assoc] at hspec
    exact hspec
  have hexit := centralHalf_inv_exit hn r (halfPath r) laws t3 (t3 + k) (by
    intro u hu1 hu2
    rcases Nat.eq_or_lt_of_le hu1 with rfl | h
    · exact hDk
    · obtain rfl : u = t3 + k + 1 := by omega
      exact hDk1) hIk hout
  exact ⟨t3 + k + 1, by omega, halfExit_at r (hI _) hexit hDk1⟩

/-- Lemma 5.3.6 from `t3` to `t4` (pp. 62-63, "At some point, say at time t3 ..."): the robots
closest to the centre on the principal rays move laterally (`turnPts`, angle pi/3) into an empty
half-plane, refilling the rays if needed, until the configuration stops being Half-disk. -/
theorem half_lateral_exit {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t3 : ℕ}
    (hfill : HalfFilledAt r t3) :
    (∃ t, t3 ≤ t ∧ FrozenAt r t ∧
      (IsRegular (cfgAt r t) ∨ IsPreRegular (cfgAt r t) ∨
        IsValid (cfgAt r t) ∨ IsInvalid (cfgAt r t))) ∨
    ∃ t4, t3 ≤ t4 ∧ HalfExitAt r t4 := by
  obtain ⟨hinv, hD⟩ := halfFilled_inv_start hn r (hI t3) hfill
  exact Or.inr (halfTurn_first_exit hn hT r hI hinv hD (half_turn_leaves hn hR hC hT r hI hF hfill))

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
