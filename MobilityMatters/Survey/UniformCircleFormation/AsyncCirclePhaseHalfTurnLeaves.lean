module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FtZeroOf
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseRadial
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseHalfTurnQuiet
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleRegularDisk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularSED3

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the lateral moves leave Half-disk (Lemma 5.3.6, p. 62)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.6 p. 62. Subtask (D) of hub #1651
(`half_lateral_exit`).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6 p. 62, "move laterally": the run leaves Half-disk | `half_turn_leaves` | PROVED (with `half_turn_quiet`, subtask #4944) |
| procedure Half-disk p. 36: some robot of a non-Central Half-disk set is commanded to move | `htl_static`, `htl_dest_nonempty`, `htl_dest_ne` | PROVED |
| §4.1: a set with a point in `SED/3` is not Regular | `htl_not_regular` | PROVED |
| procedure Half-disk p. 36: the turn by `π/3` to the left of a principal ray | `htl_turn` | PROVED |
| helpers: antipodal `SEC` points on a principal line (application of `chg_antipodal`) | `htl_antipodal`, `htl_dot_smul` | PROVED |

**Proof.** Suppose the run stays Half-disk from `t3`. By `half_turn_quiet` (#4944, the progress
argument of p. 62) there is a time `T` after which the set is not Central, has a robot in `SED/3`,
and every *Look* of a waiting robot commands staying. After every robot has looked once past `T`
the configuration is constant (as in `cautious_move_completes`). That frozen set is a non-Central
Half-disk set of `n ≥ 5` robots with a robot in `SED/3`, so it is neither Regular nor Pre-regular
and procedure Half-disk gives some robot a destination other than its position (`htl_static`).
Its next *Look* (fairness) then ends a non-rigid move (`delta = 1`) away from its position: a
contradiction.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- A closed half-plane through the centre containing the points of `SEC` has such points at both
ends of its boundary line (application of `chg_antipodal`, AsyncCircleLookCentralHalfGeometry). -/
theorem htl_antipodal {S : Finset P} (hS : S.Nonempty) (hr : 0 < radius S) {w : P} (hw : w ≠ 0)
    (hE : ∀ e ∈ S, OnSEC S e → cross w (e - center S) ≤ 0) {s : ℝ} (hs : s ≠ 0) :
    ∃ e ∈ S, OnSEC S e ∧ cross w (e - center S) = 0 ∧ 0 < s * dot w (e - center S) :=
  chg_antipodal hS hr hw hE hs


theorem htl_dot_smul (v w : P) (l : ℝ) : dot v (l • w) = l * dot v w := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul]; ring

/-- A Regular set lies on its `SEC` (§4.1), so a set with a point in `SED/3` is not Regular. -/
theorem htl_not_regular {S : Finset P} (h2 : 2 ≤ S.card) (hR : 0 < radius S)
    {k : P} (hkS : k ∈ S) (hk : InSED3 S k) : ¬ IsRegular S := by
  rintro ⟨o, ρ, φ, hρ, hpoly⟩
  have hc := acc_poly_center o hρ φ h2
  rw [← hpoly] at hc
  have hk' : k ∈ (Finset.range S.card).image (polyVertex o ρ φ S.card) := by
    rw [← hpoly]; exact hkS
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk'
  have hd : dist (polyVertex o ρ φ S.card j) (center S) = radius S := by
    rw [hc.1, hc.2, dist_eq_norm]; exact acc_poly_norm o hρ.le φ S.card j
  unfold InSED3 at hk
  linarith

/-- The turn of procedure Half-disk (§4.2 p. 36): rotating `x - c` by sixty degrees and scaling it
to `SEC/3` gives a point of `turnPts S x (π/3)`; when `x` lies on the ray of direction `v`, that
point is strictly on the left of `v` (as in `halfShort_turn_nonempty`). -/
theorem htl_turn {S : Finset P} {x : P} (hr : 0 < radius S) (hx : x ≠ center S) (v : P) :
    ∃ y ∈ turnPts S x (Real.pi / 3), cross v (x - center S) = 0 → 0 < dot v (x - center S) →
      0 < cross v (y - center S) := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  set s : ℝ := Real.sqrt 3 with hsdef
  have hdself : ∀ u : P, dot u u = ‖u‖ ^ 2 := fun u => by
    rw [← real_inner_self_eq_norm_sq, inner_eq_dot]
  set w : P := x - center S with hw
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  set q : P := !₂[w.ofLp 0 / 2 - s / 2 * w.ofLp 1, s / 2 * w.ofLp 0 + w.ofLp 1 / 2] with hq
  have hqq : dot q q = dot w w := by
    rw [hq]
    simp [dot]
    linear_combination ((w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2) / 4) * hs
  have hwq : dot w q = dot w w / 2 := by
    rw [hq]
    simp [dot]
    ring
  have hvq : cross v q = s / 2 * dot v w + cross v w / 2 := by
    rw [hq]
    simp [dot, cross]
    ring
  have hqn : ‖q‖ = ‖w‖ := by
    have h : ‖q‖ ^ 2 = ‖w‖ ^ 2 := by rw [← hdself, ← hdself, hqq]
    rw [← Real.sqrt_sq (norm_nonneg q), h, Real.sqrt_sq (norm_nonneg w)]
  have hk : 0 < radius S / 3 / ‖w‖ := div_pos (div_pos hr (by norm_num)) hw0
  refine ⟨center S + (radius S / 3 / ‖w‖) • q, ⟨?_, ?_⟩, fun h0 h1 => ?_⟩
  · unfold OnSEC3
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hk, hqn,
      div_mul_cancel₀ _ hw0.ne']
  · unfold theta EuclideanGeometry.angle
    rw [vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left, ← hw,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hk]
    unfold InnerProductGeometry.angle
    rw [inner_eq_dot, hwq, hqn, hdself]
    have e : ‖w‖ ^ 2 / 2 / (‖w‖ * ‖w‖) = 1 / 2 := by
      rw [div_eq_iff (by positivity)]
      ring
    rw [e, ← Real.cos_pi_div_three,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  · rw [add_sub_cancel_left, rif_cross_smul, hvq, h0]
    have := mul_pos hs0 h1
    exact mul_pos hk (by linarith)

/-- Every move of procedure Half-disk leaves the robot's position: a turn has angle `π/3`, an
anti-footprint lies on `SEC/3` while the robot does not, and a case-B anti-footprint would put the
robot on a ray that has no robot in `SED/3`. -/
theorem htl_dest_ne {S : Finset P} (hnc : ¬ IsCentral S) (hR : 0 < radius S) {x y : P}
    (hx : x ∈ S) (hy : y ∈ halfDiskDest S x) : y ≠ x := by
  have hxc : x ≠ center S := fun h => hnc (show center S ∈ S from h ▸ hx)
  have haf : ∀ z, z ≠ center S → dist (antiFoot S z) (center S) = radius S / 3 := fun z hz =>
    pc_radial_dist (dist_pos.2 hz) (by positivity)
  have hturn : y ∈ turnPts S x (Real.pi / 3) → y ≠ x := by
    rintro ⟨-, hθ⟩ hyx
    rw [hyx] at hθ
    have h0 : theta S x x = 0 := EuclideanGeometry.angle_self_of_ne hxc
    rw [h0] at hθ
    linarith [Real.pi_pos]
  obtain ⟨v, -, hy⟩ := hy
  rw [halfDiskMoves] at hy
  by_cases hA : HalfCaseA S v
  · rw [ite_eq_left hA] at hy
    obtain ⟨s, -, -, -, hif⟩ := hy
    by_cases hin : InSED3 S x
    · rw [ite_eq_left hin] at hif
      exact hturn hif
    · rw [ite_eq_right hin] at hif
      intro hyx
      rw [hyx] at hif
      apply hin
      unfold InSED3
      rw [hif]
      exact (haf x hxc).le
  by_cases hB : HalfCaseB S v
  · rw [ite_eq_right hA, ite_eq_left hB] at hy
    obtain ⟨s, -, hno, e, he, hsec, -, -, -, rfl⟩ := hy
    intro hxe
    obtain ⟨heS, he0, he1⟩ := Finset.mem_filter.1 he
    have hec : e ≠ center S := by
      intro h
      have h2 : dist e (center S) = radius S := hsec
      rw [h, dist_self] at h2
      linarith
    have hl : 0 < radius S / 3 / dist e (center S) :=
      div_pos (div_pos hR (by norm_num)) (dist_pos.2 hec)
    have hxv : x - center S = (radius S / 3 / dist e (center S)) • (e - center S) := by
      rw [← hxe, antiFoot, add_sub_cancel_left]
    apply hno x (Finset.mem_filter.2 ⟨hx, ?_, ?_⟩)
    · unfold InSED3
      rw [← hxe]
      exact (haf e hec).le
    · rw [hxv, rif_cross_smul, he0, mul_zero]
    · rw [hxv, htl_dot_smul]
      have := mul_pos hl he1
      linarith [show s * (radius S / 3 / dist e (center S) * dot v (e - center S)) =
        radius S / 3 / dist e (center S) * (s * dot v (e - center S)) by ring]
  · rw [ite_eq_right hA, ite_eq_right hB] at hy
    obtain ⟨s, -, -, hy', -⟩ := hy
    exact hturn hy'

/-- Procedure Half-disk (p. 36) gives some robot of a non-Central Half-disk set a destination: in
case A the closest robot of the long ray, in case B the robot first in angle from the `SEC` robot
of the empty ray, otherwise the closest robot of a principal ray (its turn to the empty side). -/
theorem htl_dest_nonempty {S : Finset P} (h2 : 2 ≤ S.card) (hH : IsHalfDisk S)
    (hnc : ¬ IsCentral S) (hR : 0 < radius S) : ∃ x ∈ S, (halfDiskDest S x).Nonempty := by
  classical
  obtain ⟨v, hv0, hv⟩ := hH
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hray : ∀ s : ℝ, s ≠ 0 → ∃ e ∈ rayPts S v s, OnSEC S e := by
    intro s hs
    obtain ⟨e, heS, hsec, h0, h1⟩ := htl_antipodal hSne hR hv0 (fun e he _ => hv e he) hs
    exact ⟨e, Finset.mem_filter.2 ⟨heS, h0, h1⟩, hsec⟩
  have hxc : ∀ x ∈ S, x ≠ center S := fun x hx h => hnc (show center S ∈ S from h ▸ hx)
  by_cases hA : HalfCaseA S v
  · obtain ⟨-, s, hs, hcard⟩ := id hA
    have hs0 : -s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    obtain ⟨e, he, -⟩ := hray (-s) hs0
    obtain ⟨x, hx, hmin⟩ :=
      (rayPts S v (-s)).exists_min_image (fun z => dist z (center S)) ⟨e, he⟩
    have hxS : x ∈ S := (Finset.mem_filter.1 hx).1
    refine ⟨x, hxS, ?_⟩
    by_cases hin : InSED3 S x
    · obtain ⟨y, hy, -⟩ := htl_turn hR (hxc x hxS) v
      refine ⟨y, v, ⟨hv0, hv⟩, ?_⟩
      rw [halfDiskMoves, ite_eq_left hA]
      exact ⟨s, hs, hcard, ⟨hx, hmin⟩, by rw [ite_eq_left hin]; exact hy⟩
    · refine ⟨antiFoot S x, v, ⟨hv0, hv⟩, ?_⟩
      rw [halfDiskMoves, ite_eq_left hA]
      exact ⟨s, hs, hcard, ⟨hx, hmin⟩, by rw [ite_eq_right hin]⟩
  by_cases hB : HalfCaseB S v
  · obtain ⟨s, hs, hno⟩ := id hB
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    obtain ⟨e, he, hsec⟩ := hray s hs0
    have heS : e ∈ S := (Finset.mem_filter.1 he).1
    have hT : (S.erase e).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem heS]; omega
    obtain ⟨x0, hx0, hmin0⟩ := (S.erase e).exists_min_image (theta S e) hT
    obtain ⟨x, hxU, hminx⟩ :=
      ((S.erase e).filter fun z => theta S e z = theta S e x0).exists_min_image
        (fun z => dist z (center S)) ⟨x0, Finset.mem_filter.2 ⟨hx0, rfl⟩⟩
    obtain ⟨hxT, hxθ⟩ := Finset.mem_filter.1 hxU
    obtain ⟨hxe, hxS⟩ := Finset.mem_erase.1 hxT
    refine ⟨x, hxS, antiFoot S e, v, ⟨hv0, hv⟩, ?_⟩
    rw [halfDiskMoves, ite_eq_right hA, ite_eq_left hB]
    refine ⟨s, hs, hno, e, he, hsec, hxe, fun z hz hze => ?_, fun z hz hze hzθ => ?_, rfl⟩
    · rw [hxθ]
      exact hmin0 z (Finset.mem_erase.2 ⟨hze, hz⟩)
    · exact hminx z (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hze, hz⟩, hzθ.trans hxθ⟩)
  · obtain ⟨e, he, -⟩ := hray 1 one_ne_zero
    obtain ⟨x, hx, hmin⟩ :=
      (rayPts S v 1).exists_min_image (fun z => dist z (center S)) ⟨e, he⟩
    obtain ⟨hxS, hx0, hx1⟩ := Finset.mem_filter.1 hx
    obtain ⟨y, hy, hcr⟩ := htl_turn hR (hxc x hxS) v
    refine ⟨x, hxS, y, v, ⟨hv0, hv⟩, ?_⟩
    rw [halfDiskMoves, ite_eq_right hA, ite_eq_right hB]
    exact ⟨1, Or.inl rfl, ⟨hx, hmin⟩, hy, Or.inl (hcr hx0 (by linarith))⟩

/-- A frozen non-Central Half-disk set of at least five robots with a robot in `SED/3` is not
Regular or Pre-regular, and Algorithm UCF commands some robot to leave its position. -/
theorem htl_static {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule} {S : Finset P}
    (h5 : 5 ≤ S.card) (hH : IsHalfDisk S) (hnc : ¬ IsCentral S) {k : P} (hkS : k ∈ S)
    (hk : InSED3 S k) : ∃ x ∈ S, ∀ D ∈ genDest W Fs Cr S x, D ≠ x := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
  have hR : 0 < radius S := radius_pos ha hb hab
  have hreg := htl_not_regular (by omega) hR hkS hk
  have hpre : ¬ IsPreRegular S := fun hP => preRegular_not_inSED3 h5 hP k hkS hk
  obtain ⟨x, hx, hne⟩ := htl_dest_nonempty (by omega) hH hnc hR
  refine ⟨x, hx, fun D hD => ?_⟩
  have hg : genStep W Fs Cr S x = halfDiskDest S x := by
    rw [genStep, ite_eq_right hreg, ite_eq_right hpre, ite_eq_right hnc, ite_eq_left hH]
  rw [genDest, orStay, hg, ite_eq_left hne] at hD
  exact htl_dest_ne hnc hR hx hD

/-- Lemma 5.3.6 p. 62 ("move laterally"): in a fair collision-free run from a filled time the
configuration leaves Half-disk. -/
theorem half_turn_leaves {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t3 : ℕ}
    (hfill : HalfFilledAt r t3) :
    ∃ t, t3 ≤ t ∧ ¬ IsHalfDisk (cfgAt r t) := by
  classical
  by_contra hno
  have hstay : ∀ t, t3 ≤ t → IsHalfDisk (cfgAt r t) := fun t ht => by
    by_contra h
    exact hno ⟨t, ht, h⟩
  obtain ⟨T, hT3, hq⟩ := half_turn_quiet hn hR hC hT r hI hF hfill hstay
  have K1 : ∀ u, T ≤ u → ∀ i, r.ev u = .look i → (r.state u).phase i = .idle →
      pcPend r (u + 1) i = r.posAt u i := fun u hu => (hq u hu).2.2
  -- after its first Look past `T` a robot never moves again
  have K3 : ∀ i (L : ℕ), T ≤ L → r.ev L = .look i → (r.state L).phase i = .idle →
      ∀ m, r.posAt (L + 1 + m) i = r.posAt L i ∧ pcPend r (L + 1 + m) i = r.posAt L i := by
    intro i L hL hev hid m
    induction m with
    | zero => exact ⟨(pc_look hT r L i hid hev).1, K1 L hL i hev hid⟩
    | succ m ih =>
      obtain ⟨h1, h2⟩ := ih
      rw [show L + 1 + (m + 1) = L + 1 + m + 1 by omega]
      by_cases hlk : r.ev (L + 1 + m) = .look i ∧ (r.state (L + 1 + m)).phase i = .idle
      · have := K1 (L + 1 + m) (by omega) i hlk.1 hlk.2
        exact ⟨(pc_look hT r _ i hlk.2 hlk.1).1.trans h1, this.trans h1⟩
      · obtain ⟨hpe, hpos⟩ := pc_other r (L + 1 + m) i hlk
        rw [h2, h1, segment_same, Set.mem_singleton_iff] at hpos
        exact ⟨hpos, hpe.trans h2⟩
  have K2 : ∀ i, ∃ L, T ≤ L ∧ r.ev L = .look i ∧ (r.state L).phase i = .idle :=
    fun i => pc_look_after r hF i T
  choose L hL using K2
  have hLle : ∀ i, L i + 1 ≤ Finset.univ.sup L + 1 := fun i =>
    Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ i))
  obtain ⟨T2, hT2⟩ : ∃ T2, T2 = Finset.univ.sup L + 1 := ⟨_, rfl⟩
  -- the configuration is constant once every robot has looked after `T`
  have hconst : ∀ v, T2 ≤ v → r.posAt v = r.posAt T2 := by
    intro v hv
    funext i
    obtain ⟨hL1, hL2, hL3⟩ := hL i
    have hle := hLle i
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show L i + 1 ≤ v by omega)
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show L i + 1 ≤ T2 by omega)
    rw [ha, hb, (K3 i (L i) hL1 hL2 hL3 a).1, (K3 i (L i) hL1 hL2 hL3 b).1]
  have hTT2 : T ≤ T2 := by
    have h0 := hLle ⟨0, by omega⟩
    have h1 := (hL ⟨0, by omega⟩).1
    omega
  obtain ⟨hnc, ⟨k, hk⟩, -⟩ := hq T2 hTT2
  have hcard := rif_card r (hI T2)
  -- the static step: some robot is commanded to move
  obtain ⟨x, hxS, hxne⟩ := htl_static (W := W) (Fs := Fs) (Cr := Cr)
    (by rw [hcard]; exact hn) (hstay T2 (by omega)) hnc (rif_mem r T2 k) hk
  obtain ⟨j, rfl⟩ := rif_cfg r T2 hxS
  -- its next Look commands a move, against `K1`
  obtain ⟨L', hL'1, hL'2, hL'3⟩ := pc_look_after r hF j T2
  have hposL : r.posAt L' = r.posAt T2 := hconst L' hL'1
  have hcfgL : cfgAt r L' = cfgAt r T2 := by unfold cfgAt; rw [hposL]
  have hK1 := K1 L' (by omega) j hL'2 hL'3
  obtain ⟨-, -, D, hD, τ, hpend⟩ := pc_look hT r L' j hL'3 hL'2
  rw [hcfgL, hposL] at hD
  have hDne := hxne D hD
  rw [hposL] at hK1 hpend
  rw [hpend] at hK1
  rcases stopPoint_reaches_or_far (r.posAt T2 j) D τ 1 with h | h
  · exact hDne (h.symm.trans hK1)
  · rw [hK1, dist_self] at h
    norm_num at h

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
