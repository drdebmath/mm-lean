module

public import MobilityMatters.Survey.Scattering.LimitedCoinModel
public import MobilityMatters.Plane.FrameDist
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

/-!
# Algorithm CPS scatters with probability 1 and keeps connectivity (hub task #7063)

Proofs over the model of `LimitedCoinModel.lean` (readings D1 to D4 of Algorithm 1 are listed there).
Source: [Izumi2018Connectivity], Theoretical Computer Science 738 (2018) 42-52.

| Source | Lean name | Status |
|---|---|---|
| Lemma 1 (p. 46) | `CpsStep.lt_one` | PROVED |
| Corollary 1 (p. 47) | `CpsStep.le_one` | PROVED |
| Corollary 2 (p. 47) | `corollary2_fails` (model file) | FALSE; repaired form `CpsStep.blocked_of_blocked` PROVED |
| Theorem 1 (p. 47), conservative | `cps_conservative` | PROVED, in every run |
| Theorem 1 (p. 47), connectivity-preserving scattering | `cps_solves` | PROVED, with probability 1 |
| Theorem 1 (p. 47), `O(n)` expected rounds | `TheoremOneTime` (model file) | STATED ONLY |
| Theorem 2 (p. 49), `O(min{n, D² + log n})` | `TheoremTwoTime` (model file) | STATED ONLY |
| not in the source: `5 n²` expected epochs | `cps_time_quadratic`, `claimT_quadratic` | PROVED |
| row `obligation_Izumi2018Connectivity_limited_0` | `obligation_Izumi2018Connectivity_limited_0_at_model` | PROVED (time `finite`) |
| row `obligation_optimal_colours_limited` | `obligation_optimal_colours_limited_at_model` | PROVED; the lower half is empty at 0 |
| row `obligation_lb_Izumi2018Connectivity_limited_0` | none | NOT STATED here |
| row `obligation_optimal_time_limited_lower` | none | NOT STATED here |

**Theorem 1 is not proved in full.** Its time bound `O(n)` and Theorem 2 rest in the source on
Corollary 2, which is false. Whether these bounds are true is open here.

## Proof

* Let `s` be the step of a robot. For a robot at distance 1 in the direction `r`, `3|s|² ≤ ⟨r, s⟩`
  (`CpsStep.border_ineq`), because `p` is the point of the hull of the border robots nearest to the
  robot. Expanding the new distance gives Lemma 1 without angles.
* A robot becomes blocked only if it gains a new neighbour. So the potential `pot`, the number of blocked
  robots plus twice the number of ordered pairs out of range, never grows (`CpsStep.pot`).
* An epoch in which `pot` does not fall has no blocked robot at any moment (`quiet_epoch`). This is the
  paper's corner argument, with the blocked robot farthest from the origin as the corner.
* An attempt is a round in which one of two robots on a common, not blocked point is active. The two
  robots separate if their coins differ, since the steps then have different lengths in every frame
  (`CpsStep.separates`), and separated robots never meet again.
* The coins of a round are independent of the attempt (`attempt_half`), so a pair has at most 2 attempts
  in expectation (`sum_attempts_le`). An epoch before scattering lowers `pot` or contains an attempt
  (`epochs_le`), which gives `n + 2 n² + 2 n²`.
* The `O(log n)` rounds of the paper for the phase without blocked robots are not formalised: the sum
  over pairs gives `O(n²)` for this phase too.
-/

namespace MobilityMatters.Survey.Scattering.LimitedCoins

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.CoinRuns
open MobilityMatters.Survey.Scattering.LimitedCoinModel

noncomputable section

/-! ## The displacement `shift` of CPS on a finite set of relative positions -/

/-- The length `d` of line 7 is positive, and it is a margin. -/
theorem margin_spec {W : Set P} (hW : W.Finite) :
    0 < margin W ∧ margin W ≤ 1 ∧
      ∀ r ∈ W, r ≠ 0 → ‖r‖ < 1 → margin W ≤ ‖r‖ ∧ margin W ≤ 1 - ‖r‖ := by
  have hne : (Margins W).Nonempty := by
    let V : Set P := {r ∈ W | r ≠ 0 ∧ ‖r‖ < 1}
    have hV : V.Finite := hW.subset (Set.sep_subset _ _)
    by_cases h : V.Nonempty
    · obtain ⟨r, hr, hmin⟩ := Set.exists_min_image V (fun r => min ‖r‖ (1 - ‖r‖)) hV h
      have h1 : 0 < ‖r‖ := norm_pos_iff.2 hr.2.1
      refine ⟨min ‖r‖ (1 - ‖r‖), lt_min h1 (by linarith [hr.2.2]),
        (min_le_left _ _).trans hr.2.2.le, fun q hq q0 q1 => ?_⟩
      have := hmin q ⟨hq, q0, q1⟩
      exact ⟨this.trans (min_le_left _ _), this.trans (min_le_right _ _)⟩
    · exact ⟨1, one_pos, le_rfl, fun r hr r0 r1 => absurd ⟨r, hr, r0, r1⟩ h⟩
  have hb : BddAbove (Margins W) := ⟨1, fun d hd => hd.2.1⟩
  obtain ⟨d, hd⟩ := hne
  exact ⟨hd.1.trans_le (le_csSup hb hd), csSup_le ⟨d, hd⟩ fun d hd => hd.2.1,
    fun r hr r0 r1 => ⟨csSup_le ⟨d, hd⟩ fun d hd => (hd.2.2 r hr r0 r1).1,
      csSup_le ⟨d, hd⟩ fun d hd => (hd.2.2 r hr r0 r1).2⟩⟩

/-- The length of `p` after line 14. -/
def len (W : Set P) : ℝ := min ‖aim W‖ (margin W)

/-- Without a border robot `p` is a unit vector. -/
theorem norm_aim_empty {W : Set P} (h : border W = ∅) : ‖aim W‖ = 1 := by
  unfold aim
  rw [dite_eq_right (by rw [h, convexHull_empty]; rintro ⟨p, hp, -⟩; exact hp), norm_one]
  simp

/-- A robot that is not blocked has `p ≠ 0`. -/
theorem norm_aim_pos {W : Set P} (hW : W.Finite) (hb : ¬ Blocked W) : 0 < ‖aim W‖ := by
  rcases (border W).eq_empty_or_nonempty with h | h
  · rw [norm_aim_empty h]; exact one_pos
  · exact norm_pos_iff.2 (aim_chord hW hb h).1

/-- `len` is positive for a robot that is not blocked. -/
theorem len_pos {W : Set P} (hW : W.Finite) (hb : ¬ Blocked W) : 0 < len W :=
  lt_min (norm_aim_pos hW hb) (margin_spec hW).1

open Classical in
/-- The factor of lines 16 to 20. -/
def factor (b : Prop) : ℝ := if b then 1 / 4 else 1 / 3

/-- The factor is positive. -/
theorem factor_pos (b : Prop) : 0 < factor b := by unfold factor; split_ifs <;> norm_num

/-- The factor is at most 1/3. -/
theorem factor_le (b : Prop) : factor b ≤ 1 / 3 := by unfold factor; split_ifs <;> norm_num

/-- A robot that executes the move travels the factor times `len`. -/
theorem norm_shift {W : Set P} (hW : W.Finite) {m b : Prop} (hb : ¬ Blocked W)
    (hm : ¬ ((∀ r ∈ W, r = 0) ∧ ¬ m)) : ‖shift W m b‖ = factor b * len W := by
  have h := norm_aim_pos hW hb
  have hl := len_pos hW hb
  unfold shift
  rw [ite_eq_right (by tauto), norm_smul, Real.norm_eq_abs]
  change |factor b * (len W / ‖aim W‖)| * ‖aim W‖ = _
  rw [abs_of_pos (mul_pos (factor_pos b) (div_pos hl h))]
  field_simp

/-- A blocked robot stays. -/
theorem shift_blocked {W : Set P} {m b : Prop} (hb : Blocked W) : shift W m b = 0 := by
  unfold shift; rw [ite_eq_left (Or.inl hb)]

/-- Every step has length at most `len / 3`. -/
theorem norm_shift_le {W : Set P} (hW : W.Finite) (m b : Prop) :
    3 * ‖shift W m b‖ ≤ margin W := by
  by_cases h : Blocked W ∨ ((∀ r ∈ W, r = 0) ∧ ¬ m)
  · unfold shift; rw [ite_eq_left h]; simpa using (margin_spec hW).1.le
  · push Not at h
    rw [norm_shift hW h.1 (by push Not; exact h.2)]
    have h1 : len W ≤ margin W := min_le_right _ _
    have h2 := len_pos hW h.1
    nlinarith [factor_le b]

/-- The inequality behind Lemma 1 (p. 46) for a robot on the border. -/
theorem shift_border {W : Set P} (hW : W.Finite) (m b : Prop) {r : P} (hr : r ∈ border W) :
    3 * ‖shift W m b‖ ^ 2 ≤ inner ℝ r (shift W m b) := by
  by_cases h : Blocked W ∨ ((∀ r ∈ W, r = 0) ∧ ¬ m)
  · unfold shift; rw [ite_eq_left h]; simp
  · have h' := h
    push Not at h
    rw [norm_shift hW h.1 (by push Not; exact h.2)]
    have ha := norm_aim_pos hW h.1
    have hl := len_pos hW h.1
    have hla : len W ≤ ‖aim W‖ := min_le_left _ _
    have hi := aim_le_inner hW hr
    have e : inner ℝ r (shift W m b) = factor b * (len W / ‖aim W‖) * inner ℝ r (aim W) := by
      unfold shift; rw [ite_eq_right h', real_inner_smul_right]; rfl
    rw [e]
    have hf := factor_pos b
    have hf' := factor_le b
    calc 3 * (factor b * len W) ^ 2 = (3 * factor b) * (factor b * len W * len W) := by ring
      _ ≤ 1 * (factor b * len W * ‖aim W‖) := by gcongr; linarith
      _ = factor b * (len W / ‖aim W‖) * ‖aim W‖ ^ 2 := by field_simp
      _ ≤ _ := by gcongr

/-! ## The frame does not matter -/

/-- A frame of scale 1 maps the border to the border. -/
theorem border_image (L : P →ₗᵢ[ℝ] P) (W : Set P) : border (L '' W) = L '' border W := by
  ext r
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, h⟩
    exact ⟨q, ⟨hq, by rwa [L.norm_map] at h⟩, rfl⟩
  · rintro ⟨q, ⟨hq, h⟩, rfl⟩
    exact ⟨⟨q, hq, rfl⟩, by rwa [L.norm_map]⟩

/-- A frame of scale 1 maps the hull of the border to the hull of the border. -/
theorem hull_image (L : P →ₗᵢ[ℝ] P) (W : Set P) :
    convexHull ℝ (border (L '' W)) = L '' convexHull ℝ (border W) := by
  rw [border_image]
  exact (L.toLinearMap.image_convexHull (border W)).symm

/-- Being blocked does not depend on the frame. -/
theorem blocked_image (L : P →ₗᵢ[ℝ] P) (W : Set P) : Blocked (L '' W) ↔ Blocked W := by
  unfold Blocked
  rw [hull_image]
  constructor
  · rintro ⟨q, hq, h⟩
    rwa [← (map_eq_zero_iff L L.injective).1 h]
  · exact fun h => ⟨0, h, map_zero L⟩

/-- The margin does not depend on the frame. -/
theorem margin_image (L : P →ₗᵢ[ℝ] P) (W : Set P) : margin (L '' W) = margin W := by
  have : Margins (L '' W) = Margins W := by
    ext d
    simp only [Margins, Set.mem_ofPred_eq, Set.forall_mem_image, L.norm_map, ne_eq,
      map_eq_zero_iff L L.injective]
  unfold margin; rw [this]

/-- `len` is the same in every frame of scale 1. -/
theorem len_image (L : P →ₗᵢ[ℝ] P) {W : Set P} (hW : W.Finite) : len (L '' W) = len W := by
  have : ‖aim (L '' W)‖ = ‖aim W‖ := by
    rcases (border W).eq_empty_or_nonempty with h | h
    · rw [norm_aim_empty h, norm_aim_empty (by rw [border_image, h, Set.image_empty])]
    · obtain ⟨a1, a2⟩ := aim_spec hW h
      obtain ⟨b1, b2⟩ := aim_spec (hW.image L) (by rw [border_image]; exact h.image L)
      apply le_antisymm
      · rw [← L.norm_map (aim W)]
        exact b2 _ (by rw [hull_image]; exact ⟨_, a1, rfl⟩)
      · rw [hull_image] at b1
        obtain ⟨q, hq, e⟩ := b1
        rw [← e, L.norm_map]
        exact a2 q hq
  unfold len; rw [this, margin_image]

/-! ## One round of CPS -/

/-- The relative positions of the robots in the range of robot `i`. -/
def nbr {k : ℕ} (c : Config k) (i : Fin k) : Set P := {r | ∃ j, dist (c i) (c j) ≤ 1 ∧ r = c j - c i}

/-- A robot sees finitely many points. -/
theorem nbr_finite {k : ℕ} (c : Config k) (i : Fin k) : (nbr c i).Finite :=
  (Set.finite_range fun j => c j - c i).subset (by rintro _ ⟨j, -, rfl⟩; exact ⟨j, rfl⟩)

/-- One round of CPS with the active robots `S` and the coins `b`, each robot in a frame of
scale 1 (`L`). -/
structure CpsStep {k : ℕ} (c c' : Config k) (S : Set (Fin k)) (b : Fin k → Bool) : Prop where
  rest : ∀ i, i ∉ S → c' i = c i
  move : ∀ i ∈ S, ∃ (L : P →ₗᵢ[ℝ] P) (m : Prop), ((∃ j, j ≠ i ∧ c j = c i) → m) ∧
    L (c' i - c i) = shift (L '' nbr c i) m (b i = true)

/-- The orthogonal part of a frame. -/
def rot (F : Frame) : P →ₗᵢ[ℝ] P where
  toFun x := WithLp.toLp (2 : ℝ≥0∞) (F.R.mulVec (WithLp.ofLp x))
  map_add' x y := by simp [Matrix.mulVec_add]
  map_smul' a x := by simp [Matrix.mulVec_smul]
  norm_map' x := by
    have h := MobilityMatters.Survey.PatternFormation.Shared.frame_dist_toLocal
      { F with origin := 0, scale := 1, scale_pos := one_pos } x 0
    simpa [Frame.toLocal, dist_eq_norm] using h

/-- Every round of a run of CPS in frames of scale 1 is a `CpsStep`. -/
theorem cps_step {k : ℕ} (s : Config k) (adv : AdaptAdv k)
    (hs : ∀ ω t i, (adv.frames ω t i).scale = 1) (ω : CoinOutcome k) (t : ℕ) :
    CpsStep (adaptRun (.limited 1) .rigid cps.prog s adv ω t)
      (adaptRun (.limited 1) .rigid cps.prog s adv ω (t + 1)) (adv.active ω t)
      (fun i => ω (t, i, 0)) := by
  classical
  set c := adaptRun (.limited 1) .rigid cps.prog s adv ω t with hc
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [adaptRun_succ, coinStep_inactive _ _ _ _ _ _ hi]
  · let F : Frame := { adv.frames ω t i with origin := c i }
    have e1 : ∀ x, F.toLocal x = rot F (x - c i) := fun x => by
      show WithLp.toLp (2 : ℝ≥0∞) ((adv.frames ω t i).scale • _) = _
      rw [hs, one_smul]; rfl
    have e2 : ∀ u, rot F (F.toGlobal u - c i) = u := fun u => by rw [← e1, F.toLocal_toGlobal]
    have own : F.toLocal (c i) = 0 := by rw [e1, sub_self, map_zero]
    let v : Plane.View .weak := ⟨F.toLocal (c i),
      Multiplicity.observe .weak (visiblePositions (.limited 1) F c i)⟩
    have hv : adaptRun (.limited 1) .rigid cps.prog s adv ω (t + 1) i =
        F.toGlobal (cps.prog v (ω.tape t i)) := by
      rw [adaptRun_succ, coinStep_active _ _ _ _ _ _ hi]; rfl
    have hrel : rel v = rot F '' nbr c i := by
      ext r
      simp only [rel, points, v, own, zero_add, Set.mem_ofPred_eq, Multiplicity.observe,
        Finset.mem_image, Multiset.mem_toFinset, visiblePositions, visibleRobots,
        Multiset.mem_cons, Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ,
        true_and, Prod.mk.injEq, nbr, Set.mem_image]
      constructor
      · rintro ⟨b, a, h | ⟨j, ⟨-, h1⟩, h2⟩, h3, -⟩
        · exact ⟨0, ⟨i, by simp, by simp⟩, by rw [map_zero, ← h3, h]⟩
        · exact ⟨_, ⟨j, h1, rfl⟩, by rw [← h3, ← h2, e1]⟩
      · rintro ⟨_, ⟨j, h1, rfl⟩, rfl⟩
        refine ⟨_, _, ?_, rfl, rfl⟩
        by_cases h : j = i
        · left; rw [h, sub_self, map_zero]
        · exact Or.inr ⟨j, ⟨h, h1⟩, e1 _⟩
    refine ⟨rot F, Multi v, ?_, ?_⟩
    · rintro ⟨j, hj, h⟩
      refine Finset.mem_image.2 ⟨F.toLocal (c i), ?_, ?_⟩
      · rw [Multiset.mem_toFinset]; exact Multiset.mem_cons_self _ _
      · have hm : F.toLocal (c i) ∈
            (visibleRobots (.limited 1) c i).val.map fun j => F.toLocal (c j) := by
          refine Multiset.mem_map.2 ⟨j, ?_, by rw [h]⟩
          simp only [visibleRobots, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hj, ?_⟩
          show dist (c i) (c j) ≤ 1
          rw [h, dist_self]; exact zero_le_one
        have h2 := Multiset.count_pos.2 hm
        have : Occupancy.ofCount (Multiset.count (F.toLocal (c i))
            (visiblePositions (.limited 1) F c i)) = .multiple := by
          rw [Occupancy.ofCount_multiple, visiblePositions, Multiset.count_cons_self]
          omega
        rw [this]
    · rw [hv, e2, ← hrel]
      show v.own + shift (rel v) (Multi v) (ω (t, i, 0) = true) = _
      rw [show v.own = 0 from own, zero_add]

namespace CpsStep

variable {k : ℕ} {c c' : Config k} {S : Set (Fin k)} {b : Fin k → Bool}

/-- Lemma 1, a robot on the border: the step goes towards it. -/
theorem border_ineq (h : CpsStep c c' S b) {i j : Fin k} (hd : dist (c i) (c j) = 1) :
    3 * ‖c' i - c i‖ ^ 2 ≤ inner ℝ (c j - c i) (c' i - c i) := by
  by_cases hi : i ∈ S
  · obtain ⟨L, m, -, e⟩ := h.move i hi
    have hr : L (c j - c i) ∈ border (L '' nbr c i) := by
      rw [border_image]
      exact ⟨_, ⟨⟨j, hd.le, rfl⟩, by rw [← dist_eq_norm, dist_comm]; exact hd⟩, rfl⟩
    have := shift_border ((nbr_finite c i).image L) m (b i = true) hr
    rwa [← e, L.norm_map, L.inner_map_map] at this
  · rw [h.rest i hi]; simp

/-- A step is at most a third of the margin. -/
theorem step_le_margin (h : CpsStep c c' S b) (i : Fin k) :
    3 * ‖c' i - c i‖ ≤ margin (nbr c i) := by
  by_cases hi : i ∈ S
  · obtain ⟨L, m, -, e⟩ := h.move i hi
    have := norm_shift_le ((nbr_finite c i).image L) m (b i = true)
    rwa [← e, L.norm_map, margin_image] at this
  · rw [h.rest i hi]; simpa using (margin_spec (nbr_finite c i)).1.le

/-- A step has length at most 1/3. -/
theorem step_le_third (h : CpsStep c c' S b) (i : Fin k) : 3 * ‖c' i - c i‖ ≤ 1 :=
  (h.step_le_margin i).trans (margin_spec (nbr_finite c i)).2.1

/-- A step is short against a robot strictly inside the range. -/
theorem step_inner (h : CpsStep c c' S b) {i j : Fin k} (hne : c i ≠ c j)
    (hd : dist (c i) (c j) < 1) :
    3 * ‖c' i - c i‖ ≤ dist (c i) (c j) ∧ 3 * ‖c' i - c i‖ ≤ 1 - dist (c i) (c j) := by
  have e : ‖c j - c i‖ = dist (c i) (c j) := by rw [← dist_eq_norm, dist_comm]
  have := (margin_spec (nbr_finite c i)).2.2 (c j - c i) ⟨j, hd.le, rfl⟩
    (sub_ne_zero.2 hne.symm) (by rwa [e])
  rw [e] at this
  exact ⟨(h.step_le_margin i).trans this.1, (h.step_le_margin i).trans this.2⟩

/-- Observation 1 (p. 45) for CPS: a blocked robot stays. -/
theorem blocked_stays (h : CpsStep c c' S b) {i : Fin k} (hb : BlockedAt c i) : c' i = c i := by
  by_cases hi : i ∈ S
  · obtain ⟨L, m, -, e⟩ := h.move i hi
    have hb' : Blocked (nbr c i) := hb
    rw [shift_blocked ((blocked_image L _).2 hb')] at e
    exact sub_eq_zero.1 ((map_eq_zero_iff L L.injective).1 e)
  · exact h.rest i hi

/-- The length of the step of an active robot that is not blocked and not alone. -/
theorem norm_step (h : CpsStep c c' S b) {i j : Fin k} (hi : i ∈ S) (hb : ¬ BlockedAt c i)
    (hj : j ≠ i) (hd : dist (c i) (c j) ≤ 1) :
    ‖c' i - c i‖ = factor (b i = true) * len (nbr c i) := by
  obtain ⟨L, m, hm, e⟩ := h.move i hi
  rw [← L.norm_map, e, norm_shift ((nbr_finite c i).image L) (fun h => hb ((blocked_image L _).1 h)),
    len_image L (nbr_finite c i)]
  rintro ⟨h0, hm'⟩
  have := h0 (L (c j - c i)) ⟨_, ⟨j, hd, rfl⟩, rfl⟩
  exact hm' (hm ⟨j, hj, sub_eq_zero.1 ((map_eq_zero_iff L L.injective).1 this)⟩)

/-- An active robot that is not blocked and not alone moves. -/
theorem moves (h : CpsStep c c' S b) {i j : Fin k} (hi : i ∈ S) (hb : ¬ BlockedAt c i)
    (hj : j ≠ i) (hd : dist (c i) (c j) ≤ 1) : c' i ≠ c i := by
  have := h.norm_step hi hb hj hd
  have h2 := mul_pos (factor_pos (b i = true)) (len_pos (nbr_finite c i) hb)
  rw [← this, norm_pos_iff, sub_ne_zero] at h2
  exact h2

/-- **Lemma 1 (p. 46).** Adjacent robots of which one moves, or that are closer than 1, are closer
than 1 after the round. -/
theorem lt_one (h : CpsStep c c' S b) {i j : Fin k} (hd : dist (c i) (c j) ≤ 1)
    (hm : c' i ≠ c i ∨ c' j ≠ c j ∨ dist (c i) (c j) < 1) : dist (c' i) (c' j) < 1 := by
  have tri : dist (c' i) (c' j) ≤ ‖c' i - c i‖ + dist (c i) (c j) + ‖c' j - c j‖ := by
    have h1 := dist_triangle4 (c' i) (c i) (c j) (c' j)
    rw [dist_eq_norm (c' i) (c i), dist_comm (c j) (c' j), dist_eq_norm (c' j) (c j)] at h1
    exact h1
  rcases hd.lt_or_eq with hlt | heq
  · by_cases hne : c i = c j
    · have h0 : dist (c i) (c j) = 0 := by rw [hne, dist_self]
      linarith [h.step_le_third i, h.step_le_third j]
    · have h1 := (h.step_inner hne hlt).2
      have h2 := (h.step_inner (Ne.symm hne) (by rwa [dist_comm])).2
      rw [dist_comm (c j)] at h2
      linarith
  · have h1 := h.border_ineq heq
    have h2 := h.border_ineq (i := j) (j := i) (by rwa [dist_comm])
    set x := c' i - c i with hx
    set y := c' j - c j with hy
    set r := c j - c i with hr
    have hr1 : ‖r‖ = 1 := by rw [hr, ← dist_eq_norm, dist_comm]; exact heq
    rw [show c i - c j = -r by rw [hr]; abel, inner_neg_left] at h2
    have e : c' j - c' i = r + (y - x) := by rw [hx, hy, hr]; abel
    have n1 := norm_add_sq_real r (y - x)
    have n2 := norm_sub_sq_real y x
    have n3 := norm_add_sq_real y x
    rw [inner_sub_right, hr1] at n1
    have hpos : 0 < ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      rcases hm with hm | hm | hm
      · have : 0 < ‖x‖ := norm_pos_iff.2 (sub_ne_zero.2 hm)
        positivity
      · have : 0 < ‖y‖ := norm_pos_iff.2 (sub_ne_zero.2 hm)
        positivity
      · exact absurd heq hm.ne
    rw [dist_comm, dist_eq_norm, e]
    have : ‖r + (y - x)‖ ^ 2 < 1 := by nlinarith [sq_nonneg ‖y + x‖]
    exact (sq_lt_one_iff₀ (norm_nonneg _)).1 this

/-- **Corollary 1 (p. 47).** Adjacent robots stay adjacent. -/
theorem le_one (h : CpsStep c c' S b) {i j : Fin k} (hd : dist (c i) (c j) ≤ 1) :
    dist (c' i) (c' j) ≤ 1 := by
  by_cases hm : c' i ≠ c i ∨ c' j ≠ c j ∨ dist (c i) (c j) < 1
  · exact (h.lt_one hd hm).le
  · push Not at hm
    rw [hm.1, hm.2.1]; exact hd

/-- Robots at distinct points keep distinct points (p. 47). -/
theorem ne_of_ne (h : CpsStep c c' S b) {i j : Fin k} (hne : c i ≠ c j) : c' i ≠ c' j := by
  intro he
  have tri : dist (c i) (c j) ≤ ‖c' i - c i‖ + ‖c' j - c j‖ := by
    have h1 := dist_triangle (c i) (c' i) (c j)
    have e1 : dist (c i) (c' i) = ‖c' i - c i‖ := by rw [dist_comm, dist_eq_norm]
    have e2 : dist (c' i) (c j) = ‖c' j - c j‖ := by rw [he, dist_eq_norm]
    linarith
  have hp := dist_pos.2 hne
  by_cases hlt : dist (c i) (c j) < 1
  · have h1 := (h.step_inner hne hlt).1
    have h2 := (h.step_inner hne.symm (by rwa [dist_comm])).1
    rw [dist_comm (c j)] at h2
    linarith
  · linarith [h.step_le_third i, h.step_le_third j]

/-- **Two robots on one point separate** if one of them is active, their point is not blocked, and
their coins differ, whatever their frames are. -/
theorem separates (h : CpsStep c c' S b) {i j : Fin k} (hij : i ≠ j) (he : c i = c j)
    (hb : ¬ BlockedAt c i) (ha : i ∈ S ∨ j ∈ S) (hc : b i ≠ b j) : c' i ≠ c' j := by
  have hd : dist (c i) (c j) ≤ 1 := by rw [he, dist_self]; exact zero_le_one
  have hd' : dist (c j) (c i) ≤ 1 := by rwa [dist_comm]
  have hn : nbr c i = nbr c j := by unfold nbr; rw [he]
  have hbj : ¬ BlockedAt c j := by
    change ¬ Blocked (nbr c j); rw [← hn]; exact hb
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · intro e
      have h1 := h.norm_step hi hb hij.symm hd
      have h2 := h.norm_step hj hbj hij hd'
      rw [e, he, h2, hn] at h1
      have hl := len_pos (nbr_finite c j) hbj
      have h3 := mul_right_cancel₀ hl.ne' h1
      unfold factor at h3
      cases hbi : b i <;> cases hbj : b j <;> simp [hbi, hbj] at hc h3
    · rw [h.rest j hj, ← he]
      exact h.moves hi hb hij.symm hd
  · have hj := ha.resolve_left hi
    rw [h.rest i hi, he]
    exact (h.moves hj hbj hij hd').symm

/-- **What survives of Corollary 2 (p. 47)**: a robot that gains no new neighbour does not become
blocked. -/
theorem blocked_of_blocked (h : CpsStep c c' S b) {i : Fin k}
    (hnew : ∀ j, dist (c' i) (c' j) ≤ 1 → dist (c i) (c j) ≤ 1) (hb : BlockedAt c' i) :
    BlockedAt c i := by
  refine convexHull_mono ?_ hb
  rintro _ ⟨⟨j, hj, rfl⟩, h1⟩
  have h1' : dist (c' i) (c' j) = 1 := by rw [dist_comm, dist_eq_norm]; exact h1
  have hm : ¬ (c' i ≠ c i ∨ c' j ≠ c j ∨ dist (c i) (c j) < 1) := fun hm =>
    (h.lt_one (hnew j hj) hm).ne h1'
  push Not at hm
  rw [hm.1, hm.2.1] at h1 ⊢
  exact ⟨⟨j, hnew j hj, rfl⟩, h1⟩

end CpsStep

/-! ## The potential: blocked robots and pairs out of range -/

open Classical in
/-- The ordered pairs of robots out of each other's range. -/
def far {k : ℕ} (c : Config k) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun p => ¬ dist (c p.1) (c p.2) ≤ 1

open Classical in
/-- The blocked robots. -/
def blk {k : ℕ} (c : Config k) : Finset (Fin k) := Finset.univ.filter fun i => BlockedAt c i

/-- The potential. -/
def pot {k : ℕ} (c : Config k) : ℕ := (blk c).card + 2 * (far c).card

/-- Membership in `far`. -/
theorem mem_far {k : ℕ} {c : Config k} {p : Fin k × Fin k} :
    p ∈ far c ↔ ¬ dist (c p.1) (c p.2) ≤ 1 := by simp [far]

/-- Membership in `blk`. -/
theorem mem_blk {k : ℕ} {c : Config k} {i : Fin k} : i ∈ blk c ↔ BlockedAt c i := by simp [blk]

/-- The potential is at most `k + 2 k²`. -/
theorem pot_le {k : ℕ} (c : Config k) : pot c ≤ k + 2 * k ^ 2 := by
  have h1 := Finset.card_le_univ (blk c)
  have h2 := Finset.card_le_univ (far c)
  simp only [Fintype.card_fin, Fintype.card_prod] at h1 h2
  unfold pot; nlinarith

/-- The potential never grows, and while it is constant so are its two parts. -/
theorem CpsStep.pot {k : ℕ} {c c' : Config k} {S : Set (Fin k)} {b : Fin k → Bool}
    (h : CpsStep c c' S b) : pot c' ≤ pot c ∧ (pot c' = pot c → far c' = far c ∧ blk c' = blk c) := by
  classical
  have hf : far c' ⊆ far c := fun p hp => mem_far.2 fun h1 => mem_far.1 hp (h.le_one h1)
  have hb : blk c' ⊆ blk c ∪ (far c \ far c').image Prod.fst := by
    intro i hi
    by_contra hn
    rw [Finset.mem_union, not_or] at hn
    refine hn.1 (mem_blk.2 (h.blocked_of_blocked (fun j hj => ?_) (mem_blk.1 hi)))
    by_contra hd
    exact hn.2 (Finset.mem_image.2 ⟨(i, j), Finset.mem_sdiff.2
      ⟨mem_far.2 hd, fun h' => mem_far.1 h' hj⟩, rfl⟩)
  have c1 := Finset.card_le_card hf
  have c2 := (Finset.card_le_card hb).trans (Finset.card_union_le _ _)
  have c3 : ((far c \ far c').image Prod.fst).card ≤ (far c \ far c').card := Finset.card_image_le
  rw [Finset.card_sdiff_of_subset hf] at c3
  unfold LimitedCoins.pot
  refine ⟨by omega, fun he => ?_⟩
  have ef : far c' = far c := Finset.eq_of_subset_of_card_le hf (by omega)
  refine ⟨ef, Finset.eq_of_subset_of_card_le ?_ (by rw [ef] at he; omega)⟩
  rw [ef] at hb
  simpa using hb

/-! ## Epochs -/

section Epochs

variable {k : ℕ} {c : ℕ → Config k} {S : ℕ → Set (Fin k)} {b : ℕ → Fin k → Bool}

/-- The potential never grows along a run. -/
theorem pot_antitone (h : ∀ t, CpsStep (c t) (c (t + 1)) (S t) (b t)) :
    Antitone fun t => pot (c t) := antitone_nat_of_succ_le fun t => (h t).pot.1

/-- Separated robots never meet again. -/
theorem ne_forever (h : ∀ t, CpsStep (c t) (c (t + 1)) (S t) (b t)) {i j : Fin k} {s t : ℕ}
    (hst : s ≤ t) (hne : c s i ≠ c s j) : c t i ≠ c t j := by
  induction hst with
  | refl => exact hne
  | step _ ih => exact (h _).ne_of_ne ih

/-- Robots closer than 1 stay closer than 1. -/
theorem lt_one_forever (h : ∀ t, CpsStep (c t) (c (t + 1)) (S t) (b t)) {i j : Fin k} {s t : ℕ}
    (hst : s ≤ t) (hd : dist (c s i) (c s j) < 1) : dist (c t i) (c t j) < 1 := by
  induction hst with
  | refl => exact hd
  | step _ ih => exact (h _).lt_one ih.le (Or.inr (Or.inr ih))

/-- **The corner argument (proof of Theorem 1, p. 47), repaired**: an epoch in which the potential
does not fall has no blocked robot at any moment. The corner is the blocked robot farthest from the
origin. -/
theorem quiet_epoch (h : ∀ t, CpsStep (c t) (c (t + 1)) (S t) (b t)) {s u : ℕ}
    (he : RoundEpoch S s u) (hp : pot (c u) = pot (c s)) :
    ∀ r, s ≤ r → r ≤ u → ∀ i, ¬ BlockedAt (c r) i := by
  have hanti := pot_antitone h
  have hconst : ∀ r, s ≤ r → r ≤ u → far (c r) = far (c s) ∧ blk (c r) = blk (c s) := by
    intro r hsr
    induction hsr with
    | refl => exact fun _ => ⟨rfl, rfl⟩
    | @step r hsr ih =>
      intro hru
      have i1 := ih (by omega)
      have a1 : pot (c (r + 1)) ≤ pot (c r) := hanti (Nat.le_succ r)
      have a2 : pot (c r) ≤ pot (c s) := hanti hsr
      have a3 : pot (c u) ≤ pot (c (r + 1)) := hanti hru
      have := (h r).pot.2 (by omega)
      exact ⟨this.1.trans i1.1, this.2.trans i1.2⟩
  have hempty : blk (c s) = ∅ := by
    by_contra hne
    obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image (blk (c s)) (fun i => ‖c s i‖)
      (Finset.nonempty_iff_ne_empty.2 hne)
    have stay : ∀ i ∈ blk (c s), ∀ r, s ≤ r → r ≤ u → c r i = c s i := by
      intro i hi r hsr
      induction hsr with
      | refl => exact fun _ => rfl
      | @step r hsr ih =>
        intro hru
        rw [← ih (by omega)]
        exact (h r).blocked_stays (mem_blk.1 (by rw [(hconst r hsr (by omega)).2]; exact hi))
    have hbu : BlockedAt (c u) q := mem_blk.1 (by rw [(hconst u he.1 le_rfl).2]; exact hq)
    have hb2 := (blocked_iff (nbr_finite (c u) q)).1 hbu
    push Not at hb2
    obtain ⟨_, ⟨⟨j, hj, rfl⟩, hn⟩, hin⟩ := hb2 (-(c u q))
    rw [inner_neg_left] at hin
    have hfar : ‖c u q‖ < ‖c u j‖ := by
      have e := norm_add_sq_real (c u q) (c u j - c u q)
      rw [add_sub_cancel, hn] at e
      nlinarith [norm_nonneg (c u q), norm_nonneg (c u j)]
    have hjb : j ∉ blk (c s) := by
      intro hjb
      have := hmax j hjb
      rw [← stay j hjb u he.1 le_rfl, ← stay q hq u he.1 le_rfl] at this
      linarith
    have hjq : q ≠ j := by rintro rfl; exact lt_irrefl _ hfar
    obtain ⟨r, hsr, hru, hact⟩ := he.2 j
    have hdr : dist (c r j) (c r q) ≤ 1 := by
      by_contra hd
      have h1 : (j, q) ∈ far (c u) := by
        rw [(hconst u he.1 le_rfl).1, ← (hconst r hsr hru.le).1]; exact mem_far.2 hd
      exact mem_far.1 h1 (by rwa [dist_comm])
    have hmv := (h r).moves hact (fun hb => hjb (by
      rw [← (hconst r hsr hru.le).2]; exact mem_blk.2 hb)) hjq hdr
    have := lt_one_forever h (Nat.succ_le_of_lt hru) ((h r).lt_one hdr (Or.inl hmv))
    rw [dist_eq_norm, hn] at this
    exact lt_irrefl _ this
  intro r hsr hru i hb
  have := mem_blk.2 hb
  rw [(hconst r hsr hru).2, hempty] at this
  exact absurd this (Finset.notMem_empty i)

/-- **An attempt** of the pair `i, j`: the two robots share a point that is not blocked, and one of
them is active. -/
def Attempt {k : ℕ} (c : Config k) (S : Set (Fin k)) (i j : Fin k) : Prop :=
  c i = c j ∧ ¬ BlockedAt c i ∧ (i ∈ S ∨ j ∈ S)

/-- The ordered pairs of two robots. -/
def pairs (k : ℕ) : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 ≠ p.2

open Classical in
/-- The number of attempts of a round. -/
def attempts {k : ℕ} (c : Config k) (S : Set (Fin k)) : ℕ :=
  ((pairs k).filter fun p => Attempt c S p.1 p.2).card

/-- A quiet epoch that starts with two robots on one point contains an attempt. -/
theorem exists_attempt (h : ∀ t, CpsStep (c t) (c (t + 1)) (S t) (b t)) {s u : ℕ}
    (he : RoundEpoch S s u) (hq : ∀ r, s ≤ r → r ≤ u → ∀ i, ¬ BlockedAt (c r) i)
    (hn : ¬ IsScattered (c s)) : ∃ r ∈ Finset.Ico s u, 1 ≤ attempts (c r) (S r) := by
  classical
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, c s i = c s j ∧ i ≠ j := by
    unfold IsScattered Function.Injective at hn; push Not at hn; exact hn
  have hex : ∃ r, s ≤ r ∧ (i ∈ S r ∨ j ∈ S r) := by
    obtain ⟨r, h1, -, h3⟩ := he.2 i; exact ⟨r, h1, Or.inl h3⟩
  obtain ⟨hs, ha⟩ := Nat.find_spec hex
  have hlt : Nat.find hex < u := by
    obtain ⟨r, h1, h2, h3⟩ := he.2 i
    exact (Nat.find_min' hex ⟨h1, Or.inl h3⟩).trans_lt h2
  have hco : ∀ r, s ≤ r → r ≤ Nat.find hex → c r i = c r j := by
    intro r hsr
    induction hsr with
    | refl => exact fun _ => hij
    | @step r hsr ih =>
      intro hr
      have hm := Nat.find_min hex (show r < Nat.find hex by omega)
      push Not at hm
      have := hm hsr
      rw [(h r).rest i this.1, (h r).rest j this.2]
      exact ih (by omega)
  refine ⟨Nat.find hex, Finset.mem_Ico.2 ⟨hs, hlt⟩, Finset.card_pos.2 ⟨(i, j), ?_⟩⟩
  exact Finset.mem_filter.2 ⟨by simp [pairs, hne], hco _ hs le_rfl, hq _ hs hlt.le i, ha⟩

/-- **Counting epochs**: while two robots share a point, every epoch lowers the potential or
contains an attempt. -/
theorem epochs_le (hk : 1 ≤ k) (h : ∀ t, CpsStep (c t) (c (t + 1)) (S t) (b t)) :
    ∀ {m s t : ℕ}, EpochsBetween S m s t → (∀ r < t, ¬ IsScattered (c r)) →
      m + pot (c t) ≤ pot (c s) + ∑ r ∈ Finset.Ico s t, attempts (c r) (S r)
  | 0, s, t, he, _ => by
    have : pot (c t) ≤ pot (c s) := pot_antitone h he
    omega
  | m + 1, s, t, ⟨u, he, hrest⟩, hn => by
    have ih := epochs_le hk h hrest hn
    have hut := hrest.le
    have hsu : s < u := by
      obtain ⟨r, h1, h2, -⟩ := he.2 ⟨0, hk⟩; omega
    have hsum := Finset.sum_Ico_consecutive (fun r => attempts (c r) (S r)) hsu.le hut
    have ha : pot (c u) ≤ pot (c s) := pot_antitone h hsu.le
    rcases ha.lt_or_eq with hlt | heq
    · omega
    · obtain ⟨r, hr, h1⟩ := exists_attempt h he (quiet_epoch h he heq) (hn s (by omega))
      have := Finset.single_le_sum (f := fun r => attempts (c r) (S r))
        (fun _ _ => Nat.zero_le _) hr
      omega

/-- A fair schedule has any number of epochs. -/
theorem exists_epochs {S : ℕ → Set (Fin k)} (hf : RoundSchedule.Fair S) :
    ∀ m s, ∃ t, EpochsBetween S m s t
  | 0, s => ⟨s, le_rfl⟩
  | m + 1, s => by
    choose f hf1 hf2 using fun i => hf i s
    obtain ⟨t, ht⟩ := exists_epochs hf m (s + Finset.univ.sup f + 1)
    refine ⟨t, _, ⟨by omega, fun i => ⟨f i, hf1 i, ?_, hf2 i⟩⟩, ht⟩
    have := Finset.le_sup (f := f) (Finset.mem_univ i)
    omega

/-- **The time of a run**: the epochs until the robots are scattered for good are at most the initial
potential plus the number of attempts of the run. -/
theorem lastEpochs_le (hk : 1 ≤ k) (hf : RoundSchedule.Fair S)
    (h : ∀ t, CpsStep (c t) (c (t + 1)) (S t) (b t)) :
    ((lastEpochs S c : ℕ∞) : ℝ≥0∞) ≤
      (pot (c 0) : ℝ≥0∞) + ∑' r, (attempts (c r) (S r) : ℝ≥0∞) := by
  classical
  have key : ∀ {m t : ℕ}, EpochsBetween S m 0 t → (∀ r < t, ¬ IsScattered (c r)) →
      (m : ℝ≥0∞) ≤ (pot (c 0) : ℝ≥0∞) + ∑' r, (attempts (c r) (S r) : ℝ≥0∞) := by
    intro m t he hn
    have h1 := epochs_le hk h he hn
    have h2 : m ≤ pot (c 0) + ∑ r ∈ Finset.Ico 0 t, attempts (c r) (S r) := by omega
    calc (m : ℝ≥0∞) ≤ ((pot (c 0) + ∑ r ∈ Finset.Ico 0 t, attempts (c r) (S r) : ℕ) : ℝ≥0∞) := by
          exact_mod_cast h2
      _ = (pot (c 0) : ℝ≥0∞) + ∑ r ∈ Finset.Ico 0 t, (attempts (c r) (S r) : ℝ≥0∞) := by push_cast; rfl
      _ ≤ _ := by gcongr; exact ENNReal.sum_le_tsum _
  by_cases hex : ∃ T, IsScattered (c T)
  · have hT : ScatteredFrom c (Nat.find hex) := fun t ht i j hij => by
      by_contra hne
      exact ne_forever h ht (fun e => hne (Nat.find_spec hex e)) hij
    have h1 : lastEpochs S c ≤ ((epochsUpTo S (Nat.find hex) : ℕ) : ℕ∞) := iInf₂_le _ hT
    refine le_trans (b := ((epochsUpTo S (Nat.find hex) : ℕ) : ℝ≥0∞)) ?_
      (key (epochsBetween_epochsUpTo S _) fun r hr => Nat.find_min hex hr)
    exact_mod_cast ENat.toENNReal_mono h1
  · push Not at hex
    have : (pot (c 0) : ℝ≥0∞) + ∑' r, (attempts (c r) (S r) : ℝ≥0∞) = ⊤ := by
      by_contra hne
      obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hne
      obtain ⟨t, ht⟩ := exists_epochs hf m 0
      exact absurd (key ht fun r _ => hex r) (not_le.2 hm)
    rw [this]; exact le_top

end Epochs

/-! ## Probability -/

/-- Two given robots draw two given coins with probability 1/4. -/
theorem two_coins {k : ℕ} (t : ℕ) {i j : Fin k} (hij : i ≠ j) (x y : Bool) :
    coinLaw k {ω | ω (t, i, 0) = x ∧ ω (t, j, 0) = y} = 1 / 4 := by
  classical
  have hne : ((t, i, 0) : ℕ × Fin k × ℕ) ≠ (t, j, 0) := by simpa using hij
  let v : ℕ × Fin k × ℕ → Set Bool := fun q => if q = (t, i, 0) then {x} else {y}
  have e : {ω : CoinOutcome k | ω (t, i, 0) = x ∧ ω (t, j, 0) = y} =
      Set.pi (({(t, i, 0), (t, j, 0)} : Finset (ℕ × Fin k × ℕ)) : Set (ℕ × Fin k × ℕ)) v := by
    ext ω
    simp [v, hne.symm]
  rw [e]
  refine (Measure.infinitePi_pi _ (fun q _ => ?_)).trans ?_
  · simp only [v]; split_ifs <;> exact measurableSet_singleton _
  · rw [Finset.prod_pair hne]
    simp only [v, ite_true, hne.symm, ite_false, fairCoin_face]
    rw [one_div, one_div, ← ENNReal.mul_inv (by simp) (by simp)]
    norm_num

/-- Two robots draw different coins with probability 1/2. -/
theorem coins_differ {k : ℕ} (t : ℕ) {i j : Fin k} (hij : i ≠ j) :
    coinLaw k {ω | ω (t, i, 0) ≠ ω (t, j, 0)} = 1 / 2 := by
  have e : {ω : CoinOutcome k | ω (t, i, 0) ≠ ω (t, j, 0)} =
      {ω | ω (t, i, 0) = true ∧ ω (t, j, 0) = false} ∪
        {ω | ω (t, i, 0) = false ∧ ω (t, j, 0) = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    cases ω (t, i, 0) <;> cases ω (t, j, 0) <;> simp
  rw [e, measure_union, two_coins t hij, two_coins t hij]
  · rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
  · rw [Set.disjoint_left]
    rintro ω ⟨h1, -⟩ ⟨h2, -⟩
    rw [h1] at h2; exact absurd h2 (by decide)
  · measurability

/-- CPS reads one coin per cycle. -/
theorem cps_oneBit : OneBit cps.prog := fun v x y h => cps.reads v x y fun b hb => by
  have : b = 0 := Nat.lt_one_iff.1 hb
  rw [this, h]

section Run

variable {w : LimitedWorld} {adv : AdaptAdv w.n}

/-- No robot is crashed, so the active robots are the scheduled ones. -/
theorem active_eq (h : Allowed cps w adv) (ω : CoinOutcome w.n) (t : ℕ) :
    adv.active ω t = adv.sched ω t := by
  have h0 := h.2.2.1 ω t
  rw [Nat.le_zero, Set.ncard_eq_zero (Set.toFinite _)] at h0
  unfold AdaptAdv.active
  rw [h0, Set.sdiff_empty]

/-- Every round of an allowed run is a round of CPS. -/
theorem run_step (h : Allowed cps w adv) (ω : CoinOutcome w.n) (t : ℕ) :
    CpsStep (runOf cps w adv ω t) (runOf cps w adv ω (t + 1)) (adv.sched ω t)
      (fun i => ω (t, i, 0)) := by
  rw [← active_eq h]; exact cps_step w.start adv h.2.1 ω t

/-- The event that the pair `i, j` has an attempt in round `t`. -/
def attemptAt (w : LimitedWorld) (adv : AdaptAdv w.n) (i j : Fin w.n) (t : ℕ) :
    Set (CoinOutcome w.n) :=
  {ω | Attempt (runOf cps w adv ω t) (adv.sched ω t) i j}

/-- An attempt is known before the coins of the round. -/
theorem attempt_factor (h : Allowed cps w adv) (i j : Fin w.n) (t : ℕ) :
    ∃ G : Set (Fin t × Fin w.n → Bool), attemptAt w adv i j t = pastBits t ⁻¹' G := by
  have hb : BitBefore fun ω t => Attempt (runOf cps w adv ω t) (adv.sched ω t) i j := by
    intro t ω ω' hp
    obtain ⟨h1, h2, -⟩ := run_bitPast cps_oneBit h.2.2.2 t ω ω' hp
    show Attempt (adaptRun _ _ _ _ _ ω t) _ i j = Attempt (adaptRun _ _ _ _ _ ω' t) _ i j
    rw [h1, h2]
  obtain ⟨g, hg⟩ := hb.factor t
  refine ⟨{x | g x}, ?_⟩
  ext ω
  exact iff_of_eq (hg ω)

/-- An attempt is a measurable event. -/
theorem measurable_attemptAt (h : Allowed cps w adv) (i j : Fin w.n) (t : ℕ) :
    MeasurableSet (attemptAt w adv i j t) := by
  obtain ⟨G, hG⟩ := attempt_factor h i j t
  rw [hG]
  exact measurable_pastBits t (Set.toFinite G).measurableSet

/-- Half of the attempts, in probability, come with different coins. -/
theorem attempt_half (h : Allowed cps w adv) {i j : Fin w.n} (hij : i ≠ j) (t : ℕ) :
    coinLaw w.n (attemptAt w adv i j t) =
      2 * coinLaw w.n (attemptAt w adv i j t ∩ {ω | ω (t, i, 0) ≠ ω (t, j, 0)}) := by
  obtain ⟨G, hG⟩ := attempt_factor h i j t
  have hi := (indepFun_iff_measure_inter_preimage_eq_mul.1 (indep_past_now (k := w.n) t)) G
    {x | x i ≠ x j} (Set.toFinite G).measurableSet (Set.toFinite _).measurableSet
  have hd : (nowBits t ⁻¹' {x : Fin w.n → Bool | x i ≠ x j}) =
      {ω : CoinOutcome w.n | ω (t, i, 0) ≠ ω (t, j, 0)} := rfl
  rw [hd] at hi
  rw [hG, hi, coins_differ t hij, mul_comm, mul_assoc, one_div,
    ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

/-- **A pair has at most 2 attempts in expectation**: each attempt separates the pair for good with
probability at least 1/2. -/
theorem sum_attempts_le (h : Allowed cps w adv) {i j : Fin w.n} (hij : i ≠ j) :
    ∑' t, coinLaw w.n (attemptAt w adv i j t) ≤ 2 := by
  have hm : ∀ t, MeasurableSet (attemptAt w adv i j t ∩ {ω | ω (t, i, 0) ≠ ω (t, j, 0)}) :=
    fun t => (measurable_attemptAt h i j t).inter
      (measurable_nowBits t (Set.toFinite {x : Fin w.n → Bool | x i ≠ x j}).measurableSet)
  have key : ∀ s t, s < t →
      Disjoint (attemptAt w adv i j s ∩ {ω | ω (s, i, 0) ≠ ω (s, j, 0)})
        (attemptAt w adv i j t ∩ {ω | ω (t, i, 0) ≠ ω (t, j, 0)}) := by
    intro s t hst
    rw [Set.disjoint_left]
    rintro ω ⟨⟨h1, h2, h3⟩, h4⟩ ⟨⟨h5, -⟩, -⟩
    exact ne_forever (run_step h ω) (Nat.succ_le_of_lt hst)
      ((run_step h ω s).separates hij h1 h2 h3 h4) h5
  have hd : Pairwise (Function.onFun Disjoint fun t =>
      attemptAt w adv i j t ∩ {ω | ω (t, i, 0) ≠ ω (t, j, 0)}) := by
    intro s t hst
    rcases lt_or_gt_of_ne hst with h' | h'
    · exact key s t h'
    · exact (key t s h').symm
  simp only [attempt_half h hij]
  rw [ENNReal.tsum_mul_left, ← measure_iUnion hd hm]
  calc 2 * coinLaw w.n (⋃ t, _) ≤ 2 * 1 := by gcongr; exact prob_le_one
    _ = 2 := mul_one 2

/-- The number of attempts of the run. -/
def allAttempts (w : LimitedWorld) (adv : AdaptAdv w.n) (ω : CoinOutcome w.n) : ℝ≥0∞ :=
  ∑' t, (attempts (runOf cps w adv ω t) (adv.sched ω t) : ℝ≥0∞)

/-- The number of attempts of a round, as a sum of indicators. -/
theorem attempts_eq (ω : CoinOutcome w.n) (t : ℕ) :
    (attempts (runOf cps w adv ω t) (adv.sched ω t) : ℝ≥0∞) =
      ∑ p ∈ pairs w.n, (attemptAt w adv p.1 p.2 t).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
  classical
  unfold attempts
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : Attempt (runOf cps w adv ω t) (adv.sched ω t) p.1 p.2
  · rw [Set.indicator_of_mem (show ω ∈ attemptAt w adv p.1 p.2 t from hp)]; simp [hp]
  · rw [Set.indicator_of_notMem (show ω ∉ attemptAt w adv p.1 p.2 t from hp)]; simp [hp]

/-- The number of attempts of a round is measurable. -/
theorem measurable_attempts (h : Allowed cps w adv) (t : ℕ) :
    Measurable fun ω => (attempts (runOf cps w adv ω t) (adv.sched ω t) : ℝ≥0∞) := by
  simp only [attempts_eq]
  exact Finset.measurable_sum _ fun p _ =>
    measurable_const.indicator (measurable_attemptAt h p.1 p.2 t)

/-- **At most `2 n²` attempts in expectation**, over all pairs of robots. -/
theorem expected_attempts (h : Allowed cps w adv) :
    ∫⁻ ω, allAttempts w adv ω ∂(coinLaw w.n) ≤ ((2 * w.n ^ 2 : ℕ) : ℝ≥0∞) := by
  unfold allAttempts
  rw [lintegral_tsum fun t => (measurable_attempts h t).aemeasurable]
  have e : ∀ t, ∫⁻ ω, (attempts (runOf cps w adv ω t) (adv.sched ω t) : ℝ≥0∞) ∂(coinLaw w.n) =
      ∑ p ∈ pairs w.n, coinLaw w.n (attemptAt w adv p.1 p.2 t) := by
    intro t
    simp only [attempts_eq]
    rw [lintegral_finsetSum _ fun p _ =>
      measurable_const.indicator (measurable_attemptAt h p.1 p.2 t)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [lintegral_indicator_const (measurable_attemptAt h p.1 p.2 t), one_mul]
  simp only [e]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  calc ∑ p ∈ pairs w.n, ∑' t, coinLaw w.n (attemptAt w adv p.1 p.2 t)
      ≤ ∑ _p ∈ pairs w.n, (2 : ℝ≥0∞) :=
        Finset.sum_le_sum fun p hp => sum_attempts_le h (Finset.mem_filter.1 hp).2
    _ = ((pairs w.n).card * 2 : ℕ) := by simp
    _ ≤ _ := by
      have := Finset.card_le_univ (pairs w.n)
      simp only [Fintype.card_prod, Fintype.card_fin] at this
      exact_mod_cast (by nlinarith : (pairs w.n).card * 2 ≤ 2 * w.n ^ 2)

/-- The epochs of a run until it is scattered for good. -/
theorem run_time (hn : 1 ≤ w.n) (h : Allowed cps w adv) (ω : CoinOutcome w.n) :
    ((lastEpochs (adv.sched ω) (runOf cps w adv ω) : ℕ∞) : ℝ≥0∞) ≤
      (pot w.start : ℝ≥0∞) + allAttempts w adv ω :=
  lastEpochs_le hn (h.1 ω).1 (run_step h ω)

end Run

/-! ## Theorem 1 without its time bound, and the bound `O(n²)` -/

/-- Adjacency in the visibility graph. -/
theorem adj_iff {k : ℕ} (c : Config k) (i j : Fin k) :
    (visibilityGraph 1 c).Adj i j ↔ i ≠ j ∧ dist (c i) (c j) ≤ 1 := by
  rw [visibilityGraph, SimpleGraph.fromRel_adj]
  unfold SeesLimited
  rw [dist_comm (c j) (c i), or_self]

/-- **CPS is conservative** (Theorem 1, first half, p. 47): in every allowed run, whatever the coins,
no edge of the visibility graph is ever lost. -/
theorem cps_conservative {w : LimitedWorld} {adv : AdaptAdv w.n} (h : Allowed cps w adv)
    (ω : CoinOutcome w.n) (t : ℕ) :
    visibilityGraph 1 (runOf cps w adv ω t) ≤ visibilityGraph 1 (runOf cps w adv ω (t + 1)) := by
  intro i j hij
  rw [adj_iff] at hij ⊢
  exact ⟨hij.1, (run_step h ω t).le_one hij.2⟩

/-- CPS preserves connectivity in every allowed run, whatever the coins. -/
theorem cps_connected {w : LimitedWorld} (hw : w.Admitted) {adv : AdaptAdv w.n}
    (h : Allowed cps w adv) (ω : CoinOutcome w.n) (t : ℕ) :
    (visibilityGraph 1 (runOf cps w adv ω t)).Connected := by
  induction t with
  | zero => exact hw.2
  | succ t ih => exact ih.mono (cps_conservative h ω t)

/-- **CPS achieves connectivity-preserving scattering with probability 1** from every start with a
connected visibility graph, against every allowed adversary (Theorem 1, p. 47, without its time
bound). -/
theorem cps_solves {w : LimitedWorld} (hw : w.Admitted) : SolvesLimited cps w := by
  intro adv h
  have hm : Measurable (allAttempts w adv) :=
    Measurable.tsum fun t => measurable_attempts h t
  have hfin : ∀ᵐ ω ∂(coinLaw w.n), allAttempts w adv ω < ⊤ :=
    ae_lt_top hm (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (expected_attempts h))
  refine ⟨{ω | allAttempts w adv ω < ⊤}, measurableSet_lt hm measurable_const, ?_, fun ω hω =>
    ⟨?_, cps_connected hw h ω⟩⟩
  · rw [← prob_compl_eq_zero_iff (measurableSet_lt hm measurable_const)]
    exact ae_iff.1 hfin
  · by_contra hno
    push Not at hno
    have h1 : lastEpochs (adv.sched ω) (runOf cps w adv ω) = ⊤ :=
      iInf₂_eq_top.2 fun T hT => absurd hT (hno T)
    have h2 := run_time hw.1 h ω
    rw [h1, ENat.toENNReal_top, top_le_iff, ENNReal.add_eq_top] at h2
    rcases h2 with h2 | h2
    · exact ENNReal.natCast_ne_top _ h2
    · exact (ne_of_lt hω) h2

/-- **CPS scatters for good within `5 n²` expected epochs**, from every start with a connected
visibility graph, against every allowed adversary. This is weaker than the `O(n)` of Theorem 1. -/
theorem cps_time_quadratic {w : LimitedWorld} (hw : w.Admitted) : ExpTimeLe cps w (5 * w.n ^ 2) := by
  intro adv h
  calc ∫⁻ ω, ((lastEpochs (adv.sched ω) (runOf cps w adv ω) : ℕ∞) : ℝ≥0∞) ∂(coinLaw w.n)
      ≤ ∫⁻ ω, ((pot w.start : ℝ≥0∞) + allAttempts w adv ω) ∂(coinLaw w.n) :=
        lintegral_mono fun ω => run_time hw.1 h ω
    _ = (pot w.start : ℝ≥0∞) + ∫⁻ ω, allAttempts w adv ω ∂(coinLaw w.n) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ((w.n + 2 * w.n ^ 2 : ℕ) : ℝ≥0∞) + ((2 * w.n ^ 2 : ℕ) : ℝ≥0∞) := by
        gcongr
        · exact_mod_cast pot_le w.start
        · exact expected_attempts h
    _ ≤ ((5 * w.n ^ 2 : ℕ) : ℝ≥0∞) := by
        have := hw.1
        exact_mod_cast (by nlinarith : w.n + 2 * w.n ^ 2 + 2 * w.n ^ 2 ≤ 5 * w.n ^ 2)

/-! ## The rows at the model -/

/-- The time measure of the model is bounded for CPS and is at most `5 n²`. -/
theorem cps_model_time {w : LimitedWorld} (hw : w.Admitted) :
    model_limited_coins.timeBounded cps w ∧ model_limited_coins.time cps w ≤ 5 * w.n ^ 2 :=
  ⟨⟨_, cps_time_quadratic hw⟩, Nat.sInf_le (cps_time_quadratic hw)⟩

/-- The survey's row with the bound that is proved here: CPS, 0 colours, 0 bits of memory, time
`O(n²)`. -/
theorem claimT_quadratic : ClaimT model_limited_coins Bound.finite (Bound.atMost (fun _ => 0))
    (Bound.atMost (fun _ => 0)) (Bound.bigO fun w => model_limited_coins.size w ^ 2) :=
  ⟨cps, 0, ⟨gathered 2, gathered_admitted one_le_two, trivial⟩, fun _ _ => le_rfl,
    fun _ _ => le_rfl, ⟨⟨5, fun _ hw => (cps_model_time hw.1).2.trans (Nat.le_add_right _ _)⟩,
      fun _ hw => (cps_model_time hw.1).1⟩, fun _ hw => cps_solves hw.1⟩

/-- **Row `obligation_Izumi2018Connectivity_limited_0`** at the model, by CPS. The row leaves the time
`finite`; see `cps_time_quadratic` for the bound proved, and `TheoremOneTime`, `TheoremTwoTime` for the
bounds of the source, STATED ONLY. -/
theorem obligation_Izumi2018Connectivity_limited_0_at_model :
    Claims.scattering.obligation_Izumi2018Connectivity_limited_0
      model_limited_coins model_limited_coins_assumptions :=
  ⟨cps, 0, ⟨gathered 2, gathered_admitted one_le_two, trivial⟩, fun _ _ => le_rfl, trivial, trivial,
    fun _ hw => cps_solves hw.1⟩

/-- **Row `obligation_optimal_colours_limited`** at the model: 0 colours. The lower half is empty at
0. -/
theorem obligation_optimal_colours_limited_at_model :
    Claims.scattering.obligation_optimal_colours_limited
      model_limited_coins model_limited_coins_assumptions :=
  ⟨obligation_Izumi2018Connectivity_limited_0_at_model,
    fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩⟩

end

end MobilityMatters.Survey.Scattering.LimitedCoins
