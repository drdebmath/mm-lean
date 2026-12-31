module

public import MobilityMatters.Survey.Gathering.NakaiRule
public import MobilityMatters.Plane.CommonTargetContraction
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

/-!
# Nakai et al., three robots: the triangle phase terminates

`proof/gathering-lights-async.md` §8.  The source's Theorem 2 only shows that a real-valued
lexicographic potential strictly decreases in every simulated round of ElectOneLDS, which does not
give termination.  For three robots: the natural potential
`Φ = 2 ⌈2 · minDist⌉ + [equilateral]` strictly drops in every simulated round that does not put the
robots on one line (`tri_round`).
-/

namespace MobilityMatters.Survey.Gathering.Nakai

open Classical MobilityMatters.Plane

/-! ## The edges of the triangle -/

/-- The three pairwise distances, as edges `0 → 1`, `1 → 2`, `2 → 0`. -/
noncomputable def dd (cf : Cf) (i : Fin 3) : ℝ := dist (cf i).1 (cf (i + 1)).1

/-- The minimum pairwise distance. -/
noncomputable def minD (cf : Cf) : ℝ := min (dd cf 0) (min (dd cf 1) (dd cf 2))

theorem minD_le (cf : Cf) (i : Fin 3) : minD cf ≤ dd cf i := by
  unfold minD; fin_cases i <;> simp

theorem minD_eq (cf : Cf) : ∃ i, dd cf i = minD cf := by
  unfold minD
  rcases le_total (dd cf 0) (min (dd cf 1) (dd cf 2)) with h | h
  · exact ⟨0, (min_eq_left h).symm⟩
  · rw [min_eq_right h]
    rcases le_total (dd cf 1) (dd cf 2) with h' | h'
    · exact ⟨1, (min_eq_left h').symm⟩
    · exact ⟨2, (min_eq_right h').symm⟩

/-- Every edge of the triangle is one of the pairwise distances, and conversely. -/
theorem len_eq (cf : Cf) (i : Fin 3) :
    len cf i = if 0 < orient (cf 0).1 (cf 1).1 (cf 2).1 then dd cf i else dd cf (i - 1) := by
  unfold len nx dd
  split_ifs with h
  · rfl
  · rw [dist_comm]; congr 2; fin_cases i <;> rfl

theorem minD_le_len (cf : Cf) (i : Fin 3) : minD cf ≤ len cf i := by
  rw [len_eq]; split_ifs <;> exact minD_le _ _

theorem exists_len_minD (cf : Cf) : ∃ i, len cf i = minD cf := by
  obtain ⟨j, hj⟩ := minD_eq cf
  by_cases h : 0 < orient (cf 0).1 (cf 1).1 (cf 2).1
  · exact ⟨j, by rw [len_eq, if_pos h, hj]⟩
  · exact ⟨j + 1, by rw [len_eq, if_neg h, add_sub_cancel_right, hj]⟩

theorem isMinE_iff (cf : Cf) (i : Fin 3) : IsMinE cf i ↔ len cf i = minD cf := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := exists_len_minD cf
    exact le_antisymm (hj ▸ h j) (minD_le_len cf i)
  · intro h j; rw [h]; exact minD_le_len cf j

theorem nx_pv (cf : Cf) (i : Fin 3) : nx cf (pv cf i) = i := by
  unfold nx pv; split_ifs <;> simp

theorem pv_ne (cf : Cf) (i : Fin 3) : pv cf i ≠ i := by
  unfold pv; split_ifs <;> fin_cases i <;> decide

theorem pv_inj (cf : Cf) {a b : Fin 3} (h : pv cf a = pv cf b) : a = b := by
  have := congrArg (nx cf) h; rwa [nx_pv, nx_pv] at this

/-- The third edge: every edge other than `a` and `b` (with `a ≠ b`). -/
theorem fin3_third {a b c : Fin 3} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (d : Fin 3) :
    d = a ∨ d = b ∨ d = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

/-- **One contracted edge**: two contracted edges coincide. -/
theorem chosen_unique (cf : Cf) {a b : Fin 3} (ha : Chosen cf a) (hb : Chosen cf b) : a = b := by
  by_contra hab
  have hpa : pv cf a ≠ b := fun h => ha.2 (h ▸ hb.1)
  have hpb : pv cf b ≠ a := fun h => hb.2 (h ▸ ha.1)
  -- `pv a` and `pv b` are both the third edge
  have h1 := fin3_third hab (pv_ne cf a) hpa (pv cf b)
  rcases h1 with h | h | h
  · exact hpb h
  · exact pv_ne cf b h
  · exact hab (pv_inj cf h.symm)

/-- The destination of an enabled robot, off the equilateral case: the vertex across the
contracted minimum edge, at the minimum distance. -/
theorem electDest_enabled (cf : Cf) (hE : ¬ Equi cf) {i : Fin 3}
    (hen : electDest cf i ≠ (cf i).1) :
    Chosen cf (pv cf i) ∧ electDest cf i = (cf (pv cf i)).1 ∧
      dist (cf i).1 (electDest cf i) = minD cf := by
  unfold electDest at hen ⊢
  rw [if_neg hE] at hen ⊢
  by_cases hc : Chosen cf (pv cf i)
  · rw [if_pos hc]
    refine ⟨hc, rfl, ?_⟩
    have h := (isMinE_iff cf _).1 hc.1
    unfold len at h
    rw [nx_pv, dist_comm] at h
    exact h
  · rw [if_neg hc] at hen; exact absurd rfl hen

/-- Off the equilateral case, at most one robot is enabled. -/
theorem enabled_unique (cf : Cf) (hE : ¬ Equi cf) {i j : Fin 3}
    (hi : electDest cf i ≠ (cf i).1) (hj : electDest cf j ≠ (cf j).1) : i = j :=
  pv_inj cf (chosen_unique cf (electDest_enabled cf hE hi).1 (electDest_enabled cf hE hj).1)

/-! ## The potential -/

/-- The triangle is equilateral iff its three pairwise distances are equal. -/
theorem equi_iff (cf : Cf) : Equi cf ↔ dd cf 0 = dd cf 1 ∧ dd cf 1 = dd cf 2 := by
  unfold Equi
  rw [len_eq, len_eq, len_eq]
  split_ifs
  · rfl
  · rw [show (0 : Fin 3) - 1 = 2 by decide, show (1 : Fin 3) - 1 = 0 by decide,
      show (2 : Fin 3) - 1 = 1 by decide]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h2.symm.trans h1.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨(h1.trans h2).symm, h1⟩

/-- The potential of the triangle phase. -/
noncomputable def phi (cf : Cf) : ℕ := 2 * ⌈2 * minD cf⌉₊ + if Equi cf then 1 else 0

/-- The minimum distance is at most the distance of any two robots. -/
theorem minD_le_pair (cf : Cf) {a b : Fin 3} (hab : a ≠ b) : minD cf ≤ dist (cf a).1 (cf b).1 := by
  fin_cases a <;> fin_cases b <;> simp at hab
  all_goals first
    | exact minD_le cf 0 | exact minD_le cf 1 | exact minD_le cf 2
    | (rw [dist_comm]; exact minD_le cf 0) | (rw [dist_comm]; exact minD_le cf 1)
    | (rw [dist_comm]; exact minD_le cf 2)

/-- Two robots on one point: the three are on one line. -/
theorem onLine_of_eq (cf : Cf) {a b : Fin 3} (hab : a ≠ b) (h : (cf a).1 = (cf b).1) : OnLine cf := by
  unfold OnLine orient cross
  fin_cases a <;> fin_cases b <;> simp at hab <;> simp_all <;> ring

theorem ceil_two_step {D D' : ℝ} (h0 : 0 ≤ D') (h : D' + 1 ≤ D) :
    ⌈2 * D'⌉₊ + 2 ≤ ⌈2 * D⌉₊ := by
  have h1 : ⌈2 * D' + 2⌉₊ ≤ ⌈2 * D⌉₊ := Nat.ceil_mono (by linarith)
  have h2 : ⌈2 * D' + 2⌉₊ = ⌈2 * D'⌉₊ + 2 := by
    have := Nat.ceil_add_natCast (show (0 : ℝ) ≤ 2 * D' by linarith) 2
    simpa using this
  omega

theorem ceil_half_step {D D' : ℝ} (h0 : 0 ≤ D') (h : D' + 1 / 2 ≤ D) :
    ⌈2 * D'⌉₊ + 1 ≤ ⌈2 * D⌉₊ := by
  have h1 : ⌈2 * D' + 1⌉₊ ≤ ⌈2 * D⌉₊ := Nat.ceil_mono (by linarith)
  have h2 : ⌈2 * D' + 1⌉₊ = ⌈2 * D'⌉₊ + 1 := by
    have := Nat.ceil_add_natCast (show (0 : ℝ) ≤ 2 * D' by linarith) 1
    simpa using this
  omega

theorem minD_nonneg (cf : Cf) : 0 ≤ minD cf := by
  unfold minD dd; simp only [le_min_iff]; exact ⟨dist_nonneg, dist_nonneg, dist_nonneg⟩

/-! ## The equilateral triangle -/

theorem inner_self' (v : P) : inner ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v

/-- **The equilateral triangle around its centre**: `‖wᵢ‖² = D²/3`, `⟪wᵢ, wⱼ⟫ = -D²/6`. -/
theorem equi_alg (cf : Cf) (hE : Equi cf) (i j : Fin 3) :
    inner ℝ ((cf i).1 - centroid cf) ((cf j).1 - centroid cf) =
      if i = j then minD cf ^ 2 / 3 else -(minD cf ^ 2 / 6) := by
  obtain ⟨h01, h12⟩ := (equi_iff cf).1 hE
  have hD : minD cf = dd cf 0 := by unfold minD; rw [← h12, ← h01]; simp
  set w : Fin 3 → P := fun i => (cf i).1 - centroid cf with hw
  have hsum : w 2 = -(w 0) - w 1 := by
    simp only [hw, centroid]
    have : (cf 2).1 - (1 / 3 : ℝ) • ((cf 0).1 + (cf 1).1 + (cf 2).1) =
        -((cf 0).1 - (1 / 3 : ℝ) • ((cf 0).1 + (cf 1).1 + (cf 2).1)) -
          ((cf 1).1 - (1 / 3 : ℝ) • ((cf 0).1 + (cf 1).1 + (cf 2).1)) := by module
    exact this
  have e0 : dd cf 0 ^ 2 = inner ℝ (w 0 - w 1) (w 0 - w 1) := by
    rw [inner_self', dd, dist_eq_norm]; congr 2; all_goals (try simp [hw])
  have e1 : dd cf 1 ^ 2 = inner ℝ (w 1 - w 2) (w 1 - w 2) := by
    rw [inner_self', dd, dist_eq_norm]; congr 2; all_goals (try simp [hw])
  have e2 : dd cf 2 ^ 2 = inner ℝ (w 2 - w 0) (w 2 - w 0) := by
    rw [inner_self', dd, dist_eq_norm]; congr 2; all_goals (try simp [hw]) <;> rfl
  rw [hsum] at e1 e2
  simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right,
    real_inner_comm (w 1) (w 0)] at e0 e1 e2
  rw [← h01] at e1; rw [← h12, ← h01] at e2
  have ha : inner ℝ (w 0) (w 0) = dd cf 0 ^ 2 / 3 := by linarith
  have hb : inner ℝ (w 1) (w 1) = dd cf 0 ^ 2 / 3 := by linarith
  have hx : inner ℝ (w 1) (w 0) = -(dd cf 0 ^ 2 / 6) := by linarith
  have hx' : inner ℝ (w 0) (w 1) = -(dd cf 0 ^ 2 / 6) := by rw [real_inner_comm]; exact hx
  have ha' : ‖w 0‖ ^ 2 = dd cf 0 ^ 2 / 3 := by rw [← inner_self']; exact ha
  have hb' : ‖w 1‖ ^ 2 = dd cf 0 ^ 2 / 3 := by rw [← inner_self']; exact hb
  have h02 : inner ℝ (w 0) (w 2) = -(dd cf 0 ^ 2 / 6) := by
    rw [hsum]; simp only [inner_sub_right, inner_neg_right]; linarith
  have h20 : inner ℝ (w 2) (w 0) = -(dd cf 0 ^ 2 / 6) := by rw [real_inner_comm]; exact h02
  have h12' : inner ℝ (w 1) (w 2) = -(dd cf 0 ^ 2 / 6) := by
    rw [hsum]; simp only [inner_sub_right, inner_neg_right]; linarith
  have h21 : inner ℝ (w 2) (w 1) = -(dd cf 0 ^ 2 / 6) := by rw [real_inner_comm]; exact h12'
  have h22 : inner ℝ (w 2) (w 2) = dd cf 0 ^ 2 / 3 := by
    rw [hsum]; simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right]
    linarith
  have h22' : ‖w 2‖ ^ 2 = dd cf 0 ^ 2 / 3 := by rw [← inner_self']; exact h22
  rw [hD]
  show inner ℝ (w i) (w j) = _
  fin_cases i <;> fin_cases j <;> simp only [hsum, inner_sub_left, inner_sub_right,
    inner_neg_left, inner_neg_right, real_inner_comm (w 1) (w 0)] <;> norm_num <;>
    linarith [ha, hb, hx, hx', ha', hb', h02, h20, h12', h21, h22, h22']

/-- A move towards a point `c`: the stop is `c + μ (p - c)`, at `c` or at least `1` from `p`. -/
theorem toward (p c : P) (τ : ℝ) :
    ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ 1 ∧ stopPoint p c τ 1 = c + μ • (p - c) ∧
      (μ = 0 ∨ 1 ≤ (1 - μ) * ‖p - c‖) := by
  by_cases hpc : p = c
  · subst hpc
    refine ⟨0, le_rfl, zero_le_one, ?_, Or.inl rfl⟩
    rw [stopPoint_eq_target_of_dist_le one_pos (by simp)]; simp
  have hseg := stopPoint_mem_segment p c τ 1
  rw [segment_eq_image'] at hseg
  obtain ⟨θ, ⟨h0, h1⟩, hθ⟩ := hseg
  refine ⟨1 - θ, by linarith, by linarith, ?_, ?_⟩
  · rw [← hθ]; module
  · rcases stopPoint_reaches_or_far p c τ 1 with h | h
    · left
      rw [← hθ] at h
      simp only at h
      have h' : (θ - 1) • (c - p) = 0 := by
        have : p + θ • (c - p) - c = (θ - 1) • (c - p) := by module
        rw [← this, h, sub_self]
      rcases smul_eq_zero.1 h' with h'' | h''
      · linarith
      · exact absurd (sub_eq_zero.1 h'').symm hpc
    · right
      rw [← hθ, dist_eq_norm] at h
      have : p - (p + θ • (c - p)) = -(θ • (c - p)) := by module
      rw [this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0] at h
      rw [show 1 - (1 - θ) = θ by ring, norm_sub_rev]; exact h

/-- The squared distance of two robots on their rays towards the centre. -/
theorem dist_rays (c u v : P) (μ ν : ℝ) :
    dist (c + μ • u) (c + ν • v) ^ 2 =
      μ ^ 2 * inner ℝ u u - 2 * (μ * ν) * inner ℝ u v + ν ^ 2 * inner ℝ v v := by
  rw [dist_eq_norm, ← inner_self']
  have : c + μ • u - (c + ν • v) = μ • u - ν • v := by module
  rw [this]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm u v]
  ring

/-! ## The round lemma -/

theorem not_equi_aux {r2 a b : ℝ} (hr : 0 < r2) (ha : 0 ≤ a) (hb : 0 ≤ b) (hb0 : b ≠ 0)
    (h : r2 * a ^ 2 = r2 * (a ^ 2 + b ^ 2 + a * b)) : False := by
  have h1 : b * (b + a) = 0 := by
    have : r2 * (b * (b + a)) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  rcases mul_eq_zero.1 h1 with h | h
  · exact hb0 h
  · exact hb0 (by linarith)

/-- In an equilateral triangle every pair of robots is at the common distance. -/
theorem pair_eq_dd (cf : Cf) (hE : Equi cf) {a b : Fin 3} (hab : a ≠ b) :
    dist (cf a).1 (cf b).1 = dd cf 0 := by
  obtain ⟨e01, e12⟩ := (equi_iff cf).1 hE
  have e2 : dd cf 2 = dd cf 0 := (e01.trans e12).symm
  fin_cases a <;> fin_cases b <;> simp at hab
  all_goals first
    | exact rfl | (exact e01.symm) | (exact e2)
    | (rw [dist_comm]; exact rfl) | (rw [dist_comm]; exact e01.symm) | (rw [dist_comm]; exact e2)

theorem third (a : Fin 3) : a ≠ a + 1 ∧ a ≠ a + 2 ∧ a + 1 ≠ a + 2 := by
  fin_cases a <;> decide

/-- **One simulated round of ElectOneLDS on three robots** (a nonempty set of enabled robots
moves, each stopped non-rigidly): the robots end on one line, or the potential `phi` drops. -/
theorem tri_round (cf : Cf) (y : Fin 3 → P)
    (hy : ∀ i, y i = (cf i).1 ∨
      (electDest cf i ≠ (cf i).1 ∧ ∃ τ, y i = stopPoint (cf i).1 (electDest cf i) τ 1))
    (hmove : ∃ i, y i ≠ (cf i).1) :
    OnLine (fun i => (y i, (cf i).2)) ∨ phi (fun i => (y i, (cf i).2)) < phi cf := by
  set cf' : Cf := fun i => (y i, (cf i).2) with hcf'
  have hD'0 := minD_nonneg cf'
  by_cases hE : Equi cf
  · -- the equilateral triangle: everybody heads for the centre
    set c := centroid cf with hc
    set D := minD cf with hDdef
    have hdest : ∀ j, electDest cf j = c := fun j => by simp [electDest, hE, hc]
    have hw : ∀ a b, inner ℝ ((cf a).1 - c) ((cf b).1 - c) = if a = b then D ^ 2 / 3 else -(D ^ 2 / 6) :=
      fun a b => equi_alg cf hE a b
    have hμ : ∀ j, ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ 1 ∧ y j = c + μ • ((cf j).1 - c) ∧
        (μ = 1 ∨ μ = 0 ∨ 1 ≤ (1 - μ) * ‖(cf j).1 - c‖) ∧ (y j ≠ (cf j).1 → μ ≠ 1) := by
      intro j
      rcases hy j with h | ⟨-, τ, h⟩
      · refine ⟨1, zero_le_one, le_rfl, by rw [h]; module, Or.inl rfl, fun h' => absurd h h'⟩
      · rw [hdest] at h
        obtain ⟨μ, h0, h1, he, hor⟩ := toward (cf j).1 c τ
        refine ⟨μ, h0, h1, by rw [h, he], Or.inr hor, fun hne h1' => hne ?_⟩
        rw [h, he, h1']; module
    choose μ hμ0 hμ1 hμy hμc hμm using hμ
    have hdist : ∀ a b, a ≠ b → dist (y a) (y b) ^ 2 = D ^ 2 / 3 * (μ a ^ 2 + μ b ^ 2 + μ a * μ b) := by
      intro a b hab
      rw [hμy a, hμy b, dist_rays, hw, hw, hw, if_pos rfl, if_pos rfl, if_neg hab]; ring
    obtain ⟨i, hi⟩ := hmove
    have hμi : μ i ≠ 1 := hμm i hi
    have hnorm : ‖(cf i).1 - c‖ ^ 2 = D ^ 2 / 3 := by rw [← inner_self', hw, if_pos rfl]
    have hpos : 0 < D ^ 2 / 3 := by
      rw [← hnorm]
      have : (cf i).1 - c ≠ 0 := by
        intro h0; apply hi; rw [hμy i, h0, smul_zero, add_zero]
        exact (sub_eq_zero.1 h0).symm
      positivity
    by_cases hz2 : ∃ a b, a ≠ b ∧ μ a = 0 ∧ μ b = 0
    · left
      obtain ⟨a, b, hab, ha, hb⟩ := hz2
      exact onLine_of_eq cf' hab (by show y a = y b; rw [hμy a, hμy b, ha, hb]; simp)
    push_neg at hz2
    right
    have hphi : phi cf = 2 * ⌈2 * D⌉₊ + 1 := by simp [phi, hE, hDdef]
    by_cases hz : ∃ a, μ a = 0
    · obtain ⟨a, ha⟩ := hz
      have hb : ∀ b, b ≠ a → μ b ≠ 0 := fun b hba hb => hz2 a b (Ne.symm hba) ha hb
      -- the new minimum distance is at most the old one
      obtain ⟨t1, t2, t12⟩ := third a
      have hle : minD cf' ≤ D := by
        have h1 := minD_le_pair cf' t1
        have hm1 := hμ1 (a + 1); have hm0 := hμ0 (a + 1)
        have hsq : μ (a + 1) ^ 2 ≤ 1 := by nlinarith
        have h2 : dist (y a) (y (a + 1)) ^ 2 ≤ D ^ 2 := by
          rw [hdist a (a + 1) t1, ha]
          nlinarith [sq_nonneg D]
        have hD0 : 0 ≤ D := minD_nonneg cf
        have : dist (y a) (y (a + 1)) ≤ D := by nlinarith [dist_nonneg (x := y a) (y := y (a + 1))]
        exact h1.trans this
      -- and the triangle is no longer equilateral
      have hne : ¬ Equi cf' := by
        intro hE'
        have e1 := pair_eq_dd cf' hE' t1
        have e2 := pair_eq_dd cf' hE' t12
        have h : dist (y a) (y (a + 1)) ^ 2 = dist (y (a + 1)) (y (a + 2)) ^ 2 := by
          show dist (cf' a).1 (cf' (a + 1)).1 ^ 2 = dist (cf' (a + 1)).1 (cf' (a + 2)).1 ^ 2
          rw [e1, e2]
        rw [hdist a (a + 1) t1, hdist (a + 1) (a + 2) t12, ha] at h
        exact not_equi_aux hpos (hμ0 (a + 1)) (hμ0 (a + 2))
          (hb (a + 2) (Ne.symm t2)) (by linarith)
      have h1 : ⌈2 * minD cf'⌉₊ ≤ ⌈2 * D⌉₊ := Nat.ceil_mono (by linarith)
      have : phi cf' = 2 * ⌈2 * minD cf'⌉₊ := by simp [phi, hne]
      rw [this, hphi]; omega
    · push_neg at hz
      -- every mover stopped on the way: the minimum distance drops by one half
      have hfar : 1 ≤ (1 - μ i) * ‖(cf i).1 - c‖ := by
        rcases hμc i with h | h | h
        · exact absurd h hμi
        · exact absurd h (hz i)
        · exact h
      set ρ := ‖(cf i).1 - c‖ with hρ
      have hρ0 : 0 ≤ ρ := norm_nonneg _
      have hρ1 : 1 ≤ ρ := by
        have := hμ0 i; nlinarith [mul_nonneg (hμ0 i) hρ0]
      have hD0 : 0 ≤ D := minD_nonneg cf
      have hD2 : D ^ 2 = 3 * ρ ^ 2 := by rw [hnorm]; ring
      set b := i + 1 with hbdef
      have hib : i ≠ b := by fin_cases i <;> decide
      have hsq : dist (y i) (y b) ^ 2 ≤ 3 * ρ ^ 2 - 3 * ρ + 1 := by
        rw [hdist i b hib, ← hnorm]
        have hb1 := hμ1 b; have hb0 := hμ0 b; have ha0 := hμ0 i
        have hA1 : μ i * ρ ≤ ρ - 1 := by nlinarith
        have hA0 : 0 ≤ μ i * ρ := mul_nonneg ha0 hρ0
        have hB0 : 0 ≤ μ b * ρ := mul_nonneg hb0 hρ0
        have hB1 : μ b * ρ ≤ ρ := by nlinarith
        have hexp : ρ ^ 2 * (μ i ^ 2 + μ b ^ 2 + μ i * μ b) =
            (μ i * ρ) ^ 2 + (μ b * ρ) ^ 2 + (μ i * ρ) * (μ b * ρ) := by ring
        rw [hexp]
        nlinarith [mul_nonneg (sub_nonneg.2 hA1) (show 0 ≤ ρ - 1 + μ i * ρ by linarith),
          mul_nonneg (sub_nonneg.2 hB1) (show 0 ≤ ρ + μ b * ρ by linarith),
          mul_nonneg (sub_nonneg.2 hA1) hρ0, mul_nonneg hA0 (sub_nonneg.2 hB1)]
      have hDle : D ≤ 3 * ρ - 3 / 4 := by nlinarith
      have hDhalf : 0 ≤ D - 1 / 2 := by nlinarith
      have hclose : dist (y i) (y b) ≤ D - 1 / 2 := by
        have : dist (y i) (y b) ^ 2 ≤ (D - 1 / 2) ^ 2 := by nlinarith
        nlinarith [dist_nonneg (x := y i) (y := y b)]
      have h1 := ceil_half_step hD'0 (show minD cf' + 1 / 2 ≤ D by
        linarith [minD_le_pair cf' hib, hclose])
      have : phi cf' ≤ 2 * ⌈2 * minD cf'⌉₊ + 1 := by
        simp only [phi]; split_ifs <;> omega
      rw [hphi]; omega
  · -- one mover, along the contracted minimum edge
    obtain ⟨i, hi⟩ := hmove
    rcases hy i with h | ⟨hen, τ, hyi⟩
    · exact absurd h hi
    have hoth : ∀ j, j ≠ i → y j = (cf j).1 := by
      intro j hj
      rcases hy j with h | ⟨henj, -⟩
      · exact h
      · exact absurd (enabled_unique cf hE henj hen) hj
    obtain ⟨-, hdest, hdist⟩ := electDest_enabled cf hE hen
    have hpv := pv_ne cf i
    rw [hdest] at hyi hdist
    rcases stopPoint_reaches_or_far (cf i).1 (cf (pv cf i)).1 τ 1 with hr | hr
    · left
      exact onLine_of_eq cf' (Ne.symm hpv) (by
        show y i = y (pv cf i); rw [hyi, hr, hoth _ hpv])
    · right
      have hseg := stopPoint_mem_segment (cf i).1 (cf (pv cf i)).1 τ 1
      have hsum := dist_add_dist_of_mem_segment hseg
      rw [← hyi] at hsum hr
      have hclose : dist (y i) (y (pv cf i)) + 1 ≤ minD cf := by
        rw [hoth _ hpv]; linarith
      have h1 := ceil_two_step hD'0 (show minD cf' + 1 ≤ minD cf by
        linarith [minD_le_pair cf' (Ne.symm hpv), hclose])
      have : phi cf' ≤ 2 * ⌈2 * minD cf'⌉₊ + 1 := by
        simp only [phi]; split_ifs <;> omega
      have hphi : phi cf = 2 * ⌈2 * minD cf⌉₊ := by simp [phi, hE]
      rw [hphi]; omega

end MobilityMatters.Survey.Gathering.Nakai
