module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClass1
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClass2
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClass3
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClass4
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareThinExit
public import Mathlib.Topology.UnitInterval
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Square formation in ASYNC: the One Discordant class of the cautious policy

This is about our own repaired program and invariant (`SquarePolicyTwo`, hub task #6923), not the
printed one of [Mamino2016Square]. The file proves the three proof tasks of class 7 for the
intended vocabulary `squareVocab`. No survey row is proved here.

| Source | Lean name | Status | Hypotheses |
| --- | --- | --- | --- |
| own rule; nominal move of Mamino2016Square §4, Configuration 7 (One Discordant), p. 4, and proof of Theorem 8, p. 6 | `squareVocab_way_seven` : `WayAt squareVocab 7` | PROVED | none beyond those in `WayAt` (distinct positions, class 7) |
| own invariant #6923 | `squareVocab_step_seven` : `StepAt squareVocab 7` | PROVED | none beyond those in `StepAt` (distinct positions, class 7, `Held`, a point of the booked segment) |
| own invariant #6923 | `squareVocab_keep_seven` : `KeepAt squareVocab 7` | PROVED | none beyond those in `KeepAt` (as `StepAt`, and `Held` for the other robot) |

`NoStallAt squareVocab 7` is NOT STATED here (another hub task).

## Proof

* `seven_sign`: in class 7 no signed distance is zero, because a zero gives class 4, 5 or 6. So robots
  `0`, `1`, `2` have one strict sign and robot `3` the other (`SevenSign`), and the robot that
  moves and its target do not depend on the labelling (`way_iff`).
* `path_strict`: while robot `3` is on its pathway, the four robots stay in strictly convex
  position. In the frame of the guidelines every turn is affine in the position of robot `3`.
* `path_step`: as long as the configuration is not Orthogonal, the targets stay the same. The signs
  stay the same before the target. At the target all robots are concordant, which gives class 4.
* `path_class`: so before the first class change the class is 7, and at the change it is at most 4.
* `exists_change`: a first class change exists. The points of the pathway where the configuration
  is Orthogonal or has two robots in the closed thin hexagon of the other two form a closed set.
  The two adjacent beacons, the exception of the Thin Hexagon class, give class 5
  (`thin_exit_class`), which is also a change.
* While the class is 7, the stop of robot `3` stays the same. When the class changes, robot `3` is at
  its booked point, so every robot only needs some waypoint. The theorems `squareVocab_way_one`
  to `squareVocab_way_four` give one.
* `Carried` has three cases, a rest of a Thin escape, a haven move begun at a tie, and a
  `SweepCarry`. The first two need class 2 and the third needs class 4 or 5, so none occurs in
  class 7 (`held_seven`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquarePolicyTwo

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry
open MobilityMatters.Survey.UniformCircleFormation.SquareClasses
open MobilityMatters.Survey.UniformCircleFormation.SquarePlans
open MobilityMatters.Survey.UniformCircleFormation.SquareThinExit

/-! ## Strictly convex position -/

/-- Strictly convex position excludes the Non-Convex class. -/
private theorem strict_not_three {z : Config 4} (h : StrictCycle z) : ¬ FitsClass 3 z := by
  rintro ⟨σ, -, p, hp, hx⟩
  change p ∈ segment ℝ (z (σ 1)) (z (σ 2)) at hp
  change z (σ 3) ∈ segment ℝ (z (σ 0)) p at hx
  have key : ∀ k : Fin 4, ∃ k0 k1 : ℝ, ∀ m, m ≠ k →
      k0 * z k 0 + k1 * z k 1 < k0 * z m 0 + k1 * z m 1 := by
    intro k
    rcases strictCycle_iff.1 h with ⟨t0, t1, t2, t3⟩ | ⟨t0, t1, t2, t3⟩ <;>
      rw [cv_orient_eq] at t0 t1 t2 t3
    · refine ⟨-(z (k + 1) 1 - z (k + 3) 1), z (k + 1) 0 - z (k + 3) 0, fun m hm => ?_⟩
      fin_cases k <;> fin_cases m <;> first
        | exact absurd rfl hm
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, zero_add]
           nlinarith)
    · refine ⟨z (k + 1) 1 - z (k + 3) 1, -(z (k + 1) 0 - z (k + 3) 0), fun m hm => ?_⟩
      fin_cases k <;> fin_cases m <;> first
        | exact absurd rfl hm
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, zero_add]
           nlinarith)
  obtain ⟨k0, k1, hk⟩ := key (σ 3)
  exact not_tri k0 k1 hp hx (hk _ (σ.injective.ne (by decide)))
    (hk _ (σ.injective.ne (by decide))) (hk _ (σ.injective.ne (by decide)))

/-- Strictly convex position with perpendicular diagonals is Orthogonal. -/
private theorem strict_perp {z : Config 4} (h : StrictCycle z) (hp : DiagPerp z) :
    FitsClass 1 z := by
  refine ⟨Equiv.refl _, hp, ?_⟩
  exact cv_cross_core (z 0) (z 1) (z 2) (z 3) (orient (z 0) (z 1) (z 2))
    (orient (z 1) (z 2) (z 3)) (orient (z 2) (z 3) (z 0)) (orient (z 3) (z 0) (z 1))
    (strictCycle_iff.1 h) (by simp only [cv_orient_eq]; ring) (by simp only [cv_orient_eq]; ring)
    (by simp only [cv_orient_eq]; ring)

private theorem square_inj {y : Config 4} (h : SquareLabelling y) : Function.Injective y := by
  intro i j hij
  by_contra hne
  refine Set.disjoint_left.1 (pathways_disjoint h hne) (left_mem_segment ℝ _ _) ?_
  rw [hij]
  exact left_mem_segment ℝ _ _

/-! ## Signed distances and relabelling -/

private theorem centre_sum {y : Config 4} (h : SquareLabelling y) (j : Fin 2) :
    4 * targetCentre y j = ∑ i, vertexTarget y i j := by
  obtain ⟨h1, h2⟩ := cyc_centre_mid h
  have a1 := congrArg (fun p : P => p j) h1
  have a2 := congrArg (fun p : P => p j) h2
  rw [Fin.sum_univ_four]
  fin_cases j
  · simp only [Fin.zero_eta, mid0] at a1 a2 ⊢; linarith
  · simp only [Fin.mk_one, mid1] at a1 a2 ⊢; linarith

private theorem sd_perm {y : Config 4} (h : SquareLabelling y) (σ : Fin 4 ≃ Fin 4)
    (h' : SquareLabelling (y ∘ σ)) (i : Fin 4) :
    signedDistance (y ∘ σ) i = signedDistance y (σ i) := by
  have ht := ((guideline_geometry h).2 σ h').1
  have hj : ∀ j : Fin 2, targetCentre (y ∘ σ) j = targetCentre y j := by
    intro j
    have e1 := centre_sum h j
    have e2 := centre_sum h' j
    simp only [ht] at e2
    rw [Equiv.sum_comp σ (fun i => vertexTarget y i j)] at e2
    linarith
  have hc : targetCentre (y ∘ σ) = targetCentre y := P_ext (hj 0) (hj 1)
  unfold signedDistance
  rw [hc, ht]
  rfl

/-- The labelled form of class 7 with strict signs: robots `0`, `1`, `2` have one sign and
robot `3` has the other. -/
def SevenSign (y : Config 4) : Prop :=
  SquareLabelling y ∧ ∀ i, i ≠ 3 → signedDistance y i * signedDistance y 3 < 0

private theorem SevenSign.pos {y : Config 4} (h : SevenSign y) {i j : Fin 4} (hi : i ≠ 3)
    (hj : j ≠ 3) : 0 < signedDistance y i * signedDistance y j := by
  have h1 := mul_pos_of_neg_of_neg (h.2 i hi) (h.2 j hj)
  have h2 := sq_nonneg (signedDistance y 3)
  by_contra hn
  nlinarith [mul_nonneg h2 (neg_nonneg.2 (not_lt.1 hn))]

private theorem SevenSign.labelled {y : Config 4} (h : SevenSign y) : LabelledClass 7 y :=
  ⟨h.1, (h.pos (by decide) (by decide)).le, (h.pos (by decide) (by decide)).le,
    (h.pos (by decide) (by decide)).le, (h.2 0 (by decide)).le, (h.2 1 (by decide)).le,
    (h.2 2 (by decide)).le⟩

private theorem SevenSign.not_four {y : Config 4} (h : SevenSign y) : ¬ FitsClass 4 y := by
  rintro ⟨σ, hs, hc⟩
  have := hc (σ.symm 0) (σ.symm 3)
  unfold Concordant at this
  rw [sd_perm h.1 σ hs, sd_perm h.1 σ hs, σ.apply_symm_apply, σ.apply_symm_apply] at this
  exact absurd (h.2 0 (by decide)) (not_lt.2 this)

/-- Two disjoint discordant pairs are impossible when only robot `3` has its sign. -/
private theorem SevenSign.not_pairs {y : Config 4} (h : SevenSign y) (σ : Fin 4 ≃ Fin 4)
    (hs : SquareLabelling (y ∘ σ)) (h1 : Discordant (y ∘ σ) 0 1) (h2 : Discordant (y ∘ σ) 2 3) :
    False := by
  unfold Discordant at h1 h2
  rw [sd_perm h.1 σ hs, sd_perm h.1 σ hs] at h1 h2
  by_cases h3 : σ 0 = 3 ∨ σ 1 = 3
  · refine absurd (h.pos (i := σ 2) (j := σ 3) ?_ ?_) (not_lt.2 h2) <;> intro h' <;>
      rcases h3 with h3 | h3 <;> exact absurd (σ.injective (h'.trans h3.symm)) (by decide)
  · exact absurd (h.pos (fun h' => h3 (Or.inl h')) (fun h' => h3 (Or.inr h'))) (not_lt.2 h1)

/-- The class is 7 if the signs are strict and the classes 1 and 2 are excluded. -/
private theorem SevenSign.cls {y : Config 4} (h : SevenSign y) (h1 : ¬ FitsClass 1 y)
    (h2 : ¬ FitsClass 2 y) : classOf y = 7 := by
  obtain ⟨a, b, hf⟩ := classOf_valid (square_inj h.1)
  generalize classOf y = k at a b hf
  interval_cases k
  · exact absurd hf h1
  · exact absurd hf h2
  · exact absurd hf (strict_not_three h.1.1)
  · exact absurd hf h.not_four
  · obtain ⟨σ, hs, d1, d2⟩ := hf
    exact (h.not_pairs σ hs d1.1 d2.1).elim
  · obtain ⟨σ, hs, d1, d2⟩ := hf
    exact (h.not_pairs σ hs d1.1 d2.1).elim
  · rfl

private theorem cls_le' {k : ℕ} {x : Config 4} (h : FitsClass k x) : classOf x ≤ k := by
  by_contra hlt
  exact not_fits_below x (not_le.1 hlt) h

/-- With strict signs the class is 7 or at most 4. -/
private theorem SevenSign.cls_or {y : Config 4} (h : SevenSign y) :
    classOf y = 7 ∨ classOf y ≤ 4 := by
  by_cases h1 : FitsClass 1 y
  · exact Or.inr ((cls_le' h1).trans (by norm_num))
  by_cases h2 : FitsClass 2 y
  · exact Or.inr ((cls_le' h2).trans (by norm_num))
  exact Or.inl (h.cls h1 h2)

/-! ## In class 7 no signed distance is zero -/

private theorem zero_core {s0 s1 s2 s3 : ℝ} (c01 : 0 ≤ s0 * s1) (c02 : 0 ≤ s0 * s2)
    (c12 : 0 ≤ s1 * s2) (d03 : s0 * s3 ≤ 0) (d13 : s1 * s3 ≤ 0) (d23 : s2 * s3 ≤ 0)
    (F0 : s0 * s1 ≤ 0 → s2 * s3 ≤ 0 → ¬ (0 ≤ s0 ∧ s1 ≤ 0) ∨ s0 = 0 ∧ s1 = 0 → False)
    (F1 : s1 * s2 ≤ 0 → s3 * s0 ≤ 0 → ¬ (0 ≤ s1 ∧ s2 ≤ 0) ∨ s1 = 0 ∧ s2 = 0 → False)
    (F2 : s2 * s3 ≤ 0 → s0 * s1 ≤ 0 → ¬ (0 ≤ s2 ∧ s3 ≤ 0) ∨ s2 = 0 ∧ s3 = 0 → False)
    (F3 : s3 * s0 ≤ 0 → s1 * s2 ≤ 0 → ¬ (0 ≤ s3 ∧ s0 ≤ 0) ∨ s3 = 0 ∧ s0 = 0 → False) :
    s0 ≠ 0 ∧ s1 ≠ 0 ∧ s2 ≠ 0 := by
  have d30 : s3 * s0 ≤ 0 := by rwa [mul_comm]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h01 : s0 * s1 ≤ 0 := by rw [h, zero_mul]
    rcases lt_trichotomy s1 0 with g | g | g
    · refine F2 d23 h01 ?_
      have a : s2 ≤ 0 := by by_contra a; nlinarith [mul_neg_of_neg_of_pos g (not_le.1 a)]
      have b : 0 ≤ s3 := by by_contra b; nlinarith [mul_pos_of_neg_of_neg g (not_le.1 b)]
      by_cases a' : s2 = 0
      · by_cases b' : s3 = 0
        · exact Or.inr ⟨a', b'⟩
        · exact Or.inl fun k => b' (le_antisymm k.2 b)
      · exact Or.inl fun k => a' (le_antisymm a k.1)
    · exact F0 h01 d23 (Or.inr ⟨h, g⟩)
    · exact F0 h01 d23 (Or.inl fun k => absurd g (not_lt.2 k.2))
  · have h01 : s0 * s1 ≤ 0 := by rw [h, mul_zero]
    have h12 : s1 * s2 ≤ 0 := by rw [h, zero_mul]
    rcases lt_trichotomy s0 0 with g | g | g
    · exact F0 h01 d23 (Or.inl fun k => absurd g (not_lt.2 k.1))
    · exact F0 h01 d23 (Or.inr ⟨g, h⟩)
    · have a : 0 ≤ s2 := by by_contra a; nlinarith [mul_neg_of_pos_of_neg g (not_le.1 a)]
      refine F1 h12 d30 ?_
      by_cases a' : s2 = 0
      · exact Or.inr ⟨h, a'⟩
      · exact Or.inl fun k => a' (le_antisymm k.2 a)
  · have h12 : s1 * s2 ≤ 0 := by rw [h, mul_zero]
    rcases lt_trichotomy s1 0 with g | g | g
    · exact F1 h12 d30 (Or.inl fun k => absurd g (not_lt.2 k.1))
    · exact F1 h12 d30 (Or.inr ⟨g, h⟩)
    · have a : 0 ≤ s0 := by by_contra a; nlinarith [mul_neg_of_neg_of_pos (not_le.1 a) g]
      have b : s3 ≤ 0 := by by_contra b; nlinarith [mul_pos g (not_le.1 b)]
      refine F3 d30 h12 ?_
      by_cases a' : s0 = 0
      · by_cases b' : s3 = 0
        · exact Or.inr ⟨b', a'⟩
        · exact Or.inl fun k => b' (le_antisymm b k.1)
      · exact Or.inl fun k => a' (le_antisymm k.2 a)

/-- Two opposite adjacent pairs are discordant and the first one is divergent: class 5 or 6. -/
private theorem fits_pairs {y : Config 4} (hy : SquareLabelling y) (m : Fin 4)
    (h1 : signedDistance y m * signedDistance y (m + 1) ≤ 0)
    (h2 : signedDistance y (m + 2) * signedDistance y (m + 3) ≤ 0)
    (h3 : ¬ cycConv y m (m + 1) ∨ signedDistance y m = 0 ∧ signedDistance y (m + 1) = 0) :
    FitsClass 5 y ∨ FitsClass 6 y := by
  obtain ⟨hs, hsp, hcv⟩ := cyc_rot_data hy m
  have hsd : ∀ i, signedDistance (y ∘ fun i => i + m) i = signedDistance y (i + m) := hsp
  have e0 : (0 : Fin 4) + m = m := zero_add m
  have e1 : (1 : Fin 4) + m = m + 1 := add_comm _ _
  have e2 : (2 : Fin 4) + m = m + 2 := add_comm _ _
  have e3 : (3 : Fin 4) + m = m + 3 := add_comm _ _
  have d1 : Divergent (y ∘ fun i => i + m) 0 1 := by
    refine ⟨?_, ?_⟩
    · unfold Discordant; rw [hsd, hsd, e0, e1]; exact h1
    · rcases h3 with h3 | ⟨a, b⟩
      · refine Or.inl fun hc => h3 ?_
        have := (hcv 0 1).1 hc.2
        rwa [e0, e1] at this
      · refine Or.inr ⟨?_, ?_⟩
        · unfold Finished; rw [hsd, e0]; exact a
        · unfold Finished; rw [hsd, e1]; exact b
  have d2 : Discordant (y ∘ fun i => i + m) 2 3 := by
    unfold Discordant; rw [hsd, hsd, e2, e3]; exact h2
  by_cases hc : Convergent (y ∘ fun i => i + m) 2 3
  · exact Or.inr ⟨Equiv.addRight m, hs, d1, hc⟩
  · exact Or.inl ⟨Equiv.addRight m, hs, d1, d2, Or.inl hc⟩

private theorem seven_sign {y : Config 4} (hy : LabelledClass 7 y) (h4 : ¬ FitsClass 4 y)
    (h5 : ¬ FitsClass 5 y) (h6 : ¬ FitsClass 6 y) : SevenSign y := by
  obtain ⟨hs, c01, c02, c12, d03, d13, d23⟩ := hy
  unfold Concordant at c01 c02 c12
  unfold Discordant at d03 d13 d23
  have n3 : signedDistance y 3 ≠ 0 := by
    intro h3
    refine h4 ⟨Equiv.refl _, hs, fun i j => ?_⟩
    change 0 ≤ signedDistance y i * signedDistance y j
    fin_cases i <;> fin_cases j <;> first
      | exact c01 | exact c02 | exact c12 | exact mul_self_nonneg _
      | exact (mul_comm _ _).le.trans' c01 | exact (mul_comm _ _).le.trans' c02
      | exact (mul_comm _ _).le.trans' c12
      | exact (mul_eq_zero_of_right _ h3).ge | exact (mul_eq_zero_of_left h3 _).ge
  have F : ∀ m : Fin 4, signedDistance y m * signedDistance y (m + 1) ≤ 0 →
      signedDistance y (m + 2) * signedDistance y (m + 3) ≤ 0 →
      ¬ (0 ≤ orient (y m) (y (m + 1)) (y (m + 2)) * signedDistance y m ∧
          orient (y m) (y (m + 1)) (y (m + 2)) * signedDistance y (m + 1) ≤ 0) ∨
        signedDistance y m = 0 ∧ signedDistance y (m + 1) = 0 → False := by
    intro m a b c
    rcases fits_pairs hs m a b (c.imp_left fun c hc => c (cyc_conv_t hs m hc)) with h | h
    · exact h5 h
    · exact h6 h
  have hn : signedDistance y 0 ≠ 0 ∧ signedDistance y 1 ≠ 0 ∧ signedDistance y 2 ≠ 0 := by
    rcases hs.1 with ho | ho
    · have G : ∀ m : Fin 4, signedDistance y m * signedDistance y (m + 1) ≤ 0 →
          signedDistance y (m + 2) * signedDistance y (m + 3) ≤ 0 →
          ¬ (0 ≤ signedDistance y m ∧ signedDistance y (m + 1) ≤ 0) ∨
            signedDistance y m = 0 ∧ signedDistance y (m + 1) = 0 → False := by
        intro m a b c
        refine F m a b (c.imp_left fun c k => c ⟨?_, ?_⟩)
        · exact nonneg_of_mul_nonneg_right k.1 (ho m)
        · by_contra h'; nlinarith [mul_pos (ho m) (not_le.1 h'), k.2]
      exact zero_core c01 c02 c12 d03 d13 d23 (G 0) (G 1) (G 2) (G 3)
    · have G : ∀ m : Fin 4, -signedDistance y m * -signedDistance y (m + 1) ≤ 0 →
          -signedDistance y (m + 2) * -signedDistance y (m + 3) ≤ 0 →
          ¬ (0 ≤ -signedDistance y m ∧ -signedDistance y (m + 1) ≤ 0) ∨
            -signedDistance y m = 0 ∧ -signedDistance y (m + 1) = 0 → False := by
        intro m a b c
        rw [neg_mul_neg] at a b
        refine F m a b (c.imp (fun c k => c ⟨?_, ?_⟩)
          fun c => ⟨neg_eq_zero.1 c.1, neg_eq_zero.1 c.2⟩)
        · by_contra h'
          have h' := not_le.1 h'
          nlinarith [mul_neg_of_neg_of_pos (ho m) (by linarith : 0 < signedDistance y m), k.1]
        · by_contra h'
          have h' := not_le.1 h'
          nlinarith [mul_pos_of_neg_of_neg (ho m) (by linarith : signedDistance y (m + 1) < 0),
            k.2]
      have := zero_core (s0 := -signedDistance y 0) (s1 := -signedDistance y 1)
        (s2 := -signedDistance y 2) (s3 := -signedDistance y 3)
        (by rwa [neg_mul_neg]) (by rwa [neg_mul_neg]) (by rwa [neg_mul_neg])
        (by rwa [neg_mul_neg]) (by rwa [neg_mul_neg]) (by rwa [neg_mul_neg])
        (G 0) (G 1) (G 2) (G 3)
      exact ⟨neg_ne_zero.1 this.1, neg_ne_zero.1 this.2.1, neg_ne_zero.1 this.2.2⟩
  refine ⟨hs, fun i hi => ?_⟩
  fin_cases i
  · exact lt_of_le_of_ne d03 (mul_ne_zero hn.1 n3)
  · exact lt_of_le_of_ne d13 (mul_ne_zero hn.2.1 n3)
  · exact lt_of_le_of_ne d23 (mul_ne_zero hn.2.2 n3)
  · exact absurd rfl hi

/-! ## The pathway of the discordant robot keeps strictly convex position -/

/-- The turns of four points in the frame of the guidelines, up to positive factors. -/
private theorem frame_turns {v p0 p1 p2 p3 : P} {m l H ε α β γ δ : ℝ}
    (a0 : sqDot p0 v = m + α) (b0 : sqDot p0 (quarterTurn v) = l - ε * H)
    (a1 : sqDot p1 v = m + H) (b1 : sqDot p1 (quarterTurn v) = l + ε * β)
    (a2 : sqDot p2 v = m + γ) (b2 : sqDot p2 (quarterTurn v) = l + ε * H)
    (a3 : sqDot p3 v = m - H) (b3 : sqDot p3 (quarterTurn v) = l + ε * δ) :
    H ^ 2 * (sqDot v v * orient p0 p1 p2) =
        ε * (2 * (H ^ 2) ^ 2 + H ^ 2 * (-(γ * H) - α * H) + β * H * (α * H + -(γ * H))) ∧
      H ^ 2 * (sqDot v v * orient p1 p2 p3) =
        ε * (2 * (H ^ 2) ^ 2 + H ^ 2 * (-(δ * H) - β * H) + -(γ * H) * (β * H + -(δ * H))) ∧
      H ^ 2 * (sqDot v v * orient p2 p3 p0) =
        ε * (2 * (H ^ 2) ^ 2 + H ^ 2 * (α * H - -(γ * H)) + -(δ * H) * (α * H + -(γ * H))) ∧
      H ^ 2 * (sqDot v v * orient p3 p0 p1) =
        ε * (2 * (H ^ 2) ^ 2 + H ^ 2 * (β * H - -(δ * H)) + α * H * (β * H + -(δ * H))) := by
  rw [← orient_frame p0 p1 p2 v, ← orient_frame p1 p2 p3 v, ← orient_frame p2 p3 p0 v,
    ← orient_frame p3 p0 p1 v, a0, b0, a1, b1, a2, b2, a3, b3]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- The three turns that depend on `e` stay positive while `e` goes to `0`. -/
private theorem line_num {h a b c e t : ℝ} (hh : 0 < h) (ha : a * e < 0) (hb : b * e < 0)
    (hc : c * e < 0) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (k0 : 0 < 2 * h ^ 2 + h * (b - e) + a * (b + e))
    (k2 : 0 < 2 * h ^ 2 + h * (e - b) + c * (b + e))
    (k3 : 0 < 2 * h ^ 2 + h * (a - c) + e * (a + c)) :
    0 < 2 * h ^ 2 + h * (b - t * e) + a * (b + t * e) ∧
      0 < 2 * h ^ 2 + h * (t * e - b) + c * (b + t * e) ∧
      0 < 2 * h ^ 2 + h * (a - c) + t * e * (a + c) := by
  have hh2 : 0 < h ^ 2 := by positivity
  have base : 0 < 2 * h ^ 2 + h * b + a * b ∧ 0 < 2 * h ^ 2 - h * b + c * b ∧
      0 < 2 * h ^ 2 + h * (a - c) := by
    rcases lt_trichotomy e 0 with he | he | he
    · have pa : 0 < a := by by_contra n; nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 n) he.le]
      have pb : 0 < b := by by_contra n; nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 n) he.le]
      have pc : 0 < c := by by_contra n; nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 n) he.le]
      refine ⟨by positivity, ?_, ?_⟩
      · nlinarith [mul_neg_of_pos_of_neg hh he]
      · nlinarith
    · rw [he] at ha; simp at ha
    · have pa : a < 0 := by by_contra n; nlinarith [mul_nonneg (not_lt.1 n) he.le]
      have pb : b < 0 := by by_contra n; nlinarith [mul_nonneg (not_lt.1 n) he.le]
      have pc : c < 0 := by by_contra n; nlinarith [mul_nonneg (not_lt.1 n) he.le]
      refine ⟨?_, ?_, ?_⟩
      · nlinarith [mul_pos hh he]
      · nlinarith [mul_neg_of_pos_of_neg hh pb, mul_pos_of_neg_of_neg pc pb]
      · nlinarith
  have conv : ∀ {K Z X : ℝ}, 0 < K → 0 < Z → X = t * K + (1 - t) * Z → 0 < X := by
    intro K Z X hK hZ hX
    rw [hX]
    rcases ht0.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · have := mul_pos h0 hK
      have := mul_nonneg (sub_nonneg.2 ht1) hZ.le
      linarith
  exact ⟨conv k0 base.1 (by ring), conv k2 base.2.1 (by ring), conv k3 base.2.2 (by ring)⟩

/-- The strictly convex position survives the whole pathway of the discordant robot. -/
private theorem path_strict {y : Config 4} (hy : SevenSign y) {q : P} (hq : q ∈ pathway y 3) :
    StrictCycle (Function.update y 3 q) := by
  have hv := W_ne hy.1
  have hN := dot_self_pos hv
  obtain ⟨c0, c1, t0a, t0b, t1a, t1b, t2a, t2b, t3a, t3b⟩ := vt_dots hv
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hq
  have hb := b02_ne hy.1
  have qa : sqDot (s • y 3 + t • vertexTarget y 3) (W y) = sqDot (y 3) (W y) := by
    rw [dot_add, dot_smul, dot_smul, t3a, ← add_mul, hst, one_mul]
  have qb : sqDot (s • y 3 + t • vertexTarget y 3) (quarterTurn (W y)) =
      s * sqDot (y 3) (quarterTurn (W y)) + t * ((sqDot (y 0) (quarterTurn (W y)) +
        sqDot (y 2) (quarterTurn (W y))) / 2) := by
    rw [dot_add, dot_smul, dot_smul, t3b]
  -- signed distances in the frame
  have sd : ∀ i, sqDot (W y) (W y) * signedDistance y i =
      (sqDot (y i) (W y) - sqDot (targetCentre y) (W y)) *
          (sqDot (vertexTarget y i) (quarterTurn (W y)) -
            sqDot (targetCentre y) (quarterTurn (W y))) -
        (sqDot (y i) (quarterTurn (W y)) - sqDot (targetCentre y) (quarterTurn (W y))) *
          (sqDot (vertexTarget y i) (W y) - sqDot (targetCentre y) (W y)) := by
    intro i
    unfold signedDistance
    rw [cyc_cross_frame]
    simp only [dot_sub]
  have pr : ∀ i, i ≠ 3 → (sqDot (W y) (W y) * signedDistance y i) *
      (sqDot (W y) (W y) * signedDistance y 3) < 0 := by
    intro i hi
    have := mul_neg_of_pos_of_neg (mul_pos hN hN) (hy.2 i hi)
    linarith
  have p0 := pr 0 (by decide)
  have p1 := pr 1 (by decide)
  have p2 := pr 2 (by decide)
  rw [sd, sd, c0, c1, t0a, t0b, t3a, t3b] at p0
  rw [sd, sd, c0, c1, t1a, t1b, t3a, t3b] at p1
  rw [sd, sd, c0, c1, t2a, t2b, t3a, t3b] at p2
  obtain ⟨ε, hε, hrel⟩ : ∃ ε : ℝ, (ε = 1 ∧ PosCyc y ∨ ε = -1 ∧ NegCyc y) ∧
      sqDot (y 0) (quarterTurn (W y)) - sqDot (y 2) (quarterTurn (W y)) =
        -(ε * (sqDot (y 1) (W y) - sqDot (y 3) (W y))) := by
    by_cases hp : Pos y
    · exact ⟨1, Or.inl ⟨rfl, posCyc_of_pos hy.1.1 hp⟩, by rw [(rel_pos hp).1]; ring⟩
    · exact ⟨-1, Or.inr ⟨rfl, negCyc_of_not_pos hy.1.1 hp⟩, by rw [(rel_npos hp).1]; ring⟩
  have hεε : ε * ε = 1 := by rcases hε with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have T := @frame_turns (W y)
  generalize hA0 : sqDot (y 0) (W y) = A0 at *
  generalize hA1 : sqDot (y 1) (W y) = A1 at *
  generalize hA2 : sqDot (y 2) (W y) = A2 at *
  generalize hA3 : sqDot (y 3) (W y) = A3 at *
  generalize hB0 : sqDot (y 0) (quarterTurn (W y)) = B0 at *
  generalize hB1 : sqDot (y 1) (quarterTurn (W y)) = B1 at *
  generalize hB2 : sqDot (y 2) (quarterTurn (W y)) = B2 at *
  generalize hB3 : sqDot (y 3) (quarterTurn (W y)) = B3 at *
  obtain ⟨m, hm⟩ : ∃ m, m = (A1 + A3) / 2 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = (B0 + B2) / 2 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = (A1 - A3) / 2 := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = A0 - m := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = ε * (B1 - l) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = A2 - m := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε * (B3 - l) := ⟨_, rfl⟩
  have eA0 : A0 = m + α := by linarith
  have eA1 : A1 = m + H := by linarith
  have eA2 : A2 = m + γ := by linarith
  have eA3 : A3 = m - H := by linarith
  have eB0 : B0 = l - ε * H := by rw [hH, hl]; linarith
  have eB2 : B2 = l + ε * H := by rw [hH, hl]; linarith
  have eB1 : B1 = l + ε * β := by rw [hβ, ← mul_assoc, hεε]; ring
  have eB3 : B3 = l + ε * δ := by rw [hδ, ← mul_assoc, hεε]; ring
  have hH0 : H ≠ 0 := by
    rintro h0
    apply hb
    rw [eB0, eB2, h0]; ring
  have hh : 0 < H ^ 2 := by positivity
  have hεε' : ε ^ 2 = 1 := by rw [pow_two, hεε]
  rw [← hm, ← hl, eA0, eB0, eA3, eB3] at p0
  rw [← hm, ← hl, eA1, eB1, eA3, eB3] at p1
  rw [← hm, ← hl, eA2, eB2, eA3, eB3] at p2
  have g0 : α * H * -(δ * H) < 0 := by
    calc α * H * -(δ * H) = ε ^ 2 * (α * H * -(δ * H)) := by rw [hεε', one_mul]
      _ = _ := by ring
      _ < 0 := p0
  have g1 : β * H * -(δ * H) < 0 := by
    calc β * H * -(δ * H) = ε ^ 2 * (β * H * -(δ * H)) := by rw [hεε', one_mul]
      _ = _ := by ring
      _ < 0 := p1
  have g2 : -(γ * H) * -(δ * H) < 0 := by
    calc -(γ * H) * -(δ * H) = ε ^ 2 * (-(γ * H) * -(δ * H)) := by rw [hεε', one_mul]
      _ = _ := by ring
      _ < 0 := p2
  obtain ⟨T0, T1, T2, T3⟩ := T (hA0.trans eA0) (hB0.trans eB0) (hA1.trans eA1) (hB1.trans eB1)
    (hA2.trans eA2) (hB2.trans eB2) (hA3.trans eA3) (hB3.trans eB3)
  have qb' : sqDot (s • y 3 + t • vertexTarget y 3) (quarterTurn (W y)) = l + ε * (s * δ) := by
    rw [qb, ← hl, eB3]
    linear_combination l * hst
  obtain ⟨U0, U1, U2, U3⟩ := T (hA0.trans eA0) (hB0.trans eB0) (hA1.trans eA1) (hB1.trans eB1)
    (hA2.trans eA2) (hB2.trans eB2) (qa.trans eA3) qb'
  have hs1 : s ≤ 1 := by linarith
  have hupd : ∀ i, i ≠ 3 → Function.update y 3 (s • y 3 + t • vertexTarget y 3) i = y i :=
    fun i hi => Function.update_of_ne hi _ _
  have hpos : ∀ {O : ℝ}, 0 < H ^ 2 * (sqDot (W y) (W y) * O) ↔ 0 < O := fun {O} => by
    rw [mul_pos_iff_of_pos_left hh, mul_pos_iff_of_pos_left hN]
  have hneg : ∀ {O : ℝ}, H ^ 2 * (sqDot (W y) (W y) * O) < 0 ↔ O < 0 := fun {O} => by
    rw [← neg_pos, ← mul_neg, ← mul_neg, hpos, neg_pos]
  rw [strictCycle_iff]
  unfold PosCyc NegCyc
  rw [hupd 0 (by decide), hupd 1 (by decide), hupd 2 (by decide), Function.update_self]
  rcases hε with ⟨rfl, o0, o1, o2, o3⟩ | ⟨rfl, o0, o1, o2, o3⟩
  · left
    rw [← hpos, T1] at o1
    rw [← hpos, T2] at o2
    rw [← hpos, T3] at o3
    obtain ⟨k0, k2, k3⟩ := line_num hh g0 g1 g2 hs hs1 (by linarith) (by linarith) (by linarith)
    refine ⟨o0, ?_, ?_, ?_⟩
    · rw [← hpos, U1]; linarith
    · rw [← hpos, U2]; linarith
    · rw [← hpos, U3]; linarith
  · right
    rw [← hneg, T1] at o1
    rw [← hneg, T2] at o2
    rw [← hneg, T3] at o3
    obtain ⟨k0, k2, k3⟩ := line_num hh g0 g1 g2 hs hs1 (by linarith) (by linarith) (by linarith)
    refine ⟨o0, ?_, ?_, ?_⟩
    · rw [← hneg, U1]; linarith
    · rw [← hneg, U2]; linarith
    · rw [← hneg, U3]; linarith

/-! ## Segments -/

private theorem seg_sub' {z w d q : P} (hw : w ∈ segment ℝ z d) (hq : q ∈ segment ℝ z w) :
    q ∈ segment ℝ z d :=
  (convex_segment z d).segment_subset (left_mem_segment ℝ _ _) hw hq

/-- If `q` comes before `p` and `p` before `w`, then `p` is on the rest of the way. -/
private theorem seg_rest {z p q w : P} (hp : p ∈ segment ℝ z w) (hq : q ∈ segment ℝ z p) :
    p ∈ segment ℝ q w :=
  ucf_segment_rest hp hq

/-! ## One move along the pathway -/

/-- As long as the configuration is not Orthogonal, the targets and the signs stay the same. -/
private theorem path_step {y : Config 4} (hy : SevenSign y) {q : P} (hq : q ∈ pathway y 3)
    (h1 : ∀ q' ∈ segment ℝ (y 3) q, ¬ FitsClass 1 (Function.update y 3 q')) :
    vertexTarget (Function.update y 3 q) = vertexTarget y ∧
      (q ≠ vertexTarget y 3 → SevenSign (Function.update y 3 q)) ∧
      (q = vertexTarget y 3 → FitsClass 4 (Function.update y 3 q)) := by
  have sl : ∀ q' ∈ segment ℝ (y 3) q, SquareLabelling (Function.update y 3 q') := by
    intro q' hq'
    have hs := path_strict hy (seg_sub' hq hq')
    exact ⟨hs, fun hp => h1 q' hq' (strict_perp hs hp)⟩
  have hz := sl q (right_mem_segment ℝ _ _)
  have hT := targets_along_pathway hq sl
  have hC : targetCentre (Function.update y 3 q) = targetCentre y := by
    rw [(cyc_centre_mid hz).1, hT, ← (cyc_centre_mid hy.1).1]
  have sdo : ∀ i, i ≠ 3 →
      signedDistance (Function.update y 3 q) i = signedDistance y i := by
    intro i hi
    unfold signedDistance
    rw [hC, hT, Function.update_of_ne hi]
  have sd3 : signedDistance (Function.update y 3 q) 3 =
      sqCross (q - targetCentre y) (vertexTarget y 3 - targetCentre y) := by
    unfold signedDistance
    rw [hC, hT, Function.update_self]
  refine ⟨hT, fun hne => ⟨hz, fun i hi => ?_⟩, fun he => ?_⟩
  · obtain ⟨s, t, hs, ht, hst, rfl⟩ := hq
    have hs0 : 0 < s := by
      refine lt_of_le_of_ne hs fun h0 => hne ?_
      rw [← h0] at hst ⊢
      rw [zero_add] at hst
      rw [hst]; module
    have e : signedDistance (Function.update y 3 (s • y 3 + t • vertexTarget y 3)) 3 =
        s * signedDistance y 3 := by
      rw [sd3]
      unfold signedDistance
      obtain rfl : t = 1 - s := by linarith
      simp only [cv_cross_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [sdo i hi, e]
    nlinarith [mul_neg_of_pos_of_neg hs0 (hy.2 i hi)]
  · have h0 : signedDistance (Function.update y 3 q) 3 = 0 := by
      rw [sd3, he, cv_cross_eq]; ring
    refine ⟨Equiv.refl _, hz, fun i j => ?_⟩
    change 0 ≤ signedDistance (Function.update y 3 q) i * signedDistance (Function.update y 3 q) j
    by_cases hi : i = 3
    · rw [hi, h0, zero_mul]
    by_cases hj : j = 3
    · rw [hj, h0, mul_zero]
    rw [sdo i hi, sdo j hj]
    exact (hy.pos hi hj).le

/-- If the class is 7 before `q`, then at `q` nothing has changed or the class is at most 4. -/
private theorem path_class {y : Config 4} (hy : SevenSign y) {q : P} (hq : q ∈ pathway y 3)
    (h7 : ∀ q' ∈ segment ℝ (y 3) q, q' ≠ q → classOf (Function.update y 3 q') = 7) :
    (classOf (Function.update y 3 q) = 7 ∧ q ≠ vertexTarget y 3 ∧
        SevenSign (Function.update y 3 q) ∧
        vertexTarget (Function.update y 3 q) = vertexTarget y) ∨
      classOf (Function.update y 3 q) ≤ 4 := by
  by_cases h1 : FitsClass 1 (Function.update y 3 q)
  · exact Or.inr ((cls_le' h1).trans (by norm_num))
  obtain ⟨hT, hs, h4⟩ := path_step hy hq (fun q' hq' hf => by
    by_cases he : q' = q
    · exact h1 (he ▸ hf)
    · have := cls_le' hf
      rw [h7 q' hq' he] at this
      omega)
  by_cases he : q = vertexTarget y 3
  · exact Or.inr (cls_le' (h4 he))
  · rcases (hs he).cls_or with h | h
    · exact Or.inl ⟨h, he, hs he, hT⟩
    · exact Or.inr h

/-! ## The first class change exists -/

private theorem orth_closed {X : P → Config 4} (hX : ∀ i, Continuous fun q => X q i) :
    IsClosed {q : P | Orthogonal (X q)} := by
  have h0 := hX 0
  have h1 := hX 1
  have h2 := hX 2
  have h3 := hX 3
  have hK : IsClosed {z : (unitInterval × unitInterval) × P |
      X z.2 0 + (z.1.1 : ℝ) • (X z.2 2 - X z.2 0) =
        X z.2 1 + (z.1.2 : ℝ) • (X z.2 3 - X z.2 1)} := by
    refine isClosed_eq ?_ ?_ <;> fun_prop
  have hM := isClosedMap_snd_of_compactSpace _ hK
  have hD : IsClosed {q : P | sqDot (X q 2 - X q 0) (X q 3 - X q 1) = 0} := by
    refine isClosed_eq ?_ continuous_const
    fun_prop
  convert hD.inter hM using 1
  ext q
  simp only [Orthogonal, DiagPerp, Set.mem_inter_iff, Set.mem_ofPred_eq, segment_eq_image',
    Set.mem_image, Prod.exists]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨c, ⟨s, hs, rfl⟩, t, ht, h⟩
    exact ⟨⟨s, hs⟩, ⟨t, ht⟩, q, h.symm, rfl⟩
  · rintro ⟨s, t, q', h, rfl⟩
    exact ⟨_, ⟨s, s.2, rfl⟩, t, t.2, h.symm⟩

/-- Two robots in the closed thin hexagon of the other two give class at most 5. -/
private theorem thin_low {z : Config 4} (hz : Function.Injective z) (σ : Fin 4 ≃ Fin 4)
    (h2 : InThin (z (σ 0)) (z (σ 1)) (z (σ 2))) (h3 : InThin (z (σ 0)) (z (σ 1)) (z (σ 3))) :
    classOf z ≤ 5 := by
  by_cases hb : ∃ nearA side : Bool,
      (z ∘ σ) 2 = beacon ((z ∘ σ) 0) ((z ∘ σ) 1) nearA side ∧
        (z ∘ σ) 3 = beacon ((z ∘ σ) 0) ((z ∘ σ) 1) (!nearA) side
  · obtain ⟨n, s, e2, e3⟩ := hb
    have hne : (z ∘ σ) 0 ≠ (z ∘ σ) 1 := (hz.comp σ.injective).ne (by decide)
    have h5 := thin_exit_class _ _ hne s
    cases n with
    | true =>
      have : (![(z ∘ σ) 0, (z ∘ σ) 1, beacon ((z ∘ σ) 0) ((z ∘ σ) 1) true s,
          beacon ((z ∘ σ) 0) ((z ∘ σ) 1) false s] : Config 4) = z ∘ σ := by
        funext i
        fin_cases i
        · rfl
        · rfl
        · exact e2.symm
        · exact e3.symm
      rw [this] at h5
      exact ((squareVocab_ok.cls_perm z σ).symm.trans h5).le
    | false =>
      have : (![(z ∘ σ) 0, (z ∘ σ) 1, beacon ((z ∘ σ) 0) ((z ∘ σ) 1) true s,
          beacon ((z ∘ σ) 0) ((z ∘ σ) 1) false s] : Config 4) =
            z ∘ ((Equiv.swap (2 : Fin 4) 3).trans σ) := by
        funext i
        fin_cases i
        · rfl
        · rfl
        · exact e3.symm
        · exact e2.symm
      rw [this] at h5
      exact ((squareVocab_ok.cls_perm z _).symm.trans h5).le
  · exact (cls_le' (k := 2) ⟨σ, h2, h3, hb⟩).trans (by norm_num)

private theorem path_inj {y : Config 4} (hy : SquareLabelling y) {q : P}
    (hq : q ∈ pathway y 3) : Function.Injective (Function.update y 3 q) := by
  have key : ∀ i, i ≠ 3 → y i ≠ q := fun i hi h =>
    Set.disjoint_left.1 (pathways_disjoint hy hi) (left_mem_segment ℝ _ _) (h ▸ hq)
  intro i j h
  by_cases hi : i = 3 <;> by_cases hj : j = 3
  · rw [hi, hj]
  · rw [hi, Function.update_self, Function.update_of_ne hj] at h
    exact absurd h.symm (key j hj)
  · rw [hj, Function.update_self, Function.update_of_ne hi] at h
    exact absurd h (key i hi)
  · rw [Function.update_of_ne hi, Function.update_of_ne hj] at h
    exact square_inj hy h

private theorem change_closed {X : P → Config 4} (hX : ∀ i, Continuous fun q => X q i) :
    IsClosed ((⋃ σ : Fin 4 ≃ Fin 4, {q : P | Orthogonal (X q ∘ σ)}) ∪
      ⋃ σ : Fin 4 ≃ Fin 4, ({q : P | InThin (X q (σ 0)) (X q (σ 1)) (X q (σ 2))} ∩
        {q : P | InThin (X q (σ 0)) (X q (σ 1)) (X q (σ 3))})) := by
  have h1 : ∀ σ : Fin 4 ≃ Fin 4, IsClosed {q : P | Orthogonal (X q ∘ σ)} := fun σ => by
    have h : ∀ i, Continuous fun q => (X q ∘ σ) i := fun i => hX (σ i)
    exact orth_closed h
  have h2 : ∀ (σ : Fin 4 ≃ Fin 4) (k : Fin 4),
      IsClosed {q : P | InThin (X q (σ 0)) (X q (σ 1)) (X q (σ k))} := fun σ k =>
    thin_closed (hX (σ 0)) (hX (σ 1)) (hX (σ k))
  refine IsClosed.union ?_ ?_
  · exact isClosed_iUnion_of_finite h1
  · refine isClosed_iUnion_of_finite fun σ => ?_
    exact (h2 σ 2).inter (h2 σ 3)

private theorem exists_change {y : Config 4} (hy : SevenSign y) (h7 : classOf y = 7) :
    ∃ w, FirstChange squareVocab y 3 (vertexTarget y 3) w := by
  have hX : ∀ i, Continuous fun q : P => Function.update y 3 q i := fun i => by
    by_cases hi : i = 3
    · subst hi
      simpa only [Function.update_self] using continuous_id'
    · simpa only [Function.update_of_ne hi] using continuous_const
  have hS := change_closed hX
  obtain ⟨w, hw, hb, he⟩ := first_in hS (y 3) (vertexTarget y 3)
  refine ⟨w, hw, fun q hq hne => ?_, he.imp_right fun hwS => ?_⟩
  · change classOf (Function.update y 3 q) = classOf y
    rw [h7]
    have hn : ∀ q' ∈ segment ℝ (y 3) q, ¬ FitsClass 1 (Function.update y 3 q') := by
      rintro q' hq' ⟨σ, hσ⟩
      refine hb q' (seg_sub' hq hq') ?_ (Or.inl (Set.mem_iUnion.2 ⟨σ, hσ⟩))
      rintro rfl
      exact hne (seg_antisymm hq hq')
    have hqT : q ≠ vertexTarget y 3 := by
      rintro rfl
      exact hne (seg_antisymm hq hw)
    refine ((path_step hy (seg_sub' hw hq) hn).2.1 hqT).cls (hn q (right_mem_segment ℝ _ _)) ?_
    rintro ⟨σ, a, b, -⟩
    exact hb q hq hne (Or.inr (Set.mem_iUnion.2 ⟨σ, a, b⟩))
  · change classOf (Function.update y 3 w) ≠ classOf y
    rw [h7]
    rcases hwS with h | h
    · obtain ⟨σ, hσ⟩ := Set.mem_iUnion.1 h
      have := cls_le' (k := 1) (x := Function.update y 3 w) ⟨σ, hσ⟩
      omega
    · obtain ⟨σ, a, b⟩ := Set.mem_iUnion.1 h
      have := thin_low (path_inj hy.1 hw) σ a b
      omega

/-! ## The rule of class 7 without the labelling -/

private theorem upd_perm (x : Config 4) (σ : Fin 4 ≃ Fin 4) (j : Fin 4) (q : P) :
    Function.update (x ∘ σ) j q = Function.update x (σ j) q ∘ σ :=
  ucf_update_relabel x σ.injective j q

private theorem change_perm (x : Config 4) (σ : Fin 4 ≃ Fin 4) (i : Fin 4) (d w : P) :
    FirstChange squareVocab (x ∘ σ) i d w ↔ FirstChange squareVocab x (σ i) d w := by
  unfold FirstChange
  simp only [upd_perm, squareVocab_ok.cls_perm, Function.comp_apply]

private theorem label_seven {x : Config 4} (hx : Function.Injective x) (h7 : classOf x = 7) :
    ∃ e : Fin 4 ≃ Fin 4, SevenSign (x ∘ e) := by
  obtain ⟨-, -, hf⟩ := classOf_valid hx
  rw [h7] at hf
  obtain ⟨e, he⟩ := hf
  have low : ∀ k < 7, ¬ FitsClass k (x ∘ e) := fun k hk h =>
    not_fits_below x (h7 ▸ hk) (fits_of_comp e h)
  exact ⟨e, seven_sign he (low 4 (by norm_num)) (low 5 (by norm_num)) (low 6 (by norm_num))⟩

/-- The robot that moves and its target do not depend on the labelling. -/
private theorem label_unique {x : Config 4} {e e' : Fin 4 ≃ Fin 4} (h : SevenSign (x ∘ e))
    (hs' : SevenSign (x ∘ e')) :
    e' 3 = e 3 ∧ vertexTarget (x ∘ e') 3 = vertexTarget (x ∘ e) 3 := by
  have he : x ∘ e' = (x ∘ e) ∘ (e'.trans e.symm) := by
    funext i; simp
  have hs := hs'
  rw [he] at hs
  have h3 : (e'.trans e.symm) 3 = 3 := by
    by_contra hne
    -- robot `3` of `e` has another name `k ≠ 3` in `e'`
    obtain ⟨k, hk⟩ := (e'.trans e.symm).surjective 3
    have hk3 : k ≠ 3 := fun h0 => hne (h0 ▸ hk)
    obtain ⟨j, hj3, hjk⟩ : ∃ j : Fin 4, j ≠ 3 ∧ j ≠ k := by
      clear hk
      revert k; decide
    have a := hs.pos hj3 hk3
    rw [sd_perm h.1 _ hs.1, sd_perm h.1 _ hs.1, hk] at a
    exact absurd (h.2 _ fun h0 => hjk ((e'.trans e.symm).injective (h0.trans hk.symm)))
      (not_lt.2 a.le)
  refine ⟨?_, ?_⟩
  · have := congrArg e h3
    simpa using this
  · rw [he, ((guideline_geometry h.1).2 _ hs.1).1 3, h3]

private theorem way_iff {x : Config 4} (h7 : classOf x = 7) {e : Fin 4 ≃ Fin 4}
    (h : SevenSign (x ∘ e)) (i : Fin 4) (w : P) :
    Way squareVocab x i w ↔
      i = e 3 ∧ FirstChange squareVocab x (e 3) (vertexTarget (x ∘ e) 3) w ∨
        i ≠ e 3 ∧ w = x i := by
  have h7' : squareVocab.cls x = 7 := h7
  have low : ∀ (e' : Fin 4 ≃ Fin 4), ∀ k < 7, ¬ FitsClass k (x ∘ e') := fun e' k hk h =>
    not_fits_below x (h7 ▸ hk) (fits_of_comp e' h)
  unfold Way
  rw [h7']
  constructor
  · rintro (⟨h1, -⟩ | ⟨-, e', hl, hr⟩)
    · omega
    · change LabelledClass 7 (x ∘ e') at hl
      have hs' := seven_sign hl (low e' 4 (by norm_num)) (low e' 5 (by norm_num))
        (low e' 6 (by norm_num))
      obtain ⟨u1, u2⟩ := label_unique h hs'
      change DiscordantRule squareVocab (x ∘ e') (e'.symm i) w at hr
      rcases hr with ⟨hi, hc⟩ | ⟨hi, hw⟩
      · left
        have hi' : i = e' 3 := by rw [← hi]; simp
        rw [hi, change_perm, u1, u2] at hc
        exact ⟨hi'.trans u1, hc⟩
      · right
        refine ⟨fun h0 => hi ?_, by simpa using hw⟩
        rw [h0, ← u1]; simp
  · rintro hr
    refine Or.inr ⟨by norm_num, e, h.labelled, ?_⟩
    change DiscordantRule squareVocab (x ∘ e) (e.symm i) w
    rcases hr with ⟨hi, hc⟩ | ⟨hi, hw⟩
    · refine Or.inl ⟨by rw [hi]; simp, ?_⟩
      rw [hi, e.symm_apply_apply, change_perm]
      exact hc
    · exact Or.inr ⟨fun h0 => hi (by rw [← h0]; simp), by simpa using hw⟩

/-- No reservation is carried in class 7. -/
private theorem held_seven {x : Config 4} (h7 : classOf x = 7) {i : Fin 4} {p : P}
    (h : Held squareVocab x i p) : ∃ w, Way squareVocab x i w ∧ p ∈ segment ℝ (x i) w := by
  have h7' : squareVocab.cls x = 7 := h7
  rcases h with h | ⟨h2, -⟩ | ⟨h4 | h5, -⟩
  · exact h
  all_goals omega

/-! ## The three proof tasks -/

/-- In class 7 every robot has a waypoint, and every waypoint is nominal. -/
theorem squareVocab_way_seven : WayAt squareVocab 7 := by
  intro x i hx h7
  have h7 : classOf x = 7 := h7
  obtain ⟨e, he⟩ := label_seven hx h7
  constructor
  · by_cases hi : i = e 3
    · obtain ⟨w, hw⟩ := exists_change he ((squareVocab_ok.cls_perm x e).trans h7)
      exact ⟨w, (way_iff h7 he i w).2 (Or.inl ⟨hi, (change_perm x e 3 _ w).1 hw⟩)⟩
    · exact ⟨x i, (way_iff h7 he i _).2 (Or.inr ⟨hi, rfl⟩)⟩
  · intro w hw
    refine ⟨e, fun j => if j = 3 then vertexTarget (x ∘ e) 3 else (x ∘ e) j, ?_, ?_, ?_⟩
    · rw [h7]; exact he.labelled
    · rw [h7]
      exact ⟨by simp, fun j hj => by simp [hj]⟩
    · rw [h7]
      rcases (way_iff h7 he i w).1 hw with ⟨rfl, hc⟩ | ⟨hi, rfl⟩
      · simpa using hc.1
      · simpa using left_mem_segment ℝ _ _

/-- Everything about one held move in class 7. -/
private theorem move_seven {x : Config 4} {j : Fin 4} {p q : P} (hx : Function.Injective x)
    (h7 : classOf x = 7) (hp : Held squareVocab x j p) (hq : q ∈ segment ℝ (x j) p) :
    Function.Injective (Function.update x j q) ∧ Held squareVocab (Function.update x j q) j p ∧
      ∀ (i : Fin 4) (p' : P), i ≠ j → Held squareVocab x i p' →
        Held squareVocab (Function.update x j q) i p' := by
  obtain ⟨e, he⟩ := label_seven hx h7
  obtain ⟨w, hw, hpw⟩ := held_seven h7 hp
  rcases (way_iff h7 he j w).1 hw with ⟨rfl, hc⟩ | ⟨-, rfl⟩
  swap
  · -- a robot that stays
    rw [segment_same, Set.mem_singleton_iff] at hpw
    rw [hpw, segment_same, Set.mem_singleton_iff] at hq
    rw [hq, Function.update_eq_self]
    exact ⟨hx, hp, fun i p' _ h => h⟩
  obtain ⟨hwT, hb, hend⟩ := hc
  have hb : ∀ q' ∈ segment ℝ (x (e 3)) w, q' ≠ w →
      classOf (Function.update x (e 3) q') = 7 := fun q' h1 h2 => (hb q' h1 h2).trans h7
  have hqw : q ∈ segment ℝ (x (e 3)) w := seg_sub' hpw hq
  have hqT : q ∈ pathway (x ∘ e) 3 := seg_sub' hwT hqw
  have hcu : ∀ q', classOf (Function.update (x ∘ e) 3 q') =
      classOf (Function.update x (e 3) q') := fun q' => by
    rw [upd_perm]; exact squareVocab_ok.cls_perm _ e
  have hinj : Function.Injective (Function.update x (e 3) q) := by
    have := (path_inj he.1 hqT).comp e.symm.injective
    rw [upd_perm] at this
    simpa [Function.comp_assoc] using this
  -- the other robots have nothing booked
  have hoth : ∀ (i : Fin 4) (p' : P), i ≠ e 3 → Held squareVocab x i p' →
      p' = Function.update x (e 3) q i := by
    intro i p' hi h
    obtain ⟨w', hw', hp'⟩ := held_seven h7 h
    rcases (way_iff h7 he i w').1 hw' with ⟨h0, -⟩ | ⟨-, rfl⟩
    · exact absurd h0 hi
    · rw [Function.update_of_ne hi]
      rwa [segment_same, Set.mem_singleton_iff] at hp'
  have hcl := path_class he hqT (fun q' h1 h2 => by
    rw [hcu]
    refine hb q' (seg_sub' hqw h1) ?_
    rintro rfl
    exact h2 (seg_antisymm h1 hqw))
  rw [hcu] at hcl
  refine ⟨hinj, ?_⟩
  rcases hcl with ⟨h7n, -, hsn, hTn⟩ | h4
  · -- the class is still 7
    rw [upd_perm] at hsn hTn
    have hne : q ≠ w := by
      rintro rfl
      rcases hend with h0 | h0
      · -- the target has class at most 4
        have h1 := path_class he hqT (fun q' h1 h2 => by rw [hcu]; exact hb q' h1 h2)
        rcases h1 with h1 | h1
        · exact h1.2.1 h0
        · rw [hcu] at h1; omega
      · exact h0 (h7n.trans h7.symm)
    refine ⟨Or.inl ⟨w, (way_iff h7n hsn _ w).2 (Or.inl ⟨rfl, ?_⟩), ?_⟩, fun i p' hi h => ?_⟩
    · rw [hTn]
      refine ⟨?_, fun q' h1 h2 => ?_, ?_⟩
      · rw [Function.update_self]; exact seg_rest hwT hqw
      · rw [Function.update_self] at h1
        rw [Function.update_idem]
        refine (hb q' ?_ h2).trans h7n.symm
        exact (convex_segment _ _).segment_subset hqw (right_mem_segment ℝ _ _) h1
      · rw [Function.update_idem]
        exact hend.imp_right fun h0 h1 => h0 (h1.trans (h7n.trans h7.symm))
    · rw [Function.update_self]; exact seg_rest hpw hq
    · rw [hoth i p' hi h]
      exact Or.inl ⟨_, (way_iff h7n hsn i _).2 (Or.inr ⟨hi, rfl⟩), left_mem_segment ℝ _ _⟩
  · -- the class has changed, so the robot is at its booked point
    have hqe : q = w := by
      by_contra hne
      rw [hb q hqw hne] at h4
      omega
    have hpe : p = q := by
      rw [hqe] at hq ⊢
      exact seg_antisymm hpw hq
    have hex : ∀ i, ∃ w', Way squareVocab (Function.update x (e 3) q) i w' := by
      intro i
      have h1 := (classOf_valid hinj).1
      have hk : squareVocab.cls (Function.update x (e 3) q) =
        classOf (Function.update x (e 3) q) := rfl
      generalize classOf (Function.update x (e 3) q) = k at h1 h4 hk
      interval_cases k
      · exact (squareVocab_way_one _ i hinj hk).1
      · exact (squareVocab_way_two _ i hinj hk).1
      · exact (squareVocab_way_three _ i hinj hk).1
      · exact (squareVocab_way_four _ i hinj hk).1
    refine ⟨?_, fun i p' hi h => ?_⟩
    · obtain ⟨w', hw'⟩ := hex (e 3)
      refine Or.inl ⟨w', hw', ?_⟩
      rw [Function.update_self, hpe]
      exact left_mem_segment ℝ _ _
    · obtain ⟨w', hw'⟩ := hex i
      refine Or.inl ⟨w', hw', ?_⟩
      rw [hoth i p' hi h]
      exact left_mem_segment ℝ _ _

/-- In class 7 a held move causes no collision, and the class does not rise. -/
theorem squareVocab_step_seven : StepAt squareVocab 7 := by
  intro x j p q hx h7 hp hq
  have h := (move_seven hx h7 hp hq).1
  exact ⟨h, Or.inl (squareVocab_ok.cls_range _ h).2⟩

/-- In class 7 a held move keeps the reservations of all robots held. -/
theorem squareVocab_keep_seven : KeepAt squareVocab 7 := by
  intro x j p q hx h7 hp hq
  exact (move_seven hx h7 hp hq).2

end MobilityMatters.Survey.UniformCircleFormation.SquarePolicyTwo
