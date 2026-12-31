module

public import MobilityMatters.Survey.Separation.Opaque.Program

@[expose] public section

/-!
# Separation of opaque robots in SSYNC: the destination inside, and the sight of the diameter robots

Hub task #6879, part of the plan of #6840 for [Pyati2026Separation], Theorem 1, for the **repaired**
Con-SemCirc-Separation of `Opaque/Program.lean` (repairs G1 to G14, #6853).  **Neither Theorem 1 nor
the survey's row is proved here.**

## Source

[Pyati2026Separation], arXiv version 2510.22434 (the journal version was not read), proof of Lemma 6,
p. 22: "In this way, during this stage, all the robots can see the two diameter robots", and "at any
given cycle, only one robot moves from each half of the semicircle".  The paper gives no argument for
the sight of the diameter robot of the own half.  Repair G12 chooses the places inside in general
position; this file proves that such a place exists and that it is enough.

| source | Lean name | status |
|---|---|---|
| repair G12: some candidate is a good point | `exists_goodPt` | PROVED |
| G12: `innerPt` is a good point, `cand j s 0` is never the value for "none" | `innerPt_good` | PROVED |
| G12: the hypotheses hold wherever the program calls `innerPt` | `goIn_good`, `leadOne_good` | PROVED |
| p. 15, G11: the place is on semicircle `j`, of radius `j / k` | `innerPt_place` | PROVED |
| stages 4 and 5: the moves of a robot in a legal state of the last stage | `legit_act` | PROVED |
| G12: the destinations of two robots that go inside in one round agree up to reflection | `in_pair` | PROVED (CONDITIONAL: both are in legal states of the last stage) |
| p. 22, "only one robot moves from each half", for the moves to the inside only | `in_mirror`, `in_half_unique`, `in_card_le_two` | PROVED (CONDITIONAL: the robots that go inside are in legal states of the last stage) |
| p. 22, the invariant before anybody is inside | `wide_of_onC` | PROVED |
| p. 22, one round keeps the general position and the diameter | `lastStage_step` | PROVED (CONDITIONAL: the hypotheses below hold at the start of the round) |
| p. 22, "all the robots can see the two diameter robots" | `lastStage_sight` | PROVED (CONDITIONAL: the hypotheses below hold at the start of the round) |
| Lemma 6, p. 22, O(n) epochs, no collision | none | NOT STATED |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The hypotheses

* `exists_goodPt` and `innerPt_good` use **nothing about what is seen**: only `1 ≤ j ≤ k` and that the
  half is `1` or `-1`.  A height excludes one candidate and a line two, in each half, because the
  candidates are different points of one circle at different heights.
* `goIn_good` uses that the observer is on a grid point (`GridOK`) and not in the last sector
  (`MeU`); `leadOne_good` that the leader shows a quiet code and is told a number below `k` (`Mark`).
* `in_pair`, `in_mirror`, `in_half_unique` and `in_card_le_two` are about one configuration in unit
  coordinates (`UnitWorld`) and robots whose views are `Legit`.  They do not bound the robots that move
  on the semicircle in the same round.
* `lastStage_step` and `lastStage_sight` are about one round of `absStep`, for every set of active
  robots and one arbitrary sign per robot.  They use: every colour is on two robots; the positions are
  distinct; `Diam` (two robots on one level, all others strictly below them in the closed disc); `Wide`
  (the robots **and the special places** are in general position); and `Legit` for the view of every
  active robot that is no diameter robot, in its own frame.

`Diam` and `Wide` are proved for the next round too.  That the positions stay distinct (#6878) and that
the states stay legal are **not** proved here, so this is one step of an induction, not a statement
about all rounds.  `Wide` holds for free while all robots are on the semicircle.  It does **not**
follow from `Legit`, whose `GeneralPos` is about the robots only: a start may have a robot inside on
the line through an end of the diameter and a slot that is still empty.  That such a start breaks the
step is by reading only: not simulated, and there is no counterexample in Lean.  Runs that enter the
last stage with such a robot inside are not covered.  Rounds in which a leader shows a command to move
(a code above `1 + k`) are not covered either, because `Legit` excludes them for the robots that see
the leader.
-/

namespace MobilityMatters.Survey.Separation.Opaque.InnerPoint

open MobilityMatters.Plane
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Program.DiscView

noncomputable section

open Classical

/-! ## Lines, circles and general position -/

/-- The mirror image in the vertical axis (`s = -1`) or the point itself (`s = 1`). -/
def refl (s : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (s * z.1, z.2)

/-- No three different points of `W` are on one line. -/
def GenPos (W : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ W, ∀ q ∈ W, ∀ r ∈ W, p ≠ q → p ≠ r → q ≠ r → ¬ Coll p q r

/-- `z` and its mirror image are at the height of no point of `Q` and on no line through two points
of `Q`: `DiscView.GoodPt` for any set of points. -/
def Good (Q : Set (ℝ × ℝ)) (z : ℝ × ℝ) : Prop :=
  ∀ z', (z' = z ∨ z' = refl (-1) z) →
    (∀ q ∈ Q, q.2 ≠ z'.2) ∧ ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → ¬ Coll z' q q'

theorem coll_swap {p q r : ℝ × ℝ} (h : Coll p q r) : Coll p r q := by
  unfold Coll at *; linarith
theorem coll_rot {p q r : ℝ × ℝ} (h : Coll p q r) : Coll q r p := by
  unfold Coll at *; linarith

/-- Three points on the line through two different points are on one line. -/
theorem coll_of_line {q q' a b c : ℝ × ℝ} (hq : q ≠ q') (ha : Coll a q q') (hb : Coll b q q')
    (hc : Coll c q q') : Coll a b c := by
  unfold Coll at *
  by_cases h : q.1 = q'.1
  · have h2 : q.2 - q'.2 ≠ 0 := fun h' => hq (Prod.ext h (by linarith))
    apply mul_right_cancel₀ h2
    linear_combination (c.2 - a.2) * hb - (c.2 - b.2) * ha - (b.2 - a.2) * hc
  · have h2 : q'.1 - q.1 ≠ 0 := fun h' => h (by linarith)
    apply mul_right_cancel₀ h2
    linear_combination (-(c.1 - a.1)) * hb + (c.1 - b.1) * ha + (b.1 - a.1) * hc

/-- Three different points of one circle around the origin are not on one line. -/
theorem circle_not_coll {R : ℝ} {a b c : ℝ × ℝ} (ha : a.1 ^ 2 + a.2 ^ 2 = R)
    (hb : b.1 ^ 2 + b.2 ^ 2 = R) (hc : c.1 ^ 2 + c.2 ^ 2 = R) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : ¬ Coll a b c := by
  intro h
  unfold Coll at h
  obtain ⟨t, h1, h2⟩ : ∃ t : ℝ, c.1 - a.1 = t * (b.1 - a.1) ∧ c.2 - a.2 = t * (b.2 - a.2) := by
    by_cases h0 : b.1 = a.1
    · have h2 : b.2 - a.2 ≠ 0 := fun h' => hab (Prod.ext h0.symm (by linarith))
      refine ⟨(c.2 - a.2) / (b.2 - a.2), ?_, by field_simp⟩
      rw [h0, sub_self, zero_mul] at h
      rw [h0, sub_self, mul_zero]
      exact (mul_eq_zero.1 h.symm).resolve_right h2
    · have h2 : b.1 - a.1 ≠ 0 := fun h' => h0 (by linarith)
      refine ⟨(c.1 - a.1) / (b.1 - a.1), by field_simp, ?_⟩
      field_simp; linarith
  have hd : (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 ≠ 0 := by
    intro h'
    exact hab (Prod.ext (by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)])
      (by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]))
  have e1 : c.1 = a.1 + t * (b.1 - a.1) := by linarith
  have e2 : c.2 = a.2 + t * (b.2 - a.2) := by linarith
  have key : t * (t - 1) * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) = 0 := by
    rw [e1, e2] at hc
    linear_combination hc - ha - t * (hb - ha)
  rcases mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_right hd) with h' | h'
  · exact hac (Prod.ext (by rw [e1, h']; ring) (by rw [e2, h']; ring))
  · have : t = 1 := by linarith
    exact hbc (Prod.ext (by rw [e1, this]; ring) (by rw [e2, this]; ring))

theorem GenPos.mono {W W' : Set (ℝ × ℝ)} (h : W ⊆ W') (hW : GenPos W') : GenPos W :=
  fun p hp q hq r hr => hW p (h hp) q (h hq) r (h hr)

/-- Points of one circle are in general position. -/
theorem genPos_of_circle {W : Set (ℝ × ℝ)} (h : ∀ z ∈ W, OnC z) : GenPos W :=
  fun p hp q hq r hr => circle_not_coll (h p hp) (h q hq) (h r hr)

theorem genPos_insert {W : Set (ℝ × ℝ)} (hW : GenPos W) {x : ℝ × ℝ}
    (hx : ∀ q ∈ W, ∀ q' ∈ W, q ≠ q' → ¬ Coll x q q') : GenPos (insert x W) := by
  rintro p (rfl | hp) q (rfl | hq) r (rfl | hr) h1 h2 h3 hc
  all_goals first
    | exact h1 rfl
    | exact h2 rfl
    | exact h3 rfl
    | exact hx _ hq _ hr h3 hc
    | exact hx _ hr _ hp h2.symm (coll_rot hc)
    | exact hx _ hp _ hq h1 (coll_rot (coll_rot hc))
    | exact hW _ hp _ hq _ hr h1 h2 h3 hc

/-- **A good point and its mirror image keep the general position**, also if both are added. -/
theorem genPos_good {Q : Set (ℝ × ℝ)} (hQ : GenPos Q) {z : ℝ × ℝ} (hz : Good Q z) (h0 : z.1 ≠ 0) :
    GenPos (insert (refl (-1) z) (insert z Q)) := by
  have h1 := hz z (Or.inl rfl)
  have h2 := hz _ (Or.inr rfl)
  have hline : ∀ q ∈ Q, ¬ Coll (refl (-1) z) z q := by
    intro q hq hc
    have := h1.1 q hq
    simp only [Coll, refl] at hc
    have h3 : (2 * z.1) * (q.2 - z.2) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact h0 (by linarith)
    · exact this (by linarith)
  refine genPos_insert (genPos_insert hQ h1.2) ?_
  rintro q (rfl | hq) q' (rfl | hq') hne hc
  · exact hne rfl
  · exact hline _ hq' hc
  · exact hline _ hq (coll_swap hc)
  · exact h2.2 _ hq _ hq' hne hc

/-! ## A good candidate exists -/

section Exists

variable {m : ℕ} (D : DiscView m)

theorem n_pos : 0 < D.n := Nat.succ_pos _

variable {D}

theorem I_pos (hk : 0 < D.k) : 0 < D.I := by
  have := n_pos D
  unfold DiscView.I; positivity

theorem alpha_pos (hk : 0 < D.k) : 0 < D.alpha := by
  have : (0 : ℝ) < D.I := by exact_mod_cast I_pos hk
  unfold DiscView.alpha; have := Real.pi_pos; positivity

theorem I_alpha (hk : 0 < D.k) : (D.I : ℝ) * D.alpha = Real.pi / 2 := by
  have : (0 : ℝ) < D.I := by exact_mod_cast I_pos hk
  unfold DiscView.alpha; field_simp

/-- The angle of a candidate. -/
def ang (D : DiscView m) (j t : ℕ) : ℝ :=
  ((j - 1) * (2 * D.n) : ℕ) * D.alpha + D.n * D.alpha / (t + 2)

theorem sector_le {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ D.k) : (j - 1) * (2 * D.n) + 2 * D.n ≤ D.I := by
  have h : j - 1 + 1 ≤ D.k := by omega
  calc (j - 1) * (2 * D.n) + 2 * D.n = (j - 1 + 1) * (2 * D.n) := by ring
    _ ≤ D.k * (2 * D.n) := Nat.mul_le_mul_right _ h
    _ = D.I := by unfold DiscView.I; ring

theorem ang_mem {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ D.k) (t : ℕ) :
    0 < ang D j t ∧ ang D j t < Real.pi / 2 := by
  have hk : 0 < D.k := by omega
  have ha := alpha_pos hk
  have hn : (0 : ℝ) < D.n := by exact_mod_cast n_pos D
  have hle : (((j - 1) * (2 * D.n) : ℕ) : ℝ) + 2 * D.n ≤ D.I := by exact_mod_cast sector_le h1 hj
  have hq : D.n * D.alpha / ((t : ℝ) + 2) ≤ D.n * D.alpha := by
    apply div_le_self (by positivity)
    have : (0 : ℝ) ≤ t := t.cast_nonneg
    linarith
  refine ⟨by unfold ang; positivity, ?_⟩
  rw [← I_alpha hk]
  unfold ang
  nlinarith [mul_le_mul_of_nonneg_right hle ha.le, mul_pos hn ha]

theorem sin_inj {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ Real.pi / 2) (hy : 0 ≤ y) (hy' : y ≤ Real.pi / 2)
    (h : Real.sin x = Real.sin y) : x = y :=
  Real.injOn_sin ⟨by linarith [Real.pi_pos], hx'⟩ ⟨by linarith [Real.pi_pos], hy'⟩ h

/-- The candidates have different heights. -/
theorem cand_height_injective {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ D.k) (s : ℝ) :
    Function.Injective fun t => (D.cand j s t).2 := by
  intro t t' h
  have hk : 0 < D.k := by omega
  have hr : (0 : ℝ) < (j : ℝ) / D.k := by
    have : (0 : ℝ) < j := by exact_mod_cast h1
    have : (0 : ℝ) < D.k := by exact_mod_cast hk
    positivity
  have h' : Real.sin (ang D j t) = Real.sin (ang D j t') :=
    mul_left_cancel₀ hr.ne' (neg_inj.1 h)
  have e := sin_inj (ang_mem h1 hj t).1.le (ang_mem h1 hj t).2.le (ang_mem h1 hj t').1.le
    (ang_mem h1 hj t').2.le h'
  have hb : (0 : ℝ) < D.n * D.alpha := by
    have : (0 : ℝ) < D.n := by exact_mod_cast n_pos D
    have := alpha_pos hk; positivity
  unfold ang at e
  have e2 := add_left_cancel e
  have p1 : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  have p2 : (0 : ℝ) < (t' : ℝ) + 2 := by positivity
  rw [div_eq_div_iff p1.ne' p2.ne'] at e2
  have e3 := mul_left_cancel₀ hb.ne' e2
  exact_mod_cast (by linarith : (t : ℝ) = t')

theorem polar_sq {s : ℝ} (hs : s = 1 ∨ s = -1) (θ r : ℝ) :
    (polar s θ r).1 ^ 2 + (polar s θ r).2 ^ 2 = r ^ 2 := by
  have h := Real.sin_sq_add_cos_sq θ
  have h2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  simp only [polar]
  linear_combination r ^ 2 * h + r ^ 2 * Real.cos θ ^ 2 * h2

theorem refl_polar (s θ r : ℝ) : refl (-1) (polar s θ r) = polar (-s) θ r :=
  Prod.ext (by simp only [refl, polar]; ring) rfl

/-- Only finitely many candidates of one half are at the height of a point of `Q` or on a line
through two points of `Q`. -/
theorem finite_bad (Q : Finset (ℝ × ℝ)) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ D.k) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    {t | ¬ ((∀ q ∈ Q, q.2 ≠ (D.cand j s t).2) ∧
      ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → ¬ Coll (D.cand j s t) q q')}.Finite := by
  have hinj := cand_height_injective h1 hj s
  have hA : (⋃ q ∈ Q, {t | q.2 = (D.cand j s t).2}).Finite := by
    refine Q.finite_toSet.biUnion fun q _ => Set.Subsingleton.finite ?_
    intro t ht t' ht'
    exact hinj (ht.symm.trans ht')
  have hB : (⋃ x ∈ (Q ×ˢ Q).filter (fun x => x.1 ≠ x.2),
      {t | Coll (D.cand j s t) x.1 x.2}).Finite := by
    refine (Finset.finite_toSet _).biUnion fun x hx => ?_
    have hne : x.1 ≠ x.2 := (Finset.mem_filter.1 hx).2
    by_contra hinf
    obtain ⟨T, hT, hc⟩ := Set.Infinite.exists_subset_card_eq hinf 3
    obtain ⟨t1, t2, t3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.1 hc
    have hd : ∀ t t', t ≠ t' → D.cand j s t ≠ D.cand j s t' :=
      fun t t' h h' => h (hinj (congrArg Prod.snd h'))
    exact circle_not_coll (polar_sq hs _ _) (polar_sq hs _ _) (polar_sq hs _ _)
      (hd _ _ h12) (hd _ _ h13) (hd _ _ h23)
      (coll_of_line hne (hT (by simp)) (hT (by simp)) (hT (by simp)))
  refine (hA.union hB).subset ?_
  intro t ht
  by_contra hcon
  apply ht
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
    Finset.mem_filter, Finset.mem_product] at hcon
  exact ⟨fun q hq h => hcon.1 q hq h, fun q hq q' hq' hne h => hcon.2 (q, q') ⟨⟨hq, hq'⟩, hne⟩ h⟩

/-- **A good candidate exists**, for every view: the semicircle number `j` has to be one of
`1, ..., k` and the half `s` one of `1`, `-1`.  Nothing else about the view is used. -/
theorem exists_goodPt (D : DiscView m) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ D.k) {s : ℝ}
    (hs : s = 1 ∨ s = -1) : ∃ t, D.GoodPt (D.cand j s t) := by
  have hs' : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
  obtain ⟨t, ht⟩ := ((finite_bad (D.special ∪ D.others.image Prod.fst) h1 hj hs).union
    (finite_bad (D.special ∪ D.others.image Prod.fst) h1 hj hs')).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at ht
  refine ⟨t, ?_⟩
  intro z' hz'
  rcases Finset.mem_insert.1 hz' with rfl | hz'
  · exact ht.1
  · rw [Finset.mem_singleton.1 hz']
    have : ((-(D.cand j s t).1, (D.cand j s t).2) : ℝ × ℝ) = D.cand j (-s) t :=
      Prod.ext (by simp only [DiscView.cand, polar]; ring) rfl
    rw [this]; exact ht.2

/-- **The destination inside is a good point**: the value `cand j s 0` for "no good candidate" is
never used. -/
theorem innerPt_good (D : DiscView m) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ D.k) {s : ℝ}
    (hs : s = 1 ∨ s = -1) : D.GoodPt (D.innerPt j s) := by
  have h := exists_goodPt D h1 hj hs
  unfold DiscView.innerPt
  rw [dite_eq_left h]
  exact Nat.find_spec h

/-- The destination inside is strictly below the diameter, off the vertical axis, and on the
semicircle of radius `j / k`. -/
theorem innerPt_place (D : DiscView m) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ D.k) {s : ℝ}
    (hs : s = 1 ∨ s = -1) : (D.innerPt j s).1 ≠ 0 ∧ (D.innerPt j s).2 < 0 ∧
      (D.innerPt j s).1 ^ 2 + (D.innerPt j s).2 ^ 2 = ((j : ℝ) / D.k) ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, D.innerPt j s = D.cand j s t := by
    unfold DiscView.innerPt; split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  have hr : (0 : ℝ) < (j : ℝ) / D.k := by
    have : (0 : ℝ) < j := by exact_mod_cast h1
    have : (0 : ℝ) < D.k := by exact_mod_cast (by omega : 0 < D.k)
    positivity
  have ha := ang_mem (D := D) h1 hj t
  have hc : 0 < Real.cos (ang D j t) := Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1, ha.2], ha.2⟩
  have hsn : 0 < Real.sin (ang D j t) := Real.sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.1, ha.2])
  rw [ht]
  refine ⟨?_, ?_, polar_sq hs _ _⟩
  · show s * ((j : ℝ) / D.k) * Real.cos (ang D j t) ≠ 0
    have : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    positivity
  · show -((j : ℝ) / D.k * Real.sin (ang D j t)) < 0
    have := mul_pos hr hsn
    linarith

end Exists

/-! ## The special places -/

section Places

variable {m : ℕ} {D : DiscView m}

/-- The special places as a set that depends only on the number `N` of robots and the number `K` of
colours: the ends of the diameter, the plain and marked slots, and the codes below `2 + K`. -/
def places (N K : ℕ) : Set (ℝ × ℝ) :=
  {z | z = endL ∨ z = endR ∨ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ((∃ i : ℕ, (1 ≤ i ∧ i + 1 < 2 * N * K ∧ (i - 1) % (2 * N) + 1 ≤ N + K) ∧
        z = polar s (i * (Real.pi / (2 * ((2 * N * K : ℕ) : ℝ)))) 1) ∨
      ∃ g : ℕ, g < 2 + K ∧ z = polar s (Real.pi / 2 - Real.pi / (2 * ((2 * N * K : ℕ) : ℝ)) * (g + 1) /
        (((2 + K + 2 * N * K * (2 * N * K + 3) : ℕ) : ℝ) + 1)) 1)}

theorem slot_iff (i : ℕ) : D.Slot i ↔ 1 ≤ i ∧ i + 1 < D.I ∧ D.off i ≤ D.n + D.k := by
  unfold DiscView.Slot DiscView.Plain DiscView.mark
  split_ifs <;> omega

theorem mem_special (z : ℝ × ℝ) : z ∈ D.special ↔ z ∈ places D.n D.k := by
  have hI : ∀ i, D.Slot i → i ∈ (Finset.range D.I).filter D.Slot := fun i h =>
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := (slot_iff i).1 h; omega), h⟩
  constructor
  · intro h
    simp only [DiscView.special, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_range, Finset.mem_filter] at h
    rcases h with ((h | h) | (⟨i, h, rfl⟩ | ⟨i, h, rfl⟩)) | (⟨g, h, rfl⟩ | ⟨g, h, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨1, Or.inl rfl, Or.inl ⟨i, (slot_iff i).1 h.2, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨-1, Or.inr rfl, Or.inl ⟨i, (slot_iff i).1 h.2, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨1, Or.inl rfl, Or.inr ⟨g, h, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨-1, Or.inr rfl, Or.inr ⟨g, h, rfl⟩⟩)
  · intro h
    simp only [DiscView.special, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_range]
    rcases h with h | h | ⟨s, hs, ⟨i, h, hz⟩ | ⟨g, h, hz⟩⟩
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · have hi := hI i ((slot_iff i).2 h)
      rcases hs with rfl | rfl
      · exact Or.inl (Or.inr (Or.inl ⟨i, hi, hz.symm⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨i, hi, hz.symm⟩))
    · rcases hs with rfl | rfl
      · exact Or.inr (Or.inl ⟨g, h, hz.symm⟩)
      · exact Or.inr (Or.inr ⟨g, h, hz.symm⟩)

theorem places_onC {N K : ℕ} {z : ℝ × ℝ} (h : z ∈ places N K) : OnC z := by
  have hp : ∀ s θ, (s = 1 ∨ s = -1) → OnC (polar s θ 1) := fun s θ hs => by
    unfold OnC; rw [polar_sq hs]; norm_num
  rcases h with rfl | rfl | ⟨s, hs, ⟨i, -, rfl⟩ | ⟨g, -, rfl⟩⟩
  · simp [OnC, endL]
  · simp [OnC, endR]
  · exact hp _ _ hs
  · exact hp _ _ hs

theorem refl_refl {s : ℝ} (hs : s = 1 ∨ s = -1) (z : ℝ × ℝ) : refl s (refl s z) = z := by
  rcases hs with rfl | rfl <;> simp [refl]

theorem refl_one (z : ℝ × ℝ) : refl 1 z = z := by simp [refl]

theorem refl_places {N K : ℕ} {s : ℝ} (hs : s = 1 ∨ s = -1) {z : ℝ × ℝ} (h : z ∈ places N K) :
    refl s z ∈ places N K := by
  rcases hs with rfl | rfl
  · rwa [refl_one]
  · rcases h with rfl | rfl | ⟨s, hs, ⟨i, hi, rfl⟩ | ⟨g, hg, rfl⟩⟩
    · exact Or.inr (Or.inl (by simp [refl, endL, endR]))
    · exact Or.inl (by simp [refl, endL, endR])
    · exact Or.inr (Or.inr ⟨-s, by rcases hs with rfl | rfl <;> simp, Or.inl ⟨i, hi, refl_polar _ _ _⟩⟩)
    · exact Or.inr (Or.inr ⟨-s, by rcases hs with rfl | rfl <;> simp, Or.inr ⟨g, hg, refl_polar _ _ _⟩⟩)

/-- The special places are in general position: they are on one circle. -/
theorem genPos_places (N K : ℕ) : GenPos (places N K) := genPos_of_circle fun _ => places_onC

theorem grid_mem {s : ℝ} (hs : s = 1 ∨ s = -1) {i : ℕ} (h : D.Slot i) :
    D.grid s i ∈ D.special ∧ (D.grid s i).2 < 0 := by
  have hi := (slot_iff i).1 h
  refine ⟨(mem_special _).2 (Or.inr (Or.inr ⟨s, hs, Or.inl ⟨i, hi, rfl⟩⟩)), ?_⟩
  have hk : 0 < D.k := by
    rcases Nat.eq_zero_or_pos D.k with h0 | h0
    · have : D.I = 0 := by unfold DiscView.I; rw [h0]; simp
      omega
    · exact h0
  have ha := alpha_pos hk
  have h1 : (0 : ℝ) < i := by exact_mod_cast hi.1
  have h2 : (i : ℝ) < D.I := by exact_mod_cast (by omega : i < D.I)
  have h3 : (i : ℝ) * D.alpha < Real.pi / 2 := by
    rw [← I_alpha hk]; exact mul_lt_mul_of_pos_right h2 ha
  have := Real.sin_pos_of_pos_of_lt_pi (mul_pos h1 ha) (by linarith [Real.pi_pos])
  show -(1 * Real.sin (i * D.alpha)) < 0
  linarith

theorem codePt_mem {s : ℝ} (hs : s = 1 ∨ s = -1) {g : ℕ} (h : g < 2 + D.k) (hk : 0 < D.k) :
    D.codePt s g ∈ D.special ∧ (D.codePt s g).2 < 0 := by
  refine ⟨(mem_special _).2 (Or.inr (Or.inr ⟨s, hs, Or.inr ⟨g, h, rfl⟩⟩)), ?_⟩
  have ha := alpha_pos hk
  have hG : (g : ℝ) + 1 ≤ (D.G : ℝ) + 1 := by
    have : g ≤ D.G := by unfold DiscView.G; omega
    have : (g : ℝ) ≤ D.G := by exact_mod_cast this
    linarith
  have hI : (1 : ℝ) ≤ D.I := by exact_mod_cast I_pos hk
  have e : D.alpha * ((g : ℝ) + 1) / ((D.G : ℝ) + 1) ≤ D.alpha := by
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hG ha.le
  have e0 : 0 < D.alpha * ((g : ℝ) + 1) / ((D.G : ℝ) + 1) := by positivity
  have hI2 : 2 ≤ D.I := by
    have := n_pos D
    unfold DiscView.I; nlinarith [Nat.mul_le_mul this hk]
  have e2 : D.alpha < Real.pi / 2 := by
    rw [← I_alpha hk]
    have : (2 : ℝ) ≤ D.I := by exact_mod_cast hI2
    nlinarith
  have := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 2 - D.alpha * ((g : ℝ) + 1) / ((D.G : ℝ) + 1))
    (by linarith) (by linarith [Real.pi_pos])
  show -(1 * Real.sin _) < 0
  linarith

end Places

/-! ## The moves of the last stage, in one view -/

section Act

variable {m : ℕ} {D : DiscView m}

theorem side_pm {z : ℝ × ℝ} (h : z.1 ≠ 0) : side z = 1 ∨ side z = -1 := by
  unfold side
  rcases lt_or_gt_of_ne h with h | h
  · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h]; exact Or.inr rfl
  · rw [ite_eq_left h]; exact Or.inl rfl

theorem ownSide_pm (z : ℝ × ℝ) : ownSide z = 1 ∨ ownSide z = -1 := by
  unfold ownSide side
  split_ifs <;> simp_all

theorem eq_polar {z : ℝ × ℝ} (h : OnC z) {θ : ℝ} (h2 : z.2 = -Real.sin θ) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ z = polar s θ 1 := by
  have h3 : z.1 ^ 2 = Real.cos θ ^ 2 := by
    have := Real.sin_sq_add_cos_sq θ
    unfold OnC at h; rw [h2] at h; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
  · exact ⟨1, Or.inl rfl, Prod.ext (by simp [polar, h4]) (by simp [polar, h2])⟩
  · exact ⟨-1, Or.inr rfl, Prod.ext (by simp [polar, h4]) (by simp [polar, h2])⟩

theorem idx_spec {z : ℝ × ℝ} (h : 0 < D.idx z) :
    D.idx z < D.I ∧ z.2 = -Real.sin (D.idx z * D.alpha) := by
  unfold DiscView.idx at *
  split_ifs at h ⊢ with h'
  · exact (Nat.find_spec h').2
  · exact absurd h (lt_irrefl _)

theorem code_spec {z : ℝ × ℝ} (h : 0 < D.code z) :
    z.1 ≠ 0 ∧ z.2 = -Real.sin (Real.pi / 2 - D.alpha * (D.code z + 1) / (D.G + 1)) := by
  unfold DiscView.code at *
  split_ifs at h ⊢ with h'
  · exact (Nat.find_spec h').2
  · exact absurd h (lt_irrefl _)

theorem k_pos_of_I {i : ℕ} (h : i < D.I) : 0 < D.k := by
  rcases Nat.eq_zero_or_pos D.k with h0 | h0
  · have : D.I = 0 := by unfold DiscView.I; rw [h0]; simp
    omega
  · exact h0

theorem grid_off_axis {z : ℝ × ℝ} (hC : OnC z) (h : 0 < D.idx z) : z.1 ≠ 0 := by
  obtain ⟨h1, h2⟩ := idx_spec h
  have hk := k_pos_of_I h1
  obtain ⟨s, hs, e⟩ := eq_polar hC h2
  have ha := alpha_pos hk
  have h3 : (D.idx z : ℝ) * D.alpha < Real.pi / 2 := by
    rw [← I_alpha hk]; exact mul_lt_mul_of_pos_right (by exact_mod_cast h1) ha
  have h4 : 0 < (D.idx z : ℝ) * D.alpha := mul_pos (by exact_mod_cast h) ha
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith, h3⟩
  rw [congrArg Prod.fst e]
  show s * 1 * Real.cos _ ≠ 0
  have : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  exact mul_ne_zero (mul_ne_zero this one_ne_zero) hc.ne'

theorem special_of_slot {z : ℝ × ℝ} (hC : OnC z) (h : D.Slot (D.idx z)) : z ∈ D.special := by
  obtain ⟨-, h2⟩ := idx_spec ((slot_iff _).1 h).1
  obtain ⟨s, hs, e⟩ := eq_polar hC h2
  have h3 : D.grid s (D.idx z) ∈ D.special := (grid_mem hs h).1
  have e' : z = D.grid s (D.idx z) := e
  rw [e']; exact h3

theorem special_of_quiet {z : ℝ × ℝ} (hC : OnC z) (hk : 0 < D.k) (h : D.Quiet (D.code z)) :
    z ∈ D.special := by
  obtain ⟨-, h2⟩ := code_spec h.1
  obtain ⟨s, hs, e⟩ := eq_polar hC h2
  have h3 : D.codePt s (D.code z) ∈ D.special := (codePt_mem hs (by have := h.2; omega) hk).1
  have e' : z = D.codePt s (D.code z) := e
  rw [e']; exact h3

theorem sect_le {i : ℕ} (hi : i < D.I) : 1 ≤ D.sect i ∧ D.sect i ≤ D.k := by
  refine ⟨Nat.succ_pos _, ?_⟩
  have hn := n_pos D
  have : (i - 1) / (2 * D.n) < D.k := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have : D.I = D.k * (2 * D.n) := by unfold DiscView.I; ring
    omega
  exact this

theorem off_eq {j t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ 2 * D.n) :
    D.off ((j - 1) * (2 * D.n) + t) = t := by
  have e : (j - 1) * (2 * D.n) + t - 1 = (t - 1) + (2 * D.n) * (j - 1) := by
    rw [Nat.mul_comm (2 * D.n)]; omega
  unfold DiscView.off
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

theorem slot_mk {j t : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ D.k) (h1 : 1 ≤ t) (h2 : t ≤ D.n + D.k)
    (hn : D.k + 2 ≤ D.n) : D.Slot ((j - 1) * (2 * D.n) + t) := by
  have := sector_le hj1 hj
  refine (slot_iff _).2 ⟨by omega, by omega, ?_⟩
  rw [off_eq h1 (by omega)]; exact h2

theorem rest_card : D.rest.card < D.n :=
  Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _))

/-- A sector has a free plain slot. -/
theorem freeSlot_slot {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ D.k) (hn : D.k + 2 ≤ D.n) (s : ℝ) :
    D.Slot (D.freeSlot s j) := by
  have hk : 0 < D.k := by omega
  have hsec := sector_le hj1 hj
  have hex : ∃ t : ℕ, t ≤ D.n ∧ 1 ≤ t ∧
      ∀ o ∈ D.rest, o.1 ≠ D.grid s ((j - 1) * (2 * D.n) + t) := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.Icc 1 D.n).image (fun t => D.grid s ((j - 1) * (2 * D.n) + t)) ⊆
        D.rest.image Prod.fst := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨o, ho, e⟩ := hcon t (Finset.mem_Icc.1 ht).2 (Finset.mem_Icc.1 ht).1
      exact Finset.mem_image.2 ⟨o, ho, e⟩
    have hinj : Set.InjOn (fun t => D.grid s ((j - 1) * (2 * D.n) + t)) (Finset.Icc 1 D.n) := by
      intro t ht t' ht' e
      have ht := Finset.mem_Icc.1 (Finset.mem_coe.1 ht)
      have ht' := Finset.mem_Icc.1 (Finset.mem_coe.1 ht')
      have e2 : Real.sin ((((j - 1) * (2 * D.n) + t : ℕ) : ℝ) * D.alpha) =
          Real.sin ((((j - 1) * (2 * D.n) + t' : ℕ) : ℝ) * D.alpha) := by
        have := congrArg Prod.snd e
        simpa [DiscView.grid, polar] using this
      have ha := alpha_pos hk
      have hb : ∀ i : ℕ, i ≤ D.I → (i : ℝ) * D.alpha ≤ Real.pi / 2 := fun i hi => by
        rw [← I_alpha hk]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) ha.le
      have e3 := sin_inj (by positivity) (hb _ (by omega)) (by positivity) (hb _ (by omega)) e2
      have e4 := mul_right_cancel₀ ha.ne' e3
      have e5 : (j - 1) * (2 * D.n) + t = (j - 1) * (2 * D.n) + t' := by exact_mod_cast e4
      omega
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at h1
    have h2 := (Finset.card_image_le (s := D.rest) (f := Prod.fst)).trans_lt rest_card
    omega
  obtain ⟨t, h1, h2⟩ := hex
  have hex' : ∃ t : ℕ, 1 ≤ t ∧ ∀ o ∈ D.rest, o.1 ≠ D.grid s ((j - 1) * (2 * D.n) + t) := ⟨t, h2⟩
  unfold DiscView.freeSlot
  rw [dite_eq_left hex']
  have h3 : Nat.find hex' ≤ t := Nat.find_min' hex' h2
  exact slot_mk hj1 hj (Nat.find_spec hex').1 (by omega) hn

theorem markSlot_slot {j v : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ D.k) (hv : v ≤ D.k)
    (hn : D.k + 2 ≤ D.n) : D.Slot (D.markSlot j v) := by
  have := n_pos D
  unfold DiscView.markSlot
  rw [Nat.add_assoc]
  exact slot_mk hj1 hj (by omega) (by omega) hn

/-- With one colour at both ends of the diameter there are at least two robots more than colours. -/
theorem k_add_two_le (h : D.SameEnds) : D.k + 2 ≤ D.n := by
  obtain ⟨c, h1, h2⟩ := h
  have hne : ((endL, c) : (ℝ × ℝ) × Fin m) ≠ (endR, c) := by
    intro e
    have := congrArg (fun o : (ℝ × ℝ) × Fin m => o.1.1) e
    norm_num [endL, endR] at this
  have hsub : D.seen.image Prod.snd ⊆ (D.seen.erase (endR, c)).image Prod.snd := by
    intro x hx
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hx
    by_cases e : o = (endR, c)
    · exact Finset.mem_image.2 ⟨(endL, c), Finset.mem_erase.2 ⟨hne, h1⟩, by rw [e]⟩
    · exact Finset.mem_image.2 ⟨o, Finset.mem_erase.2 ⟨e, ho⟩, rfl⟩
  have h3 := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem h2] at h3
  have h4 : 0 < D.seen.card := Finset.card_pos.2 ⟨_, h2⟩
  have h5 : 2 ≤ D.seen.card := Finset.one_lt_card.2 ⟨_, h1, _, h2, hne⟩
  unfold DiscView.n DiscView.k
  omega

/-- The number of a colour in sight is one of `1, ..., k`. -/
theorem rank_le {o : (ℝ × ℝ) × Fin m} (ho : o ∈ D.seen) : 1 ≤ D.rank o.2 ∧ D.rank o.2 ≤ D.k := by
  have hc : o.2 ∈ D.seen.image Prod.snd := Finset.mem_image_of_mem _ ho
  have hk : 0 < D.k := Finset.card_pos.2 ⟨_, hc⟩
  unfold DiscView.rank
  split_ifs with h
  · exact ⟨hk, le_rfl⟩
  · refine ⟨Nat.succ_pos _, ?_⟩
    refine Finset.card_lt_card (Finset.filter_ssubset.2 ⟨o.2, hc, ?_⟩)
    exact fun h' => lt_irrefl _ h'.2

theorem rest_seen {o : (ℝ × ℝ) × Fin m} (h : o ∈ D.rest) : o ∈ D.seen :=
  (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).1
theorem arcs_seen {o : (ℝ × ℝ) × Fin m} (h : o ∈ D.arcs) : o ∈ D.seen :=
  (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).1

/-- A leader that sees no other leader is sent inside by the lowest robot of the semicircle. -/
def LeaderIn (D : DiscView m) (u : ℝ × ℝ) : Prop :=
  D.Arc D.me ∧ D.arcs = ∅ ∧ D.Quiet (D.code D.me) ∧
    ∃ v, 1 ≤ v ∧ v < D.k ∧ D.Mark v ∧ u = D.innerPt v (side D.me)

/-- A robot of the semicircle goes inside: nobody that also has to go is higher; without a leader
the marked robots wait for the others. -/
def SlotIn (D : DiscView m) (u : ℝ × ℝ) : Prop :=
  D.MeU ∧ u = D.innerPt (D.sect (D.idx D.me)) (side D.me) ∧
    ((D.arcs.Nonempty ∧ (1 < D.arcs.card ∨ ∃ o ∈ D.onW, o.1.2 < D.me.2) ∧
        ∀ o ∈ D.U, o.1.2 ≤ D.me.2) ∨
      (D.arcs = ∅ ∧ D.mark (D.idx D.me) = 0 ∧
        ∀ o ∈ D.U, D.mark (D.idx o.1) = 0 → o.1.2 ≤ D.me.2) ∨
      (D.arcs = ∅ ∧ D.mark (D.idx D.me) ≠ 0 ∧ (∀ o ∈ D.U, D.mark (D.idx o.1) ≠ 0) ∧
        ∀ o ∈ D.U, o.1.2 ≤ D.me.2))

theorem goIn_cases (T : Finset ((ℝ × ℝ) × Fin m)) : D.goIn T = .stay ∨
    (D.goIn T = .go (D.innerPt (D.sect (D.idx D.me)) (side D.me)) ∧ ∀ o ∈ T, o.1.2 ≤ D.me.2) := by
  unfold DiscView.goIn
  split_ifs with h
  · exact Or.inl rfl
  · push Not at h
    exact Or.inr ⟨rfl, h⟩

/-- **The fallback of `innerPt` is not used by `goIn`**: this needs only that the observer stands on
a grid point and that its sector is not the last one. -/
theorem goIn_good (hG : D.GridOK) (hU : D.MeU) :
    D.GoodPt (D.innerPt (D.sect (D.idx D.me)) (side D.me)) := by
  have hi := hG.2.2 hU.1.1 hU.1.2
  exact innerPt_good D (sect_le (idx_spec hi).1).1 (sect_le (idx_spec hi).1).2
    (side_pm (grid_off_axis hU.1.1 hi))

/-- **The fallback of `innerPt` is not used by `leadOne`**: the leader shows a code, and it is told a
number `v < k`. -/
theorem leadOne_good (hQ : D.Quiet (D.code D.me)) {v : ℕ} (hv : D.Mark v) (hk : v < D.k) :
    D.GoodPt (D.innerPt v (side D.me)) := by
  obtain ⟨-, o, -, -, h0, -⟩ := hv
  exact innerPt_good D h0 hk.le (side_pm (code_spec hQ.1).1)

/-- What a robot of a legal state of the last stage does: it stays, goes to a special place, or goes
inside in one of two ways. -/
def Moves (D : DiscView m) : Prop :=
  D.act = .stay ∨ (∃ u ∈ D.special, u.2 < 0 ∧ D.act = .go u) ∨
    ∃ u, D.act = .go u ∧ (LeaderIn D u ∨ SlotIn D u)

theorem mark_le (i : ℕ) : D.mark i ≤ D.k := by
  unfold DiscView.mark; split_ifs <;> omega

theorem legit_act (hL : D.Legit) : Moves D := by
  have hF := hL.1
  have hO := hF.1
  have hG : D.GridOK := hO.1
  have hSE : D.SameEnds := hO.2.1
  have hn := k_add_two_le hSE
  have hk : 0 < D.k := by
    obtain ⟨c, h, -⟩ := hSE
    exact Finset.card_pos.2 ⟨c, Finset.mem_image.2 ⟨_, h, rfl⟩⟩
  have hsp : ∀ {s : ℝ} {i : ℕ}, (s = 1 ∨ s = -1) → D.Slot i → D.act = .go (D.grid s i) → Moves D :=
    fun hs hi e => Or.inr (Or.inl ⟨_, (grid_mem hs hi).1, (grid_mem hs hi).2, e⟩)
  have hcd : ∀ {s : ℝ} {g : ℕ}, (s = 1 ∨ s = -1) → g < 2 + D.k → D.act = .go (D.codePt s g) →
      Moves D :=
    fun hs hi e => Or.inr (Or.inl ⟨_, (codePt_mem hs hi hk).1, (codePt_mem hs hi hk).2, e⟩)
  by_cases hC : OnC D.me
  swap
  · refine Or.inl ?_
    unfold DiscView.act
    by_cases h1 : D.k ≤ 1
    · exfalso
      rcases hF.2.1 with h | h | ⟨-, j, h2, h3, -⟩
      · exact hC h.1
      · exact hC h.1
      · omega
    · rw [ite_eq_right h1, ite_eq_left hC, ite_eq_left hL]
  by_cases h1 : D.k ≤ 1
  · exact Or.inl (by unfold DiscView.act; rw [ite_eq_left h1, ite_eq_left hC])
  by_cases hA : D.Arc D.me
  · -- a leader
    have hT : D.Told := by
      have := hL.2; rw [ite_eq_left (Or.inl hA)] at this; exact this.2
    have e : D.act = if D.arcs.Nonempty then D.leadTwo else D.leadOne := by
      unfold DiscView.act DiscView.lead
      rw [ite_eq_right h1, ite_eq_right (not_not.2 hC), ite_eq_right (not_not.2 hG), ite_eq_left hA,
        ite_eq_right (fun h => h.2 hSE), ite_eq_left ⟨hO, Or.inr ⟨hF, hT⟩⟩]
    by_cases hN : D.arcs.Nonempty
    · rw [ite_eq_left hN] at e
      have hs : side D.me = 1 ∨ side D.me = -1 := by
        apply side_pm
        intro h0
        rcases hG.1 with ⟨-, h | ⟨o, -, h⟩⟩ | ⟨h, -⟩
        · exact hN.ne_empty h
        · have : side D.me = 0 := by unfold side; rw [h0]; simp
          rw [this] at h; norm_num at h
        · exact h hA
      have hex : ∃ o, o ∈ D.arcs := hN
      have hr := rank_le (arcs_seen hex.choose_spec)
      unfold DiscView.leadTwo at e
      rw [dite_eq_left hex] at e
      split_ifs at e with h2 h3
      · unfold DiscView.leaveTo at e
        split_ifs at e
        · exact hsp hs (freeSlot_slot (by omega) (by omega) hn _) e
        · exact hsp hs (markSlot_slot (by omega) (by omega) hr.2 hn) e
      · exact hcd hs (by omega) e
      · exact hcd hs (by omega) e
    · rw [ite_eq_right hN] at e
      unfold DiscView.leadOne at e
      split_ifs at e with h2 h3 h4
      · obtain ⟨-, o, -, -, h0, -⟩ := Nat.find_spec h3
        exact Or.inr (Or.inr ⟨_, e, Or.inl ⟨hA, Finset.not_nonempty_iff_eq_empty.1 hN, h2.2,
          _, h0, h4, Nat.find_spec h3, rfl⟩⟩)
      · obtain ⟨-, o, -, -, h0, h5⟩ := Nat.find_spec h3
        have := mark_le (D := D) (D.idx o.1)
        exact hsp (side_pm (code_spec h2.2.1).1) (freeSlot_slot h0 (by omega) hn _) e
      · exact Or.inl e
      · exact hcd (ownSide_pm _) (by omega) e
  -- a robot on a slot
  have hi := hG.2.2 hC hA
  have hs := side_pm (grid_off_axis hC hi)
  have hsec := sect_le (idx_spec hi).1
  by_cases hN : D.arcs.Nonempty
  · have e : D.act = D.follow := by
      unfold DiscView.act
      rw [ite_eq_right h1, ite_eq_right (not_not.2 hC), ite_eq_right (not_not.2 hG), ite_eq_right hA, ite_eq_left hN]
    have hQ : ∀ o ∈ D.arcs, D.Quiet (D.code o.1) := by
      have := hL.2; rw [ite_eq_left (Or.inr hN)] at this; exact this.1
    have hno : ¬ ∃ t, D.Told2 t := by
      rintro ⟨t, -, -, ⟨o, ho, -, h⟩, -⟩
      have := (hQ o ho).2
      rw [h] at this
      unfold DiscView.mv at this
      omega
    unfold DiscView.follow at e
    rw [dite_eq_right hno, ite_eq_right (not_not.2 hL)] at e
    split_ifs at e with h2 h3 h3 h4 h5 h6
    · rcases goIn_cases (D := D) D.U with h | ⟨h, h'⟩
      · exact Or.inl (e.trans h)
      · exact Or.inr (Or.inr ⟨_, e.trans h, Or.inr ⟨h3, rfl, Or.inl ⟨hN, Or.inl h2, h'⟩⟩⟩)
    · exact Or.inl e
    · rcases goIn_cases (D := D) D.U with h | ⟨h, h'⟩
      · exact Or.inl (e.trans h)
      · exact Or.inr (Or.inr ⟨_, e.trans h, Or.inr ⟨h3.1, rfl, Or.inl ⟨hN, Or.inr h3.2, h'⟩⟩⟩)
    · exact Or.inl e
    · obtain ⟨o, ho, h7⟩ := Nat.find_spec h5
      refine hsp hs (markSlot_slot hsec.1 hsec.2 ?_ hn) e
      rw [← h7]; exact (rank_le (arcs_seen ho)).2
    · exact Or.inl e
    · exact Or.inl e
  · have hE := Finset.not_nonempty_iff_eq_empty.1 hN
    have e : D.act = D.unled := by
      unfold DiscView.act
      rw [ite_eq_right h1, ite_eq_right (not_not.2 hC), ite_eq_right (not_not.2 hG), ite_eq_right hA, ite_eq_right hN]
    unfold DiscView.unled at e
    rw [ite_eq_left hL] at e
    split_ifs at e with h2 h3 h4
    · rcases goIn_cases (D := D) (D.U.filter fun o => D.mark (D.idx o.1) = 0) with h | ⟨h, h'⟩
      · exact Or.inl (e.trans h)
      · exact Or.inr (Or.inr ⟨_, e.trans h, Or.inr ⟨h2, rfl, Or.inr (Or.inl
          ⟨hE, h3, fun o ho h5 => h' o (Finset.mem_filter.2 ⟨ho, h5⟩)⟩)⟩⟩)
    · exact Or.inl e
    · push Not at h4
      rcases goIn_cases (D := D) D.U with h | ⟨h, h'⟩
      · exact Or.inl (e.trans h)
      · exact Or.inr (Or.inr ⟨_, e.trans h, Or.inr ⟨h2, rfl, Or.inr (Or.inr
          ⟨hE, h3, h4, h'⟩)⟩⟩)
    · exact Or.inl e

end Act

/-! ## Two robots that go inside in one round -/

section Pair

variable {n m : ℕ}

/-- The view of robot `i` in unit coordinates if all robots are in sight and stand at the places
`w`. -/
def discOf (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (i : Fin n) : DiscView m :=
  ⟨w i, (Finset.univ.filter fun j => j ≠ i).image fun j => (w j, col j)⟩

/-- The places of a triangular configuration without a robot above the diameter, in unit coordinates:
`a` and `b` are the diameter robots. -/
structure UnitWorld (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (a b : Fin n) : Prop where
  left : w a = endL
  right : w b = endR
  below : ∀ i, i ≠ a → i ≠ b → (w i).2 < 0
  inj : Function.Injective w
  twice : ∀ i, ∃ j, j ≠ i ∧ col j = col i

variable {w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {a b : Fin n}

/-- The view of robot `i` in its own frame, whose local `+x` direction is `s` times the global one. -/
abbrev viewIn (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (s : ℝ) (i : Fin n) : DiscView m :=
  discOf (fun j => refl s (w j)) col i

theorem refl_inj {s : ℝ} (hs : s = 1 ∨ s = -1) {z z' : ℝ × ℝ} (h : refl s z = refl s z') :
    z = z' := by rw [← refl_refl hs z, h, refl_refl hs]

theorem viewIn_n (H : UnitWorld w col a b) {s : ℝ} (hs : s = 1 ∨ s = -1) (i : Fin n) :
    (viewIn w col s i).n = n := by
  have hi : 0 < n := i.pos
  unfold DiscView.n viewIn discOf
  rw [Finset.card_image_of_injective _ (fun j j' h => H.inj (refl_inj hs (congrArg Prod.fst h))),
    Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]
  omega

theorem viewIn_k (H : UnitWorld w col a b) (s : ℝ) (i : Fin n) :
    (viewIn w col s i).k = (Finset.univ.image col).card := by
  unfold DiscView.k viewIn discOf
  rw [Finset.image_image]
  congr 1
  ext c
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp]
  constructor
  · rintro ⟨j, -, h⟩; exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    by_cases e : j = i
    · obtain ⟨j', h1, h2⟩ := H.twice j
      exact ⟨j', e ▸ h1, h2.trans h⟩
    · exact ⟨j, e, h⟩

theorem mem_others (H : UnitWorld w col a b) {s : ℝ} (hs : s = 1 ∨ s = -1) {i : Fin n}
    {o : (ℝ × ℝ) × Fin m} : o ∈ (viewIn w col s i).others ↔
      ∃ j, j ≠ i ∧ j ≠ a ∧ j ≠ b ∧ o = (refl s (w j), col j) := by
  have hend : ∀ j, (refl s (w j) ≠ endL ∧ refl s (w j) ≠ endR) ↔ (j ≠ a ∧ j ≠ b) := by
    intro j
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · rintro rfl
        rcases hs with rfl | rfl
        · exact h1 (by rw [H.left]; simp [refl])
        · exact h2 (by rw [H.left]; simp [refl, endL, endR])
      · rintro rfl
        rcases hs with rfl | rfl
        · exact h2 (by rw [H.right]; simp [refl])
        · exact h1 (by rw [H.right]; simp [refl, endL, endR])
    · rintro ⟨h1, h2⟩
      have := H.below j h1 h2
      constructor <;> intro e <;> have e2 := congrArg Prod.snd e <;>
        simp only [refl, endL, endR] at e2 <;> linarith
  unfold DiscView.others viewIn discOf
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, h1, rfl⟩, h2⟩
    exact ⟨j, h1, ((hend j).1 h2).1, ((hend j).1 h2).2, rfl⟩
  · rintro ⟨j, h1, h2, h3, rfl⟩
    exact ⟨⟨j, h1, rfl⟩, (hend j).2 ⟨h2, h3⟩⟩

/-! Reading a place does not depend on the observer or on its frame. -/

section Same

variable {D D' : DiscView m} (hn : D.n = D'.n) (hk : D.k = D'.k)
include hn hk

theorem idx_same {z z' : ℝ × ℝ} (h : z.2 = z'.2) : D.idx z = D'.idx z' := by
  have hI : D.I = D'.I := by unfold DiscView.I; rw [hn, hk]
  have ha : D.alpha = D'.alpha := by unfold DiscView.alpha; rw [hI]
  unfold DiscView.idx
  simp only [hI, ha, h]

omit hk in
theorem sect_same (i : ℕ) : D.sect i = D'.sect i := by unfold DiscView.sect; rw [hn]

theorem mark_same (i : ℕ) : D.mark i = D'.mark i := by
  have hI : D.I = D'.I := by unfold DiscView.I; rw [hn, hk]
  unfold DiscView.mark DiscView.off
  rw [hI, hn, hk]

theorem arc_same {z z' : ℝ × ℝ} (h1 : z.1 ^ 2 = z'.1 ^ 2) (h : z.2 = z'.2) :
    D.Arc z ↔ D'.Arc z' := by
  have hI : D.I = D'.I := by unfold DiscView.I; rw [hn, hk]
  have ha : D.alpha = D'.alpha := by unfold DiscView.alpha; rw [hI]
  unfold DiscView.Arc OnC
  rw [hI, ha, h1, h]

theorem cand_same (j : ℕ) (s : ℝ) (t : ℕ) : D.cand j s t = D'.cand j s t := by
  have hI : D.I = D'.I := by unfold DiscView.I; rw [hn, hk]
  have ha : D.alpha = D'.alpha := by unfold DiscView.alpha; rw [hI]
  unfold DiscView.cand
  rw [ha, hn, hk]

end Same

theorem refl_cand (D : DiscView m) (j : ℕ) (s : ℝ) (t : ℕ) :
    refl (-1) (D.cand j s t) = D.cand j (-s) t := refl_polar _ _ _

theorem good_refl {Q : Set (ℝ × ℝ)} {s : ℝ} (hs : s = 1 ∨ s = -1) (z : ℝ × ℝ) :
    Good Q (refl s z) ↔ Good Q z := by
  rcases hs with rfl | rfl
  · rw [refl_one]
  · unfold Good
    rw [refl_refl (Or.inr rfl)]
    exact forall_congr' fun z' => by rw [or_comm]

theorem coll_refl {s : ℝ} (hs : s = 1 ∨ s = -1) (p q r : ℝ × ℝ) :
    Coll (refl s p) (refl s q) (refl s r) ↔ Coll p q r := by
  rcases hs with rfl | rfl
  · simp only [refl_one]
  · simp only [Coll, refl]
    constructor <;> intro h <;> linarith

theorem good_image {Q : Set (ℝ × ℝ)} {s : ℝ} (hs : s = 1 ∨ s = -1) (z : ℝ × ℝ) :
    Good (refl s '' Q) z ↔ Good Q z := by
  have key : ∀ (Q : Set (ℝ × ℝ)) z, Good Q z → Good (refl s '' Q) (refl s z) := by
    intro Q z h z' hz'
    have h' : refl s z' = z ∨ refl s z' = refl (-1) z := by
      rcases hz' with rfl | rfl
      · exact Or.inl (refl_refl hs z)
      · refine Or.inr ?_
        rcases hs with rfl | rfl
        · simp only [refl_one]
        · rw [refl_refl (Or.inr rfl)]
    have := h _ h'
    refine ⟨?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩ e
      exact this.1 q hq e
    · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ hne hc
      refine this.2 q hq q' hq' (fun e => hne (by rw [e])) ?_
      rw [← coll_refl hs, refl_refl hs]; exact hc
  constructor
  · intro h
    have := key _ _ h
    rw [Set.image_image] at this
    simp only [refl_refl hs, Set.image_id'] at this
    exact (good_refl hs z).1 this
  · intro h
    exact (good_refl hs z).1 (key Q z h)

/-- **The good points are the same for every observer and frame**, if the observer stands on a
special place itself. -/
theorem goodPt_iff (H : UnitWorld w col a b) {s : ℝ} (hs : s = 1 ∨ s = -1) {i : Fin n}
    (hme : refl s (w i) ∈ (viewIn w col s i).special) (z : ℝ × ℝ) :
    (viewIn w col s i).GoodPt z ↔
      Good (places n (Finset.univ.image col).card ∪ Set.range w) z := by
  have hsp : ∀ z, z ∈ (viewIn w col s i).special ↔ z ∈ places n (Finset.univ.image col).card :=
    fun z => by rw [mem_special, viewIn_n H hs, viewIn_k H]
  have hQ : ((↑((viewIn w col s i).special ∪ (viewIn w col s i).others.image Prod.fst)) :
      Set (ℝ × ℝ)) = refl s '' (places n (Finset.univ.image col).card ∪ Set.range w) := by
    ext z
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Finset.mem_coe, Set.mem_image,
      Set.mem_range, hsp]
    constructor
    · rintro (h | ⟨o, ho, rfl⟩)
      · exact ⟨refl s z, Or.inl (refl_places hs h), refl_refl hs z⟩
      · obtain ⟨j, -, -, -, rfl⟩ := (mem_others H hs).1 ho
        exact ⟨w j, Or.inr ⟨j, rfl⟩, rfl⟩
    · rintro ⟨q, h | ⟨j, rfl⟩, rfl⟩
      · exact Or.inl (refl_places hs h)
      · by_cases h1 : j = a
        · exact Or.inl (refl_places hs (by rw [h1, H.left]; exact Or.inl rfl))
        by_cases h2 : j = b
        · exact Or.inl (refl_places hs (by rw [h2, H.right]; exact Or.inr (Or.inl rfl)))
        by_cases h3 : j = i
        · exact Or.inl ((hsp _).1 (by rw [h3]; exact hme))
        · exact Or.inr ⟨_, (mem_others H hs).2 ⟨j, h3, h1, h2, rfl⟩, rfl⟩
  rw [← good_image hs, ← hQ]
  unfold DiscView.GoodPt Good
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_coe]
  have e : ((-z.1, z.2) : ℝ × ℝ) = refl (-1) z := Prod.ext (by simp [refl]) rfl
  rw [e]

/-- Two observers that agree on `n`, `k` and the good points choose the same point or its mirror
image. -/
theorem innerPt_same {D D' : DiscView m} (hn : D.n = D'.n) (hk : D.k = D'.k) {Q : Set (ℝ × ℝ)}
    (hD : ∀ z, D.GoodPt z ↔ Good Q z) (hD' : ∀ z, D'.GoodPt z ↔ Good Q z) {j : ℕ} (h1 : 1 ≤ j)
    (hj : j ≤ D.k) {s s' : ℝ} (hs : s = 1 ∨ s = -1) (hs' : s' = s ∨ s' = -s) :
    D'.innerPt j s' = D.innerPt j s ∨ D'.innerPt j s' = refl (-1) (D.innerPt j s) := by
  have hs1 : s' = 1 ∨ s' = -1 := by
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp
  have e : ∀ t, D'.GoodPt (D'.cand j s' t) ↔ D.GoodPt (D.cand j s t) := by
    intro t
    rw [hD, hD', ← cand_same hn hk]
    rcases hs' with rfl | rfl
    · rfl
    · rw [← refl_cand, good_refl (Or.inr rfl)]
  have h := exists_goodPt D h1 hj hs
  have h' := exists_goodPt D' h1 (hk ▸ hj) hs1
  have ef : Nat.find h' = Nat.find h :=
    le_antisymm (Nat.find_min' h' ((e _).2 (Nat.find_spec h)))
      (Nat.find_min' h ((e _).1 (Nat.find_spec h')))
  unfold DiscView.innerPt
  rw [dite_eq_left h, dite_eq_left h', ef, ← cand_same hn hk]
  rcases hs' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (refl_cand _ _ _ _).symm

/-- Robot `i` goes inside to `u`, in its own frame. -/
def In (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (s : ℝ) (i : Fin n) (u : ℝ × ℝ) : Prop :=
  LeaderIn (viewIn w col s i) u ∨ SlotIn (viewIn w col s i) u

theorem in_me {s : ℝ} {i : Fin n}
    {u : ℝ × ℝ} (hL : (viewIn w col s i).Legit) (h : In w col s i u) :
    refl s (w i) ∈ (viewIn w col s i).special ∧ ∃ j s', 1 ≤ j ∧ j ≤ (viewIn w col s i).k ∧
      (s' = 1 ∨ s' = -1) ∧ u = (viewIn w col s i).innerPt j s' := by
  rcases h with ⟨hA, -, hQ, v, h1, h2, -, rfl⟩ | ⟨hU, rfl, -⟩
  · exact ⟨special_of_quiet hA.1 (by omega) hQ, v, _, h1, h2.le, side_pm (code_spec hQ.1).1, rfl⟩
  · have hi := hL.1.1.1.2.2 hU.1.1 hU.1.2
    have hsl : (viewIn w col s i).Slot ((viewIn w col s i).idx (viewIn w col s i).me) := by
      rcases hL.1.2.1 with h | h | h
      · exact absurd h hU.1.2
      · exact h.2
      · exact absurd hU.1.1 h.1
    have hsec := sect_le (idx_spec hi).1
    exact ⟨special_of_slot hU.1.1 hsl, _, _, hsec.1, hsec.2, side_pm (grid_off_axis hU.1.1 hi), rfl⟩

/-- **The place inside is a good point for the whole team**, below the diameter and in the disc. -/
theorem in_good (H : UnitWorld w col a b) {s : ℝ} (hs : s = 1 ∨ s = -1) {i : Fin n}
    {u : ℝ × ℝ} (hL : (viewIn w col s i).Legit) (h : In w col s i u) :
    Good (places n (Finset.univ.image col).card ∪ Set.range w) u ∧ u.1 ≠ 0 ∧ u.2 < 0 ∧
      u.1 ^ 2 + u.2 ^ 2 ≤ 1 := by
  obtain ⟨hme, j, s', h1, h2, h3, rfl⟩ := in_me hL h
  have hp := innerPt_place _ h1 h2 h3
  refine ⟨(goodPt_iff H hs hme _).1 (innerPt_good _ h1 h2 h3), hp.1, hp.2.1, ?_⟩
  rw [hp.2.2]
  have hk : (0 : ℝ) < (viewIn w col s i).k := by exact_mod_cast (by omega : 0 < _)
  have hle : (j : ℝ) ≤ (viewIn w col s i).k := by exact_mod_cast h2
  exact pow_le_one₀ (by positivity) ((div_le_one hk).2 hle)

variable {s s' : ℝ} {i i' : Fin n}

/-- A robot that leaves a slot for the inside is, for every other observer in a legal state, one of
the robots that still have to go inside. -/
theorem slotIn_mem_U (H : UnitWorld w col a b) (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    (hne : i' ≠ i) (ha : i' ≠ a) (hb : i' ≠ b) (hL : (viewIn w col s i).Legit)
    (hU : (viewIn w col s' i').MeU) :
    (refl s (w i'), col i') ∈ (viewIn w col s i).U := by
  have hn : (viewIn w col s i).n = (viewIn w col s' i').n := by rw [viewIn_n H hs, viewIn_n H hs']
  have hk : (viewIn w col s i).k = (viewIn w col s' i').k := by rw [viewIn_k H, viewIn_k H]
  have hsq : (refl s (w i')).1 ^ 2 = (refl s' (w i')).1 ^ 2 := by
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp [refl]
  have hA : ¬ (viewIn w col s i).Arc (refl s (w i')) := fun h =>
    hU.1.2 ((arc_same hn hk hsq rfl).1 h)
  have hC : OnC (refl s (w i')) := by
    have := hU.1.1
    unfold OnC at *; rw [hsq]; exact this
  have hW : (refl s (w i'), col i') ∈ (viewIn w col s i).onW :=
    Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(mem_others H hs).2 ⟨i', hne, ha, hb, rfl⟩, hA⟩, hC⟩
  refine Finset.mem_filter.2 ⟨hW, ?_⟩
  have := hL.1.1.2.2.1 _ hW
  have e : (viewIn w col s i).idx (refl s (w i')) =
      (viewIn w col s' i').idx (viewIn w col s' i').me := idx_same hn hk rfl
  rw [← this.2, hk]
  show (viewIn w col s i).sect ((viewIn w col s i).idx (refl s (w i'))) < _
  rw [e, sect_same hn]
  exact hU.2

theorem mem_arcs_iff (H : UnitWorld w col a b) (hs : s = 1 ∨ s = -1) {o : (ℝ × ℝ) × Fin m} :
    o ∈ (viewIn w col s i).arcs ↔ ∃ j, j ≠ i ∧ j ≠ a ∧ j ≠ b ∧ o = (refl s (w j), col j) ∧
      (viewIn w col s i).Arc (refl s (w j)) := by
  unfold DiscView.arcs
  rw [Finset.mem_filter, mem_others H hs]
  constructor
  · rintro ⟨⟨j, h1, h2, h3, rfl⟩, h⟩; exact ⟨j, h1, h2, h3, rfl, h⟩
  · rintro ⟨j, h1, h2, h3, rfl, h⟩; exact ⟨⟨j, h1, h2, h3, rfl⟩, h⟩

/-- A leader and a robot of a slot do not go inside in the same round. -/
theorem not_leader_slot (H : UnitWorld w col a b) (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    (hne : i' ≠ i) (ha : i ≠ a) (hb : i ≠ b) (ha' : i' ≠ a) (hb' : i' ≠ b)
    (hL : (viewIn w col s i).Legit) {u u' : ℝ × ℝ}
    (h : LeaderIn (viewIn w col s i) u) (h' : SlotIn (viewIn w col s' i') u') : False := by
  have hn : (viewIn w col s i).n = (viewIn w col s' i').n := by rw [viewIn_n H hs, viewIn_n H hs']
  have hk : (viewIn w col s i).k = (viewIn w col s' i').k := by rw [viewIn_k H, viewIn_k H]
  have hsq : ∀ j, (refl s (w j)).1 ^ 2 = (refl s' (w j)).1 ^ 2 := fun j => by
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp [refl]
  have hU := slotIn_mem_U H hs hs' hne ha' hb' hL h'.1
  obtain ⟨hA, hE, -, v, -, -, hM, -⟩ := h
  have hAi : (refl s' (w i), col i) ∈ (viewIn w col s' i').arcs :=
    (mem_arcs_iff H hs').2 ⟨i, hne.symm, ha, hb, rfl, (arc_same hn hk (hsq i) rfl).1 hA⟩
  have hno : ∀ o ∈ (viewIn w col s' i').arcs, o = (refl s' (w i), col i) := by
    intro o ho
    obtain ⟨j, h1, h2, h3, rfl, h4⟩ := (mem_arcs_iff H hs').1 ho
    by_cases e : j = i
    · rw [e]
    · have : (refl s (w j), col j) ∈ (viewIn w col s i).arcs :=
        (mem_arcs_iff H hs).2 ⟨j, e, h2, h3, rfl, (arc_same hn hk (hsq j) rfl).2 h4⟩
      rw [hE] at this; exact absurd this (Finset.notMem_empty _)
  rcases h'.2.2 with ⟨-, h1 | ⟨o, ho, h1⟩, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h1
    exact hxy ((hno x hx).trans (hno y hy).symm)
  · have ho1 := Finset.mem_filter.1 ho
    have ho2 := Finset.mem_filter.1 ho1.1
    obtain ⟨j, h2, h3, h4, rfl⟩ := (mem_others H hs').1 ho2.1
    have hji : j ≠ i := by
      rintro rfl
      exact ho2.2 ((arc_same hn hk (hsq j) rfl).1 hA)
    have hjW : (refl s (w j), col j) ∈ (viewIn w col s i).onW := by
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(mem_others H hs).2 ⟨j, hji, h3, h4, rfl⟩,
        fun h => ho2.2 ((arc_same hn hk (hsq j) rfl).1 h)⟩, ?_⟩
      have := ho1.2
      unfold OnC at *; rw [hsq j]; exact this
    have h5 : (w i').2 ≤ (w j).2 := hM.1 _ hU _ hjW
    have h6 : (w j).2 < (w i').2 := h1
    linarith
  · rw [h1] at hAi; exact absurd hAi (Finset.notMem_empty _)
  · rw [h1] at hAi; exact absurd hAi (Finset.notMem_empty _)

/-- Two robots of slots that go inside in the same round are at one height. -/
theorem slots_height (H : UnitWorld w col a b) (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    (hne : i' ≠ i) (ha : i ≠ a) (hb : i ≠ b) (ha' : i' ≠ a) (hb' : i' ≠ b)
    (hL : (viewIn w col s i).Legit) (hL' : (viewIn w col s' i').Legit) {u u' : ℝ × ℝ}
    (h : SlotIn (viewIn w col s i) u) (h' : SlotIn (viewIn w col s' i') u') :
    (w i').2 = (w i).2 := by
  have hn : (viewIn w col s i).n = (viewIn w col s' i').n := by rw [viewIn_n H hs, viewIn_n H hs']
  have hk : (viewIn w col s i).k = (viewIn w col s' i').k := by rw [viewIn_k H, viewIn_k H]
  have hsq : ∀ j, (refl s (w j)).1 ^ 2 = (refl s' (w j)).1 ^ 2 := fun j => by
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp [refl]
  have hU := slotIn_mem_U H hs hs' hne ha' hb' hL h'.1
  have hU' := slotIn_mem_U H hs' hs hne.symm ha hb hL' h.1
  have harc : (viewIn w col s i).arcs.Nonempty ↔ (viewIn w col s' i').arcs.Nonempty := by
    constructor
    · rintro ⟨o, ho⟩
      obtain ⟨j, -, h2, h3, -, h4⟩ := (mem_arcs_iff H hs).1 ho
      have h5 := (arc_same hn hk (hsq j) rfl).1 h4
      exact ⟨_, (mem_arcs_iff H hs').2 ⟨j, fun e => h'.1.1.2 (e ▸ h5), h2, h3, rfl, h5⟩⟩
    · rintro ⟨o, ho⟩
      obtain ⟨j, -, h2, h3, -, h4⟩ := (mem_arcs_iff H hs').1 ho
      have h5 := (arc_same hn hk (hsq j) rfl).2 h4
      exact ⟨_, (mem_arcs_iff H hs).2 ⟨j, fun e => h.1.1.2 (e ▸ h5), h2, h3, rfl, h5⟩⟩
  have e1 : (viewIn w col s i).mark ((viewIn w col s i).idx (refl s (w i'))) =
      (viewIn w col s' i').mark ((viewIn w col s' i').idx (viewIn w col s' i').me) := by
    rw [idx_same hn hk (z := refl s (w i')) (z' := (viewIn w col s' i').me) rfl, mark_same hn hk]
  have e2 : (viewIn w col s' i').mark ((viewIn w col s' i').idx (refl s' (w i))) =
      (viewIn w col s i).mark ((viewIn w col s i).idx (viewIn w col s i).me) := by
    rw [idx_same hn.symm hk.symm (z := refl s' (w i)) (z' := (viewIn w col s i).me) rfl, mark_same hn.symm hk.symm]
  have hne' : ∀ {S : Finset ((ℝ × ℝ) × Fin m)}, S.Nonempty → S = ∅ → False := fun h e =>
    h.ne_empty e
  rcases h.2.2 with ⟨h1, -, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ <;>
    rcases h'.2.2 with ⟨h1', -, h2'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3', h4'⟩
  · exact le_antisymm (h2 _ hU) (h2' _ hU')
  · exact (hne' (harc.1 h1) h1').elim
  · exact (hne' (harc.1 h1) h1').elim
  · exact (hne' (harc.2 h1') h1).elim
  · exact le_antisymm (h3 _ hU (e1.trans h2')) (h3' _ hU' (e2.trans h2))
  · exact absurd (e2.trans h2) (h3' _ hU')
  · exact (hne' (harc.2 h1') h1).elim
  · exact absurd (e1.trans h2') (h3 _ hU)
  · exact le_antisymm (h4 _ hU) (h4' _ hU')

/-- If two robots go inside in one round, both come from slots: none of them is a leader. -/
theorem in_slots (H : UnitWorld w col a b) (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    (ha : i ≠ a) (hb : i ≠ b) (ha' : i' ≠ a) (hb' : i' ≠ b)
    (hL : (viewIn w col s i).Legit) (hL' : (viewIn w col s' i').Legit) {u u' : ℝ × ℝ}
    (hne : i' ≠ i) (h : In w col s i u) (h' : In w col s' i' u') :
    SlotIn (viewIn w col s i) u ∧ SlotIn (viewIn w col s' i') u' := by
  have hn : (viewIn w col s i).n = (viewIn w col s' i').n := by rw [viewIn_n H hs, viewIn_n H hs']
  have hk : (viewIn w col s i).k = (viewIn w col s' i').k := by rw [viewIn_k H, viewIn_k H]
  rcases h with h | h <;> rcases h' with h' | h'
  · exfalso
    have hsq : (refl s (w i')).1 ^ 2 = (refl s' (w i')).1 ^ 2 := by
      rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp [refl]
    have : (refl s (w i'), col i') ∈ (viewIn w col s i).arcs :=
      (mem_arcs_iff H hs).2 ⟨i', hne, ha', hb', rfl, (arc_same hn hk hsq rfl).2 h'.1⟩
    rw [h.2.1] at this; exact absurd this (Finset.notMem_empty _)
  · exact (not_leader_slot H hs hs' hne ha hb ha' hb' hL h h').elim
  · exact (not_leader_slot H hs' hs hne.symm ha' hb' ha hb hL' h' h).elim
  · exact ⟨h, h'⟩

/-- **The destinations of two robots that go inside in one round agree up to reflection**, whatever the
frames are; each destination is given in the frame of its robot.  How many robots go inside is
`in_card_le_two`. -/
theorem in_pair (H : UnitWorld w col a b) (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    (ha : i ≠ a) (hb : i ≠ b) (ha' : i' ≠ a) (hb' : i' ≠ b)
    (hL : (viewIn w col s i).Legit) (hL' : (viewIn w col s' i').Legit) {u u' : ℝ × ℝ}
    (hne : i' ≠ i) (h : In w col s i u) (h' : In w col s' i' u') :
    u' = u ∨ u' = refl (-1) u := by
  have hn : (viewIn w col s i).n = (viewIn w col s' i').n := by rw [viewIn_n H hs, viewIn_n H hs']
  have hk : (viewIn w col s i).k = (viewIn w col s' i').k := by rw [viewIn_k H, viewIn_k H]
  have hme := (in_me hL h).1
  have hme' := (in_me hL' h').1
  obtain ⟨h, h'⟩ := in_slots H hs hs' ha hb ha' hb' hL hL' hne h h'
  have hy := slots_height H hs hs' hne ha hb ha' hb' hL hL' h h'
  have hi := hL.1.1.1.2.2 h.1.1.1 h.1.1.2
  have hi' := hL'.1.1.1.2.2 h'.1.1.1 h'.1.1.2
  have hsec := sect_le (idx_spec hi).1
  have h0 := side_pm (grid_off_axis h.1.1.1 hi)
  have h0' := side_pm (grid_off_axis h'.1.1.1 hi')
  have hside : side (viewIn w col s' i').me = side (viewIn w col s i).me ∨
      side (viewIn w col s' i').me = -side (viewIn w col s i).me := by
    rcases h0 with e | e <;> rcases h0' with e' | e' <;> rw [e, e'] <;> norm_num
  have e : (viewIn w col s i).idx (viewIn w col s i).me =
      (viewIn w col s' i').idx (viewIn w col s' i').me := idx_same hn hk hy.symm
  rw [h.2.1, h'.2.1, ← e, ← sect_same hn]
  exact innerPt_same hn hk (goodPt_iff H hs hme) (goodPt_iff H hs' hme') hsec.1 hsec.2 h0 hside

/-- **Two robots that go inside in one round stand at mirrored places** off the vertical axis, in the
global frame: one in each half of the semicircle. -/
theorem in_mirror (H : UnitWorld w col a b) (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    (ha : i ≠ a) (hb : i ≠ b) (ha' : i' ≠ a) (hb' : i' ≠ b)
    (hL : (viewIn w col s i).Legit) (hL' : (viewIn w col s' i').Legit) {u u' : ℝ × ℝ}
    (hne : i' ≠ i) (h : In w col s i u) (h' : In w col s' i' u') :
    w i' = refl (-1) (w i) ∧ (w i).1 ≠ 0 := by
  obtain ⟨h, h'⟩ := in_slots H hs hs' ha hb ha' hb' hL hL' hne h h'
  have hy := slots_height H hs hs' hne ha hb ha' hb' hL hL' h h'
  have hc : ∀ (r : ℝ) (z : ℝ × ℝ), (r = 1 ∨ r = -1) → OnC (refl r z) → z.1 ^ 2 + z.2 ^ 2 = 1 := by
    rintro r z (rfl | rfl) h <;> simpa [OnC, refl] using h
  have e := hc s (w i) hs h.1.1.1
  have e' := hc s' (w i') hs' h'.1.1.1
  have h0 : (refl s (w i)).1 ≠ 0 := grid_off_axis h.1.1.1 (hL.1.1.1.2.2 h.1.1.1 h.1.1.2)
  refine ⟨?_, fun h1 => h0 (by simp [refl, h1])⟩
  rw [hy] at e'
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith : (w i').1 ^ 2 = (w i).1 ^ 2) with h1 | h1
  · exact absurd (H.inj (Prod.ext h1 hy)) hne
  · exact Prod.ext (by simp [refl, h1]) hy

/-- **From each half at most one robot goes inside in one round** (p. 22): two robots of one half that
go inside are the same robot. -/
theorem in_half_unique (H : UnitWorld w col a b) (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    (ha : i ≠ a) (hb : i ≠ b) (ha' : i' ≠ a) (hb' : i' ≠ b)
    (hL : (viewIn w col s i).Legit) (hL' : (viewIn w col s' i').Legit) {u u' : ℝ × ℝ}
    (h : In w col s i u) (h' : In w col s' i' u') (hh : side (w i') = side (w i)) : i' = i := by
  by_contra hne
  obtain ⟨e, h0⟩ := in_mirror H hs hs' ha hb ha' hb' hL hL' hne h h'
  rw [e] at hh
  unfold side refl at hh
  rcases lt_or_gt_of_ne h0 with h1 | h1
  · norm_num [h1, h1.le, not_lt.2 h1.le] at hh
  · norm_num [h1, h1.le, not_lt.2 h1.le] at hh

/-- **At most two robots go inside in one round**, for one arbitrary sign of the frame per robot. -/
theorem in_card_le_two (H : UnitWorld w col a b) (r : Fin n → ℝ) (hr : ∀ i, r i = 1 ∨ r i = -1)
    (S : Finset (Fin n)) (hS : ∀ i ∈ S, i ≠ a ∧ i ≠ b ∧ (viewIn w col (r i) i).Legit ∧
      ∃ u, In w col (r i) i u) : S.card ≤ 2 := by
  by_contra hcon
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.1 (not_le.1 hcon)
  obtain ⟨xa, xb, xL, _, xI⟩ := hS x hx
  obtain ⟨ya, yb, yL, _, yI⟩ := hS y hy
  obtain ⟨za, zb, zL, _, zI⟩ := hS z hz
  have e1 := (in_mirror H (hr x) (hr y) xa xb ya yb xL yL hxy.symm xI yI).1
  have e2 := (in_mirror H (hr x) (hr z) xa xb za zb xL zL hxz.symm xI zI).1
  exact hyz (H.inj (e1.trans e2.symm))

end Pair

/-! ## The step of the whole team -/

section Step

variable {n m : ℕ}

/-- The robots `a` and `b` are the ends of a horizontal diameter, and all others are below it, in the
semicircle. -/
structure Diam (p : Config n) (a b : Fin n) : Prop where
  level : p a 1 = p b 1
  left : p a 0 < p b 0
  below : ∀ i, i ≠ a → i ≠ b → p i 1 < p a 1 ∧ InDisc (p a) (p b) (p i)

/-- The places of the robots in unit coordinates. -/
def unitOf (p : Config n) (a b : Fin n) (i : Fin n) : ℝ × ℝ := Program.unit (p a) (p b) (p i)

/-- **The invariant**: the robots and all special places together (the ends of the diameter, the
slots and the low codes) are in general position. -/
def Wide (col : Fin n → Fin m) (p : Config n) (a b : Fin n) : Prop :=
  GenPos (places n (Finset.univ.image col).card ∪ Set.range (unitOf p a b))

/-- The view on which `rule` runs the stages 3 to 5 for robot `i` in a frame of sign `s`. -/
def viewOf (col : Fin n → Fin m) (s : ℝ) (p : Config n) (i : Fin n) : DiscView m :=
  let V := (globalView col p i).image fun o => (flip s o.1, o.2)
  discView (leftEnd (V.image Prod.fst)) (rightEnd (V.image Prod.fst)) (flip s (p i)) V

variable {p : Config n} {a b : Fin n} {col : Fin n → Fin m}

theorem Diam.radius_pos (H : Diam p a b) : 0 < radius (p a) (p b) := by
  have := H.left
  unfold radius
  have : 0 < |p b 0 - p a 0| := abs_pos.2 (by linarith)
  linarith

theorem Diam.radius_eq (H : Diam p a b) : radius (p a) (p b) = (p b 0 - p a 0) / 2 := by
  unfold radius; rw [abs_of_pos (by linarith [H.left])]

theorem Diam.ne (H : Diam p a b) : a ≠ b := by
  rintro rfl; exact lt_irrefl _ H.left

theorem Diam.between (H : Diam p a b) {i : Fin n} (ha : i ≠ a) (hb : i ≠ b) :
    p a 0 < p i 0 ∧ p i 0 < p b 0 := by
  obtain ⟨h1, h2⟩ := H.below i ha hb
  unfold InDisc at h2
  have hr := H.radius_pos
  have h3 : (p i 0 - midX (p a) (p b)) ^ 2 < radius (p a) (p b) ^ 2 := by
    have : 0 < (p i 1 - p a 1) ^ 2 := by
      have : p i 1 - p a 1 ≠ 0 := by linarith
      positivity
    linarith
  have h4 := abs_lt.1 (abs_lt_of_sq_lt_sq h3 hr.le)
  rw [H.radius_eq] at h4
  unfold midX at h4
  constructor <;> linarith [h4.1, h4.2]

theorem unitOf_left (H : Diam p a b) : unitOf p a b a = endL := by
  have := H.left
  have h : p b 0 - p a 0 ≠ 0 := by linarith
  refine Prod.ext ?_ ?_
  · simp only [unitOf, Program.unit, endL, H.radius_eq, midX]; field_simp; ring
  · simp [unitOf, Program.unit, endL]

theorem unitOf_right (H : Diam p a b) : unitOf p a b b = endR := by
  have := H.left
  have h : p b 0 - p a 0 ≠ 0 := by linarith
  refine Prod.ext ?_ ?_
  · simp only [unitOf, Program.unit, endR, H.radius_eq, midX]; field_simp; ring
  · simp [unitOf, Program.unit, endR, H.level]

theorem unit_inj (H : Diam p a b) {x y : P}
    (h : Program.unit (p a) (p b) x = Program.unit (p a) (p b) y) : x = y := by
  have hr := H.radius_pos.ne'
  have h1 := (div_left_inj' hr).1 (congrArg Prod.fst h)
  have h2 := (div_left_inj' hr).1 (congrArg Prod.snd h)
  exact P_ext (by linarith) (by linarith)

theorem unitWorld (H : Diam p a b) (hp : Function.Injective p)
    (hcol : ∀ i, ∃ j, j ≠ i ∧ col j = col i) : UnitWorld (unitOf p a b) col a b where
  left := unitOf_left H
  right := unitOf_right H
  below i ha hb := div_neg_of_neg_of_pos (by linarith [(H.below i ha hb).1]) H.radius_pos
  inj _ _ h := hp (unit_inj H h)
  twice := hcol

/-- **General position gives sight**: every robot sees every robot at another place. -/
theorem sees_of_wide (H : Diam p a b) (hW : Wide col p a b) {i j : Fin n} (hij : p i ≠ p j) :
    SeesOpaque p i j := by
  rintro l - - ⟨x, y, hx, hy, hxy, h⟩
  have e0 : p l 0 = x * p i 0 + y * p j 0 := by rw [← h]; simp
  have e1 : p l 1 = x * p i 1 + y * p j 1 := by rw [← h]; simp
  have hx' : x = 1 - y := by linarith
  have hr := H.radius_pos.ne'
  have hil : p i ≠ p l := by
    intro e
    rw [← e] at e0 e1
    refine hij (P_ext ?_ ?_)
    · exact mul_left_cancel₀ hy.ne' (by rw [hx'] at e0; linarith)
    · exact mul_left_cancel₀ hy.ne' (by rw [hx'] at e1; linarith)
  have hjl : p j ≠ p l := by
    have hy' : y = 1 - x := by linarith
    intro e
    rw [← e] at e0 e1
    refine hij (P_ext ?_ ?_)
    · exact mul_left_cancel₀ hx.ne' (by rw [hy'] at e0; linarith)
    · exact mul_left_cancel₀ hx.ne' (by rw [hy'] at e1; linarith)
  refine hW _ (Or.inr ⟨i, rfl⟩) _ (Or.inr ⟨j, rfl⟩) _ (Or.inr ⟨l, rfl⟩)
    (fun e => hij (unit_inj H e)) (fun e => hil (unit_inj H e)) (fun e => hjl (unit_inj H e)) ?_
  simp only [Coll, unitOf, Program.unit, e0, e1, hx']
  field_simp
  ring

/-! ### The rule in such a configuration -/

/-- The coloured positions of all other robots. -/
def allOthers (q : Config n) (col : Fin n → Fin m) (i : Fin n) : Finset (P × Fin m) :=
  (Finset.univ.filter fun j => j ≠ i).image fun j => (q j, col j)

theorem mem_pos {q : Config n} {i : Fin n} {x : P} :
    x ∈ (allOthers q col i).image Prod.fst ↔ ∃ j, j ≠ i ∧ q j = x := by
  simp [allOthers]

theorem lowOf_eq {A : Type} {S : Finset A} {f : A → ℝ} {e : A} (he : e ∈ S)
    (h : ∀ q ∈ S, f e ≤ f q) : lowOf S f = f e := by
  unfold lowOf
  rw [dite_eq_left ⟨e, he⟩]
  exact le_antisymm (Finset.inf'_le _ he) (Finset.le_inf' _ _ h)

theorem leftEnd_eq {S : Finset P} {e : P} (he : e ∈ S) (h : ∀ q ∈ S, q ≠ e → e 0 < q 0) :
    leftEnd S = e := by
  have h1 : lowOf S (fun q => q 0) = e 0 := lowOf_eq he fun q hq => by
    by_cases h' : q = e
    · rw [h']
    · exact (h q hq h').le
  have h2 : (S.filter fun q => q 0 = e 0) = {e} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, h3⟩
      by_contra h'
      exact (h q hq h').ne' h3
    · rintro rfl; exact ⟨he, rfl⟩
  unfold leftEnd
  rw [h1, h2, lowOf_eq (Finset.mem_singleton_self e) (by simp)]
  exact P_ext (by simp) (by simp)

theorem rightEnd_eq {S : Finset P} {e : P} (he : e ∈ S) (h : ∀ q ∈ S, q ≠ e → q 0 < e 0) :
    rightEnd S = e := by
  have h1 : highOf S (fun q => q 0) = e 0 := by
    unfold highOf
    rw [lowOf_eq (f := fun q : P => -q 0) he fun q hq => ?_, neg_neg]
    by_cases h' : q = e
    · rw [h']
    · exact (neg_lt_neg (h q hq h')).le
  have h2 : (S.filter fun q => q 0 = e 0) = {e} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, h3⟩
      by_contra h'
      exact (h q hq h').ne h3
    · rintro rfl; exact ⟨he, rfl⟩
  unfold rightEnd
  rw [h1, h2, lowOf_eq (Finset.mem_singleton_self e) (by simp)]
  exact P_ext (by simp) (by simp)

variable {q : Config n}

theorem ends (H : Diam q a b) {i : Fin n} (ha : i ≠ a) (hb : i ≠ b) :
    leftEnd ((allOthers q col i).image Prod.fst) = q a ∧
      rightEnd ((allOthers q col i).image Prod.fst) = q b := by
  constructor
  · refine leftEnd_eq (mem_pos.2 ⟨a, ha.symm, rfl⟩) fun x hx hne => ?_
    obtain ⟨j, -, rfl⟩ := mem_pos.1 hx
    by_cases h2 : j = b
    · rw [h2]; exact H.left
    · exact (H.between (fun e => hne (by rw [e])) h2).1
  · refine rightEnd_eq (mem_pos.2 ⟨b, hb.symm, rfl⟩) fun x hx hne => ?_
    obtain ⟨j, -, rfl⟩ := mem_pos.1 hx
    by_cases h2 : j = a
    · rw [h2]; exact H.left
    · exact (H.between h2 (fun e => hne (by rw [e]))).2

theorem discView_all (q : Config n) (a b : Fin n) (i : Fin n) :
    discView (q a) (q b) (q i) (allOthers q col i) = discOf (unitOf q a b) col i := by
  unfold discView discOf allOthers
  rw [Finset.image_image]
  rfl

/-- The diameter robots stay. -/
theorem rule_ends (H : Diam q a b) :
    rule (q a) (allOthers q col a) = q a ∧ rule (q b) (allOthers q col b) = q b := by
  constructor
  · have h1 : LeftTerm (q a) ((allOthers q col a).image Prod.fst) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_pos.1 hx
      by_cases h2 : j = b
      · rw [h2]; exact Or.inl H.left
      · exact Or.inl (H.between hj h2).1
    have h2 : Hold (q a) ((allOthers q col a).image Prod.fst) := by
      refine ⟨q b, mem_pos.2 ⟨b, H.ne.symm, rfl⟩, H.level.symm, H.left.ne', fun x hx hne => ?_⟩
      obtain ⟨j, hj, rfl⟩ := mem_pos.1 hx
      exact Or.inr (H.below j hj fun e => hne (by rw [e]))
    unfold rule
    simp only
    rw [ite_eq_left (Or.inl h1), ite_eq_left h2]
  · have h1 : RightTerm (q b) ((allOthers q col b).image Prod.fst) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_pos.1 hx
      by_cases h2 : j = a
      · rw [h2]; exact Or.inl H.left
      · exact Or.inl (H.between h2 hj).2
    have h2 : Hold (q b) ((allOthers q col b).image Prod.fst) := by
      refine ⟨q a, mem_pos.2 ⟨a, H.ne, rfl⟩, H.level, H.left.ne, fun x hx hne => ?_⟩
      obtain ⟨j, hj, rfl⟩ := mem_pos.1 hx
      have h3 := H.below j (fun e => hne (by rw [e])) hj
      refine Or.inr ⟨by rw [← H.level]; exact h3.1, ?_⟩
      have h4 := h3.2
      unfold InDisc midX radius at h4 ⊢
      rw [← H.level, abs_sub_comm, add_comm (q b 0)]
      exact h4
    unfold rule
    simp only
    rw [ite_eq_left (Or.inr h1), ite_eq_left h2]

/-- Every other robot runs the stages 3 to 5. -/
theorem rule_below (H : Diam q a b) {i : Fin n} (ha : i ≠ a) (hb : i ≠ b) :
    rule (q i) (allOthers q col i) = perform (q a) (q b) (q i)
      ((allOthers q col i).image Prod.fst) (discOf (unitOf q a b) col i).act := by
  have hbt := H.between ha hb
  have hbl := H.below i ha hb
  have hA : q a ∈ (allOthers q col i).image Prod.fst := mem_pos.2 ⟨a, ha.symm, rfl⟩
  have hB : q b ∈ (allOthers q col i).image Prod.fst := mem_pos.2 ⟨b, hb.symm, rfl⟩
  have h1 : ¬ (LeftTerm (q i) ((allOthers q col i).image Prod.fst) ∨
      RightTerm (q i) ((allOthers q col i).image Prod.fst)) := by
    rintro (h | h)
    · rcases h _ hA with h | h <;> linarith [hbt.1, h, (h : _)]
    · rcases h _ hB with h | h <;> linarith [hbt.2, h, (h : _)]
  have h2 : Shaped (q a) (q b) (q i) ((allOthers q col i).image Prod.fst) := by
    refine ⟨H.level, Or.inr hbl, fun x hx h3 h4 => ?_⟩
    obtain ⟨j, hj, rfl⟩ := mem_pos.1 hx
    exact Or.inr (H.below j (fun e => h3 (by rw [e])) (fun e => h4 (by rw [e])))
  have h3 : ¬ ∃ x ∈ (allOthers q col i).image Prod.fst, q a 1 < x 1 := by
    rintro ⟨x, hx, h⟩
    obtain ⟨j, hj, rfl⟩ := mem_pos.1 hx
    by_cases e1 : j = a
    · rw [e1] at h; exact lt_irrefl _ h
    by_cases e2 : j = b
    · rw [e2, H.level] at h; exact lt_irrefl _ h
    · exact lt_asymm h (H.below j e1 e2).1
  unfold rule
  simp only
  rw [(ends H ha hb).1, (ends H ha hb).2, ite_eq_right h1, ite_eq_left h2]
  unfold shapedDest
  rw [ite_eq_right (not_lt.2 hbl.1.le), ite_eq_right h3, discView_all]

/-! ### Both frames -/

theorem globalView_all (h : ∀ i j, i ≠ j → SeesOpaque p i j) (i : Fin n) (s : ℝ) :
    ((globalView col p i).image fun o => (flip s o.1, o.2)) =
      allOthers (fun j => flip s (p j)) col i := by
  unfold globalView allOthers
  rw [Finset.image_image]
  have : (Finset.univ.filter fun j => j ≠ i ∧ SeesOpaque p i j) =
      Finset.univ.filter fun j => j ≠ i :=
    Finset.filter_congr fun j _ => ⟨fun h' => h'.1, fun h' => ⟨h', h i j h'.symm⟩⟩
  rw [this]
  rfl

theorem flip_fst (s : ℝ) (x : P) : Program.flip s x 0 = s * x 0 := by simp [Program.flip]
theorem flip_snd (s : ℝ) (x : P) : Program.flip s x 1 = x 1 := by simp [Program.flip]

theorem flip_one (x : P) : flip 1 x = x :=
  P_ext (by rw [flip_fst, one_mul]) (flip_snd _ _)

theorem diam_mirror (H : Diam p a b) : Diam (fun j => flip (-1) (p j)) b a where
  level := by simpa [flip_fst, flip_snd] using H.level.symm
  left := by simpa [flip_fst, flip_snd] using H.left
  below i hb ha := by
    have h := H.below i ha hb
    refine ⟨by simpa [flip_snd, ← H.level] using h.1, ?_⟩
    have h2 := h.2
    have e : |-p a 0 - -p b 0| = |p b 0 - p a 0| := by congr 1; ring
    unfold InDisc midX radius at h2 ⊢
    simp only [flip_fst, flip_snd, neg_mul, one_mul]
    rw [e, ← H.level]
    calc _ = (p i 0 - (p a 0 + p b 0) / 2) ^ 2 + (p i 1 - p a 1) ^ 2 := by ring
      _ ≤ _ := h2

theorem unitOf_mirror (H : Diam p a b) (j : Fin n) :
    unitOf (fun j => flip (-1) (p j)) b a j = refl (-1) (unitOf p a b j) := by
  have e : |-p a 0 - -p b 0| = |p b 0 - p a 0| := by congr 1; ring
  refine Prod.ext ?_ ?_
  · simp only [unitOf, Program.unit, refl, midX, radius, flip_fst, neg_mul, one_mul, e]
    ring
  · simp only [unitOf, Program.unit, refl, radius, flip_fst, flip_snd, neg_mul, one_mul, e,
      H.level]

/-- The view of the program is the one in unit coordinates, reflected for the sign `-1`. -/
theorem viewOf_eq (H : Diam p a b) (h : ∀ i j, i ≠ j → SeesOpaque p i j) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {i : Fin n} (ha : i ≠ a) (hb : i ≠ b) :
    viewOf col s p i = viewIn (unitOf p a b) col s i := by
  unfold viewOf
  simp only
  rw [globalView_all h]
  rcases hs with rfl | rfl
  · simp only [flip_one, viewIn, refl_one]
    rw [(ends H ha hb).1, (ends H ha hb).2, discView_all]
  · have H' := diam_mirror H
    have e := ends (col := col) H' hb ha
    rw [e.1, e.2]
    refine (discView_all (fun j => flip (-1) (p j)) b a i).trans ?_
    unfold viewIn
    congr 1
    funext j
    exact unitOf_mirror H j

/-- The destination of a robot below the diameter, in unit coordinates of the global frame. -/
theorem absDest_below (H : Diam p a b) (h : ∀ i j, i ≠ j → SeesOpaque p i j) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {i : Fin n} (ha : i ≠ a) (hb : i ≠ b) :
    ((viewOf col s p i).act = .stay → absDest col s p i = p i) ∧
      ∀ u, (viewOf col s p i).act = .go u →
        Program.unit (p a) (p b) (absDest col s p i) = refl s u := by
  have hr := H.radius_pos.ne'
  rw [viewOf_eq H h hs ha hb]
  unfold absDest
  rw [globalView_all h]
  rcases hs with rfl | rfl
  · simp only [flip_one, viewIn, refl_one]
    rw [rule_below H ha hb]
    refine ⟨fun e => by rw [e]; rfl, fun u e => ?_⟩
    rw [e]
    refine Prod.ext ?_ ?_
    · simp only [perform, Program.unit, PiLp.toLp_apply, Matrix.cons_val_zero]; field_simp; ring
    · simp only [perform, Program.unit, PiLp.toLp_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero]; field_simp; ring
  · have H' := diam_mirror H
    have e0 := rule_below (col := col) H' hb ha
    have e1 : discOf (unitOf (fun j => flip (-1) (p j)) b a) col i =
        viewIn (unitOf p a b) col (-1) i := by
      unfold viewIn; congr 1; funext j; exact unitOf_mirror H j
    rw [e1] at e0
    rw [e0]
    refine ⟨fun e => by rw [e]; exact flip_flip (Or.inr rfl) _, fun u e => ?_⟩
    rw [e]
    have e2 : |-p a 0 - -p b 0| = |p b 0 - p a 0| := by congr 1; ring
    have hr2 : |p b 0 - p a 0| ≠ 0 := fun h0 => hr (by unfold radius; rw [h0, zero_div])
    refine Prod.ext ?_ ?_
    · simp only [perform, Program.unit, refl, midX, radius, flip_fst, flip_snd,
        Matrix.cons_val_zero, neg_mul, one_mul, e2]
      field_simp; ring
    · simp only [perform, Program.unit, refl, midX, radius, flip_fst, flip_snd,
        Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, one_mul, e2, H.level]
      field_simp; ring

theorem absDest_ends (H : Diam p a b) (h : ∀ i j, i ≠ j → SeesOpaque p i j) {s : ℝ}
    (hs : s = 1 ∨ s = -1) : absDest col s p a = p a ∧ absDest col s p b = p b := by
  unfold absDest
  rw [globalView_all h, globalView_all h]
  rcases hs with rfl | rfl
  · simp only [flip_one]; exact rule_ends H
  · have e := rule_ends (col := col) (diam_mirror H)
    rw [e.1, e.2]
    exact ⟨flip_flip (Or.inr rfl) _, flip_flip (Or.inr rfl) _⟩

/-! ### The main theorems -/

/-- **The invariant holds before the first robot goes inside**: if all robots are on the semicircle,
nothing else is needed. -/
theorem wide_of_onC (h : ∀ i, OnC (unitOf p a b i)) : Wide col p a b := by
  refine genPos_of_circle ?_
  rintro z (hz | ⟨i, rfl⟩)
  · exact places_onC hz
  · exact h i

/-- **One round of the last stage.**  `a` and `b` are the diameter robots, all others are below them
in the semicircle, the positions are distinct, every colour is on two robots, the robots and the
special places are in general position (`Wide`), and every robot that is active and no diameter robot
is in a legal state of the last stage (`Legit`), in its own frame.  Then, for every set of active
robots and all signs of the frames, the same holds after the round: the diameter robots have not
moved, all others are below them in the semicircle, and the general position is kept. -/
theorem lastStage_step (hcol : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hp : Function.Injective p)
    (H : Diam p a b) (hW : Wide col p a b) (σ : Set (Fin n)) (s : Fin n → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hL : ∀ i ∈ σ, i ≠ a → i ≠ b → (viewOf col (s i) p i).Legit) :
    absStep col σ s p a = p a ∧ absStep col σ s p b = p b ∧
      Diam (absStep col σ s p) a b ∧ Wide col (absStep col σ s p) a b := by
  have hsee : ∀ i j, i ≠ j → SeesOpaque p i j := fun i j h => sees_of_wide H hW (hp.ne h)
  have U := unitWorld (col := col) H hp hcol
  have ea : absStep col σ s p a = p a := by
    unfold absStep; split_ifs
    · exact (absDest_ends H hsee (hs a)).1
    · rfl
  have eb : absStep col σ s p b = p b := by
    unfold absStep; split_ifs
    · exact (absDest_ends H hsee (hs b)).2
    · rfl
  -- the new places
  have hnew : ∀ i, i ≠ a → i ≠ b →
      Program.unit (p a) (p b) (absStep col σ s p i) = unitOf p a b i ∨
      (Program.unit (p a) (p b) (absStep col σ s p i) ∈ places n (Finset.univ.image col).card ∧
        (Program.unit (p a) (p b) (absStep col σ s p i)).2 < 0) ∨
      (i ∈ σ ∧ ∃ u, (In (unitOf p a b) col (s i) i u ∧
          (viewIn (unitOf p a b) col (s i) i).act = .go u) ∧
        Program.unit (p a) (p b) (absStep col σ s p i) = refl (s i) u) := by
    intro i ha hb
    by_cases hi : i ∈ σ
    swap
    · refine Or.inl ?_
      unfold absStep; rw [ite_eq_right hi]; rfl
    have hL1 := hL i hi ha hb
    have hd := absDest_below (col := col) H hsee (hs i) ha hb
    have e : absStep col σ s p i = absDest col (s i) p i := by
      unfold absStep; rw [ite_eq_left hi]
    rw [e]
    rw [viewOf_eq H hsee (hs i) ha hb] at hL1 hd
    rcases legit_act hL1 with h | ⟨u, h1, h2, h⟩ | ⟨u, h, h1⟩
    · exact Or.inl (by rw [hd.1 h]; rfl)
    · refine Or.inr (Or.inl ?_)
      rw [hd.2 u h]
      refine ⟨refl_places (hs i) ?_, h2⟩
      rw [mem_special, viewIn_n U (hs i), viewIn_k U] at h1
      exact h1
    · exact Or.inr (Or.inr ⟨hi, u, ⟨h1, h⟩, hd.2 u h⟩)
  have hLv : ∀ i ∈ σ, i ≠ a → i ≠ b → (viewIn (unitOf p a b) col (s i) i).Legit := by
    intro i hi ha hb
    rw [← viewOf_eq H hsee (hs i) ha hb]; exact hL i hi ha hb
  have hsq : ∀ (s : ℝ) (z : ℝ × ℝ), (s = 1 ∨ s = -1) → (refl s z).1 ^ 2 = z.1 ^ 2 := by
    rintro s z (rfl | rfl) <;> simp [refl]
  have hr := H.radius_pos
  have hD : Diam (absStep col σ s p) a b := by
    refine ⟨by rw [ea, eb]; exact H.level, by rw [ea, eb]; exact H.left, fun i ha hb => ?_⟩
    rw [ea, eb]
    have h : (Program.unit (p a) (p b) (absStep col σ s p i)).2 < 0 ∧
        (Program.unit (p a) (p b) (absStep col σ s p i)).1 ^ 2 +
          (Program.unit (p a) (p b) (absStep col σ s p i)).2 ^ 2 ≤ 1 := by
      rcases hnew i ha hb with h | ⟨h1, h2⟩ | ⟨hi, u, hu, h⟩
      · rw [h]
        refine ⟨U.below i ha hb, ?_⟩
        have h2 := (H.below i ha hb).2
        unfold InDisc at h2
        simp only [unitOf, Program.unit, div_pow]
        rw [← add_div, div_le_one (by positivity)]
        exact h2
      · exact ⟨h2, (places_onC h1).le⟩
      · obtain ⟨-, -, h3, h4⟩ := in_good U (hs i) (hLv i hi ha hb) hu.1
        rw [h, hsq _ _ (hs i)]
        exact ⟨h3, h4⟩
    refine ⟨?_, ?_⟩
    · have := (div_neg_iff.1 h.1).resolve_left (fun h' => lt_asymm h'.2 hr)
      linarith [this.1]
    · have h2 := h.2
      simp only [Program.unit, div_pow] at h2
      rw [← add_div, div_le_one (by positivity)] at h2
      exact h2
  refine ⟨ea, eb, hD, ?_⟩
  have hunit : ∀ i, unitOf (absStep col σ s p) a b i =
      Program.unit (p a) (p b) (absStep col σ s p i) := fun i => by unfold unitOf; rw [ea, eb]
  have hends : ∀ i, i = a ∨ i = b →
      unitOf (absStep col σ s p) a b i ∈ places n (Finset.univ.image col).card := by
    rintro i (rfl | rfl)
    · rw [unitOf_left hD]; exact Or.inl rfl
    · rw [unitOf_right hD]; exact Or.inr (Or.inl rfl)
  by_cases hex : ∃ i, i ∈ σ ∧ i ≠ a ∧ i ≠ b ∧ ∃ u, In (unitOf p a b) col (s i) i u ∧
      (viewIn (unitOf p a b) col (s i) i).act = .go u
  · obtain ⟨i0, hi0, ha0, hb0, u0, hu0, hact⟩ := hex
    obtain ⟨hg, h0, -, -⟩ := in_good U (hs i0) (hLv i0 hi0 ha0 hb0) hu0
    refine GenPos.mono ?_ (genPos_good hW hg h0)
    rintro z (hz | ⟨i, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl hz))
    by_cases ha : i = a
    · exact Or.inr (Or.inr (Or.inl (hends i (Or.inl ha))))
    by_cases hb : i = b
    · exact Or.inr (Or.inr (Or.inl (hends i (Or.inr hb))))
    rw [hunit]
    rcases hnew i ha hb with h | ⟨h, -⟩ | ⟨hi, u, hu, h⟩
    · rw [h]; exact Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl h))
    · rw [h]
      have hu' : u = u0 ∨ u = refl (-1) u0 := by
        by_cases e : i = i0
        · subst e
          exact Or.inl (Act.go.inj (hu.2.symm.trans hact))
        · exact in_pair U (hs i0) (hs i) ha0 hb0 ha hb (hLv i0 hi0 ha0 hb0) (hLv i hi ha hb) e
            hu0 hu.1
      have : refl (s i) u = u0 ∨ refl (s i) u = refl (-1) u0 := by
        rcases hs i with e | e <;> rw [e]
        · rw [refl_one]; exact hu'
        · rcases hu' with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (refl_refl (Or.inr rfl) _)
      rcases this with e | e
      · rw [e]; exact Or.inr (Or.inl rfl)
      · rw [e]; exact Or.inl rfl
  · refine GenPos.mono ?_ hW
    rintro z (hz | ⟨i, rfl⟩)
    · exact Or.inl hz
    by_cases ha : i = a
    · exact Or.inl (hends i (Or.inl ha))
    by_cases hb : i = b
    · exact Or.inl (hends i (Or.inr hb))
    rw [hunit]
    rcases hnew i ha hb with h | ⟨h, -⟩ | ⟨hi, u, hu, h⟩
    · rw [h]; exact Or.inr ⟨i, rfl⟩
    · exact Or.inl h
    · exact (hex ⟨i, hi, ha, hb, u, hu⟩).elim

/-- In such a configuration both diameter robots are at a place of their own. -/
theorem Diam.alone (H : Diam p a b) (i : Fin n) : (i ≠ a → p i ≠ p a) ∧ (i ≠ b → p i ≠ p b) := by
  have h : ∀ i, i ≠ a → p i ≠ p a := by
    intro i ha e
    by_cases hb : i = b
    · rw [hb] at e; have := H.left; rw [e] at this; exact lt_irrefl _ this
    · have := (H.between ha hb).1; rw [e] at this; exact lt_irrefl _ this
  refine ⟨h i, fun hb e => ?_⟩
  by_cases ha : i = a
  · rw [ha] at e; have := H.left; rw [e] at this; exact lt_irrefl _ this
  · have := (H.between ha hb).2; rw [e] at this; exact lt_irrefl _ this

/-- **The diameter robots stay in sight** (the open step of p. 22): under the hypotheses of
`lastStage_step`, after the round every robot sees both diameter robots and is seen by them, and any
two robots at different places see each other. -/
theorem lastStage_sight (hcol : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hp : Function.Injective p)
    (H : Diam p a b) (hW : Wide col p a b) (σ : Set (Fin n)) (s : Fin n → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hL : ∀ i ∈ σ, i ≠ a → i ≠ b → (viewOf col (s i) p i).Legit) :
    (∀ i, i ≠ a → SeesOpaque (absStep col σ s p) i a ∧ SeesOpaque (absStep col σ s p) a i) ∧
      (∀ i, i ≠ b → SeesOpaque (absStep col σ s p) i b ∧ SeesOpaque (absStep col σ s p) b i) ∧
      ∀ i j, absStep col σ s p i ≠ absStep col σ s p j → SeesOpaque (absStep col σ s p) i j := by
  obtain ⟨-, -, hD, hW'⟩ := lastStage_step hcol hp H hW σ s hs hL
  have h := fun i j => sees_of_wide (i := i) (j := j) hD hW'
  exact ⟨fun i hi => ⟨h _ _ ((hD.alone i).1 hi), h _ _ ((hD.alone i).1 hi).symm⟩,
    fun i hi => ⟨h _ _ ((hD.alone i).2 hi), h _ _ ((hD.alone i).2 hi).symm⟩, h⟩

end Step

end

end MobilityMatters.Survey.Separation.Opaque.InnerPoint
