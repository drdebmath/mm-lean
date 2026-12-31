module

public import MobilityMatters.Survey.Separation.Opaque.RevisedTwo

@[expose] public section

/-!
# Separation of opaque robots in SSYNC: `Lemma3'` is false for the second revision of the program

Hub task #6979, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434; the journal version was not
read).  The task asks to prove or refute `∃ c, Lemma3' revStep2 c` (Lemmas 2 and 3, pp. 18-19: from level ends to
the semicircle or a legal state) for the second revision of **our** program (R6 to R14, `Opaque/RevisedTwo.lean`,
design #6899).  **The statement is refuted**: five robots that nobody ever moves.  The fault is in our revised
program.  **Neither the printed Lemmas 2 and 3 nor Theorem 1 of the paper is refuted**, and the algorithm as
printed is not examined here.

| source | Lean name | status |
|---|---|---|
| Lemmas 2 and 3, pp. 18-19, for the second revision | `not_lemma3'_revStep2`, `not_exists_lemma3'_revStep2` | `Lemma3' revStep2 c` is FALSE for every `c`, PROVED, no hypothesis |
| Lemmas 2 and 3, pp. 18-19, as printed | none | NOT STATED here, not refuted |
| such places for the robots inside exist | `exists_spot` | PROVED, no hypothesis (not explicit: by counting) |
| nobody ever moves from the start | `dead_step` | PROVED for all sets of active robots and all signs; hypotheses: `Spot A B`, `Apart spec4m ..`, both supplied by `exists_spot` |
| the start has level ends and the flag | `dead_level`, `dead_flag` | PROVED, hypothesis: `Spot A B` |
| no diameter with all others below in the disc, so neither `Circle` nor `Legal` | `dead_not_diam` | PROVED, hypothesis: `Spot A B` |
| it is not separated | `dead_not_separated` | PROVED, hypothesis: `Spot A B` |
| the statements of the stages together | `not_stageProps2_revStep2` | `StageProps2 revStep2 c` is FALSE for every `c`, PROVED, no hypothesis |
| the second revision solves the model | `program2_fails` | FALSE, PROVED, no hypothesis (a well-formed start) |
| `Lemma3'` for a corrected rule | none | NOT STATED |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY, not refuted |

No survey row is booked.

## The start

The ends `0` at `(-1, 0)` and `1` at `(1, 0)` have the colour `0`; the robots `2`, `3`, `4` have the colour `1`.  The
robots `2`, near `(2/5, -3/10)`, and `3`, near `(-3/10, -2/5)`, are at the distance `1/2` from the middle, which is the
final radius of their colour.  Robot `4`, near `(-93/100, -49/100)`, is outside of the disc and exactly behind
robot `3` as seen from robot `2`.

* Robot `2` does not see robot `4`.  It sees the ends and a settled robot, so its view is legal (`View.EndState`: nobody is
  left on the semicircle), and `looseRule` lets it stay.
* Robot `3` sees robot `4` outside, so its view is not legal.  It waits for robot `2`, which is higher (R11).
* Robot `4` waits for robot `3`, which is higher.
* An end sees the other end on its level and stays (R10); robot `3` is off the semicircle, so it does not go inside.

So "the highest first" (R11) and "stay in a legal view" block each other.  The robots `2` and `3` have to be in general
position with the special places of the semicircle (`View.GeneralPos`).  On two short
arcs near the given places only countably many points are excluded, and `exists_spot` takes others.  No short move occurs, so the start does not depend on
the arbitrary choice in `aim`.

The two routes named in the task (a new false end on the level of the ends; a heir place of a smaller count) were
not searched: this start needs neither, and `dead_flag` shows that the flag `SameExt2` holds all the time.

A correction to discuss, NOT made here and not tested: a robot that sees somebody outside of the disc should not
wait for a higher robot inside that may take its own view for a legal one.
-/

namespace MobilityMatters.Survey.Separation.Opaque.TwoLanding

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.InnerPoint
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo

noncomputable section

open Classical

/-! ## The view of the upper robot inside -/

/-- The view of a robot at `z` that sees the two ends in the colour `0` and a robot at `c` in the colour `1`. -/
def threeView (z c : ℝ × ℝ) : View 2 := ⟨z, {(endL, 0), (endR, 0), (c, 1)}⟩

section ThreeView

variable {z c : ℝ × ℝ}

theorem three_n (h : c.2 < 0) : (threeView z c).n = 4 := by
  have h1 : c ≠ endL := fun e => by rw [e] at h; simp [endL] at h
  have h2 : c ≠ endR := fun e => by rw [e] at h; simp [endR] at h
  have h3 : endL ≠ endR := fun e => by have := congrArg Prod.fst e; norm_num [endL, endR] at this
  unfold View.n threeView
  simp only
  rw [Finset.card_insert_of_notMem (by simp [h3]), Finset.card_insert_of_notMem (by simp),
    Finset.card_singleton]

theorem three_k : (threeView z c).k = 2 := by
  unfold View.k threeView
  simp only [Finset.image_insert, Finset.image_singleton]
  decide

/-- The special places depend only on the number of robots and of colours in sight. -/
theorem special_congr {D D' : View 2} (hn : D.n = D'.n) (hk : D.k = D'.k) : D.special = D'.special := by
  have hI : D.I = D'.I := by unfold View.I; rw [hn]
  have ha : D.alpha = D'.alpha := by unfold View.alpha; rw [hI]
  have hG : D.G = D'.G := by unfold View.G View.M; rw [hI]
  have hg : D.grid = D'.grid := by unfold View.grid; rw [ha]
  have hc : D.codePt = D'.codePt := by unfold View.codePt; rw [ha, hG]
  have hS : D.Slot = D'.Slot := by
    funext i; unfold View.Slot View.Plain View.mark View.off; rw [hI, hn, hk]
  unfold View.special
  rw [hI, hg, hc]
  simp only [hS]

theorem three_others (_h : c.2 < 0) {o : (ℝ × ℝ) × Fin 2} (ho : o ∈ (threeView z c).others) :
    o = (c, 1) := by
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ho
  simp only [threeView, Finset.mem_insert, Finset.mem_singleton] at h1
  rcases h1 with rfl | rfl | h1
  · exact absurd rfl h2
  · exact absurd rfl h3
  · exact h1

theorem three_inner (h : c.2 < 0) (hc : ¬ OnC c) {o : (ℝ × ℝ) × Fin 2} (ho : o ∈ (threeView z c).others) :
    ¬ OnC o.1 := by
  rw [three_others h ho]; exact hc

theorem three_arcs (h : c.2 < 0) (hc : ¬ OnC c) : (threeView z c).arcs = ∅ :=
  Finset.filter_eq_empty_iff.2 fun _ ho hA => three_inner h hc ho hA.1

theorem three_onW (h : c.2 < 0) (hc : ¬ OnC c) : (threeView z c).onW = ∅ :=
  Finset.filter_eq_empty_iff.2 fun _ ho => three_inner h hc (Finset.mem_filter.1 ho).1

theorem three_rank (h : c.2 < 0) : (threeView z c).rank 1 = 1 := by
  have h1 : c ≠ endL := fun e => by rw [e] at h; simp [endL] at h
  have h3 : endL ≠ endR := fun e => by have := congrArg Prod.fst e; norm_num [endL, endR] at this
  have h0 : (endL, (0 : Fin 2)) ∈ (threeView z c).seen := by simp [threeView]
  have h2 : (endL, (1 : Fin 2)) ∉ (threeView z c).seen := by simp [threeView, h3, h1.symm]
  unfold View.rank
  rw [ite_eq_right h2, Finset.filter_eq_empty_iff.2, Finset.card_empty]
  rintro d - ⟨h4, h5⟩
  exact h4 (by rwa [show d = 0 by omega])

/-- **The upper robot inside takes its view for a legal one**: it and the robot that it sees are on the
semicircle of radius `1 / 2`, in general position. -/
theorem three_legit (hc : c.2 < 0) (h1 : z.1 ^ 2 + z.2 ^ 2 = 1 / 4) (h2 : c.1 ^ 2 + c.2 ^ 2 = 1 / 4)
    (hG : (threeView z c).GeneralPos) : (threeView z c).Legit := by
  have hz : ¬ OnC z := fun h => by unfold OnC at h; linarith
  have hc' : ¬ OnC c := fun h => by unfold OnC at h; linarith
  have hA : ¬ (threeView z c).Arc (threeView z c).me := fun h => hz h.1
  have ha := three_arcs (z := z) hc hc'
  have hW := three_onW (z := z) hc hc'
  refine ⟨⟨⟨⟨Or.inr ⟨hA, Or.inl (by rw [ha]; simp)⟩, fun o ho => ?_, fun h => absurd h hz⟩,
    ⟨0, by simp [threeView], by simp [threeView]⟩, fun o ho => ?_, fun o ho => ?_⟩,
    Or.inr (Or.inr ⟨hz, 1, le_rfl, by rw [three_k]; norm_num, ?_⟩), hG⟩, ?_⟩
  · rw [hW] at ho; simp at ho
  · rw [hW] at ho; simp at ho
  · rw [three_others hc (Finset.mem_filter.1 (Finset.mem_filter.1 ho).1).1]
    unfold View.Settled
    simp only
    rw [three_rank hc, three_k]
    exact ⟨by norm_num, by rw [h2]; norm_num⟩
  · rw [three_k]
    show z.1 ^ 2 + z.2 ^ 2 = _
    rw [h1]; norm_num
  · rw [ite_eq_right (by rw [ha]; simpa using hA)]
    refine Or.inr (Or.inr ⟨?_, fun h => hz h.1.1, Or.inr hz⟩)
    unfold View.U; rw [hW]; rfl

end ThreeView

/-! ## Two robots inside in general position -/

/-- `a` and `b` are in the column of no other place of `W` or of each other, and on no line through two. -/
def Apart (W : Finset (ℝ × ℝ)) (a b : ℝ × ℝ) : Prop :=
  ∀ z, z = a ∨ z = b → ∀ q ∈ insert a (insert b W), q ≠ z → q.1 ≠ z.1 ∧
    ∀ q' ∈ insert a (insert b W), q' ≠ z → q ≠ q' → ¬ Coll z q q'

/-- A bent curve has a point in the column of no place of `W` and on no line through two of them. -/
theorem exists_off {g : ℝ → P} (hg : Bent g) (W : Finset (ℝ × ℝ)) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ q ∈ W, q.1 ≠ g t 0 ∧ ∀ q' ∈ W, q ≠ q' → ¬ Coll (g t 0, g t 1) q q' := by
  let B1 : Set ℝ := ⋃ q ∈ (W : Set (ℝ × ℝ)), {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 * g t 0 + 0 * g t 1 = q.1}
  let B2 : Set ℝ := ⋃ x ∈ {x : (ℝ × ℝ) × (ℝ × ℝ) | x.1 ∈ W ∧ x.2 ∈ W ∧ x.1 ≠ x.2},
    {t | t ∈ Set.Ioo (0 : ℝ) 1 ∧ (x.1.2 - x.2.2) * g t 0 + (x.2.1 - x.1.1) * g t 1 =
      x.2.1 * x.1.2 - x.1.1 * x.2.2}
  have h1 : B1.Countable := W.countable_toSet.biUnion fun q _ => hg _ _ _ (Or.inl one_ne_zero)
  have h2 : B2.Countable := by
    refine Set.Countable.biUnion ?_ fun x hx => hg _ _ _ ?_
    · exact ((W ×ˢ W).countable_toSet).mono fun x hx => by
        simpa using (⟨hx.1, hx.2.1⟩ : x.1 ∈ W ∧ x.2 ∈ W)
    · by_contra h; push Not at h
      exact hx.2.2 (Prod.ext (by linarith [h.2]) (by linarith [h.1]))
  obtain ⟨t, ht, hn⟩ : ∃ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ B1 ∪ B2 := by
    by_contra h
    push Not at h
    have hc : (Set.Ioo (0 : ℝ) 1).Countable := (h1.union h2).mono h
    exact not_le_of_gt Cardinal.aleph0_lt_continuum
      ((Cardinal.mk_Ioo_real zero_lt_one).symm.le.trans hc.le_aleph0)
  simp only [Set.mem_union, not_or] at hn
  refine ⟨t, ht, fun q hq => ⟨fun h => hn.1 ?_, fun q' hq' hne h => hn.2 ?_⟩⟩
  · exact Set.mem_biUnion (show q ∈ (W : Set (ℝ × ℝ)) from hq) ⟨ht, by linarith⟩
  · refine Set.mem_biUnion (x := (q, q')) ⟨hq, hq', hne⟩ ⟨ht, ?_⟩
    unfold Coll at h
    simp only at h ⊢; linarith

/-- **The places of the two robots inside**: near `(2/5, -3/10)` and `(-3/10, -2/5)`, at the distance `1 / 2`
from the middle. -/
structure Spot (A B : P) : Prop where
  ax : 2 / 5 < A 0 ∧ A 0 < 41 / 100
  ay : -(3 / 10) < A 1 ∧ A 1 < -(28 / 100)
  ac : A 0 ^ 2 + A 1 ^ 2 = 1 / 4
  bx : -(3 / 10) < B 0 ∧ B 0 < -(29 / 100)
  yb : -(41 / 100) < B 1 ∧ B 1 < -(2 / 5)
  bc : B 0 ^ 2 + B 1 ^ 2 = 1 / 4

/-- An arc of the semicircle of radius `1 / 2`. -/
def arcAt (x t : ℝ) : P := lower !₂[-(1 / 2), 0] !₂[1 / 2, 0] (x + t * (1 / 100))

theorem arcAt_facts {x t : ℝ} (h : (x + t * (1 / 100)) ^ 2 ≤ 1 / 4) :
    arcAt x t 0 = x + t * (1 / 100) ∧ arcAt x t 0 ^ 2 + arcAt x t 1 ^ 2 = 1 / 4 ∧ arcAt x t 1 ≤ 0 := by
  have hm : midX (!₂[-(1 / 2), 0] : P) !₂[1 / 2, 0] = 0 := by simp [midX]
  have hr : radius (!₂[-(1 / 2), 0] : P) !₂[1 / 2, 0] = 1 / 2 := by simp [radius]; norm_num
  have e0 : arcAt x t 0 = x + t * (1 / 100) := by simp [arcAt, lower]
  have e1 : arcAt x t 1 = -√(1 / 4 - (x + t * (1 / 100)) ^ 2) := by
    unfold arcAt lower
    rw [hm, hr]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero, zero_sub]
    norm_num
  refine ⟨e0, ?_, ?_⟩
  · rw [e0, e1, neg_sq, Real.sq_sqrt (by linarith)]; ring
  · rw [e1]; exact neg_nonpos.2 (Real.sqrt_nonneg _)

theorem bent_arcAt {x : ℝ} (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (x + t * (1 / 100)) ^ 2 ≤ 1 / 4) :
    Bent (arcAt x) := by
  refine bent_lower (by norm_num) fun t ht => ?_
  have hm : midX (!₂[-(1 / 2), 0] : P) !₂[1 / 2, 0] = 0 := by simp [midX]
  have hr : radius (!₂[-(1 / 2), 0] : P) !₂[1 / 2, 0] = 1 / 2 := by simp [radius]; norm_num
  rw [hm, hr]
  have := h t ht
  linarith

theorem exists_spot (W : Finset (ℝ × ℝ)) : ∃ A B, Spot A B ∧ Apart W (A 0, A 1) (B 0, B 1) := by
  have k1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ((2 / 5 : ℝ) + t * (1 / 100)) ^ 2 ≤ 1 / 4 := fun t ht => by
    nlinarith [ht.1, ht.2]
  have k2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (-(3 / 10 : ℝ) + t * (1 / 100)) ^ 2 ≤ 1 / 4 := fun t ht => by
    nlinarith [ht.1, ht.2]
  obtain ⟨t, ht, h1⟩ := exists_off (bent_arcAt k1) W
  obtain ⟨a0, a1, a2⟩ := arcAt_facts (k1 t ht)
  set A := arcAt (2 / 5) t
  obtain ⟨u, hu, h2⟩ := exists_off (bent_arcAt k2) (insert (A 0, A 1) W)
  obtain ⟨b0, b1, b2⟩ := arcAt_facts (k2 u hu)
  set B := arcAt (-(3 / 10)) u
  have ax : 2 / 5 < A 0 ∧ A 0 < 41 / 100 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have bx : -(3 / 10) < B 0 ∧ B 0 < -(29 / 100) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine ⟨A, B, ⟨ax, ⟨by nlinarith, by nlinarith⟩, a1, bx, ⟨by nlinarith, by nlinarith⟩, b1⟩, ?_⟩
  have hA := h2 _ (Finset.mem_insert_self _ _)
  have sw : ∀ p q r : ℝ × ℝ, Coll p q r → Coll q p r := fun p q r h => by
    unfold Coll at h ⊢; linarith
  have sw' : ∀ p q r : ℝ × ℝ, Coll p q r → Coll p r q := fun p q r h => by
    unfold Coll at h ⊢; linarith
  rintro z (rfl | rfl) q hq hqz
  · rcases Finset.mem_insert.1 hq with rfl | hq
    · exact absurd rfl hqz
    rcases Finset.mem_insert.1 hq with rfl | hq
    · refine ⟨fun h => hA.1 h.symm, fun q' hq' h3 h4 h5 => ?_⟩
      rcases Finset.mem_insert.1 hq' with rfl | hq'
      · exact h3 rfl
      rcases Finset.mem_insert.1 hq' with rfl | hq'
      · exact h4 rfl
      · exact hA.2 q' (Finset.mem_insert_of_mem hq') h3.symm (sw _ _ _ h5)
    · refine ⟨(h1 q hq).1, fun q' hq' h3 h4 h5 => ?_⟩
      rcases Finset.mem_insert.1 hq' with rfl | hq'
      · exact h3 rfl
      rcases Finset.mem_insert.1 hq' with rfl | hq'
      · exact hA.2 q (Finset.mem_insert_of_mem hq) hqz.symm (sw _ _ _ (sw' _ _ _ h5))
      · exact (h1 q hq).2 q' hq' h4 h5
  · have red : ∀ q, q ∈ insert (A 0, A 1) (insert (B 0, B 1) W) → q ≠ (B 0, B 1) →
        q ∈ insert (A 0, A 1) W := fun q hq h => by
      simp only [Finset.mem_insert] at hq ⊢; tauto
    exact ⟨(h2 q (red q hq hqz)).1, fun q' hq' h3 h4 => (h2 q (red q hq hqz)).2 q' (red q' hq' h3) h4⟩

/-- The special places of a view of four robots and two colours. -/
def spec4 : Finset (ℝ × ℝ) := (threeView (0, -1) (0, -1)).special

/-- They and their mirror images. -/
def spec4m : Finset (ℝ × ℝ) := spec4 ∪ spec4.image (refl (-1))

theorem refl_refl' {s : ℝ} (hs : s = 1 ∨ s = -1) (z : ℝ × ℝ) : refl s (refl s z) = z := by
  rcases hs with rfl | rfl <;> simp [InnerPoint.refl]

theorem coll_refl {s : ℝ} (z q q' : ℝ × ℝ) (h : Coll z q q') :
    Coll (refl s z) (refl s q) (refl s q') := by
  unfold Coll InnerPoint.refl at *; simp only; linear_combination s * h

/-- **The view of the upper robot inside is in general position**, for both signs. -/
theorem three_general {a b : ℝ × ℝ} (h : Apart spec4m a b) (hb : b.2 < 0) {s : ℝ}
    (hs : s = 1 ∨ s = -1) : (threeView (refl s a) (refl s b)).GeneralPos := by
  have hsp : (threeView (refl s a) (refl s b)).special = spec4 :=
    special_congr ((three_n (show (refl s b).2 < 0 from hb)).trans (three_n (by norm_num)).symm)
      (three_k.trans three_k.symm)
  have hL : endL ∈ spec4 := by unfold spec4 View.special; simp
  have hR : endR ∈ spec4 := by unfold spec4 View.special; simp
  have mir : ∀ q ∈ spec4, refl s q ∈ spec4m := fun q hq => by
    unfold spec4m
    rcases hs with rfl | rfl
    · exact Finset.mem_union_left _ (by simpa [InnerPoint.refl] using hq)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)
  have back : ∀ q ∈ insert (threeView (refl s a) (refl s b)).me
      ((threeView (refl s a) (refl s b)).seen.image Prod.fst) ∪ (threeView (refl s a) (refl s b)).special,
      refl s q ∈ insert a (insert b spec4m) := fun q hq => by
    rw [hsp] at hq
    simp only [threeView, Finset.image_insert, Finset.image_singleton, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with (rfl | rfl | rfl | rfl) | hq
    · rw [refl_refl' hs]; simp
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mir _ hL))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mir _ hR))
    · rw [refl_refl' hs]; simp
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mir _ hq))
  have inj : ∀ q q' : ℝ × ℝ, q ≠ q' → refl s q ≠ refl s q' := fun q q' h e => h (by
    rw [← refl_refl' hs q, e, refl_refl' hs])
  intro z hz hzC q hq hqz
  have hz' : refl s z = a ∨ refl s z = b := by
    simp only [threeView, Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
      Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact Or.inl (refl_refl' hs a)
    · exact absurd (by norm_num [OnC, endL]) hzC
    · exact absurd (by norm_num [OnC, endR]) hzC
    · exact Or.inr (refl_refl' hs b)
  obtain ⟨h1, h2⟩ := h _ hz' _ (back q hq) (inj _ _ hqz)
  refine ⟨fun e => h1 (by simp only [InnerPoint.refl]; rw [e]), fun q' hq' h3 h4 h5 => ?_⟩
  exact h2 _ (back q' hq') (inj _ _ h3) (inj _ _ h4) (coll_refl _ _ _ h5)

/-! ## The start -/

/-- **The start**: the ends `0` and `1`, the robots `2` at `A` and `3` at `B` inside, and robot `4` outside of the
disc, behind robot `3` as seen from robot `2`. -/
def dead (A B : P) : Config 5 :=
  ![!₂[-1, 0], !₂[1, 0], A, B, !₂[B 0 + 9 / 10 * (B 0 - A 0), B 1 + 9 / 10 * (B 1 - A 1)]]

/-- The colours: `0` for the ends, `1` for the three others. -/
def deadCol : Fin 5 → Fin 2 := ![0, 0, 1, 1, 1]

section Dead

variable {A B : P}

theorem d00 : dead A B 0 0 = -1 := by simp [dead]
theorem d01 : dead A B 0 1 = 0 := by simp [dead]
theorem d10 : dead A B 1 0 = 1 := by simp [dead]
theorem d11 : dead A B 1 1 = 0 := by simp [dead]
theorem d2 : dead A B 2 = A := rfl
theorem d3 : dead A B 3 = B := rfl
theorem d40 : dead A B 4 0 = B 0 + 9 / 10 * (B 0 - A 0) := by simp [dead]
theorem d41 : dead A B 4 1 = B 1 + 9 / 10 * (B 1 - A 1) := by simp [dead]

theorem u_facts (H : Spot A B) : (-(94 / 100) < dead A B 4 0 ∧ dead A B 4 0 < -(91 / 100)) ∧
    -(53 / 100) < dead A B 4 1 ∧ dead A B 4 1 < -(48 / 100) := by
  rw [d40, d41]
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, -, ⟨b1, b2⟩, ⟨b3, b4⟩, -⟩ := H
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem five (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by revert i; decide

/-- Every robot but the ends is below them and strictly between their columns. -/
theorem dead_low (H : Spot A B) {i : Fin 5} (h0 : i ≠ 0) (h1 : i ≠ 1) :
    (-1 < dead A B i 0 ∧ dead A B i 0 < 1) ∧ dead A B i 1 < 0 := by
  obtain ⟨⟨u1, u2⟩, u3, u4⟩ := u_facts H
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, -, ⟨b1, b2⟩, ⟨b3, b4⟩, -⟩ := H
  rcases five i with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h0
  · exact absurd rfl h1
  · rw [d2]; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rw [d3]; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- The three robots below the ends are off the circle. -/
theorem dead_off (H : Spot A B) {i : Fin 5} (h0 : i ≠ 0) (h1 : i ≠ 1) :
    dead A B i 0 ^ 2 + dead A B i 1 ^ 2 ≠ 1 := by
  obtain ⟨⟨u1, u2⟩, u3, u4⟩ := u_facts H
  rcases five i with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h0
  · exact absurd rfl h1
  · rw [d2, H.ac]; norm_num
  · rw [d3, H.bc]; norm_num
  · nlinarith

/-- Robot `4` is outside of the disc. -/
theorem dead_out (H : Spot A B) : 1 < dead A B 4 0 ^ 2 + dead A B 4 1 ^ 2 := by
  obtain ⟨⟨u1, u2⟩, u3, u4⟩ := u_facts H
  nlinarith

theorem dead_injective (H : Spot A B) : Function.Injective (dead A B) := by
  obtain ⟨⟨u1, u2⟩, u3, u4⟩ := u_facts H
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, -, ⟨b1, b2⟩, ⟨b3, b4⟩, -⟩ := H
  intro i j h
  have h0 := congrArg (fun q : P => q 0) h
  simp only at h0
  rcases five i with rfl | rfl | rfl | rfl | rfl <;> rcases five j with rfl | rfl | rfl | rfl | rfl <;>
    first
      | rfl
      | (exfalso; simp only [d00, d10, d2, d3] at h0; linarith)

/-! ### Who sees whom -/

/-- Robot `i` sees robot `j` if every other robot is out of the range of the two in one coordinate, or off
their line. -/
theorem sees_of_out {p : Config 5} {i j : Fin 5} (h : ∀ l, l ≠ i → l ≠ j →
    (p l 0 < p i 0 ∧ p l 0 ≤ p j 0) ∨ (p i 0 < p l 0 ∧ p j 0 ≤ p l 0) ∨
      (p l 1 < p i 1 ∧ p l 1 ≤ p j 1) ∨ (p i 1 < p l 1 ∧ p j 1 ≤ p l 1) ∨
        (p l 1 - p i 1) * (p j 0 - p i 0) ≠ (p l 0 - p i 0) * (p j 1 - p i 1)) : SeesOpaque p i j := by
  refine Distinct.sees_of fun l h1 h2 t t0 t1 e0 e1 => ?_
  rcases h l h1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | h3
  · nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 h3), mul_nonneg t0.le (sub_nonneg.2 h4)]
  · nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 h3), mul_nonneg t0.le (sub_nonneg.2 h4)]
  · nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 h3), mul_nonneg t0.le (sub_nonneg.2 h4)]
  · nlinarith [mul_pos (sub_pos.2 t1) (sub_pos.2 h3), mul_nonneg t0.le (sub_nonneg.2 h4)]
  · exact h3 (by rw [← e0, ← e1]; ring)

theorem sees_flat (H : Spot A B) : SeesOpaque (dead A B) 0 1 ∧ SeesOpaque (dead A B) 2 0 ∧
    SeesOpaque (dead A B) 2 1 ∧ SeesOpaque (dead A B) 2 3 ∧ SeesOpaque (dead A B) 3 0 ∧
      SeesOpaque (dead A B) 3 4 ∧ SeesOpaque (dead A B) 4 0 := by
  obtain ⟨⟨u1, u2⟩, u3, u4⟩ := u_facts H
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, -, ⟨b1, b2⟩, ⟨b3, b4⟩, -⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine sees_of_out fun l h1 h2 => ?_ <;>
    rcases five l with rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | (simp only [d00, d01, d10, d11, d2, d3]
         first
           | exact Or.inl ⟨by linarith, by linarith⟩
           | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
           | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩)))

/-- The robots `3` and `4` see the right end past the robots inside. -/
theorem sees_right (H : Spot A B) : SeesOpaque (dead A B) 3 1 ∧ SeesOpaque (dead A B) 4 1 := by
  obtain ⟨⟨u1, u2⟩, u3, u4⟩ := u_facts H
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, -, ⟨b1, b2⟩, ⟨b3, b4⟩, -⟩ := H
  constructor <;> refine sees_of_out fun l h1 h2 => ?_ <;>
    rcases five l with rfl | rfl | rfl | rfl | rfl
  · rw [d00, d10, d3]; exact Or.inl ⟨by linarith, by linarith⟩
  · exact absurd rfl h2
  · refine Or.inr (Or.inr (Or.inr (Or.inr (ne_of_lt ?_))))
    rw [d10, d11, d2, d3]
    have k1 : 0 < 13 / 100 - (A 1 - B 1) := by linarith
    have k2 : 0 < 1 - B 0 := by linarith
    have k3 : 0 < A 0 - B 0 - 69 / 100 := by linarith
    have k4 : 0 < -B 1 := by linarith
    nlinarith [mul_pos k1 k2, mul_pos k3 k4]
  · exact absurd rfl h1
  · rw [d10, d3]; exact Or.inl ⟨by linarith, by linarith⟩
  · rw [d00, d10]; exact Or.inl ⟨by linarith, by linarith⟩
  · exact absurd rfl h2
  · refine Or.inr (Or.inr (Or.inr (Or.inr (ne_of_lt ?_))))
    rw [d10, d11, d2]
    nlinarith [mul_pos (sub_pos.2 a1) (sub_pos.2 u3), mul_pos (sub_pos.2 a4) (sub_pos.2 u2)]
  · refine Or.inr (Or.inr (Or.inr (Or.inr (ne_of_lt ?_))))
    rw [d10, d11, d3]
    nlinarith [mul_pos (sub_pos.2 b1) (sub_pos.2 u3), mul_pos (sub_pos.2 b4) (sub_pos.2 u2)]
  · exact absurd rfl h1

theorem sees_back {p : Config 5} {i j : Fin 5} (h : SeesOpaque p i j) : SeesOpaque p j i :=
  fun l h1 h2 h3 => h l h2 h1 (openSegment_symm ℝ (p j) (p i) ▸ h3)

/-- Robot `3` hides robot `4` from robot `2`. -/
theorem hidden : ¬ SeesOpaque (dead A B) 2 4 := by
  intro h
  refine h 3 (by decide) (by decide) ⟨9 / 19, 10 / 19, by norm_num, by norm_num, by norm_num, ?_⟩
  refine P_ext ?_ ?_
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, d2, d3, d40]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, d2, d3, d41]; ring

/-! ### What a robot sees, and the ends -/

/-- The left end of the diameter, in the frame of either sign. -/
def L0 : P := !₂[-1, 0]
/-- The right end. -/
def R0 : P := !₂[1, 0]

theorem l00 : L0 0 = -1 := by simp [L0]
theorem l01 : L0 1 = 0 := by simp [L0]
theorem r00 : R0 0 = 1 := by simp [R0]
theorem r01 : R0 1 = 0 := by simp [R0]
theorem mid_LR : midX L0 R0 = 0 := by unfold midX; rw [l00, r00]; norm_num
theorem rad_LR : radius L0 R0 = 1 := by unfold radius; rw [l00, r00]; norm_num
theorem unit_LR (q : P) : Program.unit L0 R0 q = (q 0, q 1) := by
  unfold Program.unit; rw [mid_LR, rad_LR, l01]; simp

theorem onCirc_LR (q : P) : OnCirc L0 R0 q ↔ q 0 ^ 2 + q 1 ^ 2 = 1 := by
  unfold OnCirc; rw [mid_LR, rad_LR, l01]; norm_num
theorem inDisc_LR (q : P) : InDisc L0 R0 q ↔ q 0 ^ 2 + q 1 ^ 2 ≤ 1 := by
  unfold InDisc; rw [mid_LR, rad_LR, l01]; norm_num

/-- The places in sight of robot `i` in its own frame. -/
def sight (s : ℝ) (A B : P) (i : Fin 5) : Finset P := (seenBy deadCol s (dead A B) i).image Prod.fst

theorem mem_sight {s : ℝ} {i : Fin 5} {x : P} : x ∈ sight s A B i ↔
    ∃ j, j ≠ i ∧ SeesOpaque (dead A B) i j ∧ Program.flip s (dead A B j) = x := by
  simp only [sight, seenBy, globalView, Finset.image_image, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Function.comp, and_assoc]

theorem flip_ends {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (s = 1 ∧ Program.flip s (dead A B 0) = L0 ∧ Program.flip s (dead A B 1) = R0) ∨
      (s = -1 ∧ Program.flip s (dead A B 1) = L0 ∧ Program.flip s (dead A B 0) = R0) := by
  rcases hs with rfl | rfl
  · refine Or.inl ⟨rfl, P_ext ?_ ?_, P_ext ?_ ?_⟩ <;>
      simp only [flip_fst, flip_snd, d00, d01, d10, d11, l00, l01, r00, r01] <;> norm_num
  · refine Or.inr ⟨rfl, P_ext ?_ ?_, P_ext ?_ ?_⟩ <;>
      simp only [flip_fst, flip_snd, d00, d01, d10, d11, l00, l01, r00, r01] <;> norm_num

/-- A robot between the ends in a frame of either sign. -/
theorem flip_low (H : Spot A B) {s : ℝ} (hs : s = 1 ∨ s = -1) {j : Fin 5} (h0 : j ≠ 0) (h1 : j ≠ 1) :
    (-1 < Program.flip s (dead A B j) 0 ∧ Program.flip s (dead A B j) 0 < 1) ∧
      Program.flip s (dead A B j) 1 < 0 := by
  obtain ⟨⟨h2, h3⟩, h4⟩ := dead_low H h0 h1
  rw [flip_fst, flip_snd]
  rcases hs with rfl | rfl <;> exact ⟨⟨by linarith, by linarith⟩, h4⟩

theorem flip_norm {s : ℝ} (hs : s = 1 ∨ s = -1) (q : P) :
    Program.flip s q 0 ^ 2 + Program.flip s q 1 ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  rw [flip_fst, flip_snd]; rcases hs with rfl | rfl <;> ring

theorem flip_ne (H : Spot A B) {s : ℝ} (hs : s = 1 ∨ s = -1) {j : Fin 5} (h0 : j ≠ 0) (h1 : j ≠ 1) :
    Program.flip s (dead A B j) ≠ L0 ∧ Program.flip s (dead A B j) ≠ R0 := by
  have h := (flip_low H hs h0 h1).2
  constructor <;> intro e <;> rw [e] at h
  · rw [l01] at h; exact lt_irrefl _ h
  · rw [r01] at h; exact lt_irrefl _ h

/-- What is in sight: the ends, and robots between their columns and below them. -/
theorem sight_cases (H : Spot A B) {s : ℝ} (hs : s = 1 ∨ s = -1) {i : Fin 5} {x : P}
    (h : x ∈ sight s A B i) : x = L0 ∨ x = R0 ∨ ((-1 < x 0 ∧ x 0 < 1) ∧ x 1 < 0) := by
  obtain ⟨j, -, -, rfl⟩ := mem_sight.1 h
  by_cases h0 : j = 0
  · subst h0; rcases flip_ends (A := A) (B := B) hs with ⟨-, h1, -⟩ | ⟨-, -, h1⟩ <;> rw [h1] <;> simp
  by_cases h1 : j = 1
  · subst h1; rcases flip_ends (A := A) (B := B) hs with ⟨-, -, h1⟩ | ⟨-, h1, -⟩ <;> rw [h1] <;> simp
  · exact Or.inr (Or.inr (flip_low H hs h0 h1))

theorem left_sight (H : Spot A B) {s : ℝ} (hs : s = 1 ∨ s = -1) {i : Fin 5} (h : L0 ∈ sight s A B i) :
    leftEnd (sight s A B i) = L0 := by
  refine InnerPoint.leftEnd_eq h fun q hq hne => ?_
  rcases sight_cases H hs hq with rfl | rfl | h1
  · exact absurd rfl hne
  · rw [l00, r00]; norm_num
  · rw [l00]; exact h1.1.1

theorem right_sight (H : Spot A B) {s : ℝ} (hs : s = 1 ∨ s = -1) {i : Fin 5} (h : R0 ∈ sight s A B i) :
    rightEnd (sight s A B i) = R0 := by
  refine InnerPoint.rightEnd_eq h fun q hq hne => ?_
  rcases sight_cases H hs hq with rfl | rfl | h1
  · rw [l00, r00]; norm_num
  · exact absurd rfl hne
  · rw [r00]; exact h1.1.2

/-- A robot that sees both ends has them in sight as `L0` and `R0`. -/
theorem ends_sight {s : ℝ} (hs : s = 1 ∨ s = -1) {i : Fin 5} (h0 : 0 ≠ i) (h1 : 1 ≠ i)
    (e0 : SeesOpaque (dead A B) i 0) (e1 : SeesOpaque (dead A B) i 1) :
    L0 ∈ sight s A B i ∧ R0 ∈ sight s A B i := by
  rcases flip_ends (A := A) (B := B) hs with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩
  · exact ⟨mem_sight.2 ⟨0, h0, e0, h2⟩, mem_sight.2 ⟨1, h1, e1, h3⟩⟩
  · exact ⟨mem_sight.2 ⟨1, h1, e1, h2⟩, mem_sight.2 ⟨0, h0, e0, h3⟩⟩

/-! ### Nobody moves -/

/-- **The ends stay**: robot `3` is not on the semicircle. -/
theorem end_stays (H : Spot A B) {s : ℝ} (hs : s = 1 ∨ s = -1) {i : Fin 5} (hi : i = 0 ∨ i = 1) :
    destOf revisedTwo deadCol s (dead A B) i = dead A B i := by
  have hE : Ends (dead A B) 0 1 := ⟨by rw [d00, d10]; norm_num, fun j h0 h1 => by
    rw [d00, d10]; exact (dead_low H h0 h1).1⟩
  have h3 : SeesOpaque (dead A B) i 3 := by
    rcases hi with rfl | rfl
    · exact sees_back (sees_flat H).2.2.2.2.1
    · exact sees_back (sees_right H).1
  have m3 : Program.flip s (dead A B 3) ∈ sight s A B i :=
    mem_sight.2 ⟨3, by rcases hi with rfl | rfl <;> decide, h3, rfl⟩
  have no : ∀ (z : P) (V : Finset (P × Fin 2)) (d : ℝ), ¬ Leaves L0 R0 z V (sight s A B i) d := by
    intro z V d h
    have hn := flip_ne H hs (j := 3) (by decide) (by decide)
    have h1 := (onCirc_LR _).1 (h.2.1 _ m3 hn.1 hn.2).2
    rw [flip_norm hs] at h1
    exact dead_off H (by decide) (by decide) h1
  have s01 := (sees_flat H).1
  have e := flip_ends (A := A) (B := B) hs
  rcases level_end_stays deadCol hE (by rw [d01, d11]) hs hi with h | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · exact h
  · exfalso
    have hz : Program.flip s (dead A B i) = L0 ∧ R0 ∈ sight s A B i := by
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases e with ⟨-, e1, e2⟩ | ⟨e0, -, -⟩
        · exact ⟨e1, mem_sight.2 ⟨1, by decide, s01, e2⟩⟩
        · norm_num at e0
      · rcases e with ⟨e0, -, -⟩ | ⟨-, e1, e2⟩
        · norm_num at e0
        · exact ⟨e1, mem_sight.2 ⟨0, by decide, sees_back s01, e2⟩⟩
    have h2' : Leaves (Program.flip s (dead A B i)) (rightEnd (sight s A B i)) _ _ (sight s A B i) _ := h2
    rw [right_sight H hs hz.2, hz.1] at h2'
    exact no _ _ _ h2'
  · exfalso
    have hz : Program.flip s (dead A B i) = R0 ∧ L0 ∈ sight s A B i := by
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases e with ⟨-, e1, e2⟩ | ⟨e0, -, -⟩
        · exact ⟨e2, mem_sight.2 ⟨0, by decide, sees_back s01, e1⟩⟩
        · norm_num at e0
      · rcases e with ⟨e0, -, -⟩ | ⟨-, e1, e2⟩
        · norm_num at e0
        · exact ⟨e2, mem_sight.2 ⟨1, by decide, s01, e1⟩⟩
    have h2' : Leaves (leftEnd (sight s A B i)) (Program.flip s (dead A B i)) _ _ (sight s A B i) _ := h2
    rw [left_sight H hs hz.2, hz.1] at h2'
    exact no _ _ _ h2'

/-- **A robot below the ends that sees both performs `looseRule`.** -/
theorem dest_loose (H : Spot A B) {s : ℝ} (hs : s = 1 ∨ s = -1) {i : Fin 5} (h0 : i ≠ 0) (h1 : i ≠ 1)
    (e0 : SeesOpaque (dead A B) i 0) (e1 : SeesOpaque (dead A B) i 1)
    (h : looseRule L0 R0 (Program.flip s (dead A B i)) (seenBy deadCol s (dead A B) i) (sight s A B i) =
      Program.flip s (dead A B i)) :
    destOf revisedTwo deadCol s (dead A B) i = dead A B i := by
  obtain ⟨mL, mR⟩ := ends_sight hs h0.symm h1.symm e0 e1
  obtain ⟨⟨z1, z2⟩, z3⟩ := flip_low H hs h0 h1
  have hC : ¬ OnCirc L0 R0 (Program.flip s (dead A B i)) := fun h => by
    rw [onCirc_LR, flip_norm hs] at h; exact dead_off H h0 h1 h
  have hT : ¬ (LeftTerm (Program.flip s (dead A B i)) (sight s A B i) ∨
      RightTerm (Program.flip s (dead A B i)) (sight s A B i)) := by
    rintro (h | h)
    · rcases h _ mL with h | ⟨h, -⟩ <;> rw [l00] at h <;> linarith
    · rcases h _ mR with h | ⟨h, -⟩ <;> rw [r00] at h <;> linarith
  have hr : rule2 (Program.flip s (dead A B i)) (seenBy deadCol s (dead A B) i) =
      Program.flip s (dead A B i) := by
    refine Eq.trans ?_ h
    show (if LeftTerm _ (sight s A B i) ∨ RightTerm _ (sight s A B i) then _ else
      midRule (leftEnd (sight s A B i)) (rightEnd (sight s A B i)) _ _ (sight s A B i)) = _
    rw [ite_eq_right hT, left_sight H hs mL, right_sight H hs mR]
    unfold midRule
    rw [ite_eq_right (not_not.2 ⟨by rw [l01, r01], by rw [l00, r00]; norm_num⟩),
      ite_eq_right (by rw [l01]; exact z3.ne), ite_eq_right (by rw [l01]; exact not_lt.2 z3.le),
      ite_eq_right hC]
  show Program.flip s (rule2 _ (seenBy deadCol s (dead A B) i)) = _
  rw [hr]; exact flip_flip hs _

/-- Every robot in sight between the ends is loose. -/
theorem loose_sight (H : Spot A B) {s : ℝ} (hs : s = 1 ∨ s = -1) {i j : Fin 5} (h0 : j ≠ 0) (h1 : j ≠ 1)
    (hj : j ≠ i) (h : SeesOpaque (dead A B) i j) :
    Loose L0 R0 (sight s A B i) (Program.flip s (dead A B j)) := by
  have hn := flip_ne H hs h0 h1
  refine ⟨mem_sight.2 ⟨j, hj, h, rfl⟩, hn.1, hn.2, by rw [l01]; exact (flip_low H hs h0 h1).2, fun h => ?_⟩
  rw [onCirc_LR, flip_norm hs] at h; exact dead_off H h0 h1 h

/-- **Robot `3` waits** for robot `2`, which is higher: it sees robot `4` outside of the disc. -/
theorem three_stays (H : Spot A B) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    destOf revisedTwo deadCol s (dead A B) 3 = dead A B 3 := by
  obtain ⟨-, -, -, s23, s30, s34, -⟩ := sees_flat H
  refine dest_loose H hs (by decide) (by decide) s30 (sees_right H).1 ?_
  have hN : ¬ Clean L0 R0 (sight s A B 3) := fun h => by
    have h4 := h.2 _ (loose_sight H hs (j := 4) (by decide) (by decide) (by decide) s34)
    rw [inDisc_LR, flip_norm hs] at h4
    linarith [dead_out H]
  have hy : Program.flip s (dead A B 3) 1 < Program.flip s (dead A B 2) 1 := by
    rw [flip_snd, flip_snd, d2, d3]
    linarith [H.ay.1, H.yb.2]
  unfold looseRule
  rw [ite_eq_right fun h => hN h.1, ite_eq_left ⟨_, loose_sight H hs (j := 2) (by decide) (by decide)
    (by decide) (sees_back s23), hy, fun h => hN h.1⟩]

/-- **Robot `4` waits** for robot `3`, which is higher. -/
theorem four_stays (H : Spot A B) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    destOf revisedTwo deadCol s (dead A B) 4 = dead A B 4 := by
  obtain ⟨-, -, -, -, -, s34, s40⟩ := sees_flat H
  refine dest_loose H hs (by decide) (by decide) s40 (sees_right H).2 ?_
  have hN : ¬ InDisc L0 R0 (Program.flip s (dead A B 4)) := fun h4 => by
    rw [inDisc_LR, flip_norm hs] at h4
    linarith [dead_out H]
  have hy : Program.flip s (dead A B 4) 1 < Program.flip s (dead A B 3) 1 := by
    rw [flip_snd, flip_snd, d3]
    linarith [H.yb.1, (u_facts H).2.2]
  unfold looseRule
  rw [ite_eq_right fun h => hN h.2.1, ite_eq_left ⟨_, loose_sight H hs (j := 3) (by decide) (by decide)
    (by decide) (sees_back s34), hy, fun h => hN h.2.1⟩]

/-- **The view of robot `2`**: the ends and robot `3`; robot `4` is hidden. -/
theorem two_view (H : Spot A B) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    viewAt L0 R0 (Program.flip s (dead A B 2)) (seenBy deadCol s (dead A B) 2) =
      threeView (refl s (A 0, A 1)) (refl s (B 0, B 1)) := by
  obtain ⟨-, s20, s21, s23, -⟩ := sees_flat H
  have hV : (Finset.univ.filter fun j => j ≠ 2 ∧ SeesOpaque (dead A B) 2 j) = ({0, 1, 3} : Finset (Fin 5)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rcases five j with rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact absurd rfl h1
      · simp
      · exact absurd h2 hidden
    · rintro (rfl | rfl | rfl)
      · exact ⟨by decide, s20⟩
      · exact ⟨by decide, s21⟩
      · exact ⟨by decide, s23⟩
  have u0 : ∀ q : P, Program.unit L0 R0 (Program.flip s q) = refl s (q 0, q 1) := fun q => by
    rw [unit_LR, flip_fst, flip_snd]; rfl
  unfold viewAt seenBy globalView threeView
  rw [hV]
  simp only [Finset.image_insert, Finset.image_singleton, u0]
  rw [d00, d01, d10, d11]
  have c : deadCol 0 = 0 ∧ deadCol 1 = 0 ∧ deadCol 3 = 1 := by decide
  rw [c.1, c.2.1, c.2.2, d2, d3]
  rcases hs with rfl | rfl
  · simp [InnerPoint.refl, endL, endR]
  · simp only [InnerPoint.refl, endL, endR]
    norm_num
    rw [Finset.insert_comm]

/-- **Robot `2` waits**: it takes the state for a legal one. -/
theorem two_stays (H : Spot A B) (hA : Apart spec4m (A 0, A 1) (B 0, B 1)) {s : ℝ}
    (hs : s = 1 ∨ s = -1) : destOf revisedTwo deadCol s (dead A B) 2 = dead A B 2 := by
  obtain ⟨-, s20, s21, -⟩ := sees_flat H
  refine dest_loose H hs (by decide) (by decide) s20 s21 ?_
  have hb : B 1 < 0 := by linarith [H.yb.2]
  have sq : ∀ q : P, (refl s (q 0, q 1)).1 ^ 2 + (refl s (q 0, q 1)).2 ^ 2 = q 0 ^ 2 + q 1 ^ 2 := fun q => by
    rcases hs with rfl | rfl <;> simp [InnerPoint.refl]
  have hL : (viewAt L0 R0 (Program.flip s (dead A B 2)) (seenBy deadCol s (dead A B) 2)).Legit := by
    rw [two_view H hs]
    exact three_legit hb ((sq A).trans H.ac) ((sq B).trans H.bc) (three_general hA hb hs)
  have hk : 1 < (viewAt L0 R0 (Program.flip s (dead A B 2)) (seenBy deadCol s (dead A B) 2)).k := by
    rw [two_view H hs, three_k]; norm_num
  unfold looseRule
  refine ite_eq_left ⟨⟨fun q hq => ?_, fun q hq => ?_⟩, ?_, hk, hL⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hq
    rcases sight_cases H hs h1 with h | h | ⟨-, h⟩
    · exact h2 h
    · exact h3 h
    · rw [l01] at h4; linarith
  · obtain ⟨h1, h2, h3, h4, -⟩ := hq
    obtain ⟨j, hj, hs2, rfl⟩ := mem_sight.1 h1
    rw [inDisc_LR, flip_norm hs]
    rcases five j with rfl | rfl | rfl | rfl | rfl
    · rw [flip_snd, d01, l01] at h4; exact absurd h4 (lt_irrefl _)
    · rw [flip_snd, d11, l01] at h4; exact absurd h4 (lt_irrefl _)
    · exact absurd rfl hj
    · rw [d3, H.bc]; norm_num
    · exact absurd hs2 hidden
  · rw [inDisc_LR, flip_norm hs, d2, H.ac]; norm_num

/-- **Nobody ever moves**, whoever is active and whatever the signs of the frames are. -/
theorem dead_step (H : Spot A B) (hA : Apart spec4m (A 0, A 1) (B 0, B 1)) (σ : Set (Fin 5))
    {s : Fin 5 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) : revStep2 5 2 deadCol σ s (dead A B) = dead A B := by
  funext i
  show stepOf revisedTwo deadCol σ s (dead A B) i = dead A B i
  by_cases hi : i ∈ σ
  · rw [stepOf, ite_eq_left hi]
    rcases five i with rfl | rfl | rfl | rfl | rfl
    · exact end_stays H (hs _) (Or.inl rfl)
    · exact end_stays H (hs _) (Or.inr rfl)
    · exact two_stays H hA (hs _)
    · exact three_stays H (hs _)
    · exact four_stays H (hs _)
  · rw [stepOf, ite_eq_right hi]

/-! ### The start satisfies the hypotheses, and not the goal -/

theorem dead_level (H : Spot A B) : Level (dead A B) :=
  ⟨0, 1, ⟨by rw [d00, d10]; norm_num, fun j h0 h1 => by rw [d00, d10]; exact (dead_low H h0 h1).1⟩,
    by rw [d01, d11]⟩

theorem dead_twice : Twice deadCol := by unfold Twice; decide

/-- The flag holds too: the ends have one colour, and nobody is on a heir place, since the robots `2`, `3`, `4`
are off the circle. -/
theorem dead_flag (H : Spot A B) : SameExt2 deadCol (dead A B) := by
  refine ⟨⟨0, 1, by rw [d00, d10]; norm_num, rfl, fun j h0 h1 => by
    rw [d00, d10]; exact (dead_low H h0 h1).1⟩, ?_⟩
  intro a b hE _ e e' he hl k _ _ _ i h1 h2 s hs h
  have top : ∀ j, dead A B j 1 = 0 → j = 0 ∨ j = 1 := fun j hj => by
    by_contra hc; push Not at hc
    exact (dead_low H hc.1 hc.2).2.ne hj
  have x0 : ∀ j, j ≠ 0 → dead A B 0 0 < dead A B j 0 := fun j hj => by
    by_cases h1 : j = 1
    · rw [h1, d00, d10]; norm_num
    · rw [d00]; exact (dead_low H hj h1).1.1
  have x1 : ∀ j, j ≠ 1 → dead A B j 0 < dead A B 1 0 := fun j hj => by
    by_cases h0 : j = 0
    · rw [h0, d00, d10]; norm_num
    · rw [d10]; exact (dead_low H h0 hj).1.2
  have a0 : a = 0 := by
    by_contra hc
    have h3 := x0 a hc
    by_cases hb : b = 0
    · rw [hb] at hE; exact lt_asymm h3 hE.1
    · exact lt_asymm h3 (hE.2 0 (Ne.symm hc) (Ne.symm hb)).1
  have b1 : b = 1 := by
    by_contra hc
    have h3 := x1 b hc
    exact lt_asymm h3 (hE.2 1 (by rw [a0]; decide) (Ne.symm hc)).2
  subst a0 b1
  have hee : e = 0 ∧ e' = 1 := by
    rcases he with ⟨rfl, h3⟩ | ⟨rfl, h3⟩
    · rw [d01] at hl; exact ⟨rfl, (top _ hl.symm).resolve_left h3⟩
    · rw [d11] at hl; exact ⟨(top _ hl).resolve_right h3, rfl⟩
  obtain ⟨rfl, rfl⟩ := hee
  have hu : unitOf (dead A B) 0 1 i = (dead A B i 0, dead A B i 1) := unit_LR _
  rw [hu] at h
  refine dead_off H h1 h2 ?_
  have e0 := congrArg Prod.fst h
  have e1 := congrArg Prod.snd h
  simp only [polar] at e0 e1
  rw [e0, e1]
  have := Real.cos_sq_add_sin_sq (Real.pi / (2 * ((2 * k * 2 : ℕ) : ℝ)) / 2)
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  linear_combination this + hs2 * Real.cos (Real.pi / (2 * ((2 * k * 2 : ℕ) : ℝ)) / 2) ^ 2

/-- Robot `4` is outside, so no two robots are the ends of a diameter with all others below in the disc. -/
theorem dead_not_diam (H : Spot A B) (a b : Fin 5) : ¬ Diam (dead A B) a b := by
  intro h
  have le0 : ∀ j, dead A B j 1 ≤ 0 := fun j => by
    by_cases h0 : j = 0
    · rw [h0, d01]
    by_cases h1 : j = 1
    · rw [h1, d11]
    exact (dead_low H h0 h1).2.le
  have m0 : a = 0 ∨ b = 0 := by
    by_contra hc; push Not at hc
    have := (h.below 0 (Ne.symm hc.1) (Ne.symm hc.2)).1
    rw [d01] at this; exact absurd (le0 a) (not_le.2 this)
  have m1 : a = 1 ∨ b = 1 := by
    by_contra hc; push Not at hc
    have := (h.below 1 (Ne.symm hc.1) (Ne.symm hc.2)).1
    rw [d11] at this; exact absurd (le0 a) (not_le.2 this)
  rcases m0 with h0 | h0 <;> rcases m1 with h1 | h1
  · exact absurd (h0.symm.trans h1) (by decide)
  · subst h0 h1
    have h4 := (inDisc_LR _).1 (h.below 4 (by decide) (by decide)).2
    linarith [dead_out H]
  · subst h0 h1
    have := h.left; rw [d00, d10] at this; norm_num at this
  · exact absurd (h0.symm.trans h1) (by decide)

/-- **The start is not separated**: the ends put the centre in the middle column, the robots `2` and `3` then
put it on the line of the ends, and robot `4` has another distance from it than robot `2` of its colour. -/
theorem dead_not_separated (H : Spot A B) : ¬ SemicirclesAt deadCol (dead A B) := by
  rintro ⟨o, rad, up, idx, hrad, -, hmem⟩
  have hd : ∀ i, (dead A B i 0 - o 0) ^ 2 + (dead A B i 1 - o 1) ^ 2 = ((idx (deadCol i) : ℝ) * rad) ^ 2 := by
    intro i
    have h : dist (dead A B i) o = (idx (deadCol i) : ℝ) * rad := (hmem i).1
    rw [← h, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
    simp only [Real.dist_eq, sq_abs]
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  have h3 := hd 3
  have h4 := hd 4
  have c : deadCol 0 = 0 ∧ deadCol 1 = 0 ∧ deadCol 2 = 1 ∧ deadCol 3 = 1 ∧ deadCol 4 = 1 := by decide
  rw [c.1, d00, d01] at h0
  rw [c.2.1, d10, d11] at h1
  rw [c.2.2.1, d2] at h2
  rw [c.2.2.2.1, d3] at h3
  rw [c.2.2.2.2] at h4
  have x0 : o 0 = 0 := by linarith
  rw [x0] at h2 h3 h4
  have y0 : (A 1 - B 1) * o 1 = 0 := by linarith [H.ac, H.bc]
  have y1 : o 1 = 0 := (mul_eq_zero.1 y0).resolve_left (by linarith [H.ay.1, H.yb.2] : A 1 - B 1 > 0).ne'
  rw [y1] at h2 h4
  linarith [dead_out H, H.ac]

/-- Staying at the start is a run of the second revision. -/
theorem dead_run (H : Spot A B) (hA : Apart spec4m (A 0, A 1) (B 0, B 1)) :
    Run revStep2 deadCol (fun _ => Set.univ) fun _ => dead A B :=
  ⟨dead_twice, ⟨fun _ => Set.univ_nonempty, fun _ t => ⟨t, le_rfl, trivial⟩⟩, fun _ => dead_injective H,
    fun _ => ⟨fun _ => 1, fun _ => Or.inl rfl, (dead_step H hA _ fun _ => Or.inl rfl).symm⟩⟩

end Dead

/-! ## The statements that fail -/

/-- **`Lemma3'` is false for the second revision**, for every constant. -/
theorem not_lemma3'_revStep2 (c : ℕ) : ¬ Lemma3' revStep2 c := by
  intro h
  obtain ⟨A, B, H, hA⟩ := exists_spot spec4m
  have hr := dead_run H hA
  obtain ⟨T, hT⟩ := exists_epochsBetween hr.ssync.2 (c * 5) 0
  obtain ⟨u, -, -, hu⟩ := h true 5 2 deadCol _ _ hr 0 T ⟨dead_level H, fun _ => dead_flag H⟩ hT
  rcases hu with ⟨⟨a, b, hD, -⟩, -⟩ | ⟨-, a, b, hD, -⟩
  · exact dead_not_diam H a b hD
  · exact dead_not_diam H a b hD

/-- **The statement of the task, negated.** -/
theorem not_exists_lemma3'_revStep2 : ¬ ∃ c, Lemma3' revStep2 c := fun ⟨c, h⟩ =>
  not_lemma3'_revStep2 c h

/-- So the hypothesis of `RevisedTwo.theorem1_of_stages2` is false for every constant. -/
theorem not_stageProps2_revStep2 (c : ℕ) : ¬ StageProps2 revStep2 c := fun h =>
  not_lemma3'_revStep2 c h.lemma3

/-- **The second revision does not solve the model**: there is a well-formed start from which nobody ever moves
and which is not separated. -/
theorem program2_fails : ∃ w : model_v_opaque.World, ¬ model_v_opaque.Solves program2 w := by
  obtain ⟨A, B, H, hA⟩ := exists_spot spec4m
  let w : ColouredWorld := ⟨5, 2, deadCol, dead A B⟩
  have hw : w.WellFormed := ⟨show 0 < 5 by decide, dead_injective H,
    show ∀ i, ∃ j, j ≠ i ∧ deadCol j = deadCol i by decide⟩
  refine ⟨⟨w, hw⟩, fun h => ?_⟩
  have ha := syncRun_admitted program2 w (show 0 < 5 by decide) (0 : Fin 2)
  obtain ⟨s, hs, h0, h1⟩ := run_eq_revStep2 w _ _ ha
  obtain ⟨T, hT⟩ : GoalOpaque deadCol (syncRun program2 w (0 : Fin 2)).pos := h _ ha
  have hp : ∀ t, (syncRun program2 w (0 : Fin 2)).pos t = dead A B := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih =>
      exact (h1 t).trans ((congrArg (revStep2 5 2 deadCol _ (s t)) ih).trans (dead_step H hA _ (hs t)))
  have h2 := hT.2
  rw [hp T] at h2
  exact dead_not_separated H h2

end

end MobilityMatters.Survey.Separation.Opaque.TwoLanding
