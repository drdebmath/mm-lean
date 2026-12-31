module

public import MobilityMatters.Survey.Separation.Opaque.ThreeWaiting

@[expose] public section

/-!
# Separation of opaque robots in SSYNC: from the end phase to the concentric semicircles

Hub task #7001.  `RevisedThree.Lemma6R` for `RevisedThree.revStep3`, the step of the third revision of **the revised
program** (`Opaque/RevisedThree.lean`), is **true**, already with the constant `1`: from the end phase `Last3` every run
is in the final configuration within `n` epochs.  Source of the algorithm that was revised: [Pyati2026Separation],
Lemma 6, p. 22, and Theorem 1, p. 23 (arXiv version 2510.22434; the journal version was not read).
This is a result about our revised program, never about the algorithm as printed.  Theorem 1 is not proved here, no other
stage lemma is, and no survey row is booked.  It does not say that a run reaches the end phase: #7000 reports that
`Lemma5R revStep3 c` is false for every `c`, so this stage does not make the third revision a solution.

| source | Lean name | status |
|---|---|---|
| Lemma 6, p. 22, for the third revision: `n` epochs | `lemma6R_one` | PROVED for the revised program: `Lemma6R revStep3 1`, no hypothesis besides those inside `Lemma6R` (a run with every colour on two robots and distinct robots, a state with two colours and `Last3`) |
| the statement of the task | `exists_lemma6R_revStep3` | PROVED for the revised program, as `lemma6R_one` |
| "without collision" in this stage, at the ends of the moves | `ThreeDistinct.keepsDistinct_revStep3` | PROVED in #6995 and used here; crossings during a move are not treated |
| the end phase as an invariant | `Phase` | DEFINED |
| `Last3` gives the invariant | `last_phase` | PROVED, hypotheses: every colour on two robots, two colours, distinct robots, `Last3` |
| the invariant gives `Last3` | `Phase.last` | PROVED, hypotheses: `Fix`, `Phase` |
| nobody is hidden in the end phase | `last_sees`, `Phase.sees` | PROVED, hypotheses: for `last_sees` the palette is not empty, `Diam`, distinct robots, a legal view for every robot between the ends; for `Phase.sees` `Phase` |
| who moves, and where to, for both signs of the frame | `Phase.dest_eq`, `Phase.step_eq` | PROVED, hypotheses: `Fix`, `Phase`, signs `1` or `-1` |
| the end of a dive is in general position (R18, and the strip of `dive_good`) | `landed`, `Phase.lands` | PROVED, hypotheses: for `landed` those of `dive_good`; for `Phase.lands` `Fix`, `Phase`, the robot is `Top` |
| two robots that dive at once | `diveTo_mir`, `Phase.tops_mirror` | PROVED, hypotheses: for `diveTo_mir` the robot is not in the middle column; for `tops_mirror` `Fix`, `Phase`, two different `Top` robots |
| one round | `Phase.keep`, `Phase.step` | PROVED, hypotheses: `Fix`, `Phase`, signs `1` or `-1`; for `keep` the movers are `Top` and the new places are distinct |
| the start condition can hold, with two colours, in a run and in a state that is not final | `last3_run` | PROVED (four robots, `wit`) |
| Lemmas 1 to 5, pp. 16-22 | `Lemma1R` to `Lemma5R` | NOT PROVED here |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

`Fix` collects what does not change in a run: the palette is not empty, every colour is on two robots, there are two
colours, the ends have one colour, and the numbers `n` and `k` of the grid are those of the team.

**Dependence.** The file uses `keepsDistinct_revStep3` (`Opaque/ThreeDistinct.lean`, #6995) and `waiting_revStep3` with
the reading lemmas of the end phase (`Opaque/ThreeWaiting.lean`, #6996).

## The proof

1. In `Last3` everybody sees everybody: a robot between two others has three robots on one line in its legal view.
   So every robot between the ends is on its final kind of place (`ThreeWaiting.Good`): on a slot of its sector, or on
   the inner semicircle of its colour; and somebody is inside or marked.  This is `Phase`.
2. In `Phase` a robot moves exactly if it is active and `Top`: on the semicircle, of a colour that has to go inside, and
   no such robot is higher.  Its destination `place` does not depend on the sign of its frame.
3. Two `Top` robots are at mirror places and have one sector.  The condition `DiveOK` by which they choose is one and the
   same, so they dive to mirror places: one level, two columns.  No other robot is on that level, so no line through both
   new places meets a third robot.  There are never three.
4. So `Phase` is kept, and each mover leaves the semicircle for good.
5. If the state is not final some robot moves when it is active (`waiting_revStep3`).  So the number of robots on the
   semicircle, which is less than `n`, drops in every epoch.

## Search before the proof (scratch program, 1500 bits; not exact, no proof)

6637 runs from states of the end phase with two to four colours, at most ten robots, most of them in mirror pairs, random sets of
active robots and random signs; 22376 dives, of which 3855 times two robots at mirror places at once.  After every round all
views were legal and nobody was hidden; every run ended separated and at rest.  No failure was found.
-/

namespace MobilityMatters.Survey.Separation.Opaque.ThreeInside

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (refl refl_refl eq_polar flip_fst flip_snd Diam unitOf)
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting hiding Good

noncomputable section

/-! ## A dive and its mirror image -/

section Mirror

open Classical

variable {S : Finset P} {a b z x : P} {m : ℕ} {r : ℝ} {w : ℝ × ℝ}

theorem out_flip (z v : P) (c : ℝ) : out (flip (-1) z) (flip (-1) v) c = flip (-1) (out z v c) := by
  refine P_ext ?_ ?_
  · simp only [out, flip_fst, Matrix.cons_val_zero]; ring
  · simp only [out, flip_snd, Matrix.cons_val_one, Matrix.cons_val_zero]

theorem image_flip_flip (S : Finset P) : (S.image (flip (-1))).image (flip (-1)) = S := by
  rw [Finset.image_image]
  exact (Finset.image_congr fun x _ => flip_neg x).trans Finset.image_id

theorem free_flip (h : Free S z x) : Free (S.image (flip (-1))) (flip (-1) z) (flip (-1) x) := by
  intro v hv v' hv' c d hc hd h1 h2 hr
  rw [← Finset.image_insert] at hv hv'
  obtain ⟨v, kv, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨v', kv', rfl⟩ := Finset.mem_image.1 hv'
  rw [out_flip, out_flip] at h1 h2 hr
  rw [flip_snd, flip_snd] at h1
  rw [flip_fst, flip_fst] at h2
  have h3 := rat_flip (a := flip (-1) (out z v' d)) (b := flip (-1) (out z v c)) (by rw [flip_snd, flip_snd, h1]) hr
  rw [flip_neg, flip_neg, flip_neg] at h3
  exact h v' kv' v kv d c hd hc h1.symm (by linarith) h3

theorem good_flip (h : Good S z x) : Good (S.image (flip (-1))) (flip (-1) z) (flip (-1) x) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨free_flip h1, fun q hq => ?_, fun q hq q' hq' hne => ?_⟩
  · obtain ⟨q, kq, rfl⟩ := Finset.mem_image.1 hq
    rw [flip_snd, flip_snd]; exact h2 q kq
  · obtain ⟨q, kq, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨q', kq', rfl⟩ := Finset.mem_image.1 hq'
    rw [turn_flip]
    exact neg_ne_zero.2 (h3 q kq q' kq' fun e => hne (by rw [e]))

/-- A good place of the mirror image is the mirror image of a good place. -/
theorem good_flip_iff : Good (S.image (flip (-1))) (flip (-1) z) (flip (-1) x) ↔ Good S z x :=
  ⟨fun h => by have := good_flip h; rwa [image_flip_flip, flip_neg, flip_neg] at this, good_flip⟩

theorem horiz_flip (z : P) (S : Finset P) : horiz (flip (-1) z) (S.image (flip (-1))) = horiz z S := by
  unfold horiz
  rw [Finset.filter_image, lowOf_image]
  have hf : (S.filter fun q => flip (-1) q 0 ≠ flip (-1) z 0) = S.filter fun q => q 0 ≠ z 0 :=
    Finset.filter_congr fun q _ => by rw [flip_fst, flip_fst, neg_one_mul, neg_one_mul, ne_eq, neg_inj]
  rw [hf]
  congr 1
  funext q
  rw [flip_fst, flip_fst, ← abs_neg]; congr 1; ring

theorem midX_flip (a b : P) : midX (flip (-1) b) (flip (-1) a) = -midX a b := by
  unfold midX; rw [flip_fst, flip_fst]; ring

theorem radius_flip (a b : P) : radius (flip (-1) b) (flip (-1) a) = radius a b := by
  unfold radius; rw [flip_fst, flip_fst]; congr 2; ring

theorem mir_flip (a b z : P) : mir (flip (-1) b) (flip (-1) a) (flip (-1) z) = flip (-1) (mir a b z) := by
  refine P_ext ?_ ?_
  · rw [flip_fst]
    simp only [mir, Matrix.cons_val_zero, midX_flip, flip_fst]; ring
  · rw [flip_snd]
    simp only [mir, Matrix.cons_val_one, Matrix.cons_val_zero, flip_snd]

theorem mir_mir (a b z : P) : mir a b (mir a b z) = z := by
  refine P_ext ?_ ?_ <;> simp [mir]

theorem diveStep_flip (m : ℕ) (a b z : P) (S : Finset P) :
    diveStep m (flip (-1) b) (flip (-1) a) (flip (-1) z) (S.image (flip (-1))) = diveStep m a b z S := by
  unfold diveStep; rw [mir_flip, horiz_flip, horiz_flip, radius_flip]

theorem diveStep_mir (m : ℕ) (a b z : P) (S : Finset P) : diveStep m a b (mir a b z) S = diveStep m a b z S := by
  unfold diveStep; rw [mir_mir, min_comm (horiz (mir a b z) S)]

theorem away_flip (h : z 0 ≠ midX a b) : away (flip (-1) b) (flip (-1) a) (flip (-1) z) = -away a b z := by
  unfold away
  rw [midX_flip, flip_fst]
  rcases lt_or_gt_of_ne h with h | h <;> split_ifs <;> linarith

theorem away_mir (h : z 0 ≠ midX a b) : away a b (mir a b z) = -away a b z := by
  have e : mir a b z 0 = 2 * midX a b - z 0 := by simp [mir]
  unfold away
  rw [e]
  rcases lt_or_gt_of_ne h with h | h <;> split_ifs <;> linarith

theorem lower_flip (hl : a 1 = b 1) (r t : ℝ) :
    lower (inL (flip (-1) b) (flip (-1) a) r) (inR (flip (-1) b) (flip (-1) a) r) (-t) =
      flip (-1) (lower (inL a b r) (inR a b r) t) := by
  have e : radius (inL (flip (-1) b) (flip (-1) a) r) (inR (flip (-1) b) (flip (-1) a) r) =
      radius (inL a b r) (inR a b r) := by
    simp only [radius, inL, inR, Matrix.cons_val_zero, midX_flip]
    rw [show |flip (-1) a 0 - flip (-1) b 0| = |b 0 - a 0| by rw [flip_fst, flip_fst]; congr 1; ring]
    congr 2; ring
  refine P_ext ?_ ?_
  · rw [flip_fst]; simp [lower]
  · rw [flip_snd]
    simp only [lower, Matrix.cons_val_one, Matrix.cons_val_zero, mid_in, e, in_level, midX_flip, flip_snd, hl]
    rw [show (-t - -midX a b) ^ 2 = (t - midX a b) ^ 2 by ring]

theorem diveAt_flip (hl : a 1 = b 1) (h : z 0 ≠ midX a b) (r : ℝ) (w : ℝ × ℝ) :
    diveAt m (flip (-1) b) (flip (-1) a) (flip (-1) z) (S.image (flip (-1))) r w =
      flip (-1) (diveAt m a b z S r w) := by
  unfold diveAt
  rw [away_flip h, diveStep_flip, flip_fst, ← lower_flip hl]
  congr 1; ring

theorem diveAt_mir (h : z 0 ≠ midX a b) (r : ℝ) (w : ℝ × ℝ) :
    diveAt m a b (mir a b z) S r w = mir a b (diveAt m a b z S r w) := by
  unfold diveAt
  rw [away_mir h, diveStep_mir, mir_lower]
  congr 1
  simp only [mir, Matrix.cons_val_zero]; ring

/-- The place that a dive ends at, if the robot sees all other robots, `W` with itself. -/
def diveTo (m : ℕ) (a b z : P) (W : Finset P) (r : ℝ) : P := diveAt m a b z W r (chooseTwo (DiveOK m a b z W r))

/-- **A dive does not depend on the sign of the frame**, for a robot outside the middle column. -/
theorem diveTo_flip (hl : a 1 = b 1) (h : z 0 ≠ midX a b) (r : ℝ) :
    diveTo m (flip (-1) b) (flip (-1) a) (flip (-1) z) (S.image (flip (-1))) r = flip (-1) (diveTo m a b z S r) := by
  have e : DiveOK m (flip (-1) b) (flip (-1) a) (flip (-1) z) (S.image (flip (-1))) r = DiveOK m a b z S r := by
    funext w
    unfold DiveOK
    rw [diveAt_flip hl h, mir_flip, mir_flip, good_flip_iff, good_flip_iff]
  unfold diveTo
  rw [e, diveAt_flip hl h]

/-- **Two robots at mirror places dive to mirror places**: they choose by one and the same condition. -/
theorem diveTo_mir (h : z 0 ≠ midX a b) (r : ℝ) : diveTo m a b (mir a b z) S r = mir a b (diveTo m a b z S r) := by
  have e : DiveOK m a b (mir a b z) S r = DiveOK m a b z S r := by
    funext w
    unfold DiveOK
    rw [diveAt_mir h, mir_mir, mir_mir]
    exact propext and_comm
  unfold diveTo
  rw [e, diveAt_mir h]

/-- What a dive guarantees about its end `d`, for the set `W` of all old places: no old place is in its column or on its
level, it is on no line through two old places, and it is on the inner semicircle, not in the middle column. -/
structure Landed (a b : P) (W : Finset P) (r : ℝ) (d : P) : Prop where
  column : ∀ x ∈ W, x 0 ≠ d 0
  level : ∀ x ∈ W, x 1 ≠ d 1
  line : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → turn x y d ≠ 0
  circ : (d 0 - midX a b) ^ 2 + (d 1 - a 1) ^ 2 = (r * radius a b) ^ 2
  low : d 1 < a 1
  side : d 0 ≠ midX a b

theorem landed (hm : 0 < m) (hab : a 0 < b 0) (ha : a ∈ S) (hb : b ∈ S) (hC : OnCirc a b z) (hlt : z 1 < a 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hin : |z 0 - midX a b| + radius a b / (8 * m) < r * radius a b) :
    Landed a b (insert z S) r (diveTo m a b z (insert z S) r) := by
  have hG := (dive_good hm hab ha hb hC hlt hr0 hr1 hin).1
  have hc := dive_column hm hab ha hb hC hlt r
  obtain ⟨h1, h2⟩ := circ_between hab hC hlt
  have hR := radius_pos' hab
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  have hrR : 0 < r * radius a b := by positivity
  have p1 : 0 < horiz z (insert z S) := horiz_pos ⟨a, Finset.mem_insert_of_mem ha, h1.ne⟩
  have p2 : 0 < horiz (mir a b z) (insert z S) := by
    have e : mir a b z 0 = 2 * midX a b - z 0 := by simp [mir]
    by_cases h : a 0 = mir a b z 0
    · exact horiz_pos ⟨b, Finset.mem_insert_of_mem hb, fun h' => by linarith⟩
    · exact horiz_pos ⟨a, Finset.mem_insert_of_mem ha, h⟩
  have p4 : 0 < diveStep m a b z (insert z S) := by
    have := lt_min p1 p2
    unfold diveStep; exact lt_min (by positivity) (by positivity)
  have q3 : diveStep m a b z (insert z S) ≤ radius a b / (8 * m) := min_le_right _ _
  obtain ⟨⟨w0, w1⟩, -⟩ := chooseTwo_unit (DiveOK m a b z (insert z S) r)
  change Good (insert z S) z (diveTo m a b z (insert z S) r) at hG
  change diveTo m a b z (insert z S) r 0 ≠ z 0 ∧ |diveTo m a b z (insert z S) r 0 - z 0| < _ at hc
  have e : diveTo m a b z (insert z S) r = lower (inL a b r) (inR a b r)
      (z 0 + away a b z * ((chooseTwo (DiveOK m a b z (insert z S) r)).1 * diveStep m a b z (insert z S))) := by
    unfold diveTo diveAt; rw [mul_assoc]
  generalize (chooseTwo (DiveOK m a b z (insert z S) r)).1 = t at w0 w1 e
  generalize diveTo m a b z (insert z S) r = d at *
  have s0 : 0 < t * diveStep m a b z (insert z S) := mul_pos w0 p4
  have s1 : t * diveStep m a b z (insert z S) < radius a b / (8 * m) := by nlinarith
  generalize t * diveStep m a b z (insert z S) = u at *
  have e0 : d 0 = z 0 + away a b z * u := by rw [e]; simp [lower]
  have e1 : d 1 = a 1 - √((r * radius a b) ^ 2 - (d 0 - midX a b) ^ 2) := by
    rw [e0, e]; simp only [lower, Matrix.cons_val_one, Matrix.cons_val_zero, mid_in, radius_in hrR.le, in_level]
  have hd : (d 0 - midX a b) ^ 2 ≤ (r * radius a b) ^ 2 := by
    have h8 := le_abs_self (z 0 - midX a b)
    have h9 := neg_abs_le (z 0 - midX a b)
    refine sq_le_sq' ?_ ?_ <;> rw [e0] <;> rcases away_cases a b z with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  have hs := Real.sq_sqrt (sub_nonneg.2 hd)
  have hs0 := Real.sqrt_nonneg ((r * radius a b) ^ 2 - (d 0 - midX a b) ^ 2)
  have hlev : ∀ x ∈ insert z S, x 1 ≠ d 1 := hG.2.1
  refine ⟨fun x hx h => ?_, hlev, hG.2.2, ?_, ?_, fun h => ?_⟩
  · by_cases h0 : x 0 = z 0
    · exact hc.1 (h.symm.trans h0)
    · have h3 := horiz_le hx h0
      rw [h] at h3
      linarith [hc.2]
  · rw [e1]; linarith [show (a 1 - √((r * radius a b) ^ 2 - (d 0 - midX a b) ^ 2) - a 1) ^ 2 =
      √((r * radius a b) ^ 2 - (d 0 - midX a b) ^ 2) ^ 2 by ring]
  · exact lt_of_le_of_ne (by rw [e1]; linarith) (hlev a (Finset.mem_insert_of_mem ha)).symm
  · have h7 := away_sq (a := a) (b := b) (z := z) s0
    rw [← e0, h, sub_self] at h7
    nlinarith [sq_nonneg (z 0 - midX a b)]

end Mirror

/-! ## The end phase -/

section Phase

open Classical

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {a b i j : Fin n} {s : ℝ} {R : View m}

/-! ### Views without a leader -/

section NoLeader

variable {w : Fin n → ℝ × ℝ} (U : InnerPoint.UnitWorld w col a b) (hRn : R.n = n)
  (hRk : R.k = (Finset.univ.image col).card) (hs : s = 1 ∨ s = -1) (hi : i ∈ body a b)
include U hs

include hRn hRk hi in
/-- In a legal view without a leader all other robots are on their final kind of place.  (`legit_good` is the case that
somebody is inside.) -/
theorem legit_places {g : Prop} (h : Legit3 (rv w col s i) g) (hA : ∀ j ∈ body a b, j ≠ i → ¬ R.Arc (w j)) :
    ∀ j ∈ body a b, j ≠ i → ThreeWaiting.Good R w col a j := by
  have hn : (rv w col s i).n = R.n := (show (rv w col s i).n = n from InnerPoint.viewIn_n U hs i).trans hRn.symm
  have hk : (rv w col s i).k = R.k := (world_k U s i).trans hRk.symm
  have hab : col a = col b := (Codes.sameEnds_iff U hs (mem_body.1 hi).1 (mem_body.1 hi).2).1 h.1.2.1
  have hr : ∀ c, (rv w col s i).rank c = Codes.number col (col a) c :=
    Codes.rank_eq U hab hs (mem_body.1 hi).1 (mem_body.1 hi).2
  by_cases hC : ∀ j ∈ body a b, OnC (w j)
  swap
  · push Not at hC
    exact (legit_good U hRn hRk hs hi hC h).2
  intro j hj hji
  have hW : (refl s (w j), col j) ∈ (rv w col s i).onW := Finset.mem_filter.2 ⟨Finset.mem_filter.2
    ⟨(w_others U hs).2 ⟨j, hj, hji, rfl⟩, fun h => hA j hj hji (by rwa [arc_refl hs, arc_num hn] at h)⟩,
    (onC_frame hs _).2 (hC j hj)⟩
  have h1 := h.1.1.2.1 _ hW
  have h2 := h.1.2.2.1 _ hW
  unfold View.Sorted at h2
  simp only [idx_refl, hr] at h1 h2
  rw [idx_num hn] at h1 h2
  rw [slot_num hn hk, sect_num hn] at h2
  exact Or.inl ⟨hC j hj, hA j hj hji, h1, h2.1, h2.2⟩

theorem no_arc (hn : (rv w col s i).n = R.n) (hG : ∀ j ∈ body a b, ThreeWaiting.Good R w col a j) (hi : i ∈ body a b) :
    ¬ ((rv w col s i).Arc (rv w col s i).me ∨ (rv w col s i).arcs.Nonempty) := by
  have hA : ∀ j ∈ body a b, ¬ (rv w col s i).Arc (refl s (w j)) := fun j hj h => by
    rw [arc_refl hs, arc_num hn] at h
    rcases hG j hj with h1 | h1
    · exact h1.2.1 h
    · exact h1.1 h.1
  rintro (h | ⟨o, ho⟩)
  · exact hA i hi h
  · obtain ⟨ho, h⟩ := Finset.mem_filter.1 ho
    obtain ⟨j, hj, -, rfl⟩ := (w_others U hs).1 ho
    exact hA j hj h

include hRn hRk hi in
/-- **Final kinds of places give legal views**, if somebody is inside or marked.  (`good_legit` is the case that somebody
is inside.) -/
theorem places_legit (hab : col a = col b) (hG : ∀ j ∈ body a b, ThreeWaiting.Good R w col a j)
    (hE : (∃ u ∈ body a b, ¬ OnC (w u)) ∨ ∃ j ∈ body a b, 0 < R.mark (R.idx (w j))) {g : Prop} (hg : g) :
    Legit3 (rv w col s i) g := by
  by_cases hin : ∃ u ∈ body a b, ¬ OnC (w u)
  · exact good_legit U hRn hRk hs hi hin hab hG hg
  have hE := hE.resolve_left hin
  have hC : ∀ j ∈ body a b, OnC (w j) := fun j hj => by_contra fun h => hin ⟨j, hj, h⟩
  have hn : (rv w col s i).n = R.n := (show (rv w col s i).n = n from InnerPoint.viewIn_n U hs i).trans hRn.symm
  have hk : (rv w col s i).k = R.k := (world_k U s i).trans hRk.symm
  have hr : ∀ c, (rv w col s i).rank c = Codes.number col (col a) c :=
    Codes.rank_eq U hab hs (mem_body.1 hi).1 (mem_body.1 hi).2
  have hG' := fun j hj => (hG j hj).resolve_right fun h => h.1 (hC j hj)
  have hna := no_arc U hs hn hG hi
  have hme : (rv w col s i).me = refl s (w i) := rfl
  have harcs : (rv w col s i).arcs = ∅ := Finset.not_nonempty_iff_eq_empty.1 fun h => hna (Or.inr h)
  have hmk : ∀ x, (rv w col s i).mark x = R.mark x := fun x => by
    unfold View.mark View.off; rw [I_num hn, hn, hk]
  have hW : ∀ o, o ∈ (rv w col s i).onW ↔ ∃ j ∈ body a b, j ≠ i ∧ o = (refl s (w j), col j) := fun o => by
    constructor
    · intro ho
      exact (w_others U hs).1 (Finset.mem_filter.1 (Finset.mem_filter.1 ho).1).1
    · intro ho
      obtain ⟨j, hj, -, rfl⟩ := id ho
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(w_others U hs).2 ho, fun h => ?_⟩, (onC_frame hs _).2 (hC j hj)⟩
      rw [arc_refl hs, arc_num hn] at h
      exact (hG' j hj).2.1 h
  refine ⟨⟨⟨Or.inr ⟨fun h => hna (Or.inl h), Or.inl (by rw [harcs]; simp)⟩, fun o ho => ?_, fun _ _ => ?_⟩,
    (Codes.sameEnds_iff U hs (mem_body.1 hi).1 (mem_body.1 hi).2).2 hab, fun o ho => ?_, fun o ho => ?_⟩, ?_, hg, ?_⟩
  · obtain ⟨j, hj, -, rfl⟩ := (hW o).1 ho
    rw [idx_refl, idx_num hn]; exact (hG' j hj).2.2.1
  · rw [hme, idx_refl, idx_num hn]; exact (hG' i hi).2.2.1
  · obtain ⟨j, hj, -, rfl⟩ := (hW o).1 ho
    unfold View.Sorted
    simp only [idx_refl, hr]
    rw [idx_num hn, slot_num hn hk, sect_num hn]
    exact (hG' j hj).2.2.2
  · obtain ⟨ho, h⟩ := Finset.mem_filter.1 ho
    obtain ⟨j, hj, -, rfl⟩ := (w_others U hs).1 (Finset.mem_filter.1 ho).1
    exact absurd ((onC_frame hs _).2 (hC j hj)) h
  · refine Or.inr (Or.inl ⟨(onC_frame hs _).2 (hC i hi), ?_⟩)
    rw [hme, idx_refl, idx_num hn, slot_num hn hk]; exact (hG' i hi).2.2.2.1
  · rw [ite_eq_right hna]
    obtain ⟨j, hj, h⟩ := hE
    refine Or.inr (Or.inr ?_)
    by_cases e : j = i
    · subst e
      refine Or.inr ⟨⟨(onC_frame hs _).2 (hC j hj), fun h => hna (Or.inl h)⟩, ?_⟩
      rw [hme, idx_refl, idx_num hn, hmk]; exact h
    · refine Or.inl ⟨_, (hW _).2 ⟨j, hj, e, rfl⟩, ?_⟩
      rw [idx_refl, idx_num hn, hmk]; exact h

end NoLeader

/-- In a legal view without a leader the only action is the dive. -/
theorem act_last {E : View m} {g : Prop} (hm : 0 < m) (hk : 1 < E.k) (h : Legit3 E g)
    (hna : ¬ (E.Arc E.me ∨ E.arcs.Nonempty)) : act3 E g = goIn3 E := by
  rw [act3_grid hm hk h.1.1, ite_eq_right fun h => hna (Or.inl h), ite_eq_right fun h => hna (Or.inr h)]
  unfold unled3; rw [ite_eq_left h]

/-! ### The invariant -/

/-- **The end phase over the ends `a`, `b`**: distinct robots in general position, every robot between the ends on its
final kind of place, and somebody inside or marked.  `R` only carries the numbers of the grid. -/
structure Phase (R : View m) (col : Fin n → Fin m) (a b : Fin n) (p : Config n) : Prop where
  diam : Diam p a b
  inj : Function.Injective p
  apart : Ap p a b
  good : ∀ j ∈ body a b, ThreeWaiting.Good R (pl m p a b) col a j
  some : (∃ u ∈ body a b, ¬ OnC (pl m p a b u)) ∨ ∃ j ∈ body a b, 0 < R.mark (R.idx (pl m p a b j))

/-- What does not change in a run: two colours, each on two robots, ends of one colour, and the numbers of `R`. -/
structure Fix (R : View m) (col : Fin n → Fin m) (a b : Fin n) : Prop where
  hm : 0 < m
  twice : Twice col
  two : TwoColours col
  ends : col a = col b
  n_eq : R.n = n
  k_eq : R.k = (Finset.univ.image col).card

/-- The robot is on the circle and has to go inside, and no such robot is higher. -/
def Top (R : View m) (col : Fin n → Fin m) (a b : Fin n) (p : Config n) (i : Fin n) : Prop :=
  i ∈ body a b ∧ OnC (pl m p a b i) ∧ Codes.number col (col a) (col i) < R.k ∧
    ∀ j ∈ body a b, OnC (pl m p a b j) → Codes.number col (col a) (col j) < R.k → (pl m p a b j).2 ≤ (pl m p a b i).2

/-- The radius of the semicircle of robot `i`, as a part of the outer radius. -/
def rad (R : View m) (col : Fin n → Fin m) (a i : Fin n) : ℝ := (Codes.number col (col a) (col i) : ℝ) / R.k

/-- Where robot `i` dives to, in the global frame. -/
def place (R : View m) (col : Fin n → Fin m) (a b : Fin n) (p : Config n) (i : Fin n) : P :=
  diveTo m (p a) (p b) (p i) (Finset.univ.image p) (rad R col a i)

theorem disc_all (H : Diam p a b) (i : Fin n) : InDisc (p a) (p b) (p i) := by
  obtain ⟨ca, cb⟩ := circ_ends (q := p) H.level
  by_cases ha : i = a
  · rw [ha]; exact le_of_eq ca
  by_cases hb : i = b
  · rw [hb]; exact le_of_eq cb
  exact (H.below i ha hb).2

theorem base_diam (H : Diam p a b) : Base p a b :=
  ⟨H.level, fun _ h => StageInside.left_lt H h, fun _ h => StageInside.lt_right H h, fun r h1 h2 => (H.below r h1 h2).1.ne, H.ne⟩

/-- General position, in the plane. -/
theorem ap_iff (H : Diam p a b) : Ap p a b ↔ ∀ x y, ¬ OnCirc (p a) (p b) (p x) → y ≠ x → p y 0 ≠ p x 0 ∧
    ∀ y', y' ≠ x → y ≠ y' → turn (p x) (p y) (p y') ≠ 0 := by
  have hR := H.radius_pos.ne'
  have hc : ∀ x y, (unitOf p a b y).1 = (unitOf p a b x).1 ↔ p y 0 = p x 0 := fun x y => by
    unfold unitOf Program.unit; simp only; rw [div_left_inj' hR, sub_left_inj]
  have ht : ∀ x y z, Coll (unitOf p a b x) (unitOf p a b y) (unitOf p a b z) ↔ turn (p x) (p y) (p z) = 0 := fun x y z => by
    unfold Coll unitOf Program.unit turn; simp only
    field_simp
    constructor <;> intro h <;> linarith
  unfold Ap
  simp only [ne_eq, hc, ht, show ∀ x, OnC (unitOf p a b x) ↔ OnCirc (p a) (p b) (p x) from fun x => unit_onC H.left]

theorem pl_onC (hm : 0 < m) (H : Diam p a b) (hj : j ∈ body a b) : OnC (pl m p a b j) ↔ OnC (unitOf p a b j) :=
  bend_onC hm ((unit_neg H.left).2 (H.below j (mem_body.1 hj).1 (mem_body.1 hj).2).1)

theorem pl_inside (h : ¬ OnC (unitOf p a b j)) : pl m p a b j = unitOf p a b j := by
  show bend _ (unitOf p a b j) = _
  unfold bend; rw [ite_eq_right fun h' => h h'.1]

namespace Phase

variable (F : Fix R col a b) (I : Phase R col a b p)
include F I

omit F in
/-- **Nobody is hidden** in the end phase. -/
theorem sees : ∀ i j, i ≠ j → SeesOpaque p i j := fun i j hij => by
  by_contra h
  obtain ⟨l, l1, l2, l3, -⟩ := StageInside.nearest I.inj h
  obtain ⟨-, t2, -⟩ := turn_between l3
  obtain ⟨t, t0, t1, e0, e1⟩ := l3
  exact (((ap_iff I.diam).1 I.apart l i
    (seg_in (disc_all I.diam i) (disc_all I.diam j) (I.inj.ne hij) t0 t1 e0 e1).2 l1.symm).2 j l2.symm hij) t2

theorem legit (hs : s = 1 ∨ s = -1) (hi : i ∈ body a b) : Legit3 (rv (pl m p a b) col s i) (Ap p a b) :=
  places_legit (pl_world F.hm I.diam I.inj F.twice) F.n_eq F.k_eq hs hi F.ends I.good I.some I.apart

theorem num (hs : s = 1 ∨ s = -1) (i : Fin n) : (rv (pl m p a b) col s i).n = R.n :=
  (show (rv (pl m p a b) col s i).n = n from
    InnerPoint.viewIn_n (pl_world F.hm I.diam I.inj F.twice) hs i).trans F.n_eq.symm

theorem num_k (s : ℝ) (i : Fin n) : (rv (pl m p a b) col s i).k = R.k :=
  (world_k (pl_world F.hm I.diam I.inj F.twice) s i).trans F.k_eq.symm

/-- **When a robot dives**: exactly if it is `Top`, and the radius is that of its colour. -/
theorem goIn_eq (hs : s = 1 ∨ s = -1) (hi : i ∈ body a b) (hC : OnC (pl m p a b i)) :
    goIn3 (rv (pl m p a b) col s i) = if Top R col a b p i then .jump (rad R col a i) else .stay := by
  have U := pl_world F.hm I.diam I.inj F.twice
  have hn := I.num F hs i
  have hk := I.num_k F s i
  have hg := (I.good i hi).resolve_right fun h => h.1 hC
  have hme : (rv (pl m p a b) col s i).me = refl s (pl m p a b i) := rfl
  have hsec : (rv (pl m p a b) col s i).sect ((rv (pl m p a b) col s i).idx (rv (pl m p a b) col s i).me) =
      Codes.number col (col a) (col i) := by
    rw [hme, idx_refl, idx_num hn, sect_num hn]; exact hg.2.2.2.2
  have hiff : ((rv (pl m p a b) col s i).MeU ∧ ∀ o ∈ (rv (pl m p a b) col s i).U, o.1.2 ≤ (rv (pl m p a b) col s i).me.2) ↔
      Top R col a b p i := by
    have hr := Codes.rank_eq U F.ends hs (mem_body.1 hi).1 (mem_body.1 hi).2
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      rw [hsec, hk] at h1
      refine ⟨hi, hC, h1, fun j hj hjC hlt => ?_⟩
      by_cases e : j = i
      · rw [e]
      have hgj := (I.good j hj).resolve_right fun h => h.1 hjC
      refine h2 (refl s (pl m p a b j), col j) (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨(w_others U hs).2 ⟨j, hj, e, rfl⟩, fun h => hgj.2.1 ?_⟩, (onC_frame hs _).2 hjC⟩, ?_⟩)
      · rwa [arc_refl hs, arc_num hn] at h
      · rw [hk]; exact (hr (col j)).trans_lt hlt
    · rintro ⟨-, -, h1, h2⟩
      refine ⟨⟨⟨(onC_frame hs _).2 hC, fun h => hg.2.1 ?_⟩, by rw [hsec, hk]; exact h1⟩, fun o ho => ?_⟩
      · rwa [hme, arc_refl hs, arc_num hn] at h
      · obtain ⟨ho, hlt⟩ := Finset.mem_filter.1 ho
        obtain ⟨ho, hoC⟩ := Finset.mem_filter.1 ho
        obtain ⟨j, hj, -, rfl⟩ := (w_others U hs).1 (Finset.mem_filter.1 ho).1
        rw [hk] at hlt
        exact h2 j hj ((onC_frame hs _).1 hoC) ((hr (col j)).symm.trans_lt hlt)
  unfold goIn3
  rw [hsec, hk]
  exact if_congr hiff rfl rfl

omit F in
theorem off_axis (hC : OnC (pl m p a b i)) (hi : i ∈ body a b) : p i 0 ≠ midX (p a) (p b) := by
  have hg := (I.good i hi).resolve_right fun h => h.1 hC
  have h1 := StageGrid.grid_off_axis hC hg.2.2.1
  intro h
  refine h1 ?_
  have hu : (unitOf p a b i).1 = 0 := by unfold unitOf Program.unit; simp only; rw [h, sub_self, zero_div]
  show (bend _ (unitOf p a b i)).1 = 0
  have hsd : side (unitOf p a b i) = 0 := by unfold side; simp [hu]
  unfold bend
  split_ifs
  · rw [hsd]; simp [polar]
  · exact hu

/-- **The destination of every robot in the end phase**, whatever the sign of its frame is. -/
theorem dest_eq (hs : s = 1 ∨ s = -1) (i : Fin n) :
    destOf revisedThree col s p i = if Top R col a b p i then place R col a b p i else p i := by
  have hm := F.hm
  have U := pl_world hm I.diam I.inj F.twice
  obtain ⟨a', b', hf, H', hun, hch⟩ := frame (col := col) hm I.diam I.inj hs
  have hq : Function.Injective fun j => flip s (p j) := (Distinct.flip_injective hs).comp I.inj
  have key : rule3 (flip s (p i)) (InnerPoint.allOthers (fun j => flip s (p j)) col i) =
      flip s (if Top R col a b p i then place R col a b p i else p i) := by
    have hno : ∀ e, ∀ t : ℝ, (t = 1 ∨ t = -1) → ¬ Leaves3 (flip s (p a')) (flip s (p b')) (flip s (p e))
        (InnerPoint.allOthers (fun j => flip s (p j)) col e)
        ((InnerPoint.allOthers (fun j => flip s (p j)) col e).image Prod.fst) t := by
      rintro e t ht ⟨-, -, -, o, ho, hoe⟩
      rw [viewAt_all (fun j => flip s (p j)) a' b' e, hch e] at ho hoe
      obtain ⟨j, hj, -, rfl⟩ := (w_others U hs).1 ho
      change refl s (pl m p a b j) = _ at hoe
      have h1 : OnC (heirPt (rv (pl m p a b) col s e) t) := by
        have := Real.sin_sq_add_cos_sq ((rv (pl m p a b) col s e).alpha / 2)
        unfold OnC heirPt polar
        rcases ht with rfl | rfl <;> simp only <;> linarith
      have h2 := heir_idx (E := rv (pl m p a b) col s e) hm (z := refl s (pl m p a b j)) (by rw [hoe]; rfl)
      rw [idx_refl, idx_num (I.num F hs e)] at h2
      rcases I.good j hj with h | h
      · exact h.2.2.1.ne' h2
      · exact h.1 ((onC_frame hs _).1 (by rw [hoe]; exact h1))
    have hbody : ∀ j, j ∈ body a b ↔ j ≠ a' ∧ j ≠ b' := fun j => by
      rcases hf with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · exact mem_body
      · exact mem_body.trans and_comm
    by_cases hia : i = a'
    · rw [ite_eq_right fun h : Top R col a b p i => ((hbody i).1 h.1).1 hia, hia]
      exact rule3_left H' (hno a' _ (Or.inr rfl))
    by_cases hib : i = b'
    · rw [ite_eq_right fun h : Top R col a b p i => ((hbody i).1 h.1).2 hib, hib]
      exact rule3_right H' (hno b' _ (Or.inl rfl))
    have hi := (hbody i).2 ⟨hia, hib⟩
    have hL := I.legit F hs hi
    have hL' : LegalAt (flip s (p a')) (flip s (p b')) (flip s (p i))
        (InnerPoint.allOthers (fun j => flip s (p j)) col i) := by
      unfold LegalAt
      rw [viewAt_all (fun j => flip s (p j)) a' b' i, hch i, propext (apart_iff hs I.diam I.inj hun i)]; exact hL
    have hcl := clean_all (col := col) H' i
    have hbl := H'.below i hia hib
    have hcirc : OnC (unitOf p a b i) ↔ OnCirc (flip s (p a')) (flip s (p b')) (flip s (p i)) := by
      rw [← unit_onC H'.left, ← onC_frame hs (unitOf p a b i), ← hun i]; rfl
    have hk : 1 < (rv (pl m p a b) col s i).k := by rw [world_k U]; exact two_card F.two
    by_cases hC : OnC (pl m p a b i)
    · refine (circle_all H' hia hib (hcirc.1 ((pl_onC hm I.diam hi).1 hC))).trans ?_
      unfold circleRule3
      rw [ite_eq_left ⟨hcl.1, Or.inr ⟨hcl, hL'⟩⟩, viewAt_all (fun j => flip s (p j)) a' b' i, hch i,
        propext (apart_iff hs I.diam I.inj hun i), act_last hm hk hL (no_arc U hs (I.num F hs i) I.good hi),
        I.goIn_eq F hs hi hC]
      by_cases hT : Top R col a b p i
      · rw [ite_eq_left hT, ite_eq_left hT]
        show diveTo m _ _ _ (insert _ _) _ = _
        have hW : insert (flip s (p i)) ((InnerPoint.allOthers (fun j => flip s (p j)) col i).image Prod.fst) =
            (Finset.univ.image p).image (flip s) := by
          ext x
          rw [Finset.mem_insert, InnerPoint.mem_pos, Finset.image_image, Finset.mem_image]
          constructor
          · rintro (rfl | ⟨j, -, h⟩)
            · exact ⟨i, Finset.mem_univ _, rfl⟩
            · exact ⟨j, Finset.mem_univ _, h⟩
          · rintro ⟨j, -, h⟩
            by_cases e : j = i
            · exact Or.inl (by rw [← h, e]; rfl)
            · exact Or.inr ⟨j, e, h⟩
        rw [hW]
        unfold place
        rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · have e : flip 1 = id := funext Distinct.flip_id
          rw [e, Finset.image_id]; rfl
        · exact diveTo_flip I.diam.level (I.off_axis hC hi) _
      · rw [ite_eq_right hT, ite_eq_right hT]; rfl
    · rw [ite_eq_right fun h : Top R col a b p i => hC h.2.1]
      refine (mid_all H' hia hib).trans ?_
      unfold midRule3
      rw [ite_eq_right (not_not.2 ⟨H'.level, H'.left⟩), ite_eq_right hbl.1.ne, ite_eq_right (not_lt.2 hbl.1.le),
        ite_eq_right fun h => hC ((pl_onC hm I.diam hi).2 (hcirc.2 h))]
      unfold looseRule3
      refine ite_eq_left ⟨hcl, hbl.2, ?_, hL'⟩
      rw [viewAt_all (fun j => flip s (p j)) a' b' i, ← chart_k, hch i]; exact hk
  have e : destOf revisedThree col s p i =
      flip s (rule3 (flip s (p i)) (globalView col (fun j => flip s (p j)) i)) := by
    unfold destOf; rw [view_flip hs]; rfl
  rw [e, view_all I.sees hs, key, flip_flip hs]

theorem step_eq (σ : Set (Fin n)) {s : Fin n → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) : revStep3 n m col σ s p =
    fun i => if i ∈ σ ∧ Top R col a b p i then place R col a b p i else p i := by
  funext i
  show stepOf revisedThree col σ s p i = _
  unfold stepOf
  by_cases h : i ∈ σ
  · rw [ite_eq_left h, I.dest_eq F (hs i)]
    exact if_congr ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩ rfl rfl
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.1]

end Phase

/-! ### One step -/

namespace Phase

variable (F : Fix R col a b) (I : Phase R col a b p)
include F I

/-- What the dive of a `Top` robot guarantees. -/
theorem lands (hT : Top R col a b p i) :
    Landed (p a) (p b) (Finset.univ.image p) (rad R col a i) (place R col a b p i) ∧ rad R col a i < 1 := by
  obtain ⟨hi, hC, hlt, -⟩ := id hT
  obtain ⟨ia, ib⟩ := mem_body.1 hi
  have hg := (I.good i hi).resolve_right fun h => h.1 hC
  have hbl := I.diam.below i ia ib
  have hO : OnCirc (p a) (p b) (p i) := (unit_onC I.diam.left).1 ((pl_onC F.hm I.diam hi).1 hC)
  have hch : chart (viewAt (p a) (p b) (p i) (InnerPoint.allOthers p col i)) = rv (pl m p a b) col 1 i := by
    obtain ⟨a', b', hf, -, -, hch⟩ := frame (col := col) F.hm I.diam I.inj (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)
    simp only [Distinct.flip_id] at hch
    rcases hf with ⟨-, rfl, rfl⟩ | ⟨h, -⟩
    · rw [viewAt_all]; exact hch i
    · norm_num at h
  have hn := I.num F (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) i
  have hsec : (rv (pl m p a b) col 1 i).sect ((rv (pl m p a b) col 1 i).idx (rv (pl m p a b) col 1 i).me) =
      Codes.number col (col a) (col i) := by
    show (rv (pl m p a b) col 1 i).sect ((rv (pl m p a b) col 1 i).idx (refl 1 (pl m p a b i))) = _
    rw [idx_refl, idx_num hn, sect_num hn]; exact hg.2.2.2.2
  have hL := I.legit F (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) hi
  have hU : (rv (pl m p a b) col 1 i).MeU := by
    by_contra h
    have h1 := I.goIn_eq F (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) hi hC
    unfold goIn3 at h1
    rw [ite_eq_right fun h' => h h'.1, ite_eq_left hT] at h1
    cases h1
  have hS := dive_strip (z := p i) (g := Ap p a b) F.hm I.diam.left (InnerPoint.allOthers p col i)
    (by rw [hch]; exact hL) (by rw [hch]; exact hU)
  rw [hch, hsec, I.num_k F] at hS
  obtain ⟨r0, r1, hin⟩ := hS
  have hW : insert (p i) ((InnerPoint.allOthers p col i).image Prod.fst) = Finset.univ.image p := by
    ext x
    rw [Finset.mem_insert, InnerPoint.mem_pos, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨j, -, h⟩)
      · exact ⟨i, Finset.mem_univ _, rfl⟩
      · exact ⟨j, Finset.mem_univ _, h⟩
    · rintro ⟨j, -, h⟩
      by_cases e : j = i
      · exact Or.inl (by rw [← h, e])
      · exact Or.inr ⟨j, e, h⟩
  have h := landed (S := (InnerPoint.allOthers p col i).image Prod.fst) F.hm I.diam.left
    (InnerPoint.mem_pos.2 ⟨a, ia.symm, rfl⟩) (InnerPoint.mem_pos.2 ⟨b, ib.symm, rfl⟩) hO hbl.1 r0 r1 hin
  rw [hW] at h
  refine ⟨h, ?_⟩
  have hk : (0 : ℝ) < R.k := by exact_mod_cast (Nat.zero_le _).trans_lt hlt
  unfold rad
  rw [div_lt_one hk]; exact_mod_cast hlt

/-- **Two robots that may dive at once are at mirror places**, and so are the ends of their dives. -/
theorem tops_mirror (hi : Top R col a b p i) (hj : Top R col a b p j) (hij : i ≠ j) :
    p j = mir (p a) (p b) (p i) ∧ place R col a b p j = mir (p a) (p b) (place R col a b p i) := by
  have h2 : (pl m p a b i).2 = (pl m p a b j).2 :=
    le_antisymm (hj.2.2.2 i hi.1 hi.2.1 hi.2.2.1) (hi.2.2.2 j hj.1 hj.2.1 hj.2.2.1)
  have hR := I.diam.radius_pos.ne'
  have hm : p j = mir (p a) (p b) (p i) := by
    have c1 : (pl m p a b i).1 ^ 2 + (pl m p a b i).2 ^ 2 = 1 := hi.2.1
    have c2 : (pl m p a b j).1 ^ 2 + (pl m p a b j).2 ^ 2 = 1 := hj.2.1
    have hsq : ((pl m p a b j).1 - (pl m p a b i).1) * ((pl m p a b j).1 + (pl m p a b i).1) = 0 := by
      rw [h2] at c1; linarith
    rcases mul_eq_zero.1 hsq with h | h
    · exact absurd (I.inj (cp_inj F.hm I.diam.left (Prod.ext (by linarith) h2 : pl m p a b i = pl m p a b j))) hij
    · refine cp_inj (D := numV n m) F.hm I.diam.left ?_
      have e : Program.unit (p a) (p b) (mir (p a) (p b) (p i)) = refl (-1) (Program.unit (p a) (p b) (p i)) := by
        refine Prod.ext ?_ ?_
        · simp only [Program.unit, InnerPoint.refl, mir, Matrix.cons_val_zero]; ring
        · simp only [Program.unit, InnerPoint.refl, mir, Matrix.cons_val_one, Matrix.cons_val_zero]
      have e' : cp (numV n m) (p a) (p b) (mir (p a) (p b) (p i)) = refl (-1) (pl m p a b i) := by
        unfold cp; rw [e, bend_refl]; rfl
      rw [e']
      refine Prod.ext ?_ h2.symm
      show (pl m p a b j).1 = -1 * (pl m p a b i).1
      linarith
  refine ⟨hm, ?_⟩
  have g1 := (I.good i hi.1).resolve_right fun h => h.1 hi.2.1
  have g2 := (I.good j hj.1).resolve_right fun h => h.1 hj.2.1
  have hr : rad R col a j = rad R col a i := by
    unfold rad
    rw [← g1.2.2.2.2, ← g2.2.2.2.2, idx_snd (E := R) h2]
  unfold place
  rw [hr, hm, diveTo_mir (I.off_axis hi.2.1 hi.1)]

/-- **The invariant is kept**, if the robots of `M`, all of them `Top`, dive.  That the new places are distinct is
`keepsDistinct_revStep3`. -/
theorem keep {M : Fin n → Prop} [DecidablePred M] (hM : ∀ i, M i → Top R col a b p i)
    (hq : Function.Injective fun i => if M i then place R col a b p i else p i) :
    Phase R col a b fun i => if M i then place R col a b p i else p i := by
  have hL := fun i hi => I.lands F (hM i hi)
  have hmem : ∀ x, p x ∈ Finset.univ.image p := fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)
  -- two divers: one level, two columns; and there are no three
  have two : ∀ i j, M i → M j → i ≠ j → place R col a b p j 1 = place R col a b p i 1 ∧
      place R col a b p j 0 ≠ place R col a b p i 0 := fun i j hi hj hij => by
    have h := (I.tops_mirror F (hM i hi) (hM j hj) hij).2
    have hs := (hL i hi).1.side
    rw [h]
    simp only [mir, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ⟨trivial, fun h' => hs (by linarith)⟩
  have three : ∀ i j l, M i → M j → M l → i ≠ j → i ≠ l → j = l := fun i j l hi hj hl h1 h2 =>
    I.inj ((I.tops_mirror F (hM i hi) (hM j hj) h1).1.trans (I.tops_mirror F (hM i hi) (hM l hl) h2).1.symm)
  generalize hqd : (fun i => if M i then place R col a b p i else p i) = q at hq ⊢
  have qM : ∀ i, M i → q i = place R col a b p i := fun i h => by rw [← hqd]; exact ite_eq_left h
  have qN : ∀ i, ¬ M i → q i = p i := fun i h => by rw [← hqd]; exact ite_eq_right h
  have ea : q a = p a := qN a fun h => (mem_body.1 (hM a h).1).1 rfl
  have eb : q b = p b := qN b fun h => (mem_body.1 (hM b h).1).2 rfl
  have hR := I.diam.radius_pos
  have hr0 : ∀ i, 0 ≤ rad R col a i := fun i => by unfold rad; positivity
  have H : Diam q a b := by
    refine ⟨by rw [ea, eb]; exact I.diam.level, by rw [ea, eb]; exact I.diam.left, fun i ia ib => ?_⟩
    rw [ea, eb]
    by_cases h : M i
    · rw [qM i h]
      refine ⟨(hL i h).1.low, ?_⟩
      show _ ≤ _
      rw [(hL i h).1.circ, mul_pow]
      have := pow_le_one₀ (n := 2) (hr0 i) (hL i h).2.le
      nlinarith [sq_nonneg (radius (p a) (p b))]
    · rw [qN i h]; exact I.diam.below i ia ib
  have hun : ∀ i, unitOf q a b i = Program.unit (p a) (p b) (q i) := fun i => by unfold unitOf; rw [ea, eb]
  have hpl : ∀ i, ¬ M i → pl m q a b i = pl m p a b i := fun i h => by unfold pl; rw [ea, eb, qN i h]
  -- a robot that has dived is on its own semicircle
  have hin : ∀ i, M i → ¬ OnC (pl m q a b i) ∧ (pl m q a b i).1 ^ 2 + (pl m q a b i).2 ^ 2 = rad R col a i ^ 2 :=
    fun i h => by
      have h1 : (unitOf q a b i).1 ^ 2 + (unitOf q a b i).2 ^ 2 = rad R col a i ^ 2 := by
        rw [hun i, qM i h]
        simp only [Program.unit]
        rw [div_pow, div_pow, ← add_div, (hL i h).1.circ, mul_pow, mul_div_cancel_right₀ _ (pow_pos hR 2).ne']
      have h2 : ¬ OnC (unitOf q a b i) := fun h' => by
        have h' : (unitOf q a b i).1 ^ 2 + (unitOf q a b i).2 ^ 2 = 1 := h'
        rw [h1] at h'
        have := pow_lt_one₀ (hr0 i) (hL i h).2 two_ne_zero
        exact this.ne h'
      rw [pl_inside h2]; exact ⟨h2, h1⟩
  refine ⟨H, hq, (ap_iff H).2 ?_, fun j hj => ?_, ?_⟩
  · -- general position
    have A := (ap_iff I.diam).1 I.apart
    have rot : ∀ x y z : P, turn x y z = turn y z x := fun x y z => by unfold turn; ring
    have swp : ∀ x y z : P, turn x y z = -turn y x z := fun x y z => by unfold turn; ring
    -- a level line through two divers meets no third robot
    have lev : ∀ i j x, M i → M j → i ≠ j → ¬ M x → turn (place R col a b p i) (place R col a b p j) (p x) ≠ 0 := by
      intro i j x hi hj hij hx h
      obtain ⟨t1, t2⟩ := two i j hi hj hij
      unfold turn at h
      rw [t1, sub_self, zero_mul, sub_zero] at h
      rcases mul_eq_zero.1 h with h | h
      · exact t2 (by linarith)
      · exact (hL i hi).1.level _ (hmem x) (by linarith)
    intro x y hx hyx
    rw [ea, eb] at hx
    by_cases mx : M x
    · rw [qM x mx]
      have Lx := (hL x mx).1
      by_cases my : M y
      · rw [qM y my]
        refine ⟨(two x y mx my hyx.symm).2, fun y' h1 h2 => ?_⟩
        have my' : ¬ M y' := fun h => h2 (three x y y' mx my h hyx.symm h1.symm)
        rw [qN y' my']; exact lev x y y' mx my hyx.symm my'
      · rw [qN y my]
        refine ⟨Lx.column _ (hmem y), fun y' h1 h2 => ?_⟩
        by_cases my' : M y'
        · rw [qM y' my', ← rot]; exact lev y' x y my' mx h1 my
        · rw [qN y' my', rot]; exact Lx.line _ (hmem y) _ (hmem y') (I.inj.ne h2)
    · rw [qN x mx] at hx ⊢
      by_cases my : M y
      · rw [qM y my]
        refine ⟨((hL y my).1.column _ (hmem x)).symm, fun y' h1 h2 => ?_⟩
        by_cases my' : M y'
        · rw [qM y' my', rot]; exact lev y y' x my my' h2 mx
        · rw [qN y' my', ← rot]; exact (hL y my).1.line _ (hmem y') _ (hmem x) (I.inj.ne h1)
      · rw [qN y my]
        refine ⟨(A x y hx hyx).1, fun y' h1 h2 => ?_⟩
        by_cases my' : M y'
        · rw [qM y' my']; exact (hL y' my').1.line _ (hmem x) _ (hmem y) (I.inj.ne hyx.symm)
        · rw [qN y' my']; exact (A x y hx hyx).2 y' h1 h2
  · -- final kinds of places
    by_cases h : M j
    · exact Or.inr ⟨(hin j h).1, (hM j h).2.2.1, (hin j h).2⟩
    · unfold ThreeWaiting.Good; rw [hpl j h]; exact I.good j hj
  · -- somebody inside or marked
    by_cases h : ∃ i, M i
    · obtain ⟨i, h⟩ := h
      exact Or.inl ⟨i, (hM i h).1, (hin i h).1⟩
    · push Not at h
      simp only [hpl _ (h _)]
      exact I.some

end Phase

/-- The number of robots between the ends that are on the semicircle. -/
def onCount (m : ℕ) (a b : Fin n) (p : Config n) : ℕ := ((body a b).filter fun j => OnC (pl m p a b j)).card

theorem onCount_lt (a b : Fin n) (p : Config n) : onCount m a b p < n := by
  have h : (body a b).filter (fun j => OnC (pl m p a b j)) ⊂ Finset.univ :=
    (Finset.ssubset_univ_iff).2 fun h => (mem_body.1 (Finset.mem_filter.1 (h ▸ Finset.mem_univ a)).1).1 rfl
  have := Finset.card_lt_card h
  rwa [Finset.card_univ, Fintype.card_fin] at this

/-- **One round of the end phase**: the invariant is kept, no robot returns to the semicircle, and if some robot moves then
fewer are on it. -/
theorem Phase.step (F : Fix R col a b) (I : Phase R col a b p) (σ : Set (Fin n)) {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) : Phase R col a b (revStep3 n m col σ s p) ∧
      onCount m a b (revStep3 n m col σ s p) ≤ onCount m a b p ∧
      (revStep3 n m col σ s p ≠ p → onCount m a b (revStep3 n m col σ s p) < onCount m a b p) := by
  have hq := keepsDistinct_revStep3 n m col F.twice σ s p hs I.inj
  rw [I.step_eq F σ hs] at hq ⊢
  have K := I.keep F (M := fun i => i ∈ σ ∧ Top R col a b p i) (fun i h => h.2) hq
  have ea : ¬ (a ∈ σ ∧ Top R col a b p a) := fun h => (mem_body.1 h.2.1).1 rfl
  have eb : ¬ (b ∈ σ ∧ Top R col a b p b) := fun h => (mem_body.1 h.2.1).2 rfl
  have hN : ∀ i, ¬ (i ∈ σ ∧ Top R col a b p i) →
      pl m (fun i => if i ∈ σ ∧ Top R col a b p i then place R col a b p i else p i) a b i = pl m p a b i := fun i h => by
    unfold pl; simp only [ite_eq_right ea, ite_eq_right eb, ite_eq_right h]
  have hsub : (body a b).filter (fun j => OnC (pl m
      (fun i => if i ∈ σ ∧ Top R col a b p i then place R col a b p i else p i) a b j)) ⊆
      (body a b).filter fun j => OnC (pl m p a b j) := fun j hj => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
    refine Finset.mem_filter.2 ⟨h1, ?_⟩
    by_cases h : j ∈ σ ∧ Top R col a b p j
    · exact h.2.2.1
    · rwa [hN j h] at h2
  refine ⟨K, Finset.card_le_card hsub, fun hne => Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ?_)⟩
  obtain ⟨i, hi⟩ : ∃ i, i ∈ σ ∧ Top R col a b p i := by
    by_contra h
    push Not at h
    exact hne (funext fun i => ite_eq_right fun h' => h i h'.1 h'.2)
  refine ⟨i, Finset.mem_filter.2 ⟨hi.2.1, hi.2.2.1⟩, fun h => ?_⟩
  -- the new place is inside
  have h1 := (Finset.mem_filter.1 h).2
  have L := (I.lands F hi.2)
  have h2 := (unit_onC K.diam.left).1 ((pl_onC F.hm K.diam hi.2.1).1 h1)
  simp only [ite_eq_right ea, ite_eq_right eb, ite_eq_left hi] at h2
  unfold OnCirc at h2
  rw [L.1.circ, mul_pow] at h2
  have hR := pow_pos I.diam.radius_pos 2
  have := pow_lt_one₀ (by unfold rad; positivity : 0 ≤ rad R col a i) L.2 two_ne_zero
  nlinarith

/-! ### The start: nobody is hidden in `Last3` -/

/-- The ends in the chart are the ends. -/
theorem chart_sameEnds (hm : 0 < m) {D : View m} (h : (chart D).SameEnds) : D.SameEnds := by
  have key : ∀ (e : ℝ × ℝ) (c : Fin m), e.2 = 0 → (e, c) ∈ (chart D).seen → (e, c) ∈ D.seen := by
    intro e c he h
    obtain ⟨o, ho, h1⟩ := Finset.mem_image.1 h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h1
    simp only at h1 h2
    have h3 : bend (warp D) e = e := by unfold bend; rw [ite_eq_right fun h => h.2.ne he]
    have h4 : o.1 = e := by rw [← bend_back (D := D) hm o.1, h1, h3]
    rw [← h4, ← h2]; exact ho
  obtain ⟨c, h1, h2⟩ := h
  exact ⟨c, key _ _ rfl h1, key _ _ rfl h2⟩

/-- **A robot with a legal view that sees the left end is between no two robots.** -/
theorem not_between (hm : 0 < m) (H : Diam p a b) (hp : Function.Injective p) {l u v : Fin n} (la : l ≠ a)
    (hL : Legit3 (chartOf col p l) (Apart3 (Revised.viewOf col 1 p l))) (sa : SeesOpaque p l a) (hu : l ≠ u) (hv : l ≠ v)
    (su : SeesOpaque p l u) (h : StageInside.Between p u l v) : False := by
  have hE := (StageInside.frame_right H la sa (chart_sameEnds hm hL.1.2.1)).2
  unfold chartOf at hL
  rw [hE] at hL
  obtain ⟨d, d1, d2, d3, d4⟩ := next_behind hp hu hv h
  have ht := (turn_between d4).2.1
  obtain ⟨t, t0, t1, e0, e1⟩ := d4
  exact legal_apart (base_diam H) hp hL (Or.inl rfl) (Or.inr su) (Or.inr d3)
    (seg_in (disc_all H u) (disc_all H d) (hp.ne d1.symm) t0 t1 e0 e1).2 hu.symm d2 d1.symm ht

/-- **In `Last3` everybody sees everybody.** -/
theorem last_sees (hm : 0 < m) (H : Diam p a b) (hp : Function.Injective p)
    (hL : ∀ i, i ≠ a → i ≠ b → Legit3 (chartOf col p i) (Apart3 (Revised.viewOf col 1 p i))) :
    ∀ i j, i ≠ j → SeesOpaque p i j := by
  have hA : ∀ i, i ≠ a → SeesOpaque p i a := by
    intro i _
    by_contra h
    obtain ⟨l, h1, h2, h3, h4⟩ := StageInside.nearest hp fun h' => h (StageInside.sees_symm h')
    obtain ⟨n1, n2⟩ := between_mid (base_diam H) h1.symm h2.symm h3
    exact not_between hm H hp n1 (hL l n1 n2) (StageInside.sees_symm h4) h1 h2 (StageInside.sees_symm h4) h3
  intro i j _
  by_contra h
  obtain ⟨l, h1, h2, h3, h4⟩ := StageInside.nearest hp h
  obtain ⟨n1, n2⟩ := between_mid (base_diam H) h1.symm h2.symm h3
  exact not_between hm H hp n1 (hL l n1 n2) (hA l n1) h1 h2 (StageInside.sees_symm h4) h3

/-- **`Last3` gives the invariant.** -/
theorem last_phase (htw : Twice col) (h2 : TwoColours col) (hp : Function.Injective p) (h : Last3 col p) :
    ∃ (a b : Fin n) (R : View m), Fix R col a b ∧ Phase R col a b p := by
  obtain ⟨a, b, H, hab, hL⟩ := h
  have hm : 0 < m := Fin.pos (col a)
  have hsee := last_sees hm H hp fun i ia ib => (hL i ia ib).1
  have U := pl_world hm H hp htw
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hRn : (rv (pl m p a b) col 1 a).n = n := InnerPoint.viewIn_n U h1 a
  have F : Fix (rv (pl m p a b) col 1 a) col a b := ⟨hm, htw, h2, hab, hRn, world_k U _ _⟩
  -- the views of the frame of sign `1`
  have hV : ∀ i ∈ body a b, Legit3 (rv (pl m p a b) col 1 i) (Ap p a b) ∧
      ¬ ((rv (pl m p a b) col 1 i).Arc (rv (pl m p a b) col 1 i).me ∨ (rv (pl m p a b) col 1 i).arcs.Nonempty) := by
    intro i hi
    obtain ⟨ia, ib⟩ := mem_body.1 hi
    obtain ⟨l1, l2, l3⟩ := hL i ia ib
    obtain ⟨a', b', hf, -, hun, hch⟩ := frame (col := col) hm H hp h1
    have hap := fun a' b' hun => apart_iff (col := col) (a' := a') (b' := b') h1 H hp hun i
    simp only [Distinct.flip_id] at hch hun hap
    rcases hf with ⟨-, rfl, rfl⟩ | ⟨h, -⟩
    swap
    · norm_num at h
    unfold chartOf at l1 l2 l3
    rw [StageInside.viewOf_all H hsee ia ib, hch i] at l1 l2 l3
    rw [propext (hap _ _ hun)] at l1
    refine ⟨l1, ?_⟩
    rintro (h | h)
    · exact l2 h
    · rw [l3] at h; exact Finset.not_nonempty_empty h
  have hn : ∀ i, (rv (pl m p a b) col 1 i).n = (rv (pl m p a b) col 1 a).n := fun i =>
    (show (rv (pl m p a b) col 1 i).n = n from InnerPoint.viewIn_n U h1 i).trans hRn.symm
  have hG : ∀ j ∈ body a b, ThreeWaiting.Good (rv (pl m p a b) col 1 a) (pl m p a b) col a j := by
    intro j hj
    obtain ⟨i, hi, hij, -⟩ := other_mid htw h2 hab j
    refine legit_places U hRn F.k_eq h1 hi (hV i hi).1 (fun x hx hxi hA => (hV i hi).2 (Or.inr ⟨(refl 1 (pl m p a b x), col x),
      Finset.mem_filter.2 ⟨(w_others U h1).2 ⟨x, hx, hxi, rfl⟩, ?_⟩⟩)) j hj hij.symm
    rw [arc_refl h1, arc_num (hn i)]; exact hA
  obtain ⟨i, hi, -, -⟩ := other_mid htw h2 hab a
  refine ⟨a, b, _, F, H, hp, (hV i hi).1.2.2.1, hG, ?_⟩
  have hE := (hV i hi).1.2.2.2
  rw [ite_eq_right (hV i hi).2] at hE
  have hmk : ∀ x, (rv (pl m p a b) col 1 i).mark x = (rv (pl m p a b) col 1 a).mark x := fun x => by
    unfold View.mark View.off; rw [I_num (hn i), hn i, world_k U, world_k U]
  rcases hE with ⟨o, ho⟩ | h | ⟨o, ho, h⟩ | ⟨-, h⟩
  · obtain ⟨ho, hC⟩ := Finset.mem_filter.1 ho
    obtain ⟨j, hj, -, rfl⟩ := (w_others U h1).1 (Finset.mem_filter.1 ho).1
    exact Or.inl ⟨j, hj, fun h => hC ((onC_frame h1 _).2 h)⟩
  · exact Or.inl ⟨i, hi, fun h' => h ((onC_frame h1 _).2 h')⟩
  · obtain ⟨j, hj, -, rfl⟩ := (w_others U h1).1 (Finset.mem_filter.1 (Finset.mem_filter.1 ho).1).1
    rw [idx_refl, idx_num (hn i), hmk] at h
    exact Or.inr ⟨j, hj, h⟩
  · change 0 < (rv (pl m p a b) col 1 i).mark ((rv (pl m p a b) col 1 i).idx (refl 1 (pl m p a b i))) at h
    rw [idx_refl, idx_num (hn i), hmk] at h
    exact Or.inr ⟨i, hi, h⟩

/-! ### The lemma -/

/-- **Lemma 6 for the third revision**, with the constant `1`: from the end phase the final configuration is reached
within `n` epochs. -/
theorem lemma6R_one : Lemma6R revStep3 1 := by
  refine leadsTo_of_potential fun n m col σ p hr t ⟨h2, hL⟩ => ?_
  obtain ⟨a, b, R, F, I0⟩ := last_phase hr.twice h2 (hr.inj t) hL
  have I : ∀ r, t ≤ r → Phase R col a b (p r) := fun r h => by
    induction r, h using Nat.le_induction with
    | base => exact I0
    | succ r _ ih => obtain ⟨s, hs, e⟩ := hr.step r; rw [e]; exact (ih.step F (σ r) hs).1
  have mono : ∀ r u, t ≤ r → r ≤ u → onCount m a b (p u) ≤ onCount m a b (p r) := fun r u h h' => by
    induction u, h' using Nat.le_induction with
    | base => exact le_rfl
    | succ u hu ih => obtain ⟨s, hs, e⟩ := hr.step u; rw [e]; exact ((I u (h.trans hu)).step F (σ u) hs).2.1.trans ih
  refine ⟨fun r => onCount m a b (p r), by rw [one_mul]; exact onCount_lt a b _, fun s u hts hu hnd => ?_⟩
  obtain ⟨i, hi⟩ := waiting_revStep3 n m col (p s) hr.twice (hr.inj s) (hnd s le_rfl hu.1)
  obtain ⟨r, hsr, hru, hir⟩ := hu.2 i
  show onCount m a b (p u) < onCount m a b (p s)
  by_cases e : p r = p s
  · obtain ⟨f, hf, h⟩ := hr.step r
    refine (mono (r + 1) u (by omega) hru).trans_lt (lt_of_lt_of_le ?_ (mono s r hts hsr))
    rw [h]
    refine ((I r (hts.trans hsr)).step F (σ r) hf).2.2 fun h' => hi (σ r) f hf hir ?_
    rw [← e]; exact congrFun h' i
  · -- some round before `r` has changed the configuration
    refine (mono r u (hts.trans hsr) hru.le).trans_lt ?_
    clear hir hru
    induction r, hsr using Nat.le_induction with
    | base => exact absurd rfl e
    | succ r hsr ih =>
      obtain ⟨f, hf, h⟩ := hr.step r
      have K := (I r (hts.trans hsr)).step F (σ r) hf
      by_cases e' : p r = p s
      · rw [h, ← e']
        exact K.2.2 fun h' => e (by rw [h, h', e'])
      · exact (mono r (r + 1) (hts.trans hsr) (Nat.le_succ r)).trans_lt (ih e')

/-- **The statement of the task**: `Lemma6R revStep3` holds with some constant. -/
theorem exists_lemma6R_revStep3 : ∃ c, Lemma6R revStep3 c := ⟨1, lemma6R_one⟩


/-! ### The hypotheses can hold, with two colours -/

/-- **The invariant gives `Last3` back.** -/
theorem Phase.last (F : Fix R col a b) (I : Phase R col a b p) : Last3 col p := by
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  refine ⟨a, b, I.diam, F.ends, fun i ia ib => ?_⟩
  have hi := mem_body.2 ⟨ia, ib⟩
  obtain ⟨a', b', hf, -, hun, hch⟩ := frame (col := col) F.hm I.diam I.inj h1
  have hap := fun a' b' hun => apart_iff (col := col) (a' := a') (b' := b') h1 I.diam I.inj hun i
  simp only [Distinct.flip_id] at hch hun hap
  rcases hf with ⟨-, rfl, rfl⟩ | ⟨h, -⟩
  swap
  · norm_num at h
  have hna := no_arc (pl_world F.hm I.diam I.inj F.twice) h1 (I.num F h1 i) I.good hi
  unfold chartOf
  rw [StageInside.viewOf_all I.diam I.sees ia ib, hch i, propext (hap _ _ hun)]
  exact ⟨I.legit F h1 hi, fun h => hna (Or.inl h), Finset.not_nonempty_iff_eq_empty.1 fun h => hna (Or.inr h)⟩

/-- A `Top` robot exists only in a state that is not final. -/
theorem Phase.not_done (F : Fix R col a b) (I : Phase R col a b p) (hT : Top R col a b p i) :
    ¬ Done revStep3 n m col p := fun h => by
  have h1 := congrFun (h.2 Set.univ (fun _ => 1) fun _ => Or.inl rfl) i
  rw [I.step_eq F Set.univ fun _ => Or.inl rfl] at h1
  simp only [Set.mem_univ, true_and, ite_eq_left hT] at h1
  exact (I.lands F hT).1.column (p i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (by rw [h1])

/-- The place of the last robot of `wit`: the first grid point of the right half. -/
def witZ : ℝ × ℝ := bend (warp (numV 4 2)) ((numV 4 2).grid 1 1)

/-- **Four robots of two colours in the end phase**: the ends have colour `0`, one robot of colour `1` is inside, and
the other one is still on the semicircle, on the first slot of its sector. -/
def wit : Config 4 := ![!₂[-1, 0], !₂[1, 0], !₂[-3/10, -2/5], !₂[witZ.1, witZ.2]]

/-- The colours of `wit`. -/
def witCol : Fin 4 → Fin 2 := ![0, 0, 1, 1]

theorem wit_I : (numV 4 2).I = 16 := by
  unfold View.I; rw [numV_n (by norm_num) (by norm_num)]

theorem witZ_spec : OnC witZ ∧ witZ.2 < 0 ∧ 0 ≤ witZ.1 ∧ witZ.1 < 2 / 5 ∧
    bend (unwarp (numV 4 2)) witZ = (numV 4 2).grid 1 1 := by
  have h2 : 0 < 2 := by norm_num
  have hT := target_grid (E := numV 4 2) h2 (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) (f := 1) le_rfl
    (by rw [wit_I]; norm_num)
  have ha := alpha_pos (D := numV 4 2) h2
  have hg := (grid_ang (D := numV 4 2) h2 (i := 1) (by rw [wit_I]; norm_num)).2
  have hc := grid_cos (D := numV 4 2) (i := 1) (by rw [wit_I]; norm_num)
  rw [Nat.cast_one, one_mul] at hg hc
  have hs : 0 < Real.sin (numV 4 2).alpha := Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
  have e1 : (numV 4 2).grid 1 1 = polar 1 (numV 4 2).alpha 1 := by unfold View.grid; rw [Nat.cast_one, one_mul]
  have e2 : side (polar 1 (numV 4 2).alpha 1) = 1 := by unfold side polar; simp only; rw [ite_eq_left (by linarith)]
  have e : witZ = polar 1 (warp (numV 4 2) (numV 4 2).alpha) 1 := by
    unfold witZ
    rw [e1]
    unfold bend
    rw [ite_eq_left ⟨by rw [← e1]; exact grid_onC (Or.inl rfl) 1, by simp only [polar]; linarith⟩, e2]
    congr 2
    simp only [polar, one_mul, neg_neg]
    exact Real.arcsin_sin (by linarith) hg
  have hw := warp_low (D := numV 4 2) h2 (t := (numV 4 2).alpha) (by linarith) hg
  have h1 : witZ.1 = Real.cos (warp (numV 4 2) (numV 4 2).alpha) := by rw [e]; simp [polar]
  obtain ⟨hb, hb'⟩ := target_bend (D := numV 4 2) h2 hT
  refine ⟨?_, ?_, by rw [h1]; exact hw.1, by rw [h1]; have := hw.2; norm_num at this ⊢; exact this, hb'⟩
  · rw [e]; exact InnerPoint.polar_sq (Or.inl rfl) _ 1 |>.trans (one_pow 2)
  · obtain ⟨e', he, q, q0, q1, hq⟩ := hb
    change witZ = _ at hq
    rw [hq]
    simp only [polar, one_mul]
    linarith [Real.sin_pos_of_pos_of_lt_pi q0 (by linarith [Real.pi_pos])]

theorem wit_mid : midX (wit 0) (wit 1) = 0 ∧ radius (wit 0) (wit 1) = 1 := by
  constructor
  · simp [midX, wit]
  · simp only [radius, wit]; norm_num

theorem wit_unit (i : Fin 4) : unitOf wit 0 1 i = (wit i 0, wit i 1) := by
  unfold unitOf Program.unit
  rw [wit_mid.1, wit_mid.2]
  simp [wit]

theorem wit_diam : Diam wit 0 1 := by
  obtain ⟨h1, h2, -, -, -⟩ := witZ_spec
  have h1 : witZ.1 ^ 2 + witZ.2 ^ 2 = 1 := h1
  refine ⟨by simp [wit], by simp [wit], fun i h0 h1' => ?_⟩
  unfold InDisc
  rw [wit_mid.1, wit_mid.2]
  fin_cases i
  · exact absurd rfl h0
  · exact absurd rfl h1'
  · constructor <;> simp [wit] <;> norm_num
  · refine ⟨by simpa [wit] using h2, ?_⟩
    simp only [wit]; simp; linarith

theorem wit_inj : Function.Injective wit := by
  obtain ⟨-, h2, h3, h4, -⟩ := witZ_spec
  intro i j h
  have e0 := congrArg (fun q : P => q 0) h
  have e1 := congrArg (fun q : P => q 1) h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [wit] at e0 e1 <;> linarith)

theorem wit_twice : Twice witCol := by unfold Twice witCol; decide

theorem wit_two : TwoColours witCol := ⟨0, 2, by decide⟩

/-- The reference view of `wit`. -/
def witR : View 2 := rv (pl 2 wit 0 1) witCol 1 0

theorem wit_fix : Fix witR witCol 0 1 := by
  have U := pl_world (by norm_num) wit_diam wit_inj wit_twice
  exact ⟨by norm_num, wit_twice, wit_two, rfl, InnerPoint.viewIn_n U (Or.inl rfl) 0, world_k U _ _⟩

theorem wit_number : (Finset.univ.image witCol).card = 2 ∧ Codes.number witCol (witCol 0) (witCol 2) = 1 ∧
    Codes.number witCol (witCol 0) (witCol 3) = 1 := by
  refine ⟨by decide, ?_, ?_⟩ <;> · unfold Codes.number; decide

theorem wit_pl3 : pl 2 wit 0 1 3 = (numV 4 2).grid 1 1 := by
  rw [← witZ_spec.2.2.2.2]
  show bend _ (unitOf wit 0 1 3) = _
  rw [wit_unit]; rfl

theorem wit_out2 : ¬ OnC (unitOf wit 0 1 2) := by
  rw [wit_unit]; unfold OnC; simp only [wit]; simp; norm_num

theorem wit_good3 : OnC (pl 2 wit 0 1 3) ∧ ¬ witR.Arc (pl 2 wit 0 1 3) ∧ witR.idx (pl 2 wit 0 1 3) = 1 := by
  have hn : witR.n = (numV 4 2).n := wit_fix.n_eq.trans (numV_n (by norm_num) (by norm_num)).symm
  have hC : OnC ((numV 4 2).grid 1 1) := grid_onC (Or.inl rfl) 1
  rw [wit_pl3, arc_num hn, idx_num hn]
  refine ⟨hC, fun h => ?_, idx_grid 1 one_pos (by rw [wit_I]; norm_num)⟩
  have h2 := h.2
  have ha := alpha_pos (D := numV 4 2) (by norm_num)
  have hp : (numV 4 2).alpha = Real.pi / 32 := by unfold View.alpha; rw [wit_I]; norm_num
  have e : ((numV 4 2).grid 1 1).2 = -Real.sin ((numV 4 2).alpha) := by simp [View.grid, polar]
  rw [e, wit_I] at h2
  have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := (numV 4 2).alpha) (y := (((16 : ℕ) : ℝ) - 1) * (numV 4 2).alpha)
    (by linarith [Real.pi_pos]) (by rw [hp]; push_cast; linarith [Real.pi_pos]) (by push_cast; linarith)
  linarith

theorem wit_phase : Phase witR witCol 0 1 wit := by
  obtain ⟨z1, z2, z3, z4, -⟩ := witZ_spec
  have z1 : witZ.1 ^ 2 + witZ.2 ^ 2 = 1 := z1
  have z5 : witZ.2 < -9 / 10 := by nlinarith
  have hb : ∀ j ∈ body (0 : Fin 4) 1, j = 2 ∨ j = 3 := by unfold body; decide
  obtain ⟨n0, n2, n3⟩ := wit_number
  have hk : witR.k = 2 := wit_fix.k_eq.trans n0
  have hn : witR.n = 4 := wit_fix.n_eq
  have p2 : pl 2 wit 0 1 2 = (-3/10, -2/5) := by rw [pl_inside wit_out2, wit_unit]; simp [wit]
  refine ⟨wit_diam, wit_inj, (ap_iff wit_diam).2 fun x y hx hyx => ?_, fun j hj => ?_, Or.inl ⟨2, by unfold body; decide, ?_⟩⟩
  · -- only robot `2` is inside
    have hx2 : x = 2 := by
      by_contra h
      refine hx ((unit_onC wit_diam.left).1 ?_)
      show OnC (unitOf wit 0 1 x)
      rw [wit_unit]
      unfold OnC
      fin_cases x
      · simp [wit]
      · simp [wit]
      · exact absurd rfl h
      · simpa [wit] using z1
    subst hx2
    constructor
    · fin_cases y
      · simp [wit]; norm_num
      · simp [wit]; norm_num
      · exact absurd rfl hyx
      · simp [wit]; linarith
    · intro y' h1 h2 h
      unfold turn at h
      fin_cases y <;> fin_cases y' <;>
        first
        | exact absurd rfl hyx
        | exact absurd rfl h1
        | exact absurd rfl h2
        | (simp [wit] at h; linarith)
  · rcases hb j hj with rfl | rfl
    · refine Or.inr ⟨by rw [p2]; norm_num [OnC], by rw [n2, hk]; norm_num, ?_⟩
      rw [p2, n2, hk]; norm_num
    · obtain ⟨g1, g2, g3⟩ := wit_good3
      refine Or.inl ⟨g1, g2, by rw [g3]; exact one_pos, ?_, ?_⟩
      · rw [g3]; refine Or.inl ⟨le_rfl, ?_, ?_⟩
        · unfold View.I; rw [hn]; norm_num
        · unfold View.off; rw [hn]; norm_num
      · rw [g3, n3]; unfold View.sect; norm_num
  · rw [p2]; norm_num [OnC]

theorem wit_top : Top witR witCol 0 1 wit 3 := by
  refine ⟨by unfold body; decide, wit_good3.1, ?_, fun j hj hC _ => ?_⟩
  · rw [wit_number.2.2, wit_fix.k_eq, wit_number.1]; norm_num
  · have hb : ∀ j ∈ body (0 : Fin 4) 1, j = 2 ∨ j = 3 := by unfold body; decide
    rcases hb j hj with rfl | rfl
    · rw [pl_inside wit_out2] at hC; exact absurd hC wit_out2
    · exact le_rfl

/-- The run from `wit` in which all robots are active in every round and all frames have the sign `1`. -/
def witRun : ℕ → Config 4
  | 0 => wit
  | t + 1 => revStep3 4 2 witCol Set.univ (fun _ => 1) (witRun t)

/-- **Sanity: the hypotheses of `Lemma6R` can hold**, with two colours, in a run of the program and in a state that is
not final: robot `3` of `wit` still has to dive. -/
theorem last3_run : TwoColours witCol ∧ Last3 witCol wit ∧ ¬ Done revStep3 4 2 witCol wit ∧ witRun 0 = wit ∧
    Run revStep3 witCol (fun _ => Set.univ) witRun := by
  refine ⟨wit_two, wit_phase.last wit_fix, wit_phase.not_done wit_fix wit_top, rfl, wit_twice,
    ⟨fun _ => Set.univ_nonempty, fun _ t => ⟨t, le_rfl, trivial⟩⟩, fun t => ?_,
    fun t => ⟨fun _ => 1, fun _ => Or.inl rfl, rfl⟩⟩
  induction t with
  | zero => exact wit_inj
  | succ t ih => exact keepsDistinct_revStep3 4 2 witCol wit_twice _ _ _ (fun _ => Or.inl rfl) ih
end Phase

end
end MobilityMatters.Survey.Separation.Opaque.ThreeInside
