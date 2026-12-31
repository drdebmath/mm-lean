module

public import MobilityMatters.Survey.Separation.Opaque.FiveOutside

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: five robots, a robot outside the disc that is hidden from an end, counted in epochs

Hub task #7392 (continues #7386, `Opaque/FiveOutside.lean`), on **our revised program** (`step5`, fifth revision, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for
[Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; Lemma 3, pp. 18-19).

`Pair (-1) p a b`: `a` (left) and `b` (right) are the two ends, level, all others strictly lower.  The disc is the closed one over the ends, `W` its width.  `FiveOutsideDone p a b e z`: the
end `e` has done its part for `z` (`z` is flat, or at most a third as deep below `e` as it is far from the column of `e`).  `Departure`: an end goes inside in this round.  Any set of
robots may move in one round (SSYNC); an epoch is a stretch of rounds in which each robot is active at least once.

| source | Lean name | status |
|---|---|---|
| the moves that start on the circle: up along it and away from the middle, a dive, a long move | `fiveHidden_circle` | PROVED, hypotheses: `Chooser χ`, distinct places, `Pair`, the robot sees both ends and moves |
| **item (1), first lemma: from the circle a robot goes up, if it sees somebody off the circle** | `fiveHidden_up` | PROVED, the same hypotheses |
| **item (1), second lemma: a dive starts at depth at least `W / 3`** | `fiveHidden_deep` | PROVED, the same hypotheses |
| an end that goes out sees a robot outside the disc | `fiveHidden_outSeen` | PROVED, hypotheses: distinct places, `Pair`, the end goes out |
| a robot that hides somebody outside, or is on one line with an end and a robot in sight, moves when active | `fiveHidden_must` | PROVED, hypotheses: `Chooser χ`, distinct places, `Pair`, it is in the disc and sees both ends |
| the mirror image of a run is a run | `fiveHidden_mirror` | PROVED, hypothesis: `Run` |
| **item (2): one end has done its part for `z`; within 36 epochs the other end has done it, too** | `fiveHidden_other` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 5`, a `Pair` at the start, no `Departure` in these epochs |
| **item (3): neither end has done its part for `z`: some end does its part for some robot within 1817 epochs** | `FiveHiddenWindow.none`, `FiveHiddenWindow.two`, `fiveHidden_window` | PROVED, the same hypotheses (they are the fields of `FiveHiddenWindow`) |
| **within 10902 epochs each end has done its part for each robot** | `fiveHidden_done` | PROVED, the same hypotheses |
| **item (4): five robots, robots outside at any depth: at most 11809 epochs to `Goal3`** | `fiveHidden_epochs` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 5`, a `Pair` at the start, no `Departure` before `Goal3` |
| runs with a `Departure` | no name | OPEN (#7393) |
| `FiveQuietLeaves`, `FiveQuietWides`; Theorem 1, pp. 17-23 | no name here | OPEN |

`fiveHidden_epochs` has no condition on sight.  It does not prove the hypothesis `see` of `fiveOutside_epochs` word for word: a robot can become flat without being seen (by its own
move, or because the other end goes out), and then no end need see it.  It proves what `see` was used for, `FiveSettledRunSoft`, directly.  The constants are not optimised.

## Why it is true

Take epochs in which no end does its part for a new robot.  An active end then sees no robot for which it has not done its part, and such a robot `z` is outside the disc and stays.

**One end, `b`, has done its part for `z`** (`fiveHidden_half`, fewer than 36 epochs).  Then `a` rests, and `z` is steep below `a`: `W` is more than ten times the distance `A` of the columns
of `a` and `z`.  When `a` is active a robot `h` of the disc is on the line from `a` to `z`.  Who is on the line and moves leaves it (`leaves`).  Who comes to it lands on the circle, to the left
of the other robot (`comes`), and after that nobody comes any more (`closes`, `closed`, `shut`).  So at most a few times somebody leaves or comes, and in between six epochs are too many
(`fiveHidden_six`): `h` rests although it is active, so the third robot `w` hides `b` from it, each time; but `w` moves, too, when it is active there, and after its second move it is as deep
as `h` or deeper for good.

**No end has done its part for `z`** (`none`).  If there are two such robots, both ends would be on the line through them (`two`).  Else the two other robots are flat.  After an end went out both
are strictly in the disc, at depth at most `W / 6`.  Such a robot leaves the disc only if it sinks from the column of `z`, and before the next time an end goes out it
comes back to that column only by a long move, after which both are on the circle and none leaves the disc (`FiveHiddenRd.state`; two robots in one column off `z` are the shelf, `FiveHiddenShelf`).  An end goes out only if it sees a robot outside the disc.  So each time the column of `z` has lost
a robot (`rounds`), and an end goes out in at most three rounds.  In between the ends rest, which takes at most 453 epochs (`fiveQuiet_stretch_le`).

At most six pairs of an end and a robot give `6 * 1817 = 10902` epochs, and `fiveOutside_after` gives 907 more.

## What is left, as a flat list

1. Runs in which an end goes inside (`Departure`): #7393.
2. `FiveQuietLeaves` and `FiveQuietWides`, and with them Theorem 1 for our program with five robots.

Before the proof a search for a counterexample ran 102679 random runs (1500-bit arithmetic, not exact): all reached `Goal3`, within 6 epochs.  The proof does not use it.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveHidden

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (Base Loo seg_in)
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveFresh (mid5_sees)
open MobilityMatters.Survey.Separation.Opaque.FiveWaiting (loose5_iff hider5_moves)
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (horiz_all go_deep act_deep)
open MobilityMatters.Survey.Separation.Opaque.FiveLifts hiding horiz_all
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveEndlessRun
open MobilityMatters.Survey.Separation.Opaque.FiveFourWhole
open MobilityMatters.Survey.Separation.Opaque.FiveFourAfter
open MobilityMatters.Survey.Separation.Opaque.FiveSingleBlind
open MobilityMatters.Survey.Separation.Opaque.FiveFirstPair
open MobilityMatters.Survey.Separation.Opaque.FiveCircleFlag
open MobilityMatters.Survey.Separation.Opaque.FiveGoal
open MobilityMatters.Survey.Separation.Opaque.FiveQuiet
open MobilityMatters.Survey.Separation.Opaque.FiveEndMoves
open MobilityMatters.Survey.Separation.Opaque.FiveSettledRun
open MobilityMatters.Survey.Separation.Opaque.FiveOutside

noncomputable section

open Classical

/-! ## The moves that start on the circle -/

section Circle

variable {n m : ℕ} {χ : Choice}

/-- A slide goes away from the middle column. -/
theorem fiveHidden_away {a b z x : P} {t : ℝ} (ht : 0 < t) (e : x 0 - z 0 = away a b z * t) (h : z 0 ≠ midX a b) : 0 < (x 0 - z 0) * (z 0 - midX a b) := by
  rw [e]
  rcases away_cases a b z with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1]
  · have := lt_of_le_of_ne h2 h.symm
    exact mul_pos (by linarith) (by linarith)
  · nlinarith [mul_pos ht (sub_pos.2 h2)]

/-- The step of `slide` is short, too. -/
theorem fiveHidden_slide {a b z : P} {S : Finset P} (hab : a 0 < b 0) (ha : a ∈ S) (hb : b ∈ S) (hz : z ∉ S) (hC : OnCirc a b z) (hlt : z 1 < a 1) :
    OnCirc a b (slide a b z S) ∧ z 1 < slide a b z S 1 ∧ |slide a b z S 0 - z 0| < horiz z S / 3 ∧
      (z 0 ≠ midX a b → 0 < (slide a b z S 0 - z 0) * (z 0 - midX a b)) := by
  obtain ⟨w, hw, e⟩ := fiveQuiet_slide a b z S
  obtain ⟨h1, -⟩ := FourRise.slide_place hab ha hb hz hC hlt hw.1.1 hw.1.2
  refine ⟨by rw [e]; exact h1, (slide_up hab ha hb hz hC hlt).1, ?_⟩
  have h4 := slideStep_pos hab ha hz (RevisedThree.circ_between hab hC hlt).1 hlt
  have h5 : slideStep a b z S ≤ horiz z S / 3 := min_le_left _ _
  have hs : |away a b z| = 1 := by rcases away_cases a b z with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num
  have e0 : slide a b z S 0 - z 0 = away a b z * (w.1 * slideStep a b z S) := by rw [e]; simp only [lower, Matrix.cons_val_zero]; ring
  refine ⟨?_, fiveHidden_away (mul_pos hw.1.1 h4) e0⟩
  rw [e0, abs_mul, hs, one_mul, abs_of_pos (mul_pos hw.1.1 h4)]
  nlinarith [hw.1.1, hw.1.2]

/-- **A dive starts close to the middle column**: within `2 / 5` of the radius. -/
theorem fiveHidden_strip {a b z : P} (hm : 0 < m) (hab : a 0 < b 0) (V : Finset (P × Fin m)) {g : Prop} {r : ℝ}
    (h : act3 (chart (viewAt a b z V)) g = .jump r) : |z 0 - midX a b| < 2 / 5 * radius a b := by
  obtain ⟨hL, hU, -⟩ := act3_jump h
  have hk1 : 1 < (chart (viewAt a b z V)).k := by
    by_contra hk
    unfold act3 at h
    rw [ite_eq_left (not_lt.1 hk)] at h
    cases h
  set D := viewAt a b z V with hD
  set E := chart D with hE
  have hR := radius_pos' hab
  have hkm : E.k ≤ m := k_le E
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  obtain ⟨⟨hC, hA⟩, hsk⟩ := hU
  have hi : 0 < E.idx E.me := hL.1.1.2.2 hC hA
  obtain ⟨i1, i2⟩ := idx_spec hi
  have hal : E.alpha = D.alpha := alpha_num (chart_n hm)
  obtain ⟨s, hs, hp⟩ := InnerPoint.eq_polar hC i2
  have a0 := alpha_pos (D := E) hm
  have ang := grid_ang (D := E) hm i1.le
  have h1 : D.alpha / 2 ≤ E.idx E.me * E.alpha := by
    have : (1 : ℝ) ≤ E.idx E.me := by exact_mod_cast hi
    rw [← hal]; nlinarith
  have hback : Program.unit a b z = bend (warp D) E.me := (bend_back (D := D) hm _).symm
  have hsin : 0 < Real.sin (E.idx E.me * E.alpha) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [ang.2, Real.pi_pos])
  have hx : |(Program.unit a b z).1| < 4 / 5 / m := by
    obtain ⟨c0, c1⟩ := warp_low (D := D) hm h1 ang.2
    have hside : side E.me = s := by rw [hp]; exact Codes.side_polar hs (grid_cos i1)
    have e2 : -E.me.2 = Real.sin (E.idx E.me * E.alpha) := by rw [i2, neg_neg]
    rw [hback]
    unfold bend
    rw [ite_eq_left ⟨hC, by linarith⟩, hside, e2, Real.arcsin_sin (by linarith [ang.1, Real.pi_pos]) ang.2]
    show |s * 1 * Real.cos _| < _
    rw [mul_one, abs_mul, show |s| = 1 by rcases hs with h | h <;> rw [h] <;> norm_num, one_mul, abs_of_nonneg c0]
    exact c1
  have hz : |z 0 - midX a b| = |(Program.unit a b z).1| * radius a b := by
    show _ = |(z 0 - midX a b) / radius a b| * radius a b
    rw [abs_div, abs_of_pos hR, div_mul_cancel₀ _ hR.ne']
  have h3 : 4 / 5 / (m : ℝ) ≤ 2 / 5 := by rw [div_le_iff₀ (by linarith)]; linarith
  rw [hz]
  exact mul_lt_mul_of_pos_right (hx.trans_le h3) hR

/-- What a robot of the circle does, in its frame: it stays; it slides up along the circle; it dives from a place close to the middle column, and everybody in sight is in the disc; or it
makes a long move, and everybody in sight is on the circle. -/
theorem fiveHidden_circleFrame {q : Config n} {col : Fin n → Fin m} {i a b : Fin n} (hm : 0 < m) (hχ : Chooser χ) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0)
    (ia : i ≠ a) (ib : i ≠ b) (sa : SeesOpaque q i a) (sb : SeesOpaque q i b) (low : ∀ j, j ≠ a → j ≠ b → q j 1 < q a 1) (hC : OnCirc (q a) (q b) (q i)) {x : P}
    (hx : x = midRule5By χ (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst)) :
    x = q i ∨ (OnCirc (q a) (q b) x ∧ q i 1 < x 1 ∧ |x 0 - q i 0| < horiz (q i) ((globalView col q i).image Prod.fst) / 3 ∧
        (q i 0 ≠ midX (q a) (q b) → 0 < (x 0 - q i 0) * (q i 0 - midX (q a) (q b)))) ∨
      (InDisc (q a) (q b) x ∧ q i 1 < x 1 ∧ x 1 < q a 1 ∧ |x 0 - q i 0| < horiz (q i) ((globalView col q i).image Prod.fst) / 3 ∧ |q i 0 - midX (q a) (q b)| < 2 / 5 * radius (q a) (q b) ∧ x 0 ≠ q i 0 ∧
        ∀ k, k ≠ i → k ≠ a → k ≠ b → SeesOpaque q i k → InDisc (q a) (q b) (q k)) ∨
      (OnCirc (q a) (q b) x ∧ x 1 < q a 1 ∧ 2 / 3 * radius (q a) (q b) ≤ q a 1 - x 1 ∧ ∀ k, k ≠ i → k ≠ a → k ≠ b → SeesOpaque q i k → OnCirc (q a) (q b) (q k)) := by
  have hlt := low i ia ib
  have hz := own_not (col := col) (i := i) hq
  have ha : q a ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨a, ia.symm, sa, rfl⟩
  have hb : q b ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨b, ib.symm, sb, rfl⟩
  have hA : ∀ y, ¬ Above (q a) (q b) ((globalView col q i).image Prod.fst) y := fun y ⟨h1, h2, h3, h4⟩ => by
    obtain ⟨k, k1, k2, rfl⟩ := mem_vis.1 h1
    exact absurd (low k (fun h => h2 (by rw [h])) fun h => h3 (by rw [h])) (not_lt.2 h4)
  have S5 : OnCirc (q a) (q b) (slide5By χ (q a) (q b) (q i) ((globalView col q i).image Prod.fst)) ∧ q i 1 < slide5By χ (q a) (q b) (q i) ((globalView col q i).image Prod.fst) 1 ∧
      |slide5By χ (q a) (q b) (q i) ((globalView col q i).image Prod.fst) 0 - q i 0| < horiz (q i) ((globalView col q i).image Prod.fst) / 3 ∧
      (q i 0 ≠ midX (q a) (q b) → 0 < (slide5By χ (q a) (q b) (q i) ((globalView col q i).image Prod.fst) 0 - q i 0) * (q i 0 - midX (q a) (q b))) := by
    obtain ⟨h1, -, -, h4, -⟩ := fiveSingleBlind_slide hχ hl hab ha hb hz hC hlt
    obtain ⟨w, hw, e⟩ := FiveLifts.aim5_param (S := (globalView col q i).image Prod.fst) (z := q i) hχ
      fun w => lower (q a) (q b) (q i 0 + away (q a) (q b) (q i) * w.1 * slideStep (q a) (q b) (q i) ((globalView col q i).image Prod.fst))
    refine ⟨h1, slide5_up hχ hab ha hz hC hlt, h4, fiveHidden_away (mul_pos hw.1.1 (slideStep_pos hab ha hz (RevisedThree.circ_between hab hC hlt).1 hlt)) ?_⟩
    rw [show slide5By χ (q a) (q b) (q i) ((globalView col q i).image Prod.fst) = _ from e]; simp only [lower, Matrix.cons_val_zero]; ring
  unfold midRule5By at hx
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne, ite_eq_right (not_or.2 ⟨not_lt.2 hlt.le, not_exists.2 hA⟩), ite_eq_left hC] at hx
  unfold circleRule5By at hx
  split_ifs at hx with d1 d2 d3 d4
  · have dsc : ∀ k, k ≠ i → k ≠ a → k ≠ b → SeesOpaque q i k → InDisc (q a) (q b) (q k) := fun k ki ka kb sk => by
      by_cases hk : OnCirc (q a) (q b) (q k)
      · exact le_of_eq hk
      have L : Loose (q a) (q b) ((globalView col q i).image Prod.fst) (q k) := ⟨mem_vis.2 ⟨k, ki, sk, rfl⟩, hq.ne ka, hq.ne kb, low k ka kb, hk⟩
      rcases d1 with d | d
      · exact absurd L (d _)
      · exact d.1.2 _ L
    cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
    | stay => rw [h] at hx; exact Or.inl hx
    | project =>
      rw [h] at hx
      refine Or.inr (Or.inl ?_)
      rw [hx]; exact fiveHidden_slide hab ha hb hz hC hlt
    | jump r =>
      have hs := fiveHidden_strip hm hab _ h
      rw [h] at hx
      obtain ⟨hL', hU, hr⟩ := act3_jump h
      obtain ⟨r0, r1, r2⟩ := dive_strip hm hab _ hL' hU
      rw [← hr] at r0 r1 r2
      obtain ⟨k1, k2⟩ := fiveSingleBlind_dive hm hab ha hb hC hlt r0 r1 r2
      obtain ⟨k3, k4⟩ := dive_column hm hab ha hb hC hlt r
      rw [horiz_insert] at k4
      refine Or.inr (Or.inr (Or.inl ?_))
      rw [hx]; exact ⟨k2, dive_up hm hab ha hb hC hlt r0 r1, k1, k4, hs, k3, dsc⟩
    | go u =>
      have hall := long_circ (globalView col q i) hab hA d1 h
      rw [h] at hx
      obtain ⟨ca, cb⟩ := circ_ends (q := q) hl
      have hi : i ∈ Bod q a b := mem_bod.2 ⟨ia, ib, hC⟩
      have si : ∀ j, j ≠ i → SeesOpaque q i j → OnCirc (q a) (q b) (q j) := fun j h1 h2 => by
        rcases hall _ (mem_vis.2 ⟨j, h1, h2, rfl⟩) with h | h | h
        · rw [h]; exact ca
        · rw [h]; exact cb
        · exact h.1
      have hlow : ∀ j ∈ Bod q a b, q j 1 < q a 1 := fun j hj => low j (mem_bod.1 hj).1 (mem_bod.1 hj).2.1
      have hN : (cv q col a b i).n = (Num q m a b).n := (chart_n hm).trans (view_num hm hq hl hab hC si)
      have H := reads_cv (col := col) hm hq hl hab hi si hlow
      have hN0 : ∀ j ∈ Bod q a b, (cp (Num q m a b) (q a) (q b) (q j)).2 < 0 := fun j hj => (cp_low hm hab (mem_bod.1 hj).2.2 (hlow j hj)).2
      have hB := bod_lt (q := q) hm (hN.trans (num_n hm))
      have back : u = cp (Num q m a b) (q a) (q b) (q i) → x = q i := fun h' => by
        rw [← cp_num (view_num (col := col) hm hq hl hab hC si)] at h'
        have hR := (radius_pos' hab).ne'
        have h3 : bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u = Program.unit (q a) (q b) (q i) := by
          rw [h']; exact bend_back hm _
        rw [hx]
        show Program.perform (q a) (q b) (q i) ((globalView col q i).image Prod.fst)
          (.go (bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u)) = q i
        rw [h3]
        refine P_ext ?_ ?_
        · simp only [Program.perform, Program.unit]; simp; field_simp; ring
        · simp only [Program.perform, Program.unit]; simp; field_simp; ring
      rcases act_deep H hm hN0 hB h with h' | hd
      · exact Or.inl (back h')
      rcases H.act_prot hm hN0 hB h with h' | ⟨hT, -, -⟩
      · exact Or.inl (back h')
      have hm2 : 2 ≤ m := by
        have : 1 < (chart (viewAt (q a) (q b) (q i) (globalView col q i))).k := by
          by_contra hk
          unfold act3 at h
          rw [ite_eq_left (not_lt.1 hk)] at h
          cases h
        exact le_trans this (k_le _)
      have e : (cv q col a b i).alpha = (viewAt (q a) (q b) (q i) (globalView col q i)).alpha := alpha_num (chart_n hm)
      rw [e] at hd
      obtain ⟨g1, g2, -⟩ := go_spec (D := viewAt (q a) (q b) (q i) (globalView col q i)) hm (z := q i) ((globalView col q i).image Prod.fst) hab hT
      refine Or.inr (Or.inr (Or.inr ?_))
      rw [hx]
      exact ⟨g1, g2, go_deep hm2 _ hab hT hd, fun k k1 _ _ k2 => si k k1 k2⟩
  · exact Or.inr (Or.inl (by rw [hx]; exact S5))
  · exact Or.inl hx
  · exact Or.inr (Or.inl (by rw [hx]; exact S5))
  · exact Or.inl hx

end Circle

/-! ## The same in the plane -/

section Plane

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {a b y z : Fin n} {x : P}

/-- The step is short against the columns of all robots. -/
def FiveHiddenShort (p : Config n) (y : Fin n) (x : P) : Prop := ∀ r, p r 0 ≠ p y 0 → |x 0 - p y 0| < |p r 0 - p y 0| / 3

/-- **The three moves that start on the circle**: up along the circle; a dive, which starts within `2 / 5` of the radius from the middle column; a long move. -/
def FiveHiddenRound (p : Config n) (a b y : Fin n) (x : P) : Prop :=
  (OnCirc (p a) (p b) x ∧ p y 1 < x 1 ∧ FiveHiddenShort p y x ∧ (2 * p y 0 ≠ p a 0 + p b 0 → 0 < (x 0 - p y 0) * (2 * p y 0 - (p a 0 + p b 0)))) ∨
  (InDisc (p a) (p b) x ∧ p y 1 < x 1 ∧ x 1 < p a 1 ∧ FiveHiddenShort p y x ∧ 5 * |2 * p y 0 - (p a 0 + p b 0)| < 2 * (p b 0 - p a 0) ∧ x 0 ≠ p y 0 ∧
    ∀ k ∈ fiveQuietInner a b, k ≠ y → SeesOpaque p y k → InDisc (p a) (p b) (p k)) ∨
  (OnCirc (p a) (p b) x ∧ x 1 < p a 1 ∧ p b 0 - p a 0 ≤ 3 * (p a 1 - x 1) ∧ ∀ k ∈ fiveQuietInner a b, k ≠ y → SeesOpaque p y k → OnCirc (p a) (p b) (p k))

theorem fiveHidden_circle (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair (-1) p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) (hj : y ∈ fiveQuietInner a b)
    (sa : SeesOpaque p y a) (sb : SeesOpaque p y b) (hC : OnCirc (p a) (p b) (p y)) (hm : step5 χ n m col τ s p y ≠ p y) :
    FiveHiddenRound p a b y (step5 χ n m col τ s p y) := by
  have hσ : y ∈ τ := by by_contra h; exact hm (ite_eq_right h)
  obtain ⟨ja0, jb0⟩ := fiveQuiet_inner.1 hj
  have e1 : step5 χ n m col τ s p y = Program.flip (s y) (rule5By χ (fl (s y) p y) (globalView col (fl (s y) p) y)) := by
    rw [← dest5 (hs y)]; exact ite_eq_left hσ
  have hx : Program.flip (s y) (step5 χ n m col τ s p y) = rule5By χ (fl (s y) p y) (globalView col (fl (s y) p) y) := by
    rw [e1]; exact Program.flip_flip (hs y) _
  obtain ⟨a', b', hAB, B, low⟩ := fiveQuiet_base H (hs y)
  have hq := fl_inj (hs y) hp
  have ja : y ≠ a' := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have jb : y ≠ b' := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have sv : ∀ i, SeesOpaque (fl (s y) p) y i ↔ SeesOpaque p y i := fun i => sees_flip (hs y) p y i
  have sa' : SeesOpaque p y a' := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have sb' : SeesOpaque p y b' := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have hr := (mid5_sees (col := col) (χ := χ) B ja jb ((sv a').2 sa') ((sv b').2 sb')).1
  have k0 : ∀ i, fl (s y) p i = Program.flip (s y) (p i) := fun i => rfl
  have lev := H.lev.symm
  have hab := fiveQuiet_lt H
  have cv : ∀ y', OnCirc (fl (s y) p a') (fl (s y) p b') (Program.flip (s y) y') ↔ OnCirc (p a) (p b) y' := fun y' => by
    rw [k0, k0, fiveEndlessRun_circ_flip (hs y)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveEndlessRun_circ_swap lev.symm
  have dv : ∀ y', InDisc (fl (s y) p a') (fl (s y) p b') (Program.flip (s y) y') ↔ InDisc (p a) (p b) y' := fun y' => by
    rw [k0, k0, fiveQuiet_disc_flip (hs y)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveQuiet_disc_swap lev.symm
  have a1 : p a' 1 = p a 1 := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]; exact lev.symm
  have s0 : s y ≠ 0 := by rcases hs y with h | h <;> rw [h] <;> norm_num
  have sabs : |s y| = 1 := by rcases hs y with h | h <;> rw [h] <;> norm_num
  have wd : 2 * radius (fl (s y) p a') (fl (s y) p b') = p b 0 - p a 0 := by
    have hp0 : 0 < p b 0 - p a 0 := by linarith
    unfold radius
    rw [k0, k0, flip_zero', flip_zero', ← mul_sub, abs_mul, sabs, one_mul]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · rw [abs_sub_comm, abs_of_pos hp0]; ring
    · rw [abs_of_pos hp0]; ring
  have md : |fl (s y) p y 0 - midX (fl (s y) p a') (fl (s y) p b')| = |2 * p y 0 - (p a 0 + p b 0)| / 2 := by
    have : fl (s y) p y 0 - midX (fl (s y) p a') (fl (s y) p b') = s y * ((2 * p y 0 - (p a 0 + p b 0)) / 2) := by
      unfold midX
      rw [k0, k0, k0, flip_zero', flip_zero', flip_zero']
      rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> ring
    rw [this, abs_mul, sabs, one_mul, abs_div, abs_two]
  have mdd : fl (s y) p y 0 - midX (fl (s y) p a') (fl (s y) p b') = s y * ((2 * p y 0 - (p a 0 + p b 0)) / 2) := by
    unfold midX
    rw [k0, k0, k0, flip_zero', flip_zero', flip_zero']
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> ring
  have inn : ∀ k ∈ fiveQuietInner a b, k ≠ a' ∧ k ≠ b' := fun k hk => by
    obtain ⟨ka, kb⟩ := fiveQuiet_inner.1 hk
    rcases hAB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4]
    · exact ⟨kb, ka⟩
    · exact ⟨ka, kb⟩
  have sh : ∀ X : P, |Program.flip (s y) X 0 - fl (s y) p y 0| < horiz (fl (s y) p y) ((globalView col (fl (s y) p) y).image Prod.fst) / 3 → FiveHiddenShort p y X := fun X h r hr' => by
    have h1 := FiveDistinct.horiz_all (col := col) hq (i := y) (r := r) (by simp only [flip_zero']; exact fun h => hr' (mul_left_cancel₀ s0 h))
    simp only [flip_zero', ← mul_sub, abs_mul, sabs, one_mul] at h h1
    linarith
  have M := fiveHidden_circleFrame (χ := χ) (col := col) (Fin.pos (col y)) hχ hq B.level B.lt ja jb ((sv a').2 sa') ((sv b').2 sb') low ((cv _).2 hC) (hx.trans hr)
  generalize step5 χ n m col τ s p y = X at *
  rcases M with h | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5, h7, h6⟩ | ⟨h1, h2, h3, h4⟩
  · refine absurd ?_ hm
    rw [e1, ← hx, h]; exact Program.flip_flip (hs y) _
  · refine Or.inl ⟨(cv _).1 h1, by simpa only [flip_one'] using h2, sh X h3, fun h5 => ?_⟩
    have h6 := h4 fun h => h5 (by
      rw [← sub_eq_zero, mdd] at h
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h s0
      · linarith)
    have ss : s y * s y = 1 := by rcases hs y with h | h <;> rw [h] <;> norm_num
    rw [mdd, flip_zero', k0, flip_zero'] at h6
    have h7 : (s y * X 0 - s y * p y 0) * (s y * ((2 * p y 0 - (p a 0 + p b 0)) / 2)) = (s y * s y) * ((X 0 - p y 0) * (2 * p y 0 - (p a 0 + p b 0)) / 2) := by ring
    rw [h7, ss] at h6
    linarith
  · refine Or.inr (Or.inl ⟨(dv _).1 h1, by simpa only [flip_one'] using h2, by simp only [flip_one'] at h3; rwa [a1] at h3, sh _ h4, ?_, fun h => h7 ?_, fun k hk k1 k2 => ?_⟩)
    · rw [md] at h5; linarith
    · rw [flip_zero', k0, flip_zero', h]
    · obtain ⟨ka, kb⟩ := inn k hk
      exact (dv _).1 (h6 k k1 ka kb ((sv k).2 k2))
  · simp only [flip_one'] at h2 h3
    rw [a1] at h2 h3
    refine Or.inr (Or.inr ⟨(cv _).1 h1, h2, by linarith, fun k hk k1 k2 => ?_⟩)
    obtain ⟨ka, kb⟩ := inn k hk
    exact (cv _).1 (h4 k k1 ka kb ((sv k).2 k2))

/-- **A move of `FiveQuietMove` from the circle to the circle goes up**, along the circle, if the robot sees somebody off the circle (first lemma of the plan of #7386). -/
theorem fiveHidden_up (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair (-1) p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) (hj : y ∈ fiveQuietInner a b)
    (sa : SeesOpaque p y a) (sb : SeesOpaque p y b) (hC : OnCirc (p a) (p b) (p y)) (hm : step5 χ n m col τ s p y ≠ p y)
    (off : ∃ k ∈ fiveQuietInner a b, k ≠ y ∧ SeesOpaque p y k ∧ ¬ OnCirc (p a) (p b) (p k)) : p y 1 < step5 χ n m col τ s p y 1 := by
  obtain ⟨k, k1, k2, k3, k4⟩ := off
  rcases fiveHidden_circle (col := col) (τ := τ) hχ hp H hs hj sa sb hC hm with h | h | h
  · exact h.2.1
  · exact h.2.1
  · exact absurd (h.2.2.2 k k1 k2 k3) k4

/-- **A dive starts at depth at least `W / 3`** (second lemma of the plan of #7386): a move from the circle to a place off the circle. -/
theorem fiveHidden_deep (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair (-1) p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) (hj : y ∈ fiveQuietInner a b)
    (sa : SeesOpaque p y a) (sb : SeesOpaque p y b) (hC : OnCirc (p a) (p b) (p y)) (hm : step5 χ n m col τ s p y ≠ p y)
    (hx : ¬ OnCirc (p a) (p b) (step5 χ n m col τ s p y)) : p b 0 - p a 0 ≤ 3 * (p a 1 - p y 1) := by
  have hab := fiveQuiet_lt H
  have lo := fiveQuiet_low H hj
  rcases fiveHidden_circle (col := col) (τ := τ) hχ hp H hs hj sa sb hC hm with h | h | h
  · exact absurd h.1 hx
  · obtain ⟨h1, h2⟩ := abs_lt.1 (show |2 * p y 0 - (p a 0 + p b 0)| < 2 / 5 * (p b 0 - p a 0) by linarith [h.2.2.2.2.1])
    have h3 := (onCirc_iff hab).1 hC
    by_contra h4
    have h5 : (3 * (p a 1 - p y 1)) ^ 2 < (p b 0 - p a 0) ^ 2 := pow_lt_pow_left₀ (not_le.1 h4) (by linarith) two_ne_zero
    nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]
  · exact absurd h.1 hx

/-- **From inside a robot goes towards the middle column.** -/
theorem fiveHidden_inward (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair (-1) p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) (hj : y ∈ fiveQuietInner a b)
    (sa : SeesOpaque p y a) (hC : ¬ OnCirc (p a) (p b) (p y)) (hm : step5 χ n m col τ s p y ≠ p y) :
    (2 * p y 0 < p a 0 + p b 0 → p y 0 < step5 χ n m col τ s p y 0) ∧ (p a 0 + p b 0 < 2 * p y 0 → step5 χ n m col τ s p y 0 < p y 0) := by
  have hσ : y ∈ τ := by by_contra h; exact hm (ite_eq_right h)
  obtain ⟨ja0, jb0⟩ := fiveQuiet_inner.1 hj
  have e1 : step5 χ n m col τ s p y = Program.flip (s y) (rule5By χ (fl (s y) p y) (globalView col (fl (s y) p) y)) := by
    rw [← dest5 (hs y)]; exact ite_eq_left hσ
  obtain ⟨a', b', hAB, B, low⟩ := fiveQuiet_base H (hs y)
  have hq := fl_inj (hs y) hp
  have ja : y ≠ a' := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have jb : y ≠ b' := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have sv : ∀ i, SeesOpaque (fl (s y) p) y i ↔ SeesOpaque p y i := fun i => sees_flip (hs y) p y i
  have so : SeesOpaque (fl (s y) p) y a' ∨ SeesOpaque (fl (s y) p) y b' := by
    rcases hAB with ⟨-, h⟩ | ⟨h, -⟩ <;> rw [h]
    · exact Or.inr ((sv a).2 sa)
    · exact Or.inl ((sv a).2 sa)
  have k0 : ∀ i, fl (s y) p i = Program.flip (s y) (p i) := fun i => rfl
  have cv : OnCirc (fl (s y) p a') (fl (s y) p b') (fl (s y) p y) ↔ OnCirc (p a) (p b) (p y) := by
    rw [k0, k0, k0, fiveEndlessRun_circ_flip (hs y)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveEndlessRun_circ_swap H.lev
  rcases mid_frame (col := col) hχ hq B.level B.lt (fun j h1 h2 => ⟨low j h1 h2, B.left j h1, B.right j h2⟩) ja jb so with h | ⟨-, -, -, h | ⟨δ, d0, -, h⟩⟩
  · refine absurd ?_ hm
    rw [e1, h]; exact Program.flip_flip (hs y) _
  · exact absurd (cv.1 h) hC
  have ss : s y * s y = 1 := by rcases hs y with h | h <;> rw [h] <;> norm_num
  have hx : step5 χ n m col τ s p y 0 = p y 0 + s y * inward (fl (s y) p a') (fl (s y) p b') (fl (s y) p y) * δ := by
    rw [e1, flip_zero', h, k0 y, flip_zero', mul_add, ← mul_assoc, ss]; ring
  rw [hx]
  unfold inward midX
  simp only [k0, flip_zero']
  have e2 : s y * p a' 0 + s y * p b' 0 = s y * (p a 0 + p b 0) := by rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> ring
  rw [e2]
  rcases hs y with h | h <;> rw [h] <;> constructor <;> intro h' <;> split_ifs <;> linarith

end Plane

/-! ## An end that goes out, and who must move -/

section Out

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o : ℝ} {e f : Fin n} {χ : Choice}

/-- **An end that goes out sees a robot outside the disc**, in its frame.  As `FiveMirror.out_rule`, which does not say that it is in sight. -/
theorem fiveHidden_outRule {q : Config n} (hm : 0 < m) (H : Pair o q e f)
    (hT : (o = -1 ∧ LeftTerm (q e) ((globalView col q e).image Prod.fst)) ∨
      (o = 1 ∧ RightTerm (q e) ((globalView col q e).image Prod.fst) ∧ ¬ LeftTerm (q e) ((globalView col q e).image Prod.fst)))
    (hout : o * q e 0 < o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0) :
    ∃ j, j ≠ e ∧ j ≠ f ∧ SeesOpaque q e j ∧ ¬ Cap (q e) (q f) (q j) := by
  have hfS : q f ∈ (globalView col q e).image Prod.fst := mem_vis.2 ⟨f, H.ne, H.sees, rfl⟩
  have hS : ((globalView col q e).image Prod.fst).Nonempty := ⟨_, hfS⟩
  have hc : (∀ y ∈ (globalView col q e).image Prod.fst, y 0 ≠ q e 0) ∧
      ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1 := by
    have hle : ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1 := fun y hy => by
      obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
      by_cases h : j = f
      · rw [h, H.lev]
      · exact (H.low j hj h).le
    refine ⟨fun y hy h => ?_, hle⟩
    have h2 := hle y hy
    obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
    rcases H.he j hj with h' | ⟨-, h'⟩
    · rw [h] at h'; exact lt_irrefl _ h'
    · linarith
  have hend : ∀ y ∈ (globalView col q e).image Prod.fst, -o * q f 0 ≤ -o * y 0 → y = q f := fun y hy h => by
    obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
    by_contra hne
    have hjf : j ≠ f := fun h => hne (by rw [h])
    rcases H.hf j hjf with h' | ⟨-, h'⟩
    · linarith
    · have := H.low j hj hjf; rw [H.lev] at h'; linarith
  have hlt := H.lt
  have pack : ∀ y ∈ (globalView col q e).image Prod.fst, y 1 < q e 1 → ¬ Cap (q e) (q f) y →
      ∃ j, j ≠ e ∧ j ≠ f ∧ SeesOpaque q e j ∧ ¬ Cap (q e) (q f) (q j) := fun y hy h1 h2 => by
    obtain ⟨j, hj, sj, rfl⟩ := mem_vis.1 hy
    exact ⟨j, hj, fun h => by rw [h, H.lev] at h1; exact lt_irrefl _ h1, sj, h2⟩
  unfold endRule5 at hout
  rw [ite_eq_left hc] at hout
  rcases hT with ⟨rfl, h⟩ | ⟨rfl, -, h⟩
  · obtain ⟨r1, r2⟩ := right_mem hS
    have hr : rightEnd ((globalView col q e).image Prod.fst) = q f := hend _ r1 (by linarith [r2 _ hfS])
    have hab : q e 0 < q f 0 := by linarith
    rw [ite_eq_left h, hr] at hout
    by_cases hW : Wide5 (q e) (q f) ((globalView col q e).image Prod.fst)
    · obtain ⟨-, y, hy, hy1, hy2⟩ := hW
      exact pack y hy hy1 fun h' => hy2 ((inDisc_iff hab).2 h')
    · rw [ite_eq_right hW] at hout
      unfold endDest3 at hout
      split_ifs at hout with hL
      · exact absurd hout (not_lt.2 (end_go hm (Or.inl ⟨rfl, rfl, rfl⟩) hab hL).1.le)
      · exact absurd hout (lt_irrefl _)
  · obtain ⟨r1, r2⟩ := left_mem hS
    have hr : leftEnd ((globalView col q e).image Prod.fst) = q f := hend _ r1 (by linarith [r2 _ hfS])
    have hab : q f 0 < q e 0 := by linarith
    rw [ite_eq_right h, hr] at hout
    by_cases hW : Wide5 (q f) (q e) ((globalView col q e).image Prod.fst)
    · obtain ⟨-, y, hy, hy1, hy2⟩ := hW
      rw [H.lev] at hy1
      refine pack y hy hy1 fun h' => hy2 ((inDisc_iff hab).2 ?_)
      unfold Cap at h'
      rw [H.lev]; linarith
    · rw [ite_eq_right hW] at hout
      unfold endDest3 at hout
      split_ifs at hout with hL
      · exact absurd hout (not_lt.2 (end_go hm (Or.inr ⟨rfl, rfl, rfl⟩) hab hL).1.le)
      · exact absurd hout (lt_irrefl _)

/-- **An end goes out only if it sees a robot outside the disc over the two ends**, for every choice. -/
theorem fiveHidden_outSeen (hp : Function.Injective p) (H : Pair o p e f) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (h : o * p e 0 < o * step5 χ n m col τ s p e 0) :
    ∃ j, j ≠ e ∧ j ≠ f ∧ SeesOpaque p e j ∧ ¬ Cap (p e) (p f) (p j) := by
  by_cases hσ : e ∈ τ
  swap
  · rw [show step5 χ n m col τ s p e = p e from ite_eq_right hσ] at h; exact absurd h (lt_irrefl _)
  have hq := fl_inj (hs e) hp
  have G := H.flip (hs e)
  have hT : (o * s e = -1 ∧ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst)) ∨
      (o * s e = 1 ∧ RightTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst) ∧
        ¬ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst)) := by
    have h := G.he
    have hl := G.lt
    rcases G.ho with h1 | h1
    · rw [h1] at h hl
      refine Or.inr ⟨h1, (term_iff hq).2.2 h, fun h' => ?_⟩
      have := ((term_iff hq).1.1 h').le f
      linarith
    · rw [h1] at h
      exact Or.inl ⟨h1, (term_iff hq).1.2 h⟩
  have e1 : step5 χ n m col τ s p e = Program.flip (s e) (endRule5 (fl (s e) p e) (globalView col (fl (s e) p) e)
      ((globalView col (fl (s e) p) e).image Prod.fst)) := by
    have : step5 χ n m col τ s p e = Program.flip (s e) (rule5By χ (fl (s e) p e) (globalView col (fl (s e) p) e)) := by
      rw [← dest5 (hs e)]; exact ite_eq_left hσ
    rw [this]; unfold rule5By
    rw [ite_eq_left (hT.imp (fun h => h.2) fun h => h.2.1)]
  have e2 : ∀ x : ℝ, o * s e * (s e * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul (hs e) H.ho).2]
  rw [e1, flip_zero', ← mul_assoc] at h
  obtain ⟨j, j1, j2, sj, j3⟩ := fiveHidden_outRule (col := col) (col e).pos G hT (by
    rw [show fl (s e) p e 0 = s e * p e 0 from flip_zero' _ _, e2]; exact h)
  refine ⟨j, j1, j2, (sees_flip (hs e) p e j).1 sj, fun h' => j3 ?_⟩
  have hss : s e * s e = 1 := by rcases hs e with h | h <;> rw [h] <;> norm_num
  unfold Cap at h' ⊢
  simp only [flip_zero', flip_one']
  calc _ ≤ _ := h'
    _ = s e * s e * ((p j 0 - p e 0) * (p f 0 - p j 0)) := by rw [hss, one_mul]
    _ = _ := by ring

end Out

section Must

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {a b y : Fin n}

theorem fiveHidden_unit {A B x y : P} (hab : A 0 < B 0) (h : Program.unit A B x = Program.unit A B y) : x = y := by
  have hR := (radius_pos' hab).ne'
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  unfold Program.unit at h1 h2
  simp only at h1 h2
  rw [div_left_inj' hR] at h1 h2
  exact P_ext (by linarith) (by linarith)

/-- **Who must move**: an active robot of the disc that sees both ends and a robot outside, unless it is on the circle and hides nobody outside from an end; and a robot strictly
inside that is on one line with an end and a robot in sight (the general position of a legal view fails). -/
theorem fiveHidden_must (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair (-1) p a b) (hs : ∀ i, s i = 1 ∨ s i = -1) (hσ : y ∈ τ) (hj : y ∈ fiveQuietInner a b)
    (sa : SeesOpaque p y a) (sb : SeesOpaque p y b) (hD : InDisc (p a) (p b) (p y))
    (why : (∃ u ∈ fiveQuietInner a b, SeesOpaque p y u ∧ ¬ InDisc (p a) (p b) (p u) ∧ (OnCirc (p a) (p b) (p y) → ∃ e, (e = a ∨ e = b) ∧ StageInside.Between p u y e)) ∨
      (¬ OnCirc (p a) (p b) (p y) ∧ ∃ u ∈ fiveQuietInner a b, u ≠ y ∧ SeesOpaque p y u ∧ ∃ e, (e = a ∨ e = b) ∧ turn (p e) (p y) (p u) = 0)) :
    step5 χ n m col τ s p y ≠ p y := by
  intro hr
  obtain ⟨ja0, jb0⟩ := fiveQuiet_inner.1 hj
  have e1 : step5 χ n m col τ s p y = Program.flip (s y) (rule5By χ (fl (s y) p y) (globalView col (fl (s y) p) y)) := by
    rw [← dest5 (hs y)]; exact ite_eq_left hσ
  have hx : rule5By χ (fl (s y) p y) (globalView col (fl (s y) p) y) = fl (s y) p y := by
    rw [← Program.flip_flip (hs y) (rule5By χ (fl (s y) p y) (globalView col (fl (s y) p) y)), ← e1, hr]
  obtain ⟨a', b', hAB, B, low⟩ := fiveQuiet_base H (hs y)
  have hq := fl_inj (hs y) hp
  have ja : y ≠ a' := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have jb : y ≠ b' := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have sv : ∀ i, SeesOpaque (fl (s y) p) y i ↔ SeesOpaque p y i := fun i => sees_flip (hs y) p y i
  have sa' : SeesOpaque p y a' := by rcases hAB with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> assumption
  have sb' : SeesOpaque p y b' := by rcases hAB with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> assumption
  have k0 : ∀ i, fl (s y) p i = Program.flip (s y) (p i) := fun i => rfl
  have lev := H.lev.symm
  have cv : ∀ y', OnCirc (fl (s y) p a') (fl (s y) p b') (Program.flip (s y) y') ↔ OnCirc (p a) (p b) y' := fun y' => by
    rw [k0, k0, fiveEndlessRun_circ_flip (hs y)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveEndlessRun_circ_swap lev.symm
  have dv : ∀ y', InDisc (fl (s y) p a') (fl (s y) p b') (Program.flip (s y) y') ↔ InDisc (p a) (p b) y' := fun y' => by
    rw [k0, k0, fiveQuiet_disc_flip (hs y)]
    rcases hAB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact fiveQuiet_disc_swap lev.symm
  have inn : ∀ k ∈ fiveQuietInner a b, k ≠ a' ∧ k ≠ b' := fun k hk => by
    obtain ⟨ka, kb⟩ := fiveQuiet_inner.1 hk
    rcases hAB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4]
    · exact ⟨kb, ka⟩
    · exact ⟨ka, kb⟩
  have circ : ∀ {x : P}, OnCirc (p a) (p b) x → InDisc (p a) (p b) x := fun h => le_of_eq h
  by_cases hC : OnCirc (p a) (p b) (p y)
  · obtain ⟨u, hu, su, hO, h⟩ := why.resolve_right fun h => h.1 hC
    obtain ⟨e, he, t, t0, t1, e0, e2⟩ := h hC
    obtain ⟨ua, ub⟩ := inn u hu
    refine hider5_moves (col := col) B hq low hχ (c := y) (u := u) (e := e) ja jb ((sv a').2 sa') ((sv b').2 sb') ((sv u).2 su) ((cv _).2 hC)
      ⟨ua, ub, low u ua ub, fun h => hO (circ ((cv _).1 h))⟩ ?_ ⟨t, t0, t1, ?_, ?_⟩ hx
    · rcases hAB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4]
      · exact he.symm
      · exact he
    · rw [k0, k0, k0, flip_zero', flip_zero', flip_zero', e0]; ring
    · rw [k0, k0, k0, flip_one', flip_one', flip_one', e2]
  obtain ⟨hK, -, L⟩ := (loose5_iff (col := col) B hq low hχ ⟨ja, jb, low y ja jb, fun h => hC ((cv _).1 h)⟩ ((sv a').2 sa') ((sv b').2 sb') ((dv _).2 hD)).1 hx
  rcases why with ⟨u, hu, su, hO, -⟩ | ⟨-, u, hu, uy, su, e, he, ht⟩
  · obtain ⟨ua, ub⟩ := inn u hu
    have uy : u ≠ y := fun h => hO (by rw [h]; exact hD)
    exact hO ((dv _).1 (hK.2 _ ⟨mem_vis.2 ⟨u, uy, (sv u).2 su, rfl⟩, hq.ne ua, hq.ne ub, low u ua ub, fun h => hO (circ ((cv _).1 h))⟩))
  · obtain ⟨ua, ub⟩ := inn u hu
    have ap : Apart3 (viewAt (fl (s y) p a') (fl (s y) p b') (fl (s y) p y) (globalView col (fl (s y) p) y)) := L.2.2.1
    have mem : ∀ k, k ≠ y → SeesOpaque p y k → Program.unit (fl (s y) p a') (fl (s y) p b') (fl (s y) p k) ∈
        insert (viewAt (fl (s y) p a') (fl (s y) p b') (fl (s y) p y) (globalView col (fl (s y) p) y)).me
          ((viewAt (fl (s y) p a') (fl (s y) p b') (fl (s y) p y) (globalView col (fl (s y) p) y)).seen.image Prod.fst) := fun k h1 h2 => by
      obtain ⟨w, hw, e⟩ := Finset.mem_image.1 (mem_vis.2 ⟨k, h1, (sv k).2 h2, rfl⟩ : fl (s y) p k ∈ (globalView col (fl (s y) p) y).image Prod.fst)
      exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, Finset.mem_image_of_mem _ hw, by simp only [e]⟩)
    have ne : ∀ i k, i ≠ k → Program.unit (fl (s y) p a') (fl (s y) p b') (fl (s y) p i) ≠ Program.unit (fl (s y) p a') (fl (s y) p b') (fl (s y) p k) :=
      fun i k h h' => h (hq (fiveHidden_unit B.lt h'))
    have au : e ≠ u := by
      rcases he with h | h <;> rw [h]
      · exact (fiveQuiet_inner.1 hu).1.symm
      · exact (fiveQuiet_inner.1 hu).2.symm
    have ey : e ≠ y := by rcases he with h | h <;> rw [h] <;> [exact ja0.symm; exact jb0.symm]
    have se : SeesOpaque p y e := by rcases he with h | h <;> rw [h] <;> assumption
    refine (ap _ (Finset.mem_insert_self _ _) (fun h => hC ((cv _).1 ((unit_onC B.lt).1 h))) _ (mem e ey se) (ne e y ey)).2 _ (mem u uy su) (ne u y uy) (ne e u au) ?_
    have hR := (radius_pos' B.lt).ne'
    show ((_ - _) / _ - (_ - _) / _) * ((_ - _) / _ - (_ - _) / _) = ((_ - _) / _ - (_ - _) / _) * ((_ - _) / _ - (_ - _) / _)
    rw [div_sub_div_same, div_sub_div_same, div_sub_div_same, div_sub_div_same, div_mul_div_comm, div_mul_div_comm]
    congr 1
    simp only [k0, flip_zero', flip_one']
    unfold turn at ht
    linear_combination -(s y) * ht

end Must

/-! ## The mirror image of a run -/

section Mirror

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {a b e z : Fin n}

/-- **The mirror image of a run is a run**: the frame of each robot is mirrored, too. -/
theorem fiveHidden_mirror (hr : Run (step5 χ) col σ c) : Run (step5 χ) col σ fun r => fl (-1) (c r) := by
  refine ⟨hr.twice, hr.ssync, fun t => fl_inj (Or.inr rfl) (hr.inj t), fun t => ?_⟩
  obtain ⟨s, hs, es⟩ := hr.step t
  have hs' : ∀ i, -s i = 1 ∨ -s i = -1 := fun i => (hs i).symm.imp (fun h => by rw [h, neg_neg]) fun h => by rw [h]
  refine ⟨fun i => -s i, hs', ?_⟩
  funext j
  have e2 : fl (-s j) (fl (-1) (c t)) = fl (s j) (c t) := by
    funext k
    refine P_ext ?_ ?_
    · show Program.flip _ (Program.flip _ _) 0 = Program.flip _ _ 0
      rw [flip_zero', flip_zero', flip_zero']; ring
    · show Program.flip _ (Program.flip _ _) 1 = Program.flip _ _ 1
      rw [flip_one', flip_one', flip_one']
  show Program.flip (-1) (c (t + 1) j) = _
  rw [es]
  by_cases hσ : j ∈ σ t
  · have h1 : step5 χ n m col (σ t) s (c t) j = Program.flip (s j) (rule5By χ (fl (s j) (c t) j) (globalView col (fl (s j) (c t)) j)) := by
      rw [← dest5 (hs j)]; exact ite_eq_left hσ
    have h2 : step5 χ n m col (σ t) (fun i => -s i) (fl (-1) (c t)) j =
        Program.flip (-s j) (rule5By χ (fl (-s j) (fl (-1) (c t)) j) (globalView col (fl (-s j) (fl (-1) (c t))) j)) := by
      rw [← dest5 (hs' j)]; exact ite_eq_left hσ
    rw [h1, h2, e2]
    refine P_ext ?_ ?_
    · rw [flip_zero', flip_zero', flip_zero']; ring
    · simp only [flip_one']
  · have h1 : step5 χ n m col (σ t) s (c t) j = c t j := ite_eq_right hσ
    have h2 : step5 χ n m col (σ t) (fun i => -s i) (fl (-1) (c t)) j = fl (-1) (c t) j := ite_eq_right hσ
    rw [h1, h2]

theorem fiveHidden_mirrorPair (H : Pair (-1) p a b) : Pair (-1) (fl (-1) p) b a := by
  have h := (fiveSettledRun_right H).flip (Or.inr rfl)
  rwa [one_mul] at h

theorem fiveHidden_mirrorDeparture (h : Departure (fl (-1) p) (fl (-1) q)) : Departure p q := by
  obtain ⟨o, e, ho, he, hl⟩ := h
  have k : ∀ (p : Config n) i, fl (-1) p i 0 = -1 * p i 0 := fun p i => flip_zero' _ _
  refine ⟨-o, e, ho.symm.imp (fun h => by rw [h, neg_neg]) fun h => by rw [h], fun j hj => ?_, by rw [k, k] at hl; linarith⟩
  rcases he j hj with h | ⟨h1, h2⟩
  · rw [k, k] at h; left; linarith
  · rw [k, k] at h1
    refine Or.inr ⟨by linarith, ?_⟩
    have k1 : ∀ i, fl (-1) p i 1 = p i 1 := fun i => flip_one' _ _
    rwa [k1, k1] at h2

theorem fiveHidden_mirrorDone (lev : p a 1 = p b 1) : FiveOutsideDone (fl (-1) p) b a e z ↔ FiveOutsideDone p a b e z := by
  have k : ∀ i, fl (-1) p i 0 = -1 * p i 0 := fun i => flip_zero' _ _
  have k1 : ∀ i, fl (-1) p i 1 = p i 1 := fun i => flip_one' _ _
  unfold FiveOutsideDone FiveOutsideSettled
  refine or_congr ⟨fun h => ?_, fun h => ?_⟩ ?_
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    simp only [k, k1, ← lev] at h1 h2 h3 h4 h5 h6
    exact ⟨by linarith, by linarith, h3, by linarith, by linarith, by linarith⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [k, k1, ← lev] <;> linarith
  · rw [k, k, k1, k1, ← mul_sub, abs_mul, abs_neg, abs_one, one_mul]

end Mirror

/-! ## One round with a robot outside the disc -/

section Round

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {a b y w z k : Fin n} {x : P}

/-- What a robot between the ends does when it moves and somebody is outside the disc. -/
structure FiveHiddenMoved (p : Config n) (a b y : Fin n) (x : P) : Prop where
  sa : SeesOpaque p y a
  sb : SeesOpaque p y b
  disc : InDisc (p a) (p b) (p y)
  free : (OnCirc (p a) (p b) (p y) → ∃ k, k ≠ y ∧ k ≠ a ∧ k ≠ b ∧ SeesOpaque p y k ∧ ¬ OnCirc (p a) (p b) (p k)) → FiveQuietMove p a b y x
  inside : ¬ OnCirc (p a) (p b) (p y) → (2 * p y 0 < p a 0 + p b 0 → p y 0 < x 0) ∧ (p a 0 + p b 0 < 2 * p y 0 → x 0 < p y 0) ∧
    ((OnCirc (p a) (p b) x ∧ ¬ FiveQuietReason p y) ∨ (FiveQuietReason p y ∧
      (∀ v, v ≠ y → SeesOpaque p y v → p v 0 = p y 0 → 3 * (p y 1 - x 1) < |p v 1 - p y 1|) ∧ ∀ r, p r 0 ≠ p y 0 → 3 * (p y 1 - x 1) < |p r 0 - p y 0|))
  circle : OnCirc (p a) (p b) (p y) → FiveHiddenRound p a b y x

theorem fiveHidden_moved (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair (-1) p a b) (few : (fiveQuietInner a b).card ≤ 3) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hz : z ∈ fiveQuietInner a b) (out : ¬ InDisc (p a) (p b) (p z)) (hy : y ∈ fiveQuietInner a b) (hm : step5 χ n m col τ s p y ≠ p y) :
    FiveHiddenMoved p a b y (step5 χ n m col τ s p y) := by
  obtain ⟨ya, yb⟩ := fiveQuiet_inner.1 hy
  have key : SeesOpaque p y a ∧ SeesOpaque p y b ∧ InDisc (p a) (p b) (p y) := by
    rcases fiveQuiet_kind (col := col) (τ := τ) hχ hp H few hs hy with h | ⟨h1, h2, h3⟩ | ⟨u, v, B⟩ | F
    · exact absurd h hm
    · exact ⟨h1, h2, h3.disc⟩
    · exfalso
      have uv : u ≠ v := fun h => by have := B.left.trans B.right; rw [h] at this; exact lt_irrefl _ this
      rcases fiveQuiet_third few hy B.hu B.hw hz B.uj.symm B.wj.symm uv with h | h | h
      · exact out (h ▸ B.disc)
      · exact out (h ▸ B.inu.1)
      · exact out (h ▸ B.inw.1)
    · exact ⟨F.sa, F.sb, le_of_eq F.circ⟩
  obtain ⟨sa, sb, hD⟩ := key
  refine ⟨sa, sb, hD, fun h => (fiveQuiet_move (col := col) hχ hp H hs ya yb (Or.inl sa) h hm).2.2, fun hC => ?_, fun hC => fiveHidden_circle hχ hp H hs hy sa sb hC hm⟩
  obtain ⟨h1, h2⟩ := fiveHidden_inward (col := col) (τ := τ) hχ hp H hs hy sa hC hm
  exact ⟨h1, h2, fiveSettledRun_drop hχ hp H hs ya yb (Or.inl sa) hC hm⟩

/-- **One round**: `z` is outside the disc and stays; `y` and `w` are the two other robots between the ends. -/
structure FiveHiddenRd (τ : Set (Fin n)) (p q : Config n) (a b z y w : Fin n) : Prop where
  inj : Function.Injective p
  pair : Pair (-1) p a b
  rd : FiveOutsideRound p q a b
  hz : z ∈ fiveQuietInner a b
  hy : y ∈ fiveQuietInner a b
  hw : w ∈ fiveQuietInner a b
  yz : y ≠ z
  wz : w ≠ z
  yw : y ≠ w
  only : ∀ k ∈ fiveQuietInner a b, k = z ∨ k = y ∨ k = w
  out : ¬ InDisc (p a) (p b) (p z)
  zq : q z = p z
  mv : ∀ k ∈ fiveQuietInner a b, q k ≠ p k → FiveHiddenMoved p a b k (q k)
  must : ∀ k ∈ τ, k ∈ fiveQuietInner a b → SeesOpaque p k a → SeesOpaque p k b → InDisc (p a) (p b) (p k) →
    ((∃ u ∈ fiveQuietInner a b, SeesOpaque p k u ∧ ¬ InDisc (p a) (p b) (p u) ∧ (OnCirc (p a) (p b) (p k) → ∃ e, (e = a ∨ e = b) ∧ StageInside.Between p u k e)) ∨
      (¬ OnCirc (p a) (p b) (p k) ∧ ∃ u ∈ fiveQuietInner a b, u ≠ k ∧ SeesOpaque p k u ∧ ∃ e, (e = a ∨ e = b) ∧ turn (p e) (p k) (p u) = 0)) → q k ≠ p k
  quad : (q a = p a ∧ q b = p b) ∨ 4 * (p b 0 - p a 0) ≤ q b 0 - q a 0

theorem FiveHiddenRd.symm (R : FiveHiddenRd τ p q a b z y w) : FiveHiddenRd τ p q a b z w y :=
  ⟨R.inj, R.pair, R.rd, R.hz, R.hw, R.hy, R.wz, R.yz, R.yw.symm, fun k hk => (R.only k hk).imp_right Or.symm, R.out, R.zq, R.mv, R.must, R.quad⟩

/-- The coordinates of a robot between the ends. -/
theorem FiveHiddenRd.box (R : FiveHiddenRd τ p q a b z y w) (hk : k ∈ fiveQuietInner a b) :
    p a 0 < p k 0 ∧ p k 0 < p b 0 ∧ p k 1 < p a 1 ∧ (q a 0 < q k 0 ∧ q k 0 < q b 0 ∧ q k 1 < q a 1) :=
  ⟨(fiveQuiet_strict R.pair hk).1, (fiveQuiet_strict R.pair hk).2, fiveQuiet_low R.pair hk, (fiveQuiet_strict R.rd.pair hk).1, (fiveQuiet_strict R.rd.pair hk).2, fiveQuiet_low R.rd.pair hk⟩

theorem FiveHiddenRd.wide (R : FiveHiddenRd τ p q a b z y w) : (p z 0 - p a 0) * (p b 0 - p z 0) < (p z 1 - p a 1) ^ 2 := by
  have h := R.out; rw [inDisc_iff (fiveQuiet_lt R.pair)] at h; exact not_le.1 h

/-- `z` is hidden from `y` only by `w`. -/
theorem FiveHiddenRd.hid (R : FiveHiddenRd τ p q a b z y w) (h : ¬ SeesOpaque p y z) : StageInside.Between p y w z ∧ SeesOpaque p y w := by
  obtain ⟨l, hl, l1, l2, l3, l4⟩ := fiveQuiet_hider R.inj R.pair (Or.inl (fiveQuiet_low R.pair R.hy)) h
  rcases R.only l hl with h | h | h
  · exact absurd h l2
  · exact absurd h l1
  · rw [h] at l3 l4; exact ⟨l3, l4⟩

/-- `w` is hidden from `y` only by `z`. -/
theorem FiveHiddenRd.hid' (R : FiveHiddenRd τ p q a b z y w) (h : ¬ SeesOpaque p y w) : StageInside.Between p y z w ∧ SeesOpaque p y z := by
  obtain ⟨l, hl, l1, l2, l3, l4⟩ := fiveQuiet_hider R.inj R.pair (Or.inl (fiveQuiet_low R.pair R.hy)) h
  rcases R.only l hl with h | h | h
  · rw [h] at l3 l4; exact ⟨l3, l4⟩
  · exact absurd h l1
  · exact absurd h l2

/-- An end is hidden from `y` only by `w` or `z`, and such a hider is less deep than `y`. -/
theorem FiveHiddenRd.hidEnd (R : FiveHiddenRd τ p q a b z y w) {e : Fin n} (he : e = a ∨ e = b) (h : ¬ SeesOpaque p y e) :
    (StageInside.Between p y w e ∧ p y 1 < p w 1) ∨ (StageInside.Between p y z e ∧ p y 1 < p z 1) := by
  obtain ⟨l, hl, l1, l2, l3, l4⟩ := fiveQuiet_hider R.inj R.pair (Or.inl (fiveQuiet_low R.pair R.hy)) h
  have e1 : p e 1 = p a 1 := by rcases he with h | h <;> rw [h]; exact R.pair.lev
  have up : ∀ l, StageInside.Between p y l e → p y 1 < p l 1 := fun l ⟨t, t0, t1, _, h1⟩ => by
    have := mul_pos t0 (sub_pos.2 (R.box R.hy).2.2.1); rw [h1, e1]; linarith
  rcases R.only l hl with h | h | h
  · rw [h] at l3; exact Or.inr ⟨l3, up z l3⟩
  · exact absurd h l1
  · rw [h] at l3; exact Or.inl ⟨l3, up w l3⟩

theorem FiveHiddenRd.zCirc (R : FiveHiddenRd τ p q a b z y w) : ¬ OnCirc (p a) (p b) (p z) := fun h => R.out (le_of_eq h)

/-- **A move is short and leaves the column, or it is a long move along the circle**; then `w` is on the circle, too, and hides `z`. -/
theorem FiveHiddenRd.short (R : FiveHiddenRd τ p q a b z y w) (h : q y ≠ p y) : (FiveHiddenShort p y (q y) ∧ q y 0 ≠ p y 0) ∨
    (OnCirc (p a) (p b) (p y) ∧ OnCirc (p a) (p b) (q y) ∧ q y 1 < p a 1 ∧ p b 0 - p a 0 ≤ 3 * (p a 1 - q y 1) ∧ OnCirc (p a) (p b) (p w) ∧ ¬ SeesOpaque p y z ∧ StageInside.Between p y w z) := by
  have M := R.mv y R.hy h
  have hab := fiveQuiet_lt R.pair
  by_cases hC : OnCirc (p a) (p b) (p y)
  · rcases M.circle hC with h1 | h1 | ⟨h1, h2, h3, h4⟩
    · refine Or.inl ⟨h1.2.2.1, fun h0 => ?_⟩
      have e1 := (onCirc_iff hab).1 hC
      have e2 := (onCirc_iff hab).1 h1.1
      have := h1.2.1
      have l2 : q y 1 < p a 1 := by rw [← R.rd.levA]; exact (R.box R.hy).2.2.2.2.2
      rw [h0, ← e1] at e2
      nlinarith
    · exact Or.inl ⟨h1.2.2.2.1, h1.2.2.2.2.2.1⟩
    · have nz : ¬ SeesOpaque p y z := fun h => R.zCirc (h4 z R.hz R.yz.symm h)
      obtain ⟨h5, h6⟩ := R.hid nz
      exact Or.inr ⟨hC, h1, h2, h3, h4 w R.hw R.yw.symm h6, nz, h5⟩
  · have := M.free fun h => absurd h hC
    exact Or.inl ⟨this.short, this.ne⟩

/-- A place of the lower half circle at depth at least `W / 3` is not in the outer tenth. -/
theorem fiveHidden_tenth {A B x : P} (hab : A 0 < B 0) (hC : OnCirc A B x) (h : B 0 - A 0 ≤ 3 * (A 1 - x 1)) : B 0 - A 0 < 10 * (x 0 - A 0) ∧ B 0 - A 0 < 10 * (B 0 - x 0) := by
  have h1 := (onCirc_iff hab).1 hC
  have h2 : (B 0 - A 0) ^ 2 ≤ 9 * (x 1 - A 1) ^ 2 := by nlinarith
  constructor <;> by_contra h3 <;> nlinarith [sq_nonneg (x 0 - A 0), sq_nonneg (B 0 - x 0)]

/-- **The order of the columns stays** if `y` does not make a long move and `w` does not either. -/
theorem fiveHidden_order {p q : Config n} {y w : Fin n} (hy : q y = p y ∨ FiveHiddenShort p y (q y)) (hw : q w = p w ∨ FiveHiddenShort p w (q w)) (h : p y 0 < p w 0) : q y 0 < q w 0 := by
  have h1 : |q y 0 - p y 0| < (p w 0 - p y 0) / 2 := by
    rcases hy with h' | h'
    · rw [h', sub_self, abs_zero]; linarith
    · have := h' w h.ne'; rw [abs_of_pos (sub_pos.2 h)] at this; linarith
  have h2 : |q w 0 - p w 0| < (p w 0 - p y 0) / 2 := by
    rcases hw with h' | h'
    · rw [h', sub_self, abs_zero]; linarith
    · have := h' y h.ne; rw [abs_of_neg (sub_neg.2 h)] at this; linarith
  have := abs_lt.1 h1; have := abs_lt.1 h2; linarith

/-- No reason to sink: nobody below in the same column, and not two robots on its level. -/
theorem FiveHiddenRd.calm (R : FiveHiddenRd τ p q a b z y w) (h1 : p w 0 = p y 0 → p y 1 < p w 1) (h2 : p z 0 = p y 0 → p y 1 < p z 1)
    (h3 : p w 1 = p y 1 → p z 1 = p y 1 → (p w 0 < p y 0 ∧ p y 0 < p z 0) ∨ (p z 0 < p y 0 ∧ p y 0 < p w 0) → False) : ¬ FiveQuietReason p y := by
  obtain ⟨x0, x1, x2, -⟩ := R.box R.hy
  have lev := R.pair.lev
  have all : ∀ k, k = a ∨ k = b ∨ k = z ∨ k = y ∨ k = w := fun k => by
    by_cases ka : k = a
    · exact Or.inl ka
    by_cases kb : k = b
    · exact Or.inr (Or.inl kb)
    exact Or.inr (Or.inr (R.only k (fiveQuiet_inner.2 ⟨ka, kb⟩)))
  rintro (⟨k, k1, -, k2, k3⟩ | ⟨k, l, -, -, k1, l1, k2, l2⟩)
  · rcases all k with h | h | h | h | h <;> rw [h] at k1 k2 k3
    · linarith
    · linarith
    · linarith [h2 k2]
    · exact k1 rfl
    · linarith [h1 k2]
  · rcases all k with h | h | h | h | h <;> rw [h] at k1 k2 <;> rcases all l with h' | h' | h' | h' | h' <;> rw [h'] at l1 l2 <;>
      first | linarith | exact h3 k1 l1 (Or.inl ⟨k2, l2⟩) | exact h3 l1 k1 (Or.inr ⟨k2, l2⟩)

end Round

section RoundOfRun

variable {n m : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {χ : Choice} {a b y w z : Fin n} {r : ℕ}

theorem fiveHidden_rd (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (few : (fiveQuietInner a b).card ≤ 3) (H : Pair (-1) (c r) a b) (nd : ¬ Departure (c r) (c (r + 1)))
    (hz : z ∈ fiveQuietInner a b) (hy : y ∈ fiveQuietInner a b) (hw : w ∈ fiveQuietInner a b) (yz : y ≠ z) (wz : w ≠ z) (yw : y ≠ w)
    (out : ¬ InDisc (c r a) (c r b) (c r z)) (zq : c (r + 1) z = c r z) : FiveHiddenRd (σ r) (c r) (c (r + 1)) a b z y w := by
  have O := fiveOutside_round hχ hr few H nd
  obtain ⟨s, hs, es⟩ := hr.step r
  refine ⟨hr.inj r, H, O, hz, hy, hw, yz, wz, yw, fun k hk => fiveQuiet_third few hz hy hw hk yz.symm wz.symm yw, out, zq, fun k hk h => ?_, fun k h1 hk h2 h3 h4 h5 => ?_, ?_⟩
  · rw [es] at h ⊢; exact fiveHidden_moved hχ (hr.inj r) H few hs hz out hk h
  · rw [es]; exact fiveHidden_must hχ (hr.inj r) H hs h1 hk h2 h3 h4 h5
  · rcases O.left.lt_or_eq with h | h
    · have := wide_four hr H (by linarith)
      right; linarith [O.right]
    rcases O.right.lt_or_eq with h' | h'
    · have := wide_four hr (fiveSettledRun_right H) (by linarith)
      right; linarith
    exact Or.inl ⟨P_ext h O.levA, P_ext h'.symm O.levB⟩

end RoundOfRun

/-! ## One end has done its part for `z`: the line from the other end to `z` -/

section Line

/-- The line from the end through `(A, d)` meets the circle in one column. -/
theorem fiveHidden_meet {A d X D W : ℝ} (_hA : 0 < A) (hX : 0 < X) (h : D * A = X * d) (hC : D ^ 2 = X * (W - X)) : X * (A ^ 2 + d ^ 2) = A ^ 2 * W := by
  have h1 : (D * A) ^ 2 = A ^ 2 * (X * (W - X)) := by rw [mul_pow, hC]; ring
  rw [h] at h1
  have h2 : X * (X * (A ^ 2 + d ^ 2) - A ^ 2 * W) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h2 with h | h
  · exact absurd h hX.ne'
  · linarith

variable {n m : ℕ} {p q : Config n} {τ : Set (Fin n)} {a b y w z k : Fin n}

/-- `y` is on the segment from the end `a` to `z`. -/
def FiveHiddenOcc (p : Config n) (a z y : Fin n) : Prop := turn (p a) (p y) (p z) = 0 ∧ p y 0 < p z 0

theorem fiveHidden_occEq (h : FiveHiddenOcc p a z y) : (p a 1 - p y 1) * (p z 0 - p a 0) = (p y 0 - p a 0) * (p a 1 - p z 1) := by
  have h := h.1; unfold turn at h; linarith

/-- The end `b` has done its part for `z`, the end `a` has not, and `a` rests. -/
structure FiveHiddenHalf (τ : Set (Fin n)) (p q : Config n) (a b z y w : Fin n) : Prop where
  rd : FiveHiddenRd τ p q a b z y w
  flat : 3 * (p a 1 - p z 1) ≤ p b 0 - p z 0
  steep : 3 * (p z 0 - p a 0) < p a 1 - p z 1
  rest : q a = p a

theorem FiveHiddenHalf.symm (R : FiveHiddenHalf τ p q a b z y w) : FiveHiddenHalf τ p q a b z w y := ⟨R.rd.symm, R.flat, R.steep, R.rest⟩

/-- The width of the next round. -/
theorem FiveHiddenHalf.next (R : FiveHiddenHalf τ p q a b z y w) : q b 0 = p b 0 ∨ 4 * (p b 0 - p a 0) ≤ q b 0 - p a 0 := by
  rcases R.rd.quad with h | h
  · exact Or.inl (by rw [h.2])
  · rw [R.rest] at h; exact Or.inr h

theorem FiveHiddenHalf.tenth (R : FiveHiddenHalf τ p q a b z y w) : 0 < p z 0 - p a 0 ∧ 10 * (p z 0 - p a 0) < p b 0 - p a 0 := by
  have := R.flat; have := R.steep; have := (R.rd.box R.rd.hz).1
  constructor <;> linarith

/-- Two robots on the line, both on the circle, are one. -/
theorem FiveHiddenHalf.one (R : FiveHiddenHalf τ p q a b z y w) {u v : P} (u0 : p a 0 < u 0) (v0 : p a 0 < v 0) (hu : OnCirc (p a) (p b) u) (hv : OnCirc (p a) (p b) v)
    (lu : (p a 1 - u 1) * (p z 0 - p a 0) = (u 0 - p a 0) * (p a 1 - p z 1)) (lv : (p a 1 - v 1) * (p z 0 - p a 0) = (v 0 - p a 0) * (p a 1 - p z 1)) : u 0 = v 0 := by
  have hab := fiveQuiet_lt R.rd.pair
  have hA := R.tenth.1
  have e1 := (onCirc_iff hab).1 hu
  have e2 := (onCirc_iff hab).1 hv
  have h1 := fiveHidden_meet (W := p b 0 - p a 0) hA (sub_pos.2 u0) lu (by linear_combination e1)
  have h2 := fiveHidden_meet (W := p b 0 - p a 0) hA (sub_pos.2 v0) lv (by linear_combination e2)
  have h3 : (u 0 - v 0) * ((p z 0 - p a 0) ^ 2 + (p a 1 - p z 1) ^ 2) = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.1 h3 with h | h
  · linarith
  · nlinarith [sq_nonneg (p a 1 - p z 1), mul_pos hA hA]

theorem fiveHidden_betweenLine {i l j : Fin n} (h : StageInside.Between p i l j) (hi : (p a 1 - p i 1) * (p z 0 - p a 0) = (p i 0 - p a 0) * (p a 1 - p z 1))
    (hj : (p a 1 - p j 1) * (p z 0 - p a 0) = (p j 0 - p a 0) * (p a 1 - p z 1)) : (p a 1 - p l 1) * (p z 0 - p a 0) = (p l 0 - p a 0) * (p a 1 - p z 1) := by
  obtain ⟨t, -, -, h0, h1⟩ := h
  rw [h0, h1]; linear_combination (1 - t) * hi + t * hj

/-- If `l` is strictly between `i` and `j`, and `l`, `j` are on the line, then `i` is on it. -/
theorem fiveHidden_lineBetween {i l j : Fin n} (h : StageInside.Between p i l j) (hl : (p a 1 - p l 1) * (p z 0 - p a 0) = (p l 0 - p a 0) * (p a 1 - p z 1))
    (hj : (p a 1 - p j 1) * (p z 0 - p a 0) = (p j 0 - p a 0) * (p a 1 - p z 1)) : (p a 1 - p i 1) * (p z 0 - p a 0) = (p i 0 - p a 0) * (p a 1 - p z 1) := by
  obtain ⟨t, t0, t1, h0, h1⟩ := h
  rw [h0, h1] at hl
  have : (1 - t) * ((p a 1 - p i 1) * (p z 0 - p a 0) - (p i 0 - p a 0) * (p a 1 - p z 1)) = 0 := by linear_combination hl - t * hj
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

theorem fiveHidden_occOf (h : (p a 1 - p y 1) * (p z 0 - p a 0) = (p y 0 - p a 0) * (p a 1 - p z 1)) (h0 : p y 0 < p z 0) : FiveHiddenOcc p a z y :=
  ⟨by unfold turn; linarith, h0⟩

/-- **Who is on the line and moves leaves it.** -/
theorem FiveHiddenHalf.leaves (R : FiveHiddenHalf τ p q a b z y w) (h : FiveHiddenOcc p a z y) (hm : q y ≠ p y) : ¬ FiveHiddenOcc q a z y := by
  intro h'
  have M := R.rd.mv y R.rd.hy hm
  have ly := fiveHidden_occEq h
  have lq := fiveHidden_occEq h'
  rw [R.rest, R.rd.zq] at lq
  obtain ⟨ya, yb⟩ := fiveQuiet_inner.1 R.rd.hy
  obtain ⟨za, zb⟩ := fiveQuiet_inner.1 R.rd.hz
  obtain ⟨wa, wb⟩ := fiveQuiet_inner.1 R.rd.hw
  by_cases sz : SeesOpaque p y z
  · refine (M.free fun _ => ⟨z, R.rd.yz.symm, za, zb, sz, R.rd.zCirc⟩).off a z ya.symm R.rd.yz.symm za.symm M.sa sz ?_
    unfold turn; linear_combination -lq
  · obtain ⟨h1, h2⟩ := R.rd.hid sz
    have lw := fiveHidden_betweenLine (a := a) (z := z) h1 ly (by ring)
    refine (M.free fun hC => ⟨w, R.rd.yw.symm, wa, wb, h2, fun hw => ?_⟩).off a w ya.symm R.rd.yw.symm wa.symm M.sa h2 ?_
    · have e := R.one (R.rd.box R.rd.hy).1 (R.rd.box R.rd.hw).1 hC hw ly lw
      obtain ⟨t, t0, t1, e0, -⟩ := h1
      have := mul_pos t0 (sub_pos.2 h.2)
      linarith
    · have hA := R.tenth.1
      have : turn (p a) (p w) (q y) * (p z 0 - p a 0) = 0 := by unfold turn; linear_combination (q y 0 - p a 0) * lw - (p w 0 - p a 0) * lq
      exact (mul_eq_zero.1 this).resolve_right hA.ne'

/-- After a long move a robot is to the right of `z`. -/
theorem FiveHiddenHalf.long (R : FiveHiddenHalf τ p q a b z y w) (h1 : OnCirc (p a) (p b) (q y)) (h2 : p b 0 - p a 0 ≤ 3 * (p a 1 - q y 1)) : p z 0 < q y 0 := by
  have := (fiveHidden_tenth (fiveQuiet_lt R.rd.pair) h1 h2).1
  have := R.tenth.2
  linarith

/-- The order of the columns, with long moves of the robot on the right. -/
theorem FiveHiddenHalf.order (R : FiveHiddenHalf τ p q a b z y w) (hy : q y = p y ∨ FiveHiddenShort p y (q y)) (h : p y 0 < p w 0) (h' : q y 0 < p z 0) : q y 0 < q w 0 := by
  by_cases hw : q w = p w
  · exact fiveHidden_order hy (Or.inl hw) h
  rcases R.rd.symm.short hw with h1 | ⟨-, h1, -, h2, -⟩
  · exact fiveHidden_order hy (Or.inr h1.1) h
  · exact h'.trans (R.symm.long h1 h2)

/-- **Who comes to the line lands on the circle, to the left of the other one, which hid `z` from it.** -/
theorem FiveHiddenHalf.comes (R : FiveHiddenHalf τ p q a b z y w) (h : ¬ FiveHiddenOcc p a z y) (h' : FiveHiddenOcc q a z y) :
    q y ≠ p y ∧ p y 0 ≤ p z 0 ∧ p w 0 ≤ p z 0 ∧ p y 0 ≤ p w 0 ∧ FiveHiddenShort p y (q y) ∧ OnCirc (p a) (p b) (q y) ∧ (OnCirc (p a) (p b) (p y) → q y 0 < p y 0) ∧ q y 0 < q w 0 ∧
      (q y 0 - p a 0) * ((p z 0 - p a 0) ^ 2 + (p a 1 - p z 1) ^ 2) = (p z 0 - p a 0) ^ 2 * (p b 0 - p a 0) := by
  have hm : q y ≠ p y := fun e => h (by unfold FiveHiddenOcc at h' ⊢; rwa [e, R.rest, R.rd.zq] at h')
  have M := R.rd.mv y R.rd.hy hm
  have lq := fiveHidden_occEq h'
  have xq := h'.2
  rw [R.rest, R.rd.zq] at lq
  rw [R.rd.zq] at xq
  have hab := fiveQuiet_lt R.rd.pair
  obtain ⟨ya, yb⟩ := fiveQuiet_inner.1 R.rd.hy
  obtain ⟨za, zb⟩ := fiveQuiet_inner.1 R.rd.hz
  obtain ⟨A0, A1⟩ := R.tenth
  obtain ⟨y0, y1, y2, y3, -⟩ := R.rd.box R.rd.hy
  rw [R.rest] at y3
  have sz : ¬ SeesOpaque p y z := fun sz => by
    refine (M.free fun _ => ⟨z, R.rd.yz.symm, za, zb, sz, R.rd.zCirc⟩).off a z ya.symm R.rd.yz.symm za.symm M.sa sz ?_
    unfold turn; linear_combination -lq
  obtain ⟨⟨t, t0, t1, e0, e1⟩, sw⟩ := R.rd.hid sz
  have sh : FiveHiddenShort p y (q y) ∧ q y 0 ≠ p y 0 := by
    rcases R.rd.short hm with h1 | ⟨-, h1, -, h2, -⟩
    · exact h1
    · exact absurd (R.long h1 h2) (not_lt.2 xq.le)
  have yz : p y 0 ≤ p z 0 := by
    by_contra hno
    have h1 := sh.1 z (by intro h; exact hno h.ge)
    rw [abs_of_neg (show p z 0 - p y 0 < 0 by linarith)] at h1
    have := (abs_lt.1 h1).1
    linarith
  have wz : p w 0 ≤ p z 0 := by rw [e0]; nlinarith
  have yw : p y 0 ≤ p w 0 := by rw [e0]; nlinarith
  have hcirc : OnCirc (p a) (p b) (p y) → OnCirc (p a) (p b) (q y) ∧ q y 0 < p y 0 := fun hC => by
    rcases M.circle hC with h1 | h1 | h1
    · refine ⟨h1.1, ?_⟩
      have h2 := h1.2.2.2 (by linarith)
      by_contra hno
      nlinarith
    · have := (abs_lt.1 (show |2 * p y 0 - (p a 0 + p b 0)| < 2 / 5 * (p b 0 - p a 0) by linarith [h1.2.2.2.2.1])).1
      linarith
    · exact absurd (R.long h1.1 h1.2.2.1) (not_lt.2 xq.le)
  have hon : OnCirc (p a) (p b) (q y) := by
    by_cases hC : OnCirc (p a) (p b) (p y)
    · exact (hcirc hC).1
    obtain ⟨i1, -, i3⟩ := M.inside hC
    have i1 := i1 (by linarith)
    have lt : p y 0 < p z 0 := by linarith
    have ltw : p y 0 < p w 0 := by rw [e0]; linarith [mul_pos t0 (sub_pos.2 lt)]
    refine (i3.resolve_right fun h => R.rd.calm (fun h => absurd h ltw.ne') (fun h => absurd h lt.ne') (fun _ _ h => by rcases h with h | h <;> linarith [h.1, h.2]) h.1).1
  have ord : q y 0 < q w 0 := by
    rcases yw.lt_or_eq with h1 | h1
    · exact R.order (Or.inr sh.1) h1 xq
    · have h2 : p y 0 = p z 0 := by
        rcases yz.lt_or_eq with h2 | h2
        · have := mul_pos t0 (sub_pos.2 h2); linarith
        · exact h2
      have hC : OnCirc (p a) (p b) (p y) := by
        by_contra hC
        have := (M.inside hC).1 (by linarith)
        linarith
      have h3 : q w = p w := by
        by_contra hw
        have D := (inDisc_iff hab).1 (R.rd.mv w R.rd.hw hw).disc
        have C := (onCirc_iff hab).1 hC
        rw [← h1, ← C] at D
        have lz : p z 1 < p y 1 := by
          have o := R.rd.wide
          rw [← h2, ← C] at o
          have := (R.rd.box R.rd.hz).2.2.1
          nlinarith
        have : p w 1 < p y 1 := by rw [e1]; nlinarith
        nlinarith [(R.rd.box R.rd.hw).2.2.1]
      rw [h3, ← h1, h2]; exact xq
  have C := (onCirc_iff hab).1 hon
  exact ⟨hm, yz, wz, yw, sh.1, hon, fun hC => (hcirc hC).2, ord, fiveHidden_meet A0 (sub_pos.2 y3) lq (by linear_combination C)⟩

end Line

/-! ## At most one return to the line -/

section Closed

variable {n m : ℕ} {p q : Config n} {τ : Set (Fin n)} {a b y w z k : Fin n}

/-- After this nobody comes to the line from `a` to `z`: `y` is to the right of `z`, or it is to the left of `w` and to the left of the place where the line leaves the disc. -/
def FiveHiddenClosed (p : Config n) (a b z y w : Fin n) : Prop := p z 0 < p y 0 ∨
  (p y 0 < p w 0 ∧ (p y 0 - p a 0) * ((p z 0 - p a 0) ^ 2 + (p a 1 - p z 1) ^ 2) ≤ (p z 0 - p a 0) ^ 2 * (p b 0 - p a 0) ∧
    (OnCirc (p a) (p b) (p y) ∨ 4 * ((p y 0 - p a 0) * ((p z 0 - p a 0) ^ 2 + (p a 1 - p z 1) ^ 2)) ≤ (p z 0 - p a 0) ^ 2 * (p b 0 - p a 0)))

theorem FiveHiddenHalf.left (R : FiveHiddenHalf τ p q a b z y w) {x : ℝ}
    (h : (x - p a 0) * ((p z 0 - p a 0) ^ 2 + (p a 1 - p z 1) ^ 2) ≤ (p z 0 - p a 0) ^ 2 * (p b 0 - p a 0)) : x < p z 0 := by
  have h1 := R.rd.wide
  have hA := R.tenth.1
  by_contra hno
  have h2 : (p z 0 - p a 0) * ((p z 0 - p a 0) * (p b 0 - p a 0)) < (p z 0 - p a 0) * ((p z 0 - p a 0) ^ 2 + (p a 1 - p z 1) ^ 2) := mul_lt_mul_of_pos_left (by linarith) hA
  have h3 : (p z 0 - p a 0) * ((p z 0 - p a 0) ^ 2 + (p a 1 - p z 1) ^ 2) ≤ (x - p a 0) * ((p z 0 - p a 0) ^ 2 + (p a 1 - p z 1) ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- **A return makes the line closed.** -/
theorem FiveHiddenHalf.closes (R : FiveHiddenHalf τ p q a b z y w) (h : ¬ FiveHiddenOcc p a z y) (h' : FiveHiddenOcc q a z y) : FiveHiddenClosed q a b z y w := by
  obtain ⟨-, -, -, -, -, h1, -, h2, h3⟩ := R.comes h h'
  refine Or.inr ⟨h2, ?_⟩
  rw [R.rest, R.rd.zq, h3]
  have hA := R.tenth.1
  have hW := fiveQuiet_lt R.rd.pair
  rcases R.rd.quad with h | h
  · rw [h.2]; exact ⟨le_refl _, Or.inl h1⟩
  · rw [R.rest] at h
    have h4 := mul_le_mul_of_nonneg_left h (sq_nonneg (p z 0 - p a 0))
    have h5 := mul_pos (pow_pos hA 2) (sub_pos.2 hW)
    exact ⟨by linarith, Or.inr (by linarith)⟩

/-- **No second return.** -/
theorem FiveHiddenHalf.shut (R : FiveHiddenHalf τ p q a b z y w) (h : FiveHiddenClosed p a b z y w) :
    (¬ FiveHiddenOcc p a z y → ¬ FiveHiddenOcc q a z y) ∧ (¬ FiveHiddenOcc p a z w → ¬ FiveHiddenOcc q a z w) := by
  have hA := R.tenth.1
  have hK : 0 < (p z 0 - p a 0) ^ 2 + (p a 1 - p z 1) ^ 2 := by positivity
  constructor <;> intro h1 h2
  · obtain ⟨-, g1, -, -, g2, -, g3, -, g4⟩ := R.comes h1 h2
    rcases h with h | ⟨h3, h4, h5⟩
    · linarith
    rcases h5 with h5 | h5
    · have := mul_lt_mul_of_pos_right (g3 h5) hK
      linarith
    · have y0 := (R.rd.box R.rd.hy).1
      have h6 := g2 a y0.ne
      rw [abs_of_neg (show p a 0 - p y 0 < 0 by linarith)] at h6
      have h7 : 3 * (q y 0 - p a 0) ≤ 4 * (p y 0 - p a 0) := by linarith [(abs_lt.1 h6).2]
      have := mul_le_mul_of_nonneg_right h7 hK.le
      have h8 := mul_pos (sub_pos.2 y0) hK
      linarith
  · obtain ⟨-, g1, g0, g5, -⟩ := R.symm.comes h1 h2
    rcases h with h | ⟨h3, -⟩ <;> linarith

/-- **Closed stays closed.** -/
theorem FiveHiddenHalf.closed (R : FiveHiddenHalf τ p q a b z y w) (h : FiveHiddenClosed p a b z y w) : FiveHiddenClosed q a b z y w := by
  have hA := R.tenth.1
  have hK : 0 < (p z 0 - p a 0) ^ 2 + (p a 1 - p z 1) ^ 2 := by positivity
  have hab := fiveQuiet_lt R.rd.pair
  have y0 := (R.rd.box R.rd.hy).1
  unfold FiveHiddenClosed
  rw [R.rest, R.rd.zq]
  rcases h with h | ⟨h3, h4, h5⟩
  · left
    by_cases hm : q y = p y
    · rwa [hm]
    rcases R.rd.short hm with h1 | ⟨-, h1, -, h2, -⟩
    · have h6 := h1.1 z h.ne
      rw [abs_of_neg (show p z 0 - p y 0 < 0 by linarith)] at h6
      linarith [(abs_lt.1 h6).1]
    · exact R.long h1 h2
  have lz := R.left h4
  have h45 := mul_pos (pow_pos hA 2) (sub_pos.2 hab)
  -- from the bound for the old width to the new one
  have fin : (q y = p y ∨ FiveHiddenShort p y (q y)) → (q y 0 - p a 0) * ((p z 0 - p a 0) ^ 2 + (p a 1 - p z 1) ^ 2) ≤ (p z 0 - p a 0) ^ 2 * (p b 0 - p a 0) →
      (OnCirc (p a) (p b) (q y) ∨ 4 * ((q y 0 - p a 0) * ((p z 0 - p a 0) ^ 2 + (p a 1 - p z 1) ^ 2)) ≤ (p z 0 - p a 0) ^ 2 * (p b 0 - p a 0)) →
      p z 0 < q y 0 ∨ (q y 0 < q w 0 ∧ (q y 0 - p a 0) * ((p z 0 - p a 0) ^ 2 + (p a 1 - p z 1) ^ 2) ≤ (p z 0 - p a 0) ^ 2 * (q b 0 - p a 0) ∧
        (OnCirc (p a) (q b) (q y) ∨ 4 * ((q y 0 - p a 0) * ((p z 0 - p a 0) ^ 2 + (p a 1 - p z 1) ^ 2)) ≤ (p z 0 - p a 0) ^ 2 * (q b 0 - p a 0))) := fun g0 g1 g2 => by
    refine Or.inr ⟨R.order g0 h3 (R.left g1), ?_⟩
    rcases R.rd.quad with h | h
    · rw [h.2]; exact ⟨g1, g2⟩
    · rw [R.rest] at h
      have h4 := mul_le_mul_of_nonneg_left h (sq_nonneg (p z 0 - p a 0))
      exact ⟨by linarith, Or.inr (by linarith)⟩
  by_cases hm : q y = p y
  · exact fin (Or.inl hm) (by rwa [hm]) (by rwa [hm])
  have M := R.rd.mv y R.rd.hy hm
  rcases R.rd.short hm with h1 | ⟨-, h1, -, h2, -⟩
  swap
  · exact Or.inl (R.long h1 h2)
  by_cases hC : OnCirc (p a) (p b) (p y)
  · have ten := R.tenth.2
    rcases M.circle hC with g | g | g
    · refine fin (Or.inr h1.1) ?_ (Or.inl g.1)
      have h2 := g.2.2.2 (by linarith)
      have : q y 0 < p y 0 := by
        by_contra hno
        nlinarith
      have := mul_lt_mul_of_pos_right this hK
      linarith
    · have := (abs_lt.1 (show |2 * p y 0 - (p a 0 + p b 0)| < 2 / 5 * (p b 0 - p a 0) by linarith [g.2.2.2.2.1])).1
      linarith
    · exact Or.inl (R.long g.1 g.2.2.1)
  · have h5 := h5.resolve_left hC
    have hon : OnCirc (p a) (p b) (q y) := ((M.inside hC).2.2.resolve_right fun h =>
      R.rd.calm (fun h => absurd h h3.ne') (fun h => absurd h lz.ne') (fun _ _ h => by rcases h with h | h <;> linarith [h.1, h.2]) h.1).1
    refine fin (Or.inr h1.1) ?_ (Or.inl hon)
    have h6 := h1.1 a y0.ne
    rw [abs_of_neg (show p a 0 - p y 0 < 0 by linarith)] at h6
    have h7 : 3 * (q y 0 - p a 0) ≤ 4 * (p y 0 - p a 0) := by linarith [(abs_lt.1 h6).2]
    have := mul_le_mul_of_nonneg_right h7 hK.le
    linarith

end Closed

/-! ## The robot on the line, and the other one -/

section Block

variable {n m : ℕ} {p q : Config n} {τ : Set (Fin n)} {a b h w z k : Fin n}

/-- `w` is strictly between `h` and the end `b`. -/
abbrev FiveHiddenOn (p : Config n) (b h w : Fin n) : Prop := StageInside.Between p h w b

/-- The robot `h` on the line rests; `w` is not on the line. -/
structure FiveHiddenRest (τ : Set (Fin n)) (p q : Config n) (a b z h w : Fin n) : Prop where
  half : FiveHiddenHalf τ p q a b z h w
  occ : FiveHiddenOcc p a z h
  disc : InDisc (p a) (p b) (p h)
  still : q h = p h
  not : ¬ FiveHiddenOcc p a z w

theorem FiveHiddenHalf.upper (R : FiveHiddenHalf τ p q a b z h w) (o : FiveHiddenOcc p a z h) : p z 1 < p h 1 := by
  have l := fiveHidden_occEq o
  have A0 := R.tenth.1
  have := R.steep
  have d0 : 0 < p a 1 - p z 1 := by linarith
  have := mul_lt_mul_of_pos_right (sub_lt_sub_right o.2 (p a 0)) d0
  rw [← l] at this
  have h1 : (p a 1 - p h 1) * (p z 0 - p a 0) < (p a 1 - p z 1) * (p z 0 - p a 0) := by linarith
  linarith [lt_of_mul_lt_mul_right h1 A0.le]

/-- A place strictly between a robot of the disc and the end `b` is strictly inside. -/
theorem fiveHidden_inner (H : Pair (-1) p a b) (hh : h ∈ fiveQuietInner a b) (D : InDisc (p a) (p b) (p h)) {x : P} (o : ∃ t, 0 < t ∧ t < 1 ∧ x 0 = p h 0 + t * (p b 0 - p h 0) ∧ x 1 = p h 1 + t * (p b 1 - p h 1)) :
    InDisc (p a) (p b) x ∧ ¬ OnCirc (p a) (p b) x ∧ p h 0 < x 0 ∧ p h 1 < x 1 := by
  have hab := fiveQuiet_lt H
  obtain ⟨t, t0, t1, e0, e1⟩ := o
  obtain ⟨h0, h1⟩ := fiveQuiet_strict H hh
  have h2 := fiveQuiet_low H hh
  rw [H.lev] at e1
  have D := (inDisc_iff hab).1 D
  rw [inDisc_iff hab, onCirc_iff hab, e0, e1]
  have t2 := mul_pos t0 (sub_pos.2 t1)
  have k : (p h 0 + t * (p b 0 - p h 0) - p a 0) * (p b 0 - (p h 0 + t * (p b 0 - p h 0))) - (p h 1 + t * (p a 1 - p h 1) - p a 1) ^ 2 =
      (1 - t) ^ 2 * ((p h 0 - p a 0) * (p b 0 - p h 0) - (p h 1 - p a 1) ^ 2) + t * (1 - t) * ((p b 0 - p h 0) * (p b 0 - p a 0)) := by ring
  have k1 := mul_nonneg (sq_nonneg (1 - t)) (sub_nonneg.2 D)
  have k2 := mul_pos t2 (mul_pos (sub_pos.2 h1) (sub_pos.2 hab))
  exact ⟨by linarith, fun h => by linarith, by linarith [mul_pos t0 (sub_pos.2 h1)], by linarith [mul_pos t0 (sub_pos.2 h2)]⟩

/-- A robot that moves does not come into the column of `z`. -/
theorem FiveHiddenHalf.column (R : FiveHiddenHalf τ p q a b z h w) (hm : q w ≠ p w) : q w 0 ≠ p z 0 := by
  rcases R.rd.symm.short hm with h1 | ⟨-, h1, -, h2, -⟩
  · by_cases e : p z 0 = p w 0
    · rw [e]; exact h1.2
    · intro h3
      have := h1.1 z e
      rw [h3] at this
      linarith [abs_nonneg (p z 0 - p w 0)]
  · exact (R.symm.long h1 h2).ne'

/-- **`w` does not come between `h` and `b` as long as `b` rests.** -/
theorem FiveHiddenRest.away (R : FiveHiddenRest τ p q a b z h w) (hm : q w ≠ p w) (hb : q b = p b) : ¬ FiveHiddenOn q b h w := by
  intro o
  have H := R.half.rd.pair
  have hab := fiveQuiet_lt H
  have M := R.half.rd.mv w R.half.rd.hw hm
  have o' : ∃ t, 0 < t ∧ t < 1 ∧ q w 0 = p h 0 + t * (p b 0 - p h 0) ∧ q w 1 = p h 1 + t * (p b 1 - p h 1) := by
    obtain ⟨t, h⟩ := o; rw [R.still, hb] at h; exact ⟨t, h⟩
  obtain ⟨-, i2, i3, i4⟩ := fiveHidden_inner H R.half.rd.hy R.disc o'
  obtain ⟨wa, wb⟩ := fiveQuiet_inner.1 R.half.rd.hw
  obtain ⟨ha, hb'⟩ := fiveQuiet_inner.1 R.half.rd.hy
  obtain ⟨za, zb⟩ := fiveQuiet_inner.1 R.half.rd.hz
  have lh := fiveHidden_occEq R.occ
  by_cases sh : SeesOpaque p w h
  · refine (M.free fun hC => ?_).off h b R.half.rd.yw wb.symm hb' sh M.sb ?_
    · by_contra hno
      push Not at hno
      have sz : ¬ SeesOpaque p w z := fun s => R.half.rd.zCirc (hno z R.half.rd.wz.symm za zb s)
      obtain ⟨g1, g2⟩ := R.half.rd.symm.hid sz
      have ch := hno h R.half.rd.yw ha hb' sh
      have lw := fiveHidden_lineBetween (a := a) (z := z) g1 lh (by ring)
      have e := R.half.one (R.half.rd.box R.half.rd.hw).1 (R.half.rd.box R.half.rd.hy).1 hC ch lw lh
      obtain ⟨t, t0, t1, e0, -⟩ := g1
      have := R.occ.2
      nlinarith
    · obtain ⟨t, -, -, e0, e1⟩ := o'
      unfold turn; rw [e0, e1]; ring
  · obtain ⟨⟨t, t0, t1, -, e1⟩, sz⟩ := R.half.rd.symm.hid' sh
    have up := R.half.upper R.occ
    by_cases hC : OnCirc (p a) (p b) (p w)
    · rcases M.circle hC with g | g | g
      · exact i2 g.1
      · exact R.half.rd.out (g.2.2.2.2.2.2 z R.half.rd.hz R.half.rd.wz.symm sz)
      · exact R.half.rd.zCirc (g.2.2.2 z R.half.rd.hz R.half.rd.wz.symm sz)
    · have dn : q w 1 < p w 1 := by
        rcases (M.free fun h => absurd h hC).kind with g | g
        · exact g.2.1
        · exact absurd g.1 hC
      nlinarith

/-- A robot between the ends stays between the old ends. -/
theorem FiveHiddenHalf.between (R : FiveHiddenHalf τ p q a b z h w) : q w 0 < p b 0 := by
  have w1 := (R.rd.box R.rd.hw).2.1
  by_cases hm : q w = p w
  · rwa [hm]
  rcases R.rd.symm.short hm with h1 | ⟨-, h1, -, h2, -⟩
  · have h6 := h1.1 b w1.ne'
    rw [abs_of_pos (sub_pos.2 w1)] at h6
    linarith [(abs_lt.1 h6).2]
  · have := (fiveHidden_tenth (fiveQuiet_lt R.rd.pair) h1 h2).2
    linarith [fiveQuiet_lt R.rd.pair]

/-- `4 * (column of w) ≤ W` at each round at which `w` is between `h` and `b`; not in the column of `z`. -/
def FiveHiddenNear (p : Config n) (a b z h w : Fin n) : Prop := p w 0 ≠ p z 0 ∧ (FiveHiddenOn p b h w → 4 * (p w 0 - p a 0) ≤ p b 0 - p a 0)

theorem FiveHiddenRest.near (R : FiveHiddenRest τ p q a b z h w) (hm : q w ≠ p w) : FiveHiddenNear q a b z h w := by
  refine ⟨by rw [R.half.rd.zq]; exact R.half.column hm, fun o => ?_⟩
  rcases R.half.rd.quad with g | g
  · exact absurd o (R.away hm g.2)
  have := R.half.between
  rw [R.half.rest] at g ⊢
  linarith

theorem FiveHiddenRest.nearStay (R : FiveHiddenRest τ p q a b z h w) (N : FiveHiddenNear p a b z h w) : FiveHiddenNear q a b z h w := by
  by_cases hm : q w = p w
  · refine ⟨by rw [hm, R.half.rd.zq]; exact N.1, fun o => ?_⟩
    have w1 := (R.half.rd.box R.half.rd.hw).2.1
    rcases R.half.rd.quad with g | g
    · unfold FiveHiddenOn StageInside.Between at o
      rw [hm, R.still, g.2] at o
      rw [hm, R.half.rest, g.2]; exact N.2 o
    · rw [R.half.rest] at g ⊢; rw [hm]; linarith
  · exact R.near hm

/-- `w` is deeper than `h` for good. -/
structure FiveHiddenDeep (p : Config n) (a b h w : Fin n) : Prop where
  col : p h 0 < p w 0
  dep : p w 1 ≤ p h 1
  rat : OnCirc (p a) (p b) (p w) → ¬ FiveSingleBlindRat (p a) (p b) (p w) ∨ 2 * (p w 0 - p a 0) < p b 0 - p a 0

theorem FiveHiddenDeep.off (D : FiveHiddenDeep p a b h w) (H : Pair (-1) p a b) (hh : h ∈ fiveQuietInner a b) : ¬ FiveHiddenOn p b h w := fun ⟨t, t0, t1, _, e1⟩ => by
  have := fiveQuiet_low H hh
  rw [H.lev] at e1
  have := mul_pos t0 (sub_pos.2 this)
  linarith [D.dep]

/-- On the circle and not further right than `h` is from the right end: deeper than `h`. -/
theorem fiveHidden_circDeep {A B u v : P} (hab : A 0 < B 0) (hu : InDisc A B u) (hv : OnCirc A B v) (lv : v 1 < A 1) (h1 : u 0 < v 0) (h2 : v 0 - A 0 ≤ B 0 - u 0) : v 1 ≤ u 1 := by
  have e1 := (inDisc_iff hab).1 hu
  have e2 := (onCirc_iff hab).1 hv
  by_contra hno
  have h3 : (v 1 - A 1) ^ 2 < (u 1 - A 1) ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 h2)]

/-- What a landing on the circle means for the next width. -/
theorem FiveHiddenHalf.ratNext (R : FiveHiddenHalf τ p q a b z h w)
    (h : OnCirc (p a) (p b) (q w) → ¬ FiveSingleBlindRat (p a) (p b) (q w) ∨ 2 * (q w 0 - p a 0) < p b 0 - p a 0) :
    OnCirc (q a) (q b) (q w) → ¬ FiveSingleBlindRat (q a) (q b) (q w) ∨ 2 * (q w 0 - q a 0) < q b 0 - q a 0 := by
  rcases R.rd.quad with g | g
  · rw [g.1, g.2]; exact h
  · intro _
    have := R.between
    rw [R.rest] at g ⊢
    right; linarith [fiveQuiet_lt R.rd.pair]

/-- **Deep stays deep.** -/
theorem FiveHiddenRest.deepStay (R : FiveHiddenRest τ p q a b z h w) (D : FiveHiddenDeep p a b h w) : FiveHiddenDeep q a b h w := by
  by_cases hm : q w = p w
  · exact ⟨by rw [hm, R.still]; exact D.col, by rw [hm, R.still]; exact D.dep, R.half.ratNext (by rw [hm]; exact D.rat)⟩
  have hab := fiveQuiet_lt R.half.rd.pair
  have M := R.half.rd.mv w R.half.rd.hw hm
  obtain ⟨wa, wb⟩ := fiveQuiet_inner.1 R.half.rd.hw
  obtain ⟨za, zb⟩ := fiveQuiet_inner.1 R.half.rd.hz
  have sz : SeesOpaque p w z := by
    by_contra sz
    obtain ⟨⟨t, t0, t1, e0, -⟩, -⟩ := R.half.rd.symm.hid sz
    have := R.occ.2
    have := D.col
    have h1 : 0 < (1 - t) * (p w 0 - p h 0) := mul_pos (by linarith) (by linarith)
    have h2 : 0 < t * (p z 0 - p h 0) := mul_pos t0 (by linarith)
    linarith
  have K := M.free fun _ => ⟨z, R.half.rd.wz.symm, za, zb, sz, R.half.rd.zCirc⟩
  have hsh : FiveHiddenShort p w (q w) := K.short
  have col : q h 0 < q w 0 := fiveHidden_order (Or.inl R.still) (Or.inr hsh) D.col
  refine ⟨col, ?_, R.half.ratNext fun h => Or.inl (K.rat h)⟩
  rw [R.still] at col ⊢
  by_cases hC : OnCirc (p a) (p b) (p w)
  · have left : 2 * (p w 0 - p a 0) < p b 0 - p a 0 := by
      rcases D.rat hC with g | g
      swap
      · exact g
      rcases K.kind with k | ⟨-, -, -, k⟩
      · exact absurd hC k.1
      obtain ⟨u, uw, -, uo, ut⟩ := k.resolve_left g
      obtain ⟨ca, cb⟩ := circ_ends (q := p) (a := a) (b := b) R.half.rd.pair.lev.symm
      have ua : u ≠ a := fun h => uo (by rw [h]; exact le_of_eq ca)
      have ub : u ≠ b := fun h => uo (by rw [h]; exact le_of_eq cb)
      have uz : u = z := by
        rcases R.half.rd.only u (fiveQuiet_inner.2 ⟨ua, ub⟩) with h | h | h
        · exact h
        · exact absurd R.disc (h ▸ uo)
        · exact absurd h uw
      rw [uz] at ut
      have C := (onCirc_iff hab).1 hC
      have A0 := R.half.tenth.1
      have B0 := (R.half.rd.box R.half.rd.hw)
      rcases ut with ut | ut
      · exfalso
        have l : (p a 1 - p w 1) * (p z 0 - p a 0) = (p w 0 - p a 0) * (p a 1 - p z 1) := by unfold turn at ut; linarith
        have := R.half.left (fiveHidden_meet (W := p b 0 - p a 0) A0 (sub_pos.2 B0.1) l (by linear_combination C)).le
        exact R.not (fiveHidden_occOf l this)
      · have l : (p a 1 - p w 1) * (p b 0 - p z 0) = (p b 0 - p w 0) * (p a 1 - p z 1) := by unfold turn at ut; rw [R.half.rd.pair.lev] at ut; linarith
        have f := R.half.flat
        have b0 : 0 < p b 0 - p z 0 := sub_pos.2 (R.half.rd.box R.half.rd.hz).2.1
        have b1 : 0 < p b 0 - p w 0 := sub_pos.2 B0.2.1
        have h1 : 3 * (p a 1 - p w 1) * (p b 0 - p z 0) ≤ (p b 0 - p w 0) * (p b 0 - p z 0) := by nlinarith
        have h2 : 3 * (p a 1 - p w 1) ≤ p b 0 - p w 0 := le_of_mul_le_mul_right h1 b0
        have h3 : 9 * (p w 0 - p a 0) ≤ p b 0 - p w 0 := by
          have h4 : 9 * (p w 1 - p a 1) ^ 2 ≤ (p b 0 - p w 0) ^ 2 := by nlinarith [B0.2.2.1]
          rw [C] at h4
          by_contra hno
          nlinarith
        linarith [B0.1]
    rcases M.circle hC with g | g | g
    · have h2 := g.2.2.2 (by linarith)
      have h3 : q w 0 < p w 0 := by by_contra hno; nlinarith
      refine fiveHidden_circDeep hab R.disc g.1 K.low col ?_
      linarith
    · exact absurd (g.2.2.2.2.2.2 z R.half.rd.hz R.half.rd.wz.symm sz) R.half.rd.out
    · exact absurd (g.2.2.2 z R.half.rd.hz R.half.rd.wz.symm sz) R.half.rd.zCirc
  · rcases K.kind with g | g
    · exact g.2.1.le.trans D.dep
    · exact absurd g.1 hC

/-- `w` is less deep than `h`, strictly inside, in the left quarter and not above `z`. -/
structure FiveHiddenShallow (p : Config n) (a b z h w : Fin n) : Prop where
  col : p h 0 < p w 0
  dep : p h 1 < p w 1
  ne : p w 0 ≠ p z 0
  left : 4 * (p w 0 - p a 0) ≤ p b 0 - p a 0
  disc : InDisc (p a) (p b) (p w)
  circ : ¬ OnCirc (p a) (p b) (p w)

/-- **From there the first move makes `w` deeper than `h`.** -/
theorem FiveHiddenRest.deepen (R : FiveHiddenRest τ p q a b z h w) (S : FiveHiddenShallow p a b z h w) (hm : q w ≠ p w) : FiveHiddenDeep q a b h w := by
  have hab := fiveQuiet_lt R.half.rd.pair
  have M := R.half.rd.mv w R.half.rd.hw hm
  have K := M.free fun h => absurd h S.circ
  have hsh : FiveHiddenShort p w (q w) := K.short
  have col : q h 0 < q w 0 := fiveHidden_order (Or.inl R.still) (Or.inr hsh) S.col
  refine ⟨col, ?_, R.half.ratNext fun h => Or.inl (K.rat h)⟩
  rw [R.still] at col ⊢
  have hon : OnCirc (p a) (p b) (q w) := ((M.inside S.circ).2.2.resolve_right fun h =>
    R.half.rd.symm.calm (fun h => absurd h S.col.ne) (fun h => absurd h S.ne.symm) (fun h1 => absurd h1 S.dep.ne) h.1).1
  refine fiveHidden_circDeep hab R.disc hon K.low col ?_
  have w0 := (R.half.rd.box R.half.rd.hw).1
  have h6 := hsh a w0.ne
  rw [abs_of_neg (show p a 0 - p w 0 < 0 by linarith)] at h6
  have := (abs_lt.1 h6).2
  have := R.half.tenth.2
  have := R.occ.2
  have := S.left
  linarith

theorem FiveHiddenRest.shallowStay (R : FiveHiddenRest τ p q a b z h w) (S : FiveHiddenShallow p a b z h w) (hm : q w = p w) : FiveHiddenShallow q a b z h w := by
  have hab := fiveQuiet_lt R.half.rd.pair
  have hab' := fiveQuiet_lt R.half.rd.rd.pair
  have w0 := (R.half.rd.box R.half.rd.hw).1
  have key : InDisc (q a) (q b) (q w) ∧ ¬ OnCirc (q a) (q b) (q w) := by
    rcases R.half.rd.quad with g | g
    · rw [hm, g.1, g.2]; exact ⟨S.disc, S.circ⟩
    have D := (inDisc_iff hab).1 S.disc
    rw [inDisc_iff hab', onCirc_iff hab', hm, R.half.rest]
    rw [R.half.rest] at g
    have h1 := mul_pos (sub_pos.2 w0) (show 0 < q b 0 - p b 0 by linarith)
    exact ⟨by linarith, fun h => by linarith⟩
  refine ⟨by rw [hm, R.still]; exact S.col, by rw [hm, R.still]; exact S.dep, by rw [hm, R.half.rd.zq]; exact S.ne, ?_, key.1, key.2⟩
  have := R.half.rd.rd.right
  rw [hm, R.half.rest]; linarith [S.left]

/-- **`w` moves when it is active between `h` and `b`.** -/
theorem FiveHiddenRest.go (R : FiveHiddenRest τ p q a b z h w) (o : FiveHiddenOn p b h w) (hσ : w ∈ τ) : q w ≠ p w := by
  have up := R.half.upper R.occ
  obtain ⟨i1, i2, i3, i4⟩ := fiveHidden_inner R.half.rd.pair R.half.rd.hy R.disc o
  have se : ∀ e, e = a ∨ e = b → SeesOpaque p w e := fun e he => by
    by_contra hno
    rcases R.half.rd.symm.hidEnd he hno with g | g <;> linarith [g.2]
  have sh : SeesOpaque p w h := by
    by_contra hno
    obtain ⟨⟨t, t0, t1, -, e1⟩, -⟩ := R.half.rd.symm.hid' hno
    nlinarith
  refine R.half.rd.must w hσ R.half.rd.hw (se a (Or.inl rfl)) (se b (Or.inr rfl)) i1 (Or.inr ⟨i2, h, R.half.rd.hy, R.half.rd.yw, sh, b, Or.inr rfl, ?_⟩)
  obtain ⟨t, -, -, e0, e1⟩ := o
  unfold turn; rw [e0, e1]; ring

/-- **When `h` is active and rests, `w` is between `h` and `b`.** -/
theorem FiveHiddenRest.on (R : FiveHiddenRest τ p q a b z h w) (hσ : h ∈ τ) : FiveHiddenOn p b h w := by
  have up := R.half.upper R.occ
  have lh := fiveHidden_occEq R.occ
  have A0 := R.half.tenth.1
  by_contra no
  have sb : SeesOpaque p h b := by
    by_contra hno
    rcases R.half.rd.hidEnd (Or.inr rfl) hno with g | g
    · exact no g.1
    · linarith [g.2]
  have sa : SeesOpaque p h a := by
    by_contra hno
    rcases R.half.rd.hidEnd (Or.inl rfl) hno with g | g
    · have l := fiveHidden_betweenLine (a := a) (z := z) g.1 lh (by ring)
      obtain ⟨t, t0, t1, e0, -⟩ := g.1
      have := R.occ.2
      have := mul_pos t0 (sub_pos.2 (R.half.rd.box R.half.rd.hy).1)
      exact R.not (fiveHidden_occOf l (by linarith))
    · linarith [g.2]
  have sz : SeesOpaque p h z := by
    by_contra hno
    obtain ⟨g, -⟩ := R.half.rd.hid hno
    have l := fiveHidden_betweenLine (a := a) (z := z) g lh (by ring)
    obtain ⟨t, t0, t1, e0, -⟩ := g
    have := mul_pos (sub_pos.2 t1) (sub_pos.2 R.occ.2)
    exact R.not (fiveHidden_occOf l (by linarith))
  refine R.half.rd.must h hσ R.half.rd.hy sa sb R.disc (Or.inl ⟨z, R.half.rd.hz, sz, R.half.rd.out, fun _ => ⟨a, Or.inl rfl, (p z 0 - p h 0) / (p z 0 - p a 0), div_pos (sub_pos.2 R.occ.2) A0, ?_, ?_, ?_⟩⟩) R.still
  · rw [div_lt_one A0]; linarith [(R.half.rd.box R.half.rd.hy).1]
  · field_simp; ring
  · field_simp; linear_combination -lh

/-- **Two robots on the line: the upper one moves when it is active.** -/
theorem FiveHiddenHalf.both (R : FiveHiddenHalf τ p q a b z h w) (oh : FiveHiddenOcc p a z h) (ow : FiveHiddenOcc p a z w) (lt : p h 0 < p w 0) (D : InDisc (p a) (p b) (p h)) (hσ : h ∈ τ) : q h ≠ p h := by
  have hab := fiveQuiet_lt R.rd.pair
  have up := R.upper oh
  have lh := fiveHidden_occEq oh
  have lw := fiveHidden_occEq ow
  have A0 := R.tenth.1
  have d0 : 0 < p a 1 - p z 1 := by linarith [R.steep]
  have low : p w 1 < p h 1 := by
    have h1 := mul_pos (sub_pos.2 lt) d0
    have h2 : 0 < (p h 1 - p w 1) * (p z 0 - p a 0) := by linarith
    linarith [pos_of_mul_pos_left h2 A0.le]
  have se : ∀ e, e = a ∨ e = b → SeesOpaque p h e := fun e he => by
    by_contra hno
    rcases R.rd.hidEnd he hno with g | g <;> linarith [g.2]
  have sw : SeesOpaque p h w := by
    by_contra hno
    obtain ⟨⟨t, t0, t1, e0, -⟩, -⟩ := R.rd.hid' hno
    have := oh.2; have := ow.2
    nlinarith
  refine R.rd.must h hσ R.rd.hy (se a (Or.inl rfl)) (se b (Or.inr rfl)) D ?_
  obtain ⟨h0, -⟩ := R.rd.box R.rd.hy
  by_cases hC : OnCirc (p a) (p b) (p h)
  · have w0 : 0 < p w 0 - p a 0 := by linarith
    refine Or.inl ⟨w, R.rd.hw, sw, fun Dw => ?_, fun _ => ⟨a, Or.inl rfl, (p w 0 - p h 0) / (p w 0 - p a 0), div_pos (sub_pos.2 lt) w0, ?_, ?_, ?_⟩⟩
    · have C := (onCirc_iff hab).1 hC
      have Dw := (inDisc_iff hab).1 Dw
      have h1 := fiveHidden_meet (W := p b 0 - p a 0) A0 (sub_pos.2 h0) lh (by linear_combination C)
      have h2 : ((p a 1 - p w 1) * (p z 0 - p a 0)) ^ 2 ≤ (p w 0 - p a 0) * (p b 0 - p w 0) * (p z 0 - p a 0) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      rw [lw] at h2
      have h3 : (p w 0 - p a 0) * ((p w 0 - p a 0) * ((p z 0 - p a 0) ^ 2 + (p a 1 - p z 1) ^ 2)) ≤ (p w 0 - p a 0) * ((p z 0 - p a 0) ^ 2 * (p b 0 - p a 0)) := by linarith
      have h4 := le_of_mul_le_mul_left h3 w0
      have h5 := mul_pos (sub_pos.2 lt) (show 0 < (p z 0 - p a 0) ^ 2 + (p a 1 - p z 1) ^ 2 by positivity)
      linarith
    · rw [div_lt_one w0]; linarith
    · field_simp; ring
    · field_simp
      have : ((p h 1 - p w 1) * (p w 0 - p a 0) - (p w 0 - p h 0) * (p a 1 - p w 1)) * (p z 0 - p a 0) = 0 := by linear_combination -(p w 0 - p a 0) * lh + (p h 0 - p a 0) * lw
      linarith [(mul_eq_zero.1 this).resolve_right A0.ne']
  · refine Or.inr ⟨hC, w, R.rd.hw, R.rd.yw.symm, sw, a, Or.inl rfl, ?_⟩
    have : turn (p a) (p h) (p w) * (p z 0 - p a 0) = 0 := by unfold turn; linear_combination -(p h 0 - p a 0) * lw + (p w 0 - p a 0) * lh
    exact (mul_eq_zero.1 this).resolve_right A0.ne'

/-- **The robot of the line that `a` sees is the upper one.** -/
theorem FiveHiddenHalf.first (R : FiveHiddenHalf τ p q a b z h w) (oh : FiveHiddenOcc p a z h) (ow : FiveHiddenOcc p a z w) (s : SeesOpaque p a h) : p h 0 < p w 0 := by
  have lh := fiveHidden_occEq oh
  have lw := fiveHidden_occEq ow
  have A0 := R.tenth.1
  have h0 : 0 < p h 0 - p a 0 := sub_pos.2 (R.rd.box R.rd.hy).1
  have w0 : 0 < p w 0 - p a 0 := sub_pos.2 (R.rd.box R.rd.hw).1
  have key : (p h 1 - p a 1) * (p w 0 - p a 0) = (p w 1 - p a 1) * (p h 0 - p a 0) := by
    have : ((p h 1 - p a 1) * (p w 0 - p a 0) - (p w 1 - p a 1) * (p h 0 - p a 0)) * (p z 0 - p a 0) = 0 := by linear_combination -(p w 0 - p a 0) * lh + (p h 0 - p a 0) * lw
    linarith [(mul_eq_zero.1 this).resolve_right A0.ne']
  by_contra hno
  rcases (not_lt.1 hno).lt_or_eq with g | g
  · refine s w (fiveQuiet_inner.1 R.rd.hw).1 R.rd.yw.symm ⟨1 - (p w 0 - p a 0) / (p h 0 - p a 0), (p w 0 - p a 0) / (p h 0 - p a 0), ?_, div_pos w0 h0, by ring, ?_⟩
    · rw [sub_pos, div_lt_one h0]; linarith
    · refine P_ext ?_ ?_
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; linear_combination key
  · refine R.rd.yw (R.rd.inj (P_ext g.symm ?_))
    rw [g] at key
    linarith [mul_right_cancel₀ h0.ne' key]

end Block

/-! ## Counting epochs -/

section Count

variable {k : ℕ} {σ : RoundSchedule (Fin k)}

theorem fiveHidden_mono {t : ℕ → ℕ} {N : ℕ} (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) {i j : ℕ} (h : i ≤ j) (hj : j ≤ N) : t i ≤ t j := by
  induction j, h using Nat.le_induction with
  | base => exact le_refl _
  | succ j h ih => exact (ih (by omega)).trans (hE j (by omega)).1

/-- A number that never grows, starts at `m` or less, and is not constant in `K` consecutive epochs: fewer than `(m + 1) * K` epochs. -/
theorem fiveHidden_count {Φ : ℕ → ℕ} {K : ℕ} (hK : 0 < K) : ∀ (m N : ℕ) (t : ℕ → ℕ), (∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) → (∀ r, t 0 ≤ r → r < t N → Φ (r + 1) ≤ Φ r) → Φ (t 0) ≤ m →
    (∀ i, i + K ≤ N → ¬ ∀ r, t i ≤ r → r ≤ t (i + K) → Φ r = Φ (t i)) → N < (m + 1) * K := by
  have down : ∀ {u v : ℕ}, (∀ r, u ≤ r → r < v → Φ (r + 1) ≤ Φ r) → ∀ r, u ≤ r → r ≤ v → Φ r ≤ Φ u := fun {u v} h r h1 => by
    induction r, h1 using Nat.le_induction with
    | base => exact fun _ => le_refl _
    | succ r h1 ih => exact fun h2 => (h r h1 h2).trans (ih (by omega))
  intro m
  induction m with
  | zero =>
    intro N t hE h1 h0 h2
    by_contra hN
    have hK' : K ≤ N := by omega
    refine h2 0 (by omega) fun r g1 g2 => ?_
    have := down h1 r g1 (g2.trans (fiveHidden_mono hE (by omega) (le_refl _)))
    omega
  | succ m ih =>
    intro N t hE h1 h0 h2
    by_contra hN
    have hK' : (m + 1 + 1) * K = (m + 1) * K + K := by ring
    have hN' : K ≤ N := by omega
    have g := h2 0 (by omega)
    push Not at g
    obtain ⟨r, g1, g2, g3⟩ := g
    rw [zero_add] at g2
    have g4 := down h1 r g1 (g2.trans (fiveHidden_mono hE hN' (le_refl _)))
    have g5 : Φ (t K) ≤ m := by
      have := down (u := r) (v := t K) (fun x x1 x2 => h1 x (g1.trans x1) (x2.trans_le (fiveHidden_mono hE hN' (le_refl _)))) (t K) g2 (le_refl _)
      omega
    have := ih (N - K) (fun i => t (K + i)) (fun i hi => hE (K + i) (by omega)) (fun x x1 x2 => h1 x ((fiveHidden_mono hE (by omega) (by omega)).trans x1) (by rwa [show K + (N - K) = N by omega] at x2)) g5
      (fun i hi h => h2 (K + i) (by omega) (by rwa [show K + (i + K) = K + i + K by omega] at h))
    omega

theorem fiveHidden_persist {P : ℕ → Prop} {x T : ℕ} (h : ∀ r, x ≤ r → r < T → P r → P (r + 1)) {u v : ℕ} (h1 : x ≤ u) (h2 : u ≤ v) (h3 : v ≤ T) (hu : P u) : P v := by
  induction v, h2 using Nat.le_induction with
  | base => exact hu
  | succ v h2 ih => exact h v (h1.trans h2) h3 (ih (by omega))

end Count

section HalfRun

variable {n m : ℕ} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {a b h w z y : Fin n} {x T : ℕ}

theorem FiveHiddenHalf.discNext {p q : Config n} {τ : Set (Fin n)} (R : FiveHiddenHalf τ p q a b z h w) (D : InDisc (p a) (p b) (p h)) (e : q h = p h) : InDisc (q a) (q b) (q h) := by
  have hab := fiveQuiet_lt R.rd.pair
  have h0 := (R.rd.box R.rd.hy).1
  rw [inDisc_iff (fiveQuiet_lt R.rd.rd.pair), e, R.rest]
  have := mul_nonneg (sub_pos.2 h0).le (sub_nonneg.2 R.rd.rd.right)
  linarith [(inDisc_iff hab).1 D]

/-- **Six epochs in which nobody leaves the line and nobody comes to it: impossible.**  `x`: the round in which `a` sees `h`. -/
theorem fiveHidden_six (C : ∀ r, x ≤ r → r < T → FiveHiddenHalf (σ r) (c r) (c (r + 1)) a b z h w) (oh : ∀ r, x ≤ r → r ≤ T → FiveHiddenOcc (c r) a z h)
    (ow : ∀ r, x ≤ r → r ≤ T → (FiveHiddenOcc (c r) a z w ↔ FiveHiddenOcc (c x) a z w)) (D : InDisc (c x a) (c x b) (c x h)) (s : SeesOpaque (c x) a h) {r1 r2 r3 r4 r5 : ℕ}
    (h1 : x ≤ r1) (h2 : r1 < r2) (h3 : r2 < r3) (h4 : r3 < r4) (h5 : r4 < r5) (h6 : r5 < T) (a1 : h ∈ σ r1) (a2 : w ∈ σ r2) (a3 : h ∈ σ r3) (a4 : w ∈ σ r4) (a5 : h ∈ σ r5) : False := by
  have still : ∀ r, x ≤ r → r < T → c (r + 1) h = c r h := fun r g1 g2 => by
    by_contra hm
    exact (C r g1 g2).leaves (oh r g1 g2.le) hm (oh (r + 1) (by omega) g2)
  have hc : ∀ r, x ≤ r → r ≤ T → c r h = c x h := fun r g1 g2 =>
    fiveHidden_persist (P := fun r => c r h = c x h) (fun r g1 g2 e => (still r g1 g2).trans e) (le_refl x) g1 g2 rfl
  have ac : ∀ r, x ≤ r → r ≤ T → c r a = c x a := fun r g1 g2 =>
    fiveHidden_persist (P := fun r => c r a = c x a) (fun r g1 g2 e => (C r g1 g2).rest.trans e) (le_refl x) g1 g2 rfl
  have hD : ∀ r, x ≤ r → r ≤ T → InDisc (c r a) (c r b) (c r h) := fun r g1 g2 =>
    fiveHidden_persist (P := fun r => InDisc (c r a) (c r b) (c r h)) (fun r g1 g2 e => (C r g1 g2).discNext e (still r g1 g2)) (le_refl x) g1 g2 D
  by_cases o : FiveHiddenOcc (c x) a z w
  · have wc : c r1 w = c x w := fiveHidden_persist (P := fun r => c r w = c x w) (fun r g1 g2 e => by
      by_contra hm
      have hm : c (r + 1) w ≠ c r w := fun h => hm (h.trans e)
      exact (C r g1 g2).symm.leaves ((ow r g1 g2.le).2 o) hm ((ow (r + 1) (by omega) g2).2 o)) (le_refl x) h1 (by omega) rfl
    have lt := (C x (le_refl x) (by omega)).first (oh x (le_refl x) (by omega)) o s
    exact (C r1 h1 (by omega)).both (oh r1 h1 (by omega)) ((ow r1 h1 (by omega)).2 o) (by rw [hc r1 h1 (by omega), wc]; exact lt) (hD r1 h1 (by omega)) a1 (still r1 h1 (by omega))
  have K : ∀ r, x ≤ r → r < T → FiveHiddenRest (σ r) (c r) (c (r + 1)) a b z h w := fun r g1 g2 =>
    ⟨C r g1 g2, oh r g1 g2.le, hD r g1 g2.le, still r g1 g2, fun h => o ((ow r g1 g2.le).1 h)⟩
  have on1 := (K r1 h1 (by omega)).on a1
  have on3 := (K r3 (by omega) (by omega)).on a3
  have on5 := (K r5 (by omega) h6).on a5
  have move : ∀ u v r, x ≤ u → u ≤ r → r < v → v < T → w ∈ σ r → FiveHiddenOn (c u) b h w → FiveHiddenOn (c v) b h w → ∃ r', u ≤ r' ∧ r' < v ∧ c (r' + 1) w ≠ c r' w := by
    intro u v r g1 g2 g3 g4 ar ⟨t, t0, t1, e0, e1⟩ ⟨t', t0', t1', e0', e1'⟩
    by_contra hno
    push Not at hno
    have wc : ∀ r, u ≤ r → r ≤ v → c r w = c u w := fun r f1 f2 =>
      fiveHidden_persist (P := fun r => c r w = c u w) (fun r f1 f2 e => (hno r f1 f2).trans e) (le_refl u) f1 f2 rfl
    have lv : ∀ r, x ≤ r → r < T → c r b 1 = c x a 1 := fun r f1 f2 => by rw [(C r f1 f2).rd.pair.lev, ac r f1 f2.le]
    have mb : ∀ i j, x ≤ i → i ≤ j → j ≤ T → c i b 0 ≤ c j b 0 := fun i j f1 f2 f3 =>
      fiveHidden_persist (P := fun r => c i b 0 ≤ c r b 0) (fun r f1 f2 e => e.trans (C r f1 f2).rd.rd.right) f1 f2 f3 (le_refl _)
    have low : c x h 1 < c x a 1 := ((C x (le_refl x) (by omega)).rd.box (C x (le_refl x) (by omega)).rd.hy).2.2.1
    rw [wc v (by omega) (le_refl v), hc v (by omega) (by omega)] at e0' e1'
    rw [hc u g1 (by omega)] at e0 e1
    rw [lv u g1 (by omega)] at e1
    rw [lv v (by omega) g4] at e1'
    have tt : t = t' := by
      have : (t - t') * (c x a 1 - c x h 1) = 0 := by linear_combination e1' - e1
      rcases mul_eq_zero.1 this with g | g <;> linarith
    have bb : c u b 0 = c v b 0 := by
      have : t * (c u b 0 - c v b 0) = 0 := by rw [← tt] at e0'; linear_combination e0' - e0
      rcases mul_eq_zero.1 this with g | g <;> linarith
    have br : c r b 0 = c u b 0 := le_antisymm (bb ▸ mb r v (by omega) g3.le g4.le) (mb u r g1 g2 (by omega))
    refine (K r (by omega) (by omega)).go ⟨t, t0, t1, ?_, ?_⟩ ar (hno r g2 g3)
    · rw [wc r g2 g3.le, hc r (by omega) (by omega), br]; exact e0
    · rw [wc r g2 g3.le, hc r (by omega) (by omega), lv r (by omega) (by omega)]; exact e1
  obtain ⟨u, u1, u2, um⟩ := move r1 r3 r2 h1 h2.le h3 (by omega) a2 on1 on3
  have N3 : FiveHiddenNear (c r3) a b z h w :=
    fiveHidden_persist (P := fun r => FiveHiddenNear (c r) a b z h w) (fun r g1 g2 e => (K r g1 g2).nearStay e) (x := x) (T := T) (by omega) u2 (by omega) ((K u (by omega) (by omega)).near um)
  have R3 := K r3 (by omega) (by omega)
  obtain ⟨i1, i2, i3, i4⟩ := fiveHidden_inner R3.half.rd.pair R3.half.rd.hy R3.disc on3
  have S3 : FiveHiddenDeep (c r3) a b h w ∨ FiveHiddenShallow (c r3) a b z h w := Or.inr ⟨i3, i4, N3.1, N3.2 on3, i1, i2⟩
  obtain ⟨v, v1, v2, vm⟩ := move r3 r5 r4 (by omega) h4.le h5 h6 a4 on3 on5
  have Sv := fiveHidden_persist (P := fun r => FiveHiddenDeep (c r) a b h w ∨ FiveHiddenShallow (c r) a b z h w) (fun r g1 g2 e => by
    rcases e with e | e
    · exact Or.inl ((K r g1 g2).deepStay e)
    · by_cases hm : c (r + 1) w = c r w
      · exact Or.inr ((K r g1 g2).shallowStay e hm)
      · exact Or.inl ((K r g1 g2).deepen e hm)) (x := x) (T := T) (by omega) v1 (by omega) S3
  have D1 : FiveHiddenDeep (c (v + 1)) a b h w := by
    rcases Sv with e | e
    · exact (K v (by omega) (by omega)).deepStay e
    · exact (K v (by omega) (by omega)).deepen e vm
  have D5 := fiveHidden_persist (P := fun r => FiveHiddenDeep (c r) a b h w) (fun r g1 g2 e => (K r g1 g2).deepStay e) (x := x) (T := T) (by omega) v2 (by omega) D1
  exact D5.off (K r5 (by omega) h6).half.rd.pair (K r5 (by omega) h6).half.rd.hy on5

/-- The number that falls: the robots on the line, and three as long as a return is possible. -/
def fiveHiddenPhi (p : Config n) (a b z y w : Fin n) : ℕ :=
  (if FiveHiddenOcc p a z y then 1 else 0) + (if FiveHiddenOcc p a z w then 1 else 0) + if FiveHiddenClosed p a b z y w ∨ FiveHiddenClosed p a b z w y then 0 else 3

theorem FiveHiddenHalf.phi {p q : Config n} {τ : Set (Fin n)} (R : FiveHiddenHalf τ p q a b z y w) : fiveHiddenPhi q a b z y w ≤ fiveHiddenPhi p a b z y w ∧
    (fiveHiddenPhi q a b z y w = fiveHiddenPhi p a b z y w → (FiveHiddenOcc q a z y ↔ FiveHiddenOcc p a z y) ∧ (FiveHiddenOcc q a z w ↔ FiveHiddenOcc p a z w)) := by
  unfold fiveHiddenPhi
  by_cases C : FiveHiddenClosed p a b z y w ∨ FiveHiddenClosed p a b z w y
  · have C' : FiveHiddenClosed q a b z y w ∨ FiveHiddenClosed q a b z w y := C.imp R.closed R.symm.closed
    have g1 : FiveHiddenOcc q a z y → FiveHiddenOcc p a z y := fun h => by
      by_contra hno
      rcases C with C | C
      · exact (R.shut C).1 hno h
      · exact (R.symm.shut C).2 hno h
    have g2 : FiveHiddenOcc q a z w → FiveHiddenOcc p a z w := fun h => by
      by_contra hno
      rcases C with C | C
      · exact (R.shut C).2 hno h
      · exact (R.symm.shut C).1 hno h
    rw [ite_eq_left C, ite_eq_left C']
    split_ifs <;> first | (exfalso; tauto) | (refine ⟨by omega, fun _ => ?_⟩; first | omega | tauto)
  · by_cases C' : FiveHiddenClosed q a b z y w ∨ FiveHiddenClosed q a b z w y
    · rw [ite_eq_right C, ite_eq_left C']
      split_ifs <;> exact ⟨by omega, fun h => by omega⟩
    · have g1 : FiveHiddenOcc q a z y → FiveHiddenOcc p a z y := fun h => by
        by_contra hno; exact C' (Or.inl (R.closes hno h))
      have g2 : FiveHiddenOcc q a z w → FiveHiddenOcc p a z w := fun h => by
        by_contra hno; exact C' (Or.inr (R.symm.closes hno h))
      rw [ite_eq_right C, ite_eq_right C']
      split_ifs <;> first | (exfalso; tauto) | (refine ⟨by omega, fun _ => ?_⟩; first | omega | tauto)

/-- **One end has done its part for `z`, the other has not and does not see it: fewer than 36 epochs.** -/
theorem fiveHidden_half (C : ∀ r, x ≤ r → r < T → FiveHiddenHalf (σ r) (c r) (c (r + 1)) a b z y w)
    (see : ∀ r, x ≤ r → r < T → a ∈ σ r → ∃ h, (h = y ∨ h = w) ∧ FiveHiddenOcc (c r) a z h ∧ InDisc (c r a) (c r b) (c r h) ∧ SeesOpaque (c r) a h)
    {N : ℕ} {t : ℕ → ℕ} (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) (h0 : x ≤ t 0) (hT : t N ≤ T) : N < 36 := by
  have le := fun {i j : ℕ} (h : i ≤ j) (hj : j ≤ N) => fiveHidden_mono hE h hj
  refine fiveHidden_count (Φ := fun r => fiveHiddenPhi (c r) a b z y w) (K := 6) (by omega) 5 N t hE (fun r g1 g2 => (C r (by omega) (by omega)).phi.1) ?_ fun i hi hc => ?_
  · unfold fiveHiddenPhi; split_ifs <;> omega
  have t0 := le (Nat.zero_le i) (by omega)
  have t6 := le hi (le_refl N)
  have occ : ∀ r, t i ≤ r → r ≤ t (i + 6) → (FiveHiddenOcc (c r) a z y ↔ FiveHiddenOcc (c (t i)) a z y) ∧ (FiveHiddenOcc (c r) a z w ↔ FiveHiddenOcc (c (t i)) a z w) := fun r g1 g2 =>
    fiveHidden_persist (P := fun r => (FiveHiddenOcc (c r) a z y ↔ FiveHiddenOcc (c (t i)) a z y) ∧ (FiveHiddenOcc (c r) a z w ↔ FiveHiddenOcc (c (t i)) a z w)) (T := t (i + 6)) (fun r g1 g2 e => by
      obtain ⟨e1, e2⟩ := (C r (by omega) (by omega)).phi.2 ((hc (r + 1) (by omega) g2).trans (hc r g1 g2.le).symm)
      exact ⟨e1.trans e.1, e2.trans e.2⟩) (le_refl _) g1 g2 ⟨Iff.rfl, Iff.rfl⟩
  have ep := fun j (hj : j < 6) e => (hE (i + j) (by omega)).2 e
  have l1 := le (show i + 1 ≤ i + 6 by omega) (by omega)
  have l5 := le (show i + 5 + 1 ≤ i + 6 by omega) (by omega)
  obtain ⟨r0, p1, p2, pa⟩ := ep 0 (by omega) a
  rw [add_zero] at p1 p2
  obtain ⟨h, hh, o, D, s⟩ := see r0 (by omega) (by omega) pa
  have fin : ∀ h w, (∀ r, x ≤ r → r < T → FiveHiddenHalf (σ r) (c r) (c (r + 1)) a b z h w) → (∀ r, t i ≤ r → r ≤ t (i + 6) → (FiveHiddenOcc (c r) a z h ↔ FiveHiddenOcc (c (t i)) a z h) ∧ (FiveHiddenOcc (c r) a z w ↔ FiveHiddenOcc (c (t i)) a z w)) →
      FiveHiddenOcc (c r0) a z h → InDisc (c r0 a) (c r0 b) (c r0 h) → SeesOpaque (c r0) a h → False := fun h w C occ o D s => by
    obtain ⟨r1, p1', p2', pa1⟩ := ep 1 (by omega) h
    obtain ⟨r2, p1'', p2'', pa2⟩ := ep 2 (by omega) w
    obtain ⟨r3, q1, q2, pa3⟩ := ep 3 (by omega) h
    obtain ⟨r4, q1', q2', pa4⟩ := ep 4 (by omega) w
    obtain ⟨r5, q1'', q2'', pa5⟩ := ep 5 (by omega) h
    refine fiveHidden_six (σ := σ) (c := c) (x := r0) (T := t (i + 6)) (fun r g1 g2 => C r (by omega) (by omega)) (fun r g1 g2 => ?_) (fun r g1 g2 => ?_) D s
      (r1 := r1) (r2 := r2) (r3 := r3) (r4 := r4) (r5 := r5) (by omega) (lt_of_lt_of_le p2' p1'') (lt_of_lt_of_le p2'' q1) (lt_of_lt_of_le q2 q1') (lt_of_lt_of_le q2' q1'') (by omega) pa1 pa2 pa3 pa4 pa5
    · exact (occ r (by omega) g2).1.2 ((occ r0 p1 (by omega)).1.1 o)
    · exact (occ r (by omega) g2).2.trans (occ r0 p1 (by omega)).2.symm
  rcases hh with hh | hh <;> rw [hh] at o D s
  · exact fin y w C occ o D s
  · exact fin w y (fun r g1 g2 => (C r g1 g2).symm) (fun r g1 g2 => (occ r g1 g2).symm) o D s

end HalfRun

/-! ## `z` hidden from both ends: a robot that sinks once -/

section Interval

variable {n m : ℕ} {p q : Config n} {τ : Set (Fin n)} {a b y w z u l k : Fin n}

/-- **Where a robot lands that sinks above another one**, in lengths: `X` is its column, `D` its depth, `L` the depth of the robot below it. -/
theorem fiveHidden_sinkIn {W X X' D D' L : ℝ} (hX : 0 < X) (hX' : X < W) (hD : 54 * D ≤ 19 * W) (hL : L ^ 2 ≤ X * (W - X)) (L0 : 0 < L) (DL : D < L) (D0 : 0 < D') (h : 3 * (D' - D) < L - D)
    (i1 : 2 * X < W → X < X') (i2 : W < 2 * X → X' < X) (s1 : |X' - X| < X / 3) (s2 : |X' - X| < (W - X) / 3) : D' ^ 2 ≤ X' * (W - X') := by
  obtain ⟨s3, s4⟩ := abs_lt.1 s1
  obtain ⟨s5, s6⟩ := abs_lt.1 s2
  have hW : 0 < W := hX.trans hX'
  have near : W ≤ 3 * X' → 3 * X' ≤ 2 * W → D' ^ 2 ≤ X' * (W - X') := fun g1 g2 => by
    have h1 : 2 * L ≤ W := by nlinarith [sq_nonneg (W - 2 * X)]
    have h2 : 27 * D' ≤ 11 * W := by linarith
    have h3 : 2 * W ^ 2 ≤ 9 * (X' * (W - X')) := by nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 g2)]
    nlinarith
  have easy : X * (W - X) ≤ X' * (W - X') → D' ^ 2 ≤ X' * (W - X') := fun g => by
    have : D' < L := by linarith
    nlinarith
  rcases lt_trichotomy (2 * X) W with g | g | g
  · have := i1 g
    by_cases g2 : X + X' ≤ W
    · exact easy (by nlinarith [mul_nonneg (sub_nonneg.2 this.le) (sub_nonneg.2 g2)])
    · exact near (by linarith) (by linarith)
  · exact near (by linarith) (by linarith)
  · have := i2 g
    by_cases g2 : W ≤ X + X'
    · exact easy (by nlinarith [mul_nonneg (sub_nonneg.2 this.le) (sub_nonneg.2 g2)])
    · exact near (by linarith) (by linarith)

/-- The state of two robots in one column, `u` above `l`: `u` is not deep. -/
def FiveHiddenShelf (p : Config n) (a b u l : Fin n) : Prop := p u 0 = p l 0 → p l 1 < p u 1 → (OnCirc (p a) (p b) (p l) → ¬ FiveSingleBlindRat (p a) (p b) (p l)) ∧
  (6 * (p a 1 - p u 1) ≤ p b 0 - p a 0 ∨ (OnCirc (p a) (p b) (p l) ∧ (18 * (p a 1 - p u 1) ≤ 5 * (p b 0 - p a 0) ∨ (54 * (p a 1 - p u 1) ≤ 19 * (p b 0 - p a 0) ∧ 2 * p u 0 ≠ p a 0 + p b 0))))

theorem FiveHiddenShelf.bound (S : FiveHiddenShelf p a b u l) (H : Pair (-1) p a b) (h : p u 0 = p l 0) (h1 : p l 1 < p u 1) : 54 * (p a 1 - p u 1) ≤ 19 * (p b 0 - p a 0) := by
  have := fiveQuiet_lt H
  rcases (S h h1).2 with g | ⟨-, g | g⟩
  · linarith
  · linarith
  · exact g.1

/-- A round in which the ends rest, `z` is deeper than the disc, and nobody makes a long move. -/
structure FiveHiddenCalm (τ : Set (Fin n)) (p q : Config n) (a b z y w : Fin n) : Prop where
  rd : FiveHiddenRd τ p q a b z y w
  ra : q a = p a
  rb : q b = p b
  deep : 2 * (p b 0 - p a 0) < 3 * (p a 1 - p z 1)
  shY : q y ≠ p y → FiveHiddenShort p y (q y) ∧ q y 0 ≠ p y 0
  shW : q w ≠ p w → FiveHiddenShort p w (q w) ∧ q w 0 ≠ p w 0
  inY : InDisc (p a) (p b) (p y)
  inW : InDisc (p a) (p b) (p w)
  colY : q y ≠ p y → ¬ OnCirc (p a) (p b) (p y) → p y 0 ≠ p z 0
  colW : q w ≠ p w → ¬ OnCirc (p a) (p b) (p w) → p w 0 ≠ p z 0

theorem FiveHiddenCalm.symm (R : FiveHiddenCalm τ p q a b z y w) : FiveHiddenCalm τ p q a b z w y :=
  ⟨R.rd.symm, R.ra, R.rb, R.deep, R.shW, R.shY, R.inW, R.inY, R.colW, R.colY⟩

/-- In the disc a robot is at most as deep as half the width. -/
theorem fiveHidden_half2 {A B x : P} (hab : A 0 < B 0) (h : InDisc A B x) : 2 * (A 1 - x 1) ≤ B 0 - A 0 := by
  have h := (inDisc_iff hab).1 h
  by_contra hno
  have h1 : (B 0 - A 0) ^ 2 < (2 * (A 1 - x 1)) ^ 2 := pow_lt_pow_left₀ (not_le.1 hno) (by linarith) two_ne_zero
  nlinarith [sq_nonneg (2 * x 0 - A 0 - B 0)]

theorem FiveHiddenCalm.zLow (R : FiveHiddenCalm τ p q a b z y w) : p z 1 < p y 1 := by
  have := fiveHidden_half2 (fiveQuiet_lt R.rd.pair) R.inY
  linarith [R.deep, fiveQuiet_lt R.rd.pair]

/-- In one column off `z` two robots of the disc see each other. -/
theorem FiveHiddenCalm.sees (R : FiveHiddenCalm τ p q a b z y w) (h : p y 0 = p w 0) (h' : p y 0 ≠ p z 0) : SeesOpaque p y w := by
  by_contra hno
  obtain ⟨⟨t, -, -, e0, -⟩, -⟩ := R.rd.hid' hno
  rw [h, sub_self, mul_zero, add_zero] at e0
  exact h' (h.trans e0.symm)

/-- **The disc is not left**: `y` lands in the disc. -/
theorem FiveHiddenCalm.lands (R : FiveHiddenCalm τ p q a b z y w) (S : FiveHiddenShelf p a b y w) : InDisc (p a) (p b) (q y) := by
  by_cases hm : q y = p y
  · rw [hm]; exact R.inY
  have hab := fiveQuiet_lt R.rd.pair
  have M := R.rd.mv y R.rd.hy hm
  by_cases hC : OnCirc (p a) (p b) (p y)
  · rcases M.circle hC with g | g | g
    · exact le_of_eq g.1
    · exact g.1
    · exact le_of_eq g.1
  obtain ⟨i1, i2, g | ⟨g, g1, g2⟩⟩ := M.inside hC
  · exact le_of_eq g.1
  have cz := R.colY hm hC
  have low := R.zLow
  have sam : p w 0 = p y 0 ∧ p w 1 < p y 1 := by
    by_contra hno
    refine R.rd.calm (fun h => ?_) (fun h => absurd h.symm cz) (fun _ h => absurd h low.ne) g
    refine lt_of_le_of_ne (not_lt.1 fun h' => hno ⟨h, h'⟩) fun h' => R.rd.yw (R.rd.inj (P_ext h.symm h'))
  obtain ⟨y0, y1, y2, -, -, y5⟩ := R.rd.box R.rd.hy
  rw [R.ra] at y5
  have g3 := g1 w R.rd.yw.symm (R.sees sam.1.symm cz) sam.1
  rw [abs_of_neg (sub_neg.2 sam.2)] at g3
  have B := S.bound R.rd.pair sam.1.symm sam.2
  have sh := (R.shY hm).1
  have s1 := sh a y0.ne
  have s2 := sh b y1.ne'
  rw [abs_of_neg (sub_neg.2 y0)] at s1
  rw [abs_of_pos (sub_pos.2 y1)] at s2
  have hw := (inDisc_iff hab).1 R.inW
  rw [sam.1] at hw
  rw [inDisc_iff hab]
  have key := fiveHidden_sinkIn (W := p b 0 - p a 0) (X := p y 0 - p a 0) (X' := q y 0 - p a 0) (D := p a 1 - p y 1) (D' := p a 1 - q y 1) (L := p a 1 - p w 1) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith [(R.rd.box R.rd.hw).2.2.1]) (by linarith) (by linarith) (by linarith) (fun h => by linarith [i1 (by linarith)]) (fun h => by linarith [i2 (by linarith)])
    (by rw [show q y 0 - p a 0 - (p y 0 - p a 0) = q y 0 - p y 0 by ring]; linarith) (by rw [show q y 0 - p a 0 - (p y 0 - p a 0) = q y 0 - p y 0 by ring]; linarith)
  linarith

/-- **The lower one of two robots in one column lands on the circle**, not at a rational place, and away from the middle column if it started on the circle. -/
theorem FiveHiddenCalm.lower (R : FiveHiddenCalm τ p q a b z y w) (S : FiveHiddenShelf p a b y w) (h : p y 0 = p w 0) (h1 : p w 1 < p y 1) (h' : p y 0 ≠ p z 0) (hm : q w ≠ p w) :
    OnCirc (p a) (p b) (q w) ∧ ¬ FiveSingleBlindRat (p a) (p b) (q w) ∧ (OnCirc (p a) (p b) (p w) → 2 * p w 0 ≠ p a 0 + p b 0 → 0 < (q w 0 - p w 0) * (2 * p w 0 - (p a 0 + p b 0))) := by
  have hab := fiveQuiet_lt R.rd.pair
  have M := R.rd.mv w R.rd.hw hm
  obtain ⟨ya, yb⟩ := fiveQuiet_inner.1 R.rd.hy
  have sy : SeesOpaque p w y := R.symm.sees h.symm (by rwa [← h])
  have yC : ¬ OnCirc (p a) (p b) (p y) := fun hC => by
    have C := (onCirc_iff hab).1 hC
    have D := (inDisc_iff hab).1 R.inW
    rw [← h, ← C] at D
    nlinarith [(R.rd.box R.rd.hy).2.2.1]
  have K := M.free fun _ => ⟨y, R.rd.yw, ya, yb, sy, yC⟩
  by_cases hC : OnCirc (p a) (p b) (p w)
  · rcases K.kind with k | ⟨-, -, k1, k2⟩
    · exact absurd hC k.1
    obtain ⟨u, u1, u2, u3, -⟩ := k2.resolve_left ((S h h1).1 hC)
    obtain ⟨ca, cb⟩ := circ_ends (q := p) (a := a) (b := b) R.rd.pair.lev.symm
    have ua : u ≠ a := fun h => u3 (by rw [h]; exact le_of_eq ca)
    have ub : u ≠ b := fun h => u3 (by rw [h]; exact le_of_eq cb)
    have on := k1.resolve_right fun h => u3 (h u u1 u2 ua ub)
    refine ⟨on, K.rat on, fun _ => ?_⟩
    rcases M.circle hC with g | g | g
    · exact g.2.2.2
    · exact absurd (g.2.2.2.2.2.2 u (fiveQuiet_inner.2 ⟨ua, ub⟩) u1 u2) u3
    · exact absurd (g.2.2.2 y R.rd.hy R.rd.yw sy) yC
  · have on : OnCirc (p a) (p b) (q w) := ((M.inside hC).2.2.resolve_right fun g =>
      R.rd.symm.calm (fun _ => h1) (fun g => absurd (h.trans g.symm) h') (fun _ g => absurd g R.symm.zLow.ne) g.1).1
    exact ⟨on, K.rat on, fun h => absurd h hC⟩

/-- Two places of the lower half circle in one column are one place; a place of the disc is not deeper. -/
theorem fiveHidden_under {A B u v : P} (hab : A 0 < B 0) (hu : InDisc A B u) (hv : OnCirc A B v) (lv : v 1 < A 1) (h : u 0 = v 0) : v 1 ≤ u 1 := by
  have e1 := (inDisc_iff hab).1 hu
  have e2 := (onCirc_iff hab).1 hv
  rw [h, ← e2] at e1
  by_contra hno
  nlinarith

/-- **The state of the shelf stays.** -/
theorem FiveHiddenCalm.shelf (R : FiveHiddenCalm τ p q a b z y w) (S : FiveHiddenShelf p a b y w) (S' : FiveHiddenShelf p a b w y) : FiveHiddenShelf q a b y w := by
  have hab := fiveQuiet_lt R.rd.pair
  intro e el
  have injq : q y ≠ q w := fun h => by rw [h] at el; exact lt_irrefl _ el
  have same : p y 0 = p w 0 := by
    have cy : q y = p y ∨ FiveHiddenShort p y (q y) := or_iff_not_imp_left.2 fun h => (R.shY h).1
    have cw : q w = p w ∨ FiveHiddenShort p w (q w) := or_iff_not_imp_left.2 fun h => (R.shW h).1
    rcases lt_trichotomy (p y 0) (p w 0) with h | h | h
    · exact absurd e (fiveHidden_order cy cw h).ne
    · exact h
    · exact absurd e (fiveHidden_order cw cy h).ne'
  by_cases my : q y = p y
  · have mw : q w = p w := by
      by_contra mw
      exact (R.shW mw).2 (by rw [← e, my, same])
    rw [R.ra, R.rb, my, mw]
    rw [my, mw] at el
    exact S same el
  have mw : q w ≠ p w := fun mw => (R.shY my).2 (by rw [e, mw, same])
  rw [R.ra, R.rb]
  have low : ∀ k ∈ fiveQuietInner a b, q k 1 < p a 1 := fun k hk => by rw [← R.ra]; exact (R.rd.box hk).2.2.2.2.2
  rcases lt_trichotomy (p w 1) (p y 1) with lt | lt | lt
  · have yC : ¬ OnCirc (p a) (p b) (p y) := fun hC => by
      have := fiveHidden_under hab R.inW hC (R.rd.box R.rd.hy).2.2.1 same.symm
      linarith
    have cz := R.colY my yC
    obtain ⟨on, nr, dir⟩ := R.lower S same lt cz mw
    refine ⟨fun _ => nr, Or.inr ⟨on, ?_⟩⟩
    obtain ⟨i1, i2, i3⟩ := (R.rd.mv y R.rd.hy my).inside yC
    have ny : ¬ OnCirc (p a) (p b) (q y) := fun h => by
      have := fiveHidden_under hab (le_of_eq on) h (low y R.rd.hy) e.symm
      linarith
    obtain ⟨-, i4, -⟩ := i3.resolve_left fun h => ny h.1
    have i5 := i4 w R.rd.yw.symm (R.sees same cz) same.symm
    rw [abs_of_neg (sub_neg.2 lt)] at i5
    have dw := fiveHidden_half2 hab R.inW
    rcases (S same lt).2 with g | ⟨gC, g⟩
    · left; linarith
    · have mid : 2 * p y 0 = p a 0 + p b 0 := by
        by_contra hno
        have h1 := dir gC (by rwa [← same])
        rw [← same, ← e] at h1
        rcases lt_or_gt_of_ne hno with h | h
        · have := i1 h; nlinarith
        · have := i2 h; nlinarith
      rcases g with g | g
      · right
        refine ⟨by linarith, fun h => (R.shY my).2 (by linarith)⟩
      · exact absurd mid g.2
  · exact absurd (R.rd.inj (P_ext same lt.symm)) R.rd.yw
  · exfalso
    have wC : ¬ OnCirc (p a) (p b) (p w) := fun hC => by
      have := fiveHidden_under hab R.inY hC (R.rd.box R.rd.hw).2.2.1 same
      linarith
    obtain ⟨on, -⟩ := R.symm.lower S' same.symm lt (R.colW mw wC) my
    have := fiveHidden_under hab (R.symm.lands S') on (low y R.rd.hy) e.symm
    linarith

end Interval

section States

variable {n m : ℕ} {p q : Config n} {τ : Set (Fin n)} {a b y w z : Fin n} {Ey Ew : Prop}

/-- Both robots in the disc, a shelf in good state, and the column of `z` holds only robots of the circle or robots that were there at the start. -/
structure FiveHiddenIn (p : Config n) (a b z y w : Fin n) (Ey Ew : Prop) : Prop where
  inY : InDisc (p a) (p b) (p y)
  inW : InDisc (p a) (p b) (p w)
  shY : FiveHiddenShelf p a b y w
  shW : FiveHiddenShelf p a b w y
  col : ((p y 0 = p z 0 → OnCirc (p a) (p b) (p y)) ∧ (p w 0 = p z 0 → OnCirc (p a) (p b) (p w))) ∨ ((p y 0 = p z 0 → Ey) ∧ (p w 0 = p z 0 → Ew))

/-- Fewer robots in the column of `z` than at the start. -/
def FiveHiddenLess (p : Config n) (z y w : Fin n) (Ey Ew : Prop) : Prop := (p y 0 = p z 0 → Ey) ∧ (p w 0 = p z 0 → Ew) ∧ ((Ey ∧ p y 0 ≠ p z 0) ∨ (Ew ∧ p w 0 ≠ p z 0))

/-- After a long move both robots are on the circle. -/
theorem FiveHiddenRd.longBoth (R : FiveHiddenRd τ p q a b z y w) (deep : 2 * (p b 0 - p a 0) < 3 * (p a 1 - p z 1))
    (h : OnCirc (p a) (p b) (p y) ∧ OnCirc (p a) (p b) (q y) ∧ q y 1 < p a 1 ∧ p b 0 - p a 0 ≤ 3 * (p a 1 - q y 1) ∧ OnCirc (p a) (p b) (p w) ∧ ¬ SeesOpaque p y z ∧ StageInside.Between p y w z) :
    OnCirc (p a) (p b) (q y) ∧ OnCirc (p a) (p b) (q w) := by
  obtain ⟨h1, h2, -, -, h3, -, ⟨t, t0, t1, -, e1⟩⟩ := h
  refine ⟨h2, ?_⟩
  by_cases mw : q w = p w
  · rwa [mw]
  have hab := fiveQuiet_lt R.pair
  have dy := fiveHidden_half2 hab (le_of_eq h1)
  have dw := fiveHidden_half2 hab (le_of_eq h3)
  have sz : SeesOpaque p w z := by
    by_contra hno
    obtain ⟨⟨t', t0', t1', -, e1'⟩, -⟩ := R.symm.hid hno
    have g1 : p w 1 < p y 1 := by rw [e1]; nlinarith
    nlinarith
  rcases (R.mv w R.hw mw).circle h3 with g | g | g
  · exact g.1
  · exact absurd (g.2.2.2.2.2.2 z R.hz R.wz.symm sz) R.out
  · exact g.1

/-- Who is in the column of `z` after a round without long moves was there and rested. -/
theorem fiveHidden_colStay {p q : Config n} {y z : Fin n} (h : q y ≠ p y → FiveHiddenShort p y (q y) ∧ q y 0 ≠ p y 0) (e : q y 0 = p z 0) : q y = p y ∧ p y 0 = p z 0 := by
  have : q y = p y := by
    by_contra hm
    obtain ⟨h1, h2⟩ := h hm
    by_cases g : p z 0 = p y 0
    · exact h2 (e.trans g)
    · have := h1 z g
      rw [e] at this
      linarith [abs_nonneg (p z 0 - p y 0)]
  exact ⟨this, by rwa [this] at e⟩

theorem FiveHiddenIn.symm (I : FiveHiddenIn p a b z y w Ey Ew) : FiveHiddenIn p a b z w y Ew Ey := ⟨I.inW, I.inY, I.shW, I.shY, I.col.imp And.symm And.symm⟩

/-- **One round with the ends at rest.** -/
theorem FiveHiddenRd.state (R : FiveHiddenRd τ p q a b z y w) (ra : q a = p a) (rb : q b = p b) (deep : 2 * (p b 0 - p a 0) < 3 * (p a 1 - p z 1))
    (I : FiveHiddenIn p a b z y w Ey Ew ∨ FiveHiddenLess p z y w Ey Ew) : FiveHiddenIn q a b z y w Ey Ew ∨ FiveHiddenLess q z y w Ey Ew := by
  have hab := fiveQuiet_lt R.pair
  have low : ∀ k ∈ fiveQuietInner a b, q k 1 < p a 1 := fun k hk => by rw [← ra]; exact (R.box hk).2.2.2.2.2
  have both : OnCirc (p a) (p b) (q y) ∧ OnCirc (p a) (p b) (q w) → FiveHiddenIn q a b z y w Ey Ew := fun ⟨g1, g2⟩ => by
    refine ⟨?_, ?_, fun e el => ?_, fun e el => ?_, Or.inl ⟨fun _ => ?_, fun _ => ?_⟩⟩
    · rw [ra, rb]; exact le_of_eq g1
    · rw [ra, rb]; exact le_of_eq g2
    · have := fiveHidden_under hab (le_of_eq g2) g1 (low y R.hy) e.symm
      linarith
    · have := fiveHidden_under hab (le_of_eq g1) g2 (low w R.hw) e.symm
      linarith
    · rw [ra, rb]; exact g1
    · rw [ra, rb]; exact g2
  by_cases sy : q y ≠ p y → FiveHiddenShort p y (q y) ∧ q y 0 ≠ p y 0
  swap
  · push Not at sy
    exact Or.inl (both (R.longBoth deep ((R.short sy.1).resolve_left fun h => h.2 (sy.2 h.1))))
  by_cases sw : q w ≠ p w → FiveHiddenShort p w (q w) ∧ q w 0 ≠ p w 0
  swap
  · push Not at sw
    exact Or.inl (both (R.symm.longBoth deep ((R.symm.short sw.1).resolve_left fun h => h.2 (sw.2 h.1))).symm)
  have ey : q y 0 = q z 0 → q y = p y ∧ p y 0 = p z 0 := fun h => fiveHidden_colStay sy (by rwa [R.zq] at h)
  have ew : q w 0 = q z 0 → q w = p w ∧ p w 0 = p z 0 := fun h => fiveHidden_colStay sw (by rwa [R.zq] at h)
  rcases I with I | ⟨I1, I2, I3⟩
  swap
  · exact Or.inr ⟨fun h => I1 (ey h).2, fun h => I2 (ew h).2, I3.imp (fun h => ⟨h.1, fun h' => h.2 (ey h').2⟩) fun h => ⟨h.1, fun h' => h.2 (ew h').2⟩⟩
  by_cases cy : q y ≠ p y → ¬ OnCirc (p a) (p b) (p y) → p y 0 ≠ p z 0
  swap
  · push Not at cy
    obtain ⟨c1, c2, c3⟩ := cy
    have J := I.col.resolve_left fun h => c2 (h.1 c3)
    exact Or.inr ⟨fun h => J.1 (ey h).2, fun h => J.2 (ew h).2, Or.inl ⟨J.1 c3, fun h => c1 (ey h).1⟩⟩
  by_cases cw : q w ≠ p w → ¬ OnCirc (p a) (p b) (p w) → p w 0 ≠ p z 0
  swap
  · push Not at cw
    obtain ⟨c1, c2, c3⟩ := cw
    have J := I.col.resolve_left fun h => c2 (h.2 c3)
    exact Or.inr ⟨fun h => J.1 (ey h).2, fun h => J.2 (ew h).2, Or.inr ⟨J.2 c3, fun h => c1 (ew h).1⟩⟩
  have C : FiveHiddenCalm τ p q a b z y w := ⟨R, ra, rb, deep, sy, sw, I.inY, I.inW, cy, cw⟩
  refine Or.inl ⟨?_, ?_, C.shelf I.shY I.shW, C.symm.shelf I.shW I.shY, ?_⟩
  · rw [ra, rb]; exact C.lands I.shY
  · rw [ra, rb]; exact C.symm.lands I.shW
  · refine I.col.imp (fun h => ⟨fun g => ?_, fun g => ?_⟩) fun h => ⟨fun g => h.1 (ey g).2, fun g => h.2 (ew g).2⟩
    · rw [ra, rb, (ey g).1]; exact h.1 (ey g).2
    · rw [ra, rb, (ew g).1]; exact h.2 (ew g).2

end States

/-! ## Epochs in which no end does its part -/

section Window

variable {n m : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {χ : Choice} {a b e y w z : Fin n} {x T r : ℕ} {K : Set (Fin n)}

/-- Rounds without a `Departure`, in which no end does its part for a robot of the set `K` for which it has not done it before. -/
structure FiveHiddenWindow (χ : Choice) (col : Fin n → Fin m) (σ : RoundSchedule (Fin n)) (c : ℕ → Config n) (a b : Fin n) (K : Set (Fin n)) (x T : ℕ) : Prop where
  run : Run (step5 χ) col σ c
  le : x ≤ T
  few : (fiveQuietInner a b).card ≤ 3
  pair : ∀ r, x ≤ r → r ≤ T → Pair (-1) (c r) a b
  nd : ∀ r, x ≤ r → r < T → ¬ Departure (c r) (c (r + 1))
  const : ∀ e z, (e = a ∨ e = b) → z ∈ fiveQuietInner a b → z ∈ K → FiveOutsideDone (c T) a b e z → FiveOutsideDone (c x) a b e z

theorem fiveHidden_innerSwap (a b : Fin n) : fiveQuietInner b a = fiveQuietInner a b := by ext j; rw [fiveQuiet_inner, fiveQuiet_inner, and_comm]

theorem FiveHiddenWindow.mirror (W : FiveHiddenWindow χ col σ c a b K x T) : FiveHiddenWindow χ col σ (fun r => fl (-1) (c r)) b a K x T := by
  refine ⟨fiveHidden_mirror W.run, W.le, by rw [fiveHidden_innerSwap]; exact W.few, fun r h1 h2 => fiveHidden_mirrorPair (W.pair r h1 h2), fun r h1 h2 h => W.nd r h1 h2 (fiveHidden_mirrorDeparture h), fun e z he hz hK h => ?_⟩
  rw [fiveHidden_innerSwap] at hz
  exact (fiveHidden_mirrorDone (W.pair x (le_refl x) W.le).lev.symm).2 (W.const e z he.symm hz hK ((fiveHidden_mirrorDone (W.pair T W.le (le_refl T)).lev.symm).1 h))

/-- The robots in the column of `z`. -/
def fiveHiddenCol (p : Config n) (z y w : Fin n) : ℕ := (if p y 0 = p z 0 then 1 else 0) + if p w 0 = p z 0 then 1 else 0

theorem fiveHidden_colLess {A B A' B' : Prop} (h1 : A' → A) (h2 : B' → B) (h3 : (A ∧ ¬ A') ∨ (B ∧ ¬ B')) :
    ((if A' then 1 else 0) + if B' then 1 else 0 : ℕ) < (if A then 1 else 0) + if B then 1 else 0 := by
  by_cases a : A <;> by_cases b : B <;> by_cases a' : A' <;> by_cases b' : B' <;> simp_all

variable (hχ : Chooser χ) (W : FiveHiddenWindow χ col σ c a b K x T)

include hχ W

theorem FiveHiddenWindow.done (h1 : x ≤ r) (h2 : r ≤ T) (he : e = a ∨ e = b) (hz : z ∈ fiveQuietInner a b) (hK : z ∈ K := by first | assumption | trivial) : FiveOutsideDone (c r) a b e z ↔ FiveOutsideDone (c x) a b e z := by
  have k : ∀ u v, x ≤ u → u ≤ v → v ≤ T → FiveOutsideDone (c u) a b e z → FiveOutsideDone (c v) a b e z := fun u v g1 g2 g3 h =>
    (fiveOutside_run hχ W.run W.few (W.pair u g1 (g2.trans g3)) (fun r f1 f2 => W.nd r (g1.trans f1) (f2.trans_le g3)) g2 (le_refl v)).2 e z he hz h
  exact ⟨fun h => W.const e z he hz hK (k r T h1 h2 (le_refl T) h), k x r (le_refl x) h1 h2⟩

/-- An active end does not see a robot for which it has not done its part. -/
theorem FiveHiddenWindow.blind (h1 : x ≤ r) (h2 : r < T) (he : e = a ∨ e = b) (hz : z ∈ fiveQuietInner a b) (h : ¬ FiveOutsideDone (c x) a b e z) (ha : e ∈ σ r) (hK : z ∈ K := by first | assumption | trivial) : ¬ SeesOpaque (c r) e z := fun s =>
  h ((W.done hχ (by omega) h2 he hz).1 (fiveOutside_act hχ W.run W.few (W.pair r h1 h2.le) (W.nd r h1 h2) hz he ha s))

theorem FiveHiddenWindow.out (h1 : x ≤ r) (h2 : r ≤ T) (he : e = a ∨ e = b) (hz : z ∈ fiveQuietInner a b) (h : ¬ FiveOutsideDone (c x) a b e z) (hK : z ∈ K := by first | assumption | trivial) : ¬ InDisc (c r a) (c r b) (c r z) := fun D =>
  h ((W.done hχ h1 h2 he hz).1 (Or.inl (fiveSettledRun_flat (fiveQuiet_lt (W.pair r h1 h2)) (fiveQuiet_low (W.pair r h1 h2) hz) D)))

theorem FiveHiddenWindow.fixed (h1 : x ≤ r) (h2 : r < T) (he : e = a ∨ e = b) (hz : z ∈ fiveQuietInner a b) (h : ¬ FiveOutsideDone (c x) a b e z) (hK : z ∈ K := by first | assumption | trivial) : c (r + 1) z = c r z :=
  ((fiveOutside_round hχ W.run W.few (W.pair r h1 h2.le) (W.nd r h1 h2)).mid z hz).resolve_right fun F => h ((W.done hχ (by omega) h2 he hz).1 (Or.inl F))

theorem FiveHiddenWindow.rd (h1 : x ≤ r) (h2 : r < T) (he : e = a ∨ e = b) (hz : z ∈ fiveQuietInner a b) (h : ¬ FiveOutsideDone (c x) a b e z)
    (hy : y ∈ fiveQuietInner a b) (hw : w ∈ fiveQuietInner a b) (yz : y ≠ z) (wz : w ≠ z) (yw : y ≠ w) (hK : z ∈ K := by first | assumption | trivial) : FiveHiddenRd (σ r) (c r) (c (r + 1)) a b z y w :=
  fiveHidden_rd hχ W.run W.few (W.pair r h1 h2.le) (W.nd r h1 h2) hz hy hw yz wz yw (W.out hχ h1 h2.le he hz h) (W.fixed hχ h1 h2 he hz h)

/-- **Item (2): one end has done its part for `z`, the other has not.  Fewer than 36 epochs.** -/
theorem FiveHiddenWindow.half (hz : z ∈ fiveQuietInner a b) (hy : y ∈ fiveQuietInner a b) (hw : w ∈ fiveQuietInner a b) (yz : y ≠ z) (wz : w ≠ z) (yw : y ≠ w)
    (ha : ¬ FiveOutsideDone (c x) a b a z) (hb : FiveOutsideDone (c x) a b b z) {N : ℕ} {t : ℕ → ℕ} (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) (h0 : x ≤ t 0) (hT : t N ≤ T) (hK : z ∈ K := by first | assumption | trivial) : N < 36 := by
  have C : ∀ r, x ≤ r → r < T → FiveHiddenHalf (σ r) (c r) (c (r + 1)) a b z y w := fun r h1 h2 => by
    have R := W.rd hχ h1 h2 (Or.inl rfl) hz ha hy hw yz wz yw
    have H := W.pair r h1 h2.le
    obtain ⟨z0, z1, z2, -⟩ := R.box hz
    obtain ⟨za, zb⟩ := fiveQuiet_inner.1 hz
    have sb : FiveOutsideSettled (c r) b z := ((W.done hχ h1 h2.le (Or.inr rfl) hz).2 hb).resolve_left fun F => ha ((W.done hχ h1 h2.le (Or.inl rfl) hz).1 (Or.inl F))
    have st := fiveOutside_other (fiveSettledRun_right H) zb za sb (by unfold FiveEndMovesFar; rw [H.lev]; have := R.wide; linarith)
    unfold FiveOutsideSettled at sb
    rw [abs_of_pos (sub_pos.2 z1), H.lev] at sb
    rw [abs_of_neg (sub_neg.2 z0), H.lev] at st
    refine ⟨R, sb, by linarith, ?_⟩
    rcases R.rd.left.lt_or_eq with g | g
    · exfalso
      have g4 := wide_four W.run H (by linarith)
      refine ha ((W.done hχ (by omega) h2 (Or.inl rfl) hz).1 (Or.inr ?_))
      unfold FiveOutsideSettled
      rw [R.zq, R.rd.levA, abs_of_neg (by linarith)]
      linarith
    · exact P_ext g R.rd.levA
  refine fiveHidden_half C (fun r h1 h2 ar => ?_) hE h0 hT
  have R := C r h1 h2
  have H := W.pair r h1 h2.le
  obtain ⟨l, hl, l1, l2, l3, l4⟩ := fiveQuiet_hider (W.run.inj r) H (Or.inr (fiveQuiet_low H hz)) (W.blind hχ h1 h2 (Or.inl rfl) hz ha ar)
  refine ⟨l, (R.rd.only l hl).resolve_left l2, ⟨fiveQuiet_between_turn l3, ?_⟩, ?_, l4⟩
  · obtain ⟨t, t0, t1, e0, -⟩ := l3
    have := mul_pos (sub_pos.2 t1) (sub_pos.2 (R.rd.box hz).1)
    linarith
  · by_contra out
    obtain ⟨s, hs, es⟩ := W.run.step r
    exact (fiveQuiet_end_sees (col := col) (χ := χ) (τ := σ r) (W.run.inj r) H hs hl out).1 ar (by rw [← es]; exact R.rest) l4

/-- Two robots for which no end has done its part: not one epoch. -/
theorem FiveHiddenWindow.two (hz : z ∈ fiveQuietInner a b) (hy : y ∈ fiveQuietInner a b) (hw : w ∈ fiveQuietInner a b) (yz : y ≠ z) (wz : w ≠ z) (yw : y ≠ w)
    (za : ¬ FiveOutsideDone (c x) a b a z) (zb : ¬ FiveOutsideDone (c x) a b b z) (ya : ¬ FiveOutsideDone (c x) a b a y) (yb : ¬ FiveOutsideDone (c x) a b b y) {u v : ℕ} (hE : RoundEpoch σ u v) (h0 : x ≤ u) (hT : v ≤ T) (hK : z ∈ K := by first | assumption | trivial) (hK' : y ∈ K := by first | assumption | trivial) : False := by
  have fix : ∀ k, k ∈ fiveQuietInner a b → k ∈ K → ¬ FiveOutsideDone (c x) a b a k → ∀ r, x ≤ r → r ≤ T → c r k = c x k := fun k hk kK h r h1 h2 =>
    fiveHidden_persist (P := fun r => c r k = c x k) (fun r g1 g2 e => (W.fixed hχ g1 g2 (Or.inl rfl) hk h).trans e) (le_refl x) h1 h2 rfl
  have lev : ∀ r, x ≤ r → r ≤ T → c r a 1 = c x a 1 := fun r h1 h2 =>
    fiveHidden_persist (P := fun r => c r a 1 = c x a 1) (fun r g1 g2 e => (fiveOutside_round hχ W.run W.few (W.pair r g1 g2.le) (W.nd r g1 g2)).levA.trans e) (le_refl x) h1 h2 rfl
  -- the end `e`, active, is on the line through the two places
  have line : ∀ e, (e = a ∨ e = b) → ¬ FiveOutsideDone (c x) a b e z → ¬ FiveOutsideDone (c x) a b e y → ∃ r, x ≤ r ∧ r ≤ T ∧ turn (c r e) (c x y) (c x z) = 0 := fun e he ez ey => by
    obtain ⟨r, r1, r2, ar⟩ := hE.2 e
    have h1 : x ≤ r := by omega
    have h2 : r < T := by omega
    have H := W.pair r h1 h2.le
    refine ⟨r, h1, h2.le, ?_⟩
    have R := W.rd hχ h1 h2 (Or.inl rfl) hz za hy hw yz wz yw
    have hid : ∀ k, k ∈ fiveQuietInner a b → k ∈ K → ¬ FiveOutsideDone (c x) a b e k → turn (c r e) (c r w) (c r k) = 0 := fun k hk kK ek => by
      obtain ⟨l, hl, l1, l2, l3, l4⟩ := fiveQuiet_hider (W.run.inj r) H (Or.inr (fiveQuiet_low H hk)) (W.blind hχ h1 h2 he hk ek ar)
      have lw : l = w := by
        rcases R.only l hl with h | h | h
        · exact absurd (h ▸ l4) (W.blind hχ h1 h2 he hz ez ar)
        · exact absurd (h ▸ l4) (W.blind hχ h1 h2 he hy ey ar)
        · exact h
      rw [lw] at l3
      exact fiveQuiet_between_turn l3
    have t1 := hid y hy hK' ey
    have t2 := hid z hz hK ez
    have ew : c r e ≠ c r w := (W.run.inj r).ne (by rcases he with h | h <;> rw [h] <;> [exact (fiveQuiet_inner.1 hw).1.symm; exact (fiveQuiet_inner.1 hw).2.symm])
    rw [← fix y hy hK' ya r h1 h2.le, ← fix z hz hK za r h1 h2.le]
    have t3 : turn (c r y) (c r w) (c r e) = 0 := by unfold turn at t1 ⊢; linarith
    have t4 : turn (c r z) (c r w) (c r e) = 0 := by unfold turn at t2 ⊢; linarith
    have := fiveQuiet_turn_trans ew.symm t3 t4
    unfold turn at this ⊢; linarith
  obtain ⟨r, r1, r2, l1⟩ := line a (Or.inl rfl) za ya
  obtain ⟨s, s1, s2, l2⟩ := line b (Or.inr rfl) zb yb
  have g1 := fiveQuiet_strict (W.pair r r1 r2) hy
  have g2 := fiveQuiet_strict (W.pair s s1 s2) hy
  have g3 := fiveQuiet_strict (W.pair r r1 r2) hz
  have g4 := fiveQuiet_strict (W.pair s s1 s2) hz
  have g5 := fiveQuiet_low (W.pair r r1 r2) hy
  have g6 := fiveQuiet_low (W.pair r r1 r2) hz
  rw [fix y hy hK' ya r r1 r2] at g1 g5
  rw [fix y hy hK' ya s s1 s2] at g2
  rw [fix z hz hK za r r1 r2] at g3 g6
  rw [fix z hz hK za s s1 s2] at g4
  unfold turn at l1 l2
  rw [(W.pair s s1 s2).lev, lev s s1 s2, ← lev r r1 r2] at l2
  -- the level of the ends meets the line once
  have h1 : (c r a 0 - c s b 0) * (c x z 1 - c x y 1) = 0 := by linear_combination l2 - l1
  have h2 : c x z 1 = c x y 1 := by
    rcases mul_eq_zero.1 h1 with h | h <;> linarith
  rw [h2] at l1
  have h3 : (c x y 0 - c x z 0) * (c x y 1 - c r a 1) = 0 := by linear_combination l1
  rcases mul_eq_zero.1 h3 with h | h
  · refine yz (W.run.inj x (P_ext (by linarith) h2.symm))
  · linarith

/-- **The first widening after a rest: fewer robots in the column of `z`**, and all landed ones inside and not deep. -/
theorem FiveHiddenWindow.rounds (hz : z ∈ fiveQuietInner a b) (hy : y ∈ fiveQuietInner a b) (hw : w ∈ fiveQuietInner a b) (yz : y ≠ z) (wz : w ≠ z) (yw : y ≠ w)
    (za : ¬ FiveOutsideDone (c x) a b a z) (zb : ¬ FiveOutsideDone (c x) a b b z)
    (fy : ∀ r, x ≤ r → r ≤ T → FiveSettledRunFlat (c r a) (c r b) (c r y)) (fw : ∀ r, x ≤ r → r ≤ T → FiveSettledRunFlat (c r a) (c r b) (c r w)) (hK : z ∈ K := by first | assumption | trivial) :
    -- a widening makes the state good
    (∀ r, x ≤ r → r < T → 4 * (c r b 0 - c r a 0) ≤ c (r + 1) b 0 - c (r + 1) a 0 →
      FiveHiddenIn (c (r + 1)) a b z y w (c (r + 1) y 0 = c (r + 1) z 0) (c (r + 1) w 0 = c (r + 1) z 0)) ∧
    -- and needs a robot that left the column
    ∀ s r, x ≤ s → s ≤ r → r < T → FiveHiddenIn (c s) a b z y w (c s y 0 = c s z 0) (c s w 0 = c s z 0) → (∀ i, s ≤ i → i < r → c (i + 1) a = c i a ∧ c (i + 1) b = c i b) →
      4 * (c r b 0 - c r a 0) ≤ c (r + 1) b 0 - c (r + 1) a 0 → fiveHiddenCol (c (r + 1)) z y w < fiveHiddenCol (c s) z y w := by
  have Rd := fun r h1 h2 => W.rd hχ (r := r) h1 h2 (Or.inl rfl) hz za hy hw yz wz yw
  constructor
  · intro r h1 h2 h4
    have R := Rd r h1 h2
    have hab := fiveQuiet_lt R.pair
    have hab' := fiveQuiet_lt R.rd.pair
    have key : ∀ k ∈ fiveQuietInner a b, FiveSettledRunFlat (c r a) (c r b) (c r k) → InDisc (c (r + 1) a) (c (r + 1) b) (c (r + 1) k) ∧ ¬ OnCirc (c (r + 1) a) (c (r + 1) b) (c (r + 1) k) ∧
        6 * (c (r + 1) a 1 - c (r + 1) k 1) ≤ c (r + 1) b 0 - c (r + 1) a 0 := fun k hk F => by
      have F' : FiveSettledRunFlat (c r a) (c r b) (c (r + 1) k) := by
        obtain ⟨s, hs, es⟩ := W.run.step r
        rcases fiveOutside_landing (col := col) (τ := σ r) hχ (W.run.inj r) W.few hs R.pair hk with h | h
        · rw [es, h]; exact F
        · rw [es]; exact h
      have l := R.rd.left
      have rr := R.rd.right
      rw [inDisc_iff hab', onCirc_iff hab', R.rd.levA]
      have a1 := F'.left
      have a2 := F'.right
      have f1 := F'.f1
      have f2 := F'.f2
      have f3 := F'.f3
      have lt : (c (r + 1) k 1 - c r a 1) ^ 2 < (c (r + 1) k 0 - c (r + 1) a 0) * (c (r + 1) b 0 - c (r + 1) k 0) := by
        rcases le_total (c (r + 1) k 0 - c (r + 1) a 0) (c (r + 1) b 0 - c (r + 1) k 0) with g | g
        · have h5 := mul_le_mul (show c (r + 1) k 0 - c r a 0 ≤ c (r + 1) k 0 - c (r + 1) a 0 by linarith) (show 2 * (c r b 0 - c r a 0) ≤ c (r + 1) b 0 - c (r + 1) k 0 by linarith) (by linarith) (by linarith)
          have h6 := mul_pos (sub_pos.2 hab) (sub_pos.2 a1)
          linarith
        · have h5 := mul_le_mul (show 2 * (c r b 0 - c r a 0) ≤ c (r + 1) k 0 - c (r + 1) a 0 by linarith) (show c r b 0 - c (r + 1) k 0 ≤ c (r + 1) b 0 - c (r + 1) k 0 by linarith) (by linarith) (by linarith)
          have h6 := mul_pos (sub_pos.2 hab) (sub_pos.2 a2)
          linarith
      exact ⟨lt.le, lt.ne, by linarith⟩
    obtain ⟨y1, y2, y3⟩ := key y hy (fy r h1 h2.le)
    obtain ⟨w1, w2, w3⟩ := key w hw (fw r h1 h2.le)
    exact ⟨y1, w1, fun _ _ => ⟨fun h => absurd h w2, Or.inl y3⟩, fun _ _ => ⟨fun h => absurd h y2, Or.inl w3⟩, Or.inr ⟨id, id⟩⟩
  · intro s r h0 h1 h2 I rest h4
    have hxr : x ≤ r := h0.trans h1
    have R := Rd r hxr h2
    have ends : ∀ i, s ≤ i → i ≤ r → c i a = c r a ∧ c i b = c r b := fun i g1 g2 => by
      have f : ∀ j, s ≤ j → j ≤ r → c j a = c s a ∧ c j b = c s b := fun j g1 g2 =>
        fiveHidden_persist (P := fun j => c j a = c s a ∧ c j b = c s b) (fun j g1 g2 e => ⟨(rest j g1 g2).1.trans e.1, (rest j g1 g2).2.trans e.2⟩) (le_refl s) g1 g2 ⟨rfl, rfl⟩
      exact ⟨(f i g1 g2).1.trans (f r h1 (le_refl r)).1.symm, (f i g1 g2).2.trans (f r h1 (le_refl r)).2.symm⟩
    have zc : ∀ i, x ≤ i → i ≤ T → c i z = c x z := fun i g1 g2 =>
      fiveHidden_persist (P := fun i => c i z = c x z) (fun r g1 g2 e => (W.fixed hχ g1 g2 (Or.inl rfl) hz za).trans e) (le_refl x) g1 g2 rfl
    have hab := fiveQuiet_lt R.pair
    -- `z` is deeper than the disc
    have deep : 2 * (c r b 0 - c r a 0) < 3 * (c r a 1 - c r z 1) := by
      have n1 : ¬ FiveOutsideSettled (c (r + 1)) a z := fun h => za ((W.done hχ (by omega) h2 (Or.inl rfl) hz).1 (Or.inr h))
      have n2 : ¬ FiveOutsideSettled (c (r + 1)) b z := fun h => zb ((W.done hχ (by omega) h2 (Or.inr rfl) hz).1 (Or.inr h))
      unfold FiveOutsideSettled at n1 n2
      obtain ⟨-, -, -, z0, z1, -⟩ := R.box hz
      rw [abs_of_neg (sub_neg.2 z0), R.rd.levA] at n1
      rw [abs_of_pos (sub_pos.2 z1), R.rd.levB, R.pair.lev] at n2
      rw [R.zq] at n1 n2
      linarith
    have J := fiveHidden_persist (P := fun i => FiveHiddenIn (c i) a b z y w (c s y 0 = c s z 0) (c s w 0 = c s z 0) ∨ FiveHiddenLess (c i) z y w (c s y 0 = c s z 0) (c s w 0 = c s z 0))
      (fun i g1 g2 e => (Rd i (h0.trans g1) (g2.trans h2)).state (rest i g1 g2).1 (rest i g1 g2).2
        (by rw [(ends i g1 g2.le).1, (ends i g1 g2.le).2, zc i (h0.trans g1) (by omega), ← zc r hxr h2.le]; exact deep) e) (le_refl s) h1 (le_refl r) (Or.inl I)
    -- an end that goes out sees `y` or `w` outside the disc
    have out : ¬ InDisc (c r a) (c r b) (c r y) ∨ ¬ InDisc (c r a) (c r b) (c r w) := by
      obtain ⟨s', hs, es⟩ := W.run.step r
      have see : ∀ e, (e = a ∨ e = b) → c (r + 1) e ≠ c r e → (∃ j, j ≠ a ∧ j ≠ b ∧ SeesOpaque (c r) e j ∧ ¬ InDisc (c r a) (c r b) (c r j)) → ¬ InDisc (c r a) (c r b) (c r y) ∨ ¬ InDisc (c r a) (c r b) (c r w) :=
        fun e he me ⟨j, ja, jb, sj, jo⟩ => by
          have ae : e ∈ σ r := by by_contra h; exact me (run_rounds_idle W.run r e h)
          rcases R.only j (fiveQuiet_inner.2 ⟨ja, jb⟩) with h | h | h
          · refine absurd (h ▸ sj) (W.blind hχ hxr h2 he hz ?_ ae)
            rcases he with h | h <;> rw [h] <;> assumption
          · exact Or.inl (h ▸ jo)
          · exact Or.inr (h ▸ jo)
      rcases R.rd.left.lt_or_eq with g | g
      · refine see a (Or.inl rfl) (fun h => by rw [h] at g; exact lt_irrefl _ g) ?_
        obtain ⟨j, j1, j2, j3, j4⟩ := fiveHidden_outSeen (χ := χ) (col := col) (τ := σ r) (W.run.inj r) R.pair hs (by rw [← es]; linarith)
        exact ⟨j, j1, j2, j3, fun D => j4 ((inDisc_iff hab).1 D)⟩
      · have g' : c r b 0 < c (r + 1) b 0 := by linarith
        refine see b (Or.inr rfl) (fun h => by rw [h] at g'; exact lt_irrefl _ g') ?_
        obtain ⟨j, j1, j2, j3, j4⟩ := fiveHidden_outSeen (χ := χ) (col := col) (τ := σ r) (W.run.inj r) (fiveSettledRun_right R.pair) hs (by rw [← es]; linarith)
        refine ⟨j, j2, j1, j3, fun D => j4 ?_⟩
        unfold Cap; rw [R.pair.lev]; linarith [(inDisc_iff hab).1 D]
    have L : FiveHiddenLess (c r) z y w (c s y 0 = c s z 0) (c s w 0 = c s z 0) := J.resolve_left fun h => out.elim (fun g => g h.inY) fun g => g h.inW
    have ey : c (r + 1) y 0 = c (r + 1) z 0 → c r y 0 = c r z 0 := fun h => by
      rw [R.zq] at h
      exact (fiveHidden_colStay (fun hm => (R.short hm).resolve_right fun g => out.elim (fun f => f (le_of_eq g.1)) fun f => f (le_of_eq g.2.2.2.2.1)) h).2
    have ew : c (r + 1) w 0 = c (r + 1) z 0 → c r w 0 = c r z 0 := fun h => by
      rw [R.zq] at h
      exact (fiveHidden_colStay (fun hm => (R.symm.short hm).resolve_right fun g => out.elim (fun f => f (le_of_eq g.2.2.2.2.1)) fun f => f (le_of_eq g.1)) h).2
    obtain ⟨L1, L2, L3⟩ := L
    unfold fiveHiddenCol
    exact fiveHidden_colLess (fun h => L1 (ey h)) (fun h => L2 (ew h)) (L3.imp (fun h => ⟨h.1, fun h' => h.2 (ey h')⟩) fun h => ⟨h.1, fun h' => h.2 (ew h')⟩)

/-- **Item (3): no end has done its part for `z`.  At most 1816 epochs.** -/
theorem FiveHiddenWindow.none (hz : z ∈ fiveQuietInner a b) (hy : y ∈ fiveQuietInner a b) (hw : w ∈ fiveQuietInner a b) (yz : y ≠ z) (wz : w ≠ z) (yw : y ≠ w)
    (za : ¬ FiveOutsideDone (c x) a b a z) (zb : ¬ FiveOutsideDone (c x) a b b z)
    (fy : ∀ r, x ≤ r → r ≤ T → FiveSettledRunFlat (c r a) (c r b) (c r y)) (fw : ∀ r, x ≤ r → r ≤ T → FiveSettledRunFlat (c r a) (c r b) (c r w))
    {N : ℕ} {t : ℕ → ℕ} (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) (h0 : x ≤ t 0) (hT : t N ≤ T) (hK : z ∈ K := by first | assumption | trivial) : N ≤ 1816 := by
  obtain ⟨P1, P2⟩ := W.rounds hχ hz hy hw yz wz yw za zb fy fw
  -- the first widening from `s` on, and the epochs before it
  have cut : ∀ s, x ≤ s → ∀ (N : ℕ) (t : ℕ → ℕ), (∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) → s ≤ t 0 → t N ≤ T → N ≤ 453 ∨
      ∃ r, s ≤ r ∧ r < T ∧ (∀ i, s ≤ i → i < r → c (i + 1) a = c i a ∧ c (i + 1) b = c i b) ∧ 4 * (c r b 0 - c r a 0) ≤ c (r + 1) b 0 - c (r + 1) a 0 ∧
        ∃ (N' : ℕ) (t' : ℕ → ℕ), (∀ i, i < N' → RoundEpoch σ (t' i) (t' (i + 1))) ∧ r + 1 ≤ t' 0 ∧ t' N' ≤ T ∧ N ≤ 454 + N' := by
    intro s hs N t hE h0 hT
    have m0 : t 0 ≤ t N := fiveHidden_mono hE (Nat.zero_le N) (le_refl N)
    have str : ∀ v, s ≤ v → v ≤ T → (∀ i, s ≤ i → i < v → c (i + 1) a = c i a ∧ c (i + 1) b = c i b) → FiveQuietStretch χ col σ c a b s v := fun v _ g1 g2 =>
      ⟨W.run, W.few, fun r f1 f2 => W.pair r (hs.trans f1) (f2.trans g1), g2, fun r f1 f2 =>
        fiveOutside_goal (W.pair r (hs.trans f1) (f2.le.trans g1)) hz (W.out hχ (hs.trans f1) (f2.le.trans g1) (Or.inl rfl) hz za)⟩
    by_cases all : ∀ i, s ≤ i → i < t N → c (i + 1) a = c i a ∧ c (i + 1) b = c i b
    · exact Or.inl (fiveQuiet_stretch_le hχ (str (t N) (h0.trans m0) hT all) hE h0 (le_refl _))
    right
    push Not at all
    have ex : ∃ i, s ≤ i ∧ i < t N ∧ ¬ (c (i + 1) a = c i a ∧ c (i + 1) b = c i b) := by
      obtain ⟨i, i1, i2, i3⟩ := all; exact ⟨i, i1, i2, fun h => i3 h.1 h.2⟩
    obtain ⟨r1, r2, r3⟩ := Nat.find_spec ex
    have mn := fun i (h : i < Nat.find ex) => Nat.find_min ex h
    generalize Nat.find ex = r at r1 r2 r3 mn
    have before : ∀ i, s ≤ i → i < r → c (i + 1) a = c i a ∧ c (i + 1) b = c i b := fun i g1 g2 => by
      by_contra h; exact mn i g2 ⟨g1, g2.trans r2, h⟩
    refine ⟨r, r1, r2.trans_le hT, before, ((W.rd hχ (hs.trans r1) (r2.trans_le hT) (Or.inl rfl) hz za hy hw yz wz yw).quad).resolve_left r3, ?_⟩
    by_cases g : t 0 ≤ r
    · obtain ⟨i, i1, i2, i3⟩ := fiveQuiet_find (t := t) g r2
      have := fiveQuiet_stretch_le hχ (str r r1 (r2.le.trans hT) before) (t := t) (N := i) (fun j hj => hE j (by omega)) h0 i2
      exact ⟨N - (i + 1), fun j => t (i + 1 + j), fun j hj => hE (i + 1 + j) (by omega), i3, by show t (i + 1 + (N - (i + 1))) ≤ T; rw [show i + 1 + (N - (i + 1)) = N by omega]; exact hT, by omega⟩
    · exact ⟨N, t, hE, by omega, hT, by omega⟩
  -- after a widening
  have ind : ∀ k s, x ≤ s → FiveHiddenIn (c s) a b z y w (c s y 0 = c s z 0) (c s w 0 = c s z 0) → fiveHiddenCol (c s) z y w ≤ k → ∀ (N : ℕ) (t : ℕ → ℕ),
      (∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) → s ≤ t 0 → t N ≤ T → N ≤ 453 + 454 * k := by
    intro k
    induction k with
    | zero =>
      intro s hs I hk N t hE h0 hT
      rcases cut s hs N t hE h0 hT with h | ⟨r, r1, r2, r3, r4, _⟩
      · exact h.trans (Nat.le_add_right _ _)
      · exact absurd (P2 s r hs r1 r2 I r3 r4) (by omega)
    | succ k ih =>
      intro s hs I hk N t hE h0 hT
      rcases cut s hs N t hE h0 hT with h | ⟨r, r1, r2, r3, r4, N', t', q1, q2, q3, q4⟩
      · exact h.trans (Nat.le_add_right _ _)
      · have := P2 s r hs r1 r2 I r3 r4
        have := ih (r + 1) (by omega) (P1 r (by omega) r2 r4) (by omega) N' t' q1 q2 q3
        rw [Nat.mul_succ]; linarith
  rcases cut x (le_refl x) N t hE h0 hT with h | ⟨r, r1, r2, r3, r4, N', t', q1, q2, q3, q4⟩
  · omega
  · have := ind 2 (r + 1) (by omega) (P1 r r1 r2 r4) (by unfold fiveHiddenCol; split_ifs <;> omega) N' t' q1 q2 q3
    omega

end Window

/-! ## The bound -/

section Final

variable {n m : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {χ : Choice} {a b e z : Fin n} {x T N : ℕ}

/-- The two other robots between the ends. -/
theorem fiveHidden_others (hn : n = 5) (hab : a ≠ b) (hz : z ∈ fiveQuietInner a b) :
    ∃ y w, y ∈ fiveQuietInner a b ∧ w ∈ fiveQuietInner a b ∧ y ≠ z ∧ w ≠ z ∧ y ≠ w := by
  obtain ⟨g, g1, g2, g3⟩ := fiveSettledRun_number hn hab
  obtain ⟨v, rfl⟩ := g2 z hz
  have h : ∀ v : Fin 3, v + 1 ≠ v ∧ v + 2 ≠ v ∧ v + 1 ≠ v + 2 := by decide
  exact ⟨g (v + 1), g (v + 2), g1 _, g1 _, g3.ne (h v).1, g3.ne (h v).2.1, g3.ne (h v).2.2⟩

/-- **Five robots: in 1817 epochs without a `Departure` some end does its part for some robot**, if this is not done for all of them. -/
theorem fiveHidden_window (hχ : Chooser χ) (hn : n = 5) (W : FiveHiddenWindow χ col σ c a b Set.univ x T) (hz : z ∈ fiveQuietInner a b) (he : e = a ∨ e = b) (h : ¬ FiveOutsideDone (c x) a b e z)
    {t : ℕ → ℕ} (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) (h0 : x ≤ t 0) (hT : t N ≤ T) : N ≤ 1816 := by
  have hab : a ≠ b := (W.pair x (le_refl x) W.le).ne.symm
  -- done by both ends: flat
  have flat : ∀ k ∈ fiveQuietInner a b, FiveOutsideDone (c x) a b a k → FiveOutsideDone (c x) a b b k → ∀ r, x ≤ r → r ≤ T → FiveSettledRunFlat (c r a) (c r b) (c r k) := fun k hk h1 h2 r r1 r2 => by
    rcases (W.done hχ r1 r2 (Or.inl rfl) hk).2 h1 with g | g
    · exact g
    rcases (W.done hχ r1 r2 (Or.inr rfl) hk).2 h2 with g' | g'
    · exact g'
    exact fiveSettledRun_flat (fiveQuiet_lt (W.pair r r1 r2)) (fiveQuiet_low (W.pair r r1 r2) hk) (fiveOutside_both (W.pair r r1 r2) hk g g')
  -- done by one end only
  have one : ∀ k ∈ fiveQuietInner a b, ¬ (FiveOutsideDone (c x) a b a k ↔ FiveOutsideDone (c x) a b b k) → N ≤ 1816 := fun k hk hk' => by
    obtain ⟨y, w, hy, hw, yk, wk, yw⟩ := fiveHidden_others hn hab hk
    by_cases ka : FiveOutsideDone (c x) a b a k
    · have kb : ¬ FiveOutsideDone (c x) a b b k := fun kb => hk' ⟨fun _ => kb, fun _ => ka⟩
      have lev := (W.pair x (le_refl x) W.le).lev.symm
      have := W.mirror.half hχ (by rwa [fiveHidden_innerSwap]) (by rwa [fiveHidden_innerSwap]) (by rwa [fiveHidden_innerSwap]) yk wk yw
        (fun h => kb ((fiveHidden_mirrorDone lev).1 h)) ((fiveHidden_mirrorDone lev).2 ka) hE h0 hT
      omega
    · have kb : FiveOutsideDone (c x) a b b k := by
        by_contra kb; exact hk' ⟨fun h => absurd h ka, fun h => absurd h kb⟩
      have := W.half hχ hk hy hw yk wk yw ka kb hE h0 hT
      omega
  obtain ⟨y, w, hy, hw, yz, wz, yw⟩ := fiveHidden_others hn hab hz
  by_cases iz : FiveOutsideDone (c x) a b a z ↔ FiveOutsideDone (c x) a b b z
  swap
  · exact one z hz iz
  by_cases iy : FiveOutsideDone (c x) a b a y ↔ FiveOutsideDone (c x) a b b y
  swap
  · exact one y hy iy
  by_cases iw : FiveOutsideDone (c x) a b a w ↔ FiveOutsideDone (c x) a b b w
  swap
  · exact one w hw iw
  have za : ¬ FiveOutsideDone (c x) a b a z := fun g => by
    rcases he with he | he <;> rw [he] at h
    · exact h g
    · exact h (iz.1 g)
  have zb : ¬ FiveOutsideDone (c x) a b b z := fun g => za (iz.2 g)
  rcases Nat.eq_zero_or_pos N with N0 | N0
  · omega
  have t1 : t 1 ≤ T := (fiveHidden_mono hE N0 (le_refl N)).trans hT
  by_cases ya : FiveOutsideDone (c x) a b a y
  swap
  · exact (W.two hχ hz hy hw yz wz yw za zb ya (fun g => ya (iy.2 g)) (hE 0 N0) h0 t1).elim
  by_cases wa : FiveOutsideDone (c x) a b a w
  swap
  · exact (W.two hχ hz hw hy wz yz yw.symm za zb wa (fun g => wa (iw.2 g)) (hE 0 N0) h0 t1).elim
  exact W.none hχ hz hy hw yz wz yw za zb (flat y hy ya (iy.1 ya)) (flat w hw wa (iw.1 wa)) hE h0 hT

/-- **Item (2), five robots: one end `f` has done its part for `z`; then within 36 epochs without a `Departure` the other end `e` has done it, too.** -/
theorem fiveHidden_other (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) {t : ℕ → ℕ} (hE : ∀ i, i < 36 → RoundEpoch σ (t i) (t (i + 1))) (H : Pair (-1) (c (t 0)) a b)
    (nd : ∀ r, t 0 ≤ r → r < t 36 → ¬ Departure (c r) (c (r + 1))) (hz : z ∈ fiveQuietInner a b) {f : Fin n} (he : e = a ∨ e = b) (hf : f = a ∨ f = b)
    (D : FiveOutsideDone (c (t 0)) a b f z) : FiveOutsideDone (c (t 36)) a b e z := by
  have few := fiveQuiet_card hn H.ne.symm
  have l0 := fiveHidden_mono hE (Nat.zero_le 36) (le_refl _)
  have run := fun {r : ℕ} (h1 : t 0 ≤ r) (h2 : r ≤ t 36) => fiveOutside_run hχ hr few H nd h1 h2
  by_contra no
  have no' : ¬ FiveOutsideDone (c (t 0)) a b e z := fun h => no ((run l0 (le_refl _)).2 e z he hz h)
  obtain ⟨y, w, hy, hw, yz, wz, yw⟩ := fiveHidden_others hn H.ne.symm hz
  have W : FiveHiddenWindow χ col σ c a b {z} (t 0) (t 36) := by
    refine ⟨hr, l0, few, fun r h1 h2 => (run h1 h2).1, nd, fun e' z' he' _ hK D' => ?_⟩
    rw [Set.mem_singleton_iff.1 hK] at D' ⊢
    by_cases h : e' = e
    · exact absurd (h ▸ D') no
    · have : e' = f := by
        rcases he with g | g <;> rcases hf with g' | g' <;> rcases he' with g'' | g'' <;> first | exact absurd (g''.trans g.symm) h | exact g''.trans g'.symm | exact absurd (g'.trans g.symm ▸ D) no'
      rw [this]; exact D
  have hK : z ∈ ({z} : Set (Fin n)) := rfl
  have ef : e ≠ f := fun h => no' (h ▸ D)
  rcases he with he | he <;> rcases hf with hf | hf
  · exact ef (he.trans hf.symm)
  · rw [he] at no'; rw [hf] at D
    exact lt_irrefl _ (W.half hχ hz hy hw yz wz yw no' D hE (le_refl _) (le_refl _))
  · rw [he] at no'; rw [hf] at D
    exact lt_irrefl _ (W.mirror.half hχ (by rwa [fiveHidden_innerSwap]) (by rwa [fiveHidden_innerSwap]) (by rwa [fiveHidden_innerSwap]) yz wz yw
        (fun h => no' ((fiveHidden_mirrorDone H.lev.symm).1 h)) ((fiveHidden_mirrorDone H.lev.symm).2 D) hE (le_refl _) (le_refl _))
  · exact ef (he.trans hf.symm)

/-- The pairs of an end and a robot between the ends for which the end has not done its part. -/
def fiveHiddenLeft (p : Config n) (a b : Fin n) : Finset (Fin n × Fin n) := (({a, b} : Finset (Fin n)) ×ˢ fiveQuietInner a b).filter fun k => ¬ FiveOutsideDone p a b k.1 k.2

theorem fiveHidden_left {p : Config n} : (e, z) ∈ fiveHiddenLeft p a b ↔ ((e = a ∨ e = b) ∧ z ∈ fiveQuietInner a b) ∧ ¬ FiveOutsideDone p a b e z := by
  simp [fiveHiddenLeft]

/-- **Five robots, robots outside the disc at any depth, no `Departure`: within 10902 epochs each end has done its part for each robot between them.** -/
theorem fiveHidden_done (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) {t : ℕ → ℕ} (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) (H : Pair (-1) (c (t 0)) a b)
    (nd : ∀ r, t 0 ≤ r → r < t N → ¬ Departure (c r) (c (r + 1))) (hN : 10902 ≤ N) : ∀ e z, (e = a ∨ e = b) → z ∈ fiveQuietInner a b → FiveOutsideDone (c (t 10902)) a b e z := by
  have few := fiveQuiet_card hn H.ne.symm
  have mono := fun {i j : ℕ} (h : i ≤ j) (hj : j ≤ N) => fiveHidden_mono hE h hj
  have run := fun {u r : ℕ} (h1 : t 0 ≤ u) (h2 : u ≤ r) (h3 : r ≤ t N) => fiveOutside_run hχ hr few
    (fiveOutside_run hχ hr few H nd h1 (h2.trans h3)).1 (fun x f1 f2 => nd x (h1.trans f1) f2) h2 h3
  have sub : ∀ u r, t 0 ≤ u → u ≤ r → r ≤ t N → fiveHiddenLeft (c r) a b ⊆ fiveHiddenLeft (c u) a b := fun u r h1 h2 h3 ⟨e, z⟩ hk => by
    rw [fiveHidden_left] at hk ⊢
    exact ⟨hk.1, fun D => hk.2 ((run h1 h2 h3).2 e z hk.1.1 hk.1.2 D)⟩
  by_contra hno
  push Not at hno
  obtain ⟨e, z, he, hz, h⟩ := hno
  have hE' : ∀ i, i < 10902 → RoundEpoch σ (t i) (t (i + 1)) := fun i hi => hE i (hi.trans_le hN)
  have t9 := mono hN (le_refl N)
  have pos : ∀ r, t 0 ≤ r → r ≤ t 10902 → 0 < (fiveHiddenLeft (c r) a b).card := fun r h1 h2 =>
    Finset.card_pos.2 ⟨(e, z), sub r _ h1 h2 t9 (fiveHidden_left.2 ⟨⟨he, hz⟩, h⟩)⟩
  have six : ∀ p : Config n, (fiveHiddenLeft p a b).card ≤ 6 := fun p => by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product]
    exact (Nat.mul_le_mul Finset.card_le_two few)
  have := fiveHidden_count (σ := σ) (Φ := fun r => (fiveHiddenLeft (c r) a b).card - 1) (K := 1817) (by norm_num) 5 10902 t hE'
    (fun r h1 h2 => Nat.sub_le_sub_right (Finset.card_le_card (sub r (r + 1) h1 (Nat.le_succ r) (by omega))) 1) (by have := six (c (t 0)); show _ - 1 ≤ 5; omega) (fun i hi hc => ?_)
  · norm_num at this
  · have l0 := mono (Nat.zero_le i) (by omega)
    have l1 := mono (show i ≤ i + 1817 by omega) (by omega)
    have l2 := fiveHidden_mono hE' hi (le_refl _)
    have W : FiveHiddenWindow χ col σ c a b Set.univ (t i) (t (i + 1817)) := by
      refine ⟨hr, l1, few, fun r h1 h2 => (run l0 h1 (h2.trans (l2.trans t9))).1, fun r h1 h2 => nd r (l0.trans h1) (h2.trans_le (l2.trans t9)), fun e z he hz _ D => ?_⟩
      by_contra D'
      have eq : fiveHiddenLeft (c (t (i + 1817))) a b = fiveHiddenLeft (c (t i)) a b := by
        refine Finset.eq_of_subset_of_card_le (sub _ _ l0 l1 (l2.trans t9)) ?_
        have g1 := hc (t (i + 1817)) l1 (le_refl _)
        have g2 := pos (t i) l0 (l1.trans l2)
        have g3 := pos (t (i + 1817)) (l0.trans l1) l2
        omega
      have := fiveHidden_left.2 ⟨⟨he, hz⟩, D'⟩
      rw [← eq] at this
      exact (fiveHidden_left.1 this).2 D
    have g := fiveHidden_window (N := 1817) (t := fun j => t (i + j)) hχ hn W hz he (fun D => h ((run l0 (l1.trans l2) t9).2 e z he hz D)) (fun j hj => hE' (i + j) (by omega)) (le_refl _) (le_refl _)
    norm_num at g

/-- **Item (4), the bound: five robots, a `Pair`, robots outside the disc at any depth, no `Departure`: `Goal3` within 11809 epochs.** -/
theorem fiveHidden_epochs (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 5) {t : ℕ → ℕ} (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) (H : Pair (-1) (c (t 0)) a b)
    (nG : ∀ r, t 0 ≤ r → r < t N → ¬ Goal3 n m col (c r)) (nd : ∀ r, t 0 ≤ r → r < t N → ¬ Departure (c r) (c (r + 1))) : N ≤ 11809 := by
  by_contra hN
  have hN : 10902 ≤ N := by omega
  have few := fiveQuiet_card hn H.ne.symm
  have l0 := fiveHidden_mono hE (Nat.zero_le 10902) hN
  have l1 := fiveHidden_mono hE hN (le_refl N)
  have D := fiveHidden_done hχ hr hn hE H nd hN
  have S : FiveSettledRunSoft (c (t 10902)) a b := fiveOutside_soft hχ hr few (fiveOutside_run hχ hr few H nd l0 l1).1 (le_refl _) (fun r h1 h2 => absurd h1 (not_le.2 h2)) fun e z he hz => Or.inl (D e z he hz)
  have := fiveOutside_after (N := N - 10902) (t := fun i => t (10902 + i)) hχ hr hn (fun i hi => hE (10902 + i) (by omega)) S
    (fun r h1 h2 => nG r (l0.trans h1) (by rwa [show 10902 + (N - 10902) = N by omega] at h2)) (fun r h1 h2 => nd r (l0.trans h1) (by rwa [show 10902 + (N - 10902) = N by omega] at h2))
  omega

end Final

end

end MobilityMatters.Survey.Separation.Opaque.FiveHidden
