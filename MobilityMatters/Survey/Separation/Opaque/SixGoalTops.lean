module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalTurns

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): six robots, who becomes the top robot

Hub task #7472 (continues #7467, `Opaque/SixGoalTurns.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for
[Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the ends that go inside belong to Lemma 3, pp. 18-19).
**`SixGoalFewRoundsLevels χ 6 5` is proved for every start (`sixGoalTwoTops_levels`, in `SixGoalTwoTops`), so level ends follow within 180 epochs from every start of six robots (`sixGoalTwoTops_level`); `Goal3` for six robots stays OPEN.**  Proved here is item (1) of the task: the hypothesis `lone` of `sixGoalTurns_two` (after every departure
in which `z` moves, `z` is the lone top robot again) is not needed.  For at most six robots, from a round in which `z` is the lone top robot, with nobody else in its column and one to three robots on each side,
**at most two rounds have a departure before the ends are level, and the top robot changes at most once, to an end that then stays alone on top**.  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not results.  `Outer o p e`: `e` is the end of the side `o` (`1` or `-1`).
`Level p`: the ends are level.  `FiveLosses.DepartsAt o p q`: the end of the side `o` goes inwards in this round (a departure).  "On a side" means: strictly further out than `z`.
`SixGoalSteepIn m o p e z b i` (#7452): the end `e` is on the level of `z`, all others are lower, at most three robots `b`, `e`, `i` on the side.  `SixGoalPassingAlone p f` (#7459): the end `f` is alone on top.
`SixGoalTurnsRound χ col τ s p q` ("Round" in the table), `SixGoalTurnsBase p z` ("Base": `z` is a highest robot, nobody else in its column, one to three robots on each side) and `SixGoalTurnsPhase` are those of #7467.

| source | Lean name | status |
|---|---|---|
| p. 23, `Goal3` for six robots in `K` epochs | `FiveCircleFlag.FiveCircleFlagGoal χ 6 K` | OPEN for every `K`, neither proved nor refuted |
| **the ends go inwards at at most five top levels before level ends**, every start | `sixGoalTwoTops_levels` (`SixGoalFewRoundsLevels χ 6 5`, in `SixGoalTwoTops`) | PROVED for `n = 6`, hypothesis: `Chooser χ` (in the definition: `Run`, no level ends) |
| with a robot on the heir place, a robot of the circle that sees nobody off the circle rests | `sixGoalTops_arc` | PROVED for every `n`, hypotheses: distinct positions, every view as it is or turned over, the robot is no end, the two ends of its view are level, it and all in its sight are on the circle over them, it is on the heir place or sees a robot there |
| in the round of a departure the other robots of the side rest | `sixGoalTops_side` | PROVED for every `n`, hypotheses: Round, `SixGoalSteepIn`, the departure |
| a highest robot between the ends does not sink to the level of a robot in its sight | `sixGoalTops_level` | PROVED for every `n`, hypotheses: Round, nobody is higher, it is no end |
| the robots of the other side are lower than the new place of `z`, before and (except for their end) after the round | `sixGoalTops_left`, `sixGoalTops_inner` | PROVED for every `n`, hypotheses: Round, `SixGoalSteepIn`, the departure, `z` sinks |
| **(1) after a departure in which `z` moves, `z` is the lone top robot again or an end is alone on top** | `sixGoalTops_lone` | PROVED for every `n`, hypotheses: Round, `SixGoalSteepIn` (so at most three robots on this side), the departure, `z` moves, the ends are not level after the round |
| from phase `j` on at most `2 - j` departures | `sixGoalTops_count` | PROVED for `n ≤ 6`, hypotheses: `Chooser χ`, `Run`, `Broad`, the phase in round `r`, no level ends in the rounds from `r` to `T - 1` |
| **(1) at most two departures before level ends** | `sixGoalTops_two` | PROVED for `n ≤ 6`, hypotheses: `Chooser χ`, `Run`; in round `r` Base and `z` lone; no level ends in the rounds from `r` to `T - 1` |
| **(1) the top robot changes at most once** | `sixGoalTops_top` | PROVED for `n ≤ 6`, the same hypotheses: in each round `z` is a highest robot, or one end is alone on top from then on |
| the same as a count of top levels; fewer than `6 (2 n + 3)` epochs without level ends (90 for six robots) | `sixGoalTops_levels`, `sixGoalTops_epochs` | PROVED for `n ≤ 6`, the same hypotheses |
| Base holds if `z` is lone, alone in its column, with at least two robots on each side | `sixGoalTops_base` | PROVED for `n ≤ 6` |
| (2), one case: `z` and one end are the two top robots | `sixGoalTops_pair` | PROVED for `n ≤ 6`, hypotheses: `Chooser χ`, `Run`, Base, all others lower, the robots on the side of this end are in the closed disc over `z` and the end, no level ends in the rounds from `r` to `T - 1` |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The argument for `sixGoalTops_lone`

1. *The side `o` of the departure.*  `e` goes inwards only if a robot is on the heir place and the whole side is on the circle over `z` and `e`.  Then `act3` lets every other robot of the side stay (`HeirIn`).  `z` sees all of them,
   since they are on one circle with it, and it never sinks to a level that it sees (`Good5`).  The new place of `e` is lower than `z` by a third of the width of the disc, and `z` sinks by less.
2. *The other side.*  `e` sees nobody of it (such a robot would be off the circle), so each `l` there is hidden by a robot of the circle.  This makes `l` lower than `z` by at least twice the distance from `z` to the hiding robot
   (`sixGoalTops_hidden`), and `z` sinks by less than a third of this distance.  In the round only the end `f` of this side can rise, and it climbs to the old level of some robot, which is not the new level of `z`.
3. *A robot higher than `z`.*  On the side `o` a robot that is now higher than `z` is in the outer half of the old circle, where further out means higher.  So the highest one is the end.  On the other side it is `f`.
   If both ends were highest, they would be level.
4. *After it.*  With an end alone on top nobody goes inwards before level ends (#7459).  So the case that `lone` excluded ends the count.

The remark of #7467 that `C` changes of the top robot give at most `2 (C + 1)` departures is not used.

## The search before the proof

The scratch program of #7452 and #7467 with a count of who is on top after a departure (four seeds of 55 seconds, about 4 CPU-minutes; NOT exact: 1500 bits, the free places are samples), six robots, with new starts in which a robot
of the circle is close to the end.  674 departures before level ends, each the only one of its run.  `z` moved in 369 of the rounds that were checked: 151 times `z` was the lone top robot after it, 218 times an end was higher,
never another robot, and never was anybody on the level of `z`.  So a change of the top robot does occur in the samples, at most once in a run.  This is evidence, not a proof.

## NOT FORMALISED here, in one list

* `SixGoalFewRoundsLevels χ 6 K` for `K < 5`, or `Goal3` for six robots.  Proved elsewhere: `SixGoalFewRoundsLevels χ 6 5` (`sixGoalTwoTops_levels`, in `SixGoalTwoTops`) and level ends within 180 epochs from every start (`sixGoalTwoTops_level`).
* Starts with several top robots other than `sixGoalTops_pair` (item (2) of the task): two top robots between the ends, or a robot of the side outside the disc.
* Four robots on one side of `z` (item (3)), or another robot in the column of `z`.
* A run in Lean with a departure that meets the hypotheses, or one with two departures.
-/

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalTops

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
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (Kind5)
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveInside (fiveInside_neg)
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveFar (FiveFarBrief fiveFarWidth)
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveFourWhole (fiveFourWhole_cos fiveFourWhole_turn)
open MobilityMatters.Survey.Separation.Opaque.FiveFirstPair
open MobilityMatters.Survey.Separation.Opaque.FiveGoal
open MobilityMatters.Survey.Separation.Opaque.SixGoal
open MobilityMatters.Survey.Separation.Opaque.SixGoalFewRounds
open MobilityMatters.Survey.Separation.Opaque.SixGoalDrops
open MobilityMatters.Survey.Separation.Opaque.SixGoalSteep

open MobilityMatters.Survey.Separation.Opaque.SixGoalPassing
open MobilityMatters.Survey.Separation.Opaque.SixGoalTurns

noncomputable section

open Classical

/-! ## With the heir place taken, a robot of a clean circle rests -/

section Rule

variable {n m : ℕ} {q p : Config n} {col : Fin n → Fin m} {o : ℝ} {a b c e h j k z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- **On the circle, with a robot on the heir place and nobody in sight off the circle, a robot stays**, for every choice (`act3` stays by `HeirIn`). -/
theorem sixGoalTops_core (hm : 0 < m) {A B x : P} {V : Finset (P × Fin m)} (hl : A 1 = B 1) (hab : A 0 < B 0) (hC : OnCirc A B x) (hlt : x 1 < A 1) {d : ℝ} (hd : d = 1 ∨ d = -1)
    (hh : Program.unit A B x = polar d (brk m) 1 ∨ ∃ y ∈ V, Program.unit A B y.1 = polar d (brk m) 1) (hn : ∀ y, ¬ Loose A B (V.image Prod.fst) y) :
    midRule5By χ A B x V (V.image Prod.fst) = x := by
  have hH : HeirIn (chart (viewAt A B x V)) := by
    refine ⟨d, hd, hh.imp (fun hu => ?_) fun ⟨y, hy, hu⟩ => ?_⟩
    · show bend (unwarp (viewAt A B x V)) (Program.unit A B x) = _
      rw [hu]; exact FourRise.heir_plane hm _ hd
    have e1 : bend (unwarp (viewAt A B x V)) (Program.unit A B y.1) = heirPt (chart (viewAt A B x V)) d := by
      rw [hu]; exact FourRise.heir_plane hm _ hd
    obtain ⟨a0, a1⟩ := RevisedThree.alpha_bounds (D := chart (viewAt A B x V)) hm
    have h1 := Real.sin_pos_of_pos_of_lt_pi a0 (by linarith [Real.pi_pos])
    have h2 : (heirPt (chart (viewAt A B x V)) d).2 ≠ 0 := by
      unfold heirPt Program.polar; simp only; linarith
    refine ⟨(bend (unwarp (viewAt A B x V)) (Program.unit A B y.1), y.2), Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨y, hy, rfl⟩, rfl⟩, ?_⟩, e1⟩
    simp only [e1]
    exact ⟨fun h => h2 (by rw [h]; rfl), fun h => h2 (by rw [h]; rfl)⟩
  have hact : act3 (chart (viewAt A B x V)) (Apart3 (viewAt A B x V)) = .stay := by
    unfold act3
    by_cases hk : (chart (viewAt A B x V)).k ≤ 1
    · rw [ite_eq_left hk]
    · rw [ite_eq_right hk, ite_eq_left hH]
  unfold midRule5By
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne, ite_eq_left hC]
  split_ifs
  · rfl
  · unfold circleRule5By
    rw [ite_eq_left (Or.inl hn), hact]; rfl

/-- The same for a robot that sees its two ends `a`, `b`, in its frame. -/
theorem sixGoalTops_rule (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (ha : leftEnd ((globalView col q j).image Prod.fst) = q a)
    (hb : rightEnd ((globalView col q j).image Prod.fst) = q b)
    (hT : ¬ (LeftTerm (q j) ((globalView col q j).image Prod.fst) ∨ RightTerm (q j) ((globalView col q j).image Prod.fst)))
    (hC : OnCirc (q a) (q b) (q j)) (hlt : q j 1 < q a 1) {d : ℝ} (hd : d = 1 ∨ d = -1) (hh : j = h ∨ SeesOpaque q j h) (hu : Program.unit (q a) (q b) (q h) = polar d (brk m) 1)
    (hall : ∀ k, k ≠ j → SeesOpaque q j k → k = a ∨ k = b ∨ OnCirc (q a) (q b) (q k)) : rule5By χ (q j) (globalView col q j) = q j := by
  unfold rule5By
  rw [ite_eq_right hT, ha, hb]
  refine sixGoalTops_core (Fin.pos (col j)) hl hab hC hlt hd ?_ fun y hy => ?_
  · by_cases jh : j = h
    · left; rw [jh]; exact hu
    · right
      obtain ⟨y, hy, e⟩ := Finset.mem_image.1 (mem_vis (col := col).2 ⟨h, Ne.symm jh, hh.resolve_left jh, rfl⟩)
      exact ⟨y, hy, by rw [e]; exact hu⟩
  · obtain ⟨h1, h2, h3, -, h5⟩ := hy
    obtain ⟨k, k1, k2, rfl⟩ := mem_vis.1 h1
    rcases hall k k1 k2 with h | h | h
    · exact h2 (by rw [h])
    · exact h3 (by rw [h])
    · exact h5 h

/-- The same for the side `o`, still in the frame of the robot. -/
theorem sixGoalTops_frame (ho : o = 1 ∨ o = -1) (K : FiveGoalHull o q j c e) (hlev : q c 1 = q e 1) (x1 : o * q c 0 < o * q j 0) (x2 : o * q j 0 < o * q e 0) (hlow : q j 1 < q e 1)
    (hC : (q e 1 - q j 1) ^ 2 = (o * q j 0 - o * q c 0) * (o * q e 0 - o * q j 0))
    (hT : ¬ (LeftTerm (q j) ((globalView col q j).image Prod.fst) ∨ RightTerm (q j) ((globalView col q j).image Prod.fst)))
    (hh : FivePairRoundsHeir m o q e c h) (sh : j = h ∨ SeesOpaque q j h)
    (hall : ∀ k, k ≠ j → SeesOpaque q j k → k = c ∨ k = e ∨ (q e 1 - q k 1) ^ 2 = (o * q k 0 - o * q c 0) * (o * q e 0 - o * q k 0)) : rule5By χ (q j) (globalView col q j) = q j := by
  obtain ⟨g1, g2⟩ := hh
  unfold fiveFarWidth at g1 g2
  rcases ho with rfl | rfl
  · obtain ⟨ha, hb⟩ := fiveGoal_ends (col := col) K
    have hab : q c 0 < q e 0 := by linarith
    have hR := radius_pos' hab
    have hu : Program.unit (q c) (q e) (q h) = polar 1 (brk m) 1 := by
      refine Prod.ext ?_ ?_ <;> simp only [Program.unit, Program.polar] <;> rw [div_eq_iff hR.ne', radius_of hab]
      · unfold midX; linarith
      · rw [g2, hlev]; ring
    exact sixGoalTops_rule hlev hab ha hb hT ((onCirc_iff hab).2 (by rw [hlev]; linarith)) (by rw [hlev]; exact hlow) (Or.inl rfl) sh hu
      fun k h1 h2 => (hall k h1 h2).imp id (Or.imp id fun h => (onCirc_iff hab).2 (by rw [hlev]; linarith))
  · have K' := fiveGoal_hull_swap K
    rw [neg_neg] at K'
    obtain ⟨ha, hb⟩ := fiveGoal_ends (col := col) K'
    have hab : q e 0 < q c 0 := by linarith
    have hR := radius_pos' hab
    have hu : Program.unit (q e) (q c) (q h) = polar (-1) (brk m) 1 := by
      refine Prod.ext ?_ ?_ <;> simp only [Program.unit, Program.polar] <;> rw [div_eq_iff hR.ne', radius_of hab]
      · unfold midX; linarith
      · rw [g2]; ring
    refine sixGoalTops_rule hlev.symm hab ha hb hT ((onCirc_iff hab).2 (by linarith)) hlow (Or.inr rfl) sh hu fun k h1 h2 => ?_
    rcases hall k h1 h2 with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ((onCirc_iff hab).2 (by linarith)))

/-- **On the circle over the two level ends of its view, with a robot on the heir place, a robot rests if it sees nobody off the circle.**  (`fiveGoal_arc` allows a small shift without the last hypothesis.) -/
theorem sixGoalTops_arc (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (n1 : ¬ Outer 1 p j) (n2 : ¬ Outer (-1) p j) (ho : o = 1 ∨ o = -1)
    (K : FiveGoalHull o p j c e) (hlev : p c 1 = p e 1) (x1 : o * p c 0 < o * p j 0) (x2 : o * p j 0 < o * p e 0) (hlow : p j 1 < p e 1)
    (hC : (p e 1 - p j 1) ^ 2 = (o * p j 0 - o * p c 0) * (o * p e 0 - o * p j 0)) (hh : FivePairRoundsHeir m o p e c h) (sh : j = h ∨ SeesOpaque p j h)
    (hall : ∀ k, k ≠ j → SeesOpaque p j k → k = c ∨ k = e ∨ (p e 1 - p k 1) ^ 2 = (o * p k 0 - o * p c 0) * (o * p e 0 - o * p k 0)) : step5 χ n m col τ s p j = p j := by
  by_cases hσ : j ∈ τ
  swap
  · exact ite_eq_right hσ
  have vs : ∀ k, SeesOpaque (fl (s j) p) j k ↔ SeesOpaque p j k := fun k => sees_flip (hs j) p j k
  have e2 : ∀ x : ℝ, o * s j * (s j * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul (hs j) ho).2]
  have K' : FiveGoalHull (o * s j) (fl (s j) p) j c e := by
    refine ⟨K.na, K.nb, (vs c).2 K.sa, (vs e).2 K.sb, fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩
    · simp only [flip_zero', flip_one', e2]
      exact (K.left k h1 ((vs k).1 h2)).imp id fun h => ⟨by rw [h.1], h.2⟩
    · simp only [flip_zero', flip_one', e2]
      exact (K.right k h1 ((vs k).1 h2)).imp id fun h => ⟨by rw [h.1], h.2⟩
  rw [fiveFirstPair_turn (χ := χ) (m := m) (col := col) hs hσ, sixGoalTops_frame (col := col) (χ := χ) (sg_mul (hs j) ho).1 K' (by simp only [flip_one']; exact hlev)
    (by simp only [flip_zero', e2]; exact x1) (by simp only [flip_zero', e2]; exact x2) (by simp only [flip_one']; exact hlow) (by simp only [flip_zero', flip_one', e2]; exact hC)
    (fivePairRounds_mid (hs j) hp n1 n2) ((fivePairRounds_heir_flip (hs j) ho).2 hh) (sh.imp_right (vs h).2)
    fun k h1 h2 => by simp only [flip_zero', flip_one', e2]; exact hall k h1 ((vs k).1 h2)]
  exact Program.flip_flip (hs j) _

/-- **A highest robot between the ends does not sink to the level of a robot in its sight** (`Good5`), in its frame. -/
theorem sixGoalTops_good (hχ : Chooser χ) (hq : Function.Injective q) (hb : Broad q) (top : ∀ i, q i 1 ≤ q j 1)
    (hT : ¬ (LeftTerm (q j) ((globalView col q j).image Prod.fst) ∨ RightTerm (q j) ((globalView col q j).image Prod.fst))) (kj : k ≠ j) (sk : SeesOpaque q j k) :
    rule5By χ (q j) (globalView col q j) = q j ∨ rule5By χ (q j) (globalView col q j) 1 ≠ q k 1 := by
  have hk : q k ∈ (globalView col q j).image Prod.fst := mem_vis.2 ⟨k, kj, sk, rfl⟩
  have good : ∀ a b, sinkBy χ a b (q j) ((globalView col q j).image Prod.fst) 1 ≠ q k 1 := fun a b =>
    ((sink_good5 (a := a) (b := b) hχ (fiveFirstPair_other (col := col) hq hb j) (own_not hq)).2.1 _ hk).symm
  obtain ⟨i, -, -, hi⟩ := mem_vis.1 (left_mem ⟨_, hk⟩).1
  have hA : leftEnd ((globalView col q j).image Prod.fst) 1 ≤ q j 1 := by rw [← hi]; exact top i
  unfold rule5By
  rw [ite_eq_right hT]
  unfold midRule5By
  generalize leftEnd ((globalView col q j).image Prod.fst) = A at hA ⊢
  generalize rightEnd ((globalView col q j).image Prod.fst) = B
  by_cases c1 : ¬ (A 1 = B 1 ∧ A 0 < B 0)
  · rw [ite_eq_left c1]
    split_ifs
    · exact Or.inr (good _ _)
    · exact Or.inl rfl
  rw [ite_eq_right c1]
  by_cases c2 : q j 1 = A 1
  · rw [ite_eq_left c2]; exact Or.inr (good _ _)
  rw [ite_eq_right c2, ite_eq_left (Or.inl (lt_of_le_of_ne hA (Ne.symm c2)))]
  exact Or.inl rfl

end Rule

/-! ## The round of a departure in which `z` sinks -/

section Round

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {b e f h i j k l z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- The same in a round. -/
theorem sixGoalTops_level (V : SixGoalTurnsRound χ col τ s p q) (top : ∀ i, p i 1 ≤ p z 1) (n1 : ¬ Outer 1 p z) (n2 : ¬ Outer (-1) p z) (kz : k ≠ z) (sk : SeesOpaque p z k) :
    q z = p z ∨ q z 1 ≠ p k 1 := by
  by_cases hσ : z ∈ τ
  swap
  · exact Or.inl (V.round.idle z hσ)
  rw [V.eq, fiveFirstPair_turn (χ := χ) (m := m) (col := col) V.hs hσ]
  rcases sixGoalTops_good (col := col) (k := k) V.ch (fl_inj (V.hs z) V.hp) (fiveFirstPair_broad (V.hs z) V.hb) (fun i => by simp only [flip_one']; exact top i)
    (fivePairRounds_mid (V.hs z) V.hp n1 n2) kz ((sees_flip (V.hs z) p z k).2 sk) with h | h
  · left; rw [h]; exact Program.flip_flip (V.hs z) _
  · right; simpa only [flip_one'] using h

/-- **In the round in which `e` goes inwards the other robots of its side rest**, for every number of robots. -/
theorem sixGoalTops_side (H : SixGoalSteepIn m o p e z b i) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (hd : FiveLosses.DepartsAt o p q)
    (hl : o * p z 0 < o * p l 0) (le : l ≠ e) : q l = p l := by
  have hd' := hd
  rw [V.eq] at hd'
  obtain ⟨h, G, xh, hall⟩ := H.all V.ch V.hp V.hb V.hs V.hL ho hd'
  have lz : l ≠ z := fun h => by rw [h] at hl; exact lt_irrefl _ hl
  have ll := H.low l lz le
  have xl := H.inner l le
  rw [V.eq]
  by_cases hex : ∃ k, k ≠ e ∧ o * p z 0 < o * p k 0 ∧ o * p k 0 < o * p l 0
  swap
  · exact H.rest V.ch V.hp V.hb V.hs ho hl le fun k ke hk => not_lt.1 fun h' => hex ⟨k, ke, hk, h'⟩
  obtain ⟨k, ke, hk, kl⟩ := hex
  by_cases hσ : l ∈ τ
  swap
  · exact ite_eq_right hσ
  have hkl : k ≠ l := fun h => by rw [h] at kl; exact lt_irrefl _ kl
  have sk := StageInside.sees_symm (H.sees V.hp hk kl le)
  have se := H.seesEnd V.hp hk kl le
  have sh : l = h ∨ SeesOpaque p l h := by
    rcases sixGoalSteep_third H.three hk hl H.xe xh hkl ke le with h' | h' | h'
    · rw [h']; exact Or.inr sk
    · exact Or.inl h'.symm
    · exact absurd h' G.he
  obtain ⟨n1, n2⟩ := H.mid V.hp ho hl le
  obtain ⟨a, c, K, hK⟩ := fiveGoal_turn (col := col) V.ch V.hp V.hb V.hs n1 n2 hσ ho
  have ce : c = e := fiveGoal_hull_outer K H.he (Ne.symm le) se
  rw [ce] at K hK
  rcases hK with ⟨-, -, h1⟩ | ⟨-, -, h1⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [H.le] at h1; exact absurd h1 ll.ne
  · have := h1 e (Ne.symm le) se
    rw [H.le] at this; exact absurd ll (not_lt.2 this)
  · exact h1
  have az : a = z := by
    by_contra hne
    refine (H.low a hne fun h' => ?_).ne (h1.trans H.le)
    rw [h'] at K
    rcases K.left k hkl sk with h2 | ⟨h2, -⟩
    · linarith
    · rw [h2] at kl; linarith
  rw [az] at K
  refine sixGoalTops_arc V.hp V.hs n1 n2 ho K H.le.symm hl (H.inner l le) (by rw [H.le]; exact ll) (by rw [H.le]; exact (hall l le hl).2) G.heir sh fun r r1 r2 => ?_
  by_cases rz : r = z
  · exact Or.inl rz
  by_cases re : r = e
  · exact Or.inr (Or.inl re)
  rw [H.le]
  exact Or.inr (Or.inr (hall r re ((K.left r r1 r2).resolve_right fun h' => H.hc r rz h'.1)).2)

/-- When `e` goes inwards, `z` sees every other robot of the side: all are on one circle through `z`. -/
theorem sixGoalTops_sees (H : SixGoalSteepIn m o p e z b i) (hp : Function.Injective p)
    (hall : ∀ l, l ≠ e → o * p z 0 < o * p l 0 → (p z 1 - p l 1) ^ 2 = (o * p l 0 - o * p z 0) * (o * p e 0 - o * p l 0)) (hl : o * p z 0 < o * p l 0) (le : l ≠ e) : SeesOpaque p z l := by
  by_contra hno
  obtain ⟨k, -, -, x1, x2, -, t, t0, t1, e0, e1⟩ := sixGoalSteep_hider hp hl hno
  have xl := H.inner l le
  have ck := hall k (fun h => by rw [h] at x2; linarith) x1
  have cl := hall l le hl
  have e0' : o * p k 0 = o * p z 0 + t * (o * p l 0 - o * p z 0) := by rw [e0]; ring
  rw [e0', e1] at ck
  have h1 := mul_pos (mul_pos t0 (sub_pos.2 hl)) (mul_pos (sub_pos.2 H.xe) (sub_pos.2 t1))
  have h2 : t * (o * p l 0 - o * p z 0) * ((o * p e 0 - o * p z 0) * (1 - t)) = 0 := by linear_combination t ^ 2 * cl - ck
  exact h1.ne' h2

/-- `z` can only sink in this round. -/
theorem sixGoalTops_sunk (H : SixGoalSteepIn m o p e z b i) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (hz : q z ≠ p z) :
    (¬ Outer 1 p z ∧ ¬ Outer (-1) p z) ∧ FiveFirstPairSunk p z (q z) := by
  obtain ⟨a, ha⟩ := H.lft
  have hσ : z ∈ τ := by by_contra h'; exact hz (V.round.idle z h')
  obtain ⟨c, hc⟩ := exists_outer V.hp z (fiveInside_neg ho)
  have n := fiveGoal_mid ho H.he hc H.ne fun h' => by linarith [hc.le a, congrArg (fun k => o * p k 0) h']
  refine ⟨n, ?_⟩
  obtain ⟨-, -, -, ⟨h', -⟩ | ⟨h', -⟩⟩ := fiveGoal_high (fiveGoal_turn (col := col) V.ch V.hp V.hb V.hs n.1 n.2 hσ ho) H.top
  · rw [← V.eq] at h'; exact absurd h' hz
  · rw [← V.eq] at h'; exact h'

/-- The numbers of a robot `l` on the other side that `e` does not see: `a`, `b`, `c` are the ways from `z` to the hiding robot, from there to `e`, and from `l` to `z`; `D` is the depth of `l`. -/
theorem sixGoalTops_hidden {a b c D t : ℝ} (a0 : 0 < a) (b0 : 0 < b) (c0 : 0 < c) (D0 : 0 < D) (ht : b = t * (a + b + c)) (hk : (t * D) ^ 2 = a * b) : 2 * a ≤ D := by
  have w0 : 0 < a + b + c := by linarith
  have h1 : b * D ^ 2 = a * (a + b + c) ^ 2 := by
    have h2 : b * (b * D ^ 2) = b * (a * (a + b + c) ^ 2) := by
      calc b * (b * D ^ 2) = (b * D) ^ 2 := by ring
        _ = (t * D) ^ 2 * (a + b + c) ^ 2 := by nth_rewrite 1 [ht]; ring
        _ = _ := by rw [hk]; ring
    exact mul_left_cancel₀ b0.ne' h2
  have h3 : b * (2 * a) ^ 2 ≤ b * D ^ 2 := by
    rw [h1]
    nlinarith [mul_nonneg a0.le (sq_nonneg (a - b)), mul_pos a0 (mul_pos c0 (show 0 < 2 * a + 2 * b + c by linarith))]
  have h4 := le_of_mul_le_mul_left h3 b0
  nlinarith

/-- **Whoever is on the other side was lower than the new place of `z`**, for every number of robots. -/
theorem sixGoalTops_left (H : SixGoalSteepIn m o p e z b i) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (hd : FiveLosses.DepartsAt o p q) (T : FiveFirstPairSunk p z (q z))
    (hl : o * p l 0 < o * p z 0) : p l 1 < q z 1 := by
  rw [V.eq] at hd
  obtain ⟨h, G, -, -⟩ := H.all V.ch V.hp V.hb V.hs V.hL ho hd
  have no : ∀ k, SeesOpaque p e k → o * p k 0 < o * p z 0 → False := fun k sk hk => by
    have ke : k ≠ e := fun h => by rw [h] at hk; linarith [H.xe]
    nlinarith [G.circ k ke sk, sq_nonneg (p e 1 - p k 1), mul_pos (sub_pos.2 hk) (show 0 < o * p e 0 - o * p k 0 by linarith [H.xe])]
  have ll := H.low l (fun h => by rw [h] at hl; exact lt_irrefl _ hl) fun h => by rw [h] at hl; linarith [H.xe]
  obtain ⟨k, k1, k2, x1, x2, sk, t, t0, t1, e0, e1⟩ := sixGoalSteep_hider (o := -o) V.hp (by linarith [H.xe]) fun sl => no l sl hl
  have D0 : 0 < p e 1 - p l 1 := by rw [H.le]; linarith
  have dk : p e 1 - p k 1 = t * (p e 1 - p l 1) := by rw [e1]; ring
  have ck := G.circ k k1 sk
  have b0 : 0 < o * p e 0 - o * p k 0 := by linarith
  have a0 : 0 < o * p k 0 - o * p z 0 := by
    have h1 := pow_pos (mul_pos t0 D0) 2
    rw [← dk, ck] at h1
    exact (pos_iff_pos_of_mul_pos h1).2 b0
  have h1 := sixGoalTops_hidden (t := t) (c := o * p z 0 - o * p l 0) a0 b0 (by linarith) D0 (by rw [e0]; ring) (by rw [← dk]; exact ck)
  have h2 := (sixGoalSteep_sunk ho T (show o * p z 0 < o * p k 0 by linarith)).2.2
  rw [H.le] at h1
  linarith

/-- **And so it is after the round**, except for the end `f` of that side, which may climb. -/
theorem sixGoalTops_inner (H : SixGoalSteepIn m o p e z b i) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (hd : FiveLosses.DepartsAt o p q) (T : FiveFirstPairSunk p z (q z))
    (hf : Outer (-o) p f) (lf : l ≠ f) (hl : o * p l 0 < o * p z 0) : q l 1 < q z 1 := by
  have old := sixGoalTops_left H V ho hd T hl
  by_cases hσ : l ∈ τ
  swap
  · rw [V.round.idle l hσ]; exact old
  obtain ⟨n1, n2⟩ := fiveGoal_mid ho H.he hf (fun h => by rw [h] at hl; linarith [H.xe]) lf
  obtain ⟨a, c, K, hK⟩ := fiveGoal_turn (col := col) V.ch V.hp V.hb V.hs n1 n2 hσ ho
  rw [← V.eq] at hK
  rcases hK with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, h1, -⟩
  · exact h1.1.trans old
  · exact h1.1.trans old
  · rw [h1]; exact old
  refine h1.trans (sixGoalTops_left H V ho hd T (lt_of_le_of_lt ?_ hl))
  have xf := hf.le l
  obtain ⟨k, k1, k2, hk⟩ : ∃ k, k ≠ l ∧ SeesOpaque p l k ∧ o * p k 0 ≤ o * p l 0 := by
    by_cases sf : SeesOpaque p l f
    · exact ⟨f, lf.symm, sf, by linarith⟩
    obtain ⟨k, k1, -, ⟨t, t0, -, e0, -⟩, sk⟩ := StageInside.nearest V.hp sf
    refine ⟨k, k1, sk, ?_⟩
    have : o * p k 0 = o * p l 0 + t * (o * p f 0 - o * p l 0) := by rw [e0]; ring
    nlinarith [mul_nonneg t0.le (show 0 ≤ o * p l 0 - o * p f 0 by linarith)]
  rcases K.left k k1 k2 with h | ⟨h, -⟩
  · linarith
  · rw [← h]; exact hk

/-- **After a departure in which `z` sinks, `z` is again the lone top robot, or an end is alone on top.**  So another robot than an end never becomes the highest one, and nobody comes to the level of `z`. -/
theorem sixGoalTops_lone (H : SixGoalSteepIn m o p e z b i) (V : SixGoalTurnsRound χ col τ s p q) (hL' : ¬ Level q) (ho : o = 1 ∨ o = -1) (hd : FiveLosses.DepartsAt o p q) (hz : q z ≠ p z) :
    (∀ l, l ≠ z → q l 1 < q z 1) ∨ ∃ f, SixGoalPassingAlone q f := by
  obtain ⟨⟨n1, n2⟩, T⟩ := sixGoalTops_sunk H V ho hz
  have hd' := hd
  rw [V.eq] at hd'
  obtain ⟨h, G, -, hall⟩ := H.all V.ch V.hp V.hb V.hs V.hL ho hd'
  have leave := fun l (hl : o * p z 0 < o * p l 0) => H.leave V.ch V.hp V.hb V.hs V.hL ho hd' hl
  rw [← V.eq] at leave G
  have S := V.stayDeparts H ho hd (Or.inr T)
  have T1 := T.1
  have way : ∀ l, l ≠ z → o * p l 0 < o * p z 0 ∨ o * p z 0 < o * p l 0 := fun l h1 => lt_or_gt_of_ne fun h => H.hc l h1 (by rcases ho with rfl | rfl <;> linarith)
  have rest := fun l (hl : o * p z 0 < o * p l 0) le => sixGoalTops_side H V ho hd hl le
  -- the new level of `z` is the old level of nobody
  have old : ∀ l, p l 1 ≠ q z 1 := fun l => by
    by_cases lz : l = z
    · rw [lz]; exact T1.ne'
    by_cases le : l = e
    · rw [le, H.le]; exact T1.ne'
    rcases way l lz with hl | hl
    · exact (sixGoalTops_left H V ho hd T hl).ne
    · exact ((sixGoalTops_level V H.top n1 n2 lz (sixGoalTops_sees H V.hp (fun l h1 h2 => (hall l h1 h2).2) hl le)).resolve_left hz).symm
  have le : q e 1 < q z 1 := by linarith [G.dep, H.le, (sixGoalSteep_sunk ho T H.xe).2.2]
  obtain ⟨f, hf⟩ := exists_outer V.hp z (fiveInside_neg ho)
  obtain ⟨a, ha⟩ := H.lft
  have xf : o * p f 0 < o * p z 0 := by linarith [hf.le a]
  have oqf := (sixGoal_outer V.round V.hb (fiveInside_neg ho) hf (V.one ho hd)).1
  have ne : ∀ l, l ≠ z → q l 1 ≠ q z 1 := fun l lz => by
    rcases way l lz with hl | hl
    · by_cases lf : l = f
      swap
      · exact (sixGoalTops_inner H V ho hd T hf lf hl).ne
      rw [lf]
      by_cases hσ : f ∈ τ
      swap
      · rw [V.round.idle f hσ]; exact old f
      obtain ⟨-, ⟨j, -, h2⟩, -⟩ := V.round.climb (-o) f (fiveInside_neg ho) V.hb hf hσ ⟨z, H.low f (fun h => by rw [h] at xf; exact lt_irrefl _ xf) fun h => by rw [h] at xf; linarith [H.xe]⟩
      rw [h2]; exact old j
    · by_cases h1 : l = e
      · rw [h1]; exact le.ne
      · rw [rest l hl h1]; exact old l
  by_cases lone : ∀ l, l ≠ z → q l 1 < q z 1
  · exact Or.inl lone
  right
  push Not at lone
  obtain ⟨w, wz, hw⟩ := lone
  obtain ⟨t, -, ht⟩ := Finset.univ.exists_max_image (fun l => q l 1) ⟨z, Finset.mem_univ z⟩
  have ht : ∀ l, q l 1 ≤ q t 1 := fun l => ht l (Finset.mem_univ l)
  have tz : q z 1 < q t 1 := (lt_of_le_of_ne hw (ne w wz).symm).trans_le (ht w)
  -- a highest robot is an end
  have D : ∀ l, q l 1 = q t 1 → Outer o q l ∨ l = f := fun l hlt => by
    have hl1 : q z 1 < q l 1 := by rw [hlt]; exact tz
    have lz : l ≠ z := fun h => by rw [h] at hl1; exact lt_irrefl _ hl1
    rcases way l lz with hl | hl
    · right
      by_contra lf
      exact lt_asymm hl1 (sixGoalTops_inner H V ho hd T hf lf hl)
    left
    obtain ⟨h, oh⟩ := exists_outer V.hq z ho
    by_cases lh : l = h
    · rw [lh]; exact oh
    exfalso
    have l1 : l ≠ e := fun h => by rw [h] at hl1; exact lt_asymm hl1 le
    have ph := S.back H.hc ho ((S o ho l hl).trans_le (oh.le l))
    obtain ⟨c1, d1, -⟩ := leave l hl
    obtain ⟨c2, d2, -⟩ := leave h ph
    have h3 := (sixGoalSteep_sunk ho T hl).2.2
    have xl : o * q l 0 = o * p l 0 := by rw [rest l hl l1]
    rw [← xl] at h3 hl
    have h4 : (p z 1 - q l 1) ^ 2 < (o * q l 0 - o * p z 0) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
    have h5 : o * p e 0 - o * q l 0 < o * q l 0 - o * p z 0 := by
      rw [c1, sq] at h4
      exact lt_of_mul_lt_mul_left h4 (by linarith)
    have h6 : (p z 1 - q h 1) ^ 2 ≤ (p z 1 - q l 1) ^ 2 := by
      rw [c1, c2]
      nlinarith [mul_nonneg (sub_nonneg.2 (oh.le l)) (show 0 ≤ (o * q l 0 - o * p z 0) + (o * q h 0 - o * p z 0) - (o * p e 0 - o * p z 0) by linarith [oh.le l])]
    have h7 : q h 1 = q l 1 := le_antisymm (by rw [hlt]; exact ht h) (by
      have := abs_le_of_sq_le_sq h6 (by linarith)
      linarith [le_abs_self (p z 1 - q h 1)])
    have h8 : (o * q h 0 - o * q l 0) * ((o * q l 0 - o * p z 0) + (o * q h 0 - o * p z 0) - (o * p e 0 - o * p z 0)) = 0 := by
      rw [h7] at c2
      linear_combination c2 - c1
    have h9 := (mul_eq_zero.1 h8).resolve_right (by linarith [oh.le l] : (0 : ℝ) < _).ne'
    exact lh (V.hq (P_ext (by rcases ho with rfl | rfl <;> linarith) h7.symm))
  refine ⟨t, ?_, fun l lt => lt_of_le_of_ne (ht l) fun hl => ?_⟩
  · rcases D t rfl with h | h
    · exact ⟨o, ho, h⟩
    · rw [h]; exact ⟨-o, fiveInside_neg ho, oqf⟩
  · rcases D l hl with h1 | h1 <;> rcases D t rfl with h2 | h2
    · exact lt (outer_unique h1 h2)
    · exact hL' (fiveGoal_level ho h1 oqf (fun h => lt (by rw [h2, h])) (fun j => by rw [hl]; exact ht j) (by rw [← h2, hl]))
    · exact hL' (fiveGoal_level ho h2 oqf (fun h => lt (by rw [h1, h])) ht (by rw [← h1, hl]))
    · exact lt (h1.trans h2.symm)

/-- **One round** (`SixGoalTurnsPhase.next` without its hypothesis on the top robot). -/
theorem sixGoalTops_next {j : ℕ} (n6 : n ≤ 6) (P : SixGoalTurnsPhase m p z j) (j2 : j ≤ 2) (V : SixGoalTurnsRound χ col τ s p q) (hL' : ¬ Level q) :
    ∃ j', j ≤ j' ∧ j' ≤ 2 ∧ SixGoalTurnsPhase m q z j' ∧ ((∃ o : ℝ, (o = 1 ∨ o = -1) ∧ FiveLosses.DepartsAt o p q) → j + 1 ≤ j') := by
  by_cases lone : ∀ o : ℝ, (o = 1 ∨ o = -1) → FiveLosses.DepartsAt o p q → q z ≠ p z → ∀ l, l ≠ z → q l 1 < q z 1
  · exact P.next n6 j2 V hL' lone
  push Not at lone
  obtain ⟨o, ho, hd, hz, l, lz, hl⟩ := lone
  obtain ⟨j1, e, b, i, H⟩ : j ≤ 1 ∧ ∃ e b i, SixGoalSteepIn m o p e z b i := by
    interval_cases j
    · exact ⟨by omega, (P.2 o ho).departs P.1 V ho hd⟩
    · obtain ⟨B, o', ho', S, O⟩ := P
      have : o = o' ∨ o = -o' := by rcases ho with rfl | rfl <;> rcases ho' with rfl | rfl <;> simp
      rcases this with rfl | rfl
      · exact absurd hd (S.stays V ho)
      · exact ⟨le_rfl, O.departs B V ho hd⟩
    · exact absurd hd (sixGoalTurns_last P V ho)
  rcases sixGoalTops_lone H V hL' ho hd hz with h | h
  · exact absurd (h l lz) (not_lt.2 hl)
  · exact ⟨2, by omega, le_rfl, Or.inl h, fun _ => by omega⟩

end Round

/-! ## Runs -/

section Runs

variable {n m r T N j : ℕ} {p : Config n} {col : Fin n → Fin m} {e f z : Fin n} {o : ℝ} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {t : ℕ → ℕ}

theorem sixGoalTops_round (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r)) (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k)) {k : ℕ} (h1 : r ≤ k) (h2 : k < T) :
    ∃ s, SixGoalTurnsRound χ col (σ k) s (c k) (c (k + 1)) := by
  obtain ⟨s, hs, es⟩ := hr.step k
  exact ⟨s, hχ, hr.inj k, hr.inj (k + 1), run_broad hχ hr hb k h1, hs, hL k h1 h2, es⟩

theorem sixGoalTops_departure {p q : Config n} : Departure p q ↔ ∃ o : ℝ, (o = 1 ∨ o = -1) ∧ FiveLosses.DepartsAt o p q :=
  ⟨fun ⟨o, e, h1, h2, h3⟩ => ⟨o, h1, e, h2, h3⟩, fun ⟨o, h1, e, h2, h3⟩ => ⟨o, e, h1, h2, h3⟩⟩

theorem sixGoalTops_more {k : ℕ} (hk : r ≤ k) :
    (departures c r (k + 1)).card ≤ (departures c r k).card + 1 ∧ (¬ Departure (c k) (c (k + 1)) → (departures c r (k + 1)).card = (departures c r k).card) := by
  unfold departures
  rw [← Finset.insert_Ico_right_eq_Ico_add_one hk, Finset.filter_insert]
  split_ifs with h
  · exact ⟨Finset.card_insert_le _ _, fun h' => absurd h h'⟩
  · exact ⟨Nat.le_succ _, fun _ => rfl⟩

/-- **The phases of a run before level ends**: every departure takes it to a later one of three phases. -/
theorem sixGoalTops_phase (n6 : n ≤ 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r)) (P : SixGoalTurnsPhase m (c r) z j) (j2 : j ≤ 2)
    (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k)) {k : ℕ} (h1 : r ≤ k) (h2 : k < T) : ∃ j', j' ≤ 2 ∧ (departures c r k).card + j ≤ j' ∧ SixGoalTurnsPhase m (c k) z j' := by
  induction k, h1 using Nat.le_induction with
  | base => exact ⟨j, j2, by simp [departures], P⟩
  | succ k h1 ih =>
    obtain ⟨i, i2, hi, P⟩ := ih (by omega)
    obtain ⟨s, V⟩ := sixGoalTops_round hχ hr hb hL h1 (by omega)
    obtain ⟨i', a1, a2, P', a3⟩ := sixGoalTops_next n6 P i2 V (hL (k + 1) (by omega) h2)
    refine ⟨i', a2, ?_, P'⟩
    by_cases hd : Departure (c k) (c (k + 1))
    · have := (sixGoalTops_more (c := c) h1).1
      have := a3 (sixGoalTops_departure.1 hd)
      omega
    · rw [(sixGoalTops_more (c := c) h1).2 hd]; omega

/-- **From phase `j` on at most `2 - j` rounds have a departure before level ends.** -/
theorem sixGoalTops_count (n6 : n ≤ 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r)) (P : SixGoalTurnsPhase m (c r) z j) (j2 : j ≤ 2)
    (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k)) : (departures c r T).card + j ≤ 2 := by
  rcases Nat.lt_or_ge r T with rT | rT
  swap
  · unfold departures
    rw [Finset.Ico_eq_empty_of_le rT]; simpa using j2
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
  obtain ⟨i, i2, hi, P⟩ := sixGoalTops_phase n6 hχ hr hb P j2 hL (k := k) (by omega) (by omega)
  have h1 := sixGoalTops_more (c := c) (show r ≤ k by omega)
  by_cases h2 : i = 2
  · subst h2
    obtain ⟨s, V⟩ := sixGoalTops_round hχ hr hb hL (k := k) (by omega) (by omega)
    rw [h1.2 fun hd => by
      obtain ⟨o, ho, hd⟩ := sixGoalTops_departure.1 hd
      exact sixGoalTurns_last P V ho hd]
    exact hi
  · have := h1.1
    omega

theorem sixGoalTops_broad (B : SixGoalTurnsBase p z) : Broad p := by
  obtain ⟨a, ha⟩ := B.some 1 (Or.inl rfl)
  exact ⟨z, a, by linarith⟩

theorem sixGoalTops_first (B : SixGoalTurnsBase p z) (first : ∀ l, l ≠ z → p l 1 < p z 1) : SixGoalTurnsPhase m p z 0 :=
  ⟨B, fun _ _ => Or.inl fun l hl => first l fun h => by rw [h] at hl; exact lt_irrefl _ hl⟩

/-- **At most two departures before level ends, whoever is on top later**, for at most six robots: in round `r` the robot `z` is the lone top robot, nobody else is in its column, and there are one, two or three robots
on each side.  This is `sixGoalTurns_two` without its hypothesis `lone`. -/
theorem sixGoalTops_two (n6 : n ≤ 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (B : SixGoalTurnsBase (c r) z) (first : ∀ l, l ≠ z → c r l 1 < c r z 1)
    (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k)) : (departures c r T).card ≤ 2 :=
  sixGoalTops_count n6 hχ hr (sixGoalTops_broad B) (sixGoalTops_first B first) (by omega) hL

/-- **The top robot changes at most once before level ends, and then to an end**: in every round `z` is a highest robot, or one end is alone on top from this round on. -/
theorem sixGoalTops_top (n6 : n ≤ 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (B : SixGoalTurnsBase (c r) z) (first : ∀ l, l ≠ z → c r l 1 < c r z 1)
    (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k)) {k : ℕ} (h1 : r ≤ k) (h2 : k < T) :
    (∀ l, c k l 1 ≤ c k z 1) ∨ ∃ f, ∀ k', k ≤ k' → k' < T → SixGoalPassingAlone (c k') f := by
  have hb := sixGoalTops_broad B
  obtain ⟨j, j2, -, P⟩ := sixGoalTops_phase n6 hχ hr hb (sixGoalTops_first B first) (by omega) hL h1 h2
  have : (∀ l, c k l 1 ≤ c k z 1) ∨ ∃ f, SixGoalPassingAlone (c k) f := by
    interval_cases j
    · exact Or.inl P.1.top
    · exact Or.inl P.1.top
    · rcases P with P | P
      · exact Or.inr P
      · exact Or.inl P.1.top
  refine this.imp id fun ⟨f, A⟩ => ⟨f, fun k' h3 => ?_⟩
  induction k', h3 using Nat.le_induction with
  | base => exact fun _ => A
  | succ k' h3 ih =>
    intro h4
    obtain ⟨s, V⟩ := sixGoalTops_round hχ hr hb hL (h1.trans h3) (by omega)
    have h5 := hL (k' + 1) (by omega) h4
    rw [V.eq] at h5 ⊢
    exact (ih (by omega)).next V.ch V.hp V.hb V.hs V.hL h5

/-- The same bound for the count of `SixGoalFewRoundsLevels`: departures at at most two top levels. -/
theorem sixGoalTops_levels (n6 : n ≤ 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (B : SixGoalTurnsBase (c r) z) (first : ∀ l, l ≠ z → c r l 1 < c r z 1)
    (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k)) : ((departures c r T).image fun k => sixGoalFewRoundsTop (c k)).card ≤ 2 :=
  Finset.card_image_le.trans (sixGoalTops_two n6 hχ hr B first hL)

/-- **Level ends in fewer than `6 (2 n + 3)` epochs** from such a round, for at most six robots (90 epochs for six). -/
theorem sixGoalTops_epochs (n6 : n ≤ 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hE : Epochs σ N t r) (B : SixGoalTurnsBase (c (t 0)) z) (first : ∀ l, l ≠ z → c (t 0) l 1 < c (t 0) z 1)
    (hL : ∀ k, t 0 ≤ k → k < t N → ¬ Level (c k)) : N < 6 * (2 * n + 3) := by
  have := sixGoalFewRounds_count n6 hχ hr z hE hL (sixGoalTops_levels n6 hχ hr B first hL)
  omega

/-- For at most six robots: a lone top robot with nobody in its column and at least two robots on each side is such a start. -/
theorem sixGoalTops_base (n6 : n ≤ 6) (first : ∀ l, l ≠ z → p l 1 < p z 1) (hc : ∀ l, l ≠ z → p l 0 ≠ p z 0)
    (two : ∀ o : ℝ, (o = 1 ∨ o = -1) → ∃ a b, a ≠ b ∧ o * p z 0 < o * p a 0 ∧ o * p z 0 < o * p b 0) : SixGoalTurnsBase p z := by
  refine ⟨fun l => ?_, hc, fun o ho => ?_, fun o ho => ?_⟩
  · by_cases h : l = z
    · rw [h]
    · exact (first l h).le
  · obtain ⟨a, -, -, h, -⟩ := two o ho
    exact ⟨a, h⟩
  obtain ⟨a, b, ab, ha, hb⟩ := two (-o) (fiveInside_neg ho)
  set S := Finset.univ.filter fun l => o * p z 0 < o * p l 0 with hS
  have hmem : ∀ l, l ∈ S ↔ o * p z 0 < o * p l 0 := fun l => by simp [hS]
  have h3 : S.card ≤ 3 := by
    have az : a ≠ z := fun h => by rw [h] at ha; exact lt_irrefl _ ha
    have bz : b ≠ z := fun h => by rw [h] at hb; exact lt_irrefl _ hb
    have hd : Disjoint S {a, b, z} := Finset.disjoint_left.2 fun l h1 h2 => by
      have h1 := (hmem l).1 h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl | rfl <;> linarith
    have h1 := Finset.card_le_univ (S ∪ {a, b, z})
    rw [Finset.card_union_of_disjoint hd, Finset.card_eq_three.2 ⟨a, b, z, ab, az, bz, rfl⟩, Fintype.card_fin] at h1
    omega
  have key : ∃ b e i, ∀ l ∈ S, l = b ∨ l = e ∨ l = i := by
    interval_cases h : S.card
    · exact ⟨z, z, z, fun l hl => by rw [Finset.card_eq_zero.1 h] at hl; simp at hl⟩
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h
      exact ⟨x, x, x, fun l hl => by rw [hx] at hl; simpa using hl⟩
    · obtain ⟨x, y, -, hx⟩ := Finset.card_eq_two.1 h
      exact ⟨x, y, y, fun l hl => by rw [hx] at hl; simpa using hl⟩
    · obtain ⟨x, y, w, -, -, -, hx⟩ := Finset.card_eq_three.1 h
      exact ⟨x, y, w, fun l hl => by rw [hx] at hl; simpa using hl⟩
  obtain ⟨x, y, w, hx⟩ := key
  exact ⟨x, y, w, fun l hl => hx l ((hmem l).2 hl)⟩

/-- **(2), one case: two top robots, one of them an end.**  `z` is between the ends, `e` is the end of the side `o` and on the level of `z`, all others are lower, nobody else is in the column of `z`, there are one to three robots
on each side, and those of the side `o` are in the closed disc over `z` and `e`.  Then at most two rounds have a departure before level ends. -/
theorem sixGoalTops_pair (n6 : n ≤ 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (B : SixGoalTurnsBase (c r) z) (ho : o = 1 ∨ o = -1) (he : Outer o (c r) e) (le : c r e 1 = c r z 1)
    (low : ∀ l, l ≠ z → l ≠ e → c r l 1 < c r z 1)
    (disc : ∀ l, o * c r z 0 < o * c r l 0 → (c r z 1 - c r l 1) ^ 2 ≤ (o * c r l 0 - o * c r z 0) * (o * c r e 0 - o * c r l 0)) (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k)) :
    (departures c r T).card ≤ 2 := by
  obtain ⟨a, ha⟩ := B.some o ho
  have xe := ha.trans_le (he.le a)
  obtain ⟨a', ha'⟩ := B.some (-o) (fiveInside_neg ho)
  obtain ⟨b, i, T'⟩ : ∃ b i, ∀ l, o * c r z 0 < o * c r l 0 → l = b ∨ l = e ∨ l = i := by
    obtain ⟨b, e', i, T⟩ := B.three o ho
    rcases T e xe with h | h | h
    · exact ⟨e', i, fun l hl => by rcases T l hl with h' | h' | h' <;> simp [h', h]⟩
    · exact ⟨b, i, fun l hl => by rcases T l hl with h' | h' | h' <;> simp [h', h]⟩
    · exact ⟨b, e', fun l hl => by rcases T l hl with h' | h' | h' <;> simp [h', h]⟩
  refine sixGoalTops_count n6 hχ hr (sixGoalTops_broad B) (z := z) (j := 0) ⟨B, sixGoalTurns_both ho (Or.inr ⟨e, b, i, he, xe, le, low, B.hc, ⟨a', by linarith⟩, T', fun _ l _ _ hl _ _ => disc l hl⟩) (Or.inl fun l hl => ?_)⟩ (by omega) hL
  exact low l (fun h => by rw [h] at hl; exact lt_irrefl _ hl) fun h => by rw [h] at hl; linarith

end Runs

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalTops
