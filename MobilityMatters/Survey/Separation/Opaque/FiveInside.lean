module

public import MobilityMatters.Survey.Separation.Opaque.FiveBills

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: an end goes inside, and the next pair of ends

Hub task #7215 (continues #7204, gaps 3 and 4), on **our revised program** (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the algorithm as
printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the widenings and the ends that go inside belong to Lemma 3, pp. 18-19).
**PARTIAL: (1) is proved.  (2) is proved for one end that goes inside, until the next pair or until an end of the same side goes inside again.  (3), how often
an end can go inside, is neither proved nor refuted, and `Leaves5` stays OPEN; `Widenings5` is FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`), since one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.**  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not
results.  `Pair o p e f` says: `e`, `f` are the two ends, level, and all other robots are strictly lower; `e` is the end of the side `o`.

| source | Lean name | status |
|---|---|---|
| a robot that is no end and has a robot above it stays, or ends strictly below some robot | `fiveInside_go`, `fiveInside_rule`, `fiveInside_step` | PROVED, hypotheses: `Chooser χ` (not in `fiveInside_go`), distinct robots, signs `1` or `-1` |
| the same below level ends | `fiveInside_low` | PROVED, hypotheses: `Chooser χ`, distinct robots, signs, `Pair` |
| **(1): `Pair` persists while no end goes inside** | `fiveInside_pair`, `fiveInside_persist` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair` in the first round, no end goes inside in these rounds |
| the count of `FiveBills` over all series with `Pair` in the first round only | `fiveInside_series`, `fiveInside_settled` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair` at `t`, no end goes inside from `t` to `T`; at `t` `FiveBillsState` with `A, B ≥ 0`, `δ ≥ 1 / 2`, or all robots in the disc |
| one robot alone on top, and the state seen from it | `FiveInsideState`, `FiveInsideHigh` | DEFINED |
| the cost of one move in this state | `fiveInside_move`, `fiveInside_land` | PROVED, hypotheses: `Chooser χ`, distinct robots and signs, or `Run`; `f` is an end and nobody is higher; the mover is no end and lower than `f`; `FiveInsideState` with `W, B ≥ 0` |
| where an end goes inside | `fiveInside_leave`, `fiveInside_lands` | PROVED, hypotheses: distinct robots, signs, `Pair`, the end goes inwards |
| an end that comes to the level of the robot on top | `fiveInside_climb`, `fiveInside_reach` | PROVED, hypotheses: distinct robots, signs, not all in one column; all but `f` are lower than `f`; the end is active and ends on the level of `f` |
| both ends go inside in one round | `fiveInside_both` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair`: all robots are then below the old level, nothing more |
| **(2), the round in which `e` goes inside** | `fiveInside_enter` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair`, `e` goes inside, `f` does not, `FiveBillsState` with `B ≥ 0`, `δ ≥ 1 / 2` |
| (2), a round after it | `fiveInside_round` | PROVED, hypotheses: `Chooser χ`, `Run`, `FiveInsideHigh` with `B, δ ≥ 0`, the end of the side `o` does not go inside |
| **(2): the ends afterwards, and the state of the next pair** | `fiveInside_next` | PROVED, hypotheses: those of `fiveInside_enter`; no end of the side `o` goes inside in the rounds after `r` and before `T` |
| (3): how often an end goes inside | `FiveWidenings.Leaves5` | OPEN, not used |
| the bound on the moves of the ends (Lemma 3, pp. 18-19, for our `step5`) | `RevisedFive.Widenings5` | FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.  Not used |
| the all-choices six-robot bound on our `step5`: `Goal3` within `K` epochs from every start (Lemma 3, pp. 18-19; Theorem 1, p. 23) | `∀ χ, Chooser χ → FiveCircleFlagGoal χ 6 K` (for every `K`) | FALSE as a statement for every choice and every `K` (`SixGoalEndsThree.sixGoalEndsThree_goal`, PROVED, no hypothesis): one `χ` with `Chooser χ` has `¬ FiveCircleFlagGoal χ 6 K` for every `K`; it does not refute other individual choices.  Not used |
| the flag back on the semicircle | `FiveWidenings.FlagBack5` | FALSE (`FiveFlagFive.fiveFlagFive_not`, PROVED, no hypothesis; hub task #7346: five robots, two colours), not used |
| the other open statements | `Wides5`, `Quiet5`, `Lifts5`, `Relays5`, `Answers5` | OPEN, not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## (1)

`FiveBills.fiveBills_low` says only that nobody comes above the level of the ends.  The rule never lands on it: the short moves down end below their start; a move onto
a circle, a shift or a dive ends below the ends in sight, since `Good5` and `Good` forbid the level of a robot in sight; and a long move ends on a place of the
open semicircle.  So there is no run in which a robot lands on the level of the ends, and `Pair` is needed in the first round only.

## (2)

Let `e` go inside in round `r`, and `f` not; let `W` be the distance of the ends at `r`.
* `e` lands on the semicircle over `e`, `f`, in its own half.  So some robot is at least `W / 2` from the column of `f` afterwards, `f` is alone on the
  highest level, and it stays the end of its side.
* While `f` is alone on top, the end of the side `o`, whoever it is, only goes out and up, as long as it does not go inside.  When it comes to the level of `f`, it has seen
  `f`, and its distance to the column of `f` becomes at least three times as large.  It is the partner `e'` in the next pair; it may be `e` or another robot.  **The
  next pair is at least `3 / 2` times as far apart as the last one.**
* The state: with `D` the depth below `f` and `Y` the distance to the column of `f`, all robots keep `D ≤ δ W` and `D ^ 2 ≤ B ^ 2 W Y`.  A round costs `2` in `B` and `1 / 2` in `δ` if a robot
  that is no end moves in it, and nothing otherwise.  With `N` such rounds (`fiveInsideMoves`), `d = δ + N / 2` and `b = max B 1 + 2 N`, the next pair starts with
  `FiveBillsState` for `sqrt (1 + 4 d ^ 2 / 3)`, `b + 1` and `max (2 d / 3) (1 / 2)`.

`fiveInside_next` does not say that the next pair comes: its first case is that `f` is alone on top until `T`.  And `N` is not bounded here.

## What is left, as a flat list

1. A bound on `N`, the rounds in which robots that are no ends move while one robot is alone on top.
2. A number of epochs after which the next pair is there.
3. The end of the side `o` goes inside again while `f` is alone on top, over a pair that is not that of the ends: `fiveInside_next` stops there.
4. Both ends go inside in one round: only `fiveInside_both`.
5. (3) of the task, `Leaves5`.  The factor `3 / 2` alone bounds nothing, since the distances have no upper bound.
6. A start with more than two robots on the highest level, where `Pair` fails.
7. As before: the landings outside.  (`Widenings5` itself is FALSE for every `k`, `SixGoalEndsThree.sixGoalEndsThree_widenings`, hub task #7859; there is no way from rounds to its epochs to find.)

No search was run for this task, and no example run in which an end goes inside is given here.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveInside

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
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveSeries (series_bd)
open MobilityMatters.Survey.Separation.Opaque.FiveFar
open MobilityMatters.Survey.Separation.Opaque.FiveBills

noncomputable section

open Classical

/-! ## (1) Nobody comes up to the level of the ends -/

section Rule

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {i j a b : Fin n} {χ : Choice}

/-- A long move of the stages 3 to 5 ends strictly below the ends in sight, or the robot stays (`FiveBills.fiveBills_go` with the height). -/
theorem fiveInside_go (hq : Function.Injective q) (hm : 0 < m) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b)
    (hlt : q i 1 < q a 1) (hC : OnCirc (q a) (q b) (q i)) (hall : AllCirc (q a) (q b) ((globalView col q i).image Prod.fst))
    {u : ℝ × ℝ} (h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i)))
      (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) = .go u) :
    perform3 (viewAt (q a) (q b) (q i) (globalView col q i)) (q a) (q b) (q i) ((globalView col q i).image Prod.fst) (.go u) = q i ∨
      perform3 (viewAt (q a) (q b) (q i) (globalView col q i)) (q a) (q b) (q i)
        ((globalView col q i).image Prod.fst) (.go u) 1 < q a 1 := by
  obtain ⟨ca, cb⟩ := circ_ends (q := q) hl
  have hi : i ∈ Bod q a b := mem_bod.2 ⟨ia, ib, hC⟩
  have si : ∀ j, j ≠ i → SeesOpaque q i j → OnCirc (q a) (q b) (q j) := fun j h1 h2 => by
    rcases hall _ (mem_vis.2 ⟨j, h1, h2, rfl⟩) with h | h | h
    · rw [h]; exact ca
    · rw [h]; exact cb
    · exact h.1
  have hlow : ∀ j ∈ Bod q a b, q j 1 < q a 1 := fun j hj => by
    by_cases e : j = i
    · rw [e]; exact hlt
    obtain ⟨j1, j2, j3⟩ := mem_bod.1 hj
    rcases hall _ (mem_vis.2 ⟨j, e, long_sees_circ hq hC si j3 e, rfl⟩) with h | h | h
    · exact absurd (hq h) j1
    · exact absurd (hq h) j2
    · exact h.2
  have hN : (cv q col a b i).n = (Num q m a b).n := (chart_n hm).trans (view_num hm hq hl hab hC si)
  have H := reads_cv (col := col) hm hq hl hab hi si hlow
  have hN0 : ∀ j ∈ Bod q a b, (cp (Num q m a b) (q a) (q b) (q j)).2 < 0 :=
    fun j hj => (cp_low hm hab (mem_bod.1 hj).2.2 (hlow j hj)).2
  have hB := bod_lt (q := q) hm (hN.trans (num_n hm))
  rcases H.act_prot hm hN0 hB h with h | ⟨hT, -, -⟩
  · left
    replace h : u = cp (Num q m a b) (q a) (q b) (q i) := h
    rw [← cp_num (view_num (col := col) hm hq hl hab hC si)] at h
    have hR := (radius_pos' hab).ne'
    have h3 : bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u = Program.unit (q a) (q b) (q i) := by
      rw [h]; exact bend_back hm _
    show Program.perform (q a) (q b) (q i) ((globalView col q i).image Prod.fst)
      (.go (bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u)) = q i
    rw [h3]
    refine P_ext ?_ ?_
    · simp only [Program.perform, Program.unit]; simp; field_simp; ring
    · simp only [Program.perform, Program.unit]; simp; field_simp; ring
  · right
    exact (go_spec hm _ hab hT).2.1

/-- **A robot that is no end and has a robot above it**, in its frame, for every choice: it stays; or it has a robot strictly on each side, and it
ends strictly below the level of some robot. -/
theorem fiveInside_rule (hq : Function.Injective q) (hm : 0 < m) (hχ : Chooser χ)
    (hT : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨ RightTerm (q i) ((globalView col q i).image Prod.fst)))
    (hU : ∃ r, q i 1 < q r 1) :
    rule5By χ (q i) (globalView col q i) = q i ∨ (∃ r, q r 0 < q i 0) ∧ (∃ r, q i 0 < q r 0) ∧
      ∃ r, rule5By χ (q i) (globalView col q i) 1 < q r 1 := by
  have hown := own_not (col := col) (i := i) hq
  obtain ⟨z, hz, hz1⟩ : ∃ y ∈ (globalView col q i).image Prod.fst, q i 1 < y 1 := by
    obtain ⟨r, hr⟩ := hU
    obtain ⟨y, hy, t, t0, -, -, e0⟩ := ray_vis (col := col) hq (fun e : r = i => lt_irrefl _ (e ▸ hr))
    exact ⟨y, hy, by have := mul_pos t0 (sub_pos.2 hr); linarith⟩
  unfold rule5By
  rw [ite_eq_right hT]
  obtain ⟨hL, hR⟩ := not_or.1 hT
  unfold LeftTerm at hL
  unfold RightTerm at hR
  push Not at hL hR
  obtain ⟨y, hy, y0, y1⟩ := hL
  obtain ⟨y', hy', y0', y1'⟩ := hR
  obtain ⟨haS, haL⟩ := left_mem ⟨y, hy⟩
  obtain ⟨hbS, hbL⟩ := right_mem ⟨y, hy⟩
  have hal := fun y hy => left_low (S := (globalView col q i).image Prod.fst) (y := y) hy
  have hbl := fun y hy => right_low (S := (globalView col q i).image Prod.fst) (y := y) hy
  obtain ⟨a, -, -, ha⟩ := mem_vis.1 haS
  obtain ⟨b, -, -, hb⟩ := mem_vis.1 hbS
  rw [← ha] at haS haL hal ⊢
  rw [← hb] at hbS hbL hbl ⊢
  have ia : i ≠ a := fun e => hown (by rw [e] at haS ⊢; exact haS)
  have ib : i ≠ b := fun e => hown (by rw [e] at hbS ⊢; exact hbS)
  have ha0 : q a 0 ≤ q i 0 := (haL y hy).trans y0
  have hb0 : q i 0 ≤ q b 0 := y0'.trans (hbL y' hy')
  unfold midRule5By
  by_cases c1 : ¬ (q a 1 = q b 1 ∧ q a 0 < q b 0)
  · rw [ite_eq_left c1]
    exact Or.inl (ite_eq_right fun h => by have := h.2 z hz; linarith)
  rw [ite_eq_right c1]
  obtain ⟨hl, hab⟩ := not_not.1 c1
  by_cases c0 : q a 1 < q i 1
  · rw [ite_eq_right c0.ne', ite_eq_left (Or.inl c0)]; exact Or.inl rfl
  have xa : q a 0 < q i 0 := lt_of_le_of_ne ha0 fun h => c0 (by
    have h1 : y 0 = q i 0 := le_antisymm y0 (by rw [← h]; exact haL y hy)
    exact (hal y hy (h1.trans h.symm)).trans_lt (y1 h1))
  have xb : q i 0 < q b 0 := lt_of_le_of_ne hb0 fun h => c0 (by
    have h1 : y' 0 = q i 0 := le_antisymm (by rw [h]; exact hbL y' hy') y0'
    rw [hl]; exact (hbl y' hy' (h1.trans h)).trans_lt (y1' h1))
  refine Or.imp id (fun h => ⟨⟨a, xa⟩, ⟨b, xb⟩, h⟩) ?_
  have hc : ∃ y ∈ (globalView col q i).image Prod.fst, y 0 ≠ q i 0 := ⟨_, haS, xa.ne⟩
  have sink := (sink_low (a := q a) (b := q b) hχ hc hown).1
  by_cases c3 : q i 1 = q a 1
  · rw [ite_eq_left c3]; exact Or.inr ⟨i, sink⟩
  rw [ite_eq_right c3]
  by_cases c4 : q a 1 < q i 1 ∨ ∃ y, Above (q a) (q b) ((globalView col q i).image Prod.fst) y
  · rw [ite_eq_left c4]; exact Or.inl rfl
  rw [ite_eq_right c4]
  obtain ⟨c4, c6⟩ := not_or.1 c4
  have c6 := not_exists.1 c6
  have hlt : q i 1 < q a 1 := lt_of_le_of_ne (not_lt.1 c4) c3
  by_cases c5 : OnCirc (q a) (q b) (q i)
  swap
  · rw [ite_eq_right c5]
    unfold looseRule5By
    split_ifs with d1 d2 d3
    · exact Or.inl rfl
    · exact Or.inr ⟨i, sink⟩
    · exact Or.inr ⟨i, (down_low hχ hc hab d1 c5 hlt).2⟩
    · exact Or.inl rfl
  rw [ite_eq_left c5]
  have hS : slide5By χ (q a) (q b) (q i) ((globalView col q i).image Prod.fst) 1 < q a 1 :=
    lt_of_le_of_ne (lower_le _ _ _) ((slide5_good5 hχ hab haS hbS hown c5 hlt).2.1 _ haS).symm
  unfold circleRule5By
  split_ifs with d1 d2 d3 d4
  · cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i)))
        (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
    | stay => exact Or.inl rfl
    | project =>
      exact Or.inr ⟨a, lt_of_le_of_ne (lower_le _ _ _) ((slide_good hab haS hbS hown c5 hlt).2.1 _ haS).symm⟩
    | jump r =>
      exact Or.inr ⟨a, lt_of_le_of_ne (lower_le _ _ _) ((dive_short hm hab (globalView col q i) haS hbS c6 c5 hlt h).1.2.1 _ haS).symm⟩
    | go u =>
      exact (fiveInside_go hq hm hl hab ia ib hlt c5 (long_circ (globalView col q i) hab c6 d1 h) h).imp id fun h => ⟨a, h⟩
  · exact Or.inr ⟨a, hS⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨a, hS⟩
  · exact Or.inl rfl

/-- **The same for a round**, for every choice and every sign of the frame. -/
theorem fiveInside_step (hχ : Chooser χ) (hp : Function.Injective p) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (n1 : ¬ Outer 1 p j) (n2 : ¬ Outer (-1) p j) (hU : ∃ r, p j 1 < p r 1) :
    step5 χ n m col τ s p j = p j ∨ (∃ r, p r 0 < p j 0) ∧ (∃ r, p j 0 < p r 0) ∧ ∃ r, step5 χ n m col τ s p j 1 < p r 1 := by
  by_cases hσ : j ∈ τ
  swap
  · exact Or.inl (ite_eq_right hσ)
  have hq := fl_inj (hs j) hp
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 (hs j)]; exact ite_eq_left hσ
  have back : ∀ {o}, Outer o (fl (s j) p) j → Outer (o * s j) p j := fun {o} h => by
    have := outer_fl (hs j) h
    have e : fl (s j) (fl (s j) p) = p := by funext k; exact Program.flip_flip (hs j) _
    rwa [e] at this
  have hT : ¬ (LeftTerm (fl (s j) p j) ((globalView col (fl (s j) p) j).image Prod.fst) ∨
      RightTerm (fl (s j) p j) ((globalView col (fl (s j) p) j).image Prod.fst)) := by
    rw [(term_iff hq).1, (term_iff hq).2]
    rintro (h | h) <;> have := back h <;> rcases hs j with e | e <;> rw [e] at this
    · exact n2 (by simpa using this)
    · exact n1 (by simpa using this)
    · exact n1 (by simpa using this)
    · exact n2 (by simpa using this)
  have K := fiveInside_rule hq (Fin.pos (col j)) hχ hT (by
    obtain ⟨r, hr⟩ := hU; exact ⟨r, by simp only [flip_one']; exact hr⟩)
  rcases K with K | ⟨⟨u, hu⟩, ⟨v, hv⟩, r, hr⟩
  · left; rw [e1, K]; exact Program.flip_flip (hs j) _
  · right
    simp only [flip_zero'] at hu hv
    rw [e1, flip_one']
    simp only [flip_one'] at hr
    rcases hs j with h | h <;> rw [h] at hu hv
    · exact ⟨⟨u, by linarith⟩, ⟨v, by linarith⟩, r, hr⟩
    · exact ⟨⟨v, by linarith⟩, ⟨u, by linarith⟩, r, hr⟩

end Rule

section Persist

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {e f j : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)}
  {c : ℕ → Config n} {r t T : ℕ}

theorem fiveInside_neg (ho : o = 1 ∨ o = -1) : -o = 1 ∨ -o = -1 := by rcases ho with rfl | rfl <;> norm_num

/-- **No robot below comes up to the level of the ends** (`FiveBills.fiveBills_low`, strictly), for every choice. -/
theorem fiveInside_low (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f) : step5 χ n m col τ s p j 1 < p e 1 := by
  obtain ⟨n1, n2⟩ := mid_not_outer H je jf
  rcases fiveInside_step (m := m) (col := col) hχ hp (τ := τ) hs n1 n2 ⟨e, H.low j je jf⟩ with h | ⟨-, -, a, h⟩
  · rw [h]; exact H.low j je jf
  · exact h.trans_le (series_bd H a).2.2

theorem fiveInside_broad (H : Pair o p e f) : Broad p := by
  have := H.lt
  rcases H.ho with ho | ho <;> rw [ho] at this
  · exact ⟨f, e, by linarith⟩
  · exact ⟨e, f, by linarith⟩

/-- If neither end goes inwards, the round is no `Departure`. -/
theorem fiveInside_stay (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hf : Outer (-o) p f) (h1 : o * p e 0 ≤ o * q e 0)
    (h2 : o * q f 0 ≤ o * p f 0) : ¬ Departure p q := by
  rintro ⟨o', e', ho', he', h⟩
  have h3 : o' = o ∨ o' = -o := by rcases ho with rfl | rfl <;> rcases ho' with rfl | rfl <;> norm_num
  rcases h3 with h3 | h3 <;> rw [h3] at he' h
  · rw [outer_unique he' he] at h; linarith
  · rw [outer_unique he' hf] at h; linarith

/-- **(1) `Pair` persists**, for every choice: if no end goes inside in a round, the same two robots are level ends after it, on the same level, and all
others are strictly lower. -/
theorem fiveInside_pair (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f)
    (he : o * c r e 0 ≤ o * c (r + 1) e 0) (hf : o * c (r + 1) f 0 ≤ o * c r f 0) :
    Pair o (c (r + 1)) e f ∧ c (r + 1) e 1 = c r e 1 := by
  have R := run_rounds hχ hr r
  have hb := fiveInside_broad H
  have hd := fiveInside_stay H.ho H.he H.hf he hf
  have le1 : c (r + 1) e 1 = c r e 1 := by
    rcases fiveBills_end hχ hr H he with h | ⟨h, -⟩
    · rw [h]
    · exact h
  have lf1 : c (r + 1) f 1 = c r f 1 := by
    rcases fiveBills_end hχ hr (Pair.swap H) (by linarith) with h | ⟨h, -⟩
    · rw [h]
    · exact h
  refine ⟨⟨H.ho, R.outer hb hd H.ho H.he, R.outer hb hd (fiveInside_neg H.ho) H.hf, by linarith [H.lt], by rw [lf1, le1, H.lev],
    fun j je jf => ?_⟩, le1⟩
  obtain ⟨s, hs, es⟩ := hr.step r
  rw [le1, es]
  exact fiveInside_low hχ (hr.inj r) H hs je jf

/-- **`Pair` holds from `t` to `T`** if it holds at `t` and no end goes inside until `T`. -/
theorem fiveInside_persist (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c t) e f)
    (he : ∀ r, t ≤ r → r < T → o * c r e 0 ≤ o * c (r + 1) e 0) (hf : ∀ r, t ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0) :
    ∀ r, t ≤ r → r ≤ T → Pair o (c r) e f ∧ c r e 1 = c t e 1 := by
  intro r h
  induction r, h using Nat.le_induction with
  | base => exact fun _ => ⟨H, rfl⟩
  | succ r h ih =>
    intro h'
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := fiveInside_pair hχ hr h1 (he r h (by omega)) (hf r h (by omega))
    exact ⟨h3, h4.trans h2⟩

/-- `FiveBills.fiveBills_series` with `Pair` in the first round only. -/
theorem fiveInside_series (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (htT : t ≤ T) (H : Pair o (c t) e f)
    (he : ∀ r, t ≤ r → r < T → o * c r e 0 ≤ o * c (r + 1) e 0) (hf : ∀ r, t ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0)
    {A B δ : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B) (δ0 : 1 / 2 ≤ δ) (h0 : FiveBillsState o (c t) e f A B δ) :
    ∃ A' B' δ', 0 ≤ A' ∧ 0 ≤ B' ∧ 1 / 2 ≤ δ' ∧ FiveBillsState o (c T) e f A' B' δ' ∧
      (fiveBillsWides c e f t T : ℝ) / 4 + (A' + B' + δ') ≤ A + B + δ + 17 / 2 * strays c e f t T :=
  fiveBills_series hχ hr htT (fun r a b => (fiveInside_persist hχ hr H he hf r a b).1) he hf A0 B0 δ0 h0

/-- `FiveBills.fiveBills_settled` with `Pair` in the first round only. -/
theorem fiveInside_settled (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (htT : t ≤ T) (H : Pair o (c t) e f)
    (he : ∀ r, t ≤ r → r < T → o * c r e 0 ≤ o * c (r + 1) e 0) (hf : ∀ r, t ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0)
    (h0 : ∀ j, j ≠ e → j ≠ f → Cap (c t e) (c t f) (c t j)) : fiveBillsWides c e f t T ≤ 2 + 34 * strays c e f t T :=
  fiveBills_settled hχ hr htT (fun r a b => (fiveInside_persist hχ hr H he hf r a b).1) he hf h0

end Persist

/-! ## (2) The state while one robot is alone on top -/

section Move

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o : ℝ} {e f j : Fin n} {χ : Choice}

/-- **The state, seen from `f` only**: no column is further than `W` from that of `f`, nobody is deeper below `f` than `δ W`, and the depth is at most `B` times
the root of `W` times the distance to the column of `f`. -/
def FiveInsideState (o : ℝ) (p : Config n) (f : Fin n) (W B δ : ℝ) : Prop :=
  ∀ j, p f 1 - p j 1 ≤ δ * W ∧ (p f 1 - p j 1) ^ 2 ≤ B ^ 2 * W * (o * p j 0 - o * p f 0) ∧ o * p j 0 - o * p f 0 ≤ W

/-- **`f` is the end of the side `-o` and alone on the highest level**, with the state of the others, and somebody is at least `W / 2` away from
its column. -/
structure FiveInsideHigh (o : ℝ) (p : Config n) (f : Fin n) (W B δ : ℝ) : Prop where
  ho : o = 1 ∨ o = -1
  out : Outer (-o) p f
  low : ∀ j, j ≠ f → p j 1 < p f 1
  pos : 0 < W
  state : FiveInsideState o p f W B δ
  reach : ∃ j, W ≤ 2 * (o * p j 0 - o * p f 0)

theorem fiveInside_sum {d u v w T B : ℝ} (T0 : 0 ≤ T) (B0 : 0 ≤ B) (d0 : 0 ≤ d) (h : d ≤ u + v + w) (hu : u ^ 2 ≤ B ^ 2 * T)
    (hv : v ^ 2 ≤ 3 / 2 * T) (hw : w ^ 2 ≤ T / 6) : d ^ 2 ≤ (B + 2) ^ 2 * T := by
  obtain ⟨S, hS⟩ : ∃ S, S = √T := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; exact Real.sqrt_nonneg _
  have e : T = S ^ 2 := by rw [hS]; exact (Real.sq_sqrt T0).symm
  rw [e] at hu hv hw ⊢
  have h1 : u ≤ B * S := (abs_le_of_sq_le_sq' (by rw [mul_pow]; exact hu) (by positivity)).2
  have h2 : v ≤ 5 / 4 * S := (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg S]) (by positivity)).2
  have h3 : w ≤ 1 / 2 * S := (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg S]) (by positivity)).2
  rw [← mul_pow]
  exact pow_le_pow_left₀ d0 (by nlinarith) 2

/-- The arithmetic of a short move, from the height `h` at the distance `Yj` to the height `y` at the distance `X`; `N` is the height of the ends in sight. -/
theorem fiveInside_short {L B W YN YF Yj X N h y : ℝ} (W0 : 0 ≤ W) (B0 : 0 ≤ B) (YN0 : 0 ≤ YN) (hN : YN < Yj) (hF : Yj < YF) (wF : YF ≤ W)
    (hy : y < L) (X1 : 2 / 3 * Yj ≤ X) (X2 : YN ≤ X) (d4 : h - y < (Yj - YN) / 3) (hg : (N - h) ^ 2 ≤ (Yj - YN) * (YF - Yj))
    (sN : (L - N) ^ 2 ≤ B ^ 2 * W * YN) : (L - y) ^ 2 ≤ (B + 2) ^ 2 * W * X := by
  have Yj0 : 0 < Yj := by linarith
  have g4 : (Yj - YN) * (YF - Yj) ≤ Yj * W := mul_le_mul (by linarith) (by linarith) (by linarith) Yj0.le
  have g6 : Yj * W ≤ 3 / 2 * (W * X) := by linarith [mul_le_mul_of_nonneg_right X1 W0]
  have g7 : (Yj - YN) ^ 2 ≤ Yj * W := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) Yj0.le
  have g5 : 0 ≤ W * X := mul_nonneg W0 (by linarith)
  rw [mul_assoc]
  exact fiveInside_sum (u := L - N) (v := N - h) (w := (Yj - YN) / 3) g5 B0 (by linarith) (by linarith)
    (sN.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left X2 W0) (sq_nonneg B)))
    (hg.trans (g4.trans g6)) (by rw [div_pow]; linarith)

/-- **One move of a robot that is no end**, below the end `f` of the highest level, for every choice, whatever it sees: it stays, or `B` grows by at most `2`
and `δ` by at most `1 / 2`.  Nobody comes into the column of `f`, or further than `W` from it, or up to its level. -/
theorem fiveInside_move (hχ : Chooser χ) (hp : Function.Injective p) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) {W B δ : ℝ} (W0 : 0 ≤ W) (B0 : 0 ≤ B) (ho : o = 1 ∨ o = -1) (hout : Outer (-o) p f)
    (htop : ∀ k, p k 1 ≤ p f 1) (hS : FiveInsideState o p f W B δ) (n1 : ¬ Outer 1 p j) (n2 : ¬ Outer (-1) p j) (hj : p j 1 < p f 1) :
    0 < o * step5 χ n m col τ s p j 0 - o * p f 0 ∧ o * step5 χ n m col τ s p j 0 - o * p f 0 ≤ W ∧ step5 χ n m col τ s p j 1 < p f 1 ∧
      (step5 χ n m col τ s p j = p j ∨ (p f 1 - step5 χ n m col τ s p j 1 ≤ (δ + 1 / 2) * W ∧
        (p f 1 - step5 χ n m col τ s p j 1) ^ 2 ≤ (B + 2) ^ 2 * W * (o * step5 χ n m col τ s p j 0 - o * p f 0))) := by
  have jf : j ≠ f := fun h => by rw [h] at hj; exact lt_irrefl _ hj
  have Yj0 : 0 < o * p j 0 - o * p f 0 := by
    rcases hout j jf with h | ⟨-, h⟩
    · linarith
    · linarith
  have st : ∀ x : P, x = p j → 0 < o * x 0 - o * p f 0 ∧ o * x 0 - o * p f 0 ≤ W ∧ x 1 < p f 1 := fun x h => by
    rw [h]; exact ⟨Yj0, (hS j).2.2, hj⟩
  rcases fiveInside_step (m := m) (col := col) hχ hp (τ := τ) hs n1 n2 ⟨f, hj⟩ with h | ⟨hL, hR, a0, ha0⟩
  · obtain ⟨h1, h2, h3⟩ := st _ h; exact ⟨h1, h2, h3, Or.inl h⟩
  have x1 := ha0.trans_le (htop a0)
  rcases fiveBills_dest (m := m) (col := col) hχ hp (τ := τ) hs hL hR ⟨f, hj⟩ with h | ⟨a, b, -, -, -, -, hl, xa, xb, K⟩
  · obtain ⟨h1, h2, h3⟩ := st _ h; exact ⟨h1, h2, h3, Or.inl h⟩
  clear ha0 st
  generalize step5 χ n m col τ s p j = x at x1 K ⊢
  -- the two ends in sight, the one nearer to `f` first
  obtain ⟨N, F, hN, hF, K⟩ : ∃ N F, o * p N 0 < o * p j 0 ∧ o * p j 0 < o * p F 0 ∧
      ((x 1 - p N 1) ^ 2 = (o * x 0 - o * p N 0) * (o * p F 0 - o * x 0) ∨
        ((p j 1 - p N 1) ^ 2 ≤ (o * p j 0 - o * p N 0) * (o * p F 0 - o * p j 0) ∧ FiveFarBrief p j x ∧
          ∀ r, p r 0 ≠ p j 0 → p j 1 - x 1 < |p r 0 - p j 0| / 3)) := by
    have hpos : 0 ≤ (p j 0 - p a 0) * (p b 0 - p j 0) := mul_nonneg (by linarith) (by linarith)
    rcases ho with rfl | rfl
    · refine ⟨a, b, by linarith, by linarith, ?_⟩
      cases K with
      | circ _ _ h => left; rw [h]; ring
      | inner _ _ h h1 h2 => right; exact ⟨by linarith, h1, h2⟩
      | level h h1 h2 => right; exact ⟨by rw [h, sub_self]; linarith, h1, h2⟩
    · refine ⟨b, a, by linarith, by linarith, ?_⟩
      rw [← hl]
      cases K with
      | circ _ _ h => left; rw [h]; ring
      | inner _ _ h h1 h2 => right; exact ⟨by linarith, h1, h2⟩
      | level h h1 h2 => right; exact ⟨by rw [h, sub_self]; linarith, h1, h2⟩
  have hNf := hout.le N
  obtain ⟨-, sN, -⟩ := hS N
  obtain ⟨-, -, wF⟩ := hS F
  obtain ⟨dj, -, wj⟩ := hS j
  have dN0 := htop N
  have dN1 := (hS N).1
  obtain ⟨L, hL'⟩ : ∃ L, L = p f 1 := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = o * p f 0 := ⟨_, rfl⟩
  obtain ⟨YN, eN⟩ : ∃ Y, Y = o * p N 0 - φ := ⟨_, rfl⟩
  obtain ⟨YF, eF⟩ : ∃ Y, Y = o * p F 0 - φ := ⟨_, rfl⟩
  obtain ⟨Yj, ej⟩ : ∃ Y, Y = o * p j 0 - φ := ⟨_, rfl⟩
  obtain ⟨X, eX⟩ : ∃ Y, Y = o * x 0 - φ := ⟨_, rfl⟩
  rw [← hL'] at sN dN0 dN1 dj x1 ⊢
  rw [← hφ] at sN wF wj ⊢
  rw [← hφ] at Yj0
  rw [← eN] at sN
  rw [← eF] at wF
  rw [← ej] at wj Yj0
  rw [← eX]
  have YN0 : 0 ≤ YN := by linarith
  have hN' : YN < Yj := by linarith
  have hF' : Yj < YF := by linarith
  rcases K with K | ⟨K1, K2, K3⟩
  · -- onto the circle over them
    have K : (x 1 - p N 1) ^ 2 = (YN - X) * (X - YF) := by rw [K, eN, eF, eX]; ring
    obtain ⟨g1, g2⟩ := arc_between K (by linarith)
    have X0 : 0 < X := by
      by_contra hno
      have h1 : X = 0 := by linarith
      have h2 : YN = 0 := by linarith
      rw [h1, h2, sub_self, zero_mul] at K
      rw [h2, mul_zero] at sN
      have h3 := pow_eq_zero_iff (two_ne_zero) |>.1 K
      have h4 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm sN (sq_nonneg _))
      linarith
    have hg : (p N 1 - x 1) ^ 2 = (X - YN) * (YF - X) := by rw [show (p N 1 - x 1) ^ 2 = (x 1 - p N 1) ^ 2 by ring, K]; ring
    have g3 : p N 1 - x 1 ≤ W / 2 := by
      refine (abs_le_of_sq_le_sq' ?_ (by linarith)).2
      have h5 : (YF - YN) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [sq_nonneg (X - YN - (YF - X))]
    have g4 : (X - YN) * (YF - X) ≤ X * W := mul_le_mul (by linarith) (by linarith) (by linarith) X0.le
    have g5 : 0 ≤ W * X := by positivity
    refine ⟨X0, by linarith, x1, Or.inr ⟨by linarith, ?_⟩⟩
    rw [mul_assoc]
    exact fiveInside_sum (u := L - p N 1) (v := p N 1 - x 1) (w := 0) g5 B0 (by linarith) (by linarith)
      (sN.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left g1 W0) (sq_nonneg B)))
      (by rw [hg]; linarith) (by linarith)
  · -- a short move
    have ab : ∀ y z : ℝ, |y - z| = |o * y - o * z| := fun y z => by
      rw [← mul_sub, abs_mul]; rcases ho with h | h <;> rw [h] <;> norm_num
    have ne : ∀ r, o * p r 0 ≠ o * p j 0 → p r 0 ≠ p j 0 := fun r h h' => h (by rw [h'])
    have b1 := K2 f (ne f (by linarith : o * p f 0 < o * p j 0).ne)
    have b2 := K2 N (ne N hN.ne)
    have b3 := K2 F (ne F hF.ne')
    have b4 := K3 N (ne N hN.ne)
    rw [ab, ab (p f 0), abs_of_neg (by linarith : o * p f 0 - o * p j 0 < 0)] at b1
    rw [ab, ab (p N 0), abs_of_neg (by linarith : o * p N 0 - o * p j 0 < 0)] at b2
    rw [ab, ab (p F 0), abs_of_pos (by linarith : 0 < o * p F 0 - o * p j 0)] at b3
    rw [ab, abs_of_neg (by linarith : o * p N 0 - o * p j 0 < 0)] at b4
    have c1 := (abs_lt.1 b1).1
    have c2 := (abs_lt.1 b2).1
    have c3 := (abs_lt.1 b3).2
    have X1 : 2 / 3 * Yj ≤ X := by linarith
    have X2 : YN ≤ X := by linarith
    have X3 : X ≤ W := by linarith
    have X0 : 0 < X := by linarith
    have d4 : p j 1 - x 1 < (Yj - YN) / 3 := by linarith
    have hg : (p N 1 - p j 1) ^ 2 ≤ (Yj - YN) * (YF - Yj) := by
      rw [show (p N 1 - p j 1) ^ 2 = (p j 1 - p N 1) ^ 2 by ring, eN, eF, ej]; linarith
    exact ⟨X0, X3, x1, Or.inr ⟨by linarith, fiveInside_short W0 B0 YN0 hN' hF' wF x1 X1 X2 d4 hg sN⟩⟩

end Move

/-! ### The ends -/

section Ends

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {e f : Fin n} {χ : Choice}

/-- What an active end does, in its frame. -/
theorem fiveInside_turn (hp : Function.Injective p) (hb : Broad p) (ho : o = 1 ∨ o = -1) (he : Outer o p e) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hσ : e ∈ τ) :
    ((o * s e = -1 ∧ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst)) ∨
      (o * s e = 1 ∧ RightTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst) ∧
        ¬ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst))) ∧
    step5 χ n m col τ s p e = Program.flip (s e) (endRule5 (fl (s e) p e) (globalView col (fl (s e) p) e)
      ((globalView col (fl (s e) p) e).image Prod.fst)) := by
  have hq := fl_inj (hs e) hp
  have hv : (o * s e = -1 ∧ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst)) ∨
      (o * s e = 1 ∧ RightTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst) ∧
        ¬ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst)) := by
    have h := outer_fl (hs e) he
    rcases (sg_mul (hs e) ho).1 with h1 | h1
    · rw [h1] at h
      refine Or.inr ⟨h1, (term_iff hq).2.2 h, fun h' => ?_⟩
      have h2 := (term_iff hq).1.1 h'
      obtain ⟨i, j, hij⟩ := hb
      have a1 := h.le i; have a2 := h.le j; have a3 := h2.le i; have a4 := h2.le j
      simp only [flip_zero'] at a1 a2 a3 a4
      rcases hs e with e' | e' <;> rw [e'] at a1 a2 a3 a4 <;> linarith
    · rw [h1] at h
      exact Or.inl ⟨h1, (term_iff hq).1.2 h⟩
  refine ⟨hv, ?_⟩
  have : step5 χ n m col τ s p e = Program.flip (s e) (rule5By χ (fl (s e) p e) (globalView col (fl (s e) p) e)) := by
    rw [← dest5 (hs e)]; exact ite_eq_left hσ
  rw [this]; unfold rule5By
  rw [ite_eq_left (hv.imp (fun h => h.2) fun h => h.2.1)]

theorem fiveInside_span {A : Finset P} {z : P} (hz : z ∈ A) : 0 ≤ (A.card : ℝ) * span A := by
  refine mul_nonneg (Nat.cast_nonneg _) ?_
  have l1 := Distinct.lowOf_le hz fun y : P => y 0
  have l2 := Distinct.le_highOf hz fun y : P => y 0
  have l3 := Distinct.lowOf_le hz fun y : P => y 1
  have l4 := Distinct.le_highOf hz fun y : P => y 1
  unfold span
  simp only at l1 l2 l3 l4
  linarith

/-- **Where an end with its partner in sight goes inside**, in its frame: onto the semicircle over the two, strictly below them, in its own half. -/
theorem fiveInside_leave (hm : 0 < m) (H : Pair o q e f)
    (hT : (o = -1 ∧ LeftTerm (q e) ((globalView col q e).image Prod.fst)) ∨
      (o = 1 ∧ RightTerm (q e) ((globalView col q e).image Prod.fst) ∧ ¬ LeftTerm (q e) ((globalView col q e).image Prod.fst))) {x : P}
    (hx : x = endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst)) (h : o * x 0 < o * q e 0) :
    (o * q e 0 + o * q f 0) / 2 < o * x 0 ∧ x 1 < q e 1 ∧ (x 1 - q e 1) ^ 2 = (o * q e 0 - o * x 0) * (o * x 0 - o * q f 0) := by
  have hfS : q f ∈ (globalView col q e).image Prod.fst := mem_vis.2 ⟨f, H.ne, H.sees, rfl⟩
  have hS : ((globalView col q e).image Prod.fst).Nonempty := ⟨_, hfS⟩
  have hle : ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1 := fun y hy => by
    obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
    by_cases h : j = f
    · rw [h, H.lev]
    · exact (H.low j hj h).le
  have hc : (∀ y ∈ (globalView col q e).image Prod.fst, y 0 ≠ q e 0) ∧
      ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1 := by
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
  have hz := Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst)
  have sp := fiveInside_span hz
  have hlt := H.lt
  unfold endRule5 at hx
  rw [ite_eq_left hc] at hx
  rcases hT with ⟨rfl, hT⟩ | ⟨rfl, -, hT⟩
  · obtain ⟨r1, r2⟩ := right_mem hS
    have hr : rightEnd ((globalView col q e).image Prod.fst) = q f := hend _ r1 (by linarith [r2 _ hfS])
    have hab : q e 0 < q f 0 := by linarith
    rw [ite_eq_left hT, hr] at hx
    by_cases hW : Wide5 (q e) (q f) ((globalView col q e).image Prod.fst)
    · rw [ite_eq_left hW] at hx
      have h6 := Distinct.lowOf_le hz fun y : P => y 0
      have h7 : farL (insert (q e) ((globalView col q e).image Prod.fst)) 0 ≤ q e 0 := by
        show lowOf _ _ - _ * _ ≤ _
        simp only at h6; linarith
      rw [hx] at h; linarith
    rw [ite_eq_right hW] at hx
    unfold endDest3 at hx
    split_ifs at hx with d
    · have g := grid_half hm (D := viewAt (q e) (q f) (q e) (globalView col q e)) (z := q e)
        ((globalView col q e).image Prod.fst) hab (Or.inr rfl)
      obtain ⟨f1, f2, -⟩ := freeIdx_spec (E := chart (viewAt (q e) (q f) (q e) (globalView col q e))) hm (-1)
      obtain ⟨g1, g2, -, -⟩ := go_spec (D := viewAt (q e) (q f) (q e) (globalView col q e)) hm (z := q e)
        ((globalView col q e).image Prod.fst) hab (target_grid hm (Or.inr rfl) f1 f2.le)
      rw [← hx] at g g1 g2
      have g3 := (onCirc_iff hab).1 g1
      unfold midX at g
      exact ⟨by linarith, g2, by rw [g3]; ring⟩
    · rw [hx] at h; exact absurd h (lt_irrefl _)
  · obtain ⟨r1, r2⟩ := left_mem hS
    have hr : leftEnd ((globalView col q e).image Prod.fst) = q f := hend _ r1 (by linarith [r2 _ hfS])
    have hab : q f 0 < q e 0 := by linarith
    rw [ite_eq_right hT, hr] at hx
    by_cases hW : Wide5 (q f) (q e) ((globalView col q e).image Prod.fst)
    · rw [ite_eq_left hW] at hx
      have h6 := Distinct.le_highOf hz fun y : P => y 0
      have h7 : q e 0 ≤ farR (insert (q e) ((globalView col q e).image Prod.fst)) 0 := by
        show _ ≤ highOf _ _ + _ * _
        simp only at h6; linarith
      rw [hx] at h; linarith
    rw [ite_eq_right hW] at hx
    unfold endDest3 at hx
    split_ifs at hx with d
    · have g := grid_half hm (D := viewAt (q f) (q e) (q e) (globalView col q e)) (z := q e)
        ((globalView col q e).image Prod.fst) hab (Or.inl rfl)
      obtain ⟨f1, f2, -⟩ := freeIdx_spec (E := chart (viewAt (q f) (q e) (q e) (globalView col q e))) hm 1
      obtain ⟨g1, g2, -, -⟩ := go_spec (D := viewAt (q f) (q e) (q e) (globalView col q e)) hm (z := q e)
        ((globalView col q e).image Prod.fst) hab (target_grid hm (Or.inl rfl) f1 f2.le)
      rw [← hx] at g g1 g2
      have g3 := (onCirc_iff hab).1 g1
      unfold midX at g
      rw [H.lev] at g2 g3
      exact ⟨by linarith, g2, by rw [g3]; ring⟩
    · rw [hx] at h; exact absurd h (lt_irrefl _)

/-- **Where an end goes inside**, for every choice: onto the semicircle over the two ends, strictly below them, in its own half. -/
theorem fiveInside_lands (hp : Function.Injective p) (H : Pair o p e f) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (h : o * step5 χ n m col τ s p e 0 < o * p e 0) :
    (o * p e 0 + o * p f 0) / 2 < o * step5 χ n m col τ s p e 0 ∧ step5 χ n m col τ s p e 1 < p e 1 ∧
      (step5 χ n m col τ s p e 1 - p e 1) ^ 2 =
        (o * p e 0 - o * step5 χ n m col τ s p e 0) * (o * step5 χ n m col τ s p e 0 - o * p f 0) := by
  have hσ : e ∈ τ := by
    by_contra h'
    rw [show step5 χ n m col τ s p e = p e from ite_eq_right h'] at h; exact lt_irrefl _ h
  obtain ⟨hv, e1⟩ := fiveInside_turn (χ := χ) (m := m) (col := col) hp (fiveInside_broad H) H.ho H.he hs hσ
  have e2 : ∀ x : ℝ, o * s e * (s e * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul (hs e) H.ho).2]
  have e3 : ∀ x : P, o * Program.flip (s e) x 0 = o * s e * x 0 := fun x => by rw [flip_zero', mul_assoc]
  rw [e1, e3] at h ⊢
  rw [flip_one']
  have K := fiveInside_leave (Fin.pos (col e)) (H.flip (hs e)) hv rfl (by rw [flip_zero', e2]; exact h)
  simpa only [flip_zero', flip_one', e2] using K

/-- **An end that climbs to the level of `f`**, in its frame, if `f` is the other end and alone on the highest level: its distance to the column of `f` becomes
at least three times as large. -/
theorem fiveInside_climb (hq : Function.Injective q) (low : ∀ j, j ≠ f → q j 1 < q f 1) (ef : e ≠ f)
    (hY : 0 ≤ o * q e 0 - o * q f 0)
    (hT : (o = -1 ∧ LeftTerm (q e) ((globalView col q e).image Prod.fst)) ∨
      (o = 1 ∧ RightTerm (q e) ((globalView col q e).image Prod.fst) ∧ ¬ LeftTerm (q e) ((globalView col q e).image Prod.fst))) {x : P}
    (hx : x = endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst)) (h : x 1 = q f 1) :
    3 * (o * q e 0 - o * q f 0) ≤ o * x 0 - o * q f 0 := by
  have hc : ¬ ((∀ y ∈ (globalView col q e).image Prod.fst, y 0 ≠ q e 0) ∧
      ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1) := by
    rintro ⟨-, h⟩
    have hj := low e ef
    obtain ⟨y, hy, t, t0, -, -, e1⟩ := ray_vis (col := col) hq (i := e) (r := f) ef.symm
    have := mul_pos t0 (sub_pos.2 hj)
    linarith [h y hy]
  have hz := Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst)
  have hh : x 1 = highOf (insert (q e) ((globalView col q e).image Prod.fst)) fun y => y 1 := by
    rw [hx]; unfold endRule5; rw [ite_eq_right hc]; split_ifs <;> rfl
  have hfA : q f ∈ insert (q e) ((globalView col q e).image Prod.fst) := by
    obtain ⟨y, hy, hy1⟩ := highOf_mem ⟨_, hz⟩ fun y => y 1
    have hy2 : y 1 = q f 1 := by rw [← h, hh]; exact hy1
    rcases Finset.mem_insert.1 hy with h' | h'
    · rw [h'] at hy2; exact absurd hy2 (low e ef).ne
    · obtain ⟨j, -, -, rfl⟩ := mem_vis.1 h'
      by_cases jf : j = f
      · rw [← jf]; exact hy
      · exact absurd hy2 (low j jf).ne
  have hcard : (2 : ℝ) ≤ (insert (q e) ((globalView col q e).image Prod.fst)).card := by
    have : 1 < (insert (q e) ((globalView col q e).image Prod.fst)).card :=
      Finset.one_lt_card.2 ⟨q e, hz, q f, hfA, fun h => ef (hq h)⟩
    exact_mod_cast this
  have l1 := Distinct.lowOf_le hz fun y : P => y 0
  have l2 := Distinct.le_highOf hz fun y : P => y 0
  have l3 := Distinct.lowOf_le hfA fun y : P => y 0
  have l4 := Distinct.le_highOf hfA fun y : P => y 0
  have l5 := Distinct.lowOf_le hz fun y : P => y 1
  have l6 := Distinct.le_highOf hz fun y : P => y 1
  simp only at l1 l2 l3 l4 l5 l6
  have hsp : o * q e 0 - o * q f 0 ≤ span (insert (q e) ((globalView col q e).image Prod.fst)) := by
    unfold span; rcases hT with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> linarith
  have hbig : 2 * (o * q e 0 - o * q f 0) ≤ ((insert (q e) ((globalView col q e).image Prod.fst)).card : ℝ) *
      span (insert (q e) ((globalView col q e).image Prod.fst)) := mul_le_mul hcard hsp hY (by linarith)
  unfold endRule5 at hx
  rw [ite_eq_right hc] at hx
  rcases hT with ⟨rfl, hT⟩ | ⟨rfl, -, hT⟩
  · rw [ite_eq_left hT] at hx
    have : x 0 = lowOf (insert (q e) ((globalView col q e).image Prod.fst)) (fun q => q 0) -
        ((insert (q e) ((globalView col q e).image Prod.fst)).card : ℝ) * span (insert (q e) ((globalView col q e).image Prod.fst)) := by
      rw [hx]; rfl
    linarith
  · rw [ite_eq_right hT] at hx
    have : x 0 = highOf (insert (q e) ((globalView col q e).image Prod.fst)) (fun q => q 0) +
        ((insert (q e) ((globalView col q e).image Prod.fst)).card : ℝ) * span (insert (q e) ((globalView col q e).image Prod.fst)) := by
      rw [hx]; rfl
    linarith

/-- The same for a round, for every choice. -/
theorem fiveInside_reach (hp : Function.Injective p) (hb : Broad p) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (low : ∀ j, j ≠ f → p j 1 < p f 1)
    (ef : e ≠ f) {τ : Set (Fin n)} {s : Fin n → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) (hσ : e ∈ τ)
    (h : step5 χ n m col τ s p e 1 = p f 1) : 3 * (o * p e 0 - o * p f 0) ≤ o * step5 χ n m col τ s p e 0 - o * p f 0 := by
  obtain ⟨hv, e1⟩ := fiveInside_turn (χ := χ) (m := m) (col := col) hp hb ho he hs hσ
  have e2 : ∀ x : ℝ, o * s e * (s e * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul (hs e) ho).2]
  have e3 : ∀ x : P, o * Program.flip (s e) x 0 = o * s e * x 0 := fun x => by rw [flip_zero', mul_assoc]
  rw [e1, flip_one'] at h
  rw [e1, e3]
  have K := fiveInside_climb (f := f) (fl_inj (hs e) hp) (fun j hj => by simp only [flip_one']; exact low j hj) ef
    (by simp only [flip_zero', e2]; linarith [he.le f]) hv rfl (by rw [flip_one']; exact h)
  simpa only [flip_zero', e2] using K

end Ends

/-! ### The rounds -/

section Rounds

variable {n m : ℕ} {col : Fin n → Fin m} {o : ℝ} {e f j : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {k r t T : ℕ}

/-- In round `k` a robot that is no end moves. -/
def FiveInsideBusy (c : ℕ → Config n) (k : ℕ) : Prop := ∃ j, ¬ Outer 1 (c k) j ∧ ¬ Outer (-1) (c k) j ∧ c (k + 1) j ≠ c k j

/-- How many such rounds there are from `t` to `T - 1`. -/
def fiveInsideMoves (c : ℕ → Config n) (t T : ℕ) : ℕ := ((Finset.Ico t T).filter fun k => FiveInsideBusy c k).card

theorem fiveInside_moves_succ (c : ℕ → Config n) (h : t ≤ T) :
    (fiveInsideMoves c t (T + 1) : ℝ) = fiveInsideMoves c t T + if FiveInsideBusy c T then 1 else 0 := by
  unfold fiveInsideMoves; rw [Finset.card_filter, Finset.card_filter, Finset.sum_Ico_succ_top h]; push_cast; rfl

theorem fiveInside_mono {D B b W W' Y Y' : ℝ} (h : D ^ 2 ≤ B ^ 2 * W * Y) (B0 : 0 ≤ B) (hB : B ≤ b) (W0 : 0 ≤ W) (hW : W ≤ W') (Y0 : 0 ≤ Y)
    (hY : Y ≤ Y') : D ^ 2 ≤ b ^ 2 * W' * Y' :=
  h.trans (mul_le_mul (mul_le_mul (pow_le_pow_left₀ B0 hB 2) hW W0 (sq_nonneg b)) hY Y0
    (mul_nonneg (sq_nonneg b) (W0.trans hW)))

/-- `fiveInside_move` in a run, with the cost `1` for a round in which such a robot moves. -/
theorem fiveInside_land (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) {W B δ : ℝ} (W0 : 0 ≤ W) (B0 : 0 ≤ B) (ho : o = 1 ∨ o = -1)
    (hout : Outer (-o) (c k) f) (htop : ∀ i, c k i 1 ≤ c k f 1) (hS : FiveInsideState o (c k) f W B δ) (n1 : ¬ Outer 1 (c k) j)
    (n2 : ¬ Outer (-1) (c k) j) (hj : c k j 1 < c k f 1) {β : ℝ} (hβ : β = if FiveInsideBusy c k then 1 else 0) :
    0 < o * c (k + 1) j 0 - o * c k f 0 ∧ o * c (k + 1) j 0 - o * c k f 0 ≤ W ∧ c (k + 1) j 1 < c k f 1 ∧
      c k f 1 - c (k + 1) j 1 ≤ (δ + β / 2) * W ∧
        (c k f 1 - c (k + 1) j 1) ^ 2 ≤ (B + 2 * β) ^ 2 * W * (o * c (k + 1) j 0 - o * c k f 0) := by
  obtain ⟨s, hs, es⟩ := hr.step k
  have K := fiveInside_move (m := m) (col := col) hχ (hr.inj k) (τ := σ k) hs W0 B0 ho hout htop hS n1 n2 hj
  rw [← es] at K
  obtain ⟨h1, h2, h3, h4⟩ := K
  have β0 : 0 ≤ β := by rw [hβ]; split_ifs <;> norm_num
  by_cases h : c (k + 1) j = c k j
  · obtain ⟨s1, s2, -⟩ := hS j
    rw [h] at h1 h2 ⊢
    refine ⟨h1, h2, hj, s1.trans (mul_le_mul_of_nonneg_right (by linarith) W0), ?_⟩
    exact fiveInside_mono s2 B0 (by linarith) W0 le_rfl h1.le le_rfl
  · obtain ⟨h5, h6⟩ := h4.resolve_left h
    have e1 : β = 1 := by rw [hβ]; exact ite_eq_left ⟨j, n1, n2, h⟩
    rw [e1, mul_one]
    exact ⟨h1, h2, h3, h5, h6⟩

/-- The state of `FiveBills` gives that of this file. -/
theorem fiveInside_state {p : Config n} (H : Pair o p e f) {A B δ : ℝ} (B0 : 0 ≤ B) (δ0 : 1 / 2 ≤ δ) (hS : FiveBillsState o p e f A B δ) :
    FiveInsideState o p f (fiveFarWidth o p e f) (max B 1) δ := by
  have hW := fiveFarWidth_pos H
  have b1 : (1 : ℝ) ≤ max B 1 := le_max_right _ _
  have b2 : B ^ 2 ≤ max B 1 ^ 2 := pow_le_pow_left₀ B0 (le_max_left _ _) 2
  have b3 : (1 : ℝ) ≤ max B 1 ^ 2 := one_le_pow₀ b1
  have hd : 0 ≤ δ * fiveFarWidth o p e f := mul_nonneg (by linarith) hW.le
  intro j
  by_cases jf : j = f
  · rw [jf, sub_self, sub_self]; exact ⟨hd, by simp, hW.le⟩
  by_cases je : j = e
  · rw [je, H.lev, sub_self]
    refine ⟨hd, ?_, le_rfl⟩
    have : 0 ≤ max B 1 ^ 2 * fiveFarWidth o p e f * (o * p e 0 - o * p f 0) := mul_nonneg (by positivity) hW.le
    simpa using this
  obtain ⟨h1, h2⟩ := hS j je jf
  obtain ⟨s1, s2⟩ := H.strict je jf
  have hYW : o * p j 0 - o * p f 0 ≤ fiveFarWidth o p e f := by unfold fiveFarWidth; linarith
  refine ⟨by rw [H.lev]; exact h2, ?_, hYW⟩
  have h3 : (p f 1 - p j 1) ^ 2 ≤ max B 1 ^ 2 * (fiveFarWidth o p e f * (o * p j 0 - o * p f 0)) := by
    have hY : 0 ≤ fiveFarWidth o p e f * (o * p j 0 - o * p f 0) := mul_nonneg hW.le (by linarith)
    rcases h1 with h | ⟨-, h⟩
    · rw [cap_sign H.ho] at h
      have h4 : (o * p e 0 - o * p j 0) * (o * p j 0 - o * p f 0) ≤ fiveFarWidth o p e f * (o * p j 0 - o * p f 0) :=
        mul_le_mul_of_nonneg_right (by unfold fiveFarWidth; linarith) (by linarith)
      have h5 := mul_le_mul_of_nonneg_right b3 hY
      rw [show (p f 1 - p j 1) ^ 2 = (p j 1 - p e 1) ^ 2 by rw [H.lev]; ring]
      linarith
    · unfold InD at h
      have h5 := mul_le_mul_of_nonneg_right b2 hY
      rw [show (p f 1 - p j 1) ^ 2 = (p j 1 - p f 1) ^ 2 by ring]
      nlinarith [sq_nonneg (o * p j 0 - o * p f 0)]
  linarith

/-- **What is true after both ends went inside in one round**: all robots are strictly below their old level. -/
theorem fiveInside_both (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (hf : o * c r f 0 < o * c (r + 1) f 0) : ∀ j, c (r + 1) j 1 < c r e 1 := fun j => by
  obtain ⟨s, hs, es⟩ := hr.step r
  rw [es] at he hf ⊢
  by_cases je : j = e
  · rw [je]; exact (fiveInside_lands (hr.inj r) H hs he).2.1
  by_cases jf : j = f
  · rw [jf, ← H.lev]; exact (fiveInside_lands (hr.inj r) (Pair.swap H) hs (by linarith)).2.1
  · exact fiveInside_low hχ (hr.inj r) H hs je jf

/-- **(2), the round in which the end `e` goes inside** and `f` does not, for every choice: after it `f` is still the end of its side, on the same level, and
alone on top.  `W'` is at least the old distance of the ends. -/
theorem fiveInside_enter (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (hf : o * c (r + 1) f 0 ≤ o * c r f 0) {A B δ : ℝ} (B0 : 0 ≤ B) (δ0 : 1 / 2 ≤ δ) (hS : FiveBillsState o (c r) e f A B δ)
    {β : ℝ} (hβ : β = if FiveInsideBusy c r then 1 else 0) :
    c (r + 1) f 1 = c r f 1 ∧ ∃ W', fiveFarWidth o (c r) e f ≤ W' ∧ FiveInsideHigh o (c (r + 1)) f W' (max B 1 + 2 * β) (δ + β / 2) := by
  have hW := fiveFarWidth_pos H
  have S := fiveInside_state H B0 δ0 hS
  have β0 : 0 ≤ β := by rw [hβ]; split_ifs <;> norm_num
  have b1 : (1 : ℝ) ≤ max B 1 := le_max_right _ _
  have lf1 : c (r + 1) f 1 = c r f 1 := by
    rcases fiveBills_end hχ hr (Pair.swap H) (by linarith) with h | ⟨h, -⟩
    · rw [h]
    · exact h
  have htop : ∀ i, c r i 1 ≤ c r f 1 := fun i => by rw [H.lev]; exact (series_bd H i).2.2
  obtain ⟨s, hs, es⟩ := hr.step r
  have E := fiveInside_lands (m := m) (col := col) (χ := χ) (hr.inj r) H (τ := σ r) hs (by rw [← es]; exact he)
  rw [← es] at E
  obtain ⟨E1, E2, E3⟩ := E
  have eW : fiveFarWidth o (c r) e f = o * c r e 0 - o * c r f 0 := rfl
  obtain ⟨W, hWW⟩ : ∃ W, W = fiveFarWidth o (c r) e f := ⟨_, rfl⟩
  rw [← hWW] at hW S eW ⊢
  -- where the others are
  have land : ∀ j, j ≠ f → 0 < o * c (r + 1) j 0 - o * c r f 0 ∧ o * c (r + 1) j 0 - o * c r f 0 ≤ W ∧ c (r + 1) j 1 < c r f 1 ∧
      c r f 1 - c (r + 1) j 1 ≤ (δ + β / 2) * W ∧
        (c r f 1 - c (r + 1) j 1) ^ 2 ≤ (max B 1 + 2 * β) ^ 2 * W * (o * c (r + 1) j 0 - o * c r f 0) := fun j jf => by
    by_cases je : j = e
    · rw [je]
      have Y0 : 0 < o * c (r + 1) e 0 - o * c r f 0 := by linarith
      have sq1 : (c r f 1 - c (r + 1) e 1) ^ 2 = (W - (o * c (r + 1) e 0 - o * c r f 0)) * (o * c (r + 1) e 0 - o * c r f 0) := by
        rw [H.lev, show (c r e 1 - c (r + 1) e 1) ^ 2 = (c (r + 1) e 1 - c r e 1) ^ 2 by ring, E3, eW]; ring
      refine ⟨Y0, by linarith, by rw [H.lev]; exact E2, ?_, ?_⟩
      · have h1 : c r f 1 - c (r + 1) e 1 ≤ W / 2 := by
          refine (abs_le_of_sq_le_sq' ?_ (by linarith)).2
          rw [sq1]; nlinarith [sq_nonneg (W - 2 * (o * c (r + 1) e 0 - o * c r f 0))]
        have h2 : 1 / 2 * W ≤ (δ + β / 2) * W := mul_le_mul_of_nonneg_right (by linarith) hW.le
        linarith
      · rw [sq1]
        have h1 : (1 : ℝ) ≤ (max B 1 + 2 * β) ^ 2 := one_le_pow₀ (by linarith)
        have h2 : 0 ≤ W * (o * c (r + 1) e 0 - o * c r f 0) := by positivity
        have h3 := mul_le_mul_of_nonneg_right h1 h2
        nlinarith [sq_nonneg (o * c (r + 1) e 0 - o * c r f 0)]
    · obtain ⟨n1, n2⟩ := mid_not_outer H je jf
      exact fiveInside_land hχ hr hW.le (by linarith) H.ho H.hf htop S n1 n2 (by rw [H.lev]; exact H.low j je jf) hβ
  obtain ⟨F, hF⟩ : ∃ F, F = o * c r f 0 - o * c (r + 1) f 0 := ⟨_, rfl⟩
  have F0 : 0 ≤ F := by linarith
  have eY : ∀ j, o * c (r + 1) j 0 - o * c (r + 1) f 0 = (o * c (r + 1) j 0 - o * c r f 0) + F := fun j => by rw [hF]; ring
  refine ⟨lf1, W + F, by linarith, H.ho, fun j jf => Or.inl ?_, fun j jf => by rw [lf1]; exact (land j jf).2.2.1, by linarith, fun j => ?_,
    e, by rw [eY]; linarith⟩
  · have := (land j jf).1; linarith
  · by_cases jf : j = f
    · rw [jf, sub_self, sub_self]
      exact ⟨mul_nonneg (by linarith) (by linarith), by simp, by linarith⟩
    obtain ⟨h1, h2, -, h4, h5⟩ := land j jf
    rw [lf1, eY]
    exact ⟨h4.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)),
      fiveInside_mono h5 (by linarith) le_rfl hW.le (by linarith) h1.le (by linarith), by linarith⟩

/-- The new disc over the new end. -/
theorem fiveInside_near {D δ W Y Y1 F : ℝ} (W0 : 0 < W) (Y0 : 0 ≤ Y) (hY : Y ≤ W) (h1 : 3 / 2 * W ≤ Y1) (F0 : 0 ≤ F) (hD : D ^ 2 ≤ (δ * W) ^ 2) :
    D ^ 2 ≤ (Y1 - Y) * ((1 + 4 / 3 * δ ^ 2) * (Y1 + F) - (Y1 - Y)) := by
  have h2 : W / 2 * (3 / 2 * W) ≤ (Y1 - Y) * (Y1 + F) := mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 / 3 * δ ^ 2 by positivity)
  have h4 : 0 ≤ (Y1 - Y) * (Y + F) := mul_nonneg (by linarith) (by linarith)
  have e1 : (Y1 - Y) * ((1 + 4 / 3 * δ ^ 2) * (Y1 + F) - (Y1 - Y)) =
      (Y1 - Y) * (Y + F) + 4 / 3 * δ ^ 2 * ((Y1 - Y) * (Y1 + F)) := by ring
  rw [e1]
  nlinarith

/-- The new disc over the end that stayed. -/
theorem fiveInside_far {D b W Y Y1 F : ℝ} (W0 : 0 < W) (b0 : 0 ≤ b) (Y0 : 0 ≤ Y) (hY : Y ≤ W) (h1 : 3 / 2 * W ≤ Y1) (F0 : 0 ≤ F)
    (hD : D ^ 2 ≤ b ^ 2 * W * Y) : D ^ 2 ≤ (Y + F) * ((b + 1) ^ 2 * (Y1 + F) - (Y + F)) := by
  have h2 := fiveInside_mono (Y' := Y + F) (W' := Y1 + F) hD b0 le_rfl W0.le (by linarith) Y0 (by linarith)
  have h3 : 0 ≤ (Y + F) * (Y1 - Y) := mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ (Y + F) * (2 * b * (Y1 + F)) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  nlinarith

/-- **(2), the rounds after it**, for every choice, as long as the end of the side `o` does not go inside: `f` is alone on top again, with a state that costs `2` and `1 / 2` more only
if a robot that is no end moved; or the end `e'` of the side `o` came to its level, and `e'`, `f` are the next pair, with the state of `FiveBills` given here. -/
theorem fiveInside_round (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) {W B δ : ℝ} (H : FiveInsideHigh o (c k) f W B δ) (B0 : 0 ≤ B) (δ0 : 0 ≤ δ)
    (hin : ∀ e', Outer o (c k) e' → o * c k e' 0 ≤ o * c (k + 1) e' 0) {b d : ℝ}
    (hb' : b = B + 2 * if FiveInsideBusy c k then 1 else 0) (hd' : d = δ + (if FiveInsideBusy c k then 1 else 0) / 2) :
    c (k + 1) f 1 = c k f 1 ∧ ((∃ W', W ≤ W' ∧ FiveInsideHigh o (c (k + 1)) f W' b d) ∨
      ∃ e', Pair o (c (k + 1)) e' f ∧ 3 / 2 * W ≤ fiveFarWidth o (c (k + 1)) e' f ∧
        FiveBillsState o (c (k + 1)) e' f √(1 + 4 / 3 * d ^ 2) (b + 1) (max (2 / 3 * d) (1 / 2))) := by
  have ho := H.ho
  have hW := H.pos
  have hS := H.state
  have R := run_rounds hχ hr k
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = if FiveInsideBusy c k then 1 else 0 := ⟨_, rfl⟩
  rw [← hβ] at hb' hd'
  have β0 : 0 ≤ β := by rw [hβ]; split_ifs <;> norm_num
  have htop : ∀ i, c k i 1 ≤ c k f 1 := fun i => by
    by_cases h : i = f
    · rw [h]
    · exact (H.low i h).le
  obtain ⟨j0, hj0⟩ := H.reach
  obtain ⟨e, he⟩ := exists_outer (hr.inj k) f ho
  have Ye0 : W ≤ 2 * (o * c k e 0 - o * c k f 0) := by linarith [he.le j0]
  have ef : e ≠ f := fun h => by rw [h, sub_self] at Ye0; linarith
  have hb : Broad (c k) := by
    rcases ho with h | h <;> rw [h] at Ye0
    · exact ⟨f, e, by linarith⟩
    · exact ⟨e, f, by linarith⟩
  -- the end `f`
  have hf : o * c (k + 1) f 0 ≤ o * c k f 0 ∧ c (k + 1) f 1 = c k f 1 := by
    rcases R.top (-o) f (fiveInside_neg ho) hb H.out (fun ⟨j, h⟩ => absurd (htop j) (not_le.2 h)) with h | ⟨h1, h2⟩ | ⟨-, a, a1, -, a2, -⟩
    · rw [h]; exact ⟨le_rfl, rfl⟩
    · exact ⟨by linarith, h2⟩
    · exact absurd a2 (H.low a a1).ne
  obtain ⟨hf, lf1⟩ := hf
  have hd := fiveInside_stay ho he H.out (hin e he) hf
  have outE := R.outer hb hd ho he
  have outF := R.outer hb hd (fiveInside_neg ho) H.out
  -- the end `e`
  have hup := hin e he
  have hE : c k e 1 ≤ c (k + 1) e 1 ∧ c (k + 1) e 1 ≤ c k f 1 := by
    by_cases hσ : e ∈ σ k
    · obtain ⟨-, ⟨a, h1, h2⟩, -⟩ := R.climb o e ho hb he hσ ⟨f, H.low e ef⟩
      rw [h2]; exact ⟨h1.le, htop a⟩
    · rw [R.idle e hσ]; exact ⟨le_rfl, htop e⟩
  -- the others
  have land := fun j (je : j ≠ e) (jf : j ≠ f) => fiveInside_land (j := j) hχ hr hW.le B0 ho H.out htop hS
    (((kinds ho he je).resolve_left fun h => jf (outer_unique h H.out)).1)
    (((kinds ho he je).resolve_left fun h => jf (outer_unique h H.out)).2) (H.low j jf) hβ
  rw [← hb', ← hd'] at land
  have d0 : 0 ≤ d := by linarith
  have b0 : 0 ≤ b := by linarith
  refine ⟨lf1, ?_⟩
  obtain ⟨F, hF⟩ : ∃ F, F = o * c k f 0 - o * c (k + 1) f 0 := ⟨_, rfl⟩
  obtain ⟨Y1, hY1⟩ : ∃ Y, Y = o * c (k + 1) e 0 - o * c k f 0 := ⟨_, rfl⟩
  have F0 : 0 ≤ F := by linarith
  have eY : ∀ j, o * c (k + 1) j 0 - o * c (k + 1) f 0 = (o * c (k + 1) j 0 - o * c k f 0) + F := fun j => by rw [hF]; ring
  by_cases hx : c (k + 1) e 1 = c k f 1
  · -- the next pair
    right
    have hσ : e ∈ σ k := by
      by_contra h; rw [R.idle e h] at hx; exact absurd hx (H.low e ef).ne
    obtain ⟨s, hs, es⟩ := hr.step k
    have h3 := fiveInside_reach (m := m) (col := col) (χ := χ) (hr.inj k) hb ho he H.low ef hs hσ (by rw [← es]; exact hx)
    rw [← es] at h3
    have h4 : 3 / 2 * W ≤ Y1 := by linarith
    have eV : fiveFarWidth o (c (k + 1)) e f = Y1 + F := by unfold fiveFarWidth; rw [eY, hY1]
    refine ⟨e, ⟨ho, outE, outF, by linarith, by rw [lf1, hx], fun j je jf => by rw [hx]; exact (land j je jf).2.2.1⟩, by rw [eV]; linarith,
      fun j je jf => ⟨Or.inr ⟨?_, ?_⟩, ?_⟩⟩
    · obtain ⟨y0, y1, l1, l2, -⟩ := land j je jf
      unfold InD
      rw [Real.sq_sqrt (by positivity), eV, hx,
        show o * c (k + 1) e 0 - o * c (k + 1) j 0 = Y1 - (o * c (k + 1) j 0 - o * c k f 0) by rw [hY1]; ring,
        show (c (k + 1) j 1 - c k f 1) ^ 2 = (c k f 1 - c (k + 1) j 1) ^ 2 by ring]
      exact fiveInside_near hW y0.le y1 h4 F0 (pow_le_pow_left₀ (by linarith) l2 2)
    · obtain ⟨y0, y1, -, -, l3⟩ := land j je jf
      unfold InD
      rw [eV, lf1, show -o * c (k + 1) f 0 - -o * c (k + 1) j 0 = (o * c (k + 1) j 0 - o * c k f 0) + F by rw [hF]; ring,
        show (c (k + 1) j 1 - c k f 1) ^ 2 = (c k f 1 - c (k + 1) j 1) ^ 2 by ring]
      exact fiveInside_far hW b0 y0.le y1 h4 F0 l3
    · obtain ⟨-, -, -, l2, -⟩ := land j je jf
      rw [eV, hx]
      have h5 := mul_le_mul (le_max_left (2 / 3 * d) (1 / 2)) (show 3 / 2 * W ≤ Y1 + F by linarith) (by positivity)
        (le_trans (by norm_num) (le_max_right (2 / 3 * d) (1 / 2)))
      linarith
  · -- `f` is alone on top again
    left
    have hx' := lt_of_le_of_ne hE.2 hx
    have m1 : W ≤ max W Y1 := le_max_left _ _
    have m2 : Y1 ≤ max W Y1 := le_max_right _ _
    have m3 : max W Y1 ≤ 2 * Y1 := max_le (by linarith) (by linarith)
    refine ⟨max W Y1 + F, by linarith, ho, outF, fun j jf => ?_, by linarith, fun j => ?_, e, by rw [eY, ← hY1]; linarith⟩
    · rw [lf1]
      by_cases je : j = e
      · rw [je]; exact hx'
      · exact (land j je jf).2.2.1
    · have hdW : d * W ≤ d * (max W Y1 + F) := mul_le_mul_of_nonneg_left (by linarith) d0
      by_cases jf : j = f
      · rw [jf, sub_self, sub_self]
        exact ⟨mul_nonneg d0 (by linarith), by simp, by linarith⟩
      rw [lf1, eY]
      by_cases je : j = e
      · obtain ⟨s1, s2, -⟩ := hS e
        rw [je, ← hY1]
        have h5 : δ * W ≤ d * W := mul_le_mul_of_nonneg_right (by linarith) hW.le
        refine ⟨by linarith, ?_, by linarith⟩
        exact (pow_le_pow_left₀ (by linarith) (by linarith) 2).trans
          (fiveInside_mono s2 B0 (by linarith) hW.le (by linarith) (by linarith) (by linarith))
      · obtain ⟨y0, y1, -, l2, l3⟩ := land j je jf
        exact ⟨by linarith, fiveInside_mono l3 b0 le_rfl hW.le (by linarith) y0.le (by linarith), by linarith⟩

/-- **(2): which robots are the ends after an end went inside, and the state with which the next pair starts**, for every choice.  In round `r` the end `e`
goes inside and `f` does not.  Look at a later round `T`, and let no end of the side `o` go inside between.  Then `f` is still the end of its side on the same
level, and either it is alone on top from `r + 1` to `T`; or this holds until a round `v`, in which an end `e'` of the side `o` comes to its level, `Pair o (c v) e' f`, and the
distance of the ends is at least `3 / 2` of the one at `r`.  The state at `v` depends only on that at `r` and on the number `fiveInsideMoves c r v` of rounds in which
robots that are no ends moved. -/
theorem fiveInside_next (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (hf : o * c (r + 1) f 0 ≤ o * c r f 0) {A B δ : ℝ} (B0 : 0 ≤ B) (δ0 : 1 / 2 ≤ δ) (hS : FiveBillsState o (c r) e f A B δ) :
    ∀ T, r + 1 ≤ T → (∀ k, r < k → k < T → ∀ e', Outer o (c k) e' → o * c k e' 0 ≤ o * c (k + 1) e' 0) →
      ((∀ k, r < k → k ≤ T → c k f 1 = c r f 1 ∧ ∀ j, j ≠ f → c k j 1 < c k f 1) ∧
        ∃ W, fiveFarWidth o (c r) e f ≤ W ∧
          FiveInsideHigh o (c T) f W (max B 1 + 2 * fiveInsideMoves c r T) (δ + fiveInsideMoves c r T / 2)) ∨
      ∃ v e', r + 1 < v ∧ v ≤ T ∧ (∀ k, r < k → k < v → c k f 1 = c r f 1 ∧ ∀ j, j ≠ f → c k j 1 < c k f 1) ∧ c v f 1 = c r f 1 ∧
        Pair o (c v) e' f ∧ 3 / 2 * fiveFarWidth o (c r) e f ≤ fiveFarWidth o (c v) e' f ∧
          FiveBillsState o (c v) e' f √(1 + 4 / 3 * (δ + fiveInsideMoves c r v / 2) ^ 2) (max B 1 + 2 * fiveInsideMoves c r v + 1)
            (max (2 / 3 * (δ + fiveInsideMoves c r v / 2)) (1 / 2)) := by
  intro T hT
  have b1 : (1 : ℝ) ≤ max B 1 := le_max_right _ _
  induction T, hT using Nat.le_induction with
  | base =>
    intro _
    left
    obtain ⟨h1, W, h2, h3⟩ := fiveInside_enter hχ hr H he hf B0 δ0 hS rfl
    have e1 := fiveInside_moves_succ c (le_refl r)
    have e0 : (fiveInsideMoves c r r : ℝ) = 0 := by simp [fiveInsideMoves]
    rw [e0, zero_add] at e1
    refine ⟨fun k a b => ?_, W, h2, by rw [e1]; exact h3⟩
    obtain rfl : k = r + 1 := by omega
    exact ⟨h1, h3.low⟩
  | succ T h ih =>
    intro hin
    rcases ih fun k a b => hin k a (by omega) with ⟨h1, W, h2, h3⟩ | ⟨v, e', a1, a2, a3⟩
    · have N0 : (0 : ℝ) ≤ fiveInsideMoves c r T := Nat.cast_nonneg _
      have e1 := fiveInside_moves_succ c (show r ≤ T by omega)
      obtain ⟨h4, h5⟩ := fiveInside_round hχ hr h3 (by linarith) (by linarith) (hin T (by omega) (by omega))
        (b := max B 1 + 2 * fiveInsideMoves c r (T + 1)) (d := δ + fiveInsideMoves c r (T + 1) / 2) (by rw [e1]; ring) (by rw [e1]; ring)
      have h6 : c (T + 1) f 1 = c r f 1 := h4.trans (h1 T (by omega) le_rfl).1
      rcases h5 with ⟨W', h7, h8⟩ | ⟨e', h7, h8, h9⟩
      · refine Or.inl ⟨fun k a b => ?_, W', h2.trans h7, h8⟩
        rcases Nat.lt_or_ge T k with hk | hk
        · obtain rfl : k = T + 1 := by omega
          exact ⟨h6, h8.low⟩
        · exact h1 k a hk
      · exact Or.inr ⟨T + 1, e', by omega, le_rfl, fun k a b => h1 k a (by omega), h6, h7, by linarith, h9⟩
    · exact Or.inr ⟨v, e', a1, by omega, a3⟩

end Rounds

end

end MobilityMatters.Survey.Separation.Opaque.FiveInside
