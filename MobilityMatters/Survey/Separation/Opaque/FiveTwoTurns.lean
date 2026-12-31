module

public import MobilityMatters.Survey.Separation.Opaque.FiveTurns

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: what a run with two turns needs

Hub task #7147, on **our** revised program (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed,
for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23).  The question: can a run of `step5 χ` before level ends have
two turns next to each other, that is, one end goes inside and later the other one?  **It stays OPEN.  The search below found no such run, and no proof
excludes it.**  What is proved is a necessary condition (`run5_two_turns`), which leaves three cases.

| source | Lean name | status |
|---|---|---|
| Lemma 1, p. 16, the bound before level ends | `RevisedFive.Lifts5`, `FiveLosses.Relays5`, `FiveTurns.Answers5` | OPEN: neither proved nor refuted; not used here |
| what a robot that is no end sees when it moves | `look5`, `step_look`, `run_look` | PROVED, hypotheses: `Chooser χ`, distinct robots; for `run_look` a run |
| an end that goes inwards goes down | `end_low`, `falls5`, `run_falls` | PROVED for every choice, hypotheses: distinct robots, not in one column; for `run_falls` a run |
| one sink from the top level is not steep | `sunk_not_steep` | PROVED, hypotheses: the move is `Sunk`, and `c` is in another column |
| the robot behind the second circle is steep | `steep_behind` | PROVED, hypotheses: those in its statement |
| two turns next to each other: three cases | `two_turns` | PROVED for every step rule, hypotheses: `Rounds5`; `Wide` and `Falls` in every round; every robot that is no end moves as in `Look`; no end goes inside between the two rounds |
| the same for the fifth revision | `run5_two_turns` | PROVED, hypotheses: `Chooser χ`, a run, not in one column at the start, ends not level, no end goes inside between the two rounds |
| more on the third case, with the bound `π / (4 m)` | none | NOT PROVED: by hand only, see the section below |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

No survey row is booked.

## The three cases

The left end `e` goes inside from the highest level `L` in round `r`, the right end `b` in round `r'`, with the partner `c'`, and no end goes inside
in the rounds `s` with `r < s < r'` (or left and right exchanged).  In the cases 2 and 3 the move is made in a round `s` with `r ≤ s < r'`: **the moves of
round `r` itself count**, those of round `r'` do not.  At least one of these holds, and **this is the exact list of what stays open**.
1. **The level is left**: in round `r'` nobody is on the level `L`.
2. **A left robot moves**: in a round `s` with `r ≤ s < r'` a robot moves that is no end, is lower than `L`, and is not to the right of `c'`.
3. **A robot is fooled** (`Fooled`): in a round `s` with `r ≤ s < r'` a robot `w` moves that is no end, is lower than `L` and to the right of `c'`, and in its
   sight the leftmost and the rightmost robot are both on the level `L`.  So `w` does not see any end that is lower than `L`; in particular, if `r < s`,
   the new left end is hidden from it.

So if the left robots stand still in the rounds `r, …, r' - 1` and the level is not left, **no second turn comes from** short moves down from the level `L`, from
moves of robots whose outermost robots in sight are on their own level or on any level below `L`, or from moves onto semicircles over such robots, however many
they are.  This narrows the cases of `FiveTurns.turn5_steep`; the partner `c` of the first turn may move here.

## The idea

Let `l` be the low robot, not to the right of `c'`, that is seen from `b` under the least slope in round `r'`, if nothing hides it.  Since an end goes out twice
as far as up, this slope is at most `1 / 2`.  Take the low robots to the right of `c'` that are on the way from `b` to `l` or above it.  By
`FiveRelays.shade` there is none in round `r`; in round `r'` there is one, since `b` does not see `l` or a robot that is to the left of `c'`.  In every round the one
of them that is **nearest to `c'` stands still**, unless it is fooled: a robot on which its sight ends on the left is not lower than itself, so
this robot would be above the way, and nearer to `c'`.  So the nearest one never gets further away.  The last one, `w`, is steep (`steep_behind`), so it did not
come by one sink from the level `L`; and if it came from below `L`, then its sight ended on the left at `L`, or at a robot above the way that is nearer to `c'`,
which cannot go away any more.

## NOT PROVED: remarks by hand on the third case

**Nothing in this section is proved in Lean**, also not the bound `π / (4 m)`; no theorem of this file uses it, and it must not be cited as proved.

* The place next to `c'` is not reached by the long moves of the stages 3 to 5 over `c'` and `b`: for `m ≥ 2` colours they end
  at an angle of at most `π / (4 m)` from the lowest point.  Left are shifts along the circle, and moves over another pair: a robot of the level `L` to the left of `c'`, or `b` at an older place.
* A fooled robot asks for a hiding robot on the way to **each** low robot on the left.  Right after the first turn nobody is fooled: all
  low robots to the right of `c` are on the ways from `e` through the robots of its circle.  So other robots must move first, for instance short moves down from the level `L`.
* If `w` shifts onto the way from `b` to `l`, then the robot that hid `l` from `w` is just below this way, and `b` sees it.  To hide it another robot has to come between
  the old and the new place of `w`, in the same round or later.  So this shift is not the last move before the second turn.

## Tests (scratch programs, `rule5` of #7046 with 1500 bits, equality to 250 digits; **not exact arithmetic**)

`ownscratch/lane6/t7147`, together about 20 CPU-minutes.  Places on a way through two robots are solved for (linear, or by bisection on a circle), not hit by chance.
* `two.py`, forwards: the left end about to go inside, all low robots on the ways through its circle, 4 to 18 robots, 2 or 3 colours; the other robots aim at
  places that hide the left robots from one chosen robot or from `b`.  36149 starts; the first turn happens in **all** of them (this is the control).  210956 rounds.
  In 323 runs a low robot is fooled, 286 moves of fooled robots, all down onto the circle; none ends on or above the ways from `b` to the left
  robots.  **No second turn.**
* `back.py`, backwards: the state before the last shift is planted, with the circle of `b`, its heir, and robots that hide all left robots from `w`; 9 to 17 robots.
  39808 states; in 1060 the shift hits the way from `b` to `l`.  In all of these `b` then sees 3 or 4 robots off its circle and does not go inside, and with
  the first turn undone `e` sees 7 to 11 robots off its circle.
* **Choosers: only one way to choose was run**, the same in both programs, not several as the task asked.  It is made for this search: if it can, it takes
  numbers that bring the robot onto a wanted way (one that hides a left robot), else random ones, and it tests that they have the wanted property.
  It knows the whole state and draws anew at each call, so it is no fixed `χ`: it may answer one question in two ways.  No fixed `Chooser`
  was run, neither `chooseTwo` nor another one.  `two.py` had two long runs with different seeds; these change the starts, the schedules and the random numbers, not the way to choose.

**Cut off**:
* only this one way to choose;
* one schedule for each start;
* at most 14 rounds for each run, and a run also stops when nobody moved in two rounds in a row with `b` on the highest level;
* the new left end always sleeps in `two.py`;
* the planted states of `back.py` were never joined to a first turn, and only one shift was tried from each.

The outputs that were kept (`c1.out`, `c2.out`, `d.out`) hold 33174 of the 36149 starts and 35628 of the 39808 states; the totals are those noted at the time.

This is weak evidence against two turns: a run with two turns would need many exact coincidences, and few of them were planted here.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveTwoTurns

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveLosses
open MobilityMatters.Survey.Separation.Opaque.FiveRelays
open MobilityMatters.Survey.Separation.Opaque.FiveTurns

noncomputable section

open Classical

/-! ## What a robot sees that is no end and moves -/

section Moves

variable {n m : ℕ} {q p : Config n} {col : Fin n → Fin m} {i : Fin n} {χ : Choice} {x : P}

/-- **A short move down**: aside and down by less than a third of the way to every other column. -/
def Sunk (p : Config n) (i : Fin n) (x : P) : Prop :=
  ∀ j, p j 0 ≠ p i 0 → |x 0 - p i 0| < |p j 0 - p i 0| / 3 ∧ p i 1 - x 1 < |p j 0 - p i 0| / 3

/-- **The level `L` bounds the sight of `w`**: on both sides the outermost robot in sight, the lowest one of its column, is on the level `L`,
and it is in another column than `w`. -/
def Fooled (p : Config n) (w : Fin n) (L : ℝ) : Prop :=
  ∀ o : ℝ, o = 1 ∨ o = -1 → ∃ a, a ≠ w ∧ SeesOpaque p w a ∧ p a 1 = L ∧ o * p w 0 < o * p a 0 ∧
    ∀ j, j ≠ w → SeesOpaque p w j → o * p j 0 < o * p a 0 ∨ (p j 0 = p a 0 ∧ L ≤ p j 1)

/-- **The moves of a robot that is no end, by what it sees**: it stays; or nobody in sight is higher, and it makes a short move down; or
the outermost robots in sight are on one level `L`, not below the robot, and it comes to a place between them and below `L`, from the level `L`
itself by a short move down. -/
inductive Look (p : Config n) (i : Fin n) (x : P) : Prop
  | stay (h : x = p i)
  | row (h : ∀ j, j ≠ i → SeesOpaque p i j → p j 1 ≤ p i 1) (h1 : x 1 < p i 1) (hS : Sunk p i x)
  | under (L : ℝ) (h1 : p i 1 ≤ L) (h2 : x 1 < L) (hS : p i 1 = L → Sunk p i x) (hF : Fooled p i L)
      (hx : ∀ o : ℝ, o = 1 ∨ o = -1 → ∀ a, a ≠ i → SeesOpaque p i a → (∀ j, j ≠ i → SeesOpaque p i j → o * p j 0 ≤ o * p a 0) →
        o * x 0 < o * p a 0)

theorem sink_sunk (hq : Function.Injective q) (hχ : Chooser χ) {a b : P}
    (hc : ∃ y ∈ (globalView col q i).image Prod.fst, y 0 ≠ q i 0) :
    Sunk q i (sinkBy χ a b (q i) ((globalView col q i).image Prod.fst)) := by
  have hown := own_not (col := col) (i := i) hq
  have h1 := (sink_low (a := a) (b := b) hχ hc hown).2
  have hh := horiz_pos hc
  intro j hj
  have h2 := horiz_all (col := col) hq j hj
  set S := (globalView col q i).image Prod.fst
  have h3 : min (near (q i) S) (horiz (q i) S) ≤ horiz (q i) S := min_le_right _ _
  refine ⟨?_, by linarith⟩
  obtain ⟨w, hw, e⟩ : ∃ w : ℝ, (0 < w ∧ w < 1) ∧
      sinkBy χ a b (q i) S 0 - q i 0 = w * (inward a b (q i) * (horiz (q i) S / 3)) := by
    unfold sinkBy
    obtain ⟨w, hw, e⟩ := aim5_param (S := S) (z := q i) hχ fun w => !₂[q i 0 + w.1 * (inward a b (q i) * (horiz (q i) S / 3)),
      q i 1 - w.2 * (min (near (q i) S) (horiz (q i) S) / 3)]
    refine ⟨w.1, hw.1, ?_⟩
    rw [e]; simp
  have hpos : 0 < w * (horiz (q i) S / 3) := mul_pos hw.1 (by positivity)
  have hlt : w * (horiz (q i) S / 3) < horiz (q i) S / 3 := by nlinarith [hw.2]
  rw [e]
  rcases inward_cases a b (q i) with h | h <;> rw [h]
  · rw [one_mul, abs_of_pos hpos]; linarith
  · rw [neg_one_mul, mul_neg, abs_neg, abs_of_pos hpos]; linarith

/-- A long move of the stages 3 to 5 ends between the two ends in sight and below their level. -/
theorem go_under (hm : 0 < m) (hq : Function.Injective q) {a b : Fin n} (hl : q a 1 = q b 1) (hab : q a 0 < q b 0)
    (ia : i ≠ a) (ib : i ≠ b) (hC : OnCirc (q a) (q b) (q i)) (hlt : q i 1 < q a 1)
    (hall : AllCirc (q a) (q b) ((globalView col q i).image Prod.fst)) {u : ℝ × ℝ}
    (hu : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i))) (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) =
      .go u) :
    perform3 (viewAt (q a) (q b) (q i) (globalView col q i)) (q a) (q b) (q i) ((globalView col q i).image Prod.fst) (.go u) = q i ∨
      (q a 0 < perform3 (viewAt (q a) (q b) (q i) (globalView col q i)) (q a) (q b) (q i)
          ((globalView col q i).image Prod.fst) (.go u) 0 ∧
        perform3 (viewAt (q a) (q b) (q i) (globalView col q i)) (q a) (q b) (q i)
          ((globalView col q i).image Prod.fst) (.go u) 0 < q b 0 ∧
        perform3 (viewAt (q a) (q b) (q i) (globalView col q i)) (q a) (q b) (q i)
          ((globalView col q i).image Prod.fst) (.go u) 1 < q a 1) := by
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
  rcases (reads_cv (col := col) hm hq hl hab hi si hlow).act_prot hm
    (fun j hj => (cp_low hm hab (mem_bod.1 hj).2.2 (hlow j hj)).2)
    (bod_lt hm (hN.trans (num_n hm))) hu with h | ⟨hT, -, -⟩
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
    obtain ⟨g1, g2, -, -⟩ := go_spec (D := viewAt (q a) (q b) (q i) (globalView col q i)) hm (z := q i)
      ((globalView col q i).image Prod.fst) hab hT
    obtain ⟨x1, x2⟩ := RevisedThree.circ_between hab g1 g2
    exact ⟨x1, x2, g2⟩

/-- **The moves of a robot that is no end, in its frame.** -/
theorem look5 (hm : 0 < m) (hq : Function.Injective q) (hχ : Chooser χ)
    (hT : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨ RightTerm (q i) ((globalView col q i).image Prod.fst))) :
    Look q i (midRule5By χ (leftEnd ((globalView col q i).image Prod.fst)) (rightEnd ((globalView col q i).image Prod.fst))
      (q i) (globalView col q i) ((globalView col q i).image Prod.fst)) := by
  have hown := own_not (col := col) (i := i) hq
  obtain ⟨hL, hR⟩ := not_or.1 hT
  unfold LeftTerm at hL
  unfold RightTerm at hR
  push Not at hL hR
  obtain ⟨y, hy, y0, y1⟩ := hL
  obtain ⟨y', hy', y0', y1'⟩ := hR
  obtain ⟨haS, haL⟩ := left_mem ⟨y, hy⟩
  obtain ⟨hbS, hbL⟩ := right_mem ⟨y, hy⟩
  have hal := fun y hy => left_low (S := (globalView col q i).image Prod.fst) (y := y) hy
  have hbl := fun y hy => FiveLifts.right_low (S := (globalView col q i).image Prod.fst) (y := y) hy
  obtain ⟨a, a1, a2, ha⟩ := mem_vis.1 haS
  obtain ⟨b, b1, b2, hb⟩ := mem_vis.1 hbS
  rw [← ha] at haS haL hal ⊢
  rw [← hb] at hbS hbL hbl ⊢
  have ia : i ≠ a := a1.symm
  have ib : i ≠ b := b1.symm
  have ha0 : q a 0 ≤ q i 0 := (haL y hy).trans y0
  have hb0 : q i 0 ≤ q b 0 := y0'.trans (hbL y' hy')
  have hcol : q a 0 < q b 0 → ∃ y ∈ (globalView col q i).image Prod.fst, y 0 ≠ q i 0 := fun hab => by
    by_cases h : q a 0 = q i 0
    · exact ⟨q b, hbS, fun h' => by linarith⟩
    · exact ⟨q a, haS, h⟩
  unfold midRule5By
  by_cases c1 : ¬ (q a 1 = q b 1 ∧ q a 0 < q b 0)
  · rw [ite_eq_left c1]
    split_ifs with c2
    · have hne : ∃ y ∈ (globalView col q i).image Prod.fst, y 0 ≠ q i 0 := ?_
      · exact .row (fun j h1 h2 => c2.2 _ (mem_vis.2 ⟨j, h1, h2, rfl⟩)) (sink_low hχ hne hown).1 (sink_sunk hq hχ hne)
      by_contra hno
      push Not at hno
      have h1 := y1 (hno y hy)
      have h2 := y1' (hno y' hy')
      have h3 := hal y hy (by rw [hno y hy, hno _ haS])
      have h4 := hbl y' hy' (by rw [hno y' hy', hno _ hbS])
      rcases c2.1 with h | h <;> linarith
    · exact .stay rfl
  rw [ite_eq_right c1]
  obtain ⟨hl, hab⟩ := not_not.1 c1
  -- the two outermost robots in sight are on one level
  have fin : ∀ {x : P}, q i 1 ≤ q a 1 → x 1 < q a 1 → (q i 1 = q a 1 → Sunk q i x) → q a 0 < q i 0 → q i 0 < q b 0 →
      q a 0 < x 0 → x 0 < q b 0 → Look q i x := fun {x} h1 h2 h3 h4 h5 h6 h7 => by
    refine .under (q a 1) h1 h2 h3 (fun o ho => ?_) fun o ho a' h8 h9 h10 => ?_
    · rcases ho with rfl | rfl
      · refine ⟨b, b1, b2, hl.symm, by linarith, fun j j1 j2 => ?_⟩
        have hj : q j ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨j, j1, j2, rfl⟩
        rcases (hbL _ hj).lt_or_eq with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨h, by rw [hl]; exact hbl _ hj h⟩
      · refine ⟨a, a1, a2, rfl, by linarith, fun j j1 j2 => ?_⟩
        have hj : q j ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨j, j1, j2, rfl⟩
        rcases (haL _ hj).lt_or_eq with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨h.symm, hal _ hj h.symm⟩
    · rcases ho with rfl | rfl
      · linarith [h10 b b1 b2]
      · linarith [h10 a a1 a2]
  have near : ∀ {x : P}, q a 0 < q i 0 → q i 0 < q b 0 → |x 0 - q i 0| < horiz (q i) ((globalView col q i).image Prod.fst) / 3 →
      q a 0 < x 0 ∧ x 0 < q b 0 := fun {x} h1 h2 h3 => by
    have h4 := near_all hq h3 a h1.ne
    have h5 := near_all hq h3 b h2.ne'
    rw [abs_of_neg (a := q a 0 - q i 0) (by linarith)] at h4
    rw [abs_of_pos (a := q b 0 - q i 0) (by linarith)] at h5
    have h6 := abs_lt.1 h4
    have h7 := abs_lt.1 h5
    constructor <;> linarith [h6.1, h7.2]
  have sink : q i 1 ≤ q a 1 → q a 0 < q i 0 → q i 0 < q b 0 →
      Look q i (sinkBy χ (q a) (q b) (q i) ((globalView col q i).image Prod.fst)) := fun h1 h2 h3 => by
    have hS := sink_sunk (a := q a) (b := q b) hq hχ (hcol hab)
    have h4 := (sink_low (a := q a) (b := q b) hχ (hcol hab) hown).1
    have h5 := (hS a h2.ne).1
    have h6 := (hS b h3.ne').1
    rw [abs_of_neg (a := q a 0 - q i 0) (by linarith)] at h5
    rw [abs_of_pos (a := q b 0 - q i 0) (by linarith)] at h6
    exact fin h1 (by linarith) (fun _ => hS) h2 h3 (by linarith [(abs_lt.1 h5).1]) (by linarith [(abs_lt.1 h6).2])
  by_cases c3 : q i 1 = q a 1
  · rw [ite_eq_left c3]
    exact sink c3.le (lt_of_le_of_ne ha0 fun h => a1 (hq (P_ext h c3.symm)))
      (lt_of_le_of_ne hb0 fun h => ib (hq (P_ext h (c3.trans hl))))
  rw [ite_eq_right c3]
  by_cases c4 : q a 1 < q i 1 ∨ ∃ x, Above (q a) (q b) ((globalView col q i).image Prod.fst) x
  · rw [ite_eq_left c4]; exact .stay rfl
  rw [ite_eq_right c4]
  obtain ⟨c4, c6⟩ := not_or.1 c4
  have hlt : q i 1 < q a 1 := lt_of_le_of_ne (not_lt.1 c4) c3
  have fin' : ∀ {x : P}, x 1 ≤ q a 1 → q a 1 ≠ x 1 → q a 0 < q i 0 → q i 0 < q b 0 →
      |x 0 - q i 0| < horiz (q i) ((globalView col q i).image Prod.fst) / 3 → Look q i x := fun {x} h1 h2 h3 h4 h5 =>
    fin hlt.le (lt_of_le_of_ne h1 h2.symm) (fun h => absurd h c3) h3 h4 (near h3 h4 h5).1 (near h3 h4 h5).2
  by_cases c5 : OnCirc (q a) (q b) (q i)
  · rw [ite_eq_left c5]
    obtain ⟨h1, h2⟩ := RevisedThree.circ_between hab c5 hlt
    have hS : Look q i (slide5By χ (q a) (q b) (q i) ((globalView col q i).image Prod.fst)) :=
      fin' (lower_le _ _ _) ((slide5_good5 hχ hab haS hbS hown c5 hlt).2.1 _ haS) h1 h2 (slide5_near hχ hab haS hown c5 hlt)
    unfold circleRule5By
    split_ifs with d1 d2 d3 d4
    · cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i)))
          (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
      | stay => exact .stay rfl
      | project =>
        have hs := slide_short hab haS hbS hown c5 hlt
        exact fin' (lower_le _ _ _) (hs.1.2.1 _ haS) h1 h2 hs.2.2.1
      | jump r =>
        have hs := dive_short hm hab (globalView col q i) haS hbS (not_exists.1 c6) c5 hlt h
        exact fin' (lower_le _ _ _) (hs.1.2.1 _ haS) h1 h2 hs.2.2.1
      | go u =>
        rcases go_under hm hq hl hab ia ib c5 hlt (long_circ _ hab (not_exists.1 c6) d1 h) h with h3 | ⟨h3, h4, h5⟩
        · exact .stay h3
        · exact fin hlt.le h5 (fun h => absurd h c3) h1 h2 h3 h4
    · exact hS
    · exact .stay rfl
    · exact hS
    · exact .stay rfl
  · rw [ite_eq_right c5]
    unfold looseRule5By
    by_cases d1 : InDisc (q a) (q b) (q i)
    · rw [ite_eq_right (not_not.2 d1)]
      obtain ⟨h1, h2⟩ := disc_between hab d1 hlt
      split_ifs
      · exact .stay rfl
      · exact sink hlt.le h1 h2
      · exact fin' (lower_le _ _ _) ((down_good5 hχ (hcol hab) hab d1 c5).2.1 _ haS) h1 h2 (down5_near hχ (hcol hab) hab d1 c5)
    · rw [ite_eq_left d1]; exact .stay rfl

theorem fooled_back {s L : ℝ} (hs : s = 1 ∨ s = -1) (h : Fooled (fl s p) i L) : Fooled p i L := by
  intro o ho
  have ho' : o * s = 1 ∨ o * s = -1 := (sg_mul hs ho).1
  obtain ⟨a, a1, a2, a3, a4, a5⟩ := h (o * s) ho'
  have e2 : ∀ x : ℝ, o * s * (s * x) = o * x := fun x => by rcases hs with rfl | rfl <;> ring
  simp only [flip_zero', flip_one', e2] at a3 a4 a5
  refine ⟨a, a1, (sees_flip hs p i a).1 a2, a3, a4, fun j j1 j2 => ?_⟩
  exact (a5 j j1 ((sees_flip hs p i j).2 j2)).imp id fun h => ⟨by rcases hs with rfl | rfl <;> linarith [h.1], h.2⟩

theorem sunk_back {s : ℝ} (hs : s = 1 ∨ s = -1) (h : Sunk (fl s p) i x) : Sunk p i (Program.flip s x) := by
  intro j hj
  have h1 := h j
  simp only [flip_zero', flip_one'] at h1 ⊢
  have e : ∀ u v : ℝ, |s * u - s * v| = |u - v| := fun u v => by
    rcases hs with rfl | rfl
    · rw [one_mul, one_mul]
    · rw [show -1 * u - -1 * v = -(u - v) by ring, abs_neg]
  have e2 : x 0 = s * (s * x 0) := by rcases hs with rfl | rfl <;> ring
  rw [e] at h1
  rw [e2, e] at h1
  exact h1 fun h => hj (by rcases hs with rfl | rfl <;> linarith)

theorem look_back {s : ℝ} (hs : s = 1 ∨ s = -1) (h : Look (fl s p) i x) : Look p i (Program.flip s x) := by
  have sv := fun j => sees_flip hs p i j
  cases h with
  | stay h => rw [h]; exact .stay (Program.flip_flip hs _)
  | row h h1 hS =>
    refine .row (fun j h1 h2 => ?_) (by rw [flip_one']; rwa [flip_one'] at h1) (sunk_back hs hS)
    have := h j h1 ((sv j).2 h2)
    rwa [flip_one', flip_one'] at this
  | under L h1 h2 hS hF hx =>
    rw [flip_one'] at h1 hS
    refine .under L h1 (by rw [flip_one']; exact h2) (fun h => sunk_back hs (hS h)) (fooled_back hs hF) fun o ho a a1 a2 a3 => ?_
    have e2 : ∀ x : ℝ, o * s * (s * x) = o * x := fun x => by rcases hs with rfl | rfl <;> ring
    have := hx (o * s) (sg_mul hs ho).1 a a1 ((sv a).2 a2) fun j j1 j2 => by
      rw [flip_zero', flip_zero', e2, e2]; exact a3 j j1 ((sv j).1 j2)
    rw [flip_zero', e2] at this
    rw [flip_zero', ← mul_assoc]; exact this

/-- **Every robot that is no end looks before it moves**, for every choice. -/
theorem step_look (hχ : Chooser χ) (hp : Function.Injective p) {σ : Set (Fin n)} {s : Fin n → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h1 : ¬ Outer 1 p i) (h2 : ¬ Outer (-1) p i) : Look p i (step5 χ n m col σ s p i) := by
  by_cases h : i ∈ σ
  · have st : step5 χ n m col σ s p i =
        Program.flip (s i) (rule5By χ (fl (s i) p i) (globalView col (fl (s i) p) i)) := by
      rw [← dest5 (hs i)]; exact ite_eq_left h
    have hq := fl_inj (hs i) hp
    have back : ∀ {o}, Outer o (fl (s i) p) i → Outer (o * s i) p i := fun {o} h => by
      have := outer_fl (hs i) h
      have e : fl (s i) (fl (s i) p) = p := by funext j; exact Program.flip_flip (hs i) _
      rwa [e] at this
    have hT : ¬ (LeftTerm (fl (s i) p i) ((globalView col (fl (s i) p) i).image Prod.fst) ∨
        RightTerm (fl (s i) p i) ((globalView col (fl (s i) p) i).image Prod.fst)) := by
      rw [(term_iff hq).1, (term_iff hq).2]
      rintro (h | h) <;> have := back h <;> rcases hs i with e | e <;> rw [e] at this
      · exact h2 (by simpa using this)
      · exact h1 (by simpa using this)
      · exact h1 (by simpa using this)
      · exact h2 (by simpa using this)
    rw [st]
    unfold rule5By
    rw [ite_eq_right hT]
    exact look_back (hs i) (look5 (col i).pos hq hχ hT)
  · exact .stay (ite_eq_right h)

theorem run_look {σ : RoundSchedule (Fin n)} {p : ℕ → Config n} (hχ : Chooser χ) (hr : Run (step5 χ) col σ p) (t : ℕ)
    (h1 : ¬ Outer 1 (p t) i) (h2 : ¬ Outer (-1) (p t) i) : Look (p t) i (p (t + 1) i) := by
  obtain ⟨s, hs, e⟩ := hr.step t
  rw [e]; exact step_look hχ (hr.inj t) hs h1 h2

/-- **One sink from the top level is not steep**: if `i` makes a short move down from the level of `c`, its new place is less deep below `c` than it is
away from the column of `c`; so it is not twice as deep. -/
theorem sunk_not_steep {c : Fin n} (h : Sunk p i x) (hc : p c 0 ≠ p i 0) : 2 * (p i 1 - x 1) < |p c 0 - x 0| := by
  obtain ⟨h1, h2⟩ := h c hc
  have h3 := abs_sub_le (p c 0) (x 0) (p i 0)
  linarith

/-- **Whoever is fooled by the level `L` does not see an end that is lower.** -/
theorem fooled_hides {w a : Fin n} {L o : ℝ} (h : Fooled p w L) (ho : o = 1 ∨ o = -1) (ha : Outer o p a) (hl : p a 1 < L) :
    a ≠ w ∧ ¬ SeesOpaque p w a := by
  obtain ⟨b, -, -, b3, b4, b5⟩ := h o ho
  have h1 := ha.le b
  have hw : a ≠ w := fun h => by rw [h] at h1; linarith
  refine ⟨hw, fun hv => ?_⟩
  rcases b5 a hw hv with h | ⟨-, h⟩ <;> linarith

end Moves

/-! ## An end that goes inside goes down -/

section Inside

variable {n m : ℕ} {q p : Config n} {col : Fin n → Fin m} {χ : Choice} {o : ℝ} {e : Fin n}

theorem inside_low (hm : 0 < m) {a b : P} (hab : a 0 < b 0) (ha : a 1 = q e 1) (ho : o = 1 ∨ o = -1) :
    endDest3 a b (q e) (globalView col q e) ((globalView col q e).image Prod.fst) o = q e ∨
      endDest3 a b (q e) (globalView col q e) ((globalView col q e).image Prod.fst) o 1 < q e 1 := by
  unfold endDest3
  split_ifs with d
  · obtain ⟨f1, f2, -⟩ := freeIdx_spec (E := chart (viewAt a b (q e) (globalView col q e))) hm o
    obtain ⟨-, g2, -, -⟩ := go_spec (D := viewAt a b (q e) (globalView col q e)) hm (z := q e)
      ((globalView col q e).image Prod.fst) hab (target_grid hm ho f1 f2.le)
    right; rw [← ha]; exact g2
  · exact Or.inl rfl

/-- **An end does not go inwards, or it goes down**, in its frame. -/
theorem end_low (hm : 0 < m) (hq : Function.Injective q) (hS : ((globalView col q e).image Prod.fst).Nonempty) :
    (LeftTerm (q e) ((globalView col q e).image Prod.fst) →
      endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0 ≤ q e 0 ∨
        endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 1 < q e 1) ∧
    (¬ LeftTerm (q e) ((globalView col q e).image Prod.fst) → RightTerm (q e) ((globalView col q e).image Prod.fst) →
      q e 0 ≤ endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0 ∨
        endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 1 < q e 1) := by
  have hz := Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst)
  have hc : 2 ≤ (insert (q e) ((globalView col q e).image Prod.fst)).card := by
    rw [Finset.card_insert_of_notMem (own_not hq)]
    have := hS.card_pos
    omega
  have hh := Distinct.le_highOf hz fun y : P => y 1
  simp only at hh
  have hL := farL_far hz hc
  have hR := farR_far hz hc
  have e1 : farL (insert (q e) ((globalView col q e).image Prod.fst)) 1 =
    highOf (insert (q e) ((globalView col q e).image Prod.fst)) fun q => q 1 := by simp [farL]
  have e2 : farR (insert (q e) ((globalView col q e).image Prod.fst)) 1 =
    highOf (insert (q e) ((globalView col q e).image Prod.fst)) fun q => q 1 := by simp [farR]
  rw [e1] at hL
  rw [e2] at hR
  constructor
  · intro h
    unfold endRule5
    rw [ite_eq_left h, ite_eq_left h]
    by_cases hs : (∀ y ∈ (globalView col q e).image Prod.fst, y 0 ≠ q e 0) ∧
        ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1
    · rw [ite_eq_left hs]
      split_ifs
      · left; linarith
      · obtain ⟨hbS, -⟩ := right_mem hS
        have hab : q e 0 < rightEnd ((globalView col q e).image Prod.fst) 0 := by
          rcases h _ hbS with h | ⟨h, -⟩
          · exact h
          · exact absurd h (hs.1 _ hbS)
        rcases inside_low (col := col) (q := q) (e := e) hm hab rfl (Or.inr rfl) with h1 | h1
        · left; rw [h1]
        · exact Or.inr h1
    · rw [ite_eq_right hs]; left; linarith
  · intro h h'
    unfold endRule5
    rw [ite_eq_right h, ite_eq_right h]
    by_cases hs : (∀ y ∈ (globalView col q e).image Prod.fst, y 0 ≠ q e 0) ∧
        ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1
    · rw [ite_eq_left hs]
      split_ifs
      · left; linarith
      · obtain ⟨haS, -⟩ := left_mem hS
        have hab : leftEnd ((globalView col q e).image Prod.fst) 0 < q e 0 := by
          rcases h' _ haS with h | ⟨h, -⟩
          · exact h
          · exact absurd h (hs.1 _ haS)
        by_cases d : Leaves3 (leftEnd ((globalView col q e).image Prod.fst)) (q e) (q e) (globalView col q e)
            ((globalView col q e).image Prod.fst) 1
        · rcases inside_low (col := col) (q := q) (e := e) hm hab d.1 (Or.inl rfl) with h1 | h1
          · left; rw [h1]
          · exact Or.inr h1
        · left
          have h1 : endDest3 (leftEnd ((globalView col q e).image Prod.fst)) (q e) (q e) (globalView col q e)
              ((globalView col q e).image Prod.fst) 1 = q e := by unfold endDest3; rw [ite_eq_right d]
          rw [h1]
    · rw [ite_eq_right hs]; left; linarith

/-- An end that goes inwards goes down. -/
def Falls (p q : Config n) : Prop := ∀ o e, o = 1 ∨ o = -1 → Outer o p e → o * q e 0 < o * p e 0 → q e 1 < p e 1

/-- **In the fifth revision an end that goes inwards goes down**, for every choice. -/
theorem falls5 (hp : Function.Injective p) (hb : Broad p) {σ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) : Falls p (step5 χ n m col σ s p) := by
  intro o e ho he hin
  by_cases h : e ∈ σ
  swap
  · have : step5 χ n m col σ s p e = p e := ite_eq_right h
    rw [this] at hin; exact absurd hin (lt_irrefl _)
  have st : step5 χ n m col σ s p e =
      Program.flip (s e) (rule5By χ (fl (s e) p e) (globalView col (fl (s e) p) e)) := by
    rw [← dest5 (hs e)]; exact ite_eq_left h
  have hq := fl_inj (hs e) hp
  have ss : s e * s e = 1 := by rcases hs e with h | h <;> rw [h] <;> norm_num
  have h1 := outer_fl (hs e) he
  have ez : fl (s e) p e 0 = s e * p e 0 := flip_zero' _ _
  have e1 : fl (s e) p e 1 = p e 1 := flip_one' _ _
  have hT : LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst) ∨
      RightTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst) := by
    rcases (sg_mul (hs e) ho).1 with h2 | h2 <;> rw [h2] at h1
    · exact Or.inr ((term_iff hq).2.2 h1)
    · exact Or.inl ((term_iff hq).1.2 h1)
  have hS : ((globalView col (fl (s e) p) e).image Prod.fst).Nonempty := by
    have : ∃ j, j ≠ e := by
      obtain ⟨i, j, hij⟩ := id hb
      by_cases h : i = e
      · exact ⟨j, fun h' => by rw [h, h'] at hij; exact lt_irrefl _ hij⟩
      · exact ⟨i, h⟩
    obtain ⟨j, hj⟩ := this
    obtain ⟨k, hk, hv, -⟩ := Distinct.exists_sees hq hj
    exact ⟨_, mem_vis.2 ⟨k, hk, hv, rfl⟩⟩
  obtain ⟨hl, hr⟩ := end_low (col := col) (col e).pos hq hS
  rw [st, flip_zero'] at hin
  rw [st, flip_one']
  unfold rule5By at hin ⊢
  rw [ite_eq_left hT] at hin ⊢
  generalize endRule5 (fl (s e) p e) (globalView col (fl (s e) p) e) ((globalView col (fl (s e) p) e).image Prod.fst) = x at hl hr hin ⊢
  rw [ez, e1] at hl hr
  have back : p e 0 = s e * (s e * p e 0) := by linear_combination (-(p e 0)) * ss
  rcases (sg_mul (hs e) ho).1 with h2 | h2 <;> rw [h2] at h1
  · have hnl : ¬ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst) := fun h3 => by
      have h3 := (term_iff hq).1.1 h3
      obtain ⟨i, j, hij⟩ := id hb
      have a1 := h1.le i; have a2 := h1.le j; have a3 := h3.le i; have a4 := h3.le j
      have f : ∀ i, fl (s e) p i 0 = s e * p i 0 := fun i => flip_zero' _ _
      rw [f, f] at a1 a2 a3 a4
      rcases hs e with h | h <;> rw [h] at a1 a2 a3 a4 <;> linarith
    refine (hr hnl (hT.resolve_left hnl)).resolve_left fun g => ?_
    have c1 : o * (s e * x 0) = x 0 := by rw [← mul_assoc, h2, one_mul]
    have c2 : o * p e 0 = s e * p e 0 := by
      rw [back, ← mul_assoc, h2, one_mul]; linear_combination (-(s e * p e 0)) * ss
    rw [c1, c2] at hin; linarith
  · refine (hl ((term_iff hq).1.2 h1)).resolve_left fun g => ?_
    have c1 : o * (s e * x 0) = -x 0 := by rw [← mul_assoc, h2]; ring
    have c2 : o * p e 0 = -(s e * p e 0) := by
      rw [back, ← mul_assoc, h2]; linear_combination (s e * p e 0) * ss
    rw [c1, c2] at hin; linarith

theorem run_falls {σ : RoundSchedule (Fin n)} {p : ℕ → Config n} (hr : Run (step5 χ) col σ p) (t : ℕ) (hb : Broad (p t)) :
    Falls (p t) (p (t + 1)) := by
  obtain ⟨s, hs, e⟩ := hr.step t
  rw [e]; exact falls5 (hr.inj t) hb hs

end Inside

/-! ## Two turns next to each other -/

section Turns

variable {n : ℕ} {p : ℕ → Config n} {σ : RoundSchedule (Fin n)} {o : ℝ} {x r r' T : ℕ}

theorem down_ind {R : ℕ → Prop} (h0 : R r') (hs : ∀ s, r ≤ s → s < r' → R (s + 1) → R s) : ∀ s, r ≤ s → s ≤ r' → R s := by
  have : ∀ d s, r' - s = d → r ≤ s → s ≤ r' → R s := by
    intro d
    induction d with
    | zero => intro s h1 h2 h3; rw [show s = r' by omega]; exact h0
    | succ d ih => intro s h1 h2 h3; exact hs s h2 (by omega) (ih (s + 1) (by omega) (by omega) (by omega))
  exact fun s => this _ s rfl

/-- **Steep behind the circle.**  The end `b` sees only robots of the circle over itself and `c'`, and `w` is a lower robot that `b` would see under a slope of at
most `d / g`, not more than `1 / 2`.  Then `w` is at least twice as deep as it is nearer to `b` than the column of `c'`. -/
theorem steep_behind {q : Config n} {b c' w : Fin n} {d g : ℝ} (hq : Function.Injective q) (ho : o = 1 ∨ o = -1)
    (hx : o * q b 0 < o * q c' 0) (hA : AllOn q b b c') (hw : w ≠ b) (hl : q w 1 < q b 1) (hd : 0 < d) (hg : 0 < g) (hf : 2 * d ≤ g)
    (hs : (q b 1 - q w 1) * g ≤ d * (o * q w 0 - o * q b 0)) : 2 * (o * q c' 0 - o * q w 0) ≤ q b 1 - q w 1 := by
  obtain ⟨v, v1, v2, t, t0, t1, e0, e1⟩ := Distinct.exists_sees hq (i := b) (j := w) hw
  have hCv := hA.2 v v1 v2
  have e1' : q b 1 - q v 1 = t * (q b 1 - q w 1) := by linear_combination -e1
  have e0' : o * q v 0 - o * q b 0 = t * (o * q w 0 - o * q b 0) := by linear_combination o * e0
  have y0 : 0 < q b 1 - q v 1 := by rw [e1']; exact mul_pos t0 (by linarith)
  have u4 := FiveRelays.circ_between (neg_side ho) (by linarith) hCv (by linarith)
  have oo : o * o = 1 := by rcases ho with rfl | rfl <;> norm_num
  have circ : (q b 1 - q v 1) ^ 2 = (o * q v 0 - o * q b 0) * (o * q c' 0 - o * q v 0) := by
    unfold OnCirc midX radius at hCv
    rw [div_pow, sq_abs] at hCv
    linear_combination hCv + (q v 0 - q b 0) * (q v 0 - q c' 0) * oo
  -- the numbers alone
  have W0 : 0 < o * q w 0 - o * q b 0 := by
    by_contra h
    have h1 := mul_pos (show 0 < q b 1 - q w 1 by linarith) hg
    have h2 := mul_nonneg hd.le (neg_nonneg.2 (not_lt.1 h))
    linarith
  have hD : o * q c' 0 - o * q w 0 = (o * q c' 0 - o * q v 0) - (1 - t) * (o * q w 0 - o * q b 0) := by linear_combination e0'
  have Y0 : 0 < q b 1 - q w 1 := by linarith
  rw [hD]
  generalize o * q c' 0 - o * q v 0 = F at circ
  have F0 : 0 < F := by
    by_contra h
    have h1 := mul_nonneg (mul_pos t0 W0).le (neg_nonneg.2 (not_lt.1 h))
    rw [e0'] at circ
    have h2 := pow_pos y0 2
    linarith
  generalize q b 1 - q w 1 = Y at *
  generalize o * q w 0 - o * q b 0 = X at *
  rw [e0', e1'] at circ
  have h1 : 2 * Y ≤ X := by
    have h2 := mul_le_mul_of_nonneg_right hf W0.le
    refine le_of_mul_le_mul_right (a := g) ?_ hg
    linarith
  -- `t Y ^ 2 = X F`, so `2 F ≤ t Y`
  have h3 : t * Y ^ 2 = X * F := by
    have : t * (t * Y ^ 2) = t * (X * F) := by linear_combination circ
    exact mul_left_cancel₀ t0.ne' this
  have h4 : 2 * F ≤ t * Y := by
    have h5 := mul_le_mul_of_nonneg_right h1 F0.le
    refine le_of_mul_le_mul_right (a := Y) ?_ Y0
    linarith
  have h6 : t * Y ≤ 1 * Y := mul_le_mul_of_nonneg_right t1 Y0.le
  have h7 := mul_nonneg (show 0 ≤ 1 - t by linarith) W0.le
  linarith

set_option maxHeartbeats 1000000 in
/-- **Two turns next to each other need an empty highest level, or a move of a low robot at or beyond the column of the partner `c'`,
or a move of a fooled robot**: one of these three, for every step rule whose robots look and whose ends fall.  The end `e` of the side `o`
goes inside in round `r`, the end `b` of the other side in round `r'`, with the partner `c'`, and no end goes inside between.  Then the
highest level is empty in round `r'`; or in a round `s` with `r ≤ s < r'` a low robot that is no end and not nearer to the side of `b` than `c'` moved; or
in such a round a low robot `w` on the side of `b` of `c'`, no end, moved while the outermost robots in its sight, on both sides, were on the highest level. -/
theorem two_turns (H : Rounds5 σ p x T) (hW : ∀ s, x ≤ s → s < T → Wide (p s) (p (s + 1)))
    (hK : ∀ s i, ¬ Outer 1 (p s) i → ¬ Outer (-1) (p s) i → Look (p s) i (p (s + 1) i))
    (hG : ∀ s, x ≤ s → s < T → Falls (p s) (p (s + 1))) (ho : o = 1 ∨ o = -1)
    (hx : x ≤ r) (hrr : r < r') (hr' : r' < T)
    (h : DepartsAt o (p r) (p (r + 1))) (h' : DepartsAt (-o) (p r') (p (r' + 1)))
    (hd : ∀ s, r < s → s < r' → ¬ Departure (p s) (p (s + 1))) :
    ∃ e b c', Outer o (p r) e ∧ Outer (-o) (p r') b ∧ c' ≠ b ∧ p r' c' 1 = p r' b 1 ∧ AllOn (p r') b b c' ∧
      ((∀ i, p r' i 1 < p r e 1) ∨
      (∃ s i, r ≤ s ∧ s < r' ∧ ¬ Outer 1 (p s) i ∧ ¬ Outer (-1) (p s) i ∧ p (s + 1) i ≠ p s i ∧ p s i 1 < p r e 1 ∧
        o * p r' c' 0 ≤ o * p s i 0) ∨
      ∃ s w, r ≤ s ∧ s < r' ∧ ¬ Outer 1 (p s) w ∧ ¬ Outer (-1) (p s) w ∧ p (s + 1) w ≠ p s w ∧ p s w 1 < p r e 1 ∧
        o * p s w 0 < o * p r' c' 0 ∧ Fooled (p s) w (p r e 1)) := by
  have hno : -o = 1 ∨ -o = -1 := neg_side ho
  have hbr : Broad (p r) := H.broad r hx (by omega)
  have sides : ∀ {s i}, ¬ Outer o (p s) i → ¬ Outer (-o) (p s) i → ¬ Outer 1 (p s) i ∧ ¬ Outer (-1) (p s) i := fun h1 h2 => by
    rcases ho with rfl | rfl
    · exact ⟨h1, h2⟩
    · rw [neg_neg] at h2; exact ⟨h2, h1⟩
  obtain ⟨e, c, he, hov, hce, hcx, hxe, hcl, hA⟩ := departs_view H ho hx (by omega) h
  have htop : ∀ i, p r i 1 ≤ p r e 1 := fun i => not_lt.1 fun h => hov ⟨i, h⟩
  obtain ⟨b, hb, hbo⟩ := low_or (H.inj r) hbr (H.level r hx (by omega)) ho (departs_top H ho hx (by omega) h)
  have hbl : p r b 1 < p r e 1 := by obtain ⟨j, hj⟩ := id hbo; exact hj.trans_le (htop j)
  obtain ⟨k, hk, hck, hs⟩ := shade (H.inj r) ho he (hcx.trans hxe) hA hbl
  have hfall : p (r + 1) e 1 < p r e 1 := hG r hx (by omega) o e ho he hxe
  -- the end of the side `o` is low from round `r + 1` to round `r'`
  have hlow : ∀ s, r + 1 ≤ s → s ≤ r' → Low o (p s) := by
    refine down_ind ?_ fun s h1 h2 h3 => ?_
    · have := low_or (H.inj r') (H.broad r' (by omega) (by omega)) (H.level r' (by omega) (by omega)) hno
        (departs_top H hno (by omega) hr' h')
      rwa [neg_neg] at this
    · by_contra hl
      refine top_stays (H.round s) (H.inj s) (H.broad s (by omega) (by omega)) (H.level s (by omega) (by omega)) ho hl
        (fun hD => ?_) h3
      obtain ⟨a, ha, h4⟩ := hD
      exact hd s (by omega) (by omega) ⟨o, a, ho, ha, h4⟩
  -- the end `b` from round `r` to round `r'`
  have inv : ∀ s, r + 1 ≤ s → s ≤ r' → (∀ i, p s i 1 ≤ p r e 1) ∧ Outer (-o) (p s) b ∧
      2 * (p s b 1 - p r b 1) ≤ -o * p s b 0 - -o * p r b 0 := by
    intro s hs1
    induction s, hs1 using Nat.le_induction with
    | base =>
      intro _
      exact ⟨top_mono (H.round r) (H.sharp r) hbr htop, over_outer (H.round r) hbr hno hb hbo,
        hW r hx (by omega) (-o) b hno hb (over_up (H.round r) hbr hno hb hbo).1⟩
    | succ s hs1 ih =>
      intro hs2
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      have hbs : Broad (p s) := H.broad s (by omega) (by omega)
      have hD := hd s (by omega) (by omega)
      have := hW s (by omega) (by omega) (-o) b hno i2 (not_departs hD hno i2)
      exact ⟨top_mono (H.round s) (H.sharp s) hbs i1, (H.round s).outer hbs hD hno i2, by linarith⟩
  have tops : ∀ s, r ≤ s → s ≤ r' → ∀ i, p s i 1 ≤ p r e 1 := fun s h1 h2 => by
    rcases h1.eq_or_lt with rfl | h1
    · exact htop
    · exact (inv s h1 h2).1
  have outb : ∀ s, r ≤ s → s ≤ r' → Outer (-o) (p s) b := fun s h1 h2 => by
    rcases h1.eq_or_lt with rfl | h1
    · exact hb
    · exact (inv s h1 h2).2.1
  obtain ⟨b', c', hb', hov', hcb', h1, h2, hcl', hA'⟩ := departs_view H hno (by omega) hr' h'
  obtain rfl := outer_unique hb' (outb r' hrr.le le_rfl)
  refine ⟨e, b', c', he, hb', hcb', hcl', hA', ?_⟩
  by_cases hT : ∀ i, p r' i 1 < p r e 1
  · exact Or.inl hT
  refine Or.inr ?_
  push Not at hT
  obtain ⟨j0, hj0⟩ := hT
  have hbt : p r' b' 1 = p r e 1 := le_antisymm (tops r' hrr.le le_rfl b') (hj0.trans (not_lt.1 fun h => hov' ⟨j0, h⟩))
  by_contra hno'
  have N2 : ∀ s i, r ≤ s → s < r' → ¬ Outer 1 (p s) i → ¬ Outer (-1) (p s) i → p s i 1 < p r e 1 →
      o * p r' c' 0 ≤ o * p s i 0 → p (s + 1) i = p s i := fun s i a1 a2 a3 a4 a5 a6 =>
    by_contra fun a7 => hno' (Or.inl ⟨s, i, a1, a2, a3, a4, a7, a5, a6⟩)
  have N3 : ∀ s w, r ≤ s → s < r' → ¬ Outer 1 (p s) w → ¬ Outer (-1) (p s) w → p (s + 1) w ≠ p s w → p s w 1 < p r e 1 →
      o * p s w 0 < o * p r' c' 0 → ¬ Fooled (p s) w (p r e 1) := fun s w a1 a2 a3 a4 a5 a6 a7 a8 =>
    hno' (Or.inr ⟨s, w, a1, a2, a3, a4, a5, a6, a7, a8⟩)
  clear hno'
  -- the end `b` goes outwards
  have hB : ∀ s, r ≤ s → s ≤ r' → o * p r' b' 0 ≤ o * p s b' 0 := down_ind le_rfl fun s a1 a2 a3 => by
    refine a3.trans ?_
    rcases a1.eq_or_lt with rfl | a1
    · linarith [(over_up (H.round r) hbr hno hb hbo).1]
    · linarith [not_departs (hd s a1 a2) hno (outb s a1.le a2.le)]
  have top' : ∀ s i, r ≤ s → s < r' → ¬ Outer 1 (p s) i → ¬ Outer (-1) (p s) i →
      p (s + 1) i = p s i ∨ p (s + 1) i 1 < p r e 1 := fun s i a1 a2 a3 a4 => by
    by_cases a5 : p (s + 1) i = p s i
    · exact Or.inl a5
    refine Or.inr ?_
    cases hK s i a3 a4 with
    | stay h => exact absurd h a5
    | row _ h1 _ => exact h1.trans_le (tops s a1 a2.le i)
    | under M m1 m2 _ hF _ =>
      obtain ⟨a, -, -, a6, -, -⟩ := hF 1 (Or.inl rfl)
      exact m2.trans_le (by rw [← a6]; exact tops s a1 a2.le a)
  -- the partner `c'` stands still
  have hC : ∀ s, r ≤ s → s ≤ r' → p s c' = p r' c' := down_ind rfl fun s a1 a2 a3 => by
    have y1 : p (s + 1) c' 1 = p r e 1 := by rw [a3, hcl', hbt]
    by_cases o1 : Outer o (p s) c'
    · exfalso
      rcases a1.eq_or_lt with rfl | a1
      · rw [outer_unique o1 he] at y1; linarith
      · have o2 := (H.round s).outer (H.broad s (by omega) (by omega)) (hd s a1 a2) ho o1
        obtain ⟨a, a4, j, a5⟩ := hlow (s + 1) (by omega) (by omega)
        rw [outer_unique a4 o2, y1] at a5
        linarith [tops (s + 1) (by omega) (by omega) j]
    by_cases o2 : Outer (-o) (p s) c'
    · exact absurd (outer_unique o2 (outb s a1 a2.le)) hcb'
    obtain ⟨a4, a5⟩ := sides o1 o2
    rcases top' s c' a1 a2 a4 a5 with h | h
    · rw [← h, a3]
    · linarith
  have hce' : c' ≠ e := fun h => by
    have := hC (r + 1) (by omega) (by omega)
    have h9 : p (r + 1) c' 1 = p r e 1 := by rw [this, hcl', hbt]
    rw [h] at h9; linarith
  have hcc : o * p r' c' 0 ≤ o * p r c 0 := by
    have := row_partner (H.inj r) hA hce' (by rw [hC r le_rfl hrr.le, hcl', hbt]) (he.le c')
    rwa [hC r le_rfl hrr.le] at this
  have hBC : o * p r' b' 0 < o * p r' c' 0 := by linarith
  -- the low robot `l` that `b` would see under the least slope
  obtain ⟨a, ha, hao⟩ := hlow r' (by omega) le_rfl
  have hal : p r' a 1 < p r e 1 := by obtain ⟨j, hj⟩ := id hao; exact hj.trans_le (tops r' hrr.le le_rfl j)
  obtain ⟨l, hl, hm⟩ := (Finset.univ.filter fun i => p r' i 1 < p r e 1 ∧ o * p r' c' 0 ≤ o * p r' i 0).exists_min_image
    (fun i => (p r e 1 - p r' i 1) / (o * p r' i 0 - o * p r' b' 0)) ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hal, ha.le c'⟩⟩
  obtain ⟨-, l1, l2⟩ := Finset.mem_filter.1 hl
  replace hm : ∀ i, p r' i 1 < p r e 1 → o * p r' c' 0 ≤ o * p r' i 0 →
      (p r e 1 - p r' l 1) * (o * p r' i 0 - o * p r' b' 0) ≤ (p r e 1 - p r' i 1) * (o * p r' l 0 - o * p r' b' 0) := fun i i1 i2 => by
    have := hm i (Finset.mem_filter.2 ⟨Finset.mem_univ _, i1, i2⟩)
    rwa [div_le_div_iff₀ (by linarith) (by linarith)] at this
  obtain ⟨dl, hdl⟩ : ∃ d, d = p r e 1 - p r' l 1 := ⟨_, rfl⟩
  obtain ⟨wl, hwl⟩ : ∃ w, w = o * p r' l 0 - o * p r' b' 0 := ⟨_, rfl⟩
  rw [← hdl, ← hwl] at hm
  have dl0 : 0 < dl := by linarith
  have wl0 : 0 < wl := by linarith
  -- all low robots beyond `c'` are on or below the way from `b` to `l`, in every round
  have hI : ∀ s, r ≤ s → s ≤ r' → ∀ i, i ≠ b' → p s i 1 < p r e 1 → o * p r' c' 0 ≤ o * p s i 0 →
      dl * (o * p s i 0 - o * p r' b' 0) ≤ (p r e 1 - p s i 1) * wl := by
    refine down_ind (fun i _ => hm i) fun s a1 a2 ih i i0 i1 i2 => ?_
    by_cases o1 : Outer o (p s) i
    · rcases a1.eq_or_lt with rfl | a1
      · rw [outer_unique o1 he] at i1; exact absurd i1 (lt_irrefl _)
      have hbs : Broad (p s) := H.broad s (by omega) (by omega)
      have hD := hd s a1 a2
      have o2 := (H.round s).outer hbs hD ho o1
      have x1 := not_departs hD ho o1
      have x2 := ((H.round s).end_up hbs hD ho o1).2.1
      obtain ⟨a', a4, j, a5⟩ := hlow (s + 1) (by omega) (by omega)
      rw [outer_unique a4 o2] at a5
      have x3 := ih i i0 (a5.trans_le (tops (s + 1) (by omega) (by omega) j)) (i2.trans x1)
      have x4 : dl * (o * p s i 0 - o * p r' b' 0) ≤ dl * (o * p (s + 1) i 0 - o * p r' b' 0) :=
        mul_le_mul_of_nonneg_left (by linarith) dl0.le
      have x5 : (p r e 1 - p (s + 1) i 1) * wl ≤ (p r e 1 - p s i 1) * wl := mul_le_mul_of_nonneg_right (by linarith) wl0.le
      linarith
    · obtain ⟨a4, a5⟩ := sides o1 fun o2 => i0 (outer_unique o2 (outb s a1 a2.le))
      have := N2 s i a1 a2 a4 a5 i1 i2
      have h3 := ih i i0
      rw [this] at h3
      exact h3 i1 i2
  -- this way is flat
  have hkb : k ≠ b' := fun h => by have := hb.le c; rw [h] at hck; linarith
  have pk : 0 < o * p r e 0 - o * p r k 0 := by
    rcases he k (fun h => by rw [h] at hk; exact lt_irrefl _ hk) with h | ⟨-, h⟩ <;> linarith
  have kI := hI r le_rfl hrr.le k hkb hk (by linarith)
  have flat : 2 * dl ≤ wl := by
    have g1 := hs b' hbl
    have g2 := hb.le k
    have g3 : (p r e 1 - p r k 1) * (o * p r e 0 - o * p r k 0) ≤ (p r e 1 - p r k 1) * (o * p r e 0 - o * p r b' 0) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have g4 := le_of_mul_le_mul_right (g3.trans g1) pk
    have g5 := (inv r' (by omega) le_rfl).2.2
    rw [hbt] at g5
    have g6 : 2 * (p r e 1 - p r k 1) ≤ o * p r k 0 - o * p r' b' 0 := by linarith
    have g7 := mul_le_mul_of_nonneg_right g6 wl0.le
    refine le_of_mul_le_mul_right (a := o * p r k 0 - o * p r' b' 0) ?_ (by linarith)
    linarith
  -- the robots on the side of `b` that are low, and on this way or above it
  let U : ℕ → Fin n → Prop := fun s i => i ≠ b' ∧ p s i 1 < p r e 1 ∧ o * p s i 0 < o * p r' c' 0 ∧
    (p r e 1 - p s i 1) * wl ≤ dl * (o * p s i 0 - o * p r' b' 0)
  have hU0 : ∀ i, ¬ U r i := fun i ⟨_, i1, i2, i3⟩ => by
    have g1 := hs i i1
    have g2 : (p r e 1 - p r k 1) * (o * p r e 0 - o * p r k 0) ≤ (p r e 1 - p r k 1) * (o * p r e 0 - o * p r i 0) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have g3 := le_of_mul_le_mul_right (g2.trans g1) pk
    have g4 := mul_le_mul_of_nonneg_right g3 wl0.le
    have g5 := mul_lt_mul_of_pos_left (show o * p r i 0 - o * p r' b' 0 < o * p r k 0 - o * p r' b' 0 by linarith) dl0
    linarith
  -- what a low robot on the side of `b` sees when it moves
  have key : ∀ s, r ≤ s → s < r' → ∀ i, ¬ Outer 1 (p s) i → ¬ Outer (-1) (p s) i → p s i 1 < p r e 1 →
      o * p s i 0 < o * p r' c' 0 → p (s + 1) i ≠ p s i →
      ∃ A, A ≠ b' ∧ p s A 1 < p r e 1 ∧ o * p s i 0 < o * p s A 0 ∧ o * p (s + 1) i 0 < o * p s A 0 ∧ p s i 1 ≤ p s A 1 ∧
        p (s + 1) i 1 < p s A 1 := by
    intro s a1 a2 i a3 a4 i1 i2 i3
    have cs := hC s a1 a2.le
    cases hK s i a3 a4 with
    | stay h => exact absurd h i3
    | row h _ _ =>
      exfalso
      obtain ⟨v, v1, v2, t, t0, t1, -, e1⟩ := Distinct.exists_sees (H.inj s) (i := i) (j := c')
        fun h => by rw [← h, cs] at i2; exact lt_irrefl _ i2
      rw [cs, hcl', hbt] at e1
      have := mul_pos t0 (show 0 < p r e 1 - p s i 1 by linarith)
      linarith [h v v1 v2]
    | under M m1 m2 _ hF hx' =>
      obtain ⟨A, A1, A2, A3, A4, A5⟩ := hF o ho
      have A6 := hx' o ho A A1 A2 fun j j1 j2 => by
        rcases A5 j j1 j2 with h | ⟨h, -⟩
        · exact h.le
        · rw [h]
      have hM : M ≠ p r e 1 := fun h => N3 s i a1 a2 a3 a4 i3 i1 i2 (h ▸ hF)
      have hM' : p s A 1 < p r e 1 := lt_of_le_of_ne (tops s a1 a2.le A) (by rw [A3]; exact hM)
      refine ⟨A, fun h => ?_, hM', A4, A6, by rw [A3]; exact m1, by rw [A3]; exact m2⟩
      have := (outb s a1 a2.le).le i
      rw [h] at A4; linarith
  -- the one of them that is nearest to `c'` stands still
  have still : ∀ s, r ≤ s → s < r' → ∀ i, U s i → (∀ j, U s j → o * p s j 0 ≤ o * p s i 0) → p (s + 1) i = p s i := by
    rintro s a1 a2 i ⟨i0, i1, i2, i3⟩ hmax
    by_contra i4
    obtain ⟨a3, a4⟩ := sides (fun o1 : Outer o (p s) i => by
      have := o1.le c'; rw [hC s a1 a2.le] at this; linarith) fun o2 => i0 (outer_unique o2 (outb s a1 a2.le))
    obtain ⟨A, A0, A1, A2, -, A3, -⟩ := key s a1 a2 i a3 a4 i1 i2 i4
    have g1 := mul_le_mul_of_nonneg_right (show p r e 1 - p s A 1 ≤ p r e 1 - p s i 1 by linarith) wl0.le
    have g2 := mul_lt_mul_of_pos_left (show o * p s i 0 - o * p r' b' 0 < o * p s A 0 - o * p r' b' 0 by linarith) dl0
    rcases lt_or_ge (o * p s A 0) (o * p r' c' 0) with h | h
    · exact absurd (hmax A ⟨A0, A1, h, by linarith⟩) (not_le.2 A2)
    · linarith [hI s a1 a2.le A A0 A1 h]
  have keep : ∀ M s0, r ≤ s0 → (∃ i, U s0 i ∧ M ≤ o * p s0 i 0) → ∀ s, s0 ≤ s → s ≤ r' → ∃ i, U s i ∧ M ≤ o * p s i 0 := by
    intro M s0 hs0 h0 s h1
    induction s, h1 using Nat.le_induction with
    | base => exact fun _ => h0
    | succ s h1 ih =>
      intro h2
      obtain ⟨i, i1, i2⟩ := ih (by omega)
      obtain ⟨j, hj, hjm⟩ := (Finset.univ.filter fun i => U s i).exists_max_image (fun i => o * p s i 0)
        ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, i1⟩⟩
      have hj := (Finset.mem_filter.1 hj).2
      have hst := still s (by omega) (by omega) j hj fun i hi => hjm i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
      refine ⟨j, ?_, ?_⟩
      · show _ ∧ _ ∧ _ ∧ _
        rw [hst]; exact hj
      · rw [hst]; exact i2.trans (hjm i (Finset.mem_filter.2 ⟨Finset.mem_univ _, i1⟩))
  -- there is one in round `r'`: the first robot on the way from `b` to `l`
  have hne : ∃ u, U r' u := by
    obtain ⟨u, u1, u2, t, t0, t1, e0, e1⟩ := Distinct.exists_sees (H.inj r') (i := b') (j := l)
      fun h => by rw [h, hbt] at l1; exact lt_irrefl _ l1
    rw [hbt] at e1
    have e1' : p r e 1 - p r' u 1 = t * dl := by rw [hdl]; linear_combination -e1
    have e0' : o * p r' u 0 - o * p r' b' 0 = t * wl := by rw [hwl]; linear_combination o * e0
    have u3 : p r' u 1 < p r e 1 := by linarith [mul_pos t0 dl0]
    have u4 := FiveRelays.circ_between hno (h1.trans h2) (hA'.2 u u1 u2) (by rw [hbt]; exact u3)
    refine ⟨u, u1, u3, by linarith, ?_⟩
    rw [e1', e0']; exact le_of_eq (by ring)
  obtain ⟨u, hu⟩ := hne
  obtain ⟨w, hw, hwm⟩ := (Finset.univ.filter fun i => U r' i).exists_max_image (fun i => o * p r' i 0)
    ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩⟩
  obtain ⟨w0, w1, w2, w3⟩ := (Finset.mem_filter.1 hw).2
  -- it is steep
  have steep' : 2 * (o * p r' c' 0 - o * p r' w 0) ≤ p r e 1 - p r' w 1 := by
    have := steep_behind (H.inj r') ho hBC hA' w0 (by rw [hbt]; exact w1) dl0 wl0 flat (by rw [hbt]; exact w3)
    rwa [hbt] at this
  -- its last move
  obtain ⟨s, a1, a2, a3, a4⟩ : ∃ s, r ≤ s ∧ s < r' ∧ p (s + 1) w = p r' w ∧ p s w ≠ p r' w := by
    by_contra hno'
    push Not at hno'
    have := down_ind (R := fun s => p s w = p r' w) (r := r) rfl (fun s b1 b2 b3 => hno' s b1 b2 b3) r le_rfl hrr.le
    refine hU0 w ?_
    show _ ∧ _ ∧ _ ∧ _
    rw [this]; exact ⟨w0, w1, w2, w3⟩
  have hmv : p (s + 1) w ≠ p s w := by rw [a3]; exact a4.symm
  have o1 : ¬ Outer o (p s) w := fun o1 => by
    rcases a1.eq_or_lt with rfl | a1
    · rw [outer_unique o1 he] at a3
      rw [outer_unique o1 he, ← a3] at w2; linarith
    · have := ((H.round s).outer (H.broad s (by omega) (by omega)) (hd s a1 a2) ho o1).le c'
      rw [a3, hC (s + 1) (by omega) (by omega)] at this; linarith
  obtain ⟨a5, a6⟩ := sides o1 fun o2 => w0 (outer_unique o2 (outb s a1 a2.le))
  have hcw : c' ≠ w := fun h => by rw [h] at w2; exact lt_irrefl _ w2
  rcases (tops s a1 a2.le w).lt_or_eq with yl | yl
  · rcases lt_or_ge (o * p s w 0) (o * p r' c' 0) with xl | xl
    swap
    · exact hmv (N2 s w a1 a2 a5 a6 yl xl)
    obtain ⟨A, A0, A1, -, A2, -, A3⟩ := key s a1 a2 w a5 a6 yl xl hmv
    rw [a3] at A2 A3
    have g1 := mul_lt_mul_of_pos_right (show p r e 1 - p s A 1 < p r e 1 - p r' w 1 by linarith) wl0
    have g2 := mul_lt_mul_of_pos_left (show o * p r' w 0 - o * p r' b' 0 < o * p s A 0 - o * p r' b' 0 by linarith) dl0
    rcases lt_or_ge (o * p s A 0) (o * p r' c' 0) with h | h
    · obtain ⟨i, i1, i2⟩ := keep _ s a1 ⟨A, ⟨A0, A1, h, by linarith⟩, le_rfl⟩ r' a2.le le_rfl
      linarith [hwm i (Finset.mem_filter.2 ⟨Finset.mem_univ _, i1⟩)]
    · linarith [hI s a1 a2.le A A0 A1 h]
  · have hS : Sunk (p s) w (p (s + 1) w) := by
      cases hK s w a5 a6 with
      | stay h => exact absurd h hmv
      | row _ _ hS => exact hS
      | under M m1 _ hS hF _ =>
        obtain ⟨A, -, -, A3, -, -⟩ := hF 1 (Or.inl rfl)
        exact hS (le_antisymm m1 (by rw [← A3, yl]; exact tops s a1 a2.le A))
    have cs := hC s a1 a2.le
    have := sunk_not_steep hS (c := c') fun h => hcw (H.inj s (P_ext h (by rw [cs, hcl', hbt, yl])))
    rw [cs, a3, yl] at this
    have e : |p r' c' 0 - p r' w 0| = o * p r' c' 0 - o * p r' w 0 := by
      rcases ho with rfl | rfl
      · rw [abs_of_pos (by linarith)]; ring
      · rw [abs_of_neg (by linarith)]; ring
    rw [e] at this
    linarith

end Turns

/-! ## Runs of the fifth revision -/

section Fifth

variable {n m : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {p : ℕ → Config n} {χ : Choice}

/-- **Two turns next to each other in a run of the fifth revision**, for every choice (`two_turns`): the highest level was left by all robots; or, in a
round `s` with `r ≤ s < r'` (round `r` counts), a low robot that is no end moved, not nearer to the side of `b` than the second partner `c'`; or in such a round
a low robot `w` that is no end moved on the side of `b` of `c'`, while on both sides the outermost robots in its sight were on the highest level.  Then `w` did not see any end that was
lower. -/
theorem run5_two_turns (hχ : Chooser χ) (hr : Run (step5 χ) col σ p) {x r r' T : ℕ} (hb : Broad (p x))
    (hL : ∀ r, x ≤ r → r < T → ¬ Level (p r)) {o : ℝ} (ho : o = 1 ∨ o = -1) (hx : x ≤ r) (hrr : r < r') (hr' : r' < T)
    (h : DepartsAt o (p r) (p (r + 1))) (h' : DepartsAt (-o) (p r') (p (r' + 1)))
    (hd : ∀ s, r < s → s < r' → ¬ Departure (p s) (p (s + 1))) :
    ∃ e b c', Outer o (p r) e ∧ Outer (-o) (p r') b ∧ c' ≠ b ∧ p r' c' 1 = p r' b 1 ∧ AllOn (p r') b b c' ∧
      ((∀ i, p r' i 1 < p r e 1) ∨
      (∃ s i, r ≤ s ∧ s < r' ∧ ¬ Outer 1 (p s) i ∧ ¬ Outer (-1) (p s) i ∧ p (s + 1) i ≠ p s i ∧ p s i 1 < p r e 1 ∧
        o * p r' c' 0 ≤ o * p s i 0) ∨
      ∃ s w, r ≤ s ∧ s < r' ∧ ¬ Outer 1 (p s) w ∧ ¬ Outer (-1) (p s) w ∧ p (s + 1) w ≠ p s w ∧ p s w 1 < p r e 1 ∧
        o * p s w 0 < o * p r' c' 0 ∧ Fooled (p s) w (p r e 1) ∧
        ∀ o' a, o' = 1 ∨ o' = -1 → Outer o' (p s) a → p s a 1 < p r e 1 → a ≠ w ∧ ¬ SeesOpaque (p s) w a) := by
  have hB := broad_from hr.inj (run_rounds hχ hr) hb hL
  obtain ⟨e, b, c', h1, h2, h3, h4, h5, h6⟩ := two_turns ⟨hr.inj, run_rounds hχ hr, run_sharp hχ hr, hB, hL⟩
    (fun s h1 h2 => run_wide hr s (hB s h1 h2.le)) (fun s i => run_look hχ hr s) (fun s h1 h2 => run_falls hr s (hB s h1 h2.le))
    ho hx hrr hr' h h' hd
  refine ⟨e, b, c', h1, h2, h3, h4, h5, h6.imp id (Or.imp id ?_)⟩
  rintro ⟨s, w, a1, a2, a3, a4, a5, a6, a7, a8⟩
  exact ⟨s, w, a1, a2, a3, a4, a5, a6, a7, a8, fun o' a ho' ha hl => fooled_hides a8 ho' ha hl⟩

end Fifth

end

end MobilityMatters.Survey.Separation.Opaque.FiveTwoTurns
