module

public import MobilityMatters.Survey.Separation.Opaque.FiveFar

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: the bill of every move, slips included, and one count over all series

Hub task #7204 (continues #7186, #7176 and #7167), on **our revised program** (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the
algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the widenings belong to Lemma 3,
pp. 18-19).  **PARTIAL: every move has its bill, slips too, and a change of series costs nothing in the count; a bound on the landings outside
themselves, linear in `n`, is neither proved nor refuted in this file, and `Widenings5` is refuted for every `k` by #7859 (see the table).**  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not
results.  `Pair o p e f` says: `e`, `f` are the two ends, level, and all other robots are lower.

| source | Lean name | status |
|---|---|---|
| where the rule sends a robot between its ends in sight | `FiveBillsDest` | DEFINED |
| the same as a theorem on the rule, on `step5 χ`, and in distances to the column of `e` | `fiveBills_go`, `fiveBills_frame`, `fiveBills_dest`, `fiveBills_sides` | PROVED, hypotheses: `Chooser χ` (not in `fiveBills_go`), distinct robots, signs `1` or `-1`; a robot on each side of the mover and one above it; for `fiveBills_sides` `Pair` instead |
| the cost of a move; the moves that may cost `1` more | `FiveBillsPays`, `FiveBillsBig` | DEFINED |
| **(1), (2): the bill of every move, slips included** | `fiveBills_move` | PROVED, hypotheses: `Chooser χ`, distinct robots, signs `1` or `-1`, `Pair`, the columns of all robots in the sight of the mover are at most `v ^ 2` times the width from that of `e` |
| every move costs at most `3` | `fiveBills_three` | PROVED, the same without `v` |
| how deep a move ends | `fiveBills_depth` | PROVED, hypotheses: `Chooser χ`, distinct robots, signs, `Pair`, nobody below deeper than `δ` times the width |
| the run lemma for these bills | `fiveBills_run` | PROVED for every choice, hypotheses: `Run`, `Pair` from `t` to `T`, `e` keeps its place, `f` never goes inside, all robots below `FiveFarHeld` at `t`, every move below costs at most `a r` |
| one series, no move excluded | `fiveBills_count`, `fiveBills_off` | PROVED, hypotheses: `Chooser χ` and those of `fiveBills_run` without the bills; for `fiveBills_count` the numbers `v r` bound the columns in sight |
| what an end does | `fiveBills_end` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair`, `e` does not go inside |
| **(3): what the next series starts with** | `fiveBills_change` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair` in rounds `r` and `r + 1`, `e` goes out, `f` does not go inside, all robots below `FiveFarHeld`, the moves of the round cost at most `a` |
| the state and the count over all series | `FiveBillsState`, `FiveBillsWide`, `fiveBillsWides` | DEFINED |
| one round of this count | `fiveBills_round` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair` in rounds `r` and `r + 1`, no end goes inside in round `r`, `FiveBillsState` |
| **part of (4): all series together, against the landings outside** | `fiveBills_series`, `fiveBills_settled` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair` from `t` to `T`, no end goes inside from `t` to `T`; at `t` `FiveBillsState`, or all robots in the disc |
| the rest of (4): a bound on the landings outside, linear in `n`, or a family against it | no name | OPEN |
| the bound on the moves of the ends | `RevisedFive.Widenings5` | FALSE (`SixGoalEndsThree.sixGoalEndsThree_widenings`, #7859, `92a5cb2ad`: for every `k`, `¬ Widenings5 k`, no hypothesis; one constructed `Chooser χ` at `n = 6`, start depending on `K`); not used |
| the other open statements | `Wides5`, `Leaves5`, `Quiet5`, `FlagBack5`, `Lifts5`, `Relays5`, `Answers5` | `FlagBack5` is FALSE (`FiveFlagFive.fiveFlagFive_not`); the others OPEN; not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## (1) and (2): the bill of a move

`W` is the distance of the ends `e`, `f`, and `Φ` is that of `FiveFar`: each robot below is on the true circle or in the disc over `e` with `Φ ^ 2 W`.  Let
robot `j` move, and let `v ^ 2 W` bound the distance to the column of `e` for all robots that `j` sees.
* **A move costs at most `2 v`**, whether `j` sees an end or not, unless it is one of the following.
* **`FiveBillsBig`, at most `1 + 2 v`**: a long move, or a move of a robot that has a robot *on the true circle* in sight on its own level.

So a slip (a short move down, `sinkBy`, of a robot that sees neither end) needs no exclusion.  The factor `3 / 2` of `FivePays`, for a robot that goes
towards the column of `e`, does not add up, for this reason.  The rule sinks in two cases only.
* The robot is below the level of its ends in sight, in the disc over them, and sees nobody above them.  The robot that hides `e` is in sight, so it is not above
  this level, and the short move does not pass its column.  So the level is paid already, and only the way below it is new.
* The robot is on the level of its ends in sight.  The one on the side of `e` is as deep and nearer to `e`.  If it is not on the true circle, its disc pays the
  level; if it is, the level costs at most `1`.  Whether such moves can really cost `1` in a run was not asked.

The dives of the stages 3 to 5 go up (`ThreeDistinct.dive_up`), so they are short moves in the disc over the ends in sight and cost `2 v`.

## (3): the change of a series

When `e` goes out, it goes at least `3 W` away (`fiveBills_end`), so from its new place all robots below are near the other end.  With `M ≥ 1`, `M ≥ Φ + a`
they keep `sqrt (1 + M ^ 4 / 48)`.  This may be more than `Φ`, so `fiveBills_run` alone does not sum over the series.

## (4), as far as it goes: one potential for all series

Measure from both ends, `A` from `e` and `B` from `f`, and add the largest depth `δ`, in units of `W`.  Robots in the disc over the ends are free, since this
disc only grows.  An end goes out only if a robot is outside, so `A > 1` and `B > 1`.  If `e` goes out, `B` halves, `A` becomes at most `sqrt (1 + δ ^ 2 / 12)`,
and `δ` falls to a quarter or to `1 / 2`.  In sum `A + B + δ` falls by at least `1 / 4`, also if both ends go out at once.  A landing outside raises it by at
most `17 / 2`.  Hence `fiveBills_settled`: from a state with all robots in the disc, and until an end goes inside, the ends go out in at most
`2 + 34 S` rounds, where `S` is the number of rounds with a landing outside (`FiveMirror.Stray`), **over all series together**.
`FiveMirror.out_le_strays` has better constants, but only for one series.

The small bills do not help in this sum (by hand, not proved): if `j` sees neither end, its ends in sight are on both sides of it, so the two numbers `v`, from `e`
and from `f`, have squares with a sum of more than `1`.  They help only in one series (`fiveBills_count`).

## What is left, as a flat list

1. A bound on the number of rounds with a landing outside, linear in `n`, over all series, or a family against it.  By `fiveBills_series` this would bound the
   rounds in which an end goes out, up to the start value `A + B + δ` and as long as no end goes inside.
2. The start value for an arbitrary first state: `B` is not bounded by `n` (a robot deep below and near the column of `f`).
3. Ends that go inside (`Leaves5`): then the pair of the ends changes, and nothing here applies.
4. Robots on the level of the ends: `Pair` asks that all others are lower.
5. From rounds to the epochs that `Widenings5` counts (`Wides5`), and `Quiet5` and `FlagBack5` for Lemma 3.

No search was run for this task; the searches of #7167 and #7186 are described in `FiveSeries` and `FiveFar`.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveBills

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
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (aim5_eq inward_step)
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveSeries (series_bd)
open MobilityMatters.Survey.Separation.Opaque.FiveFar

noncomputable section

open Classical

/-! ## Where the rule sends a robot between its ends in sight -/

section Dest

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {i j a b : Fin n} {χ : Choice} {x : P}

/-- **Where robot `j` goes**, if `a`, `b` are the two ends in its sight, level, one on each side of it. -/
inductive FiveBillsDest (p : Config n) (j a b : Fin n) (x : P) : Prop
  /-- It is below them, sees nobody above them, and goes onto the circle over them. -/
  | circ (hlt : p j 1 < p a 1) (htop : ∀ k, k ≠ j → SeesOpaque p j k → p k 1 ≤ p a 1)
      (h : (x 1 - p a 1) ^ 2 = (x 0 - p a 0) * (p b 0 - x 0))
  /-- It is below them in the disc over them, sees nobody above them, and makes a short move, up or a little down. -/
  | inner (hlt : p j 1 < p a 1) (htop : ∀ k, k ≠ j → SeesOpaque p j k → p k 1 ≤ p a 1)
      (hD : (p j 1 - p a 1) ^ 2 ≤ (p j 0 - p a 0) * (p b 0 - p j 0)) (hs : FiveFarBrief p j x)
      (hd : ∀ r, p r 0 ≠ p j 0 → p j 1 - x 1 < |p r 0 - p j 0| / 3)
  /-- It is on their level and makes a short move a little down. -/
  | level (hl : p j 1 = p a 1) (hs : FiveFarBrief p j x) (hd : ∀ r, p r 0 ≠ p j 0 → p j 1 - x 1 < |p r 0 - p j 0| / 3)

/-- **A long move of the stages 3 to 5 ends on the circle over the ends in sight**, or the robot stays. -/
theorem fiveBills_go (hq : Function.Injective q) (hm : 0 < m) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b)
    (hlt : q i 1 < q a 1) (hC : OnCirc (q a) (q b) (q i)) (hall : AllCirc (q a) (q b) ((globalView col q i).image Prod.fst))
    {u : ℝ × ℝ} (h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i)))
      (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) = .go u) :
    perform3 (viewAt (q a) (q b) (q i) (globalView col q i)) (q a) (q b) (q i) ((globalView col q i).image Prod.fst) (.go u) = q i ∨
      OnCirc (q a) (q b) (perform3 (viewAt (q a) (q b) (q i) (globalView col q i)) (q a) (q b) (q i)
        ((globalView col q i).image Prod.fst) (.go u)) := by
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
    exact (go_spec hm _ hab hT).1

/-- **What rule 5 does with a robot that has a robot on each side and one above it**, in its frame, for every choice. -/
theorem fiveBills_frame (hq : Function.Injective q) (hm : 0 < m) (hχ : Chooser χ) (hL : ∃ r, q r 0 < q i 0) (hR : ∃ r, q i 0 < q r 0)
    (hT : ∃ r, q i 1 < q r 1) :
    rule5By χ (q i) (globalView col q i) = q i ∨ ∃ a b, a ≠ i ∧ b ≠ i ∧ SeesOpaque q i a ∧ SeesOpaque q i b ∧ q a 1 = q b 1 ∧
      q a 0 < q i 0 ∧ q i 0 < q b 0 ∧ FiveBillsDest q i a b (rule5By χ (q i) (globalView col q i)) := by
  have hown := own_not (col := col) (i := i) hq
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ (globalView col q i).image Prod.fst, y 0 < q i 0 := by
    obtain ⟨r, hr⟩ := hL
    obtain ⟨y, hy, t, t0, -, e0, -⟩ := ray_vis (col := col) hq (fun e : r = i => lt_irrefl _ (e ▸ hr))
    exact ⟨y, hy, by have := mul_neg_of_pos_of_neg t0 (sub_neg.2 hr); linarith⟩
  obtain ⟨y', hy', hy0'⟩ : ∃ y ∈ (globalView col q i).image Prod.fst, q i 0 < y 0 := by
    obtain ⟨r, hr⟩ := hR
    obtain ⟨y, hy, t, t0, -, e0, -⟩ := ray_vis (col := col) hq (fun e : r = i => lt_irrefl _ (e ▸ hr))
    exact ⟨y, hy, by have := mul_pos t0 (sub_pos.2 hr); linarith⟩
  obtain ⟨z, hz, hz1⟩ : ∃ y ∈ (globalView col q i).image Prod.fst, q i 1 < y 1 := by
    obtain ⟨r, hr⟩ := hT
    obtain ⟨y, hy, t, t0, -, -, e0⟩ := ray_vis (col := col) hq (fun e : r = i => lt_irrefl _ (e ▸ hr))
    exact ⟨y, hy, by have := mul_pos t0 (sub_pos.2 hr); linarith⟩
  have hTm : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨ RightTerm (q i) ((globalView col q i).image Prod.fst)) := by
    rintro (h | h)
    · rcases h y hy with h | ⟨h, -⟩ <;> linarith
    · rcases h y' hy' with h | ⟨h, -⟩ <;> linarith
  obtain ⟨haS, ha⟩ := left_mem ⟨y, hy⟩
  obtain ⟨hbS, hb⟩ := right_mem ⟨y, hy⟩
  have xa := (ha y hy).trans_lt hy0
  have xb := hy0'.trans_le (hb y' hy')
  obtain ⟨a, a1, a2, ea⟩ := mem_vis.1 haS
  obtain ⟨b, b1, b2, eb⟩ := mem_vis.1 hbS
  unfold rule5By
  rw [ite_eq_right hTm]
  rw [← ea] at haS xa ⊢
  rw [← eb] at hbS xb ⊢
  have hab := xa.trans xb
  have hc : ∃ y ∈ (globalView col q i).image Prod.fst, y 0 ≠ q i 0 := ⟨_, haS, xa.ne⟩
  have hh := horiz_pos hc
  have nr : ∀ x : P, |x 0 - q i 0| < horiz (q i) ((globalView col q i).image Prod.fst) / 3 → FiveFarBrief q i x :=
    fun x h r hr => near_all (col := col) hq h r hr
  have sink : FiveFarBrief q i (sinkBy χ (q a) (q b) (q i) ((globalView col q i).image Prod.fst)) ∧
      ∀ r, q r 0 ≠ q i 0 → q i 1 - sinkBy χ (q a) (q b) (q i) ((globalView col q i).image Prod.fst) 1 < |q r 0 - q i 0| / 3 := by
    constructor
    · refine nr _ ?_
      obtain ⟨w, ⟨⟨w0, w1⟩, -⟩, e⟩ := aim5_eq (S := (globalView col q i).image Prod.fst) (z := q i) hχ fun w =>
        !₂[q i 0 + w.1 * (inward (q a) (q b) (q i) * (horiz (q i) ((globalView col q i).image Prod.fst) / 3)),
          q i 1 - w.2 * (min (near (q i) ((globalView col q i).image Prod.fst))
            (horiz (q i) ((globalView col q i).image Prod.fst)) / 3)]
      exact (inward_step (x := sinkBy χ (q a) (q b) (q i) ((globalView col q i).image Prod.fst)) (a := q a) (b := q b) w0 w1
        (by positivity) le_rfl (by unfold sinkBy; rw [e]; rfl)).2.1
    · intro r hr
      have h1 := (sink_low (a := q a) (b := q b) hχ hc hown).2
      have h2 := horiz_all (col := col) hq r hr
      linarith [min_le_right (near (q i) ((globalView col q i).image Prod.fst)) (horiz (q i) ((globalView col q i).image Prod.fst))]
  unfold midRule5By
  by_cases c1 : ¬ (q a 1 = q b 1 ∧ q a 0 < q b 0)
  · rw [ite_eq_left c1]
    exact Or.inl (ite_eq_right fun h => by have := h.2 z hz; linarith)
  rw [ite_eq_right c1]
  obtain ⟨hl, -⟩ := not_not.1 c1
  have pack : ∀ x, x = q i ∨ FiveBillsDest q i a b x → x = q i ∨ ∃ a b, a ≠ i ∧ b ≠ i ∧ SeesOpaque q i a ∧ SeesOpaque q i b ∧
      q a 1 = q b 1 ∧ q a 0 < q i 0 ∧ q i 0 < q b 0 ∧ FiveBillsDest q i a b x := fun x h =>
    h.imp id fun h => ⟨a, b, a1, b1, a2, b2, hl, xa, xb, h⟩
  refine pack _ ?_
  by_cases c3 : q i 1 = q a 1
  · rw [ite_eq_left c3]; exact Or.inr (.level c3 sink.1 sink.2)
  rw [ite_eq_right c3]
  by_cases c4 : q a 1 < q i 1 ∨ ∃ y, Above (q a) (q b) ((globalView col q i).image Prod.fst) y
  · rw [ite_eq_left c4]; exact Or.inl rfl
  rw [ite_eq_right c4]
  obtain ⟨c4, c6⟩ := not_or.1 c4
  have c6 := not_exists.1 c6
  have hlt : q i 1 < q a 1 := lt_of_le_of_ne (not_lt.1 c4) c3
  have htop : ∀ k, k ≠ i → SeesOpaque q i k → q k 1 ≤ q a 1 := fun k k1 k2 => by
    by_contra h
    have h := not_le.1 h
    refine c6 (q k) ⟨mem_vis.2 ⟨k, k1, k2, rfl⟩, fun h' => ?_, fun h' => ?_, h.le⟩
    · rw [h'] at h; exact lt_irrefl _ h
    · rw [h', hl] at h; exact lt_irrefl _ h
  by_cases c5 : OnCirc (q a) (q b) (q i)
  swap
  · rw [ite_eq_right c5]
    unfold looseRule5By
    split_ifs with d1 d2 d3
    · exact Or.inl rfl
    · exact Or.inr (.inner hlt htop ((inDisc_iff hab).1 d1) sink.1 sink.2)
    · exact Or.inr (.circ hlt htop ((onCirc_iff hab).1 (down_low hχ hc hab d1 c5 hlt).1))
    · exact Or.inl rfl
  rw [ite_eq_left c5]
  have up : ∀ x : P, |x 0 - q i 0| < horiz (q i) ((globalView col q i).image Prod.fst) / 3 → q i 1 < x 1 →
      x = q i ∨ FiveBillsDest q i a b x := fun x h1 h2 =>
    Or.inr (.inner hlt htop ((onCirc_iff hab).1 c5).le (nr x h1) fun r _ => by linarith [abs_nonneg (q r 0 - q i 0)])
  have hS := up _ (slide5_near hχ hab haS hown c5 hlt) (slide5_up hχ hab haS hown c5 hlt)
  unfold circleRule5By
  split_ifs with d1 d2 d3 d4
  · cases h : act3 (chart (viewAt (q a) (q b) (q i) (globalView col q i)))
        (Apart3 (viewAt (q a) (q b) (q i) (globalView col q i))) with
    | stay => exact Or.inl rfl
    | project =>
      obtain ⟨-, -, s1, -⟩ := slide_short hab haS hbS hown c5 hlt
      exact up _ s1 (slide_up hab haS hbS hown c5 hlt).1
    | jump r =>
      obtain ⟨-, -, s1, -⟩ := dive_short hm hab (globalView col q i) haS hbS c6 c5 hlt h
      obtain ⟨hL, hU, hr⟩ := act3_jump h
      obtain ⟨r0, r1, -⟩ := dive_strip hm hab (globalView col q i) hL hU
      rw [← hr] at r0 r1
      exact up _ s1 (dive_up hm hab haS hbS c5 hlt r0 r1)
    | go u =>
      exact (fiveBills_go hq hm hl hab a1.symm b1.symm hlt c5 (long_circ (globalView col q i) hab c6 d1 h) h).imp id
        fun h => .circ hlt htop ((onCirc_iff hab).1 h)
  · exact hS
  · exact Or.inl rfl
  · exact hS
  · exact Or.inl rfl

/-- **The same for a round**, for every choice and every sign of the frame. -/
theorem fiveBills_dest (hχ : Chooser χ) (hp : Function.Injective p) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ∃ r, p r 0 < p j 0) (hR : ∃ r, p j 0 < p r 0) (hT : ∃ r, p j 1 < p r 1) :
    step5 χ n m col τ s p j = p j ∨ ∃ a b, a ≠ j ∧ b ≠ j ∧ SeesOpaque p j a ∧ SeesOpaque p j b ∧ p a 1 = p b 1 ∧
      p a 0 < p j 0 ∧ p j 0 < p b 0 ∧ FiveBillsDest p j a b (step5 χ n m col τ s p j) := by
  by_cases hσ : j ∈ τ
  swap
  · exact Or.inl (ite_eq_right hσ)
  have hq := fl_inj (hs j) hp
  have vs : ∀ k, SeesOpaque (fl (s j) p) j k ↔ SeesOpaque p j k := fun k => sees_flip (hs j) p j k
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 (hs j)]; exact ite_eq_left hσ
  have k0 : ∀ k, fl (s j) p k 0 = s j * p k 0 := fun k => flip_zero' _ _
  have k1 : ∀ k, fl (s j) p k 1 = p k 1 := fun k => flip_one' _ _
  have kk : Program.flip (s j) (fl (s j) p j) = p j := Program.flip_flip (hs j) _
  obtain ⟨q, hqd⟩ : ∃ q, q = fl (s j) p := ⟨_, rfl⟩
  rw [← hqd] at hq vs e1 k0 k1 kk
  clear hqd
  have K := fiveBills_frame (col := col) (i := j) (χ := χ) hq (Fin.pos (col j)) hχ
    (by rcases hs j with h | h
        · obtain ⟨r, hr⟩ := hL; exact ⟨r, by rw [k0, k0, h]; linarith⟩
        · obtain ⟨r, hr⟩ := hR; exact ⟨r, by rw [k0, k0, h]; linarith⟩)
    (by rcases hs j with h | h
        · obtain ⟨r, hr⟩ := hR; exact ⟨r, by rw [k0, k0, h]; linarith⟩
        · obtain ⟨r, hr⟩ := hL; exact ⟨r, by rw [k0, k0, h]; linarith⟩)
    (by obtain ⟨r, hr⟩ := hT; exact ⟨r, by rw [k1, k1]; exact hr⟩)
  generalize rule5By χ (q j) (globalView col q j) = y at K e1
  have x0 : step5 χ n m col τ s p j 0 = s j * y 0 := by rw [e1, flip_zero']
  have x1 : step5 χ n m col τ s p j 1 = y 1 := by rw [e1, flip_one']
  rcases K with K | ⟨a, b, a1, b1, a2, b2, hl, xa, xb, K⟩
  · left; rw [e1, K]; exact kk
  right
  generalize step5 χ n m col τ s p j = x at x0 x1 ⊢
  have ab : ∀ r, |q r 0 - q j 0| = |p r 0 - p j 0| := fun r => by
    rw [k0, k0, ← mul_sub, abs_mul]; rcases hs j with h | h <;> rw [h] <;> norm_num
  have ax : |y 0 - q j 0| = |x 0 - p j 0| := by
    have : x 0 - p j 0 = s j * (y 0 - q j 0) := by
      rw [x0, k0]; rcases hs j with h | h <;> rw [h] <;> ring
    rw [this, abs_mul]; rcases hs j with h | h <;> rw [h] <;> norm_num
  have ne : ∀ r, p r 0 ≠ p j 0 → q r 0 ≠ q j 0 := fun r h h' => by
    have := ab r; rw [h', sub_self, abs_zero] at this
    exact h (sub_eq_zero.1 (abs_eq_zero.1 this.symm))
  have br : FiveFarBrief q j y → FiveFarBrief p j x := fun h r hr => by
    have := h r (ne r hr); rwa [ab, ax] at this
  have dn : (∀ r, q r 0 ≠ q j 0 → q j 1 - y 1 < |q r 0 - q j 0| / 3) → ∀ r, p r 0 ≠ p j 0 → p j 1 - x 1 < |p r 0 - p j 0| / 3 :=
    fun h r hr => by have := h r (ne r hr); rwa [ab, k1, ← x1] at this
  have tp : (∀ k, k ≠ j → SeesOpaque q j k → q k 1 ≤ q a 1) → ∀ k, k ≠ j → SeesOpaque p j k → p k 1 ≤ p a 1 := fun h k h1 h2 => by
    have := h k h1 ((vs k).2 h2); rwa [k1, k1] at this
  have hl' := hl
  rw [k1, k1] at hl'
  rw [k0, k0] at xa xb
  rcases hs j with h | h
  · refine ⟨a, b, a1, b1, (vs a).1 a2, (vs b).1 b2, hl', by rw [h] at xa; linarith, by rw [h] at xb; linarith, ?_⟩
    cases K with
    | circ c1 c2 c3 =>
      refine .circ (by rwa [k1, k1] at c1) (tp c2) ?_
      rw [x0, x1]; rw [k0, k0, k1, h] at c3; rw [h]; linarith
    | inner c1 c2 c3 c4 c5 =>
      refine .inner (by rwa [k1, k1] at c1) (tp c2) ?_ (br c4) (dn c5)
      rw [k0, k0, k0, k1, k1, h] at c3; linarith
    | level c1 c4 c5 => exact .level (by rwa [k1, k1] at c1) (br c4) (dn c5)
  · refine ⟨b, a, b1, a1, (vs b).1 b2, (vs a).1 a2, hl'.symm, by rw [h] at xb; linarith, by rw [h] at xa; linarith, ?_⟩
    cases K with
    | circ c1 c2 c3 =>
      refine .circ (by rw [← hl']; rwa [k1, k1] at c1) (by rw [← hl']; exact tp c2) ?_
      rw [x0, x1, ← hl']; rw [k0, k0, k1, h] at c3; rw [h]; linarith
    | inner c1 c2 c3 c4 c5 =>
      refine .inner (by rw [← hl']; rwa [k1, k1] at c1) (by rw [← hl']; exact tp c2) ?_ (br c4) (dn c5)
      rw [← hl']; rw [k0, k0, k0, k1, k1, h] at c3; linarith
    | level c1 c4 c5 => exact .level (by rw [← hl']; rwa [k1, k1] at c1) (br c4) (dn c5)

end Dest

/-! ## The bill of every move, slips included -/

section Bill

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o : ℝ} {e f j : Fin n} {χ : Choice}

/-- **The move to `x` costs at most `a`**: whatever `Φ ≥ 0` all robots below keep (`FiveFarHeld`), `x` keeps `Φ + a`. -/
def FiveBillsPays (o : ℝ) (p : Config n) (e f : Fin n) (x : P) (a : ℝ) : Prop :=
  ∀ Φ, 0 ≤ Φ → (∀ i, i ≠ e → i ≠ f → FiveFarHeld o p e f Φ i) →
    Rim (p e) (p f) x ∨ InD o (p e) ((Φ + a) ^ 2 * fiveFarWidth o p e f) x

/-- A place in a disc over `e` is not beyond the column of `e`. -/
theorem fiveBills_side {a z : P} {L : ℝ} (h : InD o a L z) (hL : 0 ≤ L) : 0 ≤ o * a 0 - o * z 0 := by
  by_contra hno
  have h1 := not_le.1 hno
  have := mul_neg_of_neg_of_pos h1 (show 0 < L - (o * a 0 - o * z 0) by linarith)
  unfold InD at h
  linarith [sq_nonneg (z 1 - a 1)]

theorem fiveBills_grow {a z : P} {Φ Ψ W : ℝ} (h : InD o a (Φ ^ 2 * W) z) (hW : 0 ≤ W) (Φ0 : 0 ≤ Φ) (hΨ : Φ ≤ Ψ) : InD o a (Ψ ^ 2 * W) z :=
  h.mono (fiveBills_side h (by positivity)) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ Φ0 hΨ 2) hW)

theorem fiveBills_mono (H : Pair o p e f) {x : P} {a b : ℝ} (a0 : 0 ≤ a) (hab : a ≤ b) (h : FiveBillsPays o p e f x a) :
    FiveBillsPays o p e f x b := fun Φ Φ0 hall =>
  (h Φ Φ0 hall).imp id fun h => fiveBills_grow h (fiveFarWidth_pos H).le (by linarith) (by linarith)

/-- **The moves that may cost `1` more**: a long move, or a move of a robot that has a robot of the true circle in sight on its own level. -/
def FiveBillsBig (p : Config n) (e f j : Fin n) (x : P) : Prop :=
  ¬ FiveFarBrief p j x ∨ ∃ u, u ≠ j ∧ SeesOpaque p j u ∧ p u 1 = p j 1 ∧ Rim (p e) (p f) (p u)

/-- **The world form of `fiveBills_dest`**, in distances to the column of `e`: `N` is the end in sight on the side of `e`, `F` the other. -/
theorem fiveBills_sides (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f) :
    step5 χ n m col τ s p j = p j ∨ ∃ N F, N ≠ j ∧ F ≠ j ∧ SeesOpaque p j N ∧ SeesOpaque p j F ∧ p N 1 = p F 1 ∧
      o * p j 0 < o * p N 0 ∧ o * p F 0 < o * p j 0 ∧
      ((p j 1 < p N 1 ∧ (∀ k, k ≠ j → SeesOpaque p j k → p k 1 ≤ p N 1) ∧
          ((step5 χ n m col τ s p j 1 - p N 1) ^ 2 =
            (o * p N 0 - o * step5 χ n m col τ s p j 0) * (o * step5 χ n m col τ s p j 0 - o * p F 0) ∨
          ((p j 1 - p N 1) ^ 2 ≤ (o * p N 0 - o * p j 0) * (o * p j 0 - o * p F 0) ∧ FiveFarBrief p j (step5 χ n m col τ s p j) ∧
            ∀ r, p r 0 ≠ p j 0 → p j 1 - step5 χ n m col τ s p j 1 < |p r 0 - p j 0| / 3))) ∨
        (p j 1 = p N 1 ∧ FiveFarBrief p j (step5 χ n m col τ s p j) ∧
          ∀ r, p r 0 ≠ p j 0 → p j 1 - step5 χ n m col τ s p j 1 < |p r 0 - p j 0| / 3)) := by
  obtain ⟨s1, s2⟩ := H.strict je jf
  have ends : (∃ r, p r 0 < p j 0) ∧ ∃ r, p j 0 < p r 0 := by
    rcases H.ho with ho | ho <;> rw [ho] at s1 s2
    · exact ⟨⟨f, by linarith⟩, ⟨e, by linarith⟩⟩
    · exact ⟨⟨e, by linarith⟩, ⟨f, by linarith⟩⟩
  rcases fiveBills_dest (m := m) (col := col) (τ := τ) hχ hp hs ends.1 ends.2 ⟨e, H.low j je jf⟩ with h | ⟨a, b, a1, b1, a2, b2, hl, xa, xb, K⟩
  · exact Or.inl h
  right
  generalize step5 χ n m col τ s p j = x at K ⊢
  rcases H.ho with ho | ho <;> rw [ho]
  · refine ⟨b, a, b1, a1, b2, a2, hl.symm, by linarith, by linarith, ?_⟩
    rw [← hl]
    cases K with
    | circ c1 c2 c3 => exact Or.inl ⟨c1, c2, Or.inl (by linarith)⟩
    | inner c1 c2 c3 c4 c5 => exact Or.inl ⟨c1, c2, Or.inr ⟨by linarith, c4, c5⟩⟩
    | level c1 c4 c5 => exact Or.inr ⟨c1, c4, c5⟩
  · refine ⟨a, b, a1, b1, a2, b2, hl, by linarith, by linarith, ?_⟩
    cases K with
    | circ c1 c2 c3 => exact Or.inl ⟨c1, c2, Or.inl (by linarith)⟩
    | inner c1 c2 c3 c4 c5 => exact Or.inl ⟨c1, c2, Or.inr ⟨by linarith, c4, c5⟩⟩
    | level c1 c4 c5 => exact Or.inr ⟨c1, c4, c5⟩

/-- A brief move, in distances to the column of `e`. -/
theorem fiveBills_brief (ho : o = 1 ∨ o = -1) {x : P} (h : FiveFarBrief p j x) {k : Fin n} :
    (o * p j 0 < o * p k 0 → 3 * (o * x 0 - o * p j 0) < o * p k 0 - o * p j 0 ∧ 3 * (o * p j 0 - o * x 0) < o * p k 0 - o * p j 0) ∧
    (o * p k 0 < o * p j 0 → 3 * (o * x 0 - o * p j 0) < o * p j 0 - o * p k 0 ∧ 3 * (o * p j 0 - o * x 0) < o * p j 0 - o * p k 0) := by
  have key : p k 0 ≠ p j 0 → |x 0 - p j 0| < |p k 0 - p j 0| / 3 := h k
  rcases ho with rfl | rfl
  · constructor <;> intro hk
    · have := key (by intro h; rw [h] at hk; exact lt_irrefl _ hk)
      rw [abs_of_pos (show 0 < p k 0 - p j 0 by linarith)] at this
      obtain ⟨a, b⟩ := abs_lt.1 this
      constructor <;> linarith
    · have := key (by intro h; rw [h] at hk; exact lt_irrefl _ hk)
      rw [abs_of_neg (show p k 0 - p j 0 < 0 by linarith)] at this
      obtain ⟨a, b⟩ := abs_lt.1 this
      constructor <;> linarith
  · constructor <;> intro hk
    · have := key (by intro h; rw [h] at hk; exact lt_irrefl _ hk)
      rw [abs_of_neg (show p k 0 - p j 0 < 0 by linarith)] at this
      obtain ⟨a, b⟩ := abs_lt.1 this
      constructor <;> linarith
    · have := key (by intro h; rw [h] at hk; exact lt_irrefl _ hk)
      rw [abs_of_pos (show 0 < p k 0 - p j 0 by linarith)] at this
      obtain ⟨a, b⟩ := abs_lt.1 this
      constructor <;> linarith

theorem fiveBills_dist (ho : o = 1 ∨ o = -1) (k : Fin n) : |p k 0 - p j 0| = |o * p k 0 - o * p j 0| := by
  rcases ho with rfl | rfl
  · rw [one_mul, one_mul]
  · rw [show -1 * p k 0 - -1 * p j 0 = -(p k 0 - p j 0) by ring, abs_neg]

/-- **The arithmetic of a short move in the disc over a pair**: `X`, `Y` are the old and the new column, `A`, `B` those of the pair, `k` the
old depth below the pair, `δ` what is added to it. -/
theorem fiveBills_arith {k δ X Y A B : ℝ} (hk : k ^ 2 ≤ (X - A) * (B - X)) (A0 : 0 ≤ A) (hA : A ≤ X) (hB : X ≤ B) (δ0 : 0 ≤ δ)
    (h1 : 3 * δ ≤ X) (h2 : 3 * δ ≤ B - X) (h3 : 2 * X ≤ 3 * Y) (h4 : Y ≤ B) : (k + δ) ^ 2 + Y ^ 2 ≤ Y * (4 * B) := by
  have X0 : 0 ≤ X := A0.trans hA
  have Y0 : 0 ≤ Y := by linarith
  have e1 : k ^ 2 ≤ X * (B - X) := hk.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have e2 : (3 * δ) ^ 2 ≤ X * (B - X) := by
    rw [sq]; exact mul_le_mul h1 h2 (by positivity) X0
  have e3 : (k + δ) ^ 2 ≤ 16 / 9 * (X * (B - X)) := by nlinarith [sq_nonneg (k - 3 * δ)]
  have e4 : X * B ≤ 3 / 2 * (Y * B) := by nlinarith
  have e5 : Y * Y ≤ Y * B := mul_le_mul_of_nonneg_left h4 Y0
  nlinarith [mul_nonneg X0 X0, mul_nonneg Y0 (X0.trans hB)]

/-- **How deep the level of the ends in sight is**, if nobody in sight is above it: a robot that sees `e` has it on the level of `e`, and
one that does not has the robot in sight that hides `e`. -/
theorem fiveBills_level (hp : Function.Injective p) (H : Pair o p e f) (je : j ≠ e) (jf : j ≠ f) {x : P} (hs : FiveFarBrief p j x) {N : Fin n}
    (htop : ∀ k, k ≠ j → SeesOpaque p j k → p k 1 ≤ p N 1) {Φ : ℝ} (hall : ∀ i, i ≠ e → i ≠ f → FiveFarHeld o p e f Φ i) :
    (p e 1 - p N 1) ^ 2 ≤ (o * p e 0 - o * x 0) * (Φ ^ 2 * fiveFarWidth o p e f) := by
  have hW := fiveFarWidth_pos H
  have s2 := (H.strict je jf).2
  have hN := (series_bd H N).2.2
  have hx : 0 ≤ o * p e 0 - o * x 0 := by linarith [((fiveBills_brief H.ho hs (k := e)).1 s2).1]
  by_cases hb : SeesOpaque p j e
  · have : p e 1 - p N 1 = 0 := by linarith [htop e je.symm hb]
    rw [this]
    have := mul_nonneg hx (show 0 ≤ Φ ^ 2 * fiveFarWidth o p e f by positivity)
    linarith
  obtain ⟨l, lj, hsl, l0, l1, l2⟩ := fiveFar_hider hp H hall je jf hb
  have low := htop l lj hsl
  have g1 : o * p e 0 - o * p l 0 ≤ o * p e 0 - o * x 0 := by
    linarith [((fiveBills_brief H.ho hs (k := l)).1 (by linarith)).1]
  unfold InD at l2
  have g2 : (p e 1 - p N 1) ^ 2 ≤ (p l 1 - p e 1) ^ 2 := by
    rw [show (p l 1 - p e 1) ^ 2 = (p e 1 - p l 1) ^ 2 by ring]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have g3 := mul_le_mul_of_nonneg_right g1 (show 0 ≤ Φ ^ 2 * fiveFarWidth o p e f by positivity)
  nlinarith [mul_nonneg l0.le l0.le]

/-- The new place, from the depth of a level and the depth below it. -/
theorem fiveBills_land {x : P} {W Φ w d k : ℝ} (hW : 0 < W) (Φ0 : 0 ≤ Φ) (w0 : 0 ≤ w) (hY : 0 ≤ o * p e 0 - o * x 0)
    (hd : d ^ 2 ≤ (o * p e 0 - o * x 0) * (Φ ^ 2 * W))
    (hk : k ^ 2 + (o * p e 0 - o * x 0) ^ 2 ≤ (o * p e 0 - o * x 0) * (w ^ 2 * W)) (hx : p e 1 - x 1 ≤ d + k) (hx1 : x 1 ≤ p e 1) :
    InD o (p e) ((Φ + w) ^ 2 * W) x := by
  obtain ⟨S, S0, hS⟩ : ∃ S : ℝ, 0 ≤ S ∧ S ^ 2 = W := ⟨√W, Real.sqrt_nonneg _, Real.sq_sqrt hW.le⟩
  have e1 : ∀ b : ℝ, b ^ 2 * W = (b * S) ^ 2 := fun b => by rw [← hS]; ring
  rw [e1] at hd hk
  have := fiveFar_arith hY (mul_nonneg Φ0 S0) (mul_nonneg w0 S0) hd hk
  unfold InD
  rw [e1, add_mul]
  refine le_trans ?_ this
  rw [show (x 1 - p e 1) ^ 2 = (p e 1 - x 1) ^ 2 by ring]
  exact pow_le_pow_left₀ (by linarith) hx 2

/-- No robot below goes above the level of the ends. -/
theorem fiveBills_low (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f) : step5 χ n m col τ s p j 1 ≤ p e 1 := by
  obtain ⟨n1, n2⟩ := mid_not_outer H je jf
  cases (round5 (col := col) hχ hp (σ := τ) hs).mid j n1 n2 with
  | stay h => rw [h]; exact (series_bd H j).2.2
  | short _ h2 _ =>
    rcases h2 with h2 | h2
    · exact h2.trans (series_bd H j).2.2
    · obtain ⟨c, -, h3⟩ := h2 1 (Or.inl rfl)
      exact h3.trans (series_bd H c).2.2
  | long a b _ _ _ _ _ h _ => exact h.le.trans (series_bd H a).2.2

/-- **The bill of every move of `step5 χ`, for every choice, slips included.**  Let the columns of all robots in the sight of `j` be at most
`v ^ 2` times the distance of the ends from that of `e`.  Then `j` stays, or its move costs at most `2 v`, or it is one of the moves `FiveBillsBig`
and costs at most `1 + 2 v`. -/
theorem fiveBills_move (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f) {v : ℝ} (v0 : 0 ≤ v)
    (hv : ∀ k, k ≠ j → SeesOpaque p j k → o * p e 0 - o * p k 0 ≤ v ^ 2 * fiveFarWidth o p e f) :
    step5 χ n m col τ s p j = p j ∨ FiveBillsPays o p e f (step5 χ n m col τ s p j) (2 * v) ∨
      (FiveBillsBig p e f j (step5 χ n m col τ s p j) ∧ FiveBillsPays o p e f (step5 χ n m col τ s p j) (1 + 2 * v)) := by
  have hW := fiveFarWidth_pos H
  have hlow := fiveBills_low (m := m) (col := col) hχ hp H (τ := τ) hs je jf
  obtain ⟨s1, s2⟩ := H.strict je jf
  rcases fiveBills_sides (m := m) (col := col) hχ hp H (τ := τ) hs je jf with h | ⟨N, F, N1, F1, N2, F2, hl, xN, xF, K⟩
  · exact Or.inl h
  right
  generalize step5 χ n m col τ s p j = x at K hlow ⊢
  have hF := hv F F1 F2
  have N0 := (series_bd H N).1
  have F0 := (series_bd H F).1
  have hNl := (series_bd H N).2.2
  have e4 : (2 * v) ^ 2 * fiveFarWidth o p e f = 4 * (v ^ 2 * fiveFarWidth o p e f) := by ring
  rcases K with ⟨c1, c2, c3 | ⟨c3, c4, c5⟩⟩ | ⟨c1, c4, c5⟩
  · -- onto the circle over the ends in sight
    have hc : (x 1 - p N 1) ^ 2 = ((o * p e 0 - o * p N 0) - (o * p e 0 - o * x 0)) * ((o * p e 0 - o * x 0) - (o * p e 0 - o * p F 0)) := by
      rw [c3]; ring
    obtain ⟨g1, g2⟩ := arc_between hc (by linarith)
    by_cases hB : FiveFarBrief p j x
    · left
      intro Φ Φ0 hall
      refine Or.inr (fiveBills_land (d := p e 1 - p N 1) (k := p N 1 - x 1) hW Φ0 (by positivity) (by linarith)
        (fiveBills_level hp H je jf hB c2 hall) ?_ (by linarith) hlow)
      rw [show (p N 1 - x 1) ^ 2 = (x 1 - p N 1) ^ 2 by ring, hc, e4]
      nlinarith [mul_nonneg N0 (sub_nonneg.2 g2), mul_le_mul_of_nonneg_left hF (N0.trans g1), mul_nonneg (N0.trans g1) F0]
    · right
      refine ⟨Or.inl hB, fun Φ Φ0 hall => fiveFar_move hp H Φ0 (by positivity) hall je jf (N0.trans g1) ?_⟩
      have hN := hv N N1 N2
      rcases H.ho with ho | ho
      · have hab : p F 0 < p N 0 := by rw [ho] at xN xF; linarith
        refine .far F N v v0 hl.symm hab ((onCirc_iff hab).2 ?_) hF hN le_rfl
        rw [← hl, c3, ho]; ring
      · have hab : p N 0 < p F 0 := by rw [ho] at xN xF; linarith
        refine .far N F v v0 hl hab ((onCirc_iff hab).2 ?_) hN hF le_rfl
        rw [c3, ho]; ring
  · -- a short move in the disc over the ends in sight
    left
    intro Φ Φ0 hall
    have b1 := ((fiveBills_brief H.ho c4 (k := e)).1 s2).1
    have b2 := ((fiveBills_brief H.ho c4 (k := F)).2 xF).2
    have d1 := c5 e fun h => by rw [h] at s2; exact lt_irrefl _ s2
    have d2 := c5 F fun h => by rw [h] at xF; exact lt_irrefl _ xF
    rw [fiveBills_dist H.ho, abs_of_pos (by linarith)] at d1
    rw [fiveBills_dist H.ho, abs_of_neg (by linarith)] at d2
    have a := fiveBills_arith (k := p N 1 - p j 1) (δ := max 0 (p j 1 - x 1)) (X := o * p e 0 - o * p j 0) (Y := o * p e 0 - o * x 0)
      (A := o * p e 0 - o * p N 0) (B := o * p e 0 - o * p F 0)
      (by rw [show (p N 1 - p j 1) ^ 2 = (p j 1 - p N 1) ^ 2 by ring]; linarith) N0 (by linarith) (by linarith) (le_max_left _ _)
      (by rcases max_cases 0 (p j 1 - x 1) with h | h <;> rw [h.1] <;> linarith)
      (by rcases max_cases 0 (p j 1 - x 1) with h | h <;> rw [h.1] <;> linarith) (by linarith) (by linarith)
    refine Or.inr (fiveBills_land (d := p e 1 - p N 1) (k := p N 1 - p j 1 + max 0 (p j 1 - x 1)) hW Φ0 (by positivity) (by linarith)
      (fiveBills_level hp H je jf c4 c2 hall) (a.trans ?_) (by linarith [le_max_right 0 (p j 1 - x 1)]) hlow)
    rw [e4]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  · -- a short move from the level of the ends in sight
    have b1 := ((fiveBills_brief H.ho c4 (k := e)).1 s2).1
    have b2 := ((fiveBills_brief H.ho c4 (k := F)).2 xF).2
    have b3 := ((fiveBills_brief H.ho c4 (k := N)).1 xN).1
    have d1 := c5 e fun h => by rw [h] at s2; exact lt_irrefl _ s2
    rw [fiveBills_dist H.ho, abs_of_pos (by linarith)] at d1
    have hj := H.low j je jf
    have Ne : N ≠ e := fun h => by rw [h] at c1; linarith
    have Nf : N ≠ f := fun h => by rw [h, H.lev] at c1; linarith
    have hk : (max 0 (p j 1 - x 1)) ^ 2 + (o * p e 0 - o * x 0) ^ 2 ≤ (o * p e 0 - o * x 0) * ((2 * v) ^ 2 * fiveFarWidth o p e f) := by
      have a := fiveBills_arith (k := 0) (δ := max 0 (p j 1 - x 1)) (X := o * p e 0 - o * p j 0) (Y := o * p e 0 - o * x 0)
        (A := o * p e 0 - o * p N 0) (B := o * p e 0 - o * p F 0)
        (by rw [zero_pow two_ne_zero]; exact mul_nonneg (by linarith) (by linarith)) N0 (by linarith) (by linarith) (le_max_left _ _)
        (by rcases max_cases 0 (p j 1 - x 1) with h | h <;> rw [h.1] <;> linarith)
        (by have d2 := c5 F fun h => by rw [h] at xF; exact lt_irrefl _ xF
            rw [fiveBills_dist H.ho, abs_of_neg (by linarith)] at d2
            rcases max_cases 0 (p j 1 - x 1) with h | h <;> rw [h.1] <;> linarith) (by linarith) (by linarith)
      rw [zero_add] at a
      refine a.trans ?_
      rw [e4]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hx : p e 1 - x 1 ≤ (p e 1 - p N 1) + max 0 (p j 1 - x 1) := by linarith [le_max_right 0 (p j 1 - x 1)]
    have deep : ∀ L, 0 ≤ L → (p N 1 - p e 1) ^ 2 ≤ (o * p e 0 - o * p N 0) * (L - (o * p e 0 - o * p N 0)) →
        (p e 1 - p N 1) ^ 2 ≤ (o * p e 0 - o * x 0) * L := fun L L0 h => by
      have := mul_le_mul_of_nonneg_right (show o * p e 0 - o * p N 0 ≤ o * p e 0 - o * x 0 by linarith) L0
      nlinarith [mul_nonneg N0 N0]
    by_cases hR : Rim (p e) (p f) (p N)
    · right
      refine ⟨Or.inr ⟨N, N1, N2, c1.symm, hR⟩, fun Φ Φ0 hall => Or.inr ?_⟩
      have := fiveBills_land (Φ := 1) (w := 2 * v) (d := p e 1 - p N 1) (k := max 0 (p j 1 - x 1)) hW zero_le_one (by positivity)
        (by linarith) (by rw [one_pow, one_mul]; exact deep _ hW.le (fiveFar_rim_inD H hR)) hk hx hlow
      refine this.mono (by linarith) (mul_le_mul_of_nonneg_right ?_ hW.le)
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    · left
      intro Φ Φ0 hall
      exact Or.inr (fiveBills_land (d := p e 1 - p N 1) (k := max 0 (p j 1 - x 1)) hW Φ0 (by positivity) (by linarith)
        (deep _ (by positivity) ((hall N Ne Nf).resolve_left hR)) hk hx hlow)

/-- **Every move costs at most `3`**, for every choice, slips included. -/
theorem fiveBills_three (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f) :
    step5 χ n m col τ s p j = p j ∨ FiveBillsPays o p e f (step5 χ n m col τ s p j) 3 := by
  rcases fiveBills_move (m := m) (col := col) hχ hp H (τ := τ) hs je jf zero_le_one
    (fun k _ _ => by rw [one_pow, one_mul]; exact (series_bd H k).2.1) with h | h | ⟨-, h⟩
  · exact Or.inl h
  · exact Or.inr (fiveBills_mono H (by norm_num) (by norm_num) h)
  · refine Or.inr ?_
    rwa [show (1 : ℝ) + 2 * 1 = 3 by norm_num] at h

/-- **How deep a move ends**: at most half the distance of the ends deeper than the deepest robot. -/
theorem fiveBills_depth (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f) {δ : ℝ} (δ0 : 0 ≤ δ)
    (hall : ∀ i, i ≠ e → i ≠ f → p e 1 - p i 1 ≤ δ * fiveFarWidth o p e f) :
    p e 1 - step5 χ n m col τ s p j 1 ≤ (δ + 1 / 2) * fiveFarWidth o p e f := by
  have hW := fiveFarWidth_pos H
  obtain ⟨s1, s2⟩ := H.strict je jf
  have hj := hall j je jf
  have hX := (series_bd H j).2.1
  have small : ∀ x : P, (∀ r, p r 0 ≠ p j 0 → p j 1 - x 1 < |p r 0 - p j 0| / 3) → p e 1 - x 1 ≤ (δ + 1 / 2) * fiveFarWidth o p e f :=
    fun x h => by
      have d1 := h e fun h => by rw [h] at s2; exact lt_irrefl _ s2
      rw [fiveBills_dist H.ho, abs_of_pos (by linarith)] at d1
      change _ ≤ fiveFarWidth o p e f at hX
      linarith
  rcases fiveBills_sides (m := m) (col := col) hχ hp H (τ := τ) hs je jf with h | ⟨N, F, N1, F1, N2, F2, hl, xN, xF, K⟩
  · rw [h]; linarith
  rcases K with ⟨c1, c2, c3 | ⟨c3, c4, c5⟩⟩ | ⟨c1, c4, c5⟩
  · have hN : p e 1 - p N 1 ≤ δ * fiveFarWidth o p e f := by
      have := mul_nonneg δ0 hW.le
      by_cases Ne : N = e
      · rw [Ne]; linarith
      by_cases Nf : N = f
      · rw [Nf, H.lev]; linarith
      · exact hall N Ne Nf
    have N0 := (series_bd H N).1
    have hF := (series_bd H F).2.1
    change _ ≤ fiveFarWidth o p e f at hF
    have h1 : (p N 1 - step5 χ n m col τ s p j 1) ^ 2 ≤ (fiveFarWidth o p e f / 2) ^ 2 := by
      rw [show (p N 1 - step5 χ n m col τ s p j 1) ^ 2 = (step5 χ n m col τ s p j 1 - p N 1) ^ 2 by ring, c3]
      have h2 : ((o * p N 0 - o * p F 0) / 2) ^ 2 ≤ (fiveFarWidth o p e f / 2) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [sq_nonneg (o * p N 0 - o * step5 χ n m col τ s p j 0 - (o * step5 χ n m col τ s p j 0 - o * p F 0))]
    have := (abs_le_of_sq_le_sq' h1 (by linarith)).2
    linarith
  · exact small _ c5
  · exact small _ c5

end Bill

/-! ## One series, with slips -/

section Series

variable {n m : ℕ} {col : Fin n → Fin m} {o : ℝ} {e f : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n}
  {t T r : ℕ}

/-- **The run lemma for the bills of `FiveBillsPays`**, for every choice: `fiveFar_run` with `FiveBillsPays` for `FiveFarBill`. -/
theorem fiveBills_run (hr : Run (step5 χ) col σ c) (htT : t ≤ T) (H : ∀ r, t ≤ r → r ≤ T → Pair o (c r) e f)
    (hf : ∀ r, t ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0) (he : ∀ r, t ≤ r → r ≤ T → c r e = c t e)
    {Φ : ℝ} (Φ0 : 0 ≤ Φ) (h0 : ∀ j, j ≠ e → j ≠ f → FiveFarHeld o (c t) e f Φ j) (a : ℕ → ℝ) (a0 : ∀ r, 0 ≤ a r)
    (hb : ∀ r, t ≤ r → r < T → ∀ j, j ≠ e → j ≠ f → c (r + 1) j ≠ c r j → FiveBillsPays o (c r) e f (c (r + 1) j) (a r)) :
    ∃ Ψ, 0 ≤ Ψ ∧ (outs c f t T : ℝ) / 2 + Ψ ≤ Φ + ∑ r ∈ Finset.Ico t T, a r ∧
      ∀ j, j ≠ e → j ≠ f → FiveFarHeld o (c T) e f Ψ j := by
  induction T, htT using Nat.le_induction with
  | base => exact ⟨Φ, Φ0, by simp [outs], h0⟩
  | succ T h ih =>
    obtain ⟨Ψ, Ψ0, hΨ, hD⟩ := ih (fun r a b => H r a (by omega)) (fun r a b => hf r a (by omega)) (fun r a b => he r a (by omega))
      fun r a b => hb r a (by omega)
    have hP := H T h (by omega)
    have hP' := H (T + 1) (by omega) le_rfl
    have ee : c (T + 1) e = c T e := (he (T + 1) (by omega) le_rfl).trans (he T h (by omega)).symm
    have hfT := hf T h (by omega)
    have hW := fiveFarWidth_pos hP
    have aT := a0 T
    have land : ∀ j, j ≠ e → j ≠ f →
        Rim (c T e) (c T f) (c (T + 1) j) ∨ InD o (c T e) ((Ψ + a T) ^ 2 * fiveFarWidth o (c T) e f) (c (T + 1) j) := fun j ja jb => by
      by_cases hj : c (T + 1) j = c T j
      · rw [hj]
        exact (hD j ja jb).imp id fun h => fiveBills_grow h hW.le Ψ0 (by linarith)
      · exact hb T h (by omega) j ja jb hj Ψ Ψ0 hD
    rw [outs_succ c f h, Finset.sum_Ico_succ_top h]
    by_cases hne : c (T + 1) f 0 = c T f 0
    · rw [ite_eq_right (not_not.2 hne)]
      have ef : c (T + 1) f = c T f := P_ext hne (by rw [hP'.lev, hP.lev, ee])
      refine ⟨Ψ + a T, by linarith, by push_cast; linarith, fun j ja jb => ?_⟩
      unfold FiveFarHeld fiveFarWidth
      rw [ee, ef]
      exact land j ja jb
    · rw [ite_eq_left hne]
      have hlt : o * c (T + 1) f 0 < o * c T f 0 := lt_of_le_of_ne hfT fun h => hne (by
        rcases hP.ho with h' | h' <;> rw [h'] at h <;> linarith)
      have hσ : f ∈ σ T := by
        by_contra hno
        exact hne (by rw [(run_rounds_idle hr T) f hno])
      have h1 := fiveFar_need hr hP Ψ0 hD hlt
      obtain ⟨s, hs, es⟩ := hr.step T
      have h4 : 4 * fiveFarWidth o (c T) e f ≤ fiveFarWidth o (c (T + 1)) e f := by
        have h2 := (pair_round (χ := χ) (col := col) (hr.inj T) (Pair.swap hP) hs hσ).2
        rw [← es] at h2
        have := h2 (by linarith)
        unfold fiveFarWidth; rw [ee]; linarith
      refine ⟨(Ψ + a T) / 2, by linarith, by push_cast; linarith, fun j ja jb => Or.inr ?_⟩
      rw [ee]
      have h5 : (Ψ + a T) ^ 2 * fiveFarWidth o (c T) e f ≤ ((Ψ + a T) / 2) ^ 2 * fiveFarWidth o (c (T + 1)) e f := by
        nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg (Ψ + a T))]
      have h7 : InD o (c T e) ((Ψ + a T) ^ 2 * fiveFarWidth o (c T) e f) (c (T + 1) j) := by
        rcases land j ja jb with h6 | h6
        · have := fiveFar_rim_inD hP h6
          exact this.mono (fiveBills_side this hW.le) (le_mul_of_one_le_left hW.le (one_le_pow₀ (by linarith)))
        · exact h6
      exact h7.mono (fiveBills_side h7 (by positivity)) h5

/-- In round `r` a robot below makes a move of `FiveBillsBig` that does not end on the true circle. -/
def FiveBillsBigRound (c : ℕ → Config n) (e f : Fin n) (r : ℕ) : Prop :=
  ∃ j, j ≠ e ∧ j ≠ f ∧ c (r + 1) j ≠ c r j ∧ ¬ Rim (c r e) (c r f) (c (r + 1) j) ∧ FiveBillsBig (c r) e f j (c (r + 1) j)

/-- **The widenings of one series against the bills, for every choice, no move excluded.**  For each round `r` let `v r ^ 2` times the distance
of the ends bound the columns of the robots in the sight of those that move to a place off the true circle.  Then half the number of widenings of `f`,
and what is left of `Φ`, are at most `Φ`, twice the sum of the `v r`, and `1` for each round with a move of `FiveBillsBig` off this circle. -/
theorem fiveBills_count (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (htT : t ≤ T) (H : ∀ r, t ≤ r → r ≤ T → Pair o (c r) e f)
    (hf : ∀ r, t ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0) (he : ∀ r, t ≤ r → r ≤ T → c r e = c t e)
    {Φ : ℝ} (Φ0 : 0 ≤ Φ) (h0 : ∀ j, j ≠ e → j ≠ f → FiveFarHeld o (c t) e f Φ j) (v : ℕ → ℝ) (v0 : ∀ r, 0 ≤ v r)
    (hv : ∀ r, t ≤ r → r < T → ∀ j, j ≠ e → j ≠ f → c (r + 1) j ≠ c r j → ¬ Rim (c r e) (c r f) (c (r + 1) j) →
      ∀ k, k ≠ j → SeesOpaque (c r) j k → o * c r e 0 - o * c r k 0 ≤ v r ^ 2 * fiveFarWidth o (c r) e f) :
    ∃ Ψ, 0 ≤ Ψ ∧ (outs c f t T : ℝ) / 2 + Ψ ≤
        Φ + 2 * ∑ r ∈ Finset.Ico t T, v r + ((Finset.Ico t T).filter fun r => FiveBillsBigRound c e f r).card ∧
      ∀ j, j ≠ e → j ≠ f → FiveFarHeld o (c T) e f Ψ j := by
  obtain ⟨Ψ, Ψ0, h1, h2⟩ := fiveBills_run hr htT H hf he Φ0 h0 (fun r => 2 * v r + if FiveBillsBigRound c e f r then 1 else 0)
    (fun r => by have := v0 r; split_ifs <;> linarith) fun r r1 r2 j ja jb hj => by
      have w0 := v0 r
      have hP := H r r1 (by omega)
      by_cases hR : Rim (c r e) (c r f) (c (r + 1) j)
      · exact fun _ _ _ => Or.inl hR
      obtain ⟨s, hs, es⟩ := hr.step r
      have K := fiveBills_move (m := m) (col := col) hχ (hr.inj r) hP (τ := σ r) hs ja jb w0 (hv r r1 r2 j ja jb hj hR)
      rw [← es] at K
      rcases K with K | K | ⟨K1, K2⟩
      · exact absurd K hj
      · exact fiveBills_mono hP (by positivity) (by split_ifs <;> linarith) K
      · rw [ite_eq_left (show FiveBillsBigRound c e f r from ⟨j, ja, jb, hj, hR, K1⟩), add_comm (2 * v r) 1]; exact K2
  refine ⟨Ψ, Ψ0, ?_, h2⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  linarith

/-- **`fiveFar_off` without the hypothesis on slips**, for every choice: `f` goes out in at most `2 Φ` rounds and six for each round with a move below
that ends off the true circle. -/
theorem fiveBills_off (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (htT : t ≤ T) (H : ∀ r, t ≤ r → r ≤ T → Pair o (c r) e f)
    (hf : ∀ r, t ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0) (he : ∀ r, t ≤ r → r ≤ T → c r e = c t e)
    {Φ : ℝ} (Φ0 : 0 ≤ Φ) (h0 : ∀ j, j ≠ e → j ≠ f → FiveFarHeld o (c t) e f Φ j) :
    (outs c f t T : ℝ) ≤ 2 * Φ + 6 * ((Finset.Ico t T).filter fun r => FiveFarOff c e f r).card := by
  obtain ⟨Ψ, Ψ0, h1, -⟩ := fiveBills_run hr htT H hf he Φ0 h0 (fun r => if FiveFarOff c e f r then 3 else 0)
    (fun r => by split_ifs <;> norm_num) fun r r1 r2 j ja jb hj => by
      by_cases hR : Rim (c r e) (c r f) (c (r + 1) j)
      · exact fun _ _ _ => Or.inl hR
      rw [ite_eq_left (show FiveFarOff c e f r from ⟨j, ja, jb, hj, hR⟩)]
      obtain ⟨s, hs, es⟩ := hr.step r
      have := fiveBills_three (m := m) (col := col) hχ (hr.inj r) (H r r1 (by omega)) (τ := σ r) hs ja jb
      rw [← es] at this
      exact this.resolve_left hj
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h1
  linarith

/-! ## The change of a series -/

/-- **What an end does in a round**, if it does not go inside: it keeps its place, or it goes out on its level by at least three times the distance of
the ends, and then a robot is outside the disc. -/
theorem fiveBills_end (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c r e 0 ≤ o * c (r + 1) e 0) :
    c (r + 1) e = c r e ∨ (c (r + 1) e 1 = c r e 1 ∧ 3 * fiveFarWidth o (c r) e f ≤ o * c (r + 1) e 0 - o * c r e 0 ∧
      ∃ j, j ≠ e ∧ j ≠ f ∧ ¬ Cap (c r e) (c r f) (c r j)) := by
  by_cases hσ : e ∈ σ r
  swap
  · exact Or.inl (run_rounds_idle hr r e hσ)
  obtain ⟨s, hs, es⟩ := hr.step r
  have R := round5 (m := m) (col := col) hχ (hr.inj r) (σ := σ r) hs
  rw [← es] at R
  have hb : Broad (c r) := by
    have := H.lt
    rcases H.ho with ho | ho <;> rw [ho] at this
    · exact ⟨f, e, by linarith⟩
    · exact ⟨e, f, by linarith⟩
  have hno : ¬ Over (c r) e := by
    rintro ⟨j, hj⟩
    exact absurd (series_bd H j).2.2 (not_le.2 hj)
  rcases R.top o e H.ho hb H.he hno with h | ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact Or.inl h
  · refine Or.inr ⟨h2, ?_, ?_⟩
    · have := (pair_round (χ := χ) (col := col) (hr.inj r) H hs hσ).2
      rw [← es] at this
      have := this h1
      unfold fiveFarWidth; linarith
    · rw [es] at h1
      exact out_outside (hr.inj r) H hs h1
  · linarith

/-- One end goes out by `E ≥ 3 W`, the other by `F ≥ 0`: the disc over the first, at its new place. -/
theorem fiveBills_out_one {X Y W E F D δ : ℝ} (X0 : 0 ≤ X) (Y0 : 0 ≤ Y) (hW : 0 < W) (hXY : X + Y = W) (hE : 3 * W ≤ E) (F0 : 0 ≤ F)
    (hD : D ^ 2 ≤ (δ * W) ^ 2) : D ^ 2 ≤ (X + E) * ((1 + δ ^ 2 / 12) * (W + E + F) - (X + E)) := by
  have h1 : 3 * W * (4 * W) ≤ (X + E) * (W + E + F) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ δ ^ 2 / 12 by positivity)
  have h3 : 0 ≤ (X + E) * (Y + F) := mul_nonneg (by linarith) (by linarith)
  have e1 : (X + E) * ((1 + δ ^ 2 / 12) * (W + E + F) - (X + E)) = (X + E) * (Y + F) + δ ^ 2 / 12 * ((X + E) * (W + E + F)) := by
    rw [← hXY]; ring
  rw [e1]
  nlinarith

/-- Both ends go out, by `E` and `F`, each at least `3 W`: the disc over the first. -/
theorem fiveBills_out_both {X Y W E F D δ : ℝ} (X0 : 0 ≤ X) (Y0 : 0 ≤ Y) (hW : 0 < W) (hXY : X + Y = W) (hE : 3 * W ≤ E) (hF : 3 * W ≤ F)
    (hD : D ^ 2 ≤ (δ * W) ^ 2) :
    D ^ 2 ≤ (X + E) * (((W + E) / (W + E + F) + δ ^ 2 / 21) * (W + E + F) - (X + E)) := by
  have hS : W + E + F ≠ 0 := by linarith
  have h1 : 3 * W * (7 * W) ≤ (X + E) * (W + E + F) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ δ ^ 2 / 21 by positivity)
  have h3 : 0 ≤ (X + E) * Y := mul_nonneg (by linarith) Y0
  have e1 : (X + E) * (((W + E) / (W + E + F) + δ ^ 2 / 21) * (W + E + F) - (X + E)) =
      (X + E) * Y + δ ^ 2 / 21 * ((X + E) * (W + E + F)) := by
    have e2 := div_mul_cancel₀ (W + E) hS
    linear_combination (X + E) * e2 - (X + E) * hXY
  rw [e1]
  nlinarith

/-- **What the next series starts with**: the end `e`, from which `Φ` is measured, goes out in round `r`, and `f` does not go inside.  If the moves of this
round cost at most `a`, and `M` is at least `1` and `Φ + a`, then from the new place of `e` all robots below keep `sqrt (1 + M ^ 4 / 48)`. -/
theorem fiveBills_change (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (H' : Pair o (c (r + 1)) e f)
    (he : o * c r e 0 < o * c (r + 1) e 0) (hf : o * c (r + 1) f 0 ≤ o * c r f 0) {Φ a M : ℝ} (Φ0 : 0 ≤ Φ) (a0 : 0 ≤ a)
    (h0 : ∀ j, j ≠ e → j ≠ f → FiveFarHeld o (c r) e f Φ j)
    (hb : ∀ j, j ≠ e → j ≠ f → c (r + 1) j ≠ c r j → FiveBillsPays o (c r) e f (c (r + 1) j) a) (M1 : 1 ≤ M) (hM : Φ + a ≤ M) :
    ∀ j, j ≠ e → j ≠ f → FiveFarHeld o (c (r + 1)) e f √(1 + M ^ 4 / 48) j := fun j je jf => by
  have hW := fiveFarWidth_pos H
  obtain ⟨l1, l2, -⟩ := (fiveBills_end hχ hr H he.le).resolve_left fun h => by rw [h] at he; exact lt_irrefl _ he
  have h1 : InD o (c r e) (M ^ 2 * fiveFarWidth o (c r) e f) (c (r + 1) j) := by
    have h2 : Rim (c r e) (c r f) (c (r + 1) j) ∨ InD o (c r e) ((Φ + a) ^ 2 * fiveFarWidth o (c r) e f) (c (r + 1) j) := by
      by_cases hj : c (r + 1) j = c r j
      · rw [hj]; exact (h0 j je jf).imp id fun h => fiveBills_grow h hW.le Φ0 (by linarith)
      · exact hb j je jf hj Φ Φ0 h0
    rcases h2 with h2 | h2
    · have h3 := fiveFar_rim_inD H h2
      exact h3.mono (fiveBills_side h3 hW.le) (le_mul_of_one_le_left hW.le (one_le_pow₀ M1))
    · exact fiveBills_grow h2 hW.le (by linarith) hM
  have X0 := fiveBills_side h1 (by positivity)
  have s1 := (H'.strict je jf).1
  right
  unfold InD at h1 ⊢
  rw [Real.sq_sqrt (by positivity), l1]
  obtain ⟨X, hX⟩ : ∃ X, X = o * c r e 0 - o * c (r + 1) j 0 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = o * c (r + 1) e 0 - o * c r e 0 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = o * c r f 0 - o * c (r + 1) f 0 := ⟨_, rfl⟩
  obtain ⟨W, hW'⟩ : ∃ W, W = fiveFarWidth o (c r) e f := ⟨_, rfl⟩
  have eW : fiveFarWidth o (c (r + 1)) e f = W + E + F := by rw [hW', hE, hF]; unfold fiveFarWidth; ring
  have eX : o * c (r + 1) e 0 - o * c (r + 1) j 0 = X + E := by rw [hX, hE]; ring
  have hXW : X < W + F := by
    have : W + F = o * c r e 0 - o * c (r + 1) f 0 := by rw [hW', hF]; unfold fiveFarWidth; ring
    rw [hX, this]; linarith
  rw [← hX, ← hW'] at h1
  rw [← hX] at X0
  rw [← hW'] at hW l2
  rw [← hE] at l2
  rw [eW, eX]
  have hD : (c (r + 1) j 1 - c r e 1) ^ 2 ≤ (M ^ 2 / 2 * W) ^ 2 := by nlinarith [sq_nonneg (X - M ^ 2 * W / 2)]
  have k1 : 3 * W * (4 * W) ≤ (X + E) * (W + E + F) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have k2 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ M ^ 4 / 48 by positivity)
  have k3 : 0 ≤ (X + E) * (W + F - X) := mul_nonneg (by linarith) (by linarith)
  have e1 : (X + E) * ((1 + M ^ 4 / 48) * (W + E + F) - (X + E)) =
      (X + E) * (W + F - X) + M ^ 4 / 48 * ((X + E) * (W + E + F)) := by ring
  rw [e1]
  nlinarith

/-! ## All series, as long as no end goes inside -/

theorem fiveBills_width_swap (o : ℝ) (p : Config n) (e f : Fin n) : fiveFarWidth (-o) p f e = fiveFarWidth o p e f := by
  unfold fiveFarWidth; ring

theorem fiveBills_cap_swap {p : Config n} (H : Pair o p e f) (z : P) : Cap (p f) (p e) z ↔ Cap (p e) (p f) z := by
  unfold Cap; rw [H.lev]; constructor <;> intro h <;> linarith

/-- **The state of the count over all series**: each robot below is in the disc over the two ends, or in the disc over `e` with `A ^ 2` times the distance
of the ends and in the one over `f` with `B ^ 2` times this distance; and nobody is deeper than `δ` times this distance. -/
def FiveBillsState (o : ℝ) (p : Config n) (e f : Fin n) (A B δ : ℝ) : Prop :=
  ∀ i, i ≠ e → i ≠ f → (Cap (p e) (p f) (p i) ∨
    (InD o (p e) (A ^ 2 * fiveFarWidth o p e f) (p i) ∧ InD (-o) (p f) (B ^ 2 * fiveFarWidth o p e f) (p i))) ∧
    p e 1 - p i 1 ≤ δ * fiveFarWidth o p e f

/-- Robots outside need `A > 1`. -/
theorem fiveBills_need {p : Config n} (H : Pair o p e f) {A : ℝ} (A0 : 0 ≤ A) {z : P} (h : InD o (p e) (A ^ 2 * fiveFarWidth o p e f) z)
    (hz : ¬ Cap (p e) (p f) z) : 1 < A := by
  by_contra hno
  have hW := fiveFarWidth_pos H
  exact hz ((inD_iff H.ho _ _ _).2 (h.mono (fiveBills_side h (by positivity)) (mul_le_of_le_one_left hW.le (pow_le_one₀ A0 (not_lt.1 hno)))))

/-- A landing outside costs at most `4`, seen from one end. -/
theorem fiveBills_stray {p : Config n} (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) {A : ℝ} (A0 : 0 ≤ A)
    (hall : ∀ i, i ≠ e → i ≠ f → Cap (p e) (p f) (p i) ∨ InD o (p e) (A ^ 2 * fiveFarWidth o p e f) (p i)) {j : Fin n} (je : j ≠ e) (jf : j ≠ f)
    (hj : step5 χ n m col τ s p j ≠ p j) (hc : ¬ Cap (p e) (p f) (step5 χ n m col τ s p j)) :
    InD o (p e) ((A + 4) ^ 2 * fiveFarWidth o p e f) (step5 χ n m col τ s p j) := by
  have hW := fiveFarWidth_pos H
  have h1 : (1 : ℝ) ≤ max 1 A := le_max_left _ _
  have h := ((fiveBills_three (m := m) (col := col) hχ hp H (τ := τ) hs je jf).resolve_left hj) (max 1 A) (by linarith) fun i ie jf => Or.inr (by
    rcases hall i ie jf with h | h
    · have h : InD o (p e) (fiveFarWidth o p e f) (p i) := (inD_iff H.ho _ _ _).1 h
      exact h.mono (fiveBills_side h hW.le) (le_mul_of_one_le_left hW.le (one_le_pow₀ h1))
    · exact fiveBills_grow h hW.le A0 (le_max_right _ _))
  exact fiveBills_grow (h.resolve_left fun h => hc (le_of_eq h)) hW.le (by linarith)
    (by linarith [max_le (show (1 : ℝ) ≤ 1 + A by linarith) (show A ≤ 1 + A by linarith)])

/-- In round `r` an end goes out, or both do. -/
def FiveBillsWide (c : ℕ → Config n) (e f : Fin n) (r : ℕ) : Prop := c (r + 1) e 0 ≠ c r e 0 ∨ c (r + 1) f 0 ≠ c r f 0

/-- How many such rounds there are from `t` to `T - 1`. -/
def fiveBillsWides (c : ℕ → Config n) (e f : Fin n) (t T : ℕ) : ℕ := ((Finset.Ico t T).filter fun r => FiveBillsWide c e f r).card

theorem fiveBills_num_one {δ : ℝ} (h : 1 / 2 ≤ δ) : √(1 + δ ^ 2 / 12) + max (δ / 4) (1 / 2) ≤ 5 / 4 + δ := by
  have : √(1 + δ ^ 2 / 12) ≤ 5 / 4 + δ - max (δ / 4) (1 / 2) := by
    rcases max_cases (δ / 4) (1 / 2) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩ <;> nlinarith
  linarith

theorem fiveBills_num_both {δ a b : ℝ} (h : 1 / 2 ≤ δ) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (hab : a + b ≤ 8 / 7 + 2 * δ ^ 2 / 21) :
    √a + √b + max (δ / 4) (1 / 2) ≤ 7 / 4 + δ := by
  have ea := Real.sq_sqrt a0
  have eb := Real.sq_sqrt b0
  have h1 : (√a + √b) ^ 2 ≤ 16 / 7 + 4 * δ ^ 2 / 21 := by nlinarith [sq_nonneg (√a - √b)]
  have : √a + √b ≤ 7 / 4 + δ - max (δ / 4) (1 / 2) := by
    rcases max_cases (δ / 4) (1 / 2) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;>
      refine le_of_sq_le_sq (le_trans ‹_› ?_) (by linarith) <;> nlinarith
  linarith

/-- **One round of the count over all series**, for every choice: a round in which an end goes out, or both, lowers `A + B + δ` by at least `1 / 4`, a round
with a landing outside raises it by at most `17 / 2`, and no other round raises it. -/
theorem fiveBills_round (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (H' : Pair o (c (r + 1)) e f)
    (he : o * c r e 0 ≤ o * c (r + 1) e 0) (hf : o * c (r + 1) f 0 ≤ o * c r f 0) {A B δ : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B) (δ0 : 1 / 2 ≤ δ)
    (hS : FiveBillsState o (c r) e f A B δ) :
    ∃ A' B' δ', 0 ≤ A' ∧ 0 ≤ B' ∧ 1 / 2 ≤ δ' ∧ FiveBillsState o (c (r + 1)) e f A' B' δ' ∧
      (if FiveBillsWide c e f r then 1 / 4 else 0) + (A' + B' + δ') ≤ A + B + δ + if Stray c e f r then 17 / 2 else 0 := by
  have hW := fiveFarWidth_pos H
  obtain ⟨W, hW'⟩ : ∃ W, W = fiveFarWidth o (c r) e f := ⟨_, rfl⟩
  -- the moves
  obtain ⟨A1, B1, δ1, a1, b1, d1, land, sum⟩ : ∃ A1 B1 δ1, A ≤ A1 ∧ B ≤ B1 ∧ δ ≤ δ1 ∧
      (∀ j, j ≠ e → j ≠ f → (Cap (c r e) (c r f) (c (r + 1) j) ∨ (InD o (c r e) (A1 ^ 2 * W) (c (r + 1) j) ∧
        InD (-o) (c r f) (B1 ^ 2 * W) (c (r + 1) j))) ∧ c r e 1 - c (r + 1) j 1 ≤ δ1 * W) ∧
      A1 + B1 + δ1 = A + B + δ + if Stray c e f r then 17 / 2 else 0 := by
    have capd : ∀ z, Cap (c r e) (c r f) z → c r e 1 - z 1 ≤ δ * W := fun z hz => by
      have h1 := (inD_iff H.ho _ _ _).1 hz
      unfold InD at h1
      change _ ≤ _ * (fiveFarWidth o (c r) e f - _) at h1
      rw [← hW'] at h1 hW
      have h2 : (c r e 1 - z 1) ^ 2 ≤ (W / 2) ^ 2 := by nlinarith [sq_nonneg (o * c r e 0 - o * z 0 - W / 2)]
      have h3 := (abs_le_of_sq_le_sq' h2 (by linarith)).2
      nlinarith
    by_cases hR : Stray c e f r
    · rw [ite_eq_left hR]
      refine ⟨A + 4, B + 4, δ + 1 / 2, by linarith, by linarith, by linarith, fun j je jf => ?_, by ring⟩
      obtain ⟨s, hs, es⟩ := hr.step r
      by_cases hj : c (r + 1) j = c r j
      · rw [hj, hW']
        obtain ⟨h1, h2⟩ := hS j je jf
        exact ⟨h1.imp id fun h => ⟨fiveBills_grow h.1 hW.le A0 (by linarith), fiveBills_grow h.2 hW.le B0 (by linarith)⟩, by linarith⟩
      have hd := fiveBills_depth (m := m) (col := col) hχ (hr.inj r) H (τ := σ r) hs je jf (show 0 ≤ δ by linarith)
        fun i a b => (hS i a b).2
      rw [← es, ← hW'] at hd
      refine ⟨or_iff_not_imp_left.2 fun hc => ⟨?_, ?_⟩, hd⟩
      · have := fiveBills_stray (m := m) (col := col) hχ (hr.inj r) H (τ := σ r) hs A0 (fun i a b => (hS i a b).1.imp id fun h => h.1) je jf
          (by rw [← es]; exact hj) (by rw [← es]; exact hc)
        rwa [← es, ← hW'] at this
      · have := fiveBills_stray (m := m) (col := col) hχ (hr.inj r) (Pair.swap H) (τ := σ r) hs B0
          (fun i a b => (hS i b a).1.imp (fiveBills_cap_swap H _).2 fun h => by rw [fiveBills_width_swap]; exact h.2) jf je
          (by rw [← es]; exact hj) (by rw [← es]; exact fun h => hc ((fiveBills_cap_swap H _).1 h))
        rwa [← es, fiveBills_width_swap, ← hW'] at this
    · rw [ite_eq_right hR]
      refine ⟨A, B, δ, le_rfl, le_rfl, le_rfl, fun j je jf => ?_, by ring⟩
      by_cases hj : c (r + 1) j = c r j
      · rw [hj, hW']; exact hS j je jf
      have hc : Cap (c r e) (c r f) (c (r + 1) j) := by
        by_contra hc
        exact hR ⟨j, je, jf, hj, hc⟩
      exact ⟨Or.inl hc, capd _ hc⟩
  rw [← sum]
  -- the ends
  have Ke := fiveBills_end hχ hr H he
  have Kf := fiveBills_end hχ hr (Pair.swap H) (by linarith)
  rw [fiveBills_width_swap] at Kf
  have need : (∃ j, j ≠ e ∧ j ≠ f ∧ ¬ Cap (c r e) (c r f) (c r j)) → 1 < A1 ∧ 1 < B1 := by
    rintro ⟨j, je, jf, hj⟩
    obtain ⟨h1, h2⟩ := (hS j je jf).1.resolve_left hj
    exact ⟨(fiveBills_need H A0 h1 hj).trans_le a1, (fiveBills_need (Pair.swap H) B0 (by rw [fiveBills_width_swap]; exact h2)
      fun h => hj ((fiveBills_cap_swap H _).1 h)).trans_le b1⟩
  have need' : (∃ j, j ≠ f ∧ j ≠ e ∧ ¬ Cap (c r f) (c r e) (c r j)) → 1 < A1 ∧ 1 < B1 := by
    rintro ⟨j, jf, je, hj⟩
    exact need ⟨j, je, jf, fun h => hj ((fiveBills_cap_swap H _).2 h)⟩
  have le1 : c (r + 1) e 1 = c r e 1 := by
    rcases Ke with h | ⟨h, -⟩
    · rw [h]
    · exact h
  have lf1 : c (r + 1) f 1 = c r e 1 := by rw [H'.lev, le1]
  obtain ⟨E, hE⟩ : ∃ E, E = o * c (r + 1) e 0 - o * c r e 0 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = o * c r f 0 - o * c (r + 1) f 0 := ⟨_, rfl⟩
  have E0 : 0 ≤ E := by linarith
  have F0 : 0 ≤ F := by linarith
  have eW : fiveFarWidth o (c (r + 1)) e f = W + E + F := by rw [hW', hE, hF]; unfold fiveFarWidth; ring
  rw [← hW'] at Ke Kf hW
  have hXY : ∀ z : P, (o * c r e 0 - o * z 0) + (-o * c r f 0 - -o * z 0) = W := fun z => by rw [hW']; unfold fiveFarWidth; ring
  have side : ∀ j, j ≠ e → j ≠ f → 0 ≤ o * c r e 0 - o * c (r + 1) j 0 ∧ 0 ≤ -o * c r f 0 - -o * c (r + 1) j 0 := fun j je jf => by
    rcases (land j je jf).1 with h | ⟨h1, h2⟩
    · refine ⟨fiveBills_side ((inD_iff H.ho _ _ _).1 h) ?_, fiveBills_side ((inD_iff (Pair.swap H).ho _ _ _).1 ((fiveBills_cap_swap H _).2 h)) ?_⟩
      · linarith [H.lt]
      · linarith [H.lt]
    · exact ⟨fiveBills_side h1 (by positivity), fiveBills_side h2 (by positivity)⟩
  have eX : ∀ z : P, o * c (r + 1) e 0 - o * z 0 = (o * c r e 0 - o * z 0) + E := fun z => by rw [hE]; ring
  have eY : ∀ z : P, -o * c (r + 1) f 0 - -o * z 0 = (-o * c r f 0 - -o * z 0) + F := fun z => by rw [hF]; ring
  have capk : ∀ j, j ≠ e → j ≠ f → Cap (c r e) (c r f) (c (r + 1) j) → Cap (c (r + 1) e) (c (r + 1) f) (c (r + 1) j) := fun j je jf h => by
    obtain ⟨s1, s2⟩ := side j je jf
    rw [cap_sign H.ho] at h ⊢
    rw [le1]
    refine h.trans (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
  have deep : ∀ j, j ≠ e → j ≠ f → (c (r + 1) j 1 - c r e 1) ^ 2 ≤ (δ1 * W) ^ 2 := fun j je jf => by
    have h1 := (land j je jf).2
    have h2 := H'.low j je jf
    rw [le1] at h2
    rw [show (c (r + 1) j 1 - c r e 1) ^ 2 = (c r e 1 - c (r + 1) j 1) ^ 2 by ring]
    exact pow_le_pow_left₀ (by linarith) h1 2
  -- the depth after a widening
  have shal : 3 * W ≤ E + F → ∀ j, j ≠ e → j ≠ f → c (r + 1) e 1 - c (r + 1) j 1 ≤ max (δ1 / 4) (1 / 2) * fiveFarWidth o (c (r + 1)) e f :=
    fun h j je jf => by
      rw [le1, eW]
      refine (land j je jf).2.trans ?_
      have h1 := mul_le_mul (le_max_left (δ1 / 4) (1 / 2)) (show 4 * W ≤ W + E + F by linarith) (by positivity)
        (le_trans (by norm_num) (le_max_right (δ1 / 4) (1 / 2)))
      linarith
  have half : ∀ B, W * 4 ≤ W + E + F → B ^ 2 * W ≤ (B / 2) ^ 2 * (W + E + F) := fun B h => by
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg B)]
  have d2 : (1 : ℝ) / 2 ≤ max (δ1 / 4) (1 / 2) := le_max_right _ _
  have ite4 : (if FiveBillsWide c e f r then (1 : ℝ) / 4 else 0) ≤ 1 / 4 := by split_ifs <;> norm_num
  rcases Ke with Ke | ⟨-, Ke, Ne⟩ <;> rcases Kf with Kf | ⟨-, Kf, Nf⟩
  · -- both ends keep their places
    refine ⟨A1, B1, δ1, by linarith, by linarith, by linarith, fun j je jf => ?_, ?_⟩
    · have : fiveFarWidth o (c (r + 1)) e f = W := by unfold fiveFarWidth; rw [Ke, Kf, hW']; rfl
      rw [this, Ke, Kf]
      exact land j je jf
    · rw [ite_eq_right (by rintro (h | h); exacts [h (by rw [Ke]), h (by rw [Kf])])]; linarith
  · -- only `f` goes out
    obtain ⟨n1, n2⟩ := need' Nf
    have hF3 : 3 * W ≤ F := by rw [hF]; linarith
    refine ⟨A1 / 2, √(1 + δ1 ^ 2 / 12), max (δ1 / 4) (1 / 2), by linarith, Real.sqrt_nonneg _, d2,
      fun j je jf => ⟨?_, shal (by linarith) j je jf⟩, ?_⟩
    · obtain ⟨s1, s2⟩ := side j je jf
      refine (land j je jf).1.imp (capk j je jf) fun h => ⟨?_, ?_⟩
      · rw [eW, Ke]; exact h.1.mono s1 (half A1 (by linarith))
      · unfold InD
        rw [Real.sq_sqrt (by positivity), eW, eY, lf1, show W + E + F = W + F + E by ring]
        exact fiveBills_out_one s2 s1 hW (by rw [add_comm]; exact hXY _) hF3 E0 (deep j je jf)
    · linarith [fiveBills_num_one (show 1 / 2 ≤ δ1 by linarith)]
  · -- only `e` goes out
    obtain ⟨n1, n2⟩ := need Ne
    have hE3 : 3 * W ≤ E := by rw [hE]; exact Ke
    refine ⟨√(1 + δ1 ^ 2 / 12), B1 / 2, max (δ1 / 4) (1 / 2), Real.sqrt_nonneg _, by linarith, d2,
      fun j je jf => ⟨?_, shal (by linarith) j je jf⟩, ?_⟩
    · obtain ⟨s1, s2⟩ := side j je jf
      refine (land j je jf).1.imp (capk j je jf) fun h => ⟨?_, ?_⟩
      · unfold InD
        rw [Real.sq_sqrt (by positivity), eW, eX, le1]
        exact fiveBills_out_one s1 s2 hW (hXY _) hE3 F0 (deep j je jf)
      · rw [eW, Kf]; exact h.2.mono s2 (half B1 (by linarith))
    · linarith [fiveBills_num_one (show 1 / 2 ≤ δ1 by linarith)]
  · -- both go out
    obtain ⟨n1, n2⟩ := need Ne
    have hE3 : 3 * W ≤ E := by rw [hE]; exact Ke
    have hF3 : 3 * W ≤ F := by rw [hF]; linarith
    have hS0 : 0 < W + E + F := by linarith
    have p1 : 0 ≤ (W + E) / (W + E + F) + δ1 ^ 2 / 21 := by positivity
    have p2 : 0 ≤ (W + F) / (W + E + F) + δ1 ^ 2 / 21 := by positivity
    refine ⟨√((W + E) / (W + E + F) + δ1 ^ 2 / 21), √((W + F) / (W + E + F) + δ1 ^ 2 / 21), max (δ1 / 4) (1 / 2), Real.sqrt_nonneg _,
      Real.sqrt_nonneg _, d2, fun j je jf => ⟨?_, shal (by linarith) j je jf⟩, ?_⟩
    · obtain ⟨s1, s2⟩ := side j je jf
      refine Or.inr ⟨?_, ?_⟩
      · unfold InD
        rw [Real.sq_sqrt p1, eW, eX, le1]
        exact fiveBills_out_both s1 s2 hW (hXY _) hE3 hF3 (deep j je jf)
      · unfold InD
        rw [Real.sq_sqrt p2, eW, eY, lf1, show W + E + F = W + F + E by ring]
        exact fiveBills_out_both s2 s1 hW (by rw [add_comm]; exact hXY _) hF3 hE3 (deep j je jf)
    · have h7 : (W + E) / (W + E + F) + (W + F) / (W + E + F) ≤ 8 / 7 := by
        rw [← add_div, div_le_div_iff₀ hS0 (by norm_num)]; linarith
      linarith [fiveBills_num_both (show 1 / 2 ≤ δ1 by linarith) p1 p2 (by linarith)]

/-- **The widenings over all series against the landings outside, for every choice.**  From `t` to `T` the ends stay level and above all others and no end
goes inside; both may go out, in any order, also in one round.  A quarter of the number of rounds in which an end goes out, and what is left of
`A + B + δ`, are at most `A + B + δ` at `t` and `17 / 2` for each round with a landing outside. -/
theorem fiveBills_series (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (htT : t ≤ T) (H : ∀ r, t ≤ r → r ≤ T → Pair o (c r) e f)
    (he : ∀ r, t ≤ r → r < T → o * c r e 0 ≤ o * c (r + 1) e 0) (hf : ∀ r, t ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0)
    {A B δ : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B) (δ0 : 1 / 2 ≤ δ) (h0 : FiveBillsState o (c t) e f A B δ) :
    ∃ A' B' δ', 0 ≤ A' ∧ 0 ≤ B' ∧ 1 / 2 ≤ δ' ∧ FiveBillsState o (c T) e f A' B' δ' ∧
      (fiveBillsWides c e f t T : ℝ) / 4 + (A' + B' + δ') ≤ A + B + δ + 17 / 2 * strays c e f t T := by
  induction T, htT using Nat.le_induction with
  | base => exact ⟨A, B, δ, A0, B0, δ0, h0, by simp [fiveBillsWides, strays]⟩
  | succ T h ih =>
    obtain ⟨A1, B1, δ1, a1, b1, d1, h1, h2⟩ := ih (fun r a b => H r a (by omega)) (fun r a b => he r a (by omega)) fun r a b => hf r a (by omega)
    obtain ⟨A2, B2, δ2, a2, b2, d2, h3, h4⟩ := fiveBills_round hχ hr (H T h (by omega)) (H (T + 1) (by omega) le_rfl) (he T h (by omega))
      (hf T h (by omega)) a1 b1 d1 h1
    refine ⟨A2, B2, δ2, a2, b2, d2, h3, ?_⟩
    have e1 : (fiveBillsWides c e f t (T + 1) : ℝ) = fiveBillsWides c e f t T + if FiveBillsWide c e f T then 1 else 0 := by
      unfold fiveBillsWides; rw [Finset.card_filter, Finset.card_filter, Finset.sum_Ico_succ_top h]; push_cast; rfl
    rw [e1, strays_succ c e f h]
    push_cast
    split_ifs at h4 ⊢ <;> linarith

/-- **From a state with all robots in the disc over the ends**, for every choice: until an end goes inside, the ends go out in at most `2` rounds and `34`
for each round with a landing outside, over all series together. -/
theorem fiveBills_settled (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (htT : t ≤ T) (H : ∀ r, t ≤ r → r ≤ T → Pair o (c r) e f)
    (he : ∀ r, t ≤ r → r < T → o * c r e 0 ≤ o * c (r + 1) e 0) (hf : ∀ r, t ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0)
    (h0 : ∀ j, j ≠ e → j ≠ f → Cap (c t e) (c t f) (c t j)) : fiveBillsWides c e f t T ≤ 2 + 34 * strays c e f t T := by
  have hP := H t le_rfl htT
  have hW := fiveFarWidth_pos hP
  obtain ⟨A, B, δ, a0, b0, d0, -, h⟩ := fiveBills_series hχ hr htT H he hf le_rfl le_rfl le_rfl fun j je jf => ⟨Or.inl (h0 j je jf), by
    have h1 := (inD_iff hP.ho _ _ _).1 (h0 j je jf)
    unfold InD at h1
    change _ ≤ _ * (fiveFarWidth o (c t) e f - _) at h1
    have h2 : (c t e 1 - c t j 1) ^ 2 ≤ (fiveFarWidth o (c t) e f / 2) ^ 2 := by
      nlinarith [sq_nonneg (o * c t e 0 - o * c t j 0 - fiveFarWidth o (c t) e f / 2)]
    have := (abs_le_of_sq_le_sq' h2 (by linarith)).2
    linarith⟩
  have : (fiveBillsWides c e f t T : ℝ) ≤ 2 + 34 * strays c e f t T := by linarith
  exact_mod_cast this

end Series

end

end MobilityMatters.Survey.Separation.Opaque.FiveBills
