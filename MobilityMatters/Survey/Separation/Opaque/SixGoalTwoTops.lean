module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalHiddenOut

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): six robots reach level ends from every start

Hub task #7501 (continues #7495, `Opaque/SixGoalHiddenOut.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for
[Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the ends that go inside belong to Lemma 3, pp. 18-19).
**Item (4) of the task: `SixGoalFewRoundsLevels χ 6 5` holds for every `Chooser χ`** (`sixGoalTwoTops_levels`): before level ends the ends of six robots go inwards at at most five different top levels, from every start.  With `sixGoalFewRounds_level` (#7441)
**the ends are level within 180 epochs from every start of six robots** (`sixGoalTwoTops_level`).  No start is missing: items (1), (2) and (3) are cases of `sixGoalTwoTops_broad`, with the constant 4.
What is counted are the **top levels** at which an end goes inwards, not the rounds: at one top level this file does not bound the number of departures (`sixGoalFewRounds_few` bounds it for one of the two ends).
**`Goal3` for six robots, `FiveCircleFlagGoal χ 6 K`, stays OPEN for every `K`**: what happens after level ends is not treated here.  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not results.  `Outer o p e`: `e` is the end of the side `o` (`1` or `-1`).
`Level p`: the ends are level.  `Broad p`: the robots are not all in one column.  A departure (`Departure`, `FiveLosses.DepartsAt o` for the side `o`): an end goes inwards in this round.  A top robot is a robot on the highest level that is occupied.
`SixGoalTurnsRound χ col τ s p q` (#7467) is "Round" in the table: `Chooser χ`, one round of `step5` from `p` to `q`, both with distinct positions, `Broad p`, `p` not `Level`.  `sixGoalTwoTopsLevels c r T` is the set of the top levels of the rounds from `r` to `T - 1` with a departure.
"No level ends" means: not `Level` in the rounds from `r` to `T - 1`.

| source | Lean name | status |
|---|---|---|
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |
| p. 23, `Goal3` for six robots in `K` epochs | `FiveCircleFlag.FiveCircleFlagGoal χ 6 K` | OPEN for every `K`, neither proved nor refuted |
| **(4) the ends go inwards at at most five top levels before level ends**, every start | `sixGoalTwoTops_levels` (`SixGoalFewRoundsLevels χ 6 5`), `sixGoalTwoTops_all` | PROVED for `n = 6`, hypotheses: `Chooser χ`; in the definition: `Run`, no level ends |
| **level ends within 180 epochs from every start** | `sixGoalTwoTops_level` | PROVED for `n = 6`, hypothesis: `Chooser χ`; in the definition: `Run`, 180 epochs |
| **at most four top levels with a departure** from a start that is not in one column; fewer than 150 epochs without level ends | `sixGoalTwoTops_broad`, `sixGoalTwoTops_epochs` | PROVED for `n = 6`, hypotheses: `Chooser χ`, `Run`, `Broad` in round `r`, no level ends; for `_epochs` also `Epochs σ N t u` |
| **(1) exactly two top robots**: the same bound 4 | `sixGoalTwoTops_twoTops` | PROVED for `n = 6`, hypotheses: `Chooser χ`, `Run`, in round `r` two robots are on one level and all others lower, no level ends.  It is not used that the two are between the ends, nor that the others are lower |
| **(2) a lone top robot `z` with robots strictly on both sides, whoever is in its column**: the same bound 4 | `sixGoalTwoTops_column` | PROVED for `n = 6`, hypotheses: `Chooser χ`, `Run`, this in round `r`, no level ends.  Only a robot strictly on one side is used |
| (3) three or more top robots, or an end among the top robots | `sixGoalTwoTops_broad` | PROVED, the bound 4, as above (two robots on one level are in two columns) |
| if the top level drops in a round in which the end `e` goes inwards, there is exactly one other top robot | `sixGoalTwoTops_two` | PROVED for `n = 6`, hypotheses: Round, `e` is an end and goes inwards, all robots are lower than the old top level after the round |
| after a departure the top level does not drop by two sinking top robots between low ends | `sixGoalTwoTops_noSink` | PROVED for `n = 6`, hypotheses: `Chooser χ`, `Run`, `Broad`, a departure in round `d`, the same top level from round `d` to round `k > d`, no `Pair` in these rounds (weakened from "no level ends" in #7512); it excludes that in round `k` both ends are low, two robots are on top, and after it nobody is on this level |
| `e` goes inwards and the other top robot `z` sinks: `z` ends the round alone in its column with a robot strictly on each side | `SixGoalTwoTopsLeave.free` | PROVED for `n = 6`, hypotheses: Round, `SixGoalTwoTopsLeave`, the departure |
| in the same round: an end is then alone on top, or `z` is, or `z` and a new end `g` are the two top robots | `SixGoalTwoTopsLeave.tops` | PROVED for `n = 6`, hypotheses: Round, `SixGoalTwoTopsLeave`, the departure, no `Pair` after the round (weakened from "not `Level`" in #7512) |
| after this round at most three departures (rounds) before level ends | `SixGoalTwoTopsLeave.count` | PROVED for `n = 6`, hypotheses: `Chooser χ`, `Run`, `Broad`, `SixGoalTwoTopsLeave`, the departure, no level ends |
| from `z` and an end as the two top robots, three robots on the side of this end and two on the other: at most three departures | `SixGoalTwoTopsWait.count` | PROVED for `n = 6`, hypotheses: `Chooser χ`, `Run`, `Broad`, `SixGoalTwoTopsWait`, no level ends |
| nobody goes along a circle over `A`, `B` if a robot higher than these two is between their columns or in one of them | `sixGoalTwoTops_above` | PROVED for every `n`, hypotheses: distinct positions, `SixGoalPassingPair` |

`SixGoalTwoTopsLeave m o p q z e h f`: in the round from `p` to `q` the end `e` of the side `o` goes inwards (`FiveGoalGo`, with `h` on the heir place), `z` is the only other top robot and sinks, `f` is the other end.

`SixGoalTwoTopsRound` is `SixGoalTurnsRound` with "no `Pair`" in place of "not `Level`"; what an end that goes inwards sees (`.go`, `.past`), who stays on top (`.back`) and which top robots rest (`sixGoalTwoTops_rests`) hold for it, for every `n` (#7512).

## The argument

1. *The first departure.*  Let `d` be the first round with a departure and `M` its top level.  All departures before the top level drops are at `M`.  By `sixGoalFewRounds_drop` it drops in one of two ways.
2. *Two top robots between low ends sink* (`sixGoalTwoTops_noSink`).  The first and the last of them, `z1` and `z2`, rested since round `d`.  Since `z1` sinks, all robots further out than `z2` are hidden from it, by a robot `X` between them; and `X` hides the other end `F` from `z2`.
   With `e` and its heir `h` these are six robots.  In round `d` both `F` and, if it is low, `X` were behind `h`, seen from `e`.  `F` sees `z1`, so it would climb to `M`; hence it rested, and so did a low `X`.  Then `z2` is on the line through `e` and `h`: impossible.
   If `X` was on level `M` in round `d`, it sank by a short move and is not steep enough to hide `F`.
3. *An end `e` goes inwards.*  Then there is one more top robot, `z` (`sixGoalTwoTops_two`): otherwise the first top robot sinks, a robot `X` hides `h` from it, and `h` hides `X` from `e`; so `h` would be deeper than itself.
4. *The round with `e` and `z`.*  What `e` sees is on the circle over `z` and `e`, all others are behind a robot of the circle.  So robots in the column of `z` or behind it are at least twice as deep as a robot of the circle is far from `z`, and `z` sinks by less than a sixth of this.
   Robots of the circle stay on it; a robot behind one of them stays lower than it, or lower than `z`; `h` and `e` are deep.  Hence only `f` and one far robot `g` of the circle can be as high as `z`, `g` is then the end, and `f` does not come to the level of `z`.
   `z` changes its column by a short move, inner robots of its old column rest, and nobody passes `z`.
5. *After it.*  An end alone on top: no more departures.  `z` alone on top: at most two (`sixGoalHiddenOut_lone`).  `z` and `g` on top: with four robots on the side of `g` at most one (`sixGoalHiddenOut_one`); with three, `SixGoalTwoTopsWait` holds until the next departure.  If then a robot closer to `z` than one on the heir place is outside the disc,
   this tie cannot come again; otherwise `sixGoalTops_count` gives at most two.  So at most three departures follow, and at most `1 + 3` top levels.
6. *All robots in one column.*  Only the end moves, and after its first departure the robots are not in one column: one more top level.

## The search before the proof

A scratch program in Python, that of #7495 with planted starts of the kinds (1) and (2) (six processes of 50 seconds, about 5 CPU-minutes; NOT exact: numbers of 1500 bits, the free places are samples), six robots.  This is evidence, not a proof.

| kind of start | starts | continued | departures before level ends | second departures |
|---|---|---|---|---|
| two top robots between the ends | 6688 | 11687 | 971 | 0 |
| another robot in the column of `z` | 9468 | 10711 | 1327 | 0 |

The tie of `z` with a new end `g` was not seen in the search.  The proof has to allow it: `Chooser` does not exclude that two robots choose the same new level.

## NOT FORMALISED here, in one list

* `Goal3` for six robots (`FiveCircleFlagGoal χ 6 K`), or its refutation; anything after level ends.
* That the constants 4, 5, 150 and 180 are best possible.  In the search no run had a second departure.
* A bound on the number of rounds with a departure at one top level, for both ends.
* A run in Lean with the tie of `z` and `g`, or a proof that it does not occur.
* Seven or more robots.
-/

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalTwoTops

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
open MobilityMatters.Survey.Separation.Opaque.SixGoalTops
open MobilityMatters.Survey.Separation.Opaque.SixGoalFour
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (aim5_eq slide5_short inward_step)
open MobilityMatters.Survey.Separation.Opaque.FiveUnled (lower_on)
open MobilityMatters.Survey.Separation.Opaque.SixGoalHidden
open MobilityMatters.Survey.Separation.Opaque.FiveHidden (fiveHidden_circleFrame)
open MobilityMatters.Survey.Separation.Opaque.SixGoalHiddenOut
open MobilityMatters.Survey.Separation.Opaque.FiveCircleFlag (FiveCircleFlagLeads)

noncomputable section

open Classical

section Leave

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {a b c e f g h i j k l r u w z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x y : P}

/-- **The round in which the end `e` of the side `o` goes inwards and the other top robot `z` sinks**: `z` and `e` are the only two robots on the top level, `h` is the robot on the heir place, `f` is the other end. -/
structure SixGoalTwoTopsLeave (m : ℕ) (o : ℝ) (p q : Config n) (z e h f : Fin n) : Prop where
  ho : o = 1 ∨ o = -1
  he : Outer o p e
  hf : Outer (-o) p f
  G : FiveGoalGo m o p e z h (q e)
  two : ∀ l, l ≠ z → l ≠ e → p l 1 < p z 1
  S : FiveFirstPairSunk p z (q z)

theorem sixGoalTwoTops_col (ho : o = 1 ∨ o = -1) {x y : ℝ} (h : x ≠ y) : o * x ≠ o * y := fun h' => h (by rcases ho with rfl | rfl <;> linarith)

theorem sixGoalTwoTops_eq (ho : o = 1 ∨ o = -1) {x y : ℝ} (h : o * x = o * y) : x = y := by rcases ho with rfl | rfl <;> linarith

/-- The numbers of `behind`: `A`, `w` are the ways of the robot `k` of the circle from `z` and to `e`, `A'`, `w'` the same after the round, and `v`, `D` belong to the robot `r` behind it. -/
theorem sixGoalTwoTops_num {A w v A' w' D t : ℝ} (A0 : 0 < A) (w0 : 0 < w) (wv : w < v) (D0 : 0 < D) (e0 : w = t * v) (ck : (t * D) ^ 2 = A * w) (h3 : D ^ 2 ≤ A' * w')
    (s1 : A' + w' = A + w) (b : 3 * |A' - A| < v - w) (dA : 3 * D < A) : False := by
  have eD : w * D ^ 2 = A * v ^ 2 := by
    have : w * (w * D ^ 2) = w * (A * v ^ 2) := by
      calc w * (w * D ^ 2) = (w * D) ^ 2 := by ring
        _ = (t * D) ^ 2 * v ^ 2 := by nth_rewrite 1 [e0]; ring
        _ = _ := by rw [ck]; ring
    exact mul_left_cancel₀ w0.ne' this
  have h4 : A * v ^ 2 ≤ w * (A' * w') := by rw [← eD]; exact mul_le_mul_of_nonneg_left h3 w0.le
  have h9 : (3 * D) ^ 2 < A ^ 2 := pow_lt_pow_left₀ dA (by linarith) two_ne_zero
  have h10 := mul_lt_mul_of_pos_left h9 w0
  have h11 : A * (9 * v ^ 2) < A * (w * A) := by linarith
  have h11 := lt_of_mul_lt_mul_left h11 A0.le
  have v2 : w * w < v ^ 2 := by rw [sq]; exact mul_lt_mul wv wv.le w0 (by linarith)
  have h12 : w * (9 * w) < w * A := by linarith
  have h12 := lt_of_mul_lt_mul_left h12 w0.le
  have wA : w < A := by linarith
  have h16 : A * v ^ 2 - A * w ^ 2 = A * (v + w) * (v - w) := by ring
  have h17 : A * (v + w) * (3 * |A' - A|) ≤ A * (v + w) * (v - w) := mul_le_mul_of_nonneg_left b.le (mul_pos A0 (by linarith)).le
  have h18 : w * (A' * w') = A * w ^ 2 + w * ((A' - A) * (w - A)) - w * (A' - A) ^ 2 := by
    have : w' = A + w - A' := by linarith
    rw [this]; ring
  have h19 : (A' - A) * (w - A) ≤ |A' - A| * A := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
  have h20 := mul_le_mul_of_nonneg_left h19 w0.le
  have h21 := mul_nonneg w0.le (sq_nonneg (A' - A))
  have h22 : A * v ^ 2 ≤ A * w ^ 2 + w * (|A' - A| * A) := by linarith
  have h23 : A * (v + w) * (v - w) ≤ w * (|A' - A| * A) := by linarith
  have h24 : 0 < A * (v + w) * (v - w) := mul_pos (mul_pos A0 (by linarith)) (sub_pos.2 wv)
  have h25 : w * (|A' - A| * A) ≤ (v + w) * (|A' - A| * A) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (abs_nonneg _) A0.le)
  linarith

namespace SixGoalTwoTopsLeave

variable (H : SixGoalTwoTopsLeave m o p q z e h f)
include H

theorem wide : o * p z 0 < o * p e 0 := H.G.xc

theorem geo : FiveGoalGeo (-o) p e z h := fiveGoal_geo (o := -o) (by rw [neg_neg]; exact H.G)

/-- A robot that `e` does not see is behind a robot `l` of the circle over `z` and `e`. -/
theorem ray (hp : Function.Injective p) (ke : k ≠ e) (kz : k ≠ z) (hk : ¬ SeesOpaque p e k) : ∃ l t, l ≠ e ∧ l ≠ k ∧ l ≠ z ∧ SeesOpaque p e l ∧ 0 < t ∧ t < 1 ∧
    o * p e 0 - o * p l 0 = t * (o * p e 0 - o * p k 0) ∧ p z 1 - p l 1 = t * (p z 1 - p k 1) ∧ p l 1 < p z 1 ∧ o * p l 0 < o * p e 0 ∧ o * p z 0 < o * p l 0 := by
  obtain ⟨l, t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := fiveGoal_ray (o := -o) hp (by rw [neg_neg]; exact H.he) H.geo ke (by rw [← H.G.lc]; exact H.two k kz ke) hk
  rw [← H.G.lc] at h7 h8
  exact ⟨l, t, h1, h2, fun h => by rw [h] at h8; exact lt_irrefl _ h8, h3, h4, h5, by linarith, h7, h8, by linarith, by linarith⟩

theorem outside (hp : Function.Injective p) (k : Fin n) : (o * p k 0 - o * p z 0) * (o * p e 0 - o * p k 0) ≤ (p z 1 - p k 1) ^ 2 := by
  have := fiveGoal_outside (o := -o) hp (by rw [neg_neg]; exact H.he) H.geo k
  rw [← H.G.lc] at this; linarith

theorem circ (ke : k ≠ e) (hk : SeesOpaque p e k) : (p z 1 - p k 1) ^ 2 = (o * p k 0 - o * p z 0) * (o * p e 0 - o * p k 0) := by
  rw [H.G.lc]; exact H.G.circ k ke hk

/-- A robot that `e` sees, other than `z`, is strictly between the two columns. -/
theorem side (ke : k ≠ e) (kz : k ≠ z) (hk : SeesOpaque p e k) : o * p z 0 < o * p k 0 ∧ o * p k 0 < o * p e 0 := by
  have h1 := H.circ ke hk
  have h2 := pow_pos (sub_pos.2 (H.two k kz ke)) 2
  have h3 := H.he.le k
  rw [h1] at h2
  have h4 : 0 < o * p e 0 - o * p k 0 := lt_of_le_of_ne (by linarith) fun h => by rw [← h, mul_zero] at h2; exact lt_irrefl _ h2
  have h5 := (pos_iff_pos_of_mul_pos h2).2 h4
  exact ⟨by linarith, by linarith⟩

/-- A robot in the column of `z` or behind it is not seen by `e`. -/
theorem blind (kz : k ≠ z) (hk : o * p k 0 ≤ o * p z 0) : k ≠ e ∧ ¬ SeesOpaque p e k := by
  have ke : k ≠ e := fun h => by rw [h] at hk; exact absurd H.wide (not_lt.2 hk)
  exact ⟨ke, fun h => absurd (H.side ke kz h).1 (not_lt.2 hk)⟩

theorem sunk (hk : o * p z 0 < o * p k 0) : 3 * (o * q z 0 - o * p z 0) < o * p k 0 - o * p z 0 ∧ 3 * (o * p z 0 - o * q z 0) < o * p k 0 - o * p z 0 ∧ 3 * (p z 1 - q z 1) < o * p k 0 - o * p z 0 :=
  sixGoalSteep_sunk H.ho H.S hk

theorem sunk' (hk : o * p k 0 < o * p z 0) : 3 * (o * q z 0 - o * p z 0) < o * p z 0 - o * p k 0 ∧ 3 * (o * p z 0 - o * q z 0) < o * p z 0 - o * p k 0 := by
  obtain ⟨h1, h2, -⟩ := sixGoalSteep_sunk (o := -o) (k := k) (fiveInside_neg H.ho) H.S (by linarith)
  constructor <;> linarith

/-- **Whoever is in the column of `z` or behind it was at least twice as deep as a robot of the circle is far from `z`.** -/
theorem deep (hp : Function.Injective p) (kz : k ≠ z) (hk : o * p k 0 ≤ o * p z 0) : ∃ l, l ≠ e ∧ l ≠ z ∧ l ≠ k ∧ SeesOpaque p e l ∧ o * p z 0 < o * p l 0 ∧ 2 * (o * p l 0 - o * p z 0) ≤ p z 1 - p k 1 := by
  obtain ⟨ke, no⟩ := H.blind kz hk
  obtain ⟨l, t, h1, h2, h3, h4, t0, t1, e0, e1, h5, h6, h7⟩ := H.ray hp ke kz no
  refine ⟨l, h1, h3, h2, h4, h7, ?_⟩
  have cl := H.circ h1 h4
  rw [e1] at cl
  have D0 := sub_pos.2 (H.two k kz ke)
  set A := o * p l 0 - o * p z 0 with hA
  set B := o * p e 0 - o * p l 0 with hB
  set C := o * p z 0 - o * p k 0 with hC
  have A0 : 0 < A := by linarith
  have B0 : 0 < B := by linarith
  have C0 : 0 ≤ C := by linarith
  have eB : B = t * (A + B + C) := by rw [e0]; congr 1; linarith
  rcases C0.lt_or_eq with C0 | C0
  · exact sixGoalTops_hidden A0 B0 C0 D0 eB cl
  · rw [← C0, add_zero] at eB
    have h8 : B * (p z 1 - p k 1) ^ 2 = A * (A + B) ^ 2 := by
      have : B * (B * (p z 1 - p k 1) ^ 2) = B * (A * (A + B) ^ 2) := by
        calc B * (B * (p z 1 - p k 1) ^ 2) = (B * (p z 1 - p k 1)) ^ 2 := by ring
          _ = (t * (p z 1 - p k 1)) ^ 2 * (A + B) ^ 2 := by nth_rewrite 1 [eB]; ring
          _ = _ := by rw [cl]; ring
      exact mul_left_cancel₀ B0.ne' this
    have h9 : B * (2 * A) ^ 2 ≤ B * (p z 1 - p k 1) ^ 2 := by rw [h8]; nlinarith [mul_nonneg A0.le (sq_nonneg (A - B))]
    exact (pow_le_pow_iff_left₀ (by linarith) D0.le two_ne_zero).1 (le_of_mul_le_mul_left h9 B0)

/-- So it was lower than the new place of `z`. -/
theorem old (hp : Function.Injective p) (kz : k ≠ z) (hk : o * p k 0 ≤ o * p z 0) : p k 1 < q z 1 := by
  obtain ⟨l, -, -, -, -, h1, h2⟩ := H.deep hp kz hk
  linarith [(H.sunk h1).2.2]

theorem hz : h ≠ z := fun h' => by have := H.geo.low; rw [h', ← H.G.lc] at this; exact lt_irrefl _ this

theorem heir : o * p e 0 - o * p z 0 < 2 * (o * p h 0 - o * p z 0) ∧ 4 * (o * p h 0 - o * p z 0) < 3 * (o * p e 0 - o * p z 0) ∧
    (p z 1 - p h 1) ^ 2 = (o * p h 0 - o * p z 0) * (o * p e 0 - o * p h 0) ∧ p h 1 < p z 1 := by
  have h1 := H.geo.h1
  have h2 := H.geo.h2
  have h3 := H.geo.h3
  have h4 := H.geo.low
  rw [← H.G.lc] at h3 h4
  exact ⟨by linarith, by linarith, by rw [h3]; ring, h4⟩

/-- `z` sinks by less than a quarter of the way to `e`, and moves sidewards by less than that. -/
theorem quarter : 4 * (p z 1 - q z 1) < o * p e 0 - o * p z 0 ∧ 4 * (o * q z 0 - o * p z 0) < o * p e 0 - o * p z 0 := by
  have h1 := H.heir
  have h2 := H.wide
  have := H.sunk (k := h) (by linarith)
  constructor <;> linarith

theorem seesHeir (hp : Function.Injective p) : SeesOpaque p e h := by
  have h3 := H.geo.h3
  refine fiveGoal_chord (o := -o) (fiveInside_neg H.ho) hp (by rw [neg_neg]; exact H.he) H.geo H.G.he.symm (fiveGoal_chord_e) h3

theorem chord (hp : Function.Injective p) (ij : i ≠ j) (ie : i ≠ e) (je : j ≠ e) (hi : SeesOpaque p e i) (hj : SeesOpaque p e j) : SeesOpaque p i j :=
  fiveGoal_chord (o := -o) (fiveInside_neg H.ho) hp (by rw [neg_neg]; exact H.he) H.geo ij (H.geo.circ i ie hi) (H.geo.circ j je hj)

omit H in
theorem of_level (H : SixGoalTwoTopsLeave m o p q z e h f) (V : SixGoalTurnsRound χ col τ s p q) : f ≠ z ∧ f ≠ e ∧ o * p f 0 ≤ o * p z 0 := by
  have h1 := H.hf.le z
  have fe : f ≠ e := fun h' => by rw [h'] at h1; linarith [H.wide]
  refine ⟨fun h' => V.hL ?_, fe, by linarith⟩
  have hf := H.hf
  rw [h'] at hf
  exact fiveGoal_level H.ho H.he hf H.G.ce H.G.top H.G.lc

theorem mid (le : l ≠ e) (lf : l ≠ f) : ¬ Outer 1 p l ∧ ¬ Outer (-1) p l := fiveGoal_mid H.ho H.he H.hf le lf

/-- **A robot of the circle rests or stays on the circle**, by a short move. -/
theorem arc (V : SixGoalTurnsRound χ col τ s p q) (re : r ≠ e) (rz : r ≠ z) (hr : SeesOpaque p e r) :
    (p z 1 - q r 1) ^ 2 = (o * q r 0 - o * p z 0) * (o * p e 0 - o * q r 0) ∧ q r 1 < p z 1 ∧ FiveFarBrief p r (q r) := by
  have ll := H.two r rz re
  have cr := H.circ re hr
  have x1 := H.side re rz hr
  obtain ⟨fz, fe, xf⟩ := H.of_level V
  have rf : r ≠ f := fun h' => by rw [h'] at x1; linarith
  have rest : q r = p r → (p z 1 - q r 1) ^ 2 = (o * q r 0 - o * p z 0) * (o * p e 0 - o * q r 0) ∧ q r 1 < p z 1 ∧ FiveFarBrief p r (q r) := fun h' => by
    rw [h']; exact ⟨cr, ll, sixGoalHiddenOut_rest r⟩
  by_cases hσ : r ∈ τ
  swap
  · exact rest (V.round.idle r hσ)
  obtain ⟨n1, n2⟩ := H.mid re rf
  obtain ⟨a, b, K, hK⟩ := fiveGoal_turn (col := col) V.ch V.hp V.hb V.hs n1 n2 hσ H.ho
  have se := StageInside.sees_symm hr
  have be : b = e := fiveGoal_hull_outer K H.he re.symm se
  rw [← V.eq, be] at hK
  rw [be] at K
  rcases hK with ⟨-, -, h1⟩ | ⟨-, -, h1⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [← H.G.lc] at h1; exact absurd h1 ll.ne
  · have := h1 e re.symm se
    rw [← H.G.lc] at this; exact absurd ll (not_lt.2 this)
  · exact rest h1
  have az : a = z := by
    by_contra hne
    by_cases ae : a = e
    · rcases K.left z rz.symm (H.chord V.hp rz re H.G.ce hr H.G.sc) with h2 | ⟨h2, -⟩
      · rw [ae] at h2; linarith [H.wide]
      · rw [ae] at h2; have := H.wide; rw [h2] at this; exact lt_irrefl _ this
    · exact (H.two a hne ae).ne (h1.trans H.G.lc.symm)
  rw [az] at K
  have sh : r = h ∨ SeesOpaque p r h := by
    by_cases h' : r = h
    · exact Or.inl h'
    · exact Or.inr (H.chord V.hp h' re H.G.he hr (H.seesHeir V.hp))
  have := fiveGoal_arc (col := col) (τ := τ) V.ch V.hp V.hs n1 n2 H.ho K H.G.lc x1.1 x1.2 (by rw [← H.G.lc]; exact ll) (by rw [← H.G.lc]; exact cr) H.G.heir sh
  rw [← V.eq, ← H.G.lc] at this
  rcases this with h2 | h2
  · exact rest h2
  · exact h2

/-- Short moves in `o`-coordinates. -/
theorem brief (hb : FiveFarBrief p r x) : (∀ k, o * p r 0 < o * p k 0 → 3 * |o * x 0 - o * p r 0| < o * p k 0 - o * p r 0) ∧ ∀ k, o * p k 0 < o * p r 0 → 3 * |o * x 0 - o * p r 0| < o * p r 0 - o * p k 0 :=
  sixGoalHiddenOut_near H.ho hb

/-- The heir is deeper than `z` sinks. -/
theorem heirDeep (V : SixGoalTurnsRound χ col τ s p q) : q h 1 < q z 1 ∧ p h 1 < q z 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := H.heir
  obtain ⟨g1, g2, g3⟩ := H.arc V H.G.he H.hz (H.seesHeir V.hp)
  have w := H.wide
  have b1 := (H.brief g3).1 e (by linarith)
  have b2 := (H.brief g3).2 z (by linarith)
  have q1 := H.quarter.1
  have l1 := le_abs_self (o * q h 0 - o * p h 0)
  have l2 := neg_abs_le (o * q h 0 - o * p h 0)
  have d0 : 0 < p z 1 - q z 1 := sub_pos.2 H.S.1
  have sq1 : (4 * (p z 1 - q z 1)) ^ 2 < (o * p e 0 - o * p z 0) ^ 2 := pow_lt_pow_left₀ q1 (by linarith) two_ne_zero
  constructor
  · by_contra h'
    have h5 : (p z 1 - q h 1) ^ 2 ≤ (p z 1 - q z 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [g1] at h5
    nlinarith [mul_pos (show 0 < (o * q h 0 - o * p z 0) - (o * p e 0 - o * p z 0) / 3 by linarith) (show 0 < (o * p e 0 - o * q h 0) - (o * p e 0 - o * p z 0) / 6 by linarith)]
  · by_contra h'
    have h5 : (p z 1 - p h 1) ^ 2 ≤ (p z 1 - q z 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [h3] at h5
    nlinarith [mul_pos (show 0 < (o * p h 0 - o * p z 0) - (o * p e 0 - o * p z 0) / 2 by linarith) (show 0 < (o * p e 0 - o * p h 0) - (o * p e 0 - o * p z 0) / 4 by linarith)]

theorem endDeep : q e 1 < q z 1 := by
  have h1 := H.G.dep
  have h2 := H.quarter.1
  have h3 := H.wide
  rw [← H.G.lc] at h1
  linarith

/-- **A robot of the circle that is not lower than `z` after the round** is far out, and was not twice as deep as `z` sinks. -/
theorem outer (V : SixGoalTurnsRound χ col τ s p q) (re : r ≠ e) (rz : r ≠ z) (hr : SeesOpaque p e r) (hq : q z 1 ≤ q r 1) :
    4 * (o * p e 0 - o * p z 0) < 5 * (o * q r 0 - o * p z 0) ∧ o * q r 0 < o * p e 0 ∧ (p z 1 - p r 1) ^ 2 < 2 * (p z 1 - q z 1) ^ 2 := by
  obtain ⟨g1, g2, g3⟩ := H.arc V re rz hr
  have x1 := H.side re rz hr
  have b1 := (H.brief g3).1 e x1.2
  have b2 := (H.brief g3).2 z x1.1
  have l1 := le_abs_self (o * q r 0 - o * p r 0)
  have l2 := neg_abs_le (o * q r 0 - o * p r 0)
  have d1 := (H.sunk x1.1).2.2
  have d0 : 0 < p z 1 - q z 1 := sub_pos.2 H.S.1
  have h5 : (p z 1 - q r 1) ^ 2 ≤ (p z 1 - q z 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have v0 : 0 < o * q r 0 - o * p z 0 := by linarith
  have h6 : (p z 1 - q z 1) ^ 2 < ((o * q r 0 - o * p z 0) / 2) ^ 2 := pow_lt_pow_left₀ (by linarith) d0.le two_ne_zero
  have h7 : 4 * (o * p e 0 - o * p z 0) < 5 * (o * q r 0 - o * p z 0) := by
    by_contra h'
    rw [g1] at h5
    nlinarith [mul_nonneg v0.le (show 0 ≤ 4 * (o * p e 0 - o * p z 0) - 5 * (o * q r 0 - o * p z 0) by linarith)]
  refine ⟨h7, by linarith, ?_⟩
  rw [H.circ re hr]
  rw [g1] at h5
  have w := H.wide
  nlinarith [mul_pos (show 0 < 5 * (o * q r 0 - o * p z 0) - 4 * (o * p e 0 - o * p z 0) by linarith) (show 0 < o * p e 0 - o * q r 0 by linarith),
    mul_pos (show 0 < o * p e 0 - o * p r 0 by linarith) (show 0 < o * p e 0 - o * p r 0 by linarith),
    mul_pos (sub_pos.2 w) (show 0 < 3 * (o * p e 0 - o * q r 0) - 2 * (o * p e 0 - o * p r 0) by linarith)]

/-- **A robot that `e` does not see was lower than the new place of `z`, or than the new place of the robot of the circle before it.** -/
theorem behind (V : SixGoalTurnsRound χ col τ s p q) (re : r ≠ e) (rz : r ≠ z) (hr : ¬ SeesOpaque p e r) :
    p r 1 < q z 1 ∨ ∃ k, k ≠ e ∧ k ≠ z ∧ k ≠ r ∧ SeesOpaque p e k ∧ p r 1 < q k 1 := by
  obtain ⟨k, t, k1, k2, k3, sk, t0, t1, e0, e1, h5, h6, h7⟩ := H.ray V.hp re rz hr
  by_cases h1 : p r 1 < q z 1
  · exact Or.inl h1
  refine Or.inr ⟨k, k1, k3, k2, sk, ?_⟩
  by_contra h2
  obtain ⟨g1, g2, g3⟩ := H.arc V k1 k3 sk
  have ck := H.circ k1 sk
  have d1 := (H.sunk h7).2.2
  have d0 : 0 < p z 1 - q z 1 := sub_pos.2 H.S.1
  have D0 : 0 < p z 1 - p r 1 := sub_pos.2 (H.two r rz re)
  have xr : o * p e 0 - o * p k 0 < o * p e 0 - o * p r 0 := by
    have : 0 < t * (o * p e 0 - o * p r 0) := by rw [← e0]; linarith
    rw [e0]; nlinarith [(pos_iff_pos_of_mul_pos this).1 t0]
  have b1 := (H.brief g3).2 r (by linarith)
  have b2 := (H.brief g3).1 e h6
  have b3 := (H.brief g3).2 z h7
  have l1 := le_abs_self (o * q k 0 - o * p k 0)
  have l2 := neg_abs_le (o * q k 0 - o * p k 0)
  have h3 : (p z 1 - p r 1) ^ 2 ≤ (p z 1 - q k 1) ^ 2 := pow_le_pow_left₀ D0.le (by linarith) 2
  rw [g1] at h3
  rw [e1] at ck
  exact sixGoalTwoTops_num (by linarith) (by linarith) xr D0 e0 ck h3 (by linarith) (by rw [show ∀ a b c : ℝ, a - c - (b - c) = a - b from fun a b c => by ring]; linarith) (by linarith)

end SixGoalTwoTopsLeave

end Leave

section Free

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o M : ℝ} {e f i j z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {c : ℕ → Config n} {σ : RoundSchedule (Fin n)} {r k T : ℕ}

/-- Without level ends there is no `Pair`. -/
theorem sixGoalTwoTops_noPair (h : ¬ Level p) : ∀ o e f, ¬ Pair o p e f := fun _ _ _ H => h (FiveFourAfter.fiveFourAfter_level H)

/-- **A round without a `Pair` before it**: `SixGoalTurnsRound` with the weaker hypothesis that there is no `Pair`; the ends may be level. -/
structure SixGoalTwoTopsRound (χ : Choice) (col : Fin n → Fin m) (τ : Set (Fin n)) (s : Fin n → ℝ) (p q : Config n) : Prop where
  ch : Chooser χ
  hp : Function.Injective p
  hq : Function.Injective q
  hb : Broad p
  hs : ∀ i, s i = 1 ∨ s i = -1
  hN : ∀ o e f, ¬ Pair o p e f
  eq : q = step5 χ n m col τ s p

theorem SixGoalTwoTopsRound.round (V : SixGoalTwoTopsRound χ col τ s p q) : Round τ p q := by rw [V.eq]; exact round5 V.ch V.hp V.hs

theorem SixGoalTwoTopsRound.turns (V : SixGoalTwoTopsRound χ col τ s p q) (hL : ¬ Level p) : SixGoalTurnsRound χ col τ s p q := ⟨V.ch, V.hp, V.hq, V.hb, V.hs, hL, V.eq⟩

theorem sixGoalTwoTops_round (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r)) (h1 : r ≤ k) (hN : ∀ o e f, ¬ Pair o (c k) e f) :
    ∃ s, SixGoalTwoTopsRound χ col (σ k) s (c k) (c (k + 1)) := by
  obtain ⟨s, hs, es⟩ := hr.step k
  exact ⟨s, hχ, hr.inj k, hr.inj (k + 1), run_broad hχ hr hb k h1, hs, hN, es⟩

/-- **What an end that goes inwards sees**, when there is no `Pair` (`FiveGoal.fiveGoal_go` asks for ends that are not level, `FiveLevelStart.fiveLevelStart_go` for five robots). -/
theorem SixGoalTwoTopsRound.go (V : SixGoalTwoTopsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hlt : o * q e 0 < o * p e 0) :
    ∃ c h, FiveGoalGo m o p e c h (q e) := by
  have R := V.round
  have hlt' := hlt
  rw [V.eq] at hlt'
  obtain ⟨hm, c, h, ce, sc, lc, xc, he', hh, low, x1, x2⟩ := fiveFirstPair_inside V.hp V.hb ho he V.hs hlt'
  obtain ⟨-, u, v, hu, lu, xu, -, -, -, -, -, dep⟩ := fiveFirstPair_departs V.ch V.hp V.hb V.hs V.hN ho he hlt'
  rw [← V.eq] at x1 x2 dep
  have hσ : e ∈ τ := by by_contra h'; rw [R.idle e h'] at hlt; exact lt_irrefl _ hlt
  have top : ∀ j, p j 1 ≤ p e 1 := fun j => by
    by_contra hno
    exact lt_asymm hlt (R.climb o e ho V.hb he hσ ⟨j, not_le.1 hno⟩).1
  obtain ⟨c2, c2e, xc2, lc2, A⟩ : ∃ c2, c2 ≠ e ∧ o * p c2 0 < o * q e 0 ∧ p c2 1 = p e 1 ∧ AllOn p e e c2 := by
    rcases R.top o e ho V.hb he (fun ⟨j, h⟩ => not_le.2 h (top j)) with h1 | ⟨h1, -⟩ | ⟨-, h⟩
    · rw [h1] at hlt; exact absurd hlt (lt_irrefl _)
    · exact absurd hlt (lt_asymm h1)
    · exact h
  have hC := fun i ie si => (fiveGoal_circ ho lc2.symm (xc2.trans hlt)).1 (A.2 i ie si)
  have cc : c2 = c := by
    have h1 := hC c ce sc
    rw [lc, sub_self, zero_pow two_ne_zero] at h1
    refine V.hp (P_ext (sixGoalTwoTops_eq ho ?_) (lc2.trans lc.symm))
    rcases mul_eq_zero.1 h1.symm with h | h <;> linarith
  rw [cc] at hC
  have uc : o * p u 0 ≤ o * p c 0 := by
    by_contra h'
    exact fiveGoal_level_block ho (not_le.1 h') xu (lu.trans lc.symm) lc.symm (StageInside.sees_symm sc)
  exact ⟨c, h, hm, ce, sc, lc, xc, he', hh, low, hC, top, x1, x2, by linarith⟩

/-- An end that goes inwards leaves the top level, and seen from another top robot `z` it and a lower robot are further out. -/
theorem SixGoalTwoTopsRound.past (V : SixGoalTwoTopsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (top : ∀ i, p i 1 ≤ p z 1) (ze : z ≠ e) (he : Outer o p e) (hlt : o * q e 0 < o * p e 0) :
    p e 1 = p z 1 ∧ q e 1 < p e 1 ∧ o * p z 0 < o * p e 0 ∧ ∃ h, h ≠ e ∧ o * p z 0 < o * p h 0 ∧ p h 1 < p z 1 ∧ o * p e 0 - o * p z 0 < 2 * (o * p h 0 - o * p z 0) := by
  obtain ⟨c, h, G⟩ := V.go ho he hlt
  have le : p e 1 = p z 1 := le_antisymm (top e) (G.top z)
  have xe := fiveGoal_strict he G.top ze
  have xh := fiveGoal_strict he G.top G.he
  have zc : o * p z 0 ≤ o * p c 0 := not_lt.1 fun h' => fiveGoal_level_block ho h' xe (by rw [G.lc, le]) G.lc.symm (StageInside.sees_symm G.sc)
  have ch : o * p c 0 < o * p h 0 := by linarith [G.x1, G.x2, G.xc]
  refine ⟨le, by linarith [G.dep, G.xc], xe, h, G.he, by linarith, lt_of_le_of_ne (top h) fun h' => ?_, by linarith [G.x1, G.x2]⟩
  exact fiveGoal_level_block ho ch xh (by rw [G.lc, h', le]) G.lc.symm (StageInside.sees_symm G.sc)

/-- Who is on the old top level after the round and is no end was no end before it, and rested. -/
theorem SixGoalTwoTopsRound.back (V : SixGoalTwoTopsRound χ col τ s p q) (top : ∀ i, p i 1 ≤ q z 1) (n1 : ¬ Outer 1 q z) (n2 : ¬ Outer (-1) q z) :
    ¬ Outer 1 p z ∧ ¬ Outer (-1) p z ∧ q z = p z := by
  have ends : ∀ o, o = 1 ∨ o = -1 → ¬ Outer o q z → ¬ Outer o p z := fun o ho hq he => by
    by_cases hd : FiveLosses.DepartsAt o p q
    · obtain ⟨e', he', hlt⟩ := hd
      obtain rfl := outer_unique he' he
      obtain ⟨c, h, G⟩ := V.go ho he hlt
      linarith [G.dep, G.xc, top e']
    · exact hq (sixGoal_outer V.round V.hb ho he hd).1
  have m1 := ends 1 (Or.inl rfl) n1
  have m2 := ends (-1) (Or.inr rfl) n2
  obtain ⟨w, -, hw⟩ := Finset.univ.exists_max_image (fun i => p i 1) ⟨z, Finset.mem_univ _⟩
  have h := sixGoal_inner (τ := τ) (col := col) (z := w) V.ch V.hp V.hb V.hs (fun i => hw i (Finset.mem_univ _)) m1 m2
  rw [← V.eq] at h
  exact ⟨m1, m2, h.resolve_right (not_lt.2 (top w))⟩

/-- **A top robot that is no end at the end of a window with one top level rested in the whole window**, without a `Pair` in it. -/
theorem sixGoalTwoTops_rests (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r)) (H : SixGoalFewRoundsSame c M r T) (hN : ∀ k, r ≤ k → k < T → ∀ o e f, ¬ Pair o (c k) e f)
    (lz : c T z 1 = M) (n1 : ¬ Outer 1 (c T) z) (n2 : ¬ Outer (-1) (c T) z) : ∀ k, r ≤ k → k ≤ T → c k z = c T z := by
  have key : ∀ d k, k + d = T → r ≤ k → c k z = c T z ∧ ¬ Outer 1 (c k) z ∧ ¬ Outer (-1) (c k) z := by
    intro d
    induction d with
    | zero => intro k hk _; obtain rfl : k = T := by omega
              exact ⟨rfl, n1, n2⟩
    | succ d ih =>
      intro k hk h1
      obtain ⟨e1, m1, m2⟩ := ih (k + 1) (by omega) (by omega)
      obtain ⟨s, V⟩ := sixGoalTwoTops_round hχ hr hb h1 (hN k h1 (by omega))
      obtain ⟨a1, a2, a3⟩ := V.back (fun i => by rw [e1, lz]; exact (H k h1 (by omega)).1 i) m1 m2
      exact ⟨by rw [← a3, e1], a1, a2⟩
  exact fun k h1 h2 => (key (T - k) k (by omega) h1).1

end Free

section Pairs

variable {n m : ℕ} {p : Config n} {o : ℝ} {k l A B z : Fin n} {x : P}

theorem sixGoalTwoTops_seven (n6 : n = 6) {l : List (Fin n)} (h : l.Nodup) (h7 : l.length = 7) : False := by
  have := List.Nodup.length_le_card h
  rw [Fintype.card_fin] at this; omega

/-- Six different robots are all of six. -/
theorem sixGoalTwoTops_six (n6 : n = 6) {a b c d e f : Fin n} (h : [a, b, c, d, e, f].Nodup) (x : Fin n) : x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e ∨ x = f := by
  by_contra hx
  refine sixGoalTwoTops_seven n6 (l := [x, a, b, c, d, e, f]) (List.nodup_cons.2 ⟨fun hm => hx ?_, h⟩) rfl
  simpa using hm

/-- Whoever goes along a circle over `A` and `B` sees both. -/
theorem sixGoalTwoTops_pair (hp : Function.Injective p) (ho : o = 1 ∨ o = -1) (Q : SixGoalPassingPair o p l A B x) (hk : k = A ∨ k = B) (kl : k ≠ l) : SeesOpaque p l k := by
  by_contra hno
  obtain ⟨i, il, -, ⟨t, t0, t1, e0, e1⟩, si⟩ := StageInside.nearest hp hno
  have h1 := Q.on l (Or.inl rfl)
  have h2 := Q.on i (Or.inr ⟨il, si⟩)
  have h3 : (p A 1 - p k 1) ^ 2 = (o * p k 0 - o * p A 0) * (o * p B 0 - o * p k 0) := by
    rcases hk with rfl | rfl
    · ring
    · rw [Q.lev]; ring
  rw [e0, e1] at h2
  have h4 : t * (1 - t) * ((o * p k 0 - o * p l 0) ^ 2 + (p k 1 - p l 1) ^ 2) = 0 := by linear_combination -h2 + (1 - t) * h1 + t * h3
  have h5 : (o * p k 0 - o * p l 0) ^ 2 + (p k 1 - p l 1) ^ 2 = 0 := by
    rcases mul_eq_zero.1 h4 with h | h
    · exact absurd h (mul_pos t0 (sub_pos.2 t1)).ne'
    · exact h
  have a1 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [sq_nonneg (p k 1 - p l 1)]) (sq_nonneg (o * p k 0 - o * p l 0)))
  have a2 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [sq_nonneg (o * p k 0 - o * p l 0)]) (sq_nonneg (p k 1 - p l 1)))
  exact kl (hp (P_ext (sixGoalTwoTops_eq ho (by linarith)) (by linarith)))

/-- **Nobody goes along a circle over `A` and `B` if a robot `z` higher than these two is between their columns, or in one of them** (`sixGoalPassing_above` with the columns of `A` and `B` themselves). -/
theorem sixGoalTwoTops_above (hp : Function.Injective p) (Q : SixGoalPassingPair o p l A B x) (zl : z ≠ l) (z1 : o * p A 0 ≤ o * p z 0) (z2 : o * p z 0 ≤ o * p B 0) (hz : p A 1 < p z 1) : False := by
  obtain ⟨k, kl, hk, t, t0, t1, e0, e1⟩ := Distinct.exists_sees hp zl
  obtain ⟨r1, r2⟩ := Q.range (Or.inl rfl)
  have cl := Q.on l (Or.inl rfl)
  have ck := Q.on k (Or.inr ⟨kl, hk⟩)
  have k0 : o * p k 0 = o * p l 0 + t * (o * p z 0 - o * p l 0) := by linear_combination o * e0
  have key : (o * p k 0 - o * p A 0) * (o * p B 0 - o * p k 0) = (1 - t) * ((o * p l 0 - o * p A 0) * (o * p B 0 - o * p l 0)) + t * ((o * p z 0 - o * p A 0) * (o * p B 0 - o * p z 0)) +
      t * (1 - t) * (o * p z 0 - o * p l 0) ^ 2 := by rw [k0]; ring
  have h1 := mul_nonneg t0.le (mul_nonneg (sub_nonneg.2 z1) (sub_nonneg.2 z2))
  have h2 := mul_nonneg (mul_nonneg t0.le (sub_nonneg.2 t1)) (sq_nonneg (o * p z 0 - o * p l 0))
  have h3 : p A 1 - p k 1 = (1 - t) * (p A 1 - p l 1) - t * (p z 1 - p A 1) := by linarith
  have h0 := mul_pos t0 (sub_pos.2 hz)
  have hk1 : p k 1 ≤ p A 1 := by
    by_contra h'
    have h' := not_le.1 h'
    have h4 : 0 < (o * p k 0 - o * p A 0) * (o * p B 0 - o * p k 0) := by rw [← ck]; exact by nlinarith
    have k1 : 0 ≤ o * p k 0 - o * p A 0 := by
      rw [k0]; nlinarith [mul_nonneg t0.le (sub_nonneg.2 z1), mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 r1)]
    have k2 : 0 < o * p k 0 - o * p A 0 := lt_of_le_of_ne k1 fun h => by rw [← h, zero_mul] at h4; exact lt_irrefl _ h4
    exact absurd (Q.lt k kl hk (by linarith) (by linarith [(pos_iff_pos_of_mul_pos h4).1 k2])) (not_lt.2 h'.le)
  have h4 : 0 < (1 - t) * (p A 1 - p l 1) := by linarith
  have h5 : (p A 1 - p k 1) ^ 2 < ((1 - t) * (p A 1 - p l 1)) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
  have h6 : ((1 - t) * (p A 1 - p l 1)) ^ 2 ≤ (1 - t) * (p A 1 - p l 1) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg t0.le (sub_nonneg.2 t1)) (sq_nonneg (p A 1 - p l 1))]
  rw [ck, key] at h5
  rw [cl] at h6
  linarith

/-- Next to `r` on the way to `k` is a robot that `r` sees. -/
theorem sixGoalTwoTops_way (hp : Function.Injective p) (kl : k ≠ l) : ∃ i t, i ≠ l ∧ SeesOpaque p l i ∧ 0 < t ∧ o * p i 0 - o * p l 0 = t * (o * p k 0 - o * p l 0) ∧ p i 1 - p l 1 = t * (p k 1 - p l 1) := by
  obtain ⟨i, il, si, t, t0, -, e0, e1⟩ := Distinct.exists_sees hp kl
  exact ⟨i, t, il, si, t0, by linear_combination o * e0, e1⟩

end Pairs

section Turns

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {a b c e f g h i j k l r u w z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x y : P}

/-- The right end of the view of a robot that is no end is strictly further out. -/
theorem sixGoalTwoTops_hullRight (hp : Function.Injective p) (h1 : o * p l 0 < o * p e 0) (K : FiveGoalHull o p l a b) : o * p l 0 < o * p b 0 := by
  obtain ⟨i, t, i1, i2, t0, e0, -⟩ := sixGoalTwoTops_way (o := o) (k := e) hp fun h => by rw [h] at h1; exact lt_irrefl _ h1
  have := mul_pos t0 (sub_pos.2 h1)
  rcases K.right i i1 i2 with h | ⟨h, -⟩
  · linarith
  · rw [← h]; linarith

/-- The left end of the view of a robot that is no end is not further out, and in its column only below it. -/
theorem sixGoalTwoTops_hullLeft (hp : Function.Injective p) (hf : Outer (-o) p f) (lf : l ≠ f) (K : FiveGoalHull o p l a b) : o * p a 0 < o * p l 0 ∨ (o * p a 0 = o * p l 0 ∧ p a 1 < p l 1) := by
  have h1 := hf l lf
  obtain ⟨i, t, i1, i2, t0, e0, e1⟩ := sixGoalTwoTops_way (o := o) hp lf.symm
  have h2 : o * p i 0 < o * p l 0 ∨ (o * p i 0 = o * p l 0 ∧ p i 1 < p l 1) := by
    rcases h1 with h | ⟨h, h'⟩
    · left; have := mul_pos t0 (show 0 < o * p l 0 - o * p f 0 by linarith); linarith
    · right
      rw [h, sub_self, mul_zero] at e0
      exact ⟨by rw [h]; linarith, by have := mul_pos t0 (sub_pos.2 h'); linarith⟩
  rcases K.left i i1 i2 with h | ⟨h, h'⟩
  · left; rcases h2 with h2 | ⟨h2, -⟩ <;> linarith
  · rw [← h]
    rcases h2 with h2 | ⟨h2, h3⟩
    · exact Or.inl h2
    · exact Or.inr ⟨h2, by linarith⟩

namespace SixGoalTwoTopsLeave

variable (H : SixGoalTwoTopsLeave m o p q z e h f)
include H

theorem hullRight (hp : Function.Injective p) (le : l ≠ e) (K : FiveGoalHull o p l a b) : o * p l 0 < o * p b 0 :=
  sixGoalTwoTops_hullRight hp (fiveGoal_strict H.he H.G.top le) K

theorem hullLeft (hp : Function.Injective p) (lf : l ≠ f) (K : FiveGoalHull o p l a b) : o * p a 0 < o * p l 0 ∨ (o * p a 0 = o * p l 0 ∧ p a 1 < p l 1) :=
  sixGoalTwoTops_hullLeft hp H.hf lf K

omit H in
theorem hiddenHull (hr : ¬ SeesOpaque p e l) (K : FiveGoalHull o p l a b) : a ≠ e ∧ b ≠ e :=
  ⟨fun h => hr (h ▸ StageInside.sees_symm K.sa), fun h => hr (h ▸ StageInside.sees_symm K.sb)⟩

/-- **A robot further out than `z` that `e` does not see** ends the round lower than `z`, or not higher than before. -/
theorem hiddenTurn (n6 : n = 6) (V : SixGoalTurnsRound χ col τ s p q) (re : r ≠ e) (hr : ¬ SeesOpaque p e r) (xr : o * p z 0 < o * p r 0) : q r 1 < q z 1 ∨ q r 1 ≤ p r 1 := by
  by_cases hσ : r ∈ τ
  swap
  · rw [V.round.idle r hσ]; exact Or.inr le_rfl
  obtain ⟨fz, fe, xf⟩ := H.of_level V
  have rf : r ≠ f := fun h' => by rw [h'] at xr; linarith
  have rz : r ≠ z := fun h' => by rw [h'] at xr; exact lt_irrefl _ xr
  obtain ⟨n1, n2⟩ := H.mid re rf
  obtain ⟨a, b, K, hK⟩ := fiveGoal_turn (col := col) V.ch V.hp V.hb V.hs n1 n2 hσ H.ho
  rw [← V.eq] at hK
  rcases hK with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, h2, h3, -⟩
  · exact Or.inr h1.1.le
  · exact Or.inr h1.1.le
  · rw [h1]; exact Or.inr le_rfl
  left
  obtain ⟨ae, be⟩ := hiddenHull hr K
  have xb := H.hullRight V.hp re K
  have bz : b ≠ z := fun h' => by rw [h'] at xb; linarith
  have lb := H.two b bz be
  have az : a ≠ z := fun h' => by rw [h'] at h1; linarith
  rcases le_or_gt (o * p a 0) (o * p z 0) with xa | xa
  · exact h3.trans (H.old V.hp az xa)
  have xa' : o * p a 0 ≤ o * p r 0 := by rcases H.hullLeft V.hp rf K with h | ⟨h, -⟩ <;> linarith
  have ab : a ≠ b := fun h' => by rw [h'] at xa'; linarith
  have af : a ≠ f := fun h' => by rw [h'] at xa; linarith
  have bf : b ≠ f := fun h' => by rw [h'] at xb; linarith
  have ze : z ≠ e := H.G.ce
  have xh := H.side H.G.he H.hz (H.seesHeir V.hp)
  have hh := (H.heirDeep V).2
  rcases sixGoalTwoTops_six n6 (a := z) (b := e) (c := f) (d := r) (e := a) (f := b) (by simp [ze, fz.symm, rz.symm, az.symm, bz.symm, fe.symm, re.symm, ae.symm, be.symm, rf.symm, af.symm, bf.symm, K.na.symm, K.nb.symm, ab]) h with h' | h' | h' | h' | h' | h'
  · exact absurd h' H.hz
  · exact absurd h' H.G.he
  · rw [h'] at xh; linarith
  · exact absurd (h' ▸ H.seesHeir V.hp) hr
  · rw [← h'] at h3; linarith
  · rw [h1, ← h'] at h3; linarith

/-- **A robot that is no end, in the column of `z` or behind it, ends the round lower than `z`.** -/
theorem inner (V : SixGoalTurnsRound χ col τ s p q) (lz : l ≠ z) (lf : l ≠ f) (xl : o * p l 0 ≤ o * p z 0) : q l 1 < q z 1 := by
  have old := H.old V.hp lz xl
  obtain ⟨le, hr⟩ := H.blind lz xl
  by_cases hσ : l ∈ τ
  swap
  · rw [V.round.idle l hσ]; exact old
  obtain ⟨n1, n2⟩ := H.mid le lf
  obtain ⟨a, b, K, hK⟩ := fiveGoal_turn (col := col) V.ch V.hp V.hb V.hs n1 n2 hσ H.ho
  rw [← V.eq] at hK
  rcases hK with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, h2, h3, -⟩
  · exact h1.1.trans old
  · exact h1.1.trans old
  · rw [h1]; exact old
  have ll := H.two l lz le
  have xa := H.hullLeft V.hp lf K
  refine h3.trans (H.old V.hp (fun h' => ?_) (by rcases xa with h | ⟨h, -⟩ <;> linarith))
  rw [h'] at xa
  rcases xa with h | ⟨-, h⟩ <;> linarith

/-- **`z` changes its column**, and outwards if nobody is behind it. -/
theorem shift (V : SixGoalTurnsRound χ col τ s p q) : o * q z 0 ≠ o * p z 0 ∧ ((∀ r, o * p z 0 ≤ o * p r 0) → o * p z 0 < o * q z 0) := by
  obtain ⟨fz, fe, xf⟩ := H.of_level V
  obtain ⟨n1, n2⟩ := H.mid (l := z) H.G.ce fz.symm
  have hK : Kind5 m p col z (q z) := by rw [V.eq]; exact kind_step V.ch V.hp V.hs z
  have strict : ∀ r, r ≠ z → p r 0 = p z 0 → p z 1 ≤ p r 1 → p z 1 < p r 1 := fun r rz h1 h2 => lt_of_le_of_ne h2 fun h3 => rz (V.hp (P_ext h1 h3.symm))
  rcases hK with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h0, -, -, hL, hR⟩ | ⟨a, b, hl, hab, hi, -, -, -, -, -, hd⟩
  · exact absurd H.S.1 (by rw [h]; exact lt_irrefl _)
  · refine absurd (fun r rz => ?_) n2
    rcases h r rz with h' | ⟨h1, h2⟩
    · left; linarith
    · exact Or.inr ⟨h1, strict r rz h1 h2⟩
  · refine absurd (fun r rz => ?_) n1
    rcases h r rz with h' | ⟨h1, h2⟩
    · left; linarith
    · exact Or.inr ⟨h1, strict r rz h1 h2⟩
  · refine ⟨sixGoalTwoTops_col H.ho h0, fun h => ?_⟩
    rcases H.ho with ho | ho
    · rw [ho] at h ⊢
      have := hL fun r => by linarith [h r]
      linarith
    · rw [ho] at h ⊢
      have := hR fun r => by linarith [h r]
      linarith
  · exfalso
    have hr : radius (p a) (p b) = (p b 0 - p a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
    rw [hr] at hd
    have ta : p a 1 ≤ p z 1 := by rw [H.G.lc]; exact H.G.top a
    have hi := (onCirc_iff hab).1 hi
    have k1 := sq_nonneg (p z 1 - p a 1)
    have ha0 : p a 0 ≤ p z 0 := by
      by_contra h'
      nlinarith [mul_pos (sub_pos.2 (not_le.1 h')) (show 0 < p b 0 - p z 0 by linarith)]
    have hb0 : p z 0 ≤ p b 0 := by
      by_contra h'
      nlinarith [mul_pos (sub_pos.2 (not_le.1 h')) (show 0 < p z 0 - p a 0 by linarith)]
    by_cases hc : p a 0 = p z 0
    · have := (H.S.2 b (by linarith)).2
      rw [abs_of_nonneg (by linarith)] at this
      linarith
    · have := (H.S.2 a hc).2
      rw [abs_of_nonpos (by linarith)] at this
      linarith

/-- A robot that `e` does not see can only go along circles over robots lower than `z`, on one side of `z`. -/
theorem lowPair (V : SixGoalTurnsRound χ col τ s p q) (lz : l ≠ z) (hr : ¬ SeesOpaque p e l) (le : l ≠ e) (Q : SixGoalPassingPair o p l a b x) : o * p b 0 < o * p z 0 ∨ o * p z 0 < o * p a 0 := by
  have be : b ≠ e := fun h => hr (StageInside.sees_symm (h ▸ sixGoalTwoTops_pair V.hp H.ho Q (Or.inr rfl) (h ▸ le.symm)))
  have ae : a ≠ e := fun h => hr (StageInside.sees_symm (h ▸ sixGoalTwoTops_pair V.hp H.ho Q (Or.inl rfl) (h ▸ le.symm)))
  have la : p a 1 < p z 1 := by
    by_cases az : a = z
    · have bz : b ≠ z := fun h => by have := Q.ab; rw [az, h] at this; exact lt_irrefl _ this
      rw [Q.lev]; exact H.two b bz be
    · exact H.two a az ae
  by_contra h'
  rw [not_or, not_lt, not_lt] at h'
  exact sixGoalTwoTops_above V.hp Q lz.symm h'.2 h'.1 la

/-- **Whoever was further out than `z` is so after the round.** -/
theorem rightStay (V : SixGoalTurnsRound χ col τ s p q) (xr : o * p z 0 < o * p r 0) : o * q z 0 < o * q r 0 := by
  have w := H.wide
  by_cases re : r = e
  · rw [re]
    have h1 := H.G.x1
    linarith [H.quarter.2]
  have rz : r ≠ z := fun h' => by rw [h'] at xr; exact lt_irrefl _ xr
  have hs := (H.sunk xr).1
  by_cases hr : SeesOpaque p e r
  · have h3 := (H.brief (H.arc V re rz hr).2.2).2 z xr
    linarith [neg_abs_le (o * q r 0 - o * p r 0)]
  have hK : Kind5 m p col r (q r) := by rw [V.eq]; exact kind_step V.ch V.hp V.hs r
  rcases sixGoalPassing_kind H.ho hK with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨A, B, Q⟩
  · linarith [neg_abs_le (o * q r 0 - o * p r 0), (H.brief h).2 z xr]
  · exact absurd (h e) (not_le.2 (fiveGoal_strict H.he H.G.top re))
  · exact absurd (h z) (not_le.2 xr)
  · rcases H.lowPair V rz hr re Q with h | h
    · linarith [(Q.range (Or.inl rfl)).2]
    · linarith [(H.sunk h).1, Q.x1]

/-- **Whoever was behind `z` is so after the round.** -/
theorem leftStay (V : SixGoalTurnsRound χ col τ s p q) (xl : o * p l 0 < o * p z 0) : o * q l 0 < o * q z 0 := by
  have lz : l ≠ z := fun h' => by rw [h'] at xl; exact lt_irrefl _ xl
  obtain ⟨le, hr⟩ := H.blind lz xl.le
  have hs := (H.sunk' xl).2
  have hK : Kind5 m p col l (q l) := by rw [V.eq]; exact kind_step V.ch V.hp V.hs l
  rcases sixGoalPassing_kind H.ho hK with h | ⟨h, -⟩ | ⟨-, h⟩ | ⟨A, B, Q⟩
  · linarith [le_abs_self (o * q l 0 - o * p l 0), (H.brief h).1 z xl]
  · exact absurd (h z) (not_le.2 xl)
  · linarith
  · rcases H.lowPair V lz hr le Q with h | h
    · linarith [(H.sunk' h).2, Q.x2]
    · linarith [(Q.range (Or.inl rfl)).1]

/-- The factor between the depths of `u` and of a robot `l` in the column of `z` or behind it, both measured from the level of `z`, is unique: `l` is lower than `z`. -/
theorem twoRays {t t' : ℝ} (hj : l ≠ z) (xl : o * p l 0 ≤ o * p z 0) (e1 : p z 1 - p u 1 = t * (p z 1 - p l 1)) (e2 : p z 1 - p u 1 = t' * (p z 1 - p l 1)) : t = t' := by
  have h1 := sub_pos.2 (H.two l hj (H.blind hj xl).1)
  exact mul_right_cancel₀ h1.ne' (e1.symm.trans e2)

/-- **A robot in the column of `z` that is no end rests.** -/
theorem colRest (n6 : n = 6) (V : SixGoalTurnsRound χ col τ s p q) (lz : l ≠ z) (lf : l ≠ f) (xl : o * p l 0 = o * p z 0) : q l = p l := by
  by_cases hσ : l ∈ τ
  swap
  · exact V.round.idle l hσ
  obtain ⟨le, hr⟩ := H.blind lz xl.le
  have ll := H.two l lz le
  have w := H.wide
  have ze : z ≠ e := H.G.ce
  obtain ⟨fz, fe, xf⟩ := H.of_level V
  obtain ⟨n1, n2⟩ := H.mid le lf
  obtain ⟨a, b, K, hK⟩ := fiveGoal_turn (col := col) V.ch V.hp V.hb V.hs n1 n2 hσ H.ho
  rw [← V.eq] at hK
  -- somebody above `l` in the column is in sight
  obtain ⟨k, t, kl, sk, t0, e0, e1⟩ := sixGoalTwoTops_way (o := o) V.hp lz.symm
  rw [xl, sub_self, mul_zero] at e0
  have xk : o * p k 0 = o * p z 0 := by linarith
  have hk : p l 1 < p k 1 := by have := mul_pos t0 (sub_pos.2 ll); linarith
  obtain ⟨u1, t1, a1, a2, a3, -, a5, a6, a7, a8, a9, -, a11⟩ := H.ray V.hp le lz hr
  obtain ⟨ae, be⟩ := hiddenHull hr K
  have xb := H.hullRight V.hp le K
  have bz : b ≠ z := fun h' => by rw [h'] at xb; linarith
  have lb := H.two b bz be
  have xa := H.hullLeft V.hp lf K
  rcases hK with ⟨-, h2, h3⟩ | ⟨-, -, h1⟩ | ⟨h1, -⟩ | ⟨h1, h2, -, h4⟩
  · exfalso
    have xa : o * p a 0 < o * p l 0 := by rcases xa with h | ⟨-, h⟩ <;> linarith
    have az : a ≠ z := fun h' => by rw [h'] at xa; linarith
    obtain ⟨-, hra⟩ := H.blind az (by linarith)
    obtain ⟨u2, t2, b1, b2, b3, -, b5, b6, b7, b8, b9, -, b11⟩ := H.ray V.hp ae az hra
    have la := H.two a az ae
    have u12 : u1 ≠ u2 := fun h' => by
      rw [← h'] at b7 b8
      rw [← h2] at b8
      have := mul_right_cancel₀ (sub_pos.2 ll).ne' (a8.symm.trans b8)
      rw [this, b7] at a7
      have := mul_left_cancel₀ b5.ne' a7
      linarith
    have d1 : p l 1 < p u1 1 := by have := mul_pos (sub_pos.2 a6) (sub_pos.2 ll); linarith
    have d2 : p a 1 < p u2 1 := by have := mul_pos (sub_pos.2 b6) (sub_pos.2 la); linarith
    have ne1 : ∀ i, o * p i 0 ≤ o * p z 0 → i ≠ u1 := fun i hi h' => by rw [h'] at hi; linarith
    have ne2 : ∀ i, o * p i 0 ≤ o * p z 0 → i ≠ u2 := fun i hi h' => by rw [h'] at hi; linarith
    have bu1 : b ≠ u1 := fun h' => by rw [← h'] at d1; linarith
    have bu2 : b ≠ u2 := fun h' => by rw [← h'] at d2; linarith
    have ab : a ≠ b := fun h' => by rw [h'] at xa; linarith
    exact sixGoalTwoTops_seven n6 (l := [z, e, l, a, b, u1, u2]) (by
      simp [ze, lz.symm, az.symm, bz.symm, a3.symm, b3.symm, le.symm, ae.symm, be.symm, a1.symm, b1.symm, K.na.symm, K.nb.symm, a2.symm, ne2 l xl.le, ab, ne1 a (by linarith), b2.symm, bu1, bu2, u12]) rfl
  · exact absurd (h1 k kl sk) (not_le.2 hk)
  · exact h1
  · exfalso
    -- the robot `k` of the column above `l`, with its own hiding robot
    have two : ∀ k', k' ≠ z → k' ≠ l → o * p k' 0 = o * p z 0 → ∃ u2, u2 ≠ e ∧ u2 ≠ z ∧ u2 ≠ k' ∧ u1 ≠ u2 ∧ o * p z 0 < o * p u2 0 := fun k' k1 k2 k3 => by
      obtain ⟨ke, hrk⟩ := H.blind k1 k3.le
      obtain ⟨u2, t2, b1, b2, b3, -, b5, b6, b7, b8, b9, -, b11⟩ := H.ray V.hp ke k1 hrk
      refine ⟨u2, b1, b3, b2, fun h' => k2 (V.hp (P_ext (sixGoalTwoTops_eq H.ho (k3.trans xl.symm)) ?_)), b11⟩
      rw [← h'] at b7 b8
      rw [k3] at b7
      rw [xl] at a7
      have := mul_right_cancel₀ (sub_pos.2 w).ne' (a7.symm.trans b7)
      rw [this, b8] at a8
      have := mul_left_cancel₀ b5.ne' a8
      linarith
    have xa' : o * p a 0 < o * p l 0 := by rcases xa with h | ⟨-, h⟩ <;> linarith
    have az : a ≠ z := fun h' => by rw [h'] at xa'; linarith
    have ka : k ≠ a := fun h' => by rw [← h'] at xa'; linarith
    have kb : k ≠ b := fun h' => by rw [← h'] at xb; linarith
    have hka := ((h4 k kl sk).resolve_left ka).resolve_left kb
    have kz : k ≠ z := fun h' => by rw [h'] at hka; linarith [H.two a az ae]
    obtain ⟨u2, b1, b3, b2, u12, b11⟩ := two k kz kl xk
    have ne1 : ∀ i, o * p i 0 ≤ o * p z 0 → i ≠ u1 := fun i hi h' => by rw [h'] at hi; linarith
    have ne2 : ∀ i, o * p i 0 ≤ o * p z 0 → i ≠ u2 := fun i hi h' => by rw [h'] at hi; linarith
    exact sixGoalTwoTops_seven n6 (l := [z, e, l, k, a, u1, u2]) (by
      simp [ze, lz.symm, kz.symm, az.symm, a3.symm, b3.symm, le.symm, (H.blind kz xk.le).1.symm, ae.symm, a1.symm, b1.symm, kl.symm, K.na.symm, a2.symm, ne2 l xl.le, ka, ne1 k xk.le, b2.symm,
        ne1 a (by linarith), ne2 a (by linarith), u12]) rfl

/-- The end `f` does not go inwards. -/
theorem farEnd (V : SixGoalTurnsRound χ col τ s p q) (hd : FiveLosses.DepartsAt o p q) : Outer (-o) q f ∧ o * q f 0 ≤ o * p f 0 := by
  obtain ⟨h1, h2⟩ := sixGoal_outer V.round V.hb (fiveInside_neg H.ho) H.hf (V.one H.ho hd)
  exact ⟨h1, by linarith⟩

/-- **After the round `z` is alone in its column, with a robot strictly on each side.** -/
theorem free (n6 : n = 6) (V : SixGoalTurnsRound χ col τ s p q) (hd : FiveLosses.DepartsAt o p q) : (∀ l, l ≠ z → q l 0 ≠ q z 0) ∧ o * q f 0 < o * q z 0 ∧ o * q z 0 < o * q e 0 := by
  obtain ⟨fz, fe, xf⟩ := H.of_level V
  have ff : o * q f 0 < o * q z 0 := by
    rcases xf.lt_or_eq with h | h
    · exact H.leftStay V h
    · have h1 := (H.shift V).2 fun r => by have := H.hf.le r; linarith
      linarith [(H.farEnd V hd).2]
  refine ⟨fun l lz h' => ?_, ff, H.rightStay V H.wide⟩
  have h' : o * q l 0 = o * q z 0 := by rw [h']
  rcases lt_trichotomy (o * p l 0) (o * p z 0) with h | h | h
  · exact (H.leftStay V h).ne h'
  · by_cases lf : l = f
    · rw [lf] at h'; exact ff.ne h'
    · rw [H.colRest n6 V lz lf h, h] at h'
      exact (H.shift V).1 h'.symm
  · exact (H.rightStay V h).ne' h'

end SixGoalTwoTopsLeave

end Turns

section Tops

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {a b c e f g h i j k l r u v w z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x y : P}

namespace SixGoalTwoTopsLeave

variable (H : SixGoalTwoTopsLeave m o p q z e h f)
include H

/-- The heir was deeper than a robot of the circle that is not lower than `z` after the round. -/
theorem heirBelow (V : SixGoalTurnsRound χ col τ s p q) (ge : g ≠ e) (gz : g ≠ z) (hg : SeesOpaque p e g) (hq : q z 1 ≤ q g 1) : p h 1 < p g 1 := by
  obtain ⟨-, -, h1⟩ := H.outer V ge gz hg hq
  obtain ⟨h2, h3, h4, h5⟩ := H.heir
  have h6 := H.quarter.1
  have w := H.wide
  have d0 : 0 < p z 1 - q z 1 := sub_pos.2 H.S.1
  have h7 : (4 * (p z 1 - q z 1)) ^ 2 < (o * p e 0 - o * p z 0) ^ 2 := pow_lt_pow_left₀ h6 (by linarith) two_ne_zero
  by_contra h'
  have h8 : (p z 1 - p h 1) ^ 2 ≤ (p z 1 - p g 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  rw [h4] at h8
  nlinarith [mul_pos (show 0 < 2 * (o * p h 0 - o * p z 0) - (o * p e 0 - o * p z 0) by linarith) (show 0 < 4 * (o * p e 0 - o * p h 0) - (o * p e 0 - o * p z 0) by linarith)]

/-- Two robots of the circle far out: the one that is not higher is not further out, and only one of them is on a level. -/
theorem arcOrder (V : SixGoalTurnsRound χ col τ s p q) (ge : g ≠ e) (gz : g ≠ z) (hg : SeesOpaque p e g) (hq : q z 1 ≤ q g 1) (le : l ≠ e) (lz : l ≠ z) (hl : SeesOpaque p e l) (lg : l ≠ g)
    (hle : q l 1 ≤ q g 1) : o * q l 0 < o * q g 0 ∧ q l 1 < q g 1 := by
  obtain ⟨g1, g2, -⟩ := H.outer V ge gz hg hq
  obtain ⟨c1, c2, -⟩ := H.arc V ge gz hg
  obtain ⟨d1, d2, -⟩ := H.arc V le lz hl
  have w := H.wide
  have same : o * q l 0 = o * q g 0 → q l 1 = q g 1 → False := fun h1 h2 => lg (V.hq (P_ext (sixGoalTwoTops_eq H.ho h1) h2))
  have h3 : (p z 1 - q g 1) ^ 2 ≤ (p z 1 - q l 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have key : o * q l 0 < o * q g 0 := by
    by_contra h'
    have h' := not_lt.1 h'
    have h4 := h3
    rw [c1, d1] at h4
    have h5 : (o * q l 0 - o * q g 0) * (o * q l 0 + o * q g 0 - o * p z 0 - o * p e 0) ≤ 0 := by linarith
    have h6 : o * q l 0 = o * q g 0 := by
      by_contra hne
      exact absurd h5 (not_le.2 (mul_pos (sub_pos.2 (lt_of_le_of_ne h' (Ne.symm hne))) (by linarith)))
    refine same h6 ?_
    have h7 : (p z 1 - q l 1) ^ 2 = (p z 1 - q g 1) ^ 2 := by rw [c1, d1, h6]
    have := (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1 h7
    linarith
  refine ⟨key, lt_of_le_of_ne hle fun h1 => ?_⟩
  have h4 : 4 * (o * p e 0 - o * p z 0) < 5 * (o * q l 0 - o * p z 0) := (H.outer V le lz hl (by rw [h1]; exact hq)).1
  have h7 : (p z 1 - q l 1) ^ 2 = (p z 1 - q g 1) ^ 2 := by rw [h1]
  rw [c1, d1] at h7
  have h5 : (o * q g 0 - o * q l 0) * (o * q l 0 + o * q g 0 - o * p z 0 - o * p e 0) = 0 := by linarith
  exact absurd h5 (mul_pos (sub_pos.2 key) (by linarith)).ne'

/-- **A robot of the circle that is a top robot after the round is then the end**, and only `z` and `f` can be on its level. -/
theorem circTop (n6 : n = 6) (V : SixGoalTurnsRound χ col τ s p q) (hd : FiveLosses.DepartsAt o p q) (ge : g ≠ e) (gz : g ≠ z) (hg : SeesOpaque p e g)
    (top : ∀ l, q l 1 ≤ q g 1) : Outer o q g ∧ ∀ l, l ≠ z → l ≠ g → l ≠ f → q l 1 < q g 1 := by
  have hq := top z
  obtain ⟨g1, g2, g3⟩ := H.outer V ge gz hg hq
  obtain ⟨fz, fe, xf⟩ := H.of_level V
  obtain ⟨xg1, xg2⟩ := H.side ge gz hg
  have w := H.wide
  have zg := H.rightStay V xg1
  have hh := H.heir
  have hbel := H.heirBelow V ge gz hg hq
  have gh : g ≠ h := fun h' => by rw [h'] at hbel; exact lt_irrefl _ hbel
  have gf : g ≠ f := fun h' => by rw [h'] at xg1; linarith
  have circ : ∀ k, k ≠ e → k ≠ z → SeesOpaque p e k → o * q k 0 ≤ o * q g 0 := fun k k1 k2 k3 => by
    by_cases kg : k = g
    · rw [kg]
    · exact (H.arcOrder V ge gz hg hq k1 k2 k3 kg (top k)).1.le
  have out : ∀ l, l ≠ g → o * q l 0 < o * q g 0 := fun l lg => by
    by_cases lz : l = z
    · rw [lz]; exact zg
    by_cases le : l = e
    · rw [le]; linarith [H.G.x2]
    rcases lt_trichotomy (o * p l 0) (o * p z 0) with xl | xl | xl
    · exact (H.leftStay V xl).trans zg
    · by_cases lf : l = f
      · rw [lf]; exact (H.free n6 V hd).2.1.trans zg
      · rw [H.colRest n6 V lz lf xl]; linarith
    by_cases hl : SeesOpaque p e l
    · exact (H.arcOrder V ge gz hg hq le lz hl lg (top l)).1
    obtain ⟨k, t, k1, k2, k3, sk, t0, t1, e0, e1, h5, h6, h7⟩ := H.ray V.hp le lz hl
    have xle := fiveGoal_strict H.he H.G.top le
    have xk : o * p l 0 < o * p k 0 := by have := mul_pos (sub_pos.2 t1) (sub_pos.2 xle); linarith
    have dk : p l 1 < p k 1 := by have := mul_pos (sub_pos.2 t1) (sub_pos.2 (H.two l lz le)); linarith
    have b1 := (H.brief (H.arc V k1 k3 sk).2.2).2 l xk
    have b2 := neg_abs_le (o * q k 0 - o * p k 0)
    have b3 := circ k k1 k3 sk
    have hK : Kind5 m p col l (q l) := by rw [V.eq]; exact kind_step V.ch V.hp V.hs l
    rcases sixGoalPassing_kind H.ho hK with h' | ⟨h', -⟩ | ⟨-, h'⟩ | ⟨A, B, Q⟩
    · linarith [le_abs_self (o * q l 0 - o * p l 0), (H.brief h').1 k xk]
    · exact absurd (h' e) (not_le.2 xle)
    · linarith
    have rl := Q.range (Or.inl rfl)
    have xA : o * p z 0 < o * p A 0 := by
      rcases H.lowPair V lz hl le Q with h' | h'
      · linarith [rl.2]
      · exact h'
    by_cases Bl : B = l
    · have := Q.x2; rw [Bl] at this; linarith
    have Be : B ≠ e := fun h' => hl (StageInside.sees_symm (h' ▸ sixGoalTwoTops_pair V.hp H.ho Q (Or.inr rfl) (h' ▸ Ne.symm le)))
    have lh : l ≠ h := fun h' => hl (h' ▸ H.seesHeir V.hp)
    have lf : l ≠ f := fun h' => by rw [h'] at xl; linarith
    have hf : h ≠ f := fun h' => by have := (H.side H.G.he H.hz (H.seesHeir V.hp)).1; rw [h'] at this; linarith
    have six := sixGoalTwoTops_six n6 (a := z) (b := e) (c := h) (d := g) (e := l) (f := f) (by
      simp [H.G.ce, H.hz.symm, gz.symm, Ne.symm lz, fz.symm, H.G.he.symm, ge.symm, Ne.symm le, fe.symm, gh.symm, lh.symm, hf, Ne.symm lg, gf, lf])
    have xB := rl.2
    rcases six B with h' | h' | h' | h' | h' | h'
    · rw [h'] at xB; linarith
    · exact absurd h' Be
    · have := Q.x2; rw [h'] at this; linarith
    · exfalso
      have lev := Q.lev
      rw [h'] at lev
      have lowg := H.two g gz ge
      rcases six A with h'' | h'' | h'' | h'' | h'' | h''
      · rw [h''] at xA; exact lt_irrefl _ xA
      · rw [h'', ← H.G.lc] at lev; linarith
      · rw [h''] at lev; linarith
      · have := Q.ab; rw [h', h''] at this; exact lt_irrefl _ this
      · rw [h''] at lev
        rcases six k with h3 | h3 | h3 | h3 | h3 | h3
        · exact k3 h3
        · exact k1 h3
        · rw [h3] at dk; linarith
        · rw [h3] at dk; linarith
        · exact k2 h3
        · rw [h3] at h7; linarith
      · rw [h''] at xA; linarith
    · exact absurd h' Bl
    · rw [h'] at xB; linarith
  have hg' : Outer o q g := fun l lg => Or.inl (out l lg)
  refine ⟨hg', fun l lz lg lf => ?_⟩
  by_cases le : l = e
  · rw [le]; exact H.endDeep.trans_le hq
  rcases le_or_gt (o * p l 0) (o * p z 0) with xl | xl
  · exact (H.inner V lz lf xl).trans_le hq
  by_cases hl : SeesOpaque p e l
  · exact (H.arcOrder V ge gz hg hq le lz hl lg (top l)).2
  rcases H.hiddenTurn n6 V le hl xl with h1 | h1
  · exact h1.trans_le hq
  rcases H.behind V le lz hl with h2 | ⟨k, -, -, -, -, h2⟩
  · exact (h1.trans_lt h2).trans_le hq
  · exact (h1.trans_lt h2).trans_le (top k)

/-- A top robot after the round other than `z` is a robot of the circle, or `f`. -/
theorem who (n6 : n = 6) (V : SixGoalTurnsRound χ col τ s p q) (uz : u ≠ z) (top : ∀ l, q l 1 ≤ q u 1) : u = f ∨ (u ≠ e ∧ SeesOpaque p e u) := by
  by_cases ue : u = e
  · have := top z; rw [ue] at this; exact absurd H.endDeep (not_lt.2 this)
  rcases le_or_gt (o * p u 0) (o * p z 0) with xl | xl
  · by_contra h'
    exact absurd (H.inner V uz (fun h => h' (Or.inl h)) xl) (not_lt.2 (top z))
  by_cases hl : SeesOpaque p e u
  · exact Or.inr ⟨ue, hl⟩
  exfalso
  rcases H.hiddenTurn n6 V ue hl xl with h1 | h1
  · exact absurd h1 (not_lt.2 (top z))
  rcases H.behind V ue uz hl with h2 | ⟨k, -, -, -, -, h2⟩
  · exact absurd (h1.trans_lt h2) (not_lt.2 (top z))
  · exact absurd (h1.trans_lt h2) (not_lt.2 (top k))

/-- **`f` does not climb to the new level of `z`** if both are then on top. -/
theorem noTie (V : SixGoalTurnsRound χ col τ s p q) (top : ∀ l, q l 1 ≤ q z 1) : q f 1 ≠ q z 1 := fun h' => by
  obtain ⟨fz, fe, xf⟩ := H.of_level V
  have old := H.old V.hp fz xf
  have hσ : f ∈ τ := by by_contra h2; rw [V.round.idle f h2] at h'; exact old.ne h'
  obtain ⟨-, ⟨j, j1, j2⟩, -⟩ := V.round.climb (-o) f (fiveInside_neg H.ho) V.hb H.hf hσ ⟨z, H.two f fz fe⟩
  rw [h'] at j2
  have d0 := H.S.1
  have jz : j ≠ z := fun h => by rw [h] at j2; linarith
  have je : j ≠ e := fun h => by rw [h, ← H.G.lc] at j2; linarith
  rcases le_or_gt (o * p j 0) (o * p z 0) with xl | xl
  · linarith [H.old V.hp jz xl]
  by_cases hl : SeesOpaque p e j
  · obtain ⟨n1, n2⟩ := H.mid (l := z) H.G.ce fz.symm
    rcases sixGoalTops_level V (fun i => by rw [H.G.lc]; exact H.G.top i) n1 n2 jz (H.chord V.hp jz.symm H.G.ce je H.G.sc hl) with h1 | h1
    · rw [h1] at d0; exact lt_irrefl _ d0
    · exact h1 j2
  · rcases H.behind V je jz hl with h2 | ⟨k, -, -, -, -, h2⟩
    · linarith
    · linarith [top k]

/-- **The end of the round**: an end is alone on top; or `z` is the only top robot; or `z` and an end `g`, that was on the circle and is not `h`, are the only two top robots. -/
theorem tops (n6 : n = 6) (V : SixGoalTurnsRound χ col τ s p q) (hN' : ∀ o e f, ¬ Pair o q e f) (hd : FiveLosses.DepartsAt o p q) :
    (∃ t, SixGoalPassingAlone q t) ∨ (∀ l, l ≠ z → q l 1 < q z 1) ∨
      ∃ g, g ≠ e ∧ g ≠ z ∧ g ≠ h ∧ SeesOpaque p e g ∧ Outer o q g ∧ q g 1 = q z 1 ∧ ∀ l, l ≠ z → l ≠ g → q l 1 < q z 1 := by
  obtain ⟨u, -, hu⟩ := Finset.univ.exists_max_image (fun l => q l 1) ⟨z, Finset.mem_univ _⟩
  have hu : ∀ l, q l 1 ≤ q u 1 := fun l => hu l (Finset.mem_univ _)
  by_cases hc : ∃ g, g ≠ e ∧ g ≠ z ∧ SeesOpaque p e g ∧ ∀ l, q l 1 ≤ q g 1
  · obtain ⟨g, ge, gz, hg, top⟩ := hc
    obtain ⟨h1, h2'⟩ := H.circTop n6 V hd ge gz hg top
    obtain ⟨fz, -, xf⟩ := H.of_level V
    have fg : f ≠ g := fun h' => by have := (H.side ge gz hg).1; rw [← h'] at this; linarith
    -- if `f` were on this level too, there would be a `Pair`
    have lf : q f 1 < q g 1 := lt_of_le_of_ne (top f) fun h' => by
      have hz : q z 1 < q g 1 := lt_of_le_of_ne (top z) fun h3 => H.noTie V (fun l => by rw [h3]; exact top l) (h'.trans h3.symm)
      refine hN' o g f ⟨H.ho, h1, (H.farEnd V hd).1, fiveGoal_strict h1 top fg, h', fun l l1 l2 => ?_⟩
      by_cases lz : l = z
      · rw [lz]; exact hz
      · exact h2' l lz l1 l2
    have h2 : ∀ l, l ≠ z → l ≠ g → q l 1 < q g 1 := fun l l1 l2 => by
      by_cases l3 : l = f
      · rw [l3]; exact lf
      · exact h2' l l1 l2 l3
    rcases (top z).lt_or_eq with h3 | h3
    · refine Or.inl ⟨g, ⟨o, H.ho, h1⟩, fun l lg => ?_⟩
      by_cases lz : l = z
      · rw [lz]; exact h3
      · exact h2 l lz lg
    · refine Or.inr (Or.inr ⟨g, ge, gz, fun h' => ?_, hg, h1, h3.symm, fun l l1 l2 => by rw [h3]; exact h2 l l1 l2⟩)
      have := (H.heirDeep V).1
      rw [← h', h3] at this; exact lt_irrefl _ this
  · have only : ∀ u, u ≠ z → (∀ l, q l 1 ≤ q u 1) → u = f := fun u uz top => by
      rcases H.who n6 V uz top with h1 | ⟨h1, h2⟩
      · exact h1
      · exact absurd ⟨u, h1, uz, h2, top⟩ hc
    by_cases hz : ∀ l, l ≠ z → q l 1 < q z 1
    · exact Or.inr (Or.inl hz)
    · push Not at hz
      obtain ⟨v, vz, hv⟩ := hz
      -- a top robot that is not `z`
      have uf : ∀ l, q l 1 ≤ q f 1 := by
        by_cases uz : u = z
        · have : ∀ l, q l 1 ≤ q v 1 := fun l => (hu l).trans (by rw [uz]; exact hv)
          rw [← only v vz this]; exact this
        · rw [← only u uz hu]; exact hu
      refine Or.inl ⟨f, ⟨-o, fiveInside_neg H.ho, (H.farEnd V hd).1⟩, fun l lf => lt_of_le_of_ne (uf l) fun h1 => ?_⟩
      by_cases lz : l = z
      · rw [lz] at h1
        exact H.noTie V (fun k => by rw [h1]; exact uf k) h1.symm
      · exact lf (only l lz fun k => by rw [h1]; exact uf k)

end SixGoalTwoTopsLeave

end Tops

section Counts

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {a b c' e f g h i j k l u v w x y z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {c : ℕ → Config n} {σ : RoundSchedule (Fin n)} {r t d T N : ℕ}

/-- The first round and the rest. -/
theorem sixGoalTwoTops_cons (rT : r < T) : (departures c r T).card ≤ (departures c (r + 1) T).card + 1 ∧ (¬ Departure (c r) (c (r + 1)) → (departures c r T).card = (departures c (r + 1) T).card) := by
  unfold departures
  rw [← Finset.insert_Ico_add_one_left_eq_Ico rT, Finset.filter_insert]
  constructor
  · split_ifs
    · exact Finset.card_insert_le _ _
    · omega
  · intro h; rw [ite_eq_right h]

theorem sixGoalTwoTops_nil (h : T ≤ r) : (departures c r T).card = 0 := by unfold departures; rw [Finset.Ico_eq_empty (by omega)]; rfl

/-- With an end alone on top no end goes inwards before level ends. -/
theorem sixGoalTwoTops_alone (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r)) (A : ∃ t, SixGoalPassingAlone (c r) t) (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k)) :
    (departures c r T).card = 0 := by
  obtain ⟨f, A⟩ := A
  have hB := run_broad hχ hr hb
  have key : ∀ k, r ≤ k → k < T → SixGoalPassingAlone (c k) f := by
    intro k h1
    induction k, h1 using Nat.le_induction with
    | base => exact fun _ => A
    | succ k h1 ih =>
      intro h2
      obtain ⟨s, V⟩ := sixGoalTops_round hχ hr hb hL h1 (by omega)
      have := (ih (by omega)).next (col := col) (τ := σ k) (s := s) hχ V.hp V.hb V.hs V.hL (by rw [← V.eq]; exact hL _ (by omega) h2)
      rwa [← V.eq] at this
  refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun k hk hd => ?_)
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hk
  obtain ⟨s, V⟩ := sixGoalTops_round hχ hr hb hL h1 h2
  obtain ⟨o, ho, hd⟩ := sixGoalTops_departure.1 hd
  rw [V.eq] at hd
  exact (key k h1 h2).stays hχ V.hp V.hb V.hs V.hL ho hd

/-- **What a departure from two top robots does**: `z` and `e` are the only top robots, and `e` goes inwards.  Then `z` rests, or `SixGoalTwoTopsLeave`. -/
theorem sixGoalTwoTops_leave (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hd : FiveLosses.DepartsAt o p q) (ze : z ≠ e) (lz : p z 1 = p e 1)
    (two : ∀ l, l ≠ z → l ≠ e → p l 1 < p z 1) : ∃ h f, Outer (-o) p f ∧ f ≠ z ∧ (q z = p z ∨ SixGoalTwoTopsLeave m o p q z e h f) := by
  obtain ⟨e', he', hlt⟩ := hd
  obtain rfl := outer_unique he' he
  rw [V.eq] at hlt
  obtain ⟨c, h, G⟩ := fiveGoal_go V.ch V.hp V.hb V.hs V.hL ho he hlt
  rw [← V.eq] at G
  have cz : c = z := by
    by_contra hne
    have := two c hne G.ce
    rw [G.lc, lz] at this; exact lt_irrefl _ this
  rw [cz] at G
  obtain ⟨f, hf⟩ := exists_outer V.hp z (fiveInside_neg ho)
  have fz : f ≠ z := fun h' => by
    rw [h'] at hf
    exact V.hL (fiveGoal_level ho he hf ze G.top lz)
  refine ⟨h, f, hf, fz, ?_⟩
  by_cases hσ : z ∈ τ
  swap
  · exact Or.inl (V.round.idle z hσ)
  obtain ⟨n1, n2⟩ := fiveGoal_mid ho he hf ze fz.symm
  obtain ⟨a, b, -, ⟨h1, -⟩ | ⟨h1, -⟩⟩ := fiveGoal_high (fiveGoal_turn (col := col) V.ch V.hp V.hb V.hs n1 n2 hσ ho) fun i => by rw [lz]; exact G.top i
  · rw [← V.eq] at h1; exact Or.inl h1
  · rw [← V.eq] at h1; exact Or.inr ⟨ho, he, hf, G, two, h1⟩

/-- **Two top robots `z` and the end `e`, two more robots `u`, `v` on the side of `e` and two robots `x`, `y` on the other side.** -/
structure SixGoalTwoTopsWait (o : ℝ) (p : Config n) (z e u v x y : Fin n) : Prop where
  he : Outer o p e
  le : p e 1 = p z 1
  low : ∀ l, l ≠ z → l ≠ e → p l 1 < p z 1
  xe : o * p z 0 < o * p e 0
  xu : o * p z 0 < o * p u 0
  xv : o * p z 0 < o * p v 0
  yx : o * p x 0 < o * p z 0
  yy : o * p y 0 < o * p z 0
  ue : u ≠ e
  ve : v ≠ e
  uv : u ≠ v
  all : ∀ l, l = z ∨ l = e ∨ l = u ∨ l = v ∨ l = x ∨ l = y

theorem SixGoalTwoTopsWait.top (W : SixGoalTwoTopsWait o p z e u v x y) (l : Fin n) : p l 1 ≤ p z 1 := by
  by_cases h1 : l = z
  · rw [h1]
  by_cases h2 : l = e
  · rw [h2, W.le]
  exact (W.low l h1 h2).le

theorem SixGoalTwoTopsWait.right (W : SixGoalTwoTopsWait o p z e u v x y) (hl : o * p z 0 < o * p l 0) : l = u ∨ l = e ∨ l = v := by
  rcases W.all l with h | h | h | h | h | h
  · rw [h] at hl; exact absurd hl (lt_irrefl _)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · rw [h] at hl; exact absurd hl (not_lt.2 W.yx.le)
  · rw [h] at hl; exact absurd hl (not_lt.2 W.yy.le)

theorem SixGoalTwoTopsWait.left (W : SixGoalTwoTopsWait o p z e u v x y) (hl : o * p l 0 < o * p z 0) : l = x ∨ l = y := by
  rcases W.all l with h | h | h | h | h | h
  · rw [h] at hl; exact absurd hl (lt_irrefl _)
  · rw [h] at hl; exact absurd hl (not_lt.2 W.xe.le)
  · rw [h] at hl; exact absurd hl (not_lt.2 W.xu.le)
  · rw [h] at hl; exact absurd hl (not_lt.2 W.xv.le)
  · exact Or.inl h
  · exact Or.inr h

theorem SixGoalTwoTopsWait.base (W : SixGoalTwoTopsWait o p z e u v x y) (ho : o = 1 ∨ o = -1) : SixGoalTurnsBase p z := by
  refine ⟨W.top, fun l lz h => ?_, sixGoalTurns_both ho ⟨e, W.xe⟩ ⟨x, by linarith [W.yx]⟩, sixGoalTurns_both ho ⟨u, e, v, fun l hl => W.right hl⟩ ⟨x, y, y, fun l hl => ?_⟩⟩
  · have xl : o * p l 0 = o * p z 0 := by rw [h]
    rcases W.all l with h | h | h | h | h | h
    · exact lz h
    · rw [h] at xl; exact W.xe.ne' xl
    · rw [h] at xl; exact W.xu.ne' xl
    · rw [h] at xl; exact W.xv.ne' xl
    · rw [h] at xl; exact W.yx.ne xl
    · rw [h] at xl; exact W.yy.ne xl
  · rcases W.left (l := l) (by linarith) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- All robots after a round in which `z` rests, `e` and the other end excepted, are lower than `z`. -/
theorem SixGoalTwoTopsWait.others (W : SixGoalTwoTopsWait o p z e u v x y) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (hf : Outer (-o) p f) (lz : l ≠ z) (le : l ≠ e) (lf : l ≠ f) : q l 1 < p z 1 := by
  rcases V.inner W.top ho W.he hf le lf with h | h
  · rw [h]; exact W.low l lz le
  · exact h

/-- **After a departure in which `z` rests there are at most two more.** -/
theorem SixGoalTwoTopsWait.phase (W : SixGoalTwoTopsWait o p z e u v x y) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (hd : FiveLosses.DepartsAt o p q) (hz : q z = p z) :
    SixGoalTurnsPhase m q z 0 := by
  have St := V.stay W.top hz
  have ho' := fiveInside_neg ho
  have B := W.base ho
  have top : ∀ l, q l 1 ≤ q z 1 := fun l => by rw [hz, V.eq]; exact sixGoalFewRounds_below V.ch V.hp V.hb V.hs V.hL W.top l
  have B' : SixGoalTurnsBase q z := B.next St top
  obtain ⟨f, hf⟩ := exists_outer V.hp z ho'
  have xf : o * p f 0 < o * p z 0 := by have := hf.le x; linarith [W.yx]
  have old : ∀ l, o * q z 0 < o * q l 0 → o * p z 0 < o * p l 0 := fun l hl => St.back B.hc ho hl
  have old' : ∀ l, -o * q z 0 < -o * q l 0 → o * p l 0 < o * p z 0 := fun l hl => by have := St.back B.hc ho' hl; linarith
  refine ⟨B', sixGoalTurns_both ho (Or.inl fun l hl => ?_) ?_⟩
  · have xl := old l hl
    rw [hz]
    by_cases le : l = e
    · rw [le, ← W.le]; exact (V.leaves ho W.he hd).2.1
    · exact W.others V ho hf (fun h => by rw [h] at xl; exact lt_irrefl _ xl) le fun h => by rw [h] at xl; linarith
  by_cases lf : q f 1 = q z 1
  swap
  · refine Or.inl fun l hl => ?_
    have xl := old' l hl
    by_cases h : l = f
    · rw [h]; exact lt_of_le_of_ne (top f) lf
    · rw [hz]
      exact W.others V ho hf (fun h => by rw [h] at xl; exact lt_irrefl _ xl) (fun h => by rw [h] at xl; linarith [W.xe]) h
  have hf' := (sixGoal_outer V.round V.hb ho' hf (V.one ho hd)).1
  have xf' : -o * q z 0 < -o * q f 0 := St (-o) ho' f (by linarith)
  refine Or.inr ⟨f, x, y, hf', xf', lf, fun l l1 l2 => ?_, B'.hc, ⟨e, by have := St o ho e W.xe; linarith⟩, fun l hl => ?_, fun a b h1 h2 h3 h4 _ => ?_⟩
  · rw [hz]
    by_cases le : l = e
    · rw [le, ← W.le]; exact (V.leaves ho W.he hd).2.1
    · exact W.others V ho hf l1 le l2
  · rcases W.left (old' l hl) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · -- `f` is one of `x`, `y`, so there is only one robot besides it on this side
    exfalso
    have hab : a ≠ b := fun h => by rw [h] at h4; exact lt_irrefl _ h4
    rcases W.left (old' a (h3.trans h4)) with ha | ha <;> rcases W.left (old' b h3) with hb | hb <;> rcases W.left xf with hf | hf
    · exact hab (ha.trans hb.symm)
    · exact hab (ha.trans hb.symm)
    · exact h1 (ha.trans hf.symm)
    · exact h2 (hb.trans hf.symm)
    · exact h2 (hb.trans hf.symm)
    · exact h1 (ha.trans hf.symm)
    · exact hab (ha.trans hb.symm)
    · exact hab (ha.trans hb.symm)

/-- **A round without a departure**: the same again, or an end is alone on top. -/
theorem SixGoalTwoTopsWait.next (W : SixGoalTwoTopsWait o p z e u v x y) (V : SixGoalTurnsRound χ col τ s p q) (hL' : ¬ Level q) (ho : o = 1 ∨ o = -1) (hd : ¬ Departure p q) :
    SixGoalTwoTopsWait o q z e u v x y ∨ ∃ t, SixGoalPassingAlone q t := by
  have no : ∀ o' : ℝ, (o' = 1 ∨ o' = -1) → ¬ FiveLosses.DepartsAt o' p q := fun o' h1 h2 => hd (sixGoalTops_departure.2 ⟨o', h1, h2⟩)
  have B := W.base ho
  by_cases hz : q z = p z
  swap
  · refine Or.inr (B.alone V hL' (sixGoalTurns_both ho (fun l hl ll => ?_) fun l hl ll => ?_) no hz)
    · have le : l = e := by
        by_contra hne
        exact (W.low l (fun h => by rw [h] at hl; exact lt_irrefl _ hl) hne).ne ll
      rw [le]; exact W.he
    · exact absurd ll (W.low l (fun h => by rw [h] at hl; exact lt_irrefl _ hl) fun h => by rw [h] at hl; linarith [W.xe]).ne
  left
  have St := V.stay W.top hz
  have ho' := fiveInside_neg ho
  have top : ∀ l, q l 1 ≤ q z 1 := fun l => by rw [hz, V.eq]; exact sixGoalFewRounds_below V.ch V.hp V.hb V.hs V.hL W.top l
  obtain ⟨f, hf⟩ := exists_outer V.hp z ho'
  have fe : f ≠ e := fun h => by have := hf.le x; rw [h] at this; linarith [W.yx, W.xe]
  have oe := sixGoal_outer V.round V.hb ho W.he (no o ho)
  have of := sixGoal_outer V.round V.hb ho' hf (no (-o) ho')
  have le : q e 1 = q z 1 := by
    rw [hz, ← W.le]
    rcases V.round.top o e ho V.hb W.he (fun ⟨j, hj⟩ => by rw [W.le] at hj; exact absurd (W.top j) (not_le.2 hj)) with h | ⟨-, h⟩ | ⟨h, -⟩
    · rw [h]
    · exact h
    · exact absurd oe.2 (not_le.2 h)
  have side : ∀ l, o * p l 0 < o * p z 0 → o * q l 0 < o * q z 0 := fun l hl => by have := St (-o) ho' l (by linarith); linarith
  refine ⟨oe.1, le, fun l lz lne => ?_, St o ho e W.xe, St o ho u W.xu, St o ho v W.xv, side x W.yx, side y W.yy, W.ue, W.ve, W.uv, W.all⟩
  by_cases lf : l = f
  · rw [lf]
    exact lt_of_le_of_ne (top f) fun h => hL' (fiveGoal_level ho oe.1 of.1 fe (fun j => by rw [le]; exact top j) (h.trans le.symm))
  · rw [hz]; exact W.others V ho hf lz lne lf

/-- **From such a state at most three departures**, for six robots. -/
theorem SixGoalTwoTopsWait.count (n6 : n = 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r)) (W : SixGoalTwoTopsWait o (c r) z e u v x y) (ho : o = 1 ∨ o = -1)
    (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k)) : (departures c r T).card ≤ 3 := by
  obtain ⟨N, hN⟩ : ∃ N, T - r = N := ⟨_, rfl⟩
  induction N generalizing r with
  | zero => rw [sixGoalTwoTops_nil (by omega)]; omega
  | succ N ih =>
    obtain ⟨s, V⟩ := sixGoalTops_round hχ hr hb hL le_rfl (by omega)
    have hb' := run_broad hχ hr hb (r + 1) (by omega)
    obtain ⟨h1, h2⟩ := sixGoalTwoTops_cons (c := c) (r := r) (T := T) (by omega)
    have hL1 : ∀ k, r + 1 ≤ k → k < T → ¬ Level (c k) := fun k a b => hL k (by omega) b
    by_cases last : T = r + 1
    · rw [sixGoalTwoTops_nil (r := r + 1) (by omega)] at h1; omega
    have hL' : ¬ Level (c (r + 1)) := hL1 _ le_rfl (by omega)
    by_cases hd : Departure (c r) (c (r + 1))
    swap
    · rw [h2 hd]
      rcases W.next V hL' ho hd with W' | A
      · exact ih hb' W' hL1 (by omega)
      · rw [sixGoalTwoTops_alone hχ hr hb' A hL1]; omega
    -- the end that goes inwards is `e`
    have hde : FiveLosses.DepartsAt o (c r) (c (r + 1)) := by
      obtain ⟨o', ho', hd'⟩ := sixGoalTops_departure.1 hd
      by_cases h : o' = o
      · exact h ▸ hd'
      have h : o' = -o := by rcases ho with rfl | rfl <;> rcases ho' with rfl | rfl <;> simp_all
      exfalso
      obtain ⟨f, hf, hlt⟩ := id hd'
      have := (V.leaves ho' hf hd').1 z
      have xf : o * c r f 0 < o * c r z 0 := by
        have := hf.le x; rw [h] at this; linarith [W.yx]
      exact absurd (W.low f (fun h => by rw [h] at xf; exact lt_irrefl _ xf) fun h => by rw [h] at xf; linarith [W.xe]) (not_lt.2 this)
    have ze : z ≠ e := fun h => by have := W.xe; rw [h] at this; exact lt_irrefl _ this
    obtain ⟨h, f, hf, fz, hz | H⟩ := sixGoalTwoTops_leave V ho W.he hde ze W.le.symm W.low
    · have := sixGoalTops_count n6.le hχ hr hb' (W.phase V ho hde hz) (by omega) hL1
      omega
    by_cases fix : ∀ h l, h ≠ e → l ≠ e → o * c r z 0 < o * c r l 0 → o * c r l 0 < o * c r h 0 → SixGoalSteepAt m o (c r e) (c r z) (c r h) →
        (c r z 1 - c r l 1) ^ 2 ≤ (o * c r l 0 - o * c r z 0) * (o * c r e 0 - o * c r l 0)
    · -- the state of `sixGoalTops_count`
      have B := W.base ho
      have P : SixGoalTurnsPhase m (c r) z 0 := by
        refine ⟨B, sixGoalTurns_both ho (Or.inr ⟨e, u, v, W.he, W.xe, W.le, W.low, B.hc, ⟨x, W.yx⟩, fun l hl => W.right hl, fix⟩) (Or.inl fun l hl => ?_)⟩
        exact W.low l (fun h => by rw [h] at hl; exact lt_irrefl _ hl) fun h => by rw [h] at hl; linarith [W.xe]
      have := sixGoalTops_count n6.le hχ hr hb P (by omega) hL
      omega
    rcases H.tops n6 V (sixGoalTwoTops_noPair hL') hde with A | lone | ⟨g, ge, gz, gh, sg, -⟩
    · rw [sixGoalTwoTops_alone hχ hr hb' A hL1] at h1; omega
    · obtain ⟨f1, f2, f3⟩ := H.free n6 V hde
      have := sixGoalHiddenOut_lone n6 hχ hr lone f1 (sixGoalTurns_both ho ⟨e, f3⟩ ⟨f, by linarith⟩) hL1
      omega
    · -- `g`, `h` and `e` are the three robots of the side, and `g`, `h` are on the circle
      refine absurd (fun h' l h1 h2 h3 h4 _ => ?_) fix
      have cg := H.circ ge sg
      have ch := H.circ H.G.he (H.seesHeir V.hp)
      have xg := (H.side ge gz sg).1
      have xh := (H.side H.G.he H.hz (H.seesHeir V.hp)).1
      have : l = g ∨ l = h := by
        rcases W.right xg with a1 | a1 | a1 <;> rcases W.right xh with a2 | a2 | a2 <;> rcases W.right h3 with a3 | a3 | a3
        all_goals first | exact absurd a1 ge | exact absurd a2 H.G.he | exact absurd a3 h2 | exact absurd (a1.trans a2.symm) gh | exact Or.inl (a3.trans a1.symm) | exact Or.inr (a3.trans a2.symm)
      rcases this with rfl | rfl
      · exact cg.le
      · exact ch.le

/-- **After a round in which `e` goes inwards and `z` sinks at most three more departures**, for six robots. -/
theorem SixGoalTwoTopsLeave.count (n6 : n = 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c d)) (H : SixGoalTwoTopsLeave m o (c d) (c (d + 1)) z e h f)
    (hd : FiveLosses.DepartsAt o (c d) (c (d + 1))) (hL : ∀ k, d ≤ k → k < T → ¬ Level (c k)) : (departures c (d + 1) T).card ≤ 3 := by
  by_cases last : T ≤ d + 1
  · rw [sixGoalTwoTops_nil last]; omega
  obtain ⟨s, V⟩ := sixGoalTops_round hχ hr hb hL le_rfl (by omega)
  have hb' := run_broad hχ hr hb (d + 1) (by omega)
  have hL1 : ∀ k, d + 1 ≤ k → k < T → ¬ Level (c k) := fun k a b => hL k (by omega) b
  have ho := H.ho
  obtain ⟨f1, f2, f3⟩ := H.free n6 V hd
  rcases H.tops n6 V (sixGoalTwoTops_noPair (hL1 _ le_rfl (by omega))) hd with A | lone | ⟨g, ge, gz, gh, sg, og, lg, low⟩
  · rw [sixGoalTwoTops_alone hχ hr hb' A hL1]; omega
  · have := sixGoalHiddenOut_lone n6 hχ hr lone f1 (sixGoalTurns_both ho ⟨e, f3⟩ ⟨f, by linarith⟩) hL1
    omega
  obtain ⟨fz, fe, xf⟩ := H.of_level V
  have xg0 := (H.side ge gz sg).1
  have xh0 := (H.side H.G.he H.hz (H.seesHeir V.hp)).1
  have xg := H.rightStay V xg0
  have xh := H.rightStay V xh0
  have fg : f ≠ g := fun h' => by rw [h'] at xf; linarith
  have fh : f ≠ h := fun h' => by rw [h'] at xf; linarith
  -- the sixth robot
  obtain ⟨y, hy⟩ : ∃ y, y ∉ ({z, g, e, h, f} : Finset (Fin n)) := by
    by_contra hno
    push Not at hno
    have h1 := Finset.card_le_card (fun y _ => hno y : (Finset.univ : Finset (Fin n)) ⊆ {z, g, e, h, f})
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have := h1.trans Finset.card_le_five
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  obtain ⟨y1, y2, y3, y4, y5⟩ := hy
  have six := sixGoalTwoTops_six n6 (a := z) (b := g) (c := e) (d := h) (e := f) (f := y) (by
    simp [gz.symm, H.G.ce, H.hz.symm, fz.symm, Ne.symm y1, ge, gh, fg.symm, Ne.symm y2, H.G.he.symm, fe.symm, Ne.symm y3, fh.symm, Ne.symm y4, Ne.symm y5])
  rcases lt_or_gt_of_ne (sixGoalTwoTops_col ho (f1 y y1)) with xy | xy
  · exact SixGoalTwoTopsWait.count n6 hχ hr hb' (u := e) (v := h) (x := f) (y := y) ⟨og, lg, low, xg, f3, xh, f2, xy, ge.symm, gh.symm, H.G.he.symm, six⟩ ho hL1
  · have B : SixGoalFourBase o (c (d + 1)) z f g := by
      refine ⟨og, xg, fun l => ?_, fun l l1 l2 => ?_, f2, low f fz fg, low⟩
      · by_cases l1 : l = z
        · rw [l1]
        by_cases l2 : l = g
        · rw [l2, lg]
        exact (low l l1 l2).le
      · rcases six l with a | a | a | a | a | a
        · exact absurd a l1
        · rw [a]; exact xg
        · rw [a]; exact f3
        · rw [a]; exact xh
        · exact absurd a l2
        · rw [a]; exact xy
    have := sixGoalHiddenOut_one n6 hχ hr ho B hL1
    omega

end Counts

section Drops

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o M : ℝ} {a b e f g h i j l u v w x y z z1 z2 X F : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {c : ℕ → Config n} {σ : RoundSchedule (Fin n)} {r t d k T N : ℕ}

/-- The top robot that is least far out in direction `o`. -/
theorem sixGoalTwoTops_first (hi : p i 1 = M) (o : ℝ) : ∃ z, p z 1 = M ∧ ∀ l, p l 1 = M → o * p z 0 ≤ o * p l 0 := by
  obtain ⟨z, hz, h⟩ := (Finset.univ.filter fun l => p l 1 = M).exists_min_image (fun l => o * p l 0) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  exact ⟨z, (Finset.mem_filter.1 hz).2, fun l hl => h l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩)⟩

/-- **The top level drops in a round in which the end `e` goes inwards only if besides `e` there is one top robot**, for six robots. -/
theorem sixGoalTwoTops_two (n6 : n = 6) (V : SixGoalTurnsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hd : FiveLosses.DepartsAt o p q) (drop : ∀ l, q l 1 < p e 1) :
    ∃ z, z ≠ e ∧ p z 1 = p e 1 ∧ ∀ l, l ≠ z → l ≠ e → p l 1 < p z 1 := by
  have hp := V.hp
  obtain ⟨e', he', hlt⟩ := hd
  obtain rfl := outer_unique he' he
  rw [V.eq] at hlt
  obtain ⟨c, h, G⟩ := fiveGoal_go V.ch hp V.hb V.hs V.hL ho he hlt
  refine ⟨c, G.ce, G.lc, fun l lc le => ?_⟩
  rw [G.lc]
  refine lt_of_le_of_ne (G.top l) fun hl => ?_
  have geo : FiveGoalGeo (-o) p e' c h := fiveGoal_geo (o := -o) (by rw [neg_neg]; exact G)
  obtain ⟨z, lz, first⟩ := sixGoalTwoTops_first hl o
  have strict : ∀ k, k ≠ e' → o * p k 0 < o * p e' 0 := fun k ke => fiveGoal_strict he G.top ke
  have beforeC : ∀ k, k ≠ e' → p k 1 = p e' 1 → o * p k 0 ≤ o * p c 0 := fun k ke hk =>
    not_lt.1 fun h' => fiveGoal_level_block ho h' (strict k ke) (hk.trans G.lc.symm) G.lc.symm (StageInside.sees_symm G.sc)
  have xl : o * p l 0 < o * p c 0 := lt_of_le_of_ne (beforeC l le hl) fun h' => lc (hp (P_ext (sixGoalTwoTops_eq ho h') (hl.trans G.lc.symm)))
  have xz : o * p z 0 < o * p c 0 := (first l hl).trans_lt xl
  have xh : o * p c 0 < o * p h 0 := by linarith [G.x1, G.x2, G.xc]
  have lh := geo.low
  have ze : z ≠ e' := fun h' => by rw [h'] at xz; linarith [G.xc]
  obtain ⟨f, hf⟩ := exists_outer hp z (fiveInside_neg ho)
  have fz : z ≠ f := fun h' => by rw [← h'] at hf; exact V.hL (fiveGoal_level ho he hf ze G.top lz)
  have xf : o * p f 0 ≤ o * p z 0 := by linarith [hf.le z]
  obtain ⟨n1, n2⟩ := fiveGoal_mid ho he hf ze fz
  have hσ : z ∈ τ := by by_contra h'; have := drop z; rw [V.round.idle z h', lz] at this; exact lt_irrefl _ this
  obtain ⟨a, b, K, hK⟩ := fiveGoal_high (fiveGoal_turn (col := col) V.ch hp V.hb V.hs n1 n2 hσ ho) fun i => by rw [lz]; exact G.top i
  rw [← V.eq] at hK
  -- `z` sinks since the right end of its view is a top robot
  have lb : p b 1 = p e' 1 := by
    rcases hK with ⟨h1, -⟩ | ⟨-, h1 | h1⟩
    · have := drop z; rw [h1, lz] at this; exact absurd this (lt_irrefl _)
    · exfalso
      rcases sixGoalTwoTops_hullLeft hp hf fz K with h2 | ⟨-, h2⟩
      · exact absurd (first a (h1.symm.trans lz)) (not_le.2 h2)
      · exact h2.ne h1.symm
    · exact h1.symm.trans lz
  have xb : o * p b 0 ≤ o * p c 0 := by
    by_contra h'
    exact fiveGoal_level_block ho xz (not_le.1 h') (G.lc.trans lz.symm) (lb.trans lz.symm) K.sb
  have no : ∀ k, o * p c 0 < o * p k 0 → p k 1 < p e' 1 → ¬ SeesOpaque p z k := fun k h1 h2 h3 => by
    rcases K.right k (fun h' => by rw [h', lz] at h2; exact lt_irrefl _ h2) h3 with h4 | ⟨h4, h5⟩
    · linarith
    · rw [lb] at h5; linarith
  obtain ⟨X, X1, X2, X3, X4, X5, w, w0, w1, -, e1⟩ := sixGoalSteep_hider hp (xz.trans xh) (no h xh lh)
  have lX : p X 1 < p e' 1 := by rw [e1, lz]; linarith [mul_pos w0 (sub_pos.2 lh)]
  have xX : o * p X 0 ≤ o * p c 0 := by
    by_contra h'; exact no X (not_le.1 h') lX X5
  have Xe : X ≠ e' := fun h' => by rw [h'] at lX; exact lt_irrefl _ lX
  obtain ⟨u, v, u1, u2, -, v0, v1, -, e2, u3, -, u5⟩ := fiveGoal_ray (o := -o) hp (by rw [neg_neg]; exact he) geo Xe lX
    (fiveGoal_hidden geo Xe lX (by linarith))
  have six := sixGoalTwoTops_six n6 (a := z) (b := c) (c := e') (d := h) (e := f) (f := X) (by
    have a1 : z ≠ c := fun h' => by rw [h'] at xz; exact lt_irrefl _ xz
    have a2 : z ≠ h := fun h' => by rw [← h', lz] at lh; exact lt_irrefl _ lh
    have a3 : c ≠ h := fun h' => by rw [← h', G.lc] at lh; exact lt_irrefl _ lh
    have a4 : c ≠ f := fun h' => by rw [← h'] at xf; linarith
    have a5 : c ≠ X := fun h' => by rw [← h', G.lc] at lX; exact lt_irrefl _ lX
    have a6 : e' ≠ f := fun h' => by rw [← h'] at xf; linarith [strict z ze]
    have a7 : h ≠ f := fun h' => by rw [← h'] at xf; linarith
    have a8 : f ≠ X := fun h' => by rw [h'] at xf; linarith
    simp [a1, ze, a2, fz, X1.symm, G.ce, a3, a4, a5, G.he.symm, a6, Xe.symm, a7, X2.symm, a8])
  have uh : u = h := by
    rcases six u with h' | h' | h' | h' | h' | h'
    · rw [h', lz] at u3; exact absurd u3 (lt_irrefl _)
    · rw [h', G.lc] at u3; exact absurd u3 (lt_irrefl _)
    · exact absurd h' u1
    · exact h'
    · rw [h'] at u5; linarith
    · exact absurd h' u2
  rw [uh] at e2
  rw [e1, lz] at e2
  have h0 := sub_pos.2 lh
  have h1 : (1 - v * w) * (p e' 1 - p h 1) = 0 := by linear_combination e2
  have h2 : v * w < 1 := by nlinarith
  exact absurd h1 (mul_pos (sub_pos.2 h2) h0).ne'

/-- Two robots behind one robot at the way `w` and the depth `D` from the end, on the same level or in the same column, are the same. -/
theorem sixGoalTwoTops_same {t t' w D x x' y y' : ℝ} (t0 : 0 < t) (x0 : 0 < x) (y0 : 0 < y) (h1 : w = t * x) (h2 : D = t * y) (h3 : w = t' * x') (h4 : D = t' * y') : y = y' ↔ x = x' := by
  constructor <;> intro h
  · rw [← h, h2] at h4
    rw [← mul_right_cancel₀ y0.ne' h4, h1] at h3
    exact mul_left_cancel₀ t0.ne' h3
  · rw [← h, h1] at h3
    rw [← mul_right_cancel₀ x0.ne' h3, h2] at h4
    exact mul_left_cancel₀ t0.ne' h4

/-- A robot behind the heir is steeper than one half. -/
theorem sixGoalTwoTops_steep {w a D t x y : ℝ} (w0 : 0 < w) (wa : w < a) (D0 : 0 < D) (hD : D ^ 2 = a * w) (t0 : 0 < t) (h1 : w = t * x) (h2 : D = t * y) : x < y := by
  have h3 : w < D := by
    by_contra h'
    have := pow_le_pow_left₀ D0.le (not_lt.1 h') 2
    rw [hD] at this
    nlinarith [mul_pos w0 (sub_pos.2 wa)]
  rw [h1, h2] at h3
  exact lt_of_mul_lt_mul_left h3 t0.le

/-- The robot `X` on the segment from `z2` to `F` is not on the line through `e` and `F`. -/
theorem sixGoalTwoTops_line {t t' v w W D x y : ℝ} (t0 : 0 < t) (v1 : v < 1) (W0 : 0 < W) (y0 : 0 < y) (h1 : w = t * (W + v * x)) (h2 : D = t * (v * y)) (h3 : w = t' * (W + x)) (h4 : D = t' * y) : False := by
  have h5 : t * v = t' := mul_right_cancel₀ y0.ne' (by rw [← h4, h2]; ring)
  have h6 : t * ((1 - v) * W) = 0 := by rw [← h5, h1] at h3; linear_combination h3
  exact (mul_pos t0 (mul_pos (sub_pos.2 v1) W0)).ne' h6

/-- **A round in which two top robots between low ends sink**: `z1` and `z2` are the first and the last top robot, `F` is the end behind them; every robot further out than `z2` is hidden from `z1` by a lower robot `X` that is not further out than `z2`, and
`F` is hidden from `z2` by a lower robot `Y` that is further out than `z1`. -/
theorem sixGoalTwoTops_hiders (V : SixGoalTwoTopsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (topk : ∀ l, p l 1 ≤ M) (low : ∀ (o : ℝ) (e : Fin n), (o = 1 ∨ o = -1) → Outer o p e → p e 1 < M)
    (ij : i ≠ j) (hi : p i 1 = M) (hj : p j 1 = M) (far : ∀ u, p u 1 = M → o * p u 0 < o * p e 0) (drop : ∀ l, q l 1 < M) :
    ∃ z1 z2 F Y v, p z1 1 = M ∧ p z2 1 = M ∧ o * p z1 0 < o * p z2 0 ∧ Outer (-o) p F ∧
      (∀ e, o * p z2 0 < o * p e 0 → ∃ X, X ≠ z1 ∧ X ≠ e ∧ p X 1 < M ∧ o * p z1 0 < o * p X 0 ∧ o * p X 0 ≤ o * p z2 0) ∧
      Y ≠ z2 ∧ Y ≠ F ∧ p Y 1 < M ∧ o * p Y 0 < o * p z2 0 ∧ 0 < v ∧ v < 1 ∧ o * p Y 0 = o * p z2 0 + v * (o * p F 0 - o * p z2 0) ∧ p Y 1 = M + v * (p F 1 - M) := by
  have ho' := fiveInside_neg ho
  have hp := V.hp
  obtain ⟨z1, l1, first⟩ := sixGoalTwoTops_first hi o
  obtain ⟨z2, l2, last⟩ := sixGoalTwoTops_first hi (-o)
  have last : ∀ l, p l 1 = M → o * p l 0 ≤ o * p z2 0 := fun l hl => by linarith [last l hl]
  have x12 : o * p z1 0 < o * p z2 0 := by
    rcases lt_or_ge (o * p z1 0) (o * p z2 0) with h' | h'
    · exact h'
    · refine absurd (hp (P_ext (sixGoalTwoTops_eq ho ?_) (hi.trans hj.symm))) ij
      linarith [first i hi, first j hj, last i hi, last j hj]
  have mid : ∀ u, p u 1 = M → ¬ Outer 1 p u ∧ ¬ Outer (-1) p u := fun u hu =>
    ⟨fun h' => (low 1 u (Or.inl rfl) h').ne hu, fun h' => (low (-1) u (Or.inr rfl) h').ne hu⟩
  have sunk : ∀ u, p u 1 = M → ∃ a b, FiveGoalHull o p u a b ∧ (p a 1 = M ∨ p b 1 = M) := fun u hu => by
    have hσ : u ∈ τ := by by_contra h'; have := drop u; rw [V.round.idle u h', hu] at this; exact lt_irrefl _ this
    obtain ⟨a, b, K, hK⟩ := fiveGoal_high (fiveGoal_turn (col := col) V.ch hp V.hb V.hs (mid u hu).1 (mid u hu).2 hσ ho) fun l => by rw [hu]; exact topk l
    rw [← V.eq] at hK
    refine ⟨a, b, K, ?_⟩
    rcases hK with ⟨h', -⟩ | ⟨-, h' | h'⟩
    · have := drop u; rw [h', hu] at this; exact absurd this (lt_irrefl _)
    · exact Or.inl (h'.symm.trans hu)
    · exact Or.inr (h'.symm.trans hu)
  obtain ⟨F, hF⟩ := exists_outer hp z1 ho'
  have lF := low (-o) F ho' hF
  have xF : o * p F 0 ≤ o * p z1 0 := by linarith [hF.le z1]
  have zF1 : z1 ≠ F := fun h' => by rw [← h', l1] at lF; exact lt_irrefl _ lF
  obtain ⟨a1, b1, K1, hK1⟩ := sunk z1 l1
  have lb1 : p b1 1 = M := by
    rcases hK1 with h' | h'
    · exfalso
      rcases sixGoalTwoTops_hullLeft hp hF zF1 K1 with h2 | ⟨-, h2⟩
      · exact absurd (first a1 h') (not_le.2 h2)
      · rw [h', l1] at h2; exact lt_irrefl _ h2
    · exact h'
  have view1 : ∀ l, SeesOpaque p z1 l → p l 1 < M → o * p l 0 ≤ o * p z2 0 := fun l h1 h2 => by
    rcases K1.right l (fun h' => by rw [h', l1] at h2; exact lt_irrefl _ h2) h1 with h3 | ⟨h3, h4⟩
    · linarith [last b1 lb1]
    · rw [lb1] at h4; linarith
  obtain ⟨a2, b2, K2, hK2⟩ := sunk z2 l2
  have la2 : p a2 1 = M := by
    rcases hK2 with h' | h'
    · exact h'
    · exact absurd (last b2 h') (not_le.2 (sixGoalTwoTops_hullRight hp (far z2 l2) K2))
  have view2 : ∀ l, SeesOpaque p z2 l → p l 1 < M → o * p z1 0 < o * p l 0 := fun l h1 h2 => by
    rcases K2.left l (fun h' => by rw [h', l2] at h2; exact lt_irrefl _ h2) h1 with h3 | ⟨h3, h4⟩
    · linarith [first a2 la2]
    · rw [la2] at h4; linarith
  obtain ⟨Y, Y1, Y2, Y3, Y4, Y5, v, v0, v1, f0, f1⟩ := sixGoalSteep_hider (o := -o) (j := z2) (l := F) hp (by linarith) fun h' => absurd (view2 F h' lF) (not_lt.2 xF)
  rw [l2] at f1
  refine ⟨z1, z2, F, Y, v, l1, l2, x12, hF, fun e xe => ?_, Y1, Y2, by rw [f1]; linarith [mul_pos v0 (sub_pos.2 lF)], by linarith, v0, v1, by rw [f0]; ring, f1⟩
  have le : p e 1 < M := lt_of_le_of_ne (topk e) fun h' => absurd (last e h') (not_le.2 xe)
  obtain ⟨X, X1, X2, X3, -, X5, w, w0, w1, -, e1⟩ := sixGoalSteep_hider hp (x12.trans xe) fun h' => absurd (view1 e h' le) (not_le.2 xe)
  have lX : p X 1 < M := by rw [e1, l1]; linarith [mul_pos w0 (sub_pos.2 le)]
  exact ⟨X, X1, X2, lX, X3, view1 X X5 lX⟩

/-- **One round of the window**: `z1` and `z2` are top robots, `X` is between them, `F` is the end behind them, and `e` and `h` are further out.  If `F` is lower than the top level after the round, then `F` rests, and `X` rests or sinks from the top level. -/
theorem sixGoalTwoTops_hold (V : SixGoalTwoTopsRound χ col τ s p q) (ho : o = 1 ∨ o = -1) (top : ∀ l, p l 1 ≤ M) (l1 : p z1 1 = M) (l2 : p z2 1 = M) (hout : Outer (-o) p F)
    (six : ∀ l, l = z1 ∨ l = z2 ∨ l = e ∨ l = h ∨ l = X ∨ l = F) (xet : o * p z2 0 < o * p e 0) (xht : o * p z2 0 < o * p h 0) (xX1 : o * p z1 0 ≤ o * p X 0) (xX2 : o * p X 0 ≤ o * p z2 0)
    (z1X : z1 ≠ X) (z2X : z2 ≠ X) (zF1 : z1 ≠ F) (XF : X ≠ F) (lFt' : p F 1 < M) (lq : q F 1 < M)
    (sepX : p X 1 < M → ¬ (o * p X 0 = o * p z1 0 ∧ o * p F 0 = o * p z1 0) ∧ p X 1 ≠ p F 1) :
    q F = p F ∧ (q X = p X ∨ (p X 1 = M ∧ o * p z1 0 < o * q X 0 ∧ q X 1 < M ∧ 2 * (M - q X 1) < o * p z2 0 - o * q X 0)) := by
  have ho' := fiveInside_neg ho
  have xFt' : o * p F 0 ≤ o * p z1 0 := by linarith [hout.le z1]
  have seesF : SeesOpaque p F z1 := by
    by_contra hno
    obtain ⟨i, i1, i2, ⟨w, w0, w1, g0, g1⟩, -⟩ := StageInside.nearest V.hp hno
    have g0' : o * p i 0 = o * p F 0 + w * (o * p z1 0 - o * p F 0) := by rw [g0]; ring
    rw [l1] at g1
    have xi : o * p i 0 ≤ o * p z1 0 := by rw [g0']; nlinarith [mul_nonneg (sub_nonneg.2 w1.le) (sub_nonneg.2 xFt')]
    have li : p i 1 < M := by rw [g1]; nlinarith [mul_pos (sub_pos.2 w1) (sub_pos.2 lFt')]
    rcases six i with h' | h' | h' | h' | h' | h'
    · exact i2 h'
    · rw [h', l2] at li; exact lt_irrefl _ li
    · rw [h'] at xi; linarith
    · rw [h'] at xi; linarith
    · rw [h'] at xi g0' li
      have h3 : o * p X 0 = o * p z1 0 := le_antisymm xi xX1
      have h4 : (1 - w) * (o * p z1 0 - o * p F 0) = 0 := by linear_combination g0' - h3
      rcases mul_eq_zero.1 h4 with h5 | h5
      · linarith
      · exact (sepX li).1 ⟨h3, by linarith⟩
    · exact i1 h'
  have hFi : F ∉ τ := fun hσ => by
    have := (fiveGoal_far (χ := χ) (col := col) (τ := τ) V.hp V.hb V.hs ho' hout hσ ⟨z1, by rw [l1]; exact lFt'⟩ (Or.inr seesF)).1
    rw [← V.eq, l1] at this
    exact absurd lq (not_lt.2 this)
  refine ⟨V.round.idle F hFi, ?_⟩
  obtain ⟨E, hE⟩ := exists_outer V.hp X ho
  have XE : X ≠ E := fun h' => by have := hE.le e; rw [← h'] at this; linarith
  obtain ⟨n1, n2⟩ := fiveGoal_mid ho hE hout XE XF
  by_cases hσ : X ∈ τ
  swap
  · exact Or.inl (V.round.idle X hσ)
  have hT := fiveGoal_turn (col := col) V.ch V.hp V.hb V.hs n1 n2 hσ ho
  rw [← V.eq] at hT
  rcases (top X).lt_or_eq with lx | lx
  swap
  · -- `X` is a top robot
    obtain ⟨a, b, -, ⟨h', -⟩ | ⟨h', -⟩⟩ := fiveGoal_high hT fun l => by rw [lx]; exact top l
    · exact Or.inl h'
    have y1 : o * p z1 0 < o * p X 0 := by
      refine lt_of_le_of_ne xX1 fun h' => z1X (V.hp (P_ext (sixGoalTwoTops_eq ho ?_) ?_))
      · exact h'
      · rw [l1, lx]
    have y2 : o * p X 0 < o * p z2 0 := by
      refine lt_of_le_of_ne xX2 fun h' => z2X (V.hp (P_ext (sixGoalTwoTops_eq ho ?_) ?_))
      · exact h'.symm
      · rw [l2, lx]
    have s1 := sixGoalSteep_sunk ho h' y2
    have s2 := sixGoalSteep_sunk ho' h' (k := z1) (by linarith)
    have s3 := h'.1
    rw [lx] at s3
    rw [lx] at s1
    exact Or.inr ⟨lx, by linarith [s2.1], s3, by linarith [s1.1, s1.2.2]⟩
  -- a low `X` rests
  have h' : q X = p X := by
    have seesZ : SeesOpaque p X z1 := by
      by_contra hno
      obtain ⟨i, i1, i2, ⟨w, w0, w1, g0, g1⟩, -⟩ := StageInside.nearest V.hp hno
      have g0' : o * p i 0 = o * p X 0 + w * (o * p z1 0 - o * p X 0) := by rw [g0]; ring
      rw [l1] at g1
      have xi : o * p i 0 ≤ o * p X 0 := by rw [g0']; nlinarith [mul_nonneg w0.le (sub_nonneg.2 xX1)]
      have li : p i 1 < M := by rw [g1]; nlinarith [mul_pos (sub_pos.2 w1) (sub_pos.2 lx)]
      rcases six i with h' | h' | h' | h' | h' | h'
      · exact i2 h'
      · rw [h', l2] at li; exact lt_irrefl _ li
      · rw [h'] at xi; linarith
      · rw [h'] at xi; linarith
      · exact i1 h'
      · rw [h'] at g0'
        have h4 : (1 - w) * (o * p X 0 - o * p z1 0) = o * p F 0 - o * p z1 0 := by linear_combination -g0'
        have h5 := mul_nonneg (sub_nonneg.2 w1.le) (sub_nonneg.2 xX1)
        have h6 : o * p F 0 = o * p z1 0 := by linarith
        rw [h6, sub_self] at h4
        rcases mul_eq_zero.1 h4 with h7 | h7
        · linarith
        · exact (sepX lx).1 ⟨by linarith, h6⟩
    have seesF' : SeesOpaque p X F := by
      by_contra hno
      obtain ⟨i, i1, i2, ⟨w, w0, w1, g0, g1⟩, -⟩ := StageInside.nearest V.hp hno
      have g0' : o * p i 0 = o * p X 0 + w * (o * p F 0 - o * p X 0) := by rw [g0]; ring
      have xi : o * p i 0 ≤ o * p X 0 := by rw [g0']; nlinarith [mul_nonneg w0.le (show 0 ≤ o * p X 0 - o * p F 0 by linarith)]
      have li : p i 1 < M := by rw [g1]; nlinarith [mul_pos (sub_pos.2 w1) (sub_pos.2 lx), mul_pos w0 (sub_pos.2 lFt')]
      rcases six i with h' | h' | h' | h' | h' | h'
      · rw [h', l1] at li; exact lt_irrefl _ li
      · rw [h', l2] at li; exact lt_irrefl _ li
      · rw [h'] at xi; linarith
      · rw [h'] at xi; linarith
      · exact i1 h'
      · exact i2 h'
    obtain ⟨a, b, K, hK⟩ := hT
    have aF : a = F := fiveGoal_hull_outer (fiveGoal_hull_swap K) hout XF.symm seesF'
    rw [aF] at hK
    have lz1 : p z1 1 = M := l1
    rcases hK with ⟨-, h3, -⟩ | ⟨-, -, h3⟩ | ⟨h3, -⟩ | ⟨h3, -, -, h4⟩
    · exact absurd h3 (sepX lx).2
    · exact absurd (h3 z1 z1X seesZ) (by rw [lz1]; exact not_le.2 lx)
    · exact h3
    · exfalso
      rcases h4 z1 z1X seesZ with h5 | h5 | h5
      · exact zF1 h5
      · rw [← h5, lz1] at h3; exact lFt'.ne h3
      · rw [lz1] at h5; linarith
  exact Or.inl h'

/-- **After a departure the top level does not drop by two sinking top robots between low ends**, for six robots: in the window from `d` to `k` the top level is `M`, an end goes inwards in round `d`, no end is on level `M` in round `k`, and there are two
top robots.  Then somebody is on level `M` after round `k`. -/
theorem sixGoalTwoTops_noSink (n6 : n = 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c d)) (dk : d < k) (S : SixGoalFewRoundsSame c M d k) (hN : ∀ j, d ≤ j → j ≤ k → ∀ o e f, ¬ Pair o (c j) e f)
    (dep : Departure (c d) (c (d + 1))) (low : ∀ (o : ℝ) (e : Fin n), (o = 1 ∨ o = -1) → Outer o (c k) e → c k e 1 < M) (ij : i ≠ j) (hi : c k i 1 = M) (hj : c k j 1 = M)
    (drop : ∀ l, c (k + 1) l 1 < M) : False := by
  have hB := run_broad hχ hr hb
  obtain ⟨o, e, ho, he, hlt⟩ := dep
  have ho' := fiveInside_neg ho
  have hp := fun t => hr.inj t
  obtain ⟨sd, Vd⟩ := sixGoalTwoTops_round hχ hr hb (k := d) le_rfl (hN d le_rfl dk.le)
  obtain ⟨sk, Vk⟩ := sixGoalTwoTops_round hχ hr hb (k := k) dk.le (hN k dk.le le_rfl)
  have topk : ∀ l, c k l 1 ≤ M := (S k dk.le le_rfl).1
  have mid : ∀ u, c k u 1 = M → ¬ Outer 1 (c k) u ∧ ¬ Outer (-1) (c k) u := fun u hu =>
    ⟨fun h' => (low 1 u (Or.inl rfl) h').ne hu, fun h' => (low (-1) u (Or.inr rfl) h').ne hu⟩
  have rest : ∀ u, c k u 1 = M → ∀ t, d ≤ t → t ≤ k → c t u = c k u := fun u hu =>
    sixGoalTwoTops_rests hχ hr hb S (fun t h1 h2 => hN t h1 h2.le) hu (mid u hu).1 (mid u hu).2
  have top : ∀ u, c k u 1 = M → ∀ t, d ≤ t → t ≤ k → ∀ l, c t l 1 ≤ c t u 1 := fun u hu t h1 h2 l => by rw [rest u hu t h1 h2, hu]; exact (S t h1 h2).1 l
  -- who is on a side of `z1` or `z2` stays there
  have right : ∀ u, c k u 1 = M → ∀ l t, d ≤ t → t ≤ k → o * c k u 0 < o * c t l 0 → ∀ t', t ≤ t' → t' ≤ k → o * c k u 0 < o * c t' l 0 := fun u hu l t h1 h2 h3 t' h4 h5 => by
    have := sixGoal_sides hχ hr (hB t h1) h4 (fun j a b => by rw [rest u hu j (by omega) (by omega), rest u hu t h1 h2])
      (fun j a b l' => by rw [rest u hu t h1 h2, hu]; exact (S j (by omega) (by omega)).1 l') ho (j := l) (by rw [rest u hu t h1 h2]; exact h3)
    rwa [rest u hu t h1 h2] at this
  have left : ∀ u, c k u 1 = M → ∀ l t, d ≤ t → t ≤ k → o * c t l 0 < o * c k u 0 → ∀ t', t ≤ t' → t' ≤ k → o * c t' l 0 < o * c k u 0 := fun u hu l t h1 h2 h3 t' h4 h5 => by
    have := sixGoal_sides hχ hr (hB t h1) h4 (fun j a b => by rw [rest u hu j (by omega) (by omega), rest u hu t h1 h2])
      (fun j a b l' => by rw [rest u hu t h1 h2, hu]; exact (S j (by omega) (by omega)).1 l') ho' (j := l) (by rw [rest u hu t h1 h2]; linarith)
    rw [rest u hu t h1 h2] at this; linarith
  -- round `d`
  obtain ⟨c0, h, G⟩ := Vd.go ho he hlt
  have geo : FiveGoalGeo (-o) (c d) e c0 h := fiveGoal_geo (o := -o) (by rw [neg_neg]; exact G)
  have far : ∀ u, c k u 1 = M → o * c k u 0 < o * c k e 0 := fun u hu => by
    have ue : u ≠ e := fun h' => by
      rw [← h', rest u hu d le_rfl dk.le, rest u hu (d + 1) (by omega) (by omega)] at hlt; exact lt_irrefl _ hlt
    have := fiveGoal_strict he G.top ue
    rw [rest u hu d le_rfl dk.le] at this
    exact right u hu e d le_rfl dk.le this k dk.le le_rfl
  obtain ⟨z1, z2, F, Y, v, l1, l2, x12, hF, hide, Y1, Y2, lY, Y3, v0, v1, f0', f1⟩ := sixGoalTwoTops_hiders Vk ho topk low ij hi hj far drop
  have r1 := rest z1 l1
  have r2 := rest z2 l2
  have rd1 := r1 d le_rfl dk.le
  have rd2 := r2 d le_rfl dk.le
  have leM : c d e 1 = M := le_antisymm ((S d le_rfl dk.le).1 e) (by rw [← l2, ← rd2]; exact G.top z2)
  have lh : c d h 1 < M := by rw [← leM]; exact geo.low
  have z2e : z2 ≠ e := fun h' => by
    rw [← h', rd2, r2 (d + 1) (by omega) (by omega)] at hlt; exact lt_irrefl _ hlt
  have xe : o * c k z2 0 < o * c d e 0 := by have := fiveGoal_strict he G.top z2e; rwa [rd2] at this
  have xc : o * c k z2 0 ≤ o * c d c0 0 := by
    by_contra h'
    refine fiveGoal_level_block (p := c d) ho (i := c0) (l := z2) (j := e) (by rw [rd2]; exact not_le.1 h') (by rw [rd2]; exact xe) ?_ G.lc.symm (StageInside.sees_symm G.sc)
    rw [rd2, l2, G.lc, leM]
  have xh : o * c d c0 0 < o * c d h 0 := by linarith [G.x1, G.x2, G.xc]
  have xek := right z2 l2 e d le_rfl dk.le xe k dk.le le_rfl
  have xh0 : o * c k z2 0 < o * c d h 0 := by linarith
  have xhk := right z2 l2 h d le_rfl dk.le xh0 k dk.le le_rfl
  have lF := low (-o) F ho' hF
  have xF : o * c k F 0 ≤ o * c k z1 0 := by linarith [hF.le z1]
  have zF1 : z1 ≠ F := fun h' => by rw [← h', l1] at lF; exact lt_irrefl _ lF
  have zF2 : z2 ≠ F := fun h' => by rw [← h', l2] at lF; exact lt_irrefl _ lF
  obtain ⟨X, X1, X2, lX, X3, xX⟩ := hide e xek
  -- these are all six robots
  have z1X : z1 ≠ X := X1.symm
  have z2X : z2 ≠ X := fun h' => by rw [← h', l2] at lX; exact lt_irrefl _ lX
  have z12 : z1 ≠ z2 := fun h' => by rw [h'] at x12; exact lt_irrefl _ x12
  have z1e : z1 ≠ e := fun h' => by rw [← h'] at xek; linarith
  have z1h : z1 ≠ h := fun h' => by rw [← h'] at xhk; linarith
  have z2h : z2 ≠ h := fun h' => by rw [← h'] at xhk; exact lt_irrefl _ xhk
  have eF : e ≠ F := fun h' => by rw [← h'] at xF; linarith
  have hF' : h ≠ F := fun h' => by rw [← h'] at xF; linarith
  have hX : h ≠ X := fun h' => by rw [← h'] at xX; linarith
  have XF : X ≠ F := fun h' => by rw [h'] at X3; linarith
  have c02 : c0 = z2 := by
    by_contra hne
    have x0 : o * c k z2 0 < o * c d c0 0 := by
      refine lt_of_le_of_ne xc fun h' => hne (hp d (P_ext (sixGoalTwoTops_eq ho ?_) ?_))
      · rw [rd2]; exact h'.symm
      · rw [G.lc, leM, rd2, l2]
    have xck := right z2 l2 c0 d le_rfl dk.le x0 k dk.le le_rfl
    have b1 : z1 ≠ c0 := fun h' => by rw [← h'] at xck; linarith
    have b3 : c0 ≠ h := fun h' => by rw [h'] at xh; exact lt_irrefl _ xh
    have b4 : c0 ≠ F := fun h' => by rw [h'] at xck; linarith
    have b5 : c0 ≠ X := fun h' => by rw [h'] at xck; linarith
    exact sixGoalTwoTops_seven n6 (l := [z1, z2, c0, e, h, X, F]) (by simp [z12, b1, z1e, z1h, z1X, zF1, Ne.symm hne, z2e, z2h, z2X, zF2, G.ce, b3, b5, b4, G.he.symm, X2.symm, eF, hX, hF', XF]) rfl
  have six := sixGoalTwoTops_six n6 (a := z1) (b := z2) (c := e) (d := h) (e := X) (f := F) (by simp [z12, z1e, z1h, z1X, zF1, z2e, z2h, z2X, zF2, G.he.symm, X2.symm, eF, hX, hF', XF])
  have YX : Y = X := by
    rcases six Y with h' | h' | h' | h' | h' | h'
    · rw [h', l1] at lY; exact absurd lY (lt_irrefl _)
    · exact absurd h' Y1
    · rw [h'] at Y3; linarith
    · rw [h'] at Y3; linarith
    · exact h'
    · exact absurd h' Y2
  rw [YX] at f0' f1
  rw [c02] at G geo xh
  have Gc := G.lc
  -- only `F` is ever behind `z1`
  have back : ∀ l t, d ≤ t → t ≤ k → o * c t l 0 < o * c k z1 0 → l = F := fun l t h1 h2 h3 => by
    have h4 := left z1 l1 l t h1 h2 h3 k h2 le_rfl
    rcases six l with h' | h' | h' | h' | h' | h'
    · rw [h'] at h4; exact absurd h4 (lt_irrefl _)
    · rw [h'] at h4; linarith
    · rw [h'] at h4; linarith
    · rw [h'] at h4; linarith
    · rw [h'] at h4; linarith
    · exact h'
  have noDep : ∀ t, d ≤ t → t < k → ¬ FiveLosses.DepartsAt (-o) (c t) (c (t + 1)) := fun t h1 h2 ⟨f, hf, hlf⟩ => by
    obtain ⟨st, Vt⟩ := sixGoalTwoTops_round hχ hr hb (k := t) h1 (hN t h1 (by omega))
    have h3 : z1 ≠ f := fun h' => by
      rw [← h', r1 t h1 h2.le, r1 (t + 1) (by omega) h2] at hlf; exact lt_irrefl _ hlf
    obtain ⟨-, -, h4, g, h5, h6, -⟩ := Vt.past ho' (top z1 l1 t h1 h2.le) h3 hf hlf
    rw [r1 t h1 h2.le] at h4 h6
    exact h5 ((back g t h1 h2.le (by linarith)).trans (back f t h1 h2.le (by linarith)).symm)
  obtain ⟨f, hf⟩ := exists_outer (hp d) z1 ho'
  have stays : ∀ t, d ≤ t → t ≤ k → Outer (-o) (c t) f := fun t h1 => by
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => hf
    | succ t h1 ih =>
      intro h2
      obtain ⟨st, Vt⟩ := sixGoalTwoTops_round hχ hr hb (k := t) h1 (hN t h1 (by omega))
      exact (sixGoal_outer Vt.round Vt.hb ho' (ih (by omega)) (noDep t h1 (by omega))).1
  have fF : f = F := outer_unique (stays k dk.le le_rfl) hF
  rw [fF] at stays
  have xFt : ∀ t, d ≤ t → t ≤ k → o * c t F 0 ≤ o * c k z1 0 := fun t h1 h2 => by have := (stays t h1 h2).le z1; rw [r1 t h1 h2] at this; linarith
  -- `F` never comes to the level `M`
  have lFt : ∀ N t, t + N = k → d ≤ t → c t F 1 < M := by
    intro N
    induction N with
    | zero => intro t h1 _; obtain rfl : t = k := by omega
              exact lF
    | succ N ih =>
      intro t h1 h2
      have h3 := ih (t + 1) (by omega) (by omega)
      refine lt_of_le_of_ne ((S t h2 (by omega)).1 F) fun h4 => ?_
      obtain ⟨st, Vt⟩ := sixGoalTwoTops_round hχ hr hb (k := t) h2 (hN t h2 (by omega))
      rcases Vt.round.top (-o) F ho' Vt.hb (stays t h2 (by omega)) (fun ⟨j, hj⟩ => absurd ((S t h2 (by omega)).1 j) (by rw [← h4]; exact not_le.2 hj)) with h5 | ⟨-, h5⟩ | ⟨h5, -⟩
      · rw [h5, h4] at h3; exact lt_irrefl _ h3
      · rw [h5, h4] at h3; exact lt_irrefl _ h3
      · exact noDep t h2 (by omega) ⟨F, stays t h2 (by omega), h5⟩
  have lFt : ∀ t, d ≤ t → t ≤ k → c t F 1 < M := fun t h1 h2 => lFt (k - t) t (by omega) h1
  have xXt : ∀ t, d ≤ t → t ≤ k → o * c k z1 0 ≤ o * c t X 0 ∧ o * c t X 0 ≤ o * c k z2 0 := fun t h1 h2 => by
    constructor
    · by_contra h'; exact XF (back X t h1 h2 (not_le.1 h'))
    · by_contra h'; exact absurd (right z2 l2 X t h1 h2 (not_le.1 h') k h2 le_rfl) (not_lt.2 xX)
  -- in round `d` the robots `F` and `X` are behind `h`, seen from `e`
  have ray : ∀ l, l = X ∨ l = F → c d l 1 < M → ∃ t : ℝ, 0 < t ∧ o * c d e 0 - o * c d h 0 = t * (o * c d e 0 - o * c d l 0) ∧ M - c d h 1 = t * (M - c d l 1) := fun l hl ll => by
    have xl : o * c d l 0 ≤ o * c d z2 0 := by
      rw [rd2]
      rcases hl with h' | h'
      · rw [h']; exact (xXt d le_rfl dk.le).2
      · rw [h']; linarith [xFt d le_rfl dk.le]
    have lne : l ≠ e := fun h' => by rw [h', leM] at ll; exact lt_irrefl _ ll
    obtain ⟨u, t, u1, u2, -, t0, -, e2, e3, u3, -, u5⟩ := fiveGoal_ray (o := -o) (hp d) (by rw [neg_neg]; exact he) geo lne (by rw [leM]; exact ll) (fiveGoal_hidden geo lne (by rw [leM]; exact ll) (by linarith))
    rw [leM] at e3 u3
    have uh : u = h := by
      rcases six u with h' | h' | h' | h' | h' | h'
      · rw [h', rd1, l1] at u3; exact absurd u3 (lt_irrefl _)
      · rw [h', rd2, l2] at u3; exact absurd u3 (lt_irrefl _)
      · exact absurd h' u1
      · exact h'
      · rw [h', rd2] at u5; linarith [(xXt d le_rfl dk.le).2]
      · rw [h', rd2] at u5; linarith [xFt d le_rfl dk.le]
    rw [uh] at e2 e3
    exact ⟨t, t0, by linarith, e3⟩
  obtain ⟨tf, tf0, ef0, ef1⟩ := ray F (Or.inr rfl) (lFt d le_rfl dk.le)
  -- `F` is steep
  have steep : o * c k z2 0 - o * c d F 0 < M - c d F 1 := by
    have h1 := geo.h2
    have h2 := geo.h3
    rw [leM, rd2] at h2
    rw [rd2] at h1
    have h3 := fiveGoal_strict he G.top G.he
    have := sixGoalTwoTops_steep (a := o * c d h 0 - o * c k z2 0) (by linarith) (by linarith) (sub_pos.2 lh) (by rw [h2]; ring) tf0 ef0 ef1
    linarith
  have apart : ∀ t : ℝ, 0 < t → c d X 1 < M → o * c d e 0 - o * c d h 0 = t * (o * c d e 0 - o * c d X 0) → M - c d h 1 = t * (M - c d X 1) →
      c d X 1 ≠ c d F 1 ∧ o * c d X 0 ≠ o * c d F 0 := fun t t0 lx g0 g1 => by
    have k0 := sixGoalTwoTops_same t0 (by linarith [(xXt d le_rfl dk.le).2]) (sub_pos.2 lx) g0 g1 ef0 ef1
    have k1 : c d X 1 = c d F 1 ↔ o * c d X 0 = o * c d F 0 := ⟨fun h' => by linarith [k0.1 (by rw [h'])], fun h' => by linarith [k0.2 (by rw [h'])]⟩
    have k2 : ¬ (c d X 1 = c d F 1 ∧ o * c d X 0 = o * c d F 0) := fun h' => XF (hp d (P_ext (sixGoalTwoTops_eq ho h'.2) h'.1))
    exact ⟨fun h' => k2 ⟨h', k1.1 h'⟩, fun h' => k2 ⟨k1.2 h', h'⟩⟩
  -- what `F` and `X` do in the window
  have inv : ∀ t, d ≤ t → t ≤ k → c t F = c d F ∧ ((c t X = c d X ∧ c d X 1 < M) ∨ c t X 1 = M ∨
      (o * c k z1 0 < o * c t X 0 ∧ c t X 1 < M ∧ 2 * (M - c t X 1) < o * c k z2 0 - o * c t X 0)) := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base =>
      intro _
      refine ⟨rfl, ?_⟩
      rcases ((S d le_rfl dk.le).1 X).lt_or_eq with h' | h'
      · exact Or.inl ⟨rfl, h'⟩
      · exact Or.inr (Or.inl h')
    | succ t h1 ih =>
      intro h2
      obtain ⟨eF', hX'⟩ := ih (by omega)
      have tk : t ≤ k := by omega
      obtain ⟨st, Vt⟩ := sixGoalTwoTops_round hχ hr hb (k := t) h1 (hN t h1 (by omega))
      have hout := stays t h1 tk
      have r1t := r1 t h1 tk
      have r2t := r2 t h1 tk
      have xet := right z2 l2 e d le_rfl dk.le xe t h1 tk
      have xht := right z2 l2 h d le_rfl dk.le xh0 t h1 tk
      obtain ⟨xX1, xX2⟩ := xXt t h1 tk
      have xFt' := xFt t h1 tk
      have lFt' := lFt t h1 tk
      -- a low `X` is not in the column of `z1` together with `F`, and not on the level of `F`
      have sepX : c t X 1 < M → ¬ (o * c t X 0 = o * c k z1 0 ∧ o * c t F 0 = o * c k z1 0) ∧ c t X 1 ≠ c t F 1 := fun lx => by
        rcases hX' with ⟨g1, g2⟩ | g1 | ⟨g1, g2, g3⟩
        · obtain ⟨t', t0, g3, g4⟩ := ray X (Or.inl rfl) g2
          obtain ⟨g5, g6⟩ := apart t' t0 g2 g3 g4
          rw [g1, eF']
          exact ⟨fun h' => g6 (h'.1.trans h'.2.symm), g5⟩
        · exact absurd g1 lx.ne
        · refine ⟨fun h' => g1.ne' h'.1, fun h' => ?_⟩
          rw [h', eF'] at g3
          rw [eF'] at xFt'
          linarith
      obtain ⟨g1, g2⟩ := sixGoalTwoTops_hold Vt ho (S t h1 tk).1 (by rw [r1t, l1]) (by rw [r2t, l2]) hout six (by rw [r2t]; exact xet) (by rw [r2t]; exact xht) (by rw [r1t]; exact xX1) (by rw [r2t]; exact xX2) z1X z2X zF1 XF
        lFt' (lFt (t + 1) (by omega) h2) (by rw [r1t]; exact sepX)
      refine ⟨g1.trans eF', ?_⟩
      rcases g2 with g2 | ⟨-, g2⟩
      · rw [g2]; exact hX'
      · rw [r1t, r2t] at g2; exact Or.inr (Or.inr g2)
  obtain ⟨eF', hX'⟩ := inv k dk.le le_rfl
  rw [eF'] at f0' f1
  rcases hX' with ⟨g1, g2⟩ | g1 | ⟨-, -, g3⟩
  · obtain ⟨t', t0, g3, g4⟩ := ray X (Or.inl rfl) g2
    rw [← g1] at g3 g4
    refine sixGoalTwoTops_line (W := o * c d e 0 - o * c k z2 0) (x := o * c k z2 0 - o * c d F 0) (y := M - c d F 1) t0 v1 (sub_pos.2 xe) (sub_pos.2 (lFt d le_rfl dk.le)) (g3.trans ?_) (g4.trans ?_) (ef0.trans ?_) ef1
    · rw [f0']; ring
    · rw [f1]; ring
    · ring
  · exact lX.ne g1
  · rw [f0', f1] at g3
    linarith [mul_pos v0 (sub_pos.2 steep), mul_pos v0 (sub_pos.2 (lFt d le_rfl dk.le))]

end Drops

section Levels

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o M : ℝ} {e f i j l x y z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {c : ℕ → Config n} {σ : RoundSchedule (Fin n)} {t : ℕ → ℕ} {r b d k T N u K : ℕ}

/-- The top levels of the rounds from `r` to `T - 1` in which an end goes inwards. -/
def sixGoalTwoTopsLevels (c : ℕ → Config n) (r T : ℕ) : Finset ℝ := (departures c r T).image fun k => sixGoalFewRoundsTop (c k)

theorem sixGoalTwoTops_split (h : ∀ k ∈ departures c r T, sixGoalFewRoundsTop (c k) = M ∨ b ≤ k) (hK : (sixGoalTwoTopsLevels c b T).card ≤ K) : (sixGoalTwoTopsLevels c r T).card ≤ K + 1 := by
  have h1 : sixGoalTwoTopsLevels c r T ⊆ insert M (sixGoalTwoTopsLevels c b T) := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    rcases h k hk with h' | h'
    · exact Finset.mem_insert.2 (Or.inl h')
    · obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hk
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h', (Finset.mem_Ico.1 h2).2⟩, h3⟩))
  exact (Finset.card_le_card h1).trans ((Finset.card_insert_le _ _).trans (by omega))

theorem sixGoalTwoTops_none (h : T ≤ b) : (sixGoalTwoTopsLevels c b T).card = 0 := by
  unfold sixGoalTwoTopsLevels departures; rw [Finset.Ico_eq_empty (by omega)]; rfl

/-- **Six robots that are not all in one column: before level ends the ends go inwards at at most four top levels.** -/
theorem sixGoalTwoTops_broad (n6 : n = 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r)) (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k)) : (sixGoalTwoTopsLevels c r T).card ≤ 4 := by
  by_cases hD : ∃ d, r ≤ d ∧ d < T ∧ Departure (c d) (c (d + 1))
  swap
  · have : departures c r T = ∅ := Finset.filter_eq_empty_iff.2 fun k hk hd => hD ⟨k, (Finset.mem_Ico.1 hk).1, (Finset.mem_Ico.1 hk).2, hd⟩
    unfold sixGoalTwoTopsLevels; rw [this]; simp
  -- the first departure
  obtain ⟨rd, dT, hd⟩ := Nat.find_spec hD
  have hmin := fun k => Nat.find_min hD (m := k)
  set d := Nat.find hD with hd0
  have first : ∀ k ∈ departures c r T, d ≤ k := fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    by_contra h'
    exact hmin k (not_le.1 h') ⟨(Finset.mem_Ico.1 h1).1, (Finset.mem_Ico.1 h1).2, h2⟩
  have hB := run_broad hχ hr hb
  obtain ⟨o0, e0, -⟩ := id hd
  have anti : ∀ k k', d ≤ k → k ≤ k' → k' < T → sixGoalFewRoundsTop (c k') ≤ sixGoalFewRoundsTop (c k) := fun k k' h1 h2 h3 =>
    sixGoalFewRounds_anti hχ hr e0 (hB k (by omega)) h2 fun l h4 h5 => hL l (by omega) (by omega)
  by_cases hK : ∃ k, d ≤ k ∧ k + 1 < T ∧ sixGoalFewRoundsTop (c (k + 1)) < sixGoalFewRoundsTop (c d)
  swap
  · have : (sixGoalTwoTopsLevels c r T).card ≤ 0 + 1 := by
      refine sixGoalTwoTops_split (M := sixGoalFewRoundsTop (c d)) (b := T) (fun k hk => Or.inl ?_) (sixGoalTwoTops_none le_rfl).le
      have h1 := first k hk
      have h2 := (Finset.mem_Ico.1 (Finset.mem_filter.1 hk).1).2
      refine le_antisymm (anti d k le_rfl h1 h2) (not_lt.1 fun h' => ?_)
      rcases h1.lt_or_eq with h3 | h3
      · exact hK ⟨k - 1, by omega, by omega, by rw [show k - 1 + 1 = k by omega]; exact h'⟩
      · rw [← h3] at h'; exact lt_irrefl _ h'
    omega
  -- the first drop of the top level after it
  obtain ⟨dk, kT, hk⟩ := Nat.find_spec hK
  have kmin := fun j => Nat.find_min hK (m := j)
  set k := Nat.find hK with hk0
  set M := sixGoalFewRoundsTop (c d) with hM
  have same : ∀ j, d ≤ j → j ≤ k → sixGoalFewRoundsTop (c j) = M := fun j h1 h2 => by
    refine le_antisymm (anti d j le_rfl h1 (by omega)) (not_lt.1 fun h' => ?_)
    rcases h1.lt_or_eq with h3 | h3
    · exact kmin (j - 1) (by omega) ⟨by omega, by omega, by rw [show j - 1 + 1 = j by omega]; exact h'⟩
    · rw [← h3] at h'; exact lt_irrefl _ h'
  have S : SixGoalFewRoundsSame c M d k := fun j h1 h2 => by
    rw [← same j h1 h2]; exact ⟨sixGoalFewRounds_le _, sixGoalFewRounds_ex _ e0⟩
  refine sixGoalTwoTops_split (M := M) (b := k + 1) (K := 3) (fun j hj => ?_) (Finset.card_image_le.trans ?_)
  · by_cases h' : j ≤ k
    · exact Or.inl (same j (first j hj) h')
    · exact Or.inr (by omega)
  obtain ⟨s, V⟩ := sixGoalTops_round hχ hr hb hL (k := k) (by omega) (by omega)
  obtain ⟨z0, hz0⟩ := (S k dk le_rfl).2
  have topk := (S k dk le_rfl).1
  have drop : ∀ l, c (k + 1) l 1 < M := fun l => (sixGoalFewRounds_le _ l).trans_lt hk
  rcases sixGoalFewRounds_drop (col := col) (τ := σ k) (z := z0) hχ V.hp V.hb V.hs (fun l => by rw [hz0]; exact topk l) (fun l => by rw [← V.eq, hz0]; exact drop l) with ⟨o, e, ho, he, le, hlt⟩ | ⟨low, i, j, ij, li, lj, -, -⟩
  · rw [← V.eq] at hlt
    rw [hz0] at le
    have hde : FiveLosses.DepartsAt o (c k) (c (k + 1)) := ⟨e, he, hlt⟩
    obtain ⟨z, ze, lz, two⟩ := sixGoalTwoTops_two n6 V ho he hde fun l => by rw [le]; exact drop l
    obtain ⟨h, f, -, -, hz | H⟩ := sixGoalTwoTops_leave V ho he hde ze lz two
    · have := drop z; rw [hz, lz, le] at this; exact absurd this (lt_irrefl _)
    · exact H.count n6 hχ hr V.hb hde fun j h1 h2 => hL j (by omega) h2
  · exfalso
    rw [hz0] at low li lj
    rcases dk.lt_or_eq with dk' | dk'
    · exact sixGoalTwoTops_noSink n6 hχ hr (hB d rd) dk' S (fun j h1 h2 => sixGoalTwoTops_noPair (hL j (by omega) (by omega))) hd low ij li lj drop
    · obtain ⟨o, e, ho, he, hlt⟩ := hd
      rw [dk'] at he hlt
      have h1 := low o e ho he
      have h2 := (V.leaves ho he ⟨e, he, hlt⟩).1 z0
      rw [hz0] at h2; linarith

/-- If all robots are in one column and an end goes inwards, they are not in one column after the round. -/
theorem sixGoalTwoTops_thin (R : Round τ p q) (hb : ¬ Broad p) (hij : ∃ i j : Fin n, i ≠ j) (hd : Departure p q) : Broad q := by
  obtain ⟨o, e, ho, he, hlt⟩ := hd
  have hcol : ∀ i j, p i 0 = p j 0 := fun i j => le_antisymm (not_lt.1 fun h => hb ⟨_, _, h⟩) (not_lt.1 fun h => hb ⟨_, _, h⟩)
  have he1 : Outer 1 p e := fun j hj => by
    rcases he j hj with h | h
    · rw [hcol j e] at h; exact absurd h (lt_irrefl _)
    · exact Or.inr h
  obtain ⟨j, hj⟩ : ∃ j, j ≠ e := by
    obtain ⟨i, j, hij⟩ := hij
    by_cases h : i = e
    · exact ⟨j, fun h' => hij (h.trans h'.symm)⟩
    · exact ⟨i, h⟩
  have h1 := (R.thin hb).1 j fun h => hj (outer_unique h he1)
  have h2 : q e 0 ≠ q j 0 := fun h => by rw [h, h1, hcol j e] at hlt; exact lt_irrefl _ hlt
  rcases lt_or_gt_of_ne h2 with h | h
  · exact ⟨_, _, h⟩
  · exact ⟨_, _, h⟩

/-- **Six robots, every start: before level ends the ends go inwards at at most five top levels.** -/
theorem sixGoalTwoTops_all (n6 : n = 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k)) : (sixGoalTwoTopsLevels c r T).card ≤ 5 := by
  have f : Fin n := ⟨0, by omega⟩
  have thin : ∀ k, ¬ Broad (c k) → Departure (c k) (c (k + 1)) → Broad (c (k + 1)) := fun k h1 h2 =>
    sixGoalTwoTops_thin (run_rounds hχ hr k) h1 (two_robots hr f) h2
  by_cases hB : ∃ b, r ≤ b ∧ b < T ∧ Broad (c b)
  · obtain ⟨rb, bT, hb⟩ := Nat.find_spec hB
    have hmin := fun k => Nat.find_min hB (m := k)
    set b := Nat.find hB
    refine sixGoalTwoTops_split (M := sixGoalFewRoundsTop (c (b - 1))) (b := b) (fun k hk => ?_) (sixGoalTwoTops_broad n6 hχ hr hb fun j h1 h2 => hL j (by omega) h2)
    by_cases h' : b ≤ k
    · exact Or.inr h'
    left
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 h1
    have h5 := thin k (fun h => hmin k (by omega) ⟨h3, h4, h⟩) h2
    have h6 : k = b - 1 := by
      by_contra hne
      exact hmin (k + 1) (by omega) ⟨by omega, by omega, h5⟩
    rw [h6]
  · refine (sixGoalTwoTops_split (M := sixGoalFewRoundsTop (c (T - 1))) (b := T) (K := 0) (fun k hk => Or.inl ?_) (sixGoalTwoTops_none le_rfl).le).trans (by omega)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 h1
    have h5 := thin k (fun h => hB ⟨k, h3, h4, h⟩) h2
    have h6 : k = T - 1 := by
      by_contra hne
      exact hB ⟨k + 1, by omega, by omega, h5⟩
    rw [h6]

/-- **The bound on the top levels with a departure for six robots**, for every choice. -/
theorem sixGoalTwoTops_levels (hχ : Chooser χ) : SixGoalFewRoundsLevels χ 6 5 := fun _ _ _ _ hr _ _ hL => sixGoalTwoTops_all rfl hχ hr hL

/-- **From every start of six robots the ends are level within 180 epochs**, for every choice. -/
theorem sixGoalTwoTops_level (hχ : Chooser χ) : FiveCircleFlagLeads χ 6 180 (fun _ _ _ _ => True) fun _ _ _ p => Level p :=
  sixGoalFewRounds_level le_rfl (by omega) hχ (sixGoalTwoTops_levels hχ)

/-- **Exactly two top robots** (that both are between the ends is not needed): at most four top levels with a departure before level ends. -/
theorem sixGoalTwoTops_twoTops (n6 : n = 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (xy : x ≠ y) (hl : c r x 1 = c r y 1) (_low : ∀ l, l ≠ x → l ≠ y → c r l 1 < c r x 1) (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k)) :
    (sixGoalTwoTopsLevels c r T).card ≤ 4 := by
  refine sixGoalTwoTops_broad n6 hχ hr ?_ hL
  rcases lt_trichotomy (c r x 0) (c r y 0) with h | h | h
  · exact ⟨_, _, h⟩
  · exact absurd (hr.inj r (P_ext h hl)) xy
  · exact ⟨_, _, h⟩

/-- **A lone top robot `z` with robots strictly on both sides, whoever is in its column**: at most four top levels with a departure before level ends. -/
theorem sixGoalTwoTops_column (n6 : n = 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (_first : ∀ l, l ≠ z → c r l 1 < c r z 1) (hx : c r x 0 < c r z 0) (_hy : c r z 0 < c r y 0) (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k)) :
    (sixGoalTwoTopsLevels c r T).card ≤ 4 := sixGoalTwoTops_broad n6 hχ hr ⟨_, _, hx⟩ hL

/-- **Fewer than 150 epochs before level ends** from a start of six robots that are not all in one column. -/
theorem sixGoalTwoTops_epochs (n6 : n = 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hE : Epochs σ N t u) (hb : Broad (c (t 0))) (hL : ∀ k, t 0 ≤ k → k < t N → ¬ Level (c k)) : N < 150 := by
  have := sixGoalFewRounds_count n6.le hχ hr ⟨0, by omega⟩ hE hL (sixGoalTwoTops_broad n6 hχ hr hb hL)
  subst n6; omega

end Levels

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalTwoTops
