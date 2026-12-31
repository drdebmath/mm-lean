module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalSteep

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): six robots, nobody passes the robot next to the top robot

Hub task #7459 (continues #7452, `Opaque/SixGoalSteep.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for
[Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the ends that go inside belong to Lemma 3, pp. 18-19).
**`SixGoalFewRoundsLevels χ 6 5` is proved for every start (`sixGoalTwoTops_levels`, in `SixGoalTwoTops`), so level ends follow within 180 epochs from every start of six robots (`sixGoalTwoTops_level`); `Goal3` for six robots stays OPEN.**  Proved here is a part, for a side with at most three robots after its end went inwards while the
top robot `z` dropped: nobody passes the robot next to `z`, so the hypotheses `near`, `low` and `old` of `sixGoalSteep_next` are not needed; and the same side goes inwards again only if, in a round between, the other end goes
inwards while `z` moves.  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not results.  `Outer o p e`: `e` is the end of
the side `o` (`1` or `-1`).  `Broad p`: not all robots are in one column.  `Level p`: the ends are level.  `FiveLosses.DepartsAt o p q`: the end of the side `o` goes inwards in this round.
"Round" as a hypothesis means: `Chooser χ`, distinct positions, `Broad`, and every robot has its view as it is or turned over (`s i = ±1`).  "On the side" means: strictly further out than `z`.
`SixGoalSteepIn` is the state of #7452 after a climb: `z` and the end `e` are on top, everybody else is lower, at most three robots `b`, `e`, `i` are on the side.
`SixGoalPassingIn o p h z g b e i` is the state after the drop: nobody is higher than `z`; `h` is the end of the side; `g` is on the side and strictly closer to `z` than its other robots; the robots of the side other
than `h` are lower than `z`; only `b`, `e`, `i` are on the side; nobody is in the column of `z`; somebody is on the other side, **and robots there may be on the level of `z`**.
`SixGoalPassingNum` are its numbers: `h` is low, with those of `SixGoalSteepLow`, or `h` is on the level of `z` and `g` is strictly inside the disc over both.
`SixGoalPassingAlone p f`: the end `f` is alone on top.

| source | Lean name | status |
|---|---|---|
| p. 23, `Goal3` for six robots in `K` epochs | `FiveCircleFlag.FiveCircleFlagGoal χ 6 K` | OPEN for every `K`, neither proved nor refuted |
| **the ends go inwards at at most five top levels before level ends**, every start | `sixGoalTwoTops_levels` (`SixGoalFewRoundsLevels χ 6 5`, in `SixGoalTwoTops`) | PROVED for `n = 6`, hypothesis: `Chooser χ` (in the definition: `Run`, no level ends) |
| no long move along the circle over two level robots, if somebody between their columns is on their level or higher | `sixGoalPassing_above` | PROVED for every `n`, hypotheses: distinct positions, `SixGoalPassingPair` (what a long move sees) |
| the third robot of the side comes closer to `g` by less than a third of the way, or moves along a circle over `z` and a robot on its level | `sixGoalPassing_third` | PROVED for every `n`, hypotheses: `Chooser χ`, distinct positions, `s i = ±1`, nobody higher than `z`, nobody in its column, somebody on the other side, only `b`, `e`, `i` on the side, `h` its end, `g` strictly the closest, `l` another robot of the side lower than `z` |
| the robot next to `z` rests, or sinks while the end is on its level | `sixGoalPassing_sink` | PROVED for every `n`, hypotheses: Round, the same on `z`, the side, `g` and `h`, `g` lower than `z` |
| the climb of a low end pays for its height | `sixGoalPassing_climb` | PROVED for every `n`, hypotheses: Round, nobody higher than `z`, the robots of the side lower, `h` its end, somebody on the other side |
| in the state the end does not go inwards | `SixGoalPassingIn.stays` | PROVED for every `n`, hypotheses: Round, not `Level`, the state with its numbers |
| **(1) one round: the state lasts, the robot next to `z` is the same** | `SixGoalPassingIn.next` | PROVED for every `n`, hypotheses: Round, not `Level` before, the state with its numbers and the inequalities on `P`, `D`, `F`, `z` rests |
| **(2) the state holds just after a departure with a drop** | `sixGoalPassing_start` | PROVED for every `n`, hypotheses: Round, not `Level`, distinct positions after the round, `SixGoalSteepIn`, the departure, `z` moves; after the round nobody is higher than `z` and the robots of the side are lower |
| **(1), (2) in a run: the robot next to `z` stays the same and no departure of this side, until `z` moves or the ends are level** | `sixGoalPassing_window` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, `Broad`; `SixGoalSteepIn` in round `d`, the departure in it, `z` moves in it; in round `d + 1` nobody is higher than `z` and the robots of the side are lower; from `d + 1` on `z` rests; no level ends from `d` on |
| the same, from the climb on | `sixGoalPassing_next` | PROVED for every `n`, hypotheses: as before, in place of `SixGoalSteepIn`: in round `r < d` `z` is lone, nobody is in its column, somebody is on the other side, `e` is the end and climbs to its level, only `b`, `e`, `i` are on the side; `z` rests until `d`, no departure of this side between; no level ends from `r` on |
| one end alone on top: no departure on either side, and it stays alone on top | `SixGoalPassingAlone.stays`, `.next` | PROVED for every `n`, hypotheses: Round, not `Level` (for `.next` also not after the round) |
| `z` moves in the state: an end is alone on top after it | `SixGoalPassingIn.moved` | PROVED for every `n`, hypotheses: Round, not `Level` before and after, the state with its numbers, on the other side only the end may be on the level of `z`, the other end does not go inwards in this round |
| **the same side goes inwards again only after a round in which the other end does and `z` moves** | `sixGoalPassing_turns` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, `Broad`; `SixGoalSteepIn` in round `d`, the departure in it, `z` moves in it and is the lone top robot in round `d + 1`; before `T`, whenever the other end goes inwards, `z` rests in that round; no level ends from `d` on.  `z` need not rest otherwise |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The answers to the questions of the task

1. *Does a long move pass `g`?*  No.  Who makes a long move sees only robots on the circle over two level robots `A`, `B`, all lower than these.  If `z` is between the columns of `A` and `B` and not lower than they are, the segment
   from the mover to `z` runs inside the disc until it reaches the level, so the first robot on it is inside the disc or on the level, not on the circle.  If `A` is on the side, it is `g`, and `g` would hide `z` and
   everybody beyond `z` from the mover; but these are on one line only if somebody is higher than `z`.  If `A` is `z`, then `B` is the end `h` after its climb, and `g` is strictly inside the disc.  So all moves of the robots
   between `g` and `h` are shorter than a third of the way to `g`, and `g` moves less than a third of the way to them.
2. *`low` and `old`.*  `old` follows from the round of the departure: `z` sinks by less than a third of the way to anybody, and nobody of the other side makes a long move past it, by the same lemma.  `low` as it was assumed need
   not hold, since the other end can climb to `z` first; the proof needs it only for the robots of the side, and there it follows.
3. *Two top robots.*  Covered in one case: after the drop `z` is a highest robot, and all others on its level are on the other side (`sixGoalPassing_window`).  Not covered: a robot higher than `z` after the drop.
4. *The two sides in turn.*  Between two departures of one side as in `sixGoalPassing_turns` the other end must go inwards in a round in which `z` moves.  Whether this can go on is open.  Four robots on a side: not treated.

## The search before the proof

The scratch program of #7452 with checks added (three seeds of 100 seconds, 5 CPU-minutes; NOT exact: 1500 bits, and the free places are samples), six robots.  In 17125 pairs of a round and a side in which `z` rested and the robots
of the side were lower, nobody passed the robot next to `z` and nobody changed sides; in 13802 pairs in which `z` moved nobody changed sides; after 324 departures with a drop as in `sixGoalPassing_window` (2220 rounds followed, in
297 of them more than one robot on top, in 85 the next end had climbed) there was no departure of the same side.  This is evidence, not a proof.  `sixGoalPassing_turns` was not searched for separately.

## NOT FORMALISED here, in one list

* `SixGoalFewRoundsLevels χ 6 K` for `K < 5`, or `Goal3` for six robots.  Proved elsewhere: `SixGoalFewRoundsLevels χ 6 5` (`sixGoalTwoTops_levels`, in `SixGoalTwoTops`) and level ends within 180 epochs from every start (`sixGoalTwoTops_level`).
* A bound on the number of departures of the two sides in turn, each with a drop of `z`.
* A drop after which another robot is higher than `z`, or a robot of the same side is on its level.
* Four robots on the side.
* A run in Lean in which all hypotheses of `sixGoalPassing_window` or `sixGoalPassing_turns` hold; such runs occur in the search only.
-/

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalPassing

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

noncomputable section

open Classical

/-! ## A long move passes under nobody -/

section Round

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o : ℝ} {b e f g h i j k l w z A B : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {x : P}

/-- **A long move of `l` along the circle over the level robots `A`, `B`** (`B` further out on the side `o`), with the landing `x`: `l` and everybody in its sight is on the circle, and lower than `A`, `B` if between them. -/
structure SixGoalPassingPair (o : ℝ) (p : Config n) (l A B : Fin n) (x : P) : Prop where
  lev : p A 1 = p B 1
  ab : o * p A 0 < o * p B 0
  x1 : o * p A 0 ≤ o * x 0
  x2 : o * x 0 ≤ o * p B 0
  ll : p l 1 ≤ p A 1
  on : ∀ k, k = l ∨ (k ≠ l ∧ SeesOpaque p l k) → (p A 1 - p k 1) ^ 2 = (o * p k 0 - o * p A 0) * (o * p B 0 - o * p k 0)
  lt : ∀ k, k ≠ l → SeesOpaque p l k → o * p A 0 < o * p k 0 → o * p k 0 < o * p B 0 → p k 1 < p A 1

theorem SixGoalPassingPair.range (Q : SixGoalPassingPair o p l A B x) (hk : k = l ∨ (k ≠ l ∧ SeesOpaque p l k)) : o * p A 0 ≤ o * p k 0 ∧ o * p k 0 ≤ o * p B 0 := by
  have h1 := Q.on k hk
  have h2 := Q.ab
  have h3 := sq_nonneg (p A 1 - p k 1)
  constructor <;> by_contra h <;> have h := not_le.1 h
  · linarith [mul_pos (sub_pos.2 h) (sub_pos.2 (h.trans h2))]
  · linarith [mul_pos (sub_pos.2 h) (sub_pos.2 (h2.trans h))]

/-- **The moves of the program, for the side `o`, with the columns of a long move strictly between the two level robots**: less than a third of the way to every other column, outwards from an end, or a long move along a circle.
`sixGoalPassing_kind` and `sixGoalFour_kind` are applications. -/
theorem sixGoalPassing_kindStrict (ho : o = 1 ∨ o = -1) (K : Kind5 m p col l x) :
    (∀ r, p r 0 ≠ p l 0 → |x 0 - p l 0| < |p r 0 - p l 0| / 3) ∨ ((∀ r, o * p r 0 ≤ o * p l 0) ∧ o * p l 0 ≤ o * x 0) ∨ ((∀ r, o * p l 0 ≤ o * p r 0) ∧ o * x 0 ≤ o * p l 0) ∨
      ∃ A B, SixGoalPassingPair o p l A B x ∧ o * p A 0 < o * x 0 := by
  rcases K with K | ⟨K, K0⟩ | ⟨K, K0⟩ | ⟨-, K1, -, -, -, -, -⟩ | ⟨a, c, hac, xac, hi, si, hlow, hx, hx1, -, -, -⟩
  · refine Or.inl fun r hr => ?_
    rw [K, sub_self, abs_zero]
    linarith [abs_pos.2 (sub_ne_zero.2 hr)]
  · have K' : ∀ r, p l 0 ≤ p r 0 := fun r => by
      by_cases h : r = l
      · rw [h]
      · rcases K r h with h | ⟨h, -⟩ <;> linarith
    rcases ho with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨fun r => by linarith [K' r], by linarith⟩))
    · exact Or.inr (Or.inl ⟨fun r => by linarith [K' r], by linarith⟩)
  · have K' : ∀ r, p r 0 ≤ p l 0 := fun r => by
      by_cases h : r = l
      · rw [h]
      · rcases K r h with h | ⟨h, -⟩ <;> linarith
    rcases ho with rfl | rfl
    · exact Or.inr (Or.inl ⟨fun r => by linarith [K' r], by linarith⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨fun r => by linarith [K' r], by linarith⟩))
  · exact Or.inl K1
  refine Or.inr (Or.inr (Or.inr ?_))
  have circ : ∀ y : P, OnCirc (p a) (p c) y → (p a 1 - y 1) ^ 2 = (y 0 - p a 0) * (p c 0 - y 0) := fun y hy => by
    have := (fiveGoal_circ (o := -1) (Or.inr rfl) hac (by linarith)).1 hy
    rw [this]; ring
  have on : ∀ k, k = l ∨ (k ≠ l ∧ SeesOpaque p l k) → OnCirc (p a) (p c) (p k) := fun k hk => by
    rcases hk with rfl | ⟨h1, h2⟩
    · exact hi
    · exact si k h1 h2
  have ll : p l 1 ≤ p a 1 := by
    by_cases h1 : l = a
    · rw [h1]
    by_cases h2 : l = c
    · rw [h2, hac]
    exact (hlow l (mem_bod.2 ⟨h1, h2, hi⟩)).le
  have lt : ∀ k, k ≠ l → SeesOpaque p l k → p a 0 < p k 0 → p k 0 < p c 0 → p k 1 < p a 1 := fun k h1 h2 h3 h4 =>
    hlow k (mem_bod.2 ⟨fun h => by rw [h] at h3; exact lt_irrefl _ h3, fun h => by rw [h] at h4; exact lt_irrefl _ h4, si k h1 h2⟩)
  have cx := circ x hx
  have px := pow_pos (sub_pos.2 hx1) 2
  rw [cx] at px
  have r1 : p a 0 < x 0 := by
    by_contra h
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h)) (show 0 ≤ p c 0 - x 0 by linarith [not_lt.1 h])]
  have r2 : x 0 < p c 0 := by
    by_contra h
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h)) (show 0 ≤ x 0 - p a 0 by linarith [not_lt.1 h])]
  rcases ho with rfl | rfl
  · exact ⟨a, c, ⟨hac, by linarith, by linarith, by linarith, ll, fun k hk => by rw [circ _ (on k hk)]; ring, fun k h1 h2 h3 h4 => lt k h1 h2 (by linarith) (by linarith)⟩, by linarith⟩
  · exact ⟨c, a, ⟨hac.symm, by linarith, by linarith, by linarith, by rw [← hac]; exact ll, fun k hk => by rw [← hac, circ _ (on k hk)]; ring,
      fun k h1 h2 h3 h4 => by rw [← hac]; exact lt k h1 h2 (by linarith) (by linarith)⟩, by linarith⟩

/-- The moves of the program, for the side `o`: less than a third of the way to every other column, outwards from an end, or a long move along a circle. -/
theorem sixGoalPassing_kind (ho : o = 1 ∨ o = -1) (K : Kind5 m p col l x) :
    (∀ r, p r 0 ≠ p l 0 → |x 0 - p l 0| < |p r 0 - p l 0| / 3) ∨ ((∀ r, o * p r 0 ≤ o * p l 0) ∧ o * p l 0 ≤ o * x 0) ∨ ((∀ r, o * p l 0 ≤ o * p r 0) ∧ o * x 0 ≤ o * p l 0) ∨
      ∃ A B, SixGoalPassingPair o p l A B x := by
  rcases sixGoalPassing_kindStrict ho K with h | h | h | ⟨A, B, Q, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨A, B, Q⟩))

/-- **No long move under a robot that is not lower than its two level robots and stands between their columns**, for every number of robots: who is in sight towards this robot is strictly inside the disc. -/
theorem sixGoalPassing_above (hp : Function.Injective p) (Q : SixGoalPassingPair o p l A B x) (zl : z ≠ l) (z1 : o * p A 0 < o * p z 0) (z2 : o * p z 0 < o * p B 0) (hz : p A 1 ≤ p z 1) : False := by
  obtain ⟨k, kl, hk, t, t0, t1, e0, e1⟩ := Distinct.exists_sees hp zl
  obtain ⟨r1, r2⟩ := Q.range (Or.inl rfl)
  have cl := Q.on l (Or.inl rfl)
  have ck := Q.on k (Or.inr ⟨kl, hk⟩)
  have k0 : o * p k 0 = o * p l 0 + t * (o * p z 0 - o * p l 0) := by linear_combination o * e0
  have k1 : o * p A 0 < o * p k 0 := by
    rw [k0]; nlinarith [mul_pos t0 (sub_pos.2 z1), mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 r1)]
  have k2 : o * p k 0 < o * p B 0 := by
    rw [k0]; nlinarith [mul_pos t0 (sub_pos.2 z2), mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 r2)]
  have lk := Q.lt k kl hk k1 k2
  have key : (o * p k 0 - o * p A 0) * (o * p B 0 - o * p k 0) = (1 - t) * ((o * p l 0 - o * p A 0) * (o * p B 0 - o * p l 0)) + t * ((o * p z 0 - o * p A 0) * (o * p B 0 - o * p z 0)) +
      t * (1 - t) * (o * p z 0 - o * p l 0) ^ 2 := by rw [k0]; ring
  have h1 := mul_pos t0 (mul_pos (sub_pos.2 z1) (sub_pos.2 z2))
  have h2 := mul_nonneg (mul_nonneg t0.le (sub_nonneg.2 t1)) (sq_nonneg (o * p z 0 - o * p l 0))
  have h3 : p A 1 - p k 1 ≤ (1 - t) * (p A 1 - p l 1) := by nlinarith [mul_nonneg t0.le (sub_nonneg.2 hz)]
  have h4 : (p A 1 - p k 1) ^ 2 ≤ ((1 - t) * (p A 1 - p l 1)) ^ 2 := pow_le_pow_left₀ (by linarith) h3 2
  have h5 : ((1 - t) * (p A 1 - p l 1)) ^ 2 ≤ (1 - t) * (p A 1 - p l 1) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg t0.le (sub_nonneg.2 t1)) (sq_nonneg (p A 1 - p l 1))]
  rw [ck, key] at h4
  rw [cl] at h5
  linarith

/-! ## The robots of a side with at most three robots -/

/-- **The third robot does not come to the robot `g` next to `z`**: a side of the top robot `z` with the end `h`, the robot `g` next to `z`, and `l`, lower than `z`.  In one round `l` comes closer to `g` by less than a
third of the way, or it moves along a circle over `z` and a robot on the level of `z`. -/
theorem sixGoalPassing_third (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (ho : o = 1 ∨ o = -1) (top : ∀ i, p i 1 ≤ p z 1) (hc : ∀ l, l ≠ z → p l 0 ≠ p z 0)
    (lft : ∃ a, o * p a 0 < o * p z 0) (he : Outer o p h) (three : ∀ l, o * p z 0 < o * p l 0 → l = b ∨ l = e ∨ l = i) (xg : o * p z 0 < o * p g 0) (gh : g ≠ h)
    (ord : ∀ l, o * p z 0 < o * p l 0 → l ≠ g → o * p g 0 < o * p l 0) (hl : o * p z 0 < o * p l 0) (lg : l ≠ g) (lh : l ≠ h) (ll : p l 1 < p z 1) :
    o * p l 0 - o * step5 χ n m col τ s p l 0 < (o * p l 0 - o * p g 0) / 3 ∨
      ∃ B, p z 1 = p B 1 ∧ o * p l 0 ≤ o * p B 0 ∧ ∀ k, k = l ∨ (k ≠ l ∧ SeesOpaque p l k) → (p z 1 - p k 1) ^ 2 = (o * p k 0 - o * p z 0) * (o * p B 0 - o * p k 0) := by
  have gl := ord l hl lg
  have T3 : ∀ w, o * p z 0 < o * p w 0 → w = g ∨ w = h ∨ w = l := fun w hw => sixGoalSteep_third three xg (hl.trans_le (he.le l)) hl hw gh lg.symm lh.symm
  have zl : z ≠ l := fun h' => by rw [h'] at hl; exact lt_irrefl _ hl
  have sg : SeesOpaque p l g := by
    by_contra hno
    obtain ⟨k, k1, k2, y1, y2, -⟩ := sixGoalSteep_hider (o := -o) hp (by linarith) hno
    rcases T3 k (by linarith) with h' | h' | h'
    · exact k2 h'
    · rw [h'] at y1; linarith [he.le l]
    · exact k1 h'
  rcases sixGoalPassing_kind ho (kind_step (col := col) (τ := τ) hχ hp hs l) with K | ⟨-, K⟩ | ⟨K, -⟩ | ⟨A, B, Q⟩
  · have hcol : p g 0 ≠ p l 0 := fun h' => by rw [h'] at gl; exact lt_irrefl _ gl
    left; linarith [(fiveGoal_abs (fiveInside_neg ho) (K g hcol) (by linarith)).1]
  · left; linarith
  · exact absurd (K z) (not_le.2 hl)
  · have rl := Q.range (Or.inl rfl)
    have rg := Q.range (Or.inr ⟨lg.symm, sg⟩)
    rcases lt_trichotomy (o * p A 0) (o * p z 0) with h1 | h1 | h1
    · exact (sixGoalPassing_above hp Q zl h1 (hl.trans_le rl.2) (top A)).elim
    · have Az : A = z := by
        by_contra hne
        exact hc A hne (by rcases ho with rfl | rfl <;> linarith)
      have on := Q.on
      have lev := Q.lev
      rw [Az] at on lev
      exact Or.inr ⟨B, lev, rl.2, on⟩
    · exfalso
      have Ag : A = g := by
        by_contra hne
        exact absurd rg.1 (not_le.2 (ord A h1 hne))
      -- `g` hides `z` and everybody beyond `z` from `l`
      have hid : ∀ w, o * p w 0 < o * p g 0 → ∃ t : ℝ, 0 < t ∧ o * p g 0 - o * p l 0 = t * (o * p w 0 - o * p l 0) ∧ p g 1 - p l 1 = t * (p w 1 - p l 1) := fun w hw => by
        obtain ⟨k, kl, hk, t, t0, -, e0, e1⟩ := Distinct.exists_sees hp (show w ≠ l from fun h' => by rw [h'] at hw; exact lt_asymm hw gl)
        have k0 : o * p k 0 - o * p l 0 = t * (o * p w 0 - o * p l 0) := by linear_combination o * e0
        have k1 := (Q.range (Or.inr ⟨kl, hk⟩)).1
        have k2 := mul_pos t0 (show 0 < o * p l 0 - o * p w 0 by linarith)
        have kg : k = g := by
          rcases T3 k (h1.trans_le k1) with h' | h' | h'
          · exact h'
          · rw [h'] at k0; nlinarith [he.le l]
          · exact absurd h' kl
        rw [kg] at k0 e1
        exact ⟨t, t0, k0, e1⟩
      obtain ⟨a, ha⟩ := lft
      obtain ⟨t, t0, e0, e1⟩ := hid z xg
      obtain ⟨t', t0', e0', e1'⟩ := hid a (ha.trans xg)
      have g0 : t' < t := by
        by_contra hno
        nlinarith [mul_pos t0' (sub_pos.2 ha), mul_nonneg (sub_nonneg.2 (not_lt.1 hno)) (sub_pos.2 hl).le]
      nlinarith [mul_nonneg t0'.le (sub_nonneg.2 (top a)), mul_pos (sub_pos.2 g0) (sub_pos.2 ll)]

/-- **The robot `g` next to a top robot `z`** rests, or it sinks, and then the end `h` of this side is on its level.  As `sixGoalSteep_sink`, but others may be on the level of `z`. -/
theorem sixGoalPassing_sink (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (ho : o = 1 ∨ o = -1) (he : Outer o p h) (top : ∀ i, p i 1 ≤ p z 1)
    (hc : ∀ l, l ≠ z → p l 0 ≠ p z 0) (lft : ∃ a, o * p a 0 < o * p z 0) (three : ∀ l, o * p z 0 < o * p l 0 → l = b ∨ l = e ∨ l = i)
    (xg : o * p z 0 < o * p g 0) (lg : p g 1 < p z 1) (gh : g ≠ h) (ord : ∀ l, o * p z 0 < o * p l 0 → l ≠ g → o * p g 0 < o * p l 0) :
    step5 χ n m col τ s p g = p g ∨ (FiveFirstPairSunk p g (step5 χ n m col τ s p g) ∧ p h 1 = p g 1) := by
  by_cases hσ : g ∈ τ
  swap
  · exact Or.inl (ite_eq_right hσ)
  have xh := xg.trans_le (he.le g)
  have gz : g ≠ z := fun h' => by rw [h'] at xg; exact lt_irrefl _ xg
  obtain ⟨f, hf⟩ := exists_outer hp z (fiveInside_neg ho)
  obtain ⟨n1, n2⟩ := fiveGoal_mid ho he hf gh fun h' => by rw [h'] at xg; linarith [hf.le z]
  have notside : ∀ k, k ≠ g → o * p k 0 < o * p g 0 → o * p k 0 ≤ o * p z 0 := fun k h1 h2 => not_lt.1 fun h3 => lt_asymm h2 (ord k h3 h1)
  have sz : SeesOpaque p g z := by
    by_contra hno
    obtain ⟨k, k1, -, x1, x2, -⟩ := sixGoalSteep_hider (o := -o) hp (by linarith) hno
    linarith [notside k k1 (by linarith)]
  -- a robot beyond `z` is in sight
  obtain ⟨w, wg, hw, xw⟩ : ∃ w, w ≠ g ∧ SeesOpaque p g w ∧ o * p w 0 < o * p z 0 := by
    obtain ⟨a, ha⟩ := lft
    obtain ⟨k, kg, hk, t, t0, t1, e0, e1⟩ := Distinct.exists_sees hp (show a ≠ g from fun h' => by rw [h'] at ha; exact lt_asymm ha xg)
    have k0 : o * p k 0 - o * p g 0 = t * (o * p a 0 - o * p g 0) := by linear_combination o * e0
    have k1 := mul_pos t0 (show 0 < o * p g 0 - o * p a 0 by linarith)
    refine ⟨k, kg, hk, lt_of_le_of_ne (notside k kg (by linarith)) fun h' => ?_⟩
    have kz : k = z := by
      by_contra hne
      exact hc k hne (by rcases ho with rfl | rfl <;> linarith)
    rw [kz] at k0 e1
    have t2 : t < 1 := lt_of_le_of_ne t1 fun h' => by rw [h'] at k0; linarith
    nlinarith [mul_nonneg t0.le (sub_nonneg.2 (top a)), mul_pos (sub_pos.2 t2) (sub_pos.2 lg)]
  refine sixGoalSteep_sinkCore hχ hp hb hs ho he three xg xh gh (ord h xh gh.symm) lg n1 n2 hσ sz fun a c K xc h1 h2 => ?_
  have xa : o * p a 0 ≤ o * p w 0 := by
    rcases K.left w wg hw with h' | ⟨h', -⟩
    · exact h'.le
    · rw [h']
  rcases h2 z gz.symm sz with h3 | h3 | h3
  · rw [← h3] at xa; linarith
  · rw [← h3] at xc; exact lt_irrefl _ xc
  · exact absurd (top a) (not_le.2 h3)

/-- **A climb pays for its height**, as `sixGoalSteep_climb`, but only the robots of the side have to be lower than the top robot `z`: the lemma `sixGoalSteep_climbTop`, kept in `SixGoalSteep`. -/
theorem sixGoalPassing_climb (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (ho : o = 1 ∨ o = -1) (he : Outer o p h)
    (xh : o * p z 0 < o * p h 0) (top : ∀ l, p l 1 ≤ p z 1) (low : ∀ l, o * p z 0 < o * p l 0 → p l 1 < p z 1) (lft : ∃ a, o * p a 0 < o * p z 0) :
    step5 χ n m col τ s p h = p h ∨ (p h 1 < step5 χ n m col τ s p h 1 ∧ o * p h 0 + 3 * (step5 χ n m col τ s p h 1 - p h 1) ≤ o * step5 χ n m col τ s p h 0 ∧
      (step5 χ n m col τ s p h 1 = p z 1 → 4 * (o * p h 0 - o * p z 0) + 3 * (p z 1 - p h 1) ≤ o * step5 χ n m col τ s p h 0 - o * p z 0)) :=
  sixGoalSteep_climbTop hχ hp hb hs ho he xh top low lft

end Round

/-! ## One state for the rounds before and after the climb -/

section State

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o P D F : ℝ} {b e g h i l z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- **The side `o` of a top robot `z`, at most three robots**: `h` is its end, `g` the robot next to `z`, strictly closer to `z` than the others; the robots of the side other than `h` are lower than `z`.
On the other side of `z` there is somebody, and robots there may be on the level of `z`. -/
structure SixGoalPassingIn (o : ℝ) (p : Config n) (h z g b e i : Fin n) : Prop where
  he : Outer o p h
  top : ∀ l, p l 1 ≤ p z 1
  low : ∀ l, o * p z 0 < o * p l 0 → l ≠ h → p l 1 < p z 1
  hc : ∀ l, l ≠ z → p l 0 ≠ p z 0
  lft : ∃ a, o * p a 0 < o * p z 0
  three : ∀ l, o * p z 0 < o * p l 0 → l = b ∨ l = e ∨ l = i
  xg : o * p z 0 < o * p g 0
  gh : g ≠ h
  ord : ∀ l, o * p z 0 < o * p l 0 → l ≠ g → o * p g 0 < o * p l 0

/-- The numbers: `h` is low, with those of `SixGoalSteepLow`, or `h` is on the level of `z` and `g` is strictly inside the disc over `z` and `h`. -/
def SixGoalPassingNum (o P D F : ℝ) (p : Config n) (h z g b e i : Fin n) : Prop :=
  SixGoalSteepLow o P D F p h z g b e i ∨ (p h 1 = p z 1 ∧ (p z 1 - p g 1) ^ 2 < (o * p g 0 - o * p z 0) * (o * p h 0 - o * p g 0))

theorem SixGoalPassingIn.xh (H : SixGoalPassingIn o p h z g b e i) : o * p z 0 < o * p h 0 := H.xg.trans_le (H.he.le g)

/-- **In this state the end does not go inwards**, for every number of robots. -/
theorem SixGoalPassingIn.stays (H : SixGoalPassingIn o p h z g b e i) (N : SixGoalPassingNum o P D F p h z g b e i) (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ¬ Level p) (ho : o = 1 ∨ o = -1) : ¬ FiveLosses.DepartsAt o p (step5 χ n m col τ s p) := by
  rintro ⟨h', he', hlt⟩
  obtain rfl := outer_unique he' H.he
  obtain ⟨c, r, G⟩ := fiveGoal_go hχ hp hb hs hL ho he' hlt
  rcases N with N | ⟨N, ins⟩
  · exact absurd (G.top z) (not_le.2 N.low)
  have zh : z ≠ h' := fun h => by have := H.xh; rw [h] at this; exact lt_irrefl _ this
  have c1 : p c 1 = p z 1 := G.lc.trans N
  have cz : c = z := by
    by_contra hne
    rcases lt_trichotomy (o * p c 0) (o * p z 0) with h1 | h1 | h1
    · -- `z` is between two level robots that see each other
      have Q : SixGoalPassingPair o p h' c h' (p h') := ⟨G.lc, G.xc, G.xc.le, le_rfl, G.lc.ge, fun k hk => by
          rcases hk with rfl | ⟨k1, k2⟩
          · rw [G.lc]; ring
          · rw [G.lc]; exact G.circ k k1 k2, fun k k1 k2 k3 _ => by
          rw [G.lc]; exact G.low k k1 (fun h => by rw [h] at k3; exact lt_irrefl _ k3) k2⟩
      exact sixGoalPassing_above hp Q zh h1 H.xh c1.le
    · exact H.hc c hne (by rcases ho with rfl | rfl <;> linarith)
    · exact (H.low c h1 G.ce).ne c1
  obtain ⟨k, ke, hk, h1⟩ := sixGoalDrops_seen (o := o) (M := p z 1) (a := o * p z 0) (c := o * p h' 0) hp H.gh (by rw [N]; simp) ins
  have := G.circ k ke hk
  rw [cz, N] at this
  exact h1.ne this

/-- **The state lasts, and nobody passes the robot `g` next to `z`**, for every number of robots, as long as `z` rests and the ends are not level.  What the other side does is free. -/
theorem SixGoalPassingIn.next (H : SixGoalPassingIn o p h z g b e i) (N : SixGoalPassingNum o P D F p h z g b e i) (P0 : 0 < P) (hF : 4 * P ≤ F) (hD : (D + P / 3) ^ 2 < 2 * P / 3 * (F - 2 * P / 3))
    (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ¬ Level p) (ho : o = 1 ∨ o = -1) (hz : step5 χ n m col τ s p z = p z) :
    SixGoalPassingIn o (step5 χ n m col τ s p) h z g b e i ∧ SixGoalPassingNum o P D F (step5 χ n m col τ s p) h z g b e i := by
  have R := round5 (col := col) hχ hp (σ := τ) hs
  have top := H.top
  have xh := H.xh
  have gz : g ≠ z := fun h => by have := H.xg; rw [h] at this; exact lt_irrefl _ this
  have lg := H.low g H.xg H.gh
  have gh0 := H.ord h xh H.gh.symm
  obtain ⟨oh, hout⟩ := sixGoal_outer R hb ho H.he (H.stays N hχ hp hb hs hL ho)
  have side : ∀ l, o * p z 0 < o * p l 0 → o * p z 0 < o * step5 χ n m col τ s p l 0 := fun l => sixGoal_side hχ hp hb hs top ho
  have side' : ∀ l, o * p l 0 < o * p z 0 → o * step5 χ n m col τ s p l 0 < o * p z 0 := fun l hl => by
    linarith [sixGoal_side (τ := τ) (col := col) hχ hp hb hs top (fiveInside_neg ho) (show -o * p z 0 < -o * p l 0 by linarith)]
  have back : ∀ l, o * p z 0 < o * step5 χ n m col τ s p l 0 → o * p z 0 < o * p l 0 := fun l => sixGoalDrops_back hχ hp hb hs top ho hz H.hc
  have below := sixGoalFewRounds_below (col := col) (τ := τ) hχ hp hb hs hL top
  obtain ⟨f, hf⟩ := exists_outer hp z (fiveInside_neg ho)
  have K := sixGoalPassing_sink (col := col) (τ := τ) hχ hp hb hs ho H.he top H.hc H.lft H.three H.xg lg H.gh H.ord
  have xg' := side g H.xg
  have low' : ∀ l, o * p z 0 < o * step5 χ n m col τ s p l 0 → l ≠ h → step5 χ n m col τ s p l 1 < p z 1 := fun l hl lh => by
    have hl := back l hl
    obtain ⟨n1, n2⟩ := fiveGoal_mid ho H.he hf lh fun h' => by rw [h'] at hl; linarith [hf.le z]
    rcases sixGoal_inner (τ := τ) (col := col) hχ hp hb hs top n1 n2 with h' | h'
    · rw [h']; exact H.low l hl lh
    · exact h'
  -- how far `g` can go towards a robot further out
  have go : ∀ l, o * p g 0 < o * p l 0 → 3 * (o * step5 χ n m col τ s p g 0 - o * p g 0) < o * p l 0 - o * p g 0 := fun l hl => by
    rcases K with h' | ⟨S, -⟩
    · rw [h']; linarith
    · exact (sixGoalSteep_sunk ho S hl).1
  have ord' : ∀ l, o * p z 0 < o * step5 χ n m col τ s p l 0 → l ≠ g → o * step5 χ n m col τ s p g 0 < o * step5 χ n m col τ s p l 0 := fun l hl lg' => by
    have hl := back l hl
    have gl := H.ord l hl lg'
    have h1 := go l gl
    by_cases lh : l = h
    · rw [lh] at h1 gl ⊢; linarith
    have ll := H.low l hl lh
    rcases sixGoalPassing_third (col := col) (τ := τ) hχ hp hs ho top H.hc H.lft H.he H.three H.xg H.gh H.ord hl lg' lh ll with h2 | ⟨B, h2, h3, h4⟩
    · linarith
    · exfalso
      have Bh : B = h := by
        by_contra hne
        exact (H.low B (hl.trans_le h3) hne).ne h2.symm
      rw [Bh] at h2 h4
      rcases N with N | ⟨-, ins⟩
      · exact N.low.ne h2.symm
      · obtain ⟨k, kl, hk, h5⟩ := sixGoalDrops_seen (o := o) (M := p z 1) (a := o * p z 0) (c := o * p h 0) hp lg'.symm (h4 l (Or.inl rfl)).le ins
        exact h5.ne (h4 k (Or.inr ⟨kl, hk⟩))
  have hc' : ∀ l, l ≠ z → step5 χ n m col τ s p l 0 ≠ p z 0 := fun l h1 h => by
    have h3 : o * p l 0 ≠ o * p z 0 := fun h => H.hc l h1 (by rcases ho with rfl | rfl <;> linarith)
    rcases lt_or_gt_of_ne h3 with h3 | h3
    · have := side' l h3; rw [h] at this; exact lt_irrefl _ this
    · have := side l h3; rw [h] at this; exact lt_irrefl _ this
  have lft' : ∃ a, o * step5 χ n m col τ s p a 0 < o * p z 0 := H.lft.imp fun a => side' a
  have three' : ∀ l, o * p z 0 < o * step5 χ n m col τ s p l 0 → l = b ∨ l = e ∨ l = i := fun l hl => H.three l (back l hl)
  have xh' := side h xh
  refine ⟨⟨oh, by rw [hz]; exact below, by rw [hz]; exact low', by rw [hz]; exact hc', by rw [hz]; exact lft', by rw [hz]; exact three', by rw [hz]; exact xg', H.gh, by rw [hz]; exact ord'⟩, ?_⟩
  rcases N with N | ⟨N, ins⟩
  swap
  · right
    have rg : step5 χ n m col τ s p g = p g := K.resolve_right fun h' => lg.ne (h'.2.symm.trans N)
    have lh : step5 χ n m col τ s p h 1 = p z 1 := by
      rcases R.top o h ho hb H.he (fun ⟨j, h⟩ => not_le.2 h (by rw [N]; exact top j)) with h' | ⟨-, h'⟩ | ⟨h', -⟩
      · rw [h', N]
      · rw [h', N]
      · linarith
    refine ⟨by rw [hz]; exact lh, ?_⟩
    rw [hz, rg]
    exact ins.trans_le (mul_le_mul_of_nonneg_left (by linarith) (by linarith [H.xg]))
  have C := sixGoalPassing_climb (col := col) (τ := τ) hχ hp hb hs ho H.he xh top (fun l hl => by
    by_cases lh : l = h
    · rw [lh]; exact N.low
    · exact H.low l hl lh) H.lft
  have hup : p h 1 ≤ step5 χ n m col τ s p h 1 ∧ 4 * (o * p h 0 - o * p z 0) + 3 * (p z 1 - p h 1) ≤ 4 * (o * step5 χ n m col τ s p h 0 - o * p z 0) + 3 * (p z 1 - step5 χ n m col τ s p h 1) := by
    rcases C with h' | ⟨h1, h2, -⟩
    · rw [h']; exact ⟨le_rfl, le_rfl⟩
    · exact ⟨h1.le, by linarith⟩
  obtain ⟨a1, a2, a3, a4⟩ : 2 * P / 3 ≤ o * step5 χ n m col τ s p g 0 - o * p z 0 ∧ o * step5 χ n m col τ s p g 0 - o * p z 0 ≤ 4 * P / 3 ∧ p z 1 - step5 χ n m col τ s p g 1 ≤ D + P / 3 ∧
      (step5 χ n m col τ s p g 1 < p h 1 ∨ (o * step5 χ n m col τ s p g 0 - o * p z 0 = P ∧ p z 1 - step5 χ n m col τ s p g 1 = D)) := by
    rcases K with h' | ⟨S, h'⟩
    · rw [h']; exact ⟨N.g1, N.g2, N.g3, N.g4⟩
    · obtain ⟨w1, w2⟩ := N.g4.resolve_left (by rw [h']; exact lt_irrefl _)
      have t1 := sixGoalSteep_sunk (o := -o) (k := z) (fiveInside_neg ho) S (by linarith [H.xg])
      exact ⟨by linarith, by linarith, by linarith, Or.inl (by rw [h']; exact S.1)⟩
  have xgh' := ord' h xh' H.gh.symm
  rcases lt_or_eq_of_le (below h) with lh | lh
  · left
    refine ⟨oh, by rw [hz]; exact lh, by rw [hz]; exact hc', by rw [hz]; exact lft', by rw [hz]; exact three', by rw [hz]; exact xg', xgh', by rw [hz]; exact N.pot.trans hup.2, by rw [hz]; exact a1,
      by rw [hz]; exact a2, by rw [hz]; exact a3, by rw [hz]; exact a4.imp (fun h' => h'.trans_le hup.1) id⟩
  · right
    have far : F ≤ o * step5 χ n m col τ s p h 0 - o * p z 0 := by
      rcases C with h' | ⟨-, -, h'⟩
      · rw [h'] at lh; exact absurd lh N.low.ne
      · exact N.pot.trans (h' lh)
    refine ⟨by rw [hz]; exact lh, ?_⟩
    rw [hz]
    refine (sixGoalSteep_spread (L := o * step5 χ n m col τ s p h 0 - o * p z 0) P0 (hF.trans far) (hD.trans_le (mul_le_mul_of_nonneg_left (by linarith) (by linarith))) a1 a2
      (by linarith [low' g xg' H.gh]) a3).trans_eq ?_
    ring

/-- **Who was on the other side stays there in the round in which `z` sinks**, for every number of robots. -/
theorem sixGoalPassing_left (H : SixGoalSteepIn m o p e z b i) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (ho : o = 1 ∨ o = -1)
    (S : FiveFirstPairSunk p z (step5 χ n m col τ s p z)) (hl : o * p l 0 < o * p z 0) : o * step5 χ n m col τ s p l 0 < o * step5 χ n m col τ s p z 0 := by
  have key : ∀ k, o * p k 0 < o * p z 0 → 3 * (o * p z 0 - o * step5 χ n m col τ s p z 0) < o * p z 0 - o * p k 0 := fun k hk => by
    have := (sixGoalSteep_sunk (o := -o) (k := k) (fiveInside_neg ho) S (by linarith)).1
    linarith
  have h0 := key l hl
  have zl : z ≠ l := fun h => by rw [h] at hl; exact lt_irrefl _ hl
  rcases sixGoalPassing_kind ho (kind_step (col := col) (τ := τ) hχ hp hs l) with K | ⟨K, -⟩ | ⟨-, K⟩ | ⟨A, B, Q⟩
  · have hcol : p z 0 ≠ p l 0 := fun h' => by rw [h'] at hl; exact lt_irrefl _ hl
    linarith [(fiveGoal_abs ho (K z hcol) hl).1]
  · exact absurd (K z) (not_le.2 hl)
  · linarith
  · have rl := Q.range (Or.inl rfl)
    have xA := rl.1.trans_lt hl
    rcases lt_trichotomy (o * p B 0) (o * p z 0) with h1 | h1 | h1
    · linarith [key B h1, Q.x2]
    · exfalso
      have Bz : B = z := by
        by_contra hne
        exact H.hc B hne (by rcases ho with rfl | rfl <;> linarith)
      refine (H.low A (fun h => by rw [h] at xA; exact lt_irrefl _ xA) fun h => ?_).ne (by rw [Q.lev, Bz])
      rw [h] at xA; exact lt_asymm xA H.xe
    · exact (sixGoalPassing_above hp Q zl xA h1 (H.top A)).elim

/-- **The state just after a departure with a drop**: the end `e` goes inwards, `z` moves in the same round, nobody is higher than `z` after it, and the robots further out than `z` are lower.  Then the side is as before, with
new robots `g` next to `z` and `h` at the end. -/
theorem sixGoalPassing_start (H : SixGoalSteepIn m o p e z b i) (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ¬ Level p)
    (injq : Function.Injective (step5 χ n m col τ s p)) (ho : o = 1 ∨ o = -1) (hd : FiveLosses.DepartsAt o p (step5 χ n m col τ s p)) (hz : step5 χ n m col τ s p z ≠ p z)
    (top : ∀ l, step5 χ n m col τ s p l 1 ≤ step5 χ n m col τ s p z 1)
    (low : ∀ l, o * step5 χ n m col τ s p z 0 < o * step5 χ n m col τ s p l 0 → step5 χ n m col τ s p l 1 < step5 χ n m col τ s p z 1) :
    ∃ g h P D F, SixGoalPassingIn o (step5 χ n m col τ s p) h z g b e i ∧ SixGoalPassingNum o P D F (step5 χ n m col τ s p) h z g b e i ∧ 0 < P ∧ 4 * P ≤ F ∧
      (D + P / 3) ^ 2 < 2 * P / 3 * (F - 2 * P / 3) := by
  have R := round5 (col := col) hχ hp (σ := τ) hs
  obtain ⟨f, G, xf, -⟩ := H.all hχ hp hb hs hL ho hd
  have S : FiveFirstPairSunk p z (step5 χ n m col τ s p z) := by
    obtain ⟨a, ha⟩ := H.lft
    have hσ : z ∈ τ := by by_contra h'; exact hz (R.idle z h')
    obtain ⟨c, hc⟩ := exists_outer hp z (fiveInside_neg ho)
    obtain ⟨n1, n2⟩ := fiveGoal_mid ho H.he hc H.ne fun h' => by linarith [hc.le a, congrArg (fun k => o * p k 0) h']
    obtain ⟨-, -, -, ⟨h', -⟩ | ⟨h', -⟩⟩ := fiveGoal_high (fiveGoal_turn (col := col) hχ hp hb hs n1 n2 hσ ho) H.top
    · exact absurd h' hz
    · exact h'
  have left : ∀ l, o * p l 0 < o * p z 0 → o * step5 χ n m col τ s p l 0 < o * step5 χ n m col τ s p z 0 := fun l => sixGoalPassing_left H hχ hp hs ho S
  have right : ∀ l, o * p z 0 < o * p l 0 → o * step5 χ n m col τ s p z 0 < o * step5 χ n m col τ s p l 0 := fun l hl => by
    obtain ⟨-, -, e3, e4⟩ := H.leave hχ hp hb hs hL ho hd hl
    by_cases le : l = e
    · linarith [e3 le, (sixGoalSteep_sunk ho S H.xe).1, H.xe]
    · obtain ⟨r, r1, r2⟩ := e4 le
      linarith [(sixGoalSteep_sunk ho S r1).1]
  have way : ∀ l, l ≠ z → o * p l 0 < o * p z 0 ∨ o * p z 0 < o * p l 0 := fun l h1 => lt_or_gt_of_ne fun h => H.hc l h1 (by rcases ho with rfl | rfl <;> linarith)
  have old : ∀ l, o * step5 χ n m col τ s p z 0 < o * step5 χ n m col τ s p l 0 → o * p z 0 < o * p l 0 := fun l hl =>
    (way l fun h => by rw [h] at hl; exact lt_irrefl _ hl).resolve_left fun h => lt_asymm hl (left l h)
  have diff : ∀ k l, o * p z 0 < o * p k 0 → o * p z 0 < o * p l 0 → o * step5 χ n m col τ s p k 0 = o * step5 χ n m col τ s p l 0 → k = l := fun k l hk hl h => injq (by
    obtain ⟨k1, k2, -⟩ := H.leave hχ hp hb hs hL ho hd hk
    obtain ⟨l1, l2, -⟩ := H.leave hχ hp hb hs hL ho hd hl
    rw [h] at k1
    have h1 : step5 χ n m col τ s p k 1 = step5 χ n m col τ s p l 1 := by nlinarith [k1.trans l1.symm]
    have h0 : step5 χ n m col τ s p k 0 = step5 χ n m col τ s p l 0 := by rcases ho with rfl | rfl <;> linarith
    ext t; fin_cases t <;> assumption)
  obtain ⟨g, hg, hm⟩ := (Finset.univ.filter fun l => o * p z 0 < o * p l 0).exists_min_image (fun l => o * step5 χ n m col τ s p l 0) ⟨e, by simpa using H.xe⟩
  have pg : o * p z 0 < o * p g 0 := by simpa using hg
  have hm : ∀ l, o * p z 0 < o * p l 0 → o * step5 χ n m col τ s p g 0 ≤ o * step5 χ n m col τ s p l 0 := fun l hl => hm l (by simpa using hl)
  obtain ⟨h, oh⟩ := exists_outer injq z ho
  have qh := (right e H.xe).trans_le (oh.le e)
  have ph := old h qh
  have gh : g ≠ h := fun h' => G.he (diff f e xf H.xe (le_antisymm
    ((oh.le f).trans (by rw [← h']; exact hm e H.xe)) ((oh.le e).trans (by rw [← h']; exact hm f xf))))
  have qg := right g pg
  obtain ⟨-, lt, hD⟩ := H.drop hχ hp hb hs hL injq ho hd hz gh pg ph oh (low g qg) (low h qh)
  obtain ⟨a, ha⟩ := H.lft
  have hc : ∀ l, l ≠ z → step5 χ n m col τ s p l 0 ≠ step5 χ n m col τ s p z 0 := fun l h1 h2 => by
    rcases way l h1 with h3 | h3
    · have := left l h3; rw [h2] at this; exact lt_irrefl _ this
    · have := right l h3; rw [h2] at this; exact lt_irrefl _ this
  have three : ∀ l, o * step5 χ n m col τ s p z 0 < o * step5 χ n m col τ s p l 0 → l = b ∨ l = e ∨ l = i := fun l hl => H.three l (old l hl)
  exact ⟨g, h, _, _, _, ⟨oh, top, fun l hl _ => low l hl, hc, ⟨a, left a ha⟩, three, qg, gh, fun l hl lg => lt_of_le_of_ne (hm l (old l hl)) fun h' => lg (diff g l pg (old l hl) h').symm⟩,
    Or.inl ⟨oh, low h qh, hc, ⟨a, left a ha⟩, three, qg, lt, le_rfl, by linarith, by linarith, by linarith, Or.inr ⟨rfl, rfl⟩⟩, by linarith, by linarith [low h qh], hD⟩

/-! ## When `z` moves again: one end alone on top -/

/-- One end is alone on top: `f` is the end of a side and everybody else is lower. -/
def SixGoalPassingAlone (p : Config n) (f : Fin n) : Prop := (∃ o : ℝ, (o = 1 ∨ o = -1) ∧ Outer o p f) ∧ ∀ l, l ≠ f → p l 1 < p f 1

theorem SixGoalPassingAlone.top {f : Fin n} (A : SixGoalPassingAlone p f) (l : Fin n) : p l 1 ≤ p f 1 := by
  by_cases h : l = f
  · rw [h]
  · exact (A.2 l h).le

/-- **With one end alone on top no end goes inwards**, for every number of robots. -/
theorem SixGoalPassingAlone.stays {f : Fin n} (A : SixGoalPassingAlone p f) (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ¬ Level p)
    (ho : o = 1 ∨ o = -1) : ¬ FiveLosses.DepartsAt o p (step5 χ n m col τ s p) := by
  rintro ⟨e', he', hlt⟩
  obtain ⟨c, r, G⟩ := fiveGoal_go hχ hp hb hs hL ho he' hlt
  have ef : e' = f := by
    by_contra hne
    exact absurd (G.top f) (not_le.2 (A.2 e' hne))
  have h1 := G.ce
  have h2 := G.lc
  rw [ef] at h1 h2
  exact (A.2 c h1).ne h2

/-- An end on the top level that does not go inwards is alone on top after the round, if everybody else is lower, up to one robot that sinks. -/
theorem sixGoalPassing_alone {f : Fin n} (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ¬ Level p) (hL' : ¬ Level (step5 χ n m col τ s p))
    (ho : o = 1 ∨ o = -1) (hf : Outer o p f) (top : ∀ l, p l 1 ≤ p f 1) (low : ∀ l, l ≠ f → p l 1 < p f 1 ∨ step5 χ n m col τ s p l 1 < p f 1)
    (hd : ¬ FiveLosses.DepartsAt o p (step5 χ n m col τ s p)) : SixGoalPassingAlone (step5 χ n m col τ s p) f := by
  have R := round5 (col := col) hχ hp (σ := τ) hs
  obtain ⟨of, xf⟩ := sixGoal_outer R hb ho hf hd
  have lf : step5 χ n m col τ s p f 1 = p f 1 := by
    rcases R.top o f ho hb hf (fun ⟨j, h⟩ => not_le.2 h (top j)) with h' | ⟨-, h'⟩ | ⟨h', -⟩
    · rw [h']
    · exact h'
    · linarith
  refine ⟨⟨o, ho, of⟩, fun l h => ?_⟩
  rw [lf]
  exact (low l h).elim (fun h' => sixGoalDrops_low hχ hp hb hs hL hL' ho top of hf lf h h') id

theorem SixGoalPassingAlone.next {f : Fin n} (A : SixGoalPassingAlone p f) (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ¬ Level p)
    (hL' : ¬ Level (step5 χ n m col τ s p)) : SixGoalPassingAlone (step5 χ n m col τ s p) f := by
  obtain ⟨o, ho, hf⟩ := A.1
  exact sixGoalPassing_alone hχ hp hb hs hL hL' ho hf A.top (fun l h => Or.inl (A.2 l h)) (A.stays hχ hp hb hs hL ho)

/-- **`z` moves in the state**, and the other end does not go inwards in this round: then an end was on the level of `z`, and it is alone on top now.  On the other side only the end may be on the level of `z` before. -/
theorem SixGoalPassingIn.moved (H : SixGoalPassingIn o p h z g b e i) (N : SixGoalPassingNum o P D F p h z g b e i) (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ¬ Level p) (hL' : ¬ Level (step5 χ n m col τ s p)) (ho : o = 1 ∨ o = -1) (lf : ∀ l, o * p l 0 < o * p z 0 → p l 1 = p z 1 → Outer (-o) p l)
    (hz : step5 χ n m col τ s p z ≠ p z) (hd : ¬ FiveLosses.DepartsAt (-o) p (step5 χ n m col τ s p)) : ∃ f, SixGoalPassingAlone (step5 χ n m col τ s p) f := by
  have R := round5 (col := col) hχ hp (σ := τ) hs
  obtain ⟨S, w, wz, lw⟩ : FiveFirstPairSunk p z (step5 χ n m col τ s p z) ∧ ∃ w, w ≠ z ∧ p w 1 = p z 1 := by
    obtain ⟨a, ha⟩ := H.lft
    have hσ : z ∈ τ := by by_contra h'; exact hz (R.idle z h')
    obtain ⟨c, hc⟩ := exists_outer hp z (fiveInside_neg ho)
    obtain ⟨n1, n2⟩ := fiveGoal_mid (j := z) ho H.he hc (fun h' => by have := H.xh; rw [← h'] at this; exact lt_irrefl _ this) fun h' => by rw [h'] at ha; linarith [hc.le a]
    obtain ⟨a, c, K, ⟨h', -⟩ | ⟨h', h2⟩⟩ := fiveGoal_high (fiveGoal_turn (col := col) hχ hp hb hs n1 n2 hσ ho) H.top
    · exact absurd h' hz
    · exact ⟨h', h2.elim (fun h2 => ⟨a, K.na, h2.symm⟩) fun h2 => ⟨c, K.nb, h2.symm⟩⟩
  -- who is on the level of `z` is an end
  have ends : ∀ l, l ≠ z → p l 1 = p z 1 → l = h ∨ Outer (-o) p l := fun l h1 h2 => by
    rcases lt_or_gt_of_ne (show o * p l 0 ≠ o * p z 0 from fun h => H.hc l h1 (by rcases ho with rfl | rfl <;> linarith)) with h3 | h3
    · exact Or.inr (lf l h3 h2)
    · by_contra hno
      exact (H.low l h3 fun h => hno (Or.inl h)).ne h2
  have one : ∀ l, l ≠ w → l ≠ z → p l 1 < p z 1 := fun l h1 h2 => by
    refine lt_of_le_of_ne (H.top l) fun h3 => ?_
    rcases ends l h2 h3 with h4 | h4 <;> rcases ends w wz lw with h5 | h5
    · exact h1 (h4.trans h5.symm)
    · rw [h4] at h1 h3
      exact hL (fiveGoal_level ho H.he h5 h1.symm (fun j => by rw [h3]; exact H.top j) (lw.trans h3.symm))
    · rw [h5] at h1 lw
      exact hL (fiveGoal_level ho H.he h4 h1 (fun j => by rw [lw]; exact H.top j) (h3.trans lw.symm))
    · exact h1 (outer_unique h4 h5)
  have low : ∀ l, l ≠ w → p l 1 < p w 1 ∨ step5 χ n m col τ s p l 1 < p w 1 := fun l h1 => by
    rw [lw]
    by_cases h2 : l = z
    · rw [h2]; exact Or.inr S.1
    · exact Or.inl (one l h1 h2)
  have top : ∀ l, p l 1 ≤ p w 1 := fun l => by rw [lw]; exact H.top l
  rcases ends w wz lw with h5 | h5
  · exact ⟨w, sixGoalPassing_alone hχ hp hb hs hL hL' ho (h5 ▸ H.he) top low (H.stays N hχ hp hb hs hL ho)⟩
  · exact ⟨w, sixGoalPassing_alone hχ hp hb hs hL hL' (fiveInside_neg ho) h5 top low hd⟩

/-- As long as `z` rests, only the end of the other side comes to the level of `z` there. -/
theorem SixGoalPassingIn.other (H : SixGoalPassingIn o p h z g b e i) (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ¬ Level p)
    (ho : o = 1 ∨ o = -1) (lf : ∀ l, o * p l 0 < o * p z 0 → p l 1 = p z 1 → Outer (-o) p l) (hz : step5 χ n m col τ s p z = p z) (hl : o * step5 χ n m col τ s p l 0 < o * step5 χ n m col τ s p z 0)
    (ll : step5 χ n m col τ s p l 1 = step5 χ n m col τ s p z 1) : Outer (-o) (step5 χ n m col τ s p) l := by
  have R := round5 (col := col) hχ hp (σ := τ) hs
  rw [hz] at hl ll
  have hl0 : o * p l 0 < o * p z 0 := by
    linarith [sixGoalDrops_back (l := l) (τ := τ) (col := col) hχ hp hb hs H.top (fiveInside_neg ho) hz H.hc (by linarith)]
  obtain ⟨f, hf⟩ := exists_outer hp z (fiveInside_neg ho)
  have hlf : l = f := by
    by_contra hne
    obtain ⟨n1, n2⟩ := fiveGoal_mid ho H.he hf (fun h' => by rw [h'] at hl0; exact lt_asymm hl0 H.xh) hne
    rcases sixGoal_inner (τ := τ) (col := col) hχ hp hb hs H.top n1 n2 with h' | h'
    · rw [h'] at ll
      exact hne (outer_unique (lf l hl0 ll) hf)
    · exact h'.ne ll
  rw [hlf] at ll ⊢
  refine (sixGoal_outer R hb (fiveInside_neg ho) hf ?_).1
  rintro ⟨f', hf', hlt⟩
  obtain rfl := outer_unique hf' hf
  linarith [(sixGoalFewRounds_leaves hχ hp hb hs hL (fiveInside_neg ho) hf hlt).2, H.top f']

end State

/-! ## Runs -/

section Runs

variable {n m T d : ℕ} {col : Fin n → Fin m} {o : ℝ} {b e i z : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n}

/-- **Nobody passes the robot next to `z`, and nobody goes inwards on this side, until `z` moves again or the ends are level.**  The end `e` of the side goes inwards in round `d`, `z` drops in this round, and after it
nobody is higher than `z` and the robots further out than `z` are lower.  Then there are robots `g`, `h` such that in every later round `h` is the end and `g` is strictly closer to `z` than every other robot of the side.
No hypothesis on the rounds after `d + 1`, other than that `z` rests and the ends are not level. -/
theorem sixGoalPassing_window (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c d)) (ho : o = 1 ∨ o = -1) (H : SixGoalSteepIn m o (c d) e z b i)
    (hd : FiveLosses.DepartsAt o (c d) (c (d + 1))) (hz : c (d + 1) z ≠ c d z) (top : ∀ l, c (d + 1) l 1 ≤ c (d + 1) z 1)
    (low : ∀ l, o * c (d + 1) z 0 < o * c (d + 1) l 0 → c (d + 1) l 1 < c (d + 1) z 1)
    (rz : ∀ k, d + 1 ≤ k → k < T → c k z = c (d + 1) z) (hL : ∀ k, d ≤ k → k < T → ¬ Level (c k)) :
    ∃ g h, ∀ k, d + 1 ≤ k → k < T → SixGoalPassingIn o (c k) h z g b e i ∧ ¬ FiveLosses.DepartsAt o (c k) (c (k + 1)) := by
  have hB := run_broad hχ hr hb
  rcases Nat.lt_or_ge (d + 1) T with dT | dT
  swap
  · exact ⟨z, z, fun k h1 h2 => by omega⟩
  obtain ⟨g, h, P, D, F, I, N, P0, hF, hD⟩ : ∃ g h P D F, SixGoalPassingIn o (c (d + 1)) h z g b e i ∧ SixGoalPassingNum o P D F (c (d + 1)) h z g b e i ∧ 0 < P ∧ 4 * P ≤ F ∧
      (D + P / 3) ^ 2 < 2 * P / 3 * (F - 2 * P / 3) := by
    have injq := hr.inj (d + 1)
    obtain ⟨s, hs, es⟩ := hr.step d
    rw [es] at injq hd hz top low ⊢
    exact sixGoalPassing_start H hχ (hr.inj d) hb hs (hL d le_rfl (by omega)) injq ho hd hz top low
  have key : ∀ k, d + 1 ≤ k → k < T → SixGoalPassingIn o (c k) h z g b e i ∧ SixGoalPassingNum o P D F (c k) h z g b e i := by
    intro k h1
    induction k, h1 using Nat.le_induction with
    | base => exact fun _ => ⟨I, N⟩
    | succ k h1 ih =>
      intro h2
      have hz' : c (k + 1) z = c k z := by rw [rz (k + 1) (by omega) h2, rz k h1 (by omega)]
      obtain ⟨I, N⟩ := ih (by omega)
      obtain ⟨s, hs, es⟩ := hr.step k
      rw [es] at hz' ⊢
      exact I.next N P0 hF hD hχ (hr.inj k) (hB k (by omega)) hs (hL k (by omega) (by omega)) ho hz'
  refine ⟨g, h, fun k h1 h2 => ?_⟩
  obtain ⟨I, N⟩ := key k h1 h2
  obtain ⟨s, hs, es⟩ := hr.step k
  rw [es]
  exact ⟨I, I.stays N hχ (hr.inj k) (hB k (by omega)) hs (hL k (by omega) h2) ho⟩

/-- **After a climb: at most one departure of a side at the level of `z`, and none at the next one.**  In round `r` the end `e` climbs to the lone top robot `z`, with at most three robots on its side; in round `d` it goes
inwards for the first time, and `z` drops.  If then nobody is higher than `z` and the robots further out than `z` are lower, nobody goes inwards on this side until `z` moves again or the ends are level. -/
theorem sixGoalPassing_next {r : ℕ} (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r)) (ho : o = 1 ∨ o = -1) (he : Outer o (c r) e) (xe : o * c r z 0 < o * c r e 0)
    (lone : ∀ l, l ≠ z → c r l 1 < c r z 1) (hc : ∀ l, l ≠ z → c r l 0 ≠ c r z 0) (lft : ∃ a, o * c r a 0 < o * c r z 0) (three : ∀ l, o * c r z 0 < o * c r l 0 → l = b ∨ l = e ∨ l = i)
    (up : c (r + 1) e 1 = c r z 1) (rd : r < d) (rest : ∀ k, r ≤ k → k ≤ d → c k z = c r z) (first : ∀ k, r < k → k < d → ¬ FiveLosses.DepartsAt o (c k) (c (k + 1)))
    (hd : FiveLosses.DepartsAt o (c d) (c (d + 1))) (hz : c (d + 1) z ≠ c d z) (top : ∀ l, c (d + 1) l 1 ≤ c (d + 1) z 1)
    (low : ∀ l, o * c (d + 1) z 0 < o * c (d + 1) l 0 → c (d + 1) l 1 < c (d + 1) z 1)
    (dT : d < T) (rz : ∀ k, d + 1 ≤ k → k < T → c k z = c (d + 1) z) (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k)) :
    ∀ k, d + 1 ≤ k → k < T → ¬ FiveLosses.DepartsAt o (c k) (c (k + 1)) := by
  have H := (sixGoalSteep_circle hχ hr hb ho he xe lone hc lft three up rd rest (fun k h1 h2 => hL k h1 (by omega)) first).1
  obtain ⟨g, h, hw⟩ := sixGoalPassing_window hχ hr (run_broad hχ hr hb d rd.le) ho H hd hz top low rz fun k h1 h2 => hL k (by omega) h2
  exact fun k h1 h2 => (hw k h1 h2).2

/-- **The same side goes inwards again only after the other side did, together with a drop of `z`.**  The end `e` of the side `o` goes inwards in round `d`, `z` drops in this round and is the lone top robot again.  If in
every later round before `T` in which the other end goes inwards `z` rests, then nobody goes inwards on the side `o` in the rounds from `d + 1` to `T`, as long as the ends are not level.  `z` may move in these rounds. -/
theorem sixGoalPassing_turns (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c d)) (ho : o = 1 ∨ o = -1) (H : SixGoalSteepIn m o (c d) e z b i)
    (hd : FiveLosses.DepartsAt o (c d) (c (d + 1))) (hz : c (d + 1) z ≠ c d z) (lone : ∀ l, l ≠ z → c (d + 1) l 1 < c (d + 1) z 1)
    (turn : ∀ k, d + 1 ≤ k → k + 1 < T → FiveLosses.DepartsAt (-o) (c k) (c (k + 1)) → c (k + 1) z = c k z) (hL : ∀ k, d ≤ k → k < T → ¬ Level (c k)) :
    ∀ k, d + 1 ≤ k → k < T → ¬ FiveLosses.DepartsAt o (c k) (c (k + 1)) := by
  have hB := run_broad hχ hr hb
  intro k0 k1 k2
  obtain ⟨g, h, P, D, F, I, N, P0, hF, hD⟩ : ∃ g h P D F, SixGoalPassingIn o (c (d + 1)) h z g b e i ∧ SixGoalPassingNum o P D F (c (d + 1)) h z g b e i ∧ 0 < P ∧ 4 * P ≤ F ∧
      (D + P / 3) ^ 2 < 2 * P / 3 * (F - 2 * P / 3) := by
    have injq := hr.inj (d + 1)
    obtain ⟨s, hs, es⟩ := hr.step d
    rw [es] at injq hd hz lone ⊢
    refine sixGoalPassing_start H hχ (hr.inj d) hb hs (hL d le_rfl (by omega)) injq ho hd hz (fun l => ?_) fun l hl => lone l fun h => by rw [h] at hl; exact lt_irrefl _ hl
    by_cases h : l = z
    · rw [h]
    · exact (lone l h).le
  have key : ∀ k, d + 1 ≤ k → k < T → (SixGoalPassingIn o (c k) h z g b e i ∧ SixGoalPassingNum o P D F (c k) h z g b e i ∧
      ∀ l, o * c k l 0 < o * c k z 0 → c k l 1 = c k z 1 → Outer (-o) (c k) l) ∨ ∃ f, SixGoalPassingAlone (c k) f := by
    intro k h1
    induction k, h1 using Nat.le_induction with
    | base => exact fun _ => Or.inl ⟨I, N, fun l hl h' => absurd h' (lone l fun h => by rw [h] at hl; exact lt_irrefl _ hl).ne⟩
    | succ k h1 ih =>
      intro h2
      have hq := hL (k + 1) (by omega) h2
      have tk := turn k h1 h2
      have hk := hL k (by omega) (by omega)
      have ih := ih (by omega)
      obtain ⟨s, hs, es⟩ := hr.step k
      rw [es] at hq tk ⊢
      rcases ih with ⟨I, N, lf⟩ | ⟨f, A⟩
      · by_cases hz' : step5 χ n m col (σ k) s (c k) z = c k z
        · obtain ⟨I', N'⟩ := I.next N P0 hF hD hχ (hr.inj k) (hB k (by omega)) hs hk ho hz'
          exact Or.inl ⟨I', N', fun l hl ll => I.other hχ (hr.inj k) (hB k (by omega)) hs hk ho lf hz' hl ll⟩
        · exact Or.inr (I.moved N hχ (hr.inj k) (hB k (by omega)) hs hk hq ho lf hz' fun h => hz' (tk h))
      · exact Or.inr ⟨f, A.next hχ (hr.inj k) (hB k (by omega)) hs hk hq⟩
  obtain ⟨s, hs, es⟩ := hr.step k0
  rw [es]
  rcases key k0 k1 k2 with ⟨I, N, -⟩ | ⟨f, A⟩
  · exact I.stays N hχ (hr.inj k0) (hB k0 (by omega)) hs (hL k0 (by omega) k2) ho
  · exact A.stays hχ (hr.inj k0) (hB k0 (by omega)) hs (hL k0 (by omega) k2) ho

end Runs

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalPassing
