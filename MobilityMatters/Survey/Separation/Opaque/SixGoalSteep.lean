module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalDrops

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): six robots, a steep robot next to the lone top robot

Hub task #7452 (continues #7447, `Opaque/SixGoalDrops.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for
[Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the ends that go inside belong to Lemma 3, pp. 18-19).
**`SixGoalFewRoundsLevels χ 6 5` is proved for every start (`sixGoalTwoTops_levels`, in `SixGoalTwoTops`), so level ends follow within 180 epochs from every start of six robots (`sixGoalTwoTops_level`); `Goal3` for six robots stays OPEN.**  Proved here is a part, for a side with at most three robots and a lone top robot
`z`: when the end `e` of the side has climbed to `z`, it goes inwards only if every other robot of the side is exactly on the circle over `z` and `e`; and if `z` drops in that round and is the lone top robot
again, nobody goes inwards on this side at the next level, **if** the robot next to `z` stays the same and all others stay lower than `z` until the next end has climbed (`near`, `low`, `old` of `sixGoalSteep_next`,
not derived here).  So under these hypotheses a steep robot next to `z` gives no additional levels.  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not results.  `Outer o p e`: `e` is the end of
the side `o` (`1` or `-1`).  `Broad p`: not all robots are in one column.  `Level p`: the ends are level.  `FiveLosses.DepartsAt o p q`: the end of the side `o` goes inwards in this round.
"Round" as a hypothesis means: `Chooser χ`, distinct positions, `Broad`, and every robot has its view as it is or turned over (`s i = ±1`).  "On the side" means: strictly further out than `z`.
"Lone" means: every other robot is lower than `z` and in another column, and somebody is on the other side of `z`.  "Steep" means: on or outside the circle over `z` and the end that has climbed.
The *heir place* (`SixGoalSteepAt`) is the place of the circle over `z` and `e` where `e` must see a robot in order to go inwards.
`SixGoalSteepIn m o p e z b i` is the state after a climb: `e` is the end and on the level of `z`, all others are lower, nobody is in the column of `z`, somebody is on the other side, only `b`, `e`, `i` are on the
side (they may coincide), and if one of them other than `e` is on the heir place, then those nearer to `z` are in the closed disc over `z` and `e`.  Nothing is asked of a steep robot otherwise.

| source | Lean name | status |
|---|---|---|
| p. 23, `Goal3` for six robots in `K` epochs | `FiveCircleFlag.FiveCircleFlagGoal χ 6 K` | OPEN for every `K`, neither proved nor refuted |
| **the ends go inwards at at most five top levels before level ends**, every start | `sixGoalTwoTops_levels` (`SixGoalFewRoundsLevels χ 6 5`, in `SixGoalTwoTops`) | PROVED for `n = 6`, hypothesis: `Chooser χ` (in the definition: `Run`, no level ends) |
| the state after the climb of `e` to the lone robot `z` | `sixGoalSteep_start` | PROVED for every `n`, hypotheses: Round, not `Level` before and after, `z` lone and at rest in this round, `e` the end, only `b`, `e`, `i` on the side, `e` comes to the level of `z` |
| the state lasts | `SixGoalSteepIn.next` | PROVED for every `n`, hypotheses: Round, not `Level` before and after, `z` rests, no departure of this side in this round |
| the same in a run | `sixGoalSteep_window` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, `Broad`, the state at the start; in the window `z` rests, the ends are not level, no departure of this side |
| in the state, `e` goes inwards only if it sees the whole side, and all of it is on the circle | `SixGoalSteepIn.all` | PROVED for every `n`, hypotheses: Round, not `Level` |
| **the first departure after a climb: every other robot of the side is exactly on the circle** | `sixGoalSteep_circle` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, `Broad`; in round `r` `z` is lone, `e` is the end and climbs to the level of `z`, only `b`, `e`, `i` are on the side; until round `d` `z` rests, the ends are not level and nobody of this side has gone inwards |
| after the round of a departure every robot of the side is on the old circle and below its level | `SixGoalSteepIn.leave` | PROVED for every `n`, hypotheses: Round, not `Level`, the state, the departure |
| after a departure with a drop: the numbers for the next disc | `SixGoalSteepIn.drop` | PROVED for every `n`, hypotheses: as before, distinct positions after the round, `z` moves; `g`, `h` two robots that were on the side, `h` the new end, both lower than `z` after the round |
| a low end rests or climbs, outwards by three times the rise; to the level of `z` by three times its distance in width and height | `sixGoalSteep_climb` | PROVED for every `n`, hypotheses: Round, all others lower than `z`, `h` the end and further out than `z`, somebody on the other side |
| the robot next to `z` rests, or sinks while the low end is on its level | `sixGoalSteep_sink` | PROVED for every `n`, hypotheses: Round, all others lower than `z`, only `b`, `e`, `i` on the side, the robot is next to `z` and not in the column of the end |
| one round between the drop and the climb | `SixGoalSteepLow.next` | PROVED for every `n`, hypotheses: Round, not `Level` before and after, the state `SixGoalSteepLow` with its numbers, `z` rests, all others lower than `z`, `g` next to `z` before and after |
| **after a departure and a drop to the old partner `z`: no departure of the same side from round `d + 1` on**; neither `g` nor `h` has to rest | `sixGoalSteep_next` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, `Broad`; `SixGoalSteepIn` in round `d`, the departure in it, `z` moves in it and rests from then on; after it `h` is the end and lower than `z`, nobody is in the column of `z`, somebody is on the other side, whoever is further out than `z` was so before; `g ≠ h` is on the side; as long as `h` is lower than `z`, so are all others; `g` is next to `z` in every round up to the climb of `h`, this round included; no level ends from `d` on |
| the state exists with a robot outside the disc, six robots | `sixGoalSteep_example` | PROVED (a state, not a run) |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The answer to the first question: a steep robot, three robots on the side

*At how many levels can `e` go inwards?*  In this class: at the level of a climb `e` can go inwards only with the whole side on the circle, and after a drop to `z` as in `sixGoalSteep_next` not at the next level.
The handoff of #7447 guessed, by hand, that one fixed steep robot can stay outside for as many levels as the start is steep, so that `K` would depend on the start.  For this class the guess is wrong:
staying outside prevents the departures.  This neither gives a `K` for all starts nor refutes one.

1. *Why.*  `e` goes inwards only if it sees a robot on the heir place and sees nobody off the circle.  A climb lands at least four times as far out, so just after it the heir place is empty.
   It is reached only by a long move along the circle, and who makes a long move sees nobody off the circle.  The robot nearer to `z` is in sight of the mover, so it is on the circle too.
2. *Before the drop.*  In the round of the departure the robots of the side rest or move along the old circle, and `e` lands on it.  So all are on the old circle after the round.
3. *After the drop.*  `z` comes closer by less than a third of its distance to anybody.  The next end `h` moves outwards by three times what it rises, so the next circle is at least four times as wide as `h` is
   far, plus three times its depth.  This puts the robot `g` next to `z` strictly inside, with room for one step of a third.
4. *Between the drop and the climb.*  `g` sinks only when `h` is on its level.  After this `g` is lower than `h` for good, so it sinks at most once.  With `g` strictly inside, `sixGoalDrops_window` applies.

## What replaces the hypotheses of `sixGoalDrops_after`

The hypotheses that `b` and `h` rest until the climb are gone, and the rounds between the drop and the climb are covered too.  Also gone is that `e` saw `b`.  In
their place are other hypotheses, not weaker in every respect: the state `SixGoalSteepIn` in the round of the departure (so at most three robots on the side then), and in all rounds up to the climb the robot
next to `z` is the same robot `g` (it may move) and everybody but `z` is lower than `z`.

## The search before the proof

A scratch program in Python (four seeds of 50 seconds, about 4 CPU-minutes; NOT exact: 1500 bits, two numbers count as equal when they agree to many digits; the free places of the program are samples), six robots.
It ran about 30000 runs, 12856 of them from fresh starts, the others continued from an archive.  Starts: `z` alone on top, `e` on its level, `b` on the circle, on places of the program, or outside, other
robots hidden behind robots; and starts with the heir place taken and `b` outside.  No run had departures at two top levels before level ends.  With three robots on the side and an empty heir place at the start,
each of the 145 departures had the whole side on the circle.  With the heir place taken at the start and `b` outside there were departures, at the first level only: such a start is not the result of a climb, and
the field `fix` of `SixGoalSteepIn` excludes it.  With four robots on the side a few departures had a robot of the side off the circle.  This is evidence, not a proof.

## NOT FORMALISED here, in one list

* `SixGoalFewRoundsLevels χ 6 K` for `K < 5`, or `Goal3` for six robots.  Proved elsewhere: `SixGoalFewRoundsLevels χ 6 5` (`sixGoalTwoTops_levels`, in `SixGoalTwoTops`) and level ends within 180 epochs from every start (`sixGoalTwoTops_level`).
* Four robots on the side: the search shows departures with a robot of the side off the circle, so `sixGoalSteep_circle` is not expected to hold there.
* A drop after which another robot is on top, or two robots are.
* Another robot passes `g` between the drop and the climb, or the other end climbs first.
* What happens after `z` moves once more, and departures of the two sides in turn.
* A start with the heir place taken and a robot outside the disc: a departure at the first level is possible (search only).
-/


namespace MobilityMatters.Survey.Separation.Opaque.SixGoalSteep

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

noncomputable section

open Classical

/-! ## The arithmetic of a drop -/

section Numbers

/-- The product of a place that is at most a third off, against the bound at two thirds. -/
theorem sixGoalSteep_spread {P D L x d : ℝ} (P0 : 0 < P) (hL : 4 * P ≤ L) (h : (D + P / 3) ^ 2 < 2 * P / 3 * (L - 2 * P / 3)) (h1 : 2 * P / 3 ≤ x) (h2 : x ≤ 4 * P / 3)
    (d0 : 0 ≤ d) (h3 : d ≤ D + P / 3) : d ^ 2 < x * (L - x) := by
  have a1 : d ^ 2 ≤ (D + P / 3) ^ 2 := pow_le_pow_left₀ d0 h3 2
  have a2 := mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ L - x - 2 * P / 3 by linarith)
  nlinarith

/-- **A robot of the old circle next to `z`**: `x`, `a` are the distances of its column and of that of the next end from the old column of `z`, `p`, `q` their depths, `W` the old
width; `z` goes by `u` to the side and by `v` down.  Even after one sinking step the robot is strictly inside the next disc. -/
theorem sixGoalSteep_near {W a x u v p q : ℝ} (xa : x ≤ a) (aW : a ≤ W) (ha : W < 2 * a) (hp : p ^ 2 = x * (W - x)) (hq : q ^ 2 = a * (W - a)) (q0 : 0 ≤ q)
    (u1 : 3 * u < x) (v0 : 0 < v) (v1 : 3 * v < x) (vp : v < p) :
    (p - v + (x - u) / 3) ^ 2 < 2 * (x - u) / 3 * (4 * (a - u) + 3 * (q - v) - 2 * (x - u) / 3) := by
  have hP : 2 * x < 3 * (x - u) := by linarith
  have P0 : 0 < x - u := by linarith
  have q1 : W - a ≤ q := by
    by_contra h
    have := mul_self_lt_mul_self q0 (not_le.1 h)
    nlinarith
  have p1 : p ≤ W / 2 := by
    by_contra h
    have h := not_le.1 h
    nlinarith [sq_nonneg (x - W / 2)]
  have d1 : (p - v) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have d2 : p ^ 2 ≤ 3 / 2 * (x - u) * (W - x) := by rw [hp]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have key : 0 < (x - u) * (8 / 3 * (a - x) + 2 * (q - v) - 2 / 3 * (p - v) + 19 / 9 * (x - u) - 3 / 2 * (W - x)) := mul_pos P0 (by linarith)
  nlinarith

/-- **The same for the end that went inwards**, which is in its half of the old disc. -/
theorem sixGoalSteep_inner {W a x u v p q : ℝ} (W0 : 0 < W) (hx : W < 2 * x) (xa : x ≤ a) (aW : a ≤ W) (hp : p ^ 2 = x * (W - x)) (hq : q ^ 2 = a * (W - a)) (q0 : 0 ≤ q)
    (u1 : 3 * u < a) (u2 : 4 * u < W) (v0 : 0 < v) (v1 : 3 * v < a) (vp : v < p) (vq : v < q) :
    (p - v + (x - u) / 3) ^ 2 < 2 * (x - u) / 3 * (4 * (a - u) + 3 * (q - v) - 2 * (x - u) / 3) := by
  have P0 : W / 4 < x - u := by linarith
  have q1 : q ≤ W / 2 := by
    by_contra h
    have h := not_le.1 h
    nlinarith [sq_nonneg (a - W / 2)]
  have q2 : 2 * a * (W - a) ≤ W * q := by nlinarith
  have p1 : p ≤ W / 2 := by
    by_contra h
    have h := not_le.1 h
    nlinarith [sq_nonneg (x - W / 2)]
  have d1 : (p - v) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have key : x * (W - x) < (x - u) * (8 / 3 * (a - x) + 2 * (q - v) - 2 / 3 * (W / 2 - v) + 19 / 9 * (x - u)) := by
    by_cases ha : 3 * W ≤ 4 * a
    · have b1 : 0 < 8 / 3 * (a - x) - 2 / 3 * (W / 2 - v) + 19 / 9 * (x - u) := by linarith
      have b2 := mul_pos (sub_pos.2 P0) b1
      have b3 := mul_pos (show 0 < x - u by linarith) (sub_pos.2 vq)
      nlinarith [mul_pos (sub_pos.2 hx) W0, mul_pos (sub_pos.2 u2) W0, mul_nonneg (sub_nonneg.2 xa) W0.le]
    · have ha := not_le.1 ha
      nlinarith [mul_pos (sub_pos.2 hx) W0, mul_pos (sub_pos.2 u1) W0, mul_nonneg (sub_nonneg.2 xa) W0.le, mul_pos (sub_pos.2 v1) W0, mul_pos (sub_pos.2 ha) W0]
  have key2 := mul_nonneg (show 0 ≤ x - u by linarith) (sub_nonneg.2 p1)
  nlinarith

end Numbers

/-! ## One round, every number of robots -/

section Round

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o : ℝ} {b e f g h i j k l w z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ} {A B y : P}

/-- `y` is the heir place of the side `o` over the level ends `A` (on the side `o`) and `B`: `FivePairRoundsHeir` for places. -/
def SixGoalSteepAt (m : ℕ) (o : ℝ) (A B y : P) : Prop :=
  o * y 0 = (o * A 0 + o * B 0) / 2 + (o * A 0 - o * B 0) / 2 * Real.cos (brk m) ∧ y 1 = A 1 - (o * A 0 - o * B 0) / 2 * Real.sin (brk m)

/-- Three different members of a set of at most three are all of it. -/
theorem sixGoalSteep_third {S : Fin n → Prop} (T : ∀ l, S l → l = b ∨ l = e ∨ l = i) (hj : S j) (hk : S k) (hl : S l) (hw : S w) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    w = j ∨ w = k ∨ w = l := by
  rcases T j hj with h1 | h1 | h1 <;> rcases T k hk with h2 | h2 | h2 <;> rcases T l hl with h3 | h3 | h3 <;> rcases T w hw with h4 | h4 | h4 <;> simp_all

/-- Who hides a robot of a further column is between the two in the columns. -/
theorem sixGoalSteep_hider (hp : Function.Injective p) (jl : o * p j 0 < o * p l 0) (h : ¬ SeesOpaque p j l) :
    ∃ k, k ≠ j ∧ k ≠ l ∧ o * p j 0 < o * p k 0 ∧ o * p k 0 < o * p l 0 ∧ SeesOpaque p j k ∧ StageInside.Between p j k l := by
  obtain ⟨k, k1, k2, hB, sk⟩ := StageInside.nearest hp h
  obtain ⟨t, t0, t1, e0, -⟩ := id hB
  have e : o * p k 0 = o * p j 0 + t * (o * p l 0 - o * p j 0) := by rw [e0]; ring
  have a1 := mul_pos t0 (sub_pos.2 jl)
  have a2 := mul_pos (sub_pos.2 t1) (sub_pos.2 jl)
  exact ⟨k, k1, k2, by linarith, by linarith, sk, hB⟩

/-- A heir place is on the circle, below the ends. -/
theorem sixGoalSteep_circ (hm : 0 < m) (hBA : o * B 0 < o * A 0) (H : SixGoalSteepAt m o A B y) :
    (A 1 - y 1) ^ 2 = (o * y 0 - o * B 0) * (o * A 0 - o * y 0) ∧ y 1 < A 1 := by
  obtain ⟨h1, h2⟩ := H
  obtain ⟨-, s0, -⟩ := fiveNextPair_cos hm
  have h3 := Real.sin_sq_add_cos_sq (brk m)
  have h4 := mul_pos (show 0 < (o * A 0 - o * B 0) / 2 by linarith) s0
  refine ⟨?_, by linarith⟩
  rw [h1, h2]
  linear_combination ((o * A 0 - o * B 0) / 2) ^ 2 * h3

/-- A heir place is a rational point, so no short step ends there. -/
theorem sixGoalSteep_rat (hm : 0 < m) (ho : o = 1 ∨ o = -1) (hl : A 1 = B 1) (hBA : o * B 0 < o * A 0) (H : SixGoalSteepAt m o A B y) :
    (B 0 < A 0 ∧ RatPt B A y) ∨ (A 0 < B 0 ∧ RatPt A B y) := by
  obtain ⟨hC, hlt⟩ := sixGoalSteep_circ hm hBA H
  have hD := (fiveGoal_circ ho hl hBA).2 hC
  have hM : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hr : (((1 / 2 - 1 / (4 * m) : ℚ)) : ℝ) * Real.pi = brk m := by unfold brk; push_cast; field_simp
  rcases ho with rfl | rfl
  · have hab : B 0 < A 0 := by linarith
    refine Or.inl ⟨hab, FourRise.ratPt_of hab ((FiveEndlessRun.fiveEndlessRun_circ_swap hl).1 hD) (by rw [← hl]; exact hlt) (r := 1 / 2 - 1 / (4 * m)) ?_⟩
    rw [hr]; unfold Program.unit; simp only
    rw [div_eq_iff (radius_pos' hab).ne', H.2, hl]; unfold radius; rw [abs_of_pos (by linarith)]; ring
  · have hab : A 0 < B 0 := by linarith
    refine Or.inr ⟨hab, FourRise.ratPt_of hab hD hlt (r := 1 / 2 - 1 / (4 * m)) ?_⟩
    rw [hr]; unfold Program.unit; simp only
    rw [div_eq_iff (radius_pos' hab).ne', H.2]; unfold radius; rw [abs_of_pos (by linarith)]; ring

/-- After an end went four times as far out nobody of the old columns is on the new heir place. -/
theorem sixGoalSteep_none (hm : 0 < m) {E : ℝ} (h0 : o * B 0 < E) (h4 : 4 * (E - o * B 0) ≤ o * A 0 - o * B 0) (hy : o * y 0 ≤ E) : ¬ SixGoalSteepAt m o A B y := fun ⟨h1, _⟩ => by
  have := mul_pos (show 0 < (o * A 0 - o * B 0) / 2 by linarith) (fiveNextPair_cos hm).1
  linarith

/-- **One lone top robot `z` between the ends, the end `e` of the side `o` on its level, at most three robots `b`, `e`, `i` further out than `z` on this side**, and whoever is on this side
closer to `z` than a robot on the heir place is in the closed disc over `z` and `e`.  Nothing is asked of how steep a robot is. -/
structure SixGoalSteepIn (m : ℕ) (o : ℝ) (p : Config n) (e z b i : Fin n) : Prop where
  he : Outer o p e
  xe : o * p z 0 < o * p e 0
  le : p e 1 = p z 1
  low : ∀ l, l ≠ z → l ≠ e → p l 1 < p z 1
  hc : ∀ l, l ≠ z → p l 0 ≠ p z 0
  lft : ∃ a, o * p a 0 < o * p z 0
  three : ∀ l, o * p z 0 < o * p l 0 → l = b ∨ l = e ∨ l = i
  fix : ∀ h l, h ≠ e → l ≠ e → o * p z 0 < o * p l 0 → o * p l 0 < o * p h 0 → SixGoalSteepAt m o (p e) (p z) (p h) →
    (p z 1 - p l 1) ^ 2 ≤ (o * p l 0 - o * p z 0) * (o * p e 0 - o * p l 0)

theorem SixGoalSteepIn.top (H : SixGoalSteepIn m o p e z b i) (l : Fin n) : p l 1 ≤ p z 1 := by
  by_cases h1 : l = z
  · rw [h1]
  by_cases h2 : l = e
  · rw [h2, H.le]
  exact (H.low l h1 h2).le

theorem SixGoalSteepIn.inner (H : SixGoalSteepIn m o p e z b i) (l : Fin n) (h : l ≠ e) : o * p l 0 < o * p e 0 := fiveGoal_strict H.he (fun j => (H.top j).trans H.le.ge) h

theorem SixGoalSteepIn.ne (H : SixGoalSteepIn m o p e z b i) : z ≠ e := fun h => by
  have h1 := H.xe
  rw [h] at h1; exact lt_irrefl _ h1

theorem SixGoalSteepIn.mid (H : SixGoalSteepIn m o p e z b i) (hp : Function.Injective p) (ho : o = 1 ∨ o = -1) (hl : o * p z 0 < o * p l 0) (le : l ≠ e) :
    ¬ Outer 1 p l ∧ ¬ Outer (-1) p l := by
  obtain ⟨f, hf⟩ := exists_outer hp z (fiveInside_neg ho)
  exact fiveGoal_mid ho H.he hf le fun h => by rw [h] at hl; linarith [hf.le z]

/-- Two robots of the side see each other. -/
theorem SixGoalSteepIn.sees (H : SixGoalSteepIn m o p e z b i) (hp : Function.Injective p) (hj : o * p z 0 < o * p j 0) (jl : o * p j 0 < o * p l 0) (le : l ≠ e) : SeesOpaque p j l := by
  by_contra h
  obtain ⟨k, k1, k2, x1, x2, -⟩ := sixGoalSteep_hider hp jl h
  have jl' : j ≠ l := fun h => by rw [h] at jl; exact lt_irrefl _ jl
  rcases sixGoalSteep_third H.three hj (hj.trans jl) (hj.trans x1) H.xe jl' k1.symm k2.symm with h' | h' | h'
  · have := H.inner l le; rw [h'] at this; linarith
  · exact le h'.symm
  · have := H.inner l le; rw [h'] at this; linarith

/-- The outer one of two robots of the side sees the end. -/
theorem SixGoalSteepIn.seesEnd (H : SixGoalSteepIn m o p e z b i) (hp : Function.Injective p) (hl : o * p z 0 < o * p l 0) (lj : o * p l 0 < o * p j 0) (je : j ≠ e) : SeesOpaque p j e := by
  by_contra h
  have xj := H.inner j je
  obtain ⟨k, k1, k2, x1, x2, -⟩ := sixGoalSteep_hider hp xj h
  rcases sixGoalSteep_third H.three hl (hl.trans lj) ((hl.trans lj).trans x1) H.xe (fun h => by rw [h] at lj; exact lt_irrefl _ lj) (fun h => by rw [h] at lj; linarith) k1.symm
    with h' | h' | h'
  · rw [h'] at xj; linarith
  · exact je h'.symm
  · exact k2 h'.symm

/-- **The robots next to `z` rest.** -/
theorem SixGoalSteepIn.rest (H : SixGoalSteepIn m o p e z b i) (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (ho : o = 1 ∨ o = -1)
    (hj : o * p z 0 < o * p j 0) (je : j ≠ e) (near : ∀ l, l ≠ e → o * p z 0 < o * p l 0 → o * p j 0 ≤ o * p l 0) : step5 χ n m col τ s p j = p j := by
  obtain ⟨n1, n2⟩ := H.mid hp ho hj je
  refine sixGoalDrops_rest hχ hp hb hs ho H.he H.le H.low H.hc H.lft n1 n2 hj (fun l hl => ?_) fun l l' h1 h2 h3 h4 => ?_
  · by_cases le : l = e
    · rw [le]; exact (H.inner j je).le
    · exact near l le hl
  · rcases sixGoalSteep_third H.three hj H.xe (hj.trans h1) (hj.trans h2) je (fun h => by rw [h] at h1; exact lt_irrefl _ h1) h3.symm with h | h | h
    · rw [h] at h2; exact absurd h2 (lt_irrefl _)
    · exact absurd h h4
    · exact h.symm

/-- A circle over two level robots, one of them the end `e`, is the circle over `z` and `e`. -/
theorem SixGoalSteepIn.on (H : SixGoalSteepIn m o p e z b i) (ho : o = 1 ∨ o = -1) (hac : p j 1 = p k 1) (xac : p j 0 < p k 0) (ea : e = j ∨ e = k) (y : P) (hy : OnCirc (p j) (p k) y) :
    (p z 1 - y 1) ^ 2 = (o * y 0 - o * p z 0) * (o * p e 0 - o * y 0) := by
  rcases ea with h | h
  · have hc : k = z := by
      by_contra hne
      refine (H.low k hne fun h' => ?_).ne (by rw [← hac, ← h, H.le])
      rw [← h, h'] at xac; exact lt_irrefl _ xac
    rw [← h, hc] at hy
    rw [← H.le]; exact (fiveGoal_circ ho H.le H.xe).1 hy
  · have ha : j = z := by
      by_contra hne
      refine (H.low j hne fun h' => ?_).ne (by rw [hac, ← h, H.le])
      rw [← h, h'] at xac; exact lt_irrefl _ xac
    rw [← h, ha] at hy
    rw [← H.le]; exact (fiveGoal_circ ho H.le H.xe).1 ((FiveEndlessRun.fiveEndlessRun_circ_swap H.le.symm).1 hy)

/-- **Where a robot of the side goes that has another one, `l`, between itself and `z`**, for every choice: it rests; or it makes a short step, never to the heir place; or it goes along the
circle, and then `l` is on this circle.  So a robot `l` outside the disc, however steep, keeps the others off the heir place. -/
theorem SixGoalSteepIn.move (H : SixGoalSteepIn m o p e z b i) (hχ : Chooser χ) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1) (ho : o = 1 ∨ o = -1)
    (hl : o * p z 0 < o * p l 0) (lj : o * p l 0 < o * p j 0) (je : j ≠ e) :
    step5 χ n m col τ s p j = p j ∨ (FiveFarBrief p j (step5 χ n m col τ s p j) ∧ ¬ SixGoalSteepAt m o (p e) (p z) (step5 χ n m col τ s p j)) ∨
      ((p z 1 - p l 1) ^ 2 = (o * p l 0 - o * p z 0) * (o * p e 0 - o * p l 0) ∧
        (p z 1 - step5 χ n m col τ s p j 1) ^ 2 = (o * step5 χ n m col τ s p j 0 - o * p z 0) * (o * p e 0 - o * step5 χ n m col τ s p j 0)) := by
  have hm : 0 < m := Fin.pos (col j)
  have hj := hl.trans lj
  have xj := H.inner j je
  have jz : j ≠ z := fun h => by rw [h] at hj; exact lt_irrefl _ hj
  have lj' : l ≠ j := fun h => by rw [h] at lj; exact lt_irrefl _ lj
  have se := H.seesEnd hp hl lj je
  have sl := StageInside.sees_symm (H.sees hp hl lj je)
  have K := kind_step (col := col) (τ := τ) hχ hp hs j
  generalize step5 χ n m col τ s p j = x at K ⊢
  rcases K with K | ⟨K, -⟩ | ⟨K, -⟩ | ⟨-, K1, -, -, -, K3, -⟩ | ⟨a, c, hac, xac, hi, si, hlow, hx, -⟩
  · exact Or.inl K
  · exfalso
    rcases ho with rfl | rfl
    · rcases K z jz.symm with h | ⟨h, -⟩ <;> linarith
    · rcases K e je.symm with h | ⟨h, -⟩ <;> linarith
  · exfalso
    rcases ho with rfl | rfl
    · rcases K e je.symm with h | ⟨h, -⟩ <;> linarith
    · rcases K z jz.symm with h | ⟨h, -⟩ <;> linarith
  · refine Or.inr (Or.inl ⟨K1, fun hA => ?_⟩)
    have lz := (H.low j jz je).ne'
    rcases sixGoalSteep_rat hm ho H.le H.xe hA with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact K3 z e H.le.symm h1 (Or.inl lz) h2
    · exact K3 e z H.le h1 (Or.inl (by rw [H.le]; exact lz)) h2
  · refine Or.inr (Or.inr ?_)
    have ea : e = a ∨ e = c := by
      by_contra hno
      obtain ⟨n1, n2⟩ := not_or.1 hno
      have := hlow e (mem_bod.2 ⟨n1, n2, si e je.symm se⟩)
      rw [H.le] at this
      exact absurd (H.top a) (not_le.2 this)
    have on := H.on ho hac xac ea
    exact ⟨on _ (si l lj' sl), on _ hx⟩

/-- **When the end goes inwards, its whole side is on the circle and in its sight**, for every number of robots. -/
theorem SixGoalSteepIn.all (H : SixGoalSteepIn m o p e z b i) (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ¬ Level p)
    (ho : o = 1 ∨ o = -1) (hd : FiveLosses.DepartsAt o p (step5 χ n m col τ s p)) : ∃ h, FiveGoalGo m o p e z h (step5 χ n m col τ s p e) ∧ o * p z 0 < o * p h 0 ∧
      ∀ l, l ≠ e → o * p z 0 < o * p l 0 → SeesOpaque p e l ∧ (p z 1 - p l 1) ^ 2 = (o * p l 0 - o * p z 0) * (o * p e 0 - o * p l 0) := by
  obtain ⟨e', he', hlt⟩ := hd
  obtain rfl := outer_unique he' H.he
  obtain ⟨c, h, G⟩ := fiveGoal_go hχ hp hb hs hL ho he' hlt
  have cz : c = z := by
    by_contra hne
    exact (H.low c hne G.ce).ne (G.lc.trans H.le)
  rw [cz] at G
  have hm : 0 < m := Fin.pos (col e')
  have hA : SixGoalSteepAt m o (p e') (p z) (p h) := G.heir
  have xh : o * p z 0 < o * p h 0 := by linarith [G.x1, G.x2, G.xc]
  refine ⟨h, G, xh, fun l le hl => ?_⟩
  have sl : SeesOpaque p e' l := by
    by_contra hno
    have xl := H.inner l le
    obtain ⟨k, k1, k2, x1, x2, sk, hB⟩ := sixGoalSteep_hider (o := -o) hp (by linarith) hno
    have hk : o * p z 0 < o * p k 0 := by linarith
    have hhk : h = k := by
      by_contra hne
      by_cases hhl : h = l
      · -- the heir place is on the circle and `k` hides it, so `k` is strictly inside
        have ck := G.circ k k1 sk
        obtain ⟨ch, -⟩ := sixGoalSteep_circ hm H.xe hA
        obtain ⟨t, t0, t1, e0, e1⟩ := hB
        rw [← hhl] at e0 e1 xl
        have e0' : o * p k 0 = o * p e' 0 + t * (o * p h 0 - o * p e' 0) := by rw [e0]; ring
        rw [e0', e1] at ck
        nlinarith [mul_pos (mul_pos t0 (sub_pos.2 t1)) (mul_pos (sub_pos.2 xl) (sub_pos.2 xl)), mul_nonneg (mul_pos t0 (sub_pos.2 t1)).le (sq_nonneg (p h 1 - p e' 1))]
      · rcases sixGoalSteep_third H.three hk hl xh H.xe k2 (Ne.symm hne) (Ne.symm hhl) with h' | h' | h'
        · exact k1 h'.symm
        · exact le h'.symm
        · exact G.he h'.symm
    have cl := H.fix h l G.he le hl (by rw [hhk]; linarith) hA
    have ck := G.circ k k1 sk
    obtain ⟨t, t0, t1, e0, e1⟩ := hB
    have e0' : o * p k 0 = o * p e' 0 + t * (o * p l 0 - o * p e' 0) := by rw [e0]; ring
    rw [e0', e1] at ck
    rw [← H.le] at cl
    nlinarith [mul_pos (mul_pos t0 (sub_pos.2 t1)) (mul_pos (sub_pos.2 xl) (sub_pos.2 xl)), mul_nonneg (mul_pos t0 (sub_pos.2 t1)).le (sq_nonneg (p l 1 - p e' 1)), mul_nonneg t0.le (sub_nonneg.2 cl)]
  exact ⟨sl, by rw [← H.le]; exact G.circ l le sl⟩

/-- **The end rests, or goes at least four times as far out**, if it does not go inwards and there is somebody else on its side. -/
theorem SixGoalSteepIn.wide (H : SixGoalSteepIn m o p e z b i) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (ho : o = 1 ∨ o = -1)
    (hd : ¬ FiveLosses.DepartsAt o p (step5 χ n m col τ s p)) (hl : o * p z 0 < o * p l 0) (le : l ≠ e) :
    step5 χ n m col τ s p e = p e ∨ 4 * (o * p e 0 - o * p z 0) ≤ o * step5 χ n m col τ s p e 0 - o * p z 0 := by
  have lz : l ≠ z := fun h => by rw [h] at hl; exact lt_irrefl _ hl
  rcases fiveFourWhole_turn (χ := χ) (m := m) (col := col) (τ := τ) hp hb ho H.he le hs with h | ⟨-, h⟩ | ⟨-, h⟩
  · exact Or.inl h
  · exact absurd ⟨e, H.he, h⟩ hd
  right
  have sz : SeesOpaque p e z := by
    by_contra hno
    obtain ⟨k, k1, k2, -, -, -, t, -, -, -, e1⟩ := sixGoalSteep_hider (o := -o) hp (by linarith [H.xe]) hno
    exact (H.low k k2 k1).ne (by rw [e1, H.le]; ring)
  obtain ⟨k, ke, sk, t, t0, -, -, e1⟩ := Distinct.exists_sees hp le
  have kz : k ≠ z := fun h => by
    rw [h, H.le, sub_self] at e1
    have := mul_pos t0 (sub_pos.2 (H.low l lz le))
    linarith
  have h1 := h z k H.ne ke kz.symm sz sk
  have h2 : o * p e 0 - o * p z 0 ≤ |p e 0 - p z 0| := by
    rcases ho with rfl | rfl
    · linarith [le_abs_self (p e 0 - p z 0)]
    · linarith [neg_abs_le (p e 0 - p z 0)]
  linarith [abs_nonneg (p e 1 - p z 1)]

/-- **The state lasts** while `z` rests, the end does not go inwards and the ends are not level, for every number of robots. -/
theorem SixGoalSteepIn.next (H : SixGoalSteepIn m o p e z b i) (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ¬ Level p)
    (hL' : ¬ Level (step5 χ n m col τ s p)) (ho : o = 1 ∨ o = -1) (hz : step5 χ n m col τ s p z = p z) (hd : ¬ FiveLosses.DepartsAt o p (step5 χ n m col τ s p)) :
    SixGoalSteepIn m o (step5 χ n m col τ s p) e z b i := by
  have hm : 0 < m := Fin.pos (col e)
  have R := round5 (col := col) hχ hp (σ := τ) hs
  have top := H.top
  obtain ⟨oe, xe⟩ := sixGoal_outer R hb ho H.he hd
  have le' : step5 χ n m col τ s p e 1 = p z 1 := by
    rw [← H.le]
    rcases R.top o e ho hb H.he (fun ⟨j, h⟩ => not_le.2 h (by rw [H.le]; exact top j)) with h | ⟨-, h⟩ | ⟨h, -⟩
    · rw [h]
    · exact h
    · linarith
  have side : ∀ l, o * p z 0 < o * p l 0 → o * p z 0 < o * step5 χ n m col τ s p l 0 := fun l => sixGoal_side hχ hp hb hs top ho
  have side' : ∀ l, o * p l 0 < o * p z 0 → o * step5 χ n m col τ s p l 0 < o * p z 0 := fun l hl => by
    linarith [sixGoal_side (τ := τ) (col := col) hχ hp hb hs top (fiveInside_neg ho) (show -o * p z 0 < -o * p l 0 by linarith)]
  have back : ∀ l, o * p z 0 < o * step5 χ n m col τ s p l 0 → o * p z 0 < o * p l 0 := fun l => sixGoalDrops_back hχ hp hb hs top ho hz H.hc
  refine ⟨oe, by rw [hz]; exact H.xe.trans_le xe, by rw [hz]; exact le', fun l h1 h2 => ?_, fun l h1 => ?_, ?_, fun l hl => ?_, fun h l he le hl lh hA => ?_⟩
  · rw [hz]; exact sixGoalDrops_low hχ hp hb hs hL hL' ho top oe H.he le' h2 (H.low l h1 h2)
  · rw [hz]; intro h
    have h3 : o * p l 0 ≠ o * p z 0 := fun h => H.hc l h1 (by rcases ho with rfl | rfl <;> linarith)
    rcases lt_or_gt_of_ne h3 with h3 | h3
    · have := side' l h3; rw [h] at this; exact lt_irrefl _ this
    · have := side l h3; rw [h] at this; exact lt_irrefl _ this
  · obtain ⟨a, ha⟩ := H.lft
    exact ⟨a, by rw [hz]; exact side' a ha⟩
  · rw [hz] at hl; exact H.three l (back l hl)
  · rw [hz] at hl hA ⊢
    have pl := back l hl
    have ph := back h (hl.trans lh)
    have hhl : h ≠ l := fun h' => by rw [h'] at lh; exact lt_irrefl _ lh
    obtain ⟨n1, n2⟩ := H.mid hp ho ph he
    rcases H.wide hp hb hs ho hd ph he with re | far
    swap
    · exact absurd hA (sixGoalSteep_none hm H.xe far (sixGoal_within R n1 n2 ho H.he))
    rw [re] at hA ⊢
    have others : ∀ k, k ≠ e → o * p z 0 < o * p k 0 → k = h ∨ k = l := fun k ke hk => by
      rcases sixGoalSteep_third H.three ph pl H.xe hk hhl he le with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
      · exact absurd h' ke
    rcases lt_trichotomy (o * p l 0) (o * p h 0) with hlt | heq | hgt
    · -- `l` is next to `z` and rests
      have rl : step5 χ n m col τ s p l = p l := H.rest hχ hp hb hs ho pl le fun k ke hk => by
        rcases others k ke hk with h' | h' <;> rw [h']
        exact hlt.le
      rw [rl]
      rcases H.move (col := col) (τ := τ) hχ hp hs ho pl hlt he with h' | ⟨-, h'⟩ | ⟨h', -⟩
      · rw [h'] at hA
        exact H.fix h l he le pl hlt hA
      · exact absurd hA h'
      · exact h'.le
    · have rl : step5 χ n m col τ s p l = p l := H.rest hχ hp hb hs ho pl le fun k ke hk => by
        rcases others k ke hk with h' | h' <;> rw [h']
        exact heq.le
      have rh : step5 χ n m col τ s p h = p h := H.rest hχ hp hb hs ho ph he fun k ke hk => by
        rcases others k ke hk with h' | h' <;> rw [h']
        exact heq.ge
      rw [rl, rh, heq] at lh; exact absurd lh (lt_irrefl _)
    · have rh : step5 χ n m col τ s p h = p h := H.rest hχ hp hb hs ho ph he fun k ke hk => by
        rcases others k ke hk with h' | h' <;> rw [h']
        exact hgt.le
      rw [rh] at lh
      rcases H.move (col := col) (τ := τ) hχ hp hs ho ph hgt le with h' | ⟨h', -⟩ | ⟨-, h'⟩
      · rw [h'] at lh; linarith
      · have hne : p h 0 ≠ p l 0 := fun h => by rw [h] at hgt; exact lt_irrefl _ hgt
        linarith [(fiveGoal_abs (fiveInside_neg ho) (h' h hne) (by linarith)).1]
      · exact h'.le

/-- **The state holds as soon as an end has climbed to a lone top robot `z`**, for every number of robots, however steep the robot next to `z` is. -/
theorem sixGoalSteep_start (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ¬ Level p) (hL' : ¬ Level (step5 χ n m col τ s p))
    (ho : o = 1 ∨ o = -1) (he : Outer o p e) (xe : o * p z 0 < o * p e 0) (low : ∀ l, l ≠ z → p l 1 < p z 1) (hc : ∀ l, l ≠ z → p l 0 ≠ p z 0) (lft : ∃ a, o * p a 0 < o * p z 0)
    (three : ∀ l, o * p z 0 < o * p l 0 → l = b ∨ l = e ∨ l = i) (up : step5 χ n m col τ s p e 1 = p z 1) (hz : step5 χ n m col τ s p z = p z) :
    SixGoalSteepIn m o (step5 χ n m col τ s p) e z b i := by
  have hm : 0 < m := Fin.pos (col e)
  have R := round5 (col := col) hχ hp (σ := τ) hs
  have ez : e ≠ z := fun h => by rw [h] at xe; exact lt_irrefl _ xe
  have top : ∀ l, p l 1 ≤ p z 1 := fun l => by
    by_cases h : l = z
    · rw [h]
    · exact (low l h).le
  have nodep : ¬ FiveLosses.DepartsAt o p (step5 χ n m col τ s p) := fun ⟨e', he', hlt⟩ => by
    obtain rfl := outer_unique he' he
    exact absurd ((sixGoalFewRounds_leaves hχ hp hb hs hL ho he' hlt).1 z) (not_le.2 (low e' ez))
  obtain ⟨oe, xe'⟩ := sixGoal_outer R hb ho he nodep
  have back : ∀ l, o * p z 0 < o * step5 χ n m col τ s p l 0 → o * p z 0 < o * p l 0 := fun l => sixGoalDrops_back hχ hp hb hs top ho hz hc
  refine ⟨oe, by rw [hz]; exact xe.trans_le xe', by rw [hz]; exact up, fun l h1 h2 => ?_, fun l h1 => ?_, ?_, fun l hl => ?_, fun h l he' le hl lh hA => ?_⟩
  · rw [hz]; exact sixGoalDrops_low hχ hp hb hs hL hL' ho top oe he up h2 (low l h1)
  · rw [hz]; intro h
    have h3 : o * p l 0 ≠ o * p z 0 := fun h => hc l h1 (by rcases ho with rfl | rfl <;> linarith)
    rcases lt_or_gt_of_ne h3 with h3 | h3
    · have := sixGoal_side (τ := τ) (col := col) hχ hp hb hs top (fiveInside_neg ho) (show -o * p z 0 < -o * p l 0 by linarith)
      rw [h] at this; exact lt_irrefl _ this
    · have := sixGoal_side (τ := τ) (col := col) hχ hp hb hs top ho h3
      rw [h] at this; exact lt_irrefl _ this
  · obtain ⟨a, ha⟩ := lft
    exact ⟨a, by rw [hz]; linarith [sixGoal_side (τ := τ) (col := col) hχ hp hb hs top (fiveInside_neg ho) (show -o * p z 0 < -o * p a 0 by linarith)]⟩
  · rw [hz] at hl; exact three l (back l hl)
  · exfalso
    rw [hz] at hl hA
    have ph := back h (hl.trans lh)
    obtain ⟨f, hf⟩ := exists_outer hp z (fiveInside_neg ho)
    obtain ⟨n1, n2⟩ := fiveGoal_mid ho he hf he' fun h' => by rw [h'] at ph; linarith [hf.le z]
    exact sixGoalSteep_none hm xe (sixGoalDrops_far hχ hp hb hs ho he low ez he' ph up) (sixGoal_within R n1 n2 ho he) hA

/-- A sinking step, measured along the side. -/
theorem sixGoalSteep_sunk (ho : o = 1 ∨ o = -1) (S : FiveFirstPairSunk p j y) (h : o * p j 0 < o * p k 0) :
    3 * (o * y 0 - o * p j 0) < o * p k 0 - o * p j 0 ∧ 3 * (o * p j 0 - o * y 0) < o * p k 0 - o * p j 0 ∧ 3 * (p j 1 - y 1) < o * p k 0 - o * p j 0 := by
  obtain ⟨h1, h2⟩ := S.2 k fun e => by rw [e] at h; exact lt_irrefl _ h
  have h3 := fiveGoal_abs ho h1 h
  have h4 : |p k 0 - p j 0| = o * p k 0 - o * p j 0 := by
    rcases ho with rfl | rfl
    · rw [abs_of_pos (by linarith)]; ring
    · rw [abs_of_neg (by linarith)]; ring
  rw [h4] at h2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **The round in which the end goes inwards**: every robot of the side, the end included, ends it on the old circle; the end in its half of the disc, every other one not closer to `z`
than some robot of the side was. -/
theorem SixGoalSteepIn.leave (H : SixGoalSteepIn m o p e z b i) (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ¬ Level p)
    (ho : o = 1 ∨ o = -1) (hd : FiveLosses.DepartsAt o p (step5 χ n m col τ s p)) (hl : o * p z 0 < o * p l 0) :
    (p z 1 - step5 χ n m col τ s p l 1) ^ 2 = (o * step5 χ n m col τ s p l 0 - o * p z 0) * (o * p e 0 - o * step5 χ n m col τ s p l 0) ∧ step5 χ n m col τ s p l 1 < p z 1 ∧
      (l = e → o * p z 0 + o * p e 0 < 2 * (o * step5 χ n m col τ s p l 0)) ∧ (l ≠ e → ∃ r, o * p z 0 < o * p r 0 ∧ o * p r 0 ≤ o * step5 χ n m col τ s p l 0) := by
  obtain ⟨h, G, xh, hall⟩ := H.all hχ hp hb hs hL ho hd
  by_cases le : l = e
  · subst le
    have x1 := G.x1
    have x2 := G.x2
    have xhe := H.inner h G.he
    have ze := H.ne
    refine ⟨?_, ?_, fun _ => by linarith, fun h' => absurd rfl h'⟩
    swap
    · linarith [G.dep, G.xc, H.le]
    have K := kind_step (col := col) (τ := τ) hχ hp hs l
    generalize step5 χ n m col τ s p l = x at K x1 x2 ⊢
    rcases K with K | ⟨K, K0⟩ | ⟨K, K0⟩ | ⟨-, K1, -, -, -, -, -⟩ | ⟨a, c, hac, xac, hi, si, hlow, hx, -⟩
    · rw [K] at x2; linarith
    · exfalso
      rcases ho with rfl | rfl
      · rcases K z ze with h | ⟨h, -⟩ <;> linarith
      · linarith
    · exfalso
      rcases ho with rfl | rfl
      · linarith
      · rcases K z ze with h | ⟨h, -⟩ <;> linarith
    · exfalso
      have := (fiveGoal_abs (fiveInside_neg ho) (K1 h fun h' => by rw [h'] at xhe; exact lt_irrefl _ xhe) (by linarith)).1
      linarith
    · refine H.on ho hac xac ?_ _ hx
      by_contra hno
      obtain ⟨n1, n2⟩ := not_or.1 hno
      have := hlow l (mem_bod.2 ⟨n1, n2, hi⟩)
      rw [H.le] at this
      exact absurd (H.top a) (not_le.2 this)
  obtain ⟨-, cl⟩ := hall l le hl
  have lz : l ≠ z := fun h => by rw [h] at hl; exact lt_irrefl _ hl
  have ll := H.low l lz le
  have rested : step5 χ n m col τ s p l = p l → (p z 1 - step5 χ n m col τ s p l 1) ^ 2 = (o * step5 χ n m col τ s p l 0 - o * p z 0) * (o * p e 0 - o * step5 χ n m col τ s p l 0) ∧
      step5 χ n m col τ s p l 1 < p z 1 ∧ (l = e → o * p z 0 + o * p e 0 < 2 * (o * step5 χ n m col τ s p l 0)) ∧
      (l ≠ e → ∃ r, o * p z 0 < o * p r 0 ∧ o * p r 0 ≤ o * step5 χ n m col τ s p l 0) := fun h => by
    rw [h]; exact ⟨cl, ll, fun h' => absurd h' le, fun _ => ⟨l, hl, le_rfl⟩⟩
  by_cases hex : ∃ k, k ≠ e ∧ o * p z 0 < o * p k 0 ∧ o * p k 0 < o * p l 0
  swap
  · exact rested (H.rest hχ hp hb hs ho hl le fun k ke hk => not_lt.1 fun h' => hex ⟨k, ke, hk, h'⟩)
  obtain ⟨k, ke, hk, kl⟩ := hex
  by_cases hσ : l ∈ τ
  swap
  · exact rested (ite_eq_right hσ)
  have hkl : k ≠ l := fun h => by rw [h] at kl; exact lt_irrefl _ kl
  have sk := StageInside.sees_symm (H.sees hp hk kl le)
  have se := H.seesEnd hp hk kl le
  have xl := H.inner l le
  have sh : l = h ∨ SeesOpaque p l h := by
    rcases sixGoalSteep_third H.three hk hl H.xe xh hkl ke le with h' | h' | h'
    · rw [h']; exact Or.inr sk
    · exact Or.inl h'.symm
    · exact absurd h' G.he
  obtain ⟨n1, n2⟩ := H.mid hp ho hl le
  obtain ⟨a, c, K, hK⟩ := fiveGoal_turn (col := col) hχ hp hb hs n1 n2 hσ ho
  have ce : c = e := fiveGoal_hull_outer K H.he (Ne.symm le) se
  rw [ce] at K hK
  rcases hK with ⟨-, -, h1⟩ | ⟨-, -, h1⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [H.le] at h1; exact absurd h1 ll.ne
  · have := h1 e (Ne.symm le) se
    rw [H.le] at this; exact absurd ll (not_lt.2 this)
  · exact rested h1
  have az : a = z := by
    by_contra hne
    refine (H.low a hne fun h' => ?_).ne (h1.trans H.le)
    rw [h'] at K
    rcases K.left k hkl sk with h2 | ⟨h2, -⟩
    · linarith
    · rw [h2] at kl; linarith
  rw [az] at K
  rcases fiveGoal_arc (col := col) (τ := τ) hχ hp hs n1 n2 ho K H.le.symm hl xl (by rw [H.le]; exact ll) (by rw [H.le]; exact cl) G.heir sh with h1 | ⟨h1, h2, h3⟩
  · exact rested h1
  · rw [H.le] at h1 h2
    refine ⟨h1, h2, fun h' => absurd h' le, fun _ => ⟨k, hk, ?_⟩⟩
    linarith [(fiveGoal_abs (fiveInside_neg ho) (h3 k fun h => by rw [h] at kl; exact lt_irrefl _ kl) (by linarith)).1]

/-- **A climb pays for its height, for a side only**: the end `h` of the side `o` of a top robot `z`, whose side is lower than `z` (`low`), rests or goes up, outwards by at least three times the rise; and to the level of
`z` only by three times its distance from `z` in width and height together.  `sixGoalSteep_climb` and `sixGoalPassing_climb` are applications. -/
theorem sixGoalSteep_climbTop (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (ho : o = 1 ∨ o = -1) (he : Outer o p h)
    (xh : o * p z 0 < o * p h 0) (top : ∀ l, p l 1 ≤ p z 1) (low : ∀ l, o * p z 0 < o * p l 0 → p l 1 < p z 1) (lft : ∃ a, o * p a 0 < o * p z 0) :
    step5 χ n m col τ s p h = p h ∨ (p h 1 < step5 χ n m col τ s p h 1 ∧ o * p h 0 + 3 * (step5 χ n m col τ s p h 1 - p h 1) ≤ o * step5 χ n m col τ s p h 0 ∧
      (step5 χ n m col τ s p h 1 = p z 1 → 4 * (o * p h 0 - o * p z 0) + 3 * (p z 1 - p h 1) ≤ o * step5 χ n m col τ s p h 0 - o * p z 0)) := by
  have R := round5 (col := col) hχ hp (σ := τ) hs
  by_cases hσ : h ∈ τ
  swap
  · exact Or.inl (R.idle h hσ)
  have hz : z ≠ h := fun h' => by rw [h'] at xh; exact lt_irrefl _ xh
  have lh := low h xh
  obtain ⟨c0, ⟨j, c1, c2⟩, -⟩ := R.climb o h ho hb he hσ ⟨z, lh⟩
  rw [← c2] at c1
  rcases fiveFourWhole_turn (χ := χ) (m := m) (col := col) (τ := τ) hp hb ho he hz hs with h1 | ⟨-, h1⟩ | ⟨⟨y, hy, h1⟩, h2⟩
  · exact Or.inl h1
  · exact absurd h1 (lt_asymm c0)
  right
  have yh : y ≠ h := fun h' => by rw [h1, h'] at c1; exact lt_irrefl _ c1
  have sy := (hy.resolve_left yh).2
  obtain ⟨a, ha⟩ := lft
  obtain ⟨k, kh, ky, sk⟩ : ∃ k, k ≠ h ∧ k ≠ y ∧ SeesOpaque p h k := by
    obtain ⟨k, k1, k2, t, t0, -, e0, e1⟩ := Distinct.exists_sees hp hz
    obtain ⟨k', k1', k2', t', t0', -, e0', e1'⟩ := Distinct.exists_sees hp (show a ≠ h from fun h' => by rw [h'] at ha; exact lt_asymm ha xh)
    by_cases h3 : k = y
    swap
    · exact ⟨k, k1, h3, k2⟩
    by_cases h4 : k' = y
    swap
    · exact ⟨k', k1', h4, k2'⟩
    exfalso
    rw [h3] at e0 e1
    rw [h4] at e0' e1'
    have f0 : t * (o * p h 0 - o * p z 0) = t' * (o * p h 0 - o * p a 0) := by linear_combination o * e0 - o * e0'
    have f1 : t * (p z 1 - p h 1) = t' * (p a 1 - p h 1) := by linarith
    have g0 : t' < t := by
      by_contra hno
      nlinarith [mul_pos t0' (sub_pos.2 ha), mul_nonneg (sub_nonneg.2 (not_lt.1 hno)) (sub_pos.2 xh).le]
    nlinarith [mul_nonneg t0'.le (sub_nonneg.2 (top a)), mul_pos (sub_pos.2 g0) (sub_pos.2 lh)]
  have h3 := h2 y k yh kh (Ne.symm ky) sy sk
  have h4 := neg_abs_le (p h 1 - p y 1)
  refine ⟨c1, by rw [h1]; linarith [abs_nonneg (p h 0 - p y 0)], fun h5 => ?_⟩
  have y1 : p y 1 = p z 1 := h1.symm.trans h5
  have yz : o * p y 0 ≤ o * p z 0 := not_lt.1 fun h' => (low y h').ne y1
  have h6 : o * p h 0 - o * p y 0 ≤ |p h 0 - p y 0| := by
    rcases ho with rfl | rfl
    · linarith [le_abs_self (p h 0 - p y 0)]
    · linarith [neg_abs_le (p h 0 - p y 0)]
  rw [y1] at h3 h4
  linarith

/-- **A climb pays for its height**: the end `h` of a side of a lone top robot `z`, with everybody else lower than `z`, rests or goes up, outwards by at least three times the rise; and to the level of
`z` only by three times its distance from `z` in width and height together. -/
theorem sixGoalSteep_climb (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (ho : o = 1 ∨ o = -1) (he : Outer o p h)
    (xh : o * p z 0 < o * p h 0) (low : ∀ l, l ≠ z → p l 1 < p z 1) (lft : ∃ a, o * p a 0 < o * p z 0) :
    step5 χ n m col τ s p h = p h ∨ (p h 1 < step5 χ n m col τ s p h 1 ∧ o * p h 0 + 3 * (step5 χ n m col τ s p h 1 - p h 1) ≤ o * step5 χ n m col τ s p h 0 ∧
      (step5 χ n m col τ s p h 1 = p z 1 → 4 * (o * p h 0 - o * p z 0) + 3 * (p z 1 - p h 1) ≤ o * step5 χ n m col τ s p h 0 - o * p z 0)) :=
  sixGoalSteep_climbTop hχ hp hb hs ho he xh (fun l => by
    rcases eq_or_ne l z with rfl | h'
    · exact le_rfl
    · exact (low l h').le) (fun l hl => low l fun h' => by rw [h'] at hl; exact lt_irrefl _ hl) lft

/-- **The common part of the two sinking lemmas**: the robot `g` next to the top robot `z` rests, or sinks and the end `h` is on its level.  What is left to the caller is the last case of `fiveGoal_turn` (`last`): `g` is below the
common level of its two ends `a`, `c`, and sees nobody else so high. -/
theorem sixGoalSteep_sinkCore (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (ho : o = 1 ∨ o = -1) (he : Outer o p h)
    (three : ∀ l, o * p z 0 < o * p l 0 → l = b ∨ l = e ∨ l = i) (xg : o * p z 0 < o * p g 0) (xh : o * p z 0 < o * p h 0) (gh : g ≠ h) (x0 : o * p g 0 < o * p h 0)
    (lg : p g 1 < p z 1) (n1 : ¬ Outer 1 p g) (n2 : ¬ Outer (-1) p g) (hσ : g ∈ τ) (sz : SeesOpaque p g z)
    (last : ∀ a c, FiveGoalHull o p g a c → o * p z 0 < o * p c 0 → p a 1 = p c 1 → (∀ y, y ≠ g → SeesOpaque p g y → y = a ∨ y = c ∨ p y 1 < p a 1) → False) :
    step5 χ n m col τ s p g = p g ∨ (FiveFirstPairSunk p g (step5 χ n m col τ s p g) ∧ p h 1 = p g 1) := by
  have gz : g ≠ z := fun h' => by rw [h'] at xg; exact lt_irrefl _ xg
  -- a robot further out is in sight: the end, or who hides it
  obtain ⟨k, kg, sk, xk, hk⟩ : ∃ k, k ≠ g ∧ SeesOpaque p g k ∧ o * p g 0 < o * p k 0 ∧ (k = h ∨ (¬ SeesOpaque p g h ∧ k ≠ h ∧ StageInside.Between p g k h)) := by
    by_cases sh : SeesOpaque p g h
    · exact ⟨h, gh.symm, sh, x0, Or.inl rfl⟩
    · obtain ⟨k, k1, k2, x1, -, sk, hB⟩ := sixGoalSteep_hider hp x0 sh
      exact ⟨k, k1, sk, x1, Or.inr ⟨sh, k2, hB⟩⟩
  obtain ⟨a, c, K, hK⟩ := fiveGoal_turn (col := col) hχ hp hb hs n1 n2 hσ ho
  have xc : o * p k 0 ≤ o * p c 0 := by
    rcases K.right k kg sk with h' | ⟨h', -⟩
    · exact h'.le
    · rw [h']
  rcases hK with ⟨S, -, h1⟩ | ⟨-, -, h1⟩ | ⟨h1, -⟩ | ⟨h1, -, -, h2⟩
  · refine Or.inr ⟨S, ?_⟩
    rcases hk with hk | ⟨sh, kh, hB⟩
    · rw [hk] at sk
      rw [h1, fiveGoal_hull_outer K he gh.symm sk]
    · have ck : c = k := by
        rcases sixGoalSteep_third three xg (xg.trans xk) xh (by linarith : o * p z 0 < o * p c 0) kg.symm gh kh with h' | h' | h'
        · exact absurd h' K.nb
        · exact h'
        · exact absurd (h' ▸ K.sb) sh
      obtain ⟨t, t0, -, -, e1⟩ := hB
      rw [ck] at h1
      have : t * (p h 1 - p g 1) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left t0.ne']
  · exact absurd (h1 z gz.symm sz) (not_le.2 lg)
  · exact Or.inl h1
  · exact (last a c K (by linarith) h1 h2).elim

/-- **The robot `g` next to a lone top robot `z`, with everybody else lower than `z`**: it rests, or it sinks, and then the end `h` of this side is on its level. -/
theorem sixGoalSteep_sink (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (ho : o = 1 ∨ o = -1) (he : Outer o p h)
    (low : ∀ l, l ≠ z → p l 1 < p z 1) (three : ∀ l, o * p z 0 < o * p l 0 → l = b ∨ l = e ∨ l = i)
    (xg : o * p z 0 < o * p g 0) (gh : o * p g 0 < o * p h 0) (near : ∀ l, o * p z 0 < o * p l 0 → o * p g 0 ≤ o * p l 0) :
    step5 χ n m col τ s p g = p g ∨ (FiveFirstPairSunk p g (step5 χ n m col τ s p g) ∧ p h 1 = p g 1) := by
  by_cases hσ : g ∈ τ
  swap
  · exact Or.inl (ite_eq_right hσ)
  have gz : g ≠ z := fun h' => by rw [h'] at xg; exact lt_irrefl _ xg
  have hgh : g ≠ h := fun h' => by rw [h'] at gh; exact lt_irrefl _ gh
  obtain ⟨f, hf⟩ := exists_outer hp z (fiveInside_neg ho)
  obtain ⟨n1, n2⟩ := fiveGoal_mid ho he hf hgh fun h' => by rw [h'] at xg; linarith [hf.le z]
  have sz : SeesOpaque p g z := by
    by_contra hno
    obtain ⟨k, -, -, x1, x2, -⟩ := sixGoalSteep_hider (o := -o) hp (by linarith) hno
    linarith [near k (by linarith)]
  refine sixGoalSteep_sinkCore hχ hp hb hs ho he three xg (xg.trans gh) hgh gh (low g gz) n1 n2 hσ sz fun a c K xc h1 h2 => ?_
  have cz : c ≠ z := fun h' => by rw [h'] at xc; exact lt_irrefl _ xc
  rcases h2 z gz.symm sz with h3 | h3 | h3
  · rw [← h3] at h1; exact (low c cz).ne h1.symm
  · exact cz h3.symm
  · by_cases az : a = z
    · rw [az] at h3; exact lt_irrefl _ h3
    · exact lt_asymm h3 (low a az)

end Round

/-! ## After the end went inwards and `z` dropped -/

section Drop

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o : ℝ} {b e g h i z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- **After the end `e` went inwards and `z` moved in the same round**: `z` is lower and not beyond the next robots `g`, `h` of the side, and the robot `g` next to `z` is so far inside the next disc that a step of
a third of its distance from `z` does not bring it out. -/
theorem SixGoalSteepIn.drop (H : SixGoalSteepIn m o p e z b i) (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ¬ Level p)
    (injq : Function.Injective (step5 χ n m col τ s p)) (ho : o = 1 ∨ o = -1) (hd : FiveLosses.DepartsAt o p (step5 χ n m col τ s p)) (hz : step5 χ n m col τ s p z ≠ p z) (gh : g ≠ h) (pg : o * p z 0 < o * p g 0) (ph : o * p z 0 < o * p h 0)
    (oh : Outer o (step5 χ n m col τ s p) h) (lg : step5 χ n m col τ s p g 1 < step5 χ n m col τ s p z 1) (lh : step5 χ n m col τ s p h 1 < step5 χ n m col τ s p z 1) :
    o * step5 χ n m col τ s p z 0 < o * step5 χ n m col τ s p g 0 ∧ o * step5 χ n m col τ s p g 0 < o * step5 χ n m col τ s p h 0 ∧
    (step5 χ n m col τ s p z 1 - step5 χ n m col τ s p g 1 + (o * step5 χ n m col τ s p g 0 - o * step5 χ n m col τ s p z 0) / 3) ^ 2 <
      2 * (o * step5 χ n m col τ s p g 0 - o * step5 χ n m col τ s p z 0) / 3 * (4 * (o * step5 χ n m col τ s p h 0 - o * step5 χ n m col τ s p z 0) +
        3 * (step5 χ n m col τ s p z 1 - step5 χ n m col τ s p h 1) - 2 * (o * step5 χ n m col τ s p g 0 - o * step5 χ n m col τ s p z 0) / 3) := by
  have R := round5 (col := col) hχ hp (σ := τ) hs
  obtain ⟨f, G, xf, -⟩ := H.all hχ hp hb hs hL ho hd
  have S : FiveFirstPairSunk p z (step5 χ n m col τ s p z) := by
    obtain ⟨a, ha⟩ := H.lft
    have n1 : ¬ Outer o p z := fun h' => by linarith [h'.le e, H.xe]
    have n2 : ¬ Outer (-o) p z := fun h' => by linarith [h'.le a]
    have hσ : z ∈ τ := by by_contra h'; exact hz (R.idle z h')
    obtain ⟨n1, n2⟩ : ¬ Outer 1 p z ∧ ¬ Outer (-1) p z := by
      rcases ho with rfl | rfl
      · exact ⟨n1, n2⟩
      · exact ⟨by simpa using n2, n1⟩
    obtain ⟨-, -, -, ⟨h', -⟩ | ⟨h', -⟩⟩ := fiveGoal_high (fiveGoal_turn (col := col) hχ hp hb hs n1 n2 hσ ho) H.top
    · exact absurd h' hz
    · exact h'
  obtain ⟨g1, g2, g3, g4⟩ := H.leave hχ hp hb hs hL ho hd pg
  obtain ⟨h1, h2, h3, h4⟩ := H.leave hχ hp hb hs hL ho hd ph
  obtain ⟨e1, e2, e3, -⟩ := H.leave hχ hp hb hs hL ho hd H.xe
  have e3 := e3 rfl
  have v0 := S.1
  have hW : o * p f 0 - o * p z 0 < 3 / 4 * (o * p e 0 - o * p z 0) := by
    have := G.heir.1
    unfold fiveFarWidth at this
    have c1 := (fiveFourWhole_cos G.hm).2.1
    have := mul_lt_mul_of_pos_left c1 (show 0 < (o * p e 0 - o * p z 0) / 2 by linarith [H.xe])
    linarith
  obtain ⟨f1, -, -⟩ := sixGoalSteep_sunk ho S xf
  generalize step5 χ n m col τ s p = q at *
  have xgh : o * q g 0 ≤ o * q h 0 := oh.le g
  have xeh : o * q e 0 ≤ o * q h 0 := oh.le e
  have hW' : o * q h 0 ≤ o * p e 0 := by
    by_contra h'
    have h' := not_le.1 h'
    nlinarith [sq_nonneg (p z 1 - q h 1), mul_pos (show 0 < o * q h 0 - o * p z 0 by linarith [H.xe]) (sub_pos.2 h')]
  have lt : o * q g 0 < o * q h 0 := by
    refine lt_of_le_of_ne xgh fun h' => gh (injq ?_)
    rw [h'] at g1
    have : q g 1 = q h 1 := by nlinarith [g1.trans h1.symm]
    have : q g 0 = q h 0 := by rcases ho with rfl | rfl <;> linarith
    ext t; fin_cases t <;> assumption
  have gq : (p z 1 - q g 1) ^ 2 = (o * q g 0 - o * p z 0) * ((o * p e 0 - o * p z 0) - (o * q g 0 - o * p z 0)) := by rw [g1]; ring
  have hq : (p z 1 - q h 1) ^ 2 = (o * q h 0 - o * p z 0) * ((o * p e 0 - o * p z 0) - (o * q h 0 - o * p z 0)) := by rw [h1]; ring
  by_cases ge : g = e
  · obtain ⟨r, r1, r2⟩ := h4 fun h' => gh (ge.trans h'.symm)
    obtain ⟨u1, -, u3⟩ := sixGoalSteep_sunk ho S r1
    have := sixGoalSteep_inner (u := o * q z 0 - o * p z 0) (v := p z 1 - q z 1) (by linarith [H.xe]) (by linarith [g3 ge]) (by linarith) (by linarith) gq hq (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨by linarith [g3 ge, H.xe], lt, ?_⟩
    ring_nf at this ⊢; exact this
  · obtain ⟨r, r1, r2⟩ := g4 ge
    obtain ⟨u1, -, u3⟩ := sixGoalSteep_sunk ho S r1
    have := sixGoalSteep_near (u := o * q z 0 - o * p z 0) (v := p z 1 - q z 1) (by linarith) (by linarith) (by linarith) gq hq (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨by linarith, lt, ?_⟩
    ring_nf at this ⊢; exact this

end Drop

/-! ## The next end is low -/

section Low

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o P D F : ℝ} {b e g h i z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- **Between the drop and the climb**: `z` is the lone top robot, `h` the end of the side, still low, `g` another robot of the side.  `P`, `D` are the distance and the depth of `g` below `z` just after the
drop, `F` is four times the distance and three times the depth of `h` then: `h` has lost nothing of `F`, and `g` stands where it was or has sunk once and is lower than `h`. -/
structure SixGoalSteepLow (o P D F : ℝ) (p : Config n) (h z g b e i : Fin n) : Prop where
  he : Outer o p h
  low : p h 1 < p z 1
  hc : ∀ l, l ≠ z → p l 0 ≠ p z 0
  lft : ∃ a, o * p a 0 < o * p z 0
  three : ∀ l, o * p z 0 < o * p l 0 → l = b ∨ l = e ∨ l = i
  xg : o * p z 0 < o * p g 0
  gh : o * p g 0 < o * p h 0
  pot : F ≤ 4 * (o * p h 0 - o * p z 0) + 3 * (p z 1 - p h 1)
  g1 : 2 * P / 3 ≤ o * p g 0 - o * p z 0
  g2 : o * p g 0 - o * p z 0 ≤ 4 * P / 3
  g3 : p z 1 - p g 1 ≤ D + P / 3
  g4 : p g 1 < p h 1 ∨ (o * p g 0 - o * p z 0 = P ∧ p z 1 - p g 1 = D)

/-- **One round of this phase**: the phase goes on, or `h` is on the level of `z` and the robot `g` next to `z` is strictly inside the disc over `z` and `h`. -/
theorem SixGoalSteepLow.next (H : SixGoalSteepLow o P D F p h z g b e i) (P0 : 0 < P) (hF : 4 * P ≤ F) (hD : (D + P / 3) ^ 2 < 2 * P / 3 * (F - 2 * P / 3))
    (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ¬ Level p) (hL' : ¬ Level (step5 χ n m col τ s p)) (ho : o = 1 ∨ o = -1)
    (hz : step5 χ n m col τ s p z = p z) (low : ∀ l, l ≠ z → p l 1 < p z 1) (near : ∀ l, o * p z 0 < o * p l 0 → o * p g 0 ≤ o * p l 0)
    (near' : ∀ l, o * p z 0 < o * step5 χ n m col τ s p l 0 → o * step5 χ n m col τ s p g 0 ≤ o * step5 χ n m col τ s p l 0) :
    SixGoalSteepLow o P D F (step5 χ n m col τ s p) h z g b e i ∨ ∃ i', SixGoalDropsIn o (step5 χ n m col τ s p) h z g i' := by
  have R := round5 (col := col) hχ hp (σ := τ) hs
  have top : ∀ l, p l 1 ≤ p z 1 := fun l => by
    by_cases h' : l = z
    · rw [h']
    · exact (low l h').le
  have hd : ¬ FiveLosses.DepartsAt o p (step5 χ n m col τ s p) := fun ⟨j, hj, h'⟩ => by
    have hjh : j = h := by
      by_contra hne
      rcases hj h (Ne.symm hne) with h1 | ⟨h1, h2⟩ <;> rcases H.he j hne with h3 | ⟨h3, h4⟩
      · linarith
      · rw [h3] at h1; exact lt_irrefl _ h1
      · rw [h1] at h3; exact lt_irrefl _ h3
      · linarith
    rw [hjh] at h' hj
    exact absurd ((sixGoalFewRounds_leaves hχ hp hb hs hL ho hj h').1 z) (not_le.2 H.low)
  obtain ⟨oh, -⟩ := sixGoal_outer R hb ho H.he hd
  have side : ∀ l, o * p z 0 < o * p l 0 → o * p z 0 < o * step5 χ n m col τ s p l 0 := fun l => sixGoal_side hχ hp hb hs top ho
  have side' : ∀ l, o * p l 0 < o * p z 0 → o * step5 χ n m col τ s p l 0 < o * p z 0 := fun l hl => by
    linarith [sixGoal_side (τ := τ) (col := col) hχ hp hb hs top (fiveInside_neg ho) (show -o * p z 0 < -o * p l 0 by linarith)]
  have back : ∀ l, o * p z 0 < o * step5 χ n m col τ s p l 0 → o * p z 0 < o * p l 0 := fun l => sixGoalDrops_back hχ hp hb hs top ho hz H.hc
  have hc' : ∀ l, l ≠ z → step5 χ n m col τ s p l 0 ≠ p z 0 := fun l h1 h => by
    have h3 : o * p l 0 ≠ o * p z 0 := fun h => H.hc l h1 (by rcases ho with rfl | rfl <;> linarith)
    rcases lt_or_gt_of_ne h3 with h3 | h3
    · have := side' l h3; rw [h] at this; exact lt_irrefl _ this
    · have := side l h3; rw [h] at this; exact lt_irrefl _ this
  have xh := H.xg.trans H.gh
  have ghne : g ≠ h := fun h' => by have := H.gh; rw [h'] at this; exact lt_irrefl _ this
  have xg' := side g H.xg
  have C := sixGoalSteep_climb (col := col) (τ := τ) hχ hp hb hs ho H.he xh low H.lft
  have hup : p h 1 ≤ step5 χ n m col τ s p h 1 ∧ o * p h 0 ≤ o * step5 χ n m col τ s p h 0 ∧
      4 * (o * p h 0 - o * p z 0) + 3 * (p z 1 - p h 1) ≤ 4 * (o * step5 χ n m col τ s p h 0 - o * p z 0) + 3 * (p z 1 - step5 χ n m col τ s p h 1) := by
    rcases C with h' | ⟨h1, h2, -⟩
    · rw [h']; exact ⟨le_rfl, le_rfl, le_rfl⟩
    · exact ⟨h1.le, by linarith, by linarith⟩
  -- the robot next to `z`
  obtain ⟨a1, a2, a3, a4, a5⟩ : 2 * P / 3 ≤ o * step5 χ n m col τ s p g 0 - o * p z 0 ∧ o * step5 χ n m col τ s p g 0 - o * p z 0 ≤ 4 * P / 3 ∧ p z 1 - step5 χ n m col τ s p g 1 ≤ D + P / 3 ∧
      (step5 χ n m col τ s p g 1 < p h 1 ∨ (o * step5 χ n m col τ s p g 0 - o * p z 0 = P ∧ p z 1 - step5 χ n m col τ s p g 1 = D)) ∧ o * step5 χ n m col τ s p g 0 < o * p h 0 := by
    rcases sixGoalSteep_sink (col := col) (τ := τ) hχ hp hb hs ho H.he low H.three H.xg H.gh near with h' | ⟨S, h'⟩
    · rw [h']; exact ⟨H.g1, H.g2, H.g3, H.g4, H.gh⟩
    · obtain ⟨w1, w2⟩ := H.g4.resolve_left (by rw [h']; exact lt_irrefl _)
      have gz : p z 0 ≠ p g 0 := fun h => by have := H.xg; rw [h] at this; exact lt_irrefl _ this
      obtain ⟨S1, S2⟩ := S
      obtain ⟨t1, t2⟩ := S2 z gz
      have t3 : |p z 0 - p g 0| = P := by
        rw [← w1]
        have := H.xg
        rcases ho with rfl | rfl
        · rw [abs_of_neg (by linarith)]; ring
        · rw [abs_of_pos (by linarith)]; ring
      rw [t3] at t1 t2
      have t4 : |o * step5 χ n m col τ s p g 0 - o * p g 0| < P / 3 := by
        rcases ho with rfl | rfl
        · simpa using t1
        · rw [show (-1 : ℝ) * step5 χ n m col τ s p g 0 - -1 * p g 0 = -(step5 χ n m col τ s p g 0 - p g 0) by ring, abs_neg]; exact t1
      obtain ⟨t5, t6⟩ := abs_lt.1 t4
      have t7 := (sixGoalSteep_sunk ho ⟨S1, S2⟩ H.gh).1
      exact ⟨by linarith, by linarith, by linarith, Or.inl (by rw [h']; exact S1), by linarith [H.gh]⟩
  have a6 : o * step5 χ n m col τ s p g 0 < o * step5 χ n m col τ s p h 0 := a5.trans_le hup.2.1
  obtain ⟨a, ha⟩ := H.lft
  have ha' := side' a ha
  rcases lt_or_eq_of_le (sixGoalFewRounds_below (col := col) (τ := τ) hχ hp hb hs hL top h) with lh | lh
  · left
    refine ⟨oh, by rw [hz]; exact lh, by rw [hz]; exact hc', ⟨a, by rw [hz]; exact ha'⟩, fun l hl => ?_, by rw [hz]; exact xg', a6, by rw [hz]; exact H.pot.trans hup.2.2,
      by rw [hz]; exact a1, by rw [hz]; exact a2, by rw [hz]; exact a3, ?_⟩
    · rw [hz] at hl; exact H.three l (back l hl)
    · rw [hz]; exact a4.imp (fun h' => h'.trans_le hup.1) id
  · right
    have far : F ≤ o * step5 χ n m col τ s p h 0 - o * p z 0 := by
      rcases C with h' | ⟨-, -, h'⟩
      · rw [h'] at lh; exact absurd lh H.low.ne
      · exact H.pot.trans (h' lh)
    have low' : ∀ l, l ≠ z → l ≠ h → step5 χ n m col τ s p l 1 < p z 1 := fun l h1 h2 => sixGoalDrops_low hχ hp hb hs hL hL' ho top oh H.he lh h2 (low l h1)
    have gz : g ≠ z := fun h => by have := H.xg; rw [h] at this; exact lt_irrefl _ this
    obtain ⟨i', hi'⟩ : ∃ i', ∀ l, o * p z 0 < o * p l 0 → l = g ∨ l = h ∨ l = i' := by
      by_cases hex : ∃ i', o * p z 0 < o * p i' 0 ∧ i' ≠ g ∧ i' ≠ h
      · obtain ⟨i', h1, h2, h3⟩ := hex
        exact ⟨i', fun l hl => sixGoalSteep_third H.three H.xg xh h1 hl ghne h2.symm h3.symm⟩
      · refine ⟨g, fun l hl => ?_⟩
        by_contra hno
        exact hex ⟨l, hl, fun h => hno (Or.inl h), fun h => hno (Or.inr (Or.inl h))⟩
    refine ⟨i', oh, by rw [hz]; exact lh, by rw [hz]; exact low', by rw [hz]; exact hc', ⟨a, by rw [hz]; exact ha'⟩, by rw [hz]; exact xg', ghne, by rw [hz]; exact near',
      fun l hl => ?_, ?_⟩
    · rw [hz] at hl; exact hi' l (back l hl)
    · rw [hz]
      have := sixGoalSteep_spread (L := o * step5 χ n m col τ s p h 0 - o * p z 0) P0 (hF.trans far)
        (hD.trans_le (mul_le_mul_of_nonneg_left (by linarith) (by linarith))) a1 a2 (by linarith [low' g gz ghne]) a3
      refine this.trans_eq ?_
      ring

end Low

/-! ## Runs -/

section Runs

variable {n m r T d k : ℕ} {col : Fin n → Fin m} {o : ℝ} {b e g h i l z : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n}

/-- **The state goes on as long as `z` rests, the ends are not level and the end does not go inwards**, for every number of robots. -/
theorem sixGoalSteep_window (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r)) (ho : o = 1 ∨ o = -1) (H : SixGoalSteepIn m o (c r) e z b i)
    (hz : ∀ k, r ≤ k → k ≤ T → c k z = c r z) (hL : ∀ k, r ≤ k → k ≤ T → ¬ Level (c k)) (hd : ∀ k, r ≤ k → k < T → ¬ FiveLosses.DepartsAt o (c k) (c (k + 1))) (rT : r ≤ T) :
    SixGoalSteepIn m o (c T) e z b i := by
  have hB := run_broad hχ hr hb
  induction T, rT using Nat.le_induction with
  | base => exact H
  | succ k h1 ih =>
    obtain ⟨s, hs, es⟩ := hr.step k
    have hq := hL (k + 1) (by omega) le_rfl
    have hz' : c (k + 1) z = c k z := by rw [hz (k + 1) (by omega) le_rfl, hz k h1 (by omega)]
    have hd' := hd k h1 (by omega)
    have := ih (fun j a b => hz j a (by omega)) (fun j a b => hL j a (by omega)) fun j a b => hd j a (by omega)
    rw [es] at hq hz' hd' ⊢
    exact this.next hχ (hr.inj k) (hB k h1) hs (hL k h1 (by omega)) hq ho hz' hd'

/-- **Steepness does not make the end go inwards; it forbids it**: after the climb of the end `e` to the lone top robot `z` in round `r`, the end goes inwards in round `d` only if every other robot of the side is
exactly on the circle over `z` and `e` then, for every number of robots with at most three on this side. -/
theorem sixGoalSteep_circle (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r)) (ho : o = 1 ∨ o = -1) (he : Outer o (c r) e) (xe : o * c r z 0 < o * c r e 0)
    (low : ∀ l, l ≠ z → c r l 1 < c r z 1) (hc : ∀ l, l ≠ z → c r l 0 ≠ c r z 0) (lft : ∃ a, o * c r a 0 < o * c r z 0) (three : ∀ l, o * c r z 0 < o * c r l 0 → l = b ∨ l = e ∨ l = i)
    (up : c (r + 1) e 1 = c r z 1) (rd : r < d) (hz : ∀ k, r ≤ k → k ≤ d → c k z = c r z) (hL : ∀ k, r ≤ k → k ≤ d → ¬ Level (c k))
    (hd : ∀ k, r < k → k < d → ¬ FiveLosses.DepartsAt o (c k) (c (k + 1))) :
    SixGoalSteepIn m o (c d) e z b i ∧ (FiveLosses.DepartsAt o (c d) (c (d + 1)) → ∀ l, l ≠ e → o * c d z 0 < o * c d l 0 →
      (c d z 1 - c d l 1) ^ 2 = (o * c d l 0 - o * c d z 0) * (o * c d e 0 - o * c d l 0)) := by
  have hB := run_broad hχ hr hb
  have H1 : SixGoalSteepIn m o (c (r + 1)) e z b i := by
    obtain ⟨s, hs, es⟩ := hr.step r
    have hq := hL (r + 1) (by omega) rd
    have hz' := hz (r + 1) (by omega) rd
    rw [es] at hq hz' up ⊢
    exact sixGoalSteep_start hχ (hr.inj r) hb hs (hL r le_rfl rd.le) hq ho he xe low hc lft three up hz'
  have H := sixGoalSteep_window hχ hr (hB _ (by omega)) ho H1 (fun k a b => by rw [hz k (by omega) b, hz (r + 1) (by omega) rd]) (fun k a b => hL k (by omega) b)
    (fun k a b => hd k (by omega) b) rd
  refine ⟨H, fun h l le hl => ?_⟩
  obtain ⟨s, hs, es⟩ := hr.step d
  rw [es] at h
  obtain ⟨-, -, -, h'⟩ := H.all hχ (hr.inj d) (hB d rd.le) hs (hL d rd.le le_rfl) ho h
  exact (h' l le hl).2

/-- **No second top level**: the end `e` of the side goes inwards in round `d`, the lone top robot `z` drops in this round and is the lone top robot again.  Then nobody goes inwards on this side from round `d + 1`
until `z` moves again or the ends are level.  Hypotheses on the run, not derived here: whoever is further out than `z` after the drop was so before (`old`); while `h` is lower than `z`, so are all others (`low`);
and until `h` has climbed the robot next to `z` is the same robot `g` (`near`).  `g` and `h` need not rest. -/
theorem sixGoalSteep_next (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c d)) (ho : o = 1 ∨ o = -1) (H : SixGoalSteepIn m o (c d) e z b i)
    (hd : FiveLosses.DepartsAt o (c d) (c (d + 1))) (hz : c (d + 1) z ≠ c d z) (rz : ∀ k, d + 1 ≤ k → k < T → c k z = c (d + 1) z) (hL : ∀ k, d ≤ k → k < T → ¬ Level (c k))
    (gh : g ≠ h) (oh : Outer o (c (d + 1)) h) (lh : c (d + 1) h 1 < c (d + 1) z 1) (hc : ∀ l, l ≠ z → c (d + 1) l 0 ≠ c (d + 1) z 0) (lft : ∃ a, o * c (d + 1) a 0 < o * c (d + 1) z 0)
    (old : ∀ l, o * c (d + 1) z 0 < o * c (d + 1) l 0 → o * c d z 0 < o * c d l 0) (xg : o * c (d + 1) z 0 < o * c (d + 1) g 0)
    (low : ∀ k, d + 1 ≤ k → k < T → c k h 1 < c k z 1 → ∀ l, l ≠ z → c k l 1 < c k z 1)
    (near : ∀ k, d + 1 ≤ k → k < T → (∀ j, d + 1 ≤ j → j < k → c j h 1 < c j z 1) → ∀ l, o * c k z 0 < o * c k l 0 → o * c k g 0 ≤ o * c k l 0) :
    ∀ k, d + 1 ≤ k → k < T → ¬ FiveLosses.DepartsAt o (c k) (c (k + 1)) := by
  have hB := run_broad hχ hr hb
  intro k0 k1 k2
  have dT : d + 1 < T := by omega
  have gz : g ≠ z := fun h => by rw [h] at xg; exact lt_irrefl _ xg
  have xh : o * c (d + 1) z 0 < o * c (d + 1) h 0 := xg.trans_le (oh.le g)
  obtain ⟨-, lt, hD⟩ : o * c (d + 1) z 0 < o * c (d + 1) g 0 ∧ o * c (d + 1) g 0 < o * c (d + 1) h 0 ∧
      (c (d + 1) z 1 - c (d + 1) g 1 + (o * c (d + 1) g 0 - o * c (d + 1) z 0) / 3) ^ 2 < 2 * (o * c (d + 1) g 0 - o * c (d + 1) z 0) / 3 *
        (4 * (o * c (d + 1) h 0 - o * c (d + 1) z 0) + 3 * (c (d + 1) z 1 - c (d + 1) h 1) - 2 * (o * c (d + 1) g 0 - o * c (d + 1) z 0) / 3) := by
    have lg := low (d + 1) le_rfl dT lh g gz
    have pg := old g xg
    have ph := old h xh
    have injq := hr.inj (d + 1)
    obtain ⟨s, hs, es⟩ := hr.step d
    rw [es] at injq hd hz oh lh lg ⊢
    exact H.drop hχ (hr.inj d) hb hs (hL d le_rfl (by omega)) injq ho hd hz gh pg ph oh lg lh
  set P := o * c (d + 1) g 0 - o * c (d + 1) z 0 with hP
  set D := c (d + 1) z 1 - c (d + 1) g 1 with hDd
  set F := 4 * (o * c (d + 1) h 0 - o * c (d + 1) z 0) + 3 * (c (d + 1) z 1 - c (d + 1) h 1) with hFd
  have P0 : 0 < P := by linarith
  have hF : 4 * P ≤ F := by linarith
  have L0 : SixGoalSteepLow o P D F (c (d + 1)) h z g b e i :=
    ⟨oh, lh, hc, lft, fun l hl => H.three l (old l hl), xg, lt, le_rfl, by linarith, by linarith, by linarith, Or.inr ⟨rfl, rfl⟩⟩
  have key : ∀ k, d + 1 ≤ k → k < T → (SixGoalSteepLow o P D F (c k) h z g b e i ∧ ∀ j, d + 1 ≤ j → j ≤ k → c j h 1 < c j z 1) ∨ ∃ i', SixGoalDropsIn o (c k) h z g i' := by
    intro k h1
    induction k, h1 using Nat.le_induction with
    | base => exact fun _ => Or.inl ⟨L0, fun j a b => by rw [show j = d + 1 by omega]; exact lh⟩
    | succ k h1 ih =>
      intro h2
      have hq := hL (k + 1) (by omega) h2
      have hz' : c (k + 1) z = c k z := by rw [rz (k + 1) (by omega) h2, rz k h1 (by omega)]
      rcases ih (by omega) with ⟨K, hj⟩ | ⟨i', K⟩
      · have near' := near (k + 1) (by omega) h2 fun j a b => hj j a (by omega)
        have := near k h1 (by omega) fun j a b => hj j a b.le
        have lw := low k h1 (by omega) K.low
        have N : SixGoalSteepLow o P D F (c (k + 1)) h z g b e i ∨ ∃ i', SixGoalDropsIn o (c (k + 1)) h z g i' := by
          obtain ⟨s, hs, es⟩ := hr.step k
          rw [hz'] at near'
          rw [es] at hq hz' near' ⊢
          exact K.next P0 hF hD hχ (hr.inj k) (hB k (by omega)) hs (hL k (by omega) (by omega)) hq ho hz' lw this near'
        rcases N with N | N
        · refine Or.inl ⟨N, fun j a b => ?_⟩
          rcases Nat.lt_or_ge j (k + 1) with h' | h'
          · exact hj j a (by omega)
          · rw [show j = k + 1 by omega]; exact N.low
        · exact Or.inr N
      · refine Or.inr ⟨i', ?_⟩
        obtain ⟨s, hs, es⟩ := hr.step k
        rw [es] at hq hz' ⊢
        exact K.next hχ (hr.inj k) (hB k (by omega)) hs (hL k (by omega) (by omega)) hq ho hz'
  obtain ⟨s, hs, es⟩ := hr.step k0
  have hq := hL k0 (by omega) k2
  rcases key k0 k1 k2 with ⟨K, -⟩ | ⟨i', K⟩
  · rintro ⟨j, hj, h'⟩
    rw [es] at h'
    have t := (sixGoalFewRounds_leaves hχ (hr.inj k0) (hB k0 (by omega)) hs hq ho hj h').1
    have hjh : j = h := by
      by_contra hne
      have := fiveGoal_strict hj t (Ne.symm hne)
      linarith [K.he.le j]
    rw [hjh] at t
    exact absurd (t z) (not_le.2 K.low)
  · rw [es]; exact K.stays hχ (hr.inj k0) (hB k0 (by omega)) hs hq ho

end Runs

/-! ## The state exists -/

/-- Six robots: `z` is robot 0, `e` robot 1, `b` robot 2 (steep), `i` robot 3; the other end is robot 5. -/
def sixGoalSteepState : Config 6 := ![!₂[0, 0], !₂[10, 0], !₂[1, -10], !₂[5, -2], !₂[-1, -3], !₂[-2, -4]]

/-- **The hypotheses on the state can hold with a robot outside the disc**, for six robots with distinct positions. -/
theorem sixGoalSteep_example {m : ℕ} (hm : 0 < m) : Function.Injective sixGoalSteepState ∧ Broad sixGoalSteepState ∧ SixGoalSteepIn m 1 sixGoalSteepState 1 0 2 3 ∧
    (1 * sixGoalSteepState 2 0 - 1 * sixGoalSteepState 0 0) * (1 * sixGoalSteepState 1 0 - 1 * sixGoalSteepState 2 0) < (sixGoalSteepState 0 1 - sixGoalSteepState 2 1) ^ 2 := by
  refine ⟨fun a b h => ?_, ⟨0, 1, by simp [sixGoalSteepState]⟩, ⟨fun j hj => ?_, ?_, ?_, fun l h1 h2 => ?_, fun l h => ?_, ⟨4, ?_⟩, fun l h => ?_, fun h l he le hl lh hA => ?_⟩, ?_⟩
  · have h0 := congrArg (fun x : P => x 0) h
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; norm_num [sixGoalSteepState] at h0)
  · left; fin_cases j <;> first | exact absurd rfl hj | norm_num [sixGoalSteepState]
  · norm_num [sixGoalSteepState]
  · norm_num [sixGoalSteepState]
  · fin_cases l <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [sixGoalSteepState]
  · fin_cases l <;> first | exact absurd rfl h | norm_num [sixGoalSteepState]
  · norm_num [sixGoalSteepState]
  · fin_cases l <;> first | decide | (exfalso; norm_num [sixGoalSteepState] at h)
  · exfalso
    have hc := (fiveNextPair_cos hm).1
    have h1 := hA.1
    have h2 : 1 * sixGoalSteepState h 0 ≤ 5 := by
      fin_cases h <;> first | exact absurd rfl he | norm_num [sixGoalSteepState]
    have h3 : sixGoalSteepState 1 0 = 10 ∧ sixGoalSteepState 0 0 = 0 := by norm_num [sixGoalSteepState]
    rw [h3.1, h3.2] at h1
    linarith
  · norm_num [sixGoalSteepState]

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalSteep
