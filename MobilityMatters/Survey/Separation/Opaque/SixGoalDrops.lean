module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalFewRounds

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): six robots, a level with one lone top robot after a drop

Hub task #7447 (continues #7441, `Opaque/SixGoalFewRounds.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for
[Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the ends that go inside belong to Lemma 3, pp. 18-19).
**`SixGoalFewRoundsLevels χ 6 K` stays OPEN for every `K`, and so do level ends from every start and `Goal3` for six robots.**  Proved here is one case: one robot `z` is alone on top between the
ends, the end `e` of a side has climbed to its level, at most three robots are on this side, and the robot `b` next to `z` is strictly inside the disc over `z` and `e`.  Then `e` does not go inwards,
and within `2 n + 2` epochs `z` moves or the ends are level.  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not results.  `Outer o p e`: `e` is the end of
the side `o` (`1` or `-1`).  `Broad p`: not all robots are in one column.  `Level p`: the ends are level.  `FiveLosses.DepartsAt o p q`: the end of the side `o` goes inwards in this round.
"Round" as a hypothesis means: `Chooser χ`, distinct positions, `Broad`, and every robot has its view as it is or turned over (`s i = ±1`).  "On the side `o`" means: strictly further out than `z`.
"Lone" means: every other robot is lower than `z` and in another column, and somebody is on the other side of `z`.  `SixGoalDropsIn o p e z b i` is the state of the one case described above, with `b`, `e`, `i` as the
only robots on the side `o` (`i` may be `b` or `e`) and every robot but `z` and `e` lower than they are.

| source | Lean name | status |
|---|---|---|
| p. 23, `Goal3` for six robots in `K` epochs | `FiveCircleFlag.FiveCircleFlagGoal χ 6 K` | OPEN for every `K`, neither proved nor refuted |
| the ends go inwards at at most `K` different top levels before level ends | `SixGoalFewRounds.SixGoalFewRoundsLevels χ 6 K` | OPEN for every `K`, neither proved nor refuted |
| who is on the closed half disc and has a robot strictly inside sees somebody strictly inside | `sixGoalDrops_seen` | PROVED for every `n`, hypothesis: distinct positions |
| the robot next to the lone robot `z` rests | `sixGoalDrops_rest` | PROVED for every `n`, hypotheses: Round, `e` is on the level of `z`, all others are lower and in other columns, somebody is on the other side, at most one robot besides `e` is further out than this robot |
| in the state `SixGoalDropsIn` the end `e` does not go inwards | `SixGoalDropsIn.stays` | PROVED for every `n`, hypotheses: Round, not `Level` |
| the state lasts | `SixGoalDropsIn.next` | PROVED for every `n`, hypotheses: Round, not `Level` before and after the round, `z` rests |
| **the same in a run: no departure of this side** | `sixGoalDrops_window` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, `Broad` and `SixGoalDropsIn` at the start; `z` rests and the ends are not level in the window |
| **at most `2 n + 2` epochs, 14 for six robots** | `sixGoalDrops_epochs` | PROVED for every `n`, the same hypotheses |
| an end that climbs to the lone robot `z` lands at least four times as far from `z` as it was | `sixGoalDrops_far` | PROVED for every `n`, hypotheses: Round, all others are lower than `z`, another robot on this side, the end comes to the level of `z` |
| the state after a climb | `sixGoalDrops_start` | PROVED for every `n`, hypotheses: Round, not `Level` before and after, `z` lone, only `b`, `e`, `i` on the side; `z` and `b` rest in this round and `b` is next to `z` after it; `b` is not steep: `d² < x (4 X - x)`, with `d` the depth of `b` below `z`, `x` and `X` the distances of the columns of `b` and `e` from that of `z` |
| who was on the circle of the last departure is not steep for the next climb | `sixGoalDrops_disc` | PROVED for every `n`, hypotheses: `FiveGoalGo` (a departure with partner `z` and heir `h`), `e` sees `b`, `z` sinks and stays at least as high as `b` |
| **after a departure and a drop to the lone robot `z`: no departure of the same side from the climb of the next end on (rounds `k ≥ r + 1`; rounds `d + 1` to `r` are not covered)** | `sixGoalDrops_after` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, `Broad`; `FiveGoalGo` in round `d`, `z` sinks in it and rests from then on; `e` saw `b`; `b` rests from `d` until after round `r`, in which the next end `h` climbs to the level of `z`, `h` is where it was in round `d`; in round `r` `z` is lone and only `b`, `h`, `i` are on the side; `b` is next to `z` after round `r`; no level ends from `r` on |
| six robots, two of them on the other side of `z`: at most three on this side | `sixGoalDrops_three` | PROVED for `n ≤ 6`, no other hypothesis than the places named |
| the state `SixGoalDropsIn` exists for six robots with ends that are not level | `sixGoalDrops_example` | PROVED (a state, not a run) |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The argument

1. The robot `b` next to `z` sees `z`, and it sees somebody lower on the other side of `z`.  So the outer end of its view on that side is not on the top level, and `b` can only make a short move down
   from the common level of the two ends of its view.  With at most one robot between `b` and `e` the end of its view on the side `o` is not on the level of `b`.  So `b` rests.
2. A third robot `i` on this side makes no short move past `b`.  A long move of `i` past `b` needs a pair of robots on one level with `i` between them, and this pair can only be `z` and `e`.  Then `i` is on
   their circle and sees nobody off it.  But `b` is strictly inside, so `i` sees somebody strictly inside.
3. For the same reason `e` does not go inwards: it would have to see only robots of the circle.
4. *What replaces the hypothesis `Pair` of `fiveDepartureBound_heirMove`* in this case: nothing is asked of the heir place.  The robot next to `z` stops the departure, wherever the others go.
5. An end that climbs to `z` lands four times as far out.  A robot of the old closed disc is then strictly inside the new one, although `z` may have sunk by a third of the way towards it.
So on such a side a departure after a climb needs a robot `b` next to `z` that is steep below `z`, on or outside the new circle, or a robot that moved between the drop and the climb.

## Which cases of a drop are covered

*An end on top goes inwards and all other top robots sink:* covered for the same side if the new top robot is the old partner `z`, lone, with the hypotheses of `sixGoalDrops_after`.
For six robots a side with at most two robots has no departure at such a level (`SixGoalFewRounds.sixGoalFewRounds_alone`).
*Both ends low and two or more top robots sink:* covered only from the climb on, if one lone robot is on top and `b` is not steep (`sixGoalDrops_start`).

## The search before the proof

A scratch program in Python (300 CPU-seconds, NOT exact: 1500 bits, two numbers count as equal when they agree to 250 digits; the free places of the program are samples), with six robots.  It ran 38842
runs, among them runs continued from an archive of earlier states.  Starts: just after a drop, `z` alone on top, both ends low, `b` put on the circle over `z` and the place where the end `e` will
land, others often on lines that hide the other end; and one round before a drop, with an end about to go inwards and robots hidden outside its circle.  All runs came to `Goal3`, after at most 4 epochs.
Before level ends no run had departures at two top levels, and none that started just after a drop had a departure.  This is no proof, and no theorem uses it.

## What is left, as a flat list

1. A side with three robots whose robot next to `z` is steep, on or outside the circle over `z` and the end.  Not excluded, and not found by the search.
2. A side with four robots: the robot next to `z` may see both ends of its view on its own level and sink.
3. Moves between the drop and the climb of the end: by hand, NOT in Lean, a robot can move then only if both ends of its view are on one level below the top.
4. A drop to another robot than the old partner, two or more top robots at the new level, and an end that is on the new level at once.
5. `SixGoalFewRoundsLevels χ 6 K`, from 1 to 4; then level ends by `SixGoalFewRounds.sixGoalFewRounds_level`.
6. From level ends to `Goal3` for six robots.  NOT TREATED here: whether `fiveLevelStart_goal`, `fiveGoal_end_lt`, `fiveGoal_inside`, `fiveGoal_reach`, `fiveGoal_epochs` and `fiveEndRounds_over` hold for six.
-/

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalDrops

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveInside (fiveInside_neg)
open MobilityMatters.Survey.Separation.Opaque.FiveFourWhole (fiveFourWhole_cos fiveFourWhole_turn)
open MobilityMatters.Survey.Separation.Opaque.FiveFirstPair
open MobilityMatters.Survey.Separation.Opaque.FiveFar (fiveFarWidth)
open MobilityMatters.Survey.Separation.Opaque.FiveGoal
open MobilityMatters.Survey.Separation.Opaque.SixGoal
open MobilityMatters.Survey.Separation.Opaque.SixGoalFewRounds

noncomputable section

open Classical

/-! ## One round, every number of robots -/

section Round

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o : ℝ} {b e f g h i j l z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- A place strictly between a place of the closed half disc and one strictly inside, or this one, is strictly inside. -/
theorem sixGoalDrops_segment {a c M x1 y1 x2 y2 t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1) (h1 : (M - y1) ^ 2 ≤ (x1 - a) * (c - x1)) (h2 : (M - y2) ^ 2 < (x2 - a) * (c - x2)) :
    (M - (y1 + t * (y2 - y1))) ^ 2 < (x1 + t * (x2 - x1) - a) * (c - (x1 + t * (x2 - x1))) := by
  have e : (x1 + t * (x2 - x1) - a) * (c - (x1 + t * (x2 - x1))) - (M - (y1 + t * (y2 - y1))) ^ 2 =
      (1 - t) * ((x1 - a) * (c - x1) - (M - y1) ^ 2) + t * ((x2 - a) * (c - x2) - (M - y2) ^ 2) + t * (1 - t) * ((x2 - x1) ^ 2 + (y2 - y1) ^ 2) := by ring
  have a1 := mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 h1)
  have a2 := mul_pos t0 (sub_pos.2 h2)
  have a3 : 0 ≤ t * (1 - t) * ((x2 - x1) ^ 2 + (y2 - y1) ^ 2) := mul_nonneg (mul_nonneg t0.le (sub_nonneg.2 t1)) (by positivity)
  linarith

/-- **Who is on the closed half disc and has a robot strictly inside sees somebody strictly inside**, for every number of robots. -/
theorem sixGoalDrops_seen (hp : Function.Injective p) {a c M : ℝ} (bj : b ≠ j) (h1 : (M - p j 1) ^ 2 ≤ (o * p j 0 - a) * (c - o * p j 0))
    (h2 : (M - p b 1) ^ 2 < (o * p b 0 - a) * (c - o * p b 0)) : ∃ k, k ≠ j ∧ SeesOpaque p j k ∧ (M - p k 1) ^ 2 < (o * p k 0 - a) * (c - o * p k 0) := by
  obtain ⟨k, kj, hk, t, t0, t1, e0, e1⟩ := Distinct.exists_sees hp bj
  have k0 : o * p k 0 = o * p j 0 + t * (o * p b 0 - o * p j 0) := by linear_combination o * e0
  have k1 : p k 1 = p j 1 + t * (p b 1 - p j 1) := by linarith
  exact ⟨k, kj, hk, by rw [k0, k1]; exact sixGoalDrops_segment t0 t1 h1 h2⟩

/-- **The robot next to a top robot `z` rests**, for every number of robots.  `z` and the end `e` of the side `o` are the only top robots, nobody else is in the column of `z`,
somebody is on its other side, `j` is in the next column on the side `o`, and at most one robot that is not `e` is further out than `j`. -/
theorem sixGoalDrops_rest (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (ho : o = 1 ∨ o = -1) (he : Outer o p e)
    (le : p e 1 = p z 1) (low : ∀ l, l ≠ z → l ≠ e → p l 1 < p z 1) (hc : ∀ l, l ≠ z → p l 0 ≠ p z 0) (lft : ∃ a, o * p a 0 < o * p z 0)
    (n1 : ¬ Outer 1 p j) (n2 : ¬ Outer (-1) p j) (xj : o * p z 0 < o * p j 0) (near : ∀ l, o * p z 0 < o * p l 0 → o * p j 0 ≤ o * p l 0)
    (one : ∀ l l', o * p j 0 < o * p l 0 → o * p j 0 < o * p l' 0 → l ≠ e → l' ≠ e → l = l') : step5 χ n m col τ s p j = p j := by
  by_cases hσ : j ∈ τ
  swap
  · exact ite_eq_right hσ
  have top : ∀ l, p l 1 ≤ p z 1 := fun l => by
    by_cases h1 : l = z
    · rw [h1]
    by_cases h2 : l = e
    · rw [h2, le]
    exact (low l h1 h2).le
  have zj : z ≠ j := fun h => by rw [h] at xj; exact lt_irrefl _ xj
  have je : j ≠ e := fun h => by
    rw [← h] at he
    rcases ho with rfl | rfl
    · exact n1 he
    · exact n2 he
  have lj := low j zj.symm je
  have hv : SeesOpaque p j z := by
    by_contra h
    obtain ⟨l, -, -, ⟨t, t0, t1, e0, -⟩, -⟩ := StageInside.nearest hp h
    have h2 : o * p l 0 = o * p j 0 + t * (o * p z 0 - o * p j 0) := by rw [e0]; ring
    exact absurd (near l (by nlinarith)) (not_le.2 (by nlinarith))
  have ray : ∀ i, i ≠ j → ∃ k, k ≠ j ∧ SeesOpaque p j k ∧ ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ o * p k 0 = o * p j 0 + t * (o * p i 0 - o * p j 0) ∧
      p k 1 = p j 1 + t * (p i 1 - p j 1) := fun i hi => by
    obtain ⟨k, kj, hk, t, t0, t1, e0, e1⟩ := Distinct.exists_sees hp hi
    exact ⟨k, kj, hk, t, t0, t1, by linear_combination o * e0, by linarith⟩
  -- somebody on the other side of `z` is in sight
  obtain ⟨k, kj, hk, kz⟩ : ∃ k, k ≠ j ∧ SeesOpaque p j k ∧ o * p k 0 < o * p z 0 := by
    obtain ⟨a, ha⟩ := lft
    obtain ⟨k, kj, hk, t, t0, t1, k0, k1⟩ := ray a fun h => by rw [h] at ha; linarith
    refine ⟨k, kj, hk, lt_of_le_of_ne (not_lt.1 fun h => absurd (near k h) (not_le.2 (by nlinarith))) fun h => ?_⟩
    have h' : k = z := by
      by_contra hne
      exact hc k hne (by rcases ho with rfl | rfl <;> linarith)
    rw [h'] at k0 k1
    rcases t1.lt_or_eq with t1 | t1
    · nlinarith [top a]
    · rw [t1] at k0; linarith
  -- somebody higher than `j` is in sight on the side `o`
  have xe := fiveGoal_strict he (by rw [le]; exact top) je
  obtain ⟨r, rj, hr, t, t0, -, r0, r1⟩ := ray e je.symm
  have xr : o * p j 0 < o * p r 0 := by linarith [mul_pos t0 (sub_pos.2 xe)]
  have yr : p j 1 < p r 1 := by linarith [mul_pos t0 (sub_pos.2 (show p j 1 < p e 1 by rw [le]; exact lj))]
  obtain ⟨a', b', K, h⟩ := fiveGoal_turn (col := col) hχ hp hb hs n1 n2 hσ ho
  have xb : o * p r 0 ≤ o * p b' 0 := by
    rcases K.right r rj hr with h1 | ⟨h1, -⟩
    · exact h1.le
    · rw [h1]
  rcases h with ⟨-, -, h3⟩ | ⟨-, -, h1⟩ | ⟨h1, -⟩ | ⟨-, -, -, h4⟩
  · have be : b' ≠ e := fun h => by rw [h, le] at h3; linarith
    by_cases re : r = e
    · rw [re] at xb
      linarith [fiveGoal_strict he (by rw [le]; exact top) be]
    · have := one r b' xr (xr.trans_le xb) re be
      rw [this] at yr; linarith
  · linarith [h1 z zj hv]
  · exact h1
  · rcases h4 z zj hv with h1 | h1 | h1
    · rcases K.left k kj hk with h2 | ⟨h2, -⟩
      · rw [← h1] at h2; linarith
      · rw [← h1] at h2; rw [h2] at kz; exact absurd kz (lt_irrefl _)
    · rw [← h1] at xb; linarith
    · linarith [top a']

/-- **One lone top robot `z` between the ends, the end `e` of the side `o` on its level, and the robot `b` next to `z` on this side strictly inside the disc over `z` and `e`.**
At most three robots are further out than `z` on this side: `b`, `e` and `i`. -/
structure SixGoalDropsIn (o : ℝ) (p : Config n) (e z b i : Fin n) : Prop where
  he : Outer o p e
  le : p e 1 = p z 1
  low : ∀ l, l ≠ z → l ≠ e → p l 1 < p z 1
  hc : ∀ l, l ≠ z → p l 0 ≠ p z 0
  lft : ∃ a, o * p a 0 < o * p z 0
  xb : o * p z 0 < o * p b 0
  be : b ≠ e
  near : ∀ l, o * p z 0 < o * p l 0 → o * p b 0 ≤ o * p l 0
  three : ∀ l, o * p z 0 < o * p l 0 → l = b ∨ l = e ∨ l = i
  ins : (p z 1 - p b 1) ^ 2 < (o * p b 0 - o * p z 0) * (o * p e 0 - o * p b 0)

theorem SixGoalDropsIn.top (H : SixGoalDropsIn o p e z b i) (l : Fin n) : p l 1 ≤ p z 1 := by
  by_cases h1 : l = z
  · rw [h1]
  by_cases h2 : l = e
  · rw [h2, H.le]
  exact (H.low l h1 h2).le

/-- **In such a state the end `e` does not go inwards**, for every number of robots. -/
theorem SixGoalDropsIn.stays (H : SixGoalDropsIn o p e z b i) (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ¬ Level p)
    (ho : o = 1 ∨ o = -1) : ¬ FiveLosses.DepartsAt o p (step5 χ n m col τ s p) := by
  rintro ⟨e', he', hlt⟩
  obtain rfl := outer_unique he' H.he
  obtain ⟨c, h, G⟩ := fiveGoal_go hχ hp hb hs hL ho he' hlt
  have cz : c = z := by
    by_contra hne
    exact (H.low c hne G.ce).ne (G.lc.trans H.le)
  obtain ⟨k, ke, hk, h1⟩ := sixGoalDrops_seen (o := o) (M := p z 1) (a := o * p z 0) (c := o * p e' 0) hp H.be (by rw [H.le]; simp) H.ins
  have := G.circ k ke hk
  rw [cz, H.le] at this
  exact h1.ne this

/-- Who was lower than the top level and is not the end `e` on top stays lower, if the ends do not become level, for every number of robots. -/
theorem sixGoalDrops_low (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ¬ Level p) (hL' : ¬ Level (step5 χ n m col τ s p))
    (ho : o = 1 ∨ o = -1) (top : ∀ i, p i 1 ≤ p z 1) (oe : Outer o (step5 χ n m col τ s p) e) (he : Outer o p e) (le : step5 χ n m col τ s p e 1 = p z 1) (hle : l ≠ e)
    (hl : p l 1 < p z 1) : step5 χ n m col τ s p l 1 < p z 1 := by
  have R := round5 (col := col) hχ hp (σ := τ) hs
  have below := sixGoalFewRounds_below (col := col) (τ := τ) hχ hp hb hs hL top
  obtain ⟨f, hf⟩ := exists_outer hp z (fiveInside_neg ho)
  by_cases lf : l = f
  · refine lt_of_le_of_ne (below l) fun h => hL' ?_
    rw [← lf] at hf
    refine fiveGoal_level ho oe (sixGoal_outer R hb (fiveInside_neg ho) hf ?_).1 hle (by rw [le]; exact below) (h.trans le.symm)
    rintro ⟨l', hl', hlt⟩
    obtain rfl := outer_unique hl' hf
    linarith [(sixGoalFewRounds_leaves hχ hp hb hs hL (fiveInside_neg ho) hf hlt).2]
  · obtain ⟨n1, n2⟩ := fiveGoal_mid ho he hf hle lf
    rcases sixGoal_inner (τ := τ) (col := col) hχ hp hb hs top n1 n2 with h | h
    · rw [h]; exact hl
    · exact h

/-- Who is further out than a resting top robot `z` after a round was so before it, if nobody else was in the column of `z`. -/
theorem sixGoalDrops_back (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (top : ∀ i, p i 1 ≤ p z 1) (ho : o = 1 ∨ o = -1)
    (hz : step5 χ n m col τ s p z = p z) (hc : ∀ l, l ≠ z → p l 0 ≠ p z 0) (hl : o * p z 0 < o * step5 χ n m col τ s p l 0) : o * p z 0 < o * p l 0 := by
  by_contra hno
  have lz : l ≠ z := fun h => by rw [h, hz] at hl; exact lt_irrefl _ hl
  have h1 : o * p l 0 < o * p z 0 := lt_of_le_of_ne (not_lt.1 hno) fun h => hc l lz (by rcases ho with rfl | rfl <;> linarith)
  linarith [sixGoal_side (τ := τ) (col := col) hχ hp hb hs top (fiveInside_neg ho) (show -o * p z 0 < -o * p l 0 by linarith)]

/-- **The state lasts**, for every number of robots: while `z` rests and the ends are not level, `b` rests strictly inside the disc and nobody comes between `z` and `b`. -/
theorem SixGoalDropsIn.next (H : SixGoalDropsIn o p e z b i) (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ¬ Level p)
    (hL' : ¬ Level (step5 χ n m col τ s p)) (ho : o = 1 ∨ o = -1) (hz : step5 χ n m col τ s p z = p z) : SixGoalDropsIn o (step5 χ n m col τ s p) e z b i := by
  have R := round5 (col := col) hχ hp (σ := τ) hs
  have top := H.top
  obtain ⟨oe, xe⟩ := sixGoal_outer R hb ho H.he (H.stays hχ hp hb hs hL ho)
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
  obtain ⟨f, hf⟩ := exists_outer hp z (fiveInside_neg ho)
  have mid : ∀ l, o * p z 0 < o * p l 0 → l ≠ e → ¬ Outer 1 p l ∧ ¬ Outer (-1) p l := fun l hl le =>
    fiveGoal_mid ho H.he hf le fun h => by rw [h] at hl; linarith [hf.le z]
  have third : ∀ l, o * p b 0 < o * p l 0 → l ≠ e → l = i := fun l hl hle => by
    rcases H.three l (H.xb.trans hl) with h | h | h
    · rw [h] at hl; exact absurd hl (lt_irrefl _)
    · exact absurd h hle
    · exact h
  have rb : step5 χ n m col τ s p b = p b := by
    obtain ⟨n1, n2⟩ := mid b H.xb H.be
    exact sixGoalDrops_rest hχ hp hb hs ho H.he H.le H.low H.hc H.lft n1 n2 H.xb H.near fun l l' h1 h2 h3 h4 => (third l h1 h3).trans (third l' h2 h4).symm
  have near : ∀ l, o * p z 0 < o * p l 0 → o * p b 0 ≤ o * step5 χ n m col τ s p l 0 := by
    intro l hl
    by_cases hle : l = e
    · rw [hle]; exact (H.near e (by rw [← hle]; exact hl)).trans xe
    by_cases lb : l = b
    · rw [lb, rb]
    obtain ⟨n1, n2⟩ := mid l hl hle
    have bl := H.near l hl
    by_cases hcol : p b 0 = p l 0
    · rw [sixGoalDrops_rest (j := l) hχ hp hb hs ho H.he H.le H.low H.hc H.lft n1 n2 hl (fun k hk => by rw [← hcol]; exact H.near k hk)
        fun k k' h1 h2 h3 h4 => (third k (by rw [hcol]; exact h1) h3).trans (third k' (by rw [hcol]; exact h2) h4).symm]
      exact bl
    have bl' : o * p b 0 < o * p l 0 := lt_of_le_of_ne bl fun h => hcol (by rcases ho with rfl | rfl <;> linarith)
    rcases R.mid l n1 n2 with h | ⟨h, -, -⟩ | ⟨a, c, hac, ha, hc', -, -, -, hA⟩
    · rw [h]; exact bl
    · linarith [(fiveGoal_abs (fiveInside_neg ho) (h b hcol) (by linarith)).1]
    · exfalso
      -- a long move: its pair is `z` and `e`, and somebody strictly inside the disc is in sight
      have circ : ∀ k, OnCirc (p a) (p c) (p k) → (p a 1 - p k 1) ^ 2 = (p k 0 - p a 0) * (p c 0 - p k 0) := fun k hk => by
        have := (fiveGoal_circ (o := -1) (Or.inr rfl) hac (by linarith)).1 hk
        rw [this]; ring
      obtain ⟨A, B, lAB, xA, xB, hC⟩ : ∃ A B, p A 1 = p B 1 ∧ o * p A 0 < o * p l 0 ∧ o * p l 0 < o * p B 0 ∧
          ∀ k, k = l ∨ (k ≠ l ∧ SeesOpaque p l k) → (p B 1 - p k 1) ^ 2 = (o * p k 0 - o * p A 0) * (o * p B 0 - o * p k 0) := by
        have on : ∀ k, k = l ∨ (k ≠ l ∧ SeesOpaque p l k) → OnCirc (p a) (p c) (p k) := fun k hk => by
          rcases hk with rfl | ⟨h1, h2⟩
          · exact hA.1
          · exact hA.2 k h1 h2
        rcases ho with rfl | rfl
        · exact ⟨a, c, hac, by linarith, by linarith, fun k hk => by rw [← hac, circ k (on k hk)]; ring⟩
        · exact ⟨c, a, hac.symm, by linarith, by linarith, fun k hk => by rw [circ k (on k hk)]; ring⟩
      have Be : B = e := by
        by_contra hne
        have h1 := third B (bl'.trans xB) hne
        have h2 := third l bl' hle
        rw [h1, ← h2] at xB; exact lt_irrefl _ xB
      have Az : A = z := by
        by_contra hne
        refine (H.low A hne fun h => ?_).ne (by rw [lAB, Be, H.le])
        rw [h] at xA; linarith [H.he.le l]
      rw [Az, Be, H.le] at hC
      obtain ⟨k, kl, hk, h1⟩ := sixGoalDrops_seen (o := o) (M := p z 1) (a := o * p z 0) (c := o * p e 0) hp (Ne.symm lb) (hC l (Or.inl rfl)).le H.ins
      exact h1.ne (hC k (Or.inr ⟨kl, hk⟩))
  refine ⟨oe, by rw [hz]; exact le', fun l h1 h2 => ?_, fun l h1 => ?_, ?_, by rw [hz, rb]; exact H.xb, H.be, fun l hl => ?_, fun l hl => ?_, ?_⟩
  · rw [hz]; exact sixGoalDrops_low hχ hp hb hs hL hL' ho top oe H.he le' h2 (H.low l h1 h2)
  · rw [hz]; intro h
    have h3 : o * p l 0 ≠ o * p z 0 := fun h => H.hc l h1 (by rcases ho with rfl | rfl <;> linarith)
    rcases lt_or_gt_of_ne h3 with h3 | h3
    · have := side' l h3; rw [h] at this; exact lt_irrefl _ this
    · have := side l h3; rw [h] at this; exact lt_irrefl _ this
  · obtain ⟨a, ha⟩ := H.lft
    exact ⟨a, by rw [hz]; exact side' a ha⟩
  · rw [hz] at hl; rw [rb]; exact near l (back l hl)
  · rw [hz] at hl; exact H.three l (back l hl)
  · rw [hz, rb]
    exact H.ins.trans_le (mul_le_mul_of_nonneg_left (by linarith) (by linarith [H.xb]))

/-- **Where an end lands that climbs to a lone top robot `z`**, for every number of robots: at least four times as far from `z` as it was, if there is another robot `b` on its side. -/
theorem sixGoalDrops_far (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (ho : o = 1 ∨ o = -1) (he : Outer o p e)
    (low : ∀ l, l ≠ z → p l 1 < p z 1) (ez : e ≠ z) (be : b ≠ e) (xb : o * p z 0 < o * p b 0) (up : step5 χ n m col τ s p e 1 = p z 1) :
    4 * (o * p e 0 - o * p z 0) ≤ o * step5 χ n m col τ s p e 0 - o * p z 0 := by
  have R := round5 (col := col) hχ hp (σ := τ) hs
  have hov : Over p e := ⟨z, low e ez⟩
  have hσ : e ∈ τ := by
    by_contra h
    rw [R.idle e h] at up; exact (low e ez).ne up
  have bz : b ≠ z := fun h => by rw [h] at xb; exact lt_irrefl _ xb
  rcases fiveFourWhole_turn (χ := χ) (m := m) (col := col) (τ := τ) hp hb ho he be hs with h | ⟨-, h⟩ | ⟨⟨y, hy, h1⟩, h2⟩
  · rw [h] at up; exact absurd up (low e ez).ne
  · linarith [(R.climb o e ho hb he hσ hov).1]
  · have yz : y = z := by
      by_contra hne
      exact (low y hne).ne (h1.symm.trans up)
    rw [yz] at hy
    have sz := (hy.resolve_left ez.symm).2
    obtain ⟨k, ke, hk, t, t0, t1, -, k1⟩ := Distinct.exists_sees hp be
    have kz : k ≠ z := fun h => by
      rw [h] at k1
      have a1 := low e ez
      have a2 := low b bz
      nlinarith [mul_nonneg (sub_nonneg.2 t1) (sub_pos.2 a1).le, mul_pos t0 (sub_pos.2 a2)]
    have h3 := h2 z k ez.symm ke kz.symm sz hk
    have h4 : o * p e 0 - o * p z 0 ≤ |p e 0 - p z 0| := by
      rcases ho with rfl | rfl
      · linarith [le_abs_self (p e 0 - p z 0)]
      · linarith [neg_abs_le (p e 0 - p z 0)]
    linarith [abs_nonneg (p e 1 - p z 1)]

/-- **The start of the state**, for every number of robots: the end `e` climbs to the lone top robot `z`, and the next robot `b` rests in this round and is not too steep below `z`. -/
theorem sixGoalDrops_start (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ¬ Level p) (hL' : ¬ Level (step5 χ n m col τ s p))
    (ho : o = 1 ∨ o = -1) (he : Outer o p e) (low : ∀ l, l ≠ z → p l 1 < p z 1) (hc : ∀ l, l ≠ z → p l 0 ≠ p z 0) (lft : ∃ a, o * p a 0 < o * p z 0)
    (be : b ≠ e) (xb : o * p z 0 < o * p b 0) (up : step5 χ n m col τ s p e 1 = p z 1) (hz : step5 χ n m col τ s p z = p z) (rb : step5 χ n m col τ s p b = p b)
    (near : ∀ l, o * p z 0 < o * step5 χ n m col τ s p l 0 → o * p b 0 ≤ o * step5 χ n m col τ s p l 0) (three : ∀ l, o * p z 0 < o * p l 0 → l = b ∨ l = e ∨ l = i)
    (steep : (p z 1 - p b 1) ^ 2 < (o * p b 0 - o * p z 0) * (4 * (o * p e 0 - o * p z 0) - (o * p b 0 - o * p z 0))) :
    SixGoalDropsIn o (step5 χ n m col τ s p) e z b i := by
  have R := round5 (col := col) hχ hp (σ := τ) hs
  have top : ∀ l, p l 1 ≤ p z 1 := fun l => by
    by_cases h : l = z
    · rw [h]
    · exact (low l h).le
  have ez : e ≠ z := fun h => by rw [h] at he; linarith [he.le b]
  have far := sixGoalDrops_far (col := col) (τ := τ) hχ hp hb hs ho he low ez be xb up
  have nodep : ¬ FiveLosses.DepartsAt o p (step5 χ n m col τ s p) := fun ⟨e', he', hlt⟩ => by
    obtain rfl := outer_unique he' he
    linarith [he.le b]
  have oe := (sixGoal_outer R hb ho he nodep).1
  refine ⟨oe, by rw [hz]; exact up, fun l h1 h2 => ?_, fun l h1 => ?_, ?_, by rw [hz, rb]; exact xb, be, fun l hl => ?_, fun l hl => ?_, ?_⟩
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
  · rw [hz] at hl; rw [rb]; exact near l hl
  · rw [hz] at hl; exact three l (sixGoalDrops_back hχ hp hb hs top ho hz hc hl)
  · rw [hz, rb]
    exact steep.trans_le (mul_le_mul_of_nonneg_left (by linarith) (by linarith))

/-- **Who was on the circle of the last departure is not too steep below the next top place**, for every number of robots: `e` goes inwards from the partner `z` with `h` on the heir
place, `z` sinks to `w`, and `b`, in sight of `e`, is not higher than `w`.  Then the condition `steep` of `sixGoalDrops_start` holds for the next end `h`. -/
theorem sixGoalDrops_disc (ho : o = 1 ∨ o = -1) {x w : P} (G : FiveGoalGo m o p e z h x) (be : b ≠ e) (bz : b ≠ z) (sb : SeesOpaque p e b) (S : FiveFirstPairSunk p z w)
    (bw : p b 1 ≤ w 1) : o * w 0 < o * p b 0 ∧ (w 1 - p b 1) ^ 2 < (o * p b 0 - o * w 0) * (4 * (o * p h 0 - o * w 0) - (o * p b 0 - o * w 0)) := by
  have hC := G.circ b be sb
  have lb := G.low b be bz sb
  obtain ⟨x1, x2⟩ := sixGoal_cols G.xc hC (by linarith)
  have hcos := (fiveFourWhole_cos G.hm).1
  have hh := G.heir.1
  unfold fiveFarWidth at hh
  have hu : (o * p e 0 + o * p z 0) / 2 < o * p h 0 := by
    rw [hh]; linarith [mul_pos (show 0 < (o * p e 0 - o * p z 0) / 2 by linarith [G.xc]) hcos]
  have hne : p b 0 ≠ p z 0 := fun h => by rw [h] at x1; exact lt_irrefl _ x1
  have hΔ := (fiveGoal_abs ho (S.2 b hne).1 x1).1
  have hw := S.1
  have lc := G.lc
  generalize o * p b 0 = B at *
  generalize o * p z 0 = Z at *
  generalize o * p e 0 = E at *
  generalize o * p h 0 = U at *
  generalize o * w 0 = D at *
  have a1 : 2 / 3 * (B - Z) < B - D := by linarith
  have a2 : 2 * (E - B) < 4 * (U - D) - (B - D) := by linarith
  refine ⟨by linarith, ?_⟩
  have a3 : (w 1 - p b 1) ^ 2 ≤ (p e 1 - p b 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have a4 : 2 / 3 * (B - Z) * (2 * (E - B)) < (B - D) * (4 * (U - D) - (B - D)) := mul_lt_mul'' a1 a2 (by linarith) (by linarith)
  nlinarith [mul_pos (sub_pos.2 x1) (sub_pos.2 x2)]

/-- **With at most six robots and two on the other side of `z` there are at most three further out than `z`**, apart from the column of `z`. -/
theorem sixGoalDrops_three (hn : n ≤ 6) (fg : f ≠ g) (hf : o * p f 0 < o * p z 0) (hg : o * p g 0 < o * p z 0) (be : b ≠ e) (xb : o * p z 0 < o * p b 0) (xe : o * p z 0 < o * p e 0) :
    ∃ i, ∀ l, o * p z 0 < o * p l 0 → l = b ∨ l = e ∨ l = i := by
  by_cases hex : ∃ i, o * p z 0 < o * p i 0 ∧ i ≠ b ∧ i ≠ e
  swap
  · exact ⟨b, fun l hl => by
      by_contra hno
      push Not at hno
      exact hex ⟨l, hl, hno.1, hno.2.1⟩⟩
  obtain ⟨i, xi, ib, ie⟩ := hex
  refine ⟨i, fun l hl => ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨lb, le, li⟩ := hno
  have A : ∀ a c, o * p a 0 < o * p z 0 → o * p z 0 < o * p c 0 → a ≠ c := fun a c h1 h2 h => by rw [h] at h1; linarith
  have B : ∀ a, o * p a 0 < o * p z 0 → z ≠ a := fun a h1 h => by rw [← h] at h1; exact lt_irrefl _ h1
  have C : ∀ a, o * p z 0 < o * p a 0 → z ≠ a := fun a h1 h => by rw [← h] at h1; exact lt_irrefl _ h1
  have hl' : [z, f, g, b, e, i, l].Nodup := by
    simp [B f hf, B g hg, C b xb, C e xe, C i xi, C l hl, fg, A f b hf xb, A f e hf xe, A f i hf xi, A f l hf hl, A g b hg xb, A g e hg xe, A g i hg xi, A g l hg hl, be, ib.symm,
      lb.symm, ie.symm, le.symm, li.symm]
  have := hl'.length_le_card
  rw [Fintype.card_fin] at this
  simp at this
  omega

end Round

/-! ## Runs -/

section Runs

variable {n m N r T d k : ℕ} {col : Fin n → Fin m} {o : ℝ} {b e h i z : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {t u : ℕ → ℕ}

/-- **The end does not go inwards as long as `z` rests and the ends are not level**, for every number of robots. -/
theorem sixGoalDrops_window (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r)) (ho : o = 1 ∨ o = -1) (H : SixGoalDropsIn o (c r) e z b i)
    (hz : ∀ k, r ≤ k → k < T → c k z = c r z) (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k)) :
    ∀ k, r ≤ k → k < T → SixGoalDropsIn o (c k) e z b i ∧ ¬ FiveLosses.DepartsAt o (c k) (c (k + 1)) := by
  have hB := run_broad hχ hr hb
  have key : ∀ k, r ≤ k → k < T → SixGoalDropsIn o (c k) e z b i := by
    intro k h1
    induction k, h1 using Nat.le_induction with
    | base => exact fun _ => H
    | succ k h1 ih =>
      intro h2
      obtain ⟨s, hs, es⟩ := hr.step k
      have hq := hL (k + 1) (by omega) h2
      have hz' : c (k + 1) z = c k z := by rw [hz (k + 1) (by omega) h2, hz k h1 (by omega)]
      rw [es] at hq hz' ⊢
      exact (ih (by omega)).next hχ (hr.inj k) (hB k h1) hs (hL k h1 (by omega)) hq ho hz'
  intro k h1 h2
  obtain ⟨s, hs, es⟩ := hr.step k
  exact ⟨key k h1 h2, by rw [es]; exact (key k h1 h2).stays hχ (hr.inj k) (hB k h1) hs (hL k h1 h2) ho⟩

/-- **At most `2 n + 2` epochs from such a state**, for every number of robots, until `z` moves or the ends are level: 14 for six robots. -/
theorem sixGoalDrops_epochs (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hE : Epochs σ N t u) (hb : Broad (c (t 0))) (ho : o = 1 ∨ o = -1) (H : SixGoalDropsIn o (c (t 0)) e z b i)
    (hz : ∀ k, t 0 ≤ k → k < t N → c k z = c (t 0) z) (hL : ∀ k, t 0 ≤ k → k < t N → ¬ Level (c k)) : N ≤ 2 * n + 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.zero_le _
  exact FiveLosses.one_sided hχ hr z hE hL ho fun k a b => (sixGoalDrops_window hχ hr hb ho H hz hL k ((hE.mono (Nat.zero_le 1) hN).trans a) b).2

/-- **After a departure with a drop to the lone top robot `z` the same side has no departure from round `r + 1` on, while `z` rests and the ends are not level**, for every number of robots, IF: at most three robots are further out
than `z`; the robot `b` next to `z` was in sight of the end `e` that went inwards; and `b` and the next end `h` rest until `h` climbs in round `r` (`b` in this round too). -/
theorem sixGoalDrops_after (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c d)) (ho : o = 1 ∨ o = -1) (dr : d < r)
    (G : FiveGoalGo m o (c d) e z h (c (d + 1) e)) (S : FiveFirstPairSunk (c d) z (c (d + 1) z)) (be : b ≠ e) (bz : b ≠ z) (bh : b ≠ h) (sb : SeesOpaque (c d) e b)
    (rb : ∀ k, d ≤ k → k ≤ r + 1 → c k b = c d b) (rh : c r h = c d h) (rz : ∀ k, d + 1 ≤ k → k < T → c k z = c (d + 1) z) (rT : r + 1 < T)
    (he : Outer o (c r) h) (low : ∀ l, l ≠ z → c r l 1 < c r z 1) (hc : ∀ l, l ≠ z → c r l 0 ≠ c r z 0) (lft : ∃ a, o * c r a 0 < o * c r z 0)
    (up : c (r + 1) h 1 = c r z 1) (near : ∀ l, o * c r z 0 < o * c (r + 1) l 0 → o * c r b 0 ≤ o * c (r + 1) l 0)
    (three : ∀ l, o * c r z 0 < o * c r l 0 → l = b ∨ l = h ∨ l = i) (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k)) :
    ∀ k, r + 1 ≤ k → k < T → ¬ FiveLosses.DepartsAt o (c k) (c (k + 1)) := by
  have hB := run_broad hχ hr hb
  have z1 := rz r (by omega) (by omega)
  have z2 : c (r + 1) z = c r z := by rw [rz (r + 1) (by omega) rT, z1]
  have b1 := rb r dr.le (by omega)
  have b2 : c (r + 1) b = c r b := by rw [rb (r + 1) (by omega) le_rfl, b1]
  obtain ⟨xb, steep⟩ := sixGoalDrops_disc ho G be bz sb S (by rw [← z1, ← b1]; exact (low b bz).le)
  rw [← z1, ← b1] at xb
  rw [← z1, ← b1, ← rh] at steep
  obtain ⟨s, hs, es⟩ := hr.step r
  have hq := hL (r + 1) (by omega) rT
  have H : SixGoalDropsIn o (c (r + 1)) h z b i := by
    rw [es] at hq up z2 b2 near ⊢
    exact sixGoalDrops_start hχ (hr.inj r) (hB r dr.le) hs (hL r le_rfl (by omega)) hq ho he low hc lft bh xb up z2 b2 near three steep
  intro k h1 h2
  exact (sixGoalDrops_window hχ hr (hB _ (by omega)) ho H (fun k a b => by rw [rz k (by omega) b, rz (r + 1) (by omega) rT]) (fun k a b => hL k (by omega) b) k h1 h2).2

end Runs

/-! ## The state exists -/

/-- Six robots: `z` is robot 0, `e` robot 1, `b` robot 2, `i` robot 3; the other end is robot 5. -/
def sixGoalDropsState : Config 6 := ![!₂[0, 0], !₂[10, 0], !₂[1, -1], !₂[5, -2], !₂[-1, -3], !₂[-2, -4]]

/-- **The hypotheses on the state can hold** for six robots with distinct positions and ends that are not level. -/
theorem sixGoalDrops_example : Function.Injective sixGoalDropsState ∧ Broad sixGoalDropsState ∧ ¬ Level sixGoalDropsState ∧ SixGoalDropsIn 1 sixGoalDropsState 1 0 2 3 := by
  refine ⟨fun a b h => ?_, ⟨0, 1, by simp [sixGoalDropsState]⟩, ?_, ?_⟩
  · have h0 := congrArg (fun x : P => x 0) h
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; norm_num [sixGoalDropsState] at h0)
  · rintro ⟨a, b, ⟨h1, h2⟩, h3⟩
    have a5 : a = 5 := by
      by_contra ha
      by_cases hb : b = 5
      · rw [hb] at h1
        fin_cases a <;> norm_num [sixGoalDropsState] at h1
      · have := (h2 5 (Ne.symm ha) (Ne.symm hb)).1
        fin_cases a <;> norm_num [sixGoalDropsState] at this
    have b1 : b = 1 := by
      by_contra hb
      have := (h2 1 (by rw [a5]; decide) (Ne.symm hb)).2
      fin_cases b <;> norm_num [sixGoalDropsState] at this
    rw [a5, b1] at h3
    norm_num [sixGoalDropsState] at h3
  · refine ⟨fun l hl => ?_, ?_, fun l h1 h2 => ?_, fun l h1 => ?_, ⟨4, ?_⟩, ?_, by decide, fun l hl => ?_, fun l hl => ?_, ?_⟩
    · left; fin_cases l <;> first | exact absurd rfl hl | norm_num [sixGoalDropsState]
    · norm_num [sixGoalDropsState]
    · fin_cases l <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [sixGoalDropsState]
    · fin_cases l <;> first | exact absurd rfl h1 | norm_num [sixGoalDropsState]
    · norm_num [sixGoalDropsState]
    · norm_num [sixGoalDropsState]
    · fin_cases l <;> first | (exfalso; norm_num [sixGoalDropsState] at hl; done) | norm_num [sixGoalDropsState]
    · fin_cases l <;> first | decide | (exfalso; norm_num [sixGoalDropsState] at hl)
    · norm_num [sixGoalDropsState]

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalDrops
