module

public import MobilityMatters.Survey.Separation.Opaque.SixGoal

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): six robots, departures at one top level

Hub task #7441 (continues #7428, `Opaque/SixGoal.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for
[Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the ends that go inside belong to Lemma 3, pp. 18-19).
**`SixGoalFew χ 6 D` stays OPEN for every `D`, and `Goal3` for six robots stays OPEN.**  Proved here: as long as the top level (the highest level of the team) is the same,
one of the two ends of six robots goes inwards at most once, so within 30 epochs the top level drops or the ends are level.  `SixGoalFewRoundsLevels χ 6 5` is proved for every start (`sixGoalTwoTops_levels`, in `SixGoalTwoTops`), so level ends follow within 180 epochs from every start of six robots (`sixGoalTwoTops_level`).  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not results.  `Outer o p e`: `e` is the end of
the side `o` (`1` or `-1`).  `Broad p`: not all robots are in one column.  `Level p`: the ends are level.  `FiveLosses.DepartsAt o p q`: the end of the side `o` goes inwards in this round.  A top
robot is one on the highest level.  "Round" as a hypothesis means: `Chooser χ`, distinct positions, `Broad`, and every robot has its view as it is or turned over (`s i = ±1`).  "Window" means:
`Chooser χ`, `Run`, `Broad` at the start, and the ends are not level in the rounds of the window, its last one included.  "`z` rests on top" means: in the whole window `z` keeps its place and nobody is higher.

| source | Lean name | status |
|---|---|---|
| p. 23, `Goal3` for six robots in `K` epochs | `FiveCircleFlagGoal χ 6 K` | OPEN for every `K`, neither proved nor refuted |
| one end goes inwards in at most `D` rounds before level ends | `SixGoal.SixGoalFew χ 6 D` | OPEN for every `D`, neither proved nor refuted |
| an end that goes inwards is on the top level and ends the round lower | `sixGoalFewRounds_leaves` | PROVED for every `n`, hypotheses: Round, not `Level` |
| the top level never rises | `sixGoalFewRounds_below`; in a run `sixGoalFewRounds_anti` | PROVED for every `n`, hypotheses: Round (in a run: `Chooser χ`, `Run`, `Broad` at the start), not `Level` |
| an end goes inwards: it and a lower robot are further out than each other top robot | `sixGoalFewRounds_two` | PROVED for every `n`, hypotheses: Round, not `Level` |
| a side with at most two robots further out than `z`, two of them there and all below the top level at the start: its end does not go inwards | `sixGoalFewRounds_none` | PROVED for every `n`, hypotheses: Window, `z` rests on top, `SixGoalFewRoundsTwo` at the end of the window |
| **a side with at most two robots further out than `z`: its end goes inwards at most once** | `sixGoalFewRounds_once` | PROVED for every `n`, hypotheses: Window, `z` rests on top, `SixGoalFewRoundsTwo` at the end of the window |
| a top robot between the ends at the end of a window with one top level rested in the whole window | `sixGoalFewRounds_back`, `sixGoalFewRounds_rests` | PROVED for every `n`, hypotheses: Round and not `Level`; in a run Window (the last round may have level ends) and `SixGoalFewRoundsSame` |
| **one top level: one of the two ends goes inwards at most once** (`SixGoalFew` with `D = 1` in such a window) | `sixGoalFewRounds_same`, `sixGoalFewRounds_few` | PROVED for `n ≤ 6`, hypotheses: Window, `SixGoalFewRoundsSame` |
| **one top level lasts fewer than `2 (2 n + 3)` epochs before level ends**, 30 for six robots | `sixGoalFewRounds_epochs` | PROVED for `n ≤ 6`, hypotheses: Window, `SixGoalFewRoundsSame` |
| the top level drops in a round: an end on top goes inwards, or no end is on top and two top robots sink | `sixGoalFewRounds_drop` | PROVED for every `n`, hypotheses: Round, everybody ends the round below the old top level |
| an active end with somebody above it that ends the round below the top level sees no top robot | `sixGoalFewRounds_blind` | PROVED for every `n`, hypotheses: distinct positions, `Broad`, signs |
| after a drop to one top robot `z`: the end of a side with at most two robots further out does not go inwards | `sixGoalFewRounds_alone` | PROVED for every `n`, hypotheses: Window, `z` rests on top, at the start `z` is no end and alone on the top level and in its column, `SixGoalFewRoundsTwo` at the end |
| the same: at most `2 n + 2` epochs, 14 for six robots | `sixGoalFewRounds_aloneEpochs` | PROVED for `n ≤ 6`, hypotheses: Window, `z` rests on top, at the start `z` is no end and alone on the top level and in its column |
| **the ends go inwards at at most five top levels before level ends**, six robots, every start | `sixGoalTwoTops_levels` (`SixGoalFewRoundsLevels χ 6 5`, in `SixGoalTwoTops`) | PROVED for `n = 6`, hypothesis: `Chooser χ` (in the definition: `Run`, no level ends); the definition also follows from a bound `K` on all rounds in which an end goes inwards (`sixGoalFewRounds_of_rounds`) |
| level ends from every start within `2 (2 n + 3) (K + 1)` epochs, `30 (K + 1)` for six robots | `sixGoalFewRounds_count`, `sixGoalFewRounds_level` | PROVED from `SixGoalFewRoundsLevels χ n K` in the run at hand (`_count`); for six robots with `K = 5` this is proved for every start (`sixGoalTwoTops_levels`, in `SixGoalTwoTops`); other hypotheses: `Chooser χ`, `0 < n`, `n ≤ 6` |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The argument

1. *A side with three robots is not needed.*  The bound asks for ONE end, and with six robots a robot has at most two robots strictly further out on one of its two sides (`sixGoalFewRounds_small`).
2. Let `z` be a top robot that rests.  When the end `e` of a side goes inwards, `e` and a robot `h` on the heir place are further out than `z`, and both are below the top level after the round.  If
   there is no third robot, this side comes back to the top level only by a climb of its end.  Then `SixGoal.SixGoalTwo` holds, and the end does not go inwards again.
3. Take a window with one top level and the last round in it in which an end goes inwards.  Its partner is a top robot between the ends.  Nobody between the ends comes to the top level and an end
   that goes inwards leaves it, so this partner rested on the top level in the whole window.  With 1 and 2 one of the two ends goes inwards at most once.
4. Each end goes inwards in every `2 n + 3` epochs before level ends (`SixGoal.sixGoal_departs`).  So in 30 epochs with six robots the top level drops between two departures.

## Which lemmas hold for every number of robots

All but those with `n ≤ 6` in the table.  The number six is used only in `sixGoalFewRounds_small`; seven robots can have three on each side of `z`.  A linear bound in Theorem 1 along this way needs a
bound on the levels, and for seven robots or more also one for a side with three robots.

## The search

None was made for this file: the runs of #7428 (30018 of six robots, 8562 of seven) had no second round in which an end goes inwards before level ends.  They were not exact and sampled the
free places of the program, so special positions that a bad choice `χ` could aim at are not covered.  No theorem uses them.

## What is left, as a flat list

1. `SixGoalFewRoundsLevels χ 6 K` for `K < 5`: proved for `K = 5` for every start (`sixGoalTwoTops_levels`, in `SixGoalTwoTops`).  By `sixGoalFewRounds_drop` the top level drops when an end goes inwards while all other top robots sink, or when two or more top robots sink while both
   ends are low.  Not excluded, and not shown to happen: that this repeats, with an end that goes inwards at each of the lower levels.
2. `SixGoalFew χ 6 D`: open, since the end that goes inwards at most once may be another one at each level.  Level ends do not need it, by `sixGoalFewRounds_level`.
3. From level ends to `Goal3` for six robots, and Theorem 1 for more than five robots.
-/

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalFewRounds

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
open MobilityMatters.Survey.Separation.Opaque.FiveFirstPair
open MobilityMatters.Survey.Separation.Opaque.FiveCircleFlag
open MobilityMatters.Survey.Separation.Opaque.FiveGoal
open MobilityMatters.Survey.Separation.Opaque.SixGoal

noncomputable section

open Classical

/-! ## One round, every number of robots -/

section Round

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o M : ℝ} {b e f i j z : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- An end that goes inwards is on the top level, and it ends the round lower. -/
theorem sixGoalFewRounds_leaves (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ¬ Level p) (ho : o = 1 ∨ o = -1)
    (he : Outer o p e) (hlt : o * step5 χ n m col τ s p e 0 < o * p e 0) : (∀ i, p i 1 ≤ p e 1) ∧ step5 χ n m col τ s p e 1 < p e 1 := by
  obtain ⟨c, h, G⟩ := fiveGoal_go hχ hp hb hs hL ho he hlt
  exact ⟨G.top, by linarith [G.dep, G.xc]⟩

/-- **No round brings a robot above the highest level**, for every number of robots. -/
theorem sixGoalFewRounds_below (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ¬ Level p) (top : ∀ i, p i 1 ≤ p z 1) (j : Fin n) :
    step5 χ n m col τ s p j 1 ≤ p z 1 := by
  have R := round5 (col := col) hχ hp (σ := τ) hs
  have ends : ∀ o, o = 1 ∨ o = -1 → Outer o p j → step5 χ n m col τ s p j 1 ≤ p z 1 := fun o ho he => by
    by_cases hσ : j ∈ τ
    swap
    · rw [R.idle j hσ]; exact top j
    by_cases hov : Over p j
    · obtain ⟨-, ⟨k, -, h1⟩, -⟩ := R.climb o j ho hb he hσ hov
      rw [h1]; exact top k
    · rcases R.top o j ho hb he hov with h | ⟨-, h⟩ | ⟨h, -⟩
      · rw [h]; exact top j
      · rw [h]; exact top j
      · exact (sixGoalFewRounds_leaves hχ hp hb hs hL ho he h).2.le.trans (top j)
  by_cases h1 : Outer 1 p j
  · exact ends 1 (Or.inl rfl) h1
  by_cases h2 : Outer (-1) p j
  · exact ends (-1) (Or.inr rfl) h2
  rcases sixGoal_inner (τ := τ) (col := col) hχ hp hb hs top h1 h2 with h | h
  · rw [h]; exact top j
  · exact h.le

/-- **Who is on the old top level after a round and is no end was there before it, was no end, and rested**, for every number of robots. -/
theorem sixGoalFewRounds_back (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ¬ Level p)
    (top : ∀ i, p i 1 ≤ step5 χ n m col τ s p z 1) (n1 : ¬ Outer 1 (step5 χ n m col τ s p) z) (n2 : ¬ Outer (-1) (step5 χ n m col τ s p) z) :
    ¬ Outer 1 p z ∧ ¬ Outer (-1) p z ∧ step5 χ n m col τ s p z = p z := by
  have R := round5 (col := col) hχ hp (σ := τ) hs
  have ends : ∀ o, o = 1 ∨ o = -1 → ¬ Outer o (step5 χ n m col τ s p) z → ¬ Outer o p z := fun o ho hq he => by
    by_cases hd : FiveLosses.DepartsAt o p (step5 χ n m col τ s p)
    · obtain ⟨e', he', hlt⟩ := hd
      obtain rfl := outer_unique he' he
      exact absurd (sixGoalFewRounds_leaves hχ hp hb hs hL ho he hlt).2 (not_lt.2 (top _))
    · exact hq (sixGoal_outer R hb ho he hd).1
  have m1 := ends 1 (Or.inl rfl) n1
  have m2 := ends (-1) (Or.inr rfl) n2
  obtain ⟨w, -, hw⟩ := Finset.univ.exists_max_image (fun i => p i 1) ⟨z, Finset.mem_univ _⟩
  exact ⟨m1, m2, (sixGoal_inner (τ := τ) (col := col) (z := w) hχ hp hb hs (fun i => hw i (Finset.mem_univ _)) m1 m2).resolve_right (not_lt.2 (top w))⟩

/-- **What an end `e` that goes inwards leaves behind**, seen from a top robot `z` that is not `e`: `e` and another robot `h` are further out than `z`, and `h` is lower. -/
theorem sixGoalFewRounds_two (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hL : ¬ Level p) (ho : o = 1 ∨ o = -1)
    (top : ∀ i, p i 1 ≤ p z 1) (ze : z ≠ e) (he : Outer o p e) (hlt : o * step5 χ n m col τ s p e 0 < o * p e 0) :
    p e 1 = p z 1 ∧ o * p z 0 < o * p e 0 ∧ ∃ h, h ≠ e ∧ o * p z 0 < o * p h 0 ∧ p h 1 < p z 1 := by
  obtain ⟨c, h, G⟩ := fiveGoal_go hχ hp hb hs hL ho he hlt
  have le : p e 1 = p z 1 := le_antisymm (top e) (G.top z)
  have xe := fiveGoal_strict he G.top ze
  have xh := fiveGoal_strict he G.top G.he
  have zc : o * p z 0 ≤ o * p c 0 := not_lt.1 fun h' => fiveGoal_level_block ho h' xe (by rw [G.lc, le]) G.lc.symm (StageInside.sees_symm G.sc)
  have ch : o * p c 0 < o * p h 0 := by linarith [G.x1, G.x2, G.xc]
  refine ⟨le, xe, h, G.he, by linarith, lt_of_le_of_ne (top h) fun h' => ?_⟩
  exact fiveGoal_level_block ho ch xh (by rw [G.lc, h', le]) G.lc.symm (StageInside.sees_symm G.sc)

/-- **A round in which the top level drops**, for every number of robots: an end is on the top level and goes inwards, or no end is on the top level and
two top robots between the ends sink. -/
theorem sixGoalFewRounds_drop (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (top : ∀ i, p i 1 ≤ p z 1)
    (drop : ∀ i, step5 χ n m col τ s p i 1 < p z 1) :
    (∃ o e, (o = 1 ∨ o = -1) ∧ Outer o p e ∧ p e 1 = p z 1 ∧ o * step5 χ n m col τ s p e 0 < o * p e 0) ∨
      ((∀ o e, (o = 1 ∨ o = -1) → Outer o p e → p e 1 < p z 1) ∧ ∃ i j, i ≠ j ∧ p i 1 = p z 1 ∧ p j 1 = p z 1 ∧
        FiveFirstPairSunk p i (step5 χ n m col τ s p i) ∧ FiveFirstPairSunk p j (step5 χ n m col τ s p j)) := by
  have R := round5 (col := col) hχ hp (σ := τ) hs
  by_cases H : ∃ o e, (o = 1 ∨ o = -1) ∧ Outer o p e ∧ p e 1 = p z 1
  · obtain ⟨o, e, ho, he, le⟩ := H
    refine Or.inl ⟨o, e, ho, he, le, ?_⟩
    have h0 := drop e
    rcases R.top o e ho hb he (fun ⟨i, h⟩ => not_lt.2 (top i) (by rwa [← le])) with h | ⟨-, h⟩ | ⟨h, -⟩
    · rw [h, le] at h0; exact absurd h0 (lt_irrefl _)
    · rw [h, le] at h0; exact absurd h0 (lt_irrefl _)
    · exact h
  · have low : ∀ o e, (o = 1 ∨ o = -1) → Outer o p e → p e 1 < p z 1 := fun o e ho he => lt_of_le_of_ne (top e) fun h => H ⟨o, e, ho, he, h⟩
    have sunk : ∀ i, p i 1 = p z 1 → FiveFirstPairSunk p i (step5 χ n m col τ s p i) ∧ ∃ k, k ≠ i ∧ p k 1 = p z 1 := fun i hi => by
      have n1 : ¬ Outer 1 p i := fun h => (low 1 i (Or.inl rfl) h).ne hi
      have n2 : ¬ Outer (-1) p i := fun h => (low (-1) i (Or.inr rfl) h).ne hi
      have h0 := drop i
      have hσ : i ∈ τ := by
        by_contra h
        rw [R.idle i h, hi] at h0; exact lt_irrefl _ h0
      obtain ⟨a, b, K, ⟨h1, -⟩ | ⟨h1, h2⟩⟩ := fiveGoal_high (fiveGoal_turn (col := col) hχ hp hb hs n1 n2 hσ (Or.inl rfl)) (by rw [hi]; exact top)
      · rw [h1, hi] at h0; exact absurd h0 (lt_irrefl _)
      · rcases h2 with h2 | h2
        · exact ⟨h1, a, K.na, by rw [← h2, hi]⟩
        · exact ⟨h1, b, K.nb, by rw [← h2, hi]⟩
    obtain ⟨h1, k, kz, hk⟩ := sunk z rfl
    exact Or.inr ⟨low, z, k, kz.symm, rfl, hk, h1, (sunk k hk).1⟩

/-- **An active end with somebody above it that does not come to the top level sees no top robot**, for every number of robots.  So in a round in which the top level drops each end
that climbs has all top robots hidden from it. -/
theorem sixGoalFewRounds_blind (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hσ : e ∈ τ) (hov : Over p e)
    (low : step5 χ n m col τ s p e 1 < p z 1) (hi : p i 1 = p z 1) : ¬ SeesOpaque p e i := fun h => by
  linarith [(fiveGoal_far (col := col) (χ := χ) hp hb hs ho he hσ hov (Or.inr h)).1]

end Round

/-! ## A top robot that rests, and a side with at most two robots -/

section Runs

variable {n m N K : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o M : ℝ} {i j z : Fin n} {χ : Choice} {t u : ℕ → ℕ} {r r' T : ℕ}

/-- At most two robots are further out than `z` on the side `o`. -/
def SixGoalFewRoundsTwo (o : ℝ) (p : Config n) (z : Fin n) : Prop :=
  ∀ i j k, o * p z 0 < o * p i 0 → o * p z 0 < o * p j 0 → o * p z 0 < o * p k 0 → i = j ∨ i = k ∨ j = k

/-- **No departure on a side of two robots that are both below the top level**, for every number of robots, as long as the top robot `z` rests: the end of this side may climb, but it
does not go inwards at this top level. -/
theorem sixGoalFewRounds_none (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r)) (hz : ∀ k, r ≤ k → k ≤ T → c k z = c r z)
    (top : ∀ k, r ≤ k → k ≤ T → ∀ i, c k i 1 ≤ c r z 1) (ho : o = 1 ∨ o = -1) (hL : ∀ k, r ≤ k → k ≤ T → ¬ Level (c k)) (two : SixGoalFewRoundsTwo o (c T) z)
    (ij : i ≠ j) (xi : o * c r z 0 < o * c r i 0) (xj : o * c r z 0 < o * c r j 0) (low : ∀ l, o * c r z 0 < o * c r l 0 → c r l 1 < c r z 1) :
    ∀ k, r ≤ k → k ≤ T → ¬ FiveLosses.DepartsAt o (c k) (c (k + 1)) := by
  have hB := run_broad hχ hr hb
  have fwd : ∀ k k' l, r ≤ k → k ≤ k' → k' ≤ T → o * c k z 0 < o * c k l 0 → o * c k' z 0 < o * c k' l 0 := fun k k' l h1 h2 h3 h => by
    have h4 := sixGoal_sides (r := k) (r' := k') (z := z) (j := l) hχ hr (hB k h1) h2 (fun a h5 h6 => by rw [hz a (h1.trans h5) (h6.trans h3), hz k h1 (h2.trans h3)])
      (fun a h5 h6 => by rw [hz k h1 (h2.trans h3)]; exact top a (h1.trans h5) (h6.trans h3)) ho h
    rwa [hz k' (h1.trans h2) h3, ← hz k h1 (h2.trans h3)]
  have top' : ∀ k, r ≤ k → k ≤ T → ∀ l, c k l 1 ≤ c k z 1 := fun k h1 h2 l => by rw [hz k h1 h2]; exact top k h1 h2 l
  have xi' := fun k h1 h2 => fwd r k i le_rfl h1 h2 xi
  have xj' := fun k h1 h2 => fwd r k j le_rfl h1 h2 xj
  have only : ∀ k, r ≤ k → k ≤ T → ∀ l, o * c k z 0 < o * c k l 0 → l = i ∨ l = j := fun k h1 h2 l h => by
    rcases two l i j (fwd k T l h1 h2 le_rfl h) (xi' T (h1.trans h2) le_rfl) (xj' T (h1.trans h2) le_rfl) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h ij
  -- both robots are low, or the end has climbed
  have key : ∀ k, r ≤ k → k ≤ T → (∀ l, o * c k z 0 < o * c k l 0 → c k l 1 < c k z 1) ∨ ∃ e j', SixGoalTwo o (c k) e z j' ∧ ∀ l, o * c k z 0 < o * c k l 0 → l = e ∨ l = j' := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => Or.inl low
    | succ k hk ih =>
      intro hk'
      have kT : k ≤ T := by omega
      obtain ⟨s, hs, es⟩ := hr.step k
      have inj := hr.inj k
      have zz : c (k + 1) z = c k z := by rw [hz (k + 1) (by omega) hk', hz k hk kT]
      have tn : ∀ l, c (k + 1) l 1 ≤ c k z 1 := fun l => by rw [← zz]; exact top' (k + 1) (by omega) hk' l
      rcases ih kT with X | ⟨e, j', H, tw⟩
      swap
      · right
        have H' : SixGoalTwo o (c (k + 1)) e z j' := by
          rw [es]; exact H.next_round hχ inj (hB k hk) hs (hL k hk kT) ho tw (by rw [← es]; exact zz) (by rw [← es]; exact tn)
        refine ⟨e, j', H', fun l hl => ?_⟩
        have e1 : o * c (k + 1) z 0 < o * c (k + 1) e 0 := by linarith [H'.gap, H'.near]
        have := only (k + 1) (by omega) hk' l hl
        have h2 := only (k + 1) (by omega) hk' e e1
        have h3 := only (k + 1) (by omega) hk' j' H'.gap
        have h4 := H'.je
        rcases this with h | h <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> rw [h, h2, h3] <;> first
          | exact Or.inl rfl
          | exact Or.inr rfl
          | exact absurd (h3.trans h2.symm) h4
      by_cases X' : ∀ l, o * c (k + 1) z 0 < o * c (k + 1) l 0 → c (k + 1) l 1 < c (k + 1) z 1
      · exact Or.inl X'
      right
      push Not at X'
      obtain ⟨b, hb1, hb2⟩ := X'
      have bij := only (k + 1) (by omega) hk' b hb1
      have xb : o * c k z 0 < o * c k b 0 := by
        rcases bij with h | h <;> rw [h]
        · exact xi' k hk kT
        · exact xj' k hk kT
      obtain ⟨j', jb, xj1, all⟩ : ∃ j', j' ≠ b ∧ o * c k z 0 < o * c k j' 0 ∧ ∀ l, l = i ∨ l = j → l = b ∨ l = j' := by
        rcases bij with h | h <;> rw [h]
        · exact ⟨j, ij.symm, xj' k hk kT, fun l h => h⟩
        · exact ⟨i, ij, xi' k hk kT, fun l h => h.symm⟩
      have lb := X b xb
      have up : c (k + 1) b 1 = c k z 1 := le_antisymm (tn b) (by rw [← zz]; exact hb2)
      have hO : Outer o (c k) b := by
        by_contra hO
        by_cases hO' : Outer (-o) (c k) b
        · linarith [hO'.le z]
        have n12 : ¬ Outer 1 (c k) b ∧ ¬ Outer (-1) (c k) b := by
          rcases ho with rfl | rfl
          · exact ⟨hO, hO'⟩
          · exact ⟨by rwa [neg_neg] at hO', hO⟩
        rcases sixGoal_inner (τ := σ k) (col := col) hχ inj (hB k hk) hs (top' k hk kT) n12.1 n12.2 with h | h
        · rw [← es] at h; rw [h] at up; exact lb.ne up
        · rw [← es] at h; exact h.ne up
      have act : b ∈ σ k := by
        by_contra h
        rw [(run_rounds hχ hr k).idle b h] at up; exact lb.ne up
      refine ⟨b, j', ?_, fun l hl => all l (only (k + 1) (by omega) hk' l hl)⟩
      rw [es]
      refine SixGoalTwo.arrive hχ inj (hB k hk) hs (hL k hk kT) ho hO act (top' k hk kT) lb (fun l hl => not_lt.1 fun h => (X l h).ne hl) jb xj1
        (by rw [← es]; exact zz) (by rw [← es]; exact tn) (by rw [← es]; exact up)
  intro k h1 h2 hd
  obtain ⟨s, hs, es⟩ := hr.step k
  rcases key k h1 h2 with X | ⟨e, j', H, tw⟩
  · obtain ⟨e, he, hlt⟩ := hd
    have ze : z ≠ e := fun h => by
      rw [← h] at he; exact not_lt.2 (he.le i) (xi' k h1 h2)
    rw [es] at hlt
    obtain ⟨h3, h4, -⟩ := sixGoalFewRounds_two hχ (hr.inj k) (hB k h1) hs (hL k h1 h2) ho (top' k h1 h2) ze he hlt
    exact (X e h4).ne h3
  · rw [es] at hd
    exact H.stay hχ (hr.inj k) (hB k h1) hs (hL k h1 h2) ho tw hd

/-- **At most one departure on a side with at most two robots, while the top robot `z` rests**, for every number of robots. -/
theorem sixGoalFewRounds_once (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r)) (hz : ∀ k, r ≤ k → k ≤ T → c k z = c r z)
    (top : ∀ k, r ≤ k → k ≤ T → ∀ i, c k i 1 ≤ c r z 1) (ho : o = 1 ∨ o = -1) (hL : ∀ k, r ≤ k → k ≤ T → ¬ Level (c k)) (two : SixGoalFewRoundsTwo o (c T) z)
    {k k' : ℕ} (h1 : r ≤ k) (h2 : k < k') (h3 : k' ≤ T) (d : FiveLosses.DepartsAt o (c k) (c (k + 1))) : ¬ FiveLosses.DepartsAt o (c k') (c (k' + 1)) := by
  have hB := run_broad hχ hr hb
  have kT : k ≤ T := by omega
  have k1 : k + 1 ≤ T := by omega
  obtain ⟨s, hs, es⟩ := hr.step k
  have inj := hr.inj k
  have zk := hz k h1 kT
  have zz : c (k + 1) z = c k z := by rw [hz (k + 1) (by omega) k1, zk]
  have tk : ∀ l, c k l 1 ≤ c k z 1 := fun l => by rw [zk]; exact top k h1 kT l
  obtain ⟨e, he, hlt⟩ := d
  have ze : z ≠ e := fun h => by rw [← h, zz] at hlt; exact lt_irrefl _ hlt
  rw [es] at hlt
  obtain ⟨le, xe, h, hne, xh, lh⟩ := sixGoalFewRounds_two hχ inj (hB k h1) hs (hL k h1 kT) ho tk ze he hlt
  have le' := (sixGoalFewRounds_leaves hχ inj (hB k h1) hs (hL k h1 kT) ho he hlt).2
  have side : ∀ l, o * c k z 0 < o * c k l 0 → o * c (k + 1) z 0 < o * c (k + 1) l 0 := fun l hl => by
    rw [zz, es]; exact sixGoal_side hχ inj (hB k h1) hs tk ho hl
  have xe1 := side e xe
  have xh1 := side h xh
  have lh' : c (k + 1) h 1 < c k z 1 := by
    have n12 : ¬ Outer 1 (c k) h ∧ ¬ Outer (-1) (c k) h := by
      have a1 : ¬ Outer o (c k) h := fun h' => hne (outer_unique h' he)
      have a2 : ¬ Outer (-o) (c k) h := fun h' => by linarith [h'.le z]
      rcases ho with rfl | rfl
      · exact ⟨a1, a2⟩
      · exact ⟨by rwa [neg_neg] at a2, a1⟩
    rw [es]
    rcases sixGoal_inner (τ := σ k) (col := col) hχ inj (hB k h1) hs tk n12.1 n12.2 with h' | h'
    · rw [h']; exact lh
    · exact h'
  have z1 := hz (k + 1) (by omega) k1
  refine sixGoalFewRounds_none (r := k + 1) (i := e) (j := h) (z := z) hχ hr (hB _ (by omega)) (fun a a1 a2 => by rw [hz a (by omega) a2, z1])
    (fun a a1 a2 => by rw [z1]; exact top a (by omega) a2) ho (fun a a1 a2 => hL a (by omega) a2) two hne.symm xe1 xh1 (fun l hl => ?_) k' h2 h3
  have fwd : ∀ l, o * c (k + 1) z 0 < o * c (k + 1) l 0 → o * c T z 0 < o * c T l 0 := fun l hl => by
    have h4 := sixGoal_sides (r := k + 1) (r' := T) (z := z) (j := l) hχ hr (hB _ (by omega)) k1 (fun a a1 a2 => by rw [hz a (by omega) a2, z1])
      (fun a a1 a2 => by rw [z1]; exact top a (by omega) a2) ho hl
    rwa [hz T (by omega) le_rfl, ← z1]
  rw [zz]
  rcases two l e h (fwd l hl) (fwd e xe1) (fwd h xh1) with h' | h' | h'
  · rw [h', es, ← le]; exact le'
  · rw [h']; exact lh'
  · exact absurd h'.symm hne

/-- **After a drop to one top robot between the ends**, for every number of robots: if `z` is alone on the top level and alone in its column, and rests from then on, then the end of a
side with at most two robots further out than `z` does not go inwards at all at this level. -/
theorem sixGoalFewRounds_alone (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r)) (hz : ∀ k, r ≤ k → k ≤ T → c k z = c r z)
    (top : ∀ k, r ≤ k → k ≤ T → ∀ i, c k i 1 ≤ c r z 1) (ho : o = 1 ∨ o = -1) (hL : ∀ k, r ≤ k → k ≤ T → ¬ Level (c k)) (two : SixGoalFewRoundsTwo o (c T) z)
    (n1 : ¬ Outer 1 (c r) z) (n2 : ¬ Outer (-1) (c r) z) (alone : ∀ l, l ≠ z → c r l 1 < c r z 1 ∧ c r l 0 ≠ c r z 0) :
    ∀ k, r ≤ k → k ≤ T → ¬ FiveLosses.DepartsAt o (c k) (c (k + 1)) := by
  intro k h1 h2 hd
  have hB := run_broad hχ hr hb
  have zk := hz k h1 h2
  have tk : ∀ l, c k l 1 ≤ c k z 1 := fun l => by rw [zk]; exact top k h1 h2 l
  have fwd : ∀ o' : ℝ, (o' = 1 ∨ o' = -1) → ∀ l, o' * c r z 0 < o' * c r l 0 → o' * c k z 0 < o' * c k l 0 := fun o' ho' l hl => by
    have := sixGoal_sides (r := r) (r' := k) (z := z) (j := l) hχ hr hb h1 (fun a a1 a2 => hz a a1 (a2.trans h2)) (fun a a1 a2 => top a a1 (a2.trans h2)) ho' hl
    rwa [zk]
  -- who is further out than `z` now was further out at the start
  have bwd : ∀ l, o * c k z 0 < o * c k l 0 → o * c r z 0 < o * c r l 0 := fun l hl => by
    have lz : l ≠ z := fun h => by rw [h] at hl; exact lt_irrefl _ hl
    by_contra hno
    have h3 : o * c r l 0 ≠ o * c r z 0 := fun h => (alone l lz).2 (by rcases ho with rfl | rfl <;> linarith)
    have h4 := lt_of_le_of_ne (not_lt.1 hno) h3
    linarith [fwd (-o) (fiveInside_neg ho) l (by linarith)]
  obtain ⟨e, he, hlt⟩ := hd
  have ze : z ≠ e := fun h => by
    obtain ⟨b, hB'⟩ := exists_outer (hr.inj r) z ho
    have zb : z ≠ b := fun h' => by
      rw [← h'] at hB'
      rcases ho with rfl | rfl
      · exact n1 hB'
      · exact n2 hB'
    have h3 : o * c r z 0 < o * c r b 0 := (hB' z zb).resolve_right fun h' => (alone b zb.symm).2 h'.1.symm
    rw [← h] at he
    exact not_lt.2 (he.le b) (fwd o ho b h3)
  obtain ⟨s, hs, es⟩ := hr.step k
  rw [es] at hlt
  obtain ⟨-, xe, h, hne, xh, -⟩ := sixGoalFewRounds_two hχ (hr.inj k) (hB k h1) hs (hL k h1 h2) ho tk ze he hlt
  refine sixGoalFewRounds_none hχ hr hb hz top ho hL two hne.symm (bwd e xe) (bwd h xh) (fun l hl => (alone l fun h' => ?_).1) k h1 h2 ⟨e, he, by rw [es]; exact hlt⟩
  rw [h'] at hl; exact lt_irrefl _ hl

/-! ## Windows in which the top level is the same -/

/-- The top level is `M` in the rounds from `s` to `T`. -/
def SixGoalFewRoundsSame (c : ℕ → Config n) (M : ℝ) (s T : ℕ) : Prop := ∀ k, s ≤ k → k ≤ T → (∀ i, c k i 1 ≤ M) ∧ ∃ i, c k i 1 = M

/-- **A top robot that is no end at the end of such a window rested in the whole window**, for every number of robots. -/
theorem sixGoalFewRounds_rests (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r)) (H : SixGoalFewRoundsSame c M r T) (hL : ∀ k, r ≤ k → k < T → ¬ Level (c k))
    (lz : c T z 1 = M) (n1 : ¬ Outer 1 (c T) z) (n2 : ¬ Outer (-1) (c T) z) : ∀ k, r ≤ k → k ≤ T → c k z = c T z := by
  have hB := run_broad hχ hr hb
  have key : ∀ d k, k + d = T → r ≤ k → c k z = c T z ∧ ¬ Outer 1 (c k) z ∧ ¬ Outer (-1) (c k) z := by
    intro d
    induction d with
    | zero => intro k hk _; obtain rfl : k = T := by omega
              exact ⟨rfl, n1, n2⟩
    | succ d ih =>
      intro k hk h1
      obtain ⟨e1, m1, m2⟩ := ih (k + 1) (by omega) (by omega)
      obtain ⟨s, hs, es⟩ := hr.step k
      have top : ∀ i, c k i 1 ≤ c (k + 1) z 1 := fun i => by rw [e1, lz]; exact (H k h1 (by omega)).1 i
      rw [es] at m1 m2 top
      obtain ⟨a1, a2, a3⟩ := sixGoalFewRounds_back hχ (hr.inj k) (hB k h1) hs (hL k h1 (by omega)) top m1 m2
      exact ⟨by rw [← a3, ← es, e1], a1, a2⟩
  exact fun k h1 h2 => (key (T - k) k (by omega) h1).1

/-- With at most six robots a robot has on one of its two sides at most two robots strictly further out. -/
theorem sixGoalFewRounds_small (hn : n ≤ 6) (p : Config n) (z : Fin n) : SixGoalFewRoundsTwo 1 p z ∨ SixGoalFewRoundsTwo (-1) p z := by
  by_contra h
  obtain ⟨h1, h2⟩ := not_or.1 h
  unfold SixGoalFewRoundsTwo at h1 h2
  push Not at h1 h2
  obtain ⟨a, b, d, xa, xb, xd, ab, ad, bd⟩ := h1
  obtain ⟨e, f, g, xe, xf, xg, ef, eg, fg⟩ := h2
  have ne : ∀ i j, 1 * p z 0 < 1 * p i 0 → -1 * p z 0 < -1 * p j 0 → i ≠ j := fun i j h h' e => by rw [e] at h; linarith
  have nz : ∀ i, 1 * p z 0 < 1 * p i 0 → z ≠ i := fun i h e => by rw [← e] at h; exact lt_irrefl _ h
  have nz' : ∀ i, -1 * p z 0 < -1 * p i 0 → z ≠ i := fun i h e => by rw [← e] at h; exact lt_irrefl _ h
  have hl : [z, a, b, d, e, f, g].Nodup := by
    simp [nz a xa, nz b xb, nz d xd, nz' e xe, nz' f xf, nz' g xg, ab, ad, bd, ef, eg, fg, ne a e xa xe, ne a f xa xf, ne a g xa xg, ne b e xb xe, ne b f xb xf, ne b g xb xg,
      ne d e xd xe, ne d f xd xf, ne d g xd xg]
  have := hl.length_le_card
  rw [Fintype.card_fin] at this
  simp at this
  omega

/-- **While the top level is the same, one of the two ends goes inwards at most once**, for at most six robots: no two rounds of one kind together with two of the other. -/
theorem sixGoalFewRounds_same (hn : n ≤ 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r)) (H : SixGoalFewRoundsSame c M r T)
    (hL : ∀ k, r ≤ k → k ≤ T → ¬ Level (c k)) {a a' b b' : ℕ} (a1 : r ≤ a) (a2 : a < a') (a3 : a' ≤ T) (b1 : r ≤ b) (b2 : b < b') (b3 : b' ≤ T)
    (da : FiveLosses.DepartsAt 1 (c a) (c (a + 1))) (da' : FiveLosses.DepartsAt 1 (c a') (c (a' + 1)))
    (db : FiveLosses.DepartsAt (-1) (c b) (c (b + 1))) (db' : FiveLosses.DepartsAt (-1) (c b') (c (b' + 1))) : False := by
  have hB := run_broad hχ hr hb
  -- the last of the four rounds, with the partner `z` of the end that goes inwards
  obtain ⟨R, ra, rb, rT, o, ho, e, he, hlt⟩ : ∃ R, a' ≤ R ∧ b' ≤ R ∧ R ≤ T ∧ ∃ o : ℝ, (o = 1 ∨ o = -1) ∧ FiveLosses.DepartsAt o (c R) (c (R + 1)) := by
    rcases le_total a' b' with h | h
    · exact ⟨b', h, le_rfl, b3, -1, Or.inr rfl, db'⟩
    · exact ⟨a', le_rfl, h, a3, 1, Or.inl rfl, da'⟩
  have rR : r ≤ R := by omega
  obtain ⟨s, hs, es⟩ := hr.step R
  rw [es] at hlt
  obtain ⟨z, h, G⟩ := fiveGoal_go hχ (hr.inj R) (hB R rR) hs (hL R rR rT) ho he hlt
  have lz : c R z 1 = M := by
    obtain ⟨h1, i, h2⟩ := H R rR rT
    exact le_antisymm (h1 z) (by rw [← h2, G.lc]; exact G.top i)
  obtain ⟨f, hf⟩ := exists_outer (hr.inj R) z (fiveInside_neg ho)
  have zf : z ≠ f := fun h => hL R rR rT (by rw [← h] at hf; exact fiveGoal_level ho he hf G.ce G.top G.lc)
  obtain ⟨n1, n2⟩ := fiveGoal_mid ho he hf G.ce zf
  have rest := sixGoalFewRounds_rests (T := R) hχ hr hb (fun k h1 h2 => H k h1 (h2.trans rT)) (fun k h1 h2 => hL k h1 (by omega)) lz n1 n2
  have rest' : ∀ k, r ≤ k → k ≤ R → c k z = c r z := fun k h1 h2 => by rw [rest k h1 h2, rest r le_rfl rR]
  have top : ∀ k, r ≤ k → k ≤ R → ∀ i, c k i 1 ≤ c r z 1 := fun k h1 h2 i => by rw [rest r le_rfl rR, lz]; exact (H k h1 (h2.trans rT)).1 i
  have hL' : ∀ k, r ≤ k → k ≤ R → ¬ Level (c k) := fun k h1 h2 => hL k h1 (h2.trans rT)
  rcases sixGoalFewRounds_small hn (c R) z with tw | tw
  · exact sixGoalFewRounds_once hχ hr hb rest' top (Or.inl rfl) hL' tw a1 a2 ra da da'
  · exact sixGoalFewRounds_once hχ hr hb rest' top (Or.inr rfl) hL' tw b1 b2 rb db db'

/-- **`SixGoalFew` with the bound 1 in every window with one top level**, for at most six robots. -/
theorem sixGoalFewRounds_few (hn : n ≤ 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hb : Broad (c r)) (H : SixGoalFewRoundsSame c M r T)
    (hL : ∀ k, r ≤ k → k ≤ T → ¬ Level (c k)) : ∃ o : ℝ, (o = 1 ∨ o = -1) ∧ (sixGoalRounds o c r (T + 1)).card ≤ 1 := by
  have two : ∀ o : ℝ, ¬ (sixGoalRounds o c r (T + 1)).card ≤ 1 → ∃ a a', r ≤ a ∧ a < a' ∧ a' ≤ T ∧ FiveLosses.DepartsAt o (c a) (c (a + 1)) ∧
      FiveLosses.DepartsAt o (c a') (c (a' + 1)) := fun o h => by
    obtain ⟨a, ha, b, hb, ab⟩ := Finset.one_lt_card.1 (not_le.1 h)
    obtain ⟨ha, da⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb, db⟩ := Finset.mem_filter.1 hb
    have ha := Finset.mem_Ico.1 ha
    have hb := Finset.mem_Ico.1 hb
    rcases lt_or_gt_of_ne ab with h | h
    · exact ⟨a, b, ha.1, h, by omega, da, db⟩
    · exact ⟨b, a, hb.1, h, by omega, db, da⟩
  by_contra hno
  push Not at hno
  obtain ⟨a, a', a1, a2, a3, da, da'⟩ := two 1 (not_le.2 (hno 1 (Or.inl rfl)))
  obtain ⟨b, b', b1, b2, b3, db, db'⟩ := two (-1) (not_le.2 (hno (-1) (Or.inr rfl)))
  exact sixGoalFewRounds_same hn hχ hr hb H hL a1 a2 a3 b1 b2 b3 da da' db db'

/-- **The top level drops, or the ends are level, within `2 (2 n + 3)` epochs**, for at most six robots: fewer epochs than this fit in a window with one top level. -/
theorem sixGoalFewRounds_epochs (hn : n ≤ 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (f : Fin n) (hE : Epochs σ N t u) (hb : Broad (c (t 0)))
    (H : SixGoalFewRoundsSame c M (t 0) (t N)) (hL : ∀ r, t 0 ≤ r → r ≤ t N → ¬ Level (c r)) : N < 2 * (2 * n + 3) := by
  obtain ⟨o, ho, h⟩ := sixGoalFewRounds_few hn hχ hr hb H hL
  have h1 : (sixGoalRounds o c (t 0) (t N)).card ≤ 1 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (Nat.le_succ _)))).trans h
  have := sixGoal_epochs hχ hr f hE (fun r a b => hL r a b.le) ho h1
  omega

/-- **At most `2 n + 2` epochs at such a level**, for at most six robots: after a drop to one top robot `z` between the ends, alone in its column, `z` moves or the ends are level. -/
theorem sixGoalFewRounds_aloneEpochs (hn : n ≤ 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hE : Epochs σ N t u) (hb : Broad (c (t 0)))
    (hz : ∀ k, t 0 ≤ k → k ≤ t N → c k z = c (t 0) z) (top : ∀ k, t 0 ≤ k → k ≤ t N → ∀ i, c k i 1 ≤ c (t 0) z 1) (hL : ∀ k, t 0 ≤ k → k ≤ t N → ¬ Level (c k))
    (n1 : ¬ Outer 1 (c (t 0)) z) (n2 : ¬ Outer (-1) (c (t 0)) z) (alone : ∀ l, l ≠ z → c (t 0) l 1 < c (t 0) z 1 ∧ c (t 0) l 0 ≠ c (t 0) z 0) : N ≤ 2 * n + 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Nat.zero_le _
  have h01 : t 0 ≤ t 1 := hE.mono (Nat.zero_le 1) hN
  have key : ∀ o : ℝ, (o = 1 ∨ o = -1) → SixGoalFewRoundsTwo o (c (t N)) z → N ≤ 2 * n + 2 := fun o ho tw =>
    FiveLosses.one_sided hχ hr z hE (fun r a b => hL r a b.le) ho fun r a b => sixGoalFewRounds_alone hχ hr hb hz top ho hL tw n1 n2 alone r (h01.trans a) b.le
  rcases sixGoalFewRounds_small hn (c (t N)) z with h | h
  · exact key 1 (Or.inl rfl) h
  · exact key (-1) (Or.inr rfl) h

/-! ## Few top levels with a departure give level ends -/

/-- The highest level of a state. -/
def sixGoalFewRoundsTop (p : Config n) : ℝ := ⨆ i, p i 1

theorem sixGoalFewRounds_le (p : Config n) (i : Fin n) : p i 1 ≤ sixGoalFewRoundsTop p := le_ciSup (f := fun i => p i 1) (Set.finite_range _).bddAbove i

theorem sixGoalFewRounds_ex (p : Config n) (f : Fin n) : ∃ i, p i 1 = sixGoalFewRoundsTop p :=
  haveI : Nonempty (Fin n) := ⟨f⟩
  exists_eq_ciSup_of_finite (f := fun i => p i 1)

/-- **The highest level never rises** before the ends are level, for every number of robots. -/
theorem sixGoalFewRounds_anti (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (f : Fin n) (hb : Broad (c r)) (hrr : r ≤ r') (hL : ∀ k, r ≤ k → k < r' → ¬ Level (c k)) :
    sixGoalFewRoundsTop (c r') ≤ sixGoalFewRoundsTop (c r) := by
  induction r', hrr using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans ?_ (ih fun l a b => hL l a (by omega))
    obtain ⟨s, hs, es⟩ := hr.step k
    obtain ⟨z, hz⟩ := sixGoalFewRounds_ex (c k) f
    obtain ⟨i, hi⟩ := sixGoalFewRounds_ex (c (k + 1)) f
    rw [← hi, ← hz, es]
    exact sixGoalFewRounds_below hχ (hr.inj k) (run_broad hχ hr hb k hk) hs (hL k hk (by omega)) (fun i => by rw [hz]; exact sixGoalFewRounds_le _ i) i

/-- **What is left of the first step**: in every window without level ends, the ends go inwards at at most `K` different top levels.  A definition; proved for `n = 6`, `K = 5` for every start (`sixGoalTwoTops_levels`, in `SixGoalTwoTops`). -/
def SixGoalFewRoundsLevels (χ : Choice) (n K : ℕ) : Prop :=
  ∀ (m : ℕ) (col : Fin n → Fin m) (σ : RoundSchedule (Fin n)) (c : ℕ → Config n), Run (step5 χ) col σ c → ∀ s T, (∀ r, s ≤ r → r < T → ¬ Level (c r)) →
    ((departures c s T).image fun r => sixGoalFewRoundsTop (c r)).card ≤ K

/-- **Fewer than `2 (2 n + 3) (K + 1)` epochs before the ends are level**, for at most six robots, if the ends go inwards at at most `K` different top levels. -/
theorem sixGoalFewRounds_count (hn : n ≤ 6) (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (f : Fin n) (hE : Epochs σ N t u)
    (hL : ∀ r, t 0 ≤ r → r < t N → ¬ Level (c r)) (hK : ((departures c (t 0) (t N)).image fun r => sixGoalFewRoundsTop (c r)).card ≤ K) :
    N < 2 * (2 * n + 3) * (K + 1) := by
  by_contra hN
  have hN := not_lt.1 hN
  have hB : ∀ r, t 1 ≤ r → Broad (c r) := by
    have N0 : 0 < N := lt_of_lt_of_le (by positivity) hN
    refine run_broad hχ hr ?_
    have h1 := broad_of_epoch hr.inj (run_rounds hχ hr) (hE 0 N0).1 (two_robots hr f) fun r a b =>
      hL r a (b.trans_le ((hE 0 N0).2.trans (hE.mono (i := 1) N0 le_rfl)))
    exact run_broad hχ hr h1 _ (hE 0 N0).2
  set q := 2 * n + 3 with hq
  have block : ∀ l, q * (l + 1) ≤ N → ∀ o : ℝ, (o = 1 ∨ o = -1) → ∃ r, t (q * l) ≤ r ∧ t 1 ≤ r ∧ r < t (q * (l + 1)) ∧ FiveLosses.DepartsAt o (c r) (c (r + 1)) := by
    intro l hl o ho
    rw [Nat.mul_succ] at hl ⊢
    have hE' : Epochs σ q (fun a => t (q * l + a)) fun a => u (q * l + a) := fun a ha => hE _ (by omega)
    obtain ⟨r, h1, h2, h3⟩ := sixGoal_departs hχ hr f hE' le_rfl (fun r a b => hL r ((hE.mono (Nat.zero_le _) (by omega)).trans a) (b.trans_le (hE.mono hl le_rfl))) ho
    exact ⟨r, (hE.mono (by omega) (by omega)).trans h1, (hE.mono (by omega) (by omega)).trans h1, h2, h3⟩
  have big : ∀ i, i < K + 1 → q * (2 * i + 2) ≤ N := fun i hi => by
    refine le_trans ?_ hN
    calc q * (2 * i + 2) = 2 * q * (i + 1) := by ring
      _ ≤ 2 * q * (K + 1) := Nat.mul_le_mul_left _ hi
  -- in two blocks one after the other the top level drops from a departure to a later one
  have key : ∀ i, i < K + 1 → ∃ x y, t (q * (2 * i)) ≤ x ∧ x ≤ y ∧ y < t (q * (2 * i + 2)) ∧ t 1 ≤ x ∧ Departure (c x) (c (x + 1)) ∧
      sixGoalFewRoundsTop (c y) < sixGoalFewRoundsTop (c x) := by
    intro i hi
    have h0 := big i hi
    have h0' : q * (2 * i + 1) ≤ N := (Nat.mul_le_mul_left _ (by omega)).trans h0
    obtain ⟨a, a1, a2, a3, da⟩ := block (2 * i) h0' 1 (Or.inl rfl)
    obtain ⟨a', a1', a2', a3', da'⟩ := block (2 * i + 1) h0 1 (Or.inl rfl)
    obtain ⟨b, b1, b2, b3, db⟩ := block (2 * i) h0' (-1) (Or.inr rfl)
    obtain ⟨b', b1', b2', b3', db'⟩ := block (2 * i + 1) h0 (-1) (Or.inr rfl)
    have hT := hE.mono h0 le_rfl
    have h00 := hE.mono (Nat.zero_le (q * (2 * i))) ((Nat.mul_le_mul_left _ (by omega)).trans h0)
    have dep : ∀ o : ℝ, (o = 1 ∨ o = -1) → ∀ r, FiveLosses.DepartsAt o (c r) (c (r + 1)) → Departure (c r) (c (r + 1)) := fun o ho r ⟨e, h1, h2⟩ => ⟨o, e, ho, h1, h2⟩
    obtain ⟨x, hx, xa, xb, dx⟩ : ∃ x, (x = a ∨ x = b) ∧ x ≤ a ∧ x ≤ b ∧ Departure (c x) (c (x + 1)) := by
      rcases le_total a b with h | h
      · exact ⟨a, Or.inl rfl, le_rfl, h, dep 1 (Or.inl rfl) a da⟩
      · exact ⟨b, Or.inr rfl, h, le_rfl, dep (-1) (Or.inr rfl) b db⟩
    have x0 : t (q * (2 * i)) ≤ x ∧ t 1 ≤ x := by rcases hx with rfl | rfl <;> constructor <;> assumption
    have ym : max a' b' < t (q * (2 * i + 2)) := max_lt a3' b3'
    have hL' : ∀ k, x ≤ k → k ≤ max a' b' → ¬ Level (c k) := fun k h1 h2 => hL k (by omega) (by omega)
    refine ⟨x, max a' b', x0.1, ?_, ym, x0.2, dx, ?_⟩
    · exact le_max_of_le_left (by omega)
    · by_contra hno
      have hno := not_lt.1 hno
      have S : SixGoalFewRoundsSame c (sixGoalFewRoundsTop (c x)) x (max a' b') := fun k h1 h2 => by
        have e1 := sixGoalFewRounds_anti hχ hr f (hB x x0.2) h1 fun l g1 g2 => hL' l g1 (by omega)
        have e2 := sixGoalFewRounds_anti hχ hr f (hB k (x0.2.trans h1)) h2 fun l g1 g2 => hL' l (by omega) (by omega)
        have e3 : sixGoalFewRoundsTop (c k) = sixGoalFewRoundsTop (c x) := le_antisymm e1 (hno.trans e2)
        rw [← e3]; exact ⟨sixGoalFewRounds_le _, sixGoalFewRounds_ex _ f⟩
      exact sixGoalFewRounds_same hn hχ hr (hB x x0.2) S hL' xa (by omega) (le_max_left _ _) xb (by omega) (le_max_right _ _) da da' db db'
  choose! x y hxy using key
  have anti : ∀ i l, i < l → l < K + 1 → sixGoalFewRoundsTop (c (x l)) < sixGoalFewRoundsTop (c (x i)) := fun i l il hl => by
    obtain ⟨-, a2, a3, a4, -, a6⟩ := hxy i (il.trans hl)
    obtain ⟨b1, b2, b3, -, -, -⟩ := hxy l hl
    have h1 : t (q * (2 * i + 2)) ≤ t (q * (2 * l)) := hE.mono (Nat.mul_le_mul_left _ (by omega)) ((Nat.mul_le_mul_left _ (by omega)).trans (big l hl))
    have h2 := hE.mono (big l hl) le_rfl
    have h3 : t 0 ≤ t 1 := hE.mono (Nat.zero_le 1) (lt_of_lt_of_le (by positivity) hN)
    exact (sixGoalFewRounds_anti hχ hr f (hB (y i) (by omega)) (by omega) fun k g1 g2 => hL k (by omega) (by omega)).trans_lt a6
  have h1 : (Finset.range (K + 1)).card ≤ ((departures c (t 0) (t N)).image fun r => sixGoalFewRoundsTop (c r)).card := by
    refine Finset.card_le_card_of_injOn (fun i => sixGoalFewRoundsTop (c (x i))) (fun i hi => ?_) fun i hi l hl hil => ?_
    · have hi := Finset.mem_range.1 (Finset.mem_coe.1 hi)
      obtain ⟨a1, a2, a3, a4, a5, -⟩ := hxy i hi
      have h2 := hE.mono (big i hi) le_rfl
      have h3 : t 0 ≤ t 1 := hE.mono (Nat.zero_le 1) (lt_of_lt_of_le (by positivity) hN)
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, a5⟩))
    · have hi := Finset.mem_range.1 (Finset.mem_coe.1 hi)
      have hl := Finset.mem_range.1 (Finset.mem_coe.1 hl)
      rcases lt_trichotomy i l with h | h | h
      · exact absurd hil (anti i l h hl).ne'
      · exact h
      · exact absurd hil (anti l i h hi).ne
  rw [Finset.card_range] at h1
  omega

/-- **From every start level ends within `2 (2 n + 3) (K + 1)` epochs**, for at most six robots (30 `(K + 1)` for six), if `SixGoalFewRoundsLevels χ n K`. -/
theorem sixGoalFewRounds_level (hn : n ≤ 6) (h0 : 0 < n) (hχ : Chooser χ) (h : SixGoalFewRoundsLevels χ n K) :
    FiveCircleFlagLeads χ n (2 * (2 * n + 3) * (K + 1)) (fun _ _ _ _ => True) fun _ _ _ p => Level p := by
  intro m col σ c hr s T _ hT
  obtain ⟨t, t0, hN, hE⟩ := epochs_of_between hT
  by_contra hno
  push Not at hno
  have hL : ∀ r, t 0 ≤ r → r < t (2 * (2 * n + 3) * (K + 1)) → ¬ Level (c r) := fun r h h' => hno r (t0 ▸ h) (by omega)
  exact lt_irrefl _ (sixGoalFewRounds_count hn hχ hr ⟨0, h0⟩ hE hL (h m col σ c hr _ _ hL))

/-- A bound on the rounds with a departure is a bound on the top levels with a departure. -/
theorem sixGoalFewRounds_of_rounds (h : ∀ (m : ℕ) (col : Fin n → Fin m) (σ : RoundSchedule (Fin n)) (c : ℕ → Config n), Run (step5 χ) col σ c → ∀ s T,
    (∀ r, s ≤ r → r < T → ¬ Level (c r)) → (departures c s T).card ≤ K) : SixGoalFewRoundsLevels χ n K :=
  fun m col σ c hr s T hL => Finset.card_image_le.trans (h m col σ c hr s T hL)

end Runs

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalFewRounds
