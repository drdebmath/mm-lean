module

public import MobilityMatters.Survey.Separation.Opaque.FiveFourWhole

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: four robots, from any start to the first pair of level ends above all others

Hub task #7316 (continues #7280, `Opaque/FiveFourWhole.lean`, and #7259, `Opaque/FiveAfterBoth.lean`), on **our revised program** (fifth revision,
`Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the ends that
climb and go inside belong to Lemma 3, pp. 18-19).  **Four robots come from every start to a `Pair` within 39 epochs, and once they are not in one column at most one
round before it has an end that goes inside.**  This is a partial result: what comes after the `Pair` is not treated here, and **it is not proved that four robots
separate**.  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not results.
`Pair o p e f`: `e`, `f` are the two ends, level, all others strictly lower.  `Outer o p e`: `e` is the end of the side `o`.  `Broad`: not all robots are in one column.
`Departure`: an end goes inside in this round.  `FivePairRoundsTop o p f`: `f` is an end and alone on top.

| source | Lean name | status |
|---|---|---|
| a robot between the ends is on the highest level | `FiveFirstPairHigh` | DEFINED |
| such a robot `u`, an end on its level, and a robot on the heir place over the two | `FiveFirstPairHeir` | DEFINED |
| a short move down | `FiveFirstPairSunk` | DEFINED |
| **(1) the list of the starts**: a robot between the ends on top, or an end alone on top, or a `Pair` | `fiveFirstPair_cases` | PROVED for every `n`, hypotheses: distinct robots, `Broad` |
| a start in one column | `fiveFirstPair_comes` | PROVED: it is not in one column after one epoch (`FiveLifts.broad_of_epoch`), inside this theorem |
| **(1) what changes the first case, robots between the ends**: one on top sinks, and only if an end is on top; a lower one sinks, and only if both ends are exactly on its level; no other move | `fiveFirstPair_moves` | PROVED, hypotheses: `Chooser χ`, distinct robots, `n = 4`, `Broad`, signs `1` or `-1`, somebody between the ends on top, the robot is no end |
| (1) with both ends on top every active top robot between them sinks | `fiveFirstPair_sinks` | PROVED, the same hypotheses, both ends on top |
| **(1) what changes it, the ends**: an end goes inside only from a `FiveFirstPairHeir` state | `fiveFirstPair_departs` | PROVED for every `n`, hypotheses: `Chooser χ`, distinct robots, `Broad`, signs, no `Pair`, the end goes inwards |
| (1) an end with somebody above it climbs; an end alone on top stays | `FiveLifts.Round`, `FivePairRounds.fivePairRounds_stay` | PROVED there |
| no new heir comes while no end goes inside | `fiveFirstPair_keep` | PROVED, hypotheses: those of `fiveFirstPair_moves`, two colours in the palette or more, no `Departure` |
| after an end went inside there is no heir | `fiveFirstPair_after` | PROVED, hypotheses: those of `fiveFirstPair_moves`, no `Pair`, `Departure` |
| the last three for a round of a run | `fiveFirstPair_round` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, `Broad`, no `Pair` |
| **(2) at most one round in which an end goes inside before the first `Pair`** | `fiveFirstPair_once` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, `Broad` in round `t`, no `Pair` from `t` to `T - 1` |
| (2) none, if the start has no heir | `fiveFirstPair_none` | PROVED, the same hypotheses, no `FiveFirstPairHeir` in round `t` |
| two epochs in which no end climbs or goes inside give a `Pair` | `fiveFirstPair_window` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, `Broad` |
| **(2) the first `Pair` comes within 39 epochs** from every start | `fiveFirstPair_comes` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4` |
| (2) within 18 epochs, if the start is `Broad` and has no heir | `fiveFirstPair_fast` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, these two |
| a bound on the rounds | no name | NOT STATED: in SSYNC an epoch has no bounded length |
| (3) `lemma3R_of` and `theorem1_of_rest5` for `n = 4` | no name | NOT STATED |
| the open statements | `Wides5`, `Leaves5`, `Quiet5`, `FlagBack5`, `Lifts5`, `Relays5`, `Answers5` | `FlagBack5` is FALSE (`FiveFlagFive.fiveFlagFive_not`); the others OPEN; not used |
| the bound on the moves of the ends | `RevisedFive.Widenings5` | FALSE (`SixGoalEndsThree.sixGoalEndsThree_widenings`, #7859, `92a5cb2ad`: for every `k`, `¬ Widenings5 k`, no hypothesis; one constructed `Chooser χ` at `n = 6`, start depending on `K`); not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

The numbers 39 and 18 are not sharp: the search needs at most 4 epochs.

## The argument

Let no `Pair` be there and a robot `u` between the ends be on the highest level.
* **Who moves.**  Every lower robot between the ends sees `u` and both ends.  So it stays, but for one case: it is exactly on the level of both ends.
* **Heirs.**  An end `e` goes inside only if it sees `u` on its level and a robot `v` on the heir place over the two.  If `e` jumps, it goes out by at least three times its way to
  the column of `u`, and the new heir place is further out than `e` was, where nobody is.  If `v` sinks from the highest level, it is not deep enough.  So no heir comes.
* **After an end went inside** it is deeper than `u` can sink, and `u` and the fourth robot are on the other side of the middle.
* **Epochs.**  If no end climbs or goes inside in an epoch, both ends are on top; then every robot between them on top sinks in the next epoch.  Every climb is paid by
  the potential of `FiveLifts` (#7090, #7105), which loses nothing but for the one round in which an end goes inside.

For five robots or more the first step fails: a robot between the ends can be hidden from an end by another one.

## The search before the proof

Scratch programs, about 20 CPU-minutes, in the notes of #7316 (not in the repository); exact arithmetic in `ℚ(2 cos (π / 8))`, two colours; the free places of the sinks, the places
where an end lands inside and the moves on a semicircle are samples.  47114 starts, 17720 of them planted with a heir, 26385 idle, 3009 already a `Pair`: all others come to a `Pair` in at
most 4 epochs, with at most one end that goes inside.  Control: with ends that go out eight times less far the same search shows nothing either; a second one, which plants a robot on
the future heir place, then finds a new heir in all of 32985 starts, and with the true rule no possible start in 1682812 tries.  This is evidence, no proof.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveFirstPair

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
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (Kind5)
open MobilityMatters.Survey.Separation.Opaque.FiveFar
open MobilityMatters.Survey.Separation.Opaque.FiveBills
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveFourWhole

noncomputable section

open Classical

/-! ## (1) The list of the starts -/

section Cases

variable {n : ℕ} {p : Config n} {o : ℝ} {u j : Fin n}

/-- **`u` is no end, and nobody is higher.** -/
structure FiveFirstPairHigh (p : Config n) (u : Fin n) : Prop where
  n1 : ¬ Outer 1 p u
  n2 : ¬ Outer (-1) p u
  top : ∀ j, p j 1 ≤ p u 1

theorem fiveFirstPair_not (H : FiveFirstPairHigh p u) (ho : o = 1 ∨ o = -1) : ¬ Outer o p u := by
  rcases ho with rfl | rfl
  · exact H.n1
  · exact H.n2

theorem fiveFirstPair_sides (ho : o = 1 ∨ o = -1) (h1 : ¬ Outer o p j) (h2 : ¬ Outer (-o) p j) : ¬ Outer 1 p j ∧ ¬ Outer (-1) p j := by
  rcases ho with rfl | rfl
  · exact ⟨h1, h2⟩
  · rw [neg_neg] at h2; exact ⟨h2, h1⟩

/-- **(1) The list of the starts that are not in one column**: a robot between the ends is on the highest level, or one end is alone there, or both ends are alone there. -/
theorem fiveFirstPair_cases (hp : Function.Injective p) (hb : Broad p) :
    (∃ u, FiveFirstPairHigh p u) ∨ (∃ o f, (o = 1 ∨ o = -1) ∧ FivePairRoundsTop o p f) ∨ ∃ o e f, Pair o p e f := by
  obtain ⟨i0, -, -⟩ := id hb
  obtain ⟨b, hB⟩ := exists_outer hp i0 (o := 1) (Or.inl rfl)
  obtain ⟨a, hA⟩ := exists_outer hp i0 (o := -1) (Or.inr rfl)
  have hab := hb.ends_ne hA hB
  obtain ⟨w, -, hw⟩ := Finset.univ.exists_max_image (fun i => p i 1) ⟨i0, Finset.mem_univ _⟩
  have hw : ∀ j, p j 1 ≤ p w 1 := fun j => hw j (Finset.mem_univ _)
  by_cases h : ∃ u, FiveFirstPairHigh p u
  · exact Or.inl h
  have key : ∀ j, p j 1 = p w 1 → j = a ∨ j = b := fun j hj => by
    by_contra hno
    obtain ⟨h1, h2⟩ := not_or.1 hno
    exact h ⟨j, fun k => h2 (outer_unique k hB), fun k => h1 (outer_unique k hA), fun i => (hw i).trans hj.ge⟩
  right
  by_cases ta : p a 1 = p w 1 <;> by_cases tb : p b 1 = p w 1
  · right
    refine ⟨1, b, a, Or.inl rfl, hB, hA, by linarith, ta.trans tb.symm, fun j jb ja => lt_of_le_of_ne ((hw j).trans tb.ge) fun h' => ?_⟩
    rcases key j (h'.trans tb) with h | h
    · exact ja h
    · exact jb h
  · left
    have low : ∀ j, j ≠ a → p j 1 < p a 1 := fun j ja => lt_of_le_of_ne ((hw j).trans ta.ge) fun h' => by
      rcases key j (h'.trans ta) with h | h
      · exact ja h
      · exact tb (by rw [← h]; exact h'.trans ta)
    refine ⟨1, a, Or.inl rfl, fun j ja => ?_, low⟩
    rcases hA j ja with h | ⟨-, h⟩
    · linarith
    · exact absurd h (not_lt.2 (low j ja).le)
  · left
    have low : ∀ j, j ≠ b → p j 1 < p b 1 := fun j jb => lt_of_le_of_ne ((hw j).trans tb.ge) fun h' => by
      rcases key j (h'.trans tb) with h | h
      · exact ta (by rw [← h]; exact h'.trans tb)
      · exact jb h
    refine ⟨-1, b, Or.inr rfl, fun j jb => ?_, low⟩
    rcases hB j jb with h | ⟨-, h⟩
    · linarith
    · exact absurd h (not_lt.2 (low j jb).le)
  · exfalso
    rcases key w rfl with h | h
    · exact ta (by rw [← h])
    · exact tb (by rw [← h])

end Cases

/-! ## Numbers -/

section Numbers

variable {o x z r : ℝ}

theorem fiveFirstPair_dist (ho : o = 1 ∨ o = -1) (h : o * z ≤ o * r) : |r - z| = o * r - o * z := by
  rcases ho with rfl | rfl
  · rw [abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_nonpos (by linarith)]; ring

theorem fiveFirstPair_leAbs (ho : o = 1 ∨ o = -1) (r z : ℝ) : o * r - o * z ≤ |r - z| := by
  rcases ho with rfl | rfl
  · linarith [le_abs_self (r - z)]
  · linarith [neg_abs_le (r - z)]

theorem fiveFirstPair_near (ho : o = 1 ∨ o = -1) (h : o * z ≤ o * r) (hx : |x - z| < |r - z| / 3) :
    o * x - o * z < (o * r - o * z) / 3 ∧ o * z - o * x < (o * r - o * z) / 3 := by
  rw [fiveFirstPair_dist ho h] at hx
  have h1 := fiveFirstPair_leAbs ho x z
  have h2 := fiveFirstPair_leAbs ho z x
  rw [abs_sub_comm] at h2
  exact ⟨by linarith, by linarith⟩

/-- `d` is on the way from `i` to `A`, not further out than `B`, and `B` is not further out than `i`: then `B` and `A` are in one column. -/
theorem fiveFirstPair_ray {A B D I t : ℝ} (t0 : 0 < t) (e : D = I + t * (A - I)) (h1 : I ≤ A) (h2 : B ≤ I) (h3 : D ≤ B) (lt : B < A) : False := by
  have h6 : A ≤ I := by
    by_contra h
    have := mul_pos t0 (sub_pos.2 (not_le.1 h))
    linarith
  have e3 : A = I := le_antisymm h6 h1
  rw [e3, sub_self, mul_zero, add_zero] at e
  linarith

end Numbers

/-! ## Who is hidden from a robot on top -/

section Sight

variable {n : ℕ} {p : Config n} {o : ℝ} {A B a i u v : Fin n}

/-- `a` is on the level of the top robot `i`, and in the sight of `i` it is the outermost robot of its side.  Then the end of this side is on top, too. -/
theorem fiveFirstPair_behind (hn : n = 4) (hp : Function.Injective p) (hA : Outer o p A) (hB : Outer (-o) p B) (lt : o * p B 0 < o * p A 0) (iA : i ≠ A)
    (iB : i ≠ B) (top : ∀ j, p j 1 ≤ p i 1) (ai : a ≠ i) (la : p a 1 = p i 1) (hmax : ∀ j, j ≠ i → SeesOpaque p i j → o * p j 0 ≤ o * p a 0)
    (hlow : ∀ j, j ≠ i → SeesOpaque p i j → p j 0 = p a 0 → p a 1 ≤ p j 1) : p A 1 = p i 1 := by
  by_contra hno
  have lA : p A 1 < p i 1 := lt_of_le_of_ne (top A) hno
  have aA : a ≠ A := fun h => hno (by rw [← h]; exact la)
  have sA : ¬ SeesOpaque p i A := fun s => by
    have h1 := hmax A iA.symm s
    rcases hA a aA with h | ⟨h, h'⟩
    · linarith
    · have := hlow A iA.symm s h.symm; linarith
  obtain ⟨d, d1, d2, ⟨t, t0, t1, e0, e1⟩, sd⟩ := StageInside.nearest hp sA
  have ld : p d 1 < p i 1 := by
    have := mul_pos t0 (sub_pos.2 lA)
    rw [e1]; linarith
  have ad : a ≠ d := fun h => by rw [← h, la] at ld; exact lt_irrefl _ ld
  obtain ⟨k, -, -, -, all⟩ := fiveFourWhole_four hn iA d2 d1
  have h4 : o * p d 0 ≤ o * p B 0 := by
    rcases all B with h | h | h | h
    · rw [h] at lt; exact absurd lt (lt_irrefl _)
    · exact absurd h.symm iB
    · rw [h]
    · rcases all a with h' | h' | h' | h'
      · exact absurd h' aA
      · exact absurd h' ai
      · exact absurd h' ad
      · rw [h, ← h']; exact hmax d d1 sd
  exact fiveFirstPair_ray t0 (by rw [e0]; ring : o * p d 0 = o * p i 0 + t * (o * p A 0 - o * p i 0)) (hA.le i) (by linarith [hB.le i]) h4 lt

/-- If both ends are on the level of the top robot `i`, then so is the outermost robot in its sight. -/
theorem fiveFirstPair_level (hn : n = 4) (hp : Function.Injective p) (hA : Outer o p A) (hB : Outer (-o) p B) (lt : o * p B 0 < o * p A 0) (iA : i ≠ A)
    (iB : i ≠ B) (lA : p A 1 = p i 1) (lB : p B 1 = p i 1) (top : ∀ j, p j 1 ≤ p i 1) (ai : a ≠ i)
    (hmax : ∀ j, j ≠ i → SeesOpaque p i j → o * p j 0 ≤ o * p a 0) : p a 1 = p i 1 := by
  by_contra hno
  have la : p a 1 < p i 1 := lt_of_le_of_ne (top a) hno
  have aA : a ≠ A := fun h => hno (by rw [h]; exact lA)
  have aB : a ≠ B := fun h => hno (by rw [h]; exact lB)
  have sA : ¬ SeesOpaque p i A := fun s => by
    have h1 := hmax A iA.symm s
    rcases hA a aA with h | ⟨-, h'⟩ <;> linarith
  obtain ⟨d, d1, d2, ⟨t, t0, t1, e0, e1⟩, sd⟩ := StageInside.nearest hp sA
  have ld : p d 1 = p i 1 := by rw [e1, lA]; ring
  have ad : a ≠ d := fun h => by rw [h, ld] at la; exact lt_irrefl _ la
  obtain ⟨k, -, -, -, all⟩ := fiveFourWhole_four hn iA d2 d1
  have h4 : o * p d 0 ≤ o * p B 0 := by
    rcases all B with h | h | h | h
    · rw [h] at lt; exact absurd lt (lt_irrefl _)
    · exact absurd h.symm iB
    · rw [h]
    · rcases all a with h' | h' | h' | h'
      · exact absurd h' aA
      · exact absurd h' ai
      · exact absurd h' ad
      · exact absurd (h'.trans h.symm) aB
  exact fiveFirstPair_ray t0 (by rw [e0]; ring : o * p d 0 = o * p i 0 + t * (o * p A 0 - o * p i 0)) (hA.le i) (by linarith [hB.le i]) h4 lt

/-- **With four robots a lower robot between the ends sees the top robot `u` between the ends, and both ends.** -/
theorem fiveFirstPair_sight (hn : n = 4) (hp : Function.Injective p) (hb : Broad p) (H : FiveFirstPairHigh p u) (n1 : ¬ Outer 1 p v) (n2 : ¬ Outer (-1) p v)
    (hv : p v 1 < p u 1) : SeesOpaque p v u ∧ ∀ o e, (o = 1 ∨ o = -1) → Outer o p e → SeesOpaque p v e := by
  obtain ⟨b, hB⟩ := exists_outer hp u (o := 1) (Or.inl rfl)
  obtain ⟨a, hA⟩ := exists_outer hp u (o := -1) (Or.inr rfl)
  have ba : b ≠ a := fun h => by have := hb.ends_ne hA hB; rw [h] at this; exact lt_irrefl _ this
  have ua : u ≠ a := fun h => H.n2 (by rw [h]; exact hA)
  have ub : u ≠ b := fun h => H.n1 (by rw [h]; exact hB)
  have va : v ≠ a := fun h => n2 (by rw [h]; exact hA)
  have vb : v ≠ b := fun h => n1 (by rw [h]; exact hB)
  have vu : v ≠ u := fun h => by rw [h] at hv; exact lt_irrefl _ hv
  obtain ⟨k, k1, k2, k3, all⟩ := fiveFourWhole_four hn ba ua ub
  have vk : v = k := by
    rcases all v with h | h | h | h
    · exact absurd h va
    · exact absurd h vb
    · exact absurd h vu
    · exact h
  -- an end is not between `v` and `u`
  have no : ∀ o e, (o = 1 ∨ o = -1) → Outer o p e → e ≠ v → ∀ t : ℝ, 0 < t → t < 1 → p v 0 + t * (p u 0 - p v 0) = p e 0 →
      p v 1 + t * (p u 1 - p v 1) = p e 1 → False := fun o e ho he ev t t0 t1 e0 e1 => by
    have h1 := he.le v
    have h2 := he.le u
    have h3 : (1 - t) * (o * p e 0 - o * p v 0) + t * (o * p e 0 - o * p u 0) = 0 := by linear_combination (-o) * e0
    have h4 := mul_nonneg t0.le (sub_nonneg.2 h2)
    have h5 := mul_pos t0 (sub_pos.2 hv)
    rcases he v ev.symm with h | ⟨-, h⟩
    · have := mul_pos (sub_pos.2 t1) (sub_pos.2 h); linarith
    · linarith
  have aov : ∀ l, l ≠ v → l ≠ u → l = a ∨ l = b := fun l l1 l2 => by
    rcases all l with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h l2
    · exact absurd (h.trans vk.symm) l1
  refine ⟨Distinct.sees_of fun l l1 l2 t t0 t1 e0 e1 => ?_, fun o e ho he => Distinct.sees_of fun l l1 l2 t t0 t1 e0 e1 => ?_⟩
  · rcases aov l l1 l2 with h | h
    · rw [h] at e0 e1; exact no (-1) a (Or.inr rfl) hA va.symm t t0 t1 e0 e1
    · rw [h] at e0 e1; exact no 1 b (Or.inl rfl) hB vb.symm t t0 t1 e0 e1
  · by_cases lu : l = u
    · rw [lu] at e1
      have h1 := mul_pos (sub_pos.2 t1) (sub_pos.2 hv)
      have h2 := mul_nonneg t0.le (sub_nonneg.2 (H.top e))
      linarith
    · -- `l` is the other end
      have hl : Outer (-o) p l := by
        rcases ho with rfl | rfl <;> rcases aov l l1 lu with h | h
        · rw [h]; exact hA
        · exact absurd (h.trans (outer_unique hB he)) l2
        · exact absurd (h.trans (outer_unique hA he)) l2
        · rw [h, neg_neg]; exact hB
      have h1 := outer_opp hb ho he hl
      exact fiveFirstPair_ray t0 (by rw [← e0]; ring : o * p l 0 = o * p v 0 + t * (o * p e 0 - o * p v 0)) (he.le v) (by linarith [hl.le v]) le_rfl h1

end Sight

/-! ## The rule on the robots between the ends -/

section Rule

variable {n m : ℕ} {q p : Config n} {col : Fin n → Fin m} {o : ℝ} {i j u v A B : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- **A short move down** of robot `i` to `x`: to the side and down by less than a third of the way to every other column. -/
def FiveFirstPairSunk (p : Config n) (i : Fin n) (x : P) : Prop :=
  x 1 < p i 1 ∧ ∀ r, p r 0 ≠ p i 0 → |x 0 - p i 0| < |p r 0 - p i 0| / 3 ∧ p i 1 - x 1 < |p r 0 - p i 0| / 3

theorem fiveFirstPair_sink (hχ : Chooser χ) (hq : Function.Injective q) (a b : P) (hc : ∃ y ∈ (globalView col q i).image Prod.fst, y 0 ≠ q i 0) :
    FiveFirstPairSunk q i (sinkBy χ a b (q i) ((globalView col q i).image Prod.fst)) := by
  have hown := own_not (col := col) (i := i) hq
  obtain ⟨h1, h2⟩ := sink_low (a := a) (b := b) hχ hc hown
  have hh := horiz_pos hc
  refine ⟨h1, fun r hr => ⟨near_all (col := col) hq ?_ r hr, ?_⟩⟩
  · obtain ⟨w, hw, e⟩ : ∃ w : ℝ, (0 < w ∧ w < 1) ∧ sinkBy χ a b (q i) ((globalView col q i).image Prod.fst) 0 - q i 0 =
        w * (inward a b (q i) * (horiz (q i) ((globalView col q i).image Prod.fst) / 3)) := by
      unfold sinkBy
      obtain ⟨w, hw, e⟩ := aim5_param (S := (globalView col q i).image Prod.fst) (z := q i) hχ fun w =>
        !₂[q i 0 + w.1 * (inward a b (q i) * (horiz (q i) ((globalView col q i).image Prod.fst) / 3)),
          q i 1 - w.2 * (min (near (q i) ((globalView col q i).image Prod.fst)) (horiz (q i) ((globalView col q i).image Prod.fst)) / 3)]
      refine ⟨w.1, hw.1, ?_⟩
      rw [e]; simp
    generalize horiz (q i) ((globalView col q i).image Prod.fst) = H at hh e ⊢
    have hpos : 0 < w * (H / 3) := mul_pos hw.1 (by positivity)
    have hlt : w * (H / 3) < H / 3 := by nlinarith [hw.2]
    rw [e]
    rcases inward_cases a b (q i) with h | h <;> rw [h]
    · rw [one_mul, abs_of_pos hpos]; exact hlt
    · rw [neg_one_mul, mul_neg, abs_neg, abs_of_pos hpos]; exact hlt
  · have h3 := horiz_all (col := col) hq r hr
    have h4 := min_le_right (near (q i) ((globalView col q i).image Prod.fst)) (horiz (q i) ((globalView col q i).image Prod.fst))
    linarith

/-- If the robots are not in one column, everybody sees somebody in another column. -/
theorem fiveFirstPair_other (hq : Function.Injective q) (hb : Broad q) (i : Fin n) : ∃ y ∈ (globalView col q i).image Prod.fst, y 0 ≠ q i 0 := by
  obtain ⟨a, b, h⟩ := hb
  obtain ⟨r, hr⟩ : ∃ r, q r 0 ≠ q i 0 := by
    by_cases h' : q a 0 = q i 0
    · exact ⟨b, fun h2 => by linarith⟩
    · exact ⟨a, h'⟩
  obtain ⟨y, hy, t, t0, -, e0, -⟩ := ray_vis (col := col) hq (fun e : r = i => hr (by rw [e]))
  refine ⟨y, hy, fun e => ?_⟩
  rw [e, sub_self] at e0
  exact mul_ne_zero t0.ne' (sub_ne_zero.2 hr) e0.symm

/-- **A top robot between the ends stays, or sinks, and then an end is on top**, in its frame. -/
theorem fiveFirstPair_ruleTop (hχ : Chooser χ) (hq : Function.Injective q) (hn : n = 4) (hb : Broad q)
    (hT : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨ RightTerm (q i) ((globalView col q i).image Prod.fst))) (top : ∀ j, q j 1 ≤ q i 1) :
    rule5By χ (q i) (globalView col q i) = q i ∨ (FiveFirstPairSunk q i (rule5By χ (q i) (globalView col q i)) ∧
      ∃ o e, (o = 1 ∨ o = -1) ∧ Outer o q e ∧ q e 1 = q i 1) := by
  have hc := fiveFirstPair_other (col := col) hq hb i
  obtain ⟨y, hy, -⟩ := id hc
  obtain ⟨B, hB⟩ := exists_outer hq i (o := 1) (Or.inl rfl)
  obtain ⟨A, hA⟩ := exists_outer hq i (o := -1) (Or.inr rfl)
  have hAB := hb.ends_ne hA hB
  have iA : i ≠ A := fun h => hT (Or.inl ((term_iff hq).1.2 (by rw [h]; exact hA)))
  have iB : i ≠ B := fun h => hT (Or.inr ((term_iff hq).2.2 (by rw [h]; exact hB)))
  obtain ⟨haS, haL⟩ := left_mem ⟨_, hy⟩
  obtain ⟨hbS, hbL⟩ := right_mem ⟨_, hy⟩
  obtain ⟨a, a1, -, ha⟩ := mem_vis.1 haS
  obtain ⟨b, b1, -, hb'⟩ := mem_vis.1 hbS
  have sunk := fiveFirstPair_sink (col := col) (i := i) hχ hq (leftEnd ((globalView col q i).image Prod.fst)) (rightEnd ((globalView col q i).image Prod.fst)) hc
  have fin : (q i 1 = leftEnd ((globalView col q i).image Prod.fst) 1 ∨ q i 1 = rightEnd ((globalView col q i).image Prod.fst) 1) →
      ∃ o e, (o = 1 ∨ o = -1) ∧ Outer o q e ∧ q e 1 = q i 1 := by
    rintro (h | h)
    · refine ⟨-1, A, Or.inr rfl, hA, fiveFirstPair_behind hn hq hA (B := B) (by rw [neg_neg]; exact hB) (by linarith) iA iB top a1 (by rw [ha]; exact h.symm)
        (fun j j1 sj => ?_) fun j j1 sj e => ?_⟩
      · rw [ha]
        have := haL (q j) (mem_vis.2 ⟨j, j1, sj, rfl⟩)
        linarith
      · rw [ha] at e ⊢
        exact left_low (mem_vis.2 ⟨j, j1, sj, rfl⟩) e
    · refine ⟨1, B, Or.inl rfl, hB, fiveFirstPair_behind hn hq hB hA (by linarith) iB iA top b1 (by rw [hb']; exact h.symm)
        (fun j j1 sj => ?_) fun j j1 sj e => ?_⟩
      · rw [hb']
        have := hbL (q j) (mem_vis.2 ⟨j, j1, sj, rfl⟩)
        linarith
      · rw [hb'] at e ⊢
        exact right_low (mem_vis.2 ⟨j, j1, sj, rfl⟩) e
  have ta : leftEnd ((globalView col q i).image Prod.fst) 1 ≤ q i 1 := by rw [← ha]; exact top a
  unfold rule5By
  rw [ite_eq_right hT]
  unfold midRule5By
  by_cases h1 : leftEnd ((globalView col q i).image Prod.fst) 1 = rightEnd ((globalView col q i).image Prod.fst) 1 ∧
      leftEnd ((globalView col q i).image Prod.fst) 0 < rightEnd ((globalView col q i).image Prod.fst) 0
  · rw [ite_eq_right (not_not.2 h1)]
    by_cases h2 : q i 1 = leftEnd ((globalView col q i).image Prod.fst) 1
    · rw [ite_eq_left h2]; exact Or.inr ⟨sunk, fin (Or.inl h2)⟩
    · rw [ite_eq_right h2, ite_eq_left (Or.inl (lt_of_le_of_ne ta (Ne.symm h2)))]; exact Or.inl rfl
  · rw [ite_eq_left h1]
    by_cases h2 : (q i 1 = leftEnd ((globalView col q i).image Prod.fst) 1 ∨ q i 1 = rightEnd ((globalView col q i).image Prod.fst) 1) ∧
        ∀ y ∈ (globalView col q i).image Prod.fst, y 1 ≤ q i 1
    · rw [ite_eq_left h2]; exact Or.inr ⟨sunk, fin h2.1⟩
    · rw [ite_eq_right h2]; exact Or.inl rfl

/-- **With both ends on top an active top robot between them sinks**, in its frame. -/
theorem fiveFirstPair_ruleActive (hχ : Chooser χ) (hq : Function.Injective q) (hn : n = 4) (hb : Broad q)
    (hT : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨ RightTerm (q i) ((globalView col q i).image Prod.fst))) (top : ∀ j, q j 1 ≤ q i 1)
    (hA : Outer (-1) q A) (hB : Outer 1 q B) (lA : q A 1 = q i 1) (lB : q B 1 = q i 1) : rule5By χ (q i) (globalView col q i) 1 < q i 1 := by
  have hc := fiveFirstPair_other (col := col) hq hb i
  obtain ⟨y, hy, -⟩ := id hc
  have hAB := hb.ends_ne hA hB
  have iA : i ≠ A := fun h => hT (Or.inl ((term_iff hq).1.2 (by rw [h]; exact hA)))
  have iB : i ≠ B := fun h => hT (Or.inr ((term_iff hq).2.2 (by rw [h]; exact hB)))
  obtain ⟨haS, haL⟩ := left_mem ⟨_, hy⟩
  obtain ⟨hbS, hbL⟩ := right_mem ⟨_, hy⟩
  obtain ⟨a, a1, -, ha⟩ := mem_vis.1 haS
  obtain ⟨b, b1, -, hb'⟩ := mem_vis.1 hbS
  have sunk := fiveFirstPair_sink (col := col) (i := i) hχ hq (leftEnd ((globalView col q i).image Prod.fst)) (rightEnd ((globalView col q i).image Prod.fst)) hc
  have la : leftEnd ((globalView col q i).image Prod.fst) 1 = q i 1 := by
    rw [← ha]
    refine fiveFirstPair_level hn hq hA (B := B) (by rw [neg_neg]; exact hB) (by linarith) iA iB lA lB top a1 fun j j1 sj => ?_
    have := haL (q j) (mem_vis.2 ⟨j, j1, sj, rfl⟩)
    rw [ha]; linarith
  have lb : rightEnd ((globalView col q i).image Prod.fst) 1 = q i 1 := by
    rw [← hb']
    refine fiveFirstPair_level hn hq hB hA (by linarith) iB iA lB lA top b1 fun j j1 sj => ?_
    have := hbL (q j) (mem_vis.2 ⟨j, j1, sj, rfl⟩)
    rw [hb']; linarith
  have ca : leftEnd ((globalView col q i).image Prod.fst) 0 < q i 0 := by
    have h : q A 0 < q i 0 := by
      rcases hA i iA with h | ⟨-, h⟩
      · linarith
      · rw [lA] at h; exact absurd h (lt_irrefl _)
    obtain ⟨z, hz, t, t0, -, e0, -⟩ := ray_vis (col := col) hq iA.symm
    have h1 := haL z hz
    have h2 := mul_pos t0 (sub_pos.2 h)
    linarith
  have cb : q i 0 < rightEnd ((globalView col q i).image Prod.fst) 0 := by
    have h : q i 0 < q B 0 := by
      rcases hB i iB with h | ⟨-, h⟩
      · linarith
      · rw [lB] at h; exact absurd h (lt_irrefl _)
    obtain ⟨z, hz, t, t0, -, e0, -⟩ := ray_vis (col := col) hq iB.symm
    have h1 := hbL z hz
    have h2 := mul_pos t0 (sub_pos.2 h)
    linarith
  unfold rule5By
  rw [ite_eq_right hT]
  unfold midRule5By
  rw [ite_eq_right (not_not.2 ⟨la.trans lb.symm, ca.trans cb⟩), ite_eq_left la.symm]
  exact sunk.1

/-- **A lower robot that sees both ends and a robot `u` on top between them stays, or sinks from the level of both ends**, in its frame. -/
theorem fiveFirstPair_ruleLow (hχ : Chooser χ) (hq : Function.Injective q) (hb : Broad q)
    (hT : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨ RightTerm (q i) ((globalView col q i).image Prod.fst))) (hA : Outer (-1) q A)
    (hB : Outer 1 q B) (sA : SeesOpaque q i A) (sB : SeesOpaque q i B) (su : SeesOpaque q i u) (ui : u ≠ i) (uA : u ≠ A) (uB : u ≠ B) (hi : q i 1 < q u 1)
    (top : ∀ j, q j 1 ≤ q u 1) :
    rule5By χ (q i) (globalView col q i) = q i ∨ (q A 1 = q i 1 ∧ q B 1 = q i 1 ∧ FiveFirstPairSunk q i (rule5By χ (q i) (globalView col q i))) := by
  have hc := fiveFirstPair_other (col := col) hq hb i
  have hAB := hb.ends_ne hA hB
  have iA : i ≠ A := fun h => hT (Or.inl ((term_iff hq).1.2 (by rw [h]; exact hA)))
  have iB : i ≠ B := fun h => hT (Or.inr ((term_iff hq).2.2 (by rw [h]; exact hB)))
  have mA : q A ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨A, iA.symm, sA, rfl⟩
  have mB : q B ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨B, iB.symm, sB, rfl⟩
  have mu : q u ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨u, ui, su, rfl⟩
  have eA : leftEnd ((globalView col q i).image Prod.fst) = q A := by
    obtain ⟨haS, haL⟩ := left_mem ⟨_, mA⟩
    obtain ⟨a, a1, -, ha⟩ := mem_vis.1 haS
    by_contra hne
    have aA : a ≠ A := fun h => hne (by rw [← ha, h])
    have h1 := haL _ mA
    rcases hA a aA with h | ⟨h, h'⟩
    · rw [ha] at h; linarith
    · rw [ha] at h h'
      have := left_low mA h.symm
      linarith
  have eB : rightEnd ((globalView col q i).image Prod.fst) = q B := by
    obtain ⟨hbS, hbL⟩ := right_mem ⟨_, mB⟩
    obtain ⟨b, b1, -, hb'⟩ := mem_vis.1 hbS
    by_contra hne
    have bB : b ≠ B := fun h => hne (by rw [← hb', h])
    have h1 := hbL _ mB
    rcases hB b bB with h | ⟨h, h'⟩
    · rw [hb'] at h; linarith
    · rw [hb'] at h h'
      have := right_low mB h.symm
      linarith
  unfold rule5By
  rw [ite_eq_right hT, eA, eB]
  unfold midRule5By
  by_cases hl : q A 1 = q B 1
  · rw [ite_eq_right (not_not.2 ⟨hl, hAB⟩)]
    by_cases h1 : q i 1 = q A 1
    · rw [ite_eq_left h1]
      exact Or.inr ⟨h1.symm, (h1.trans hl).symm, fiveFirstPair_sink (col := col) hχ hq _ _ hc⟩
    · rw [ite_eq_right h1]
      exact Or.inl (ite_eq_left (Or.inr ⟨q u, mu, fun h => uA (hq h), fun h => uB (hq h), top A⟩))
  · rw [ite_eq_left (fun h => hl h.1)]
    exact Or.inl (ite_eq_right fun h => absurd (h.2 _ mu) (not_le.2 hi))

/-! ### Back from the frame -/

theorem fiveFirstPair_back {t : ℝ} (ht : t = 1 ∨ t = -1) (h : Outer o (fl t p) j) : Outer (o * t) p j := by
  have := outer_fl ht h
  have e : fl t (fl t p) = p := by funext k; exact Program.flip_flip ht _
  rwa [e] at this

theorem fiveFirstPair_broad {t : ℝ} (ht : t = 1 ∨ t = -1) (hb : Broad p) : Broad (fl t p) := by
  obtain ⟨i, j, h⟩ := hb
  rcases ht with rfl | rfl
  · exact ⟨i, j, by simp only [flip_zero']; linarith⟩
  · exact ⟨j, i, by simp only [flip_zero']; linarith⟩

theorem fiveFirstPair_sunkBack {t : ℝ} (ht : t = 1 ∨ t = -1) {x : P} (h : FiveFirstPairSunk (fl t p) i x) : FiveFirstPairSunk p i (Program.flip t x) := by
  obtain ⟨h1, h2⟩ := h
  have t0 : t ≠ 0 := by rcases ht with rfl | rfl <;> norm_num
  refine ⟨by rw [flip_one']; simpa only [flip_one'] using h1, fun r hr => ?_⟩
  have h3 := h2 r (by simp only [flip_zero']; intro h; exact hr (mul_left_cancel₀ t0 h))
  simp only [flip_zero', flip_one'] at h3
  have e1 : |t * x 0 - p i 0| = |x 0 - t * p i 0| := by
    rcases ht with rfl | rfl
    · simp only [one_mul]
    · rw [← abs_neg]; congr 1; ring
  have e2 : |t * p r 0 - t * p i 0| = |p r 0 - p i 0| := by
    rcases ht with rfl | rfl
    · simp only [one_mul]
    · rw [← abs_neg]; congr 1; ring
  rw [flip_zero', flip_one', e1, ← e2]
  exact h3

/-- The round of an active robot, through its frame. -/
theorem fiveFirstPair_turn (hs : ∀ i, s i = 1 ∨ s i = -1) (hσ : j ∈ τ) :
    step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
  rw [← dest5 (hs j)]; exact ite_eq_left hσ

/-- **A top robot between the ends stays, or sinks, and then an end is on top**, for every choice. -/
theorem fiveFirstPair_top (hχ : Chooser χ) (hp : Function.Injective p) (hn : n = 4) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : FiveFirstPairHigh p u) :
    step5 χ n m col τ s p u = p u ∨ (FiveFirstPairSunk p u (step5 χ n m col τ s p u) ∧ ∃ o e, (o = 1 ∨ o = -1) ∧ Outer o p e ∧ p e 1 = p u 1) := by
  by_cases hσ : u ∈ τ
  swap
  · exact Or.inl (ite_eq_right hσ)
  rw [fiveFirstPair_turn (χ := χ) (m := m) (col := col) hs hσ]
  rcases fiveFirstPair_ruleTop (col := col) hχ (fl_inj (hs u) hp) hn (fiveFirstPair_broad (hs u) hb) (fivePairRounds_mid (col := col) (hs u) hp H.n1 H.n2)
    (fun j => by simp only [flip_one']; exact H.top j) with h | ⟨h, o, e, ho, he, h'⟩
  · left; rw [h]; exact Program.flip_flip (hs u) _
  · right
    exact ⟨fiveFirstPair_sunkBack (hs u) h, o * s u, e, (sg_mul (hs u) ho).1, fiveFirstPair_back (hs u) he, by simpa only [flip_one'] using h'⟩

/-- **(1) With both ends on top an active top robot between them sinks**, for every choice. -/
theorem fiveFirstPair_sinks (hχ : Chooser χ) (hp : Function.Injective p) (hn : n = 4) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : FiveFirstPairHigh p u)
    (hl : ∀ o e, (o = 1 ∨ o = -1) → Outer o p e → p e 1 = p u 1) (hσ : u ∈ τ) : step5 χ n m col τ s p u 1 < p u 1 := by
  have hq := fl_inj (hs u) hp
  obtain ⟨B, hB⟩ := exists_outer hq u (o := 1) (Or.inl rfl)
  obtain ⟨A, hA⟩ := exists_outer hq u (o := -1) (Or.inr rfl)
  have h := fiveFirstPair_ruleActive (col := col) hχ hq hn (fiveFirstPair_broad (hs u) hb) (fivePairRounds_mid (col := col) (hs u) hp H.n1 H.n2)
    (fun j => by simp only [flip_one']; exact H.top j) hA hB
    (by simp only [flip_one']; exact hl _ A (sg_mul (hs u) (Or.inr rfl)).1 (fiveFirstPair_back (hs u) hA))
    (by simp only [flip_one']; exact hl _ B (sg_mul (hs u) (Or.inl rfl)).1 (fiveFirstPair_back (hs u) hB))
  rw [fiveFirstPair_turn (χ := χ) (m := m) (col := col) hs hσ, flip_one']
  simpa only [flip_one'] using h

/-- **A lower robot between the ends stays, or sinks from the level of both ends**, while a robot between the ends is on top; for every choice. -/
theorem fiveFirstPair_low (hχ : Chooser χ) (hp : Function.Injective p) (hn : n = 4) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : FiveFirstPairHigh p u)
    (n1 : ¬ Outer 1 p v) (n2 : ¬ Outer (-1) p v) (hv : p v 1 < p u 1) :
    step5 χ n m col τ s p v = p v ∨ ((∀ o e, (o = 1 ∨ o = -1) → Outer o p e → p e 1 = p v 1) ∧ FiveFirstPairSunk p v (step5 χ n m col τ s p v)) := by
  by_cases hσ : v ∈ τ
  swap
  · exact Or.inl (ite_eq_right hσ)
  obtain ⟨su, se⟩ := fiveFirstPair_sight hn hp hb H n1 n2 hv
  have hq := fl_inj (hs v) hp
  obtain ⟨B, hB⟩ := exists_outer hq v (o := 1) (Or.inl rfl)
  obtain ⟨A, hA⟩ := exists_outer hq v (o := -1) (Or.inr rfl)
  have hA' := fiveFirstPair_back (hs v) hA
  have hB' := fiveFirstPair_back (hs v) hB
  have gA := (sg_mul (hs v) (o := -1) (Or.inr rfl)).1
  have gB := (sg_mul (hs v) (o := 1) (Or.inl rfl)).1
  rw [fiveFirstPair_turn (χ := χ) (m := m) (col := col) hs hσ]
  rcases fiveFirstPair_ruleLow (col := col) hχ hq (fiveFirstPair_broad (hs v) hb) (fivePairRounds_mid (col := col) (hs v) hp n1 n2) hA hB
    ((sees_flip (hs v) p v A).2 (se _ A gA hA')) ((sees_flip (hs v) p v B).2 (se _ B gB hB')) ((sees_flip (hs v) p v u).2 su)
    (fun h => by rw [h] at hv; exact lt_irrefl _ hv) (fun h => fiveFirstPair_not H gA (by rw [h]; exact hA')) (fun h => fiveFirstPair_not H gB (by rw [h]; exact hB'))
    (by simp only [flip_one']; exact hv) (fun j => by simp only [flip_one']; exact H.top j) with h | ⟨h1, h2, h3⟩
  · left; rw [h]; exact Program.flip_flip (hs v) _
  · right
    simp only [flip_one'] at h1 h2
    refine ⟨fun o e ho he => ?_, fiveFirstPair_sunkBack (hs v) h3⟩
    have h4 := outer_fl (hs v) he
    rcases (sg_mul (hs v) ho).1 with h | h <;> rw [h] at h4
    · rw [outer_unique h4 hB]; exact h2
    · rw [outer_unique h4 hA]; exact h1

/-- **(1) What a robot between the ends does while one of them is on top**, with four robots and for every choice: it stays; or it sinks from the highest level, and an end is
there, too; or it sinks from a lower level, on which both ends are. -/
theorem fiveFirstPair_moves (hχ : Chooser χ) (hp : Function.Injective p) (hn : n = 4) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (H : FiveFirstPairHigh p u)
    (n1 : ¬ Outer 1 p j) (n2 : ¬ Outer (-1) p j) :
    step5 χ n m col τ s p j = p j ∨ (FiveFirstPairSunk p j (step5 χ n m col τ s p j) ∧
      ((p j 1 = p u 1 ∧ ∃ o e, (o = 1 ∨ o = -1) ∧ Outer o p e ∧ p e 1 = p u 1) ∨
        (p j 1 < p u 1 ∧ ∀ o e, (o = 1 ∨ o = -1) → Outer o p e → p e 1 = p j 1))) := by
  rcases (H.top j).lt_or_eq with h | h
  · exact (fiveFirstPair_low (m := m) (col := col) (τ := τ) hχ hp hn hb hs H n1 n2 h).imp id fun h' => ⟨h'.2, Or.inr ⟨h, h'.1⟩⟩
  · refine (fiveFirstPair_top (m := m) (col := col) (τ := τ) hχ hp hn hb hs (u := j) ⟨n1, n2, fun i => (H.top i).trans h.ge⟩).imp id fun h' => ⟨h'.1, Or.inl ⟨h, ?_⟩⟩
    obtain ⟨-, o, e, ho, he, h3⟩ := h'
    exact ⟨o, e, ho, he, h3.trans h⟩

end Rule

/-! ## An end that goes inside -/

section Inside

variable {n m : ℕ} {q p : Config n} {col : Fin n → Fin m} {o : ℝ} {e u : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- `FivePairRounds.fivePairRounds_leave` without the pair: **what an end that goes inside sees**, in its frame.  `c` is the outermost robot in sight on the other side, `j` the heir. -/
theorem fiveFirstPair_leave (hm : 0 < m) (hq : Function.Injective q)
    (hT : (o = -1 ∧ LeftTerm (q e) ((globalView col q e).image Prod.fst)) ∨
      (o = 1 ∧ RightTerm (q e) ((globalView col q e).image Prod.fst) ∧ ¬ LeftTerm (q e) ((globalView col q e).image Prod.fst)))
    (hS : ((globalView col q e).image Prod.fst).Nonempty)
    (h : o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0 < o * q e 0) :
    1 < m ∧ ∃ c j, c ≠ e ∧ SeesOpaque q e c ∧ q c 1 = q e 1 ∧ o * q c 0 < o * q e 0 ∧ j ≠ e ∧ FivePairRoundsHeir m o q e c j ∧
      (∀ i, i ≠ e → i ≠ c → SeesOpaque q e i → q i 1 < q e 1) ∧
      (o * q e 0 + o * q c 0) / 2 < o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0 ∧
      o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0 < o * q j 0 := by
  have hz := Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst)
  have hsp := fiveInside_span hz
  have hL0 : farL (insert (q e) ((globalView col q e).image Prod.fst)) 0 ≤ q e 0 := by
    have := Distinct.lowOf_le hz fun y : P => y 0
    show lowOf _ _ - _ * _ ≤ _
    simp only at this; linarith
  have hR0 : q e 0 ≤ farR (insert (q e) ((globalView col q e).image Prod.fst)) 0 := by
    have := Distinct.le_highOf hz fun y : P => y 0
    show _ ≤ highOf _ _ + _ * _
    simp only at this; linarith
  have hk : ∀ D : View m, D.k ≤ m := fun D => (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  unfold endRule5 at h ⊢
  rcases hT with ⟨rfl, hT⟩ | ⟨rfl, hT, hT'⟩
  · simp only [ite_eq_left hT] at h ⊢
    split_ifs at h ⊢ with c2 c3
    · linarith
    · unfold endDest3 at h ⊢
      split_ifs at h ⊢ with d
      · obtain ⟨hbS, -⟩ := right_mem hS
        obtain ⟨b, be, sb, hb⟩ := mem_vis.1 hbS
        have hab : q e 0 < q b 0 := by
          rw [hb]; rcases hT _ hbS with h | ⟨h, -⟩
          · exact h
          · exact absurd h (c2.1 _ hbS)
        rw [← hb] at d ⊢
        obtain ⟨j, j1, j2, j3, j4⟩ := fivePairRounds_heir hm (Or.inr rfl) hab d
        have hj : FivePairRoundsHeir m (-1) q e b j := by
          unfold FivePairRoundsHeir fiveFarWidth
          rw [j3, j4, radius_of hab]; unfold midX
          constructor <;> ring
        refine ⟨d.2.2.1.trans_le (hk _), b, j, be, sb, d.1.symm, by linarith, j1, hj, fun i ie ib si =>
          (d.2.1 (q i) (mem_vis.2 ⟨i, ie, si, rfl⟩) (fun h => ie (hq h)) fun h => ib (hq h)).1, ?_, ?_⟩
        · refine lt_of_eq_of_lt ?_ (grid_half hm _ hab (Or.inr rfl))
          unfold midX; ring
        · have := fiveNextPair_deep (D := viewAt (q e) (q b) (q e) (globalView col q e)) (z := q e) hm
            ((globalView col q e).image Prod.fst) hab (Or.inr rfl)
          refine this.trans_eq ?_
          rw [j3]; ring
      · exact absurd h (lt_irrefl _)
    · linarith
  · simp only [ite_eq_right hT'] at h ⊢
    split_ifs at h ⊢ with c2 c3
    · linarith
    · unfold endDest3 at h ⊢
      split_ifs at h ⊢ with d
      · obtain ⟨haS, -⟩ := left_mem hS
        obtain ⟨a, ae, sa, ha⟩ := mem_vis.1 haS
        have hab : q a 0 < q e 0 := by
          rw [ha]; rcases hT _ haS with h | ⟨h, -⟩
          · exact h
          · exact absurd h (c2.1 _ haS)
        rw [← ha] at d ⊢
        obtain ⟨j, j1, j2, j3, j4⟩ := fivePairRounds_heir hm (Or.inl rfl) hab d
        have hj : FivePairRoundsHeir m 1 q e a j := by
          unfold FivePairRoundsHeir fiveFarWidth
          rw [j3, j4, radius_of hab, d.1]; unfold midX
          constructor <;> ring
        refine ⟨d.2.2.1.trans_le (hk _), a, j, ae, sa, d.1, by linarith, j1, hj, fun i ie ia si =>
          (d.2.1 (q i) (mem_vis.2 ⟨i, ie, si, rfl⟩) (fun h => ia (hq h)) fun h => ie (hq h)).1.trans_eq d.1, ?_, ?_⟩
        · refine lt_of_eq_of_lt ?_ (grid_half hm _ hab (Or.inl rfl))
          unfold midX; ring
        · have := fiveNextPair_deep (D := viewAt (q a) (q e) (q e) (globalView col q e)) (z := q e) hm
            ((globalView col q e).image Prod.fst) hab (Or.inl rfl)
          refine this.trans_eq ?_
          rw [j3]; ring
      · exact absurd h (lt_irrefl _)
    · linarith

/-- **What an end that goes inside sees**, for every choice. -/
theorem fiveFirstPair_inside (hp : Function.Injective p) (hb : Broad p) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : o * step5 χ n m col τ s p e 0 < o * p e 0) :
    1 < m ∧ ∃ c j, c ≠ e ∧ SeesOpaque p e c ∧ p c 1 = p e 1 ∧ o * p c 0 < o * p e 0 ∧ j ≠ e ∧ FivePairRoundsHeir m o p e c j ∧
      (∀ i, i ≠ e → i ≠ c → SeesOpaque p e i → p i 1 < p e 1) ∧
      (o * p e 0 + o * p c 0) / 2 < o * step5 χ n m col τ s p e 0 ∧ o * step5 χ n m col τ s p e 0 < o * p j 0 := by
  have hσ : e ∈ τ := by
    by_contra h'
    rw [show step5 χ n m col τ s p e = p e from ite_eq_right h'] at h; exact lt_irrefl _ h
  obtain ⟨hv, e1⟩ := fiveInside_turn (χ := χ) (m := m) (col := col) hp hb ho he hs hσ
  have hq := fl_inj (hs e) hp
  have hne : ((globalView col (fl (s e) p) e).image Prod.fst).Nonempty := by
    obtain ⟨y, hy, -⟩ := fiveFirstPair_other (col := col) hq (fiveFirstPair_broad (hs e) hb) e
    exact ⟨y, hy⟩
  have e2 : ∀ x : ℝ, o * s e * (s e * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul (hs e) ho).2]
  have e3 : ∀ x : P, o * Program.flip (s e) x 0 = o * s e * x 0 := fun x => by rw [flip_zero', mul_assoc]
  rw [e1, e3] at h ⊢
  obtain ⟨hm, c, j, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := fiveFirstPair_leave (Fin.pos (col e)) hq hv hne (by rw [flip_zero', e2]; exact h)
  simp only [flip_zero', flip_one', e2] at h3 h4 h7 h8 h9
  exact ⟨hm, c, j, h1, (sees_flip (hs e) p e c).1 h2, h3, h4, h5, (fivePairRounds_heir_flip (hs e) ho).1 h6,
    fun i a b c => h7 i a b ((sees_flip (hs e) p e i).2 c), h8, h9⟩

/-- **A heir before the first pair**: `u` is a top robot between the ends, the end `e` of the side `o` is on its level, and `v` is on the heir place of `e` over the two. -/
def FiveFirstPairHeir (m : ℕ) (p : Config n) : Prop :=
  ∃ o e u v, (o = 1 ∨ o = -1) ∧ Outer o p e ∧ FiveFirstPairHigh p u ∧ p u 1 = p e 1 ∧ o * p u 0 < o * p e 0 ∧ v ≠ e ∧ v ≠ u ∧ FivePairRoundsHeir m o p e u v

/-- **(1) An end goes inside before the first pair only from a heir state**, for every number of robots and every choice; and where it lands: in its half, further in than the heir, at least
a third of the width deep. -/
theorem fiveFirstPair_departs (hχ : Chooser χ) (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hN : ∀ o e f, ¬ Pair o p e f)
    (ho : o = 1 ∨ o = -1) (he : Outer o p e) (h : o * step5 χ n m col τ s p e 0 < o * p e 0) :
    1 < m ∧ ∃ u v, FiveFirstPairHigh p u ∧ p u 1 = p e 1 ∧ o * p u 0 < o * p e 0 ∧ v ≠ e ∧ v ≠ u ∧ FivePairRoundsHeir m o p e u v ∧
      (o * p e 0 + o * p u 0) / 2 < o * step5 χ n m col τ s p e 0 ∧ o * step5 χ n m col τ s p e 0 < o * p v 0 ∧
      (o * p e 0 - o * p u 0) / 3 ≤ p e 1 - step5 χ n m col τ s p e 1 := by
  obtain ⟨hm, u, v, ue, su, lu, xu, ve, hv, low, x1, x2⟩ := fiveFirstPair_inside hp hb ho he hs h
  have R := round5 (col := col) hχ hp (σ := τ) hs
  have K : Kind5 m p col e (step5 χ n m col τ s p e) := kind_step hχ hp hs e
  have hσ : e ∈ τ := by
    by_contra h'
    rw [show step5 χ n m col τ s p e = p e from ite_eq_right h'] at h; exact lt_irrefl _ h
  have top : ∀ j, p j 1 ≤ p e 1 := fun j => by
    by_contra hno
    exact lt_asymm h (R.climb o e ho hb he hσ ⟨j, not_le.1 hno⟩).1
  obtain ⟨c0, c1, s1⟩ := fiveFourWhole_cos hm
  have hW : 0 < o * p e 0 - o * p u 0 := by linarith
  have k0 := mul_pos hW c0
  have k1 := mul_lt_mul_of_pos_left s1 hW
  have k2 := mul_lt_mul_of_pos_left c1 hW
  obtain ⟨h1, h2⟩ := id hv
  have eW : fiveFarWidth o p e u = o * p e 0 - o * p u 0 := rfl
  rw [eW] at h1 h2
  have vu : v ≠ u := fun h' => by rw [h', lu] at h2; linarith
  have nu : ¬ Outer (-o) p u := fun hu => by
    refine hN o e u ⟨ho, he, hu, xu, lu, fun i ie iu => lt_of_le_of_ne (top i) fun hl => ?_⟩
    have si : ¬ SeesOpaque p e i := fun si => (low i ie iu si).ne hl
    obtain ⟨d, d1, d2, ⟨t, t0, t1, e0, e1⟩, sd⟩ := StageInside.nearest hp si
    have ld : p d 1 = p e 1 := by rw [e1, hl]; ring
    have du : d = u := by
      by_contra du
      exact (low d d1 du sd).ne ld
    rw [du] at e0
    have h3 := hu.le i
    have h4 : (1 - t) * (o * p e 0 - o * p i 0) = o * p u 0 - o * p i 0 := by rw [e0]; ring
    have xi : o * p i 0 < o * p e 0 := by
      rcases he i ie with h' | ⟨-, h'⟩
      · exact h'
      · exact absurd h' (not_lt.2 (top i))
    have h5 := mul_pos (sub_pos.2 t1) (sub_pos.2 xi)
    linarith
  have mid := fiveFirstPair_sides ho (fun hu => ue (outer_unique hu he)) nu
  refine ⟨hm, u, v, ⟨mid.1, mid.2, fun j => (top j).trans lu.ge⟩, lu, xu, ve, vu, hv, x1, x2, ?_⟩
  generalize step5 χ n m col τ s p e = x at K h x1 x2 ⊢
  rcases K with K | ⟨K, K0⟩ | ⟨K, K0⟩ | ⟨-, K1, -, -, -, -, -⟩ | ⟨a, b, hl, hab, hi, si, hlow, hx, hx1, hr, hd, -⟩
  · rw [K] at h; exact absurd h (lt_irrefl _)
  · exfalso
    rcases ho with rfl | rfl
    · rcases K u ue with h' | ⟨h', -⟩ <;> linarith
    · linarith
  · exfalso
    rcases ho with rfl | rfl
    · linarith
    · rcases K u ue with h' | ⟨h', -⟩ <;> linarith
  · exfalso
    have h3 : p v 0 ≠ p e 0 := fun h' => by rw [h'] at h1; linarith
    have := (fiveFirstPair_near (fiveInside_neg ho) (by linarith) (K1 v h3)).1
    linarith
  · have hea : e = a ∨ e = b := by
      by_contra hno
      obtain ⟨n1, n2⟩ := not_or.1 hno
      exact absurd (hlow e (mem_bod.2 ⟨n1, n2, hi⟩)) (not_lt.2 (top a))
    have la : p a 1 = p e 1 := by
      rcases hea with h' | h'
      · rw [h']
      · rw [h', hl]
    have hua : u = a ∨ u = b := by
      by_contra hno
      obtain ⟨n1, n2⟩ := not_or.1 hno
      exact (hlow u (mem_bod.2 ⟨n1, n2, si u ue su⟩)).ne (lu.trans la.symm)
    rw [radius_of hab, la] at hd
    rcases hea with h3 | h3 <;> rcases hua with h4 | h4
    · exact absurd (h4.trans h3.symm) ue
    · rw [← h3, ← h4] at hd hab
      rcases ho with rfl | rfl <;> linarith
    · rw [← h3, ← h4] at hd hab
      rcases ho with rfl | rfl <;> linarith
    · exact absurd (h4.trans h3.symm) ue

end Inside

/-! ## Heirs -/

section Heirs

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o : ℝ} {e j w : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- A robot that is no end is after its move not further out than an end was. -/
theorem fiveFirstPair_in {q : Config n} (R : Round τ p q) (hb : Broad p) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (je : j ≠ e)
    (h : q j = p j ∨ FiveFirstPairSunk p j (q j)) : o * q j 0 ≤ o * p e 0 := by
  have h1 := he.le j
  rcases h with h | h
  · rw [h]; exact h1
  · by_cases hc : p e 0 = p j 0
    · rcases R.column hb ho he je hc.symm with h' | h'
      · rw [h']; exact h1
      · linarith
    · have := (fiveFirstPair_near ho h1 (h.2 e hc).1).1
      linarith

/-- **No new heir comes** while no end goes inside and a robot between the ends is on top: with four robots and for every choice. -/
theorem fiveFirstPair_keep (hχ : Chooser χ) (hp : Function.Injective p) (hn : n = 4) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hm : 1 < m)
    (H : FiveFirstPairHigh p w) (hd : ¬ Departure p (step5 χ n m col τ s p)) (hq : FiveFirstPairHeir m (step5 χ n m col τ s p)) : FiveFirstPairHeir m p := by
  have R := round5 (col := col) hχ hp (σ := τ) hs
  have mv := fun j => fiveFirstPair_moves (m := m) (col := col) (τ := τ) (j := j) hχ hp hn hb hs H
  have tp := fiveFirstPair_top (m := m) (col := col) (τ := τ) hχ hp hn hb hs H
  have tn := fun (o : ℝ) (e i : Fin n) (ho : o = 1 ∨ o = -1) (he : Outer o p e) (hi : i ≠ e) =>
    fiveFourWhole_turn (χ := χ) (m := m) (col := col) (τ := τ) hp hb ho he hi hs
  generalize step5 χ n m col τ s p = q at R mv tp tn hd hq
  obtain ⟨o, e, u, v, ho, he', hu', hlev, hlt, ve, vu, h⟩ := hq
  obtain ⟨e0, he⟩ := exists_outer hp u ho
  rw [outer_unique (R.outer hb hd ho he) he'] at he
  obtain ⟨f, hf⟩ := exists_outer hp u (fiveInside_neg ho)
  have hf' := R.outer hb hd (fiveInside_neg ho) hf
  have ue : u ≠ e := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  have uf : u ≠ f := fun h => fiveFirstPair_not hu' (fiveInside_neg ho) (by rw [h]; exact hf')
  have fe : f ≠ e := fun h => by have := outer_opp hb ho he hf; rw [h] at this; exact lt_irrefl _ this
  obtain ⟨c0, c1, s1⟩ := fiveFourWhole_cos hm
  have hW : 0 < o * q e 0 - o * q u 0 := by linarith
  have k0 := mul_pos hW c0
  have k1 := mul_lt_mul_of_pos_left s1 hW
  obtain ⟨h1, h2⟩ := h
  have eW : fiveFarWidth o q e u = o * q e 0 - o * q u 0 := rfl
  rw [eW] at h1 h2
  have vf : v ≠ f := fun h => by have := hf'.le u; rw [← h] at this; linarith
  have nu := fiveFirstPair_sides ho (fun h => ue (outer_unique h he)) fun h => uf (outer_unique h hf)
  have nv := fiveFirstPair_sides ho (fun h => ve (outer_unique h he)) fun h => vf (outer_unique h hf)
  -- the highest level stays, and `u` rests on it
  have hL : p w 1 ≤ q u 1 := by
    rcases tp with h | ⟨-, o', g, ho', hg, h'⟩
    · rw [← h]; exact hu'.top w
    · have := (R.end_up hb hd ho' hg).2.1
      linarith [hu'.top g]
  have eu : q u = p u := (mv u nu.1 nu.2).resolve_right fun h => by linarith [h.1.1, H.top u]
  rw [eu] at hL hlev hlt h1 h2 hW k0 k1
  have Hu : FiveFirstPairHigh p u := ⟨nu.1, nu.2, fun j => (H.top j).trans hL⟩
  have out := not_departs hd ho he
  have mv' := (mv v nv.1 nv.2).imp id fun h => h.1
  have vin := fiveFirstPair_in R hb ho he ve mv'
  -- `v` did not come from the highest level: it would not be deep enough
  have deep : p v 1 ≠ p u 1 := fun hl => by
    rcases mv' with h | h
    · rw [h, ← hlev, hl] at h2; linarith
    · have uv : p u 0 ≠ p v 0 := fun h' => vu (hp (P_ext h'.symm hl))
      obtain ⟨a1, a2⟩ := h.2 u uv
      rcases le_total (o * p v 0) (o * p u 0) with h3 | h3
      · have := (fiveFirstPair_near ho h3 a1).1
        linarith
      · rw [fiveFirstPair_dist (fiveInside_neg ho) (by linarith)] at a2
        linarith [he.le v]
  have lv : p v 1 < p u 1 := lt_of_le_of_ne (Hu.top v) deep
  by_cases me : q e = p e
  · rcases mv v nv.1 nv.2 with h | ⟨-, ⟨h3, -⟩ | ⟨-, h3⟩⟩
    · refine ⟨o, e, u, v, ho, he, Hu, by rw [← me]; exact hlev, by rw [← me]; exact hlt, ve, vu, ?_, ?_⟩
      · show _ = _ + (o * p e 0 - o * p u 0) / 2 * _
        rw [← h, ← me]; exact h1
      · show _ = _ - (o * p e 0 - o * p u 0) / 2 * _
        rw [← h, ← me]; exact h2
    · exact absurd (h3.trans (le_antisymm (Hu.top w) (H.top u))) deep
    · exact absurd (by rw [hlev, me]; exact (h3 o e ho he).symm) deep
  · exfalso
    have seen := fiveFirstPair_sight hn hp hb Hu nv.1 nv.2 lv
    have sev := StageInside.sees_symm (seen.2 o e ho he)
    obtain ⟨k, k1', k2', k3', all⟩ := fiveFourWhole_four hn ue ve vu
    have fk : f = k := by
      rcases all f with h | h | h | h
      · exact absurd h fe
      · exact absurd h.symm uf
      · exact absurd h.symm vf
      · exact h
    rcases tn o e u ho he ue with h | ⟨-, h⟩ | ⟨⟨y, hy, ly⟩, far⟩
    · exact me h
    · linarith
    · obtain ⟨y', a1, a2, a3, a4⟩ : ∃ y', y' ≠ e ∧ y' ≠ v ∧ SeesOpaque p e y' ∧ o * p y' 0 ≤ o * p u 0 := by
        rcases hy with h | ⟨ye, sy⟩
        · rw [h, ← hlev] at ly
          have xu : o * p u 0 < o * p e 0 := by
            rcases he u ue with h' | ⟨-, h'⟩
            · exact h'
            · rw [ly] at h'; exact absurd h' (lt_irrefl _)
          refine ⟨u, ue, vu.symm, Distinct.sees_of fun l l1 l2 t t0 t1 e0 e1 => ?_, le_rfl⟩
          rcases all l with h' | h' | h' | h'
          · exact l1 h'
          · exact l2 h'
          · rw [h', ← ly] at e1; linarith
          · have h3 := hf.le u
            rw [fk, ← h'] at h3
            have h4 := mul_pos (sub_pos.2 t1) (sub_pos.2 xu)
            have h5 : o * p l 0 = o * p e 0 + t * (o * p u 0 - o * p e 0) := by rw [← e0]; ring
            linarith
        · refine ⟨y, ye, fun h => ?_, sy, ?_⟩
          · rw [h, ← hlev] at ly; exact deep ly.symm
          · rcases all y with h' | h' | h' | h'
            · exact absurd h' ye
            · rw [h']
            · rw [h', ← hlev] at ly; exact absurd ly.symm deep
            · rw [h', ← fk]; linarith [hf.le u]
      have h3 := far y' v a1 ve a2 a3 sev
      have h4 := fiveFirstPair_leAbs ho (p e 0) (p y' 0)
      have h5 := abs_nonneg (p e 1 - p y' 1)
      have h6 := he.le u
      linarith

/-- **After an end went inside there is no heir**, with four robots, before the first pair and for every choice; and there are two colours or more. -/
theorem fiveFirstPair_after (hχ : Chooser χ) (hp : Function.Injective p) (hn : n = 4) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hN : ∀ o e f, ¬ Pair o p e f)
    (hd : Departure p (step5 χ n m col τ s p)) : 1 < m ∧ FiveFirstPairHeir m p ∧ ¬ FiveFirstPairHeir m (step5 χ n m col τ s p) := by
  obtain ⟨o, e, ho, he, h⟩ := hd
  have dep := fun (o : ℝ) (e : Fin n) (ho : o = 1 ∨ o = -1) (he : Outer o p e) => fiveFirstPair_departs (m := m) (col := col) (τ := τ) hχ hp hb hs hN ho he
  obtain ⟨hm, u, v, H, lu, xu, ve, vu, hv, x1, x2, x3⟩ := dep o e ho he h
  refine ⟨hm, ⟨o, e, u, v, ho, he, H, lu, xu, ve, vu, hv⟩, ?_⟩
  obtain ⟨f, hf⟩ := exists_outer hp u (fiveInside_neg ho)
  have fu : f ≠ u := fun h => fiveFirstPair_not H (fiveInside_neg ho) (by rw [← h]; exact hf)
  have fe : f ≠ e := fun h => by have := outer_opp hb ho he hf; rw [h] at this; exact lt_irrefl _ this
  have ue : u ≠ e := fun h => by rw [h] at xu; exact lt_irrefl _ xu
  obtain ⟨c0, c1, s1⟩ := fiveFourWhole_cos hm
  have hW : 0 < o * p e 0 - o * p u 0 := by linarith
  have k0 := mul_pos hW c0
  have k1 := mul_lt_mul_of_pos_left s1 hW
  obtain ⟨h1, h2⟩ := id hv
  have eW : fiveFarWidth o p e u = o * p e 0 - o * p u 0 := rfl
  rw [eW] at h1 h2
  have xf : o * p f 0 ≤ o * p u 0 := by linarith [hf.le u]
  have vf : v ≠ f := fun h => by rw [h] at h1; linarith
  have lv : p v 1 < p u 1 := by linarith
  have nv := fiveFirstPair_sides ho (fun h => ve (outer_unique h he)) fun h => vf (outer_unique h hf)
  have ev : step5 χ n m col τ s p v = p v :=
    (fiveFirstPair_low (m := m) (col := col) (τ := τ) hχ hp hn hb hs H nv.1 nv.2 lv).resolve_right fun h => by
      have := h.1 o e ho he; linarith
  obtain ⟨k, k1', k2', k3', all⟩ := fiveFourWhole_four hn ue ve vu
  have fk : f = k := by
    rcases all f with h | h | h | h
    · exact absurd h fe
    · exact absurd h fu
    · exact absurd h.symm vf
    · exact h
  -- the other end does not go inside
  have ff : o * step5 χ n m col τ s p f 0 ≤ o * p u 0 := by
    refine le_trans (not_lt.1 fun h' => ?_) xf
    obtain ⟨-, u2, v2, H2, l2, y1, w1, w2, ⟨g1, g2⟩, -, -, -⟩ := dep (-o) f (fiveInside_neg ho) hf (by linarith)
    have eW2 : fiveFarWidth (-o) p f u2 = -o * p f 0 - -o * p u2 0 := rfl
    rw [eW2] at g1 g2
    have hW2 : 0 < -o * p f 0 - -o * p u2 0 := by linarith
    have k3 := mul_pos hW2 c0
    have k4 := mul_lt_mul_of_pos_left s1 hW2
    have lf : p f 1 = p u 1 := by rw [← l2]; exact le_antisymm (H.top u2) (H2.top u)
    have vv : v2 = v := by
      rcases all v2 with h | h | h | h
      · rw [h, lf] at g2; linarith
      · rw [h, lf] at g2; linarith
      · exact h
      · exact absurd (h.trans fk.symm) w1
    rw [vv] at g1
    linarith [he.le u2]
  -- where `u` comes
  have uu : p u 1 - (o * p e 0 - o * p u 0) / 3 < step5 χ n m col τ s p u 1 ∧
      o * step5 χ n m col τ s p u 0 < o * p u 0 + (o * p e 0 - o * p u 0) / 3 := by
    rcases fiveFirstPair_top (m := m) (col := col) (τ := τ) hχ hp hn hb hs H with h | ⟨h, -⟩
    · rw [h]; exact ⟨by linarith, by linarith⟩
    · obtain ⟨a1, a2⟩ := h.2 e fun h' => by rw [h'] at xu; exact lt_irrefl _ xu
      have a3 := (fiveFirstPair_near ho xu.le a1).1
      rw [fiveFirstPair_dist ho xu.le] at a2
      exact ⟨by linarith, by linarith⟩
  generalize step5 χ n m col τ s p = q at x1 x2 x3 ev ff uu
  obtain ⟨uu1, uu2⟩ := uu
  rintro ⟨o2, e2, u2, v2, ho2, -, H2, l2, y1, w1, w2, g1, -⟩
  have eW2 : fiveFarWidth o2 q e2 u2 = o2 * q e2 0 - o2 * q u2 0 := rfl
  rw [eW2] at g1
  have hW2 : 0 < o2 * q e2 0 - o2 * q u2 0 := by linarith
  have k3 := mul_pos hW2 c0
  have k4 := mul_lt_mul_of_pos_left c1 hW2
  have b1 : o2 * q u2 0 < o2 * q v2 0 := by linarith
  have b2 : o2 * q v2 0 < o2 * q e2 0 := by linarith
  have t2 := H2.top u
  -- only `u` and `f` can be on top now
  have hi : ∀ i, q i 1 = q u2 1 → i = u ∨ i = f := fun i h => by
    rcases all i with h' | h' | h' | h'
    · rw [h'] at h; linarith
    · exact Or.inl h'
    · rw [h', ev] at h; linarith
    · exact Or.inr (h'.trans fk.symm)
  have left : ∀ i, i = u ∨ i = f → o * q i 0 < o * p u 0 + (o * p e 0 - o * p u 0) / 3 := by
    rintro i (h | h)
    · rw [h]; exact uu2
    · rw [h]; linarith
  have le2 := left e2 (hi e2 l2.symm)
  have lu2 := left u2 (hi u2 rfl)
  have ne2 : e2 ≠ u2 := fun h => by rw [h] at y1; exact lt_irrefl _ y1
  have rv : (o * p e 0 + o * p u 0) / 2 < o * q v2 0 := by
    rcases all v2 with h | h | h | h
    · rw [h]; exact x1
    · exfalso
      rcases hi e2 l2.symm with a | a <;> rcases hi u2 rfl with b | b
      · exact ne2 (a.trans b.symm)
      · exact w1 (h.trans a.symm)
      · exact w2 (h.trans b.symm)
      · exact ne2 (a.trans b.symm)
    · rw [h, ev]; linarith
    · exfalso
      have h := h.trans fk.symm
      rcases hi e2 l2.symm with a | a <;> rcases hi u2 rfl with b | b
      · exact ne2 (a.trans b.symm)
      · exact w2 (h.trans b.symm)
      · exact w1 (h.trans a.symm)
      · exact ne2 (a.trans b.symm)
  rcases ho with rfl | rfl <;> rcases ho2 with rfl | rfl <;> linarith

end Heirs

/-! ## (2) Whole runs -/

section Runs

variable {n m : ℕ} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {a b b' d k t T M : ℕ}

/-- **One round before the first pair**: an end goes inside only from a heir state, and leaves none; and without this no heir comes. -/
theorem fiveFirstPair_round (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 4) (hb : Broad (c k)) (hN : ∀ o e f, ¬ Pair o (c k) e f) :
    (Departure (c k) (c (k + 1)) → 1 < m ∧ FiveFirstPairHeir m (c k) ∧ ¬ FiveFirstPairHeir m (c (k + 1))) ∧
      (1 < m → ¬ Departure (c k) (c (k + 1)) → FiveFirstPairHeir m (c (k + 1)) → FiveFirstPairHeir m (c k)) := by
  obtain ⟨s, hs, es⟩ := hr.step k
  refine ⟨fun h => ?_, fun hm hd h => ?_⟩
  · rw [es] at h ⊢
    exact fiveFirstPair_after hχ (hr.inj k) hn hb hs hN h
  · rcases fiveFirstPair_cases (hr.inj k) hb with ⟨w, H⟩ | ⟨o, f, ho, H⟩ | ⟨o, e, f, H⟩
    · rw [es] at hd h
      exact fiveFirstPair_keep hχ (hr.inj k) hn hb hs hm H hd h
    · exfalso
      obtain ⟨o', e', u, v, ho', he', hu, hl, -⟩ := h
      rcases fiveFourWhole_next hχ hr ho H with K | ⟨e, -, K⟩
      · by_cases uf : u = f
        · exact fiveFirstPair_not hu (fiveInside_neg ho) (by rw [uf]; exact fivePairRounds_outer K)
        · exact absurd (hu.top f) (not_le.2 (K.low u uf))
      · by_cases ue : u = e
        · exact fiveFirstPair_not hu K.ho (by rw [ue]; exact K.he)
        by_cases uf : u = f
        · exact fiveFirstPair_not hu (fiveInside_neg K.ho) (by rw [uf]; exact K.hf)
        · exact absurd (hu.top e) (not_le.2 (K.low u ue uf))
    · exact absurd H (hN o e f)

/-- Without a heir none comes before the first pair, and no end goes inside. -/
theorem fiveFirstPair_quiet (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 4) (hm : 1 < m) (hb : Broad (c t)) (hH : ¬ FiveFirstPairHeir m (c t))
    (hN : ∀ k, t ≤ k → k < T → ∀ o e f, ¬ Pair o (c k) e f) : ∀ k, t ≤ k → k ≤ T → ¬ FiveFirstPairHeir m (c k) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact fun _ => hH
  | succ k hk ih =>
    intro h h'
    have K := fiveFirstPair_round hχ hr hn (run_broad hχ hr hb k hk) (hN k hk (by omega))
    have ih := ih (by omega)
    exact ih (K.2 hm (fun hd => ih (K.1 hd).2.1) h')

/-- **(2) With four robots that are not in one column there is at most one round before the first pair in which an end goes inside**, for every choice and every fair schedule. -/
theorem fiveFirstPair_once (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 4) (hb : Broad (c t))
    (hN : ∀ k, t ≤ k → k < T → ∀ o e f, ¬ Pair o (c k) e f) : (departures c t T).card ≤ 1 := by
  refine Finset.card_le_one.2 ?_
  have key : ∀ a ∈ departures c t T, ∀ b ∈ departures c t T, ¬ a < b := by
    intro a ha b hb' hlt
    unfold departures at ha hb'
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb'
    obtain ⟨⟨a1, a2⟩, a3⟩ := ha
    obtain ⟨⟨b1, b2⟩, b3⟩ := hb'
    obtain ⟨hm, -, h1⟩ := (fiveFirstPair_round hχ hr hn (run_broad hχ hr hb a a1) (hN a a1 a2)).1 a3
    have h2 := fiveFirstPair_quiet (T := T) hχ hr hn hm (run_broad hχ hr hb (a + 1) (by omega)) h1 (fun k h h' => hN k (by omega) h') b (by omega) b2.le
    exact h2 ((fiveFirstPair_round hχ hr hn (run_broad hχ hr hb b b1) (hN b b1 b2)).1 b3).2.1
  intro a ha b hb
  exact le_antisymm (not_lt.1 (key b hb a ha)) (not_lt.1 (key a ha b hb))

/-- **(2) If the start has no heir, no end goes inside before the first pair.** -/
theorem fiveFirstPair_none (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 4) (hb : Broad (c t)) (hH : ¬ FiveFirstPairHeir m (c t))
    (hN : ∀ k, t ≤ k → k < T → ∀ o e f, ¬ Pair o (c k) e f) : departures c t T = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
  unfold departures at ha
  simp only [Finset.mem_filter, Finset.mem_Ico] at ha
  obtain ⟨⟨a1, a2⟩, a3⟩ := ha
  have K := (fiveFirstPair_round hχ hr hn (run_broad hχ hr hb a a1) (hN a a1 a2)).1 a3
  exact fiveFirstPair_quiet hχ hr hn K.1 hb hH hN a a1 a2.le K.2.1

/-- **Two epochs, one after the other, without a pair have a round in which an end climbs or goes inside.** -/
theorem fiveFirstPair_window (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 4) (hb : Broad (c a)) (h1 : RoundEpoch σ a b) (bb : b ≤ b')
    (h2 : RoundEpoch σ b' d) (hN : ∀ k, a ≤ k → k ≤ d → ∀ o e f, ¬ Pair o (c k) e f) :
    ∃ r, a ≤ r ∧ r < d ∧ (ClimbRound (σ r) (c r) ∨ Departure (c r) (c (r + 1))) := by
  by_contra hno
  have hno : ∀ r, a ≤ r → r < d → ¬ ClimbRound (σ r) (c r) ∧ ¬ Departure (c r) (c (r + 1)) := fun r h h' =>
    ⟨fun h3 => hno ⟨r, h, h', Or.inl h3⟩, fun h3 => hno ⟨r, h, h', Or.inr h3⟩⟩
  have ab := h1.1
  have bd := h2.1
  have hR := run_rounds hχ hr
  have hbr := run_broad hχ hr hb
  have stay : ∀ {o e}, (o = 1 ∨ o = -1) → Outer o (c a) e → ∀ r, a ≤ r → r ≤ d → Outer o (c r) e := by
    intro o e ho he r h
    induction r, h using Nat.le_induction with
    | base => exact fun _ => he
    | succ r h ih => exact fun h' => (hR r).outer (hbr r h) (hno r h (by omega)).2 ho (ih (by omega))
  have top : ∀ {o e}, (o = 1 ∨ o = -1) → Outer o (c a) e → ∀ k, b ≤ k → k ≤ d → ¬ Over (c k) e := by
    intro o e ho he
    obtain ⟨r, r1, r2, r3⟩ := h1.2 e
    suffices h : ∀ k, r ≤ k → k ≤ d → ¬ Over (c k) e from fun k h' => h k (by omega)
    intro k h
    induction k, h using Nat.le_induction with
    | base => exact fun h' hov => (hno r r1 (by omega)).1 ⟨o, e, ho, stay ho he r r1 h', r3, hov⟩
    | succ k h ih =>
      rintro h' ⟨j, hj⟩
      have ih := ih (by omega)
      have hk := stay ho he k (r1.trans h) (by omega)
      have hdk := (hno k (r1.trans h) (by omega)).2
      have h4 := ((hR k).end_up (hbr k (r1.trans h)) hdk ho hk).2.1
      have hje : j ≠ e := fun h => by rw [h] at hj; exact lt_irrefl _ hj
      rcases (hR k).lift (hbr k (r1.trans h)) hdk ho hk hje with h5 | ⟨x, -, h5⟩
      · exact ih ⟨j, by linarith⟩
      · exact ih ⟨x, by linarith⟩
  obtain ⟨i0, -, -⟩ := id hb
  obtain ⟨B, hB⟩ := exists_outer (hr.inj a) i0 (o := 1) (Or.inl rfl)
  obtain ⟨A, hA⟩ := exists_outer (hr.inj a) i0 (o := -1) (Or.inr rfl)
  have AB : A ≠ B := fun h => by have := hb.ends_ne hA hB; rw [h] at this; exact lt_irrefl _ this
  have leB : ∀ k, b ≤ k → k ≤ d → ∀ j, c k j 1 ≤ c k B 1 := fun k h h' j => not_lt.1 fun h3 => top (Or.inl rfl) hB k h h' ⟨j, h3⟩
  have leA : ∀ k, b ≤ k → k ≤ d → ∀ j, c k j 1 ≤ c k A 1 := fun k h h' j => not_lt.1 fun h3 => top (Or.inr rfl) hA k h h' ⟨j, h3⟩
  -- somebody between the ends is on top
  have hi : ∀ k, b ≤ k → k ≤ d → ∃ u, FiveFirstPairHigh (c k) u := fun k h h' => by
    rcases fiveFirstPair_cases (hr.inj k) (hbr k (by omega)) with H | ⟨o, f, -, H⟩ | ⟨o, e, f, H⟩
    · exact H
    · exfalso
      by_cases h3 : A = f
      · exact absurd (leB k h h' f) (not_le.2 (H.low B fun h4 => AB (h3.trans h4.symm)))
      · exact absurd (leA k h h' f) (not_le.2 (H.low A h3))
    · exact absurd H (hN k (by omega) h' o e f)
  obtain ⟨u, hu⟩ := hi d (by omega) le_rfl
  have uA : u ≠ A := fun h => hu.n2 (by rw [h]; exact stay (Or.inr rfl) hA d (by omega) le_rfl)
  have uB : u ≠ B := fun h => hu.n1 (by rw [h]; exact stay (Or.inl rfl) hB d (by omega) le_rfl)
  have one : ∀ k, b ≤ k → k < d → c k u 1 < c k B 1 ∨ u ∈ σ k → c (k + 1) u 1 < c (k + 1) B 1 := fun k h h' h3 => by
    have hBk := stay (Or.inl rfl) hB k (by omega) h'.le
    have hAk := stay (Or.inr rfl) hA k (by omega) h'.le
    have hbk := hbr k (by omega)
    have up := ((hR k).end_up hbk (hno k (by omega) h').2 (Or.inl rfl) hBk).2.1
    have n1 : ¬ Outer 1 (c k) u := fun h => uB (outer_unique h hBk)
    have n2 : ¬ Outer (-1) (c k) u := fun h => uA (outer_unique h hAk)
    obtain ⟨s, hs, es⟩ := hr.step k
    by_cases h4 : c k u 1 < c k B 1
    · obtain ⟨w, hw⟩ := hi k h h'.le
      rcases fiveFirstPair_moves (m := m) (col := col) (τ := σ k) hχ (hr.inj k) hn hbk hs hw n1 n2 with h5 | ⟨h5, -⟩
      · rw [← es] at h5; rw [h5]; linarith
      · rw [← es] at h5; linarith [h5.1]
    · have eq : c k u 1 = c k B 1 := le_antisymm (leB k h h'.le u) (not_lt.1 h4)
      have h5 := fiveFirstPair_sinks (m := m) (col := col) (τ := σ k) hχ (hr.inj k) hn hbk hs (u := u) ⟨n1, n2, fun j => (leB k h h'.le j).trans eq.ge⟩
        (fun o e ho he => by
          rcases ho with rfl | rfl
          · rw [outer_unique he hBk, eq]
          · rw [outer_unique he hAk]
            exact le_antisymm ((leB k h h'.le A).trans eq.ge) (leA k h h'.le u)) (h3.resolve_left h4)
      rw [← es] at h5; linarith
  obtain ⟨r, r1, r2, r3⟩ := h2.2 u
  have low : ∀ k, r + 1 ≤ k → k ≤ d → c k u 1 < c k B 1 := by
    intro k h
    induction k, h using Nat.le_induction with
    | base => exact fun _ => one r (by omega) r2 (Or.inr r3)
    | succ k h ih => exact fun h' => one k (by omega) (by omega) (Or.inl (ih (by omega)))
  exact absurd (hu.top B) (not_le.2 (low d (by omega) le_rfl))

/-- **The number of epochs without a pair**: `2 M` epochs have at least `M` rounds in which an end climbs or goes inside, and the potential pays for them. -/
theorem fiveFirstPair_count (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 4) {t u : ℕ → ℕ} (hE : Epochs σ (2 * M) t u) (hb : Broad (c (t 0)))
    (hN : ∀ k, t 0 ≤ k → k ≤ t (2 * M) → ∀ o e f, ¬ Pair o (c k) e f) :
    M ≤ 2 * n + (departures c (t 0) (t (2 * M))).card * (2 * n + 2) := by
  have hE' : Epochs σ M (fun i => t (2 * i)) fun i => u (2 * i + 1) := fun i hi => by
    obtain ⟨⟨a1, a2⟩, a3⟩ := hE (2 * i) (by omega)
    obtain ⟨⟨b1, b2⟩, b3⟩ := hE (2 * i + 1) (by omega)
    refine ⟨⟨by show t (2 * i) ≤ u (2 * i + 1); omega, fun j => ?_⟩, b3⟩
    obtain ⟨r, r1, r2, r3⟩ := a2 j
    exact ⟨r, r1, by show r < u (2 * i + 1); omega, r3⟩
  have h1 := epochs_card hE' fun r => ClimbRound (σ r) (c r) ∨ Departure (c r) (c (r + 1))
  rw [Finset.filter_true_of_mem fun i hi => ?_, Finset.card_range] at h1
  swap
  · have hi := Finset.mem_range.1 hi
    have a := hE (2 * i) (by omega)
    have b := hE (2 * i + 1) (by omega)
    have h0 : t 0 ≤ t (2 * i) := hE.mono (Nat.zero_le _) (by omega)
    have h3 : t (2 * i + 1 + 1) ≤ t (2 * M) := hE.mono (by omega) le_rfl
    exact fiveFirstPair_window hχ hr hn (run_broad hχ hr hb _ h0) a.1 a.2 b.1 fun k k1 k2 => hN k (by omega) (by have := b.2; omega)
  have h2 : ((Finset.Ico (t 0) (t (2 * M))).filter fun r => ClimbRound (σ r) (c r) ∨ Departure (c r) (c (r + 1))).card ≤
      ((Finset.Ico (t 0) (t (2 * M))).filter fun r => ClimbRound (σ r) (c r)).card + (departures c (t 0) (t (2 * M))).card := by
    rw [Finset.filter_or]; exact Finset.card_union_le _ _
  have h3 := climbs_le (σ := σ) (p := c) (hE.mono (Nat.zero_le (2 * M)) le_rfl)
  have h4 := losses5_eq (T := t (2 * M)) hχ hr hb
  have h5 := pot_le (c (t (2 * M)))
  have h6 : leaveCost σ c (t 0) (t (2 * M)) ≤ (departures c (t 0) (t (2 * M))).card * (2 * n + 2) := by
    unfold leaveCost
    refine Finset.sum_le_card_nsmul _ _ _ fun r _ => ?_
    have := loss_le_all (σ r) (c r) (c (r + 1))
    omega
  rw [Nat.mul_zero] at h1
  have h7 : M ≤ ((Finset.Ico (t 0) (t (2 * M))).filter fun r => ClimbRound (σ r) (c r) ∨ Departure (c r) (c (r + 1))).card := by convert h1
  omega

/-- **(2) The first pair comes within 39 epochs**, with four robots, from every start and round `s`, for every choice and every fair schedule. -/
theorem fiveFirstPair_comes (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 4) (s : ℕ) :
    ∃ v, s ≤ v ∧ (∃ o e f, Pair o (c v) e f) ∧ (∀ k, s ≤ k → k < v → ∀ o e f, ¬ Pair o (c k) e f) ∧ ∀ T, EpochsBetween σ 39 s T → v ≤ T := by
  have key : ∀ T, EpochsBetween σ 39 s T → ∃ v, (s ≤ v ∧ ∃ o e f, Pair o (c v) e f) ∧ v ≤ T := fun T hT => by
    by_contra hno
    have hN : ∀ k, s ≤ k → k ≤ T → ∀ o e f, ¬ Pair o (c k) e f := fun k h h' o e f H => hno ⟨k, ⟨h, o, e, f, H⟩, h'⟩
    obtain ⟨t, h0, h1, hE⟩ := epochs_of_between hT
    have e0 := (hE 0 (by omega)).1
    have t1 : t 0 ≤ t 1 := e0.1
    have hb : Broad (c (t 1)) := by
      by_cases hL : ∃ r, t 0 ≤ r ∧ r < t 1 ∧ Level (c r)
      · obtain ⟨r, -, r2, r3⟩ := hL
        exact run_broad hχ hr (broad_of_level r3) _ r2.le
      · exact broad_of_epoch hr.inj (run_rounds hχ hr) e0 (two_robots hr ⟨0, by omega⟩) fun r a b h => hL ⟨r, a, b, h⟩
    have hE' : Epochs σ (2 * 19) (fun i => t (i + 1)) fun i => t (i + 1 + 1) := fun i hi => hE (i + 1) (by omega)
    have hN' : ∀ k, t 1 ≤ k → k ≤ t (2 * 19 + 1) → ∀ o e f, ¬ Pair o (c k) e f := fun k a b => hN k (by omega) (by
      have : t (2 * 19 + 1) = t 39 := rfl
      omega)
    have h2 : 19 ≤ 2 * n + (departures c (t 1) (t (2 * 19 + 1))).card * (2 * n + 2) := fiveFirstPair_count hχ hr hn hE' hb hN'
    have h3 := fiveFirstPair_once hχ hr hn hb fun k a b => hN' k a b.le
    have h4 := Nat.mul_le_mul_right (2 * n + 2) h3
    omega
  obtain ⟨T, hT⟩ := exists_epochsBetween hr.ssync.2 39 s
  have hex : ∃ v, s ≤ v ∧ ∃ o e f, Pair o (c v) e f := by
    obtain ⟨v, h, -⟩ := key T hT
    exact ⟨v, h⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun k h h' o e f H => Nat.find_min hex h' ⟨h, o, e, f, H⟩, fun T hT => ?_⟩
  obtain ⟨v, h, h'⟩ := key T hT
  exact (Nat.find_min' hex h).trans h'

/-- **(2) Within 18 epochs, and no end goes inside before**, if the robots are not in one column and there is no heir. -/
theorem fiveFirstPair_fast (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 4) {s : ℕ} (hb : Broad (c s)) (hH : ¬ FiveFirstPairHeir m (c s)) :
    ∃ v, s ≤ v ∧ (∃ o e f, Pair o (c v) e f) ∧ departures c s v = ∅ ∧ ∀ T, EpochsBetween σ 18 s T → v ≤ T := by
  obtain ⟨v, h1, h2, h3, -⟩ := fiveFirstPair_comes hχ hr hn s
  refine ⟨v, h1, h2, fiveFirstPair_none hχ hr hn hb hH h3, fun T hT => ?_⟩
  by_contra hno
  obtain ⟨t, h4, h5, hE⟩ := epochs_of_between hT
  have hE : Epochs σ (2 * 9) t fun i => t (i + 1) := hE
  have h5 : t (2 * 9) ≤ T := h5
  have hN : ∀ k, t 0 ≤ k → k ≤ t (2 * 9) → ∀ o e f, ¬ Pair o (c k) e f := fun k a b => h3 k (by omega) (by omega)
  have h6 := fiveFirstPair_count hχ hr hn hE (by rw [h4]; exact hb) hN
  rw [fiveFirstPair_none hχ hr hn (by rw [h4]; exact hb) (by rw [h4]; exact hH) fun k a b => hN k a b.le, Finset.card_empty] at h6
  omega

end Runs

end

end MobilityMatters.Survey.Separation.Opaque.FiveFirstPair
