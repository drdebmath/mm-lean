module

public import MobilityMatters.Survey.Separation.Opaque.SixGoalInsideView
public import MobilityMatters.Survey.Separation.Opaque.SixGoalPair

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): six robots, the rounds in which the ends move

Hub task #7732 (continues #7726, `Opaque/SixGoalInsideView.lean`), on **our revised program** (`step5`, `Opaque/RevisedFive.lean`), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, p. 23;
the stages pp. 17-23; the ends that go further out or inside belong to Lemma 3, pp. 18-19).

**PARTIAL.  (1) is proved: what one round from a `Pair` does to the ends, when, where to, and when there is a `Pair` again.  (3) in ROUNDS is refuted: no constant, and no function of the number `m` of colours, bounds the rounds in which an
end moves before `Goal3`; and (2) no bounded number goes down in every such round.  (3) in EPOCHS stays OPEN: `FiveCircleFlagGoal χ 6 K` holds for some `K` iff the epochs with a move of an end before `Goal3` are bounded, and neither side is
proved or refuted.**  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses.  `Pair o p e f`: the ends `e` (side `o`, `1` right, `-1` left) and `f` are level, all
others are strictly lower.  "The disc" is the closed disc over the ends, "the circle" its border, `Cap` says that a place is in the disc.  `Departure`: an end goes in.  `W` = `fiveFarWidth` is the distance of the ends.  `Goal3`: all robots are on
one full semicircle (`Circle`), or there are two colours and it is the end phase.

## Status

| source | Lean name | status |
|---|---|---|
| an end moves in this round; in a `Pair` it is one of the two | `SixGoalEndsMoveRound`, `sixGoalEndsMove_who` | DEFINED, PROVED, hypothesis: `Pair` |
| **(1) one round from a `Pair`: rest, out, or in** | `sixGoalEndsMove_round` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, `Pair` in the round `r` |
| **(1) out, when: iff the end is active and sees a robot outside the disc** | `sixGoalEndsMove_outIff` | PROVED for every `n`, the same hypotheses |
| **(1) out, where to: on its level, the same two are a `Pair` at once, at least `4 W` apart** | `sixGoalEndsMove_outTo` | PROVED for every `n`, the same hypotheses, `e` goes out, `f` does not go in |
| **(1) in, when: only if all in sight is on the circle, a robot in sight is on the heir place, and somebody outside the disc is not in sight** (necessary, not sufficient) | `sixGoalEndsMove_inWhen` | PROVED for every `n`, the same hypotheses, `e` goes in, no `Circle` |
| **(1) in, where to: onto the circle over the old ends, on its own half, lower** | `sixGoalEndsMove_inTo` | PROVED for every `n`, hypotheses: `Run`, `Pair`, `e` goes in |
| (1) after a way in a `Pair` comes within `2 n + 2` epochs, 14 for six robots | part of `sixGoalEndsMove_round`, from `FiveDepartureCount.fiveDepartureCount_next` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, `Pair`, `Departure` |
| (1) if only one end goes in, there is no `Pair` just after the round | `FiveDepartures.fiveDepartures_nopair` (not in this file) | PROVED there |
| a place is in the disc iff `fiveAfterBothIn` is not negative | `sixGoalEndsMove_cap` | PROVED, hypothesis: `o` is `1` or `-1` |
| (2) the open pairs, at most two for each robot between the ends | `sixGoalEndsMoveOpen`, `sixGoalEndsMove_openMem`, `_openLe` | DEFINED, PROVED, no hypotheses |
| **(2) only a move of `z` opens a pair `(e, z)`** | `sixGoalEndsMove_openNext` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, `Pair (-1)`, no `Departure` in the round; `z` rests |
| **(2) their number goes down if an end goes out that sees a robot of an open pair with it** | `sixGoalEndsMove_openDrop` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, `Pair (-1)`, no `Departure` in the round, all robots between the ends rest, `e` moves and sees `z`, `(e, z)` is open |
| **(2) with no open pair both ends rest** | `sixGoalEndsMove_openNone` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, `Pair (-1)`, no open pair, no `Circle` |
| **(3) no bound on the rounds: for every `K` a run whose first `K` rounds all move an end, before `Goal3`** | `sixGoalEndsMove_many` | PROVED, six robots, hypotheses: `Chooser χ`, any `m` and any colouring with each colour on two robots |
| **(2) no bounded number goes down whenever an end moves** | `sixGoalEndsMove_noNumber` | PROVED, six robots, the same hypotheses, for a number that depends on the configuration |
| the places of this run, and one round of it | `sixGoalEndsMoveCfg`, `sixGoalEndsMove_cfgA`, `_cfgB`, `_cfgIn`, `_cfgPair`, `_cfgOut`, `_cfgInj`, `_step`, `sixGoalEndsMove_six` | DEFINED, PROVED, hypotheses: `0 < ε`, and for `_cfgPair`, `_cfgOut`, `_cfgInj`, `_step` also `1 ≤ X`, `4 ε X < 1`; none for `_cfgA`, `_cfgB`, `_six` |
| **in every 5681074258 epochs in a row `Goal3` or a move of an end** | `sixGoalEndsMove_busy` | PROVED, six robots, any start, hypotheses: `Chooser χ`, `Run`, these epochs |
| at most `M` epochs with a move of an end before `Goal3` | `SixGoalEndsMoveFew χ M` | DEFINED; OPEN for every `M` |
| `Goal3` within `(M + 1) * 5681074258` epochs | `sixGoalEndsMove_goal` | PROVED (CONDITIONAL: `SixGoalEndsMoveFew χ M`), other hypothesis: `Chooser χ` |
| the count behind it, for blocks of `L` epochs | `sixGoalEndsMove_blocks` | PROVED (CONDITIONAL: `SixGoalEndsMoveFew χ M`), other hypotheses: `0 < L`, every `L` epochs in a row have `Goal3` or a move of an end |
| `Goal3` within `K` epochs gives `SixGoalEndsMoveFew χ K` | `sixGoalEndsMove_few` | PROVED (CONDITIONAL: `FiveCircleFlagGoal χ 6 K`) |
| **the two bounds are the same question** | `sixGoalEndsMove_iff` | PROVED, hypothesis: `Chooser χ`; it decides neither side |
| (3) a bound on the epochs; `FiveCircleFlagGoal χ 6 K` | no name | OPEN for every `K` |

A row marked CONDITIONAL is an implication; its condition is proved nowhere.

## The argument

*One round.*  An end of a `Pair` is alone in its column and nobody is higher, so only the first branch of `endRule5` applies: it goes further out if `Wide5` holds for what it sees, else it goes inside if `Leaves3` holds, else it rests.  The other
end is always in sight.  In the other branch of `endRule5` an end climbs; this happens only without a `Pair`, so between a way in and the next `Pair`.

*The run without a bound.*  Ends `(0, 0)` and `(X, 0)`, four robots at depth `1` in the columns `ε`, `2 ε`, `3 ε`, `4 ε`; only the right end is active.  It sees one of the four outside the disc and goes out to at most `13 X`.  The four stay outside
as long as `4 ε X < 1`; with `ε = 1 / (5 * 13 ^ K)` this holds for `K` rounds.  The left end sleeps, so all this is less than one epoch.  The idea is that of `FiveOutside.fiveOutside_many` for five robots.  A number that goes down each time and
is at most `B` would allow at most `B` such rounds.  The distance `W` does go up each time, at least four times, but it is not bounded, and a way in ends this count.

*Open pairs.*  `(e, z)` is open if `z` is more than a third as deep below `e` as it is far from the column of `e` (not `FiveOutsideSettled`).  If no pair with `z` is open, `z` is in the disc.  An end that goes out goes so far that no pair with a robot
that it saw, and that rests, stays open.  In the run above the right end closes its pairs once and the pairs of the sleeping left end stay open, so the number does not go down in each round.

*Epochs.*  A `Pair` comes within 109 epochs from every start (`sixGoalPair_all`), and then `Goal3` or a move of an end within 5681074149 (`sixGoalInsideView_goalOrMove`).

## What is not covered

* A bound on the EPOCHS in which an end moves before `Goal3`, a constant or a function of `m`, or an admitted fair run in which the ends move for ever without `Goal3`.  Neither is proved, and no proof of either was tried in Lean.
* So also `FiveCircleFlagGoal χ 6 K`, for every `K`.
* How often a robot between the ends opens a pair again by its own move; how often an end goes in; what the open pairs are after a way in.
* A condition that is necessary and sufficient for a way in; ways in after the full semicircle.
* How many rounds with a way in one epoch can have; the run above has ways out only.
* For `sixGoalEndsMove_noNumber`: numbers that depend on the past of the run, on the schedule or on the epochs.
* That the constants 14, 4 and 5681074258 are best possible.
* The algorithm as printed.

Everything marked PROVED is a proof in Lean; no computation is used and no search was made for this task.
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMove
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
open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (Base Loo seg_in)
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveFresh (mid5_sees)
open MobilityMatters.Survey.Separation.Opaque.FiveWaiting (loose5_iff hider5_moves waiting_step5)
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (horiz_all go_deep act_deep)
open MobilityMatters.Survey.Separation.Opaque.FiveLifts hiding horiz_all
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveEndlessRun
open MobilityMatters.Survey.Separation.Opaque.FiveFourWhole
open MobilityMatters.Survey.Separation.Opaque.FiveFourAfter
open MobilityMatters.Survey.Separation.Opaque.FiveSingleBlind
open MobilityMatters.Survey.Separation.Opaque.FiveFirstPair
open MobilityMatters.Survey.Separation.Opaque.FiveCircleFlag
open MobilityMatters.Survey.Separation.Opaque.FiveGoal
open MobilityMatters.Survey.Separation.Opaque.FiveQuiet
open MobilityMatters.Survey.Separation.Opaque.FiveEndMoves
open MobilityMatters.Survey.Separation.Opaque.FiveSettledRun
open MobilityMatters.Survey.Separation.Opaque.FiveOutside
open MobilityMatters.Survey.Separation.Opaque.FiveHidden
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FiveBills
open MobilityMatters.Survey.Separation.Opaque.FiveFar
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveAfterBoth
open MobilityMatters.Survey.Separation.Opaque.FiveDepartures
open MobilityMatters.Survey.Separation.Opaque.FiveDepartureCount
open MobilityMatters.Survey.Separation.Opaque.FiveSettled
open MobilityMatters.Survey.Separation.Opaque.FiveDepartureBound
open MobilityMatters.Survey.Separation.Opaque.SixGoalCircle
open MobilityMatters.Survey.Separation.Opaque.SixGoalUnseen
open MobilityMatters.Survey.Separation.Opaque.SixGoalInside
open MobilityMatters.Survey.Separation.Opaque.SixGoalSecond
open MobilityMatters.Survey.Separation.Opaque.SixGoalReturns
open MobilityMatters.Survey.Separation.Opaque.SixGoalComeBack
open MobilityMatters.Survey.Separation.Opaque.SixGoalDives
open MobilityMatters.Survey.Separation.Opaque.SixGoalAfterDive
open MobilityMatters.Survey.Separation.Opaque.SixGoalAnyStart
open MobilityMatters.Survey.Separation.Opaque.SixGoalEveryStart
open MobilityMatters.Survey.Separation.Opaque.SixGoalInsideMoves
open MobilityMatters.Survey.Separation.Opaque.SixGoalInsideOne
open MobilityMatters.Survey.Separation.Opaque.SixGoalInsideView
open MobilityMatters.Survey.Separation.Opaque.SixGoalPair (sixGoalPair_all)
open MobilityMatters.Survey.Separation.Opaque.FiveFlagFive (fiveFlagFive_step)

noncomputable section

open Classical

/-! ## (1) One round from a `Pair` -/

section One

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {o : ℝ} {a b e f j z : Fin n} {r : ℕ}

/-- **An end moves in this round**: the outermost robot of some side is at another place after it.  Not only for a `Pair`. -/
def SixGoalEndsMoveRound (p q : Config n) : Prop := ∃ o e, (o = 1 ∨ o = -1) ∧ Outer o p e ∧ q e ≠ p e

/-- In a `Pair` the ends are the two robots of the pair. -/
theorem sixGoalEndsMove_who (H : Pair o p e f) : SixGoalEndsMoveRound p q ↔ q e ≠ p e ∨ q f ≠ p f := by
  constructor
  · rintro ⟨o', x, ho', hx, h⟩
    have h3 : o' = o ∨ o' = -o := by rcases H.ho with rfl | rfl <;> rcases ho' with rfl | rfl <;> norm_num
    rcases h3 with rfl | rfl
    · rw [outer_unique hx H.he] at h; exact Or.inl h
    · rw [outer_unique hx H.hf] at h; exact Or.inr h
  · rintro (h | h)
    · exact ⟨o, e, H.ho, H.he, h⟩
    · exact ⟨-o, f, H.ho.symm.imp (fun h => by rw [h, neg_neg]) fun h => by rw [h], H.hf, h⟩

/-- `fiveAfterBothIn` is not negative iff the place is in the disc. -/
theorem sixGoalEndsMove_cap (ho : o = 1 ∨ o = -1) (x : P) : 0 ≤ fiveAfterBothIn o p e f x ↔ Cap (p e) (p f) x := by
  unfold fiveAfterBothIn Cap
  rcases ho with rfl | rfl <;> constructor <;> intro h <;> linarith

/-- **Out, and when.**  The end `e` of a `Pair` goes further out iff it is active and sees a robot outside the disc, for every number of robots and every choice. -/
theorem sixGoalEndsMove_outIff (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) :
    o * c r e 0 < o * c (r + 1) e 0 ↔ e ∈ σ r ∧ ∃ j, j ≠ e ∧ j ≠ f ∧ SeesOpaque (c r) e j ∧ ¬ Cap (c r e) (c r f) (c r j) := by
  obtain ⟨s, hs, es⟩ := hr.step r
  constructor
  · intro h
    refine ⟨by_contra fun k => ?_, ?_⟩
    · rw [run_rounds_idle hr r e k] at h; exact lt_irrefl _ h
    · rw [es] at h; exact fiveHidden_outSeen (hr.inj r) H hs h
  · rintro ⟨hσ, j, je, jf, sj, out⟩
    rcases lt_trichotomy (o * c r e 0) (o * c (r + 1) e 0) with h | h | h
    · exact h
    · rcases fiveBills_end hχ hr H h.le with h1 | ⟨-, h1, -⟩
      · rw [es] at h1
        exact absurd ((pair_round (hr.inj r) H hs hσ).1 h1 j je jf sj) out
      · linarith [fiveFarWidth_pos H]
    · rw [es] at h
      exact absurd ((sixGoalEndsMove_cap H.ho _).1 (fiveAfterBoth_sight hχ (hr.inj r) H hs h j je sj).ge) out

/-- **Out, and where to.**  If an end `e` of a `Pair` goes out and the other end does not go in, then after this round the same two robots are a `Pair` on the same level, at least four times as far apart. -/
theorem sixGoalEndsMove_outTo (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (h : o * c r e 0 < o * c (r + 1) e 0) (hf : o * c (r + 1) f 0 ≤ o * c r f 0) :
    Pair o (c (r + 1)) e f ∧ c (r + 1) e 1 = c r e 1 ∧ 4 * fiveFarWidth o (c r) e f ≤ fiveFarWidth o (c (r + 1)) e f := by
  obtain ⟨P, l⟩ := fiveInside_pair hχ hr H h.le hf
  refine ⟨P, l, ?_⟩
  rcases fiveBills_end hχ hr H h.le with h1 | ⟨-, h1, -⟩
  · rw [h1] at h; exact absurd h (lt_irrefl _)
  · unfold fiveFarWidth at h1 ⊢; linarith

/-- **In, and when.**  If the end `e` of a `Pair` goes in before the full semicircle, then all that it sees is on the circle over the ends, one robot in its sight is on its heir place, and somebody is outside the disc
and not in its sight. -/
theorem sixGoalEndsMove_inWhen (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (h : o * c (r + 1) e 0 < o * c r e 0) (nC : ¬ Circle (c r)) :
    e ∈ σ r ∧ (∀ j, j ≠ e → SeesOpaque (c r) e j → fiveAfterBothIn o (c r) e f (c r j) = 0) ∧ (∃ j, j ≠ e ∧ j ≠ f ∧ SeesOpaque (c r) e j ∧ FivePairRoundsHeir m o (c r) e f j) ∧
      ∃ z, z ≠ e ∧ z ≠ f ∧ ¬ SeesOpaque (c r) e z ∧ ¬ Cap (c r e) (c r f) (c r z) := by
  obtain ⟨s, hs, es⟩ := hr.step r
  have hσ : e ∈ σ r := by_contra fun k => by rw [run_rounds_idle hr r e k] at h; exact lt_irrefl _ h
  rw [es] at h
  have S := fiveAfterBoth_sight hχ (hr.inj r) H hs h
  obtain ⟨j, j1, j2, j3, j4, -⟩ := fivePairRounds_heirs (hr.inj r) H hs h
  obtain ⟨w, z, K⟩ := fiveDepartureCount_hidden hχ (hr.inj r) H hs h nC
  refine ⟨hσ, S, ⟨j, j1, j2, j3, j4⟩, z, K.ze, K.zf, fun k => ?_, fun k => ?_⟩
  · have := K.out; rw [S z K.ze k] at this; exact lt_irrefl _ this
  · exact absurd K.out (not_lt.2 ((sixGoalEndsMove_cap H.ho _).2 k))

/-- **In, and where to.**  An end of a `Pair` that goes in lands on the circle over the old ends, on its own half and strictly lower than before. -/
theorem sixGoalEndsMove_inTo (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (h : o * c (r + 1) e 0 < o * c r e 0) :
    (o * c r e 0 + o * c r f 0) / 2 < o * c (r + 1) e 0 ∧ c (r + 1) e 1 < c r e 1 ∧ fiveAfterBothIn o (c r) e f (c (r + 1) e) = 0 := by
  obtain ⟨s, hs, es⟩ := hr.step r
  rw [es] at h ⊢
  obtain ⟨h1, h2, h3⟩ := fiveInside_lands (hr.inj r) H hs h
  exact ⟨h1, h2, by unfold fiveAfterBothIn; rw [h3]; ring⟩

/-- **(1) One round from a `Pair`**, for every number of robots and every choice.  The ends rest and the `Pair` stays; or no end goes in, some end goes out, and the same two robots are a `Pair` at once, on the same level
and at least four times as far apart; or an end goes in, and a `Pair` comes within `2 n + 2` epochs, with no end going in before it. -/
theorem sixGoalEndsMove_round (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) :
    (¬ SixGoalEndsMoveRound (c r) (c (r + 1)) ∧ Pair o (c (r + 1)) e f) ∨
      ((o * c r e 0 < o * c (r + 1) e 0 ∨ o * c (r + 1) f 0 < o * c r f 0) ∧ ¬ Departure (c r) (c (r + 1)) ∧ Pair o (c (r + 1)) e f ∧ c (r + 1) e 1 = c r e 1 ∧
        4 * fiveFarWidth o (c r) e f ≤ fiveFarWidth o (c (r + 1)) e f) ∨
      (Departure (c r) (c (r + 1)) ∧ ∃ v a b, r + 1 ≤ v ∧ Pair (-1) (c v) a b ∧ (∀ k, r + 1 ≤ k → k < v → ¬ Departure (c k) (c (k + 1))) ∧
        ∀ T, EpochsBetween σ (2 * n + 2) (r + 1) T → v ≤ T) := by
  by_cases D : Departure (c r) (c (r + 1))
  · exact Or.inr (Or.inr ⟨D, fiveDepartureCount_next hχ hr H D⟩)
  have he : o * c r e 0 ≤ o * c (r + 1) e 0 := not_lt.1 fun h => D ⟨o, e, H.ho, H.he, h⟩
  have hf : o * c (r + 1) f 0 ≤ o * c r f 0 := not_lt.1 fun h =>
    D ⟨-o, f, H.ho.symm.imp (fun h => by rw [h, neg_neg]) fun h => by rw [h], H.hf, by linarith⟩
  obtain ⟨P, l⟩ := fiveInside_pair hχ hr H he hf
  rcases fiveBills_end hχ hr H he with h1 | ⟨-, h1, -⟩ <;> rcases fiveBills_end hχ hr (Pair.swap H) (by linarith) with h2 | ⟨-, h2, -⟩
  · exact Or.inl ⟨fun h => by rcases (sixGoalEndsMove_who H).1 h with h | h <;> contradiction, P⟩
  all_goals
    have w := fiveFarWidth_pos H
    refine Or.inr (Or.inl ⟨?_, D, P, l, ?_⟩)
  · right; unfold fiveFarWidth at h2 w; linarith
  · unfold fiveFarWidth at h2 ⊢; rw [h1]; linarith
  · left; linarith
  · unfold fiveFarWidth at h1 ⊢; rw [h2]; linarith
  · left; linarith
  · unfold fiveFarWidth at h1 h2 w ⊢; linarith

end One

/-! ## (2) The open pairs -/

section Open

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {a b e j z : Fin n} {r : ℕ}

/-- **The open pairs**: an end `x.1` and a robot `x.2` between the ends that is more than a third as deep below it as it is far from its column. -/
def sixGoalEndsMoveOpen (p : Config n) (a b : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun x => (x.1 = a ∨ x.1 = b) ∧ x.2 ∈ fiveQuietInner a b ∧ ¬ FiveOutsideSettled p x.1 x.2

theorem sixGoalEndsMove_openMem {x : Fin n × Fin n} : x ∈ sixGoalEndsMoveOpen p a b ↔ (x.1 = a ∨ x.1 = b) ∧ x.2 ∈ fiveQuietInner a b ∧ ¬ FiveOutsideSettled p x.1 x.2 := by
  simp [sixGoalEndsMoveOpen]

/-- Two for each robot between the ends, so at most eight for six robots. -/
theorem sixGoalEndsMove_openLe : (sixGoalEndsMoveOpen p a b).card ≤ 2 * (fiveQuietInner a b).card := by
  calc _ ≤ (({a, b} : Finset (Fin n)) ×ˢ fiveQuietInner a b).card := Finset.card_le_card fun x hx => by
        obtain ⟨h1, h2, -⟩ := sixGoalEndsMove_openMem.1 hx
        exact Finset.mem_product.2 ⟨by simpa using h1, h2⟩
    _ = ({a, b} : Finset (Fin n)).card * (fiveQuietInner a b).card := Finset.card_product _ _
    _ ≤ _ := Nat.mul_le_mul_right _ Finset.card_le_two

/-- **Only a move of `z` opens a pair `(e, z)`**, as long as no end goes in. -/
theorem sixGoalEndsMove_openNext (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c r) a b) (D : ¬ Departure (c r) (c (r + 1))) {x : Fin n × Fin n}
    (hx : x ∈ sixGoalEndsMoveOpen (c (r + 1)) a b) (hz : c (r + 1) x.2 = c r x.2) : x ∈ sixGoalEndsMoveOpen (c r) a b := by
  obtain ⟨h1, h2, h3⟩ := sixGoalEndsMove_openMem.1 hx
  refine sixGoalEndsMove_openMem.2 ⟨h1, h2, fun K => h3 ?_⟩
  have ha : c (r + 1) a 0 ≤ c r a 0 := not_lt.1 fun h => D ⟨-1, a, Or.inr rfl, H.he, by linarith⟩
  have hb : c r b 0 ≤ c (r + 1) b 0 := not_lt.1 fun h => D ⟨1, b, Or.inl rfl, (fiveSettledRun_right H).he, by linarith⟩
  obtain ⟨P, l⟩ := fiveInside_pair hχ hr H (by linarith) (by linarith)
  have l' : c (r + 1) b 1 = c r b 1 := by rw [P.lev, l, H.lev]
  obtain ⟨z0, z1⟩ := fiveQuiet_strict H h2
  unfold FiveOutsideSettled at K ⊢
  rw [hz]
  rcases h1 with h1 | h1 <;> rw [h1] at K ⊢
  · rw [abs_of_neg (by linarith)] at K ⊢; rw [l]; linarith
  · rw [abs_of_pos (by linarith)] at K ⊢; rw [l']; linarith

/-- **The number of open pairs goes down** in a round in which no end goes in, the robots between the ends rest, and an end goes out that sees a robot with which it is an open pair. -/
theorem sixGoalEndsMove_openDrop (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c r) a b) (D : ¬ Departure (c r) (c (r + 1))) (rest : ∀ j ∈ fiveQuietInner a b, c (r + 1) j = c r j)
    (he : c (r + 1) e ≠ c r e) (hz : (e, z) ∈ sixGoalEndsMoveOpen (c r) a b) (sz : SeesOpaque (c r) e z) : (sixGoalEndsMoveOpen (c (r + 1)) a b).card < (sixGoalEndsMoveOpen (c r) a b).card := by
  refine Finset.card_lt_card ⟨fun x hx => sixGoalEndsMove_openNext hχ hr H D hx (rest _ (sixGoalEndsMove_openMem.1 hx).2.1), fun K => ?_⟩
  obtain ⟨h1, h2, -⟩ := sixGoalEndsMove_openMem.1 hz
  refine (sixGoalEndsMove_openMem.1 (K hz)).2.2 ?_
  obtain ⟨za, zb⟩ := fiveQuiet_inner.1 h2
  have H1 := fiveSettledRun_right H
  have h1 : e = a ∨ e = b := h1
  rcases h1 with rfl | rfl
  · have i : -1 * c r e 0 ≤ -1 * c (r + 1) e 0 := not_lt.1 fun h => D ⟨-1, e, Or.inr rfl, H.he, h⟩
    rcases fiveBills_end hχ hr H i with h | ⟨h, h', -⟩
    · exact absurd h he
    · exact fiveOutside_seen hr H (by linarith [fiveFarWidth_pos H]) za zb sz (rest z h2) h
  · have i : 1 * c r e 0 ≤ 1 * c (r + 1) e 0 := not_lt.1 fun h => D ⟨1, e, Or.inl rfl, H1.he, h⟩
    rcases fiveBills_end hχ hr H1 i with h | ⟨h, h', -⟩
    · exact absurd h he
    · exact fiveOutside_seen hr H1 (by linarith [fiveFarWidth_pos H1]) zb za sz (rest z h2) h

/-- **With no open pair the ends rest** until the full semicircle: everybody is in the disc. -/
theorem sixGoalEndsMove_openNone (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair (-1) (c r) a b) (h0 : sixGoalEndsMoveOpen (c r) a b = ∅) (nC : ¬ Circle (c r)) :
    ¬ SixGoalEndsMoveRound (c r) (c (r + 1)) := by
  have S : ∀ e z, (e = a ∨ e = b) → z ∈ fiveQuietInner a b → FiveOutsideSettled (c r) e z := fun e z h1 h2 => by
    by_contra h
    have : (e, z) ∈ sixGoalEndsMoveOpen (c r) a b := sixGoalEndsMove_openMem.2 ⟨h1, h2, h⟩
    rw [h0] at this; exact absurd this (Finset.notMem_empty _)
  have dc : ∀ j, j ≠ a → j ≠ b → Cap (c r a) (c r b) (c r j) := fun j ja jb => by
    have hj := fiveQuiet_inner.2 ⟨ja, jb⟩
    exact (inDisc_iff (fiveQuiet_lt H)).1 (fiveOutside_both H hj (S a j (Or.inl rfl) hj) (S b j (Or.inr rfl) hj))
  rcases sixGoalEndsMove_round hχ hr H with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact h.1
  · rcases h with h | h
    · obtain ⟨-, j, ja, jb, -, out⟩ := (sixGoalEndsMove_outIff hχ hr H).1 h
      exact absurd (dc j ja jb) out
    · obtain ⟨-, j, jb, ja, -, out⟩ := (sixGoalEndsMove_outIff hχ hr (Pair.swap H)).1 (by linarith)
      refine absurd ?_ out
      have := dc j ja jb
      unfold Cap at this ⊢
      rw [H.lev]; linarith
  · exact absurd h (fiveDepartureCount_disc hχ hr H (fun j ja jb => (sixGoalEndsMove_cap H.ho _).2 (dc j ja jb)) nC)

end Open

/-! ## (3) No bound on the rounds -/

section Many

variable {ε X : ℝ} {χ : Choice} {m : ℕ}

/-- Level ends at `0` and `X`, and four robots at depth `1` close to the column of the left end. -/
def sixGoalEndsMoveCfg (ε X : ℝ) : Config 6 := ![!₂[0, 0], !₂[X, 0], !₂[ε, -1], !₂[2 * ε, -1], !₂[3 * ε, -1], !₂[4 * ε, -1]]

theorem sixGoalEndsMove_six (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by fin_cases i <;> simp

theorem sixGoalEndsMove_cfgA (ε X : ℝ) : sixGoalEndsMoveCfg ε X 0 0 = 0 ∧ sixGoalEndsMoveCfg ε X 0 1 = 0 := by simp [sixGoalEndsMoveCfg]

theorem sixGoalEndsMove_cfgB (ε X : ℝ) : sixGoalEndsMoveCfg ε X 1 0 = X ∧ sixGoalEndsMoveCfg ε X 1 1 = 0 := by simp [sixGoalEndsMoveCfg]

theorem sixGoalEndsMove_cfgIn (h : 0 < ε) {j : Fin 6} (hj : j ∈ fiveQuietInner (0 : Fin 6) 1) :
    ε ≤ sixGoalEndsMoveCfg ε X j 0 ∧ sixGoalEndsMoveCfg ε X j 0 ≤ 4 * ε ∧ sixGoalEndsMoveCfg ε X j 1 = -1 := by
  obtain ⟨j0, j1⟩ := fiveQuiet_inner.1 hj
  rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl j0
  · exact absurd rfl j1
  all_goals simp [sixGoalEndsMoveCfg]; try constructor
  all_goals linarith

theorem sixGoalEndsMove_cfgPair (h : 0 < ε) (hX : 1 ≤ X) (hs : 4 * ε * X < 1) : Pair (-1) (sixGoalEndsMoveCfg ε X) 0 1 := by
  obtain ⟨a0, a1⟩ := sixGoalEndsMove_cfgA ε X
  obtain ⟨b0, b1⟩ := sixGoalEndsMove_cfgB ε X
  have h3 : 4 * ε < 1 := by nlinarith
  refine fiveSettledRun_pair (by rw [a0, b0]; linarith) (by rw [a1, b1]) fun j hj => ?_
  obtain ⟨j0, j1, j2⟩ := sixGoalEndsMove_cfgIn (X := X) h hj
  rw [a0, a1, b0, j2]; exact ⟨by linarith, by linarith, by norm_num⟩

theorem sixGoalEndsMove_cfgOut (h : 0 < ε) (hX : 1 ≤ X) (hs : 4 * ε * X < 1) {j : Fin 6} (hj : j ∈ fiveQuietInner (0 : Fin 6) 1) :
    ¬ InDisc (sixGoalEndsMoveCfg ε X 0) (sixGoalEndsMoveCfg ε X 1) (sixGoalEndsMoveCfg ε X j) := by
  intro hD
  have hD := (inDisc_iff (fiveQuiet_lt (sixGoalEndsMove_cfgPair h hX hs))).1 hD
  obtain ⟨a0, a1⟩ := sixGoalEndsMove_cfgA ε X
  obtain ⟨b0, -⟩ := sixGoalEndsMove_cfgB ε X
  obtain ⟨j0, j1, j2⟩ := sixGoalEndsMove_cfgIn (X := X) h hj
  rw [a0, a1, b0, j2] at hD
  nlinarith

theorem sixGoalEndsMove_cfgInj (h : 0 < ε) (hX : 1 ≤ X) (hs : 4 * ε * X < 1) : Function.Injective (sixGoalEndsMoveCfg ε X) := by
  have h3 : 4 * ε < 1 := by nlinarith
  intro i j hij
  have e0 := congrArg (fun y : P => y 0) hij
  have e1 := congrArg (fun y : P => y 1) hij
  rcases sixGoalEndsMove_six i with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases sixGoalEndsMove_six j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso; simp [sixGoalEndsMoveCfg] at e0 e1; done)
    | (exfalso; simp [sixGoalEndsMoveCfg] at e0 e1; linarith)

/-- **One round in which only the right end is active**: it goes further out, to at most `13 X`, and nobody else moves. -/
theorem sixGoalEndsMove_step {m : ℕ} (col : Fin 6 → Fin m) (h : 0 < ε) (hX : 1 ≤ X) (hs : 4 * ε * X < 1) :
    ∃ X', step5 χ 6 m col {1} (fun _ => 1) (sixGoalEndsMoveCfg ε X) = sixGoalEndsMoveCfg ε X' ∧ X < X' ∧ X' ≤ 13 * X := by
  have H := sixGoalEndsMove_cfgPair h hX hs
  have H1 := fiveSettledRun_right H
  have hp := sixGoalEndsMove_cfgInj h hX hs
  obtain ⟨a0, a1⟩ := sixGoalEndsMove_cfgA ε X
  obtain ⟨b0, b1⟩ := sixGoalEndsMove_cfgB ε X
  have h3 : 4 * ε < 1 := by nlinarith
  have hIn := fun {j} hj => sixGoalEndsMove_cfgIn (X := X) h (j := j) hj
  have hOut := fun {j} hj => sixGoalEndsMove_cfgOut h hX hs (j := j) hj
  have stay : ∀ i : Fin 6, i ≠ 1 → step5 χ 6 m col {1} (fun _ => 1) (sixGoalEndsMoveCfg ε X) i = sixGoalEndsMoveCfg ε X i := fun i hi => ite_eq_right (by simpa using hi)
  have go := fiveFlagFive_step (χ := χ) (col := col) (p := sixGoalEndsMoveCfg ε X) (i := 1) (τ := {1}) rfl
  have other : ∀ (Y : ℝ) (i : Fin 6), i ≠ 1 → sixGoalEndsMoveCfg ε X i = sixGoalEndsMoveCfg ε Y i := fun Y i hi => by
    rcases sixGoalEndsMove_six i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | rfl
  -- the right end sees a robot below
  obtain ⟨l, hl, sl⟩ : ∃ l ∈ fiveQuietInner (0 : Fin 6) 1, SeesOpaque (sixGoalEndsMoveCfg ε X) 1 l := by
    have h2 : (2 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 ⟨by decide, by decide⟩
    by_cases s2 : SeesOpaque (sixGoalEndsMoveCfg ε X) 1 2
    · exact ⟨2, h2, s2⟩
    · obtain ⟨l, hl, -, -, -, s⟩ := fiveQuiet_hider hp H (Or.inr (fiveQuiet_low H h2)) s2
      exact ⟨l, hl, s⟩
  generalize hp' : sixGoalEndsMoveCfg ε X = p at *
  generalize hS : (globalView col p 1).image Prod.fst = S at *
  have memA : p 0 ∈ S := by rw [← hS]; exact mem_vis.2 ⟨0, by decide, H1.sees, rfl⟩
  have memL : p l ∈ S := by rw [← hS]; exact mem_vis.2 ⟨l, (fiveQuiet_inner.1 hl).2, sl, rfl⟩
  have cases' : ∀ y ∈ S, y = p 0 ∨ ∃ j ∈ fiveQuietInner (0 : Fin 6) 1, y = p j := fun y hy => by
    rw [← hS] at hy
    obtain ⟨j, j1, -, rfl⟩ := mem_vis.1 hy
    by_cases j0 : j = 0
    · exact Or.inl (by rw [j0])
    · exact Or.inr ⟨j, fiveQuiet_inner.2 ⟨j0, j1⟩, rfl⟩
  have bd : ∀ y ∈ S, 0 ≤ y 0 ∧ y 0 < X ∧ -1 ≤ y 1 ∧ y 1 ≤ 0 := fun y hy => by
    rcases cases' y hy with rfl | ⟨j, hj, rfl⟩
    · rw [a0, a1]; exact ⟨le_rfl, by linarith, by norm_num, le_rfl⟩
    · obtain ⟨j0, j1, j2⟩ := hIn hj
      rw [j2]; exact ⟨by linarith, by linarith, le_rfl, by norm_num⟩
  have right : RightTerm (p 1) S := fun y hy => Or.inl (by rw [b0]; exact (bd y hy).2.1)
  have nleft : ¬ LeftTerm (p 1) S := fun h' => by
    rcases h' _ memA with h' | ⟨h', -⟩ <;> rw [a0, b0] at h' <;> linarith
  have lend : leftEnd S = p 0 := by
    obtain ⟨l1, l2⟩ := left_mem (S := S) ⟨_, memA⟩
    rcases cases' _ l1 with h' | ⟨j, hj, h'⟩
    · exact h'
    · have := l2 _ memA
      rw [h', a0] at this
      linarith [(hIn hj).1]
  have wide : Wide5 (leftEnd S) (p 1) S := by
    rw [lend]
    exact ⟨by rw [a1, b1], p l, memL, by rw [(hIn hl).2.2, a1]; norm_num, hOut hl⟩
  have val : rule5By χ (p 1) (globalView col p 1) = farR (insert (p 1) S) := by
    unfold rule5By
    rw [hS, ite_eq_left (Or.inr right)]
    unfold endRule5
    rw [ite_eq_left ⟨fun y hy => by rw [b0]; exact (bd y hy).2.1.ne, fun y hy => by rw [b1]; exact (bd y hy).2.2.2⟩, ite_eq_right nleft, ite_eq_left wide]
  -- the numbers
  have mB : p 1 ∈ insert (p 1) S := Finset.mem_insert_self _ _
  have bd' : ∀ y ∈ insert (p 1) S, 0 ≤ y 0 ∧ y 0 ≤ X ∧ -1 ≤ y 1 ∧ y 1 ≤ 0 := fun y hy => by
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [b0, b1]; exact ⟨by linarith, le_rfl, by norm_num, le_rfl⟩
    · obtain ⟨y0, y1, y2, y3⟩ := bd y hy; exact ⟨y0, y1.le, y2, y3⟩
  have e1 : highOf (insert (p 1) S) (fun y : P => y 0) = X := (FiveFresh.highOf_eq mB fun y hy => by rw [b0]; exact (bd' y hy).2.1).trans b0
  have e2 : highOf (insert (p 1) S) (fun y : P => y 1) = 0 := (FiveFresh.highOf_eq mB fun y hy => by rw [b1]; exact (bd' y hy).2.2.2).trans b1
  have e3 : lowOf (insert (p 1) S) (fun y : P => y 0) = 0 := FiveMirror.low_eq (fun y hy => (bd' y hy).1) ⟨_, Finset.mem_insert_of_mem memA, a0⟩
  have e4 : lowOf (insert (p 1) S) (fun y : P => y 1) = -1 := FiveMirror.low_eq (fun y hy => (bd' y hy).2.2.1) ⟨_, Finset.mem_insert_of_mem memL, (hIn hl).2.2⟩
  have es : span (insert (p 1) S) = X + 1 := by unfold span; rw [e1, e2, e3, e4]; ring
  have k1 : (1 : ℝ) ≤ (insert (p 1) S).card := by exact_mod_cast Finset.card_pos.2 ⟨_, mB⟩
  have k2 : ((insert (p 1) S).card : ℝ) ≤ 6 := by
    have : (insert (p 1) S).card ≤ 6 := by
      calc _ ≤ (Finset.univ.image p).card := Finset.card_le_card fun y hy => by
            rcases Finset.mem_insert.1 hy with rfl | hy
            · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            · rcases cases' y hy with rfl | ⟨j, -, rfl⟩ <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        _ ≤ (Finset.univ : Finset (Fin 6)).card := Finset.card_image_le
        _ = 6 := by simp
    exact_mod_cast this
  refine ⟨X + (insert (p 1) S).card * (X + 1), funext fun i => ?_, by nlinarith, by nlinarith⟩
  by_cases hi : i = 1
  · rw [hi, go, val]
    unfold farR
    rw [e1, e2, es]; rfl
  · rw [stay i hi]; exact other _ i hi


/-- **(3) No constant bounds the rounds in which an end moves before `Goal3`, not even within the first epoch**, and no function of the number `m` of colours does: for every `m`, every colouring of six robots that has each
colour on two robots, every choice and every `K` there is a fair run of six robots from level ends above all others.  In each of its first `K` rounds an end goes further out and no end goes in; up to the round `K` the same pair stays and
`Goal3` does not hold.  The left end is not active in these rounds, so they are less than one epoch: a bound on EPOCHS is not refuted. -/
theorem sixGoalEndsMove_many (hχ : Chooser χ) (col : Fin 6 → Fin m) (tw : Twice col) (K : ℕ) : ∃ (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6), Run (step5 χ) col σ c ∧
    (∀ r, r < K → SixGoalEndsMoveRound (c r) (c (r + 1)) ∧ WideRound (c r) (c (r + 1)) ∧ ¬ Departure (c r) (c (r + 1))) ∧
    (∀ r, r ≤ K → Pair (-1) (c r) 0 1 ∧ ¬ Goal3 6 m col (c r)) ∧ ∀ u, u ≤ K → ¬ RoundEpoch σ 0 u := by
  let σ : RoundSchedule (Fin 6) := fun t => if t < K then {1} else Set.univ
  have hσ : IsSSync σ := by
    refine ⟨fun t => ?_, fun a t => ⟨t + K, by omega, ?_⟩⟩
    · show (if t < K then ({1} : Set (Fin 6)) else Set.univ).Nonempty
      split_ifs
      · exact ⟨1, rfl⟩
      · exact ⟨1, trivial⟩
    · show a ∈ (if t + K < K then ({1} : Set (Fin 6)) else Set.univ)
      rw [ite_eq_right (by omega)]; trivial
  let ε : ℝ := 1 / (5 * 13 ^ K)
  have pK : (0 : ℝ) < 13 ^ K := by positivity
  have h0 : 0 < ε := by positivity
  have hsm : ∀ {r : ℕ} {X : ℝ}, r ≤ K → X ≤ 13 ^ r → 4 * ε * X < 1 := fun {r X} h h' => by
    have h1 : X ≤ 13 ^ K := h'.trans (pow_le_pow_right₀ (by norm_num) h)
    have h2 : ε * 13 ^ K = 1 / 5 := by show 1 / (5 * 13 ^ K) * 13 ^ K = (1 : ℝ) / 5; field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 h0.le]
  have hr := fiveNextPair_isRun (col := col) hχ tw hσ (s := fun _ _ => 1) (fun _ _ => Or.inl rfl)
    (sixGoalEndsMove_cfgInj (X := 1) h0 le_rfl (hsm (Nat.zero_le K) (by norm_num)))
  have st : ∀ r, fiveNextPairRun χ col σ (fun _ _ => 1) (sixGoalEndsMoveCfg ε 1) (r + 1) =
    step5 χ 6 m col (σ r) (fun _ => 1) (fiveNextPairRun χ col σ (fun _ _ => 1) (sixGoalEndsMoveCfg ε 1) r) := fun _ => rfl
  have s0 : fiveNextPairRun χ col σ (fun _ _ => 1) (sixGoalEndsMoveCfg ε 1) 0 = sixGoalEndsMoveCfg ε 1 := rfl
  generalize fiveNextPairRun χ col σ (fun _ _ => 1) (sixGoalEndsMoveCfg ε 1) = c at hr st s0
  have key : ∀ r, r ≤ K → ∃ X, c r = sixGoalEndsMoveCfg ε X ∧ 1 ≤ X ∧ X ≤ 13 ^ r := fun r => by
    induction r with
    | zero => exact fun _ => ⟨1, s0, le_rfl, by norm_num⟩
    | succ r ih =>
      intro h
      obtain ⟨X, e, x1, x2⟩ := ih (by omega)
      obtain ⟨X', e', x3, x4⟩ := sixGoalEndsMove_step (χ := χ) col h0 x1 (hsm (by omega) x2)
      refine ⟨X', ?_, by linarith, by rw [pow_succ]; linarith⟩
      rw [st, show σ r = {1} from ite_eq_left (by omega), e, e']
  refine ⟨σ, c, hr, fun r h => ?_, fun r h => ?_, fun u h hE => ?_⟩
  · obtain ⟨X, e, x1, x2⟩ := key r h.le
    have sm := hsm h.le x2
    obtain ⟨X', e', x3, -⟩ := sixGoalEndsMove_step (χ := χ) col h0 x1 sm
    have e2 : c (r + 1) = sixGoalEndsMoveCfg ε X' := by rw [st, show σ r = {1} from ite_eq_left h, e, e']
    have H := sixGoalEndsMove_cfgPair h0 x1 sm
    have H1 := fiveSettledRun_right H
    rw [e, e2]
    have b0 := (sixGoalEndsMove_cfgB ε X).1
    have b1 := (sixGoalEndsMove_cfgB ε X').1
    refine ⟨⟨1, 1, Or.inl rfl, H1.he, fun h => ?_⟩, ⟨1, 1, Or.inl rfl, H1.he, (fiveSettledRun_noOver H).2, by rw [b0, b1]; linarith⟩, fun D => ?_⟩
    · rw [h, b0] at b1; linarith
    · rcases fiveFourWhole_who H D with h | h
      · rw [(sixGoalEndsMove_cfgA _ _).1, (sixGoalEndsMove_cfgA _ _).1] at h; exact lt_irrefl _ h
      · rw [b0, b1] at h; linarith
  · obtain ⟨X, e, x1, x2⟩ := key r h
    have sm := hsm h x2
    have H := sixGoalEndsMove_cfgPair h0 x1 sm
    have h2 : (2 : Fin 6) ∈ fiveQuietInner (0 : Fin 6) 1 := fiveQuiet_inner.2 ⟨by decide, by decide⟩
    rw [e]
    exact ⟨H, fiveOutside_goal H h2 (sixGoalEndsMove_cfgOut h0 x1 sm h2)⟩
  · obtain ⟨r, -, r2, h3⟩ := hE.2 0
    have : (0 : Fin 6) ∈ (if r < K then ({1} : Set (Fin 6)) else Set.univ) := h3
    rw [ite_eq_left (by omega)] at this
    exact absurd this (by decide)

/-- **(2) No bounded number drops at every move of an end**: there is no `Φ`, a natural number of at most `B` for each configuration, that goes down in every round from a `Pair` before `Goal3` in which an end moves; not even if `B`
and `Φ` may depend on the colouring and on the choice. -/
theorem sixGoalEndsMove_noNumber (hχ : Chooser χ) (col : Fin 6 → Fin m) (tw : Twice col) (Φ : Config 6 → ℕ) (B : ℕ) (hB : ∀ p, Φ p ≤ B) :
    ¬ ∀ (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6), Run (step5 χ) col σ c → ∀ r a b, Pair (-1) (c r) a b → ¬ Goal3 6 m col (c r) → SixGoalEndsMoveRound (c r) (c (r + 1)) → Φ (c (r + 1)) < Φ (c r) := by
  intro h
  obtain ⟨σ, c, hr, h1, h2, -⟩ := sixGoalEndsMove_many hχ col tw (B + 1)
  have key : ∀ r, r ≤ B + 1 → Φ (c r) + r ≤ B := fun r => by
    induction r with
    | zero => exact fun _ => hB _
    | succ r ih =>
      intro hr'
      have := h σ c hr r 0 1 (h2 r (by omega)).1 (h2 r (by omega)).2 (h1 r (by omega)).1
      have := ih (by omega)
      omega
  have := key (B + 1) le_rfl
  omega

end Many

/-! ## (3) What a bound on the epochs gives -/

section Epochs

variable {m : ℕ} {col : Fin 6 → Fin m} {χ : Choice} {σ : RoundSchedule (Fin 6)} {c : ℕ → Config 6} {t : ℕ → ℕ} {j N K M : ℕ}

/-- **In every 5681074258 epochs in a row there is `Goal3` or a round in which an end moves**, for every start of six robots, every choice and all colours: 109 epochs to a `Pair` and 5681074149 with resting ends. -/
theorem sixGoalEndsMove_busy (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hE : ∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) (hj : j + 5681074258 ≤ N) :
    (∃ r, t j ≤ r ∧ r ≤ t (j + 5681074258) ∧ Goal3 6 m col (c r)) ∨ ∃ r, t j ≤ r ∧ r < t (j + 5681074258) ∧ SixGoalEndsMoveRound (c r) (c (r + 1)) := by
  by_contra hno
  push Not at hno
  obtain ⟨nG, nM⟩ := hno
  have E : Epochs σ N t fun i => t (i + 1) := fun i hi => ⟨hE i hi, le_rfl⟩
  obtain ⟨x, x1, x2, o, e, f, P0⟩ := sixGoalPair_all hχ m col σ c hr (t j) (t (j + 109)) trivial (fiveGoal_between_of E 109 j (by omega))
  obtain ⟨a, b, P⟩ := fiveDepartureCount_left P0
  have ab : a ≠ b := fun h => by have := fiveQuiet_lt P; rw [h] at this; exact lt_irrefl _ this
  -- the epochs from the round `x` on
  let u : ℕ → ℕ := fun i => if i = 0 then x else t (j + 109 + i)
  have u0 : u 0 = x := ite_eq_left rfl
  have us : ∀ i, u (i + 1) = t (j + 109 + (i + 1)) := fun i => ite_eq_right (Nat.succ_ne_zero i)
  have hU : ∀ i, i < 5681074149 → RoundEpoch σ (u i) (u (i + 1)) := fun i hi => by
    have h := hE (j + 109 + i) (by omega)
    rw [us]
    rcases Nat.eq_zero_or_pos i with rfl | h'
    · rw [u0]
      exact ⟨x2.trans h.1, fun k => by obtain ⟨r, r1, r2, r3⟩ := h.2 k; exact ⟨r, x2.trans r1, r2, r3⟩⟩
    · rw [show u i = t (j + 109 + i) from ite_eq_right h'.ne']; exact h
  have uN : u 5681074149 = t (j + 5681074258) := (us 5681074148).trans (congrArg t (by omega))
  obtain ⟨r, r1, r2, h⟩ := sixGoalInsideView_goalOrMove hχ hr (sixGoalInside_card ab) hU (by rw [u0]; exact P)
  rw [u0] at r1 h
  rw [uN] at r2
  have keep : ∀ k, x ≤ k → k ≤ r → c k a = c x a ∧ c k b = c x b ∧ Pair (-1) (c k) a b := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, rfl, P⟩
    | succ k hk ih =>
      intro h'
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have st := nM k (x1.trans hk) (by omega)
      rw [sixGoalEndsMove_who h3] at st
      push Not at st
      exact ⟨st.1.trans h1, st.2.trans h2, sixGoalCircle_pairRest hχ hr h3 st.1 st.2⟩
  obtain ⟨h1, h2, -⟩ := keep r r1 le_rfl
  rcases h with h | h | h
  · exact nG r (x1.trans r1) r2 h
  · exact h h1
  · exact h h2

/-- **At most `M` epochs with a move of an end before `Goal3`**, for six robots: in every run and every stretch of consecutive epochs without `Goal3`.  A definition; whether it holds for some `M` is OPEN. -/
def SixGoalEndsMoveFew (χ : Choice) (M : ℕ) : Prop :=
  ∀ (m : ℕ) (col : Fin 6 → Fin m) (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6), Run (step5 χ) col σ c → ∀ (N : ℕ) (t : ℕ → ℕ), (∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) →
    (∀ r, t 0 ≤ r → r ≤ t N → ¬ Goal3 6 m col (c r)) → ((Finset.range N).filter fun i => ∃ r, t i ≤ r ∧ r < t (i + 1) ∧ SixGoalEndsMoveRound (c r) (c (r + 1))).card ≤ M

/-- If every `L` epochs in a row have `Goal3` or a move of an end, a bound on the epochs with a move of an end gives `Goal3`. -/
theorem sixGoalEndsMove_blocks {L : ℕ} (hL : 0 < L) (h : SixGoalEndsMoveFew χ M)
    (busy : ∀ (m : ℕ) (col : Fin 6 → Fin m) (σ : RoundSchedule (Fin 6)) (c : ℕ → Config 6), Run (step5 χ) col σ c → ∀ (N j : ℕ) (t : ℕ → ℕ), (∀ i, i < N → RoundEpoch σ (t i) (t (i + 1))) → j + L ≤ N →
      (∃ r, t j ≤ r ∧ r ≤ t (j + L) ∧ Goal3 6 m col (c r)) ∨ ∃ r, t j ≤ r ∧ r < t (j + L) ∧ SixGoalEndsMoveRound (c r) (c (r + 1))) : FiveCircleFlagGoal χ 6 ((M + 1) * L) := by
  intro m col σ c hr s T _ hT
  by_contra hno
  push Not at hno
  obtain ⟨t, t0, tN, E⟩ := epochs_of_between hT
  have hE : ∀ i, i < (M + 1) * L → RoundEpoch σ (t i) (t (i + 1)) := fun i hi => (E i hi).1
  have nG : ∀ r, t 0 ≤ r → r ≤ t ((M + 1) * L) → ¬ Goal3 6 m col (c r) := fun r h1 h2 => hno r (t0 ▸ h1) (h2.trans tN)
  have card := h m col σ c hr _ t hE nG
  -- one epoch with a move of an end in each block
  have key : ∀ k, k < M + 1 → ∃ i, i < (M + 1) * L ∧ i / L = k ∧ ∃ r, t i ≤ r ∧ r < t (i + 1) ∧ SixGoalEndsMoveRound (c r) (c (r + 1)) := fun k hk => by
    have hk' : k * L + L ≤ (M + 1) * L := by
      have := Nat.mul_le_mul_right L (show k + 1 ≤ M + 1 from hk)
      rwa [Nat.succ_mul] at this
    have m1 := E.mono (Nat.zero_le (k * L)) (by omega)
    have m2 := E.mono hk' le_rfl
    rcases busy m col σ c hr _ _ t hE hk' with ⟨r, r1, r2, h'⟩ | ⟨r, r1, r2, h'⟩
    · exact absurd h' (nG r (m1.trans r1) (r2.trans m2))
    · obtain ⟨i, i1, i2, i3⟩ := fiveQuiet_find (t := fun i => t (k * L + i)) (N := L) r1 r2
      refine ⟨k * L + i, by omega, ?_, r, i2, i3, h'⟩
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt i1, Nat.zero_add]
  choose! g g1 g2 g3 using key
  have := Finset.card_le_card_of_injOn (s := Finset.range (M + 1)) (t := (Finset.range ((M + 1) * L)).filter fun i => ∃ r, t i ≤ r ∧ r < t (i + 1) ∧ SixGoalEndsMoveRound (c r) (c (r + 1))) g
    (fun k hk => Finset.mem_filter.2 ⟨Finset.mem_range.2 (g1 k (Finset.mem_range.1 hk)), g3 k (Finset.mem_range.1 hk)⟩)
    (fun k hk l hl e => by rw [← g2 k (Finset.mem_range.1 hk), ← g2 l (Finset.mem_range.1 hl), e])
  rw [Finset.card_range] at this
  exact absurd (this.trans card) (Nat.not_succ_le_self M)

/-- **From such a bound to `Goal3`**: CONDITIONAL on `SixGoalEndsMoveFew χ M`, which is open. -/
theorem sixGoalEndsMove_goal (hχ : Chooser χ) (h : SixGoalEndsMoveFew χ M) : FiveCircleFlagGoal χ 6 ((M + 1) * 5681074258) :=
  sixGoalEndsMove_blocks (by norm_num) h fun _ _ _ _ hr _ _ _ hE hj => sixGoalEndsMove_busy hχ hr hE hj

/-- The other direction: `Goal3` within `K` epochs leaves at most `K` epochs before it. -/
theorem sixGoalEndsMove_few (h : FiveCircleFlagGoal χ 6 K) : SixGoalEndsMoveFew χ K := by
  intro m col σ c hr N t hE nG
  have E : Epochs σ N t fun i => t (i + 1) := fun i hi => ⟨hE i hi, le_rfl⟩
  refine ((Finset.card_filter_le _ _).trans (Finset.card_range N).le).trans (le_of_not_gt fun hK => ?_)
  have B := fiveGoal_between_of E K 0 (by omega)
  rw [Nat.zero_add] at B
  obtain ⟨u, u1, u2, G⟩ := h m col σ c hr _ _ trivial B
  exact nG u u1 (u2.trans (E.mono hK.le le_rfl)) G

/-- **`Goal3` in a bounded number of epochs is the same as a bound on the epochs in which an end moves before it**, for six robots and every choice.  Neither side is proved or refuted here. -/
theorem sixGoalEndsMove_iff (hχ : Chooser χ) : (∃ K, FiveCircleFlagGoal χ 6 K) ↔ ∃ M, SixGoalEndsMoveFew χ M :=
  ⟨fun ⟨K, h⟩ => ⟨K, sixGoalEndsMove_few h⟩, fun ⟨_, h⟩ => ⟨_, sixGoalEndsMove_goal hχ h⟩⟩

end Epochs

end

end MobilityMatters.Survey.Separation.Opaque.SixGoalEndsMove
