module

public import MobilityMatters.Survey.Separation.Opaque.FiveNextPair

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, sixth revision (B): the round with a Departure from a `Pair`

Hub task #7393 (continues #7386, `Opaque/FiveOutside.lean`, item (2) of its list), on **our revised program** (`Opaque/RevisedFive.lean`, #7046), never the
algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the ends that go inside belong to Lemma 3, pp. 18-19).
**PARTIAL: item (1) is proved, for every `n` and so for five robots, except which `Pair` follows after both ends go inwards.
Items (2), (3) and (4) are not treated.**  No survey row is booked.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not
results.  `Pair o p e f`: `e` (side `o`) and `f` are the two ends, level, all others strictly lower.  `Departure p q`: an end goes inwards in this round.

| source | Lean name | status |
|---|---|---|
| **(1) who leaves**: in a round with a `Departure` from a `Pair`, the end that goes inwards is `e` or `f`, nobody else | `fiveDepartures_who` | PROVED for every `n`, hypotheses: `Pair`, `Departure` (no run needed) |
| (1) one end goes inwards, the other does not: the other one keeps its level and everybody else is strictly below it (no `Pair` after the round) | `fiveDepartures_one`, `fiveDepartures_nopair` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair` at `r`, `e` goes inwards, `f` does not |
| **(1) the three cases of a round with a `Departure`**: only `e` goes in (`f` alone on top, on its old level), only `f` goes in (`e` alone on top), or both go in (all robots strictly below the old level) | `fiveDepartures_round` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair` at `r`, `Departure` in round `r` |
| (1) only one end goes in: the next `Pair` (with `f`, on the old level, at least `3 / 2` times as wide) comes within `12` epochs for five robots | `fiveDepartures_next5` | PROVED, hypotheses: those of `FiveNextPair.fiveNextPair_comes` (`FiveBillsState` at `r` with `B ≥ 0`, `δ ≥ 1 / 2`), `n = 5` |
| (1) both ends go in: the configuration after the round | `FiveInside.fiveInside_both`, `FiveNextPair.fiveNextPair_both` | PROVED there; who the next ends are and when the next `Pair` comes: `FiveDepartureCount.fiveDepartureCount_both` (#7400) |
| (2) a bound on the number of Departures before `Goal3`, or a run against every constant | no name | OPEN, not treated |
| (3) starts with more robots on the top level | no name | OPEN, not treated |
| (4) `FiveQuiet.FiveQuietLeaves k` | no name | OPEN, not treated |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The argument

A `Departure` needs an outermost robot that goes inwards.  In a `Pair` the outermost robots of the two sides are `e` and `f` (`FiveLifts.outer_unique`), so
the robot is one of them.  If neither goes inwards, the round is no `Departure` (`FiveInside.fiveInside_stay`).  An end that goes inwards lands strictly below its
old level (`FiveInside.fiveInside_lands`); an end that does not go inwards keeps its level (`FiveBills.fiveBills_end`), and the robots that are no ends stay strictly
below the level of the ends (`FiveInside.fiveInside_low`).  This gives the three cases.  No search was run for this task; the plan of the notes of #7393 on how
many Departures a run can have (item (2)) is not formalised here, and `fiveEndMoves_stirs` and `fiveBills_settled` are not used.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveDepartures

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
open MobilityMatters.Survey.Separation.Opaque.FiveFar
open MobilityMatters.Survey.Separation.Opaque.FiveBills
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair

noncomputable section

open Classical

section Round

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {e f : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)}
  {c : ℕ → Config n} {r : ℕ}

/-- **(1) Who leaves**: in a round with a `Departure` from a `Pair`, `e` goes inwards or `f` goes inwards. -/
theorem fiveDepartures_who (H : Pair o p e f) (h : Departure p q) :
    o * q e 0 < o * p e 0 ∨ o * p f 0 < o * q f 0 := by
  by_contra h'
  push Not at h'
  exact fiveInside_stay H.ho H.he H.hf h'.1 h'.2 h

/-- **(1) One end goes inwards, the other does not**, for every choice: the other end keeps its level and every other robot is strictly below it. -/
theorem fiveDepartures_one (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f)
    (he : o * c (r + 1) e 0 < o * c r e 0) (hf : o * c (r + 1) f 0 ≤ o * c r f 0) :
    c (r + 1) f 1 = c r f 1 ∧ ∀ j, j ≠ f → c (r + 1) j 1 < c (r + 1) f 1 := by
  have lf1 : c (r + 1) f 1 = c r f 1 := by
    rcases fiveBills_end hχ hr (Pair.swap H) (by linarith) with h | ⟨h, -⟩
    · rw [h]
    · exact h
  refine ⟨lf1, fun j jf => ?_⟩
  rw [lf1, H.lev]
  obtain ⟨s, hs, es⟩ := hr.step r
  rw [es] at he ⊢
  by_cases je : j = e
  · rw [je]; exact (fiveInside_lands (hr.inj r) H hs he).2.1
  · exact fiveInside_low hχ (hr.inj r) H hs je jf

/-- After a round in which exactly one end went inwards there is no `Pair` at all. -/
theorem fiveDepartures_nopair (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f)
    (he : o * c (r + 1) e 0 < o * c r e 0) (hf : o * c (r + 1) f 0 ≤ o * c r f 0) :
    ∀ o' a b, ¬ Pair o' (c (r + 1)) a b := by
  intro o' a b K
  obtain ⟨-, low⟩ := fiveDepartures_one hχ hr H he hf
  have hab := K.ne
  by_cases af : a = f
  · have := low b (by rw [← af]; exact hab)
    rw [K.lev, af] at this; exact lt_irrefl _ this
  · have := low a af
    by_cases bf : b = f
    · rw [← K.lev, bf] at this; exact lt_irrefl _ this
    · have h2 := K.low f (fun h => af h.symm) (fun h => bf h.symm)
      linarith

/-- **(1) The three cases of a round with a `Departure` from a `Pair`**, for every choice: only `e` goes inwards and `f` is alone on top on its old level;
only `f` goes inwards and `e` is alone on top on its old level; or both go inwards and all robots are strictly below the old level. -/
theorem fiveDepartures_round (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f)
    (hd : Departure (c r) (c (r + 1))) :
    (o * c (r + 1) e 0 < o * c r e 0 ∧ o * c (r + 1) f 0 ≤ o * c r f 0 ∧
        c (r + 1) f 1 = c r f 1 ∧ ∀ j, j ≠ f → c (r + 1) j 1 < c (r + 1) f 1) ∨
      (o * c r e 0 ≤ o * c (r + 1) e 0 ∧ o * c r f 0 < o * c (r + 1) f 0 ∧
        c (r + 1) e 1 = c r e 1 ∧ ∀ j, j ≠ e → c (r + 1) j 1 < c (r + 1) e 1) ∨
      (o * c (r + 1) e 0 < o * c r e 0 ∧ o * c r f 0 < o * c (r + 1) f 0 ∧ ∀ j, c (r + 1) j 1 < c r e 1) := by
  by_cases h1 : o * c (r + 1) e 0 < o * c r e 0
  · by_cases h2 : o * c r f 0 < o * c (r + 1) f 0
    · exact Or.inr (Or.inr ⟨h1, h2, fiveInside_both hχ hr H h1 h2⟩)
    · have h2' := le_of_not_gt h2
      exact Or.inl ⟨h1, h2', fiveDepartures_one hχ hr H h1 h2'⟩
  · have h1' := le_of_not_gt h1
    by_cases h2 : o * c r f 0 < o * c (r + 1) f 0
    · exact Or.inr (Or.inl ⟨h1', h2, fiveDepartures_one hχ hr (Pair.swap H) (by linarith) (by linarith)⟩)
    · exact absurd hd (fiveInside_stay H.ho H.he H.hf h1' (le_of_not_gt h2))

variable {A B δ : ℝ}

/-- **(1) for five robots, one end goes in**: the next `Pair` comes within `12` epochs (`FiveNextPair.fiveNextPair_comes` with `n = 5`). -/
theorem fiveDepartures_next5 {col : Fin 5 → Fin m} {σ : RoundSchedule (Fin 5)} {c : ℕ → Config 5} {e f : Fin 5}
    (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (hf : o * c (r + 1) f 0 ≤ o * c r f 0) (B0 : 0 ≤ B) (δ0 : 1 / 2 ≤ δ) (hS : FiveBillsState o (c r) e f A B δ) :
    ∃ v e', FiveNextPairAt o c e f B δ r v e' ∧ ∀ T, EpochsBetween σ 12 (r + 1) T → v ≤ T :=
  fiveNextPair_comes hχ hr H he hf B0 δ0 hS

end Round

end

end MobilityMatters.Survey.Separation.Opaque.FiveDepartures
