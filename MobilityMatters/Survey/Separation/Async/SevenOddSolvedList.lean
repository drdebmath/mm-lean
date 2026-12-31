module

public import MobilityMatters.Survey.Separation.Async.SevenOddPerSize
public import MobilityMatters.Survey.Separation.Async.SevenOddFifteen
public import MobilityMatters.Survey.Separation.Async.SevenOddElevenOne

/-!
# Seventh revision, odd teams: the list of solved teams, with three colours for every odd `n` and two colours up to 29 robots

Hub task 7617, after tasks 7612 (`SevenOddPerSize.lean`), 7609 (`SevenOddFifteen.lean`) and 7615 (`SevenOddElevenOne.lean`).  This is about **OUR** seventh revision (`RevisedSeven`) of the program of [Flocchini2025Separation], never about the printed program.
**No survey row is proved here**: even teams are open; five colours or more are solved by `SevenOddFiveEnds.five_solved` (hub task 7629).  The list `SolvedListLeft` of this file still contains the teams with exactly four colours, which are solved by `SevenOddFourColours.fourColours_solved` (`fourColours_ends` ends their runs; `fourColours_nine` for `n = 9`, `fourColours_solved_nine` for every team of nine robots).  The file only puts accepted theorems together; it has no new argument about runs.

**The teams.**  A team is `(n, k)`: `n` robots, `k` colours, with `2 k ≤ n` (`two_colours_le` of `RevisedSix`).  "Solved" is `SevenOddPerSize.PerSizeSolved`: every admitted run, from **every** start and for every `δ`, separates, within `C * epochs` epochs, where `C` depends on `n` only.

| `n` (odd) | solved, from every start | left |
|---|---|---|
| 1, 3, 5, 7 | all teams | none |
| 9 | all teams | none |
| 11 to 29 | 1, 2, 3, 4 colours | 5 up to `(n - 1) / 2` colours |
| 31 or more | 1, 3, 4 colours | 2 colours; 5 up to `(n - 1) / 2` colours |

A team that is left is solved from the starts in a frame (`SevenOddPattern.separates`), for every number of colours.  `SolvedListLeft` is this list, and `solvedList_solved` says that every other odd team is solved.  "Left" means not solved here: no team of the list is refuted.  The definition `SolvedListLeft` is unchanged; it still includes the teams with exactly four colours, which are solved by `SevenOddFourColours.fourColours_solved` (`fourColours_ends`; `fourColours_solved_nine` for all teams of nine robots); five colours or more are solved by `SevenOddFiveEnds.five_solved` (hub task 7629).
This list replaces `SevenOddPerSize.PerSizeLeft`, which contains it (`solvedList_left_old`).

The first two lines of the table are already in the library and are not stated again: `SevenOddPerSize.perSize_solved_seven` (all teams of at most 7 robots) and `SevenOddFourColours.fourColours_solved_nine` (all teams of 9 robots; for the teams that are not four colours also `SevenOddPerSize.perSize_solved_nine`).

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program, the propositions and the list of teams are ours and are not in the paper.

## Status

| statement | status | hypotheses |
|---|---|---|
| `SolvedListLeft` | DEFINED | |
| `solvedList_mono` | PROVED | `C ≤ C'`, the team is solved with `C` |
| `solvedList_ends_three` | PROVED, from `SevenOddFifteen.drain_all` | odd `n ≥ 9` |
| `solvedList_three` (item 1) | PROVED | odd `n`; a team of `n` robots with exactly three colours |
| `solvedList_solved` (item 2) | PROVED | odd `n`; a team of `n` robots that is not `SolvedListLeft` |
| `solvedList_left_old` | PROVED | the team is `SolvedListLeft` |
| `solvedList_left_nine` | PROVED | odd `n`, the team is `SolvedListLeft` |
| `solvedList_upto_29` (item 3) | PROVED | odd `n ≤ 29` (this contains 11 to 29); a team of `n` robots with at most three colours |
| 9 robots, not four colours (item 3) | not here: `SevenOddPerSize.perSize_solved_nine`; four colours: `SevenOddFourColours.fourColours_nine`; all nine robots: `fourColours_solved_nine` | see there |
| `solvedList_row_of_left` (item 4) | PROVED (CONDITIONAL: even teams and the odd teams `SolvedListLeft` are solved, `δ = 1`) | none other |
| two colours, odd `n ≥ 31`, start not in a frame (hub task 7616) | OPEN | |
| four colours, odd `n ≥ 9`, start not in a frame | PROVED in `SevenOddFourColours`: `fourColours_ends` (`fourColours_nine` for `n = 9`, `fourColours_odd` for `n ≥ 11`), `fourColours_solved` | see there |
| five colours or more, odd `n ≥ 11`, start not in a frame (hub tasks 7614, 7619, 7620, 7629) | PROVED in `SevenOddFiveEnds`: `five_solved` | |
| even teams (hub task 7577) | OPEN | |

Limits.  `SolvedListLeft` is the list of this file and still includes the four-colour teams; the table above puts them on the solved side (`SevenOddFourColours.fourColours_solved`, `fourColours_ends`).  The table is written out by hand with `two_colours_le`; that each pair with `2 k ≤ n` occurs as a team is not stated in Lean.  The constants depend on `n` and are not computed.  No search was run.
Import closure: 184 modules of this library with this file (limit 195).
-/

@[expose] public section

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

open scoped Classical

namespace SevenOddSolvedList

open SevenOddPerSize

/-- A larger constant asks for less. -/
theorem solvedList_mono {C C' : ℕ} (hC : C ≤ C') {w : SepWorld} (h : PerSizeSolved C w) : PerSizeSolved C' w :=
  fun δ hδ => ⟨(h δ hδ).1, fun r hr T hT => (h δ hδ).2 r hr T (epochs_fewer hT (Nat.mul_le_mul_right _ hC))⟩

/-! ## Three colours -/

/-- **Three colours, every odd `n ≥ 9`**: `SevenOddFifteen.drain_all` in the form that the reduction uses. -/
theorem solvedList_ends_three {n : ℕ} (ho : Odd n) (h9 : 9 ≤ n) : PerSizeEnds n 3 := by
  obtain ⟨K, h⟩ := SevenOddFifteen.drain_all n ho h9
  exact ⟨K, fun δ hδ w hw c3 r hr α c ρ s t₁ l hE _ _ hH _ T hT => h δ hδ w hw c3 r hr α c ρ s t₁ l hE hH T hT⟩

/-- **Item (1): for every odd `n`, all teams of `n` robots and exactly three colours are solved**, from every start.  The constant depends on `n`. -/
theorem solvedList_three {n : ℕ} (ho : Odd n) : ∃ C : ℕ, ∀ w : SepWorld, w.1.n = n → (palette w.1.col).card = 3 → PerSizeSolved C w := by
  by_cases h9 : 9 ≤ n
  · exact perSize_solved_colours ho (solvedList_ends_three ho h9)
  obtain ⟨C, h⟩ := perSize_solved_seven ho (by obtain ⟨m, hm⟩ := ho; omega)
  exact ⟨C, fun w hw _ => h w hw⟩

/-! ## The teams that are left -/

/-- **The odd teams that are left in this file**: the start is not in a frame, and the team has two colours and `n ≥ 31`, or four colours or more.  The definition is unchanged; teams with exactly four colours in this list are solved by `SevenOddFourColours.fourColours_solved` (`fourColours_ends`), and five colours or more are solved by `SevenOddFiveEnds.five_solved` (hub task 7629). -/
def SolvedListLeft (w : SepWorld) : Prop := (¬ ∃ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start)) ∧
  ((31 ≤ w.1.n ∧ (palette w.1.col).card = 2) ∨ 4 ≤ (palette w.1.col).card)

/-- The new list is part of the list `PerSizeLeft`. -/
theorem solvedList_left_old {w : SepWorld} (h : SolvedListLeft w) : PerSizeLeft w :=
  ⟨h.1, h.2.elim (fun h => .inl ⟨by have := h.1; omega, h.2⟩) fun h => .inr (.inl h)⟩

/-- An odd team of the list has nine robots or more. -/
theorem solvedList_left_nine {w : SepWorld} (ho : Odd w.1.n) (h : SolvedListLeft w) : 9 ≤ w.1.n := by
  have k6 := two_colours_le w
  obtain ⟨m, hm⟩ := ho
  rcases h.2 with h | h
  · have := h.1; omega
  · omega

/-- **Item (2): every odd team that is not in the list `SolvedListLeft` is solved**, with no other hypothesis.  The constant depends on `n`. -/
theorem solvedList_solved (n : ℕ) (ho : Odd n) : ∃ C : ℕ, ∀ w : SepWorld, w.1.n = n → ¬ SolvedListLeft w → PerSizeSolved C w := by
  have two : ∃ C : ℕ, 11 ≤ n → n ≤ 29 → ∀ w : SepWorld, w.1.n = n → (palette w.1.col).card = 2 → PerSizeSolved C w := by
    by_cases hn : 11 ≤ n ∧ n ≤ 29
    · obtain ⟨C, h⟩ := SevenOddElevenOne.elevenOne_solved hn.1 hn.2 ho
      exact ⟨C, fun _ _ => h⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ hn⟩
  obtain ⟨C₀, old⟩ := perSize_solved n ho
  obtain ⟨C₂, two⟩ := two
  obtain ⟨C₃, three⟩ := solvedList_three ho
  refine ⟨C₀ + C₂ + C₃, fun w hw hL => ?_⟩
  by_cases hP : PerSizeLeft w
  swap
  · exact solvedList_mono (by omega) (old w hw hP)
  rcases hP.2 with ⟨h11, c2⟩ | c4 | ⟨-, c3, -⟩
  · have h31 : ¬ 31 ≤ w.1.n := fun h => hL ⟨hP.1, .inl ⟨h, c2⟩⟩
    exact solvedList_mono (by omega) (two (by omega) (by obtain ⟨m, hm⟩ := ho; omega) w hw c2)
  · exact absurd ⟨hP.1, .inr c4⟩ hL
  · exact solvedList_mono (by omega) (three w hw c3)

/-- **Item (3): for odd `n ≤ 29`, so for 11 to 29 robots, all teams with at most three colours are solved**, from every start.  (For 9 robots see also `SevenOddPerSize.perSize_solved_nine`.) -/
theorem solvedList_upto_29 {n : ℕ} (ho : Odd n) (h29 : n ≤ 29) : ∃ C : ℕ, ∀ w : SepWorld, w.1.n = n → (palette w.1.col).card ≤ 3 → PerSizeSolved C w := by
  obtain ⟨C, h⟩ := solvedList_solved n ho
  refine ⟨C, fun w hw h3 => h w hw fun hL => ?_⟩
  rcases hL.2 with h | h
  · have := h.1; omega
  · omega

/-- **Item (4): the row from what is left**, the even teams and the odd teams of the list `SolvedListLeft` (which still includes the four-colour teams, solved in `SevenOddFourColours.fourColours_solved`); only the even teams and the odd teams with two colours and `n ≥ 31` stay open (four colours and five colours or more are solved in `SevenOddFourColours` and `SevenOddFiveEnds`), so this does not prove the row. -/
theorem solvedList_row_of_left (he : ∀ w : SepWorld, Even w.1.n → (modelAt 1).Solves program w) (ho : ∀ w : SepWorld, Odd w.1.n → SolvedListLeft w → (modelAt 1).Solves program w) :
    Claims.separation.obligation_Flocchini2025Separation_async_1 model_async model_async_assumptions :=
  perSize_row_of_solves fun w => (Nat.even_or_odd w.1.n).elim (he w) fun h => by
    by_cases hL : SolvedListLeft w
    · exact ho w h hL
    obtain ⟨C, h'⟩ := solvedList_solved _ h
    exact (h' w rfl hL 1 one_pos).1

end SevenOddSolvedList

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
