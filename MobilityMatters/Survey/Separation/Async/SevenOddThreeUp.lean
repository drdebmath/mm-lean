module

public import MobilityMatters.Survey.Separation.Async.SevenOddFourColours
public import MobilityMatters.Survey.Separation.Async.SevenOddFiveEnds
public import MobilityMatters.Survey.Separation.Async.SevenOddHomeLeft

/-!
# Seventh revision, odd teams: three colours or more are solved for every odd `n`; what is left has two colours and 33 robots or more

Hub task 7630, after tasks 7614 (`SevenOddFourColours.lean`), 7629 (`SevenOddFiveEnds.lean`), 7616 (`SevenOddHomecoming.lean`) and 7622 (`SevenOddHomeLeft.lean`).  This is about **OUR** seventh revision (`RevisedSeven`) of the program of [Flocchini2025Separation], never about the printed program.
**No survey row is proved here**: even teams are open, and so are the odd teams of the list below.  The file only puts accepted theorems together; it has no new argument about runs.

**The teams.**  A team is `(n, k)`: `n` robots, `k` colours, with `2 k ≤ n` (`two_colours_le` of `RevisedSix`).  "Solved" is `SevenOddPerSize.PerSizeSolved`: every admitted run, from **every** start and for every `δ`, separates, within `C * epochs` epochs, where `C` depends on `n` only.

| `n` (odd) | solved, from every start | left |
|---|---|---|
| 1 to 31 | all teams | none |
| 33 or more | 1 colour; 3 colours or more; 2 colours, each used by at least three robots | 2 colours, one of them used by exactly two robots |

A team that is left is solved from the starts in a frame (`SevenOddPattern.separates`).  "Left" means not solved in the library files imported here: no team of the list is refuted.

* `ThreeUpLeft` is the list the task asks for: the start is not in a frame, exactly two colours, `n ≥ 33`.  The bound is 33 and not 31, because `SevenOddHomecoming.homecoming_solved_31` solves **every** team of 31 robots with two colours.
* `ThreeUpPair` is the part of `ThreeUpLeft` in which some colour is used by fewer than three robots, so by exactly two (`threeUp_pair_two`); the other teams of `ThreeUpLeft` are solved by `SevenOddHomeLeft.homeLeft_solved_three`.

**The constant.**  `SevenOddFiveEnds.five_per_size` has a constant for each `n` and `k`.  Since `k ≤ n / 2`, the maximum over `k` is a constant for each `n`.

Sources: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program, the propositions and the lists of teams are ours and are not in the paper.

## Status

| statement | status | hypotheses |
|---|---|---|
| `ThreeUpLeft`, `ThreeUpPair` (item 1) | DEFINED | |
| `threeUp_left_old` | PROVED | the team is `ThreeUpLeft`; it is then in `SevenOddFourColours.FourColoursLeft` and in `SevenOddSolvedList.SolvedListLeft` |
| `threeUp_pair_two` | PROVED | the team is `ThreeUpPair` |
| `threeUp_ends_five` (item 4): `PerSizeEnds n k` | PROVED, it is `SevenOddFiveEnds.five_per_size` | odd `n`, `k ≥ 5` |
| `threeUp_ends`: `PerSizeEnds n k` | PROVED | odd `n`, `k ≥ 3` |
| `threeUp_drain`: `SevenOddPerSize.PerSizeDrain` | PROVED | none (the proposition itself is about odd `n ≥ 5` and three colours or more) |
| `threeUp_solved_three` | PROVED | odd `n`; a team of `n` robots with three colours or more |
| `threeUp_solved_pair` | PROVED | odd `n`; a team of `n` robots that is not `ThreeUpPair` |
| `threeUp_solved` (item 2) | PROVED | odd `n`; a team of `n` robots that is not `ThreeUpLeft` |
| `threeUp_upto_31` | PROVED | odd `n ≤ 31`; a team of `n` robots |
| `threeUp_row` (item 3) | PROVED (CONDITIONAL: even teams and the odd teams `ThreeUpLeft` are solved, `δ = 1`) | none other |
| `threeUp_row_pair` | PROVED (CONDITIONAL: even teams and the odd teams `ThreeUpPair` are solved, `δ = 1`) | none other |
| the teams of `ThreeUpPair` (hub task 7627) | OPEN | |
| even teams | OPEN | |

Limits.  The table of teams is written out by hand from `threeUp_solved_pair` and `threeUp_pair_two`; that each pair with `2 k ≤ n` occurs as a team is not stated in Lean.  The constants depend on `n` and are not computed; one constant for all odd `n` (`SevenOddDrain.LooseDrain`) is not proved here.  No search was run.
Import closure: 203 modules of this library with this file (limit 210).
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

namespace SevenOddThreeUp

open SevenOddPerSize
open SevenOddSolvedList (SolvedListLeft solvedList_mono)
open SevenOddFourColours (FourColoursLeft fourColours_ends)
open SevenOddHomeLeft (HomeLeftThree HomeLeftList homeLeft_list_pair homeLeft_list_solved)

/-! ## Three colours or more -/

/-- **Item (4): `SevenOddPerSize.PerSizeEnds n k` for every odd `n` and `k ≥ 5`**, by name; it is `SevenOddFiveEnds.five_per_size`. -/
theorem threeUp_ends_five {n k : ℕ} (ho : Odd n) (hk : 5 ≤ k) : PerSizeEnds n k := SevenOddFiveEnds.five_per_size ho hk

/-- **`PerSizeEnds n k` for every odd `n` and every `k ≥ 3`.**  For `n < 2 k` there is no such team. -/
theorem threeUp_ends {n k : ℕ} (ho : Odd n) (hk : 3 ≤ k) : PerSizeEnds n k := by
  by_cases h5 : 5 ≤ k
  · exact threeUp_ends_five ho h5
  by_cases h9 : 9 ≤ n
  · exact fourColours_ends ho h9 (by omega)
  by_cases h7 : n = 7 ∧ k = 3
  · obtain ⟨rfl, rfl⟩ := h7
    exact perSize_ends_three (.inl rfl)
  refine ⟨0, fun δ _ w hw hc => ?_⟩
  have k6 := two_colours_le w
  obtain ⟨m, hm⟩ := ho
  omega

/-- **`SevenOddPerSize.PerSizeDrain` holds**: for every odd `n ≥ 5` and three colours or more, the runs end, with one constant for each `n`, the maximum over the number `k ≤ n / 2` of colours. -/
theorem threeUp_drain : PerSizeDrain := by
  intro n _ ho
  have h : ∀ k, ∃ K : ℕ, 3 ≤ k → ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, w.1.n = n → (palette w.1.col).card = k → SevenOddExact.LooseAnyAt K δ w := fun k => by
    by_cases hk : 3 ≤ k
    · obtain ⟨K, h⟩ := threeUp_ends ho hk
      exact ⟨K, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose f hf using h
  refine ⟨(Finset.range (n / 2 + 1)).sup f, fun δ hδ w hw k3 r hr α c ρ s t₁ l a1 a2 a3 a4 a5 T hT _ => ?_⟩
  have k6 := two_colours_le w
  have hK : f (palette w.1.col).card ≤ (Finset.range (n / 2 + 1)).sup f := Finset.le_sup (Finset.mem_range.2 (by omega))
  exact perSize_mono hK (hf _ k3 δ hδ w hw rfl) r hr α c ρ s t₁ l a1 a2 a3 a4 a5 T hT

/-- **For every odd `n`, all teams of `n` robots with three colours or more are solved**, from every start; one constant for each `n`. -/
theorem threeUp_solved_three {n : ℕ} (ho : Odd n) : ∃ C : ℕ, ∀ w : SepWorld, w.1.n = n → 3 ≤ (palette w.1.col).card → PerSizeSolved C w := by
  have h : ∀ k, ∃ C : ℕ, 3 ≤ k → ∀ w : SepWorld, w.1.n = n → (palette w.1.col).card = k → PerSizeSolved C w := fun k => by
    by_cases hk : 3 ≤ k
    · obtain ⟨C, h⟩ := perSize_solved_colours ho (threeUp_ends ho hk)
      exact ⟨C, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose f hf using h
  refine ⟨(Finset.range (n / 2 + 1)).sup f, fun w hw k3 => ?_⟩
  have k6 := two_colours_le w
  exact solvedList_mono (Finset.le_sup (Finset.mem_range.2 (by omega))) (hf _ k3 w hw rfl)

/-! ## The teams that are left -/

/-- **Item (1), the odd teams that are left**: the start is not in a frame, and the team has exactly two colours and `n ≥ 33`. -/
def ThreeUpLeft (w : SepWorld) : Prop := (¬ ∃ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start)) ∧ 33 ≤ w.1.n ∧ (palette w.1.col).card = 2

/-- **The shorter list**: a team of `ThreeUpLeft` in which some colour is used by fewer than three robots. -/
def ThreeUpPair (w : SepWorld) : Prop := ThreeUpLeft w ∧ ¬ HomeLeftThree w

/-- The list is part of both earlier lists. -/
theorem threeUp_left_old {w : SepWorld} (h : ThreeUpLeft w) : FourColoursLeft w ∧ SolvedListLeft w := by
  obtain ⟨hf, h33, c2⟩ := h
  exact ⟨⟨hf, .inl ⟨by omega, c2⟩⟩, hf, .inl ⟨by omega, c2⟩⟩

/-- In a team of the shorter list **some colour is used by exactly two robots**. -/
theorem threeUp_pair_two {w : SepWorld} (h : ThreeUpPair w) : ∃ i : Fin w.1.n, (Finset.univ.filter fun j => w.1.col j = w.1.col i).card = 2 := by
  obtain ⟨⟨hf, h33, c2⟩, h3⟩ := h
  exact homeLeft_list_pair ⟨hf, .inl ⟨h33, c2, h3⟩⟩ (by omega)

/-- **Every odd team that is not in the shorter list `ThreeUpPair` is solved**, with no other hypothesis; one constant for each `n`. -/
theorem threeUp_solved_pair (n : ℕ) (ho : Odd n) : ∃ C : ℕ, ∀ w : SepWorld, w.1.n = n → ¬ ThreeUpPair w → PerSizeSolved C w := by
  obtain ⟨C₀, old⟩ := homeLeft_list_solved n ho
  obtain ⟨C₁, three⟩ := threeUp_solved_three ho
  refine ⟨C₀ + C₁, fun w hw hL => ?_⟩
  by_cases h3 : 3 ≤ (palette w.1.col).card
  · exact solvedList_mono (Nat.le_add_left _ _) (three w hw h3)
  refine solvedList_mono (Nat.le_add_right _ _) (old w hw fun hP => ?_)
  rcases hP.2 with ⟨h33, c2, h⟩ | c4
  · exact hL ⟨⟨hP.1, h33, c2⟩, h⟩
  · omega

/-- **Item (2): every odd team that is not in the list `ThreeUpLeft` is solved**, with no other hypothesis; one constant for each `n`. -/
theorem threeUp_solved (n : ℕ) (ho : Odd n) : ∃ C : ℕ, ∀ w : SepWorld, w.1.n = n → ¬ ThreeUpLeft w → PerSizeSolved C w := by
  obtain ⟨C, h⟩ := threeUp_solved_pair n ho
  exact ⟨C, fun w hw hL => h w hw fun hP => hL hP.1⟩

/-- **For odd `n ≤ 31` all teams of `n` robots are solved**, from every start and for every number of colours. -/
theorem threeUp_upto_31 {n : ℕ} (ho : Odd n) (h31 : n ≤ 31) : ∃ C : ℕ, ∀ w : SepWorld, w.1.n = n → PerSizeSolved C w := by
  obtain ⟨C, h⟩ := threeUp_solved n ho
  refine ⟨C, fun w hw => h w hw fun hL => ?_⟩
  have := hL.2.1
  omega

/-! ## The row from what is left -/

/-- **The row from the even teams and the odd teams of the shorter list `ThreeUpPair`.**  Both are open, so this does not prove the row. -/
theorem threeUp_row_pair (he : ∀ w : SepWorld, Even w.1.n → (modelAt 1).Solves program w) (ho : ∀ w : SepWorld, Odd w.1.n → ThreeUpPair w → (modelAt 1).Solves program w) :
    Claims.separation.obligation_Flocchini2025Separation_async_1 model_async model_async_assumptions :=
  perSize_row_of_solves fun w => (Nat.even_or_odd w.1.n).elim (he w) fun h => by
    by_cases hL : ThreeUpPair w
    · exact ho w h hL
    obtain ⟨C, h'⟩ := threeUp_solved_pair _ h
    exact (h' w rfl hL 1 one_pos).1

/-- **Item (3): the row from the even teams and the odd teams of the list `ThreeUpLeft`.**  Both are open, so this does not prove the row. -/
theorem threeUp_row (he : ∀ w : SepWorld, Even w.1.n → (modelAt 1).Solves program w) (ho : ∀ w : SepWorld, Odd w.1.n → ThreeUpLeft w → (modelAt 1).Solves program w) :
    Claims.separation.obligation_Flocchini2025Separation_async_1 model_async model_async_assumptions :=
  threeUp_row_pair he fun w h hL => ho w h hL.1

end SevenOddThreeUp

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
