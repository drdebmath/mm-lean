module

public import MobilityMatters.Survey.Separation.Async.SevenOddTwoFive
public import MobilityMatters.Survey.Separation.Async.SevenOddThirteen

/-!
# Seventh revision, odd teams: the row does not need one constant for all `n`, and the teams that are solved

Hub task 7612, after tasks 7606 (`SevenOddThirteen.lean`) and 7607 (`SevenOddTwoFive.lean`).  This is about **OUR** seventh revision (`RevisedSeven`) of the program of [Flocchini2025Separation], never about the printed program.
**No survey row is proved here**: even teams are open; the teams of `PerSizeLeft`, the list of this file, are not proved here, and five colours or more are solved by `SevenOddFiveEnds.five_solved` (hub task 7629, constant depending on `n` and `k`).  Exactly four colours are proved in `SevenOddFourColours` (`fourColours_ends`, and `fourColours_solved` for `PerSizeSolved`), whose list `FourColoursLeft` is shorter than `PerSizeLeft`.

**The point.**  The survey row asks for finite time only.  `SevenOddLeft.LooseTwo` and `SevenOddDrain.LooseDrain` ask for one constant `K` for all odd `n`.  The chain from them to the separation uses the hypothesis for one team at a time
(`SevenOddExact.separates_of_any_at`, `SevenOddLeft.any_of_two_at`, `SevenOddDrain.any_of_drain_at`), so a constant that depends on `n` is enough.

**The teams.**  A team is `(n, k)`: `n` robots, `k` colours; every colour is used at least twice, so `2 k ≤ n` (`two_colours_le` of `RevisedSix`).  "Solved" is `PerSizeSolved`: every admitted run, from **every** start and for every `δ`, separates, within
`C * epochs` epochs, where `C` depends on `n` only.

| `n` (odd) | solved, from every start | left |
|---|---|---|
| 1, 3, 5, 7 | all teams | none |
| 9 | all teams | none |
| 11 | 1, 3, 4 colours | 2, 5 colours |
| 13 | 1, 3, 4 colours | 2, 5, 6 colours |
| 15 or more | 1 colour; 3 colours, if three robots or more have the colour of the last rank; 4 colours | 2 colours; 3 colours with exactly two robots of the last rank; 5 up to `(n - 1) / 2` colours |

**This table is out of date**: use `SevenOddSolvedList.SolvedListLeft` for what is left now.  A team that is left is solved from the starts in a frame (`SevenOddPattern.separates`), for every number of colours.  `PerSizeLeft` is this list, and `perSize_solved` says that every other odd team is solved.  "Left" means not solved in this file: no team of the list is refuted here.  Three later files solve teams of the list: `SevenOddElevenOne.elevenOne_solved` (two colours, odd `n` from 11 to 29), `SevenOddFifteen.drain_all` ends the runs of three colours for every odd `n ≥ 9`, and `SevenOddFourColours.fourColours_ends` ends the runs of exactly four colours for every odd `n ≥ 9` (`fourColours_solved_nine`: all teams of nine robots).  The list `SevenOddFourColours.FourColoursLeft` is shorter than `PerSizeLeft`.

**Four colours or more.**  `LooseDrain` asks for three colours **or more**, while `SevenOddTwoOff.drain_nine`, `SevenOddEleven.drain_eleven`, `SevenOddThirteen.drain_thirteen` and `SevenOddFifteen.drain_all` assume **exactly three**; `drain_all` now ends the runs for every odd `n ≥ 9`.  For exactly four colours, `SevenOddFourColours` proves `PerSizeEnds n 4` for every odd `n ≥ 9`: `fourColours_nine` (`n = 9`), `fourColours_odd` (odd `n ≥ 11`) and `fourColours_ends`; its `fourColours_drain_nine` proves `PerSizeDrainAt 9`, `fourColours_solved_nine` solves every team of nine robots, and `fourColours_solved` solves every odd team not in `FourColoursLeft`, so every team of exactly four colours.  `PerSizeDrainAt n` for odd `n ≥ 11` is not stated here for five colours or more; those teams are solved by `SevenOddFiveEnds.five_solved` (hub task 7629, constant depending on `n` and `k`); for `n = 7` (at most three colours) the three-colour theorem gives all of it.  For five colours or more `SevenOddFiveEnds` proves the end from the first `LastPhase` (`five_ends`) and solves every such odd team from every start (`five_solved`, hub task 7629); `SevenOddFiveStay` proves that the level persists from the first `LastPhase` until the run is over.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program, the propositions and the list of teams are ours and are not in the paper.

## Status

| statement | status | hypotheses |
|---|---|---|
| `PerSizeTwoAt`, `PerSizeDrainAt`, `PerSizeTwo`, `PerSizeDrain`, `PerSizeEnds` | STATED ONLY | propositions about runs of the program |
| `PerSizeSolved`, `PerSizeTopTwo`, `PerSizeLeft` | DEFINED | |
| `perSize_differ`, `perSize_two_le`, `perSize_mono` | PROVED | two colours or more; two robots of different colours; `K ≤ K'` |
| `perSize_of_two`, `perSize_of_drain` | PROVED (CONDITIONAL: `LooseTwo`; `LooseDrain`) | none other |
| `perSize_solved_colours` | PROVED (CONDITIONAL: `PerSizeEnds n k`) | odd `n` |
| `perSize_solved_one` (item 2) | PROVED (CONDITIONAL: `PerSizeTwoAt n`, `PerSizeDrainAt n`) | odd `n` |
| `perSize_solved_odd` (item 1) | PROVED (CONDITIONAL: `PerSizeTwo`, `PerSizeDrain`) | none other |
| `perSize_row_of_solves` | PROVED (CONDITIONAL: the program solves the problem for every team, `δ = 1`) | none other |
| `perSize_row` | PROVED (CONDITIONAL: even teams are solved, `PerSizeTwo`, `PerSizeDrain`) | none other |
| `perSize_row_of_left` | PROVED (CONDITIONAL: even teams and the teams `PerSizeLeft` are solved) | none other |
| `perSize_ends_two` | PROVED | odd `n`, `5 ≤ n ≤ 9` |
| `perSize_ends_three` | PROVED | `n = 7, 9, 11, 13` |
| `perSize_top` | PROVED | `0 < δ`, odd `n ≥ 13`, exactly three colours, not `PerSizeTopTwo` |
| `perSize_solved` (item 3) | PROVED | odd `n`, the team is not `PerSizeLeft` |
| `perSize_solved_seven` | PROVED | odd `n ≤ 7` |
| `perSize_solved_nine` | PROVED | `n = 9`, not four colours; four colours: `SevenOddFourColours.fourColours_nine`, all nine robots: `fourColours_solved_nine` |
| `perSize_solved_thirteen` | PROVED | `n = 11` or `13`, one or three colours |
| `PerSizeTwoAt n` for odd `n` from 11 to 29 | not here: `SevenOddElevenOne.elevenOne_per_size` | see there |
| `PerSizeTwoAt n` for odd `n ≥ 31` (hub task 7616) | OPEN | |
| three colours, odd `n ≥ 15`, exactly two robots of the last rank | not here: the runs end by `SevenOddFifteen.drain_all` | see there |
| four colours, odd `n ≥ 9` | PROVED in `SevenOddFourColours`: `fourColours_ends` (`fourColours_nine` for `n = 9`, `fourColours_odd` for `n ≥ 11`), `PerSizeEnds n 4`; `PerSizeSolved` by `fourColours_solved`; all nine robots: `fourColours_solved_nine` | see there |
| five colours or more, odd `n ≥ 11` | PROVED in `SevenOddFiveEnds`: `five_solved` (from every start), `five_per_size` (constant depending on `n` and `k`) | |
| even teams (hub task 7577) | OPEN | |

Limits.  "All robots rest" (`Soon`) is said of one moment; the separation itself is the goal of the model.  `PerSizeLeft` is the list of this file, with four colours included; `SevenOddFourColours.FourColoursLeft` is shorter.  The table above already puts the four-colour teams on the solved side; it is written out by hand with `two_colours_le` of `RevisedSix`; that each pair with `2 k ≤ n` occurs as a team is clear and not stated in Lean.
No search was run: the file has only reductions and proved consequences.  Import closure: 180 modules of this library with this file (limit 185).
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

namespace SevenOddPerSize

open SevenSpan (plc)
open SevenSpanMid (rr)
open SevenOddEnter (Entry Soon Held)
open SevenOddExact (LooseAnyAt separates_of_any_at)
open SevenOddLeft (LooseTwo LooseTwoAt any_of_two_at)
open SevenOddDrain (LooseDrain LooseDrainAt any_of_drain_at)

/-! ## The propositions with the constant after `n` -/

/-- **`SevenOddLeft.LooseTwo` for the teams of `n` robots only**, with its own constant (STATED ONLY). -/
def PerSizeTwoAt (n : ℕ) : Prop := ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, w.1.n = n → (palette w.1.col).card = 2 → LooseTwoAt K δ w

/-- **`SevenOddDrain.LooseDrain` for the teams of `n` robots only**, with its own constant (STATED ONLY).  It speaks of **every** number of colours from three on. -/
def PerSizeDrainAt (n : ℕ) : Prop := ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, w.1.n = n → 3 ≤ (palette w.1.col).card → LooseDrainAt K δ w

/-- **`LooseTwo` with the constant after `n`** (STATED ONLY). -/
def PerSizeTwo : Prop := ∀ n, 5 ≤ n → Odd n → PerSizeTwoAt n

/-- **`LooseDrain` with the constant after `n`** (STATED ONLY). -/
def PerSizeDrain : Prop := ∀ n, 5 ≤ n → Odd n → PerSizeDrainAt n

/-- What a team of `n` robots and `k` colours needs: `SevenOddExact.LooseAnyAt` with one constant for these teams. -/
def PerSizeEnds (n k : ℕ) : Prop := ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, w.1.n = n → (palette w.1.col).card = k → LooseAnyAt K δ w

/-- **The program solves the problem for this team**, for every `δ`, within `C * epochs` epochs. -/
def PerSizeSolved (C : ℕ) (w : SepWorld) : Prop := ∀ δ : ℝ, 0 < δ →
  (modelAt δ).Solves program w ∧ ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1)

/-- Two colours or more are two robots of different colours. -/
theorem perSize_differ {w : SepWorld} (h : 2 ≤ (palette w.1.col).card) : ∃ i j, w.1.col i ≠ w.1.col j := by
  obtain ⟨c, hc, d, hd, h⟩ := Finset.one_lt_card.1 (by omega : 1 < (palette w.1.col).card)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hd
  exact ⟨i, j, h⟩

theorem perSize_two_le {w : SepWorld} (h : ∃ i j, w.1.col i ≠ w.1.col j) : 2 ≤ (palette w.1.col).card := by
  obtain ⟨i, j, hij⟩ := h
  exact Finset.one_lt_card.2 ⟨_, mem_palette w.1.col i, _, mem_palette w.1.col j, hij⟩

/-- A larger constant asks for less. -/
theorem perSize_mono {K K' : ℕ} (hK : K ≤ K') {δ : ℝ} {w : SepWorld} (h : LooseAnyAt K δ w) : LooseAnyAt K' δ w :=
  fun r hr α c ρ s t₁ l hE hρ hs hH hC T hT => h r hr α c ρ s t₁ l hE hρ hs hH hC T (epochs_fewer hT (Nat.mul_le_mul_right _ hK))

/-- **`LooseTwo` is at least as strong**: one constant for all `n` is a constant for each `n`. -/
theorem perSize_of_two (h : LooseTwo) : PerSizeTwo := by
  obtain ⟨K, h⟩ := h
  exact fun n hn ho => ⟨K, fun δ hδ w hw c2 => h δ hδ w (hw ▸ hn) (hw ▸ ho) (perSize_differ c2.ge) c2⟩

/-- **`LooseDrain` is at least as strong**: one constant for all `n` is a constant for each `n`. -/
theorem perSize_of_drain (h : LooseDrain) : PerSizeDrain := by
  obtain ⟨K, h⟩ := h
  exact fun n hn ho => ⟨K, fun δ hδ w hw c3 => h δ hδ w (hw ▸ hn) (hw ▸ ho) (perSize_differ (by omega)) c3⟩

/-! ## The reduction, for one `n` and for all odd `n` -/

/-- **One `n` and one number of colours**: the teams of `n` robots and `k` colours are solved if `PerSizeEnds n k` holds. -/
theorem perSize_solved_colours {n k : ℕ} (ho : Odd n) (h : PerSizeEnds n k) : ∃ C : ℕ, ∀ w : SepWorld, w.1.n = n → (palette w.1.col).card = k → PerSizeSolved C w := by
  obtain ⟨K, h⟩ := h
  obtain ⟨C, h'⟩ := separates_of_any_at
  exact ⟨C + K, fun w hw hk δ hδ => h' K δ hδ w (hw ▸ ho) fun _ _ => h δ hδ w hw hk⟩

/-- **Item (2), one `n`**: all teams of `n` robots are solved, from every start, if the two propositions hold **at this `n`**.  The constant depends on `n`. -/
theorem perSize_solved_one {n : ℕ} (ho : Odd n) (h2 : PerSizeTwoAt n) (h3 : PerSizeDrainAt n) : ∃ C : ℕ, ∀ w : SepWorld, w.1.n = n → PerSizeSolved C w := by
  obtain ⟨K₂, h2⟩ := h2
  obtain ⟨K₃, h3⟩ := h3
  obtain ⟨C, h⟩ := separates_of_any_at
  refine ⟨C + (max K₂ K₃ + 252), fun w hw δ hδ => h _ δ hδ w (hw ▸ ho) fun hn hd => ?_⟩
  have ho' : Odd w.1.n := hw ▸ ho
  rcases (perSize_two_le hd).eq_or_lt with c2 | c3
  · exact perSize_mono (Nat.add_le_add_right (le_max_left _ _) _) (any_of_two_at hδ hn ho' hd c2.symm (h2 δ hδ w hw c2.symm))
  · exact perSize_mono (Nat.add_le_add_right (le_max_right _ _) _) (any_of_drain_at hδ hn ho' hd c3 (h3 δ hδ w hw c3))

/-- **Item (1), all odd `n`**: from the two propositions with the constant after `n`, every odd team is solved from every start, within a number of epochs whose constant depends on `n`. -/
theorem perSize_solved_odd (h2 : PerSizeTwo) (h3 : PerSizeDrain) : ∀ n, Odd n → ∃ C : ℕ, ∀ w : SepWorld, w.1.n = n → PerSizeSolved C w := by
  intro n ho
  by_cases hn : 5 ≤ n
  · exact perSize_solved_one ho (h2 n hn ho) (h3 n hn ho)
  obtain ⟨C, h⟩ := separates_of_any_at
  exact ⟨C + 0, fun w hw δ hδ => h 0 δ hδ w (hw ▸ ho) fun hn' _ => absurd (hw ▸ hn') hn⟩

/-- **The survey row needs no constant**: it follows if the program solves the problem at `δ = 1` for every team. -/
theorem perSize_row_of_solves (h : ∀ w : SepWorld, (modelAt 1).Solves program w) :
    Claims.separation.obligation_Flocchini2025Separation_async_1 model_async model_async_assumptions :=
  ⟨program, trivial, fun _ => le_rfl, trivial, trivial, ⟨rowsW, trivial⟩, fun w _ => h w⟩

/-- **The row from three statements that are all open**: even teams, and the two propositions for odd teams with the constant after `n`.  This does not prove the row. -/
theorem perSize_row (he : ∀ w : SepWorld, Even w.1.n → (modelAt 1).Solves program w) (h2 : PerSizeTwo) (h3 : PerSizeDrain) :
    Claims.separation.obligation_Flocchini2025Separation_async_1 model_async model_async_assumptions :=
  perSize_row_of_solves fun w => (Nat.even_or_odd w.1.n).elim (he w) fun ho => by
    obtain ⟨C, h⟩ := perSize_solved_odd h2 h3 _ ho
    exact (h w rfl 1 one_pos).1

/-! ## What the accepted theorems give -/

/-- **Two colours**, `n = 5, 7, 9`: `SevenOddTwoFive.five_seven_nine`. -/
theorem perSize_ends_two {n : ℕ} (h5 : 5 ≤ n) (h9 : n ≤ 9) (ho : Odd n) : PerSizeEnds n 2 := by
  obtain ⟨K, h⟩ := SevenOddTwoFive.five_seven_nine
  exact ⟨K, fun δ hδ w hw c2 r hr α c ρ s t₁ l hE _ _ hH _ T hT =>
    h δ hδ w (hw ▸ h5) (hw ▸ h9) (hw ▸ ho) (perSize_differ c2.ge) c2 r hr α c ρ s t₁ l hE hH T hT⟩

/-- **Three colours**, `n = 7, 9, 11, 13`: `SevenOddReach.drain_seven`, `SevenOddTwoOff.drain_nine`, `SevenOddEleven.drain_eleven`, `SevenOddThirteen.drain_thirteen`. -/
theorem perSize_ends_three {n : ℕ} (h : n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 13) : PerSizeEnds n 3 := by
  rcases h with rfl | rfl | rfl | rfl
  · obtain ⟨K, h⟩ := SevenOddReach.drain_seven
    exact ⟨K, fun δ hδ w hw c3 r hr α c ρ s t₁ l hE _ _ hH _ T hT => h δ hδ w hw c3.ge r hr α c ρ s t₁ l hE hH T hT⟩
  · obtain ⟨K, h⟩ := SevenOddTwoOff.drain_nine
    exact ⟨K, fun δ hδ w hw c3 r hr α c ρ s t₁ l hE _ _ hH _ T hT => h δ hδ w hw c3 r hr α c ρ s t₁ l hE hH T hT⟩
  · obtain ⟨K, h⟩ := SevenOddEleven.drain_eleven
    exact ⟨K, fun δ hδ w hw c3 r hr α c ρ s t₁ l hE _ _ hH _ T hT => h δ hδ w hw c3 r hr α c ρ s t₁ l hE hH T hT⟩
  · obtain ⟨K, h⟩ := SevenOddThirteen.drain_thirteen
    exact ⟨K, fun δ hδ w hw c3 r hr α c ρ s t₁ l hE _ _ hH _ T hT => h δ hδ w hw c3 r hr α c ρ s t₁ l hE hH T hT⟩

/-- **Exactly two robots have the colour of the last rank** (of three). -/
def PerSizeTopTwo (w : SepWorld) : Prop := ∃ i j, i ≠ j ∧ rr w.1.col i = 3 ∧ w.1.col j = w.1.col i ∧ ∀ g, w.1.col g = w.1.col i → g = i ∨ g = j

/-- **Three colours, every odd `n ≥ 13`, if three robots or more have the colour of the last rank.**  `SevenOddThirteen.drain_odd` asks for three robots of **every** colour; here `SevenOddFinal.held_ends` leads to the first
`LastPhase` and `SevenOddThirteen.odd_ends` on from it.  The constant is `204 n + 176`. -/
theorem perSize_top (n : ℕ) (ho : Odd n) (h13 : 13 ≤ n) : ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, w.1.n = n → (palette w.1.col).card = 3 → ¬ PerSizeTopTwo w →
    LooseAnyAt ((156 * n + 88) + (48 * n + 88)) δ w := by
  intro δ hδ w hw c3 hK r hr α c ρ s t₁ l hE _ _ hH _ T hT
  subst hw
  rw [add_mul] at hT
  obtain ⟨m, e1, e2⟩ := epochs_add _ hT
  have l2 := epochs_le e2
  rcases SevenOddFinal.held_ends w.1.n ho (by omega) δ hδ w rfl c3 r hr α c ρ s t₁ l hE hH m e1 with ⟨Y, u, u1, u2, h⟩ | ⟨t₀, u, V, ⟨h1, hD⟩, ⟨u1, u2⟩, h3, h4, -, -⟩
  · exact ⟨Y, u, u1, u2.trans l2, h⟩
  obtain ⟨v, -, h⟩ := SevenOddThirteen.odd_ends hδ hr ho h13 c3 hE hH.lead h1 hD u1 h3 h4 (.inr fun hl => by
    obtain ⟨g, hg, hc⟩ := w.2.2.2 l
    by_contra hno
    refine hK ⟨l, g, hg.symm, hl, hc, fun g' hc' => ?_⟩
    by_contra hg'
    push Not at hg'
    exact hno ⟨g, g', hg'.2.symm, ⟨hg, hc⟩, hg'.1, hc'⟩)
  obtain ⟨u', g1, g2, g3⟩ := h T (epochs_earlier u2 (epochs_fewer e2 (SevenOddFinal.time_le hδ hE.framed.1 (by omega) hE.size)))
  exact ⟨_, u', (h1.trans u1).trans g1, g2, g3⟩

/-! ## The teams that are solved and the teams that are left -/

/-- **The odd teams that are left in this file**: the start is not in a frame, and the team has two colours and `n ≥ 11`, or four colours or more (so `n ≥ 9` for odd `n`, by `two_colours_le`), or three colours, `n ≥ 15` and exactly two robots of the
colour of the last rank.  The definition is unchanged; the later list `SevenOddFourColours.FourColoursLeft` is shorter, and teams with exactly four colours are solved by `SevenOddFourColours.fourColours_ends`. -/
def PerSizeLeft (w : SepWorld) : Prop := (¬ ∃ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start)) ∧
  ((11 ≤ w.1.n ∧ (palette w.1.col).card = 2) ∨ 4 ≤ (palette w.1.col).card ∨ (15 ≤ w.1.n ∧ (palette w.1.col).card = 3 ∧ PerSizeTopTwo w))

/-- **Item (3): every odd team that is not in the list `PerSizeLeft` is solved**, with no other hypothesis, within a number of epochs whose constant depends on `n`. -/
theorem perSize_solved (n : ℕ) (ho : Odd n) : ∃ C : ℕ, ∀ w : SepWorld, w.1.n = n → ¬ PerSizeLeft w → PerSizeSolved C w := by
  obtain ⟨C, h⟩ := separates_of_any_at
  obtain ⟨C₀, h0⟩ := SevenOddPattern.separates
  obtain ⟨m, hm⟩ := id ho
  have two : ∃ K, n ≤ 9 → 5 ≤ n → ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, w.1.n = n → (palette w.1.col).card = 2 → LooseAnyAt K δ w := by
    by_cases hn : 5 ≤ n ∧ n ≤ 9
    · obtain ⟨K, h⟩ := perSize_ends_two hn.1 hn.2 ho
      exact ⟨K, fun _ _ => h⟩
    · exact ⟨0, fun a b => absurd ⟨b, a⟩ hn⟩
  have three : ∃ K, n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 13 → ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, w.1.n = n → (palette w.1.col).card = 3 → LooseAnyAt K δ w := by
    by_cases hn : n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 13
    · obtain ⟨K, h⟩ := perSize_ends_three hn
      exact ⟨K, fun _ => h⟩
    · exact ⟨0, fun a => absurd a hn⟩
  obtain ⟨K₂, two⟩ := two
  obtain ⟨K₃, three⟩ := three
  refine ⟨C + (K₂ + K₃ + ((156 * n + 88) + (48 * n + 88))) + C₀, fun w hw hL δ hδ => ?_⟩
  have key : ETimeBound (axesAt δ) asyncGoal program w.1 w.junk ((C + (K₂ + K₃ + ((156 * n + 88) + (48 * n + 88))) + C₀) * epochs δ w.1) := by
    intro r hr T hT
    by_cases hs : 5 ≤ w.1.n ∧ (∃ i j, w.1.col i ≠ w.1.col j) ∧ ∃ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start)
    · exact (h0 δ hδ w hs.1 (hw ▸ ho) hs.2.1 hs.2.2).2 r hr T (epochs_fewer hT (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
    refine (h _ δ hδ w (hw ▸ ho) fun hn hd => ?_).2 r hr T (epochs_fewer hT (Nat.mul_le_mul_right _ (Nat.le_add_right _ C₀)))
    have hf : ¬ ∃ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) := fun hf => hs ⟨hn, hd, hf⟩
    have k2 := perSize_two_le hd
    have k6 := two_colours_le w
    unfold PerSizeLeft at hL
    push Not at hL
    obtain ⟨a2, a4, a3⟩ := hL (by push Not at hf; exact hf)
    rcases k2.eq_or_lt with c2 | c3
    · have h11 : ¬ 11 ≤ w.1.n := fun h => a2 h c2.symm
      exact perSize_mono (by omega) (two (by omega) (by omega) δ hδ w hw c2.symm)
    have c3 : (palette w.1.col).card = 3 := by omega
    by_cases h15 : 15 ≤ n
    · exact perSize_mono (by omega) (perSize_top n ho (by omega) δ hδ w hw c3 (a3 (hw ▸ h15) c3))
    · exact perSize_mono (by omega) (three (by omega) δ hδ w hw c3)
  exact ⟨solves_of_time key, key⟩

/-- **All teams of `1`, `3`, `5` and `7` robots are solved**, from every start and for every number of colours. -/
theorem perSize_solved_seven {n : ℕ} (ho : Odd n) (h7 : n ≤ 7) : ∃ C : ℕ, ∀ w : SepWorld, w.1.n = n → PerSizeSolved C w := by
  obtain ⟨C, h⟩ := perSize_solved n ho
  refine ⟨C, fun w hw => h w hw fun hL => ?_⟩
  have k6 := two_colours_le w
  rcases hL.2 with h | h | h
  · have := h.1; omega
  · omega
  · have := h.1; omega

/-- **`n = 9`: the teams that are not four colours.**  Exactly four colours are solved in `SevenOddFourColours.fourColours_nine`, and all teams of nine robots in `SevenOddFourColours.fourColours_solved_nine`; this theorem covers every team of nine robots that does not have exactly four colours. -/
theorem perSize_solved_nine : ∃ C : ℕ, ∀ w : SepWorld, w.1.n = 9 → (palette w.1.col).card ≠ 4 → PerSizeSolved C w := by
  obtain ⟨C, h⟩ := perSize_solved 9 (by decide)
  refine ⟨C, fun w hw h4 => h w hw fun hL => ?_⟩
  have k6 := two_colours_le w
  rcases hL.2 with h | h | h
  · have := h.1; omega
  · omega
  · have := h.1; omega

/-- **`n = 11` and `n = 13`: one and three colours are solved.** -/
theorem perSize_solved_thirteen {n : ℕ} (h : n = 11 ∨ n = 13) : ∃ C : ℕ, ∀ w : SepWorld, w.1.n = n → (palette w.1.col).card = 1 ∨ (palette w.1.col).card = 3 → PerSizeSolved C w := by
  obtain ⟨C, h'⟩ := perSize_solved n (by rcases h with rfl | rfl <;> decide)
  refine ⟨C, fun w hw hk => h' w hw fun hL => ?_⟩
  rcases hL.2 with h | h | h
  · have := h.2; omega
  · omega
  · have := h.1; omega

/-- **The row from the odd teams that are left and the even teams**: nothing else is open for this program. -/
theorem perSize_row_of_left (he : ∀ w : SepWorld, Even w.1.n → (modelAt 1).Solves program w) (ho : ∀ w : SepWorld, Odd w.1.n → PerSizeLeft w → (modelAt 1).Solves program w) :
    Claims.separation.obligation_Flocchini2025Separation_async_1 model_async model_async_assumptions :=
  perSize_row_of_solves fun w => (Nat.even_or_odd w.1.n).elim (he w) fun h => by
    by_cases hL : PerSizeLeft w
    · exact ho w h hL
    obtain ⟨C, h'⟩ := perSize_solved _ h
    exact (h' w rfl hL 1 one_pos).1

end SevenOddPerSize

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
