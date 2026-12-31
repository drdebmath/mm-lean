module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorPacked

@[expose] public section

/-!
# Online exploration, variant `estimates`: all nested rows with single links at both ends are parts again, with any number of turns, any depth, growth at least `2 (1 + 10^-10)`, at `ϑ = 2`

Hub task #7948 (continues #7919, `EstimatesDoorPacked`, on the first item of its list of rows that are not covered), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.
**The question of the task is answered on the positive side**: the row `single, three links, out, into, three links, single`, and every row with a single link at both ends and at most `5 · 10^8` cuts, is a part again at every depth, with one absolute constant.  Between the ends the cuts may be of all six kinds, in any order, with any number of turns.  So these rows do not force a ratio near `2`.

The words are those of `EstimatesDoorForced`.  A **turn** is a cut `into` (both links go to one port of the part behind it) or `out` (both links leave one port of the part before it).  A **run** is the cuts between two neighbouring single links or turns.

## Results

1. **A row is a part again** (`doorPackedTurns_row`, `doorPackedTurns_layout`), with the invariant `DoorInnerCosts` of `EstimatesDoorInner`, if it has a single link at both ends and at most `5 · 10^8` cuts (`DoorPackedTurnsOrder`).  The two counts of runs in `EstimatesDoorPacked`, `B + D₂ ≤ 2 s + 3` and `D ≤ s + 1`, are not needed.
2. **All inner cuts are allowed** (`doorPackedTurns_pattern`).  This contains all rows with exactly two turns and all rows with more.
3. **So for nested rows of any depth** (`doorPackedTurns_nest`), for growth at least `2 (1 + 10^-10)` from level to level.  Each such tree is an instance with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights (`doorPackedTurns_tree`, `doorPackedTurns_levels`).  The constant does not depend on the depth.
4. **The row that was open** is allowed here and not in `DoorPackedOrder` (`doorPackedTurns_first`).  Rows of this kind nested `n` deep are solved for every `n` (`doorPackedTurns_first_levels`), and so are rows whose inner cuts are chosen freely at every level (`doorPackedTurns_all_levels`).
5. **No family of these instances proves row E2 at `ϑ = 2`** (`doorPackedTurns_no_family`).

## Why it works

Take `o = 1`, links in `[1, 2]`, and count offline twice.  `s'` is the number of all single links, with the two at the ends.

*Walk against an offline walk.*  A run that can force a missing link loses `1`, a single link has `1` to spare, and `1` has to be left.  In the open row two such runs meet two single links, so `1` is short.  But between two such runs without a single link there is a cut `out` whose run ends with a cut `into`.  Behind this `out` both ports are equally good (`doorPackedTurns_level`), so the robot takes the cheaper link `y`, and offline pays at least `2 y` there.  This gives back `1` (`DoorForcedTail.turn_gain`).  So `1` is always left (`doorPackedTurns_walk`).

*Walk against a closed tour.*  At a cut `into` the robot keeps `1` more than was used before.  So with `a` cuts `into` and `b` cuts `out` the walk keeps `c = min(a, b)` more, from whichever end it starts.

*Round trip against an offline walk.*  A given port behind a full cut or a cut with three links costs `1`, but not in a run that ends with a cut `into`.  At a cut `out` with both types of round trips behind it the robot goes there and back over the cheaper link, which gives back `1` (`doorPackedTurns_round_low`).  So the given ports less these gains are at most `s' - 1` (`doorPackedTurns_round`).  Offline misses at most `s' + c` links (`doorPackedTurns_V_ends`).  Together the round trip is at most `c` short (`doorPackedTurns_round_row`).

*The number `Q` of the row* moves the `c` of the walk to the round trip (`doorForced_row_of` in `EstimatesDoorForced`).

No computation, search or simulation was used, neither in the proofs nor to find them.  Steps that do not depend on the counts were generalised in `EstimatesDoorForced` for this task instead of copied.

## Status

| Source | Lean | Status |
|---|---|---|
| (none) free parts, the number `d` at a part | `DoorPackedTurnsFree`, `doorPackedTurnsLeft` | definitions |
| (none) rules for free parts | `doorPackedTurns_free_last`, `doorPackedTurns_free_open`, `doorPackedTurns_free_not`, `doorPackedTurns_left_free`, `doorPackedTurns_left_tied` | PROVED (hypotheses: none for the first; `i < N` and the cut is no single link and no turn; `i < N` and it is a single link or a cut `out`; the part is free; it is not) |
| (none) **both ports of a free part are equally good** | `doorPackedTurns_level` | PROVED (hypotheses: the last cut is a single link or a turn, the part is free) |
| (none) offline's missing links | `doorPackedTurns_V_gift`, `doorPackedTurns_V_ends`, `doorPackedTurns_gift_back` | PROVED (hypotheses: `DoorTurnsSides` for walks for the first two; for the second also the first cut is a single link or `out` and the last a single link or `into`, and `0 < N`; none for the last) |
| (none) prices of a cut for a round trip | `DoorPackedTurnsCut`, `DoorPackedTurnsCol`, `doorPackedTurnsCharge`, `doorPackedTurnsPaid`, `doorPackedTurnsAft` | definitions |
| (none) prices of an open cut are at most `o` less than two links into one port behind it (#7994) | `DoorPackedTurnsCol.max`, `doorPackedTurns_col_pay`, `doorPackedTurns_col_row`, `doorPackedTurns_col_cross`, `doorPackedTurns_col_best` | PROVED (hypotheses: `o > 0`, weights in `[o, 2 (1 + 10^-10) o]`; for the first both prices; for `_row` two links out of one port, for `_cross` no single link, for `_best` two links into one port) |
| (none) cuts that fix a port on one side, counted (#7994) | `doorPackedTurns_aft_sum` | PROVED (hypotheses: none) |
| (none) one more cut in a sum, turns | `doorPackedTurns_sum`, `doorPackedTurns_turn_sort` | PROVED (hypotheses: `i < N`; the cut is a turn) |
| (none) one cut of a round trip | `doorPackedTurns_cut_odd`, `doorPackedTurns_cut_even` | PROVED (hypotheses: `o > 0`, weights in `[o, 2 (1 + 10^-10) o]`, `DoorPackedTurnsCut`, and `DoorForcedOdd`, resp. `DoorForcedEven`; for the first also `DoorTurnsSides` for walks, `i < N`, `e ≤ 1`) |
| (none) **a round trip in numbers** | `doorPackedTurns_round_row` | PROVED (hypotheses: `o > 0`, the first cut is a single link or `out` and the last a single link or `into`, `0 < N`, weights in `[o, 2 (1 + 10^-10) o]`, `DoorPackedTurnsCut` and `E j ≤ 1` at every cut, charges at most `s' - 1`, paid at most all single links and turns less `1`, `min` of the two counts of `doorForcedGift` at most `s' + c`) |
| (none) **there and back over the cheaper link of a cut `out`** | `doorPackedTurns_round_low` | PROVED (hypotheses: `DoorTurnsLinks`, all parts satisfy `DoorInnerCosts`, the row lies in `B`, `i < N`, cut `i` is `out`, a round trip that comes back to its port behind it from both ports) |
| (none) **the walk through a whole row** | `doorPackedTurns_walk` | PROVED (hypotheses: `DoorTurnsLinks`, all parts satisfy `DoorInnerCosts`, the row lies in `B`, `o > 0`, the first cut is a single link or `out` and the last a single link or `into`, `0 < N`, the last part has one port, `DoorTurnsSides` for walks) |
| (none) **the round trip through a whole row** | `doorPackedTurns_round` | PROVED (hypotheses: as for the walk, but no condition on the last cut, and `DoorTurnsSides` for closed tours) |
| (none) the plans from the first part | `doorPackedTurns_half` | PROVED (hypotheses: `DoorTurnsLinks`, the first cut is a single link or `out` and the last a single link or `into`, all parts satisfy `DoorInnerCosts`, `o > 0`, `s' + c` is the `min` of the two counts of `doorForcedGift`, `0 < N`, the first and the last part have one port, `DoorTurnsSides` for walks and for closed tours) |
| (none) **a row of parts is a part** | `doorPackedTurns_row` | PROVED (hypotheses: `MissFrame`, `DoorTurnsLinks`, `DoorTurnsThin`, single links at both ends, all parts satisfy `DoorInnerCosts`, `2 ≤ N ≤ 5 · 10^8`, inner parts have two ports, `Q = 0` at both ends, next cut at least `2 (1 + 10^-10) o`) |
| (none) the same for the layout of the boxes, for any order | `doorPackedTurns_layout_any` | PROVED (hypotheses: `DoorPairsLayout Ord`, `2 ≤ N ≤ 5 · 10^8`, the ends are `into` and `out`, growth at least `2 (1 + 10^-10)`, all parts `DoorInnerGood`) |
| (none) orders of the cuts | `DoorPackedTurnsOrder` | definition |
| (none) the same for the order of this file | `doorPackedTurns_layout` | PROVED (hypotheses: `DoorPairsLayout DoorPackedTurnsOrder`, `2 ≤ N`, growth at least `2 (1 + 10^-10)`, all parts `DoorInnerGood`) |
| (none) the order fits the steps to every depth | `doorPackedTurns_sound` | PROVED (hypotheses: none) |
| (none) **nested rows of any depth** | `doorPackedTurns_nest` | PROVED (hypothesis: `DoorShortNest DoorPackedTurnsOrder`, which contains the growth) |
| (none) **instances, ratio at most `2 - 1/(1.5 · 10^11)`** | `doorPackedTurns_tree` | PROVED (hypothesis: `DoorShortTree DoorPackedTurnsOrder`, which contains the growth) |
| (none) **levels of every depth** | `doorPackedTurns_levels` | PROVED (hypotheses: `DoorPairsLevels DoorPackedTurnsOrder`, `2 (1 + 10^-10) ≤ o 0`, `2 (1 + 10^-10) o n ≤ o (n + 1)` for all `n`) |
| (none) boxes of all levels | `doorPackedTurns_exists` | PROVED (hypotheses: `2 (1 + 10^-10) ≤ o 0`, `2 (1 + 10^-10) o n ≤ o (n + 1)` for all `n`, at every level at least one cut behind the first and the order `DoorPackedTurnsOrder`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorPackedTurns_no_family` | PROVED (hypothesis: a bound `v` that every algorithm that solves all instances meets on one of them) |
| (none) **all inner cuts are allowed** | `doorPackedTurns_pattern` | PROVED (hypotheses: `1 ≤ M`, `M + 1 ≤ 5 · 10^8`) |
| (none) the rows of `EstimatesDoorPacked` are among them | `doorPackedTurns_of_packed` | PROVED (hypothesis: a pattern with the order `DoorPackedOrder`) |
| (none) **the row that was open, and at every depth** | `doorPackedTurns_first`, `doorPackedTurns_first_levels` | PROVED (hypotheses: none for the first; for the second `2 (1 + 10^-10) ≤ o 0` and `2 (1 + 10^-10) o n ≤ o (n + 1)` for all `n`) |
| (none) **any inner cuts at every level** | `doorPackedTurns_all_levels` | PROVED (hypotheses: the same two on `o`, and `1 ≤ ℓ n`, `ℓ n + 1 ≤ 5 · 10^8` for all `n`) |
| [Gehnen2025Graph] Thm 3, p. 7, Rem 4, p. 9, row E2 | `Claims.…obligation_lb_Gehnen2025Graph_estimates_0` | STATED ONLY (open; stated in the claims file, not proved or used here) |

## Not covered

- Rows of two or more cuts that do not begin with a cut `into` and end with a cut `out`, that is, with a single link at an end part with one port.  These are done in `EstimatesDoorEndPort` (#7994), which uses the walk and the round trip of this file.
- Rows with more than `5 · 10^8` cuts, except the orders of `DoorCutsOrder` up to `10^9`.
- Growth below `2 (1 + 10^-10)` between levels, and cuts whose upper ends are more than `2 (1 + 10^-10)` times their lower end `o`.
- Parts with three or more ports, links between parts that are not neighbours, graphs that are not nested rows.
- Values of `ϑ` other than `2`, and so row E2 itself.
- The constant `2 - 1/(1.5 · 10^11)` is not claimed to be best.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorPackedTurns

open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLowTheta
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesBranches
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesModes
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesChords
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLooks
open MobilityMatters.Survey.OnlineExploration.EstimatesGames
open MobilityMatters.Survey.OnlineExploration.EstimatesNested
open MobilityMatters.Survey.OnlineExploration.EstimatesGrowth
open MobilityMatters.Survey.OnlineExploration.EstimatesFirstLinks
open MobilityMatters.Survey.OnlineExploration.EstimatesMixedCuts
open MobilityMatters.Survey.OnlineExploration.EstimatesMiddleParts
open MobilityMatters.Survey.OnlineExploration.EstimatesMissingLinks
open MobilityMatters.Survey.OnlineExploration.EstimatesThreeRow
open MobilityMatters.Survey.OnlineExploration.EstimatesClosedTours
open MobilityMatters.Survey.OnlineExploration.EstimatesPortPlans
open MobilityMatters.Survey.OnlineExploration.EstimatesFullCuts
open MobilityMatters.Survey.OnlineExploration.EstimatesRowLengths
open MobilityMatters.Survey.OnlineExploration.EstimatesOneSided
open MobilityMatters.Survey.OnlineExploration.EstimatesOneSidedNest
open MobilityMatters.Survey.OnlineExploration.EstimatesOneSidedMix
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorRuns
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorWalks
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorAny
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorPairs
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorAlone
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorBoth
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorNoFull
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorShort
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorInner
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorCuts
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorThrees
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorTurns
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorForced
open MobilityMatters.Survey.OnlineExploration.EstimatesDoorPacked

/-! ## Parts from which the end can be reached from both ports -/

section Free

variable {N : ℕ} {κ : ℕ → DoorTurnsKind} {i : ℕ}

/-- **Part `i` is free**: the next single link or turn behind it is a cut `into`, or the row ends there. -/
def DoorPackedTurnsFree (N : ℕ) (κ : ℕ → DoorTurnsKind) (i : ℕ) : Prop := ∃ t, i ≤ t ∧ t ≤ N ∧ (t = N ∨ (κ t).sort = .into) ∧ ∀ j, i ≤ j → j < t → ¬ DoorForcedFix (κ j).sort

theorem doorPackedTurns_free_last : DoorPackedTurnsFree N κ N := ⟨N, le_rfl, le_rfl, Or.inl rfl, fun j h1 h2 => by omega⟩

/-- An open cut changes nothing. -/
theorem doorPackedTurns_free_open (hi : i < N) (h : ¬ DoorForcedFix (κ i).sort) : DoorPackedTurnsFree N κ i ↔ DoorPackedTurnsFree N κ (i + 1) := by
  constructor
  · rintro ⟨t, h1, h2, h3, h4⟩
    have : t ≠ i := by
      rintro rfl
      exact h3.elim (fun e => by omega) fun e => h (Or.inr (Or.inl e))
    exact ⟨t, by omega, h2, h3, fun j j1 j2 => h4 j (by omega) j2⟩
  · rintro ⟨t, h1, h2, h3, h4⟩
    refine ⟨t, by omega, h2, h3, fun j j1 j2 => ?_⟩
    rcases j1.eq_or_lt with rfl | j1
    exacts [h, h4 j j1 j2]

/-- Before a single link and before a cut `out` the port is given. -/
theorem doorPackedTurns_free_not (hi : i < N) (h : DoorForcedAft (κ i).sort) : ¬ DoorPackedTurnsFree N κ i := by
  rintro ⟨t, h1, h2, h3, h4⟩
  rcases h1.eq_or_lt with rfl | h1
  · rcases h3 with h3 | h3
    · omega
    · rcases h with h | h <;> rw [h] at h3 <;> cases h3
  · exact h4 i le_rfl h1 (h.elim Or.inl fun h => Or.inr (Or.inr h))

/-- **From a free part both ports need the same number of missing links**, for every tour. -/
theorem doorPackedTurns_level (last : DoorForcedFix (κ (N - 1)).sort) (h : DoorPackedTurnsFree N κ i) : DoorForcedLevel N κ i := by
  obtain ⟨t, h1, h2, h3, h4⟩ := h
  rcases h2.eq_or_lt with rfl | h2
  · rcases h1.eq_or_lt with rfl | h1
    · exact fun l r _ c c' => by rw [doorForced_V_last, doorForced_V_last]
    · exact absurd last (h4 _ (by omega) (by omega))
  · have so := h3.resolve_left h2.ne
    obtain ⟨n, rfl⟩ : ∃ n, t = i + n := ⟨t - i, by omega⟩
    refine DoorForcedLevel.opens n i h2 h4 fun l r T c c' => ?_
    obtain ⟨v, hk⟩ := (doorForced_sort _).2.1 so
    have eq := fun x => doorForced_V_fore T h2 (Or.inr so) x ⟨v, by rw [hk]; simp [DoorTurnsKind.mask]⟩
    rw [eq, eq]

open Classical in
/-- The number `d` of `DoorForcedTail` at part `i`: `-1` if it is free, and `0` if not. -/
noncomputable def doorPackedTurnsLeft (N : ℕ) (κ : ℕ → DoorTurnsKind) (i : ℕ) : ℝ := if DoorPackedTurnsFree N κ i then -1 else 0

theorem doorPackedTurns_left_free (h : DoorPackedTurnsFree N κ i) : doorPackedTurnsLeft N κ i = -1 := ite_eq_left h

theorem doorPackedTurns_left_tied (h : ¬ DoorPackedTurnsFree N κ i) : doorPackedTurnsLeft N κ i = 0 := ite_eq_right h

end Free

/-! ## The missing links of offline -/

section Least

variable {N : ℕ} {κ : ℕ → DoorTurnsKind} {l r : ℕ → Bool}

/-- **Offline needs at most one missing link for each cut that fixes the port behind it.** -/
theorem doorPackedTurns_V_gift (T : DoorTurnsSides N κ true l r) : ∀ n i, i + n = N → min (doorForcedV N κ l r i false) (doorForcedV N κ l r i true) ≤ doorTurnsSum doorForcedGift N κ i := by
  intro n
  induction n with
  | zero => rintro i rfl; simp [doorForced_V_last]
  | succ n ih =>
    intro i hin
    have hi : i < N := by omega
    have st := ih (i + 1) (by omega)
    have own : min (doorForcedV N κ l r i false) (doorForcedV N κ l r i true) ≤ doorForcedV N κ l r i (l i) := by cases l i; exacts [min_le_left _ _, min_le_right _ _]
    rw [doorTurns_sum_step _ hi]
    have fore : DoorForcedFore (κ i).sort → doorForcedGift (κ i) = 1 → min (doorForcedV N κ l r i false) (doorForcedV N κ l r i true) ≤ doorForcedGift (κ i) + doorTurnsSum doorForcedGift N κ (i + 1) := fun h g => by
      have a := doorForced_V_fore_side T hi h
      have b := doorForced_V_two T n (i + 1) (by omega) false
      have c := doorForced_V_two T n (i + 1) (by omega) true
      omega
    by_cases fx : DoorForcedFix (κ i).sort
    · rcases fx with so | so | so
      · obtain ⟨a, b, hk⟩ := (doorForced_sort _).1 so
        exact fore (Or.inl so) (by rw [hk]; rfl)
      · obtain ⟨v, hk⟩ := (doorForced_sort _).2.1 so
        exact fore (Or.inr so) (by rw [hk]; rfl)
      · obtain ⟨u, hk⟩ := (doorForced_sort _).2.2.1 so
        have link := fun c => doorForced_V_link (κ := κ) (l := l) (r := r) (x := l i) (c := c) hi (by rw [doorThrees_xor, hk, (T i hi).2.2.2 u hk]; simp [DoorTurnsKind.mask])
        have a := link false
        have b := link true
        omega
    · have := doorForced_V_min (l := l) (r := r) hi fx
      omega

/-- The same for the whole row, counted from both ends. -/
theorem doorPackedTurns_V_ends (T : DoorTurnsSides N κ true l r) (first : DoorForcedAft (κ 0).sort) (last : DoorForcedFore (κ (N - 1)).sort) (N0 : 0 < N) :
    doorForcedV N κ l r 0 (l 0) ≤ min (doorTurnsSum doorForcedGift N κ 0) (doorTurnsSum doorForcedGift N (doorTurnsBack N κ) 0) := by
  have half : ∀ {κ : ℕ → DoorTurnsKind} {l r : ℕ → Bool}, DoorTurnsSides N κ true l r → DoorForcedAft (κ 0).sort → doorForcedV N κ l r 0 (l 0) ≤ doorTurnsSum doorForcedGift N κ 0 := fun {κ l r} T first => by
    have low := doorForced_V_low (doorForced_V_aft T N0 first)
    exact (le_min (low false) (low true)).trans (doorPackedTurns_V_gift T N 0 (by omega))
  refine le_min (half T first) ?_
  have := half T.rev (doorForced_ends_of first last).1
  simp only [doorForced_V_back T first last N0] at this
  exact this

theorem doorPackedTurns_gift_back : doorTurnsSum doorForcedGift N (doorTurnsBack N (doorTurnsBack N κ)) 0 = doorTurnsSum doorForcedGift N κ 0 := Finset.sum_congr rfl fun j hj => by
  have := (Finset.mem_Ico.1 hj).2
  unfold doorTurnsBack
  rw [doorTurns_rev_rev, show N - 1 - (N - 1 - j) = j by omega]

end Least

/-! ## A round trip in numbers -/

section Account

/-- **What a round trip pays at an open cut against one passage of both links into one port behind it**: `2 o` less than twice their sum, but `e`. -/
def DoorPackedTurnsCol (c : DoorCutsKind) (o : ℝ) (e : ℕ) (k : ℝ) (x : Bool → Bool → ℝ) : Prop := ∀ b, c.mask false b = true → c.mask true b = true → k + 2 * o ≤ 2 * (x false b + x true b) + e * o + 4 / 10000000000 * o

theorem DoorPackedTurnsCol.max {c : DoorCutsKind} {o : ℝ} {e : ℕ} {k k' : ℝ} {x : Bool → Bool → ℝ} (h : DoorPackedTurnsCol c o e k x) (h' : DoorPackedTurnsCol c o e k' x) : DoorPackedTurnsCol c o e (max k k') x := by
  rcases max_choice k k' with a | a <;> rw [a] <;> assumption

/-- The price `doorCutsPay` is small enough. -/
theorem doorPackedTurns_col_pay {c : DoorCutsKind} {o : ℝ} {x : Bool → Bool → ℝ} (e : ℕ) (o0 : 0 < o) (hx : DoorCutsNum c o x) : DoorPackedTurnsCol c o e (doorCutsPay c o x) x := fun b m1 m2 => by
  have a1 := doorCuts_low_le (x := x) m1
  have a2 := doorCuts_low_le (x := x) m2
  have b1 := (hx _ _ m1).1
  have b2 := (hx _ _ m2).1
  have e0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) e) o0.le
  have m := max_le (a1.trans (le_max_left _ (x true b))) (a2.trans (le_max_right (x false b) _))
  have m0 := min_add_max (x false b) (x true b)
  have m3 := le_min b1 b2
  have p : doorInnerPay o (doorCutsLow c x false) (doorCutsLow c x true) ≤ _ := min_le_left _ _
  have : doorCutsPay c o x ≤ 2 * (x false b + x true b) - 2 * o := max_le (by linarith) (by linarith)
  linarith

/-- Two links out of one port, or one out of each port, are cheap enough if a port behind the cut is given. -/
theorem doorPackedTurns_col_row {c : DoorCutsKind} {o : ℝ} {x : Bool → Bool → ℝ} {a : Bool} (o0 : 0 < o) (hx : DoorCutsNum c o x) (h1 : c.mask a false = true) (h2 : c.mask a true = true) : DoorPackedTurnsCol c o 1 (x a false + x a true) x := fun b m1 m2 => by
  have n1 := hx _ _ m1
  have n2 := hx _ _ m2
  have n3 := hx _ _ h1
  have n4 := hx _ _ h2
  unfold fullCutsBand at *
  push_cast
  cases a <;> cases b <;> linarith

theorem doorPackedTurns_col_cross {c : DoorCutsKind} {o : ℝ} {x : Bool → Bool → ℝ} (hs : ¬ c.Solo) (o0 : 0 < o) (hx : DoorCutsNum c o x) : DoorPackedTurnsCol c o 1 (doorCutsCross c x) x := fun b m1 m2 => by
  obtain ⟨s, h1, h2, e, -⟩ := doorCuts_cross_key hs x
  have n1 := hx _ _ m1
  have n2 := hx _ _ m2
  have n3 := hx _ _ h1
  have n4 := hx _ _ h2
  rw [e]
  unfold fullCutsBand at *
  push_cast
  cases s <;> cases b <;> simp only [Bool.not_false, Bool.not_true] at * <;> linarith

/-- **The cheaper port behind the cut**, if there are two with both links, and else the one. -/
theorem doorPackedTurns_col_best {c : DoorCutsKind} (o : ℝ) {b₀ : Bool} (h1 : c.mask false b₀ = true) (h2 : c.mask true b₀ = true) : ∃ β : (Bool → Bool → ℝ) → Bool, (∀ x a, c.mask a (β x) = true) ∧ ∀ x, 0 < o → DoorCutsNum c o x → DoorPackedTurnsCol c o 1 (x false (β x) + x true (β x)) x := by
  classical
  have get : ∀ x : Bool → Bool → ℝ, ∃ b, (∀ a, c.mask a b = true) ∧ ∀ b', c.mask false b' = true → c.mask true b' = true → x false b + x true b ≤ x false b' + x true b' := fun x => by
    by_cases h : c.mask false (!b₀) = true ∧ c.mask true (!b₀) = true ∧ x false (!b₀) + x true (!b₀) ≤ x false b₀ + x true b₀
    · refine ⟨!b₀, fun a => by cases a; exacts [h.1, h.2.1], fun b' _ _ => ?_⟩
      have := h.2.2
      cases b₀ <;> cases b' <;> simp only [Bool.not_false, Bool.not_true] at * <;> linarith
    · refine ⟨b₀, fun a => by cases a; exacts [h1, h2], fun b' m1 m2 => ?_⟩
      by_cases e : b' = b₀
      · rw [e]
      · have e : b' = !b₀ := doorForced_other e
        rw [e] at m1 m2 ⊢
        by_contra c
        exact h ⟨m1, m2, (not_le.1 c).le⟩
  choose β b1 b2 using get
  refine ⟨β, b1, fun x o0 hx b m1 m2 => ?_⟩
  have := b2 x b m1 m2
  have := (hx _ _ m1).1
  have := (hx _ _ m2).1
  push_cast
  linarith

/-- **What a cut may cost a round trip**, as `DoorForcedRoundCut`; at a turn also twice the cheaper link (`e = 1`).  At an open cut also `DoorPackedTurnsCol`. -/
def DoorPackedTurnsCut (κ : DoorTurnsKind) (o : ℝ) (e : ℕ) (k : (Bool → Bool → ℝ) → ℝ) : Prop :=
  (DoorForcedRoundCut κ o e k ∨ (κ.turns = 1 ∧ e = 1 ∧ ∀ x, k x = 2 * min (κ.leg x false) (κ.leg x true))) ∧ ∀ c, κ = .cut c → ¬ c.Solo → ∀ x, DoorCutsNum c o x → DoorPackedTurnsCol c o e (k x) x

/-- What `e` costs against an offline walk: `e` at a cut with a given port behind it, and `-e` at a turn. -/
def doorPackedTurnsCharge (κ : DoorTurnsKind) (e : ℕ) : ℤ := if κ.turns = 1 then -(e : ℤ) else e

/-- `1` for a cut that fixes the port before it: a single link and a cut `out`; this is `doorForcedGift` from the other end. -/
def doorPackedTurnsAft (κ : DoorTurnsKind) : ℕ := doorForcedGift κ.rev

/-- What `e` costs against a closed tour: nothing at a turn. -/
def doorPackedTurnsPaid (κ : DoorTurnsKind) (e : ℕ) : ℕ := if κ.turns = 1 then 0 else e

variable {N : ℕ} {κ : ℕ → DoorTurnsKind} {l r : ℕ → Bool} {o : ℝ} {X : ℕ → Bool → Bool → ℝ} {i e c : ℕ}

theorem doorPackedTurns_sum {M : Type} [AddCommMonoid M] (φ : DoorTurnsKind → ℕ → M) {E : ℕ → ℕ} (hi : i < N) :
    ∑ j ∈ Finset.Ico i N, φ (κ j) (Function.update E i e j) = φ (κ i) e + ∑ j ∈ Finset.Ico (i + 1) N, φ (κ j) (E j) := by
  rw [Finset.sum_eq_sum_Ico_succ_bot hi, Function.update_self]
  exact congrArg _ (Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (by have := Finset.mem_Ico.1 hj; omega)])

theorem doorPackedTurns_turn_sort {κ : DoorTurnsKind} (h : κ.turns = 1) : DoorForcedFix κ.sort ∧ κ.ones = 0 := by
  cases κ with
  | cut c => simp [DoorTurnsKind.turns] at h
  | into v => exact ⟨Or.inr (Or.inl rfl), rfl⟩
  | out u => exact ⟨Or.inr (Or.inr rfl), rfl⟩

/-- **One cut of a round trip against an offline walk.** -/
theorem doorPackedTurns_cut_odd (T : DoorTurnsSides N κ true l r) (o0 : 0 < o) (hi : i < N) {k : (Bool → Bool → ℝ) → ℝ} {x : Bool → Bool → ℝ} {A : ℝ} (hx : DoorTurnsNum (κ i) o x) (C : DoorPackedTurnsCut (κ i) o e k) (he : e ≤ 1) (h : DoorForcedOdd (κ i) o x (r i) (l (i + 1)) A) :
    k x + (doorForcedMiss (κ i) (r i) (l (i + 1)) : ℝ) * o + (κ i).ones * o ≤ A + o + (doorPackedTurnsCharge (κ i) e : ℝ) * o + 4 / 10000000000 * o := by
  rcases C.1 with C | ⟨ht, rfl, hk⟩
  · have a := doorForced_cut_odd T o0 hi hx C he h
    by_cases ht : (κ i).turns = 1
    · rw [(C.2 ht).1] at a ⊢
      simpa [doorPackedTurnsCharge] using a
    · have := doorThrees_cast o0 ((Nat.mul_le_mul_left e (Nat.sub_le 1 (doorForcedMiss (κ i) (r i) (l (i + 1))))).trans_eq (mul_one e))
      have ce : (doorPackedTurnsCharge (κ i) e : ℝ) = e := by unfold doorPackedTurnsCharge; rw [ite_eq_right ht]; norm_cast
      rw [ce]
      linarith
  · obtain ⟨fx, on⟩ := doorPackedTurns_turn_sort ht
    have low := h.low ht
    have ce : (doorPackedTurnsCharge (κ i) 1 : ℝ) = -1 := by unfold doorPackedTurnsCharge; rw [ite_eq_left ht]; norm_num
    rw [hk, on, doorForced_miss_zero (doorForced_side T hi (Or.inl fx)), ce]
    push_cast; linarith

/-- **One cut of a round trip against a closed tour.** -/
theorem doorPackedTurns_cut_even (o0 : 0 < o) {k : (Bool → Bool → ℝ) → ℝ} {x : Bool → Bool → ℝ} {A : ℝ} (hx : DoorTurnsNum (κ i) o x) (C : DoorPackedTurnsCut (κ i) o e k) (h : DoorForcedEven (κ i) o x A) :
    k x + 2 * ((κ i).ones * o) + (κ i).turns * o ≤ A + (doorPackedTurnsPaid (κ i) e : ℝ) * o + 4 / 10000000000 * o := by
  rcases C.1 with C | ⟨ht, rfl, hk⟩
  · have a := doorForced_cut_even o0 hx C h
    have : doorPackedTurnsPaid (κ i) e = e := by
      unfold doorPackedTurnsPaid
      split_ifs with ht
      exacts [(C.2 ht).1.symm, rfl]
    rwa [this]
  · have a := (h.turn ht).2
    have b := doorTurns_pay_min o0 ((κ i).leg x false) ((κ i).leg x true)
    rw [hk, (doorPackedTurns_turn_sort ht).2, ht, show doorPackedTurnsPaid (κ i) 1 = 0 from ite_eq_left ht]
    push_cast; linarith

/-- **Prices of the cuts for a round trip add up**, without a count of the runs: the given ports, less the gains at turns, are fewer than the single links, and offline's missing links are at most `c` more than the single links. -/
theorem doorPackedTurns_round_row {C : ℕ → (Bool → Bool → ℝ) → ℝ} {E : ℕ → ℕ} (o0 : 0 < o) (first : DoorForcedAft (κ 0).sort) (last : DoorForcedFore (κ (N - 1)).sort) (N0 : 0 < N) (hx : ∀ j < N, DoorTurnsNum (κ j) o (X j)) (hC : ∀ j < N, DoorPackedTurnsCut (κ j) o (E j) (C j) ∧ E j ≤ 1)
    (charge : ∑ j ∈ Finset.Ico 0 N, doorPackedTurnsCharge (κ j) (E j) + 1 ≤ (doorTurnsSum DoorTurnsKind.ones N κ 0 : ℤ)) (paid : ∑ j ∈ Finset.Ico 0 N, doorPackedTurnsPaid (κ j) (E j) + 1 ≤ doorTurnsSum DoorTurnsKind.ones N κ 0 + doorTurnsSum DoorTurnsKind.turns N κ 0)
    (hc : min (doorTurnsSum doorForcedGift N κ 0) (doorTurnsSum doorForcedGift N (doorTurnsBack N κ) 0) ≤ doorTurnsSum DoorTurnsKind.ones N κ 0 + c) : DoorForcedRoundRow N κ o X 1 c (∑ j ∈ Finset.range N, C j (X j)) := by
  have cs : ∑ j ∈ Finset.range N, ((κ j).ones : ℝ) = doorTurnsSum DoorTurnsKind.ones N κ 0 := by unfold doorTurnsSum; rw [Finset.range_eq_Ico]; push_cast; rfl
  have ct : ∑ j ∈ Finset.range N, ((κ j).turns : ℝ) = doorTurnsSum DoorTurnsKind.turns N κ 0 := by unfold doorTurnsSum; rw [Finset.range_eq_Ico]; push_cast; rfl
  refine ⟨?_, fun A l' r' T hA => ?_, fun A hA => ?_⟩
  · have one : ∀ j ∈ Finset.range N, C j (X j) ≤ 9 * o := fun j hj => by
      have hj := Finset.mem_range.1 hj
      rcases (hC j hj).1.1 with h | ⟨ht, -, hk⟩
      · exact doorForced_cut_low o0 (hx j hj) h (hC j hj).2
      · have a := (min_le_left ((κ j).leg (X j) false) ((κ j).leg (X j) true)).trans (doorTurns_leg_num ht (hx j hj) false).2
        unfold fullCutsBand at a
        rw [hk]; linarith
    have := Finset.sum_le_sum one
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    linarith
  · have a := Finset.sum_le_sum fun j (hj : j ∈ Finset.range N) => by
      have hj := Finset.mem_range.1 hj
      exact doorPackedTurns_cut_odd T o0 hj (hx j hj) (hC j hj).1 (hC j hj).2 (hA j hj)
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, cs] at a
    have path := doorForced_path_low (N := N) (κ := κ) (l := l') (r := r') l' N 0 (by omega)
    unfold doorForcedPath at path
    rw [← Finset.range_eq_Ico, Finset.sum_congr rfl fun j _ => by rw [doorThrees_xor]] at path
    have most := (doorPackedTurns_V_ends T first last N0).trans hc
    rw [← Finset.range_eq_Ico] at charge
    have path : (doorForcedV N κ l' r' 0 (l' 0) : ℝ) ≤ ∑ j ∈ Finset.range N, (doorForcedMiss (κ j) (r' j) (l' (j + 1)) : ℝ) := by exact_mod_cast path
    have most : (doorForcedV N κ l' r' 0 (l' 0) : ℝ) ≤ doorTurnsSum DoorTurnsKind.ones N κ 0 + c := by exact_mod_cast most
    have charge : ∑ j ∈ Finset.range N, (doorPackedTurnsCharge (κ j) (E j) : ℝ) + 1 ≤ doorTurnsSum DoorTurnsKind.ones N κ 0 := by exact_mod_cast charge
    have := mul_le_mul_of_nonneg_right (add_le_add (add_le_add path most) charge) o0.le
    push_cast
    linarith
  · have a := Finset.sum_le_sum fun j (hj : j ∈ Finset.range N) => by
      have hj := Finset.mem_range.1 hj
      exact doorPackedTurns_cut_even o0 (hx j hj) (hC j hj).1 (hA j hj)
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, cs, ct] at a
    rw [← Finset.range_eq_Ico] at paid
    have paid := doorThrees_cast o0 paid
    push_cast at paid
    linarith

/-- The cuts that fix the port before them, counted, are no more than the single links and turns; with the cuts that fix the port behind them they are all turns and twice the single links. -/
theorem doorPackedTurns_aft_sum (N : ℕ) (κ : ℕ → DoorTurnsKind) : doorTurnsSum doorPackedTurnsAft N κ 0 + doorTurnsSum doorForcedGift N κ 0 = 2 * doorTurnsSum DoorTurnsKind.ones N κ 0 + doorTurnsSum DoorTurnsKind.turns N κ 0 := by
  unfold doorTurnsSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases κ j with c | v | u
  · cases c <;> rfl
  · rfl
  · rfl

end Account

/-! ## The robot's plans -/

section Plans

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {B : Finset V} {o : ℝ}
variable {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {κ : ℕ → DoorTurnsKind} {l r : ℕ → Bool} {H g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ}

section Row

variable (K : DoorTurnsLinks G lo hi N p q o κ) (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (hB : growthNodes N S ⊆ B)

include K P hB in
/-- **A round trip over a cut `out`, there and back over the cheaper link**, if behind the cut a round trip that comes back to its port is possible from both ports. -/
theorem doorPackedTurns_round_low {C : ℕ → (Bool → Bool → ℝ) → ℝ} {i : ℕ} (hi' : i < N) {u : Bool} (hk : κ i = .out u) (T : ∀ b, DoorCutsRoundTail G B lo hi N S p q l r F R C (i + 1) false b) (x : Bool) :
    DoorCutsRoundTail G B lo hi N S p q l r F R (Function.update C i fun x => 2 * min (x u false) (x u true)) i (l i ^^ r i) x := by
  have br : ∀ b, BranchLink G B (doorInnerPort (p i) (q i) u) (doorInnerPort (p (i + 1)) (q (i + 1)) b) := fun b => doorInner_branch P hB hi' (K.adj i hi' u b (by rw [hk]; simp [DoorTurnsKind.mask]))
  have L : GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) u) (doorInnerPort (p i) (q i) u) (doorInnerTail N S (i + 1)) fun w => 2 * min (doorCutsX p q i w u false) (doorCutsX p q i w u true) + doorCutsRest N p q l r F R C (i + 1) w := by
    unfold DoorCutsRoundTail at T
    refine growth_look (br false).2.1 fun ν => ?_
    have go : ∀ b, doorCutsX p q i ν u b = min (doorCutsX p q i ν u false) (doorCutsX p q i ν u true) → GrowthPlan G B (fun w => GrowthOk G B lo hi w ∧ ∀ e, doorInnerPort (p i) (q i) u ∈ e → w e = ν e) (doorInnerPort (p i) (q i) u) (doorInnerPort (p i) (q i) u) (doorInnerTail N S (i + 1))
        fun w => 2 * min (doorCutsX p q i w u false) (doorCutsX p q i w u true) + doorCutsRest N p q l r F R C (i + 1) w := fun b hb => by
      have t := T b
      rw [Bool.xor_false] at t
      refine (doorInner_detour (br b) t).mono (fun _ h => h.1) subset_rfl fun w hw => ?_
      have e : ∀ b, doorCutsX p q i w u b = doorCutsX p q i ν u b := fun b => hw.2 _ (Sym2.mem_mk_left _ _)
      have e1 : w s(doorInnerPort (p i) (q i) u, doorInnerPort (p (i + 1)) (q (i + 1)) b) = doorCutsX p q i ν u b := e b
      rw [e1, hb, ← e, ← e]
    rcases min_choice (doorCutsX p q i ν u false) (doorCutsX p q i ν u true) with e | e
    exacts [go false e.symm, go true e.symm]
  refine oneSidedNest_insert (doorCuts_go (l := l) (r := r) P hB hi'.le x) L ((P i hi'.le).port u) (fun _ h => doorInner_tail_step h) fun w _ => ?_
  rw [doorCuts_rest_step hi' w]

variable (o0 : 0 < o)

include K P hB o0

/-- **The walk through a whole row**, with any number of turns: at a cut `out` whose run ends with a cut `into` it takes the cheaper link. -/
theorem doorPackedTurns_walk (first : DoorForcedAft (κ 0).sort) (last : DoorForcedFore (κ (N - 1)).sort) (N0 : 0 < N) (hN : p N = q N) (T : DoorTurnsSides N κ true l r) : DoorForcedGood G B lo hi N S p q κ o l r F R 0 (l 0) false 0 0 := by
  have claim : ∀ n i, i + n = N → (doorForcedV N κ l r i false = doorForcedV N κ l r i true ∧ ∀ x, DoorForcedGood G B lo hi N S p q κ o l r F R i x false 1 (doorPackedTurnsLeft N κ i)) ∨
      ¬ DoorPackedTurnsFree N κ i ∧ ∃ c, doorForcedV N κ l r i c + 1 ≤ doorForcedV N κ l r i (!c) ∧ DoorForcedGood G B lo hi N S p q κ o l r F R i c false 0 (doorPackedTurnsLeft N κ i) ∧
        ((DoorForcedPlain N κ i ∧ c = l i) ∨ (doorForcedV N κ l r i (!c) ≤ doorForcedV N κ l r i c + 1 ∧ DoorForcedGood G B lo hi N S p q κ o l r F R i (!c) true 1 (doorPackedTurnsLeft N κ i))) := by
    intro n
    induction n with
    | zero =>
      rintro i rfl
      have z : doorPackedTurnsLeft (i + 0) κ i = -1 := doorPackedTurns_left_free doorPackedTurns_free_last
      refine Or.inl ⟨by simp only [Nat.add_zero, doorForced_V_last], fun x => ⟨fun _ => 0, ?_, fun w _ => ⟨by simp, fun A l' r' _ _ => ?_, fun A _ => ?_⟩⟩⟩
      · have h := doorCuts_go (l := l) (r := r) P hB (Nat.le_add_right i 0) x
        simp only [Nat.add_zero] at *
        rw [doorInner_tail_last]
        rw [← hN, doorInner_port_self, doorInner_port_self] at *
        exact h.mono (fun _ h => h) subset_rfl fun w _ => by simp [doorThreesParts]
      · rw [z]
        simp only [Nat.add_zero] at *
        simp only [doorForcedDue, doorForced_V_last, Finset.Ico_self, Finset.sum_empty]
        simp
      · simp [doorTurnsSum, doorForced_V_last]
    | succ n ih =>
      intro i hin
      have hi' : i < N := by omega
      have st := ih (i + 1) (by omega)
      obtain ⟨t1, t2, t3, t4⟩ := T i hi'
      have get := fun x => doorForced_V_get (κ := κ) (l := l) (r := r) hi' x
      have back : ∀ a : Bool, ((a ^^ (l i ^^ r i)) ^^ (l i ^^ r i)) = a := fun a => doorThrees_xor' _ _
      have flip : ∀ a : Bool, ((!(a ^^ (l i ^^ r i))) ^^ (l i ^^ r i)) = !a := fun a => by cases a <;> cases l i <;> cases r i <;> rfl
      have two : ∀ {a c : Bool}, a ≠ c → a = !c := fun h => doorForced_other h
      by_cases fx : DoorForcedFix (κ i).sort
      · -- behind a single link or a cut `into` the port is given
        have ready : DoorForcedGood G B lo hi N S p q κ o l r F R (i + 1) (l (i + 1)) true 1 0 := by
          rcases st with ⟨-, s⟩ | ⟨nf, c, v1, s, s'⟩
          · by_cases free : DoorPackedTurnsFree N κ (i + 1)
            · have g := s (l (i + 1))
              rw [doorPackedTurns_left_free free] at g
              exact (g.calm o0 fun l' r' T' x => (doorPackedTurns_level (by rcases last with h | h; exacts [Or.inl h, Or.inr (Or.inl h)]) free l' r' T' _ x).le).weak o0 hi' le_rfl (by norm_num) (Or.inr rfl)
            · have g := s (l (i + 1))
              rw [doorPackedTurns_left_tied free] at g
              exact g.weak o0 hi' le_rfl le_rfl (Or.inr rfl)
          · rw [doorPackedTurns_left_tied nf] at s s'
            by_cases h : l (i + 1) = c
            · rw [h]; exact s.weak o0 hi' (Nat.zero_le _) le_rfl (Or.inr rfl)
            · rcases s' with ⟨-, h'⟩ | ⟨-, s'⟩
              · exact absurd h'.symm h
              · rw [two h]; exact s'
        rcases fx with so | so | so
        · -- a single link
          obtain ⟨a, b, hk⟩ := (doorForced_sort _).1 so
          obtain ⟨e1, e2⟩ := t1 a b hk
          rw [Bool.true_and] at e1 e2
          have tied := doorPackedTurns_free_not hi' (Or.inl so)
          rw [doorPackedTurns_left_tied tied]
          refine Or.inr ⟨tied, l i, doorForced_V_aft T hi' (Or.inl so), ?_, Or.inl ⟨⟨i, le_rfl, hi', Or.inl so, fun t t1 t2 => by omega⟩, rfl⟩⟩
          obtain ⟨Z, h1, h2⟩ := doorForced_over K P hB hi' (a := r i) (doorForced_side T hi' (Or.inl (Or.inl so))) ready
          refine doorForced_step P hB hi' fun Y => ⟨_, by rw [doorThrees_xor]; exact h1, fun w hw _ => ?_⟩
          have := (h2 w hw).solo T o0 hi' hk (doorForced_known K P hB hi' hk hw)
          rw [e1, e2]
          exact this
        · -- a cut `into`
          obtain ⟨v, hk⟩ := (doorForced_sort _).2.1 so
          have e := t3 v hk
          rw [Bool.true_and] at e
          have m : ∀ a, (κ i).mask a (l (i + 1)) = true := fun a => by rw [hk, e]; simp [DoorTurnsKind.mask]
          have eq : ∀ {l r : ℕ → Bool}, DoorTurnsSides N κ true l r → ∀ x, doorForcedV N κ l r i x = doorForcedV N κ l r (i + 1) (l (i + 1)) := fun {l' r'} T' x => doorForced_V_fore T' hi' (Or.inr so) x ⟨v, by rw [hk]; simp [DoorTurnsKind.mask]⟩
          rw [doorPackedTurns_left_free ⟨i, le_rfl, hi'.le, Or.inr so, fun j j1 j2 => by omega⟩]
          refine Or.inl ⟨by rw [eq T, eq T], fun x => ?_⟩
          obtain ⟨Z, h1, h2⟩ := doorForced_over K P hB hi' (m (x ^^ (l i ^^ r i))) ready
          refine doorForced_step P hB hi' fun Y => ⟨_, h1, fun w hw _ => ?_⟩
          refine (h2 w hw).turn o0 hi' (by rw [hk]; rfl) (doorTurns_known K P hB hi' hw) ?_ (eq T x).ge (fun l' r' T' => ?_) (by rw [hk]; exact le_rfl)
          · rw [hk, e]
            cases x ^^ (l i ^^ r i)
            exacts [le_max_left _ _, le_max_right _ _]
          · have : doorForcedDue N κ l' r' i false = doorForcedDue N κ l' r' (i + 1) true + 1 := by
              have := eq T' false
              have := eq T' true
              have := eq T' (l' i)
              unfold doorForcedDue
              simp only [Bool.cond_true, Bool.cond_false]; omega
            rw [this]
            push_cast; linarith
        · -- a cut `out`
          obtain ⟨u, hk⟩ := (doorForced_sort _).2.2.1 so
          have e := t4 u hk
          rw [Bool.true_and] at e
          have m : ∀ b, (κ i).mask (r i) b = true := fun b => by rw [hk, e]; simp [DoorTurnsKind.mask]
          have tied := doorPackedTurns_free_not hi' (Or.inr so)
          rw [doorPackedTurns_left_tied tied]
          refine Or.inr ⟨tied, l i, doorForced_V_aft T hi' (Or.inr so), ?_, Or.inl ⟨⟨i, le_rfl, hi', Or.inr so, fun t t1 t2 => by omega⟩, rfl⟩⟩
          have due : ∀ l' r', DoorTurnsSides N κ true l' r' → (doorForcedDue N κ l' r' i false : ℝ) ≤ doorForcedDue N κ l' r' (i + 1) false := fun l' r' T' => by
            have link := fun c => doorForced_V_link (κ := κ) (l := l') (r := r') (x := l' i) (c := c) hi' (by rw [doorThrees_xor, hk, (T' i hi').2.2.2 u hk]; simp [DoorTurnsKind.mask])
            have : doorForcedDue N κ l' r' i false ≤ doorForcedDue N κ l' r' (i + 1) false := by
              have a := link false
              have b := link true
              have c := link (l' (i + 1))
              have m1 : min (doorForcedV N κ l' r' i false) (doorForcedV N κ l' r' i true) ≤ doorForcedV N κ l' r' i (l' i) := by cases l' i; exacts [min_le_left _ _, min_le_right _ _]
              unfold doorForcedDue
              simp only [Bool.cond_false]; omega
            exact_mod_cast this
          by_cases free : DoorPackedTurnsFree N κ (i + 1)
          · -- the run behind ends with a cut `into`: the robot takes the cheaper link
            rcases st with ⟨v0, s⟩ | ⟨nf, -⟩
            swap
            · exact absurd free nf
            refine doorForced_step P hB hi' fun Y => ?_
            obtain ⟨c, hc⟩ : ∃ c, Y u c = min (Y u false) (Y u true) := by
              rcases min_choice (Y u false) (Y u true) with e | e
              exacts [⟨false, e.symm⟩, ⟨true, e.symm⟩]
            have V1 : doorForcedV N κ l r (i + 1) c ≤ doorForcedV N κ l r i (l i) := by
              obtain ⟨d, hd⟩ := get (l i)
              have : doorForcedV N κ l r (i + 1) c = doorForcedV N κ l r (i + 1) d := by cases c <;> cases d <;> simp [v0]
              omega
            obtain ⟨Z, h1, h2⟩ := doorForced_over K P hB hi' (m c) (s c)
            refine ⟨_, by rw [doorThrees_xor]; exact h1, fun w hw eY => ?_⟩
            have ht : (κ i).turns = 1 := by rw [hk]; rfl
            have num := doorTurns_known K P hB hi' hw
            have n1 := (doorTurns_leg_num ht num false).1
            have n2 := (doorTurns_leg_num ht num true).1
            have leg : ∀ a, (κ i).leg (doorCutsX p q i w) a = Y u a := fun a => by rw [hk, eY]; rfl
            rw [leg] at n1 n2
            have low := le_min n1 n2
            have k1 : doorCutsX p q i w (r i) c = min (Y u false) (Y u true) := by rw [eY, e, hc]
            refine (h2 w hw).turn_gain (g := 1) o0 hi' ht num ?_ (Or.inr ?_) V1 (fun l' r' T' => ?_) (by rw [hk]; exact le_rfl)
            · rw [k1, leg, leg]; exact min_le_max
            · rw [k1, leg, leg]; linarith
            · rw [doorPackedTurns_left_free free]
              have := due l' r' T'
              linarith
          obtain ⟨c, low, s⟩ : ∃ c, (∀ d, doorForcedV N κ l r (i + 1) c ≤ doorForcedV N κ l r (i + 1) d) ∧ DoorForcedGood G B lo hi N S p q κ o l r F R (i + 1) c false 1 (0) := by
            rw [doorPackedTurns_left_tied free] at st
            rcases st with ⟨v0, s⟩ | ⟨-, c, v1, s, -⟩
            · exact ⟨false, fun d => by cases d; exacts [le_rfl, v0.le], s _⟩
            · refine ⟨c, fun d => ?_, s.weak o0 hi' (Nat.zero_le _) le_rfl (Or.inl rfl)⟩
              by_cases h : d = c
              · rw [h]
              · rw [two h]; omega
          have V1 : doorForcedV N κ l r (i + 1) c ≤ doorForcedV N κ l r i (l i) := by
            obtain ⟨d, hd⟩ := get (l i)
            have := low d
            omega
          obtain ⟨Z, h1, h2⟩ := doorForced_over K P hB hi' (m c) s
          refine doorForced_step P hB hi' fun Y => ⟨_, by rw [doorThrees_xor]; exact h1, fun w hw _ => ?_⟩
          refine (h2 w hw).turn o0 hi' (by rw [hk]; rfl) (doorTurns_known K P hB hi' hw) ?_ V1 (fun l' r' T' => ?_) (by rw [hk]; exact le_rfl)
          · rw [hk, e]
            cases c
            exacts [le_max_left _ _, le_max_right _ _]
          · have := due l' r' T'
            linarith
      · -- an open cut
        obtain ⟨γ, hκ, hs⟩ := doorForced_open fx
        have same := doorPackedTurns_free_open hi' fx
        have left : doorPackedTurnsLeft N κ i ≤ doorPackedTurnsLeft N κ (i + 1) := by
          by_cases f : DoorPackedTurnsFree N κ (i + 1)
          · rw [doorPackedTurns_left_free f, doorPackedTurns_left_free (same.2 f)]
          · rw [doorPackedTurns_left_tied f, doorPackedTurns_left_tied fun h => f (same.1 h)]
        have near := fun x c => doorForced_V_near (l := l) (r := r) hi' hκ hs x c
        have link := fun {x c : Bool} (m : γ.mask (x ^^ (l i ^^ r i)) c = true) => doorForced_V_link (κ := κ) (l := l) (r := r) (x := x) (c := c) hi' (by rw [hκ]; exact m)
        have forced : ∀ {y c}, γ.mask y c = true → ∀ Y, DoorCutsNum γ o Y → DoorCutsWalkOk γ False o (1 : ℕ) 0 (Y y c) Y := fun {y c} m Y hY => by
          have f := doorCuts_walk_forced hY o0 not_false
          have le := (hY _ _ m).2
          rw [Nat.cast_one]
          exact ⟨fun a b m => le.trans (f.link a b m), fun s m1 m2 => by have := f.both s m1 m2; linarith, fun h => h.elim⟩
        rcases st with ⟨v0, s⟩ | ⟨nf, c, v1, s1, s2⟩
        · -- the robot may go on from both ports behind the cut
          have s := fun x => (s x).weak o0 hi' le_rfl left (Or.inl rfl)
          have v0' : ∀ c c', doorForcedV N κ l r (i + 1) c = doorForcedV N κ l r (i + 1) c' := fun c c' => by cases c <;> cases c' <;> simp [v0]
          have eq : ∀ x c, doorForcedV N κ l r i x = doorForcedV N κ l r (i + 1) c := doorForced_V_same hi' hκ hs v0'
          exact Or.inl ⟨by rw [eq _ false, eq _ false], fun x => .least K P hB o0 hi' hκ hs (fun c => (eq x c).ge) s⟩
        · have nf : ¬ DoorPackedTurnsFree N κ i := fun h => nf (same.1 h)
          have s1 := s1.weak o0 hi' le_rfl left (Or.inl rfl)
          have s2 : (DoorForcedPlain N κ (i + 1) ∧ c = l (i + 1)) ∨ (doorForcedV N κ l r (i + 1) (!c) ≤ doorForcedV N κ l r (i + 1) c + 1 ∧ DoorForcedGood G B lo hi N S p q κ o l r F R (i + 1) (!c) true 1 (doorPackedTurnsLeft N κ i)) :=
            s2.imp id fun h => ⟨h.1, h.2.weak o0 hi' le_rfl left (Or.inl rfl)⟩
          have least : ∀ d, doorForcedV N κ l r (i + 1) c ≤ doorForcedV N κ l r (i + 1) d := fun d => by
            by_cases h : d = c
            · rw [h]
            · rw [two h]; omega
          have low : ∀ x, doorForcedV N κ l r (i + 1) c ≤ doorForcedV N κ l r i x := fun x => by
            obtain ⟨d, hd⟩ := get x
            have := least d
            omega
          -- one arrival port, reached from both ports
          have both : (∀ y, γ.mask y c = true) → doorForcedV N κ l r i false = doorForcedV N κ l r i true ∧ ∀ x, DoorForcedGood G B lo hi N S p q κ o l r F R i x false 1 (doorPackedTurnsLeft N κ i) := fun all => by
            have eq : ∀ x, doorForcedV N κ l r i x = doorForcedV N κ l r (i + 1) c := fun x => le_antisymm (link (all _)) (low x)
            exact ⟨by rw [eq, eq], fun x => .link K P hB o0 (e₁ := 1) (e := 0) hi' hκ hs (all _) (forced (all _)) (low x) le_rfl (fun h => absurd h (by decide)) s1⟩
          rcases (doorCuts_kinds γ).resolve_left hs with rfl | rfl | ⟨u, v, rfl⟩
          · -- a pair
            have m : ∀ a, DoorCutsKind.pair.mask a a = true := fun a => by simp [DoorCutsKind.mask]
            have W : ∀ a : Bool, ∀ Y, DoorCutsNum .pair o Y → DoorCutsWalkOk .pair False o (0 : ℕ) 0 (Y a a) Y := fun a Y hY => by
              have := doorThrees_walk_port hs hY o0 a
              rw [show doorCutsLow .pair Y a = Y a a by cases a <;> simp [doorCutsLow, DoorCutsKind.mask]] at this
              rwa [Nat.cast_zero]
            have nt : ¬ DoorCutsKind.pair.Tri := fun ⟨u, v, h⟩ => by cases h
            have g1 : doorForcedV N κ l r i (c ^^ (l i ^^ r i)) = doorForcedV N κ l r (i + 1) c := le_antisymm (link (by rw [back]; exact m c)) (low _)
            have g2 : doorForcedV N κ l r (i + 1) c + 1 ≤ doorForcedV N κ l r i (!(c ^^ (l i ^^ r i))) := by
              obtain ⟨d, hd⟩ := get (!(c ^^ (l i ^^ r i)))
              rw [flip, hκ] at hd
              by_cases h : d = c
              · rw [h, show doorForcedMiss (.cut .pair) (!c) c = 1 by cases c <;> decide] at hd
                omega
              · rw [two h] at hd; omega
            have g3 : doorForcedV N κ l r i (!(c ^^ (l i ^^ r i))) ≤ doorForcedV N κ l r (i + 1) c + 1 := by
              have := near (!(c ^^ (l i ^^ r i))) c
              omega
            refine Or.inr ⟨nf, c ^^ (l i ^^ r i), by rw [g1]; exact g2, ?_, ?_⟩
            · refine .link K P hB o0 (e₁ := 0) (e := 0) (c := c) hi' hκ hs (by rw [back]; exact m c) (by rw [back]; exact W c) (low _) le_rfl (fun h => absurd h (by decide)) s1
            · rcases s2 with ⟨pl, e⟩ | ⟨v2, s2⟩
              · refine Or.inl ⟨pl.step hκ, ?_⟩
                rw [e, ← t2 hκ]
                cases l i <;> cases r i <;> rfl
              · refine Or.inr ⟨by rw [g1]; exact g3, ?_⟩
                exact .link K P hB o0 (e₁ := 0) (e := 1) (c := !c) hi' hκ hs (by rw [flip]; exact m _) (by rw [flip]; exact W _) (by omega) le_rfl (fun _ => nt) s2
          · exact Or.inl (both fun y => rfl)
          · by_cases hc : c = v
            · -- the port behind the cut that has one link only
              subst hc
              have m : (DoorCutsKind.three u c).mask (!u) c = true := by simp [DoorCutsKind.mask]
              have g1 : doorForcedV N κ l r i ((!u) ^^ (l i ^^ r i)) = doorForcedV N κ l r (i + 1) c := le_antisymm (link (by rw [back]; exact m)) (low _)
              have fl : (!((!u) ^^ (l i ^^ r i))) = (u ^^ (l i ^^ r i)) := by cases u <;> cases l i <;> cases r i <;> rfl
              have g2 : doorForcedV N κ l r (i + 1) c + 1 ≤ doorForcedV N κ l r i (u ^^ (l i ^^ r i)) := by
                obtain ⟨d, hd⟩ := get (u ^^ (l i ^^ r i))
                rw [back, hκ] at hd
                by_cases h : d = c
                · rw [h, show doorForcedMiss (.cut (.three u c)) u c = 1 by cases u <;> cases c <;> decide] at hd
                  omega
                · rw [two h] at hd; omega
              have g3 := near (u ^^ (l i ^^ r i)) c
              refine Or.inr ⟨nf, (!u) ^^ (l i ^^ r i), by rw [fl, g1]; exact g2, ?_, Or.inr ⟨by rw [fl, g1]; omega, ?_⟩⟩
              · refine .link K P hB o0 (e₁ := 0) (e := 0) (c := c) hi' hκ hs (by rw [back]; exact m) (fun Y hY => ?_) (low _) le_rfl (fun h => absurd h (by decide)) s1
                rw [back, Nat.cast_zero]
                exact doorThrees_walk_unique hY o0 m (by cases c <;> simp)
              · rw [fl]
                refine .detour K P hB o0 hi' hκ (back u) g2 s1 (s2.imp And.left fun h => ⟨by omega, h.2⟩)
            · exact Or.inl (both fun y => by simp [DoorCutsKind.mask, hc])
  have v := doorForced_V_aft T N0 first
  rcases claim N 0 (by omega) with ⟨e, -⟩ | ⟨nf, c, v1, s1, s2⟩
  · cases h : l 0 <;> rw [h] at v <;> simp only [Bool.not_false, Bool.not_true] at v <;> omega
  · by_cases h : l 0 = c
    · rw [doorPackedTurns_left_tied nf] at s1; rwa [h]
    · have : l 0 = !c := doorForced_other h
      rw [this, Bool.not_not] at v
      omega

/-- **The round trip through a whole row**: a given port costs `o` more, but not in a run that ends with a cut `into`; and at a cut `out` with both types of round trips behind it the robot goes there and back over the cheaper link. -/
theorem doorPackedTurns_round (first : DoorForcedAft (κ 0).sort) (N0 : 0 < N) (hN : p N = q N) (T : DoorTurnsSides N κ false l r) :
    ∃ (C : ℕ → (Bool → Bool → ℝ) → ℝ) (E : ℕ → ℕ), (∀ j < N, DoorPackedTurnsCut (κ j) o (E j) (C j) ∧ E j ≤ 1) ∧ ∑ j ∈ Finset.Ico 0 N, doorPackedTurnsCharge (κ j) (E j) + 1 ≤ (doorTurnsSum DoorTurnsKind.ones N κ 0 : ℤ) ∧ (∑ j ∈ Finset.Ico 0 N, doorPackedTurnsPaid (κ j) (E j) + 1 ≤ doorTurnsSum doorPackedTurnsAft N κ 0 ∧ (2 ≤ N → (κ (N - 2)).sort = .out → (κ (N - 1)).sort = .one → ∑ j ∈ Finset.Ico 0 N, doorPackedTurnsPaid (κ j) (E j) + 2 ≤ doorTurnsSum doorPackedTurnsAft N κ 0)) ∧
      ∃ t, ∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R C 0 t x := by
  classical
  -- a cut `out` just before a single link at the end is a run without cuts, so one given port less is needed
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = if 2 ≤ N ∧ (κ (N - 2)).sort = .out ∧ (κ (N - 1)).sort = .one then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℕ, ∀ i, M i = if i + 1 < N then m else 0 := ⟨_, fun _ => rfl⟩
  have claim : ∀ n i, i + n = N → ∃ (C : ℕ → (Bool → Bool → ℝ) → ℝ) (E : ℕ → ℕ), (∀ j, i ≤ j → j < N → DoorPackedTurnsCut (κ j) o (E j) (C j) ∧ E j ≤ 1) ∧
      ((∑ j ∈ Finset.Ico i N, doorPackedTurnsCharge (κ j) (E j) ≤ (doorTurnsSum DoorTurnsKind.ones N κ i : ℤ) ∧ ∑ j ∈ Finset.Ico i N, doorPackedTurnsPaid (κ j) (E j) + M i ≤ doorTurnsSum doorPackedTurnsAft N κ i ∧ (i = N ∨ ¬ DoorForcedAft (κ i).sort) ∧ ∀ t x, DoorCutsRoundTail G B lo hi N S p q l r F R C i t x) ∨
        (∑ j ∈ Finset.Ico i N, doorPackedTurnsCharge (κ j) (E j) + 1 ≤ (doorTurnsSum DoorTurnsKind.ones N κ i : ℤ) ∧ ∑ j ∈ Finset.Ico i N, doorPackedTurnsPaid (κ j) (E j) + M i + 1 ≤ doorTurnsSum doorPackedTurnsAft N κ i ∧ ∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R C i (l i) x)) := by
    intro n
    induction n with
    | zero =>
      rintro i rfl
      refine ⟨fun _ _ => 0, fun _ => 0, fun j h1 h2 => by omega, Or.inl ⟨by simp, by simp [hM], Or.inl rfl, fun t x => ?_⟩⟩
      have h := doorCuts_go (l := l) (r := r) P hB (Nat.le_add_right i 0) x
      simp only [Nat.add_zero] at *
      unfold DoorCutsRoundTail
      rw [doorInner_tail_last]
      rw [← hN, doorInner_port_self, doorInner_port_self] at *
      exact h.mono (fun _ h => h) subset_rfl fun w _ => by simp [doorCutsRest]
    | succ n ih =>
      intro i hin
      have hi' : i < N := by omega
      obtain ⟨C, E, ok, st⟩ := ih (i + 1) (by omega)
      obtain ⟨t1, t2, t3, t4⟩ := T i hi'
      have types : ∀ t : Bool, t = (l i ^^ r i) ∨ t = !(l i ^^ r i) := fun t => by cases t <;> cases l i <;> cases r i <;> simp
      have some : ∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R C (i + 1) (l (i + 1)) x := by
        rcases st with ⟨-, -, -, s⟩ | ⟨-, -, s⟩
        exacts [s _, s]
      have most : ∑ j ∈ Finset.Ico (i + 1) N, doorPackedTurnsCharge (κ j) (E j) ≤ (doorTurnsSum DoorTurnsKind.ones N κ (i + 1) : ℤ) ∧ ∑ j ∈ Finset.Ico (i + 1) N, doorPackedTurnsPaid (κ j) (E j) + M (i + 1) ≤ doorTurnsSum doorPackedTurnsAft N κ (i + 1) := by
        rcases st with ⟨a, b, -⟩ | ⟨a, b, -⟩ <;> constructor <;> omega
      have sums : ∀ e, ∑ j ∈ Finset.Ico i N, doorPackedTurnsCharge (κ j) (Function.update E i e j) = doorPackedTurnsCharge (κ i) e + ∑ j ∈ Finset.Ico (i + 1) N, doorPackedTurnsCharge (κ j) (E j) ∧
          ∑ j ∈ Finset.Ico i N, doorPackedTurnsPaid (κ j) (Function.update E i e j) = doorPackedTurnsPaid (κ i) e + ∑ j ∈ Finset.Ico (i + 1) N, doorPackedTurnsPaid (κ j) (E j) := fun e => ⟨doorPackedTurns_sum _ hi', doorPackedTurns_sum _ hi'⟩
      have so := doorTurns_sum_step (κ := κ) DoorTurnsKind.ones hi'
      have st' := doorTurns_sum_step (κ := κ) doorPackedTurnsAft hi'
      have Mi := hM i
      have Mi' := hM (i + 1)
      have same : (κ i).sort ≠ .out → M i = M (i + 1) := fun h => by
        rw [Mi, Mi']
        by_cases c : i + 1 + 1 < N
        · rw [ite_eq_left c, ite_eq_left (by omega)]
        · rw [ite_eq_right c]
          split_ifs with c'
          · rw [hm]
            exact ite_eq_right fun h' => h (by rw [show i = N - 2 by omega]; exact h'.2.1)
          · rfl
      have jump : M i = M (i + 1) ∨ (M i = 1 ∧ M (i + 1) = 0 ∧ i + 1 < N ∧ (κ (i + 1)).sort = .one) := by
        rw [Mi, Mi']
        by_cases c : i + 1 + 1 < N
        · rw [ite_eq_left c, ite_eq_left (by omega)]; exact Or.inl rfl
        · rw [ite_eq_right c]
          split_ifs with c'
          · rw [hm]
            split_ifs with h
            · exact Or.inr ⟨rfl, rfl, c', by rw [show i + 1 = N - 1 by omega]; exact h.2.2⟩
            · exact Or.inl rfl
          · exact Or.inl rfl
      have vac : ∀ {e : ℕ} {k : (Bool → Bool → ℝ) → ℝ}, DoorForcedFix (κ i).sort → ∀ c, κ i = .cut c → ¬ c.Solo → ∀ x, DoorCutsNum c o x → DoorPackedTurnsCol c o e (k x) x := fun h c hc hs => by
        rw [hc] at h
        cases c with
        | one a b => exact absurd ⟨a, b, rfl⟩ hs
        | _ => simp [DoorForcedFix, DoorTurnsKind.sort] at h
      have add := fun {e : ℕ} {k : (Bool → Bool → ℝ) → ℝ} (h : (DoorForcedRoundCut (κ i) o e k ∨ ((κ i).turns = 1 ∧ e = 1 ∧ ∀ x, k x = 2 * min ((κ i).leg x false) ((κ i).leg x true))) ∧ e ≤ 1) (h' : ∀ c, κ i = .cut c → ¬ c.Solo → ∀ x, DoorCutsNum c o x → DoorPackedTurnsCol c o e (k x) x) =>
        (doorCuts_extend (Φ := fun j e k => DoorPackedTurnsCut (κ j) o e k ∧ e ≤ 1) hi' ok ⟨⟨h.1, h'⟩, h.2⟩).1
      cases hk : κ i with
      | into v =>
        have same := same (by rw [hk]; simp [DoorTurnsKind.sort])
        have e := t3 v hk
        rw [Bool.false_and] at e
        rw [e] at some
        exact ⟨_, _, add (e := 0) (k := fun x => doorTurnsPay o (x false v) (x true v)) ⟨Or.inl (by rw [hk]; exact ⟨fun c h => (by cases h), fun _ => ⟨rfl, fun _ => rfl⟩⟩), Nat.zero_le _⟩ (vac (by rw [hk]; simp [DoorForcedFix, DoorTurnsKind.sort])), Or.inl ⟨by rw [(sums 0).1, show doorPackedTurnsCharge (κ i) 0 = 0 by rw [hk]; simp [doorPackedTurnsCharge, DoorTurnsKind.turns]]; rw [hk] at so st'; simp only [DoorTurnsKind.ones, doorPackedTurnsAft, DoorTurnsKind.rev, doorForcedGift] at so st'; omega, by rw [(sums 0).2, show doorPackedTurnsPaid (κ i) 0 = 0 by rw [hk]; simp [doorPackedTurnsPaid, DoorTurnsKind.turns]]; rw [hk] at so st'; simp only [DoorTurnsKind.ones, doorPackedTurnsAft, DoorTurnsKind.rev, doorForcedGift] at so st'; omega, Or.inr (by simp [DoorForcedAft, DoorTurnsKind.sort]), fun t x => doorTurns_round_into K P hB o0 hi' hk (some v) t x⟩⟩
      | out u =>
        have e := t4 u hk
        rw [Bool.false_and] at e
        rcases st with ⟨a1, a2, a3, s⟩ | ⟨a1, a2, s⟩
        · have jump : M i = M (i + 1) := jump.resolve_right fun h => a3.elim (fun e => by omega) fun e => e (Or.inl h.2.2.2)
          -- both types behind the cut: there and back over the cheaper link
          refine ⟨_, _, add (e := 1) (k := fun x => 2 * min (x u false) (x u true)) ⟨Or.inr (by rw [hk]; exact ⟨rfl, rfl, fun _ => rfl⟩), le_rfl⟩ (vac (by rw [hk]; simp [DoorForcedFix, DoorTurnsKind.sort])), Or.inr ⟨by rw [(sums 1).1, show doorPackedTurnsCharge (κ i) 1 = -1 by rw [hk]; simp [doorPackedTurnsCharge, DoorTurnsKind.turns]]; rw [hk] at so st'; simp only [DoorTurnsKind.ones, doorPackedTurnsAft, DoorTurnsKind.rev, doorForcedGift] at so st'; omega, by rw [(sums 1).2, show doorPackedTurnsPaid (κ i) 1 = 0 by rw [hk]; simp [doorPackedTurnsPaid, DoorTurnsKind.turns]]; rw [hk] at so st'; simp only [DoorTurnsKind.ones, doorPackedTurnsAft, DoorTurnsKind.rev, doorForcedGift] at so st'; omega, fun x => ?_⟩⟩
          have := doorPackedTurns_round_low K P hB hi' hk (s false) x
          rwa [e, Bool.xor_false] at this
        · -- only one type
          refine ⟨_, _, add (e := 0) (k := fun x => doorTurnsPay o (x u false) (x u true)) ⟨Or.inl (by rw [hk]; exact ⟨fun c h => (by cases h), fun _ => ⟨rfl, fun _ => rfl⟩⟩), Nat.zero_le _⟩ (vac (by rw [hk]; simp [DoorForcedFix, DoorTurnsKind.sort])), Or.inr ⟨by rw [(sums 0).1, show doorPackedTurnsCharge (κ i) 0 = 0 by rw [hk]; simp [doorPackedTurnsCharge, DoorTurnsKind.turns]]; rw [hk] at so st'; simp only [DoorTurnsKind.ones, doorPackedTurnsAft, DoorTurnsKind.rev, doorForcedGift] at so st'; omega, by rw [(sums 0).2, show doorPackedTurnsPaid (κ i) 0 = 0 by rw [hk]; simp [doorPackedTurnsPaid, DoorTurnsKind.turns]]; rw [hk] at so st'; simp only [DoorTurnsKind.ones, doorPackedTurnsAft, DoorTurnsKind.rev, doorForcedGift] at so st'; omega, fun x => ?_⟩⟩
          have := doorTurns_round_out K P hB o0 hi' hk some x
          rwa [e, Bool.xor_false] at this
      | cut c =>
        have K' := K.pick false
        have hm : ∀ a b, ((fun i => (κ i).pick false) i).mask a b = c.mask a b := fun a b => by simp only [hk]; rfl
        by_cases hs : c.Solo
        · obtain ⟨a, b, rfl⟩ := hs
          obtain ⟨e1, e2⟩ := t1 a b hk
          have same := same (by rw [hk]; simp [DoorTurnsKind.sort])
          rw [Bool.false_and] at e1 e2
          rw [e2] at some
          refine ⟨_, _, add (e := 0) (k := fun x => 2 * x a b) ⟨Or.inl (by rw [hk]; exact ⟨fun c h => (by cases h; exact ⟨fun a' b' h => (by cases h; exact ⟨rfl, fun _ => rfl⟩), fun h => absurd ⟨a, b, rfl⟩ h⟩), fun h => absurd h (by simp [DoorTurnsKind.turns])⟩), Nat.zero_le _⟩ (vac (by rw [hk]; simp [DoorForcedFix, DoorTurnsKind.sort])),
            Or.inr ⟨by rw [(sums 0).1, show doorPackedTurnsCharge (κ i) 0 = 0 by rw [hk]; simp [doorPackedTurnsCharge, DoorTurnsKind.turns]]; rw [hk] at so st'; simp only [DoorTurnsKind.ones, doorPackedTurnsAft, DoorTurnsKind.rev, DoorCutsKind.rev, doorForcedGift] at so st'; omega, by rw [(sums 0).2, show doorPackedTurnsPaid (κ i) 0 = 0 by rw [hk]; simp [doorPackedTurnsPaid, DoorTurnsKind.turns]]; rw [hk] at so st'; simp only [DoorTurnsKind.ones, doorPackedTurnsAft, DoorTurnsKind.rev, DoorCutsKind.rev, doorForcedGift] at so st'; omega, fun x => ?_⟩⟩
          have m : ((fun i => (κ i).pick false) i).mask a b = true := by rw [hm]; simp [DoorCutsKind.mask]
          have := doorCuts_round_step_at K' P hB hi' m m (by rw [Bool.xor_self]; exact some b) (k := fun x => 2 * x a b) (fun X => by linarith) x
          rwa [e1, Bool.xor_false] at this
        · -- with a choice of the port behind the cut
          have no : (κ i).ones = 0 := doorForced_ones hk hs
          have nt : (κ i).turns = 0 := by rw [hk]; rfl
          have open_ : (κ i).sort ≠ .out ∧ ¬ DoorForcedAft (κ i).sort ∧ doorPackedTurnsAft (κ i) = 0 := by
            rw [hk]
            cases c with
            | one a b => exact absurd ⟨a, b, rfl⟩ hs
            | _ => simp [DoorTurnsKind.sort, DoorForcedAft, doorPackedTurnsAft, DoorTurnsKind.rev, DoorCutsKind.rev, doorForcedGift]
          have same := same open_.1
          have ng := open_.2.2
          have paid : ∀ x, DoorCutsNum c o x → ∀ e, DoorPackedTurnsCol c o e (doorCutsPay c o x) x := fun x hx e => doorPackedTurns_col_pay e o0 hx
          have free' : ∀ c', κ i = .cut c' → ¬ c'.Solo → ∀ x, DoorCutsNum c' o x → DoorPackedTurnsCol c' o 0 (doorCutsPay c o x) x := fun c' h' _ x hx => by
            rw [hk] at h'; cases h'; exact paid x hx 0
          have ch : ∀ e : ℕ, doorPackedTurnsCharge (κ i) e = e ∧ doorPackedTurnsPaid (κ i) e = e := fun e => by unfold doorPackedTurnsCharge doorPackedTurnsPaid; rw [nt]; simp
          have hck : (fun i => (κ i).pick false) i = c := by simp only [hk]; rfl
          have hs' : ¬ ((fun i => (κ i).pick false) i).Solo := by rw [hck]; exact hs
          have made : ∀ {e : ℕ} {k : (Bool → Bool → ℝ) → ℝ}, (∀ x, DoorCutsNum c o x → DoorCutsRoundOk c (1 ≤ e) o e (k x) x) → DoorForcedRoundCut (κ i) o e k := fun h => by
            rw [hk]; exact ⟨fun c' h' => (by cases h'; exact ⟨fun a b h => absurd ⟨a, b, h⟩ hs, fun _ => h⟩), fun h => absurd h (by simp [DoorTurnsKind.turns])⟩
          have free : DoorForcedRoundCut (κ i) o 0 (doorCutsPay c o) := made fun x hx => doorCuts_pay_ok hs hx o0 (Nat.cast_nonneg _) fun h => absurd h (by omega)
          have low : ∀ {k : (Bool → Bool → ℝ) → ℝ}, (∀ X, doorCutsPay c o X ≤ k X) → (∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R C (i + 1) false x) → ∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R (Function.update C i k) i (l i ^^ r i) x := fun hk h x =>
            doorCuts_round_step_low K' P hB o0 hi' hs' h (fun X => by rw [show (κ i).pick false = c from hck]; exact (le_max_left _ _).trans (hk X)) x
          have sum : ∀ (X : Bool → Bool → ℝ) (a : Bool), doorCutsLow c X a + doorCutsLow c X (!a) ≤ doorCutsPay c o X := fun X a => by
            refine le_trans (le_of_eq ?_) (le_max_right _ _)
            cases a
            exacts [rfl, add_comm _ _]
          rcases st with ⟨a1, a2, -, s2⟩ | ⟨a1, a2, s2⟩
          · refine ⟨_, _, add ⟨Or.inl free, Nat.zero_le _⟩ free', Or.inl ⟨by rw [(sums 0).1, (ch 0).1]; push_cast; omega, by rw [(sums 0).2, (ch 0).2]; omega, Or.inr (hk ▸ open_.2.1), fun t x => ?_⟩⟩
            rcases types t with rfl | rfl
            · exact low (fun _ => le_rfl) (s2 _) x
            · refine doorCuts_round_step_two K' P hB hi' (fun X a => ?_) x
              obtain ⟨b, m, hb⟩ := doorCuts_low_get hs X a
              obtain ⟨b', m', hb'⟩ := doorCuts_low_get hs X !a
              exact ⟨b, b', by rw [hm]; exact m, by rw [hm]; exact m', s2 _ _, by rw [hb, hb']; exact sum X a⟩
          · rcases (doorCuts_kinds c).resolve_left hs with rfl | hc
            · refine ⟨_, _, add ⟨Or.inl free, Nat.zero_le _⟩ free', Or.inr ⟨by rw [(sums 0).1, (ch 0).1]; push_cast; omega, by rw [(sums 0).2, (ch 0).2]; omega, ?_⟩⟩
              rw [← t2 hk] at s2
              cases hr : r i
              · rw [hr] at s2
                have := low (fun _ => le_rfl) s2
                rwa [hr, Bool.xor_false] at this
              · rw [hr] at s2
                have : ∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R (Function.update C i (doorCutsPay .pair o)) i (!(l i ^^ r i)) x := doorCuts_round_step_two K' P hB hi' fun X a => by
                  refine ⟨a, !a, by rw [hm]; simp [DoorCutsKind.mask], by rw [hm]; simp [DoorCutsKind.mask], by rw [show (a ^^ !a) = true by cases a <;> rfl]; exact s2 a, ?_⟩
                  have low : ∀ a, X a a = doorCutsLow .pair X a := fun a => by cases a <;> simp [doorCutsLow, DoorCutsKind.mask]
                  rw [low, low]; exact sum X a
                rw [hr] at this
                simpa using this
            · -- the port behind the cut is given: both types of round trips
              have row : ∃ a, c.mask a false = true ∧ c.mask a true = true := by
                rcases hc with rfl | ⟨u, v, rfl⟩
                · exact ⟨false, rfl, rfl⟩
                · exact ⟨!u, by simp [DoorCutsKind.mask], by simp [DoorCutsKind.mask]⟩
              have col : ∃ b, c.mask false b = true ∧ c.mask true b = true := by
                rcases hc with rfl | ⟨u, v, rfl⟩
                · exact ⟨false, rfl, rfl⟩
                · exact ⟨!v, by simp [DoorCutsKind.mask], by simp [DoorCutsKind.mask]⟩
              obtain ⟨k, ⟨h0, h3⟩, h1, h2⟩ : ∃ k : (Bool → Bool → ℝ) → ℝ, ((∀ x, DoorCutsNum c o x → DoorCutsRoundOk c (1 ≤ 1) o 1 (k x) x) ∧ ∀ x, DoorCutsNum c o x → DoorPackedTurnsCol c o 1 (k x) x) ∧ (∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R (Function.update C i k) i (l i ^^ r i) x) ∧
                  ∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R (Function.update C i k) i (!(l i ^^ r i)) x := by
                obtain ⟨a, a1, a2⟩ := row
                obtain ⟨b₀, b1, b2⟩ := col
                obtain ⟨β, m, best⟩ := doorPackedTurns_col_best o b1 b2
                cases hl : l (i + 1)
                · rw [hl] at s2
                  refine ⟨fun x => max (doorCutsPay c o x) (x false (β x) + x true (β x)), ⟨fun x hx => (doorCuts_pay_ok hs hx o0 zero_le_one fun _ => le_rfl).max (doorCuts_round_col hx o0 (m x false) (m x true)), fun x hx => (paid x hx 1).max (best x o0 hx)⟩,
                    low (fun X => le_max_left _ _) s2, doorCuts_round_step_two K' P hB hi' fun X d => ?_⟩
                  refine ⟨β X, β X, by rw [hm]; exact m _ _, by rw [hm]; exact m _ _, by rw [Bool.xor_self]; exact s2 _, le_trans (le_of_eq ?_) (le_max_right _ _)⟩
                  cases d
                  exacts [rfl, add_comm _ _]
                · rw [hl] at s2
                  refine ⟨fun x => max (x a false + x a true) (doorCutsCross c x), ⟨fun x hx => (doorCuts_round_row hx o0 a1 a2).max (doorCuts_round_cross hs hx o0), fun x hx => (doorPackedTurns_col_row o0 hx a1 a2).max (doorPackedTurns_col_cross hs o0 hx)⟩,
                    doorCuts_round_step_at K' P hB hi' (b := false) (b' := true) (by rw [hm]; exact a1) (by rw [hm]; exact a2) (s2 false) fun X => le_max_left _ _, doorCuts_round_step_two K' P hB hi' fun X d => ?_⟩
                  obtain ⟨s, m1, m2, h⟩ := doorCuts_cross_get hs X d
                  exact ⟨s, !s, by rw [hm]; exact m1, by rw [hm]; exact m2, by rw [show (s ^^ !s) = true by cases s <;> rfl]; exact s2 s, h.trans (le_max_right _ _)⟩
              refine ⟨_, _, add (e := 1) (k := k) ⟨Or.inl (made fun x hx => by rw [Nat.cast_one]; exact h0 x hx), le_rfl⟩ (fun c' h' _ x hx => by rw [hk] at h'; cases h'; exact h3 x hx), Or.inl ⟨by rw [(sums 1).1, (ch 1).1]; push_cast; omega, by rw [(sums 1).2, (ch 1).2]; omega, Or.inr (hk ▸ open_.2.1), fun t x => ?_⟩⟩
              rcases types t with rfl | rfl
              exacts [h1 x, h2 x]
  obtain ⟨C, E, ok, st⟩ := claim N 0 (by omega)
  refine ⟨C, E, fun j hj => ok j (Nat.zero_le _) hj, ?_⟩
  rcases st with ⟨-, -, h, -⟩ | ⟨a, b, s⟩
  · exact (h.elim (fun h => by omega) fun h => h first).elim
  · refine ⟨a, ⟨by omega, fun N2 h1 h2 => ?_⟩, _, s⟩
    have : M 0 = 1 := by rw [hM, ite_eq_left (by omega), hm, ite_eq_left ⟨N2, h1, h2⟩]
    omega

end Row

/-- **The plans from the first part**, for any row that begins with a single link or a cut `out` and ends with a single link or a cut `into`. -/
theorem doorPackedTurns_half {c : ℕ} {l' r' : ℕ → Bool} (K : DoorTurnsLinks G lo hi N p q o κ) (first : DoorForcedAft (κ 0).sort) (last : DoorForcedFore (κ (N - 1)).sort) (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (o0 : 0 < o)
    (hc : doorTurnsSum DoorTurnsKind.ones N κ 0 + c = min (doorTurnsSum doorForcedGift N κ 0) (doorTurnsSum doorForcedGift N (doorTurnsBack N κ) 0)) (N0 : 0 < N) (h0 : p 0 = q 0) (hN : p N = q N) (T : DoorTurnsSides N κ true l r) (T' : DoorTurnsSides N κ false l' r') :
    DoorForcedPlans G lo hi N S p q κ o l r l' r' F R 1 c (p 0) (p N) := by
  obtain ⟨C, E, d1, d2, d3, t, d4⟩ := doorPackedTurns_round K P subset_rfl o0 first N0 hN T'
  exact doorForced_ahead o0 first N0 h0 (hc.trans_le (min_le_left _ _)) le_rfl (doorPackedTurns_walk K P subset_rfl o0 first last N0 hN T) d4
    fun w hw => doorPackedTurns_round_row (X := fun j => doorCutsX p q j w) o0 first last N0 (fun j hj => doorTurns_known K P subset_rfl hj hw) d1 d2 (by have := doorPackedTurns_aft_sum N κ; have := doorForced_gift_ones N κ; have := d3.1; omega) hc.ge

end Plans

/-! ## A row is a part -/

section Rows

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind}

/-- **A row of parts is a part**: a single link at both ends, and between them cuts of all six kinds in any order, **with any number of turns**, at most `5 · 10^8` cuts in all.  No runs are counted.  The next cut weighs at least `2 (1 + 10^-10) o`. -/
theorem doorPackedTurns_row {κ : ℕ → DoorTurnsKind} {g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ} (E : MissFrame G lo N S p q H (fun _ => o) k H') (K : DoorTurnsLinks G lo hi N p q o κ) (T : DoorTurnsThin G N p q κ) (first : (κ 0).sort = .one) (last : (κ (N - 1)).sort = .one)
    (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (N2 : 2 ≤ N) (hN : N ≤ 5 * 10 ^ 8) (hne : ∀ i, 0 < i → i < N → p i ≠ q i) (hQ : Q 0 = 0 ∧ Q N = 0) (grow : 2 * fullCutsBand * o ≤ H') :
    ∃ g' Q' F' R', DoorInnerCosts G lo hi (growthNodes N S) (p 0) (p N) H' g' Q' F' R' := by
  have o0 : 0 < o := E.pos 0 E.some
  have N0 : 0 < N := by omega
  have g1 := doorForced_gift_ones N κ
  have g2 := doorForced_gift_ones N (doorTurnsBack N κ)
  have ones := doorTurns_sum_rev (N := N) (κ := κ) DoorTurnsKind.ones fun k => (doorTurns_rev_counts k).1
  obtain ⟨c, hc⟩ : ∃ c, doorTurnsSum DoorTurnsKind.ones N κ 0 + c = min (doorTurnsSum doorForcedGift N κ 0) (doorTurnsSum doorForcedGift N (doorTurnsBack N κ) 0) := ⟨_, Nat.add_sub_cancel' (le_min g1 (by omega))⟩
  refine doorForced_row_of (c := c) E K T first last (fun l r l' r' s1 s2 => ⟨doorPackedTurns_half K (Or.inl first) (Or.inl last) P o0 hc N0 E.first E.last s1 s2, ?_⟩) P N2 hN hne hQ grow
  obtain ⟨f1, f2⟩ := doorForced_ends first last
  have P' : ∀ i ≤ N, DoorInnerCosts G lo hi (S (N - i)) (p (N - i)) (q (N - i)) (H (N - i)) (g (N - i)) (Q (N - i)) (F (N - i)) (R (N - i)) := fun i _ => P (N - i) (by omega)
  have ends : p (N - 0) = q (N - 0) ∧ p (N - N) = q (N - N) := by simpa using ⟨E.last, E.first⟩
  have := doorPackedTurns_half K.rev (Or.inl f1) (Or.inl f2) P' o0 (c := c) (by rw [ones, hc, doorPackedTurns_gift_back, min_comm]) N0 ends.1 ends.2 s1.rev s2.rev
  simp only [Nat.sub_zero, Nat.sub_self] at this
  exact this.back (Or.inl first) (Or.inl last) N0 s1

/-- **A row is a part if its parts are**, with no condition on the cuts between the ends: at most `5 · 10^8` cuts and growth at least `2 (1 + 10^-10)`; `Ord` may be any order. -/
theorem doorPackedTurns_layout_any {Ord : ℕ → (ℕ → MissKind) → Prop} (X : DoorPairsLayout Ord G lo hi N S p q H o k H') (N9 : N ≤ 5 * 10 ^ 8) (k0 : k 0 = .into) (k1 : k (N - 1) = .out) (long : 2 ≤ N) (grow : 2 * fullCutsBand * o ≤ H')
    (h : ∀ i ≤ N, DoorInnerGood G lo hi (S i) (p i) (q i) (H i)) : DoorInnerGood G lo hi (growthNodes N S) (p 0) (p N) H' := by
  obtain ⟨p', q', κ, g, Q, F, R, E, K, T, ⟨first, last, -⟩, P, two, hQ, e0, eN, ne⟩ := doorForced_layout_names X k0 k1 long h
  obtain ⟨g', Q', F', R', Y⟩ := doorPackedTurns_row E K T first last P long N9 two hQ grow
  rw [e0, eN] at Y
  exact ⟨g', Q', F', R', Y, fun e => absurd e ne⟩

end Rows

/-! ## The order, and rows of every depth -/

section Orders

/-- **The order of the cuts** `0, …, M` of a row: an order of `EstimatesDoorPacked`, or one link at both ends and **between them cuts of all six kinds in any order and number**, at most `5 · 10^8` cuts in all. -/
def DoorPackedTurnsOrder (M : ℕ) (k : ℕ → MissKind) : Prop := DoorPackedOrder M k ∨ (1 ≤ M ∧ M + 1 ≤ 5 * 10 ^ 8 ∧ k 0 = .into ∧ k M = .out)

/-- **A row with the order `DoorPackedTurnsOrder` is a part if its parts are**, for growth at least `2 (1 + 10^-10)`. -/
theorem doorPackedTurns_layout {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind}
    (X : DoorPairsLayout DoorPackedTurnsOrder G lo hi N S p q H o k H') (long : 2 ≤ N) (grow : 2 * fullCutsBand * o ≤ H') (h : ∀ i ≤ N, DoorInnerGood G lo hi (S i) (p i) (q i) (H i)) : DoorInnerGood G lo hi (growthNodes N S) (p 0) (p N) H' := by
  rcases X.order with old | ⟨-, N9, k0, k1⟩
  · exact doorPacked_layout { X with order := old } long grow h
  · exact doorPackedTurns_layout_any X (by omega) k0 k1 long grow h

/-- **The steps to every depth hold for `DoorPackedTurnsOrder`.** -/
theorem doorPackedTurns_sound : DoorForcedSound DoorPackedTurnsOrder :=
  ⟨fun X long grow ih => doorPackedTurns_layout X long grow ih, fun k => ⟨fun h => h.elim (doorPacked_sound.one k).1 fun h => absurd h.1 (by omega), fun h => Or.inl ((doorPacked_sound.one k).2 h)⟩⟩

/-- **Every nested row of any depth is a part**: the rows have the order `DoorPackedTurnsOrder`, and the growth is at least `2 (1 + 10^-10)`. -/
theorem doorPackedTurns_nest {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {S : Finset V} {p q : V} {H : ℝ} (h : DoorShortNest DoorPackedTurnsOrder G lo hi S p q H) : DoorInnerGood G lo hi S p q H := doorForced_nest_of doorPackedTurns_sound h

/-- **Trees of rows of any depth, with the order `DoorPackedTurnsOrder` in every row**; the growth is at least `2 (1 + 10^-10)`.
The box is an instance of the model with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights. -/
theorem doorPackedTurns_tree {o : ℝ} {X : GrowthBox} (h : DoorShortTree DoorPackedTurnsOrder o X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := doorForced_tree_of doorPackedTurns_sound h

/-- **Levels of every depth.**  Each box of level `n` is an instance with `ϑ = 2` and at least `n + 2` nodes, on which `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`; the constant does not depend on `n`. -/
theorem doorPackedTurns_levels {X : GrowthBox} {o : ℕ → ℝ} {n : ℕ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (h : DoorPairsLevels DoorPackedTurnsOrder o n X) : FullCutsSolved n X := doorForced_levels_of doorPackedTurns_sound h0 h1 h

/-- **Boxes of all levels**: `Y (n + 1)` is a row of `ℓ n` copies of `Y n` with any allowed cuts `κ n`.  All of them are solved with the same constant. -/
theorem doorPackedTurns_exists {o : ℕ → ℝ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (ℓ : ℕ → ℕ) (κ : ℕ → ℕ → MissKind) (hℓ : ∀ n, 1 ≤ ℓ n ∧ DoorPairsPattern DoorPackedTurnsOrder (ℓ n) (κ n)) :
    ∃ Y : ℕ → GrowthBox, Y 0 = oneSidedBase ∧ (∀ n, Y (n + 1) = missBox (fun _ : Fin (ℓ n) => Y n) (o n) (fun _ => 1) (κ n)) ∧ ∀ n, DoorPairsLevels DoorPackedTurnsOrder o n (Y n) ∧ FullCutsSolved n (Y n) := doorForced_exists_of doorPackedTurns_sound h0 h1 ℓ κ hℓ

/-- **No family of these instances proves row E2 at `ϑ = 2`.** -/
theorem doorPackedTurns_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (∃ (X : GrowthBox) (o : ℝ), DoorShortTree DoorPackedTurnsOrder o X ∧ FirstCopy X I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := doorForced_no_family_of doorPackedTurns_sound h

end Orders

/-! ## Which rows are allowed -/

section Patterns

variable {z : ℕ → MissKind} {M : ℕ}

/-- **All inner cuts are allowed**: `z i` for `0 < i < M`, of all six kinds, in any order, with any number of turns. -/
theorem doorPackedTurns_pattern (M1 : 1 ≤ M) (hM : M + 1 ≤ 5 * 10 ^ 8) : DoorPairsPattern DoorPackedTurnsOrder M (doorCutsBetween z M) := by
  obtain ⟨k0, k1, k2⟩ := doorCuts_between (z := z) M1
  refine ⟨fun i hi' => ?_, Or.inr ⟨M1, hM, k0, k1⟩⟩
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · exact Or.inr (Or.inl ⟨k0, by omega⟩)
  · rcases hi'.eq_or_lt with rfl | t
    exacts [Or.inr (Or.inr (Or.inl ⟨k1, i0⟩)), Or.inr (Or.inr (Or.inr ⟨i0, t⟩))]

/-- **Nothing is lost**: every order of `EstimatesDoorPacked` is allowed here. -/
theorem doorPackedTurns_of_packed {k : ℕ → MissKind} (h : DoorPairsPattern DoorPackedOrder M k) : DoorPairsPattern DoorPackedTurnsOrder M k := ⟨h.1, Or.inl h.2⟩

/-- **The row that was open**, `single, three links, out, into, three links, single`, is allowed here and not in `DoorPackedOrder`. -/
theorem doorPackedTurns_first : DoorPairsPattern DoorPackedTurnsOrder 5 (doorCutsBetween doorPackedOpen 5) ∧ ¬ DoorPairsPattern DoorPackedOrder 5 (doorCutsBetween doorPackedOpen 5) :=
  ⟨doorPackedTurns_pattern (by norm_num) (by norm_num), doorPacked_open_row⟩

/-- **Any rows at every depth**: at level `n` the inner cuts `z n` are arbitrary, and so is their number `ℓ n - 1`; the boxes are solved for every `n` with the same constant. -/
theorem doorPackedTurns_all_levels {o : ℕ → ℝ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (ℓ : ℕ → ℕ) (hℓ : ∀ n, 1 ≤ ℓ n ∧ ℓ n + 1 ≤ 5 * 10 ^ 8) (z : ℕ → ℕ → MissKind) :
    ∃ Y : ℕ → GrowthBox, Y 0 = oneSidedBase ∧ (∀ n, Y (n + 1) = missBox (fun _ : Fin (ℓ n) => Y n) (o n) (fun _ => 1) (doorCutsBetween (z n) (ℓ n))) ∧ ∀ n, FullCutsSolved n (Y n) := by
  obtain ⟨Y, a, b, c⟩ := doorPackedTurns_exists h0 h1 ℓ (fun n => doorCutsBetween (z n) (ℓ n)) fun n => ⟨(hℓ n).1, doorPackedTurns_pattern (hℓ n).1 (hℓ n).2⟩
  exact ⟨Y, a, b, fun n => (c n).2⟩

/-- **The row that was open, at every depth**: rows of rows `single, three links, out, into, three links, single`, nested `n` deep, are solved for every `n` with the same constant. -/
theorem doorPackedTurns_first_levels {o : ℕ → ℝ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) :
    ∃ Y : ℕ → GrowthBox, Y 0 = oneSidedBase ∧ (∀ n, Y (n + 1) = missBox (fun _ : Fin 5 => Y n) (o n) (fun _ => 1) (doorCutsBetween doorPackedOpen 5)) ∧ ∀ n, FullCutsSolved n (Y n) :=
  doorPackedTurns_all_levels h0 h1 (fun _ => 5) (fun _ => by norm_num) fun _ => doorPackedOpen

end Patterns

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorPackedTurns
