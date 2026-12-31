module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorTurns

@[expose] public section

/-!
# Online exploration, variant `estimates`: nested rows with a turn and a run that can force a missing link, any depth, growth at least `2 (1 + 10^-10)`, at `ϑ = 2`

Hub task #7899 (continues #7886, `EstimatesDoorTurns`, on rows that break its condition (b) or (a)), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.
**The question of the task is answered on the positive side for all rows with one turn in which no run has two cuts with three links**, and for more rows by two counts of runs.  These rows are parts again at every depth, with one absolute constant, so they do not force a ratio near `2`.  The other rows with one turn have six cuts or more; they are in the later file `EstimatesDoorPacked`.

`o` is the lower end of the cuts of a row.  A **turn** is a cut `into` (both links go to one port of the part behind it) or a cut `out` (both links leave one port of the part before it).  A *pair* has two links that join the ports of two neighbouring parts one to one, a *full cut* all four, a *cut with three links* all but one.
A **run** is the cuts between two neighbouring single links or turns.  A run **can force a missing link** if it has given ports at both ends (it begins behind a single link or a cut `into`, and ends before a single link or a cut `out`), a cut with three links and no full cut.  `s` is the number of single links between the ends of the row.  For a row let
- `B` be the number of runs with a full cut or a cut with three links (`DoorForcedBig`),
- `D` the number of runs that can force a missing link (`DoorForcedTight`), and `D₂` the number of those with two or more cuts with three links (`DoorForcedTwice`).

## Results

1. **A row is a part again** (`doorForced_row`, `doorForced_layout`), with the invariant `DoorInnerCosts` of `EstimatesDoorInner`, if it has a single link at both ends, at most `5 · 10^8` cuts, cuts of all six kinds in any order between the ends, and
   **`B + D₂ ≤ 2 s + 2` and `D ≤ s + 1`** (`DoorForcedOrder`).
2. **Exactly one turn, at any place, and no run with two cuts with three links**: always allowed (`doorForced_pattern_lone`).  All rows with one turn and one cut with three links are among them.  With one turn `D ≤ s + 1` and `B ≤ s + 2` always hold, so rows with two or more cuts with three links in a run are also allowed if `D₂ ≤ s` or `B ≤ s + 1` (`doorForced_pattern_single`).
3. **Turns in one direction only**, `r` cuts `into` and none `out` or the other way round: allowed if `r + D₂ ≤ s + 1` (`doorForced_pattern_way`).
4. **Rows that break (a)**: if no run can force a missing link, any number of turns, full cuts and cuts with three links is allowed as long as `B ≤ 2 s + 2` (`doorForced_pattern_runs`).  `EstimatesDoorTurns` counts the cuts instead of the runs.
5. **So for nested rows of any depth** (`doorForced_nest`), for growth at least `2 (1 + 10^-10)` from level to level.  The orders of `EstimatesDoorTurns` may be used in the same tree.
6. **Instances** (`doorForced_tree`, `doorForced_levels`): each such tree is an instance with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights.  The constant does not depend on the depth.
7. **They are new, and exist at every depth**: no row with a turn and a run that can force a missing link is in `DoorTurnsOrder`, and it has at least four cuts (`doorForced_new`).  The shortest is `single, into, three links, single` (`doorForced_short`).  Rows of this kind nested `n` deep are solved for every `n` (`doorForced_short_levels`, `doorForced_exists`).
8. **No family of these instances proves row E2 at `ϑ = 2`** (`doorForced_no_family`).
9. **The steps from a row to instances of every depth, for any order of the cuts** (`DoorForcedSound` and the theorems with names that end in `_of`): a later file needs only its own layout theorem.

## Why it works

*Missing links as a least sum.*  The modes `l`, `r` of the parts say at which port a part is entered and left.  The price of a missing link is `2` if a port is given at the cut and `1` or `0` else (`doorForcedMiss`), and `doorForcedV` is the least sum of prices from a cut to the end of the row.  Robot and offline are compared through this number.  It does not change if the row is read from the other end (`doorForced_V_back`).

*A walk of the robot.*  In each run that can force a missing link the robot makes at most one detour over all three links, and loses at most `o` there.  Each single link has `o` to spare.  So a walk needs `D + 1` single links, with the two at the ends; this is `D ≤ s + 1` (`doorForced_walk`).

*A round trip against an offline walk.*  In each of the `B` runs with a full cut or a cut with three links at most one cut has a given port behind it, which costs `o`.  Each run that can force a missing link costs `o` more in the choice of the modes.  **But if offline misses a link at the very cut whose port is given, that cut loses `o` less** (`doorForced_cut_odd`): offline then takes all three links there.  If a run has only one cut with three links, its two losses cannot add up, so it is counted once (`doorForced_few`).  Only runs with two or more such cuts are counted twice, in `B` and in `D₂`.  A single link has `2 o` to spare; this is `B + D₂ ≤ 2 s + 2` (`doorForced_round_row`).

*One more run* (added for `EstimatesDoorPacked`, hub task #7919).  `doorForced_row` and `doorForced_layout_counts` need only `B + D₂ ≤ 2 s + 3`.  The missing `o` is taken from a walk of the robot against two closed tours that are not joined: a cut that offline leaves out counts `51/10 · o` against a walk, not `61/10 · o` as against a round trip (`doorForced_off_even_walk`).  The order `DoorForcedOrder` of this file is unchanged.

*Any number of turns* (added for `EstimatesDoorPackedTurns`, hub task #7948).  That file needs no count of runs.  For it the steps that do not depend on the counts are stated on their own here: `DoorForcedTail.turn_gain`, `doorForced_cut_low`, `doorForced_cut_even`, `doorForced_ahead`, `DoorForcedPlans.back`, `doorForced_row_of` and `doorForced_layout_names`.  A number `c` says how much more a walk keeps against a closed tour; it is `0` in the results of this file.

No computation, search or simulation was used, neither in the proofs nor to find them.

## Status

| Source | Lean | Status |
|---|---|---|
| (none) cuts that give a port, runs and their sorts, their number | `DoorForcedFore`, `DoorForcedAft`, `DoorForcedFix`, `DoorForcedRun`, `DoorForcedBig`, `DoorForcedTight`, `DoorForcedTwice`, `DoorForcedLone`, `doorForcedCount`, `doorForcedSorts`, `doorForcedOnly` | definitions |
| (none) rules for the number of runs | `doorForced_count_mono`, `doorForced_count_add`, `doorForced_count_le`, `doorForced_count_rev`, `doorForced_count_first`, `doorForced_count_last` | PROVED (hypotheses, in this order: `i ≤ j`; one more run that begins before `i`, inside the row; each run of the one sort is one of the other; the same with the row reversed; for the last two the sort contains runs only and the first, resp. last, cut of each is counted by `f`) |
| (none) induction over runs, one count in each run | `doorForced_next`, `doorForced_runs`, `doorForced_sum` | PROVED (hypotheses: the last cut is a single link or a turn; for the first `s + 1 < N`; for the second the start and the step of the induction; for the third also the first cut is one, `0 < N`, the numbers `e` are at most `1`, not `0` only at full cuts and cuts with three links and at most once between two fixed cuts, and `f ≥ 1` at single links and turns) |
| (none) sorts of kinds | `doorForced_open`, `doorForced_open_not`, `doorForced_sort`, `doorForced_sort_rev`, `doorForced_ones`, `doorForced_fix_one`, `doorForced_fore_of` | PROVED (hypotheses: the cut is no single link and no turn for the first, second and fifth; none for the third and fourth; it is one for the last two) |
| (none) prices of missing links, their least sum, properties of cuts | `doorForcedMiss`, `doorForcedLeast`, `doorForcedV`, `doorForcedPath`, `DoorForcedPlain`, `DoorForcedLevel`, `DoorForcedCalm` | definitions |
| (none) rules for the prices | `doorForced_miss_zero`, `doorForced_miss_rev`, `doorForced_miss_fore`, `doorForced_miss_aft`, `doorForced_miss_le` | PROVED (hypotheses: the link is there; none; a given port and another port, for two; for the last `i < N` and `DoorTurnsSides` for walks) |
| (none) rules for the least sum | `doorForced_V_last`, `doorForced_V_step`, `doorForced_V_le`, `doorForced_V_get`, `doorForced_V_link`, `doorForced_V_congr`, `doorForced_V_side`, `doorForced_V_near`, `doorForced_V_open`, `doorForced_V_opens`, `doorForced_V_same`, `doorForced_V_sides`, `doorForced_V_low`, `doorForced_V_min`, `doorForced_other` | PROVED (hypotheses: cut `i` is in the row; for `_link` its link is there; for `_congr` equal kinds and modes; for `_near`, `_open`, `_opens`, `_same`, `_min` the cuts are no single links and no turns; for `_same` also equal values behind the cut; for `_low` the other port costs at least `1` more; for the last two different ports) |
| (none) the least sum for given modes | `doorForced_side`, `doorForced_V_two`, `doorForced_V_fore`, `doorForced_V_fore_side`, `doorForced_V_aft`, `DoorForcedPlain.step`, `doorForced_V_plain`, `DoorForcedLevel.opens`, `doorForced_calm`, `doorForced_calm_last`, `doorForced_bad_of` | PROVED (hypotheses: `DoorTurnsSides` for walks, `i < N`, and the kind of the cut in the name; for `doorForced_V_plain` `DoorForcedPlain`; for `doorForced_calm` a run behind a given port; for `doorForced_bad_of` the link of the modes is missing) |
| (none) **a run with one cut with three links is paid at this cut** | `doorForced_few` | PROVED (hypotheses: `DoorTurnsSides` for walks, the first and the last cut are single links, `0 < N`) |
| (none) the row from the other end | `doorForced_path_low`, `doorForced_path_get`, `doorForced_back_le`, `doorForced_ends`, `doorForced_ends_of`, `doorForced_V_back`, `doorForced_run_rev`, `doorForced_tight_rev`, `doorForced_counts_rev` | PROVED (hypotheses: for `_ends` the first and the last cut are single links; for `_ends_of` and `_V_back` the first is a single link or `out` and the last a single link or `into`, for the latter also `DoorTurnsSides` for walks and `0 < N`; for `_run_rev` and `_tight_rev` a run of the reversed row inside it; else none) |
| (none) what is known at a cut and behind it | `DoorForcedOdd`, `DoorForcedEven`, `DoorForcedEvenWalk`, `doorForcedDue`, `DoorForcedTail`, `DoorForcedWalkRow`, `DoorForcedRoundRow`, `DoorForcedRoundCut`, `doorForcedGift` | definitions |
| (none) the count `doorForcedGift` | `doorForced_gift_open`, `doorForced_gift_ones` | PROVED (hypotheses: the cut is open for the first; none for the second) |
| (none) the part of a closed tour that a walk uses | `DoorForcedEven.walk` | PROVED (hypothesis: `DoorForcedEven`) |
| (none) the same from the other end | `DoorForcedOdd.back`, `DoorForcedEven.back`, `DoorForcedEvenWalk.back`, `doorForced_flip_odd`, `doorForced_flip_even`, `doorForced_flip_even_walk`, `DoorForcedWalkRow.back`, `DoorForcedRoundRow.back` | PROVED (hypotheses: the statement for the reversed cut or row; for the last two also `0 < N`, the first cut is a single link or `out` and the last a single link or `into`, for `DoorForcedWalkRow.back` also `DoorTurnsSides` for walks) |
| (none) **one more cut of a walk, in numbers** | `DoorForcedTail.weak`, `DoorForcedTail.calm`, `DoorForcedTail.link`, `DoorForcedTail.solo`, `DoorForcedTail.turn_gain`, `DoorForcedTail.turn`, `DoorForcedTail.detour`, `DoorForcedTail.row` | PROVED (hypotheses: `o > 0`, cut `i` is in the row and of the kind in the name, weights in `[o, 2 (1 + 10^-10) o]`, `DoorForcedTail` for the rest, the comparison of the least sums; for `.detour` also `DoorThreesRule` or `DoorForcedPlain`; for `.turn_gain` a gain `g = 0`, or `g o` and the link together at most twice the cheaper link; for `.row` a single link or a cut `out` at the start, `0 < N`, `0 ≤ d`, and `s' + c` at most the count `doorForcedGift`) |
| (none) one cut of a round trip | `doorForced_cut_low`, `doorForced_cut_even` | PROVED (hypotheses: `o > 0`, weights in `[o, 2 (1 + 10^-10) o]`, `DoorForcedRoundCut`; for the first `e ≤ 1`; for the second `DoorForcedEven`) |
| (none) **a round trip in numbers** | `doorForced_cut_odd`, `doorForced_round_row` | PROVED (hypotheses: `o > 0`, weights in `[o, 2 (1 + 10^-10) o]`, `DoorForcedRoundCut`; for the first `DoorTurnsSides` for walks, `i < N`, `e ≤ 1`, `DoorForcedOdd`; for the second single links at both ends, `0 < N`, given ports charged only at full cuts and cuts with three links (`E j ≤ (κ j).bigs`), at most one given port in each run, and `B + D₂ + ρ ≤ 2 s'`, where `s'` counts all single links; the trip then keeps `2 V + ρ`, `V` the least sum) |
| (none) plans for the rest of a row | `DoorForcedGood`, `doorForcedLeft` | definitions |
| (none) their rules | `DoorForcedGood.weak`, `DoorForcedGood.calm`, `doorForced_step`, `doorForced_over`, `doorForced_over_bad`, `doorForced_known`, `DoorForcedGood.link`, `DoorForcedGood.least`, `DoorForcedGood.detour`, `doorForced_left_step`, `doorForced_once` | PROVED (hypotheses: `DoorTurnsLinks`, all parts satisfy `DoorInnerCosts`, the row lies in `B`, `o > 0`, cut `i` is in the row and of the kind in the name, `DoorForcedGood` for the rest; for `doorForced_once` at most one given port in each run behind cut `i`) |
| (none) **the walk through a whole row** | `doorForced_walk` | PROVED (hypotheses: `DoorTurnsLinks`, all parts satisfy `DoorInnerCosts`, the row lies in `B`, `o > 0`, the first and the last cut are single links, `0 < N`, the last part has one port, `DoorTurnsSides` for walks) |
| (none) **the round trip through a whole row** | `doorForced_round` | PROVED (hypotheses: as for the walk, but without the condition on the first and the last cut, and with `DoorTurnsSides` for closed tours) |
| (none) a walk and a round trip from one end | `DoorForcedPlans` | definition |
| (none) the same from a walk and a round trip, and from the other end | `doorForced_ahead`, `DoorForcedPlans.back` | PROVED (hypotheses: `0 < N`, the first cut is a single link or `out`, for the second also the last a single link or `into`; for the first `o > 0`, the first part has one port, `s' + c` at most the count `doorForcedGift`, `0 ≤ d`, `DoorForcedGood` for the row, and a round trip with `DoorForcedRoundRow`; for the second `DoorTurnsSides` for walks and `DoorForcedPlans` for the reversed row) |
| (none) plans from both ends | `doorForced_plans` | PROVED (hypotheses: `DoorTurnsLinks`, single links at both ends, all parts satisfy `DoorInnerCosts`, `o > 0`, `0 < N`, the first and the last part have one port, `DoorTurnsSides` for walks and for closed tours, `B + D₂ + ρ ≤ 2 s'`, `D + 1 ≤ s'`) |
| (none) offline pays twice the cheaper link of a turn | `doorForced_turn_low` | PROVED (hypotheses: `o > 0`, weights in `[o, 2 (1 + 10^-10) o]`, an odd number of passages) |
| (none) the condition `DoorTurnsThin` at one cut (#7994) | `DoorTurnsThinAt`, `doorForced_thin_cut` | definition; PROVED (hypotheses: `DoorTurnsThin`, `i < N`) |
| (none) offline at one cut, without a condition on the others (#7994) | `doorForced_num_cut_at`, `doorForced_used`, `doorForced_off_odd_at`, `doorForced_off_even_at`, `doorForced_off_even_walk_at` | PROVED (hypotheses: for the first `DoorTurnsNum` and the kind of the cut; for the others `ClosedRun`, `DoorTurnsThinAt`, `i < N`; for `_used` the cut is a turn; for the last three also `o > 0`, `DoorTurnsNum`, the parity of the tour, and for `_off_odd_at` the modes are the odd ports) |
| (none) offline at one cut | `doorForced_num_cut`, `doorForced_off_odd`, `doorForced_off_even` | PROVED (hypotheses: `DoorTurnsNum`; for the last two also `ClosedRun`, `DoorTurnsThin`, `o > 0`, `i < N`, the parity of the tour, and for the first of them the modes are the odd ports) |
| (none) a cut that offline leaves out, against a walk; at most one place where a tour is not joined | `doorForced_off_even_walk`, `doorForced_apart` | PROVED (hypotheses: `ClosedRun`, `o > 0`; for the first also `DoorTurnsThin`, `i < N`, `DoorTurnsNum`, a closed tour) |
| (none) **a row of parts is a part, from its plans** | `doorForced_row_of` | PROVED (hypotheses: as for `doorForced_row`, with `DoorForcedPlans` for `ρ = 1` and any `c` from both ends instead of the counts) |
| (none) **a row of parts is a part** | `doorForced_row` | PROVED (hypotheses: `MissFrame`, `DoorTurnsLinks`, `DoorTurnsThin`, single links at both ends, `B + D₂ + 1 ≤ 2 s'`, `D + 1 ≤ s'`, all parts satisfy `DoorInnerCosts`, `2 ≤ N ≤ 5 · 10^8`, inner parts have two ports, `Q = 0` at both ends, next cut at least `2 (1 + 10^-10) o`) |
| (none) orders of the cuts | `DoorForcedOrder`, `doorForcedInto`, `doorForcedOut`, `doorForcedShort`, `doorForcedOpen` | definitions |
| (none) the names of the end cuts do not matter | `doorForced_names` | PROVED (hypotheses: the ends are `into` and `out`, equal inner cuts, `t ≤ M`) |
| (none) names of the ports and cuts of a row | `doorForced_layout_names` | PROVED (hypotheses: `DoorPairsLayout Ord`, the ends are `into` and `out`, `2 ≤ N`, all parts `DoorInnerGood`) |
| (none) **the same for the layout of the boxes, for any order with these counts** | `doorForced_layout_counts` | PROVED (hypotheses: `DoorPairsLayout Ord`, `N ≤ 5 · 10^8`, the ends are `into` and `out`, `B + D₂ ≤ 2 s + 3`, `D ≤ s + 1`, `2 ≤ N`, growth at least `2 (1 + 10^-10)`, all parts `DoorInnerGood`) |
| (none) the same for the order of this file | `doorForced_layout` | PROVED (hypotheses: `DoorPairsLayout DoorForcedOrder`, `2 ≤ N`, growth at least `2 (1 + 10^-10)`, all parts `DoorInnerGood`) |
| (none) orders whose rows are parts | `DoorForcedSound` | definition |
| (none) a row of one cut; a plan for a part; instances from plans for all copies (made theorems of their own for `EstimatesDoorManyCuts`, hub task #8001) | `doorForced_one`, `doorForced_plan_good`, `doorForced_solved_of` | PROVED (hypotheses: for the first `MissFrame` with one full cut, its two parts are nodes, upper end at most `2 (1 + 10^-10) o ≤ H'`; for the second `DoorInnerGood`; for the third intervals with `hi ≤ 2 lo`, two ports, a link with `hi = 2 lo`, and a plan with ratio `fullCutsRatio` for every copy of the box) |
| (none) from a row to every depth, for any order | `doorForced_nest_of`, `doorForced_plan_of`, `doorForced_tree_plan_of`, `doorForced_tree_of`, `doorForced_levels_tree_of`, `doorForced_levels_of`, `doorForced_exists_of`, `doorForced_no_family_of` | PROVED (hypotheses: `DoorForcedSound Ord`, and those of the matching theorem below for `Ord`; for the plans `DoorShortNest Ord`, resp. `DoorShortTree Ord` and a copy of the box) |
| (none) the order of this file is one | `doorForced_sound` | PROVED (hypotheses: none) |
| (none) **nested rows of any depth** | `doorForced_nest` | PROVED (hypothesis: `DoorShortNest DoorForcedOrder`, which contains the growth) |
| (none) **instances, ratio at most `2 - 1/(1.5 · 10^11)`** | `doorForced_tree` | PROVED (hypothesis: `DoorShortTree DoorForcedOrder`, which contains the growth) |
| (none) **levels of every depth** | `doorForced_levels` | PROVED (hypotheses: `DoorPairsLevels DoorForcedOrder`, `2 (1 + 10^-10) ≤ o 0`, `2 (1 + 10^-10) o n ≤ o (n + 1)` for all `n`) |
| (none) boxes of all levels | `doorForced_exists` | PROVED (hypotheses: `2 (1 + 10^-10) ≤ o 0`, `2 (1 + 10^-10) o n ≤ o (n + 1)` for all `n`, at every level at least one cut behind the first and the order `DoorForcedOrder`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorForced_no_family` | PROVED (hypothesis: a bound `v` that every algorithm that solves all instances meets on one of them) |
| (none) which inner cuts are allowed, how many runs there are | `doorForced_pattern`, `doorForced_bounds`, `doorForced_way_zero` | PROVED (hypotheses: `1 ≤ M` for the first two; for the first also `M + 1 ≤ 5 · 10^8`, `B + D₂ ≤ 2 s + 2`, `D ≤ s + 1`; the last: the cut is not `into`, resp. not `out`) |
| (none) **exactly one turn** | `doorForced_pattern_single`, `doorForced_pattern_lone` | PROVED (hypotheses: `M + 1 ≤ 5 · 10^8`, `0 < j < M`, cut `j` is a turn and no other inner cut is; for the first `D₂ ≤ s` or `B ≤ s + 1`; for the second between any two cuts with three links there is a cut that is no pair) |
| (none) **turns in one direction; no run that can force a missing link** | `doorForced_pattern_way`, `doorForced_pattern_runs` | PROVED (hypotheses: `1 ≤ M`, `M + 1 ≤ 5 · 10^8`; for the first no cut `out` or no cut `into` between the ends, and `r + D₂ ≤ s + 1` for `r` turns; for the second `DoorTurnsFree` and `B ≤ 2 s + 2`) |
| (none) these rows are new | `doorForced_new` | PROVED (hypotheses: `0 < j < M`, cut `j` is a turn, `DoorTurnsFree` fails) |
| (none) **the shortest new row, and at every depth** | `doorForced_short`, `doorForced_short_levels` | PROVED (hypotheses: none for the first; for the second `2 (1 + 10^-10) ≤ o 0` and `2 (1 + 10^-10) o n ≤ o (n + 1)` for all `n`) |
| (none) a row that the order leaves out | `doorForced_open_row` | PROVED (hypotheses: none; it says only that the row is not in `DoorForcedOrder`) |
| [Gehnen2025Graph] Thm 3, p. 7, Rem 4, p. 9, row E2 | `Claims.…obligation_lb_Gehnen2025Graph_estimates_0` | STATED ONLY (open; stated in the claims file, not proved or used here) |

## Not covered

- Rows with exactly one turn, `B = s + 2` and `D₂ = s + 1`: every run has a full cut or a cut with three links, and `s + 1` runs can force a missing link and have two or more cuts with three links.  The shortest have six cuts, for example `single, full, into, three links, three links, single` (`doorForced_open_row`).  They are not in `DoorForcedOrder`; the later file `EstimatesDoorPacked` proves that they are parts again.
- Rows with two or more turns and `B + D₂ ≥ 2 s + 3` (`EstimatesDoorPacked`: only `B + D₂ ≥ 2 s + 4`) or `D ≥ s + 2`, unless they are in `DoorTurnsOrder`.  This contains the rest of the rows that break condition (a) or (b) of `EstimatesDoorTurns`.  The later file `EstimatesDoorPackedTurns` proves that all of them with at most `5 · 10^8` cuts are parts again.
- Rows of two or more cuts that do not begin with a cut `into` and end with a cut `out`, that is, with a single link at an end part with one port.
- Rows with more than `5 · 10^8` cuts, except the orders of `DoorCutsOrder` up to `10^9`.
- Growth below `2 (1 + 10^-10)` between levels, and cuts whose upper ends are more than `2 (1 + 10^-10)` times their lower end `o`.
- Parts with three or more ports, links between parts that are not neighbours, graphs that are not nested rows.
- Values of `ϑ` other than `2`, and so row E2 itself.
- The constant `2 - 1/(1.5 · 10^11)` is not claimed to be best.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorForced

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

/-! ## Runs of a row, and how they are counted -/

section Runs

/-- A cut that fixes the port behind it: a single link or a cut `into`. -/
def DoorForcedFore (m : MissKind) : Prop := m = .one ∨ m = .into

/-- A cut that fixes the port before it: a single link or a cut `out`. -/
def DoorForcedAft (m : MissKind) : Prop := m = .one ∨ m = .out

/-- A cut between two runs: a single link or a turn. -/
def DoorForcedFix (m : MissKind) : Prop := m = .one ∨ m = .into ∨ m = .out

/-- **A run**: the cuts between the neighbouring single links or turns `s` and `t`. -/
structure DoorForcedRun (z : ℕ → MissKind) (s t : ℕ) : Prop where
  lt : s < t
  fore : DoorForcedFix (z s)
  aft : DoorForcedFix (z t)
  mid : ∀ j, s < j → j < t → ¬ DoorForcedFix (z j)

/-- A run with a full cut or a cut with three links. -/
def DoorForcedBig (z : ℕ → MissKind) (s t : ℕ) : Prop := DoorForcedRun z s t ∧ ∃ j, s < j ∧ j < t ∧ (z j = .full ∨ z j = .three)

/-- **A run that can force a missing link**: given ports at both ends, a cut with three links and no full cut. -/
def DoorForcedTight (z : ℕ → MissKind) (s t : ℕ) : Prop :=
  DoorForcedRun z s t ∧ DoorForcedFore (z s) ∧ DoorForcedAft (z t) ∧ (∀ j, s < j → j < t → z j = .pair ∨ z j = .three) ∧ ∃ j, s < j ∧ j < t ∧ z j = .three

/-- Such a run with two or more cuts with three links. -/
def DoorForcedTwice (z : ℕ → MissKind) (s t : ℕ) : Prop := DoorForcedTight z s t ∧ ∃ j j', s < j ∧ j < j' ∧ j' < t ∧ z j = .three ∧ z j' = .three

/-- Cut `j` is the only cut with three links of such a run. -/
def DoorForcedLone (z : ℕ → MissKind) (s t j : ℕ) : Prop := DoorForcedTight z s t ∧ (s < j ∧ j < t) ∧ z j = .three ∧ ∀ i, s < i → i < t → z i = .three → i = j

open Classical in
/-- **The number of runs of the sort `Φ`** among the cuts `i, …, N - 1`. -/
noncomputable def doorForcedCount (Φ : (ℕ → MissKind) → ℕ → ℕ → Prop) (N : ℕ) (z : ℕ → MissKind) (i : ℕ) : ℕ :=
  ((Finset.range N ×ˢ Finset.range N).filter fun u => i ≤ u.1 ∧ Φ z u.1 u.2).card

variable {Φ : (ℕ → MissKind) → ℕ → ℕ → Prop} {N : ℕ} {z z' : ℕ → MissKind} {i j s t : ℕ}

theorem doorForced_count_mono (h : i ≤ j) : doorForcedCount Φ N z j ≤ doorForcedCount Φ N z i := by
  classical
  unfold doorForcedCount
  refine Finset.card_le_card fun u hu => ?_
  simp only [Finset.mem_filter] at hu ⊢
  exact ⟨hu.1, h.trans hu.2.1, hu.2.2⟩

/-- One more run. -/
theorem doorForced_count_add (h : Φ z s t) (hs : s < i) (hs' : s < N) (ht : t < N) : doorForcedCount Φ N z i + 1 ≤ doorForcedCount Φ N z s := by
  classical
  unfold doorForcedCount
  rw [← Finset.card_insert_of_notMem (a := (s, t)) (fun hu => by have := (Finset.mem_filter.1 hu).2.1; simp only at this; omega)]
  refine Finset.card_le_card fun u hu => ?_
  rcases Finset.mem_insert.1 hu with rfl | hu
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hs', ht⟩, le_rfl, h⟩
  · simp only [Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, by omega, hu.2.2⟩

theorem doorForced_count_le (h : ∀ s t, s < N → t < N → Φ z' s t → Φ z s t) : doorForcedCount Φ N z' 0 ≤ doorForcedCount Φ N z 0 := by
  classical
  unfold doorForcedCount
  refine Finset.card_le_card fun u hu => ?_
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hu ⊢
  exact ⟨hu.1, hu.2.1, h _ _ hu.1.1 hu.1.2 hu.2.2⟩

/-- The runs read from the other end. -/
theorem doorForced_count_rev (h : ∀ s t, s < N → t < N → Φ z' s t → Φ z (N - 1 - t) (N - 1 - s)) : doorForcedCount Φ N z' 0 ≤ doorForcedCount Φ N z 0 := by
  classical
  unfold doorForcedCount
  refine Finset.card_le_card_of_injOn (fun u => (N - 1 - u.2, N - 1 - u.1)) (fun u hu => ?_) fun u hu v hv e => ?_
  · simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hu ⊢
    exact ⟨⟨by omega, by omega⟩, Nat.zero_le _, h _ _ hu.1.1 hu.1.2 hu.2.2⟩
  · simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hu hv
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (by omega) (by omega)

/-- **At most one run begins at each cut**, so runs are counted by their first cuts. -/
theorem doorForced_count_first (h : ∀ s t, Φ z s t → DoorForcedRun z s t) (f : ℕ → ℕ) (hf : ∀ s t, t < N → Φ z s t → 1 ≤ f s) : doorForcedCount Φ N z 0 ≤ ∑ i ∈ Finset.range (N - 1), f i := by
  classical
  have : doorForcedCount Φ N z 0 ≤ ((Finset.range (N - 1)).filter fun s => 1 ≤ f s).card := by
    unfold doorForcedCount
    refine Finset.card_le_card_of_injOn Prod.fst (fun u hu => ?_) fun u hu v hv e => ?_
    · simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hu ⊢
      exact ⟨by have := (h _ _ hu.2.2).lt; omega, hf _ _ hu.1.2 hu.2.2⟩
    · simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hu hv
      have a := h _ _ hu.2.2
      have b := h _ _ hv.2.2
      refine Prod.ext e ?_
      rcases lt_trichotomy u.2 v.2 with c | c | c
      · exact absurd a.aft (b.mid _ (e ▸ a.lt) c)
      · exact c
      · exact absurd b.aft (a.mid _ (e ▸ b.lt) c)
  refine this.trans ?_
  rw [Finset.card_filter]
  exact Finset.sum_le_sum fun i _ => by split_ifs <;> omega

/-- The same with their last cuts. -/
theorem doorForced_count_last (h : ∀ s t, Φ z s t → DoorForcedRun z s t) (f : ℕ → ℕ) (hf : ∀ s t, t < N → Φ z s t → 1 ≤ f t) : doorForcedCount Φ N z 0 ≤ ∑ i ∈ Finset.Ico 1 N, f i := by
  classical
  have : doorForcedCount Φ N z 0 ≤ ((Finset.Ico 1 N).filter fun s => 1 ≤ f s).card := by
    unfold doorForcedCount
    refine Finset.card_le_card_of_injOn Prod.snd (fun u hu => ?_) fun u hu v hv e => ?_
    · simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico, Set.mem_ofPred_eq] at hu ⊢
      exact ⟨⟨by have := (h _ _ hu.2.2).lt; omega, hu.1.2⟩, hf _ _ hu.1.2 hu.2.2⟩
    · simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at hu hv
      have a := h _ _ hu.2.2
      have b := h _ _ hv.2.2
      refine Prod.ext ?_ e
      rcases lt_trichotomy u.1 v.1 with c | c | c
      · exact absurd b.fore (a.mid _ c (e ▸ b.lt))
      · exact c
      · exact absurd a.fore (b.mid _ c (e ▸ a.lt))
  refine this.trans ?_
  rw [Finset.card_filter]
  exact Finset.sum_le_sum fun i _ => by split_ifs <;> omega

/-- Behind each cut before the last one comes a next single link or turn. -/
theorem doorForced_next (last : DoorForcedFix (z (N - 1))) (hs : s + 1 < N) : ∃ t, s < t ∧ t < N ∧ DoorForcedFix (z t) ∧ ∀ j, s < j → j < t → ¬ DoorForcedFix (z j) := by
  classical
  have ex : ∃ t, s < t ∧ DoorForcedFix (z t) := ⟨N - 1, by omega, last⟩
  refine ⟨Nat.find ex, (Nat.find_spec ex).1, ?_, (Nat.find_spec ex).2, fun j j1 j2 h => Nat.find_min ex j2 ⟨j1, h⟩⟩
  have := Nat.find_min' ex ⟨by omega, last⟩
  omega

/-- **Induction over the runs**, from the end. -/
theorem doorForced_runs {P : ℕ → Prop} (last : DoorForcedFix (z (N - 1))) (base : P (N - 1)) (step : ∀ s t, DoorForcedRun z s t → t < N → P t → P s) : ∀ n s, s + n = N - 1 → s < N → DoorForcedFix (z s) → P s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs hN hf
    by_cases e : n = 0
    · rwa [show s = N - 1 by omega]
    · obtain ⟨t, t1, t2, t3, t4⟩ := doorForced_next last (s := s) (by omega)
      exact step s t ⟨t1, hf, t3, t4⟩ t2 (ih (N - 1 - t) (by omega) t (by omega) t2 t3)

/-- **Numbers that are not `0` at most once in each run**, and only at full cuts and cuts with three links. -/
theorem doorForced_sum {e f : ℕ → ℕ} (N0 : 0 < N) (first : DoorForcedFix (z 0)) (last : DoorForcedFix (z (N - 1))) (he : ∀ j < N, e j ≠ 0 → (z j = .full ∨ z j = .three) ∧ e j ≤ 1)
    (once : ∀ s t, s < t → t < N → (∀ j, s ≤ j → j ≤ t → ¬ DoorForcedFix (z j)) → e s = 0 ∨ e t = 0) (hf : ∀ j < N, DoorForcedFix (z j) → 1 ≤ f j) :
    ∑ j ∈ Finset.Ico 0 N, e j ≤ doorForcedCount DoorForcedBig N z 0 ∧ ∑ j ∈ Finset.Ico 0 N, e j + 1 ≤ ∑ j ∈ Finset.Ico 0 N, f j := by
  have zero : ∀ s < N, DoorForcedFix (z s) → e s = 0 := fun s hs h => by_contra fun h' => by
    rcases (he s hs h').1 with a | a <;> rw [a] at h <;> simp [DoorForcedFix] at h
  refine doorForced_runs (P := fun s => ∑ j ∈ Finset.Ico s N, e j ≤ doorForcedCount DoorForcedBig N z s ∧ ∑ j ∈ Finset.Ico s N, e j + 1 ≤ ∑ j ∈ Finset.Ico s N, f j) last ?_ (fun s t R ht ih => ?_) (N - 1) 0 (by omega) N0 first
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at *
    rw [Nat.Ico_succ_singleton, Finset.sum_singleton, Finset.sum_singleton, zero n (by omega) last]
    exact ⟨Nat.zero_le _, hf n (by omega) last⟩
  · have st := R.lt
    rw [← Finset.sum_Ico_consecutive e st.le ht.le, ← Finset.sum_Ico_consecutive f st.le ht.le]
    have f1 : f s ≤ ∑ j ∈ Finset.Ico s t, f j := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_Ico.2 ⟨le_rfl, st⟩)
    have f2 := hf s (by omega) R.fore
    have mono := doorForced_count_mono (Φ := DoorForcedBig) (N := N) (z := z) st.le
    by_cases ex : ∃ j ∈ Finset.Ico s t, e j ≠ 0
    · obtain ⟨j, hj, h⟩ := ex
      have hj' := Finset.mem_Ico.1 hj
      have hj1 : s < j := lt_of_le_of_ne hj'.1 fun h' => h (h' ▸ zero s (by omega) R.fore)
      obtain ⟨b1, b2⟩ := he j (by omega) h
      have sum : ∑ j ∈ Finset.Ico s t, e j = e j := Finset.sum_eq_single_of_mem j hj fun i hi ne => by
        have hi := Finset.mem_Ico.1 hi
        rcases hi.1.eq_or_lt with rfl | hi1
        · exact zero _ (by omega) R.fore
        · rcases lt_or_gt_of_ne ne with c | c
          · exact (once i j c (by omega) fun a a1 a2 => R.mid a (by omega) (by omega)).resolve_right h
          · exact (once j i c (by omega) fun a a1 a2 => R.mid a (by omega) (by omega)).resolve_left h
      have := doorForced_count_add (Φ := DoorForcedBig) (N := N) (i := t) ⟨R, j, hj1, hj'.2, b1⟩ st (by omega) ht
      rw [sum]
      omega
    · push Not at ex
      rw [Finset.sum_eq_zero ex]
      omega

end Runs

/-! ## Kinds and their names -/

section Kinds

variable {κ : DoorTurnsKind} {a b c d : Bool}

theorem doorForced_open (h : ¬ DoorForcedFix κ.sort) : ∃ c, κ = .cut c ∧ ¬ c.Solo := by
  rcases κ with c | v | u
  · refine ⟨c, rfl, fun ⟨a, b, e⟩ => h ?_⟩
    rw [e]; exact Or.inl rfl
  · exact absurd (Or.inr (Or.inl rfl)) h
  · exact absurd (Or.inr (Or.inr rfl)) h

theorem doorForced_open_not {c : DoorCutsKind} (hk : κ = .cut c) (hs : ¬ c.Solo) : ¬ DoorForcedFix κ.sort := by
  rw [hk]
  cases c with
  | one a b => exact absurd ⟨a, b, rfl⟩ hs
  | _ => simp [DoorForcedFix, DoorTurnsKind.sort]

/-- The kind behind each name. -/
theorem doorForced_sort (κ : DoorTurnsKind) : (κ.sort = .one → ∃ a b, κ = .cut (.one a b)) ∧ (κ.sort = .into → ∃ v, κ = .into v) ∧ (κ.sort = .out → ∃ u, κ = .out u) ∧
    (κ.sort = .full → κ = .cut .full) ∧ (κ.sort = .three → ∃ u v, κ = .cut (.three u v)) := by
  rcases κ with c | v | u
  · cases c <;> simp [DoorTurnsKind.sort]
  · simp [DoorTurnsKind.sort]
  · simp [DoorTurnsKind.sort]

theorem doorForced_sort_rev (κ : DoorTurnsKind) : (DoorForcedFix κ.rev.sort ↔ DoorForcedFix κ.sort) ∧ (DoorForcedFore κ.rev.sort ↔ DoorForcedAft κ.sort) ∧ (DoorForcedAft κ.rev.sort ↔ DoorForcedFore κ.sort) ∧
    (κ.rev.sort = .pair ↔ κ.sort = .pair) ∧ (κ.rev.sort = .three ↔ κ.sort = .three) ∧ (κ.rev.sort = .full ↔ κ.sort = .full) := by
  rcases κ with c | v | u
  · cases c <;> simp [DoorTurnsKind.sort, DoorTurnsKind.rev, DoorCutsKind.rev, DoorForcedFix, DoorForcedFore, DoorForcedAft]
  · simp [DoorTurnsKind.sort, DoorTurnsKind.rev, DoorForcedFix, DoorForcedFore, DoorForcedAft]
  · simp [DoorTurnsKind.sort, DoorTurnsKind.rev, DoorForcedFix, DoorForcedFore, DoorForcedAft]

/-- **A missing link** from `a` to `b`: `1` at an open cut, and `2` at a single link and at a turn. -/
def doorForcedMiss : DoorTurnsKind → Bool → Bool → ℕ
  | .cut c, a, b => doorThreesMiss c a b
  | .into v, _, b => if b = v then 0 else 2
  | .out u, a, _ => if a = u then 0 else 2

theorem doorForced_miss_zero (h : κ.mask a b = true) : doorForcedMiss κ a b = 0 := by
  rcases κ with c | v | u
  · exact doorThrees_miss_zero h
  · exact ite_eq_left (by simpa [DoorTurnsKind.mask] using h)
  · exact ite_eq_left (by simpa [DoorTurnsKind.mask] using h)

theorem doorForced_miss_rev (κ : DoorTurnsKind) (a b : Bool) : doorForcedMiss κ.rev a b = doorForcedMiss κ b a := by
  rcases κ with c | v | u
  exacts [doorThrees_miss_rev c a b, rfl, rfl]

/-- At a cut that fixes the port behind it, any other port costs `2`. -/
theorem doorForced_miss_fore (h : DoorForcedFore κ.sort) (m : κ.mask a b = true) (ne : c ≠ b) : doorForcedMiss κ d c = 2 := by
  rcases h with h | h
  · obtain ⟨a', b', rfl⟩ := (doorForced_sort κ).1 h
    simp only [DoorTurnsKind.mask, DoorCutsKind.mask, Bool.and_eq_true, beq_iff_eq] at m
    exact doorThrees_miss_solo fun e => ne (e.2.trans m.2.symm)
  · obtain ⟨v, rfl⟩ := (doorForced_sort κ).2.1 h
    simp only [DoorTurnsKind.mask, beq_iff_eq] at m
    exact ite_eq_right fun e => ne (e.trans m.symm)

/-- At a cut that fixes the port before it, any other port costs `2`. -/
theorem doorForced_miss_aft (h : DoorForcedAft κ.sort) (m : κ.mask a b = true) (ne : c ≠ a) : doorForcedMiss κ c d = 2 := by
  rcases h with h | h
  · obtain ⟨a', b', rfl⟩ := (doorForced_sort κ).1 h
    simp only [DoorTurnsKind.mask, DoorCutsKind.mask, Bool.and_eq_true, beq_iff_eq] at m
    exact doorThrees_miss_solo fun e => ne (e.1.trans m.1.symm)
  · obtain ⟨v, rfl⟩ := (doorForced_sort κ).2.2.1 h
    simp only [DoorTurnsKind.mask, beq_iff_eq] at m
    exact ite_eq_right fun e => ne (e.trans m.symm)

end Kinds

/-! ## The least number of missing links, with turns -/

section Least

variable {N : ℕ} {κ κ' : ℕ → DoorTurnsKind} {l r l₁ r₁ : ℕ → Bool} {i j s t : ℕ} {x : Bool}

/-- The names of the cuts of a row. -/
def doorForcedSorts (κ : ℕ → DoorTurnsKind) (i : ℕ) : MissKind := (κ i).sort

/-- The least number of missing links on `n` cuts before the end, from the port `x`. -/
def doorForcedLeast (N : ℕ) (κ : ℕ → DoorTurnsKind) (l r : ℕ → Bool) : ℕ → Bool → ℕ
  | 0, _ => 0
  | n + 1, x => min (doorForcedMiss (κ (N - (n + 1))) (x ^^ (l (N - (n + 1)) ^^ r (N - (n + 1)))) false + doorForcedLeast N κ l r n false)
      (doorForcedMiss (κ (N - (n + 1))) (x ^^ (l (N - (n + 1)) ^^ r (N - (n + 1)))) true + doorForcedLeast N κ l r n true)

/-- **The least number of missing links** that a walk with the modes of the sides `l`, `r` needs from the port `x` of part `i` to the end, as `doorThreesV`, for rows with turns. -/
def doorForcedV (N : ℕ) (κ : ℕ → DoorTurnsKind) (l r : ℕ → Bool) (i : ℕ) (x : Bool) : ℕ := doorForcedLeast N κ l r (N - i) x

theorem doorForced_V_last (x : Bool) : doorForcedV N κ l r N x = 0 := by unfold doorForcedV; rw [Nat.sub_self]; rfl

theorem doorForced_V_step (hi : i < N) (x : Bool) : doorForcedV N κ l r i x =
    min (doorForcedMiss (κ i) (x ^^ (l i ^^ r i)) false + doorForcedV N κ l r (i + 1) false) (doorForcedMiss (κ i) (x ^^ (l i ^^ r i)) true + doorForcedV N κ l r (i + 1) true) := by
  unfold doorForcedV
  obtain ⟨n, hn⟩ : ∃ n, N - i = n + 1 := ⟨N - i - 1, by omega⟩
  have e1 : N - (i + 1) = n := by omega
  have e2 : N - (n + 1) = i := by omega
  rw [hn, e1, doorForcedLeast, e2]

theorem doorForced_V_le (hi : i < N) (x c : Bool) : doorForcedV N κ l r i x ≤ doorForcedMiss (κ i) (x ^^ (l i ^^ r i)) c + doorForcedV N κ l r (i + 1) c := by
  rw [doorForced_V_step hi]
  cases c
  exacts [min_le_left _ _, min_le_right _ _]

theorem doorForced_V_get (hi : i < N) (x : Bool) : ∃ c, doorForcedV N κ l r i x = doorForcedMiss (κ i) (x ^^ (l i ^^ r i)) c + doorForcedV N κ l r (i + 1) c := by
  rw [doorForced_V_step hi]
  rcases min_choice (doorForcedMiss (κ i) (x ^^ (l i ^^ r i)) false + doorForcedV N κ l r (i + 1) false) (doorForcedMiss (κ i) (x ^^ (l i ^^ r i)) true + doorForcedV N κ l r (i + 1) true) with e | e
  exacts [⟨false, e⟩, ⟨true, e⟩]

theorem doorForced_V_link (hi : i < N) {x c : Bool} (m : (κ i).mask (x ^^ (l i ^^ r i)) c = true) : doorForcedV N κ l r i x ≤ doorForcedV N κ l r (i + 1) c := by
  have := doorForced_V_le (κ := κ) (l := l) (r := r) hi x c
  rwa [doorForced_miss_zero m, zero_add] at this

theorem doorForced_V_congr (h1 : ∀ i < N, κ i = κ' i) (h2 : ∀ i ≤ N, l i = l₁ i ∧ r i = r₁ i) : ∀ n i, i + n = N → ∀ x, doorForcedV N κ l r i x = doorForcedV N κ' l₁ r₁ i x := by
  intro n
  induction n with
  | zero => rintro i rfl x; simp only [Nat.add_zero, doorForced_V_last]
  | succ n ih =>
    intro i hi x
    rw [doorForced_V_step (κ := κ) (l := l) (r := r) (show i < N by omega), doorForced_V_step (κ := κ') (l := l₁) (r := r₁) (show i < N by omega), ih (i + 1) (by omega), ih (i + 1) (by omega), h1 i (by omega), (h2 i (by omega)).1, (h2 i (by omega)).2]

/-- Along the sides themselves. -/
theorem doorForced_V_side (hi : i < N) : doorForcedV N κ l r i (l i) ≤ doorForcedMiss (κ i) (r i) (l (i + 1)) + doorForcedV N κ l r (i + 1) (l (i + 1)) := by
  have := doorForced_V_le (κ := κ) (l := l) (r := r) hi (l i) (l (i + 1))
  rwa [doorThrees_xor] at this

theorem doorForced_other {a c : Bool} (h : a ≠ c) : a = !c := by cases a <;> cases c <;> simp_all

/-- A tour that walks passes single links, turns and pairs over links that are there. -/
theorem doorForced_side (T : DoorTurnsSides N κ true l r) (hi : i < N) (h : DoorForcedFix (κ i).sort ∨ (κ i).sort = .pair) : (κ i).mask (r i) (l (i + 1)) = true := by
  obtain ⟨t1, t2, t3, t4⟩ := T i hi
  rcases h with (h | h | h) | h
  · obtain ⟨a, b, hk⟩ := (doorForced_sort _).1 h
    obtain ⟨e1, e2⟩ := t1 a b hk
    rw [hk, e1, e2]; simp [DoorTurnsKind.mask, DoorCutsKind.mask]
  · obtain ⟨v, hk⟩ := (doorForced_sort _).2.1 h
    rw [hk, t3 v hk]; simp [DoorTurnsKind.mask]
  · obtain ⟨u, hk⟩ := (doorForced_sort _).2.2.1 h
    rw [hk, t4 u hk]; simp [DoorTurnsKind.mask]
  · have hk := (doorTurns_sort _).2.2.2.2.2 h
    rw [hk, t2 hk]; simp [DoorTurnsKind.mask, DoorCutsKind.mask]

theorem doorForced_miss_le (T : DoorTurnsSides N κ true l r) (hi : i < N) : doorForcedMiss (κ i) (r i) (l (i + 1)) ≤ 1 := by
  by_cases h : DoorForcedFix (κ i).sort
  · rw [doorForced_miss_zero (doorForced_side T hi (Or.inl h))]; omega
  · obtain ⟨c, hk, hs⟩ := doorForced_open h
    rw [hk]; exact doorThrees_miss_open hs _ _

/-- Before an open cut the two ports differ by at most `1`. -/
theorem doorForced_V_near (hi : i < N) {k : DoorCutsKind} (hk : κ i = .cut k) (hs : ¬ k.Solo) (x c : Bool) : doorForcedV N κ l r i x ≤ 1 + doorForcedV N κ l r (i + 1) c := by
  refine (doorForced_V_le hi x c).trans (Nat.add_le_add_right ?_ _)
  rw [hk]; exact doorThrees_miss_open hs _ _

/-- **The sides of a tour that walks are never far from the best port.** -/
theorem doorForced_V_two (T : DoorTurnsSides N κ true l r) : ∀ n i, i + n = N → ∀ x, doorForcedV N κ l r i (l i) ≤ doorForcedV N κ l r i x + 1 := by
  intro n
  induction n with
  | zero => rintro i rfl x; simp only [Nat.add_zero, doorForced_V_last]; omega
  | succ n ih =>
    intro i hi x
    have hi' : i < N := by omega
    obtain ⟨c, hc⟩ := doorForced_V_get (κ := κ) (l := l) (r := r) hi' x
    by_cases h : DoorForcedFix (κ i).sort
    · have h1 := doorForced_V_side (κ := κ) (l := l) (r := r) hi'
      rw [doorForced_miss_zero (doorForced_side T hi' (Or.inl h)), zero_add] at h1
      have := ih (i + 1) (by omega) c
      omega
    · obtain ⟨k, hk, hs⟩ := doorForced_open h
      have := doorForced_V_near (l := l) (r := r) hi' hk hs (l i) c
      omega

/-- Behind a cut that fixes the port, nothing changes. -/
theorem doorForced_V_fore (T : DoorTurnsSides N κ true l r) (hi : i < N) (h : DoorForcedFore (κ i).sort) (x : Bool) (hx : ∃ b, (κ i).mask (x ^^ (l i ^^ r i)) b = true) : doorForcedV N κ l r i x = doorForcedV N κ l r (i + 1) (l (i + 1)) := by
  have m := doorForced_side T hi (Or.inl (by rcases h with h | h; exacts [Or.inl h, Or.inr (Or.inl h)]))
  obtain ⟨b, hb⟩ := hx
  have e : b = l (i + 1) := by_contra fun ne => by
    have := doorForced_miss_fore (d := x ^^ (l i ^^ r i)) h m ne
    rw [doorForced_miss_zero hb] at this
    omega
  subst e
  refine le_antisymm (doorForced_V_link hi hb) ?_
  obtain ⟨c, hc⟩ := doorForced_V_get (κ := κ) (l := l) (r := r) hi x
  by_cases e : c = l (i + 1)
  · rw [hc, e]; omega
  · rw [doorForced_miss_fore h m e] at hc
    have := doorForced_V_two T (N - (i + 1)) (i + 1) (by omega) c
    omega

theorem doorForced_V_fore_side (T : DoorTurnsSides N κ true l r) (hi : i < N) (h : DoorForcedFore (κ i).sort) : doorForcedV N κ l r i (l i) = doorForcedV N κ l r (i + 1) (l (i + 1)) :=
  doorForced_V_fore T hi h _ ⟨l (i + 1), by rw [doorThrees_xor]; exact doorForced_side T hi (Or.inl (by rcases h with h | h; exacts [Or.inl h, Or.inr (Or.inl h)]))⟩

/-- Before a cut that fixes the port, only the side of the tour is right. -/
theorem doorForced_V_aft (T : DoorTurnsSides N κ true l r) (hi : i < N) (h : DoorForcedAft (κ i).sort) : doorForcedV N κ l r i (l i) + 1 ≤ doorForcedV N κ l r i (!l i) := by
  have m := doorForced_side T hi (Or.inl (by rcases h with h | h; exacts [Or.inl h, Or.inr (Or.inr h)]))
  have h1 := doorForced_V_side (κ := κ) (l := l) (r := r) hi
  rw [doorForced_miss_zero m, zero_add] at h1
  obtain ⟨d, hd⟩ := doorForced_V_get (κ := κ) (l := l) (r := r) hi (!l i)
  rw [doorForced_miss_aft h m (by cases l i <;> cases r i <;> decide)] at hd
  have := doorForced_V_two T (N - (i + 1)) (i + 1) (by omega) d
  omega

theorem doorForced_V_low (h : doorForcedV N κ l r i (l i) + 1 ≤ doorForcedV N κ l r i (!l i)) (x : Bool) : doorForcedV N κ l r i (l i) ≤ doorForcedV N κ l r i x := by
  by_cases e : x = l i
  · rw [e]
  · rw [doorForced_other e]; omega

/-- **Only pairs up to the next cut that fixes the port before it.** -/
def DoorForcedPlain (N : ℕ) (κ : ℕ → DoorTurnsKind) (i : ℕ) : Prop := ∃ s, i ≤ s ∧ s < N ∧ DoorForcedAft (κ s).sort ∧ ∀ t, i ≤ t → t < s → κ t = .cut .pair

theorem DoorForcedPlain.step (h : DoorForcedPlain N κ (i + 1)) (hk : κ i = .cut .pair) : DoorForcedPlain N κ i := by
  obtain ⟨s, h1, h2, h3, h4⟩ := h
  refine ⟨s, by omega, h2, h3, fun t t1 t2 => ?_⟩
  rcases t1.eq_or_lt with rfl | t1
  exacts [hk, h4 t t1 t2]

theorem doorForced_V_plain (T : DoorTurnsSides N κ true l r) (h : DoorForcedPlain N κ i) : doorForcedV N κ l r i (l i) + 1 ≤ doorForcedV N κ l r i (!l i) := by
  obtain ⟨s, h1, h2, h3, h4⟩ := h
  obtain ⟨n, rfl⟩ : ∃ n, s = i + n := ⟨s - i, by omega⟩
  induction n generalizing i with
  | zero => exact doorForced_V_aft T h2 h3
  | succ n ih =>
    have hi : i < N := by omega
    have := ih (i := i + 1) (by omega) (by omega) (by rwa [show i + 1 + n = i + (n + 1) by omega]) fun t t1 t2 => h4 t (by omega) (by omega)
    have hk := h4 i le_rfl (by omega)
    have m := doorForced_side T hi (Or.inr (by rw [hk]; rfl))
    have a := doorForced_V_side (κ := κ) (l := l) (r := r) hi
    rw [doorForced_miss_zero m, zero_add] at a
    obtain ⟨d, hd⟩ := doorForced_V_get (κ := κ) (l := l) (r := r) hi (!l i)
    by_cases c : d = l (i + 1)
    · rw [hk] at m hd
      have : doorForcedMiss (.cut .pair) (!l i ^^ (l i ^^ r i)) d = 1 := doorThrees_miss_one (doorCuts_not_solo (Or.inl rfl)) (by
        rw [c]; simp only [DoorTurnsKind.mask, DoorCutsKind.mask, beq_iff_eq] at m ⊢; rw [← m]; cases l i <;> cases r i <;> decide)
      rw [this, c] at hd
      omega
    · rw [doorForced_other c] at hd
      omega

/-- Each port behind an open cut is reached from some port before it. -/
theorem doorForced_V_open (hi : i < N) (h : ¬ DoorForcedFix (κ i).sort) (c : Bool) : ∃ a, doorForcedV N κ l r i a ≤ doorForcedV N κ l r (i + 1) c := by
  obtain ⟨k, hk, hs⟩ := doorForced_open h
  obtain ⟨a, m⟩ := doorThrees_open_back hs c
  exact ⟨a ^^ (l i ^^ r i), doorForced_V_link hi (by rw [doorThrees_xor', hk]; exact m)⟩

theorem doorForced_V_opens : ∀ n i, i + n < N → (∀ j, i ≤ j → j < i + n → ¬ DoorForcedFix (κ j).sort) → ∀ c, ∃ a, doorForcedV N κ l r i a ≤ doorForcedV N κ l r (i + n) c := by
  intro n
  induction n with
  | zero => exact fun i _ _ c => ⟨c, le_rfl⟩
  | succ n ih =>
    intro i hi h c
    obtain ⟨a, ha⟩ := ih (i + 1) (by omega) (fun j j1 j2 => h j (by omega) (by omega)) c
    obtain ⟨b, hb⟩ := doorForced_V_open (l := l) (r := r) (show i < N by omega) (h i le_rfl (by omega)) a
    exact ⟨b, hb.trans (by rwa [show i + 1 + n = i + (n + 1) by omega] at ha)⟩

/-- **Both ports are equally good for every tour.** -/
def DoorForcedLevel (N : ℕ) (κ : ℕ → DoorTurnsKind) (i : ℕ) : Prop := ∀ l r, DoorTurnsSides N κ true l r → ∀ c c', doorForcedV N κ l r i c = doorForcedV N κ l r i c'

theorem doorForced_V_same (hi : i < N) {k : DoorCutsKind} (hk : κ i = .cut k) (hs : ¬ k.Solo) (h : ∀ c c', doorForcedV N κ l r (i + 1) c = doorForcedV N κ l r (i + 1) c') (x c : Bool) : doorForcedV N κ l r i x = doorForcedV N κ l r (i + 1) c := by
  obtain ⟨d, hd⟩ := doorForced_V_get (κ := κ) (l := l) (r := r) hi x
  obtain ⟨b, m, -⟩ := doorCuts_low_get hs (fun _ _ => 0) (x ^^ (l i ^^ r i))
  have := doorForced_V_link (κ := κ) (l := l) (r := r) (x := x) (c := b) hi (by rw [hk]; exact m)
  have := h d c
  have := h b c
  omega

theorem DoorForcedLevel.opens : ∀ n i, i + n < N → (∀ j, i ≤ j → j < i + n → ¬ DoorForcedFix (κ j).sort) → DoorForcedLevel N κ (i + n) → DoorForcedLevel N κ i := by
  intro n
  induction n with
  | zero => exact fun _ _ _ h => h
  | succ n ih =>
    intro i hi h lev
    have next := ih (i + 1) (by omega) (fun j j1 j2 => h j (by omega) (by omega)) (by rwa [show i + 1 + n = i + (n + 1) by omega])
    obtain ⟨k, hk, hs⟩ := doorForced_open (h i le_rfl (by omega))
    exact fun l r T c c' => (doorForced_V_same (by omega) hk hs (next l r T) c c).trans (doorForced_V_same (by omega) hk hs (next l r T) c' c).symm

/-- **The side of every tour is a best port.** -/
def DoorForcedCalm (N : ℕ) (κ : ℕ → DoorTurnsKind) (i : ℕ) : Prop := ∀ l r, DoorTurnsSides N κ true l r → ∀ x, doorForcedV N κ l r i (l i) ≤ doorForcedV N κ l r i x

theorem doorForced_fore_of {m : MissKind} (h : DoorForcedFix m) : DoorForcedFore m ∨ m = .out := by
  rcases h with h | h | h
  exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]

/-- **A run that cannot force a missing link** leaves the side of every tour a best port. -/
theorem doorForced_calm (R : DoorForcedRun (doorForcedSorts κ) s t) (ht : t < N) (hs : DoorForcedFore (κ s).sort) : DoorForcedCalm N κ (s + 1) ∨ DoorForcedTight (doorForcedSorts κ) s t := by
  have st := R.lt
  have lev : ∀ j, s < j → j ≤ t → DoorForcedLevel N κ j → DoorForcedCalm N κ (s + 1) := fun j j1 j2 h l r T x => by
    refine (DoorForcedLevel.opens (j - (s + 1)) (s + 1) (by omega) (fun i i1 i2 => R.mid i (by omega) (by omega)) ?_ l r T _ _).le
    rwa [show s + 1 + (j - (s + 1)) = j by omega]
  by_cases hin : (κ t).sort = .into
  · refine Or.inl (lev t st le_rfl fun l r T c c' => ?_)
    obtain ⟨v, hk⟩ := (doorForced_sort _).2.1 hin
    have all : ∀ x, ∃ b, (κ t).mask (x ^^ (l t ^^ r t)) b = true := fun x => ⟨v, by rw [hk]; simp [DoorTurnsKind.mask]⟩
    rw [doorForced_V_fore T ht (Or.inr hin) c (all c), doorForced_V_fore T ht (Or.inr hin) c' (all c')]
  have aft : DoorForcedAft (κ t).sort := by
    rcases R.aft with h | h | h
    exacts [Or.inl h, absurd h hin, Or.inr h]
  by_cases full : ∃ j, s < j ∧ j < t ∧ (κ j).sort = .full
  · obtain ⟨j, j1, j2, h⟩ := full
    have hk := (doorForced_sort _).2.2.2.1 h
    refine Or.inl (lev j j1 j2.le fun l r T c c' => ?_)
    have key : ∀ c c', doorForcedV N κ l r j c ≤ doorForcedV N κ l r j c' := fun c c' => by
      obtain ⟨d, hd⟩ := doorForced_V_get (κ := κ) (l := l) (r := r) (show j < N by omega) c'
      have := doorForced_V_link (κ := κ) (l := l) (r := r) (x := c) (c := d) (show j < N by omega) (by rw [hk]; rfl)
      omega
    exact le_antisymm (key _ _) (key _ _)
  have slim : ∀ j, s < j → j < t → (κ j).sort = .pair ∨ (κ j).sort = .three := fun j j1 j2 => by
    have h1 : ¬ DoorForcedFix (κ j).sort := R.mid j j1 j2
    have h2 : (κ j).sort ≠ .full := fun h => full ⟨j, j1, j2, h⟩
    revert h1 h2
    generalize (κ j).sort = m
    cases m <;> simp [DoorForcedFix]
  by_cases three : ∃ j, s < j ∧ j < t ∧ (κ j).sort = .three
  · exact Or.inr ⟨R, hs, aft, slim, three⟩
  · refine Or.inl fun l r T => doorForced_V_low (doorForced_V_plain T ⟨t, st, ht, aft, fun j j1 j2 => ?_⟩)
    exact (doorTurns_sort _).2.2.2.2.2 ((slim j j1 j2).resolve_right fun h => three ⟨j, j1, j2, h⟩)

theorem doorForced_calm_last : DoorForcedCalm N κ N := fun l r _ x => by rw [doorForced_V_last]; exact Nat.zero_le _

open Classical in
/-- `1` at the only cut with three links of a run that can force a missing link. -/
noncomputable def doorForcedOnly (N : ℕ) (z : ℕ → MissKind) (j : ℕ) : ℕ := if ∃ s t, t < N ∧ DoorForcedLone z s t j then 1 else 0

/-- Along the sides from part `i` to part `i + n`. -/
theorem doorForced_V_sides : ∀ n i, i + n ≤ N → doorForcedV N κ l r i (l i) ≤ ∑ j ∈ Finset.Ico i (i + n), doorForcedMiss (κ j) (r j) (l (j + 1)) + doorForcedV N κ l r (i + n) (l (i + n)) := by
  intro n
  induction n with
  | zero => intro i _; simp
  | succ n ih =>
    intro i hi
    have a := ih (i + 1) (by omega)
    have b := doorForced_V_side (κ := κ) (l := l) (r := r) (show i < N by omega)
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    rw [show i + 1 + n = i + (n + 1) by omega] at a
    omega

/-- **Where missing links are forced**: at most one in each run with two or more cuts with three links, and in a run with only one such cut the tour itself has its missing link there. -/
theorem doorForced_few (T : DoorTurnsSides N κ true l r) (first : (κ 0).sort = .one) (last : (κ (N - 1)).sort = .one) (N0 : 0 < N) :
    doorForcedV N κ l r 0 (l 0) ≤ doorForcedCount DoorForcedTwice N (doorForcedSorts κ) 0 + ∑ j ∈ Finset.Ico 0 N, doorForcedOnly N (doorForcedSorts κ) j * doorForcedMiss (κ j) (r j) (l (j + 1)) := by
  suffices ∃ x, doorForcedV N κ l r 0 x ≤ doorForcedCount DoorForcedTwice N (doorForcedSorts κ) 0 + ∑ j ∈ Finset.Ico 0 N, doorForcedOnly N (doorForcedSorts κ) j * doorForcedMiss (κ j) (r j) (l (j + 1)) by
    obtain ⟨x, hx⟩ := this
    exact (doorForced_V_low (doorForced_V_aft T N0 (Or.inl first)) x).trans hx
  refine doorForced_runs (z := doorForcedSorts κ) (P := fun s => ∃ x, doorForcedV N κ l r s x ≤ doorForcedCount DoorForcedTwice N (doorForcedSorts κ) s + ∑ j ∈ Finset.Ico s N, doorForcedOnly N (doorForcedSorts κ) j * doorForcedMiss (κ j) (r j) (l (j + 1)))
    (Or.inl last) ⟨l (N - 1), ?_⟩ (fun s t R ht ⟨x, hx⟩ => ⟨l s, ?_⟩) (N - 1) 0 (by omega) N0 (Or.inl first)
  · rw [doorForced_V_fore_side T (by omega) (Or.inl last), show N - 1 + 1 = N by omega, doorForced_V_last]
    exact Nat.zero_le _
  · have st := R.lt
    have mono := doorForced_count_mono (Φ := DoorForcedTwice) (N := N) (z := doorForcedSorts κ) st.le
    have split := Finset.sum_Ico_consecutive (fun j => doorForcedOnly N (doorForcedSorts κ) j * doorForcedMiss (κ j) (r j) (l (j + 1))) st.le ht.le
    obtain ⟨y, hy⟩ := doorForced_V_opens (N := N) (κ := κ) (l := l) (r := r) (t - (s + 1)) (s + 1) (by omega) (fun j j1 j2 => R.mid j (by omega) (by omega)) x
    rw [show s + 1 + (t - (s + 1)) = t by omega] at hy
    rcases doorForced_fore_of R.fore with fo | out
    · rw [doorForced_V_fore_side T (by omega) fo]
      rcases doorForced_calm R ht fo with calm | tight
      · have := calm l r T y
        omega
      · by_cases twice : DoorForcedTwice (doorForcedSorts κ) s t
        · have := doorForced_count_add (Φ := DoorForcedTwice) (N := N) (i := t) twice st (by omega) ht
          have := doorForced_V_two T (N - (s + 1)) (s + 1) (by omega) y
          omega
        · obtain ⟨-, -, aft, slim, j, j1, j2, h3⟩ := id tight
          have only : ∀ i, s < i → i < t → doorForcedSorts κ i = .three → i = j := fun i i1 i2 h => by
            by_contra ne
            rcases lt_or_gt_of_ne ne with c | c
            · exact twice ⟨tight, i, j, i1, c, j2, h, h3⟩
            · exact twice ⟨tight, j, i, j1, c, i2, h3, h⟩
          have path := doorForced_V_sides (κ := κ) (l := l) (r := r) (N := N) (t - (s + 1)) (s + 1) (by omega)
          rw [show s + 1 + (t - (s + 1)) = t by omega] at path
          have low := doorForced_V_low (doorForced_V_aft T ht aft) x
          have le : ∑ j ∈ Finset.Ico (s + 1) t, doorForcedMiss (κ j) (r j) (l (j + 1)) ≤ ∑ j ∈ Finset.Ico (s + 1) t, doorForcedOnly N (doorForcedSorts κ) j * doorForcedMiss (κ j) (r j) (l (j + 1)) := Finset.sum_le_sum fun i hi => by
            have hi := Finset.mem_Ico.1 hi
            rcases slim i (by omega) hi.2 with h | h
            · rw [doorForced_miss_zero (doorForced_side T (by omega) (Or.inr h))]; exact Nat.zero_le _
            · have : doorForcedOnly N (doorForcedSorts κ) i = 1 := by
                unfold doorForcedOnly
                refine ite_eq_left ⟨s, t, ht, tight, ⟨by omega, hi.2⟩, h, fun a a1 a2 a3 => ?_⟩
                rw [only a a1 a2 a3, only i (by omega) hi.2 h]
              rw [this, one_mul]
          have sub := Finset.sum_eq_sum_Ico_succ_bot st fun j => doorForcedOnly N (doorForcedSorts κ) j * doorForcedMiss (κ j) (r j) (l (j + 1))

          omega
    · obtain ⟨u, hk⟩ := (doorForced_sort _).2.2.1 out
      have := doorForced_V_link (κ := κ) (l := l) (r := r) (x := l s) (c := y) (show s < N by omega) (by rw [doorThrees_xor, hk, (T s (by omega)).2.2.2 u hk]; simp [DoorTurnsKind.mask])
      omega

/-- The missing links of the arrival ports `σ` from part `i` on. -/
def doorForcedPath (N : ℕ) (κ : ℕ → DoorTurnsKind) (l r σ : ℕ → Bool) (i : ℕ) : ℕ := ∑ j ∈ Finset.Ico i N, doorForcedMiss (κ j) (σ j ^^ (l j ^^ r j)) (σ (j + 1))

theorem doorForced_path_low (σ : ℕ → Bool) : ∀ n i, i + n = N → doorForcedV N κ l r i (σ i) ≤ doorForcedPath N κ l r σ i := by
  intro n
  induction n with
  | zero => rintro i rfl; simp only [Nat.add_zero, doorForced_V_last]; exact Nat.zero_le _
  | succ n ih =>
    intro i hi
    have := ih (i + 1) (by omega)
    have := doorForced_V_le (κ := κ) (l := l) (r := r) (show i < N by omega) (σ i) (σ (i + 1))
    unfold doorForcedPath at *
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    omega

theorem doorForced_path_get : ∀ n i, i + n = N → ∀ x, ∃ σ : ℕ → Bool, σ i = x ∧ doorForcedPath N κ l r σ i = doorForcedV N κ l r i x := by
  intro n
  induction n with
  | zero => rintro i rfl x; exact ⟨fun _ => x, rfl, by simp [doorForcedPath, doorForced_V_last]⟩
  | succ n ih =>
    intro i hi x
    obtain ⟨c, hc⟩ := doorForced_V_get (κ := κ) (l := l) (r := r) (show i < N by omega) x
    obtain ⟨σ, h1, h2⟩ := ih (i + 1) (by omega) c
    refine ⟨Function.update σ i x, Function.update_self _ _ _, ?_⟩
    unfold doorForcedPath at *
    rw [Finset.sum_eq_sum_Ico_succ_bot (show i < N by omega), Function.update_self, Function.update_of_ne (by omega), h1, hc, ← h2]
    refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
    have := Finset.mem_Ico.1 hj
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

theorem doorForced_back_le (x : Bool) : ∃ y, doorForcedV N (doorTurnsBack N κ) (fun j => r (N - j)) (fun j => l (N - j)) 0 y ≤ doorForcedV N κ l r 0 x := by
  obtain ⟨σ, -, h⟩ := doorForced_path_get (N := N) (κ := κ) (l := l) (r := r) N 0 (by omega) x
  refine ⟨_, (doorForced_path_low (N := N) (κ := doorTurnsBack N κ) (l := fun j => r (N - j)) (r := fun j => l (N - j)) (fun j => σ (N - j) ^^ (l (N - j) ^^ r (N - j))) N 0 (by omega)).trans (le_of_eq ?_)⟩
  rw [← h]
  unfold doorForcedPath
  rw [← Finset.range_eq_Ico, ← Finset.sum_range_reflect _ N]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  unfold doorTurnsBack
  rw [doorForced_miss_rev]
  simp only [show N - (N - 1 - j) = j + 1 by omega, show N - (N - 1 - j + 1) = j by omega, show N - 1 - (N - 1 - j) = j by omega]
  congr 1
  cases σ (j + 1) <;> cases l (j + 1) <;> cases r (j + 1) <;> rfl

theorem doorForced_ends (first : (κ 0).sort = .one) (last : (κ (N - 1)).sort = .one) : (doorTurnsBack N κ 0).sort = .one ∧ (doorTurnsBack N κ (N - 1)).sort = .one := by
  have key : ∀ κ : DoorTurnsKind, κ.sort = .one → κ.rev.sort = .one := fun κ h => by
    obtain ⟨a, b, rfl⟩ := (doorForced_sort κ).1 h
    rfl
  unfold doorTurnsBack
  rw [Nat.sub_self]
  exact ⟨key _ last, key _ first⟩

/-- The same for ends that are single links or turns: the first cut fixes the port before it, and the last one the port behind it. -/
theorem doorForced_ends_of (first : DoorForcedAft (κ 0).sort) (last : DoorForcedFore (κ (N - 1)).sort) : DoorForcedAft (doorTurnsBack N κ 0).sort ∧ DoorForcedFore (doorTurnsBack N κ (N - 1)).sort := by
  unfold doorTurnsBack
  rw [Nat.sub_self]
  exact ⟨(doorForced_sort_rev _).2.2.1.2 last, (doorForced_sort_rev _).2.1.2 first⟩

/-- **The number of missing links is the same from both ends.** -/
theorem doorForced_V_back (T : DoorTurnsSides N κ true l r) (first : DoorForcedAft (κ 0).sort) (last : DoorForcedFore (κ (N - 1)).sort) (N0 : 0 < N) :
    doorForcedV N (doorTurnsBack N κ) (fun j => r (N - j)) (fun j => l (N - j)) 0 (r (N - 0)) = doorForcedV N κ l r 0 (l 0) := by
  obtain ⟨f1, f2⟩ := doorForced_ends_of first last
  obtain ⟨y, hy⟩ := doorForced_back_le (N := N) (κ := κ) (l := l) (r := r) (l 0)
  obtain ⟨z, hz⟩ := doorForced_back_le (N := N) (κ := doorTurnsBack N κ) (l := fun j => r (N - j)) (r := fun j => l (N - j)) (r (N - 0))
  refine le_antisymm ((doorForced_V_low (doorForced_V_aft T.rev N0 f1) y).trans hy) ((doorForced_V_low (doorForced_V_aft T N0 first) z).trans (le_trans (le_of_eq ?_) hz))
  refine doorForced_V_congr (fun i hi => ?_) (fun i hi => ?_) N 0 (by omega) z
  · unfold doorTurnsBack
    rw [doorTurns_rev_rev, show N - 1 - (N - 1 - i) = i by omega]
  · simp only [show N - (N - i) = i by omega, and_self]

/-- The runs read from the other end. -/
theorem doorForced_run_rev (hs : s < N) (ht : t < N) (h : DoorForcedRun (doorForcedSorts (doorTurnsBack N κ)) s t) : DoorForcedRun (doorForcedSorts κ) (N - 1 - t) (N - 1 - s) := by
  have st := h.lt
  refine ⟨by omega, (doorForced_sort_rev _).1.1 h.aft, (doorForced_sort_rev _).1.1 h.fore, fun j j1 j2 hj => h.mid (N - 1 - j) (by omega) (by omega) ?_⟩
  unfold doorForcedSorts doorTurnsBack
  rw [show N - 1 - (N - 1 - j) = j by omega]
  exact (doorForced_sort_rev _).1.2 hj

theorem doorForced_tight_rev (hs : s < N) (ht : t < N) (h : DoorForcedTight (doorForcedSorts (doorTurnsBack N κ)) s t) : DoorForcedTight (doorForcedSorts κ) (N - 1 - t) (N - 1 - s) := by
  obtain ⟨R, fo, af, slim, j, j1, j2, h3⟩ := h
  have st := R.lt
  refine ⟨doorForced_run_rev hs ht R, (doorForced_sort_rev _).2.2.1.1 af, (doorForced_sort_rev _).2.1.1 fo, fun i i1 i2 => ?_, N - 1 - j, by omega, by omega, (doorForced_sort_rev _).2.2.2.2.1.1 h3⟩
  have := slim (N - 1 - i) (by omega) (by omega)
  unfold doorForcedSorts doorTurnsBack at this
  rw [show N - 1 - (N - 1 - i) = i by omega] at this
  exact this.imp (doorForced_sort_rev _).2.2.2.1.1 (doorForced_sort_rev _).2.2.2.2.1.1

theorem doorForced_counts_rev : doorForcedCount DoorForcedBig N (doorForcedSorts (doorTurnsBack N κ)) 0 ≤ doorForcedCount DoorForcedBig N (doorForcedSorts κ) 0 ∧
    doorForcedCount DoorForcedTight N (doorForcedSorts (doorTurnsBack N κ)) 0 ≤ doorForcedCount DoorForcedTight N (doorForcedSorts κ) 0 ∧
    doorForcedCount DoorForcedTwice N (doorForcedSorts (doorTurnsBack N κ)) 0 ≤ doorForcedCount DoorForcedTwice N (doorForcedSorts κ) 0 := by
  refine ⟨doorForced_count_rev fun s t hs ht h => ?_, doorForced_count_rev fun s t hs ht h => doorForced_tight_rev hs ht h, doorForced_count_rev fun s t hs ht h => ?_⟩
  · obtain ⟨R, j, j1, j2, h⟩ := h
    exact ⟨doorForced_run_rev hs ht R, N - 1 - j, by omega, by omega, h.imp (doorForced_sort_rev _).2.2.2.2.2.1 (doorForced_sort_rev _).2.2.2.2.1.1⟩
  · obtain ⟨R, j, j', j1, j2, j3, h, h'⟩ := h
    exact ⟨doorForced_tight_rev hs ht R, N - 1 - j', N - 1 - j, by omega, by omega, by omega, (doorForced_sort_rev _).2.2.2.2.1.1 h', (doorForced_sort_rev _).2.2.2.2.1.1 h⟩

end Least

/-! ## What offline pays at a cut, and what the robot owes from a part on -/

section Account

/-- **Offline passes a cut an odd number of times**, as `DoorThreesOdd`; at a turn it pays for both the walk and the round trip of the robot, but `o`. -/
structure DoorForcedOdd (κ : DoorTurnsKind) (o : ℝ) (x : Bool → Bool → ℝ) (r l : Bool) (A : ℝ) : Prop where
  cut : ∀ c, κ = .cut c → DoorThreesOdd c o x r l A
  turn : κ.turns = 1 → max (κ.leg x false) (κ.leg x true) ≤ A + 4 / 10000000000 * o ∧ doorTurnsPay o (κ.leg x false) (κ.leg x true) ≤ A + o + 4 / 10000000000 * o
  low : κ.turns = 1 → 2 * min (κ.leg x false) (κ.leg x true) ≤ A + 4 / 10000000000 * o

/-- **Offline passes a cut an even number of times**, or leaves it out, as `DoorThreesEven`. -/
structure DoorForcedEven (κ : DoorTurnsKind) (o : ℝ) (x : Bool → Bool → ℝ) (A : ℝ) : Prop where
  cut : ∀ c, κ = .cut c → DoorThreesEven c o x A
  turn : κ.turns = 1 → max (κ.leg x false) (κ.leg x true) + 2 * o ≤ A + 4 / 10000000000 * o ∧ doorTurnsPay o (κ.leg x false) (κ.leg x true) + o ≤ A + 4 / 10000000000 * o

/-- **The part of `DoorForcedEven` that a walk of the robot uses.**  A cut that offline leaves out needs a smaller number here than for a round trip. -/
structure DoorForcedEvenWalk (κ : DoorTurnsKind) (o : ℝ) (x : Bool → Bool → ℝ) (A : ℝ) : Prop where
  one : ∀ a b, κ = .cut (.one a b) → x a b + 3 * o ≤ A
  walk : ∀ c, κ = .cut c → ¬ c.Solo → ∀ e π k, DoorCutsWalkOk c False o e π k x → k + o ≤ A + π + e * o + 4 / 10000000000 * o
  turn : κ.turns = 1 → max (κ.leg x false) (κ.leg x true) + 2 * o ≤ A + 4 / 10000000000 * o

theorem DoorForcedEven.walk {κ : DoorTurnsKind} {o : ℝ} {x : Bool → Bool → ℝ} {A : ℝ} (h : DoorForcedEven κ o x A) : DoorForcedEvenWalk κ o x A :=
  ⟨fun a b e => ((h.cut _ e).one a b rfl).1, fun c e hs => (h.cut c e).walk hs, fun e => (h.turn e).1⟩

theorem DoorForcedEvenWalk.back {κ : DoorTurnsKind} {o : ℝ} {x : Bool → Bool → ℝ} {A : ℝ} (h : DoorForcedEvenWalk κ o x A) : DoorForcedEvenWalk κ.rev o (fun a b => x b a) A := by
  refine ⟨fun a b e => ?_, fun c e hs e' π k W => ?_, fun e => ?_⟩
  · rcases κ with d | v | u
    · have : d.rev = .one a b := by simpa [DoorTurnsKind.rev] using e
      exact h.one b a (congrArg _ (doorCuts_rev_eq.1 this))
    · simp [DoorTurnsKind.rev] at e
    · simp [DoorTurnsKind.rev] at e
  · rcases κ with d | v | u
    · obtain rfl : d.rev = c := by simpa [DoorTurnsKind.rev] using e
      exact h.walk d rfl (by rwa [doorCuts_solo_rev] at hs) e' π k (W.rev id)
    · simp [DoorTurnsKind.rev] at e
    · simp [DoorTurnsKind.rev] at e
  · have e : κ.turns = 1 := by rwa [(doorTurns_rev_counts κ).2.1] at e
    rw [doorTurns_leg_rev e, doorTurns_leg_rev e]
    exact h.turn e

theorem DoorForcedOdd.back {κ : DoorTurnsKind} {o : ℝ} {x : Bool → Bool → ℝ} {r l : Bool} {A : ℝ} (h : DoorForcedOdd κ o x r l A) : DoorForcedOdd κ.rev o (fun a b => x b a) l r A := by
  refine ⟨fun c e => ?_, fun e => ?_, fun e => ?_⟩
  · rcases κ with d | v | u
    · have : d.rev = c := by simpa [DoorTurnsKind.rev] using e
      exact this ▸ (h.cut d rfl).back
    · simp [DoorTurnsKind.rev] at e
    · simp [DoorTurnsKind.rev] at e
  · have e : κ.turns = 1 := by rwa [(doorTurns_rev_counts κ).2.1] at e
    rw [doorTurns_leg_rev e, doorTurns_leg_rev e]
    exact h.turn e
  · have e : κ.turns = 1 := by rwa [(doorTurns_rev_counts κ).2.1] at e
    rw [doorTurns_leg_rev e, doorTurns_leg_rev e]
    exact h.low e

theorem DoorForcedEven.back {κ : DoorTurnsKind} {o : ℝ} {x : Bool → Bool → ℝ} {A : ℝ} (h : DoorForcedEven κ o x A) : DoorForcedEven κ.rev o (fun a b => x b a) A := by
  refine ⟨fun c e => ?_, fun e => ?_⟩
  · rcases κ with d | v | u
    · have : d.rev = c := by simpa [DoorTurnsKind.rev] using e
      exact this ▸ (h.cut d rfl).back
    · simp [DoorTurnsKind.rev] at e
    · simp [DoorTurnsKind.rev] at e
  · have e : κ.turns = 1 := by rwa [(doorTurns_rev_counts κ).2.1] at e
    rw [doorTurns_leg_rev e, doorTurns_leg_rev e]
    exact h.turn e

variable {N : ℕ} {κ : ℕ → DoorTurnsKind} {l r l' r' : ℕ → Bool} {o : ℝ} {X : ℕ → Bool → Bool → ℝ} {i e e₁ e' : ℕ} {x c : Bool} {t t' : Bool} {z k d d' : ℝ}

/-- What offline's own missing links count from part `i` on, as `doorThreesDue`. -/
def doorForcedDue (N : ℕ) (κ : ℕ → DoorTurnsKind) (l r : ℕ → Bool) (i : ℕ) (t : Bool) : ℕ :=
  doorForcedV N κ l r i (l i) + bif t then doorForcedV N κ l r i (l i) else min (doorForcedV N κ l r i false) (doorForcedV N κ l r i true) + 1

/-- The cuts that fix the port behind them: a single link and a cut `into`.  A walk of the robot gains one more `o` at each against a closed tour. -/
def doorForcedGift : DoorTurnsKind → ℕ
  | .cut (.one _ _) => 1
  | .into _ => 1
  | _ => 0

/-- **What the robot owes from the port `x` of part `i` on**, as `DoorThreesTail`.  New is the number `d`: it counts the single links behind part `i`, less the runs there that can force a missing link. -/
structure DoorForcedTail (N : ℕ) (κ : ℕ → DoorTurnsKind) (o : ℝ) (l r : ℕ → Bool) (X : ℕ → Bool → Bool → ℝ) (i : ℕ) (x : Bool) (t : Bool) (e : ℕ) (d z : ℝ) : Prop where
  low : z ≤ 9 * ((N : ℝ) - i) * o
  odd : ∀ (A : ℕ → ℝ) (l' r' : ℕ → Bool), DoorTurnsSides N κ true l' r' → (∀ j, i ≤ j → j < N → DoorForcedOdd (κ j) o (X j) (r' j) (l' (j + 1)) (A j)) →
    z + (doorForcedDue N κ l' r' i t : ℝ) * o + d * o ≤ ∑ j ∈ Finset.Ico i N, A j + 2 * (doorForcedV N κ l r i x : ℝ) * o + ((N : ℝ) - i) * (4 / 10000000000 * o)
  even : ∀ A : ℕ → ℝ, (∀ j, i ≤ j → j < N → DoorForcedEvenWalk (κ j) o (X j) (A j)) →
    z + ((N : ℝ) - i + doorTurnsSum doorForcedGift N κ i + 1) * o ≤ ∑ j ∈ Finset.Ico i N, A j + (2 * (doorForcedV N κ l r i x : ℝ) + e) * o + ((N : ℝ) - i) * (4 / 10000000000 * o)

/-- The robot may owe less. -/
theorem DoorForcedTail.weak (o0 : 0 < o) (hi : i ≤ N) (he : e ≤ e') (hd : d' ≤ d) (ht : t = t' ∨ t' = true) (h : DoorForcedTail N κ o l r X i x t e d z) : DoorForcedTail N κ o l r X i x t' e' d' z := by
  have hd := mul_le_mul_of_nonneg_right hd o0.le
  refine ⟨h.low, fun A l' r' T hA => ?_, fun A hA => ?_⟩
  · have a := h.odd A l' r' T hA
    have two := doorForced_V_two T (N - i) i (by omega)
    have : doorForcedDue N κ l' r' i t' ≤ doorForcedDue N κ l' r' i t := by
      rcases ht with rfl | rfl
      · exact le_rfl
      · unfold doorForcedDue
        cases t
        · have t1 := two false
          have t2 := two true
          simp only [Bool.cond_true, Bool.cond_false]; omega
        · exact le_rfl
    have := doorThrees_cast o0 this
    linarith
  · have a := h.even A hA
    have := doorThrees_cast o0 he
    linarith

/-- Where the side of every tour is a best port, a robot without a detour owes `o` more than one that has to detour. -/
theorem DoorForcedTail.calm (o0 : 0 < o) (hc : DoorForcedCalm N κ i) (h : DoorForcedTail N κ o l r X i x false e d z) : DoorForcedTail N κ o l r X i x true e (d + 1) z := by
  refine ⟨h.low, fun A l' r' T hA => ?_, h.even⟩
  have a := h.odd A l' r' T hA
  have : doorForcedDue N κ l' r' i true + 1 ≤ doorForcedDue N κ l' r' i false := by
    have a := hc l' r' T false
    have b := hc l' r' T true
    unfold doorForcedDue
    simp only [Bool.cond_true, Bool.cond_false]; omega
  have := doorThrees_cast o0 this
  push_cast at this
  linarith

/-- Offline has no link between its odd ports: they are the bad ports of a cut with three links. -/
theorem doorForced_bad_of (T : DoorTurnsSides N κ true l r) (hi : i < N) (h : ¬ (κ i).mask (r i) (l (i + 1)) = true) : κ i = .cut (.three (r i) (l (i + 1))) := by
  have a : ¬ DoorForcedFix (κ i).sort := fun h' => h (doorForced_side T hi (Or.inl h'))
  have b : (κ i).sort ≠ .pair := fun h' => h (doorForced_side T hi (Or.inr h'))
  obtain ⟨c, hk, hs⟩ := doorForced_open a
  rcases (doorCuts_kinds c).resolve_left hs with rfl | rfl | ⟨u, v, rfl⟩
  · rw [hk] at b; exact absurd rfl b
  · rw [hk] at h; exact absurd rfl h
  · rw [hk] at h ⊢
    simp only [DoorTurnsKind.mask, DoorCutsKind.mask, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]

theorem doorForced_ones {c' : DoorCutsKind} (hk : κ i = .cut c') (hs : ¬ c'.Solo) : (κ i).ones = 0 := by
  rw [hk]
  cases c' with
  | one a b => exact absurd ⟨a, b, rfl⟩ hs
  | _ => rfl

theorem doorForced_gift_open {c' : DoorCutsKind} (hk : κ i = .cut c') (hs : ¬ c'.Solo) : doorForcedGift (κ i) = 0 := by
  rw [hk]
  cases c' with
  | one a b => exact absurd ⟨a, b, rfl⟩ hs
  | _ => rfl

theorem doorForced_V_min (hi : i < N) (h : ¬ DoorForcedFix (κ i).sort) :
    min (doorForcedV N κ l r i false) (doorForcedV N κ l r i true) ≤ min (doorForcedV N κ l r (i + 1) false) (doorForcedV N κ l r (i + 1) true) := by
  have : ∀ c, min (doorForcedV N κ l r i false) (doorForcedV N κ l r i true) ≤ doorForcedV N κ l r (i + 1) c := fun c => by
    obtain ⟨a, ha⟩ := doorForced_V_open (κ := κ) (l := l) (r := r) hi h c
    refine le_trans ?_ ha
    cases a
    exacts [min_le_left _ _, min_le_right _ _]
  exact le_min (this _) (this _)

/-- **One step over one link** of an open cut. -/
theorem DoorForcedTail.link {γ : DoorCutsKind} (o0 : 0 < o) (hi : i < N) (hκ : κ i = .cut γ) (hs : ¬ γ.Solo) (hx : DoorCutsNum γ o (X i)) {a b : Bool} (m : γ.mask a b = true) (hk : k = X i a b)
    (W : DoorCutsWalkOk γ False o e₁ 0 k (X i)) (hv : doorForcedV N κ l r (i + 1) c ≤ doorForcedV N κ l r i x) (he : e₁ + e ≤ e')
    (ht : t = true → ∀ u v, γ = .three u v → k + 2 * o ≤ 2 * doorThreesSum u v (X i) - 4 * o) (h : DoorForcedTail N κ o l r X (i + 1) c t e d z) : DoorForcedTail N κ o l r X i x t e' d (k + z) := by
  have kb := (hx a b m).2
  rw [← hk] at kb
  have hv := doorThrees_cast o0 hv
  unfold fullCutsBand at kb
  refine ⟨?_, fun A l' r' T hA => ?_, fun A hA => ?_⟩
  · have := h.low; push_cast at this; linarith
  · have h0 := h.odd A l' r' T fun j h1 h2 => hA j (by omega) h2
    have c0 := (hA i le_rfl hi).cut γ hκ
    have v1 := doorForced_V_side (κ := κ) (l := l') (r := r') hi
    have m1 := doorForced_V_min (κ := κ) (l := l') (r := r') hi (doorForced_open_not hκ hs)
    rw [Finset.sum_eq_sum_Ico_succ_bot hi]
    push_cast at h0
    by_cases g : (κ i).mask (r' i) (l' (i + 1)) = true
    · rw [doorForced_miss_zero g, zero_add] at v1
      have : doorForcedDue N κ l' r' i t ≤ doorForcedDue N κ l' r' (i + 1) t := by
        unfold doorForcedDue
        cases t <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
      have := doorThrees_cast o0 this
      obtain ⟨a', b', m', h'⟩ := c0.link hs
      have := (hx a' b' m').1
      linarith
    · have hb : γ = .three (r' i) (l' (i + 1)) := by have := doorForced_bad_of T hi g; rw [hκ] at this; simpa using this
      have b0 := c0.bad _ _ hb rfl rfl
      have v2 := doorForced_miss_le T hi
      cases t
      · have : doorForcedDue N κ l' r' i false ≤ doorForcedDue N κ l' r' (i + 1) false + 1 := by
          unfold doorForcedDue
          simp only [Bool.cond_false]; omega
        have := doorThrees_cast o0 this
        push_cast at this
        have l1 := (doorThrees_link_le (hb ▸ hx) (hb ▸ m)).1
        have := (hx a b m).1
        rw [← hk] at l1 this
        linarith
      · have : doorForcedDue N κ l' r' i true ≤ doorForcedDue N κ l' r' (i + 1) true + 2 := by
          unfold doorForcedDue
          simp only [Bool.cond_true]; omega
        have := doorThrees_cast o0 this
        push_cast at this
        have := ht rfl _ _ hb
        linarith
  · have h0 := h.even A fun j h1 h2 => hA j (by omega) h2
    have := (hA i le_rfl hi).walk γ hκ hs _ _ _ W
    have he := doorThrees_cast o0 he
    rw [Finset.sum_eq_sum_Ico_succ_bot hi, doorTurns_sum_step _ hi, doorForced_gift_open hκ hs]
    push_cast at h0 he ⊢
    linarith

/-- **One step over a single link.** -/
theorem DoorForcedTail.solo (T₀ : DoorTurnsSides N κ true l r) (o0 : 0 < o) (hi : i < N) {a b : Bool} (hk : κ i = .cut (.one a b)) (hx : DoorCutsNum (.one a b) o (X i))
    (h : DoorForcedTail N κ o l r X (i + 1) (l (i + 1)) true 1 d z) : DoorForcedTail N κ o l r X i (l i) false 0 d (X i a b + z) := by
  have so : (κ i).sort = .one := by rw [hk]; rfl
  have kb := (hx a b (by simp [DoorCutsKind.mask])).2
  have hv := doorForced_V_fore_side T₀ hi (Or.inl so)
  unfold fullCutsBand at kb
  refine ⟨?_, fun A l' r' T hA => ?_, fun A hA => ?_⟩
  · have := h.low; push_cast at this; linarith
  · have h0 := h.odd A l' r' T fun j h1 h2 => hA j (by omega) h2
    have c0 := (((hA i le_rfl hi).cut _ hk).one a b rfl).1
    have v1 := doorForced_V_fore_side T hi (Or.inl so)
    have : doorForcedDue N κ l' r' i false ≤ doorForcedDue N κ l' r' (i + 1) true + 1 := by
      have m1 : min (doorForcedV N κ l' r' i false) (doorForcedV N κ l' r' i true) ≤ doorForcedV N κ l' r' i (l' i) := by cases l' i; exacts [min_le_left _ _, min_le_right _ _]
      unfold doorForcedDue
      simp only [Bool.cond_true, Bool.cond_false]; omega
    have := doorThrees_cast o0 this
    rw [Finset.sum_eq_sum_Ico_succ_bot hi, hv]
    push_cast at h0 this
    linarith
  · have h0 := h.even A fun j h1 h2 => hA j (by omega) h2
    have := (hA i le_rfl hi).one a b hk
    have on : doorForcedGift (κ i) = 1 := by rw [hk]; rfl
    rw [Finset.sum_eq_sum_Ico_succ_bot hi, doorTurns_sum_step _ hi, on, hv]
    push_cast at h0 ⊢
    linarith

/-- **One step over a turn.**  `d` changes by what offline's missing links count before and behind the turn, and by `g` if the robot takes a link that is cheap enough. -/
theorem DoorForcedTail.turn_gain {g : ℝ} (o0 : 0 < o) (hi : i < N) (ht : (κ i).turns = 1) (hx : DoorTurnsNum (κ i) o (X i)) (hk : k ≤ max ((κ i).leg (X i) false) ((κ i).leg (X i) true)) (hg : g = 0 ∨ k + g * o ≤ 2 * min ((κ i).leg (X i) false) ((κ i).leg (X i) true))
    (hv : doorForcedV N κ l r (i + 1) c ≤ doorForcedV N κ l r i x) (hd : ∀ l' r', DoorTurnsSides N κ true l' r' → (doorForcedDue N κ l' r' i t' : ℝ) + d' ≤ doorForcedDue N κ l' r' (i + 1) t + d + g) (he : doorForcedGift (κ i) + e ≤ e' + 1)
    (h : DoorForcedTail N κ o l r X (i + 1) c t e d z) : DoorForcedTail N κ o l r X i x t' e' d' (k + z) := by
  have kb := hk.trans (max_le (doorTurns_leg_num ht hx false).2 (doorTurns_leg_num ht hx true).2)
  have hv := doorThrees_cast o0 hv
  unfold fullCutsBand at kb
  refine ⟨?_, fun A l' r' T hA => ?_, fun A hA => ?_⟩
  · have := h.low; push_cast at this; linarith
  · have h0 := h.odd A l' r' T fun j h1 h2 => hA j (by omega) h2
    have c0 : k + g * o ≤ A i + 4 / 10000000000 * o := by
      rcases hg with rfl | hg
      · have := ((hA i le_rfl hi).turn ht).1
        linarith
      · exact hg.trans ((hA i le_rfl hi).low ht)
    have := mul_le_mul_of_nonneg_right (hd l' r' T) o0.le
    rw [Finset.sum_eq_sum_Ico_succ_bot hi]
    push_cast at h0
    linarith
  · have h0 := h.even A fun j h1 h2 => hA j (by omega) h2
    have c0 := (hA i le_rfl hi).turn ht
    have he := doorThrees_cast o0 he
    rw [Finset.sum_eq_sum_Ico_succ_bot hi, doorTurns_sum_step _ hi]
    push_cast at h0 he ⊢
    linarith

/-- One step over a turn, over any of its links. -/
theorem DoorForcedTail.turn (o0 : 0 < o) (hi : i < N) (ht : (κ i).turns = 1) (hx : DoorTurnsNum (κ i) o (X i)) (hk : k ≤ max ((κ i).leg (X i) false) ((κ i).leg (X i) true)) (hv : doorForcedV N κ l r (i + 1) c ≤ doorForcedV N κ l r i x)
    (hd : ∀ l' r', DoorTurnsSides N κ true l' r' → (doorForcedDue N κ l' r' i t' : ℝ) + d' ≤ doorForcedDue N κ l' r' (i + 1) t + d) (he : doorForcedGift (κ i) + e ≤ e' + 1) (h : DoorForcedTail N κ o l r X (i + 1) c t e d z) : DoorForcedTail N κ o l r X i x t' e' d' (k + z) :=
  h.turn_gain (g := 0) o0 hi ht hx hk (Or.inl rfl) hv (fun l' r' T => by rw [add_zero]; exact hd l' r' T) he

/-- **The detour**: three passages over a cut with three links, where `DoorThreesRule` says so or behind the last chance. -/
theorem DoorForcedTail.detour (o0 : 0 < o) (hi : i < N) {u v : Bool} (hk : κ i = .cut (.three u v)) (hx : DoorCutsNum (.three u v) o (X i)) (hv : doorForcedV N κ l r (i + 1) v + 1 ≤ doorForcedV N κ l r i x)
    (rule : DoorThreesRule o u v (X i) ∨ DoorForcedPlain N κ (i + 1)) (h : DoorForcedTail N κ o l r X (i + 1) v false 0 d z) : DoorForcedTail N κ o l r X i x true 1 d (doorThreesSum u v (X i) + z) := by
  have hs : ¬ (DoorCutsKind.three u v).Solo := doorCuts_not_solo (Or.inr (Or.inr ⟨u, v, rfl⟩))
  obtain ⟨⟨p1, p1'⟩, ⟨p2, p2'⟩, ⟨p3, p3'⟩⟩ := doorThrees_num hx
  have hv := doorThrees_cast o0 hv
  unfold fullCutsBand at p1' p2' p3'
  refine ⟨?_, fun A l' r' T hA => ?_, fun A hA => ?_⟩
  · have := h.low; push_cast at this; unfold doorThreesSum; linarith
  · have h0 := h.odd A l' r' T fun j h1 h2 => hA j (by omega) h2
    have c0 := (hA i le_rfl hi).cut _ hk
    have v1 := doorForced_V_side (κ := κ) (l := l') (r := r') hi
    have n1 := doorForced_V_near (l := l') (r := r') hi hk hs (l' i) false
    have n2 := doorForced_V_near (l := l') (r := r') hi hk hs (l' i) true
    rw [Finset.sum_eq_sum_Ico_succ_bot hi]
    push_cast at h0 hv
    by_cases g : (κ i).mask (r' i) (l' (i + 1)) = true
    · rw [doorForced_miss_zero g, zero_add] at v1
      by_cases q : doorForcedV N κ l' r' i (l' i) ≤ min (doorForcedV N κ l' r' (i + 1) false) (doorForcedV N κ l' r' (i + 1) true)
      · have : doorForcedDue N κ l' r' i true + 1 ≤ doorForcedDue N κ l' r' (i + 1) false := by
          unfold doorForcedDue
          simp only [Bool.cond_true, Bool.cond_false]; omega
        have due := doorThrees_cast o0 this
        obtain ⟨a', b', m', h'⟩ := c0.link hs
        have l1 := (doorThrees_link_le hx m').2
        have := (hx a' b' m').1
        unfold fullCutsBand at l1
        push_cast at due
        linarith
      · have ru : r' i = u := by
          by_contra ne
          refine q (le_min ?_ ?_) <;> refine doorForced_V_link hi ?_ <;> rw [doorThrees_xor, hk] <;> simp [DoorTurnsKind.mask, DoorCutsKind.mask, ne]
        rcases rule with rule | pl
        · have : doorForcedDue N κ l' r' i true ≤ doorForcedDue N κ l' r' (i + 1) false := by
            unfold doorForcedDue
            simp only [Bool.cond_true, Bool.cond_false]; omega
          have := doorThrees_cast o0 this
          have := c0.left u v rfl ru
          unfold doorThreesSum
          linarith
        · have pl := doorForced_V_plain T pl
          exact absurd (le_min (by cases h : l' (i + 1) <;> rw [h] at pl v1 <;> simp only [Bool.not_false, Bool.not_true] at pl <;> omega)
            (by cases h : l' (i + 1) <;> rw [h] at pl v1 <;> simp only [Bool.not_false, Bool.not_true] at pl <;> omega)) q
    · have hb := doorForced_bad_of T hi g
      rw [hk] at hb
      obtain ⟨e1, e2⟩ : u = r' i ∧ v = l' (i + 1) := by simpa using hb
      have b0 := c0.bad u v rfl e1.symm e2.symm
      have v2 := doorForced_miss_le T hi
      have : doorForcedDue N κ l' r' i true ≤ doorForcedDue N κ l' r' (i + 1) false + 1 := by
        unfold doorForcedDue
        simp only [Bool.cond_true, Bool.cond_false]; omega
      have := doorThrees_cast o0 this
      push_cast at this
      unfold doorThreesSum at *
      linarith
  · have h0 := h.even A fun j h1 h2 => hA j (by omega) h2
    have := (hA i le_rfl hi).walk _ hk hs 1 (2 * o) (doorThreesSum u v (X i)) (doorCuts_walk_bad hx o0)
    rw [Finset.sum_eq_sum_Ico_succ_bot hi, doorTurns_sum_step _ hi, doorForced_gift_open hk hs]
    push_cast at h0 hv ⊢
    linarith

/-! ### Whole rows -/

/-- **What a walk through the whole row owes**, if it pays `z` for the cuts, as `DoorThreesWalkRow`.  Against a closed tour it keeps `c` more. -/
structure DoorForcedWalkRow (N : ℕ) (κ : ℕ → DoorTurnsKind) (o : ℝ) (l r : ℕ → Bool) (X : ℕ → Bool → Bool → ℝ) (c : ℕ) (z : ℝ) : Prop where
  low : z ≤ 9 * N * o
  odd : ∀ (A : ℕ → ℝ) (l' r' : ℕ → Bool), DoorTurnsSides N κ true l' r' → (∀ j < N, DoorForcedOdd (κ j) o (X j) (r' j) (l' (j + 1)) (A j)) →
    z + (2 * (doorForcedV N κ l' r' 0 (l' 0) : ℝ) + 1) * o ≤ ∑ j ∈ Finset.range N, A j + 2 * (doorForcedV N κ l r 0 (l 0) : ℝ) * o + N * (4 / 10000000000 * o)
  even : ∀ A : ℕ → ℝ, (∀ j < N, DoorForcedEvenWalk (κ j) o (X j) (A j)) →
    z + ((N : ℝ) + doorTurnsSum DoorTurnsKind.ones N κ 0 + c + 1) * o ≤ ∑ j ∈ Finset.range N, A j + 2 * (doorForcedV N κ l r 0 (l 0) : ℝ) * o + N * (4 / 10000000000 * o)

/-- **What a round trip through the whole row owes**, if it pays `z` for the cuts, as `DoorThreesRoundRow`.  `ρ` is what it has to keep against an offline walk, and `c` what the walk of the robot keeps for it. -/
structure DoorForcedRoundRow (N : ℕ) (κ : ℕ → DoorTurnsKind) (o : ℝ) (X : ℕ → Bool → Bool → ℝ) (ρ c : ℕ) (z : ℝ) : Prop where
  low : z ≤ 9 * N * o
  odd : ∀ (A : ℕ → ℝ) (l' r' : ℕ → Bool), DoorTurnsSides N κ true l' r' → (∀ j < N, DoorForcedOdd (κ j) o (X j) (r' j) (l' (j + 1)) (A j)) →
    z + (2 * (doorForcedV N κ l' r' 0 (l' 0) : ℝ) + ρ) * o ≤ ∑ j ∈ Finset.range N, A j + ((N : ℝ) + doorTurnsSum DoorTurnsKind.ones N κ 0 + c) * o + N * (4 / 10000000000 * o)
  even : ∀ A : ℕ → ℝ, (∀ j < N, DoorForcedEven (κ j) o (X j) (A j)) →
    z + ((doorTurnsSum DoorTurnsKind.ones N κ 0 : ℝ) + 1) * o ≤ ∑ j ∈ Finset.range N, A j + N * (4 / 10000000000 * o)

theorem DoorForcedTail.row {c : ℕ} (o0 : 0 < o) (hc : doorTurnsSum DoorTurnsKind.ones N κ 0 + c ≤ doorTurnsSum doorForcedGift N κ 0) (h : DoorForcedTail N κ o l r X 0 (l 0) false 0 d z) (hd : 0 ≤ d) (first : DoorForcedAft (κ 0).sort) (N0 : 0 < N) : DoorForcedWalkRow N κ o l r X c z := by
  have hd := mul_nonneg hd o0.le
  refine ⟨by simpa using h.low, fun A l' r' T hA => ?_, fun A hA => ?_⟩
  · have := h.odd A l' r' T fun j _ => hA j
    have e : doorForcedDue N κ l' r' 0 false = 2 * doorForcedV N κ l' r' 0 (l' 0) + 1 := by
      have low := doorForced_V_low (doorForced_V_aft T N0 first)
      have a := low false
      have b := low true
      have : min (doorForcedV N κ l' r' 0 false) (doorForcedV N κ l' r' 0 true) ≤ doorForcedV N κ l' r' 0 (l' 0) := by cases l' 0; exacts [min_le_left _ _, min_le_right _ _]
      unfold doorForcedDue
      simp only [Bool.cond_false]; omega
    rw [e, ← Finset.range_eq_Ico] at this
    push_cast at this
    linarith
  · have := h.even A fun j _ => hA j
    have hc := doorThrees_cast o0 hc
    rw [← Finset.range_eq_Ico] at this
    push_cast at this hc
    linarith

theorem doorForced_flip_odd {A : ℕ → ℝ} {X' : ℕ → Bool → Bool → ℝ} (hX : ∀ j < N, X' j = fun a b => X (N - 1 - j) b a) (hA : ∀ j < N, DoorForcedOdd (κ j) o (X j) (r' j) (l' (j + 1)) (A j)) :
    ∀ j < N, DoorForcedOdd (doorTurnsBack N κ j) o (X' j) (l' (N - j)) (r' (N - (j + 1))) (A (N - 1 - j)) := fun j hj => by
  have := (hA (N - 1 - j) (by omega)).back
  rw [hX j hj, show N - j = N - 1 - j + 1 by omega, show N - (j + 1) = N - 1 - j by omega]
  exact this

theorem doorForced_flip_even {A : ℕ → ℝ} {X' : ℕ → Bool → Bool → ℝ} (hX : ∀ j < N, X' j = fun a b => X (N - 1 - j) b a) (hA : ∀ j < N, DoorForcedEven (κ j) o (X j) (A j)) :
    ∀ j < N, DoorForcedEven (doorTurnsBack N κ j) o (X' j) (A (N - 1 - j)) := fun j hj => by
  rw [hX j hj]
  exact (hA (N - 1 - j) (by omega)).back

theorem doorForced_flip_even_walk {A : ℕ → ℝ} {X' : ℕ → Bool → Bool → ℝ} (hX : ∀ j < N, X' j = fun a b => X (N - 1 - j) b a) (hA : ∀ j < N, DoorForcedEvenWalk (κ j) o (X j) (A j)) :
    ∀ j < N, DoorForcedEvenWalk (doorTurnsBack N κ j) o (X' j) (A (N - 1 - j)) := fun j hj => by
  rw [hX j hj]
  exact (hA (N - 1 - j) (by omega)).back

/-- A walk from the other end owes the same. -/
theorem DoorForcedWalkRow.back {c : ℕ} {X' : ℕ → Bool → Bool → ℝ} (T : DoorTurnsSides N κ true l r) (first : DoorForcedAft (κ 0).sort) (last : DoorForcedFore (κ (N - 1)).sort) (N0 : 0 < N) (hX : ∀ j < N, X' j = fun a b => X (N - 1 - j) b a)
    (h : DoorForcedWalkRow N (doorTurnsBack N κ) o (fun j => r (N - j)) (fun j => l (N - j)) X' c z) : DoorForcedWalkRow N κ o l r X c z := by
  refine ⟨h.low, fun A l' r' T' hA => ?_, fun A hA => ?_⟩
  · have := h.odd (fun j => A (N - 1 - j)) _ _ T'.rev (doorForced_flip_odd hX hA)
    rw [Finset.sum_range_reflect] at this
    simp only [doorForced_V_back T first last N0, doorForced_V_back T' first last N0] at this
    exact this
  · have := h.even (fun j => A (N - 1 - j)) (doorForced_flip_even_walk hX hA)
    rw [Finset.sum_range_reflect, doorTurns_sum_rev _ fun k => (doorTurns_rev_counts k).1] at this
    simp only [doorForced_V_back T first last N0] at this
    exact this

/-- A round trip from the other end owes the same. -/
theorem DoorForcedRoundRow.back {ρ c : ℕ} {X' : ℕ → Bool → Bool → ℝ} (first : DoorForcedAft (κ 0).sort) (last : DoorForcedFore (κ (N - 1)).sort) (N0 : 0 < N) (hX : ∀ j < N, X' j = fun a b => X (N - 1 - j) b a)
    (h : DoorForcedRoundRow N (doorTurnsBack N κ) o X' ρ c z) : DoorForcedRoundRow N κ o X ρ c z := by
  refine ⟨h.low, fun A l' r' T' hA => ?_, fun A hA => ?_⟩
  · have := h.odd (fun j => A (N - 1 - j)) _ _ T'.rev (doorForced_flip_odd hX hA)
    rw [Finset.sum_range_reflect, doorTurns_sum_rev _ fun k => (doorTurns_rev_counts k).1] at this
    simp only [doorForced_V_back T' first last N0] at this
    exact this
  · have := h.even (fun j => A (N - 1 - j)) (doorForced_flip_even hX hA)
    rw [Finset.sum_range_reflect, doorTurns_sum_rev _ fun k => (doorTurns_rev_counts k).1] at this
    exact this

theorem doorForced_fix_one {κ : DoorTurnsKind} (h : DoorForcedFix κ.sort) : 1 ≤ κ.ones + κ.turns := by
  rcases κ with c | v | u
  · cases c <;> simp [DoorTurnsKind.ones, DoorTurnsKind.turns, DoorForcedFix, DoorTurnsKind.sort] at h ⊢
  · simp [DoorTurnsKind.turns]
  · simp [DoorTurnsKind.turns]

/-- **What a cut may cost a round trip**, as `DoorTurnsRoundCut`; where the port behind the cut is given (`e = 1`), also against offline's three passages of a cut with three links. -/
def DoorForcedRoundCut (κ : DoorTurnsKind) (o : ℝ) (e : ℕ) (k : (Bool → Bool → ℝ) → ℝ) : Prop :=
  (∀ c, κ = .cut c → (∀ a b, c = .one a b → e = 0 ∧ ∀ x, k x = 2 * x a b) ∧ (¬ c.Solo → ∀ x, DoorCutsNum c o x → DoorCutsRoundOk c (1 ≤ e) o e (k x) x)) ∧
    (κ.turns = 1 → e = 0 ∧ ∀ x, k x = doorTurnsPay o (κ.leg x false) (κ.leg x true))

/-- **One cut of a round trip against a tour that walks.**  If offline's missing link is at the cut where the port is given, only one of the two is lost. -/
theorem doorForced_cut_odd (T : DoorTurnsSides N κ true l r) (o0 : 0 < o) (hi : i < N) {k : (Bool → Bool → ℝ) → ℝ} {x : Bool → Bool → ℝ} {A : ℝ} (hx : DoorTurnsNum (κ i) o x) (C : DoorForcedRoundCut (κ i) o e k) (he : e ≤ 1) (h : DoorForcedOdd (κ i) o x (r i) (l (i + 1)) A) :
    k x + (doorForcedMiss (κ i) (r i) (l (i + 1)) : ℝ) * o + (κ i).ones * o ≤ A + o + ((e * (1 - doorForcedMiss (κ i) (r i) (l (i + 1))) : ℕ) : ℝ) * o + 4 / 10000000000 * o := by
  by_cases ht : (κ i).turns = 1
  · have m : doorForcedMiss (κ i) (r i) (l (i + 1)) = 0 := doorForced_miss_zero (doorForced_side T hi (Or.inl (by
      revert ht; cases κ i with
      | cut c => intro ht; simp [DoorTurnsKind.turns] at ht
      | into v => intro _; exact Or.inr (Or.inl rfl)
      | out u => intro _; exact Or.inr (Or.inr rfl))))
    have on : (κ i).ones = 0 := by
      revert ht
      cases κ i with
      | cut c => intro ht; simp [DoorTurnsKind.turns] at ht
      | _ => intro _; rfl
    have := (h.turn ht).2
    rw [(C.2 ht).2, (C.2 ht).1, m, on]
    push_cast; linarith
  · obtain ⟨c, hk⟩ : ∃ c, κ i = .cut c := by cases hk : κ i <;> rw [hk] at ht <;> first | exact ⟨_, rfl⟩ | exact absurd rfl ht
    have c0 := h.cut c hk
    by_cases hs : c.Solo
    · obtain ⟨a, b, rfl⟩ := hs
      obtain ⟨e0, hk'⟩ := (C.1 _ hk).1 a b rfl
      have m : doorForcedMiss (κ i) (r i) (l (i + 1)) = 0 := doorForced_miss_zero (doorForced_side T hi (Or.inl (by rw [hk]; exact Or.inl rfl)))
      have on : (κ i).ones = 1 := by rw [hk]; rfl
      have := (c0.one a b rfl).2
      rw [hk', e0, m, on]
      push_cast; linarith
    · have hx : DoorCutsNum c o x := fun a b m => hx a b (by rw [hk]; exact m)
      have R := (C.1 _ hk).2 hs _ hx
      rw [doorForced_ones hk hs]
      by_cases g : (κ i).mask (r i) (l (i + 1)) = true
      · obtain ⟨a, b, m, h⟩ := c0.link hs
        have := R.link a b m
        rw [doorForced_miss_zero g]
        push_cast; linarith
      · have hb := doorForced_bad_of T hi g
        have hb' : c = .three (r i) (l (i + 1)) := by rw [hk] at hb; simpa using hb
        have b0 := c0.bad _ _ hb' rfl rfl
        have m : doorForcedMiss (κ i) (r i) (l (i + 1)) = 1 := by rw [hk]; exact doorThrees_miss_one hs (by rw [hk] at g; exact g)
        rw [m]
        revert hb' b0
        generalize r i = u
        generalize l (i + 1) = v
        intro hb' b0
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 he with rfl | rfl
        · rw [hb'] at R hx
          obtain ⟨⟨p1, -⟩, ⟨p2, -⟩, ⟨p3, -⟩⟩ := doorThrees_num hx
          have := R.both (u ^^ !v)
          unfold doorThreesSum at b0
          push_cast at this ⊢
          cases u <;> cases v <;> simp only [Bool.not_false, Bool.not_true, Bool.xor_true, Bool.xor_false] at * <;> linarith [this rfl rfl]
        · have := R.lone le_rfl u v hb'
          unfold doorThreesSum at b0
          push_cast at this ⊢
          linarith

/-- A round trip pays at most `9 o` at a cut. -/
theorem doorForced_cut_low {j : ℕ} {k : (Bool → Bool → ℝ) → ℝ} {x : Bool → Bool → ℝ} (o0 : 0 < o) (hx : DoorTurnsNum (κ j) o x) (C : DoorForcedRoundCut (κ j) o e k) (he : e ≤ 1) : k x ≤ 9 * o := by
  have ej := doorThrees_cast o0 (he)
  push_cast at ej
  by_cases ht : (κ j).turns = 1
  · have a1 := doorTurns_leg_num ht hx false
    have a2 := doorTurns_leg_num ht hx true
    rw [(C.2 ht).2, doorTurns_pay_le o0 a1 a2]
    have m := max_le a1.2 a2.2
    have := min_le_left (2 * max ((κ j).leg x false) ((κ j).leg x true)) (2 * min ((κ j).leg x false) ((κ j).leg x true) + (1 + 4 / 10000000000) * o)
    unfold fullCutsBand at m
    unfold doorInnerPay
    linarith
  · obtain ⟨c, hk⟩ : ∃ c, κ j = .cut c := by cases hk : κ j <;> rw [hk] at ht <;> first | exact ⟨_, rfl⟩ | exact absurd rfl ht
    have hx : DoorCutsNum c o x := fun a b m => hx a b (by rw [hk]; exact m)
    by_cases hs : c.Solo
    · obtain ⟨a, b, rfl⟩ := hs
      have := (hx a b (by simp [DoorCutsKind.mask])).2
      unfold fullCutsBand at this
      rw [((C.1 _ hk).1 a b rfl).2]
      linarith
    · obtain ⟨b, m, -⟩ := doorCuts_low_get hs (fun _ _ => 0) false
      have h1 := ((C.1 _ hk).2 hs _ hx).link _ _ m
      have := (hx _ _ m).2
      unfold fullCutsBand at this
      linarith

/-- **One cut of a round trip against a closed tour.** -/
theorem doorForced_cut_even {j : ℕ} {k : (Bool → Bool → ℝ) → ℝ} {x : Bool → Bool → ℝ} {A : ℝ} (o0 : 0 < o) (hx : DoorTurnsNum (κ j) o x) (C : DoorForcedRoundCut (κ j) o e k) (h : DoorForcedEven (κ j) o x A) :
    k x + 2 * ((κ j).ones * o) + (κ j).turns * o ≤ A + e * o + 4 / 10000000000 * o := by
  by_cases ht : (κ j).turns = 1
  · have on : (κ j).ones = 0 := by
      revert ht
      cases κ j with
      | cut c => intro ht; simp [DoorTurnsKind.turns] at ht
      | _ => intro _; rfl
    have := (h.turn ht).2
    rw [(C.2 ht).2, (C.2 ht).1, on, ht]
    push_cast; linarith
  · obtain ⟨c, hk⟩ : ∃ c, κ j = .cut c := by cases hk : κ j <;> rw [hk] at ht <;> first | exact ⟨_, rfl⟩ | exact absurd rfl ht
    have hx : DoorCutsNum c o x := fun a b m => hx a b (by rw [hk]; exact m)
    have c0 := h.cut c hk
    have tn : (κ j).turns = 0 := by rw [hk]; rfl
    by_cases hs : c.Solo
    · obtain ⟨a, b, rfl⟩ := hs
      have on : (κ j).ones = 1 := by rw [hk]; rfl
      have := (c0.one a b rfl).2
      rw [((C.1 _ hk).1 a b rfl).2, ((C.1 _ hk).1 a b rfl).1, on, tn]
      push_cast; linarith
    · have R := (C.1 _ hk).2 hs _ hx
      have := c0.round hs _ _ (⟨R.link, R.both, fun h => h.elim⟩ : DoorCutsRoundOk c False o e (k x) x)
      rw [doorForced_ones hk hs, tn]
      push_cast; linarith

/-- **Prices of the cuts for a round trip add up**, if runs with full cuts or cuts with three links and runs with two or more forced cuts are at most `2 s - ρ` in all, `s` the number of single links. -/
theorem doorForced_round_row {ρ : ℕ} {C : ℕ → (Bool → Bool → ℝ) → ℝ} {E : ℕ → ℕ} (o0 : 0 < o) (first : (κ 0).sort = .one) (last : (κ (N - 1)).sort = .one) (N0 : 0 < N) (hx : ∀ j < N, DoorTurnsNum (κ j) o (X j))
    (hC : ∀ j < N, DoorForcedRoundCut (κ j) o (E j) (C j)) (hE : ∀ j < N, E j ≤ (κ j).bigs) (once : ∀ s t, s < t → t < N → (∀ j, s ≤ j → j ≤ t → ¬ DoorForcedFix (doorForcedSorts κ j)) → E s = 0 ∨ E t = 0)
    (count : doorForcedCount DoorForcedBig N (doorForcedSorts κ) 0 + doorForcedCount DoorForcedTwice N (doorForcedSorts κ) 0 + ρ ≤ 2 * doorTurnsSum DoorTurnsKind.ones N κ 0) : DoorForcedRoundRow N κ o X ρ 0 (∑ j ∈ Finset.range N, C j (X j)) := by
  have big : ∀ j, (κ j).bigs ≤ 1 ∧ ((κ j).bigs ≠ 0 → doorForcedSorts κ j = .full ∨ doorForcedSorts κ j = .three) := fun j => by
    unfold doorForcedSorts
    rcases κ j with c | v | u
    · cases c <;> simp [DoorTurnsKind.bigs, DoorTurnsKind.sort]
    · simp [DoorTurnsKind.bigs]
    · simp [DoorTurnsKind.bigs]
  have E1 : ∀ j < N, E j ≤ 1 := fun j hj => (hE j hj).trans (big j).1
  have fixes : ∀ j < N, DoorForcedFix (doorForcedSorts κ j) → 1 ≤ (κ j).ones + (κ j).turns := fun j _ h => doorForced_fix_one h
  have f1 : DoorForcedFix (doorForcedSorts κ 0) := Or.inl first
  have f2 : DoorForcedFix (doorForcedSorts κ (N - 1)) := Or.inl last
  have cs : ∑ j ∈ Finset.range N, ((κ j).ones : ℝ) = doorTurnsSum DoorTurnsKind.ones N κ 0 := by unfold doorTurnsSum; rw [Finset.range_eq_Ico]; push_cast; rfl
  have ct : ∑ j ∈ Finset.range N, ((κ j).turns : ℝ) = doorTurnsSum DoorTurnsKind.turns N κ 0 := by unfold doorTurnsSum; rw [Finset.range_eq_Ico]; push_cast; rfl
  refine ⟨?_, fun A l' r' T hA => ?_, fun A hA => ?_⟩
  · have one : ∀ j ∈ Finset.range N, C j (X j) ≤ 9 * o := fun j hj => by
      have hj := Finset.mem_range.1 hj
      exact doorForced_cut_low o0 (hx j hj) (hC j hj) (E1 j hj)
    have := Finset.sum_le_sum one
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    linarith
  · obtain ⟨m, hm⟩ : ∃ m : ℕ → ℕ, ∀ j, m j = doorForcedMiss (κ j) (r' j) (l' (j + 1)) := ⟨_, fun _ => rfl⟩
    have m1 : ∀ j < N, m j ≤ 1 := fun j hj => by rw [hm]; exact doorForced_miss_le T hj
    have one : ∀ j ∈ Finset.range N, C j (X j) + (m j : ℝ) * o + (κ j).ones * o ≤ A j + o + ((E j * (1 - m j) : ℕ) : ℝ) * o + 4 / 10000000000 * o := fun j hj => by
      have hj := Finset.mem_range.1 hj
      rw [hm]
      exact doorForced_cut_odd T o0 hj (hx j hj) (hC j hj) (E1 j hj) (hA j hj)
    have a := Finset.sum_le_sum one
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, cs, ← Nat.cast_sum] at a
    have path := doorForced_path_low (N := N) (κ := κ) (l := l') (r := r') l' N 0 (by omega)
    unfold doorForcedPath at path
    rw [← Finset.range_eq_Ico, Finset.sum_congr rfl fun j _ => by rw [doorThrees_xor, ← hm]] at path
    have path : doorForcedV N κ l' r' 0 (l' 0) ≤ ∑ j ∈ Finset.range N, m j := path
    have few := doorForced_few T first last N0
    rw [Finset.sum_congr rfl fun j _ => by rw [← hm]] at few
    have only1 : ∀ j, doorForcedOnly N (doorForcedSorts κ) j ≤ 1 := fun j => by unfold doorForcedOnly; split_ifs <;> omega
    have only : ∀ j, doorForcedOnly N (doorForcedSorts κ) j ≠ 0 → ∃ s t, t < N ∧ DoorForcedLone (doorForcedSorts κ) s t j := fun j h => by
      unfold doorForcedOnly at h
      by_contra c
      rw [ite_eq_right c] at h
      exact h rfl
    -- in a run with one cut with three links, the given port and the missing link are at that cut
    have lone : ∀ {s t : ℕ}, (min s t < N ∧ max s t < N) → s ≠ t → (∀ j, min s t ≤ j → j ≤ max s t → ¬ DoorForcedFix (doorForcedSorts κ j)) → doorForcedOnly N (doorForcedSorts κ) s ≠ 0 → doorForcedSorts κ t ≠ .full ∧ doorForcedSorts κ t ≠ .three := fun {s t} _ ne op h => by
      obtain ⟨a, b, bN, ⟨R, -, -, slim, -⟩, ⟨s1, s2⟩, -, un⟩ := only s h
      have t1 : a < t := by
        by_contra c
        exact op a (by omega) (by omega) R.fore
      have t2 : t < b := by
        by_contra c
        exact op b (by omega) (by omega) R.aft
      refine ⟨fun h => ?_, fun h => ne (un t t1 t2 h).symm⟩
      rcases slim t t1 t2 with h' | h' <;> rw [h'] at h <;> cases h
    have sum := (doorForced_sum (N := N) (z := doorForcedSorts κ) (e := fun j => E j * (1 - m j) + doorForcedOnly N (doorForcedSorts κ) j * m j) N0 f1 f2 (fun j hj h => ?_) (fun s t st ht op => ?_) fixes).1
    · rw [Finset.sum_add_distrib, ← Finset.range_eq_Ico] at sum
      rw [← Finset.range_eq_Ico] at few
      have key : ∑ j ∈ Finset.range N, E j * (1 - m j) + 2 * doorForcedV N κ l' r' 0 (l' 0) + ρ ≤ 2 * doorTurnsSum DoorTurnsKind.ones N κ 0 + ∑ j ∈ Finset.range N, m j := by omega
      rw [Nat.cast_zero, add_zero]
      have key := doorThrees_cast o0 key
      push_cast at key a
      linarith
    · have := m1 j hj
      have := E1 j hj
      have := only1 j
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (m1 j hj) with h0 | h0 <;> rw [h0] at h ⊢ <;> simp only [Nat.sub_zero, Nat.sub_self, mul_zero, mul_one, add_zero, zero_add] at h ⊢
      · exact ⟨(big j).2 (by have := hE j hj; omega), E1 j hj⟩
      · obtain ⟨-, -, -, -, -, h3, -⟩ := only j h
        exact ⟨Or.inr h3, only1 j⟩
    · by_contra c
      rw [not_or] at c
      obtain ⟨c1, c2⟩ := c
      have name : ∀ j < N, E j * (1 - m j) + doorForcedOnly N (doorForcedSorts κ) j * m j ≠ 0 → E j ≠ 0 ∨ doorForcedOnly N (doorForcedSorts κ) j ≠ 0 := fun j _ h => by
        by_contra c
        rw [not_or, not_not, not_not] at c
        rw [c.1, c.2] at h
        simp at h
      have sort : ∀ j < N, E j ≠ 0 ∨ doorForcedOnly N (doorForcedSorts κ) j ≠ 0 → doorForcedSorts κ j = .full ∨ doorForcedSorts κ j = .three := fun j hj h => by
        rcases h with h | h
        · exact (big j).2 (by have := hE j hj; omega)
        · obtain ⟨-, -, -, -, -, h3, -⟩ := only j h
          exact Or.inr h3
      have n1 := name s (by omega) c1
      have n2 := name t ht c2
      have st' : min s t = s ∧ max s t = t := ⟨min_eq_left st.le, max_eq_right st.le⟩
      by_cases o1 : doorForcedOnly N (doorForcedSorts κ) s = 0
      · by_cases o2 : doorForcedOnly N (doorForcedSorts κ) t = 0
        · rcases once s t st ht op with h | h
          · exact n1.elim (fun h' => h' h) fun h' => h' o1
          · exact n2.elim (fun h' => h' h) fun h' => h' o2
        · obtain ⟨x1, x2⟩ := lone (s := t) (t := s) (by rw [min_comm, max_comm, st'.1, st'.2]; omega) (by omega) (by rw [min_comm, max_comm, st'.1, st'.2]; exact op) o2
          exact (sort s (by omega) n1).elim x1 x2
      · obtain ⟨x1, x2⟩ := lone (s := s) (t := t) (by rw [st'.1, st'.2]; omega) (by omega) (by rw [st'.1, st'.2]; exact op) o1
        exact (sort t ht n2).elim x1 x2
  · have one : ∀ j ∈ Finset.range N, C j (X j) + 2 * ((κ j).ones * o) + (κ j).turns * o ≤ A j + E j * o + 4 / 10000000000 * o := fun j hj => by
      have hj := Finset.mem_range.1 hj
      exact doorForced_cut_even o0 (hx j hj) (hC j hj) (hA j hj)
    have a := Finset.sum_le_sum one
    have sum := (doorForced_sum (N := N) (z := doorForcedSorts κ) (e := E) N0 f1 f2 (fun j hj h => ⟨(big j).2 (by have := hE j hj; omega), E1 j hj⟩) once fixes).2
    rw [Finset.sum_add_distrib] at sum
    have sum : ∑ j ∈ Finset.range N, E j + 1 ≤ doorTurnsSum DoorTurnsKind.ones N κ 0 + doorTurnsSum DoorTurnsKind.turns N κ 0 := by rw [Finset.range_eq_Ico]; exact sum
    have sum := doorThrees_cast o0 sum
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, cs, ct] at a
    push_cast at sum
    linarith

end Account

/-! ## The robot's plans -/

section Plans

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {B : Finset V} {o : ℝ}
variable {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {κ : ℕ → DoorTurnsKind} {l r : ℕ → Bool} {H g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ}

/-- **A walk from the port `x` of part `i` to the end of the row** that owes at most `DoorForcedTail`, as `DoorThreesGood`. -/
def DoorForcedGood (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (κ : ℕ → DoorTurnsKind) (o : ℝ) (l r : ℕ → Bool) (F R : ℕ → (Sym2 V → ℝ) → ℝ) (i : ℕ) (x t : Bool) (e : ℕ) (d : ℝ) : Prop :=
  ∃ Z : (Sym2 V → ℝ) → ℝ, GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) x) (p N) (doorInnerTail N S i) (fun w => doorThreesParts N l r F R i w + Z w) ∧
    ∀ w, GrowthOk G B lo hi w → DoorForcedTail N κ o l r (fun j => doorCutsX p q j w) i x t e d (Z w)

theorem DoorForcedGood.weak {i e e' : ℕ} {x t t' : Bool} {d d' : ℝ} (o0 : 0 < o) (hi' : i ≤ N) (he : e ≤ e') (hd : d' ≤ d) (ht : t = t' ∨ t' = true) (h : DoorForcedGood G B lo hi N S p q κ o l r F R i x t e d) : DoorForcedGood G B lo hi N S p q κ o l r F R i x t' e' d' := by
  obtain ⟨Z, h1, h2⟩ := h
  exact ⟨Z, h1, fun w hw => (h2 w hw).weak o0 hi' he hd ht⟩

theorem DoorForcedGood.calm {i e : ℕ} {x : Bool} {d : ℝ} (o0 : 0 < o) (hc : DoorForcedCalm N κ i) (h : DoorForcedGood G B lo hi N S p q κ o l r F R i x false e d) : DoorForcedGood G B lo hi N S p q κ o l r F R i x true e (d + 1) := by
  obtain ⟨Z, h1, h2⟩ := h
  exact ⟨Z, h1, fun w hw => (h2 w hw).calm o0 hc⟩

section Row

variable (K : DoorTurnsLinks G lo hi N p q o κ) (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (hB : growthNodes N S ⊆ B) (o0 : 0 < o)

include P hB in
/-- **Through part `i`, and then a plan that depends on all links of cut `i`.** -/
theorem doorForced_step {i e : ℕ} {x t : Bool} {d : ℝ} (hi' : i < N)
    (h : ∀ Y : Bool → Bool → ℝ, ∃ D : (Sym2 V → ℝ) → ℝ, GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) (x ^^ (l i ^^ r i))) (p N) (doorInnerTail N S (i + 1)) (fun w => doorThreesParts N l r F R (i + 1) w + D w) ∧
      ∀ w, GrowthOk G B lo hi w → doorCutsX p q i w = Y → DoorForcedTail N κ o l r (fun j => doorCutsX p q j w) i x t e d (D w)) : DoorForcedGood G B lo hi N S p q κ o l r F R i x t e d := by
  choose D h1 h2 using h
  refine ⟨fun w => D (doorCutsX p q i w) w, ?_, fun w hw => h2 _ w hw rfl⟩
  refine (doorCuts_after (l := l) (r := r) (F := F) (R := R) P hB hi' x (k := fun _ => 0) (C := fun w => doorThreesParts N l r F R (i + 1) w + D (doorCutsX p q i w) w) (e := p N) fun Y => ?_).mono (fun _ h => h) subset_rfl fun w _ => ?_
  · refine (h1 Y).mono (fun _ h => h.1) subset_rfl fun w hw => ?_
    rw [hw.2]; linarith
  · rw [doorThrees_parts_step hi']; linarith

include K P hB in
/-- Over one link, and on. -/
theorem doorForced_over {i e : ℕ} {a c t : Bool} {d : ℝ} (hi' : i < N) (m : (κ i).mask a c = true) (h : DoorForcedGood G B lo hi N S p q κ o l r F R (i + 1) c t e d) :
    ∃ Z : (Sym2 V → ℝ) → ℝ, GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) a) (p N) (doorInnerTail N S (i + 1)) (fun w => doorThreesParts N l r F R (i + 1) w + (doorCutsX p q i w a c + Z w)) ∧
      ∀ w, GrowthOk G B lo hi w → DoorForcedTail N κ o l r (fun j => doorCutsX p q j w) (i + 1) c t e d (Z w) := by
  obtain ⟨Z, h1, h2⟩ := h
  refine ⟨Z, oneSidedNest_then (oneSidedNest_cross (doorInner_branch P hB hi' (K.adj i hi' _ _ m))) h1 (fun _ h => Or.inr h) fun w _ => ?_, h2⟩
  unfold doorCutsX
  linarith

include K P hB in
/-- Over all three links of a cut, and on. -/
theorem doorForced_over_bad {i e : ℕ} {u v t : Bool} {d : ℝ} (hi' : i < N) (hk : κ i = .cut (.three u v)) (h : DoorForcedGood G B lo hi N S p q κ o l r F R (i + 1) v t e d) :
    ∃ Z : (Sym2 V → ℝ) → ℝ, GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) u) (p N) (doorInnerTail N S (i + 1)) (fun w => doorThreesParts N l r F R (i + 1) w + (doorThreesSum u v (doorCutsX p q i w) + Z w)) ∧
      ∀ w, GrowthOk G B lo hi w → DoorForcedTail N κ o l r (fun j => doorCutsX p q j w) (i + 1) v t e d (Z w) := by
  obtain ⟨Z, h1, h2⟩ := h
  have b1 := doorInner_branch P hB hi' (K.adj i hi' u (!v) (by rw [hk]; simp [DoorTurnsKind.mask, DoorCutsKind.mask]))
  have b2 := doorInner_branch P hB hi' (K.adj i hi' (!u) (!v) (by rw [hk]; simp [DoorTurnsKind.mask, DoorCutsKind.mask]))
  have b3 := doorInner_branch P hB hi' (K.adj i hi' (!u) v (by rw [hk]; simp [DoorTurnsKind.mask, DoorCutsKind.mask]))
  refine ⟨Z, oneSidedNest_then (oneSidedNest_cross b1) (oneSidedNest_then (oneSidedNest_cross b2.symm) (oneSidedNest_then (oneSidedNest_cross b3) h1
    (U := doorInnerTail N S (i + 1)) (fun _ h => Or.inr h) fun _ _ => le_rfl) (U := doorInnerTail N S (i + 1)) (fun _ h => Or.inr h) fun _ _ => le_rfl) (fun _ h => Or.inr h) fun w _ => ?_, h2⟩
  rw [Sym2.eq_swap (a := doorInnerPort (p (i + 1)) (q (i + 1)) !v)]
  unfold doorThreesSum doorCutsX
  linarith

include K P hB in
/-- The weights of an open cut. -/
theorem doorForced_known {i : ℕ} {γ : DoorCutsKind} (hi' : i < N) (hκ : κ i = .cut γ) {w : Sym2 V → ℝ} (hw : GrowthOk G B lo hi w) : DoorCutsNum γ o (doorCutsX p q i w) := fun a b m =>
  doorTurns_known K P hB hi' hw a b (by rw [hκ]; exact m)

include K P hB o0

/-- **Over a given link** of an open cut. -/
theorem DoorForcedGood.link {i e e₁ e' : ℕ} {x c t : Bool} {d : ℝ} {γ : DoorCutsKind} (hi' : i < N) (hκ : κ i = .cut γ) (hs : ¬ γ.Solo) (m : γ.mask (x ^^ (l i ^^ r i)) c = true)
    (W : ∀ Y, DoorCutsNum γ o Y → DoorCutsWalkOk γ False o e₁ 0 (Y (x ^^ (l i ^^ r i)) c) Y) (hv : doorForcedV N κ l r (i + 1) c ≤ doorForcedV N κ l r i x) (he : e₁ + e ≤ e')
    (ht : t = true → ¬ γ.Tri) (h : DoorForcedGood G B lo hi N S p q κ o l r F R (i + 1) c t e d) : DoorForcedGood G B lo hi N S p q κ o l r F R i x t e' d := by
  obtain ⟨Z, h1, h2⟩ := doorForced_over K P hB hi' (by rw [hκ]; exact m) h
  refine doorForced_step P hB hi' fun Y => ⟨_, h1, fun w hw _ => ?_⟩
  have hx := doorForced_known K P hB hi' hκ hw
  exact (h2 w hw).link o0 hi' hκ hs hx m rfl (W _ hx) hv he fun a u v b => absurd ⟨u, v, b⟩ (ht a)

/-- **Over the least link** at the port where the robot stands. -/
theorem DoorForcedGood.least {i : ℕ} {x : Bool} {d : ℝ} {γ : DoorCutsKind} (hi' : i < N) (hκ : κ i = .cut γ) (hs : ¬ γ.Solo) (hv : ∀ c, doorForcedV N κ l r (i + 1) c ≤ doorForcedV N κ l r i x)
    (h : ∀ c, DoorForcedGood G B lo hi N S p q κ o l r F R (i + 1) c false 1 d) : DoorForcedGood G B lo hi N S p q κ o l r F R i x false 1 d := by
  refine doorForced_step P hB hi' fun Y => ?_
  obtain ⟨c, m, hc⟩ := doorCuts_low_get hs Y (x ^^ (l i ^^ r i))
  obtain ⟨Z, h1, h2⟩ := doorForced_over K P hB hi' (by rw [hκ]; exact m) (h c)
  refine ⟨_, h1, fun w hw e => ?_⟩
  have hx := doorForced_known K P hB hi' hκ hw
  refine (h2 w hw).link (e₁ := 0) o0 hi' hκ hs hx m rfl ?_ (hv c) (by omega) fun a => absurd a (by decide)
  have := doorThrees_walk_port hs hx o0 (x ^^ (l i ^^ r i))
  rw [e, ← hc] at this
  rw [Nat.cast_zero, e]
  exact this

/-- **At the port `u` of a cut with three links, if the end needs `v`**: the robot detours here, or it goes on and detours later. -/
theorem DoorForcedGood.detour {i : ℕ} {x u v : Bool} {d : ℝ} (hi' : i < N) (hk : κ i = .cut (.three u v)) (hu : (x ^^ (l i ^^ r i)) = u) (hv : doorForcedV N κ l r (i + 1) v + 1 ≤ doorForcedV N κ l r i x)
    (h : DoorForcedGood G B lo hi N S p q κ o l r F R (i + 1) v false 0 d)
    (h' : DoorForcedPlain N κ (i + 1) ∨ (doorForcedV N κ l r (i + 1) (!v) ≤ doorForcedV N κ l r i x ∧ DoorForcedGood G B lo hi N S p q κ o l r F R (i + 1) (!v) true 1 d)) :
    DoorForcedGood G B lo hi N S p q κ o l r F R i x true 1 d := by
  have hs : ¬ (DoorCutsKind.three u v).Solo := doorCuts_not_solo (Or.inr (Or.inr ⟨u, v, rfl⟩))
  refine doorForced_step P hB hi' fun Y => ?_
  rw [hu]
  by_cases rule : DoorThreesRule o u v Y ∨ DoorForcedPlain N κ (i + 1)
  · obtain ⟨Z, h1, h2⟩ := doorForced_over_bad K P hB hi' hk h
    refine ⟨_, h1, fun w hw e => ?_⟩
    exact (h2 w hw).detour o0 hi' hk (doorForced_known K P hB hi' hk hw) hv (by rw [e]; exact rule)
  · rw [not_or] at rule
    obtain ⟨v2, h'⟩ := h'.resolve_left rule.2
    have m : (DoorCutsKind.three u v).mask u (!v) = true := by simp [DoorCutsKind.mask]
    obtain ⟨Z, h1, h2⟩ := doorForced_over K P hB hi' (a := u) (by rw [hk]; exact m) h'
    refine ⟨_, h1, fun w hw e => ?_⟩
    have hx := doorForced_known K P hB hi' hk hw
    refine (h2 w hw).link (e₁ := 0) o0 hi' hk hs hx m rfl ?_ v2 (by omega) fun _ u' v' e' => ?_
    · rw [Nat.cast_zero]
      exact doorThrees_walk_unique hx o0 m (by cases u <;> simp)
    · cases e'
      have rule := rule.1
      have := (doorThrees_num hx).1.1
      rw [← e, not_le] at rule
      unfold doorThreesSum
      linarith

/-- The number `d` of `DoorForcedTail` at part `i`: single links behind it, less runs that can force a missing link, less `1`. -/
noncomputable def doorForcedLeft (N : ℕ) (κ : ℕ → DoorTurnsKind) (i : ℕ) : ℝ := (doorTurnsSum DoorTurnsKind.ones N κ i : ℝ) - doorForcedCount DoorForcedTight N (doorForcedSorts κ) i - 1

omit K P hB o0 [DecidableEq V] in
theorem doorForced_left_step {i : ℕ} (hi' : i < N) : doorForcedLeft N κ i ≤ (κ i).ones + doorForcedLeft N κ (i + 1) := by
  unfold doorForcedLeft
  rw [doorTurns_sum_step _ hi']
  have : (doorForcedCount DoorForcedTight N (doorForcedSorts κ) (i + 1) : ℝ) ≤ doorForcedCount DoorForcedTight N (doorForcedSorts κ) i := by exact_mod_cast doorForced_count_mono (Nat.le_succ i)
  push_cast
  linarith

/-- **The walk through a whole row**, with turns and with runs that force a missing link. -/
theorem doorForced_walk (first : (κ 0).sort = .one) (last : (κ (N - 1)).sort = .one) (N0 : 0 < N) (hN : p N = q N) (T : DoorTurnsSides N κ true l r) : DoorForcedGood G B lo hi N S p q κ o l r F R 0 (l 0) false 0 (doorForcedLeft N κ 0) := by
  have claim : ∀ n i, i + n = N → (doorForcedV N κ l r i false = doorForcedV N κ l r i true ∧ ∀ x, DoorForcedGood G B lo hi N S p q κ o l r F R i x false 1 (doorForcedLeft N κ i)) ∨
      ∃ c, doorForcedV N κ l r i c + 1 ≤ doorForcedV N κ l r i (!c) ∧ DoorForcedGood G B lo hi N S p q κ o l r F R i c false 0 (doorForcedLeft N κ i) ∧
        ((DoorForcedPlain N κ i ∧ c = l i) ∨ (doorForcedV N κ l r i (!c) ≤ doorForcedV N κ l r i c + 1 ∧ DoorForcedGood G B lo hi N S p q κ o l r F R i (!c) true 1 (doorForcedLeft N κ i))) := by
    intro n
    induction n with
    | zero =>
      rintro i rfl
      have z : doorForcedLeft (i + 0) κ i = 0 - doorForcedCount DoorForcedTight (i + 0) (doorForcedSorts κ) i - 1 := by unfold doorForcedLeft doorTurnsSum; simp
      have z' : (0 : ℝ) ≤ doorForcedCount DoorForcedTight (i + 0) (doorForcedSorts κ) i := Nat.cast_nonneg _
      refine Or.inl ⟨by simp only [Nat.add_zero, doorForced_V_last], fun x => ⟨fun _ => 0, ?_, fun w _ => ⟨by simp, fun A l' r' _ _ => ?_, fun A _ => ?_⟩⟩⟩
      · have h := doorCuts_go (l := l) (r := r) P hB (Nat.le_add_right i 0) x
        simp only [Nat.add_zero] at *
        rw [doorInner_tail_last]
        rw [← hN, doorInner_port_self, doorInner_port_self] at *
        exact h.mono (fun _ h => h) subset_rfl fun w _ => by simp [doorThreesParts]
      · rw [z]
        simp only [Nat.add_zero] at *
        simp only [doorForcedDue, doorForced_V_last, Finset.Ico_self, Finset.sum_empty]
        have := mul_nonneg z' o0.le
        simp
        linarith
      · simp [doorTurnsSum, doorForced_V_last]
    | succ n ih =>
      intro i hin
      have hi' : i < N := by omega
      have st := ih (i + 1) (by omega)
      obtain ⟨t1, t2, t3, t4⟩ := T i hi'
      have left := doorForced_left_step (κ := κ) hi'
      have get := fun x => doorForced_V_get (κ := κ) (l := l) (r := r) hi' x
      have back : ∀ a : Bool, ((a ^^ (l i ^^ r i)) ^^ (l i ^^ r i)) = a := fun a => doorThrees_xor' _ _
      have flip : ∀ a : Bool, ((!(a ^^ (l i ^^ r i))) ^^ (l i ^^ r i)) = !a := fun a => by cases a <;> cases l i <;> cases r i <;> rfl
      have two : ∀ {a c : Bool}, a ≠ c → a = !c := fun h => doorForced_other h
      by_cases fx : DoorForcedFix (κ i).sort
      · -- behind a single link or a cut `into` the port is given
        have ready : DoorForcedFore (κ i).sort → DoorForcedGood G B lo hi N S p q κ o l r F R (i + 1) (l (i + 1)) true 1 ((doorTurnsSum DoorTurnsKind.ones N κ (i + 1) : ℝ) - doorForcedCount DoorForcedTight N (doorForcedSorts κ) i) := fun fo => by
          have mono : (doorForcedCount DoorForcedTight N (doorForcedSorts κ) (i + 1) : ℝ) ≤ doorForcedCount DoorForcedTight N (doorForcedSorts κ) i := by exact_mod_cast doorForced_count_mono (Nat.le_succ i)
          have quiet : DoorForcedCalm N κ (i + 1) → DoorForcedGood G B lo hi N S p q κ o l r F R (i + 1) (l (i + 1)) true 1 ((doorTurnsSum DoorTurnsKind.ones N κ (i + 1) : ℝ) - doorForcedCount DoorForcedTight N (doorForcedSorts κ) i) := fun calm => by
            have g : DoorForcedGood G B lo hi N S p q κ o l r F R (i + 1) (l (i + 1)) false 1 (doorForcedLeft N κ (i + 1)) := by
              rcases st with ⟨-, s⟩ | ⟨c, v1, s, -⟩
              · exact s _
              · have : l (i + 1) = c := by_contra fun ne => by
                  have := calm l r T c
                  rw [two ne] at this
                  omega
                rw [this]
                exact s.weak o0 hi' (Nat.zero_le _) le_rfl (Or.inl rfl)
            refine (g.calm o0 calm).weak o0 hi' le_rfl ?_ (Or.inr rfl)
            unfold doorForcedLeft
            linarith
          by_cases e : i + 1 = N
          · exact quiet (by rw [e]; exact doorForced_calm_last)
          · obtain ⟨t, h1, h2, h3, h4⟩ := doorForced_next (z := doorForcedSorts κ) (N := N) (s := i) (Or.inl last) (by omega)
            rcases doorForced_calm (N := N) ⟨h1, fx, h3, h4⟩ h2 fo with calm | tight
            · exact quiet calm
            · have add : (doorForcedCount DoorForcedTight N (doorForcedSorts κ) (i + 1) : ℝ) + 1 ≤ doorForcedCount DoorForcedTight N (doorForcedSorts κ) i := by exact_mod_cast doorForced_count_add tight (Nat.lt_succ_self i) hi' h2
              have le : (doorTurnsSum DoorTurnsKind.ones N κ (i + 1) : ℝ) - doorForcedCount DoorForcedTight N (doorForcedSorts κ) i ≤ doorForcedLeft N κ (i + 1) := by unfold doorForcedLeft; linarith
              rcases st with ⟨-, s⟩ | ⟨c, v1, s, s'⟩
              · exact (s _).weak o0 hi' le_rfl le (Or.inr rfl)
              · by_cases h : l (i + 1) = c
                · rw [h]; exact s.weak o0 hi' (Nat.zero_le _) le (Or.inr rfl)
                · rcases s' with ⟨-, h'⟩ | ⟨-, s'⟩
                  · exact absurd h'.symm h
                  · rw [two h]; exact s'.weak o0 hi' le_rfl le (Or.inr rfl)
        have here : (doorForcedLeft N κ i : ℝ) = (κ i).ones + (doorTurnsSum DoorTurnsKind.ones N κ (i + 1) : ℝ) - doorForcedCount DoorForcedTight N (doorForcedSorts κ) i - 1 := by
          unfold doorForcedLeft; rw [doorTurns_sum_step _ hi']; push_cast; ring
        rcases fx with so | so | so
        · -- a single link
          obtain ⟨a, b, hk⟩ := (doorForced_sort _).1 so
          obtain ⟨e1, e2⟩ := t1 a b hk
          rw [Bool.true_and] at e1 e2
          refine Or.inr ⟨l i, doorForced_V_aft T hi' (Or.inl so), ?_, Or.inl ⟨⟨i, le_rfl, hi', Or.inl so, fun t t1 t2 => by omega⟩, rfl⟩⟩
          obtain ⟨Z, h1, h2⟩ := doorForced_over K P hB hi' (a := r i) (doorForced_side T hi' (Or.inl (Or.inl so))) (ready (Or.inl so))
          refine doorForced_step P hB hi' fun Y => ⟨_, by rw [doorThrees_xor]; exact h1, fun w hw _ => ?_⟩
          have := (h2 w hw).solo T o0 hi' hk (doorForced_known K P hB hi' hk hw)
          rw [e1, e2, here, show (κ i).ones = 1 by rw [hk]; rfl]
          push_cast
          convert this using 1
          ring
        · -- a cut `into`
          obtain ⟨v, hk⟩ := (doorForced_sort _).2.1 so
          have e := t3 v hk
          rw [Bool.true_and] at e
          have m : ∀ a, (κ i).mask a (l (i + 1)) = true := fun a => by rw [hk, e]; simp [DoorTurnsKind.mask]
          have eq : ∀ {l r : ℕ → Bool}, DoorTurnsSides N κ true l r → ∀ x, doorForcedV N κ l r i x = doorForcedV N κ l r (i + 1) (l (i + 1)) := fun {l' r'} T' x => doorForced_V_fore T' hi' (Or.inr so) x ⟨v, by rw [hk]; simp [DoorTurnsKind.mask]⟩
          refine Or.inl ⟨by rw [eq T, eq T], fun x => ?_⟩
          obtain ⟨Z, h1, h2⟩ := doorForced_over K P hB hi' (m (x ^^ (l i ^^ r i))) (ready (Or.inr so))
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
            rw [this, here, show (κ i).ones = 0 by rw [hk]; rfl]
            push_cast; linarith
        · -- a cut `out`
          obtain ⟨u, hk⟩ := (doorForced_sort _).2.2.1 so
          have e := t4 u hk
          rw [Bool.true_and] at e
          have m : ∀ b, (κ i).mask (r i) b = true := fun b => by rw [hk, e]; simp [DoorTurnsKind.mask]
          refine Or.inr ⟨l i, doorForced_V_aft T hi' (Or.inr so), ?_, Or.inl ⟨⟨i, le_rfl, hi', Or.inr so, fun t t1 t2 => by omega⟩, rfl⟩⟩
          obtain ⟨c, low, s⟩ : ∃ c, (∀ d, doorForcedV N κ l r (i + 1) c ≤ doorForcedV N κ l r (i + 1) d) ∧ DoorForcedGood G B lo hi N S p q κ o l r F R (i + 1) c false 1 (doorForcedLeft N κ (i + 1)) := by
            rcases st with ⟨v0, s⟩ | ⟨c, v1, s, -⟩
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
          · have link := fun c => doorForced_V_link (κ := κ) (l := l') (r := r') (x := l' i) (c := c) hi' (by rw [doorThrees_xor, hk, (T' i hi').2.2.2 u hk]; simp [DoorTurnsKind.mask])
            have : doorForcedDue N κ l' r' i false ≤ doorForcedDue N κ l' r' (i + 1) false := by
              have a := link false
              have b := link true
              have c := link (l' (i + 1))
              have m1 : min (doorForcedV N κ l' r' i false) (doorForcedV N κ l' r' i true) ≤ doorForcedV N κ l' r' i (l' i) := by cases l' i; exacts [min_le_left _ _, min_le_right _ _]
              unfold doorForcedDue
              simp only [Bool.cond_false]; omega
            have : (doorForcedDue N κ l' r' i false : ℝ) ≤ doorForcedDue N κ l' r' (i + 1) false := by exact_mod_cast this
            rw [show (κ i).ones = 0 by rw [hk]; rfl] at left
            push_cast at left
            linarith
      · -- an open cut
        obtain ⟨γ, hκ, hs⟩ := doorForced_open fx
        have left : doorForcedLeft N κ i ≤ doorForcedLeft N κ (i + 1) := by rw [doorForced_ones hκ hs] at left; push_cast at left; linarith
        have near := fun x c => doorForced_V_near (l := l) (r := r) hi' hκ hs x c
        have link := fun {x c : Bool} (m : γ.mask (x ^^ (l i ^^ r i)) c = true) => doorForced_V_link (κ := κ) (l := l) (r := r) (x := x) (c := c) hi' (by rw [hκ]; exact m)
        have forced : ∀ {y c}, γ.mask y c = true → ∀ Y, DoorCutsNum γ o Y → DoorCutsWalkOk γ False o (1 : ℕ) 0 (Y y c) Y := fun {y c} m Y hY => by
          have f := doorCuts_walk_forced hY o0 not_false
          have le := (hY _ _ m).2
          rw [Nat.cast_one]
          exact ⟨fun a b m => le.trans (f.link a b m), fun s m1 m2 => by have := f.both s m1 m2; linarith, fun h => h.elim⟩
        rcases st with ⟨v0, s⟩ | ⟨c, v1, s1, s2⟩
        · -- the robot may go on from both ports behind the cut
          have s := fun x => (s x).weak o0 hi' le_rfl left (Or.inl rfl)
          have v0' : ∀ c c', doorForcedV N κ l r (i + 1) c = doorForcedV N κ l r (i + 1) c' := fun c c' => by cases c <;> cases c' <;> simp [v0]
          have eq : ∀ x c, doorForcedV N κ l r i x = doorForcedV N κ l r (i + 1) c := doorForced_V_same hi' hκ hs v0'
          exact Or.inl ⟨by rw [eq _ false, eq _ false], fun x => .least K P hB o0 hi' hκ hs (fun c => (eq x c).ge) s⟩
        · have s1 := s1.weak o0 hi' le_rfl left (Or.inl rfl)
          have s2 : (DoorForcedPlain N κ (i + 1) ∧ c = l (i + 1)) ∨ (doorForcedV N κ l r (i + 1) (!c) ≤ doorForcedV N κ l r (i + 1) c + 1 ∧ DoorForcedGood G B lo hi N S p q κ o l r F R (i + 1) (!c) true 1 (doorForcedLeft N κ i)) :=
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
          have both : (∀ y, γ.mask y c = true) → doorForcedV N κ l r i false = doorForcedV N κ l r i true ∧ ∀ x, DoorForcedGood G B lo hi N S p q κ o l r F R i x false 1 (doorForcedLeft N κ i) := fun all => by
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
            refine Or.inr ⟨c ^^ (l i ^^ r i), by rw [g1]; exact g2, ?_, ?_⟩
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
              refine Or.inr ⟨(!u) ^^ (l i ^^ r i), by rw [fl, g1]; exact g2, ?_, Or.inr ⟨by rw [fl, g1]; omega, ?_⟩⟩
              · refine .link K P hB o0 (e₁ := 0) (e := 0) (c := c) hi' hκ hs (by rw [back]; exact m) (fun Y hY => ?_) (low _) le_rfl (fun h => absurd h (by decide)) s1
                rw [back, Nat.cast_zero]
                exact doorThrees_walk_unique hY o0 m (by cases c <;> simp)
              · rw [fl]
                refine .detour K P hB o0 hi' hκ (back u) g2 s1 (s2.imp And.left fun h => ⟨by omega, h.2⟩)
            · exact Or.inl (both fun y => by simp [DoorCutsKind.mask, hc])
  have v := doorForced_V_aft T N0 (Or.inl first)
  rcases claim N 0 (by omega) with ⟨e, -⟩ | ⟨c, v1, s1, s2⟩
  · cases h : l 0 <;> rw [h] at v <;> simp only [Bool.not_false, Bool.not_true] at v <;> omega
  · by_cases h : l 0 = c
    · rwa [h]
    · have : l 0 = !c := doorForced_other h
      rw [this, Bool.not_not] at v
      omega

omit o0 K P hB [DecidableEq V] in
/-- One more cut before the others keeps the prices apart. -/
theorem doorForced_once {E : ℕ → ℕ} {i e : ℕ} (h : ∀ s t, i + 1 ≤ s → s < t → t < N → (∀ j, s ≤ j → j ≤ t → ¬ DoorForcedFix (doorForcedSorts κ j)) → E s = 0 ∨ E t = 0)
    (h' : e = 0 ∨ ∀ t, i < t → t < N → (∀ j, i + 1 ≤ j → j ≤ t → ¬ DoorForcedFix (doorForcedSorts κ j)) → E t = 0) :
    ∀ s t, i ≤ s → s < t → t < N → (∀ j, s ≤ j → j ≤ t → ¬ DoorForcedFix (doorForcedSorts κ j)) → Function.update E i e s = 0 ∨ Function.update E i e t = 0 := fun s t h1 h2 h3 h4 => by
  rw [Function.update_of_ne (a := t) (by omega)]
  rcases h1.eq_or_lt with rfl | h1
  · rw [Function.update_self]
    exact h'.imp id fun h' => h' t h2 h3 fun j j1 j2 => h4 j (by omega) j2
  · rw [Function.update_of_ne (by omega)]
    exact h s t h1 h2 h3 h4

/-- **The round trip through a whole row**, as `doorTurns_round`: in each run at most one full cut or cut with three links has a given port behind it. -/
theorem doorForced_round (N0 : 0 < N) (hN : p N = q N) (T : DoorTurnsSides N κ false l r) :
    ∃ (C : ℕ → (Bool → Bool → ℝ) → ℝ) (E : ℕ → ℕ), (∀ j < N, DoorForcedRoundCut (κ j) o (E j) (C j)) ∧ (∀ j < N, E j ≤ (κ j).bigs) ∧ (∀ s t, s < t → t < N → (∀ j, s ≤ j → j ≤ t → ¬ DoorForcedFix (doorForcedSorts κ j)) → E s = 0 ∨ E t = 0) ∧
      ∃ t, ∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R C 0 t x := by
  have claim : ∀ n i, i + n = N → ∃ (C : ℕ → (Bool → Bool → ℝ) → ℝ) (E : ℕ → ℕ), (∀ j, i ≤ j → j < N → DoorForcedRoundCut (κ j) o (E j) (C j) ∧ E j ≤ (κ j).bigs) ∧
      (∀ s t, i ≤ s → s < t → t < N → (∀ j, s ≤ j → j ≤ t → ¬ DoorForcedFix (doorForcedSorts κ j)) → E s = 0 ∨ E t = 0) ∧
      ((∀ t x, DoorCutsRoundTail G B lo hi N S p q l r F R C i t x) ∨
        ((∀ t, i ≤ t → t < N → (∀ j, i ≤ j → j ≤ t → ¬ DoorForcedFix (doorForcedSorts κ j)) → E t = 0) ∧ ∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R C i (l i) x)) := by
    intro n
    induction n with
    | zero =>
      rintro i rfl
      refine ⟨fun _ _ => 0, fun _ => 0, fun j h1 h2 => by omega, fun _ _ _ _ _ _ => Or.inl rfl, Or.inl fun t x => ?_⟩
      have h := doorCuts_go (l := l) (r := r) P hB (Nat.le_add_right i 0) x
      simp only [Nat.add_zero] at *
      unfold DoorCutsRoundTail
      rw [doorInner_tail_last]
      rw [← hN, doorInner_port_self, doorInner_port_self] at *
      exact h.mono (fun _ h => h) subset_rfl fun w _ => by simp [doorCutsRest]
    | succ n ih =>
      intro i hin
      have hi' : i < N := by omega
      obtain ⟨C, E, ok, once, st⟩ := ih (i + 1) (by omega)
      obtain ⟨t1, t2, t3, t4⟩ := T i hi'
      have types : ∀ t : Bool, t = (l i ^^ r i) ∨ t = !(l i ^^ r i) := fun t => by cases t <;> cases l i <;> cases r i <;> simp
      have some : ∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R C (i + 1) (l (i + 1)) x := by
        rcases st with s | ⟨-, s⟩
        exacts [s _, s]
      have add := fun {e : ℕ} {k : (Bool → Bool → ℝ) → ℝ} (h : DoorForcedRoundCut (κ i) o e k ∧ e ≤ (κ i).bigs) => (doorCuts_extend (Φ := fun j e k => DoorForcedRoundCut (κ j) o e k ∧ e ≤ (κ j).bigs) hi' ok h).1
      have fixed : DoorForcedFix (κ i).sort → ∀ {E' : ℕ → ℕ} t, i ≤ t → t < N → (∀ j, i ≤ j → j ≤ t → ¬ DoorForcedFix (doorForcedSorts κ j)) → E' t = 0 := fun h _ t h1 _ h3 => absurd h (h3 i le_rfl h1)
      cases hk : κ i with
      | into v =>
        have e := t3 v hk
        rw [Bool.false_and] at e
        rw [e] at some
        exact ⟨_, _, add (e := 0) (k := fun x => doorTurnsPay o (x false v) (x true v)) ⟨by rw [hk]; exact ⟨fun c h => (by cases h), fun _ => ⟨rfl, fun _ => rfl⟩⟩, Nat.zero_le _⟩, doorForced_once once (Or.inl rfl), Or.inl fun t x => doorTurns_round_into K P hB o0 hi' hk (some v) t x⟩
      | out u =>
        have e := t4 u hk
        rw [Bool.false_and] at e
        refine ⟨_, _, add (e := 0) (k := fun x => doorTurnsPay o (x u false) (x u true)) ⟨by rw [hk]; exact ⟨fun c h => (by cases h), fun _ => ⟨rfl, fun _ => rfl⟩⟩, Nat.zero_le _⟩, doorForced_once once (Or.inl rfl), Or.inr ⟨fixed (by rw [hk]; exact Or.inr (Or.inr rfl)), fun x => ?_⟩⟩
        have := doorTurns_round_out K P hB o0 hi' hk some x
        rwa [e, Bool.xor_false] at this
      | cut c =>
        have K' := K.pick false
        have hm : ∀ a b, ((fun i => (κ i).pick false) i).mask a b = c.mask a b := fun a b => by simp only [hk]; rfl
        by_cases hs : c.Solo
        · obtain ⟨a, b, rfl⟩ := hs
          obtain ⟨e1, e2⟩ := t1 a b hk
          rw [Bool.false_and] at e1 e2
          rw [e2] at some
          refine ⟨_, _, add (e := 0) (k := fun x => 2 * x a b) ⟨by rw [hk]; exact ⟨fun c h => (by cases h; exact ⟨fun a' b' h => (by cases h; exact ⟨rfl, fun _ => rfl⟩), fun h => absurd ⟨a, b, rfl⟩ h⟩), fun h => absurd h (by simp [DoorTurnsKind.turns])⟩, Nat.zero_le _⟩,
            doorForced_once once (Or.inl rfl), Or.inr ⟨fixed (by rw [hk]; exact Or.inl rfl), fun x => ?_⟩⟩
          have m : ((fun i => (κ i).pick false) i).mask a b = true := by rw [hm]; simp [DoorCutsKind.mask]
          have := doorCuts_round_step_at K' P hB hi' m m (by rw [Bool.xor_self]; exact some b) (k := fun x => 2 * x a b) (fun X => by linarith) x
          rwa [e1, Bool.xor_false] at this
        · -- with a choice of the port behind the cut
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
          rcases st with s2 | ⟨s1, s2⟩
          · refine ⟨_, _, add ⟨free, Nat.zero_le _⟩, doorForced_once once (Or.inl rfl), Or.inl fun t x => ?_⟩
            rcases types t with rfl | rfl
            · exact low (fun _ => le_rfl) (s2 _) x
            · refine doorCuts_round_step_two K' P hB hi' (fun X a => ?_) x
              obtain ⟨b, m, hb⟩ := doorCuts_low_get hs X a
              obtain ⟨b', m', hb'⟩ := doorCuts_low_get hs X !a
              exact ⟨b, b', by rw [hm]; exact m, by rw [hm]; exact m', s2 _ _, by rw [hb, hb']; exact sum X a⟩
          · rcases (doorCuts_kinds c).resolve_left hs with rfl | hc
            · refine ⟨_, _, add ⟨free, Nat.zero_le _⟩, doorForced_once once (Or.inl rfl), Or.inr ⟨fun t h1 h2 h3 => ?_, ?_⟩⟩
              · rcases h1.eq_or_lt with rfl | h1
                · exact Function.update_self _ _ _
                · rw [Function.update_of_ne (by omega)]
                  exact s1 t h1 h2 fun j j1 j2 => h3 j (by omega) j2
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
              have big : 1 ≤ (κ i).bigs := by rw [hk]; rcases hc with rfl | ⟨u, v, rfl⟩ <;> exact le_rfl
              have row : ∃ a, c.mask a false = true ∧ c.mask a true = true := by
                rcases hc with rfl | ⟨u, v, rfl⟩
                · exact ⟨false, rfl, rfl⟩
                · exact ⟨!u, by simp [DoorCutsKind.mask], by simp [DoorCutsKind.mask]⟩
              have col : ∃ b, c.mask false b = true ∧ c.mask true b = true := by
                rcases hc with rfl | ⟨u, v, rfl⟩
                · exact ⟨false, rfl, rfl⟩
                · exact ⟨!v, by simp [DoorCutsKind.mask], by simp [DoorCutsKind.mask]⟩
              obtain ⟨k, h0, h1, h2⟩ : ∃ k : (Bool → Bool → ℝ) → ℝ, (∀ x, DoorCutsNum c o x → DoorCutsRoundOk c (1 ≤ 1) o 1 (k x) x) ∧ (∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R (Function.update C i k) i (l i ^^ r i) x) ∧
                  ∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R (Function.update C i k) i (!(l i ^^ r i)) x := by
                obtain ⟨a, a1, a2⟩ := row
                obtain ⟨b, b1, b2⟩ := col
                cases hl : l (i + 1)
                · rw [hl] at s2
                  refine ⟨fun x => max (doorCutsPay c o x) (x false b + x true b), fun x hx => (doorCuts_pay_ok hs hx o0 zero_le_one fun _ => le_rfl).max (doorCuts_round_col hx o0 b1 b2),
                    low (fun X => le_max_left _ _) s2, doorCuts_round_step_two K' P hB hi' fun X d => ?_⟩
                  have m : ∀ d, c.mask d b = true := fun d => by cases d; exacts [b1, b2]
                  refine ⟨b, b, by rw [hm]; exact m _, by rw [hm]; exact m _, by rw [Bool.xor_self]; exact s2 b, le_trans (le_of_eq ?_) (le_max_right _ _)⟩
                  cases d
                  exacts [rfl, add_comm _ _]
                · rw [hl] at s2
                  refine ⟨fun x => max (x a false + x a true) (doorCutsCross c x), fun x hx => (doorCuts_round_row hx o0 a1 a2).max (doorCuts_round_cross hs hx o0),
                    doorCuts_round_step_at K' P hB hi' (b := false) (b' := true) (by rw [hm]; exact a1) (by rw [hm]; exact a2) (s2 false) fun X => le_max_left _ _, doorCuts_round_step_two K' P hB hi' fun X d => ?_⟩
                  obtain ⟨s, m1, m2, h⟩ := doorCuts_cross_get hs X d
                  exact ⟨s, !s, by rw [hm]; exact m1, by rw [hm]; exact m2, by rw [show (s ^^ !s) = true by cases s <;> rfl]; exact s2 s, h.trans (le_max_right _ _)⟩
              refine ⟨_, _, add (e := 1) (k := k) ⟨made fun x hx => by rw [Nat.cast_one]; exact h0 x hx, big⟩, doorForced_once once (Or.inr s1), Or.inl fun t x => ?_⟩
              rcases types t with rfl | rfl
              exacts [h1 x, h2 x]
  obtain ⟨C, E, ok, once, st⟩ := claim N 0 (by omega)
  refine ⟨C, E, fun j hj => (ok j (Nat.zero_le _) hj).1, fun j hj => (ok j (Nat.zero_le _) hj).2, fun s t => once s t (Nat.zero_le _), ?_⟩
  rcases st with s | ⟨-, s⟩
  exacts [⟨false, s _⟩, ⟨_, s⟩]

end Row

/-- **A walk from `a` to `b` and a round trip from `a`** through a whole row, each with what it owes. -/
def DoorForcedPlans (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (κ : ℕ → DoorTurnsKind) (o : ℝ) (l r l' r' : ℕ → Bool) (F R : ℕ → (Sym2 V → ℝ) → ℝ) (ρ c : ℕ) (a b : V) : Prop :=
  (∃ Z : (Sym2 V → ℝ) → ℝ, (∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorForcedWalkRow N κ o l r (fun j => doorCutsX p q j w) c (Z w)) ∧
      ∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) a b (growthNodes N S) fun w => doorThreesParts N l r F R 0 w + Z w) ∧
    ∃ Z : (Sym2 V → ℝ) → ℝ, (∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorForcedRoundRow N κ o (fun j => doorCutsX p q j w) ρ c (Z w)) ∧
      ∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) a a (growthNodes N S) fun w => doorThreesParts N l' r' F R 0 w + Z w

/-- **The plans from the first part**, from a walk and a round trip through the row. -/
theorem doorForced_ahead {ρ c : ℕ} {l' r' : ℕ → Bool} {C : ℕ → (Bool → Bool → ℝ) → ℝ} {t : Bool} (o0 : 0 < o) (first : DoorForcedAft (κ 0).sort) (N0 : 0 < N) (h0 : p 0 = q 0) (hc : doorTurnsSum DoorTurnsKind.ones N κ 0 + c ≤ doorTurnsSum doorForcedGift N κ 0)
    {d : ℝ} (hd : 0 ≤ d) (W : DoorForcedGood G (growthNodes N S) lo hi N S p q κ o l r F R 0 (l 0) false 0 d) (D : ∀ x, DoorCutsRoundTail G (growthNodes N S) lo hi N S p q l' r' F R C 0 t x)
    (hD : ∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorForcedRoundRow N κ o (fun j => doorCutsX p q j w) ρ c (∑ j ∈ Finset.range N, C j (doorCutsX p q j w))) : DoorForcedPlans G lo hi N S p q κ o l r l' r' F R ρ c (p 0) (p N) := by
  have wide : ∀ {B : Finset V} {a b : V} {C : (Sym2 V → ℝ) → ℝ}, growthNodes N S ⊆ B → GrowthPlan G (growthNodes N S) (GrowthOk G (growthNodes N S) lo hi) a b (growthNodes N S) C → GrowthPlan G B (GrowthOk G B lo hi) a b (growthNodes N S) C :=
    fun {B a b C} hB h => fullCuts_plan_sub h (fun x y hxy => ⟨hxy.1, hB hxy.2.1, hB hxy.2.2⟩) hB fun w hw x y hxy => hw x y ⟨hxy.1, hB hxy.2.1, hB hxy.2.2⟩
  have port0 : ∀ x, doorInnerPort (p 0) (q 0) x = p 0 := fun x => by rw [← h0, doorInner_port_self]
  obtain ⟨Z, c1, c2⟩ := W
  have d3 := D false
  unfold DoorCutsRoundTail at d3
  rw [port0, doorInner_tail_zero] at c1
  rw [port0, port0, doorInner_tail_zero] at d3
  refine ⟨⟨Z, fun w hw => (c2 w hw).row o0 hc hd first N0, fun B hB => wide hB c1⟩, fun w => ∑ j ∈ Finset.range N, C j (doorCutsX p q j w), hD, fun B hB => wide hB (d3.mono (fun _ h => h) subset_rfl fun w _ => ?_)⟩
  unfold doorCutsRest doorThreesParts; rw [Finset.range_eq_Ico]

/-- **The plans from the last part** are those of the row read from the other end. -/
theorem DoorForcedPlans.back {ρ c : ℕ} {l' r' : ℕ → Bool} {a b : V} (first : DoorForcedAft (κ 0).sort) (last : DoorForcedFore (κ (N - 1)).sort) (N0 : 0 < N) (T : DoorTurnsSides N κ true l r)
    (h : DoorForcedPlans G lo hi N (fun j => S (N - j)) (fun j => p (N - j)) (fun j => q (N - j)) (doorTurnsBack N κ) o (fun j => r (N - j)) (fun j => l (N - j)) (fun j => r' (N - j)) (fun j => l' (N - j)) (fun j => F (N - j)) (fun j => R (N - j)) ρ c a b) :
    DoorForcedPlans G lo hi N S p q κ o l r l' r' F R ρ c a b := by
  obtain ⟨⟨Z, c1, c2⟩, Z', d1, d2⟩ := h
  have nodes := firstLinks_nodes_rev N S
  have parts : ∀ (l r : ℕ → Bool) (w : Sym2 V → ℝ), doorThreesParts N (fun j => r (N - j)) (fun j => l (N - j)) (fun j => F (N - j)) (fun j => R (N - j)) 0 w = doorThreesParts N l r F R 0 w := fun l r w => by
    unfold doorThreesParts
    rw [← Finset.range_eq_Ico, ← growth_sum_rev N fun j => doorInnerMode F R l r j w]
    exact Finset.sum_congr rfl fun j _ => by simp only [doorInnerMode, eq_comm]
  have hX : ∀ w : Sym2 V → ℝ, ∀ j < N, doorCutsX (fun j => p (N - j)) (fun j => q (N - j)) j w = fun a b => doorCutsX p q (N - 1 - j) w b a := fun w j hj => by
    funext a b
    unfold doorCutsX
    rw [Sym2.eq_swap]
    simp only [show N - j = N - 1 - j + 1 by omega, show N - (j + 1) = N - 1 - j by omega]
  rw [nodes] at c1 c2 d1 d2
  exact ⟨⟨Z, fun w hw => .back T first last N0 (hX w) (c1 w hw), fun B hB => (c2 B hB).mono (fun _ h => h) subset_rfl fun w _ => by rw [parts]⟩,
    Z', fun w hw => .back first last N0 (hX w) (d1 w hw), fun B hB => (d2 B hB).mono (fun _ h => h) subset_rfl fun w _ => by rw [parts]⟩

/-- A cut that fixes the port behind it is a single link or a cut `into`. -/
theorem doorForced_gift_ones (N : ℕ) (κ : ℕ → DoorTurnsKind) : doorTurnsSum DoorTurnsKind.ones N κ 0 ≤ doorTurnsSum doorForcedGift N κ 0 := Finset.sum_le_sum fun j _ => by
  rcases κ j with c | v | u
  · cases c <;> exact le_rfl
  · exact Nat.zero_le _
  · exact le_rfl

/-- **All plans of a row**: a walk and a round trip from each end, each with what it owes. -/
theorem doorForced_plans {ρ : ℕ} {l' r' : ℕ → Bool} (K : DoorTurnsLinks G lo hi N p q o κ) (first : (κ 0).sort = .one) (last : (κ (N - 1)).sort = .one) (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (o0 : 0 < o)
    (count : doorForcedCount DoorForcedBig N (doorForcedSorts κ) 0 + doorForcedCount DoorForcedTwice N (doorForcedSorts κ) 0 + ρ ≤ 2 * doorTurnsSum DoorTurnsKind.ones N κ 0)
    (count' : doorForcedCount DoorForcedTight N (doorForcedSorts κ) 0 + 1 ≤ doorTurnsSum DoorTurnsKind.ones N κ 0)
    (N0 : 0 < N) (h0 : p 0 = q 0) (hN : p N = q N) (T : DoorTurnsSides N κ true l r) (T' : DoorTurnsSides N κ false l' r') :
    DoorForcedPlans G lo hi N S p q κ o l r l' r' F R ρ 0 (p 0) (p N) ∧ DoorForcedPlans G lo hi N S p q κ o l r l' r' F R ρ 0 (p N) (p 0) := by
  have room : ∀ {κ : ℕ → DoorTurnsKind}, doorForcedCount DoorForcedTight N (doorForcedSorts κ) 0 + 1 ≤ doorTurnsSum DoorTurnsKind.ones N κ 0 → 0 ≤ doorForcedLeft N κ 0 := fun {κ} h => by
    have : (doorForcedCount DoorForcedTight N (doorForcedSorts κ) 0 : ℝ) + 1 ≤ doorTurnsSum DoorTurnsKind.ones N κ 0 := by exact_mod_cast h
    unfold doorForcedLeft
    linarith
  constructor
  · obtain ⟨C, E, d1, d2, d4, t, d3⟩ := doorForced_round K P subset_rfl o0 N0 hN T'
    exact doorForced_ahead o0 (Or.inl first) N0 h0 (by have := doorForced_gift_ones N κ; omega) (room count') (doorForced_walk K P subset_rfl o0 first last N0 hN T) d3
      fun w hw => doorForced_round_row (X := fun j => doorCutsX p q j w) o0 first last N0 (fun j hj => doorTurns_known K P subset_rfl hj hw) d1 d2 d4 count
  · have P' : ∀ i ≤ N, DoorInnerCosts G lo hi (S (N - i)) (p (N - i)) (q (N - i)) (H (N - i)) (g (N - i)) (Q (N - i)) (F (N - i)) (R (N - i)) := fun i _ => P (N - i) (by omega)
    obtain ⟨f1, f2⟩ := doorForced_ends first last
    obtain ⟨r1, r2, r3⟩ := doorForced_counts_rev (N := N) (κ := κ)
    have r4 := doorTurns_sum_rev (N := N) (κ := κ) DoorTurnsKind.ones fun k => (doorTurns_rev_counts k).1
    have N0' : p (N - 0) = q (N - 0) ∧ p (N - N) = q (N - N) := by simpa using ⟨hN, h0⟩
    obtain ⟨C, E, d1, d2, d4, t, d3⟩ := doorForced_round K.rev P' subset_rfl o0 N0 N0'.2 T'.rev
    have := doorForced_ahead (ρ := ρ) (c := 0) o0 (Or.inl f1) N0 N0'.1 (by have := doorForced_gift_ones N (doorTurnsBack N κ); omega) (room (by omega)) (doorForced_walk K.rev P' subset_rfl o0 f1 f2 N0 N0'.2 T.rev) d3
      fun w hw => doorForced_round_row (X := fun j => doorCutsX (fun j => p (N - j)) (fun j => q (N - j)) j w) o0 f1 f2 N0 (fun j hj => doorTurns_known K.rev P' subset_rfl hj hw) d1 d2 d4 (by omega)
    simp only [Nat.sub_zero, Nat.sub_self] at this
    exact this.back (Or.inl first) (Or.inl last) N0 T

end Plans

/-! ## Offline at one cut -/

section Offline

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind} {κ : ℕ → DoorTurnsKind} {μ : Sym2 V → ℕ} {w : Sym2 V → ℝ}
/-- **`DoorTurnsThin` at one cut `i`**, of the kind `κ`. -/
structure DoorTurnsThinAt (G : SimpleGraph V) (p q : ℕ → V) (κ : DoorTurnsKind) (i : ℕ) : Prop where
  thin : DoorCutsThinAt G p q κ.wide i
  turn : κ.turns = 1 → ∀ a b, G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b) → κ.mask a b = true

omit [DecidableEq V] in
theorem doorForced_thin_cut (T : DoorTurnsThin G N p q κ) {i : ℕ} (hi' : i < N) : DoorTurnsThinAt G p q (κ i) i := ⟨T.thin.cut hi', T.turn i hi'⟩

omit [DecidableEq V] in
/-- An odd number of passages of a turn costs offline at least twice the cheaper link. -/
theorem doorForced_turn_low {y z : ℝ} {m n : ℕ} (o0 : 0 < o) (hy : o ≤ y ∧ y ≤ 2 * fullCutsBand * o) (hz : o ≤ z ∧ z ≤ 2 * fullCutsBand * o) (h : Odd (m + n)) : 2 * min y z + doorInnerCap o m n ≤ 2 * (m * y + n * z) := by
  have cap := doorCuts_cap_le (A := m) (B := n) o0
  have m1 := min_le_left y z
  have m2 := min_le_right y z
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have a := doorInner_times (x := z) (show 1 ≤ n by obtain ⟨t, ht⟩ := h; omega) (by linarith)
    have c : doorInnerCap o 0 n = 0 := by simp [doorInnerCap]
    rw [c]; push_cast at *; linarith
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have a := doorInner_times (x := y) (show 1 ≤ m from hm) (by linarith)
      have c : doorInnerCap o m 0 = 0 := by simp [doorInnerCap]
      rw [c]; push_cast at *; linarith
    · have t : (3 : ℝ) ≤ m + n := by exact_mod_cast (show 3 ≤ m + n by obtain ⟨t, ht⟩ := h; omega)
      have a1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have a2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have : y + z + (m + n - 2) * o ≤ m * y + n * z := by nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 hy.1), mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 hz.1)]
      have : o ≤ (m + n - 2) * o := by nlinarith
      linarith

omit [DecidableEq V] in
/-- The weights of an open or single cut, in the names of `EstimatesDoorCuts`. -/
theorem doorForced_num_cut {i : ℕ} {c : DoorCutsKind} (hk : κ i = .cut c) (hx : DoorTurnsNum (κ i) o (doorCutsX p q i w)) : DoorCutsNum (κ i).wide o (doorCutsX p q i w) := fun a b m =>
  hx a b (by rw [hk] at m ⊢; exact m)

section At

variable {κ : DoorTurnsKind} {i : ℕ} (C : ClosedRun G lo N S p q H (fun _ => o) k H' μ) (T : DoorTurnsThinAt G p q κ i)

omit [DecidableEq V] in
theorem doorForced_num_cut_at {c : DoorCutsKind} (hk : κ = .cut c) (hx : DoorTurnsNum κ o (doorCutsX p q i w)) : DoorCutsNum κ.wide o (doorCutsX p q i w) := fun a b m =>
  hx a b (by rw [hk] at m ⊢; exact m)

include C T

/-- The passages of a turn follow its links. -/
theorem doorForced_used (hi' : i < N) (ht : κ.turns = 1) (a b : Bool) (h : doorCutsN p q μ i a b ≠ 0) : κ.mask a b = true :=
  T.turn ht a b (C.link (Nat.lt_succ_self i) hi' (doorInner_member C hi'.le a) (doorInner_member C hi' b) h).2.1

/-- **A tour that walks, at one cut.** -/
theorem doorForced_off_odd_at {l' r' : ℕ → Bool} (o0 : 0 < o) (hi' : i < N) (hx : DoorTurnsNum κ o (doorCutsX p q i w)) (h : Odd (closedDeg (growthNodes N S) μ (p 0)))
    (hs : ¬ κ.wide.Solo → r' i = decide (Odd (closedOut S μ i (q i))) ∧ l' (i + 1) = decide (Odd (closedInn S μ i (q (i + 1))))) :
    DoorForcedOdd κ o (doorCutsX p q i w) (r' i) (l' (i + 1)) (2 * closedOver S μ w i - doorCutsSave o S p q μ i) := by
  have turn : κ.turns = 1 → (max (κ.leg (doorCutsX p q i w) false) (κ.leg (doorCutsX p q i w) true) ≤ 2 * closedOver S μ w i - doorCutsSave o S p q μ i + 4 / 10000000000 * o ∧
      doorTurnsPay o (κ.leg (doorCutsX p q i w) false) (κ.leg (doorCutsX p q i w) true) ≤ 2 * closedOver S μ w i - doorCutsSave o S p q μ i + o + 4 / 10000000000 * o) ∧
      2 * min (κ.leg (doorCutsX p q i w) false) (κ.leg (doorCutsX p q i w) true) ≤ 2 * closedOver S μ w i - doorCutsSave o S p q μ i + 4 / 10000000000 * o := fun ht => by
    have h : Odd (closedBetween μ (S i) (S (i + 1))) := by rw [← Nat.not_even_iff_odd] at h ⊢; exact fun h' => h ((C.parity hi').1 h')
    have hs := doorTurns_wide_open ht
    obtain ⟨-, e1, e2, -⟩ := doorCuts_open_at C T.thin hi' hs w
    obtain ⟨m, m', a1, a2, a3⟩ := doorTurns_turn_two (o := o) (x := doorCutsX p q i w) ht (doorForced_used C T hi' ht)
    rw [e1, a2] at h
    obtain ⟨u1, u2⟩ := doorTurns_turn_odd o0 (doorTurns_leg_num ht hx false) (doorTurns_leg_num ht hx true) h
    have u3 := doorForced_turn_low o0 (doorTurns_leg_num ht hx false) (doorTurns_leg_num ht hx true) h
    rw [doorCuts_save_open_at C T.thin hi' hs, e2, a1, a3]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
  refine ⟨fun c hk => ?_, fun ht => (turn ht).1, fun ht => (turn ht).2⟩
  have : DoorThreesOdd κ.wide o (doorCutsX p q i w) (r' i) (l' (i + 1)) (2 * closedOver S μ w i - doorCutsSave o S p q μ i) := doorThrees_off_odd_at C T.thin o0 hi' (doorForced_num_cut_at hk hx) h hs
  rwa [show κ.wide = c by rw [hk]; rfl] at this

/-- **A closed tour, at one cut.** -/
theorem doorForced_off_even_at (o0 : 0 < o) (hi' : i < N) (hx : DoorTurnsNum κ o (doorCutsX p q i w)) (h : Even (closedDeg (growthNodes N S) μ (p 0))) :
    DoorForcedEven κ o (doorCutsX p q i w) (2 * closedOver S μ w i - doorCutsSave o S p q μ i + if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0) := by
  refine ⟨fun c hk => ?_, fun ht => ?_⟩
  · have : DoorThreesEven κ.wide o (doorCutsX p q i w) (2 * closedOver S μ w i - doorCutsSave o S p q μ i + if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0) := doorThrees_off_even_at C T.thin o0 hi' (doorForced_num_cut_at hk hx) h
    rwa [show κ.wide = c by rw [hk]; rfl] at this
  · have h := (C.parity hi').2 h
    have hs := doorTurns_wide_open ht
    obtain ⟨-, e1, e2, -⟩ := doorCuts_open_at C T.thin hi' hs w
    obtain ⟨m, m', a1, a2, a3⟩ := doorTurns_turn_two (o := o) (x := doorCutsX p q i w) ht (doorForced_used C T hi' ht)
    rw [e1, a2] at h
    obtain ⟨u1, u2⟩ := doorTurns_turn_even o0 (doorTurns_leg_num ht hx false) (doorTurns_leg_num ht hx true) h
    rw [doorCuts_save_open_at C T.thin hi' hs, e1, e2, a1, a2, a3]
    constructor <;> linarith

/-- **A closed tour, at one cut, against a walk.**  A cut that is left out counts `51/10 · o` only: the walk pays at most `2 (1 + 10^-10) o` there and has to keep at most `3 o`. -/
theorem doorForced_off_even_walk_at (o0 : 0 < o) (hi' : i < N) (hx : DoorTurnsNum κ o (doorCutsX p q i w)) (h : Even (closedDeg (growthNodes N S) μ (p 0))) :
    DoorForcedEvenWalk κ o (doorCutsX p q i w) (2 * closedOver S μ w i - doorCutsSave o S p q μ i + if closedBetween μ (S i) (S (i + 1)) = 0 then 51 / 10 * o else 0) := by
  by_cases h0 : closedBetween μ (S i) (S (i + 1)) = 0
  · have zero : 2 * closedOver S μ w i - doorCutsSave o S p q μ i = 0 := by
      by_cases solo : κ.wide.Solo
      · obtain ⟨a, b, hk⟩ := id solo
        rw [doorCuts_save_solo_at C T.thin hi' solo, (doorCuts_solo_at C T.thin hi' hk w).2.2, h0]
        simp
      · obtain ⟨-, e1, e2, -⟩ := doorCuts_open_at C T.thin hi' solo w
        rw [e1] at h0
        rw [doorCuts_save_open_at C T.thin hi' solo, e2]
        unfold doorCutsAll at h0
        unfold doorCutsOver doorCutsCap
        obtain ⟨n1, n2, n3, n4⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨Nat.eq_zero_of_add_eq_zero_right (Nat.eq_zero_of_add_eq_zero_right (Nat.eq_zero_of_add_eq_zero_right h0)), Nat.eq_zero_of_add_eq_zero_left (Nat.eq_zero_of_add_eq_zero_right (Nat.eq_zero_of_add_eq_zero_right h0)), Nat.eq_zero_of_add_eq_zero_left (Nat.eq_zero_of_add_eq_zero_right h0), Nat.eq_zero_of_add_eq_zero_left h0⟩
        rw [n1, n2, n3, n4]
        simp [doorInnerCap]
    rw [zero, ite_eq_left h0, zero_add]
    refine ⟨fun a b hk => ?_, fun c hk hs e π k W => ?_, fun ht => ?_⟩
    · have := (hx a b (by rw [hk]; simp [DoorTurnsKind.mask, DoorCutsKind.mask])).2
      unfold fullCutsBand at this
      linarith
    · obtain ⟨b, m, -⟩ := doorCuts_low_get hs (fun _ _ => 0) false
      have := W.link _ _ m
      have := (hx _ b (by rw [hk]; exact m)).2
      unfold fullCutsBand at this
      linarith
    · have := max_le (doorTurns_leg_num ht hx false).2 (doorTurns_leg_num ht hx true).2
      unfold fullCutsBand at this
      linarith
  · have := (doorForced_off_even_at C T o0 hi' hx h).walk
    rw [ite_eq_right h0] at this ⊢
    exact this

end At

variable (C : ClosedRun G lo N S p q H (fun _ => o) k H' μ) (T : DoorTurnsThin G N p q κ)

include C T

/-- `doorForced_off_odd_at` in a row. -/
theorem doorForced_off_odd {i : ℕ} {l' r' : ℕ → Bool} (o0 : 0 < o) (hi' : i < N) (hx : DoorTurnsNum (κ i) o (doorCutsX p q i w)) (h : Odd (closedDeg (growthNodes N S) μ (p 0)))
    (hs : ¬ (κ i).wide.Solo → r' i = decide (Odd (closedOut S μ i (q i))) ∧ l' (i + 1) = decide (Odd (closedInn S μ i (q (i + 1))))) :
    DoorForcedOdd (κ i) o (doorCutsX p q i w) (r' i) (l' (i + 1)) (2 * closedOver S μ w i - doorCutsSave o S p q μ i) := doorForced_off_odd_at C (doorForced_thin_cut T hi') o0 hi' hx h hs

/-- `doorForced_off_even_at` in a row. -/
theorem doorForced_off_even {i : ℕ} (o0 : 0 < o) (hi' : i < N) (hx : DoorTurnsNum (κ i) o (doorCutsX p q i w)) (h : Even (closedDeg (growthNodes N S) μ (p 0))) :
    DoorForcedEven (κ i) o (doorCutsX p q i w) (2 * closedOver S μ w i - doorCutsSave o S p q μ i + if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0) := doorForced_off_even_at C (doorForced_thin_cut T hi') o0 hi' hx h

/-- `doorForced_off_even_walk_at` in a row. -/
theorem doorForced_off_even_walk {i : ℕ} (o0 : 0 < o) (hi' : i < N) (hx : DoorTurnsNum (κ i) o (doorCutsX p q i w)) (h : Even (closedDeg (growthNodes N S) μ (p 0))) :
    DoorForcedEvenWalk (κ i) o (doorCutsX p q i w) (2 * closedOver S μ w i - doorCutsSave o S p q μ i + if closedBetween μ (S i) (S (i + 1)) = 0 then 51 / 10 * o else 0) := doorForced_off_even_walk_at C (doorForced_thin_cut T hi') o0 hi' hx h

open Classical in
omit T in
/-- **At most one place where a tour is not joined**, as `doorInner_apart`, where a cut that is left out counts `51/10 · o`. -/
theorem doorForced_apart (o0 : 0 < o) :
    (∑ i ∈ Finset.range N, if closedBetween μ (S i) (S (i + 1)) = 0 then 51 / 10 * o else 0) + (∑ i ∈ Finset.range (N - 1), if ClosedBad S p q μ i then 2 * o else 0) ≤ 51 / 10 * o := by
  have ap := (doorInner_apart C o0).2
  have scale : (∑ i ∈ Finset.range N, if closedBetween μ (S i) (S (i + 1)) = 0 then 51 / 10 * o else 0) = 51 / 61 * ∑ i ∈ Finset.range N, if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  have pos : 0 ≤ ∑ i ∈ Finset.range (N - 1), if ClosedBad S p q μ i then 2 * o else 0 := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  by_cases c : ∃ j < N, closedBetween μ (S j) (S (j + 1)) = 0
  · obtain ⟨j, hj, hZ⟩ := c
    have := Finset.single_le_sum (f := fun i => if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0) (fun i _ => by split_ifs <;> positivity) (Finset.mem_range.2 hj)
    simp only [ite_eq_left hZ] at this
    rw [scale]
    linarith
  · rw [Finset.sum_eq_zero (s := Finset.range N) fun i hi' => ite_eq_right fun h => c ⟨i, Finset.mem_range.1 hi', h⟩, zero_add]
    refine (doorInner_once_sum (c := 2 * o) (by positivity) fun i j hij hj' h1 h2 => ?_).trans (by linarith)
    have hj : j + 1 < N := by omega
    obtain ⟨A, a1, a2, a3, -⟩ := C.off_bad (by omega) h1
    obtain ⟨A', b1, -, b3, ⟨v, v1, v2⟩, -⟩ := C.off_bad hj h2
    exact C.same (b3.trans (ClosedRun.sub_pre hj.le)) a1 b1 (a2 C.start) (fun h => C.stop hj (b3 h)) v2 fun h => by have := (C.pre hj.le (by omega) v1).1 (a3 h); omega

end Offline

/-! ## A row is a part -/

section Rows

variable {V : Type} {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ} {o H' : ℝ} {k : ℕ → MissKind} {κ : ℕ → DoorTurnsKind}

/-- **A row of parts is a part, if it has the four plans of `DoorForcedPlans`** with `ρ = 1` and any `c`: a walk that keeps `c` more against a closed tour allows `c` more to a round trip against an offline walk, through the number `Q` of the row. -/
theorem doorForced_row_of [DecidableEq V] {c : ℕ} (E : MissFrame G lo N S p q H (fun _ => o) k H') (K : DoorTurnsLinks G lo hi N p q o κ) (T : DoorTurnsThin G N p q κ) (first : (κ 0).sort = .one) (last : (κ (N - 1)).sort = .one)
    (plans : ∀ l r l' r', DoorTurnsSides N κ true l r → DoorTurnsSides N κ false l' r' → DoorForcedPlans G lo hi N S p q κ o l r l' r' F R 1 c (p 0) (p N) ∧ DoorForcedPlans G lo hi N S p q κ o l r l' r' F R 1 c (p N) (p 0))
    (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (N2 : 2 ≤ N) (hN : N ≤ 5 * 10 ^ 8) (hne : ∀ i, 0 < i → i < N → p i ≠ q i) (hQ : Q 0 = 0 ∧ Q N = 0) (grow : 2 * fullCutsBand * o ≤ H') :
    ∃ g' Q' F' R', DoorInnerCosts G lo hi (growthNodes N S) (p 0) (p N) H' g' Q' F' R' := by
  classical
  have o0 : 0 < o := E.pos 0 E.some
  have hN' : (N : ℝ) ≤ 500000000 := by exact_mod_cast hN
  have mem : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi' => ⟨(P i hi').memp, (P i hi').memq⟩
  obtain ⟨l, r, s1, b1⟩ := doorTurns_best N κ true (fun l r => doorInnerAim N Q l r - 2 * (doorForcedV N κ l r 0 (l 0) : ℝ) * o) fun l r l' r' h => by
    rw [doorCuts_aim_congr h, doorForced_V_congr (κ' := κ) (fun _ _ => rfl) h N 0 (by omega), (h 0 (Nat.zero_le _)).1]
  obtain ⟨l', r', s2, b2⟩ := doorTurns_best N κ false (fun l r => doorInnerAim N Q l r) fun l r l' r' h => doorCuts_aim_congr h
  obtain ⟨⟨⟨Z₁, c1, c3⟩, Z₂, d1, d3⟩, ⟨Z₃, c4, c6⟩, Z₄, d4, d6⟩ := plans l r l' r' s1 s2
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = doorTurnsSum DoorTurnsKind.ones N κ 0 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 * (doorForcedV N κ l r 0 (l 0) : ℝ) * o := ⟨_, rfl⟩
  have S2 : 2 * o ≤ s * o := by
    have : 2 ≤ doorTurnsSum DoorTurnsKind.ones N κ 0 := by
      have := Finset.sum_le_sum_of_subset (s := {0, N - 1}) (t := Finset.Ico 0 N) (f := fun i => (κ i).ones) (fun i hi' => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi'; exact Finset.mem_Ico.2 (by omega))
      have on : ∀ {κ : DoorTurnsKind}, κ.sort = .one → κ.ones = 1 := fun {κ} h => by rw [(doorTurns_sort κ).1.1, h]; rfl
      rw [Finset.sum_pair (by omega), on first, on last] at this
      exact this
    have := doorThrees_cast o0 this
    rw [← hs] at this
    exact_mod_cast this
  have num : ∀ w, GrowthOk G (growthNodes N S) lo hi w → ∀ i < N, DoorTurnsNum (κ i) o (doorCutsX p q i w) := fun w hw i hi' => doorTurns_known K P subset_rfl hi' hw
  have small : (N : ℝ) * (4 / 10000000000 * o) ≤ 2 / 10 * o := by nlinarith
  have small' : (N : ℝ) * (1 / 10000000000 * o) ≤ 1 / 20 * o := by nlinarith
  have No : (N : ℝ) * o ≤ 500000000 * o := mul_le_mul_of_nonneg_right hN' o0.le
  have h2 : 2 * o ≤ H' := (doorWalks_band o0).1.trans grow
  have g0 : 0 ≤ ∑ i ∈ Finset.range (N + 1), g i := Finset.sum_nonneg fun i hi' => (P i (by have := Finset.mem_range.1 hi'; omega)).posg
  -- each pair of a walk and a round trip
  have main : ∀ {Z Z' : (Sym2 V → ℝ) → ℝ}, (∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorForcedWalkRow N κ o l r (fun j => doorCutsX p q j w) c (Z w)) →
      (∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorForcedRoundRow N κ o (fun j => doorCutsX p q j w) 1 c (Z' w)) → ∀ w, GrowthOk G (growthNodes N S) lo hi w →
      (doorThreesParts N l r F R 0 w + Z w ≤ 100000000000 * (∑ i ∈ Finset.range (N + 1), g i + o / 10) ∧ doorThreesParts N l' r' F R 0 w + Z' w ≤ 100000000000 * (∑ i ∈ Finset.range (N + 1), g i + o / 10)) ∧
      ∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ →
        (Odd (closedDeg (growthNodes N S) μ (p 0)) → doorThreesParts N l r F R 0 w + Z w + (∑ i ∈ Finset.range (N + 1), g i + o / 10) ≤ 2 * closedCost (growthNodes N S) μ w ∧
          doorThreesParts N l' r' F R 0 w + Z' w + (∑ i ∈ Finset.range (N + 1), g i + o / 10) ≤ 2 * closedCost (growthNodes N S) μ w + (doorInnerAim N Q l r - X - doorInnerAim N Q l' r' + (N + s + c) * o - 3 / 5 * o)) ∧
        (Even (closedDeg (growthNodes N S) μ (p 0)) → ∃ z z', z ≤ 51 / 10 * o ∧ z' ≤ 61 / 10 * o ∧ (ClosedJoin (growthNodes N S) (p 0) (p N) μ → z ≤ 0 ∧ z' = 0) ∧
          doorThreesParts N l r F R 0 w + Z w + (∑ i ∈ Finset.range (N + 1), g i + o / 10) + (doorInnerAim N Q l r - X - doorInnerAim N Q l' r' + (N + s + c) * o - 3 / 5 * o) + 6 / 5 * o ≤ 2 * closedCost (growthNodes N S) μ w + z ∧
          doorThreesParts N l' r' F R 0 w + Z' w + (∑ i ∈ Finset.range (N + 1), g i + o / 10) + 11 / 5 * o ≤ 2 * closedCost (growthNodes N S) μ w + z') := by
    intro Z Z' W1 W2 w hw
    have y1 := W1 w hw
    have y2 := W2 w hw
    have rest : ∀ l r, doorThreesParts N l r F R 0 w = ∑ i ∈ Finset.range (N + 1), doorInnerMode F R l r i w := fun l r => by unfold doorThreesParts; rw [Finset.range_eq_Ico]
    rw [rest, rest]
    refine ⟨?_, fun μ U => ?_⟩
    · have caps : ∀ l r, ∑ i ∈ Finset.range (N + 1), doorInnerMode F R l r i w ≤ 100000000000 * ∑ i ∈ Finset.range (N + 1), g i := fun l r => by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi' => ?_
        have hi' : i ≤ N := by have := Finset.mem_range.1 hi'; omega
        unfold doorInnerMode
        split_ifs
        exacts [(P i hi').capR w (port_row_sub hi' hw), (P i hi').capF w (port_row_sub hi' hw)]
      have u1 := caps l r
      have u2 := caps l' r'
      have := y1.low
      have := y2.low
      constructor <;> linarith
    · have D : ClosedRun G lo N S p q H (fun _ => o) k H' μ := ⟨E, mem, U⟩
      obtain ⟨u, v, t, odd, key⟩ := doorCuts_parts D T.thin P hne hQ hw
      have t := doorTurns_sides D T t odd
      have loss := doorCuts_loss_sum D o0 hne
      have k1 := key l r
      have k2 := key l' r'
      rw [D.weight w]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [decide_eq_true h] at t
        have ap := (doorInner_apart D o0).1 (U.join_of_odd h)
        have z' : 0 ≤ ∑ i ∈ Finset.range N, if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0 := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
        have cut := fun i (hi' : i < N) => doorForced_off_odd (l' := u) (r' := v) D T o0 hi' (num w hw i hi') h (odd i hi')
        have a := y1.odd _ u v t cut
        have b := y2.odd _ u v t cut
        rw [Nat.cast_one] at b
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at a b
        rw [← hX] at a
        rw [← hs] at b
        have := b1 u v t
        rw [← hX] at this
        constructor <;> linarith
      · rw [decide_eq_false (Nat.not_odd_iff_even.2 h)] at t
        have ap := doorInner_apart D o0
        have cut := fun i (hi' : i < N) => doorForced_off_even D T o0 hi' (num w hw i hi') h
        have cut' := fun i (hi' : i < N) => doorForced_off_even_walk D T o0 hi' (num w hw i hi') h
        have a := y1.even _ cut'
        have b := y2.even _ cut
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at a b
        rw [← hX, ← hs] at a
        rw [← hs] at b
        have := b2 u v t
        refine ⟨_, _, doorForced_apart D o0, ap.2, fun J => ⟨?_, ap.1 J⟩, ?_, ?_⟩
        · obtain ⟨a, b⟩ := D.whole J
          rw [Finset.sum_eq_zero fun i hi' => ite_eq_right (a i (Finset.mem_range.1 hi')), Finset.sum_eq_zero fun i hi' => ite_eq_right (b i (by have := Finset.mem_range.1 hi'; omega)), add_zero]
        · linarith
        · linarith
  have m1 := main c1 d1
  have m2 := main c4 d4
  refine ⟨∑ i ∈ Finset.range (N + 1), g i + o / 10, doorInnerAim N Q l r - X - doorInnerAim N Q l' r' + (N + s + c) * o - 3 / 5 * o,
    fun w => max (doorThreesParts N l r F R 0 w + Z₁ w) (doorThreesParts N l r F R 0 w + Z₃ w), fun w => max (doorThreesParts N l' r' F R 0 w + Z₂ w) (doorThreesParts N l' r' F R 0 w + Z₄ w),
    growth_sub (Nat.zero_le _) S (mem 0 (Nat.zero_le _)).1, growth_sub le_rfl S (mem N le_rfl).1, by linarith, fun B hB => (c3 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_left _ _, fun B hB => (c6 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_right _ _,
    fun B hB => (d3 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_left _ _, fun B hB => (d6 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_right _ _, fun w hw μ U h => ?_, fun w hw μ U h J => ?_, fun w hw μ U h => ?_, fun w hw => max_le (m1 w hw).1.1 (m2 w hw).1.1, fun w hw => max_le (m1 w hw).1.2 (m2 w hw).1.2⟩
  · obtain ⟨a1, a2⟩ := ((m1 w hw).2 μ U).1 h
    obtain ⟨a3, a4⟩ := ((m2 w hw).2 μ U).1 h
    constructor
    · rcases max_choice (doorThreesParts N l r F R 0 w + Z₁ w) (doorThreesParts N l r F R 0 w + Z₃ w) with e | e <;> rw [e] <;> assumption
    · rcases max_choice (doorThreesParts N l' r' F R 0 w + Z₂ w) (doorThreesParts N l' r' F R 0 w + Z₄ w) with e | e <;> rw [e] <;> assumption
  · obtain ⟨z, z', -, -, z1, a1, a2⟩ := ((m1 w hw).2 μ U).2 h
    obtain ⟨y, y', -, -, z2, a3, a4⟩ := ((m2 w hw).2 μ U).2 h
    obtain ⟨z1, z3⟩ := z1 J
    obtain ⟨z2, z4⟩ := z2 J
    constructor
    · rcases max_choice (doorThreesParts N l r F R 0 w + Z₁ w) (doorThreesParts N l r F R 0 w + Z₃ w) with e | e <;> rw [e] <;> linarith
    · rcases max_choice (doorThreesParts N l' r' F R 0 w + Z₂ w) (doorThreesParts N l' r' F R 0 w + Z₄ w) with e | e <;> rw [e] <;> linarith
  · obtain ⟨z, z', z1, z3, -, a1, a2⟩ := ((m1 w hw).2 μ U).2 h
    obtain ⟨y, y', z2, z4, -, a3, a4⟩ := ((m2 w hw).2 μ U).2 h
    constructor
    · rcases max_choice (doorThreesParts N l r F R 0 w + Z₁ w) (doorThreesParts N l r F R 0 w + Z₃ w) with e | e <;> rw [e] <;> linarith
    · rcases max_choice (doorThreesParts N l' r' F R 0 w + Z₂ w) (doorThreesParts N l' r' F R 0 w + Z₄ w) with e | e <;> rw [e] <;> linarith

/-- **A row of parts is a part**: a single link at both ends, and between them single links, pairs, full cuts, cuts with three links and turns in any order, at most `5 · 10^8` cuts in all, with two conditions on the runs, `s` the number of all single links.
The runs with a full cut or a cut with three links, and the runs that can force a missing link and have two or more cuts with three links, are at most `2 s - 1` together.  The runs that can force a missing link are at most `s - 1`.
The next cut weighs at least `2 (1 + 10^-10) o`. -/
theorem doorForced_row [DecidableEq V] (E : MissFrame G lo N S p q H (fun _ => o) k H') (K : DoorTurnsLinks G lo hi N p q o κ) (T : DoorTurnsThin G N p q κ) (first : (κ 0).sort = .one) (last : (κ (N - 1)).sort = .one)
    (count : doorForcedCount DoorForcedBig N (doorForcedSorts κ) 0 + doorForcedCount DoorForcedTwice N (doorForcedSorts κ) 0 + 1 ≤ 2 * doorTurnsSum DoorTurnsKind.ones N κ 0)
    (count' : doorForcedCount DoorForcedTight N (doorForcedSorts κ) 0 + 1 ≤ doorTurnsSum DoorTurnsKind.ones N κ 0)
    (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (N2 : 2 ≤ N) (hN : N ≤ 5 * 10 ^ 8) (hne : ∀ i, 0 < i → i < N → p i ≠ q i) (hQ : Q 0 = 0 ∧ Q N = 0) (grow : 2 * fullCutsBand * o ≤ H') :
    ∃ g' Q' F' R', DoorInnerCosts G lo hi (growthNodes N S) (p 0) (p N) H' g' Q' F' R' :=
  doorForced_row_of (c := 0) E K T first last (fun _ _ _ _ s1 s2 => doorForced_plans K first last P (E.pos 0 E.some) count count' E.some E.first E.last s1 s2) P N2 hN hne hQ grow

/-! ### Orders of the cuts -/

/-- **The order of the cuts** `0, …, M` of a row: an order of `EstimatesDoorTurns`, or one link at both ends and between them **cuts of all six kinds in any order**, at most `5 · 10^8` cuts in all, with two conditions on the runs, `s` the number of inner single links.
The runs with a full cut or a cut with three links, and the runs that can force a missing link and have two or more cuts with three links, are at most `2 s + 2` together; the runs that can force a missing link are at most `s + 1`. -/
def DoorForcedOrder (M : ℕ) (k : ℕ → MissKind) : Prop :=
  DoorTurnsOrder M k ∨ (1 ≤ M ∧ M + 1 ≤ 5 * 10 ^ 8 ∧ k 0 = .into ∧ k M = .out ∧
    doorForcedCount DoorForcedBig (M + 1) k 0 + doorForcedCount DoorForcedTwice (M + 1) k 0 ≤ 2 * ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (k i) + 2 ∧ doorForcedCount DoorForcedTight (M + 1) k 0 ≤ ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (k i) + 1)

/-- The names of the two cuts at the ends do not matter for the runs. -/
theorem doorForced_names {z k : ℕ → MissKind} {M s t : ℕ} (k0 : k 0 = .into) (k1 : k M = .out) (hz : ∀ i, 0 < i → i < M → z i = k i) (ht : t < M + 1) :
    (DoorForcedRun z s t → DoorForcedRun k s t) ∧ (DoorForcedBig z s t → DoorForcedBig k s t) ∧ (DoorForcedTight z s t → DoorForcedTight k s t) ∧ (DoorForcedTwice z s t → DoorForcedTwice k s t) := by
  have fix : ∀ i ≤ M, DoorForcedFix (z i) → DoorForcedFix (k i) := fun i hi h => by
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · rw [k0]; exact Or.inr (Or.inl rfl)
    · rcases hi.eq_or_lt with rfl | i1
      · rw [k1]; exact Or.inr (Or.inr rfl)
      · rwa [← hz i i0 i1]
  have run : DoorForcedRun z s t → DoorForcedRun k s t := fun h => by
    have st := h.lt
    exact ⟨st, fix s (by omega) h.fore, fix t (by omega) h.aft, fun j j1 j2 => by rw [← hz j (by omega) (by omega)]; exact h.mid j j1 j2⟩
  have tight : DoorForcedTight z s t → DoorForcedTight k s t := fun ⟨R, fo, af, slim, j, j1, j2, h⟩ => by
    have st := R.lt
    refine ⟨run R, ?_, ?_, fun i i1 i2 => by rw [← hz i (by omega) (by omega)]; exact slim i i1 i2, j, j1, j2, by rw [← hz j (by omega) (by omega)]; exact h⟩
    · rcases Nat.eq_zero_or_pos s with rfl | s0
      · exact Or.inr k0
      · rwa [← hz s s0 (by omega)]
    · by_cases e : t = M
      · rw [e]; exact Or.inr k1
      · rwa [← hz t (by omega) (by omega)]
  refine ⟨run, fun ⟨R, j, j1, j2, h⟩ => ⟨run R, j, j1, j2, by rw [← hz j (by omega) (by omega)]; exact h⟩, tight, fun ⟨R, j, j', j1, j2, j3, h, h'⟩ => ⟨tight R, j, j', j1, j2, j3, ?_, ?_⟩⟩
  · rw [← hz j (by omega) (by omega)]; exact h
  · rw [← hz j' (by omega) (by omega)]; exact h'

/-- **The names of the ports and of the cuts of a row** with a single link at both ends: the ports of each part get the names `false` and `true` so that a pair joins equal names, as in `doorCuts_layout`; the kinds `κ` have the sorts of the row, but both ends are single links. -/
theorem doorForced_layout_names [DecidableEq V] {Ord : ℕ → (ℕ → MissKind) → Prop} (X : DoorPairsLayout Ord G lo hi N S p q H o k H') (k0 : k 0 = .into) (k1 : k (N - 1) = .out) (long : 2 ≤ N) (h : ∀ i ≤ N, DoorInnerGood G lo hi (S i) (p i) (q i) (H i)) :
    ∃ (p' q' : ℕ → V) (κ : ℕ → DoorTurnsKind) (g Q : ℕ → ℝ) (F R : ℕ → (Sym2 V → ℝ) → ℝ), MissFrame G lo N S p' q' H (fun _ => o) k H' ∧ DoorTurnsLinks G lo hi N p' q' o κ ∧ DoorTurnsThin G N p' q' κ ∧
      ((κ 0).sort = .one ∧ (κ (N - 1)).sort = .one ∧ ∀ i, 0 < i → i < N - 1 → (κ i).sort = k i) ∧ (∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p' i) (q' i) (H i) (g i) (Q i) (F i) (R i)) ∧ (∀ i, 0 < i → i < N → p' i ≠ q' i) ∧ (Q 0 = 0 ∧ Q N = 0) ∧
      p' 0 = p 0 ∧ p' N = p N ∧ p 0 ≠ p N := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at k1
  have E := X.frame
  obtain ⟨f, hf⟩ := doorInner_align E.cut
  have E' := doorInner_frame E f
  have h' : ∀ i ≤ M + 1, DoorInnerGood G lo hi (S i) (doorInnerPort (p i) (q i) (f i)) (doorInnerPort (p i) (q i) !f i) (H i) := fun i hi' => by
    cases f i
    exacts [h i hi', (h i hi').flip]
  choose! g Q F R P PQ using h'
  have po : ∀ i a, doorInnerPort (p i) (q i) a = p i ∨ doorInnerPort (p i) (q i) a = q i := fun i a => by
    cases a
    exacts [Or.inl rfl, Or.inr rfl]
  -- the links of cut `i`: a single link, or two ports on both sides and the links of its kind
  let Single : ℕ → DoorTurnsKind → Prop := fun i κ => ∃ a b, κ = .cut (.one a b) ∧ DoorShortSingle G p q i (doorInnerPort (p i) (q i) (a ^^ f i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (b ^^ f (i + 1)))
  let Open : ℕ → DoorTurnsKind → Prop := fun i κ => (0 < i ∧ i < M) ∧ κ.ones = 0 ∧ ∀ a b, G.Adj (doorInnerPort (p i) (q i) (a ^^ f i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (b ^^ f (i + 1))) ↔ κ.mask a b = true
  have single : ∀ i < M + 1, ((k i = .into ∧ p i = q i) ∨ (k i = .out ∧ p (i + 1) = q (i + 1)) ∨ k i = .one) → ∃ κ, Single i κ ∧ κ.sort = .one := fun i hi' h2 => by
    obtain ⟨c, d, hs⟩ := doorShort_single (E.cut i hi') h2
    obtain ⟨a, ha⟩ := doorInner_port_of hs.1
    obtain ⟨b, hb⟩ := doorInner_port_of hs.2.1
    exact ⟨.cut (.one (a ^^ f i) (b ^^ f (i + 1))), ⟨_, _, rfl, by simpa [← ha, ← hb] using hs⟩, rfl⟩
  have named : ∀ i, ∃ κ, i < M + 1 → (Single i κ ∨ Open i κ) ∧ ((i = 0 ∨ i = M) → κ.sort = .one) ∧ (0 < i → i < M → κ.sort = k i) := fun i => by
    by_cases hi' : i < M + 1
    · suffices ∃ κ, (Single i κ ∨ Open i κ) ∧ ((i = 0 ∨ i = M) → κ.sort = .one) ∧ (0 < i → i < M → κ.sort = k i) from this.imp fun _ h _ => h
      rcases Nat.eq_zero_or_pos i with rfl | i0
      · obtain ⟨κ, a, b⟩ := single 0 hi' (Or.inl ⟨k0, E.first⟩)
        exact ⟨κ, Or.inl a, fun _ => b, fun h => absurd h (lt_irrefl _)⟩
      · rcases Nat.lt_or_ge i M with t | t
        · have c := E.cut i hi'
          have inner : ∀ {κ : DoorTurnsKind}, κ.ones = 0 → κ.sort = k i → (∀ a b, G.Adj (doorInnerPort (p i) (q i) (a ^^ f i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (b ^^ f (i + 1))) ↔ κ.mask a b = true) →
              ∃ κ, (Single i κ ∨ Open i κ) ∧ ((i = 0 ∨ i = M) → κ.sort = .one) ∧ (0 < i → i < M → κ.sort = k i) := fun {κ} h1 h2 h3 => ⟨κ, Or.inr ⟨⟨i0, t⟩, h1, h3⟩, fun h => by omega, fun _ _ => h2⟩
          cases e : k i with
          | one =>
            obtain ⟨κ, a, b⟩ := single i hi' (Or.inr (Or.inr e))
            exact ⟨κ, Or.inl a, fun _ => b, fun _ _ => b⟩
          | pair => rw [← e]; exact inner (κ := .cut .pair) rfl e.symm fun a b => (hf i hi' e a b).trans (by simp [DoorTurnsKind.mask, DoorCutsKind.mask])
          | full =>
            rw [e] at c
            rw [← e]
            exact inner (κ := .cut .full) rfl e.symm fun a b => ⟨fun _ => rfl, fun _ => c _ _ (po _ _) (po _ _)⟩
          | three =>
            rw [e] at c
            obtain ⟨κ, h⟩ := doorCuts_named_three (f := f) c
            rw [← e]
            rcases h with ⟨h, -⟩ | ⟨h, h'⟩
            · simp at h
            · obtain ⟨u, v, rfl⟩ : κ.Tri := by simpa using h
              exact inner (κ := .cut (.three u v)) rfl e.symm h'
          | into =>
            rw [e] at c
            obtain ⟨v, h⟩ := doorTurns_named.1 c
            rw [← e]
            exact inner (κ := .into v) rfl e.symm h
          | out =>
            rw [e] at c
            obtain ⟨u, h⟩ := doorTurns_named.2 c
            rw [← e]
            exact inner (κ := .out u) rfl e.symm h
        · obtain rfl : i = M := by omega
          obtain ⟨κ, a, b⟩ := single _ hi' (Or.inr (Or.inl ⟨k1, by rw [show i + 1 = i + 1 from rfl]; exact E.last⟩))
          exact ⟨κ, Or.inl a, fun _ => b, fun _ h => absurd h (lt_irrefl _)⟩
    · exact ⟨.cut .pair, fun a => absurd a hi'⟩
  choose κ hκ using named
  have ends : ∀ i < M + 1, (i = 0 ∨ i = M) → (κ i).sort = .one := fun i hi' => (hκ i hi').2.1
  have inner : ∀ i, 0 < i → i < M → (κ i).sort = k i := fun i i0 i1 => (hκ i (by omega)).2.2 i0 i1
  have first : (κ 0).sort = .one := ends 0 (by omega) (Or.inl rfl)
  have last : (κ (M + 1 - 1)).sort = .one := ends _ (by omega) (Or.inr rfl)
  have K : DoorTurnsLinks G lo hi (M + 1) (fun i => doorInnerPort (p i) (q i) (f i)) (fun i => doorInnerPort (p i) (q i) !f i) o κ := by
    refine ⟨fun i hi' a b m => ?_, fun i hi' a b => ?_⟩ <;> simp only [doorInner_port_xor]
    · rcases (hκ i hi').1 with ⟨a', b', e, hs⟩ | ⟨-, -, hs⟩
      · rw [e] at m
        simp only [DoorTurnsKind.mask, DoorCutsKind.mask, Bool.and_eq_true, beq_iff_eq] at m
        rw [m.1, m.2]; exact hs.2.2.1
      · exact (hs a b).2 m
    · exact fun hab => ⟨E.low i hi' _ _ (po _ _) (po _ _) hab, X.high i hi' _ _ (po _ _) (po _ _) hab⟩
  have shut : ∀ {κ : DoorTurnsKind}, κ.ones = 0 → ¬ κ.wide.Solo := fun {κ} h hs => by
    rcases κ with c | v | u
    · obtain ⟨a, b, rfl⟩ : c.Solo := hs
      exact absurd h (by simp [DoorTurnsKind.ones])
    all_goals exact absurd hs (doorCuts_not_solo (Or.inr (Or.inl rfl)))
  have T : DoorTurnsThin G (M + 1) (fun i => doorInnerPort (p i) (q i) (f i)) (fun i => doorInnerPort (p i) (q i) !f i) κ := by
    refine ⟨⟨fun i hi' a b e a' b' => ?_, fun i hi' hs a b => ?_, fun i hi' hs => ?_⟩, fun i hi' ht a b => ?_⟩
    · simp only [doorInner_port_xor]
      rcases (hκ i hi').1 with ⟨a'', b'', e', hs⟩ | ⟨-, h, -⟩
      · simp only [e', DoorTurnsKind.wide] at e
        cases e
        exact hs.2.2.2 _ _ (po _ _) (po _ _)
      · exact absurd ⟨a, b, e⟩ (shut h)
    · simp only [doorInner_port_xor]
      rcases (hκ i hi').1 with ⟨a'', b'', e', -⟩ | ⟨-, -, h⟩
      · exact absurd ⟨a'', b'', by simp only [e']; rfl⟩ hs
      · intro ad
        have := (h a b).1 ad
        show (κ i).wide.mask a b = true
        cases e : κ i with
        | cut c => rw [e] at this; exact this
        | into v => rfl
        | out u => rfl
    · rcases (hκ i hi').1 with ⟨a'', b'', e', -⟩ | ⟨⟨i0, i1⟩, -, -⟩
      · exact absurd ⟨a'', b'', by simp only [e']; rfl⟩ hs
      · exact ⟨fun e => X.two i i0 hi' (by cases hh : f i <;> rw [hh] at e; exacts [e, e.symm]), fun e => X.two (i + 1) (by omega) (by omega) (by cases hh : f (i + 1) <;> rw [hh] at e; exacts [e, e.symm])⟩
    · simp only [doorInner_port_xor]
      rcases (hκ i hi').1 with ⟨a'', b'', e', -⟩ | ⟨-, -, h⟩
      · rw [e'] at ht; exact absurd ht (by simp [DoorTurnsKind.turns])
      · exact (h a b).1
  have e0 : doorInnerPort (p 0) (q 0) (f 0) = p 0 := by rw [← E.first, doorInner_port_self]
  have eN : doorInnerPort (p (M + 1)) (q (M + 1)) (f (M + 1)) = p (M + 1) := by rw [← E.last, doorInner_port_self]
  exact ⟨_, _, κ, g, Q, F, R, E', K, T, ⟨first, last, inner⟩, P, fun i i0 i1 e => X.two i i0 i1 (by cases hh : f i <;> rw [hh] at e; exacts [e, e.symm]), ⟨PQ 0 (Nat.zero_le _) E'.first, PQ (M + 1) le_rfl E'.last⟩, e0, eN,
    fun e => Finset.disjoint_left.1 (E.apart 0 (Nat.zero_le _) (M + 1) le_rfl (by omega)) (e0 ▸ (P 0 (Nat.zero_le _)).memp) (e ▸ (eN ▸ (P (M + 1) le_rfl).memp))⟩

/-- **A row is a part if its parts are, by two counts of its runs only**: `B + D₂ ≤ 2 s + 3` and `D ≤ s + 1`, for growth at least `2 (1 + 10^-10)`; `Ord` may be any order.  The names of the ports are chosen as in `doorCuts_layout`. -/
theorem doorForced_layout_counts [DecidableEq V] {Ord : ℕ → (ℕ → MissKind) → Prop} (X : DoorPairsLayout Ord G lo hi N S p q H o k H') (N9 : N ≤ 5 * 10 ^ 8) (k0 : k 0 = .into) (k1 : k (N - 1) = .out)
    (count : doorForcedCount DoorForcedBig N k 0 + doorForcedCount DoorForcedTwice N k 0 ≤ 2 * ∑ i ∈ Finset.Ico 1 (N - 1), doorTurnsOne (k i) + 3) (count' : doorForcedCount DoorForcedTight N k 0 ≤ ∑ i ∈ Finset.Ico 1 (N - 1), doorTurnsOne (k i) + 1) (long : 2 ≤ N) (grow : 2 * fullCutsBand * o ≤ H') (h : ∀ i ≤ N, DoorInnerGood G lo hi (S i) (p i) (q i) (H i)) :
    DoorInnerGood G lo hi (growthNodes N S) (p 0) (p N) H' := by
  obtain ⟨p', q', κ, g, Q, F, R, E, K, T, ⟨first, last, inner⟩, P, two, hQ, e0, eN, ne⟩ := doorForced_layout_names X k0 k1 long h
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at k1 count count' inner last
  have n1 : doorTurnsSum DoorTurnsKind.ones (M + 1) κ 0 = 2 + ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (k i) := by
    unfold doorTurnsSum
    have ones := fun κ => (doorTurns_sort κ).1.1
    obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.sum_Ico_succ_top (by omega), ones, ones (κ (n + 1)), first, last]
    have mid : ∑ i ∈ Finset.Ico (0 + 1) (n + 1), (κ i).ones = ∑ i ∈ Finset.Ico 1 (n + 1), doorTurnsOne (k i) := Finset.sum_congr rfl fun i hi' => by
      have := Finset.mem_Ico.1 hi'
      rw [ones, inner i (by omega) (by omega)]
    rw [mid]
    simp only [doorTurnsOne]
    omega
  have names := fun s t (ht : t < M + 1) => doorForced_names (z := doorForcedSorts κ) (s := s) k0 k1 (fun i i0 i1 => inner i i0 i1) ht
  have c1 : doorForcedCount DoorForcedBig (M + 1) (doorForcedSorts κ) 0 ≤ _ := doorForced_count_le (z := k) fun s t _ ht => (names s t ht).2.1
  have c2 : doorForcedCount DoorForcedTight (M + 1) (doorForcedSorts κ) 0 ≤ _ := doorForced_count_le (z := k) fun s t _ ht => (names s t ht).2.2.1
  have c3 : doorForcedCount DoorForcedTwice (M + 1) (doorForcedSorts κ) 0 ≤ _ := doorForced_count_le (z := k) fun s t _ ht => (names s t ht).2.2.2
  obtain ⟨g', Q', F', R', Y⟩ := doorForced_row E K T first last (by omega) (by omega) P long N9 two hQ grow
  rw [e0, eN] at Y
  exact ⟨g', Q', F', R', Y, fun e => absurd e ne⟩

/-- **A row with the order `DoorForcedOrder` is a part if its parts are**, for growth at least `2 (1 + 10^-10)`. -/
theorem doorForced_layout [DecidableEq V] (X : DoorPairsLayout DoorForcedOrder G lo hi N S p q H o k H') (long : 2 ≤ N) (grow : 2 * fullCutsBand * o ≤ H') (h : ∀ i ≤ N, DoorInnerGood G lo hi (S i) (p i) (q i) (H i)) :
    DoorInnerGood G lo hi (growthNodes N S) (p 0) (p N) H' := by
  rcases X.order with old | ⟨-, N9, k0, k1, count, count'⟩
  · exact doorTurns_layout { X with order := old } long grow h
  · rw [show N - 1 + 1 = N by omega] at N9 count count'
    exact doorForced_layout_counts X N9 k0 k1 (by omega) count' long grow h

end Rows


/-! ## Nested rows, trees and levels, for any order of the cuts

The steps from one row to instances of every depth do not depend on the order. They are proved once, for every order `Ord` with the two properties `DoorForcedSound`. -/

section Orders

/-- **An order of the cuts whose rows are parts**: a row of two or more parts is a part again, and a row of one cut is allowed exactly if the cut is full. -/
structure DoorForcedSound (Ord : ℕ → (ℕ → MissKind) → Prop) : Prop where
  layout : ∀ {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind}, DoorPairsLayout Ord G lo hi N S p q H o k H' → 2 ≤ N → 2 * fullCutsBand * o ≤ H' →
    (∀ i ≤ N, DoorInnerGood G lo hi (S i) (p i) (q i) (H i)) → DoorInnerGood G lo hi (growthNodes N S) (p 0) (p N) H'
  one : ∀ k, Ord 0 k ↔ k 0 = .full

variable {Ord : ℕ → (ℕ → MissKind) → Prop}

section Nests

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {S : Finset V} {p q : V} {H : ℝ}

/-- **A row of one cut** is a part that is one link. -/
theorem doorForced_one {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind} (E : MissFrame G lo N S p q H (fun _ => o) k H') (N1 : N = 1) (high : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → hi s(x, y) ≤ 2 * fullCutsBand * o)
    (k0 : k 0 = .full) (s0 : S 0 = {p 0}) (s1 : S 1 = {p 1}) (grow : 2 * fullCutsBand * o ≤ H') : DoorInnerGood G lo hi (growthNodes N S) (p 0) (p N) H' := by
  subst N1
  have c := E.cut 0 one_pos
  rw [k0] at c
  have ad : G.Adj (p 0) (p 1) := c _ _ (Or.inl rfl) (Or.inl rfl)
  have e : growthNodes 1 S = {p 0, p 1} := by
    ext v
    rw [closed_nodes]
    constructor
    · rintro ⟨i, hi', hv⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi' with rfl | rfl
      · rw [s0] at hv; simp [Finset.mem_singleton.1 hv]
      · rw [s1] at hv; simp [Finset.mem_singleton.1 hv]
    · intro hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact ⟨0, by omega, by rw [s0]; simp⟩
      · exact ⟨1, le_rfl, by rw [s1]; exact hv⟩
  rw [e]
  exact ⟨_, _, _, _, doorInner_link ad (E.pos 0 one_pos) (E.low 0 one_pos _ _ (Or.inl rfl) (Or.inl rfl) ad) (high 0 one_pos _ _ (Or.inl rfl) (Or.inl rfl) ad) grow, fun e => absurd e ad.ne⟩

/-- **A plan for a part**, with the ratio `fullCutsRatio`. -/
theorem doorForced_plan_good (h : DoorInnerGood G lo hi S p q H) : ∃ T, ModesPlan G (GrowthOk G S lo hi) S p q fullCutsRatio T := by
  obtain ⟨g, Q, F, R, P, Q0⟩ := h
  obtain ⟨T, t1, t2⟩ := P.thru S subset_rfl
  refine ⟨T, t1, fun w => (t2 w).1.tour (t2 w).2.1, fun w hw L hL => ((t2 w).2.2 hw).trans ?_⟩
  obtain ⟨c1, c2, c3, c4⟩ := closed_tour (w := w) hL
  have g0 := P.posg
  have cap := P.capF w hw
  rw [← c3]
  unfold fullCutsRatio
  by_cases e : p = q
  · subst e
    have := (P.even w hw _ c1 (c1.port P.memp) c2).1
    rw [Q0 rfl] at this
    linarith
  · have := (P.odd w hw _ c1 (c4 e)).1
    linarith

/-- **Every nested row of any depth is a part.** -/
theorem doorForced_nest_of (Z : DoorForcedSound Ord) (h : DoorShortNest Ord G lo hi S p q H) : DoorInnerGood G lo hi S p q H := by
  induction h with
  | node v hH => exact ⟨_, _, _, _, doorInner_node v hH, fun _ => rfl⟩
  | flip _ ih => exact ih.flip
  | @row N S p q H o k H' X grow h ih =>
    have E := X.frame
    by_cases long : 2 ≤ N
    · exact Z.layout X long grow ih
    · obtain rfl : N = 1 := by have := E.some; omega
      exact doorForced_one E rfl X.high ((Z.one k).1 X.order) (doorInner_nest_node (h 0 (by omega)) E.first) (doorInner_nest_node (h 1 le_rfl) E.last) grow

/-- A plan for a nested row, with the ratio `fullCutsRatio`. -/
theorem doorForced_plan_of (Z : DoorForcedSound Ord) (h : DoorShortNest Ord G lo hi S p q H) : ∃ T, ModesPlan G (GrowthOk G S lo hi) S p q fullCutsRatio T := doorForced_plan_good (doorForced_nest_of Z h)

end Nests

variable {o : ℝ} {X : GrowthBox}

/-- **Every copy of a tree has a plan with the ratio `fullCutsRatio`.** -/
theorem doorForced_tree_plan_of (Z : DoorForcedSound Ord) (h : DoorShortTree Ord o X) {m : ℕ} (e : X.V ≃ Fin m) {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ} (h1 : ∀ a b, G.Adj (e a) (e b) ↔ X.G.Adj a b)
    (h2 : ∀ a b, lo s(e a, e b) = X.lo s(a, b) ∧ hi s(e a, e b) = X.hi s(a, b)) : ∃ T, ModesPlan G (GrowthOk G Finset.univ lo hi) Finset.univ (e (X.port false)) (e (X.port true)) fullCutsRatio T := by
  let fX : Fintype X.V := X.fin
  let dX : DecidableEq X.V := X.dec
  have Y : DoorShortNest Ord G lo hi (Finset.univ.map e.toEmbedding) (e (X.port false)) (e (X.port true)) o :=
    DoorShortNest.copy e.toEmbedding (show DoorShortNest Ord X.G X.lo X.hi Finset.univ (X.port false) (X.port true) o from h.box) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩
  rw [Finset.map_univ_equiv] at Y
  exact doorForced_plan_of Z Y

/-- **From plans for all copies to instances**: a box whose copies have plans with the ratio `fullCutsRatio` is an instance with `ϑ = 2` on which `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`. -/
theorem doorForced_solved_of {X : GrowthBox} (range : ∀ a b, X.G.Adj a b → 0 < X.lo s(a, b) ∧ X.lo s(a, b) ≤ X.hi s(a, b) ∧ X.hi s(a, b) ≤ 2 * X.lo s(a, b)) (ports : X.port false ≠ X.port true) (link : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b))
    (plan : ∀ {m : ℕ} (e : X.V ≃ Fin m) {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ}, (∀ a b, G.Adj (e a) (e b) ↔ X.G.Adj a b) → (∀ a b, lo s(e a, e b) = X.lo s(a, b) ∧ hi s(e a, e b) = X.hi s(a, b)) →
      ∃ T, ModesPlan G (GrowthOk G Finset.univ lo hi) Finset.univ (e (X.port false)) (e (X.port true)) fullCutsRatio T) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  refine ⟨doorPairs_known_of range ports (fun e _ _ _ h1 h2 => ?_) link, fun I hI => ?_⟩
  · obtain ⟨T, hT⟩ := plan e h1 h2
    exact ⟨T, hT.tour⟩
  · refine ((fullCutsRule_of_plan I).2.2 ?_).trans (min_le_right _ _)
    obtain ⟨e, h1, h2, h3, h4⟩ := hI
    obtain ⟨T, hT⟩ := plan e h1 h2
    rw [← h3, ← h4] at hT
    have hR : BranchLink I.known.G Finset.univ = I.known.G.Adj := by
      funext a b; simp [BranchLink]
    have hM : ∀ T, IsTour I.known T ↔ ModesTour I.known.G Finset.univ I.known.s I.known.t T := fun T =>
      ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩, fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
    exact ⟨T, hT.online, fun w => (hM _).2 (hT.tour w), fun w hw P hP => hT.cost w (fun a b hab => hw _ hab.1) P ((hM P).1 hP)⟩

/-- **Trees of rows of any depth** are instances with `ϑ = 2` on which `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`. -/
theorem doorForced_tree_of (Z : DoorForcedSound Ord) (h : DoorShortTree Ord o X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have link : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b) := by
    induction h with
    | flip _ ih => exact ih
    | row => exact rowLengths_link _ _ _
  exact doorForced_solved_of h.pairs.good.2.1 h.pairs.good.2.2 link fun e _ _ _ h1 h2 => doorForced_tree_plan_of Z h e h1 h2

/-- The boxes of level `n` are trees. -/
theorem doorForced_levels_tree_of (Z : DoorForcedSound Ord) {o : ℕ → ℝ} {n : ℕ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (h : DoorPairsLevels Ord o n X) : DoorShortTree Ord (o n) X := by
  have b : (2 : ℝ) ≤ 2 * fullCutsBand := by unfold fullCutsBand; norm_num
  have pos : ∀ n, 0 < o n := fun n => by
    induction n with
    | zero => linarith
    | succ n ih => exact (mul_pos (by linarith) ih).trans_le (h1 n)
  induction h with
  | zero => exact .row one_pos (fun j => j.elim0) (fun _ => rowLengths_one) ⟨fun _ _ => Or.inl rfl, (Z.one _).2 rfl⟩ (by rw [mul_one]; exact h0)
  | flip _ ih => exact .flip ih
  | @succ n _ _ _ _ _ hc _ hκ ih => exact .row (pos n) ih hc hκ (h1 n)

/-- Levels of every depth are solved with the same constant. -/
theorem doorForced_levels_of (Z : DoorForcedSound Ord) {o : ℕ → ℝ} {n : ℕ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (h : DoorPairsLevels Ord o n X) : FullCutsSolved n X := by
  obtain ⟨⟨K, h2, h3⟩, h4⟩ := doorForced_tree_of Z (doorForced_levels_tree_of Z h0 h1 h)
  refine ⟨⟨K, h2, h3, ?_⟩, h4⟩
  obtain ⟨e, -⟩ := h2
  have := doorPairs_card h
  rwa [Nat.card_congr e, Nat.card_fin] at this

/-- Boxes of all levels, all solved with the same constant. -/
theorem doorForced_exists_of (Z : DoorForcedSound Ord) {o : ℕ → ℝ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (ℓ : ℕ → ℕ) (κ : ℕ → ℕ → MissKind) (hℓ : ∀ n, 1 ≤ ℓ n ∧ DoorPairsPattern Ord (ℓ n) (κ n)) :
    ∃ Y : ℕ → GrowthBox, Y 0 = oneSidedBase ∧ (∀ n, Y (n + 1) = missBox (fun _ : Fin (ℓ n) => Y n) (o n) (fun _ => 1) (κ n)) ∧ ∀ n, DoorPairsLevels Ord o n (Y n) ∧ FullCutsSolved n (Y n) := by
  let Y : ℕ → GrowthBox := fun n => Nat.rec oneSidedBase (fun n B => missBox (fun _ : Fin (ℓ n) => B) (o n) (fun _ => 1) (κ n)) n
  have lev : ∀ n, DoorPairsLevels Ord o n (Y n) := fun n => by
    induction n with
    | zero => exact .zero
    | succ n ih => exact .succ (hℓ n).1 (X := fun _ => Y n) (fun _ => ih) (c := fun _ => 1) (fun _ => rowLengths_one) (hℓ n).2
  exact ⟨Y, rfl, fun _ => rfl, fun n => ⟨lev n, doorForced_levels_of Z h0 h1 (lev n)⟩⟩

/-- No family of these instances forces more than `2 - 1/(1.5 · 10^11)`. -/
theorem doorForced_no_family_of (Z : DoorForcedSound Ord) {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (∃ (X : GrowthBox) (o : ℝ), DoorShortTree Ord o X ∧ FirstCopy X I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, ⟨X, o, h1, h2⟩, h3⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  exact h3.trans ((doorForced_tree_of Z h1).2 I h2)

end Orders

/-! ## The order of this file -/

section Boxes

/-- **`DoorForcedOrder` is such an order.** -/
theorem doorForced_sound : DoorForcedSound DoorForcedOrder :=
  ⟨fun X long grow ih => doorForced_layout X long grow ih, fun k => ⟨fun h => by
    rcases h with (((⟨-, a⟩ | ⟨a, -⟩) | ⟨a, -⟩) | ⟨a, -⟩) | ⟨a, -⟩
    · exact a
    all_goals omega, fun h => Or.inl (Or.inl (Or.inl (Or.inl ⟨rfl, h⟩)))⟩⟩

/-- **Every nested row of any depth is a part**: the rows have the order `DoorForcedOrder`, and the growth is at least `2 (1 + 10^-10)`. -/
theorem doorForced_nest {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {S : Finset V} {p q : V} {H : ℝ} (h : DoorShortNest DoorForcedOrder G lo hi S p q H) : DoorInnerGood G lo hi S p q H := doorForced_nest_of doorForced_sound h

/-- **Trees of rows of any depth, with the order `DoorForcedOrder` in every row**; the growth is at least `2 (1 + 10^-10)`.
The box is an instance of the model with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights. -/
theorem doorForced_tree {o : ℝ} {X : GrowthBox} (h : DoorShortTree DoorForcedOrder o X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := doorForced_tree_of doorForced_sound h

/-- **Levels of every depth.**  Each box of level `n` is an instance with `ϑ = 2` and at least `n + 2` nodes, on which `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`; the constant does not depend on `n`. -/
theorem doorForced_levels {X : GrowthBox} {o : ℕ → ℝ} {n : ℕ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (h : DoorPairsLevels DoorForcedOrder o n X) : FullCutsSolved n X := doorForced_levels_of doorForced_sound h0 h1 h

/-- **Boxes of all levels**: `Y (n + 1)` is a row of `ℓ n` copies of `Y n` with any allowed cuts `κ n`.  All of them are solved with the same constant. -/
theorem doorForced_exists {o : ℕ → ℝ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (ℓ : ℕ → ℕ) (κ : ℕ → ℕ → MissKind) (hℓ : ∀ n, 1 ≤ ℓ n ∧ DoorPairsPattern DoorForcedOrder (ℓ n) (κ n)) :
    ∃ Y : ℕ → GrowthBox, Y 0 = oneSidedBase ∧ (∀ n, Y (n + 1) = missBox (fun _ : Fin (ℓ n) => Y n) (o n) (fun _ => 1) (κ n)) ∧ ∀ n, DoorPairsLevels DoorForcedOrder o n (Y n) ∧ FullCutsSolved n (Y n) := doorForced_exists_of doorForced_sound h0 h1 ℓ κ hℓ

/-- **No family of these instances proves row E2 at `ϑ = 2`.** -/
theorem doorForced_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (∃ (X : GrowthBox) (o : ℝ), DoorShortTree DoorForcedOrder o X ∧ FirstCopy X I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := doorForced_no_family_of doorForced_sound h

end Boxes

/-! ## Which rows are allowed -/

section Patterns

variable {z : ℕ → MissKind} {M j : ℕ}

/-- `1` for a cut `into`. -/
def doorForcedInto : MissKind → ℕ
  | .into => 1
  | _ => 0

/-- `1` for a cut `out`. -/
def doorForcedOut : MissKind → ℕ
  | .out => 1
  | _ => 0

theorem doorForced_way_zero {m : MissKind} : (m ≠ .into → doorForcedInto m = 0) ∧ (m ≠ .out → doorForcedOut m = 0) := by
  cases m <;> simp [doorForcedInto, doorForcedOut]

/-- **Which inner cuts are allowed**: `z i` for `0 < i < M`, of all six kinds, with the two conditions of `DoorForcedOrder`. -/
theorem doorForced_pattern (M1 : 1 ≤ M) (hM : M + 1 ≤ 5 * 10 ^ 8)
    (count : doorForcedCount DoorForcedBig (M + 1) (doorCutsBetween z M) 0 + doorForcedCount DoorForcedTwice (M + 1) (doorCutsBetween z M) 0 ≤ 2 * ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (z i) + 2)
    (count' : doorForcedCount DoorForcedTight (M + 1) (doorCutsBetween z M) 0 ≤ ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (z i) + 1) : DoorPairsPattern DoorForcedOrder M (doorCutsBetween z M) := by
  obtain ⟨k0, k1, k2⟩ := doorCuts_between (z := z) M1
  have e : ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (doorCutsBetween z M i) = ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (z i) := Finset.sum_congr rfl fun i hi' => by
    have := Finset.mem_Ico.1 hi'
    rw [k2 i (by omega) (by omega)]
  refine ⟨fun i hi' => ?_, Or.inr ⟨M1, hM, k0, k1, by rw [e]; exact count, by rw [e]; exact count'⟩⟩
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · exact Or.inr (Or.inl ⟨k0, by omega⟩)
  · rcases hi'.eq_or_lt with rfl | t
    exacts [Or.inr (Or.inr (Or.inl ⟨k1, i0⟩)), Or.inr (Or.inr (Or.inr ⟨i0, t⟩))]

/-- **How many runs a row can have**, `s` its inner single links, `a` its cuts `into` and `b` its cuts `out`: at most `s + a + b + 1` in all, and at most `s + a + 1` and at most `s + b + 1` that can force a missing link. -/
theorem doorForced_bounds (M1 : 1 ≤ M) :
    doorForcedCount DoorForcedBig (M + 1) (doorCutsBetween z M) 0 ≤ ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (z i) + ∑ i ∈ Finset.Ico 1 M, doorForcedInto (z i) + ∑ i ∈ Finset.Ico 1 M, doorForcedOut (z i) + 1 ∧
    doorForcedCount DoorForcedTight (M + 1) (doorCutsBetween z M) 0 ≤ ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (z i) + ∑ i ∈ Finset.Ico 1 M, doorForcedInto (z i) + 1 ∧
    doorForcedCount DoorForcedTight (M + 1) (doorCutsBetween z M) 0 ≤ ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (z i) + ∑ i ∈ Finset.Ico 1 M, doorForcedOut (z i) + 1 ∧
    doorForcedCount DoorForcedTwice (M + 1) (doorCutsBetween z M) 0 ≤ doorForcedCount DoorForcedTight (M + 1) (doorCutsBetween z M) 0 := by
  obtain ⟨k0, k1, k2⟩ := doorCuts_between (z := z) M1
  generalize doorCutsBetween z M = k at k0 k1 k2 ⊢
  have e : ∀ ψ : MissKind → ℕ, ∑ i ∈ Finset.Ico 1 M, ψ (k i) = ∑ i ∈ Finset.Ico 1 M, ψ (z i) := fun ψ => Finset.sum_congr rfl fun i hi' => by
    have := Finset.mem_Ico.1 hi'
    rw [k2 i (by omega) (by omega)]
  have fore : ∀ ψ : MissKind → ℕ, ψ .into = 1 → ∑ i ∈ Finset.range (M + 1 - 1), ψ (k i) = ∑ i ∈ Finset.Ico 1 M, ψ (z i) + 1 := fun ψ h => by
    rw [← e, Nat.add_sub_cancel, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), k0, h, add_comm]
  have aft : ∀ ψ : MissKind → ℕ, ψ .out = 1 → ∑ i ∈ Finset.Ico 1 (M + 1), ψ (k i) = ∑ i ∈ Finset.Ico 1 M, ψ (z i) + 1 := fun ψ h => by
    rw [← e, Finset.sum_Ico_succ_top M1, k1, h]
  refine ⟨?_, ?_, ?_, by
    classical
    unfold doorForcedCount
    exact Finset.card_le_card fun u hu => by
      simp only [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.1, hu.2.2.1⟩⟩
  · have := doorForced_count_first (N := M + 1) (z := k) (Φ := DoorForcedBig) (fun _ _ h => h.1) (fun i => doorTurnsOne (k i) + doorForcedInto (k i) + doorForcedOut (k i)) fun s t _ h => by
      rcases h.1.fore with h | h | h <;> rw [h] <;> decide
    rw [fore (fun m => doorTurnsOne m + doorForcedInto m + doorForcedOut m) (by decide), Finset.sum_add_distrib, Finset.sum_add_distrib] at this
    exact this
  · have := doorForced_count_first (N := M + 1) (z := k) (Φ := DoorForcedTight) (fun _ _ h => h.1) (fun i => doorTurnsOne (k i) + doorForcedInto (k i)) fun s t _ h => by
      rcases h.2.1 with h | h <;> rw [h] <;> decide
    rw [fore (fun m => doorTurnsOne m + doorForcedInto m) (by decide), Finset.sum_add_distrib] at this
    exact this
  · have := doorForced_count_last (N := M + 1) (z := k) (Φ := DoorForcedTight) (fun _ _ h => h.1) (fun i => doorTurnsOne (k i) + doorForcedOut (k i)) fun s t _ h => by
      rcases h.2.2.1 with h | h <;> rw [h] <;> decide
    rw [aft (fun m => doorTurnsOne m + doorForcedOut m) (by decide), Finset.sum_add_distrib] at this
    exact this

/-- **Turns in one direction only**: `r` cuts `into` and none `out`, or `r` cuts `out` and none `into`, at any places.
All other inner cuts are of any kind and in any order.  `r` and the number of runs that can force a missing link and have two or more cuts with three links are together at most `s + 1`, `s` the number of inner single links. -/
theorem doorForced_pattern_way (M1 : 1 ≤ M) (hM : M + 1 ≤ 5 * 10 ^ 8) (way : (∀ i, 0 < i → i < M → z i ≠ .out) ∨ ∀ i, 0 < i → i < M → z i ≠ .into)
    (count : ∑ i ∈ Finset.Ico 1 M, doorTurnsTurn (z i) + doorForcedCount DoorForcedTwice (M + 1) (doorCutsBetween z M) 0 ≤ ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (z i) + 1) : DoorPairsPattern DoorForcedOrder M (doorCutsBetween z M) := by
  obtain ⟨b1, b2, b3, -⟩ := doorForced_bounds (z := z) M1
  have t : ∑ i ∈ Finset.Ico 1 M, doorTurnsTurn (z i) = ∑ i ∈ Finset.Ico 1 M, doorForcedInto (z i) + ∑ i ∈ Finset.Ico 1 M, doorForcedOut (z i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by cases z i <;> rfl
  refine doorForced_pattern M1 hM (by omega) ?_
  rcases way with w | w
  · have : ∑ i ∈ Finset.Ico 1 M, doorForcedOut (z i) = 0 := Finset.sum_eq_zero fun i hi' => by
      have := Finset.mem_Ico.1 hi'
      exact doorForced_way_zero.2 (w i (by omega) (by omega))
    omega
  · have : ∑ i ∈ Finset.Ico 1 M, doorForcedInto (z i) = 0 := Finset.sum_eq_zero fun i hi' => by
      have := Finset.mem_Ico.1 hi'
      exact doorForced_way_zero.1 (w i (by omega) (by omega))
    omega

/-- **Exactly one turn**, at any place `j`; the other inner cuts are pairs, single links, full cuts and cuts with three links in any number and any order.
One of two conditions: at most `s` runs can force a missing link and have two or more cuts with three links, or at most `s + 1` runs have a full cut or a cut with three links; `s` is the number of inner single links. -/
theorem doorForced_pattern_single (hM : M + 1 ≤ 5 * 10 ^ 8) (j0 : 0 < j) (j1 : j < M) (hj : z j = .into ∨ z j = .out) (hz : ∀ i, 0 < i → i < M → i ≠ j → z i ≠ .into ∧ z i ≠ .out)
    (count : doorForcedCount DoorForcedTwice (M + 1) (doorCutsBetween z M) 0 ≤ ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (z i) ∨ doorForcedCount DoorForcedBig (M + 1) (doorCutsBetween z M) 0 ≤ ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (z i) + 1) :
    DoorPairsPattern DoorForcedOrder M (doorCutsBetween z M) := by
  have M1 : 1 ≤ M := by omega
  obtain ⟨-, b2, b3, b4⟩ := doorForced_bounds (z := z) M1
  have way : (∀ i, 0 < i → i < M → z i ≠ .out) ∨ ∀ i, 0 < i → i < M → z i ≠ .into := by
    refine hj.imp (fun h i i0 i1 => ?_) fun h i i0 i1 => ?_ <;> by_cases ij : i = j
    · rw [ij, h]; exact nofun
    · exact (hz i i0 i1 ij).2
    · rw [ij, h]; exact nofun
    · exact (hz i i0 i1 ij).1
  rcases count with c | c
  · have t : ∑ i ∈ Finset.Ico 1 M, doorTurnsTurn (z i) ≤ ∑ i ∈ Finset.Ico 1 M, if i = j then 1 else 0 := Finset.sum_le_sum fun i hi' => by
      have := Finset.mem_Ico.1 hi'
      split_ifs with ij
      · unfold doorTurnsTurn; split <;> omega
      · obtain ⟨h1, h2⟩ := hz i (by omega) (by omega) ij
        cases h : z i <;> simp_all [doorTurnsTurn]
    rw [Finset.sum_ite_eq'] at t
    refine doorForced_pattern_way M1 hM way ?_
    split_ifs at t <;> omega
  · have d : doorForcedCount DoorForcedTight (M + 1) (doorCutsBetween z M) 0 ≤ ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (z i) + 1 := by
      rcases way with w | w
      · rwa [show ∑ i ∈ Finset.Ico 1 M, doorForcedOut (z i) = 0 from Finset.sum_eq_zero fun i hi' => doorForced_way_zero.2 (w i (by have := Finset.mem_Ico.1 hi'; omega) (Finset.mem_Ico.1 hi').2)] at b3
      · rwa [show ∑ i ∈ Finset.Ico 1 M, doorForcedInto (z i) = 0 from Finset.sum_eq_zero fun i hi' => doorForced_way_zero.1 (w i (by have := Finset.mem_Ico.1 hi'; omega) (Finset.mem_Ico.1 hi').2)] at b2
    exact doorForced_pattern M1 hM (by omega) d

/-- **Exactly one turn, and between any two cuts with three links a cut that is no pair.**  Nothing else is asked of the order of the inner cuts. -/
theorem doorForced_pattern_lone (hM : M + 1 ≤ 5 * 10 ^ 8) (j0 : 0 < j) (j1 : j < M) (hj : z j = .into ∨ z j = .out) (hz : ∀ i, 0 < i → i < M → i ≠ j → z i ≠ .into ∧ z i ≠ .out)
    (lone : ∀ a b, 0 < a → a < b → b < M → z a = .three → z b = .three → ∃ i, a < i ∧ i < b ∧ z i ≠ .pair ∧ z i ≠ .three) : DoorPairsPattern DoorForcedOrder M (doorCutsBetween z M) := by
  refine doorForced_pattern_single hM j0 j1 hj hz (Or.inl ?_)
  have k2 := (doorCuts_between (z := z) (M := M) (by omega)).2.2
  have none : doorForcedCount DoorForcedTwice (M + 1) (doorCutsBetween z M) 0 ≤ ∑ i ∈ Finset.range (M + 1 - 1), 0 := doorForced_count_first (fun _ _ h => h.1.1) (fun _ => 0) fun s t tN ⟨h, a, b, a1, ab, b1, ha, hb⟩ => by
    rw [k2 a (by omega) (by omega)] at ha
    rw [k2 b (by omega) (by omega)] at hb
    obtain ⟨i, i1, i2, i3, i4⟩ := lone a b (by omega) ab (by omega) ha hb
    have := h.2.2.2.1 i (by omega) (by omega)
    rw [k2 i (by omega) (by omega)] at this
    rcases this with h | h
    exacts [absurd h i3, absurd h i4]
  rw [Finset.sum_const_zero] at none
  omega

/-- **Any number of turns, counted by runs.**  If no run can force a missing link (`DoorTurnsFree`), at most `2 s + 2` runs may have full cuts and cuts with three links, any number of them in each run.  `EstimatesDoorTurns` counts the cuts instead. -/
theorem doorForced_pattern_runs (M1 : 1 ≤ M) (hM : M + 1 ≤ 5 * 10 ^ 8) (free : DoorTurnsFree M (doorCutsBetween z M)) (count : doorForcedCount DoorForcedBig (M + 1) (doorCutsBetween z M) 0 ≤ 2 * ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (z i) + 2) :
    DoorPairsPattern DoorForcedOrder M (doorCutsBetween z M) := by
  have b4 := (doorForced_bounds (z := z) M1).2.2.2
  have none : doorForcedCount DoorForcedTight (M + 1) (doorCutsBetween z M) 0 ≤ ∑ i ∈ Finset.range (M + 1 - 1), 0 := doorForced_count_first (fun _ _ h => h.1) (fun _ => 0) fun s t tN ⟨h, fo, af, slim, a, a1, a2, ha⟩ => by
    have := free s t h.lt (by omega) fo af slim a a1 a2
    rw [ha] at this
    exact absurd this nofun
  rw [Finset.sum_const_zero] at none
  exact doorForced_pattern M1 hM (by omega) (by omega)

/-- **These rows are new**: a row with a turn and a run that can force a missing link has no order of `EstimatesDoorTurns`; and it has at least four cuts. -/
theorem doorForced_new (j0 : 0 < j) (j1 : j < M) (hj : z j = .into ∨ z j = .out) (free : ¬ DoorTurnsFree M (doorCutsBetween z M)) : ¬ DoorPairsPattern DoorTurnsOrder M (doorCutsBetween z M) ∧ 3 ≤ M := by
  refine ⟨fun bad => ?_, ?_⟩
  · rcases bad.order with h | ⟨-, -, -, -, h, -⟩
    · exact doorTurns_new j0 j1 hj ⟨bad.1, h⟩
    · exact free h
  · by_contra lt
    refine free (doorTurns_free (by omega) fun i i0 i1 e => ?_)
    obtain rfl : i = j := by omega
    rw [e] at hj; simp at hj

/-- The inner cuts of the shortest new row: a cut `into`, then a cut with three links. -/
def doorForcedShort : ℕ → MissKind
  | 1 => .into
  | _ => .three

/-- **The shortest new row** `single, into, three links, single` is allowed here, and by no order of `EstimatesDoorTurns`. -/
theorem doorForced_short : DoorPairsPattern DoorForcedOrder 3 (doorCutsBetween doorForcedShort 3) ∧ ¬ DoorPairsPattern DoorTurnsOrder 3 (doorCutsBetween doorForcedShort 3) := by
  obtain ⟨k0, k1, k2⟩ := doorCuts_between (z := doorForcedShort) (M := 3) (by norm_num)
  refine ⟨doorForced_pattern_lone (j := 1) (by norm_num) one_pos (by norm_num) (Or.inl rfl) (fun i i0 i1 h => ?_) fun a b a0 ab b1 ha _ => ?_, (doorForced_new (j := 1) one_pos (by norm_num) (Or.inl rfl) fun free => ?_).1⟩
  · obtain rfl : i = 2 := by omega
    exact ⟨nofun, nofun⟩
  · obtain rfl : a = 1 := by omega
    exact absurd ha nofun
  · have c1 := k2 1 (by norm_num) (by norm_num)
    have c2 := k2 2 (by norm_num) (by norm_num)
    have slim : ∀ i, 1 < i → i < 3 → doorCutsBetween doorForcedShort 3 i = .pair ∨ doorCutsBetween doorForcedShort 3 i = .three := fun i i0 i1 => by
      obtain rfl : i = 2 := by omega
      exact Or.inr c2
    have := free 1 3 (by norm_num) le_rfl (Or.inr c1) (Or.inr k1) slim 2 (by norm_num) (by norm_num)
    rw [c2] at this
    exact absurd this nofun

/-- **The new rows occur at every depth**: rows of rows `single, into, three links, single`, nested `n` deep, are solved for every `n` with the same constant. -/
theorem doorForced_short_levels {o : ℕ → ℝ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) :
    ∃ Y : ℕ → GrowthBox, Y 0 = oneSidedBase ∧ (∀ n, Y (n + 1) = missBox (fun _ : Fin 3 => Y n) (o n) (fun _ => 1) (doorCutsBetween doorForcedShort 3)) ∧ ∀ n, FullCutsSolved n (Y n) := by
  obtain ⟨Y, a, b, c⟩ := doorForced_exists h0 h1 (fun _ => 3) (fun _ => doorCutsBetween doorForcedShort 3) fun _ => ⟨by norm_num, doorForced_short.1⟩
  exact ⟨Y, a, b, fun n => (c n).2⟩

/-- The inner cuts of the first row with one turn that is **not** covered here: a full cut, a cut `into`, and two cuts with three links. -/
def doorForcedOpen : ℕ → MissKind
  | 1 => .full
  | 2 => .into
  | _ => .three

/-- **What the order leaves out**: the row `single, full, into, three links, three links, single` is not allowed.  This says nothing about its ratio; `EstimatesDoorPacked` proves that the row is a part again. -/
theorem doorForced_open_row : ¬ DoorPairsPattern DoorForcedOrder 5 (doorCutsBetween doorForcedOpen 5) := fun bad => by
  obtain ⟨k0, k1, k2⟩ := doorCuts_between (z := doorForcedOpen) (M := 5) (by norm_num)
  have c1 := k2 1 (by norm_num) (by norm_num)
  have c2 := k2 2 (by norm_num) (by norm_num)
  have c3 := k2 3 (by norm_num) (by norm_num)
  have c4 := k2 4 (by norm_num) (by norm_num)
  simp only [doorForcedOpen] at c1 c2 c3 c4
  have slim : ∀ i, 2 < i → i < 5 → doorCutsBetween doorForcedOpen 5 i = .three := fun i i0 i1 => by
    obtain rfl | rfl : i = 3 ∨ i = 4 := by omega
    exacts [c3, c4]
  have R1 : DoorForcedRun (doorCutsBetween doorForcedOpen 5) 0 2 := ⟨by norm_num, Or.inr (Or.inl k0), Or.inr (Or.inl c2), fun i i0 i1 => by
    obtain rfl : i = 1 := by omega
    rw [c1]; simp [DoorForcedFix]⟩
  have R2 : DoorForcedRun (doorCutsBetween doorForcedOpen 5) 2 5 := ⟨by norm_num, Or.inr (Or.inl c2), Or.inr (Or.inr k1), fun i i0 i1 => by
    rw [slim i i0 i1]; simp [DoorForcedFix]⟩
  have T : DoorForcedTwice (doorCutsBetween doorForcedOpen 5) 2 5 := ⟨⟨R2, Or.inr c2, Or.inr k1, fun i i0 i1 => Or.inr (slim i i0 i1), 3, by norm_num, by norm_num, c3⟩, 3, 4, by norm_num, by norm_num, by norm_num, c3, c4⟩
  rcases bad.order with h | ⟨-, -, -, -, h, -⟩
  · refine (doorForced_new (z := doorForcedOpen) (j := 2) (by norm_num) (by norm_num) (Or.inl rfl) fun free => ?_).1 ⟨bad.1, h⟩
    have := free 2 5 (by norm_num) le_rfl (Or.inr c2) (Or.inr k1) (fun i i0 i1 => Or.inr (slim i i0 i1)) 3 (by norm_num) (by norm_num)
    rw [c3] at this
    exact absurd this nofun
  · have b1 := doorForced_count_add (Φ := DoorForcedBig) (N := 6) (i := 3) (s := 2) (t := 5) ⟨R2, 3, by norm_num, by norm_num, Or.inr c3⟩ (by norm_num) (by norm_num) (by norm_num)
    have b2 := doorForced_count_add (Φ := DoorForcedBig) (N := 6) (i := 2) (s := 0) (t := 2) ⟨R1, 1, by norm_num, by norm_num, Or.inl c1⟩ (by norm_num) (by norm_num) (by norm_num)
    have b3 := doorForced_count_add (Φ := DoorForcedTwice) (N := 6) (i := 3) (s := 2) (t := 5) T (by norm_num) (by norm_num) (by norm_num)
    have b4 : doorForcedCount DoorForcedTwice 6 (doorCutsBetween doorForcedOpen 5) 2 ≤ doorForcedCount DoorForcedTwice 6 (doorCutsBetween doorForcedOpen 5) 0 := doorForced_count_mono (Nat.zero_le _)
    rw [show Finset.Ico 1 5 = {1, 2, 3, 4} by decide] at h
    simp [c1, c2, c3, c4, doorTurnsOne] at h
    omega

end Patterns

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorForced
