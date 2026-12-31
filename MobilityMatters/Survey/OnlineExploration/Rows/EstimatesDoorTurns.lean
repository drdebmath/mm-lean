module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorThrees

@[expose] public section

/-!
# Online exploration, variant `estimates`: nested rows with cuts into and out of a port between the ends, any depth, growth at least `2 (1 + 10^-10)`, at `ϑ = 2`

Hub task #7886 (continues #7714, `EstimatesDoorThrees`, on rows with cuts `into` or `out` between the ends), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.
**The question of the task is answered on the positive side, under two conditions**: rows with cuts `into` and `out` between the ends are parts again at every depth, with one absolute constant, if (a) and (b) below hold.  So they do not force a ratio near `2`.  Without (a) or (b) the question stays open.

`o` is the lower end of the cuts of a row.  A **turn** is a cut `into` (both links go to one port `v` of the part behind it) or a cut `out` (both links leave one port `u` of the part before it).  A *pair* has two links that join the ports of two neighbouring parts one to one, a *full cut* all four, a *cut with three links* all but one.

## Results

1. **A row is a part again** (`doorTurns_row`, `doorTurns_layout`), with the invariant `DoorInnerCosts` of `EstimatesDoorInner`.  The row has a single link at both ends and at most `5 · 10^8` cuts.  Between the ends stand single links, pairs, full cuts, cuts with three links and turns, in any order with these two conditions (`DoorTurnsOrder`):
   - (a) there is at most one turn more than inner single links, **or** there are at most `2 s + 2` full cuts and cuts with three links, `s` the number of inner single links;
   - (b) a run of pairs and cuts with three links that begins behind a single link or a cut `into`, and ends before a single link or a cut `out`, has pairs only (`DoorTurnsFree`).
2. **Exactly one turn between the ends, at any place**, among pairs, single links and full cuts in any number and any order: always allowed (`doorTurns_pattern_single`).
3. **Any number of turns** among pairs and single links in any order: always allowed (`doorTurns_pattern_many`).
4. **So for nested rows of any depth** (`doorTurns_nest`, `doorTurns_plan`), for growth at least `2 (1 + 10^-10)` from level to level.  The orders of `EstimatesDoorThrees` may be used in the same tree.
5. **Instances** (`doorTurns_tree`, `doorTurns_levels`): each such tree is an instance with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights.  The constant depends neither on the depth nor on the number of turns.
6. **They exist at every depth** (`doorTurns_exists`), and no row with a turn between the ends is in `DoorThreesOrder` (`doorTurns_new`).
7. **No family of these instances proves row E2 at `ϑ = 2`** (`doorTurns_no_family`).

## Why it works

*A turn alone costs nothing.*  Let `y`, `z` be its two links, seen while the robot is in the part with the free ports.  A walk takes the link at the port where it leaves this part, at most `max y z ≤ 2 (1 + 10^-10) o`, and offline pays at least `o`, counted twice.  A round trip pays at most `min (2 max y z) (2 min y z + o)`, or both links once (`doorTurnsPay`), and may come back to either port (`doorTurns_round_into`, `doorTurns_round_out`).  With the price `o` for each cut put on `Q`, a walk of the robot against a closed tour, and a round trip against a closed tour, have `o` to spare (`doorTurns_turn_odd`, `doorTurns_turn_even`); a walk or a round trip against a walk has nothing to spare.  A single link has `o`, `o`, `2 o`, `2 o` to spare in the order walk/walk, round/walk, walk/closed, round/closed.

*But it cuts a run in two.*  In each run one full cut or cut with three links may have its port behind it given (it is counted by `E` in `DoorTurnsWalkCut`, `DoorTurnsRoundCut`).  This costs `o`, except for a walk against a walk.  With `s'` single links (with the ends) and `t` turns there are at most `s' + t - 1` such cuts (`doorTurns_walk`, `doorTurns_round`).  For walks this is always paid.  For round trips against an offline walk only the single links pay, so at most `2 s' - 2` such cuts are allowed; this is condition (a).

*Missing links.*  If a run has given ports at both ends, a cut with three links and no full cut, the modes of its parts can force the missing link (`EstimatesDoorThrees`).  Condition (b) leaves these runs out, so the proof needs no detour.

No computation, search or simulation was used, neither in the proofs nor to find them.

## Status

| Source | Lean | Status |
|---|---|---|
| (none) kinds of cuts with turns, their links and counts | `DoorTurnsKind`, `DoorTurnsKind.mask`, `DoorTurnsKind.rev`, `DoorTurnsKind.wide`, `DoorTurnsKind.pick`, `DoorTurnsKind.ones`, `DoorTurnsKind.turns`, `DoorTurnsKind.bigs`, `DoorTurnsKind.Fore`, `DoorTurnsKind.Aft`, `DoorTurnsKind.Slim`, `DoorTurnsKind.leg` | definitions |
| (none) a cut read from the other end | `doorTurns_mask_rev`, `doorTurns_rev_rev`, `doorTurns_rev_counts`, `doorTurns_rev_sorts`, `doorTurns_leg_rev`, `doorTurns_num_rev` | PROVED (hypotheses: none; for `doorTurns_leg_rev` the cut is a turn; for the last one `DoorTurnsNum`) |
| (none) weights and prices at a cut | `DoorTurnsNum`, `doorTurnsPay`, `DoorTurnsWalkCut`, `DoorTurnsRoundCut` | definitions |
| (none) numbers at a turn | `doorTurns_leg_num`, `doorTurns_pay_le`, `doorTurns_pay_min` | PROVED (hypotheses: for the first a turn and `DoorTurnsNum`; for the second `o > 0` and both links in `[o, 2 (1 + 10^-10) o]`; for the third `o > 0`) |
| (none) prices read from the other end | `DoorTurnsWalkCut.rev`, `DoorTurnsRoundCut.rev` | PROVED (hypothesis: the prices are allowed at the reversed cut) |
| (none) **a turn, robot against offline** | `doorTurns_turn_odd`, `doorTurns_turn_even` | PROVED (hypotheses: `o > 0`, both links in `[o, 2 (1 + 10^-10) o]`, an odd, resp. even, number of passages) |
| (none) counts, sides, the condition on runs, the row from the other end | `doorTurnsSum`, `DoorTurnsSides`, `DoorTurnsClear`, `doorTurnsBack` | definitions |
| (none) their rules | `doorTurns_sum_step`, `doorTurns_sum_rev`, `DoorTurnsSides.rev`, `DoorTurnsClear.rev` | PROVED (hypotheses: `i < N`; the count is the same for the reversed cut; `DoorTurnsSides`; `DoorTurnsClear`) |
| (none) the best sides | `doorTurns_best` | PROVED (hypothesis: the value looks at the parts `0, …, N` only) |
| (none) the links of a row | `DoorTurnsLinks` | definition |
| (none) its rules | `DoorTurnsLinks.pick`, `DoorTurnsLinks.rev`, `doorTurns_known` | PROVED (hypotheses: `DoorTurnsLinks`; for the last also `i < N`, all parts satisfy `DoorInnerCosts`, the row lies in `B`, the weights are in their intervals) |
| (none) a round trip over a turn | `doorTurns_round_into`, `doorTurns_round_out` | PROVED (hypotheses: `DoorTurnsLinks`, all parts satisfy `DoorInnerCosts`, the row lies in `B`, `o > 0`, `i < N`, cut `i` is `into v`, resp. `out u`, and a round trip for the rest of the row, from `v`, resp. from both ports) |
| (none) **the walk through a whole row** | `doorTurns_walk` | PROVED (hypotheses: `DoorTurnsLinks`, all parts satisfy `DoorInnerCosts`, the row lies in `B`, `o > 0`, `DoorTurnsClear`, the first and the last cut are single links, `0 < N`, the last part has one port, `DoorTurnsSides` for a walk) |
| (none) **the round trip through a whole row** | `doorTurns_round` | PROVED (hypotheses: as for the walk, but without `DoorTurnsClear` and without the condition on the last cut, and with `DoorTurnsSides` for closed tours) |
| (none) plans from both ends | `doorTurns_plans` | PROVED (hypotheses: `DoorTurnsLinks`, `DoorTurnsClear`, the first and the last cut are single links, all parts satisfy `DoorInnerCosts`, `o > 0`, `0 < N`, the first and the last part have one port, `DoorTurnsSides` for walks and for closed tours) |
| (none) no other links | `DoorTurnsThin` | definition |
| (none) offline's passages of a turn | `doorTurns_wide_open`, `doorTurns_turn_two`, `doorTurns_used`, `doorTurns_sides` | PROVED (hypotheses: the cut is a turn for the first three; for the second the passages follow the links; for the last two `ClosedRun`, `DoorTurnsThin`, and `i < N`, resp. `DoorCutsSides` and the odd ports of the open cuts) |
| (none) **one cut, robot against offline** | `doorTurns_one_odd`, `doorTurns_one_even` | PROVED (hypotheses: `ClosedRun`, `DoorTurnsThin`, `o > 0`, `i < N`, `DoorTurnsNum`, `DoorTurnsWalkCut`, `DoorTurnsRoundCut`, the parity of the tour) |
| (none) **a row of parts is a part** | `doorTurns_row` | PROVED (hypotheses: `MissFrame`, `DoorTurnsLinks`, `DoorTurnsThin`, `DoorTurnsClear`, the first and the last cut are single links, fewer turns than single links or at most `2 s' - 2` full cuts and cuts with three links (`s'` counts all single links), all parts satisfy `DoorInnerCosts`, `2 ≤ N ≤ 5 · 10^8`, inner parts have two ports, `Q = 0` at both ends, next cut at least `2 (1 + 10^-10) o`) |
| (none) orders of the cuts | `doorTurnsOne`, `doorTurnsTurn`, `doorTurnsBig`, `DoorTurnsKind.sort`, `DoorTurnsFree`, `DoorTurnsOrder` | definitions |
| (none) names of kinds, names of ports | `doorTurns_sort`, `doorTurns_named` | PROVED (hypotheses: none for the first; for the second `MissCut` of the kind `into`, resp. `out`) |
| (none) **the same for the layout of the boxes** | `doorTurns_layout` | PROVED (hypotheses: `DoorPairsLayout DoorTurnsOrder`, `2 ≤ N`, growth at least `2 (1 + 10^-10)`, all parts `DoorInnerGood`) |
| (none) **nested rows of any depth** | `doorTurns_nest`, `doorTurns_plan` | PROVED (hypothesis: `DoorShortNest DoorTurnsOrder`, which contains the growth) |
| (none) **instances, ratio at most `2 - 1/(1.5 · 10^11)`** | `doorTurns_tree_plan`, `doorTurns_tree` | PROVED (hypothesis: `DoorShortTree DoorTurnsOrder`, which contains the growth; for the first also a copy of the box) |
| (none) **levels of every depth** | `doorTurns_levels_tree`, `doorTurns_levels` | PROVED (hypotheses: `DoorPairsLevels DoorTurnsOrder`, `2 (1 + 10^-10) ≤ o 0`, `2 (1 + 10^-10) o n ≤ o (n + 1)` for all `n`) |
| (none) which inner cuts are allowed | `doorTurns_pattern`, `doorTurns_free` | PROVED (hypotheses: `1 ≤ M`; for the first also `M + 1 ≤ 5 · 10^8` and conditions (a) and (b); for the second no inner cut has three links) |
| (none) **exactly one turn; any number of turns** | `doorTurns_pattern_single`, `doorTurns_pattern_many` | PROVED (hypotheses: `1 ≤ M`, `M + 1 ≤ 5 · 10^8`; for the first cut `j` is a turn and the other inner cuts are pairs, single links and full cuts; for the second all inner cuts are turns, pairs and single links) |
| (none) rows with a turn are new | `doorTurns_new` | PROVED (hypotheses: `0 < j < M`, cut `j` is a turn) |
| (none) boxes of all levels | `doorTurns_exists` | PROVED (hypotheses: `2 (1 + 10^-10) ≤ o 0`, `2 (1 + 10^-10) o n ≤ o (n + 1)` for all `n`, at every level at least one cut behind the first and the order `DoorTurnsOrder`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorTurns_no_family` | PROVED (hypothesis: a bound `v` that every algorithm that solves all instances meets on one of them) |
| [Gehnen2025Graph] Thm 3, p. 7, Rem 4, p. 9, row E2 | `Claims.…obligation_lb_Gehnen2025Graph_estimates_0` | STATED ONLY (open; stated in the claims file, not proved or used here) |

## Not covered

- Rows that break (a): at least `s + 2` turns **and** at least `2 s + 3` full cuts and cuts with three links, `s` the number of inner single links.
- Rows with a turn that break (b): a run with given ports at both ends that has a cut with three links and no full cut.  This is open also for exactly one turn.
- Rows of two or more cuts that do not begin with a cut `into` and end with a cut `out`, that is, with a single link at an end part with one port.
- Rows with more than `5 · 10^8` cuts, except the orders of `DoorCutsOrder` up to `10^9`.
- Growth below `2 (1 + 10^-10)` between levels, and cuts whose upper ends are more than `2 (1 + 10^-10)` times their lower end `o`.
- Parts with three or more ports, links between parts that are not neighbours, graphs that are not nested rows.
- Values of `ϑ` other than `2`, and so row E2 itself.
- The constant `2 - 1/(1.5 · 10^11)` is not claimed to be best.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorTurns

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

/-! ## Kinds of cuts with turns -/

section Kinds

/-- The links of a cut between two parts with ports `false` and `true`: a kind of `EstimatesDoorCuts` (a single link, a pair, three links, all links), or a **turn**: both links to the port `v` of the part behind the cut (`into v`), or both links from the port `u` of the part before it (`out u`). -/
inductive DoorTurnsKind
  | cut (c : DoorCutsKind) | into (v : Bool) | out (u : Bool)

namespace DoorTurnsKind

/-- The links that a cut has. -/
def mask : DoorTurnsKind → Bool → Bool → Bool
  | .cut c, a, b => c.mask a b
  | .into v, _, b => b == v
  | .out u, a, _ => a == u

/-- The same cut read from the other end. -/
def rev : DoorTurnsKind → DoorTurnsKind
  | .cut c => .cut c.rev
  | .into v => .out v
  | .out u => .into u

/-- A turn, counted as a full cut: offline has no other links than these. -/
def wide : DoorTurnsKind → DoorCutsKind
  | .cut c => c
  | _ => .full

/-- One link of a turn, named by its free port; other cuts are kept. -/
def pick (a : Bool) : DoorTurnsKind → DoorCutsKind
  | .cut c => c
  | .into v => .one a v
  | .out u => .one u a

/-- `1` for a single link. -/
def ones : DoorTurnsKind → ℕ
  | .cut (.one _ _) => 1
  | _ => 0

/-- `1` for a turn. -/
def turns : DoorTurnsKind → ℕ
  | .cut _ => 0
  | _ => 1

/-- `1` for a full cut and for a cut with three links. -/
def bigs : DoorTurnsKind → ℕ
  | .cut .full => 1
  | .cut (.three _ _) => 1
  | _ => 0

/-- A cut that fixes the port of the part behind it: a run may begin here with a given port. -/
def Fore : DoorTurnsKind → Prop
  | .cut (.one _ _) => True
  | .into _ => True
  | _ => False

/-- A cut that fixes the port of the part before it. -/
def Aft : DoorTurnsKind → Prop
  | .cut (.one _ _) => True
  | .out _ => True
  | _ => False

/-- A pair or a cut with three links. -/
def Slim : DoorTurnsKind → Prop
  | .cut .pair => True
  | .cut (.three _ _) => True
  | _ => False

/-- The two links of a turn, named by the free port. -/
def leg : DoorTurnsKind → (Bool → Bool → ℝ) → Bool → ℝ
  | .cut _, x, a => x a a
  | .into v, x, a => x a v
  | .out u, x, a => x u a

end DoorTurnsKind

theorem doorTurns_mask_rev (κ : DoorTurnsKind) (a b : Bool) : κ.rev.mask a b = κ.mask b a := by
  cases κ
  exacts [doorCuts_mask_rev _ _ _, rfl, rfl]

theorem doorTurns_rev_rev (κ : DoorTurnsKind) : κ.rev.rev = κ := by
  rcases κ with c | v | u
  · cases c <;> rfl
  · rfl
  · rfl

theorem doorTurns_rev_counts (κ : DoorTurnsKind) : κ.rev.ones = κ.ones ∧ κ.rev.turns = κ.turns ∧ κ.rev.bigs = κ.bigs := by
  rcases κ with c | v | u
  · cases c <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem doorTurns_rev_sorts (κ : DoorTurnsKind) : (κ.rev.Fore ↔ κ.Aft) ∧ (κ.rev.Aft ↔ κ.Fore) ∧ (κ.rev.Slim ↔ κ.Slim) := by
  rcases κ with c | v | u
  · cases c <;> exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  · exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  · exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

theorem doorTurns_leg_rev {κ : DoorTurnsKind} (h : κ.turns = 1) (x : Bool → Bool → ℝ) (a : Bool) : κ.rev.leg (fun a b => x b a) a = κ.leg x a := by
  cases κ
  exacts [absurd h (by simp [DoorTurnsKind.turns]), rfl, rfl]

variable {κ : DoorTurnsKind} {o : ℝ} {x : Bool → Bool → ℝ}

/-- The weights of the links of a cut are in `[o, 2 (1 + 10^-10) o]`. -/
def DoorTurnsNum (κ : DoorTurnsKind) (o : ℝ) (x : Bool → Bool → ℝ) : Prop := ∀ a b, κ.mask a b = true → o ≤ x a b ∧ x a b ≤ 2 * fullCutsBand * o

/-- What a round trip pays at a turn: `y`, `z` are its two links. -/
noncomputable def doorTurnsPay (o y z : ℝ) : ℝ := max (doorInnerPay o y z) (y + z)

/-- **What a cut may cost a walk**, as a function `k` of its weights; `e` counts the open cuts with a given port behind them. -/
def DoorTurnsWalkCut (κ : DoorTurnsKind) (o : ℝ) (e : ℕ) (k : (Bool → Bool → ℝ) → ℝ) : Prop :=
  (∀ c, κ = .cut c → (∀ a b, c = .one a b → e = 0 ∧ ∀ x, k x = x a b) ∧ (¬ c.Solo → ∀ x, DoorCutsNum c o x → DoorCutsWalkOk c False o e 0 (k x) x ∧ k x ≤ 2 * fullCutsBand * o)) ∧
    (κ.turns = 1 → e = 0 ∧ ∀ x, k x = max (κ.leg x false) (κ.leg x true))

/-- **What a cut may cost a round trip.** -/
def DoorTurnsRoundCut (κ : DoorTurnsKind) (o : ℝ) (e : ℕ) (k : (Bool → Bool → ℝ) → ℝ) : Prop :=
  (∀ c, κ = .cut c → (∀ a b, c = .one a b → e = 0 ∧ ∀ x, k x = 2 * x a b) ∧ (¬ c.Solo → ∀ x, DoorCutsNum c o x → DoorCutsRoundOk c False o e (k x) x)) ∧
    (κ.turns = 1 → e = 0 ∧ ∀ x, k x = doorTurnsPay o (κ.leg x false) (κ.leg x true))

theorem doorTurns_leg_num (h : κ.turns = 1) (hx : DoorTurnsNum κ o x) (a : Bool) : o ≤ κ.leg x a ∧ κ.leg x a ≤ 2 * fullCutsBand * o := by
  cases κ
  exacts [absurd h (by simp [DoorTurnsKind.turns]), hx _ _ (by simp [DoorTurnsKind.mask]), hx _ _ (by simp [DoorTurnsKind.mask])]

theorem doorTurns_pay_le {y z : ℝ} (o0 : 0 < o) (hy : o ≤ y ∧ y ≤ 2 * fullCutsBand * o) (hz : o ≤ z ∧ z ≤ 2 * fullCutsBand * o) : doorTurnsPay o y z = doorInnerPay o y z :=
  max_eq_left (doorInner_pay_sum o0 hy.1 hz.1 hy.2 hz.2)

theorem doorTurns_pay_min (o0 : 0 < o) (y z : ℝ) : 2 * min y z ≤ doorTurnsPay o y z :=
  le_trans (le_min (by linarith [min_le_max (a := y) (b := z)]) (by linarith)) (le_max_left _ _)

theorem doorTurns_num_rev (hx : DoorTurnsNum κ o x) : DoorTurnsNum κ.rev o fun a b => x b a := fun a b m => hx b a (by rwa [doorTurns_mask_rev] at m)

/-- The prices of a walk read from the other end. -/
theorem DoorTurnsWalkCut.rev {e : ℕ} {k : (Bool → Bool → ℝ) → ℝ} (h : DoorTurnsWalkCut κ.rev o e k) : DoorTurnsWalkCut κ o e fun x => k fun a b => x b a := by
  refine ⟨fun c hc => ?_, fun ht => ?_⟩
  · obtain ⟨h1, h2⟩ := h.1 c.rev (by rw [hc]; rfl)
    refine ⟨fun a b e => ?_, fun hs x hx => ?_⟩
    · obtain ⟨z1, z2⟩ := h1 b a (by rw [e]; rfl)
      exact ⟨z1, fun x => z2 _⟩
    · obtain ⟨z1, z2⟩ := h2 (by rwa [doorCuts_solo_rev]) (fun a b => x b a) fun a b m => hx b a (by rwa [doorCuts_mask_rev] at m)
      exact ⟨z1.rev id, z2⟩
  · obtain ⟨z1, z2⟩ := h.2 (by rw [(doorTurns_rev_counts κ).2.1]; exact ht)
    exact ⟨z1, fun x => (z2 _).trans (by rw [doorTurns_leg_rev ht, doorTurns_leg_rev ht])⟩

/-- The prices of a round trip read from the other end. -/
theorem DoorTurnsRoundCut.rev {e : ℕ} {k : (Bool → Bool → ℝ) → ℝ} (h : DoorTurnsRoundCut κ.rev o e k) : DoorTurnsRoundCut κ o e fun x => k fun a b => x b a := by
  refine ⟨fun c hc => ?_, fun ht => ?_⟩
  · obtain ⟨h1, h2⟩ := h.1 c.rev (by rw [hc]; rfl)
    refine ⟨fun a b e => ?_, fun hs x hx => ?_⟩
    · obtain ⟨z1, z2⟩ := h1 b a (by rw [e]; rfl)
      exact ⟨z1, fun x => z2 _⟩
    · exact (h2 (by rwa [doorCuts_solo_rev]) (fun a b => x b a) fun a b m => hx b a (by rwa [doorCuts_mask_rev] at m)).rev id
  · obtain ⟨z1, z2⟩ := h.2 (by rw [(doorTurns_rev_counts κ).2.1]; exact ht)
    exact ⟨z1, fun x => (z2 _).trans (by rw [doorTurns_leg_rev ht, doorTurns_leg_rev ht])⟩

/-- **Offline at a turn, a walk**: `m`, `n` passages of the links `y`, `z`, an odd number in all. -/
theorem doorTurns_turn_odd {y z : ℝ} {m n : ℕ} (o0 : 0 < o) (hy : o ≤ y ∧ y ≤ 2 * fullCutsBand * o) (hz : o ≤ z ∧ z ≤ 2 * fullCutsBand * o) (h : Odd (m + n)) :
    max y z + doorInnerCap o m n ≤ 2 * (m * y + n * z) + 4 / 10000000000 * o ∧ doorTurnsPay o y z + doorInnerCap o m n ≤ 2 * (m * y + n * z) + o + 4 / 10000000000 * o := by
  rw [doorTurns_pay_le o0 hy hz]
  have p2 : doorInnerPay o y z ≤ _ := min_le_right _ _
  have cap := doorCuts_cap_le (A := m) (B := n) o0
  have m1 := min_le_left y z
  have m2 := min_le_right y z
  have m3 : max y z ≤ 2 * fullCutsBand * o := max_le hy.2 hz.2
  unfold fullCutsBand at m3
  have key : 2 * min y z + doorInnerCap o m n ≤ 2 * (m * y + n * z) ∧ 2 * o + doorInnerCap o m n ≤ 2 * (m * y + n * z) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have a := doorInner_times (x := z) (show 1 ≤ n by obtain ⟨t, ht⟩ := h; omega) (by linarith)
      have c : doorInnerCap o 0 n = 0 := by simp [doorInnerCap]
      rw [c]; push_cast at *; constructor <;> linarith
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · have a := doorInner_times (x := y) (show 1 ≤ m from hm) (by linarith)
        have c : doorInnerCap o m 0 = 0 := by simp [doorInnerCap]
        rw [c]; push_cast at *; constructor <;> linarith
      · have t : (3 : ℝ) ≤ m + n := by exact_mod_cast (show 3 ≤ m + n by obtain ⟨t, ht⟩ := h; omega)
        have a1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        have a2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have : y + z + (m + n - 2) * o ≤ m * y + n * z := by nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 hy.1), mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 hz.1)]
        have : o ≤ (m + n - 2) * o := by nlinarith
        constructor <;> linarith
  constructor <;> linarith

/-- **Offline at a turn, a closed tour**, or two closed tours that leave the turn out at the price `61/10 o`. -/
theorem doorTurns_turn_even {y z : ℝ} {m n : ℕ} (o0 : 0 < o) (hy : o ≤ y ∧ y ≤ 2 * fullCutsBand * o) (hz : o ≤ z ∧ z ≤ 2 * fullCutsBand * o) (h : Even (m + n)) :
    max y z + 2 * o + doorInnerCap o m n ≤ 2 * (m * y + n * z) + 4 / 10000000000 * o + (if m + n = 0 then 61 / 10 * o else 0) ∧
      doorTurnsPay o y z + o + doorInnerCap o m n ≤ 2 * (m * y + n * z) + 4 / 10000000000 * o + if m + n = 0 then 61 / 10 * o else 0 := by
  rw [doorTurns_pay_le o0 hy hz]
  have p1 : doorInnerPay o y z ≤ _ := min_le_left _ _
  have p2 : doorInnerPay o y z ≤ _ := min_le_right _ _
  have m1 := min_le_left y z
  have m2 := min_le_right y z
  have m0 := min_add_max y z
  have m4 := le_min hy.1 hz.1
  have m5 := min_le_max (a := y) (b := z)
  have m3 : max y z ≤ 2 * fullCutsBand * o := max_le hy.2 hz.2
  unfold fullCutsBand at m3
  by_cases h0 : m + n = 0
  · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    rw [ite_eq_left h0]
    have c : doorInnerCap o 0 0 = 0 := by simp [doorInnerCap]
    rw [c]; push_cast; constructor <;> linarith
  · rw [ite_eq_right h0]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have a := doorInner_times (x := z) (show 2 ≤ n by obtain ⟨t, ht⟩ := h; omega) (by linarith)
      have c : doorInnerCap o 0 n = 0 := by simp [doorInnerCap]
      rw [c]; push_cast at *; constructor <;> linarith
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · have a := doorInner_times (x := y) (show 2 ≤ m by obtain ⟨t, ht⟩ := h; omega) (by linarith)
        have c : doorInnerCap o m 0 = 0 := by simp [doorInnerCap]
        rw [c]; push_cast at *; constructor <;> linarith
      · by_cases two : Odd m ∧ Odd n
        · have c : doorInnerCap o m n = o := by unfold doorInnerCap; rw [ite_eq_right (by omega), ite_eq_left two]
          have a := doorInner_times (x := y) (show 1 ≤ m from hm) (by linarith)
          have b := doorInner_times (x := z) (show 1 ≤ n from hn) (by linarith)
          rw [c]; push_cast at a b; constructor <;> linarith
        · have e : 2 ≤ m ∧ 2 ≤ n := by
            rw [Nat.even_iff] at h
            rw [Nat.odd_iff, Nat.odd_iff] at two
            omega
          have cap := doorCuts_cap_le (A := m) (B := n) o0
          have a := doorInner_times (x := y) e.1 (by linarith)
          have b := doorInner_times (x := z) e.2 (by linarith)
          push_cast at a b; constructor <;> linarith

end Kinds

/-! ## Rows with turns -/

section Rows

variable {N : ℕ} {κ : ℕ → DoorTurnsKind} {l r : ℕ → Bool} {c : Bool}

/-- A count over the cuts from cut `i` on. -/
def doorTurnsSum (f : DoorTurnsKind → ℕ) (N : ℕ) (κ : ℕ → DoorTurnsKind) (i : ℕ) : ℕ := ∑ j ∈ Finset.Ico i N, f (κ j)

theorem doorTurns_sum_step (f : DoorTurnsKind → ℕ) {i : ℕ} (hi : i < N) : doorTurnsSum f N κ i = f (κ i) + doorTurnsSum f N κ (i + 1) := Finset.sum_eq_sum_Ico_succ_bot hi _

/-- **The sides of a tour**, as `DoorCutsSides`; a turn `into v` fixes the side of the part behind it, a turn `out u` that of the part before it. -/
def DoorTurnsSides (N : ℕ) (κ : ℕ → DoorTurnsKind) (c : Bool) (l r : ℕ → Bool) : Prop :=
  ∀ i < N, (∀ a b, κ i = .cut (.one a b) → r i = (c && a) ∧ l (i + 1) = (c && b)) ∧ (κ i = .cut .pair → r i = l (i + 1)) ∧
    (∀ v, κ i = .into v → l (i + 1) = (c && v)) ∧ ∀ u, κ i = .out u → r i = (c && u)

/-- **No run forces a missing link**: a run between a cut that fixes the port behind it and one that fixes the port before it has only pairs, if it has only pairs and cuts with three links. -/
def DoorTurnsClear (N : ℕ) (κ : ℕ → DoorTurnsKind) : Prop :=
  ∀ s t, s < t → t < N → (κ s).Fore → (κ t).Aft → (∀ j, s < j → j < t → (κ j).Slim) → ∀ j, s < j → j < t → κ j = .cut .pair

/-- The kinds of the cuts read from the other end. -/
def doorTurnsBack (N : ℕ) (κ : ℕ → DoorTurnsKind) (j : ℕ) : DoorTurnsKind := (κ (N - 1 - j)).rev

theorem DoorTurnsSides.rev (T : DoorTurnsSides N κ c l r) : DoorTurnsSides N (doorTurnsBack N κ) c (fun j => r (N - j)) fun j => l (N - j) := by
  intro i hi
  obtain ⟨a, b, d, e⟩ := T (N - 1 - i) (by omega)
  have flip : ∀ {k}, doorTurnsBack N κ i = k → κ (N - 1 - i) = k.rev := fun h => by rw [← h]; exact (doorTurns_rev_rev _).symm
  simp only [show N - i = N - 1 - i + 1 by omega, show N - (i + 1) = N - 1 - i by omega]
  exact ⟨fun u v h => (a v u (flip h)).symm, fun h => (b (flip h)).symm, fun v h => e v (flip h), fun u h => d u (flip h)⟩

theorem DoorTurnsClear.rev (Z : DoorTurnsClear N κ) : DoorTurnsClear N (doorTurnsBack N κ) := fun s t h1 h2 h3 h4 h5 j j1 j2 => by
  have := Z (N - 1 - t) (N - 1 - s) (by omega) (by omega) ((doorTurns_rev_sorts _).2.1.1 h4) ((doorTurns_rev_sorts _).1.1 h3) (fun i i1 i2 => by
    have := h5 (N - 1 - i) (by omega) (by omega)
    unfold doorTurnsBack at this
    rwa [show N - 1 - (N - 1 - i) = i by omega, (doorTurns_rev_sorts _).2.2] at this) (N - 1 - j) (by omega) (by omega)
  unfold doorTurnsBack
  rw [this]; rfl

theorem doorTurns_sum_rev (f : DoorTurnsKind → ℕ) (hf : ∀ k, f k.rev = f k) : doorTurnsSum f N (doorTurnsBack N κ) 0 = doorTurnsSum f N κ 0 := by
  unfold doorTurnsSum
  rw [← Finset.range_eq_Ico, ← Finset.sum_range_reflect _ N]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.1 hj
  unfold doorTurnsBack
  rw [hf, show N - 1 - (N - 1 - j) = j by omega]

/-- **The best sides**, as `doorCuts_best`. -/
theorem doorTurns_best (N : ℕ) (κ : ℕ → DoorTurnsKind) (c : Bool) (Y : (ℕ → Bool) → (ℕ → Bool) → ℝ) (hY : ∀ l r l' r', (∀ i ≤ N, l i = l' i ∧ r i = r' i) → Y l r = Y l' r') :
    ∃ l r, DoorTurnsSides N κ c l r ∧ ∀ l' r', DoorTurnsSides N κ c l' r' → Y l' r' ≤ Y l r := by
  classical
  let f : (Fin (N + 1) → Bool) → ℕ → Bool := fun u i => if h : i < N + 1 then u ⟨i, h⟩ else false
  have ff : ∀ (l : ℕ → Bool), ∀ i ≤ N, f (fun j => l j) i = l i := fun l i hi => by simp only [f]; rw [dite_eq_left (by omega)]
  have same : ∀ l r, DoorTurnsSides N κ c l r → DoorTurnsSides N κ c (f fun j => l j) (f fun j => r j) := fun l r h i hi => by
    rw [ff r i hi.le, ff l (i + 1) hi]; exact h i hi
  obtain ⟨l₀, r₀, some⟩ : ∃ l r, DoorTurnsSides N κ c l r :=
    ⟨fun i => match i with | 0 => false | i + 1 => match κ i with | .cut (.one _ b) => (c && b) | .into v => (c && v) | _ => false, fun i => match κ i with | .cut (.one a _) => (c && a) | .out u => (c && u) | _ => false,
      fun i _ => ⟨fun a b h => by simp [h], fun h => by simp [h], fun v h => by simp [h], fun u h => by simp [h]⟩⟩
  let A := (Finset.univ : Finset ((Fin (N + 1) → Bool) × (Fin (N + 1) → Bool))).filter fun u => DoorTurnsSides N κ c (f u.1) (f u.2)
  obtain ⟨u, hu, best⟩ := Finset.exists_max_image A (fun u => Y (f u.1) (f u.2)) ⟨(fun j => l₀ j, fun j => r₀ j), Finset.mem_filter.2 ⟨Finset.mem_univ _, same _ _ some⟩⟩
  refine ⟨f u.1, f u.2, (Finset.mem_filter.1 hu).2, fun l' r' h => ?_⟩
  have := best (fun j => l' j, fun j => r' j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, same _ _ h⟩)
  rwa [hY _ _ l' r' fun i hi => ⟨ff l' i hi, ff r' i hi⟩] at this

end Rows

/-! ## The robot's plans -/

section Plans

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {B : Finset V} {o : ℝ}
variable {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {κ : ℕ → DoorTurnsKind} {l r : ℕ → Bool} {H g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ}

/-- **The cuts of a row**: cut `i` has the links of the kind `κ i`, and all links weigh in `[o, 2 (1 + 10^-10) o]`. -/
structure DoorTurnsLinks (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (p q : ℕ → V) (o : ℝ) (κ : ℕ → DoorTurnsKind) : Prop where
  adj : ∀ i < N, ∀ a b, (κ i).mask a b = true → G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b)
  num : ∀ i < N, ∀ a b, G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b) →
    o ≤ lo s(doorInnerPort (p i) (q i) a, doorInnerPort (p (i + 1)) (q (i + 1)) b) ∧ hi s(doorInnerPort (p i) (q i) a, doorInnerPort (p (i + 1)) (q (i + 1)) b) ≤ 2 * fullCutsBand * o

omit [DecidableEq V] in
/-- With one link of each turn only, these are the cuts of `EstimatesDoorCuts`. -/
theorem DoorTurnsLinks.pick (K : DoorTurnsLinks G lo hi N p q o κ) (a : Bool) : DoorCutsLinks G lo hi N p q o fun i => (κ i).pick a := by
  refine ⟨fun i hi' b c h => K.adj i hi' b c ?_, K.num⟩
  revert h
  cases κ i with
  | cut k => exact id
  | into v => simp [DoorTurnsKind.pick, DoorCutsKind.mask, DoorTurnsKind.mask]
  | out u =>
    simp only [DoorTurnsKind.pick, DoorCutsKind.mask, DoorTurnsKind.mask, Bool.and_eq_true]
    exact fun h => h.1

omit [DecidableEq V] in
theorem DoorTurnsLinks.rev (K : DoorTurnsLinks G lo hi N p q o κ) : DoorTurnsLinks G lo hi N (fun j => p (N - j)) (fun j => q (N - j)) o (doorTurnsBack N κ) := by
  have e : ∀ {i}, i < N → N - i = N - 1 - i + 1 ∧ N - (i + 1) = N - 1 - i ∧ N - 1 - i < N := fun hi => ⟨by omega, by omega, by omega⟩
  refine ⟨fun i hi' a b h => ?_, fun i hi' a b h => ?_⟩ <;> obtain ⟨e1, e2, e3⟩ := e hi'
  · simp only [e1, e2]
    unfold doorTurnsBack at h
    rw [doorTurns_mask_rev] at h
    exact (K.adj _ e3 b a h).symm
  · simp only [e1, e2] at h ⊢
    rw [Sym2.eq_swap]; exact K.num _ e3 b a h.symm

section Row

variable (K : DoorTurnsLinks G lo hi N p q o κ) (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (hB : growthNodes N S ⊆ B) (o0 : 0 < o)

include K P hB

theorem doorTurns_known {i : ℕ} (hi' : i < N) {w : Sym2 V → ℝ} (hw : GrowthOk G B lo hi w) : DoorTurnsNum (κ i) o (doorCutsX p q i w) := fun a b h => by
  have h1 := hw _ _ (doorInner_branch P hB hi' (K.adj i hi' a b h))
  have h2 := K.num i hi' a b (K.adj i hi' a b h)
  exact ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩

/-- **A round trip over a turn `into v`**: it may come back to either port of the part before the turn. -/
theorem doorTurns_round_into {C : ℕ → (Bool → Bool → ℝ) → ℝ} {i : ℕ} (o0 : 0 < o) (hi' : i < N) {v : Bool} (hk : κ i = .into v) (T : DoorCutsRoundTail G B lo hi N S p q l r F R C (i + 1) false v) (t x : Bool) :
    DoorCutsRoundTail G B lo hi N S p q l r F R (Function.update C i fun x => doorTurnsPay o (x false v) (x true v)) i t x := by
  have br : ∀ a, BranchLink G B (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) v) := fun a => doorInner_branch P hB hi' (K.adj i hi' a v (by rw [hk]; simp [DoorTurnsKind.mask]))
  unfold DoorCutsRoundTail at T
  rw [Bool.xor_false] at T
  have types : t = (l i ^^ r i) ∨ t = !(l i ^^ r i) := by cases t <;> cases l i <;> cases r i <;> simp
  rcases types with rfl | rfl
  · refine (doorInner_threshold o0 (br x) (br !x) (doorCuts_go (l := l) (r := r) P hB hi'.le x) ((P i hi'.le).port x) ((P i hi'.le).port _) T T (fun _ h => doorInner_tail_step h) fun w hw => ?_).mono (fun _ h => h) subset_rfl fun w _ => ?_
    · have n := doorTurns_known K P hB hi' hw
      rw [hk] at n
      exact ⟨n x v (by simp [DoorTurnsKind.mask]), n (!x) v (by simp [DoorTurnsKind.mask])⟩
    · rw [doorCuts_rest_step hi' w]
      have : doorInnerPay o (doorCutsX p q i w x v) (doorCutsX p q i w (!x) v) ≤ doorTurnsPay o (doorCutsX p q i w false v) (doorCutsX p q i w true v) := by
        refine le_trans (le_of_eq ?_) (le_max_left _ _)
        cases x
        exacts [rfl, doorInner_pay_comm _ _ _]
      unfold doorCutsX at this ⊢
      linarith
  · refine (doorCuts_after (l := l) (r := r) P hB hi' x (k := fun x => doorTurnsPay o (x false v) (x true v)) (C := doorCutsRest N p q l r F R C (i + 1)) fun X => ?_).mono (fun _ h => h) subset_rfl fun w _ => (doorCuts_rest_step (k := fun x => doorTurnsPay o (x false v) (x true v)) hi' w).ge
    rw [show (x ^^ !(l i ^^ r i)) = !(x ^^ (l i ^^ r i)) by cases x <;> cases l i <;> cases r i <;> rfl]
    generalize (x ^^ (l i ^^ r i)) = a
    refine oneSidedNest_then (oneSidedNest_then (oneSidedNest_cross (br a)) (T.mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl) (U := doorInnerTail N S (i + 1)) (fun _ h => Or.inr h) fun _ _ => le_rfl)
      (oneSidedNest_cross (br !a).symm) (fun _ h => Or.inl h) fun w _ => ?_
    rw [Sym2.eq_swap (a := doorInnerPort (p (i + 1)) (q (i + 1)) v)]
    have : doorCutsX p q i w a v + doorCutsX p q i w (!a) v ≤ doorTurnsPay o (doorCutsX p q i w false v) (doorCutsX p q i w true v) := by
      refine le_trans (le_of_eq ?_) (le_max_right _ _)
      cases a
      exacts [rfl, add_comm _ _]
    unfold doorCutsX at this ⊢
    linarith

/-- **A round trip over a turn `out u`**: it leaves and comes back at the port `u`; behind the turn one type of round trips is enough. -/
theorem doorTurns_round_out {C : ℕ → (Bool → Bool → ℝ) → ℝ} {i : ℕ} (o0 : 0 < o) (hi' : i < N) {u t : Bool} (hk : κ i = .out u) (T : ∀ b, DoorCutsRoundTail G B lo hi N S p q l r F R C (i + 1) t b) (x : Bool) :
    DoorCutsRoundTail G B lo hi N S p q l r F R (Function.update C i fun x => doorTurnsPay o (x u false) (x u true)) i (l i ^^ r i) x := by
  have br : ∀ b, BranchLink G B (doorInnerPort (p i) (q i) u) (doorInnerPort (p (i + 1)) (q (i + 1)) b) := fun b => doorInner_branch P hB hi' (K.adj i hi' u b (by rw [hk]; simp [DoorTurnsKind.mask]))
  have L : GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) u) (doorInnerPort (p i) (q i) u) (doorInnerTail N S (i + 1)) fun w => doorTurnsPay o (doorCutsX p q i w u false) (doorCutsX p q i w u true) + doorCutsRest N p q l r F R C (i + 1) w := by
    unfold DoorCutsRoundTail at T
    cases t
    · refine growth_look (br false).2.1 fun ν => ?_
      have go : ∀ b, doorCutsX p q i ν u b = min (doorCutsX p q i ν u false) (doorCutsX p q i ν u true) → GrowthPlan G B (fun w => GrowthOk G B lo hi w ∧ ∀ e, doorInnerPort (p i) (q i) u ∈ e → w e = ν e) (doorInnerPort (p i) (q i) u) (doorInnerPort (p i) (q i) u) (doorInnerTail N S (i + 1))
          fun w => doorTurnsPay o (doorCutsX p q i w u false) (doorCutsX p q i w u true) + doorCutsRest N p q l r F R C (i + 1) w := fun b hb => by
        have t := T b
        rw [Bool.xor_false] at t
        refine (doorInner_detour (br b) t).mono (fun _ h => h.1) subset_rfl fun w hw => ?_
        have e : ∀ b, doorCutsX p q i w u b = doorCutsX p q i ν u b := fun b => hw.2 _ (Sym2.mem_mk_left _ _)
        have := doorTurns_pay_min o0 (doorCutsX p q i w u false) (doorCutsX p q i w u true)
        have e1 : w s(doorInnerPort (p i) (q i) u, doorInnerPort (p (i + 1)) (q (i + 1)) b) = doorCutsX p q i ν u b := e b
        rw [e1, hb, ← e, ← e]
        linarith
      rcases min_choice (doorCutsX p q i ν u false) (doorCutsX p q i ν u true) with e | e
      exacts [go false e.symm, go true e.symm]
    · have t := T false
      rw [show (false ^^ true) = true from rfl] at t
      refine oneSidedNest_then (oneSidedNest_then (oneSidedNest_cross (br false)) t (U := doorInnerTail N S (i + 1)) (fun _ h => Or.inr h) fun _ _ => le_rfl) (oneSidedNest_cross (br true).symm) (fun _ h => Or.inl h) fun w _ => ?_
      rw [Sym2.eq_swap (a := doorInnerPort (p (i + 1)) (q (i + 1)) true)]
      have : doorCutsX p q i w u false + doorCutsX p q i w u true ≤ doorTurnsPay o (doorCutsX p q i w u false) (doorCutsX p q i w u true) := le_max_right _ _
      unfold doorCutsX at this ⊢
      linarith
  refine oneSidedNest_insert (doorCuts_go (l := l) (r := r) P hB hi'.le x) L ((P i hi'.le).port u) (fun _ h => doorInner_tail_step h) fun w _ => ?_
  rw [doorCuts_rest_step hi' w]

include o0

/-- **The walk through a whole row**: there are prices of all cuts, and fewer cuts without a choice than single links and turns. -/
theorem doorTurns_walk (Z : DoorTurnsClear N κ) (first : (κ 0).ones = 1) (last : (κ (N - 1)).ones = 1) (N0 : 0 < N) (hN : p N = q N) (T : DoorTurnsSides N κ true l r) :
    ∃ (C : ℕ → (Bool → Bool → ℝ) → ℝ) (E : ℕ → ℕ), (∀ j, 0 ≤ j → j < N → DoorTurnsWalkCut (κ j) o (E j) (C j)) ∧ ∑ j ∈ Finset.Ico 0 N, E j + 1 ≤ doorTurnsSum DoorTurnsKind.ones N κ 0 + doorTurnsSum DoorTurnsKind.turns N κ 0 ∧
      ∃ x, DoorCutsWalkTail G B lo hi N S p q l r F R C 0 x := by
  have claim : ∀ n i, i + n = N → ∃ (C : ℕ → (Bool → Bool → ℝ) → ℝ) (E : ℕ → ℕ), (∀ j, i ≤ j → j < N → DoorTurnsWalkCut (κ j) o (E j) (C j)) ∧
      ((∑ j ∈ Finset.Ico i N, E j ≤ doorTurnsSum DoorTurnsKind.ones N κ i + doorTurnsSum DoorTurnsKind.turns N κ i ∧ (∀ x, DoorCutsWalkTail G B lo hi N S p q l r F R C i x) ∧ (i = N ∨ (κ i).ones = 0)) ∨
        (∑ j ∈ Finset.Ico i N, E j + 1 ≤ doorTurnsSum DoorTurnsKind.ones N κ i + doorTurnsSum DoorTurnsKind.turns N κ i ∧ ∃ s x, i ≤ s ∧ s < N ∧ (κ s).Aft ∧ (∀ j, i ≤ j → j < s → (κ j).Slim) ∧
          (x = l i ∨ ∃ j, i ≤ j ∧ j < s ∧ κ j ≠ .cut .pair) ∧ DoorCutsWalkTail G B lo hi N S p q l r F R C i x)) := by
    intro n
    induction n with
    | zero =>
      rintro i rfl
      refine ⟨fun _ _ => 0, fun _ => 0, fun j h1 h2 => by omega, Or.inl ⟨by simp, fun x => ?_, Or.inl rfl⟩⟩
      have h := doorCuts_go (l := l) (r := r) P hB (Nat.le_add_right i 0) x
      simp only [Nat.add_zero] at *
      unfold DoorCutsWalkTail
      rw [doorInner_tail_last]
      rw [← hN, doorInner_port_self, doorInner_port_self] at *
      exact h.mono (fun _ h => h) subset_rfl fun w _ => by simp [doorCutsRest]
    | succ n ih =>
      intro i hin
      have hi' : i < N := by omega
      obtain ⟨C, E, ok, st⟩ := ih (i + 1) (by omega)
      obtain ⟨t1, t2, t3, t4⟩ := T i hi'
      have so := doorTurns_sum_step (κ := κ) DoorTurnsKind.ones hi'
      have st' := doorTurns_sum_step (κ := κ) DoorTurnsKind.turns hi'
      have back : ∀ a : Bool, ((a ^^ (l i ^^ r i)) ^^ (l i ^^ r i)) = a := fun a => by cases a <;> cases l i <;> cases r i <;> rfl
      have lr : (l i ^^ (l i ^^ r i)) = r i := by cases l i <;> cases r i <;> rfl
      -- behind a cut that fixes the port
      have given : (κ i).Fore → DoorCutsWalkTail G B lo hi N S p q l r F R C (i + 1) (l (i + 1)) ∧ ∑ j ∈ Finset.Ico (i + 1) N, E j ≤ doorTurnsSum DoorTurnsKind.ones N κ (i + 1) + doorTurnsSum DoorTurnsKind.turns N κ (i + 1) := fun hf => by
        rcases st with ⟨s1, s2, -⟩ | ⟨s1, s, x, h1, h2, h3, h4, h5, h6⟩
        · exact ⟨s2 _, s1⟩
        · rcases h5 with rfl | ⟨j, j1, j2, j3⟩
          · exact ⟨h6, by omega⟩
          · exact absurd (Z i s (by omega) h2 hf h3 (fun j j1 j2 => h4 j j1 j2) j (by omega) j2) j3
      have some : ∃ x, DoorCutsWalkTail G B lo hi N S p q l r F R C (i + 1) x ∧ ∑ j ∈ Finset.Ico (i + 1) N, E j ≤ doorTurnsSum DoorTurnsKind.ones N κ (i + 1) + doorTurnsSum DoorTurnsKind.turns N κ (i + 1) := by
        rcases st with ⟨s1, s2, -⟩ | ⟨s1, s, x, -, -, -, -, -, h6⟩
        · exact ⟨false, s2 _, s1⟩
        · exact ⟨x, h6, by omega⟩
      cases hk : κ i with
      | into v =>
        rw [hk] at so st'
        have e := t3 v hk
        rw [Bool.true_and] at e
        obtain ⟨g1, g2⟩ := given (by rw [hk]; trivial)
        rw [e] at g1
        obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := fun j => DoorTurnsWalkCut (κ j) o) (e := 0) (k := fun x => max (x false v) (x true v)) hi' ok (by rw [hk]; exact ⟨fun c h => (by cases h), fun _ => ⟨rfl, fun _ => rfl⟩⟩)
        refine ⟨_, _, x1, Or.inl ⟨by rw [x2, so, st']; simp only [DoorTurnsKind.ones, DoorTurnsKind.turns]; omega, fun x => ?_, Or.inr rfl⟩⟩
        refine doorCuts_walk_step (K.pick (x ^^ (l i ^^ r i))) P hB hi' fun X => ⟨v, by simp [hk, DoorTurnsKind.pick, DoorCutsKind.mask], g1, ?_⟩
        cases x ^^ (l i ^^ r i)
        exacts [le_max_left _ _, le_max_right _ _]
      | out u =>
        rw [hk] at so st'
        have e := t4 u hk
        rw [Bool.true_and] at e
        obtain ⟨c, g1, g2⟩ := some
        obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := fun j => DoorTurnsWalkCut (κ j) o) (e := 0) (k := fun x => max (x u false) (x u true)) hi' ok (by rw [hk]; exact ⟨fun c h => (by cases h), fun _ => ⟨rfl, fun _ => rfl⟩⟩)
        refine ⟨_, _, x1, Or.inr ⟨by rw [x2, so, st']; simp only [DoorTurnsKind.ones, DoorTurnsKind.turns]; omega, i, l i, le_rfl, hi', by rw [hk]; trivial, fun j j1 j2 => by omega, Or.inl rfl, ?_⟩⟩
        refine doorCuts_walk_step (K.pick c) P hB hi' fun X => ⟨c, by rw [lr, e]; simp [hk, DoorTurnsKind.pick, DoorCutsKind.mask], g1, ?_⟩
        rw [lr, e]
        cases c
        exacts [le_max_left _ _, le_max_right _ _]
      | cut c =>
        rw [hk] at so st'
        have K' := K.pick false
        have hm : ∀ a b, ((fun i => (κ i).pick false) i).mask a b = c.mask a b := fun a b => by simp only [hk]; rfl
        rcases doorCuts_kinds c with ⟨a, b, rfl⟩ | rfl | hc
        · -- a single link
          obtain ⟨e1, e2⟩ := t1 a b hk
          rw [Bool.true_and] at e1 e2
          obtain ⟨g1, g2⟩ := given (by rw [hk]; trivial)
          rw [e2] at g1
          obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := fun j => DoorTurnsWalkCut (κ j) o) (e := 0) (k := fun x => x a b) hi' ok (by rw [hk]; exact ⟨fun c h => (by cases h; exact ⟨fun a' b' h => (by cases h; exact ⟨rfl, fun _ => rfl⟩), fun h => absurd ⟨a, b, rfl⟩ h⟩), fun h => absurd h (by simp [DoorTurnsKind.turns])⟩)
          refine ⟨_, _, x1, Or.inr ⟨by rw [x2, so, st']; simp only [DoorTurnsKind.ones, DoorTurnsKind.turns]; omega, i, l i, le_rfl, hi', by rw [hk]; trivial, fun j j1 j2 => by omega, Or.inl rfl, ?_⟩⟩
          exact doorCuts_walk_step K' P hB hi' fun X => ⟨b, by rw [lr, e1, hm]; simp [DoorCutsKind.mask], g1, by rw [lr, e1]⟩
        · -- a pair
          have hs := doorCuts_not_solo (κ := .pair) (Or.inl rfl)
          obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := fun j => DoorTurnsWalkCut (κ j) o) (e := 0) (k := fun x => max (doorCutsLow .pair x false) (doorCutsLow .pair x true)) hi' ok
            (by rw [hk]; exact ⟨fun c h => (by cases h; exact ⟨fun a' b' h => (by cases h), fun _ x hx => (by rw [Nat.cast_zero]; exact ⟨doorCuts_walk_low hs hx o0 not_false, max_le (doorCuts_low_num hs hx _).2 (doorCuts_low_num hs hx _).2⟩)⟩), fun h => absurd h (by simp [DoorTurnsKind.turns])⟩)
          have low : ∀ X : Bool → Bool → ℝ, ∀ a, X a a ≤ max (doorCutsLow .pair X false) (doorCutsLow .pair X true) := fun X a => by
            cases a <;> simp [doorCutsLow, DoorCutsKind.mask]
          have go : ∀ {x}, DoorCutsWalkTail G B lo hi N S p q l r F R C (i + 1) (x ^^ (l i ^^ r i)) → DoorCutsWalkTail G B lo hi N S p q l r F R (Function.update C i fun x => max (doorCutsLow .pair x false) (doorCutsLow .pair x true)) i x :=
            fun {x} h => doorCuts_walk_step K' P hB hi' fun X => ⟨_, by rw [hm]; simp [DoorCutsKind.mask], h, low X _⟩
          refine ⟨_, _, x1, ?_⟩
          rw [x2, so, st']
          simp only [DoorTurnsKind.ones, DoorTurnsKind.turns, zero_add]
          rcases st with ⟨s1, s2, -⟩ | ⟨s1, s, x, h1, h2, h3, h4, h5, h6⟩
          · exact Or.inl ⟨s1, fun x => go (s2 _), Or.inr trivial⟩
          · refine Or.inr ⟨s1, s, x ^^ (l i ^^ r i), by omega, h2, h3, fun j j1 j2 => ?_, ?_, go (by rw [back]; exact h6)⟩
            · rcases j1.eq_or_lt with rfl | j1
              · rw [hk]; trivial
              · exact h4 j j1 j2
            · rcases h5 with rfl | ⟨j, j1, j2, j3⟩
              · left; rw [← t2 hk]; cases l i <;> cases r i <;> rfl
              · exact Or.inr ⟨j, by omega, j2, j3⟩
        · -- a full cut or a cut with three links
          have hs := doorCuts_not_solo (Or.inr hc)
          have z1 : (DoorTurnsKind.cut c).ones = 0 := by rcases hc with rfl | ⟨u, v, rfl⟩ <;> rfl
          have z2 : (DoorTurnsKind.cut c).turns = 0 := rfl
          rw [z1, zero_add] at so
          rw [z2, zero_add] at st'
          have made : ∀ {e : ℕ} {k : (Bool → Bool → ℝ) → ℝ}, (∀ x, DoorCutsNum c o x → DoorCutsWalkOk c False o e 0 (k x) x ∧ k x ≤ 2 * fullCutsBand * o) → DoorTurnsWalkCut (κ i) o e k := fun h => by
            rw [hk]; exact ⟨fun c' h' => (by cases h'; exact ⟨fun a b h => absurd ⟨a, b, h⟩ hs, fun _ => h⟩), fun h => absurd h (by simp [DoorTurnsKind.turns])⟩
          rcases st with ⟨s1, s2, -⟩ | ⟨s1, s, x, h1, h2, h3, h4, h5, h6⟩
          · -- the robot has a choice
            obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := fun j => DoorTurnsWalkCut (κ j) o) (e := 0) (k := fun x => max (doorCutsLow c x false) (doorCutsLow c x true)) hi' ok
              (made fun x hx => by rw [Nat.cast_zero]; exact ⟨doorCuts_walk_low hs hx o0 not_false, max_le (doorCuts_low_num hs hx _).2 (doorCuts_low_num hs hx _).2⟩)
            refine ⟨_, _, x1, Or.inl ⟨by rw [x2, so, st', zero_add]; exact s1, fun x => doorCuts_walk_step K' P hB hi' fun X => ?_, Or.inr z1⟩⟩
            obtain ⟨b, m, hb⟩ := doorCuts_low_get hs X (x ^^ (l i ^^ r i))
            refine ⟨b, by rw [hm]; exact m, s2 b, hb.le.trans ?_⟩
            cases x ^^ (l i ^^ r i)
            exacts [le_max_left _ _, le_max_right _ _]
          · by_cases all : ∀ a, c.mask a x = true
            · obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := fun j => DoorTurnsWalkCut (κ j) o) (e := 1) (k := fun X => max (X false x) (X true x)) hi' ok
                (made fun y hy => by
                  rw [Nat.cast_one]
                  have f := doorCuts_walk_forced (L := False) hy o0 not_false
                  have le : max (y false x) (y true x) ≤ 2 * fullCutsBand * o := max_le (hy _ _ (all _)).2 (hy _ _ (all _)).2
                  exact ⟨⟨fun a b m => le.trans (f.link a b m), fun s m1 m2 => by have := f.both s m1 m2; linarith, fun h => h.elim⟩, le⟩)
              refine ⟨_, _, x1, Or.inl ⟨by rw [x2, so, st']; omega, fun y => doorCuts_walk_step K' P hB hi' fun X => ⟨x, by rw [hm]; exact all _, h6, ?_⟩, Or.inr z1⟩⟩
              cases y ^^ (l i ^^ r i)
              exacts [le_max_left _ _, le_max_right _ _]
            · -- a cut with three links, to the port with one link
              obtain ⟨u, rfl⟩ := doorCuts_three_of hc all
              obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := fun j => DoorTurnsWalkCut (κ j) o) (e := 0) (k := fun y => y (!u) x) hi' ok
                (made fun y hy => by rw [Nat.cast_zero]; exact ⟨doorCuts_walk_hub hy o0 not_false, (hy _ _ (by simp [DoorCutsKind.mask])).2⟩)
              refine ⟨_, _, x1, Or.inr ⟨by rw [x2, so, st', zero_add]; exact s1, s, (!u) ^^ (l i ^^ r i), by omega, h2, h3, fun j j1 j2 => ?_, Or.inr ⟨i, le_rfl, by omega, by rw [hk]; simp⟩, ?_⟩⟩
              · rcases j1.eq_or_lt with rfl | j1
                · rw [hk]; trivial
                · exact h4 j j1 j2
              · exact doorCuts_walk_step K' P hB hi' fun X => ⟨x, by rw [back, hm]; simp [DoorCutsKind.mask], h6, by rw [back]⟩
  obtain ⟨C, E, ok, st⟩ := claim N 0 (by omega)
  rcases st with ⟨-, -, s3⟩ | ⟨s1, s, x, -, -, -, -, -, h6⟩
  · omega
  · exact ⟨C, E, ok, s1, x, h6⟩

/-- **The round trip through a whole row.**  The cuts without a choice are fewer than the single links and turns, and at most as many as the full cuts and cuts with three links. -/
theorem doorTurns_round (first : (κ 0).ones = 1) (N0 : 0 < N) (hN : p N = q N) (T : DoorTurnsSides N κ false l r) :
    ∃ (C : ℕ → (Bool → Bool → ℝ) → ℝ) (E : ℕ → ℕ), (∀ j, 0 ≤ j → j < N → DoorTurnsRoundCut (κ j) o (E j) (C j)) ∧ ∑ j ∈ Finset.Ico 0 N, E j + 1 ≤ doorTurnsSum DoorTurnsKind.ones N κ 0 + doorTurnsSum DoorTurnsKind.turns N κ 0 ∧
      ∑ j ∈ Finset.Ico 0 N, E j ≤ doorTurnsSum DoorTurnsKind.bigs N κ 0 ∧ ∃ t, ∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R C 0 t x := by
  have claim : ∀ n i, i + n = N → ∃ (C : ℕ → (Bool → Bool → ℝ) → ℝ) (E : ℕ → ℕ), (∀ j, i ≤ j → j < N → DoorTurnsRoundCut (κ j) o (E j) (C j)) ∧ ∑ j ∈ Finset.Ico i N, E j ≤ doorTurnsSum DoorTurnsKind.bigs N κ i ∧
      ((∑ j ∈ Finset.Ico i N, E j ≤ doorTurnsSum DoorTurnsKind.ones N κ i + doorTurnsSum DoorTurnsKind.turns N κ i ∧ (∀ t x, DoorCutsRoundTail G B lo hi N S p q l r F R C i t x) ∧ (i = N ∨ (κ i).ones = 0)) ∨
        (∑ j ∈ Finset.Ico i N, E j + 1 ≤ doorTurnsSum DoorTurnsKind.ones N κ i + doorTurnsSum DoorTurnsKind.turns N κ i ∧ ∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R C i (l i) x)) := by
    intro n
    induction n with
    | zero =>
      rintro i rfl
      refine ⟨fun _ _ => 0, fun _ => 0, fun j h1 h2 => by omega, by simp, Or.inl ⟨by simp, fun t x => ?_, Or.inl rfl⟩⟩
      have h := doorCuts_go (l := l) (r := r) P hB (Nat.le_add_right i 0) x
      simp only [Nat.add_zero] at *
      unfold DoorCutsRoundTail
      rw [doorInner_tail_last]
      rw [← hN, doorInner_port_self, doorInner_port_self] at *
      exact h.mono (fun _ h => h) subset_rfl fun w _ => by simp [doorCutsRest]
    | succ n ih =>
      intro i hin
      have hi' : i < N := by omega
      obtain ⟨C, E, ok, few, st⟩ := ih (i + 1) (by omega)
      obtain ⟨t1, t2, t3, t4⟩ := T i hi'
      have so := doorTurns_sum_step (κ := κ) DoorTurnsKind.ones hi'
      have st' := doorTurns_sum_step (κ := κ) DoorTurnsKind.turns hi'
      have sb := doorTurns_sum_step (κ := κ) DoorTurnsKind.bigs hi'
      have types : ∀ t : Bool, t = (l i ^^ r i) ∨ t = !(l i ^^ r i) := fun t => by cases t <;> cases l i <;> cases r i <;> simp
      have some : (∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R C (i + 1) (l (i + 1)) x) ∧ ∑ j ∈ Finset.Ico (i + 1) N, E j ≤ doorTurnsSum DoorTurnsKind.ones N κ (i + 1) + doorTurnsSum DoorTurnsKind.turns N κ (i + 1) := by
        rcases st with ⟨s1, s2, -⟩ | ⟨s1, s2⟩
        · exact ⟨s2 _, s1⟩
        · exact ⟨s2, by omega⟩
      cases hk : κ i with
      | into v =>
        rw [hk] at so st' sb
        have e := t3 v hk
        rw [Bool.false_and] at e
        obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := fun j => DoorTurnsRoundCut (κ j) o) (e := 0) (k := fun x => doorTurnsPay o (x false v) (x true v)) hi' ok (by rw [hk]; exact ⟨fun c h => (by cases h), fun _ => ⟨rfl, fun _ => rfl⟩⟩)
        obtain ⟨g1, g2⟩ := some
        rw [e] at g1
        exact ⟨_, _, x1, by rw [x2, sb]; omega, Or.inl ⟨by rw [x2, so, st']; omega, fun t x => doorTurns_round_into K P hB o0 hi' hk (g1 v) t x, Or.inr rfl⟩⟩
      | out u =>
        rw [hk] at so st' sb
        have e := t4 u hk
        rw [Bool.false_and] at e
        obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := fun j => DoorTurnsRoundCut (κ j) o) (e := 0) (k := fun x => doorTurnsPay o (x u false) (x u true)) hi' ok (by rw [hk]; exact ⟨fun c h => (by cases h), fun _ => ⟨rfl, fun _ => rfl⟩⟩)
        obtain ⟨g1, g2⟩ := some
        refine ⟨_, _, x1, by rw [x2, sb]; omega, Or.inr ⟨by rw [x2, so, st']; simp only [DoorTurnsKind.ones, DoorTurnsKind.turns]; omega, fun x => ?_⟩⟩
        have := doorTurns_round_out K P hB o0 hi' hk g1 x
        rwa [e, Bool.xor_false] at this
      | cut c =>
        rw [hk] at so st' sb
        have K' := K.pick false
        have hm : ∀ a b, ((fun i => (κ i).pick false) i).mask a b = c.mask a b := fun a b => by simp only [hk]; rfl
        by_cases hs : c.Solo
        · obtain ⟨a, b, rfl⟩ := hs
          obtain ⟨e1, e2⟩ := t1 a b hk
          rw [Bool.false_and] at e1 e2
          obtain ⟨g1, g2⟩ := some
          rw [e2] at g1
          obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := fun j => DoorTurnsRoundCut (κ j) o) (e := 0) (k := fun x => 2 * x a b) hi' ok (by rw [hk]; exact ⟨fun c h => (by cases h; exact ⟨fun a' b' h => (by cases h; exact ⟨rfl, fun _ => rfl⟩), fun h => absurd ⟨a, b, rfl⟩ h⟩), fun h => absurd h (by simp [DoorTurnsKind.turns])⟩)
          refine ⟨_, _, x1, by rw [x2, sb]; omega, Or.inr ⟨by rw [x2, so, st']; simp only [DoorTurnsKind.ones, DoorTurnsKind.turns]; omega, fun x => ?_⟩⟩
          have m : ((fun i => (κ i).pick false) i).mask a b = true := by rw [hm]; simp [DoorCutsKind.mask]
          have := doorCuts_round_step_at K' P hB hi' m m (by rw [Bool.xor_self]; exact g1 b) (k := fun x => 2 * x a b) (fun X => by linarith) x
          rwa [e1, Bool.xor_false] at this
        · -- with a choice of the port behind the cut
          have z1 : (DoorTurnsKind.cut c).ones = 0 := by rcases (doorCuts_kinds c).resolve_left hs with rfl | rfl | ⟨u, v, rfl⟩ <;> rfl
          have z2 : (DoorTurnsKind.cut c).turns = 0 := rfl
          rw [z1, zero_add] at so
          rw [z2, zero_add] at st'
          have hck : (fun i => (κ i).pick false) i = c := by simp only [hk]; rfl
          have hs' : ¬ ((fun i => (κ i).pick false) i).Solo := by rw [hck]; exact hs
          have made : ∀ {e : ℕ} {k : (Bool → Bool → ℝ) → ℝ}, (∀ x, DoorCutsNum c o x → DoorCutsRoundOk c False o e (k x) x) → DoorTurnsRoundCut (κ i) o e k := fun h => by
            rw [hk]; exact ⟨fun c' h' => (by cases h'; exact ⟨fun a b h => absurd ⟨a, b, h⟩ hs, fun _ => h⟩), fun h => absurd h (by simp [DoorTurnsKind.turns])⟩
          have free : DoorTurnsRoundCut (κ i) o 0 (doorCutsPay c o) := made fun x hx => doorCuts_pay_ok hs hx o0 (Nat.cast_nonneg _) fun h => h.elim
          have low : ∀ {k : (Bool → Bool → ℝ) → ℝ}, (∀ X, doorCutsPay c o X ≤ k X) → (∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R C (i + 1) false x) → ∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R (Function.update C i k) i (l i ^^ r i) x := fun hk h x =>
            doorCuts_round_step_low K' P hB o0 hi' hs' h (fun X => by rw [show (κ i).pick false = c from hck]; exact (le_max_left _ _).trans (hk X)) x
          have sum : ∀ (X : Bool → Bool → ℝ) (a : Bool), doorCutsLow c X a + doorCutsLow c X (!a) ≤ doorCutsPay c o X := fun X a => by
            refine le_trans (le_of_eq ?_) (le_max_right _ _)
            cases a
            exacts [rfl, add_comm _ _]
          rcases st with ⟨s1, s2, -⟩ | ⟨s1, s2⟩
          · obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := fun j => DoorTurnsRoundCut (κ j) o) (e := 0) hi' ok free
            refine ⟨_, _, x1, by rw [x2, sb]; omega, Or.inl ⟨by rw [x2, so, st', zero_add]; exact s1, fun t x => ?_, Or.inr z1⟩⟩
            rcases types t with rfl | rfl
            · exact low (fun _ => le_rfl) (s2 _) x
            · refine doorCuts_round_step_two K' P hB hi' (fun X a => ?_) x
              obtain ⟨b, m, hb⟩ := doorCuts_low_get hs X a
              obtain ⟨b', m', hb'⟩ := doorCuts_low_get hs X !a
              exact ⟨b, b', by rw [hm]; exact m, by rw [hm]; exact m', s2 _ _, by rw [hb, hb']; exact sum X a⟩
          · rcases (doorCuts_kinds c).resolve_left hs with rfl | hc
            · obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := fun j => DoorTurnsRoundCut (κ j) o) (e := 0) hi' ok free
              refine ⟨_, _, x1, by rw [x2, sb]; omega, Or.inr ⟨by rw [x2, so, st', zero_add]; exact s1, ?_⟩⟩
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
              have big : (DoorTurnsKind.cut c).bigs = 1 := by rcases hc with rfl | ⟨u, v, rfl⟩ <;> rfl
              rw [big] at sb
              have row : ∃ a, c.mask a false = true ∧ c.mask a true = true := by
                rcases hc with rfl | ⟨u, v, rfl⟩
                · exact ⟨false, rfl, rfl⟩
                · exact ⟨!u, by simp [DoorCutsKind.mask], by simp [DoorCutsKind.mask]⟩
              have col : ∃ b, c.mask false b = true ∧ c.mask true b = true := by
                rcases hc with rfl | ⟨u, v, rfl⟩
                · exact ⟨false, rfl, rfl⟩
                · exact ⟨!v, by simp [DoorCutsKind.mask], by simp [DoorCutsKind.mask]⟩
              obtain ⟨k, h0, h1, h2⟩ : ∃ k : (Bool → Bool → ℝ) → ℝ, (∀ x, DoorCutsNum c o x → DoorCutsRoundOk c False o 1 (k x) x) ∧ (∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R (Function.update C i k) i (l i ^^ r i) x) ∧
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
              obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := fun j => DoorTurnsRoundCut (κ j) o) (e := 1) (k := k) hi' ok (made fun x hx => by rw [Nat.cast_one]; exact h0 x hx)
              refine ⟨_, _, x1, by rw [x2, sb]; omega, Or.inl ⟨by rw [x2, so, st']; omega, fun t x => ?_, Or.inr z1⟩⟩
              rcases types t with rfl | rfl
              exacts [h1 x, h2 x]
  obtain ⟨C, E, ok, few, st⟩ := claim N 0 (by omega)
  rcases st with ⟨-, -, s3⟩ | ⟨s1, s2⟩
  · omega
  · exact ⟨C, E, ok, s1, few, _, s2⟩

end Row

/-- **All plans of a row**: a walk from each end, and a round trip from each end.  The prices of the cuts may depend on the end. -/
theorem doorTurns_plans {l' r' : ℕ → Bool} (K : DoorTurnsLinks G lo hi N p q o κ) (Z : DoorTurnsClear N κ) (first : (κ 0).ones = 1) (last : (κ (N - 1)).ones = 1) (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (o0 : 0 < o)
    (N0 : 0 < N) (h0 : p 0 = q 0) (hN : p N = q N) (T : DoorTurnsSides N κ true l r) (T' : DoorTurnsSides N κ false l' r') :
    ∀ a : Bool, (∃ (C : ℕ → (Bool → Bool → ℝ) → ℝ) (E : ℕ → ℕ), (∀ j < N, DoorTurnsWalkCut (κ j) o (E j) (C j)) ∧ ∑ j ∈ Finset.range N, E j + 1 ≤ doorTurnsSum DoorTurnsKind.ones N κ 0 + doorTurnsSum DoorTurnsKind.turns N κ 0 ∧
        ∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (bif a then p N else p 0) (bif a then p 0 else p N) (growthNodes N S) (doorCutsRest N p q l r F R C 0)) ∧
      ∃ (C : ℕ → (Bool → Bool → ℝ) → ℝ) (E : ℕ → ℕ), (∀ j < N, DoorTurnsRoundCut (κ j) o (E j) (C j)) ∧ (∑ j ∈ Finset.range N, E j + 1 ≤ doorTurnsSum DoorTurnsKind.ones N κ 0 + doorTurnsSum DoorTurnsKind.turns N κ 0 ∧ ∑ j ∈ Finset.range N, E j ≤ doorTurnsSum DoorTurnsKind.bigs N κ 0) ∧
        ∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (bif a then p N else p 0) (bif a then p N else p 0) (growthNodes N S) (doorCutsRest N p q l' r' F R C 0) := by
  have wide : ∀ {B : Finset V} {a b : V} {C : (Sym2 V → ℝ) → ℝ}, growthNodes N S ⊆ B → GrowthPlan G (growthNodes N S) (GrowthOk G (growthNodes N S) lo hi) a b (growthNodes N S) C → GrowthPlan G B (GrowthOk G B lo hi) a b (growthNodes N S) C :=
    fun {B a b C} hB h => fullCuts_plan_sub h (fun x y hxy => ⟨hxy.1, hB hxy.2.1, hB hxy.2.2⟩) hB fun w hw x y hxy => hw x y ⟨hxy.1, hB hxy.2.1, hB hxy.2.2⟩
  have port0 : ∀ x, doorInnerPort (p 0) (q 0) x = p 0 := fun x => by rw [← h0, doorInner_port_self]
  have portN : ∀ x, doorInnerPort (p N) (q N) x = p N := fun x => by rw [← hN, doorInner_port_self]
  rintro (_ | _)
  · obtain ⟨C, E, c1, c2, x, c3⟩ := doorTurns_walk K P subset_rfl o0 Z first last N0 hN T
    obtain ⟨C', E', d1, d2, d2', t, d3⟩ := doorTurns_round K P subset_rfl o0 first N0 hN T'
    have d3 := d3 false
    unfold DoorCutsWalkTail at c3
    unfold DoorCutsRoundTail at d3
    rw [port0, doorInner_tail_zero] at c3
    rw [port0, port0, doorInner_tail_zero] at d3
    rw [← Finset.range_eq_Ico] at c2 d2 d2'
    exact ⟨⟨C, E, fun j hj => c1 j (Nat.zero_le _) hj, c2, fun B hB => wide hB c3⟩, C', E', fun j hj => d1 j (Nat.zero_le _) hj, ⟨d2, d2'⟩, fun B hB => wide hB d3⟩
  · have nodes := firstLinks_nodes_rev N S
    have P' : ∀ i ≤ N, DoorInnerCosts G lo hi (S (N - i)) (p (N - i)) (q (N - i)) (H (N - i)) (g (N - i)) (Q (N - i)) (F (N - i)) (R (N - i)) := fun i _ => P (N - i) (by omega)
    have first' : (doorTurnsBack N κ 0).ones = 1 := by unfold doorTurnsBack; rw [(doorTurns_rev_counts _).1]; exact last
    have last' : (doorTurnsBack N κ (N - 1)).ones = 1 := by unfold doorTurnsBack; rw [(doorTurns_rev_counts _).1, Nat.sub_self]; exact first
    obtain ⟨C, E, c1, c2, x, c3⟩ := doorTurns_walk K.rev P' (B := growthNodes N S) nodes.le o0 Z.rev first' last' N0 (by simpa using h0) T.rev
    obtain ⟨C', E', d1, d2, d2', t, d3⟩ := doorTurns_round K.rev P' (B := growthNodes N S) nodes.le o0 first' N0 (by simpa using h0) T'.rev
    have d3 := d3 false
    unfold DoorCutsWalkTail at c3
    unfold DoorCutsRoundTail at d3
    simp only [Nat.sub_zero, Nat.sub_self] at c3 d3
    rw [portN, doorInner_tail_zero, nodes] at c3
    rw [portN, portN, doorInner_tail_zero, nodes] at d3
    rw [← Finset.range_eq_Ico, doorTurns_sum_rev _ fun k => (doorTurns_rev_counts k).1, doorTurns_sum_rev _ fun k => (doorTurns_rev_counts k).2.1] at c2 d2
    rw [← Finset.range_eq_Ico, doorTurns_sum_rev _ fun k => (doorTurns_rev_counts k).2.2] at d2'
    have back : ∀ {j}, j < N → doorTurnsBack N κ (N - 1 - j) = (κ j).rev := fun hj => by unfold doorTurnsBack; congr 2; omega
    refine ⟨⟨fun j x => C (N - 1 - j) fun a b => x b a, fun j => E (N - 1 - j), fun j hj => ?_, by rwa [Finset.sum_range_reflect], fun B hB => wide hB (c3.mono (fun _ h => h) subset_rfl fun w _ => (doorCuts_rest_rev w).le)⟩,
      fun j x => C' (N - 1 - j) fun a b => x b a, fun j => E' (N - 1 - j), fun j hj => ?_, ⟨by rwa [Finset.sum_range_reflect], by rwa [Finset.sum_range_reflect]⟩, fun B hB => wide hB (d3.mono (fun _ h => h) subset_rfl fun w _ => (doorCuts_rest_rev w).le)⟩
    · have := c1 (N - 1 - j) (Nat.zero_le _) (by omega)
      rw [back hj] at this
      exact this.rev
    · have := d1 (N - 1 - j) (Nat.zero_le _) (by omega)
      rw [back hj] at this
      exact this.rev

end Plans

/-! ## Offline: what a tour leaves in the cuts and parts -/

section Offline

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ} {o H' : ℝ} {k : ℕ → MissKind} {κ : ℕ → DoorTurnsKind}
  {μ : Sym2 V → ℕ} {w : Sym2 V → ℝ}

/-- **No other links**: as `DoorCutsThin`, and a turn has only its two links. -/
structure DoorTurnsThin (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (κ : ℕ → DoorTurnsKind) : Prop where
  thin : DoorCutsThin G N p q fun i => (κ i).wide
  turn : ∀ i < N, (κ i).turns = 1 → ∀ a b, G.Adj (doorInnerPort (p i) (q i) a) (doorInnerPort (p (i + 1)) (q (i + 1)) b) → (κ i).mask a b = true

omit [DecidableEq V] in
theorem doorTurns_wide_open {κ : DoorTurnsKind} (h : κ.turns = 1) : ¬ κ.wide.Solo := by
  cases κ
  · exact absurd h (by simp [DoorTurnsKind.turns])
  all_goals exact doorCuts_not_solo (Or.inr (Or.inl rfl))

omit [DecidableEq V] in
/-- The passages of a turn, in the names of its two links. -/
theorem doorTurns_turn_two {κ : DoorTurnsKind} {n : Bool → Bool → ℕ} {x : Bool → Bool → ℝ} (h : κ.turns = 1) (hn : ∀ a b, n a b ≠ 0 → κ.mask a b = true) :
    ∃ m m' : ℕ, doorCutsCap o n = doorInnerCap o m m' ∧ doorCutsAll n = m + m' ∧ doorCutsOver n x = m * κ.leg x false + m' * κ.leg x true := by
  have z : ∀ a b, κ.mask a b = false → n a b = 0 := fun a b m => by_contra fun h => by rw [hn a b h] at m; cases m
  rcases κ with c | v | u
  · exact absurd h (by simp [DoorTurnsKind.turns])
  · refine ⟨n false v, n true v, ?_⟩
    have z1 := z false (!v) (by cases v <;> rfl)
    have z2 := z true (!v) (by cases v <;> rfl)
    cases v <;> simp only [Bool.not_false, Bool.not_true] at z1 z2 <;> simp [doorCutsCap, doorCutsAll, doorCutsOver, DoorTurnsKind.leg, doorInnerCap, z1, z2]
  · refine ⟨n u false, n u true, ?_⟩
    have z1 := z (!u) false (by cases u <;> rfl)
    have z2 := z (!u) true (by cases u <;> rfl)
    cases u <;> simp only [Bool.not_false, Bool.not_true] at z1 z2 <;> simp [doorCutsCap, doorCutsAll, doorCutsOver, DoorTurnsKind.leg, doorInnerCap, z1, z2]

variable (C : ClosedRun G lo N S p q H (fun _ => o) k H' μ) (T : DoorTurnsThin G N p q κ)

include C T

/-- The passages of cut `i` follow its links. -/
theorem doorTurns_used {i : ℕ} (hi' : i < N) (ht : (κ i).turns = 1) (a b : Bool) (h : doorCutsN p q μ i a b ≠ 0) : (κ i).mask a b = true :=
  T.turn i hi' ht a b (C.link (Nat.lt_succ_self i) hi' (doorInner_member C hi'.le a) (doorInner_member C hi' b) h).2.1

/-- **The sides of a tour at the turns**: only the port with both links can have an odd number of passages. -/
theorem doorTurns_sides {l r : ℕ → Bool} (h : DoorCutsSides N (fun i => (κ i).wide) (decide (Odd (closedDeg (growthNodes N S) μ (p 0)))) l r)
    (odd : ∀ i < N, ¬ ((fun i => (κ i).wide) i).Solo → r i = decide (Odd (closedOut S μ i (q i))) ∧ l (i + 1) = decide (Odd (closedInn S μ i (q (i + 1))))) :
    DoorTurnsSides N κ (decide (Odd (closedDeg (growthNodes N S) μ (p 0)))) l r := by
  intro i hi'
  have par : Odd (closedBetween μ (S i) (S (i + 1))) ↔ Odd (closedDeg (growthNodes N S) μ (p 0)) := by
    rw [← Nat.not_even_iff_odd, C.parity hi', Nat.not_even_iff_odd]
  refine ⟨fun a b hk => (h i hi').1 a b (by simp only [hk]; rfl), fun hk => (h i hi').2 (by simp only [hk]; rfl), fun v hk => ?_, fun u hk => ?_⟩
  · have ht : (κ i).turns = 1 := by rw [hk]; rfl
    have hs := doorTurns_wide_open ht
    obtain ⟨⟨-, h2⟩, e1, -, -⟩ := doorCuts_open C T.thin hi' hs fun _ => 0
    have z : ∀ a, doorCutsN p q μ i a (!v) = 0 := fun a => by_contra fun h' => by have := doorTurns_used C T hi' ht _ _ h'; rw [hk] at this; cases v <;> simp [DoorTurnsKind.mask] at this
    have z1 := z false
    have z2 := z true
    rw [(odd i hi' hs).2, show closedInn S μ i (q (i + 1)) = _ from h2 true]
    rw [e1] at par
    unfold doorCutsAll at par
    cases v <;> simp only [Bool.not_false, Bool.not_true] at z1 z2
    · simp [z1, z2]
    · rw [z1, z2, zero_add, add_zero] at par
      simp [par]
  · have ht : (κ i).turns = 1 := by rw [hk]; rfl
    have hs := doorTurns_wide_open ht
    obtain ⟨⟨h1, -⟩, e1, -, -⟩ := doorCuts_open C T.thin hi' hs fun _ => 0
    have z : ∀ b, doorCutsN p q μ i (!u) b = 0 := fun b => by_contra fun h' => by have := doorTurns_used C T hi' ht _ _ h'; rw [hk] at this; cases u <;> simp [DoorTurnsKind.mask] at this
    have z1 := z false
    have z2 := z true
    rw [(odd i hi' hs).1, show closedOut S μ i (q i) = _ from h1 true]
    rw [e1] at par
    unfold doorCutsAll at par
    cases u <;> simp only [Bool.not_false, Bool.not_true] at z1 z2
    · simp [z1, z2]
    · rw [z1, z2, zero_add, zero_add] at par
      simp [par]

/-- **One cut, for a tour that walks.** -/
theorem doorTurns_one_odd {i e e' : ℕ} {c t : (Bool → Bool → ℝ) → ℝ} (o0 : 0 < o) (hi' : i < N) (hx : DoorTurnsNum (κ i) o (doorCutsX p q i w)) (W : DoorTurnsWalkCut (κ i) o e c) (Y : DoorTurnsRoundCut (κ i) o e' t) (h : Odd (closedDeg (growthNodes N S) μ (p 0))) :
    c (doorCutsX p q i w) + doorCutsSave o S p q μ i + (κ i).ones * o ≤ 2 * closedOver S μ w i + 4 / 10000000000 * o ∧
      t (doorCutsX p q i w) + doorCutsSave o S p q μ i + (κ i).ones * o ≤ 2 * closedOver S μ w i + o + e' * o + 4 / 10000000000 * o := by
  have h : Odd (closedBetween μ (S i) (S (i + 1))) := by rw [← Nat.not_even_iff_odd] at h ⊢; exact fun h' => h ((C.parity hi').1 h')
  by_cases ht : (κ i).turns = 1
  · have hs := doorTurns_wide_open ht
    obtain ⟨-, e1, e2, -⟩ := doorCuts_open C T.thin hi' hs w
    obtain ⟨m, m', a1, a2, a3⟩ := doorTurns_turn_two (o := o) (x := doorCutsX p q i w) ht (doorTurns_used C T hi' ht)
    rw [e1, a2] at h
    obtain ⟨u1, u2⟩ := doorTurns_turn_odd o0 (doorTurns_leg_num ht hx false) (doorTurns_leg_num ht hx true) h
    have z : (κ i).ones = 0 := by cases hk : κ i <;> rw [hk] at ht <;> first | rfl | exact absurd ht (by simp [DoorTurnsKind.turns])
    rw [doorCuts_save_open C T.thin hi' hs, e2, a1, a3, (W.2 ht).2, (Y.2 ht).2, (Y.2 ht).1, z]
    push_cast
    constructor <;> linarith
  · obtain ⟨d, hk⟩ : ∃ d, κ i = .cut d := by cases hk : κ i <;> rw [hk] at ht <;> first | exact ⟨_, rfl⟩ | exact absurd rfl ht
    have hw : (fun i => (κ i).wide) i = d := by simp only [hk]; rfl
    by_cases solo : d.Solo
    · obtain ⟨a, b, rfl⟩ := solo
      obtain ⟨n1, n2⟩ := hx a b (by rw [hk]; simp [DoorTurnsKind.mask, DoorCutsKind.mask])
      obtain ⟨u1, u2⟩ := (doorInner_single_num o0 n1 n2).1 h
      have z : (κ i).ones = 1 := by rw [hk]; rfl
      have w1 := (W.1 _ hk).1 a b rfl
      have y1 := (Y.1 _ hk).1 a b rfl
      rw [doorCuts_save_solo C T.thin hi' ⟨a, b, hw⟩, (doorCuts_solo C T.thin hi' hw w).2.2, w1.2, y1.2, y1.1, z]
      push_cast
      constructor <;> linarith
    · have hs : ¬ ((fun i => (κ i).wide) i).Solo := by rw [hw]; exact solo
      obtain ⟨-, e1, e2, m⟩ := doorCuts_open C T.thin hi' hs w
      have m : ∀ a b, doorCutsN p q μ i a b ≠ 0 → d.mask a b = true := fun a b h => by have := m a b h; simp only [hk] at this; exact this
      have hx : DoorCutsNum d o (doorCutsX p q i w) := fun a b m => hx a b (by rw [hk]; exact m)
      rw [e1] at h
      obtain ⟨a, b, m', hab⟩ := doorCuts_odd hx o0 m h
      have z : (κ i).ones = 0 := by
        rw [hk]
        cases d
        case one a b => exact absurd ⟨a, b, rfl⟩ solo
        all_goals rfl
      have w1 := ((W.1 _ hk).2 solo _ hx).2
      have y1 := ((Y.1 _ hk).2 solo _ hx).link a b m'
      have := (hx a b m').1
      unfold fullCutsBand at w1
      rw [doorCuts_save_open C T.thin hi' hs, e2, z]
      push_cast
      constructor <;> linarith

open Classical in
/-- **One cut, for a closed tour**, or for two closed tours that leave the cut out. -/
theorem doorTurns_one_even {i e e' : ℕ} {c t : (Bool → Bool → ℝ) → ℝ} (o0 : 0 < o) (hi' : i < N) (hx : DoorTurnsNum (κ i) o (doorCutsX p q i w)) (W : DoorTurnsWalkCut (κ i) o e c) (Y : DoorTurnsRoundCut (κ i) o e' t) (h : Even (closedDeg (growthNodes N S) μ (p 0))) :
    c (doorCutsX p q i w) + doorCutsSave o S p q μ i + o + 2 * ((κ i).ones * o) + (κ i).turns * o ≤ 2 * closedOver S μ w i + e * o + 4 / 10000000000 * o + (if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0) ∧
      t (doorCutsX p q i w) + doorCutsSave o S p q μ i + 2 * ((κ i).ones * o) + (κ i).turns * o ≤ 2 * closedOver S μ w i + e' * o + 4 / 10000000000 * o + (if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0) := by
  have h := (C.parity hi').2 h
  by_cases ht : (κ i).turns = 1
  · have hs := doorTurns_wide_open ht
    obtain ⟨-, e1, e2, -⟩ := doorCuts_open C T.thin hi' hs w
    obtain ⟨m, m', a1, a2, a3⟩ := doorTurns_turn_two (o := o) (x := doorCutsX p q i w) ht (doorTurns_used C T hi' ht)
    rw [e1, a2] at h
    obtain ⟨u1, u2⟩ := doorTurns_turn_even o0 (doorTurns_leg_num ht hx false) (doorTurns_leg_num ht hx true) h
    have z : (κ i).ones = 0 := by cases hk : κ i <;> rw [hk] at ht <;> first | rfl | exact absurd ht (by simp [DoorTurnsKind.turns])
    rw [doorCuts_save_open C T.thin hi' hs, e1, e2, a1, a2, a3, (W.2 ht).2, (Y.2 ht).2, (W.2 ht).1, (Y.2 ht).1, z, ht]
    push_cast
    constructor <;> linarith
  · obtain ⟨d, hk⟩ : ∃ d, κ i = .cut d := by cases hk : κ i <;> rw [hk] at ht <;> first | exact ⟨_, rfl⟩ | exact absurd rfl ht
    have hw : (fun i => (κ i).wide) i = d := by simp only [hk]; rfl
    have zt : (κ i).turns = 0 := by rw [hk]; rfl
    by_cases solo : d.Solo
    · obtain ⟨a, b, rfl⟩ := solo
      obtain ⟨n1, n2⟩ := hx a b (by rw [hk]; simp [DoorTurnsKind.mask, DoorCutsKind.mask])
      obtain ⟨u1, u2⟩ := (doorInner_single_num o0 n1 n2).2 h
      have z : (κ i).ones = 1 := by rw [hk]; rfl
      have w1 := (W.1 _ hk).1 a b rfl
      have y1 := (Y.1 _ hk).1 a b rfl
      rw [doorCuts_save_solo C T.thin hi' ⟨a, b, hw⟩, (doorCuts_solo C T.thin hi' hw w).2.2, w1.2, w1.1, y1.2, y1.1, z, zt]
      push_cast
      constructor <;> linarith
    · have hs : ¬ ((fun i => (κ i).wide) i).Solo := by rw [hw]; exact solo
      obtain ⟨-, e1, e2, m⟩ := doorCuts_open C T.thin hi' hs w
      have m : ∀ a b, doorCutsN p q μ i a b ≠ 0 → d.mask a b = true := fun a b h => by have := m a b h; simp only [hk] at this; exact this
      have hx : DoorCutsNum d o (doorCutsX p q i w) := fun a b m => hx a b (by rw [hk]; exact m)
      rw [e1] at h
      have z : (κ i).ones = 0 := by
        rw [hk]
        cases d
        case one a b => exact absurd ⟨a, b, rfl⟩ solo
        all_goals rfl
      obtain ⟨a, b⟩ := doorCuts_cut_even hx o0 m h ((W.1 _ hk).2 solo _ hx).1 ((Y.1 _ hk).2 solo _ hx) (by obtain ⟨b, m, -⟩ := doorCuts_low_get solo (fun _ _ => 0) false; exact ⟨_, _, m⟩)
      rw [doorCuts_save_open C T.thin hi' hs, e1, e2, z, zt]
      push_cast
      constructor <;> linarith

end Offline

/-! ## A row is a part -/

section Rows

variable {V : Type} {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ} {o H' : ℝ} {k : ℕ → MissKind} {κ : ℕ → DoorTurnsKind}

/-- **A row of parts is a part**: a single link at both ends, and between them single links, pairs, full cuts, cuts with three links and turns, at most `5 · 10^8` cuts in all.  No run forces a missing link (`DoorTurnsClear`), and there are fewer turns than single links or at most `2 s - 2` full cuts and cuts with three links, `s` the number of single links.
The next cut weighs at least `2 (1 + 10^-10) o`. -/
theorem doorTurns_row [DecidableEq V] (E : MissFrame G lo N S p q H (fun _ => o) k H') (K : DoorTurnsLinks G lo hi N p q o κ) (T : DoorTurnsThin G N p q κ) (Z : DoorTurnsClear N κ) (first : (κ 0).ones = 1) (last : (κ (N - 1)).ones = 1)
    (count : doorTurnsSum DoorTurnsKind.turns N κ 0 + 1 ≤ doorTurnsSum DoorTurnsKind.ones N κ 0 ∨ doorTurnsSum DoorTurnsKind.bigs N κ 0 + 2 ≤ 2 * doorTurnsSum DoorTurnsKind.ones N κ 0)
    (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (N2 : 2 ≤ N) (hN : N ≤ 5 * 10 ^ 8) (hne : ∀ i, 0 < i → i < N → p i ≠ q i) (hQ : Q 0 = 0 ∧ Q N = 0) (grow : 2 * fullCutsBand * o ≤ H') :
    ∃ g' Q' F' R', DoorInnerCosts G lo hi (growthNodes N S) (p 0) (p N) H' g' Q' F' R' := by
  classical
  have o0 : 0 < o := E.pos 0 E.some
  have hN' : (N : ℝ) ≤ 500000000 := by exact_mod_cast hN
  have mem : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi' => ⟨(P i hi').memp, (P i hi').memq⟩
  obtain ⟨l, r, s1, b1⟩ := doorTurns_best N κ true (fun l r => doorInnerAim N Q l r) fun l r l' r' h => doorCuts_aim_congr h
  obtain ⟨l', r', s2, b2⟩ := doorTurns_best N κ false (fun l r => doorInnerAim N Q l r) fun l r l' r' h => doorCuts_aim_congr h
  have plans := doorTurns_plans K Z first last P o0 E.some E.first E.last s1 s2
  obtain ⟨⟨C₁, E₁, c1, c2, c3⟩, C₂, E₂, d1, d2, d3⟩ := plans false
  obtain ⟨⟨C₃, E₃, c4, c5, c6⟩, C₄, E₄, d4, d5, d6⟩ := plans true
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = doorTurnsSum DoorTurnsKind.ones N κ 0 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = doorTurnsSum DoorTurnsKind.turns N κ 0 := ⟨_, rfl⟩
  have S2 : (2 : ℝ) ≤ s := by
    have := Finset.sum_le_sum_of_subset (s := {0, N - 1}) (t := Finset.Ico 0 N) (f := fun i => (κ i).ones) (fun i hi' => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi'; exact Finset.mem_Ico.2 (by omega))
    rw [Finset.sum_pair (by omega), first, last] at this
    rw [hs]; exact_mod_cast this
  have SN : s ≤ N := by
    have : doorTurnsSum DoorTurnsKind.ones N κ 0 ≤ N := by
      unfold doorTurnsSum
      refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
      unfold DoorTurnsKind.ones
      split <;> omega
    rw [hs]; exact_mod_cast this
  have cs : ∑ i ∈ Finset.range N, ((κ i).ones : ℝ) = s := by rw [hs]; unfold doorTurnsSum; rw [Finset.range_eq_Ico]; push_cast; rfl
  have cu : ∑ i ∈ Finset.range N, ((κ i).turns : ℝ) = u := by rw [hu]; unfold doorTurnsSum; rw [Finset.range_eq_Ico]; push_cast; rfl
  have num : ∀ w, GrowthOk G (growthNodes N S) lo hi w → ∀ i < N, DoorTurnsNum (κ i) o (doorCutsX p q i w) := fun w hw i hi' => doorTurns_known K P subset_rfl hi' hw
  have small : (N : ℝ) * (4 / 10000000000 * o) ≤ 2 / 10 * o := by nlinarith
  have small' : (N : ℝ) * (1 / 10000000000 * o) ≤ 1 / 20 * o := by nlinarith
  have No : (N : ℝ) * o ≤ 500000000 * o := mul_le_mul_of_nonneg_right hN' o0.le
  have h2 : 2 * o ≤ H' := (doorWalks_band o0).1.trans grow
  have g0 : 0 ≤ ∑ i ∈ Finset.range (N + 1), g i := Finset.sum_nonneg fun i hi' => (P i (by have := Finset.mem_range.1 hi'; omega)).posg
  have so : 2 * o ≤ s * o := mul_le_mul_of_nonneg_right S2 o0.le
  have sN : s * o ≤ N * o := mul_le_mul_of_nonneg_right SN o0.le
  have few : ∀ {E : ℕ → ℕ}, ∑ j ∈ Finset.range N, E j + 1 ≤ doorTurnsSum DoorTurnsKind.ones N κ 0 + doorTurnsSum DoorTurnsKind.turns N κ 0 → (∑ j ∈ Finset.range N, (E j : ℝ)) * o ≤ s * o + u * o - o := fun {E} h => by
    have : (∑ j ∈ Finset.range N, (E j : ℝ)) + 1 ≤ s + u := by rw [hs, hu]; exact_mod_cast h
    nlinarith
  have few' : ∀ {E : ℕ → ℕ}, (∑ j ∈ Finset.range N, E j + 1 ≤ doorTurnsSum DoorTurnsKind.ones N κ 0 + doorTurnsSum DoorTurnsKind.turns N κ 0 ∧ ∑ j ∈ Finset.range N, E j ≤ doorTurnsSum DoorTurnsKind.bigs N κ 0) → (∑ j ∈ Finset.range N, (E j : ℝ)) * o ≤ 2 * (s * o) - 2 * o := fun {E} h => by
    have : (∑ j ∈ Finset.range N, (E j : ℝ)) + 2 ≤ 2 * s := by rw [hs]; exact_mod_cast (show ∑ j ∈ Finset.range N, E j + 2 ≤ 2 * doorTurnsSum DoorTurnsKind.ones N κ 0 by omega)
    nlinarith
  -- each pair of a walk and a round trip
  have main : ∀ {C C' : ℕ → (Bool → Bool → ℝ) → ℝ} {E₁ E₂ : ℕ → ℕ}, (∀ j < N, DoorTurnsWalkCut (κ j) o (E₁ j) (C j)) → (∑ j ∈ Finset.range N, (E₁ j : ℝ)) * o ≤ s * o + u * o - o →
      (∀ j < N, DoorTurnsRoundCut (κ j) o (E₂ j) (C' j)) → (∑ j ∈ Finset.range N, (E₂ j : ℝ)) * o ≤ s * o + u * o - o → (∑ j ∈ Finset.range N, (E₂ j : ℝ)) * o ≤ 2 * (s * o) - 2 * o → ∀ w, GrowthOk G (growthNodes N S) lo hi w →
      (doorCutsRest N p q l r F R C 0 w ≤ 100000000000 * (∑ i ∈ Finset.range (N + 1), g i + o / 10) ∧ doorCutsRest N p q l' r' F R C' 0 w ≤ 100000000000 * (∑ i ∈ Finset.range (N + 1), g i + o / 10)) ∧
      ∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ →
        (Odd (closedDeg (growthNodes N S) μ (p 0)) → doorCutsRest N p q l r F R C 0 w + (∑ i ∈ Finset.range (N + 1), g i + o / 10) ≤ 2 * closedCost (growthNodes N S) μ w ∧
          doorCutsRest N p q l' r' F R C' 0 w + (∑ i ∈ Finset.range (N + 1), g i + o / 10) ≤ 2 * closedCost (growthNodes N S) μ w + (doorInnerAim N Q l r - doorInnerAim N Q l' r' + (N + s) * o - 8 / 5 * o)) ∧
        (Even (closedDeg (growthNodes N S) μ (p 0)) → ∃ z, 0 ≤ z ∧ z ≤ 61 / 10 * o ∧ (ClosedJoin (growthNodes N S) (p 0) (p N) μ → z = 0) ∧
          doorCutsRest N p q l r F R C 0 w + (∑ i ∈ Finset.range (N + 1), g i + o / 10) + (doorInnerAim N Q l r - doorInnerAim N Q l' r' + (N + s) * o - 8 / 5 * o) + 11 / 5 * o ≤ 2 * closedCost (growthNodes N S) μ w + z ∧
          doorCutsRest N p q l' r' F R C' 0 w + (∑ i ∈ Finset.range (N + 1), g i + o / 10) + 11 / 5 * o ≤ 2 * closedCost (growthNodes N S) μ w + z) := by
    intro C C' E₁ E₂ w1 f1 y1 f2 f3 w hw
    have rest : ∀ l r C, doorCutsRest N p q l r F R C 0 w = ∑ i ∈ Finset.range (N + 1), doorInnerMode F R l r i w + ∑ i ∈ Finset.range N, C i (doorCutsX p q i w) := fun l r C => by unfold doorCutsRest; rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    rw [rest, rest]
    refine ⟨?_, fun μ U => ?_⟩
    · have caps : ∀ l r, ∑ i ∈ Finset.range (N + 1), doorInnerMode F R l r i w ≤ 100000000000 * ∑ i ∈ Finset.range (N + 1), g i := fun l r => by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi' => ?_
        have hi' : i ≤ N := by have := Finset.mem_range.1 hi'; omega
        unfold doorInnerMode
        split_ifs
        exacts [(P i hi').capR w (port_row_sub hi' hw), (P i hi').capF w (port_row_sub hi' hw)]
      have b := (doorWalks_band o0).2
      have cut : ∀ i ∈ Finset.range N, C i (doorCutsX p q i w) ≤ 8 * o ∧ C' i (doorCutsX p q i w) ≤ 10 * o + E₂ i * o := fun i hi' => by
        have hi' := Finset.mem_range.1 hi'
        have hx := num w hw i hi'
        by_cases ht : (κ i).turns = 1
        · have a1 := doorTurns_leg_num ht hx false
          have a2 := doorTurns_leg_num ht hx true
          rw [((w1 i hi').2 ht).2, ((y1 i hi').2 ht).2, ((y1 i hi').2 ht).1, doorTurns_pay_le o0 a1 a2]
          have m := max_le a1.2 a2.2
          have := min_le_left (2 * max ((κ i).leg (doorCutsX p q i w) false) ((κ i).leg (doorCutsX p q i w) true)) (2 * min ((κ i).leg (doorCutsX p q i w) false) ((κ i).leg (doorCutsX p q i w) true) + (1 + 4 / 10000000000) * o)
          unfold doorInnerPay
          push_cast
          constructor <;> linarith
        · obtain ⟨d, hk⟩ : ∃ d, κ i = .cut d := by cases hk : κ i <;> rw [hk] at ht <;> first | exact ⟨_, rfl⟩ | exact absurd rfl ht
          have hx : DoorCutsNum d o (doorCutsX p q i w) := fun a b m => hx a b (by rw [hk]; exact m)
          by_cases solo : d.Solo
          · obtain ⟨a, b', rfl⟩ := solo
            have n := hx a b' (by simp [DoorCutsKind.mask])
            have z1 := ((w1 i hi').1 _ hk).1 a b' rfl
            have z2 := ((y1 i hi').1 _ hk).1 a b' rfl
            rw [z1.2, z2.2, z2.1]
            push_cast
            constructor <;> linarith [n.2]
          · obtain ⟨b', m, -⟩ := doorCuts_low_get solo (fun _ _ => 0) false
            have n := hx _ _ m
            have a1 := (((w1 i hi').1 _ hk).2 solo _ hx).2
            have a2 := (((y1 i hi').1 _ hk).2 solo _ hx).link _ _ m
            constructor <;> linarith [n.2]
      have a1 := Finset.sum_le_sum fun i hi' => (cut i hi').1
      have a2 := Finset.sum_le_sum fun i hi' => (cut i hi').2
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at a1 a2
      have u1 := caps l r
      have u2 := caps l' r'
      constructor <;> linarith
    · have D : ClosedRun G lo N S p q H (fun _ => o) k H' μ := ⟨E, mem, U⟩
      obtain ⟨a, b, t, odd, key⟩ := doorCuts_parts D T.thin P hne hQ hw
      have t := doorTurns_sides D T t odd
      have loss := doorCuts_loss_sum D o0 hne
      have k1 := key l r
      have k2 := key l' r'
      rw [D.weight w]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [decide_eq_true h] at t
        have ap := (doorInner_apart D o0).1 (U.join_of_odd h)
        have z' : 0 ≤ ∑ i ∈ Finset.range N, if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0 := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
        have one := fun i (hi' : i ∈ Finset.range N) => have hi' := Finset.mem_range.1 hi'; doorTurns_one_odd D T o0 hi' (num w hw i hi') (w1 i hi') (y1 i hi') h
        have a := Finset.sum_le_sum fun i hi' => (one i hi').1
        have b := Finset.sum_le_sum fun i hi' => (one i hi').2
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, cs] at a b
        have := b1 _ _ t
        constructor <;> linarith
      · rw [decide_eq_false (Nat.not_odd_iff_even.2 h)] at t
        have ap := doorInner_apart D o0
        have z' : 0 ≤ ∑ i ∈ Finset.range N, if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0 := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
        have z'' : 0 ≤ ∑ i ∈ Finset.range (N - 1), if ClosedBad S p q μ i then 2 * o else 0 := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
        have one := fun i (hi' : i ∈ Finset.range N) => have hi' := Finset.mem_range.1 hi'; doorTurns_one_even D T o0 hi' (num w hw i hi') (w1 i hi') (y1 i hi') h
        have a := Finset.sum_le_sum fun i hi' => (one i hi').1
        have b := Finset.sum_le_sum fun i hi' => (one i hi').2
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, cs, cu] at a b
        have := b2 _ _ t
        refine ⟨_, add_nonneg z' z'', ap.2, ap.1, ?_, ?_⟩ <;> linarith
  have m1 := main c1 (few c2) d1 (few d2.1) (few' d2)
  have m2 := main c4 (few c5) d4 (few d5.1) (few' d5)
  refine ⟨∑ i ∈ Finset.range (N + 1), g i + o / 10, doorInnerAim N Q l r - doorInnerAim N Q l' r' + (N + s) * o - 8 / 5 * o,
    fun w => max (doorCutsRest N p q l r F R C₁ 0 w) (doorCutsRest N p q l r F R C₃ 0 w), fun w => max (doorCutsRest N p q l' r' F R C₂ 0 w) (doorCutsRest N p q l' r' F R C₄ 0 w),
    growth_sub (Nat.zero_le _) S (mem 0 (Nat.zero_le _)).1, growth_sub le_rfl S (mem N le_rfl).1, by linarith, fun B hB => (c3 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_left _ _, fun B hB => (c6 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_right _ _,
    fun B hB => (d3 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_left _ _, fun B hB => (d6 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_right _ _, fun w hw μ U h => ?_, fun w hw μ U h J => ?_, fun w hw μ U h => ?_, fun w hw => max_le (m1 w hw).1.1 (m2 w hw).1.1, fun w hw => max_le (m1 w hw).1.2 (m2 w hw).1.2⟩
  · obtain ⟨a1, a2⟩ := ((m1 w hw).2 μ U).1 h
    obtain ⟨a3, a4⟩ := ((m2 w hw).2 μ U).1 h
    constructor
    · rcases max_choice (doorCutsRest N p q l r F R C₁ 0 w) (doorCutsRest N p q l r F R C₃ 0 w) with e | e <;> rw [e] <;> assumption
    · rcases max_choice (doorCutsRest N p q l' r' F R C₂ 0 w) (doorCutsRest N p q l' r' F R C₄ 0 w) with e | e <;> rw [e] <;> assumption
  · obtain ⟨z, -, -, z1, a1, a2⟩ := ((m1 w hw).2 μ U).2 h
    obtain ⟨z', -, -, z2, a3, a4⟩ := ((m2 w hw).2 μ U).2 h
    rw [z1 J] at a1 a2
    rw [z2 J] at a3 a4
    constructor
    · rcases max_choice (doorCutsRest N p q l r F R C₁ 0 w) (doorCutsRest N p q l r F R C₃ 0 w) with e | e <;> rw [e] <;> linarith
    · rcases max_choice (doorCutsRest N p q l' r' F R C₂ 0 w) (doorCutsRest N p q l' r' F R C₄ 0 w) with e | e <;> rw [e] <;> linarith
  · obtain ⟨z, -, z1, -, a1, a2⟩ := ((m1 w hw).2 μ U).2 h
    obtain ⟨z', -, z2, -, a3, a4⟩ := ((m2 w hw).2 μ U).2 h
    constructor
    · rcases max_choice (doorCutsRest N p q l r F R C₁ 0 w) (doorCutsRest N p q l r F R C₃ 0 w) with e | e <;> rw [e] <;> linarith
    · rcases max_choice (doorCutsRest N p q l' r' F R C₂ 0 w) (doorCutsRest N p q l' r' F R C₄ 0 w) with e | e <;> rw [e] <;> linarith

/-! ### Orders of the cuts -/

/-- `1` for a single link, by the names of `EstimatesMissingLinks`. -/
def doorTurnsOne : MissKind → ℕ
  | .one => 1
  | _ => 0

/-- `1` for a cut into or out: both links to one port, or both from one port. -/
def doorTurnsTurn : MissKind → ℕ
  | .into => 1
  | .out => 1
  | _ => 0

/-- `1` for a full cut and for a cut with three links. -/
def doorTurnsBig : MissKind → ℕ
  | .full => 1
  | .three => 1
  | _ => 0

/-- The name of a kind of cut in `EstimatesMissingLinks`. -/
def DoorTurnsKind.sort : DoorTurnsKind → MissKind
  | .cut (.one _ _) => .one
  | .cut .pair => .pair
  | .cut (.three _ _) => .three
  | .cut .full => .full
  | .into _ => .into
  | .out _ => .out

theorem doorTurns_sort (κ : DoorTurnsKind) : (κ.ones = doorTurnsOne κ.sort ∧ κ.turns = doorTurnsTurn κ.sort ∧ κ.bigs = doorTurnsBig κ.sort) ∧ (κ.Fore ↔ κ.sort = .one ∨ κ.sort = .into) ∧ (κ.Aft ↔ κ.sort = .one ∨ κ.sort = .out) ∧
    (κ.Slim ↔ κ.sort = .pair ∨ κ.sort = .three) ∧ (κ = .cut .pair ↔ κ.sort = .pair) := by
  rcases κ with c | v | u
  · cases c <;> simp [DoorTurnsKind.sort, DoorTurnsKind.ones, DoorTurnsKind.turns, DoorTurnsKind.bigs, DoorTurnsKind.Fore, DoorTurnsKind.Aft, DoorTurnsKind.Slim, doorTurnsOne, doorTurnsTurn, doorTurnsBig]
  · simp [DoorTurnsKind.sort, DoorTurnsKind.ones, DoorTurnsKind.turns, DoorTurnsKind.bigs, DoorTurnsKind.Fore, DoorTurnsKind.Aft, DoorTurnsKind.Slim, doorTurnsOne, doorTurnsTurn, doorTurnsBig]
  · simp [DoorTurnsKind.sort, DoorTurnsKind.ones, DoorTurnsKind.turns, DoorTurnsKind.bigs, DoorTurnsKind.Fore, DoorTurnsKind.Aft, DoorTurnsKind.Slim, doorTurnsOne, doorTurnsTurn, doorTurnsBig]

/-- **No run with a given port at both ends has a cut with three links but no full cut.**  A run begins behind a single link or a cut `into`, and ends before a single link or a cut `out`. -/
def DoorTurnsFree (M : ℕ) (k : ℕ → MissKind) : Prop :=
  ∀ s t, s < t → t ≤ M → (k s = .one ∨ k s = .into) → (k t = .one ∨ k t = .out) → (∀ j, s < j → j < t → k j = .pair ∨ k j = .three) → ∀ j, s < j → j < t → k j = .pair

/-- **The order of the cuts** `0, …, M` of a row: an order of `EstimatesDoorThrees`, or one link at both ends and between them **cuts of all six kinds**, at most `5 · 10^8` cuts in all, with two conditions.
No run with a given port at both ends has a cut with three links but no full cut (`DoorTurnsFree`).  Among the inner cuts there is at most one cut `into` or `out` more than single links, or at most `2 s + 2` full cuts and cuts with three links, `s` the number of inner single links. -/
def DoorTurnsOrder (M : ℕ) (k : ℕ → MissKind) : Prop :=
  DoorThreesOrder M k ∨ (1 ≤ M ∧ M + 1 ≤ 5 * 10 ^ 8 ∧ k 0 = .into ∧ k M = .out ∧ DoorTurnsFree M k ∧
    (∑ i ∈ Finset.Ico 1 M, doorTurnsTurn (k i) ≤ ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (k i) + 1 ∨ ∑ i ∈ Finset.Ico 1 M, doorTurnsBig (k i) ≤ 2 * ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (k i) + 2))

/-- The links of an inner cut `into` or `out` in the names `f`. -/
theorem doorTurns_named {f : ℕ → Bool} {i : ℕ} :
    (MissCut G p q i .into → ∃ v, ∀ a b, G.Adj (doorInnerPort (p i) (q i) (a ^^ f i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (b ^^ f (i + 1))) ↔ (DoorTurnsKind.into v).mask a b = true) ∧
      (MissCut G p q i .out → ∃ u, ∀ a b, G.Adj (doorInnerPort (p i) (q i) (a ^^ f i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (b ^^ f (i + 1))) ↔ (DoorTurnsKind.out u).mask a b = true) := by
  have po : ∀ i a, doorInnerPort (p i) (q i) a = p i ∨ doorInnerPort (p i) (q i) a = q i := fun i a => by
    cases a
    exacts [Or.inl rfl, Or.inr rfl]
  constructor
  · rintro ⟨b, b', h1, h2⟩
    obtain ⟨d, rfl, rfl⟩ := doorInner_pair_port h1
    refine ⟨d ^^ f (i + 1), fun a b => ?_⟩
    obtain ⟨z1, z2⟩ := h2 _ (po i (a ^^ f i))
    unfold DoorTurnsKind.mask
    generalize f (i + 1) = y at *
    cases b <;> cases y <;> cases d <;> simp_all
  · rintro ⟨b, b', h1, h2⟩
    obtain ⟨d, rfl, rfl⟩ := doorInner_pair_port h1
    refine ⟨d ^^ f i, fun a b => ?_⟩
    obtain ⟨z1, z2⟩ := h2 _ (po (i + 1) (b ^^ f (i + 1)))
    unfold DoorTurnsKind.mask
    generalize f i = y at *
    cases a <;> cases y <;> cases d <;> simp_all

/-- **A row with the order `DoorTurnsOrder` is a part if its parts are**, for growth at least `2 (1 + 10^-10)`.  The names of the ports are chosen as in `doorCuts_layout`. -/
theorem doorTurns_layout [DecidableEq V] (X : DoorPairsLayout DoorTurnsOrder G lo hi N S p q H o k H') (long : 2 ≤ N) (grow : 2 * fullCutsBand * o ≤ H') (h : ∀ i ≤ N, DoorInnerGood G lo hi (S i) (p i) (q i) (H i)) :
    DoorInnerGood G lo hi (growthNodes N S) (p 0) (p N) H' := by
  classical
  rcases X.order with old | new
  · exact doorThrees_layout { X with order := old } long grow h
  obtain ⟨N9, k0, k1, free, count⟩ : N ≤ 5 * 10 ^ 8 ∧ k 0 = .into ∧ k (N - 1) = .out ∧ DoorTurnsFree (N - 1) k ∧
      (∑ i ∈ Finset.Ico 1 (N - 1), doorTurnsTurn (k i) ≤ ∑ i ∈ Finset.Ico 1 (N - 1), doorTurnsOne (k i) + 1 ∨ ∑ i ∈ Finset.Ico 1 (N - 1), doorTurnsBig (k i) ≤ 2 * ∑ i ∈ Finset.Ico 1 (N - 1), doorTurnsOne (k i) + 2) :=
    ⟨by have := new.2.1; omega, new.2.2⟩
  have E := X.frame
  obtain ⟨f, hf⟩ := doorInner_align E.cut
  have E' := doorInner_frame E f
  have h' : ∀ i ≤ N, DoorInnerGood G lo hi (S i) (doorInnerPort (p i) (q i) (f i)) (doorInnerPort (p i) (q i) !f i) (H i) := fun i hi' => by
    cases f i
    exacts [h i hi', (h i hi').flip]
  choose! g Q F R P PQ using h'
  have po : ∀ i a, doorInnerPort (p i) (q i) a = p i ∨ doorInnerPort (p i) (q i) a = q i := fun i a => by
    cases a
    exacts [Or.inl rfl, Or.inr rfl]
  -- the links of cut `i`: a single link, or two ports on both sides and the links of its kind
  let Single : ℕ → DoorTurnsKind → Prop := fun i κ => ∃ a b, κ = .cut (.one a b) ∧ DoorShortSingle G p q i (doorInnerPort (p i) (q i) (a ^^ f i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (b ^^ f (i + 1)))
  let Open : ℕ → DoorTurnsKind → Prop := fun i κ => (0 < i ∧ i < N - 1) ∧ κ.ones = 0 ∧ ∀ a b, G.Adj (doorInnerPort (p i) (q i) (a ^^ f i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (b ^^ f (i + 1))) ↔ κ.mask a b = true
  have single : ∀ i < N, ((k i = .into ∧ p i = q i) ∨ (k i = .out ∧ p (i + 1) = q (i + 1)) ∨ k i = .one) → ∃ κ, Single i κ ∧ κ.sort = .one := fun i hi' h2 => by
    obtain ⟨c, d, hs⟩ := doorShort_single (E.cut i hi') h2
    obtain ⟨a, ha⟩ := doorInner_port_of hs.1
    obtain ⟨b, hb⟩ := doorInner_port_of hs.2.1
    exact ⟨.cut (.one (a ^^ f i) (b ^^ f (i + 1))), ⟨_, _, rfl, by simpa [← ha, ← hb] using hs⟩, rfl⟩
  have named : ∀ i, ∃ κ, i < N → (Single i κ ∨ Open i κ) ∧ ((i = 0 ∨ i = N - 1) → κ.sort = .one) ∧ (0 < i → i < N - 1 → κ.sort = k i) := fun i => by
    by_cases hi' : i < N
    · suffices ∃ κ, (Single i κ ∨ Open i κ) ∧ ((i = 0 ∨ i = N - 1) → κ.sort = .one) ∧ (0 < i → i < N - 1 → κ.sort = k i) from this.imp fun _ h _ => h
      rcases Nat.eq_zero_or_pos i with rfl | i0
      · obtain ⟨κ, a, b⟩ := single 0 hi' (Or.inl ⟨k0, E.first⟩)
        exact ⟨κ, Or.inl a, fun _ => b, fun h => absurd h (lt_irrefl _)⟩
      · rcases Nat.lt_or_ge i (N - 1) with t | t
        · have c := E.cut i hi'
          have inner : ∀ {κ : DoorTurnsKind}, κ.ones = 0 → κ.sort = k i → (∀ a b, G.Adj (doorInnerPort (p i) (q i) (a ^^ f i)) (doorInnerPort (p (i + 1)) (q (i + 1)) (b ^^ f (i + 1))) ↔ κ.mask a b = true) →
              ∃ κ, (Single i κ ∨ Open i κ) ∧ ((i = 0 ∨ i = N - 1) → κ.sort = .one) ∧ (0 < i → i < N - 1 → κ.sort = k i) := fun {κ} h1 h2 h3 => ⟨κ, Or.inr ⟨⟨i0, t⟩, h1, h3⟩, fun h => by omega, fun _ _ => h2⟩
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
        · obtain rfl : i = N - 1 := by omega
          obtain ⟨κ, a, b⟩ := single _ hi' (Or.inr (Or.inl ⟨k1, by rw [Nat.sub_add_cancel E.some]; exact E.last⟩))
          exact ⟨κ, Or.inl a, fun _ => b, fun _ h => absurd h (lt_irrefl _)⟩
    · exact ⟨.cut .pair, fun a => absurd a hi'⟩
  choose κ hκ using named
  have ends : ∀ i < N, (i = 0 ∨ i = N - 1) → (κ i).sort = .one := fun i hi' => (hκ i hi').2.1
  have inner : ∀ i, 0 < i → i < N - 1 → (κ i).sort = k i := fun i i0 i1 => (hκ i (by omega)).2.2 i0 i1
  -- counts
  have total : ∀ (φ : DoorTurnsKind → ℕ) (ψ : MissKind → ℕ), (∀ κ, φ κ = ψ κ.sort) → doorTurnsSum φ N κ 0 = 2 * ψ .one + ∑ i ∈ Finset.Ico 1 (N - 1), ψ (k i) := fun φ ψ hφ => by
    unfold doorTurnsSum
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.sum_Ico_succ_top (by omega), hφ, hφ, ends 0 (by omega) (Or.inl rfl), ends (n + 1) (by omega) (Or.inr rfl)]
    have mid : ∑ i ∈ Finset.Ico (0 + 1) (n + 1), φ (κ i) = ∑ i ∈ Finset.Ico 1 (n + 1), ψ (k i) := Finset.sum_congr rfl fun i hi' => by
      have := Finset.mem_Ico.1 hi'
      rw [hφ, inner i (by omega) (by omega)]
    rw [mid, show n + 2 - 1 = n + 1 from rfl]
    omega
  have n1 := total DoorTurnsKind.ones doorTurnsOne fun κ => (doorTurns_sort κ).1.1
  have n2 := total DoorTurnsKind.turns doorTurnsTurn fun κ => (doorTurns_sort κ).1.2.1
  have n3 := total DoorTurnsKind.bigs doorTurnsBig fun κ => (doorTurns_sort κ).1.2.2
  simp only [doorTurnsOne, doorTurnsTurn, doorTurnsBig] at n1 n2 n3 count
  have Z : DoorTurnsClear N κ := fun s t st tN hs ht mid j j1 j2 => by
    rw [(doorTurns_sort _).2.1] at hs
    rw [(doorTurns_sort _).2.2.1] at ht
    rw [(doorTurns_sort _).2.2.2.2, inner j (by omega) (by omega)]
    refine free s t st (by omega) ?_ ?_ (fun i i1 i2 => ?_) j j1 j2
    · rcases Nat.eq_zero_or_pos s with rfl | s0
      · exact Or.inr k0
      · rwa [inner s s0 (by omega)] at hs
    · by_cases e : t = N - 1
      · rw [e]; exact Or.inr k1
      · rwa [inner t (by omega) (by omega)] at ht
    · rw [← inner i (by omega) (by omega)]; exact (doorTurns_sort _).2.2.2.1.1 (mid i i1 i2)
  have K : DoorTurnsLinks G lo hi N (fun i => doorInnerPort (p i) (q i) (f i)) (fun i => doorInnerPort (p i) (q i) !f i) o κ := by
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
  have T : DoorTurnsThin G N (fun i => doorInnerPort (p i) (q i) (f i)) (fun i => doorInnerPort (p i) (q i) !f i) κ := by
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
  have one : ∀ i < N, (i = 0 ∨ i = N - 1) → (κ i).ones = 1 := fun i hi' h => by rw [(doorTurns_sort _).1.1, ends i hi' h]; rfl
  obtain ⟨g', Q', F', R', Y⟩ := doorTurns_row E' K T Z (one 0 E.some (Or.inl rfl)) (one (N - 1) (by omega) (Or.inr rfl)) (by omega) P long N9 (fun i i0 i1 e => X.two i i0 i1 (by cases hh : f i <;> rw [hh] at e; exacts [e, e.symm]))
    ⟨PQ 0 (Nat.zero_le _) E'.first, PQ N le_rfl E'.last⟩ grow
  have e0 : doorInnerPort (p 0) (q 0) (f 0) = p 0 := by rw [← E.first, doorInner_port_self]
  have eN : doorInnerPort (p N) (q N) (f N) = p N := by rw [← E.last, doorInner_port_self]
  simp only [e0, eN] at Y
  exact ⟨g', Q', F', R', Y, fun e => absurd e fun e => Finset.disjoint_left.1 (E.apart 0 (Nat.zero_le _) N le_rfl (by omega)) (e0 ▸ (P 0 (Nat.zero_le _)).memp) (e ▸ (eN ▸ (P N le_rfl).memp))⟩

end Rows

/-! ## Nested rows -/

section Nests

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {S : Finset V} {p q : V} {H : ℝ}

/-- **Every nested row of any depth is a part**: the rows have the order `DoorTurnsOrder`, and the growth is at least `2 (1 + 10^-10)`. -/
theorem doorTurns_nest (h : DoorShortNest DoorTurnsOrder G lo hi S p q H) : DoorInnerGood G lo hi S p q H := by
  induction h with
  | node v hH => exact ⟨_, _, _, _, doorInner_node v hH, fun _ => rfl⟩
  | flip _ ih => exact ih.flip
  | @row N S p q H o k H' X grow h ih =>
    have E := X.frame
    by_cases long : 2 ≤ N
    · exact doorTurns_layout X long grow ih
    · obtain rfl : N = 1 := by have := E.some; omega
      have k0 : k 0 = .full := by
        rcases X.order with ((⟨-, a⟩ | ⟨a, -⟩) | ⟨a, -⟩) | ⟨a, -⟩
        · exact a
        · omega
        · omega
        · omega
      have c := E.cut 0 one_pos
      rw [k0] at c
      have ad : G.Adj (p 0) (p 1) := c _ _ (Or.inl rfl) (Or.inl rfl)
      have e : growthNodes 1 S = {p 0, p 1} := by
        ext v
        rw [closed_nodes]
        have s0 := doorInner_nest_node (h 0 (by omega)) E.first
        have s1 := doorInner_nest_node (h 1 le_rfl) E.last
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
      exact ⟨_, _, _, _, doorInner_link ad (E.pos 0 one_pos) (E.low 0 one_pos _ _ (Or.inl rfl) (Or.inl rfl) ad) (X.high 0 one_pos _ _ (Or.inl rfl) (Or.inl rfl) ad) grow, fun e => absurd e ad.ne⟩

/-- **A plan for a nested row**, from one end to the other, with the ratio `fullCutsRatio`. -/
theorem doorTurns_plan (h : DoorShortNest DoorTurnsOrder G lo hi S p q H) : ∃ T, ModesPlan G (GrowthOk G S lo hi) S p q fullCutsRatio T := by
  obtain ⟨g, Q, F, R, P, Q0⟩ := doorTurns_nest h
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

end Nests

/-! ## Trees and levels -/

section Boxes

variable {o : ℝ} {X : GrowthBox}

/-- **Every copy of a tree has a plan with the ratio `fullCutsRatio`.** -/
theorem doorTurns_tree_plan (h : DoorShortTree DoorTurnsOrder o X) {m : ℕ} (e : X.V ≃ Fin m) {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ} (h1 : ∀ a b, G.Adj (e a) (e b) ↔ X.G.Adj a b)
    (h2 : ∀ a b, lo s(e a, e b) = X.lo s(a, b) ∧ hi s(e a, e b) = X.hi s(a, b)) : ∃ T, ModesPlan G (GrowthOk G Finset.univ lo hi) Finset.univ (e (X.port false)) (e (X.port true)) fullCutsRatio T := by
  let fX : Fintype X.V := X.fin
  let dX : DecidableEq X.V := X.dec
  have Z : DoorShortNest DoorTurnsOrder G lo hi (Finset.univ.map e.toEmbedding) (e (X.port false)) (e (X.port true)) o :=
    DoorShortNest.copy e.toEmbedding (show DoorShortNest DoorTurnsOrder X.G X.lo X.hi Finset.univ (X.port false) (X.port true) o from h.box) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩
  rw [Finset.map_univ_equiv] at Z
  exact doorTurns_plan Z

/-- **Trees of rows of any depth, with the order `DoorTurnsOrder` in every row**; the growth is at least `2 (1 + 10^-10)`.
The box is an instance of the model with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights. -/
theorem doorTurns_tree (h : DoorShortTree DoorTurnsOrder o X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have link : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b) := by
    induction h with
    | flip _ ih => exact ih
    | row => exact rowLengths_link _ _ _
  refine ⟨doorPairs_known_of h.pairs.good.2.1 h.pairs.good.2.2 (fun e _ _ _ h1 h2 => ?_) link, fun I hI => ?_⟩
  · obtain ⟨T, hT⟩ := doorTurns_tree_plan h e h1 h2
    exact ⟨T, hT.tour⟩
  · refine ((fullCutsRule_of_plan I).2.2 ?_).trans (min_le_right _ _)
    obtain ⟨e, h1, h2, h3, h4⟩ := hI
    obtain ⟨T, hT⟩ := doorTurns_tree_plan h e h1 h2
    rw [← h3, ← h4] at hT
    have hR : BranchLink I.known.G Finset.univ = I.known.G.Adj := by
      funext a b; simp [BranchLink]
    have hM : ∀ T, IsTour I.known T ↔ ModesTour I.known.G Finset.univ I.known.s I.known.t T := fun T =>
      ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩, fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
    exact ⟨T, hT.online, fun w => (hM _).2 (hT.tour w), fun w hw P hP => hT.cost w (fun a b hab => hw _ hab.1) P ((hM P).1 hP)⟩

theorem doorTurns_levels_tree {o : ℕ → ℝ} {n : ℕ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (h : DoorPairsLevels DoorTurnsOrder o n X) : DoorShortTree DoorTurnsOrder (o n) X := by
  have b : (2 : ℝ) ≤ 2 * fullCutsBand := by unfold fullCutsBand; norm_num
  have pos : ∀ n, 0 < o n := fun n => by
    induction n with
    | zero => linarith
    | succ n ih => exact (mul_pos (by linarith) ih).trans_le (h1 n)
  induction h with
  | zero => exact .row one_pos (fun j => j.elim0) (fun _ => rowLengths_one) ⟨fun _ _ => Or.inl rfl, Or.inl (Or.inl (Or.inl ⟨rfl, rfl⟩))⟩ (by rw [mul_one]; exact h0)
  | flip _ ih => exact .flip ih
  | @succ n _ _ _ _ _ hc _ hκ ih => exact .row (pos n) ih hc hκ (h1 n)

/-- **Levels of every depth.**  Each box of level `n` is an instance with `ϑ = 2` and at least `n + 2` nodes, on which `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`; the constant does not depend on `n`. -/
theorem doorTurns_levels {o : ℕ → ℝ} {n : ℕ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (h : DoorPairsLevels DoorTurnsOrder o n X) : FullCutsSolved n X := by
  obtain ⟨⟨K, h2, h3⟩, h4⟩ := doorTurns_tree (doorTurns_levels_tree h0 h1 h)
  refine ⟨⟨K, h2, h3, ?_⟩, h4⟩
  obtain ⟨e, -⟩ := h2
  have := doorPairs_card h
  rwa [Nat.card_congr e, Nat.card_fin] at this

/-- **Which inner cuts are allowed**: `z i` for `0 < i < M`, of all six kinds, with the two conditions of `DoorTurnsOrder`. -/
theorem doorTurns_pattern {z : ℕ → MissKind} {M : ℕ} (M1 : 1 ≤ M) (hM : M + 1 ≤ 5 * 10 ^ 8) (hz : DoorTurnsFree M (doorCutsBetween z M))
    (count : ∑ i ∈ Finset.Ico 1 M, doorTurnsTurn (z i) ≤ ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (z i) + 1 ∨ ∑ i ∈ Finset.Ico 1 M, doorTurnsBig (z i) ≤ 2 * ∑ i ∈ Finset.Ico 1 M, doorTurnsOne (z i) + 2) : DoorPairsPattern DoorTurnsOrder M (doorCutsBetween z M) := by
  obtain ⟨k0, k1, k2⟩ := doorCuts_between (z := z) M1
  have e : ∀ ψ : MissKind → ℕ, ∑ i ∈ Finset.Ico 1 M, ψ (doorCutsBetween z M i) = ∑ i ∈ Finset.Ico 1 M, ψ (z i) := fun ψ => Finset.sum_congr rfl fun i hi' => by
    have := Finset.mem_Ico.1 hi'
    rw [k2 i (by omega) (by omega)]
  refine ⟨fun i hi' => ?_, Or.inr ⟨M1, hM, k0, k1, hz, by rw [e, e, e]; exact count⟩⟩
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · exact Or.inr (Or.inl ⟨k0, by omega⟩)
  · rcases hi'.eq_or_lt with rfl | t
    exacts [Or.inr (Or.inr (Or.inl ⟨k1, i0⟩)), Or.inr (Or.inr (Or.inr ⟨i0, t⟩))]

/-- Without cuts with three links no run forces a missing link. -/
theorem doorTurns_free {z : ℕ → MissKind} {M : ℕ} (M1 : 1 ≤ M) (hz : ∀ i, 0 < i → i < M → z i ≠ .three) : DoorTurnsFree M (doorCutsBetween z M) := fun s t _ tM _ _ mid j j1 j2 => by
  rcases mid j j1 j2 with h | h
  · exact h
  · rw [(doorCuts_between (z := z) M1).2.2 j (by omega) (by omega)] at h
    exact absurd h (hz j (by omega) (by omega))

/-- **Exactly one cut into or out between the ends**, at any place `j`: the other inner cuts are pairs, single links and full cuts in any number and any order. -/
theorem doorTurns_pattern_single {z : ℕ → MissKind} {M j : ℕ} (M1 : 1 ≤ M) (hM : M + 1 ≤ 5 * 10 ^ 8) (hz : ∀ i, 0 < i → i < M → i ≠ j → z i = .pair ∨ z i = .one ∨ z i = .full) (hj : z j = .into ∨ z j = .out) :
    DoorPairsPattern DoorTurnsOrder M (doorCutsBetween z M) := by
  refine doorTurns_pattern M1 hM (doorTurns_free M1 fun i i0 i1 e => ?_) (Or.inl ?_)
  · by_cases ij : i = j
    · subst ij; rw [e] at hj; simp at hj
    · have := hz i i0 i1 ij; rw [e] at this; simp at this
  · have : ∑ i ∈ Finset.Ico 1 M, doorTurnsTurn (z i) ≤ ∑ i ∈ Finset.Ico 1 M, if i = j then 1 else 0 := Finset.sum_le_sum fun i hi' => by
      have := Finset.mem_Ico.1 hi'
      split_ifs with ij
      · unfold doorTurnsTurn; split <;> omega
      · rcases hz i (by omega) (by omega) ij with e | e | e <;> rw [e] <;> exact le_rfl
    rw [Finset.sum_ite_eq'] at this
    split_ifs at this <;> omega

/-- **Any number of cuts into and out**, among pairs and single links in any order. -/
theorem doorTurns_pattern_many {z : ℕ → MissKind} {M : ℕ} (M1 : 1 ≤ M) (hM : M + 1 ≤ 5 * 10 ^ 8) (hz : ∀ i, 0 < i → i < M → z i = .into ∨ z i = .out ∨ z i = .pair ∨ z i = .one) : DoorPairsPattern DoorTurnsOrder M (doorCutsBetween z M) := by
  refine doorTurns_pattern M1 hM (doorTurns_free M1 fun i i0 i1 e => ?_) (Or.inr ?_)
  · have := hz i i0 i1; rw [e] at this; simp at this
  · rw [Finset.sum_eq_zero fun i hi' => ?_]
    · exact Nat.zero_le _
    · have := Finset.mem_Ico.1 hi'
      rcases hz i (by omega) (by omega) with e | e | e | e <;> rw [e] <;> rfl

/-- **Rows with a cut into or out between the ends are new**: no order of `EstimatesDoorThrees` has one. -/
theorem doorTurns_new {z : ℕ → MissKind} {M j : ℕ} (j0 : 0 < j) (j1 : j < M) (hj : z j = .into ∨ z j = .out) : ¬ DoorPairsPattern DoorThreesOrder M (doorCutsBetween z M) := fun bad => by
  have e := (doorCuts_between (z := z) (M := M) (by omega)).2.2 j j0 j1
  have key : ¬ (doorCutsBetween z M j = .pair ∨ doorCutsBetween z M j = .one ∨ doorCutsBetween z M j = .full ∨ doorCutsBetween z M j = .three) := by
    rw [e]; rcases hj with h | h <;> rw [h] <;> simp
  rcases bad.order with (⟨h, -⟩ | ⟨-, -, -, -, h, -⟩) | ⟨-, -, -, -, h⟩
  · omega
  · exact key (h j j0 j1)
  · exact key (h j j0 j1)

/-- **Boxes of all levels**: `Y (n + 1)` is a row of `ℓ n` copies of `Y n` with any allowed cuts `κ n`.  All of them are solved with the same constant. -/
theorem doorTurns_exists {o : ℕ → ℝ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (ℓ : ℕ → ℕ) (κ : ℕ → ℕ → MissKind) (hℓ : ∀ n, 1 ≤ ℓ n ∧ DoorPairsPattern DoorTurnsOrder (ℓ n) (κ n)) :
    ∃ Y : ℕ → GrowthBox, Y 0 = oneSidedBase ∧ (∀ n, Y (n + 1) = missBox (fun _ : Fin (ℓ n) => Y n) (o n) (fun _ => 1) (κ n)) ∧ ∀ n, DoorPairsLevels DoorTurnsOrder o n (Y n) ∧ FullCutsSolved n (Y n) := by
  let Y : ℕ → GrowthBox := fun n => Nat.rec oneSidedBase (fun n B => missBox (fun _ : Fin (ℓ n) => B) (o n) (fun _ => 1) (κ n)) n
  have lev : ∀ n, DoorPairsLevels DoorTurnsOrder o n (Y n) := fun n => by
    induction n with
    | zero => exact .zero
    | succ n ih => exact .succ (hℓ n).1 (X := fun _ => Y n) (fun _ => ih) (c := fun _ => 1) (fun _ => rowLengths_one) (hℓ n).2
  exact ⟨Y, rfl, fun _ => rfl, fun n => ⟨lev n, doorTurns_levels h0 h1 (lev n)⟩⟩

/-- **No family of these instances proves row E2 at `ϑ = 2`.** -/
theorem doorTurns_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (∃ (X : GrowthBox) (o : ℝ), DoorShortTree DoorTurnsOrder o X ∧ FirstCopy X I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, ⟨X, o, h1, h2⟩, h3⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  exact h3.trans ((doorTurns_tree h1).2 I h2)

end Boxes

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorTurns
