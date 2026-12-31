module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesDoorCuts

@[expose] public section

/-!
# Online exploration, variant `estimates`: nested rows whose inner cuts are of any kind in any order, any depth, growth at least `2 (1 + 10^-10)`, at `ϑ = 2`

Hub task #7714 (continues #7705, `EstimatesDoorCuts`, on runs with two or more cuts with three links and no full cut), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  No statement of this file is in the paper.
**The question of the task is answered on the positive side**: rows with any number of cuts with three links (at most `5 · 10^8` cuts in a row in all), with or without a full cut, are parts again at every depth, with one absolute constant.  So they do not force a ratio near `2`.

`o` is the lower end of the cuts of a row.  A *pair* has two links that join the ports of two neighbouring parts one to one, a *full cut* all four, a *cut with three links* `three u v` all but the one from `u` to `v`.  A *run* is the part of a row between two neighbouring single links.

## Results

1. **A row is a part again** (`doorThrees_row`, `doorThrees_layout`), with the invariant `DoorInnerCosts` of `EstimatesDoorInner`.  The row has a single link at both ends and at most `5 · 10^8` cuts.  Between the ends stand single links, pairs, full cuts and cuts with three links **in any number and any order**.
2. **So for nested rows of any depth** (`doorThrees_nest`, `doorThrees_plan`), for growth at least `2 (1 + 10^-10)` from level to level.  The orders of `EstimatesDoorCuts` (up to `10^9` cuts) may be used in the same tree (`DoorThreesOrder`).
3. **Instances** (`doorThrees_tree`, `doorThrees_levels`): each such tree is an instance with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights.  The constant depends neither on the depth nor on the number of cuts with three links.
4. **They exist at every depth** (`doorThrees_exists`) for any inner cuts (`doorThrees_pattern`), for example with cuts with three links only; from two of them on such a row is not in `DoorCutsOrder` (`doorThrees_new`).
5. **No family of these instances proves row E2 at `ϑ = 2`** (`doorThrees_no_family`).

## Why it works

*Missing links* (`doorThreesV`).  Fix for each part whether it is walked or visited on a round trip (its mode).  `doorThreesV` is the least number of missing links on a way with these modes, over all choices of the ports; a missing link at a single link counts `2`.  It is at most `1` for each run (`doorThrees_few`) and the same from both ends (`doorThrees_V_back`).
In `EstimatesDoorCuts` the price `2 o` (`doorCutsPen`) belonged to one cut, and only a lone cut could be charged.  Here `2 o` belongs to each missing link that the *modes* force.  With two cuts with three links around one part, one choice of the modes in 8 forces one (`doorThrees_blocked_iff`), with one such cut and a pair two in 8 (`doorThrees_blocked_pair_iff`).

*One detour in each run, placed online* (`DoorThreesGood.detour`).  If the modes force a missing link, the robot stands at the port `u` of each cut with three links until it detours, that is, passes all three links.  It detours at the first cut where the two links at `!u` weigh at most the link at `u` and `2 o` more (`DoorThreesRule`), or at the last chance.
If offline detours at another cut, this rule pays for the difference: before the robot's detour the links that it left were dear, so offline's detour there was dear; and if the robot detours first, its detour costs at most `2 o` more than offline's two passages of the link at `u` (`DoorThreesTail.link`, `DoorThreesTail.detour`).
What the robot pays at a cut now depends on the cuts before it, so its price for the cuts is a function of all weights (`DoorThreesGood`) and not a sum over the cuts.

*Round trips* (`doorThrees_round`, `doorThrees_round_row`).  The round trip is that of `doorCuts_round`, whose proof needs no condition on the runs.  Against an offline walk with missing links it can lose `o` more for each run.  The number `Q` of the row is raised by this amount: a walk of the robot against a closed offline tour has `o` to spare for each run.  This costs a little of the room for errors, so the bound on the length is `5 · 10^8` and not `10^9`.

No computation, search or simulation enters the proofs; `decide` is used on finitely many Boolean cases only.  (Hub notes STEP 4 and STEP 5 of #7714 report a computation on small runs that suggested the direction.)

## Status

| Source | Lean | Status |
|---|---|---|
| (none) direct ways through a run with two cuts, blocked modes | `DoorThreesDirect`, `DoorThreesBlocked` | definitions |
| (none) the blocked choices of the modes; one detour at either cut; a direct way otherwise | `doorThrees_blocked_iff`, `doorThrees_blocked_pair_iff`, `doorThrees_detour_one`, `doorThrees_detour_two`, `doorThrees_direct_of_not` | PROVED (hypotheses: none for the first two; the modes are the blocked ones for the next two, and are not for the last) |
| (none) missing links, their least number | `doorThreesMiss`, `doorThreesV`, `DoorThreesPlain`, `doorThreesPath` | definitions |
| (none) at most one in each run | `doorThrees_few` | PROVED (hypotheses: `DoorCutsSides` for a walk, the first and the last cut are single links, `0 < N`) |
| (none) the same number from both ends | `doorThrees_V_back` | PROVED (the same hypotheses) |
| (none) what offline pays at a cut, what the robot owes | `DoorThreesOdd`, `DoorThreesEven`, `DoorThreesTail`, `DoorThreesWalkRow`, `DoorThreesRoundRow` | definitions |
| (none) one step of the account | `DoorThreesTail.link`, `DoorThreesTail.solo`, `DoorThreesTail.detour` | PROVED (hypotheses: `o > 0`, weights in `[o, 2 (1 + 10^-10) o]`, the kind of the cut, the missing links before and behind it, and what the robot owes behind the cut) |
| (none) **the walk through a whole row** | `doorThrees_walk` | PROVED (hypotheses: `DoorCutsLinks`, all parts satisfy `DoorInnerCosts`, the row lies in `B`, `o > 0`, the first and the last cut are single links, the last part has one port, `DoorCutsSides`) |
| (none) the round trip through a whole row, and what it owes | `doorThrees_round`, `doorThrees_round_row` | PROVED (hypotheses: as before; for the second the prices `DoorThreesRoundCut` with fewer cuts without a choice than single links) |
| (none) offline's passages at one cut, without a condition on the others (#7994) | `doorThrees_off_odd_at`, `doorThrees_off_even_at` | PROVED (hypotheses: `ClosedRun`, `DoorCutsThinAt`, `o > 0`, the cut is in the row, weights, parity of the tour; for the first the odd ports of the cut) |
| (none) offline's passages satisfy these definitions | `doorThrees_off_odd`, `doorThrees_off_even` | PROVED (hypotheses: `ClosedRun`, `DoorCutsThin`, `o > 0`, weights, parity of the tour; for the first the odd ports of the cut) |
| (none) **a row of parts is a part** | `doorThrees_row` | PROVED (hypotheses: `MissFrame`, `DoorCutsLinks`, `DoorCutsThin`, the first and the last cut are single links, all parts satisfy `DoorInnerCosts`, `2 ≤ N ≤ 5 · 10^8`, inner parts have two ports, `Q = 0` at both ends, next cut at least `2 (1 + 10^-10) o`) |
| (none) **the same for the layout of the boxes** | `doorThrees_layout` | PROVED (hypotheses: `DoorPairsLayout DoorThreesOrder`, `2 ≤ N`, growth at least `2 (1 + 10^-10)`, all parts `DoorInnerGood`) |
| (none) **nested rows of any depth** | `doorThrees_nest`, `doorThrees_plan` | PROVED (hypothesis: `DoorShortNest DoorThreesOrder`) |
| (none) **instances, ratio at most `2 - 1/(1.5 · 10^11)`** | `doorThrees_tree_plan`, `doorThrees_tree`, `doorThrees_levels_tree`, `doorThrees_levels` | PROVED (hypotheses: `DoorShortTree DoorThreesOrder`; for the first a copy of the box; for the last two `DoorPairsLevels DoorThreesOrder` and growth at least `2 (1 + 10^-10)`) |
| (none) every order of the inner cuts; rows that `EstimatesDoorCuts` does not cover | `doorThrees_pattern`, `doorThrees_new` | PROVED (hypotheses: `1 ≤ M`, resp. `3 ≤ M`, and `M + 1 ≤ 5 · 10^8`) |
| (none) boxes of all levels | `doorThrees_exists` | PROVED (hypotheses: growth at least `2 (1 + 10^-10)`, the order `DoorThreesOrder` at every level) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorThrees_no_family` | PROVED (hypothesis: a bound `v` that every algorithm that solves all instances meets on one of them) |
| [Gehnen2025Graph] Thm 3, p. 7, Rem 4, p. 9, row E2 | `Claims.…obligation_lb_Gehnen2025Graph_estimates_0` | STATED ONLY (open; stated in the claims file, not proved or used here) |

## Not covered

- Rows of two or more cuts that do not begin with a cut `into` and end with a cut `out`, that is, with a single link at an end part with one port; and rows with cuts `into` or `out` between the ends.
- Rows with more than `5 · 10^8` cuts, except the orders of `DoorCutsOrder` up to `10^9`.
- Growth below `2 (1 + 10^-10)` between levels, and cuts whose upper ends are more than `2 (1 + 10^-10)` times their lower end `o`.
- Parts with three or more ports, links between parts that are not neighbours, graphs that are not nested rows.
- Values of `ϑ` other than `2`, and so row E2 itself.
- The constant `2 - 1/(1.5 · 10^11)` is not claimed to be best.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorThrees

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

/-- **A direct way through the run** `A – k1 – M – k2 – B`: the robot enters `A` at `a`, leaves `A` at `a ⊕ tA`, crosses `k1` over one link to the port `m` of `M`, leaves `M` at `m ⊕ tM`, crosses `k2` over one link to the port `b ⊕ tB` of `B`, and leaves `B` at `b`. -/
def DoorThreesDirect (k1 k2 : DoorCutsKind) (a b tA tM tB m : Bool) : Prop :=
  k1.mask (a ^^ tA) m = true ∧ k2.mask (m ^^ tM) (b ^^ tB) = true

/-- **The modes are blocked**: no direct way, whatever the port in `M`. -/
def DoorThreesBlocked (k1 k2 : DoorCutsKind) (a b tA tM tB : Bool) : Prop :=
  ∀ m, ¬ DoorThreesDirect k1 k2 a b tA tM tB m

/-- **Two cuts with three links block exactly one choice of the modes.** -/
theorem doorThrees_blocked_iff (u1 v1 u2 v2 a b tA tM tB : Bool) :
    DoorThreesBlocked (.three u1 v1) (.three u2 v2) a b tA tM tB ↔ tA = (a ^^ u1) ∧ tM = !(v1 ^^ u2) ∧ tB = (b ^^ v2) := by
  unfold DoorThreesBlocked DoorThreesDirect
  revert u1 v1 u2 v2 a b tA tM tB
  decide

/-- **One cut with three links and a pair block two choices of the modes** (the lone case of `EstimatesDoorCuts`). -/
theorem doorThrees_blocked_pair_iff (u1 v1 a b tA tM tB : Bool) :
    DoorThreesBlocked (.three u1 v1) .pair a b tA tM tB ↔ tA = (a ^^ u1) ∧ (tM ^^ tB) = (b ^^ v1) := by
  unfold DoorThreesBlocked DoorThreesDirect
  revert u1 v1 a b tA tM tB
  decide

/-- **A detour at the first cut**: on the blocked modes the robot leaves `A` at `u1`; three passages over `T1` end at `v1`, and from there `T2` has a direct link. -/
theorem doorThrees_detour_one {u1 v1 u2 v2 a b tA tM tB : Bool} (h : tA = (a ^^ u1) ∧ tM = !(v1 ^^ u2) ∧ tB = (b ^^ v2)) :
    (a ^^ tA) = u1 ∧ (DoorCutsKind.three u2 v2).mask (v1 ^^ tM) (b ^^ tB) = true := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  revert u1 v1 u2 v2 a b
  decide

/-- **A detour at the second cut**: on the blocked modes `T1` has a direct link to `!v1`; the robot then leaves `M` at `u2`, and three passages over `T2` end at `v2`, the port it needs. -/
theorem doorThrees_detour_two {u1 v1 u2 v2 a b tA tM tB : Bool} (h : tA = (a ^^ u1) ∧ tM = !(v1 ^^ u2) ∧ tB = (b ^^ v2)) :
    (DoorCutsKind.three u1 v1).mask (a ^^ tA) (!v1) = true ∧ ((!v1) ^^ tM) = u2 ∧ (b ^^ tB) = v2 := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  revert u1 v1 u2 v2 a b
  decide

/-- **Every other choice of modes has a direct way**, through the port `!v1` of `M` if `A` is left at `u1`, and else through the port of `M` from which `T2` has the link it needs. -/
theorem doorThrees_direct_of_not {u1 v1 u2 v2 a b tA tM tB : Bool} (h : ¬ (tA = (a ^^ u1) ∧ tM = !(v1 ^^ u2) ∧ tB = (b ^^ v2))) :
    ∃ m, DoorThreesDirect (.three u1 v1) (.three u2 v2) a b tA tM tB m := by
  by_contra c
  exact h ((doorThrees_blocked_iff u1 v1 u2 v2 a b tA tM tB).1 fun m hm => c ⟨m, hm⟩)

/-! ## Numbers of a cut with three links -/

section Walk

variable {κ : DoorCutsKind} {o : ℝ} {u v : Bool} {x : Bool → Bool → ℝ} {n : Bool → Bool → ℕ}

/-- The weight of the three links of `three u v`. -/
noncomputable def doorThreesSum (u v : Bool) (x : Bool → Bool → ℝ) : ℝ := x u (!v) + x (!u) v + x (!u) (!v)

/-- **Where the robot detours** if it stands at the port `u` with one link and must detour somewhere in the run: here iff the two links at `!u` weigh at most the link at `u` and `2 o` more.  The robot knows these weights when it leaves the part before the cut. -/
abbrev DoorThreesRule (o : ℝ) (u v : Bool) (x : Bool → Bool → ℝ) : Prop := x (!u) v + x (!u) (!v) ≤ x u (!v) + 2 * o

theorem doorThrees_num (hx : DoorCutsNum (.three u v) o x) :
    (o ≤ x u (!v) ∧ x u (!v) ≤ 2 * fullCutsBand * o) ∧ (o ≤ x (!u) v ∧ x (!u) v ≤ 2 * fullCutsBand * o) ∧ (o ≤ x (!u) (!v) ∧ x (!u) (!v) ≤ 2 * fullCutsBand * o) :=
  ⟨hx u (!v) (by simp [DoorCutsKind.mask]), hx (!u) v (by simp [DoorCutsKind.mask]), hx (!u) (!v) (by simp [DoorCutsKind.mask])⟩

/-- A link of a cut with three links and the two others. -/
theorem doorThrees_link_le (hx : DoorCutsNum (.three u v) o x) {a b : Bool} (m : (DoorCutsKind.three u v).mask a b = true) :
    x a b + 2 * o ≤ doorThreesSum u v x ∧ doorThreesSum u v x ≤ x a b + 4 * fullCutsBand * o := by
  obtain ⟨⟨m1, m1'⟩, ⟨m2, m2'⟩, ⟨m3, m3'⟩⟩ := doorThrees_num hx
  unfold doorThreesSum
  cases a <;> cases b <;> cases u <;> cases v <;> simp only [DoorCutsKind.mask, Bool.not_false, Bool.not_true] at * <;> first | (exact absurd m (by decide)) | (constructor <;> linarith)

/-- **An odd number of passages over a used link**: twice their weight, less the savings, is at least twice that link. -/
theorem doorThrees_odd_at (hx : DoorCutsNum κ o x) (o0 : 0 < o) (hn : ∀ a b, n a b ≠ 0 → κ.mask a b = true) (h : Odd (doorCutsAll n)) {a b : Bool} (hab : n a b ≠ 0) :
    2 * x a b + doorCutsCap o n ≤ 2 * doorCutsOver n x := by
  have ge := doorCuts_over_ge hx hn hab
  by_cases c : doorCutsAll n = 1
  · have cap : doorCutsCap o n = 0 := by
      unfold doorCutsAll at c
      unfold doorCutsCap doorInnerCap
      rw [ite_eq_left (by omega), ite_eq_left (by omega), add_zero]
    rw [c] at ge; rw [cap]; push_cast at ge; linarith
  · have : (3 : ℝ) ≤ doorCutsAll n := by exact_mod_cast (show 3 ≤ doorCutsAll n by obtain ⟨m, hm⟩ := h; omega)
    have cap : doorCutsCap o n ≤ 4 * o := by unfold doorCutsCap; linarith [doorCuts_cap_le (A := n false false + n false true) (B := n true false + n true true) o0, doorCuts_cap_le (A := n false false + n true false) (B := n false true + n true true) o0]
    nlinarith

/-- At the port `u` with one link an odd number of passages uses that link. -/
theorem doorThrees_used_u (hn : ∀ a b, n a b ≠ 0 → (DoorCutsKind.three u v).mask a b = true) (h : Odd (n u false + n u true)) : n u (!v) ≠ 0 := by
  have z : n u v = 0 := by_contra fun c => by have := hn u v c; simp [DoorCutsKind.mask] at this
  intro c
  cases v <;> simp only [Bool.not_false, Bool.not_true] at c <;> rw [z, c] at h <;> exact absurd h (by decide)

/-- At the port `v` with one link an odd number of passages uses that link. -/
theorem doorThrees_used_v (hn : ∀ a b, n a b ≠ 0 → (DoorCutsKind.three u v).mask a b = true) (h : Odd (n false v + n true v)) : n (!u) v ≠ 0 := by
  have z : n u v = 0 := by_contra fun c => by have := hn u v c; simp [DoorCutsKind.mask] at this
  intro c
  cases u <;> simp only [Bool.not_false, Bool.not_true] at c <;> rw [z, c] at h <;> exact absurd h (by decide)

/-- **A link at a port with one link** costs no choice of the port on a walk (`e = 0`). -/
theorem doorThrees_walk_unique (hx : DoorCutsNum (.three u v) o x) (o0 : 0 < o) {a b : Bool} (m : (DoorCutsKind.three u v).mask a b = true) (hab : ¬ (a = !u ∧ b = !v)) :
    DoorCutsWalkOk (.three u v) False o 0 0 (x a b) x := by
  obtain ⟨⟨m1, m1'⟩, ⟨m2, m2'⟩, ⟨m3, m3'⟩⟩ := doorThrees_num hx
  have xb := (hx a b m).2
  unfold fullCutsBand at *
  refine ⟨fun a' b' m' => ?_, fun s n1 n2 => ?_, fun h => h.elim⟩
  · have := (hx a' b' m').1; linarith
  · cases s <;> cases u <;> cases v <;> cases a <;> cases b <;> simp only [DoorCutsKind.mask, Bool.not_false, Bool.not_true] at * <;>
      first | (exact absurd m (by decide)) | (exact absurd n1 (by decide)) | (exact absurd n2 (by decide)) | (exact absurd hab (by decide)) | linarith

/-- **The least link at the port where the robot stands** costs no choice of the port either, if the robot may go on from both ports behind the cut. -/
theorem doorThrees_walk_port (hs : ¬ κ.Solo) (hx : DoorCutsNum κ o x) (o0 : 0 < o) (a : Bool) : DoorCutsWalkOk κ False o 0 0 (doorCutsLow κ x a) x := by
  refine doorCuts_walk_free hx o0 not_false (doorCuts_low_num hs hx a).2 fun s m1 m2 => ?_
  cases a
  exacts [Or.inl (doorCuts_low_le m1), Or.inr (doorCuts_low_le m2)]

end Walk

/-! ## The least number of missing links -/

section Least

variable {N : ℕ} {κ κ' : ℕ → DoorCutsKind} {l r l₁ r₁ : ℕ → Bool} {i : ℕ} {x : Bool}

/-- **A missing link** from `a` to `b` counts `1`, and `2` at a single link. -/
def doorThreesMiss (κ : DoorCutsKind) (a b : Bool) : ℕ := if κ.mask a b = true then 0 else match κ with
  | .one _ _ => 2
  | _ => 1

theorem doorThrees_miss_zero {κ : DoorCutsKind} {a b : Bool} (h : κ.mask a b = true) : doorThreesMiss κ a b = 0 := ite_eq_left h

theorem doorThrees_miss_open {κ : DoorCutsKind} (hs : ¬ κ.Solo) (a b : Bool) : doorThreesMiss κ a b ≤ 1 := by
  unfold doorThreesMiss
  cases κ with
  | one c d => exact absurd ⟨c, d, rfl⟩ hs
  | _ => split_ifs <;> simp

theorem doorThrees_miss_one {κ : DoorCutsKind} (hs : ¬ κ.Solo) {a b : Bool} (h : ¬ κ.mask a b = true) : doorThreesMiss κ a b = 1 := by
  unfold doorThreesMiss
  rw [ite_eq_right h]
  cases κ with
  | one c d => exact absurd ⟨c, d, rfl⟩ hs
  | _ => rfl

theorem doorThrees_miss_solo {a b c d : Bool} (h : ¬ (a = c ∧ b = d)) : doorThreesMiss (.one c d) a b = 2 := by
  revert a b c d; decide

theorem doorThrees_miss_rev (κ : DoorCutsKind) (a b : Bool) : doorThreesMiss κ.rev a b = doorThreesMiss κ b a := by
  cases κ with
  | one c d => revert a b c d; decide
  | pair => revert a b; decide
  | three c d => revert a b c d; decide
  | full => rfl

/-- The least number of missing links on `n` cuts before the end, from the port `x`. -/
def doorThreesLeast (N : ℕ) (κ : ℕ → DoorCutsKind) (l r : ℕ → Bool) : ℕ → Bool → ℕ
  | 0, _ => 0
  | n + 1, x => min (doorThreesMiss (κ (N - (n + 1))) (x ^^ (l (N - (n + 1)) ^^ r (N - (n + 1)))) false + doorThreesLeast N κ l r n false)
      (doorThreesMiss (κ (N - (n + 1))) (x ^^ (l (N - (n + 1)) ^^ r (N - (n + 1)))) true + doorThreesLeast N κ l r n true)

/-- **The least number of missing links** that a walk with the modes of the sides `l`, `r` needs from the port `x` of part `i` to the end of the row.  It may choose the ports where it arrives. -/
def doorThreesV (N : ℕ) (κ : ℕ → DoorCutsKind) (l r : ℕ → Bool) (i : ℕ) (x : Bool) : ℕ := doorThreesLeast N κ l r (N - i) x

theorem doorThrees_V_last (x : Bool) : doorThreesV N κ l r N x = 0 := by unfold doorThreesV; rw [Nat.sub_self]; rfl

theorem doorThrees_V_step (hi : i < N) (x : Bool) : doorThreesV N κ l r i x =
    min (doorThreesMiss (κ i) (x ^^ (l i ^^ r i)) false + doorThreesV N κ l r (i + 1) false) (doorThreesMiss (κ i) (x ^^ (l i ^^ r i)) true + doorThreesV N κ l r (i + 1) true) := by
  unfold doorThreesV
  obtain ⟨n, hn⟩ : ∃ n, N - i = n + 1 := ⟨N - i - 1, by omega⟩
  have e1 : N - (i + 1) = n := by omega
  have e2 : N - (n + 1) = i := by omega
  rw [hn, e1, doorThreesLeast, e2]

theorem doorThrees_V_le (hi : i < N) (x c : Bool) : doorThreesV N κ l r i x ≤ doorThreesMiss (κ i) (x ^^ (l i ^^ r i)) c + doorThreesV N κ l r (i + 1) c := by
  rw [doorThrees_V_step hi]
  cases c
  exacts [min_le_left _ _, min_le_right _ _]

theorem doorThrees_V_get (hi : i < N) (x : Bool) : ∃ c, doorThreesV N κ l r i x = doorThreesMiss (κ i) (x ^^ (l i ^^ r i)) c + doorThreesV N κ l r (i + 1) c := by
  rw [doorThrees_V_step hi]
  rcases min_choice (doorThreesMiss (κ i) (x ^^ (l i ^^ r i)) false + doorThreesV N κ l r (i + 1) false) (doorThreesMiss (κ i) (x ^^ (l i ^^ r i)) true + doorThreesV N κ l r (i + 1) true) with e | e
  exacts [⟨false, e⟩, ⟨true, e⟩]

theorem doorThrees_V_link (hi : i < N) {x c : Bool} (m : (κ i).mask (x ^^ (l i ^^ r i)) c = true) : doorThreesV N κ l r i x ≤ doorThreesV N κ l r (i + 1) c := by
  have := doorThrees_V_le (κ := κ) (l := l) (r := r) hi x c
  rwa [doorThrees_miss_zero m, zero_add] at this

theorem doorThrees_V_congr (h1 : ∀ i < N, κ i = κ' i) (h2 : ∀ i ≤ N, l i = l₁ i ∧ r i = r₁ i) : ∀ n i, i + n = N → ∀ x, doorThreesV N κ l r i x = doorThreesV N κ' l₁ r₁ i x := by
  intro n
  induction n with
  | zero => rintro i rfl x; simp only [Nat.add_zero, doorThrees_V_last]
  | succ n ih =>
    intro i hi x
    rw [doorThrees_V_step (κ := κ) (l := l) (r := r) (show i < N by omega), doorThrees_V_step (κ := κ') (l := l₁) (r := r₁) (show i < N by omega), ih (i + 1) (by omega), ih (i + 1) (by omega), h1 i (by omega), (h2 i (by omega)).1, (h2 i (by omega)).2]

theorem doorThrees_xor (a b : Bool) : (a ^^ (a ^^ b)) = b := by cases a <;> cases b <;> rfl

theorem doorThrees_xor' (a b : Bool) : ((a ^^ b) ^^ b) = a := by cases a <;> cases b <;> rfl

/-- Along the sides themselves. -/
theorem doorThrees_V_side (hi : i < N) : doorThreesV N κ l r i (l i) ≤ doorThreesMiss (κ i) (r i) (l (i + 1)) + doorThreesV N κ l r (i + 1) (l (i + 1)) := by
  have := doorThrees_V_le (κ := κ) (l := l) (r := r) hi (l i) (l (i + 1))
  rwa [doorThrees_xor] at this

/-- Before an open cut the two ports differ by at most `1`. -/
theorem doorThrees_V_near (hi : i < N) (hs : ¬ (κ i).Solo) (x c : Bool) : doorThreesV N κ l r i x ≤ 1 + doorThreesV N κ l r (i + 1) c :=
  (doorThrees_V_le hi x c).trans (Nat.add_le_add_right (doorThrees_miss_open hs _ _) _)

theorem doorThrees_side_solo (T : DoorCutsSides N κ true l r) (hi : i < N) {a b : Bool} (hk : κ i = .one a b) : r i = a ∧ l (i + 1) = b := by
  have := (T i hi).1 a b hk
  simpa using this

/-- **The sides of a tour that walks are never far from the best port.** -/
theorem doorThrees_V_two (T : DoorCutsSides N κ true l r) : ∀ n i, i + n = N → ∀ x, doorThreesV N κ l r i (l i) ≤ doorThreesV N κ l r i x + 1 := by
  intro n
  induction n with
  | zero => rintro i rfl x; simp only [Nat.add_zero, doorThrees_V_last]; omega
  | succ n ih =>
    intro i hi x
    have hi' : i < N := by omega
    obtain ⟨c, hc⟩ := doorThrees_V_get (κ := κ) (l := l) (r := r) hi' x
    by_cases hs : (κ i).Solo
    · obtain ⟨a, b, hk⟩ := hs
      obtain ⟨e1, e2⟩ := doorThrees_side_solo T hi' hk
      have h1 := doorThrees_V_side (κ := κ) (l := l) (r := r) hi'
      rw [doorThrees_miss_zero (by rw [hk, e1, e2]; simp [DoorCutsKind.mask]), zero_add] at h1
      have := ih (i + 1) (by omega) c
      omega
    · have := doorThrees_V_near (l := l) (r := r) hi' hs (l i) c
      omega

theorem doorThrees_V_solo (T : DoorCutsSides N κ true l r) (hi : i < N) (hs : (κ i).Solo) :
    doorThreesV N κ l r i (l i) = doorThreesV N κ l r (i + 1) (l (i + 1)) ∧ doorThreesV N κ l r i (l i) + 1 ≤ doorThreesV N κ l r i (!l i) := by
  obtain ⟨a, b, hk⟩ := hs
  obtain ⟨e1, e2⟩ := doorThrees_side_solo T hi hk
  have h1 := doorThrees_V_side (κ := κ) (l := l) (r := r) hi
  rw [doorThrees_miss_zero (by rw [hk, e1, e2]; simp [DoorCutsKind.mask]), zero_add] at h1
  have two := doorThrees_V_two T (N - (i + 1)) (i + 1) (by omega)
  obtain ⟨c, hc⟩ := doorThrees_V_get (κ := κ) (l := l) (r := r) hi (l i)
  obtain ⟨d, hd⟩ := doorThrees_V_get (κ := κ) (l := l) (r := r) hi (!l i)
  rw [hk] at hc hd
  rw [doorThrees_miss_solo (fun h => by have := h.1; rw [← e1] at this; revert this; cases l i <;> cases r i <;> decide)] at hd
  have t1 := two c
  have t2 := two d
  refine ⟨le_antisymm h1 ?_, by omega⟩
  by_cases e : c = b
  · rw [hc, e2, e]; omega
  · rw [doorThrees_miss_solo fun h => e h.2] at hc
    omega

/-- **Only pairs up to the next single link.** -/
def DoorThreesPlain (N : ℕ) (κ : ℕ → DoorCutsKind) (i : ℕ) : Prop := ∃ s, i ≤ s ∧ s < N ∧ (κ s).Solo ∧ ∀ t, i ≤ t → t < s → κ t = .pair

theorem DoorThreesPlain.step (h : DoorThreesPlain N κ (i + 1)) (hk : κ i = .pair) : DoorThreesPlain N κ i := by
  obtain ⟨s, h1, h2, h3, h4⟩ := h
  refine ⟨s, by omega, h2, h3, fun t t1 t2 => ?_⟩
  rcases t1.eq_or_lt with rfl | t1
  exacts [hk, h4 t t1 t2]

/-- Then only the side of the tour is right. -/
theorem doorThrees_V_plain (T : DoorCutsSides N κ true l r) (h : DoorThreesPlain N κ i) : doorThreesV N κ l r i (l i) + 1 ≤ doorThreesV N κ l r i (!l i) := by
  obtain ⟨s, h1, h2, h3, h4⟩ := h
  obtain ⟨n, rfl⟩ : ∃ n, s = i + n := ⟨s - i, by omega⟩
  induction n generalizing i with
  | zero => exact (doorThrees_V_solo T h2 h3).2
  | succ n ih =>
    have hi : i < N := by omega
    have := ih (i := i + 1) (by omega) (by omega) (by rwa [show i + 1 + n = i + (n + 1) by omega]) fun t t1 t2 => h4 t (by omega) (by omega)
    have hk := h4 i le_rfl (by omega)
    have e := (T i hi).2 hk
    have a := doorThrees_V_side (κ := κ) (l := l) (r := r) hi
    rw [doorThrees_miss_zero (by rw [hk, e]; simp [DoorCutsKind.mask]), zero_add] at a
    obtain ⟨d, hd⟩ := doorThrees_V_get (κ := κ) (l := l) (r := r) hi (!l i)
    by_cases c : d = l (i + 1)
    · rw [doorThrees_miss_one (doorCuts_not_solo (Or.inl hk)) (by rw [hk, c, ← e]; simp only [DoorCutsKind.mask]; cases l i <;> cases r i <;> decide), c] at hd
      omega
    · have : d = !l (i + 1) := by cases d <;> cases h : l (i + 1) <;> simp_all
      rw [this] at hd
      omega

theorem doorThrees_open_back {κ : DoorCutsKind} (hs : ¬ κ.Solo) (c : Bool) : ∃ a, κ.mask a c = true := by
  obtain ⟨a, m, -⟩ := doorCuts_low_get (κ := κ.rev) (by rwa [doorCuts_solo_rev]) (fun _ _ => 0) c
  exact ⟨a, by rwa [doorCuts_mask_rev] at m⟩

/-- Before an open cut the best port is at least as good as behind it. -/
theorem doorThrees_V_min (hi : i < N) (hs : ¬ (κ i).Solo) :
    min (doorThreesV N κ l r i false) (doorThreesV N κ l r i true) ≤ min (doorThreesV N κ l r (i + 1) false) (doorThreesV N κ l r (i + 1) true) := by
  have : ∀ c, min (doorThreesV N κ l r i false) (doorThreesV N κ l r i true) ≤ doorThreesV N κ l r (i + 1) c := fun c => by
    obtain ⟨a, m⟩ := doorThrees_open_back hs c
    have := doorThrees_V_link (κ := κ) (l := l) (r := r) hi (x := a ^^ (l i ^^ r i)) (c := c) (by rwa [doorThrees_xor'])
    refine le_trans ?_ this
    cases (a ^^ (l i ^^ r i))
    exacts [min_le_left _ _, min_le_right _ _]
  exact le_min (this _) (this _)

theorem doorThrees_min_le (x : Bool) : min (doorThreesV N κ l r i false) (doorThreesV N κ l r i true) ≤ doorThreesV N κ l r i x := by
  cases x
  exacts [min_le_left _ _, min_le_right _ _]

/-- **At most one missing link in each run.** -/
theorem doorThrees_few (T : DoorCutsSides N κ true l r) (first : (κ 0).Solo) (last : (κ (N - 1)).Solo) (N0 : 0 < N) : doorThreesV N κ l r 0 (l 0) + 1 ≤ doorCutsSolos N κ 0 := by
  have claim : ∀ n i, i + n = N → i = N ∨ ∃ x, doorThreesV N κ l r i x + 1 ≤ doorCutsSolos N κ i := by
    intro n
    induction n with
    | zero => intro i hi; exact Or.inl (by omega)
    | succ n ih =>
      intro i hi
      have hi' : i < N := by omega
      have solo := doorCuts_solos_step (κ := κ) hi'
      refine Or.inr ?_
      by_cases hs : (κ i).Solo
      · refine ⟨l i, ?_⟩
        rw [solo.1 hs, (doorThrees_V_solo T hi' hs).1]
        rcases ih (i + 1) (by omega) with e | ⟨x, hx⟩
        · rw [e, doorThrees_V_last]; omega
        · have := doorThrees_V_two T (N - (i + 1)) (i + 1) (by omega) x
          omega
      · rcases ih (i + 1) (by omega) with e | ⟨x, hx⟩
        · exact absurd (by rwa [show N - 1 = i by omega] at last) hs
        · obtain ⟨a, m⟩ := doorThrees_open_back hs x
          refine ⟨a ^^ (l i ^^ r i), ?_⟩
          have := doorThrees_V_link (κ := κ) (l := l) (r := r) hi' (x := a ^^ (l i ^^ r i)) (c := x) (by rwa [doorThrees_xor'])
          rw [solo.2 hs]; omega
  rcases claim N 0 (by omega) with e | ⟨x, hx⟩
  · omega
  · have := (doorThrees_V_solo T N0 first).2
    have : doorThreesV N κ l r 0 (l 0) ≤ doorThreesV N κ l r 0 x := by
      by_cases e : x = l 0
      · rw [e]
      · rw [show x = !l 0 by cases x <;> cases h : l 0 <;> simp_all]; omega
    omega

/-- The missing links of the arrival ports `σ` from part `i` on. -/
def doorThreesPath (N : ℕ) (κ : ℕ → DoorCutsKind) (l r σ : ℕ → Bool) (i : ℕ) : ℕ := ∑ j ∈ Finset.Ico i N, doorThreesMiss (κ j) (σ j ^^ (l j ^^ r j)) (σ (j + 1))

theorem doorThrees_path_low (σ : ℕ → Bool) : ∀ n i, i + n = N → doorThreesV N κ l r i (σ i) ≤ doorThreesPath N κ l r σ i := by
  intro n
  induction n with
  | zero => rintro i rfl; simp only [Nat.add_zero, doorThrees_V_last]; exact Nat.zero_le _
  | succ n ih =>
    intro i hi
    have := ih (i + 1) (by omega)
    have := doorThrees_V_le (κ := κ) (l := l) (r := r) (show i < N by omega) (σ i) (σ (i + 1))
    unfold doorThreesPath at *
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    omega

theorem doorThrees_path_get : ∀ n i, i + n = N → ∀ x, ∃ σ : ℕ → Bool, σ i = x ∧ doorThreesPath N κ l r σ i = doorThreesV N κ l r i x := by
  intro n
  induction n with
  | zero => rintro i rfl x; exact ⟨fun _ => x, rfl, by simp [doorThreesPath, doorThrees_V_last]⟩
  | succ n ih =>
    intro i hi x
    obtain ⟨c, hc⟩ := doorThrees_V_get (κ := κ) (l := l) (r := r) (show i < N by omega) x
    obtain ⟨σ, h1, h2⟩ := ih (i + 1) (by omega) c
    refine ⟨Function.update σ i x, Function.update_self _ _ _, ?_⟩
    unfold doorThreesPath at *
    rw [Finset.sum_eq_sum_Ico_succ_bot (show i < N by omega), Function.update_self, Function.update_of_ne (by omega), h1, hc, ← h2]
    refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
    have := Finset.mem_Ico.1 hj
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

theorem doorThrees_back_le (x : Bool) : ∃ y, doorThreesV N (doorCutsBack N κ) (fun j => r (N - j)) (fun j => l (N - j)) 0 y ≤ doorThreesV N κ l r 0 x := by
  obtain ⟨σ, -, h⟩ := doorThrees_path_get (N := N) (κ := κ) (l := l) (r := r) N 0 (by omega) x
  refine ⟨_, (doorThrees_path_low (N := N) (κ := doorCutsBack N κ) (l := fun j => r (N - j)) (r := fun j => l (N - j)) (fun j => σ (N - j) ^^ (l (N - j) ^^ r (N - j))) N 0 (by omega)).trans (le_of_eq ?_)⟩
  rw [← h]
  unfold doorThreesPath
  rw [← Finset.range_eq_Ico, ← Finset.sum_range_reflect _ N]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  unfold doorCutsBack
  rw [doorThrees_miss_rev]
  simp only [show N - (N - 1 - j) = j + 1 by omega, show N - (N - 1 - j + 1) = j by omega, show N - 1 - (N - 1 - j) = j by omega]
  congr 1
  cases σ (j + 1) <;> cases l (j + 1) <;> cases r (j + 1) <;> rfl

theorem doorThrees_V_first (T : DoorCutsSides N κ true l r) (first : (κ 0).Solo) (N0 : 0 < N) (x : Bool) : doorThreesV N κ l r 0 (l 0) ≤ doorThreesV N κ l r 0 x := by
  have := (doorThrees_V_solo T N0 first).2
  by_cases e : x = l 0
  · rw [e]
  · rw [show x = !l 0 by cases x <;> cases h : l 0 <;> simp_all]; omega

theorem doorThrees_ends (first : (κ 0).Solo) (last : (κ (N - 1)).Solo) : (doorCutsBack N κ 0).Solo ∧ (doorCutsBack N κ (N - 1)).Solo := by
  unfold doorCutsBack
  rw [doorCuts_solo_rev, doorCuts_solo_rev, Nat.sub_self]
  exact ⟨last, first⟩

/-- **The number of missing links is the same from both ends.** -/
theorem doorThrees_V_back (T : DoorCutsSides N κ true l r) (first : (κ 0).Solo) (last : (κ (N - 1)).Solo) (N0 : 0 < N) :
    doorThreesV N (doorCutsBack N κ) (fun j => r (N - j)) (fun j => l (N - j)) 0 (r (N - 0)) = doorThreesV N κ l r 0 (l 0) := by
  obtain ⟨f1, f2⟩ := doorThrees_ends first last
  obtain ⟨y, hy⟩ := doorThrees_back_le (N := N) (κ := κ) (l := l) (r := r) (l 0)
  obtain ⟨z, hz⟩ := doorThrees_back_le (N := N) (κ := doorCutsBack N κ) (l := fun j => r (N - j)) (r := fun j => l (N - j)) (r (N - 0))
  refine le_antisymm ((doorThrees_V_first T.rev f1 N0 y).trans hy) ((doorThrees_V_first T first N0 z).trans (le_trans (le_of_eq ?_) hz))
  refine doorThrees_V_congr (fun i hi => (doorCuts_back_back hi).symm) (fun i hi => ?_) N 0 (by omega) z
  simp only [show N - (N - i) = i by omega, and_self]

end Least

/-! ## What offline pays at a cut, and what the robot owes from a part on -/

section Account

/-- **Offline passes a cut an odd number of times**, with odd numbers at the ports `r` and `l`: `A` is at least twice the weight of its passages, less the savings of the parts. -/
structure DoorThreesOdd (κ : DoorCutsKind) (o : ℝ) (x : Bool → Bool → ℝ) (r l : Bool) (A : ℝ) : Prop where
  one : ∀ a b, κ = .one a b → x a b + o ≤ A ∧ 2 * x a b ≤ A
  link : ¬ κ.Solo → ∃ a b, κ.mask a b = true ∧ 2 * x a b ≤ A
  bad : ∀ u v, κ = .three u v → r = u → l = v → 2 * doorThreesSum u v x - 4 * o ≤ A
  left : ∀ u v, κ = .three u v → r = u → 2 * x u (!v) ≤ A
  right : ∀ u v, κ = .three u v → l = v → 2 * x (!u) v ≤ A

/-- **Offline passes a cut an even number of times**, or leaves it out. -/
structure DoorThreesEven (κ : DoorCutsKind) (o : ℝ) (x : Bool → Bool → ℝ) (A : ℝ) : Prop where
  one : ∀ a b, κ = .one a b → x a b + 3 * o ≤ A ∧ 2 * x a b + 2 * o ≤ A
  walk : ¬ κ.Solo → ∀ e π c, DoorCutsWalkOk κ False o e π c x → c + o ≤ A + π + e * o + 4 / 10000000000 * o
  round : ¬ κ.Solo → ∀ e c, DoorCutsRoundOk κ False o e c x → c ≤ A + e * o + 4 / 10000000000 * o

theorem DoorThreesOdd.back {κ : DoorCutsKind} {o : ℝ} {x : Bool → Bool → ℝ} {r l : Bool} {A : ℝ} (h : DoorThreesOdd κ o x r l A) : DoorThreesOdd κ.rev o (fun a b => x b a) l r A := by
  refine ⟨fun a b e => h.one b a (doorCuts_rev_eq.1 e), fun hs => ?_, fun u v e h1 h2 => ?_, fun u v e h1 => h.right v u (doorCuts_rev_eq.1 e) h1, fun u v e h1 => h.left v u (doorCuts_rev_eq.1 e) h1⟩
  · rw [doorCuts_solo_rev] at hs
    obtain ⟨a, b, m, hab⟩ := h.link hs
    exact ⟨b, a, by rwa [doorCuts_mask_rev], hab⟩
  · have := h.bad v u (doorCuts_rev_eq.1 e) h2 h1
    unfold doorThreesSum at *
    linarith

theorem DoorThreesEven.back {κ : DoorCutsKind} {o : ℝ} {x : Bool → Bool → ℝ} {A : ℝ} (h : DoorThreesEven κ o x A) : DoorThreesEven κ.rev o (fun a b => x b a) A :=
  ⟨fun a b e => h.one b a (doorCuts_rev_eq.1 e), fun hs e π c W => h.walk (by rwa [doorCuts_solo_rev] at hs) e π c (W.rev id), fun hs e c W => h.round (by rwa [doorCuts_solo_rev] at hs) e c (W.rev id)⟩

variable {N : ℕ} {κ : ℕ → DoorCutsKind} {l r l' r' : ℕ → Bool} {o : ℝ} {X : ℕ → Bool → Bool → ℝ} {i e e₁ e' : ℕ} {x c : Bool} {t : Bool} {z k : ℝ}

/-- What offline's own missing links count from part `i` on, against a robot that has no detour before it (`false`) or one (`true`). -/
def doorThreesDue (N : ℕ) (κ : ℕ → DoorCutsKind) (l r : ℕ → Bool) (i : ℕ) (t : Bool) : ℕ :=
  doorThreesV N κ l r i (l i) + bif t then doorThreesV N κ l r i (l i) else min (doorThreesV N κ l r i false) (doorThreesV N κ l r i true) + 1

/-- **What the robot owes from the port `x` of part `i` on**, if it pays `z` for the cuts from `i` on.  `t` says that it still has a detour before it in this run, and `e` that it has a link without a choice before it. -/
structure DoorThreesTail (N : ℕ) (κ : ℕ → DoorCutsKind) (o : ℝ) (l r : ℕ → Bool) (X : ℕ → Bool → Bool → ℝ) (i : ℕ) (x : Bool) (t : Bool) (e : ℕ) (z : ℝ) : Prop where
  low : z ≤ 9 * ((N : ℝ) - i) * o
  odd : ∀ (A : ℕ → ℝ) (l' r' : ℕ → Bool), DoorCutsSides N κ true l' r' → (∀ j, i ≤ j → j < N → DoorThreesOdd (κ j) o (X j) (r' j) (l' (j + 1)) (A j)) →
    z + (doorThreesDue N κ l' r' i t : ℝ) * o ≤ ∑ j ∈ Finset.Ico i N, A j + 2 * (doorThreesV N κ l r i x : ℝ) * o + ((N : ℝ) - i) * (4 / 10000000000 * o)
  even : ∀ A : ℕ → ℝ, (∀ j, i ≤ j → j < N → DoorThreesEven (κ j) o (X j) (A j)) →
    z + ((N : ℝ) - i + doorCutsSolos N κ i + 1) * o ≤ ∑ j ∈ Finset.Ico i N, A j + (2 * (doorThreesV N κ l r i x : ℝ) + e) * o + ((N : ℝ) - i) * (4 / 10000000000 * o)

theorem doorThrees_cast {a b : ℕ} (o0 : 0 < o) (h : a ≤ b) : (a : ℝ) * o ≤ b * o := mul_le_mul_of_nonneg_right (by exact_mod_cast h) o0.le

/-- A robot with a detour before it owes the least. -/
theorem DoorThreesTail.weak (o0 : 0 < o) (hi : i ≤ N) (he : e ≤ 1) (h : DoorThreesTail N κ o l r X i x t e z) : DoorThreesTail N κ o l r X i x true 1 z := by
  refine ⟨h.low, fun A l' r' T hA => ?_, fun A hA => ?_⟩
  · have a := h.odd A l' r' T hA
    have two := doorThrees_V_two T (N - i) i (by omega)
    have : doorThreesDue N κ l' r' i true ≤ doorThreesDue N κ l' r' i t := by
      unfold doorThreesDue
      cases t
      · have t1 := two false
        have t2 := two true
        simp only [Bool.cond_true, Bool.cond_false]; omega
      · exact le_rfl
    have := doorThrees_cast o0 this
    linarith
  · have a := h.even A hA
    have := doorThrees_cast o0 he
    push_cast at this ⊢
    linarith

/-- Offline has no link between its odd ports: they are the bad ports of a cut with three links. -/
theorem doorThrees_bad_of (T : DoorCutsSides N κ true l r) (hi : i < N) (h : ¬ (κ i).mask (r i) (l (i + 1)) = true) (hs : ¬ (κ i).Solo) : κ i = .three (r i) (l (i + 1)) := by
  rcases doorCuts_kinds (κ i) with h' | h' | h' | ⟨u, v, h'⟩
  · exact absurd h' hs
  · exact absurd (by rw [h', (T i hi).2 h']; simp [DoorCutsKind.mask]) h
  · exact absurd (by rw [h']; rfl) h
  · rw [h'] at h ⊢
    simp only [DoorCutsKind.mask, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]

/-- **One step over one link.** -/
theorem DoorThreesTail.link (o0 : 0 < o) (hi : i < N) (hs : ¬ (κ i).Solo) (hx : DoorCutsNum (κ i) o (X i)) {a b : Bool} (m : (κ i).mask a b = true) (hk : k = X i a b)
    (W : DoorCutsWalkOk (κ i) False o e₁ 0 k (X i)) (hv : doorThreesV N κ l r (i + 1) c ≤ doorThreesV N κ l r i x) (he : e₁ + e ≤ e')
    (ht : t = true → ∀ u v, κ i = .three u v → k + 2 * o ≤ 2 * doorThreesSum u v (X i) - 4 * o) (h : DoorThreesTail N κ o l r X (i + 1) c t e z) : DoorThreesTail N κ o l r X i x t e' (k + z) := by
  have kb := (hx a b m).2
  rw [← hk] at kb
  have hv := doorThrees_cast o0 hv
  unfold fullCutsBand at kb
  refine ⟨?_, fun A l' r' T hA => ?_, fun A hA => ?_⟩
  · have := h.low; push_cast at this; linarith
  · have h0 := h.odd A l' r' T fun j h1 h2 => hA j (by omega) h2
    have c0 := hA i le_rfl hi
    have v1 := doorThrees_V_side (κ := κ) (l := l') (r := r') hi
    have m1 := doorThrees_V_min (κ := κ) (l := l') (r := r') hi hs
    rw [Finset.sum_eq_sum_Ico_succ_bot hi]
    push_cast at h0
    by_cases g : (κ i).mask (r' i) (l' (i + 1)) = true
    · rw [doorThrees_miss_zero g, zero_add] at v1
      have : doorThreesDue N κ l' r' i t ≤ doorThreesDue N κ l' r' (i + 1) t := by
        unfold doorThreesDue
        cases t <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
      have := doorThrees_cast o0 this
      obtain ⟨a', b', m', h'⟩ := c0.link hs
      have := (hx a' b' m').1
      linarith
    · have hb := doorThrees_bad_of T hi g hs
      have b0 := c0.bad _ _ hb rfl rfl
      have v2 := doorThrees_miss_open hs (r' i) (l' (i + 1))
      cases t
      · have : doorThreesDue N κ l' r' i false ≤ doorThreesDue N κ l' r' (i + 1) false + 1 := by
          unfold doorThreesDue
          simp only [Bool.cond_false]; omega
        have := doorThrees_cast o0 this
        push_cast at this
        have l1 := (doorThrees_link_le (hb ▸ hx) (hb ▸ m)).1
        have := (hx a b m).1
        rw [← hk] at l1 this
        linarith
      · have : doorThreesDue N κ l' r' i true ≤ doorThreesDue N κ l' r' (i + 1) true + 2 := by
          unfold doorThreesDue
          simp only [Bool.cond_true]; omega
        have := doorThrees_cast o0 this
        push_cast at this
        have := ht rfl _ _ hb
        linarith
  · have h0 := h.even A fun j h1 h2 => hA j (by omega) h2
    have := (hA i le_rfl hi).walk hs _ _ _ W
    have he := doorThrees_cast o0 he
    rw [Finset.sum_eq_sum_Ico_succ_bot hi, (doorCuts_solos_step hi).2 hs]
    push_cast at h0 he
    linarith

/-- **One step over a single link**: a new run begins behind it. -/
theorem DoorThreesTail.solo (o0 : 0 < o) (hi : i < N) {a b : Bool} (hk : κ i = .one a b) (hx : DoorCutsNum (κ i) o (X i)) (hv : doorThreesV N κ l r (i + 1) c ≤ doorThreesV N κ l r i x)
    (h : DoorThreesTail N κ o l r X (i + 1) c true 1 z) : DoorThreesTail N κ o l r X i x false 0 (X i a b + z) := by
  have hs : (κ i).Solo := ⟨a, b, hk⟩
  have kb := (hx a b (by rw [hk]; simp [DoorCutsKind.mask])).2
  have hv := doorThrees_cast o0 hv
  unfold fullCutsBand at kb
  refine ⟨?_, fun A l' r' T hA => ?_, fun A hA => ?_⟩
  · have := h.low; push_cast at this; linarith
  · have h0 := h.odd A l' r' T fun j h1 h2 => hA j (by omega) h2
    have c0 := ((hA i le_rfl hi).one a b hk).1
    have v1 := (doorThrees_V_solo T hi hs).1
    have m1 := doorThrees_min_le (N := N) (κ := κ) (l := l') (r := r') (i := i) (l' i)
    have : doorThreesDue N κ l' r' i false ≤ doorThreesDue N κ l' r' (i + 1) true + 1 := by
      unfold doorThreesDue
      simp only [Bool.cond_true, Bool.cond_false]; omega
    have := doorThrees_cast o0 this
    rw [Finset.sum_eq_sum_Ico_succ_bot hi]
    push_cast at h0 this
    linarith
  · have h0 := h.even A fun j h1 h2 => hA j (by omega) h2
    have := ((hA i le_rfl hi).one a b hk).1
    rw [Finset.sum_eq_sum_Ico_succ_bot hi, (doorCuts_solos_step hi).1 hs]
    push_cast at h0 ⊢
    linarith

/-- **The detour**: three passages over a cut with three links, where `DoorThreesRule` says so or behind the last chance. -/
theorem DoorThreesTail.detour (o0 : 0 < o) (hi : i < N) {u v : Bool} (hk : κ i = .three u v) (hx : DoorCutsNum (κ i) o (X i)) (hv : doorThreesV N κ l r (i + 1) v + 1 ≤ doorThreesV N κ l r i x)
    (rule : DoorThreesRule o u v (X i) ∨ DoorThreesPlain N κ (i + 1)) (h : DoorThreesTail N κ o l r X (i + 1) v false 0 z) : DoorThreesTail N κ o l r X i x true 1 (doorThreesSum u v (X i) + z) := by
  have hs : ¬ (κ i).Solo := doorCuts_not_solo (Or.inr (Or.inr ⟨u, v, hk⟩))
  have hx' : DoorCutsNum (.three u v) o (X i) := hk ▸ hx
  obtain ⟨⟨p1, p1'⟩, ⟨p2, p2'⟩, ⟨p3, p3'⟩⟩ := doorThrees_num hx'
  have hv := doorThrees_cast o0 hv
  unfold fullCutsBand at p1' p2' p3'
  refine ⟨?_, fun A l' r' T hA => ?_, fun A hA => ?_⟩
  · have := h.low; push_cast at this; unfold doorThreesSum; linarith
  · have h0 := h.odd A l' r' T fun j h1 h2 => hA j (by omega) h2
    have c0 := hA i le_rfl hi
    have v1 := doorThrees_V_side (κ := κ) (l := l') (r := r') hi
    have n1 := doorThrees_V_near (κ := κ) (l := l') (r := r') hi hs (l' i) false
    have n2 := doorThrees_V_near (κ := κ) (l := l') (r := r') hi hs (l' i) true
    rw [Finset.sum_eq_sum_Ico_succ_bot hi]
    push_cast at h0 hv
    by_cases g : (κ i).mask (r' i) (l' (i + 1)) = true
    · rw [doorThrees_miss_zero g, zero_add] at v1
      by_cases q : doorThreesV N κ l' r' i (l' i) ≤ min (doorThreesV N κ l' r' (i + 1) false) (doorThreesV N κ l' r' (i + 1) true)
      · have : doorThreesDue N κ l' r' i true + 1 ≤ doorThreesDue N κ l' r' (i + 1) false := by
          unfold doorThreesDue
          simp only [Bool.cond_true, Bool.cond_false]; omega
        have due := doorThrees_cast o0 this
        obtain ⟨a', b', m', h'⟩ := c0.link hs
        have l1 := (doorThrees_link_le hx' (hk ▸ m')).2
        have := (hx a' b' m').1
        unfold fullCutsBand at l1
        push_cast at due
        linarith
      · have ru : r' i = u := by
          by_contra ne
          refine q (le_min ?_ ?_) <;> refine doorThrees_V_link hi ?_ <;> rw [doorThrees_xor, hk] <;> simp [DoorCutsKind.mask, ne]
        rcases rule with rule | pl
        · have : doorThreesDue N κ l' r' i true ≤ doorThreesDue N κ l' r' (i + 1) false := by
            unfold doorThreesDue
            simp only [Bool.cond_true, Bool.cond_false]; omega
          have := doorThrees_cast o0 this
          have := c0.left u v hk ru
          unfold doorThreesSum
          linarith
        · have pl := doorThrees_V_plain T pl
          exact absurd (le_min (by cases h : l' (i + 1) <;> rw [h] at pl v1 <;> simp only [Bool.not_false, Bool.not_true] at pl <;> omega)
            (by cases h : l' (i + 1) <;> rw [h] at pl v1 <;> simp only [Bool.not_false, Bool.not_true] at pl <;> omega)) q
    · have hb := doorThrees_bad_of T hi g hs
      have b0 := c0.bad u v hk (by rw [hk] at hb; cases hb; rfl) (by rw [hk] at hb; cases hb; rfl)
      have v2 := doorThrees_miss_open hs (r' i) (l' (i + 1))
      have : doorThreesDue N κ l' r' i true ≤ doorThreesDue N κ l' r' (i + 1) false + 1 := by
        unfold doorThreesDue
        simp only [Bool.cond_true, Bool.cond_false]; omega
      have := doorThrees_cast o0 this
      push_cast at this
      unfold doorThreesSum at *
      linarith
  · have h0 := h.even A fun j h1 h2 => hA j (by omega) h2
    have := (hA i le_rfl hi).walk hs 1 (2 * o) (doorThreesSum u v (X i)) (by rw [hk]; exact doorCuts_walk_bad hx' o0)
    rw [Finset.sum_eq_sum_Ico_succ_bot hi, (doorCuts_solos_step hi).2 hs]
    push_cast at h0 hv ⊢
    linarith

/-! ### Whole rows -/

/-- **What a walk through the whole row owes**, if it pays `z` for the cuts. -/
structure DoorThreesWalkRow (N : ℕ) (κ : ℕ → DoorCutsKind) (o : ℝ) (l r : ℕ → Bool) (X : ℕ → Bool → Bool → ℝ) (z : ℝ) : Prop where
  low : z ≤ 9 * N * o
  odd : ∀ (A : ℕ → ℝ) (l' r' : ℕ → Bool), DoorCutsSides N κ true l' r' → (∀ j < N, DoorThreesOdd (κ j) o (X j) (r' j) (l' (j + 1)) (A j)) →
    z + (2 * (doorThreesV N κ l' r' 0 (l' 0) : ℝ) + 1) * o ≤ ∑ j ∈ Finset.range N, A j + 2 * (doorThreesV N κ l r 0 (l 0) : ℝ) * o + N * (4 / 10000000000 * o)
  even : ∀ A : ℕ → ℝ, (∀ j < N, DoorThreesEven (κ j) o (X j) (A j)) →
    z + ((N : ℝ) + doorCutsSolos N κ 0 + 1) * o ≤ ∑ j ∈ Finset.range N, A j + 2 * (doorThreesV N κ l r 0 (l 0) : ℝ) * o + N * (4 / 10000000000 * o)

/-- **What a round trip through the whole row owes**, if it pays `z` for the cuts. -/
structure DoorThreesRoundRow (N : ℕ) (κ : ℕ → DoorCutsKind) (o : ℝ) (X : ℕ → Bool → Bool → ℝ) (z : ℝ) : Prop where
  low : z ≤ 9 * N * o
  odd : ∀ (A : ℕ → ℝ) (l' r' : ℕ → Bool), DoorCutsSides N κ true l' r' → (∀ j < N, DoorThreesOdd (κ j) o (X j) (r' j) (l' (j + 1)) (A j)) →
    z + (2 * (doorThreesV N κ l' r' 0 (l' 0) : ℝ) + 2) * o ≤ ∑ j ∈ Finset.range N, A j + ((N : ℝ) + doorCutsSolos N κ 0) * o + N * (4 / 10000000000 * o)
  even : ∀ A : ℕ → ℝ, (∀ j < N, DoorThreesEven (κ j) o (X j) (A j)) →
    z + ((doorCutsSolos N κ 0 : ℝ) + 1) * o ≤ ∑ j ∈ Finset.range N, A j + N * (4 / 10000000000 * o)

theorem DoorThreesTail.row (h : DoorThreesTail N κ o l r X 0 (l 0) false 0 z) (first : (κ 0).Solo) (N0 : 0 < N) : DoorThreesWalkRow N κ o l r X z := by
  refine ⟨by simpa using h.low, fun A l' r' T hA => ?_, fun A hA => ?_⟩
  · have := h.odd A l' r' T fun j _ => hA j
    have e : doorThreesDue N κ l' r' 0 false = 2 * doorThreesV N κ l' r' 0 (l' 0) + 1 := by
      have a := doorThrees_V_first T first N0 false
      have b := doorThrees_V_first T first N0 true
      have := doorThrees_min_le (N := N) (κ := κ) (l := l') (r := r') (i := 0) (l' 0)
      unfold doorThreesDue
      simp only [Bool.cond_false]; omega
    rw [e, ← Finset.range_eq_Ico] at this
    push_cast at this
    linarith
  · have := h.even A fun j _ => hA j
    rw [← Finset.range_eq_Ico] at this
    push_cast at this
    linarith

theorem doorThrees_flip_odd {A : ℕ → ℝ} {X' : ℕ → Bool → Bool → ℝ} (hX : ∀ j < N, X' j = fun a b => X (N - 1 - j) b a) (hA : ∀ j < N, DoorThreesOdd (κ j) o (X j) (r' j) (l' (j + 1)) (A j)) :
    ∀ j < N, DoorThreesOdd (doorCutsBack N κ j) o (X' j) (l' (N - j)) (r' (N - (j + 1))) (A (N - 1 - j)) := fun j hj => by
  have := (hA (N - 1 - j) (by omega)).back
  rw [hX j hj, show N - j = N - 1 - j + 1 by omega, show N - (j + 1) = N - 1 - j by omega]
  exact this

theorem doorThrees_flip_even {A : ℕ → ℝ} {X' : ℕ → Bool → Bool → ℝ} (hX : ∀ j < N, X' j = fun a b => X (N - 1 - j) b a) (hA : ∀ j < N, DoorThreesEven (κ j) o (X j) (A j)) :
    ∀ j < N, DoorThreesEven (doorCutsBack N κ j) o (X' j) (A (N - 1 - j)) := fun j hj => by
  rw [hX j hj]
  exact (hA (N - 1 - j) (by omega)).back

/-- A walk from the other end owes the same. -/
theorem DoorThreesWalkRow.back {X' : ℕ → Bool → Bool → ℝ} (T : DoorCutsSides N κ true l r) (first : (κ 0).Solo) (last : (κ (N - 1)).Solo) (N0 : 0 < N) (hX : ∀ j < N, X' j = fun a b => X (N - 1 - j) b a)
    (h : DoorThreesWalkRow N (doorCutsBack N κ) o (fun j => r (N - j)) (fun j => l (N - j)) X' z) : DoorThreesWalkRow N κ o l r X z := by
  refine ⟨h.low, fun A l' r' T' hA => ?_, fun A hA => ?_⟩
  · have := h.odd (fun j => A (N - 1 - j)) _ _ T'.rev (doorThrees_flip_odd hX hA)
    rw [Finset.sum_range_reflect] at this
    simp only [doorThrees_V_back T first last N0, doorThrees_V_back T' first last N0] at this
    exact this
  · have := h.even (fun j => A (N - 1 - j)) (doorThrees_flip_even hX hA)
    rw [Finset.sum_range_reflect, doorCuts_solos_rev] at this
    simp only [doorThrees_V_back T first last N0] at this
    exact this

/-- A round trip from the other end owes the same. -/
theorem DoorThreesRoundRow.back {X' : ℕ → Bool → Bool → ℝ} (first : (κ 0).Solo) (last : (κ (N - 1)).Solo) (N0 : 0 < N) (hX : ∀ j < N, X' j = fun a b => X (N - 1 - j) b a)
    (h : DoorThreesRoundRow N (doorCutsBack N κ) o X' z) : DoorThreesRoundRow N κ o X z := by
  refine ⟨h.low, fun A l' r' T' hA => ?_, fun A hA => ?_⟩
  · have := h.odd (fun j => A (N - 1 - j)) _ _ T'.rev (doorThrees_flip_odd hX hA)
    rw [Finset.sum_range_reflect, doorCuts_solos_rev] at this
    simp only [doorThrees_V_back T' first last N0] at this
    exact this
  · have := h.even (fun j => A (N - 1 - j)) (doorThrees_flip_even hX hA)
    rw [Finset.sum_range_reflect, doorCuts_solos_rev] at this
    exact this

/-- What cut `j` may cost a round trip. -/
def DoorThreesRoundCut (κ : ℕ → DoorCutsKind) (o : ℝ) (j e : ℕ) (k : (Bool → Bool → ℝ) → ℝ) : Prop :=
  (∀ a b, κ j = .one a b → e = 0 ∧ ∀ x, k x = 2 * x a b) ∧ (¬ (κ j).Solo → ∀ x, DoorCutsNum (κ j) o x → DoorCutsRoundOk (κ j) False o e (k x) x)

open Classical in
/-- **Prices of the cuts for a round trip add up**: each missing link of offline pays for half of its price itself. -/
theorem doorThrees_round_row {C : ℕ → (Bool → Bool → ℝ) → ℝ} {E : ℕ → ℕ} (o0 : 0 < o) (first : (κ 0).Solo) (last : (κ (N - 1)).Solo) (N0 : 0 < N) (hx : ∀ j < N, DoorCutsNum (κ j) o (X j))
    (hC : ∀ j < N, DoorThreesRoundCut κ o j (E j) (C j)) (hE : ∑ j ∈ Finset.range N, E j + 1 ≤ doorCutsSolos N κ 0) : DoorThreesRoundRow N κ o X (∑ j ∈ Finset.range N, C j (X j)) := by
  have hE' := doorThrees_cast o0 hE
  have cnt := doorCuts_count (N := N) (κ := κ) o
  have cnt2 := doorCuts_count (N := N) (κ := κ) (2 * o)
  push_cast at hE'
  have sN : (doorCutsSolos N κ 0 : ℝ) * o ≤ N * o := doorThrees_cast o0 (by
    unfold doorCutsSolos
    exact (Finset.sum_le_card_nsmul _ _ 1 fun i _ => by split_ifs <;> omega).trans (by simp))
  refine ⟨?_, fun A l' r' T hA => ?_, fun A hA => ?_⟩
  · have one : ∀ j ∈ Finset.range N, C j (X j) ≤ 8 * o + E j * o := fun j hj => by
      have hj := Finset.mem_range.1 hj
      have hx := hx j hj
      by_cases hs : (κ j).Solo
      · obtain ⟨a, b, hk⟩ := hs
        have := (hx a b (by rw [hk]; simp [DoorCutsKind.mask])).2
        unfold fullCutsBand at this
        rw [((hC j hj).1 a b hk).2, ((hC j hj).1 a b hk).1]
        push_cast; linarith
      · obtain ⟨b, m, -⟩ := doorCuts_low_get hs (fun _ _ => 0) false
        have h1 := ((hC j hj).2 hs _ hx).link _ _ m
        have := (hx _ _ m).2
        unfold fullCutsBand at this
        linarith
    have := Finset.sum_le_sum one
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    linarith
  · have one : ∀ j ∈ Finset.range N, C j (X j) + (doorThreesMiss (κ j) (r' j) (l' (j + 1)) : ℝ) * o ≤ A j + (if (κ j).Solo then 0 else o) + E j * o + 4 / 10000000000 * o := fun j hj => by
      have hj := Finset.mem_range.1 hj
      have hx := hx j hj
      have c0 := hA j hj
      by_cases hs : (κ j).Solo
      · rw [ite_eq_left hs]
        obtain ⟨a, b, hk⟩ := hs
        obtain ⟨e1, e2⟩ := doorThrees_side_solo T hj hk
        rw [((hC j hj).1 a b hk).2, ((hC j hj).1 a b hk).1, doorThrees_miss_zero (by rw [hk, e1, e2]; simp [DoorCutsKind.mask])]
        have := (c0.one a b hk).2
        push_cast; linarith
      · rw [ite_eq_right hs]
        have R := (hC j hj).2 hs _ hx
        by_cases g : (κ j).mask (r' j) (l' (j + 1)) = true
        · obtain ⟨a, b, m, h⟩ := c0.link hs
          have := R.link a b m
          rw [doorThrees_miss_zero g]
          push_cast; linarith
        · have hb := doorThrees_bad_of T hj g hs
          rw [doorThrees_miss_one hs g]
          have b0 := c0.bad _ _ hb rfl rfl
          revert hb b0
          generalize r' j = u
          generalize l' (j + 1) = v
          intro hb b0
          rw [hb] at R hx
          obtain ⟨⟨p1, -⟩, ⟨p2, -⟩, ⟨p3, -⟩⟩ := doorThrees_num hx
          have := R.both (u ^^ !v)
          unfold doorThreesSum at b0
          push_cast
          cases u <;> cases v <;> simp only [Bool.not_false, Bool.not_true, Bool.xor_true, Bool.xor_false] at * <;> linarith [this rfl rfl]
    have a := Finset.sum_le_sum one
    have path := doorThrees_path_low (N := N) (κ := κ) (l := l') (r := r') l' N 0 (by omega)
    unfold doorThreesPath at path
    rw [← Finset.range_eq_Ico, Finset.sum_congr rfl fun j _ => by rw [doorThrees_xor]] at path
    have path := doorThrees_cast o0 path
    have few := doorThrees_cast o0 (doorThrees_few T first last N0)
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at a
    rw [cnt.2] at a
    push_cast at path few
    linarith
  · have one : ∀ j ∈ Finset.range N, C j (X j) + (if (κ j).Solo then 2 * o else 0) ≤ A j + E j * o + 4 / 10000000000 * o := fun j hj => by
      have hj := Finset.mem_range.1 hj
      by_cases hs : (κ j).Solo
      · rw [ite_eq_left hs]
        obtain ⟨a, b, hk⟩ := hs
        rw [((hC j hj).1 a b hk).2, ((hC j hj).1 a b hk).1]
        have := ((hA j hj).one a b hk).2
        push_cast; linarith
      · rw [ite_eq_right hs]
        have := (hA j hj).round hs _ _ ((hC j hj).2 hs _ (hx j hj))
        linarith
    have a := Finset.sum_le_sum one
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at a
    rw [cnt2.1] at a
    linarith

end Account

/-! ## The robot's plans -/

section Plans

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {B : Finset V} {o : ℝ}
variable {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {κ : ℕ → DoorCutsKind} {l r : ℕ → Bool} {H g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ}

/-- The parts from part `i` on, with the modes of the sides `l`, `r`. -/
noncomputable def doorThreesParts (N : ℕ) (l r : ℕ → Bool) (F R : ℕ → (Sym2 V → ℝ) → ℝ) (i : ℕ) (w : Sym2 V → ℝ) : ℝ := ∑ j ∈ Finset.Ico i (N + 1), doorInnerMode F R l r j w

/-- **A walk from the port `x` of part `i` to the end of the row** that owes at most `DoorThreesTail`.  What it pays for the cuts, `Z`, may depend on all weights: where it detours depends on the cuts before. -/
def DoorThreesGood (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (κ : ℕ → DoorCutsKind) (o : ℝ) (l r : ℕ → Bool) (F R : ℕ → (Sym2 V → ℝ) → ℝ) (i : ℕ) (x t : Bool) (e : ℕ) : Prop :=
  ∃ Z : (Sym2 V → ℝ) → ℝ, GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) x) (p N) (doorInnerTail N S i) (fun w => doorThreesParts N l r F R i w + Z w) ∧
    ∀ w, GrowthOk G B lo hi w → DoorThreesTail N κ o l r (fun j => doorCutsX p q j w) i x t e (Z w)

omit [DecidableEq V] in
theorem doorThrees_parts_step {i : ℕ} (hi' : i < N) (w : Sym2 V → ℝ) : doorThreesParts N l r F R i w = doorInnerMode F R l r i w + doorThreesParts N l r F R (i + 1) w := by
  unfold doorThreesParts
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]

section Row

variable (K : DoorCutsLinks G lo hi N p q o κ) (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (hB : growthNodes N S ⊆ B) (o0 : 0 < o)

theorem DoorThreesGood.weak {i e : ℕ} {x t : Bool} (o0 : 0 < o) (hi' : i ≤ N) (he : e ≤ 1) (h : DoorThreesGood G B lo hi N S p q κ o l r F R i x t e) : DoorThreesGood G B lo hi N S p q κ o l r F R i x true 1 := by
  obtain ⟨Z, h1, h2⟩ := h
  exact ⟨Z, h1, fun w hw => (h2 w hw).weak o0 hi' he⟩

include P hB in
/-- **Through part `i`, and then a plan that depends on all links of cut `i`.** -/
theorem doorThrees_step {i e : ℕ} {x t : Bool} (hi' : i < N)
    (h : ∀ Y : Bool → Bool → ℝ, ∃ D : (Sym2 V → ℝ) → ℝ, GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) (x ^^ (l i ^^ r i))) (p N) (doorInnerTail N S (i + 1)) (fun w => doorThreesParts N l r F R (i + 1) w + D w) ∧
      ∀ w, GrowthOk G B lo hi w → doorCutsX p q i w = Y → DoorThreesTail N κ o l r (fun j => doorCutsX p q j w) i x t e (D w)) : DoorThreesGood G B lo hi N S p q κ o l r F R i x t e := by
  choose D h1 h2 using h
  refine ⟨fun w => D (doorCutsX p q i w) w, ?_, fun w hw => h2 _ w hw rfl⟩
  refine (doorCuts_after (l := l) (r := r) (F := F) (R := R) P hB hi' x (k := fun _ => 0) (C := fun w => doorThreesParts N l r F R (i + 1) w + D (doorCutsX p q i w) w) (e := p N) fun Y => ?_).mono (fun _ h => h) subset_rfl fun w _ => ?_
  · refine (h1 Y).mono (fun _ h => h.1) subset_rfl fun w hw => ?_
    rw [hw.2]; linarith
  · rw [doorThrees_parts_step hi']; linarith

include K P hB in
/-- Over one link, and on. -/
theorem doorThrees_over {i e : ℕ} {a c t : Bool} (hi' : i < N) (m : (κ i).mask a c = true) (h : DoorThreesGood G B lo hi N S p q κ o l r F R (i + 1) c t e) :
    ∃ Z : (Sym2 V → ℝ) → ℝ, GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) a) (p N) (doorInnerTail N S (i + 1)) (fun w => doorThreesParts N l r F R (i + 1) w + (doorCutsX p q i w a c + Z w)) ∧
      ∀ w, GrowthOk G B lo hi w → DoorThreesTail N κ o l r (fun j => doorCutsX p q j w) (i + 1) c t e (Z w) := by
  obtain ⟨Z, h1, h2⟩ := h
  refine ⟨Z, oneSidedNest_then (oneSidedNest_cross (doorCuts_branch K P hB hi' m)) h1 (fun _ h => Or.inr h) fun w _ => ?_, h2⟩
  unfold doorCutsX
  linarith

include K P hB in
/-- Over all three links of a cut, and on. -/
theorem doorThrees_over_bad {i e : ℕ} {u v t : Bool} (hi' : i < N) (hk : κ i = .three u v) (h : DoorThreesGood G B lo hi N S p q κ o l r F R (i + 1) v t e) :
    ∃ Z : (Sym2 V → ℝ) → ℝ, GrowthPlan G B (GrowthOk G B lo hi) (doorInnerPort (p i) (q i) u) (p N) (doorInnerTail N S (i + 1)) (fun w => doorThreesParts N l r F R (i + 1) w + (doorThreesSum u v (doorCutsX p q i w) + Z w)) ∧
      ∀ w, GrowthOk G B lo hi w → DoorThreesTail N κ o l r (fun j => doorCutsX p q j w) (i + 1) v t e (Z w) := by
  obtain ⟨Z, h1, h2⟩ := h
  have b1 := doorCuts_branch K P hB hi' (a := u) (b := !v) (by rw [hk]; simp [DoorCutsKind.mask])
  have b2 := doorCuts_branch K P hB hi' (a := !u) (b := !v) (by rw [hk]; simp [DoorCutsKind.mask])
  have b3 := doorCuts_branch K P hB hi' (a := !u) (b := v) (by rw [hk]; simp [DoorCutsKind.mask])
  refine ⟨Z, oneSidedNest_then (oneSidedNest_cross b1) (oneSidedNest_then (oneSidedNest_cross b2.symm) (oneSidedNest_then (oneSidedNest_cross b3) h1
    (U := doorInnerTail N S (i + 1)) (fun _ h => Or.inr h) fun _ _ => le_rfl) (U := doorInnerTail N S (i + 1)) (fun _ h => Or.inr h) fun _ _ => le_rfl) (fun _ h => Or.inr h) fun w _ => ?_, h2⟩
  rw [Sym2.eq_swap (a := doorInnerPort (p (i + 1)) (q (i + 1)) !v)]
  unfold doorThreesSum doorCutsX
  linarith

include K P hB o0

/-- **Over a given link.** -/
theorem DoorThreesGood.link {i e e₁ e' : ℕ} {x c t : Bool} (hi' : i < N) (hs : ¬ (κ i).Solo) (m : (κ i).mask (x ^^ (l i ^^ r i)) c = true)
    (W : ∀ Y, DoorCutsNum (κ i) o Y → DoorCutsWalkOk (κ i) False o e₁ 0 (Y (x ^^ (l i ^^ r i)) c) Y) (hv : doorThreesV N κ l r (i + 1) c ≤ doorThreesV N κ l r i x) (he : e₁ + e ≤ e')
    (ht : t = true → ¬ (κ i).Tri) (h : DoorThreesGood G B lo hi N S p q κ o l r F R (i + 1) c t e) : DoorThreesGood G B lo hi N S p q κ o l r F R i x t e' := by
  obtain ⟨Z, h1, h2⟩ := doorThrees_over K P hB hi' m h
  refine doorThrees_step P hB hi' fun Y => ⟨_, h1, fun w hw _ => ?_⟩
  have hx := doorCuts_known K P hB hi' hw
  exact (h2 w hw).link o0 hi' hs hx m rfl (W _ hx) hv he fun a u v b => absurd ⟨u, v, b⟩ (ht a)

/-- **Over the least link** at the port where the robot stands. -/
theorem DoorThreesGood.least {i : ℕ} {x : Bool} (hi' : i < N) (hs : ¬ (κ i).Solo) (hv : ∀ c, doorThreesV N κ l r (i + 1) c ≤ doorThreesV N κ l r i x)
    (h : ∀ c, DoorThreesGood G B lo hi N S p q κ o l r F R (i + 1) c false 1) : DoorThreesGood G B lo hi N S p q κ o l r F R i x false 1 := by
  refine doorThrees_step P hB hi' fun Y => ?_
  obtain ⟨c, m, hc⟩ := doorCuts_low_get hs Y (x ^^ (l i ^^ r i))
  obtain ⟨Z, h1, h2⟩ := doorThrees_over K P hB hi' m (h c)
  refine ⟨_, h1, fun w hw e => ?_⟩
  have hx := doorCuts_known K P hB hi' hw
  refine (h2 w hw).link (e₁ := 0) o0 hi' hs hx m rfl ?_ (hv c) (by omega) fun a => absurd a (by decide)
  have := doorThrees_walk_port hs hx o0 (x ^^ (l i ^^ r i))
  rw [e, ← hc] at this
  rw [Nat.cast_zero, e]
  exact this

/-- **At the port `u` of a cut with three links, if the end needs `v`**: the robot detours here, or it goes on and detours later. -/
theorem DoorThreesGood.detour {i : ℕ} {x u v : Bool} (hi' : i < N) (hk : κ i = .three u v) (hu : (x ^^ (l i ^^ r i)) = u) (hv : doorThreesV N κ l r (i + 1) v + 1 ≤ doorThreesV N κ l r i x)
    (h : DoorThreesGood G B lo hi N S p q κ o l r F R (i + 1) v false 0)
    (h' : DoorThreesPlain N κ (i + 1) ∨ (doorThreesV N κ l r (i + 1) (!v) ≤ doorThreesV N κ l r i x ∧ DoorThreesGood G B lo hi N S p q κ o l r F R (i + 1) (!v) true 1)) :
    DoorThreesGood G B lo hi N S p q κ o l r F R i x true 1 := by
  have hs : ¬ (κ i).Solo := doorCuts_not_solo (Or.inr (Or.inr ⟨u, v, hk⟩))
  refine doorThrees_step P hB hi' fun Y => ?_
  rw [hu]
  by_cases rule : DoorThreesRule o u v Y ∨ DoorThreesPlain N κ (i + 1)
  · obtain ⟨Z, h1, h2⟩ := doorThrees_over_bad K P hB hi' hk h
    refine ⟨_, h1, fun w hw e => ?_⟩
    exact (h2 w hw).detour o0 hi' hk (doorCuts_known K P hB hi' hw) hv (by rw [e]; exact rule)
  · rw [not_or] at rule
    obtain ⟨v2, h'⟩ := h'.resolve_left rule.2
    have m : (κ i).mask u (!v) = true := by rw [hk]; simp [DoorCutsKind.mask]
    obtain ⟨Z, h1, h2⟩ := doorThrees_over K P hB hi' m h'
    refine ⟨_, h1, fun w hw e => ?_⟩
    have hx := doorCuts_known K P hB hi' hw
    have hx' : DoorCutsNum (.three u v) o (doorCutsX p q i w) := hk ▸ hx
    refine (h2 w hw).link (e₁ := 0) o0 hi' hs hx m rfl ?_ v2 (by omega) fun _ u' v' e' => ?_
    · rw [Nat.cast_zero, hk]
      exact doorThrees_walk_unique hx' o0 (by simp [DoorCutsKind.mask]) (by cases u <;> simp)
    · rw [hk] at e'; cases e'
      have rule := rule.1
      have := (doorThrees_num hx').1.1
      rw [← e, not_le] at rule
      unfold doorThreesSum
      linarith

/-- **The walk through a whole row**, whatever the cuts between the two single links at the ends are. -/
theorem doorThrees_walk (first : (κ 0).Solo) (last : (κ (N - 1)).Solo) (N0 : 0 < N) (hN : p N = q N) (T : DoorCutsSides N κ true l r) : DoorThreesGood G B lo hi N S p q κ o l r F R 0 (l 0) false 0 := by
  have claim : ∀ n i, i + n = N → (i = N ∧ ∀ x, DoorThreesGood G B lo hi N S p q κ o l r F R i x true 1) ∨
      (doorThreesV N κ l r i false = doorThreesV N κ l r i true ∧ ∀ x, DoorThreesGood G B lo hi N S p q κ o l r F R i x false 1) ∨
      ∃ c, doorThreesV N κ l r i c + 1 ≤ doorThreesV N κ l r i (!c) ∧ DoorThreesGood G B lo hi N S p q κ o l r F R i c false 0 ∧
        ((DoorThreesPlain N κ i ∧ c = l i) ∨ (doorThreesV N κ l r i (!c) ≤ doorThreesV N κ l r i c + 1 ∧ DoorThreesGood G B lo hi N S p q κ o l r F R i (!c) true 1)) := by
    intro n
    induction n with
    | zero =>
      rintro i rfl
      refine Or.inl ⟨rfl, fun x => ⟨fun _ => 0, ?_, fun w _ => ⟨by simp, fun A l' r' _ _ => ?_, fun A _ => ?_⟩⟩⟩
      · have h := doorCuts_go (l := l) (r := r) P hB (Nat.le_add_right i 0) x
        simp only [Nat.add_zero] at *
        rw [doorInner_tail_last]
        rw [← hN, doorInner_port_self, doorInner_port_self] at *
        exact h.mono (fun _ h => h) subset_rfl fun w _ => by simp [doorThreesParts]
      · simp [doorThreesDue, doorThrees_V_last]
      · simp [doorCutsSolos, doorThrees_V_last]
    | succ n ih =>
      intro i hin
      have hi' : i < N := by omega
      have st := ih (i + 1) (by omega)
      obtain ⟨-, t2⟩ := T i hi'
      refine Or.inr ?_
      have get := fun x => doorThrees_V_get (κ := κ) (l := l) (r := r) hi' x
      have near := fun x c => doorThrees_V_le (κ := κ) (l := l) (r := r) hi' x c
      have back : ∀ a : Bool, ((a ^^ (l i ^^ r i)) ^^ (l i ^^ r i)) = a := fun a => doorThrees_xor' _ _
      have flip : ∀ a : Bool, ((!(a ^^ (l i ^^ r i))) ^^ (l i ^^ r i)) = !a := fun a => by cases a <;> cases l i <;> cases r i <;> rfl
      have two : ∀ {a c : Bool}, a ≠ c → a = !c := fun {a c} h => by cases a <;> cases c <;> simp_all
      by_cases hs : (κ i).Solo
      · -- a single link
        refine Or.inr ⟨l i, (doorThrees_V_solo T hi' hs).2, ?_, Or.inl ⟨⟨i, le_rfl, hi', hs, fun t t1 t2 => by omega⟩, rfl⟩⟩
        obtain ⟨a, b, hk⟩ := id hs
        obtain ⟨e1, e2⟩ := doorThrees_side_solo T hi' hk
        have next : DoorThreesGood G B lo hi N S p q κ o l r F R (i + 1) (l (i + 1)) true 1 := by
          rcases st with ⟨-, s⟩ | ⟨-, s⟩ | ⟨c, -, s, ⟨-, s'⟩ | ⟨-, s'⟩⟩
          · exact s _
          · exact (s _).weak o0 hi' le_rfl
          · exact s' ▸ s.weak o0 hi' (by omega)
          · by_cases h : l (i + 1) = c
            · rw [h]; exact s.weak o0 hi' (by omega)
            · rw [two h]; exact s'
        obtain ⟨Z, h1, h2⟩ := doorThrees_over K P hB hi' (a := r i) (by rw [hk, e1, e2]; simp [DoorCutsKind.mask]) next
        refine doorThrees_step P hB hi' fun Y => ⟨_, by rw [doorThrees_xor]; exact h1, fun w hw _ => ?_⟩
        have := (h2 w hw).solo (x := l i) o0 hi' hk (doorCuts_known K P hB hi' hw) (doorThrees_V_solo T hi' hs).1.ge
        rwa [e1, e2]
      · have forced : ∀ {y c}, (κ i).mask y c = true → ∀ Y, DoorCutsNum (κ i) o Y → DoorCutsWalkOk (κ i) False o (1 : ℕ) 0 (Y y c) Y := fun {y c} m Y hY => by
          have f := doorCuts_walk_forced hY o0 not_false
          have le := (hY _ _ m).2
          rw [Nat.cast_one]
          exact ⟨fun a b m => le.trans (f.link a b m), fun s m1 m2 => by have := f.both s m1 m2; linarith, fun h => h.elim⟩
        rcases st with ⟨e, -⟩ | ⟨v0, s⟩ | ⟨c, v1, s1, s2⟩
        · exact absurd (by rwa [show N - 1 = i by omega] at last) hs
        · -- the robot may go on from both ports behind the cut
          have v0' : ∀ c c', doorThreesV N κ l r (i + 1) c = doorThreesV N κ l r (i + 1) c' := fun c c' => by cases c <;> cases c' <;> simp [v0]
          have eq : ∀ x, doorThreesV N κ l r i x = doorThreesV N κ l r (i + 1) false := fun x => by
            obtain ⟨c, hc⟩ := get x
            obtain ⟨b, m, -⟩ := doorCuts_low_get hs (fun _ _ => 0) (x ^^ (l i ^^ r i))
            have := doorThrees_V_link (κ := κ) (l := l) (r := r) hi' m
            have := v0' c false
            have := v0' b false
            omega
          exact Or.inl ⟨by rw [eq, eq], fun x => .least K P hB o0 hi' hs (fun c => by rw [eq x, v0' c false]) s⟩
        · have least : ∀ d, doorThreesV N κ l r (i + 1) c ≤ doorThreesV N κ l r (i + 1) d := fun d => by
            by_cases h : d = c
            · rw [h]
            · rw [two h]; omega
          have low : ∀ x, doorThreesV N κ l r (i + 1) c ≤ doorThreesV N κ l r i x := fun x => by
            obtain ⟨d, hd⟩ := get x
            have := least d
            omega
          -- one arrival port, reached from both ports
          have both : (∀ y, (κ i).mask y c = true) → doorThreesV N κ l r i false = doorThreesV N κ l r i true ∧ ∀ x, DoorThreesGood G B lo hi N S p q κ o l r F R i x false 1 := fun all => by
            have eq : ∀ x, doorThreesV N κ l r i x = doorThreesV N κ l r (i + 1) c := fun x => le_antisymm (doorThrees_V_link hi' (all _)) (low x)
            exact ⟨by rw [eq, eq], fun x => .link K P hB o0 (e₁ := 1) (e := 0) hi' hs (all _) (forced (all _)) (low x) le_rfl (fun h => absurd h (by decide)) s1⟩
          rcases (doorCuts_kinds (κ i)).resolve_left hs with hk | hk | hk
          · -- a pair
            have m : ∀ a, (κ i).mask a a = true := fun a => by rw [hk]; simp [DoorCutsKind.mask]
            have W : ∀ a : Bool, ∀ Y, DoorCutsNum (κ i) o Y → DoorCutsWalkOk (κ i) False o (0 : ℕ) 0 (Y a a) Y := fun a Y hY => by
              have := doorThrees_walk_port hs hY o0 a
              rw [show doorCutsLow (κ i) Y a = Y a a by rw [hk]; cases a <;> simp [doorCutsLow, DoorCutsKind.mask]] at this
              rwa [Nat.cast_zero]
            have nt : ¬ (κ i).Tri := fun ⟨u, v, h⟩ => by rw [hk] at h; cases h
            have g1 : doorThreesV N κ l r i (c ^^ (l i ^^ r i)) = doorThreesV N κ l r (i + 1) c := le_antisymm (doorThrees_V_link hi' (by rw [back]; exact m c)) (low _)
            have g2 : doorThreesV N κ l r (i + 1) c + 1 ≤ doorThreesV N κ l r i (!(c ^^ (l i ^^ r i))) := by
              obtain ⟨d, hd⟩ := get (!(c ^^ (l i ^^ r i)))
              rw [flip] at hd
              by_cases h : d = c
              · rw [h, doorThrees_miss_one hs (by rw [hk]; cases c <;> decide)] at hd
                omega
              · rw [two h] at hd; omega
            have g3 : doorThreesV N κ l r i (!(c ^^ (l i ^^ r i))) ≤ doorThreesV N κ l r (i + 1) c + 1 := by
              have := doorThrees_V_near (κ := κ) (l := l) (r := r) hi' hs (!(c ^^ (l i ^^ r i))) c
              omega
            refine Or.inr ⟨c ^^ (l i ^^ r i), by rw [g1]; exact g2, ?_, ?_⟩
            · refine .link K P hB o0 (e₁ := 0) (e := 0) (c := c) hi' hs (by rw [back]; exact m c) (by rw [back]; exact W c) (low _) le_rfl (fun h => absurd h (by decide)) s1
            · rcases s2 with ⟨pl, e⟩ | ⟨v2, s2⟩
              · refine Or.inl ⟨pl.step hk, ?_⟩
                rw [e, ← t2 hk]
                cases l i <;> cases r i <;> rfl
              · refine Or.inr ⟨by rw [g1]; exact g3, ?_⟩
                exact .link K P hB o0 (e₁ := 0) (e := 1) (c := !c) hi' hs (by rw [flip]; exact m _) (by rw [flip]; exact W _) (by omega) le_rfl (fun _ => nt) s2
          · exact Or.inl (both fun y => by rw [hk]; rfl)
          · obtain ⟨u, v, hk⟩ := hk
            by_cases hc : c = v
            · -- the port behind the cut that has one link only
              subst hc
              have m : (κ i).mask (!u) c = true := by rw [hk]; simp [DoorCutsKind.mask]
              have g1 : doorThreesV N κ l r i ((!u) ^^ (l i ^^ r i)) = doorThreesV N κ l r (i + 1) c := le_antisymm (doorThrees_V_link hi' (by rw [back]; exact m)) (low _)
              have fl : (!((!u) ^^ (l i ^^ r i))) = (u ^^ (l i ^^ r i)) := by cases u <;> cases l i <;> cases r i <;> rfl
              have g2 : doorThreesV N κ l r (i + 1) c + 1 ≤ doorThreesV N κ l r i (u ^^ (l i ^^ r i)) := by
                obtain ⟨d, hd⟩ := get (u ^^ (l i ^^ r i))
                rw [back] at hd
                by_cases h : d = c
                · rw [h, doorThrees_miss_one hs (by rw [hk]; simp [DoorCutsKind.mask])] at hd
                  omega
                · rw [two h] at hd; omega
              have g3 := doorThrees_V_near (κ := κ) (l := l) (r := r) hi' hs (u ^^ (l i ^^ r i)) c
              refine Or.inr ⟨(!u) ^^ (l i ^^ r i), by rw [fl, g1]; exact g2, ?_, Or.inr ⟨by rw [fl, g1]; omega, ?_⟩⟩
              · refine .link K P hB o0 (e₁ := 0) (e := 0) (c := c) hi' hs (by rw [back]; exact m) (fun Y hY => ?_) (low _) le_rfl (fun h => absurd h (by decide)) s1
                rw [back, Nat.cast_zero, hk]
                rw [hk] at hY
                exact doorThrees_walk_unique hY o0 (by simp [DoorCutsKind.mask]) (by cases c <;> simp)
              · rw [fl]
                refine .detour K P hB o0 hi' hk (back u) g2 s1 (s2.imp And.left fun h => ⟨by omega, h.2⟩)
            · exact Or.inl (both fun y => by rw [hk]; simp [DoorCutsKind.mask, hc])
  have pl : DoorThreesPlain N κ 0 := ⟨0, le_rfl, N0, first, fun t _ t2 => by omega⟩
  have v := doorThrees_V_plain T pl
  rcases claim N 0 (by omega) with ⟨e, -⟩ | ⟨e, -⟩ | ⟨c, v1, s1, s2⟩
  · omega
  · cases h : l 0 <;> rw [h] at v <;> simp only [Bool.not_false, Bool.not_true] at v <;> omega
  · by_cases h : l 0 = c
    · rwa [h]
    · have : l 0 = !c := by cases c <;> cases h : l 0 <;> simp_all
      rw [this, Bool.not_not] at v
      omega

end Row

/-- **The round trip through a whole row**, as `doorCuts_round`, with cuts of any kind in any order between the two single links at the ends. -/
theorem doorThrees_round (K : DoorCutsLinks G lo hi N p q o κ) (first : (κ 0).Solo) (last : (κ (N - 1)).Solo) (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (hB : growthNodes N S ⊆ B) (o0 : 0 < o)
    (N0 : 0 < N) (hN : p N = q N) (T : DoorCutsSides N κ false l r) :
    ∃ (C : ℕ → (Bool → Bool → ℝ) → ℝ) (E : ℕ → ℕ), (∀ j, 0 ≤ j → j < N → DoorThreesRoundCut κ o j (E j) (C j)) ∧ ∑ j ∈ Finset.Ico 0 N, E j + 1 ≤ doorCutsSolos N κ 0 ∧ ∃ t, ∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R C 0 t x := by
  have claim : ∀ n i, i + n = N → ∃ (C : ℕ → (Bool → Bool → ℝ) → ℝ) (E : ℕ → ℕ), (∀ j, i ≤ j → j < N → DoorThreesRoundCut κ o j (E j) (C j)) ∧
      ((∑ j ∈ Finset.Ico i N, E j ≤ doorCutsSolos N κ i ∧ (∀ t x, DoorCutsRoundTail G B lo hi N S p q l r F R C i t x) ∧ (i = N ∨ DoorCutsAft N κ i)) ∨
        (∑ j ∈ Finset.Ico i N, E j + 1 ≤ doorCutsSolos N κ i ∧ ∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R C i (l i) x)) := by
    intro n
    induction n with
    | zero =>
      rintro i rfl
      refine ⟨fun _ _ => 0, fun _ => 0, fun j h1 h2 => by omega, Or.inl ⟨by simp, fun t x => ?_, Or.inl rfl⟩⟩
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
      obtain ⟨t1, t2⟩ := T i hi'
      have solo := doorCuts_solos_step (κ := κ) hi'
      have types : ∀ t : Bool, t = (l i ^^ r i) ∨ t = !(l i ^^ r i) := fun t => by cases t <;> cases l i <;> cases r i <;> simp
      by_cases hs : (κ i).Solo
      · obtain ⟨a, b, hk⟩ := hs
        have hs : (κ i).Solo := ⟨a, b, hk⟩
        obtain ⟨e1, e2⟩ := t1 a b hk
        rw [Bool.false_and] at e1 e2
        have tb : DoorCutsRoundTail G B lo hi N S p q l r F R C (i + 1) (b ^^ b) b ∧ ∑ j ∈ Finset.Ico (i + 1) N, E j ≤ doorCutsSolos N κ (i + 1) := by
          rw [Bool.xor_self]
          rcases st with ⟨s1, s2, -⟩ | ⟨s1, s2⟩
          · exact ⟨s2 _ b, s1⟩
          · rw [e2] at s2; exact ⟨s2 b, by omega⟩
        obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := DoorThreesRoundCut κ o) (e := 0) (k := fun x => 2 * x a b) hi' ok ⟨fun a' b' h => by rw [hk] at h; cases h; exact ⟨rfl, fun _ => rfl⟩, fun h => absurd hs h⟩
        refine ⟨_, _, x1, Or.inr ⟨by rw [x2, solo.1 hs]; omega, fun x => ?_⟩⟩
        have m : (κ i).mask a b = true := by rw [hk]; simp [DoorCutsKind.mask]
        have := doorCuts_round_step_at K P hB hi' m m tb.1 (k := fun x => 2 * x a b) (fun X => by linarith) x
        rwa [e1, Bool.xor_false] at this
      · -- with a choice of the port behind the cut
        have free : ∀ {e : ℕ}, DoorThreesRoundCut κ o i e (doorCutsPay (κ i) o) := fun {e} =>
          ⟨fun a' b' h => absurd ⟨a', b', h⟩ hs, fun _ x hx => doorCuts_pay_ok hs hx o0 (Nat.cast_nonneg _) fun h => h.elim⟩
        have one : (∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R C (i + 1) false x) → ∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R (Function.update C i (doorCutsPay (κ i) o)) i (l i ^^ r i) x := fun h x =>
          doorCuts_round_step_low K P hB o0 hi' hs h (fun X => le_max_left _ _) x
        have sum : ∀ (X : Bool → Bool → ℝ) (a : Bool), doorCutsLow (κ i) X a + doorCutsLow (κ i) X (!a) ≤ doorCutsPay (κ i) o X := fun X a => by
          refine le_trans (le_of_eq ?_) (le_max_right _ _)
          cases a
          exacts [rfl, add_comm _ _]
        rcases st with ⟨s1, s2, s3⟩ | ⟨s1, s2⟩
        · obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := DoorThreesRoundCut κ o) (e := 0) hi' ok free
          refine ⟨_, _, x1, Or.inl ⟨by rw [x2, solo.2 hs, zero_add]; exact s1, fun t x => ?_, Or.inr ?_⟩⟩
          · rcases types t with rfl | rfl
            · exact one (s2 _) x
            · refine doorCuts_round_step_two K P hB hi' (fun X a => ?_) x
              obtain ⟨b, m, hb⟩ := doorCuts_low_get hs X a
              obtain ⟨b', m', hb'⟩ := doorCuts_low_get hs X !a
              exact ⟨b, b', m, m', s2 _ _, by rw [hb, hb']; exact sum X a⟩
          · rcases s3 with rfl | s3
            · exact absurd last hs
            · exact s3.step hs
        · by_cases hk : κ i = .pair
          · obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := DoorThreesRoundCut κ o) (e := 0) hi' ok free
            refine ⟨_, _, x1, Or.inr ⟨by rw [x2, solo.2 hs, zero_add]; exact s1, ?_⟩⟩
            rw [← t2 hk] at s2
            cases hr : r i
            · rw [hr] at s2
              have := one s2
              rwa [hr, Bool.xor_false] at this
            · rw [hr] at s2
              have : ∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R (Function.update C i (doorCutsPay (κ i) o)) i (!(l i ^^ r i)) x := doorCuts_round_step_two K P hB hi' fun X a => by
                have m : ∀ a, (κ i).mask a a = true := fun a => by rw [hk]; simp [DoorCutsKind.mask]
                refine ⟨a, !a, m _, m _, by rw [show (a ^^ !a) = true by cases a <;> rfl]; exact s2 a, ?_⟩
                have low : ∀ a, X a a = doorCutsLow (κ i) X a := fun a => by rw [hk]; cases a <;> simp [doorCutsLow, DoorCutsKind.mask]
                rw [low, low]; exact sum X a
              rw [hr] at this
              simpa using this
          · -- the port behind the cut is given: both types of round trips
            have hk' : κ i = .full ∨ (κ i).Tri := ((doorCuts_kinds (κ i)).resolve_left hs).resolve_left hk
            have aft : DoorCutsAft N κ i := ⟨i, le_rfl, hi', hk, fun t t1 t2 => by rw [show t = i by omega]; exact hs⟩
            have row : ∃ a, (κ i).mask a false = true ∧ (κ i).mask a true = true := by
              rcases hk' with e | ⟨u, v, e⟩ <;> rw [e]
              · exact ⟨false, rfl, rfl⟩
              · exact ⟨!u, by simp [DoorCutsKind.mask], by simp [DoorCutsKind.mask]⟩
            have col : ∃ b, (κ i).mask false b = true ∧ (κ i).mask true b = true := by
              rcases hk' with e | ⟨u, v, e⟩ <;> rw [e]
              · exact ⟨false, rfl, rfl⟩
              · exact ⟨!v, by simp [DoorCutsKind.mask], by simp [DoorCutsKind.mask]⟩
            have done : ∀ k : (Bool → Bool → ℝ) → ℝ, (∀ x, DoorCutsNum (κ i) o x → DoorCutsRoundOk (κ i) False o 1 (k x) x) → (∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R (Function.update C i k) i (l i ^^ r i) x) →
                (∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R (Function.update C i k) i (!(l i ^^ r i)) x) → ∃ (C : ℕ → (Bool → Bool → ℝ) → ℝ) (E : ℕ → ℕ), (∀ j, i ≤ j → j < N → DoorThreesRoundCut κ o j (E j) (C j)) ∧
                ((∑ j ∈ Finset.Ico i N, E j ≤ doorCutsSolos N κ i ∧ (∀ t x, DoorCutsRoundTail G B lo hi N S p q l r F R C i t x) ∧ (i = N ∨ DoorCutsAft N κ i)) ∨
                  (∑ j ∈ Finset.Ico i N, E j + 1 ≤ doorCutsSolos N κ i ∧ ∀ x, DoorCutsRoundTail G B lo hi N S p q l r F R C i (l i) x)) := fun k h0 h1 h2 => by
              obtain ⟨x1, x2⟩ := doorCuts_extend (Φ := DoorThreesRoundCut κ o) (e := 1) (k := k) hi' ok ⟨fun a' b' h => absurd ⟨a', b', h⟩ hs, fun _ x hx => by rw [Nat.cast_one]; exact h0 x hx⟩
              refine ⟨_, _, x1, Or.inl ⟨by rw [x2, solo.2 hs]; omega, fun t x => ?_, Or.inr aft⟩⟩
              rcases types t with rfl | rfl
              exacts [h1 x, h2 x]
            obtain ⟨a, a1, a2⟩ := row
            obtain ⟨b, b1, b2⟩ := col
            cases hl : l (i + 1)
            · rw [hl] at s2
              refine done (fun x => max (doorCutsPay (κ i) o x) (x false b + x true b)) (fun x hx => (doorCuts_pay_ok hs hx o0 zero_le_one fun _ => le_rfl).max (doorCuts_round_col hx o0 b1 b2))
                (doorCuts_round_step_low K P hB o0 hi' hs s2 fun X => (le_max_left _ _).trans (le_max_left _ _)) (doorCuts_round_step_two K P hB hi' fun X c => ?_)
              have m : ∀ c, (κ i).mask c b = true := fun c => by cases c; exacts [b1, b2]
              refine ⟨b, b, m _, m _, by rw [Bool.xor_self]; exact s2 b, le_trans (le_of_eq ?_) (le_max_right _ _)⟩
              cases c
              exacts [rfl, add_comm _ _]
            · rw [hl] at s2
              refine done (fun x => max (x a false + x a true) (doorCutsCross (κ i) x)) (fun x hx => (doorCuts_round_row hx o0 a1 a2).max (doorCuts_round_cross hs hx o0))
                (doorCuts_round_step_at K P hB hi' a1 a2 (s2 false) fun X => le_max_left _ _) (doorCuts_round_step_two K P hB hi' fun X c => ?_)
              obtain ⟨s, m1, m2, h⟩ := doorCuts_cross_get hs X c
              exact ⟨s, !s, m1, m2, by rw [show (s ^^ !s) = true by cases s <;> rfl]; exact s2 s, h.trans (le_max_right _ _)⟩
  obtain ⟨C, E, ok, st⟩ := claim N 0 (by omega)
  have no : ¬ DoorCutsAft N κ 0 := fun ⟨_, h1, _, _, h4⟩ => h4 0 le_rfl h1 first
  rcases st with ⟨-, -, s3⟩ | ⟨s1, s2⟩
  · exact (s3.resolve_left N0.ne |> no).elim
  · exact ⟨C, E, ok, s1, _, s2⟩


variable {l' r' : ℕ → Bool}

/-- **All plans of a row**: a walk and a round trip from each end, each with what it owes. -/
theorem doorThrees_plans (K : DoorCutsLinks G lo hi N p q o κ) (first : (κ 0).Solo) (last : (κ (N - 1)).Solo) (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (o0 : 0 < o)
    (N0 : 0 < N) (h0 : p 0 = q 0) (hN : p N = q N) (T : DoorCutsSides N κ true l r) (T' : DoorCutsSides N κ false l' r') :
    ∀ a : Bool, (∃ Z : (Sym2 V → ℝ) → ℝ, (∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorThreesWalkRow N κ o l r (fun j => doorCutsX p q j w) (Z w)) ∧
        ∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (bif a then p N else p 0) (bif a then p 0 else p N) (growthNodes N S) fun w => doorThreesParts N l r F R 0 w + Z w) ∧
      ∃ Z : (Sym2 V → ℝ) → ℝ, (∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorThreesRoundRow N κ o (fun j => doorCutsX p q j w) (Z w)) ∧
        ∀ B, growthNodes N S ⊆ B → GrowthPlan G B (GrowthOk G B lo hi) (bif a then p N else p 0) (bif a then p N else p 0) (growthNodes N S) fun w => doorThreesParts N l' r' F R 0 w + Z w := by
  have wide : ∀ {B : Finset V} {a b : V} {C : (Sym2 V → ℝ) → ℝ}, growthNodes N S ⊆ B → GrowthPlan G (growthNodes N S) (GrowthOk G (growthNodes N S) lo hi) a b (growthNodes N S) C → GrowthPlan G B (GrowthOk G B lo hi) a b (growthNodes N S) C :=
    fun {B a b C} hB h => fullCuts_plan_sub h (fun x y hxy => ⟨hxy.1, hB hxy.2.1, hB hxy.2.2⟩) hB fun w hw x y hxy => hw x y ⟨hxy.1, hB hxy.2.1, hB hxy.2.2⟩
  have port0 : ∀ x, doorInnerPort (p 0) (q 0) x = p 0 := fun x => by rw [← h0, doorInner_port_self]
  have portN : ∀ x, doorInnerPort (p N) (q N) x = p N := fun x => by rw [← hN, doorInner_port_self]
  rintro (_ | _)
  · obtain ⟨Z, c1, c2⟩ := doorThrees_walk K P subset_rfl o0 first last N0 hN T
    obtain ⟨C, E, d1, d2, t, d3⟩ := doorThrees_round K first last P subset_rfl o0 N0 hN T'
    have d3 := d3 false
    unfold DoorCutsRoundTail at d3
    rw [port0, doorInner_tail_zero] at c1
    rw [port0, port0, doorInner_tail_zero] at d3
    rw [← Finset.range_eq_Ico] at d2
    refine ⟨⟨Z, fun w hw => (c2 w hw).row first N0, fun B hB => wide hB c1⟩, fun w => ∑ j ∈ Finset.range N, C j (doorCutsX p q j w), fun w hw => ?_, fun B hB => wide hB (d3.mono (fun _ h => h) subset_rfl fun w _ => ?_)⟩
    · exact doorThrees_round_row (X := fun j => doorCutsX p q j w) o0 first last N0 (fun j hj => doorCuts_known K P subset_rfl hj hw) (fun j hj => d1 j (Nat.zero_le _) hj) d2
    · unfold doorCutsRest doorThreesParts; rw [Finset.range_eq_Ico]
  · have nodes := firstLinks_nodes_rev N S
    have P' : ∀ i ≤ N, DoorInnerCosts G lo hi (S (N - i)) (p (N - i)) (q (N - i)) (H (N - i)) (g (N - i)) (Q (N - i)) (F (N - i)) (R (N - i)) := fun i _ => P (N - i) (by omega)
    obtain ⟨f1, f2⟩ := doorThrees_ends first last
    obtain ⟨Z, c1, c2⟩ := doorThrees_walk K.rev P' (B := growthNodes N S) nodes.le o0 f1 f2 N0 (by simpa using h0) T.rev
    obtain ⟨C, E, d1, d2, t, d3⟩ := doorThrees_round K.rev f1 f2 P' (B := growthNodes N S) nodes.le o0 N0 (by simpa using h0) T'.rev
    have d3 := d3 false
    unfold DoorCutsRoundTail at d3
    simp only [Nat.sub_zero, Nat.sub_self] at c1 d3
    rw [portN, doorInner_tail_zero, nodes] at c1
    rw [portN, portN, doorInner_tail_zero, nodes] at d3
    rw [← Finset.range_eq_Ico] at d2
    have parts : ∀ (l r : ℕ → Bool) (w : Sym2 V → ℝ), doorThreesParts N (fun j => r (N - j)) (fun j => l (N - j)) (fun j => F (N - j)) (fun j => R (N - j)) 0 w = doorThreesParts N l r F R 0 w := fun l r w => by
      unfold doorThreesParts
      rw [← Finset.range_eq_Ico, ← growth_sum_rev N fun j => doorInnerMode F R l r j w]
      exact Finset.sum_congr rfl fun j _ => by simp only [doorInnerMode, eq_comm]
    have hX : ∀ w : Sym2 V → ℝ, ∀ j < N, doorCutsX (fun j => p (N - j)) (fun j => q (N - j)) j w = fun a b => doorCutsX p q (N - 1 - j) w b a := fun w j hj => by
      funext a b
      unfold doorCutsX
      rw [Sym2.eq_swap]
      simp only [show N - j = N - 1 - j + 1 by omega, show N - (j + 1) = N - 1 - j by omega]
    refine ⟨⟨Z, fun w hw => DoorThreesWalkRow.back T first last N0 (hX w) ((c2 w hw).row f1 N0), fun B hB => wide hB (c1.mono (fun _ h => h) subset_rfl fun w _ => by rw [parts])⟩,
      fun w => ∑ j ∈ Finset.range N, C j (doorCutsX (fun j => p (N - j)) (fun j => q (N - j)) j w), fun w hw => ?_, fun B hB => wide hB (d3.mono (fun _ h => h) subset_rfl fun w _ => ?_)⟩
    · exact DoorThreesRoundRow.back first last N0 (hX w)
        (doorThrees_round_row (X := fun j => doorCutsX (fun j => p (N - j)) (fun j => q (N - j)) j w) o0 f1 f2 N0 (fun j hj => doorCuts_known K.rev P' nodes.le hj hw) (fun j hj => d1 j (Nat.zero_le _) hj) d2)
    · rw [← parts l' r' w]; unfold doorCutsRest doorThreesParts; rw [Finset.range_eq_Ico]

end Plans

/-! ## Offline at one cut -/

section Offline

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H : ℕ → ℝ} {o H' : ℝ} {k : ℕ → MissKind} {κ : ℕ → DoorCutsKind} {μ : Sym2 V → ℕ} {w : Sym2 V → ℝ}
section At

variable {κ : DoorCutsKind} {i : ℕ} (C : ClosedRun G lo N S p q H (fun _ => o) k H' μ) (T : DoorCutsThinAt G p q κ i)

include C T

/-- **A tour that walks, at one cut.** -/
theorem doorThrees_off_odd_at {l' r' : ℕ → Bool} (o0 : 0 < o) (hi' : i < N) (hx : DoorCutsNum κ o (doorCutsX p q i w)) (h : Odd (closedDeg (growthNodes N S) μ (p 0)))
    (hs : ¬ κ.Solo → r' i = decide (Odd (closedOut S μ i (q i))) ∧ l' (i + 1) = decide (Odd (closedInn S μ i (q (i + 1))))) :
    DoorThreesOdd κ o (doorCutsX p q i w) (r' i) (l' (i + 1)) (2 * closedOver S μ w i - doorCutsSave o S p q μ i) := by
  have h : Odd (closedBetween μ (S i) (S (i + 1))) := by rw [← Nat.not_even_iff_odd] at h ⊢; exact fun h' => h ((C.parity hi').1 h')
  by_cases solo : κ.Solo
  · obtain ⟨a, b, hk⟩ := id solo
    obtain ⟨n1, n2⟩ := hx a b (by rw [hk]; simp [DoorCutsKind.mask])
    obtain ⟨u1, u2⟩ := (doorInner_single_num o0 n1 n2).1 h
    rw [doorCuts_save_solo_at C T hi' solo, (doorCuts_solo_at C T hi' hk w).2.2, sub_zero]
    refine ⟨fun a' b' e => ?_, fun c => absurd solo c, fun u v e => ?_, fun u v e => ?_, fun u v e => ?_⟩ <;> rw [hk] at e <;> cases e
    exact ⟨u1, u2⟩
  · obtain ⟨⟨h1, h2⟩, e1, e2, m⟩ := doorCuts_open_at C T hi' solo w
    rw [e1] at h
    obtain ⟨s1, s2⟩ := hs solo
    rw [doorCuts_save_open_at C T hi' solo, e2]
    have a1 : closedOut S μ i (q i) = _ := h1 true
    have a2 : closedInn S μ i (q (i + 1)) = _ := h2 true
    rw [a1] at s1
    rw [a2] at s2
    have or : Odd (doorCutsN p q μ i (r' i) false + doorCutsN p q μ i (r' i) true) := by
      rw [s1]
      unfold doorCutsAll at h
      by_cases c : Odd (doorCutsN p q μ i true false + doorCutsN p q μ i true true)
      · rw [decide_eq_true c]; exact c
      · rw [decide_eq_false c]; rw [Nat.odd_iff] at *; omega
    have ol : Odd (doorCutsN p q μ i false (l' (i + 1)) + doorCutsN p q μ i true (l' (i + 1))) := by
      rw [s2]
      unfold doorCutsAll at h
      by_cases c : Odd (doorCutsN p q μ i false true + doorCutsN p q μ i true true)
      · rw [decide_eq_true c]; exact c
      · rw [decide_eq_false c]; rw [Nat.odd_iff] at *; omega
    refine ⟨fun a b e => absurd ⟨a, b, e⟩ solo, fun _ => ?_, fun u v e e1 e2 => ?_, fun u v e e1 => ?_, fun u v e e1 => ?_⟩
    · obtain ⟨a, b, m', hab⟩ := doorCuts_odd hx o0 m h
      exact ⟨a, b, m', by linarith⟩
    · rw [e1] at or
      rw [e2] at ol
      have := doorCuts_odd_bad hx o0 m h e or ol
      unfold doorThreesSum
      linarith
    · rw [e1] at or
      have := doorThrees_odd_at hx o0 m h (doorThrees_used_u (by rw [← e]; exact m) or)
      linarith
    · rw [e1] at ol
      have := doorThrees_odd_at hx o0 m h (doorThrees_used_v (by rw [← e]; exact m) ol)
      linarith

/-- **A closed tour, at one cut.** -/
theorem doorThrees_off_even_at (o0 : 0 < o) (hi' : i < N) (hx : DoorCutsNum κ o (doorCutsX p q i w)) (h : Even (closedDeg (growthNodes N S) μ (p 0))) :
    DoorThreesEven κ o (doorCutsX p q i w) (2 * closedOver S μ w i - doorCutsSave o S p q μ i + if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0) := by
  have h := (C.parity hi').2 h
  by_cases solo : κ.Solo
  · obtain ⟨a, b, hk⟩ := id solo
    obtain ⟨n1, n2⟩ := hx a b (by rw [hk]; simp [DoorCutsKind.mask])
    obtain ⟨u1, u2⟩ := (doorInner_single_num o0 n1 n2).2 h
    rw [doorCuts_save_solo_at C T hi' solo, (doorCuts_solo_at C T hi' hk w).2.2, sub_zero]
    refine ⟨fun a' b' e => ?_, fun c => absurd solo c, fun c => absurd solo c⟩
    rw [hk] at e; cases e
    exact ⟨u1, u2⟩
  · obtain ⟨-, e1, e2, m⟩ := doorCuts_open_at C T hi' solo w
    rw [e1] at h
    have some : ∃ a b, κ.mask a b = true := by obtain ⟨b, m, -⟩ := doorCuts_low_get solo (fun _ _ => 0) false; exact ⟨_, _, m⟩
    rw [doorCuts_save_open_at C T hi' solo, e1, e2]
    refine ⟨fun a b e => absurd ⟨a, b, e⟩ solo, fun _ e π c W => ?_, fun _ e c W => ?_⟩
    · have := (doorCuts_cut_even hx o0 m h W (doorCuts_round_low solo hx o0 le_rfl fun h => h.elim) some).1
      linarith
    · have := (doorCuts_cut_even hx o0 m h (doorCuts_walk_forced hx o0 not_false) W some).2
      linarith

end At

variable (C : ClosedRun G lo N S p q H (fun _ => o) k H' μ) (T : DoorCutsThin G N p q κ)

include C T

/-- `doorThrees_off_odd_at` in a row. -/
theorem doorThrees_off_odd {i : ℕ} {l' r' : ℕ → Bool} (o0 : 0 < o) (hi' : i < N) (hx : DoorCutsNum (κ i) o (doorCutsX p q i w)) (h : Odd (closedDeg (growthNodes N S) μ (p 0)))
    (hs : ¬ (κ i).Solo → r' i = decide (Odd (closedOut S μ i (q i))) ∧ l' (i + 1) = decide (Odd (closedInn S μ i (q (i + 1))))) :
    DoorThreesOdd (κ i) o (doorCutsX p q i w) (r' i) (l' (i + 1)) (2 * closedOver S μ w i - doorCutsSave o S p q μ i) := doorThrees_off_odd_at C (T.cut hi') o0 hi' hx h hs

/-- `doorThrees_off_even_at` in a row. -/
theorem doorThrees_off_even {i : ℕ} (o0 : 0 < o) (hi' : i < N) (hx : DoorCutsNum (κ i) o (doorCutsX p q i w)) (h : Even (closedDeg (growthNodes N S) μ (p 0))) :
    DoorThreesEven (κ i) o (doorCutsX p q i w) (2 * closedOver S μ w i - doorCutsSave o S p q μ i + if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0) := doorThrees_off_even_at C (T.cut hi') o0 hi' hx h

end Offline

/-! ## A row is a part -/

section Rows

variable {V : Type} {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H g Q : ℕ → ℝ} {F R : ℕ → (Sym2 V → ℝ) → ℝ} {o H' : ℝ} {k : ℕ → MissKind} {κ : ℕ → DoorCutsKind}

/-- **A row of parts is a part**: a single link at both ends, and between them single links, pairs, full cuts and cuts with three links in any number and any order, at most `5 · 10^8` cuts in all; the next cut weighs at least `2 (1 + 10^-10) o`. -/
theorem doorThrees_row [DecidableEq V] (E : MissFrame G lo N S p q H (fun _ => o) k H') (K : DoorCutsLinks G lo hi N p q o κ) (T : DoorCutsThin G N p q κ) (first : (κ 0).Solo) (last : (κ (N - 1)).Solo)
    (P : ∀ i ≤ N, DoorInnerCosts G lo hi (S i) (p i) (q i) (H i) (g i) (Q i) (F i) (R i)) (N2 : 2 ≤ N) (hN : N ≤ 5 * 10 ^ 8) (hne : ∀ i, 0 < i → i < N → p i ≠ q i) (hQ : Q 0 = 0 ∧ Q N = 0) (grow : 2 * fullCutsBand * o ≤ H') :
    ∃ g' Q' F' R', DoorInnerCosts G lo hi (growthNodes N S) (p 0) (p N) H' g' Q' F' R' := by
  classical
  have o0 : 0 < o := E.pos 0 E.some
  have hN' : (N : ℝ) ≤ 500000000 := by exact_mod_cast hN
  have mem : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi' => ⟨(P i hi').memp, (P i hi').memq⟩
  obtain ⟨l, r, s1, b1⟩ := doorCuts_best N κ true (fun l r => doorInnerAim N Q l r - 2 * (doorThreesV N κ l r 0 (l 0) : ℝ) * o) fun l r l' r' h => by
    rw [doorCuts_aim_congr h, doorThrees_V_congr (κ' := κ) (fun _ _ => rfl) h N 0 (by omega), (h 0 (Nat.zero_le _)).1]
  obtain ⟨l', r', s2, b2⟩ := doorCuts_best N κ false (fun l r => doorInnerAim N Q l r) fun l r l' r' h => doorCuts_aim_congr h
  have plans := doorThrees_plans K first last P o0 E.some E.first E.last s1 s2
  obtain ⟨⟨Z₁, c1, c3⟩, Z₂, d1, d3⟩ := plans false
  obtain ⟨⟨Z₃, c4, c6⟩, Z₄, d4, d6⟩ := plans true
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = doorCutsSolos N κ 0 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 * (doorThreesV N κ l r 0 (l 0) : ℝ) * o := ⟨_, rfl⟩
  have S2 : 2 * o ≤ s * o := by
    have : 2 ≤ doorCutsSolos N κ 0 := by
      have := Finset.sum_le_sum_of_subset (s := {0, N - 1}) (t := Finset.Ico 0 N) (f := fun i => if (κ i).Solo then 1 else 0) (fun i hi' => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi'; exact Finset.mem_Ico.2 (by omega))
      rw [Finset.sum_pair (by omega), ite_eq_left first, ite_eq_left last] at this
      unfold doorCutsSolos
      convert this
    have := doorThrees_cast o0 this
    rw [← hs] at this
    exact_mod_cast this
  have num : ∀ w, GrowthOk G (growthNodes N S) lo hi w → ∀ i < N, DoorCutsNum (κ i) o (doorCutsX p q i w) := fun w hw i hi' => doorCuts_known K P subset_rfl hi' hw
  have small : (N : ℝ) * (4 / 10000000000 * o) ≤ 2 / 10 * o := by nlinarith
  have small' : (N : ℝ) * (1 / 10000000000 * o) ≤ 1 / 20 * o := by nlinarith
  have No : (N : ℝ) * o ≤ 500000000 * o := mul_le_mul_of_nonneg_right hN' o0.le
  have h2 : 2 * o ≤ H' := (doorWalks_band o0).1.trans grow
  have g0 : 0 ≤ ∑ i ∈ Finset.range (N + 1), g i := Finset.sum_nonneg fun i hi' => (P i (by have := Finset.mem_range.1 hi'; omega)).posg
  -- each pair of a walk and a round trip
  have main : ∀ {Z Z' : (Sym2 V → ℝ) → ℝ}, (∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorThreesWalkRow N κ o l r (fun j => doorCutsX p q j w) (Z w)) →
      (∀ w, GrowthOk G (growthNodes N S) lo hi w → DoorThreesRoundRow N κ o (fun j => doorCutsX p q j w) (Z' w)) → ∀ w, GrowthOk G (growthNodes N S) lo hi w →
      (doorThreesParts N l r F R 0 w + Z w ≤ 100000000000 * (∑ i ∈ Finset.range (N + 1), g i + o / 10) ∧ doorThreesParts N l' r' F R 0 w + Z' w ≤ 100000000000 * (∑ i ∈ Finset.range (N + 1), g i + o / 10)) ∧
      ∀ μ, ClosedUse G (growthNodes N S) (p 0) (p N) μ →
        (Odd (closedDeg (growthNodes N S) μ (p 0)) → doorThreesParts N l r F R 0 w + Z w + (∑ i ∈ Finset.range (N + 1), g i + o / 10) ≤ 2 * closedCost (growthNodes N S) μ w ∧
          doorThreesParts N l' r' F R 0 w + Z' w + (∑ i ∈ Finset.range (N + 1), g i + o / 10) ≤ 2 * closedCost (growthNodes N S) μ w + (doorInnerAim N Q l r - X - doorInnerAim N Q l' r' + (N + s) * o - 8 / 5 * o)) ∧
        (Even (closedDeg (growthNodes N S) μ (p 0)) → ∃ z, 0 ≤ z ∧ z ≤ 61 / 10 * o ∧ (ClosedJoin (growthNodes N S) (p 0) (p N) μ → z = 0) ∧
          doorThreesParts N l r F R 0 w + Z w + (∑ i ∈ Finset.range (N + 1), g i + o / 10) + (doorInnerAim N Q l r - X - doorInnerAim N Q l' r' + (N + s) * o - 8 / 5 * o) + 11 / 5 * o ≤ 2 * closedCost (growthNodes N S) μ w + z ∧
          doorThreesParts N l' r' F R 0 w + Z' w + (∑ i ∈ Finset.range (N + 1), g i + o / 10) + 11 / 5 * o ≤ 2 * closedCost (growthNodes N S) μ w + z) := by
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
      obtain ⟨u, v, t, odd, key⟩ := doorCuts_parts D T P hne hQ hw
      have loss := doorCuts_loss_sum D o0 hne
      have k1 := key l r
      have k2 := key l' r'
      rw [D.weight w]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [decide_eq_true h] at t
        have ap := (doorInner_apart D o0).1 (U.join_of_odd h)
        have z' : 0 ≤ ∑ i ∈ Finset.range N, if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0 := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
        have cut := fun i (hi' : i < N) => doorThrees_off_odd (l' := u) (r' := v) D T o0 hi' (num w hw i hi') h (odd i hi')
        have a := y1.odd _ u v t cut
        have b := y2.odd _ u v t cut
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at a b
        rw [← hX] at a
        rw [← hs] at b
        have := b1 u v t
        rw [← hX] at this
        have few := doorThrees_few t first last E.some
        constructor <;> linarith
      · rw [decide_eq_false (Nat.not_odd_iff_even.2 h)] at t
        have ap := doorInner_apart D o0
        have z' : 0 ≤ ∑ i ∈ Finset.range N, if closedBetween μ (S i) (S (i + 1)) = 0 then 61 / 10 * o else 0 := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
        have z'' : 0 ≤ ∑ i ∈ Finset.range (N - 1), if ClosedBad S p q μ i then 2 * o else 0 := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
        have cut := fun i (hi' : i < N) => doorThrees_off_even D T o0 hi' (num w hw i hi') h
        have a := y1.even _ cut
        have b := y2.even _ cut
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at a b
        rw [← hX, ← hs] at a
        rw [← hs] at b
        have := b2 u v t
        refine ⟨_, add_nonneg z' z'', ap.2, ap.1, ?_, ?_⟩ <;> linarith
  have m1 := main c1 d1
  have m2 := main c4 d4
  refine ⟨∑ i ∈ Finset.range (N + 1), g i + o / 10, doorInnerAim N Q l r - X - doorInnerAim N Q l' r' + (N + s) * o - 8 / 5 * o,
    fun w => max (doorThreesParts N l r F R 0 w + Z₁ w) (doorThreesParts N l r F R 0 w + Z₃ w), fun w => max (doorThreesParts N l' r' F R 0 w + Z₂ w) (doorThreesParts N l' r' F R 0 w + Z₄ w),
    growth_sub (Nat.zero_le _) S (mem 0 (Nat.zero_le _)).1, growth_sub le_rfl S (mem N le_rfl).1, by linarith, fun B hB => (c3 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_left _ _, fun B hB => (c6 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_right _ _,
    fun B hB => (d3 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_left _ _, fun B hB => (d6 B hB).mono (fun _ h => h) subset_rfl fun _ _ => le_max_right _ _, fun w hw μ U h => ?_, fun w hw μ U h J => ?_, fun w hw μ U h => ?_, fun w hw => max_le (m1 w hw).1.1 (m2 w hw).1.1, fun w hw => max_le (m1 w hw).1.2 (m2 w hw).1.2⟩
  · obtain ⟨a1, a2⟩ := ((m1 w hw).2 μ U).1 h
    obtain ⟨a3, a4⟩ := ((m2 w hw).2 μ U).1 h
    constructor
    · rcases max_choice (doorThreesParts N l r F R 0 w + Z₁ w) (doorThreesParts N l r F R 0 w + Z₃ w) with e | e <;> rw [e] <;> assumption
    · rcases max_choice (doorThreesParts N l' r' F R 0 w + Z₂ w) (doorThreesParts N l' r' F R 0 w + Z₄ w) with e | e <;> rw [e] <;> assumption
  · obtain ⟨z, -, -, z1, a1, a2⟩ := ((m1 w hw).2 μ U).2 h
    obtain ⟨z', -, -, z2, a3, a4⟩ := ((m2 w hw).2 μ U).2 h
    rw [z1 J] at a1 a2
    rw [z2 J] at a3 a4
    constructor
    · rcases max_choice (doorThreesParts N l r F R 0 w + Z₁ w) (doorThreesParts N l r F R 0 w + Z₃ w) with e | e <;> rw [e] <;> linarith
    · rcases max_choice (doorThreesParts N l' r' F R 0 w + Z₂ w) (doorThreesParts N l' r' F R 0 w + Z₄ w) with e | e <;> rw [e] <;> linarith
  · obtain ⟨z, -, z1, -, a1, a2⟩ := ((m1 w hw).2 μ U).2 h
    obtain ⟨z', -, z2, -, a3, a4⟩ := ((m2 w hw).2 μ U).2 h
    constructor
    · rcases max_choice (doorThreesParts N l r F R 0 w + Z₁ w) (doorThreesParts N l r F R 0 w + Z₃ w) with e | e <;> rw [e] <;> linarith
    · rcases max_choice (doorThreesParts N l' r' F R 0 w + Z₂ w) (doorThreesParts N l' r' F R 0 w + Z₄ w) with e | e <;> rw [e] <;> linarith

/-- **The order of the cuts** `0, …, M` of a row: an order of `EstimatesDoorCuts`, or one link at both ends and between them single links, pairs, full cuts and cuts with three links in **any** number and order, at most `5 · 10^8` cuts in all. -/
def DoorThreesOrder (M : ℕ) (k : ℕ → MissKind) : Prop :=
  DoorCutsOrder M k ∨ (1 ≤ M ∧ M + 1 ≤ 5 * 10 ^ 8 ∧ k 0 = .into ∧ k M = .out ∧ ∀ i, 0 < i → i < M → k i = .pair ∨ k i = .one ∨ k i = .full ∨ k i = .three)

/-- **A row with the order `DoorThreesOrder` is a part if its parts are**, for growth at least `2 (1 + 10^-10)`.  The names of the ports are chosen as in `doorCuts_layout`. -/
theorem doorThrees_layout [DecidableEq V] (X : DoorPairsLayout DoorThreesOrder G lo hi N S p q H o k H') (long : 2 ≤ N) (grow : 2 * fullCutsBand * o ≤ H') (h : ∀ i ≤ N, DoorInnerGood G lo hi (S i) (p i) (q i) (H i)) :
    DoorInnerGood G lo hi (growthNodes N S) (p 0) (p N) H' := by
  classical
  rcases X.order with old | new
  · exact doorCuts_layout { X with order := old } long grow h
  obtain ⟨N9, k0, k1, kk⟩ : N ≤ 5 * 10 ^ 8 ∧ k 0 = .into ∧ k (N - 1) = .out ∧ ∀ i, 0 < i → i < N - 1 → k i = .pair ∨ k i = .one ∨ k i = .full ∨ k i = .three :=
    ⟨by have := new.2.1; omega, new.2.2⟩
  have E := X.frame
  obtain ⟨f, hf⟩ := doorInner_align E.cut
  have E' := doorInner_frame E f
  have h' : ∀ i ≤ N, DoorInnerGood G lo hi (S i) (doorInnerPort (p i) (q i) (f i)) (doorInnerPort (p i) (q i) !f i) (H i) := fun i hi' => by
    cases f i
    exacts [h i hi', (h i hi').flip]
  choose! g Q F R P PQ using h'
  have single : ∀ i < N, (k i = .into ∨ k i = .out ∨ k i = .one) → ((k i = .into ∧ p i = q i) ∨ (k i = .out ∧ p (i + 1) = q (i + 1)) ∨ k i = .one) → ∃ κ, DoorCutsNamed G p q f i (k i) κ := fun i hi' h1 h2 => by
    obtain ⟨c, d, hs⟩ := doorShort_single (E.cut i hi') h2
    obtain ⟨a, ha⟩ := doorInner_port_of hs.1
    obtain ⟨b, hb⟩ := doorInner_port_of hs.2.1
    exact ⟨.one (a ^^ f i) (b ^^ f (i + 1)), Or.inl ⟨h1, _, _, rfl, by simpa [← ha, ← hb] using hs⟩⟩
  have named : ∀ i, ∃ κ, i < N → DoorCutsNamed G p q f i (k i) κ := fun i => by
    by_cases hi' : i < N
    · suffices ∃ κ, DoorCutsNamed G p q f i (k i) κ from this.imp fun _ h _ => h
      rcases Nat.eq_zero_or_pos i with rfl | i0
      · exact single 0 hi' (Or.inl k0) (Or.inl ⟨k0, E.first⟩)
      · rcases Nat.lt_or_ge i (N - 1) with t | t
        · rcases kk i i0 t with e | e | e | e
          · exact ⟨.pair, Or.inr ⟨Or.inl ⟨e, rfl⟩, fun a b => (hf i hi' e a b).trans (by simp [DoorCutsKind.mask])⟩⟩
          · exact single i hi' (Or.inr (Or.inr e)) (Or.inr (Or.inr e))
          · have c := E.cut i hi'
            rw [e] at c ⊢
            have po : ∀ i a, doorInnerPort (p i) (q i) a = p i ∨ doorInnerPort (p i) (q i) a = q i := fun i a => by
              cases a
              exacts [Or.inl rfl, Or.inr rfl]
            exact ⟨.full, Or.inr ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun a b => ⟨fun _ => rfl, fun _ => c _ _ (po _ _) (po _ _)⟩⟩⟩
          · have c := E.cut i hi'
            rw [e] at c ⊢
            exact doorCuts_named_three c
        · obtain rfl : i = N - 1 := by omega
          exact single _ hi' (Or.inr (Or.inl k1)) (Or.inr (Or.inl ⟨k1, by rw [Nat.sub_add_cancel E.some]; exact E.last⟩))
    · exact ⟨.pair, fun a => absurd a hi'⟩
  choose κ hκ using named
  have sol : ∀ i < N, ((κ i).Solo ↔ i = 0 ∨ i = N - 1 ∨ k i = .one) := fun i hi' => by
    constructor
    · intro hs
      by_contra c
      push Not at c
      rcases hκ i hi' with ⟨h, -⟩ | ⟨h, -⟩
      · rcases kk i (by omega) (by omega) with e | e | e | e
        · rw [e] at h; simp at h
        · exact c.2.2 e
        · rw [e] at h; simp at h
        · rw [e] at h; simp at h
      · exact doorCuts_not_solo (by rcases h with h | h | h; exacts [Or.inl h.2, Or.inr (Or.inl h.2), Or.inr (Or.inr h.2)]) hs
    · intro hs
      rcases hκ i hi' with ⟨-, a, b, h, -⟩ | ⟨h, -⟩
      · exact ⟨a, b, h⟩
      · exfalso
        rcases hs with rfl | rfl | hs
        · rw [k0] at h; simp at h
        · rw [k1] at h; simp at h
        · rw [hs] at h; simp at h
  have po : ∀ i a, doorInnerPort (p i) (q i) a = p i ∨ doorInnerPort (p i) (q i) a = q i := fun i a => by
    cases a
    exacts [Or.inl rfl, Or.inr rfl]
  have K : DoorCutsLinks G lo hi N (fun i => doorInnerPort (p i) (q i) (f i)) (fun i => doorInnerPort (p i) (q i) !f i) o κ := by
    refine ⟨fun i hi' a b m => ?_, fun i hi' a b => ?_⟩ <;> simp only [doorInner_port_xor]
    · rcases hκ i hi' with ⟨-, a', b', e, hs⟩ | ⟨-, hs⟩
      · rw [e] at m
        simp only [DoorCutsKind.mask, Bool.and_eq_true, beq_iff_eq] at m
        rw [m.1, m.2]; exact hs.2.2.1
      · exact (hs a b).2 m
    · exact fun hab => ⟨E.low i hi' _ _ (po _ _) (po _ _) hab, X.high i hi' _ _ (po _ _) (po _ _) hab⟩
  have T : DoorCutsThin G N (fun i => doorInnerPort (p i) (q i) (f i)) (fun i => doorInnerPort (p i) (q i) !f i) κ := by
    refine ⟨fun i hi' a b e a' b' => ?_, fun i hi' hs a b => ?_, fun i hi' hs => ?_⟩
    · simp only [doorInner_port_xor]
      rcases hκ i hi' with ⟨-, a'', b'', e', hs⟩ | ⟨h, -⟩
      · rw [e] at e'; cases e'
        exact hs.2.2.2 _ _ (po _ _) (po _ _)
      · exact absurd ⟨a, b, e⟩ (doorCuts_not_solo (by rcases h with h | h | h; exacts [Or.inl h.2, Or.inr (Or.inl h.2), Or.inr (Or.inr h.2)]))
    · simp only [doorInner_port_xor]
      rcases hκ i hi' with ⟨-, a'', b'', e', -⟩ | ⟨-, h⟩
      · exact absurd ⟨_, _, e'⟩ hs
      · exact (h a b).1
    · rw [sol i hi'] at hs
      push Not at hs
      exact ⟨fun e => X.two i (by omega) hi' (by cases hh : f i <;> rw [hh] at e; exacts [e, e.symm]), fun e => X.two (i + 1) (by omega) (by omega) (by cases hh : f (i + 1) <;> rw [hh] at e; exacts [e, e.symm])⟩
  obtain ⟨g', Q', F', R', Y⟩ := doorThrees_row E' K T ((sol 0 E.some).2 (Or.inl rfl)) ((sol (N - 1) (by omega)).2 (Or.inr (Or.inl rfl))) P long N9 (fun i i0 i1 e => X.two i i0 i1 (by cases hh : f i <;> rw [hh] at e; exacts [e, e.symm]))
    ⟨PQ 0 (Nat.zero_le _) E'.first, PQ N le_rfl E'.last⟩ grow
  have e0 : doorInnerPort (p 0) (q 0) (f 0) = p 0 := by rw [← E.first, doorInner_port_self]
  have eN : doorInnerPort (p N) (q N) (f N) = p N := by rw [← E.last, doorInner_port_self]
  simp only [e0, eN] at Y
  exact ⟨g', Q', F', R', Y, fun e => absurd e fun e => Finset.disjoint_left.1 (E.apart 0 (Nat.zero_le _) N le_rfl (by omega)) (e0 ▸ (P 0 (Nat.zero_le _)).memp) (e ▸ (eN ▸ (P N le_rfl).memp))⟩

end Rows

/-! ## Nested rows -/

section Nests

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {S : Finset V} {p q : V} {H : ℝ}

/-- **Every nested row of any depth is a part**: the rows have the order `DoorThreesOrder`, and the growth is at least `2 (1 + 10^-10)`. -/
theorem doorThrees_nest (h : DoorShortNest DoorThreesOrder G lo hi S p q H) : DoorInnerGood G lo hi S p q H := by
  induction h with
  | node v hH => exact ⟨_, _, _, _, doorInner_node v hH, fun _ => rfl⟩
  | flip _ ih => exact ih.flip
  | @row N S p q H o k H' X grow h ih =>
    have E := X.frame
    by_cases long : 2 ≤ N
    · exact doorThrees_layout X long grow ih
    · obtain rfl : N = 1 := by have := E.some; omega
      have k0 : k 0 = .full := by
        rcases X.order with (⟨-, a⟩ | ⟨a, -⟩) | ⟨a, -⟩
        · exact a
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
theorem doorThrees_plan (h : DoorShortNest DoorThreesOrder G lo hi S p q H) : ∃ T, ModesPlan G (GrowthOk G S lo hi) S p q fullCutsRatio T := by
  obtain ⟨g, Q, F, R, P, Q0⟩ := doorThrees_nest h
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
theorem doorThrees_tree_plan (h : DoorShortTree DoorThreesOrder o X) {m : ℕ} (e : X.V ≃ Fin m) {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ} (h1 : ∀ a b, G.Adj (e a) (e b) ↔ X.G.Adj a b)
    (h2 : ∀ a b, lo s(e a, e b) = X.lo s(a, b) ∧ hi s(e a, e b) = X.hi s(a, b)) : ∃ T, ModesPlan G (GrowthOk G Finset.univ lo hi) Finset.univ (e (X.port false)) (e (X.port true)) fullCutsRatio T := by
  let fX : Fintype X.V := X.fin
  let dX : DecidableEq X.V := X.dec
  have Z : DoorShortNest DoorThreesOrder G lo hi (Finset.univ.map e.toEmbedding) (e (X.port false)) (e (X.port true)) o :=
    DoorShortNest.copy e.toEmbedding (show DoorShortNest DoorThreesOrder X.G X.lo X.hi Finset.univ (X.port false) (X.port true) o from h.box) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩
  rw [Finset.map_univ_equiv] at Z
  exact doorThrees_plan Z

/-- **Trees of rows of any depth, with the order `DoorThreesOrder` in every row**; the growth is at least `2 (1 + 10^-10)`.
The box is an instance of the model with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights. -/
theorem doorThrees_tree (h : DoorShortTree DoorThreesOrder o X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  have link : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b) := by
    induction h with
    | flip _ ih => exact ih
    | row => exact rowLengths_link _ _ _
  refine ⟨doorPairs_known_of h.pairs.good.2.1 h.pairs.good.2.2 (fun e _ _ _ h1 h2 => ?_) link, fun I hI => ?_⟩
  · obtain ⟨T, hT⟩ := doorThrees_tree_plan h e h1 h2
    exact ⟨T, hT.tour⟩
  · refine ((fullCutsRule_of_plan I).2.2 ?_).trans (min_le_right _ _)
    obtain ⟨e, h1, h2, h3, h4⟩ := hI
    obtain ⟨T, hT⟩ := doorThrees_tree_plan h e h1 h2
    rw [← h3, ← h4] at hT
    have hR : BranchLink I.known.G Finset.univ = I.known.G.Adj := by
      funext a b; simp [BranchLink]
    have hM : ∀ T, IsTour I.known T ↔ ModesTour I.known.G Finset.univ I.known.s I.known.t T := fun T =>
      ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩, fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
    exact ⟨T, hT.online, fun w => (hM _).2 (hT.tour w), fun w hw P hP => hT.cost w (fun a b hab => hw _ hab.1) P ((hM P).1 hP)⟩

theorem doorThrees_levels_tree {o : ℕ → ℝ} {n : ℕ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (h : DoorPairsLevels DoorThreesOrder o n X) : DoorShortTree DoorThreesOrder (o n) X := by
  have b : (2 : ℝ) ≤ 2 * fullCutsBand := by unfold fullCutsBand; norm_num
  have pos : ∀ n, 0 < o n := fun n => by
    induction n with
    | zero => linarith
    | succ n ih => exact (mul_pos (by linarith) ih).trans_le (h1 n)
  induction h with
  | zero => exact .row one_pos (fun j => j.elim0) (fun _ => rowLengths_one) ⟨fun _ _ => Or.inl rfl, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩ (by rw [mul_one]; exact h0)
  | flip _ ih => exact .flip ih
  | @succ n _ _ _ _ _ hc _ hκ ih => exact .row (pos n) ih hc hκ (h1 n)

/-- **Levels of every depth.**  Each box of level `n` is an instance with `ϑ = 2` and at least `n + 2` nodes, on which `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`; the constant does not depend on `n`. -/
theorem doorThrees_levels {o : ℕ → ℝ} {n : ℕ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (h : DoorPairsLevels DoorThreesOrder o n X) : FullCutsSolved n X := by
  obtain ⟨⟨K, h2, h3⟩, h4⟩ := doorThrees_tree (doorThrees_levels_tree h0 h1 h)
  refine ⟨⟨K, h2, h3, ?_⟩, h4⟩
  obtain ⟨e, -⟩ := h2
  have := doorPairs_card h
  rwa [Nat.card_congr e, Nat.card_fin] at this

/-- **Every order of the inner cuts is allowed.** -/
theorem doorThrees_pattern {z : ℕ → MissKind} {M : ℕ} (M1 : 1 ≤ M) (hM : M + 1 ≤ 5 * 10 ^ 8) (hz : ∀ i, 0 < i → i < M → z i = .pair ∨ z i = .one ∨ z i = .full ∨ z i = .three) : DoorPairsPattern DoorThreesOrder M (doorCutsBetween z M) := by
  obtain ⟨k0, k1, k2⟩ := doorCuts_between (z := z) M1
  refine ⟨fun i hi' => ?_, Or.inr ⟨M1, hM, k0, k1, fun i i0 i1 => by rw [k2 i i0 i1]; exact hz i i0 i1⟩⟩
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · exact Or.inr (Or.inl ⟨k0, by omega⟩)
  · rcases hi'.eq_or_lt with rfl | t
    exacts [Or.inr (Or.inr (Or.inl ⟨k1, i0⟩)), Or.inr (Or.inr (Or.inr ⟨i0, t⟩))]

/-- **Runs of cuts with three links only**: `M - 1` of them next to each other between the two single links at the ends.  For `M ≥ 3` this order is not in `DoorCutsOrder`. -/
theorem doorThrees_new {M : ℕ} (M3 : 3 ≤ M) (hM : M + 1 ≤ 5 * 10 ^ 8) : DoorPairsPattern DoorThreesOrder M (doorCutsBetween (fun _ => .three) M) ∧ ¬ DoorPairsPattern DoorCutsOrder M (doorCutsBetween (fun _ => .three) M) := by
  refine ⟨doorThrees_pattern (by omega) hM fun _ _ _ => Or.inr (Or.inr (Or.inr rfl)), fun bad => ?_⟩
  obtain ⟨-, -, k2⟩ := doorCuts_between (z := fun _ => .three) (M := M) (by omega)
  rcases bad.order with ⟨h, -⟩ | ⟨-, -, -, -, -, h⟩
  · omega
  · rcases h 1 (by omega) (by omega) (k2 1 (by omega) (by omega)) with ⟨i, i0, i1, e, -⟩ | h
    · rw [k2 i i0 i1] at e; cases e
    · have := h 2 (by omega) (by omega) (by omega) fun t t1 t2 => by
        rw [k2 t (by omega) (by omega)]; exact fun h => by cases h
      rw [k2 2 (by omega) (by omega)] at this; cases this

/-- **Boxes of all levels**: `Y (n + 1)` is a row of `ℓ n` copies of `Y n` with any allowed cuts `κ n`.  All of them are solved with the same constant. -/
theorem doorThrees_exists {o : ℕ → ℝ} (h0 : 2 * fullCutsBand ≤ o 0) (h1 : ∀ n, 2 * fullCutsBand * o n ≤ o (n + 1)) (ℓ : ℕ → ℕ) (κ : ℕ → ℕ → MissKind) (hℓ : ∀ n, 1 ≤ ℓ n ∧ DoorPairsPattern DoorThreesOrder (ℓ n) (κ n)) :
    ∃ Y : ℕ → GrowthBox, Y 0 = oneSidedBase ∧ (∀ n, Y (n + 1) = missBox (fun _ : Fin (ℓ n) => Y n) (o n) (fun _ => 1) (κ n)) ∧ ∀ n, DoorPairsLevels DoorThreesOrder o n (Y n) ∧ FullCutsSolved n (Y n) := by
  let Y : ℕ → GrowthBox := fun n => Nat.rec oneSidedBase (fun n B => missBox (fun _ : Fin (ℓ n) => B) (o n) (fun _ => 1) (κ n)) n
  have lev : ∀ n, DoorPairsLevels DoorThreesOrder o n (Y n) := fun n => by
    induction n with
    | zero => exact .zero
    | succ n ih => exact .succ (hℓ n).1 (X := fun _ => Y n) (fun _ => ih) (c := fun _ => 1) (fun _ => rowLengths_one) (hℓ n).2
  exact ⟨Y, rfl, fun _ => rfl, fun n => ⟨lev n, doorThrees_levels h0 h1 (lev n)⟩⟩

/-- **No family of these instances proves row E2 at `ϑ = 2`.** -/
theorem doorThrees_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (∃ (X : GrowthBox) (o : ℝ), DoorShortTree DoorThreesOrder o X ∧ FirstCopy X I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, ⟨X, o, h1, h2⟩, h3⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  exact h3.trans ((doorThrees_tree h1).2 I h2)

end Boxes


end MobilityMatters.Survey.OnlineExploration.EstimatesDoorThrees
