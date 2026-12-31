module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanWays
@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders with the ends `s` and `t` joined by short links, anywhere in the ladder

Hub task #7706 (continues `EstimatesFanWays`, #7695), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  The task asks for three things.  **Item (1) is reached in part**: `s` and `t` joined by short links of one side, at any place of the ladder, or joined by a way of cost at most `10^-1000/20` of every tour.  Open without a change between them: `s` or `t` on the long side with a heavy rung.  **Items (2) and (3) are not reached**: ends that are far from each other, with changes between them, and so all ladders, are open.

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  A *change* is a column where the shorter side link moves to the other side.  `5/3 ≤ ϑ ≤ 2`.

1. **Closed walks in all ladders** (`fanEnds_closed`): from **any** node back to it there is an online plan of ratio `ϑ - 10⁻¹⁰⁰⁰`.  Nothing is asked: any rungs, any side links, any number of changes, any start.
2. **The ratio** (`fanEnds_ratio`) is at most `min(ϑ, 2) - 10⁻¹²⁰⁰` if `s` and `t` lie on one side `a`, and in each gap **between** them the link on this side is not longer than the other one.  Nothing is asked of the gaps before and behind them.  Up to the constant this contains `fanWays_ratio` and `fanWays_ratio_back`.  `fanEnds_example` gives the instances.
3. **Ends on any sides** (`fanEnds_ratio_near`): the ratio is at most `min(ϑ, 2) - 10⁻¹⁰⁰⁰ / 2` if some way from `s` to `t` has a lower price of at most `10⁻¹⁰⁰⁰ / 20` of that of each walk from `s` to `t` through all nodes.  This includes `s` and `t` on the long side, or on different sides, if the rungs and links between them are light in this sense.

## Proof

*From a hub in the middle* (`fanEnds_orient`).  In `EstimatesFanStates` a closed walk from column `0` is a sum of jumps, one for each run, and the robot goes out along one side and back along the other one.  Now it starts in the run `p, …, q`, on the side `a` that `f` names there.  It goes right along `a`, comes back along the other side as far as column `0`, and goes right along `a` to the start.  Each jump is still made once.
The part behind the run is `fanStates_runs` (`fanEnds_right`), the part before it is the same for the ladder read from right to left (`fanEnds_left`), and the jump over the run of the start lies between them.  At the two ends of this run the prices of the jumps fit together (`fanEnds_pay`).

*Two orientations* (`fanEnds_gain`).  This walk gains at the changes where `f` leaves the side `a`.  The same walk in the ladder read from right to left goes left first; it gains at the changes where `f` comes to the side `a`.  One of the two has half of the rungs at the changes.

*Start on the long side* (`fanEnds_long`).  If the rung of the start is light against the rungs at the changes, the robot goes over it to the hub and at the end back.  If it is not light, then the long links next to it are not light either, since they are at least as long as the rung.  All links of the start are heavy then, the robot sees them all, and its first choice gives a gain (`fanEnds_heavy`, from `fanStates_pick`).

*All ladders* (`fanEnds_collapse`, `fanEnds_closed_metric`).  As in `EstimatesFanWays`: shortest ways, one fixed walk at the thin gaps if these are not light, and otherwise the thin gaps are contracted.  The start may lie in any group.  The extra column in front of the ladder, which was used there for a start on the long side, is not needed.  Offline, a closed walk may start at any of its nodes (`fanGate_rotate`).

*Ends near to each other* (`fanEnds_near`, `fanEnds_plan`).  A closed plan and then the way from `s` to `t`.  If this way is not light, the short links are not light, and `fanSides_gain` (#7679) is enough.

No program was run for this file.

## Status

"Ladder data" means: `RungsLadder`, lower ends `> 0` on the links.  "Long links" means `FanEndsLong`: the rung at each change is at most the long links on both sides of it.  "Closed walk" means the passages `FanStatesTour`.  "Run" means `FanStatesRun`.

| source | Lean | status |
|---|---|---|
| (none) a run read from right to left | `fanEnds_run`, `fanEnds_run_back`, `fanEnds_side_run` | PROVED (hypotheses: a run) |
| (none) a closed walk read from right to left | `fanEnds_deg`, `fanEnds_tour` | PROVED (hypotheses: passages of the ladder only; a closed walk) |
| (none) no way on, side links, the price of an end of a run, read from right to left | `fanEnds_left_iff`, `fanEnds_right_iff`, `fanEnds_side`, `fanEnds_pay` | PROVED (hypotheses: `p < q ≤ K` and the same condition at the end; `j < K`; closed walk and run) |
| (none) the gains at the changes | `fanEnds_mu_nonneg`, `fanEnds_mu_le`, `fanEnds_long_turn` | PROVED (hypotheses: ladder data; long links; long links) |
| (none) the parts behind and before a run | `fanEnds_right`, `fanEnds_left` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, long links, a run) |
| (none) a closed plan from a hub, one orientation | `fanEnds_orient` | PROVED (hypotheses: as before, the start in a column of the run on the side that `f` names there) |
| (none) the run of a gap | `fanEnds_run_at` | PROVED (hypotheses: `j < K`) |
| (none) a closed plan from a hub, the gain | `fanEnds_gain` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, long links, the start on the side that `f` names in a gap next to it) |
| (none) all links of the start are heavy, any graph | `fanEnds_heavy` | PROVED (hypotheses: `5/3 ≤ θ ≤ 2`, lower ends `> 0`, a node other than the start, a walk through all nodes, `μ ≥ 0`, each link of the start has a lower end of at least `μ`) |
| (none) closed plans, long links | `fanEnds_long` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, link on the side `f j` at most the other one, both rungs next to a gap at most the other one) |
| (none) the thin gaps are contracted, any start | `fanEnds_collapse` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, in each gap of `Θ` the link on the side `f j` is at most the other one, and the two rungs next to the gap are at most `1 + 1/(4 · 10³⁹³)` times this other one; the loss is `1000` times the side links of the other gaps) |
| (none) closed plans, no rung longer than a detour | `fanEnds_closed_metric` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, `FanWaysMetric`) |
| (none) **closed plans in all ladders** | `fanEnds_closed` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`) |
| (none) ends near to each other, any graph | `fanEnds_near` | PROVED (hypotheses: `θ ≤ 2`, lower ends `> 0`, `κ > 0`, a plan of ratio `θ - κ` for closed walks, a way to the other end with a price of at most `κ / 20` of each tour) |
| (none) the plan, ends joined by short links | `fanEnds_plan` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, both ends on the side `a`, in the gaps between them the link on this side is at most the other one) |
| (none) **the ratio, item (1)** | `fanEnds_ratio` | PROVED (hypotheses: `RungsLadder` on all nodes, `5/3 ≤ ϑ ≤ 2`, `s` and `t` on the side `a`, in the gaps between them the link on this side is at most the other one) |
| (none) the ratio, ends near to each other on any sides | `fanEnds_ratio_near` | PROVED (hypotheses: `RungsLadder` on all nodes, `5/3 ≤ ϑ ≤ 2`, a way from `s` to `t` with a lower price of at most `10⁻¹⁰⁰⁰ / 20` of each tour) |
| (none) the instances | `fanEnds_example` | PROVED (hypotheses: all rungs and side links `> 0`, `5/3 ≤ θ ≤ 2`, two different nodes on the side `a`, in the gaps between them the link on this side is at most the other one) |
| (none) no change between `s` and `t`, one of them on the long side with a heavy rung (rest of item (1)); changes between `s` and `t` (item (2)), all ladders (item (3)) | none | NOT STATED: open, see below |
| (none) a family of ladders that forces `min(ϑ, 2)` | none | NOT STATED: there is none in the classes above for `5/3 ≤ ϑ ≤ 2` |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

What is left for ladders and `5/3 ≤ ϑ ≤ 2` are **ends that are far from each other**: no way from `s` to `t` is light in the sense of `fanEnds_ratio_near`, `s` and `t` are not joined along one side by the shorter links of the gaps, and no earlier file applies (`EstimatesFanChange`: at most one change; `EstimatesFanHubs`: the rungs at the changes light against every tour, or at most `10` times the short links; `EstimatesFanForce`: two classes with special ends).  These are:

* changes between `s` and `t`: a tour crosses these gaps an odd number of times, so neither the flip at a thin gap (`fanWays_flip`) nor the independent jumps apply as they are;
* no change between `s` and `t`, but `s` or `t` on the long side there, with a rung that is not light (also in the first run, and also `s` and `t` in one column with a heavy rung between them).

This includes ladders with exactly two heavy changes and such ends.

Also not covered: `ϑ > 2` and `ϑ < 5/3`; graphs that are not ladders (only `fanEnds_heavy` and `fanEnds_near` hold in any graph); randomised algorithms; lower bounds.  The constants are not optimised.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanEnds
open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesComplete
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLowTheta
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesSparse
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesBranches
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesModes
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesChords
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLooks
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLadders
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesRungs
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesOpposite
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLongRungs
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesShortSides
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLadders
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGate
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanTwoGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanManyGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanSides
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanHubs
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanStates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanWays

/-! ## The ladder read from right to left -/

section Turn

variable {K : ℕ} {f : ℕ → Bool} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ} {p q : ℕ}

/-- The sides, read from right to left. -/
def fanEndsF (K : ℕ) (f : ℕ → Bool) : ℕ → Bool := fun j => f (K - 1 - j)

/-- The passages of the side links, read from right to left. -/
def fanEndsM (K : ℕ) (m : Bool → ℕ → ℕ) : Bool → ℕ → ℕ := fun b j => if j < K then m b (K - 1 - j) else 0

/-- The passages of the rungs, read from right to left. -/
def fanEndsN (K : ℕ) (n : ℕ → ℕ) : ℕ → ℕ := fun i => if i ≤ K then n (K - i) else 0

/-- A run stays a run. -/
theorem fanEnds_run (h : FanStatesRun K f p q) : FanStatesRun K (fanEndsF K f) (K - q) (K - p) := by
  have h1 := h.lt
  have h2 := h.le
  refine ⟨by omega, by omega, fun j j1 j2 => ?_, fun h0 => ?_, fun h0 => ?_⟩
  · unfold fanEndsF
    exact (h.same _ (by omega) (by omega)).trans (h.same _ (by omega) (by omega)).symm
  · unfold fanEndsF
    rw [show K - 1 - (K - q - 1) = q by omega, show K - 1 - (K - q) = q - 1 by omega]
    exact (h.right (by omega)).symm
  · unfold fanEndsF
    rw [show K - 1 - (K - p - 1) = p by omega, show K - 1 - (K - p) = p - 1 by omega]
    exact (h.left (by omega)).symm

/-- A run of the ladder read from right to left is a run. -/
theorem fanEnds_run_back {x y : ℕ} (h : FanStatesRun K (fanEndsF K f) x y) : FanStatesRun K f (K - y) (K - x) := by
  have h3 := fanEnds_run h
  have e : ∀ j < K, fanEndsF K (fanEndsF K f) j = f j := fun j hj => by unfold fanEndsF; rw [show K - 1 - (K - 1 - j) = j by omega]
  have h4 := h3.lt
  have h5 := h3.le
  refine ⟨h4, h5, fun j j1 j2 => ?_, fun h0 => ?_, fun h0 => ?_⟩
  · rw [← e j (by omega), ← e (K - y) (by omega)]; exact h3.same j j1 j2
  · rw [← e (K - y - 1) (by omega), ← e (K - y) (by omega)]; exact h3.left h0
  · rw [← e (K - x - 1) (by omega), ← e (K - x) h0]; exact h3.right h0

/-- The passages at a node. -/
theorem fanEnds_deg (hi : FanStatesIn K m n) (b : Bool) (x : ℕ) : fanStatesDeg (fanEndsM K m) (fanEndsN K n) (b, x) = if x ≤ K then fanStatesDeg m n (b, K - x) else 0 := by
  have z : m b K = 0 := by_contra fun h => absurd (hi.1 b K h) (lt_irrefl _)
  unfold fanStatesDeg fanEndsM fanEndsN
  by_cases hx : x ≤ K
  · simp only [hx, ite_true]
    rcases Nat.eq_zero_or_pos x with rfl | x0
    · rcases Nat.eq_zero_or_pos K with rfl | k0
      · simp [z]
      · simp [k0, k0.ne', z]
    · have a1 : x - 1 < K := by omega
      rw [ite_eq_right (by omega), ite_eq_left a1, show K - 1 - (x - 1) = K - x by omega]
      rcases hx.lt_or_eq with h | rfl
      · rw [ite_eq_left h, ite_eq_right (by omega), show K - 1 - x = K - x - 1 by omega]; omega
      · simp
  · have a1 : ¬ x - 1 < K := by omega
    have a2 : ¬ x < K := by omega
    simp [hx, a1, a2]

/-- **A closed walk, read from right to left.** -/
theorem fanEnds_tour (T : FanStatesTour K f m n) : FanStatesTour K (fanEndsF K f) (fanEndsM K m) (fanEndsN K n) := by
  refine ⟨⟨fun a j h => ?_, fun i h => ?_⟩, fun v => ?_, fun U hU h0 a j hj => ?_⟩
  · by_contra hc; exact h (ite_eq_right hc)
  · by_contra hc; exact h (ite_eq_right hc)
  · obtain ⟨b, x⟩ := v
    rw [fanEnds_deg T.inside]
    split_ifs
    exacts [T.even _, Even.zero]
  · have := fanWays_all T (U := fun b i => U b (K - i)) ⟨fun b i hi => by
      have hK := T.inside.1 b i hi
      have := hU.1 b (K - 1 - i) (by unfold fanEndsM; rwa [ite_eq_left (by omega), show K - 1 - (K - 1 - i) = i by omega])
      rw [show K - 1 - i + 1 = K - i by omega] at this
      beta_reduce; rw [show K - (i + 1) = K - 1 - i by omega]; exact this.symm, fun i hi => by
      have hK := T.inside.2 i hi
      exact hU.2 (K - i) (by unfold fanEndsN; rwa [ite_eq_left (by omega), show K - (K - i) = i by omega])⟩ (a := fanEndsF K f 0) (b := a) (i := K) (k := K - j) le_rfl (by omega) (by rwa [Nat.sub_self])
    rwa [show K - (K - j) = j by omega] at this

/-- No way on at the left end, read from right to left. -/
theorem fanEnds_left_iff {L : ℕ → ℕ} {rc lc : Prop} (hpq : p < q) (hq : q ≤ K) (hc : lc ↔ rc) :
    FanStatesRight (K - q) (K - p) lc (fun j => if j < K then L (K - 1 - j) else 0) (fanEndsN K n) ↔ FanStatesLeft p q rc L n := by
  constructor
  · rintro ⟨h, a1, a2, a3, a4, a5⟩
    refine ⟨K - h, by omega, by omega, fun e => hc.not.1 (a3 (by omega)), fun e => ?_, fun i i1 i2 => ?_⟩
    · have := a4 (by omega)
      beta_reduce at this
      rwa [ite_eq_left (by omega), show K - 1 - (h - 1) = K - h by omega] at this
    · have := a5 (K - i) (by omega) (by omega)
      unfold fanEndsN at this
      rwa [ite_eq_left (by omega), show K - (K - i) = i by omega] at this
  · rintro ⟨h, a1, a2, a3, a4, a5⟩
    refine ⟨K - h, by omega, by omega, fun e => hc.not.2 (a3 (by omega)), fun e => ?_, fun i i1 i2 => ?_⟩
    · beta_reduce; rw [ite_eq_left (by omega), show K - 1 - (K - h - 1) = h by omega]; exact a4 (by omega)
    · unfold fanEndsN
      rw [ite_eq_left (by omega)]; exact a5 _ (by omega) (by omega)

/-- No way on at the right end, read from right to left. -/
theorem fanEnds_right_iff {L : ℕ → ℕ} {rc lc : Prop} (hpq : p < q) (hq : q ≤ K) (hc : rc ↔ lc) :
    FanStatesLeft (K - q) (K - p) rc (fun j => if j < K then L (K - 1 - j) else 0) (fanEndsN K n) ↔ FanStatesRight p q lc L n := by
  constructor
  · rintro ⟨h, a1, a2, a3, a4, a5⟩
    refine ⟨K - h, by omega, by omega, fun e => hc.not.1 (a3 (by omega)), fun e => ?_, fun i i1 i2 => ?_⟩
    · have := a4 (by omega)
      beta_reduce at this
      rwa [ite_eq_left (by omega), show K - 1 - h = K - h - 1 by omega] at this
    · have := a5 (K - i) (by omega) (by omega)
      unfold fanEndsN at this
      rwa [ite_eq_left (by omega), show K - (K - i) = i by omega] at this
  · rintro ⟨h, a1, a2, a3, a4, a5⟩
    refine ⟨K - h, by omega, by omega, fun e => hc.not.2 (a3 (by omega)), fun e => ?_, fun i i1 i2 => ?_⟩
    · beta_reduce; rw [ite_eq_left (by omega), show K - 1 - (K - h) = h - 1 by omega]; exact a4 (by omega)
    · unfold fanEndsN
      rw [ite_eq_left (by omega)]; exact a5 _ (by omega) (by omega)

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ}

/-- The nodes, read from right to left. -/
def fanEndsC (K : ℕ) (c : Bool → ℕ → V) : Bool → ℕ → V := fun a i => c a (K - i)

/-- The side links, read from right to left. -/
theorem fanEnds_side (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (b : Bool) {j : ℕ} (hj : j < K) : rungsSide (fanEndsC K c) w b j = rungsSide c w b (K - 1 - j) := by
  have := (fanTwoGates_turned c w b (show K - 1 - j < K by omega)).1
  rwa [show K - 1 - (K - 1 - j) = j by omega] at this

/-- The side in the turned run. -/
theorem fanEnds_side_run (h : FanStatesRun K f p q) : fanEndsF K f (K - q) = f p := by
  have h1 := h.lt
  have h2 := h.le
  unfold fanEndsF
  rw [show K - 1 - (K - q) = q - 1 by omega]; exact h.same _ (by omega) (by omega)

/-- **The price of the left end of a run** is that of the right end, read from right to left. -/
theorem fanEnds_pay (T : FanStatesTour K f m n) (h : FanStatesRun K f p q) (w : Sym2 V → ℝ) : (fanEnds_tour T).payR (fanEndsC K c) lo w (K - q) (K - p) = T.payL c lo w p q := by
  have h1 := h.lt
  have h2 := h.le
  have r : ∀ w : Sym2 V → ℝ, rungsRung (fanEndsC K c) w (K - p) = rungsRung c w p := fun w => by
    change rungsRung c w (K - (K - p)) = _
    rw [show K - (K - p) = p by omega]
  have n1 : fanEndsN K n (K - p) = n p := by unfold fanEndsN; rw [ite_eq_left (by omega), show K - (K - p) = p by omega]
  have m1 : fanEndsM K m (!fanEndsF K f (K - q)) (K - p - 1) = m (!f p) p := by
    unfold fanEndsM; rw [ite_eq_left (by omega), show K - 1 - (K - p - 1) = p by omega, fanEnds_side_run h]
  unfold FanStatesTour.payR FanStatesTour.payL
  rw [r, r, n1, m1]
  by_cases p0 : 0 < p
  · rw [ite_eq_left (show K - p < K by omega), ite_eq_left p0]
    have e1 : (fanEnds_tour T).R (K - q) (K - p) = T.L p q := propext (by
      unfold FanStatesTour.R FanStatesTour.L
      rw [fanEnds_side_run h]
      exact fanEnds_left_iff h1 h2 (by omega))
    have e2 : (fanEnds_tour T).stuckL (K - p) = T.stuckR p := propext (by
      constructor
      · rintro ⟨r, r1, r2⟩
        have q1 := r1.le
        obtain ⟨x, rfl⟩ : ∃ x, r = K - x := ⟨K - r, by omega⟩
        have r3 : FanStatesRun K f (K - (K - x)) p := by
          have a := fanEnds_run_back r1
          rwa [show K - (K - p) = p by omega] at a
        refine ⟨_, r3, ?_⟩
        have h4 := r3.lt
        unfold FanStatesTour.L at r2
        rw [show K - x = K - (K - (K - x)) by omega, fanEnds_side_run r3] at r2
        exact (fanEnds_right_iff h4 r3.le (by omega)).1 r2
      · rintro ⟨x, x1, x2⟩
        refine ⟨K - x, fanEnds_run x1, ?_⟩
        unfold FanStatesTour.L
        rw [fanEnds_side_run x1]
        exact (fanEnds_right_iff x1.lt x1.le (by have := x1.lt; omega)).2 x2)
    rw [e1, e2]
  · rw [ite_eq_right (show ¬ K - p < K by omega), ite_eq_right p0]

/-- The rungs, `0` behind the ladder. -/
noncomputable def fanEndsMu (K : ℕ) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (i : ℕ) : ℝ := if i ≤ K then rungsRung c lo i else 0

/-- They are not negative. -/
theorem fanEnds_mu_nonneg (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (i : ℕ) : 0 ≤ fanEndsMu K c lo i := by
  unfold fanEndsMu; split_ifs with h
  exacts [(hlo _ _ (H.rung false h)).le, le_rfl]

end Turn

/-! ## The closed walk from a hub in the middle -/

section Middle

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {f : ℕ → Bool} {p q : ℕ}

/-- **Long links next to each change**: the rung at a change is at most the long links on both sides. -/
def FanEndsLong (K : ℕ) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (f : ℕ → Bool) : Prop :=
  ∀ i, 0 < i → i < K → f (i - 1) ≠ f i → rungsRung c lo i ≤ rungsSide c lo (!f i) i ∧ rungsRung c lo i ≤ rungsSide c lo (!f (i - 1)) (i - 1)

/-- The same, read from right to left. -/
theorem fanEnds_long_turn (hx : FanEndsLong K c lo f) : FanEndsLong K (fanEndsC K c) lo (fanEndsF K f) := by
  intro i i0 iK hc
  unfold fanEndsF at hc
  rw [show K - 1 - (i - 1) = K - i by omega, show K - 1 - i = K - i - 1 by omega] at hc
  obtain ⟨h1, h2⟩ := hx (K - i) (by omega) (by omega) hc.symm
  rw [fanEnds_side c lo _ iK, fanEnds_side c lo _ (show i - 1 < K by omega)]
  unfold fanEndsF
  rw [show K - 1 - (i - 1) = K - i by omega, show K - 1 - i = K - i - 1 by omega]
  exact ⟨h2, h1⟩

/-- The gains are allowed at each change. -/
theorem fanEnds_mu_le (hx : FanEndsLong K c lo f) : ∀ i, 0 < i → i < K → f (i - 1) ≠ f i → fanEndsMu K c lo i ≤ rungsRung c lo i ∧ fanEndsMu K c lo i ≤ rungsSide c lo (!f i) i ∧ fanEndsMu K c lo i ≤ rungsSide c lo (!f (i - 1)) (i - 1) := fun i i0 iK hc => by
  have e : fanEndsMu K c lo i = rungsRung c lo i := ite_eq_left iK.le
  rw [e]; exact ⟨le_rfl, hx i i0 iK hc⟩

open Classical in
/-- **The part of the ladder behind a run**, out along the side `σ` and back along the other one, as in `fanStates_runs`.  The price of the right end of the run is given back. -/
theorem fanEnds_right [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hx : FanEndsLong K c lo f) (σ : Bool) (h : FanStatesRun K f p q) :
    ∃ J, ModesOnline J ∧ (∀ w, LooksWay G B (c (if q < K then σ else f p) q) (c (if q < K then !σ else f p) q) (J w)) ∧ (∀ w b i, q < i → i ≤ K → c b i ∈ J w) ∧
      ∀ w, ChordsOk G B lo θ w → ∀ (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) (T : FanStatesTour K f m n),
        walkWeight w (J w) + fanStatesGain K f (fanEndsMu K c lo) σ p ≤
          θ * (∑ j ∈ Finset.Ico q K, (m (!f j) j : ℝ) * rungsSide c w (!f j) j + ∑ i ∈ Finset.Ico q (K + 1), (n i : ℝ) * rungsRung c w i - T.payR c lo w p q) + 5 * ∑ j ∈ Finset.Ico q K, rungsSide c w (f j) j +
            if f p = σ ∧ q < K ∧ (¬ T.R p q ∨ n q ≠ 0) then fanEndsMu K c lo q / 100 else 0 := by
  have hpq := h.lt
  have hq := h.le
  have last : f (q - 1) = f p := h.same (q - 1) (by omega) (by omega)
  have hμ := fanEnds_mu_nonneg H hlo
  set μ := fanEndsMu K c lo with hμd
  rcases hq.lt_or_eq with q0 | rfl
  · have qp : 0 < q := by omega
    obtain ⟨r, h'⟩ := fanStates_next q0 fun _ => h.right q0
    obtain ⟨J₃, o3, w3, m3, cost'⟩ := fanStates_runs H h1 h2 hlo (fanStates_ways H hlo hx) σ hμ (fanEnds_mu_le hx) K q r (by omega) h'
    simp only [qp, ite_true] at w3
    simp only [q0, ite_true]
    refine ⟨J₃, o3, w3, fun w b i i1 i2 => m3 w b i i1.le i2, fun w hw m n T => ?_⟩
    have a2 := cost' w hw m n T
    have rq := H.rung false hq
    have a3 := fanStates_pays (s := T.R p q) (t := T.L q r) (s' := T.stuckR q) (t' := T.stuckL q) (k := n q) (x := m (!f p) (q - 1)) (y := m (!f q) q) (a := rungsRung c lo q) (b := rungsRung c w q) (hlo _ _ rq).le (hw _ _ rq).1 (fun hR => ⟨p, h, hR⟩) (fun hL => ⟨r, h', hL⟩)
      (fun hR => fanStates_right_even hpq (fun i i1 _ => by
        have := T.even (!f p, i)
        simp only [fanStatesDeg] at this
        rwa [ite_eq_right (by omega)] at this) (fun h0 => by
        have := T.even (!f p, p)
        simp only [fanStatesDeg] at this
        rwa [ite_eq_left (by omega), add_zero] at this) hR)
      (fun hL => fanStates_left_even h'.lt (fun i i1 _ => by
        have := T.even (!f q, i)
        simp only [fanStatesDeg] at this
        rwa [ite_eq_right (by omega)] at this) (fun h0 => by
        have := T.even (!f q, r)
        have h3 : m (!f q) r = 0 := by_contra fun e => h0 (T.inside.1 _ r e)
        simp only [fanStatesDeg] at this
        rwa [ite_eq_right (by have := h'.lt; omega), h3, add_zero] at this) hL) (T.cross h q0) (T.cut h h')
    have e1 : T.payR c lo w p q = fanStatesPay (T.R p q) (T.stuckL q) (n q) (m (!f p) (q - 1)) (rungsRung c w q) (rungsRung c lo q) := ite_eq_left q0
    have e2 : T.payL c lo w q r = fanStatesPay (T.L q r) (T.stuckR q) (n q) (m (!f q) q) (rungsRung c w q) (rungsRung c lo q) := ite_eq_left qp
    rw [← e1, ← e2] at a3
    have e3 : fanStatesGain K f μ σ p ≤ fanStatesGain K f μ σ q + (if f p = σ ∧ q < K ∧ (¬ T.R p q ∨ n q ≠ 0) then μ q / 100 else 0) + (if f q ≠ σ ∧ 0 < q ∧ (¬ T.L q r ∨ n q ≠ 0) then μ q / 100 else 0) := by
      have g0 : 0 ≤ μ q / 100 := div_nonneg (hμ q) (by norm_num)
      have g1 : fanStatesGain K f μ σ p = (if f (q - 1) ≠ f q ∧ f q ≠ σ then μ q / 100 else 0) + fanStatesGain K f μ σ q := by
        unfold fanStatesGain
        rw [← Finset.sum_Ico_consecutive _ (show p + 1 ≤ q by omega) hq, Finset.sum_eq_zero fun i hi => ?_, zero_add, Finset.sum_eq_sum_Ico_succ_bot q0]
        have hi := Finset.mem_Ico.1 hi
        exact ite_eq_right fun e => e.1 (by rw [h.same i (by omega) hi.2, h.same (i - 1) (by omega) (by omega)])
      rw [g1]
      by_cases k : f q ≠ σ
      · have k1 : f p = σ := by
          have := h.right q0
          rw [last] at this
          revert this k; cases f p <;> cases f q <;> cases σ <;> simp
        have k2 : (¬ T.R p q ∨ n q ≠ 0) ∨ (¬ T.L q r ∨ n q ≠ 0) := by
          by_contra k3
          push Not at k3
          exact T.cut h h' k3.1.1 k3.2.1 k3.1.2
        rw [ite_eq_left ⟨h.right q0, k⟩]
        rcases k2 with k2 | k2
        · rw [ite_eq_left (c := f p = σ ∧ _) ⟨k1, q0, k2⟩]
          split_ifs <;> linarith
        · rw [ite_eq_left (c := f q ≠ σ ∧ _) ⟨k, qp, k2⟩]
          split_ifs <;> linarith
      · rw [ite_eq_right (c := f (q - 1) ≠ f q ∧ _) fun e => k e.2]
        split_ifs <;> linarith
    simp only [q0, true_and] at e3
    have e6 : ∑ i ∈ Finset.Ico q (K + 1), (n i : ℝ) * rungsRung c w i = n q * rungsRung c w q + ∑ i ∈ Finset.Ico (q + 1) (K + 1), (n i : ℝ) * rungsRung c w i := Finset.sum_eq_sum_Ico_succ_bot (show q < K + 1 by omega) _
    have e10 := mul_le_mul_of_nonneg_left (show ∑ j ∈ Finset.Ico q K, (m (!f j) j : ℝ) * rungsSide c w (!f j) j + T.payL c lo w q r + ∑ i ∈ Finset.Ico (q + 1) (K + 1), (n i : ℝ) * rungsRung c w i ≤
      ∑ j ∈ Finset.Ico q K, (m (!f j) j : ℝ) * rungsSide c w (!f j) j + ∑ i ∈ Finset.Ico q (K + 1), (n i : ℝ) * rungsRung c w i - T.payR c lo w p q by rw [e6]; linarith) (show 0 ≤ θ by linarith)
    simp only [true_and]
    linarith
  · have hn := H.node (f p) hq
    simp only [lt_irrefl, ite_false]
    refine ⟨fun _ => [c (f p) q], modes_online_const _, fun w => ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact hn⟩, fun w b i i1 i2 => absurd i1 (by omega), fun w hw m n T => ?_⟩
    have e3 : fanStatesGain q f μ σ p = 0 := Finset.sum_eq_zero fun i hi => by
      have hi := Finset.mem_Ico.1 hi
      exact ite_eq_right fun e => e.1 (by rw [h.same i (by omega) hi.2, h.same (i - 1) (by omega) (by omega)])
    have e1 : T.payR c lo w p q = (n q : ℝ) * rungsRung c w q := ite_eq_right (lt_irrefl _)
    rw [e3, e1, Finset.Ico_self, Finset.sum_empty, Finset.sum_empty, Nat.Ico_succ_singleton, Finset.sum_singleton]
    simp [walkWeight]

open Classical in
/-- **The part of the ladder before a run**: from the side that `f` does not name in the run to column `0` and back along the other one. -/
theorem fanEnds_left [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hx : FanEndsLong K c lo f) (h : FanStatesRun K f p q) :
    ∃ J, ModesOnline J ∧ (∀ w, LooksWay G B (c (if 0 < p then !f p else f p) p) (c (f p) p) (J w)) ∧ (∀ w b i, i < p → c b i ∈ J w) ∧
      ∀ w, ChordsOk G B lo θ w → ∀ (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) (T : FanStatesTour K f m n),
        walkWeight w (J w) + ∑ i ∈ Finset.Ico 1 p, (if f (i - 1) ≠ f i ∧ f i ≠ f p then fanEndsMu K c lo i / 100 else 0) ≤
          θ * (∑ j ∈ Finset.range p, (m (!f j) j : ℝ) * rungsSide c w (!f j) j + ∑ i ∈ Finset.range (p + 1), (n i : ℝ) * rungsRung c w i - T.payL c lo w p q) + 5 * ∑ j ∈ Finset.range p, rungsSide c w (f j) j := by
  have hpq := h.lt
  have hq := h.le
  have hμ := fanEnds_mu_nonneg H hlo
  have ht := fanEnds_run h
  have hf := fanEnds_side_run h
  obtain ⟨J, o, w1, mm, cost⟩ := fanEnds_right (c := fanEndsC K c) H.turn h1 h2 hlo (fanEnds_long_turn hx) (!f p) ht
  have cp : ∀ b, fanEndsC K c b (K - p) = c b p := fun b => by change c b (K - (K - p)) = _; rw [show K - (K - p) = p by omega]
  refine ⟨J, o, fun w => ?_, fun w b i hi => ?_, fun w hw m n T => ?_⟩
  · have := w1 w
    rw [hf, cp, cp, Bool.not_not, ite_self] at this
    by_cases p0 : 0 < p
    · rw [ite_eq_left (show K - p < K by omega)] at this
      rwa [ite_eq_left p0]
    · rw [ite_eq_right (show ¬ K - p < K by omega)] at this
      rwa [ite_eq_right p0]
  · have := mm w b (K - i) (by omega) (by omega)
    change c b (K - (K - i)) ∈ _ at this
    rwa [show K - (K - i) = i by omega] at this
  · have a := cost w hw _ _ (fanEnds_tour T)
    rw [fanEnds_pay T h, hf, ite_eq_right (c := f p = (!f p) ∧ _) fun e => absurd e.1 (by cases f p <;> simp), add_zero] at a
    have s1 : ∑ j ∈ Finset.Ico (K - p) K, (fanEndsM K m (!fanEndsF K f j) j : ℝ) * rungsSide (fanEndsC K c) w (!fanEndsF K f j) j = ∑ j ∈ Finset.range p, (m (!f j) j : ℝ) * rungsSide c w (!f j) j := by
      refine Finset.sum_nbij' (fun j => K - 1 - j) (fun j => K - 1 - j) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) fun j hj => ?_
      · have := Finset.mem_Ico.1 hj; exact Finset.mem_range.2 (by omega)
      · have := Finset.mem_range.1 hj; exact Finset.mem_Ico.2 (by omega)
      · have := Finset.mem_Ico.1 hj; change K - 1 - (K - 1 - j) = j; omega
      · have := Finset.mem_range.1 hj; change K - 1 - (K - 1 - j) = j; omega
      · have := Finset.mem_Ico.1 hj
        rw [fanEnds_side c w _ this.2]
        unfold fanEndsM fanEndsF
        rw [ite_eq_left this.2]
    have s2 : ∑ j ∈ Finset.Ico (K - p) K, rungsSide (fanEndsC K c) w (fanEndsF K f j) j = ∑ j ∈ Finset.range p, rungsSide c w (f j) j := by
      refine Finset.sum_nbij' (fun j => K - 1 - j) (fun j => K - 1 - j) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) fun j hj => ?_
      · have := Finset.mem_Ico.1 hj; exact Finset.mem_range.2 (by omega)
      · have := Finset.mem_range.1 hj; exact Finset.mem_Ico.2 (by omega)
      · have := Finset.mem_Ico.1 hj; change K - 1 - (K - 1 - j) = j; omega
      · have := Finset.mem_range.1 hj; change K - 1 - (K - 1 - j) = j; omega
      · have := Finset.mem_Ico.1 hj
        rw [fanEnds_side c w _ this.2]
        rfl
    have s3 : ∑ i ∈ Finset.Ico (K - p) (K + 1), (fanEndsN K n i : ℝ) * rungsRung (fanEndsC K c) w i = ∑ i ∈ Finset.range (p + 1), (n i : ℝ) * rungsRung c w i := by
      refine Finset.sum_nbij' (fun j => K - j) (fun j => K - j) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) fun j hj => ?_
      · have := Finset.mem_Ico.1 hj; exact Finset.mem_range.2 (by omega)
      · have := Finset.mem_range.1 hj; exact Finset.mem_Ico.2 (by omega)
      · have := Finset.mem_Ico.1 hj; change K - (K - j) = j; omega
      · have := Finset.mem_range.1 hj; change K - (K - j) = j; omega
      · have := Finset.mem_Ico.1 hj
        unfold fanEndsN
        rw [ite_eq_left (by omega)]; rfl
    have s4 : ∑ i ∈ Finset.Ico 1 p, (if f (i - 1) ≠ f i ∧ f i ≠ f p then fanEndsMu K c lo i / 100 else 0) ≤ fanStatesGain K (fanEndsF K f) (fanEndsMu K (fanEndsC K c) lo) (!f p) (K - q) := by
      have e : fanStatesGain K (fanEndsF K f) (fanEndsMu K (fanEndsC K c) lo) (!f p) (K - q) = ∑ i ∈ Finset.Ico 1 q, (if f (i - 1) ≠ f i ∧ f i ≠ f p then fanEndsMu K c lo i / 100 else 0) := by
        unfold fanStatesGain
        refine Finset.sum_nbij' (fun j => K - j) (fun j => K - j) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) fun j hj => ?_
        · have := Finset.mem_Ico.1 hj; exact Finset.mem_Ico.2 (by omega)
        · have := Finset.mem_Ico.1 hj; exact Finset.mem_Ico.2 (by omega)
        · have := Finset.mem_Ico.1 hj; change K - (K - j) = j; omega
        · have := Finset.mem_Ico.1 hj; change K - (K - j) = j; omega
        · have := Finset.mem_Ico.1 hj
          have e1 : fanEndsMu K (fanEndsC K c) lo j = fanEndsMu K c lo (K - j) := by
            unfold fanEndsMu; rw [ite_eq_left (by omega), ite_eq_left (by omega)]; rfl
          rw [e1]
          unfold fanEndsF
          rw [show K - 1 - (j - 1) = K - j by omega, show K - 1 - j = K - j - 1 by omega]
          refine if_congr ?_ rfl rfl
          cases f (K - j) <;> cases f (K - j - 1) <;> cases f p <;> simp
      rw [e]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hpq.le) fun i _ _ => by
        split_ifs; exacts [div_nonneg (hμ i) (by norm_num), le_rfl]
    rw [s1, s2, s3] at a
    linarith

/-- **From a hub in the middle**: right along the side `f p`, back along the other side to column `0`, and right again to the start.  The robot gains at all changes where `f` leaves this side. -/
theorem fanEnds_orient [Fintype V] [DecidableEq V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hx : FanEndsLong K c lo f) (h : FanStatesRun K f p q) {i : ℕ} (hi : p ≤ i) (hi' : i ≤ q) :
    ∃ J, ModesOnline J ∧ (∀ w, ModesTour G B (c (f p) i) (c (f p) i) (J w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ (m : Bool → ℕ → ℕ) (n : ℕ → ℕ), FanStatesTour K f m n →
      walkWeight w (J w) + fanStatesGain K f (fanEndsMu K c lo) (f p) 0 ≤ θ * fanStatesCost K c w m n + 10 * ∑ j ∈ Finset.range K, rungsSide c lo (f j) j := by
  classical
  have hpq := h.lt
  have hq := h.le
  have hμ := fanEnds_mu_nonneg H hlo
  have nn : (!f p) ≠ f p := by cases f p <;> simp
  obtain ⟨l₁, a1, -, a3, a4⟩ := fanLadders_leg H (f p) hi' hq
  obtain ⟨l₂, b1, -, b3, b4⟩ := fanLadders_leg H (f p) hi (hi'.trans hq)
  obtain ⟨R, r1, r2, r3, r4⟩ := fanEnds_right H h1 h2 hlo hx (f p) h
  obtain ⟨L, l1, l2, l3, l4⟩ := fanEnds_left H h1 h2 hlo hx h
  obtain ⟨J, j1, j2, j3⟩ := fanStates_back H h1 h2 hlo (fanStates_ways H hlo hx) h (u := if 0 < p then !f p else f p) (v := if q < K then !f p else f p)
    ⟨fun h0 => ite_eq_left h0, fun e => by_contra fun h0 => nn (by rw [ite_eq_right h0] at e; exact e.symm)⟩ ⟨fun h0 => ite_eq_left h0, fun e => by_contra fun h0 => nn (by rw [ite_eq_right h0] at e; exact e.symm)⟩ (hμ q)
    (fun q0 => by
      obtain ⟨m1, -, m3⟩ := fanEnds_mu_le hx q (by omega) q0 (h.right q0)
      rw [h.same (q - 1) (by omega) (by omega)] at m3
      exact ⟨m1, m3⟩)
  have j2' : ∀ w, LooksWay G B (c (if q < K then !f p else f p) q) (c (if 0 < p then !f p else f p) p) (J w) := fun w => by
    have := fanHubs_reverse (j2 w).way; rwa [List.reverse_reverse] at this
  simp only [ite_self] at r2
  obtain ⟨J₁, o1, w1, c1, m1⟩ := fanGate_then (modes_online_const l₁) (fun _ => a1) r1 r2
  obtain ⟨J₂, o2, w2, c2, m2⟩ := fanGate_then o1 w1 j1 j2'
  obtain ⟨J₃, o3, w3, c3, m3⟩ := fanGate_then o2 w2 l1 l2
  obtain ⟨J₄, o4, w4, c4, m4⟩ := fanGate_then o3 w3 (modes_online_const l₂) fun _ => b1
  refine ⟨J₄, o4, fun w => (w4 w).tour fun v hv => ?_, fun w hw m n T => ?_⟩
  · obtain ⟨b, x, hx, rfl⟩ := (H.mem v).1 hv
    rw [m4, m3, m2, m1]
    rcases lt_or_ge x p with x1 | x1
    · exact Or.inl (Or.inr (l3 w b x x1))
    rcases lt_or_ge q x with x2 | x2
    · exact Or.inl (Or.inl (Or.inl (Or.inr (r3 w b x x2 hx))))
    by_cases hb : b = f p
    · subst hb
      rcases le_total x i with x3 | x3
      · exact Or.inr (b4 x x1 x3)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (a4 x x3 x2))))
    · obtain rfl : b = !f p := by revert hb; cases b <;> cases f p <;> simp
      exact Or.inl (Or.inl (Or.inr (List.mem_reverse.1 ((j2 w).mem x x1 x2))))
  · have d1 := r4 w hw m n T
    have d2 := j3 w hw m n T
    have d3 := l4 w hw m n T
    simp only [true_and] at d1
    have pos : ∀ b, ∀ j < K, 0 ≤ rungsSide c w b j := fun b j hj => (hlo _ _ (H.side b hj)).le.trans (hw _ _ (H.side b hj)).1
    have e1 : ∑ j ∈ Finset.range K, (m (!f j) j : ℝ) * rungsSide c w (!f j) j ≤ ∑ j ∈ Finset.range K, ((m false j : ℝ) * rungsSide c w false j + (m true j : ℝ) * rungsSide c w true j) := Finset.sum_le_sum fun j hj => by
      have b1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (m false j)) (pos false j (Finset.mem_range.1 hj))
      have b2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (m true j)) (pos true j (Finset.mem_range.1 hj))
      cases f j
      · rw [Bool.not_false]; linarith
      · rw [Bool.not_true]; linarith
    have e2 : ∑ j ∈ Finset.range K, rungsSide c w (f j) j ≤ 2 * ∑ j ∈ Finset.range K, rungsSide c lo (f j) j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => ((hw _ _ (H.side (f j) (Finset.mem_range.1 hj))).2).trans (mul_le_mul_of_nonneg_right h2 (hlo _ _ (H.side (f j) (Finset.mem_range.1 hj))).le)
    have split : ∀ g : ℕ → ℝ, ∑ j ∈ Finset.range K, g j = ∑ j ∈ Finset.range p, g j + ∑ j ∈ Finset.Ico p q, g j + ∑ j ∈ Finset.Ico q K, g j := fun g => by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.sum_Ico_consecutive _ (Nat.zero_le _) hpq.le, Finset.sum_Ico_consecutive _ (Nat.zero_le _) hq]
    have split' : ∀ g : ℕ → ℝ, ∑ j ∈ Finset.range (K + 1), g j = ∑ j ∈ Finset.range (p + 1), g j + ∑ j ∈ Finset.Ico (p + 1) q, g j + ∑ j ∈ Finset.Ico q (K + 1), g j := fun g => by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega), Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega)]
    have s1 : ∀ (g : Bool → ℕ → ℝ), ∑ j ∈ Finset.Ico p q, g (f p) j = ∑ j ∈ Finset.Ico p q, g (f j) j := fun g => Finset.sum_congr rfl fun j hj => by rw [h.same j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2]
    have e3 := split fun j => (m (!f j) j : ℝ) * rungsSide c w (!f j) j
    have e4 := split fun j => rungsSide c w (f j) j
    have e5 := split' fun j => (n j : ℝ) * rungsRung c w j
    have e6 := s1 fun b j => (m (!b) j : ℝ) * rungsSide c w (!b) j
    have e7 := s1 fun b j => rungsSide c w b j
    have e8 := Finset.sum_Ico_consecutive (fun j => rungsSide c w (f p) j) hi hi'
    have e9 : fanStatesGain K f (fanEndsMu K c lo) (f p) 0 = ∑ i ∈ Finset.Ico 1 p, (if f (i - 1) ≠ f i ∧ f i ≠ f p then fanEndsMu K c lo i / 100 else 0) + fanStatesGain K f (fanEndsMu K c lo) (f p) p := by
      unfold fanStatesGain
      rcases Nat.eq_zero_or_pos p with rfl | p0
      · simp
      · rw [← Finset.sum_Ico_consecutive _ (show 0 + 1 ≤ p by omega) (show p ≤ K by omega), Finset.sum_eq_sum_Ico_succ_bot (show p < K by omega), ite_eq_right (show ¬ (f (p - 1) ≠ f p ∧ f p ≠ f p) from fun e => e.2 rfl)]
        simp only [zero_add]
    unfold FanStatesTour.pay at d2
    rw [e6] at d2
    rw [e7] at d2 e8
    have e10 := mul_le_mul_of_nonneg_left (add_le_add_left e1 (∑ i ∈ Finset.range (K + 1), (n i : ℝ) * rungsRung c w i)) (show 0 ≤ θ by linarith)
    rw [e3, e5] at e10
    rw [c4, c3, c2, c1, a3, b3, e9]
    change _ ≤ θ * (_ + _) + _
    rw [e5]
    rw [e4] at e2
    split_ifs at d1 d2 <;> linarith

/-- The run of a gap. -/
theorem fanEnds_run_at {j : ℕ} (hj : j < K) : ∃ p q, FanStatesRun K f p q ∧ p ≤ j ∧ j < q := by
  classical
  have hex : ∃ p, p ≤ j ∧ ∀ x, p ≤ x → x ≤ j → f x = f j := ⟨j, le_rfl, fun x h1 h2 => by rw [le_antisymm h2 h1]⟩
  obtain ⟨a1, a2⟩ := Nat.find_spec hex
  have a3 : 0 < Nat.find hex → f (Nat.find hex - 1) ≠ f (Nat.find hex) := fun h0 e => by
    refine Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega) ⟨by omega, fun x h1 h2 => ?_⟩
    rcases h1.lt_or_eq with h3 | rfl
    · exact a2 x (by omega) h2
    · rw [e]; exact a2 _ le_rfl a1
  obtain ⟨q, hq⟩ := fanStates_next (show Nat.find hex < K by omega) a3
  refine ⟨_, q, hq, a1, ?_⟩
  by_contra hc
  have h1 := hq.lt
  exact hq.right (by omega) (by rw [a2 (q - 1) (by omega) (by omega), a2 q (by omega) (by omega)])

/-- **The gain from a hub in the middle**: the start is a node of the side that `f` names in the gap before it or in the gap behind it.  Both orientations together gain at all changes. -/
theorem fanEnds_gain [Fintype V] [DecidableEq V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hx : FanEndsLong K c lo f) {i j : ℕ} (hj : j < K) (hi : i = j ∨ i = j + 1) :
    ∃ J, ModesOnline J ∧ (∀ w, ModesTour G B (c (f j) i) (c (f j) i) (J w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c (f j) i) (c (f j) i) Z →
      walkWeight w (J w) + fanHubsRungs c lo K f / 200 ≤ θ * walkWeight w Z + 10 * ∑ j ∈ Finset.range K, rungsSide c lo (f j) j := by
  have tours : ∀ {c : Bool → ℕ → V} {f : ℕ → Bool}, RungsLadder G B K c → ∀ {g Z}, ModesTour G B g g Z → ∃ m n, FanStatesTour K f m n ∧ ∀ w, fanStatesCost K c w m n = walkWeight w Z := fun {c f} H {g Z} hZ => by
    obtain ⟨Z', z1, z2⟩ := fanGate_rotate hZ (H.node (f 0) (Nat.zero_le K))
    obtain ⟨m, n, T, hT⟩ := fanStates_tour H f z1
    exact ⟨m, n, T, fun w => (hT w).trans (z2 w)⟩
  have total : fanStatesGain K f (fanEndsMu K c lo) (f j) 0 + fanStatesGain K (fanEndsF K f) (fanEndsMu K (fanEndsC K c) lo) (f j) 0 = fanHubsRungs c lo K f / 100 := by
    have e : fanStatesGain K (fanEndsF K f) (fanEndsMu K (fanEndsC K c) lo) (f j) 0 = ∑ i ∈ Finset.Ico (0 + 1) K, (if f (i - 1) ≠ f i ∧ f (i - 1) ≠ f j then fanEndsMu K c lo i / 100 else 0) := by
      unfold fanStatesGain
      refine Finset.sum_nbij' (fun j => K - j) (fun j => K - j) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) fun x hj => ?_
      · have := Finset.mem_Ico.1 hj; exact Finset.mem_Ico.2 (by omega)
      · have := Finset.mem_Ico.1 hj; exact Finset.mem_Ico.2 (by omega)
      · have := Finset.mem_Ico.1 hj; change K - (K - j) = j; omega
      · have := Finset.mem_Ico.1 hj; change K - (K - j) = j; omega
      · have := Finset.mem_Ico.1 hj
        have e1 : fanEndsMu K (fanEndsC K c) lo x = fanEndsMu K c lo (K - x) := by
          unfold fanEndsMu; rw [ite_eq_left (by omega), ite_eq_left (by omega)]; rfl
        rw [e1]
        unfold fanEndsF
        rw [show K - 1 - (x - 1) = K - x by omega, show K - 1 - x = K - x - 1 by omega]
        refine if_congr (and_congr_left fun _ => ne_comm) rfl rfl
    rw [e]
    unfold fanStatesGain fanHubsRungs
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_Ico_eq_sum_range, show K - (0 + 1) = K - 1 by omega]
    refine Finset.sum_congr rfl fun x hx => ?_
    have := Finset.mem_range.1 hx
    rw [show 0 + 1 + x - 1 = x by omega, show 0 + 1 + x = x + 1 by omega, show fanEndsMu K c lo (x + 1) = rungsRung c lo (x + 1) from ite_eq_left (by omega)]
    cases f x <;> cases f (x + 1) <;> cases f j <;> simp
  by_cases hc : fanHubsRungs c lo K f / 200 ≤ fanStatesGain K f (fanEndsMu K c lo) (f j) 0
  · obtain ⟨p, q, h, p1, p2⟩ := fanEnds_run_at (f := f) hj
    obtain ⟨J, o, w1, cost⟩ := fanEnds_orient H h1 h2 hlo hx h (i := i) (by omega) (by omega)
    rw [← h.same j p1 p2] at w1 cost
    refine ⟨J, o, w1, fun w hw Z hZ => ?_⟩
    obtain ⟨m, n, T, hT⟩ := tours (f := f) H hZ
    have := cost w hw m n T
    rw [hT] at this
    linarith
  · obtain ⟨p, q, h, p1, p2⟩ := fanEnds_run_at (f := fanEndsF K f) (show K - 1 - j < K by omega)
    have H' : RungsLadder G B K (fanEndsC K c) := H.turn
    obtain ⟨J, o, w1, cost⟩ := fanEnds_orient H' h1 h2 hlo (fanEnds_long_turn hx) h (i := K - i) (by omega) (by have := h.le; omega)
    have e1 : fanEndsF K f p = f j := by rw [← h.same _ p1 p2]; unfold fanEndsF; rw [show K - 1 - (K - 1 - j) = j by omega]
    have e2 : fanEndsC K c (f j) (K - i) = c (f j) i := by change c _ (K - (K - i)) = _; rw [show K - (K - i) = i by omega]
    rw [e1, e2] at w1
    rw [e1] at cost
    refine ⟨J, o, w1, fun w hw Z hZ => ?_⟩
    obtain ⟨m, n, T, hT⟩ := tours (f := fanEndsF K f) H' hZ
    have := cost w hw m n T
    rw [hT] at this
    have e3 : ∑ j ∈ Finset.range K, rungsSide (fanEndsC K c) lo (fanEndsF K f j) j = ∑ j ∈ Finset.range K, rungsSide c lo (f j) j := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun x hx => ?_
      have := Finset.mem_range.1 hx
      rw [fanEnds_side c lo _ (by omega)]
      unfold fanEndsF
      rw [show K - 1 - (K - 1 - x) = x by omega]
    rw [e3] at this
    linarith

end Middle

/-! ## Any start, long links -/

section Start

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {f : ℕ → Bool}

/-- **All links of the start are heavy**, any graph: a walk through all nodes uses one of them first, the robot sees them all, and it gains a part of the least one. -/
theorem fanEnds_heavy [Fintype V] (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {g e x : V} (hx : x ∈ B) (hgx : x ≠ g) (hT : ∃ Q, ModesTour G B g e Q) {μ : ℝ} (hμ : 0 ≤ μ) (hs : ∀ z, BranchLink G B g z → μ ≤ lo s(g, z)) :
    ∃ J, ModesOnline J ∧ (∀ w, ModesTour G B g e (J w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z → walkWeight w (J w) + μ / 100 ≤ θ * walkWeight w Z := by
  obtain ⟨J, j1, j2, j3⟩ := fanStates_pick (T := ModesTour G B g e) h1 h2 hlo (fun l hl => looks_way hl) hT hμ fun l hl => by
    obtain ⟨Y, rfl⟩ := fanWays_head (looks_way hl)
    cases Y with
    | nil => exact absurd (List.mem_singleton.1 ((hl.mem x).2 hx)) hgx
    | cons z Y =>
      refine ⟨z, ?_, hs z (List.isChain_cons_cons.1 hl.chain).1⟩
      rw [shortSides_use, ite_eq_left rfl]; omega
  exact ⟨J, j1, j2, fun w hw Z hZ => (j3 w w hw hw Z hZ).2 fun _ _ => rfl⟩

/-- **Closed walks from any node** in the ladders with long links: `f j` names a side with the shorter link in each gap, and the two rungs next to a gap are at most its longer link. -/
theorem fanEnds_long [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hs : ∀ j < K, rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j)
    (hx : ∀ j < K, rungsRung c lo j ≤ rungsSide c lo (!f j) j ∧ rungsRung c lo (j + 1) ≤ rungsSide c lo (!f j) j) (a : Bool) {i : ℕ} (hi : i ≤ K) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c a i) (c a i) (θ - 1 / 10 ^ 393) W := by
  have hn := H.node a hi
  have hL' : FanEndsLong K c lo f := fun i i0 iK _ => ⟨(hx i iK).1, by have := (hx (i - 1) (by omega)).2; rwa [Nat.sub_add_cancel i0] at this⟩
  have hM : ∑ j ∈ Finset.range K, rungsSide c lo (f j) j = ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j := Finset.sum_congr rfl fun j hj => by
    have := hs j (Finset.mem_range.1 hj)
    revert this
    cases f j
    · exact fun this => (min_eq_left this).symm
    · exact fun this => (min_eq_right this).symm
  by_cases hL : ∀ Q, ModesTour G B (c a i) (c a i) Q → 10 ^ 212 * fanHubsRungs c lo K f ≤ walkWeight lo Q
  · have hF : FanHubs 10 G B lo (c a i) (c a i) := ⟨K, c, f, H, fun Q hQ => by
      have a1 := fanLadders_nonneg hlo hQ.chain
      have a2 : 0 ≤ ∑ j ∈ Finset.range K, rungsSide c lo (f j) j := Finset.sum_nonneg fun j hj => (hlo _ _ (H.side (f j) (Finset.mem_range.1 hj))).le
      rw [← hM]; linarith, fun Q hQ => by
      rw [show (10 : ℝ) ^ 211 * 10 = 10 ^ 212 by norm_num]; exact hL Q hQ⟩
    refine fanWays_mono hlo (sub_le_sub_left ?_ θ) (hF.plan (by norm_num) hn hn h1 h2 hlo)
    exact one_div_le_one_div_of_le (by positivity) (by rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  · push Not at hL
    obtain ⟨Q, hQ, hL⟩ := hL
    refine fanWays_mono hlo (sub_le_sub_left ?_ θ) (fanWays_of_gain (C := 10 ^ 392) h2 (by linarith) hlo (one_le_pow₀ (by norm_num)) hQ (γ := fanHubsRungs c lo K f / 10 ^ 180) ?_ ?_)
    · refine one_div_le_one_div_of_le (by positivity) ?_
      rw [show (10 : ℝ) ^ 393 = 10 * 10 ^ 392 from pow_succ' _ _]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    · refine hL.le.trans (le_of_eq ?_)
      rw [show (10 : ℝ) ^ 392 = 10 ^ 212 * 10 ^ 180 from by rw [← pow_add], mul_assoc, mul_div_cancel₀ _ (by positivity)]
    -- the gain
    have S0 : 0 < fanHubsRungs c lo K f := by
      have := (fanLadders_nonneg hlo hQ.chain).trans_lt hL
      exact (mul_pos_iff_of_pos_left (by positivity)).1 this
    have K0 : 0 < K := by
      rcases Nat.eq_zero_or_pos K with rfl | h
      · exact absurd S0 (by simp [fanHubsRungs])
      · exact h
    set S := fanHubsRungs c lo K f with hS
    have small : ∀ x : ℝ, S / 10 ^ 6 ≤ x → S / 10 ^ 180 ≤ x := fun x hx => (div_le_div_of_nonneg_left S0.le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hx
    by_cases hc : ∑ j ∈ Finset.range K, rungsSide c lo (f j) j ≤ S / 10 ^ 4
    · norm_num at hc
      by_cases hub : ∃ j < K, f j = a ∧ (i = j ∨ i = j + 1)
      · obtain ⟨j, hj, rfl, hij⟩ := hub
        obtain ⟨J, j1, j2, j3⟩ := fanEnds_gain H h1 h2 hlo hL' hj hij
        refine ⟨J, j1, j2, fun w hw Z hZ => ?_⟩
        have := j3 w hw Z hZ
        have := small (S / 250) (div_le_div_of_nonneg_left S0.le (by norm_num) (by norm_num))
        linarith
      · push Not at hub
        have hf : ∀ j < K, (i = j ∨ i = j + 1) → f j = !a := fun j hj hij => by
          by_contra e
          have := hub j hj (by revert e; cases f j <;> cases a <;> simp)
          omega
        by_cases hr : rungsRung c lo i ≤ S / 10 ^ 4
        · -- the rung is light: go to the hub
          norm_num at hr
          obtain ⟨j, hj, hij⟩ : ∃ j < K, i = j ∨ i = j + 1 := by
            rcases hi.lt_or_eq with h | h
            · exact ⟨i, h, Or.inl rfl⟩
            · exact ⟨i - 1, by omega, Or.inr (by omega)⟩
          obtain ⟨J, j1, j2, j3⟩ := fanEnds_gain H h1 h2 hlo hL' hj hij
          rw [hf j hj hij] at j2 j3
          have hR := H.rung a hi
          have v1 : LooksWay G B (c a i) (c (!a) i) [c a i, c (!a) i] := ⟨rfl, rfl, List.isChain_cons_cons.2 ⟨hR, List.isChain_singleton _⟩, fun v hv => by
            rcases List.mem_cons.1 hv with rfl | hv
            · exact hR.2.1
            · rw [List.mem_singleton.1 hv]; exact hR.2.2⟩
          have e1 : ∀ w, walkWeight w [c a i, c (!a) i] = rungsRung c w i := fun w => by
            change w s(c a i, c (!a) i) + 0 = _
            rw [add_zero, rungs_rung w a i]
          obtain ⟨J₁, o1, w1, c1, m1⟩ := fanGate_then (modes_online_const _) (fun _ => v1) j1 fun w => looks_way (j2 w)
          obtain ⟨J₂, o2, w2, c2, m2⟩ := fanGate_then o1 w1 (modes_online_const _) fun _ => fanHubs_reverse v1
          refine ⟨J₂, o2, fun w => (w2 w).tour fun v hv => (m2 w _).2 (Or.inl ((m1 w _).2 (Or.inr (((j2 w).mem v).2 hv)))), fun w hw Z hZ => ?_⟩
          obtain ⟨Z', z1, z2⟩ := fanGate_rotate hZ (H.node (!a) hi)
          have b1 := j3 w hw Z' z1
          have b2 : rungsRung c w i ≤ θ * rungsRung c lo i := (hw _ _ (H.rung false hi)).2
          have b3 := mul_le_mul_of_nonneg_right h2 (hlo _ _ (H.rung false hi)).le
          change θ * rungsRung c lo i ≤ 2 * rungsRung c lo i at b3
          have := small (S / 1000) (div_le_div_of_nonneg_left S0.le (by norm_num) (by norm_num))
          rw [c2, c1, looks_reverse, e1]
          rw [z2] at b1
          linarith
        · -- all links of the start are heavy
          have hr := not_le.1 hr
          have r0 : 0 < rungsRung c lo i := hlo _ _ (H.rung false hi)
          obtain ⟨J, j1, j2, j3⟩ := fanEnds_heavy h1 h2 hlo (H.node (!a) hi) (g := c a i) (fun e => by have := (H.inj _ _ _ _ hi hi e).1; revert this; cases a <;> simp) ⟨Q, hQ⟩ r0.le fun z hz => by
            rcases (H.link _ _).1 hz with ⟨b, j, hj, k1, k2⟩ | ⟨b, j, hj, ⟨k1, k2⟩ | ⟨k1, k2⟩⟩
            · obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ hi hj k1
              rw [k2, rungs_rung lo]
            · obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ hi hj.le k1
              have := (hx i hj).1
              rw [hf i hj (Or.inl rfl), Bool.not_not] at this
              rw [k2]; exact this
            · obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ hi hj k1
              have := (hx j hj).2
              rw [hf j hj (Or.inr rfl), Bool.not_not] at this
              rw [k2, Sym2.eq_swap]; exact this
          refine ⟨J, j1, j2, fun w hw Z hZ => ?_⟩
          have b1 := j3 w hw Z hZ
          have := small (rungsRung c lo i / 100) (by
            rw [show S / 10 ^ 6 = S / 10 ^ 4 / 100 by ring]
            exact div_le_div_of_nonneg_right hr.le (by norm_num))
          linarith
    · obtain ⟨W₀, w1, w2, w3⟩ := fanSides_gain H h1 h2 hlo hn hn
      rw [← hM] at w3
      refine ⟨W₀, w1, w2, fun w hw Z hZ => le_trans (add_le_add_right ?_ _) (w3 w hw Z hZ)⟩
      have := not_le.1 hc
      rw [div_lt_iff₀ (by positivity)] at this
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have a1 := mul_le_mul_of_nonneg_right this.le (show (0 : ℝ) ≤ 3 * 10 ^ 175 by positivity)
      refine a1.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by norm_num) (S0.le.trans this.le |> fun h => by
        have := (div_pos S0 (show (0 : ℝ) < 10 ^ 4 by positivity)).trans (not_le.1 hc)
        exact this.le)

end Start

/-! ## The thin gaps are contracted, any start -/

section Collapse

variable {Θ : Finset ℕ} {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ}

/-- **The prices of the contracted ladder.**  Column `i` is the group `i`, its rung is the least rung of the group; the side links are the thick gaps `γ i`, longer by the factor `1 + δ`.  Each link pays `κ` for the walks inside its groups. -/
noncomputable def fanEndsVal (Θ : Finset ℕ) (K : ℕ) (c : Bool → ℕ → V) (γ : ℕ → ℕ) (δ t : ℝ) (κ : ℕ → ℝ) (w : Sym2 V → ℝ) : Option Bool × ℕ → ℝ
  | (none, i) => fanWaysMin Θ K c w i + t * κ i
  | (some b, i) => (1 + δ) * rungsSide c w b (γ i) + t * (κ i + κ (i + 1))

/-- The part for the walks inside the groups. -/
def fanEndsPart (κ : ℕ → ℝ) : Option Bool × ℕ → ℝ
  | (none, i) => κ i
  | (some _, i) => κ i + κ (i + 1)

set_option maxHeartbeats 800000 in
/-- **The thin gaps are contracted**, for closed walks from any node: as `fanWays_collapse`, but the start may lie in any group, and no column is added. -/
theorem fanEnds_collapse [Fintype V] [DecidableEq V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (a : Bool) (f : ℕ → Bool) {x₀ : ℕ} (hx₀ : x₀ ≤ K)
    {η : ℝ} (hη : η = 1 / 10 ^ 393) (hs : ∀ j ∈ Θ, rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j) (hx : ∀ j ∈ Θ, rungsRung c lo j ≤ (1 + η / 4) * rungsSide c lo (!f j) j ∧ rungsRung c lo (j + 1) ≤ (1 + η / 4) * rungsSide c lo (!f j) j) :
    ∃ J, ModesOnline J ∧ (∀ w, ModesTour G B (c a x₀) (c a x₀) (J w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c a x₀) (c a x₀) Z →
      walkWeight w (J w) ≤ (θ - η / 2) * walkWeight w Z + 1000 * ∑ j ∈ Finset.range K \ Θ, rungsBoth c lo j := by
  classical
  have η0 : 0 < η := by rw [hη]; positivity
  have η1 : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have t0 : 0 < θ := by linarith
  set M := fanWaysNo Θ K with hMd
  set g₀ := fanWaysNo Θ x₀ with hg₀
  set gs := fanWaysIn Θ K c lo with hgs
  have gs0 : ∀ i, 0 ≤ gs i := fanWays_in_nonneg H hlo
  have no_le : ∀ x ≤ K, fanWaysNo Θ x ≤ M := fun x hx => fanWays_no_mono hx
  have gM : g₀ ≤ M := no_le x₀ hx₀
  -- the thick gaps by number, a column of each group
  have eγ : ∀ i, ∃ j, i < M → j ∈ Θ ∧ j < K ∧ fanWaysNo Θ j = i := fun i => by
    by_cases h : i < M
    · obtain ⟨j, j1, j2, j3⟩ := fanWays_no_gap K h; exact ⟨j, fun _ => ⟨j1, j2, j3⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose γ hγ using eγ
  have er : ∀ i, ∃ x, (i = g₀ → x = x₀) ∧ (i ≤ M → x ≤ K ∧ fanWaysNo Θ x = i) := fun i => by
    by_cases h0 : i = g₀
    · exact ⟨x₀, fun _ => rfl, fun _ => ⟨hx₀, h0.symm⟩⟩
    · rcases Nat.lt_or_ge i M with h | h
      · exact ⟨γ i, fun h' => absurd h' h0, fun _ => ⟨(hγ i h).2.1.le, (hγ i h).2.2⟩⟩
      · exact ⟨K, fun h' => absurd h' h0, fun h' => ⟨le_rfl, by omega⟩⟩
  choose ρ ρ0 hρ using er
  have ρz : ρ g₀ = x₀ := ρ0 g₀ rfl
  have γ1 : ∀ i < M, fanWaysNo Θ (γ i + 1) = i + 1 := fun i hi => by rw [fanWays_no_succ, ite_eq_left (hγ i hi).1, (hγ i hi).2.2]
  -- the contracted ladder
  set c' := rungsNode M with hc'
  have H' : RungsLadder (rungsGraph M) Finset.univ M c' := rungsGraph_ladder M
  obtain ⟨col, hcol⟩ : ∃ col : Fin (2 * (M + 1)) → Bool × ℕ, ∀ b, ∀ i ≤ M, col (c' b i) = (b, i) := by
    have ex : ∀ x, ∃ p : Bool × ℕ, p.2 ≤ M ∧ c' p.1 p.2 = x := fun x => by
      obtain ⟨b, i, hi, h⟩ := (H'.mem x).1 (Finset.mem_univ x); exact ⟨(b, i), hi, h⟩
    choose col k1 k2 using ex
    refine ⟨col, fun b i hi => ?_⟩
    obtain ⟨e1, e2⟩ := H'.inj _ _ _ _ (k1 _) hi (k2 (c' b i))
    exact Prod.ext e1 e2
  let π : Fin (2 * (M + 1)) → V := fun x => c (col x).1 (ρ (col x).2)
  let N : Fin (2 * (M + 1)) → V → Prop := fun x y => ∃ z ≤ K, fanWaysNo Θ z = (col x).2 ∧ y = c (col x).1 z
  have π1 : ∀ b, ∀ i ≤ M, π (c' b i) = c b (ρ i) := fun b i hi => by change c (col _).1 (ρ (col _).2) = _; rw [hcol b _ hi]
  have π0 : π (c' a g₀) = c a x₀ := by rw [π1 a g₀ gM, ρz]
  have N1 : ∀ b, ∀ i ≤ M, ∀ y, N (c' b i) y ↔ ∃ z ≤ K, fanWaysNo Θ z = i ∧ y = c b z := fun b i hi y => by
    change (∃ z ≤ K, fanWaysNo Θ z = (col _).2 ∧ y = c (col _).1 z) ↔ _; rw [hcol b _ hi]
  -- its prices
  set κ : ℕ → ℝ := fun i => 10 * gs i with hκ
  have κ0 : ∀ i, 0 ≤ κ i := fun i => mul_nonneg (by norm_num) (gs0 i)
  let val : ℝ → (ℕ → ℝ) → (Sym2 V → ℝ) → Option Bool × ℕ → ℝ := fanEndsVal Θ K c γ (η / 4)
  let T : (Sym2 V → ℝ) → Sym2 (Fin (2 * (M + 1))) → ℝ := fun w => fanWaysTab M c' (val θ κ w)
  set lo' := fanWaysTab M c' (val 1 κ lo) with hlo'
  have mlo : ∀ i ≤ M, 0 < fanWaysMin Θ K c lo i := fun i hi => by
    obtain ⟨y, y1, -, y3⟩ := fanWays_min_exists (c := c) lo (hρ i hi).1 (hρ i hi).2
    rw [y3]; exact hlo _ _ (H.rung false y1)
  have mw : ∀ w, ChordsOk G B lo θ w → ∀ i ≤ M, fanWaysMin Θ K c lo i ≤ fanWaysMin Θ K c w i ∧ fanWaysMin Θ K c w i ≤ θ * fanWaysMin Θ K c lo i := fun w hw i hi => by
    obtain ⟨y, y1, y2, y3⟩ := fanWays_min_exists (c := c) lo (hρ i hi).1 (hρ i hi).2
    obtain ⟨z, z1, z2, z3⟩ := fanWays_min_exists (c := c) w (hρ i hi).1 (hρ i hi).2
    constructor
    · rw [z3]; exact (fanWays_min_le lo z1 z2).trans (hw _ _ (H.rung false z1)).1
    · rw [y3]; exact (fanWays_min_le w y1 y2).trans (hw _ _ (H.rung false y1)).2
  have sidew : ∀ w, ChordsOk G B lo θ w → ∀ b, ∀ i < M, 0 < rungsSide c lo b (γ i) ∧ rungsSide c lo b (γ i) ≤ rungsSide c w b (γ i) ∧ rungsSide c w b (γ i) ≤ θ * rungsSide c lo b (γ i) := fun w hw b i hi =>
    ⟨hlo _ _ (H.side b (hγ i hi).2.1), (hw _ _ (H.side b (hγ i hi).2.1)).1, (hw _ _ (H.side b (hγ i hi).2.1)).2⟩
  have okl : ChordsOk G B lo θ lo := fun x y h => ⟨le_rfl, le_mul_of_one_le_left (hlo x y h).le (by linarith)⟩
  have vpos : ∀ w, ChordsOk G B lo θ w → ∀ (κ : ℕ → ℝ), (∀ i, 0 ≤ κ i) → ∀ t : ℝ, 0 < t → ∀ x ∈ oppositeLinks M, 0 < val t κ w x := fun w hw κ κ0 t ht x hx => by
    obtain ⟨o, i⟩ := x
    obtain ⟨x1, x2⟩ := opposite_links.1 hx
    have k1 := fun i => mul_nonneg ht.le (κ0 i)
    rcases o with - | b
    · change 0 < fanWaysMin Θ K c w i + t * κ i
      linarith [k1 i, mlo i x1, (mw w hw i x1).1]
    · change 0 < (1 + η / 4) * rungsSide c w b (γ i) + t * (κ i + κ (i + 1))
      obtain ⟨q1, q2, -⟩ := sidew w hw b i (x2.resolve_left (by simp))
      have := mul_pos (show 0 < 1 + η / 4 by linarith) (q1.trans_le q2)
      rw [mul_add]; linarith [k1 i, k1 (i + 1)]
  have lo'0 : ∀ x y, BranchLink (rungsGraph M) Finset.univ x y → 0 < lo' s(x, y) := fun x y h => by
    obtain ⟨q, q1, q2⟩ := fanWays_tab_link H' h
    rw [hlo', q2]; exact vpos lo okl κ κ0 1 one_pos q q1
  have Tok : ∀ w, ChordsOk G B lo θ w → ChordsOk (rungsGraph M) Finset.univ lo' θ (T w) := fun w hw x y h => by
    obtain ⟨⟨o, i⟩, q1, q2⟩ := fanWays_tab_link H' h
    obtain ⟨x1, x2⟩ := opposite_links.1 q1
    change lo' _ ≤ fanWaysTab _ _ _ _ ∧ fanWaysTab _ _ _ _ ≤ θ * lo' _
    rw [hlo', q2, q2]
    have k1 := fun i => mul_le_mul_of_nonneg_right (show 1 ≤ θ by linarith) (κ0 i)
    rcases o with - | b
    · change fanWaysMin Θ K c lo i + 1 * κ i ≤ fanWaysMin Θ K c w i + θ * κ i ∧ fanWaysMin Θ K c w i + θ * κ i ≤ θ * (fanWaysMin Θ K c lo i + 1 * κ i)
      obtain ⟨r1, r2⟩ := mw w hw i x1
      constructor <;> linarith [k1 i]
    · change (1 + η / 4) * rungsSide c lo b (γ i) + 1 * (κ i + κ (i + 1)) ≤ (1 + η / 4) * rungsSide c w b (γ i) + θ * (κ i + κ (i + 1)) ∧ (1 + η / 4) * rungsSide c w b (γ i) + θ * (κ i + κ (i + 1)) ≤ θ * ((1 + η / 4) * rungsSide c lo b (γ i) + 1 * (κ i + κ (i + 1)))
      obtain ⟨-, r1, r2⟩ := sidew w hw b i (x2.resolve_left (by simp))
      have r3 := mul_le_mul_of_nonneg_left r1 (show 0 ≤ 1 + η / 4 by linarith)
      have r4 := mul_le_mul_of_nonneg_left r2 (show 0 ≤ 1 + η / 4 by linarith)
      constructor <;> linarith [k1 i, k1 (i + 1)]
  -- the plan of the contracted ladder
  have vside : ∀ b, ∀ j < M, rungsSide c' lo' b j = val 1 κ lo (some b, j) := fun b j hj => fanWays_tab_side H' _ b hj
  have vrung : ∀ j ≤ M, rungsRung c' lo' j = val 1 κ lo (none, j) := fun j hj => fanWays_tab_rung H' _ false hj
  have left : ∀ i < M, fanWaysMin Θ K c lo i ≤ (1 + η / 4) * rungsSide c lo (!f (γ i)) (γ i) := fun i hi =>
    (fanWays_min_le lo (hγ i hi).2.1.le (hγ i hi).2.2).trans (hx _ (hγ i hi).1).1
  have right : ∀ i < M, fanWaysMin Θ K c lo (i + 1) ≤ (1 + η / 4) * rungsSide c lo (!f (γ i)) (γ i) := fun i hi =>
    (fanWays_min_le lo (hγ i hi).2.1 (γ1 i hi)).trans (hx _ (hγ i hi).1).2
  obtain ⟨W, hW⟩ := fanEnds_long H' h1 h2 lo'0 (f := fun i => f (γ i)) (fun j hj => by
      rw [vside _ j hj, vside _ j hj]
      change (1 + η / 4) * rungsSide c lo (f (γ j)) (γ j) + 1 * (κ j + κ (j + 1)) ≤ (1 + η / 4) * rungsSide c lo (!f (γ j)) (γ j) + 1 * (κ j + κ (j + 1))
      exact add_le_add_left (mul_le_mul_of_nonneg_left (hs _ (hγ j hj).1) (by linarith)) _) (fun j hj => by
      rw [vrung _ hj.le, vrung _ hj, vside _ _ hj]
      change fanWaysMin Θ K c lo j + 1 * κ j ≤ (1 + η / 4) * rungsSide c lo (!f (γ j)) (γ j) + 1 * (κ j + κ (j + 1)) ∧ fanWaysMin Θ K c lo (j + 1) + 1 * κ (j + 1) ≤ (1 + η / 4) * rungsSide c lo (!f (γ j)) (γ j) + 1 * (κ j + κ (j + 1))
      exact ⟨by linarith [left j hj, κ0 (j + 1)], by linarith [right j hj, κ0 j]⟩) a gM
  rw [← hη] at hW
  -- it is followed in the true ladder
  obtain ⟨S, S1, S2, S3⟩ := fanWays_sweep (θ := θ) H hlo a hx₀ hx₀ hg₀.symm hg₀.symm
  have links_rung : ∀ (w w' : Sym2 V → ℝ) (b : Bool) (i : ℕ), (∀ (E : Sym2 V) y, (∃ z ≤ K, fanWaysNo Θ z = i ∧ y = c b z) → y ∈ E → w E = w' E) → ∀ z ≤ K, fanWaysNo Θ z = i → rungsRung c w z = rungsRung c w' z := fun w w' b i h z hz zi =>
    h s(c false z, c true z) (c b z) ⟨z, hz, zi, rfl⟩ (by cases b <;> simp)
  have hT : ∀ w w' x E, x ∈ E → (∀ E' y, N x y → y ∈ E' → w E' = w' E') → T w E = T w' E := by
    intro w w' x E hxE h
    -- the prices at a node are seen
    refine fanWays_tab_congr fun q hq hE => ?_
    obtain ⟨o, i⟩ := q
    obtain ⟨x1, x2⟩ := opposite_links.1 hq
    rcases o with - | b
    · change fanWaysMin Θ K c w i + θ * κ i = fanWaysMin Θ K c w' i + θ * κ i
      obtain ⟨b, rfl⟩ : ∃ b, x = c' b i := by
        rw [← hE] at hxE
        rcases Sym2.mem_iff.1 hxE with h | h
        exacts [⟨_, h⟩, ⟨_, h⟩]
      rw [fanWays_min_congr (links_rung w w' b i fun E y hy hE => h E y ((N1 b i x1 y).2 hy) hE)]
    · have x3 : i < M := x2.resolve_left (by simp)
      have hxE : x = c' b i ∨ x = c' b (i + 1) := by
        rw [← hE] at hxE
        exact Sym2.mem_iff.1 hxE
      change (1 + η / 4) * rungsSide c w b (γ i) + _ = (1 + η / 4) * rungsSide c w' b (γ i) + _
      obtain ⟨g1, g2, g3⟩ := hγ i x3
      have : rungsSide c w b (γ i) = rungsSide c w' b (γ i) := by
        rcases hxE with rfl | rfl
        · exact h _ (c b (γ i)) ((N1 b i x1 _).2 ⟨γ i, g2.le, g3, rfl⟩) (Sym2.mem_mk_left _ _)
        · exact h _ (c b (γ i + 1)) ((N1 b (i + 1) x3 _).2 ⟨γ i + 1, g2, γ1 i x3, rfl⟩) (Sym2.mem_mk_right _ _)
      rw [this]
  have hA : ∀ (ν : Sym2 V → ℝ) u v, BranchLink (rungsGraph M) Finset.univ u v → ∃ l, LooksWay G B (π u) (π v) (π u :: l) ∧ (∀ y, N v y → y ∈ π u :: l) ∧
      ∀ w, ChordsOk G B lo θ w → (∀ E y, N u y → y ∈ E → w E = ν E) → walkWeight w (π u :: l) ≤ T w s(u, v) := by
    intro ν u v huv
    -- each link has a way
    have kg : ∀ i, 0 ≤ θ * gs i := fun i => mul_nonneg t0.le (gs0 i)
    rcases (H'.link _ _).1 huv with ⟨b, i, hi, rfl, rfl⟩ | ⟨b, i, hi, h⟩
    · -- a rung
      obtain ⟨r1, r2⟩ := hρ i hi
      obtain ⟨L, l1, l2, l3⟩ := fanWays_cross (θ := θ) H hlo ν b r1 r1 r2 r2
      obtain ⟨Y, rfl⟩ := fanWays_head l1
      refine ⟨Y, by rw [π1 _ i hi, π1 _ i hi]; exact l1, fun y hy => ?_, fun w hw hS => ?_⟩
      · obtain ⟨z, z1, z2, rfl⟩ := (N1 _ i hi y).1 hy
        rw [π1 _ i hi]; exact l3 z z1 z2
      · change _ ≤ fanWaysTab _ _ _ _
        rw [fanWays_tab_rung H' _ b hi, π1 _ i hi]
        change _ ≤ fanWaysMin Θ K c w i + θ * (10 * gs i)
        linarith [l2 w hw (links_rung w ν b i fun E y hy hE => hS E y ((N1 b i hi y).2 hy) hE), kg i]
    · -- a thick gap
      obtain ⟨g1, g2, g3⟩ := hγ i hi
      obtain ⟨r1, r2⟩ := hρ i hi.le
      obtain ⟨q1, q2⟩ := hρ (i + 1) hi
      obtain ⟨⟨L, l1, l2, l3⟩, L', l1', l2', l3'⟩ := fanWays_over (θ := θ) H hlo b g1 g2 r1 q1 (r2.trans g3.symm) (by rw [q2, g3])
      rw [g3] at l2 l3 l2' l3'
      have grow : ∀ w, ChordsOk G B lo θ w → rungsSide c w b (γ i) + 3 * (θ * gs i) + 3 * (θ * gs (i + 1)) ≤ (1 + η / 4) * rungsSide c w b (γ i) + θ * (10 * gs i + 10 * gs (i + 1)) := fun w hw => by
        obtain ⟨p1, p2, -⟩ := sidew w hw b i hi
        have := mul_pos η0 (p1.trans_le p2)
        linarith [kg i, kg (i + 1)]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨Y, rfl⟩ := fanWays_head l1
        refine ⟨Y, by rw [π1 _ i hi.le, π1 _ (i + 1) hi]; exact l1, fun y hy => ?_, fun w hw _ => ?_⟩
        · obtain ⟨z, z1, z2, rfl⟩ := (N1 _ (i + 1) hi y).1 hy
          rw [π1 _ i hi.le]; exact l3 z z1 z2
        · change _ ≤ fanWaysTab _ _ _ _
          rw [fanWays_tab_side H' _ b hi, π1 _ i hi.le]; exact (l2 w hw).trans (grow w hw)
      · obtain ⟨Y, rfl⟩ := fanWays_head l1'
        refine ⟨Y, by rw [π1 _ i hi.le, π1 _ (i + 1) hi]; exact l1', fun y hy => ?_, fun w hw _ => ?_⟩
        · obtain ⟨z, z1, z2, rfl⟩ := (N1 _ i hi.le y).1 hy
          rw [π1 _ (i + 1) hi]; exact l3' z z1 z2
        · change _ ≤ fanWaysTab _ _ _ _
          rw [Sym2.eq_swap, fanWays_tab_side H' _ b hi, π1 _ (i + 1) hi]; exact (l2' w hw).trans (grow w hw)
  obtain ⟨J, j1, j2, j3, j4⟩ := fanWays_follow (π := π) (N := N) (Ok := ChordsOk G B lo θ) (T := T) hW.online hW.tour (q := c a x₀) (S := S) (by rw [π0]; exact S1) (fun y hy => by
      obtain ⟨z, z1, z2, rfl⟩ := (N1 a g₀ gM y).1 hy; exact S3 z z1 z2) hT hA
  refine ⟨J, j1, fun w => ?_, fun w hw Z hZ => ?_⟩
  · have := j2 w
    rw [π0] at this
    refine this.tour fun v hv => ?_
    obtain ⟨b, z, hz, rfl⟩ := (H.mem v).1 hv
    exact j3 w (c' b (fanWaysNo Θ z)) (Finset.mem_univ _) _ ((N1 b _ (no_le z hz) _).2 ⟨z, hz, rfl, rfl⟩)
  -- the price: a true walk in the contracted ladder
  have hw0 : ∀ x y, BranchLink G B x y → 0 < w s(x, y) := fun x y h => (hlo x y h).trans_le (hw x y h).1
  set ψ := fanWaysTab M c' (val θ (fun _ => 0) w) with hψ
  have ψ0 : ∀ x y, BranchLink (rungsGraph M) Finset.univ x y → 0 < ψ s(x, y) := fun x y h => by
    obtain ⟨q, q1, q2⟩ := fanWays_tab_link H' h
    rw [hψ, q2]; exact vpos w hw _ (fun _ => le_rfl) θ t0 q q1
  obtain ⟨cr, hcr⟩ : ∃ cr : V → Bool × ℕ, ∀ b, ∀ i ≤ K, cr (c b i) = (b, i) := by
    have ex : ∀ x, ∃ p : Bool × ℕ, x ∈ B → p.2 ≤ K ∧ c p.1 p.2 = x := fun x => by
      by_cases h : x ∈ B
      · obtain ⟨b, i, hi, h⟩ := (H.mem x).1 h; exact ⟨(b, i), fun _ => ⟨hi, h⟩⟩
      · exact ⟨(a, 0), fun h' => absurd h' h⟩
    choose cr k using ex
    refine ⟨cr, fun b i hi => ?_⟩
    obtain ⟨k1, k2⟩ := k _ (H.node b hi)
    obtain ⟨e1, e2⟩ := H.inj _ _ _ _ k1 hi k2
    exact Prod.ext e1 e2
  let p : V → Fin (2 * (M + 1)) := fun v => c' (cr v).1 (fanWaysNo Θ (cr v).2)
  have hp : ∀ b, ∀ i ≤ K, p (c b i) = c' b (fanWaysNo Θ i) := fun b i hi => by change c' _ _ = _; rw [hcr b i hi]
  obtain ⟨Z₀, rfl⟩ := fanWays_head (looks_way hZ)
  have mapped : ∀ b, ∀ j < K, (p (c b j) = p (c b (j + 1)) ∧ 0 ≤ (1 + η / 4) * rungsSide c w b j + 0 * rungsSide c w b j) ∨ (BranchLink (rungsGraph M) Finset.univ (p (c b j)) (p (c b (j + 1))) ∧ ψ s(p (c b j), p (c b (j + 1))) ≤ (1 + η / 4) * rungsSide c w b j + 0 * rungsSide c w b j) := fun b j hj => by
    have q0 : 0 < rungsSide c w b j := hw0 _ _ (H.side b hj)
    have n1 := fanWays_no_succ (Θ := Θ) j
    rw [hp b j hj.le, hp b (j + 1) hj]
    by_cases hjΘ : j ∈ Θ
    · right
      rw [ite_eq_left hjΘ] at n1
      have n2 := no_le (j + 1) hj
      rw [n1]
      refine ⟨H'.side b (by omega), ?_⟩
      rw [hψ, fanWays_tab_side H' _ b (by omega)]
      change (1 + η / 4) * rungsSide c w b (γ (fanWaysNo Θ j)) + θ * (0 + 0) ≤ _
      rw [show γ (fanWaysNo Θ j) = j from fanWays_no_inj (hγ _ (by omega)).1 hjΘ (hγ _ (by omega)).2.2]
      linarith
    · left
      rw [ite_eq_right hjΘ] at n1
      rw [n1]
      have := mul_pos η0 q0
      exact ⟨rfl, by linarith⟩
  obtain ⟨Z₁, z1, z2, z3⟩ := fanWays_map (p := p) (w := fun E => (1 + η / 4) * w E + 0 * w E) (w' := ψ) (G' := rungsGraph M) (B' := Finset.univ) (fun _ _ => Finset.mem_univ _) (fun u v huv => by
      rcases (H.link _ _).1 huv with ⟨b, i, hi, rfl, rfl⟩ | ⟨b, i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · right
        have hi' := no_le i hi
        rw [hp b i hi, hp (!b) i hi]
        refine ⟨H'.rung b hi', ?_⟩
        rw [hψ, fanWays_tab_rung H' _ b hi', rungs_rung w b i]
        change fanWaysMin Θ K c w (fanWaysNo Θ i) + θ * 0 ≤ _
        have q0 : 0 < rungsRung c w i := hw0 _ _ (H.rung false hi)
        have := mul_pos η0 q0
        linarith [fanWays_min_le (Θ := Θ) (c := c) w hi rfl]
      · exact mapped b i hi
      · rcases mapped b i hi with ⟨m1, m2⟩ | ⟨m1, m2⟩
        · exact Or.inl ⟨m1.symm, by rw [Sym2.eq_swap]; exact m2⟩
        · exact Or.inr ⟨looks_symm m1, by rw [Sym2.eq_swap (a := p _), Sym2.eq_swap (a := c b (i + 1))]; exact m2⟩) Z₀ (c a x₀) (looks_way hZ)
  rw [hp a x₀ hx₀] at z1 z2 z3
  rw [fanLadders_lin] at z2
  have full : ModesTour (rungsGraph M) Finset.univ (c' a g₀) (c' a g₀) (c' a g₀ :: Z₁) := z1.tour fun v _ => by
    obtain ⟨b, i, hi, rfl⟩ := (H'.mem v).1 (Finset.mem_univ v)
    obtain ⟨r1, r2⟩ := hρ i hi
    have h := z3 (c b (ρ i)) ((hZ.mem _).2 (H.node b r1))
    rwa [hp b _ r1, r2] at h
  obtain ⟨P, hP, hmin⟩ := chords_shortest ⟨_, full⟩ ψ0
  have c1 := hmin _ full
  -- the part for the walks inside the groups
  have e5 : T w = fun E => 1 * ψ E + θ * fanWaysTab M c' (fanEndsPart κ) E := funext fun E => by
    change fanWaysTab _ _ _ E = _
    rw [hψ]
    unfold fanWaysTab
    split_ifs with h
    · obtain ⟨o, i⟩ := h.choose
      rcases o with - | b
      · change _ + θ * κ i = 1 * (_ + θ * 0) + θ * κ i; ring
      · change _ + θ * (κ i + κ (i + 1)) = 1 * (_ + θ * (0 + 0)) + θ * (κ i + κ (i + 1)); ring
    · ring
  set Γ := ∑ j ∈ Finset.range K \ Θ, rungsBoth c lo j with hΓ
  have sumg : ∑ i ∈ Finset.range (M + 1), gs i = Γ := by
    rw [hΓ, hgs]
    unfold fanWaysIn
    exact Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_range.2 (Nat.lt_succ_of_le (no_le j (Finset.mem_range.1 (Finset.mem_sdiff.1 hj).1).le))) _
  have sumκ : ∑ i ∈ Finset.range (M + 1), κ i = 10 * Γ := by rw [hκ, ← Finset.mul_sum, sumg]
  have gΓ : gs g₀ ≤ Γ := by rw [← sumg]; exact Finset.single_le_sum (fun i _ => gs0 i) (Finset.mem_range.2 (Nat.lt_succ_of_le gM))
  have part : walkWeight (fanWaysTab M c' (fanEndsPart κ)) P ≤ 160 * Γ := by
    have two := fanLadders_two H' ψ0 hP hmin
    have two' : ∀ x ∈ oppositeLinks M, (longRungsUse c' P x : ℝ) ≤ 2 := fun x hx => by exact_mod_cast two x hx
    have pp : ∀ x, 0 ≤ fanEndsPart κ x := fun x => by
      obtain ⟨o, i⟩ := x
      rcases o with - | b
      · exact κ0 i
      · exact add_nonneg (κ0 i) (κ0 (i + 1))
    rw [longRungs_weight H' _ hP]
    have b1 : ∑ i ∈ Finset.range (M + 1), (longRungsUse c' P (none, i) : ℝ) * rungsRung c' (fanWaysTab M c' (fanEndsPart κ)) i ≤ ∑ i ∈ Finset.range (M + 1), 2 * κ i := Finset.sum_le_sum fun i hi => by
      have hi := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [show rungsRung c' (fanWaysTab M c' (fanEndsPart κ)) i = fanEndsPart κ (none, i) from fanWays_tab_rung H' _ false hi]
      exact mul_le_mul_of_nonneg_right (two' _ (opposite_links.2 ⟨hi, Or.inl rfl⟩)) (pp _)
    have b2 : ∑ i ∈ Finset.range M, ((longRungsUse c' P (some false, i) : ℝ) * rungsSide c' (fanWaysTab M c' (fanEndsPart κ)) false i + (longRungsUse c' P (some true, i) : ℝ) * rungsSide c' (fanWaysTab M c' (fanEndsPart κ)) true i) ≤
        ∑ i ∈ Finset.range M, 4 * (κ i + κ (i + 1)) := Finset.sum_le_sum fun i hi => by
      have hi := Finset.mem_range.1 hi
      have q : ∀ b, (longRungsUse c' P (some b, i) : ℝ) * rungsSide c' (fanWaysTab M c' (fanEndsPart κ)) b i ≤ 2 * (κ i + κ (i + 1)) := fun b => by
        rw [show rungsSide c' (fanWaysTab M c' (fanEndsPart κ)) b i = fanEndsPart κ (some b, i) from fanWays_tab_side H' _ b hi]
        exact mul_le_mul_of_nonneg_right (two' _ (opposite_links.2 ⟨hi.le, Or.inr hi⟩)) (pp _)
      linarith [q false, q true]
    rw [← Finset.mul_sum, sumκ] at b1
    have b3 : ∑ i ∈ Finset.range M, 4 * (κ i + κ (i + 1)) = 4 * (∑ i ∈ Finset.range M, κ i + ∑ i ∈ Finset.range M, κ (i + 1)) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [b3] at b2
    have d1 := Finset.sum_range_succ κ M
    have d2 := Finset.sum_range_succ' κ M
    have Γ0 : 0 ≤ Γ := (gs0 g₀).trans gΓ
    linarith [κ0 0, κ0 M]
  have a1 := j4 w hw
  have a2 := hW.cost (T w) (Tok w hw) P hP
  have a3 : walkWeight (T w) P = 1 * walkWeight ψ P + θ * walkWeight (fanWaysTab M c' (fanEndsPart κ)) P := by rw [e5, fanLadders_lin]
  have Γ0 : 0 ≤ Γ := (gs0 g₀).trans gΓ
  have X0 := fanLadders_nonneg hw0 hZ.chain
  set X := walkWeight w (c a x₀ :: Z₀) with hX
  have a4 := mul_le_mul_of_nonneg_left part t0.le
  have a5 : walkWeight (T w) P ≤ (1 + η / 4) * X + 160 * (θ * Γ) := by linarith
  have a6 := mul_le_mul_of_nonneg_left a5 (show 0 ≤ θ - η by linarith)
  have b2 := mul_le_mul_of_nonneg_right h2 Γ0
  have b3 : (θ - η) * (160 * (θ * Γ)) ≤ 2 * (160 * (2 * Γ)) := by
    have c1 : 0 ≤ 160 * (θ * Γ) := by
      have := mul_nonneg t0.le Γ0
      linarith
    refine (mul_le_mul_of_nonneg_right (show θ - η ≤ 2 by linarith) c1).trans ?_
    linarith
  have b4 : (θ - η) * ((1 + η / 4) * X) ≤ (θ - η / 2) * X := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ X0
    have := mul_le_mul_of_nonneg_right h2 η0.le
    have := mul_nonneg η0.le η0.le
    linarith
  have b5 := S2 w hw
  have b6 := mul_le_mul_of_nonneg_left gΓ t0.le
  have b7 : (θ - η) * ((1 + η / 4) * X + 160 * (θ * Γ)) = (θ - η) * ((1 + η / 4) * X) + (θ - η) * (160 * (θ * Γ)) := by ring
  linarith

end Collapse

/-! ## Closed walks in all ladders -/

section All

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ}

/-- **Closed walks, no rung longer than a detour**: either the short links or the long links of the thin gaps are not light, or the thin gaps are contracted. -/
theorem fanEnds_closed_metric [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hM : FanWaysMetric K c lo) (a : Bool) {i : ℕ} (hi : i ≤ K) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c a i) (c a i) (θ - 1 / 10 ^ 1000) W := by
  classical
  have hn := H.node a hi
  have h00 := H.node a (Nat.zero_le K)
  have side : ∀ b, ∀ j < K, 0 < rungsSide c lo b j := fun b j hj => hlo _ _ (H.side b hj)
  have rung : ∀ j ≤ K, 0 < rungsRung c lo j := fun j hj => hlo _ _ (H.rung false hj)
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Bool, ∀ j, rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j ∧ rungsSide c lo (f j) j = fanTwoGatesMin c lo j := by
    have : ∀ j, ∃ b, rungsSide c lo b j ≤ rungsSide c lo (!b) j ∧ rungsSide c lo b j = fanTwoGatesMin c lo j := fun j => by
      rcases le_total (rungsSide c lo false j) (rungsSide c lo true j) with h | h
      · exact ⟨false, h, (min_eq_left h).symm⟩
      · exact ⟨true, h, (min_eq_right h).symm⟩
    choose f hf using this
    exact ⟨f, hf⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / 10 ^ 393 := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have η1 : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  set M := ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j with hMd
  have min0 : ∀ j < K, 0 < fanTwoGatesMin c lo j := fun j hj => lt_min (side _ j hj) (side _ j hj)
  have M0 : 0 ≤ M := Finset.sum_nonneg fun j hj => (min0 j (Finset.mem_range.1 hj)).le
  -- the thin gaps
  set A := (Finset.range K).filter fun j => (1 + η / 4) * rungsSide c lo (!f j) j ≤ rungsRung c lo j + rungsRung c lo (j + 1) with hA
  have hAK : A ⊆ Finset.range K := Finset.filter_subset _ _
  set L := ∑ j ∈ A, rungsSide c lo (!f j) j with hL
  have L0 : 0 ≤ L := Finset.sum_nonneg fun j hj => (side _ j (Finset.mem_range.1 (hAK hj))).le
  obtain ⟨P, hP, hmin, gain⟩ := fanWays_thin H h1 h2 hlo hM a (l := fun j => !f j) hAK (δ := η / 4) (by linarith) (by linarith) fun j hj => by
    have := side (!(!f j)) j (Finset.mem_range.1 (hAK hj))
    linarith [(Finset.mem_filter.1 hj).2]
  set X := walkWeight lo P with hX
  have X0 : 0 ≤ X := fanLadders_nonneg hlo hP.chain
  obtain ⟨Q, hQ, hQw⟩ := fanGate_rotate hP hn
  have big : ∀ {C : ℝ}, 1 ≤ C → C ≤ 10 ^ 980 → θ - 1 / (2 * C) ≤ θ - 1 / 10 ^ 1000 := fun {C} c1 c2 => sub_le_sub_left (one_div_le_one_div_of_le (by linarith) (by
    refine (mul_le_mul_of_nonneg_left c2 (by norm_num)).trans ?_
    rw [show (10 : ℝ) ^ 1000 = 10 ^ 20 * 10 ^ 980 from by rw [← pow_add]]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity))) θ
  by_cases c1 : X / 10 ^ 794 < M
  · -- the short links are not light
    refine fanWays_mono hlo (big (one_le_pow₀ (by norm_num)) le_rfl) (fanWays_of_gain (C := 10 ^ 980) h2 (by linarith) hlo (one_le_pow₀ (by norm_num)) hQ (γ := M / (3 * 10 ^ 175)) ?_ (fanSides_gain H h1 h2 hlo hn hn))
    rw [div_lt_iff₀ (by positivity)] at c1
    have e : (10 : ℝ) ^ 980 * (M / (3 * 10 ^ 175)) = M * 10 ^ 794 * (10 ^ 11 / 3) := by
      rw [show (10 : ℝ) ^ 980 = 10 ^ 794 * 10 ^ 11 * 10 ^ 175 from by rw [← pow_add, ← pow_add]]
      field_simp
    rw [e, hQw, ← hX]
    have h3 : 0 ≤ M * 10 ^ 794 := mul_nonneg M0 (by positivity)
    generalize M * 10 ^ 794 = u at c1 h3
    linarith
  have c1 := not_lt.1 c1
  by_cases c2 : X / 10 ^ 398 < L
  · -- the thin gaps are not light
    refine fanWays_mono hlo (big (C := 10 ^ 793) (one_le_pow₀ (by norm_num)) (pow_le_pow_right₀ (by norm_num) (by norm_num))) (fanWays_of_gain (C := 10 ^ 793) h2 (by linarith) hlo (one_le_pow₀ (by norm_num)) hQ (γ := η / 4 * L) ?_ ⟨fun _ => Q, modes_online_const Q, fun _ => hQ, fun w hw Z hZ => ?_⟩)
    · rw [div_lt_iff₀ (by positivity)] at c2
      have e : (10 : ℝ) ^ 793 * (η / 4 * L) = L * 10 ^ 398 * 25 := by
        rw [hη, show (10 : ℝ) ^ 793 = 10 ^ 393 * 10 ^ 398 * 100 from by rw [← pow_add, show (793 : ℕ) = 393 + 398 + 2 from rfl, pow_add _ _ 2]; norm_num]
        field_simp; ring
      rw [e, hQw, ← hX]
      have h3 : 0 ≤ L * 10 ^ 398 := mul_nonneg L0 (by positivity)
      generalize L * 10 ^ 398 = u at c2 h3
      linarith
    · obtain ⟨Z', z1, z2⟩ := fanGate_rotate hZ h00
      have := gain w hw Z' z1
      rwa [z2, ← hQw] at this
  · -- both are light
    have c2 := not_lt.1 c2
    obtain ⟨J, o1, o2, o3⟩ := fanEnds_collapse (Θ := Finset.range K \ A) H h1 h2 hlo a f hi hη (fun j _ => (hf j).1) fun j hj => by
      obtain ⟨m1, m2⟩ := Finset.mem_sdiff.1 hj
      have hjK := Finset.mem_range.1 m1
      have : ¬ (1 + η / 4) * rungsSide c lo (!f j) j ≤ rungsRung c lo j + rungsRung c lo (j + 1) := fun h => m2 (Finset.mem_filter.2 ⟨m1, h⟩)
      constructor <;> linarith [rung j hjK.le, rung (j + 1) hjK]
    refine fanWays_mono (β := θ - η / 4) hlo (sub_le_sub_left ?_ θ) ⟨J, o1, o2, fun w hw Z hZ => ?_⟩
    · rw [hη, div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [show (10 : ℝ) ^ 1000 = 10 ^ 393 * 10 ^ 607 from by rw [← pow_add]]
      exact mul_le_mul_of_nonneg_left ((show (4 : ℝ) ≤ 10 ^ 1 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) (by positivity)
    have a1 := o3 w hw Z hZ
    have a2 : ∑ j ∈ Finset.range K \ (Finset.range K \ A), rungsBoth c lo j ≤ M + L := by
      rw [Finset.sdiff_sdiff_eq_self hAK, Finset.sum_congr rfl fun j _ => show rungsBoth c lo j = fanTwoGatesMin c lo j + rungsSide c lo (!f j) j by
        rw [← (hf j).2]; unfold rungsBoth; cases f j; exacts [rfl, add_comm _ _], Finset.sum_add_distrib]
      exact add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg hAK fun j hj _ => (min0 j (Finset.mem_range.1 hj)).le) _
    obtain ⟨Z', z1, z2⟩ := fanGate_rotate hZ h00
    have a3 := hmin Z' z1
    rw [z2] at a3
    have a4 := walkWeight_le_mul (c := 1) (f := lo) (g := w) (fun a b (h : BranchLink G B a b) => by rw [one_mul]; exact (hw a b h).1) Z hZ.chain
    have a5 : X ≤ walkWeight w Z := by linarith
    have a6 := mul_le_mul_of_nonneg_left a5 η0.le
    have y1 : X / 10 ^ 398 = η * X / 10 ^ 5 := by
      rw [hη, show (10 : ℝ) ^ 398 = 10 ^ 393 * 10 ^ 5 from by rw [← pow_add]]; field_simp
    have y2 : X / 10 ^ 794 ≤ X / 10 ^ 398 := div_le_div_of_nonneg_left X0 (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have c1 := c1.trans y2
    rw [y1] at c1 c2
    clear y1 y2 hη
    have y3 := mul_nonneg η0.le X0
    linarith

/-- **Closed walks in all ladders**: for `5/3 ≤ θ ≤ 2` there is an online plan of ratio `θ - 10⁻¹⁰⁰⁰` from any node back to it.  Nothing is asked of the ladder or of the start. -/
theorem fanEnds_closed [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (a : Bool) {i : ℕ} (hi : i ≤ K) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c a i) (c a i) (θ - 1 / 10 ^ 1000) W := by
  obtain ⟨d, hd⟩ := fanWays_closure hlo
  obtain ⟨d0, -, d2⟩ := fanWays_closed hlo hd
  have : (1 : ℝ) / 10 ^ 1000 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  exact fanWays_metric hlo hd (by linarith) (sub_nonneg.2 (this.trans (by linarith))) (H.node a hi) (fanEnds_closed_metric H h1 h2 d0 (fanWays_metric_rungs H d2) a hi)

/-- **Ends near to each other**, any graph: a plan for closed walks and a way to the other end that is light against every tour. -/
theorem fanEnds_near {g e : V} {κ : ℝ} (h2 : θ ≤ 2) (hκ : 0 < κ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (h : ∃ W, ModesPlan G (ChordsOk G B lo θ) B g g (θ - κ) W) {l : List V} (hl : LooksWay G B g e l)
    (hD : ∀ Q, ModesTour G B g e Q → walkWeight lo l ≤ κ / 20 * walkWeight lo Q) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - κ / 2) W := by
  obtain ⟨W, hW⟩ := h
  obtain ⟨J, o, w1, c1, m1⟩ := fanGate_then hW.online (fun w => looks_way (hW.tour w)) (modes_online_const l) fun _ => hl
  refine ⟨J, o, fun w => (w1 w).tour fun v hv => (m1 w v).2 (Or.inl (((hW.tour w).mem v).2 hv)), fun w hw Z hZ => ?_⟩
  have r := fanHubs_reverse hl
  have a1 := hW.cost w hw _ (((looks_way hZ).glue r).tour fun v hv => (looks_glue_mem hZ.last r.head v).2 (Or.inl ((hZ.mem v).2 hv)))
  rw [looks_glue_weight w hZ.last r.head, looks_reverse] at a1
  have a2 := walkWeight_le_mul (c := 2) (fun x y h => ((hw x y h).2).trans (mul_le_mul_of_nonneg_right h2 (hlo x y h).le)) l hl.chain
  have a3 := walkWeight_le_mul (c := 1) (f := lo) (g := w) (fun a b (h : BranchLink G B a b) => by rw [one_mul]; exact (hw a b h).1) Z hZ.chain
  have a4 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ κ / 20 by linarith)
  have a5 := hD Z hZ
  have a6 := fanLadders_nonneg (fun a b h => (hlo a b h).trans_le (hw a b h).1) hl.chain
  have a7 := mul_le_mul_of_nonneg_right (show θ - κ ≤ 2 by linarith) a6
  have a8 := mul_nonneg hκ.le (fanLadders_nonneg (fun a b h => (hlo a b h).trans_le (hw a b h).1) hZ.chain)
  rw [c1]
  linarith

/-- **The plan for all ladders whose ends are joined by short links**: both ends lie on one side `a`, and in the gaps between them the link on this side is the shorter one.  Nothing is asked of the other gaps. -/
theorem fanEnds_plan [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (a : Bool) {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K)
    (h0 : ∀ j, (i ≤ j ∧ j < k) ∨ (k ≤ j ∧ j < i) → rungsSide c lo a j ≤ rungsSide c lo (!a) j) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c a i) (c a k) (θ - 1 / 10 ^ 1200) W := by
  set M := ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j with hMd
  have min0 : ∀ j < K, 0 < fanTwoGatesMin c lo j := fun j hj => lt_min (hlo _ _ (H.side _ hj)) (hlo _ _ (H.side _ hj))
  have M0 : 0 ≤ M := Finset.sum_nonneg fun j hj => (min0 j (Finset.mem_range.1 hj)).le
  -- the way between the ends
  have leg : ∀ {x y}, x ≤ y → y ≤ K → (∀ j, x ≤ j → j < y → rungsSide c lo a j ≤ rungsSide c lo (!a) j) → ∃ l, LooksWay G B (c a x) (c a y) l ∧ LooksWay G B (c a y) (c a x) l.reverse ∧ walkWeight lo l ≤ M := fun {x y} hxy hy h => by
    obtain ⟨l, l1, l2, l3, -⟩ := fanLadders_leg H a hxy hy
    refine ⟨l, l1, l2, ?_⟩
    rw [l3, hMd]
    refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.2 (by have := Finset.mem_Ico.1 hj; omega)) fun j hj _ => (min0 j (Finset.mem_range.1 hj)).le)
    have := h j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2
    exact le_min (by cases a <;> first | exact le_rfl | exact this) (by cases a <;> first | exact le_rfl | exact this)
  obtain ⟨l, l1, l2⟩ : ∃ l, LooksWay G B (c a i) (c a k) l ∧ walkWeight lo l ≤ M := by
    rcases le_total i k with h | h
    · obtain ⟨l, l1, -, l3⟩ := leg h hk fun j j1 j2 => h0 j (Or.inl ⟨j1, j2⟩)
      exact ⟨l, l1, l3⟩
    · obtain ⟨l, -, l2, l3⟩ := leg h hi fun j j1 j2 => h0 j (Or.inr ⟨j1, j2⟩)
      exact ⟨_, l2, by rwa [looks_reverse]⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 / 10 ^ 1000 := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  by_cases hc : ∀ Q, ModesTour G B (c a i) (c a k) Q → M ≤ κ / 20 * walkWeight lo Q
  · have := fanEnds_closed H h1 h2 hlo a hi
    rw [← hκ] at this
    refine fanWays_mono hlo (sub_le_sub_left ?_ θ) (fanEnds_near h2 κ0 hlo this l1 fun Q hQ => l2.trans (hc Q hQ))
    rw [hκ, div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [show (10 : ℝ) ^ 1200 = 10 ^ 1000 * 10 ^ 200 from by rw [← pow_add]]
    exact mul_le_mul_of_nonneg_left ((show (2 : ℝ) ≤ 10 ^ 1 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) (by positivity)
  · push Not at hc
    obtain ⟨Q, hQ, hc⟩ := hc
    refine fanWays_mono hlo (sub_le_sub_left ?_ θ) (fanWays_of_gain (C := 10 ^ 1180) h2 (by linarith) hlo (one_le_pow₀ (by norm_num)) hQ (γ := M / (3 * 10 ^ 175)) ?_ (fanSides_gain H h1 h2 hlo (H.node a hi) (H.node a hk)))
    · refine one_div_le_one_div_of_le (by positivity) ?_
      rw [show (10 : ℝ) ^ 1200 = 10 ^ 20 * 10 ^ 1180 from by rw [← pow_add]]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    · have e : (10 : ℝ) ^ 1180 * (M / (3 * 10 ^ 175)) = M * 10 ^ 1000 * (10 ^ 5 / 3) := by
        rw [show (10 : ℝ) ^ 1180 = 10 ^ 1000 * 10 ^ 5 * 10 ^ 175 from by rw [← pow_add, ← pow_add]]
        field_simp
      have e2 : walkWeight lo Q = κ * walkWeight lo Q * 10 ^ 1000 := by rw [hκ]; field_simp
      have h3 := mul_le_mul_of_nonneg_right (show κ * walkWeight lo Q ≤ 20 * M by linarith) (show (0 : ℝ) ≤ 10 ^ 1000 by positivity)
      rw [e, e2]
      refine h3.trans ?_
      have h4 : 0 ≤ M * 10 ^ 1000 := mul_nonneg M0 (by positivity)
      rw [mul_assoc]
      generalize M * 10 ^ 1000 = u at h4
      linarith

end All

section Ratio

variable {I : Instance} {K : ℕ}

/-- **All ladders whose ends `s` and `t` are joined by short links**: the ratio is at most `min(ϑ, 2) - 10⁻¹²⁰⁰`.  `s` and `t` lie on the side `a`, and in the gaps between them the link on this side is the shorter one, by any factor.
Nothing is asked of the other gaps, the rungs, the long links, the number of changes or the place of `s` and `t`.  `fanWays_ratio` and `fanWays_ratio_back` are special cases, up to the constant. -/
theorem fanEnds_ratio {c : Bool → ℕ → Fin I.known.n} (H : RungsLadder I.known.G Finset.univ K c) (a : Bool) {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K) (h0 : ∀ j, (i ≤ j ∧ j < k) ∨ (k ≤ j ∧ j < i) → rungsSide c I.known.lo a j ≤ rungsSide c I.known.lo (!a) j)
    (hg : I.known.s = c a i) (he : I.known.t = c a k) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 10 ^ 1200)) I ≤ min I.known.vartheta 2 - 1 / 10 ^ 1200 := by
  have h3 : (1 : ℝ) / 10 ^ 1200 < 1 := by
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ (by norm_num) (by decide)
  refine fanManyGates_rule h2 h3 ?_
  rw [hg, he]
  exact fanEnds_plan H h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) a hi hk h0

/-- **All ladders whose ends are near to each other**, on any sides: some way from `s` to `t` has a lower price of at most `10⁻¹⁰⁰⁰ / 20` of that of each walk from `s` to `t` through all nodes. -/
theorem fanEnds_ratio_near {c : Bool → ℕ → Fin I.known.n} (H : RungsLadder I.known.G Finset.univ K c) {l : List (Fin I.known.n)} (hl : LooksWay I.known.G Finset.univ I.known.s I.known.t l)
    (hD : ∀ Q, ModesTour I.known.G Finset.univ I.known.s I.known.t Q → walkWeight I.known.lo l ≤ 1 / 10 ^ 1000 / 20 * walkWeight I.known.lo Q) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / 10 ^ 1000 / 2)) I ≤ min I.known.vartheta 2 - 1 / 10 ^ 1000 / 2 := by
  have h3 : (1 : ℝ) / 10 ^ 1000 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hlo : ∀ a b, BranchLink I.known.G Finset.univ a b → 0 < I.known.lo s(a, b) := fun a b hab => I.known.lo_pos _ hab.1
  obtain ⟨a, i, hi, hs⟩ := (H.mem I.known.s).1 (Finset.mem_univ _)
  refine fanManyGates_rule h2 ((half_lt_self (by positivity)).trans_le h3) (fanEnds_near h2 (by positivity) hlo ?_ hl hD)
  rw [← hs]
  exact fanEnds_closed H h1 h2 hlo a hi

/-- **The instances**: `n` gaps, any rungs `r > 0` and any side links `α`, `β > 0`; two different nodes `s`, `t` on the side `a` such that in the gaps between them the link on this side is the shorter one. -/
theorem fanEnds_example {n : ℕ} {r α β : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) {θ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (a : Bool) {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) (hne : i ≠ k)
    (h0 : ∀ j, (i ≤ j ∧ j < k) ∨ (k ≤ j ∧ j < i) → if a = true then β j ≤ α j else α j ≤ β j) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = α j) ∧ I.s = c a i ∧ I.t = c a k ∧
      ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 10 ^ 1200)) J ≤ min θ 2 - 1 / 10 ^ 1200 := by
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) hr hα hβ (by linarith : 1 ≤ θ) (a := a) (b := a) hi hk fun h => hne (congrArg Prod.snd h)
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have := fanEnds_ratio (I := ⟨_, w, h'⟩) H a hi hk (fun j hj => by
    change rungsSide c I'.lo a j ≤ rungsSide c I'.lo (!a) j
    have hjn : j < n := by omega
    have h3 := h0 j hj
    cases a
    · rw [Bool.not_false, e2 j hjn, e3 j hjn]; simpa using h3
    · rw [Bool.not_true, e2 j hjn, e3 j hjn]; simpa using h3) g1 g2 (h1.trans hv.ge) (hv.le.trans h2)
  rwa [hv] at this

end Ratio

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanEnds
