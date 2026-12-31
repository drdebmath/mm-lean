module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanStates
@[expose] public section

/-!
# Online exploration, variant `estimates`: all ladders with both ends on the short side before the first change, an absolute constant for any rungs, any long links and any number of changes

Hub task #7695 (continues `EstimatesFanStates`, #7690), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  The task asks for three things.  **Item (1) is reached in full**: the condition of #7690 on the long links next to a change is dropped.  **Of item (2) only the first part is reached**: the same ladders read from right to left.  **Item (3), all ladders, is not reached**: other places of `s` and `t` are open.

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  A *change* is a column where the shorter side link moves to the other side.  `5/3 ≤ ϑ ≤ 2`.

1. **The ratio** (`fanWays_ratio`) is at most `min(ϑ, 2) - 10⁻¹⁰⁰⁰` if `s` and `t` lie on one side `a`, and in each gap before `s` or before `t` the link on the side `a` is not longer than the other one.  **Nothing else is asked**: any rungs, any side links in the other gaps, any number of changes.  `fanWays_example` gives the instances.
2. **Read from right to left** (`fanWays_ratio_back`): the same with the gaps behind `s` and behind `t`.
3. **One fixed walk is enough at thin gaps** (`fanWays_thin`): if no rung is longer than a detour, and in each gap of a set `A` the two rungs next to the gap and one side link are together at least `1 + δ` times the other side link, then a best closed walk for the lower ends gains `δ` times all these other links together.
4. **Two tools for any graph**: each link may be replaced by a shortest way between its ends (`fanWays_metric`), and a plan of one graph may be followed in another one along ways that depend on what the robot sees (`fanWays_follow`).

## Proof

*The idea in the notes of #7690 fails.*  It takes a shortest way from end to end as the sides `f`.  Let two hubs be joined by two long links of length `1` and one very long rung, and by nothing else.  A shortest way takes a long link and no rung, so `fanStates_gain` gives nothing for this cut and loses ten times the link.  The best tours use one of the two links twice; two such tours need not share a link, so a fixed walk does not gain either.

*Shortest ways* (`fanWays_closure`, `fanWays_metric`).  The lower end of a link becomes the price `d` of a shortest way between its ends, and its weight the smaller one of the true weight and `ϑ d`.  A plan for the new weights is followed in the true ones: the robot sees the weight of the link and takes the link or the shortest way.  Nothing is lost.  Now no rung is longer than a detour (`fanWays_metric_rungs`), and the short side stays the short side (`fanWays_metric_short`).

*Thin gaps* (`fanWays_flip`, `fanWays_save`, `fanWays_mend`).  A gap is thin if its long link is smaller than the two rungs next to it together, by a fixed part.  Let a closed walk leave out this link.  Take the nearest rungs that it uses on both sides of the gap, and flip the cycle between them: each passage there is taken once less, and the missing link once.  This is again a closed walk through all nodes (`fanWays_flow`: the passages out of a set of nodes are even in number).
It is cheaper by the two rungs next to the gap less the long link.  It leaves out no other side link that was used before, so the savings at many gaps add up.  So a best closed walk uses the long links of all thin gaps, and each other closed walk uses them or is dearer by a fixed part of them.

*The thin gaps are light* (`fanWays_collapse`).  Then both sides of the thin gaps are contracted.  In the ladder that is left each rung next to a gap is at most `1 + δ` times the long link of this gap.  If the side links are made longer by this factor, this is the class of `fanStates_gain_long` (#7690).  The rung of a group of columns is its least rung; the robot sees the rungs of a group when it walks along one side of it.
One more column in front, both of whose nodes stand for the side `a` of the first group, lets the walk begin on the side `a` also if the short side of the first thick gap is the other one.  The walks inside the groups are part of the prices of the links; a best tour uses each link at most twice, so they add up to a multiple of the contracted links.

*The ratio* (`fanWays_plan_metric`).  If the short links are not light against a best closed walk, `fanSides_gain` (#7679) is enough.  Otherwise, if the long links of the thin gaps are not light, the fixed walk gains.  If both are light, the contracted ladder is used.

No program was run for this file.

## Status

"Ladder data" means: `RungsLadder`, lower ends `> 0` on the links.  "Closed walk" means the passages `FanStatesTour` of a closed walk through all nodes that starts in column `0`.  "Metric" means `FanWaysMetric`: the rungs of two columns differ at most by the side links between them.  "Shortest ways" means: `d` is on each link the price of a shortest way between its ends.

| source | Lean | status |
|---|---|---|
| (none) the passages out of a set of nodes | `fanWays_flow` | PROVED (hypotheses: closed walk; no used side link leaves the set, and at most one used rung up to the column does) |
| (none) a closed walk is connected | `fanWays_all` | PROVED (hypotheses: closed walk; no used link leaves the set, which has a node) |
| (none) the flip at a gap | `fanWays_flip` | PROVED (hypotheses: closed walk that leaves out one side link) |
| (none) prices of a cycle and of a link | `fanWays_cycle`, `fanWays_twice` | PROVED (hypotheses: `x < y ≤ K`; `j < K`) |
| (none) what flips save | `fanWays_save`, `fanWays_mend` | PROVED (hypotheses: metric, closed walk; for the first it leaves out the link; for the second a set of gaps) |
| (none) a walk from the numbers | `fanWays_walk` | PROVED (hypotheses: ladder data, closed walk) |
| (none) used side links are paid | `fanWays_part` | PROVED (hypotheses: `RungsLadder`, weights `≥ 0`, a set of gaps) |
| (none) thin gaps, one fixed walk | `fanWays_thin` | PROVED (hypotheses: ladder data, metric, `5/3 ≤ θ ≤ 2`, `0 < δ ≤ 1/2`, in each gap of `A` one side link times `1 + δ` is at most the two rungs next to it and the other side link together; walks from a node of column `0` back to it) |
| (none) a walk followed in another graph | `fanWays_go`, `fanWays_part_ways` | PROVED (hypotheses: each link has a way with the right ends that sees what is to be seen; for the first a price bound for each link; for the second the ways are the same where nothing different is seen) |
| (none) a plan followed in another graph | `fanWays_follow` | PROVED (hypotheses: an online plan of tours; the prices at a node depend only on what is seen there; each link has a way, chosen from what is seen, of at most its price) |
| (none) a walk mapped to another graph | `fanWays_map` | PROVED (hypotheses: a link is lost and has weight `≥ 0`, or becomes a link that is not dearer) |
| (none) shortest ways, any graph | `fanWays_closure`, `fanWays_closed` | PROVED (hypotheses: lower ends `> 0`; for the second shortest ways) |
| (none) links replaced by shortest ways | `fanWays_metric` | PROVED (hypotheses: lower ends `> 0`, shortest ways, `θ ≥ 1`, ratio `≥ 0`, a plan for the prices `d`, the start in the block) |
| (none) a larger ratio; from a gain to a ratio | `fanWays_mono`, `fanWays_of_gain` | PROVED (hypotheses: lower ends `> 0`; for the second `1 ≤ θ ≤ 2`, a gain, a tour of price at most `C ≥ 1` times the gain) |
| (none) `fanStates_ratio` as a plan | `fanWays_long` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, link on the side `f j` at most the other one, the rung at each change at most the two long links next to it; walks from column `0` on the side `f 0` back) |
| (none) numbers of the groups | `fanWays_no_zero`, `fanWays_no_succ`, `fanWays_no_mono`, `fanWays_no_inj`, `fanWays_no_gap`, `fanWays_cols` | PROVED (hypotheses: for `inj` two gaps of `Θ`; for `gap` a number below that of the column) |
| (none) the least rung of a group, the links in it | `fanWays_min_le`, `fanWays_min_exists`, `fanWays_min_congr`, `fanWays_in_nonneg` | PROVED (hypotheses: a column of the group; equal rungs in the group; ladder data) |
| (none) ways in a group and between groups | `fanWays_leg`, `fanWays_head`, `fanWays_sweep`, `fanWays_cross`, `fanWays_over` | PROVED (hypotheses: ladder data, columns of the group or of the two groups, for the last a gap of `Θ`; for `fanWays_head` a way; prices for weights between the lower ends and `θ` times these) |
| (none) functions on the links by number | `fanWays_tab`, `fanWays_tab_rung`, `fanWays_tab_side`, `fanWays_tab_congr`, `fanWays_tab_link` | PROVED (hypotheses: `RungsLadder` and a link; for `congr` equal values at this link) |
| (none) the thin gaps are contracted | `fanWays_collapse` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, in each gap of `Θ` the link on the side `f j` is at most the other one, and the two rungs next to the gap are at most `1 + 1/(4 · 10³⁹³)` times this other one; a number `l > 0`; walks from a node of column `0` back to it; the loss is `1000` times `l` and the side links of the other gaps) |
| (none) rungs and short sides under shortest ways | `fanWays_metric_rungs`, `fanWays_metric_short` | PROVED (hypotheses: `RungsLadder`, prices at most those of each way; for the second ladder data, shortest ways, the link on the side `a` at most the other one) |
| (none) the plan | `fanWays_plan_metric`, `fanWays_plan` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, both ends on the side `a`, in the gaps before them the link on this side is at most the other one; for the first also metric) |
| (none) **the ratio, item (1)** | `fanWays_ratio` | PROVED (hypotheses: `RungsLadder` on all nodes, `5/3 ≤ ϑ ≤ 2`, `s` and `t` on the side `a`, in the gaps before them the link on this side is at most the other one) |
| (none) the ratio, read from right to left (first part of item (2)) | `fanWays_ratio_back` | PROVED (hypotheses: as before with the gaps behind `s` and `t`) |
| (none) the instances | `fanWays_example` | PROVED (hypotheses: all rungs and side links `> 0`, `5/3 ≤ θ ≤ 2`, two different nodes on the side `a`, in the gaps before them the link on this side is at most the other one) |
| (none) `s` and `t` anywhere (item (2)), all ladders (item (3)) | none | NOT STATED: open, see below |
| (none) a family of ladders that forces `min(ϑ, 2)` | none | NOT STATED: there is none in the classes above for `5/3 ≤ ϑ ≤ 2` |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

What is left for ladders and `5/3 ≤ ϑ ≤ 2` are **other ends**.  Neither `s` and `t` lie on one side whose link is the shorter one in all gaps before them, nor the same with the gaps behind them, and no earlier file applies (`EstimatesFanChange`: at most one change; `EstimatesFanHubs`: the rungs at the changes light against every tour, or at most `10` times the short links; `EstimatesFanForce`: two classes with special ends).  These are:

* `s` and `t` on different sides of the ladder;
* `s` or `t` on the long side, also in the first run, if the gaps before it do not all have their shorter link on this side;
* changes before `s` or `t` and changes behind `s` or `t`: both ends near to each other in the middle of the ladder, or with changes between them.  If changes lie between `s` and `t`, one way leads over these cuts; a closed walk is then no longer near to a tour, and neither the flip at a thin gap nor the independent jumps of #7690 apply as they are.

This includes ladders with exactly two heavy changes and such ends.

Also not covered: `ϑ > 2` and `ϑ < 5/3`; graphs that are not ladders (only `fanWays_follow`, `fanWays_map`, `fanWays_metric` and the facts on shortest ways hold in any graph); randomised algorithms; lower bounds.  The constants are not optimised.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanWays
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

/-! ## Thin gaps -/

section Thin

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {f : ℕ → Bool} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ}

/-- **The passages out of a set of nodes are even in number**: if no used side link leads out of `U`, and at most one rung does, the passages from `U` over a cut and those of this rung are together even. -/
theorem fanWays_flow (T : FanStatesTour K f m n) {U : Bool → ℕ → Prop} [∀ a j, Decidable (U a j)] {z : ℕ} (hs : ∀ a j, m a j ≠ 0 → (U a j ↔ U a (j + 1))) :
    ∀ k, (∀ i ≤ k, i ≠ z → n i ≠ 0 → (U false i ↔ U true i)) → Even ((if U false k then m false k else 0) + (if U true k then m true k else 0) + if z ≤ k ∧ ¬ (U false z ↔ U true z) then n z else 0) := by
  intro k
  induction k with
  | zero =>
    intro hr
    have e1 := T.even (false, 0)
    have e2 := T.even (true, 0)
    have r := hr 0 le_rfl
    simp only [fanStatesDeg, ite_true, Nat.even_iff] at e1 e2 ⊢
    by_cases hz : z = 0
    · subst hz
      by_cases a1 : U false 0 <;> by_cases a2 : U true 0 <;> simp [a1, a2] <;> try omega
    · have : ¬ z ≤ 0 := by omega
      by_cases h0 : n 0 = 0
      · by_cases a1 : U false 0 <;> by_cases a2 : U true 0 <;> simp [a1, a2, this] <;> omega
      · have r := r (Ne.symm hz) h0
        by_cases a2 : U true 0 <;> (simp [r, a2, this]; try omega)
  | succ k ih =>
    intro hr
    have ih := ih fun i hi => hr i (by omega)
    have e1 := T.even (false, k + 1)
    have e2 := T.even (true, k + 1)
    have r := hr (k + 1) le_rfl
    simp only [fanStatesDeg, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Nat.even_iff] at e1 e2 ih ⊢
    have s : ∀ a, (if U a k then m a k else 0) = if U a (k + 1) then m a k else 0 := fun a => by
      by_cases h : m a k = 0
      · simp [h]
      · simp [hs a k h]
    rw [s, s] at ih
    by_cases hz : z = k + 1
    · subst hz
      have : ¬ k + 1 ≤ k := by omega
      simp only [this, false_and, ite_false, le_refl, true_and] at ih ⊢
      by_cases a1 : U false (k + 1) <;> by_cases a2 : U true (k + 1) <;> simp [a1, a2] at ih ⊢ <;> omega
    · have hzk : (z ≤ k + 1 ∧ ¬ (U false z ↔ U true z)) ↔ (z ≤ k ∧ ¬ (U false z ↔ U true z)) := and_congr_left fun _ => by omega
      simp only [hzk]
      generalize (if z ≤ k ∧ ¬ (U false z ↔ U true z) then n z else 0) = t at ih ⊢
      by_cases h0 : n (k + 1) = 0
      · by_cases a1 : U false (k + 1) <;> by_cases a2 : U true (k + 1) <;> simp [a1, a2] at ih ⊢ <;> omega
      · have r := r (Ne.symm hz) h0
        by_cases a2 : U true (k + 1) <;> simp [r, a2] at ih ⊢ <;> omega

/-- A closed walk is connected: a set that no used link leaves has all nodes or none. -/
theorem fanWays_all (T : FanStatesTour K f m n) {U : Bool → ℕ → Prop} (hU : FanStatesClosed m n U) {a b : Bool} {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K) (h : U a i) : U b k := by
  by_cases h0 : U (f 0) 0
  · exact T.join U hU h0 b k hk
  · exact absurd h (T.join (fun a j => ¬ U a j) ⟨fun a j hj => not_congr (hU.1 a j hj), fun i hi => not_congr (hU.2 i hi)⟩ h0 a i hi)

/-- **The cycle through a gap.**  A closed walk that leaves out the link of gap `j` on the side `a` can be flipped along the cycle between the nearest rungs that it uses on both sides of the gap; what comes out is a closed walk that uses this link, and no link of the sides is lost. -/
theorem fanWays_flip (T : FanStatesTour K f m n) {a : Bool} {j : ℕ} (hj : j < K) (h0 : m a j = 0) : ∃ x y m' n', x ≤ j ∧ j < y ∧ y ≤ K ∧ FanStatesTour K f m' n' ∧ (∀ b i, m' b i ≠ 0 ↔ m b i ≠ 0 ∨ (b = a ∧ i = j)) ∧
    (∀ b i, m' b i + (if x ≤ i ∧ i < y then 1 else 0) = m b i + if b = a ∧ i = j then 2 else 0) ∧ ∀ i, n' i + (if i = x ∨ i = y then 1 else 0) = n i := by
  classical
  -- the nearest used rungs
  obtain ⟨x, x1, x2, x3⟩ : ∃ x ≤ j, n x ≠ 0 ∧ ∀ i, x < i → i ≤ j → n i = 0 := by
    have h : ∃ x ≤ j, n x ≠ 0 := by
      by_contra hc
      push Not at hc
      have := fanWays_all T (U := fun b i => b = a ∧ i ≤ j) ⟨fun b i hi => by
        constructor
        · rintro ⟨rfl, h⟩
          exact ⟨rfl, by rcases Nat.lt_or_ge i j with h' | h'; exacts [h', absurd (by rwa [show i = j by omega]) hi]⟩
        · rintro ⟨rfl, h⟩; exact ⟨rfl, by omega⟩, fun i hi => by
        have : ¬ i ≤ j := fun h => hi (hc i h)
        simp [this]⟩ (a := a) (b := !a) (i := 0) (k := 0) (by omega) (by omega) ⟨rfl, by omega⟩
      revert this; cases a <;> simp
    obtain ⟨x, x1, x2⟩ := h
    refine ⟨Nat.findGreatest (fun i => n i ≠ 0) j, Nat.findGreatest_le j, Nat.findGreatest_spec (P := fun i => n i ≠ 0) x1 x2, fun i i1 i2 => ?_⟩
    exact not_not.1 (Nat.findGreatest_is_greatest i1 i2)
  obtain ⟨y, y0, y1, y2, y3⟩ : ∃ y, y ≤ K ∧ j < y ∧ n y ≠ 0 ∧ ∀ i, j < i → i < y → n i = 0 := by
    have h : ∃ y, j < y ∧ n y ≠ 0 := by
      by_contra hc
      push Not at hc
      have := fanWays_all T (U := fun b i => b = a ∧ j < i) ⟨fun b i hi => by
        constructor
        · rintro ⟨rfl, h⟩; exact ⟨rfl, by omega⟩
        · rintro ⟨rfl, h⟩
          exact ⟨rfl, by rcases Nat.lt_or_ge j i with h' | h'; exacts [h', absurd (by rwa [show i = j by omega]) hi]⟩, fun i hi => by
        have : ¬ j < i := fun h => hi (hc i h)
        simp [this]⟩ (a := a) (b := !a) (i := K) (k := K) le_rfl le_rfl ⟨rfl, hj⟩
      revert this; cases a <;> simp
    refine ⟨Nat.find h, T.inside.2 _ (Nat.find_spec h).2, (Nat.find_spec h).1, (Nat.find_spec h).2, fun i i1 i2 => ?_⟩
    have := Nat.find_min h i2
    push Not at this
    exact this i1
  have mid0 : ∀ i, x < i → i < y → n i = 0 := fun i i1 i2 => by
    rcases Nat.lt_or_ge j i with h | h
    · exact y3 i h i2
    · exact x3 i i1 h
  -- the side links between them are used an even number of times
  have sum : Even (m a j + m (!a) j) := by
    have := fanWays_flow T (U := fun _ _ => True) (z := 0) (fun _ _ _ => Iff.rfl) j fun _ _ _ _ => Iff.rfl
    simp only [ite_true, iff_self, not_true_eq_false, and_false, ite_false, add_zero] at this
    cases a
    · exact this
    · rw [add_comm]; exact this
  have ev : ∀ b i, x ≤ i → i < y → Even (m b i) := fun b i i1 i2 => by
    have key : ∀ h, x ≤ h → h < y → (Even (m b x) ↔ Even (m b h)) := fun h h1 h2 =>
      fanStates_chain (q := y) (n := n) (L := m b) (fun i i1 i2 => by
        have := T.even (b, i)
        rwa [fanStatesDeg, ite_eq_right (show ¬ (b, i).2 = 0 by change ¬ i = 0; omega)] at this) h h1 h2 fun i i1 i2 => mid0 i i1 (by omega)
    have hb : Even (m b j) := by
      by_cases hb : b = a
      · rw [hb, h0]; exact Even.zero
      · obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
        rwa [h0, zero_add] at sum
    exact (key i i1 i2).1 ((key j x1 y1).2 hb)
  -- and they are used
  have used : ∀ b i, x ≤ i → i < y → ¬ (b = a ∧ i = j) → m b i ≠ 0 := fun b i i1 i2 hne hz => by
    rcases Nat.lt_or_ge j i with h | h
    · by_cases hb : b = a
      · subst hb
        have := fanWays_all T (U := fun b' k => b' = b ∧ j < k ∧ k ≤ i) ⟨fun b' k hk => by
          constructor
          · rintro ⟨rfl, h1, h2⟩
            exact ⟨rfl, by omega, by rcases Nat.lt_or_ge k i with h' | h'; exacts [h', absurd (by rwa [show k = i by omega]) hk]⟩
          · rintro ⟨rfl, h1, h2⟩
            exact ⟨rfl, by rcases Nat.lt_or_ge j k with h' | h'; exacts [h', absurd (by rwa [show k = j by omega]) hk], by omega⟩, fun k hk => by
          have : ¬ (j < k ∧ k ≤ i) := fun h => hk (mid0 k (by omega) (by omega))
          simp [this]⟩ (a := b) (b := b) (i := i) (k := 0) (by omega) (by omega) ⟨rfl, h, le_rfl⟩
        omega
      · have := fanWays_all T (U := fun b' k => i < k ∨ (b' = a ∧ j < k)) ⟨fun b' k hk => by
          constructor
          · rintro (h1 | ⟨rfl, h1⟩)
            · exact Or.inl (by omega)
            · exact Or.inr ⟨rfl, by omega⟩
          · rintro (h1 | ⟨rfl, h1⟩)
            · rcases Nat.lt_or_ge i k with h' | h'
              · exact Or.inl h'
              · obtain rfl : k = i := by omega
                by_cases hb' : b' = b
                · exact absurd (by rw [hb']; exact hz) hk
                · exact Or.inr ⟨by cases a <;> cases b <;> cases b' <;> simp_all, h⟩
            · exact Or.inr ⟨rfl, by rcases Nat.lt_or_ge j k with h' | h'; exacts [h', absurd (by rwa [show k = j by omega]) hk]⟩, fun k hk => by
          by_cases h1 : i < k
          · simp [h1]
          · have : ¬ j < k := fun h => hk (mid0 k (by omega) (by omega))
            simp [this, h1]⟩ (a := a) (b := a) (i := K) (k := 0) le_rfl (by omega) (Or.inl (by omega))
        omega
    · by_cases hb : b = a
      · subst hb
        have hij : i < j := by rcases Nat.lt_or_ge i j with h' | h'; exacts [h', absurd ⟨rfl, by omega⟩ hne]
        have := fanWays_all T (U := fun b' k => b' = b ∧ i < k ∧ k ≤ j) ⟨fun b' k hk => by
          constructor
          · rintro ⟨rfl, h1, h2⟩
            exact ⟨rfl, by omega, by rcases Nat.lt_or_ge k j with h' | h'; exacts [h', absurd (by rwa [show k = j by omega]) hk]⟩
          · rintro ⟨rfl, h1, h2⟩
            exact ⟨rfl, by rcases Nat.lt_or_ge i k with h' | h'; exacts [h', absurd (by rwa [show k = i by omega]) hk], by omega⟩, fun k hk => by
          have : ¬ (i < k ∧ k ≤ j) := fun h => hk (mid0 k (by omega) (by omega))
          simp [this]⟩ (a := b) (b := b) (i := j) (k := 0) (by omega) (by omega) ⟨rfl, hij, le_rfl⟩
        omega
      · have := fanWays_all T (U := fun b' k => k ≤ i ∨ (b' = a ∧ k ≤ j)) ⟨fun b' k hk => by
          constructor
          · rintro (h1 | ⟨rfl, h1⟩)
            · rcases Nat.lt_or_ge k i with h' | h'
              · exact Or.inl h'
              · obtain rfl : k = i := by omega
                by_cases hb' : b' = b
                · exact absurd (by rw [hb']; exact hz) hk
                · obtain rfl : b' = a := by cases a <;> cases b <;> cases b' <;> simp_all
                  refine Or.inr ⟨rfl, ?_⟩
                  rcases Nat.lt_or_ge k j with h' | h'; exacts [h', absurd (by rwa [show k = j by omega]) hk]
            · exact Or.inr ⟨rfl, by rcases Nat.lt_or_ge k j with h' | h'; exacts [h', absurd (by rwa [show k = j by omega]) hk]⟩
          · rintro (h1 | ⟨rfl, h1⟩)
            · exact Or.inl (by omega)
            · exact Or.inr ⟨rfl, by omega⟩, fun k hk => by
          by_cases h1 : k ≤ i
          · simp [h1]
          · have : ¬ k ≤ j := fun h => hk (mid0 k (by omega) (by omega))
            simp [this, h1]⟩ (a := a) (b := a) (i := 0) (k := K) (by omega) le_rfl (Or.inl (by omega))
        omega
  have two : ∀ b i, x ≤ i → i < y → ¬ (b = a ∧ i = j) → 2 ≤ m b i := fun b i i1 i2 h => by
    have h1 := ev b i i1 i2
    have h2 := used b i i1 i2 h
    rw [Nat.even_iff] at h1; omega
  -- the flipped numbers
  obtain ⟨m', hm'⟩ : ∃ m' : Bool → ℕ → ℕ, ∀ b i, m' b i + (if x ≤ i ∧ i < y then 1 else 0) = m b i + if b = a ∧ i = j then 2 else 0 := by
    refine ⟨fun b i => m b i + (if b = a ∧ i = j then 2 else 0) - if x ≤ i ∧ i < y then 1 else 0, fun b i => ?_⟩
    by_cases h1 : x ≤ i ∧ i < y
    · by_cases h2 : b = a ∧ i = j
      · dsimp only; rw [ite_eq_left h1, ite_eq_left h2]; omega
      · have := two b i h1.1 h1.2 h2
        dsimp only; rw [ite_eq_left h1, ite_eq_right h2]; omega
    · dsimp only; rw [ite_eq_right h1]; omega
  obtain ⟨n', hn'⟩ : ∃ n' : ℕ → ℕ, ∀ i, n' i + (if i = x ∨ i = y then 1 else 0) = n i := by
    refine ⟨fun i => n i - if i = x ∨ i = y then 1 else 0, fun i => ?_⟩
    by_cases h1 : i = x ∨ i = y
    · have : n i ≠ 0 := by rcases h1 with rfl | rfl <;> assumption
      simp only [h1, ite_true]; omega
    · simp [h1]
  have hiff : ∀ b i, m' b i ≠ 0 ↔ m b i ≠ 0 ∨ (b = a ∧ i = j) := fun b i => by
    have h := hm' b i
    by_cases h1 : x ≤ i ∧ i < y
    · by_cases h2 : b = a ∧ i = j
      · rw [ite_eq_left h1, ite_eq_left h2] at h
        exact ⟨fun _ => Or.inr h2, fun _ => by omega⟩
      · have := two b i h1.1 h1.2 h2
        simp only [h1, h2, and_self, ite_true, ite_false, or_false] at h ⊢; omega
    · have h2 : ¬ (b = a ∧ i = j) := fun h => h1 ⟨by omega, by omega⟩
      simp only [h1, h2, ite_false, or_false] at h ⊢; omega
  refine ⟨x, y, m', n', x1, y1, y0, ⟨⟨fun b i hi => ?_, fun i hi => ?_⟩, fun v => ?_, fun U hU hs b i hi => ?_⟩, hiff, hm', hn'⟩
  · rcases (hiff b i).1 hi with h | h
    · exact T.inside.1 b i h
    · omega
  · exact T.inside.2 i (by have := hn' i; omega)
  · obtain ⟨b, i⟩ := v
    have h1 := T.even (b, i)
    have h2 := hm' b i
    have h3 := hm' b (i - 1)
    have h4 := hn' i
    simp only [fanStatesDeg] at h1 ⊢
    rw [Nat.even_iff] at h1 ⊢
    by_cases hi : i = 0
    · subst hi
      simp only [ite_true] at h1 ⊢
      split_ifs at h2 h4 <;> omega
    · simp only [hi, ite_false] at h1 ⊢
      split_ifs at h2 h3 h4 <;> omega
  · have hs' : ∀ b i, m b i ≠ 0 → (U b i ↔ U b (i + 1)) := fun b i h => hU.1 b i ((hiff b i).2 (Or.inl h))
    have other : ∀ i, i ≠ x → i ≠ y → n i ≠ 0 → (U false i ↔ U true i) := fun i i1 i2 h => hU.2 i (by have := hn' i; simp only [i1, i2, or_self, ite_false] at this; omega)
    have cx : U false x ↔ U true x := by
      by_contra hc
      have h1 : n x = 1 := by
        have h2 : n' x = 0 := not_not.1 fun h => hc (hU.2 x h)
        have := hn' x
        rw [ite_eq_left (Or.inl rfl)] at this; omega
      have h2 := fanWays_flow T hs' (z := x) j fun i hi hne h => other i hne (by omega) h
      have h3 := ev a j x1 y1
      have h4 := ev (!a) j x1 y1
      have h5 : ∀ b, Even (if U b j then m b j else 0) := fun b => by
        split_ifs
        · by_cases hb : b = a
          · rw [hb]; exact h3
          · rwa [show b = !a by cases a <;> cases b <;> simp_all]
        · exact Even.zero
      have h6 := h5 false
      have h7 := h5 true
      rw [ite_eq_left (c := x ≤ j ∧ _) ⟨x1, hc⟩, h1] at h2
      rw [Nat.even_iff] at h2 h6 h7; omega
    have cy : U false y ↔ U true y := by
      by_contra hc
      have h1 : n y = 1 := by
        have h2 : n' y = 0 := not_not.1 fun h => hc (hU.2 y h)
        have := hn' y
        rw [ite_eq_left (Or.inr rfl)] at this; omega
      have h2 := fanWays_flow T hs' (z := y) K fun i hi hne h => by
        by_cases hx : i = x
        · rw [hx]; exact cx
        · exact other i hx hne h
      have h3 : ∀ b, m b K = 0 := fun b => not_not.1 fun h => lt_irrefl _ (T.inside.1 b K h)
      rw [ite_eq_left (c := y ≤ K ∧ _) ⟨y0, hc⟩, h1, h3, h3] at h2
      simp at h2
    refine T.join U ⟨hs', fun i h => ?_⟩ hs b i hi
    by_cases i1 : i = x
    · rw [i1]; exact cx
    · by_cases i2 : i = y
      · rw [i2]; exact cy
      · exact other i i1 i2 h

/-- **No rung is longer than a detour**: the rungs of two columns differ at most by the side links between them. -/
def FanWaysMetric (K : ℕ) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) : Prop :=
  ∀ i j, i ≤ j → j ≤ K → rungsRung c lo i ≤ ∑ k ∈ Finset.Ico i j, rungsBoth c lo k + rungsRung c lo j ∧ rungsRung c lo j ≤ ∑ k ∈ Finset.Ico i j, rungsBoth c lo k + rungsRung c lo i

variable {lo : Sym2 V → ℝ} {θ : ℝ}

/-- The price of a cycle through the columns `x, …, y`. -/
theorem fanWays_cycle (w : Sym2 V → ℝ) {x y : ℕ} (hxy : x < y) (hy : y ≤ K) :
    fanStatesCost K c w (fun _ i => if x ≤ i ∧ i < y then 1 else 0) (fun i => if i = x ∨ i = y then 1 else 0) = ∑ k ∈ Finset.Ico x y, rungsBoth c w k + (rungsRung c w x + rungsRung c w y) := by
  unfold fanStatesCost
  congr 1
  · refine fanStates_sum hy (fun j h1 h2 => ?_) fun j h => ?_
    · beta_reduce; rw [ite_eq_left (And.intro h1 h2), rungsBoth]; push_cast; ring
    · beta_reduce; rw [ite_eq_right h]; push_cast; ring
  · rw [Finset.sum_congr rfl fun i _ => show (((if i = x ∨ i = y then 1 else 0 : ℕ) : ℝ) * rungsRung c w i) = (if i = x then rungsRung c w i else 0) + if i = y then rungsRung c w i else 0 by
      by_cases h1 : i = x
      · rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right (by omega)]; push_cast; ring
      · by_cases h2 : i = y
        · rw [ite_eq_left (Or.inr h2), ite_eq_left h2, ite_eq_right h1]; push_cast; ring
        · rw [ite_eq_right (by tauto), ite_eq_right h1, ite_eq_right h2]; push_cast; ring,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega)), ite_eq_left (Finset.mem_range.2 (by omega))]

/-- The price of one side link, used twice. -/
theorem fanWays_twice (w : Sym2 V → ℝ) (a : Bool) {j : ℕ} (hj : j < K) : fanStatesCost K c w (fun b i => if b = a ∧ i = j then 2 else 0) (fun _ => 0) = 2 * rungsSide c w a j := by
  unfold fanStatesCost
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj) fun i _ hi => by simp [hi]]
  cases a <;> simp

/-- **What the flip saves**: at least the two rungs next to the gap and its short link, against its long link. -/
theorem fanWays_save (hM : FanWaysMetric K c lo) (T : FanStatesTour K f m n) {a : Bool} {j : ℕ} (hj : j < K) (h0 : m a j = 0) :
    ∃ m' n', FanStatesTour K f m' n' ∧ (∀ b i, m' b i ≠ 0 ↔ m b i ≠ 0 ∨ (b = a ∧ i = j)) ∧
      fanStatesCost K c lo m' n' + (rungsRung c lo j + rungsRung c lo (j + 1) + rungsSide c lo (!a) j - rungsSide c lo a j) ≤ fanStatesCost K c lo m n := by
  obtain ⟨x, y, m', n', h1, h2, h3, T', h4, h5, h6⟩ := fanWays_flip T hj h0
  refine ⟨m', n', T', h4, ?_⟩
  have e1 := fanStates_cost_add (K := K) (c := c) lo m' (fun _ i => if x ≤ i ∧ i < y then 1 else 0) n' (fun i => if i = x ∨ i = y then 1 else 0)
  have e2 := fanStates_cost_add (K := K) (c := c) lo m (fun b i => if b = a ∧ i = j then 2 else 0) n (fun _ => 0)
  rw [fanWays_cycle lo (by omega) h3, show (fun a j => m' a j + if x ≤ j ∧ j < y then 1 else 0) = fun b i => m b i + if b = a ∧ i = j then 2 else 0 from funext fun b => funext fun i => h5 b i,
    show (fun i => n' i + if i = x ∨ i = y then 1 else 0) = fun i => n i + 0 from funext fun i => h6 i] at e1
  rw [fanWays_twice lo a hj, e1] at e2
  have a1 := (hM x j h1 (by omega)).2
  have a2 := (hM (j + 1) y h2 h3).1
  have a3 := Finset.sum_Ico_consecutive (fun k => rungsBoth c lo k) h1 (show j ≤ y by omega)
  rw [Finset.sum_eq_sum_Ico_succ_bot h2] at a3
  have a4 : rungsBoth c lo j = rungsSide c lo a j + rungsSide c lo (!a) j := by cases a <;> simp [rungsBoth, add_comm]
  linarith

/-- **All gaps of a set at once**: a closed walk that leaves out the links on the sides `l j` can be changed so that it is cheaper by the savings of all gaps where it does so. -/
theorem fanWays_mend (hM : FanWaysMetric K c lo) (l : ℕ → Bool) (T : FanStatesTour K f m n) (A : Finset ℕ) : A ⊆ Finset.range K →
    ∃ m' n', FanStatesTour K f m' n' ∧ (∀ b i, m' b i ≠ 0 → m b i ≠ 0 ∨ (i ∈ A ∧ b = l i)) ∧
      fanStatesCost K c lo m' n' + ∑ j ∈ A, (if m (l j) j = 0 then rungsRung c lo j + rungsRung c lo (j + 1) + rungsSide c lo (!l j) j - rungsSide c lo (l j) j else 0) ≤ fanStatesCost K c lo m n := by
  classical
  induction A using Finset.induction_on with
  | empty => exact fun _ => ⟨m, n, T, fun _ _ h => Or.inl h, by simp⟩
  | insert j A hj ih =>
    intro hA
    obtain ⟨m₁, n₁, T₁, h1, h2⟩ := ih ((Finset.subset_insert _ _).trans hA)
    rw [Finset.sum_insert hj]
    by_cases h0 : m (l j) j = 0
    · have h3 : m₁ (l j) j = 0 := not_not.1 fun h => by
        rcases h1 _ _ h with h | h
        · exact h h0
        · exact hj h.1
      obtain ⟨m', n', T', h4, h5⟩ := fanWays_save hM T₁ (Finset.mem_range.1 (hA (Finset.mem_insert_self _ _))) h3
      refine ⟨m', n', T', fun b i hi => ?_, by rw [ite_eq_left h0]; linarith⟩
      rcases (h4 b i).1 hi with h | ⟨rfl, rfl⟩
      · rcases h1 b i h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨Finset.mem_insert_of_mem h.1, h.2⟩
      · exact Or.inr ⟨Finset.mem_insert_self _ _, rfl⟩
    · refine ⟨m₁, n₁, T₁, fun b i hi => ?_, by rw [ite_eq_right h0]; linarith⟩
      rcases h1 b i hi with h | h
      · exact Or.inl h
      · exact Or.inr ⟨Finset.mem_insert_of_mem h.1, h.2⟩

/-- **A closed walk from its numbers of passages.** -/
theorem fanWays_walk (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (T : FanStatesTour K f m n) : ∃ Q, ModesTour G B (c (f 0) 0) (c (f 0) 0) Q ∧ walkWeight lo Q ≤ fanStatesCost K c lo m n := by
  have hd : fanStatesDeg m n (f 0, 0) ≠ 0 := fun h => by
    simp only [fanStatesDeg, ite_true] at h
    have := fanWays_all T (U := fun b i => b = f 0 ∧ i = 0) ⟨fun b i hi => by
      constructor
      · rintro ⟨rfl, rfl⟩; omega
      · rintro ⟨-, h⟩; omega, fun i hi => by
      have : i ≠ 0 := by rintro rfl; omega
      simp [this]⟩ (a := f 0) (b := !f 0) (i := 0) (k := 0) (by omega) (by omega) ⟨rfl, rfl⟩
    revert this; cases f 0 <;> simp
  obtain ⟨z, m₀, n₀, m₁, n₁, s, rfl, rfl⟩ := fanStates_take T.inside hd
  have hi : FanStatesIn K m₁ n₁ := ⟨fun a j h => T.inside.1 a j (by dsimp only; omega), fun i h => T.inside.2 i (by dsimp only; omega)⟩
  obtain ⟨l, l1, l2, l3, -⟩ := fanStates_euler H hi (x := z) (y := (f 0, 0)) (Nat.zero_le _) s.ne.symm fun v => by
    have a1 := T.even v
    rw [fanStates_deg_add, s.deg v] at a1
    rw [Nat.even_iff] at a1 ⊢; omega
  have hx : c (f 0) 0 ∈ l := List.mem_of_getLast? l1.last
  have hz : c z.1 z.2 ∈ l := List.mem_of_mem_head? l1.head
  have hc : FanStatesClosed (fun a j => m₀ a j + m₁ a j) (fun i => n₀ i + n₁ i) fun a j => c a j ∈ l := ⟨fun a j h => by
      by_cases h0 : m₀ a j = 0
      · exact l3.1 a j (by dsimp only at h; omega)
      · have e : ∀ {p q : Bool × ℕ}, p = q → c p.1 p.2 = c q.1 q.2 := fun h => by rw [h]
        rcases s.side a j h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := e h1; have := e h2; simp_all
        · have := e h1; have := e h2; simp_all, fun i h => by
      by_cases h0 : n₀ i = 0
      · exact l3.2 i (by dsimp only at h; omega)
      · have e : ∀ {p q : Bool × ℕ}, p = q → c p.1 p.2 = c q.1 q.2 := fun h => by rw [h]
        rcases s.rung i h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := e h1; have := e h2; simp_all
        · have := e h1; have := e h2; simp_all⟩
  have hw : LooksWay G B (c (f 0) 0) (c (f 0) 0) (c (f 0) 0 :: l) := by
    have hh := l1.head
    have hl := l1.last
    have hch := l1.chain
    cases l with
    | nil => simp at hh
    | cons u l =>
      have hh : u = c z.1 z.2 := by simpa using hh
      refine ⟨rfl, by rw [List.getLast?_cons_cons]; exact hl, List.isChain_cons_cons.2 ⟨hh ▸ s.link H, hch⟩, fun v hv => ?_⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · exact H.node _ (Nat.zero_le _)
      · exact l1.sub v hv
  refine ⟨_, hw.tour fun v hv => ?_, ?_⟩
  · obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
    exact List.mem_cons_of_mem _ (T.join _ hc hx a j hj)
  · rw [fanStates_cost_add, s.cost c lo]
    have h2 := l2 lo fun a b h => (hlo a b h).le
    have hh := l1.head
    cases l with
    | nil => simp at hh
    | cons u l =>
      have hh : u = c z.1 z.2 := by simpa using hh
      change lo s(c (f 0) 0, u) + walkWeight lo (u :: l) ≤ _
      rw [hh] at h2 ⊢; exact add_le_add_right h2 _

/-- The side links that are used are paid. -/
theorem fanWays_part (H : RungsLadder G B K c) {ψ : Sym2 V → ℝ} (hψ : ∀ a b, BranchLink G B a b → 0 ≤ ψ s(a, b)) (l : ℕ → Bool) {A : Finset ℕ} (hA : A ⊆ Finset.range K) :
    ∑ j ∈ A, (if m (l j) j = 0 then 0 else rungsSide c ψ (l j) j) ≤ fanStatesCost K c ψ m n := by
  have side : ∀ b, ∀ j < K, 0 ≤ rungsSide c ψ b j := fun b j hj => hψ _ _ (H.side b hj)
  have a1 : 0 ≤ ∑ i ∈ Finset.range (K + 1), (n i : ℝ) * rungsRung c ψ i := Finset.sum_nonneg fun i hi => mul_nonneg (Nat.cast_nonneg _) (hψ _ _ (H.rung false (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))))
  have a2 : ∀ j ∈ Finset.range K, 0 ≤ (m false j : ℝ) * rungsSide c ψ false j ∧ 0 ≤ (m true j : ℝ) * rungsSide c ψ true j := fun j hj =>
    ⟨mul_nonneg (Nat.cast_nonneg _) (side _ j (Finset.mem_range.1 hj)), mul_nonneg (Nat.cast_nonneg _) (side _ j (Finset.mem_range.1 hj))⟩
  have a3 : ∑ j ∈ A, (if m (l j) j = 0 then 0 else rungsSide c ψ (l j) j) ≤ ∑ j ∈ A, ((m false j : ℝ) * rungsSide c ψ false j + (m true j : ℝ) * rungsSide c ψ true j) := Finset.sum_le_sum fun j hj => by
    obtain ⟨b1, b2⟩ := a2 j (hA hj)
    split_ifs with h
    · linarith
    · have b3 : (1 : ℝ) ≤ m (l j) j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      have b4 := le_mul_of_one_le_left (side (l j) j (Finset.mem_range.1 (hA hj))) b3
      revert b4
      cases l j <;> intro b4 <;> linarith
  have a4 := Finset.sum_le_sum_of_subset_of_nonneg hA fun j hj _ => add_nonneg (a2 j hj).1 (a2 j hj).2
  unfold fanStatesCost
  linarith

/-- **Thin gaps**: at each gap of `A` the link on the side `l j` is smaller, by a part `δ`, than the two rungs next to the gap and the other link together.  Then one fixed closed walk, a best one for the lower ends, gains `δ` times all these links. -/
theorem fanWays_thin [Fintype V] [DecidableEq V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hM : FanWaysMetric K c lo) (a : Bool) {l : ℕ → Bool} {A : Finset ℕ} (hA : A ⊆ Finset.range K)
    {δ : ℝ} (d0 : 0 < δ) (d1 : δ ≤ 1 / 2) (hd : ∀ j ∈ A, (1 + δ) * rungsSide c lo (l j) j ≤ rungsRung c lo j + rungsRung c lo (j + 1) + rungsSide c lo (!l j) j) :
    ∃ P, ModesTour G B (c a 0) (c a 0) P ∧ (∀ Q, ModesTour G B (c a 0) (c a 0) Q → walkWeight lo P ≤ walkWeight lo Q) ∧
      ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c a 0) (c a 0) Z → walkWeight w P + δ * ∑ j ∈ A, rungsSide c lo (l j) j ≤ θ * walkWeight w Z := by
  have side : ∀ b, ∀ j < K, 0 < rungsSide c lo b j := fun b j hj => hlo _ _ (H.side b hj)
  obtain ⟨W₀, -, w0, -⟩ := fanSides_gain H h1 h2 hlo (H.node a (Nat.zero_le _)) (H.node a (Nat.zero_le _))
  obtain ⟨P, hP, hmin⟩ := chords_shortest ⟨_, w0 fun _ => 0⟩ hlo
  -- the link is paid, or it is missing at a price
  have key : ∀ Z, ModesTour G B (c a 0) (c a 0) Z → ∃ m n, FanStatesTour K (fun _ => a) m n ∧ (∀ w, fanStatesCost K c w m n = walkWeight w Z) ∧
      walkWeight lo P + ∑ j ∈ A, (if m (l j) j = 0 then δ * rungsSide c lo (l j) j else 0) ≤ walkWeight lo Z := fun Z hZ => by
    obtain ⟨m, n, T, hT⟩ := fanStates_tour H (fun _ => a) hZ
    obtain ⟨m', n', T', -, h3⟩ := fanWays_mend hM l T A hA
    obtain ⟨Q, hQ, h4⟩ := fanWays_walk H hlo T'
    refine ⟨m, n, T, hT, ?_⟩
    have h5 := hmin Q hQ
    have h6 : ∑ j ∈ A, (if m (l j) j = 0 then δ * rungsSide c lo (l j) j else 0) ≤ ∑ j ∈ A, (if m (l j) j = 0 then rungsRung c lo j + rungsRung c lo (j + 1) + rungsSide c lo (!l j) j - rungsSide c lo (l j) j else 0) :=
      Finset.sum_le_sum fun j hj => by
        split_ifs
        · linarith [hd j hj]
        · exact le_rfl
    rw [hT] at h3
    linarith
  refine ⟨P, hP, hmin, fun w hw Z hZ => ?_⟩
  obtain ⟨m, n, -, m1, m2⟩ := key P hP
  obtain ⟨m', n', -, n1, n2⟩ := key Z hZ
  -- the best walk leaves out none of them
  have all : ∀ j ∈ A, m (l j) j ≠ 0 := fun j hj h => by
    have := Finset.single_le_sum (f := fun j => if m (l j) j = 0 then δ * rungsSide c lo (l j) j else 0) (fun j hj => by
      split_ifs
      · exact (mul_pos d0 (side _ j (Finset.mem_range.1 (hA hj)))).le
      · exact le_rfl) hj
    rw [ite_eq_left h] at this
    linarith [mul_pos d0 (side (l j) j (Finset.mem_range.1 (hA hj)))]
  have b1 := fanWays_part (m := m) (n := n) H (ψ := fun E => θ * lo E + -1 * w E) (fun x y h => by linarith [(hw x y h).2]) l hA
  have b2 := fanWays_part (m := m') (n := n') H (ψ := fun E => 1 * w E + -1 * lo E) (fun x y h => by linarith [(hw x y h).1]) l hA
  rw [m1, fanLadders_lin] at b1
  rw [n1, fanLadders_lin] at b2
  have b3 : δ * ∑ j ∈ A, rungsSide c lo (l j) j ≤ ∑ j ∈ A, (if m (l j) j = 0 then 0 else rungsSide c (fun E => θ * lo E + -1 * w E) (l j) j) +
      θ * (∑ j ∈ A, (if m' (l j) j = 0 then 0 else rungsSide c (fun E => 1 * w E + -1 * lo E) (l j) j) + ∑ j ∈ A, (if m' (l j) j = 0 then δ * rungsSide c lo (l j) j else 0)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.1 (hA hj)
    have c0 := side (l j) j hj'
    obtain ⟨c1, c2⟩ := hw _ _ (H.side (l j) hj')
    change lo _ ≤ rungsSide c w (l j) j at c1
    change rungsSide c w (l j) j ≤ θ * rungsSide c lo (l j) j at c2
    change rungsSide c lo (l j) j ≤ _ at c1
    rw [ite_eq_right (all j hj)]
    change _ ≤ (θ * rungsSide c lo (l j) j + -1 * rungsSide c w (l j) j) + _
    have c3 := mul_le_mul_of_nonneg_right d1 c0.le
    split_ifs
    · have := mul_le_mul_of_nonneg_right h1 (mul_pos d0 c0).le
      have := mul_pos d0 c0
      linarith
    · change _ ≤ _ + θ * ((1 * rungsSide c w (l j) j + -1 * rungsSide c lo (l j) j) + 0)
      have := mul_le_mul_of_nonneg_left c1 (show 0 ≤ θ - 1 by linarith)
      have := mul_le_mul_of_nonneg_right h1 c0.le
      linarith
  have b4 := mul_le_mul_of_nonneg_left (add_le_add n2 b2) (show 0 ≤ θ by linarith)
  linarith

end Thin

/-! ## A plan followed in another graph, along ways that depend on what is seen -/

section Follow

variable {V V' : Type} {G : SimpleGraph V} {B : Finset V} {G' : SimpleGraph V'} {B' : Finset V'} {π : V' → V} {N : V' → V → Prop}

/-- The walk after its first node `u`, with the list `A x y` in place of each step from `x` to `y`. -/
def fanWaysGo (A : V' → V' → List V) : V' → List V' → List V
  | _, [] => []
  | u, v :: l => A u v ++ fanWaysGo A v l

/-- **The followed walk** is a way; its price is bounded step by step, and it sees what is to be seen at each node. -/
theorem fanWays_go {A : V' → V' → List V} {w : Sym2 V → ℝ} {w' : Sym2 V' → ℝ} {e : V'} (h : ∀ u v, BranchLink G' B' u v → LooksWay G B (π u) (π v) (π u :: A u v) ∧ (∀ y, N v y → y ∈ π u :: A u v) ∧ walkWeight w (π u :: A u v) ≤ w' s(u, v)) :
    ∀ (l : List V') (u : V'), LooksWay G' B' u e (u :: l) → π u ∈ B → LooksWay G B (π u) (π e) (π u :: fanWaysGo A u l) ∧ walkWeight w (π u :: fanWaysGo A u l) ≤ walkWeight w' (u :: l) ∧ ∀ x ∈ l, ∀ y, N x y → y ∈ π u :: fanWaysGo A u l
  | [], u, hl, hu => by
    obtain rfl : u = e := by simpa using hl.last
    exact ⟨⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact hu⟩, by simp [fanWaysGo, walkWeight], by simp⟩
  | v :: l, u, hl, hu => by
    have hc := List.isChain_cons_cons.1 hl.chain
    obtain ⟨a1, a2, a3⟩ := h u v hc.1
    have hv : π v ∈ B := a1.sub _ (List.mem_of_getLast? a1.last)
    obtain ⟨i1, i2, i3⟩ := fanWays_go h l v ⟨rfl, by simpa using hl.last, hc.2, fun x hx => hl.sub x (List.mem_cons_of_mem _ hx)⟩ hv
    obtain ⟨g1, g2⟩ := fanHubs_glue a1 i1
    refine ⟨g1, ?_, fun x hx y hy => ?_⟩
    · change walkWeight w (π u :: (A u v ++ fanWaysGo A v l)) ≤ w' s(u, v) + walkWeight w' (v :: l)
      rw [g2]; exact add_le_add a3 i2
    · change y ∈ (π u :: A u v) ++ fanWaysGo A v l
      rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_append_left _ (a2 y hy)
      · rcases List.mem_cons.1 (i3 x hx y hy) with h | h
        · exact List.mem_append_left _ (h ▸ List.mem_of_getLast? a1.last)
        · exact List.mem_append_right _ h

/-- **Two followed walks part only where the robot sees a difference.**  `A`, `A'` are the ways for the weights `w`, `w'`; they are the same at a node where nothing different is seen. -/
theorem fanWays_part_ways {w w' : Sym2 V → ℝ} {A A' : V' → V' → List V} {t t' : Sym2 V' → ℝ} (hA : ∀ u, (∀ E y, N u y → y ∈ E → w E = w' E) → A u = A' u ∧ ∀ E, u ∈ E → t E = t' E)
    (hl : ∀ u v, BranchLink G' B' u v → (π u :: A u v).getLast? = some (π v) ∧ ∀ y, N v y → y ∈ π u :: A u v) :
    ∀ (l l' : List V') (u : V') (S : List V), (u :: l).IsChain (BranchLink G' B') → π u ∈ S → (∀ y, N u y → y ∈ S) → (l = l' ∨ ∃ p E, p <+: u :: l ∧ p <+: u :: l' ∧ (∃ x ∈ p, x ∈ E) ∧ t E ≠ t' E) →
      S ++ fanWaysGo A u l = S ++ fanWaysGo A' u l' ∨ ∃ p E, p <+: S ++ fanWaysGo A u l ∧ p <+: S ++ fanWaysGo A' u l' ∧ (∃ x ∈ p, x ∈ E) ∧ w E ≠ w' E := by
  intro l
  induction l with
  | nil =>
    intro l' u S _ _ hS h
    by_cases hs : ∀ E y, N u y → y ∈ E → w E = w' E
    · rcases h with rfl | ⟨p, E, h1, -, ⟨x, h3, h4⟩, h5⟩
      · exact Or.inl rfl
      · have : x = u := by simpa using h1.subset h3
        exact absurd ((hA u hs).2 E (this ▸ h4)) h5
    · push Not at hs
      obtain ⟨E, y, h1, h2, h3⟩ := hs
      exact Or.inr ⟨S, E, List.prefix_append _ _, List.prefix_append _ _, ⟨y, hS y h1, h2⟩, h3⟩
  | cons v l ih =>
    intro l' u S hc hu hS h
    by_cases hs : ∀ E y, N u y → y ∈ E → w E = w' E
    · obtain ⟨k1, k2⟩ := hA u hs
      have hc := List.isChain_cons_cons.1 hc
      obtain ⟨m1, m2⟩ := hl u v hc.1
      have mem : ∀ y ∈ π u :: A u v, y ∈ S ++ A u v := fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact List.mem_append_left _ hu
        · exact List.mem_append_right _ hy
      have next : ∀ l'', (l = l'' ∨ ∃ p E, p <+: v :: l ∧ p <+: v :: l'' ∧ (∃ x ∈ p, x ∈ E) ∧ t E ≠ t' E) → S ++ fanWaysGo A u (v :: l) = S ++ fanWaysGo A' u (v :: l'') ∨
          ∃ p E, p <+: S ++ fanWaysGo A u (v :: l) ∧ p <+: S ++ fanWaysGo A' u (v :: l'') ∧ (∃ x ∈ p, x ∈ E) ∧ w E ≠ w' E := fun l'' h => by
        have := ih l'' v (S ++ A u v) hc.2 (mem _ (List.mem_of_getLast? m1)) (fun y hy => mem y (m2 y hy)) h
        rw [List.append_assoc, List.append_assoc] at this
        rwa [fanWaysGo, fanWaysGo, ← k1]
      rcases h with rfl | ⟨p, E, h1, h2, ⟨x, h3, h4⟩, h5⟩
      · exact next l (Or.inl rfl)
      · have hx : x ≠ u := by rintro rfl; exact h5 (k2 E h4)
        cases p with
        | nil => simp at h3
        | cons a p =>
          obtain ⟨rfl, r1⟩ := List.cons_prefix_cons.1 h1
          obtain ⟨-, r2⟩ := List.cons_prefix_cons.1 h2
          have h3 : x ∈ p := by
            rcases List.mem_cons.1 h3 with h | h
            · exact absurd h hx
            · exact h
          cases p with
          | nil => simp at h3
          | cons b p =>
            cases l' with
            | nil => simp at r2
            | cons v' l' =>
              have e1 := (List.cons_prefix_cons.1 r1).1
              have e2 := (List.cons_prefix_cons.1 r2).1
              subst e1
              subst e2
              exact next l' (Or.inr ⟨_, E, r1, r2, ⟨x, h3, h4⟩, h5⟩)
    · push Not at hs
      obtain ⟨E, y, h1, h2, h3⟩ := hs
      exact Or.inr ⟨S, E, List.prefix_append _ _, List.prefix_append _ _, ⟨y, hS y h1, h2⟩, h3⟩

/-- **An online plan of another graph is followed online.**  The node `x` of the graph `G'` stands for the node `π x`; there the robot sees the links of all nodes `N x`.  The weights `T w` of the links of `x` depend only on the weights seen at `x`, and each link has a way of at most this price that depends only on them and sees what is to be seen at the other end. -/
theorem fanWays_follow {Ok : (Sym2 V → ℝ) → Prop} {T : (Sym2 V → ℝ) → Sym2 V' → ℝ} {g e : V'} {q : V} {W' : (Sym2 V' → ℝ) → List V'} (hW : ModesOnline W') (ht : ∀ w, ModesTour G' B' g e (W' w)) {S : List V} (hS : LooksWay G B q (π g) S) (hN : ∀ y, N g y → y ∈ S)
    (hT : ∀ w w' x E, x ∈ E → (∀ E' y, N x y → y ∈ E' → w E' = w' E') → T w E = T w' E)
    (hA : ∀ (ν : Sym2 V → ℝ) u v, BranchLink G' B' u v → ∃ l, LooksWay G B (π u) (π v) (π u :: l) ∧ (∀ y, N v y → y ∈ π u :: l) ∧ ∀ w, Ok w → (∀ E y, N u y → y ∈ E → w E = ν E) → walkWeight w (π u :: l) ≤ T w s(u, v)) :
    ∃ J, ModesOnline J ∧ (∀ w, LooksWay G B q (π e) (J w)) ∧ (∀ w, ∀ x ∈ B', ∀ y, N x y → y ∈ J w) ∧ ∀ w, Ok w → walkWeight w (J w) ≤ walkWeight w S + walkWeight (T w) (W' (T w)) := by
  classical
  have hA' : ∀ (ν : Sym2 V → ℝ) u v, ∃ l, BranchLink G' B' u v → LooksWay G B (π u) (π v) (π u :: l) ∧ (∀ y, N v y → y ∈ π u :: l) ∧ ∀ w, Ok w → (∀ E y, N u y → y ∈ E → w E = ν E) → walkWeight w (π u :: l) ≤ T w s(u, v) := fun ν u v => by
    by_cases h : BranchLink G' B' u v
    · obtain ⟨l, hl⟩ := hA ν u v h; exact ⟨l, fun _ => hl⟩
    · exact ⟨[], fun h' => absurd h' h⟩
  choose A a using hA'
  -- only what is seen
  let mask : (Sym2 V → ℝ) → V' → Sym2 V → ℝ := fun w u E => if ∃ y, N u y ∧ y ∈ E then w E else 0
  have m1 : ∀ w u E y, N u y → y ∈ E → w E = mask w u E := fun w u E y h1 h2 => by
    change _ = ite _ _ _
    rw [ite_eq_left ⟨y, h1, h2⟩]
  have m2 : ∀ w w' u, (∀ E y, N u y → y ∈ E → w E = w' E) → mask w u = mask w' u := fun w w' u h => funext fun E => by
    change ite _ _ _ = ite _ _ _
    by_cases hE : ∃ y, N u y ∧ y ∈ E
    · obtain ⟨y, h1, h2⟩ := hE
      rw [ite_eq_left ⟨y, h1, h2⟩, ite_eq_left ⟨y, h1, h2⟩]; exact h E y h1 h2
    · rw [ite_eq_right hE, ite_eq_right hE]
  let A₁ : (Sym2 V → ℝ) → V' → V' → List V := fun w u v => A (mask w u) u v
  have hd : ∀ w, ∃ l, W' w = g :: l := fun w => by
    have := (ht w).head
    cases h : W' w with
    | nil => simp [h] at this
    | cons a l => simp [h] at this; exact ⟨l, by rw [this]⟩
  choose l hl using hd
  have hg : π g ∈ B := hS.sub _ (List.mem_of_getLast? hS.last)
  have eS : ∀ R : List V, S ++ R = S.dropLast ++ π g :: R := fun R => by
    obtain ⟨S₀, hS₀⟩ := List.getLast?_eq_some_iff.1 hS.last
    rw [hS₀]; simp
  have hlw : ∀ w, LooksWay G' B' g e (g :: l w) := fun w => hl w ▸ looks_way (ht w)
  have go₀ := fun w => fanWays_go (π := π) (N := N) (A := A₁ w) (w := 0) (w' := 0) (fun u v h => ⟨(a (mask w u) u v h).1, (a (mask w u) u v h).2.1, by
    have := walkWeight_le_mul (c := 0) (f := (0 : Sym2 V → ℝ)) (g := 0) (fun _ _ _ => by simp) _ (a (mask w u) u v h).1.chain
    rw [zero_mul] at this; exact this⟩) (l (T w)) g (hlw _) hg
  refine ⟨fun w => S ++ fanWaysGo (A₁ w) g (l (T w)), fun w w' => ?_, fun w => ?_, fun w x hx y hy => ?_, fun w hw => ?_⟩
  · refine fanWays_part_ways (π := π) (N := N) (t := T w) (t' := T w') (fun u h => ⟨funext fun v => ?_, fun E hE => hT w w' u E hE h⟩) (fun u v h => ⟨(a (mask w u) u v h).1.last, (a (mask w u) u v h).2.1⟩)
      _ _ g S (hlw _).chain (List.mem_of_getLast? hS.last) hN ?_
    · change A (mask w u) u v = A (mask w' u) u v
      rw [m2 w w' u h]
    · rcases hW (T w) (T w') with h | h
      · rw [hl, hl] at h; exact Or.inl (List.cons.inj h).2
      · rw [hl, hl] at h; exact Or.inr h
  · dsimp only
    rw [eS]; exact hS.glue (go₀ w).1
  · dsimp only
    have h := ((ht (T w)).mem x).2 hx
    rw [hl] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_append_left _ (hN y hy)
    · rcases List.mem_cons.1 ((go₀ w).2.2 x h y hy) with h | h
      · exact List.mem_append_left _ (h ▸ List.mem_of_getLast? hS.last)
      · exact List.mem_append_right _ h
  · have h := (fanWays_go (π := π) (N := N) (A := A₁ w) (w := w) (w' := T w) (fun u v h => ⟨(a (mask w u) u v h).1, (a (mask w u) u v h).2.1, (a (mask w u) u v h).2.2 w hw (m1 w u)⟩) (l (T w)) g (hlw _) hg).2.1
    dsimp only
    rw [eS, looks_glue_weight w hS.last rfl, hl]
    exact add_le_add_right h _

/-- **A walk is mapped to another graph**: each link is lost or becomes a link that is not dearer. -/
theorem fanWays_map {p : V → V'} {w : Sym2 V → ℝ} {w' : Sym2 V' → ℝ} (hp : ∀ v ∈ B, p v ∈ B') (h : ∀ u v, BranchLink G B u v → (p u = p v ∧ 0 ≤ w s(u, v)) ∨ (BranchLink G' B' (p u) (p v) ∧ w' s(p u, p v) ≤ w s(u, v))) {e : V} :
    ∀ (l : List V) (u : V), LooksWay G B u e (u :: l) → ∃ l', LooksWay G' B' (p u) (p e) (p u :: l') ∧ walkWeight w' (p u :: l') ≤ walkWeight w (u :: l) ∧ ∀ v ∈ u :: l, p v ∈ p u :: l'
  | [], u, hl => by
    obtain rfl : u = e := by simpa using hl.last
    exact ⟨[], ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact hp _ (hl.sub u (by simp))⟩, by simp [walkWeight], by simp⟩
  | v :: l, u, hl => by
    have hc := List.isChain_cons_cons.1 hl.chain
    obtain ⟨l', a1, a2, a3⟩ := fanWays_map hp h l v ⟨rfl, by simpa using hl.last, hc.2, fun x hx => hl.sub x (List.mem_cons_of_mem _ hx)⟩
    have e1 : walkWeight w (u :: v :: l) = w s(u, v) + walkWeight w (v :: l) := rfl
    rcases h u v hc.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨l', h1 ▸ a1, by rw [h1, e1]; linarith, fun x hx => ?_⟩
      rw [h1]
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [h1]; simp
      · exact a3 x hx
    · refine ⟨p v :: l', ⟨rfl, by rw [List.getLast?_cons_cons]; exact a1.last, List.isChain_cons_cons.2 ⟨h1, a1.chain⟩, fun x hx => ?_⟩, ?_, fun x hx => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact h1.2.1
        · exact a1.sub x hx
      · change w' s(p u, p v) + walkWeight w' (p v :: l') ≤ _
        rw [e1]; exact add_le_add h2 a2
      · rcases List.mem_cons.1 hx with rfl | hx
        · simp
        · exact List.mem_cons_of_mem _ (a3 x hx)

end Follow

/-! ## Links that are shortest ways -/

section Closure

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {lo : Sym2 V → ℝ} {θ : ℝ}

/-- **Each link gets the price of a shortest way between its ends.** -/
theorem fanWays_closure [Fintype V] [DecidableEq V] (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) : ∃ d : Sym2 V → ℝ, ∀ u v, BranchLink G B u v → (∃ l, LooksWay G B u v (u :: l) ∧ walkWeight lo (u :: l) = d s(u, v)) ∧
    ∀ l, LooksWay G B u v l → d s(u, v) ≤ walkWeight lo l := by
  classical
  have ex : ∀ E : Sym2 V, ∃ x : ℝ, ∀ u v, E = s(u, v) → BranchLink G B u v → (∃ l, LooksWay G B u v (u :: l) ∧ walkWeight lo (u :: l) = x) ∧ ∀ l, LooksWay G B u v l → x ≤ walkWeight lo l := fun E => by
    induction E with
    | _ a b =>
      by_cases h : BranchLink G B a b
      · obtain ⟨P, p1, p2⟩ := fanStates_shortest (T := fun l => LooksWay G B a b l) hlo (fun l hl => hl.chain) ⟨[a, b], rfl, rfl, by simp [h], fun v hv => by
          rcases List.mem_cons.1 hv with rfl | hv
          · exact h.2.1
          · rw [List.mem_singleton.1 hv]; exact h.2.2⟩
        refine ⟨walkWeight lo P, fun u v huv _ => ?_⟩
        rcases Sym2.eq_iff.1 huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨Y, rfl, -⟩ := fanHubs_cons p1 h.1.ne
          exact ⟨⟨Y, p1, rfl⟩, p2⟩
        · obtain ⟨Y, hY, -⟩ := fanHubs_cons (fanHubs_reverse p1) h.1.ne.symm
          refine ⟨⟨Y, hY ▸ fanHubs_reverse p1, by rw [← hY, looks_reverse]⟩, fun l hl => ?_⟩
          rw [← looks_reverse lo l]; exact p2 _ (fanHubs_reverse hl)
      · refine ⟨0, fun u v huv h' => absurd ?_ h⟩
        rcases Sym2.eq_iff.1 huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h'
        · exact looks_symm h'
  choose d hd using ex
  exact ⟨d, fun u v h => hd _ u v rfl h⟩

/-- The new prices: positive, not larger, and at most the price of each way in the new prices. -/
theorem fanWays_closed [DecidableEq V] (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {d : Sym2 V → ℝ} (hd : ∀ u v, BranchLink G B u v → (∃ l, LooksWay G B u v (u :: l) ∧ walkWeight lo (u :: l) = d s(u, v)) ∧ ∀ l, LooksWay G B u v l → d s(u, v) ≤ walkWeight lo l) :
    (∀ a b, BranchLink G B a b → 0 < d s(a, b)) ∧ (∀ a b, BranchLink G B a b → d s(a, b) ≤ lo s(a, b)) ∧ ∀ a b, BranchLink G B a b → ∀ l, LooksWay G B a b l → d s(a, b) ≤ walkWeight d l := by
  refine ⟨fun a b h => ?_, fun a b h => ?_, fun a b h l hl => ?_⟩
  · obtain ⟨⟨l, h1, h2⟩, -⟩ := hd a b h
    rw [← h2]
    cases l with
    | nil => exact absurd (by simpa using h1.last) h.1.ne
    | cons x l =>
      have hc := List.isChain_cons_cons.1 h1.chain
      exact add_pos_of_pos_of_nonneg (hlo _ _ hc.1) (fanLadders_nonneg hlo hc.2)
  · have := (hd a b h).2 [a, b] ⟨rfl, rfl, by simp [h], fun v hv => by
      rcases List.mem_cons.1 hv with rfl | hv
      · exact h.2.1
      · rw [List.mem_singleton.1 hv]; exact h.2.2⟩
    simpa [walkWeight] using this
  · have ex : ∀ u v, ∃ Y, BranchLink G B u v → LooksWay G B u v (u :: Y) ∧ v ∈ Y ∧ walkWeight lo (u :: Y) ≤ d s(u, v) := fun u v => by
      by_cases h : BranchLink G B u v
      · obtain ⟨⟨Y, h1, h2⟩, -⟩ := hd u v h
        obtain ⟨Y', h3, h4⟩ := fanHubs_cons h1 h.1.ne
        exact ⟨Y, fun _ => ⟨h1, (List.cons.inj h3).2 ▸ h4, h2.le⟩⟩
      · exact ⟨[], fun h' => absurd h' h⟩
    choose A hA using ex
    obtain ⟨Y, rfl, -⟩ := fanHubs_cons hl h.1.ne
    obtain ⟨q1, q2, -⟩ := fanHubs_go (w := lo) (w' := d) (fun u v h => hA u v h) Y a hl
    exact ((hd a b h).2 _ q1).trans q2

/-- **Nothing is lost if each link is replaced by a shortest way**: a plan for the prices `d` is followed with the prices `lo`.  The robot takes the link if its weight is at most `θ` times `d`, and otherwise the shortest way. -/
theorem fanWays_metric [DecidableEq V] {d : Sym2 V → ℝ} (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hd : ∀ u v, BranchLink G B u v → (∃ l, LooksWay G B u v (u :: l) ∧ walkWeight lo (u :: l) = d s(u, v)) ∧ ∀ l, LooksWay G B u v l → d s(u, v) ≤ walkWeight lo l)
    {g e : V} {β : ℝ} (h1 : 1 ≤ θ) (hβ : 0 ≤ β) (hg : g ∈ B) (h : ∃ W, ModesPlan G (ChordsOk G B d θ) B g e β W) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e β W := by
  obtain ⟨W, hW⟩ := h
  obtain ⟨d0, d1, -⟩ := fanWays_closed hlo hd
  let T : (Sym2 V → ℝ) → Sym2 V → ℝ := fun w E => min (w E) (θ * d E)
  obtain ⟨J, j1, j2, j3, j4⟩ := fanWays_follow (π := id) (N := fun x y => y = x) (Ok := ChordsOk G B lo θ) (T := T) hW.online hW.tour (q := g) (S := [g]) ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact hg⟩ (fun y hy => by simp [hy])
    (fun w w' x E hx h => by change min _ _ = min _ _; rw [h E x rfl hx]) (fun ν u v huv => by
      obtain ⟨⟨l, l1, l2⟩, -⟩ := hd u v huv
      by_cases hν : ν s(u, v) ≤ θ * d s(u, v)
      · refine ⟨[v], ⟨rfl, rfl, List.isChain_cons_cons.2 ⟨huv, List.isChain_singleton _⟩, fun x hx => ?_⟩, fun y hy => by simp [hy], fun w hw hs => ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact huv.2.1
          · rw [List.mem_singleton.1 hx]; exact huv.2.2
        · have := hs s(u, v) u rfl (Sym2.mem_mk_left _ _)
          change w s(u, v) + 0 ≤ min _ _
          rw [add_zero, this, min_eq_left hν]
      · refine ⟨l, l1, fun y hy => hy ▸ List.mem_of_getLast? l1.last, fun w hw hs => ?_⟩
        have := hs s(u, v) u rfl (Sym2.mem_mk_left _ _)
        change _ ≤ min _ _
        rw [this, min_eq_right (not_le.1 hν).le, ← l2]
        exact walkWeight_le_mul (fun a b h => (hw a b h).2) _ l1.chain)
  refine ⟨J, j1, fun w => (j2 w).tour fun v hv => j3 w v hv v rfl, fun w hw P hP => ?_⟩
  have ok : ChordsOk G B d θ (T w) := fun a b h => ⟨le_min ((d1 a b h).trans (hw a b h).1) (le_mul_of_one_le_left (d0 a b h).le h1), min_le_right _ _⟩
  have a1 := j4 w hw
  have a2 := hW.cost (T w) ok P hP
  have a3 := walkWeight_le_mul (c := 1) (f := T w) (g := w) (fun a b (_ : BranchLink G B a b) => by rw [one_mul]; exact min_le_left _ _) P hP.chain
  have a4 := mul_le_mul_of_nonneg_left a3 hβ
  have a5 : walkWeight w [g] = 0 := rfl
  linarith

end Closure

/-! ## Gains and ratios -/

section Gain

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {g e : V} {f : ℕ → Bool}

omit [DecidableEq V] in
/-- A larger ratio. -/
theorem fanWays_mono (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {β β' : ℝ} (hβ : β ≤ β') (h : ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e β W) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e β' W := by
  obtain ⟨W, hW⟩ := h
  exact ⟨W, hW.online, hW.tour, fun w hw P hP => (hW.cost w hw P hP).trans (mul_le_mul_of_nonneg_right hβ (fanLadders_nonneg (fun a b h => (hlo a b h).trans_le (hw a b h).1) hP.chain))⟩

omit [DecidableEq V] in
/-- **From a gain to a ratio**: some tour has a price of at most `C` times the gain. -/
theorem fanWays_of_gain [Fintype V] (h2 : θ ≤ 2) (h1 : 1 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {γ C : ℝ} (hC : 1 ≤ C) {Q : List V} (hQ : ModesTour G B g e Q) (hγ : walkWeight lo Q ≤ C * γ)
    (h : ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B g e (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z → walkWeight w (W w) + γ ≤ θ * walkWeight w Z) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - 1 / (2 * C)) W := by
  classical
  obtain ⟨W, w1, w2, w3⟩ := h
  refine ⟨W, w1, w2, fun w hw Z hZ => ?_⟩
  obtain ⟨P, hP, hmin⟩ := chords_shortest ⟨Z, hZ⟩ fun a b h => (hlo a b h).trans_le (hw a b h).1
  have a1 := w3 w hw P hP
  have a2 := hmin Q hQ
  have a3 := walkWeight_le_mul (fun a b h => (hw a b h).2) Q hQ.chain
  have a4 := mul_le_mul_of_nonneg_right h2 (fanLadders_nonneg hlo hQ.chain)
  have a5 : 1 / (2 * C) * walkWeight w P ≤ γ := by
    rw [one_div, inv_mul_le_iff₀ (by linarith)]; linarith
  have a6 : 1 / (2 * C) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have a7 := mul_le_mul_of_nonneg_left (hmin Z hZ) (show 0 ≤ θ - 1 / (2 * C) by linarith)
  linarith

/-- **Long links next to each change, as a plan** (`fanStates_ratio` for a block of any graph, both ends at the first node). -/
theorem fanWays_long [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hs : ∀ j < K, rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j)
    (hx : ∀ i, 0 < i → i < K → f (i - 1) ≠ f i → rungsRung c lo i ≤ rungsSide c lo (!f i) i ∧ rungsRung c lo i ≤ rungsSide c lo (!f (i - 1)) (i - 1)) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c (f 0) 0) (c (f 0) 0) (θ - 1 / 10 ^ 393) W := by
  have hn := H.node (f 0) (Nat.zero_le K)
  by_cases hL : ∀ Q, ModesTour G B (c (f 0) 0) (c (f 0) 0) Q → 10 ^ 212 * fanHubsRungs c lo K f ≤ walkWeight lo Q
  · have hM : ∑ j ∈ Finset.range K, rungsSide c lo (f j) j = ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j := Finset.sum_congr rfl fun j hj => by
      have := hs j (Finset.mem_range.1 hj)
      revert this
      cases f j
      · exact fun this => (min_eq_left this).symm
      · exact fun this => (min_eq_right this).symm
    have hF : FanHubs 10 G B lo (c (f 0) 0) (c (f 0) 0) := ⟨K, c, f, H, fun Q hQ => by
      have a1 := fanLadders_nonneg hlo hQ.chain
      have a2 : 0 ≤ ∑ j ∈ Finset.range K, rungsSide c lo (f j) j := Finset.sum_nonneg fun j hj => (hlo _ _ (H.side (f j) (Finset.mem_range.1 hj))).le
      rw [← hM]; linarith, fun Q hQ => by
      rw [show (10 : ℝ) ^ 211 * 10 = 10 ^ 212 by norm_num]; exact hL Q hQ⟩
    refine fanWays_mono hlo (sub_le_sub_left ?_ θ) (hF.plan (by norm_num) hn hn h1 h2 hlo)
    exact one_div_le_one_div_of_le (by positivity) (by rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  · push Not at hL
    obtain ⟨Q, hQ, hL⟩ := hL
    refine fanWays_mono hlo (sub_le_sub_left ?_ θ) (fanWays_of_gain (C := 10 ^ 392) h2 (by linarith) hlo (one_le_pow₀ (by norm_num)) hQ (γ := fanHubsRungs c lo K f / 10 ^ 180) ?_
      (fanStates_gain_long H h1 h2 hlo hs hx (Nat.zero_le _) (Nat.zero_le _) fun j hj => by omega))
    · refine one_div_le_one_div_of_le (by positivity) ?_
      rw [show (10 : ℝ) ^ 393 = 10 * 10 ^ 392 from pow_succ' _ _]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    · refine hL.le.trans (le_of_eq ?_)
      rw [show (10 : ℝ) ^ 392 = 10 ^ 212 * 10 ^ 180 from by rw [← pow_add], mul_assoc, mul_div_cancel₀ _ (by positivity)]

end Gain

/-! ## The thin gaps are contracted -/

section Collapse

/-- The number of the gaps of `Θ` before a column: the number of the group of the column. -/
def fanWaysNo (Θ : Finset ℕ) (x : ℕ) : ℕ := (Θ.filter (· < x)).card

variable {Θ : Finset ℕ}

/-- No gap lies before column `0`. -/
theorem fanWays_no_zero : fanWaysNo Θ 0 = 0 := by simp [fanWaysNo]

/-- The number grows by one over a gap of `Θ`, and not over another gap. -/
theorem fanWays_no_succ (j : ℕ) : fanWaysNo Θ (j + 1) = fanWaysNo Θ j + if j ∈ Θ then 1 else 0 := by
  unfold fanWaysNo
  split_ifs with h
  · rw [← Finset.card_insert_of_notMem (show j ∉ Θ.filter (· < j) by simp)]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_or_ge x j with h' | h'
      · exact Or.inr ⟨h1, h'⟩
      · exact Or.inl (by omega)
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨h, by omega⟩
      · exact ⟨h1, by omega⟩
  · rw [add_zero]
    congr 1
    refine Finset.filter_congr fun x hx => ⟨fun h' => ?_, fun h' => by omega⟩
    have : x ≠ j := by rintro rfl; exact h hx
    omega

/-- The numbers grow from left to right. -/
theorem fanWays_no_mono : Monotone (fanWaysNo Θ) := monotone_nat_of_le_succ fun j => by rw [fanWays_no_succ]; omega

/-- The gaps of `Θ` have different numbers. -/
theorem fanWays_no_inj {i j : ℕ} (hi : i ∈ Θ) (hj : j ∈ Θ) (h : fanWaysNo Θ i = fanWaysNo Θ j) : i = j := by
  have key : ∀ {i j}, i ∈ Θ → i < j → fanWaysNo Θ i < fanWaysNo Θ j := fun {i j} hi h => by
    have h1 := fanWays_no_mono (Θ := Θ) (Nat.succ_le_of_lt h)
    have h2 := fanWays_no_succ (Θ := Θ) i
    rw [ite_eq_left hi] at h2
    simp only [Nat.succ_eq_add_one] at h1; omega
  rcases Nat.lt_trichotomy i j with h' | h' | h'
  · have := key hi h'; omega
  · exact h'
  · have := key hj h'; omega

/-- Each number below that of a column is the number of a gap of `Θ` before it. -/
theorem fanWays_no_gap {i : ℕ} : ∀ k, i < fanWaysNo Θ k → ∃ j ∈ Θ, j < k ∧ fanWaysNo Θ j = i
  | 0, h => by rw [fanWays_no_zero] at h; omega
  | k + 1, h => by
    by_cases h' : i < fanWaysNo Θ k
    · obtain ⟨j, h1, h2, h3⟩ := fanWays_no_gap k h'
      exact ⟨j, h1, by omega, h3⟩
    · rw [fanWays_no_succ] at h
      by_cases hk : k ∈ Θ
      · rw [ite_eq_left hk] at h; exact ⟨k, hk, by omega, by omega⟩
      · rw [ite_eq_right hk] at h; omega

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ}

/-- The columns of a group. -/
def fanWaysCols (Θ : Finset ℕ) (K i : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter fun x => fanWaysNo Θ x = i

/-- The columns of a group, by their number. -/
theorem fanWays_cols {i x : ℕ} : x ∈ fanWaysCols Θ K i ↔ x ≤ K ∧ fanWaysNo Θ x = i := by simp [fanWaysCols]

/-- The side links inside a group. -/
noncomputable def fanWaysIn (Θ : Finset ℕ) (K : ℕ) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (i : ℕ) : ℝ := ∑ j ∈ (Finset.range K \ Θ).filter (fun j => fanWaysNo Θ j = i), rungsBoth c lo j

/-- The least rung of a group. -/
noncomputable def fanWaysMin (Θ : Finset ℕ) (K : ℕ) (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (i : ℕ) : ℝ := if h : (fanWaysCols Θ K i).Nonempty then (fanWaysCols Θ K i).inf' h (rungsRung c w) else 0

/-- The least rung is at most each rung of the group. -/
theorem fanWays_min_le (w : Sym2 V → ℝ) {i x : ℕ} (hx : x ≤ K) (hi : fanWaysNo Θ x = i) : fanWaysMin Θ K c w i ≤ rungsRung c w x := by
  have hm := fanWays_cols.2 ⟨hx, hi⟩
  unfold fanWaysMin
  rw [dite_eq_left ⟨x, hm⟩]
  exact Finset.inf'_le _ hm

/-- The least rung is a rung of the group. -/
theorem fanWays_min_exists (w : Sym2 V → ℝ) {i x : ℕ} (hx : x ≤ K) (hi : fanWaysNo Θ x = i) : ∃ y ≤ K, fanWaysNo Θ y = i ∧ fanWaysMin Θ K c w i = rungsRung c w y := by
  have hm := fanWays_cols.2 ⟨hx, hi⟩
  unfold fanWaysMin
  rw [dite_eq_left ⟨x, hm⟩]
  obtain ⟨y, h1, h2⟩ := Finset.exists_mem_eq_inf' ⟨x, hm⟩ (rungsRung c w)
  exact ⟨y, (fanWays_cols.1 h1).1, (fanWays_cols.1 h1).2, h2⟩

/-- The least rung depends only on the rungs of the group. -/
theorem fanWays_min_congr {w w' : Sym2 V → ℝ} {i : ℕ} (h : ∀ x ≤ K, fanWaysNo Θ x = i → rungsRung c w x = rungsRung c w' x) : fanWaysMin Θ K c w i = fanWaysMin Θ K c w' i := by
  unfold fanWaysMin
  by_cases hn : (fanWaysCols Θ K i).Nonempty
  · rw [dite_eq_left hn, dite_eq_left hn]
    exact Finset.inf'_congr hn rfl fun x hx => h x (fanWays_cols.1 hx).1 (fanWays_cols.1 hx).2
  · rw [dite_eq_right hn, dite_eq_right hn]

/-- The side links inside a group are not negative. -/
theorem fanWays_in_nonneg (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (i : ℕ) : 0 ≤ fanWaysIn Θ K c lo i :=
  Finset.sum_nonneg fun j hj => by
    have := Finset.mem_range.1 (Finset.mem_sdiff.1 (Finset.mem_filter.1 hj).1).1
    exact add_nonneg (hlo _ _ (H.side false this)).le (hlo _ _ (H.side true this)).le

/-- **Along one side inside a group.** -/
theorem fanWays_leg (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (b : Bool) {x y i : ℕ} (hx : x ≤ K) (hy : y ≤ K) (xi : fanWaysNo Θ x = i) (yi : fanWaysNo Θ y = i) :
    ∃ l, LooksWay G B (c b x) (c b y) l ∧ (∀ w, ChordsOk G B lo θ w → walkWeight w l ≤ θ * fanWaysIn Θ K c lo i) ∧ ∀ z, (x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x) → c b z ∈ l := by
  have key : ∀ {x y}, x ≤ y → y ≤ K → fanWaysNo Θ x = i → fanWaysNo Θ y = i → ∀ w, ChordsOk G B lo θ w → ∑ m ∈ Finset.Ico x y, rungsSide c w b m ≤ θ * fanWaysIn Θ K c lo i := fun {x y} hxy hy xi yi w hw => by
    have hsub : Finset.Ico x y ⊆ (Finset.range K \ Θ).filter fun j => fanWaysNo Θ j = i := fun j hj => by
      obtain ⟨j1, j2⟩ := Finset.mem_Ico.1 hj
      have a1 := fanWays_no_mono (Θ := Θ) j1
      have a2 := fanWays_no_mono (Θ := Θ) (Nat.succ_le_of_lt j2)
      have a3 := fanWays_no_succ (Θ := Θ) j
      simp only [Nat.succ_eq_add_one] at a2
      refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_range.2 (by omega), fun h => ?_⟩, by omega⟩
      rw [ite_eq_left h] at a3; omega
    have pos : ∀ j < K, 0 ≤ θ * rungsBoth c lo j ∧ rungsSide c w b j ≤ θ * rungsBoth c lo j := fun j hj => by
      have b1 := fun a => hw _ _ (H.side a hj)
      have b2 := fun a => (hlo _ _ (H.side a hj)).le.trans ((b1 a).1.trans (b1 a).2)
      have b3 := (b1 b).2
      have b4 := b2 false
      have b5 := b2 true
      change 0 ≤ θ * (rungsSide c lo false j + rungsSide c lo true j) ∧ rungsSide c w b j ≤ θ * (rungsSide c lo false j + rungsSide c lo true j)
      change rungsSide c w b j ≤ θ * rungsSide c lo b j at b3
      change 0 ≤ θ * rungsSide c lo false j at b4
      change 0 ≤ θ * rungsSide c lo true j at b5
      rw [mul_add]
      refine ⟨by linarith, ?_⟩
      cases b <;> linarith
    unfold fanWaysIn
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j hj => (pos j (by have := Finset.mem_Ico.1 hj; omega)).2).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => ?_)
    exact (pos j (Finset.mem_range.1 (Finset.mem_sdiff.1 (Finset.mem_filter.1 hj).1).1)).1
  rcases le_total x y with h | h
  · obtain ⟨l, l1, -, l3, l4⟩ := fanLadders_leg H b h hy
    refine ⟨l, l1, fun w hw => by rw [l3]; exact key h hy xi yi w hw, fun z hz => l4 z (by omega) (by omega)⟩
  · obtain ⟨l, -, l2, l3, l4⟩ := fanLadders_leg H b h hx
    refine ⟨l.reverse, l2, fun w hw => by rw [looks_reverse, l3]; exact key h hx yi xi w hw, fun z hz => List.mem_reverse.2 (l4 z (by omega) (by omega))⟩

/-- A way, written from its first node on. -/
theorem fanWays_head {u v : V} {l : List V} (h : LooksWay G B u v l) : ∃ Y, l = u :: Y := by
  have := h.head
  cases l with
  | nil => simp at this
  | cons a Y => exact ⟨Y, by simp at this; rw [this]⟩

/-- **Through all nodes of one side of a group.** -/
theorem fanWays_sweep [DecidableEq V] (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (b : Bool) {x y i : ℕ} (hx : x ≤ K) (hy : y ≤ K) (xi : fanWaysNo Θ x = i) (yi : fanWaysNo Θ y = i) :
    ∃ l, LooksWay G B (c b x) (c b y) l ∧ (∀ w, ChordsOk G B lo θ w → walkWeight w l ≤ 3 * (θ * fanWaysIn Θ K c lo i)) ∧ ∀ z ≤ K, fanWaysNo Θ z = i → c b z ∈ l := by
  have hm : (fanWaysCols Θ K i).Nonempty := ⟨x, fanWays_cols.2 ⟨hx, xi⟩⟩
  obtain ⟨p1, p2⟩ := fanWays_cols.1 (Finset.min'_mem _ hm)
  obtain ⟨q1, q2⟩ := fanWays_cols.1 (Finset.max'_mem _ hm)
  obtain ⟨l₁, a1, a2, -⟩ := fanWays_leg (θ := θ) H hlo b hx p1 xi p2
  obtain ⟨l₂, b1, b2, b3⟩ := fanWays_leg (θ := θ) H hlo b p1 q1 p2 q2
  obtain ⟨l₃, c1, c2, -⟩ := fanWays_leg (θ := θ) H hlo b q1 hy q2 yi
  refine ⟨_, (a1.glue b1).glue c1, fun w hw => ?_, fun z hz zi => ?_⟩
  · rw [looks_glue_weight w (a1.glue b1).last c1.head, looks_glue_weight w a1.last b1.head]
    linarith [a2 w hw, b2 w hw, c2 w hw]
  · have hz := fanWays_cols.2 ⟨hz, zi⟩
    exact (looks_glue_mem (a1.glue b1).last c1.head _).2 (Or.inl ((looks_glue_mem a1.last b1.head _).2 (Or.inr (b3 z (Or.inl ⟨Finset.min'_le _ _ hz, Finset.le_max' _ _ hz⟩)))))

/-- **Over the least rung of a group**, and through all nodes behind it.  The way depends only on the weights of these rungs. -/
theorem fanWays_cross [DecidableEq V] (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (ν : Sym2 V → ℝ) (b : Bool) {x y i : ℕ} (hx : x ≤ K) (hy : y ≤ K) (xi : fanWaysNo Θ x = i) (yi : fanWaysNo Θ y = i) :
    ∃ l, LooksWay G B (c b x) (c (!b) y) l ∧ (∀ w, ChordsOk G B lo θ w → (∀ z ≤ K, fanWaysNo Θ z = i → rungsRung c w z = rungsRung c ν z) → walkWeight w l ≤ fanWaysMin Θ K c w i + 4 * (θ * fanWaysIn Θ K c lo i)) ∧ ∀ z ≤ K, fanWaysNo Θ z = i → c (!b) z ∈ l := by
  obtain ⟨r, r1, r2, r3⟩ := fanWays_min_exists (c := c) ν hx xi
  obtain ⟨l₁, a1, a2, -⟩ := fanWays_leg (θ := θ) H hlo b hx r1 xi r2
  obtain ⟨l₃, c1, c2, c3⟩ := fanWays_sweep (θ := θ) H hlo (!b) r1 hy r2 yi
  have hr := H.rung b r1
  have b1 : LooksWay G B (c b r) (c (!b) r) [c b r, c (!b) r] := ⟨rfl, rfl, List.isChain_cons_cons.2 ⟨hr, List.isChain_singleton _⟩, fun v hv => by
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hr.2.1
    · rw [List.mem_singleton.1 hv]; exact hr.2.2⟩
  refine ⟨_, (a1.glue b1).glue c1, fun w hw hs => ?_, fun z hz zi => (looks_glue_mem (a1.glue b1).last c1.head _).2 (Or.inr (c3 z hz zi))⟩
  rw [looks_glue_weight w (a1.glue b1).last c1.head, looks_glue_weight w a1.last b1.head]
  have e1 : walkWeight w [c b r, c (!b) r] = rungsRung c w r := by
    change w s(c b r, c (!b) r) + 0 = _
    rw [add_zero, rungs_rung w b r]
  rw [e1, hs r r1 r2, ← r3, fanWays_min_congr (c := c) (w := ν) (w' := w) fun z hz zi => (hs z hz zi).symm]
  linarith [a2 w hw, c2 w hw]

/-- **Over a thick gap**, in both directions, and through all nodes of this side behind it. -/
theorem fanWays_over [DecidableEq V] (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (b : Bool) {j x y : ℕ} (hj : j ∈ Θ) (hK : j < K) (hx : x ≤ K) (hy : y ≤ K) (xi : fanWaysNo Θ x = fanWaysNo Θ j) (yi : fanWaysNo Θ y = fanWaysNo Θ j + 1) :
    (∃ l, LooksWay G B (c b x) (c b y) l ∧ (∀ w, ChordsOk G B lo θ w → walkWeight w l ≤ rungsSide c w b j + 3 * (θ * fanWaysIn Θ K c lo (fanWaysNo Θ j)) + 3 * (θ * fanWaysIn Θ K c lo (fanWaysNo Θ j + 1))) ∧ ∀ z ≤ K, fanWaysNo Θ z = fanWaysNo Θ j + 1 → c b z ∈ l) ∧
    ∃ l, LooksWay G B (c b y) (c b x) l ∧ (∀ w, ChordsOk G B lo θ w → walkWeight w l ≤ rungsSide c w b j + 3 * (θ * fanWaysIn Θ K c lo (fanWaysNo Θ j)) + 3 * (θ * fanWaysIn Θ K c lo (fanWaysNo Θ j + 1))) ∧ ∀ z ≤ K, fanWaysNo Θ z = fanWaysNo Θ j → c b z ∈ l := by
  have hj1 : fanWaysNo Θ (j + 1) = fanWaysNo Θ j + 1 := by rw [fanWays_no_succ, ite_eq_left hj]
  obtain ⟨l₁, a1, a2, a3⟩ := fanWays_sweep (θ := θ) H hlo b hx hK.le xi rfl
  obtain ⟨l₃, c1, c2, c3⟩ := fanWays_sweep (θ := θ) H hlo b hK hy hj1 yi
  have hr := H.side b hK
  have b1 : LooksWay G B (c b j) (c b (j + 1)) [c b j, c b (j + 1)] := ⟨rfl, rfl, List.isChain_cons_cons.2 ⟨hr, List.isChain_singleton _⟩, fun v hv => by
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hr.2.1
    · rw [List.mem_singleton.1 hv]; exact hr.2.2⟩
  have e1 : ∀ w, walkWeight w [c b j, c b (j + 1)] = rungsSide c w b j := fun w => by
    change w s(c b j, c b (j + 1)) + 0 = _
    rw [add_zero]; rfl
  have l0 := (a1.glue b1).glue c1
  have cost : ∀ w, ChordsOk G B lo θ w → walkWeight w ((l₁.dropLast ++ [c b j, c b (j + 1)]).dropLast ++ l₃) ≤ rungsSide c w b j + 3 * (θ * fanWaysIn Θ K c lo (fanWaysNo Θ j)) + 3 * (θ * fanWaysIn Θ K c lo (fanWaysNo Θ j + 1)) := fun w hw => by
    rw [looks_glue_weight w (a1.glue b1).last c1.head, looks_glue_weight w a1.last b1.head, e1]
    linarith [a2 w hw, c2 w hw]
  refine ⟨⟨_, l0, cost, fun z hz zi => (looks_glue_mem (a1.glue b1).last c1.head _).2 (Or.inr (c3 z hz zi))⟩, _, fanHubs_reverse l0, fun w hw => by rw [looks_reverse]; exact cost w hw, fun z hz zi => List.mem_reverse.2 ?_⟩
  exact (looks_glue_mem (a1.glue b1).last c1.head _).2 (Or.inl ((looks_glue_mem a1.last b1.head _).2 (Or.inl (a3 z hz zi))))

/-- A function on the links of a ladder from its values by number. -/
noncomputable def fanWaysTab {V : Type} (K : ℕ) (c : Bool → ℕ → V) (φ : Option Bool × ℕ → ℝ) (E : Sym2 V) : ℝ := by
  classical exact if h : ∃ x ∈ oppositeLinks K, oppositeEdge c x = E then φ h.choose else 0

/-- The value at a link. -/
theorem fanWays_tab (H : RungsLadder G B K c) (φ : Option Bool × ℕ → ℝ) {x : Option Bool × ℕ} (hx : x ∈ oppositeLinks K) : fanWaysTab K c φ (oppositeEdge c x) = φ x := by
  classical
  have h : ∃ y ∈ oppositeLinks K, oppositeEdge c y = oppositeEdge c x := ⟨x, hx, rfl⟩
  unfold fanWaysTab
  rw [dite_eq_left h, opposite_edge_inj H (Finset.mem_coe.2 h.choose_spec.1) (Finset.mem_coe.2 hx) h.choose_spec.2]

/-- The value at a rung. -/
theorem fanWays_tab_rung (H : RungsLadder G B K c) (φ : Option Bool × ℕ → ℝ) (b : Bool) {i : ℕ} (hi : i ≤ K) : fanWaysTab K c φ s(c b i, c (!b) i) = φ (none, i) := by
  exact (rungs_rung (fanWaysTab K c φ) b i).trans (fanWays_tab H φ (x := (none, i)) (opposite_links.2 ⟨hi, Or.inl rfl⟩))

/-- The value at a side link. -/
theorem fanWays_tab_side (H : RungsLadder G B K c) (φ : Option Bool × ℕ → ℝ) (b : Bool) {i : ℕ} (hi : i < K) : fanWaysTab K c φ s(c b i, c b (i + 1)) = φ (some b, i) :=
  fanWays_tab H φ (x := (some b, i)) (opposite_links.2 ⟨hi.le, Or.inr hi⟩)

/-- The value depends only on the value of this number. -/
theorem fanWays_tab_congr {φ φ' : Option Bool × ℕ → ℝ} {E : Sym2 V} (h : ∀ x ∈ oppositeLinks K, oppositeEdge c x = E → φ x = φ' x) : fanWaysTab K c φ E = fanWaysTab K c φ' E := by
  classical
  unfold fanWaysTab
  by_cases hE : ∃ x ∈ oppositeLinks K, oppositeEdge c x = E
  · rw [dite_eq_left hE, dite_eq_left hE]; exact h _ hE.choose_spec.1 hE.choose_spec.2
  · rw [dite_eq_right hE, dite_eq_right hE]

/-- Each link has a number. -/
theorem fanWays_tab_link (H : RungsLadder G B K c) {u v : V} (h : BranchLink G B u v) : ∃ x ∈ oppositeLinks K, ∀ φ, fanWaysTab K c φ s(u, v) = φ x := by
  obtain ⟨x, hx, h⟩ := opposite_edge_exists H h
  refine ⟨x, hx, fun φ => ?_⟩
  rw [← fanWays_tab H φ hx]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [Sym2.eq_swap]; rfl

/-- **The prices of the contracted ladder.**  Column `i + 1` is the group `i`, its rung is the least rung of the group; the side links are the thick gaps `γ i`, longer by the factor `1 + δ`.  Column `0` is one more column in front: both nodes stand for the side `a` of the first group, so its link on the other side is a rung of this group.
Each link pays `κ` for the walks inside its groups. -/
noncomputable def fanWaysVal (Θ : Finset ℕ) (K : ℕ) (c : Bool → ℕ → V) (a : Bool) (γ : ℕ → ℕ) (δ l t : ℝ) (κ : ℕ → ℝ) (w : Sym2 V → ℝ) : Option Bool × ℕ → ℝ
  | (none, 0) => t * (l + κ 0)
  | (none, i + 1) => fanWaysMin Θ K c w i + t * κ i
  | (some b, 0) => (if b = a then 0 else fanWaysMin Θ K c w 0) + t * (l + κ 0)
  | (some b, i + 1) => (1 + δ) * rungsSide c w b (γ i) + t * (κ i + κ (i + 1))

/-- The part for the walks inside the groups. -/
def fanWaysPart (κ : ℕ → ℝ) : Option Bool × ℕ → ℝ
  | (none, 0) => κ 0
  | (none, i + 1) => κ i
  | (some _, 0) => κ 0
  | (some _, i + 1) => κ i + κ (i + 1)

set_option maxHeartbeats 800000 in
/-- **The thin gaps are contracted.**  `Θ` are the thick gaps: there the rungs on both sides are at most `1 + 1 / (4 · 10³⁹³)` times the link on the side `!f j`, and this is the longer link.  There is an online plan for the walks from the node of column `0` on the side `a` and back that is better than `θ` by `1 / (2 · 10³⁹³)`, up to the side links of the other gaps. -/
theorem fanWays_collapse [Fintype V] [DecidableEq V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (a : Bool) (f : ℕ → Bool)
    {η : ℝ} (hη : η = 1 / 10 ^ 393) (hs : ∀ j ∈ Θ, rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j) (hx : ∀ j ∈ Θ, rungsRung c lo j ≤ (1 + η / 4) * rungsSide c lo (!f j) j ∧ rungsRung c lo (j + 1) ≤ (1 + η / 4) * rungsSide c lo (!f j) j) {l : ℝ} (hl : 0 < l) :
    ∃ J, ModesOnline J ∧ (∀ w, ModesTour G B (c a 0) (c a 0) (J w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c a 0) (c a 0) Z →
      walkWeight w (J w) ≤ (θ - η / 2) * walkWeight w Z + 1000 * (l + ∑ j ∈ Finset.range K \ Θ, rungsBoth c lo j) := by
  classical
  have η0 : 0 < η := by rw [hη]; positivity
  have η1 : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have t0 : 0 < θ := by linarith
  set M := fanWaysNo Θ K with hMd
  set gs := fanWaysIn Θ K c lo with hgs
  have gs0 : ∀ i, 0 ≤ gs i := fanWays_in_nonneg H hlo
  -- the thick gaps by number, a column of each group
  have eγ : ∀ i, ∃ j, i < M → j ∈ Θ ∧ j < K ∧ fanWaysNo Θ j = i := fun i => by
    by_cases h : i < M
    · obtain ⟨j, j1, j2, j3⟩ := fanWays_no_gap K h; exact ⟨j, fun _ => ⟨j1, j2, j3⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose γ hγ using eγ
  have er : ∀ i, ∃ x, (i = 0 → x = 0) ∧ (i ≤ M → x ≤ K ∧ fanWaysNo Θ x = i) := fun i => by
    by_cases h0 : i = 0
    · exact ⟨0, fun _ => rfl, fun _ => ⟨Nat.zero_le _, by rw [h0]; exact fanWays_no_zero⟩⟩
    · rcases Nat.lt_or_ge i M with h | h
      · exact ⟨γ i, fun h' => absurd h' h0, fun _ => ⟨(hγ i h).2.1.le, (hγ i h).2.2⟩⟩
      · exact ⟨K, fun h' => absurd h' h0, fun h' => ⟨le_rfl, by omega⟩⟩
  choose ρ ρ0 hρ using er
  have ρz : ρ 0 = 0 := ρ0 0 rfl
  have no_le : ∀ x ≤ K, fanWaysNo Θ x ≤ M := fun x hx => fanWays_no_mono hx
  have γ1 : ∀ i < M, fanWaysNo Θ (γ i + 1) = i + 1 := fun i hi => by rw [fanWays_no_succ, ite_eq_left (hγ i hi).1, (hγ i hi).2.2]
  -- the contracted ladder
  set c' := rungsNode (M + 1) with hc'
  have H' : RungsLadder (rungsGraph (M + 1)) Finset.univ (M + 1) c' := rungsGraph_ladder (M + 1)
  obtain ⟨col, hcol⟩ : ∃ col : Fin (2 * (M + 1 + 1)) → Bool × ℕ, ∀ b, ∀ i ≤ M + 1, col (c' b i) = (b, i) := by
    have ex : ∀ x, ∃ p : Bool × ℕ, p.2 ≤ M + 1 ∧ c' p.1 p.2 = x := fun x => by
      obtain ⟨b, i, hi, h⟩ := (H'.mem x).1 (Finset.mem_univ x); exact ⟨(b, i), hi, h⟩
    choose col k1 k2 using ex
    refine ⟨col, fun b i hi => ?_⟩
    obtain ⟨e1, e2⟩ := H'.inj _ _ _ _ (k1 _) hi (k2 (c' b i))
    exact Prod.ext e1 e2
  let sd : Fin (2 * (M + 1 + 1)) → Bool := fun x => if (col x).2 = 0 then a else (col x).1
  let π : Fin (2 * (M + 1 + 1)) → V := fun x => c (sd x) (ρ ((col x).2 - 1))
  let N : Fin (2 * (M + 1 + 1)) → V → Prop := fun x y => ∃ z ≤ K, fanWaysNo Θ z = (col x).2 - 1 ∧ y = c (sd x) z
  have s0 : ∀ b, sd (c' b 0) = a := fun b => by change ite _ _ _ = _; rw [hcol b 0 (Nat.zero_le _)]; rfl
  have s1 : ∀ b, ∀ i ≤ M, sd (c' b (i + 1)) = b := fun b i hi => by change ite _ _ _ = _; rw [hcol b _ (Nat.succ_le_succ hi)]; rfl
  have π0 : ∀ b, π (c' b 0) = c a 0 := fun b => by change c (sd _) (ρ ((col _).2 - 1)) = _; rw [s0, hcol b 0 (Nat.zero_le _)]; exact congrArg _ ρz
  have π1 : ∀ b, ∀ i ≤ M, π (c' b (i + 1)) = c b (ρ i) := fun b i hi => by change c (sd _) (ρ ((col _).2 - 1)) = _; rw [s1 b i hi, hcol b _ (Nat.succ_le_succ hi)]; rfl
  have N0 : ∀ b y, N (c' b 0) y ↔ ∃ z ≤ K, fanWaysNo Θ z = 0 ∧ y = c a z := fun b y => by change (∃ z ≤ K, fanWaysNo Θ z = (col _).2 - 1 ∧ y = c (sd _) z) ↔ _; rw [s0, hcol b 0 (Nat.zero_le _)]; exact Iff.rfl
  have N1 : ∀ b, ∀ i ≤ M, ∀ y, N (c' b (i + 1)) y ↔ ∃ z ≤ K, fanWaysNo Θ z = i ∧ y = c b z := fun b i hi y => by
    change (∃ z ≤ K, fanWaysNo Θ z = (col _).2 - 1 ∧ y = c (sd _) z) ↔ _; rw [s1 b i hi, hcol b _ (Nat.succ_le_succ hi)]; rfl
  -- its prices
  set κ : ℕ → ℝ := fun i => 10 * gs i with hκ
  have κ0 : ∀ i, 0 ≤ κ i := fun i => mul_nonneg (by norm_num) (gs0 i)
  let val : ℝ → (ℕ → ℝ) → (Sym2 V → ℝ) → Option Bool × ℕ → ℝ := fanWaysVal Θ K c a γ (η / 4) l
  let T : (Sym2 V → ℝ) → Sym2 (Fin (2 * (M + 1 + 1))) → ℝ := fun w => fanWaysTab (M + 1) c' (val θ κ w)
  set lo' := fanWaysTab (M + 1) c' (val 1 κ lo) with hlo'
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
  have vpos : ∀ w, ChordsOk G B lo θ w → ∀ (κ : ℕ → ℝ), (∀ i, 0 ≤ κ i) → ∀ t : ℝ, 0 < t → ∀ x ∈ oppositeLinks (M + 1), 0 < val t κ w x := fun w hw κ κ0 t ht x hx => by
    obtain ⟨o, i⟩ := x
    obtain ⟨x1, x2⟩ := opposite_links.1 hx
    have k1 := fun i => mul_nonneg ht.le (κ0 i)
    have k2 := mul_pos ht hl
    rcases o with - | b <;> rcases i with - | i
    · change 0 < t * (l + κ 0); rw [mul_add]; linarith [k1 0]
    · change 0 < fanWaysMin Θ K c w i + t * κ i
      linarith [k1 i, mlo i (by omega), (mw w hw i (by omega)).1]
    · change 0 < (if b = a then 0 else fanWaysMin Θ K c w 0) + t * (l + κ 0)
      rw [mul_add]
      split_ifs
      · linarith [k1 0]
      · linarith [k1 0, mlo 0 (by omega), (mw w hw 0 (by omega)).1]
    · change 0 < (1 + η / 4) * rungsSide c w b (γ i) + t * (κ i + κ (i + 1))
      obtain ⟨q1, q2, -⟩ := sidew w hw b i (by have := x2.resolve_left (by simp); omega)
      have := mul_pos (show 0 < 1 + η / 4 by linarith) (q1.trans_le q2)
      rw [mul_add]; linarith [k1 i, k1 (i + 1)]
  have lo'0 : ∀ x y, BranchLink (rungsGraph (M + 1)) Finset.univ x y → 0 < lo' s(x, y) := fun x y h => by
    obtain ⟨q, q1, q2⟩ := fanWays_tab_link H' h
    rw [hlo', q2]; exact vpos lo okl κ κ0 1 one_pos q q1
  have Tok : ∀ w, ChordsOk G B lo θ w → ChordsOk (rungsGraph (M + 1)) Finset.univ lo' θ (T w) := fun w hw x y h => by
    obtain ⟨⟨o, i⟩, q1, q2⟩ := fanWays_tab_link H' h
    obtain ⟨x1, x2⟩ := opposite_links.1 q1
    change lo' _ ≤ fanWaysTab _ _ _ _ ∧ fanWaysTab _ _ _ _ ≤ θ * lo' _
    rw [hlo', q2, q2]
    have k1 := fun i => mul_le_mul_of_nonneg_right (show 1 ≤ θ by linarith) (κ0 i)
    have k2 := mul_le_mul_of_nonneg_right (show 1 ≤ θ by linarith) hl.le
    rcases o with - | b <;> rcases i with - | i
    · change 1 * (l + κ 0) ≤ θ * (l + κ 0) ∧ θ * (l + κ 0) ≤ θ * (1 * (l + κ 0))
      constructor <;> linarith [k1 0]
    · change fanWaysMin Θ K c lo i + 1 * κ i ≤ fanWaysMin Θ K c w i + θ * κ i ∧ fanWaysMin Θ K c w i + θ * κ i ≤ θ * (fanWaysMin Θ K c lo i + 1 * κ i)
      obtain ⟨r1, r2⟩ := mw w hw i (by omega)
      constructor <;> linarith [k1 i]
    · change (if b = a then 0 else fanWaysMin Θ K c lo 0) + 1 * (l + κ 0) ≤ (if b = a then 0 else fanWaysMin Θ K c w 0) + θ * (l + κ 0) ∧ (if b = a then 0 else fanWaysMin Θ K c w 0) + θ * (l + κ 0) ≤ θ * ((if b = a then 0 else fanWaysMin Θ K c lo 0) + 1 * (l + κ 0))
      obtain ⟨r1, r2⟩ := mw w hw 0 (by omega)
      split_ifs <;> constructor <;> linarith [k1 0]
    · change (1 + η / 4) * rungsSide c lo b (γ i) + 1 * (κ i + κ (i + 1)) ≤ (1 + η / 4) * rungsSide c w b (γ i) + θ * (κ i + κ (i + 1)) ∧ (1 + η / 4) * rungsSide c w b (γ i) + θ * (κ i + κ (i + 1)) ≤ θ * ((1 + η / 4) * rungsSide c lo b (γ i) + 1 * (κ i + κ (i + 1)))
      obtain ⟨-, r1, r2⟩ := sidew w hw b i (by have := x2.resolve_left (by simp); omega)
      have r3 := mul_le_mul_of_nonneg_left r1 (show 0 ≤ 1 + η / 4 by linarith)
      have r4 := mul_le_mul_of_nonneg_left r2 (show 0 ≤ 1 + η / 4 by linarith)
      constructor <;> linarith [k1 i, k1 (i + 1)]
  -- the plan of the contracted ladder
  let f' : ℕ → Bool := fun i => if i = 0 then a else f (γ (i - 1))
  have f0 : f' 0 = a := rfl
  have f1 : ∀ i, f' (i + 1) = f (γ i) := fun i => rfl
  have vside : ∀ b, ∀ j < M + 1, rungsSide c' lo' b j = val 1 κ lo (some b, j) := fun b j hj => fanWays_tab_side H' _ b hj
  have vrung : ∀ j ≤ M + 1, rungsRung c' lo' j = val 1 κ lo (none, j) := fun j hj => fanWays_tab_rung H' _ false hj
  have left : ∀ i < M, fanWaysMin Θ K c lo i ≤ (1 + η / 4) * rungsSide c lo (!f (γ i)) (γ i) := fun i hi =>
    (fanWays_min_le lo (hγ i hi).2.1.le (hγ i hi).2.2).trans (hx _ (hγ i hi).1).1
  have right : ∀ i < M, fanWaysMin Θ K c lo (i + 1) ≤ (1 + η / 4) * rungsSide c lo (!f (γ i)) (γ i) := fun i hi =>
    (fanWays_min_le lo (hγ i hi).2.1 (γ1 i hi)).trans (hx _ (hγ i hi).1).2
  have na : ∀ b : Bool, ¬ (!b) = b := fun b => by cases b <;> simp
  obtain ⟨W, hW⟩ := fanWays_long H' h1 h2 lo'0 (f := f') (fun j hj => by
      rw [vside _ j hj, vside _ j hj]
      rcases j with - | j
      · rw [f0]
        change (if a = a then 0 else fanWaysMin Θ K c lo 0) + 1 * (l + κ 0) ≤ (if (!a) = a then 0 else fanWaysMin Θ K c lo 0) + 1 * (l + κ 0)
        rw [ite_eq_left rfl, ite_eq_right (na a)]; linarith [mlo 0 (Nat.zero_le _)]
      · rw [f1]
        change (1 + η / 4) * rungsSide c lo (f (γ j)) (γ j) + 1 * (κ j + κ (j + 1)) ≤ (1 + η / 4) * rungsSide c lo (!f (γ j)) (γ j) + 1 * (κ j + κ (j + 1))
        exact add_le_add_left (mul_le_mul_of_nonneg_left (hs _ (hγ j (by omega)).1) (by linarith)) _) (fun i i1 i2 _ => by
      obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      rw [vrung _ i2.le, vside _ _ i2, vside _ _ (by omega), Nat.add_sub_cancel, f1]
      change fanWaysMin Θ K c lo i + 1 * κ i ≤ (1 + η / 4) * rungsSide c lo (!f (γ i)) (γ i) + 1 * (κ i + κ (i + 1)) ∧ fanWaysMin Θ K c lo i + 1 * κ i ≤ _
      refine ⟨by linarith [left i (by omega), κ0 (i + 1)], ?_⟩
      rcases i with - | i
      · rw [f0]
        change _ ≤ (if (!a) = a then 0 else fanWaysMin Θ K c lo 0) + 1 * (l + κ 0)
        rw [ite_eq_right (na a)]; linarith
      · rw [f1]
        change _ ≤ (1 + η / 4) * rungsSide c lo (!f (γ i)) (γ i) + 1 * (κ i + κ (i + 1))
        linarith [right i (by omega), κ0 i])
  rw [f0, ← hη] at hW
  -- it is followed in the true ladder
  obtain ⟨S, S1, S2, S3⟩ := fanWays_sweep (θ := θ) H hlo a (Nat.zero_le K) (Nat.zero_le K) fanWays_no_zero fanWays_no_zero
  have links_rung : ∀ (w w' : Sym2 V → ℝ) (b : Bool) (i : ℕ), (∀ (E : Sym2 V) y, (∃ z ≤ K, fanWaysNo Θ z = i ∧ y = c b z) → y ∈ E → w E = w' E) → ∀ z ≤ K, fanWaysNo Θ z = i → rungsRung c w z = rungsRung c w' z := fun w w' b i h z hz zi =>
    h s(c false z, c true z) (c b z) ⟨z, hz, zi, rfl⟩ (by cases b <;> simp)
  have hT : ∀ w w' x E, x ∈ E → (∀ E' y, N x y → y ∈ E' → w E' = w' E') → T w E = T w' E := by
    intro w w' x E hxE h
    -- the prices at a node are seen
    refine fanWays_tab_congr fun q hq hE => ?_
    obtain ⟨o, i⟩ := q
    obtain ⟨x1, x2⟩ := opposite_links.1 hq
    rcases o with - | b
    · rcases i with - | i
      · rfl
      · change fanWaysMin Θ K c w i + θ * κ i = fanWaysMin Θ K c w' i + θ * κ i
        obtain ⟨b, rfl⟩ : ∃ b, x = c' b (i + 1) := by
          rw [← hE] at hxE
          rcases Sym2.mem_iff.1 hxE with h | h
          exacts [⟨_, h⟩, ⟨_, h⟩]
        rw [fanWays_min_congr (links_rung w w' b i fun E y hy hE => h E y ((N1 b i (by omega) y).2 hy) hE)]
    · have x3 := x2.resolve_left (by simp)
      have hxE : x = c' b i ∨ x = c' b (i + 1) := by
        rw [← hE] at hxE
        exact Sym2.mem_iff.1 hxE
      rcases i with - | i
      · change (if b = a then 0 else fanWaysMin Θ K c w 0) + θ * (l + κ 0) = (if b = a then 0 else fanWaysMin Θ K c w' 0) + θ * (l + κ 0)
        rcases hxE with rfl | rfl
        · rw [fanWays_min_congr (links_rung w w' a 0 fun E y hy hE => h E y ((N0 b y).2 hy) hE)]
        · rw [fanWays_min_congr (links_rung w w' b 0 fun E y hy hE => h E y ((N1 b 0 (Nat.zero_le _) y).2 hy) hE)]
      · change (1 + η / 4) * rungsSide c w b (γ i) + _ = (1 + η / 4) * rungsSide c w' b (γ i) + _
        obtain ⟨g1, g2, g3⟩ := hγ i (by omega)
        have : rungsSide c w b (γ i) = rungsSide c w' b (γ i) := by
          rcases hxE with rfl | rfl
          · exact h _ (c b (γ i)) ((N1 b i (by omega) _).2 ⟨γ i, g2.le, g3, rfl⟩) (Sym2.mem_mk_left _ _)
          · exact h _ (c b (γ i + 1)) ((N1 b (i + 1) (by omega) _).2 ⟨γ i + 1, g2, γ1 i (by omega), rfl⟩) (Sym2.mem_mk_right _ _)
        rw [this]
  have hA : ∀ (ν : Sym2 V → ℝ) u v, BranchLink (rungsGraph (M + 1)) Finset.univ u v → ∃ l, LooksWay G B (π u) (π v) (π u :: l) ∧ (∀ y, N v y → y ∈ π u :: l) ∧
      ∀ w, ChordsOk G B lo θ w → (∀ E y, N u y → y ∈ E → w E = ν E) → walkWeight w (π u :: l) ≤ T w s(u, v) := by
    intro ν u v huv
    -- each link has a way
    have kl : 0 < θ * l := mul_pos t0 hl
    have kg : ∀ i, 0 ≤ θ * gs i := fun i => mul_nonneg t0.le (gs0 i)
    rcases (H'.link _ _).1 huv with ⟨b, i, hi, rfl, rfl⟩ | ⟨b, i, hi, h⟩
    · -- a rung
      rcases i with - | i
      · obtain ⟨Y, rfl⟩ := fanWays_head S1
        refine ⟨Y, by rw [π0, π0]; exact S1, fun y hy => ?_, fun w hw _ => ?_⟩
        · obtain ⟨z, z1, z2, rfl⟩ := (N0 _ y).1 hy
          rw [π0]; exact S3 z z1 z2
        · change _ ≤ fanWaysTab _ _ _ _
          rw [fanWays_tab_rung H' _ b hi, π0]
          change _ ≤ θ * (l + 10 * gs 0)
          linarith [S2 w hw, kg 0]
      · have hi : i ≤ M := by omega
        obtain ⟨r1, r2⟩ := hρ i hi
        obtain ⟨L, l1, l2, l3⟩ := fanWays_cross (θ := θ) H hlo ν b r1 r1 r2 r2
        obtain ⟨Y, rfl⟩ := fanWays_head l1
        refine ⟨Y, by rw [π1 _ i hi, π1 _ i hi]; exact l1, fun y hy => ?_, fun w hw hS => ?_⟩
        · obtain ⟨z, z1, z2, rfl⟩ := (N1 _ i hi y).1 hy
          rw [π1 _ i hi]; exact l3 z z1 z2
        · change _ ≤ fanWaysTab _ _ _ _
          rw [fanWays_tab_rung H' _ b (by omega), π1 _ i hi]
          change _ ≤ fanWaysMin Θ K c w i + θ * (10 * gs i)
          linarith [l2 w hw (links_rung w ν b i fun E y hy hE => hS E y ((N1 b i hi y).2 hy) hE), kg i]
    · rcases i with - | i
      · -- the links of the column in front
        by_cases hb : b = a
        · subst hb
          obtain ⟨Y, rfl⟩ := fanWays_head S1
          have e0 : c b (ρ 0) = c b 0 := by rw [ρz]
          have cost : ∀ w, ChordsOk G B lo θ w → walkWeight w (c b 0 :: Y) ≤ (if b = b then 0 else fanWaysMin Θ K c w 0) + θ * (l + 10 * gs 0) := fun w hw => by
            rw [ite_eq_left rfl]; linarith [S2 w hw, kg 0]
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨Y, by rw [π0, π1 _ 0 (Nat.zero_le _), e0]; exact S1, fun y hy => ?_, fun w hw _ => ?_⟩
            · obtain ⟨z, z1, z2, rfl⟩ := (N1 _ 0 (Nat.zero_le _) y).1 hy
              rw [π0]; exact S3 z z1 z2
            · change _ ≤ fanWaysTab _ _ _ _
              rw [fanWays_tab_side H' _ b hi, π0]; exact cost w hw
          · refine ⟨Y, by rw [π0, π1 _ 0 (Nat.zero_le _), e0]; exact S1, fun y hy => ?_, fun w hw _ => ?_⟩
            · obtain ⟨z, z1, z2, rfl⟩ := (N0 _ y).1 hy
              rw [π1 _ 0 (Nat.zero_le _), e0]; exact S3 z z1 z2
            · change _ ≤ fanWaysTab _ _ _ _
              rw [Sym2.eq_swap, fanWays_tab_side H' _ b hi, π1 _ 0 (Nat.zero_le _), e0]; exact cost w hw
        · obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
          have e0 : ∀ b, c b (ρ 0) = c b 0 := fun b => by rw [ρz]
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · obtain ⟨L, l1, l2, l3⟩ := fanWays_cross (θ := θ) H hlo ν a (Nat.zero_le K) (Nat.zero_le K) fanWays_no_zero fanWays_no_zero
            obtain ⟨Y, rfl⟩ := fanWays_head l1
            refine ⟨Y, by rw [π0, π1 _ 0 (Nat.zero_le _), e0]; exact l1, fun y hy => ?_, fun w hw hS => ?_⟩
            · obtain ⟨z, z1, z2, rfl⟩ := (N1 _ 0 (Nat.zero_le _) y).1 hy
              rw [π0]; exact l3 z z1 z2
            · change _ ≤ fanWaysTab _ _ _ _
              rw [fanWays_tab_side H' _ _ hi, π0]
              change _ ≤ (if (!a) = a then 0 else fanWaysMin Θ K c w 0) + θ * (l + 10 * gs 0)
              rw [ite_eq_right (na a)]
              linarith [l2 w hw (links_rung w ν a 0 fun E y hy hE => hS E y ((N0 _ y).2 hy) hE), kg 0]
          · obtain ⟨L, l1, l2, l3⟩ := fanWays_cross (θ := θ) H hlo ν (!a) (Nat.zero_le K) (Nat.zero_le K) fanWays_no_zero fanWays_no_zero
            rw [Bool.not_not] at l1 l3
            obtain ⟨Y, rfl⟩ := fanWays_head l1
            refine ⟨Y, by rw [π0, π1 _ 0 (Nat.zero_le _), e0]; exact l1, fun y hy => ?_, fun w hw hS => ?_⟩
            · obtain ⟨z, z1, z2, rfl⟩ := (N0 _ y).1 hy
              rw [π1 _ 0 (Nat.zero_le _), e0]; exact l3 z z1 z2
            · change _ ≤ fanWaysTab _ _ _ _
              rw [Sym2.eq_swap, fanWays_tab_side H' _ _ hi, π1 _ 0 (Nat.zero_le _), e0]
              change _ ≤ (if (!a) = a then 0 else fanWaysMin Θ K c w 0) + θ * (l + 10 * gs 0)
              rw [ite_eq_right (na a)]
              linarith [l2 w hw (links_rung w ν (!a) 0 fun E y hy hE => hS E y ((N1 _ 0 (Nat.zero_le _) y).2 hy) hE), kg 0]
      · -- a thick gap
        have hi' : i < M := by omega
        obtain ⟨g1, g2, g3⟩ := hγ i hi'
        obtain ⟨r1, r2⟩ := hρ i hi'.le
        obtain ⟨q1, q2⟩ := hρ (i + 1) hi'
        obtain ⟨⟨L, l1, l2, l3⟩, L', l1', l2', l3'⟩ := fanWays_over (θ := θ) H hlo b g1 g2 r1 q1 (r2.trans g3.symm) (by rw [q2, g3])
        rw [g3] at l2 l3 l2' l3'
        have grow : ∀ w, ChordsOk G B lo θ w → rungsSide c w b (γ i) + 3 * (θ * gs i) + 3 * (θ * gs (i + 1)) ≤ (1 + η / 4) * rungsSide c w b (γ i) + θ * (10 * gs i + 10 * gs (i + 1)) := fun w hw => by
          obtain ⟨p1, p2, -⟩ := sidew w hw b i hi'
          have := mul_pos η0 (p1.trans_le p2)
          linarith [kg i, kg (i + 1)]
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨Y, rfl⟩ := fanWays_head l1
          refine ⟨Y, by rw [π1 _ i hi'.le, π1 _ (i + 1) hi']; exact l1, fun y hy => ?_, fun w hw _ => ?_⟩
          · obtain ⟨z, z1, z2, rfl⟩ := (N1 _ (i + 1) hi' y).1 hy
            rw [π1 _ i hi'.le]; exact l3 z z1 z2
          · change _ ≤ fanWaysTab _ _ _ _
            rw [fanWays_tab_side H' _ b hi, π1 _ i hi'.le]; exact (l2 w hw).trans (grow w hw)
        · obtain ⟨Y, rfl⟩ := fanWays_head l1'
          refine ⟨Y, by rw [π1 _ i hi'.le, π1 _ (i + 1) hi']; exact l1', fun y hy => ?_, fun w hw _ => ?_⟩
          · obtain ⟨z, z1, z2, rfl⟩ := (N1 _ i hi'.le y).1 hy
            rw [π1 _ (i + 1) hi']; exact l3' z z1 z2
          · change _ ≤ fanWaysTab _ _ _ _
            rw [Sym2.eq_swap, fanWays_tab_side H' _ b hi, π1 _ (i + 1) hi']; exact (l2' w hw).trans (grow w hw)
  obtain ⟨J, j1, j2, j3, j4⟩ := fanWays_follow (π := π) (N := N) (Ok := ChordsOk G B lo θ) (T := T) hW.online hW.tour (q := c a 0) (S := S) (by rw [π0]; exact S1) (fun y hy => by
      obtain ⟨z, z1, z2, rfl⟩ := (N0 a y).1 hy; exact S3 z z1 z2) hT hA
  refine ⟨J, j1, fun w => ?_, fun w hw Z hZ => ?_⟩
  · have := j2 w
    rw [π0] at this
    refine this.tour fun v hv => ?_
    obtain ⟨b, z, hz, rfl⟩ := (H.mem v).1 hv
    exact j3 w (c' b (fanWaysNo Θ z + 1)) (Finset.mem_univ _) _ ((N1 b _ (no_le z hz) _).2 ⟨z, hz, rfl, rfl⟩)
  -- the price: a true walk in the contracted ladder
  have hw0 : ∀ x y, BranchLink G B x y → 0 < w s(x, y) := fun x y h => (hlo x y h).trans_le (hw x y h).1
  set ψ := fanWaysTab (M + 1) c' (val θ (fun _ => 0) w) with hψ
  have ψ0 : ∀ x y, BranchLink (rungsGraph (M + 1)) Finset.univ x y → 0 < ψ s(x, y) := fun x y h => by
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
  let p : V → Fin (2 * (M + 1 + 1)) := fun v => c' (cr v).1 (fanWaysNo Θ (cr v).2 + 1)
  have hp : ∀ b, ∀ i ≤ K, p (c b i) = c' b (fanWaysNo Θ i + 1) := fun b i hi => by change c' _ _ = _; rw [hcr b i hi]
  obtain ⟨Z₀, rfl⟩ := fanWays_head (looks_way hZ)
  have mapped : ∀ b, ∀ j < K, (p (c b j) = p (c b (j + 1)) ∧ 0 ≤ (1 + η / 4) * rungsSide c w b j + 0 * rungsSide c w b j) ∨ (BranchLink (rungsGraph (M + 1)) Finset.univ (p (c b j)) (p (c b (j + 1))) ∧ ψ s(p (c b j), p (c b (j + 1))) ≤ (1 + η / 4) * rungsSide c w b j + 0 * rungsSide c w b j) := fun b j hj => by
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
  obtain ⟨Z₁, z1, z2, z3⟩ := fanWays_map (p := p) (w := fun E => (1 + η / 4) * w E + 0 * w E) (w' := ψ) (G' := rungsGraph (M + 1)) (B' := Finset.univ) (fun _ _ => Finset.mem_univ _) (fun u v huv => by
      rcases (H.link _ _).1 huv with ⟨b, i, hi, rfl, rfl⟩ | ⟨b, i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · right
        have hi' := no_le i hi
        rw [hp b i hi, hp (!b) i hi]
        refine ⟨H'.rung b (by omega), ?_⟩
        rw [hψ, fanWays_tab_rung H' _ b (by omega), rungs_rung w b i]
        change fanWaysMin Θ K c w (fanWaysNo Θ i) + θ * 0 ≤ _
        have q0 : 0 < rungsRung c w i := hw0 _ _ (H.rung false hi)
        have := mul_pos η0 q0
        linarith [fanWays_min_le (Θ := Θ) (c := c) w hi rfl]
      · exact mapped b i hi
      · rcases mapped b i hi with ⟨m1, m2⟩ | ⟨m1, m2⟩
        · exact Or.inl ⟨m1.symm, by rw [Sym2.eq_swap]; exact m2⟩
        · exact Or.inr ⟨looks_symm m1, by rw [Sym2.eq_swap (a := p _), Sym2.eq_swap (a := c b (i + 1))]; exact m2⟩) Z₀ (c a 0) (looks_way hZ)
  rw [hp a 0 (Nat.zero_le _), fanWays_no_zero] at z1 z2 z3
  rw [fanLadders_lin] at z2
  have hr := H'.rung a (Nat.zero_le (M + 1))
  have hs0 := H'.side a (Nat.succ_pos M)
  have v0 : LooksWay (rungsGraph (M + 1)) Finset.univ (c' a 0) (c' a 1) (c' a 0 :: [c' (!a) 0, c' a 0, c' a 1]) := ⟨rfl, rfl, List.isChain_cons_cons.2 ⟨hr, List.isChain_cons_cons.2 ⟨looks_symm hr, List.isChain_cons_cons.2 ⟨hs0, List.isChain_singleton _⟩⟩⟩, fun _ _ => Finset.mem_univ _⟩
  have v2 : LooksWay (rungsGraph (M + 1)) Finset.univ (c' a 1) (c' a 0) (c' a 1 :: [c' a 0]) := ⟨rfl, rfl, List.isChain_cons_cons.2 ⟨looks_symm hs0, List.isChain_singleton _⟩, fun _ _ => Finset.mem_univ _⟩
  obtain ⟨y1, y2⟩ := fanHubs_glue z1 v2
  obtain ⟨x1, x2⟩ := fanHubs_glue v0 y1
  have full := x1.tour fun v _ => by
    obtain ⟨b, i, hi, rfl⟩ := (H'.mem v).1 (Finset.mem_univ v)
    rcases i with - | i
    · by_cases hb : b = a
      · rw [hb]; simp
      · obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
        simp
    · obtain ⟨r1, r2⟩ := hρ i (by omega)
      have h := z3 (c b (ρ i)) ((hZ.mem _).2 (H.node b r1))
      rw [hp b _ r1, r2] at h
      rcases List.mem_cons.1 h with h | h
      · rw [h]; simp
      · simp only [List.mem_cons, List.mem_append]; tauto
  obtain ⟨P, hP, hmin⟩ := chords_shortest ⟨_, full⟩ ψ0
  have c1 := hmin _ full
  have e1 : ψ s(c' a 0, c' (!a) 0) = θ * (l + 0) := by rw [hψ]; exact fanWays_tab_rung H' _ a (Nat.zero_le _)
  have e2 : ψ s(c' a 0, c' a 1) = 0 + θ * (l + 0) := by
    rw [hψ, fanWays_tab_side H' _ a (Nat.succ_pos M)]
    change (if a = a then 0 else _) + θ * (l + 0) = _
    rw [ite_eq_left rfl]
  have e3 : walkWeight ψ (c' a 0 :: [c' (!a) 0, c' a 0, c' a 1]) = 3 * (θ * l) := by
    change ψ s(c' a 0, c' (!a) 0) + (ψ s(c' (!a) 0, c' a 0) + (ψ s(c' a 0, c' a 1) + 0)) = _
    rw [Sym2.eq_swap (a := c' (!a) 0), e1, e2]; ring
  have e4 : walkWeight ψ (c' a 1 :: [c' a 0]) = θ * l := by
    change ψ s(c' a 1, c' a 0) + 0 = _
    rw [Sym2.eq_swap, e2]; ring
  rw [x2, y2, e3, e4] at c1
  -- the part for the walks inside the groups
  have e5 : T w = fun E => 1 * ψ E + θ * fanWaysTab (M + 1) c' (fanWaysPart κ) E := funext fun E => by
    change fanWaysTab _ _ _ E = _
    rw [hψ]
    unfold fanWaysTab
    split_ifs with h
    · obtain ⟨o, i⟩ := h.choose
      rcases o with - | b <;> rcases i with - | i
      · change θ * (l + κ 0) = 1 * (θ * (l + 0)) + θ * κ 0; ring
      · change _ + θ * κ i = 1 * (_ + θ * 0) + θ * κ i; ring
      · change _ + θ * (l + κ 0) = 1 * (_ + θ * (l + 0)) + θ * κ 0; ring
      · change _ + θ * (κ i + κ (i + 1)) = 1 * (_ + θ * (0 + 0)) + θ * (κ i + κ (i + 1)); ring
    · ring
  set Γ := ∑ j ∈ Finset.range K \ Θ, rungsBoth c lo j with hΓ
  have sumg : ∑ i ∈ Finset.range (M + 1), gs i = Γ := by
    rw [hΓ, hgs]
    unfold fanWaysIn
    exact Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_range.2 (Nat.lt_succ_of_le (no_le j (Finset.mem_range.1 (Finset.mem_sdiff.1 hj).1).le))) _
  have sumκ : ∑ i ∈ Finset.range (M + 1), κ i = 10 * Γ := by rw [hκ, ← Finset.mul_sum, sumg]
  have gΓ : gs 0 ≤ Γ := by rw [← sumg]; exact Finset.single_le_sum (fun i _ => gs0 i) (Finset.mem_range.2 (Nat.succ_pos M))
  have part : walkWeight (fanWaysTab (M + 1) c' (fanWaysPart κ)) P ≤ 160 * Γ := by
    have two := fanLadders_two H' ψ0 hP hmin
    have two' : ∀ x ∈ oppositeLinks (M + 1), (longRungsUse c' P x : ℝ) ≤ 2 := fun x hx => by exact_mod_cast two x hx
    have pp : ∀ x, 0 ≤ fanWaysPart κ x := fun x => by
      obtain ⟨o, i⟩ := x
      rcases o with - | b <;> rcases i with - | i
      · exact κ0 0
      · exact κ0 i
      · exact κ0 0
      · exact add_nonneg (κ0 i) (κ0 (i + 1))
    rw [longRungs_weight H' _ hP]
    have b1 : ∑ i ∈ Finset.range (M + 1 + 1), (longRungsUse c' P (none, i) : ℝ) * rungsRung c' (fanWaysTab (M + 1) c' (fanWaysPart κ)) i ≤ ∑ i ∈ Finset.range (M + 1 + 1), 2 * fanWaysPart κ (none, i) := Finset.sum_le_sum fun i hi => by
      have hi := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [show rungsRung c' (fanWaysTab (M + 1) c' (fanWaysPart κ)) i = fanWaysPart κ (none, i) from fanWays_tab_rung H' _ false hi]
      exact mul_le_mul_of_nonneg_right (two' _ (opposite_links.2 ⟨hi, Or.inl rfl⟩)) (pp _)
    have b2 : ∑ i ∈ Finset.range (M + 1), ((longRungsUse c' P (some false, i) : ℝ) * rungsSide c' (fanWaysTab (M + 1) c' (fanWaysPart κ)) false i + (longRungsUse c' P (some true, i) : ℝ) * rungsSide c' (fanWaysTab (M + 1) c' (fanWaysPart κ)) true i) ≤
        ∑ i ∈ Finset.range (M + 1), 4 * fanWaysPart κ (some false, i) := Finset.sum_le_sum fun i hi => by
      have hi := Finset.mem_range.1 hi
      have q : ∀ b, (longRungsUse c' P (some b, i) : ℝ) * rungsSide c' (fanWaysTab (M + 1) c' (fanWaysPart κ)) b i ≤ 2 * fanWaysPart κ (some b, i) := fun b => by
        rw [show rungsSide c' (fanWaysTab (M + 1) c' (fanWaysPart κ)) b i = fanWaysPart κ (some b, i) from fanWays_tab_side H' _ b hi]
        exact mul_le_mul_of_nonneg_right (two' _ (opposite_links.2 ⟨hi.le, Or.inr hi⟩)) (pp _)
      have e : fanWaysPart κ (some true, i) = fanWaysPart κ (some false, i) := by cases i <;> rfl
      linarith [q false, e ▸ q true]
    have b3 : ∑ i ∈ Finset.range (M + 1 + 1), 2 * fanWaysPart κ (none, i) = 2 * (10 * Γ) + 2 * κ 0 := by
      rw [Finset.sum_range_succ', ← sumκ, Finset.mul_sum]; rfl
    have b4 : ∑ i ∈ Finset.range (M + 1), 4 * fanWaysPart κ (some false, i) ≤ 4 * (20 * Γ) + 4 * κ 0 := by
      rw [Finset.sum_range_succ']
      refine add_le_add ?_ le_rfl
      change ∑ i ∈ Finset.range M, 4 * (κ i + κ (i + 1)) ≤ _
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have d1 := Finset.sum_range_succ κ M
      have d2 := Finset.sum_range_succ' κ M
      linarith [κ0 0, κ0 M]
    have : κ 0 ≤ 10 * Γ := mul_le_mul_of_nonneg_left gΓ (by norm_num)
    linarith
  have a1 := j4 w hw
  have a2 := hW.cost (T w) (Tok w hw) P hP
  have a3 : walkWeight (T w) P = 1 * walkWeight ψ P + θ * walkWeight (fanWaysTab (M + 1) c' (fanWaysPart κ)) P := by rw [e5, fanLadders_lin]
  have Γ0 : 0 ≤ Γ := (gs0 0).trans gΓ
  have X0 := fanLadders_nonneg hw0 hZ.chain
  set X := walkWeight w (c a 0 :: Z₀) with hX
  have a4 := mul_le_mul_of_nonneg_left part t0.le
  have a5 : walkWeight (T w) P ≤ (1 + η / 4) * X + 4 * (θ * l) + 160 * (θ * Γ) := by linarith
  have a6 := mul_le_mul_of_nonneg_left a5 (show 0 ≤ θ - η by linarith)
  have b1 := mul_le_mul_of_nonneg_right h2 hl.le
  have b2 := mul_le_mul_of_nonneg_right h2 Γ0
  have b3 : (θ - η) * (4 * (θ * l) + 160 * (θ * Γ)) ≤ 2 * (4 * (2 * l) + 160 * (2 * Γ)) := by
    have c1 : 0 ≤ 4 * (θ * l) + 160 * (θ * Γ) := by
      have := mul_pos t0 hl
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
  have b7 : (θ - η) * ((1 + η / 4) * X + 4 * (θ * l) + 160 * (θ * Γ)) = (θ - η) * ((1 + η / 4) * X) + (θ - η) * (4 * (θ * l) + 160 * (θ * Γ)) := by ring
  linarith

end Collapse

/-! ## All ladders with both ends on the short side before the first change -/

section All

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo d : Sym2 V → ℝ} {θ : ℝ}

omit [DecidableEq V] in
/-- If each link is a shortest way, no rung is longer than a detour. -/
theorem fanWays_metric_rungs (H : RungsLadder G B K c) (hd : ∀ x y, BranchLink G B x y → ∀ l, LooksWay G B x y l → d s(x, y) ≤ walkWeight d l) : FanWaysMetric K c d := by
  intro i j hij hj
  obtain ⟨p, p1, p2, p3, -⟩ := fanLadders_leg H false hij hj
  obtain ⟨q, q1, q2, q3, -⟩ := fanLadders_leg H true hij hj
  have r1 : ∀ {k}, k ≤ K → LooksWay G B (c false k) (c true k) [c false k, c true k] := fun {k} hk => by
    have hr := H.rung false hk
    exact ⟨rfl, rfl, List.isChain_cons_cons.2 ⟨hr, List.isChain_singleton _⟩, fun v hv => by
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hr.2.1
      · rw [List.mem_singleton.1 hv]; exact hr.2.2⟩
  have e1 : ∀ k, walkWeight d [c false k, c true k] = rungsRung c d k := fun k => add_zero _
  have e2 : ∑ k ∈ Finset.Ico i j, rungsBoth c d k = ∑ k ∈ Finset.Ico i j, rungsSide c d false k + ∑ k ∈ Finset.Ico i j, rungsSide c d true k := Finset.sum_add_distrib
  constructor
  · have h := hd _ _ (H.rung false (hij.trans hj)) _ ((p1.glue (r1 hj)).glue q2)
    rw [looks_glue_weight d (p1.glue (r1 hj)).last q2.head, looks_glue_weight d p1.last (r1 hj).head, e1, looks_reverse, p3, q3] at h
    change rungsRung c d i ≤ _ at h
    linarith
  · have h := hd _ _ (H.rung false hj) _ ((p2.glue (r1 (hij.trans hj))).glue q1)
    rw [looks_glue_weight d (p2.glue (r1 (hij.trans hj))).last q1.head, looks_glue_weight d p2.last (r1 (hij.trans hj)).head, e1, looks_reverse, p3, q3] at h
    change rungsRung c d j ≤ _ at h
    linarith

omit [DecidableEq V] in
/-- **The short side stays the short side** if each link gets the price of a shortest way: a way over a gap uses one of its links. -/
theorem fanWays_metric_short (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hd : ∀ u v, BranchLink G B u v → (∃ l, LooksWay G B u v (u :: l) ∧ walkWeight lo (u :: l) = d s(u, v)) ∧ ∀ l, LooksWay G B u v l → d s(u, v) ≤ walkWeight lo l)
    (h1 : ∀ x y, BranchLink G B x y → d s(x, y) ≤ lo s(x, y)) {a : Bool} {j : ℕ} (hj : j < K) (h : rungsSide c lo a j ≤ rungsSide c lo (!a) j) : rungsSide c d a j ≤ rungsSide c d (!a) j := by
  obtain ⟨⟨l, l1, l2⟩, -⟩ := hd _ _ (H.side (!a) hj)
  obtain ⟨m, n, -, m2, -, m4⟩ := fanStates_count H _ (!a, j) (!a, j + 1) hj.le hj l1
  have hused : ∃ b, m b j ≠ 0 := by
    by_contra hc
    push Not at hc
    have := m4 (fun _ k => k ≤ j) ⟨fun b k hk => ⟨fun h => by
      rcases Nat.lt_or_ge k j with h' | h'
      · exact h'
      · exact absurd (by rw [show k = j by omega]; exact hc b) hk, fun h => by omega⟩, fun _ _ => Iff.rfl⟩ le_rfl (!a) (j + 1) hj (List.mem_of_getLast? l1.last)
    omega
  obtain ⟨b, hb⟩ := hused
  have h3 := fanWays_part (m := m) (n := n) H (fun x y h => (hlo x y h).le) (fun _ => b) (A := {j}) (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hj))
  rw [Finset.sum_singleton, ite_eq_right hb, m2, l2] at h3
  change _ ≤ rungsSide c d (!a) j at h3
  have h4 : rungsSide c d a j ≤ rungsSide c lo a j := h1 _ _ (H.side a hj)
  have h5 : rungsSide c lo a j ≤ rungsSide c lo b j := by
    by_cases hba : b = a
    · rw [hba]
    · rwa [show b = !a by cases a <;> cases b <;> simp_all]
  linarith

/-- **The plan, if each link is a shortest way.** -/
theorem fanWays_plan_metric [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hM : FanWaysMetric K c lo) (a : Bool) {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K)
    (h0 : ∀ j, j < i ∨ j < k → rungsSide c lo a j ≤ rungsSide c lo (!a) j) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c a i) (c a k) (θ - 1 / 10 ^ 1000) W := by
  have side : ∀ b, ∀ j < K, 0 < rungsSide c lo b j := fun b j hj => hlo _ _ (H.side b hj)
  have rung : ∀ j ≤ K, 0 < rungsRung c lo j := fun j hj => hlo _ _ (H.rung false hj)
  have t0 : 0 ≤ θ := by linarith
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
  -- the ends are joined to column `0` by short links
  have leg : ∀ i ≤ K, (∀ j < i, rungsSide c lo a j ≤ rungsSide c lo (!a) j) → ∃ l, LooksWay G B (c a 0) (c a i) l ∧ LooksWay G B (c a i) (c a 0) l.reverse ∧ walkWeight lo l ≤ M := fun i hi h => by
    obtain ⟨l, l1, l2, l3, -⟩ := fanLadders_leg H a (Nat.zero_le i) hi
    refine ⟨l, l1, l2, ?_⟩
    rw [l3, hMd, ← Finset.range_eq_Ico]
    refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi) fun j hj _ => (min0 j (Finset.mem_range.1 hj)).le)
    have := h j (Finset.mem_range.1 hj)
    exact le_min (by cases a <;> first | exact le_rfl | exact this) (by cases a <;> first | exact le_rfl | exact this)
  obtain ⟨p, p1, p2, p3⟩ := leg i hi fun j hj => h0 j (Or.inl hj)
  obtain ⟨q, q1, q2, q3⟩ := leg k hk fun j hj => h0 j (Or.inr hj)
  have dbl : ∀ w, ChordsOk G B lo θ w → ∀ {x y l}, LooksWay G B x y l → walkWeight lo l ≤ M → 0 ≤ walkWeight w l ∧ walkWeight w l ≤ 2 * M := fun w hw {x y l} hl hm =>
    ⟨fanLadders_nonneg (fun a b h => (hlo a b h).trans_le (hw a b h).1) hl.chain, (walkWeight_le_mul (fun a b h => (hw a b h).2) l hl.chain).trans ((mul_le_mul_of_nonneg_left hm t0).trans (mul_le_mul_of_nonneg_right h2 M0))⟩
  have wrap : ∀ J, ModesOnline J → (∀ w, ModesTour G B (c a 0) (c a 0) (J w)) → ∃ J', ModesOnline J' ∧ (∀ w, ModesTour G B (c a i) (c a k) (J' w)) ∧ ∀ w, walkWeight w (J' w) = walkWeight w p + walkWeight w (J w) + walkWeight w q := fun J o1 w1 => by
    obtain ⟨J₁, o2, w2, c2, m2⟩ := fanGate_then (modes_online_const p.reverse) (fun _ => p2) o1 fun w => looks_way (w1 w)
    obtain ⟨J₂, o3, w3, c3, m3⟩ := fanGate_then o2 w2 (modes_online_const q) fun _ => q1
    refine ⟨J₂, o3, fun w => (w3 w).tour fun v hv => (m3 w _).2 (Or.inl ((m2 w _).2 (Or.inr (((w1 w).mem v).2 hv)))), fun w => ?_⟩
    rw [c3, c2, looks_reverse]
  have close : ∀ Z, ModesTour G B (c a i) (c a k) Z → ∃ Z', ModesTour G B (c a 0) (c a 0) Z' ∧ ∀ w, walkWeight w Z' = walkWeight w p + walkWeight w Z + walkWeight w q := fun Z hZ => by
    have r1 := (looks_way hZ).glue q2
    refine ⟨_, (p1.glue r1).tour fun v hv => (looks_glue_mem p1.last r1.head v).2 (Or.inr ((looks_glue_mem hZ.last q2.head v).2 (Or.inl ((hZ.mem v).2 hv)))), fun w => ?_⟩
    rw [looks_glue_weight w p1.last r1.head, looks_glue_weight w hZ.last q2.head, looks_reverse]; ring
  -- the thin gaps
  classical
  set A := (Finset.range K).filter fun j => (1 + η / 4) * rungsSide c lo (!f j) j ≤ rungsRung c lo j + rungsRung c lo (j + 1) with hA
  have hAK : A ⊆ Finset.range K := Finset.filter_subset _ _
  set L := ∑ j ∈ A, rungsSide c lo (!f j) j with hL
  have L0 : 0 ≤ L := Finset.sum_nonneg fun j hj => (side _ j (Finset.mem_range.1 (hAK hj))).le
  obtain ⟨P, hP, hmin, gain⟩ := fanWays_thin H h1 h2 hlo hM a (l := fun j => !f j) hAK (δ := η / 4) (by linarith) (by linarith) fun j hj => by
    have := side (!(!f j)) j (Finset.mem_range.1 (hAK hj))
    linarith [(Finset.mem_filter.1 hj).2]
  set X := walkWeight lo P with hX
  have X0 : 0 < X := by
    obtain ⟨Y, hY⟩ := fanWays_head (looks_way hP)
    have hm := (hP.mem _).2 (H.node (!a) (Nat.zero_le K))
    have hc := hP.chain
    rw [hX]
    rw [hY] at hm hc ⊢
    cases Y with
    | nil =>
      have := (H.inj _ _ _ _ (Nat.zero_le K) (Nat.zero_le K) (List.mem_singleton.1 hm)).1
      revert this; cases a <;> simp
    | cons x Y =>
      have hc := List.isChain_cons_cons.1 hc
      exact add_pos_of_pos_of_nonneg (hlo _ _ hc.1) (fanLadders_nonneg hlo hc.2)
  obtain ⟨Q, -, hQ, hQw⟩ := wrap _ (modes_online_const P) fun _ => hP
  have hQ := hQ lo
  have hQw := hQw lo
  rw [← hX] at hQw
  have big : ∀ {C : ℝ}, 1 ≤ C → C ≤ 10 ^ 980 → θ - 1 / (2 * C) ≤ θ - 1 / 10 ^ 1000 := fun {C} c1 c2 => sub_le_sub_left (one_div_le_one_div_of_le (by linarith) (by
    refine (mul_le_mul_of_nonneg_left c2 (by norm_num)).trans ?_
    rw [show (10 : ℝ) ^ 1000 = 10 ^ 20 * 10 ^ 980 from by rw [← pow_add]]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity))) θ
  by_cases c1 : X / 10 ^ 794 < M
  · -- the short links are not light
    refine fanWays_mono hlo (big (one_le_pow₀ (by norm_num)) le_rfl) (fanWays_of_gain (C := 10 ^ 980) h2 (by linarith) hlo (one_le_pow₀ (by norm_num)) hQ (γ := M / (3 * 10 ^ 175)) ?_ (fanSides_gain H h1 h2 hlo (H.node a hi) (H.node a hk)))
    rw [div_lt_iff₀ (by positivity)] at c1
    have e : (10 : ℝ) ^ 980 * (M / (3 * 10 ^ 175)) = M * 10 ^ 794 * (10 ^ 11 / 3) := by
      rw [show (10 : ℝ) ^ 980 = 10 ^ 794 * 10 ^ 11 * 10 ^ 175 from by rw [← pow_add, ← pow_add]]
      field_simp
    have h3 : M ≤ M * 10 ^ 794 := le_mul_of_one_le_right M0 (one_le_pow₀ (by norm_num))
    rw [e, hQw]
    generalize M * 10 ^ 794 = u at c1 h3
    linarith
  have c1 := not_lt.1 c1
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = X / 10 ^ 791 := ⟨_, rfl⟩
  have Y0 : 0 < Y := by rw [hYd]; positivity
  have y1 : X / 10 ^ 794 = Y / 1000 := by rw [hYd, div_div, show (1000 : ℝ) = 10 ^ 3 by norm_num, ← pow_add]
  have y2 : Y ≤ X / 10 ^ 398 / 10 ^ 5 := by
    rw [hYd, div_div, ← pow_add]
    exact div_le_div_of_nonneg_left X0.le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have y3 : X / 10 ^ 398 = η * X / 10 ^ 5 := by
    rw [hη, show (10 : ℝ) ^ 398 = 10 ^ 393 * 10 ^ 5 from by rw [← pow_add]]; field_simp
  have y4 : η * X ≤ X := by have := mul_le_mul_of_nonneg_right η1 X0.le; linarith
  rw [y1] at c1
  have y5 : Y ≤ η * X / 10 ^ 5 / 10 ^ 5 := by rwa [y3] at y2
  clear y1 y2
  by_cases c2 : X / 10 ^ 398 < L
  · -- the thin gaps are not light
    refine fanWays_mono hlo (big (C := 10 ^ 793) (one_le_pow₀ (by norm_num)) (pow_le_pow_right₀ (by norm_num) (by norm_num))) (fanWays_of_gain (C := 10 ^ 793) h2 (by linarith) hlo (one_le_pow₀ (by norm_num)) hQ (γ := Y / 10) ?_ ?_)
    · have : (10 : ℝ) ^ 793 * (Y / 10) = 10 * X := by
        rw [hYd, show (10 : ℝ) ^ 793 = 10 ^ 791 * 100 from by rw [show (793 : ℕ) = 791 + 2 from rfl, pow_add]; norm_num]; field_simp; norm_num
      rw [this, hQw]
      clear c2 y3 this hη hYd hf hmin gain
      linarith
    · obtain ⟨J', j1, j2, j3⟩ := wrap _ (modes_online_const P) fun _ => hP
      refine ⟨J', j1, j2, fun w hw Z hZ => ?_⟩
      obtain ⟨Z', z1, z2⟩ := close Z hZ
      have a1 := gain w hw Z' z1
      obtain ⟨b1, b2⟩ := dbl w hw p1 p3
      obtain ⟨b3, b4⟩ := dbl w hw q1 q3
      have a2 := mul_le_mul_of_nonneg_right h2 (add_nonneg b1 b3)
      have a3 : Y / 4 ≤ η / 4 * L := by
        have := mul_le_mul_of_nonneg_left c2.le η0.le
        have e : η * (X / 10 ^ 398) = Y := by
          rw [hη, hYd, show (10 : ℝ) ^ 791 = 10 ^ 393 * 10 ^ 398 from by rw [← pow_add]]; field_simp
        rw [e] at this; linarith
      rw [j3]
      rw [z2] at a1
      clear c2 y3
      linarith
  · -- both are light
    have c2 := not_lt.1 c2
    rw [y3] at c2
    clear y3
    obtain ⟨J, j1, j2, j3⟩ := fanWays_collapse (Θ := Finset.range K \ A) H h1 h2 hlo a f hη (fun j _ => (hf j).1) (fun j hj => by
      obtain ⟨m1, m2⟩ := Finset.mem_sdiff.1 hj
      have hjK := Finset.mem_range.1 m1
      have : ¬ (1 + η / 4) * rungsSide c lo (!f j) j ≤ rungsRung c lo j + rungsRung c lo (j + 1) := fun h => m2 (Finset.mem_filter.2 ⟨m1, h⟩)
      constructor <;> linarith [rung j hjK.le, rung (j + 1) hjK]) (l := Y) Y0
    obtain ⟨J', o1, o2, o3⟩ := wrap J j1 j2
    refine fanWays_mono (β := θ - η / 4) hlo (sub_le_sub_left ?_ θ) ⟨J', o1, o2, fun w hw Z hZ => ?_⟩
    · rw [hη, div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [show (10 : ℝ) ^ 1000 = 10 ^ 393 * 10 ^ 607 from by rw [← pow_add]]
      exact mul_le_mul_of_nonneg_left ((show (4 : ℝ) ≤ 10 ^ 1 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) (by positivity)
    obtain ⟨Z', z1, z2⟩ := close Z hZ
    have a1 := j3 w hw Z' z1
    obtain ⟨b1, b2⟩ := dbl w hw p1 p3
    obtain ⟨b3, b4⟩ := dbl w hw q1 q3
    have a2 : ∑ j ∈ Finset.range K \ (Finset.range K \ A), rungsBoth c lo j ≤ M + L := by
      rw [Finset.sdiff_sdiff_eq_self hAK, Finset.sum_congr rfl fun j _ => show rungsBoth c lo j = fanTwoGatesMin c lo j + rungsSide c lo (!f j) j by
        rw [← (hf j).2]; unfold rungsBoth; cases f j; exacts [rfl, add_comm _ _], Finset.sum_add_distrib]
      exact add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg hAK fun j hj _ => (min0 j (Finset.mem_range.1 hj)).le) _
    have a3 := hmin Z' z1
    have a4 := walkWeight_le_mul (c := 1) (f := lo) (g := w) (fun a b (h : BranchLink G B a b) => by rw [one_mul]; exact (hw a b h).1) Z hZ.chain
    rw [z2] at a1 a3
    have a5 : X / 2 ≤ walkWeight w Z := by linarith
    have a6 := mul_le_mul_of_nonneg_left a5 η0.le
    have a7 := mul_le_mul_of_nonneg_right (show θ - η / 2 ≤ 2 by linarith) (add_nonneg b1 b3)
    rw [o3]
    clear hη
    linarith

/-- **The plan for all ladders** with both ends on the short side before the first change. -/
theorem fanWays_plan [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (a : Bool) {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K)
    (h0 : ∀ j, j < i ∨ j < k → rungsSide c lo a j ≤ rungsSide c lo (!a) j) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c a i) (c a k) (θ - 1 / 10 ^ 1000) W := by
  obtain ⟨d, hd⟩ := fanWays_closure hlo
  obtain ⟨d0, d1, d2⟩ := fanWays_closed hlo hd
  have : (1 : ℝ) / 10 ^ 1000 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  exact fanWays_metric hlo hd (by linarith) (sub_nonneg.2 (this.trans (by linarith))) (H.node a hi) (fanWays_plan_metric H h1 h2 d0 (fanWays_metric_rungs H d2) a hi hk fun j hj => fanWays_metric_short H hlo hd d1 (by omega) (h0 j hj))

end All

section Ratio

variable {I : Instance} {K : ℕ}

/-- **All ladders with both ends on the short side before the first change**: the ratio is at most `min(ϑ, 2) - 10⁻¹⁰⁰⁰`.  `s` and `t` lie on the side `a`, and in the gaps before them the link on this side is the shorter one, by any factor.
Nothing is asked of the other gaps, the rungs, the long links or the number of changes. -/
theorem fanWays_ratio {c : Bool → ℕ → Fin I.known.n} (H : RungsLadder I.known.G Finset.univ K c) (a : Bool) {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K) (h0 : ∀ j, j < i ∨ j < k → rungsSide c I.known.lo a j ≤ rungsSide c I.known.lo (!a) j)
    (hg : I.known.s = c a i) (he : I.known.t = c a k) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 10 ^ 1000)) I ≤ min I.known.vartheta 2 - 1 / 10 ^ 1000 := by
  have h3 : (1 : ℝ) / 10 ^ 1000 < 1 := by
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ (by norm_num) (by decide)
  refine fanManyGates_rule h2 h3 ?_
  rw [hg, he]
  exact fanWays_plan H h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) a hi hk h0

/-- **The same ladders read from right to left**: both ends on the short side behind the last change. -/
theorem fanWays_ratio_back {c : Bool → ℕ → Fin I.known.n} (H : RungsLadder I.known.G Finset.univ K c) (a : Bool) {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K) (h0 : ∀ j < K, i ≤ j ∨ k ≤ j → rungsSide c I.known.lo a j ≤ rungsSide c I.known.lo (!a) j)
    (hg : I.known.s = c a i) (he : I.known.t = c a k) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 10 ^ 1000)) I ≤ min I.known.vartheta 2 - 1 / 10 ^ 1000 := by
  refine fanWays_ratio H.turn a (i := K - i) (k := K - k) (Nat.sub_le _ _) (Nat.sub_le _ _) (fun j hj => ?_) (by rw [hg, show K - (K - i) = i by omega]) (by rw [he, show K - (K - k) = k by omega]) h1 h2
  have e : ∀ b, rungsSide (fun a i => c a (K - i)) I.known.lo b j = rungsSide c I.known.lo b (K - 1 - j) := fun b => by
    have := (fanTwoGates_turned c I.known.lo b (show K - 1 - j < K by omega)).1
    rwa [show K - 1 - (K - 1 - j) = j by omega] at this
  rw [e, e]
  exact h0 _ (by omega) (by omega)

/-- **The instances**: `n` gaps, **any** rungs `r > 0` and **any** side links `α`, `β > 0`; two different nodes `s`, `t` on the side `a` such that in the gaps before them the link on this side is the shorter one.  With `i = 0` or `k = 0` only the other node is restricted. -/
theorem fanWays_example {n : ℕ} {r α β : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) {θ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (a : Bool) {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) (hne : i ≠ k)
    (h0 : ∀ j, j < i ∨ j < k → if a = true then β j ≤ α j else α j ≤ β j) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = α j) ∧ I.s = c a i ∧ I.t = c a k ∧
      ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 10 ^ 1000)) J ≤ min θ 2 - 1 / 10 ^ 1000 := by
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) hr hα hβ (by linarith : 1 ≤ θ) (a := a) (b := a) hi hk fun h => hne (congrArg Prod.snd h)
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have := fanWays_ratio (I := ⟨_, w, h'⟩) H a hi hk (fun j hj => by
    change rungsSide c I'.lo a j ≤ rungsSide c I'.lo (!a) j
    have hjn : j < n := by omega
    have h3 := h0 j hj
    cases a
    · rw [Bool.not_false, e2 j hjn, e3 j hjn]; simpa using h3
    · rw [Bool.not_true, e2 j hjn, e3 j hjn]; simpa using h3) g1 g2 (h1.trans hv.ge) (hv.le.trans h2)
  rwa [hv] at this

end Ratio

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanWays
