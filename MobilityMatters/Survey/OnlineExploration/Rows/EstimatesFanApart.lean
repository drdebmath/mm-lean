module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanChange
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanWays
@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders with at most two heavy changes of the short side, `s` and `t` anywhere

Hub task #7711 (continues `EstimatesFanEnds`, #7706), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  The task asks for three things.  **Item (2)**, changes between `s` and `t`, is reached for **at most two heavy changes** and any two ends; this is the partial result that the task names.
**Item (1)**, no change between `s` and `t` but one of them on the long side with a heavy rung, is reached only in ladders with at most two heavy changes in all.  **Item (3)**, all ladders, is not reached.

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  A *change* is a column where the shorter side link moves to the other side.  `5/3 ≤ ϑ ≤ 2`.

1. **Exactly two changes** (`fanApart_ratio_two`): the shorter links are on the side `a` before column `p` and behind column `q`, and on the other side between them, by any factor.  The ratio is at most `min(ϑ, 2) - 10⁻⁵⁴⁷`.  Nothing is asked of the rungs, the long links, the number of gaps, or `s` and `t`.  `fanApart_example` gives the instances.
2. **Two heavy changes and any number of light ones** (`fanApart_ratio`): the rungs at the changes other than `p` and `q` are together at most `10⁻⁵⁵¹` times every tour.  The ratio is at most `min(ϑ, 2) - 10⁻⁵⁴⁸`.  Up to the constants this contains `fanHubs_ratio_short` (no heavy change) and `fanChange_ratio` (one change).
3. **The gain** (`fanApart_gain`) with two changes is `W / 10³³⁴`, where `W` is the price of the cheapest way through the ladder: over all choices of one side in each gap, the links on these sides and the rungs where the choice changes.
4. **One change with its neighbours** (`fanApart_near`, `fanApart_near_back`), in a ladder with **any** number of changes: if the start is near to a short side next to a heavy change, there is a gain that is a part of the price `T` of this change, for any other end.

## Proof

*The cut is local* (`fanApart_near`).  At a change in column `p` the side `a` is prolonged to the right and the other side to the left, each until a long link stops it, as in `fanChange_near` (#7684).  The side `a` up to its end, with the other side before its end, is a cut that does not depend on what is behind the next change, or on `t`.
The robot sees all of it but one link, from either of the two short sides that meet at `p`, so `fanChange_cut` applies.  A side may not reach the next change cheaply; for two changes this would give a cheap way through the ladder without a change.

*The start on a long side* (`fanApart_long`): there is a gain, or the start is near to a short side.  Nothing is asked of the rungs at the changes.

*Two changes* (`fanApart_first`, `fanApart_heavy`).  The start is near to one of the three parts of the short links.  If the change next to it is heavy, the cut there gives the gain.  If it is not, the start is also near to the middle part, and the other change is heavy, since two cheap joins give a cheap way through the ladder (`fanApart_through`).

*The ratio* (`fanApart_plan`).  If the cheapest way through is light against every tour, `FanHubs.plan` (#7681) is used with this way; otherwise the gain is a fixed part of a tour.

*Light changes* (`fanApart_twist`, `fanApart_plan_light`).  The names of the sides are exchanged behind each light change, as in `EstimatesFanHubs`.  The new ladder has at most two changes.  `fanApart_twist` is the proof of `fanHubs_plan` for any plan of the new ladder.

No program was run for this file.  The constants fall with the number of heavy changes, so this way does not give an absolute constant for many of them.

## Status

"Ladder data" means: `RungsLadder`, lower ends `> 0` on the links.  "Local change" means `FanApartAt`: `z ≤ p ≤ q ≤ K`, shorter links on the side `a` in the gaps from `z` to `p` and on the other side from `p` to `q`, together at most `D`; each join over a rung there costs at least `T`; so do the long links from `z` to `p` if `z > 0`, and from `p` to `q` if `q < K`.
"Two changes" means `FanApart`: `p ≤ q ≤ K`, shorter links on the sides `fanApartF a p q`, together at most `D`, each way through the ladder at least `W`.

| source | Lean | status |
|---|---|---|
| (none) sums over intervals | `fanApart_split`, `fanApart_sub` | PROVED (hypotheses: numbers `≥ 0` below `N`, intervals below `N`) |
| (none) a segment that grows between two columns | `fanApart_grow` | PROVED (hypotheses: `C > 0`, numbers `≥ 0` below `N`, `z ≤ i ≤ k ≤ N`, first sum at most `C`) |
| (none) read from right to left | `fanApart_turned`, `fanApart_turned_side`, `FanApartAt.turn`, `fanApart_rungs_turn`, `fanApart_links_turn`, `FanApart.turn` | PROVED (hypotheses: columns up to `K`; `j < K`; local change; none; none; two changes) |
| (none) the start near to a short side at a change | `fanApart_near`, `fanApart_near_back` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, a tour exists, local change, `D > 0`, `T ≥ 10⁶⁰ D`, a way of price at most `D` from the start to the short side before, or behind, the change) |
| (none) the start on a long side | `fanApart_long` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, a tour exists, `D > 0`, the start on the side `!b` in the columns `u, …, v ≤ K`, where the side `b` has the shorter links) |
| (none) links and rungs of the sides with two changes | `fanApart_links`, `fanApart_rungs` | PROVED (hypotheses: `p ≤ q ≤ K`; ladder data and `p, q ≤ K`) |
| (none) a way along one side | `fanApart_leg` | PROVED (hypotheses: `RungsLadder`, columns up to `K`) |
| (none) two cheap joins | `fanApart_through` | PROVED (hypotheses: ladder data, two changes, `i ≤ q`, `p ≤ k ≤ K`) |
| (none) the start near to the first or second part | `fanApart_first` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, a tour exists, two changes, `D > 0`, `W ≥ 10¹²⁵ D`, a way of price at most `D` to this part) |
| (none) any start | `fanApart_heavy` | PROVED (hypotheses: as before with `W ≥ 10¹⁵⁷ D`, the start in the ladder instead of the way) |
| (none) the gain, two changes | `fanApart_gain` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, both ends in the ladder, two changes) |
| (none) the cheapest way through | `fanApart_least` | PROVED (no hypothesis) |
| (none) the plan, two changes | `fanApart_plan` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, both ends in the ladder, `p ≤ q ≤ K`, link on the side `fanApartF a p q j` at most the other one in each gap) |
| (none) from the twisted ladder back | `fanApart_twist` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, the start in the ladder, `0 < η ≤ 1/100`, the rungs at the changes of `s` at most `η / 1000` times every tour, a plan of ratio `θ - 10 η` for each ladder on the same nodes with the exchanged names and both links of gap `j` dearer by the same number) |
| (none) the plan, two heavy changes and light ones | `fanApart_plan_light` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, both ends in the ladder, `p < q ≤ K`, `f` changes at `p` if `p > 0` and at `q` if `q < K`, link on the side `f j` at most the other one, the rungs at the other changes at most `10⁻⁵⁵¹` times every tour) |
| (none) **the ratio, two heavy changes and light ones, any ends** | `fanApart_ratio` | PROVED (hypotheses: `RungsLadder` on all nodes, `5/3 ≤ ϑ ≤ 2`, and those of `fanApart_plan_light` on `f`, `p`, `q`) |
| (none) **the ratio, exactly two changes, any ends (part of item (2))** | `fanApart_ratio_two` | PROVED (hypotheses: `RungsLadder` on all nodes, `5/3 ≤ ϑ ≤ 2`, `p ≤ q ≤ K`, link on the side `a` at most the other one before `p` and behind `q`, at least the other one between them) |
| (none) the instances | `fanApart_example` | PROVED (hypotheses: `p ≤ q ≤ n`, rungs and short links `> 0`, `ε j ≤ l j`, `5/3 ≤ θ ≤ 2`, two different nodes for the ends) |
| (none) item (1) with three or more heavy changes elsewhere in the ladder; item (2) with three or more heavy changes; item (3), all ladders | none | NOT STATED: open, see below |
| (none) a family of ladders that forces `min(ϑ, 2)` | none | NOT STATED: there is none in the classes above for `5/3 ≤ ϑ ≤ 2` |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

What is left for ladders and `5/3 ≤ ϑ ≤ 2` are ladders with **three or more heavy changes** (for every choice of two changes, the rungs at the others are not light together in the sense of `fanApart_ratio`) whose ends are far from each other (neither `fanEnds_ratio` nor `fanEnds_ratio_near` applies, and no other earlier file):

* **no change between `s` and `t`**, but `s` or `t` on the long side there with a rung that is not light, also in the first run and with `s` and `t` in one column (item (1));
* **changes between `s` and `t`**, one or more, with three or more heavy changes in the ladder (item (2)).  The robot gains here at one change near the start; with many heavy changes this can be a small part of a tour, and a gain at many changes is needed.

Also not covered: `ϑ > 2` and `ϑ < 5/3`; graphs that are not ladders; randomised algorithms; lower bounds.  The constants are not optimised.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanApart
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanChange
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanWays

/-! ## Sums over intervals, and a segment that grows between two columns -/

section Sums

variable {u : ℕ → ℝ} {N : ℕ} {C : ℝ}

/-- An interval lies in two intervals that meet in any column. -/
theorem fanApart_split (hu : ∀ j < N, 0 ≤ u j) {x z : ℕ} (y : ℕ) (hy : y ≤ N) (hz : z ≤ N) : ∑ j ∈ Finset.Ico x z, u j ≤ ∑ j ∈ Finset.Ico x y, u j + ∑ j ∈ Finset.Ico y z, u j := by
  have h0 : ∀ {i k}, k ≤ N → ∀ j ∈ Finset.Ico i k, 0 ≤ u j := fun hk j hj => hu j ((Finset.mem_Ico.1 hj).2.trans_le hk)
  rcases le_total x y with h | h
  · rcases le_total y z with h' | h'
    · exact (Finset.sum_Ico_consecutive u h h').ge
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl h') fun j hj _ => h0 hy j hj).trans (le_add_of_nonneg_right (Finset.sum_nonneg (h0 hz)))
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico h le_rfl) fun j hj _ => h0 hz j hj).trans (le_add_of_nonneg_left (Finset.sum_nonneg (h0 hy)))

/-- A smaller interval has a smaller sum. -/
theorem fanApart_sub (hu : ∀ j < N, 0 ≤ u j) {i k i' k' : ℕ} (h1 : i' ≤ i) (h2 : k ≤ k') (h3 : k' ≤ N) : ∑ j ∈ Finset.Ico i k, u j ≤ ∑ j ∈ Finset.Ico i' k', u j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico h1 h2) fun j hj _ => hu j ((Finset.mem_Ico.1 hj).2.trans_le h3)

/-- **A segment that grows between the columns `z` and `N`** (`fanChange_grow` for `z = 0`): it stops at long links or at these columns, or it holds seven disjoint sets of links that are at least `C` long each. -/
theorem fanApart_grow (hC : 0 < C) (hu : ∀ j < N, 0 ≤ u j) {z i k : ℕ} (hz : z ≤ i) (hik : i ≤ k) (hk : k ≤ N) (h0 : ∑ j ∈ Finset.Ico i k, u j ≤ C) : ∃ i' k', z ≤ i' ∧ i' ≤ i ∧ k ≤ k' ∧ k' ≤ N ∧ ∑ j ∈ Finset.Ico i' k', u j ≤ 10 ^ 28 * C ∧
    (((i' = z ∨ 400 * (∑ j ∈ Finset.Ico i' k', u j + C) < u (i' - 1)) ∧ (k' = N ∨ 400 * (∑ j ∈ Finset.Ico i' k', u j + C) < u k')) ∨
      ∃ F : ℕ → Finset ℕ, (∀ l < 7, F l ⊆ Finset.Ico i' k' \ Finset.Ico i k ∧ C ≤ ∑ j ∈ F l, u j) ∧ ∀ l < 7, ∀ l' < l, Disjoint (F l') (F l)) := by
  let v : ℕ → ℝ := fun j => if z ≤ j then u j else 10 ^ 28 * C + 1
  have hv : ∀ j < N, 0 ≤ v j := fun j hj => by dsimp only [v]; split_ifs; exacts [hu j hj, by positivity]
  have ve : ∀ j, z ≤ j → v j = u j := fun j hj => ite_eq_left hj
  have vs : ∀ {x y}, z ≤ x → ∑ j ∈ Finset.Ico x y, v j = ∑ j ∈ Finset.Ico x y, u j := fun hx => Finset.sum_congr rfl fun j hj => ve j (hx.trans (Finset.mem_Ico.1 hj).1)
  obtain ⟨i', k', r1, r2, r3, r4, r5⟩ := fanChange_grow hC hv hik hk (by rwa [vs hz]) 7
  rw [show 4 * 7 = 28 from rfl] at r4
  have hi : z ≤ i' := by
    by_contra hc
    have hc := not_le.1 hc
    have b1 : v i' ≤ ∑ j ∈ Finset.Ico i' k', v j := by
      rcases (show i' ≤ k' by omega).lt_or_eq with h | h
      · exact Finset.single_le_sum (f := v) (fun j hj => hv j ((Finset.mem_Ico.1 hj).2.trans_le r3)) (Finset.mem_Ico.2 ⟨le_rfl, h⟩)
      · omega
    have b2 : v i' = 10 ^ 28 * C + 1 := ite_eq_right (not_le.2 hc)
    linarith
  rw [vs hi] at r4 r5
  refine ⟨i', k', hi, r1, r2, r3, r4, ?_⟩
  rcases r5 with ⟨r5, r6⟩ | ⟨F, f1, f2⟩
  · refine Or.inl ⟨?_, by rwa [ve k' (by omega)] at r6⟩
    rcases hi.eq_or_lt with h | h
    · exact Or.inl h.symm
    · rcases r5 with r5 | r5
      · omega
      · exact Or.inr (by rwa [ve _ (by omega)] at r5)
  · refine Or.inr ⟨F, fun l hl => ⟨(f1 l hl).1, (f1 l hl).2.trans_eq (Finset.sum_congr rfl fun j hj => ve j ?_)⟩, f2⟩
    have := Finset.mem_Ico.1 (Finset.mem_sdiff.1 ((f1 l hl).1 hj)).1
    omega

end Sums

/-! ## One change with its neighbours -/

section Local

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K z p q : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ T D : ℝ} {g e : V} {a : Bool}

/-- **One change, in column `p`, seen from near by.**  In the gaps `z, …, p - 1` the shorter links are on the side `a`, in the gaps `p, …, q - 1` on the other side; together they are at most `D`.  Nothing is said of the ladder before `z` and behind `q`.
The way from the one short side to the other one over any rung in these columns costs at least `T`, and so do the long links from `p` to `z`, unless the ladder begins there, and from `p` to `q`, unless it ends there. -/
structure FanApartAt (K : ℕ) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (a : Bool) (z p q : ℕ) (T D : ℝ) : Prop where
  zp : z ≤ p
  pq : p ≤ q
  le : q ≤ K
  left : ∀ j, z ≤ j → j < p → rungsSide c lo a j ≤ rungsSide c lo (!a) j
  right : ∀ j, p ≤ j → j < q → rungsSide c lo (!a) j ≤ rungsSide c lo a j
  light : ∑ j ∈ Finset.Ico z p, rungsSide c lo a j + ∑ j ∈ Finset.Ico p q, rungsSide c lo (!a) j ≤ D
  rungL : ∀ i, z ≤ i → i ≤ p → T ≤ rungsRung c lo i + ∑ j ∈ Finset.Ico i p, rungsSide c lo (!a) j
  rungR : ∀ i, p ≤ i → i ≤ q → T ≤ rungsRung c lo i + ∑ j ∈ Finset.Ico p i, rungsSide c lo a j
  endL : 0 < z → T ≤ ∑ j ∈ Finset.Ico z p, rungsSide c lo (!a) j
  endR : q < K → T ≤ ∑ j ∈ Finset.Ico p q, rungsSide c lo a j

/-- The links of one side between two columns, in the ladder read from right to left. -/
theorem fanApart_turned (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (b : Bool) {x y : ℕ} (hy : y ≤ K) : ∑ j ∈ Finset.Ico (K - y) (K - x), rungsSide (fun b j => c b (K - j)) lo b j = ∑ j ∈ Finset.Ico x y, rungsSide c lo b j := by
  refine Finset.sum_nbij' (fun j => K - 1 - j) (fun j => K - 1 - j) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) fun j hj => ?_
  · have := Finset.mem_Ico.1 hj; exact Finset.mem_Ico.2 (by omega)
  · have := Finset.mem_Ico.1 hj; exact Finset.mem_Ico.2 (by omega)
  · have := Finset.mem_Ico.1 hj; change K - 1 - (K - 1 - j) = j; omega
  · have := Finset.mem_Ico.1 hj; change K - 1 - (K - 1 - j) = j; omega
  · have := Finset.mem_Ico.1 hj
    have h := (fanTwoGates_turned c lo b (show K - 1 - j < K by omega)).1
    rwa [show K - 1 - (K - 1 - j) = j by omega] at h

/-- One side link in the ladder read from right to left. -/
theorem fanApart_turned_side (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (b : Bool) {j : ℕ} (hj : j < K) : rungsSide (fun b j => c b (K - j)) lo b j = rungsSide c lo b (K - 1 - j) := by
  have h := (fanTwoGates_turned c lo b (show K - 1 - j < K by omega)).1
  rwa [show K - 1 - (K - 1 - j) = j by omega] at h

/-- **Read from right to left** it is one change again. -/
theorem FanApartAt.turn (d : FanApartAt K c lo a z p q T D) : FanApartAt K (fun b j => c b (K - j)) lo (!a) (K - q) (K - p) (K - z) T D := by
  have h1 := d.zp
  have h2 := d.pq
  have h3 := d.le
  have t := fun b {x y : ℕ} (hy : y ≤ K) => fanApart_turned (K := K) c lo b (x := x) hy
  refine ⟨by omega, by omega, Nat.sub_le _ _, fun j j1 j2 => ?_, fun j j1 j2 => ?_, ?_, fun i i1 i2 => ?_, fun i i1 i2 => ?_, fun h => ?_, fun h => ?_⟩
  · rw [fanApart_turned_side c lo _ (by omega), fanApart_turned_side c lo _ (by omega), Bool.not_not]; exact d.right _ (by omega) (by omega)
  · rw [fanApart_turned_side c lo _ (by omega), fanApart_turned_side c lo _ (by omega), Bool.not_not]; exact d.left _ (by omega) (by omega)
  · rw [Bool.not_not, t _ h3, t _ (h2.trans h3), add_comm]; exact d.light
  · have := t (!(!a)) (x := p) (y := K - i) (Nat.sub_le _ _)
    rw [show K - (K - i) = i by omega] at this
    rw [this, Bool.not_not]; exact d.rungR (K - i) (by omega) (by omega)
  · have := t (!a) (x := K - i) (y := p) (h2.trans h3)
    rw [show K - (K - i) = i by omega] at this
    rw [this]; exact d.rungL (K - i) (by omega) (by omega)
  · rw [t _ h3, Bool.not_not]; exact d.endR (by omega)
  · rw [t _ (h2.trans h3)]; exact d.endL (by omega)

variable [DecidableEq V] [Fintype V]

/-- **The start is near to the short side before the change.**  A way of price at most `D` leads from the start to a node of the side `a` in the columns `z, …, p`, and `T ≥ 10⁶⁰ D`.  Then there is a gain of `D / 2`, for any other end.
(The cut: the side `a` up to column `k₁` and the other side before column `i₁`, against the rest; it does not depend on what is behind column `q`.) -/
theorem fanApart_near (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hT : ∃ T, ModesTour G B g e T) (d : FanApartAt K c lo a z p q T D) (hD : 0 < D) (hW : 10 ^ 60 * D ≤ T)
    {x : ℕ} (hzx : z ≤ x) (hx : x ≤ p) {l : List V} (hl : LooksWay G B g (c a x) l) (hlD : walkWeight lo l ≤ D) : FanChangeGain G B lo θ g e (D / 2) := by
  have hzp := d.zp
  have hpq := d.pq
  have hq := d.le
  have pos : ∀ b, ∀ j < K, 0 ≤ rungsSide c lo b j := fun b j hj => (hlo _ _ (H.side b hj)).le
  have sub : ∀ b {i k i' k' : ℕ}, i' ≤ i → k ≤ k' → k' ≤ K → ∑ j ∈ Finset.Ico i k, rungsSide c lo b j ≤ ∑ j ∈ Finset.Ico i' k', rungsSide c lo b j := fun b {i k i' k'} u1 u2 u3 => fanApart_sub (pos b) u1 u2 u3
  have l1 := d.light
  have p1 : 0 ≤ ∑ j ∈ Finset.Ico z p, rungsSide c lo a j := Finset.sum_nonneg fun j hj => pos a j (by have := Finset.mem_Ico.1 hj; omega)
  have p2 : 0 ≤ ∑ j ∈ Finset.Ico p q, rungsSide c lo (!a) j := Finset.sum_nonneg fun j hj => pos _ j (by have := Finset.mem_Ico.1 hj; omega)
  -- the side `a`, to the right of the change
  obtain ⟨i₀, k₁, a0, a1, a2, a3, a4, a5⟩ := fanApart_grow (u := fun j => rungsSide c lo a j) (N := q) hD (fun j hj => pos a j (by omega)) (le_refl z) hzp hpq (by linarith)
  obtain rfl : z = i₀ := by omega
  rcases a5 with ⟨-, a5⟩ | ⟨F, f1, f2⟩
  swap
  · refine fanChange_chain H h1 hlo hT (a := a) (i := p) (k := k₁) (by omega) (τ := 10 ^ 28 * D) hD (by have := sub a hzp (le_refl k₁) (by omega); linarith) (fun y y1 y2 => ?_) (fun j j1 j2 => d.right j j1 (by omega)) (F := F) (fun m hm => ⟨fun j hj => ?_, (f1 m hm).2⟩) f2
    · have := d.rungR y y1 (by omega)
      have := sub a hzp y2 (by omega)
      norm_num at hW a4 ⊢; linarith
    · have := Finset.mem_sdiff.1 ((f1 m hm).1 hj)
      rw [Finset.mem_Ico, Finset.mem_Ico] at this
      exact Finset.mem_Ico.2 (by omega)
  -- the other side, to the left of the change
  obtain ⟨i₁, k₀, b0, b1, b2, b3, b4, b5⟩ := fanApart_grow (u := fun j => rungsSide c lo (!a) j) (N := q) (C := 10 ^ 29 * D) (by positivity) (fun j hj => pos _ j (by omega)) hzp hpq le_rfl (by norm_num; linarith)
  obtain rfl : q = k₀ := by omega
  rw [show (10 : ℝ) ^ 28 * (10 ^ 29 * D) = 10 ^ 57 * D by ring] at b4
  rcases b5 with ⟨b5, -⟩ | ⟨F, f1, f2⟩
  swap
  · refine FanChangeGain.mono (γ := 10 ^ 29 * D / 2) (fanChange_chain H h1 hlo hT (a := !a) (i := i₁) (k := p) (by omega) (τ := 10 ^ 57 * D) (by positivity) (by have := sub (!a) (le_refl i₁) hpq hq; linarith) (fun y y1 y2 => ?_)
      (fun j j1 j2 => by rw [Bool.not_not]; exact d.left j (by omega) j2) (F := F) (fun m hm => ⟨fun j hj => ?_, (f1 m hm).2⟩) f2) (by norm_num; linarith)
    · have := d.rungL y (by omega) y2
      have := sub (!a) y1 hpq hq
      norm_num at hW b4 ⊢; linarith
    · have := Finset.mem_sdiff.1 ((f1 m hm).1 hj)
      rw [Finset.mem_Ico, Finset.mem_Ico] at this
      exact Finset.mem_Ico.2 (by omega)
  -- the cut
  set σ := ∑ j ∈ Finset.Ico z k₁, rungsSide c lo a j with hσ
  have σ0 : 0 ≤ σ := Finset.sum_nonneg fun j hj => pos a j (by have := Finset.mem_Ico.1 hj; omega)
  have endR : k₁ < K → 400 * (σ + D) < rungsSide c lo a k₁ := fun h => a5.resolve_left fun h' => by
    have := d.endR (by omega)
    have := sub a hzp h'.ge (by omega)
    norm_num at hW a4; linarith
  have endL : i₁ ≠ 0 → 400 * (σ + D) < rungsSide c lo (!a) (i₁ - 1) := fun h => by
    have s0 : 0 ≤ ∑ j ∈ Finset.Ico i₁ q, rungsSide c lo (!a) j := Finset.sum_nonneg fun j hj => pos _ j (by have := Finset.mem_Ico.1 hj; omega)
    have := b5.resolve_left fun h' => by
      have := d.endL (by omega)
      have := sub (!a) h'.le hpq hq
      norm_num at hW b4; linarith
    norm_num at this a4; linarith
  obtain ⟨m1, u1, u2, u3, u4⟩ := fanLadders_leg H a hzx (by omega)
  obtain ⟨m2, v1, v2, v3, v4⟩ := fanLadders_leg H a (show z ≤ k₁ by omega) (by omega)
  obtain ⟨m3, t1, t2, t3, t4⟩ := fanLadders_leg H a (show x ≤ k₁ by omega) (by omega)
  obtain ⟨n1, x1, x2, x3⟩ := longRungs_glue hl u2
  obtain ⟨n2, y1, y2, y3⟩ := longRungs_glue x1 v1
  obtain ⟨n3, z1, z2, z3⟩ := longRungs_glue y1 t2
  obtain ⟨n4, w1, w2, w3⟩ := longRungs_glue z1 (fanHubs_reverse hl)
  have wn : walkWeight lo n4 ≤ 2 * D + 2 * σ := by
    have := Finset.sum_Ico_consecutive (fun j => rungsSide c lo a j) hzx (show x ≤ k₁ by omega)
    rw [w2, z2, y2, x2, looks_reverse, looks_reverse, looks_reverse, u3, v3, t3]
    linarith
  have seen : ∀ j, z ≤ j → j ≤ k₁ → c a j ∈ n4 := fun j hj hj' => (w3 _).2 (Or.inl ((z3 _).2 (Or.inl ((y3 _).2 (Or.inr (v4 j hj hj'))))))
  let Q : Bool → ℕ → Prop := fun b j => (b = a ∧ j ≤ k₁) ∨ (b = !a ∧ j < i₁)
  have cut : ∀ y ∈ oppositeCut K Q, (∃ j, i₁ ≤ j ∧ j ≤ k₁ ∧ oppositeEdge c y = s(c a j, c (!a) j)) ∨ (k₁ < K ∧ oppositeEdge c y = s(c a k₁, c a (k₁ + 1))) ∨ (i₁ ≠ 0 ∧ oppositeEdge c y = s(c (!a) (i₁ - 1), c (!a) (i₁ - 1 + 1))) := by
    rintro ⟨y, j⟩ hy
    obtain ⟨g1, g2⟩ := opposite_mem_cut.1 hy
    rw [opposite_links] at g1
    rcases y with _ | b
    · refine Or.inl ⟨j, ?_, ?_, ?_⟩
      · by_contra hc; exact g2 (by simp only [oppositeTail, oppositeHead, Q]; cases a <;> simp <;> omega)
      · by_contra hc; exact g2 (by simp only [oppositeTail, oppositeHead, Q]; cases a <;> simp <;> omega)
      · change s(c false j, c true j) = _
        cases a
        · rfl
        · exact Sym2.eq_swap
    · have hj : j < K := by simpa using g1.2
      by_cases hb : b = a
      · subst hb
        obtain rfl : j = k₁ := by
          by_contra hc; exact g2 (by simp only [oppositeTail, oppositeHead, Q]; cases b <;> simp <;> omega)
        exact Or.inr (Or.inl ⟨hj, rfl⟩)
      · obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
        have hj' : j = i₁ - 1 ∧ i₁ ≠ 0 := by
          by_contra hc; exact g2 (by simp only [oppositeTail, oppositeHead, Q]; cases a <;> simp <;> omega)
        exact Or.inr (Or.inr ⟨hj'.2, by rw [← hj'.1]; rfl⟩)
  refine FanChangeGain.mono (γ := 400 * (σ + D) / 200) (fanChange_cut (l := n4) (E₀ := s(c (!a) (i₁ - 1), c (!a) (i₁ - 1 + 1))) (C := fun E => ∃ y ∈ oppositeCut K Q, E = oppositeEdge c y) h1 h2 hlo hT w1 (by linarith) (by linarith) (fun Z hZ => ?_) ?_ ?_) (by linarith)
  · by_contra hc
    push Not at hc
    have := longRungs_cut H Q hZ (fun y hy => hc _ ⟨y, hy, rfl⟩) (a := a) (b := !a) (i := 0) (k := K) (Nat.zero_le _) le_rfl
    have h3 : Q a 0 := Or.inl ⟨rfl, Nat.zero_le _⟩
    rcases this.1 h3 with ⟨h4, -⟩ | ⟨-, h4⟩
    · cases a <;> simp at h4
    · omega
  · rintro y w - ⟨m, hm, hE⟩
    rw [hE]
    rcases cut m hm with ⟨j, j1, j2, h3⟩ | ⟨h4, h3⟩ | ⟨h4, h3⟩ <;> rw [h3]
    · rw [rungs_rung lo]
      rcases le_total j p with h | h
      · have := d.rungL j (by omega) h
        have := sub (!a) j1 hpq hq
        norm_num at hW a4 b4; linarith
      · have := d.rungR j h (by omega)
        have := sub a hzp j2 (by omega)
        norm_num at hW a4; linarith
    · exact (endR h4).le
    · exact (endL h4).le
  · rintro E ⟨m, hm, rfl⟩ hE
    rcases cut m hm with ⟨j, j1, j2, h3⟩ | ⟨h4, h3⟩ | ⟨h4, h3⟩
    · exact ⟨_, seen j (by omega) j2, by rw [h3]; simp⟩
    · exact ⟨_, seen k₁ (by omega) le_rfl, by rw [h3]; simp⟩
    · exact absurd h3 hE

/-- **The start is near to the short side behind the change**: the same, read from right to left. -/
theorem fanApart_near_back (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hT : ∃ T, ModesTour G B g e T) (d : FanApartAt K c lo a z p q T D) (hD : 0 < D) (hW : 10 ^ 60 * D ≤ T)
    {x : ℕ} (hpx : p ≤ x) (hx : x ≤ q) {l : List V} (hl : LooksWay G B g (c (!a) x) l) (hlD : walkWeight lo l ≤ D) : FanChangeGain G B lo θ g e (D / 2) := by
  have := d.le
  exact fanApart_near H.turn h1 h2 hlo hT d.turn hD hW (x := K - x) (by omega) (by omega) (l := l) (by rwa [show K - (K - x) = x by omega]) hlD

/-- **The start lies on the long side**, in the columns `u, …, v` where the side `b` has the shorter links.  The robot gains, or it is near to a node of the side `b` there, or to the end of its own side in column `u` or `v`, where another part of the ladder begins. -/
theorem fanApart_long (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {b : Bool} {u v y : ℕ} (hT : ∃ T, ModesTour G B (c (!b) y) e T) (hD : 0 < D) (hu : u ≤ y) (hy : y ≤ v) (hv : v ≤ K)
    (hs : ∀ j, u ≤ j → j < v → rungsSide c lo b j ≤ rungsSide c lo (!b) j) :
    FanChangeGain G B lo θ (c (!b) y) e (D / 2) ∨ (∃ x l, u ≤ x ∧ x ≤ v ∧ LooksWay G B (c (!b) y) (c b x) l ∧ walkWeight lo l ≤ 10 ^ 32 * D) ∨ (0 < u ∧ ∃ l, LooksWay G B (c (!b) y) (c (!b) u) l ∧ walkWeight lo l ≤ 10 ^ 32 * D) ∨
      (v < K ∧ ∃ l, LooksWay G B (c (!b) y) (c (!b) v) l ∧ walkWeight lo l ≤ 10 ^ 32 * D) := by
  have pos : ∀ b, ∀ j < K, 0 ≤ rungsSide c lo b j := fun b j hj => (hlo _ _ (H.side b hj)).le
  have sub : ∀ b {i k i' k' : ℕ}, i' ≤ i → k ≤ k' → k' ≤ K → ∑ j ∈ Finset.Ico i k, rungsSide c lo b j ≤ ∑ j ∈ Finset.Ico i' k', rungsSide c lo b j := fun b {i k i' k'} u1 u2 u3 => fanApart_sub (pos b) u1 u2 u3
  obtain ⟨i₁, k₁, a0, a1, a2, a3, a4, a5⟩ := fanApart_grow (u := fun j => rungsSide c lo (!b) j) (N := v) hD (fun j hj => pos _ j (by omega)) hu (le_refl y) hy (by simpa using hD.le)
  set σ := ∑ j ∈ Finset.Ico i₁ k₁, rungsSide c lo (!b) j with hσ
  have σ0 : 0 ≤ σ := Finset.sum_nonneg fun j hj => pos _ j (by have := Finset.mem_Ico.1 hj; omega)
  have small : σ ≤ 10 ^ 32 * D := by norm_num at a4 ⊢; linarith
  have reach : ∀ x, i₁ ≤ x → x ≤ k₁ → ∃ l, LooksWay G B (c (!b) y) (c (!b) x) l ∧ walkWeight lo l ≤ σ := fun x x1 x2 => by
    rcases le_total x y with h | h
    · obtain ⟨l, r1, r2, r3, r4⟩ := fanLadders_leg H (!b) h (by omega)
      exact ⟨_, r2, by rw [looks_reverse, r3]; exact sub _ x1 a2 (by omega)⟩
    · obtain ⟨l, r1, r2, r3, r4⟩ := fanLadders_leg H (!b) h (by omega)
      exact ⟨_, r1, by rw [r3]; exact sub _ a1 x2 (by omega)⟩
  by_cases hr : ∃ x, i₁ ≤ x ∧ x ≤ k₁ ∧ rungsRung c lo x < 10 ^ 31 * D
  · obtain ⟨x, x1, x2, x3⟩ := hr
    obtain ⟨l, r1, r2⟩ := reach x x1 x2
    obtain ⟨M, m1, m2, -⟩ := longRungs_glue r1 (rungs_pair (H.rung (!b) (show x ≤ K by omega)))
    have m3 := m2 lo
    rw [rungs_pair_weight, rungs_rung lo] at m3
    rw [Bool.not_not] at m1
    exact Or.inr (Or.inl ⟨x, M, by omega, by omega, m1, by norm_num at x3 a4 ⊢; linarith⟩)
  push Not at hr
  by_cases hk : k₁ = v ∧ v < K
  · obtain ⟨l, r1, r2⟩ := reach v (by omega) hk.1.ge
    exact Or.inr (Or.inr (Or.inr ⟨hk.2, l, r1, r2.trans small⟩))
  by_cases hi : i₁ = u ∧ 0 < u
  · obtain ⟨l, r1, r2⟩ := reach u hi.1.le (by omega)
    exact Or.inr (Or.inr (Or.inl ⟨hi.2, l, r1, r2.trans small⟩))
  refine Or.inl ?_
  rcases a5 with ⟨a5, a6⟩ | ⟨F, f1, f2⟩
  swap
  · refine fanChange_chain H h1 hlo hT (a := !b) (i := i₁) (k := k₁) (by omega) (τ := 10 ^ 28 * D) hD (by linarith) (fun x x1 x2 => by have := hr x x1 x2; norm_num at this ⊢; linarith)
      (fun j j1 j2 => by rw [Bool.not_not]; exact hs j (by omega) (by omega)) (F := F) (fun m hm => ⟨(f1 m hm).1.trans Finset.sdiff_subset, (f1 m hm).2⟩) f2
  have a6 : k₁ < K → 400 * (σ + D) < rungsSide c lo (!b) k₁ := fun h => a6.resolve_left fun h' => hk ⟨h', by omega⟩
  have a5 : i₁ ≠ 0 → 400 * (σ + D) < rungsSide c lo (!b) (i₁ - 1) := fun h => a5.resolve_left fun h' => hi ⟨h', by omega⟩
  obtain ⟨m1, u1, u2, u3, u4⟩ := fanLadders_leg H (!b) a1 (by omega)
  obtain ⟨m2, v1, v2, v3, v4⟩ := fanLadders_leg H (!b) (show i₁ ≤ k₁ by omega) (by omega)
  obtain ⟨m3, t1, t2, t3, t4⟩ := fanLadders_leg H (!b) a2 (by omega)
  obtain ⟨n1, x1, x2, x3⟩ := longRungs_glue u2 v1
  obtain ⟨n2, y1, y2, y3⟩ := longRungs_glue x1 t2
  have wn : walkWeight lo n2 ≤ 2 * σ := by
    have := Finset.sum_Ico_consecutive (fun j => rungsSide c lo (!b) j) a1 a2
    rw [y2, x2, looks_reverse, looks_reverse, u3, v3, t3]
    linarith
  have seen : ∀ j, i₁ ≤ j → j ≤ k₁ → c (!b) j ∈ n2 := fun j j1 j2 => (y3 _).2 (Or.inl ((x3 _).2 (Or.inr (v4 j j1 j2))))
  let Q : Bool → ℕ → Prop := fun b' j => b' = !b ∧ i₁ ≤ j ∧ j ≤ k₁
  have cut : ∀ w ∈ oppositeCut K Q, (∃ j, i₁ ≤ j ∧ j ≤ k₁ ∧ oppositeEdge c w = s(c (!b) j, c (!(!b)) j)) ∨ (k₁ < K ∧ oppositeEdge c w = s(c (!b) k₁, c (!b) (k₁ + 1))) ∨ (i₁ ≠ 0 ∧ oppositeEdge c w = s(c (!b) (i₁ - 1), c (!b) (i₁ - 1 + 1))) := by
    rintro ⟨w, j⟩ hz
    obtain ⟨g1, g2⟩ := opposite_mem_cut.1 hz
    rw [opposite_links] at g1
    rcases w with _ | b'
    · refine Or.inl ⟨j, ?_, ?_, ?_⟩
      · by_contra hc; exact g2 (by simp only [oppositeTail, oppositeHead, Q]; cases b <;> simp <;> omega)
      · by_contra hc; exact g2 (by simp only [oppositeTail, oppositeHead, Q]; cases b <;> simp <;> omega)
      · change s(c false j, c true j) = _
        cases b
        · exact Sym2.eq_swap
        · rfl
    · have hjK : j < K := by simpa using g1.2
      by_cases hb : b' = !b
      · subst hb
        have hj : j = k₁ ∨ (j = i₁ - 1 ∧ i₁ ≠ 0) := by
          by_contra hc; exact g2 (by simp only [oppositeTail, oppositeHead, Q, true_and]; omega)
        rcases hj with rfl | ⟨rfl, hj⟩
        · exact Or.inr (Or.inl ⟨hjK, rfl⟩)
        · exact Or.inr (Or.inr ⟨hj, rfl⟩)
      · exact absurd (by simp [oppositeTail, oppositeHead, Q, hb]) g2
  refine FanChangeGain.mono (γ := 400 * (σ + D) / 200) (fanChange_cut (l := n2) (E₀ := s(c b 0, c b 0)) (C := fun E => ∃ w ∈ oppositeCut K Q, E = oppositeEdge c w) h1 h2 hlo hT y1 (by linarith) (by linarith) (fun Z hZ => ?_) ?_ ?_) (by linarith)
  · by_contra hc
    push Not at hc
    have := longRungs_cut H Q hZ (fun w hw => hc _ ⟨w, hw, rfl⟩) (a := !b) (b := b) (i := y) (k := y) (by omega) (by omega)
    have h4 := (this.1 ⟨rfl, a1, a2⟩).1
    cases b <;> simp at h4
  · rintro x' y' - ⟨m, hm, hE⟩
    rw [hE]
    rcases cut m hm with ⟨j, j1, j2, h3⟩ | ⟨h4, h3⟩ | ⟨h4, h3⟩ <;> rw [h3]
    · rw [rungs_rung lo]
      have := hr j j1 j2
      norm_num at this a4; linarith
    · exact (a6 h4).le
    · exact (a5 h4).le
  · rintro E ⟨m, hm, rfl⟩ -
    rcases cut m hm with ⟨j, j1, j2, h3⟩ | ⟨h4, h3⟩ | ⟨h4, h3⟩
    · exact ⟨_, seen j j1 j2, by rw [h3]; simp⟩
    · exact ⟨_, seen k₁ (by omega) le_rfl, by rw [h3]; simp⟩
    · exact ⟨_, seen i₁ le_rfl (by omega), by rw [h3, show i₁ - 1 + 1 = i₁ by omega]; simp⟩

end Local

/-! ## Two changes of the short side -/

section Two

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K p q : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ W D : ℝ} {g e : V} {a : Bool}

/-- **The sides with two changes**: `a` before column `p` and behind column `q`, the other side between them.  For `p = q` there is no change. -/
def fanApartF (a : Bool) (p q : ℕ) : ℕ → Bool := fun j => if p ≤ j ∧ j < q then !a else a

/-- The links on these sides. -/
theorem fanApart_links (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (a : Bool) (hpq : p ≤ q) (hq : q ≤ K) : ∑ j ∈ Finset.range K, rungsSide c lo (fanApartF a p q j) j =
    ∑ j ∈ Finset.Ico 0 p, rungsSide c lo a j + ∑ j ∈ Finset.Ico p q, rungsSide c lo (!a) j + ∑ j ∈ Finset.Ico q K, rungsSide c lo a j := by
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le q) hq, ← Finset.sum_Ico_consecutive _ (Nat.zero_le p) hpq]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;> refine Finset.sum_congr rfl fun j hj => ?_ <;> have := Finset.mem_Ico.1 hj <;> unfold fanApartF
  · rw [ite_eq_right (by omega)]
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega)]

/-- The rungs at the changes of these sides. -/
theorem fanApart_rungs (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hp : p ≤ K) (hq : q ≤ K) : fanHubsRungs c lo K (fanApartF a p q) ≤ rungsRung c lo p + rungsRung c lo q := by
  have r0 : ∀ i ≤ K, 0 ≤ rungsRung c lo i := fun i hi => (hlo _ _ (H.rung false hi)).le
  have one : ∀ i ≤ K, ∑ j ∈ Finset.range (K - 1), (if j + 1 = i then rungsRung c lo (j + 1) else 0) ≤ rungsRung c lo i := fun i hi => by
    refine (Finset.sum_le_sum (g := fun j => if j = i - 1 then rungsRung c lo i else 0) fun j _ => ?_).trans ?_
    · by_cases h : j + 1 = i
      · subst h; simp
      · rw [ite_eq_right h]; split_ifs; exacts [r0 i hi, le_rfl]
    · rw [Finset.sum_ite_eq']; split_ifs; exacts [le_rfl, r0 i hi]
  refine le_trans ?_ (add_le_add (one p hp) (one q hq))
  rw [fanHubsRungs, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  have := r0 (j + 1) (by omega)
  by_cases h : fanApartF a p q j ≠ fanApartF a p q (j + 1)
  · have : j + 1 = p ∨ j + 1 = q := by
      by_contra hc
      refine h ?_
      unfold fanApartF
      refine if_congr (by omega) rfl rfl
    rw [ite_eq_left h]
    rcases this with h | h
    · rw [ite_eq_left h]; split_ifs <;> linarith
    · rw [ite_eq_left h]; split_ifs <;> linarith
  · rw [ite_eq_right h]; split_ifs <;> linarith

/-- **Two changes**, in the columns `p ≤ q`: the shorter links are on the side `a` before `p` and behind `q`, and on the other side between them; together they are at most `D`.  Each way through the ladder costs at least `W`: for every choice `h` of a side in each gap, the links on these sides and the rungs where `h` changes. -/
structure FanApart (K : ℕ) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (a : Bool) (p q : ℕ) (W D : ℝ) : Prop where
  pq : p ≤ q
  le : q ≤ K
  short : ∀ j < K, rungsSide c lo (fanApartF a p q j) j ≤ rungsSide c lo (!fanApartF a p q j) j
  light : ∑ j ∈ Finset.range K, rungsSide c lo (fanApartF a p q j) j ≤ D
  way : ∀ h : ℕ → Bool, W ≤ ∑ j ∈ Finset.range K, rungsSide c lo (h j) j + fanHubsRungs c lo K h

/-- The rungs at the changes, read from right to left. -/
theorem fanApart_rungs_turn (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (h : ℕ → Bool) : fanHubsRungs (fun b j => c b (K - j)) lo K h = fanHubsRungs c lo K fun j => h (K - 1 - j) := by
  unfold fanHubsRungs
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  have e1 : rungsRung (fun b j => c b (K - j)) lo (K - 1 - 1 - j + 1) = rungsRung c lo (j + 1) := by
    change rungsRung c lo (K - (K - 1 - 1 - j + 1)) = _
    congr 1; omega
  rw [e1, show K - 1 - 1 - j + 1 = K - 1 - j by omega, show K - 1 - 1 - j = K - 1 - (j + 1) by omega]
  exact if_congr ne_comm rfl rfl

/-- The links on chosen sides, read from right to left. -/
theorem fanApart_links_turn (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (h : ℕ → Bool) : ∑ j ∈ Finset.range K, rungsSide (fun b j => c b (K - j)) lo (h j) j = ∑ j ∈ Finset.range K, rungsSide c lo (h (K - 1 - j)) j := by
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [fanApart_turned_side c lo _ (by omega), show K - 1 - (K - 1 - j) = j by omega]

/-- **Read from right to left** there are two changes again. -/
theorem FanApart.turn (d : FanApart K c lo a p q W D) : FanApart K (fun b j => c b (K - j)) lo a (K - q) (K - p) W D := by
  have h1 := d.pq
  have h2 := d.le
  have e : ∀ j < K, fanApartF a (K - q) (K - p) j = fanApartF a p q (K - 1 - j) := fun j hj => if_congr (by omega) rfl rfl
  refine ⟨by omega, Nat.sub_le _ _, fun j hj => ?_, ?_, fun h => ?_⟩
  · rw [fanApart_turned_side c lo _ hj, fanApart_turned_side c lo _ hj, e j hj]; exact d.short _ (by omega)
  · rw [fanApart_links_turn]
    refine (Finset.sum_congr rfl fun j hj => ?_).trans_le d.light
    have hj := Finset.mem_range.1 hj
    rw [e _ (by omega), show K - 1 - (K - 1 - j) = j by omega]
  · rw [fanApart_links_turn, fanApart_rungs_turn]; exact d.way _

/-- The way from the one short side to the other one at the change `p`, over the rung `i`. -/
noncomputable def fanApartJoin (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (a : Bool) (p i : ℕ) : ℝ := ∑ j ∈ Finset.Ico p i, rungsSide c lo a j + rungsRung c lo i + ∑ j ∈ Finset.Ico i p, rungsSide c lo (!a) j

variable [DecidableEq V]

omit [DecidableEq V] in
/-- A way along one side, in any direction. -/
theorem fanApart_leg (H : RungsLadder G B K c) (b : Bool) {x y : ℕ} (hx : x ≤ K) (hy : y ≤ K) : ∃ l, LooksWay G B (c b x) (c b y) l ∧ walkWeight lo l = ∑ j ∈ Finset.Ico x y, rungsSide c lo b j + ∑ j ∈ Finset.Ico y x, rungsSide c lo b j := by
  rcases le_total x y with h | h
  · obtain ⟨l, r1, r2, r3, r4⟩ := fanLadders_leg H b h hy
    exact ⟨_, r1, by rw [r3, Finset.Ico_eq_empty_of_le h, Finset.sum_empty, add_zero]⟩
  · obtain ⟨l, r1, r2, r3, r4⟩ := fanLadders_leg H b h hx
    exact ⟨_, r2, by rw [looks_reverse, r3, Finset.Ico_eq_empty_of_le h, Finset.sum_empty, zero_add]⟩

omit [DecidableEq V] in
/-- **Two cheap joins give a cheap way through the ladder.** -/
theorem fanApart_through (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (d : FanApart K c lo a p q W D) {i k : ℕ} (hi : i ≤ q) (hk : p ≤ k) (hkK : k ≤ K) : W ≤ D + fanApartJoin c lo a p i + fanApartJoin c lo (!a) q k := by
  have hpq := d.pq
  have hq := d.le
  have pos : ∀ b, ∀ j < K, 0 ≤ rungsSide c lo b j := fun b j hj => (hlo _ _ (H.side b hj)).le
  have pos' : ∀ b {x y : ℕ}, y ≤ K → 0 ≤ ∑ j ∈ Finset.Ico x y, rungsSide c lo b j := fun b {x y} hy => Finset.sum_nonneg fun j hj => pos b j ((Finset.mem_Ico.1 hj).2.trans_le hy)
  have r0 : ∀ i ≤ K, 0 ≤ rungsRung c lo i := fun i hi => (hlo _ _ (H.rung false hi)).le
  have l1 := d.light
  rw [fanApart_links c lo a hpq hq] at l1
  unfold fanApartJoin
  rw [Bool.not_not]
  have z1 := pos' a (x := 0) (y := p) (by omega)
  have z2 := pos' (!a) (x := p) (y := q) hq
  have z3 := pos' a (x := q) (y := K) le_rfl
  have z4 := pos' a (x := p) (y := i) (by omega)
  have z5 := pos' (!a) (x := i) (y := p) (by omega)
  have z6 := pos' (!a) (x := q) (y := k) hkK
  have z7 := pos' a (x := k) (y := q) hq
  have z8 := r0 i (by omega)
  have z9 := r0 k hkK
  by_cases h : i ≤ k
  · have b0 := d.way (fanApartF a i k)
    rw [fanApart_links c lo a h hkK] at b0
    have b1 := fanApart_rungs (a := a) H hlo (show i ≤ K by omega) hkK
    have b2 := fanApart_split (pos a) (x := 0) (z := i) p (by omega) (by omega)
    have b3 := fanApart_split (pos (!a)) (x := i) (z := k) p (by omega) hkK
    have b4 := fanApart_split (pos (!a)) (x := p) (z := k) q hq hkK
    have b5 := fanApart_split (pos a) (x := k) (z := K) q hq le_rfl
    linarith
  · have b0 := d.way (fanApartF a q q)
    rw [fanApart_links c lo a le_rfl hq, Finset.Ico_self, Finset.sum_empty] at b0
    have b1 : fanHubsRungs c lo K (fanApartF a q q) = 0 := Finset.sum_eq_zero fun j _ => by
      have : ∀ j, fanApartF a q q j = a := fun j => ite_eq_right (by omega)
      rw [this, this]; simp
    have b2 := fanApart_split (pos a) (x := 0) (z := q) p (by omega) (by omega)
    have b3 := fanApart_split (pos a) (x := p) (z := q) i (by omega) (by omega)
    have b4 := fanApart_sub (pos a) (show k ≤ i by omega) (le_refl q) hq
    linarith

variable [Fintype V]

/-- **The start is near to the first or to the second part of the short links**: on the side `a` up to column `p`, or on the other side from `p` to `q`. -/
theorem fanApart_first (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hT : ∃ T, ModesTour G B g e T) (d : FanApart K c lo a p q W D) (hD : 0 < D) (hW : 10 ^ 125 * D ≤ W)
    {l : List V} {x : ℕ} (hx : (x ≤ p ∧ LooksWay G B g (c a x) l) ∨ (p ≤ x ∧ x ≤ q ∧ LooksWay G B g (c (!a) x) l)) (hlD : walkWeight lo l ≤ D) : FanChangeGain G B lo θ g e (D / 2) := by
  have hpq := d.pq
  have hq := d.le
  have pos : ∀ b, ∀ j < K, 0 ≤ rungsSide c lo b j := fun b j hj => (hlo _ _ (H.side b hj)).le
  have pos' : ∀ b {x y : ℕ}, y ≤ K → 0 ≤ ∑ j ∈ Finset.Ico x y, rungsSide c lo b j := fun b {x y} hy => Finset.sum_nonneg fun j hj => pos b j ((Finset.mem_Ico.1 hj).2.trans_le hy)
  have l1 := d.light
  rw [fanApart_links c lo a hpq hq] at l1
  have z1 := pos' a (x := 0) (y := p) (by omega)
  have z2 := pos' (!a) (x := p) (y := q) hq
  have z3 := pos' a (x := q) (y := K) le_rfl
  have s1 : ∀ j < p, rungsSide c lo a j ≤ rungsSide c lo (!a) j := fun j hj => by
    have := d.short j (by omega); unfold fanApartF at this; rwa [ite_eq_right (by omega)] at this
  have s2 : ∀ j, p ≤ j → j < q → rungsSide c lo (!a) j ≤ rungsSide c lo a j := fun j j1 j2 => by
    have := d.short j (by omega); unfold fanApartF at this; rwa [ite_eq_left ⟨j1, j2⟩, Bool.not_not] at this
  have s3 : ∀ j, q ≤ j → j < K → rungsSide c lo a j ≤ rungsSide c lo (!a) j := fun j j1 j2 => by
    have := d.short j j2; unfold fanApartF at this; rwa [ite_eq_right (by omega)] at this
  -- the long links between the changes
  have long : W ≤ D + ∑ j ∈ Finset.Ico p q, rungsSide c lo a j := by
    have b0 := d.way (fanApartF a q q)
    rw [fanApart_links c lo a le_rfl hq, Finset.Ico_self, Finset.sum_empty] at b0
    have b1 : fanHubsRungs c lo K (fanApartF a q q) = 0 := Finset.sum_eq_zero fun j _ => by
      have : ∀ j, fanApartF a q q j = a := fun j => ite_eq_right (by omega)
      rw [this, this]; simp
    have b2 := fanApart_split (pos a) (x := 0) (z := q) p (by omega) (by omega)
    linarith
  by_cases hJ : ∀ i ≤ q, 10 ^ 60 * D ≤ fanApartJoin c lo a p i
  · have A : FanApartAt K c lo a 0 p q (10 ^ 60 * D) D := ⟨Nat.zero_le _, hpq, hq, fun j _ hj => s1 j hj, s2, by linarith, fun i _ hi => by
        have := hJ i (by omega); unfold fanApartJoin at this; rwa [Finset.Ico_eq_empty_of_le hi, Finset.sum_empty, zero_add] at this, fun i hi hi' => by
        have := hJ i hi'; unfold fanApartJoin at this; rw [Finset.Ico_eq_empty_of_le hi, Finset.sum_empty] at this; linarith, fun h => absurd h (lt_irrefl _), fun _ => by
        norm_num at hW ⊢; linarith⟩
    rcases hx with ⟨hx, hl⟩ | ⟨hx, hx', hl⟩
    · exact fanApart_near H h1 h2 hlo hT A hD le_rfl (Nat.zero_le _) hx hl hlD
    · exact fanApart_near_back H h1 h2 hlo hT A hD le_rfl hx hx' hl hlD
  push Not at hJ
  obtain ⟨i, hi, hJ⟩ := hJ
  -- the start is near to the second part
  obtain ⟨y, l', y1, y2, y3, y4⟩ : ∃ y l', p ≤ y ∧ y ≤ q ∧ LooksWay G B g (c (!a) y) l' ∧ walkWeight lo l' ≤ 10 ^ 61 * D := by
    rcases hx with ⟨hx, hl⟩ | ⟨hx, hx', hl⟩
    · obtain ⟨m1, u1, u2⟩ := fanApart_leg (lo := lo) H a (show x ≤ K by omega) (show i ≤ K by omega)
      obtain ⟨m2, v1, v2⟩ := fanApart_leg (lo := lo) H (!a) (show i ≤ K by omega) (show max i p ≤ K by omega)
      obtain ⟨n1, x1, x2, -⟩ := longRungs_glue hl u1
      obtain ⟨n2, y1, y2, -⟩ := longRungs_glue x1 (rungs_pair (H.rung a (show i ≤ K by omega)))
      obtain ⟨n3, z1', z2', -⟩ := longRungs_glue y1 v1
      refine ⟨max i p, n3, le_max_right _ _, by omega, z1', ?_⟩
      have b1 := fanApart_split (pos a) (x := x) (z := i) p (by omega) (by omega)
      have b2 := fanApart_sub (pos a) (Nat.zero_le x) (le_refl p) (by omega)
      have b3 := fanApart_sub (pos a) (Nat.zero_le i) hx (by omega)
      have b4 : ∑ j ∈ Finset.Ico i (max i p), rungsSide c lo (!a) j = ∑ j ∈ Finset.Ico i p, rungsSide c lo (!a) j := by
        rcases le_total i p with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h, Finset.Ico_self, Finset.Ico_eq_empty_of_le h]
      rw [z2', y2, x2, u2, v2, b4, Finset.Ico_eq_empty_of_le (le_max_left i p), Finset.sum_empty, rungs_pair_weight, rungs_rung lo]
      unfold fanApartJoin at hJ
      norm_num at hJ ⊢; linarith
    · exact ⟨x, l, hx, hx', hl, by norm_num; linarith⟩
  have hD' : 0 < 10 ^ 61 * D := by positivity
  have A : FanApartAt K c lo (!a) p q K (10 ^ 60 * (10 ^ 61 * D)) (10 ^ 61 * D) := by
    have hJ' : ∀ k, p ≤ k → k ≤ K → 10 ^ 60 * (10 ^ 61 * D) ≤ fanApartJoin c lo (!a) q k := fun k k1 k2 => by
      have := fanApart_through H hlo d hi k1 k2
      norm_num at hJ hW ⊢; linarith
    refine ⟨hpq, hq, le_rfl, fun j j1 j2 => by rw [Bool.not_not]; exact s2 j j1 j2, fun j j1 j2 => by rw [Bool.not_not]; exact s3 j j1 j2, by rw [Bool.not_not]; norm_num; linarith, fun k k1 k2 => ?_, fun k k1 k2 => ?_, fun _ => ?_, fun h => absurd h (lt_irrefl _)⟩
    · have := hJ' k k1 (by omega); unfold fanApartJoin at this; rwa [Finset.Ico_eq_empty_of_le k2, Finset.sum_empty, zero_add] at this
    · have := hJ' k (by omega) k2; unfold fanApartJoin at this; rw [Finset.Ico_eq_empty_of_le k1, Finset.sum_empty] at this; linarith
    · rw [Bool.not_not]; norm_num at hW ⊢; linarith
  exact (fanApart_near H h1 h2 hlo hT A hD' le_rfl y1 y2 y3 y4).mono (by norm_num; linarith)

/-- **The gain with two changes**, any two ends: the short links are together light against each way through the ladder. -/
theorem fanApart_heavy (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hT : ∃ T, ModesTour G B g e T) (hg : g ∈ B) (d : FanApart K c lo a p q W D) (hD : 0 < D) (hW : 10 ^ 157 * D ≤ W) :
    FanChangeGain G B lo θ g e (D / 2) := by
  have hpq := d.pq
  have hq := d.le
  have dD : FanApart K c lo a p q W (10 ^ 32 * D) := ⟨d.pq, d.le, d.short, d.light.trans (by norm_num; linarith), d.way⟩
  have hD' : 0 < 10 ^ 32 * D := by positivity
  have hW' : 10 ^ 125 * (10 ^ 32 * D) ≤ W := by norm_num at hW ⊢; linarith
  have less : (D : ℝ) / 2 ≤ 10 ^ 32 * D / 2 := by norm_num; linarith
  -- the three parts
  have P1 : ∀ {x l}, x ≤ p → LooksWay G B g (c a x) l → walkWeight lo l ≤ 10 ^ 32 * D → FanChangeGain G B lo θ g e (D / 2) := fun hx hl hw => (fanApart_first H h1 h2 hlo hT dD hD' hW' (Or.inl ⟨hx, hl⟩) hw).mono less
  have P2 : ∀ {x l}, p ≤ x → x ≤ q → LooksWay G B g (c (!a) x) l → walkWeight lo l ≤ 10 ^ 32 * D → FanChangeGain G B lo θ g e (D / 2) := fun hx hx' hl hw => (fanApart_first H h1 h2 hlo hT dD hD' hW' (Or.inr ⟨hx, hx', hl⟩) hw).mono less
  have P3 : ∀ {x l}, q ≤ x → x ≤ K → LooksWay G B g (c a x) l → walkWeight lo l ≤ 10 ^ 32 * D → FanChangeGain G B lo θ g e (D / 2) := fun {x l} hx hx' hl hw =>
    (fanApart_first H.turn h1 h2 hlo hT dD.turn hD' hW' (x := K - x) (l := l) (Or.inl ⟨by omega, by rwa [show K - (K - x) = x by omega]⟩) hw).mono less
  obtain ⟨b, y, hy, rfl⟩ := (H.mem g).1 hg
  have stay : walkWeight lo [c b y] ≤ 10 ^ 32 * D := by simpa [walkWeight] using hD'.le
  have hs := opposite_stay H b y hy
  have short : ∀ j < K, rungsSide c lo (fanApartF a p q j) j ≤ rungsSide c lo (!fanApartF a p q j) j := d.short
  by_cases hb : b = a
  · subst hb
    by_cases c1 : y ≤ p
    · exact P1 c1 hs stay
    by_cases c2 : q ≤ y
    · exact P3 c2 hy hs stay
    -- the long side between the changes
    have L := fanApart_long H h1 h2 hlo (b := !b) (u := p) (v := q) (y := y) (e := e) (by rwa [Bool.not_not]) hD (by omega) (by omega) hq fun j j1 j2 => by
      have := short j (by omega); unfold fanApartF at this; rwa [ite_eq_left ⟨j1, j2⟩] at this
    rw [Bool.not_not] at L
    rcases L with L | ⟨x, l, x1, x2, l1, l2⟩ | ⟨-, l, l1, l2⟩ | ⟨-, l, l1, l2⟩
    exacts [L, P2 x1 x2 l1 l2, P1 le_rfl l1 l2, P3 le_rfl hq l1 l2]
  · obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
    by_cases c1 : y < p
    · rcases fanApart_long H h1 h2 hlo (b := a) (u := 0) (v := p) (y := y) (e := e) hT hD (Nat.zero_le _) c1.le (by omega) fun j j1 j2 => by
        have := short j (by omega); unfold fanApartF at this; rwa [ite_eq_right (by omega)] at this with L | ⟨x, l, x1, x2, l1, l2⟩ | ⟨h, -⟩ | ⟨-, l, l1, l2⟩
      exacts [L, P1 x2 l1 l2, absurd h (lt_irrefl _), P2 le_rfl hpq l1 l2]
    by_cases c2 : y ≤ q
    · exact P2 (by omega) c2 hs stay
    · rcases fanApart_long H h1 h2 hlo (b := a) (u := q) (v := K) (y := y) (e := e) hT hD (by omega) hy le_rfl fun j j1 j2 => by
        have := short j (by omega); unfold fanApartF at this; rwa [ite_eq_right (by omega)] at this with L | ⟨x, l, x1, x2, l1, l2⟩ | ⟨-, l, l1, l2⟩ | ⟨h, -⟩
      exacts [L, P3 x1 x2 l1 l2, P2 hpq le_rfl l1 l2, absurd h (lt_irrefl _)]

/-- **The gain in every ladder with two changes of the short side** is an absolute part of the shortest way through it: `W / 10³³⁴`. -/
theorem fanApart_gain (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hg : g ∈ B) (he : e ∈ B) (d : FanApart K c lo a p q W D) : FanChangeGain G B lo θ g e (W / 10 ^ 334) := by
  have pos : ∀ b, ∀ j < K, 0 ≤ rungsSide c lo b j := fun b j hj => (hlo _ _ (H.side b hj)).le
  obtain ⟨W₀, w1, w2, w3⟩ := fanSides_gain H h1 h2 hlo hg he
  set M := ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j with hM
  have M0 : 0 ≤ M := Finset.sum_nonneg fun j hj => le_min (pos _ j (Finset.mem_range.1 hj)) (pos _ j (Finset.mem_range.1 hj))
  have hM' : ∑ j ∈ Finset.range K, rungsSide c lo (fanApartF a p q j) j = M := Finset.sum_congr rfl fun j hj => by
    have := d.short j (Finset.mem_range.1 hj)
    revert this
    cases fanApartF a p q j
    · exact fun this => (min_eq_left this).symm
    · exact fun this => (min_eq_right this).symm
  have big : (10 : ℝ) ^ 334 = 10 ^ 157 * 10 ^ 177 := by rw [← pow_add]
  by_cases c1 : 0 < W ∧ M ≤ W / 10 ^ 157
  · refine (fanApart_heavy H h1 h2 hlo ⟨_, w2 lo⟩ hg (D := W / 10 ^ 157) ⟨d.pq, d.le, d.short, hM'.trans_le c1.2, d.way⟩ (div_pos c1.1 (by positivity)) (by rw [mul_div_cancel₀ _ (by positivity)])).mono ?_
    rw [div_div]
    exact div_le_div_of_nonneg_left c1.1.le (by positivity) (by rw [big]; exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
  · refine FanChangeGain.mono (γ := M / (3 * 10 ^ 175)) ⟨W₀, w1, w2, w3⟩ ?_
    rcases le_or_gt W 0 with h | h
    · exact (div_nonpos_of_nonpos_of_nonneg h (by positivity)).trans (div_nonneg M0 (by positivity))
    · have h3 : W / 10 ^ 157 < M := not_le.1 fun h' => c1 ⟨h, h'⟩
      refine le_trans ?_ (div_le_div_of_nonneg_right h3.le (by positivity))
      rw [div_div]
      exact div_le_div_of_nonneg_left h.le (by positivity) (by rw [big]; exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity))

end Two

/-! ## The plan with two changes -/

section Plan

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {B : Finset V} {K p q : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {g e : V}

omit [DecidableEq V] [Fintype V] in
/-- Among all choices of a side in each gap one gives the cheapest way through the ladder. -/
theorem fanApart_least (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (K : ℕ) : ∃ h : ℕ → Bool, ∀ h' : ℕ → Bool, ∑ j ∈ Finset.range K, rungsSide c lo (h j) j + fanHubsRungs c lo K h ≤ ∑ j ∈ Finset.range K, rungsSide c lo (h' j) j + fanHubsRungs c lo K h' := by
  classical
  let ext : (Fin K → Bool) → ℕ → Bool := fun u j => if hj : j < K then u ⟨j, hj⟩ else false
  obtain ⟨u, -, hu⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin K → Bool)) (fun u => ∑ j ∈ Finset.range K, rungsSide c lo (ext u j) j + fanHubsRungs c lo K (ext u)) ⟨fun _ => false, Finset.mem_univ _⟩
  refine ⟨ext u, fun h' => (hu (fun j => h' j) (Finset.mem_univ _)).trans_eq ?_⟩
  have e : ∀ j < K, ext (fun j => h' j) j = h' j := fun j hj => dite_eq_left hj
  refine congrArg₂ _ (Finset.sum_congr rfl fun j hj => by rw [e j (Finset.mem_range.1 hj)]) (Finset.sum_congr rfl fun j hj => ?_)
  have hj := Finset.mem_range.1 hj
  rw [e j (by omega), e (j + 1) (by omega)]

/-- **The plan for every ladder with two changes of the short side**, any two ends.  Either the cheapest way through the ladder is light against every tour, and then the changes of this way are light (`FanHubs.plan`), or the gain is a part of a tour. -/
theorem fanApart_plan (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hg : g ∈ B) (he : e ∈ B) (a : Bool) (hpq : p ≤ q) (hq : q ≤ K)
    (hs : ∀ j < K, rungsSide c lo (fanApartF a p q j) j ≤ rungsSide c lo (!fanApartF a p q j) j) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - 1 / 10 ^ 547) W := by
  have pos : ∀ b, ∀ j < K, 0 ≤ rungsSide c lo b j := fun b j hj => (hlo _ _ (H.side b hj)).le
  obtain ⟨h, hh⟩ := fanApart_least c lo K
  set S := ∑ j ∈ Finset.range K, rungsSide c lo (h j) j with hS
  set R := fanHubsRungs c lo K h with hR
  have S0 : 0 ≤ S := Finset.sum_nonneg fun j hj => pos _ j (Finset.mem_range.1 hj)
  have R0 : 0 ≤ R := Finset.sum_nonneg fun j hj => by
    have := Finset.mem_range.1 hj
    split_ifs
    exacts [(hlo _ _ (H.rung false (show j + 1 ≤ K by omega))).le, le_rfl]
  by_cases hL : ∀ Q, ModesTour G B g e Q → 10 ^ 212 * (S + R) ≤ walkWeight lo Q
  · have hF : FanHubs 10 G B lo g e := ⟨K, c, h, H, fun Q hQ => by
      have b2 : 0 ≤ ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j := Finset.sum_nonneg fun j hj => le_min (pos _ j (Finset.mem_range.1 hj)) (pos _ j (Finset.mem_range.1 hj))
      have b3 := hL Q hQ
      norm_num at b3 ⊢; linarith, fun Q hQ => by
      have b3 := hL Q hQ
      norm_num at b3 ⊢; linarith⟩
    refine fanWays_mono hlo (sub_le_sub_left ?_ θ) (hF.plan (by norm_num) hg he h1 h2 hlo)
    exact one_div_le_one_div_of_le (by positivity) (by rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  · push Not at hL
    obtain ⟨Q, hQ, hL⟩ := hL
    refine fanWays_mono hlo (sub_le_sub_left ?_ θ) (fanWays_of_gain (C := 10 ^ 546) h2 (by linarith) hlo (one_le_pow₀ (by norm_num)) hQ (γ := (S + R) / 10 ^ 334) ?_ (fanApart_gain H h1 h2 hlo hg he (a := a) (p := p) (q := q) ⟨hpq, hq, hs, le_rfl, hh⟩))
    · refine one_div_le_one_div_of_le (by positivity) ?_
      rw [show (10 : ℝ) ^ 547 = 10 * 10 ^ 546 from pow_succ' _ _]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    · refine hL.le.trans (le_of_eq ?_)
      rw [show (10 : ℝ) ^ 546 = 10 ^ 212 * 10 ^ 334 from by rw [← pow_add], mul_assoc, mul_div_cancel₀ _ (by positivity)]

end Plan

/-! ## Other changes at light rungs -/

section Twist

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ η : ℝ} {g e : V}

/-- **From the twisted ladder back to the true one.**  From each column of change of `s` on, the names of the sides are exchanged.  If the ladder with the new names has a plan with a gain of `10 η`, then the true ladder has one with a gain of `η`, provided that the rungs at these columns are light.
(In the twisted ladder both side links of a gap are dearer by the same number `x j`.  This is `fanHubs_plan` for any plan of the twisted ladder, not only for that of `FanSides`.) -/
theorem fanApart_twist (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (s : ℕ → Bool) (hη : 0 < η) (hη' : η ≤ 1 / 100) (hS : ∀ Q, ModesTour G B g e Q → 1000 * ∑ i ∈ Finset.range (K + 1), fanHubsCost c lo s i ≤ η * walkWeight lo Q)
    (hg : g ∈ B) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2)
    (hplan : ∀ (G' : SimpleGraph V) (c' : Bool → ℕ → V) (lo' : Sym2 V → ℝ) (x : ℕ → ℝ), RungsLadder G' B K c' → (∀ a b, BranchLink G' B a b → 0 < lo' s(a, b)) → (∀ a, ∀ j < K, rungsSide c' lo' a j = rungsSide c lo (a ^^ s j) j + x j) →
      ∃ W, ModesPlan G' (ChordsOk G' B lo' θ) B g e (θ - 10 * η) W) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - η) W := by
  obtain ⟨κ, σ, h0, hκ, σ1, σ2⟩ := fanHubs_tables H hlo s
  have H' := fanHubs_ladder H s
  set c' := fanHubsTwist c s with hc'
  set G' := fanHubsGraph K c' with hG'
  set k := fanHubsCost c lo s with hk
  have k0 : ∀ i ≤ K, 0 ≤ k i := fanHubs_cost_nonneg H hlo s
  set S := ∑ i ∈ Finset.range (K + 1), k i with hSd
  have ex0 : ∀ u v, 0 ≤ fanHubsExtra κ s(u, v) := fun u v => add_nonneg (h0 u) (h0 v)
  -- the walk of the twisted ladder, followed in the true one
  have down := fun u v (h : BranchLink G' B u v) => fanHubs_down (lo := lo) H h0 hκ σ1 σ2 h
  have stepA : ∀ u v, ∃ Y, BranchLink G' B u v → LooksWay G B u v (u :: Y) ∧ v ∈ Y ∧ (∀ y, FanHubsNear K c s v y → y ∈ Y) ∧ ∀ (t : ℝ) (w : Sym2 V → ℝ), 0 ≤ t → (∀ a b, BranchLink G B a b → w s(a, b) ≤ t * lo s(a, b)) →
      walkWeight w (u :: Y) ≤ fanHubsWeight κ σ t w s(u, v) := fun u v => by
    by_cases h : BranchLink G' B u v
    · obtain ⟨-, l, l1, l2⟩ := down u v h
      obtain ⟨Y, rfl, hY⟩ := fanHubs_cons l1 h.1.ne
      obtain ⟨L, m1, m2, m3⟩ := fanHubs_look (lo := lo) (s := s) H h0 hκ h.2.2
      obtain ⟨g1, g2⟩ := fanHubs_glue l1 m1
      refine ⟨Y ++ L, fun _ => ⟨g1, List.mem_append_left _ hY, fun y hy => ?_, fun t w ht hw => ?_⟩⟩
      · rcases List.mem_cons.1 (m2 y hy) with rfl | h
        · exact List.mem_append_left _ hY
        · exact List.mem_append_right _ h
      · rw [g2, fanHubsWeight]
        change _ ≤ _ + t * (3 * (κ u + κ v))
        have := l2 t w ht hw
        have := m3 t w ht hw
        have := mul_nonneg ht (h0 u)
        linarith
    · exact ⟨[], fun h' => absurd h' h⟩
  choose A hA' using stepA
  -- the walk of the true ladder, followed in the twisted one
  have stepU : ∀ u v, ∃ Y, BranchLink G B u v → LooksWay G' B u v (u :: Y) ∧ v ∈ Y ∧ ∀ (t : ℝ) (w : Sym2 V → ℝ), 0 ≤ t → (∀ a b, BranchLink G B a b → w s(a, b) ≤ t * lo s(a, b)) →
      walkWeight (fanHubsWeight κ σ t w) (u :: Y) ≤ 1 * w s(u, v) + 10 * t * fanHubsExtra κ s(u, v) := fun u v => by
    by_cases h : BranchLink G B u v
    · obtain ⟨l, l1, l2⟩ := fanHubs_up (lo := lo) H h0 hκ σ1 σ2 h
      obtain ⟨Y, rfl, hY⟩ := fanHubs_cons l1 h.1.ne
      exact ⟨Y, fun _ => ⟨l1, hY, fun t w ht hw => by rw [one_mul]; exact l2 t w ht hw⟩⟩
    · exact ⟨[], fun h' => absurd h' h⟩
  choose U hU using stepU
  have tour : ∀ {G₁ : SimpleGraph V} {Q : List V}, ModesTour G₁ B g e Q → ∃ l, Q = g :: l := fun {G₁ Q} hQ => by
    have := hQ.head
    cases Q with
    | nil => simp at this
    | cons a l => simp at this; exact ⟨l, by rw [this]⟩
  have full : ∀ {l l' : List V}, (∀ v ∈ B, v ∈ g :: l) → (∀ x ∈ l, x ∈ l') → ∀ v ∈ B, v ∈ g :: l' := fun h h' v hv => by
    rcases List.mem_cons.1 (h v hv) with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (h' v h)
  -- the twisted ladder
  set lo' := fanHubsWeight κ σ 1 lo with hlo'
  have pos' : ∀ a b, BranchLink G' B a b → 0 < lo' s(a, b) := fun a b h => by
    obtain ⟨⟨x, y, h3, h4⟩, -⟩ := down a b h
    have := hlo x y h3
    have := ex0 a b
    rw [hlo', fanHubsWeight, h4]; linarith
  obtain ⟨W', hW'⟩ := hplan G' c' lo' (fun j => 3 * (k j + k (j + 1))) H' pos' fun a j hj => by
    change lo (σ s(c' a j, c' a (j + 1))) + 1 * (3 * (κ (c (a ^^ s j) j) + κ (c (a ^^ s (j + 1)) (j + 1)))) = _
    rw [σ1 a j hj, hκ _ _ hj.le, hκ _ _ hj, one_mul]; rfl
  obtain ⟨L, m1, m2, m3⟩ := fanHubs_look (lo := lo) (s := s) H h0 hκ hg
  have t0 : 0 ≤ θ := by linarith
  refine ⟨fun w => (g :: L) ++ fanHubsGo A g (W' (fanHubsWeight κ σ θ w)).tail, fanHubs_online (T := fanHubsWeight κ σ θ) (N := FanHubsNear K c s) hW'.online hW'.tour m2 (fun u v h => (hA' u v h).2.2.1) ?_, fun w => ?_, fun w hw Z hZ => ?_⟩
  · intro w w' x E hx hne
    obtain ⟨y, y1, y2⟩ := fanHubs_known σ1 σ2 hx
    exact ⟨σ E, fun h => hne (by simp only [fanHubsWeight, h]), y, y1, y2⟩
  · -- a tour, for all weights
    have hQ := hW'.tour (fanHubsWeight κ σ θ w)
    obtain ⟨l, hl⟩ := tour hQ
    rw [hl] at hQ ⊢
    obtain ⟨q1, -, q3⟩ := fanHubs_go (w := 0) (w' := fanHubsWeight κ σ 0 0) (fun u v h => ⟨(hA' u v h).1, (hA' u v h).2.1, (hA' u v h).2.2.2 0 0 le_rfl fun a b _ => by simp⟩) l g (looks_way hQ)
    have := (fanHubs_glue m1 q1).1
    refine this.tour fun v hv => ?_
    rcases List.mem_cons.1 (full (fun v => (hQ.mem v).2) q3 v hv) with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ h)
  · -- the price
    have hwu : ∀ a b, BranchLink G B a b → w s(a, b) ≤ θ * lo s(a, b) := fun a b h => (hw a b h).2
    have hw0 : ∀ a b, BranchLink G B a b → 0 < w s(a, b) := fun a b h => (hlo a b h).trans_le (hw a b h).1
    obtain ⟨P, hP, hmin⟩ := chords_shortest ⟨Z, hZ⟩ hw0
    have hZP := hmin Z hZ
    have hQ := hW'.tour (fanHubsWeight κ σ θ w)
    obtain ⟨l, hl⟩ := tour hQ
    have hok : ChordsOk G' B lo' θ (fanHubsWeight κ σ θ w) := fun a b h => by
      obtain ⟨⟨x, y, h3, h4⟩, -⟩ := down a b h
      obtain ⟨w1, w2⟩ := hw x y h3
      have x0 := ex0 a b
      have x1 := mul_le_mul_of_nonneg_right (show 1 ≤ θ by linarith) x0
      rw [hlo', fanHubsWeight, fanHubsWeight, h4]
      constructor <;> linarith
    -- back: the best tour in the twisted ladder
    obtain ⟨p, rfl⟩ := tour hP
    obtain ⟨p1, p2, p3⟩ := fanHubs_go (w := fanHubsWeight κ σ θ w) (w' := fun E => 1 * w E + 10 * θ * fanHubsExtra κ E) (fun u v h => ⟨(hU u v h).1, (hU u v h).2.1, (hU u v h).2.2 θ w t0 hwu⟩) p g (looks_way hP)
    rw [fanLadders_lin, one_mul] at p2
    have p4 := fanHubs_extra_le (s := s) H hlo hκ hP (fanLadders_two H hw0 hP hmin)
    have c1 := hW'.cost _ hok _ (p1.tour (full (fun v => (hP.mem v).2) p3))
    -- forth
    rw [hl] at hQ c1
    rw [hl, List.tail_cons]
    obtain ⟨q1, q2, -⟩ := fanHubs_go (w := w) (w' := fanHubsWeight κ σ θ w) (fun u v h => ⟨(hA' u v h).1, (hA' u v h).2.1, (hA' u v h).2.2.2 θ w t0 hwu⟩) l g (looks_way hQ)
    rw [List.cons_append, (fanHubs_glue m1 q1).2]
    have c2 := m3 θ w t0 hwu
    have kg : κ g ≤ S := by
      obtain ⟨a, j, hj, rfl⟩ := (H.mem g).1 hg
      rw [hκ _ _ hj]
      exact Finset.single_le_sum (f := k) (fun i hi => k0 i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    have S0 : 0 ≤ S := Finset.sum_nonneg fun i hi => k0 i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    set X := walkWeight w (g :: p) with hX
    have d1 : 1000 * S ≤ η * X := (hS _ hP).trans (mul_le_mul_of_nonneg_left ((walkWeight_le_mul (c := 1) (fun a b h => by rw [one_mul]; exact (hw a b h).1) _ hP.chain).trans_eq (one_mul _)) hη.le)
    have d2 : walkWeight (fanHubsWeight κ σ θ w) (g :: fanHubsGo U g p) ≤ X + 240 * S := by
      have := mul_le_mul_of_nonneg_left p4 (show 0 ≤ 10 * θ by linarith)
      have := mul_le_mul_of_nonneg_right h2 S0
      linarith
    have d3 := mul_le_mul_of_nonneg_left d2 (show 0 ≤ θ - 10 * η by linarith)
    have d4 : (θ - 10 * η) * (240 * S) ≤ 480 * S := by
      have := mul_le_mul_of_nonneg_right (show θ - 10 * η ≤ 2 by linarith) (show 0 ≤ 240 * S by linarith)
      linarith
    have d5 : θ * κ g ≤ 2 * S := (mul_le_mul_of_nonneg_left kg t0).trans (mul_le_mul_of_nonneg_right h2 S0)
    have d6 : (θ - η) * X ≤ (θ - η) * walkWeight w Z := mul_le_mul_of_nonneg_left hZP (by linarith)
    have d7 : (θ - 10 * η) * (X + 240 * S) = θ * X - 10 * (η * X) + (θ - 10 * η) * (240 * S) := by ring
    have d8 : (θ - η) * X = θ * X - η * X := by ring
    linarith

omit [DecidableEq V] [Fintype V] in
/-- The rungs at the changes of `f` other than `p` and `q`. -/
def fanApartRest (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (K : ℕ) (f : ℕ → Bool) (p q : ℕ) : ℝ := ∑ j ∈ Finset.range (K - 1), if f j ≠ f (j + 1) ∧ j + 1 ≠ p ∧ j + 1 ≠ q then rungsRung c lo (j + 1) else 0

/-- **The plan for every ladder with at most two heavy changes of the short side**, and any number of light ones; any two ends. -/
theorem fanApart_plan_light (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hg : g ∈ B) (he : e ∈ B) (f : ℕ → Bool) {p q : ℕ} (hpq : p < q) (hq : q ≤ K)
    (hfp : 0 < p → f (p - 1) ≠ f p) (hfq : q < K → f (q - 1) ≠ f q) (hs : ∀ j < K, rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j) (hS : ∀ Q, ModesTour G B g e Q → 10 ^ 551 * fanApartRest c lo K f p q ≤ walkWeight lo Q) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - 1 / 10 ^ 548) W := by
  let h : ℕ → Bool := fun j => f j ^^ fanApartF false p q j
  have hh : fanHubsRungs c lo K h = fanApartRest c lo K f p q := Finset.sum_congr rfl fun j hj => by
    have hj := Finset.mem_range.1 hj
    refine if_congr ?_ rfl rfl
    by_cases e1 : j + 1 = p
    · have k1 := hfp (by omega)
      rw [show p - 1 = j by omega, ← e1] at k1
      have k2 : fanApartF false p q j = false := ite_eq_right (by omega)
      have k3 : fanApartF false p q (j + 1) = true := ite_eq_left (by omega)
      simp only [h, k2, k3]
      revert k1; cases f j <;> cases f (j + 1) <;> simp [e1]
    by_cases e2 : j + 1 = q
    · have k1 := hfq (by omega)
      rw [show q - 1 = j by omega, ← e2] at k1
      have k2 : fanApartF false p q j = true := ite_eq_left (by omega)
      have k3 : fanApartF false p q (j + 1) = false := ite_eq_right (by omega)
      simp only [h, k2, k3]
      revert k1; cases f j <;> cases f (j + 1) <;> simp [e2]
    have k2 : fanApartF false p q j = fanApartF false p q (j + 1) := if_congr (by omega) rfl rfl
    simp only [h, k2]
    cases f j <;> cases f (j + 1) <;> cases fanApartF false p q (j + 1) <;> simp [e1, e2]
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / 10 ^ 548 := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have η1 : η * 10 ^ 548 = 1 := by rw [hη, one_div, inv_mul_cancel₀ (by positivity)]
  have η2 : 10 * η = 1 / 10 ^ 547 := by
    rw [hη, show (10 : ℝ) ^ 548 = 10 * 10 ^ 547 from pow_succ' _ _]; field_simp
  rw [← hη]
  refine fanApart_twist H hlo (fun j => h (min j (K - 1))) η0 ?_ (fun Q hQ => ?_) hg h1 h2 fun G' c' lo' x H' pos' hx => ?_
  · rw [hη]
    exact one_div_le_one_div_of_le (by norm_num) ((show (100 : ℝ) ≤ 10 ^ 2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  · rw [fanHubs_cost_sum, hh]
    have a1 := hS Q hQ
    have a2 : (10 : ℝ) ^ 551 = 10 ^ 548 * 1000 := by rw [show (551 : ℕ) = 548 + 3 from rfl, pow_add _ 548 3]; norm_num only
    rw [a2] at a1
    generalize (10 : ℝ) ^ 548 = y at a1 η1
    have a3 := mul_le_mul_of_nonneg_left a1 η0.le
    rwa [show η * (y * 1000 * fanApartRest c lo K f p q) = (η * y) * (1000 * fanApartRest c lo K f p q) by ring, η1, one_mul] at a3
  · rw [η2]
    refine fanApart_plan H' h1 h2 pos' hg he false hpq.le hq fun j hj => ?_
    rw [hx _ j hj, hx _ j hj, show min j (K - 1) = j by omega]
    have := hs j hj
    have e1 : (fanApartF false p q j ^^ h j) = f j := by dsimp only [h]; cases f j <;> cases fanApartF false p q j <;> rfl
    have e2 : (!fanApartF false p q j ^^ h j) = !f j := by dsimp only [h]; cases f j <;> cases fanApartF false p q j <;> rfl
    rw [e1, e2]; linarith

end Twist

/-! ## The ratio -/

section Ratio

variable {I : Instance} {K p q : ℕ}

/-- **Every ladder with at most two heavy changes of the short side, any two ends.**  `f j` is a side with the shorter link in gap `j`, by any factor.  `f` may change in the columns `p < q` (`p = 0` or `q = K`: no change there), with rungs of any weight there; the rungs at its other changes, in any number, are together at most `10⁻⁵⁵¹` times every tour.
Nothing is asked of the other rungs, of the long links, or of `s` and `t`: they may lie on the two sides of one or of both heavy changes, or on a long side with a heavy rung. -/
theorem fanApart_ratio {c : Bool → ℕ → Fin I.known.n} (H : RungsLadder I.known.G Finset.univ K c) (f : ℕ → Bool) (hpq : p < q) (hq : q ≤ K) (hfp : 0 < p → f (p - 1) ≠ f p) (hfq : q < K → f (q - 1) ≠ f q)
    (hs : ∀ j < K, rungsSide c I.known.lo (f j) j ≤ rungsSide c I.known.lo (!f j) j) (hS : ∀ Q, ModesTour I.known.G Finset.univ I.known.s I.known.t Q → 10 ^ 551 * fanApartRest c I.known.lo K f p q ≤ walkWeight I.known.lo Q)
    (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 10 ^ 548)) I ≤ min I.known.vartheta 2 - 1 / 10 ^ 548 := by
  have h3 : (1 : ℝ) / 10 ^ 548 < 1 := by
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ (by norm_num) (by decide)
  exact fanManyGates_rule h2 h3 (fanApart_plan_light H h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) (Finset.mem_univ _) (Finset.mem_univ _) f hpq hq hfp hfq hs hS)

/-- **Every ladder whose short side changes exactly twice, any two ends**: the shorter links are on the side `a` before column `p` and behind column `q`, and on the other side between them.  Nothing else is asked. -/
theorem fanApart_ratio_two {c : Bool → ℕ → Fin I.known.n} (H : RungsLadder I.known.G Finset.univ K c) (a : Bool) (hpq : p ≤ q) (hq : q ≤ K) (hl : ∀ j < K, j < p ∨ q ≤ j → rungsSide c I.known.lo a j ≤ rungsSide c I.known.lo (!a) j)
    (hm : ∀ j, p ≤ j → j < q → rungsSide c I.known.lo (!a) j ≤ rungsSide c I.known.lo a j) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 10 ^ 547)) I ≤ min I.known.vartheta 2 - 1 / 10 ^ 547 := by
  have h3 : (1 : ℝ) / 10 ^ 547 < 1 := by
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ (by norm_num) (by decide)
  refine fanManyGates_rule h2 h3 (fanApart_plan H h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) (Finset.mem_univ _) (Finset.mem_univ _) a hpq hq fun j hj => ?_)
  unfold fanApartF
  by_cases h : p ≤ j ∧ j < q
  · rw [ite_eq_left h, Bool.not_not]; exact hm j h.1 h.2
  · rw [ite_eq_right h]; exact hl j hj (by omega)

/-- **The instances**: `n` gaps, any columns `p ≤ q ≤ n` for the two changes; short links `ε j > 0` on the side `false` before `p` and behind `q` and on the side `true` between them, any long links `l j ≥ ε j` on the other sides, any rungs `r > 0`, so also heavy rungs `r p`, `r q`; any two different nodes for `s` and `t`. -/
theorem fanApart_example {n : ℕ} (hpq : p ≤ q) (hq : q ≤ n) {r ε l : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hε : ∀ j, 0 < ε j) (hl : ∀ j, ε j ≤ l j) {θ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) {a b : Bool} {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) (hne : (a, i) ≠ (b, k)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = if p ≤ j ∧ j < q then ε j else l j) ∧
      (∀ j < n, rungsSide c I.lo false j = if p ≤ j ∧ j < q then l j else ε j) ∧ I.s = c a i ∧ I.t = c b k ∧ ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 10 ^ 547)) J ≤ min θ 2 - 1 / 10 ^ 547 := by
  have l0 : ∀ j, 0 < l j := fun j => (hε j).trans_le (hl j)
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) (r := r) (α := fun j => if p ≤ j ∧ j < q then l j else ε j) (β := fun j => if p ≤ j ∧ j < q then ε j else l j) hr (fun j => by split_ifs; exacts [l0 j, hε j])
    (fun j => by split_ifs; exacts [hε j, l0 j]) (by linarith : 1 ≤ θ) hi hk hne
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have := fanApart_ratio_two (I := ⟨_, w, h'⟩) H false hpq hq (fun j hj h3 => by
    change rungsSide c I'.lo false j ≤ rungsSide c I'.lo true j
    rw [e2 j hj, e3 j hj, ite_eq_right (by omega), ite_eq_right (by omega)]; exact hl j) (fun j h3 h4 => by
    change rungsSide c I'.lo true j ≤ rungsSide c I'.lo false j
    rw [e2 j (by omega), e3 j (by omega), ite_eq_left ⟨h3, h4⟩, ite_eq_left ⟨h3, h4⟩]; exact hl j) (h1.trans hv.ge) (hv.le.trans h2)
  rwa [hv] at this

end Ratio

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanApart
