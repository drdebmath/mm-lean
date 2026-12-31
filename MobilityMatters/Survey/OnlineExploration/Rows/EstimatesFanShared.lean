module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanMany
@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders with any number of changes of the short side between `s` and `t`, one constant, for heavy links of comparable size

Hub task #7733 (continues `EstimatesFanMany`, #7721), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances, and one example; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  The task asks for one absolute gain on ladders with any number of changes between `s` and `t`.
**This is reached if the rungs and the longer side links between `s` and `t` are of one size, up to a factor `M`** (items (1) and (2) of the task); the gain depends on `M` only.  **It is not reached for mixed sizes** (item (3)).

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  A *change* is a column where the shorter side link moves to the other side.  `5/3 ≤ ϑ ≤ 2`.

1. **The ratio** (`fanShared_ratio`): between the columns of `s` and `t` the rungs and the longer side link of each gap have lower ends in `[D, M D]`, for any `D > 0` and a natural number `M ≥ 1`.  Then the ratio is at most `min(ϑ, 2) - 10^-(311808 M + 3700)`.
   Nothing is asked of the shorter side links there, of the number of changes and columns, or of the ladder before and behind these columns.  `fanShared_ratio_equal` is the case of equal heavy links (`M = 1`, gain `10⁻³¹⁵⁵⁰⁸`), `fanShared_example` gives the instances.
2. **The lemma on two walks** (`fanShared_core`), in the form that holds: let `P` be a walk of least price and `Z` any walk, with `n` changes between the ends.  Then `Z` is dearer than `P` by `D n / 2`, up to `7` times the short links, `32 M D`, and `12 M D` for each long link or rung that both walks use.
   So two nearly best walks share a constant part of the heavy links, or `n` is small against the tour, and then `s` and `t` are near to each other.
3. **The lemma as proposed in #7721 is false if rungs may be light** (`fanShared_apart`): in a ladder with rungs `1` and `ε` in turn, long links `1`, short links `ε` and a change in every column there are two walks of price at most `n + (5 n + 2) ε`, where every way from `s` to `t` costs at least `n`.
   They share no link of price `1`, and each side has a link of price `1` in any two neighbouring gaps.  This does not say that a robot cannot gain there; for a fixed `ε` it gains by result 1 with `M ≥ 1 / ε`.

## Proof

*Counting* (`fanShared_count`).  Put nodes into one group if short links join them.  Between the columns `x` and `y` there are `y - x + 2` groups, and `2 (y - x) - 1` long links and inner rungs.  A walk through all groups uses at least `y - x - 1` of these.  So two walks leave out at most one link more than they share.

*Parity* (`fanShared_node`, `fanShared_change`).  At a change the long link before it, its rung and the long link behind it separate `s` from `t`.  Each walk passes there an odd number of times.  If exactly one walk uses each of the three links, there is one passage more than needed.
At an inner node of the long side with such links one walk has only one of the three and uses it twice.

*Four walks at once* (`fanShared_four`).  Going from column to column, keep the least prices `α` (on the short side, all done), `δ₁` (on the long side, the short side of this run still to be visited) and `δ₂` (on the long side, all done).  At a change `α → α` pays the rung, `α → δ₁` the long link, `δ₁ → δ₂` both, `δ₂ → α` nothing.
At a column without a change `α → α` pays twice the rung, or twice a long link next to the node; the other two pay the long link.  So `2 α + δ₁ + δ₂` grows by twice each link that has to be used, and by twice the second passage at an inner node.
If the extra passage at a change is the second passage of the node next to it, then `α → δ₂` or `δ₁ → α` at that node saves the rung of the change.  Hence four times the least price is at most twice what `P` and `Z` pay, less `D` for each change (`fanShared_account`).

*Outside* (`fanShared_outer`).  What a walk does before column `x` is folded to a closed walk, for the price of a constant number of rungs.

*The plan* (`fanShared_right_plan`).  At most `256 M` changes: `fanMany_plan`.  `s` and `t` near to each other: `fanEnds_near`.  Short links not light: `fanSides_gain`.  Otherwise the robot follows the walk of least price (`fanShared_follow`): an offline walk is dearer, or it shares links with it, and shared links gain.

No program was run for this file.

## Status

"Ladder data" means: `RungsLadder`, lower ends `> 0` on the links.  "Even data" means: `x < y ≤ K`, `D > 0`, long links in `[D, U]` in the gaps `x, …, y - 1`, rungs at least `D` strictly between the columns `x` and `y` and at most `U` from `x` to `y`.

| source | Lean | status |
|---|---|---|
| (none) a function by column and side | `fanShared_extend` | PROVED (hypothesis: `RungsLadder`) |
| (none) excursions along given links, any graph | `fanShared_fill` | PROVED (hypotheses: the links `X` have prices `≥ 0`, a way, each node of `T` joined by `X` to a node of the way) |
| (none) one step of a walk that is done with the columns behind | `fanShared_step`, `FanSharedSt.mono` | PROVED (hypotheses: such a walk; for the first a way to the next column, prices `≥ 0` on the new links, and the other node of the column visited, joined to a node visited or still to be visited, or joined to the column before) |
| (none) the six kinds of steps | `fanShared_over`, `fanShared_along`, `fanShared_right`, `fanShared_left`, `fanShared_long`, `fanShared_done` | PROVED (hypotheses: `RungsLadder`, such a walk, the next column in the ladder; lower ends `> 0` for `_along`, `_right`, `_left`; the gap between `x` and `y` for `_long`, `_done`; nothing left behind for `_left`, `_done`) |
| (none) a link read backwards | `fanShared_swap` | PROVED (no hypothesis) |
| (none) four walks at once | `fanShared_four` | PROVED (hypotheses: ladder data, `x < y ≤ K`, `S` at least the short links together, `k` names a second way only at columns without a change strictly between `x` and `y`, and never one link from both ends) |
| (none) the columns before the start | `fanShared_outer` | PROVED (hypotheses: ladder data, a tour from column `x` to a column `k ≥ x`, a price list `ψ ≥ 0` that is at least the lower ends before column `x`, `D > 0`) |
| (none) a tour read backwards | `fanShared_reverse` | PROVED (hypothesis: a tour) |
| (none) the whole tour | `fanShared_whole` | PROVED (hypotheses: ladder data, `x ≤ y ≤ K`, a walk that is done with the columns `x, …, y - 1`, a tour with the same ends, price lists `≥ 0` that are at least the lower ends before `x` and behind `y`, `D > 0`) |
| (none) used links, groups | `fanShared_use`, `fanShared_mem`, `fanShared_groups` | PROVED (hypotheses: a walk along links and a used link; a link that is counted; a walk with a node) |
| (none) the numbers of the groups | `fanShared_no_le`, `fanShared_no_short`, `fanShared_no_long` | PROVED (hypothesis: the column is at most, or at least, `x`) |
| (none) the number of used links | `fanShared_count` | PROVED (hypotheses: `RungsLadder`, `x ≤ y ≤ K`, a tour) |
| (none) parity | `fanShared_parity`, `fanShared_node`, `fanShared_change`, `fanShared_pair` | PROVED (hypotheses: `RungsLadder`, a tour with ends in the ladder; for `_node` no end in this inner column; for `_change` the start before and the end behind it; for `_pair` four links not used, and the conclusion is `False`) |
| (none) the account | `fanShared_shift`, `fanShared_account` | PROVED (hypotheses: a function `≥ 0`; and numbers with the parities, the count and the pairs above, prices in `[D, U]`, `D > 0`, short links `≥ 0`, `x < y`) |
| (none) what a walk pays between, before and behind | `fanShared_parts` | PROVED (hypotheses: ladder data, `x ≤ y ≤ K`) |
| (none) **two walks** (item (1), one size up to a factor) | `fanShared_core` | PROVED (hypotheses: ladder data, even data, `P` a tour of least price, `Z` a tour) |
| (none) common links gain | `fanShared_gain` | PROVED (hypotheses: `RungsLadder`, `θ ≥ 1`, true weights in the intervals, `y ≤ K`, long links and inner rungs at least `D`, two tours) |
| (none) the walk of least price (item (2)) | `fanShared_follow` | PROVED (hypotheses: ladder data, `5/3 ≤ θ`, even data with `U = M D`, `M ≥ 1`, at least `256 M` changes, the short links together at most `D n / 56`) |
| (none) a way from `s` to `t` | `fanShared_way` | PROVED (hypotheses: ladder data, `x < y ≤ K`, rungs from `x` to `y` at most `U`) |
| (none) the plan | `fanShared_right_plan`, `fanShared_plan` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, `M ≥ 1`, `D > 0`, both ends in the ladder, `FanSharedEven`; for the first `x ≤ y`) |
| (none) **the ratio, any number of changes between `s` and `t`** | `fanShared_ratio` | PROVED (hypotheses: `RungsLadder` on all nodes, `5/3 ≤ ϑ ≤ 2`, `D > 0`, `M ≥ 1`, longer side links and rungs between the columns of `s` and `t` in `[D, M D]`, where the rungs in these two columns need only the upper bound) |
| (none) the ratio, equal heavy links | `fanShared_ratio_equal` | PROVED (hypotheses: as before with `M = 1`, and the rungs in the columns of `s` and `t` equal to `D` too) |
| (none) the instances | `fanShared_example` | PROVED (hypotheses: all rungs and side links `> 0`, `5/3 ≤ θ ≤ 2`, two different nodes, `D > 0`, `M ≥ 1`, prices in `[D, M D]` as before, here for the rungs in the columns of `s` and `t` too) |
| (none) the two walks of the example | `fanShared_two` | PROVED (hypothesis: `RungsLadder` with `2 n` gaps) |
| (none) **the lemma of #7721 fails with light rungs** | `fanShared_apart` | PROVED (hypotheses: `n ≥ 1`, `0 < ε < 1`, `θ ≥ 1`) |
| (none) one absolute constant for mixed sizes (item (3)) | none | NOT STATED: open, see below |
| (none) a family of ladders on which the gain tends to `0`, or that forces `min(ϑ, 2)` | none | NOT STATED: there is none with heavy links in `[D, M D]` for a fixed `M` |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

What is left for ladders and `5/3 ≤ ϑ ≤ 2` is **one constant when the number of changes between `s` and `t` is not bounded and the longer side links and rungs between them have very different sizes**: light rungs between heavy long links (as in `fanShared_apart`), or sizes that grow from gap to gap.
The gain here falls with `M`.  The counting compares numbers of links, so a cheap common link can stand against a dear link that no walk uses; with mixed sizes this has to be done with prices.  With light rungs following one fixed walk is not enough: the robot has to look at the links of a column and choose.
The cases of earlier files stay as they are: a bounded number of changes between `s` and `t` (`fanMany_ratio`), ends near to each other (`fanEnds_ratio_near`), at most two heavy changes in the ladder and light ones (`fanApart_ratio`), and the classes of `EstimatesFanHubs` and `EstimatesFanForce`.

Also not covered: `ϑ > 2` and `ϑ < 5/3`; graphs that are not ladders (only `fanShared_fill` and `fanShared_groups` hold in any graph); randomised algorithms; lower bounds.  The constants are not optimised.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanShared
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanApart
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanEnds
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanMany

/-! ## Excursions along given links -/

section Fill

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {lo : Sym2 V → ℝ} {g e : V}

/-- A function on the nodes of a ladder from its values by column and side. -/
theorem fanShared_extend {K : ℕ} {c : Bool → ℕ → V} {β : Type} (H : RungsLadder G B K c) (F : Bool → ℕ → β) : ∃ p : V → β, ∀ a, ∀ j ≤ K, p (c a j) = F a j := by
  classical
  refine ⟨fun v => if h : ∃ q : Bool × ℕ, q.2 ≤ K ∧ c q.1 q.2 = v then F h.choose.1 h.choose.2 else F false 0, fun a j hj => ?_⟩
  have h : ∃ q : Bool × ℕ, q.2 ≤ K ∧ c q.1 q.2 = c a j := ⟨(a, j), hj, rfl⟩
  obtain ⟨e1, e2⟩ := H.inj _ _ _ _ h.choose_spec.1 hj h.choose_spec.2
  simp only [dite_eq_left h, e1, e2]

/-- A step along one of the links `X`. -/
def FanSharedLink (G : SimpleGraph V) (B : Finset V) (X : Finset (Sym2 V)) (p q : V) : Prop := BranchLink G B p q ∧ s(p, q) ∈ X

/-- **Excursions along the links `X`.**  If each node of `T` is joined to a visited node by links of `X`, then the walk can be made to visit all of `T`; it uses each link of `X` twice more at most. -/
theorem fanShared_fill [DecidableEq V] (T : V → Prop) : ∀ (n : ℕ) (X : Finset (Sym2 V)), X.card = n → (∀ E ∈ X, 0 ≤ lo E) → ∀ l, LooksWay G B g e l → (∀ v, T v → ∃ u ∈ l, Relation.ReflTransGen (FanSharedLink G B X) v u) →
    ∃ M, LooksWay G B g e M ∧ (∀ v ∈ l, v ∈ M) ∧ (∀ v, T v → v ∈ M) ∧ walkWeight lo M ≤ walkWeight lo l + 2 * ∑ E ∈ X, lo E := by
  intro n
  induction n with
  | zero =>
    intro X hX hX0 l hl h
    obtain rfl := Finset.card_eq_zero.1 hX
    refine ⟨l, hl, fun v hv => hv, fun v hv => ?_, by simp⟩
    obtain ⟨u, hu, hvu⟩ := h v hv
    rcases Relation.ReflTransGen.cases_head hvu with rfl | ⟨w, hw, -⟩
    · exact hu
    · exact absurd hw.2 (Finset.notMem_empty _)
  | succ n ih =>
    intro X hX hX0 l hl h
    by_cases hall : ∀ v, T v → v ∈ l
    · exact ⟨l, hl, fun v hv => hv, hall, by linarith [Finset.sum_nonneg hX0]⟩
    push Not at hall
    obtain ⟨v, hv, hvl⟩ := hall
    obtain ⟨u, hu, hvu⟩ := h v hv
    obtain ⟨p, q, hpq, hp, hq⟩ : ∃ p q, FanSharedLink G B X p q ∧ p ∉ l ∧ q ∈ l := by
      clear hv
      induction hvu using Relation.ReflTransGen.head_induction_on with
      | refl => exact absurd hu hvl
      | @head a b hab _ ih' =>
        by_cases hb : b ∈ l
        · exact ⟨a, b, hab, hvl, hb⟩
        · exact ih' hb
    obtain ⟨M, m1, m2, m3, m4⟩ := opposite_detour (w := lo) hl hq (looks_symm hpq.1)
    obtain ⟨N, n1, n2, n3, n4⟩ := ih (X.erase s(p, q)) (by rw [Finset.card_erase_of_mem hpq.2]; omega) (fun E hE => hX0 E (Finset.mem_of_mem_erase hE)) M m1 fun v hv => by
      obtain ⟨u, hu, hvu⟩ := h v hv
      clear hv
      induction hvu using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨u, m3 u hu, Relation.ReflTransGen.refl⟩
      | @head a b hab _ ih' =>
        by_cases hE : s(a, b) = s(p, q)
        · refine ⟨a, ?_, Relation.ReflTransGen.refl⟩
          rcases Sym2.eq_iff.1 hE with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact m4
          · exact m3 _ hq
        · obtain ⟨u', h1, h2⟩ := ih'
          exact ⟨u', h1, Relation.ReflTransGen.head ⟨hab.1, Finset.mem_erase.2 ⟨hE, hab.2⟩⟩ h2⟩
    refine ⟨N, n1, fun v hv => n2 v (m3 v hv), n3, ?_⟩
    have e1 := Finset.sum_erase_add X lo hpq.2
    rw [Sym2.eq_swap] at m2
    linarith

end Fill

/-! ## Four walks at once -/

section States

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {g : V} {f : ℕ → Bool} {x y j : ℕ} {σ d d' : Bool} {κ : ℝ}

/-- **A walk that is done with the columns `x, …, j - 1`** and stands at the node of column `j` on the side `σ`, with the links `X` for later excursions; together they cost at most `κ`.  `X` holds all links of the sides `f`.
Each node of the columns behind is joined by `X` to a visited node, or, if `d` holds, to the other node of column `j`, which is still to be visited. -/
def FanSharedSt (G : SimpleGraph V) (B : Finset V) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (g : V) (f : ℕ → Bool) (x y j : ℕ) (σ d : Bool) (κ : ℝ) : Prop :=
  ∃ l X, LooksWay G B g (c σ j) l ∧ (∀ E ∈ X, 0 ≤ lo E) ∧ (∀ i, x ≤ i → i < y → s(c (f i) i, c (f i) (i + 1)) ∈ X) ∧ walkWeight lo l + 2 * ∑ E ∈ X, lo E ≤ κ ∧
    ∀ b i, x ≤ i → i < j → ∃ u, (u ∈ l ∨ (d = true ∧ u = c (!σ) j)) ∧ Relation.ReflTransGen (FanSharedLink G B X) (c b i) u

omit [DecidableEq V] in
/-- A larger price. -/
theorem FanSharedSt.mono {κ' : ℝ} (h : FanSharedSt G B c lo g f x y j σ d κ) (hκ : κ ≤ κ') : FanSharedSt G B c lo g f x y j σ d κ' := by
  obtain ⟨l, X, h1, h2, h3, h4, h5⟩ := h
  exact ⟨l, X, h1, h2, h3, h4.trans hκ, h5⟩

/-- **One step** along a way `T` to the next column, with new links `A` for excursions.  The other node of column `j` must be visited by `T`, or be joined to a node of `T`, or to the node that is still to be visited, or (if nothing is left behind) to the column before. -/
theorem fanShared_step (h : FanSharedSt G B c lo g f x y j σ d κ) {σ' : Bool} {T : List V} (hT : LooksWay G B (c σ j) (c σ' (j + 1)) T) (A : Finset (Sym2 V)) (hA : ∀ E ∈ A, 0 ≤ lo E)
    (hh : ∀ X : Finset (Sym2 V), A ⊆ X → (∀ i, x ≤ i → i < y → s(c (f i) i, c (f i) (i + 1)) ∈ X) → c (!σ) j ∈ T ∨ (∃ v, FanSharedLink G B X (c (!σ) j) v ∧ (v ∈ T ∨ (d' = true ∧ v = c (!σ') (j + 1)))) ∨
      (d = false ∧ ∃ i, x ≤ i ∧ i + 1 = j ∧ FanSharedLink G B X (c (!σ) j) (c (!σ) i))) :
    FanSharedSt G B c lo g f x y (j + 1) σ' d' (κ + walkWeight lo T + 2 * ∑ E ∈ A, lo E) := by
  obtain ⟨l, X, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨M, m1, m2, m3⟩ := longRungs_glue h1 hT
  have mono : ∀ {p q}, Relation.ReflTransGen (FanSharedLink G B X) p q → Relation.ReflTransGen (FanSharedLink G B (X ∪ A)) p q := fun h =>
    Relation.ReflTransGen.mono (fun a b hab => ⟨hab.1, Finset.mem_union_left _ hab.2⟩) _ _ h
  have s1 : ∑ E ∈ X ∪ A, lo E ≤ ∑ E ∈ X, lo E + ∑ E ∈ A, lo E := by
    have := Finset.sum_union_inter (s₁ := X) (s₂ := A) (f := lo)
    have := Finset.sum_nonneg (s := X ∩ A) (f := lo) fun E hE => hA E (Finset.mem_inter.1 hE).2
    linarith
  have g1 : ∃ u, (u ∈ M ∨ (d' = true ∧ u = c (!σ') (j + 1))) ∧ Relation.ReflTransGen (FanSharedLink G B (X ∪ A)) (c (!σ) j) u := by
    rcases hh (X ∪ A) Finset.subset_union_right (fun i i1 i2 => Finset.mem_union_left _ (h3 i i1 i2)) with q | ⟨v, q1, q2⟩ | ⟨rfl, i, i1, i2, q⟩
    · exact ⟨_, Or.inl ((m3 _).2 (Or.inr q)), Relation.ReflTransGen.refl⟩
    · exact ⟨v, q2.imp_left fun h => (m3 _).2 (Or.inr h), Relation.ReflTransGen.single q1⟩
    · obtain ⟨u, u1, u2⟩ := h5 (!σ) i i1 (by omega)
      have u1 : u ∈ l := by simpa using u1
      exact ⟨u, Or.inl ((m3 _).2 (Or.inl u1)), Relation.ReflTransGen.head q (mono u2)⟩
  refine ⟨M, X ∪ A, m1, fun E hE => (Finset.mem_union.1 hE).elim (h2 E) (hA E), fun i i1 i2 => Finset.mem_union_left _ (h3 i i1 i2), by rw [m2]; linarith, fun b i i1 i2 => ?_⟩
  by_cases hij : i < j
  · obtain ⟨u, u1, u2⟩ := h5 b i i1 hij
    rcases u1 with u1 | ⟨-, rfl⟩
    · exact ⟨u, Or.inl ((m3 _).2 (Or.inl u1)), mono u2⟩
    · obtain ⟨u', u3, u4⟩ := g1
      exact ⟨u', u3, (mono u2).trans u4⟩
  · obtain rfl : i = j := by omega
    by_cases hb : b = σ
    · subst hb
      exact ⟨_, Or.inl ((m3 _).2 (Or.inl (List.mem_of_mem_getLast? h1.last))), Relation.ReflTransGen.refl⟩
    · obtain rfl : b = !σ := by revert hb; cases b <;> cases σ <;> simp
      exact g1

omit [DecidableEq V] in
/-- The side link read backwards. -/
theorem fanShared_swap (a : Bool) (i : ℕ) : s(c a (i + 1), c a i) = s(c a i, c a (i + 1)) := Sym2.eq_swap

/-- **Over the rung**, then along the other side. -/
theorem fanShared_over (H : RungsLadder G B K c) (h : FanSharedSt G B c lo g f x y j σ d κ) (hj : j < K) (d' : Bool) :
    FanSharedSt G B c lo g f x y (j + 1) (!σ) d' (κ + rungsRung c lo j + rungsSide c lo (!σ) j) := by
  obtain ⟨T, t1, t2, t3⟩ := longRungs_glue (rungs_pair (H.rung σ hj.le)) (rungs_pair (H.side (!σ) hj))
  refine (fanShared_step h t1 ∅ (by simp) (d' := d') fun X _ _ => Or.inl ((t3 _).2 (Or.inl (by simp)))).mono ?_
  rw [t2, rungs_pair_weight, rungs_pair_weight, rungs_rung lo]
  simp only [Finset.sum_empty, rungsSide]; linarith

/-- **Along the side**, and the other node by its rung. -/
theorem fanShared_along (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (h : FanSharedSt G B c lo g f x y j σ d κ) (hj : j < K) (d' : Bool) :
    FanSharedSt G B c lo g f x y (j + 1) σ d' (κ + rungsSide c lo σ j + 2 * rungsRung c lo j) := by
  have hr := looks_symm (H.rung σ hj.le)
  refine (fanShared_step h (rungs_pair (H.side σ hj)) {s(c (!σ) j, c σ j)} (fun E hE => by rw [Finset.mem_singleton.1 hE]; exact (hlo _ _ hr).le) (d' := d') fun X hX _ => Or.inr (Or.inl ⟨c σ j, ⟨hr, hX (by simp)⟩, Or.inl (by simp)⟩)).mono ?_
  rw [rungs_pair_weight, Finset.sum_singleton, Sym2.eq_swap (a := c (!σ) j), rungs_rung lo]
  exact le_rfl

/-- **Along the side**, and the other node by the link to the next column; the node there is still to be visited. -/
theorem fanShared_right (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (h : FanSharedSt G B c lo g f x y j σ d κ) (hj : j < K) :
    FanSharedSt G B c lo g f x y (j + 1) σ true (κ + rungsSide c lo σ j + 2 * rungsSide c lo (!σ) j) := by
  have hr := H.side (!σ) hj
  refine (fanShared_step h (rungs_pair (H.side σ hj)) {s(c (!σ) j, c (!σ) (j + 1))} (fun E hE => by rw [Finset.mem_singleton.1 hE]; exact (hlo _ _ hr).le) (d' := true) fun X hX _ => Or.inr (Or.inl ⟨_, ⟨hr, hX (by simp)⟩, Or.inr ⟨rfl, rfl⟩⟩)).mono ?_
  rw [rungs_pair_weight, Finset.sum_singleton]
  exact le_rfl

/-- **Along the side**, and the other node by the link to the column before, if nothing is left behind. -/
theorem fanShared_left (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (h : FanSharedSt G B c lo g f x y (j + 1) σ false κ) (hj : j + 1 < K) (hx : x ≤ j) (d' : Bool) :
    FanSharedSt G B c lo g f x y (j + 1 + 1) σ d' (κ + rungsSide c lo σ (j + 1) + 2 * rungsSide c lo (!σ) j) := by
  have hr := H.side (!σ) (show j < K by omega)
  refine (fanShared_step h (rungs_pair (H.side σ hj)) {s(c (!σ) j, c (!σ) (j + 1))} (fun E hE => by rw [Finset.mem_singleton.1 hE]; exact (hlo _ _ hr).le) (d' := d') fun X hX _ =>
    Or.inr (Or.inr ⟨rfl, j, hx, rfl, looks_symm hr, by rw [fanShared_swap]; exact hX (by simp)⟩)).mono ?_
  rw [rungs_pair_weight, Finset.sum_singleton]
  exact le_rfl

/-- **Along the long side**; the short side of this gap is still to be visited. -/
theorem fanShared_long (H : RungsLadder G B K c) (h : FanSharedSt G B c lo g f x y j (!f j) d κ) (hj : j < K) (hx : x ≤ j) (hy : j < y) :
    FanSharedSt G B c lo g f x y (j + 1) (!f j) true (κ + rungsSide c lo (!f j) j) := by
  refine (fanShared_step h (rungs_pair (H.side (!f j) hj)) ∅ (by simp) (d' := true) fun X _ hX => Or.inr (Or.inl ⟨c (!!f j) (j + 1), ?_, Or.inr ⟨rfl, rfl⟩⟩)).mono ?_
  · rw [Bool.not_not]; exact ⟨H.side (f j) hj, hX j hx hy⟩
  · rw [rungs_pair_weight, Finset.sum_empty]; simp only [rungsSide]; linarith

/-- **Along the side that was the long one before**, if nothing is left behind. -/
theorem fanShared_done (H : RungsLadder G B K c) (h : FanSharedSt G B c lo g f x y (j + 1) (!f j) false κ) (hj : j + 1 < K) (hx : x ≤ j) (hy : j < y) (d' : Bool) :
    FanSharedSt G B c lo g f x y (j + 1 + 1) (!f j) d' (κ + rungsSide c lo (!f j) (j + 1)) := by
  refine (fanShared_step h (rungs_pair (H.side (!f j) hj)) ∅ (by simp) (d' := d') fun X _ hX => Or.inr (Or.inr ⟨rfl, j, hx, rfl, ?_⟩)).mono ?_
  · rw [Bool.not_not]; exact ⟨looks_symm (H.side (f j) (by omega)), by rw [fanShared_swap]; exact hX j hx hy⟩
  · rw [rungs_pair_weight, Finset.sum_empty]; simp only [rungsSide]; linarith

/-- The price of the second way to the other node of column `j`: its rung, or the long link before it (`some false`) or behind it (`some true`). -/
def fanSharedE (r l : ℕ → ℝ) (k : ℕ → Option Bool) (j : ℕ) : ℝ := match k j with
  | none => r j
  | some false => l (j - 1)
  | some true => l j

/-- What four walks together pay in column `j` and the gap behind it.  `r` are the rungs, `l` the long links, `s` the short links.  At a change they save the rung if a node next to the change uses the long link there. -/
noncomputable def fanSharedInc (r l s : ℕ → ℝ) (f : ℕ → Bool) (k : ℕ → Option Bool) (j : ℕ) : ℝ :=
  2 * l j + 2 * s j + 2 * r j + if f (j - 1) = f j then 2 * fanSharedE r l k j else - if k (j - 1) = some true ∨ k (j + 1) = some false then r j else 0

/-- **Four walks at once.**  `α`: a walk on the short side; `δ₁`: a walk on the long side, with the short side of this run still to be visited; `δ₂`: on the long side, with nothing left.  Two walks of the first kind and one of each other kind together cost at most the sum.
`k j` names for a column without a change a second way to its node on the long side. -/
theorem fanShared_four (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {b : Bool} (hxy : x < y) (hy : y ≤ K) {k : ℕ → Option Bool} (k1 : ∀ j, k j ≠ none → x < j ∧ j < y ∧ f (j - 1) = f j)
    (k2 : ∀ j, ¬ (k j = some true ∧ k (j + 1) = some false)) {S : ℝ} (hS : ∑ i ∈ Finset.Ico x y, rungsSide c lo (f i) i ≤ S) :
    ∃ σ d κ, FanSharedSt G B c lo (c b x) f x y y σ d κ ∧ 4 * κ ≤ 4 * (2 * S + 2 * rungsRung c lo x + rungsSide c lo (f x) x + rungsSide c lo (!f x) x) +
      ∑ j ∈ Finset.Ico (x + 1) y, fanSharedInc (rungsRung c lo) (fun j => rungsSide c lo (!f j) j) (fun j => rungsSide c lo (f j) j) f k j := by
  set r := rungsRung c lo with hr
  set l := fun j => rungsSide c lo (!f j) j with hl
  set s := fun j => rungsSide c lo (f j) j with hs
  set I := fanSharedInc r l s f k with hI
  set κ₀ := 2 * S + 2 * r x + s x + l x with hκ
  have r0 : ∀ j ≤ K, 0 < r j := fun j hj => hlo _ _ (H.rung false hj)
  have s0 : ∀ a, ∀ j < K, 0 < rungsSide c lo a j := fun a j hj => hlo _ _ (H.side a hj)
  -- the start
  have st : FanSharedSt G B c lo (c b x) f x y x b false (2 * S) := by
    refine ⟨[c b x], (Finset.Ico x y).image fun i => s(c (f i) i, c (f i) (i + 1)), opposite_stay H b x (by omega), fun E hE => ?_, fun i i1 i2 => Finset.mem_image_of_mem _ (Finset.mem_Ico.2 ⟨i1, i2⟩), ?_, fun b i i1 i2 => by omega⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hE
      exact (s0 _ i (by have := Finset.mem_Ico.1 hi; omega)).le
    · have := Finset.sum_image_le_of_nonneg (s := Finset.Ico x y) (g := fun i => s(c (f i) i, c (f i) (i + 1))) (f := lo) fun E hE => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hE
        exact (s0 _ i (by have := Finset.mem_Ico.1 hi; omega)).le
      have e0 : walkWeight lo [c b x] = 0 := rfl
      have : ∑ i ∈ Finset.Ico x y, lo s(c (f i) i, c (f i) (i + 1)) = ∑ i ∈ Finset.Ico x y, rungsSide c lo (f i) i := rfl
      linarith
  have st1 : ∀ σ d, FanSharedSt G B c lo (c b x) f x y (x + 1) σ d κ₀ := fun σ d => by
    have a1 := s0 σ x (by omega)
    have a2 := s0 (!σ) x (by omega)
    have a3 := r0 x (by omega)
    have a4 : rungsSide c lo σ x + rungsSide c lo (!σ) x = s x + l x := by
      simp only [hs, hl]; cases σ <;> cases f x <;> simp [add_comm]
    by_cases hb : σ = b
    · subst hb
      exact (fanShared_along H hlo st (by omega) d).mono (by rw [hκ]; linarith)
    · obtain rfl : σ = !b := by revert hb; cases σ <;> cases b <;> simp
      exact (fanShared_over H st (by omega) d).mono (by rw [hκ]; linarith)
  let Pend : ℕ → Prop := fun j => ∃ i, j = i + 1 ∧ x < i ∧ f (i - 1) ≠ f i ∧ k (i - 1) ≠ some true ∧ k j = some false
  have key : ∀ j, x + 1 ≤ j → j ≤ y → ∃ α δ₁ δ₂, FanSharedSt G B c lo (c b x) f x y j (f (j - 1)) (decide (k (j - 1) = some true)) α ∧ FanSharedSt G B c lo (c b x) f x y j (!f (j - 1)) true δ₁ ∧
      FanSharedSt G B c lo (c b x) f x y j (!f (j - 1)) false δ₂ ∧ (¬ Pend j → 2 * α + δ₁ + δ₂ ≤ 4 * κ₀ + ∑ i ∈ Finset.Ico (x + 1) j, I i) ∧ (k (j - 1) = some true → α + δ₁ + 2 * δ₂ ≤ 4 * κ₀ + ∑ i ∈ Finset.Ico (x + 1) j, I i) ∧
      (Pend j → α + 2 * δ₁ + δ₂ ≤ 4 * κ₀ + ∑ i ∈ Finset.Ico (x + 1) j, I i + l (j - 1)) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      refine ⟨κ₀, κ₀, κ₀, st1 _ _, st1 _ _, st1 _ _, fun _ => by simp; linarith, fun h => ?_, fun ⟨i, i1, i2, _⟩ => by omega⟩
      have := (k1 _ (by rw [h]; simp)).1
      omega
    | succ j hj ih =>
      intro hjy
      obtain ⟨α, δ₁, δ₂, a1, a2, a3, p1, p2, p3⟩ := ih (by omega)
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [Finset.sum_Ico_succ_top (by omega), ← add_assoc]
      set T := 4 * κ₀ + ∑ i ∈ Finset.Ico (x + 1) (i + 1), I i with hT
      have eI : I (i + 1) = 2 * l (i + 1) + 2 * s (i + 1) + 2 * r (i + 1) + if f i = f (i + 1) then 2 * fanSharedE r l k (i + 1) else - if k i = some true ∨ k (i + 1 + 1) = some false then r (i + 1) else 0 := rfl
      simp only [Nat.add_sub_cancel] at a1 a2 a3 p1 p2 p3 ⊢
      have l0 : 0 < l (i + 1) := s0 _ _ (by omega)
      have s1 : 0 < s (i + 1) := s0 _ _ (by omega)
      have r1 := r0 (i + 1) (by omega)
      by_cases hf : f i = f (i + 1)
      · -- no change
        rw [ite_eq_left hf] at eI
        set ε := fanSharedE r l k (i + 1) with hε
        rw [hf] at a1 a2 a3
        have b1 : FanSharedSt G B c lo (c b x) f x y (i + 1 + 1) (f (i + 1)) (decide (k (i + 1) = some true)) (α + s (i + 1) + 2 * r (i + 1)) := fanShared_along H hlo a1 (by omega) _
        have b2 : FanSharedSt G B c lo (c b x) f x y (i + 1 + 1) (f (i + 1)) (decide (k (i + 1) = some true)) (α + s (i + 1) + 2 * ε) := by
          rcases hk : k (i + 1) with _ | _ | _
          · have : ε = r (i + 1) := by rw [hε]; simp only [fanSharedE, hk]
            rw [this]; simpa [hk] using b1
          · have e1 : ε = l i := by rw [hε]; simp only [fanSharedE, hk, Nat.add_sub_cancel]
            have hki : k i ≠ some true := fun h => k2 i ⟨h, hk⟩
            rw [decide_eq_false hki] at a1
            have := fanShared_left H hlo a1 (by omega) (by omega) (decide ((some false : Option Bool) = some true))
            rw [e1]; simp only [hl, hf]; exact this
          · have e1 : ε = l (i + 1) := by rw [hε]; simp only [fanSharedE, hk]
            rw [e1]; simpa using fanShared_right H hlo a1 (by omega)
        have b3 : FanSharedSt G B c lo (c b x) f x y (i + 1 + 1) (!f (i + 1)) false (α + r (i + 1) + l (i + 1)) := fanShared_over H a1 (by omega) _
        have b4 : FanSharedSt G B c lo (c b x) f x y (i + 1 + 1) (!f (i + 1)) true (δ₁ + l (i + 1)) := fanShared_long H a2 (by omega) (by omega) (by omega)
        have b5 : FanSharedSt G B c lo (c b x) f x y (i + 1 + 1) (f (i + 1)) (decide (k (i + 1) = some true)) (δ₁ + r (i + 1) + s (i + 1)) := by
          have := fanShared_over H a2 (by omega) (decide (k (i + 1) = some true))
          rwa [Bool.not_not] at this
        have b6 : FanSharedSt G B c lo (c b x) f x y (i + 1 + 1) (!f (i + 1)) false (δ₂ + l (i + 1)) := by
          rw [← hf] at a3
          have := fanShared_done H a3 (by omega) (by omega) (by omega) false
          rw [hf] at this; exact this
        have np : ¬ Pend (i + 1 + 1) := by
          rintro ⟨i', i1, -, i2, -⟩
          obtain rfl : i' = i + 1 := by omega
          exact i2 hf
        by_cases hp : Pend (i + 1)
        · have q := p3 hp
          have hk : k (i + 1) = some false := hp.choose_spec.2.2.2.2
          have e1 : ε = l i := by rw [hε]; simp only [fanSharedE, hk, Nat.add_sub_cancel]
          rcases le_total (α + s (i + 1) + 2 * r (i + 1)) (α + s (i + 1) + 2 * ε) with h | h
          · rcases le_total (δ₁ + r (i + 1) + s (i + 1)) (α + s (i + 1) + 2 * r (i + 1)) with h' | h'
            · exact ⟨_, _, _, b5, b4, b6, fun _ => by linarith, fun h => by rw [hk] at h; simp at h, fun h => absurd h np⟩
            · exact ⟨_, _, _, b1, b4, b6, fun _ => by linarith, fun h => by rw [hk] at h; simp at h, fun h => absurd h np⟩
          · rcases le_total (δ₁ + r (i + 1) + s (i + 1)) (α + s (i + 1) + 2 * ε) with h' | h'
            · exact ⟨_, _, _, b5, b4, b6, fun _ => by linarith, fun h => by rw [hk] at h; simp at h, fun h => absurd h np⟩
            · exact ⟨_, _, _, b2, b4, b6, fun _ => by linarith, fun h => by rw [hk] at h; simp at h, fun h => absurd h np⟩
        · have q := p1 hp
          have e1 : k (i + 1) = some true → ε = l (i + 1) := fun hk => by rw [hε]; simp only [fanSharedE, hk]
          obtain ⟨α', c1, c2, c3⟩ : ∃ α', FanSharedSt G B c lo (c b x) f x y (i + 1 + 1) (f (i + 1)) (decide (k (i + 1) = some true)) α' ∧ α' ≤ α + s (i + 1) + 2 * r (i + 1) ∧ α' ≤ α + s (i + 1) + 2 * ε := by
            rcases le_total (α + s (i + 1) + 2 * r (i + 1)) (α + s (i + 1) + 2 * ε) with h | h
            · exact ⟨_, b1, le_rfl, h⟩
            · exact ⟨_, b2, h, le_rfl⟩
          rcases le_total (δ₂ + l (i + 1)) (α + r (i + 1) + l (i + 1)) with h | h
          · exact ⟨α', _, _, c1, b4, b6, fun _ => by linarith, fun hk => by have := e1 hk; linarith, fun h => absurd h np⟩
          · exact ⟨α', _, _, c1, b4, b3, fun _ => by linarith, fun hk => by have := e1 hk; linarith, fun h => absurd h np⟩
      · -- a change
        rw [ite_eq_right hf] at eI
        have hn : f i = !f (i + 1) := by revert hf; cases f i <;> cases f (i + 1) <;> simp
        have hk0 : k (i + 1) = none := by
          by_contra h
          exact hf (k1 _ h).2.2
        have np : ¬ Pend (i + 1) := by
          rintro ⟨i', -, -, -, -, h⟩
          rw [hk0] at h; simp at h
        have q := p1 np
        have b1 : FanSharedSt G B c lo (c b x) f x y (i + 1 + 1) (f (i + 1)) (decide (k (i + 1) = some true)) (α + r (i + 1) + s (i + 1)) := by
          rw [hn] at a1
          have := fanShared_over H a1 (by omega) (decide (k (i + 1) = some true))
          rwa [Bool.not_not] at this
        have b2 : FanSharedSt G B c lo (c b x) f x y (i + 1 + 1) (f (i + 1)) (decide (k (i + 1) = some true)) (δ₂ + s (i + 1)) := by
          have := fanShared_done H a3 (by omega) (by omega) (by omega) (decide (k (i + 1) = some true))
          rw [hn, Bool.not_not] at this; exact this
        have b3 : FanSharedSt G B c lo (c b x) f x y (i + 1 + 1) (!f (i + 1)) true (α + l (i + 1)) := by
          rw [hn] at a1
          exact fanShared_long H a1 (by omega) (by omega) (by omega)
        have b4 : FanSharedSt G B c lo (c b x) f x y (i + 1 + 1) (!f (i + 1)) false (δ₁ + r (i + 1) + l (i + 1)) := by
          rw [hn, Bool.not_not] at a2
          exact fanShared_over H a2 (by omega) _
        obtain ⟨α', c1, c2, c3⟩ : ∃ α', FanSharedSt G B c lo (c b x) f x y (i + 1 + 1) (f (i + 1)) (decide (k (i + 1) = some true)) α' ∧ α' ≤ α + r (i + 1) + s (i + 1) ∧ α' ≤ δ₂ + s (i + 1) := by
          rcases le_total (α + r (i + 1) + s (i + 1)) (δ₂ + s (i + 1)) with h | h
          · exact ⟨_, b1, le_rfl, h⟩
          · exact ⟨_, b2, h, le_rfl⟩
        refine ⟨α', _, _, c1, b3, b4, fun hP => ?_, fun h => by rw [hk0] at h; simp at h, fun hP => ?_⟩
        · by_cases hk : k i = some true
          · have := p2 hk
            rw [ite_eq_left (Or.inl hk)] at eI
            linarith
          · have hk' : ¬ (k i = some true ∨ k (i + 1 + 1) = some false) := by
              rintro (h | h)
              · exact hk h
              · exact hP ⟨i + 1, rfl, by omega, hf, hk, h⟩
            rw [ite_eq_right hk'] at eI
            linarith
        · obtain ⟨i', i1, -, -, -, h⟩ := hP
          rw [ite_eq_left (Or.inr h)] at eI
          linarith
  obtain ⟨α, δ₁, δ₂, a1, a2, a3, p1, -, -⟩ := key y hxy le_rfl
  have np : ¬ Pend y := by
    rintro ⟨i, -, -, -, -, h⟩
    have := (k1 y (by rw [h]; simp)).2.1
    omega
  have q := p1 np
  rcases le_total α δ₁ with h | h
  · rcases le_total α δ₂ with h' | h'
    · exact ⟨_, _, _, a1, by linarith⟩
    · exact ⟨_, _, _, a3, by linarith⟩
  · rcases le_total δ₁ δ₂ with h' | h'
    · exact ⟨_, _, _, a2, by linarith⟩
    · exact ⟨_, _, _, a3, by linarith⟩

end States

/-! ## The columns before the start and behind the end -/

section Outer

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo ψ : Sym2 V → ℝ} {g e : V} {x y : ℕ}

/-- **The columns `0, …, x` in a closed walk.**  A tour from column `x` to a column behind it gives a closed walk from its start through all columns up to `x`.  It costs what the tour pays there (`ψ`), up to three times the rung `x` and any `D > 0`.
(The columns behind `x` are folded to column `x`; a least walk of the folded ladder uses the rung `x` at most twice.) -/
theorem fanShared_outer [Fintype V] (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hψ : ∀ a b, BranchLink G B a b → 0 ≤ ψ s(a, b)) {k : ℕ} (hxk : x ≤ k) (hk : k ≤ K) {b b' : Bool} {P : List V}
    (hP : ModesTour G B (c b x) (c b' k) P) (h1 : ∀ i < x, rungsRung c lo i ≤ rungsRung c ψ i) (h2 : ∀ a, ∀ i < x, rungsSide c lo a i ≤ rungsSide c ψ a i) {D : ℝ} (hD : 0 < D) :
    ∃ n, LooksWay G B (c b x) (c b x) n ∧ (∀ a i, i ≤ x → c a i ∈ n) ∧ walkWeight lo n ≤ walkWeight ψ P + D + 3 * rungsRung c lo x := by
  have hx : x ≤ K := hxk.trans hk
  let B' : Finset V := (Finset.range (x + 1) ×ˢ (Finset.univ : Finset Bool)).image fun p => c p.2 p.1
  have mB : ∀ v, v ∈ B' ↔ ∃ a, ∃ j ≤ x, c a j = v := fun v => by
    constructor
    · intro h
      obtain ⟨⟨j, a⟩, h1, h2⟩ := Finset.mem_image.1 h
      exact ⟨a, j, by have := Finset.mem_range.1 (Finset.mem_product.1 h1).1; dsimp only at this; omega, h2⟩
    · rintro ⟨a, j, hj, rfl⟩
      exact Finset.mem_image.2 ⟨(j, a), Finset.mem_product.2 ⟨Finset.mem_range.2 (by dsimp only; omega), Finset.mem_univ _⟩, rfl⟩
  have sub : ∀ v ∈ B', v ∈ B := fun v hv => by
    obtain ⟨a, j, hj, rfl⟩ := (mB v).1 hv
    exact H.node a (hj.trans hx)
  have up : ∀ {p q}, BranchLink G B' p q → BranchLink G B p q := fun h => ⟨h.1, sub _ h.2.1, sub _ h.2.2⟩
  have H' : RungsLadder G B' x c := by
    refine ⟨fun a a' i j hi hj h => H.inj a a' i j (hi.trans hx) (hj.trans hx) h, mB, fun p q => ⟨fun h => ?_, ?_⟩⟩
    · obtain ⟨a, i, hi, rfl⟩ := (mB p).1 h.2.1
      obtain ⟨a', j, hj, rfl⟩ := (mB q).1 h.2.2
      rcases H.link_cases (hi.trans hx) (hj.trans hx) (up h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
      · exact Or.inl ⟨a, i, hi, rfl, rfl⟩
      · exact Or.inr ⟨a, i, by omega, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨a, j, by omega, Or.inr ⟨rfl, rfl⟩⟩
    · rintro (⟨a, j, hj, rfl, rfl⟩ | ⟨a, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact ⟨(H.rung a (hj.trans hx)).1, (mB _).2 ⟨_, _, hj, rfl⟩, (mB _).2 ⟨_, _, hj, rfl⟩⟩
      · exact ⟨(H.side a (by omega)).1, (mB _).2 ⟨_, _, hj.le, rfl⟩, (mB _).2 ⟨_, _, hj, rfl⟩⟩
      · exact ⟨(H.side a (by omega)).1.symm, (mB _).2 ⟨_, _, hj, rfl⟩, (mB _).2 ⟨_, _, hj.le, rfl⟩⟩
  -- the fold
  obtain ⟨p, hp⟩ := fanShared_extend H fun a j => c a (min j x)
  -- the prices
  have one : 0 ≤ walkWeight (fun _ => (1 : ℝ)) P := by
    have : ∀ l : List V, 0 ≤ walkWeight (fun _ => (1 : ℝ)) l := fun l => by
      rw [ladders_weight (T := chordsUsed l) _ l (Finset.Subset.refl _)]
      exact Finset.sum_nonneg fun E _ => by positivity
    exact this P
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = D / (1 + walkWeight (fun _ => (1 : ℝ)) P) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have η1 : η * walkWeight (fun _ => (1 : ℝ)) P ≤ D := by
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨φ, hφ⟩ := longRungs_extend H' fun z => if z = (none, x) then η else lo (oppositeEdge c z)
  have φr : ∀ i < x, rungsRung c φ i = rungsRung c lo i := fun i hi => (hφ (none, i) (opposite_links.2 ⟨hi.le, Or.inl rfl⟩)).trans (ite_eq_right (by simp; omega))
  have φx : rungsRung c φ x = η := (hφ (none, x) (opposite_links.2 ⟨le_rfl, Or.inl rfl⟩)).trans (ite_eq_left rfl)
  have φs : ∀ a, ∀ i < x, rungsSide c φ a i = rungsSide c lo a i := fun a i hi => (hφ (some a, i) (opposite_links.2 ⟨hi.le, Or.inr hi⟩)).trans (ite_eq_right (by simp))
  have φ0 : ∀ p q, BranchLink G B' p q → 0 < φ s(p, q) := by
    intro p q h
    rcases (H'.link _ _).1 h with ⟨a, j, hj, rfl, rfl⟩ | ⟨a, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [rungs_rung φ]
      rcases hj.lt_or_eq with hj | rfl
      · rw [φr j hj]; exact hlo _ _ (H.rung false (by omega))
      · rw [φx]; exact η0
    · change 0 < rungsSide c φ a j
      rw [φs a j hj]; exact hlo _ _ (H.side a (by omega))
    · rw [fanShared_swap]
      change 0 < rungsSide c φ a j
      rw [φs a j hj]; exact hlo _ _ (H.side a (by omega))
  obtain ⟨l, rfl⟩ : ∃ l, P = c b x :: l := by
    have := hP.head
    cases P with
    | nil => simp at this
    | cons z l => exact ⟨l, by simp at this; rw [this]⟩
  obtain ⟨T, t1, t2, t3⟩ := fanWays_map (G' := G) (B' := B') (w := fun E => 1 * ψ E + η * (1 : ℝ)) (w' := φ) (p := p) (fun v hv => by
      obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
      rw [hp a j hj]; exact (mB _).2 ⟨a, _, min_le_right _ _, rfl⟩) (fun u v h => by
      have h0 := hψ u v h
      have side : ∀ a, ∀ j < K, (c a (min j x) = c a (min (j + 1) x)) ∨ (BranchLink G B' (c a (min j x)) (c a (min (j + 1) x)) ∧ φ s(c a (min j x), c a (min (j + 1) x)) ≤ ψ s(c a j, c a (j + 1))) := fun a j hj => by
        by_cases hjx : j < x
        · right
          rw [min_eq_left hjx.le, min_eq_left (show j + 1 ≤ x from hjx)]
          exact ⟨H'.side a hjx, (φs a j hjx).le.trans (h2 a j hjx)⟩
        · left; rw [min_eq_right (by omega), min_eq_right (by omega)]
      rcases (H.link _ _).1 h with ⟨a, j, hj, rfl, rfl⟩ | ⟨a, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · right
        rw [hp _ _ hj, hp _ _ hj]
        refine ⟨H'.rung a (min_le_right _ _), ?_⟩
        rw [rungs_rung ψ] at h0
        rw [rungs_rung φ, rungs_rung ψ]
        rcases Nat.lt_or_ge j x with hjx | hjx
        · rw [min_eq_left hjx.le, φr j hjx]; linarith [h1 j hjx]
        · rw [min_eq_right hjx, φx]; linarith
      · rw [hp _ _ hj.le, hp _ _ hj]
        rcases side a j hj with h | ⟨h, h'⟩
        · exact Or.inl ⟨h, by linarith⟩
        · exact Or.inr ⟨h, by linarith⟩
      · rw [hp _ _ hj.le, hp _ _ hj]
        rcases side a j hj with h | ⟨h, h'⟩
        · exact Or.inl ⟨h.symm, by linarith⟩
        · exact Or.inr ⟨looks_symm h, by rw [Sym2.eq_swap, fanShared_swap]; linarith⟩) l (c b x) ⟨rfl, hP.last, hP.chain, fun v hv => (hP.mem v).1 hv⟩
  rw [hp b x hx, min_self, hp b' k hk, min_eq_right hxk] at t1
  rw [hp b x hx, min_self] at t2 t3
  rw [fanLadders_lin 1 η ψ (fun _ => (1 : ℝ))] at t2
  have tT : ModesTour G B' (c b x) (c b' x) (c b x :: T) := t1.tour fun v hv => by
    obtain ⟨a, j, hj, rfl⟩ := (mB v).1 hv
    have := t3 (c a j) ((hP.mem _).2 (H.node a (hj.trans hx)))
    rwa [hp a j (hj.trans hx), min_eq_left hj] at this
  obtain ⟨Q, hQ, hmin⟩ := chords_shortest ⟨_, tT⟩ φ0
  have use := fanLadders_two H' φ0 hQ hmin (none, x) (opposite_links.2 ⟨le_rfl, Or.inl rfl⟩)
  have r0 : 0 < rungsRung c lo x := hlo _ _ (H.rung false hx)
  have w1 : walkWeight lo Q ≤ walkWeight φ Q + 2 * rungsRung c lo x := by
    have v1 : ∑ i ∈ Finset.range x, (longRungsUse c Q (none, i) : ℝ) * rungsRung c φ i = ∑ i ∈ Finset.range x, (longRungsUse c Q (none, i) : ℝ) * rungsRung c lo i :=
      Finset.sum_congr rfl fun i hi => by rw [φr i (Finset.mem_range.1 hi)]
    have v2 : ∑ i ∈ Finset.range x, ((longRungsUse c Q (some false, i) : ℝ) * rungsSide c φ false i + (longRungsUse c Q (some true, i) : ℝ) * rungsSide c φ true i) =
        ∑ i ∈ Finset.range x, ((longRungsUse c Q (some false, i) : ℝ) * rungsSide c lo false i + (longRungsUse c Q (some true, i) : ℝ) * rungsSide c lo true i) :=
      Finset.sum_congr rfl fun i hi => by rw [φs _ i (Finset.mem_range.1 hi), φs _ i (Finset.mem_range.1 hi)]
    rw [longRungs_weight H' lo hQ, longRungs_weight H' φ hQ, Finset.sum_range_succ, Finset.sum_range_succ _ x, φx, v1, v2]
    have u1 : (longRungsUse c Q (none, x) : ℝ) ≤ 2 := by exact_mod_cast use
    have u2 := mul_le_mul_of_nonneg_right u1 r0.le
    have u3 : 0 ≤ (longRungsUse c Q (none, x) : ℝ) * η := by positivity
    linarith
  have w2 := hmin _ tT
  have hQ' : LooksWay G B (c b x) (c b' x) Q := ⟨hQ.head, hQ.last, hQ.chain.imp fun _ _ h => up h, fun v hv => sub v ((hQ.mem v).1 hv)⟩
  have hQm : ∀ a i, i ≤ x → c a i ∈ Q := fun a i hi => (hQ.mem _).2 (H'.node a hi)
  by_cases hb : b' = b
  · subst hb
    exact ⟨Q, hQ', hQm, by linarith⟩
  · obtain rfl : b' = !b := by revert hb; cases b <;> cases b' <;> simp
    obtain ⟨M, m1, m2, m3⟩ := longRungs_glue hQ' (rungs_pair (looks_symm (H.rung b hx)))
    refine ⟨M, m1, fun a i hi => (m3 _).2 (Or.inl (hQm a i hi)), ?_⟩
    rw [m2, rungs_pair_weight, Sym2.eq_swap, rungs_rung lo]
    linarith

omit [DecidableEq V] in
/-- A walk read backwards. -/
theorem fanShared_reverse {P : List V} (hP : ModesTour G B g e P) : ModesTour G B e g P.reverse :=
  ⟨by rw [List.head?_reverse]; exact hP.last, by rw [List.getLast?_reverse]; exact hP.head, List.isChain_reverse.2 (hP.chain.imp fun _ _ h => looks_symm h), fun v => by rw [List.mem_reverse]; exact hP.mem v⟩

/-- **The whole tour**: a walk that is done with the columns `x, …, y - 1` and stands in column `y`, and what another tour `P` pays before column `x` (`ψ`) and behind column `y` (`ψ'`). -/
theorem fanShared_whole [Fintype V] (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hxy : x ≤ y) (hy : y ≤ K) {b b' : Bool} {f : ℕ → Bool} {σ d : Bool} {κ : ℝ} (h : FanSharedSt G B c lo (c b x) f x y y σ d κ)
    {P : List V} (hP : ModesTour G B (c b x) (c b' y) P) {ψ' : Sym2 V → ℝ} (hψ : ∀ a b, BranchLink G B a b → 0 ≤ ψ s(a, b)) (hψ' : ∀ a b, BranchLink G B a b → 0 ≤ ψ' s(a, b))
    (h1 : ∀ i < x, rungsRung c lo i ≤ rungsRung c ψ i) (h2 : ∀ a, ∀ i < x, rungsSide c lo a i ≤ rungsSide c ψ a i) (h3 : ∀ i, y < i → i ≤ K → rungsRung c lo i ≤ rungsRung c ψ' i) (h4 : ∀ a i, y ≤ i → i < K → rungsSide c lo a i ≤ rungsSide c ψ' a i)
    {D : ℝ} (hD : 0 < D) : ∃ W, ModesTour G B (c b x) (c b' y) W ∧ walkWeight lo W ≤ κ + walkWeight ψ P + walkWeight ψ' P + 2 * D + 3 * rungsRung c lo x + 5 * rungsRung c lo y := by
  have hx : x ≤ K := hxy.trans hy
  obtain ⟨n, n1, n2, n3⟩ := fanShared_outer H hlo hψ hxy hy hP h1 h2 hD
  obtain ⟨n', n1', n2', n3'⟩ := fanShared_outer (x := K - y) (k := K - x) (c := fun a j => c a (K - j)) (b := b') (b' := b) (P := P.reverse) (ψ := ψ') H.turn hlo hψ' (by omega) (by omega)
    (by simpa only [Nat.sub_sub_self hy, Nat.sub_sub_self hx] using fanShared_reverse hP) (fun i hi => h3 (K - i) (by omega) (by omega)) (fun a i hi => by
      rw [fanApart_turned_side c lo _ (by omega), fanApart_turned_side c ψ' _ (by omega)]; exact h4 a _ (by omega) (by omega)) hD
  have e1 : rungsRung (fun a j => c a (K - j)) lo (K - y) = rungsRung c lo y := by simp only [rungsRung, Nat.sub_sub_self hy]
  simp only [Nat.sub_sub_self hy] at n1' n2' n3'
  rw [e1, looks_reverse] at n3'
  have r0 : 0 < rungsRung c lo y := hlo _ _ (H.rung false hy)
  -- both nodes of column `y`, and to the end
  obtain ⟨l, X, l1, l2, l3, l4, l5⟩ := h
  obtain ⟨T, t1, t2, t3⟩ : ∃ T, LooksWay G B (c σ y) (c b' y) T ∧ (∀ a, c a y ∈ T) ∧ walkWeight lo T ≤ 2 * rungsRung c lo y := by
    by_cases hb : b' = σ
    · subst hb
      obtain ⟨T, t1, t2, t3⟩ := longRungs_glue (rungs_pair (H.rung b' hy)) (rungs_pair (looks_symm (H.rung b' hy)))
      refine ⟨T, t1, fun a => (t3 _).2 (Or.inl ?_), by rw [t2, rungs_pair_weight, rungs_pair_weight, Sym2.eq_swap (a := c (!b') y), rungs_rung lo]; linarith⟩
      cases a <;> cases b' <;> simp
    · obtain rfl : b' = !σ := by revert hb; cases σ <;> cases b' <;> simp
      refine ⟨_, rungs_pair (H.rung σ hy), fun a => by cases a <;> cases σ <;> simp, by rw [rungs_pair_weight, rungs_rung lo]; linarith⟩
  obtain ⟨M, m1, m2, m3⟩ := longRungs_glue l1 t1
  obtain ⟨N, q1, q2, q3, q4⟩ := fanShared_fill (fun v => ∃ a i, x ≤ i ∧ i < y ∧ v = c a i) _ X rfl l2 M m1 (by
    rintro v ⟨a, i, i1, i2, rfl⟩
    obtain ⟨u, u1, u2⟩ := l5 a i i1 i2
    refine ⟨u, (m3 _).2 ?_, u2⟩
    rcases u1 with u1 | ⟨-, rfl⟩
    · exact Or.inl u1
    · exact Or.inr (t2 _))
  obtain ⟨N₁, a1, a2, a3⟩ := fanLadders_add (φ := lo) q1 (List.mem_of_mem_head? q1.head) n1
  obtain ⟨N₂, b1, b2, b3⟩ := fanLadders_add (φ := lo) a1 (List.mem_of_mem_getLast? a1.last) n1'
  refine ⟨N₂, b1.tour fun v hv => ?_, by rw [b3, a3]; rw [m2] at q4; linarith⟩
  obtain ⟨a, i, hi, rfl⟩ := (H.mem v).1 hv
  rw [b2, a2]
  by_cases i1 : i ≤ x
  · exact Or.inl (Or.inr (n2 a i i1))
  by_cases i2 : i < y
  · exact Or.inl (Or.inl (q3 _ ⟨a, i, by omega, i2, rfl⟩))
  · have := n2' a (K - i) (by omega)
    rw [Nat.sub_sub_self hi] at this
    exact Or.inr this

end Outer

/-! ## What two walks use -/

section Count

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {g e : V} {P : List V} {f : ℕ → Bool} {x y : ℕ}

/-- A used link is a link of the block, and it is counted. -/
theorem fanShared_use {E : Sym2 V} : ∀ l : List V, l.IsChain (BranchLink G B) → E ∈ chordsUsed l → (∃ u v, BranchLink G B u v ∧ E = s(u, v)) ∧ modesUse E l ≠ 0
  | [], _, h => absurd h (Finset.notMem_empty _)
  | [_], _, h => absurd h (Finset.notMem_empty _)
  | a :: b :: l, hc, h => by
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hc
    rw [shortSides_use]
    rcases Finset.mem_insert.1 (show E ∈ insert s(a, b) (chordsUsed (b :: l)) from h) with rfl | h
    · exact ⟨⟨a, b, h1, rfl⟩, by rw [ite_eq_left rfl]; omega⟩
    · obtain ⟨h3, h4⟩ := fanShared_use (b :: l) h2 h
      exact ⟨h3, by omega⟩

/-- **A walk uses many links.**  `κ` puts the nodes into groups.  A walk through `n + 1` groups uses links between at least `n` different pairs of groups. -/
theorem fanShared_groups (κ : V → ℕ) : ∀ l : List V, l ≠ [] → (l.toFinset.image κ).card ≤ 1 + (((chordsUsed l).image (Sym2.map κ)).filter fun E => ¬ E.IsDiag).card
  | [], h => absurd rfl h
  | [a], _ => by simp
  | a :: b :: l, _ => by
    have ih := fanShared_groups κ (b :: l) (by simp)
    have e1 : chordsUsed (a :: b :: l) = insert s(a, b) (chordsUsed (b :: l)) := rfl
    have e2 : (a :: b :: l).toFinset.image κ = insert (κ a) ((b :: l).toFinset.image κ) := by rw [List.toFinset_cons, Finset.image_insert]
    rw [e1, Finset.image_insert, e2]
    by_cases h : κ a ∈ (b :: l).toFinset.image κ
    · rw [Finset.insert_eq_of_mem h]
      exact ih.trans (Nat.add_le_add_left (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))) _)
    · have hab : κ a ≠ κ b := fun h' => h (h' ▸ Finset.mem_image_of_mem κ (by simp))
      have hn : Sym2.map κ s(a, b) ∉ (chordsUsed (b :: l)).image (Sym2.map κ) := fun h1 => by
        obtain ⟨E, hE, he⟩ := Finset.mem_image.1 h1
        induction E using Sym2.ind with
        | _ u v =>
          rw [Sym2.map_mk, Sym2.map_mk] at he
          rcases Sym2.eq_iff.1 he with ⟨h2, -⟩ | ⟨-, h2⟩
          · exact h (h2 ▸ Finset.mem_image_of_mem κ (List.mem_toFinset.2 (chordsUsed_mem (Sym2.mem_mk_left u v) _ hE)))
          · exact h (h2 ▸ Finset.mem_image_of_mem κ (List.mem_toFinset.2 (chordsUsed_mem (Sym2.mem_mk_right u v) _ hE)))
      rw [Finset.filter_insert, ite_eq_left (by rw [Sym2.map_mk, Sym2.mk_isDiag_iff]; exact hab), Finset.card_insert_of_notMem (fun h => hn (Finset.mem_filter.1 h).1), Finset.card_insert_of_notMem h]
      omega

/-- **The groups**: nodes joined by the links on the sides `f` from column `x` on.  The two nodes of column `x` have the numbers `0` and `1`; the node behind a long link of gap `i` begins the group `i + 2`. -/
def fanSharedNo (f : ℕ → Bool) (x : ℕ) (σ : Bool) : ℕ → ℕ
  | 0 => cond σ 0 1
  | i + 1 => if i + 1 ≤ x then cond σ 0 1 else if f i = σ then fanSharedNo f x σ i else i + 2

/-- Up to column `x`. -/
theorem fanShared_no_le (σ : Bool) {i : ℕ} (hi : i ≤ x) : fanSharedNo f x σ i = cond σ 0 1 := by
  cases i with
  | zero => rfl
  | succ i => rw [fanSharedNo, ite_eq_left hi]

/-- Along a short link. -/
theorem fanShared_no_short {i : ℕ} (hi : x ≤ i) : fanSharedNo f x (f i) (i + 1) = fanSharedNo f x (f i) i := by
  rw [fanSharedNo, ite_eq_right (by omega), ite_eq_left rfl]

/-- Behind a long link. -/
theorem fanShared_no_long {i : ℕ} (hi : x ≤ i) : fanSharedNo f x (!f i) (i + 1) = i + 2 := by
  rw [fanSharedNo, ite_eq_right (by omega), ite_eq_right (by cases f i <;> simp)]

/-- **The number of used links**: among the long links and the inner rungs between the columns `x` and `y`, each tour uses all but one of a number that is as large as the number of gaps. -/
theorem fanShared_count (H : RungsLadder G B K c) (hxy : x ≤ y) (hy : y ≤ K) (hP : ModesTour G B g e P) :
    y - x ≤ ((Finset.Ico x y).filter fun j => longRungsUse c P (some (!f j), j) ≠ 0).card + ((Finset.Ico (x + 1) y).filter fun j => longRungsUse c P (none, j) ≠ 0).card + 1 := by
  obtain ⟨κ, hκ⟩ := fanShared_extend H fun a j => fanSharedNo f x a (min j y)
  have hne : P ≠ [] := fun h => by have := hP.head; rw [h] at this; simp at this
  have h1 := fanShared_groups κ P hne
  -- the groups
  have h2 : y - x + 2 ≤ (P.toFinset.image κ).card := by
    have e1 : (insert 0 (insert 1 ((Finset.Ico x y).image (· + 2)))).card = y - x + 2 := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (add_left_injective 2), Nat.card_Ico]
    rw [← e1]
    have mem : ∀ a j, j ≤ K → κ (c a j) ∈ P.toFinset.image κ := fun a j hj => Finset.mem_image_of_mem κ (List.mem_toFinset.2 ((hP.mem _).2 (H.node a hj)))
    refine Finset.card_le_card fun n hn => ?_
    rcases Finset.mem_insert.1 hn with rfl | hn
    · have := mem true x (hxy.trans hy)
      rwa [hκ _ _ (hxy.trans hy), min_eq_left hxy, fanShared_no_le _ le_rfl] at this
    rcases Finset.mem_insert.1 hn with rfl | hn
    · have := mem false x (hxy.trans hy)
      rwa [hκ _ _ (hxy.trans hy), min_eq_left hxy, fanShared_no_le _ le_rfl] at this
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hn
    have hi := Finset.mem_Ico.1 hi
    have := mem (!f i) (i + 1) (by omega)
    rwa [hκ _ _ (by omega), min_eq_left (by omega), fanShared_no_long hi.1] at this
  -- the pairs
  let gL : ℕ → Sym2 ℕ := fun j => s(κ (c (!f j) j), κ (c (!f j) (j + 1)))
  let gR : ℕ → Sym2 ℕ := fun j => s(κ (c false j), κ (c true j))
  set AL := (Finset.Ico x y).filter fun j => longRungsUse c P (some (!f j), j) ≠ 0 with hAL
  set AR := (Finset.Ico (x + 1) y).filter fun j => longRungsUse c P (none, j) ≠ 0 with hAR
  have h3 : ((chordsUsed P).image (Sym2.map κ)).filter (fun E => ¬ E.IsDiag) ⊆ AL.image gL ∪ insert (gR x) (insert (gR y) (AR.image gR)) := by
    intro E hE
    obtain ⟨hE, hd⟩ := Finset.mem_filter.1 hE
    obtain ⟨E, hE', rfl⟩ := Finset.mem_image.1 hE
    obtain ⟨⟨u, v, huv, rfl⟩, hu0⟩ := fanShared_use P hP.chain hE'
    obtain ⟨⟨z, j⟩, hz, hz'⟩ := opposite_edge_exists H huv
    have eE : s(u, v) = oppositeEdge c (z, j) := by
      unfold oppositeEdge
      rcases hz' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      exact Sym2.eq_swap
    have hu : longRungsUse c P (z, j) ≠ 0 := by
      unfold longRungsUse; rw [← eE]; exact hu0
    rw [eE] at hd ⊢
    rw [opposite_links] at hz
    rcases z with _ | a
    · -- a rung
      have e1 : Sym2.map κ (oppositeEdge c (none, j)) = s(fanSharedNo f x false (min j y), fanSharedNo f x true (min j y)) := by
        rw [← hκ _ _ hz.1, ← hκ _ _ hz.1]; rfl
      refine Finset.mem_union_right _ ?_
      by_cases j1 : j ≤ x
      · refine Finset.mem_insert.2 (Or.inl ?_)
        rw [e1, min_eq_left (j1.trans hxy)]; simp only [gR]
        rw [hκ _ _ (hxy.trans hy), hκ _ _ (hxy.trans hy), min_eq_left hxy, fanShared_no_le _ j1, fanShared_no_le _ j1, fanShared_no_le _ le_rfl, fanShared_no_le _ le_rfl]
      by_cases j2 : y ≤ j
      · refine Finset.mem_insert_of_mem (Finset.mem_insert.2 (Or.inl ?_))
        rw [e1, min_eq_right j2]; simp only [gR]
        rw [hκ _ _ hy, hκ _ _ hy, min_self]
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, hu⟩, rfl⟩))
    · -- a side link
      have hj : j < K := hz.2.resolve_left (by simp)
      have e1 : Sym2.map κ (oppositeEdge c (some a, j)) = s(fanSharedNo f x a (min j y), fanSharedNo f x a (min (j + 1) y)) := by
        rw [← hκ _ _ hz.1, ← hκ _ _ hj]; rfl
      rw [e1, Sym2.mk_isDiag_iff] at hd
      by_cases j1 : j < x
      · refine absurd ?_ hd
        rw [min_eq_left (by omega), min_eq_left (by omega), fanShared_no_le _ j1.le, fanShared_no_le _ j1]
      by_cases j2 : y ≤ j
      · refine absurd ?_ hd
        rw [min_eq_right j2, min_eq_right (by omega)]
      by_cases ha : a = f j
      · refine absurd ?_ hd
        subst ha
        rw [min_eq_left (by omega), min_eq_left (by omega), fanShared_no_short (by omega)]
      · obtain rfl : a = !f j := by revert ha; cases a <;> cases f j <;> simp
        exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, hu⟩, rfl⟩)
  have h4 := Finset.card_le_card h3
  have h5 := Finset.card_union_le (AL.image gL) (insert (gR x) (insert (gR y) (AR.image gR)))
  have h6 := Finset.card_insert_le (gR x) (insert (gR y) (AR.image gR))
  have h7 := Finset.card_insert_le (gR y) (AR.image gR)
  have h8 := Finset.card_image_le (s := AL) (f := gL)
  have h9 := Finset.card_image_le (s := AR) (f := gR)
  omega

/-- **Parity**, for any two ends. -/
theorem fanShared_parity (H : RungsLadder G B K c) {a b : Bool} {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K) (hP : ModesTour G B (c a i) (c b k) P) (Q : Bool → ℕ → Prop) :
    (∑ x ∈ oppositeCut K Q, longRungsUse c P x) % 2 = 0 ↔ (Q a i ↔ Q b k) := by
  obtain ⟨hh, hl, hc, -⟩ := hP
  cases P with
  | nil => simp at hh
  | cons x l =>
    obtain rfl : x = c a i := by simpa using hh
    have h3 := ladders_parity (opposite_cut H Q) (c b k) l _ hl hc
    rwa [Finset.sum_image (s := oppositeCut K Q) ((opposite_edge_inj H).mono fun x hx => Finset.mem_coe.2 (opposite_mem_cut.1 (Finset.mem_coe.1 hx)).1), opposite_set H hi, opposite_set H hk] at h3

/-- **At an inner node** the links are used an even number of times, and at least twice. -/
theorem fanShared_node (H : RungsLadder G B K c) {a b : Bool} {i k j : ℕ} (hi : i ≤ K) (hk : k ≤ K) (hP : ModesTour G B (c a i) (c b k) P) (τ : Bool) (hj : j + 1 < K) (h1 : i ≠ j + 1) (h2 : k ≠ j + 1) :
    (longRungsUse c P (none, j + 1) + longRungsUse c P (some τ, j) + longRungsUse c P (some τ, j + 1)) % 2 = 0 ∧
      longRungsUse c P (none, j + 1) + longRungsUse c P (some τ, j) + longRungsUse c P (some τ, j + 1) ≠ 0 := by
  set Q : Bool → ℕ → Prop := fun σ m => σ = τ ∧ m = j + 1 with hQ
  have cut : oppositeCut K Q = {(none, j + 1), (some τ, j), (some τ, j + 1)} := by
    ext ⟨z, m⟩
    rw [opposite_mem_cut, opposite_links]
    rcases z with _ | z
    · simp only [oppositeTail, oppositeHead, hQ, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      cases τ <;> simp <;> omega
    · simp only [oppositeTail, oppositeHead, hQ, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      cases τ <;> cases z <;> simp <;> omega
  have e1 : ∑ x ∈ oppositeCut K Q, longRungsUse c P x = longRungsUse c P (none, j + 1) + longRungsUse c P (some τ, j) + longRungsUse c P (some τ, j + 1) := by
    rw [cut, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton, add_assoc]
  refine ⟨?_, fun h0 => ?_⟩
  · rw [← e1]; exact (fanShared_parity H hi hk hP Q).2 (by simp [hQ, h1, h2])
  · rw [← e1] at h0
    have := longRungs_cut H Q hP (fun x hx => Finset.sum_eq_zero_iff.1 h0 x hx) (a := τ) (b := τ) (i := j + 1) (k := j) hj.le (by omega)
    simp [hQ] at this

/-- **At an inner column** the long link before it, its rung and the long link behind it on the other side are used an odd number of times, if the walk starts before and ends behind it. -/
theorem fanShared_change (H : RungsLadder G B K c) {a b : Bool} {i k j : ℕ} (hk : k ≤ K) (hP : ModesTour G B (c a i) (c b k) P) (τ : Bool) (h1 : i < j + 1) (h2 : j + 1 < k) :
    (longRungsUse c P (none, j + 1) + longRungsUse c P (some (!τ), j) + longRungsUse c P (some τ, j + 1)) % 2 = 1 := by
  set Q : Bool → ℕ → Prop := fun σ m => m < j + 1 ∨ (m = j + 1 ∧ σ = τ) with hQ
  have cut : oppositeCut K Q = {(none, j + 1), (some (!τ), j), (some τ, j + 1)} := by
    ext ⟨z, m⟩
    rw [opposite_mem_cut, opposite_links]
    rcases z with _ | z
    · simp only [oppositeTail, oppositeHead, hQ, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      cases τ <;> simp <;> omega
    · simp only [oppositeTail, oppositeHead, hQ, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      cases τ <;> cases z <;> simp <;> omega
  have e1 : ∑ x ∈ oppositeCut K Q, longRungsUse c P x = longRungsUse c P (none, j + 1) + longRungsUse c P (some (!τ), j) + longRungsUse c P (some τ, j + 1) := by
    rw [cut, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton, add_assoc]
  have h := fanShared_parity H (by omega) hk hP Q
  rw [e1] at h
  have : ¬ (Q a i ↔ Q b k) := fun h => by
    have : Q b k := h.1 (Or.inl h1)
    rcases this with h | ⟨h, -⟩ <;> omega
  have := mt h.1 this
  omega

/-- **Two neighbouring nodes of one side** are not reached by the link between them alone. -/
theorem fanShared_pair (H : RungsLadder G B K c) (hP : ModesTour G B g e P) (τ : Bool) {j : ℕ} (hj : j + 2 ≤ K) (h1 : longRungsUse c P (none, j + 1) = 0) (h2 : longRungsUse c P (some τ, j) = 0)
    (h3 : longRungsUse c P (none, j + 2) = 0) (h4 : longRungsUse c P (some τ, j + 2) = 0) : False := by
  have := longRungs_cut H (fun σ m => σ = τ ∧ (m = j + 1 ∨ m = j + 2)) hP (fun ⟨z, m⟩ hz => by
    rw [opposite_mem_cut, opposite_links] at hz
    rcases z with _ | z
    · simp only [oppositeTail, oppositeHead] at hz
      have : m = j + 1 ∨ m = j + 2 := by
        by_contra h; exact hz.2 (by simp [h])
      rcases this with rfl | rfl
      · exact h1
      · exact h3
    · simp only [oppositeTail, oppositeHead] at hz
      have : z = τ ∧ (m = j ∨ m = j + 2) := by
        by_contra h
        refine hz.2 ?_
        by_cases hzt : z = τ
        · have h' : ¬ (m = j ∨ m = j + 2) := fun h' => h ⟨hzt, h'⟩
          simp only [hzt, true_and]; omega
        · simp [hzt]
      obtain ⟨rfl, rfl | rfl⟩ := this
      · exact h2
      · exact h4) (a := τ) (b := τ) (i := j + 1) (k := j) (by omega) (by omega)
  simp at this

end Count

/-! ## The account -/

section Account

variable {x y : ℕ} {f : ℕ → Bool} {a z a' z' : ℕ → ℕ} {r l s : ℕ → ℝ} {D U : ℝ}

/-- A sum over the columns before. -/
theorem fanShared_shift {F : ℕ → ℝ} (hF : ∀ j, x ≤ j → j < y → 0 ≤ F j) : ∑ j ∈ Finset.Ico (x + 1) y, F (j - 1) ≤ ∑ j ∈ Finset.Ico x y, F j := by
  have e1 : ∑ j ∈ Finset.Ico (x + 1) y, F (j - 1) = ∑ j ∈ (Finset.Ico (x + 1) y).image (· - 1), F j := by
    rw [Finset.sum_image fun i hi j hj h => ?_]
    have := Finset.mem_Ico.1 (Finset.mem_coe.1 hi)
    have := Finset.mem_Ico.1 (Finset.mem_coe.1 hj)
    omega
  rw [e1]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j hj _ => hF j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
  have := Finset.mem_Ico.1 hi
  exact Finset.mem_Ico.2 (by omega)

/-- **The account of two walks.**  `a`, `z` count the uses of the long links by two walks, `a'`, `z'` those of the rungs.  At an inner node of the long side these numbers are even, at a change they are odd, and each walk uses many links.
Then the four walks of `fanShared_four` cost at most twice what the two walks pay, less `D` for each change, up to a constant for each link that both walks use. -/
theorem fanShared_account (hxy : x < y) (hD : 0 < D) (l1 : ∀ j, x ≤ j → j < y → D ≤ l j ∧ l j ≤ U) (r1 : ∀ j, x < j → j < y → D ≤ r j ∧ r j ≤ U) (s1 : ∀ j, x ≤ j → j < y → 0 ≤ s j)
    (n1 : ∀ j, x < j → j < y → f (j - 1) = f j → (a' j + a (j - 1) + a j) % 2 = 0 ∧ a' j + a (j - 1) + a j ≠ 0) (n2 : ∀ j, x < j → j < y → f (j - 1) = f j → (z' j + z (j - 1) + z j) % 2 = 0 ∧ z' j + z (j - 1) + z j ≠ 0)
    (c1 : ∀ j, x < j → j < y → f (j - 1) ≠ f j → (a' j + a (j - 1) + a j) % 2 = 1) (c2 : ∀ j, x < j → j < y → f (j - 1) ≠ f j → (z' j + z (j - 1) + z j) % 2 = 1)
    (p1 : ∀ j, x < j → j + 1 < y → f (j - 1) = f j → f j = f (j + 1) → ¬ (a' j = 0 ∧ a (j - 1) = 0 ∧ a' (j + 1) = 0 ∧ a (j + 1) = 0))
    (p2 : ∀ j, x < j → j + 1 < y → f (j - 1) = f j → f j = f (j + 1) → ¬ (z' j = 0 ∧ z (j - 1) = 0 ∧ z' (j + 1) = 0 ∧ z (j + 1) = 0))
    (q1 : y - x ≤ ((Finset.Ico x y).filter fun j => a j ≠ 0).card + ((Finset.Ico (x + 1) y).filter fun j => a' j ≠ 0).card + 1)
    (q2 : y - x ≤ ((Finset.Ico x y).filter fun j => z j ≠ 0).card + ((Finset.Ico (x + 1) y).filter fun j => z' j ≠ 0).card + 1) :
    ∃ k : ℕ → Option Bool, (∀ j, k j ≠ none → x < j ∧ j < y ∧ f (j - 1) = f j) ∧ (∀ j, ¬ (k j = some true ∧ k (j + 1) = some false)) ∧
      ∑ j ∈ Finset.Ico (x + 1) y, fanSharedInc r l s f k j + D * ((Finset.Ico (x + 1) y).filter fun j => f (j - 1) ≠ f j).card ≤
        2 * ∑ j ∈ Finset.Ico x y, ((a j : ℝ) + z j) * l j + 2 * ∑ j ∈ Finset.Ico (x + 1) y, ((a' j : ℝ) + z' j) * r j + 2 * ∑ j ∈ Finset.Ico x y, s j +
          12 * U * (2 * (((Finset.Ico x y).filter fun j => a j ≠ 0 ∧ z j ≠ 0).card + ((Finset.Ico (x + 1) y).filter fun j => a' j ≠ 0 ∧ z' j ≠ 0).card : ℕ) + 1) := by
  classical
  have U0 : 0 < U := hD.trans_le ((l1 x le_rfl hxy).1.trans (l1 x le_rfl hxy).2)
  -- a column is good if exactly one of the walks uses each of its three links
  let good : ℕ → Prop := fun j => ¬ (a (j - 1) ≠ 0 ↔ z (j - 1) ≠ 0) ∧ ¬ (a' j ≠ 0 ↔ z' j ≠ 0) ∧ ¬ (a j ≠ 0 ↔ z j ≠ 0)
  have pick : ∀ j, ∃ v : Option Bool, (v ≠ none → x < j ∧ j < y ∧ f (j - 1) = f j ∧ good j) ∧ (v = some true → ¬ (a j ≠ 0 ↔ a (j - 1) ≠ 0) ∧ ¬ (a j ≠ 0 ↔ a' j ≠ 0)) ∧
      (v = some false → ¬ (a (j - 1) ≠ 0 ↔ a j ≠ 0) ∧ ¬ (a (j - 1) ≠ 0 ↔ a' j ≠ 0)) ∧
      (v = none → x < j → j < y → f (j - 1) = f j → good j → ¬ (¬ (a j ≠ 0 ↔ a (j - 1) ≠ 0) ∧ ¬ (a j ≠ 0 ↔ a' j ≠ 0)) ∧ ¬ (¬ (a (j - 1) ≠ 0 ↔ a j ≠ 0) ∧ ¬ (a (j - 1) ≠ 0 ↔ a' j ≠ 0))) := fun j => by
    by_cases h : x < j ∧ j < y ∧ f (j - 1) = f j ∧ good j
    · by_cases h1 : ¬ (a j ≠ 0 ↔ a (j - 1) ≠ 0) ∧ ¬ (a j ≠ 0 ↔ a' j ≠ 0)
      · exact ⟨some true, fun _ => h, fun _ => h1, fun h => by simp at h, fun h => by simp at h⟩
      by_cases h2 : ¬ (a (j - 1) ≠ 0 ↔ a j ≠ 0) ∧ ¬ (a (j - 1) ≠ 0 ↔ a' j ≠ 0)
      · exact ⟨some false, fun _ => h, fun h => by simp at h, fun _ => h2, fun h => by simp at h⟩
      · exact ⟨none, fun h => absurd rfl h, fun h => by simp at h, fun h => by simp at h, fun _ _ _ _ _ => ⟨h1, h2⟩⟩
    · exact ⟨none, fun h => absurd rfl h, fun h => by simp at h, fun h => by simp at h, fun _ h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ h⟩
  choose k k1 k2 k3 k4 using pick
  have kr : ∀ j, k j = some true → x < j ∧ j < y ∧ f (j - 1) = f j ∧ good j ∧ ¬ (a j ≠ 0 ↔ a (j - 1) ≠ 0) ∧ ¬ (a j ≠ 0 ↔ a' j ≠ 0) := fun j h => by
    obtain ⟨h1, h2, h3, h4⟩ := k1 j (by rw [h]; simp)
    exact ⟨h1, h2, h3, h4, k2 j h⟩
  have kl : ∀ j, k j = some false → x < j ∧ j < y ∧ f (j - 1) = f j ∧ good j ∧ ¬ (a (j - 1) ≠ 0 ↔ a j ≠ 0) ∧ ¬ (a (j - 1) ≠ 0 ↔ a' j ≠ 0) := fun j h => by
    obtain ⟨h1, h2, h3, h4⟩ := k1 j (by rw [h]; simp)
    exact ⟨h1, h2, h3, h4, k3 j h⟩
  have kk : ∀ j, ¬ (k j = some true ∧ k (j + 1) = some false) := fun j ⟨h, h'⟩ => by
    obtain ⟨b1, b2, b3, ⟨b4, b5, b6⟩, b7, b8⟩ := kr j h
    obtain ⟨d1, d2, d3, ⟨d4, d5, d6⟩, d7, d8⟩ := kl (j + 1) h'
    have := p1 j b1 d2 b3 d3
    have := p2 j b1 d2 b3 d3
    simp only [Nat.add_sub_cancel] at d4 d7 d8
    omega
  refine ⟨k, fun j h => ⟨(k1 j h).1, (k1 j h).2.1, (k1 j h).2.2.1⟩, kk, ?_⟩
  -- the counts
  let eL : ℕ → ℕ := fun j => if k j = some true then 1 else 0
  let eL' : ℕ → ℕ := fun j => if k (j + 1) = some false then 1 else 0
  let pL : ℕ → ℕ := fun j => if 2 ≤ a j + z j ∧ k j ≠ some true ∧ k (j + 1) ≠ some false then 1 else 0
  let bL : ℕ → ℕ := fun j => if (a j ≠ 0 ↔ z j ≠ 0) then 1 else 0
  let bR : ℕ → ℕ := fun j => if (a' j ≠ 0 ↔ z' j ≠ 0) then 1 else 0
  let eR : ℕ → ℕ := fun j => if f (j - 1) = f j ∧ k j = none then 1 else 0
  let pR : ℕ → ℕ := fun j => if f (j - 1) ≠ f j ∧ 2 ≤ a' j + z' j then 1 else 0
  let gd : ℕ → ℕ := fun j => if good j then 0 else 1
  have hL : ∀ j, x ≤ j → j < y → 1 + eL j + eL' j + pL j ≤ a j + z j + bL j := fun j j1 j2 => by
    have h1 := kr j
    have h2 := kl (j + 1)
    simp only [Nat.add_sub_cancel] at h2
    have h3 := kk j
    by_cases e1 : k j = some true
    · obtain ⟨b1, b2, b3, ⟨b4, b5, b6⟩, b7, b8⟩ := h1 e1
      have := n1 j b1 b2 b3
      have := n2 j b1 b2 b3
      have e2 : k (j + 1) ≠ some false := fun h => h3 ⟨e1, h⟩
      simp only [eL, eL', pL, bL, e1, e2, ite_true, ite_false, not_true_eq_false, false_and, and_false, ne_eq]
      omega
    by_cases e2 : k (j + 1) = some false
    · obtain ⟨b1, b2, b3, ⟨b4, b5, b6⟩, b7, b8⟩ := h2 e2
      have q1 := n1 (j + 1) b1 b2 b3
      have q2 := n2 (j + 1) b1 b2 b3
      simp only [Nat.add_sub_cancel] at b4 q1 q2
      simp only [eL, eL', pL, bL, e1, e2, ite_true, ite_false, not_true_eq_false, and_false, ne_eq]
      omega
    · simp only [eL, eL', pL, bL, e1, e2, ite_false, ne_eq, not_false_eq_true, and_true]
      split_ifs <;> omega
  have hR : ∀ j, x < j → j < y → 1 + eR j + pR j ≤ a' j + z' j + 2 * gd j := fun j j1 j2 => by
    by_cases hg : good j
    · obtain ⟨b4, b5, b6⟩ := hg
      by_cases hf : f (j - 1) = f j
      · by_cases hk : k j = none
        · have h1 := k4 j hk j1 j2 hf ⟨b4, b5, b6⟩
          have := n1 j j1 j2 hf
          have := n2 j j1 j2 hf
          have hg : good j := ⟨b4, b5, b6⟩
          simp only [eR, pR, gd, hf, hk, hg, ite_true, ite_false, ne_eq, not_true_eq_false, false_and, and_self]
          omega
        · have hg : good j := ⟨b4, b5, b6⟩
          simp only [eR, pR, gd, hf, hk, hg, ite_true, ite_false, ne_eq, not_true_eq_false, false_and, and_false]
          omega
      · have hg : good j := ⟨b4, b5, b6⟩
        simp only [eR, pR, gd, hf, hg, ite_true, ite_false, ne_eq, not_false_eq_true, true_and, false_and]
        split_ifs <;> omega
    · simp only [eR, pR, gd, hg, ite_false]
      by_cases hf : f (j - 1) = f j
      · simp only [hf, ne_eq, not_true_eq_false, false_and, ite_false, true_and]
        split_ifs <;> omega
      · simp only [hf, ne_eq, not_false_eq_true, true_and, false_and, ite_false]
        split_ifs <;> omega
  have hC : ∀ j, x < j → j < y → f (j - 1) ≠ f j → ¬ (k (j - 1) = some true ∨ k (j + 1) = some false) → 1 ≤ pL (j - 1) + pL j + pR j + gd j := fun j j1 j2 hf hs => by
    push Not at hs
    by_cases hg : good j
    · obtain ⟨b4, b5, b6⟩ := hg
      have hk : k j = none := by
        by_contra h; exact hf (k1 j h).2.2.1
      have := c1 j j1 j2 hf
      have := c2 j j1 j2 hf
      have e1 : j - 1 + 1 = j := by omega
      by_cases m1 : 2 ≤ a (j - 1) + z (j - 1)
      · have : pL (j - 1) = 1 := ite_eq_left ⟨m1, hs.1, by rw [e1, hk]; simp⟩
        omega
      by_cases m2 : 2 ≤ a j + z j
      · have : pL j = 1 := ite_eq_left ⟨m2, by rw [hk]; simp, hs.2⟩
        omega
      · have : pR j = 1 := ite_eq_left ⟨hf, by omega⟩
        omega
    · have : gd j = 1 := ite_eq_right hg
      omega
  have hG : ∀ j, gd j ≤ bL (j - 1) + bR j + bL j := fun j => by
    simp only [gd, bL, bR, good]
    split_ifs <;> omega
  -- one column
  have col : ∀ j ∈ Finset.Ico (x + 1) y, fanSharedInc r l s f k j + D * (if f (j - 1) ≠ f j then 1 else 0) ≤
      ((2 * l j + 2 * s j + 2 * eL j * l j + D * pL j) + (2 * eL' (j - 1) * l (j - 1) + D * pL (j - 1))) + (2 * r j + 2 * eR j * r j + D * pR j + D * gd j) := fun j hj => by
    have hj := Finset.mem_Ico.1 hj
    have r0 := r1 j (by omega) hj.2
    have l0 := l1 j (by omega) hj.2
    have l0' := l1 (j - 1) (by omega) (by omega)
    have t1 : 0 ≤ D * (pL j : ℝ) := by positivity
    have t2 : 0 ≤ D * (pL (j - 1) : ℝ) := by positivity
    have t3 : 0 ≤ D * (pR j : ℝ) := by positivity
    have t4 : 0 ≤ D * (gd j : ℝ) := by positivity
    have t5 : 0 ≤ 2 * (eL j : ℝ) * l j := mul_nonneg (by positivity) (by linarith)
    have t6 : 0 ≤ 2 * (eL' (j - 1) : ℝ) * l (j - 1) := mul_nonneg (by positivity) (by linarith)
    have t7 : 0 ≤ 2 * (eR j : ℝ) * r j := mul_nonneg (by positivity) (by linarith)
    unfold fanSharedInc
    by_cases hf : f (j - 1) = f j
    · rw [ite_eq_left hf, ite_eq_right (not_not.2 hf)]
      have e1 : j - 1 + 1 = j := by omega
      rcases hk : k j with _ | _ | _
      · have e2 : (eR j : ℝ) = 1 := by simp only [eR]; rw [ite_eq_left ⟨hf, hk⟩, Nat.cast_one]
        simp only [fanSharedE, hk]; rw [e2] at t7 ⊢; linarith
      · have e2 : (eL' (j - 1) : ℝ) = 1 := by simp only [eL']; rw [ite_eq_left (by rw [e1, hk]), Nat.cast_one]
        simp only [fanSharedE, hk]; rw [e2] at t6 ⊢; linarith
      · have e2 : (eL j : ℝ) = 1 := by simp only [eL]; rw [ite_eq_left hk, Nat.cast_one]
        simp only [fanSharedE, hk]; rw [e2] at t5 ⊢; linarith
    · rw [ite_eq_right hf, ite_eq_left hf]
      by_cases hs : k (j - 1) = some true ∨ k (j + 1) = some false
      · rw [ite_eq_left hs]; linarith
      · rw [ite_eq_right hs]
        have h1 : (1 : ℝ) ≤ pL (j - 1) + pL j + pR j + gd j := by exact_mod_cast hC j (by omega) hj.2 hf hs
        have := mul_le_mul_of_nonneg_left h1 hD.le
        linarith
  have sL : ∀ j ∈ Finset.Ico x y, (2 * l j + 2 * s j + 2 * eL j * l j + D * pL j) + (2 * eL' j * l j + D * pL j) ≤ 2 * (((a j : ℝ) + z j) * l j) + 2 * s j + 2 * U * bL j := fun j hj => by
    have hj := Finset.mem_Ico.1 hj
    have l0 := l1 j hj.1 hj.2
    have h1 : (1 : ℝ) + eL j + eL' j + pL j ≤ a j + z j + bL j := by exact_mod_cast hL j hj.1 hj.2
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ l j)
    have h3 : D * (pL j : ℝ) ≤ l j * pL j := mul_le_mul_of_nonneg_right l0.1 (Nat.cast_nonneg _)
    have h4 : l j * (bL j : ℝ) ≤ U * bL j := mul_le_mul_of_nonneg_right l0.2 (Nat.cast_nonneg _)
    linarith
  have sR : ∀ j ∈ Finset.Ico (x + 1) y, 2 * r j + 2 * eR j * r j + D * pR j + D * gd j ≤ 2 * (((a' j : ℝ) + z' j) * r j) + 5 * U * gd j := fun j hj => by
    have hj := Finset.mem_Ico.1 hj
    have r0 := r1 j (by omega) hj.2
    have h1 : (1 : ℝ) + eR j + pR j ≤ a' j + z' j + 2 * gd j := by exact_mod_cast hR j (by omega) hj.2
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ r j)
    have h3 : D * (pR j : ℝ) ≤ r j * pR j := mul_le_mul_of_nonneg_right r0.1 (Nat.cast_nonneg _)
    have h4 : r j * (gd j : ℝ) ≤ U * gd j := mul_le_mul_of_nonneg_right r0.2 (Nat.cast_nonneg _)
    have h5 : D * (gd j : ℝ) ≤ U * gd j := mul_le_mul_of_nonneg_right (r0.1.trans r0.2) (Nat.cast_nonneg _)
    have h6 : 0 ≤ D * (pR j : ℝ) := by positivity
    linarith
  -- the sums
  have T1 := Finset.sum_le_sum col
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at T1
  have T2 := fanShared_shift (x := x) (y := y) (F := fun j => 2 * eL' j * l j + D * pL j) fun j j1 j2 => by
    have := l1 j j1 j2
    have : 0 ≤ 2 * (eL' j : ℝ) * l j := mul_nonneg (by positivity) (by linarith)
    positivity
  have T3 : ∑ j ∈ Finset.Ico (x + 1) y, (2 * l j + 2 * s j + 2 * eL j * l j + D * pL j) ≤ ∑ j ∈ Finset.Ico x y, (2 * l j + 2 * s j + 2 * eL j * l j + D * pL j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) le_rfl) fun j hj _ => by
      have hj := Finset.mem_Ico.1 hj
      have := l1 j hj.1 hj.2
      have := s1 j hj.1 hj.2
      have : 0 ≤ 2 * (eL j : ℝ) * l j := mul_nonneg (by positivity) (by linarith)
      have : 0 ≤ D * (pL j : ℝ) := by positivity
      linarith
  have T4 := Finset.sum_le_sum sL
  have E4 : ∑ j ∈ Finset.Ico x y, (2 * (((a j : ℝ) + z j) * l j) + 2 * s j + 2 * U * bL j) = 2 * ∑ j ∈ Finset.Ico x y, ((a j : ℝ) + z j) * l j + 2 * ∑ j ∈ Finset.Ico x y, s j + 2 * U * ∑ j ∈ Finset.Ico x y, (bL j : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [E4, Finset.sum_add_distrib] at T4
  have T5 := Finset.sum_le_sum sR
  rw [Finset.sum_add_distrib (f := fun j => 2 * (((a' j : ℝ) + z' j) * r j)), ← Finset.mul_sum, ← Finset.mul_sum] at T5
  have T6 : ∑ j ∈ Finset.Ico (x + 1) y, (gd j : ℝ) ≤ 2 * ∑ j ∈ Finset.Ico x y, (bL j : ℝ) + ∑ j ∈ Finset.Ico (x + 1) y, (bR j : ℝ) := by
    have h1 : ∑ j ∈ Finset.Ico (x + 1) y, (gd j : ℝ) ≤ ∑ j ∈ Finset.Ico (x + 1) y, ((bL (j - 1) : ℝ) + bR j + bL j) := Finset.sum_le_sum fun j _ => by exact_mod_cast hG j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
    have h2 := fanShared_shift (x := x) (y := y) (F := fun j => (bL j : ℝ)) fun j _ _ => Nat.cast_nonneg _
    have h3 : ∑ j ∈ Finset.Ico (x + 1) y, (bL j : ℝ) ≤ ∑ j ∈ Finset.Ico x y, (bL j : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) le_rfl) fun j _ _ => Nat.cast_nonneg _
    linarith
  -- few links are bad
  have cnt : ∀ (S : Finset ℕ) (u v : ℕ → ℕ), (S.filter fun j => u j ≠ 0).card + (S.filter fun j => v j ≠ 0).card + ∑ j ∈ S, (if (u j ≠ 0 ↔ v j ≠ 0) then 1 else 0) = S.card + 2 * (S.filter fun j => u j ≠ 0 ∧ v j ≠ 0).card := fun S u v => by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : u j = 0 <;> by_cases h2 : v j = 0 <;> simp [h1, h2]
  have B1 := cnt (Finset.Ico x y) a z
  have B2 := cnt (Finset.Ico (x + 1) y) a' z'
  rw [Nat.card_Ico] at B1 B2
  set qs := ((Finset.Ico x y).filter fun j => a j ≠ 0 ∧ z j ≠ 0).card + ((Finset.Ico (x + 1) y).filter fun j => a' j ≠ 0 ∧ z' j ≠ 0).card with hqs
  have B3 : ∑ j ∈ Finset.Ico x y, bL j + ∑ j ∈ Finset.Ico (x + 1) y, bR j ≤ 2 * qs + 1 := by
    simp only [bL, bR]; omega
  have B4 : ∑ j ∈ Finset.Ico x y, (bL j : ℝ) + ∑ j ∈ Finset.Ico (x + 1) y, (bR j : ℝ) ≤ 2 * qs + 1 := by exact_mod_cast B3
  have B5 : 0 ≤ ∑ j ∈ Finset.Ico (x + 1) y, (bR j : ℝ) := Finset.sum_nonneg fun j _ => Nat.cast_nonneg _
  have B6 := mul_le_mul_of_nonneg_left T6 (by positivity : 0 ≤ 5 * U)
  have B7 := mul_le_mul_of_nonneg_left B4 (by positivity : 0 ≤ 12 * U)
  have B8 := mul_nonneg U0.le B5
  have N1 : (((Finset.Ico (x + 1) y).filter fun j => f (j - 1) ≠ f j).card : ℝ) = ∑ j ∈ Finset.Ico (x + 1) y, (if f (j - 1) ≠ f j then (1 : ℝ) else 0) := by
    rw [Finset.card_filter]; push_cast; rfl
  rw [N1]
  linarith

end Account

/-! ## Two nearly best walks share links, or the ends are near -/

section Core

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo w : Sym2 V → ℝ} {θ : ℝ} {g e : V} {P Z : List V} {f : ℕ → Bool} {x y : ℕ} {b b' : Bool} {D U : ℝ}

/-- **The number of links that both walks use**, among the long links and the inner rungs between the columns `x` and `y`. -/
def fanSharedBoth (c : Bool → ℕ → V) (f : ℕ → Bool) (x y : ℕ) (P Z : List V) : ℕ :=
  ((Finset.Ico x y).filter fun j => longRungsUse c P (some (!f j), j) ≠ 0 ∧ longRungsUse c Z (some (!f j), j) ≠ 0).card + ((Finset.Ico (x + 1) y).filter fun j => longRungsUse c P (none, j) ≠ 0 ∧ longRungsUse c Z (none, j) ≠ 0).card

/-- **The number of changes** of the short side strictly between the columns `x` and `y`. -/
def fanSharedChanges (f : ℕ → Bool) (x y : ℕ) : ℕ := ((Finset.Ico (x + 1) y).filter fun j => f (j - 1) ≠ f j).card

/-- A walk pays for the links between the columns `x` and `y`, and for those before and behind them. -/
theorem fanShared_parts (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hxy : x ≤ y) (hy : y ≤ K) (f : ℕ → Bool) : ∃ ψ ψ' : Sym2 V → ℝ, (∀ a b, BranchLink G B a b → 0 ≤ ψ s(a, b)) ∧ (∀ a b, BranchLink G B a b → 0 ≤ ψ' s(a, b)) ∧
    (∀ i < x, rungsRung c lo i ≤ rungsRung c ψ i) ∧ (∀ a, ∀ i < x, rungsSide c lo a i ≤ rungsSide c ψ a i) ∧ (∀ i, y < i → i ≤ K → rungsRung c lo i ≤ rungsRung c ψ' i) ∧ (∀ a i, y ≤ i → i < K → rungsSide c lo a i ≤ rungsSide c ψ' a i) ∧
    ∀ g e P, ModesTour G B g e P → ∑ j ∈ Finset.Ico x y, (longRungsUse c P (some (!f j), j) : ℝ) * rungsSide c lo (!f j) j + ∑ j ∈ Finset.Ico (x + 1) y, (longRungsUse c P (none, j) : ℝ) * rungsRung c lo j + walkWeight ψ P + walkWeight ψ' P ≤ walkWeight lo P := by
  obtain ⟨ψ, hψ⟩ := longRungs_extend H fun z => if z.2 < x then lo (oppositeEdge c z) else 0
  obtain ⟨ψ', hψ'⟩ := longRungs_extend H fun z => if y < z.2 ∨ (y = z.2 ∧ z.1 ≠ none) then lo (oppositeEdge c z) else 0
  have mr : ∀ i ≤ K, (none, i) ∈ oppositeLinks K := fun i hi => opposite_links.2 ⟨hi, Or.inl rfl⟩
  have ms : ∀ a, ∀ i < K, (some a, i) ∈ oppositeLinks K := fun a i hi => opposite_links.2 ⟨hi.le, Or.inr hi⟩
  have r1 : ∀ i ≤ K, rungsRung c ψ i = if i < x then rungsRung c lo i else 0 := fun i hi => hψ _ (mr i hi)
  have r2 : ∀ i ≤ K, rungsRung c ψ' i = if y < i then rungsRung c lo i else 0 := fun i hi => (hψ' _ (mr i hi)).trans (by simp only [ne_eq, not_true_eq_false, and_false, or_false]; rfl)
  have s1 : ∀ a, ∀ i < K, rungsSide c ψ a i = if i < x then rungsSide c lo a i else 0 := fun a i hi => hψ _ (ms a i hi)
  have s2 : ∀ a, ∀ i < K, rungsSide c ψ' a i = if y ≤ i then rungsSide c lo a i else 0 := fun a i hi => (hψ' _ (ms a i hi)).trans (by
    have : (y < i ∨ (y = i ∧ (some a : Option Bool) ≠ none)) ↔ y ≤ i := by simp; omega
    simp only [this]; rfl)
  have pr : ∀ i ≤ K, 0 < rungsRung c lo i := fun i hi => hlo _ _ (H.rung false hi)
  have ps : ∀ a, ∀ i < K, 0 < rungsSide c lo a i := fun a i hi => hlo _ _ (H.side a hi)
  -- a price list that is not negative on the rungs and on the side links
  have pos : ∀ φ : Sym2 V → ℝ, (∀ i ≤ K, 0 ≤ rungsRung c φ i) → (∀ a, ∀ i < K, 0 ≤ rungsSide c φ a i) → ∀ a b, BranchLink G B a b → 0 ≤ φ s(a, b) := fun φ h1 h2 a b h => by
    rcases (H.link _ _).1 h with ⟨a, j, hj, rfl, rfl⟩ | ⟨a, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [rungs_rung φ]; exact h1 j hj
    · exact h2 a j hj
    · rw [fanShared_swap]; exact h2 a j hj
  refine ⟨ψ, ψ', pos ψ (fun i hi => ?_) (fun a i hi => ?_), pos ψ' (fun i hi => ?_) (fun a i hi => ?_), fun i hi => ?_, fun a i hi => ?_, fun i h1 h2 => ?_, fun a i h1 h2 => ?_, fun g e P hP => ?_⟩
  · rw [r1 i hi]; split_ifs; exacts [(pr i hi).le, le_rfl]
  · rw [s1 a i hi]; split_ifs; exacts [(ps a i hi).le, le_rfl]
  · rw [r2 i hi]; split_ifs; exacts [(pr i hi).le, le_rfl]
  · rw [s2 a i hi]; split_ifs; exacts [(ps a i hi).le, le_rfl]
  · rw [r1 i (by omega), ite_eq_left hi]
  · rw [s1 a i (by omega), ite_eq_left hi]
  · rw [r2 i h2, ite_eq_left h1]
  · rw [s2 a i h2, ite_eq_left h1]
  · have key : ∑ j ∈ Finset.Ico x y, (longRungsUse c P (some (!f j), j) : ℝ) * rungsSide c lo (!f j) j + ∑ j ∈ Finset.Ico (x + 1) y, (longRungsUse c P (none, j) : ℝ) * rungsRung c lo j ≤ walkWeight (fun E => 1 * lo E + (-1) * (1 * ψ E + 1 * ψ' E)) P := by
      set χ : Sym2 V → ℝ := fun E => 1 * lo E + (-1) * (1 * ψ E + 1 * ψ' E) with hχ
      have χr : ∀ i ≤ K, rungsRung c χ i = rungsRung c lo i - rungsRung c ψ i - rungsRung c ψ' i := fun i _ => by simp only [hχ, rungsRung]; ring
      have χs : ∀ a i, rungsSide c χ a i = rungsSide c lo a i - rungsSide c ψ a i - rungsSide c ψ' a i := fun a i => by simp only [hχ, rungsSide]; ring
      have χr0 : ∀ i ≤ K, 0 ≤ rungsRung c χ i := fun i hi => by
        have := pr i hi
        rw [χr i hi, r1 i hi, r2 i hi]; split_ifs <;> first | omega | linarith
      have χs0 : ∀ a, ∀ i < K, 0 ≤ rungsSide c χ a i := fun a i hi => by
        have := ps a i hi
        rw [χs, s1 a i hi, s2 a i hi]; split_ifs <;> first | omega | linarith
      rw [longRungs_weight H χ hP, add_comm]
      refine add_le_add ?_ ?_
      · refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Ico (x + 1) y) (fun j hj => Finset.mem_range.2 (by have := Finset.mem_Ico.1 hj; omega)) fun j hj _ => mul_nonneg (Nat.cast_nonneg _) (χr0 j (by have := Finset.mem_range.1 hj; omega)))
        have hj := Finset.mem_Ico.1 hj
        rw [χr j (by omega), r1 j (by omega), r2 j (by omega), ite_eq_right (by omega), ite_eq_right (by omega), sub_zero, sub_zero]
      · refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Ico x y) (fun j hj => Finset.mem_range.2 (by have := Finset.mem_Ico.1 hj; omega)) fun j hj _ =>
          add_nonneg (mul_nonneg (Nat.cast_nonneg _) (χs0 _ j (Finset.mem_range.1 hj))) (mul_nonneg (Nat.cast_nonneg _) (χs0 _ j (Finset.mem_range.1 hj))))
        have hj := Finset.mem_Ico.1 hj
        have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (longRungsUse c P (some false, j))) (χs0 false j (by omega))
        have h2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (longRungsUse c P (some true, j))) (χs0 true j (by omega))
        have h3 : ∀ a, rungsSide c χ a j = rungsSide c lo a j := fun a => by
          rw [χs, s1 a j (by omega), s2 a j (by omega), ite_eq_right (by omega), ite_eq_right (by omega), sub_zero, sub_zero]
        rw [h3] at h1 h2
        rw [h3, h3]
        cases f j <;> simp only [Bool.not_false, Bool.not_true] <;> linarith
    rw [fanLadders_lin, fanLadders_lin] at key
    linarith

/-- **The core.**  Between the columns `x` and `y` of the ends all rungs and all long links have prices in `[D, U]`.  `P` is a walk of least price and `Z` any walk.
Then `Z` is dearer than `P` by a part `D / 2` for each change of the short side, up to the short links, a constant, and a constant for each long link or rung that both walks use.  Nothing is asked of the ladder before and behind these columns. -/
theorem fanShared_core [Fintype V] (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hxy : x < y) (hy : y ≤ K) (hD : 0 < D) (hl : ∀ j, x ≤ j → j < y → D ≤ rungsSide c lo (!f j) j ∧ rungsSide c lo (!f j) j ≤ U)
    (hr : ∀ j, x < j → j < y → D ≤ rungsRung c lo j) (hr' : ∀ j, x ≤ j → j ≤ y → rungsRung c lo j ≤ U) (hP : ModesTour G B (c b x) (c b' y) P) (hmin : ∀ Q, ModesTour G B (c b x) (c b' y) Q → walkWeight lo P ≤ walkWeight lo Q) (hZ : ModesTour G B (c b x) (c b' y) Z) :
    2 * walkWeight lo P + D * fanSharedChanges f x y ≤ 2 * walkWeight lo Z + 14 * ∑ j ∈ Finset.Ico x y, rungsSide c lo (f j) j + 64 * U + 24 * U * fanSharedBoth c f x y P Z := by
  have ps : ∀ a, ∀ i < K, 0 < rungsSide c lo a i := fun a i hi => hlo _ _ (H.side a hi)
  have hx : x ≤ K := hxy.le.trans hy
  have node : ∀ T, ModesTour G B (c b x) (c b' y) T → ∀ j, x < j → j < y → f (j - 1) = f j → (longRungsUse c T (none, j) + longRungsUse c T (some (!f (j - 1)), j - 1) + longRungsUse c T (some (!f j), j)) % 2 = 0 ∧
      longRungsUse c T (none, j) + longRungsUse c T (some (!f (j - 1)), j - 1) + longRungsUse c T (some (!f j), j) ≠ 0 := fun T hT j j1 j2 hf => by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [hf]
    exact fanShared_node H hx hy hT (!f (i + 1)) (by omega) (by omega) (by omega)
  have change : ∀ T, ModesTour G B (c b x) (c b' y) T → ∀ j, x < j → j < y → f (j - 1) ≠ f j → (longRungsUse c T (none, j) + longRungsUse c T (some (!f (j - 1)), j - 1) + longRungsUse c T (some (!f j), j)) % 2 = 1 := fun T hT j j1 j2 hf => by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e1 : f (i + 1 - 1) = !f (i + 1) := by revert hf; cases f (i + 1 - 1) <;> cases f (i + 1) <;> simp
    rw [e1]
    exact fanShared_change H hy hT (!f (i + 1)) (by omega) (by omega)
  have pair : ∀ T, ModesTour G B (c b x) (c b' y) T → ∀ j, x < j → j + 1 < y → f (j - 1) = f j → f j = f (j + 1) →
      ¬ (longRungsUse c T (none, j) = 0 ∧ longRungsUse c T (some (!f (j - 1)), j - 1) = 0 ∧ longRungsUse c T (none, j + 1) = 0 ∧ longRungsUse c T (some (!f (j + 1)), j + 1) = 0) := fun T hT j j1 j2 hf hf' ⟨h1, h2, h3, h4⟩ => by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [hf] at h2
    rw [← hf'] at h4
    exact fanShared_pair H hT (!f (i + 1)) (j := i) (by omega) h1 h2 h3 h4
  obtain ⟨k, k1, k2, acc⟩ := fanShared_account (f := f) (a := fun j => longRungsUse c P (some (!f j), j)) (z := fun j => longRungsUse c Z (some (!f j), j)) (a' := fun j => longRungsUse c P (none, j)) (z' := fun j => longRungsUse c Z (none, j))
    (r := rungsRung c lo) (l := fun j => rungsSide c lo (!f j) j) (s := fun j => rungsSide c lo (f j) j) (U := U) hxy hD hl (fun j j1 j2 => ⟨hr j j1 j2, hr' j j1.le j2.le⟩) (fun j _ j2 => (ps _ j (by omega)).le)
    (node P hP) (node Z hZ) (change P hP) (change Z hZ) (pair P hP) (pair Z hZ) (fanShared_count H hxy.le hy hP) (fanShared_count H hxy.le hy hZ)
  obtain ⟨σ, d, κ, st, hκ⟩ := fanShared_four (f := f) H hlo (b := b) hxy hy k1 k2 le_rfl
  obtain ⟨ψ, ψ', a1, a2, a3, a4, a5, a6, a7⟩ := fanShared_parts H hlo hxy.le hy f
  obtain ⟨W, w1, w2⟩ := fanShared_whole H hlo hxy.le hy st hP a1 a2 a3 a4 a5 a6 hD
  obtain ⟨W', w1', w2'⟩ := fanShared_whole H hlo hxy.le hy st hZ a1 a2 a3 a4 a5 a6 hD
  have m1 := hmin W w1
  have m2 := hmin W' w1'
  have p1 := a7 _ _ P hP
  have p2 := a7 _ _ Z hZ
  have u0 := hl x le_rfl hxy
  have u1 := hr' x le_rfl hxy.le
  have u2 := hr' y hxy.le le_rfl
  have s0 : rungsSide c lo (f x) x ≤ ∑ j ∈ Finset.Ico x y, rungsSide c lo (f j) j :=
    Finset.single_le_sum (f := fun j => rungsSide c lo (f j) j) (fun j hj => (ps _ j (by have := Finset.mem_Ico.1 hj; omega)).le) (Finset.mem_Ico.2 ⟨le_rfl, hxy⟩)
  simp only [add_mul, Finset.sum_add_distrib] at acc
  change _ + D * (fanSharedChanges f x y : ℝ) ≤ _ + 12 * U * (2 * (fanSharedBoth c f x y P Z : ℝ) + 1) at acc
  linarith

/-- A link that is counted is a used link. -/
theorem fanShared_mem {E : Sym2 V} : ∀ l : List V, modesUse E l ≠ 0 → E ∈ chordsUsed l
  | [], h => absurd rfl h
  | [_], h => absurd rfl h
  | a :: b :: l, h => by
    rw [shortSides_use] at h
    by_cases hE : s(a, b) = E
    · exact Finset.mem_insert.2 (Or.inl hE.symm)
    · rw [ite_eq_right hE, zero_add] at h
      exact Finset.mem_insert_of_mem (fanShared_mem (b :: l) h)

/-- **The links that both walks use gain**: `(θ - 1) D` for each of them. -/
theorem fanShared_gain (H : RungsLadder G B K c) (hθ : 1 ≤ θ) (hw : ChordsOk G B lo θ w) (hy : y ≤ K) (hl : ∀ j, x ≤ j → j < y → D ≤ rungsSide c lo (!f j) j) (hr : ∀ j, x < j → j < y → D ≤ rungsRung c lo j) (hP : ModesTour G B g e P) (hZ : ModesTour G B g e Z) :
    walkWeight w P + θ * walkWeight lo Z + (θ - 1) * (D * fanSharedBoth c f x y P Z) ≤ θ * walkWeight lo P + θ * walkWeight w Z := by
  set SL := (Finset.Ico x y).filter fun j => longRungsUse c P (some (!f j), j) ≠ 0 ∧ longRungsUse c Z (some (!f j), j) ≠ 0 with hSL
  set SR := (Finset.Ico (x + 1) y).filter fun j => longRungsUse c P (none, j) ≠ 0 ∧ longRungsUse c Z (none, j) ≠ 0 with hSR
  let L : Finset (Option Bool × ℕ) := SL.image (fun j => (some (!f j), j)) ∪ SR.image fun j => (none, j)
  have mem : ∀ z ∈ L, z ∈ oppositeLinks K ∧ D ≤ lo (oppositeEdge c z) ∧ longRungsUse c P z ≠ 0 ∧ longRungsUse c Z z ≠ 0 := fun z hz => by
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
      have h1 := Finset.mem_Ico.1 h1
      exact ⟨opposite_links.2 ⟨by omega, Or.inr (by omega)⟩, hl j h1.1 h1.2, h2⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
      have h1 := Finset.mem_Ico.1 h1
      exact ⟨opposite_links.2 ⟨by omega, Or.inl rfl⟩, hr j (by omega) h1.2, h2⟩
  have cL : L.card = fanSharedBoth c f x y P Z := by
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ fun i j h => (Prod.mk.injEq _ _ _ _ ▸ h).2, Finset.card_image_of_injective _ fun i j h => (Prod.mk.injEq _ _ _ _ ▸ h).2]
    · rfl
    · refine Finset.disjoint_left.2 fun z h1 h2 => ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨j, -, h⟩ := Finset.mem_image.1 h2
      simp at h
  have inj : Set.InjOn (oppositeEdge c) (L : Set (Option Bool × ℕ)) := (opposite_edge_inj H).mono fun z hz => Finset.mem_coe.2 (mem z (Finset.mem_coe.1 hz)).1
  have low : D * fanSharedBoth c f x y P Z ≤ ∑ E ∈ L.image (oppositeEdge c), lo E := by
    rw [Finset.sum_image inj, ← cL, mul_comm, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun z hz => (mem z hz).2.1
  have part : ∀ (φ : Sym2 V → ℝ) (T : List V), (∀ a b, BranchLink G B a b → 0 ≤ φ s(a, b)) → ModesTour G B g e T → (∀ z ∈ L, longRungsUse c T z ≠ 0) → ∑ E ∈ L.image (oppositeEdge c), φ E ≤ walkWeight φ T := fun φ T hφ hT h => by
    have h' : ∀ E ∈ chordsUsed T, 0 ≤ φ E := fun E hE => by
      obtain ⟨⟨u, v, huv, rfl⟩, -⟩ := fanShared_use T hT.chain hE
      exact hφ u v huv
    rw [ladders_weight (T := chordsUsed T) φ T (Finset.Subset.refl _)]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun E hE => ?_) fun E hE _ => h' E hE).trans (Finset.sum_le_sum fun E hE => le_mul_of_one_le_left (h' E hE) ?_)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hE
      exact fanShared_mem T (h z hz)
    · exact_mod_cast Nat.one_le_iff_ne_zero.2 (fanShared_use T hT.chain hE).2
  have b1 := part (fun E => θ * lo E + (-1) * w E) P (fun a b h => by linarith [(hw a b h).2]) hP fun z hz => (mem z hz).2.2.1
  have b2 := part (fun E => 1 * w E + (-1) * lo E) Z (fun a b h => by linarith [(hw a b h).1]) hZ fun z hz => (mem z hz).2.2.2
  rw [fanLadders_lin, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at b1 b2
  have b3 : ∑ E ∈ L.image (oppositeEdge c), lo E ≤ ∑ E ∈ L.image (oppositeEdge c), w E := Finset.sum_le_sum fun E hE => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hE
    obtain ⟨⟨u, v, huv, h⟩, -⟩ := fanShared_use P hP.chain (fanShared_mem P (mem z hz).2.2.1)
    rw [h]; exact (hw u v huv).1
  have b4 := mul_le_mul_of_nonneg_left low (sub_nonneg.2 hθ)
  have b5 := mul_le_mul_of_nonneg_left b3 (sub_nonneg.2 hθ)
  have b6 := mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ θ)
  linarith

/-- **Following the walk of least price gains** `D / (144 M)` for each change of the short side, if there are at least `256 M` changes and the short links are light. -/
theorem fanShared_follow [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hxy : x < y) (hy : y ≤ K) (hD : 0 < D) {M : ℝ} (hM : 1 ≤ M) (hl : ∀ j, x ≤ j → j < y → D ≤ rungsSide c lo (!f j) j ∧ rungsSide c lo (!f j) j ≤ M * D)
    (hr : ∀ j, x < j → j < y → D ≤ rungsRung c lo j) (hr' : ∀ j, x ≤ j → j ≤ y → rungsRung c lo j ≤ M * D) (hn : 256 * M ≤ fanSharedChanges f x y) (hs : 56 * ∑ j ∈ Finset.Ico x y, rungsSide c lo (f j) j ≤ D * fanSharedChanges f x y) :
    FanChangeGain G B lo θ (c b x) (c b' y) (D * fanSharedChanges f x y / (144 * M)) := by
  obtain ⟨P, hP, hmin⟩ := chords_shortest (fanGate_tour H b b' (hxy.le.trans hy) hy) hlo
  refine ⟨fun _ => P, modes_online_const P, fun _ => hP, fun w hw Z hZ => ?_⟩
  have core := fanShared_core H hlo hxy hy hD hl hr hr' hP hmin hZ
  have share := fanShared_gain (θ := θ) (w := w) H (by linarith) hw hy (fun j j1 j2 => (hl j j1 j2).1) hr hP hZ
  set n : ℝ := ((fanSharedChanges f x y : ℕ) : ℝ) with hn'
  set q : ℝ := ((fanSharedBoth c f x y P Z : ℕ) : ℝ) with hq
  have q0 : 0 ≤ q := Nat.cast_nonneg _
  have M0 : 0 < M := by linarith
  have a1 : 256 * (M * D) ≤ D * n := by have := mul_le_mul_of_nonneg_left hn hD.le; linarith
  have a2 := hmin Z hZ
  have a3 : walkWeight lo Z ≤ walkWeight w Z := by
    have := fanLadders_used (φ := fun E => 1 * w E + (-1) * lo E) H (fun x y h => by linarith [(hw x y h).1]) hZ false (F := ∅) (Finset.empty_subset _) (by simp)
    rw [fanLadders_lin, Finset.sum_empty] at this
    linarith
  have a4 := mul_le_mul_of_nonneg_left a2 (by linarith : 0 ≤ θ)
  have Dn : 0 ≤ D * n := by nlinarith
  have e1 : D * n / (144 * M) * (144 * M) = D * n := div_mul_cancel₀ _ (by positivity)
  set γ := D * n / (144 * M) with hγ
  have γ0 : 0 ≤ γ := by positivity
  by_cases c0 : D * n ≤ 96 * M * (D * q)
  · -- many common links
    have b1 : γ ≤ 2 / 3 * (D * q) := by
      rw [hγ, div_le_iff₀ (by positivity)]; linarith
    have b2 : 2 / 3 * (D * q) ≤ (θ - 1) * (D * q) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · -- few common links
    have b1 : D * n / 8 ≤ walkWeight lo Z - walkWeight lo P := by nlinarith
    have b2 : γ ≤ D * n / 8 := by
      rw [hγ]; exact div_le_div_of_nonneg_left Dn (by norm_num) (by linarith)
    have b3 : walkWeight lo Z - walkWeight lo P ≤ θ * (walkWeight lo Z - walkWeight lo P) := le_mul_of_one_le_left (by linarith) (by linarith)
    have b4 : 0 ≤ (θ - 1) * (D * q) := mul_nonneg (by linarith) (by positivity)
    -- the robot pays at most `θ` times the lower price
    have b5 := mul_le_mul_of_nonneg_left a3 (by linarith : 0 ≤ θ)
    have b6 : walkWeight w P ≤ θ * walkWeight lo P := by
      have := fanLadders_used (φ := fun E => θ * lo E + (-1) * w E) H (fun x y h => by linarith [(hw x y h).2]) hP false (F := ∅) (Finset.empty_subset _) (by simp)
      rw [fanLadders_lin, Finset.sum_empty] at this
      linarith
    linarith

end Core

/-! ## The plan -/

section Plan

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {f : ℕ → Bool} {x y : ℕ} {D U : ℝ}

/-- **The class, by the sides `f`**: `f j` is a side with the shorter link in gap `j`.  Between the columns `x` and `y` the longer links and the rungs have prices in `[D, M D]`. -/
structure FanSharedEven (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (f : ℕ → Bool) (x y : ℕ) (D M : ℝ) : Prop where
  short : ∀ j, min x y ≤ j → j < max x y → rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j
  long : ∀ j, min x y ≤ j → j < max x y → D ≤ rungsSide c lo (!f j) j ∧ rungsSide c lo (!f j) j ≤ M * D
  rung : ∀ j, min x y < j → j < max x y → D ≤ rungsRung c lo j
  rung_le : ∀ j, min x y ≤ j → j ≤ max x y → rungsRung c lo j ≤ M * D

omit [DecidableEq V] in
/-- **A way from `s` to `t`** along the short links: it crosses a rung at each change, and one at each end at most. -/
theorem fanShared_way (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hxy : x < y) (hy : y ≤ K) (hr : ∀ j, x ≤ j → j ≤ y → rungsRung c lo j ≤ U) (b b' : Bool) :
    ∃ l, LooksWay G B (c b x) (c b' y) l ∧ walkWeight lo l ≤ ∑ j ∈ Finset.Ico x y, rungsSide c lo (f j) j + (fanSharedChanges f x y + 2) * U := by
  have r0 : ∀ j ≤ K, 0 < rungsRung c lo j := fun j hj => hlo _ _ (H.rung false hj)
  have U0 : 0 < U := (r0 x (by omega)).trans_le (hr x le_rfl hxy.le)
  -- change the side in a column
  have flip : ∀ {p : V} {a : Bool} {j : ℕ} {l : List V}, x ≤ j → j ≤ y → LooksWay G B p (c a j) l → ∀ a', ∃ l', LooksWay G B p (c a' j) l' ∧ walkWeight lo l' ≤ walkWeight lo l + U := fun {p a j l} j1 j2 hl a' => by
    by_cases ha : a' = a
    · subst ha; exact ⟨l, hl, by linarith⟩
    · obtain rfl : a' = !a := by revert ha; cases a <;> cases a' <;> simp
      obtain ⟨M, m1, m2, -⟩ := longRungs_glue hl (rungs_pair (H.rung a (by omega : j ≤ K)))
      exact ⟨M, m1, by rw [m2, rungs_pair_weight, rungs_rung lo]; linarith [hr j j1 j2]⟩
  have key : ∀ j, x + 1 ≤ j → j ≤ y → ∃ l, LooksWay G B (c b x) (c (f (j - 1)) j) l ∧ walkWeight lo l ≤ ∑ i ∈ Finset.Ico x j, rungsSide c lo (f i) i + (fanSharedChanges f x j + 1) * U := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨l, l1, l2⟩ := flip le_rfl hxy.le (opposite_stay H b x (by omega)) (f x)
      obtain ⟨M, m1, m2, -⟩ := longRungs_glue l1 (rungs_pair (H.side (f x) (by omega : x < K)))
      have e0 : walkWeight lo [c b x] = 0 := rfl
      refine ⟨M, m1, ?_⟩
      rw [m2, rungs_pair_weight, Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty]
      have : (0 : ℝ) ≤ (fanSharedChanges f x (x + 1) : ℝ) * U := by positivity
      change _ + rungsSide c lo (f x) x ≤ _
      linarith
    | succ j hj ih =>
      intro hjy
      obtain ⟨l, l1, l2⟩ := ih (by omega)
      rw [Finset.sum_Ico_succ_top (by omega)]
      have e1 : fanSharedChanges f x (j + 1) = fanSharedChanges f x j + if f (j - 1) ≠ f j then 1 else 0 := by
        unfold fanSharedChanges
        rw [Finset.card_filter, Finset.card_filter, Finset.sum_Ico_succ_top hj]
      obtain ⟨l', l3, l4⟩ : ∃ l', LooksWay G B (c b x) (c (f j) j) l' ∧ walkWeight lo l' ≤ walkWeight lo l + (if f (j - 1) ≠ f j then 1 else 0 : ℕ) * U := by
        by_cases hf : f (j - 1) = f j
        · rw [ite_eq_right (not_not.2 hf)]; exact ⟨l, hf ▸ l1, by simp⟩
        · rw [ite_eq_left hf, Nat.cast_one, one_mul]; exact flip (by omega) (by omega) l1 (f j)
      obtain ⟨M, m1, m2, -⟩ := longRungs_glue l3 (rungs_pair (H.side (f j) (by omega : j < K)))
      refine ⟨M, m1, ?_⟩
      rw [m2, rungs_pair_weight, e1, Nat.cast_add]
      change _ + rungsSide c lo (f j) j ≤ _
      linarith
  obtain ⟨l, l1, l2⟩ := key y hxy le_rfl
  obtain ⟨l', l3, l4⟩ := flip hxy.le le_rfl l1 b'
  exact ⟨l', l3, by linarith⟩

/-- **The plan, the start on the left.** -/
theorem fanShared_right_plan [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {M : ℕ} (hM : 1 ≤ M) (hxy : x ≤ y) (hy : y ≤ K) (hD : 0 < D) (h : FanSharedEven c lo f x y D M) (b b' : Bool) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (θ - 1 / 10 ^ (1218 * (256 * M) + 3700)) W := by
  obtain ⟨hs, hl, hr, hr'⟩ := h
  have e1 : fanSharedChanges f x y = ((Finset.Ico (min x y + 1) (max x y)).filter fun j => f (j - 1) ≠ f j).card := by rw [min_eq_left hxy, max_eq_right hxy]; rfl
  by_cases c0 : fanSharedChanges f x y ≤ 256 * M
  · exact fanMany_plan H h1 h2 hlo (256 * M) (hxy.trans hy) hy b b' f hs (e1 ▸ c0)
  rw [min_eq_left hxy, max_eq_right hxy] at hs hl hr hr'
  have hxy' : x < y := by
    by_contra h
    obtain rfl : x = y := by omega
    exact c0 (by simp [fanSharedChanges])
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hn : 256 * (M : ℝ) ≤ fanSharedChanges f x y := by exact_mod_cast (not_le.1 c0).le
  set n : ℝ := ((fanSharedChanges f x y : ℕ) : ℝ) with hn'
  set S := ∑ j ∈ Finset.Ico x y, rungsSide c lo (f j) j with hS
  have ps : ∀ a, ∀ i < K, 0 < rungsSide c lo a i := fun a i hi => hlo _ _ (H.side a hi)
  have S0 : 0 ≤ S := Finset.sum_nonneg fun j hj => (ps _ j (by have := Finset.mem_Ico.1 hj; omega)).le
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 10 ^ 1000 := ⟨_, rfl⟩
  have Y1 : 1 ≤ Y := by rw [hY]; exact one_le_pow₀ (by norm_num)
  have Mpow : (M : ℝ) ≤ 10 ^ M := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 10)).le
  -- every constant below is smaller than the last one
  have small : ∀ X : ℝ, 0 < X → X ≤ 10 ^ 180 * Y * (10 ^ M * 10 ^ M) → (1 : ℝ) / 10 ^ (1218 * (256 * M) + 3700) ≤ 1 / X := fun X hX h => by
    refine one_div_le_one_div_of_le hX (h.trans ?_)
    rw [hY, ← pow_add, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have P1 : (1 : ℝ) ≤ 10 ^ M := one_le_pow₀ (by norm_num)
  have PP : (M : ℝ) * M ≤ 10 ^ M * 10 ^ M := mul_le_mul Mpow Mpow (by positivity) (by positivity)
  have PP1 : (1 : ℝ) ≤ 10 ^ M * 10 ^ M := one_le_mul_of_one_le_of_one_le P1 P1
  have MM : (M : ℝ) ≤ M * M := le_mul_of_one_le_left (by linarith) hM'
  have big : ∀ q z : ℝ, 0 ≤ q → q ≤ 10 ^ 180 → z ≤ 10 ^ M * 10 ^ M → q * Y * z ≤ 10 ^ 180 * Y * (10 ^ M * 10 ^ M) := fun q z q0 q1 hz =>
    (mul_le_mul_of_nonneg_left hz (by positivity)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q1 (by positivity)) (by positivity))
  obtain ⟨l, l1, l2⟩ := fanShared_way (f := f) H hlo hxy' hy hr' b b'
  have key := fanEnds_closed H h1 h2 hlo b (hxy.trans hy)
  rw [← hY] at key
  by_cases near : ∀ Q, ModesTour G B (c b x) (c b' y) Q → walkWeight lo l ≤ 1 / Y / 20 * walkWeight lo Q
  · refine fanWays_mono hlo (sub_le_sub_left ?_ θ) (fanEnds_near h2 (by positivity) hlo key l1 near)
    rw [div_div]
    refine small _ (by positivity) ?_
    have := big 2 1 (by norm_num) (by norm_num) PP1
    linarith
  push Not at near
  obtain ⟨Q, hQ, hQl⟩ := near
  have Mn : 0 ≤ (M : ℝ) * D * n := by positivity
  have n1 : 1 ≤ n := by linarith
  have a1 : walkWeight lo Q ≤ 20 * Y * (S + 3 * (M * D * n)) := by
    have h1 : 1 / Y / 20 * walkWeight lo Q * (20 * Y) = walkWeight lo Q := by field_simp
    have h2 := mul_le_mul_of_nonneg_right hQl.le (by positivity : 0 ≤ 20 * Y)
    have h3 : (n + 2) * (M * D) ≤ 3 * (M * D * n) := by
      have := mul_le_mul_of_nonneg_left n1 (by positivity : 0 ≤ (M : ℝ) * D)
      linarith
    have h4 := mul_le_mul_of_nonneg_left (l2.trans (add_le_add_right h3 S)) (by positivity : 0 ≤ 20 * Y)
    linarith
  by_cases c1 : 56 * S ≤ D * n
  · -- the walk of least price
    have g := fanShared_follow (b := b) (b' := b') H h1 hlo hxy' hy hD hM' hl hr hr' hn c1
    have Dn : D * n ≤ M * D * n := by have := mul_le_mul_of_nonneg_right hM' (by positivity : 0 ≤ D * n); linarith
    have e2 : 144 * (M : ℝ) * (D * n / (144 * M)) = D * n := mul_div_cancel₀ _ (by positivity)
    refine fanWays_mono hlo (sub_le_sub_left (small _ (by positivity) ?_) θ) (fanWays_of_gain (C := 11520 * Y * (M * M)) h2 (by linarith) hlo ?_ hQ (γ := D * n / (144 * M)) ?_ g)
    · have := big 23040 (M * M) (by norm_num) (by norm_num) PP
      linarith
    · have := one_le_mul_of_one_le_of_one_le hM' hM'
      have := one_le_mul_of_one_le_of_one_le Y1 this
      linarith
    · have e3 : 11520 * Y * (M * M) * (D * n / (144 * M)) = 80 * Y * (M * (144 * M * (D * n / (144 * M)))) := by ring
      rw [e3, e2]
      have := mul_le_mul_of_nonneg_left (show S + 3 * (M * D * n) ≤ 4 * (M * D * n) by linarith) (by positivity : 0 ≤ 20 * Y)
      linarith
  · -- the short links
    set S' := ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j with hS'
    have b1 : S ≤ S' := by
      refine (Finset.sum_le_sum fun j hj => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Ico x y) (fun j hj => Finset.mem_range.2 (by have := Finset.mem_Ico.1 hj; omega)) fun j hj _ => le_min (ps _ j (Finset.mem_range.1 hj)).le (ps _ j (Finset.mem_range.1 hj)).le)
      have hj := Finset.mem_Ico.1 hj
      have := hs j hj.1 hj.2
      refine le_min ?_ ?_ <;> revert this <;> cases f j <;> simp
    have b2 : M * D * n ≤ 56 * (M * S') := by
      have := mul_le_mul_of_nonneg_left ((not_le.1 c1).le.trans (mul_le_mul_of_nonneg_left b1 (by norm_num))) (by positivity : 0 ≤ (M : ℝ))
      linarith
    have b3 : S' ≤ M * S' := le_mul_of_one_le_left (S0.trans b1) hM'
    refine fanWays_mono hlo (sub_le_sub_left (small _ (by positivity) ?_) θ) (fanWays_of_gain (C := 3380 * (3 * 10 ^ 175) * Y * M) h2 (by linarith) hlo ?_ hQ (γ := S' / (3 * 10 ^ 175)) ?_ (fanSides_gain H h1 h2 hlo (H.node b (hxy.trans hy)) (H.node b' hy)))
    · have := big (2 * (3380 * (3 * 10 ^ 175))) M (by norm_num) (by norm_num) (MM.trans PP)
      linarith
    · have := one_le_mul_of_one_le_of_one_le Y1 hM'
      calc (1 : ℝ) ≤ Y * M := this
        _ ≤ 3380 * (3 * 10 ^ 175) * (Y * M) := le_mul_of_one_le_left (by positivity) (by norm_num)
        _ = _ := by ring
    · have e3 : 3380 * (3 * 10 ^ 175) * Y * M * (S' / (3 * 10 ^ 175)) = 3380 * Y * (M * S') := by field_simp
      rw [e3]
      have := mul_le_mul_of_nonneg_left (show S + 3 * (M * D * n) ≤ 169 * (M * S') by linarith) (by positivity : 0 ≤ 20 * Y)
      linarith

/-- **The plan for ladders with any number of changes between the ends**, if the rungs and the longer side links between the columns of the ends have prices in `[D, M D]`. -/
theorem fanShared_plan [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {M : ℕ} (hM : 1 ≤ M) (hx : x ≤ K) (hy : y ≤ K) (hD : 0 < D) (h : FanSharedEven c lo f x y D M) (b b' : Bool) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (θ - 1 / 10 ^ (1218 * (256 * M) + 3700)) W := by
  rcases le_total x y with hxy | hxy
  · exact fanShared_right_plan H h1 h2 hlo hM hxy hy hD h b b'
  · have t : FanSharedEven (fun a j => c a (K - j)) lo (fun j => f (K - 1 - j)) (K - x) (K - y) D M := by
      obtain ⟨q1, q2, q3, q4⟩ := h
      rw [min_eq_right hxy, max_eq_left hxy] at q1 q2 q3 q4
      have e1 : min (K - x) (K - y) = K - x := min_eq_left (by omega)
      have e2 : max (K - x) (K - y) = K - y := max_eq_right (by omega)
      refine ⟨fun j j1 j2 => ?_, fun j j1 j2 => ?_, fun j j1 j2 => ?_, fun j j1 j2 => ?_⟩ <;> rw [e1] at j1 <;> rw [e2] at j2
      · rw [fanApart_turned_side c lo _ (by omega), fanApart_turned_side c lo _ (by omega)]; exact q1 _ (by omega) (by omega)
      · rw [fanApart_turned_side c lo _ (by omega)]; exact q2 _ (by omega) (by omega)
      · exact q3 (K - j) (by omega) (by omega)
      · exact q4 (K - j) (by omega) (by omega)
    simpa only [Nat.sub_sub_self hx, Nat.sub_sub_self hy] using fanShared_right_plan H.turn h1 h2 hlo hM (by omega) (Nat.sub_le _ _) hD t b b'

end Plan

section Ratio

variable {I : Instance} {K : ℕ}

/-- **Any number of changes between `s` and `t`, one constant.**  Between the columns `x` of `s` and `y` of `t` the longer side link of each gap and the rungs have lower ends in `[D, M D]`; the shorter side links are any links.
The ratio is at most `min(ϑ, 2) - 10^-(311808 M + 3700)`.  The constant depends on `M` only: not on the number of changes, nor on the number of columns, nor on `D`.  Nothing is asked of the ladder before and behind these columns. -/
theorem fanShared_ratio {c : Bool → ℕ → Fin I.known.n} (H : RungsLadder I.known.G Finset.univ K c) {x y : ℕ} (hx : x ≤ K) (hy : y ≤ K) (b b' : Bool) (hg : I.known.s = c b x) (he : I.known.t = c b' y) {D : ℝ} (hD : 0 < D) {M : ℕ} (hM : 1 ≤ M)
    (hl : ∀ j, min x y ≤ j → j < max x y → D ≤ max (rungsSide c I.known.lo false j) (rungsSide c I.known.lo true j) ∧ max (rungsSide c I.known.lo false j) (rungsSide c I.known.lo true j) ≤ M * D)
    (hr : ∀ j, min x y < j → j < max x y → D ≤ rungsRung c I.known.lo j) (hr' : ∀ j, min x y ≤ j → j ≤ max x y → rungsRung c I.known.lo j ≤ M * D)
    (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 10 ^ (1218 * (256 * M) + 3700))) I ≤ min I.known.vartheta 2 - 1 / 10 ^ (1218 * (256 * M) + 3700) := by
  have h3 : (1 : ℝ) / 10 ^ (1218 * (256 * M) + 3700) < 1 := by
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ (by norm_num) (by omega)
  refine fanManyGates_rule h2 h3 ?_
  rw [hg, he]
  have side : ∀ j, rungsSide c I.known.lo (decide (rungsSide c I.known.lo true j ≤ rungsSide c I.known.lo false j)) j ≤ rungsSide c I.known.lo (!decide (rungsSide c I.known.lo true j ≤ rungsSide c I.known.lo false j)) j ∧
      rungsSide c I.known.lo (!decide (rungsSide c I.known.lo true j ≤ rungsSide c I.known.lo false j)) j = max (rungsSide c I.known.lo false j) (rungsSide c I.known.lo true j) := fun j => by
    by_cases h : rungsSide c I.known.lo true j ≤ rungsSide c I.known.lo false j
    · simp only [h, decide_true, Bool.not_true, max_eq_left, and_self]
    · have h' := (not_le.1 h).le
      simp only [h, decide_false, Bool.not_false, max_eq_right h', h', and_self]
  exact fanShared_plan (f := fun j => decide (rungsSide c I.known.lo true j ≤ rungsSide c I.known.lo false j)) H h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) hM hx hy hD
    ⟨fun j _ _ => (side j).1, fun j j1 j2 => by rw [(side j).2]; exact hl j j1 j2, hr, hr'⟩ b b'

/-- **Equal heavy links**: between the columns of `s` and `t` all rungs and the longer side link of each gap have the same lower end `D`; the shorter links are any links, on any sides.  The ratio is at most `min(ϑ, 2) - 10⁻³¹⁵⁵⁰⁸`, for any number of changes. -/
theorem fanShared_ratio_equal {c : Bool → ℕ → Fin I.known.n} (H : RungsLadder I.known.G Finset.univ K c) {x y : ℕ} (hx : x ≤ K) (hy : y ≤ K) (b b' : Bool) (hg : I.known.s = c b x) (he : I.known.t = c b' y) {D : ℝ} (hD : 0 < D)
    (hl : ∀ j, min x y ≤ j → j < max x y → max (rungsSide c I.known.lo false j) (rungsSide c I.known.lo true j) = D) (hr : ∀ j, min x y ≤ j → j ≤ max x y → rungsRung c I.known.lo j = D)
    (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 10 ^ 315508)) I ≤ min I.known.vartheta 2 - 1 / 10 ^ 315508 := by
  have := fanShared_ratio H hx hy b b' hg he hD le_rfl (fun j j1 j2 => by rw [hl j j1 j2]; simp) (fun j j1 j2 => (hr j j1.le j2.le).ge) (fun j j1 j2 => by rw [hr j j1 j2]; simp) h1 h2
  rwa [show 1218 * (256 * 1) + 3700 = 315508 from rfl] at this

/-- **The instances**: `n` gaps, any rungs `r > 0` and side links `α`, `β > 0`; `s` and `t` are any two different nodes, and between their columns the rungs and the longer side links lie in `[D, M D]`. -/
theorem fanShared_example {n : ℕ} {r α β : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) {θ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) {D : ℝ} (hD : 0 < D) {M : ℕ} (hM : 1 ≤ M)
    (h3 : ∀ j, min x y ≤ j → j < max x y → D ≤ max (α j) (β j) ∧ max (α j) (β j) ≤ M * D) (h4 : ∀ j, min x y ≤ j → j ≤ max x y → D ≤ r j ∧ r j ≤ M * D) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = α j) ∧ I.s = c b x ∧ I.t = c b' y ∧
      ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 10 ^ (1218 * (256 * M) + 3700))) J ≤ min θ 2 - 1 / 10 ^ (1218 * (256 * M) + 3700) := by
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) hr hα hβ (by linarith : 1 ≤ θ) hx hy hne
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have hmax : max x y ≤ n := max_le hx hy
  have := fanShared_ratio (I := ⟨_, w, h'⟩) H hx hy b b' g1 g2 hD hM (fun j j1 j2 => by
    change D ≤ max (rungsSide c I'.lo false j) (rungsSide c I'.lo true j) ∧ max (rungsSide c I'.lo false j) (rungsSide c I'.lo true j) ≤ M * D
    rw [e2 j (by omega), e3 j (by omega)]; exact h3 j j1 j2) (fun j j1 j2 => by
    change D ≤ rungsRung c I'.lo j
    rw [e1 j (by omega)]; exact (h4 j j1.le j2.le).1) (fun j j1 j2 => by
    change rungsRung c I'.lo j ≤ M * D
    rw [e1 j (by omega)]; exact (h4 j j1 j2).2) (h1.trans hv.ge) (hv.le.trans h2)
  rwa [hv] at this

end Ratio


/-! ## Light rungs: two nearly best walks without a common heavy link -/

section Apart

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {c : Bool → ℕ → V}

/-- **Two walks from column `0` to column `2 n`.**  The first one uses all rungs and, in turn, the side `false` in the even gaps and `true` in the odd ones.  The second one leaves out the odd rungs and uses the side `true` in the even gaps. -/
theorem fanShared_two {n : ℕ} (H : RungsLadder G B (2 * n) c) : ∃ P Z, ModesTour G B (c true 0) (c true (2 * n)) P ∧ ModesTour G B (c true 0) (c true (2 * n)) Z ∧
    (∀ w, walkWeight w P = ∑ i ∈ Finset.range n, (rungsRung c w (2 * i) + rungsSide c w false (2 * i) + rungsRung c w (2 * i + 1) + rungsSide c w true (2 * i + 1)) + 2 * rungsRung c w (2 * n)) ∧
    ∀ w, walkWeight w Z = ∑ i ∈ Finset.range n, (2 * rungsRung c w (2 * i) + 2 * rungsSide c w false (2 * i) + rungsSide c w true (2 * i) + rungsSide c w true (2 * i + 1)) + 2 * rungsRung c w (2 * n) := by
  have key : ∀ m ≤ n, ∃ P Z, LooksWay G B (c true 0) (c true (2 * m)) P ∧ LooksWay G B (c true 0) (c true (2 * m)) Z ∧ (∀ a, ∀ i < 2 * m, c a i ∈ P ∧ c a i ∈ Z) ∧
      (∀ w, walkWeight w P = ∑ i ∈ Finset.range m, (rungsRung c w (2 * i) + rungsSide c w false (2 * i) + rungsRung c w (2 * i + 1) + rungsSide c w true (2 * i + 1))) ∧
      ∀ w, walkWeight w Z = ∑ i ∈ Finset.range m, (2 * rungsRung c w (2 * i) + 2 * rungsSide c w false (2 * i) + rungsSide c w true (2 * i) + rungsSide c w true (2 * i + 1)) := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨_, _, opposite_stay H true 0 (by omega), opposite_stay H true 0 (by omega), fun a i hi => by omega, fun w => by simp [walkWeight], fun w => by simp [walkWeight]⟩
    | succ m ih =>
      intro hm
      obtain ⟨P, Z, p1, z1, m1, p2, z2⟩ := ih (by omega)
      have r1 : BranchLink G B (c true (2 * m)) (c false (2 * m)) := H.rung true (by omega)
      have r2 : BranchLink G B (c false (2 * m + 1)) (c true (2 * m + 1)) := H.rung false (by omega)
      have s1 := H.side false (show 2 * m < 2 * n by omega)
      have s2 := H.side true (show 2 * m < 2 * n by omega)
      have s3 := H.side true (show 2 * m + 1 < 2 * n by omega)
      have mm : ∀ {p q u v : V}, BranchLink G B p q → BranchLink G B q u → BranchLink G B u v → LooksWay G B p v [p, q, u, v] := fun h1 h2 h3 =>
        ⟨rfl, rfl, by simp [h1, h2, h3], fun z hz => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl; exacts [h1.2.1, h1.2.2, h2.2.2, h3.2.2]⟩
      obtain ⟨P', p3, p4, p5⟩ := longRungs_glue (longRungs_glue p1 (mm r1 s1 r2)).choose_spec.1 (rungs_pair s3)
      have p6 := (longRungs_glue p1 (mm r1 s1 r2)).choose_spec.2
      obtain ⟨Z', z3, z4, z5⟩ := longRungs_glue (longRungs_glue z1 (mm r1 s1 (looks_symm s1))).choose_spec.1 (mm (looks_symm r1) s2 s3)
      have z6 := (longRungs_glue z1 (mm r1 s1 (looks_symm s1))).choose_spec.2
      have col : ∀ {a i}, i < 2 * (m + 1) → i < 2 * m ∨ c a i = c true (2 * m) ∨ c a i = c false (2 * m) ∨ c a i = c false (2 * m + 1) ∨ c a i = c true (2 * m + 1) := fun {a i} hi => by
        by_cases h : i < 2 * m
        · exact Or.inl h
        · obtain rfl | rfl : i = 2 * m ∨ i = 2 * m + 1 := by omega
          · cases a <;> simp
          · cases a <;> simp
      refine ⟨P', Z', p3, z3, fun a i hi => ⟨?_, ?_⟩, fun w => ?_, fun w => ?_⟩
      · rw [p5, p6.2]
        rcases col (a := a) hi with h | h | h | h | h
        · exact Or.inl (Or.inl (m1 a i h).1)
        all_goals exact Or.inl (Or.inr (by rw [h]; simp))
      · rw [z5, z6.2]
        rcases col (a := a) hi with h | h | h | h | h
        · exact Or.inl (Or.inl (m1 a i h).2)
        · exact Or.inl (Or.inr (by rw [h]; simp))
        · exact Or.inl (Or.inr (by rw [h]; simp))
        · exact Or.inl (Or.inr (by rw [h]; simp))
        · exact Or.inr (by rw [h]; simp)
      · rw [p4, p6.1, p2, Finset.sum_range_succ]
        simp only [walkWeight, rungsRung, rungsSide]
        rw [Sym2.eq_swap (a := c true (2 * m)) (b := c false (2 * m))]
        ring
      · rw [z4, z6.1, z2, Finset.sum_range_succ]
        simp only [walkWeight, rungsRung, rungsSide]
        rw [Sym2.eq_swap (a := c true (2 * m)) (b := c false (2 * m)), Sym2.eq_swap (a := c false (2 * m + 1)) (b := c false (2 * m))]
        ring
  obtain ⟨P, Z, p1, z1, m1, p2, z2⟩ := key n le_rfl
  have r1 : BranchLink G B (c true (2 * n)) (c false (2 * n)) := H.rung true le_rfl
  obtain ⟨N, n1, n2, n3⟩ := longRungs_glue (rungs_pair r1) (rungs_pair (looks_symm r1))
  obtain ⟨P', p3, p4, p5⟩ := longRungs_glue p1 n1
  obtain ⟨Z', z3, z4, z5⟩ := longRungs_glue z1 n1
  have e1 : ∀ w, walkWeight w N = 2 * rungsRung c w (2 * n) := fun w => by
    rw [n2, rungs_pair_weight, rungs_pair_weight, Sym2.eq_swap (a := c true (2 * n))]; unfold rungsRung; ring
  have col : ∀ v ∈ B, (v ∈ P ∧ v ∈ Z) ∨ v ∈ N := fun v hv => by
    obtain ⟨a, i, hi, rfl⟩ := (H.mem v).1 hv
    rcases hi.lt_or_eq with h | rfl
    · exact Or.inl (m1 a i h)
    · right; rw [n3]; cases a <;> simp
  exact ⟨P', Z', p3.tour fun v hv => (p5 v).2 ((col v hv).imp_left And.left), z3.tour fun v hv => (z5 v).2 ((col v hv).imp_left And.right), fun w => by rw [p4, p2, e1], fun w => by rw [z4, z2, e1]⟩

/-- **The lemma proposed in #7721 needs a condition on the rungs.**  For each `n` there is a ladder with `2 n` gaps in which all links have the lower end `1` or `ε`, and the short side changes in every column, with two walks from `s` to `t` of price at most `n + (5 n + 2) ε`, while every way from `s` to `t` costs at least `n`.
No link of price `1` is used by both walks; and there is no fan: in two neighbouring gaps each side has a link of price `1`. -/
theorem fanShared_apart {n : ℕ} (hn : 1 ≤ n) {ε θ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hθ : 1 ≤ θ) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ (2 * n) c ∧ I.vartheta = θ ∧ (∀ i ≤ 2 * n, rungsRung c I.lo i = if i % 2 = 0 then ε else 1) ∧ (∀ j < 2 * n, rungsSide c I.lo true j = if j % 2 = 0 then 1 else ε) ∧
      (∀ j < 2 * n, rungsSide c I.lo false j = if j % 2 = 0 then ε else 1) ∧ I.s = c true 0 ∧ I.t = c true (2 * n) ∧ (∀ l, LooksWay I.G Finset.univ I.s I.t l → (n : ℝ) ≤ walkWeight I.lo l) ∧
      ∃ P Z, ModesTour I.G Finset.univ I.s I.t P ∧ ModesTour I.G Finset.univ I.s I.t Z ∧ walkWeight I.lo P ≤ n + (5 * n + 2) * ε ∧ walkWeight I.lo Z ≤ n + (5 * n + 2) * ε ∧ ∀ E, modesUse E P ≠ 0 → modesUse E Z ≠ 0 → I.lo E = ε := by
  have p0 : ∀ i : ℕ, (0 : ℝ) < if i % 2 = 0 then ε else 1 := fun i => by split_ifs <;> linarith
  have p1 : ∀ i : ℕ, (0 : ℝ) < if i % 2 = 0 then 1 else ε := fun i => by split_ifs <;> linarith
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := 2 * n) p0 p0 p1 hθ (a := true) (b := true) (Nat.zero_le (2 * n)) le_rfl (by simp; omega)
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun l hl => ?_, ?_⟩
  · -- the potential
    obtain ⟨F, hF⟩ := fanShared_extend H fun a j => (((j + if a = true then 1 else 0) / 2 : ℕ) : ℝ)
    have h0 : ∀ u v, BranchLink I.G Finset.univ u v → F v - F u ≤ I.lo s(u, v) := fun u v h => by
      have nat : ∀ p q : ℕ, ∀ z : ℝ, 0 ≤ z → (p < q → q ≤ p + 1 ∧ 1 ≤ z) → (q : ℝ) - p ≤ z := fun p q z hz h => by
        by_cases hpq : p < q
        · obtain ⟨h1, h2⟩ := h hpq
          have : (q : ℝ) ≤ p + 1 := by exact_mod_cast h1
          linarith
        · have : (q : ℝ) ≤ p := by exact_mod_cast not_lt.1 hpq
          linarith
      rcases (H.link _ _).1 h with ⟨a, j, hj, rfl, rfl⟩ | ⟨a, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [rungs_rung I.lo, hF _ _ hj, hF _ _ hj, e1 j hj]
        refine nat _ _ _ (p0 j).le fun h => ?_
        cases a <;> simp at h ⊢ <;> split_ifs <;> first | omega | exact ⟨by omega, le_rfl⟩
      · change _ ≤ rungsSide c I.lo a j
        rw [hF _ _ hj.le, hF _ _ hj]
        cases a
        · rw [e3 j hj]
          refine nat _ _ _ (p0 j).le fun h => ?_
          simp at h ⊢; split_ifs <;> first | omega | exact ⟨by omega, le_rfl⟩
        · rw [e2 j hj]
          refine nat _ _ _ (p1 j).le fun h => ?_
          simp at h ⊢; split_ifs <;> first | omega | exact ⟨by omega, le_rfl⟩
      · rw [fanShared_swap]
        change _ ≤ rungsSide c I.lo a j
        rw [hF _ _ hj.le, hF _ _ hj]
        refine nat _ _ _ (I.lo_pos _ (H.side a hj).1).le fun h => ?_
        exfalso; cases a <;> simp at h <;> omega
    have := rungs_potential (f := F) (w := I.lo) (fun u v h => abs_le.2 ⟨by linarith [h0 u v h], by have := h0 v u (looks_symm h); rw [Sym2.eq_swap] at this; exact this⟩) l _ _ hl
    rw [g1, g2, hF _ _ (Nat.zero_le _), hF _ _ le_rfl] at this
    have e4 : (2 * n + if (true = true) then 1 else 0) / 2 = n := by simp; omega
    have e5 : (0 + if (true = true) then 1 else 0) / 2 = 0 := by simp
    rw [e4, e5, Nat.cast_zero, sub_zero] at this
    exact this
  · obtain ⟨P, Z, t1, t2, w1, w2⟩ := fanShared_two H
    rw [g1, g2]
    have m0 : ∀ i, (2 * i) % 2 = 0 := fun i => by omega
    have m1 : ∀ i, ¬ (2 * i + 1) % 2 = 0 := fun i => by omega
    refine ⟨P, Z, t1, t2, ?_, ?_, fun E hP hZ => ?_⟩
    · rw [w1, Finset.sum_congr rfl (g := fun _ => 1 + 3 * ε) fun i hi => by
        have := Finset.mem_range.1 hi
        rw [e1 _ (by omega), e1 _ (by omega), e2 _ (by omega), e3 _ (by omega)]; simp only [m0 i, m1 i, ite_true, ite_false]; ring, e1 _ le_rfl, ite_eq_left (m0 n), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have : 0 ≤ (n : ℝ) * ε := by positivity
      linarith
    · rw [w2, Finset.sum_congr rfl (g := fun _ => 1 + 5 * ε) fun i hi => by
        have := Finset.mem_range.1 hi
        rw [e1 _ (by omega), e2 _ (by omega), e2 _ (by omega), e3 _ (by omega)]; simp only [m0 i, m1 i, ite_true, ite_false]; ring, e1 _ le_rfl, ite_eq_left (m0 n), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linarith
    · -- a common link is not dear
      by_contra hE
      have use : ∀ T, (modesUse E T : ℝ) = walkWeight (fun E' => if E' = E then (1 : ℝ) else 0) T := fun T => by
        have := looks_use_weight {E} (fun _ => (1 : ℝ)) T
        simpa using this.symm
      set w : Sym2 (Fin I.n) → ℝ := fun E' => if E' = E then (1 : ℝ) else 0 with hw
      have wz : ∀ {E'}, I.lo E' = ε → w E' = 0 := fun {E'} h => by
        have h1 : E' ≠ E := fun h' => hE (by rw [← h']; exact h)
        exact ite_eq_right h1
      have r0 : ∀ i ≤ n, rungsRung c w (2 * i) = 0 := fun i hi => wz ((e1 _ (by omega)).trans (ite_eq_left (m0 i)))
      have s0 : ∀ i < n, rungsSide c w false (2 * i) = 0 := fun i hi => wz ((e3 _ (by omega)).trans (ite_eq_left (m0 i)))
      have s1 : ∀ i < n, rungsSide c w true (2 * i + 1) = 0 := fun i hi => wz ((e2 _ (by omega)).trans (ite_eq_right (m1 i)))
      have u1 : ∃ i < n, s(c false (2 * i + 1), c true (2 * i + 1)) = E := by
        by_contra h
        push Not at h
        refine hP ?_
        have := use P
        rw [w1, r0 n le_rfl, Finset.sum_eq_zero fun i hi => by
          have hi := Finset.mem_range.1 hi
          rw [r0 i hi.le, s0 i hi, s1 i hi, show rungsRung c w (2 * i + 1) = 0 from ite_eq_right (h i hi)]; ring] at this
        have h5 : (modesUse E P : ℝ) = 0 := by linarith
        exact_mod_cast h5
      have u2 : ∃ i < n, s(c true (2 * i), c true (2 * i + 1)) = E := by
        by_contra h
        push Not at h
        refine hZ ?_
        have := use Z
        rw [w2, r0 n le_rfl, Finset.sum_eq_zero fun i hi => by
          have hi := Finset.mem_range.1 hi
          rw [r0 i hi.le, s0 i hi, s1 i hi, show rungsSide c w true (2 * i) = 0 from ite_eq_right (h i hi)]; ring] at this
        have h5 : (modesUse E Z : ℝ) = 0 := by linarith
        exact_mod_cast h5
      obtain ⟨i, hi, h1⟩ := u1
      obtain ⟨j, hj, h2⟩ := u2
      have := opposite_edge_inj H (x₁ := (none, 2 * i + 1)) (x₂ := (some true, 2 * j)) (Finset.mem_coe.2 (opposite_links.2 ⟨by omega, Or.inl rfl⟩)) (Finset.mem_coe.2 (opposite_links.2 ⟨by omega, Or.inr (by omega)⟩)) (h1.trans h2.symm)
      simp at this

end Apart

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanShared
