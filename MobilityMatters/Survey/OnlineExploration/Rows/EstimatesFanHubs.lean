module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanSides
@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders whose short side changes from gap to gap, an absolute constant if the rungs at the changes are light

Hub task #7681 (continues `EstimatesFanSides`, #7679), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  The task asks for an absolute constant for **all** ladders with long links on both sides, or a family that forces `min(ϑ, 2)`.  **Neither is reached.**  Proved is case (a) of the task: any number of changes of the short
side, the rungs at the columns of change light together, `s` and `t` anywhere.  Case (b), one change at a heavy rung, is open.

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  `f j` names a side in each gap.  Column `j + 1` is a **column of change** if `f j ≠ f (j + 1)`; `S` is the sum of the lower ends of the rungs in these columns (`fanHubsRungs`).  `5/3 ≤ ϑ ≤ 2`.

1. **Light changes** (`fanHubs_ratio_short`): `f j` is a side with the shorter link in each gap, by any factor, and `S` is at most `10⁻²¹²` times every tour.  Then the ratio is at most `min(ϑ, 2) - 10⁻²⁰⁹`, for any number of changes and any two ends.  In `fanHubs_ratio_heavy` this is asked only in the heavy gaps; the other links on the
   sides `f j` are together at most as long as those, or light.  `fanHubs_example` gives instances for every choice of `f`.
2. **Changes at short rungs** (`fanHubs_ratio_mixed`): `S` is at most `10` times all short links together, up to a light part: the ratio is at most `min(ϑ, 2) - 10⁻³⁹⁰`.  A condition gap by gap (`fanHubs_ratio_next`): each rung at a change is at most as long as the two short links next to it together.

If `f` is constant, there is no column of change, `S = 0`, and item 1 is `fanSides_ratio_heavy` up to the constant.

## Proof

*The twisted ladder* (`fanHubsTwist`, `fanHubsGraph`, `fanHubs_ladder`).  From each column of change on, the names of the two sides are exchanged.  The new columns form a ladder on the same nodes, with other side links: a side link into a column of change ends at the **other** node of this column.  Its weight is that of the true link of the
gap.  In this ladder the sides `f j` are all on the side `false`, so `FanSides.plan` (#7679) applies.

*The plan is followed in the true ladder* (`fanHubs_go`, `fanHubs_down`, `fanHubs_look`).  A link into a column of change becomes the true link and the rung there.  The plan for the twisted ladder needs weights that are seen at the other node of a column of change, so the robot looks at this node at every visit.
Then the plan is online (`fanHubs_online`, `fanHubs_known`).

*The errors* are not added up over runs of gaps.  They are part of the weights of the twisted ladder (`fanHubsWeight`): each link has `3 ϑ` times the lower end of the rung for each end in a column of change.  This number is known in advance and is the same for both links of a gap.  So a link pays its error each time it is used.

*Back* (`fanHubs_up`, `fanHubs_extra_le`).  A best tour of the true ladder uses each link at most twice.  In the twisted ladder it is dearer by at most `120 ϑ S`.

*Item 2.*  If `S` is not light against some tour, the short links are a fixed part of this tour, and the gain of `fanSides_gain` is enough.

No program was run for this file.

## Status

"Ladder data" means: `RungsLadder`, lower ends `> 0` on the links.  "Tables" means: `κ ≥ 0` is the cost of the column of a node, `σ` maps each side link of the twisted ladder to the true link and leaves the other links; both exist by `fanHubs_tables`.

| source | Lean | status |
|---|---|---|
| (none) a walk of one graph followed in another one | `fanHubs_go_append`, `fanHubs_glue`, `fanHubs_go`, `fanHubs_go_mem` | PROVED (hypotheses: ways that fit together; for `fanHubs_go` each link has a way with the same ends and the price bound; for `fanHubs_go_mem` the ways visit the nodes `N`) |
| (none) the followed plan is online | `fanHubs_online` | PROVED (hypotheses: an online plan of tours; the ways visit the nodes `N x`; different new weights at `x` come from different old weights at a node of `N x`) |
| (none) ways backwards, ways from the first node on | `fanHubs_reverse`, `fanHubs_cons` | PROVED (hypotheses: a way; for the second two different ends) |
| (none) a walk pays a link of a node it visits | `fanHubs_leave` | PROVED (hypotheses: weights `≥ 0`, links of `x` at least `μ`, the walk visits `x` and another node) |
| (none) the twisted ladder is a ladder | `fanHubs_ladder` | PROVED (hypothesis: `RungsLadder`) |
| (none) costs and tables | `fanHubs_cost_nonneg`, `fanHubs_tables` | PROVED (hypotheses: ladder data; for the first also `i ≤ K`) |
| (none) names behind a gap | `fanHubs_same`, `fanHubs_other` | PROVED (hypothesis: no change, or a change, at the gap) |
| (none) links of the twisted ladder in the true one, and back | `fanHubs_down`, `fanHubs_up` | PROVED (hypotheses: `RungsLadder`, tables, a link; the price for `t ≥ 0` and weights at most `t` times the lower ends) |
| (none) the look at the other node | `fanHubs_look` | PROVED (hypotheses: `RungsLadder`, `κ` as in the tables, a node of the ladder; the price as above) |
| (none) what is seen is enough | `fanHubs_known` | PROVED (hypotheses: `σ` as in the tables, `x` is an end of the link) |
| (none) the errors along a tour | `fanHubs_extra_le` | PROVED (hypotheses: ladder data, `κ` as in the tables, a tour that uses each link at most twice) |
| (none) the plan | `fanHubs_plan`, `FanHubs.plan` | PROVED (hypotheses: ladder data, `D ≥ 1`, both ends in the ladder, `5/3 ≤ θ ≤ 2`, links on the chosen sides at most `D M` plus `10⁻¹⁴` times every tour, `S` at most `1 / (10²¹¹ D)` times every tour) |
| (none) the sum of the costs | `fanHubs_cost_sum` | PROVED (no hypothesis) |
| (none) the ratio on the class | `fanHubs_ratio` | PROVED (hypotheses: `FanHubs` with `D ≥ 1`, `5/3 ≤ ϑ ≤ 2`) |
| (none) case (a), heavy gaps `T` | `fanHubs_ratio_heavy` | PROVED (hypotheses: `RungsLadder` on all nodes, `T ⊆ range K`, link on the side `f j` at most the other one at each gap of `T`, the rest of these links at most those in `T` plus `10⁻¹⁴` times every tour, `S` at most `10⁻²¹²` times every tour, `5/3 ≤ ϑ ≤ 2`) |
| (none) case (a), all gaps | `fanHubs_ratio_short` | PROVED (hypotheses: `RungsLadder` on all nodes, link on the side `f j` at most the other one in each gap, `S` at most `10⁻²¹²` times every tour, `5/3 ≤ ϑ ≤ 2`) |
| (none) changes at light or short rungs | `fanHubs_ratio_mixed` | PROVED (hypotheses: `RungsLadder` on all nodes, link on the side `f j` at most the other one in each gap, `S` at most `10` times all short links together plus `10⁻²¹³` times every tour, `5/3 ≤ ϑ ≤ 2`) |
| (none) a condition gap by gap | `fanHubs_ratio_next` | PROVED (hypotheses: `RungsLadder` on all nodes, link on the side `f j` at most the other one in each gap, each rung at a change at most the two short links next to it together, `5/3 ≤ ϑ ≤ 2`) |
| (none) ladders with given weights | `fanHubs_instance` | PROVED (hypotheses: lower ends `> 0`, `θ ≥ 1`, two different nodes of the ladder for the ends) |
| (none) the instances of case (a) | `fanHubs_example` | PROVED (hypotheses: `n ≥ 1`, rungs and short links `> 0`, `ε j ≤ l j`, `S` at most `10⁻²¹²` times the first long link and times the first rung, `5/3 ≤ θ ≤ 2`, two different nodes of the ladder for the ends) |
| (none) case (b), one change at a heavy rung; all ladders | none | NOT STATED: open, see below |
| (none) a family of ladders that forces `min(ϑ, 2)` | none | NOT STATED: there is none in the classes above for `5/3 ≤ ϑ ≤ 2` |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* **The rungs at the changes are heavy**: for every choice of `f` with short links on the sides `f j`, `S` is neither light against every tour nor at most `10` times the short links.  This holds for one change (case (b)) and for many.  This is the only case left for ladders and `5/3 ≤ ϑ ≤ 2`.  A gain that is a fixed part of `S` would settle it.
* `ϑ > 2` and `ϑ < 5/3`.  Graphs that are not ladders.  Randomised algorithms.  Lower bounds.  The constants are not optimised.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanHubs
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLadders
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanTwoGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanManyGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanSides

/-! ## A walk in one graph, followed in another graph -/

section Walks

variable {V : Type} {G G' : SimpleGraph V} {B : Finset V} {A : V → V → List V}

/-- The walk after its first node `u`, with the list `A x y` in place of each step from `x` to `y`. -/
def fanHubsGo (A : V → V → List V) : V → List V → List V
  | _, [] => []
  | u, v :: l => A u v ++ fanHubsGo A v l

/-- A longer walk gives a longer list. -/
theorem fanHubs_go_append (A : V → V → List V) : ∀ (l m : List V) (u : V), ∃ v, fanHubsGo A u (l ++ m) = fanHubsGo A u l ++ fanHubsGo A v m
  | [], _, u => ⟨u, rfl⟩
  | x :: l, m, _ => by
    obtain ⟨v, hv⟩ := fanHubs_go_append A l m x
    exact ⟨v, by simp [fanHubsGo, hv]⟩

/-- Two ways one after the other, written from the first node on. -/
theorem fanHubs_glue {u v e : V} {Y l : List V} (hY : LooksWay G B u v (u :: Y)) (hl : LooksWay G B v e (v :: l)) :
    LooksWay G B u e (u :: (Y ++ l)) ∧ ∀ w, walkWeight w (u :: (Y ++ l)) = walkWeight w (u :: Y) + walkWeight w (v :: l) := by
  obtain ⟨A, T', h1, h2, h3⟩ := looks_glue hY.last hl.head
  have e : (u :: Y).dropLast ++ v :: l = u :: (Y ++ l) := by
    have := (List.cons.inj h2).2
    rw [h3, ← this, ← List.cons_append, h1]; simp
  exact ⟨e ▸ hY.glue hl, fun w => e ▸ looks_glue_weight w hY.last hl.head⟩

/-- **The followed walk** is a way with the same ends; it visits the nodes of the old one, and its price is bounded step by step. -/
theorem fanHubs_go {w w' : Sym2 V → ℝ} {e : V} (h : ∀ u v, BranchLink G' B u v → LooksWay G B u v (u :: A u v) ∧ v ∈ A u v ∧ walkWeight w (u :: A u v) ≤ w' s(u, v)) :
    ∀ (l : List V) (u : V), LooksWay G' B u e (u :: l) → LooksWay G B u e (u :: fanHubsGo A u l) ∧ walkWeight w (u :: fanHubsGo A u l) ≤ walkWeight w' (u :: l) ∧ ∀ x ∈ l, x ∈ fanHubsGo A u l
  | [], u, hl => by
    have h0 : u = e := by simpa using hl.last
    subst h0
    exact ⟨⟨rfl, rfl, List.isChain_singleton _, hl.sub⟩, by simp [fanHubsGo, walkWeight], by simp⟩
  | v :: l, u, hl => by
    have hc := List.isChain_cons_cons.1 hl.chain
    have hl' : LooksWay G' B v e (v :: l) := ⟨rfl, by simpa using hl.last, hc.2, fun x hx => hl.sub x (List.mem_cons_of_mem _ hx)⟩
    obtain ⟨i1, i2, i3⟩ := fanHubs_go h l v hl'
    obtain ⟨a1, a2, a3⟩ := h u v hc.1
    obtain ⟨g1, g2⟩ := fanHubs_glue a1 i1
    refine ⟨g1, ?_, fun x hx => ?_⟩
    · change walkWeight w (u :: (A u v ++ fanHubsGo A v l)) ≤ w' s(u, v) + walkWeight w' (v :: l)
      rw [g2]; linarith
    · rcases List.mem_cons.1 hx with h0 | hx
      · exact List.mem_append_left _ (h0 ▸ a2)
      · exact List.mem_append_right _ (i3 x hx)

/-- What the lists `A u v` hold for a node `v` of the walk. -/
theorem fanHubs_go_mem {N : V → V → Prop} (hA : ∀ u v, BranchLink G' B u v → ∀ y, N v y → y ∈ A u v) {x y : V} (hy : N x y) : ∀ (p : List V) (u : V), (u :: p).IsChain (BranchLink G' B) → x ∈ p → y ∈ fanHubsGo A u p
  | [], _, _, hx => by simp at hx
  | v :: p, u, hc, hx => by
    have hc := List.isChain_cons_cons.1 hc
    rcases List.mem_cons.1 hx with h0 | hx
    · exact List.mem_append_left _ (hA u v hc.1 y (h0 ▸ hy))
    · exact List.mem_append_right _ (fanHubs_go_mem hA hy p v hc.2 hx)

/-- **Following a plan online.**  `T` translates the weights.  If a translated weight at a link of `x` can be read off at the nodes `N x`, and the robot visits these nodes when the old walk is at `x`, the new plan is online. -/
theorem fanHubs_online {S : List V} {g e : V} {N : V → V → Prop} {T : (Sym2 V → ℝ) → Sym2 V → ℝ} {W' : (Sym2 V → ℝ) → List V} (hW : ModesOnline W') (ht : ∀ w, ModesTour G' B g e (W' w)) (hS : ∀ y, N g y → y ∈ S)
    (hA : ∀ u v, BranchLink G' B u v → ∀ y, N v y → y ∈ A u v) (hT : ∀ w w' x E, x ∈ E → T w E ≠ T w' E → ∃ E', w E' ≠ w' E' ∧ ∃ y, N x y ∧ y ∈ E') : ModesOnline fun w => S ++ fanHubsGo A g (W' (T w)).tail := by
  intro w w'
  have hd : ∀ w, ∃ l, W' w = g :: l := fun w => by
    have := (ht w).head
    cases h : W' w with
    | nil => simp [h] at this
    | cons a l => simp [h] at this; exact ⟨l, by rw [this]⟩
  rcases hW (T w) (T w') with h | ⟨p, E, ⟨q, hq⟩, ⟨q', hq'⟩, ⟨x, hx, hxE⟩, hne⟩
  · exact Or.inl (by dsimp only; rw [h])
  · obtain ⟨E', h1, y, h2, h3⟩ := hT w w' x E hxE hne
    cases p with
    | nil => simp at hx
    | cons a p =>
      have hc : ((a :: p) ++ q).IsChain (BranchLink G' B) := hq ▸ (ht (T w)).chain
      obtain ⟨l, hl⟩ := hd (T w)
      obtain ⟨l', hl'⟩ := hd (T w')
      have e1 : a = g := (List.cons.inj (hq.trans hl)).1
      have e2 : (W' (T w)).tail = p ++ q := by rw [← hq]; rfl
      have e3 : (W' (T w')).tail = p ++ q' := by rw [← hq']; rfl
      subst e1
      refine Or.inr ⟨S ++ fanHubsGo A a p, E', ?_, ?_, ⟨y, ?_, h3⟩, h1⟩
      · obtain ⟨v, hv⟩ := fanHubs_go_append A p q a
        exact ⟨fanHubsGo A v q, by dsimp only; rw [e2, hv, List.append_assoc]⟩
      · obtain ⟨v, hv⟩ := fanHubs_go_append A p q' a
        exact ⟨fanHubsGo A v q', by dsimp only; rw [e3, hv, List.append_assoc]⟩
      · rcases List.mem_cons.1 hx with h0 | hx
        · exact List.mem_append_left _ (hS y (h0 ▸ h2))
        · exact List.mem_append_right _ (fanHubs_go_mem hA h2 p a hc.left_of_append hx)

/-- A way walked backwards. -/
theorem fanHubs_reverse {u v : V} {l : List V} (h : LooksWay G B u v l) : LooksWay G B v u l.reverse := by
  refine ⟨by rw [List.head?_reverse]; exact h.last, by rw [List.getLast?_reverse]; exact h.head, ?_, fun x hx => h.sub x (List.mem_reverse.1 hx)⟩
  rw [List.isChain_reverse]
  exact h.chain.imp fun _ _ h => looks_symm h

/-- A way between two different nodes, written from the first node on. -/
theorem fanHubs_cons {u v : V} {l : List V} (h : LooksWay G B u v l) (hne : u ≠ v) : ∃ Y, l = u :: Y ∧ v ∈ Y := by
  have hm : v ∈ l := by
    obtain ⟨A, rfl⟩ := List.getLast?_eq_some_iff.1 h.last
    simp
  cases l with
  | nil => simp at hm
  | cons a Y =>
    have : a = u := by simpa using h.head
    subst this
    exact ⟨Y, rfl, (List.mem_cons.1 hm).resolve_left hne.symm⟩

/-- **A walk that visits a node `x` and another one** pays a link of `x`. -/
theorem fanHubs_leave {φ : Sym2 V → ℝ} (hφ : ∀ a b, BranchLink G B a b → 0 ≤ φ s(a, b)) {x : V} {μ : ℝ} (hμ : ∀ y, BranchLink G B x y → μ ≤ φ s(x, y)) :
    ∀ l : List V, l.IsChain (BranchLink G B) → x ∈ l → ∀ y ∈ l, y ≠ x → μ ≤ walkWeight φ l
  | [], _, hx, _, _, _ => by simp at hx
  | [a], _, hx, y, hy, hne => by
    simp only [List.mem_singleton] at hx hy
    exact absurd (hy.trans hx.symm) hne
  | a :: b :: l, hc, hx, _, _, _ => by
    have hc := List.isChain_cons_cons.1 hc
    have h0 : 0 ≤ walkWeight φ (b :: l) := walkWeight_nonneg hφ _ hc.2
    change μ ≤ φ s(a, b) + walkWeight φ (b :: l)
    by_cases ha : a = x
    · subst ha; linarith [hμ b hc.1]
    by_cases hb : b = x
    · subst hb
      have := hμ a (looks_symm hc.1)
      rw [Sym2.eq_swap] at this; linarith
    · have := fanHubs_leave hφ hμ (b :: l) hc.2 ((List.mem_cons.1 hx).resolve_left (Ne.symm ha)) b (by simp) hb
      linarith [hφ a b hc.1]

end Walks

/-! ## The twisted ladder -/

section Twist

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ}

/-- **The twisted columns**: in column `j` the node on the side `s j` gets the name `false`. -/
def fanHubsTwist (c : Bool → ℕ → V) (s : ℕ → Bool) (a : Bool) (j : ℕ) : V := c (a ^^ s j) j

/-- The graph of a ladder with the given columns. -/
def fanHubsGraph (K : ℕ) (c : Bool → ℕ → V) : SimpleGraph V := SimpleGraph.fromRel fun x y => ∃ a j, (j ≤ K ∧ x = c a j ∧ y = c (!a) j) ∨ (j < K ∧ x = c a j ∧ y = c a (j + 1))

/-- The lower end of the rung in a column of change, `0` in the other columns.  Column `j + 1` is a column of change if `s j ≠ s (j + 1)`. -/
def fanHubsCost (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (s : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | j + 1 => if s j ≠ s (j + 1) then rungsRung c lo (j + 1) else 0

/-- **The twisted columns form a ladder** on the same nodes. -/
theorem fanHubs_ladder (H : RungsLadder G B K c) (s : ℕ → Bool) : RungsLadder (fanHubsGraph K (fanHubsTwist c s)) B K (fanHubsTwist c s) := by
  have inj : ∀ a b i j, i ≤ K → j ≤ K → fanHubsTwist c s a i = fanHubsTwist c s b j → a = b ∧ i = j := fun a b i j hi hj h => by
    obtain ⟨h1, rfl⟩ := H.inj _ _ _ _ hi hj h
    exact ⟨by revert h1; cases a <;> cases b <;> cases s i <;> simp, rfl⟩
  have node : ∀ a j, j ≤ K → fanHubsTwist c s a j ∈ B := fun a j hj => H.node _ hj
  refine ⟨inj, fun x => ?_, fun x y => ?_⟩
  · rw [H.mem]
    constructor
    · rintro ⟨a, j, hj, rfl⟩
      exact ⟨a ^^ s j, j, hj, by simp [fanHubsTwist]⟩
    · rintro ⟨a, j, hj, rfl⟩
      exact ⟨_, j, hj, rfl⟩
  · constructor
    · rintro ⟨⟨-, h | h⟩, -, -⟩
      · obtain ⟨a, j, ⟨hj, rfl, rfl⟩ | ⟨hj, rfl, rfl⟩⟩ := h
        · exact Or.inl ⟨a, j, hj, rfl, rfl⟩
        · exact Or.inr ⟨a, j, hj, Or.inl ⟨rfl, rfl⟩⟩
      · obtain ⟨a, j, ⟨hj, rfl, rfl⟩ | ⟨hj, rfl, rfl⟩⟩ := h
        · exact Or.inl ⟨!a, j, hj, rfl, by rw [Bool.not_not]⟩
        · exact Or.inr ⟨a, j, hj, Or.inr ⟨rfl, rfl⟩⟩
    · rintro (⟨a, j, hj, rfl, rfl⟩ | ⟨a, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact ⟨⟨fun h => by simpa using (inj _ _ _ _ hj hj h).1, Or.inl ⟨a, j, Or.inl ⟨hj, rfl, rfl⟩⟩⟩, node _ _ hj, node _ _ hj⟩
      · exact ⟨⟨fun h => by simpa using (inj _ _ _ _ hj.le hj h).2, Or.inl ⟨a, j, Or.inr ⟨hj, rfl, rfl⟩⟩⟩, node _ _ hj.le, node _ _ hj⟩
      · exact ⟨⟨fun h => by simpa using (inj _ _ _ _ hj hj.le h).2, Or.inr ⟨a, j, Or.inr ⟨hj, rfl, rfl⟩⟩⟩, node _ _ hj, node _ _ hj.le⟩

/-- The costs are not negative. -/
theorem fanHubs_cost_nonneg (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (s : ℕ → Bool) : ∀ i ≤ K, 0 ≤ fanHubsCost c lo s i
  | 0, _ => le_rfl
  | j + 1, hj => by
    change 0 ≤ if s j ≠ s (j + 1) then rungsRung c lo (j + 1) else 0
    split_ifs
    · exact (hlo _ _ (H.rung false hj)).le
    · exact le_rfl

/-- **The tables of the translation**: `κ` is the cost of the column of a node, `σ` the true link behind a side link of the twisted ladder (all other links stay). -/
theorem fanHubs_tables (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (s : ℕ → Bool) : ∃ (κ : V → ℝ) (σ : Sym2 V → Sym2 V), (∀ x, 0 ≤ κ x) ∧ (∀ a, ∀ j ≤ K, κ (c a j) = fanHubsCost c lo s j) ∧
    (∀ a, ∀ j < K, σ s(fanHubsTwist c s a j, fanHubsTwist c s a (j + 1)) = s(c (a ^^ s j) j, c (a ^^ s j) (j + 1))) ∧ ∀ E, (∀ a, ∀ j < K, E ≠ s(fanHubsTwist c s a j, fanHubsTwist c s a (j + 1))) → σ E = E := by
  classical
  have H' := fanHubs_ladder H s
  refine ⟨fun x => if h : ∃ j, j ≤ K ∧ ∃ a, x = c a j then fanHubsCost c lo s h.choose else 0,
    fun E => if h : ∃ p : Bool × ℕ, p.2 < K ∧ E = s(fanHubsTwist c s p.1 p.2, fanHubsTwist c s p.1 (p.2 + 1)) then s(c (h.choose.1 ^^ s h.choose.2) h.choose.2, c (h.choose.1 ^^ s h.choose.2) (h.choose.2 + 1)) else E,
    fun x => ?_, fun a j hj => ?_, fun a j hj => ?_, fun E hE => ?_⟩
  · dsimp only
    split_ifs with h
    · exact fanHubs_cost_nonneg H hlo s _ h.choose_spec.1
    · exact le_rfl
  · have h : ∃ i, i ≤ K ∧ ∃ b, c a j = c b i := ⟨j, hj, a, rfl⟩
    dsimp only
    rw [dite_eq_left h]
    obtain ⟨h1, b, h2⟩ := h.choose_spec
    rw [← (H.inj _ _ _ _ hj h1 h2).2]
  · have h : ∃ p : Bool × ℕ, p.2 < K ∧ s(fanHubsTwist c s a j, fanHubsTwist c s a (j + 1)) = s(fanHubsTwist c s p.1 p.2, fanHubsTwist c s p.1 (p.2 + 1)) := ⟨(a, j), hj, rfl⟩
    dsimp only
    rw [dite_eq_left h]
    obtain ⟨h1, h2⟩ := h.choose_spec
    have : h.choose = (a, j) := by
      rcases Sym2.eq_iff.1 h2 with ⟨h3, -⟩ | ⟨h3, h4⟩
      · obtain ⟨e1, e2⟩ := H'.inj _ _ _ _ hj.le h1.le h3
        exact Prod.ext e1.symm e2.symm
      · have e1 := (H'.inj _ _ _ _ hj.le h1 h3).2
        have e2 := (H'.inj _ _ _ _ hj h1.le h4).2
        omega
    rw [this]
  · dsimp only
    exact dite_eq_right fun ⟨p, h1, h2⟩ => hE p.1 p.2 h1 h2

/-- The extra weight of a link: the costs of the columns of its two ends. -/
def fanHubsExtra (κ : V → ℝ) : Sym2 V → ℝ := Sym2.lift ⟨fun x y => κ x + κ y, fun _ _ => add_comm _ _⟩

/-- **The translated weights**: the weight of the true link, and `3 t` times the costs of the columns of both ends.  `t = 1` for the lower ends, `t = θ` for the true weights. -/
def fanHubsWeight (κ : V → ℝ) (σ : Sym2 V → Sym2 V) (t : ℝ) (w : Sym2 V → ℝ) (E : Sym2 V) : ℝ := w (σ E) + t * (3 * fanHubsExtra κ E)

/-- What the robot looks at when the walk of the twisted ladder is at `x`: `x` itself, and in a column of change also the other node of the column. -/
def FanHubsNear (K : ℕ) (c : Bool → ℕ → V) (s : ℕ → Bool) (x y : V) : Prop := y = x ∨ ∃ a j, j < K ∧ s j ≠ s (j + 1) ∧ x = c a (j + 1) ∧ y = c (!a) (j + 1)

variable {s : ℕ → Bool} {κ : V → ℝ} {σ : Sym2 V → Sym2 V}

/-- Names of the nodes behind a gap: without a change. -/
theorem fanHubs_same {a : Bool} {j : ℕ} (h : s j = s (j + 1)) : fanHubsTwist c s a (j + 1) = c (a ^^ s j) (j + 1) := by rw [fanHubsTwist, h]

/-- Names of the nodes behind a gap: with a change. -/
theorem fanHubs_other {a : Bool} {j : ℕ} (h : s j ≠ s (j + 1)) : fanHubsTwist c s a (j + 1) = c (!(a ^^ s j)) (j + 1) := by
  rw [fanHubsTwist]; congr 1; revert h; cases a <;> cases s j <;> cases s (j + 1) <;> simp

/-- **A link of the twisted ladder in the true ladder**: the true link of the gap, and the rung in the column of change. -/
theorem fanHubs_down (H : RungsLadder G B K c) (h0 : ∀ x, 0 ≤ κ x) (hκ : ∀ a, ∀ j ≤ K, κ (c a j) = fanHubsCost c lo s j)
    (σ1 : ∀ a, ∀ j < K, σ s(fanHubsTwist c s a j, fanHubsTwist c s a (j + 1)) = s(c (a ^^ s j) j, c (a ^^ s j) (j + 1))) (σ2 : ∀ E, (∀ a, ∀ j < K, E ≠ s(fanHubsTwist c s a j, fanHubsTwist c s a (j + 1))) → σ E = E) {u v : V}
    (huv : BranchLink (fanHubsGraph K (fanHubsTwist c s)) B u v) : (∃ a b, BranchLink G B a b ∧ σ s(u, v) = s(a, b)) ∧
      ∃ l, LooksWay G B u v l ∧ ∀ (t : ℝ) (w : Sym2 V → ℝ), 0 ≤ t → (∀ a b, BranchLink G B a b → w s(a, b) ≤ t * lo s(a, b)) → walkWeight w l ≤ w (σ s(u, v)) + t * (κ u + κ v) := by
  have H' := fanHubs_ladder H s
  have side : ∀ a, ∀ j < K, ∃ l, LooksWay G B (fanHubsTwist c s a j) (fanHubsTwist c s a (j + 1)) l ∧ ∀ (t : ℝ) (w : Sym2 V → ℝ), 0 ≤ t → (∀ a b, BranchLink G B a b → w s(a, b) ≤ t * lo s(a, b)) →
      walkWeight w l ≤ w (σ s(fanHubsTwist c s a j, fanHubsTwist c s a (j + 1))) + t * (κ (fanHubsTwist c s a j) + κ (fanHubsTwist c s a (j + 1))) := fun a j hj => by
    have hl := H.side (a ^^ s j) hj
    by_cases h : s j = s (j + 1)
    · refine ⟨[fanHubsTwist c s a j, fanHubsTwist c s a (j + 1)], rungs_pair (by rw [fanHubs_same h]; exact hl), fun t w ht _ => ?_⟩
      rw [σ1 a j hj, rungs_pair_weight, fanHubs_same h]
      exact le_add_of_nonneg_right (mul_nonneg ht (add_nonneg (h0 _) (h0 _)))
    · have hr := H.rung (a ^^ s j) (Nat.succ_le_of_lt hj)
      refine ⟨[c (a ^^ s j) j, c (a ^^ s j) (j + 1), c (!(a ^^ s j)) (j + 1)], ⟨rfl, by rw [fanHubs_other h]; rfl, by simp [hl, hr], ?_⟩, fun t w ht hw => ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        exacts [hl.2.1, hl.2.2, hr.2.2]
      · have k1 : κ (fanHubsTwist c s a (j + 1)) = rungsRung c lo (j + 1) := by rw [fanHubsTwist, hκ _ _ hj, fanHubsCost, ite_eq_left h]
        have k2 := hw _ _ hr
        rw [rungs_rung lo] at k2
        have k3 := mul_nonneg ht (h0 (fanHubsTwist c s a j))
        rw [σ1 a j hj, k1]
        simp only [walkWeight]
        linarith
  rcases (H'.link u v).1 huv with ⟨a, j, hj, rfl, rfl⟩ | ⟨a, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have e : fanHubsTwist c s (!a) j = c (!(a ^^ s j)) j := by rw [fanHubsTwist, Bool.not_xor]
    have hr : BranchLink G B (fanHubsTwist c s a j) (fanHubsTwist c s (!a) j) := by rw [e]; exact H.rung _ hj
    have hσ : σ s(fanHubsTwist c s a j, fanHubsTwist c s (!a) j) = s(fanHubsTwist c s a j, fanHubsTwist c s (!a) j) := σ2 _ fun b i hi h => by
      rcases Sym2.eq_iff.1 h with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · have e1 := (H'.inj _ _ _ _ hj hi.le h3).2
        have e2 := (H'.inj _ _ _ _ hj hi h4).2
        omega
      · have e1 := (H'.inj _ _ _ _ hj hi h3).2
        have e2 := (H'.inj _ _ _ _ hj hi.le h4).2
        omega
    refine ⟨⟨_, _, hr, hσ⟩, _, rungs_pair hr, fun t w ht _ => ?_⟩
    rw [hσ, rungs_pair_weight]
    exact le_add_of_nonneg_right (mul_nonneg ht (add_nonneg (h0 _) (h0 _)))
  · exact ⟨⟨_, _, H.side _ hj, σ1 a j hj⟩, side a j hj⟩
  · refine ⟨⟨_, _, H.side _ hj, by rw [Sym2.eq_swap]; exact σ1 a j hj⟩, ?_⟩
    obtain ⟨l, l1, l2⟩ := side a j hj
    refine ⟨_, fanHubs_reverse l1, fun t w ht hw => ?_⟩
    rw [looks_reverse, Sym2.eq_swap, add_comm (κ _)]
    exact l2 t w ht hw

/-- **The look** at the other node of a column of change. -/
theorem fanHubs_look (H : RungsLadder G B K c) (h0 : ∀ x, 0 ≤ κ x) (hκ : ∀ a, ∀ j ≤ K, κ (c a j) = fanHubsCost c lo s j) {x : V} (hx : x ∈ B) :
    ∃ l, LooksWay G B x x (x :: l) ∧ (∀ y, FanHubsNear K c s x y → y ∈ x :: l) ∧ ∀ (t : ℝ) (w : Sym2 V → ℝ), 0 ≤ t → (∀ a b, BranchLink G B a b → w s(a, b) ≤ t * lo s(a, b)) → walkWeight w (x :: l) ≤ 2 * (t * κ x) := by
  by_cases h : ∃ a j, j < K ∧ s j ≠ s (j + 1) ∧ x = c a (j + 1)
  · obtain ⟨a, j, hj, h, rfl⟩ := h
    have hr := H.rung a (Nat.succ_le_of_lt hj)
    refine ⟨[c (!a) (j + 1), c a (j + 1)], ⟨rfl, rfl, by simp [hr, looks_symm hr], ?_⟩, ?_, fun t w ht hw => ?_⟩
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      exacts [hx, hr.2.2, hx]
    · rintro y (rfl | ⟨b, i, hi, -, h1, rfl⟩)
      · simp
      · obtain ⟨rfl, h2⟩ := H.inj _ _ _ _ hj hi h1
        obtain rfl : j = i := Nat.succ_injective h2
        simp
    · have k2 := hw _ _ hr
      rw [rungs_rung lo] at k2
      rw [hκ _ _ hj, fanHubsCost, ite_eq_left h]
      simp only [walkWeight]
      rw [Sym2.eq_swap (a := c (!a) (j + 1))]
      linarith
  · refine ⟨[], ⟨rfl, rfl, List.isChain_singleton _, by simpa using hx⟩, ?_, fun t w ht _ => ?_⟩
    · rintro y (rfl | ⟨a, j, hj, h1, h2, -⟩)
      · simp
      · exact absurd ⟨a, j, hj, h1, h2⟩ h
    · simp only [walkWeight]
      exact mul_nonneg zero_le_two (mul_nonneg ht (h0 x))

/-- **A link of the true ladder in the twisted ladder.** -/
theorem fanHubs_up (H : RungsLadder G B K c) (h0 : ∀ x, 0 ≤ κ x) (hκ : ∀ a, ∀ j ≤ K, κ (c a j) = fanHubsCost c lo s j)
    (σ1 : ∀ a, ∀ j < K, σ s(fanHubsTwist c s a j, fanHubsTwist c s a (j + 1)) = s(c (a ^^ s j) j, c (a ^^ s j) (j + 1))) (σ2 : ∀ E, (∀ a, ∀ j < K, E ≠ s(fanHubsTwist c s a j, fanHubsTwist c s a (j + 1))) → σ E = E) {u v : V}
    (huv : BranchLink G B u v) : ∃ l, LooksWay (fanHubsGraph K (fanHubsTwist c s)) B u v l ∧ ∀ (t : ℝ) (w : Sym2 V → ℝ), 0 ≤ t → (∀ a b, BranchLink G B a b → w s(a, b) ≤ t * lo s(a, b)) →
      walkWeight (fanHubsWeight κ σ t w) l ≤ w s(u, v) + 10 * t * (κ u + κ v) := by
  have H' := fanHubs_ladder H s
  have tw : ∀ a j, fanHubsTwist c s (a ^^ s j) j = c a j := fun a j => by simp [fanHubsTwist]
  -- a rung stays
  have rung : ∀ a, ∀ j ≤ K, BranchLink (fanHubsGraph K (fanHubsTwist c s)) B (c a j) (c (!a) j) ∧ σ s(c a j, c (!a) j) = s(c a j, c (!a) j) := fun a j hj => by
    refine ⟨?_, σ2 _ fun b i hi h => ?_⟩
    · have := H'.rung (a ^^ s j) hj
      rwa [tw, ← Bool.not_xor, tw] at this
    · rcases Sym2.eq_iff.1 h with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · have e1 := (H.inj _ _ _ _ hj hi.le h3).2
        have e2 := (H.inj _ _ _ _ hj hi h4).2
        omega
      · have e1 := (H.inj _ _ _ _ hj hi h3).2
        have e2 := (H.inj _ _ _ _ hj hi.le h4).2
        omega
  have side : ∀ a, ∀ j < K, ∃ l, LooksWay (fanHubsGraph K (fanHubsTwist c s)) B (c a j) (c a (j + 1)) l ∧ ∀ (t : ℝ) (w : Sym2 V → ℝ), 0 ≤ t → (∀ a b, BranchLink G B a b → w s(a, b) ≤ t * lo s(a, b)) →
      walkWeight (fanHubsWeight κ σ t w) l ≤ w s(c a j, c a (j + 1)) + 10 * t * (κ (c a j) + κ (c a (j + 1))) := fun a j hj => by
    have hl := H'.side (a ^^ s j) hj
    have hσ := σ1 (a ^^ s j) j hj
    have e0 : ((a ^^ s j) ^^ s j) = a := by simp
    rw [tw] at hl hσ
    rw [e0] at hσ
    by_cases h : s j = s (j + 1)
    · rw [fanHubs_same h, e0] at hl hσ
      refine ⟨_, rungs_pair hl, fun t w ht _ => ?_⟩
      rw [rungs_pair_weight, fanHubsWeight, hσ]
      change _ + t * (3 * (κ (c a j) + κ (c a (j + 1)))) ≤ _
      have := mul_nonneg ht (add_nonneg (h0 (c a j)) (h0 (c a (j + 1))))
      linarith
    · rw [fanHubs_other h, e0] at hl hσ
      obtain ⟨hr, hρ⟩ := rung (!a) (j + 1) hj
      rw [Bool.not_not] at hr hρ
      refine ⟨[c a j, c (!a) (j + 1), c a (j + 1)], ⟨rfl, rfl, by simp [hl, hr], ?_⟩, fun t w ht hw => ?_⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        exacts [hl.2.1, hl.2.2, hr.2.2]
      · have k2 := hw _ _ (H.rung (!a) (Nat.succ_le_of_lt hj))
        rw [rungs_rung lo, Bool.not_not] at k2
        have k1 : ∀ b, κ (c b (j + 1)) = rungsRung c lo (j + 1) := fun b => by rw [hκ _ _ hj, fanHubsCost, ite_eq_left h]
        have k3 := mul_nonneg ht (h0 (c a j))
        simp only [walkWeight, fanHubsWeight, hσ, hρ]
        change _ + t * (3 * (κ (c a j) + κ (c (!a) (j + 1)))) + (_ + t * (3 * (κ (c (!a) (j + 1)) + κ (c a (j + 1)))) + 0) ≤ _
        rw [k1, k1]
        linarith
  rcases (H.link u v).1 huv with ⟨a, j, hj, rfl, rfl⟩ | ⟨a, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · obtain ⟨hr, hρ⟩ := rung a j hj
    refine ⟨_, rungs_pair hr, fun t w ht _ => ?_⟩
    rw [rungs_pair_weight, fanHubsWeight, hρ]
    change _ + t * (3 * (κ (c a j) + κ (c (!a) j))) ≤ _
    have := mul_nonneg ht (add_nonneg (h0 (c a j)) (h0 (c (!a) j)))
    linarith
  · exact side a j hj
  · obtain ⟨l, l1, l2⟩ := side a j hj
    refine ⟨_, fanHubs_reverse l1, fun t w ht hw => ?_⟩
    rw [looks_reverse, Sym2.eq_swap, add_comm (κ _)]
    exact l2 t w ht hw

/-- **What the robot must see**: a translated weight at a link of `x` is known after the look at `x`. -/
theorem fanHubs_known (σ1 : ∀ a, ∀ j < K, σ s(fanHubsTwist c s a j, fanHubsTwist c s a (j + 1)) = s(c (a ^^ s j) j, c (a ^^ s j) (j + 1)))
    (σ2 : ∀ E, (∀ a, ∀ j < K, E ≠ s(fanHubsTwist c s a j, fanHubsTwist c s a (j + 1))) → σ E = E) {x : V} {E : Sym2 V} (hx : x ∈ E) : ∃ y, FanHubsNear K c s x y ∧ y ∈ σ E := by
  by_cases h : ∃ a j, j < K ∧ E = s(fanHubsTwist c s a j, fanHubsTwist c s a (j + 1))
  · obtain ⟨a, j, hj, rfl⟩ := h
    rw [σ1 a j hj]
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    · exact ⟨_, Or.inl rfl, Sym2.mem_mk_left _ _⟩
    · refine ⟨c (a ^^ s j) (j + 1), ?_, Sym2.mem_mk_right _ _⟩
      by_cases h : s j = s (j + 1)
      · exact Or.inl (fanHubs_same h).symm
      · exact Or.inr ⟨_, j, hj, h, fanHubs_other h, by rw [Bool.not_not]⟩
  · rw [σ2 E fun a j hj he => h ⟨a, j, hj, he⟩]
    exact ⟨x, Or.inl rfl, hx⟩

end Twist

/-! ## The plan -/

section Plan

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {g e : V} {s : ℕ → Bool}

/-- **The extra weights along a tour that uses no link more than twice**: at most `12` times the costs of all columns. -/
theorem fanHubs_extra_le [DecidableEq V] (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {κ : V → ℝ} (hκ : ∀ a, ∀ j ≤ K, κ (c a j) = fanHubsCost c lo s j) {P : List V} (hP : ModesTour G B g e P)
    (h2 : ∀ x ∈ oppositeLinks K, longRungsUse c P x ≤ 2) : walkWeight (fanHubsExtra κ) P ≤ 12 * ∑ i ∈ Finset.range (K + 1), fanHubsCost c lo s i := by
  set k := fanHubsCost c lo s with hk
  have k0 : ∀ i ≤ K, 0 ≤ k i := fanHubs_cost_nonneg H hlo s
  have u2 : ∀ x ∈ oppositeLinks K, (longRungsUse c P x : ℝ) ≤ 2 := fun x hx => by exact_mod_cast h2 x hx
  rw [longRungs_weight H _ hP, Finset.sum_add_distrib]
  have a0 : ∑ i ∈ Finset.range (K + 1), (longRungsUse c P (none, i) : ℝ) * rungsRung c (fanHubsExtra κ) i ≤ ∑ i ∈ Finset.range (K + 1), 4 * k i := Finset.sum_le_sum fun i hi => by
    have hi := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have e1 : rungsRung c (fanHubsExtra κ) i = k i + k i := by
      change κ _ + κ _ = _
      rw [hκ _ _ hi, hκ _ _ hi]
    rw [e1]
    have := mul_le_mul_of_nonneg_right (u2 (none, i) (opposite_links.2 ⟨hi, Or.inl rfl⟩)) (add_nonneg (k0 i hi) (k0 i hi))
    linarith
  have a1 : ∀ a, ∑ j ∈ Finset.range K, (longRungsUse c P (some a, j) : ℝ) * rungsSide c (fanHubsExtra κ) a j ≤ ∑ j ∈ Finset.range K, (2 * k j + 2 * k (j + 1)) := fun a => Finset.sum_le_sum fun j hj => by
    have hj := Finset.mem_range.1 hj
    have e1 : rungsSide c (fanHubsExtra κ) a j = k j + k (j + 1) := by
      change κ _ + κ _ = _
      rw [hκ _ _ hj.le, hκ _ _ hj]
    rw [e1]
    have := mul_le_mul_of_nonneg_right (u2 (some a, j) (opposite_links.2 ⟨hj.le, Or.inr hj⟩)) (add_nonneg (k0 j hj.le) (k0 (j + 1) hj))
    linarith
  have b1 : ∑ j ∈ Finset.range K, k j ≤ ∑ i ∈ Finset.range (K + 1), k i := by
    rw [Finset.sum_range_succ]; linarith [k0 K le_rfl]
  have b2 : ∑ j ∈ Finset.range K, k (j + 1) ≤ ∑ i ∈ Finset.range (K + 1), k i := by
    rw [Finset.sum_range_succ']; linarith [k0 0 (Nat.zero_le K)]
  have a2 := a1 false
  have a3 := a1 true
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at a2 a3
  rw [← Finset.mul_sum] at a0
  linarith

/-- **The plan.**  Let `s j` name a side in each gap, such that these links are together at most `D M`, up to a part that is light against every tour, and such that the rungs in the columns where `s` changes are light together.  The robot follows a plan for the twisted ladder. -/
theorem fanHubs_plan [Fintype V] [DecidableEq V] (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {D : ℝ} (hD : 1 ≤ D)
    (hA : ∀ Q, ModesTour G B g e Q → 10 ^ 14 * ∑ j ∈ Finset.range K, rungsSide c lo (s j) j ≤ 10 ^ 14 * (D * ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j) + walkWeight lo Q)
    (hS : ∀ Q, ModesTour G B g e Q → 10 ^ 211 * D * ∑ i ∈ Finset.range (K + 1), fanHubsCost c lo s i ≤ walkWeight lo Q) (hg : g ∈ B) (he : e ∈ B) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - 1 / (10 ^ 208 * D)) W := by
  obtain ⟨κ, σ, h0, hκ, σ1, σ2⟩ := fanHubs_tables H hlo s
  have H' := fanHubs_ladder H s
  set c' := fanHubsTwist c s with hc'
  set G' := fanHubsGraph K c' with hG'
  set k := fanHubsCost c lo s with hk
  have k0 : ∀ i ≤ K, 0 ≤ k i := fanHubs_cost_nonneg H hlo s
  set S := ∑ i ∈ Finset.range (K + 1), k i with hSd
  have D0 : 0 < D := by linarith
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
  -- the class of the twisted ladder
  set lo' := fanHubsWeight κ σ 1 lo with hlo'
  have pos' : ∀ a b, BranchLink G' B a b → 0 < lo' s(a, b) := fun a b h => by
    obtain ⟨⟨x, y, h3, h4⟩, -⟩ := down a b h
    have := hlo x y h3
    have := ex0 a b
    rw [hlo', fanHubsWeight, h4]; linarith
  have hF : FanSides D G' B lo' g e := by
    refine ⟨K, c', false, H', fun Q hQ => ?_⟩
    obtain ⟨l, rfl⟩ := tour hQ
    obtain ⟨q1, q2, q3⟩ := fanHubs_go (w := lo) (w' := lo') (fun u v h => ⟨(hA' u v h).1, (hA' u v h).2.1, (hA' u v h).2.2.2 1 lo zero_le_one fun a b _ => (one_mul _).ge⟩) l g (looks_way hQ)
    have q4 := hA _ (q1.tour (full (fun v => (hQ.mem v).2) q3))
    have e1 : ∀ a, ∀ j < K, rungsSide c' lo' a j = rungsSide c lo (a ^^ s j) j + 3 * (k j + k (j + 1)) := fun a j hj => by
      change lo (σ s(c' a j, c' a (j + 1))) + 1 * (3 * (κ (c (a ^^ s j) j) + κ (c (a ^^ s (j + 1)) (j + 1)))) = _
      rw [σ1 a j hj, hκ _ _ hj.le, hκ _ _ hj, one_mul]; rfl
    have e2 : ∀ j ∈ Finset.range K, rungsSide c' lo' false j = rungsSide c lo (s j) j + 3 * (k j + k (j + 1)) := fun j hj => by
      rw [e1 false j (Finset.mem_range.1 hj), Bool.false_xor]
    have e3 : ∀ j ∈ Finset.range K, fanTwoGatesMin c' lo' j = fanTwoGatesMin c lo j + 3 * (k j + k (j + 1)) := fun j hj => by
      rw [fanTwoGatesMin, e1 false j (Finset.mem_range.1 hj), e1 true j (Finset.mem_range.1 hj), min_add_add_right, fanTwoGatesMin]
      cases s j
      · rfl
      · exact congrArg (· + _) (min_comm _ _)
    rw [Finset.sum_congr rfl e2, Finset.sum_congr rfl e3, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have x0 : 0 ≤ ∑ j ∈ Finset.range K, 3 * (k j + k (j + 1)) := Finset.sum_nonneg fun j hj => by
      have hj := Finset.mem_range.1 hj
      linarith [k0 j hj.le, k0 (j + 1) hj]
    have := mul_le_mul_of_nonneg_right hD x0
    linarith
  obtain ⟨W', hW'⟩ := hF.plan (η := 1 / (10 ^ 207 * D)) hD hg he h1 h2 pos' (by rw [one_div, inv_mul_cancel₀ (by positivity)])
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
    have S1 : 10 ^ 211 * D * S ≤ walkWeight w (g :: p) := (hS _ hP).trans ((walkWeight_le_mul (c := 1) (fun a b h => by rw [one_mul]; exact (hw a b h).1) _ hP.chain).trans_eq (one_mul _))
    set X := walkWeight w (g :: p) with hX
    set η := 1 / (10 ^ 208 * D) with hη
    have η0 : 0 < η := by positivity
    have η1 : η * (10 ^ 208 * D) = 1 := by rw [hη, one_div, inv_mul_cancel₀ (by positivity)]
    have η2 : 1 / (10 ^ 207 * D) = 10 * η := by rw [hη]; field_simp
    rw [η2] at c1
    have η3 : η ≤ 1 / 100 := by
      have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ 10 ^ 208 * D by linarith) η0.le
      linarith
    have d1 : 1000 * S ≤ η * X := by
      have := mul_le_mul_of_nonneg_left S1 η0.le
      have e : η * (10 ^ 211 * D * S) = 1000 * (η * (10 ^ 208 * D)) * S := by ring
      rw [e, η1] at this; linarith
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

end Plan

/-! ## The ratio -/

section Ratio

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {g e : V}

/-- The rungs in the columns of change, together: column `j + 1` counts if the sides `f j` and `f (j + 1)` of the gaps on its two sides differ. -/
def fanHubsRungs (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (K : ℕ) (f : ℕ → Bool) : ℝ := ∑ j ∈ Finset.range (K - 1), if f j ≠ f (j + 1) then rungsRung c lo (j + 1) else 0

/-- **The class**: a ladder with a side `f j` in each gap `j`.  The links on these sides are together at most `D` times the smaller links of all gaps, up to a part that is light (`10⁻¹⁴`) against every tour; the rungs in the columns where `f` changes are light together (`1 / (10²¹¹ D)`) against every tour. -/
def FanHubs (D : ℝ) (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (g e : V) : Prop :=
  ∃ (K : ℕ) (c : Bool → ℕ → V) (f : ℕ → Bool), RungsLadder G B K c ∧
    (∀ Q, ModesTour G B g e Q → 10 ^ 14 * ∑ j ∈ Finset.range K, rungsSide c lo (f j) j ≤ 10 ^ 14 * (D * ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j) + walkWeight lo Q) ∧
    ∀ Q, ModesTour G B g e Q → 10 ^ 211 * D * fanHubsRungs c lo K f ≤ walkWeight lo Q

/-- The names behind the last gap can be chosen without a change. -/
theorem fanHubs_cost_sum (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (K : ℕ) (f : ℕ → Bool) : ∑ i ∈ Finset.range (K + 1), fanHubsCost c lo (fun j => f (min j (K - 1))) i = fanHubsRungs c lo K f := by
  rw [Finset.sum_range_succ', fanHubsRungs]
  simp only [fanHubsCost, add_zero]
  cases K with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel]
    have e1 : min m m = min (m + 1) m := by omega
    rw [ite_eq_right (by rw [e1]; simp), add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    simp only [show min j m = j by omega, show min (j + 1) m = j + 1 by omega]

/-- **A plan with ratio `θ - 1 / (10²⁰⁸ D)`** on the class, for any two ends. -/
theorem FanHubs.plan [Fintype V] [DecidableEq V] {D : ℝ} (h : FanHubs D G B lo g e) (hD : 1 ≤ D) (hg : g ∈ B) (he : e ∈ B) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - 1 / (10 ^ 208 * D)) W := by
  obtain ⟨K, c, f, H, hA, hS⟩ := h
  refine fanHubs_plan (s := fun j => f (min j (K - 1))) H hlo hD (fun Q hQ => ?_) (fun Q hQ => by rw [fanHubs_cost_sum]; exact hS Q hQ) hg he h1 h2
  rw [Finset.sum_congr rfl fun j hj => by
    have := Finset.mem_range.1 hj
    rw [show min j (K - 1) = j by omega]]
  exact hA Q hQ

variable {I : Instance}

/-- **The ratio on the class.** -/
theorem fanHubs_ratio {D : ℝ} (h : FanHubs D I.known.G Finset.univ I.known.lo I.known.s I.known.t) (hD : 1 ≤ D) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / (10 ^ 208 * D))) I ≤ min I.known.vartheta 2 - 1 / (10 ^ 208 * D) :=
  fanManyGates_rule h2 ((div_lt_one (by positivity)).2 (by linarith)) (h.plan hD (Finset.mem_univ _) (Finset.mem_univ _) h1 h2 fun a b hab => I.known.lo_pos _ hab.1)

/-- **The short side changes from gap to gap, any number of times.**  `T` holds the heavy gaps, and in each of them the link on the side `f j` is the shorter one, by any factor.  In the other gaps `f j` may be any side; these links are together at most as long as those in `T`, or light against every tour.  The rungs in the
columns where `f` changes are light together.  `s` and `t` are any two nodes.  The constant is absolute. -/
theorem fanHubs_ratio_heavy {c : Bool → ℕ → Fin I.known.n} (H : RungsLadder I.known.G Finset.univ K c) (f : ℕ → Bool) {T : Finset ℕ} (hT : T ⊆ Finset.range K) (hs : ∀ j ∈ T, rungsSide c I.known.lo (f j) j ≤ rungsSide c I.known.lo (!(f j)) j)
    (hr : ∀ Q, ModesTour I.known.G Finset.univ I.known.s I.known.t Q → 10 ^ 14 * ∑ j ∈ Finset.range K \ T, rungsSide c I.known.lo (f j) j ≤ 10 ^ 14 * ∑ j ∈ T, rungsSide c I.known.lo (f j) j + walkWeight I.known.lo Q)
    (hc : ∀ Q, ModesTour I.known.G Finset.univ I.known.s I.known.t Q → 10 ^ 212 * fanHubsRungs c I.known.lo K f ≤ walkWeight I.known.lo Q)
    (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 10 ^ 209)) I ≤ min I.known.vartheta 2 - 1 / 10 ^ 209 := by
  have hlo : ∀ a b, BranchLink I.known.G Finset.univ a b → 0 < I.known.lo s(a, b) := fun a b hab => I.known.lo_pos _ hab.1
  have hF : FanHubs 10 I.known.G Finset.univ I.known.lo I.known.s I.known.t := ⟨K, c, f, H, fun Q hQ => by
    have a1 : ∑ j ∈ T, rungsSide c I.known.lo (f j) j ≤ ∑ j ∈ Finset.range K, fanTwoGatesMin c I.known.lo j :=
      (Finset.sum_le_sum fun j hj => by
        have := hs j hj
        revert this
        cases f j
        · exact fun this => le_min le_rfl this
        · exact fun this => le_min this le_rfl).trans (Finset.sum_le_sum_of_subset_of_nonneg hT fun j hj _ => le_min (hlo _ _ (H.side false (Finset.mem_range.1 hj))).le (hlo _ _ (H.side true (Finset.mem_range.1 hj))).le)
    have a2 : 0 ≤ ∑ j ∈ T, rungsSide c I.known.lo (f j) j := Finset.sum_nonneg fun j hj => (hlo _ _ (H.side (f j) (Finset.mem_range.1 (hT hj)))).le
    have a3 := hr Q hQ
    rw [← Finset.sum_sdiff hT]
    linarith, fun Q hQ => by
    rw [show (10 : ℝ) ^ 211 * 10 = 10 ^ 212 by norm_num]; exact hc Q hQ⟩
  have := fanHubs_ratio hF (by norm_num) h1 h2
  rwa [show (10 : ℝ) ^ 208 * 10 = 10 ^ 209 by norm_num] at this

/-- **Every ladder in which the rungs at the changes of the short side are light together**: `f j` is a side with the shorter link of gap `j`, by any factor.  Nothing else is asked: any side links, any other rungs, any number of gaps and of changes, any two ends. -/
theorem fanHubs_ratio_short {c : Bool → ℕ → Fin I.known.n} (H : RungsLadder I.known.G Finset.univ K c) (f : ℕ → Bool) (hs : ∀ j < K, rungsSide c I.known.lo (f j) j ≤ rungsSide c I.known.lo (!(f j)) j)
    (hc : ∀ Q, ModesTour I.known.G Finset.univ I.known.s I.known.t Q → 10 ^ 212 * fanHubsRungs c I.known.lo K f ≤ walkWeight I.known.lo Q)
    (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 10 ^ 209)) I ≤ min I.known.vartheta 2 - 1 / 10 ^ 209 := by
  have hlo : ∀ a b, BranchLink I.known.G Finset.univ a b → 0 < I.known.lo s(a, b) := fun a b hab => I.known.lo_pos _ hab.1
  refine fanHubs_ratio_heavy H f (T := Finset.range K) subset_rfl (fun j hj => hs j (Finset.mem_range.1 hj)) (fun Q hQ => ?_) hc h1 h2
  rw [Finset.sdiff_self, Finset.sum_empty, mul_zero]
  exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj => (hlo _ _ (H.side (f j) (Finset.mem_range.1 hj))).le)) (fanLadders_nonneg hlo hQ.chain)

/-- **Changes at rungs that are light, or not longer than the short links.**  `f j` is a side with the shorter link of gap `j`, by any factor.  The rungs at the changes are together at most `10` times all short links together, up to a part that is light against every tour.  Then either they are light, or the short
links are a fixed part of some tour, and `fanSides_gain` is enough. -/
theorem fanHubs_ratio_mixed {c : Bool → ℕ → Fin I.known.n} (H : RungsLadder I.known.G Finset.univ K c) (f : ℕ → Bool) (hs : ∀ j < K, rungsSide c I.known.lo (f j) j ≤ rungsSide c I.known.lo (!(f j)) j)
    (hc : ∀ Q, ModesTour I.known.G Finset.univ I.known.s I.known.t Q → 10 ^ 213 * fanHubsRungs c I.known.lo K f ≤ 10 ^ 214 * ∑ j ∈ Finset.range K, rungsSide c I.known.lo (f j) j + walkWeight I.known.lo Q)
    (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / (10 ^ 195 * 10 ^ 195))) I ≤ min I.known.vartheta 2 - 1 / (10 ^ 195 * 10 ^ 195) := by
  have hlo : ∀ a b, BranchLink I.known.G Finset.univ a b → 0 < I.known.lo s(a, b) := fun a b hab => I.known.lo_pos _ hab.1
  set θ := I.known.vartheta with hθ
  have hM : ∑ j ∈ Finset.range K, rungsSide c I.known.lo (f j) j = ∑ j ∈ Finset.range K, fanTwoGatesMin c I.known.lo j := Finset.sum_congr rfl fun j hj => by
    have := hs j (Finset.mem_range.1 hj)
    revert this
    cases f j
    · exact fun this => (min_eq_left this).symm
    · exact fun this => (min_eq_right this).symm
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (10 ^ 195 * 10 ^ 195) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have η1 : η ≤ 1 / (10 ^ 208 * 10) := by
    rw [hη]; exact one_div_le_one_div_of_le (by positivity) (by norm_num)
  have η2 : η * (10 ^ 214 * (3 * 10 ^ 175)) ≤ 1 := by
    rw [hη, one_div, inv_mul_le_iff₀ (by positivity)]; norm_num
  have η3 : η < 1 := η1.trans_lt (by norm_num)
  rw [← hη]
  refine fanManyGates_rule h2 η3 ?_
  by_cases hL : ∀ Q, ModesTour I.known.G Finset.univ I.known.s I.known.t Q → 10 ^ 212 * fanHubsRungs c I.known.lo K f ≤ walkWeight I.known.lo Q
  · have hF : FanHubs 10 I.known.G Finset.univ I.known.lo I.known.s I.known.t := ⟨K, c, f, H, fun Q hQ => by
      have a1 := fanLadders_nonneg hlo hQ.chain
      have a2 : 0 ≤ ∑ j ∈ Finset.range K, rungsSide c I.known.lo (f j) j := Finset.sum_nonneg fun j hj => (hlo _ _ (H.side (f j) (Finset.mem_range.1 hj))).le
      rw [← hM]; linarith, fun Q hQ => by
      rw [show (10 : ℝ) ^ 211 * 10 = 10 ^ 212 by norm_num]; exact hL Q hQ⟩
    obtain ⟨W, hW⟩ := hF.plan (by norm_num) (Finset.mem_univ _) (Finset.mem_univ _) h1 h2 hlo
    refine ⟨W, hW.online, hW.tour, fun w hw Z hZ => (hW.cost w hw Z hZ).trans (mul_le_mul_of_nonneg_right ?_ (fanLadders_nonneg (fun u v h => (hlo u v h).trans_le (hw u v h).1) hZ.chain))⟩
    exact sub_le_sub_left η1 θ
  · push Not at hL
    obtain ⟨Q, hQ, hL⟩ := hL
    have hc := hc Q hQ
    rw [hM] at hc
    obtain ⟨W, w1, w2, w3⟩ := fanSides_gain H h1 h2 hlo (Finset.mem_univ I.known.s) (Finset.mem_univ I.known.t)
    refine ⟨W, w1, w2, fun w hw Z hZ => ?_⟩
    obtain ⟨P, hP, hmin⟩ := chords_shortest ⟨Z, hZ⟩ fun a b h => (hlo a b h).trans_le (hw a b h).1
    have a1 := w3 w hw P hP
    have a2 := hmin Q hQ
    have a3 := walkWeight_le_mul (fun a b h => (hw a b h).2) Q hQ.chain
    have a4 := mul_le_mul_of_nonneg_right h2 (fanLadders_nonneg hlo hQ.chain)
    have a5 := mul_le_mul_of_nonneg_left (hmin Z hZ) (show 0 ≤ θ - η by linarith)
    set M := ∑ j ∈ Finset.range K, fanTwoGatesMin c I.known.lo j with hMd
    have b0 : 0 ≤ M := by
      rw [← hM]; exact Finset.sum_nonneg fun j hj => (hlo _ _ (H.side (f j) (Finset.mem_range.1 hj))).le
    have b1 : walkWeight w P ≤ 10 ^ 214 * M := by linarith
    have a6 : η * walkWeight w P ≤ M / (3 * 10 ^ 175) := by
      rw [le_div_iff₀ (by positivity)]
      have b2 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ η * (3 * 10 ^ 175) by positivity)
      have b3 := mul_le_mul_of_nonneg_right η2 b0
      linarith
    linarith

/-- **A condition gap by gap**: each rung at a change is at most as long as the two short links next to it together.  Nothing is asked of the tours, of the other rungs, of the long links, of the number of changes or of the ends. -/
theorem fanHubs_ratio_next {c : Bool → ℕ → Fin I.known.n} (H : RungsLadder I.known.G Finset.univ K c) (f : ℕ → Bool) (hs : ∀ j < K, rungsSide c I.known.lo (f j) j ≤ rungsSide c I.known.lo (!(f j)) j)
    (hr : ∀ j, j + 1 < K → f j ≠ f (j + 1) → rungsRung c I.known.lo (j + 1) ≤ rungsSide c I.known.lo (f j) j + rungsSide c I.known.lo (f (j + 1)) (j + 1))
    (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / (10 ^ 195 * 10 ^ 195))) I ≤ min I.known.vartheta 2 - 1 / (10 ^ 195 * 10 ^ 195) := by
  have hlo : ∀ a b, BranchLink I.known.G Finset.univ a b → 0 < I.known.lo s(a, b) := fun a b hab => I.known.lo_pos _ hab.1
  refine fanHubs_ratio_mixed H f hs (fun Q hQ => ?_) h1 h2
  have m0 : ∀ j < K, 0 ≤ rungsSide c I.known.lo (f j) j := fun j hj => (hlo _ _ (H.side (f j) hj)).le
  have q0 := fanLadders_nonneg hlo hQ.chain
  have s0 : 0 ≤ ∑ j ∈ Finset.range K, rungsSide c I.known.lo (f j) j := Finset.sum_nonneg fun j hj => m0 j (Finset.mem_range.1 hj)
  have a1 : fanHubsRungs c I.known.lo K f ≤ ∑ j ∈ Finset.range (K - 1), (rungsSide c I.known.lo (f j) j + rungsSide c I.known.lo (f (j + 1)) (j + 1)) := Finset.sum_le_sum fun j hj => by
    have hj := Finset.mem_range.1 hj
    split_ifs with h
    · exact hr j (by omega) h
    · exact add_nonneg (m0 j (by omega)) (m0 (j + 1) (by omega))
  have a2 : ∑ j ∈ Finset.range (K - 1), (rungsSide c I.known.lo (f j) j + rungsSide c I.known.lo (f (j + 1)) (j + 1)) ≤ 2 * ∑ j ∈ Finset.range K, rungsSide c I.known.lo (f j) j := by
    cases K with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, Finset.sum_add_distrib]
      have b1 := Finset.sum_range_succ (fun j => rungsSide c I.known.lo (f j) j) m
      have b2 := Finset.sum_range_succ' (fun j => rungsSide c I.known.lo (f j) j) m
      linarith [m0 m (by omega), m0 0 (by omega)]
  linarith

/-! ## Instances -/

/-- **A ladder with given positive lower ends** and given ends; upper ends `θ` times as large.  (`fanLightBlocks_instance` is the case `α j ≤ β j`.) -/
theorem fanHubs_instance {n : ℕ} {r α β : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) {θ : ℝ} (h1 : 1 ≤ θ) {a b : Bool} {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) (hne : (a, i) ≠ (b, k)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = α j) ∧ I.s = c a i ∧ I.t = c b k := by
  have H := rungsGraph_ladder n
  obtain ⟨φ, f1, f2, f3⟩ := fanLadders_list H r α β
  have pos : ∀ a b, BranchLink (rungsGraph n) Finset.univ a b → 0 < φ s(a, b) := fanLadders_pos H (fun i hi => by rw [f1 i hi]; exact hr i) fun a i hi => by
    cases a
    · rw [f2 i hi]; exact hα i
    · rw [f3 i hi]; exact hβ i
  have pos' : ∀ E ∈ (rungsGraph n).edgeSet, 0 < φ E := fun E hE => by
    induction E with
    | _ a b => exact pos a b ⟨hE, Finset.mem_univ _, Finset.mem_univ _⟩
  obtain ⟨I, hI⟩ : ∃ I : Known, I = { n := 2 * (n + 1)
                                      G := rungsGraph n
                                      connected := rungsGraph_connected n
                                      lo := φ
                                      hi := fun E => θ * φ E
                                      lo_pos := pos'
                                      lo_le_hi := fun E hE => le_mul_of_one_le_left (pos' E hE).le h1
                                      s := rungsNode n a i
                                      t := rungsNode n b k
                                      s_ne_t := fun h => hne (by obtain ⟨h1, h2⟩ := rungsNode_inj hi hk h; rw [h1, h2]) } := ⟨_, rfl⟩
  have hv : I.vartheta = θ := by
    subst hI
    have : Nonempty (rungsGraph n).edgeSet := ⟨⟨s(_, _), (H.rung false (Nat.zero_le _)).1⟩⟩
    have e1 : ∀ E : (rungsGraph n).edgeSet, θ * φ E / φ E = θ := fun E => mul_div_cancel_right₀ θ (pos' _ E.2).ne'
    simp only [Known.vartheta, e1, ciSup_const]
  subst hI
  exact ⟨_, rungsNode n, H, hv, f1, f3, f2, rfl, rfl⟩

/-- **The instances**: `n ≥ 1` gaps; **any** choice `f j` of the short side in each gap, so any number of changes; any short links `ε j > 0`, any long links `l j ≥ ε j` on the other side, any rungs `r > 0` such that those at the changes are together at most `10⁻²¹²` times the first long link and the first rung; any two
different nodes for `s` and `t`. -/
theorem fanHubs_example {n : ℕ} (hn : 1 ≤ n) (f : ℕ → Bool) {r ε l : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hε : ∀ j, 0 < ε j) (hl : ∀ j, ε j ≤ l j) (c1 : 10 ^ 212 * ∑ j ∈ Finset.range (n - 1), (if f j ≠ f (j + 1) then r (j + 1) else 0) ≤ l 0)
    (c2 : 10 ^ 212 * ∑ j ∈ Finset.range (n - 1), (if f j ≠ f (j + 1) then r (j + 1) else 0) ≤ r 0) {θ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) {a b : Bool} {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) (hne : (a, i) ≠ (b, k)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo (f j) j = ε j) ∧ (∀ j < n, rungsSide c I.lo (!(f j)) j = l j) ∧ I.s = c a i ∧ I.t = c b k ∧
      ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 10 ^ 209)) J ≤ min θ 2 - 1 / 10 ^ 209 := by
  have l0 : ∀ j, 0 < l j := fun j => (hε j).trans_le (hl j)
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) (r := r) (α := fun j => if f j then l j else ε j) (β := fun j => if f j then ε j else l j) hr (fun j => by split_ifs; exacts [l0 j, hε j])
    (fun j => by split_ifs; exacts [hε j, l0 j]) (by linarith : 1 ≤ θ) hi hk hne
  have f1 : ∀ j < n, rungsSide c I.lo (f j) j = ε j := fun j hj => by
    have a1 := e2 j hj
    have a2 := e3 j hj
    cases h : f j <;> simp only [h] at a1 a2 <;> simpa using ‹_›
  have f2 : ∀ j < n, rungsSide c I.lo (!(f j)) j = l j := fun j hj => by
    have a1 := e2 j hj
    have a2 := e3 j hj
    cases h : f j <;> simp only [h] at a1 a2 <;> simpa using ‹_›
  refine ⟨I, c, H, hv, e1, f1, f2, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have hlo : ∀ a b, BranchLink I'.G Finset.univ a b → 0 < I'.lo s(a, b) := fun a b hab => I'.lo_pos _ hab.1
  have hR : fanHubsRungs c I'.lo n f = ∑ j ∈ Finset.range (n - 1), if f j ≠ f (j + 1) then r (j + 1) else 0 := Finset.sum_congr rfl fun j hj => by
    have := Finset.mem_range.1 hj
    rw [e1 (j + 1) (by omega)]
  have := fanHubs_ratio_short (I := ⟨_, w, h'⟩) H f (fun j hj => by
    change rungsSide c I'.lo (f j) j ≤ rungsSide c I'.lo (!(f j)) j
    rw [f1 j hj, f2 j hj]; exact hl j) (fun Q hQ => by
    change 10 ^ 212 * fanHubsRungs c I'.lo n f ≤ walkWeight I'.lo Q
    rw [hR]
    refine fanHubs_leave (G := I'.G) (B := Finset.univ) (x := c (!(f 0)) 0) (fun a b h => (hlo a b h).le) (fun y hy => ?_) Q hQ.chain ((hQ.mem _).2 (Finset.mem_univ _)) (c (f 0) 0) ((hQ.mem _).2 (Finset.mem_univ _)) fun h => by
      have := (H.inj _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) h).1
      revert this; cases f 0 <;> simp
    rcases (H.link _ _).1 hy with ⟨b, j, hj, h3, rfl⟩ | ⟨b, j, hj, ⟨h3, rfl⟩ | ⟨h3, rfl⟩⟩
    · obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ (Nat.zero_le _) hj h3
      rw [rungs_rung I'.lo, e1 0 (Nat.zero_le _)]; exact c2
    · obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ (Nat.zero_le _) hj.le h3
      exact c1.trans (f2 0 hj).ge
    · have := (H.inj _ _ _ _ (Nat.zero_le _) hj h3).2
      omega) (h1.trans hv.ge) (hv.le.trans h2)
  rwa [hv] at this

end Ratio

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanHubs

