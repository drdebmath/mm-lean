module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesGrowth

@[expose] public section

/-!
# Online exploration, variant `estimates`: one constant below `2` at `ϑ = 2` on dense graphs of every size

Hub task #8158 (continues #8142, `EstimatesDoorCutsLeast`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 1827/500` (`EstimatesFanAboveForce`).  No statement of this file is in the paper.

## Answers to the items of the task

1. **Item (1), second half: a rule with one proved constant below `2` for a class of graphs that are not rows of cuts.**  On **dense graphs with weights of similar size** one rule has ratio at most `15/8`
   (`doorCutsForceTwo_dense`).  The class `DoorCutsForceTwoDense`: every node is linked to all but at most `d` other nodes, `n ≥ 40 d + 51`, and all intervals lie in some `[m, 5/2 m]`.
   So at `ϑ = 2` the lower ends may differ by the factor `5/4`.  The number of nodes and the number of links are not bounded.
   *The example named in the task*, all graphs with at most `N` nodes, uniformly in the weights, **was proved before**: `EstimatesNested.nestedRule_ratio` (#7537).
   `doorCutsForceTwo_few` only writes its constant out, `2 - (1/7)^(N-1)/4`; it is not counted as a result of this file.
   *A family whose ratios tend to `2`* is not given.
2. **Item (2): not attempted.**  No actual row is shown to lie in `DoorCutsLeastLeft`, and it is not shown that there is none.

## Results

* **The ratio on any graph with weights in `[m, Λ m]`** (`doorCutsForceTwo_ratio`): at most `(1 + Λ)/2 + (2 d + 5/2) Λ/(n - 1)`, if every node misses at most `d` others.
  For `Λ < 3` and `n` large against `d` this is below `2`; at `ϑ = 2` with equal lower ends it is `3/2 + (4 d + 5)/(n - 1)`.
* **What such games can force** (`doorCutsForceTwo_no_family`): at most `15/8`.  So a family that forces ratio `2` at `ϑ = 2` needs weights of different sizes, or nodes that miss a fixed share of the others.
* **These graphs are no rows of cuts** (`doorCutsForceTwo_no_cut`): they have no division of the nodes into two parts where all links between the parts join two given nodes of one part with two given nodes of the other.
* **Without a condition on the weights, complete graphs are as hard as all graphs** (`doorCutsForceTwo_complete`, `doorCutsForceTwo_complete_algorithm`): plans with ratio `β` for all complete graphs with a given `ϑ`
  give one algorithm with ratio at most `β` on all graphs with this `ϑ`.  So some condition on the weights is needed here, even for `d = 0`: a constant `β < 2` for all complete graphs with `ϑ = 2` would refute row E2.

## Why it works

*The rule.*  The robot goes to the cheapest unvisited neighbour, and leaves `t` for the end.  If no neighbour is unvisited, it jumps to some unvisited node over at most two links (`doorCutsForceTwo_near`).
At such a moment all unvisited nodes are among the at most `d` nodes that it misses.  So there are at most `d + 1` jumps, the last one to `t` included, of price at most `2 Λ m` each (`doorCutsForceTwo_walk`).

*The payments.*  A node pays the link by which the robot leaves it, and nothing for a jump.  Of two linked nodes the one visited first pays at most the link between them; the other one pays at most `Λ m`.
So together they pay at most `1 + Λ` times the link.  Summed along an offline walk `P`, every node is counted twice, but for one end: twice all payments are at most `(1 + Λ) w(P) + Λ m` (`doorCutsForceTwo_offline`).
And `w(P) ≥ (n - 1) m`.  The payments depend on the weights that the robot meets, so the plan is stated with the largest sum of payments that these conditions allow (`doorCutsForceTwoMost`).

*The reduction.*  Add the missing links with one exact weight `H`, larger than `β` times the price of a fixed walk.  This does not change `ϑ`.  A plan with ratio `β` cannot afford an added link, so it is a plan for the old graph.

## Computation and proof

Nothing rests on a computation, and no search was run.

## Status

| Source | Lean | Status |
|---|---|---|
| (none) every node misses at most `d` others | `DoorCutsForceTwoMiss` | definition |
| (none) two nodes are linked or have a common neighbour | `doorCutsForceTwo_near` | PROVED (hypotheses: `DoorCutsForceTwoMiss`, `n ≥ 2 d + 3`) |
| (none) **no cut with two ports on each side** | `doorCutsForceTwo_no_cut` | PROVED (hypotheses: `DoorCutsForceTwoMiss`, `n ≥ 2 d + 5`, both sides have a node) |
| (none) payments; their largest sum | `DoorCutsForceTwoPays`, `doorCutsForceTwoMost` | definitions |
| (none) facts on the largest sum | `doorCutsForceTwo_bdd`, `doorCutsForceTwo_zero`, `doorCutsForceTwo_most_nonneg` | PROVED (hypotheses: none for the first; `M ≥ 0`, weights `≥ 0` for the others) |
| (none) one more node pays | `doorCutsForceTwo_step` | PROVED (hypotheses: `M ≥ 0`, weights `≥ 0`, a new node, `0 ≤ c ≤ M`, none of its links to `S` is below `c`) |
| (none) payments along a walk; a walk through all nodes | `doorCutsForceTwo_along`, `doorCutsForceTwo_cover` | PROVED (hypotheses: `q x + q y ≤ c w(xy)` on the links and the two ends of the walk; `q ≥ 0` and all nodes are in the walk) |
| (none) **the payments against an offline walk** | `doorCutsForceTwo_offline` | PROVED (hypotheses: `m > 0`, `Λ ≥ 1`, weights `≥ m`, a walk along links from `s` to `t` through all nodes) |
| (none) a jump; a plan visits its start | `doorCutsForceTwo_jump`, `doorCutsForceTwo_start` | PROVED (hypotheses: `DoorCutsForceTwoMiss`, `n ≥ 2 d + 3`, `M ≥ 0`, known weights in `[0, M]`; a plan) |
| (none) **the walk of the robot** | `doorCutsForceTwo_walk` | PROVED (hypotheses: as for a jump; `a` and `t` are not in the unvisited set `U`, `a ≠ t`) |
| (none) the bound; the rule; the class | `doorCutsForceTwoBound`, `doorCutsForceTwoRule`, `DoorCutsForceTwoDense` | definitions |
| (none) **a plan with this bound** | `doorCutsForceTwo_global` | PROVED (hypotheses: `m > 0`, all intervals in `[m, Λ m]`, `DoorCutsForceTwoMiss`) |
| (none) the rule explores, ratio at most `ϑ`, and at most `β` if there is a plan | `doorCutsForceTwoRule_of_plan` | PROVED (hypothesis: `β > 0`; for the last part a plan with ratio `β`) |
| (none) the ratio on any graph | `doorCutsForceTwo_ratio` | PROVED (hypotheses: `m > 0`, `Λ ≥ 0`, all intervals in `[m, Λ m]`, `DoorCutsForceTwoMiss`; the rule is given the bound) |
| (none) **one rule, ratio at most `15/8` on the class** (item (1)) | `doorCutsForceTwo_dense` | PROVED (hypothesis: `DoorCutsForceTwoDense`) |
| (none) below `min(ϑ, 2)` | `doorCutsForceTwo_lt` | PROVED (hypotheses: `DoorCutsForceTwoDense`, `ϑ > 15/8`) |
| (none) no family of these instances proves E2 at `ϑ = 2` | `doorCutsForceTwo_no_family` | PROVED (hypothesis: a bound `v` that every algorithm that solves all instances meets on one of them) |
| (none) instances from any dense graph | `doorCutsForceTwoKnown` | definition |
| (none) they are in the class, with `ϑ = θ` | `doorCutsForceTwoKnown_dense` | PROVED (hypotheses: `DoorCutsForceTwoMiss`, `n ≥ 40 d + 51`, `1 ≤ θ ≤ 5/2`, `s ≠ t`) |
| (none) all links but those of the pairs `{0, 1}, {2, 3}, …` | `doorCutsForceTwoPairs` | definition |
| (none) it misses one link at a node; instances with `ϑ = 2`, not complete, no such cut | `doorCutsForceTwoPairs_miss`, `doorCutsForceTwo_nonvacuous` | PROVED (hypotheses: none; `n ≥ 91`) |
| (none) at most `N` nodes, known before (#7537) | `doorCutsForceTwo_few` | PROVED (hypotheses: `ϑ = 2`, `n ≤ N`; from `nestedRule_ratio`) |
| (none) weights moved into the intervals; the filled graph | `doorCutsForceTwoLift`, `doorCutsForceTwoFill` | definitions |
| (none) filling does not change `ϑ` | `doorCutsForceTwoFill_vartheta` | PROVED (hypothesis: `H > 0`) |
| (none) **reduction to complete graphs** | `doorCutsForceTwo_complete`, `doorCutsForceTwo_complete_algorithm` | PROVED (hypotheses: `β ≥ 0`, for the second `β > 0`; plans with ratio `β` for the complete graphs with this `ϑ`, for the first only those with the same nodes) |
| [Gehnen2025Graph] Thm 3, p. 7, Rem 4, p. 9, row E2 | `Claims.…obligation_lb_Gehnen2025Graph_estimates_0` | STATED ONLY (open; stated in the claims file, not proved or used here) |

## Not covered

- **A family whose ratios tend to `2`** at `ϑ = 2`, the first half of item (1), on any graphs.
- **Item (2)**: an actual row in `DoorCutsLeastLeft` for all admissible labels, or a proof that there is none.  It was not attempted, and that residual is not made smaller here.
- Row E2 itself, at `ϑ = 2` and at every other `ϑ` with `5/3 < ϑ < 1827/500`.
- Graphs with weights of similar size where a node may miss more than about `n/40` others, among them all graphs of bounded degree.  For them the bound here says nothing, or no more than `ϑ`.
- Dense and complete graphs with weights of different sizes: the class allows the factor `5/2` between the least lower end and the largest upper end, the general bound is below `2` only for `Λ < 3`.
  With free weights they are as hard as all graphs (`doorCutsForceTwo_complete`).
- The converse direction for algorithms: the reduction is stated for online plans (`ModesGlobal`), not for an arbitrary `Algorithm` on complete graphs.
- That these graphs are no `DoorPairsLayout` is not stated in those words; `doorCutsForceTwo_no_cut` is about the graph only, and that file is not imported.
- Trees of blocks with dense blocks, and closed tours (`s = t`).
- The constants `15/8`, `40 d + 51` and `(2 d + 5/2) Λ/(n - 1)` are not claimed to be best.
- Randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsForceTwo

open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLowTheta
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesBranches
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesModes
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesChords
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLooks
open MobilityMatters.Survey.OnlineExploration.EstimatesNested
open MobilityMatters.Survey.OnlineExploration.EstimatesGrowth

/-! ## Dense graphs -/

section Dense

variable {V : Type} {G : SimpleGraph V} {d : ℕ}

/-- **Every node is linked to all but at most `d` other nodes.** -/
def DoorCutsForceTwoMiss (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ (v : V) (S : Finset V), (∀ u ∈ S, u ≠ v ∧ ¬ G.Adj v u) → S.card ≤ d

/-- Two nodes are linked, or have a common neighbour. -/
theorem doorCutsForceTwo_near [Fintype V] (h : DoorCutsForceTwoMiss G d) (hn : 2 * d + 3 ≤ Fintype.card V) (x y : V) :
    G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨-, h2⟩ := hc
  have c1 := h x (Finset.univ.filter fun z => z ≠ x ∧ ¬ G.Adj x z) fun u hu => (Finset.mem_filter.1 hu).2
  have c2 := h y (Finset.univ.filter fun z => z ≠ y ∧ ¬ G.Adj y z) fun u hu => (Finset.mem_filter.1 hu).2
  have hs : (Finset.univ : Finset V) ⊆ insert x (insert y ((Finset.univ.filter fun z => z ≠ x ∧ ¬ G.Adj x z) ∪ Finset.univ.filter fun z => z ≠ y ∧ ¬ G.Adj y z)) := by
    intro z _
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases e1 : z = x
    · exact Or.inl e1
    by_cases e2 : z = y
    · exact Or.inr (Or.inl e2)
    by_cases e3 : G.Adj x z
    · exact Or.inr (Or.inr (Or.inr ⟨e2, fun h => h2 z e3 h.symm⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨e1, e3⟩))
  have c3 := Finset.card_le_card hs
  have c4 := Finset.card_insert_le x (insert y ((Finset.univ.filter fun z => z ≠ x ∧ ¬ G.Adj x z) ∪ Finset.univ.filter fun z => z ≠ y ∧ ¬ G.Adj y z))
  have c5 := Finset.card_insert_le y ((Finset.univ.filter fun z => z ≠ x ∧ ¬ G.Adj x z) ∪ Finset.univ.filter fun z => z ≠ y ∧ ¬ G.Adj y z)
  have c6 := Finset.card_union_le (Finset.univ.filter fun z => z ≠ x ∧ ¬ G.Adj x z) (Finset.univ.filter fun z => z ≠ y ∧ ¬ G.Adj y z)
  rw [Finset.card_univ] at c3
  omega

/-- **A dense graph has no cut with two ports on each side**, so it is no row of cuts. -/
theorem doorCutsForceTwo_no_cut [Fintype V] (h : DoorCutsForceTwoMiss G d) (hn : 2 * d + 5 ≤ Fintype.card V) (S : Finset V) (h1 : S.Nonempty) (h2 : ∃ y, y ∉ S)
    (p q p' q' : V) : ∃ x ∈ S, ∃ y ∉ S, G.Adj x y ∧ ¬ ((x = p ∨ x = q) ∧ (y = p' ∨ y = q')) := by
  classical
  by_contra hc
  push Not at hc
  -- a node `y` outside a large side misses all of it but two nodes
  have key : ∀ (T : Finset V) (y a b : V), y ∉ T → d + 3 ≤ T.card → (∀ x ∈ T, G.Adj y x → x = a ∨ x = b) → False := by
    intro T y a b hy hT hx
    have c := h y ((T.erase a).erase b) fun u hu => by
      have hu1 := Finset.mem_erase.1 hu
      have hu2 := Finset.mem_erase.1 hu1.2
      exact ⟨fun e => hy (e ▸ hu2.2), fun e => (hx u hu2.2 e).elim hu2.1 hu1.1⟩
    have c1 := Finset.pred_card_le_card_erase (s := T) (a := a)
    have c2 := Finset.pred_card_le_card_erase (s := T.erase a) (a := b)
    omega
  have hs := Finset.card_add_card_compl S
  rcases le_or_gt (d + 3) S.card with h3 | h3
  · obtain ⟨y, hy⟩ := h2
    exact key S y p q hy h3 fun x hx e => by
      by_contra hn'
      push Not at hn'
      exact (hc x hx y hy e.symm).1.elim hn'.1 hn'.2
  · obtain ⟨x, hx⟩ := h1
    refine key Sᶜ x p' q' (by simpa using hx) (by omega) fun y hy e => ?_
    exact (hc x hx y (Finset.mem_compl.1 hy) e).2

end Dense

/-! ## What the robot pays -/

section Pay

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {M : ℝ} {w : Sym2 V → ℝ}

/-- **Payments of the nodes of `S`**: at most `M` each, and of two linked nodes one pays at most the link. -/
def DoorCutsForceTwoPays (G : SimpleGraph V) (M : ℝ) (S : Finset V) (w : Sym2 V → ℝ) (p : V → ℝ) : Prop :=
  (∀ x, 0 ≤ p x ∧ p x ≤ M) ∧ ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → min (p x) (p y) ≤ w s(x, y)

/-- **The largest sum of payments** of the nodes of `S`. -/
noncomputable def doorCutsForceTwoMost (G : SimpleGraph V) (M : ℝ) (S : Finset V) (w : Sym2 V → ℝ) : ℝ :=
  sSup {r | ∃ p, DoorCutsForceTwoPays G M S w p ∧ r = ∑ x ∈ S, p x}

omit [DecidableEq V] in
theorem doorCutsForceTwo_bdd (S : Finset V) : BddAbove {r | ∃ p, DoorCutsForceTwoPays G M S w p ∧ r = ∑ x ∈ S, p x} := by
  refine ⟨S.card • M, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact Finset.sum_le_card_nsmul _ _ _ fun x _ => (hp.1 x).2

omit [DecidableEq V] in
theorem doorCutsForceTwo_zero (hM : 0 ≤ M) (hw : ∀ x y, G.Adj x y → 0 ≤ w s(x, y)) (S : Finset V) : DoorCutsForceTwoPays G M S w fun _ => 0 :=
  ⟨fun _ => ⟨le_rfl, hM⟩, fun x _ y _ h => by simpa using hw x y h⟩

omit [DecidableEq V] in
theorem doorCutsForceTwo_most_nonneg (hM : 0 ≤ M) (hw : ∀ x y, G.Adj x y → 0 ≤ w s(x, y)) (S : Finset V) : 0 ≤ doorCutsForceTwoMost G M S w :=
  le_csSup (doorCutsForceTwo_bdd S) ⟨_, doorCutsForceTwo_zero hM hw S, by simp⟩

/-- **One more node pays `c`**, if none of its links to `S` is cheaper. -/
theorem doorCutsForceTwo_step (hM : 0 ≤ M) (hw : ∀ x y, G.Adj x y → 0 ≤ w s(x, y)) {S : Finset V} {a : V} (ha : a ∉ S) {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ M)
    (hc : ∀ y ∈ S, G.Adj a y → c ≤ w s(a, y)) : doorCutsForceTwoMost G M S w + c ≤ doorCutsForceTwoMost G M (insert a S) w := by
  rw [← le_sub_iff_add_le]
  refine csSup_le ⟨_, _, doorCutsForceTwo_zero hM hw S, rfl⟩ ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [le_sub_iff_add_le]
  have ne : ∀ x ∈ S, x ≠ a := fun x hx e => ha (e ▸ hx)
  refine le_csSup (doorCutsForceTwo_bdd _) ⟨Function.update p a c, ⟨fun x => ?_, fun x hx y hy hxy => ?_⟩, ?_⟩
  · by_cases e : x = a
    · subst e; simpa using ⟨c0, c1⟩
    · simpa [Function.update_of_ne e] using hp.1 x
  · rcases Finset.mem_insert.1 hx with rfl | hx'
    · rcases Finset.mem_insert.1 hy with rfl | hy'
      · exact absurd hxy (G.loopless.irrefl _)
      · exact (min_le_left _ _).trans (by simpa using hc y hy' hxy)
    · rcases Finset.mem_insert.1 hy with rfl | hy'
      · refine (min_le_right _ _).trans ?_
        rw [Sym2.eq_swap]; simpa using hc x hx' hxy.symm
      · rw [Function.update_of_ne (ne x hx'), Function.update_of_ne (ne y hy')]; exact hp.2 x hx' y hy' hxy
  · rw [Finset.sum_insert ha, Function.update_self, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun x hx => (Function.update_of_ne (ne x hx) _ _).symm

omit [DecidableEq V] in
/-- Twice the payments along a walk. -/
theorem doorCutsForceTwo_along {q : V → ℝ} {c : ℝ} {R : V → V → Prop} (h : ∀ x y, R x y → q x + q y ≤ c * w s(x, y)) :
    ∀ (l : List V) (a b : V), l.IsChain R → l.head? = some a → l.getLast? = some b → 2 * (l.map q).sum ≤ c * walkWeight w l + q a + q b
  | [], _, _, _, h1, _ => by simp at h1
  | [x], a, b, _, h1, h2 => by
    obtain rfl : x = a := by simpa using h1
    obtain rfl : x = b := by simpa using h2
    simp [walkWeight]; linarith
  | x :: y :: l, a, b, hl, h1, h2 => by
    obtain rfl : x = a := by simpa using h1
    have hl' := List.isChain_cons_cons.1 hl
    have ih := doorCutsForceTwo_along h (y :: l) y b hl'.2 rfl (by rwa [List.getLast?_cons_cons] at h2)
    have := h x y hl'.1
    simp only [List.map_cons, List.sum_cons, walkWeight] at ih ⊢
    linarith

/-- A walk through all nodes meets every node at least once. -/
theorem doorCutsForceTwo_cover [Fintype V] {q : V → ℝ} (h0 : ∀ x, 0 ≤ q x) {l : List V} (hl : ∀ v, v ∈ l) : ∑ x, q x ≤ (l.map q).sum := by
  rw [Finset.sum_list_map_count]
  have hu : l.toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun v => List.mem_toFinset.2 (hl v)
  rw [hu]
  refine Finset.sum_le_sum fun x _ => ?_
  have : 1 ≤ l.count x := List.one_le_count_iff.2 (hl x)
  calc q x = 1 • q x := (one_nsmul _).symm
    _ ≤ l.count x • q x := nsmul_le_nsmul_left (h0 x) this

/-- **The payments against an offline walk**, for weights from `m` to `Λ m`. -/
theorem doorCutsForceTwo_offline [Fintype V] {m Λ : ℝ} (hm : 0 < m) (hΛ : 1 ≤ Λ) (hw : ∀ x y, G.Adj x y → m ≤ w s(x, y)) {s t : V} {P : List V}
    (h1 : P.head? = some s) (h2 : P.getLast? = some t) (h3 : P.IsChain G.Adj) (h4 : ∀ v, v ∈ P) :
    2 * doorCutsForceTwoMost G (Λ * m) (Finset.univ.erase t) w ≤ (1 + Λ) * walkWeight w P + Λ * m := by
  have hM : 0 ≤ Λ * m := mul_nonneg (by linarith) hm.le
  have hw0 : ∀ x y, G.Adj x y → 0 ≤ w s(x, y) := fun x y h => hm.le.trans (hw x y h)
  have : doorCutsForceTwoMost G (Λ * m) (Finset.univ.erase t) w ≤ ((1 + Λ) * walkWeight w P + Λ * m) / 2 := by
    refine csSup_le ⟨_, _, doorCutsForceTwo_zero hM hw0 _, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = Function.update p t 0 := ⟨_, rfl⟩
    have qt : q t = 0 := by rw [hq, Function.update_self]
    have qn : ∀ x, x ≠ t → q x = p x := fun x hx => by rw [hq, Function.update_of_ne hx]
    have q0 : ∀ x, 0 ≤ q x ∧ q x ≤ Λ * m := fun x => by
      by_cases e : x = t
      · rw [e, qt]; exact ⟨le_rfl, hM⟩
      · rw [qn x e]; exact hp.1 x
    have edge : ∀ x y, G.Adj x y → q x + q y ≤ (1 + Λ) * w s(x, y) := by
      intro x y hxy
      have e0 := hw x y hxy
      have e1 : min (q x) (q y) ≤ w s(x, y) := by
        by_cases ex : x = t
        · rw [ex, qt]; exact (min_le_left _ _).trans (ex ▸ hw0 x y hxy)
        by_cases ey : y = t
        · rw [ey, qt]; exact (min_le_right _ _).trans (ey ▸ hw0 x y hxy)
        rw [qn x ex, qn y ey]
        exact hp.2 x (by simp [ex]) y (by simp [ey]) hxy
      have e2 : max (q x) (q y) ≤ Λ * m := max_le (q0 x).2 (q0 y).2
      have e3 := min_add_max (q x) (q y)
      have e4 := mul_le_mul_of_nonneg_left e0 (by linarith : (0 : ℝ) ≤ Λ)
      linarith
    have a1 := doorCutsForceTwo_along edge P s t h3 h1 h2
    have a2 := doorCutsForceTwo_cover (fun x => (q0 x).1) h4
    have a3 : ∑ x, q x = ∑ x ∈ Finset.univ.erase t, p x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), qt, zero_add]
      exact Finset.sum_congr rfl fun x hx => qn x (Finset.ne_of_mem_erase hx)
    rw [a3] at a2
    linarith [(q0 s).2]
  linarith

end Pay

/-! ## The walk to the cheapest unvisited neighbour -/

section Walk

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d : ℕ} {M : ℝ} {Kn : (Sym2 V → ℝ) → Prop} {a b t : V}

/-- **A jump** over at most two links. -/
theorem doorCutsForceTwo_jump (h : DoorCutsForceTwoMiss G d) (hn : 2 * d + 3 ≤ Fintype.card V) (hM : 0 ≤ M) (hK : ∀ w, Kn w → ∀ x y, G.Adj x y → 0 ≤ w s(x, y) ∧ w s(x, y) ≤ M) :
    GrowthPlan G Finset.univ Kn a b {a, b} fun _ => 2 * M := by
  have link : ∀ {x y}, G.Adj x y → BranchLink G Finset.univ x y := fun h => ⟨h, Finset.mem_univ _, Finset.mem_univ _⟩
  rcases doorCutsForceTwo_near h hn a b with e | ⟨z, e1, e2⟩
  · refine ⟨fun _ => [a, b], fun _ _ => Or.inl rfl, fun w => ⟨⟨rfl, rfl, by simpa using link e, fun _ _ => Finset.mem_univ _⟩, by simp, fun hw => ?_⟩⟩
    have := (hK w hw a b e).2
    simp only [walkWeight]; linarith
  · refine ⟨fun _ => [a, z, b], fun _ _ => Or.inl rfl, fun w => ⟨⟨rfl, rfl, by simpa using ⟨link e1, link e2⟩, fun _ _ => Finset.mem_univ _⟩, by simp, fun hw => ?_⟩⟩
    have := (hK w hw a z e1).2
    have := (hK w hw z b e2).2
    simp only [walkWeight]; linarith

omit [Fintype V] in
/-- A plan visits the node where it starts. -/
theorem doorCutsForceTwo_start {B U : Finset V} {C : (Sym2 V → ℝ) → ℝ} (h : GrowthPlan G B Kn a b U C) : GrowthPlan G B Kn a b (insert a U) C := by
  obtain ⟨W, h1, h2⟩ := h
  refine ⟨W, h1, fun w => ⟨(h2 w).1, fun v hv => ?_, (h2 w).2.2⟩⟩
  rcases Finset.mem_insert.1 hv with rfl | hv
  · exact List.mem_of_mem_head? (h2 w).1.head
  · exact (h2 w).2.1 v hv

/-- **The walk**: from `a` to the cheapest unvisited neighbour, or by a jump if there is none, and at last to `t`.  There are at most `d + 1` jumps, because a robot without
an unvisited neighbour has at most `d` unvisited nodes left. -/
theorem doorCutsForceTwo_walk (h : DoorCutsForceTwoMiss G d) (hn : 2 * d + 3 ≤ Fintype.card V) (hM : 0 ≤ M) :
    ∀ (k : ℕ) (U : Finset V) (a : V) (Kn : (Sym2 V → ℝ) → Prop), U.card = k → a ∉ U → t ∉ U → a ≠ t →
      (∀ w, Kn w → ∀ x y, G.Adj x y → 0 ≤ w s(x, y) ∧ w s(x, y) ≤ M) →
      GrowthPlan G Finset.univ Kn a t (insert a (insert t U)) fun w => doorCutsForceTwoMost G M (insert a U) w + ((min k d + 1 : ℕ) : ℝ) * (2 * M) := by
  classical
  intro k
  induction k with
  | zero =>
    intro U a Kn hk _ _ hat hK
    obtain rfl := Finset.card_eq_zero.1 hk
    refine (doorCutsForceTwo_jump h hn hM hK).mono (fun _ h => h) (by simp) fun w hw => ?_
    have := doorCutsForceTwo_most_nonneg hM (fun x y e => (hK w hw x y e).1) (insert a ∅)
    simpa using this
  | succ k ih =>
    intro U a Kn hk haU htU hat hK
    by_cases hb : ∃ y ∈ U, G.Adj a y
    · refine doorCutsForceTwo_start (growth_look (Finset.mem_univ a) fun ν => ?_)
      obtain ⟨b, b1, b2⟩ := Finset.exists_min_image (U.filter fun y => G.Adj a y) (fun y => ν s(a, y)) (by
        obtain ⟨y, y1, y2⟩ := hb
        exact ⟨y, Finset.mem_filter.2 ⟨y1, y2⟩⟩)
      obtain ⟨bU, hab⟩ := Finset.mem_filter.1 b1
      refine growth_cross ⟨hab, Finset.mem_univ _, Finset.mem_univ _⟩ fun ν' => ?_
      refine (ih (U.erase b) b _ (by rw [Finset.card_erase_of_mem bU, hk]; rfl) (Finset.notMem_erase _ _) (fun e => htU (Finset.mem_of_mem_erase e))
        (fun e => htU (e ▸ bU)) fun w hw => hK w hw.1.1).mono (fun _ h => h) ?_ fun w hw => ?_
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_erase] at hv ⊢
        tauto
      · rw [Finset.insert_erase bU]
        have o := hK w hw.1.1
        have st := doorCutsForceTwo_step hM (fun x y e => (o x y e).1) haU (o a b hab).1 (o a b hab).2 fun y hy e => by
          rw [hw.1.2 _ (Sym2.mem_mk_left a b), hw.1.2 _ (Sym2.mem_mk_left a y)]
          exact b2 y (Finset.mem_filter.2 ⟨hy, e⟩)
        have c1 : ((min k d + 1 : ℕ) : ℝ) ≤ ((min (k + 1) d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : min k d + 1 ≤ min (k + 1) d + 1)
        have c2 := mul_le_mul_of_nonneg_right c1 (by linarith : 0 ≤ 2 * M)
        linarith
    · push Not at hb
      have hd : U.card ≤ d := h a U fun u hu => ⟨fun e => haU (e ▸ hu), hb u hu⟩
      obtain ⟨b, bU⟩ : U.Nonempty := Finset.card_pos.1 (by omega)
      refine (doorCutsForceTwo_jump (a := a) (b := b) h hn hM hK).seq (U₂ := insert b (insert t (U.erase b))) (fun ν => ?_) fun v hv => ?_
      · refine (ih (U.erase b) b _ (by rw [Finset.card_erase_of_mem bU, hk]; rfl) (Finset.notMem_erase _ _) (fun e => htU (Finset.mem_of_mem_erase e))
          (fun e => htU (e ▸ bU)) fun w hw => hK w hw.1).mono (fun _ h => h) subset_rfl fun w hw => ?_
        rw [Finset.insert_erase bU]
        have o := hK w hw.1
        have st := doorCutsForceTwo_step hM (fun x y e => (o x y e).1) haU le_rfl hM fun y hy e => absurd e (hb y hy)
        have c1 : ((min (k + 1) d + 1 : ℕ) : ℝ) = ((min k d + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : min (k + 1) d + 1 = min k d + 1 + 1)
        rw [c1]
        linarith
      · simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton] at hv ⊢
        tauto

end Walk

/-! ## The ratio on dense graphs -/

/-- The bound for `n` nodes, weights within the factor `Λ`, and at most `d` missing links at a node. -/
noncomputable def doorCutsForceTwoBound (n d : ℕ) (Λ : ℝ) : ℝ := (1 + Λ) / 2 + (2 * d + 5 / 2) * Λ / (n - 1)

/-- **A plan for every graph**, good if `n` is large against `d` and `Λ < 3`. -/
theorem doorCutsForceTwo_global (K : Known) {m Λ : ℝ} {d : ℕ} (hm : 0 < m) (hlo : ∀ e ∈ K.G.edgeSet, m ≤ K.lo e) (hhi : ∀ e ∈ K.G.edgeSet, K.hi e ≤ Λ * m)
    (hd : DoorCutsForceTwoMiss K.G d) : ∃ W, ModesGlobal K (doorCutsForceTwoBound K.n d Λ) W := by
  classical
  have hn2 := nested_two_le K
  have hn1 : (0 : ℝ) < (K.n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K.n := by exact_mod_cast hn2
    linarith
  obtain ⟨u, hu⟩ : ∃ u, K.G.Adj K.s u := by
    have : Nontrivial (Fin K.n) := ⟨⟨K.s, K.t, K.s_ne_t⟩⟩
    exact K.connected.preconnected.exists_adj_of_nontrivial K.s
  have hΛ : 1 ≤ Λ := by
    have hu' : s(K.s, u) ∈ K.G.edgeSet := hu
    have h1 := (hlo _ hu').trans ((K.lo_le_hi _ hu').trans (hhi _ hu'))
    by_contra h
    nlinarith
  have hM : 0 ≤ Λ * m := mul_nonneg (by linarith) hm.le
  -- every offline walk weighs at least `(n - 1) m`
  have long : ∀ w : Sym2 (Fin K.n) → ℝ, (∀ e ∈ K.G.edgeSet, K.lo e ≤ w e ∧ w e ≤ K.hi e) → ∀ P, IsTour K P → ((K.n : ℝ) - 1) * m ≤ walkWeight w P := by
    intro w hw P hP
    have h1 := length_mul_le hm.le (fun x y (h : K.G.Adj x y) => (hlo _ h).trans (hw _ h).1) P hP.2.2.1
    have h2 : K.n ≤ P.length := by
      have : P.toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun v => List.mem_toFinset.2 (hP.2.2.2 v)
      have h3 := P.toFinset_card_le
      rwa [this, Finset.card_univ, Fintype.card_fin] at h3
    have h3 : (K.n : ℝ) ≤ P.length := by exact_mod_cast h2
    nlinarith
  rcases Nat.lt_or_ge K.n (2 * d + 3) with hs | hs
  · -- few nodes: a fixed shortest walk is good enough
    refine ⟨fun _ => shortestWalk K, fun _ _ => Or.inl rfl, fun _ => shortestWalk_isTour K, fun w hw P hP => ?_⟩
    have a1 : walkWeight w (shortestWalk K) ≤ Λ * walkWeight K.lo (shortestWalk K) :=
      walkWeight_le_mul (fun x y (h : K.G.Adj x y) => (hw _ h).2.trans ((hhi _ h).trans (mul_le_mul_of_nonneg_left (hlo _ h) (by linarith)))) _ (shortestWalk_isTour K).2.2.1
    have a2 := shortestWalk_le K hP
    have a3 : walkWeight K.lo P ≤ walkWeight w P := by
      have := walkWeight_le_mul (f := K.lo) (g := w) (c := 1) (fun x y (h : K.G.Adj x y) => by rw [one_mul]; exact (hw _ h).1) P hP.2.2.1
      rwa [one_mul] at this
    have a4 : 0 ≤ walkWeight w P := (mul_nonneg hn1.le hm.le).trans (long w hw P hP)
    have a5 : Λ ≤ doorCutsForceTwoBound K.n d Λ := by
      have h1 : (K.n : ℝ) ≤ 2 * d + 2 := by exact_mod_cast (by omega : K.n ≤ 2 * d + 2)
      have h2 : Λ ≤ (2 * d + 5 / 2) * Λ / (K.n - 1) := by
        rw [le_div_iff₀ hn1]; nlinarith
      unfold doorCutsForceTwoBound
      linarith
    exact (a1.trans (mul_le_mul_of_nonneg_left (a2.trans a3) (by linarith))).trans (mul_le_mul_of_nonneg_right a5 a4)
  · obtain ⟨U, hU⟩ : ∃ U : Finset (Fin K.n), U = (Finset.univ.erase K.t).erase K.s := ⟨_, rfl⟩
    have sU : insert K.s U = Finset.univ.erase K.t := by
      rw [hU]; exact Finset.insert_erase (Finset.mem_erase.2 ⟨K.s_ne_t, Finset.mem_univ _⟩)
    obtain ⟨W, h1, h2⟩ := doorCutsForceTwo_walk (t := K.t) hd (by rwa [Fintype.card_fin]) hM U.card U K.s
      (fun w => ∀ x y, K.G.Adj x y → m ≤ w s(x, y) ∧ w s(x, y) ≤ Λ * m) rfl (by simp [hU]) (by simp [hU]) K.s_ne_t
      fun w hw x y e => ⟨hm.le.trans (hw x y e).1, (hw x y e).2⟩
    have hR : BranchLink K.G Finset.univ = K.G.Adj := by
      funext a b; simp [BranchLink]
    refine ⟨W, h1, fun w => ⟨(h2 w).1.head, (h2 w).1.last, hR ▸ (h2 w).1.chain, fun v => (h2 w).2.1 v ?_⟩, fun w hw P hP => ?_⟩
    · rw [hU]
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
      tauto
    · have ok : ∀ x y, K.G.Adj x y → m ≤ w s(x, y) ∧ w s(x, y) ≤ Λ * m := fun x y e => ⟨(hlo _ e).trans (hw _ e).1, (hw _ e).2.trans (hhi _ e)⟩
      have b1 := (h2 w).2.2 ok
      rw [sU] at b1
      have b2 := doorCutsForceTwo_offline hm hΛ (fun x y e => (ok x y e).1) hP.1 hP.2.1 hP.2.2.1 hP.2.2.2
      have b3 : ((min U.card d + 1 : ℕ) : ℝ) ≤ d + 1 := by exact_mod_cast (by omega : min U.card d + 1 ≤ d + 1)
      have b4 := mul_le_mul_of_nonneg_right b3 (by linarith : 0 ≤ 2 * (Λ * m))
      have b5 : (2 * d + 5 / 2) * Λ * m ≤ (2 * d + 5 / 2) * Λ / (K.n - 1) * walkWeight w P := by
        have c1 := mul_le_mul_of_nonneg_left (long w hw P hP) (by positivity : 0 ≤ (2 * d + 5 / 2) * Λ / ((K.n : ℝ) - 1))
        have c2 : (2 * d + 5 / 2) * Λ / ((K.n : ℝ) - 1) * (((K.n : ℝ) - 1) * m) = (2 * d + 5 / 2) * Λ * m := by
          rw [← mul_assoc, div_mul_cancel₀ _ hn1.ne']
        rwa [c2] at c1
      unfold doorCutsForceTwoBound
      rw [add_mul]
      linarith

open Classical in
/-- **The rule**: follow a plan with ratio `β` if there is one and `β ≤ ϑ`, otherwise `nestedRule`. -/
noncomputable def doorCutsForceTwoRule (β : ℝ) : Algorithm where
  next K v := if h : β ≤ K.vartheta ∧ ∃ W, ModesGlobal K β W then modesFollow K (Classical.choose h.2) v else nestedRule.next K v

/-- **The rule explores every instance, with ratio at most `ϑ`**, and at most `β` if there is a plan with ratio `β`. -/
theorem doorCutsForceTwoRule_of_plan {β : ℝ} (hβ : 0 < β) (I : Instance) : Solves (doorCutsForceTwoRule β) I ∧ ratio (doorCutsForceTwoRule β) I ≤ I.known.vartheta ∧
    ((∃ W, ModesGlobal I.known β W) → ratio (doorCutsForceTwoRule β) I ≤ β) := by
  by_cases h : β ≤ I.known.vartheta ∧ ∃ W, ModesGlobal I.known β W
  · have hW := Classical.choose_spec h.2
    obtain ⟨h1, h2⟩ := modes_follow (A := doorCutsForceTwoRule β) hW.online (hW.tour I.w) fun v => by
      simp only [doorCutsForceTwoRule]; exact dite_eq_left h
    have h3 : ratio (doorCutsForceTwoRule β) I ≤ β := lowTheta_ratio_of_tours hβ fun P hP => h2.trans (hW.cost I.w I.w_mem P hP)
    exact ⟨h1, h3.trans h.1, fun _ => h3⟩
  · have hr : run (doorCutsForceTwoRule β) I = run nestedRule I := lowTheta_run_eq fun v => by
      simp only [doorCutsForceTwoRule]; exact dite_eq_right h
    have h1 := nestedRule_ratio I
    have h2 : ratio (doorCutsForceTwoRule β) I ≤ I.known.vartheta := by
      rw [(lowTheta_same hr).2]
      rcases (chords_one_le I.known).eq_or_lt with e | e
      · have := h1.2
        rw [← e, nestedGain_one (nested_two_le _)] at this
        linarith
      · linarith [h1.2, nestedGain_pos I.known.n e]
    refine ⟨(lowTheta_same hr).1.2 h1.1, h2, fun hp => ?_⟩
    rcases le_total β I.known.vartheta with e | e
    · exact absurd ⟨e, hp⟩ h
    · exact h2.trans e

/-- **The ratio on dense graphs**, for all weights within the factor `Λ`. -/
theorem doorCutsForceTwo_ratio (I : Instance) {m Λ : ℝ} {d : ℕ} (hm : 0 < m) (hΛ : 0 ≤ Λ) (hlo : ∀ e ∈ I.known.G.edgeSet, m ≤ I.known.lo e)
    (hhi : ∀ e ∈ I.known.G.edgeSet, I.known.hi e ≤ Λ * m) (hd : DoorCutsForceTwoMiss I.known.G d) :
    ratio (doorCutsForceTwoRule (doorCutsForceTwoBound I.known.n d Λ)) I ≤ doorCutsForceTwoBound I.known.n d Λ := by
  have hn : (2 : ℝ) ≤ I.known.n := by exact_mod_cast nested_two_le I.known
  have hn1 : (0 : ℝ) < (I.known.n : ℝ) - 1 := by linarith
  have hb : 0 < doorCutsForceTwoBound I.known.n d Λ := by unfold doorCutsForceTwoBound; positivity
  exact (doorCutsForceTwoRule_of_plan hb I).2.2 (doorCutsForceTwo_global I.known hm hlo hhi hd)

/-- **The class**: all weights lie within the factor `5/2`, and every node is linked to all but `d` other nodes, with `40 d + 51 ≤ n`.  At `ϑ = 2` the lower ends may differ
by the factor `5/4`.  The number of nodes and the number of links are not bounded. -/
def DoorCutsForceTwoDense (K : Known) : Prop :=
  ∃ (m : ℝ) (d : ℕ), 0 < m ∧ (∀ e ∈ K.G.edgeSet, m ≤ K.lo e ∧ K.hi e ≤ 5 / 2 * m) ∧ DoorCutsForceTwoMiss K.G d ∧ 40 * d + 51 ≤ K.n

/-- **One rule has ratio at most `15/8` on the whole class.** -/
theorem doorCutsForceTwo_dense {I : Instance} (h : DoorCutsForceTwoDense I.known) : ratio (doorCutsForceTwoRule (15 / 8)) I ≤ 15 / 8 := by
  obtain ⟨m, d, hm, hw, hd, hn⟩ := h
  refine (doorCutsForceTwoRule_of_plan (by norm_num) I).2.2 ?_
  obtain ⟨W, hW⟩ := doorCutsForceTwo_global I.known hm (fun e he => (hw e he).1) (fun e he => (hw e he).2) hd
  have hn' : (40 * d + 51 : ℝ) ≤ I.known.n := by exact_mod_cast hn
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hb : doorCutsForceTwoBound I.known.n d (5 / 2) ≤ 15 / 8 := by
    have : (2 * d + 5 / 2) * (5 / 2 : ℝ) / ((I.known.n : ℝ) - 1) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    unfold doorCutsForceTwoBound
    linarith
  refine ⟨W, hW.online, hW.tour, fun w ok P hP => (hW.cost w ok P hP).trans (mul_le_mul_of_nonneg_right hb ?_)⟩
  exact walkWeight_nonneg (fun x y (e : I.known.G.Adj x y) => (I.known.lo_pos _ e).le.trans (ok _ e).1) P hP.2.2.1

/-- **The ratio is below `min(ϑ, 2)`** on the class for every `ϑ > 15/8`, at `ϑ = 2` among others. -/
theorem doorCutsForceTwo_lt {I : Instance} (h : DoorCutsForceTwoDense I.known) (hθ : 15 / 8 < I.known.vartheta) :
    ratio (doorCutsForceTwoRule (15 / 8)) I < min I.known.vartheta 2 :=
  (doorCutsForceTwo_dense h).trans_lt (lt_min hθ (by norm_num))

/-- **No family of these instances proves row E2 at `ϑ = 2`**: what they force on every algorithm is at most `15/8`. -/
theorem doorCutsForceTwo_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, DoorCutsForceTwoDense I.known ∧ v ≤ ratio A I) :
    v ≤ 15 / 8 := by
  obtain ⟨I, h1, h2⟩ := h (doorCutsForceTwoRule (15 / 8)) fun I => (doorCutsForceTwoRule_of_plan (by norm_num) I).1
  exact h2.trans (doorCutsForceTwo_dense h1)

/-! ## The class is not empty: graphs of every size that are not complete -/

/-- **Every dense graph gives an instance of the class**: the interval `[1, θ]` on every link. -/
noncomputable def doorCutsForceTwoKnown {n d : ℕ} (G : SimpleGraph (Fin n)) (hG : DoorCutsForceTwoMiss G d) (hn : 2 * d + 3 ≤ n) {θ : ℝ} (hθ : 1 ≤ θ) (s t : Fin n) (hst : s ≠ t) : Known where
  n := n
  G := G
  connected := by
    have : Nonempty (Fin n) := ⟨s⟩
    refine ⟨fun x y => ?_⟩
    by_cases e : x = y
    · rw [e]
    · rcases doorCutsForceTwo_near hG (by rwa [Fintype.card_fin]) x y with h | ⟨z, h1, h2⟩
      · exact h.reachable
      · exact h1.reachable.trans h2.reachable
  lo := fun _ => 1
  hi := fun _ => θ
  lo_pos := fun _ _ => one_pos
  lo_le_hi := fun _ _ => hθ
  s := s
  t := t
  s_ne_t := hst

theorem doorCutsForceTwoKnown_dense {n d : ℕ} (G : SimpleGraph (Fin n)) (hG : DoorCutsForceTwoMiss G d) (hn : 40 * d + 51 ≤ n) {θ : ℝ} (hθ : 1 ≤ θ) (h2 : θ ≤ 5 / 2) (s t : Fin n) (hst : s ≠ t) :
    DoorCutsForceTwoDense (doorCutsForceTwoKnown G hG (by omega) hθ s t hst) ∧ (doorCutsForceTwoKnown G hG (by omega) hθ s t hst).vartheta = θ := by
  refine ⟨⟨1, d, one_pos, fun _ _ => ⟨le_rfl, by simpa [doorCutsForceTwoKnown] using h2⟩, hG, hn⟩, ?_⟩
  generalize hK : doorCutsForceTwoKnown G hG (by omega) hθ s t hst = K
  have hi : ∀ e, K.hi e / K.lo e = θ := by subst hK; intro e; simp [doorCutsForceTwoKnown]
  obtain ⟨u, hu⟩ : ∃ u, K.G.Adj K.s u := by
    have : Nontrivial (Fin K.n) := ⟨⟨K.s, K.t, K.s_ne_t⟩⟩
    exact K.connected.preconnected.exists_adj_of_nontrivial K.s
  have : Nonempty K.G.edgeSet := ⟨⟨s(K.s, u), hu⟩⟩
  simp only [Known.vartheta, hi, ciSup_const]

/-- All links but those of the pairs `{0, 1}, {2, 3}, …`. -/
def doorCutsForceTwoPairs (n : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x.val / 2 ≠ y.val / 2
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem doorCutsForceTwoPairs_miss (n : ℕ) : DoorCutsForceTwoMiss (doorCutsForceTwoPairs n) 1 := by
  intro v S hS
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  obtain ⟨a1, a2⟩ := hS a ha
  obtain ⟨b1, b2⟩ := hS b hb
  simp only [doorCutsForceTwoPairs, not_not] at a2 b2
  have a3 : a.val ≠ v.val := fun e => a1 (Fin.ext e)
  have b3 : b.val ≠ v.val := fun e => b1 (Fin.ext e)
  exact Fin.ext (by omega)

/-- **Instances of the class at `ϑ = 2` with any number `n ≥ 91` of nodes**, not complete, and with no cut that has two ports on each side. -/
theorem doorCutsForceTwo_nonvacuous (n : ℕ) (hn : 91 ≤ n) : ∃ K : Known, K.n = n ∧ K.vartheta = 2 ∧ DoorCutsForceTwoDense K ∧ K.G ≠ ⊤ ∧
    ∀ (S : Finset (Fin K.n)) (p q p' q' : Fin K.n), S.Nonempty → (∃ y, y ∉ S) → ∃ x ∈ S, ∃ y ∉ S, K.G.Adj x y ∧ ¬ ((x = p ∨ x = q) ∧ (y = p' ∨ y = q')) := by
  have hm := doorCutsForceTwoPairs_miss n
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun e => by simpa using congrArg Fin.val e
  have h := doorCutsForceTwoKnown_dense (θ := 2) _ hm (by omega) (by norm_num) (by norm_num) ⟨0, by omega⟩ ⟨1, by omega⟩ h01
  refine ⟨_, rfl, h.2, h.1, fun e => ?_, fun S p q p' q' h1 h2 => doorCutsForceTwo_no_cut hm (by rw [Fintype.card_fin]; omega) S h1 h2 p q p' q'⟩
  have e' : doorCutsForceTwoPairs n = ⊤ := e
  have : (doorCutsForceTwoPairs n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by rw [e']; exact h01
  exact this (show 0 / 2 = 1 / 2 by norm_num)

/-! ## Few nodes: known before -/

/-- **Graphs with at most `N` nodes at `ϑ = 2`, uniformly in the weights**: this is `nestedRule_ratio` of `EstimatesNested`, with its gain written out. -/
theorem doorCutsForceTwo_few {I : Instance} {N : ℕ} (hθ : I.known.vartheta = 2) (hn : I.known.n ≤ N) : ratio nestedRule I ≤ 2 - (1 / 7) ^ (N - 1) / 4 := by
  have h1 := (nestedRule_ratio I).2
  have h2 := nestedGain_anti hn (by norm_num : (1 : ℝ) < 2)
  have h3 : nestedGain N 2 = (1 / 7) ^ (N - 1) / 4 := by unfold nestedGain; norm_num
  rw [hθ] at h1
  linarith

/-! ## Without a condition on the weights, complete graphs are as hard as all graphs -/

section Complete

variable (K : Known) (H : ℝ)

open Classical in
/-- Weights of the links of `K`, moved into their intervals, and the weight `H` for all other pairs. -/
noncomputable def doorCutsForceTwoLift (w : Sym2 (Fin K.n) → ℝ) (e : Sym2 (Fin K.n)) : ℝ := if e ∈ K.G.edgeSet then max (K.lo e) (min (K.hi e) (w e)) else H

open Classical in
/-- **The complete graph on the nodes of `K`**: the missing links are added with the exact weight `H`. -/
noncomputable def doorCutsForceTwoFill (hH : 0 < H) : Known where
  n := K.n
  G := ⊤
  connected := by
    have : Nonempty (Fin K.n) := ⟨K.s⟩
    exact SimpleGraph.connected_top
  lo := fun e => if e ∈ K.G.edgeSet then K.lo e else H
  hi := fun e => if e ∈ K.G.edgeSet then K.hi e else H
  lo_pos := fun e _ => by
    split_ifs with h
    · exact K.lo_pos e h
    · exact hH
  lo_le_hi := fun e _ => by
    split_ifs with h
    · exact K.lo_le_hi e h
    · exact le_rfl
  s := K.s
  t := K.t
  s_ne_t := K.s_ne_t

theorem doorCutsForceTwoFill_vartheta (hH : 0 < H) : (doorCutsForceTwoFill K H hH).vartheta = K.vartheta := by
  classical
  obtain ⟨u, hu⟩ : ∃ u, K.G.Adj K.s u := by
    have : Nontrivial (Fin K.n) := ⟨⟨K.s, K.t, K.s_ne_t⟩⟩
    exact K.connected.preconnected.exists_adj_of_nontrivial K.s
  have n1 : Nonempty K.G.edgeSet := ⟨⟨s(K.s, u), hu⟩⟩
  have n2 : Nonempty (doorCutsForceTwoFill K H hH).G.edgeSet := ⟨⟨s(K.s, u), hu.ne⟩⟩
  refine le_antisymm (ciSup_le fun e => ?_) (ciSup_le fun e => ?_)
  · obtain ⟨e, -⟩ := e
    change Sym2 (Fin K.n) at e
    by_cases h : e ∈ K.G.edgeSet
    · have : (doorCutsForceTwoFill K H hH).hi e / (doorCutsForceTwoFill K H hH).lo e = K.hi e / K.lo e := by
        simp only [doorCutsForceTwoFill, h, ↓reduceIte]
      rw [this, div_le_iff₀ (K.lo_pos _ h)]
      exact hi_le_vartheta_mul K h
    · have : (doorCutsForceTwoFill K H hH).hi e / (doorCutsForceTwoFill K H hH).lo e = 1 := by
        simp only [doorCutsForceTwoFill, h, ↓reduceIte]; exact div_self hH.ne'
      rw [this]; exact chords_one_le K
  · have ht : e.1 ∈ (doorCutsForceTwoFill K H hH).G.edgeSet := by
      obtain ⟨e, he⟩ := e
      induction e using Sym2.ind with
      | _ a b => exact (show K.G.Adj a b from he).ne
    have h1 := hi_le_vartheta_mul (doorCutsForceTwoFill K H hH) ht
    rw [div_le_iff₀ (K.lo_pos _ e.2)]
    simpa only [doorCutsForceTwoFill, e.2, ↓reduceIte] using h1

/-- **Reduction to complete graphs**: if every complete graph with the same nodes and the same `ϑ` has a plan with ratio `β`, for all intervals, then so has `K`. -/
theorem doorCutsForceTwo_complete {β : ℝ} (hβ : 0 ≤ β) (h : ∀ K' : Known, K'.G = ⊤ → K'.n = K.n → K'.vartheta = K.vartheta → ∃ W, ModesGlobal K' β W) :
    ∃ W, ModesGlobal K β W := by
  classical
  have hi0 : ∀ x y, K.G.Adj x y → 0 ≤ K.hi s(x, y) := fun x y e => (K.lo_pos _ e).le.trans (K.lo_le_hi _ e)
  have hB := walkWeight_nonneg hi0 _ (shortestWalk_isTour K).2.2.1
  obtain ⟨H, hHd⟩ : ∃ H, H = β * walkWeight K.hi (shortestWalk K) + 1 := ⟨_, rfl⟩
  have hH : 0 < H := by rw [hHd]; positivity
  obtain ⟨W, hW⟩ := h (doorCutsForceTwoFill K H hH) rfl rfl (doorCutsForceTwoFill_vartheta K H hH)
  have on : ∀ w e, e ∈ K.G.edgeSet → doorCutsForceTwoLift K H w e = max (K.lo e) (min (K.hi e) (w e)) := fun w e he => by
    simp only [doorCutsForceTwoLift, he, ↓reduceIte]
  have off : ∀ w e, e ∉ K.G.edgeSet → doorCutsForceTwoLift K H w e = H := fun w e he => by simp only [doorCutsForceTwoLift, he, ↓reduceIte]
  have mem : ∀ w e, e ∈ K.G.edgeSet → K.lo e ≤ doorCutsForceTwoLift K H w e ∧ doorCutsForceTwoLift K H w e ≤ K.hi e := fun w e he => by
    rw [on w e he]; exact ⟨le_max_left _ _, max_le (K.lo_le_hi e he) (min_le_left _ _)⟩
  have pos : ∀ w e, 0 ≤ doorCutsForceTwoLift K H w e := fun w e => by
    by_cases he : e ∈ K.G.edgeSet
    · exact (K.lo_pos e he).le.trans (mem w e he).1
    · rw [off w e he]; exact hH.le
  have ok : ∀ w, ∀ e ∈ (doorCutsForceTwoFill K H hH).G.edgeSet, (doorCutsForceTwoFill K H hH).lo e ≤ doorCutsForceTwoLift K H w e ∧
      doorCutsForceTwoLift K H w e ≤ (doorCutsForceTwoFill K H hH).hi e := fun w e _ => by
    simp only [doorCutsForceTwoFill]
    split_ifs with he
    · exact mem w e he
    · rw [off w e he]; exact ⟨le_rfl, le_rfl⟩
  have up : ∀ P, IsTour K P → IsTour (doorCutsForceTwoFill K H hH) P := fun P hP =>
    ⟨hP.1, hP.2.1, hP.2.2.1.imp fun a b e => (show K.G.Adj a b from e).ne, hP.2.2.2⟩
  -- a walk that uses an added link is too dear
  have dear : ∀ (w : Sym2 (Fin K.n) → ℝ) (l : List (Fin K.n)), l.IsChain (fun a b => a ≠ b) → walkWeight (doorCutsForceTwoLift K H w) l < H → l.IsChain K.G.Adj := by
    intro w l
    induction l with
    | nil => intro _ _; exact List.isChain_nil
    | cons a l ih => cases l with
      | nil => intro _ _; exact List.isChain_singleton _
      | cons b l =>
        intro h1 h2
        have h1' := List.isChain_cons_cons.1 h1
        have e1 := pos w s(a, b)
        have e2 := walkWeight_nonneg (f := doorCutsForceTwoLift K H w) (fun x y _ => pos w s(x, y)) _ h1'.2
        have h2' : doorCutsForceTwoLift K H w s(a, b) + walkWeight (doorCutsForceTwoLift K H w) (b :: l) < H := h2
        refine List.isChain_cons_cons.2 ⟨?_, ih h1'.2 (by linarith)⟩
        by_contra hab
        rw [off w s(a, b) hab] at h2'
        linarith
  have good : ∀ w, IsTour K (W (doorCutsForceTwoLift K H w)) := by
    intro w
    have hT := hW.tour (doorCutsForceTwoLift K H w)
    refine ⟨hT.1, hT.2.1, dear w _ (hT.2.2.1.imp fun a b e => e) ?_, hT.2.2.2⟩
    have c1 := hW.cost _ (ok w) _ (up _ (shortestWalk_isTour K))
    have c2 : walkWeight (doorCutsForceTwoLift K H w) (shortestWalk K) ≤ walkWeight K.hi (shortestWalk K) := by
      have := walkWeight_le_mul (f := doorCutsForceTwoLift K H w) (g := K.hi) (c := 1) (fun x y (e : K.G.Adj x y) => by rw [one_mul]; exact (mem w _ e).2) _ (shortestWalk_isTour K).2.2.1
      rwa [one_mul] at this
    have c3 := mul_le_mul_of_nonneg_left c2 hβ
    have c4 : walkWeight (doorCutsForceTwoLift K H w) (W (doorCutsForceTwoLift K H w)) ≤ β * walkWeight K.hi (shortestWalk K) := c1.trans c3
    exact lt_of_le_of_lt c4 (by rw [hHd]; exact lt_add_one _)
  refine ⟨fun w => W (doorCutsForceTwoLift K H w), fun w w' => ?_, good, fun w hw P hP => ?_⟩
  · rcases hW.online (doorCutsForceTwoLift K H w) (doorCutsForceTwoLift K H w') with e | ⟨p, e, h1, h2, h3, h4⟩
    · exact Or.inl e
    · refine Or.inr ⟨p, e, h1, h2, h3, fun h5 => h4 ?_⟩
      by_cases he : e ∈ K.G.edgeSet
      · have h6 : max (K.lo e) (min (K.hi e) (w e)) = max (K.lo e) (min (K.hi e) (w' e)) := by rw [h5]
        exact (on w e he).trans (h6.trans (on w' e he).symm)
      · exact (off w e he).trans (off w' e he).symm
  · have same : ∀ l : List (Fin K.n), l.IsChain K.G.Adj → walkWeight (doorCutsForceTwoLift K H w) l = walkWeight w l := by
      have e : ∀ x y, K.G.Adj x y → doorCutsForceTwoLift K H w s(x, y) = w s(x, y) := fun x y he => by
        have o := hw s(x, y) he
        rw [on w s(x, y) he, min_eq_right o.2, max_eq_right o.1]
      intro l hl
      have h1 := walkWeight_le_mul (f := doorCutsForceTwoLift K H w) (g := w) (c := 1) (fun x y he => by rw [one_mul, e x y he]) l hl
      have h2 := walkWeight_le_mul (f := w) (g := doorCutsForceTwoLift K H w) (c := 1) (fun x y he => by rw [one_mul, e x y he]) l hl
      linarith
    have c1 : walkWeight (doorCutsForceTwoLift K H w) (W (doorCutsForceTwoLift K H w)) ≤ β * walkWeight (doorCutsForceTwoLift K H w) P := hW.cost _ (ok w) P (up P hP)
    have c2 := same _ (good w).2.2.1
    have c3 := same _ hP.2.2.1
    rw [c3] at c1
    exact c2.symm.le.trans c1

end Complete

/-- **Complete graphs with free weights decide `ϑ = 2`**: plans with one ratio `β` for all complete graphs at a `θ` give one algorithm with ratio at most `β` on all graphs at `θ`. -/
theorem doorCutsForceTwo_complete_algorithm {β θ : ℝ} (hβ : 0 < β) (h : ∀ K : Known, K.G = ⊤ → K.vartheta = θ → ∃ W, ModesGlobal K β W) :
    ∃ A : Algorithm, (∀ I : Instance, Solves A I) ∧ ∀ I : Instance, I.known.vartheta = θ → ratio A I ≤ β :=
  ⟨doorCutsForceTwoRule β, fun I => (doorCutsForceTwoRule_of_plan hβ I).1, fun I hI =>
    (doorCutsForceTwoRule_of_plan hβ I).2.2 (doorCutsForceTwo_complete I.known hβ.le fun K' h1 _ h3 => h K' h1 (h3.trans hI))⟩

end MobilityMatters.Survey.OnlineExploration.EstimatesDoorCutsForceTwo
