module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesNested

@[expose] public section

/-!
# Online exploration, variant `estimates`: ratio `2 - 1/10000` at `ϑ = 2` on nested rows of every depth, among them chains of levels with exact links of depth `0`

Hub task #7543, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio
below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is
Definition 2, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  This file is item (B) of the brief: one strategy with a fixed gain
at `ϑ = 2` on a class of instances with any number of nodes.

## Results

1. **Nested rows** (`GrowthPart`, `growthRule_nested`).  A *part* is a single node, or a *row*: a node, any number of parts, and a node, where neighbours are joined by all links
   between their ports (the ports of a row are its two end nodes).  Rows may be nested to any depth, and the parts of one row may be different.  If `s` and `t` are the ports of such a part,
   `growthRule` has ratio at most `2 - 1/10000`.  **The gain depends neither on the number of nodes, nor on the depth, nor on the lengths of the rows.**
2. **What is assumed of the intervals** (`GrowthLayout`).  The links of one cut have the same lower end `ω` and upper ends at most `2 ω` (so `ϑ ≤ 2`); different cuts are free, but `ω` is at
   least every upper end in the outermost cuts of the two parts beside the cut.  This is a condition on neighbouring levels only.
3. **Trees of blocks** (`growthRule_tree`): every block is a single link, or nested rows from its entry to its exit.
4. **Consequence for item (A)** (`growth_no_family`): a bound that instances of nested rows force on every strategy is at most `2 - 1/10000`.  So no family of these instances,
   however large, proves row E2 at `ϑ = 2`.  This does not exclude the games of `EstimatesLower` themselves, which announce the links of depth `0` as `[1, 2]` (see "What is not covered"),
   and it is stated for `GrowthNested` only, not for the trees of result 3.
5. **The class contains the chains of levels** (`growthLevels_good`, `growthRow_sadj`): the graphs of `EstimatesLower` and `EstimatesLevels` with `k ≥ 2` components in every level, for every depth, with the
   links of level `m + 1` announced as `[k^m, 2 k^m]` and the links of depth `0` as `[1, 1]`, their true weight in those games.  It also contains rows of chains of levels of **different** depths
   (`growth_family`), which are not chains of levels.  No earlier file has a gain that does not depend on `n` for either.  (That these graphs are outside the older classes is not proved here.)

## Where `nested_explore` loses a factor per node, and how it is paid back here

In `EstimatesNested.nested_explore` every new node costs a round trip from `s`, and all these costs are paid at the end by **one** link, the first one out of the visited part: it saves `(ϑ - 1) τ`.  The
round trip to the next node may cost `2 τ` and more, so the threshold has to grow by `(3 ϑ + 1)/(ϑ - 1)`, which is `7` at `ϑ = 2`, for every node.

Here each cut pays for itself.  Let `W` be the lower weight of the outermost cuts of a part, `A` that of all its cuts, `Z` the sum of the least true weights of all its cuts, and `ω` the next cut.
* *A round trip is cheap* (`GrowthRow.circle`): it costs at most `2 Z - A/5000 + (4801/5000) W`.  **The factor of `W` is below `1`**; this is the main point.
* *If `ω > 49/50 W`*, the robot can afford the round trip.  At its first port it sees the links ahead.  If one is cheap, it makes the round trip and takes it, and if not, all links there are dear, also
  for the offline walk.  In both cases it gains `ω/100`.
* *If `ω ≤ 49/50 W`*, it loses at this cut, up to the ratio `2`.  But then the weight of the new level is at most `49/50` of the old one, compared with the rest.  Such levels one after the other form a geometric
  sum, so a reserve of `49 W/5000`, set aside when `W` was gained, pays for all of them.
So a part costs at most `2 Z - (A + 49 W)/5000` (`growthThru`), and this is kept from level to level without loss (`GrowthRow.onward`).

## The round trip (`GrowthRow.turn`)

*On the way there* the robot leaves out a part if a link at its first port weighs at most `36/25 ω`, and takes this link; otherwise it goes through the part.  *On the way back* it visits the parts left out.  At the
turning point it compares three plans: two that use the known links of the way there at every second cut (`EA`, `EB`), and one that always leaves by the port at which it first came (`EC`).  Only one link per
cut may still be hidden; its estimate is `growthGuess`.  The least of three numbers is at most their mean with the weights `7/20, 7/20, 6/20`, and with these weights each cut costs at most `2 z + 24/25 ω`
there and back, `z` its least true weight (`growth_skip`, `growth_visit`).

## Offline (`GrowthLayout.off`)

Take the links by which a walk visits its nodes for the first time (`growth_entries`).  In every row all parts but the first visited one are entered over a cut of their own or from outside the row, so these links weigh at
least `Z` (`growth_charge`).  Here it is used that a cut is not cheaper than the outermost cuts of the parts beside it.

No numerical search was made: the constants come from the linear inequalities of `growth_skip` and `growth_visit`, solved by hand.  They were not optimised.

## Status

| source | Lean | status |
|---|---|---|
| (none) two adaptive plans one after the other | `GrowthPlan.seq` | PROVED (hypothesis: a second plan for all weights at the end node of the first) |
| (none) one cut, there and back | `growth_skip`, `growth_visit` | PROVED (hypotheses: the intervals, and the threshold `36/25 ω`) |
| (none) a row from end to end, and the round trip | `GrowthRow.total`, `GrowthRow.circle`, `GrowthRow.join` | PROVED (hypothesis: `GrowthRow`, that is the links and intervals of a row and such plans for its parts) |
| (none) offline, no walk is below the sum of the cuts | `GrowthLayout.off`, `growth_entries` | PROVED (hypotheses: `GrowthLayout`, the same for the parts; weights `≥ 0`) |
| (none) both for nested rows | `GrowthPart.main`, `GrowthChain.plan` | PROVED (hypothesis: `GrowthPart`; for the plan also lower ends `≥ 0`) |
| [Gehnen2025Graph] Thm 5 p. 9 (ratio `ϑ`), for the rule `growthRule` | `growthRule_of_plan` | PROVED (no hypothesis: every instance; ratio at most `min(ϑ, 2 - 1/10000)` where such a plan exists) |
| (none) ratio at most `2 - 1/10000` on nested rows | `growthRule_nested` | PROVED (hypothesis: `GrowthNested`) |
| (none) the same on trees of blocks | `growthRule_tree` | PROVED (hypotheses: a layout `BranchTree` whose blocks are `GrowthBlock`) |
| (none) no family of nested rows proves row E2 at `ϑ = 2` | `growth_no_family` | PROVED (no hypothesis but the lower bound itself) |
| (none) chains of levels are nested rows, and the graph of each level is that of `EstimatesLower` (level by level; no isomorphism of the whole graphs is stated) | `growthLevels_good`, `growthRow_sadj` | PROVED (hypothesis for the first: `k ≥ 2`) |
| (none) instances with `ϑ = 2` for all depths side by side, with at least `m + 2` nodes | `growth_family`, `growth_nonvacuous` | PROVED (hypotheses: `k ≥ 2`, `ω > 0`, `growthTop k (d j) ≤ ω`) |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* **Intervals outside result 2.**  The most important case: chains of levels whose links of depth `0` are announced as `[1, 2]` while the first cuts start at `1`, as `EstimatesLower.gadget_instance` announces them.  There an
  offline walk may leave out a dear link of depth `0` and cross a cut three times, so the sum of the cuts is not an offline bound.  The same graphs are covered if the first cuts start at `2` or more.
* Cuts in which the lower ends differ, cuts in which some of the links between the ports are missing (ladders), and `s` or `t` inside a part.
* `ϑ > 2`.  For `ϑ < 2 - 1/10000` the bound says nothing new.  The best ratio on nested rows.
* Item (A) of the brief: no family with a bound above `EstimatesGames.gamesBound` is given.
* A strategy with a fixed gain on all graphs.  Randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesGrowth

open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLowTheta
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesBranches
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesModes
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesChords
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLooks
open MobilityMatters.Survey.OnlineExploration.EstimatesGames
open MobilityMatters.Survey.OnlineExploration.EstimatesNested

/-! ## Plans that can be put one after the other -/

section Plans

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V}

/-- **An online plan** from `a` to `b` through the nodes of `U`, of price at most `C w` for all weights with the property `Kn` (what is known so far). -/
def GrowthPlan (G : SimpleGraph V) (B : Finset V) (Kn : (Sym2 V → ℝ) → Prop) (a b : V) (U : Finset V) (C : (Sym2 V → ℝ) → ℝ) : Prop :=
  ∃ W, ModesOnline W ∧ ∀ w, LooksWay G B a b (W w) ∧ (∀ v ∈ U, v ∈ W w) ∧ (Kn w → walkWeight w (W w) ≤ C w)

variable {Kn Kn' : (Sym2 V → ℝ) → Prop} {a b c : V} {U U₁ U₂ : Finset V} {C C₁ : (Sym2 V → ℝ) → ℝ}

omit [DecidableEq V] in
theorem GrowthPlan.mono (h : GrowthPlan G B Kn a b U C) (hK : ∀ w, Kn' w → Kn w) (hU : U₁ ⊆ U) (hC : ∀ w, Kn' w → C w ≤ C₁ w) :
    GrowthPlan G B Kn' a b U₁ C₁ := by
  obtain ⟨W, h1, h2⟩ := h
  exact ⟨W, h1, fun w => ⟨(h2 w).1, fun v hv => (h2 w).2.1 v (hU hv), fun hw => ((h2 w).2.2 (hK w hw)).trans (hC w hw)⟩⟩

omit [DecidableEq V] in
/-- **Two plans one after the other**: the second one may depend on all weights at the node where the first one ends. -/
theorem GrowthPlan.seq (h1 : GrowthPlan G B Kn a b U₁ C₁)
    (h2 : ∀ ν : Sym2 V → ℝ, GrowthPlan G B (fun w => Kn w ∧ ∀ e, b ∈ e → w e = ν e) b c U₂ fun w => C w - C₁ w) (hU : ∀ v ∈ U, v ∈ U₁ ∨ v ∈ U₂) :
    GrowthPlan G B Kn a c U C := by
  classical
  obtain ⟨W, w1, w2⟩ := h1
  choose T t1 t2 using h2
  obtain ⟨N, hN⟩ : ∃ N : (Sym2 V → ℝ) → Sym2 V → ℝ, ∀ w, N w = fun e => if b ∈ e then w e else 0 := ⟨_, fun _ => rfl⟩
  refine ⟨fun w => (W w).dropLast ++ T (N w) w, ?_, fun w => ⟨(w2 w).1.glue (t2 _ w).1, fun v hv => ?_, fun hw => ?_⟩⟩
  · have pre : ∀ w, W w <+: (W w).dropLast ++ T (N w) w := fun w => by
      obtain ⟨A, T', h1, -, h3⟩ := looks_glue (w2 w).1.last (t2 (N w) w).1.head
      rw [h3]; nth_rw 1 [h1]; exact ⟨T', by simp⟩
    have hb : ∀ w, b ∈ W w := fun w => List.mem_of_getLast? (w2 w).1.last
    intro w w'
    rcases w1 w w' with h | ⟨q, E, h1, h2, h3, h4⟩
    · by_cases hall : ∀ e, b ∈ e → w e = w' e
      · have hs : N w = N w' := by
          rw [hN, hN]; funext e
          split_ifs with he
          · exact hall e he
          · rfl
        rcases t1 (N w) w w' with h' | ⟨q, E, h1, h2, ⟨x, hx, hxE⟩, h4⟩
        · left; simp only [← hs, h', h]
        · right
          refine ⟨(W w).dropLast ++ q, E, (List.prefix_append_right_inj _).2 h1, ?_, ⟨x, List.mem_append_right _ hx, hxE⟩, h4⟩
          simp only [← hs, ← h]; exact (List.prefix_append_right_inj _).2 h2
      · push Not at hall
        obtain ⟨E, h2, h3⟩ := hall
        exact Or.inr ⟨W w, E, pre w, (h ▸ List.prefix_rfl : W w <+: W w').trans (pre w'), ⟨b, hb w, h2⟩, h3⟩
    · exact Or.inr ⟨q, E, h1.trans (pre w), h2.trans (pre w'), h3, h4⟩
  · rw [looks_glue_mem (w2 w).1.last (t2 _ w).1.head]
    exact (hU v hv).imp ((w2 w).2.1 v) ((t2 _ w).2.1 v)
  · rw [looks_glue_weight w (w2 w).1.last (t2 _ w).1.head]
    have e1 := (w2 w).2.2 hw
    have e2 := (t2 (N w) w).2.2 ⟨hw, fun e he => by rw [hN]; exact (ite_eq_left he).symm⟩
    linarith

omit [DecidableEq V] in
/-- Stay at a node. -/
theorem growth_stay (ha : a ∈ B) (hU : ∀ v ∈ U, v = a) (hC : ∀ w, Kn w → 0 ≤ C w) : GrowthPlan G B Kn a a U C :=
  ⟨fun _ => [a], fun _ _ => Or.inl rfl, fun w => ⟨⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact ha⟩,
    fun v hv => by rw [hU v hv]; exact List.mem_singleton_self _, fun hw => hC w hw⟩⟩

omit [DecidableEq V] in
/-- Look at the links of the node where the robot stands. -/
theorem growth_look (ha : a ∈ B) (h : ∀ ν : Sym2 V → ℝ, GrowthPlan G B (fun w => Kn w ∧ ∀ e, a ∈ e → w e = ν e) a c U C) : GrowthPlan G B Kn a c U C :=
  (growth_stay (U := ∅) (C := fun _ => 0) ha (by simp) fun _ _ => le_rfl).seq (fun ν => (h ν).mono (fun _ h => h) subset_rfl fun w _ => by simp) fun _ hv => Or.inr hv

omit [DecidableEq V] in
/-- Cross one link, then go on. -/
theorem growth_cross (hab : BranchLink G B a b) (h : ∀ ν : Sym2 V → ℝ, GrowthPlan G B (fun w => Kn w ∧ ∀ e, b ∈ e → w e = ν e) b c U fun w => C w - w s(a, b)) :
    GrowthPlan G B Kn a c U C := by
  have h0 : GrowthPlan G B Kn a b ∅ fun w => w s(a, b) :=
    ⟨fun _ => [a, b], fun _ _ => Or.inl rfl, fun w => ⟨⟨rfl, rfl, by simpa using hab, fun v hv => by
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hab.2.1
      · rw [List.mem_singleton.1 hv]; exact hab.2.2⟩, by simp, fun _ => by simp [walkWeight]⟩⟩
  exact h0.seq h fun _ hv => Or.inr hv

end Plans

/-! ## A row of parts -/

section Row

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ}

/-- Weights in the announced intervals. -/
def GrowthOk (G : SimpleGraph V) (B : Finset V) (lo hi w : Sym2 V → ℝ) : Prop := ∀ a b, BranchLink G B a b → lo s(a, b) ≤ w s(a, b) ∧ w s(a, b) ≤ hi s(a, b)

/-- The least weight of a link between the parts `i` and `i + 1`. -/
noncomputable def growthCut (p q : ℕ → V) (i : ℕ) (w : Sym2 V → ℝ) : ℝ :=
  min (min (w s(p i, p (i + 1))) (w s(p i, q (i + 1)))) (min (w s(q i, p (i + 1))) (w s(q i, q (i + 1))))

/-- What a walk through a part costs in the plans: `2 Z` less a gain that pays for all levels above. -/
noncomputable def growthThru (A W : ℝ) (Z : (Sym2 V → ℝ) → ℝ) (w : Sym2 V → ℝ) : ℝ := 2 * Z w - (A + 49 * W) / 5000

/-- What a round trip through a part costs in the plans. -/
noncomputable def growthLoop (A W : ℝ) (Z : (Sym2 V → ℝ) → ℝ) (w : Sym2 V → ℝ) : ℝ := 2 * Z w - A / 5000 + 4801 / 5000 * W

/-- **The online half of a part**: `S` are its nodes, `p` and `q` its ports, `A` the lower weight of all its cuts, `W` that of its outermost cuts, `Z` the true offline
bound.  There are plans from port to port and round trips, from both ports. -/
structure GrowthRun (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) (A W : ℝ) (Z : (Sym2 V → ℝ) → ℝ) : Prop where
  memp : p ∈ S
  memq : q ∈ S
  posA : 0 ≤ A
  posW : 0 ≤ W
  thru : GrowthPlan G B (GrowthOk G B lo hi) p q S (growthThru A W Z)
  back : GrowthPlan G B (GrowthOk G B lo hi) q p S (growthThru A W Z)
  loop : GrowthPlan G B (GrowthOk G B lo hi) p p S (growthLoop A W Z)
  pool : GrowthPlan G B (GrowthOk G B lo hi) q q S (growthLoop A W Z)

/-- **A row**: the parts `0, …, N`, neighbours joined by all links between their ports; the first and the last part have one port only. -/
structure GrowthRow (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (A W : ℕ → ℝ)
    (Z : ℕ → (Sym2 V → ℝ) → ℝ) (ω : ℕ → ℝ) : Prop where
  run : ∀ i ≤ N, GrowthRun G B lo hi (S i) (p i) (q i) (A i) (W i) (Z i)
  sub : ∀ i ≤ N, S i ⊆ B
  first : p 0 = q 0
  last : p N = q N
  pos : ∀ i < N, 0 < ω i
  cut : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y ∧ lo s(x, y) = ω i ∧ hi s(x, y) ≤ 2 * ω i

/-- `a` and `a'` are the two ports of part `i`, in one of the two orders. -/
def GrowthPair (p q : ℕ → V) (i : ℕ) (a a' : V) : Prop := (a = p i ∧ a' = q i) ∨ (a = q i ∧ a' = p i)

variable {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A W : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {ω : ℕ → ℝ} {i : ℕ} {a a' b b' c : V} {w ν : Sym2 V → ℝ}
  {Kn : (Sym2 V → ℝ) → Prop} {U : Finset V} {C : (Sym2 V → ℝ) → ℝ}

omit [DecidableEq V] in
theorem GrowthPair.left (h : GrowthPair p q i a a') : a = p i ∨ a = q i := h.imp And.left And.left

omit [DecidableEq V] in
theorem GrowthPair.right (h : GrowthPair p q i a a') : a' = p i ∨ a' = q i := h.symm.imp And.right And.right

omit [DecidableEq V] in
/-- The nearer port of the next part. -/
theorem growth_pick (p q : ℕ → V) (i : ℕ) (x : V) (ν : Sym2 V → ℝ) : ∃ b b', GrowthPair p q i b b' ∧ ν s(x, b) ≤ ν s(x, b') := by
  rcases le_total (ν s(x, p i)) (ν s(x, q i)) with h | h
  · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, h⟩
  · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, h⟩

omit [DecidableEq V] in
/-- The least weight belongs to one of the four links. -/
theorem growthCut_cases (h : GrowthPair p q i a a') (h' : GrowthPair p q (i + 1) b b') (w : Sym2 V → ℝ) :
    growthCut p q i w = w s(a, b) ∨ growthCut p q i w = w s(a, b') ∨ growthCut p q i w = w s(a', b) ∨ growthCut p q i w = w s(a', b') := by
  unfold growthCut
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases min_choice (min (w s(p i, p (i + 1))) (w s(p i, q (i + 1)))) (min (w s(q i, p (i + 1))) (w s(q i, q (i + 1)))) with h | h <;> rw [h] <;>
  first
  | (rcases min_choice (w s(p i, p (i + 1))) (w s(p i, q (i + 1))) with h | h <;> rw [h] <;> simp)
  | (rcases min_choice (w s(q i, p (i + 1))) (w s(q i, q (i + 1))) with h | h <;> rw [h] <;> simp)

omit [DecidableEq V] in
theorem GrowthRow.link (R : GrowthRow G B lo hi N S p q A W Z ω) (hi' : i < N) {x y : V} (hx : x = p i ∨ x = q i) (hy : y = p (i + 1) ∨ y = q (i + 1)) :
    BranchLink G B x y := by
  refine ⟨(R.cut i hi' x y hx hy).1, R.sub i hi'.le ?_, R.sub (i + 1) hi' ?_⟩
  · rcases hx with rfl | rfl
    exacts [(R.run i hi'.le).memp, (R.run i hi'.le).memq]
  · rcases hy with rfl | rfl
    exacts [(R.run _ hi').memp, (R.run _ hi').memq]

omit [DecidableEq V] in
theorem GrowthRow.range (R : GrowthRow G B lo hi N S p q A W Z ω) (hi' : i < N) (hw : GrowthOk G B lo hi w) {x y : V} (hx : x = p i ∨ x = q i)
    (hy : y = p (i + 1) ∨ y = q (i + 1)) : ω i ≤ w s(x, y) ∧ w s(x, y) ≤ 2 * ω i := by
  obtain ⟨-, h1, h2⟩ := R.cut i hi' x y hx hy
  have := hw x y (R.link hi' hx hy)
  exact ⟨h1 ▸ this.1, this.2.trans h2⟩

omit [DecidableEq V] in
theorem GrowthRow.mem (R : GrowthRow G B lo hi N S p q A W Z ω) (hi' : i ≤ N) (h : a = p i ∨ a = q i) : a ∈ B := by
  refine R.sub i hi' ?_
  rcases h with rfl | rfl
  exacts [(R.run i hi').memp, (R.run i hi').memq]

omit [DecidableEq V] in
theorem GrowthRow.walk (R : GrowthRow G B lo hi N S p q A W Z ω) (hi' : i ≤ N) (h : GrowthPair p q i a a') :
    GrowthPlan G B (GrowthOk G B lo hi) a a' (S i) (growthThru (A i) (W i) (Z i)) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [(R.run i hi').thru, (R.run i hi').back]

omit [DecidableEq V] in
theorem GrowthRow.round (R : GrowthRow G B lo hi N S p q A W Z ω) (hi' : i ≤ N) (h : GrowthPair p q i a a') :
    GrowthPlan G B (GrowthOk G B lo hi) a a (S i) (growthLoop (A i) (W i) (Z i)) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [(R.run i hi').loop, (R.run i hi').pool]

omit [DecidableEq V] in
theorem GrowthRow.pair_last (R : GrowthRow G B lo hi N S p q A W Z ω) (h : GrowthPair p q N a a') : a = p N ∧ a' = p N := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨rfl, R.last.symm⟩, ⟨R.last.symm, rfl⟩]

theorem growth_cover {i N : ℕ} (_ : i < N) (S : ℕ → Finset V) {v : V} (hv : v ∈ (Finset.Icc i N).biUnion S) : v ∈ S i ∨ v ∈ (Finset.Icc (i + 1) N).biUnion S := by
  obtain ⟨j, hj, hv⟩ := Finset.mem_biUnion.1 hv
  rw [Finset.mem_Icc] at hj
  rcases hj.1.eq_or_lt with rfl | h'
  · exact Or.inl hv
  · exact Or.inr (Finset.mem_biUnion.2 ⟨j, Finset.mem_Icc.2 ⟨h', hj.2⟩, hv⟩)

/-! ### From end to end -/

/-- **From end to end.**  At its first port `a` of part `i` the robot sees the links ahead.  If one of them is cheap and the part is small against the cut, it makes a round trip
through the part and takes that link; otherwise it goes through the part and takes the best link at the other port. -/
theorem GrowthRow.onward (R : GrowthRow G B lo hi N S p q A W Z ω) : ∀ d i, i + d = N → ∀ a a', GrowthPair p q i a a' →
    GrowthPlan G B (GrowthOk G B lo hi) a (p N) ((Finset.Icc i N).biUnion S) fun w =>
      ∑ j ∈ Finset.Ico i N, (2 * Z j w + 2 * growthCut p q j w - A j / 5000 - ω j / 100) + (2 * Z N w - A N / 5000)
  | 0, i, hd, a, a', h => by
    obtain rfl : i = N := by omega
    obtain ⟨rfl, rfl⟩ := R.pair_last h
    refine (R.walk le_rfl h).mono (fun _ h => h) (by simp) fun w _ => ?_
    have := (R.run i le_rfl).posW
    simp only [growthThru, Finset.Ico_self, Finset.sum_empty]
    linarith
  | d + 1, i, hd, a, a', h => by
    have hN : i < N := by omega
    have w0 := (R.run i hN.le).posW
    have o0 := R.pos i hN
    refine growth_look (R.mem hN.le h.left) fun ν => ?_
    obtain ⟨b, b', hb, hbb⟩ := growth_pick p q (i + 1) a ν
    by_cases hc : 49 * W i < 50 * ω i ∧ ν s(a, b) ≤ 201 / 200 * ω i
    · refine ((R.round hN.le h).mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := (Finset.Icc (i + 1) N).biUnion S) (fun _ => ?_) fun v hv => growth_cover hN S hv
      refine growth_cross (R.link hN h.left hb.left) fun _ => ?_
      refine (R.onward d (i + 1) (by omega) b b' hb).mono (fun _ h => h.1.1.1) subset_rfl fun w hw => ?_
      obtain ⟨⟨⟨hw, hν⟩, -⟩, -⟩ := hw
      rw [Finset.sum_eq_sum_Ico_succ_bot hN]
      have e := hν s(a, b) (Sym2.mem_mk_left a b)
      have z0 : ω i ≤ growthCut p q i w := by
        rcases growthCut_cases h hb w with h1 | h1 | h1 | h1 <;> rw [h1]
        exacts [(R.range hN hw h.left hb.left).1, (R.range hN hw h.left hb.right).1, (R.range hN hw h.right hb.left).1, (R.range hN hw h.right hb.right).1]
      simp only [growthLoop]
      rw [e]
      linarith [hc.1, hc.2]
    · refine ((R.walk hN.le h).mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := (Finset.Icc (i + 1) N).biUnion S) (fun ν' => ?_) fun v hv => growth_cover hN S hv
      obtain ⟨e, e', he, hee⟩ := growth_pick p q (i + 1) a' ν'
      refine growth_cross (R.link hN h.right he.left) fun _ => ?_
      refine (R.onward d (i + 1) (by omega) e e' he).mono (fun _ h => h.1.1.1) subset_rfl fun w hw => ?_
      obtain ⟨⟨⟨hw, hν⟩, hν'⟩, -⟩ := hw
      rw [Finset.sum_eq_sum_Ico_succ_bot hN]
      rw [← hν' _ (Sym2.mem_mk_left a' e), ← hν' _ (Sym2.mem_mk_left a' e')] at hee
      rw [← hν _ (Sym2.mem_mk_left a b), ← hν _ (Sym2.mem_mk_left a b')] at hbb
      rw [← hν _ (Sym2.mem_mk_left a b)] at hc
      have f1 := R.range hN hw h.right he.left
      have f2 := R.range hN hw h.left hb.left
      have key : w s(a', e) ≤ 2 * growthCut p q i w - ω i / 100 + 49 * W i / 5000 := by
        have hz : growthCut p q i w = w s(a, b) ∨ growthCut p q i w = w s(a, b') ∨ w s(a', e) ≤ growthCut p q i w := by
          rcases growthCut_cases h hb w with h1 | h1 | h1 | h1
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1)
          all_goals
            right; right; rw [h1]
            rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact le_rfl | exact hee
        by_cases h9 : 49 * W i < 50 * ω i
        · have h8 : 201 / 200 * ω i < w s(a, b) := by by_contra h; exact hc ⟨h9, not_lt.1 h⟩
          rcases hz with h1 | h1 | h1 <;> linarith
        · rcases hz with h1 | h1 | h1 <;> linarith
      simp only [growthThru]
      linarith

/-! ### Round trips -/

/-- The estimate for the one link that may be hidden on the way back. -/
noncomputable def growthGuess (ω f h : ℝ) : ℝ := min (2 * ω) ((296 / 100 * ω - 135 / 100 * f - 3 / 10 * h) / (35 / 100))

/-- One cut, when the part before it is left out on the way there. -/
theorem growth_skip {ω f h o z : ℝ} (f2 : f ≤ 36 / 25 * ω) (h1 : ω ≤ h) (h2 : h ≤ 2 * ω) (o1 : ω ≤ o) (o2 : o ≤ 2 * ω)
    (hz : f ≤ z ∨ z = h ∨ z = o) (hz' : ω ≤ z) :
    f + (35 / 100 * f + 35 / 100 * growthGuess ω f h + 3 / 10 * h) ≤ 2 * z + 24 / 25 * ω ∧
      f + (35 / 100 * f + 35 / 100 * growthGuess ω f h + 3 / 10 * h) + (o - growthGuess ω f h) ≤ 2 * z + 24 / 25 * ω := by
  have e : 35 / 100 * ((296 / 100 * ω - 135 / 100 * f - 3 / 10 * h) / (35 / 100)) = 296 / 100 * ω - 135 / 100 * f - 3 / 10 * h := by ring
  unfold growthGuess
  generalize (296 / 100 * ω - 135 / 100 * f - 3 / 10 * h) / (35 / 100) = g at e
  rcases min_cases (2 * ω) g with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] <;> refine ⟨by linarith, ?_⟩
  · linarith
  · rcases hz with h | rfl | rfl <;> linarith

/-- One cut, when the part before it is visited on the way there. -/
theorem growth_visit {ω f h o z : ℝ} (f1 : ω ≤ f) (f2 : f ≤ 2 * ω) (h1 : 36 / 25 * ω ≤ h) (h2 : h ≤ 2 * ω) (o1 : 36 / 25 * ω ≤ o) (o2 : o ≤ 2 * ω)
    (hz : f ≤ z ∨ z = h ∨ z = o) : f + (35 / 100 * f + 35 / 100 * o + 3 / 10 * h) ≤ 2 * z + 24 / 25 * ω := by
  rcases hz with h | rfl | rfl <;> linarith

/-- **The way back so far**: three plans from the part where the robot stands to the first node, `RA` and `RC` from the first port `a`, `RB` from the other port `a'`, their
estimates `EA`, `EB`, `EC`, and the budget `T`. -/
structure GrowthPast (G : SimpleGraph V) (B : Finset V) (Kn : (Sym2 V → ℝ) → Prop) (a a' e : V) (U : Finset V) (T : (Sym2 V → ℝ) → ℝ) (EA EB EC : ℝ) : Prop where
  plan : ∃ RA RB RC, GrowthPlan G B Kn a e U RA ∧ GrowthPlan G B Kn a' e U RB ∧ GrowthPlan G B Kn a e U RC ∧ ∀ w, Kn w →
    RA w - EA + (35 / 100 * EA + 35 / 100 * EB + 3 / 10 * EC) ≤ T w ∧ RB w - EB + (35 / 100 * EA + 35 / 100 * EB + 3 / 10 * EC) ≤ T w ∧
      RC w - EC + (35 / 100 * EA + 35 / 100 * EB + 3 / 10 * EC) ≤ T w

omit [DecidableEq V] in
/-- At the last part the robot takes the plan with the least estimate. -/
theorem GrowthPast.home {e : V} {T : (Sym2 V → ℝ) → ℝ} {EA EB EC : ℝ} (P : GrowthPast G B Kn a a e U T EA EB EC) : GrowthPlan G B Kn a e U T := by
  obtain ⟨RA, RB, RC, p1, p2, p3, h⟩ := P.plan
  by_cases h1 : EA ≤ EB ∧ EA ≤ EC
  · exact p1.mono (fun _ h => h) subset_rfl fun w hw => by linarith [(h w hw).1]
  · by_cases h2 : EB ≤ EC
    · refine p2.mono (fun _ h => h) subset_rfl fun w hw => ?_
      have := (h w hw).2.1
      by_cases h3 : EA ≤ EB
      · exact absurd ⟨h3, h3.trans h2⟩ h1
      · linarith
    · refine p3.mono (fun _ h => h) subset_rfl fun w hw => ?_
      have := (h w hw).2.2
      by_cases h3 : EA ≤ EC
      · exact absurd ⟨h3.trans (not_le.1 h2).le, h3⟩ h1
      · linarith

/-- Back over one link, then through the part that was left out. -/
theorem GrowthRow.via (R : GrowthRow G B lo hi N S p q A W Z ω) (hN : i < N) (h : GrowthPair p q i a a') (hb : b = p (i + 1) ∨ b = q (i + 1))
    (hK : ∀ w, Kn w → GrowthOk G B lo hi w) (P : GrowthPlan G B Kn a' c U C) :
    GrowthPlan G B Kn b c (U ∪ S i) fun w => w s(a, b) + growthThru (A i) (W i) (Z i) w + C w := by
  refine growth_cross (R.link hN h.left hb).symm fun _ => ?_
  refine ((R.walk hN.le h).mono (fun _ h => hK _ h.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := U) (fun _ => ?_) fun v hv => (Finset.mem_union.1 hv).symm
  refine P.mono (fun _ h => h.1.1) subset_rfl fun w _ => ?_
  rw [Sym2.eq_swap (a := b)]; linarith

omit [DecidableEq V] in
/-- Back over one link. -/
theorem GrowthRow.over (R : GrowthRow G B lo hi N S p q A W Z ω) (hN : i < N) (h : a = p i ∨ a = q i) (hb : b = p (i + 1) ∨ b = q (i + 1))
    (P : GrowthPlan G B Kn a c U C) : GrowthPlan G B Kn b c U fun w => w s(a, b) + C w := by
  refine growth_cross (R.link hN h hb).symm fun _ => ?_
  refine P.mono (fun _ h => h.1) subset_rfl fun w _ => ?_
  rw [Sym2.eq_swap (a := b)]; linarith

/-- **Forward and back.**  On the way there the robot leaves out a part if a link at its first port `a` is at most `36/25` of the lower end; otherwise it goes through the part. -/
theorem GrowthRow.turn (R : GrowthRow G B lo hi N S p q A W Z ω) : ∀ d i, i + d = N → ∀ a a', GrowthPair p q i a a' → ∀ (Kn : (Sym2 V → ℝ) → Prop) (ν : Sym2 V → ℝ),
    (∀ w, Kn w → GrowthOk G B lo hi w ∧ ∀ e, a ∈ e → w e = ν e) → ∀ (U : Finset V) (T : (Sym2 V → ℝ) → ℝ) (EA EB EC : ℝ), GrowthPast G B Kn a a' c U T EA EB EC →
    GrowthPlan G B Kn a c (U ∪ (Finset.Icc i N).biUnion S) fun w =>
      T w + ∑ j ∈ Finset.Ico i N, (growthThru (A j) (W j) (Z j) w + 2 * growthCut p q j w + 24 / 25 * ω j) + growthThru (A N) (W N) (Z N) w
  | 0, i, hd, a, a', h, Kn, ν, hK, U, T, EA, EB, EC, P => by
    obtain rfl : i = N := by omega
    obtain ⟨rfl, rfl⟩ := R.pair_last h
    refine ((R.walk le_rfl h).mono (fun w hw => (hK w hw).1) subset_rfl fun _ _ => le_rfl).seq (U₂ := U) (fun _ => ?_) fun v hv => by simpa [or_comm] using hv
    refine P.home.mono (fun _ h => h.1) subset_rfl fun w _ => ?_
    simp
  | d + 1, i, hd, a, a', h, Kn, ν, hK, U, T, EA, EB, EC, P => by
    have hN : i < N := by omega
    obtain ⟨RA, RB, RC, p1, p2, p3, hR⟩ := P.plan
    have h' : GrowthPair p q i a' a := h.symm.imp And.symm And.symm
    obtain ⟨b, b', hb, hbb⟩ := growth_pick p q (i + 1) a ν
    by_cases hc : ν s(a, b) ≤ 36 / 25 * ω i
    · refine growth_cross (R.link hN h.left hb.left) fun ν₂ => ?_
      refine (R.turn d (i + 1) (by omega) b b' hb (fun w => Kn w ∧ ∀ e, b ∈ e → w e = ν₂ e) ν₂ (fun w hw => ⟨(hK w hw.1).1, hw.2⟩) (U ∪ S i)
        (fun w => T w + growthThru (A i) (W i) (Z i) w + 2 * growthCut p q i w + 24 / 25 * ω i - w s(a, b))
        (ν s(a, b) + EB) (growthGuess (ω i) (ν s(a, b)) (ν₂ s(a', b)) + EA) (ν₂ s(a', b) + EC)
        ⟨_, _, _, R.via hN h hb.left (fun w hw => (hK w hw.1).1) (p2.mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl),
          R.via hN h' hb.right (fun w hw => (hK w hw.1).1) (p1.mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl),
          R.via hN h' hb.left (fun w hw => (hK w hw.1).1) (p3.mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl), fun w hw => ?_⟩).mono (fun _ h => h) ?_ fun w _ => ?_
      · obtain ⟨hw, hν₂⟩ := hw
        obtain ⟨ho, hν⟩ := hK w hw
        obtain ⟨r1, r2, r3⟩ := hR w hw
        rw [← hν₂ _ (Sym2.mem_mk_right a' b), ← hν _ (Sym2.mem_mk_left a b)]
        rw [← hν _ (Sym2.mem_mk_left a b), ← hν _ (Sym2.mem_mk_left a b')] at hbb
        rw [← hν _ (Sym2.mem_mk_left a b)] at hc
        have f1 := R.range hN ho h.left hb.left
        have f2 := R.range hN ho h.left hb.right
        have f3 := R.range hN ho h.right hb.left
        have f4 := R.range hN ho h.right hb.right
        have hz : (w s(a, b) ≤ growthCut p q i w ∨ growthCut p q i w = w s(a', b) ∨ growthCut p q i w = w s(a', b')) ∧ ω i ≤ growthCut p q i w := by
          rcases growthCut_cases h hb w with h1 | h1 | h1 | h1 <;> rw [h1]
          exacts [⟨Or.inl le_rfl, f1.1⟩, ⟨Or.inl hbb, f2.1⟩, ⟨Or.inr (Or.inl rfl), f3.1⟩, ⟨Or.inr (Or.inr rfl), f4.1⟩]
        obtain ⟨k1, k2⟩ := growth_skip hc f3.1 f3.2 f4.1 f4.2 hz.1 hz.2
        refine ⟨?_, ?_, ?_⟩ <;> linarith
      · intro v hv
        rcases Finset.mem_union.1 hv with hv | hv
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)
        · rcases growth_cover hN S hv with hv | hv
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hv)
          · exact Finset.mem_union_right _ hv
      · rw [Finset.sum_eq_sum_Ico_succ_bot hN]; linarith
    · refine ((R.walk hN.le h).mono (fun w hw => (hK w hw).1) subset_rfl fun _ _ => le_rfl).seq (U₂ := U ∪ (Finset.Icc (i + 1) N).biUnion S) (fun ν₁ => ?_) fun v hv => ?_
      · obtain ⟨e, e', he, hee⟩ := growth_pick p q (i + 1) a' ν₁
        refine growth_cross (R.link hN h.right he.left) fun ν₂ => ?_
        have q1 : ∀ {x : V} {D}, GrowthPlan G B Kn x c U D → GrowthPlan G B (fun w => (Kn w ∧ ∀ e, a' ∈ e → w e = ν₁ e) ∧ ∀ g, e ∈ g → w g = ν₂ g) x c U D :=
          fun h => h.mono (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl
        refine (R.turn d (i + 1) (by omega) e e' he _ ν₂ (fun w hw => ⟨(hK w hw.1.1).1, hw.2⟩) U
          (fun w => T w + 2 * growthCut p q i w + 24 / 25 * ω i - w s(a', e))
          (ν₁ s(a', e) + EB) (ν s(a, e') + EA) (ν s(a, e) + EC)
          ⟨_, _, _, R.over hN h.right he.left (q1 p2), R.over hN h.left he.right (q1 p1), R.over hN h.left he.left (q1 p3), fun w hw => ?_⟩).mono (fun _ h => h) subset_rfl fun w _ => ?_
        · obtain ⟨⟨hw, hν₁⟩, hν₂⟩ := hw
          obtain ⟨ho, hν⟩ := hK w hw
          obtain ⟨r1, r2, r3⟩ := hR w hw
          rw [← hν₁ _ (Sym2.mem_mk_left a' e), ← hν _ (Sym2.mem_mk_left a e), ← hν _ (Sym2.mem_mk_left a e')]
          rw [← hν₁ _ (Sym2.mem_mk_left a' e), ← hν₁ _ (Sym2.mem_mk_left a' e')] at hee
          rw [← hν _ (Sym2.mem_mk_left a b), ← hν _ (Sym2.mem_mk_left a b')] at hbb
          rw [← hν _ (Sym2.mem_mk_left a b)] at hc
          have f1 := R.range hN ho h.right he.left
          have f3 := R.range hN ho h.left he.left
          have f4 := R.range hN ho h.left he.right
          have hd : 36 / 25 * ω i ≤ w s(a, e) ∧ 36 / 25 * ω i ≤ w s(a, e') := by
            rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith
          have hz : w s(a', e) ≤ growthCut p q i w ∨ growthCut p q i w = w s(a, e) ∨ growthCut p q i w = w s(a, e') := by
            rcases growthCut_cases h he w with h1 | h1 | h1 | h1 <;> rw [h1]
            exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl le_rfl, Or.inl hee]
          have k := growth_visit f1.1 f1.2 hd.1 f3.2 hd.2 f4.2 hz
          refine ⟨?_, ?_, ?_⟩ <;> linarith
        · rw [Finset.sum_eq_sum_Ico_succ_bot hN]; linarith
      · rcases Finset.mem_union.1 hv with hv | hv
        · exact Or.inr (Finset.mem_union_left _ hv)
        · exact (growth_cover hN S hv).imp id (Finset.mem_union_right _)

end Row

/-! ## A row is a part again -/

section Join

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ}
  {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A W H : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {ω : ℕ → ℝ}

/-- The nodes of a row. -/
def growthNodes (N : ℕ) (S : ℕ → Finset V) : Finset V := (Finset.range (N + 1)).biUnion S

/-- The lower weight of all cuts in a row. -/
noncomputable def growthAll (N : ℕ) (A ω : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.range (N + 1), A j + ∑ j ∈ Finset.range N, ω j

/-- The offline bound of a row. -/
noncomputable def growthLow (N : ℕ) (p q : ℕ → V) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (w : Sym2 V → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), Z j w + ∑ j ∈ Finset.range N, growthCut p q j w

theorem growth_nodes_Icc (N : ℕ) (S : ℕ → Finset V) : growthNodes N S = (Finset.Icc 0 N).biUnion S := by
  unfold growthNodes; congr 1; ext j; simp

/-- From the first node of a row to the last one. -/
theorem GrowthRow.total (R : GrowthRow G B lo hi N S p q A W Z ω) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p N) (growthNodes N S) (growthThru (growthAll N A ω) (∑ j ∈ Finset.range N, ω j) (growthLow N p q Z)) := by
  refine (R.onward N 0 (by omega) _ _ (Or.inl ⟨rfl, rfl⟩)).mono (fun _ h => h) (growth_nodes_Icc N S).le fun w _ => le_of_eq ?_
  simp only [growthThru, growthAll, growthLow, ← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  ring

/-- **A round trip through a row** costs little more than one way: `4801/5000` of the lower weight of its cuts. -/
theorem GrowthRow.circle (R : GrowthRow G B lo hi N S p q A W Z ω) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) (growthLoop (growthAll N A ω) (∑ j ∈ Finset.range N, ω j) (growthLow N p q Z)) := by
  have hB : p 0 ∈ B := R.mem (Nat.zero_le _) (Or.inl rfl)
  have st : ∀ Kn : (Sym2 V → ℝ) → Prop, GrowthPlan G B Kn (p 0) (p 0) ∅ fun _ => 0 := fun Kn => growth_stay hB (by simp) fun _ _ => le_rfl
  have st' : ∀ Kn : (Sym2 V → ℝ) → Prop, GrowthPlan G B Kn (q 0) (p 0) ∅ fun _ => 0 := fun Kn => by rw [← R.first]; exact st Kn
  refine growth_look hB fun ν => ?_
  refine (R.turn N 0 (by omega) (p 0) (q 0) (Or.inl ⟨rfl, rfl⟩) _ ν (fun w hw => hw) ∅ (fun _ => 0) 0 0 0
    ⟨_, _, _, st _, st' _, st _, fun w _ => by norm_num⟩).mono (fun _ h => h) (by rw [Finset.empty_union]; exact (growth_nodes_Icc N S).le) fun w hw => ?_
  have w0 : ∀ j ∈ Finset.range N, 0 ≤ 49 / 5000 * W j := fun j hj => by
    have := (R.run j (Finset.mem_range.1 hj).le).posW; positivity
  have w1 := (R.run N le_rfl).posW
  have w2 := Finset.sum_nonneg w0
  rw [← Finset.mul_sum] at w2
  simp only [growthThru, growthLoop, growthAll, growthLow, ← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  linarith

omit [DecidableEq V] in
theorem growthCut_le (p q : ℕ → V) {i : ℕ} {x y : V} (hx : x = p i ∨ x = q i) (hy : y = p (i + 1) ∨ y = q (i + 1)) (w : Sym2 V → ℝ) :
    growthCut p q i w ≤ w s(x, y) := by
  unfold growthCut
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

omit [DecidableEq V] in
theorem growthCut_rev (p q : ℕ → V) {i : ℕ} (hi : i < N) (w : Sym2 V → ℝ) :
    growthCut (fun j => q (N - j)) (fun j => p (N - j)) i w = growthCut p q (N - 1 - i) w := by
  have e1 : N - i = N - 1 - i + 1 := by omega
  have e2 : N - (i + 1) = N - 1 - i := by omega
  refine le_antisymm ?_ ?_
  · rcases growthCut_cases (p := p) (q := q) (i := N - 1 - i) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) w with h | h | h | h <;> rw [h, Sym2.eq_swap] <;>
      refine growthCut_le _ _ ?_ ?_ w <;> simp only [e1, e2, true_or, or_true]
  · rcases growthCut_cases (p := fun j => q (N - j)) (q := fun j => p (N - j)) (i := i) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) w with h | h | h | h <;> rw [h, Sym2.eq_swap] <;>
      refine growthCut_le _ _ ?_ ?_ w <;> simp only [e1, e2, true_or, or_true]

omit [DecidableEq V] in
/-- **The row read from the other end.** -/
theorem GrowthRow.rev (R : GrowthRow G B lo hi N S p q A W Z ω) : GrowthRow G B lo hi N (fun j => S (N - j)) (fun j => q (N - j)) (fun j => p (N - j))
    (fun j => A (N - j)) (fun j => W (N - j)) (fun j => Z (N - j)) fun j => ω (N - 1 - j) where
  run i _ := by
    have h := R.run (N - i) (Nat.sub_le _ _)
    exact ⟨h.memq, h.memp, h.posA, h.posW, h.back, h.thru, h.pool, h.loop⟩
  sub i _ := R.sub _ (Nat.sub_le _ _)
  first := by simpa using R.last.symm
  last := by simpa using R.first.symm
  pos i hi := R.pos _ (by omega)
  cut i hi x y hx hy := by
    have e1 : N - i = N - 1 - i + 1 := by omega
    have e2 : N - (i + 1) = N - 1 - i := by omega
    simp only [e1, e2] at hx hy
    have := R.cut (N - 1 - i) (by omega) y x hy.symm hx.symm
    rw [Sym2.eq_swap (a := x)]
    exact ⟨this.1.symm, this.2⟩

theorem growth_sum_rev (N : ℕ) (f : ℕ → ℝ) : ∑ j ∈ Finset.range (N + 1), f (N - j) = ∑ j ∈ Finset.range (N + 1), f j := by
  simpa using Finset.sum_range_reflect f (N + 1)

/-- **A row of parts is a part**, online. -/
theorem GrowthRow.join (R : GrowthRow G B lo hi N S p q A W Z ω) :
    GrowthRun G B lo hi (growthNodes N S) (p 0) (p N) (growthAll N A ω) (∑ j ∈ Finset.range N, ω j) (growthLow N p q Z) := by
  have o0 : 0 ≤ ∑ j ∈ Finset.range N, ω j := Finset.sum_nonneg fun j hj => (R.pos j (Finset.mem_range.1 hj)).le
  have mem : ∀ i ≤ N, p i ∈ growthNodes N S := fun i hi => Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (by omega), (R.run i hi).memp⟩
  have e1 : growthNodes N (fun j => S (N - j)) = growthNodes N S := by
    ext v; simp only [growthNodes, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨fun ⟨j, _, h⟩ => ⟨N - j, by omega, h⟩, fun ⟨j, hj, h⟩ => ⟨N - j, by omega, by rwa [Nat.sub_sub_self (by omega)]⟩⟩
  have e2 : ∑ j ∈ Finset.range N, ω (N - 1 - j) = ∑ j ∈ Finset.range N, ω j := Finset.sum_range_reflect ω N
  have e3 : growthAll N (fun j => A (N - j)) (fun j => ω (N - 1 - j)) = growthAll N A ω := by rw [growthAll, growthAll, growth_sum_rev, e2]
  have e4 : growthLow N (fun j => q (N - j)) (fun j => p (N - j)) (fun j => Z (N - j)) = growthLow N p q Z := by
    funext w
    rw [growthLow, growthLow, growth_sum_rev N fun j => Z j w, ← Finset.sum_range_reflect (fun j => growthCut p q j w) N]
    exact congrArg _ (Finset.sum_congr rfl fun j hj => growthCut_rev p q (Finset.mem_range.1 hj) w)
  have t := R.rev.total
  have c := R.rev.circle
  simp only [e1, e2, e3, e4, Nat.sub_zero, Nat.sub_self, ← R.first, ← R.last] at t c
  exact ⟨mem 0 (Nat.zero_le _), mem N le_rfl, add_nonneg (Finset.sum_nonneg fun j hj => (R.run j (by have := Finset.mem_range.1 hj; omega)).posA) o0, o0, R.total, t, R.circle, c⟩

/-! ## Offline: no walk is cheaper than the sum of the cuts -/

/-- Every part but the first visited one pays for its own cut, or pays more than any cut. -/
theorem growth_charge {N i₀ : ℕ} (h₀ : i₀ ≤ N) {ρ : ℕ → ℕ} {e z : ℕ → ℝ} {H : ℝ} (hz : ∀ j < N, z j ≤ H)
    (h : ∀ i ≤ N, i ≠ i₀ → H ≤ e i ∨ ∃ j < N, z j ≤ e i ∧ ((i = j ∧ ρ (j + 1) < ρ j) ∨ (i = j + 1 ∧ ρ j < ρ (j + 1)))) :
    ∑ j ∈ Finset.range N, z j ≤ ∑ i ∈ (Finset.range (N + 1)).erase i₀, e i := by
  classical
  set X := (Finset.range (N + 1)).erase i₀ with hX
  have hXm : ∀ {i}, i ∈ X → i ≤ N ∧ i ≠ i₀ := fun {i} hi => by
    have := Finset.mem_erase.1 hi; exact ⟨by have := Finset.mem_range.1 this.2; omega, this.1⟩
  have hc : X.card = N := by rw [hX, Finset.card_erase_of_mem (Finset.mem_range.2 (by omega)), Finset.card_range]; rfl
  let P : ℕ → ℕ → Prop := fun i j => j < N ∧ z j ≤ e i ∧ ((i = j ∧ ρ (j + 1) < ρ j) ∨ (i = j + 1 ∧ ρ j < ρ (j + 1)))
  choose! f hf using fun (i : ℕ) (hi : ∃ j, P i j) => hi
  set I := X.filter fun i => ∃ j, P i j with hI
  have hIm : ∀ {i}, i ∈ I → P i (f i) := fun hi => hf _ (Finset.mem_filter.1 hi).2
  have inj : Set.InjOn f I := by
    intro a ha b hb hab
    obtain ⟨-, -, h1⟩ := hIm ha
    obtain ⟨-, -, h2⟩ := hIm hb
    rw [← hab] at h2
    omega
  have sub : I.image f ⊆ Finset.range N := fun j hj => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj; exact Finset.mem_range.2 (hIm hi).1
  have s1 : ∑ j ∈ I.image f, z j ≤ ∑ i ∈ I, e i := by rw [Finset.sum_image inj]; exact Finset.sum_le_sum fun i hi => (hIm hi).2.1
  have s2 : ∑ j ∈ Finset.range N \ I.image f, z j ≤ (Finset.range N \ I.image f).card • H :=
    Finset.sum_le_card_nsmul _ _ _ fun j hj => hz j (Finset.mem_range.1 (Finset.mem_sdiff.1 hj).1)
  have s3 : (X \ I).card • H ≤ ∑ i ∈ X \ I, e i := Finset.card_nsmul_le_sum _ _ _ fun i hi => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
    refine (h i (hXm h1).1 (hXm h1).2).resolve_right fun ⟨j, hj⟩ => h2 (Finset.mem_filter.2 ⟨h1, j, hj⟩)
  have s4 : (Finset.range N \ I.image f).card = (X \ I).card := by
    rw [Finset.card_sdiff_of_subset sub, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_image_of_injOn inj, hc, Finset.card_range]
  rw [← Finset.sum_sdiff sub, ← Finset.sum_sdiff (Finset.filter_subset (fun i => ∃ j, P i j) X)]
  rw [s4] at s2
  linarith

/-- **The offline half of a part.**  `r` is the order of the first visits and `u v` the node from which `v` was reached first.  If all links into the part from outside lead to a port and
weigh at least `H`, then the links of the first visits, but for the first node of the part, weigh at least `Z`. -/
def GrowthOff (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) (H : ℝ) (Z : (Sym2 V → ℝ) → ℝ) : Prop :=
  ∀ w, GrowthOk G B lo hi w → ∀ (r : V → ℕ) (u : V → V) (f : V), Set.InjOn r S → f ∈ S → (∀ v ∈ S, r f ≤ r v) →
    (∀ v ∈ S, v ≠ f → (u v ∈ S ∧ G.Adj (u v) v ∧ r (u v) < r v) ∨ ((v = p ∨ v = q) ∧ H ≤ w s(u v, v))) → Z w ≤ ∑ v ∈ S.erase f, w s(u v, v)

/-- **The layout of a row**: neighbours are joined by all links between their ports, there are no other links between parts, and the links of a cut weigh at least as much as
the outermost cuts of the two parts beside it (`H i` bounds the upper ends of those in part `i`, `H'` those of the row). -/
structure GrowthLayout (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (H ω : ℕ → ℝ) (H' : ℝ) : Prop where
  some : 0 < N
  first : p 0 = q 0
  last : p N = q N
  pos : ∀ i < N, 0 < ω i
  cut : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y ∧ lo s(x, y) = ω i ∧ hi s(x, y) ≤ 2 * ω i ∧ hi s(x, y) ≤ H'
  apart : ∀ i ≤ N, ∀ j ≤ N, i ≠ j → Disjoint (S i) (S j)
  only : ∀ i j, i < j → j ≤ N → ∀ x ∈ S i, ∀ y ∈ S j, G.Adj x y → j = i + 1 ∧ (x = p i ∨ x = q i) ∧ (y = p j ∨ y = q j)
  heavy : ∀ i < N, H i ≤ ω i ∧ H (i + 1) ≤ ω i

theorem growth_sub {i : ℕ} (hi : i ≤ N) (S : ℕ → Finset V) : S i ⊆ growthNodes N S := Finset.subset_biUnion_of_mem S (Finset.mem_range.2 (by omega))

/-- **A row of parts is a part**, offline. -/
theorem GrowthLayout.off (L : GrowthLayout G lo hi N S p q H ω H') (hB : growthNodes N S ⊆ B) (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i)
    (h : ∀ i ≤ N, GrowthOff G B lo hi (S i) (p i) (q i) (H i) (Z i)) : GrowthOff G B lo hi (growthNodes N S) (p 0) (p N) H' (growthLow N p q Z) := by
  intro w hw r u f hr hf hmin hu
  have mem : ∀ {i v}, i ≤ N → v ∈ S i → v ∈ growthNodes N S := fun hi hv => growth_sub hi S hv
  obtain ⟨i₀, h0, hf0⟩ := Finset.mem_biUnion.1 hf
  have h0 : i₀ ≤ N := by have := Finset.mem_range.1 h0; omega
  have port : ∀ {i x}, i ≤ N → (x = p i ∨ x = q i) → x ∈ S i := fun hi hx => by
    rcases hx with rfl | rfl
    exacts [(hm _ hi).1, (hm _ hi).2]
  have link : ∀ {i x y}, i < N → (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → ω i ≤ w s(x, y) ∧ w s(x, y) ≤ H' := fun {i x y} hi hx hy => by
    obtain ⟨h1, h2, -, h4⟩ := L.cut i hi x y hx hy
    have := hw x y ⟨h1, hB (mem hi.le (port hi.le hx)), hB (mem hi (port hi hy))⟩
    exact ⟨h2 ▸ this.1, this.2.trans h4⟩
  have same : ∀ {i j v}, i ≤ N → j ≤ N → v ∈ S i → v ∈ S j → i = j := fun {i j v} hi hj h1 h2 => by
    by_contra hne; exact Finset.disjoint_left.1 (L.apart i hi j hj hne) h1 h2
  -- the first node of every part
  have hψ : ∀ i, ∃ x, i ≤ N → x ∈ S i ∧ ∀ v ∈ S i, r x ≤ r v := fun i => by
    by_cases hi : i ≤ N
    · obtain ⟨x, h1, h2⟩ := Finset.exists_min_image (S i) r ⟨_, (hm i hi).1⟩
      exact ⟨x, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨f, fun h => absurd h hi⟩
  choose ψ hψ using hψ
  have e0 : ψ i₀ = f := hr (mem h0 (hψ _ h0).1) hf (le_antisymm ((hψ _ h0).2 f hf0) (hmin _ (mem h0 (hψ _ h0).1)))
  have ne : ∀ {i v}, i ≤ N → v ∈ S i → v ≠ ψ i → v ≠ f := fun {i v} hi hv hne he => by
    subst he; exact hne (same hi h0 hv hf0 ▸ e0.symm)
  -- a link from another part
  have enter : ∀ {i j v}, i ≤ N → j ≤ N → j ≠ i → v ∈ S i → u v ∈ S j → G.Adj (u v) v → (v = p i ∨ v = q i) ∧ H i ≤ w s(u v, v) ∧
      ∃ c < N, growthCut p q c w ≤ w s(u v, v) ∧ ((i = c ∧ j = c + 1) ∨ (i = c + 1 ∧ j = c)) := fun {i j v} hi hj hne hv huv hadj => by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨rfl, k1, k2⟩ := L.only j i hlt hi _ huv _ hv hadj
      exact ⟨k2, (L.heavy j hi).2.trans (link hi k1 k2).1, j, hi, growthCut_le p q k1 k2 w, Or.inr ⟨rfl, rfl⟩⟩
    · obtain ⟨rfl, k1, k2⟩ := L.only i j hlt hj _ hv _ huv hadj.symm
      rw [Sym2.eq_swap]
      exact ⟨k1, (L.heavy i hj).1.trans (link hj k1 k2).1, i, hj, growthCut_le p q k1 k2 w, Or.inl ⟨rfl, rfl⟩⟩
  have hidx : ∀ {v}, v ∈ growthNodes N S → ∃ j ≤ N, v ∈ S j := fun hv => by
    obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.1 hv
    exact ⟨j, by have := Finset.mem_range.1 hj; omega, h⟩
  have top : ∀ j < N, ω j ≤ H' := fun j hj => (link hj (Or.inl rfl) (Or.inl rfl)).1.trans (link hj (Or.inl rfl) (Or.inl rfl)).2
  -- inside the parts
  have s1 : ∀ i ∈ Finset.range (N + 1), Z i w ≤ ∑ v ∈ (S i).erase (ψ i), w s(u v, v) := fun i hi => by
    have hi : i ≤ N := by have := Finset.mem_range.1 hi; omega
    refine h i hi w hw r u (ψ i) (hr.mono fun v hv => mem hi hv) (hψ i hi).1 (hψ i hi).2 fun v hv hne => ?_
    rcases hu v (mem hi hv) (ne hi hv hne) with ⟨k1, k2, k3⟩ | ⟨k1, k2⟩
    · obtain ⟨j, hj, hj'⟩ := hidx k1
      by_cases hji : j = i
      · exact Or.inl ⟨hji ▸ hj', k2, k3⟩
      · have := enter hi hj hji hv hj' k2
        exact Or.inr ⟨this.1, this.2.1⟩
    · right
      rcases k1 with rfl | rfl
      · obtain rfl := same hi (Nat.zero_le _) hv (hm 0 (Nat.zero_le _)).1
        exact ⟨Or.inl rfl, ((L.heavy 0 L.some).1.trans (top 0 L.some)).trans k2⟩
      · obtain rfl := same hi le_rfl hv (hm N le_rfl).1
        obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by have := L.some; omega⟩
        exact ⟨Or.inl rfl, ((L.heavy n (by omega)).2.trans (top n (by omega))).trans k2⟩
  -- between the parts
  have s2 : ∑ j ∈ Finset.range N, growthCut p q j w ≤ ∑ i ∈ (Finset.range (N + 1)).erase i₀, w s(u (ψ i), ψ i) := by
    refine growth_charge h0 (ρ := fun i => r (ψ i)) (H := H') (fun j hj => (growthCut_le p q (Or.inl rfl) (Or.inl rfl) w).trans (link hj (Or.inl rfl) (Or.inl rfl)).2) fun i hi hne => ?_
    have hv := (hψ i hi).1
    have hnf : ψ i ≠ f := fun he => hne (same hi h0 hv (he ▸ hf0))
    rcases hu _ (mem hi hv) hnf with ⟨k1, k2, k3⟩ | ⟨-, k2⟩
    · obtain ⟨j, hj, hj'⟩ := hidx k1
      have hji : j ≠ i := fun he => absurd ((hψ i hi).2 _ (he ▸ hj')) (not_le.2 k3)
      obtain ⟨-, -, c, c1, c2, c3⟩ := enter hi hj hji hv hj' k2
      have hlt : r (ψ j) < r (ψ i) := ((hψ j hj).2 _ hj').trans_lt k3
      refine Or.inr ⟨c, c1, c2, ?_⟩
      rcases c3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inl ⟨rfl, hlt⟩, Or.inr ⟨rfl, hlt⟩]
    · exact Or.inl k2
  -- together
  have t1 : ∑ v ∈ growthNodes N S, w s(u v, v) = ∑ i ∈ Finset.range (N + 1), ∑ v ∈ S i, w s(u v, v) := by
    refine Finset.sum_biUnion fun i hi j hj hne => L.apart i ?_ j ?_ hne
    · have := Finset.mem_range.1 (Finset.mem_coe.1 hi); omega
    · have := Finset.mem_range.1 (Finset.mem_coe.1 hj); omega
  have t2 : ∑ i ∈ Finset.range (N + 1), ∑ v ∈ S i, w s(u v, v) =
      ∑ i ∈ Finset.range (N + 1), w s(u (ψ i), ψ i) + ∑ i ∈ Finset.range (N + 1), ∑ v ∈ (S i).erase (ψ i), w s(u v, v) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => (Finset.add_sum_erase _ _ (hψ i (by have := Finset.mem_range.1 hi; omega)).1).symm
  have t3 := Finset.add_sum_erase _ (fun v => w s(u v, v)) hf
  have t4 := Finset.add_sum_erase _ (fun i => w s(u (ψ i), ψ i)) (Finset.mem_range.2 (by omega : i₀ < N + 1))
  have t5 := Finset.sum_le_sum s1
  simp only [e0] at t3 t4
  unfold growthLow
  linarith

/-- **The first visits of a walk**: an order `r` of the nodes and for every node but the first one the link by which it was reached.  These links weigh at most the walk. -/
theorem growth_entries {w : Sym2 V → ℝ} (h0 : ∀ a b, BranchLink G B a b → 0 ≤ w s(a, b)) (s : V) : ∀ l : List V, (s :: l).IsChain (BranchLink G B) →
    ∃ (r : V → ℕ) (u : V → V), Set.InjOn r (s :: l).toFinset ∧ (∀ v ∈ s :: l, r s ≤ r v) ∧
      (∀ v ∈ s :: l, v ≠ s → u v ∈ s :: l ∧ BranchLink G B (u v) v ∧ r (u v) < r v) ∧ ∑ v ∈ (s :: l).toFinset.erase s, w s(u v, v) ≤ walkWeight w (s :: l) := by
  intro l
  induction l using List.reverseRecOn with
  | nil => exact fun _ => ⟨fun _ => 0, id, by simp, by simp, by simp, by simp [walkWeight]⟩
  | append_singleton l y ih =>
    intro hc
    rw [← List.cons_append] at hc ⊢
    obtain ⟨c1, -, c2⟩ := List.isChain_append.1 hc
    obtain ⟨r, u, h1, h2, h3, h4⟩ := ih c1
    obtain ⟨x, hx⟩ : ∃ x, (s :: l).getLast? = some x := ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
    have hxy : BranchLink G B x y := c2 x hx y rfl
    have hxm : x ∈ s :: l := List.mem_of_getLast? hx
    have hw : walkWeight w ((s :: l) ++ [y]) = walkWeight w (s :: l) + w s(x, y) := branch_walkWeight_concat w y _ x hx
    by_cases hy : y ∈ s :: l
    · have e : ∀ v, v ∈ (s :: l) ++ [y] ↔ v ∈ s :: l := fun v => by
        rw [List.mem_append, List.mem_singleton]; exact ⟨fun h => h.elim id fun h => h ▸ hy, Or.inl⟩
      have e' : ((s :: l) ++ [y]).toFinset = (s :: l).toFinset := by ext v; rw [List.mem_toFinset, List.mem_toFinset, e]
      refine ⟨r, u, e' ▸ h1, fun v hv => h2 v ((e v).1 hv), fun v hv hs => ?_, ?_⟩
      · have := h3 v ((e v).1 hv) hs; exact ⟨(e _).2 this.1, this.2⟩
      · rw [e', hw]; linarith [h0 x y hxy]
    · obtain ⟨M, hM⟩ : ∃ M, ∀ v ∈ s :: l, r v < M := ⟨(s :: l).toFinset.sup r + 1, fun v hv => Nat.lt_succ_of_le (Finset.le_sup (List.mem_toFinset.2 hv))⟩
      have ny : ∀ {v}, v ∈ s :: l → v ≠ y := fun hv he => hy (he ▸ hv)
      have ys : y ≠ s := fun he => hy (he ▸ List.mem_cons_self ..)
      have e' : ((s :: l) ++ [y]).toFinset = insert y (s :: l).toFinset := by
        ext v; rw [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert, List.mem_toFinset, or_comm]
      have hsr : Function.update r y M s = r s := Function.update_of_ne ys.symm _ _
      refine ⟨Function.update r y M, Function.update u y x, ?_, fun v hv => ?_, fun v hv hs => ?_, ?_⟩
      · rw [e']
        intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_insert, List.mem_toFinset] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · rfl
        · rw [Function.update_self, Function.update_of_ne (ny hb)] at hab; exact absurd (hM b hb) (by omega)
        · rw [Function.update_self, Function.update_of_ne (ny ha)] at hab; exact absurd (hM a ha) (by omega)
        · rw [Function.update_of_ne (ny ha), Function.update_of_ne (ny hb)] at hab
          exact h1 (List.mem_toFinset.2 ha) (List.mem_toFinset.2 hb) hab
      · rw [hsr]
        rcases List.mem_append.1 hv with hv | hv
        · rw [Function.update_of_ne (ny hv)]; exact h2 v hv
        · rw [List.mem_singleton.1 hv, Function.update_self]; exact (hM s (List.mem_cons_self ..)).le
      · rcases List.mem_append.1 hv with hv | hv
        · obtain ⟨k1, k2, k3⟩ := h3 v hv hs
          rw [Function.update_of_ne (ny hv), Function.update_of_ne (ny hv), Function.update_of_ne (ny k1)]
          exact ⟨List.mem_append_left _ k1, k2, k3⟩
        · obtain rfl := List.mem_singleton.1 hv
          rw [Function.update_self, Function.update_self, Function.update_of_ne (ny hxm)]
          exact ⟨List.mem_append_left _ hxm, hxy, hM x hxm⟩
      · rw [e', hw, Finset.erase_insert_of_ne ys, Finset.sum_insert (fun h => hy (List.mem_toFinset.1 (Finset.mem_of_mem_erase h))), Function.update_self]
        have : ∑ v ∈ (s :: l).toFinset.erase s, w s(Function.update u y x v, v) = ∑ v ∈ (s :: l).toFinset.erase s, w s(u v, v) :=
          Finset.sum_congr rfl fun v hv => by rw [Function.update_of_ne (ny (List.mem_toFinset.1 (Finset.mem_of_mem_erase hv)))]
        rw [this]; linarith

/-! ## Nested rows -/

/-- **Nested rows.**  A part is a single node, or a row of parts between two nodes; the parts of one row may be different.  The numbers are the lower weight of all cuts, the
lower weight of the outermost cuts, a bound on the upper ends of the outermost cuts, and the offline bound for given true weights. -/
inductive GrowthPart (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → ℝ → ℝ → ((Sym2 V → ℝ) → ℝ) → Prop
  | node (v : V) : GrowthPart G lo hi {v} v v 0 0 0 fun _ => 0
  | row {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A W H : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {ω : ℕ → ℝ} {H' : ℝ}
      (L : GrowthLayout G lo hi N S p q H ω H') (h : ∀ i, i ≤ N → GrowthPart G lo hi (S i) (p i) (q i) (A i) (W i) (H i) (Z i)) :
      GrowthPart G lo hi (growthNodes N S) (p 0) (p N) (growthAll N A ω) (∑ j ∈ Finset.range N, ω j) H' (growthLow N p q Z)

/-- **What holds for every part**: the plans, the offline bound, and `Z ≤ 2 A`. -/
theorem GrowthPart.main {S : Finset V} {p q : V} {A W H : ℝ} {Z : (Sym2 V → ℝ) → ℝ} (h : GrowthPart G lo hi S p q A W H Z) : S ⊆ B →
    GrowthRun G B lo hi S p q A W Z ∧ GrowthOff G B lo hi S p q H Z ∧ ∀ w, GrowthOk G B lo hi w → Z w ≤ 2 * A := by
  induction h with
  | node v =>
    intro hB
    have hv : v ∈ B := hB (Finset.mem_singleton_self v)
    have st : ∀ C : (Sym2 V → ℝ) → ℝ, (∀ w, 0 ≤ C w) → GrowthPlan G B (GrowthOk G B lo hi) v v {v} C := fun C hC => growth_stay hv (by simp) fun w _ => hC w
    have m := Finset.mem_singleton_self v
    refine ⟨⟨m, m, le_rfl, le_rfl, ?_, ?_, ?_, ?_⟩, fun w _ r u f _ hf _ _ => ?_, fun _ _ => by simp⟩
    any_goals exact st _ fun w => by simp [growthThru, growthLoop]
    rw [Finset.mem_singleton.1 hf]; simp
  | @row N S p q A W H Z ω H' L h ih =>
    intro hB
    have ih := fun i hi => ih i hi ((growth_sub hi S).trans hB)
    have R : GrowthRow G B lo hi N S p q A W Z ω := ⟨fun i hi => (ih i hi).1, fun i hi => (growth_sub hi S).trans hB, L.first, L.last, L.pos,
      fun i hi x y hx hy => ⟨(L.cut i hi x y hx hy).1, (L.cut i hi x y hx hy).2.1, (L.cut i hi x y hx hy).2.2.1⟩⟩
    refine ⟨R.join, L.off hB (fun i hi => ⟨(ih i hi).1.memp, (ih i hi).1.memq⟩) fun i hi => (ih i hi).2.1, fun w hw => ?_⟩
    unfold growthLow growthAll
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun j hj => (ih j (by have := Finset.mem_range.1 hj; omega)).2.2 w hw) (Finset.sum_le_sum fun j hj => ?_)
    exact (growthCut_le p q (Or.inl rfl) (Or.inl rfl) w).trans (R.range (Finset.mem_range.1 hj) hw (Or.inl rfl) (Or.inl rfl)).2

/-- **Nested rows with nodes `S`** from `p` to `q`. -/
def GrowthChain (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) : Prop := ∃ A W H Z, GrowthPart G lo hi S p q A W H Z

/-- **The ratio**: `2 - 1/10000`, for every number of nodes. -/
noncomputable def growthRatio : ℝ := 2 - 1 / 10000

/-- **A plan for nested rows**, from one end to the other. -/
theorem GrowthChain.plan {S : Finset V} {p q : V} (h : GrowthChain G lo hi S p q) (h0 : ∀ a b, BranchLink G S a b → 0 ≤ lo s(a, b)) :
    ∃ W, ModesPlan G (GrowthOk G S lo hi) S p q growthRatio W := by
  obtain ⟨A, W, H, Z, h⟩ := h
  obtain ⟨R, O, hZ⟩ := h.main subset_rfl
  obtain ⟨T, t1, t2⟩ := R.thru
  refine ⟨T, t1, fun w => (t2 w).1.tour (t2 w).2.1, fun w hw P hP => ((t2 w).2.2 hw).trans ?_⟩
  have key : Z w ≤ walkWeight w P := by
    obtain ⟨l, rfl⟩ : ∃ l, P = p :: l := by
      match P, hP.head with
      | x :: l, h => exact ⟨l, by rw [Option.some.inj h]⟩
    have e : (p :: l).toFinset = S := by ext v; rw [List.mem_toFinset]; exact hP.mem v
    obtain ⟨r, u, h1, h2, h3, h4⟩ := growth_entries (G := G) (B := S) (fun a b hab => (h0 a b hab).trans (hw a b hab).1) p l hP.chain
    rw [e] at h1 h4
    refine (O w hw r u p h1 R.memp (fun v hv => h2 v ((hP.mem v).2 hv)) fun v hv hne => Or.inl ?_).trans h4
    obtain ⟨k1, k2, k3⟩ := h3 v ((hP.mem v).2 hv) hne
    exact ⟨(hP.mem _).1 k1, k2.1, k3⟩
  have := hZ w hw
  have := R.posW
  unfold growthThru growthRatio
  linarith

end Join

/-! ## One strategy -/

section Rule

theorem growthRatio_bounds : 1 < growthRatio ∧ growthRatio < 2 := by unfold growthRatio; constructor <;> norm_num

/-- **The instances of this file**: the graph with its announced intervals consists of nested rows from `s` to `t`. -/
def GrowthNested (K : Known) : Prop := GrowthChain K.G K.lo K.hi Finset.univ K.s K.t

/-- A block that is a single link, or consists of nested rows from its entry `g` to its exit `e`. -/
def GrowthBlock (K : Known) (B : Finset (Fin K.n)) (g e : Fin K.n) : Prop :=
  ((∃ a b, K.G.Adj a b ∧ B = {a, b}) ∨ B.card ≤ 1) ∨ GrowthChain K.G K.lo K.hi B g e

theorem growth_plan_block {K : Known} {B : Finset (Fin K.n)} {g e : Fin K.n} (h : GrowthChain K.G K.lo K.hi B g e) :
    ∃ W, ModesPlan K.G (fun w => ∀ e ∈ K.G.edgeSet, K.lo e ≤ w e ∧ w e ≤ K.hi e) B g e growthRatio W := by
  obtain ⟨W, hW⟩ := h.plan fun a b hab => (K.lo_pos _ hab.1).le
  exact ⟨W, hW.online, hW.tour, fun w hw => hW.cost w fun a b hab => hw _ hab.1⟩

/-- A plan for nested rows. -/
theorem growth_global {K : Known} (h : GrowthNested K) : ∃ W, ModesGlobal K growthRatio W := by
  obtain ⟨W, hW⟩ := growth_plan_block h
  have hR : BranchLink K.G Finset.univ = K.G.Adj := by
    funext a b; simp [BranchLink]
  have hM : ∀ T, IsTour K T ↔ ModesTour K.G Finset.univ K.s K.t T := fun T =>
    ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩,
      fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
  exact ⟨W, hW.online, fun w => (hM _).2 (hW.tour w), fun w hw P hP => hW.cost w hw P ((hM P).1 hP)⟩

/-- A plan for trees of such blocks. -/
theorem growth_layout {K : Known} {C : BranchLayout K.n} (hC : BranchTree K C) (h : ∀ j, GrowthBlock K (C.block j) (C.gate j) (C.exit K.s K.t j)) :
    ∃ W, ModesGlobal K growthRatio W := by
  have hβ := growthRatio_bounds.1
  refine modes_compose hC (by linarith) fun j => ?_
  have hg := C.gate_mem j
  have he := hC.exit_mem j
  rcases h j with hs | hl
  · exact chords_small (chords_tour_small hs hg he) hg (by
      rcases hs with ⟨a, b, -, hs⟩ | hs
      · rw [hs]; exact Finset.card_le_two
      · omega) hβ.le fun w hw a b hab => (K.lo_pos _ hab.1).trans_le (hw _ hab.1).1
  · exact growth_plan_block hl

open Classical in
/-- **The rule**: if `ϑ ≥ 2 - 1/10000` and there is a plan with ratio `2 - 1/10000`, follow it; otherwise `nestedRule`. -/
noncomputable def growthRule : Algorithm where
  next K v := if h : growthRatio ≤ K.vartheta ∧ ∃ W, ModesGlobal K growthRatio W then modesFollow K (Classical.choose h.2) v else nestedRule.next K v

variable {I : Instance}

/-- **The rule explores every instance, with ratio at most `ϑ`**, and at most `2 - 1/10000` if there is such a plan. -/
theorem growthRule_of_plan (I : Instance) : Solves growthRule I ∧ ratio growthRule I ≤ I.known.vartheta ∧
    ((∃ W, ModesGlobal I.known growthRatio W) → ratio growthRule I ≤ min I.known.vartheta growthRatio) := by
  by_cases h : growthRatio ≤ I.known.vartheta ∧ ∃ W, ModesGlobal I.known growthRatio W
  · have hW := Classical.choose_spec h.2
    obtain ⟨h1, h2⟩ := modes_follow (A := growthRule) hW.online (hW.tour I.w) fun v => by
      simp only [growthRule]; exact dite_eq_left h
    have h3 : ratio growthRule I ≤ growthRatio :=
      lowTheta_ratio_of_tours (by linarith [growthRatio_bounds.1]) fun P hP => h2.trans (hW.cost I.w I.w_mem P hP)
    exact ⟨h1, h3.trans h.1, fun _ => le_min (h3.trans h.1) h3⟩
  · have hr : run growthRule I = run nestedRule I := lowTheta_run_eq fun v => by
      simp only [growthRule]; exact dite_eq_right h
    have h1 := nestedRule_ratio I
    have h2 : ratio growthRule I ≤ I.known.vartheta := by
      rw [(lowTheta_same hr).2]
      rcases (chords_one_le I.known).eq_or_lt with e | e
      · have := h1.2
        rw [← e, nestedGain_one (nested_two_le I.known)] at this
        rw [← e]; linarith
      · exact (nestedRule_lt I e).le
    refine ⟨(lowTheta_same hr).1.2 h1.1, h2, fun hp => le_min h2 (h2.trans ?_)⟩
    by_contra hlt
    exact h ⟨(not_le.1 hlt).le, hp⟩

/-- **Nested rows, any number of nodes**: ratio at most `2 - 1/10000`. -/
theorem growthRule_nested (h : GrowthNested I.known) : ratio growthRule I ≤ 2 - 1 / 10000 :=
  ((growthRule_of_plan I).2.2 (growth_global h)).trans (min_le_right _ _)

/-- **Trees of blocks**, each a single link or nested rows from its entry to its exit: the same ratio. -/
theorem growthRule_tree {C : BranchLayout I.known.n} (hC : BranchTree I.known C) (h : ∀ j, GrowthBlock I.known (C.block j) (C.gate j) (C.exit I.known.s I.known.t j)) :
    ratio growthRule I ≤ 2 - 1 / 10000 :=
  ((growthRule_of_plan I).2.2 (growth_layout hC h)).trans (min_le_right _ _)

/-- **No family of nested rows proves row E2 at `ϑ = 2`**: a bound that some nested rows force on every strategy is at most `2 - 1/10000`. -/
theorem growth_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, GrowthNested I.known ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 10000 := by
  obtain ⟨I, h1, h2⟩ := h growthRule fun I => (growthRule_of_plan I).1
  exact h2.trans (growthRule_nested h1)

end Rule

/-! ## The instances exist -/

section Copy

variable {V V' : Type} [DecidableEq V] [DecidableEq V']

/-- A copy of nested rows inside another graph. -/
theorem GrowthPart.copy (f : V ↪ V') {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} {S : Finset V} {p q : V} {A W H : ℝ}
    {Z : (Sym2 V → ℝ) → ℝ} (h : GrowthPart G lo hi S p q A W H Z) : (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧
      (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → ∃ Z', GrowthPart G' lo' hi' (S.map f) (f p) (f q) A W H Z' := by
  induction h with
  | node v => exact fun _ => ⟨_, by rw [Finset.map_singleton]; exact .node (f v)⟩
  | @row N S p q A W H Z ω H' L h ih =>
    intro hf
    have sub : ∀ {i x}, i ≤ N → x ∈ S i → x ∈ growthNodes N S := fun hi hx => growth_sub hi S hx
    have hp : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => by
      have := ((h i hi).main (B := S i) subset_rfl).1; exact ⟨this.memp, this.memq⟩
    choose! Z' hZ' using fun i (hi : i ≤ N) => ih i hi fun x hx y hy => hf x (sub hi hx) y (sub hi hy)
    have e : (growthNodes N S).map f = growthNodes N fun i => (S i).map f := by
      ext v; simp only [growthNodes, Finset.mem_map, Finset.mem_biUnion]
      exact ⟨fun ⟨x, ⟨i, hi, hx⟩, hv⟩ => ⟨i, hi, x, hx, hv⟩, fun ⟨i, hi, x, hx, hv⟩ => ⟨x, ⟨i, hi, hx⟩, hv⟩⟩
    rw [e]
    refine ⟨_, GrowthPart.row (p := fun i => f (p i)) (q := fun i => f (q i)) (H := H) (ω := ω) ⟨L.some, congrArg f L.first, congrArg f L.last, L.pos, ?_, ?_, ?_, L.heavy⟩ hZ'⟩
    · intro i hi x y hx hy
      obtain ⟨x, rfl, hx'⟩ : ∃ x', x = f x' ∧ (x' = p i ∨ x' = q i) := by rcases hx with rfl | rfl <;> exact ⟨_, rfl, by simp⟩
      obtain ⟨y, rfl, hy'⟩ : ∃ x', y = f x' ∧ (x' = p (i + 1) ∨ x' = q (i + 1)) := by rcases hy with rfl | rfl <;> exact ⟨_, rfl, by simp⟩
      obtain ⟨c1, c2⟩ := L.cut i hi x y hx' hy'
      have mx : x ∈ S i := by rcases hx' with rfl | rfl; exacts [(hp i hi.le).1, (hp i hi.le).2]
      have my : y ∈ S (i + 1) := by rcases hy' with rfl | rfl; exacts [(hp _ hi).1, (hp _ hi).2]
      obtain ⟨k1, k2⟩ := hf x (sub hi.le mx) y (sub hi my)
      rw [(k2 c1).1, (k2 c1).2]
      exact ⟨k1.2 c1, c2⟩
    · exact fun i hi j hj hij => (Finset.disjoint_map f).2 (L.apart i hi j hj hij)
    · intro i j hij hj x hx y hy hxy
      obtain ⟨x, mx, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨y, my, rfl⟩ := Finset.mem_map.1 hy
      obtain ⟨c1, c2, c3⟩ := L.only i j hij hj x mx y my ((hf x (sub (by omega) mx) y (sub hj my)).1.1 hxy)
      exact ⟨c1, c2.imp (congrArg f) (congrArg f), c3.imp (congrArg f) (congrArg f)⟩

end Copy

/-- **A graph with announced intervals and two ports**, on any finite type. -/
structure GrowthBox where
  V : Type
  fin : Fintype V
  dec : DecidableEq V
  G : SimpleGraph V
  lo : Sym2 V → ℝ
  hi : Sym2 V → ℝ
  port : Bool → V

/-- The box consists of nested rows with outermost upper ends at most `H`, and all intervals are `[ℓ, u]` with `0 < ℓ ≤ u ≤ 2 ℓ`. -/
def GrowthBox.Good (X : GrowthBox) (H : ℝ) : Prop :=
  (∃ A W Z, @GrowthPart X.V X.dec X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) A W H Z) ∧
    (∀ a b, X.G.Adj a b → 0 < X.lo s(a, b) ∧ X.lo s(a, b) ≤ X.hi s(a, b) ∧ X.hi s(a, b) ≤ 2 * X.lo s(a, b)) ∧ X.port false ≠ X.port true

section Join

variable {M : ℕ}

/-- The nodes of a row of boxes: the two ends, and the nodes of the boxes. -/
abbrev GrowthSum (X : Fin M → GrowthBox) : Type := Bool ⊕ (Σ j, (X j).V)

variable {X : Fin M → GrowthBox}

/-- The position in the row. -/
def growthPos : GrowthSum X → ℕ
  | Sum.inl false => 0
  | Sum.inl true => M + 1
  | Sum.inr x => x.1 + 1

/-- The nodes with links to the neighbours in the row: the two ends and the ports of the boxes. -/
def growthDoor : GrowthSum X → Prop
  | Sum.inl _ => True
  | Sum.inr x => ∃ b, x.2 = (X x.1).port b

/-- A number for two nodes of one box, read in the box, and `ω` for all other pairs. -/
noncomputable def growthGlue (g : ∀ j, Sym2 (X j).V → ℝ) (ω : ℝ) : GrowthSum X → GrowthSum X → ℝ
  | Sum.inr ⟨i, x⟩, Sum.inr ⟨j, y⟩ => if h : i = j then g j s(h ▸ x, y) else ω
  | _, _ => ω

theorem growthGlue_symm (g : ∀ j, Sym2 (X j).V → ℝ) (ω : ℝ) (u v : GrowthSum X) : growthGlue g ω u v = growthGlue g ω v u := by
  rcases u with b | ⟨i, x⟩ <;> rcases v with b' | ⟨j, y⟩ <;> try rfl
  by_cases h : i = j
  · subst h; simp [growthGlue, Sym2.eq_swap]
  · simp [growthGlue, h, Ne.symm h]

theorem growthGlue_in (g : ∀ j, Sym2 (X j).V → ℝ) (ω : ℝ) (j : Fin M) (x y : (X j).V) : growthGlue g ω (Sum.inr ⟨j, x⟩) (Sum.inr ⟨j, y⟩) = g j s(x, y) := by
  simp [growthGlue]

theorem growthGlue_out (g : ∀ j, Sym2 (X j).V → ℝ) (ω : ℝ) {u v : GrowthSum X} (h : growthPos u ≠ growthPos v) : growthGlue g ω u v = ω := by
  rcases u with b | ⟨i, x⟩ <;> rcases v with b' | ⟨j, y⟩ <;> try rfl
  have : i ≠ j := fun he => h (by simp [growthPos, he])
  simp [growthGlue, this]

/-- The links of a row of boxes. -/
def growthAdj (X : Fin M → GrowthBox) (u v : GrowthSum X) : Prop := (∃ j x y, u = Sum.inr ⟨j, x⟩ ∧ v = Sum.inr ⟨j, y⟩ ∧ (X j).G.Adj x y) ∨
  (growthDoor u ∧ growthDoor v ∧ (growthPos u + 1 = growthPos v ∨ growthPos v + 1 = growthPos u))

/-- **A row of boxes** between two new nodes: neighbours are joined by all links between their ports, with the interval `[ω, 2 ω]`. -/
noncomputable def growthRow (X : Fin M → GrowthBox) (ω : ℝ) : GrowthBox where
  V := GrowthSum X
  fin := by have := fun j => (X j).fin; infer_instance
  dec := by have := fun j => (X j).dec; infer_instance
  G :=
    { Adj := growthAdj X
      symm := ⟨by
        rintro u v (⟨j, x, y, h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        exacts [Or.inl ⟨j, y, x, h2, h1, h3.symm⟩, Or.inr ⟨h2, h1, h3.symm⟩]⟩
      loopless := ⟨by
        rintro u (⟨j, x, y, rfl, h2, h3⟩ | ⟨-, -, h3⟩)
        · obtain rfl : x = y := by simpa using h2
          exact (X j).G.loopless.irrefl _ h3
        · omega⟩ }
  lo := Sym2.lift ⟨growthGlue (fun j => (X j).lo) ω, growthGlue_symm _ _⟩
  hi := Sym2.lift ⟨growthGlue (fun j => (X j).hi) (2 * ω), growthGlue_symm _ _⟩
  port := Sum.inl

/-- A row of good boxes consists of nested rows. -/
theorem growth_row_part [Fintype (GrowthSum X)] [DecidableEq (GrowthSum X)] {H : Fin M → ℝ} (h : ∀ j, (X j).Good (H j)) {ω : ℝ} (h0 : 0 < ω) (hH : ∀ j, H j ≤ ω)
    {g : SimpleGraph (GrowthSum X)} {l u' : Sym2 (GrowthSum X) → ℝ} (adj : ∀ u v, g.Adj u v ↔ growthAdj X u v)
    (elo : ∀ u v, l s(u, v) = growthGlue (fun j => (X j).lo) ω u v) (ehi : ∀ u v, u' s(u, v) = growthGlue (fun j => (X j).hi) (2 * ω) u v) :
    ∃ A W Z, GrowthPart g l u' Finset.univ (Sum.inl false) (Sum.inl true) A W (2 * ω) Z := by
  -- the nodes and the ports by position
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Finset (GrowthSum X), ∀ i u, u ∈ S i ↔ growthPos (X := X) u = i :=
    ⟨fun i => Finset.univ.filter fun u : GrowthSum X => growthPos (X := X) u = i, fun i u => by simp⟩
  obtain ⟨d, hd⟩ : ∃ d : Bool → ℕ → GrowthSum X, ∀ b i, d b i = if i = 0 then Sum.inl false else if h : i - 1 < M then Sum.inr ⟨⟨i - 1, h⟩, (X _).port b⟩ else Sum.inl true :=
    ⟨_, fun _ _ => rfl⟩
  have d0 : ∀ b, d b 0 = Sum.inl false := fun b => by rw [hd]; rfl
  have d1 : ∀ b (j : Fin M), d b (j + 1) = Sum.inr ⟨j, (X j).port b⟩ := fun b j => by rw [hd]; simp
  have d2 : ∀ b, d b (M + 1) = Sum.inl true := fun b => by rw [hd]; simp
  have split : ∀ i ≤ M + 1, i = 0 ∨ i = M + 1 ∨ ∃ j : Fin M, i = j + 1 := fun i hi => by
    rcases Nat.eq_zero_or_pos i with h | h
    · exact Or.inl h
    · by_cases hm : i = M + 1
      · exact Or.inr (Or.inl hm)
      · exact Or.inr (Or.inr ⟨⟨i - 1, by omega⟩, by simp; omega⟩)
  have dpos : ∀ b, ∀ i ≤ M + 1, growthPos (d b i) = i ∧ growthDoor (d b i) := fun b i hi => by
    rcases split i hi with rfl | rfl | ⟨j, rfl⟩
    · rw [d0]; exact ⟨rfl, trivial⟩
    · rw [d2]; exact ⟨rfl, trivial⟩
    · rw [d1]; exact ⟨rfl, b, rfl⟩
  have door : ∀ u : GrowthSum X, growthDoor u → u = d false (growthPos u) ∨ u = d true (growthPos u) := by
    rintro ((_ | _) | ⟨j, x⟩) hu
    · exact Or.inl (d0 _).symm
    · exact Or.inl (d2 _).symm
    · obtain ⟨b, rfl⟩ : ∃ b, x = (X j).port b := hu
      have := d1 b j
      cases b
      exacts [Or.inl this.symm, Or.inr this.symm]
  have parts : ∀ i, ∃ a w h z, i ≤ M + 1 → GrowthPart g l u' (S i)
      (d false i) (d true i) a w h z ∧ h ≤ ω := fun i => by
    by_cases hi : i ≤ M + 1
    · rcases split i hi with rfl | rfl | ⟨j, rfl⟩
      · refine ⟨0, 0, 0, fun _ => 0, fun _ => ⟨?_, h0.le⟩⟩
        have e : S 0 = {Sum.inl false} := by
          ext u; rw [hS]; rcases u with (_ | _) | ⟨j, x⟩ <;> simp [growthPos]
        rw [e, d0, d0]; exact .node _
      · refine ⟨0, 0, 0, fun _ => 0, fun _ => ⟨?_, h0.le⟩⟩
        have e : S (M + 1) = {Sum.inl true} := by
          ext u; rw [hS]; rcases u with (_ | _) | ⟨j, x⟩ <;> simp [growthPos]; exact fun h => absurd h (Nat.ne_of_lt j.isLt)
        rw [e, d2, d2]; exact .node _
      · obtain ⟨⟨a, w, z, hP⟩, -, -⟩ := h j
        let fj := (X j).fin
        let dj := (X j).dec
        let f : (X j).V ↪ GrowthSum X := ⟨fun x => Sum.inr ⟨j, x⟩, fun x y h => by simpa using h⟩
        obtain ⟨z', hz'⟩ := hP.copy f (G' := g) (lo' := l) (hi' := u') fun x _ y _ => by
          refine ⟨⟨fun hh => ?_, fun hh => (adj _ _).2 (Or.inl ⟨j, x, y, rfl, rfl, hh⟩)⟩, fun _ => ⟨(elo _ _).trans (growthGlue_in _ _ j x y), (ehi _ _).trans (growthGlue_in _ _ j x y)⟩⟩
          rcases (adj _ _).1 hh with ⟨j', x', y', e1, e2, e3⟩ | ⟨-, -, e3⟩
          · have e1 : (⟨j, x⟩ : Σ j, (X j).V) = ⟨j', x'⟩ := Sum.inr.inj e1
            have e2 : (⟨j, y⟩ : Σ j, (X j).V) = ⟨j', y'⟩ := Sum.inr.inj e2
            cases e1; cases e2; exact e3
          · have : growthPos (f x) = growthPos (f y) := rfl
            omega
        refine ⟨a, w, H j, z', fun _ => ⟨?_, hH j⟩⟩
        have e : S (j + 1) = Finset.univ.map f := by
          ext u
          simp only [hS, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · rcases u with (_ | _) | ⟨j', x⟩ <;> intro hu
            · exact absurd hu (by simp [growthPos])
            · exact absurd hu (by have := j.isLt; simp only [growthPos]; omega)
            · obtain rfl : j' = j := Fin.ext (by simpa [growthPos] using hu)
              exact ⟨x, rfl⟩
          · rintro ⟨x, rfl⟩; rfl
        rw [e, d1, d1]; exact hz'
    · exact ⟨0, 0, 0, fun _ => 0, fun h => absurd h hi⟩
  choose a w h' z hP using parts
  have all : growthNodes (M + 1) S = Finset.univ := by
    ext u
    simp only [growthNodes, Finset.mem_biUnion, Finset.mem_range, hS, Finset.mem_univ, exists_eq_right', iff_true]
    rcases u with (_ | _) | ⟨j, x⟩ <;> simp only [growthPos] <;> omega
  have L : GrowthLayout g l u' (M + 1) S (d false) (d true) h'
      (fun _ => ω) (2 * ω) := by
    refine ⟨Nat.succ_pos _, by rw [d0, d0], by rw [d2, d2], fun _ _ => h0, fun i hi x y hx hy => ?_, fun i _ j _ hij => ?_, fun i j hij hj x hx y hy hxy => ?_,
      fun i hi => ⟨(hP i hi.le).2, (hP (i + 1) hi).2⟩⟩
    · have px : growthPos x = i ∧ growthDoor x := by rcases hx with rfl | rfl <;> exact dpos _ i hi.le
      have py : growthPos y = i + 1 ∧ growthDoor y := by rcases hy with rfl | rfl <;> exact dpos _ (i + 1) hi
      have ne : growthPos x ≠ growthPos y := by omega
      refine ⟨(adj _ _).2 (Or.inr ⟨px.2, py.2, Or.inl (by omega)⟩), (elo _ _).trans (growthGlue_out _ _ ne), ((ehi _ _).trans (growthGlue_out _ _ ne)).le, ((ehi _ _).trans (growthGlue_out _ _ ne)).le⟩
    · refine Finset.disjoint_left.2 fun u h1 h2 => hij ?_
      exact ((hS _ _).1 h1).symm.trans ((hS _ _).1 h2)
    · have hx := (hS _ _).1 hx
      have hy := (hS _ _).1 hy
      rcases (adj _ _).1 hxy with ⟨j', x', y', rfl, rfl, -⟩ | ⟨k1, k2, k3⟩
      · have : growthPos (X := X) (Sum.inr ⟨j', x'⟩) = growthPos (X := X) (Sum.inr ⟨j', y'⟩) := rfl
        omega
      · have e : j = i + 1 := by omega
        have k1 := door x k1
        have k2 := door y k2
        rw [hx] at k1; rw [hy] at k2
        exact ⟨e, k1, k2⟩
  have := GrowthPart.row L fun i hi => (hP i hi).1
  rw [all, d0, d2] at this
  exact ⟨_, _, _, this⟩

/-- **A row of good boxes is good**, if its links weigh at least as much as the outermost upper ends of the boxes. -/
theorem growthRow_good {H : Fin M → ℝ} (h : ∀ j, (X j).Good (H j)) {ω : ℝ} (h0 : 0 < ω) (hH : ∀ j, H j ≤ ω) : (growthRow X ω).Good (2 * ω) := by
  refine ⟨@growth_row_part M X (growthRow X ω).fin (growthRow X ω).dec H h ω h0 hH _ _ _ (fun _ _ => Iff.rfl) (fun _ _ => rfl) fun _ _ => rfl, fun u v huv => ?_, fun h => by cases h⟩
  show 0 < growthGlue (fun j => (X j).lo) ω u v ∧ growthGlue (fun j => (X j).lo) ω u v ≤ growthGlue (fun j => (X j).hi) (2 * ω) u v ∧
    growthGlue (fun j => (X j).hi) (2 * ω) u v ≤ 2 * growthGlue (fun j => (X j).lo) ω u v
  rcases (show growthAdj X u v from huv) with ⟨j, x, y, rfl, rfl, hxy⟩ | ⟨-, -, hh⟩
  · rw [growthGlue_in, growthGlue_in]; exact (h j).2.1 x y hxy
  · have ne : growthPos u ≠ growthPos v := by omega
    rw [growthGlue_out _ _ ne, growthGlue_out _ _ ne]
    exact ⟨h0, by linarith, le_rfl⟩

end Join

/-- **Depth `0`**: one link of weight `1`, as in `EstimatesLower.baseGadget`. -/
def growthBase : GrowthBox where
  V := Bool
  fin := inferInstance
  dec := inferInstance
  G := ⊤
  lo _ := 1
  hi _ := 1
  port := id

theorem growthBase_good : growthBase.Good 1 := by
  refine ⟨?_, fun _ _ _ => ⟨one_pos, le_rfl, by show (1 : ℝ) ≤ 2 * 1; norm_num⟩, Bool.false_ne_true⟩
  let c : ℕ → Bool := fun i => decide (i = 1)
  have L : GrowthLayout (⊤ : SimpleGraph Bool) (fun _ => 1) (fun _ => 1) 1 (fun i => {c i}) c c (fun _ => 0) (fun _ => 1) 1 := by
    refine ⟨Nat.one_pos, rfl, rfl, fun _ _ => one_pos, fun i hi x y hx hy => ?_, fun i hi j hj hij => ?_, fun i j hij hj x hx y hy _ => ?_, fun _ _ => ⟨zero_le_one, zero_le_one⟩⟩
    · obtain rfl : i = 0 := by omega
      obtain rfl : x = false := by simpa [c] using hx
      obtain rfl : y = true := by simpa [c] using hy
      exact ⟨by simp, rfl, by norm_num, le_rfl⟩
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
      · simp [c]
      · simp [c]
    · exact ⟨by omega, Or.inl (Finset.mem_singleton.1 hx), Or.inl (Finset.mem_singleton.1 hy)⟩
  have h := GrowthPart.row (Z := fun _ _ => 0) (A := fun _ => 0) (W := fun _ => 0) L fun i _ => .node (c i)
  have e : growthNodes 1 (fun i => ({c i} : Finset Bool)) = Finset.univ := by decide
  rw [e] at h
  exact ⟨_, _, _, h⟩

/-- **The chain of levels of depth `n`** with `k` components in every level, as in `EstimatesLower` and `EstimatesLevels`: the links of level `m + 1` have the lower end `k ^ m`. -/
noncomputable def growthLevels (k : ℕ) : ℕ → GrowthBox
  | 0 => growthBase
  | n + 1 => growthRow (fun _ : Fin k => growthLevels k n) ((k : ℝ) ^ n)

/-- A bound for the outermost upper ends of a chain of levels. -/
noncomputable def growthTop (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => 2 * (k : ℝ) ^ n

theorem growthTop_le {k : ℕ} (hk : 2 ≤ k) : ∀ n, growthTop k n ≤ (k : ℝ) ^ n
  | 0 => by simp [growthTop]
  | n + 1 => by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h := pow_pos (by linarith : (0 : ℝ) < k) n
    simp only [growthTop]; rw [pow_succ]; nlinarith

/-- **Chains of levels of every depth are nested rows.** -/
theorem growthLevels_good {k : ℕ} (hk : 2 ≤ k) : ∀ n, (growthLevels k n).Good (growthTop k n)
  | 0 => growthBase_good
  | n + 1 => growthRow_good (fun _ => growthLevels_good hk n) (pow_pos (by exact_mod_cast (by omega : 0 < k)) n) fun _ => growthTop_le hk n

/-- The links of one level are those of `EstimatesLower.SAdj`, the graph of the lower bounds with levels. -/
theorem growthRow_sadj {k : ℕ} (X : GrowthBox) (ω : ℝ) (u v : Bool ⊕ (Σ _ : Fin k, X.V)) : (growthRow (fun _ : Fin k => X) ω).G.Adj u v ↔
    EstimatesLower.SAdj X.G.Adj X.port (u.map id fun x => (x.1, x.2)) (v.map id fun x => (x.1, x.2)) := by
  have hp : ∀ u : Bool ⊕ (Σ _ : Fin k, X.V), growthPos (X := fun _ : Fin k => X) u = EstimatesLower.pos (u.map id fun x => (x.1, x.2)) := by
    rintro ((_ | _) | ⟨j, x⟩) <;> rfl
  have hd : ∀ u : Bool ⊕ (Σ _ : Fin k, X.V), growthDoor (X := fun _ : Fin k => X) u ↔ EstimatesLower.isPort X.port (u.map id fun x => (x.1, x.2)) := by
    rintro ((_ | _) | ⟨j, x⟩) <;> rfl
  show growthAdj (fun _ : Fin k => X) u v ↔ _
  unfold growthAdj EstimatesLower.SAdj
  rw [hd, hd, hp, hp]
  refine or_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨j, x, y, rfl, rfl, h⟩; exact ⟨j, x, y, rfl, rfl, h⟩
  · rintro ⟨j, x, y, h1, h2, h3⟩
    rcases u with b | ⟨i, x'⟩ <;> rcases v with b' | ⟨i', y'⟩ <;> simp at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨_, _, _, rfl, rfl, h3⟩

/-- **From a box to an instance of the model** with the same graph and intervals, up to the names of the nodes. -/
theorem GrowthBox.Good.known {X : GrowthBox} {H : ℝ} (h : X.Good H) : ∃ K : Known, GrowthNested K ∧ K.n = @Fintype.card X.V X.fin ∧ K.vartheta ≤ 2 ∧
    ((∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b)) → K.vartheta = 2) ∧
      ∃ e : X.V ≃ Fin K.n, (∀ a b, K.G.Adj (e a) (e b) ↔ X.G.Adj a b) ∧ (∀ a b, K.lo s(e a, e b) = X.lo s(a, b) ∧ K.hi s(e a, e b) = X.hi s(a, b)) ∧
        K.s = e (X.port false) ∧ K.t = e (X.port true) := by
  obtain ⟨⟨A, W, Z, hP⟩, hX, hne⟩ := h
  let fX := X.fin
  let dX := X.dec
  let e : X.V ≃ Fin (Fintype.card X.V) := Fintype.equivFin X.V
  let G' : SimpleGraph (Fin (Fintype.card X.V)) := X.G.comap e.symm
  let lo' : Sym2 (Fin (Fintype.card X.V)) → ℝ := fun E => X.lo (E.map e.symm)
  let hi' : Sym2 (Fin (Fintype.card X.V)) → ℝ := fun E => X.hi (E.map e.symm)
  have hG : ∀ a b, G'.Adj (e a) (e b) ↔ X.G.Adj a b := fun a b => by simp [G']
  have hl : ∀ a b, lo' s(e a, e b) = X.lo s(a, b) ∧ hi' s(e a, e b) = X.hi s(a, b) := fun a b => by simp [lo', hi']
  obtain ⟨Z', hZ'⟩ := hP.copy e.toEmbedding (G' := G') (lo' := lo') (hi' := hi') fun x _ y _ => ⟨hG x y, fun _ => hl x y⟩
  have hN : GrowthChain G' lo' hi' Finset.univ (e (X.port false)) (e (X.port true)) := ⟨A, W, H, Z', by simpa using hZ'⟩
  have hE : ∀ E ∈ G'.edgeSet, 0 < lo' E ∧ lo' E ≤ hi' E ∧ hi' E ≤ 2 * lo' E := fun E hE => by
    induction E using Sym2.ind with
    | _ a b => exact hX (e.symm a) (e.symm b) hE
  obtain ⟨T, hT⟩ := hN.plan fun a b hab => (hE s(a, b) hab.1).1.le
  have hT := hT.tour fun _ => 0
  have hconn : G'.Connected := by
    have hr : ∀ v, G'.Reachable (e (X.port false)) v := fun v => by
      match hl' : T fun _ => 0, hT with
      | [], hT => simpa using hT.head
      | x :: l, hT =>
        obtain rfl : x = e (X.port false) := by simpa using hT.head
        exact EstimatesLower.reachable_of_chain l _ (hT.chain.imp fun _ _ h => h.1) v ((hT.mem v).2 (Finset.mem_univ v))
    have : Nonempty (Fin (Fintype.card X.V)) := ⟨e (X.port false)⟩
    exact ⟨fun u v => (hr u).symm.trans (hr v)⟩
  let K : Known :=
    { n := Fintype.card X.V
      G := G'
      connected := hconn
      lo := lo'
      hi := hi'
      lo_pos := fun E h => (hE E h).1
      lo_le_hi := fun E h => (hE E h).2.1
      s := e (X.port false)
      t := e (X.port true)
      s_ne_t := fun h => hne (e.injective h) }
  have k2 : K.vartheta ≤ 2 := by
    have : Nontrivial (Fin K.n) := ⟨⟨K.s, K.t, K.s_ne_t⟩⟩
    obtain ⟨b, hb⟩ := K.connected.preconnected.exists_adj_of_nontrivial K.s
    have : Nonempty K.G.edgeSet := ⟨⟨s(K.s, b), hb⟩⟩
    exact ciSup_le fun E => (div_le_iff₀ (hE E.1 E.2).1).2 (hE E.1 E.2).2.2
  refine ⟨K, hN, rfl, k2, fun ⟨a, b, h1, h2⟩ => le_antisymm k2 ?_, e, hG, hl, rfl, rfl⟩
  have h3 : s(e a, e b) ∈ K.G.edgeSet := (hG a b).2 h1
  have h4 := hi_le_vartheta_mul K h3
  have h5 := (hE _ h3).1
  rw [show K.hi s(e a, e b) = 2 * K.lo s(e a, e b) from ((hl a b).2.trans h2).trans (congrArg _ (hl a b).1.symm)] at h4
  exact le_of_mul_le_mul_right h4 h5

/-- **Chains of levels of any depths side by side**: for all depths `d j` of the components `j < m` there is an instance with `ϑ = 2` and at least `m + 2` nodes that consists of a
row of these chains of levels (`d j = n` for all `j`, with `m = k` and `ω = k ^ n`, is the chain of levels of depth `n + 1`), and for all true weights the ratio of `growthRule` is at most `2 - 1/10000`. -/
theorem growth_family {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (d : Fin m → ℕ) {ω : ℝ} (h0 : 0 < ω) (hd : ∀ j, growthTop k (d j) ≤ ω) : ∃ K : Known, K.vartheta = 2 ∧ m + 2 ≤ K.n ∧
    (∃ e : (growthRow (fun j => growthLevels k (d j)) ω).V ≃ Fin K.n, (∀ a b, K.G.Adj (e a) (e b) ↔ (growthRow (fun j => growthLevels k (d j)) ω).G.Adj a b) ∧
      ∀ a b, K.lo s(e a, e b) = (growthRow (fun j => growthLevels k (d j)) ω).lo s(a, b) ∧ K.hi s(e a, e b) = (growthRow (fun j => growthLevels k (d j)) ω).hi s(a, b)) ∧
    GrowthNested K ∧ ∀ I : Instance, I.known = K → ratio growthRule I ≤ 2 - 1 / 10000 := by
  obtain ⟨K, h1, h2, -, h3, e, h4, h5, -, -⟩ := (growthRow_good (fun j => growthLevels_good hk (d j)) h0 hd).known
  refine ⟨K, h3 ?_, ?_, ⟨e, h4, h5⟩, h1, fun I hI => growthRule_nested (hI ▸ h1)⟩
  · -- a link at the first node
    obtain ⟨v, hv1, hv2⟩ : ∃ v : GrowthSum fun j => growthLevels k (d j), growthPos v = 1 ∧ growthDoor v := by
      by_cases hm : 0 < m
      · exact ⟨Sum.inr ⟨⟨0, hm⟩, (growthLevels k (d ⟨0, hm⟩)).port false⟩, rfl, false, rfl⟩
      · exact ⟨Sum.inl true, by simp only [growthPos]; omega, trivial⟩
    have ne : growthPos (X := fun j => growthLevels k (d j)) (Sum.inl false) ≠ growthPos v := by rw [hv1]; exact Nat.zero_ne_one
    exact ⟨Sum.inl false, v, Or.inr ⟨trivial, hv2, Or.inl hv1.symm⟩, by
      show growthGlue (fun j => (growthLevels k (d j)).hi) (2 * ω) (Sum.inl false) v = 2 * growthGlue (fun j => (growthLevels k (d j)).lo) ω (Sum.inl false) v
      rw [growthGlue_out _ _ ne, growthGlue_out _ _ ne]⟩
  · rw [h2]
    let fR := (growthRow (fun j => growthLevels k (d j)) ω).fin
    let f : Bool ⊕ Fin m → (growthRow (fun j => growthLevels k (d j)) ω).V := Sum.map id fun j => ⟨j, (growthLevels k (d j)).port false⟩
    have hf : Function.Injective f := Function.injective_id.sumMap fun a b h => congrArg Sigma.fst h
    have := Fintype.card_le_of_injective f hf
    simpa [add_comm] using this

/-- An instance of every depth: a row of `n` chains of levels of depth `n` with `k = 2` (for `n = 2` the chain of levels of depth `3`).  It exists, and the theorem applies to it. -/
theorem growth_nonvacuous (n : ℕ) : ∃ K : Known, K.vartheta = 2 ∧ n + 2 ≤ K.n ∧ GrowthNested K ∧ ∀ I : Instance, I.known = K → ratio growthRule I ≤ 2 - 1 / 10000 := by
  obtain ⟨K, h1, h2, -, h3, h4⟩ := growth_family le_rfl (fun _ : Fin n => n) (pow_pos two_pos n) fun _ => by exact_mod_cast growthTop_le (k := 2) le_rfl n
  exact ⟨K, h1, h2, h3, h4⟩

end MobilityMatters.Survey.OnlineExploration.EstimatesGrowth
