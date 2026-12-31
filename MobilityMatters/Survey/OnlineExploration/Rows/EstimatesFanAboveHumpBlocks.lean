module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveHumpOddBoth
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with rungs `2 ^ min(j, n - j)`: the columns far from the middle cost little, for all `n` at once; one constant for all `n ≥ 3` if only side links far from the middle are short

Hub task #8132 (continues `EstimatesFanAboveHumpShortBoth`, #8117), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**
**Item (1) of the task** (an argument uniform in `n`, with a block lemma) **is proved** (Results 1 and 2).
**Item (2)** (side links at least a quarter of their size) **is not proved.**  It is reduced to the two lengths `n = 36` and `n = 37` for all `n ≥ 36` (Result 3); these two, and `3 ≤ n ≤ 35`, are open.
**Item (3)** (side links of any length) **is proved for all `n ≥ 3` except the case `FanAboveHumpBlocksLeft`**: a side link of one of the at most `29` middle gaps is shorter than `4 ϑ / 15` of its size (Result 4).

## Results

A ladder (`RungsLadder`) has the columns `0, …, n`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  The size of column `i` and of gap `i` is `2 ^ min(i, n - i)`.  Rungs have their size as lower end, side links a lower end `e a j` in `(0, size]`; upper ends are `ϑ` times the lower ends.  "Any length" means any such `e a j`.

1. **The block lemma** (`fanAboveHumpBlocks_plan`), for any ladder and any weights `≥ 0`: cut out the window of the columns `L, …, L + N`, `N ≥ 1`.  If there are plans with ratio `ρ` for the window, for all its pairs, then there is one for the whole ladder and any `s ≠ t`, wherever `s` and `t` lie.
   The columns outside add at most `(2 ρ + 3) · Out`, where `Out` (`fanAboveHumpBlocksOut`) is the price of the two round trips from the window to the ends of the ladder.  If this is at most `δ` times each tour, the ratio is `ρ + δ`.
2. **Long ladders** (`fanAboveHumpBlocks_long`): with the sizes above and a window of `2 k` or `2 k + 1` middle gaps, `Out ≤ 9 ϑ 2 ^ L` (`fanAboveHumpBlocks_short`), and each tour pays at least `κ 2 ^ (L + k - 1)` if the side links in the window are at least `κ` times their size.  So `128 ϑ ≤ δ κ 2 ^ k` is enough, for every `n ≥ 2 k`.  Side links outside the window have any length.
3. **Two lengths decide** (`fanAboveHumpBlocks_two_lengths`): a constant `ρ ≤ 2` for all ladders with `2 k` and `2 k + 1` gaps and side links at least `κ` times their size gives `ρ + δ` for all `n ≥ 2 k`.  For item (2) (`fanAboveHumpBlocks_quarter`): `198/100` for `n = 36, 37` gives `199/100` for all `n ≥ 36`.  Its two hypotheses are not proved.
4. **Unconditional** (`fanAboveHumpBlocks_middle`): every `n ≥ 3`, all pairs `s ≠ t`, `1 ≤ ϑ ≤ 15/4`, not `FanAboveHumpBlocksLeft`: ratio at most `199/100`.  For `n < 30` all gaps are middle gaps.
   `fanAboveHumpBlocks_full` is the case without short links: all side links at least `4 ϑ / 15` of their size, ratio `39/20` (`199/100` for `n = 3`).  For `ϑ = 3` this is `4/5` of the size, for `ϑ = 15/4` it is the full size.
   What is left lies in what was open before (`fanAboveHumpBlocks_left_old`), and what is taken out is settled by `fanAboveHumpBlocks_middle`.

## Proof

*The robot.*  It walks from `s` to the next column of the window, then follows the plan for the window.  At the first visit of one node of column `L`, and of one node of column `L + N`, it makes a round trip through all columns outside on that side (`fanAboveHumpBlocks_detour`).  At the end it walks to `t`.
If `s` and `t` have the same next node in the window, the plan for the window ends at the node opposite.  Each of the walks at the two ends is a part of a round trip, so all this costs at most `3 · Out`.
*The tour* (`fanAboveHumpBlocks_use`, `fanAboveHumpBlocks_cost`).  Keep the passages of a tour inside the window and pass the two rungs at its ends once or twice instead of what the tour does outside.  The parities are right because the passages of a gap have the parity of the number of ends of the tour before it, and the new rungs keep the passages connected.  So the window has a tour that costs at most two passages of each of the two rungs more.
*Sizes.*  The sizes halve from the middle to the ends, so `Out` is a geometric sum, and a tour has to visit a middle node.
*Scaling* (`fanAboveHumpBlocks_move`).  The window is a ladder of the same family in the unit `2 ^ L`.  A plan is carried over to each ladder with the same lower ends, in another unit, and with narrower intervals.  With the unit `4 ϑ / 15` the interval `[e, ϑ e]` of a link with `4 ϑ / 15 ≤ e ≤ 1` lies in `[1, 15/4]`.  This is how the results for full-size links at `ϑ = 15/4` (`fanAboveHumpEvenBoth_all_pairs`, `fanAboveHumpOddBoth_all_pairs`, and the tables for `n = 3`) give `fanAboveHumpBlocks_full`.

## By computation (no theorem rests on this)

Local C++, under two CPU-minutes by estimate; not all runs were timed.  For `3 ≤ n ≤ 5`, side links at least a quarter of their size and `ϑ = 15/4`, no fixed walk with ratio `199/100` was found for many pairs (at `n = 4` for most), also if the walk may depend on the lower ends (these were sampled).  The search over walks was heuristic.  It suggests that item (2) needs rules that look at the weights.  It says nothing about such rules.

## Status

"Ladder" means `RungsLadder`; "tour" means `ModesTour`; "plan" means `ModesPlan`; "positive" means weights `≥ 0` on the ladder; "window" means `1 ≤ N`, `L + N ≤ K`.

| source | Lean | status |
|---|---|---|
| (none) a walk cut at a node; weights `≥ 0`; least price of a tour | `fanAboveHumpBlocks_split`, `fanAboveHumpBlocks_nonneg`, `fanAboveHumpBlocks_low` | PROVED (hypotheses: the node is on the walk; positive; positive, `s ≠ t`, a node of the ladder all of whose links weigh at least `Λ ≥ 0`) |
| (none) a detour in an online plan | `fanAboveHumpBlocks_detour` | PROVED (hypotheses: an online plan whose walks all visit `g`, a round trip from `g`) |
| (none) the window | `fanAboveHumpBlocksWindow`, `fanAboveHumpBlocksNext`; `fanAboveHumpBlocks_mem`, `fanAboveHumpBlocks_window`, `fanAboveHumpBlocks_sub` | DEFINED; PROVED (hypotheses: none for the first; ladder, `L + N ≤ K`) |
| (none) the passages of a tour, seen from the window | `fanAboveHumpBlocksPick`, `fanAboveHumpBlocksRung`; `fanAboveHumpBlocks_pick`, `fanAboveHumpBlocks_parity`, `fanAboveHumpBlocks_use` | DEFINED; PROVED (hypotheses: none; parities; passages of a tour, window, a side is changed only for an end that is not strictly inside the window) |
| (none) their price | `fanAboveHumpBlocks_cost` | PROVED (hypotheses: ladder, positive, `L + N ≤ K`) |
| (none) the round trips outside | `fanAboveHumpBlocksOut`; `fanAboveHumpBlocks_loops`, `fanAboveHumpBlocks_out`, `fanAboveHumpBlocks_end` | DEFINED; PROVED (hypotheses: ladder, `L + N ≤ K`; positive for the second; a column `≤ K` and the condition on the side for the third) |
| (none) **the block lemma** (item (1)) | `fanAboveHumpBlocks_plan` | PROVED (hypotheses: ladder, positive, window, `s ≠ t` in the ladder, `ρ ≥ 0`, plans for all pairs of the window, `(2 ρ + 3) · Out ≤ δ ·` each tour) |
| (none) weights and plans by lower ends | `FanAboveHumpBlocksNear`, `FanAboveHumpBlocksPlan`; `fanAboveHumpBlocks_near_nonneg` | DEFINED; PROVED (hypotheses: ladder, lower ends `≥ 0`, near) |
| (none) plans on other ladders, in other units | `fanAboveHumpBlocks_map`, `fanAboveHumpBlocks_move`, `fanAboveHumpBlocks_shrink` | PROVED (hypotheses: unit `≠ 0`; a plan, two different nodes, `ρ ≥ 0`, unit `κ > 0`, lower ends `≥ 0`, the new intervals lie in `κ` times the old ones; for the second one also a ladder) |
| (none) plans and instances | `fanAboveHumpBlocks_ratio`, `fanAboveHumpBlocks_of_global` | PROVED (hypotheses: a plan, `1 ≤ θ`, `ρ > 0`, positive lower ends, two different nodes; an instance with these lower ends and a plan) |
| (none) the round trips are short | `fanAboveHumpBlocks_short` | PROVED (hypotheses: `θ ≥ 0`, `2 L + N = n`, side links at most their size, near) |
| (none) **long ladders** (item (1)) | `fanAboveHumpBlocks_long` | PROVED (hypotheses: `1 ≤ k`, `2 k ≤ n`, `1 ≤ θ`, `0 ≤ ρ ≤ 2`, `δ, κ ≥ 0`, `128 θ ≤ δ κ 2 ^ k`, side links in `(0, size]` and in the window at least `κ · size`, plans for the window, two different nodes) |
| (none) **two lengths decide all longer ones** | `FanAboveHumpBlocksClass`; `fanAboveHumpBlocks_two_lengths` | DEFINED; PROVED (CONDITIONAL: the constant for `2 k` and `2 k + 1` gaps; the other hypotheses as before) |
| (none) item (2) for `n ≥ 36` from `n = 36, 37` | `fanAboveHumpBlocks_quarter` | PROVED (CONDITIONAL: the constant `198/100` for `n = 36` and `n = 37`, which is open; `1 ≤ θ ≤ 15/4`) |
| (none) `n = 3`, full-size links, as a plan | `fanAboveHumpBlocks_three` | PROVED (hypotheses: `x, y ≤ 3`, two different nodes) |
| (none) **all side links at least `4 ϑ / 15` of their size, every `n ≥ 3`** | `fanAboveHumpBlocks_full` | PROVED (hypotheses: `3 ≤ n`, `1 ≤ θ ≤ 15/4`) |
| (none) what is left, and that it was open before | `FanAboveHumpBlocksLeft`; `fanAboveHumpBlocks_left_old` | DEFINED; PROVED (hypotheses: `θ ≤ 15/4`, the case itself) |
| (none) **item (3) outside `FanAboveHumpBlocksLeft`, every `n ≥ 3`** | `fanAboveHumpBlocks_middle` | PROVED (hypotheses: `3 ≤ n`, `1 ≤ θ ≤ 15/4`, side links in `(0, size]`, not `FanAboveHumpBlocksLeft`, `x, y ≤ n`, two different nodes) |
| (none) item (2): `κ = 1/4` for `3 ≤ n ≤ 37`, hence for all `n` | none | NOT STATED as a result: no rule, no lower bound |
| (none) item (3) in the case `FanAboveHumpBlocksLeft` | none | NOT STATED: no rule, no lower bound |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY |

## What is not covered

1. **The case `FanAboveHumpBlocksLeft`** for `n ≥ 3`: a side link of a gap `j` with `n / 2 - 14 ≤ j < n - (n / 2 - 14)` is shorter than `4 ϑ / 15` of its size.  This contains what is open of item (2) and of item (3).  For one short side link in each gap and `ϑ ≤ 5997/1990` see also `fanAboveHumpEqual_second`.
2. **Item (2) for `n = 36` and `n = 37`**, from which it would follow for all larger `n`, and for `3 ≤ n ≤ 35`, which the reduction does not touch.
3. **A lower bound for every rule**, or a family that forces ratios near `2`.
4. Rungs with other lower ends than their sizes, and side links longer than their size, as instances (the block lemma itself allows any weights).
5. `ϑ > 15/4`.
6. Factors other than `2` (`q ^ min(j, n - j)`, `q ≠ 2`).
7. The case `s = t`, and `n = 0`; `n = 1` and `n = 2` with side links of any length are `fanAboveHumpShortAll_one` and `fanAboveHumpShortBoth_two`.
8. The constants `199/100`, `14`, `18` and `128` are not optimised.
9. The growing ladder; graphs that are not ladders; randomised algorithms; row E2 itself.
-/
namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpBlocks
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanStates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGrow
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAbove
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveLast
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveEnd
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHump
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpLook
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpTwo
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpShort
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEqual
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpLong
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpAll
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpCross
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEven
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEvenFar
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpEvenBoth
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpOddFar
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpOddBoth

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K L N : ℕ} {c : Bool → ℕ → V} {w : Sym2 V → ℝ} {p q r : V}

/-! ### Walks -/

omit [DecidableEq V] in
/-- A walk is cut at one of its nodes, for all weights at once. -/
theorem fanAboveHumpBlocks_split {l : List V} (h : LooksWay G B p q l) (hr : r ∈ l) :
    ∃ l₁ l₂, LooksWay G B p r l₁ ∧ LooksWay G B r q l₂ ∧ ∀ w : Sym2 V → ℝ, walkWeight w l = walkWeight w l₁ + walkWeight w l₂ := by
  obtain ⟨A, T, rfl⟩ := List.append_of_mem hr
  have h1 := (modes_chain_mid _ _ _).1 h.chain
  refine ⟨A ++ [r], r :: T, ⟨?_, by simp, h1.1, fun v hv => h.sub v ?_⟩, ⟨rfl, ?_, h1.2, fun v hv => h.sub v (List.mem_append_right _ hv)⟩, fun w => modes_append_weight w A T r⟩
  · rw [← modes_head_mid A T [] r]; exact h.head
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢; tauto
  · rw [← modes_last_mid A T r]; exact h.last

omit [DecidableEq V] in
/-- Walks have weights `≥ 0`. -/
theorem fanAboveHumpBlocks_nonneg (nn : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) {l : List V} (h : LooksWay G B p q l) : 0 ≤ walkWeight w l := by
  have := rungs_potential (w := w) (f := fun _ => 0) (fun a b hab => by simpa using nn a b hab) l p q h
  simpa using this

/-- **A tour pays at least the least weight at one node.** -/
theorem fanAboveHumpBlocks_low (nn : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (hpq : p ≠ q) {v : V} (hv : v ∈ B) {Λ : ℝ} (h0 : 0 ≤ Λ) (h : ∀ z, BranchLink G B v z → Λ ≤ w s(v, z)) {Q : List V} (hQ : ModesTour G B p q Q) : Λ ≤ walkWeight w Q := by
  have key : ∀ f : V → ℝ, (∀ z, 0 ≤ f z ∧ f z ≤ Λ) → (∀ a b, a ≠ v → b ≠ v → f a = f b) → ∀ a b, BranchLink G B a b → |f a - f b| ≤ w s(a, b) := fun f f1 f2 a b hab => by
    have k : |f a - f b| ≤ Λ := abs_le.2 ⟨by linarith [(f1 a).1, (f1 b).2], by linarith [(f1 a).2, (f1 b).1]⟩
    by_cases ha : a = v
    · subst ha; exact k.trans (h b hab)
    by_cases hb : b = v
    · subst hb; rw [Sym2.eq_swap]; exact k.trans (h a hab.symm)
    rw [f2 a b ha hb, sub_self, abs_zero]; exact nn a b hab
  by_cases hp : p = v
  · subst hp
    have := rungs_potential (w := w) (f := fun z => if z = p then 0 else Λ) (key _ (fun z => by split_ifs <;> simp [h0]) fun a b ha hb => by simp [ha, hb]) Q p q (looks_way hQ)
    simpa [hpq.symm] using this
  · obtain ⟨l₁, l₂, h1, h2, h3⟩ := fanAboveHumpBlocks_split (looks_way hQ) ((hQ.mem v).2 hv)
    have := rungs_potential (w := w) (f := fun z => if z = v then Λ else 0) (key _ (fun z => by split_ifs <;> simp [h0]) fun a b ha hb => by simp [ha, hb]) l₁ p v h1
    simp only [ite_true, hp, ite_false, sub_zero] at this
    rw [h3]; linarith [fanAboveHumpBlocks_nonneg nn h2]

/-- **A detour**: at the first visit of `g` an online plan makes a fixed round trip `T`. -/
theorem fanAboveHumpBlocks_detour {W : (Sym2 V → ℝ) → List V} (hW : ModesOnline W) (way : ∀ w, LooksWay G B p q (W w)) {g : V} (hg : ∀ w, g ∈ W w) {T : List V} (hT : LooksWay G B g g T) :
    ∃ W', ModesOnline W' ∧ ∀ w, LooksWay G B p q (W' w) ∧ (∀ v, v ∈ W w ∨ v ∈ T → v ∈ W' w) ∧ walkWeight w (W' w) = walkWeight w (W w) + walkWeight w T := by
  have cut : ∀ w, ∃ a b, W w = a ++ g :: b ∧ g ∉ a := fun w => List.eq_append_cons_of_mem (hg w)
  choose a b h1 h2 using cut
  obtain ⟨T', rfl⟩ : ∃ T', T = g :: T' := by
    cases T with
    | nil => simpa using hT.head
    | cons z T' => exact ⟨T', by rw [show z = g by simpa using hT.head]⟩
  refine ⟨_, modes_online_splice hW h1 h2 (T := fun _ => T') (modes_online_const _), fun w => ?_⟩
  have way := way w
  rw [h1 w] at way ⊢
  have mem : ∀ v, v ∈ a w ++ g :: (T' ++ b w) ↔ v ∈ a w ++ g :: b w ∨ v ∈ g :: T' := fun v => by
    simp only [List.mem_append, List.mem_cons]; tauto
  have k := (modes_chain_mid _ _ _).1 way.chain
  have A1 : LooksWay G B p g (a w ++ [g]) := ⟨by rw [← modes_head_mid (a w) (b w) [] g]; exact way.head, by simp, k.1, fun v hv => way.sub v (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢; tauto)⟩
  have A2 : LooksWay G B g q (g :: b w) := ⟨rfl, by rw [← modes_last_mid (a w) (b w) g]; exact way.last, k.2, fun v hv => way.sub v (List.mem_append_right _ hv)⟩
  have e : ((a w ++ [g]).dropLast ++ (g :: T')).dropLast ++ (g :: b w) = a w ++ g :: (T' ++ b w) := by
    obtain ⟨Z, hZ⟩ := List.getLast?_eq_some_iff.1 hT.last
    rw [show a w ++ g :: (T' ++ b w) = a w ++ ((g :: T') ++ b w) by simp, hZ]
    simp
  exact ⟨e ▸ (A1.glue hT).glue A2, fun v => (mem v).2, modes_splice_weight w _ _ _ g hT.last⟩

/-! ### The window -/

/-- The nodes of the columns `L, …, L + N`. -/
def fanAboveHumpBlocksWindow (c : Bool → ℕ → V) (L N : ℕ) : Finset V := (Finset.univ ×ˢ Finset.range (N + 1)).image fun z : Bool × ℕ => c z.1 (L + z.2)

theorem fanAboveHumpBlocks_mem {v : V} : v ∈ fanAboveHumpBlocksWindow c L N ↔ ∃ a, ∃ j ≤ N, c a (L + j) = v := by
  simp [fanAboveHumpBlocksWindow]

/-- **The window is a ladder.** -/
theorem fanAboveHumpBlocks_window (H : RungsLadder G B K c) (h : L + N ≤ K) : RungsLadder G (fanAboveHumpBlocksWindow c L N) N fun a j => c a (L + j) := by
  have node : ∀ a, ∀ j ≤ N, c a (L + j) ∈ fanAboveHumpBlocksWindow c L N := fun a j hj => fanAboveHumpBlocks_mem.2 ⟨a, j, hj, rfl⟩
  refine ⟨fun a b i j hi hj e => ?_, fun v => fanAboveHumpBlocks_mem, fun u v => ⟨fun ⟨h1, h2, h3⟩ => ?_, ?_⟩⟩
  · have := H.inj a b _ _ (by omega) (by omega) e
    exact ⟨this.1, by omega⟩
  · obtain ⟨a, i, hi, rfl⟩ := fanAboveHumpBlocks_mem.1 h2
    obtain ⟨b, j, hj, rfl⟩ := fanAboveHumpBlocks_mem.1 h3
    rcases (H.link _ _).1 ⟨h1, H.node a (by omega), H.node b (by omega)⟩ with ⟨d, k, hk, e1, e2⟩ | ⟨d, k, hk, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
    · obtain ⟨rfl, k1⟩ := H.inj _ _ _ _ (by omega) (by omega) e1
      obtain ⟨rfl, k2⟩ := H.inj _ _ _ _ (by omega) (by omega) e2
      obtain rfl : i = j := by omega
      exact Or.inl ⟨a, i, hi, rfl, rfl⟩
    · obtain ⟨rfl, k1⟩ := H.inj _ _ _ _ (by omega) (by omega) e1
      obtain ⟨rfl, k2⟩ := H.inj _ _ _ _ (by omega) (by omega) e2
      obtain rfl : j = i + 1 := by omega
      exact Or.inr ⟨_, i, by omega, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨rfl, k1⟩ := H.inj _ _ _ _ (by omega) (by omega) e1
      obtain ⟨rfl, k2⟩ := H.inj _ _ _ _ (by omega) (by omega) e2
      obtain rfl : i = j + 1 := by omega
      exact Or.inr ⟨_, j, by omega, Or.inr ⟨rfl, rfl⟩⟩
  · rintro (⟨a, j, hj, rfl, rfl⟩ | ⟨a, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact ⟨(H.rung a (by omega)).1, node _ _ hj, node _ _ hj⟩
    · exact ⟨(H.side a (show L + j < K by omega)).1, node _ _ hj.le, node _ _ hj⟩
    · exact ⟨(H.side a (show L + j < K by omega)).1.symm, node _ _ hj, node _ _ hj.le⟩

/-- The window lies in the ladder. -/
theorem fanAboveHumpBlocks_sub (H : RungsLadder G B K c) (h : L + N ≤ K) {v : V} (hv : v ∈ fanAboveHumpBlocksWindow c L N) : v ∈ B := by
  obtain ⟨a, j, hj, rfl⟩ := fanAboveHumpBlocks_mem.1 hv
  exact H.node a (by omega)

/-- The column of the window next to column `x`. -/
def fanAboveHumpBlocksNext (L N x : ℕ) : ℕ := min (x - L) N

/-- One or two passages, with a given parity. -/
def fanAboveHumpBlocksPick (k : ℕ) : ℕ := if k % 2 = 1 then 1 else 2

/-- The rungs of a tour, seen from the window: the two rungs at its ends are passed once or twice, in place of what the tour does outside. -/
def fanAboveHumpBlocksRung (L N : ℕ) (s t : Bool × ℕ) (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then fanAboveHumpBlocksPick (m false L + (if (false, 0) = s then 1 else 0) + if (false, 0) = t then 1 else 0)
  else if i < N then n (L + i)
  else if i = N then fanAboveHumpBlocksPick (m false (L + (N - 1)) + (if (false, N) = s then 1 else 0) + if (false, N) = t then 1 else 0) else 0

theorem fanAboveHumpBlocks_pick (k : ℕ) : fanAboveHumpBlocksPick k % 2 = k % 2 ∧ 1 ≤ fanAboveHumpBlocksPick k ∧ fanAboveHumpBlocksPick k ≤ 2 := by
  unfold fanAboveHumpBlocksPick; split_ifs <;> omega

/-- Parity at the two nodes of an end column. -/
theorem fanAboveHumpBlocks_parity (d d' a : Bool) (P Q : Prop) [Decidable P] [Decidable Q] (m : Bool → ℕ) (z : ℕ) (g : (m false + m true + (if P then 1 else 0) + if Q then 1 else 0) % 2 = 0)
    (h : z % 2 = (m false + (if false = d ∧ P then 1 else 0) + if false = d' ∧ Q then 1 else 0) % 2) : (z + m a + (if a = d ∧ P then 1 else 0) + if a = d' ∧ Q then 1 else 0) % 2 = 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> cases a <;> cases d <;> cases d' <;> simp [hP, hQ] at g h ⊢ <;> omega

/-- **A tour, seen from the window**: its passages inside, with new ones of the two rungs at the ends. -/
theorem fanAboveHumpBlocks_use {b b' d d' : Bool} {x y : ℕ} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ} (u : FanAboveHumpUse K (b, x) (b', y) m n) (hN : 1 ≤ N) (h : L + N ≤ K)
    (hd : d = b ∨ x ≤ L ∨ L + N ≤ x) (hd' : d' = b' ∨ y ≤ L ∨ L + N ≤ y) :
    FanAboveHumpUse N (d, fanAboveHumpBlocksNext L N x) (d', fanAboveHumpBlocksNext L N y) (fun a j => if j < N then m a (L + j) else 0)
      (fanAboveHumpBlocksRung L N (d, fanAboveHumpBlocksNext L N x) (d', fanAboveHumpBlocksNext L N y) m n) := by
  obtain ⟨X, hX⟩ : ∃ X, X = fanAboveHumpBlocksNext L N x := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = fanAboveHumpBlocksNext L N y := ⟨_, rfl⟩
  rw [← hX, ← hY]
  unfold fanAboveHumpBlocksNext at hX hY
  have r0 : fanAboveHumpBlocksRung L N (d, X) (d', Y) m n 0 = fanAboveHumpBlocksPick (m false L + (if (false, 0) = (d, X) then 1 else 0) + if (false, 0) = (d', Y) then 1 else 0) := rfl
  have r1 : ∀ i, 0 < i → i < N → fanAboveHumpBlocksRung L N (d, X) (d', Y) m n i = n (L + i) := fun i h1 h2 => by
    unfold fanAboveHumpBlocksRung; rw [ite_eq_right (by omega), ite_eq_left h2]
  have r2 : fanAboveHumpBlocksRung L N (d, X) (d', Y) m n N = fanAboveHumpBlocksPick (m false (L + (N - 1)) + (if (false, N) = (d, X) then 1 else 0) + if (false, N) = (d', Y) then 1 else 0) := by
    unfold fanAboveHumpBlocksRung; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have r3 : ∀ i, N < i → fanAboveHumpBlocksRung L N (d, X) (d', Y) m n i = 0 := fun i h1 => by
    unfold fanAboveHumpBlocksRung; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨⟨fun a j hj => ?_, fun i hi => ?_⟩, fun ⟨a, i⟩ => ?_, fun U hU => ?_⟩
  · by_contra k; exact hj (ite_eq_right k)
  · by_contra k; exact hi (r3 i (by omega))
  · rw [Nat.even_iff]
    simp only [fanStatesDeg]
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · have g := fanAboveHumpAll_gap_par u L
      have P := (fanAboveHumpBlocks_pick (m false L + (if (false, 0) = (d, X) then 1 else 0) + if (false, 0) = (d', Y) then 1 else 0)).1
      rw [r0]
      simp only [Prod.mk.injEq, ite_true, Nat.add_zero, show (0 < N) = True from eq_true hN] at P ⊢
      have e1 : (0 = X) = (x ≤ L) := propext (by omega)
      have e2 : (0 = Y) = (y ≤ L) := propext (by omega)
      simp only [e1, e2] at P ⊢
      exact fanAboveHumpBlocks_parity d d' a _ _ (fun a => m a L) _ g P
    · rcases lt_trichotomy i N with h1 | rfl | h1
      · have g := fanAboveHumpAll_par u a (L + (i - 1))
        rw [show L + (i - 1) + 1 = L + i by omega] at g
        rw [r1 i i0 h1, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h1]
        have e1 : ((a, i) = (d, X)) = (a = b ∧ L + i = x) := by
          rw [Prod.mk.injEq]
          refine propext ⟨fun ⟨h2, h3⟩ => ?_, fun ⟨h2, h3⟩ => ?_⟩
          · obtain rfl : d = b := by rcases hd with k | k; exacts [k, by omega]
            exact ⟨h2, by omega⟩
          · obtain rfl : d = b := by rcases hd with k | k; exacts [k, by omega]
            exact ⟨h2, by omega⟩
        have e2 : ((a, i) = (d', Y)) = (a = b' ∧ L + i = y) := by
          rw [Prod.mk.injEq]
          refine propext ⟨fun ⟨h2, h3⟩ => ?_, fun ⟨h2, h3⟩ => ?_⟩
          · obtain rfl : d' = b' := by rcases hd' with k | k; exacts [k, by omega]
            exact ⟨h2, by omega⟩
          · obtain rfl : d' = b' := by rcases hd' with k | k; exacts [k, by omega]
            exact ⟨h2, by omega⟩
        simp only [e1, e2]
        exact g
      · have e1 : (i = X) = ¬(x ≤ L + (i - 1)) := propext (by omega)
        have e2 : (i = Y) = ¬(y ≤ L + (i - 1)) := propext (by omega)
        have g : (m false (L + (i - 1)) + m true (L + (i - 1)) + (if ¬x ≤ L + (i - 1) then 1 else 0) + if ¬y ≤ L + (i - 1) then 1 else 0) % 2 = 0 := by
          have := fanAboveHumpAll_gap_par u (L + (i - 1))
          split_ifs at * <;> omega
        have P := (fanAboveHumpBlocks_pick (m false (L + (i - 1)) + (if (false, i) = (d, X) then 1 else 0) + if (false, i) = (d', Y) then 1 else 0)).1
        rw [ite_eq_right (show ¬i = 0 by omega), ite_eq_left (show i - 1 < i by omega), ite_eq_right (show ¬i < i from lt_irrefl _), r2]
        simp only [Prod.mk.injEq] at P ⊢
        simp only [e1, e2, Nat.add_zero] at P ⊢
        exact fanAboveHumpBlocks_parity d d' a _ _ (fun a => m a (L + (i - 1))) _ g P
      · rw [r3 i h1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by rw [Prod.mk.injEq]; omega), ite_eq_right (by rw [Prod.mk.injEq]; omega)]
  · have z0 : U false 0 ↔ U true 0 := hU.2 0 (by rw [r0]; exact Nat.one_le_iff_ne_zero.1 (fanAboveHumpBlocks_pick _).2.1)
    have zN : U false N ↔ U true N := hU.2 N (by rw [r2]; exact Nat.one_le_iff_ne_zero.1 (fanAboveHumpBlocks_pick _).2.1)
    have big := u.all (fun a i => U a (fanAboveHumpBlocksNext L N i)) ⟨fun a j hj => ?_, fun i hi => ?_⟩
    · intro a i a' i' hi hi'
      have := big a (L + i) a' (L + i') (by omega) (by omega)
      simpa only [fanAboveHumpBlocksNext, Nat.add_sub_cancel_left, min_eq_left hi, min_eq_left hi'] using this
    · unfold fanAboveHumpBlocksNext
      dsimp only
      by_cases k : L ≤ j ∧ j < L + N
      · have := hU.1 a (j - L) (by dsimp only; rw [ite_eq_left (by omega), show L + (j - L) = j by omega]; exact hj)
        rwa [show min (j - L) N = j - L by omega, show min (j + 1 - L) N = j - L + 1 by omega]
      · rw [show min (j + 1 - L) N = min (j - L) N by omega]
    · unfold fanAboveHumpBlocksNext
      dsimp only
      rcases Nat.lt_or_ge L i with k | k
      · rcases Nat.lt_or_ge i (L + N) with k' | k'
        · have := hU.2 (i - L) (by rw [r1 _ (by omega) (by omega), show L + (i - L) = i by omega]; exact hi)
          rwa [show min (i - L) N = i - L by omega]
        · rwa [show min (i - L) N = N by omega]
      · rwa [show min (i - L) N = 0 by omega]

omit [DecidableEq V] in
/-- **What the window costs a tour**: at most two passages of each of the two rungs at its ends more. -/
theorem fanAboveHumpBlocks_cost (H : RungsLadder G B K c) (nn : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (h : L + N ≤ K) (s t : Bool × ℕ) (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) :
    fanStatesCost N (fun a j => c a (L + j)) w (fun a j => if j < N then m a (L + j) else 0) (fanAboveHumpBlocksRung L N s t m n) ≤ fanStatesCost K c w m n + 2 * rungsRung c w L + 2 * rungsRung c w (L + N) := by
  have side : ∀ a, ∀ j < K, 0 ≤ rungsSide c w a j := fun a j hj => nn _ _ (H.side a hj)
  have rung : ∀ i ≤ K, 0 ≤ rungsRung c w i := fun i hi => nn _ _ (H.rung false hi)
  have shift : ∀ (f : ℕ → ℝ) (M K' : ℕ), L + M ≤ K' → (∀ j < K', 0 ≤ f j) → ∑ j ∈ Finset.range M, f (L + j) ≤ ∑ j ∈ Finset.range K', f j := fun f M K' hM hf => by
    have := Finset.sum_Ico_eq_sum_range f L (L + M)
    rw [Nat.add_sub_cancel_left] at this
    rw [← this]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.2 (by have := Finset.mem_Ico.1 hj; omega)) fun j hj _ => hf j (Finset.mem_range.1 hj)
  have a1 := shift (fun j => (m false j : ℝ) * rungsSide c w false j + (m true j : ℝ) * rungsSide c w true j) N K h fun j hj => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (side _ j hj)) (mul_nonneg (Nat.cast_nonneg _) (side _ j hj))
  have a2 := shift (fun i => (n i : ℝ) * rungsRung c w i) (N + 1) (K + 1) (by omega) fun j hj => mul_nonneg (Nat.cast_nonneg _) (rung j (by omega))
  have a3 : ∑ j ∈ Finset.range N, (((if j < N then m false (L + j) else 0 : ℕ) : ℝ) * rungsSide (fun a j => c a (L + j)) w false j + ((if j < N then m true (L + j) else 0 : ℕ) : ℝ) * rungsSide (fun a j => c a (L + j)) w true j) = ∑ j ∈ Finset.range N, ((m false (L + j) : ℝ) * rungsSide c w false (L + j) + (m true (L + j) : ℝ) * rungsSide c w true (L + j)) :=
    Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_range.1 hj), ite_eq_left (Finset.mem_range.1 hj)]; rfl
  have a4 : ∑ i ∈ Finset.range (N + 1), (fanAboveHumpBlocksRung L N s t m n i : ℝ) * rungsRung (fun a j => c a (L + j)) w i ≤ ∑ i ∈ Finset.range (N + 1), ((n (L + i) : ℝ) * rungsRung c w (L + i) + (if i = 0 then 2 * rungsRung c w L else 0) + if i = N then 2 * rungsRung c w (L + N) else 0) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    have R : 0 ≤ rungsRung c w (L + i) := rung _ (by omega)
    have R' : 0 ≤ (n (L + i) : ℝ) * rungsRung c w (L + i) := mul_nonneg (Nat.cast_nonneg _) R
    have two : ∀ k, (fanAboveHumpBlocksPick k : ℝ) * rungsRung c w (L + i) ≤ 2 * rungsRung c w (L + i) := fun k => mul_le_mul_of_nonneg_right (by exact_mod_cast (fanAboveHumpBlocks_pick k).2.2) R
    show (fanAboveHumpBlocksRung L N s t m n i : ℝ) * rungsRung c w (L + i) ≤ _
    unfold fanAboveHumpBlocksRung
    by_cases i0 : i = 0
    · subst i0
      rw [ite_eq_left rfl, ite_eq_left rfl]
      have : (0 : ℝ) ≤ if 0 = N then 2 * rungsRung c w (L + N) else 0 := by split_ifs; exacts [mul_nonneg (by norm_num) (rung _ h), le_rfl]
      have := two (m false L + (if (false, 0) = s then 1 else 0) + if (false, 0) = t then 1 else 0)
      simp only [Nat.add_zero] at *
      linarith
    · rw [ite_eq_right i0, ite_eq_right i0]
      by_cases iN : i = N
      · subst iN
        rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, ite_eq_left rfl]
        have := two (m false (L + (i - 1)) + (if (false, i) = s then 1 else 0) + if (false, i) = t then 1 else 0)
        linarith
      · rw [ite_eq_left (by omega), ite_eq_right iN]; linarith
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (by simp), ite_eq_left (by simp)] at a4
  unfold fanStatesCost
  rw [a3]
  linarith

/-! ### Outside the window -/

/-- The round trip from column `L` over the first column, and that from column `L + N` over the last one, each closed with a rung of the window. -/
noncomputable def fanAboveHumpBlocksOut (K L N : ℕ) (c : Bool → ℕ → V) (w : Sym2 V → ℝ) : ℝ :=
  (fanAboveHumpTwoBefore (rungsRung c w) (rungsSide c w) L + rungsRung c w L) + (fanAboveHumpTwoBehind K (rungsRung c w) (rungsSide c w) (L + N) + rungsRung c w (L + N))

omit [DecidableEq V] in
/-- The two round trips, from any side. -/
theorem fanAboveHumpBlocks_loops (H : RungsLadder G B K c) (h : L + N ≤ K) (d : Bool) :
    (∃ l, LooksWay G B (c d L) (c d L) l ∧ (∀ w, walkWeight w l = fanAboveHumpTwoBefore (rungsRung c w) (rungsSide c w) L + rungsRung c w L) ∧ ∀ e, ∀ j ≤ L, c e j ∈ l) ∧
      ∃ l, LooksWay G B (c d (L + N)) (c d (L + N)) l ∧ (∀ w, walkWeight w l = fanAboveHumpTwoBehind K (rungsRung c w) (rungsSide c w) (L + N) + rungsRung c w (L + N)) ∧ ∀ e, ∀ j, L + N ≤ j → j ≤ K → c e j ∈ l := by
  constructor
  · obtain ⟨l, h1, h2, h3⟩ := fanAboveHumpTwo_around H (show L ≤ K by omega) d
    have k := H.rung (!d) (show L ≤ K by omega)
    rw [Bool.not_not] at k
    obtain ⟨M, m1, m2, m3⟩ := longRungs_glue h1 (rungs_pair k)
    refine ⟨M, m1, fun w => ?_, fun e j hj => (m3 _).2 (Or.inl (h3 e j hj))⟩
    have := rungs_rung (c := c) w (!d) L
    rw [Bool.not_not] at this
    rw [m2, h2, rungs_pair_weight, this]
  · obtain ⟨l, h1, h2, h3⟩ := fanAboveHumpTwo_round_walk H h d
    have k := H.rung (!d) h
    rw [Bool.not_not] at k
    obtain ⟨M, m1, m2, m3⟩ := longRungs_glue h1 (rungs_pair k)
    refine ⟨M, m1, fun w => ?_, fun e j hj hj' => (m3 _).2 (Or.inl (h3 e j hj hj'))⟩
    have := rungs_rung (c := c) w (!d) (L + N)
    rw [Bool.not_not] at this
    rw [m2, h2, rungs_pair_weight, this]

omit [DecidableEq V] in
/-- Both round trips have weight `≥` the rungs at the ends of the window, and these are `≥ 0`. -/
theorem fanAboveHumpBlocks_out (H : RungsLadder G B K c) (nn : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (h : L + N ≤ K) :
    0 ≤ fanAboveHumpTwoBefore (rungsRung c w) (rungsSide c w) L ∧ 0 ≤ fanAboveHumpTwoBehind K (rungsRung c w) (rungsSide c w) (L + N) ∧ 0 ≤ rungsRung c w L ∧ 0 ≤ rungsRung c w (L + N) := by
  have side : ∀ a, ∀ j < K, 0 ≤ rungsSide c w a j := fun a j hj => nn _ _ (H.side a hj)
  have rung : ∀ i ≤ K, 0 ≤ rungsRung c w i := fun i hi => nn _ _ (H.rung false hi)
  refine ⟨add_nonneg (Finset.sum_nonneg fun j hj => ?_) (rung 0 (Nat.zero_le _)), add_nonneg (Finset.sum_nonneg fun j hj => ?_) (rung K le_rfl), rung _ (by omega), rung _ h⟩
  · have := Finset.mem_range.1 hj
    exact add_nonneg (side _ j (by omega)) (side _ j (by omega))
  · have := Finset.mem_Ico.1 hj
    exact add_nonneg (side _ j (by omega)) (side _ j (by omega))

omit [DecidableEq V] in
/-- **From any node to the window and back**, for at most the two round trips. -/
theorem fanAboveHumpBlocks_end (H : RungsLadder G B K c) (h : L + N ≤ K) {b d : Bool} {x : ℕ} (hx : x ≤ K) (hd : d = b ∨ x ≤ L ∨ L + N ≤ x) :
    ∃ l₁ l₂, LooksWay G B (c b x) (c d (L + fanAboveHumpBlocksNext L N x)) l₁ ∧ LooksWay G B (c d (L + fanAboveHumpBlocksNext L N x)) (c b x) l₂ ∧
      ∀ w : Sym2 V → ℝ, (∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) → walkWeight w l₁ ≤ fanAboveHumpBlocksOut K L N c w ∧ walkWeight w l₂ ≤ fanAboveHumpBlocksOut K L N c w := by
  unfold fanAboveHumpBlocksNext fanAboveHumpBlocksOut
  obtain ⟨⟨l, h1, h2, h3⟩, ⟨l', h1', h2', h3'⟩⟩ := fanAboveHumpBlocks_loops H h d
  rcases Nat.lt_or_ge L x with k | k
  · rcases Nat.lt_or_ge x (L + N) with k' | k'
    · obtain rfl : d = b := by rcases hd with e | e; exacts [e, by omega]
      rw [show L + min (x - L) N = x by omega]
      have one : LooksWay G B (c d x) (c d x) [c d x] := ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact H.node _ hx⟩
      refine ⟨_, _, one, one, fun w nn => ?_⟩
      have := fanAboveHumpBlocks_out H nn h
      have e : walkWeight w [c d x] = 0 := by simp [walkWeight]
      rw [e]; constructor <;> linarith
    · rw [show L + min (x - L) N = L + N by omega]
      obtain ⟨l₁, l₂, a1, a2, a3⟩ := fanAboveHumpBlocks_split h1' (h3' b x k' hx)
      refine ⟨l₂, l₁, a2, a1, fun w nn => ?_⟩
      have := fanAboveHumpBlocks_out H nn h
      have e := a3 w
      rw [h2'] at e
      have p1 := fanAboveHumpBlocks_nonneg nn a1
      have p2 := fanAboveHumpBlocks_nonneg nn a2
      constructor <;> linarith
  · rw [show L + min (x - L) N = L by omega]
    obtain ⟨l₁, l₂, a1, a2, a3⟩ := fanAboveHumpBlocks_split h1 (h3 b x k)
    refine ⟨l₂, l₁, a2, a1, fun w nn => ?_⟩
    have := fanAboveHumpBlocks_out H nn h
    have e := a3 w
    rw [h2] at e
    have p1 := fanAboveHumpBlocks_nonneg nn a1
    have p2 := fanAboveHumpBlocks_nonneg nn a2
    constructor <;> linarith

/-- **The block lemma.**  Plans with ratio `ρ` for the columns `L, …, L + N` give a plan for the whole ladder, any `s ≠ t`.  The columns outside add at most `2 ρ + 3` times two round trips; if this is at most `δ` times each tour, the ratio is `ρ + δ`. -/
theorem fanAboveHumpBlocks_plan {Ok : (Sym2 V → ℝ) → Prop} (H : RungsLadder G B K c) (nn : ∀ w, Ok w → ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) (hN : 1 ≤ N) (h : L + N ≤ K) {b b' : Bool} {x y : ℕ} (hx : x ≤ K) (hy : y ≤ K) (hne : (b, x) ≠ (b', y)) {ρ δ : ℝ} (hρ : 0 ≤ ρ)
    (win : ∀ d d' : Bool, ∀ X ≤ N, ∀ Y ≤ N, (d, X) ≠ (d', Y) → ∃ W, ModesPlan G Ok (fanAboveHumpBlocksWindow c L N) (c d (L + X)) (c d' (L + Y)) ρ W)
    (out : ∀ w, Ok w → ∀ Q, ModesTour G B (c b x) (c b' y) Q → (2 * ρ + 3) * fanAboveHumpBlocksOut K L N c w ≤ δ * walkWeight w Q) :
    ∃ W, ModesPlan G Ok B (c b x) (c b' y) (ρ + δ) W := by
  obtain ⟨X, hX⟩ : ∃ X, X = fanAboveHumpBlocksNext L N x := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = fanAboveHumpBlocksNext L N y := ⟨_, rfl⟩
  have hX' := hX
  have hY' := hY
  unfold fanAboveHumpBlocksNext at hX' hY'
  obtain ⟨d', hd', ne⟩ : ∃ d', (d' = b' ∨ y ≤ L ∨ L + N ≤ y) ∧ (b, X) ≠ (d', Y) := by
    by_cases e : (b, X) = (b', Y)
    · rw [Prod.mk.injEq] at e
      refine ⟨!b', Or.inr ?_, fun e' => by rw [Prod.mk.injEq] at e'; have := e.1.symm.trans e'.1; cases b' <;> simp at this⟩
      by_contra k
      exact hne (by rw [Prod.mk.injEq]; exact ⟨e.1, by omega⟩)
    · exact ⟨b', Or.inl rfl, e⟩
  obtain ⟨W, hW⟩ := win b d' X (by omega) Y (by omega) ne
  obtain ⟨l₁, m₁, a1, -, a3⟩ := fanAboveHumpBlocks_end H h (d := b) hx (Or.inl rfl)
  obtain ⟨m₂, l₂, -, b2, b3⟩ := fanAboveHumpBlocks_end H h hy hd'
  rw [← hX] at a1
  rw [← hY] at b2
  obtain ⟨⟨T, t1, t2, t3⟩, ⟨T', t1', t2', t3'⟩⟩ := fanAboveHumpBlocks_loops H h false
  have sub := fun v => fanAboveHumpBlocks_sub (v := v) H h
  have way : ∀ w, LooksWay G B (c b (L + X)) (c d' (L + Y)) (W w) := fun w => by
    have k := hW.tour w
    exact ⟨k.head, k.last, k.chain.imp fun u v e => ⟨e.1, sub _ e.2.1, sub _ e.2.2⟩, fun v hv => sub v ((k.mem v).1 hv)⟩
  have inW : ∀ w a, ∀ j ≤ N, c a (L + j) ∈ W w := fun w a j hj => ((hW.tour w).mem _).2 (fanAboveHumpBlocks_mem.2 ⟨a, j, hj, rfl⟩)
  obtain ⟨W1, o1, k1⟩ := fanAboveHumpBlocks_detour hW.online way (fun w => inW w false 0 (Nat.zero_le _)) t1
  obtain ⟨W2, o2, k2⟩ := fanAboveHumpBlocks_detour o1 (fun w => (k1 w).1) (fun w => (k1 w).2.1 _ (Or.inl (inW w false N le_rfl))) t1'
  have o3 := rungs_after (T := fun _ => l₂) o2 (fun w => (k2 w).1.last) (fun _ => b2.head) fun _ _ _ _ => rfl
  have P : FanAboveEndPlan G B (fun _ => True) (c b x) (c b' y) (fun v => v ∈ B) fun w => walkWeight w l₁ + walkWeight w ((W2 w).dropLast ++ l₂) := by
    refine fanAboveEnd_after a1 (U₁ := fun v => v ∈ B) (fun ν => ⟨_, o3, fun w => ⟨(k2 w).1.glue b2, fun v hv => ?_, fun _ => by dsimp only; linarith⟩⟩) fun v hv => Or.inr hv
    refine (looks_glue_mem (k2 w).1.last b2.head v).2 (Or.inl ((k2 w).2.1 v ?_))
    obtain ⟨a, j, hj, rfl⟩ := (H.mem v).1 hv
    rcases Nat.lt_or_ge j L with q | q
    · exact Or.inl ((k1 w).2.1 _ (Or.inr (t3 a j q.le)))
    · rcases Nat.lt_or_ge (L + N) j with q' | q'
      · exact Or.inr (t3' a j q'.le hj)
      · have := inW w a (j - L) (by omega)
        rw [show L + (j - L) = j by omega] at this
        exact Or.inl ((k1 w).2.1 _ (Or.inl this))
  refine fanAboveHumpEqual_modes P (fun v hv => hv) fun w hw Q hQ => ?_
  have nn := nn w hw
  obtain ⟨m, n, u, -, -, hc⟩ := fanAboveHump_use H hx hy hQ
  have u' := fanAboveHumpBlocks_use u hN h (d := b) (Or.inl rfl) hd'
  rw [← hX, ← hY] at u'
  obtain ⟨Q', q1, q2⟩ := u'.tour (fanAboveHumpBlocks_window H h) (by omega) (by omega) ne
  have e1 := hW.cost w hw Q' q1
  have e2 := q2 w fun a b hab => nn a b ⟨hab.1, sub _ hab.2.1, sub _ hab.2.2⟩
  have e3 := fanAboveHumpBlocks_cost H nn h (b, X) (d', Y) m n
  have e4 := hc w nn
  have e5 := out w hw Q hQ
  have e6 := (a3 w nn).1
  have e7 := (b3 w nn).2
  obtain ⟨f1, f2, f3, f4⟩ := fanAboveHumpBlocks_out H nn h
  have e8 := mul_le_mul_of_nonneg_left (show walkWeight w Q' ≤ walkWeight w Q + 2 * fanAboveHumpBlocksOut K L N c w - 2 * (fanAboveHumpTwoBefore (rungsRung c w) (rungsSide c w) L + fanAboveHumpTwoBehind K (rungsRung c w) (rungsSide c w) (L + N)) by
    unfold fanAboveHumpBlocksOut; linarith) hρ
  have e9 : 0 ≤ ρ * (fanAboveHumpTwoBefore (rungsRung c w) (rungsSide c w) L + fanAboveHumpTwoBehind K (rungsRung c w) (rungsSide c w) (L + N)) := mul_nonneg hρ (by linarith)
  have e10 : walkWeight w ((W2 w).dropLast ++ l₂) = walkWeight w (W w) + fanAboveHumpBlocksOut K L N c w + walkWeight w l₂ := by
    rw [looks_glue_weight w (k2 w).1.last b2.head, (k2 w).2.2, (k1 w).2.2, t2, t2']; unfold fanAboveHumpBlocksOut; ring
  rw [e10]
  linarith

/-! ### Plans that depend only on the lower ends -/

/-- Weights of a ladder with lower ends `f` of the rungs and `e` of the side links, upper ends `θ` times these. -/
def FanAboveHumpBlocksNear {V : Type} (N : ℕ) (θ : ℝ) (e : Bool → ℕ → ℝ) (f : ℕ → ℝ) (c : Bool → ℕ → V) (w : Sym2 V → ℝ) : Prop :=
  (∀ i ≤ N, f i ≤ rungsRung c w i ∧ rungsRung c w i ≤ θ * f i) ∧ ∀ a, ∀ j < N, e a j ≤ rungsSide c w a j ∧ rungsSide c w a j ≤ θ * e a j

/-- **There is an online plan with ratio `ρ`** from `s` to `t` on the ladder with `N` gaps and these lower ends. -/
def FanAboveHumpBlocksPlan (N : ℕ) (θ ρ : ℝ) (e : Bool → ℕ → ℝ) (f : ℕ → ℝ) (s t : Bool × ℕ) : Prop :=
  ∃ (M : ℕ) (G : SimpleGraph (Fin M)) (c : Bool → ℕ → Fin M) (W : (Sym2 (Fin M) → ℝ) → List (Fin M)), RungsLadder G Finset.univ N c ∧ ModesPlan G (FanAboveHumpBlocksNear N θ e f c) Finset.univ (c s.1 s.2) (c t.1 t.2) ρ W

omit [DecidableEq V] in
theorem fanAboveHumpBlocks_near_nonneg {θ : ℝ} {e : Bool → ℕ → ℝ} {f : ℕ → ℝ} (H : RungsLadder G B N c) (hf : ∀ i ≤ N, 0 ≤ f i) (he : ∀ a, ∀ j < N, 0 ≤ e a j) (h : FanAboveHumpBlocksNear N θ e f c w) : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v) := by
  intro u v huv
  rcases (H.link _ _).1 huv with ⟨a, j, hj, rfl, rfl⟩ | ⟨a, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [rungs_rung (c := c) w a j]; exact (hf j hj).trans (h.1 j hj).1
  · exact (he a j hj).trans (h.2 a j hj).1
  · rw [Sym2.eq_swap]; exact (he a j hj).trans (h.2 a j hj).1

omit [DecidableEq V] in
/-- The weight of a copy of a walk, in another unit. -/
theorem fanAboveHumpBlocks_map {V' : Type} (φ : V' → V) {κ : ℝ} (hκ : κ ≠ 0) (w : Sym2 V → ℝ) : ∀ l : List V', walkWeight w (l.map φ) = κ * walkWeight (fun E => w (E.map φ) / κ) l
  | [] => by simp [walkWeight]
  | [_] => by simp [walkWeight]
  | a :: b :: l => by
    have := fanAboveHumpBlocks_map φ hκ w (b :: l)
    simp only [List.map_cons, walkWeight, Sym2.map_mk] at this ⊢
    rw [this, mul_add, mul_div_cancel₀ _ hκ]

/-- **A plan serves every ladder with these lower ends, in any unit `κ`, and with narrower intervals.** -/
theorem fanAboveHumpBlocks_move {θ θ' ρ κ : ℝ} {e e' : Bool → ℕ → ℝ} {f f' : ℕ → ℝ} {s t : Bool × ℕ} (P : FanAboveHumpBlocksPlan N θ ρ e f s t) (H : RungsLadder G B N c) (hs : s.2 ≤ N) (ht : t.2 ≤ N) (hst : s ≠ t) (hρ : 0 ≤ ρ) (hκ : 0 < κ)
    (hf : ∀ i ≤ N, 0 ≤ f i ∧ κ * f i ≤ f' i ∧ θ' * f' i ≤ κ * (θ * f i)) (he : ∀ a, ∀ j < N, 0 ≤ e a j ∧ κ * e a j ≤ e' a j ∧ θ' * e' a j ≤ κ * (θ * e a j)) :
    ∃ W, ModesPlan G (FanAboveHumpBlocksNear N θ' e' f' c) B (c s.1 s.2) (c t.1 t.2) ρ W := by
  classical
  obtain ⟨M, G', c', W, H', hW⟩ := P
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin M → V, ∀ a, ∀ j ≤ N, φ (c' a j) = c a j := by
    refine ⟨fun v => if h : ∃ z : Bool × ℕ, z.2 ≤ N ∧ c' z.1 z.2 = v then c h.choose.1 h.choose.2 else c false 0, fun a j hj => ?_⟩
    have h : ∃ z : Bool × ℕ, z.2 ≤ N ∧ c' z.1 z.2 = c' a j := ⟨(a, j), hj, rfl⟩
    simp only [dite_eq_left h]
    obtain ⟨h1, h2⟩ := H'.inj _ _ _ _ h.choose_spec.1 hj h.choose_spec.2
    rw [h1, h2]
  have link : ∀ u v, BranchLink G' Finset.univ u v → BranchLink G B (φ u) (φ v) := fun u v huv => by
    rcases (H'.link _ _).1 huv with ⟨a, j, hj, rfl, rfl⟩ | ⟨a, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [hφ _ _ hj, hφ _ _ hj]; exact H.rung a hj
    · rw [hφ _ _ hj.le, hφ _ _ hj]; exact H.side a hj
    · rw [hφ _ _ hj.le, hφ _ _ hj]; exact (H.side a hj).symm
  have sideE : ∀ w : Sym2 V → ℝ, ∀ a, ∀ j < N, rungsSide c' (fun E => w (E.map φ) / κ) a j = rungsSide c w a j / κ := fun w a j hj => by
    simp only [rungsSide, Sym2.map_mk, hφ _ _ hj.le, hφ _ _ (Nat.succ_le_of_lt hj)]
  have rungE : ∀ w : Sym2 V → ℝ, ∀ i ≤ N, rungsRung c' (fun E => w (E.map φ) / κ) i = rungsRung c w i / κ := fun w i hi => by
    simp only [rungsRung, Sym2.map_mk, hφ _ _ hi]
  refine ⟨fun w => (W fun E => w (E.map φ) / κ).map φ, fun w w' => ?_, fun w => ?_, fun w hw Q hQ => ?_⟩
  · rcases hW.online (fun E => w (E.map φ) / κ) fun E => w' (E.map φ) / κ with k | ⟨p, E, k1, k2, ⟨x, hx, hxE⟩, k4⟩
    · left; rw [k]
    · exact Or.inr ⟨p.map φ, E.map φ, k1.map φ, k2.map φ, ⟨φ x, List.mem_map_of_mem hx, Sym2.mem_map.2 ⟨x, hxE, rfl⟩⟩, fun k => k4 (by rw [k])⟩
  · have k := hW.tour fun E => w (E.map φ) / κ
    refine ⟨?_, ?_, ?_, fun v => ?_⟩
    · rw [List.head?_map, k.head, Option.map_some, hφ _ _ hs]
    · rw [List.getLast?_map, k.last, Option.map_some, hφ _ _ ht]
    · exact (List.isChain_map φ).2 (k.chain.imp link)
    · rw [H.mem, List.mem_map]
      constructor
      · rintro ⟨u, -, rfl⟩
        obtain ⟨a, j, hj, rfl⟩ := (H'.mem u).1 (Finset.mem_univ u)
        exact ⟨a, j, hj, (hφ a j hj).symm⟩
      · rintro ⟨a, j, hj, rfl⟩
        exact ⟨c' a j, (k.mem _).2 (Finset.mem_univ _), hφ a j hj⟩
  · have near : FanAboveHumpBlocksNear N θ e f c' fun E => w (E.map φ) / κ := by
      refine ⟨fun i hi => ?_, fun a j hj => ?_⟩
      · rw [rungE w i hi, le_div_iff₀ hκ, div_le_iff₀ hκ]
        have := hf i hi; have := hw.1 i hi
        constructor <;> linarith
      · rw [sideE w a j hj, le_div_iff₀ hκ, div_le_iff₀ hκ]
        have := he a j hj; have := hw.2 a j hj
        constructor <;> linarith
    have nn := fanAboveHumpBlocks_near_nonneg H (fun i hi => (mul_nonneg hκ.le (hf i hi).1).trans (hf i hi).2.1) (fun a j hj => (mul_nonneg hκ.le (he a j hj).1).trans (he a j hj).2.1) hw
    have nn' := fanAboveHumpBlocks_near_nonneg H' (fun i hi => (hf i hi).1) (fun a j hj => (he a j hj).1) near
    obtain ⟨m, n, u, -, -, hc⟩ := fanAboveHump_use (x := s.2) (y := t.2) (b := s.1) (b' := t.1) H hs ht hQ
    obtain ⟨Q', q1, q2⟩ := u.tour H' hs ht hst
    have k1 := hW.cost _ near Q' q1
    have k2 := q2 (fun E => w (E.map φ) / κ) nn'
    have k3 : fanStatesCost N c' (fun E => w (E.map φ) / κ) m n = fanStatesCost N c w m n / κ := by
      unfold fanStatesCost
      rw [add_div, Finset.sum_div, Finset.sum_div]
      congr 1
      · exact Finset.sum_congr rfl fun j hj => by rw [sideE w _ j (Finset.mem_range.1 hj), sideE w _ j (Finset.mem_range.1 hj)]; ring
      · exact Finset.sum_congr rfl fun i hi => by rw [rungE w i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]; ring
    rw [fanAboveHumpBlocks_map φ hκ.ne' w]
    calc κ * walkWeight (fun E => w (E.map φ) / κ) (W fun E => w (E.map φ) / κ) ≤ κ * (ρ * (fanStatesCost N c w m n / κ)) := mul_le_mul_of_nonneg_left (k1.trans (mul_le_mul_of_nonneg_left (k2.trans k3.le) hρ)) hκ.le
      _ = ρ * fanStatesCost N c w m n := by field_simp
      _ ≤ ρ * walkWeight w Q := mul_le_mul_of_nonneg_left (hc w nn) hρ

/-- The same with the ladder of the first plan. -/
theorem fanAboveHumpBlocks_shrink {N : ℕ} {θ θ' ρ κ : ℝ} {e e' : Bool → ℕ → ℝ} {f f' : ℕ → ℝ} {s t : Bool × ℕ} (P : FanAboveHumpBlocksPlan N θ ρ e f s t) (hs : s.2 ≤ N) (ht : t.2 ≤ N) (hst : s ≠ t) (hρ : 0 ≤ ρ) (hκ : 0 < κ)
    (hf : ∀ i ≤ N, 0 ≤ f i ∧ κ * f i ≤ f' i ∧ θ' * f' i ≤ κ * (θ * f i)) (he : ∀ a, ∀ j < N, 0 ≤ e a j ∧ κ * e a j ≤ e' a j ∧ θ' * e' a j ≤ κ * (θ * e a j)) : FanAboveHumpBlocksPlan N θ' ρ e' f' s t := by
  obtain ⟨M, G, c, W, H, -⟩ := id P
  obtain ⟨W', h⟩ := fanAboveHumpBlocks_move P H hs ht hst hρ hκ hf he
  exact ⟨M, G, c, W', H, h⟩

/-- **From a plan to an instance and a rule.** -/
theorem fanAboveHumpBlocks_ratio {n : ℕ} {θ ρ : ℝ} (h1 : 1 ≤ θ) (hρ : 0 < ρ) {e : Bool → ℕ → ℝ} {f : ℕ → ℝ} (hf : ∀ i, 0 < f i) (he : ∀ a, ∀ j < n, 0 < e a j) {b b' : Bool} {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) (P : FanAboveHumpBlocksPlan n θ ρ e f (b, x) (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ E, I.hi E = θ * I.lo E) ∧ (∀ i ≤ n, rungsRung c I.lo i = f i) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = e a j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ (∃ W, ModesGlobal I ρ W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule ρ) J ∧ ratio (fanAboveLastRule ρ) J ≤ ρ := by
  have pos : ∀ a j, 0 < (if j < n then e a j else 1) := fun a j => by split_ifs with h; exacts [he a j h, one_pos]
  obtain ⟨I, c, H, hv, hhi, e1, e2, e3, g1, g2⟩ := fanAboveHumpLook_instance (n := n) hf (pos false) (pos true) h1 hx hy hne
  have side : ∀ a, ∀ j < n, rungsSide c I.lo a j = e a j := fun a j hj => by
    cases a
    exacts [(e3 j hj).trans (ite_eq_left hj), (e2 j hj).trans (ite_eq_left hj)]
  obtain ⟨W, hW⟩ := fanAboveHumpBlocks_move (κ := 1) (θ' := θ) (e' := e) (f' := f) P H hx hy hne hρ.le one_pos (fun i _ => ⟨(hf i).le, by rw [one_mul], by rw [one_mul]⟩) fun a j hj => ⟨(he a j hj).le, by rw [one_mul], by rw [one_mul]⟩
  dsimp only at hW
  rw [← g1, ← g2] at hW
  have gl : ModesGlobal I ρ W := opposite_global le_rfl hW fun w hw => by
    refine ⟨fun i hi => ?_, fun a j hj => ?_⟩
    · have k : I.lo s(c false i, c true i) ≤ rungsRung c w i ∧ rungsRung c w i ≤ I.hi s(c false i, c true i) := hw _ (H.rung false hi).1
      rw [hhi, show I.lo s(c false i, c true i) = f i from e1 i hi] at k
      exact k
    · have k : I.lo s(c a j, c a (j + 1)) ≤ rungsSide c w a j ∧ rungsSide c w a j ≤ I.hi s(c a j, c a (j + 1)) := hw _ (H.side _ hj).1
      rw [hhi, show I.lo s(c a j, c a (j + 1)) = e a j from side a j hj] at k
      exact k
  refine ⟨I, c, H, hv, hhi, e1, side, g1, g2, ⟨W, gl⟩, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) hρ ⟨_, gl⟩

/-- A plan for an instance is a plan for its lower ends. -/
theorem fanAboveHumpBlocks_of_global {n : ℕ} {θ ρ : ℝ} {e : Bool → ℕ → ℝ} {f : ℕ → ℝ} {s t : Bool × ℕ} {I : Known} {c : Bool → ℕ → Fin I.n} (H : RungsLadder I.G Finset.univ n c) (hhi : ∀ E, I.hi E = θ * I.lo E) (e1 : ∀ i ≤ n, rungsRung c I.lo i = f i) (e2 : ∀ a, ∀ j < n, rungsSide c I.lo a j = e a j)
    (g1 : I.s = c s.1 s.2) (g2 : I.t = c t.1 t.2) (h : ∃ W, ModesGlobal I ρ W) : FanAboveHumpBlocksPlan n θ ρ e f s t := by
  obtain ⟨W, hW⟩ := h
  have hR : BranchLink I.G Finset.univ = I.G.Adj := by funext a b; simp [BranchLink]
  refine ⟨I.n, I.G, c, W, H, hW.online, fun w => ?_, fun w hw P hP => hW.cost w (fun E hE => ?_) P ?_⟩
  · obtain ⟨k1, k2, k3, k4⟩ := hW.tour w
    exact ⟨k1.trans (by rw [g1]), k2.trans (by rw [g2]), hR ▸ k3, fun v => ⟨fun _ => Finset.mem_univ v, fun _ => k4 v⟩⟩
  · induction E with | h u v => ?_
    rw [hhi]
    rcases (H.link u v).1 ⟨hE, Finset.mem_univ _, Finset.mem_univ _⟩ with ⟨a, j, hj, rfl, rfl⟩ | ⟨a, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [rungs_rung (c := c) w a j, rungs_rung (c := c) I.lo a j, e1 j hj]; exact hw.1 j hj
    · have := hw.2 a j hj; rw [← e2 a j hj] at this; exact this
    · rw [Sym2.eq_swap]; have := hw.2 a j hj; rw [← e2 a j hj] at this; exact this
  · exact ⟨hP.head.trans (by rw [g1]), hP.last.trans (by rw [g2]), hR ▸ hP.chain, fun v => (hP.mem v).2 (Finset.mem_univ v)⟩

/-! ### Sizes `2 ^ min(j, n - j)` -/

omit [DecidableEq V] in
/-- **The two round trips are short.** -/
theorem fanAboveHumpBlocks_short {n : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) {e : Bool → ℕ → ℝ} (h : 2 * L + N = n) (he : ∀ a, ∀ j < n, e a j ≤ 2 ^ min j (n - j)) {c : Bool → ℕ → V} (hw : FanAboveHumpBlocksNear n θ e (fun i => 2 ^ min i (n - i)) c w) :
    fanAboveHumpBlocksOut n L N c w ≤ 9 * θ * 2 ^ L := by
  have side : ∀ a, ∀ j < n, rungsSide c w a j ≤ θ * 2 ^ min j (n - j) := fun a j hj => (hw.2 a j hj).2.trans (mul_le_mul_of_nonneg_left (he a j hj) hθ)
  have r0 := (hw.1 0 (Nat.zero_le _)).2
  have r1 := (hw.1 L (by omega)).2
  have r2 := (hw.1 (L + N) (by omega)).2
  have r3 := (hw.1 n le_rfl).2
  dsimp only at r0 r1 r2 r3
  rw [show min 0 (n - 0) = 0 by omega, pow_zero] at r0
  rw [show min L (n - L) = L by omega] at r1
  rw [show min (L + N) (n - (L + N)) = L by omega] at r2
  rw [show min n (n - n) = 0 by omega, pow_zero] at r3
  have s1 : ∑ j ∈ Finset.range L, (rungsSide c w false j + rungsSide c w true j) ≤ 2 * θ * (2 ^ L - 1) := by
    have g : ∀ M ≤ L, ∑ j ∈ Finset.range M, (rungsSide c w false j + rungsSide c w true j) ≤ 2 * θ * (2 ^ M - 1) := fun M => by
      induction M with
      | zero => intro _; simp
      | succ M ih =>
        intro hM
        rw [Finset.sum_range_succ]
        have a := side false M (by omega)
        have b := side true M (by omega)
        rw [show min M (n - M) = M by omega] at a b
        have := ih (by omega)
        rw [pow_succ]; linarith
    exact g L le_rfl
  have s2 : ∑ j ∈ Finset.Ico (L + N) n, (rungsSide c w false j + rungsSide c w true j) ≤ 2 * θ * (2 ^ (L + 1) - 2) := by
    have g : ∀ M ≤ L, ∑ j ∈ Finset.Ico (n - M) n, (rungsSide c w false j + rungsSide c w true j) ≤ 2 * θ * (2 ^ (M + 1) - 2) := fun M => by
      induction M with
      | zero => intro _; simp
      | succ M ih =>
        intro hM
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), show n - (M + 1) + 1 = n - M by omega]
        have a := side false (n - (M + 1)) (by omega)
        have b := side true (n - (M + 1)) (by omega)
        rw [show min (n - (M + 1)) (n - (n - (M + 1))) = M + 1 by omega] at a b
        have := ih (by omega)
        rw [pow_succ _ (M + 1)]; linarith
    have := g L le_rfl
    rwa [show n - L = L + N by omega] at this
  have p : (0 : ℝ) ≤ θ * 2 ^ L := by positivity
  unfold fanAboveHumpBlocksOut fanAboveHumpTwoBefore fanAboveHumpTwoBehind
  rw [pow_succ] at s2
  linarith

/-- **Long ladders from short ones.**  `n ≥ 2 k`, `L = n / 2 - k`; the window has the columns `L, …, n - L`, so `2 k` or `2 k + 1` gaps.  The side links of the gaps in the window are at least `κ` times their size, all others have any length up to their size.  Plans with ratio `ρ ≤ 2` for the window, for all its pairs, give a plan with ratio `ρ + δ` for the whole ladder, if `128 ϑ ≤ δ κ 2 ^ k`. -/
theorem fanAboveHumpBlocks_long {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) {θ ρ δ κ : ℝ} (h1 : 1 ≤ θ) (hρ : 0 ≤ ρ) (hρ2 : ρ ≤ 2) (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (big : 128 * θ ≤ δ * κ * 2 ^ k) {e : Bool → ℕ → ℝ} (he : ∀ a, ∀ j < n, 0 < e a j ∧ e a j ≤ 2 ^ min j (n - j))
    (mid : ∀ a j, n / 2 - k ≤ j → j < n - (n / 2 - k) → κ * 2 ^ min j (n - j) ≤ e a j)
    (win : ∀ s t : Bool × ℕ, s.2 ≤ n - 2 * (n / 2 - k) → t.2 ≤ n - 2 * (n / 2 - k) → s ≠ t → FanAboveHumpBlocksPlan (n - 2 * (n / 2 - k)) θ ρ (fun a j => e a (n / 2 - k + j) / 2 ^ (n / 2 - k)) (fun i => 2 ^ min i (n - 2 * (n / 2 - k) - i)) s t)
    {b b' : Bool} {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) : FanAboveHumpBlocksPlan n θ (ρ + δ) e (fun i => 2 ^ min i (n - i)) (b, x) (b', y) := by
  obtain ⟨L, hL⟩ : ∃ L, L = n / 2 - k := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = n - 2 * L := ⟨_, rfl⟩
  rw [← hL] at mid win
  rw [← hN] at win
  have pos : ∀ a j, 0 < (if j < n then e a j else 1) := fun a j => by split_ifs with h; exacts [(he a j h).1, one_pos]
  obtain ⟨I, c, H, -, -, -, -, -, -, -⟩ := fanAboveHumpLook_instance (n := n) (r := fun _ => 1) (fun _ => one_pos) (pos false) (pos true) h1 hx hy hne
  have pL : (0 : ℝ) < 2 ^ L := by positivity
  have size : ∀ i ≤ N, (2 : ℝ) ^ min (L + i) (n - (L + i)) = 2 ^ L * 2 ^ min i (N - i) := fun i hi => by rw [← pow_add]; congr 1; omega
  have nn : ∀ w, FanAboveHumpBlocksNear n θ e (fun i => 2 ^ min i (n - i)) c w → ∀ u v, BranchLink I.G Finset.univ u v → 0 ≤ w s(u, v) := fun w hw => fanAboveHumpBlocks_near_nonneg H (fun i _ => by positivity) (fun a j hj => (he a j hj).1.le) hw
  have ne : c b x ≠ c b' y := fun h => hne (by obtain ⟨h1, h2⟩ := H.inj _ _ _ _ hx hy h; rw [h1, h2])
  suffices P : ∃ W, ModesPlan I.G (FanAboveHumpBlocksNear n θ e (fun i => 2 ^ min i (n - i)) c) Finset.univ (c b x) (c b' y) (ρ + δ) W by
    obtain ⟨W, hW⟩ := P
    exact ⟨I.n, I.G, c, W, H, hW⟩
  refine fanAboveHumpBlocks_plan (L := L) (N := N) (δ := δ) (Ok := FanAboveHumpBlocksNear n θ e (fun i => 2 ^ min i (n - i)) c) H nn (by omega) (by omega) hx hy hne hρ (fun d d' X hX Y hY hXY => ?_) fun w hw Q hQ => ?_
  · obtain ⟨W, hW⟩ := fanAboveHumpBlocks_move (κ := 2 ^ L) (θ' := θ) (e' := fun a j => e a (L + j)) (f' := fun i => 2 ^ min (L + i) (n - (L + i))) (win (d, X) (d', Y) hX hY hXY) (fanAboveHumpBlocks_window H (show L + N ≤ n by omega)) hX hY hXY hρ pL
      (fun i hi => ⟨by positivity, (size i hi).ge, by rw [size i hi]; exact le_of_eq (by ring)⟩)
      fun a j hj => ⟨div_nonneg (he a _ (by omega)).1.le pL.le, by rw [mul_div_cancel₀ _ pL.ne'], by rw [mul_left_comm, mul_div_cancel₀ _ pL.ne']⟩
    exact ⟨W, hW.online, hW.tour, fun w hw => hW.cost w ⟨fun i hi => hw.1 (L + i) (by omega), fun a j hj => hw.2 a (L + j) (by omega)⟩⟩
  · have M1 : min (n / 2) (n - n / 2) = L + k := by omega
    obtain ⟨i, hi⟩ : ∃ i, n / 2 = i + 1 := ⟨n / 2 - 1, by omega⟩
    have κ1 : κ ≤ 1 := by
      have := (mid false (n / 2) (by omega) (by omega)).trans (he false _ (by omega)).2
      exact le_of_mul_le_mul_right (this.trans (one_mul _).ge) (by positivity)
    have half : (2 : ℝ) ^ (L + k) = 2 * 2 ^ (L + k - 1) := by rw [← pow_succ']; congr 1; omega
    have pp : (0 : ℝ) < 2 ^ (L + k - 1) := by positivity
    have low : κ * 2 ^ (L + k - 1) ≤ walkWeight w Q := by
      refine fanAboveHumpBlocks_low (nn w hw) ne (H.node false (show i + 1 ≤ n by omega)) (by positivity) (fun z hz => ?_) hQ
      have s1 := (mid false (i + 1) (by omega) (by omega)).trans (hw.2 false (i + 1) (by omega)).1
      have s2 := (mid false i (by omega) (by omega)).trans (hw.2 false i (by omega)).1
      have s3 := (hw.1 (i + 1) (by omega)).1
      dsimp only at s3
      rw [← hi, M1, half] at s1 s3
      rw [show min i (n - i) = L + k - 1 by omega] at s2
      have q1 : κ * 2 ^ (L + k - 1) ≤ 2 ^ (L + k - 1) := mul_le_of_le_one_left pp.le κ1
      have q2 : 0 ≤ κ * 2 ^ (L + k - 1) := by positivity
      rw [hi] at s1 s3
      rcases (H.link _ _).1 hz with ⟨a, j, hj, e1, rfl⟩ | ⟨a, j, hj, ⟨e1, rfl⟩ | ⟨e1, rfl⟩⟩
      · obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ (by omega) hj e1
        rw [rungs_rung (c := c) w false (i + 1)]; linarith
      · obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ (by omega) hj.le e1
        show _ ≤ rungsSide c w false (i + 1)
        linarith
      · obtain ⟨rfl, k2⟩ := H.inj _ _ _ _ (by omega) hj e1
        obtain rfl : i = j := by omega
        rw [Sym2.eq_swap]; exact s2
    have sh := fanAboveHumpBlocks_short (by linarith) (show 2 * L + N = n by omega) (fun a j hj => (he a j hj).2) hw
    have t0 : 0 ≤ θ * 2 ^ L := by positivity
    have q0 : 0 ≤ 9 * θ * 2 ^ L := by linarith
    have q1 : (2 * ρ + 3) * fanAboveHumpBlocksOut n L N c w ≤ 7 * (9 * θ * 2 ^ L) := (mul_le_mul_of_nonneg_left sh (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) q0)
    have q2 : 128 * θ * 2 ^ L ≤ 2 * (δ * (κ * 2 ^ (L + k - 1))) := by
      have := mul_le_mul_of_nonneg_right big pL.le
      rw [show δ * κ * 2 ^ k * 2 ^ L = δ * κ * 2 ^ (L + k) by rw [pow_add]; ring, half] at this
      linarith
    have q3 := mul_le_mul_of_nonneg_left low hδ
    linarith

/-- **All side links at least `κ` times their size: one constant for all pairs of the ladders with `n` gaps.** -/
def FanAboveHumpBlocksClass (n : ℕ) (θ ρ κ : ℝ) : Prop :=
  ∀ e : Bool → ℕ → ℝ, (∀ a, ∀ j < n, 0 < e a j ∧ κ * 2 ^ min j (n - j) ≤ e a j ∧ e a j ≤ 2 ^ min j (n - j)) → ∀ s t : Bool × ℕ, s.2 ≤ n → t.2 ≤ n → s ≠ t → FanAboveHumpBlocksPlan n θ ρ e (fun i => 2 ^ min i (n - i)) s t

/-- **Two lengths decide all longer ones**: a constant `ρ` for `2 k` and `2 k + 1` gaps gives `ρ + δ` for every `n ≥ 2 k`, and there the side links outside the window may even have any length. -/
theorem fanAboveHumpBlocks_two_lengths {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) {θ ρ δ κ : ℝ} (h1 : 1 ≤ θ) (hρ : 0 ≤ ρ) (hρ2 : ρ ≤ 2) (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (big : 128 * θ ≤ δ * κ * 2 ^ k) (c0 : FanAboveHumpBlocksClass (2 * k) θ ρ κ) (c1 : FanAboveHumpBlocksClass (2 * k + 1) θ ρ κ)
    {e : Bool → ℕ → ℝ} (he : ∀ a, ∀ j < n, 0 < e a j ∧ e a j ≤ 2 ^ min j (n - j)) (mid : ∀ a j, n / 2 - k ≤ j → j < n - (n / 2 - k) → κ * 2 ^ min j (n - j) ≤ e a j)
    {b b' : Bool} {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) : FanAboveHumpBlocksPlan n θ (ρ + δ) e (fun i => 2 ^ min i (n - i)) (b, x) (b', y) := by
  refine fanAboveHumpBlocks_long hk hn h1 hρ hρ2 hδ hκ big he mid (fun s t hs ht hst => ?_) hx hy hne
  have C : FanAboveHumpBlocksClass (n - 2 * (n / 2 - k)) θ ρ κ := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rwa [show n - 2 * (n / 2 - k) = 2 * k by omega]
    · rwa [show n - 2 * (n / 2 - k) = 2 * k + 1 by omega]
  refine C _ (fun a j hj => ?_) s t hs ht hst
  generalize n / 2 - k = L at *
  have pL : (0 : ℝ) < 2 ^ L := by positivity
  have size : (2 : ℝ) ^ min (L + j) (n - (L + j)) = 2 ^ min j (n - 2 * L - j) * 2 ^ L := by rw [← pow_add]; congr 1; omega
  have k1 := he a (L + j) (by omega)
  have k2 := mid a (L + j) (by omega) (by omega)
  rw [size] at k1 k2
  exact ⟨div_pos k1.1 pL, by rw [le_div_iff₀ pL]; linarith, by rw [div_le_iff₀ pL]; exact k1.2⟩

/-- **Item (2) for all `n` from its cases `n = 36` and `n = 37`**: side links at least a quarter of their size, `ϑ ≤ 15/4`; ratio `199/100` for all `n ≥ 36` if it is `198/100` for these two. -/
theorem fanAboveHumpBlocks_quarter {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) (c0 : FanAboveHumpBlocksClass 36 θ (198 / 100) (1 / 4)) (c1 : FanAboveHumpBlocksClass 37 θ (198 / 100) (1 / 4)) {n : ℕ} (hn : 36 ≤ n) : FanAboveHumpBlocksClass n θ (199 / 100) (1 / 4) := by
  intro e he s t hs ht hst
  have := fanAboveHumpBlocks_two_lengths (k := 18) (δ := 1 / 100) (by norm_num) hn h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith) c0 c1 (fun a j hj => ⟨(he a j hj).1, (he a j hj).2.2⟩) (fun a j _ hj => (he a j (by omega)).2.1) hs ht (b := s.1) (b' := t.1) hst
  norm_num at this ⊢
  exact this

/-! ### Middle side links near their size, all others of any length -/

/-- `n = 3`, full-size links, as a plan. -/
theorem fanAboveHumpBlocks_three {b b' : Bool} {x y : ℕ} (hx : x ≤ 3) (hy : y ≤ 3) (hne : (b, x) ≠ (b', y)) : FanAboveHumpBlocksPlan 3 (15 / 4) (199 / 100) (fun _ j => 2 ^ min j (3 - j)) (fun i => 2 ^ min i (3 - i)) (b, x) (b', y) := by
  obtain ⟨I, c, H, -, -, -, -, -, -, -⟩ := fanAboveHumpLook_instance (n := 3) (r := fun _ => 1) (α := fun _ => 1) (β := fun _ => 1) (θ := 1) (fun _ => one_pos) (fun _ => one_pos) (fun _ => one_pos) le_rfl hx hy hne
  have box : ∀ w, FanAboveHumpBlocksNear 3 (15 / 4) (fun _ j => 2 ^ min j (3 - j)) (fun i => 2 ^ min i (3 - i)) c w → FanAboveHumpLongBox (fanAboveHumpLongWeight (fun a j => c (a ^^ b) j) w) 0 fanAboveHumpLongBoxThree := fun w hw => by
    refine fanAboveHumpLong_box_three (fun i hi => ?_) fun a j hj => ?_
    · have f : rungsRung (fun a j => c (a ^^ b) j) w i = rungsRung c w i := by
        cases b
        · rfl
        · exact congrArg w Sym2.eq_swap
      rw [fanAboveHumpLong_rung, f]
      have := hw.1 i hi
      dsimp only at this
      constructor <;> linarith
    · rw [fanAboveHumpLong_side, show rungsSide (fun a j => c (a ^^ b) j) w a j = rungsSide c w (a ^^ b) j from rfl]
      have := hw.2 (a ^^ b) j hj
      dsimp only at this
      constructor <;> linarith
  have nn : ∀ w, FanAboveHumpBlocksNear 3 (15 / 4) (fun _ j => 2 ^ min j (3 - j)) (fun i => 2 ^ min i (3 - i)) c w → ∀ u v, BranchLink I.G Finset.univ u v → 0 ≤ w s(u, v) := fun w hw => fanAboveHumpBlocks_near_nonneg H (fun i _ => by positivity) (fun a j _ => by positivity) hw
  have plan : ∃ W, ModesPlan I.G (FanAboveHumpBlocksNear 3 (15 / 4) (fun _ j => 2 ^ min j (3 - j)) (fun i => 2 ^ min i (3 - i)) c) Finset.univ (c b x) (c b' y) (((199 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) W := by
    by_cases k : x = 0 ∧ y = 3 ∧ b' ≠ b
    · obtain ⟨rfl, rfl, k⟩ := k
      exact fanAboveHumpLong_table H (by norm_num) (by norm_num) fanAboveHumpLong_cuts_three fanAboveHumpAll_three_ok hx hy
        (by have : (b' ^^ b) = true := by revert k; cases b <;> cases b' <;> decide
            rw [this]; decide) box nn
    · exact fanAboveHumpLong_table H (by norm_num) (by norm_num) fanAboveHumpLong_cuts_three fanAboveHumpLong_three_ok hx hy
        ((fanAboveHumpLong_three_any _ ⟨x, by omega⟩ ⟨y, by omega⟩ (fanAboveHumpLong_ne hne)).resolve_left fun h => k ⟨h.1, h.2.1, by rintro rfl; simp at h⟩) box nn
  obtain ⟨W, hW⟩ := plan
  push_cast at hW
  exact ⟨I.n, I.G, c, W, H, hW⟩

/-- **Side links at least `4 ϑ / 15` of their size, any `n ≥ 3`, all pairs**: ratio `39/20`, and `199/100` for `n = 3`. -/
theorem fanAboveHumpBlocks_full {n : ℕ} (hn : 3 ≤ n) {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 199 / 100 ∧ (n ≠ 3 → ρ = 39 / 20) ∧ FanAboveHumpBlocksClass n θ ρ (4 / 15 * θ) := by
  have key : ∀ ρ : ℝ, 0 ≤ ρ → (∀ s t : Bool × ℕ, s.2 ≤ n → t.2 ≤ n → s ≠ t → FanAboveHumpBlocksPlan n (15 / 4) ρ (fun _ j => 2 ^ min j (n - j)) (fun i => 2 ^ min i (n - i)) s t) → FanAboveHumpBlocksClass n θ ρ (4 / 15 * θ) := fun ρ hρ P e he s t hs ht hst => by
    have pp : ∀ i : ℕ, (0 : ℝ) < 2 ^ min i (n - i) := fun i => by positivity
    refine fanAboveHumpBlocks_shrink (P s t hs ht hst) hs ht hst hρ (show 0 < 4 / 15 * θ by linarith) (fun i _ => ⟨(pp i).le, ?_, le_of_eq (by ring)⟩) fun a j hj => ⟨(pp j).le, (he a j hj).2.1, ?_⟩
    · exact mul_le_of_le_one_left (pp i).le (by linarith)
    · have := mul_le_mul_of_nonneg_left (he a j hj).2.2 (show 0 ≤ θ by linarith)
      linarith
  by_cases h3 : n = 3
  · subst h3
    exact ⟨199 / 100, by norm_num, le_rfl, fun h => absurd rfl h, key _ (by norm_num) fun s t hs ht hst => fanAboveHumpBlocks_three (b := s.1) (b' := t.1) hs ht hst⟩
  · refine ⟨39 / 20, by norm_num, by norm_num, fun _ => rfl, key _ (by norm_num) fun s t hs ht hst => ?_⟩
    rcases Nat.mod_two_eq_zero_or_one n with o | o
    · obtain ⟨I, c, H, -, h0, e1, e2, g1, g2, W, -⟩ := fanAboveHumpEvenBoth_all_pairs (by omega) o (show (1 : ℝ) ≤ 15 / 4 by norm_num) le_rfl s.1 t.1 hs ht hst
      exact fanAboveHumpBlocks_of_global H h0 e1 e2 g1 g2 W
    · obtain ⟨I, c, H, -, h0, e1, e2, g1, g2, W, -⟩ := fanAboveHumpOddBoth_all_pairs (by omega) o (show (1 : ℝ) ≤ 15 / 4 by norm_num) le_rfl s.1 t.1 hs ht hst
      exact fanAboveHumpBlocks_of_global H h0 e1 e2 g1 g2 W

/-- **What is left**: a side link of one of the (at most `29`) gaps `j` with `n / 2 - 14 ≤ j < n - (n / 2 - 14)` is shorter than `4 ϑ / 15` of its size. -/
def FanAboveHumpBlocksLeft (n : ℕ) (θ : ℝ) (e : Bool → ℕ → ℝ) : Prop := ∃ a j, n / 2 - 14 ≤ j ∧ j < n - (n / 2 - 14) ∧ e a j < 4 / 15 * θ * 2 ^ min j (n - j)

/-- What is left was open before: not all side links have their full size. -/
theorem fanAboveHumpBlocks_left_old {n : ℕ} {θ : ℝ} (h2 : θ ≤ 15 / 4) {e : Bool → ℕ → ℝ} (h : FanAboveHumpBlocksLeft n θ e) : ∃ a, ∃ j < n, e a j < 2 ^ min j (n - j) := by
  obtain ⟨a, j, -, hj, h⟩ := h
  exact ⟨a, j, by omega, h.trans_le (mul_le_of_le_one_left (by positivity) (by linarith))⟩

/-- **Every `n ≥ 3`, all pairs `s ≠ t`, one constant, outside `FanAboveHumpBlocksLeft`.**  Rungs `2 ^ min(i, n - i)`; the side links of the middle gaps are at least `4 ϑ / 15` of their size, those of all other gaps have **any** length up to their size: ratio at most `199/100` for `1 ≤ ϑ ≤ 15/4`. -/
theorem fanAboveHumpBlocks_middle {n : ℕ} (hn : 3 ≤ n) {θ : ℝ} (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) {e : Bool → ℕ → ℝ} (he : ∀ a, ∀ j < n, 0 < e a j ∧ e a j ≤ 2 ^ min j (n - j)) (left : ¬FanAboveHumpBlocksLeft n θ e)
    (b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ E, I.hi E = θ * I.lo E) ∧ (∀ i ≤ n, rungsRung c I.lo i = 2 ^ min i (n - i)) ∧ (∀ a, ∀ j < n, rungsSide c I.lo a j = e a j) ∧
      I.s = c b x ∧ I.t = c b' y ∧ ∃ ρ ≤ (199 / 100 : ℝ), (∃ W, ModesGlobal I ρ W) ∧ ∀ J : Instance, J.known = I → Solves (fanAboveLastRule ρ) J ∧ ratio (fanAboveLastRule ρ) J ≤ ρ := by
  have mid : ∀ a j, n / 2 - 14 ≤ j → j < n - (n / 2 - 14) → 4 / 15 * θ * 2 ^ min j (n - j) ≤ e a j := fun a j h h' => not_lt.1 fun k => left ⟨a, j, h, h', k⟩
  obtain ⟨ρ, r0, r1, P⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 199 / 100 ∧ FanAboveHumpBlocksPlan n θ ρ e (fun i => 2 ^ min i (n - i)) (b, x) (b', y) := by
    rcases Nat.lt_or_ge n 28 with h | h
    · obtain ⟨ρ, r0, r1, -, C⟩ := fanAboveHumpBlocks_full hn h1 h2
      exact ⟨ρ, r0, r1, C e (fun a j hj => ⟨(he a j hj).1, mid a j (by omega) (by omega), (he a j hj).2⟩) _ _ hx hy hne⟩
    · obtain ⟨ρ, -, -, r, C0⟩ := fanAboveHumpBlocks_full (n := 2 * 14) (by norm_num) h1 h2
      obtain ⟨ρ', -, -, r', C1⟩ := fanAboveHumpBlocks_full (n := 2 * 14 + 1) (by norm_num) h1 h2
      obtain rfl := r (by norm_num)
      obtain rfl := r' (by norm_num)
      exact ⟨39 / 20 + 1 / 25, by norm_num, by norm_num, fanAboveHumpBlocks_two_lengths (k := 14) (by norm_num) h h1 (by norm_num) (by norm_num) (by norm_num) (by linarith) (by norm_num; linarith) C0 C1 he mid hx hy hne⟩
  obtain ⟨I, c, H, hv, h0, e1, e2, g1, g2, W, k⟩ := fanAboveHumpBlocks_ratio h1 r0 (fun i => by positivity) (fun a j hj => (he a j hj).1) hx hy hne P
  exact ⟨I, c, H, hv, h0, e1, e2, g1, g2, ρ, r1, W, k⟩

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveHumpBlocks
