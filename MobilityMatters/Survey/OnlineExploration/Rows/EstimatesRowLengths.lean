module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFullCuts

@[expose] public section

/-!
# Online exploration, variant `estimates`: a ratio below `2` at `ϑ = 2` on trees whose rows have different lengths, with full, three-link and two-link cuts

Hub task #7592 (continues #7582, `EstimatesFullCuts`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem
is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  What is shown is that more families of graphs cannot prove it at `ϑ = 2`.

## Results

1. **Trees of rows** (`rowLengths_tree`): a box is a row of any number of boxes, or a single link.  The boxes of one row may have different lengths, depths and weights; each row has its own weight `o` for its cuts, at most `5/9` of the weight of the cuts beside it.  The inner cuts are full, have three links or are
   pairs, in any order.  `fullCutsRule` of `EstimatesFullCuts` has ratio at most `2 - 1/(1.5 · 10^11)`.  The constant depends on no length, depth or weight.
2. **Levels** (`rowLengths_levels`), a special case: all rows of a level have cuts of weight `o n`, with `o (n + 1) ≥ 9/5 o n`, and **each row has a length of its own**.  This is items (1) and (2) of the task.  `rowLengths_exists`: all lengths occur side by side in one row, at every depth.
3. **No family of these instances, or of those of `EstimatesFullCuts`, `EstimatesPortPlans` and `EstimatesThreeRow`, proves row E2 at `ϑ = 2`** (`rowLengths_no_family`).

**The constant is tiny**, and so is the band `1 + 10^-10` for the lower ends in one row; both are those of `EstimatesFullCuts` and not optimised.  **Not reached**: item (3), one-sided cuts.

## Why it works

*What compares different parts.*  A part has the numbers `L` (what a round trip costs more), `g` (what a walk gains) and `κ` (what closed tours cost more offline).  `fullCuts_light` asks for one `r` and one `d` with `r ≤ threeGain (L i) (g i)` and `-d ≤ κ i` for all parts, so the worst part counts `N` times.
`fullCuts_long` asks for `L i + g i ≤ 23/20 o` and `κ i ≥ 3/10 o` at every inner part.  Beside short rows, a long row has an `L i` far above `o`; beside long rows, a short one may have `κ i = -o`.

*The invariant* (`RowLengthsInv`): `g ≥ 2/10^5 L`, `g ≥ (L - κ)/100`, and `κ ≥ -o'` for the next weight `o'`.  No length occurs in it, and there are no classes of levels as in `fullCuts_levels_good`: one invariant holds for every row.

*One level up* (`rowLengths_box`).  `rowLengths_light` adds up the gains and the gaps of the parts.  `rowLengths_long` allows inner parts that do not fit (`RowLengthsOdd`): in the comparison with the offline walk each is charged `L i / 2 + 13/10 o` (`rowLengthsLoss`), and the row still gains `149/10000 o` per cut if these charges
are at most `N o / 400`.  If they are more, `rowLengths_light` is enough, since each such part gains at least `10^-6` of its charge above its share (`RowLengthsInv.gain_odd`).  Many full cuts make the round trip cheaper, as in `EstimatesFullCuts`; a row of fewer than `1000` boxes lives on the gain at its first cut.

## Program, not a Lean proof

The step from parts to row was checked with exact rationals: 3024 rows in random nested trees with lengths `0`, `1`, `2`, `250`, `251` and `10^6` mixed, and 22800 rows of lengths up to `10^9` whose parts lie at the corners of the invariant.  It held in all of them.

## Status

| source | Lean | status |
|---|---|---|
| (none) the bound for tours changes by at most the sum of the changes of the parts | `rowLengths_shift` | PROVED (hypothesis: the three numbers of part `i` change by at most `a i`) |
| (none) a row of unequal parts with the least-link bound is a part | `rowLengths_light` | PROVED (hypotheses: `ThreeLayout`, the parts are `FullCutsPart`, `t ≤ 201/100 o`, and the bounds on `g'`, `L'`, `κ'`) |
| (none) a long row with few full cuts and few parts that do not fit is a part | `rowLengths_long` | PROVED (hypotheses: `ThreeLayout`, the parts are `FullCutsPart`, `t ≤ 201/100 o`, inner parts have two ports, bonus sum `≤ N/8000`, charges `≤ N o/400`, `κ ≥ 0` at both ends, and the bounds on `g'`, `L'`, `κ'`) |
| (none) nested rows of such rows; ratio at most `2 - 1/(1.5 · 10^11)` | `RowLengthsNest.part`, `RowLengthsChain.plan`, `rowLengths_nested` | PROVED (hypothesis: `RowLengthsNest`, or an instance that is `RowLengthsNested`) |
| (none) the gain of one part under the invariant | `RowLengthsInv.gain`, `RowLengthsInv.gain_odd`, `RowLengthsInv.gain_gap` | PROVED (hypotheses: `0 < o`, `RowLengthsInv`; for `gain_odd` that the part does not fit) |
| (none) a row of boxes keeps the invariant, for any lengths and any next weight | `rowLengths_box` | PROVED (hypotheses: the boxes keep it, `0 < o`, `9/5 o ≤ o'`, `ThreePattern`, lower ends in the band) |
| (none) trees of rows with any lengths and weights | `rowLengths_tree` | PROVED (hypothesis: `RowLengthsTree`) |
| (none) a row of boxes is a row of parts, any lengths | `rowLengths_box_row` | PROVED (hypotheses: every box has numbers satisfying `Inv` and is `RowLengthsGood`, `0 < o`, the glue weights in `[1, fullCutsBand]`, `ThreePattern`, `9/5 o ≤ H'`) |
| (none) the levels of `EstimatesFullCuts` are a special case | `rowLengths_of_fullCuts` | PROVED (hypotheses: `m ≥ 1`, `FullCutsLevels`) |
| (none) items (1) and (2): levels with rows of different lengths, inner cuts full, pairs or three links | `rowLengths_levels` | PROVED (hypotheses: `o 0 ≥ 9/5`, `o (n + 1) ≥ 9/5 o n`, `RowLengthsLevels`) |
| (none) all lengths side by side, at every depth | `rowLengths_exists` | PROVED (hypotheses: the growth as above, `M ≥ 1`, all lengths `≥ 1`, `ThreePattern M k`) |
| (none) no family of these instances proves row E2 at `ϑ = 2` | `rowLengths_no_family` | PROVED (no hypothesis but the lower bound itself) |
| (none) item (3): one-sided cuts in rows of any length | none | NOT STATED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesRowLengths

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

/-! ## The offline bound, if some parts may cost less -/

section Shift

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {N : ℕ} {p q : ℕ → V} {H' : ℝ} {ω : ℕ → ℝ} {X C D X' C' D' : ℕ → (Sym2 V → ℝ) → ℝ} {w : Sym2 V → ℝ}

omit [DecidableEq V] in
/-- **If every part costs at most `a i` more, so does the row**: the same states of the cuts are used. -/
theorem rowLengths_shift [DecidableEq V] {a : ℕ → ℝ} (h : ∀ i ≤ N, X i w ≤ X' i w + a i ∧ C i w ≤ C' i w + a i ∧ D i w ≤ D' i w + a i) :
    closedWalk G N p q H' ω X C D w ≤ closedWalk G N p q H' ω X' C' D' w + ∑ i ∈ Finset.range (N + 1), a i := by
  unfold closedWalk closedRow
  obtain ⟨c, h1, h2⟩ := closed_least_eq (b := true) (P := fun i => closedPay (p i = q i) (i = 0) (X' i w) (C' i w) (D' i w)) (K := fun i => closedCut G p q true N (missCut G p q H' ω i w) w i) (N := N)
  have key := closed_least_le (P := fun i => closedPay (p i = q i) (i = 0) (X i w) (C i w) (D i w)) (K := fun i => closedCut G p q true N (missCut G p q H' ω i w) w i) (N := N) fun i _ => h1 i
  have pay : ∀ i ≤ N, ∀ σ σ', closedPay (p i = q i) (i = 0) (X i w) (C i w) (D i w) σ σ' ≤ closedPay (p i = q i) (i = 0) (X' i w) (C' i w) (D' i w) σ σ' + a i := fun i hi σ σ' => by
    obtain ⟨h1, h2, h3⟩ := h i hi
    unfold closedPay; split_ifs <;> assumption
  have s : closedSum (fun i => closedPay (p i = q i) (i = 0) (X i w) (C i w) (D i w)) (fun i => closedCut G p q true N (missCut G p q H' ω i w) w i) c N ≤
      closedSum (fun i => closedPay (p i = q i) (i = 0) (X' i w) (C' i w) (D' i w)) (fun i => closedCut G p q true N (missCut G p q H' ω i w) w i) c N + ∑ i ∈ Finset.range N, a i := by
    unfold closedSum
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi => by linarith [pay i (Finset.mem_range.1 hi).le (c i) (c (i + 1))]
  have e := pay N le_rfl (c N) .zero
  rw [h2, Finset.sum_range_succ]
  linarith

end Shift

/-! ## Rows of unequal parts are parts -/

section Rows

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ}
  {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g κ H : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} {o t : ℝ} {k : ℕ → MissKind} {H' : ℝ} {w : Sym2 V → ℝ}

/-- What one part and the cut beside it gain on the way through, in a row with the least-link bound. -/
noncomputable def rowLengthsGain (o t L g : ℝ) : ℝ := threeGain o t L g + (1 / 5000 - 1 / 50000000000) * o

/-- **A row of unequal parts with the least-link bound.**  As `fullCuts_light`, but the gains `g'` and the gaps `κ'` are sums over the parts, not `N` times the worst part.  This is `fullCuts_light_aux` in `EstimatesFullCuts`, with the summand `rowLengthsGain`. -/
theorem rowLengths_light (X : ThreeLayout G lo hi N S p q H (fun _ => o) (fun _ => t) k H') (h : ∀ i ≤ N, FullCutsPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) (H i) (Y i)) (up : t ≤ 201 / 100 * o)
    {g' κ' L' : ℝ} (h0 : 0 ≤ g') (h1 : g' ≤ ∑ j ∈ Finset.range N, rowLengthsGain o t (L j) (g j)) (h1' : g' ≤ ∑ j ∈ Finset.range N, rowLengthsGain o t (L (j + 1)) (g (j + 1)))
    (L0 : 0 ≤ L') (h2 : N * (t - o) + N * o / 50000000000 - (∑ j ∈ Finset.range N, fullCutsBonus (k j)) * o ≤ L')
    (k1 : -H' ≤ κ') (k2 : κ' = -H' ∨ κ' ≤ N * o - ∑ j ∈ Finset.range (N + 1), max 0 (-κ j) - 4 * o) :
    FullCutsPart G lo hi (growthNodes N S) (p 0) (p N) (fullCutsAll N A o) L' g' κ' H' (missLow G N p q H' (fun _ => o) Y)  := by
  simp only [rowLengthsGain] at h1 h1'
  exact fullCuts_light_aux X h up h0 h1 h1' L0 h2 k1 k2

/-- **An inner part that does not fit a critical row**: a round trip is dear against a walk, or closed tours have no gap.  A long row beside short ones is such a part, and so is a short row beside long ones. -/
def RowLengthsOdd (N : ℕ) (o : ℝ) (L g κ : ℕ → ℝ) (i : ℕ) : Prop := (0 < i ∧ i < N) ∧ ¬ (L i + g i ≤ 23 / 20 * o ∧ 3 / 10 * o ≤ κ i)

open Classical in
/-- What such a part is charged on the way through, in the comparison with the offline walk. -/
noncomputable def rowLengthsLoss (N : ℕ) (o : ℝ) (L g κ : ℕ → ℝ) (i : ℕ) : ℝ := if RowLengthsOdd N o L g κ i then L i / 2 + 13 / 10 * o else 0

open Classical in
/-- The offline cost that a long row counts for its part `i`. -/
noncomputable def rowLengthsLow (N : ℕ) (o : ℝ) (L g κ : ℕ → ℝ) (Y : ℕ → (Sym2 V → ℝ) → ℝ) (i : ℕ) (w : Sym2 V → ℝ) : ℝ := Y i w - if RowLengthsOdd N o L g κ i then 13 / 10 * o else 0

/-- **A long row, some of whose parts do not fit.**  As `fullCuts_long`, but the condition on `L`, `g` and `κ` may fail for some inner parts, if what they are charged is at most `N o / 400`.  On the way through, the robot does not count on a gain in these parts;
offline each of them may be `13/10 o` cheaper. -/
theorem rowLengths_long (X : ThreeLayout G lo hi N S p q H (fun _ => o) (fun _ => t) k H') (h : ∀ i ≤ N, FullCutsPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) (H i) (Y i)) (up : t ≤ 201 / 100 * o)
    (hd : ∀ i, 0 < i → i < N → p i ≠ q i) (hs : ∑ j ∈ Finset.range N, fullCutsBonus (k j) ≤ N / 8000) (hL : ∑ j ∈ Finset.range (N + 1), rowLengthsLoss N o L g κ j ≤ N * o / 400) (h0 : 0 ≤ κ 0) (hN : 0 ≤ κ N)
    {g' κ' L' : ℝ} (g0 : 0 ≤ g') (h1 : g' ≤ (149 / 10000 * N - 6 / 25) * o) (L0 : 0 ≤ L') (h2 : N * (t - o) + N * o / 50000000000 + N * o / 200 ≤ L') (k0 : 0 ≤ κ') (k1 : κ' ≤ (4875 / 10000 * N - 4) * o) :
    FullCutsPart G lo hi (growthNodes N S) (p 0) (p N) (fullCutsAll N A o) L' g' κ' H' (portTour G N p q H' o (rowLengthsLow N o L g κ Y) (portKap N o)) := by
  classical
  have F := X.frame
  have o0 : 0 < o := F.pos 0 F.some
  have No : 0 ≤ N * o := by positivity
  have H0 : 0 ≤ H' := by have := F.cap 0 F.some; beta_reduce at this; linarith
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(h i hi).off.memp, (h i hi).off.memq⟩
  have hs' := mul_le_mul_of_nonneg_right hs o0.le
  have s0 : 0 ≤ (∑ j ∈ Finset.range N, fullCutsBonus (k j)) * o := mul_nonneg (Finset.sum_nonneg fun j _ => fullCuts_bonus_nonneg _) o0.le
  have u0 : ∀ i, 0 ≤ portKap N o i ∧ portKap N o i ≤ 3 / 10 * o := fun i => by unfold portKap; split_ifs <;> constructor <;> linarith
  have R := fun B (hB : growthNodes N S ⊆ B) => fullCuts_row_run X h hB
  have L1 : ∀ i ≤ N, 0 ≤ L i := fun i hi => ((R _ subset_rfl).run i hi).posL
  have g1 : ∀ i ≤ N, 0 ≤ g i := fun i hi => (R _ subset_rfl).gain_nonneg hi
  have heavy : ∀ i ≤ N, H i ≤ o := fun i hi => by
    rcases hi.lt_or_eq with a | rfl
    · exact (F.heavy i a).1
    · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by have := F.some; omega⟩
      exact (F.heavy n (Nat.lt_succ_self n)).2
  -- the numbers with which the odd parts enter
  let s : ℕ → ℝ := fun i => if RowLengthsOdd N o L g κ i then 13 / 10 * o else 0
  let e : ℕ → ℝ := fun i => if RowLengthsOdd N o L g κ i then L i / 2 else 0
  let Lf : ℕ → ℝ := fun i => if RowLengthsOdd N o L g κ i then 0 else L i
  let gf : ℕ → ℝ := fun i => if RowLengthsOdd N o L g κ i then 0 else g i
  let Zf : ℕ → (Sym2 V → ℝ) → ℝ := fun i w => Y i w + e i
  let Zs : ℕ → (Sym2 V → ℝ) → ℝ := rowLengthsLow N o L g κ Y
  have eZ : ∀ i w, Zs i w = Y i w - s i := fun _ _ => rfl
  have num : ∀ i ≤ N, 0 ≤ s i ∧ 0 ≤ e i ∧ 0 ≤ Lf i ∧ 0 ≤ gf i ∧ gf i ≤ g i + 2 * e i ∧ L i ≤ 2 * e i + Lf i ∧ e i + s i = rowLengthsLoss N o L g κ i ∧ portKap N o i - s i ≤ κ i := fun i hi' => by
    have a1 := L1 i hi'
    have a2 := g1 i hi'
    have a3 := (h i hi').gap
    have a4 := heavy i hi'
    have a5 := (u0 i).2
    by_cases c : RowLengthsOdd N o L g κ i
    · simp only [s, e, Lf, gf, rowLengthsLoss, ite_eq_left c]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩ <;> linarith
    · simp only [s, e, Lf, gf, rowLengthsLoss, ite_eq_right c]
      refine ⟨le_rfl, le_rfl, a1, a2, by linarith, by linarith, by ring, ?_⟩
      unfold portKap; split_ifs with d
      · rw [sub_zero]; by_contra hk; exact c ⟨d, fun u => hk u.2⟩
      · have : i = 0 ∨ i = N := by omega
        rcases this with rfl | rfl <;> linarith
  have inner : ∀ i, 0 < i → i < N → Lf i + gf i ≤ 23 / 20 * o := fun i a b => by
    by_cases c : RowLengthsOdd N o L g κ i
    · simp only [Lf, gf, ite_eq_left c]; linarith
    · simp only [Lf, gf, ite_eq_right c]; by_contra hk; exact c ⟨⟨a, b⟩, fun u => hk u.1⟩
  have hi' : ∀ {j}, j ∈ Finset.range (N + 1) → j ≤ N := fun hj => by have := Finset.mem_range.1 hj; omega
  have sums0 : 0 ≤ ∑ j ∈ Finset.range (N + 1), s j := Finset.sum_nonneg fun j hj => (num j (hi' hj)).1
  have sums1 : ∑ j ∈ Finset.range (N + 1), s j ≤ N * o / 400 := (Finset.sum_le_sum fun j hj => by obtain ⟨-, a, -, -, -, -, b, -⟩ := num j (hi' hj); linarith).trans hL
  have lowZ : ∀ w, missLow G N p q H' (fun _ => o) Zs w = missLow G N p q H' (fun _ => o) Y w - ∑ j ∈ Finset.range (N + 1), s j := fun w => by
    unfold missLow; simp only [eZ, Finset.sum_sub_distrib]; ring
  let T := fullCutsThin G N q k
  have back : ∀ B x y, BranchLink T B x y → BranchLink G B x y := fun B x y h => ⟨(fullCuts_thin_adj.1 h.1).1, h.2⟩
  have P : ∀ B, growthNodes N S ⊆ B → PortRow T B lo hi N S p q A Lf gf (portKap N o) Zf o t (fullCutsKind N k) H' := fun B hB => by
    refine ⟨⟨fun i hi' => ?_, (R B hB).sub, F.first, F.last, F.pos, X.up, fun i hi' => fullCuts_thin_cut F hm hd hi', fun i hi' => ?_, fun i hi' x y hx hy a => (R B hB).range i hi' x y hx hy (fullCuts_thin_adj.1 a).1, F.cap⟩,
      up, fun i _ => (u0 i).1, fun i a b => ⟨inner i a b, by unfold portKap; rw [ite_eq_left ⟨a, b⟩]⟩, fun i a b => ?_⟩
    · have K := (h i hi').run (S i) subset_rfl
      obtain ⟨-, -, n1, n2, n3, n4, -, -⟩ := num i hi'
      have sub := (growth_sub hi' S).trans hB
      have hG : ∀ x y, BranchLink G (S i) x y → BranchLink T B x y := fun x y l => ⟨fullCuts_thin_adj.2 ⟨l.1, fullCuts_drop_inside F hm hi' l.2.1 l.2.2⟩, sub l.2.1, sub l.2.2⟩
      have ok : ∀ w, GrowthOk T B lo hi w → GrowthOk G (S i) lo hi w := fun w hw => fullCuts_ok_sub hG hw
      have w1 : ∀ w, growthThru (A i) (threeW (g i)) (Y i) w ≤ growthThru (A i) (threeW (gf i)) (Zf i) w := fun w => by
        rw [threeRow_thru, threeRow_thru]; simp only [Zf]; linarith
      have w2 : ∀ w, 2 * Y i w - A i / 5000 + L i ≤ 2 * Zf i w - A i / 5000 + Lf i := fun w => by simp only [Zf]; linarith
      exact ⟨K.memp, K.memq, K.posA, by unfold threeW; linarith, n1, (fullCuts_plan_sub K.thru hG sub ok).mono (fun _ h => h) subset_rfl fun w _ => w1 w, (fullCuts_plan_sub K.back hG sub ok).mono (fun _ h => h) subset_rfl fun w _ => w1 w,
        (fullCuts_plan_sub K.loop hG sub ok).mono (fun _ h => h) subset_rfl fun w _ => w2 w, (fullCuts_plan_sub K.pool hG sub ok).mono (fun _ h => h) subset_rfl fun w _ => w2 w⟩
    · by_cases c : 0 < i ∧ i + 1 < N ∧ k i = .full
      · rw [fullCuts_kind_full c.2.2 ⟨c.1, c.2.1⟩]; exact Or.inr (Or.inr rfl)
      · rw [fullCuts_kind_same c]; exact X.kind i hi'
    · by_cases c : k i = .full
      · exact Or.inr (fullCuts_kind_full c ⟨a, b⟩)
      · rw [fullCuts_kind_same fun d => c d.2.2]
        exact (X.kind i (by omega)).resolve_left c
  have mem : ∀ i ≤ N, p i ∈ growthNodes N S := fun i hi => growth_sub hi S (hm i hi).1
  -- the three offline comparisons
  have low : ∀ w, GrowthOk G (growthNodes N S) lo hi w → missLow G N p q H' (fun _ => o) Y w - ∑ j ∈ Finset.range (N + 1), s j ≤ portTour G N p q H' o Zs (portKap N o) w := fun w hw => by
    rw [← lowZ]
    exact (closed_ge_low (Z := Zs) (X := Zs) (C := fun i w => Zs i w + portKap N o i) (D := fun i w => Zs i w + portKap N o i) F hm hw fun i hi =>
      ⟨le_rfl, le_add_of_nonneg_right (u0 i).1, by linarith [(h i hi).posH, (u0 i).1]⟩).1
  have high : ∀ w, GrowthOk G (growthNodes N S) lo hi w → portTour G N p q H' o Zs (portKap N o) w ≤ missLow G N p q H' (fun _ => o) Y w + 51 / 100 * (N * o) := fun w hw => by
    have sumκ : ∑ i ∈ Finset.range (N + 1), portKap N o i ≤ 3 / 10 * (N * o) := by
      rw [Finset.sum_range_succ', show portKap N o 0 = 0 by simp [portKap], add_zero]
      have := Finset.sum_le_card_nsmul (Finset.range N) (fun i => portKap N o (i + 1)) (3 / 10 * o) fun i _ => (u0 _).2
      rw [Finset.card_range, nsmul_eq_mul] at this
      linarith
    have a := rowLengths_shift (G := G) (p := p) (q := q) (H' := H') (ω := fun _ => o) (w := w) (X := Zs) (C := fun i w => Zs i w + portKap N o i) (D := fun i w => Zs i w + portKap N o i)
      (X' := Y) (C' := fun i w => Y i w + portKap N o i) (D' := fun i w => Y i w + portKap N o i) (a := fun _ => 0) (N := N) fun i hi => by
        have := (num i hi).1
        have := eZ i w
        refine ⟨?_, ?_, ?_⟩ <;> linarith
    have b := fullCuts_walk_le (κ := portKap N o) (R _ subset_rfl) up (fun i _ => (u0 i).1) hw
    rw [Finset.sum_const_zero, add_zero] at a
    unfold portTour at b ⊢
    linarith
  have charge : ∀ w, portTour G N p q H' o Zf (portKap N o) w ≤ portTour G N p q H' o Zs (portKap N o) w + N * o / 400 := fun w => by
    refine (rowLengths_shift (a := rowLengthsLoss N o L g κ) fun i hi => ?_).trans (add_le_add_right hL _)
    obtain ⟨-, -, -, -, -, -, a, -⟩ := num i hi
    have := eZ i w
    simp only [Zf]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have ok : ∀ B w, growthNodes N S ⊆ B → GrowthOk G B lo hi w → GrowthOk G (growthNodes N S) lo hi w := fun B w hB hw a b h => hw a b ⟨h.1, hB h.2.1, hB h.2.2⟩
  have sum0 : 0 ≤ ∑ j ∈ Finset.range (N + 1), A j := Finset.sum_nonneg fun j hj => ((R _ subset_rfl).run j (hi' hj)).posA
  have sumg : 0 ≤ ∑ j ∈ Finset.range (N + 1), gf j := Finset.sum_nonneg fun j hj => (num j (hi' hj)).2.2.2.1
  have paid : ∀ A g : ℕ → ℝ, portPaid N A g 0 = (∑ j ∈ Finset.range (N + 1), A j) / 5000 + ∑ j ∈ Finset.range (N + 1), g j := fun A g => by
    unfold portPaid; rw [← Finset.range_eq_Ico, Finset.sum_add_distrib, Finset.sum_div]
  have κ1 : ∀ i ≤ N, portKap N o i ≤ 99 / 100 * o := fun i _ => by linarith [(u0 i).2]
  refine ⟨fun B hB => ⟨mem 0 (Nat.zero_le _), mem N le_rfl, by unfold fullCutsAll; linarith, by unfold threeW; linarith, L0, ?_, ?_, ?_, ?_⟩, ?_, H0, by linarith, fun w hw => ?_⟩
  · refine (fullCuts_plan_sub ((P B hB).through F.some) (back B) subset_rfl fun w hw => fullCuts_ok_sub (back B) hw).mono (fun _ h => h) subset_rfl fun w hw => ?_
    have := fullCuts_arrive_le (P B hB) F (ok B w hB hw) (fullCuts_ok_sub (back B) hw) κ1
    have := charge w
    rw [threeRow_thru, paid]
    unfold fullCutsAll; linarith
  · have h := (P B hB).rev.through F.some
    simp only [firstLinks_nodes_rev, Nat.sub_zero, Nat.sub_self, ← F.first, ← F.last] at h
    refine (fullCuts_plan_sub h (back B) subset_rfl fun w hw => fullCuts_ok_sub (back B) hw).mono (fun _ h => h) subset_rfl fun w hw => ?_
    have := fullCuts_back_le (P B hB) F (ok B w hB hw) (fullCuts_ok_sub (back B) hw) κ1
    have := charge w
    rw [threeRow_thru]
    rw [paid, growth_sum_rev, growth_sum_rev]
    unfold fullCutsAll; linarith
  · refine (fullCuts_circle (R B hB) up).mono (fun _ h => h) subset_rfl fun w hw => ?_
    have := low w (ok B w hB hw)
    unfold fullCutsAll; linarith
  · refine (fullCuts_circle_back F (R B hB) up).mono (fun _ h => h) subset_rfl fun w hw => ?_
    have := low w (ok B w hB hw)
    unfold fullCutsAll; linarith
  · have K : ∀ i ≤ N, ClosedPart G lo hi (S i) (p i) (q i) (Zs i) (fun w => Zs i w + portKap N o i) (fun w => Zs i w + portKap N o i) := fun i hi' => by
      have O := (h i hi').off
      obtain ⟨n1, -, -, -, -, -, -, n2⟩ := num i hi'
      exact ⟨O.memp, O.memq, fun w hw μ U he => le_trans (by linarith [eZ i w]) (O.walk w hw μ U he), fun w hw μ U he J => le_trans (by linarith [eZ i w, le_max_right 0 (κ i)]) (O.round w hw μ U he J),
        fun w hw μ U he => le_trans (by linarith [eZ i w]) (O.split w hw μ U he)⟩
    have C := closed_row F K
    have gap : ∀ w, GrowthOk G (growthNodes N S) lo hi w →
        portTour G N p q H' o Zs (portKap N o) w + κ' ≤ closedRound G N p q H' (fun _ => o) Zs (fun i w => Zs i w + portKap N o i) (fun i w => Zs i w + portKap N o i) w ∧
        portTour G N p q H' o Zs (portKap N o) w + κ' ≤ closedSplit G N p q H' (fun _ => o) Zs (fun i w => Zs i w + portKap N o i) (fun i w => Zs i w + portKap N o i) w := fun w hw => by
      obtain ⟨b, c⟩ := closed_round_ge (z := fun i => Zs i w) (X := Zs) (C := fun i w => Zs i w + portKap N o i) (D := fun i w => Zs i w + portKap N o i) F hm hw (fun i _ =>
        ⟨le_rfl, le_add_of_nonneg_right (u0 i).1, le_add_of_nonneg_right (u0 i).1⟩) (M := 2 * o) fun i _ => (min_le_right _ _).trans (min_le_right _ _)
      have s : N * o ≤ ∑ i ∈ Finset.range N, missCut G p q H' (fun _ => o) i w := by
        simpa using Finset.card_nsmul_le_sum (Finset.range N) (fun i => missCut G p q H' (fun _ => o) i w) o fun i hi' => closed_miss_ge F hm hw (Finset.mem_range.1 hi')
      have u := high w hw
      have v := lowZ w
      unfold missLow at u v
      constructor <;> linarith
    rw [max_eq_right k0]
    exact ⟨C.memp, C.memq, C.walk, fun w hw μ U he J => (gap w hw).1.trans (C.round w hw μ U he J), fun w hw μ U he => (gap w hw).2.trans (C.split w hw μ U he)⟩
  · have a := high w hw
    have b := fullCuts_low_two (H' := H') (o := o) h hw
    unfold fullCutsAll; linarith

end Rows

/-! ## Rows of any depth, and the strategy -/

section Deep

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ}

/-- **Nested rows of unequal parts.**  A part is one of `EstimatesFullCuts`, for example a single node; or a row with the least-link bound (`light`), with sums over the parts; or a long row in which few parts do not fit (`long`). -/
inductive RowLengthsNest (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → ℝ → ℝ → ℝ → ℝ → ((Sym2 V → ℝ) → ℝ) → Prop
  | old {S : Finset V} {p q : V} {A L g κ H : ℝ} {Y : (Sym2 V → ℝ) → ℝ} (h : FullCutsNest G lo hi S p q A L g κ H Y) : RowLengthsNest G lo hi S p q A L g κ H Y
  | light {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g κ H : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} {o t : ℝ} {k : ℕ → MissKind} {H' g' κ' L' : ℝ}
      (X : ThreeLayout G lo hi N S p q H (fun _ => o) (fun _ => t) k H') (h : ∀ i, i ≤ N → RowLengthsNest G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) (H i) (Y i)) (up : t ≤ 201 / 100 * o)
      (h0 : 0 ≤ g') (h1 : g' ≤ ∑ j ∈ Finset.range N, rowLengthsGain o t (L j) (g j)) (h1' : g' ≤ ∑ j ∈ Finset.range N, rowLengthsGain o t (L (j + 1)) (g (j + 1)))
      (L0 : 0 ≤ L') (h2 : N * (t - o) + N * o / 50000000000 - (∑ j ∈ Finset.range N, fullCutsBonus (k j)) * o ≤ L')
      (k1 : -H' ≤ κ') (k2 : κ' = -H' ∨ κ' ≤ N * o - ∑ j ∈ Finset.range (N + 1), max 0 (-κ j) - 4 * o) :
      RowLengthsNest G lo hi (growthNodes N S) (p 0) (p N) (fullCutsAll N A o) L' g' κ' H' (missLow G N p q H' (fun _ => o) Y)
  | long {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g κ H : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} {o t : ℝ} {k : ℕ → MissKind} {H' g' κ' L' : ℝ}
      (X : ThreeLayout G lo hi N S p q H (fun _ => o) (fun _ => t) k H') (h : ∀ i, i ≤ N → RowLengthsNest G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) (H i) (Y i)) (up : t ≤ 201 / 100 * o)
      (hd : ∀ i, 0 < i → i < N → p i ≠ q i) (hs : ∑ j ∈ Finset.range N, fullCutsBonus (k j) ≤ N / 8000) (hL : ∑ j ∈ Finset.range (N + 1), rowLengthsLoss N o L g κ j ≤ N * o / 400) (h0 : 0 ≤ κ 0) (hN : 0 ≤ κ N)
      (g0 : 0 ≤ g') (h1 : g' ≤ (149 / 10000 * N - 6 / 25) * o) (L0 : 0 ≤ L') (h2 : N * (t - o) + N * o / 50000000000 + N * o / 200 ≤ L') (k0 : 0 ≤ κ') (k1 : κ' ≤ (4875 / 10000 * N - 4) * o) :
      RowLengthsNest G lo hi (growthNodes N S) (p 0) (p N) (fullCutsAll N A o) L' g' κ' H' (portTour G N p q H' o (rowLengthsLow N o L g κ Y) (portKap N o))

theorem RowLengthsNest.part {S : Finset V} {p q : V} {A L g κ H : ℝ} {Y : (Sym2 V → ℝ) → ℝ} (h : RowLengthsNest G lo hi S p q A L g κ H Y) : FullCutsPart G lo hi S p q A L g κ H Y := by
  induction h with
  | old h => exact h.part
  | light X h up h0 h1 h1' L0 h2 k1 k2 ih => exact rowLengths_light X ih up h0 h1 h1' L0 h2 k1 k2
  | long X h up hd hs hL h0 hN g0 h1 L0 h2 k0 k1 ih => exact rowLengths_long X ih up hd hs hL h0 hN g0 h1 L0 h2 k0 k1

/-- A copy of nested rows inside another graph. -/
theorem RowLengthsNest.copy {V' : Type} [DecidableEq V'] (f : V ↪ V') {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} {S : Finset V} {p q : V} {A L g κ H : ℝ}
    {Y : (Sym2 V → ℝ) → ℝ} (h : RowLengthsNest G lo hi S p q A L g κ H Y) : (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧
      (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → ∃ A' Y', RowLengthsNest G' lo' hi' (S.map f) (f p) (f q) A' L g κ H Y' := by
  induction h with
  | old h =>
    intro hf
    obtain ⟨A', Y', h'⟩ := h.copy f hf
    exact ⟨A', Y', .old h'⟩
  | @light N S p q A L g κ H Y o t k H' g' κ' L' X h up h0 h1 h1' L0 h2 k1 k2 ih =>
    intro hf
    have hp : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(h i hi).part.off.memp, (h i hi).part.off.memq⟩
    choose! A' Y' hY' using fun i (hi : i ≤ N) => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)
    rw [firstLinks_nodes_map]
    exact ⟨_, _, RowLengthsNest.light (p := fun i => f (p i)) (q := fun i => f (q i)) (X.copy f hp hf) hY' up h0 h1 h1' L0 h2 k1 k2⟩
  | @long N S p q A L g κ H Y o t k H' g' κ' L' X h up hd hs hL h0 hN g0 h1 L0 h2 k0 k1 ih =>
    intro hf
    have hp : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(h i hi).part.off.memp, (h i hi).part.off.memq⟩
    choose! A' Y' hY' using fun i (hi : i ≤ N) => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)
    rw [firstLinks_nodes_map]
    exact ⟨_, _, RowLengthsNest.long (p := fun i => f (p i)) (q := fun i => f (q i)) (X.copy f hp hf) hY' up (fun i a b => f.injective.ne (hd i a b)) hs hL h0 hN g0 h1 L0 h2 k0 k1⟩

/-- **Nested rows of this file with nodes `S`** from `p` to `q`. -/
def RowLengthsChain (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) : Prop := ∃ A L g κ H Y, RowLengthsNest G lo hi S p q A L g κ H Y

/-- **A plan for nested rows**, from one end to the other, with the ratio of `EstimatesFullCuts`. -/
theorem RowLengthsChain.plan {S : Finset V} {p q : V} (h : RowLengthsChain G lo hi S p q) : ∃ T, ModesPlan G (GrowthOk G S lo hi) S p q fullCutsRatio T := by
  obtain ⟨A, L, g, κ, H, Y, h⟩ := h
  have P := h.part
  have R := P.run S subset_rfl
  obtain ⟨T, t1, t2⟩ := R.thru
  refine ⟨T, t1, fun w => (t2 w).1.tour (t2 w).2.1, fun w hw Q hQ => ((t2 w).2.2 hw).trans ?_⟩
  have key : Y w ≤ walkWeight w Q := by
    by_cases hpq : p = q
    · subst hpq
      exact (le_add_of_nonneg_right (le_max_left 0 κ)).trans (closed_round_le P.off hw hQ)
    · exact closed_walk_le P.off hpq hw hQ
  have := P.two w hw
  have := R.posW
  unfold growthThru fullCutsRatio
  linarith

end Deep

section Rule

variable {I : Instance}

/-- The graph with its announced intervals consists of nested rows of this file from `s` to `t`. -/
def RowLengthsNested (K : Known) : Prop := RowLengthsChain K.G K.lo K.hi Finset.univ K.s K.t

theorem rowLengths_global {K : Known} (h : RowLengthsNested K) : ∃ T, ModesGlobal K fullCutsRatio T := by
  obtain ⟨T, hT⟩ := h.plan
  have hR : BranchLink K.G Finset.univ = K.G.Adj := by
    funext a b; simp [BranchLink]
  have hM : ∀ T, IsTour K T ↔ ModesTour K.G Finset.univ K.s K.t T := fun T =>
    ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩,
      fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
  exact ⟨T, hT.online, fun w => (hM _).2 (hT.tour w), fun w hw P hP => hT.cost w (fun a b hab => hw _ hab.1) P ((hM P).1 hP)⟩

/-- **Nested rows of unequal parts**: `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`, for all true weights. -/
theorem rowLengths_nested (h : RowLengthsNested I.known) : ratio fullCutsRule I ≤ 2 - 1 / 150000000000 :=
  ((fullCutsRule_of_plan I).2.2 (rowLengths_global h)).trans (min_le_right _ _)

/-- **No family of these instances, or of those of the older files, proves row E2 at `ϑ = 2`**: a bound that some of them force on every strategy is at most `2 - 1/(1.5 · 10^11)`. -/
theorem rowLengths_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) →
    ∃ I : Instance, (RowLengthsNested I.known ∨ FullCutsNested I.known ∨ PortNested I.known ∨ ThreeTree I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, h1, h2⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  rcases h1 with h | h | h
  exacts [h2.trans (rowLengths_nested h), h2.trans (fullCuts_nested h), h2.trans (fullCutsRule_old h)]

end Rule

/-! ## The numbers of a row, whatever its length and the next weight -/

section Numbers

/-- **What every row keeps**, whatever its length: `o` is the weight of the cuts beside it.  A walk gains a fixed share of what a round trip costs, and a fixed share of what closed tours lack to it.  The length does not occur, and `o` only as a bound for `κ`. -/
def RowLengthsInv (o L g κ : ℝ) : Prop := 0 ≤ L ∧ 2 / 100000 * L ≤ g ∧ 1 / 100 * (L - κ) ≤ g ∧ -o ≤ κ

variable {o L g κ : ℝ}

theorem rowLengths_gain_ge (o L g : ℝ) : g - 22 / 100000000000 * o ≤ rowLengthsGain o (2 * fullCutsBand * o) L g ∧ ((2 - 1 / 5000000000) * o + g - 2 * L) / 3 - 2 / 100000000000 * o ≤ rowLengthsGain o (2 * fullCutsBand * o) L g := by
  obtain ⟨a, b⟩ := fullCuts_gain_ge o L g
  unfold rowLengthsGain
  constructor <;> linarith

theorem rowLengths_gain_zero (h0 : 0 < o) : 1 / 2 * o ≤ rowLengthsGain o (2 * fullCutsBand * o) 0 0 := by linarith [(rowLengths_gain_ge o 0 0).2]

/-- **Every part gains nearly its share** `2/10^5 o`. -/
theorem RowLengthsInv.gain (h0 : 0 < o) (h : RowLengthsInv o L g κ) : (2 / 100000 - 63 / 100000000000) * o ≤ rowLengthsGain o (2 * fullCutsBand * o) L g := by
  obtain ⟨a, b, -, -⟩ := h
  obtain ⟨g1, g2⟩ := rowLengths_gain_ge o L g
  by_cases c : L ≤ (1 - 2 / 100000) * o <;> linarith

/-- **A part that does not fit gains more**, in proportion to what it is charged. -/
theorem RowLengthsInv.gain_odd (h0 : 0 < o) (h : RowLengthsInv o L g κ) (hn : ¬ (L + g ≤ 23 / 20 * o ∧ 3 / 10 * o ≤ κ)) :
    (2 / 100000 - 63 / 100000000000) * o + 1 / 1000000 * (L / 2 + 13 / 10 * o) ≤ rowLengthsGain o (2 * fullCutsBand * o) L g := by
  obtain ⟨a, b, c, -⟩ := h
  obtain ⟨g1, g2⟩ := rowLengths_gain_ge o L g
  by_cases hk : 3 / 10 * o ≤ κ
  · have hL : 23 / 20 * o < L + g := by by_contra u; exact hn ⟨not_lt.1 u, hk⟩
    by_cases d : L ≤ 113 / 100 * o <;> linarith
  · have hk := not_le.1 hk
    by_cases d : L ≤ 3 / 5 * o <;> linarith

/-- **A part without a gap for closed tours gains in proportion to what is missing.** -/
theorem RowLengthsInv.gain_gap (h0 : 0 < o) (h : RowLengthsInv o L g κ) : 1 / 100 * max 0 (-κ) + 1 / 100000000000 * o ≤ rowLengthsGain o (2 * fullCutsBand * o) L g := by
  have r := h.gain h0
  obtain ⟨a, b, c, d⟩ := h
  obtain ⟨g1, g2⟩ := rowLengths_gain_ge o L g
  rcases max_choice 0 (-κ) with e | e <;> rw [e]
  · linarith
  · by_cases u : L ≤ 1 / 2 * o <;> linarith

end Numbers

/-! ## The instances exist -/

/-- The box consists of nested rows of this file with the numbers `L`, `g`, `κ`, links from outside weigh at least `H`, and all intervals are `[ℓ, u]` with `0 < ℓ ≤ u ≤ 2 ℓ`. -/
def RowLengthsGood (X : GrowthBox) (L g κ H : ℝ) : Prop :=
  (∃ A Y, @RowLengthsNest X.V X.dec X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) A L g κ H Y) ∧
    (∀ a b, X.G.Adj a b → 0 < X.lo s(a, b) ∧ X.lo s(a, b) ≤ X.hi s(a, b) ∧ X.hi s(a, b) ≤ 2 * X.lo s(a, b)) ∧ X.port false ≠ X.port true

section Boxes

variable {M : ℕ} {X : Fin M → GrowthBox}

/-- **A row of boxes**, whose numbers satisfy `Inv`: its layout, its parts and its links (as `fullCuts_box_row`, for the parts of this file).  The two ends are single nodes, with the numbers `0`. -/
theorem rowLengths_box_row {Inv : ℝ → ℝ → ℝ → Prop} {o H' : ℝ} (h : ∀ j, ∃ L g κ, Inv L g κ ∧ RowLengthsGood (X j) L g κ o) (h0 : 0 < o) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand)
    {k : ℕ → MissKind} (hk : ThreePattern M k) (hH' : 9 / 5 * o ≤ H') :
    (∀ a b, (missBox X o c k).G.Adj a b → 0 < (missBox X o c k).lo s(a, b) ∧ (missBox X o c k).lo s(a, b) ≤ (missBox X o c k).hi s(a, b) ∧ (missBox X o c k).hi s(a, b) ≤ 2 * (missBox X o c k).lo s(a, b)) ∧
    (missBox X o c k).port false ≠ (missBox X o c k).port true ∧
    ∃ (S : ℕ → Finset (GrowthSum X)) (a L g κ h' : ℕ → ℝ) (y : ℕ → (Sym2 (GrowthSum X) → ℝ) → ℝ), (∀ i u, u ∈ S i ↔ growthPos u = i) ∧
      ThreeLayout (missBox X o c k).G (missBox X o c k).lo (missBox X o c k).hi (M + 1) S (firstDoor X false) (firstDoor X true) h' (fun _ => o) (fun _ => 2 * fullCutsBand * o) k H' ∧
      (∀ i ≤ M + 1, @RowLengthsNest _ (missBox X o c k).dec (missBox X o c k).G (missBox X o c k).lo (missBox X o c k).hi (S i) (firstDoor X false i) (firstDoor X true i) (a i) (L i) (g i) (κ i) (h' i) (y i)) ∧
      (∀ i ≤ M + 1, ((i = 0 ∨ i = M + 1) ∧ L i = 0 ∧ g i = 0 ∧ κ i = 0) ∨ (0 < i ∧ i < M + 1) ∧ Inv (L i) (g i) (κ i)) ∧ ∀ i, 0 < i → i < M + 1 → firstDoor X false i ≠ firstDoor X true i := by
  have band : 1 < fullCutsBand ∧ fullCutsBand ≤ 1001 / 1000 := by unfold fullCutsBand; constructor <;> norm_num
  have good : ∀ j, (∀ a b, (X j).G.Adj a b → 0 < (X j).lo s(a, b) ∧ (X j).lo s(a, b) ≤ (X j).hi s(a, b) ∧ (X j).hi s(a, b) ≤ 2 * (X j).lo s(a, b)) ∧ (X j).port false ≠ (X j).port true := fun j => by
    obtain ⟨_, _, _, -, h⟩ := h j; exact h.2
  have cω : ∀ e, o ≤ c e * o ∧ c e * o ≤ fullCutsBand * o := fun e => ⟨by nlinarith [(hc e).1], mul_le_mul_of_nonneg_right (hc e).2 h0.le⟩
  refine ⟨fun u v huv => ?_, ?_, ?_⟩
  · show 0 < mixedGlue (fun j => (X j).lo) (fun e => c e * o) s(u, v) ∧ mixedGlue (fun j => (X j).lo) (fun e => c e * o) s(u, v) ≤ mixedGlue (fun j => (X j).hi) (fun e => 2 * (c e * o)) s(u, v) ∧
      mixedGlue (fun j => (X j).hi) (fun e => 2 * (c e * o)) s(u, v) ≤ 2 * mixedGlue (fun j => (X j).lo) (fun e => c e * o) s(u, v)
    rcases miss_adj_sub (show missAdj X k u v from huv) with ⟨j, x, y, rfl, rfl, hxy⟩ | ⟨-, -, hh⟩
    · rw [mixedGlue_in, mixedGlue_in]; exact (good j).1 x y hxy
    · have ne : growthPos u ≠ growthPos v := by omega
      rw [mixedGlue_out _ _ ne, mixedGlue_out _ _ ne]
      have := (cω s(u, v)).1
      exact ⟨by linarith, by linarith, le_rfl⟩
  · intro h; cases h
  let fR : Fintype (GrowthSum X) := (missBox X o c k).fin
  let dR : DecidableEq (GrowthSum X) := (missBox X o c k).dec
  let G : SimpleGraph (GrowthSum X) := (missBox X o c k).G
  let l : Sym2 (GrowthSum X) → ℝ := mixedGlue (fun j => (X j).lo) fun e => c e * o
  let u' : Sym2 (GrowthSum X) → ℝ := mixedGlue (fun j => (X j).hi) fun e => 2 * (c e * o)
  let S : ℕ → Finset (GrowthSum X) := fun i => Finset.univ.filter fun u : GrowthSum X => growthPos (X := X) u = i
  have hS : ∀ i u, u ∈ S i ↔ growthPos u = i := fun i u => by simp [S]
  have node : ∀ v, RowLengthsNest G l u' {v} v v 0 0 0 0 0 fun _ => 0 := fun v => by
    have := ThreePart.old (MissPart.middle (.node (G := G) (lo := l) (hi := u') v))
    rw [mul_zero] at this
    exact .old (.old (.old this (fun x y hxy => absurd ((Finset.mem_singleton.1 hxy.2.1).trans (Finset.mem_singleton.1 hxy.2.2).symm) hxy.1.ne) le_rfl neg_zero.symm))
  have parts : ∀ i, ∃ a L g κ h' y, i ≤ M + 1 → (RowLengthsNest G l u' (S i) (firstDoor X false i) (firstDoor X true i) a L g κ h' y ∧ (((i = 0 ∨ i = M + 1) ∧ L = 0 ∧ g = 0 ∧ κ = 0) ∨ (0 < i ∧ i < M + 1) ∧ Inv L g κ)) ∧ h' ≤ o := fun i => by
    by_cases hi : i ≤ M + 1
    · rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · refine ⟨0, 0, 0, 0, 0, fun _ => 0, fun _ => ⟨⟨?_, Or.inl ⟨Or.inl rfl, rfl, rfl, rfl⟩⟩, h0.le⟩⟩
        have e : S 0 = {Sum.inl false} := by
          ext u; rw [hS]; rcases u with (_ | _) | ⟨j, x⟩ <;> simp [growthPos]
        rw [e]; exact node _
      · refine ⟨0, 0, 0, 0, 0, fun _ => 0, fun _ => ⟨⟨?_, Or.inl ⟨Or.inr rfl, rfl, rfl, rfl⟩⟩, h0.le⟩⟩
        have e : S (M + 1) = {Sum.inl true} := by
          ext u; rw [hS]; rcases u with (_ | _) | ⟨j, x⟩ <;> simp [growthPos]; exact fun h => absurd h (Nat.ne_of_lt j.isLt)
        rw [e, firstLinks_door_last, firstLinks_door_last]; exact node _
      · obtain ⟨Lj, gj, κj, hI, ⟨a, z, hP⟩, -, -⟩ := h j
        let fj := (X j).fin
        let dj := (X j).dec
        let f : (X j).V ↪ GrowthSum X := ⟨fun x => Sum.inr ⟨j, x⟩, fun x y h => by simpa using h⟩
        obtain ⟨a', z', hz'⟩ := hP.copy f (G' := G) (lo' := l) (hi' := u') fun x _ y _ => by
          refine ⟨⟨fun hh => ?_, fun hh => Or.inl ⟨j, x, y, rfl, rfl, hh⟩⟩, fun _ => ⟨mixedGlue_in _ _ j x y, mixedGlue_in _ _ j x y⟩⟩
          rcases miss_adj_sub (show missAdj X k _ _ from hh) with ⟨j', x', y', e1, e2, e3⟩ | ⟨-, -, e3⟩
          · have e1 : (⟨j, x⟩ : Σ j, (X j).V) = ⟨j', x'⟩ := Sum.inr.inj e1
            have e2 : (⟨j, y⟩ : Σ j, (X j).V) = ⟨j', y'⟩ := Sum.inr.inj e2
            cases e1; cases e2; exact e3
          · have : growthPos (f x) = growthPos (f y) := rfl
            omega
        refine ⟨a', Lj, gj, κj, o, z', fun _ => ⟨⟨?_, Or.inr ⟨⟨Nat.succ_pos _, Nat.succ_lt_succ j.isLt⟩, hI⟩⟩, le_rfl⟩⟩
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
        rw [e, firstLinks_door_box, firstLinks_door_box]; exact hz'
    · exact ⟨0, 0, 0, 0, 0, fun _ => 0, fun h => absurd h hi⟩
  choose a L g κ h' y hP using parts
  have base := (firstLinks_box_layout h0 (fun i hi => (hP i hi).2) (fun i _ => hS i) (g := (growthRow X o).G) (l := (growthRow X o).lo) (u' := (growthRow X o).hi)
    (fun _ _ => Iff.rfl) (fun _ _ => rfl) fun _ _ => rfl).base
  have pos : ∀ {i x y}, i < M + 1 → (x = firstDoor X false i ∨ x = firstDoor X true i) → (y = firstDoor X false (i + 1) ∨ y = firstDoor X true (i + 1)) → growthPos x ≠ growthPos y := fun {i x y} hi hx hy => by
    have px : growthPos x = i := by rcases hx with rfl | rfl <;> exact (firstLinks_door_pos _ hi.le).1
    have py : growthPos y = i + 1 := by rcases hy with rfl | rfl <;> exact (firstLinks_door_pos _ hi).1
    omega
  refine ⟨S, a, L, g, κ, h', y, hS, ?_, fun i hi => (hP i hi).1.1, fun i hi => (hP i hi).1.2, fun i i0 i1 => ?_⟩
  rotate_left
  · obtain ⟨j, rfl⟩ : ∃ j : Fin M, i = j + 1 := ⟨⟨i - 1, by omega⟩, by simp only; omega⟩
    rw [firstLinks_door_box, firstLinks_door_box]
    exact fun e => (good j).2 (by simpa using e)
  refine ⟨⟨base.some, base.first, base.last, fun _ _ => h0, fun i hi => miss_box_cut_of (fun i hi => (hk i hi).imp id fun h => Or.inr (Or.inr h.2)) (fun j => (good j).2) (fun _ _ => Iff.rfl) (Nat.le_of_lt_succ hi),
    fun i hi x y hx hy _ => ?_, base.apart, fun i j hij hj x hx y hy hxy => base.only i j hij hj x hx y hy (miss_adj_sub hxy), base.heavy, fun _ _ => hH'⟩,
    fun _ _ => ⟨by linarith [mul_le_mul_of_nonneg_right band.1.le h0.le], by linarith [mul_le_mul_of_nonneg_right band.2 h0.le]⟩, fun i hi => (hk i (by omega)).elim Or.inl And.left, fun i hi x y hx hy _ => ?_⟩
  · show o ≤ l s(x, y)
    rw [show l s(x, y) = c s(x, y) * o from mixedGlue_out _ _ (pos hi hx hy)]
    exact (cω _).1
  · show u' s(x, y) ≤ 2 * fullCutsBand * o
    rw [show u' s(x, y) = 2 * (c s(x, y) * o) from mixedGlue_out _ _ (pos hi hx hy)]
    linarith [(cω s(x, y)).2]
/-- **A row of boxes is a box again, with the same invariant**: for any number `M` of boxes, however unequal they are, and any weight `o'` of the next cuts. -/
theorem rowLengths_box {o o' : ℝ} (h : ∀ j, ∃ L g κ, RowLengthsInv o L g κ ∧ RowLengthsGood (X j) L g κ o) (h0 : 0 < o) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand)
    {k : ℕ → MissKind} (hk : ThreePattern M k) (ho : 9 / 5 * o ≤ o') : ∃ L g κ, RowLengthsInv o' L g κ ∧ RowLengthsGood (missBox X o c k) L g κ o' := by
  obtain ⟨r1, r2, S, a, L, g, κ, h', y, hS, K, P, I, ne⟩ := rowLengths_box_row h h0 hc hk ho
  let fR : Fintype (GrowthSum X) := (missBox X o c k).fin
  let dR : DecidableEq (GrowthSum X) := (missBox X o c k).dec
  have M0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have Mo : 0 ≤ M * o := by positivity
  have up : 2 * fullCutsBand * o ≤ 201 / 100 * o := by unfold fullCutsBand; linarith
  have eN : ((M + 1 : ℕ) : ℝ) * (2 * fullCutsBand * o - o) = (1 + 1 / 5000000000) * (M * o + o) := by unfold fullCutsBand; push_cast; ring
  have eN' : ((M + 1 : ℕ) : ℝ) * o = M * o + o := by push_cast; ring
  -- the two ends, and the parts between them
  have ends : ∀ i, (i = 0 ∨ i = M + 1) → L i = 0 ∧ g i = 0 ∧ κ i = 0 := fun i hi => ((I i (by omega)).resolve_right fun h => by have := h.1; omega).2
  have mid : ∀ j < M, RowLengthsInv o (L (j + 1)) (g (j + 1)) (κ (j + 1)) := fun j hj => ((I (j + 1) (by omega)).resolve_left fun h => by have := h.1; omega).2
  obtain ⟨z1, z2, z3⟩ := ends 0 (Or.inl rfl)
  obtain ⟨z4, z5, z6⟩ := ends (M + 1) (Or.inr rfl)
  have e0 := rowLengths_gain_zero h0
  set Γ : ℝ := ∑ j ∈ Finset.range M, rowLengthsGain o (2 * fullCutsBand * o) (L (j + 1)) (g (j + 1)) with hΓ
  set D : ℝ := ∑ j ∈ Finset.range M, max 0 (-κ (j + 1)) with hD
  set E : ℝ := ∑ j ∈ Finset.range M, rowLengthsLoss (M + 1) o L g κ (j + 1) with hE
  have s1 : 1 / 2 * o + Γ ≤ ∑ j ∈ Finset.range (M + 1), rowLengthsGain o (2 * fullCutsBand * o) (L j) (g j) := by
    rw [Finset.sum_range_succ', z1, z2]; linarith
  have s2 : 1 / 2 * o + Γ ≤ ∑ j ∈ Finset.range (M + 1), rowLengthsGain o (2 * fullCutsBand * o) (L (j + 1)) (g (j + 1)) := by
    rw [Finset.sum_range_succ, z4, z5]; linarith
  have s3 : ∑ j ∈ Finset.range (M + 1 + 1), max 0 (-κ j) = D := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ', z3, z6]; simp [hD]
  have s4 : ∑ j ∈ Finset.range (M + 1 + 1), rowLengthsLoss (M + 1) o L g κ j = E := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']; simp [hE, rowLengthsLoss, RowLengthsOdd]
  -- what the parts between the ends gain together
  have f1 : (2 / 100000 - 63 / 100000000000) * (M * o) + 1 / 1000000 * E ≤ Γ := by
    have := Finset.sum_le_sum (s := Finset.range M) (f := fun j => (2 / 100000 - 63 / 100000000000) * o + 1 / 1000000 * rowLengthsLoss (M + 1) o L g κ (j + 1)) fun j hj => by
      have J := mid j (Finset.mem_range.1 hj)
      show _ ≤ rowLengthsGain o (2 * fullCutsBand * o) (L (j + 1)) (g (j + 1))
      unfold rowLengthsLoss
      split_ifs with u
      · exact J.gain_odd h0 u.2
      · rw [mul_zero, add_zero]; exact J.gain h0
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at this
    linarith
  have f2 : 1 / 100 * D + 1 / 100000000000 * (M * o) ≤ Γ := by
    have := Finset.sum_le_sum (s := Finset.range M) (f := fun j => 1 / 100 * max 0 (-κ (j + 1)) + 1 / 100000000000 * o) fun j hj => (mid j (Finset.mem_range.1 hj)).gain_gap h0
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at this
    linarith
  have E0 : 0 ≤ E := Finset.sum_nonneg fun j hj => by
    have := (mid j (Finset.mem_range.1 hj)).1
    unfold rowLengthsLoss; split_ifs <;> linarith
  have D0 : 0 ≤ D := Finset.sum_nonneg fun j _ => le_max_left _ _
  have nodes := firstLinks_box_nodes (X := X) (S := S) fun i _ => hS i
  -- the least-link bound; `b o` is what the full cuts save on a round trip
  have light : ∀ b : ℝ, 0 ≤ b → b ≤ ∑ j ∈ Finset.range (M + 1), fullCutsBonus (k j) → 0 ≤ (1 + 1 / 4000000000) * (M * o + o) - b * o → 2 / 100000 * ((1 + 1 / 4000000000) * (M * o + o) - b * o) ≤ 1 / 2 * o + Γ →
      ∃ L g κ, RowLengthsInv o' L g κ ∧ RowLengthsGood (missBox X o c k) L g κ o' := fun b b0 hb l0 key => by
    have hb' := mul_le_mul_of_nonneg_right hb h0.le
    have b1 := mul_nonneg b0 h0.le
    have N := RowLengthsNest.light (V := GrowthSum X) (G := (missBox X o c k).G) (g' := 1 / 2 * o + Γ) (κ' := max (-o') (M * o + o - D - 4 * o)) (L' := (1 + 1 / 4000000000) * (M * o + o) - b * o) K P up (by linarith) s1 s2 l0
      (by rw [eN, eN']; linarith) (le_max_left _ _) ((max_choice _ _).imp id fun e => by rw [e, s3, eN'])
    rw [nodes, firstLinks_door_zero, firstLinks_door_last] at N
    exact ⟨_, _, _, ⟨l0, key, by linarith [le_max_right (-o') (M * o + o - D - 4 * o)], le_max_left _ _⟩, ⟨_, _, N⟩, r1, r2⟩
  by_cases hM : M < 1000
  · have : (M : ℝ) * o ≤ 1000 * o := mul_le_mul_of_nonneg_right (by exact_mod_cast hM.le) h0.le
    exact light 0 le_rfl (Finset.sum_nonneg fun j _ => fullCuts_bonus_nonneg _) (by linarith) (by linarith)
  have big : 1000 * o ≤ M * o := mul_le_mul_of_nonneg_right (by exact_mod_cast not_lt.1 hM) h0.le
  by_cases hs : ∑ j ∈ Finset.range (M + 1), fullCutsBonus (k j) ≤ ((M + 1 : ℕ) : ℝ) / 8000
  swap
  · have e : ((M + 1 : ℕ) : ℝ) / 8000 * o = (M * o + o) / 8000 := by rw [← eN']; ring
    exact light _ (by positivity) (not_le.1 hs).le (by rw [e]; linarith) (by rw [e]; linarith)
  by_cases hl : E ≤ (M * o + o) / 400
  swap
  · have hl := not_le.1 hl
    exact light 0 le_rfl (Finset.sum_nonneg fun j _ => fullCuts_bonus_nonneg _) (by linarith) (by linarith)
  -- a long row with few full cuts, in which few parts do not fit
  have N := RowLengthsNest.long (V := GrowthSum X) (G := (missBox X o c k).G) (g' := 149 / 10000 * (M * o + o) - 6 / 25 * o) (κ' := 4875 / 10000 * (M * o + o) - 4 * o) (L' := (1 + 1 / 4000000000) * (M * o + o) + (M * o + o) / 200)
    K P up ne hs (by rw [s4, eN']; exact hl) z3.ge z6.ge (by linarith) (le_of_eq (by rw [← eN']; ring)) (by linarith) (by rw [eN, eN']; linarith) (by linarith) (le_of_eq (by rw [← eN']; ring))
  rw [nodes, firstLinks_door_zero, firstLinks_door_last] at N
  exact ⟨_, _, _, ⟨by linarith, by linarith, by linarith, by linarith⟩, ⟨_, _, N⟩, r1, r2⟩

end Boxes

/-- A copy of a good box, inside any graph on `Fin m`. -/
theorem RowLengthsGood.chain {X : GrowthBox} {L g κ H : ℝ} (h : RowLengthsGood X L g κ H) {m : ℕ} (e : X.V ≃ Fin m) {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ}
    (h1 : ∀ a b, G.Adj (e a) (e b) ↔ X.G.Adj a b) (h2 : ∀ a b, lo s(e a, e b) = X.lo s(a, b) ∧ hi s(e a, e b) = X.hi s(a, b)) :
    RowLengthsChain G lo hi Finset.univ (e (X.port false)) (e (X.port true)) := by
  obtain ⟨⟨A, Z, hP⟩, -, -⟩ := h
  let fX := X.fin
  let dX := X.dec
  obtain ⟨A', Z', hZ'⟩ := hP.copy e.toEmbedding (G' := G) (lo' := lo) (hi' := hi) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩
  exact ⟨A', L, g, κ, H, Z', by simpa using hZ'⟩

/-- A copy of a good box is an instance of this file. -/
theorem RowLengthsGood.nested {X : GrowthBox} {L g κ H : ℝ} (h : RowLengthsGood X L g κ H) {K : Known} (hK : FirstCopy X K) : RowLengthsNested K := by
  obtain ⟨e, h1, h2, h3, h4⟩ := hK
  unfold RowLengthsNested
  rw [h3, h4]
  exact h.chain e h1 h2

/-- **Every good box is an instance of the model**, with `ϑ = 2` if some interval is `[ℓ, 2 ℓ]`.  (`miss_known_of` asks for a plan with the ratio `growthRatio`.) -/
theorem RowLengthsGood.known {X : GrowthBox} {L g κ H : ℝ} (h : RowLengthsGood X L g κ H) (h2 : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b)) : ∃ K : Known, FirstCopy X K ∧ K.vartheta = 2 := by
  let fX := X.fin
  let e : X.V ≃ Fin (Fintype.card X.V) := Fintype.equivFin X.V
  let G' : SimpleGraph (Fin (Fintype.card X.V)) := X.G.comap e.symm
  let lo' : Sym2 (Fin (Fintype.card X.V)) → ℝ := fun E => X.lo (E.map e.symm)
  let hi' : Sym2 (Fin (Fintype.card X.V)) → ℝ := fun E => X.hi (E.map e.symm)
  have hG : ∀ a b, G'.Adj (e a) (e b) ↔ X.G.Adj a b := fun a b => by simp [G']
  have hl : ∀ a b, lo' s(e a, e b) = X.lo s(a, b) ∧ hi' s(e a, e b) = X.hi s(a, b) := fun a b => by simp [lo', hi']
  have hE : ∀ E ∈ G'.edgeSet, 0 < lo' E ∧ lo' E ≤ hi' E ∧ hi' E ≤ 2 * lo' E := fun E hE => by
    induction E using Sym2.ind with
    | _ a b => exact h.2.1 (e.symm a) (e.symm b) hE
  obtain ⟨T, hT⟩ := (h.chain e hG hl).plan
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
      s_ne_t := fun a => h.2.2 (e.injective a) }
  obtain ⟨a, b, h1, h2⟩ := h2
  have h3 : s(e a, e b) ∈ K.G.edgeSet := (hG a b).2 h1
  refine ⟨K, ⟨e, hG, hl, rfl, rfl⟩, le_antisymm ?_ ?_⟩
  · have : Nonempty K.G.edgeSet := ⟨⟨_, h3⟩⟩
    exact ciSup_le fun E => (div_le_iff₀ (hE E.1 E.2).1).2 (hE E.1 E.2).2.2
  · have h4 := hi_le_vartheta_mul K h3
    rw [show K.hi s(e a, e b) = 2 * K.lo s(e a, e b) from ((hl a b).2.trans h2).trans (congrArg _ (hl a b).1.symm)] at h4
    exact le_of_mul_le_mul_right h4 (hE _ h3).1

/-! ## Trees of rows of any lengths -/

/-- **Trees of rows.**  `RowLengthsTree o' X`: the box `X` may stand beside cuts of weight `o'`.  A box is a row of any number `M` of boxes (`M = 0`: a single link), which may have different lengths, depths and weights; its cuts have the weight `o`, with `9/5 o ≤ o'`, and may be
dearer or cheaper than cuts of other rows at the same depth.  Every link has a lower end of its own in `[o, (1 + 10^-10) o]`, and twice that as upper end; the inner cuts have all links, are pairs or have three links, in any order. -/
inductive RowLengthsTree : ℝ → GrowthBox → Prop
  | row {M : ℕ} {X : Fin M → GrowthBox} {o o' : ℝ} (h0 : 0 < o) (h : ∀ j, RowLengthsTree o (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {k : ℕ → MissKind} (hk : ThreePattern M k) (ho : 9 / 5 * o ≤ o') :
      RowLengthsTree o' (missBox X o c k)

/-- **Every box of such a tree keeps the invariant.** -/
theorem rowLengths_tree_good {o : ℝ} {X : GrowthBox} (h : RowLengthsTree o X) : ∃ L g κ, RowLengthsInv o L g κ ∧ RowLengthsGood X L g κ o := by
  induction h with
  | row h0 _ hc hk ho ih => exact rowLengths_box ih h0 hc hk ho

/-- The first cut of a row has an interval `[ℓ, 2 ℓ]`. -/
theorem rowLengths_link {M : ℕ} (X : Fin M → GrowthBox) (o : ℝ) (c : Sym2 (GrowthSum X) → ℝ) {k : ℕ → MissKind} :
    ∃ a b, (missBox X o c k).G.Adj a b ∧ (missBox X o c k).hi s(a, b) = 2 * (missBox X o c k).lo s(a, b) := by
  obtain ⟨-, h2, h3⟩ := mixedRow_first_cut X o c false
  exact ⟨firstDoor X false 0, firstDoor X false 1, (missBox_adj (Nat.zero_le _) false false).2 ⟨false, false, by cases k 0 <;> rfl, rfl, rfl⟩, h3.trans (congrArg _ h2.symm)⟩

/-- **Rows of any lengths, mixed in any way, at any depth**: the box is an instance of the model with `ϑ = 2`, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it for all true weights.  The constant does not depend on the lengths, the depth or the weights. -/
theorem rowLengths_tree {o : ℝ} {X : GrowthBox} (h : RowLengthsTree o X) :
    (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000 := by
  obtain ⟨L, g, κ, -, hX⟩ := rowLengths_tree_good h
  refine ⟨hX.known ?_, fun I hI => rowLengths_nested (hX.nested hI)⟩
  cases h with
  | row => exact rowLengths_link _ _ _

/-! ## Levels whose rows have different lengths -/

/-- **Levels.**  As `FullCutsLevels`, but **every row has a length `M ≥ 1` of its own**: the boxes of one row, and the rows of one level, may have different lengths. -/
inductive RowLengthsLevels (o : ℕ → ℝ) : ℕ → GrowthBox → Prop
  | zero : RowLengthsLevels o 0 (missBox (M := 0) (fun j => j.elim0) 1 (fun _ => 1) fun _ => .full)
  | succ {n M : ℕ} (hM : 1 ≤ M) {X : Fin M → GrowthBox} (h : ∀ j, RowLengthsLevels o n (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {k : ℕ → MissKind} (hk : ThreePattern M k) :
      RowLengthsLevels o (n + 1) (missBox X (o n) c k)

theorem rowLengths_one : (1 : ℝ) ≤ 1 ∧ 1 ≤ fullCutsBand := ⟨le_rfl, by unfold fullCutsBand; norm_num⟩

/-- The levels of `EstimatesFullCuts`, with one length `m`, are a special case. -/
theorem rowLengths_of_fullCuts {m : ℕ} (hm : 1 ≤ m) {o : ℕ → ℝ} {n : ℕ} {X : GrowthBox} (h : FullCutsLevels m o n X) : RowLengthsLevels o n X := by
  induction h with
  | zero => exact .zero
  | succ _ hc hk ih => exact .succ hm ih hc hk

theorem rowLengths_pos {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (n : ℕ) : 0 < o n := by
  induction n with
  | zero => linarith
  | succ n ih => linarith [h1 n]

theorem RowLengthsLevels.tree {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) {n : ℕ} {X : GrowthBox} (h : RowLengthsLevels o n X) : RowLengthsTree (o n) X := by
  induction h with
  | zero => exact .row one_pos (fun j => j.elim0) (fun _ => rowLengths_one) (fun _ _ => Or.inl rfl) (by linarith)
  | @succ n _ _ _ _ _ hc _ hk ih => exact .row (rowLengths_pos h0 h1 n) ih hc hk (h1 n)

theorem rowLengths_card {o : ℕ → ℝ} {n : ℕ} {X : GrowthBox} (h : RowLengthsLevels o n X) : n + 2 ≤ Nat.card X.V := by
  have fin : ∀ X : GrowthBox, Finite X.V := fun X => let _ := X.fin; Finite.of_fintype _
  have h2 : Nat.card Bool = 2 := by simp
  induction h with
  | zero =>
    have := fin (missBox (M := 0) (fun j => j.elim0) 1 (fun _ => 1) fun _ => .full)
    have h := Nat.card_le_card_of_injective (β := (missBox (M := 0) (fun j => j.elim0) 1 (fun _ => 1) fun _ => .full).V) (Sum.inl : Bool → GrowthSum _) Sum.inl_injective
    omega
  | @succ n M hm X h c hc k hk ih =>
    have := fin (missBox X (o n) c k)
    have := fin (X ⟨0, hm⟩)
    let f : Bool ⊕ (X ⟨0, hm⟩).V → GrowthSum X := Sum.map id fun x => ⟨⟨0, hm⟩, x⟩
    have hf : Function.Injective f := Function.injective_id.sumMap fun a b h => by simpa using h
    have h := Nat.card_le_card_of_injective (β := (missBox X (o n) c k).V) f hf
    rw [Nat.card_sum] at h
    have := ih ⟨0, hm⟩
    omega

/-- **Levels with rows of different lengths**, any depth, any growth `≥ 9/5`, inner cuts full, pairs or with three links in any order: each box of level `n` is an instance with `ϑ = 2` and at least `n + 2` nodes, and `fullCutsRule` has ratio at most
`2 - 1/(1.5 · 10^11)` on it for all true weights. -/
theorem rowLengths_levels {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) {n : ℕ} {X : GrowthBox} (h : RowLengthsLevels o n X) : FullCutsSolved n X := by
  obtain ⟨⟨K, h2, h3⟩, h4⟩ := rowLengths_tree (h.tree h0 h1)
  refine ⟨⟨K, h2, h3, ?_⟩, h4⟩
  obtain ⟨e, -⟩ := h2
  have := rowLengths_card h
  rwa [Nat.card_congr e, Nat.card_fin] at this

/-- **All lengths occur side by side, at every depth**: for any lengths `ℓ 0, …, ℓ (M - 1) ≥ 1` (for example `1, 2, 250, 10^6`) and any pattern `k` of the cuts there is a box of level `n + 2`, a row of `M` boxes with cuts as in `k`, whose box `j` is a row of `ℓ j`
boxes of level `n`; and it is solved. -/
theorem rowLengths_exists {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (n : ℕ) {M : ℕ} (hM : 1 ≤ M) (ℓ : Fin M → ℕ) (hℓ : ∀ j, 1 ≤ ℓ j) {k : ℕ → MissKind} (hk : ThreePattern M k) :
    ∃ (Y : ∀ j, Fin (ℓ j) → GrowthBox) (c : ∀ j, Sym2 (GrowthSum (Y j)) → ℝ) (d : Sym2 (GrowthSum fun j => missBox (Y j) (o n) (c j) fun _ => .full) → ℝ), (∀ j i, RowLengthsLevels o n (Y j i)) ∧
      RowLengthsLevels o (n + 2) (missBox (fun j => missBox (Y j) (o n) (c j) fun _ => .full) (o (n + 1)) d k) ∧ FullCutsSolved (n + 2) (missBox (fun j => missBox (Y j) (o n) (c j) fun _ => .full) (o (n + 1)) d k) := by
  have ex : ∀ n, ∃ X, RowLengthsLevels o n X := fun n => by
    induction n with
    | zero => exact ⟨_, .zero⟩
    | succ n ih =>
      obtain ⟨X, hX⟩ := ih
      exact ⟨_, .succ le_rfl (X := fun _ : Fin 1 => X) (fun _ => hX) (c := fun _ => 1) (fun _ => rowLengths_one) (k := fun _ => .full) fun _ _ => Or.inl rfl⟩
  obtain ⟨X, hX⟩ := ex n
  have lev := RowLengthsLevels.succ hM (X := fun j => missBox (fun _ : Fin (ℓ j) => X) (o n) (fun _ => 1) fun _ => .full)
    (fun j => .succ (hℓ j) (fun _ => hX) (fun _ => rowLengths_one) fun _ _ => Or.inl rfl) (c := fun _ => 1) (fun _ => rowLengths_one) hk
  exact ⟨fun _ _ => X, fun _ _ => 1, fun _ => 1, fun _ _ => hX, lev, rowLengths_levels h0 h1 lev⟩

end MobilityMatters.Survey.OnlineExploration.EstimatesRowLengths
