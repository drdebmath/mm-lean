module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanRungs
@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders with gaps of any sizes, an absolute constant

Hub task #7676 (continues `EstimatesFanRungs`, #7674), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  Of the task, **item (1) is proved in full**, with fewer conditions than asked.  Of **item (2)** the gain is proved in full; the ratio is proved with a constant that falls with the quotient of the two links **of one gap**.
In the classes below no family forces `min(ϑ, 2)` for `5/3 ≤ ϑ ≤ 2`, with bounded `C` in `FanScalesGaps` and bounded `D` in `fanScales_ratio_between`.

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `n` lies between the columns `n` and `n + 1` and has two side links, on the sides `false` (short) and `true` (long).  `m n` is the smaller one by lower ends (`fanTwoGatesMin`).  **No theorem of this file on the gain or the ratio asks anything of a rung, or compares two gaps of `T` with each other.**

1. **The gain in any ladder** (`fanScales_gain`, `fanScales_gain_any`): for any two ends, on any sides and in any order, the gain is `10⁻¹⁷⁵` times the sum of `m n` over **all** gaps between the ends.  There is no condition on the side links.
2. **Item (1)**: the ratio is at most `min(ϑ, 2) - 10⁻²¹⁰` for `5/3 ≤ ϑ ≤ 2`
   * in the class `FanRungsGaps` of #7674 with **any** `C` (`fanScales_ratio_rungs`), where #7674 has `1 / (10⁶³ C)`; its conditions `long`, `light` and `apart` are not used;
   * in every ladder whose link on the side `false` is the shorter one in each gap, with both ends on this side (`fanScales_ratio_short`).  Instances: all positive rungs, short and long links with `ε j ≤ l j`, and any two different nodes of the short side (`fanScales_example`).
3. **Item (2)** (`FanScalesGaps`, `fanScales_ratio`): in a heavy gap the link on the side `false` may be up to `C` times the other one; ratio at most `min(ϑ, 2) - 1 / (10²¹⁰ C²)`.
4. **Any sides** (`fanScales_ratio_between`): if the side `false` is at most `D` times the sum of `m n` between the ends, the ratio is at most `min(ϑ, 2) - 1 / (10²⁰⁶ D)`.

## Proof

*Which gaps count* (`fanScales_pick`).  The part of gap `n` begins at the first column `q n` for which the short links of the columns `q n, …, n` are together at most `m n / 1000`.  Take the last gap, skip the gaps in its part, go on with the last gap before the part.  The parts are apart, and the skipped gaps are light against the gap that covers them.
Slow growth over many gaps makes the parts shorter, but does no harm.

*A step at every gap* (`fanScales_step`, a `FanTiesStep`).  Let `κ = m n` and `σ = κ / 1000`; the start lies before the part.  The part cannot be made longer, so the short links from column `q n - 1` on are more than `σ`.

* A rung `j` of the part is at most `σ`, and the long links from column `j` to the gap are at most `8 σ`: the two nodes before the gap are near each other, and the robot looks at both links of the gap (`fanRungs_step_look`).
* Otherwise there is a column behind which all rungs are at least `σ`, while the side links from it to the gap are together at least `σ` (`fanScales_step_group`).  Go to the last column `b` from which on they are at least `κ / 10⁷`.
  * If on one side the links behind `b` without any two still have the sum `κ / 10¹⁷³`, then `fanGroups_step_long` is the step; for the side `false` in the ladder with exchanged sides (`fanScales_step_swap`).
  * If not, at most five gaps matter.  One of them, `j`, outweighs everything between it and the gap `n` (`fanScales_peel`), and `fanRungs_step` works for the part behind `j` with a smaller `κ`; the sides are exchanged if the link of `j` on the side `false` is the longer one.

So the long link before the part, which gave the factor `C` in #7674, need not be compared with the gap.

*The start inside a part*: this holds for at most one of the chosen gaps.  This gap alone gains by `fanRungs_one`, or the others have half of the sum.

No program was run for this file.

## Status

"Ladder data" means: `RungsLadder`, lower ends `> 0` on the links.  "At the gap" means: `n < K`, the start in the columns up to `n`, the end (a node of the ladder) behind the gap.

| source | Lean | status |
|---|---|---|
| (none) one gap that outweighs all behind it; the gaps that count | `fanScales_peel`, `fanScales_pick` | PROVED (hypotheses: terms `≥ 0`; for the first `R ≥ 1`, `β ≥ 0`, terms outside `U` together at most `β`, the whole sum above `(2 R)^card β`; for the second `q n ≤ n` and the terms from `q n` to `n` together at most term `n`) |
| (none) the ladder with exchanged sides, its links and uses | `fanScales_swap`, `fanScales_edge`, `fanScales_link_link`, `fanScales_links`, `fanScales_use`, `fanScales_same` | PROVED (hypotheses: `RungsLadder` for the first; no hypotheses for `fanScales_edge`, `fanScales_link_link` and `fanScales_use`; for `fanScales_same`: `FanTiesSame` in the ladder with exchanged sides; for `fanScales_links` each `x ∈ F` is in `oppositeLinks K` with `x.2 ≤ n` and `q ≤ x.2 + 1`) |
| (none) a step there is a step here | `fanScales_step_swap` | PROVED (hypothesis: `FanTiesStep` in the ladder with exchanged sides) |
| (none) two known steps for either side | `fanScales_long`, `fanScales_before` | PROVED (hypotheses: ladder data, lower ends `≥ 0` everywhere, `θ ≥ 5/3`, at the gap, start not in the group; for the first those of `fanGroups_step_long`, for the second `0 < κ ≤` both links of the gap and the link `j` on the side `f`, other side behind `j` at most `κ / 10²⁸`) |
| (none) the step behind a column with large rungs behind it | `fanScales_step_group` | PROVED (hypotheses: ladder data, lower ends `≥ 0` everywhere, `θ ≥ 5/3`, at the gap, start not in the columns `a + 1, …, n`, `0 < κ ≤` both links of the gap, rungs there `≥ κ / 1000`, side links from column `a` to the gap together `≥ κ / 1000`) |
| (none) the step at every gap | `fanScales_step` | PROVED (hypotheses: ladder data, lower ends `≥ 0` everywhere, `θ ≥ 5/3`, at the gap, start in a column up to `m < n`, `0 < κ ≤` both links of the gap, 1000 times the short links from column `m + 1` at most `κ`, from column `m` at least `κ`) |
| (none) steps in parts that are apart | `fanScales_many` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, both ends in the ladder, a step with gain `≥ 0` at each gap of `S`, the parts apart) |
| (none) items (1), (2): the gain | `fanScales_gain_false`, `fanScales_gain`, `fanScales_gain_any` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, two columns of the ladder; for the first two the start is not to the right of the end; for the first also the start on the side `false` and lower ends `≥ 0` everywhere) |
| (none) the ratio by the gaps between the ends | `fanScales_ratio_between` | PROVED (hypotheses: `RungsLadder` on all nodes, `5/3 ≤ ϑ ≤ 2`, `D ≥ 1`, side `false` at most `D` times the smaller links between the ends) |
| (none) item (2): plan and ratio | `FanScalesGaps.plan`, `fanScales_ratio` | PROVED (hypotheses: `RungsLadder`, `FanScalesGaps`, `C ≥ 1`, `5/3 ≤ ϑ ≤ 2`, both ends on the side `false`; for the plan lower ends `> 0` and `η · 10²¹⁰ C² ≤ 1`) |
| (none) item (1): the class of #7674 | `fanScales_of_rungs`, `fanScales_ratio_rungs` | PROVED (hypotheses: `FanRungsGaps` with any `C`; for the ratio also `RungsLadder` on all nodes, `5/3 ≤ ϑ ≤ 2`, both ends on the side `false`) |
| (none) item (1): every ladder with a short side | `fanScales_ratio_short` | PROVED (hypotheses: `RungsLadder` on all nodes, link on the side `false` at most the other one in each gap, `5/3 ≤ ϑ ≤ 2`, both ends on the side `false`) |
| (none) item (1): the instances | `fanScales_example` | PROVED (hypotheses: rungs and short links `> 0`, `ε j ≤ l j`, `5/3 ≤ θ ≤ 2`, two different columns for the ends) |
| (none) item (2): the ratio with a constant that does not depend on `C` | none | NOT STATED: see below |
| (none) a family of ladders that forces `min(ϑ, 2)` | none | NOT STATED: there is none in the classes above for `5/3 ≤ ϑ ≤ 2` and bounded `C`, `D` |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

`fanRungs_ratio` is, up to the constant, a special case of `fanScales_ratio_rungs`, and `fanRungs_gain` of `fanScales_gain` (its `κ n` are at most the smaller links of different gaps between the ends).

## What is not covered

* **The ratio, if in heavy gaps the link on the side of `s` and `t` is longer than the other one by an unbounded factor** (the rest of item (2)): the gain is there, but it is a part of the smaller links only.  If the best tour costs much more than all smaller links together, and not much more than the side `false`, this gain is too small for the ratio.  The constant falls like `1 / C²`.
* **Ladders whose short side changes by large factors**: the same obstacle.  `fanScales_ratio_between` needs the side `false` to be at most `D` times the smaller links between the ends.
* **Links of the side `false` outside `T`** of more than `1 / (400 C)` of those in `T`, unless their gaps satisfy the condition of `T` too (then they can be put into `T`).
* **Ends on the long side** in the class, in `fanScales_ratio_short` and in the instances.  The gain and `fanScales_ratio_between` allow them; missing is the case that the gaps between the ends are light against those outside and the way between the ends is not.
* **Gaps outside the part between `s` and `t`** give nothing in `fanScales_gain`; the ratio uses `fanTwoGates_gain` for them, which needs a light way from `s` to `t`.
* `ϑ > 2` and `ϑ < 5/3`.  Graphs that are not ladders.  Randomised algorithms.  Lower bounds.  The constants are not optimised.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanScales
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesUnevenSides
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesShortSides
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLadders
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGate
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanTwoGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanThroughGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanManyGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanUnevenGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLightBlocks
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAnyBlocks
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanTies
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGroups
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanRungs

/-! ## Two choices of gaps -/

section Pick

/-- **One gap that outweighs all behind it.**  All but the gaps of `U` are together at most `β`; the whole sum is larger than `(2 R) ^ |U| β`.  Then some gap `j` is at least `R β'`, and all gaps behind it are together at most `β'`. -/
theorem fanScales_peel {g : ℕ → ℝ} (g0 : ∀ m, 0 ≤ g m) {b n : ℕ} {R : ℝ} (hR : 1 ≤ R) (U : Finset ℕ) : U ⊆ Finset.Ico b n → ∀ β, 0 ≤ β → ∑ m ∈ Finset.Ico b n \ U, g m ≤ β → (2 * R) ^ U.card * β < ∑ m ∈ Finset.Ico b n, g m →
    ∃ j β', b ≤ j ∧ j < n ∧ β ≤ β' ∧ β' ≤ (2 * R) ^ U.card * β ∧ R * β' ≤ g j ∧ ∑ m ∈ Finset.Ico (j + 1) n, g m ≤ β' := by
  induction U using Finset.induction_on_max with
  | empty =>
    intro _ β _ h1 h2
    rw [Finset.sdiff_empty] at h1
    rw [Finset.card_empty, pow_zero, one_mul] at h2
    exact absurd h1 (not_le.2 h2)
  | insert a s hlt ih =>
    intro hU β β0 h1 h2
    have has : a ∉ s := fun h => lt_irrefl _ (hlt a h)
    obtain ⟨a1, a2⟩ := Finset.mem_Ico.1 (hU (Finset.mem_insert_self a s))
    have p1 : (1 : ℝ) ≤ 2 * R := by linarith
    by_cases ha : R * β ≤ g a
    · refine ⟨a, β, a1, a2, le_rfl, le_mul_of_one_le_left β0 (one_le_pow₀ p1), ha, le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun m _ _ => g0 m) h1⟩
      obtain ⟨m1, m2⟩ := Finset.mem_Ico.1 hm
      refine Finset.mem_sdiff.2 ⟨Finset.mem_Ico.2 ⟨by omega, m2⟩, fun h => ?_⟩
      rcases Finset.mem_insert.1 h with h | h
      · omega
      · have := hlt m h; omega
    · have e1 : g a + ∑ m ∈ Finset.Ico b n \ insert a s, g m = ∑ m ∈ Finset.Ico b n \ s, g m := by
        rw [Finset.sdiff_insert]
        exact Finset.add_sum_erase _ _ (Finset.mem_sdiff.2 ⟨Finset.mem_Ico.2 ⟨a1, a2⟩, has⟩)
      have e2 : (2 * R) ^ (insert a s).card * β = (2 * R) ^ s.card * (2 * R * β) := by
        rw [Finset.card_insert_of_notMem has, pow_succ]; ring
      have e3 : β ≤ R * β := le_mul_of_one_le_left β0 hR
      rw [e2] at h2 ⊢
      obtain ⟨j, β', b1, b2, b3, b4⟩ := ih (fun x hx => hU (Finset.mem_insert_of_mem hx)) (2 * R * β) (by linarith) (by linarith [not_le.1 ha]) h2
      exact ⟨j, β', b1, b2, by linarith, b4⟩

/-- **The gaps that count.**  The part of gap `n` has the columns `q n, …, n`, and the gaps in it are together at most gap `n`.  Then some gaps with parts that are apart carry half of the sum of all.  They are chosen from right to left. -/
theorem fanScales_pick {μ : ℕ → ℝ} {q : ℕ → ℕ} {i k₀ : ℕ} (μ0 : ∀ n, 0 ≤ μ n) (hq : ∀ n, n < k₀ → q n ≤ n ∧ ∑ m ∈ Finset.Ico (q n) n, μ m ≤ μ n) : ∀ k ≤ k₀,
    ∃ S ⊆ Finset.Ico i k, (∀ n ∈ S, ∀ n' ∈ S, n < n' → n < q n') ∧ ∑ n ∈ Finset.Ico i k, μ n ≤ 2 * ∑ n ∈ S, μ n := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases h : i < k
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      obtain ⟨h1, h2⟩ := hq n (by omega)
      obtain ⟨S, s1, s2, s3⟩ := ih (q n) (by omega) (by omega)
      have nS : ∀ m ∈ S, i ≤ m ∧ m < q n := fun m hm => Finset.mem_Ico.1 (s1 hm)
      have hnS : n ∉ S := fun h => by have := nS n h; omega
      refine ⟨insert n S, fun m hm => ?_, fun a ha b hb hab => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hm with rfl | hm
        · exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
        · have := nS m hm; exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
      · rcases Finset.mem_insert.1 ha with ha' | ha' <;> rcases Finset.mem_insert.1 hb with hb' | hb'
        · omega
        · have := nS b hb'; omega
        · rw [hb']; exact (nS a ha').2
        · exact s2 a ha' b hb' hab
      · rw [Finset.sum_insert hnS, Finset.sum_Ico_succ_top (by omega)]
        have S0 : 0 ≤ ∑ n ∈ S, μ n := Finset.sum_nonneg fun m _ => μ0 m
        have : ∑ m ∈ Finset.Ico i n, μ m ≤ 2 * ∑ n ∈ S, μ n + ∑ m ∈ Finset.Ico (q n) n, μ m := by
          rcases le_total i (q n) with h3 | h3
          · rw [← Finset.sum_Ico_consecutive _ h3 h1]; linarith
          · have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left h3) fun m (_ : m ∈ Finset.Ico (q n) n) _ => μ0 m
            linarith
        linarith
    · exact ⟨∅, Finset.empty_subset _, fun n hn => absurd hn (Finset.notMem_empty n), by rw [Finset.Ico_eq_empty h]; simp⟩

end Pick

/-! ## The ladder with its sides exchanged -/

section Swap

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ γ : ℝ} {q n : ℕ} {p e : V}

/-- The columns with the two sides exchanged. -/
def fanScalesSwap (c : Bool → ℕ → V) : Bool → ℕ → V := fun a i => c (!a) i

/-- The same for the number of a link. -/
def fanScalesLink (x : Option Bool × ℕ) : Option Bool × ℕ := (x.1.map not, x.2)

/-- It is a ladder again. -/
theorem fanScales_swap (H : RungsLadder G B K c) : RungsLadder G B K (fanScalesSwap c) := by
  refine ⟨fun a b i j hi hj h => ?_, fun x => ?_, fun x y => ?_⟩
  · obtain ⟨h1, h2⟩ := H.inj _ _ _ _ hi hj h
    exact ⟨Bool.not_inj h1, h2⟩
  · rw [H.mem]; unfold fanScalesSwap
    exact ⟨fun ⟨a, h⟩ => ⟨!a, by simpa using h⟩, fun ⟨a, h⟩ => ⟨!a, h⟩⟩
  · rw [H.link]; unfold fanScalesSwap
    constructor <;> rintro (⟨a, h⟩ | ⟨a, h⟩)
    exacts [Or.inl ⟨!a, by simpa using h⟩, Or.inr ⟨!a, by simpa using h⟩, Or.inl ⟨!a, h⟩, Or.inr ⟨!a, h⟩]

/-- The links. -/
theorem fanScales_edge (c : Bool → ℕ → V) (x : Option Bool × ℕ) : oppositeEdge (fanScalesSwap c) x = oppositeEdge c (fanScalesLink x) := by
  obtain ⟨_ | e, j⟩ := x
  · exact Sym2.eq_swap
  · rfl

/-- Exchanging twice changes nothing. -/
theorem fanScales_link_link (x : Option Bool × ℕ) : fanScalesLink (fanScalesLink x) = x := by
  obtain ⟨_ | e, j⟩ := x
  · rfl
  · simp [fanScalesLink]

/-- The numbers stay in the ladder and in the same gap. -/
theorem fanScales_links {F : Finset (Option Bool × ℕ)} [DecidableEq (Option Bool × ℕ)] (h : ∀ x ∈ F, x ∈ oppositeLinks K ∧ x.2 ≤ n ∧ q ≤ x.2 + 1) : ∀ x ∈ F.image fanScalesLink, x ∈ oppositeLinks K ∧ x.2 ≤ n ∧ q ≤ x.2 + 1 := fun x hx => by
  obtain ⟨⟨y, j⟩, hy, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨h1, h2, h3⟩ := h _ hy
  refine ⟨opposite_links.2 ?_, h2, h3⟩
  obtain ⟨h4, h5⟩ := opposite_links.1 h1
  exact ⟨h4, h5.imp (fun h => by rw [h]; rfl) id⟩

variable [DecidableEq V]

/-- The uses. -/
theorem fanScales_use (T : List V) (x : Option Bool × ℕ) : longRungsUse (fanScalesSwap c) T x = longRungsUse c T (fanScalesLink x) := by
  unfold longRungsUse; rw [fanScales_edge]

/-- The same uses before a column, on both sides. -/
theorem fanScales_same {T T' : List V} (h : FanTiesSame (fanScalesSwap c) q T T') : FanTiesSame c q T T' := fun x hx => by
  have := h (fanScalesLink x) hx
  rwa [fanScales_use, fanScales_use, fanScales_link_link] at this

/-- **A step of the ladder with exchanged sides is a step of the ladder.** -/
theorem fanScales_step_swap {F : Finset (Option Bool × ℕ)} (h : FanTiesStep G B (fanScalesSwap c) lo θ p e q n F γ) : FanTiesStep G B c lo θ p e q n (F.image fanScalesLink) γ := by
  intro Y π hY p1 p2 Good hG
  refine h Y π hY p1 (fun x hx => ?_) Good fun X ρ I x1 x2 x3 x4 x5 => hG X ρ I x1 x2 (fun x hx => ?_) (fanScales_same x4) fun w hw hI Z hZ => ?_
  · obtain ⟨f, i, hi, rfl⟩ := p2 x hx
    exact ⟨!f, i, hi, by simp [fanScalesSwap]⟩
  · obtain ⟨f, i, hi, rfl⟩ := x3 x hx
    exact ⟨!f, i, hi, rfl⟩
  · obtain ⟨Z', z1, z2, z3⟩ := x5 w hw hI Z hZ
    refine ⟨Z', z1, fanScales_same z2, ?_⟩
    rw [Finset.sum_image fun x _ y _ h => by rw [← fanScales_link_link x, h, fanScales_link_link]]
    refine z3.trans_eq ?_
    congr 2
    exact Finset.sum_congr rfl fun x _ => by unfold fanTiesTerm; rw [fanScales_use, fanScales_use, fanScales_edge]

end Swap

/-! ## A step at every gap -/

section Step

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ κ : ℝ} {q n : ℕ} {p e : V}

/-- `fanGroups_step_long` for either side: many small links on the side `f` between large rungs. -/
theorem fanScales_long (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (l0 : ∀ E, 0 ≤ lo E) (hn : n < K) (hpo : ∀ f j, q ≤ j → j ≤ n → p ≠ c f j) (he : ¬ fanTiesLeft c n e) (hr : ∀ m, q ≤ m → m ≤ n → κ ≤ rungsRung c lo m)
    (hs : ∀ a, 10000 * fanGroupsSum c q n lo a ≤ κ) {γ : ℝ} (hγ : 0 < γ) (hγκ : γ ≤ κ / 10) (f : Bool) (hR : ∀ a b, 10 * γ ≤ ∑ m ∈ (Finset.Ico q n).filter fun m => m ≠ a ∧ m ≠ b, rungsSide c lo f m) :
    ∃ F, FanTiesStep G B c lo θ p e q n F γ ∧ ∀ x ∈ F, x ∈ oppositeLinks K ∧ x.2 ≤ n ∧ q ≤ x.2 + 1 := by
  have im : ∀ x ∈ (Finset.Ico q n).image fun m => ((some true, m) : Option Bool × ℕ), x ∈ oppositeLinks K ∧ x.2 ≤ n ∧ q ≤ x.2 + 1 := fun x hx => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hx
    have := Finset.mem_Ico.1 hm
    exact ⟨opposite_links.2 ⟨by omega, Or.inr (by omega)⟩, by dsimp only; omega, by dsimp only; omega⟩
  cases f
  · exact ⟨_, fanScales_step_swap (fanGroups_step_long (fanScales_swap H) h1 hlo l0 hn (fun ⟨i, i1, i2, i3⟩ => hpo false i i1 i2 i3) (fun ⟨f, i, i1, i2⟩ => he ⟨!f, i, i1, i2⟩)
      (fun m m1 m2 => (hr m m1 m2).trans_eq (rungs_rung lo true m).symm) (fun a => hs (!a)) hγ hγκ hR), fanScales_links im⟩
  · exact ⟨_, fanGroups_step_long H h1 hlo l0 hn (fun ⟨i, i1, i2, i3⟩ => hpo true i i1 i2 i3) he hr hs hγ hγκ hR, im⟩

/-- `fanRungs_step` for either side: behind a link `j` on the side `f`, with a light other side. -/
theorem fanScales_before (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (l0 : ∀ E, 0 ≤ lo E) {j : ℕ} (hj : j < n) (hn : n < K) (hp : fanTiesLeft c n p) (hpo : ∀ f i, j + 1 ≤ i → i ≤ n → p ≠ c f i) (he : ¬ fanTiesLeft c n e) (heB : e ∈ B)
    (κ0 : 0 < κ) (hκ : ∀ a, κ ≤ rungsSide c lo a n) (f : Bool) (hl : κ ≤ rungsSide c lo f j) (hs : 10 ^ 28 * ∑ m ∈ Finset.Ico (j + 1) n, rungsSide c lo (!f) m ≤ κ) :
    ∃ y F, j + 1 ≤ y ∧ y ≤ n ∧ FanTiesStep G B c lo θ p e y n F (κ / 10 ^ 28) ∧ ∀ x ∈ F, x ∈ oppositeLinks K ∧ x.2 ≤ n ∧ y ≤ x.2 + 1 := by
  cases f
  · obtain ⟨y, F, y1, y2, y3, y4⟩ := fanRungs_step (fanScales_swap H) h1 hlo l0 (q := j + 1) (κ := κ) hj hn (by obtain ⟨f, i, i1, i2⟩ := hp; exact ⟨!f, i, i1, by simpa [fanScalesSwap] using i2⟩) (fun ⟨i, i1, i2, i3⟩ => hpo false i i1 i2 i3)
      (fun ⟨f, i, i1, i2⟩ => he ⟨!f, i, i1, i2⟩) heB κ0 (fun a => hκ (!a)) (fun m hm => by rw [show m = j by omega]; exact hl) hs
    exact ⟨y, _, y1, y2, fanScales_step_swap y3, fanScales_links y4⟩
  · exact fanRungs_step H h1 hlo l0 hj hn hp (fun ⟨i, i1, i2, i3⟩ => hpo true i i1 i2 i3) he heB κ0 hκ (fun m hm => by rw [show m = j by omega]; exact hl) hs

/-- **The step behind a column from which on all rungs are large**, if the side links from this column to the gap are not all light. -/
theorem fanScales_step_group (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (l0 : ∀ E, 0 ≤ lo E) {a : ℕ} (han : a < n) (hn : n < K) (hp : fanTiesLeft c n p) (hpo : ∀ f i, a + 1 ≤ i → i ≤ n → p ≠ c f i) (he : ¬ fanTiesLeft c n e) (heB : e ∈ B)
    (κ0 : 0 < κ) (hκ : ∀ a, κ ≤ rungsSide c lo a n) (hr : ∀ j, a + 1 ≤ j → j ≤ n → κ / 1000 ≤ rungsRung c lo j) (hG : κ / 1000 ≤ ∑ m ∈ Finset.Ico a n, rungsBoth c lo m) :
    ∃ y F, a + 1 ≤ y ∧ y ≤ n ∧ FanTiesStep G B c lo θ p e y n F (κ / 10 ^ 174) ∧ ∀ x ∈ F, x ∈ oppositeLinks K ∧ x.2 ≤ n ∧ y ≤ x.2 + 1 := by
  classical
  have g0 : ∀ m, 0 ≤ rungsBoth c lo m := fun m => add_nonneg (l0 _) (l0 _)
  have sg : ∀ f m, rungsSide c lo f m ≤ rungsBoth c lo m := fun f m => by
    cases f
    exacts [le_add_of_nonneg_right (l0 _), le_add_of_nonneg_left (l0 _)]
  -- the last column with side links behind it that are not light
  obtain ⟨b, b1, b2, b3, b4⟩ : ∃ b, a ≤ b ∧ b < n ∧ κ / 10 ^ 7 ≤ ∑ m ∈ Finset.Ico b n, rungsBoth c lo m ∧ ∑ m ∈ Finset.Ico (b + 1) n, rungsBoth c lo m < κ / 10 ^ 7 := by
    have hPa : κ / 10 ^ 7 ≤ ∑ m ∈ Finset.Ico a n, rungsBoth c lo m := by linarith
    have h3 := Nat.findGreatest_spec (P := fun b => κ / 10 ^ 7 ≤ ∑ m ∈ Finset.Ico b n, rungsBoth c lo m) han.le hPa
    have h4 := Nat.le_findGreatest (P := fun b => κ / 10 ^ 7 ≤ ∑ m ∈ Finset.Ico b n, rungsBoth c lo m) han.le hPa
    have h5 := Nat.findGreatest_le (P := fun b => κ / 10 ^ 7 ≤ ∑ m ∈ Finset.Ico b n, rungsBoth c lo m) n
    have h6 := fun k => Nat.findGreatest_is_greatest (P := fun b => κ / 10 ^ 7 ≤ ∑ m ∈ Finset.Ico b n, rungsBoth c lo m) (n := n) (k := k)
    generalize Nat.findGreatest (fun b => κ / 10 ^ 7 ≤ ∑ m ∈ Finset.Ico b n, rungsBoth c lo m) n = b at h3 h4 h5 h6
    have hb : b < n := by
      refine lt_of_le_of_ne h5 fun h => ?_
      rw [h, Finset.Ico_self, Finset.sum_empty] at h3
      have : 0 < κ / 10 ^ 7 := by positivity
      linarith
    exact ⟨b, h4, hb, h3, not_le.1 (h6 (b + 1) (Nat.lt_succ_self b) hb)⟩
  by_cases hex : ∃ f, ∀ u v, 10 * (κ / 10 ^ 174) ≤ ∑ m ∈ (Finset.Ico (b + 1) n).filter fun m => m ≠ u ∧ m ≠ v, rungsSide c lo f m
  · -- many small links on one side
    obtain ⟨f, hf⟩ := hex
    obtain ⟨F, f1, f2⟩ := fanScales_long H h1 hlo l0 (q := b + 1) (κ := κ / 1000) hn (fun f i i1 i2 => hpo f i (by omega) i2) he (fun m m1 m2 => hr m (by omega) m2) (fun f => by
      have : fanGroupsSum c (b + 1) n lo f ≤ ∑ m ∈ Finset.Ico (b + 1) n, rungsBoth c lo m := Finset.sum_le_sum fun m _ => sg f m
      linarith) (γ := κ / 10 ^ 174) (by positivity) (by linarith) f hf
    exact ⟨b + 1, F, by omega, by omega, f1, f2⟩
  · -- at most five gaps matter
    push Not at hex
    obtain ⟨u, v, h3⟩ := hex false
    obtain ⟨u', v', h4⟩ := hex true
    set U := ({b, u, v, u', v'} : Finset ℕ).filter (· ∈ Finset.Ico b n) with hU
    have cU : U.card ≤ 5 := (Finset.card_filter_le _ _).trans Finset.card_le_five
    have off : ∑ m ∈ Finset.Ico b n \ U, rungsBoth c lo m ≤ 20 * (κ / 10 ^ 174) := by
      have h5 : ∀ m ∈ Finset.Ico b n \ U, m ∈ Finset.Ico (b + 1) n ∧ m ≠ u ∧ m ≠ v ∧ m ≠ u' ∧ m ≠ v' := fun m hm => by
        obtain ⟨m1, m2⟩ := Finset.mem_sdiff.1 hm
        have m3 : m ∉ ({b, u, v, u', v'} : Finset ℕ) := fun h => m2 (Finset.mem_filter.2 ⟨h, m1⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at m3
        obtain ⟨m4, m5⟩ := Finset.mem_Ico.1 m1
        exact ⟨Finset.mem_Ico.2 ⟨by have := m3.1; omega, m5⟩, m3.2⟩
      have h6 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m => rungsSide c lo false m) (fun m hm => Finset.mem_filter.2 ⟨(h5 m hm).1, (h5 m hm).2.1, (h5 m hm).2.2.1⟩ : Finset.Ico b n \ U ⊆ (Finset.Ico (b + 1) n).filter fun m => m ≠ u ∧ m ≠ v) fun m _ _ => l0 _
      have h7 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m => rungsSide c lo true m) (fun m hm => Finset.mem_filter.2 ⟨(h5 m hm).1, (h5 m hm).2.2.2⟩ : Finset.Ico b n \ U ⊆ (Finset.Ico (b + 1) n).filter fun m => m ≠ u' ∧ m ≠ v') fun m _ _ => l0 _
      unfold rungsBoth
      rw [Finset.sum_add_distrib]
      linarith
    have pw : (2 * (2 * 10 ^ 28 : ℝ)) ^ U.card * (20 * (κ / 10 ^ 174)) ≤ κ / 10 ^ 29 := by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 * (2 * 10 ^ 28) by norm_num) cU) (show 0 ≤ 20 * (κ / 10 ^ 174) by positivity)
      refine this.trans ?_
      rw [show (2 * (2 * 10 ^ 28 : ℝ)) ^ 5 * (20 * (κ / 10 ^ 174)) = κ * ((2 * (2 * 10 ^ 28 : ℝ)) ^ 5 * 20 / 10 ^ 174) by ring, div_eq_mul_one_div κ]
      exact mul_le_mul_of_nonneg_left (by norm_num) κ0.le
    obtain ⟨j, β, j1, j2, j3, j4, j5, j6⟩ := fanScales_peel g0 (show (1 : ℝ) ≤ 2 * 10 ^ 28 by norm_num) U (fun m hm => (Finset.mem_filter.1 hm).2) _ (by positivity) off (by linarith)
    have β0 : 0 < β := lt_of_lt_of_le (by positivity) j3
    obtain ⟨f, hf⟩ : ∃ f, 10 ^ 28 * β ≤ rungsSide c lo f j := by
      by_contra h
      push Not at h
      have := h false
      have := h true
      unfold rungsBoth at j5
      linarith
    obtain ⟨y, F, y1, y2, y3, y4⟩ := fanScales_before H h1 hlo l0 (κ := 10 ^ 28 * β) j2 hn hp (fun f i i1 i2 => hpo f i (by omega) i2) he heB (by positivity) (fun a => le_trans (by linarith) (hκ a)) f hf
      (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun m _ => sg _ m).trans j6) (by positivity))
    exact ⟨y, F, by omega, y2, fanGroups_step_mono y3 (by linarith), y4⟩

/-- **A step at every gap.**  `κ` is at most both links of the gap.  The part `m + 1, …, n` of the ladder has light short links and cannot be made longer to the left; the start lies before it.  **Nothing is asked of the rungs, of the long links, or of the sizes of the gaps before this one.** -/
theorem fanScales_step (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (l0 : ∀ E, 0 ≤ lo E) {f₀ : Bool} {i m : ℕ} (him : i ≤ m) (hmn : m < n) (hn : n < K) (he : ¬ fanTiesLeft c n e) (heB : e ∈ B)
    (κ0 : 0 < κ) (hκ : ∀ a, κ ≤ rungsSide c lo a n) (hs : 1000 * ∑ j ∈ Finset.Ico (m + 1) n, rungsSide c lo false j ≤ κ) (hm : κ ≤ 1000 * ∑ j ∈ Finset.Ico m n, rungsSide c lo false j) :
    ∃ y F, m + 1 ≤ y ∧ y ≤ n ∧ FanTiesStep G B c lo θ (c f₀ i) e y n F (κ / 10 ^ 174) ∧ ∀ x ∈ F, x ∈ oppositeLinks K ∧ x.2 ≤ n ∧ y ≤ x.2 + 1 := by
  classical
  have hp : fanTiesLeft c n (c f₀ i) := ⟨_, i, by omega, rfl⟩
  have hpo : ∀ f j, m + 1 ≤ j → j ≤ n → c f₀ i ≠ c f j := fun f j j1 j2 h => by
    have := (H.inj _ _ _ _ (by omega) (by omega) h).2; omega
  by_cases hA : ∃ y, m + 1 ≤ y ∧ y ≤ n ∧ rungsRung c lo y ≤ κ / 1000 ∧ ∑ j ∈ Finset.Ico y n, rungsSide c lo true j ≤ 8 * (κ / 1000)
  · -- the two nodes before the gap are near each other: look at both links of the gap
    obtain ⟨y, y1, yn, y3, y4⟩ := hA
    obtain ⟨l, a1, a2, a3⟩ := fanGroups_up H false (i := y) (n - y) (by omega)
    obtain ⟨l', b1, b2, b3⟩ := fanGroups_up H true (i := y) (n - y) (by omega)
    rw [Nat.add_sub_cancel' yn] at a1 a3 b1 b3
    obtain ⟨M, m1, m2, m3⟩ := longRungs_glue (ladders_reverse a1) (rungs_pair (H.rung false (yn.trans hn.le)))
    obtain ⟨L, k1, k2, k3⟩ := longRungs_glue m1 b1
    refine ⟨y, _, y1, yn, fanGroups_step_mono (fanRungs_step_look H h1 hlo yn hn hp he k1 (fun x hx => ?_) ?_ κ0 hκ) (by linarith), fun x hx => ?_⟩
    · rw [k3, m3, List.mem_reverse, a3, b3] at hx
      rcases hx with (⟨j, j1, j2, j3⟩ | hx) | ⟨j, j1, j2, j3⟩
      · exact ⟨_, j, j1, j2, j3⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        exacts [⟨_, y, le_rfl, yn, rfl⟩, ⟨_, y, le_rfl, yn, List.mem_singleton.1 hx⟩]
      · exact ⟨_, j, j1, j2, j3⟩
    · rw [k2, m2, looks_reverse, rungs_pair_weight, a2, b2, Nat.add_sub_cancel' yn]
      change 100 * (∑ j ∈ Finset.Ico y n, rungsSide c lo false j + rungsRung c lo y + _) ≤ κ
      have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left y1) fun j (_ : j ∈ Finset.Ico (m + 1) n) _ => l0 s(c false j, c false (j + 1))
      change ∑ j ∈ Finset.Ico y n, rungsSide c lo false j ≤ ∑ j ∈ Finset.Ico (m + 1) n, rungsSide c lo false j at this
      linarith
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨opposite_links.2 ⟨hn.le, Or.inr hn⟩, le_rfl, by dsimp only; omega⟩
      · rw [Finset.mem_singleton.1 hx]
        exact ⟨opposite_links.2 ⟨hn.le, Or.inr hn⟩, le_rfl, by dsimp only; omega⟩
  · push Not at hA
    obtain ⟨a, a1, a2, a3, a4⟩ : ∃ a, m ≤ a ∧ a ≤ n ∧ (∀ j, a + 1 ≤ j → j ≤ n → κ / 1000 ≤ rungsRung c lo j) ∧ κ / 1000 ≤ ∑ j ∈ Finset.Ico a n, rungsBoth c lo j := by
      by_cases hN : ((Finset.Icc (m + 1) n).filter fun j => rungsRung c lo j ≤ κ / 1000).Nonempty
      · -- the last small rung
        obtain ⟨a, h3, h4⟩ : ∃ a ∈ (Finset.Icc (m + 1) n).filter fun j => rungsRung c lo j ≤ κ / 1000, ∀ j ∈ (Finset.Icc (m + 1) n).filter fun j => rungsRung c lo j ≤ κ / 1000, j ≤ a :=
          ⟨_, Finset.max'_mem _ hN, fun j hj => Finset.le_max' _ j hj⟩
        obtain ⟨h5, h6⟩ := Finset.mem_filter.1 h3
        obtain ⟨h7, h8⟩ := Finset.mem_Icc.1 h5
        refine ⟨a, by omega, h8, fun j j1 j2 => ?_, ?_⟩
        · by_contra h
          have := h4 j (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, j2⟩, (not_le.1 h).le⟩)
          omega
        · have h9 := hA a h7 h8 h6
          have : ∑ j ∈ Finset.Ico a n, rungsSide c lo true j ≤ ∑ j ∈ Finset.Ico a n, rungsBoth c lo j := Finset.sum_le_sum fun j _ => le_add_of_nonneg_left (l0 _)
          linarith
      · refine ⟨m, le_rfl, hmn.le, fun j j1 j2 => ?_, ?_⟩
        · by_contra h
          exact hN ⟨j, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨j1, j2⟩, (not_le.1 h).le⟩⟩
        · have : ∑ j ∈ Finset.Ico m n, rungsSide c lo false j ≤ ∑ j ∈ Finset.Ico m n, rungsBoth c lo j := Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (l0 _)
          linarith
    have han : a < n := by
      refine lt_of_le_of_ne a2 fun h => ?_
      rw [h, Finset.Ico_self, Finset.sum_empty] at a4
      linarith
    obtain ⟨y, F, y1, y2⟩ := fanScales_step_group H h1 hlo l0 han hn hp (fun f j j1 j2 => hpo f j (by omega) j2) he heB κ0 hκ a3 a4
    exact ⟨y, F, by omega, y2⟩

end Step

/-! ## The gain at all gaps between the ends -/

section Gain

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {p e : V}

/-- **Steps in parts that are apart** give half of their gains together: every second one is made. -/
theorem fanScales_many [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hp : p ∈ B) (he : e ∈ B) (S : Finset ℕ) {q y : ℕ → ℕ} {F : ℕ → Finset (Option Bool × ℕ)} {γ : ℕ → ℝ}
    (hS : ∀ n ∈ S, q n ≤ y n ∧ y n ≤ n ∧ FanTiesStep G B c lo θ p e (y n) n (F n) (γ n) ∧ (∀ x ∈ F n, x ∈ oppositeLinks K ∧ x.2 ≤ n ∧ y n ≤ x.2 + 1) ∧ 0 ≤ γ n) (hsep : ∀ n ∈ S, ∀ n' ∈ S, n < n' → n < q n') :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B p e (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B p e Z → walkWeight w (W w) + (∑ n ∈ S, γ n) / 2 ≤ θ * walkWeight w Z := by
  classical
  set R : ℕ → Finset ℕ := fun r => S.filter fun n => (S.filter (· < n)).card % 2 = r with hR
  have hsum : ∑ n ∈ R 0, γ n + ∑ n ∈ R 1, γ n = ∑ n ∈ S, γ n := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun n => (S.filter (· < n)).card % 2 = 0) γ]
    congr 2; ext n; simp only [hR, Finset.mem_filter]; constructor <;> rintro ⟨h3, h4⟩ <;> exact ⟨h3, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r, ∑ n ∈ S, γ n ≤ 2 * ∑ n ∈ R r, γ n := by
    rcases le_total (∑ n ∈ R 0, γ n) (∑ n ∈ R 1, γ n) with h | h
    exacts [⟨1, by linarith⟩, ⟨0, by linarith⟩]
  obtain ⟨W, w1, w2, w3⟩ := fanTies_total H h1 h2 hlo hp he (q := y) (F := F) (γ := γ) (R r) (fun n hn => by
    obtain ⟨-, b2, b3, b4, b5⟩ := hS n (Finset.mem_filter.1 hn).1
    exact ⟨b3, by omega, b4, b5⟩) fun n hn n' hn' h => by
    obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hn
    obtain ⟨c3, c4⟩ := Finset.mem_filter.1 hn'
    obtain ⟨x, x1, x2, x3⟩ := fanGroups_between c1 h (c2.trans c4.symm)
    have := hsep x x1 n' c3 x3
    have := (hS n' c3).1
    omega
  exact ⟨W, w1, w2, fun w hw Z hZ => by linarith [w3 w hw Z hZ]⟩

/-- The gain for a start on the side `false` and lower ends that are `≥ 0` everywhere. -/
theorem fanScales_gain_false [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (l0 : ∀ E, 0 ≤ lo E) {b : Bool} {i k : ℕ} (hik : i ≤ k) (hk : k ≤ K) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B (c false i) (c b k) (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c false i) (c b k) Z → walkWeight w (W w) + (∑ n ∈ Finset.Ico i k, fanTwoGatesMin c lo n) / 10 ^ 175 ≤ θ * walkWeight w Z := by
  classical
  have μ0 : ∀ n, 0 ≤ fanTwoGatesMin c lo n := fun n => le_min (l0 _) (l0 _)
  have μp : ∀ n < K, 0 < fanTwoGatesMin c lo n := fun n hn => lt_min (hlo _ _ (H.side false hn)) (hlo _ _ (H.side true hn))
  -- the longest part with light short links
  have parts : ∀ n, ∃ q, n < K → q ≤ n ∧ 1000 * ∑ m ∈ Finset.Ico q n, rungsSide c lo false m ≤ fanTwoGatesMin c lo n ∧ ∀ m, m + 1 = q → fanTwoGatesMin c lo n ≤ 1000 * ∑ j ∈ Finset.Ico m n, rungsSide c lo false j := fun n => by
    by_cases hn : n < K
    · have ex : ∃ q, 1000 * ∑ m ∈ Finset.Ico q n, rungsSide c lo false m ≤ fanTwoGatesMin c lo n := ⟨n, by rw [Finset.Ico_self, Finset.sum_empty, mul_zero]; exact μ0 n⟩
      exact ⟨Nat.find ex, fun _ => ⟨Nat.find_min' ex (by rw [Finset.Ico_self, Finset.sum_empty, mul_zero]; exact μ0 n), Nat.find_spec ex, fun m hm => (not_le.1 (Nat.find_min ex (show m < Nat.find ex by omega))).le⟩⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose q hq using parts
  obtain ⟨S, s1, s2, s3⟩ := fanScales_pick (μ := fanTwoGatesMin c lo) (q := q) (i := i) (k₀ := k) μ0 (fun n hn => by
    obtain ⟨a1, a2, -⟩ := hq n (hn.trans_le hk)
    have : ∑ m ∈ Finset.Ico (q n) n, fanTwoGatesMin c lo m ≤ ∑ m ∈ Finset.Ico (q n) n, rungsSide c lo false m := Finset.sum_le_sum fun m _ => fanTwoGates_min_le c lo false m
    exact ⟨a1, by linarith [μ0 n]⟩) k le_rfl
  have mS : ∀ n ∈ S, i ≤ n ∧ n < k := fun n hn => Finset.mem_Ico.1 (s1 hn)
  have split := Finset.sum_filter_add_sum_filter_not S (fun n => i < q n) fun n => fanTwoGatesMin c lo n
  rcases le_or_gt (∑ n ∈ S.filter (fun n => ¬ i < q n), fanTwoGatesMin c lo n) (∑ n ∈ S.filter (fun n => i < q n), fanTwoGatesMin c lo n) with h | h
  · -- the start lies before the parts
    have steps : ∀ n, ∃ y F, n ∈ S.filter (fun n => i < q n) → q n ≤ y ∧ y ≤ n ∧ FanTiesStep G B c lo θ (c false i) (c b k) y n F (fanTwoGatesMin c lo n / 10 ^ 174) ∧ ∀ x ∈ F, x ∈ oppositeLinks K ∧ x.2 ≤ n ∧ y ≤ x.2 + 1 := fun n => by
      by_cases hn : n ∈ S.filter fun n => i < q n
      · obtain ⟨n1, n2⟩ := Finset.mem_filter.1 hn
        obtain ⟨n3, n4⟩ := mS n n1
        have nK := n4.trans_le hk
        obtain ⟨a1, a2, a3⟩ := hq n nK
        obtain ⟨m, hm⟩ : ∃ m, m + 1 = q n := ⟨q n - 1, by omega⟩
        obtain ⟨y, F, h'⟩ := fanScales_step H h1 hlo l0 (f₀ := false) (i := i) (m := m) (e := c b k) (by omega) (by omega) nK (by rw [fanTies_left H nK.le hk]; omega) (H.node b hk) (μp n nK) (fun a => fanTwoGates_min_le c lo a n) (by rw [hm]; exact a2) (a3 m hm)
        rw [hm] at h'
        exact ⟨y, F, fun _ => h'⟩
      · exact ⟨0, ∅, fun h => absurd h hn⟩
    choose y F hF using steps
    obtain ⟨W, w1, w2, w3⟩ := fanScales_many H h1 h2 hlo (H.node false (hik.trans hk)) (H.node b hk) (S.filter fun n => i < q n) (q := q) (y := y) (F := F) (γ := fun n => fanTwoGatesMin c lo n / 10 ^ 174) (fun n hn => by
      obtain ⟨a1, a2, a3, a4⟩ := hF n hn
      exact ⟨a1, a2, a3, a4, div_nonneg (μ0 n) (by positivity)⟩) fun n hn n' hn' => s2 n (Finset.mem_filter.1 hn).1 n' (Finset.mem_filter.1 hn').1
    refine ⟨W, w1, w2, fun w hw Z hZ => ?_⟩
    have := w3 w hw Z hZ
    rw [← Finset.sum_div] at this
    have pos1 : 0 ≤ ∑ n ∈ S.filter (fun n => i < q n), fanTwoGatesMin c lo n := Finset.sum_nonneg fun n _ => μ0 n
    linarith
  · -- one gap whose part holds the start
    have pos1 : 0 ≤ ∑ n ∈ S.filter (fun n => i < q n), fanTwoGatesMin c lo n := Finset.sum_nonneg fun n _ => μ0 n
    obtain ⟨n, hn⟩ : (S.filter fun n => ¬ i < q n).Nonempty := Finset.nonempty_iff_ne_empty.2 fun h0 => by
      rw [h0, Finset.sum_empty] at h; linarith
    obtain ⟨n1, n2⟩ := Finset.mem_filter.1 hn
    obtain ⟨n3, n4⟩ := mS n n1
    have one : S.filter (fun n => ¬ i < q n) = {n} := Finset.eq_singleton_iff_unique_mem.2 ⟨hn, fun n' hn' => by
      obtain ⟨m1, m2⟩ := Finset.mem_filter.1 hn'
      have := mS n' m1
      rcases Nat.lt_trichotomy n n' with h | h | h
      · have := s2 n n1 n' m1 h; omega
      · exact h.symm
      · have := s2 n' m1 n n1 h; omega⟩
    rw [one, Finset.sum_singleton] at h split
    obtain ⟨-, a2, -⟩ := hq n (n4.trans_le hk)
    have a3 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m => rungsSide c lo false m) (Finset.Ico_subset_Ico_left (not_lt.1 n2) : Finset.Ico i n ⊆ Finset.Ico (q n) n) fun m _ _ => l0 _
    obtain ⟨W, w1, w2, w3⟩ := fanRungs_one H h1 h2 hlo (b := b) n3 n4 hk (μp n (n4.trans_le hk)) (fun a => fanTwoGates_min_le c lo a n) (by linarith)
    exact ⟨W, w1, w2, fun w hw Z hZ => by linarith [w3 w hw Z hZ, μ0 n]⟩

/-- **The gain in any ladder**: a fixed part of all smaller side links between the two ends together.  **Nothing is asked of the rungs, of the side links, of their sizes, of the side that is short, or of the sides of the two ends.** -/
theorem fanScales_gain [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {a b : Bool} {i k : ℕ} (hik : i ≤ k) (hk : k ≤ K) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B (c a i) (c b k) (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c a i) (c b k) Z → walkWeight w (W w) + (∑ n ∈ Finset.Ico i k, fanTwoGatesMin c lo n) / 10 ^ 175 ≤ θ * walkWeight w Z := by
  obtain ⟨lo', l0, l1⟩ := fanGroups_plus hlo
  have hlo' : ∀ a b, BranchLink G B a b → 0 < lo' s(a, b) := fun a b h => by rw [l1 a b h]; exact hlo a b h
  have ok : ∀ w, ChordsOk G B lo θ w → ChordsOk G B lo' θ w := fun w hw a b h => by rw [l1 a b h]; exact hw a b h
  have e1 : ∑ n ∈ Finset.Ico i k, fanTwoGatesMin c lo' n = ∑ n ∈ Finset.Ico i k, fanTwoGatesMin c lo n := Finset.sum_congr rfl fun n hn => by
    have nK : n < K := (Finset.mem_Ico.1 hn).2.trans_le hk
    exact congrArg₂ min (l1 _ _ (H.side false nK)) (l1 _ _ (H.side true nK))
  cases a
  · obtain ⟨W, w1, w2, w3⟩ := fanScales_gain_false H h1 h2 hlo' l0 (b := b) hik hk
    exact ⟨W, w1, w2, fun w hw => by rw [← e1]; exact w3 w (ok w hw)⟩
  · have e2 : ∑ n ∈ Finset.Ico i k, fanTwoGatesMin (fanScalesSwap c) lo' n = ∑ n ∈ Finset.Ico i k, fanTwoGatesMin c lo n := by
      rw [← e1]; exact Finset.sum_congr rfl fun n _ => min_comm _ _
    obtain ⟨W, w1, w2, w3⟩ := fanScales_gain_false (fanScales_swap H) h1 h2 hlo' l0 (b := !b) hik hk
    rw [e2] at w3
    have e3 : fanScalesSwap c (!b) k = c b k := by simp [fanScalesSwap]
    rw [e3] at w2 w3
    exact ⟨W, w1, w2, fun w hw => w3 w (ok w hw)⟩

/-- **The same for two ends in any order.** -/
theorem fanScales_gain_any [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {a b : Bool} {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B (c a i) (c b k) (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c a i) (c b k) Z → walkWeight w (W w) + (∑ n ∈ Finset.Ico (min i k) (max i k), fanTwoGatesMin c lo n) / 10 ^ 175 ≤ θ * walkWeight w Z := by
  rcases le_total i k with h | h
  · rw [min_eq_left h, max_eq_right h]; exact fanScales_gain H h1 h2 hlo h hk
  · rw [min_eq_right h, max_eq_left h]
    have e1 : ∑ n ∈ Finset.Ico (K - i) (K - k), fanTwoGatesMin (fun a j => c a (K - j)) lo n = ∑ n ∈ Finset.Ico k i, fanTwoGatesMin c lo n := by
      have := Finset.sum_Ico_reflect (fun n => fanTwoGatesMin c lo n) (K - i) (m := K - k) (n := K - 1) (by omega)
      rcases Nat.eq_zero_or_pos K with rfl | K0
      · rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega), Finset.sum_empty, Finset.sum_empty]
      rw [show K - 1 + 1 - (K - k) = k by omega, show K - 1 + 1 - (K - i) = i by omega] at this
      rw [← this]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Ico] at hm
      have t := fun a => (fanTwoGates_turned c lo a (show K - 1 - m < K by omega)).1
      rw [show K - 1 - (K - 1 - m) = m by omega] at t
      exact congrArg₂ min (t false) (t true)
    have := fanScales_gain H.turn h1 h2 hlo (a := a) (b := b) (show K - i ≤ K - k by omega) (Nat.sub_le _ _)
    simp only [show K - (K - i) = i by omega, show K - (K - k) = k by omega, e1] at this
    exact this

end Gain

/-! ## The ratio -/

section Ratio

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ}

/-- **The ratio, if the smaller links between the ends are not light against the side `false`.**  The ends lie on any sides, in any order. -/
theorem fanScales_ratio_between {I : Instance} {c : Bool → ℕ → Fin I.known.n} (H : RungsLadder I.known.G Finset.univ K c) {a b : Bool} {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K) {D : ℝ} (hD : 1 ≤ D)
    (hA : ∑ j ∈ Finset.range K, rungsSide c I.known.lo false j ≤ D * ∑ n ∈ Finset.Ico (min i k) (max i k), fanTwoGatesMin c I.known.lo n) (hs : I.known.s = c a i) (ht : I.known.t = c b k) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / (10 ^ 206 * D))) I ≤ min I.known.vartheta 2 - 1 / (10 ^ 206 * D) := by
  have D0 : 0 < D := by linarith
  have hlo : ∀ a b, BranchLink I.known.G Finset.univ a b → 0 < I.known.lo s(a, b) := fun a b hab => I.known.lo_pos _ hab.1
  refine fanManyGates_rule h2 ?_ ?_
  · rw [div_lt_one (by positivity)]; linarith
  · obtain ⟨W, w1, w2, w3⟩ := fanScales_gain_any H h1 h2 hlo (a := a) (b := b) hi hk
    rw [← hs, ← ht] at w2 w3
    refine fanThroughGates_finish H h1 h2 hlo (Finset.mem_univ _) (Finset.mem_univ _) (D := 10 ^ 175 * D) (by linarith) ?_ w1 w2 w3 ?_
    · rwa [show 10 ^ 175 * D * ((∑ n ∈ Finset.Ico (min i k) (max i k), fanTwoGatesMin c I.known.lo n) / 10 ^ 175) = D * ∑ n ∈ Finset.Ico (min i k) (max i k), fanTwoGatesMin c I.known.lo n by field_simp]
    · rw [show (10 : ℝ) ^ 31 * (10 ^ 175 * D) = 10 ^ 206 * D by ring, one_div, inv_mul_cancel₀ (by positivity)]

/-- **Ladders with a set `T` of heavy gaps of any sizes.**  In a gap of `T` the link on the side `false` is at most `C` times the other link **of the same gap**; the links of the side `false` outside `T` are light together.  Nothing compares two gaps of `T`, and nothing is asked of the rungs. -/
structure FanScalesGaps (K : ℕ) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (T : Finset ℕ) (C : ℝ) : Prop where
  lt : ∀ n ∈ T, n < K
  side : ∀ n ∈ T, rungsSide c lo false n ≤ C * rungsSide c lo true n
  rest : 400 * C * ∑ m ∈ Finset.range K \ T, rungsSide c lo false m ≤ ∑ n ∈ T, rungsSide c lo false n

/-- **The class of `EstimatesFanRungs` for any `C` is part of this class for `C = 1`.** -/
theorem fanScales_of_rungs {T : Finset ℕ} {q : ℕ → ℕ} {C : ℝ} (F : FanRungsGaps K c lo T q C) : FanScalesGaps K c lo T 1 :=
  ⟨F.lt, fun n hn => by rw [one_mul]; exact F.short n hn, by rw [mul_one]; exact F.rest⟩

/-- **A plan for heavy gaps of any sizes**, for two ends on the side `false` in any order. -/
theorem FanScalesGaps.plan [Fintype V] [DecidableEq V] {T : Finset ℕ} {C : ℝ} (F : FanScalesGaps K c lo T C) (H : RungsLadder G B K c) (hC : 1 ≤ C) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K)
    {η : ℝ} (hη : η * (10 ^ 210 * C ^ 2) ≤ 1) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c false i) (c false k) (θ - η) W := by
  classical
  have C0 : 0 < C := by linarith
  have C2 : C ≤ C ^ 2 := by nlinarith
  have pos : ∀ a j, j < K → 0 < rungsSide c lo a j := fun a j hj => hlo _ _ (H.side a hj)
  have mpos : ∀ j < K, 0 ≤ fanTwoGatesMin c lo j := fun j hj => le_min (pos _ _ hj).le (pos _ _ hj).le
  have hT : T ⊆ Finset.range K := fun n hn => Finset.mem_range.2 (F.lt n hn)
  have hmin : ∀ n ∈ T, rungsSide c lo false n ≤ C * fanTwoGatesMin c lo n := fun n hn => by
    unfold fanTwoGatesMin
    rw [mul_min_of_nonneg _ _ C0.le]
    exact le_min (le_mul_of_one_le_left (pos _ _ (F.lt n hn)).le hC) (F.side n hn)
  set M := ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j with hM
  set A := ∑ n ∈ T, rungsSide c lo false n with hA
  set O := ∑ m ∈ Finset.range K \ T, rungsSide c lo false m with hO
  have A0 : 0 ≤ A := Finset.sum_nonneg fun n hn => (pos _ _ (F.lt n hn)).le
  have O0 : 0 ≤ O := Finset.sum_nonneg fun n hn => (pos _ _ (Finset.mem_range.1 (Finset.mem_sdiff.1 hn).1)).le
  have rest : 400 * (C * O) ≤ A := by rw [← mul_assoc]; exact F.rest
  have CO : O ≤ C * O := le_mul_of_one_le_left O0 hC
  have AM : A ≤ C * M := by
    rw [hM, Finset.mul_sum]
    exact (Finset.sum_le_sum hmin).trans (Finset.sum_le_sum_of_subset_of_nonneg hT fun j hj _ => mul_nonneg C0.le (mpos j (Finset.mem_range.1 hj)))
  have total : ∑ j ∈ Finset.range K, rungsSide c lo false j ≤ 2 * A := by
    rw [← Finset.sum_sdiff hT]; linarith
  have small : ∀ x, 0 ≤ x → x ≤ 10 ^ 210 * C ^ 2 → η * x ≤ 1 := fun x => fanGroups_small hη
  set J := Finset.Ico (min i k) (max i k) with hJ
  have JK : ∀ n ∈ J, n < K := fun n hn => by have := Finset.mem_Ico.1 hn; omega
  by_cases hL : 200 * ∑ j ∈ J, rungsSide c lo false j ≤ M
  · obtain ⟨l, l1, l2⟩ : ∃ l, LooksWay G B (c false i) (c false k) l ∧ walkWeight lo l = ∑ j ∈ J, rungsSide c lo false j := by
      rcases le_total i k with h | h
      · obtain ⟨l, a1, -, a3, -⟩ := fanLadders_leg H false h hk
        exact ⟨l, a1, by rw [a3, hJ, min_eq_left h, max_eq_right h]⟩
      · obtain ⟨l, -, a2, a3, -⟩ := fanLadders_leg H false h hi
        exact ⟨_, a2, by rw [looks_reverse, a3, hJ, min_eq_right h, max_eq_left h]⟩
    obtain ⟨Q, q1, q2⟩ := fanTwoGates_gain H h1 h2 hlo l1 (by rw [l2]; exact hL)
    exact fanThroughGates_finish H h1 h2 hlo (H.node false hi) (H.node false hk) (D := 48 * C) (by linarith) (by linarith) (modes_online_const Q) (fun _ => q1) q2 (small _ (by positivity) (by linarith))
  · push Not at hL
    have a1 := Finset.sum_filter_add_sum_filter_not J (· ∈ T) fun n => rungsSide c lo false n
    have a2 : ∑ n ∈ J.filter (fun n => n ∉ T), rungsSide c lo false n ≤ O := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun j hj _ => (pos _ _ (Finset.mem_range.1 (Finset.mem_sdiff.1 hj).1)).le
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hn
      exact Finset.mem_sdiff.2 ⟨Finset.mem_range.2 (JK n b1), b2⟩
    have a3 : ∑ n ∈ J.filter (· ∈ T), rungsSide c lo false n ≤ C * ∑ n ∈ J, fanTwoGatesMin c lo n := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun n hn => hmin n (Finset.mem_filter.1 hn).2).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j hj _ => mul_nonneg C0.le (mpos j (JK j hj)))
    set N := ∑ n ∈ J, fanTwoGatesMin c lo n with hN
    have a4 : A ≤ 400 * (C ^ 2 * N) := by
      have b1 := mul_le_mul_of_nonneg_left (show M ≤ 200 * (C * N + O) by linarith) C0.le
      have b2 : C * (200 * (C * N + O)) = 200 * (C ^ 2 * N) + 200 * (C * O) := by ring
      linarith
    obtain ⟨W, w1, w2, w3⟩ := fanScales_gain_any H h1 h2 hlo (a := false) (b := false) hi hk
    refine fanThroughGates_finish H h1 h2 hlo (H.node false hi) (H.node false hk) (D := 800 * 10 ^ 175 * C ^ 2) (by linarith) ?_ w1 w2 w3 (small _ (by positivity) (by linarith))
    rw [show 800 * 10 ^ 175 * C ^ 2 * (N / 10 ^ 175) = 800 * (C ^ 2 * N) by field_simp]
    linarith

/-- **The ratio for heavy gaps of any sizes**: at most `min(ϑ, 2) - 1 / (10²¹⁰ C²)`.  `C` compares the two links of one gap; no constant compares two gaps. -/
theorem fanScales_ratio {I : Instance} {c : Bool → ℕ → Fin I.known.n} {T : Finset ℕ} {C : ℝ} (H : RungsLadder I.known.G Finset.univ K c) (F : FanScalesGaps K c I.known.lo T C) (hC : 1 ≤ C) {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K)
    (hs : I.known.s = c false i) (ht : I.known.t = c false k) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / (10 ^ 210 * C ^ 2))) I ≤ min I.known.vartheta 2 - 1 / (10 ^ 210 * C ^ 2) := by
  have C2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  refine fanManyGates_rule h2 ?_ ?_
  · rw [div_lt_one (by positivity)]; linarith
  · rw [hs, ht]
    exact F.plan H hC h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) hi hk (by rw [one_div, inv_mul_cancel₀ (by positivity)])

/-- **Item (1) with an absolute constant**: the class of `EstimatesFanRungs` with any `C`, however fast the heavy gaps grow or fall.  (The conditions `long`, `light` and `apart` of that class are not used.) -/
theorem fanScales_ratio_rungs {I : Instance} {c : Bool → ℕ → Fin I.known.n} {T : Finset ℕ} {q : ℕ → ℕ} {C : ℝ} (H : RungsLadder I.known.G Finset.univ K c) (F : FanRungsGaps K c I.known.lo T q C) {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K)
    (hs : I.known.s = c false i) (ht : I.known.t = c false k) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 10 ^ 210)) I ≤ min I.known.vartheta 2 - 1 / 10 ^ 210 := by
  simpa using fanScales_ratio H (fanScales_of_rungs F) le_rfl hi hk hs ht h1 h2

/-- **Every ladder with a short side**: the link on the side `false` is the shorter one in every gap, both ends lie on this side.  Any rungs, any sizes, any number of gaps. -/
theorem fanScales_ratio_short {I : Instance} {c : Bool → ℕ → Fin I.known.n} (H : RungsLadder I.known.G Finset.univ K c) (hside : ∀ j < K, rungsSide c I.known.lo false j ≤ rungsSide c I.known.lo true j) {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K)
    (hs : I.known.s = c false i) (ht : I.known.t = c false k) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 10 ^ 210)) I ≤ min I.known.vartheta 2 - 1 / 10 ^ 210 := by
  have F : FanScalesGaps K c I.known.lo (Finset.range K) 1 := ⟨fun n hn => Finset.mem_range.1 hn, fun n hn => by rw [one_mul]; exact hside n (Finset.mem_range.1 hn), by
    rw [Finset.sdiff_self, Finset.sum_empty, mul_zero]
    exact Finset.sum_nonneg fun n hn => (I.known.lo_pos _ (H.side false (Finset.mem_range.1 hn)).1).le⟩
  simpa using fanScales_ratio H F le_rfl hi hk hs ht h1 h2

/-- **The instances**: for **all** positive rungs `r j`, short links `ε j` and long links `l j ≥ ε j`, and any two different nodes of the short side, one algorithm has ratio at most `min(ϑ, 2) - 10⁻²¹⁰`. -/
theorem fanScales_example {n : ℕ} {r l ε : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hε : ∀ j, 0 < ε j) (hl : ∀ j, ε j ≤ l j) {θ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) (hik : i ≠ k) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ j ≤ n, rungsRung c I.lo j = r j) ∧ (∀ j < n, rungsSide c I.lo true j = l j) ∧ (∀ j < n, rungsSide c I.lo false j = ε j) ∧ I.s = c false i ∧ I.t = c false k ∧
      ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 10 ^ 210)) J ≤ min θ 2 - 1 / 10 ^ 210 := by
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanLightBlocks_instance (n := n) hr hε hl (by linarith : 1 ≤ θ) (a := false) (b := false) hi hk fun h => hik (Prod.ext_iff.1 h).2
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have := fanScales_ratio_short (I := ⟨_, w, h'⟩) H (fun j hj => by
    change rungsSide c I'.lo false j ≤ rungsSide c I'.lo true j
    rw [e2 j hj, e3 j hj]; exact hl j) hi hk g1 g2 (h1.trans hv.ge) (hv.le.trans h2)
  rwa [hv] at this

end Ratio

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanScales
