module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanApart
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanEnds
@[expose] public section

/-!
# Online exploration, variant `estimates`: every ladder with no change of the short side between `s` and `t`, any number of changes elsewhere

Hub task #7721 (continues `EstimatesFanApart`, #7711), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  The task asks for two things.  **Item (1)**, no change between `s` and `t` and any number of changes elsewhere, with one absolute constant, **is reached in full**.
**Item (2)**, changes between `s` and `t`, is reached only with a constant that falls with the number `m` of these changes (it does not depend on the changes elsewhere).  One absolute constant for all `m`, or a family on which the gain tends to `0`, is **not reached**.

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  A *change* is a column where the shorter side link moves to the other side.  `5/3 ≤ ϑ ≤ 2`.

1. **Item (1)** (`fanMany_ratio_run`): in the gaps between the columns of `s` and `t` the links on one side are the shorter ones.  The ratio is at most `min(ϑ, 2) - 10⁻³⁷⁰⁰`.  `s` and `t` lie on any sides, also in one column.  Nothing is asked of the rungs, the long links, or the gaps before and behind.  `fanMany_example` gives the instances.
   Up to the constant this contains `fanEnds_ratio`, where `s` and `t` both lie on the short side.
2. **`m` changes between `s` and `t`** (`fanMany_ratio`), heavy or light: the ratio is at most `min(ϑ, 2) - 10^-(1218 m + 3700)`, for any number of changes elsewhere.
3. **Both nodes of a column** (`fanMany_both`), in **any** ladder and for any other end: if the smaller side links are at most `D` and one node of a column is at most `D` away from the start, then there is a gain of `D / 4`, or the other node of this column is at most `fanManyN · D ≤ 10¹²¹⁸ D` away from the start.
4. **A seen cut** (`fanMany_cut`), in any graph: `fanChange_cut` with a weaker condition.  It is enough that any two walks that use none of the seen heavy links share a heavy link.

## Proof

*Both nodes of a column.*  A block of columns around this column grows by **both** side links of the next gap (`fanMany_grow`).  If a rung in the block is light, the robot goes over it to the other node.  Otherwise all rungs of the block are heavy, and there is a gain:

* **The block grows for thirteen stages.**  A nearly best walk leaves out at most three links of each side (`fanMany_four`): a visit to the nodes between two left-out links goes in and out over heavy rungs, and it is cheaper to go along the other side and to visit these nodes once (`fanMany_visit`, `fanMany_omit`).  So the best walk and an offline walk share all links of one of thirteen sets (`fanMany_chain`).
* **It stops**, with a heavy side link at each end or an end of the ladder.  If at one end this link lies on the side of the robot, all heavy links that leave the block are seen but one (`fanMany_open`).
* **The isolated case** (`fanMany_isolated`): both heavy links `E₁`, `E₂` lie on the other side.  This is the case that #7711 left open.  A second block grows to the left from the column before `E₁`, at a much smaller scale.  A light rung there leads to `E₁`, and one unseen link is left (`fanMany_light`).
  If its rungs are all heavy, the robot sees them.  If the second block stops at column `0` or at a heavy link of the robot's side, each walk that avoids the seen heavy links uses `E₁`.  If it stops at a heavy link `E₀` of the other side, such a walk leaves out at most one of `E₀`, `E₁`, `E₂`, since otherwise some nodes are cut off.  So two such walks share one of the three (`fanMany_stop`).

*The other end.*  From the start the robot is near to both nodes of its column, then along the shorter links to each column up to the next change, and so on (`fanMany_walk`); each change costs the factor `fanManyN`.  So there is a gain, or `s` and `t` are near to each other, and `fanEnds_near` (#7706) applies.  If the shorter links are not light together, `fanSides_gain` (#7679) is enough.

No program was run for this file.

## Status

"Ladder data" means: `RungsLadder`, lower ends `> 0` on the links.  "Near" means: a way from the start of price at most the number given.

| source | Lean | status |
|---|---|---|
| (none) one stage, `n` stages, any ratio | `fanMany_stage`, `fanMany_grow` | PROVED (hypotheses: `C > 0`; for the first `R ≥ 0`, `s ≥ 0` and a first segment of sum at most `s + C`; for the second `R ≥ 1`, numbers `≥ 0` below `N`, and a first segment of sum at most `C`) |
| (none) visits to a segment, replaced | `fanMany_visit` | PROVED (hypotheses: ladder data, `n ≤ K`, rungs of the segment at least `ν ≥ τ`, the other side there at most `τ`, the walk uses neither link `m` nor `n` and does not end in the segment) |
| (none) two links left out | `fanMany_omit` | PROVED (hypotheses: ladder data, `m < n < K`, a tour without the links `m`, `n` of the side, no end of it between them, rungs there at least `ν ≥ τ`, the other side from `m` to `n` at most `τ`) |
| (none) four links left out | `fanMany_four` | PROVED (hypotheses: ladder data, both ends in the ladder, a tour, each side of the block at most `τ ≤ ν`, rungs there at least `ν`, four links of one side left out) |
| (none) the gain at a chain | `fanMany_chain` | PROVED (hypotheses: ladder data, a tour exists, `5/3 ≤ θ`, `γ > 0`, both sides of the block together at most `τ`, rungs there at least `4 τ`, thirteen disjoint sets of gaps with side links of at least `γ` each) |
| (none) a seen cut, any graph | `fanMany_cut` | PROVED (hypotheses: `5/3 ≤ θ ≤ 2`, lower ends `> 0`, a tour exists, `μ > 0`, the links `C` are at least `μ` and seen on a round trip of price at most `μ / 200`, any two tours without links of `C` share a link of at least `μ`) |
| (none) a set of nodes and its links | `fanMany_sep` | PROVED (hypotheses: `RungsLadder`, a tour, a node in the set and one not in it) |
| (none) there and back, the round trip along a block | `fanMany_back`, `fanMany_look` | PROVED (hypotheses: a way; and `RungsLadder`, `i ≤ z ≤ k ≤ K`) |
| (none) two of three | `fanMany_three` | PROVED (hypotheses: each of two walks uses one of any two of three links, and they do not share the first or the second) |
| (none) the isolated segment, light rung before it | `fanMany_light` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, a tour exists, `S > 0`, `0 < i ≤ z ≤ k < K`, `i₀ ≤ i - 1`, the start near to `(b, z)` by `S`, side `b` from `i₀` to `k` at most `σ + 2 S`, side `!b` from `i₀` to `i - 1` at most `σ ≤ fanManyL S`, a rung in the columns `i₀, …, i - 1` below `10⁴ fanManyL S`, the rungs of the block and the links of `!b` at its two ends at least `10⁸ fanManyL S`) |
| (none) the isolated segment, the second block stops | `fanMany_stop` | PROVED (hypotheses: as before up to the bound on the side `b`, `σ ≥ 0`, the rungs from `i₀` to `k` and the links of `!b` at the two ends of the block at least `5000 (σ + S)`, `i₀ = 0` or one side link before column `i₀` at least that long) |
| (none) the isolated segment | `fanMany_isolated` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, a tour exists, `S > 0`, `0 < i ≤ z ≤ k < K`, the start near to `(b, z)` by `S`, side `b` in the block and its link before column `i` at most `S`, the rungs of the block and the links of `!b` at its two ends at least `10⁸ fanManyL S`) |
| (none) a block that is not isolated | `fanMany_open` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, a tour exists, `μ > 0`, `i ≤ z ≤ k ≤ K`, a way to `(b, z)` that is together with the side `b` of the block at most `μ / 400`, rungs of the block at least `μ`, at each end a side link of at least `μ` or an end of the ladder, not at both ends only on the side `!b`) |
| (none) **both nodes of a column** | `fanMany_both` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, a tour exists, `D > 0`, the smaller side link of each gap at most `D`, the start near to a node of the column by `D`) |
| (none) the factors | `fanManyL_one`, `fanManyN_one`, `fanManyN_le` | PROVED (no hypothesis) |
| (none) from column to column | `fanMany_walk` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, a tour exists, `D > 0`, the smaller side links together at most `D`, the start near to a node of column `x` by `D`, `f` names the shorter link in the gaps on the way) |
| (none) both ends | `fanMany_right`, `fanMany_ends` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, a tour exists, `D > 0`, the smaller side links together at most `D`, `f` names the shorter links between the two columns and changes at most `m` times there; for the first `x ≤ y`) |
| (none) the plan | `fanMany_plan` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, both ends in the ladder, `f` as before) |
| (none) the ratio, at most `m` changes between `s` and `t` (item (2) for each fixed `m`, the constant falls with `m`) | `fanMany_ratio` | PROVED (hypotheses: `RungsLadder` on all nodes, `5/3 ≤ ϑ ≤ 2`, `f` as before) |
| (none) **the ratio, no change between `s` and `t` (item (1))** | `fanMany_ratio_run` | PROVED (hypotheses: `RungsLadder` on all nodes, `5/3 ≤ ϑ ≤ 2`, link on the side `a` at most the other one in each gap between the columns of `s` and `t`) |
| (none) the instances of item (1) | `fanMany_example` | PROVED (hypotheses: all rungs and side links `> 0`, `5/3 ≤ θ ≤ 2`, two different nodes, one side shorter in each gap between their columns) |
| (none) item (2) with one absolute constant for any number of changes between `s` and `t` | none | NOT STATED: open, see below |
| (none) a family of ladders on which the gain tends to `0`, or that forces `min(ϑ, 2)` | none | NOT STATED: for a bounded number of changes between `s` and `t` there is none, for `5/3 ≤ ϑ ≤ 2` |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

What is left for ladders and `5/3 ≤ ϑ ≤ 2` is **one absolute constant when the number of changes between `s` and `t` is not bounded**, for ends that are not near to each other (`fanEnds_ratio_near`) and where no earlier file applies (`fanApart_ratio`: at most two heavy changes in the ladder and light ones; `EstimatesFanHubs`: the rungs at the changes light against every tour, or at most `10` times the short links; `EstimatesFanForce`: two classes with special ends).
In `fanMany_ratio` light changes between `s` and `t` count like heavy ones: the case of a bounded number of heavy changes there and any number of light ones is not stated for three or more heavy changes.
The gain here comes from one decision near `s`; with many changes this is a small part of a tour, and a gain at many changes is needed.

Also not covered: `ϑ > 2` and `ϑ < 5/3`; graphs that are not ladders (only `fanMany_cut` holds in any graph); randomised algorithms; lower bounds.  The constants are not optimised.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanMany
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

/-! ## A segment that grows by any ratio -/

section Grow

variable {u : ℕ → ℝ} {N : ℕ} {C R : ℝ}

/-- One stage of growth with the ratio `R` (`fanChange_stage` has the ratio `400`): the segment takes in a link next to it while this is at most `R` times what was passed (and `C`); it stops, or it is longer by `C`. -/
theorem fanMany_stage (hC : 0 < C) (hR : 0 ≤ R) {s : ℝ} (hs : 0 ≤ s) : ∀ (d i k : ℕ), i + (N - k) = d → i ≤ k → k ≤ N → ∑ j ∈ Finset.Ico i k, u j ≤ s + C →
    ∃ i' k', i' ≤ i ∧ k ≤ k' ∧ k' ≤ N ∧ ∑ j ∈ Finset.Ico i' k', u j ≤ (s + 2 * C) + R * (s + 2 * C) ∧
      (((i' = 0 ∨ R * (∑ j ∈ Finset.Ico i' k', u j + C) < u (i' - 1)) ∧ (k' = N ∨ R * (∑ j ∈ Finset.Ico i' k', u j + C) < u k')) ∨ s + C ≤ ∑ j ∈ Finset.Ico i' k', u j) := by
  have R0 : 0 ≤ R * (s + 2 * C) := by positivity
  have R1 : ∀ x, x ≤ s + C → R * (x + C) ≤ R * (s + 2 * C) := fun x hx => mul_le_mul_of_nonneg_left (by linarith) hR
  intro d
  induction d with
  | zero =>
    intro i k hd hik hk h
    exact ⟨i, k, le_rfl, le_rfl, hk, by linarith, Or.inl ⟨Or.inl (by omega), Or.inl (by omega)⟩⟩
  | succ d ih =>
    intro i k hd hik hk h
    have h' := R1 _ h
    by_cases c0 : s + C ≤ ∑ j ∈ Finset.Ico i k, u j
    · exact ⟨i, k, le_rfl, le_rfl, hk, by linarith, Or.inr c0⟩
    by_cases c1 : i = 0 ∨ R * (∑ j ∈ Finset.Ico i k, u j + C) < u (i - 1)
    · by_cases c2 : k = N ∨ R * (∑ j ∈ Finset.Ico i k, u j + C) < u k
      · exact ⟨i, k, le_rfl, le_rfl, hk, by linarith, Or.inl ⟨c1, c2⟩⟩
      · push Not at c2
        have e1 := Finset.sum_Ico_succ_top hik u
        by_cases c3 : s + C ≤ ∑ j ∈ Finset.Ico i (k + 1), u j
        · exact ⟨i, k + 1, le_rfl, by omega, by omega, by linarith, Or.inr c3⟩
        · obtain ⟨i', k', r1, r2, r3, r4⟩ := ih i (k + 1) (by omega) (by omega) (by omega) (by linarith)
          exact ⟨i', k', r1, by omega, r3, r4⟩
    · push Not at c1
      have e1 := Finset.sum_eq_sum_Ico_succ_bot (show i - 1 < k by omega) u
      rw [show i - 1 + 1 = i by omega] at e1
      by_cases c3 : s + C ≤ ∑ j ∈ Finset.Ico (i - 1) k, u j
      · exact ⟨i - 1, k, by omega, le_rfl, hk, by linarith, Or.inr c3⟩
      · obtain ⟨i', k', r1, r2, r3, r4⟩ := ih (i - 1) k (by omega) (by omega) hk (by linarith)
        exact ⟨i', k', by omega, r2, r3, r4⟩

/-- **The segment stops, or it is a chain**, for any ratio `R ≥ 1` (`fanChange_grow` has the ratio `400`): after `n` stages it has stopped, or it holds `n` disjoint sets of links that are at least `C` long each.  It has grown by the factor `(6 R)ⁿ` at most. -/
theorem fanMany_grow (hC : 0 < C) (hR : 1 ≤ R) (hu : ∀ j < N, 0 ≤ u j) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ N) (h0 : ∑ j ∈ Finset.Ico i k, u j ≤ C) : ∀ n : ℕ, ∃ i' k', i' ≤ i ∧ k ≤ k' ∧ k' ≤ N ∧ ∑ j ∈ Finset.Ico i' k', u j ≤ (6 * R) ^ n * C ∧
    (((i' = 0 ∨ R * (∑ j ∈ Finset.Ico i' k', u j + C) < u (i' - 1)) ∧ (k' = N ∨ R * (∑ j ∈ Finset.Ico i' k', u j + C) < u k')) ∨
      ∃ F : ℕ → Finset ℕ, (∀ l < n, F l ⊆ Finset.Ico i' k' ∧ C ≤ ∑ j ∈ F l, u j) ∧ ∀ l < n, ∀ l' < l, Disjoint (F l') (F l))
  | 0 => ⟨i, k, le_rfl, le_rfl, hk, by simpa using h0, Or.inr ⟨fun _ => ∅, fun l hl => absurd hl (Nat.not_lt_zero l), fun l hl => absurd hl (Nat.not_lt_zero l)⟩⟩
  | n + 1 => by
    obtain ⟨i', k', r1, r2, r3, r4, r5⟩ := fanMany_grow hC hR hu hik hk h0 n
    have p1 : (1 : ℝ) ≤ (6 * R) ^ n := one_le_pow₀ (by linarith)
    have p3 : C ≤ (6 * R) ^ n * C := le_mul_of_one_le_left hC.le p1
    have p4 : (6 * R) ^ (n + 1) * C = 6 * (R * ((6 * R) ^ n * C)) := by rw [pow_succ]; ring
    rw [p4]
    set X := (6 * R) ^ n * C with hX
    have p5 : X ≤ R * X := le_mul_of_one_le_left (by linarith) hR
    rcases r5 with r5 | ⟨F, f1, f2⟩
    · exact ⟨i', k', r1, r2, r3, by linarith, Or.inl r5⟩
    have s0 : 0 ≤ ∑ j ∈ Finset.Ico i' k', u j := Finset.sum_nonneg fun j hj => hu j (by have := Finset.mem_Ico.1 hj; omega)
    obtain ⟨i₁, k₁, q1, q2, q3, q4, q5⟩ := fanMany_stage hC (by linarith : 0 ≤ R) s0 _ i' k' rfl (by omega) r3 (by linarith)
    have p6 : R * (∑ j ∈ Finset.Ico i' k', u j + 2 * C) ≤ R * (3 * X) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    refine ⟨i₁, k₁, by omega, by omega, q3, by linarith, ?_⟩
    rcases q5 with q5 | q5
    · exact Or.inl q5
    have sub : Finset.Ico i' k' ⊆ Finset.Ico i₁ k₁ := Finset.Ico_subset_Ico q1 q2
    refine Or.inr ⟨fun l => if l < n then F l else Finset.Ico i₁ k₁ \ Finset.Ico i' k', fun l hl => ?_, fun l hl l' hl' => ?_⟩
    · by_cases h : l < n
      · simp only [h, ite_true]
        exact ⟨(f1 l h).1.trans sub, (f1 l h).2⟩
      · simp only [h, ite_false]
        refine ⟨Finset.sdiff_subset, ?_⟩
        have := Finset.sum_sdiff (f := u) sub
        linarith
    · have h' : l' < n := by omega
      by_cases h : l < n
      · simp only [h, h', ite_true]; exact f2 l h l' hl'
      · simp only [h, h', ite_true, ite_false]
        exact Finset.disjoint_sdiff.mono_left (f1 l' h').1

end Grow

/-! ## Walks that leave out links of one side, both sides light -/

section Omit

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ ν τ : ℝ} {g e : V} {a : Bool} {m n : ℕ}

omit [DecidableEq V] in
/-- **Visits to a segment between two links that are left out.**  The segment holds the nodes of the side `a` in the columns `m + 1, …, n`.  A walk without the side links `m` and `n` goes in and out over rungs of price at least `ν`; each visit is replaced by a way of price at most `τ ≤ ν` along the other side.
First part: the walk starts outside the segment.  Second part: it starts in it, and the new walk starts at any node `y` across. -/
theorem fanMany_visit (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hn : n ≤ K) (hτν : τ ≤ ν) (hr : ∀ x, m < x → x ≤ n → ν ≤ rungsRung c lo x) (hs : ∑ j ∈ Finset.Ico (m + 1) n, rungsSide c lo (!a) j ≤ τ)
    (he : ∀ x, m < x → x ≤ n → e ≠ c a x) : ∀ (l : List V) (u : V), (u :: l).IsChain (fun x y => (BranchLink G B x y ∧ s(x, y) ≠ s(c a m, c a (m + 1))) ∧ s(x, y) ≠ s(c a n, c a (n + 1))) → (u :: l).getLast? = some e → u ∈ B →
    ((∀ x, m < x → x ≤ n → u ≠ c a x) → ∃ l', LooksWay G B u e l' ∧ (∀ v ∈ u :: l, (∀ x, m < x → x ≤ n → v ≠ c a x) → v ∈ l') ∧ walkWeight lo l' ≤ walkWeight lo (u :: l) ∧ ((∃ x, m < x ∧ x ≤ n ∧ c a x ∈ u :: l) → walkWeight lo l' + ν ≤ walkWeight lo (u :: l))) ∧
      ∀ x, m < x → x ≤ n → u = c a x → ∀ y, m < y → y ≤ n → ∃ l', LooksWay G B (c (!a) y) e l' ∧ (∀ v ∈ u :: l, (∀ x, m < x → x ≤ n → v ≠ c a x) → v ∈ l') ∧ walkWeight lo l' + ν ≤ walkWeight lo (u :: l) + τ
  | [], u, _, hl, hu => by
    obtain rfl : u = e := by simpa using hl
    refine ⟨fun h => ⟨[u], ⟨rfl, rfl, List.isChain_singleton _, by simpa using hu⟩, fun v hv _ => hv, le_rfl, fun ⟨x, x1, x2, x3⟩ => ?_⟩, fun x x1 x2 hx => absurd hx (he x x1 x2)⟩
    exact absurd (List.mem_singleton.1 x3).symm (h x x1 x2)
  | v :: l, u, hc, hl, hu => by
    obtain ⟨⟨⟨huv, n1⟩, n2⟩, hc⟩ := List.isChain_cons_cons.1 hc
    have hv : v ∈ B := huv.2.2
    obtain ⟨I1, I2⟩ := fanMany_visit H hlo hn hτν hr hs he l v hc (by simpa using hl) hv
    have e2 : walkWeight lo (u :: v :: l) = lo s(u, v) + walkWeight lo (v :: l) := rfl
    have hp := hlo _ _ huv
    -- a step between the segment and the rest is a rung
    have step : ∀ {x p q}, m < x → x ≤ n → BranchLink G B p q → s(p, q) ≠ s(c a m, c a (m + 1)) → s(p, q) ≠ s(c a n, c a (n + 1)) → p = c a x → (∀ x, m < x → x ≤ n → q ≠ c a x) → q = c (!a) x := fun {x p q} x1 x2 h k1 k2 hp hq => by
      subst hp
      rcases (H.link _ _).1 h with ⟨b, j, hj, h3, rfl⟩ | ⟨b, j, hj, ⟨h3, rfl⟩ | ⟨h3, rfl⟩⟩
      · obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ (by omega) hj h3; rfl
      · obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ (by omega) (by omega) h3
        exfalso
        by_cases hxn : x = n
        · exact k2 (by rw [hxn])
        · exact hq (x + 1) (by omega) (by omega) rfl
      · obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ (by omega) (by omega) h3
        exfalso
        by_cases hxm : j = m
        · exact k1 (by rw [hxm]; exact Sym2.eq_swap)
        · exact hq j (by omega) (by omega) rfl
    have cost : ∀ x, m < x → x ≤ n → ν ≤ lo s(c a x, c (!a) x) := fun x x1 x2 => by rw [rungs_rung lo]; exact hr x x1 x2
    refine ⟨fun hout => ?_, fun x x1 x2 hx y y1 y2 => ?_⟩
    · by_cases hin : ∃ x, m < x ∧ x ≤ n ∧ v = c a x
      · obtain ⟨x, x1, x2, x3⟩ := hin
        have hux := step x1 x2 (looks_symm huv) (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) x3 hout
        obtain ⟨l', a1, a2, a3⟩ := I2 x x1 x2 x3 x x1 x2
        have c1 := cost x x1 x2
        rw [Sym2.eq_swap, ← hux, ← x3] at c1
        rw [← hux] at a1
        refine ⟨l', a1, fun w hw hw' => ?_, by linarith, fun _ => by linarith⟩
        rcases List.mem_cons.1 hw with rfl | hw
        · exact List.mem_of_mem_head? a1.head
        · exact a2 w hw hw'
      · push Not at hin
        obtain ⟨l', a1, a2, a3, a4⟩ := I1 hin
        obtain ⟨M, m1, m2, m3⟩ := longRungs_glue (rungs_pair huv) a1
        have m2 := m2 lo
        rw [rungs_pair_weight] at m2
        refine ⟨M, m1, fun w hw hw' => (m3 _).2 ?_, by linarith, fun ⟨x, x1, x2, x3⟩ => ?_⟩
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact Or.inl (by simp)
          · exact Or.inr (a2 w hw hw')
        · have : c a x ∈ v :: l := (List.mem_cons.1 x3).resolve_left fun h => hout x x1 x2 h.symm
          linarith [a4 ⟨x, x1, x2, this⟩]
    · by_cases hin : ∃ x, m < x ∧ x ≤ n ∧ v = c a x
      · obtain ⟨x', x1', x2', x3'⟩ := hin
        obtain ⟨l', a1, a2, a3⟩ := I2 x' x1' x2' x3' y y1 y2
        refine ⟨l', a1, fun w hw hw' => ?_, by linarith⟩
        rcases List.mem_cons.1 hw with rfl | hw
        · exact absurd hx (hw' x x1 x2)
        · exact a2 w hw hw'
      · push Not at hin
        obtain ⟨l', a1, a2, a3, -⟩ := I1 hin
        have hvx := step x1 x2 huv n1 n2 hx hin
        have c1 := cost x x1 x2
        rw [← hvx, ← hx] at c1
        obtain ⟨t, t1, t2⟩ := fanApart_leg (lo := lo) H (!a) (x := y) (y := x) (by omega) (by omega)
        have pos : ∀ j < K, 0 ≤ rungsSide c lo (!a) j := fun j hj => (hlo _ _ (H.side _ hj)).le
        have t3 : walkWeight lo t ≤ τ := by
          rw [t2]
          rcases le_total x y with h | h
          · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty, zero_add]; exact (fanApart_sub pos (by omega) y2 hn).trans hs
          · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty, add_zero]; exact (fanApart_sub pos (by omega) x2 hn).trans hs
        rw [← hvx] at t1
        obtain ⟨M, m1, m2, m3⟩ := longRungs_glue t1 a1
        refine ⟨M, m1, fun w hw hw' => (m3 _).2 (Or.inr ?_), by rw [m2]; linarith⟩
        rcases List.mem_cons.1 hw with rfl | hw
        · exact absurd hx (hw' x x1 x2)
        · exact a2 w hw hw'

/-- **Two links left out on the same side**, at the gaps `m < n`, when both sides are light between them.  `fanChange_omit` asks instead that the links of this side are the longer ones gap by gap; here the longer link may change sides in the segment. -/
theorem fanMany_omit (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hmn : m < n) (hn : n < K) {Q : List V} (hQ : ModesTour G B g e Q) (h1 : longRungsUse c Q (some a, m) = 0) (h2 : longRungsUse c Q (some a, n) = 0)
    (hg : ∀ x, m < x → x ≤ n → g ≠ c a x) (he : ∀ x, m < x → x ≤ n → e ≠ c a x) (hτν : τ ≤ ν) (hr : ∀ x, m < x → x ≤ n → ν ≤ rungsRung c lo x) (hs : ∑ j ∈ Finset.Ico m n, rungsSide c lo (!a) j ≤ τ) :
    ∃ Q', ModesTour G B g e Q' ∧ walkWeight lo Q' + ν ≤ walkWeight lo Q + 2 * ∑ j ∈ Finset.Ico m n, rungsSide c lo a j := by
  have pos : ∀ j < K, 0 ≤ rungsSide c lo (!a) j := fun j hj => (hlo _ _ (H.side _ hj)).le
  have hch := fanChange_unused _ Q (fanChange_unused _ Q hQ.chain h1) h2
  obtain ⟨l', a1, a2, a3⟩ : ∃ l', LooksWay G B g e l' ∧ (∀ v ∈ Q, (∀ x, m < x → x ≤ n → v ≠ c a x) → v ∈ l') ∧ walkWeight lo l' + ν ≤ walkWeight lo Q := by
    have hh := hQ.head
    have hl := hQ.last
    have hm := (hQ.mem _).2 (H.node a hn.le)
    have hx : ∀ v ∈ Q, v ∈ B := fun v => (hQ.mem v).1
    cases Q with
    | nil => simp at hh
    | cons x l =>
      obtain rfl : x = g := by simpa using hh
      obtain ⟨l', b1, b2, -, b4⟩ := (fanMany_visit H hlo hn.le hτν hr ((fanApart_sub pos (Nat.le_succ m) le_rfl hn.le).trans hs) he l x hch hl (hx x (by simp))).1 hg
      exact ⟨l', b1, b2, b4 ⟨n, hmn, le_rfl, hm⟩⟩
  obtain ⟨m0, m1, m2, m3, m4⟩ := fanLadders_leg H a hmn.le hn.le
  obtain ⟨M, n1, n2, n3⟩ := longRungs_glue m1 m2
  have hm : c a m ∈ l' := a2 _ ((hQ.mem _).2 (H.node a (by omega : m ≤ K))) fun x x1 x2 h => by have := (H.inj _ _ _ _ (by omega) (by omega) h).2; omega
  obtain ⟨T, t1, t2, t3⟩ := fanLadders_add (φ := lo) a1 hm n1
  refine ⟨T, t1.tour fun y hy => (t2 y).2 ?_, by rw [t3, n2, looks_reverse, m3]; linarith⟩
  by_cases h : ∃ x, m < x ∧ x ≤ n ∧ y = c a x
  · obtain ⟨x, x1, x2, rfl⟩ := h
    exact Or.inr ((n3 _).2 (Or.inl (m4 x x1.le x2)))
  · push Not at h
    exact Or.inl (a2 y ((hQ.mem _).2 hy) h)

/-- **A walk that leaves out four links of one side of a block** is not nearly best, if the rungs of the block are long and both its sides are light together (`fanChange_four` without the condition on the longer links). -/
theorem fanMany_four (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hg : g ∈ B) (he : e ∈ B) {i k : ℕ} (hk : k ≤ K) (hτν : τ ≤ ν) (hτ : ∀ b, ∑ j ∈ Finset.Ico i k, rungsSide c lo b j ≤ τ)
    (hr : ∀ x, i ≤ x → x ≤ k → ν ≤ rungsRung c lo x) {Q : List V} (hQ : ModesTour G B g e Q)
    (h4 : 4 ≤ ((Finset.Ico i k).filter fun j => longRungsUse c Q (some a, j) = 0).card) : ∃ Q', ModesTour G B g e Q' ∧ walkWeight lo Q' + ν ≤ walkWeight lo Q + 2 * τ := by
  obtain ⟨t, ht, hc⟩ := Finset.exists_subset_card_eq h4
  have o1 : ∀ x : Fin 4, (i ≤ t.orderEmbOfFin hc x ∧ t.orderEmbOfFin hc x < k) ∧ longRungsUse c Q (some a, t.orderEmbOfFin hc x) = 0 := fun x => by
    have := Finset.mem_filter.1 (ht (t.orderEmbOfFin_mem hc x))
    exact ⟨Finset.mem_Ico.1 this.1, this.2⟩
  have o2 : ∀ x y : Fin 4, x < y → t.orderEmbOfFin hc x < t.orderEmbOfFin hc y := fun x y h => (t.orderEmbOfFin hc).strictMono h
  obtain ⟨b, y, hy, rfl⟩ := (H.mem g).1 hg
  obtain ⟨b', z, hz, rfl⟩ := (H.mem e).1 he
  have pos : ∀ b, ∀ j < K, 0 ≤ rungsSide c lo b j := fun b j hj => (hlo _ _ (H.side _ hj)).le
  have key : ∀ m n, i ≤ m → m < n → n < k → longRungsUse c Q (some a, m) = 0 → longRungsUse c Q (some a, n) = 0 → ¬ (m < y ∧ y ≤ n) → ¬ (m < z ∧ z ≤ n) → ∃ Q', ModesTour G B (c b y) (c b' z) Q' ∧ walkWeight lo Q' + ν ≤ walkWeight lo Q + 2 * τ :=
    fun m n k1 k2 k3 u1 u2 k4 k5 => by
      have sub := fun b => (fanApart_sub (pos b) k1 k3.le hk).trans (hτ b)
      obtain ⟨Q', q1, q2⟩ := fanMany_omit H hlo k2 (by omega) hQ u1 u2 (fun x x1 x2 h => k4 (by have := (H.inj _ _ _ _ hy (by omega) h).2; omega)) (fun x x1 x2 h => k5 (by have := (H.inj _ _ _ _ hz (by omega) h).2; omega)) hτν
        (fun x x1 x2 => hr x (by omega) (by omega)) (sub _)
      exact ⟨Q', q1, by linarith [sub a]⟩
  have s1 := o2 0 1 (by decide)
  have s2 := o2 1 2 (by decide)
  have s3 := o2 2 3 (by decide)
  obtain ⟨p0, u0⟩ := o1 0
  obtain ⟨p1, u1⟩ := o1 1
  obtain ⟨p2, u2⟩ := o1 2
  obtain ⟨p3, u3⟩ := o1 3
  by_cases c1 : ¬ (t.orderEmbOfFin hc 0 < y ∧ y ≤ t.orderEmbOfFin hc 1) ∧ ¬ (t.orderEmbOfFin hc 0 < z ∧ z ≤ t.orderEmbOfFin hc 1)
  · exact key _ _ p0.1 s1 p1.2 u0 u1 c1.1 c1.2
  by_cases c2 : ¬ (t.orderEmbOfFin hc 1 < y ∧ y ≤ t.orderEmbOfFin hc 2) ∧ ¬ (t.orderEmbOfFin hc 1 < z ∧ z ≤ t.orderEmbOfFin hc 2)
  · exact key _ _ p1.1 s2 p2.2 u1 u2 c2.1 c2.2
  exact key _ _ p2.1 s3 p3.2 u2 u3 (by omega) (by omega)

/-- **The gain at a chain of columns.**  Both sides of the block are together at most `τ`, its rungs cost at least `4 τ`, and thirteen disjoint sets of gaps have side links of at least `γ` each.  The best walk for the lower ends gains `γ / 4`: it leaves out at most three links of each side, and so does a nearly best offline walk, so both use all side links of one of the sets. -/
theorem fanMany_chain [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hT : ∃ T, ModesTour G B g e T) {i k : ℕ} (hk : k ≤ K) {γ : ℝ}
    (hγ : 0 < γ) (hτ : ∑ j ∈ Finset.Ico i k, (rungsSide c lo false j + rungsSide c lo true j) ≤ τ) (hr : ∀ x, i ≤ x → x ≤ k → 4 * τ ≤ rungsRung c lo x) {F : ℕ → Finset ℕ}
    (hF : ∀ l < 13, F l ⊆ Finset.Ico i k ∧ γ ≤ ∑ j ∈ F l, (rungsSide c lo false j + rungsSide c lo true j)) (hd : ∀ l < 13, ∀ l' < l, Disjoint (F l') (F l)) : FanChangeGain G B lo θ g e (γ / 4) := by
  obtain ⟨P, hP, hmin⟩ := chords_shortest hT hlo
  refine ⟨_, modes_online_const P, fun _ => hP, fun w hw Z hZ => ?_⟩
  have hg : g ∈ B := (hP.mem g).1 (List.mem_of_mem_head? hP.head)
  have he : e ∈ B := (hP.mem e).1 (List.mem_of_getLast? hP.last)
  have pos : ∀ b, ∀ j < K, 0 ≤ rungsSide c lo b j := fun b j hj => (hlo _ _ (H.side b hj)).le
  have γτ : γ ≤ τ := ((hF 0 (by omega)).2.trans (Finset.sum_le_sum_of_subset_of_nonneg (hF 0 (by omega)).1 fun j hj _ => by
    have := Finset.mem_Ico.1 hj; exact add_nonneg (pos _ j (by omega)) (pos _ j (by omega)))).trans hτ
  have hτ' : ∀ b, ∑ j ∈ Finset.Ico i k, rungsSide c lo b j ≤ τ := fun b => (Finset.sum_le_sum fun j hj => by
    have := Finset.mem_Ico.1 hj
    have h3 := pos false j (by omega)
    have h4 := pos true j (by omega)
    cases b <;> linarith).trans hτ
  have hθ : 0 ≤ θ := by linarith
  have mul : ∀ x y : ℝ, x ≤ y → θ * x ≤ θ * y := fun x y h => mul_le_mul_of_nonneg_left h hθ
  have up := walkWeight_le_mul (fun a b h => (hw a b h).2) P hP.chain
  have dn : walkWeight lo Z ≤ walkWeight w Z := by
    have := walkWeight_le_mul (f := lo) (g := w) (c := 1) (fun a b h => by rw [one_mul]; exact (hw a b h).1) Z hZ.chain
    linarith
  have mZ := hmin Z hZ
  let M : List V → Bool → Finset ℕ := fun Q b => (Finset.Ico i k).filter fun j => longRungsUse c Q (some b, j) = 0
  have cP : ∀ b, (M P b).card ≤ 3 := fun b => by
    by_contra h
    obtain ⟨Q', q1, q2⟩ := fanMany_four (a := b) H hlo hg he hk (by linarith) hτ' hr hP (Nat.lt_of_not_le h)
    linarith [hmin Q' q1]
  by_cases cZ : ∃ b, 4 ≤ (M Z b).card
  · obtain ⟨b, cZ⟩ := cZ
    obtain ⟨Q', q1, q2⟩ := fanMany_four (a := b) H hlo hg he hk (by linarith) hτ' hr hZ cZ
    have b1 := mul _ _ (show walkWeight lo P + 2 * γ ≤ walkWeight w Z by linarith [hmin Q' q1])
    have b2 := mul_le_mul_of_nonneg_right h1 hγ.le
    linarith
  push Not at cZ
  obtain ⟨l, hl, hdis⟩ : ∃ l < 13, ∀ j ∈ F l, j ∉ (M P false ∪ M P true) ∪ (M Z false ∪ M Z true) := by
    by_contra hc
    push Not at hc
    choose! f f1 f2 using hc
    have b1 := Finset.card_le_card_of_injOn (s := Finset.range 13) (t := (M P false ∪ M P true) ∪ (M Z false ∪ M Z true)) f (fun l hl => f2 l (Finset.mem_range.1 hl)) (by
      intro x hx y hy hxy
      have hx := Finset.mem_range.1 (Finset.mem_coe.1 hx)
      have hy := Finset.mem_range.1 (Finset.mem_coe.1 hy)
      rcases lt_trichotomy x y with h | h | h
      · exact absurd (hxy ▸ f1 y hy) (Finset.disjoint_left.1 (hd y hy x h) (f1 x hx))
      · exact h
      · exact absurd (hxy ▸ f1 x hx) (Finset.disjoint_left.1 (hd x hx y h) (f1 y hy)))
    have b2 := Finset.card_union_le (M P false ∪ M P true) (M Z false ∪ M Z true)
    have b3 := Finset.card_union_le (M P false) (M P true)
    have b4 := Finset.card_union_le (M Z false) (M Z true)
    have := cP false; have := cP true; have := cZ false; have := cZ true
    rw [Finset.card_range] at b1
    omega
  obtain ⟨f1, f2⟩ := hF l hl
  have sub : F l ⊆ Finset.range K := fun j hj => Finset.mem_range.2 (by have := Finset.mem_Ico.1 (f1 hj); omega)
  have uP : ∀ b, ∀ j ∈ F l, longRungsUse c P (some b, j) ≠ 0 := fun b j hj h => hdis j hj (Finset.mem_union_left _ (by
    have : j ∈ M P b := Finset.mem_filter.2 ⟨f1 hj, h⟩
    cases b
    exacts [Finset.mem_union_left _ this, Finset.mem_union_right _ this]))
  have uZ : ∀ b, ∀ j ∈ F l, longRungsUse c Z (some b, j) ≠ 0 := fun b j hj h => hdis j hj (Finset.mem_union_right _ (by
    have : j ∈ M Z b := Finset.mem_filter.2 ⟨f1 hj, h⟩
    cases b
    exacts [Finset.mem_union_left _ this, Finset.mem_union_right _ this]))
  -- the heavier side of this set
  obtain ⟨a, ha⟩ : ∃ a, γ / 2 ≤ ∑ j ∈ F l, rungsSide c lo a j := by
    rw [Finset.sum_add_distrib] at f2
    by_contra hc
    push Not at hc
    linarith [hc false, hc true]
  have b1 := fanLadders_used (φ := fun E => θ * lo E + -1 * w E) H (fun a b h => by linarith [(hw a b h).2]) hP a sub (uP a)
  have b2 := fanLadders_used (φ := fun E => 1 * w E + -1 * lo E) H (fun a b h => by linarith [(hw a b h).1]) hZ a sub (uZ a)
  rw [fanLadders_lin] at b1 b2
  have e1 : ∑ j ∈ F l, rungsSide c (fun E => θ * lo E + -1 * w E) a j = θ * ∑ j ∈ F l, rungsSide c lo a j - ∑ j ∈ F l, rungsSide c w a j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [rungsSide]; ring
  have e2 : ∑ j ∈ F l, rungsSide c (fun E => 1 * w E + -1 * lo E) a j = ∑ j ∈ F l, rungsSide c w a j - ∑ j ∈ F l, rungsSide c lo a j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [rungsSide]; ring
  rw [e1] at b1
  rw [e2] at b2
  have b3 : ∑ j ∈ F l, rungsSide c lo a j ≤ ∑ j ∈ F l, rungsSide c w a j := Finset.sum_le_sum fun j hj => (hw _ _ (H.side a (Finset.mem_range.1 (sub hj)))).1
  have b4 := mul _ _ (show walkWeight lo P + (∑ j ∈ F l, rungsSide c w a j - ∑ j ∈ F l, rungsSide c lo a j) ≤ walkWeight w Z by linarith)
  have b5 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ ∑ j ∈ F l, rungsSide c w a j by linarith)
  linarith

end Omit

/-! ## A seen cut, and walks that avoid it -/

section Cut

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo : Sym2 V → ℝ} {θ : ℝ} {g e : V}

/-- **A seen cut, and walks that share a link when they avoid it, give a gain**, in any graph.  The links `C` are at least `μ` long, and a round trip `l` of price at most `μ / 200` sees them all.  Any two walks through all nodes that use no link of `C` have a common link of length at least `μ`.  Then there is an online plan with a gain of `μ / 200`.
(After the round trip the robot takes a nearly best walk over a seen link that is cheap; if there is none, a nearly best walk without the links `C`; if this is not nearly best, a best walk.  `fanChange_cut` is the case that all walks without links of `C` use one link `E₀`.) -/
theorem fanMany_cut [Fintype V] {C : Sym2 V → Prop} {l : List V} {μ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hT : ∃ T, ModesTour G B g e T)
    (hl : LooksWay G B g g l) (hμ : 0 < μ) (hδ : 200 * walkWeight lo l ≤ μ) (hbig : ∀ E, C E → μ ≤ lo E) (hseen : ∀ E, C E → ∃ x ∈ l, x ∈ E)
    (hU : ∀ Z Z', ModesTour G B g e Z → ModesTour G B g e Z' → (∀ E, C E → modesUse E Z = 0) → (∀ E, C E → modesUse E Z' = 0) → ∃ E, μ ≤ lo E ∧ modesUse E Z ≠ 0 ∧ modesUse E Z' ≠ 0) : FanChangeGain G B lo θ g e (μ / 200) := by
  classical
  obtain ⟨P, hP, hmin⟩ := chords_shortest hT hlo
  obtain ⟨a, ha⟩ : ∃ a, a = μ / 100 := ⟨_, rfl⟩
  have pick : ∀ p : List V → Prop, ∃ T, ModesTour G B g e T ∧ ((∃ Z, ModesTour G B g e Z ∧ p Z) → p T ∧ ∀ Z, ModesTour G B g e Z → p Z → walkWeight lo T ≤ walkWeight lo Z + a) := fun p => by
    by_cases h : ∃ Z, ModesTour G B g e Z ∧ p Z
    · have hne : {x | ∃ Z, (ModesTour G B g e Z ∧ p Z) ∧ walkWeight lo Z = x}.Nonempty := by
        obtain ⟨Z, hZ⟩ := h; exact ⟨_, Z, hZ, rfl⟩
      have hb : BddBelow {x | ∃ Z, (ModesTour G B g e Z ∧ p Z) ∧ walkWeight lo Z = x} := ⟨walkWeight lo P, by
        rintro x ⟨Z, hZ, rfl⟩; exact hmin Z hZ.1⟩
      obtain ⟨x, ⟨T, hT, rfl⟩, hx⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ (show 0 < a by rw [ha]; positivity))
      exact ⟨T, hT.1, fun _ => ⟨hT.2, fun Z hZ hE => by linarith [csInf_le hb ⟨Z, ⟨hZ, hE⟩, rfl⟩]⟩⟩
    · exact ⟨P, hP, fun h' => absurd h' h⟩
  choose T' t1' t2' using pick
  let T : Sym2 V → List V := fun E => T' fun Z => modesUse E Z ≠ 0
  have t1 : ∀ E, ModesTour G B g e (T E) := fun E => t1' _
  have t2 : ∀ E, (∃ Z, ModesTour G B g e Z ∧ modesUse E Z ≠ 0) → modesUse E (T E) ≠ 0 ∧ ∀ Z, ModesTour G B g e Z → modesUse E Z ≠ 0 → walkWeight lo (T E) ≤ walkWeight lo Z + a := fun E => t2' _
  let U : List V → Prop := fun Z => ∀ E, C E → modesUse E Z = 0
  let good : Sym2 V → Prop := fun E => (∃ Z, ModesTour G B g e Z ∧ modesUse E Z ≠ 0) ∧ walkWeight lo (T E) ≤ walkWeight lo P + 6 * a
  let F₀ : List V := if walkWeight lo (T' U) ≤ walkWeight lo P + 2 * a then T' U else P
  let F : (Sym2 V → ℝ) → List V := fun ν => if h : ∃ E, C E ∧ good E ∧ ν E ≤ 4 / 3 * lo E then T h.choose else F₀
  have f0 : ModesTour G B g e F₀ := by dsimp only [F₀]; split_ifs; exacts [t1' _, hP]
  have f1 : ∀ ν, ModesTour G B g e (F ν) := fun ν => by dsimp only [F]; split_ifs; exacts [t1 _, f0]
  obtain ⟨W, o1, o2, o3⟩ := looks_step (e := e) hl (fun _ => 0) (Good := fun w L => (∀ v ∈ B, v ∈ L) ∧ walkWeight w L = walkWeight w l + walkWeight w (F (chordsSeen l (fun _ => 0) w))) fun ν =>
    ⟨_, modes_online_const (F ν), fun _ => looks_way (f1 ν), fun w hw => ⟨fun v hv => (looks_glue_mem hl.last (f1 ν).head v).2 (Or.inr (((f1 ν).mem v).2 hv)), by rw [hw]; exact looks_glue_weight w hl.last (f1 ν).head⟩⟩
  refine ⟨W, o1, fun w => (o2 w).tour (o3 w).1, fun w hw Z hZ => ?_⟩
  rw [(o3 w).2]
  have hθ : 0 ≤ θ := by linarith
  have up : ∀ Q, ModesTour G B g e Q → walkWeight w Q ≤ θ * walkWeight lo Q := fun Q hQ => walkWeight_le_mul (fun a b h => (hw a b h).2) Q hQ.chain
  have dn : walkWeight lo Z ≤ walkWeight w Z := by
    have := walkWeight_le_mul (f := lo) (g := w) (c := 1) (fun a b h => by rw [one_mul]; exact (hw a b h).1) Z hZ.chain
    linarith
  have big : ∀ E, μ ≤ lo E → ∀ Q, ModesTour G B g e Q → modesUse E Q ≠ 0 → μ ≤ lo E ∧ lo E ≤ w E := fun E hE Q hQ hu => ⟨hE, by
    induction E with
    | _ x y => exact (hw x y (fanTwoGates_link Q hQ.chain hu)).1⟩
  have lt : walkWeight w l ≤ a := by
    have a1 := walkWeight_le_mul (fun a b h => (hw a b h).2) l hl.chain
    have a2 := mul_le_mul_of_nonneg_right h2 (fanLadders_nonneg hlo hl.chain)
    rw [ha]; linarith
  have mZ := hmin Z hZ
  have mul : ∀ x y : ℝ, x ≤ y → θ * x ≤ θ * y := fun x y h => mul_le_mul_of_nonneg_left h hθ
  have a0 : 0 < a := by rw [ha]; positivity
  have aμ : μ = 100 * a := by rw [ha]; ring
  have θa := mul_le_mul_of_nonneg_right h1 a0.le
  have θa' := mul_le_mul_of_nonneg_right h2 a0.le
  have θl : ∀ x : ℝ, 0 ≤ x → 5 / 3 * x ≤ θ * x := fun x hx => mul_le_mul_of_nonneg_right h1 hx
  set ν := chordsSeen l (fun _ => 0) w with hν
  by_cases h : ∃ E, C E ∧ good E ∧ ν E ≤ 4 / 3 * lo E
  · obtain ⟨c1, ⟨c3, c4⟩, c5⟩ := h.choose_spec
    have hF : F ν = T h.choose := dite_eq_left h
    rw [hF]
    set E := h.choose with hE
    obtain ⟨x, hx, hxE⟩ := hseen E c1
    rw [hν, looks_seen hx hxE] at c5
    have d1 := (fanChange_used hw (t1 E).chain (t2 E c3).1).1
    have d2 := (big E (hbig E c1) _ (t1 E) (t2 E c3).1).1
    have d3 := θl (lo E) (by linarith)
    have d4 := mul _ _ c4
    have d5 := mul _ _ (mZ.trans dn)
    linarith
  · have hF : F ν = F₀ := dite_eq_right h
    rw [hF]
    have e1 : walkWeight lo F₀ ≤ walkWeight lo P + 2 * a := by
      dsimp only [F₀]; split_ifs with h'
      exacts [h', by linarith]
    have e2 := up _ f0
    have e3 := mul _ _ e1
    by_cases hZU : U Z
    · have b4 := (t2' U ⟨Z, hZ, hZU⟩).2 Z hZ hZU
      by_cases hg : walkWeight lo (T' U) ≤ walkWeight lo P + 2 * a
      · have hF0 : F₀ = T' U := ite_eq_left hg
        rw [hF0] at e1 e2 e3 ⊢
        obtain ⟨E, u1, u2, u3⟩ := hU _ _ hZ (t1' U) hZU (t2' U ⟨Z, hZ, hZU⟩).1
        obtain ⟨b1, b2⟩ := big E u1 Z hZ u2
        have b3 := (fanChange_used hw hZ.chain u2).2
        have d1 := (fanChange_used hw (t1' U).chain u3).1
        have d2 := mul _ _ (show walkWeight lo P + (w E - lo E) ≤ walkWeight w Z by linarith)
        have d3 := θl (w E) (by linarith)
        linarith
      · have hF0 : F₀ = P := ite_eq_right hg
        rw [hF0] at e2 ⊢
        have d2 := mul _ _ (show walkWeight lo P + a ≤ walkWeight w Z by linarith)
        linarith
    · dsimp only [U] at hZU
      push Not at hZU
      obtain ⟨E, hE, hZE⟩ := hZU
      obtain ⟨b1, b2⟩ := big E (hbig E hE) Z hZ hZE
      have b3 := (fanChange_used hw hZ.chain hZE).2
      have hex : ∃ Z, ModesTour G B g e Z ∧ modesUse E Z ≠ 0 := ⟨Z, hZ, hZE⟩
      have b4 := (t2 E hex).2 Z hZ hZE
      by_cases hg : good E
      · have d1 : 4 / 3 * lo E < w E := by
          by_contra hc
          obtain ⟨x, hx, hxE⟩ := hseen E hE
          exact h ⟨E, hE, hg, by rw [hν, looks_seen hx hxE]; exact not_lt.1 hc⟩
        have d2 := mul _ _ (show walkWeight lo P + 33 * a ≤ walkWeight w Z by linarith)
        linarith
      · have d1 : walkWeight lo P + 6 * a < walkWeight lo (T E) := not_le.1 fun hc => hg ⟨hex, hc⟩
        have d2 := mul _ _ (show walkWeight lo P + 5 * a ≤ walkWeight w Z by linarith)
        linarith

end Cut

/-! ## Both nodes of a column -/

section Both

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ D S : ℝ} {g e : V} {b : Bool}

/-- **A set of nodes that holds one node and not another one**: `P₁` names its columns on the side `b`, `P₂` those on the side `!b`.  A walk through all nodes uses a rung where they differ, or a side link where one of them changes. -/
theorem fanMany_sep (H : RungsLadder G B K c) (b : Bool) (P₁ P₂ : ℕ → Prop) {Z : List V} (hZ : ModesTour G B g e Z) {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K) (h1 : P₂ i) (h2 : ¬ P₂ k ∨ ¬ P₁ k) :
    ∃ E, modesUse E Z ≠ 0 ∧ ((∃ j ≤ K, ¬ (P₁ j ↔ P₂ j) ∧ E = s(c b j, c (!b) j)) ∨ (∃ j < K, ¬ (P₁ j ↔ P₁ (j + 1)) ∧ E = s(c b j, c b (j + 1))) ∨ ∃ j < K, ¬ (P₂ j ↔ P₂ (j + 1)) ∧ E = s(c (!b) j, c (!b) (j + 1))) := by
  have nb : (!b) ≠ b := by cases b <;> simp
  by_contra hc
  have hc := fun E hE => not_or.1 fun h => hc ⟨E, hE, h⟩
  let Q : Bool → ℕ → Prop := fun b' j => (b' = b ∧ P₁ j) ∨ (b' = !b ∧ P₂ j)
  have q1 : ∀ j, Q b j ↔ P₁ j := fun j => by simp [Q]
  have q2 : ∀ j, Q (!b) j ↔ P₂ j := fun j => by simp [Q]
  have h0 : ∀ x ∈ oppositeCut K Q, longRungsUse c Z x = 0 := by
    rintro ⟨x, j⟩ hx
    obtain ⟨x1, x2⟩ := opposite_mem_cut.1 hx
    rw [opposite_links] at x1
    by_contra hu
    obtain ⟨u1, u23⟩ := hc _ hu
    obtain ⟨u2, u3⟩ := not_or.1 u23
    rcases x with _ | b'
    · refine u1 ⟨j, x1.1, fun h => x2 ?_, ?_⟩
      · simp only [oppositeTail, oppositeHead]
        cases b
        · exact (q1 j).trans (h.trans (q2 j).symm)
        · exact (q2 j).trans (h.symm.trans (q1 j).symm)
      · change s(c false j, c true j) = _
        cases b
        · rfl
        · exact Sym2.eq_swap
    · have hj : j < K := by simpa using x1.2
      by_cases hb : b' = b
      · subst hb
        exact u2 ⟨j, hj, fun h => x2 ((q1 j).trans (h.trans (q1 (j + 1)).symm)), rfl⟩
      · obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
        exact u3 ⟨j, hj, fun h => x2 ((q2 j).trans (h.trans (q2 (j + 1)).symm)), rfl⟩
  rcases h2 with h2 | h2
  · exact h2 ((q2 k).1 ((longRungs_cut H Q hZ h0 hi hk).1 ((q2 i).2 h1)))
  · exact h2 ((q1 k).1 ((longRungs_cut H Q hZ h0 hi hk).1 ((q2 i).2 h1)))

omit [DecidableEq V] in
/-- A way there and back. -/
theorem fanMany_back {v : V} {l : List V} (hl : LooksWay G B g v l) : ∃ n, LooksWay G B g g n ∧ walkWeight lo n = 2 * walkWeight lo l ∧ ∀ x ∈ l, x ∈ n := by
  obtain ⟨M, m1, m2, m3⟩ := longRungs_glue hl (fanHubs_reverse hl)
  exact ⟨M, m1, by rw [m2, looks_reverse]; ring, fun x hx => (m3 x).2 (Or.inl hx)⟩

omit [DecidableEq V] in
/-- **The round trip** along one side of a block: from the start to a node of the block, along the side `b` to both ends, and back. -/
theorem fanMany_look (H : RungsLadder G B K c) {i z k : ℕ} (h1 : i ≤ z) (h2 : z ≤ k) (hk : k ≤ K) {l : List V} (hl : LooksWay G B g (c b z) l) :
    ∃ n, LooksWay G B g g n ∧ walkWeight lo n = 2 * walkWeight lo l + 2 * ∑ j ∈ Finset.Ico i k, rungsSide c lo b j ∧ ∀ j, i ≤ j → j ≤ k → c b j ∈ n := by
  obtain ⟨m1, u1, u2, u3, u4⟩ := fanLadders_leg H b h2 hk
  obtain ⟨m2, v1, v2, v3, v4⟩ := fanLadders_leg H b (h1.trans h2) hk
  obtain ⟨m3, t1, t2, t3, t4⟩ := fanLadders_leg H b h1 (h2.trans hk)
  obtain ⟨n1, x1, x2, x3⟩ := longRungs_glue hl u1
  obtain ⟨n2, y1, y2, y3⟩ := longRungs_glue x1 v2
  obtain ⟨n3, z1, z2, z3⟩ := longRungs_glue y1 t1
  obtain ⟨n4, w1, w2, w3⟩ := longRungs_glue z1 (fanHubs_reverse hl)
  refine ⟨n4, w1, ?_, fun j j1 j2 => (w3 _).2 (Or.inl ((z3 _).2 (Or.inl ((y3 _).2 (Or.inr (List.mem_reverse.2 (v4 j j1 j2)))))))⟩
  have := Finset.sum_Ico_consecutive (fun j => rungsSide c lo b j) h1 h2
  rw [w2, z2, y2, x2, looks_reverse, looks_reverse, u3, v3, t3]
  linarith

/-- Two walks that each leave out at most one of three links share one of them. -/
theorem fanMany_three {a b c a' b' c' : Prop} (p1 : a ∨ b) (p2 : a ∨ c) (p3 : b ∨ c) (q1 : a' ∨ b') (q2 : a' ∨ c') (q3 : b' ∨ c') (k0 : ¬ (a ∧ a')) (k1 : ¬ (b ∧ b')) : c ∧ c' := by tauto

/-- The factor of the growth at the second scale. -/
noncomputable def fanManyL : ℝ := (6 * 10 ^ 5) ^ 13

theorem fanManyL_one : 1 ≤ fanManyL := one_le_pow₀ (by norm_num)

variable [Fintype V]

/-- **The isolated segment, a light rung before it.**  The block has the columns `i, …, k`; its rungs and the two links of the side `!b` that leave it are heavy.  Over the rung `x < i` the robot reaches one of these two links, and `fanMany_cut` applies. -/
theorem fanMany_light (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hT : ∃ T, ModesTour G B g e T) (hS : 0 < S) {i₀ i z k : ℕ} (hi : 0 < i) (a1 : i₀ ≤ i - 1) (hiz : i ≤ z) (hzk : z ≤ k) (hk : k < K)
    {l : List V} (hl : LooksWay G B g (c b z) l) (hlS : walkWeight lo l ≤ S) {σ : ℝ} (long : ∑ j ∈ Finset.Ico i₀ k, rungsSide c lo b j ≤ σ + 2 * S)
    (hσ : σ ≤ fanManyL * S) (hσ' : ∑ j ∈ Finset.Ico i₀ (i - 1), rungsSide c lo (!b) j ≤ σ) {x : ℕ} (x1 : i₀ ≤ x) (x2 : x ≤ i - 1) (x3 : rungsRung c lo x < 10 ^ 4 * (fanManyL * S))
    (hr : ∀ x, i ≤ x → x ≤ k → 10 ^ 8 * (fanManyL * S) ≤ rungsRung c lo x) (hE1 : 10 ^ 8 * (fanManyL * S) ≤ rungsSide c lo (!b) (i - 1)) (hE2 : 10 ^ 8 * (fanManyL * S) ≤ rungsSide c lo (!b) k) : FanChangeGain G B lo θ g e (S / 4) := by
  have pos : ∀ b, ∀ j < K, 0 ≤ rungsSide c lo b j := fun b j hj => (hlo _ _ (H.side b hj)).le
  have LS : S ≤ fanManyL * S := le_mul_of_one_le_left hS.le fanManyL_one
  obtain ⟨m1, u1, u2, u3, u4⟩ := fanLadders_leg H b (show x ≤ z by omega) (by omega)
  obtain ⟨m2, v1, v2, v3, v4⟩ := fanLadders_leg H (!b) x2 (by omega)
  obtain ⟨n1, y1, y2, -⟩ := longRungs_glue hl u2
  obtain ⟨n2, z1, z2, -⟩ := longRungs_glue y1 (rungs_pair (H.rung b (show x ≤ K by omega)))
  obtain ⟨n3, w1, w2, w3⟩ := longRungs_glue z1 v1
  obtain ⟨n4, t1, t2, t3⟩ := fanMany_back (lo := lo) w1
  obtain ⟨n5, s1, s2, s3⟩ := fanMany_look (lo := lo) H hiz hzk hk.le hl
  obtain ⟨n6, r1, r2, r3⟩ := longRungs_glue t1 s1
  have c1 : ∑ j ∈ Finset.Ico x z, rungsSide c lo b j ≤ σ + 2 * S := (fanApart_sub (pos b) x1 hzk hk.le).trans long
  have c2 : ∑ j ∈ Finset.Ico x (i - 1), rungsSide c lo (!b) j ≤ σ := (fanApart_sub (pos _) x1 le_rfl (by omega)).trans hσ'
  have c4 : ∑ j ∈ Finset.Ico i k, rungsSide c lo b j ≤ σ + 2 * S := (fanApart_sub (pos b) (by omega) le_rfl hk.le).trans long
  have c3 : walkWeight lo n6 ≤ 12 * S + 6 * σ + 2 * (10 ^ 4 * (fanManyL * S)) := by
    rw [r2, t2, s2, w2, z2, y2, looks_reverse, u3, v3, rungs_pair_weight, rungs_rung lo]; linarith
  refine FanChangeGain.mono (fanMany_cut (C := fun E => (∃ j, i ≤ j ∧ j ≤ k ∧ E = s(c b j, c (!b) j)) ∨ E = s(c (!b) (i - 1), c (!b) (i - 1 + 1))) h1 h2 hlo hT r1 (μ := 10 ^ 8 * (fanManyL * S)) (by linarith) (by linarith) ?_ ?_ fun Z Z' hZ hZ' uZ uZ' => ?_) (by linarith)
  · rintro E (⟨j, j1, j2, rfl⟩ | rfl)
    · rw [rungs_rung lo]; exact hr j j1 j2
    · exact hE1
  · rintro E (⟨j, j1, j2, rfl⟩ | rfl)
    · exact ⟨_, (r3 _).2 (Or.inr (s3 j j1 j2)), by simp⟩
    · exact ⟨_, (r3 _).2 (Or.inl (t3 _ ((w3 _).2 (Or.inr (v4 (i - 1) x2 le_rfl))))), by simp⟩
  · have key : ∀ Z, ModesTour G B g e Z → (∀ E, ((∃ j, i ≤ j ∧ j ≤ k ∧ E = s(c b j, c (!b) j)) ∨ E = s(c (!b) (i - 1), c (!b) (i - 1 + 1))) → modesUse E Z = 0) → modesUse s(c (!b) k, c (!b) (k + 1)) Z ≠ 0 := fun Z hZ uZ => by
      obtain ⟨E, e1, ⟨j, j1, j2, rfl⟩ | ⟨j, j1, j2, rfl⟩ | ⟨j, j1, j2, rfl⟩⟩ := fanMany_sep H b (fun _ => False) (fun j => i ≤ j ∧ j ≤ k) hZ (i := i) (k := i) (by omega) (by omega) (by omega) (Or.inr id)
      · have j3 : i ≤ j ∧ j ≤ k := by_contra fun h => j2 ⟨False.elim, h⟩
        exact absurd (uZ _ (Or.inl ⟨j, j3.1, j3.2, rfl⟩)) e1
      · exact absurd Iff.rfl j2
      · rcases (show j = i - 1 ∨ j = k by omega) with rfl | rfl
        · exact absurd (uZ _ (Or.inr rfl)) e1
        · exact e1
    exact ⟨_, hE2, key Z hZ uZ, key Z' hZ' uZ'⟩
/-- **The isolated segment, a second block before it that stops.**  All rungs in the columns `i₀, …, k` are heavy.  On the side `!b` the links before column `i` and behind column `k` are heavy; before column `i₀` one of the two side links is heavy, or the ladder begins there. -/
theorem fanMany_stop (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hT : ∃ T, ModesTour G B g e T) (hS : 0 < S) {i₀ i z k : ℕ} (hi : 0 < i) (a1 : i₀ ≤ i - 1) (hiz : i ≤ z) (hzk : z ≤ k) (hk : k < K)
    {l : List V} (hl : LooksWay G B g (c b z) l) (hlS : walkWeight lo l ≤ S) {σ : ℝ} (σ0 : 0 ≤ σ) (long : ∑ j ∈ Finset.Ico i₀ k, rungsSide c lo b j ≤ σ + 2 * S)
    (rungs : ∀ x, i₀ ≤ x → x ≤ k → 5000 * (σ + S) ≤ rungsRung c lo x) (E1 : 5000 * (σ + S) ≤ rungsSide c lo (!b) (i - 1)) (E2 : 5000 * (σ + S) ≤ rungsSide c lo (!b) k)
    (hstop : i₀ = 0 ∨ 5000 * (σ + S) ≤ rungsSide c lo b (i₀ - 1) ∨ 5000 * (σ + S) ≤ rungsSide c lo (!b) (i₀ - 1)) : FanChangeGain G B lo θ g e (S / 4) := by
  obtain ⟨n, n1, n2, n3⟩ := fanMany_look (lo := lo) H (show i₀ ≤ z by omega) hzk hk.le hl
  have c1 : 200 * walkWeight lo n ≤ 5000 * (σ + S) := by rw [n2]; linarith
  by_cases hc : i₀ = 0 ∨ 5000 * (σ + S) ≤ rungsSide c lo b (i₀ - 1)
  · -- what is left of the second block is reached over one link only
    let C : Sym2 V → Prop := fun E => (∃ j, i₀ ≤ j ∧ j ≤ k ∧ E = s(c b j, c (!b) j)) ∨ (0 < i₀ ∧ E = s(c b (i₀ - 1), c b (i₀ - 1 + 1)))
    refine FanChangeGain.mono (fanMany_cut (C := C) h1 h2 hlo hT n1 (μ := 5000 * (σ + S)) (by linarith) c1 ?_ ?_ fun Z Z' hZ hZ' uZ uZ' => ?_) (by linarith)
    · rintro E (⟨j, j1, j2, rfl⟩ | ⟨j1, rfl⟩)
      · rw [rungs_rung lo]; exact rungs j j1 j2
      · exact hc.resolve_left (by omega)
    · rintro E (⟨j, j1, j2, rfl⟩ | ⟨j1, rfl⟩)
      · exact ⟨_, n3 j j1 j2, by simp⟩
      · exact ⟨_, n3 i₀ le_rfl (by omega), by rw [show i₀ - 1 + 1 = i₀ by omega]; simp⟩
    · have key : ∀ Z, ModesTour G B g e Z → (∀ E, C E → modesUse E Z = 0) → modesUse s(c (!b) (i - 1), c (!b) (i - 1 + 1)) Z ≠ 0 := fun Z hZ uZ => by
        obtain ⟨E, e1, ⟨j, j1, j2, rfl⟩ | ⟨j, j1, j2, rfl⟩ | ⟨j, j1, j2, rfl⟩⟩ := fanMany_sep H b (fun j => j < i₀) (fun j => j < i) hZ (i := i - 1) (k := i) (by omega) (by omega) (by omega) (Or.inl (by omega))
        · exact absurd (uZ _ (Or.inl ⟨j, by omega, by omega, rfl⟩)) e1
        · obtain rfl : j = i₀ - 1 := by omega
          exact absurd (uZ _ (Or.inr ⟨by omega, rfl⟩)) e1
        · obtain rfl : j = i - 1 := by omega
          exact e1
      exact ⟨_, E1, key Z hZ uZ, key Z' hZ' uZ'⟩
  · -- three heavy links on the side `!b`
    push Not at hc
    obtain ⟨c2, c3⟩ := hc
    have E0 : 5000 * (σ + S) ≤ rungsSide c lo (!b) (i₀ - 1) := by
      rcases hstop with h | h | h
      exacts [absurd h c2, absurd h (not_le.2 c3), h]
    let C : Sym2 V → Prop := fun E => ∃ j, i₀ ≤ j ∧ j ≤ k ∧ E = s(c b j, c (!b) j)
    refine FanChangeGain.mono (fanMany_cut (C := C) h1 h2 hlo hT n1 (μ := 5000 * (σ + S)) (by linarith) c1 ?_ ?_ fun Z Z' hZ hZ' uZ uZ' => ?_) (by linarith)
    · rintro E ⟨j, j1, j2, rfl⟩
      rw [rungs_rung lo]; exact rungs j j1 j2
    · rintro E ⟨j, j1, j2, rfl⟩
      exact ⟨_, n3 j j1 j2, by simp⟩
    · have two : ∀ x y, i₀ ≤ x → x ≤ y → y ≤ k → ∀ Z, ModesTour G B g e Z → (∀ E, C E → modesUse E Z = 0) → modesUse s(c (!b) (x - 1), c (!b) (x - 1 + 1)) Z ≠ 0 ∨ modesUse s(c (!b) y, c (!b) (y + 1)) Z ≠ 0 := fun x y x1 x2 x3 Z hZ uZ => by
        obtain ⟨E, e1, ⟨j, j1, j2, rfl⟩ | ⟨j, j1, j2, rfl⟩ | ⟨j, j1, j2, rfl⟩⟩ := fanMany_sep H b (fun _ => False) (fun j => x ≤ j ∧ j ≤ y) hZ (i := x) (k := x) (by omega) (by omega) (by omega) (Or.inr id)
        · have j3 : x ≤ j ∧ j ≤ y := by_contra fun h => j2 ⟨False.elim, h⟩
          exact absurd (uZ _ ⟨j, by omega, by omega, rfl⟩) e1
        · exact absurd Iff.rfl j2
        · rcases (show j = x - 1 ∨ j = y by omega) with rfl | rfl
          exacts [Or.inl e1, Or.inr e1]
      have t : ∀ Z, ModesTour G B g e Z → (∀ E, C E → modesUse E Z = 0) → _ := fun Z hZ uZ =>
        And.intro (two i₀ (i - 1) le_rfl a1 (by omega) Z hZ uZ) (And.intro (two i₀ k le_rfl (by omega) le_rfl Z hZ uZ) (two i k (by omega) (by omega) le_rfl Z hZ uZ))
      obtain ⟨p1, p2, p3⟩ := t Z hZ uZ
      obtain ⟨q1, q2, q3⟩ := t Z' hZ' uZ'
      by_cases k0 : modesUse s(c (!b) (i₀ - 1), c (!b) (i₀ - 1 + 1)) Z ≠ 0 ∧ modesUse s(c (!b) (i₀ - 1), c (!b) (i₀ - 1 + 1)) Z' ≠ 0
      · exact ⟨_, E0, k0⟩
      by_cases k1 : modesUse s(c (!b) (i - 1), c (!b) (i - 1 + 1)) Z ≠ 0 ∧ modesUse s(c (!b) (i - 1), c (!b) (i - 1 + 1)) Z' ≠ 0
      · exact ⟨_, E1, k1⟩
      exact ⟨_, E2, fanMany_three p1 p2 p3 q1 q2 q3 k0 k1⟩

/-- **The isolated segment.**  The robot is near to the side `b` of a block of columns `i, …, k`.  All rungs of the block are heavy, and on the side `!b` both links that leave the block are heavy; they are not seen.  Then there is a gain, for any ends and any ladder outside the block, if the link of the side `b` before column `i` is light.
(A second block grows to the left from column `i - 1`.  A light rung there leads to one of the two links.  If all rungs are heavy, the walks that use no seen heavy link share a heavy link of the side `!b`: they leave out at most one of three.) -/
theorem fanMany_isolated (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hT : ∃ T, ModesTour G B g e T) (hS : 0 < S) {i z k : ℕ} (hi : 0 < i) (hiz : i ≤ z) (hzk : z ≤ k) (hk : k < K)
    {l : List V} (hl : LooksWay G B g (c b z) l) (hlS : walkWeight lo l ≤ S) (hb : ∑ j ∈ Finset.Ico i k, rungsSide c lo b j ≤ S) (hb' : rungsSide c lo b (i - 1) ≤ S)
    (hr : ∀ x, i ≤ x → x ≤ k → 10 ^ 8 * (fanManyL * S) ≤ rungsRung c lo x) (hE1 : 10 ^ 8 * (fanManyL * S) ≤ rungsSide c lo (!b) (i - 1)) (hE2 : 10 ^ 8 * (fanManyL * S) ≤ rungsSide c lo (!b) k) : FanChangeGain G B lo θ g e (S / 4) := by
  have pos : ∀ b, ∀ j < K, 0 ≤ rungsSide c lo b j := fun b j hj => (hlo _ _ (H.side b hj)).le
  have both : ∀ b j, j < K → rungsSide c lo b j ≤ rungsSide c lo false j + rungsSide c lo true j := fun b j hj => by
    have h3 := pos false j hj; have h4 := pos true j hj; cases b <;> linarith
  have bsum : ∀ b x y, y ≤ K → ∑ j ∈ Finset.Ico x y, rungsSide c lo b j ≤ ∑ j ∈ Finset.Ico x y, (rungsSide c lo false j + rungsSide c lo true j) := fun b x y hy =>
    Finset.sum_le_sum fun j hj => both b j ((Finset.mem_Ico.1 hj).2.trans_le hy)
  have LS : S ≤ fanManyL * S := le_mul_of_one_le_left hS.le fanManyL_one
  obtain ⟨i₀, i₁, a1, a2, a3, a4, a5⟩ := fanMany_grow (u := fun j => rungsSide c lo false j + rungsSide c lo true j) (N := i - 1) (R := 10 ^ 5) hS (by norm_num) (fun j hj => add_nonneg (pos _ j (by omega)) (pos _ j (by omega))) (le_refl (i - 1)) le_rfl (by simpa using hS.le) 13
  obtain rfl : i₁ = i - 1 := by omega
  rw [show ((6 : ℝ) * 10 ^ 5) ^ 13 = fanManyL from rfl] at a4
  set σ := ∑ j ∈ Finset.Ico i₀ (i - 1), (rungsSide c lo false j + rungsSide c lo true j) with hσ
  have σ0 : 0 ≤ σ := Finset.sum_nonneg fun j hj => by have := Finset.mem_Ico.1 hj; exact add_nonneg (pos _ j (by omega)) (pos _ j (by omega))
  have σb := fun b => bsum b i₀ (i - 1) (by omega)
  -- the side `b` from the second block to the end of the first one
  have long : ∑ j ∈ Finset.Ico i₀ k, rungsSide c lo b j ≤ σ + 2 * S := by
    have b1 := Finset.sum_Ico_consecutive (fun j => rungsSide c lo b j) a1 (show i - 1 ≤ k by omega)
    have b2 := Finset.sum_eq_sum_Ico_succ_bot (show i - 1 < k by omega) (fun j => rungsSide c lo b j)
    rw [show i - 1 + 1 = i by omega] at b2
    linarith [σb b]
  by_cases hx : ∃ x, i₀ ≤ x ∧ x ≤ i - 1 ∧ rungsRung c lo x < 10 ^ 4 * (fanManyL * S)
  · -- a light rung leads to the link before the block
    obtain ⟨x, x1, x2, x3⟩ := hx
    exact fanMany_light H h1 h2 hlo hT hS hi a1 hiz hzk hk hl hlS long a4 (σb _) x1 x2 x3 hr hE1 hE2
  push Not at hx
  rcases a5 with ⟨a5, -⟩ | ⟨F, f1, f2⟩
  swap
  · exact fanMany_chain H h1 hlo hT (show i - 1 ≤ K by omega) hS a4 (fun x x1 x2 => by linarith [hx x x1 x2]) f1 f2
  -- the second block stops
  refine fanMany_stop H h1 h2 hlo hT hS hi a1 hiz hzk hk hl hlS σ0 long (fun x x1 x2 => ?_) (by linarith) (by linarith) (a5.imp_right fun h => ?_)
  · by_cases h : x ≤ i - 1
    · linarith [hx x x1 h]
    · linarith [hr x (by omega) x2]
  · by_contra hc
    push Not at hc
    obtain ⟨c1, c2⟩ := hc
    cases b <;> simp only [Bool.not_false, Bool.not_true] at c1 c2 <;> linarith

/-- **A block that is not isolated.**  The robot is near to the side `b` of the block `i, …, k`; its rungs are at least `μ`, and so is a side link at each end, unless the ladder ends there.  If at one end this link lies on the side `b`, or the ladder ends, all heavy links that leave the block are seen but one. -/
theorem fanMany_open (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hT : ∃ T, ModesTour G B g e T) {μ : ℝ} (hμ : 0 < μ) {i z k : ℕ} (a1 : i ≤ z) (a2 : z ≤ k) (a3 : k ≤ K)
    {l : List V} (hl : LooksWay G B g (c b z) l) (hlμ : 400 * (walkWeight lo l + ∑ j ∈ Finset.Ico i k, rungsSide c lo b j) ≤ μ) (rungs : ∀ x, i ≤ x → x ≤ k → μ ≤ rungsRung c lo x)
    (hi : i = 0 ∨ μ ≤ rungsSide c lo b (i - 1) ∨ μ ≤ rungsSide c lo (!b) (i - 1)) (hk : k = K ∨ μ ≤ rungsSide c lo b k ∨ μ ≤ rungsSide c lo (!b) k)
    (hiso : ¬ ((0 < i ∧ ¬ μ ≤ rungsSide c lo b (i - 1)) ∧ (k < K ∧ ¬ μ ≤ rungsSide c lo b k))) : FanChangeGain G B lo θ g e (μ / 200) := by
  obtain ⟨n, n1, n2, n3⟩ := fanMany_look (lo := lo) H a1 a2 a3 hl
  have c1 : 200 * walkWeight lo n ≤ μ := by rw [n2]; linarith
  let C : Sym2 V → Prop := fun E => (∃ j, i ≤ j ∧ j ≤ k ∧ E = s(c b j, c (!b) j)) ∨ (0 < i ∧ μ ≤ rungsSide c lo b (i - 1) ∧ E = s(c b (i - 1), c b (i - 1 + 1))) ∨ (k < K ∧ μ ≤ rungsSide c lo b k ∧ E = s(c b k, c b (k + 1)))
  refine fanMany_cut (C := C) h1 h2 hlo hT n1 hμ c1 ?_ ?_ fun Z Z' hZ hZ' uZ uZ' => ?_
  · rintro E (⟨j, j1, j2, rfl⟩ | ⟨-, j2, rfl⟩ | ⟨-, j2, rfl⟩)
    · rw [rungs_rung lo]; exact rungs j j1 j2
    · exact j2
    · exact j2
  · rintro E (⟨j, j1, j2, rfl⟩ | ⟨j1, -, rfl⟩ | ⟨-, -, rfl⟩)
    · exact ⟨_, n3 j j1 j2, by simp⟩
    · exact ⟨_, n3 i le_rfl (by omega), by rw [show i - 1 + 1 = i by omega]; simp⟩
    · exact ⟨_, n3 k (by omega) le_rfl, by simp⟩
  · by_cases hL : 0 < i ∧ ¬ μ ≤ rungsSide c lo b (i - 1)
    · -- the heavy link before the block is not seen, the block is closed behind
      have hR : k < K → μ ≤ rungsSide c lo b k := fun h => by by_contra h'; exact hiso ⟨hL, h, h'⟩
      have key : ∀ Z, ModesTour G B g e Z → (∀ E, C E → modesUse E Z = 0) → modesUse s(c (!b) (i - 1), c (!b) (i - 1 + 1)) Z ≠ 0 := fun Z hZ uZ => by
        obtain ⟨E, e1, ⟨j, j1, j2, rfl⟩ | ⟨j, j1, j2, rfl⟩ | ⟨j, j1, j2, rfl⟩⟩ := fanMany_sep H b (fun j => j ≤ k) (fun j => j < i) hZ (i := i - 1) (k := i) (by omega) (by omega) (by omega) (Or.inl (by omega))
        · exact absurd (uZ _ (Or.inl ⟨j, by omega, by omega, rfl⟩)) e1
        · obtain rfl : j = k := by omega
          exact absurd (uZ _ (Or.inr (Or.inr ⟨j1, hR j1, rfl⟩))) e1
        · obtain rfl : j = i - 1 := by omega
          exact e1
      exact ⟨_, (hi.resolve_left (by omega)).resolve_left hL.2, key Z hZ uZ, key Z' hZ' uZ'⟩
    · have hL' : 0 < i → μ ≤ rungsSide c lo b (i - 1) := fun h => by by_contra h'; exact hL ⟨h, h'⟩
      by_cases hR : k < K ∧ ¬ μ ≤ rungsSide c lo b k
      · have key : ∀ Z, ModesTour G B g e Z → (∀ E, C E → modesUse E Z = 0) → modesUse s(c (!b) k, c (!b) (k + 1)) Z ≠ 0 := fun Z hZ uZ => by
          obtain ⟨E, e1, ⟨j, j1, j2, rfl⟩ | ⟨j, j1, j2, rfl⟩ | ⟨j, j1, j2, rfl⟩⟩ := fanMany_sep H b (fun j => i ≤ j) (fun j => k < j) hZ (i := k + 1) (k := k) (by omega) (by omega) (by omega) (Or.inl (by omega))
          · exact absurd (uZ _ (Or.inl ⟨j, by omega, by omega, rfl⟩)) e1
          · obtain rfl : j = i - 1 := by omega
            exact absurd (uZ _ (Or.inr (Or.inl ⟨by omega, hL' (by omega), rfl⟩))) e1
          · obtain rfl : j = k := by omega
            exact e1
        exact ⟨_, (hk.resolve_left (by omega)).resolve_left hR.2, key Z hZ uZ, key Z' hZ' uZ'⟩
      · -- a cut that is seen
        exfalso
        obtain ⟨E, e1, ⟨j, j1, j2, rfl⟩ | ⟨j, j1, j2, rfl⟩ | ⟨j, j1, j2, rfl⟩⟩ := fanMany_sep H b (fun j => ¬ (i ≤ j ∧ j ≤ k)) (fun _ => True) hZ (i := i) (k := i) (by omega) (by omega) trivial (Or.inr (by omega))
        · have j3 : i ≤ j ∧ j ≤ k := by_contra fun h => j2 ⟨fun _ => trivial, fun _ => h⟩
          exact e1 (uZ _ (Or.inl ⟨j, j3.1, j3.2, rfl⟩))
        · rcases (show (j = i - 1 ∧ 0 < i) ∨ j = k by omega) with ⟨rfl, h⟩ | rfl
          · exact e1 (uZ _ (Or.inr (Or.inl ⟨h, hL' h, rfl⟩)))
          · exact e1 (uZ _ (Or.inr (Or.inr ⟨j1, by by_contra h'; exact hR ⟨j1, h'⟩, rfl⟩)))
        · exact j2 Iff.rfl

/-- The ratio of the growth at the first scale. -/
noncomputable def fanManyR : ℝ := 10 ^ 10 * fanManyL

/-- **The factor of one step to the other side.** -/
noncomputable def fanManyN : ℝ := 10 * (fanManyR * (6 * fanManyR) ^ 13)

/-- **Both nodes of a column.**  In any ladder, let the smaller side link of each gap be at most `D`, and let some node of column `z` be at most `D` away from the start.  Then there is a gain of `D / 4`, or the other node of this column is also near to the start, up to the absolute factor `fanManyN`.
Nothing is asked of the rungs, the long links, the changes of the short side, or the other end. -/
theorem fanMany_both (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hT : ∃ T, ModesTour G B g e T) (hD : 0 < D) (hmin : ∀ j < K, fanTwoGatesMin c lo j ≤ D) {z : ℕ} (hz : z ≤ K)
    {l : List V} (hl : LooksWay G B g (c b z) l) (hlD : walkWeight lo l ≤ D) : FanChangeGain G B lo θ g e (D / 4) ∨ ∃ l', LooksWay G B g (c (!b) z) l' ∧ walkWeight lo l' ≤ fanManyN * D := by
  have pos : ∀ b, ∀ j < K, 0 ≤ rungsSide c lo b j := fun b j hj => (hlo _ _ (H.side b hj)).le
  have bsum : ∀ b x y, y ≤ K → ∑ j ∈ Finset.Ico x y, rungsSide c lo b j ≤ ∑ j ∈ Finset.Ico x y, (rungsSide c lo false j + rungsSide c lo true j) := fun b x y hy =>
    Finset.sum_le_sum fun j hj => by
      have hj := (Finset.mem_Ico.1 hj).2.trans_le hy
      have h3 := pos false j hj; have h4 := pos true j hj; cases b <;> linarith
  have L1 := fanManyL_one
  have R1 : 10 ^ 10 ≤ fanManyR := le_mul_of_one_le_right (by norm_num) L1
  have M1 : 1 ≤ (6 * fanManyR) ^ 13 := one_le_pow₀ (by linarith)
  obtain ⟨i, k, a1, a2, a3, a4, a5⟩ := fanMany_grow (u := fun j => rungsSide c lo false j + rungsSide c lo true j) (N := K) (R := fanManyR) hD (by linarith) (fun j hj => add_nonneg (pos _ j hj) (pos _ j hj)) (le_refl z) hz (by simpa using hD.le) 13
  unfold fanManyN
  set M := (6 * fanManyR) ^ 13 with hM
  set σ := ∑ j ∈ Finset.Ico i k, (rungsSide c lo false j + rungsSide c lo true j) with hσ
  have σ0 : 0 ≤ σ := Finset.sum_nonneg fun j hj => by have := Finset.mem_Ico.1 hj; exact add_nonneg (pos _ j (by omega)) (pos _ j (by omega))
  have MD : D ≤ M * D := le_mul_of_one_le_left hD.le M1
  have RMD : 10 ^ 10 * (M * D) ≤ fanManyR * (M * D) := mul_le_mul_of_nonneg_right R1 (by linarith)
  have e0 : 10 * (fanManyR * M) * D = 10 * (fanManyR * (M * D)) := by ring
  rw [e0]
  by_cases hx : ∃ x, i ≤ x ∧ x ≤ k ∧ rungsRung c lo x < 2 * (fanManyR * (M * D))
  · obtain ⟨x, x1, x2, x3⟩ := hx
    refine Or.inr ?_
    have way : ∀ b y y', i ≤ y → y ≤ k → i ≤ y' → y' ≤ k → ∃ l, LooksWay G B (c b y) (c b y') l ∧ walkWeight lo l ≤ 2 * σ := fun b y y' y1 y2 y3 y4 => by
      obtain ⟨l, r1, r2⟩ := fanApart_leg (lo := lo) H b (x := y) (y := y') (by omega) (by omega)
      have := bsum b i k a3
      exact ⟨l, r1, by rw [r2]; linarith [fanApart_sub (pos b) y1 y4 a3, fanApart_sub (pos b) y3 y2 a3]⟩
    obtain ⟨m1, u1, u2⟩ := way b z x a1 a2 x1 x2
    obtain ⟨m2, v1, v2⟩ := way (!b) x z x1 x2 a1 a2
    obtain ⟨n1, y1, y2, -⟩ := longRungs_glue hl u1
    obtain ⟨n2, z1, z2, -⟩ := longRungs_glue y1 (rungs_pair (H.rung b (show x ≤ K by omega)))
    obtain ⟨n3, w1, w2, -⟩ := longRungs_glue z1 v1
    exact ⟨n3, w1, by rw [w2, z2, y2, rungs_pair_weight, rungs_rung lo]; linarith⟩
  push Not at hx
  refine Or.inl ?_
  rcases a5 with ⟨a5, a6⟩ | ⟨F, f1, f2⟩
  swap
  · exact fanMany_chain H h1 hlo hT a3 hD a4 (fun x x1 x2 => by linarith [hx x x1 x2]) f1 f2
  -- the block stops: one side link at each end is heavy
  set S := σ + D with hS
  have S0 : 0 < S := by linarith
  have LS : S ≤ fanManyL * S := le_mul_of_one_le_left S0.le L1
  have RS : fanManyR * S = 10 ^ 10 * (fanManyL * S) := by unfold fanManyR; ring
  have RS2 : fanManyR * S ≤ 2 * (fanManyR * (M * D)) := by
    have := mul_le_mul_of_nonneg_left (show S ≤ 2 * (M * D) by linarith) (show 0 ≤ fanManyR by linarith)
    linarith
  have rungs : ∀ x, i ≤ x → x ≤ k → 10 ^ 8 * (fanManyL * S) ≤ rungsRung c lo x := fun x x1 x2 => by linarith [hx x x1 x2]
  have other : ∀ j < K, fanManyR * S < rungsSide c lo false j + rungsSide c lo true j → ¬ 10 ^ 8 * (fanManyL * S) ≤ rungsSide c lo b j → rungsSide c lo b j ≤ S ∧ 10 ^ 8 * (fanManyL * S) ≤ rungsSide c lo (!b) j := fun j hj h h' => by
    have h3 := hmin j hj
    unfold fanTwoGatesMin at h3
    push Not at h'
    rcases min_le_iff.1 h3 with h3 | h3 <;> cases b <;> simp only [Bool.not_false, Bool.not_true] at h' ⊢ <;> constructor <;> linarith
  by_cases hiso : (0 < i ∧ ¬ 10 ^ 8 * (fanManyL * S) ≤ rungsSide c lo b (i - 1)) ∧ (k < K ∧ ¬ 10 ^ 8 * (fanManyL * S) ≤ rungsSide c lo b k)
  · obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hiso
    obtain ⟨d1, d2⟩ := other (i - 1) (by omega) (a5.resolve_left (by omega)) c2
    obtain ⟨d3, d4⟩ := other k c3 (a6.resolve_left (by omega)) c4
    exact FanChangeGain.mono (fanMany_isolated H h1 h2 hlo hT S0 c1 a1 a2 c3 hl (by linarith) ((bsum b i k a3).trans (by linarith)) d1 rungs d2 d4) (by linarith)
  have heavy : ∀ j < K, fanManyR * S < rungsSide c lo false j + rungsSide c lo true j → 10 ^ 8 * (fanManyL * S) ≤ rungsSide c lo b j ∨ 10 ^ 8 * (fanManyL * S) ≤ rungsSide c lo (!b) j := fun j hj h =>
    or_iff_not_imp_left.2 fun h' => (other j hj h h').2
  exact FanChangeGain.mono (fanMany_open H h1 h2 hlo hT (μ := 10 ^ 8 * (fanManyL * S)) (by linarith) a1 a2 a3 hl (by linarith [bsum b i k a3]) rungs
    (or_iff_not_imp_left.2 fun h => heavy _ (by omega) (a5.resolve_left h)) (or_iff_not_imp_left.2 fun h => heavy _ (by omega) (a6.resolve_left h)) hiso) (by linarith)

end Both

/-! ## The other end -/

section Ends

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ D : ℝ} {g e : V}

theorem fanManyN_one : 1 ≤ fanManyN := by
  have L1 := fanManyL_one
  have R1 : 1 ≤ fanManyR := one_le_mul_of_one_le_of_one_le (by norm_num) L1
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_mul_of_one_le_of_one_le R1 (one_le_pow₀ (by linarith)))

/-- The factor as a power of ten. -/
theorem fanManyN_le : fanManyN ≤ 10 ^ 1218 := by
  have L1 := fanManyL_one
  have a1 : fanManyL ≤ 10 ^ 76 := by unfold fanManyL; norm_num
  have a2 : fanManyR ≤ 10 ^ 86 := by
    unfold fanManyR
    calc (10 : ℝ) ^ 10 * fanManyL ≤ 10 ^ 10 * 10 ^ 76 := mul_le_mul_of_nonneg_left a1 (by positivity)
      _ = 10 ^ 86 := by rw [← pow_add]
  have a0 : 0 ≤ fanManyR := mul_nonneg (by norm_num) (by linarith)
  have a3 : 6 * fanManyR ≤ 10 ^ 87 := by
    rw [show (10 : ℝ) ^ 87 = 10 * 10 ^ 86 from pow_succ' _ _]
    exact mul_le_mul (by norm_num) a2 a0 (by norm_num)
  have a4 : (6 * fanManyR) ^ 13 ≤ 10 ^ 1131 := (pow_le_pow_left₀ (by linarith) a3 13).trans_eq (by rw [← pow_mul])
  unfold fanManyN
  calc 10 * (fanManyR * (6 * fanManyR) ^ 13) ≤ 10 * (10 ^ 86 * 10 ^ 1131) := mul_le_mul_of_nonneg_left (mul_le_mul a2 a4 (by positivity) (by positivity)) (by norm_num)
    _ = 10 ^ 1218 := by rw [← pow_add, ← pow_succ']

/-- **From column to column along the shorter links.**  The robot is near to a node of column `x`; the shorter links between the columns `x` and `x + n` lie on the sides `f`.  There is a gain, or the node on the side `f` of column `x + n` is near to the start: each change of `f` on the way costs the factor `fanManyN`. -/
theorem fanMany_walk (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hT : ∃ T, ModesTour G B g e T) (hD : 0 < D) (hsum : ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j ≤ D)
    {x : ℕ} {b : Bool} {l : List V} (hl : LooksWay G B g (c b x) l) (hlD : walkWeight lo l ≤ D) (f : ℕ → Bool) : ∀ n, x + n ≤ K → (∀ j, x ≤ j → j < x + n → rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j) →
    FanChangeGain G B lo θ g e (D / 4) ∨ ∃ l', LooksWay G B g (c (f (x + n)) (x + n)) l' ∧
      walkWeight lo l' ≤ fanManyN ^ (((Finset.Ico (x + 1) (x + n + 1)).filter fun j => f (j - 1) ≠ f j).card + 1) * (D + ∑ j ∈ Finset.Ico x (x + n), fanTwoGatesMin c lo j) := by
  have N1 := fanManyN_one
  have min0 : ∀ j < K, 0 ≤ fanTwoGatesMin c lo j := fun j hj => le_min (hlo _ _ (H.side _ hj)).le (hlo _ _ (H.side _ hj)).le
  have hmin : ∀ j < K, fanTwoGatesMin c lo j ≤ D := fun j hj => (Finset.single_le_sum (f := fun j => fanTwoGatesMin c lo j) (fun j hj => min0 j (Finset.mem_range.1 hj)) (Finset.mem_range.2 hj)).trans hsum
  -- the other node of a column
  have flip : ∀ {b' y D'}, y ≤ K → D ≤ D' → ∀ l', LooksWay G B g (c b' y) l' → walkWeight lo l' ≤ D' → ∀ b'', FanChangeGain G B lo θ g e (D / 4) ∨ ∃ l'', LooksWay G B g (c b'' y) l'' ∧ walkWeight lo l'' ≤ fanManyN * D' := fun {b' y D'} hy hDD l' q1 q2 b'' => by
    by_cases hb : b'' = b'
    · subst hb; exact Or.inr ⟨l', q1, q2.trans (le_mul_of_one_le_left (by linarith) N1)⟩
    · obtain rfl : b'' = !b' := by cases b' <;> cases b'' <;> simp_all
      exact (fanMany_both H h1 h2 hlo hT (hD.trans_le hDD) (fun j hj => (hmin j hj).trans hDD) hy q1 q2).imp_left fun h => h.mono (by linarith)
  intro n
  induction n with
  | zero =>
    intro hn _
    simpa using flip hn le_rfl l hl hlD (f x)
  | succ n ih =>
    intro hn hs
    rcases ih (by omega) (fun j j1 j2 => hs j j1 (by omega)) with h | ⟨l', q1, q2⟩
    · exact Or.inl h
    set E := ((Finset.Ico (x + 1) (x + n + 1)).filter fun j => f (j - 1) ≠ f j).card with hE
    set A := D + ∑ j ∈ Finset.Ico x (x + n), fanTwoGatesMin c lo j with hA
    have s0 : 0 ≤ ∑ j ∈ Finset.Ico x (x + n), fanTwoGatesMin c lo j := Finset.sum_nonneg fun j hj => min0 j (by have := Finset.mem_Ico.1 hj; omega)
    have P1 : 1 ≤ fanManyN ^ (E + 1) := one_le_pow₀ N1
    have m0 := min0 (x + n) (by omega)
    have link : rungsSide c lo (f (x + n)) (x + n) ≤ fanTwoGatesMin c lo (x + n) := by
      have := hs (x + n) (by omega) (by omega)
      refine le_min ?_ ?_ <;> revert this <;> cases f (x + n) <;> simp
    obtain ⟨M, m1, m2, -⟩ := longRungs_glue q1 (rungs_pair (H.side (f (x + n)) (show x + n < K by omega)))
    have e1 : ∑ j ∈ Finset.Ico x (x + (n + 1)), fanTwoGatesMin c lo j = ∑ j ∈ Finset.Ico x (x + n), fanTwoGatesMin c lo j + fanTwoGatesMin c lo (x + n) := Finset.sum_Ico_succ_top (Nat.le_add_right x n) _
    have m3 : walkWeight lo M ≤ fanManyN ^ (E + 1) * (A + fanTwoGatesMin c lo (x + n)) := by
      rw [m2, rungs_pair_weight, mul_add]
      have := le_mul_of_one_le_left m0 P1
      change walkWeight lo l' + rungsSide c lo (f (x + n)) (x + n) ≤ _
      linarith
    have m4 : D ≤ fanManyN ^ (E + 1) * (A + fanTwoGatesMin c lo (x + n)) := (show D ≤ A + fanTwoGatesMin c lo (x + n) by linarith).trans (le_mul_of_one_le_left (by linarith) P1)
    have e2 : Finset.Ico (x + 1) (x + (n + 1) + 1) = insert (x + (n + 1)) (Finset.Ico (x + 1) (x + n + 1)) := by ext j; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    rw [e1, ← add_assoc D, e2, Finset.filter_insert]
    by_cases hf : f (x + (n + 1) - 1) ≠ f (x + (n + 1))
    · rw [ite_eq_left hf, Finset.card_insert_of_notMem (by simp), pow_succ' _ (E + 1), mul_assoc]
      exact flip hn m4 M m1 m3 _
    · rw [ite_eq_right hf]
      have hf := not_not.1 hf
      rw [show x + (n + 1) - 1 = x + n by omega] at hf
      rw [← hf]
      exact Or.inr ⟨M, m1, m3⟩

/-- **Both ends, the start on the left.**  `f` changes at most `m` times between the columns `x ≤ y`.  There is a gain, or both nodes of column `y` are near to the start. -/
theorem fanMany_right (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hD : 0 < D) (hsum : ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j ≤ D)
    {x y m : ℕ} (hxy : x ≤ y) (hy : y ≤ K) (b : Bool) (hT : ∃ T, ModesTour G B (c b x) e T) (f : ℕ → Bool) (hs : ∀ j, x ≤ j → j < y → rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j)
    (hm : ((Finset.Ico (x + 1) y).filter fun j => f (j - 1) ≠ f j).card ≤ m) (b' : Bool) : FanChangeGain G B lo θ (c b x) e (D / 4) ∨ ∃ l', LooksWay G B (c b x) (c b' y) l' ∧ walkWeight lo l' ≤ fanManyN ^ (m + 2) * (2 * D) := by
  have N1 := fanManyN_one
  have min0 : ∀ j < K, 0 ≤ fanTwoGatesMin c lo j := fun j hj => le_min (hlo _ _ (H.side _ hj)).le (hlo _ _ (H.side _ hj)).le
  have hmin : ∀ j < K, fanTwoGatesMin c lo j ≤ D := fun j hj => (Finset.single_le_sum (f := fun j => fanTwoGatesMin c lo j) (fun j hj => min0 j (Finset.mem_range.1 hj)) (Finset.mem_range.2 hj)).trans hsum
  -- the names behind column `y` do not matter
  let f' : ℕ → Bool := fun j => if j < y then f j else f (y - 1)
  have start : LooksWay G B (c b x) (c b x) [c b x] := ⟨rfl, rfl, List.isChain_singleton _, by simpa using H.node b (hxy.trans hy)⟩
  have hc : ((Finset.Ico (x + 1) (x + (y - x) + 1)).filter fun j => f' (j - 1) ≠ f' j).card ≤ m := by
    refine (Finset.card_le_card fun j hj => ?_).trans hm
    obtain ⟨j1, j2⟩ := Finset.mem_filter.1 hj
    have j1 := Finset.mem_Ico.1 j1
    by_cases hjy : j < y
    · refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨j1.1, hjy⟩, ?_⟩
      have e1 : f' (j - 1) = f (j - 1) := ite_eq_left (by omega)
      have e2 : f' j = f j := ite_eq_left hjy
      rwa [e1, e2] at j2
    · obtain rfl : j = y := by omega
      refine absurd ?_ j2
      have e1 : f' (j - 1) = f (j - 1) := ite_eq_left (by omega)
      have e2 : f' j = f (j - 1) := ite_eq_right (by omega)
      rw [e1, e2]
  rcases fanMany_walk H h1 h2 hlo hT hD hsum start (by simpa [walkWeight] using hD.le) f' (y - x) (by omega) (fun j j1 j2 => by
    have e1 : f' j = f j := ite_eq_left (by omega)
    rw [e1]; exact hs j j1 (by omega)) with h | ⟨l', q1, q2⟩
  · exact Or.inl h
  have s1 : ∑ j ∈ Finset.Ico x (x + (y - x)), fanTwoGatesMin c lo j ≤ D := (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.2 (by have := Finset.mem_Ico.1 hj; omega)) fun j hj _ => min0 j (Finset.mem_range.1 hj)).trans hsum
  have q3 : walkWeight lo l' ≤ fanManyN ^ (m + 1) * (2 * D) := q2.trans (mul_le_mul (pow_le_pow_right₀ N1 (by omega)) (by linarith) (add_nonneg hD.le (Finset.sum_nonneg fun j hj => min0 j (by have := Finset.mem_Ico.1 hj; omega))) (by positivity))
  rw [show x + (y - x) = y by omega] at q1
  have P1 : 1 ≤ fanManyN ^ (m + 1) := one_le_pow₀ N1
  have q4 : D ≤ fanManyN ^ (m + 1) * (2 * D) := (show D ≤ 2 * D by linarith).trans (le_mul_of_one_le_left (by linarith) P1)
  rw [pow_succ' _ (m + 1), mul_assoc]
  by_cases hb : b' = f' y
  · rw [hb]; exact Or.inr ⟨l', q1, q3.trans (le_mul_of_one_le_left (by linarith) N1)⟩
  · obtain rfl : b' = !f' y := by revert hb; cases b' <;> cases f' y <;> simp
    exact (fanMany_both H h1 h2 hlo hT (hD.trans_le q4) (fun j hj => (hmin j hj).trans q4) hy q1 q3).imp_left fun h => h.mono (by linarith)

/-- **Both ends, in any order.**  `f` names the shorter links between the columns `x` and `y` and changes at most `m` times there.  There is a gain, or a way of price at most `2 Nᵐ⁺² D` from the start to any node of column `y`. -/
theorem fanMany_ends (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hD : 0 < D) (hsum : ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j ≤ D)
    {x y m : ℕ} (hx : x ≤ K) (hy : y ≤ K) (b : Bool) (hT : ∃ T, ModesTour G B (c b x) e T) (f : ℕ → Bool) (hs : ∀ j, min x y ≤ j → j < max x y → rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j)
    (hm : ((Finset.Ico (min x y + 1) (max x y)).filter fun j => f (j - 1) ≠ f j).card ≤ m) (b' : Bool) : FanChangeGain G B lo θ (c b x) e (D / 4) ∨ ∃ l', LooksWay G B (c b x) (c b' y) l' ∧ walkWeight lo l' ≤ fanManyN ^ (m + 2) * (2 * D) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h] at hs hm
    exact fanMany_right H h1 h2 hlo hD hsum h hy b hT f hs hm b'
  · rw [min_eq_right h, max_eq_left h] at hs hm
    have e1 : K - (K - x) = x := by omega
    have e2 : K - (K - y) = y := by omega
    have t : ∀ j < K, fanTwoGatesMin (fun b j => c b (K - j)) lo j = fanTwoGatesMin c lo (K - 1 - j) := fun j hj => by
      unfold fanTwoGatesMin; rw [fanApart_turned_side c lo _ hj, fanApart_turned_side c lo _ hj]
    have hsum' : ∑ j ∈ Finset.range K, fanTwoGatesMin (fun b j => c b (K - j)) lo j ≤ D := by
      rw [Finset.sum_congr rfl fun j hj => t j (Finset.mem_range.1 hj), Finset.sum_range_reflect (fun j => fanTwoGatesMin c lo j)]; exact hsum
    have := fanMany_right (x := K - x) (y := K - y) (m := m) H.turn h1 h2 hlo hD hsum' (by omega) (Nat.sub_le _ _) b (e := e) (by simpa only [e1] using hT) (fun j => f (K - 1 - j)) (fun j j1 j2 => by
      rw [fanApart_turned_side c lo _ (by omega), fanApart_turned_side c lo _ (by omega)]; exact hs _ (by omega) (by omega)) ((Finset.card_le_card_of_injOn (fun j => K - j) (fun j hj => ?_) fun j hj j' hj' hjj => ?_).trans hm) b'
    · simpa only [e1, e2] using this
    · obtain ⟨j1, j2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
      have j1 := Finset.mem_Ico.1 j1
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 (by dsimp only; omega), fun h => j2 ?_⟩)
      dsimp only at h ⊢
      rw [show K - 1 - (j - 1) = K - j by omega, show K - 1 - j = K - j - 1 by omega]; exact h.symm
    · have := Finset.mem_Ico.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).1
      have := Finset.mem_Ico.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hj')).1
      dsimp only at hjj
      omega

/-- **The plan**, for any ladder in which the shorter side link changes sides at most `m` times between the columns `x` of the start and `y` of the other end.  Nothing is asked of the ladder outside these columns. -/
theorem fanMany_plan (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {x y : ℕ} (m : ℕ) (hx : x ≤ K) (hy : y ≤ K) (b b' : Bool) (f : ℕ → Bool)
    (hs : ∀ j, min x y ≤ j → j < max x y → rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j) (hm : ((Finset.Ico (min x y + 1) (max x y)).filter fun j => f (j - 1) ≠ f j).card ≤ m) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) (θ - 1 / 10 ^ (1218 * m + 3700)) W := by
  have hT := fanGate_tour H b b' hx hy
  obtain ⟨P, hP, hmin⟩ := chords_shortest hT hlo
  have P0 : 0 < walkWeight lo P := by
    have u1 := (hP.mem _).2 (H.node false (Nat.zero_le K))
    have u2 := (hP.mem _).2 (H.node true (Nat.zero_le K))
    have hc := hP.chain
    match P, u1, u2, hc with
    | [v], u1, u2, _ =>
      have := H.inj _ _ _ _ (Nat.zero_le K) (Nat.zero_le K) ((List.mem_singleton.1 u1).trans (List.mem_singleton.1 u2).symm)
      simp at this
    | v :: w :: P, _, _, hc =>
      obtain ⟨c1, c2⟩ := List.isChain_cons_cons.1 hc
      exact add_pos_of_pos_of_nonneg (hlo _ _ c1) (fanLadders_nonneg hlo c2)
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 10 ^ 1000 := ⟨_, rfl⟩
  have Y1 : 1 ≤ Y := by rw [hY]; exact one_le_pow₀ (by norm_num)
  set N := fanManyN ^ (m + 2) with hN
  have N1 : 1 ≤ N := one_le_pow₀ fanManyN_one
  have YN : 1 ≤ Y * N := one_le_mul_of_one_le_of_one_le Y1 N1
  -- the scale
  obtain ⟨D, hD⟩ : ∃ D, D = walkWeight lo P / (40 * (Y * N)) := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD]; positivity
  have DP : walkWeight lo P = 40 * (Y * N) * D := by rw [hD]; field_simp
  -- the constants
  have big : 10 ^ 180 * (Y * N) ≤ 10 ^ (1218 * m + 3700) := by
    have a1 : N ≤ 10 ^ (1218 * (m + 2)) := by rw [hN, pow_mul]; exact pow_le_pow_left₀ (by linarith [fanManyN_one]) fanManyN_le _
    calc 10 ^ 180 * (Y * N) ≤ 10 ^ 180 * (10 ^ 1000 * 10 ^ (1218 * (m + 2))) := by rw [hY]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a1 (by positivity)) (by positivity)
      _ = 10 ^ (180 + (1000 + 1218 * (m + 2))) := by rw [← pow_add, ← pow_add]
      _ ≤ 10 ^ (1218 * m + 3700) := pow_le_pow_right₀ (by norm_num) (by omega)
  have key := fanEnds_closed H h1 h2 hlo b hx
  rw [← hY] at key
  clear hY
  have small : ∀ X, 0 < X → X ≤ 10 ^ 180 * (Y * N) → (1 : ℝ) / 10 ^ (1218 * m + 3700) ≤ 1 / X := fun X hX h => one_div_le_one_div_of_le hX (h.trans big)
  by_cases hS : ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j ≤ D
  · rcases fanMany_ends H h1 h2 hlo D0 hS hx hy b hT f hs hm b' with h | ⟨l, l1, l2⟩
    · refine fanWays_mono hlo (sub_le_sub_left (small _ (by positivity) ?_) θ) (fanWays_of_gain (C := 160 * (Y * N)) h2 (by linarith) hlo (by linarith) hP (γ := D / 4) (by rw [DP]; linarith) h)
      norm_num; linarith
    · refine fanWays_mono hlo (sub_le_sub_left ?_ θ) (fanEnds_near h2 (by positivity) hlo key l1 fun Q hQ => l2.trans ?_)
      · rw [div_div]
        refine small _ (by positivity) ?_
        have := le_mul_of_one_le_right (zero_le_one.trans Y1) N1
        norm_num; linarith
      · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hmin Q hQ) (by positivity))
        rw [DP, ← hN]; field_simp; norm_num
  · refine fanWays_mono hlo (sub_le_sub_left (small _ (by positivity) ?_) θ) (fanWays_of_gain (C := 40 * (Y * N) * (3 * 10 ^ 175)) h2 (by linarith) hlo (by norm_num; linarith) hP (γ := (∑ j ∈ Finset.range K, fanTwoGatesMin c lo j) / (3 * 10 ^ 175)) ?_ (fanSides_gain H h1 h2 hlo (H.node b hx) (H.node b' hy)))
    · norm_num; linarith
    · rw [DP, mul_assoc _ (3 * 10 ^ 175 : ℝ), mul_div_cancel₀ _ (by positivity)]
      exact mul_le_mul_of_nonneg_left (not_le.1 hS).le (by positivity)

end Ends

section Ratio

variable {I : Instance} {K : ℕ}

/-- **At most `m` changes between `s` and `t`, any number elsewhere**: the ratio is at most `min(ϑ, 2) - 10^-(1218 m + 3700)`.  The columns of `s` and `t` are `x` and `y`; `f` names the shorter side link of each gap between them and changes at most `m` times there.
Nothing is asked of the rungs, the long links, the gaps before and behind these columns, or the sides of `s` and `t`.  The constant falls with `m`. -/
theorem fanMany_ratio {c : Bool → ℕ → Fin I.known.n} (H : RungsLadder I.known.G Finset.univ K c) {x y : ℕ} (m : ℕ) (hx : x ≤ K) (hy : y ≤ K) (b b' : Bool) (hg : I.known.s = c b x) (he : I.known.t = c b' y) (f : ℕ → Bool)
    (hs : ∀ j, min x y ≤ j → j < max x y → rungsSide c I.known.lo (f j) j ≤ rungsSide c I.known.lo (!f j) j) (hm : ((Finset.Ico (min x y + 1) (max x y)).filter fun j => f (j - 1) ≠ f j).card ≤ m)
    (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 10 ^ (1218 * m + 3700))) I ≤ min I.known.vartheta 2 - 1 / 10 ^ (1218 * m + 3700) := by
  have h3 : (1 : ℝ) / 10 ^ (1218 * m + 3700) < 1 := by
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ (by norm_num) (by omega)
  refine fanManyGates_rule h2 h3 ?_
  rw [hg, he]
  exact fanMany_plan H h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) m hx hy b b' f hs hm

/-- **Item (1) in full: no change between `s` and `t`.**  In the gaps between the columns of `s` and `t` the links on one side `a` are the shorter ones.  `s` and `t` lie on any sides, with any rungs, and any number of changes lies elsewhere.  The ratio is at most `min(ϑ, 2) - 10⁻³⁷⁰⁰`. -/
theorem fanMany_ratio_run {c : Bool → ℕ → Fin I.known.n} (H : RungsLadder I.known.G Finset.univ K c) {x y : ℕ} (hx : x ≤ K) (hy : y ≤ K) (a b b' : Bool) (hg : I.known.s = c b x) (he : I.known.t = c b' y)
    (hs : ∀ j, min x y ≤ j → j < max x y → rungsSide c I.known.lo a j ≤ rungsSide c I.known.lo (!a) j) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / 10 ^ 3700)) I ≤ min I.known.vartheta 2 - 1 / 10 ^ 3700 := by
  have := fanMany_ratio H 0 hx hy b b' hg he (fun _ => a) hs (by simp) h1 h2
  rwa [show 1218 * 0 + 3700 = 3700 from rfl] at this

/-- **The instances of item (1)**: `n` gaps, any rungs `r > 0` and any side links `α`, `β > 0`; `s` and `t` are any two different nodes, on any sides, such that in the gaps between their columns the links on one side `a` are the shorter ones. -/
theorem fanMany_example {n : ℕ} {r α β : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hα : ∀ j, 0 < α j) (hβ : ∀ j, 0 < β j) {θ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (a b b' : Bool) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) (hne : (b, x) ≠ (b', y))
    (h0 : ∀ j, min x y ≤ j → j < max x y → if a = true then β j ≤ α j else α j ≤ β j) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = α j) ∧ I.s = c b x ∧ I.t = c b' y ∧
      ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 10 ^ 3700)) J ≤ min θ 2 - 1 / 10 ^ 3700 := by
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) hr hα hβ (by linarith : 1 ≤ θ) hx hy hne
  refine ⟨I, c, H, hv, e1, e2, e3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have := fanMany_ratio_run (I := ⟨_, w, h'⟩) H hx hy a b b' g1 g2 (fun j j1 j2 => by
    change rungsSide c I'.lo a j ≤ rungsSide c I'.lo (!a) j
    have hjn : j < n := j2.trans_le (max_le hx hy)
    have h3 := h0 j j1 j2
    cases a
    · rw [Bool.not_false, e2 j hjn, e3 j hjn]; simpa using h3
    · rw [Bool.not_true, e2 j hjn, e3 j hjn]; simpa using h3) (h1.trans hv.ge) (hv.le.trans h2)
  rwa [hv] at this

end Ratio

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanMany
