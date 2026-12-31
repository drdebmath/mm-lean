module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesOpposite

@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders with even side links, rungs of any length, `s` and `t` in any two columns

Hub task #7557, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and
Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  Items (1) and (2) of the task are proved for a class of ladders, not for all ladders.

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; `K` is arbitrary.  It has **`Λ`-even side links** (`LongRungsEven`) if there are numbers `μ j ≥ 0`, one for each gap, such that `μ j` is at most
the lower ends of the side links in gap `j` and in the gaps next to it, and the lower ends of all side links add up to at most `Λ ∑ μ j`.  Nothing is asked of the rungs.

1. **A plan with ratio `ϑ - c(ϑ, Λ)`** (`LongRungsEven.plan`), `c(ϑ, Λ) = (ϑ - 1)³/(64 ϑ² (ϑ + 2) (5 ϑ - 1) Λ) > 0`, for every `ϑ > 1`, every number of rungs, rungs of any length (long, short or mixed),
   and `s`, `t` in **any** two columns.  `c` does not depend on `K` or on the rungs; it depends on `Λ` and tends to `0` as `Λ` grows.
2. One algorithm for each `Λ`, `longRungsRule Λ`, has this ratio on all these ladders (`longRungsRule_ladder`), at most `min(ϑ, 2) - 1/(31104 Λ)` for `5/3 ≤ ϑ ≤ 2` (`longRungsRule_gain`), and at most `ϑ` on
   every instance (`longRungsRule_solves`).
3. If all side links have lower ends in `[v, ρ v]`, then `Λ = 2ρ` (`longRungs_even_of_sides`).  So the **uniform ladder with all intervals `[1, ϑ]` is covered for every number of rungs**, with `Λ = 2` and the
   ratio `min(ϑ, 2) - 1/62208` (`longRungs_uniform_ratio`, `v = 1`); the same with rungs `[v, ϑ v]` for any `v > 0`.

The constants are not optimised.

## Proof

*The two walks.*  Let `P` be a walk of least **lower** weight; it uses every link at most twice.  Let `Z` be any offline walk, `n` and `k` the numbers of uses of a link, `l` its lower end and `x` its true weight.
Since `P` is at most as long as `Z` for the lower ends, `ϑ w(Z) - w(P)` is at least the sum over all links of `ϑ k (x - l) + n (ϑ l - x)`.  No term is negative, and a link that **both** walks use gives at least
`(ϑ - 1) l` (`longRungs_term_shared`).  This needs no order of the walks and no potential.

*Which links are shared.*  Suppose `P` and `Z` share no side link of gap `j`.  Then each uses one side of it only, and not the same.  If they share no side link of the gap before it either, or if there is none,
both use the rung between (`longRungs_rung`, by a cut; it holds for walks between any two nodes, so `s` and `t` may be anywhere).  The same holds on the right.  So gap `j` or a gap next to it gives a gain in proportion to `μ j`, or a
rung next to it does, unless both its rungs are short against `μ j`.

*Two short rungs.*  Before `P` uses a side link there whose other side it never uses, the robot looks across the rung and takes the cheaper side (`longRungs_look`, `longRungs_replace`).  If `Z` uses the other side, this gains
half of `(ϑ - 1) μ j` (`longRungs_look_other`).  There `P` is compared with the walk `Z` in which dear side links are exchanged for the other side.  `longRungs_gain` adds everything up.

*The size of the optimum.*  If some rung has a lower end of at most `D ∑ μ j`, `D = 8ϑΛ/(ϑ - 1)`, the optimum is at most a multiple of `∑ μ j`, so the gain is a fixed part of it.  Otherwise all rungs are very long: the robot
walks along one side, sees all rungs, and then uses the cheapest one (`longRungs_through`); an offline walk needs a rung as well, and two if `s` and `t` lie on the same side (`longRungs_rungs`).

*The open difficulty of #7542* (columns that the robot's plan crosses three times) does not arise for these ladders: there both sides of the gap are used, so one of them is shared.

## Numerical search (evidence only, about 24 CPU-minutes, not part of any proof)

The safe rule of the task: keep `G` = paid + rest of the plan, hidden links at `ϑ` times their lower ends, and plan again only if some other plan has a smaller `G`.  As revealed weights are at most `ϑ` times the lower ends, `G` never rises;
the rule is replanning with `σ = ϑ`, with ties for the old plan.  Hill climbing over rungs with lower ends in `{1, 1.5, 2, 3, 4, 6}`, true weights at the ends of the intervals, `s` and `t` in opposite end columns, against the exact
optimum by exhaustive shortest path.  Worst ratios for 2, 3, 4, 5, 6 columns:

| side links, lower ends | `ϑ = 5/3` | `ϑ = 2` |
|---|---|---|
| all `1` | `1.286, 1.385, 1.353, 1.413, 1.402` | `1.417, 1.571, 1.556, 1.600, 1.586` |
| in `{1/4, 1/2, 3/4, 1}` | `1.316, 1.424, 1.437, 1.444, 1.409` | `1.469, 1.636, 1.607, 1.600, 1.571` |

So no steady trend after 5 columns was seen in the gain (the values for 2, 3, 4, 5, 6 columns).  These are lower bounds of the worst ratio (for 6 columns only about half a million evaluations each).  Total ratios were compared, not the prices column by column.
Potentials between robot and offline states were not searched for: the proof above does not use them.

## Status

| source | Lean | status |
|---|---|---|
| (none) two online plans one after the other; a fixed walk with an online choice at each step, any graph | `longRungs_then`, `longRungs_swap` | PROVED (hypotheses: the parts are online and fit together; a local plan for each link) |
| (none) look across, then take the cheaper of two parallel links | `longRungs_look`, `longRungs_replace` | PROVED (hypotheses: the four links exist; the two rungs are at most `d`) |
| (none) rungs that a walk through all nodes uses | `longRungs_rung`, `longRungs_rungs` | PROVED (hypotheses: `RungsLadder`, a walk through all nodes; for the first, an unused side in each gap next to the rung) |
| (none) gain of the plan against every offline walk | `longRungs_gain` | PROVED (hypotheses: `RungsLadder`, `θ > 1`, lower ends `> 0`, `μ` as above, `P` a walk of least lower weight) |
| (none) ratio `θ - c(θ, Λ)`, `s` and `t` in any two columns | `LongRungsEven.plan` | PROVED (hypotheses: `LongRungsEven` with `Λ ≥ 1`, `θ > 1`, lower ends `> 0`, `s` and `t` in the ladder) |
| (none) the same as a ratio of `longRungsRule Λ` | `longRungsRule_ladder` | PROVED (hypotheses: `LongRungsEven`, `Λ ≥ 1`, `ϑ > 1`) |
| (none) ratio at most `min(ϑ, 2) - 1/(31104 Λ)` | `longRungsRule_gain` | PROVED (hypotheses: `LongRungsEven`, `Λ ≥ 1`, `5/3 ≤ ϑ ≤ 2`) |
| [Gehnen2025Graph] Thm 5 p. 9 (ratio `ϑ`), for the rule `longRungsRule Λ` | `longRungsRule_solves` | PROVED (hypothesis: `Λ ≥ 1`; every instance) |
| (none) side links of similar length are even | `longRungs_even_of_sides` | PROVED (hypotheses: `RungsLadder`, all side lower ends in `[v, ρ v]`, `v ≥ 0`) |
| (none) uniform ladders, every number of rungs | `longRungs_uniform`, `longRungs_uniform_ratio` | PROVED (hypotheses: `K ≥ 1`, `θ ≥ 1`, `v > 0`; for the ratio `5/3 ≤ θ ≤ 2`; `s` and `t` in opposite end columns) |
| (none) **all** ladders, a gain that depends on `ϑ` only (items (1) and (2) in full) | none | NOT STATED: open |
| (none) ladders that force `min(ϑ, 2)` (item (3)) | none | NOT STATED: none found |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* Families of ladders whose side links are not `Λ`-even for one `Λ`.  Two shapes remain.  (a) Most of the side weight lies opposite much shorter side links: one walk uses the long side, the other the short side and the
  rungs, and they share only short links.  (b) A gap between much smaller gaps, with long rungs beside it: a walk that crosses the small gap three times need not use the rung.  In both the shared links are short against the optimum.
* Randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesLongRungs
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

/-! ## A fixed walk with a local choice at some links, in any graph -/

section Swap

variable {V : Type} {G : SimpleGraph V} {B : Finset V}

/-- **Two online plans one after the other** are an online plan. -/
theorem longRungs_then {p : V} {W T : (Sym2 V → ℝ) → List V} (hW : ModesOnline W) (hT : ModesOnline T) (hl : ∀ w, (W w).getLast? = some p)
    (hh : ∀ w, (T w).head? = some p) : ModesOnline fun w => (W w).dropLast ++ T w := by
  have pre : ∀ w, W w <+: (W w).dropLast ++ T w := fun w => by
    obtain ⟨A, T', h1, -, h3⟩ := looks_glue (hl w) (hh w)
    rw [h3]; nth_rw 1 [h1]; exact ⟨T', by simp⟩
  intro w w'
  rcases hW w w' with h1 | ⟨q, E, h1, h2, h3, h4⟩
  · rcases hT w w' with h5 | ⟨q, E, h5, h6, ⟨x, hx, hxE⟩, h7⟩
    · left; simp only [h1, h5]
    · right
      refine ⟨(W w).dropLast ++ q, E, (List.prefix_append_right_inj _).2 h5, ?_, ⟨x, List.mem_append_right _ hx, hxE⟩, h7⟩
      show _ <+: (W w').dropLast ++ T w'
      rw [h1]; exact (List.prefix_append_right_inj _).2 h6
  · exact Or.inr ⟨q, E, h1.trans (pre w), h2.trans (pre w'), h3, h4⟩

/-- **Every step of a fixed walk is replaced by a short online plan** between the same two nodes.  If the plan for the link `uv` costs at most `g w uv`, the whole costs at most the
`g w`-weight of the fixed walk. -/
theorem longRungs_swap {Ok : (Sym2 V → ℝ) → Prop} {g : (Sym2 V → ℝ) → Sym2 V → ℝ}
    (h : ∀ u v, BranchLink G B u v → ∃ S, ModesOnline S ∧ (∀ w, LooksWay G B u v (S w)) ∧ ∀ w, Ok w → walkWeight w (S w) ≤ g w s(u, v)) (y : V) : ∀ (l : List V) (x : V),
    x ∈ B → (x :: l).getLast? = some y → (x :: l).IsChain (BranchLink G B) → ∃ W, ModesOnline W ∧ (∀ w, LooksWay G B x y (W w)) ∧ (∀ w, ∀ v ∈ x :: l, v ∈ W w) ∧
      ∀ w, Ok w → walkWeight w (W w) ≤ walkWeight (g w) (x :: l)
  | [], x, hx, hy, _ => by
    obtain rfl : x = y := by simpa using hy
    exact ⟨fun _ => [x], modes_online_const _, fun _ => ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact hx⟩, fun _ v hv => hv,
      fun _ _ => by simp [walkWeight]⟩
  | b :: l, x, hx, hy, hc => by
    have hc := List.isChain_cons_cons.1 hc
    rw [List.getLast?_cons_cons] at hy
    obtain ⟨W, h1, h2, h3, h4⟩ := longRungs_swap h y l b hc.1.2.2 hy hc.2
    obtain ⟨S, k1, k2, k3⟩ := h x b hc.1
    refine ⟨_, longRungs_then k1 h1 (fun w => (k2 w).last) fun w => (h2 w).head, fun w => (k2 w).glue (h2 w), fun w v hv => ?_, fun w hw => ?_⟩
    · rw [looks_glue_mem (k2 w).last (h2 w).head]
      rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inl (List.mem_of_mem_head? (k2 w).head)
      · exact Or.inr (h3 w v hv)
    · rw [looks_glue_weight w (k2 w).last (h2 w).head]
      have e : walkWeight (g w) (x :: b :: l) = g w s(x, b) + walkWeight (g w) (b :: l) := by simp only [walkWeight]
      rw [e]
      exact add_le_add (k3 w hw) (h4 w hw)

/-- **Look along a way, then take the cheaper of two links.**  The way `A` leads from `u` to `u'`, the way `A'` from `v` to `v'`; the price is the cheaper one of `uv` and `u'v'` and twice the length of the ways. -/
theorem longRungs_look_ways [DecidableEq V] {u v u' v' : V} {A A' : List V} (h : BranchLink G B u v) (h2 : BranchLink G B u' v') (hA : LooksWay G B u u' A) (hA' : LooksWay G B v v' A') :
    ∃ S, ModesOnline S ∧ (∀ w, LooksWay G B u v (S w)) ∧ ∀ w, ∀ d, walkWeight w A ≤ d → walkWeight w A' ≤ d → walkWeight w (S w) ≤ min (w s(u, v)) (w s(u', v')) + 2 * d := by
  refine looks_step hA (fun _ => 0) (Good := fun w l => ∀ d, walkWeight w A ≤ d → walkWeight w A' ≤ d → walkWeight w l ≤ min (w s(u, v)) (w s(u', v')) + 2 * d) fun ν => ?_
  have e : ∀ w : Sym2 V → ℝ, chordsSeen A (fun _ => 0) w = ν → ν s(u', v') = w s(u', v') ∧ ν s(u, v) = w s(u, v) := fun w hw => by
    rw [← hw]; exact ⟨looks_seen (List.mem_of_mem_getLast? hA.last) (by simp), looks_seen (List.mem_of_mem_head? hA.head) (by simp)⟩
  by_cases hν : ν s(u', v') ≤ ν s(u, v)
  · have t := (rungs_pair h2).glue (ladders_reverse hA')
    refine ⟨fun _ => _, modes_online_const _, fun _ => t, fun w hw d d1 d2 => ?_⟩
    rw [(e w hw).1, (e w hw).2] at hν
    rw [min_eq_right hν, looks_glue_weight w hA.last t.head, looks_glue_weight w (rungs_pair h2).last (ladders_reverse hA').head, rungs_pair_weight, looks_reverse]
    linarith
  · have t := (ladders_reverse hA).glue (rungs_pair h)
    refine ⟨fun _ => _, modes_online_const _, fun _ => t, fun w hw d d1 d2 => ?_⟩
    rw [(e w hw).1, (e w hw).2] at hν
    rw [min_eq_left (not_le.1 hν).le, looks_glue_weight w hA.last t.head, looks_glue_weight w (ladders_reverse hA).last (rungs_pair h).head, rungs_pair_weight, looks_reverse]
    linarith

/-- **Look across, then take the cheaper of two parallel links.**  `u u'` and `v v'` are short links; the price is the cheaper one of `uv` and `u'v'` and twice the short length.  (`longRungs_look_ways` for ways of one link.) -/
theorem longRungs_look [DecidableEq V] {u v u' v' : V} (h : BranchLink G B u v) (h1 : BranchLink G B u u') (h2 : BranchLink G B u' v') (h3 : BranchLink G B v' v) :
    ∃ S, ModesOnline S ∧ (∀ w, LooksWay G B u v (S w)) ∧ ∀ w, ∀ d, w s(u, u') ≤ d → w s(v', v) ≤ d → walkWeight w (S w) ≤ min (w s(u, v)) (w s(u', v')) + 2 * d := by
  obtain ⟨S, s1, s2, s3⟩ := longRungs_look_ways h h2 (rungs_pair h1) (rungs_pair (looks_symm h3))
  exact ⟨S, s1, s2, fun w d d1 d2 => s3 w d (by rw [rungs_pair_weight]; exact d1) (by rw [rungs_pair_weight, Sym2.eq_swap]; exact d2)⟩

/-- Two ways one after the other; the new way does not depend on the weights. -/
theorem longRungs_glue {x y z : V} {l T : List V} (h1 : LooksWay G B x y l) (h2 : LooksWay G B y z T) :
    ∃ M, LooksWay G B x z M ∧ (∀ w, walkWeight w M = walkWeight w l + walkWeight w T) ∧ ∀ v, v ∈ M ↔ v ∈ l ∨ v ∈ T :=
  ⟨_, h1.glue h2, fun w => looks_glue_weight w h1.last h2.head, looks_glue_mem h1.last h2.head⟩

end Swap

/-! ## Ladders: which links a walk through all nodes uses -/

section Ladder

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V}

/-- A weight for every link, given by its number. -/
theorem longRungs_extend (H : RungsLadder G B K c) (F : Option Bool × ℕ → ℝ) : ∃ g : Sym2 V → ℝ, ∀ x ∈ oppositeLinks K, g (oppositeEdge c x) = F x := by
  classical
  refine ⟨fun E => if h : ∃ x ∈ oppositeLinks K, oppositeEdge c x = E then F h.choose else 0, fun x hx => ?_⟩
  have h : ∃ y ∈ oppositeLinks K, oppositeEdge c y = oppositeEdge c x := ⟨x, hx, rfl⟩
  simp only [dite_eq_left h]
  rw [opposite_edge_inj H (Finset.mem_coe.2 h.choose_spec.1) (Finset.mem_coe.2 hx) h.choose_spec.2]

variable [DecidableEq V] {g e : V} {P Z : List V}

/-- How often the walk `P` uses the link with the number `x`. -/
def longRungsUse (c : Bool → ℕ → V) (P : List V) (x : Option Bool × ℕ) : ℕ := modesUse (oppositeEdge c x) P

/-- **A cut that a walk through all nodes does not use is trivial**; the walk may start and end anywhere. -/
theorem longRungs_cut (H : RungsLadder G B K c) (Q : Bool → ℕ → Prop) (hP : ModesTour G B g e P) (h0 : ∀ x ∈ oppositeCut K Q, longRungsUse c P x = 0) {a b : Bool} {i k : ℕ}
    (hi : i ≤ K) (hk : k ≤ K) : Q a i ↔ Q b k := by
  obtain ⟨hh, hl, hc, hm⟩ := hP
  cases P with
  | nil => simp at hh
  | cons x l =>
    have h := ladders_side (opposite_cut H Q) l x hc (fun E hE => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hE
      exact h0 y hy)
    have h1 := h (c a i) ((hm _).2 (H.node a hi))
    have h2 := h (c b k) ((hm _).2 (H.node b hk))
    rw [opposite_set H hi] at h1
    rw [opposite_set H hk] at h2
    exact h1.symm.trans h2

/-- Every gap is crossed. -/
theorem longRungs_gap (H : RungsLadder G B K c) (hP : ModesTour G B g e P) {j : ℕ} (hj : j < K) : ∃ a, longRungsUse c P (some a, j) ≠ 0 := by
  by_contra h
  push Not at h
  have := longRungs_cut H (fun _ k => k ≤ j) hP (fun x hx => by
    obtain ⟨x, i⟩ := x
    have h1 := (opposite_mem_cut.1 hx).2
    rcases x with _ | a
    · exact absurd Iff.rfl h1
    · simp only [oppositeTail, oppositeHead] at h1
      obtain rfl : i = j := by omega
      exact h a) (a := false) (b := false) (i := j) (k := j + 1) hj.le hj
  omega

/-- **The rung between two gaps that are crossed on one side only is used**, whichever sides these are; the same at the two ends of the ladder. -/
theorem longRungs_rung (H : RungsLadder G B K c) (hP : ModesTour G B g e P) {j : ℕ} (hj : j ≤ K) (hl : ∀ i, i + 1 = j → ∃ q, longRungsUse c P (some q, i) = 0)
    (hr : j < K → ∃ r, longRungsUse c P (some r, j) = 0) : longRungsUse c P (none, j) ≠ 0 := by
  intro h0
  obtain ⟨q, hq⟩ : ∃ q, ∀ i, i + 1 = j → longRungsUse c P (some q, i) = 0 := by
    cases j with
    | zero => exact ⟨false, fun i hi => by omega⟩
    | succ j => obtain ⟨q, hq⟩ := hl j rfl; exact ⟨q, fun i hi => by rw [show i = j by omega]; exact hq⟩
  obtain ⟨r, hr⟩ : ∃ r, j < K → longRungsUse c P (some r, j) = 0 := by
    by_cases h : j < K
    · obtain ⟨r, hr⟩ := hr h; exact ⟨r, fun _ => hr⟩
    · exact ⟨false, fun h' => absurd h' h⟩
  by_cases hqr : q = r
  · subst hqr
    have := longRungs_cut H (fun f k => f = q ∧ k = j) hP (fun x hx => by
      obtain ⟨x, i⟩ := x
      obtain ⟨h1, h2⟩ := opposite_mem_cut.1 hx
      rw [opposite_links] at h1
      rcases x with _ | f
      · simp only [oppositeTail, oppositeHead] at h2
        obtain rfl : i = j := by by_contra hc; exact h2 (by simp [hc])
        exact h0
      · simp only [oppositeTail, oppositeHead] at h2
        have hf : f = q := by by_contra hc; exact h2 (by simp [hc])
        subst hf
        have h3 : i = j ∨ i + 1 = j := by by_contra hc; push Not at hc; exact h2 (by simp [hc.1, hc.2])
        rcases h3 with rfl | h3
        · exact hr (by simpa using h1.2)
        · exact hq i h3) (a := q) (b := !q) (i := j) (k := j) hj hj
    simp at this
  · have := longRungs_cut H (fun f k => k < j ∨ f = r ∧ k = j) hP (fun x hx => by
      obtain ⟨x, i⟩ := x
      obtain ⟨h1, h2⟩ := opposite_mem_cut.1 hx
      rw [opposite_links] at h1
      rcases x with _ | f
      · simp only [oppositeTail, oppositeHead] at h2
        obtain rfl : i = j := by by_contra hc; exact h2 (by simp [hc])
        exact h0
      · simp only [oppositeTail, oppositeHead] at h2
        by_cases hf : f = r
        · subst hf
          obtain rfl : i = j := by
            by_contra hc
            refine h2 ?_
            simp only [true_and]
            omega
          exact hr (by simpa using h1.2)
        · have hf' : f = q := by revert hf hqr; cases f <;> cases q <;> cases r <;> simp
          subst hf'
          refine hq i ?_
          by_contra hc
          refine h2 ?_
          simp only [hf, false_and, or_false]
          omega) (a := r) (b := !r) (i := j) (k := j) hj hj
    simp at this

/-- **Rungs that a walk through all nodes needs**: one, and two if it starts and ends on the same side. -/
theorem longRungs_rungs (H : RungsLadder G B K c) {a b : Bool} {k l : ℕ} (hk : k ≤ K) (hl : l ≤ K) (hP : ModesTour G B (c a k) (c b l) P) :
    (if b = a then 2 else 1) ≤ ∑ i ∈ Finset.range (K + 1), longRungsUse c P (none, i) := by
  have hcut : oppositeCut K (fun f _ => f = a) = (Finset.range (K + 1)).image fun i => ((none : Option Bool), i) := by
    ext ⟨x, i⟩
    rw [opposite_mem_cut, opposite_links, Finset.mem_image]
    rcases x with _ | f
    · cases a <;> simp [oppositeTail, oppositeHead]
    · simp [oppositeTail, oppositeHead]
  have hsum : ∑ x ∈ oppositeCut K (fun f _ => f = a), longRungsUse c P x = ∑ i ∈ Finset.range (K + 1), longRungsUse c P (none, i) := by
    rw [hcut, Finset.sum_image fun i _ j _ h => (Prod.ext_iff.1 h).2]
  have h1 : ∑ i ∈ Finset.range (K + 1), longRungsUse c P (none, i) ≠ 0 := fun h => by
    rw [← hsum] at h
    have := longRungs_cut H (fun f _ => f = a) hP (fun x hx => Finset.sum_eq_zero_iff.1 h x hx) (a := a) (b := !a) hk hk
    simp at this
  by_cases hab : b = a
  · rw [ite_eq_left hab]
    subst hab
    have h2 : (∑ i ∈ Finset.range (K + 1), longRungsUse c P (none, i)) % 2 = 0 := by
      rw [← hsum]
      obtain ⟨hh, hla, hc, -⟩ := hP
      cases P with
      | nil => simp at hh
      | cons x t =>
        obtain rfl : x = c b k := by simpa using hh
        have h := ladders_parity (opposite_cut H fun f _ => f = b) (c b l) t _ hla hc
        rw [Finset.sum_image (s := oppositeCut K _) ((opposite_edge_inj H).mono fun x hx => Finset.mem_coe.2 (opposite_mem_cut.1 (Finset.mem_coe.1 hx)).1), opposite_set H hk, opposite_set H hl] at h
        exact h.2 Iff.rfl
    omega
  · rw [ite_eq_right hab]; omega

/-- The price of a walk, link by link. -/
theorem longRungs_weight (H : RungsLadder G B K c) (w : Sym2 V → ℝ) (hP : ModesTour G B g e P) : walkWeight w P =
    ∑ i ∈ Finset.range (K + 1), (longRungsUse c P (none, i) : ℝ) * rungsRung c w i +
      ∑ i ∈ Finset.range K, ((longRungsUse c P (some false, i) : ℝ) * rungsSide c w false i + (longRungsUse c P (some true, i) : ℝ) * rungsSide c w true i) := by
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
  exact opposite_weight H hP.chain

/-! ### The price of a side link with a look across the rung -/

open Classical in
/-- The price of the side link of gap `j` on the side `a`: with a look (`S a j`) the cheaper side and `2 d j`, otherwise its weight. -/
noncomputable def longRungsCost (S : Bool → ℕ → Prop) (d : ℕ → ℝ) (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (a : Bool) (j : ℕ) : ℝ :=
  if S a j then min (rungsSide c w a j) (rungsSide c w (!a) j) + 2 * d j else rungsSide c w a j

/-- **A fixed walk with looks at the links `S`.** -/
theorem longRungs_replace (H : RungsLadder G B K c) {Ok : (Sym2 V → ℝ) → Prop} {S : Bool → ℕ → Prop} {d : ℕ → ℝ}
    (hS : ∀ w, Ok w → ∀ a j, j < K → S a j → rungsRung c w j ≤ d j ∧ rungsRung c w (j + 1) ≤ d j) (hP : ModesTour G B g e P) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B g e (W w)) ∧ ∀ w, Ok w → walkWeight w (W w) ≤ ∑ i ∈ Finset.range (K + 1), (longRungsUse c P (none, i) : ℝ) * rungsRung c w i +
      ∑ i ∈ Finset.range K, ((longRungsUse c P (some false, i) : ℝ) * longRungsCost S d c w false i + (longRungsUse c P (some true, i) : ℝ) * longRungsCost S d c w true i) := by
  choose p hp using fun w : Sym2 V → ℝ => longRungs_extend H fun x => match x.1 with
    | none => rungsRung c w x.2
    | some a => longRungsCost S d c w a x.2
  have hloc : ∀ u v, BranchLink G B u v → ∃ T, ModesOnline T ∧ (∀ w, LooksWay G B u v (T w)) ∧ ∀ w, Ok w → walkWeight w (T w) ≤ p w s(u, v) := by
    intro u v huv
    obtain ⟨⟨x, j⟩, hx, hor⟩ := opposite_edge_exists H huv
    have hE : s(u, v) = oppositeEdge c (x, j) := by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    have plain : (∀ w, p w (oppositeEdge c (x, j)) = w (oppositeEdge c (x, j))) → ∃ T, ModesOnline T ∧ (∀ w, LooksWay G B u v (T w)) ∧ ∀ w, Ok w → walkWeight w (T w) ≤ p w s(u, v) := fun h =>
      ⟨fun _ => [u, v], modes_online_const _, fun _ => rungs_pair huv, fun w _ => by rw [rungs_pair_weight, hE, h w]⟩
    rcases x with _ | a
    · exact plain fun w => hp w _ hx
    · have hj : j < K := by simpa using (opposite_links.1 hx).2
      by_cases hs : S a j
      · have hpr : ∀ w, p w s(u, v) = min (rungsSide c w a j) (rungsSide c w (!a) j) + 2 * d j := fun w => by
          rw [hE, hp w _ hx]
          simp only [longRungsCost]
          exact ite_eq_left hs
        have r1 := H.rung a hj.le
        have r2 := H.rung a (show j + 1 ≤ K from hj)
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨T, t1, t2, t3⟩ := longRungs_look huv r1 (H.side (!a) hj) (looks_symm r2)
          refine ⟨T, t1, t2, fun w hw => ?_⟩
          have h := t3 w (d j) ((rungs_rung w a j).le.trans (hS w hw a j hj hs).1) (by rw [Sym2.eq_swap]; exact (rungs_rung w a (j + 1)).le.trans (hS w hw a j hj hs).2)
          rw [hpr w]
          exact h
        · obtain ⟨T, t1, t2, t3⟩ := longRungs_look huv r2 (looks_symm (H.side (!a) hj)) (looks_symm r1)
          refine ⟨T, t1, t2, fun w hw => ?_⟩
          have h := t3 w (d j) ((rungs_rung w a (j + 1)).le.trans (hS w hw a j hj hs).2) (by rw [Sym2.eq_swap]; exact (rungs_rung w a j).le.trans (hS w hw a j hj hs).1)
          rw [hpr w]
          refine h.trans (le_of_eq ?_)
          unfold rungsSide
          rw [Sym2.eq_swap (a := c (!a) (j + 1))]
          simp only [oppositeTail, oppositeHead]
          rw [Sym2.eq_swap (a := c a (j + 1))]
      · refine plain fun w => ?_
        rw [hp w _ hx]
        simp only [longRungsCost]
        exact ite_eq_right hs
  have hP' := hP
  obtain ⟨hh, hl, hc, hm⟩ := hP
  cases P with
  | nil => simp at hh
  | cons x l =>
    obtain rfl : x = g := by simpa using hh
    obtain ⟨W, k1, k2, k3, k4⟩ := longRungs_swap hloc e l x ((hm x).1 (by simp)) hl hc
    refine ⟨W, k1, fun w => (k2 w).tour fun v hv => k3 w v ((hm v).2 hv), fun w hw => (k4 w hw).trans (le_of_eq ?_)⟩
    rw [longRungs_weight H (p w) hP']
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i hi => ?_)
    · exact congrArg _ (hp w (none, i) (opposite_links.2 ⟨Nat.lt_succ_iff.1 (Finset.mem_range.1 hi), Or.inl rfl⟩))
    · have hi := Finset.mem_range.1 hi
      exact congrArg₂ (· + ·) (congrArg _ (hp w (some false, i) (opposite_links.2 ⟨hi.le, Or.inr hi⟩))) (congrArg _ (hp w (some true, i) (opposite_links.2 ⟨hi.le, Or.inr hi⟩)))

end Ladder

/-! ## The gain, link by link -/

section Count

/-- A link never loses. -/
theorem longRungs_term_nonneg {θ k n l x h : ℝ} (hθ : 1 ≤ θ) (hk : 0 ≤ k) (hn : 0 ≤ n) (h1 : h ≤ l) (h2 : l ≤ x) (h3 : x ≤ θ * l) : 0 ≤ θ * (k * (x - h)) + n * (θ * l - x) :=
  add_nonneg (mul_nonneg (by linarith) (mul_nonneg hk (by linarith))) (mul_nonneg hn (by linarith))

/-- **A link that both walks use gains** at least `(θ - 1)` times its lower end, whatever its true weight is. -/
theorem longRungs_term_shared {θ k n l x h : ℝ} (hθ : 1 ≤ θ) (hk : 1 ≤ k) (hn : 1 ≤ n) (h1 : h ≤ l) (h2 : l ≤ x) (h3 : x ≤ θ * l) :
    (θ - 1) * l ≤ θ * (k * (x - h)) + n * (θ * l - x) := by
  have a : x - l ≤ k * (x - h) := by nlinarith
  have b : θ * l - x ≤ n * (θ * l - x) := by nlinarith
  have a' := mul_le_mul_of_nonneg_left a (by linarith : (0 : ℝ) ≤ θ)
  nlinarith

/-- The robot looks and the offline walk uses the same side: the gain is at least half of `(θ - 1)` times the lower end. -/
theorem longRungs_look_shared {θ k k' n l l' x x' h h' d μ : ℝ} (hθ : 1 ≤ θ) (hk : 1 ≤ k) (hk' : 0 ≤ k') (hn : 1 ≤ n) (hn2 : n ≤ 2) (h1 : h ≤ l) (h2 : l ≤ x) (h3 : x ≤ θ * l)
    (h1' : h' ≤ l') (h2' : l' ≤ x') (hd0 : 0 ≤ d) (hd : d * (4 * (θ + 2)) = (θ - 1) * μ) (hl : μ ≤ l) :
    (θ - 1) / 2 * l ≤ θ * (k * (x - h)) + n * (θ * l - (min x x' + 2 * d)) + θ * (k' * (x' - h')) := by
  have a : x - l ≤ k * (x - h) := by nlinarith
  have a' := mul_le_mul_of_nonneg_left a (by linarith : (0 : ℝ) ≤ θ)
  have m := min_le_left x x'
  have b : θ * l - x ≤ n * (θ * l - min x x') := by nlinarith
  have b' : n * d ≤ 2 * d := mul_le_mul_of_nonneg_right hn2 hd0
  have t : 0 ≤ θ * (k' * (x' - h')) := mul_nonneg (by linarith) (mul_nonneg hk' (by linarith))
  have e : 12 * d ≤ (θ - 1) * μ := by nlinarith
  have e' : (θ - 1) * μ ≤ (θ - 1) * l := mul_le_mul_of_nonneg_left hl (by linarith)
  have f : (θ - 1) * l ≤ (θ - 1) * x := mul_le_mul_of_nonneg_left h2 (by linarith)
  nlinarith

/-- **The robot looks and the offline walk uses the other side**: the gain is at least half of `(θ - 1) μ`. -/
theorem longRungs_look_other {θ k k' n l l' x x' h h' d μ : ℝ} (hθ : 1 ≤ θ) (hk : 0 ≤ k) (hk' : 1 ≤ k') (hn : 1 ≤ n) (hn2 : n ≤ 2) (h1 : h ≤ l) (h2 : l ≤ x) (h3 : x ≤ θ * l)
    (h1' : h' ≤ l') (h2' : l' ≤ x') (h4 : h' ≤ l + 2 * d) (hd0 : 0 ≤ d) (hd : d * (4 * (θ + 2)) = (θ - 1) * μ) (hl : μ ≤ l') :
    (θ - 1) / 2 * μ ≤ θ * (k * (x - h)) + n * (θ * l - (min x x' + 2 * d)) + θ * (k' * (x' - h')) := by
  have a : x' - h' ≤ k' * (x' - h') := by nlinarith
  have a' := mul_le_mul_of_nonneg_left a (by linarith : (0 : ℝ) ≤ θ)
  have a2 : θ * h' ≤ θ * (l + 2 * d) := mul_le_mul_of_nonneg_left h4 (by linarith)
  have m := min_le_left x x'
  have m' := min_le_right x x'
  have b : θ * l - min x x' ≤ n * (θ * l - min x x') := by nlinarith
  have b' : n * d ≤ 2 * d := mul_le_mul_of_nonneg_right hn2 hd0
  have t : 0 ≤ θ * (k * (x - h)) := mul_nonneg (by linarith) (mul_nonneg hk (by linarith))
  have f : (θ - 1) * μ ≤ (θ - 1) * x' := mul_le_mul_of_nonneg_left (hl.trans h2') (by linarith)
  nlinarith

/-- Every gap is paid by itself, its two neighbours and its two rungs; so all gaps are paid at most four times. -/
theorem longRungs_count {A R μ : ℕ → ℝ} {K : ℕ} {q : ℝ} (hA : ∀ j, 0 ≤ A j) (hK : A K = 0) (hR : ∀ i ≤ K, 0 ≤ R i)
    (h : ∀ j < K, q * μ j ≤ A j + A (j + 1) + A (j - 1) + R j + R (j + 1)) :
    q * ∑ j ∈ Finset.range K, μ j ≤ 4 * (∑ j ∈ Finset.range K, A j + ∑ i ∈ Finset.range (K + 1), R i) := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun j hj => h j (Finset.mem_range.1 hj)).trans ?_
  simp only [Finset.sum_add_distrib]
  have a1 := Finset.sum_range_succ' A K
  have a2 := Finset.sum_range_succ A K
  have r1 := Finset.sum_range_succ' R K
  have r2 := Finset.sum_range_succ R K
  have a3 : ∑ j ∈ Finset.range K, A (j - 1) ≤ 2 * ∑ j ∈ Finset.range K, A j := by
    cases K with
    | zero => simp
    | succ K =>
      rw [Finset.sum_range_succ' (fun j => A (j - 1))]
      simp only [Nat.add_sub_cancel, Nat.zero_sub]
      have h1 := Finset.sum_range_succ A K
      have h2 : A 0 ≤ ∑ j ∈ Finset.range (K + 1), A j := Finset.single_le_sum (f := A) (fun j _ => hA j) (Finset.mem_range.2 (Nat.succ_pos K))
      linarith [hA K]
  have r3 : 0 ≤ ∑ j ∈ Finset.range K, R j := Finset.sum_nonneg fun j hj => hR j (Finset.mem_range.1 hj).le
  linarith [hA 0, hR 0 (Nat.zero_le _), hR K le_rfl]

end Count

/-! ## The plan for ladders with some rung that is not very long -/

section Gain

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {μ : ℕ → ℝ} {g e : V} {P : List V}

/-- The gain per unit of `μ`: `(θ - 1)²/(16 θ (θ + 2))`. -/
noncomputable def longRungsUnit (θ : ℝ) : ℝ := (θ - 1) ^ 2 / (16 * θ * (θ + 2))

/-- **The gain of the plan.**  `μ j` is at most the lower ends of the side links in gap `j` and in the gaps next to it.  Follow a walk of least lower weight; at a side link of a gap whose two rungs are
short against `μ j`, and whose other side the walk does not use, look across the rung and take the cheaper side.  Against **every** offline walk this gains `(θ - 1)²/(16 θ (θ + 2))` times `∑ μ j`. -/
theorem longRungs_gain (H : RungsLadder G B K c) (hθ : 1 < θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hμ0 : ∀ j < K, 0 ≤ μ j)
    (hμ : ∀ a j i, j < K → i < K → i ≤ j + 1 → j ≤ i + 1 → μ j ≤ rungsSide c lo a i) (hP : ModesTour G B g e P)
    (hmin : ∀ Q, ModesTour G B g e Q → walkWeight lo P ≤ walkWeight lo Q) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B g e (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z →
      walkWeight w (W w) + longRungsUnit θ * ∑ j ∈ Finset.range K, μ j ≤ θ * walkWeight w Z := by
  have hθ1 : 1 ≤ θ := hθ.le
  have hθ0 : 0 < θ := by linarith
  -- the walk uses every link at most twice
  have twice : ∀ x ∈ oppositeLinks K, longRungsUse c P x ≤ 2 := fun x hx => by
    have one : ∀ p q, p ≠ q → looksDir p q P ≤ 1 := fun p q hpq => by
      by_contra hc
      obtain ⟨h1, l', h2, h3⟩ := looks_save hP hpq (by omega)
      linarith [hmin l' h2, h3 lo, hlo p q h1]
    obtain ⟨x1, x2⟩ := opposite_links_le hx
    have hne : c (oppositeTail x).1 (oppositeTail x).2 ≠ c (oppositeHead x).1 (oppositeHead x).2 := fun h => by
      obtain ⟨h1, h2⟩ := H.inj _ _ _ _ x1 x2 h
      obtain ⟨x, i⟩ := x
      rcases x with _ | a <;> simp [oppositeTail, oppositeHead] at h1 h2
    have := one _ _ hne
    have := one _ _ hne.symm
    unfold longRungsUse oppositeEdge
    rw [looksDir_use hne]
    omega
  set d : ℕ → ℝ := fun j => (θ - 1) / (4 * (θ + 2)) * μ j with hd
  have hd1 : ∀ j, d j * (4 * (θ + 2)) = (θ - 1) * μ j := fun j => by
    simp only [hd]; field_simp
  have hd0 : ∀ j < K, 0 ≤ d j := fun j hj => mul_nonneg (div_nonneg (by linarith) (by linarith)) (hμ0 j hj)
  set good : ℕ → Prop := fun j => θ * rungsRung c lo j ≤ d j ∧ θ * rungsRung c lo (j + 1) ≤ d j with hgood
  set S : Bool → ℕ → Prop := fun a j => good j ∧ longRungsUse c P (some (!a), j) = 0 with hS
  set S' : Bool → ℕ → Prop := fun a j => good j ∧ rungsSide c lo (!a) j + 2 * d j ≤ rungsSide c lo a j with hS'
  obtain ⟨W, w1, w2, w3⟩ := longRungs_replace H (Ok := ChordsOk G B lo θ) (S := S) (d := d) (fun w hw a j hj hs => by
    obtain ⟨-, hr⟩ := H.ok hlo hw
    exact ⟨(hr j hj.le).2.2.trans hs.1.1, (hr (j + 1) hj).2.2.trans hs.1.2⟩) hP
  refine ⟨W, w1, w2, fun w hw Z hZ => ?_⟩
  obtain ⟨ws, wr⟩ := H.ok hlo hw
  obtain ⟨W', -, v2, v3⟩ := longRungs_replace H (Ok := fun u => u = lo) (S := S') (d := d) (fun u hu a j hj hs => by
    subst hu
    have h1 := (wr j hj.le).1
    have h2 := (wr (j + 1) hj).1
    exact ⟨le_trans (by nlinarith) hs.1.1, le_trans (by nlinarith) hs.1.2⟩) hZ
  have hcmp := (hmin _ (v2 lo)).trans (v3 lo rfl)
  rw [longRungs_weight H lo hP] at hcmp
  have hon := w3 w hw
  rw [longRungs_weight H w hZ]
  -- the prices of the offline walk after the exchange
  have hh1 : ∀ a j, longRungsCost S' d c lo a j ≤ rungsSide c lo a j := fun a j => by
    unfold longRungsCost
    split_ifs with h
    · exact (add_le_add_left (min_le_right _ _) _).trans h.2
    · exact le_rfl
  have hh2 : ∀ a j, good j → longRungsCost S' d c lo a j ≤ rungsSide c lo (!a) j + 2 * d j := fun a j hj => by
    unfold longRungsCost
    split_ifs with h
    · exact add_le_add_left (min_le_right _ _) _
    · exact (not_le.1 fun h' => h ⟨hj, h'⟩).le
  -- the gain of a side link, of a gap and of a rung
  set t : Bool → ℕ → ℝ := fun a j => θ * ((longRungsUse c Z (some a, j) : ℝ) * (rungsSide c w a j - longRungsCost S' d c lo a j)) +
    (longRungsUse c P (some a, j) : ℝ) * (θ * rungsSide c lo a j - longRungsCost S d c w a j) with ht
  set A : ℕ → ℝ := fun j => if j < K then t false j + t true j else 0 with hA
  set R : ℕ → ℝ := fun i => θ * ((longRungsUse c Z (none, i) : ℝ) * (rungsRung c w i - rungsRung c lo i)) + (longRungsUse c P (none, i) : ℝ) * (θ * rungsRung c lo i - rungsRung c w i) with hR
  have hAt : ∀ a, ∀ j < K, A j = t a j + t (!a) j := fun a j hj => by
    simp only [hA, ite_eq_left hj]
    cases a
    · rfl
    · exact add_comm _ _
  have cast1 : ∀ {n : ℕ}, n ≠ 0 → (1 : ℝ) ≤ n := fun h => by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
  have plain : ∀ a j, ¬ S a j → longRungsCost S d c w a j = rungsSide c w a j := fun a j h => ite_eq_right h
  have looked : ∀ a j, S a j → longRungsCost S d c w a j = min (rungsSide c w a j) (rungsSide c w (!a) j) + 2 * d j := fun a j h => ite_eq_left h
  have tn : ∀ a, ∀ j < K, ¬ S a j → 0 ≤ t a j := fun a j hj h => by
    simp only [ht, plain a j h]
    exact longRungs_term_nonneg hθ1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (hh1 a j) (ws a j hj).2.1 (ws a j hj).2.2
  have t0 : ∀ a j, longRungsUse c P (some a, j) = 0 → t a j = θ * ((longRungsUse c Z (some a, j) : ℝ) * (rungsSide c w a j - longRungsCost S' d c lo a j)) := fun a j h => by
    simp only [ht, h, Nat.cast_zero, zero_mul, add_zero]
  have two : ∀ a, ∀ j < K, (longRungsUse c P (some a, j) : ℝ) ≤ 2 := fun a j hj => by exact_mod_cast twice _ (opposite_links.2 ⟨hj.le, Or.inr hj⟩)
  have f1 : ∀ a, ∀ j < K, longRungsUse c P (some a, j) ≠ 0 → longRungsUse c Z (some a, j) ≠ 0 → (θ - 1) / 2 * rungsSide c lo a j ≤ A j := fun a j hj hp hz => by
    rw [hAt a j hj]
    by_cases hs : S a j
    · rw [t0 (!a) j hs.2]
      simp only [ht, looked a j hs]
      exact longRungs_look_shared hθ1 (cast1 hz) (Nat.cast_nonneg _) (cast1 hp) (two a j hj) (hh1 a j) (ws a j hj).2.1 (ws a j hj).2.2 (hh1 (!a) j) (ws (!a) j hj).2.1
        (hd0 j hj) (hd1 j) (hμ a j j hj hj (by omega) (by omega))
    · have h1 := tn (!a) j hj fun h => hp (by simpa using h.2)
      have h2 : (θ - 1) * rungsSide c lo a j ≤ t a j := by
        simp only [ht, plain a j hs]
        exact longRungs_term_shared hθ1 (cast1 hz) (cast1 hp) (hh1 a j) (ws a j hj).2.1 (ws a j hj).2.2
      have h3 := mul_nonneg (by linarith : 0 ≤ θ - 1) (ws a j hj).1.le
      linarith
  -- a gap without a common side link
  have apart : ∀ j < K, (∀ a, longRungsUse c P (some a, j) ≠ 0 → longRungsUse c Z (some a, j) = 0) →
      ∃ a, longRungsUse c P (some a, j) ≠ 0 ∧ longRungsUse c P (some (!a), j) = 0 ∧ longRungsUse c Z (some (!a), j) ≠ 0 ∧ longRungsUse c Z (some a, j) = 0 := fun j hj h => by
    obtain ⟨a, ha⟩ := longRungs_gap H hP hj
    obtain ⟨b, hb⟩ := longRungs_gap H hZ hj
    have hab : b = !a := by
      have : b ≠ a := fun h' => hb (h' ▸ h a ha)
      revert this; cases a <;> cases b <;> simp
    subst hab
    exact ⟨a, ha, by_contra fun h' => hb (h _ h'), hb, h a ha⟩
  have f2 : ∀ j < K, good j → (∀ a, longRungsUse c P (some a, j) ≠ 0 → longRungsUse c Z (some a, j) = 0) → (θ - 1) / 2 * μ j ≤ A j := fun j hj hg h => by
    obtain ⟨a, h1, h2, h3, -⟩ := apart j hj h
    have hs : S a j := ⟨hg, h2⟩
    rw [hAt a j hj, t0 (!a) j h2]
    simp only [ht, looked a j hs]
    have h4 := hh2 (!a) j hg
    rw [Bool.not_not] at h4
    exact longRungs_look_other hθ1 (Nat.cast_nonneg _) (cast1 h3) (cast1 h1) (two a j hj) (hh1 a j) (ws a j hj).2.1 (ws a j hj).2.2 (hh1 (!a) j) (ws (!a) j hj).2.1 h4
      (hd0 j hj) (hd1 j) (hμ (!a) j j hj hj (by omega) (by omega))
  have f0 : ∀ j, 0 ≤ A j := fun j => by
    by_cases hj : j < K
    · by_cases hg : good j
      · by_cases h : ∀ a, longRungsUse c P (some a, j) ≠ 0 → longRungsUse c Z (some a, j) = 0
        · exact (mul_nonneg (by linarith) (hμ0 j hj)).trans (f2 j hj hg h)
        · push Not at h
          obtain ⟨a, h1, h2⟩ := h
          exact (mul_nonneg (by linarith) (ws a j hj).1.le).trans (f1 a j hj h1 h2)
      · rw [hAt false j hj]
        exact add_nonneg (tn _ j hj fun h => hg h.1) (tn _ j hj fun h => hg h.1)
    · simp only [hA, ite_eq_right hj]; exact le_rfl
  have r0 : ∀ i ≤ K, 0 ≤ R i := fun i hi => longRungs_term_nonneg hθ1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) le_rfl (wr i hi).2.1 (wr i hi).2.2
  -- a long rung between two gaps without a common side link
  have r1 : ∀ j < K, ∀ i ≤ K, d j ≤ θ * rungsRung c lo i → longRungsUse c P (none, i) ≠ 0 → longRungsUse c Z (none, i) ≠ 0 → 4 * longRungsUnit θ * μ j ≤ R i := fun j hj i hi h hp hz => by
    have h1 : (θ - 1) * rungsRung c lo i ≤ R i := longRungs_term_shared hθ1 (cast1 hz) (cast1 hp) le_rfl (wr i hi).2.1 (wr i hi).2.2
    refine le_trans ?_ h1
    have h2 : 4 * longRungsUnit θ * μ j = (θ - 1) * (d j / θ) := by
      simp only [hd, longRungsUnit]; field_simp; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hθ0).2 (by linarith)) (by linarith)
  have hunit : 4 * longRungsUnit θ ≤ (θ - 1) / 2 := by
    unfold longRungsUnit
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_pos (by linarith : 0 < θ - 1) hθ0, mul_pos (mul_pos (by linarith : 0 < θ - 1) hθ0) hθ0]
  have hmain := longRungs_count (A := A) (R := R) (μ := μ) (K := K) (q := 4 * longRungsUnit θ) f0 (by simp only [hA, lt_irrefl, ite_false]) r0 fun j hj => by
    have n1 := f0 j
    have n2 := f0 (j + 1)
    have n3 := f0 (j - 1)
    have n4 := r0 j hj.le
    have n5 := r0 (j + 1) hj
    have up : ∀ x, μ j ≤ x → 4 * longRungsUnit θ * μ j ≤ (θ - 1) / 2 * x := fun x hx =>
      (mul_le_mul_of_nonneg_right hunit (hμ0 j hj)).trans (mul_le_mul_of_nonneg_left hx (by linarith))
    by_cases h : ∀ a, longRungsUse c P (some a, j) ≠ 0 → longRungsUse c Z (some a, j) = 0
    swap
    · push Not at h
      obtain ⟨a, h1, h2⟩ := h
      linarith [f1 a j hj h1 h2, up _ (hμ a j j hj hj (by omega) (by omega))]
    by_cases hg : good j
    · linarith [f2 j hj hg h, up _ le_rfl]
    obtain ⟨a, a1, a2, a3, a4⟩ := apart j hj h
    by_cases hl : θ * rungsRung c lo j ≤ d j
    · -- the right rung is long
      have hr : d j ≤ θ * rungsRung c lo (j + 1) := (not_le.1 fun h' => hg ⟨hl, h'⟩).le
      by_cases hs : j + 1 < K ∧ ¬ ∀ a, longRungsUse c P (some a, j + 1) ≠ 0 → longRungsUse c Z (some a, j + 1) = 0
      · obtain ⟨hs1, hs2⟩ := hs
        push Not at hs2
        obtain ⟨b, h1, h2⟩ := hs2
        linarith [f1 b (j + 1) hs1 h1 h2, up _ (hμ b j (j + 1) hj hs1 (by omega) (by omega))]
      · have hs' : j + 1 < K → ∃ b, longRungsUse c P (some b, j + 1) = 0 ∧ longRungsUse c Z (some (!b), j + 1) = 0 := fun h1 => by
          obtain ⟨b, -, b2, -, b4⟩ := apart (j + 1) h1 (by_contra fun h2 => hs ⟨h1, h2⟩)
          exact ⟨!b, b2, by rw [Bool.not_not]; exact b4⟩
        have u1 := longRungs_rung H hP (j := j + 1) hj (fun i hi => by rw [show i = j by omega]; exact ⟨_, a2⟩) fun h1 => (hs' h1).imp fun _ h => h.1
        have u2 := longRungs_rung H hZ (j := j + 1) hj (fun i hi => by rw [show i = j by omega]; exact ⟨_, a4⟩) fun h1 => (hs' h1).elim fun b h => ⟨!b, h.2⟩
        linarith [r1 j hj (j + 1) hj hr u1 u2]
    · -- the left rung is long
      have hr : d j ≤ θ * rungsRung c lo j := (not_le.1 hl).le
      by_cases hs : 0 < j ∧ ¬ ∀ a, longRungsUse c P (some a, j - 1) ≠ 0 → longRungsUse c Z (some a, j - 1) = 0
      · obtain ⟨hs1, hs2⟩ := hs
        push Not at hs2
        obtain ⟨b, h1, h2⟩ := hs2
        linarith [f1 b (j - 1) (by omega) h1 h2, up _ (hμ b j (j - 1) hj (by omega) (by omega) (by omega))]
      · have hs' : ∀ i, i + 1 = j → ∃ b, longRungsUse c P (some b, i) = 0 ∧ longRungsUse c Z (some (!b), i) = 0 := fun i hi => by
          obtain rfl : i = j - 1 := by omega
          obtain ⟨b, -, b2, -, b4⟩ := apart (j - 1) (by omega) (by_contra fun h2 => hs ⟨by omega, h2⟩)
          exact ⟨!b, b2, by rw [Bool.not_not]; exact b4⟩
        have u1 := longRungs_rung H hP (j := j) hj.le (fun i hi => (hs' i hi).imp fun _ h => h.1) fun _ => ⟨_, a2⟩
        have u2 := longRungs_rung H hZ (j := j) hj.le (fun i hi => (hs' i hi).elim fun b h => ⟨!b, h.2⟩) fun _ => ⟨_, a4⟩
        linarith [r1 j hj j hj.le hr u1 u2]
  -- all links together
  have sA : ∑ j ∈ Finset.range K, A j =
      θ * ∑ i ∈ Finset.range K, ((longRungsUse c Z (some false, i) : ℝ) * rungsSide c w false i + (longRungsUse c Z (some true, i) : ℝ) * rungsSide c w true i) -
      θ * ∑ i ∈ Finset.range K, ((longRungsUse c Z (some false, i) : ℝ) * longRungsCost S' d c lo false i + (longRungsUse c Z (some true, i) : ℝ) * longRungsCost S' d c lo true i) +
      θ * ∑ i ∈ Finset.range K, ((longRungsUse c P (some false, i) : ℝ) * rungsSide c lo false i + (longRungsUse c P (some true, i) : ℝ) * rungsSide c lo true i) -
      ∑ i ∈ Finset.range K, ((longRungsUse c P (some false, i) : ℝ) * longRungsCost S d c w false i + (longRungsUse c P (some true, i) : ℝ) * longRungsCost S d c w true i) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [hA, ht, ite_eq_left (Finset.mem_range.1 hj)]
    ring
  have sR : ∑ i ∈ Finset.range (K + 1), R i = θ * ∑ i ∈ Finset.range (K + 1), (longRungsUse c Z (none, i) : ℝ) * rungsRung c w i -
      θ * ∑ i ∈ Finset.range (K + 1), (longRungsUse c Z (none, i) : ℝ) * rungsRung c lo i + θ * ∑ i ∈ Finset.range (K + 1), (longRungsUse c P (none, i) : ℝ) * rungsRung c lo i -
      ∑ i ∈ Finset.range (K + 1), (longRungsUse c P (none, i) : ℝ) * rungsRung c w i := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hR]
    ring
  rw [sA, sR] at hmain
  have hcmp' := mul_le_mul_of_nonneg_left hcmp hθ0.le
  rw [mul_add, mul_add] at hcmp'
  rw [mul_add]
  linarith

end Gain

/-! ## Through one rung only -/

section Through

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V}

/-- The way along one side, `d` columns to the right. -/
theorem longRungs_along (H : RungsLadder G B K c) (a : Bool) (i : ℕ) : ∀ d, i + d ≤ K →
    ∃ l, LooksWay G B (c a i) (c a (i + d)) l ∧ (∀ w, walkWeight w l = ∑ m ∈ Finset.range d, rungsSide c w a (i + m)) ∧ ∀ m ≤ d, c a (i + m) ∈ l
  | 0, h => ⟨_, opposite_stay H a i h, fun w => by simp [walkWeight], fun m hm => by rw [show m = 0 by omega]; simp⟩
  | d + 1, h => by
    obtain ⟨l, h1, h2, h3⟩ := longRungs_along H a i d (by omega)
    obtain ⟨M, m1, m2, m3⟩ := longRungs_glue h1 (rungs_pair (H.side a (show i + d < K by omega)))
    refine ⟨M, m1, fun w => ?_, fun m hm => (m3 _).2 ?_⟩
    · rw [m2, h2, rungs_pair_weight, Finset.sum_range_succ]; rfl
    · rcases Nat.lt_or_ge d m with h | h
      · obtain rfl : m = d + 1 := by omega
        exact Or.inr (by simp [Nat.add_assoc])
      · exact Or.inl (h3 m h)

/-- The way along one side between any two columns; it costs at most the whole side. -/
theorem longRungs_between (H : RungsLadder G B K c) (a : Bool) {i j : ℕ} (hi : i ≤ K) (hj : j ≤ K) :
    ∃ l, LooksWay G B (c a i) (c a j) l ∧ (∀ w, (∀ m < K, 0 ≤ rungsSide c w a m) → walkWeight w l ≤ ∑ m ∈ Finset.range K, rungsSide c w a m) ∧
      ∀ m, (i ≤ m ∧ m ≤ j) ∨ (j ≤ m ∧ m ≤ i) → c a m ∈ l := by
  have main : ∀ i j, i ≤ j → j ≤ K → ∃ l, LooksWay G B (c a i) (c a j) l ∧ (∀ w, (∀ m < K, 0 ≤ rungsSide c w a m) → walkWeight w l ≤ ∑ m ∈ Finset.range K, rungsSide c w a m) ∧
      ∀ m, i ≤ m → m ≤ j → c a m ∈ l := fun i j hij hj => by
    obtain ⟨l, h1, h2, h3⟩ := longRungs_along H a i (j - i) (by omega)
    rw [Nat.add_sub_cancel' hij] at h1
    refine ⟨l, h1, fun w hw => ?_, fun m m1 m2 => ?_⟩
    · rw [h2, ← Finset.sum_Ico_eq_sum_range (rungsSide c w a) i j]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => Finset.mem_range.2 (by have := Finset.mem_Ico.1 hm; omega)) fun m hm _ => hw m (Finset.mem_range.1 hm)
    · have := h3 (m - i) (by omega)
      rwa [Nat.add_sub_cancel' m1] at this
  rcases Nat.le_total i j with h | h
  · obtain ⟨l, h1, h2, h3⟩ := main i j h hj
    refine ⟨l, h1, h2, fun m hm => h3 m (by omega) (by omega)⟩
  · obtain ⟨l, h1, h2, h3⟩ := main j i h hi
    exact ⟨l.reverse, ladders_reverse h1, fun w hw => by rw [looks_reverse]; exact h2 w hw, fun m hm => List.mem_reverse.2 (h3 m (by omega) (by omega))⟩

/-- **See all rungs, then use one of them.**  First go to both ends of the own side; the rest `M` crosses at the rung `i` only: once, or twice if the exit is on the side of the start. -/
theorem longRungs_through (H : RungsLadder G B K c) (a b : Bool) {k l : ℕ} (hk : k ≤ K) (hl : l ≤ K) :
    ∃ L, LooksWay G B (c a k) (c a K) L ∧ (∀ m ≤ K, c a m ∈ L) ∧ ∀ i ≤ K, ∃ M, LooksWay G B (c a K) (c b l) M ∧ (∀ m ≤ K, c (!a) m ∈ M) ∧
      ∀ w : Sym2 V → ℝ, (∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) →
        walkWeight w L + walkWeight w M ≤ ((if b = a then 2 else 1 : ℕ) : ℝ) * rungsRung c w i + 4 * ∑ j ∈ Finset.range K, rungsBoth c w j := by
  obtain ⟨l1, a1, a2, -⟩ := longRungs_between H a hk (Nat.zero_le K)
  obtain ⟨l2, b1, b2, b3⟩ := longRungs_between H a (Nat.zero_le K) (le_refl K)
  obtain ⟨L, L1, L2, L3⟩ := longRungs_glue a1 b1
  refine ⟨L, L1, fun m hm => (L3 _).2 (Or.inr (b3 m (by omega))), fun i hi => ?_⟩
  obtain ⟨l3, c1, c2, -⟩ := longRungs_between H a (le_refl K) hi
  obtain ⟨l4, d1, d2, -⟩ := longRungs_between H (!a) hi (Nat.zero_le K)
  obtain ⟨l5, e1, e2, e3⟩ := longRungs_between H (!a) (Nat.zero_le K) (le_refl K)
  obtain ⟨M1, m1, m2, -⟩ := longRungs_glue c1 (rungs_pair (H.rung a hi))
  obtain ⟨M2, n1, n2, -⟩ := longRungs_glue m1 d1
  obtain ⟨M3, p1, p2, p3⟩ := longRungs_glue n1 e1
  have sum : ∀ w : Sym2 V → ℝ, ∑ j ∈ Finset.range K, rungsBoth c w j = ∑ j ∈ Finset.range K, rungsSide c w a j + ∑ j ∈ Finset.range K, rungsSide c w (!a) j := fun w => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases a
    · rfl
    · exact add_comm _ _
  have side : ∀ w : Sym2 V → ℝ, (∀ u v, BranchLink G B u v → 0 ≤ w s(u, v)) → ∀ f, ∀ m < K, 0 ≤ rungsSide c w f m := fun w hw f m hm => hw _ _ (H.side f hm)
  by_cases hab : b = a
  · subst hab
    obtain ⟨l6, f1, f2, -⟩ := longRungs_between H (!b) (le_refl K) hi
    obtain ⟨l7, g1, g2, -⟩ := longRungs_between H b hi hl
    obtain ⟨M4, q1, q2, q3⟩ := longRungs_glue p1 f1
    obtain ⟨M5, r1, r2, r3⟩ := longRungs_glue q1 (rungs_pair (looks_symm (H.rung b hi)))
    obtain ⟨M6, s1, s2, s3⟩ := longRungs_glue r1 g1
    refine ⟨M6, s1, fun m hm => (s3 _).2 (Or.inl ((r3 _).2 (Or.inl ((q3 _).2 (Or.inl ((p3 _).2 (Or.inr (e3 m (by omega))))))))), fun w hw => ?_⟩
    have hs := side w hw
    rw [L2, s2, r2, q2, p2, n2, m2, rungs_pair_weight, rungs_pair_weight, Sym2.eq_swap (a := c (!b) i), rungs_rung w, sum w, ite_eq_left rfl]
    have x0 := Finset.sum_nonneg fun m hm => hs (!b) m (Finset.mem_range.1 hm)
    push_cast
    linarith [a2 w (hs _), b2 w (hs _), c2 w (hs _), d2 w (hs _), e2 w (hs _), f2 w (hs _), g2 w (hs _)]
  · obtain rfl : b = !a := by revert hab; cases a <;> cases b <;> simp
    obtain ⟨l6, f1, f2, -⟩ := longRungs_between H (!a) (le_refl K) hl
    obtain ⟨M4, q1, q2, q3⟩ := longRungs_glue p1 f1
    refine ⟨M4, q1, fun m hm => (q3 _).2 (Or.inl ((p3 _).2 (Or.inr (e3 m (by omega))))), fun w hw => ?_⟩
    have hs := side w hw
    rw [L2, q2, p2, n2, m2, rungs_pair_weight, rungs_rung w, sum w, ite_eq_right hab]
    have x0 := Finset.sum_nonneg fun m hm => hs (!a) m (Finset.mem_range.1 hm)
    have x1 := Finset.sum_nonneg fun m hm => hs a m (Finset.mem_range.1 hm)
    push_cast
    linarith [a2 w (hs _), b2 w (hs _), c2 w (hs _), d2 w (hs _), e2 w (hs _), f2 w (hs _)]

end Through

/-! ## Ladders with even side links, any rungs, any number of columns, any start and exit -/

section Even

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {lo : Sym2 V → ℝ} {θ Λ : ℝ} {g e : V}

/-- **A ladder with `Λ`-even side links.**  `μ j` is at most the lower ends of the side links in gap `j` and in the gaps next to it, and all side links together have at most the lower weight
`Λ ∑ μ j`.  Nothing is asked of the rungs, of the number of columns, or of the upper ends. -/
def LongRungsEven (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (Λ : ℝ) : Prop :=
  ∃ (K : ℕ) (c : Bool → ℕ → V) (μ : ℕ → ℝ), RungsLadder G B K c ∧ (∀ j < K, 0 ≤ μ j) ∧ (∀ a j i, j < K → i < K → i ≤ j + 1 → j ≤ i + 1 → μ j ≤ rungsSide c lo a i) ∧
    ∑ j ∈ Finset.range K, rungsBoth c lo j ≤ Λ * ∑ j ∈ Finset.range K, μ j

/-- **The gain** `(θ - 1)³/(64 θ² (θ + 2) (5 θ - 1) Λ)`. -/
noncomputable def longRungsGain (θ Λ : ℝ) : ℝ := (θ - 1) ^ 3 / (64 * θ ^ 2 * (θ + 2) * (5 * θ - 1) * Λ)

/-- The gain is positive. -/
theorem longRungsGain_pos (hθ : 1 < θ) (hΛ : 1 ≤ Λ) : 0 < longRungsGain θ Λ := by
  have : 0 < θ - 1 := by linarith
  have : 0 < 5 * θ - 1 := by linarith
  unfold longRungsGain
  positivity

/-- The gain is at most half of `θ - 1`. -/
theorem longRungsGain_le (hθ : 1 < θ) (hΛ : 1 ≤ Λ) : longRungsGain θ Λ ≤ (θ - 1) / 2 := by
  have h1 : 0 < θ - 1 := by linarith
  have h2 : 0 < 5 * θ - 1 := by linarith
  unfold longRungsGain
  rw [div_le_iff₀ (by positivity)]
  have a1 : (θ - 1) ^ 2 ≤ θ ^ 2 := by nlinarith
  have a2 : 1 ≤ (θ + 2) * (5 * θ - 1) * Λ := by
    have : 1 ≤ (θ + 2) * (5 * θ - 1) := by nlinarith
    nlinarith
  have a3 : θ ^ 2 ≤ θ ^ 2 * ((θ + 2) * (5 * θ - 1) * Λ) := le_mul_of_one_le_right (by positivity) a2
  have a4 : (θ - 1) ^ 2 ≤ 32 * (θ ^ 2 * ((θ + 2) * (5 * θ - 1) * Λ)) := by nlinarith [sq_nonneg θ]
  calc (θ - 1) ^ 3 = (θ - 1) * (θ - 1) ^ 2 := by ring
    _ ≤ (θ - 1) * (32 * (θ ^ 2 * ((θ + 2) * (5 * θ - 1) * Λ))) := mul_le_mul_of_nonneg_left a4 h1.le
    _ = _ := by ring

/-- **Ladders with even side links have a plan with ratio `θ - c(θ, Λ)`**: any number of rungs, rungs of any length, `g` and `e` in any two columns, `θ > 1`. -/
theorem LongRungsEven.plan [Fintype V] [DecidableEq V] (h : LongRungsEven G B lo Λ) (hg : g ∈ B) (he : e ∈ B) (hθ : 1 < θ) (hΛ : 1 ≤ Λ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - longRungsGain θ Λ) W := by
  obtain ⟨K, c, μ, H, hμ0, hμ, hsum⟩ := h
  obtain ⟨a, k, hk, rfl⟩ := (H.mem g).1 hg
  obtain ⟨b, l, hl, rfl⟩ := (H.mem e).1 he
  obtain ⟨L, L1, L2, L3⟩ := longRungs_through H a b hk hl
  have hθ0 : 0 < θ := by linarith
  have hθ1 : 0 < θ - 1 := by linarith
  have h5 : 0 < 5 * θ - 1 := by linarith
  have hc0 := longRungsGain_pos hθ hΛ
  have hc1 := longRungsGain_le hθ hΛ
  have hM : 0 ≤ ∑ j ∈ Finset.range K, μ j := Finset.sum_nonneg fun j hj => hμ0 j (Finset.mem_range.1 hj)
  set M := ∑ j ∈ Finset.range K, μ j with hMdef
  set D := 8 * θ * Λ / (θ - 1) with hD
  have hD0 : 0 < D := by positivity
  have hDe : D * (θ - 1) = 8 * θ * Λ := div_mul_cancel₀ _ hθ1.ne'
  have tour : ∀ {N : List V}, LooksWay G B (c a K) (c b l) N → (∀ m ≤ K, c (!a) m ∈ N) → ModesTour G B (c a k) (c b l) (L.dropLast ++ N) := fun hN hN' =>
    (L1.glue hN).tour fun v hv => by
      obtain ⟨f, m, hm, rfl⟩ := (H.mem v).1 hv
      rw [looks_glue_mem L1.last hN.head]
      rcases opposite_two c a f m with h | h <;> rw [h]
      · exact Or.inl (L2 m hm)
      · exact Or.inr (hN' m hm)
  by_cases hr : ∃ i ≤ K, rungsRung c lo i ≤ D * M
  · -- some rung is not very long
    obtain ⟨i, hi, hr⟩ := hr
    obtain ⟨N, N1, N2, N3⟩ := L3 i hi
    have hT := tour N1 N2
    obtain ⟨P, hP, hmin⟩ := chords_shortest ⟨_, hT⟩ hlo
    obtain ⟨W, w1, w2, w3⟩ := longRungs_gain H hθ hlo hμ0 hμ hP hmin
    refine ⟨W, w1, w2, fun w hw Q hQ => ?_⟩
    have hw0 : ∀ u v, BranchLink G B u v → 0 < w s(u, v) := fun u v h => (hlo u v h).trans_le (hw u v h).1
    obtain ⟨Z, hZ, hZmin⟩ := chords_shortest ⟨_, hT⟩ hw0
    have k1 := w3 w hw Z hZ
    have k2 := hZmin Q hQ
    have k3 : walkWeight w Z ≤ θ * walkWeight lo (L.dropLast ++ N) := (hZmin _ hT).trans (walkWeight_le_mul (fun u v h => (hw u v h).2) _ hT.chain)
    have k4 : walkWeight lo (L.dropLast ++ N) ≤ (2 * D + 4 * Λ) * M := by
      rw [looks_glue_weight lo L1.last N1.head]
      refine (N3 lo fun u v h => (hlo u v h).le).trans ?_
      have x1 : 0 < rungsRung c lo i := hlo _ _ (H.rung false hi)
      have x2 : ((if b = a then 2 else 1 : ℕ) : ℝ) ≤ 2 := by split_ifs <;> norm_num
      have x3 := mul_le_mul_of_nonneg_right x2 x1.le
      linarith
    have k5 : longRungsGain θ Λ * walkWeight w Z ≤ longRungsUnit θ * M := by
      calc longRungsGain θ Λ * walkWeight w Z ≤ longRungsGain θ Λ * (θ * ((2 * D + 4 * Λ) * M)) :=
            mul_le_mul_of_nonneg_left (k3.trans (mul_le_mul_of_nonneg_left k4 hθ0.le)) hc0.le
        _ = longRungsUnit θ * M := by
            have z1 : Λ ≠ 0 := by linarith
            have z2 := hθ1.ne'
            have z3 := h5.ne'
            have z4 : θ + 2 ≠ 0 := by linarith
            have z5 := hθ0.ne'
            have z6 : 2 * D + 4 * Λ = 4 * Λ * (5 * θ - 1) / (θ - 1) := by
              rw [eq_div_iff z2]; linarith
            rw [z6]
            simp only [longRungsGain, longRungsUnit]
            generalize θ - 1 = x at z2 ⊢
            generalize 5 * θ - 1 = y at z3 ⊢
            field_simp
            ring
    calc walkWeight w (W w) ≤ (θ - longRungsGain θ Λ) * walkWeight w Z := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left k2 (by linarith)
  · -- all rungs are very long: see all of them, then use the cheapest one
    push Not at hr
    choose! N N1 N2 N3 using L3
    have hex : ∀ ν : Sym2 V → ℝ, ∃ i ≤ K, ∀ j ≤ K, rungsRung c ν i ≤ rungsRung c ν j := fun ν => by
      obtain ⟨i, hi, h⟩ := Finset.exists_min_image (Finset.range (K + 1)) (rungsRung c ν) ⟨0, by simp⟩
      exact ⟨i, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi), fun j hj => h j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))⟩
    choose i hi himin using hex
    refine ⟨_, looks_online L1.last (fun _ => 0) (W := fun ν _ => N (i ν)) (fun _ => modes_online_const _) fun ν _ => (N1 _ (hi ν)).head, fun w => tour (N1 _ (hi _)) (N2 _ (hi _)), fun w hw Q hQ => ?_⟩
    set ν := chordsSeen L (fun _ => 0) w with hν
    have hw0 : ∀ u v, BranchLink G B u v → 0 ≤ w s(u, v) := fun u v h => (hlo u v h).le.trans (hw u v h).1
    have seen : ∀ j ≤ K, rungsRung c ν j = rungsRung c w j := fun j hj => by
      have h : chordsSeen L (fun _ => 0) w s(c false j, c true j) = w s(c false j, c true j) := looks_seen (L2 j hj) (by cases a <;> simp)
      exact h
    obtain ⟨ws, wr⟩ := H.ok hlo hw
    have hmin : ∀ j ≤ K, rungsRung c w (i ν) ≤ rungsRung c w j := fun j hj => by rw [← seen j hj, ← seen _ (hi ν)]; exact himin ν j hj
    have r1 := wr _ (hi ν)
    have r2 := hr _ (hi ν)
    rw [looks_glue_weight w L1.last (N1 _ (hi ν)).head]
    have c1 := N3 _ (hi ν) w hw0
    -- the offline walk crosses often enough
    have c2 : ((if b = a then 2 else 1 : ℕ) : ℝ) * rungsRung c w (i ν) ≤ walkWeight w Q := by
      rw [longRungs_weight H w hQ]
      have x1 : ((if b = a then 2 else 1 : ℕ) : ℝ) ≤ ∑ j ∈ Finset.range (K + 1), (longRungsUse c Q (none, j) : ℝ) := by exact_mod_cast longRungs_rungs H hk hl hQ
      have x2 : (∑ j ∈ Finset.range (K + 1), (longRungsUse c Q (none, j) : ℝ)) * rungsRung c w (i ν) ≤ ∑ j ∈ Finset.range (K + 1), (longRungsUse c Q (none, j) : ℝ) * rungsRung c w j := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hmin j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) (Nat.cast_nonneg _)
      have x3 : 0 ≤ ∑ j ∈ Finset.range K, ((longRungsUse c Q (some false, j) : ℝ) * rungsSide c w false j + (longRungsUse c Q (some true, j) : ℝ) * rungsSide c w true j) :=
        Finset.sum_nonneg fun j hj => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw0 _ _ (H.side false (Finset.mem_range.1 hj)))) (mul_nonneg (Nat.cast_nonneg _) (hw0 _ _ (H.side true (Finset.mem_range.1 hj))))
      have x4 := mul_le_mul_of_nonneg_right x1 (r1.1.le.trans r1.2.1)
      linarith
    have c3 : rungsRung c w (i ν) ≤ walkWeight w Q := by
      refine le_trans ?_ c2
      have : (1 : ℝ) ≤ ((if b = a then 2 else 1 : ℕ) : ℝ) := by split_ifs <;> norm_num
      exact le_mul_of_one_le_left (r1.1.le.trans r1.2.1) this
    have c4 : ∑ j ∈ Finset.range K, rungsBoth c w j ≤ θ * (Λ * M) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum hθ0.le)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have y1 := (ws false j (Finset.mem_range.1 hj)).2.2
      have y2 := (ws true j (Finset.mem_range.1 hj)).2.2
      unfold rungsBoth
      linarith
    have c5 : 4 * (θ * (Λ * M)) ≤ (θ - 1) / 2 * walkWeight w Q := by
      have y1 : D * M ≤ walkWeight w Q := (r2.le.trans r1.2.1).trans c3
      have y2 := mul_le_mul_of_nonneg_left y1 (by linarith : 0 ≤ (θ - 1) / 2)
      have y3 : (θ - 1) / 2 * (D * M) = 4 * (θ * (Λ * M)) := by
        calc (θ - 1) / 2 * (D * M) = D * (θ - 1) * M / 2 := by ring
          _ = _ := by rw [hDe]; ring
      linarith
    have c6 : 0 ≤ walkWeight w Q := (r1.1.le.trans r1.2.1).trans c3
    have c7 := mul_le_mul_of_nonneg_right hc1 c6
    linarith

/-- **Side links of similar length**: if all side links have lower ends between `v` and `ρ v`, the side links are `2ρ`-even, whatever the rungs are. -/
theorem longRungs_even_of_sides {K : ℕ} {c : Bool → ℕ → V} (H : RungsLadder G B K c) {v ρ : ℝ} (hv : 0 ≤ v) (h : ∀ a, ∀ j < K, v ≤ rungsSide c lo a j ∧ rungsSide c lo a j ≤ ρ * v) :
    LongRungsEven G B lo (2 * ρ) := by
  refine ⟨K, c, fun _ => v, H, fun _ _ => hv, fun a _ i _ hi _ _ => (h a i hi).1, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have h1 := (h false j (Finset.mem_range.1 hj)).2
  have h2 := (h true j (Finset.mem_range.1 hj)).2
  unfold rungsBoth
  linarith

end Even

/-! ## One rule for all instances -/

section Rule

open Classical in
/-- **The rule** for `Λ`: follow a plan with ratio `ϑ - c(ϑ, Λ)` if there is one, otherwise `oppositeRule`. -/
noncomputable def longRungsRule (Λ : ℝ) : Algorithm where
  next K v := if h : ∃ W, ModesGlobal K (K.vartheta - longRungsGain K.vartheta Λ) W then modesFollow K (Classical.choose h) v else oppositeRule.next K v

variable {I : Instance} {Λ : ℝ}

/-- **The ratio of the rule on ladders with `Λ`-even side links**: at most `ϑ - (ϑ - 1)³/(64 ϑ² (ϑ + 2) (5 ϑ - 1) Λ)`, for any number of rungs of any length, and `s`, `t` in any two columns. -/
theorem longRungsRule_ladder (h : LongRungsEven I.known.G Finset.univ I.known.lo Λ) (hΛ : 1 ≤ Λ) (hθ : 1 < I.known.vartheta) :
    Solves (longRungsRule Λ) I ∧ ratio (longRungsRule Λ) I ≤ I.known.vartheta - longRungsGain I.known.vartheta Λ := by
  have hex : ∃ W, ModesGlobal I.known (I.known.vartheta - longRungsGain I.known.vartheta Λ) W := by
    obtain ⟨W, hW⟩ := h.plan (Finset.mem_univ I.known.s) (Finset.mem_univ I.known.t) hθ hΛ fun a b hab => I.known.lo_pos _ hab.1
    exact ⟨W, opposite_global le_rfl hW fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I.known hab.1)⟩⟩
  have hW := Classical.choose_spec hex
  obtain ⟨h1, h2⟩ := modes_follow (A := longRungsRule Λ) hW.online (hW.tour I.w) fun v => by
    simp only [longRungsRule]; exact dite_eq_left hex
  exact ⟨h1, lowTheta_ratio_of_tours (by linarith [longRungsGain_le hθ hΛ]) fun P hP => h2.trans (hW.cost I.w I.w_mem P hP)⟩

/-- **On every instance** the rule explores the graph and has ratio at most `ϑ`. -/
theorem longRungsRule_solves (hΛ : 1 ≤ Λ) (I : Instance) : Solves (longRungsRule Λ) I ∧ ratio (longRungsRule Λ) I ≤ I.known.vartheta := by
  have h0 := chords_one_le I.known
  by_cases h : ∃ W, ModesGlobal I.known (I.known.vartheta - longRungsGain I.known.vartheta Λ) W
  · have hW := Classical.choose_spec h
    obtain ⟨h1, h2⟩ := modes_follow (A := longRungsRule Λ) hW.online (hW.tour I.w) fun v => by
      simp only [longRungsRule]; exact dite_eq_left h
    have hg : 0 ≤ longRungsGain I.known.vartheta Λ ∧ 1 ≤ I.known.vartheta - longRungsGain I.known.vartheta Λ := by
      rcases h0.eq_or_lt with h3 | h3
      · have : longRungsGain I.known.vartheta Λ = 0 := by unfold longRungsGain; rw [← h3]; norm_num
        rw [this, ← h3]; norm_num
      · exact ⟨(longRungsGain_pos h3 hΛ).le, by linarith [longRungsGain_le h3 hΛ]⟩
    exact ⟨h1, (lowTheta_ratio_of_tours (by linarith [hg.2]) fun P hP => h2.trans (hW.cost I.w I.w_mem P hP)).trans (by linarith [hg.1])⟩
  · have hr : run (longRungsRule Λ) I = run oppositeRule I := lowTheta_run_eq fun v => by
      simp only [longRungsRule]; exact dite_eq_right h
    exact ⟨(lowTheta_same hr).1.2 (oppositeRule_solves I).1, by rw [(lowTheta_same hr).2]; exact (oppositeRule_solves I).2⟩

/-- **Below `min(ϑ, 2)` by `1/(31104 Λ)` for `5/3 ≤ ϑ ≤ 2`**, whatever the number of rungs, their lengths, and the columns of `s` and `t`. -/
theorem longRungsRule_gain (h : LongRungsEven I.known.G Finset.univ I.known.lo Λ) (hΛ : 1 ≤ Λ) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (longRungsRule Λ) I ≤ min I.known.vartheta 2 - 1 / (31104 * Λ) := by
  refine (longRungsRule_ladder h hΛ (by linarith)).2.trans ?_
  rw [min_eq_left h2]
  set θ := I.known.vartheta
  have k1 : 0 < 5 * θ - 1 := by linarith
  have key : 1 / (31104 * Λ) ≤ longRungsGain θ Λ := by
    unfold longRungsGain
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have a1 : (2 / 3 : ℝ) ^ 3 ≤ (θ - 1) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have a2 : θ ^ 2 ≤ 4 := by nlinarith
    have a3 : (θ + 2) * (5 * θ - 1) ≤ 36 := by nlinarith
    have a4 : θ ^ 2 * ((θ + 2) * (5 * θ - 1)) ≤ 4 * 36 := mul_le_mul a2 a3 (by positivity) (by norm_num)
    have a5 : 64 * (θ ^ 2 * ((θ + 2) * (5 * θ - 1))) ≤ (θ - 1) ^ 3 * 31104 := by linarith
    calc 1 * (64 * θ ^ 2 * (θ + 2) * (5 * θ - 1) * Λ) = 64 * (θ ^ 2 * ((θ + 2) * (5 * θ - 1))) * Λ := by ring
      _ ≤ (θ - 1) ^ 3 * 31104 * Λ := mul_le_mul_of_nonneg_right a5 (by linarith)
      _ = _ := by ring
  linarith

end Rule

/-! ## Uniform ladders, for every number of rungs -/

section Uniform

variable {K : ℕ}

/-- **Uniform side links, rungs of any length**: for every `K ≥ 1`, `θ ≥ 1` and `v > 0`, the ladder with side links `[1, θ]` and rungs `[v, θ v]` between opposite end columns has `ϑ = θ` and
`2`-even side links.  For `v = 1` **all** links have the interval `[1, θ]`. -/
theorem longRungs_uniform (hK : 1 ≤ K) (b : Bool) {θ v : ℝ} (hθ : 1 ≤ θ) (hv : 0 < v) :
    ∃ I : Known, I = oppositeKnown K hK b (fun e => ∃ j, ∀ x ∈ e, x.val / 2 = j) θ v hθ hv ∧ I.vartheta = θ ∧ LongRungsEven I.G Finset.univ I.lo 2 := by
  refine ⟨_, rfl, oppositeKnown_vartheta hK b _ hθ _, ?_⟩
  have h := longRungs_even_of_sides (lo := (oppositeKnown K hK b (fun e => ∃ j, ∀ x ∈ e, x.val / 2 = j) θ v hθ hv).lo) (rungsGraph_ladder K) (v := 1) (ρ := 1) zero_le_one fun f j hj => by
    have hs : ¬ ∃ i, ∀ x ∈ s(rungsNode K f j, rungsNode K f (j + 1)), x.val / 2 = i := fun ⟨i, h⟩ => by
      have h1 := h _ (Sym2.mem_mk_left _ _)
      have h2 := h _ (Sym2.mem_mk_right _ _)
      rw [rungsNode_val _ hj.le] at h1
      rw [rungsNode_val _ hj] at h2
      cases f <;> simp at h1 h2 <;> omega
    simp only [oppositeKnown, rungsSide, ite_eq_right hs]
    norm_num
  rw [mul_one] at h
  exact h

/-- **The uniform ladder with all intervals `[1, θ]`, every number of rungs**: for `5/3 ≤ θ ≤ 2` and all true weights the ratio is at most `min(θ, 2) - 1/62208`. -/
theorem longRungs_uniform_ratio (hK : 1 ≤ K) (b : Bool) {θ v : ℝ} (hθ : 1 ≤ θ) (hv : 0 < v) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (I : Instance)
    (hI : I.known = oppositeKnown K hK b (fun e => ∃ j, ∀ x ∈ e, x.val / 2 = j) θ v hθ hv) : ratio (longRungsRule 2) I ≤ min θ 2 - 1 / 62208 := by
  obtain ⟨J, hJ, k1, k2⟩ := longRungs_uniform hK b hθ hv
  rw [← hJ] at hI
  subst hI
  have := longRungsRule_gain k2 one_le_two (by rw [k1]; exact h1) (by rw [k1]; exact h2)
  rw [k1] at this
  norm_num at this ⊢
  exact this

end Uniform

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesLongRungs
