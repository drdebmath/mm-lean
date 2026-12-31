module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesUnevenSides

@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders with `s` and `t` in any two columns

Hub task #7574 (continues #7567), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and
Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  Of the task, **item (2) is proved in full**: the result of #7567 for `s` and `t` in any two columns.
Item (1) (side links of a gap that differ by any factor, a gain that depends on `ϑ` only) and item (3) (all ladders) are **not** proved and not refuted.

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; `K` is arbitrary.  It is in the class `ShortSides` with the factor `ρ` if in every gap each side link has a lower end of at most `ρ` times that of the other side
link of the same gap.  Nothing is asked of different gaps, of the rungs, of the upper ends, or of the places of `s` and `t`.

1. **A plan with ratio `ϑ - c(ϑ, ρ)`** between any two nodes (`ShortSides.plan`), for every `ϑ > 1`, with the constant `unevenSidesGain` of `EstimatesUnevenSides`.
2. The algorithm `unevenSidesRule ρ` of `EstimatesUnevenSides` has this ratio on the larger class (`shortSides_ratio`), at most `min(ϑ, 2) - 1/(2700000 (1 + ρ)²)` for `5/3 ≤ ϑ ≤ 2` (`shortSides_ratio_gain`).  On every instance
   its ratio is at most `ϑ` (`unevenSidesRule_solves`).
3. **Example** (`shortSidesKnown_ratio`): gaps of length `1` and `v` in turn, rungs `1`, any `K ≥ 1`, any `v > 0`, `s` and `t` any two different nodes, `5/3 ≤ ϑ ≤ 2`: at most `min(ϑ, 2) - 1/10800000`.

The gain still goes to `0` when `ρ` grows.

## Proof

*No cutting.*  In #7567 the walk `P` of least lower weight is cut into pieces and each piece is walked in a new order; this uses that `s` and `t` lie in opposite end columns.  Here `P` stays as it is, and only its **last** step of
some kinds is replaced, with everything the robot has seen up to then (`shortSides_then`, `shortSides_walk`).

*The last crossing of a piece* (`shortSides_seen`).  A piece `u, …, v` lies between two gaps at which `P` leaves out a side link, or the ends of the ladder.  Let `P` cross a rung of the piece for the last time, from the side `f` to the
other one.  After that it is on the other side whenever it is in the piece, because it can leave and enter the piece only over one node at each end.  So **all nodes of the side `f` in the piece were visited before, and all
rungs of the piece are known**, for any `s` and `t` and in any walk through all nodes.  The robot takes the cheapest rung of the piece if this pays (`shortSides_rung`).

*The last use of a side link* next to short ways across is replaced by a look at the other side (`shortSides_cross`).

*Together* (`shortSides_part`) this gives the savings that the proof in `EstimatesUnevenSides` charges against an offline walk (`UnevenSidesPart`).  That part of the proof does not use where `s` and `t` lie
(`unevenSides_gain_of_part`, `unevenSides_plan_of_gain`).

## Search for item (1) (evidence only, about 40 CPU-seconds, not part of any proof)

Shape (a) with all short side links on one side: long ones in `{1/2, 3/4, 1}`, short ones shorter by the factor, rungs in `{1/8, 1/4, 1/2, 1, 2, 4}`, `s` and `t` in opposite end columns, true weights at the ends of the intervals.
*Scan*: go to the short side, walk along it to the last column, then replan at every step with hidden links at their upper ends.  *Safe*: only replan.  Each entry is the worst ratio over all true weights and instances:
scan / safe / the better of the two, chosen for each instance.

| columns (instances) | `ϑ` | factor 4 | factor 16 | factor 64 |
|---|---|---|---|---|
| 3 (400) | `5/3` | `4.549 / 1.479 / 1.293` | `5.985 / 1.426 / 1.313` | `7.968 / 1.360 / 1.266` |
| 3 (400) | `2` | `5.176 / 1.609 / 1.419` | `6.955 / 1.621 / 1.403` | `9.440 / 1.528 / 1.387` |
| 4 (30) | `5/3` | `1.813 / 1.258 / 1.237` | `2.451 / 1.211 / 1.174` | `3.763 / 1.266 / 1.266` |
| 4 (30) | `2` | `2.089 / 1.390 / 1.350` | `2.781 / 1.310 / 1.310` | `4.359 / 1.426 / 1.426` |
| 5 (60) | `5/3` | `3.043 / 1.315 / 1.315` | `3.718 / 1.210 / 1.210` | `3.867 / 1.218 / 1.161` |
| 5 (60) | `2` | `3.463 / 1.464 / 1.464` | `4.187 / 1.304 / 1.304` | `4.514 / 1.368 / 1.344` |
| 6 (6) | `5/3` | `1.752 / 1.113 / 1.113` | `1.190 / 1.158 / 1.158` | `2.716 / 1.119 / 1.119` |
| 6 (6) | `2` | `1.945 / 1.190 / 1.190` | `1.262 / 1.131 / 1.131` | `3.109 / 1.255 / 1.255` |

A scan in every case is bad: it may have to pay a long rung only to reach the short side.  The better of the two stays at most `1.464` and shows no growth with the factor on these instances.  They are random and few for 4 to 6 columns, so
this is weak evidence for item (1), not more.

## Status

| source | Lean | status |
|---|---|---|
| (none) an online plan, then a plan that uses what is known at visited nodes | `shortSides_then` | PROVED (hypotheses: both plans online, they meet in one node, the first visits the nodes `A` for all weights) |
| (none) the last step of every kind of a fixed walk is replaced | `shortSides_walk` | PROVED (hypotheses: disjoint kinds, a plan for the last step of each kind) |
| (none) all rungs of a piece are seen before its last crossing | `shortSides_seen` | PROVED (hypotheses: `RungsLadder`, a walk through all nodes between any two nodes, a side link left out at both ends of the piece) |
| (none) the last crossing by the cheapest rung | `shortSides_rung` | PROVED (hypotheses: as before, `θ ≥ 1`, lower ends `> 0`) |
| (none) all savings together | `shortSides_part` | PROVED (hypotheses: `RungsLadder`, `θ ≥ 1`, lower ends `> 0`, ways across of price at most `D j` where the robot looks, a walk through all nodes between any two nodes) |
| (none) gain against every offline walk | `shortSides_gain` | PROVED (hypotheses: `RungsLadder`, `θ > 1`, `ρ ≥ 1`, lower ends `> 0`, side links of each gap within the factor `ρ`, `P` of least lower weight) |
| (none) ratio `θ - c(θ, ρ)`, `s` and `t` in any two columns (item (2)) | `ShortSides.plan`, `shortSides_ratio` | PROVED (hypotheses: `ShortSides` with `ρ ≥ 1`, `θ > 1`; for the plan lower ends `> 0` and both end nodes in the ladder) |
| (none) ratio at most `min(ϑ, 2) - 1/(2700000 (1 + ρ)²)` | `shortSides_ratio_gain` | PROVED (hypotheses: `ShortSides`, `ρ ≥ 1`, `5/3 ≤ ϑ ≤ 2`) |
| (none) the class contains that of #7567; example with any `s ≠ t` | `shortSides_of_uneven`, `shortSidesKnown_class`, `shortSidesKnown_ratio` | PROVED (hypotheses: `K ≥ 1`, `θ ≥ 1`, `v > 0`, `s ≠ t`; for the ratio `5/3 ≤ θ ≤ 2`) |
| (none) side links of a gap that differ by any factor, gain without `ρ` (item (1)) | none | NOT STATED: open |
| (none) **all** ladders, a gain that depends on `ϑ` only (item (3)) | none | NOT STATED: open |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* **Item (1).**  What fails without `ρ` is a gap in which `P` uses the long side link and the offline walk only the short one: they share a short link, which does not pay for the long one.
* Randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesShortSides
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

/-! ## A fixed walk whose last steps of some kinds are replaced, with the knowledge gathered so far -/

section Walk

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V}

/-- **An online plan, then a plan that may depend on what is known at the nodes `A`**, which the first plan visits for all weights. -/
theorem shortSides_then {p : V} {A : List V} {W : (Sym2 V → ℝ) → List V} {T : (Sym2 V → ℝ) → (Sym2 V → ℝ) → List V} (hW : ModesOnline W) (hT : ∀ ν, ModesOnline (T ν))
    (hl : ∀ w, (W w).getLast? = some p) (hh : ∀ ν w, (T ν w).head? = some p) (hA : ∀ w, ∀ v ∈ A, v ∈ W w) :
    ModesOnline fun w => (W w).dropLast ++ T (chordsSeen A (fun _ => 0) w) w := by
  classical
  intro w w'
  have pre : ∀ ν w, W w <+: (W w).dropLast ++ T ν w := fun ν w => by
    obtain ⟨X, T', h1, -, h3⟩ := looks_glue (hl w) (hh ν w)
    rw [h3, h1]; exact ⟨T', by simp⟩
  rcases hW w w' with h | ⟨q, E, h1, h2, h3, h4⟩
  · by_cases hall : ∀ E, (∃ x ∈ A, x ∈ E) → w E = w' E
    · have hs : chordsSeen A (fun _ => 0) w = chordsSeen A (fun _ => 0) w' := by
        funext E
        unfold chordsSeen
        split_ifs with h
        · exact hall E h
        · rfl
      simp only [← hs, h]
      rcases hT (chordsSeen A (fun _ => 0) w) w w' with h' | ⟨q, E, h1, h2, ⟨x, hx, hxE⟩, h4⟩
      · exact Or.inl (by rw [h'])
      · exact Or.inr ⟨(W w').dropLast ++ q, E, (List.prefix_append_right_inj _).2 h1, (List.prefix_append_right_inj _).2 h2, ⟨x, List.mem_append_right _ hx, hxE⟩, h4⟩
    · push Not at hall
      obtain ⟨E, ⟨x, hx, hxE⟩, h2⟩ := hall
      exact Or.inr ⟨W w, E, pre _ _, by simp only [h]; exact pre _ _, ⟨x, hA w x hx, hxE⟩, h2⟩
  · exact Or.inr ⟨q, E, h1.trans (pre _ _), h2.trans (pre _ _), h3, h4⟩

omit [DecidableEq V] in
/-- Uses of a link: the first step and the rest. -/
theorem shortSides_use [DecidableEq V] (E : Sym2 V) (a b : V) (l : List V) : modesUse E (a :: b :: l) = (if s(a, b) = E then 1 else 0) + modesUse E (b :: l) := rfl

/-- The rest of a walk uses a link at most as often. -/
theorem shortSides_use_le (E : Sym2 V) (R : List V) : ∀ A : List V, modesUse E R ≤ modesUse E (A ++ R)
  | [] => le_rfl
  | a :: A => by
    refine (shortSides_use_le E R A).trans ?_
    rw [List.cons_append]
    cases A ++ R with
    | nil => simp [modesUse]
    | cons b l => rw [shortSides_use]; omega

/-- A used link has a last step. -/
theorem shortSides_last (C : Sym2 V → Prop) : ∀ P : List V, (∃ E, C E ∧ modesUse E P ≠ 0) → ∃ A x b R, P = A ++ x :: b :: R ∧ C s(x, b) ∧ ∀ E, C E → modesUse E (b :: R) = 0
  | [], ⟨E, _, h⟩ => absurd rfl h
  | [_], ⟨E, _, h⟩ => absurd rfl h
  | x :: b :: R, ⟨E, hE, h⟩ => by
    by_cases hr : ∃ E, C E ∧ modesUse E (b :: R) ≠ 0
    · obtain ⟨A, y, d, R', h1, h2, h3⟩ := shortSides_last C (b :: R) hr
      exact ⟨x :: A, y, d, R', by rw [h1]; rfl, h2, h3⟩
    · push Not at hr
      refine ⟨[], x, b, R, rfl, ?_, hr⟩
      rw [shortSides_use, hr E hE] at h
      by_cases hx : s(x, b) = E
      · rwa [hx]
      · simp [hx] at h

/-- There is only one last step. -/
theorem shortSides_last_unique (C : Sym2 V → Prop) : ∀ (A A' : List V) (x b x' b' : V) (R R' : List V), A ++ x :: b :: R = A' ++ x' :: b' :: R' → C s(x, b) → C s(x', b') →
    (∀ E, C E → modesUse E (b :: R) = 0) → (∀ E, C E → modesUse E (b' :: R') = 0) → A = A' ∧ x = x' ∧ b = b' ∧ R = R'
  | [], [], x, b, x', b', R, R', h, _, _, _, _ => by simpa using h
  | [], a :: A', x, b, x', b', R, R', h, _, h2, h3, _ => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    have := shortSides_use_le s(x', b') (x' :: b' :: R') A'
    rw [← h.2, h3 _ h2, shortSides_use, ite_eq_left rfl] at this
    omega
  | a :: A, [], x, b, x', b', R, R', h, h1, _, _, h4 => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    have := shortSides_use_le s(x, b) (x :: b :: R) A
    rw [h.2, h4 _ h1, shortSides_use, ite_eq_left rfl] at this
    omega
  | a :: A, a' :: A', x, b, x', b', R, R', h, h1, h2, h3, h4 => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h5⟩ := shortSides_last_unique C A A' x b x' b' R R' h.2 h1 h2 h3 h4
    exact ⟨by rw [h.1], h5⟩

open Classical in
/-- **The last step of every kind `z ∈ I` is replaced** by a plan that knows all links at the nodes visited before; it saves `τ z`.  The kinds are disjoint sets `C z` of links.  `W₀` is the plan for
the first part `A ++ [x]` of the fixed walk. -/
theorem shortSides_walk {ι : Type} {Ok : (Sym2 V → ℝ) → Prop} {C : ι → Sym2 V → Prop} {I : Finset ι} {τ : ι → (Sym2 V → ℝ) → ℝ}
    (hC : ∀ z ∈ I, ∀ z' ∈ I, ∀ E, C z E → C z' E → z = z') {P : List V} {g e : V}
    (h : ∀ z ∈ I, ∀ A x b R, P = A ++ x :: b :: R → C z s(x, b) → (∀ E, C z E → modesUse E (b :: R) = 0) →
      ∃ S : (Sym2 V → ℝ) → (Sym2 V → ℝ) → List V, (∀ ν, ModesOnline (S ν)) ∧ (∀ ν w, LooksWay G B x b (S ν w)) ∧
        ∀ w, Ok w → walkWeight w (S (chordsSeen (A ++ [x]) (fun _ => 0) w) w) + τ z w ≤ w s(x, b)) :
    ∀ (l A : List V) (x : V) (W₀ : (Sym2 V → ℝ) → List V), P = A ++ x :: l → ModesOnline W₀ → (∀ w, LooksWay G B g x (W₀ w)) → (∀ w, ∀ v ∈ A ++ [x], v ∈ W₀ w) →
      (x :: l).IsChain (BranchLink G B) → (x :: l).getLast? = some e →
        ∃ W, ModesOnline W ∧ (∀ w, LooksWay G B g e (W w)) ∧ (∀ w, ∀ v ∈ P, v ∈ W w) ∧
          ∀ w, Ok w → walkWeight w (W w) + ∑ z ∈ I with ∃ E, C z E ∧ modesUse E (x :: l) ≠ 0, τ z w ≤ walkWeight w (W₀ w) + walkWeight w (x :: l)
  | [], A, x, W₀, hP, h1, h2, h3, _, h5 => by
    obtain rfl : x = e := by simpa using h5
    refine ⟨W₀, h1, h2, fun w v hv => h3 w v (by rwa [hP] at hv), fun w _ => ?_⟩
    simp [walkWeight, modesUse]
  | b :: l, A, x, W₀, hP, h1, h2, h3, h4, h5 => by
    have h4 := List.isChain_cons_cons.1 h4
    rw [List.getLast?_cons_cons] at h5
    -- the plan for this step
    obtain ⟨S, s1, s2, s3⟩ : ∃ S : (Sym2 V → ℝ) → (Sym2 V → ℝ) → List V, (∀ ν, ModesOnline (S ν)) ∧ (∀ ν w, LooksWay G B x b (S ν w)) ∧
        ∀ w, Ok w → walkWeight w (S (chordsSeen (A ++ [x]) (fun _ => 0) w) w) + ∑ z ∈ I with ∃ E, C z E ∧ modesUse E (x :: b :: l) ≠ 0, τ z w ≤
          w s(x, b) + ∑ z ∈ I with ∃ E, C z E ∧ modesUse E (b :: l) ≠ 0, τ z w := by
      have up : ∀ z E, C z E → modesUse E (b :: l) ≠ 0 → ∃ E, C z E ∧ modesUse E (x :: b :: l) ≠ 0 := fun z E e1 e2 => ⟨E, e1, by rw [shortSides_use]; omega⟩
      by_cases hz : ∃ z ∈ I, C z s(x, b) ∧ ∀ E, C z E → modesUse E (b :: l) = 0
      · obtain ⟨z, z1, z2, z3⟩ := hz
        obtain ⟨S, s1, s2, s3⟩ := h z z1 A x b l hP z2 z3
        refine ⟨S, s1, s2, fun w hw => ?_⟩
        have e1 : (I.filter fun z => ∃ E, C z E ∧ modesUse E (x :: b :: l) ≠ 0) = insert z (I.filter fun z => ∃ E, C z E ∧ modesUse E (b :: l) ≠ 0) := by
          ext z'
          rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
          constructor
          · rintro ⟨i1, E, i2, i3⟩
            by_cases h0 : modesUse E (b :: l) = 0
            · left
              rw [shortSides_use, h0] at i3
              by_cases hx : s(x, b) = E
              · exact hC z' i1 z z1 E i2 (hx ▸ z2)
              · simp [hx] at i3
            · exact Or.inr ⟨i1, E, i2, h0⟩
          · rintro (rfl | ⟨i1, E, i2, i3⟩)
            · exact ⟨z1, _, z2, by rw [shortSides_use, ite_eq_left rfl]; omega⟩
            · exact ⟨i1, up z' E i2 i3⟩
        rw [e1, Finset.sum_insert fun hm => by obtain ⟨E, i2, i3⟩ := (Finset.mem_filter.1 hm).2; exact i3 (z3 E i2)]
        linarith [s3 w hw]
      · push Not at hz
        refine ⟨fun _ _ => [x, b], fun _ => modes_online_const _, fun _ _ => rungs_pair h4.1, fun w _ => ?_⟩
        have e1 : (I.filter fun z => ∃ E, C z E ∧ modesUse E (x :: b :: l) ≠ 0) = I.filter fun z => ∃ E, C z E ∧ modesUse E (b :: l) ≠ 0 := by
          refine Finset.filter_congr fun z i1 => ⟨?_, fun ⟨E, i2, i3⟩ => up z E i2 i3⟩
          rintro ⟨E, i2, i3⟩
          by_cases h0 : modesUse E (b :: l) = 0
          · rw [shortSides_use, h0] at i3
            by_cases hx : s(x, b) = E
            · exact hz z i1 (hx ▸ i2)
            · simp [hx] at i3
          · exact ⟨E, i2, h0⟩
        rw [e1, rungs_pair_weight]
    obtain ⟨W, w1, w2, w3, w4⟩ := shortSides_walk hC h l (A ++ [x]) b (fun w => (W₀ w).dropLast ++ S (chordsSeen (A ++ [x]) (fun _ => 0) w) w) (by rw [hP]; simp)
      (shortSides_then h1 s1 (fun w => (h2 w).last) (fun ν w => (s2 ν w).head) h3) (fun w => (h2 w).glue (s2 _ w)) (fun w v hv => by
        rw [looks_glue_mem (h2 w).last (s2 _ w).head]
        rcases List.mem_append.1 hv with hv | hv
        · exact Or.inl (h3 w v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr (List.mem_of_getLast? (s2 _ w).last)) h4.2 h5
    refine ⟨W, w1, w2, w3, fun w hw => ?_⟩
    have a1 := w4 w hw
    have a2 := s3 w hw
    rw [looks_glue_weight w (h2 w).last (s2 _ w).head] at a1
    have e : walkWeight w (x :: b :: l) = w s(x, b) + walkWeight w (b :: l) := by simp only [walkWeight]
    rw [e]
    linarith

/-- **Look across, then take the cheaper of two parallel links**, where the ways across may lead over several columns. -/
theorem shortSides_cross {Ok : (Sym2 V → ℝ) → Prop} {u v u' v' : V} {l l' : List V} {D : ℝ} (h : BranchLink G B u v) (h1 : LooksWay G B u u' l) (h2 : BranchLink G B u' v')
    (h3 : LooksWay G B v' v l') (hl : ∀ w, Ok w → walkWeight w l ≤ D) (hl' : ∀ w, Ok w → walkWeight w l' ≤ D) :
    ∃ S, ModesOnline S ∧ (∀ w, LooksWay G B u v (S w)) ∧ ∀ w, Ok w → walkWeight w (S w) ≤ min (w s(u, v)) (w s(u', v')) + 2 * D := by
  refine looks_step h1 (fun _ => 0) (Good := fun w L => Ok w → walkWeight w L ≤ min (w s(u, v)) (w s(u', v')) + 2 * D) fun ν => ?_
  have e : ∀ w : Sym2 V → ℝ, chordsSeen l (fun _ => 0) w = ν → ν s(u', v') = w s(u', v') ∧ ν s(u, v) = w s(u, v) := fun w hw => by
    rw [← hw]; exact ⟨looks_seen (List.mem_of_getLast? h1.last) (by simp), looks_seen (List.mem_of_mem_head? h1.head) (by simp)⟩
  by_cases hν : ν s(u', v') ≤ ν s(u, v)
  · refine ⟨fun _ => [u', v'].dropLast ++ l', modes_online_const _, fun _ => (rungs_pair h2).glue h3, fun w hw hok => ?_⟩
    rw [(e w hw).1, (e w hw).2] at hν
    rw [min_eq_right hν, looks_glue_weight w h1.last (by rfl), looks_glue_weight w (p := v') (by rfl) h3.head, rungs_pair_weight]
    linarith [hl w hok, hl' w hok]
  · refine ⟨fun _ => l.reverse.dropLast ++ [u, v], modes_online_const _, fun _ => (ladders_reverse h1).glue (rungs_pair h), fun w hw hok => ?_⟩
    rw [(e w hw).1, (e w hw).2] at hν
    rw [min_eq_left (not_le.1 hν).le, looks_glue_weight w h1.last ((ladders_reverse h1).glue (rungs_pair h)).head, looks_glue_weight w (ladders_reverse h1).last (by rfl), looks_reverse, rungs_pair_weight]
    linarith [hl w hok]

end Walk

/-! ## The last crossing of a piece comes after a look at all its rungs -/

section Piece

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {g e : V} {P : List V}

/-- **Before the last rung of a piece is crossed, all its rungs have been seen**, for any two end nodes.  The piece `u, …, v` lies between two gaps at which the walk leaves out a side link (or the ends of
the ladder).  After its last rung there the walk stays on the new side of the piece, because it leaves and enters the piece on one side only at each end.  So all nodes of the old side were visited before. -/
theorem shortSides_seen (H : RungsLadder G B K c) (hP : ModesTour G B g e P) {A R : List V} {f₀ : Bool} {i u v : ℕ} (hd : P = A ++ c f₀ i :: c (!f₀) i :: R) (hui : u ≤ i) (hiv : i ≤ v) (hv : v ≤ K)
    (hl : u = 0 ∨ ∃ j, j + 1 = u ∧ ∃ a, longRungsUse c P (some a, j) = 0) (hr : v = K ∨ ∃ a, longRungsUse c P (some a, v) = 0)
    (hlast : ∀ k, u ≤ k → k ≤ v → modesUse (oppositeEdge c (none, k)) (c (!f₀) i :: R) = 0) {k : ℕ} (hk : u ≤ k) (hk' : k ≤ v) : c f₀ k ∈ A ++ [c f₀ i] := by
  obtain ⟨a, ha⟩ : ∃ a, v < K → longRungsUse c P (some a, v) = 0 := by
    rcases hr with h | ⟨a, h⟩
    · exact ⟨false, fun h' => by omega⟩
    · exact ⟨a, fun _ => h⟩
  obtain ⟨b, hb⟩ : ∃ b, ∀ j, j + 1 = u → longRungsUse c P (some b, j) = 0 := by
    rcases hl with h | ⟨j, hj, b, h⟩
    · exact ⟨false, fun j hj => by omega⟩
    · exact ⟨b, fun j' hj' => by rw [show j' = j by omega]; exact h⟩
  have hd' : P = (A ++ [c f₀ i]) ++ c (!f₀) i :: R := by rw [hd]; simp
  have rest : ∀ x, longRungsUse c P x = 0 → modesUse (oppositeEdge c x) (c (!f₀) i :: R) = 0 := fun x hx => by
    have := shortSides_use_le (oppositeEdge c x) (c (!f₀) i :: R) (A ++ [c f₀ i])
    rw [← hd'] at this
    unfold longRungsUse at hx
    omega
  obtain ⟨Q, q1, q2, q3⟩ : ∃ Q : Bool → ℕ → Prop, (∀ f x, x < u → (Q f x ↔ b = f₀)) ∧ (∀ f x, u ≤ x → x ≤ v → (Q f x ↔ f = !f₀)) ∧ ∀ f x, v < x → (Q f x ↔ a = f₀) := by
    refine ⟨fun f x => if x < u then b = f₀ else if x ≤ v then f = !f₀ else a = f₀, fun f x hx => ?_, fun f x h1 h2 => ?_, fun f x hx => ?_⟩
    · simp only [hx, ↓reduceIte]
    · simp only [Nat.not_lt.2 h1, h2, ↓reduceIte]
    · simp only [show ¬ x < u by omega, show ¬ x ≤ v by omega, ↓reduceIte]
  by_contra hn
  have hm : c f₀ k ∈ c (!f₀) i :: R := by
    have := (hP.mem _).2 (H.node f₀ (hk'.trans hv))
    rw [hd'] at this
    exact (List.mem_append.1 this).resolve_left hn
  have hc : (c (!f₀) i :: R).IsChain (BranchLink G B) := by
    have := hP.chain
    rw [hd'] at this
    exact (List.isChain_append.1 this).2.1
  have := ladders_side (opposite_cut H Q) R (c (!f₀) i) hc (fun E hE => by
    obtain ⟨⟨x, m⟩, hx, rfl⟩ := Finset.mem_image.1 hE
    obtain ⟨h1, h2⟩ := opposite_mem_cut.1 hx
    rw [opposite_links] at h1
    rcases x with _ | f
    · simp only [oppositeTail, oppositeHead] at h2
      by_cases h3 : m < u
      · exact absurd ((q1 _ _ h3).trans (q1 _ _ h3).symm) h2
      · by_cases h4 : m ≤ v
        · exact hlast m (by omega) h4
        · exact absurd ((q3 _ _ (by omega)).trans (q3 _ _ (by omega)).symm) h2
    · simp only [oppositeTail, oppositeHead] at h2
      have hmK : m < K := by simpa using h1.2
      rcases Nat.lt_trichotomy (m + 1) u with h3 | h3 | h3
      · exact absurd ((q1 _ _ (by omega)).trans (q1 _ _ h3).symm) h2
      · rw [q1 f m (by omega), q2 f (m + 1) (by omega) (by omega)] at h2
        have hf : f = b := by revert h2; cases f <;> cases b <;> cases f₀ <;> simp
        rw [hf]; exact rest _ (hb m h3)
      · by_cases h4 : m < v
        · exact absurd ((q2 _ _ (by omega) h4.le).trans (q2 _ _ (by omega) h4).symm) h2
        · by_cases h5 : m = v
          · rw [q2 f m (by omega) h5.le, q3 f (m + 1) (by omega)] at h2
            have hf : f = a := by revert h2; cases f <;> cases a <;> cases f₀ <;> simp
            rw [hf, h5]; exact rest _ (ha (h5 ▸ hmK))
          · exact absurd ((q3 _ _ (by omega)).trans (q3 _ _ (by omega)).symm) h2) _ hm
  rw [opposite_set H (hiv.trans hv), opposite_set H (hk'.trans hv), q2 _ _ hui hiv, q2 _ _ hk hk'] at this
  simp at this

omit [DecidableEq V] in
/-- From one node of column `i` to the other by way of the rung `k` in the same piece. -/
theorem shortSides_detour (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (f₀ : Bool) {i k u v : ℕ} (hi : u ≤ i) (hi' : i ≤ v) (hk : u ≤ k) (hk' : k ≤ v) (hv : v ≤ K) :
    ∃ l, LooksWay G B (c f₀ i) (c (!f₀) i) l ∧ ∀ w, ChordsOk G B lo θ w → walkWeight w l ≤ rungsRung c w k + θ * ∑ j ∈ Finset.Ico u v, rungsBoth c lo j := by
  have legs : ∀ p q, u ≤ p → q ≤ v → ∀ w, ChordsOk G B lo θ w → ∑ m ∈ Finset.range K, (if p ≤ m ∧ m < q then rungsSide c w f₀ m else 0) +
      ∑ m ∈ Finset.range K, (if p ≤ m ∧ m < q then rungsSide c w (!f₀) m else 0) ≤ θ * ∑ j ∈ Finset.Ico u v, rungsBoth c lo j := fun p q hp hq w hw => by
    obtain ⟨ws, -⟩ := H.ok hlo hw
    have b0 : ∀ j < K, 0 ≤ rungsBoth c w j := fun j hj => add_nonneg ((ws false j hj).1.le.trans (ws false j hj).2.1) ((ws true j hj).1.le.trans (ws true j hj).2.1)
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    calc _ = ∑ m ∈ Finset.range K, if p ≤ m ∧ m < q then rungsBoth c w m else 0 := Finset.sum_congr rfl fun m _ => by
            split_ifs
            · rw [rungs_both w f₀]
            · simp
      _ = ∑ m ∈ (Finset.range K).filter fun m => p ≤ m ∧ m < q, rungsBoth c w m := (Finset.sum_filter _ _).symm
      _ ≤ ∑ m ∈ Finset.Ico u v, rungsBoth c w m := Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by
            rw [Finset.mem_filter] at hm; exact Finset.mem_Ico.2 ⟨by omega, by omega⟩) fun m hm _ => b0 m (by have := Finset.mem_Ico.1 hm; omega)
      _ ≤ _ := Finset.sum_le_sum fun m hm => by
            have hm := Finset.mem_Ico.1 hm
            have y1 := (ws false m (by omega)).2.2
            have y2 := (ws true m (by omega)).2.2
            unfold rungsBoth
            linarith
  have hr := rungs_pair (H.rung f₀ (hk'.trans hv))
  rcases Nat.le_total i k with h | h
  · obtain ⟨l1, a1, -, a3, -⟩ := unevenSides_leg H f₀ h (hk'.trans hv)
    obtain ⟨l2, -, b2, b3, -⟩ := unevenSides_leg H (!f₀) h (hk'.trans hv)
    obtain ⟨M, m1, m2, -⟩ := longRungs_glue a1 hr
    obtain ⟨N, n1, n2, -⟩ := longRungs_glue m1 b2
    refine ⟨N, n1, fun w hw => ?_⟩
    rw [n2, m2, rungs_pair_weight, rungs_rung w, looks_reverse, a3, b3]
    linarith [legs i k hi hk' w hw]
  · obtain ⟨l1, -, a2, a3, -⟩ := unevenSides_leg H f₀ h (hi'.trans hv)
    obtain ⟨l2, b1, -, b3, -⟩ := unevenSides_leg H (!f₀) h (hi'.trans hv)
    obtain ⟨M, m1, m2, -⟩ := longRungs_glue a2 hr
    obtain ⟨N, n1, n2, -⟩ := longRungs_glue m1 b1
    refine ⟨N, n1, fun w hw => ?_⟩
    rw [n2, m2, rungs_pair_weight, rungs_rung w, looks_reverse, a3, b3]
    linarith [legs k i hk hi' w hw]

/-- The rungs of the piece `u, …, v`. -/
def ShortSidesRungs (c : Bool → ℕ → V) (u v : ℕ) (E : Sym2 V) : Prop := ∃ k, u ≤ k ∧ k ≤ v ∧ E = oppositeEdge c (none, k)

/-- **The last crossing of a piece is chosen after all its rungs have been seen.**  It never costs more than the rung of the fixed walk, and it saves what that rung costs more than any other rung of the
piece, up to `2θ` times the side links of the piece. -/
theorem shortSides_rung (H : RungsLadder G B K c) (hθ : 1 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hP : ModesTour G B g e P) {u v : ℕ} (huv : u ≤ v) (hv : v ≤ K)
    (hl : u = 0 ∨ ∃ j, j + 1 = u ∧ ∃ a, longRungsUse c P (some a, j) = 0) (hr : v = K ∨ ∃ a, longRungsUse c P (some a, v) = 0) :
    ∃ τ : (Sym2 V → ℝ) → ℝ, (∀ w, 0 ≤ τ w) ∧ (∃ i, u ≤ i ∧ i ≤ v ∧ longRungsUse c P (none, i) ≠ 0 ∧
      ∀ w, ∀ k, u ≤ k → k ≤ v → rungsRung c w i - rungsRung c w k - 2 * θ * ∑ j ∈ Finset.Ico u v, rungsBoth c lo j ≤ τ w) ∧
      ∀ A x b R, P = A ++ x :: b :: R → ShortSidesRungs c u v s(x, b) → (∀ E, ShortSidesRungs c u v E → modesUse E (b :: R) = 0) →
        ∃ S : (Sym2 V → ℝ) → (Sym2 V → ℝ) → List V, (∀ ν, ModesOnline (S ν)) ∧ (∀ ν w, LooksWay G B x b (S ν w)) ∧
          ∀ w, ChordsOk G B lo θ w → walkWeight w (S (chordsSeen (A ++ [x]) (fun _ => 0) w) w) + τ w ≤ w s(x, b) := by
  classical
  have hit : ∃ E, ShortSidesRungs c u v E ∧ modesUse E P ≠ 0 := by
    obtain ⟨a, ha⟩ : ∃ a, v < K → longRungsUse c P (some a, v) = 0 := by
      rcases hr with h | ⟨a, h⟩
      · exact ⟨false, fun h' => by omega⟩
      · exact ⟨a, fun _ => h⟩
    obtain ⟨b, hb⟩ : ∃ b, ∀ j, j + 1 = u → longRungsUse c P (some b, j) = 0 := by
      rcases hl with h | ⟨j, hj, b, h⟩
      · exact ⟨false, fun j hj => by omega⟩
      · exact ⟨b, fun j' hj' => by rw [show j' = j by omega]; exact h⟩
    obtain ⟨k, k1, k2, k3⟩ := unevenSides_between H hP huv hv ha hb
    exact ⟨_, ⟨k, k1, k2, rfl⟩, k3⟩
  obtain ⟨A, x, b, R, hd, ⟨i, i1, i2, i3⟩, hlast⟩ := shortSides_last (ShortSidesRungs c u v) P hit
  obtain ⟨f₀, rfl, rfl⟩ : ∃ f₀, x = c f₀ i ∧ b = c (!f₀) i := by
    rcases Sym2.eq_iff.1 i3 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨false, h1, h2⟩
    · exact ⟨true, h1, h2⟩
  have seen : ∀ k, u ≤ k → k ≤ v → c f₀ k ∈ A ++ [c f₀ i] := fun k k1 k2 =>
    shortSides_seen H hP hd i1 i2 hv hl hr (fun k k1 k2 => hlast _ ⟨k, k1, k2, rfl⟩) k1 k2
  have hex : ∀ ν : Sym2 V → ℝ, ∃ k, (u ≤ k ∧ k ≤ v) ∧ ∀ j, u ≤ j → j ≤ v → rungsRung c ν k ≤ rungsRung c ν j := fun ν => by
    obtain ⟨k, hk, h⟩ := Finset.exists_min_image (Finset.Icc u v) (rungsRung c ν) ⟨u, Finset.mem_Icc.2 ⟨le_rfl, huv⟩⟩
    exact ⟨k, Finset.mem_Icc.1 hk, fun j j1 j2 => h j (Finset.mem_Icc.2 ⟨j1, j2⟩)⟩
  choose k hk hkm using hex
  have alt := fun k (hk : u ≤ k ∧ k ≤ v) => shortSides_detour (θ := θ) H hlo f₀ i1 i2 hk.1 hk.2 hv
  choose! N n1 n2 using alt
  set X := ∑ j ∈ Finset.Ico u v, rungsBoth c lo j with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun j hj => by
    have hj := Finset.mem_Ico.1 hj
    exact add_nonneg (hlo _ _ (H.side false (by omega : j < K))).le (hlo _ _ (H.side true (by omega : j < K))).le
  set sn : (Sym2 V → ℝ) → Sym2 V → ℝ := chordsSeen (A ++ [c f₀ i]) (fun _ => 0) with hsn
  have sr : ∀ w j, u ≤ j → j ≤ v → rungsRung c (sn w) j = rungsRung c w j := fun w j j1 j2 => by
    have h : chordsSeen (A ++ [c f₀ i]) (fun _ => 0) w s(c false j, c true j) = w s(c false j, c true j) := looks_seen (seen j j1 j2) (by cases f₀ <;> simp)
    exact h
  refine ⟨fun w => max 0 (rungsRung c w i - rungsRung c w (k (sn w)) - θ * X), fun w => le_max_left _ _, ⟨i, i1, i2, ?_, fun w j j1 j2 => ?_⟩, fun A' x' b' R' hd' hx' hlast' => ?_⟩
  · have := shortSides_use_le (oppositeEdge c (none, i)) (c f₀ i :: c (!f₀) i :: R) A
    rw [← hd, shortSides_use, ite_eq_left i3] at this
    unfold longRungsUse
    omega
  · refine le_trans ?_ (le_max_right _ _)
    have h1 := hkm (sn w) j j1 j2
    rw [sr w _ (hk _).1 (hk _).2, sr w _ j1 j2] at h1
    have h2 : 0 ≤ θ * X := mul_nonneg (by linarith) hX0
    linarith
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := shortSides_last_unique (ShortSidesRungs c u v) A A' _ _ x' b' R R' (hd.symm.trans hd') ⟨i, i1, i2, i3⟩ hx' hlast hlast'
    refine ⟨fun ν _ => if rungsRung c ν (k ν) + θ * X ≤ rungsRung c ν i then N (k ν) else [c f₀ i, c (!f₀) i], fun ν => modes_online_const _, fun ν _ => ?_, fun w hw => ?_⟩
    · show LooksWay G B _ _ (if rungsRung c ν (k ν) + θ * X ≤ rungsRung c ν i then N (k ν) else [c f₀ i, c (!f₀) i])
      split_ifs
      · exact n1 _ (hk ν)
      · exact rungs_pair (H.rung f₀ (i2.trans hv))
    · show walkWeight w (if rungsRung c (sn w) (k (sn w)) + θ * X ≤ rungsRung c (sn w) i then N (k (sn w)) else [c f₀ i, c (!f₀) i]) + max 0 (rungsRung c w i - rungsRung c w (k (sn w)) - θ * X) ≤ _
      rw [sr w _ (hk _).1 (hk _).2, sr w _ i1 i2, rungs_rung w f₀ i]
      split_ifs with h
      · rw [max_eq_right (by linarith)]
        linarith [n2 _ (hk (sn w)) w hw]
      · rw [max_eq_left (by linarith), rungs_pair_weight, rungs_rung w f₀ i, add_zero]

end Piece

/-! ## The plan for a walk between any two nodes -/

section Part

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {S : ℕ → Prop} {D : ℕ → ℝ} {g e : V} {P : List V}

/-- **The plan with all savings of `UnevenSidesPart`, for a fixed walk `P` between any two nodes of the ladder.**  `P` need not be of least weight.  At the last use of a side link of a gap with short ways across the
robot looks at the other side; at the last crossing of a piece it takes the cheapest rung of the piece. -/
theorem shortSides_part (H : RungsLadder G B K c) (hθ : 1 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b))
    (hS : ∀ j < K, S j → ∀ i, i = j ∨ i = j + 1 → ∀ f, ∃ l, LooksWay G B (c f i) (c (!f) i) l ∧ ∀ w, ChordsOk G B lo θ w → walkWeight w l ≤ D j) (hP : ModesTour G B g e P) :
    ∃ n W T, UnevenSidesPart G B c lo θ S D 0 K g e (walkWeight lo P) n W T := by
  classical
  set n : Option Bool → ℕ → ℕ := fun x i => longRungsUse c P (x, i) with hn
  set Q : ℕ → Prop := fun j => ∃ a, n (some a) j = 0 with hQ
  have sums : ∀ w, unevenSidesSum c w n 0 K = walkWeight w P := fun w => by
    rw [longRungs_weight H w hP]
    unfold unevenSidesSum
    simp only [← Finset.range_eq_Ico, hn]
  -- the piece that ends in column `v`
  have hU : ∀ v, ∃ u ≤ v, (u = 0 ∨ ∃ i, i + 1 = u ∧ Q i) ∧ ∀ i, u ≤ i → i < v → ¬ Q i := fun v => by
    obtain ⟨u, -, h2, h3, h4⟩ := unevenSides_before Q (Nat.zero_le v) (Or.inl rfl)
    exact ⟨u, h2, h3, h4⟩
  choose U u1 u2 u3 using hU
  have hT : ∀ v, ∃ τ : (Sym2 V → ℝ) → ℝ, (∀ w, 0 ≤ τ w) ∧ (¬ (v ≤ K ∧ (v = K ∨ Q v)) → ∀ w, τ w = 0) ∧ (v ≤ K → (v = K ∨ Q v) → (∃ i, U v ≤ i ∧ i ≤ v ∧ longRungsUse c P (none, i) ≠ 0 ∧
      ∀ w, ∀ k, U v ≤ k → k ≤ v → rungsRung c w i - rungsRung c w k - 2 * θ * ∑ j ∈ Finset.Ico (U v) v, rungsBoth c lo j ≤ τ w) ∧
      ∀ A x b R, P = A ++ x :: b :: R → ShortSidesRungs c (U v) v s(x, b) → (∀ E, ShortSidesRungs c (U v) v E → modesUse E (b :: R) = 0) →
        ∃ S : (Sym2 V → ℝ) → (Sym2 V → ℝ) → List V, (∀ ν, ModesOnline (S ν)) ∧ (∀ ν w, LooksWay G B x b (S ν w)) ∧
          ∀ w, ChordsOk G B lo θ w → walkWeight w (S (chordsSeen (A ++ [x]) (fun _ => 0) w) w) + τ w ≤ w s(x, b)) := fun v => by
    by_cases h : v ≤ K ∧ (v = K ∨ Q v)
    · obtain ⟨τ, t1, t2, t3⟩ := shortSides_rung H hθ hlo hP (u1 v) h.1 (u2 v) h.2
      exact ⟨τ, t1, fun h' => absurd h h', fun _ _ => ⟨t2, t3⟩⟩
    · exact ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose T t0 t1 t2 using hT
  have inj := opposite_edge_inj H
  have mr : ∀ {k}, k ≤ K → ((none : Option Bool), k) ∈ (oppositeLinks K : Set (Option Bool × ℕ)) := fun hk => Finset.mem_coe.2 (opposite_links.2 ⟨hk, Or.inl rfl⟩)
  have ms : ∀ {f j}, j < K → (some f, j) ∈ (oppositeLinks K : Set (Option Bool × ℕ)) := fun hj => Finset.mem_coe.2 (opposite_links.2 ⟨hj.le, Or.inr hj⟩)
  set I : Finset (ℕ ⊕ ℕ) := ((Finset.range (K + 1)).filter fun v => v = K ∨ Q v).disjSum ((Finset.range K).filter fun j => S j ∧ Q j) with hI
  let C : ℕ ⊕ ℕ → Sym2 V → Prop := Sum.elim (fun v => ShortSidesRungs c (U v) v) fun j E => ∃ f, E = oppositeEdge c (some f, j)
  let τ : ℕ ⊕ ℕ → (Sym2 V → ℝ) → ℝ := Sum.elim T fun j w => unevenSidesSave S D c w n j
  have il : ∀ {v}, Sum.inl v ∈ I ↔ v ≤ K ∧ (v = K ∨ Q v) := fun {v} => by rw [hI, Finset.inl_mem_disjSum, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  have ir : ∀ {j}, Sum.inr j ∈ I ↔ j < K ∧ S j ∧ Q j := fun {j} => by rw [hI, Finset.inr_mem_disjSum, Finset.mem_filter, Finset.mem_range]
  have disj : ∀ v v' k, v < v' → v ≤ K → v' ≤ K → (v = K ∨ Q v) → k ≤ v → U v' ≤ k → False := fun v v' k h1 h2 h3 h4 h5 h6 =>
    h4.elim (fun h => by omega) (u3 v' v (by omega) h1)
  have hC : ∀ z ∈ I, ∀ z' ∈ I, ∀ E, C z E → C z' E → z = z' := by
    rintro (v | j) hz (v' | j') hz' E h1 h2
    · obtain ⟨k, k1, k2, rfl⟩ := h1
      obtain ⟨k', k1', k2', h2⟩ := h2
      obtain ⟨a1, a2⟩ := il.1 hz
      obtain ⟨b1, b2⟩ := il.1 hz'
      obtain rfl : k = k' := (Prod.ext_iff.1 (inj (mr (k2.trans a1)) (mr (k2'.trans b1)) h2)).2
      rcases Nat.lt_trichotomy v v' with h | h | h
      · exact (disj v v' k h a1 b1 a2 k2 k1').elim
      · rw [h]
      · exact (disj v' v k h b1 a1 b2 k2' k1).elim
    · obtain ⟨k, k1, k2, rfl⟩ := h1
      obtain ⟨f, h2⟩ := h2
      exact absurd (Prod.ext_iff.1 (inj (mr (k2.trans (il.1 hz).1)) (ms (ir.1 hz').1) h2)).1 (by simp)
    · obtain ⟨f, rfl⟩ := h1
      obtain ⟨k, k1, k2, h2⟩ := h2
      exact absurd (Prod.ext_iff.1 (inj (ms (ir.1 hz).1) (mr (k2.trans (il.1 hz').1)) h2)).1 (by simp)
    · obtain ⟨f, rfl⟩ := h1
      obtain ⟨f', h2⟩ := h2
      rw [show j = j' from (Prod.ext_iff.1 (inj (ms (ir.1 hz).1) (ms (ir.1 hz').1) h2)).2]
  have step : ∀ z ∈ I, ∀ A x b R, P = A ++ x :: b :: R → C z s(x, b) → (∀ E, C z E → modesUse E (b :: R) = 0) →
      ∃ S : (Sym2 V → ℝ) → (Sym2 V → ℝ) → List V, (∀ ν, ModesOnline (S ν)) ∧ (∀ ν w, LooksWay G B x b (S ν w)) ∧
        ∀ w, ChordsOk G B lo θ w → walkWeight w (S (chordsSeen (A ++ [x]) (fun _ => 0) w) w) + τ z w ≤ w s(x, b) := by
    rintro (v | j) hz A x b R hd hx hlast
    · exact (t2 v (il.1 hz).1 (il.1 hz).2).2 A x b R hd hx hlast
    · obtain ⟨hj, hs, a, ha⟩ := ir.1 hz
      obtain ⟨f, hf⟩ := hx
      have hfu : n (some f) j ≠ 0 := by
        have := shortSides_use_le (oppositeEdge c (some f, j)) (x :: b :: R) A
        rw [← hd, shortSides_use, ite_eq_left hf] at this
        simp only [hn, longRungsUse]
        omega
      have hfa : n (some (!f)) j = 0 := by
        rcases Bool.eq_or_eq_not a f with rfl | rfl
        · exact absurd ha hfu
        · exact ha
      have sv : ∀ w, τ (Sum.inr j) w = rungsSide c w f j - min (rungsSide c w f j) (rungsSide c w (!f) j) - 2 * D j := fun w => by
        show unevenSidesSave S D c w n j = _
        unfold unevenSidesSave
        rw [ite_eq_left hs]
        cases f
        · exact ite_eq_left hfa
        · exact (ite_eq_right hfu).trans (ite_eq_left hfa)
      obtain ⟨l1, p1, p2⟩ := hS j hj hs j (Or.inl rfl) f
      obtain ⟨l2, q1, q2⟩ := hS j hj hs (j + 1) (Or.inr rfl) (!f)
      obtain ⟨l3, r1, r2⟩ := hS j hj hs (j + 1) (Or.inr rfl) f
      obtain ⟨l4, s1, s2⟩ := hS j hj hs j (Or.inl rfl) (!f)
      rw [Bool.not_not] at q1 s1
      rcases Sym2.eq_iff.1 hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨L, k1, k2, k3⟩ := shortSides_cross (H.side f hj) p1 (H.side (!f) hj) q1 p2 q2
        refine ⟨fun _ => L, fun _ => k1, fun _ => k2, fun w hw => ?_⟩
        have := k3 w hw
        rw [sv w]
        simp only [oppositeTail, oppositeHead]
        unfold rungsSide
        linarith
      · obtain ⟨L, k1, k2, k3⟩ := shortSides_cross (looks_symm (H.side f hj)) r1 (looks_symm (H.side (!f) hj)) s1 r2 s2
        refine ⟨fun _ => L, fun _ => k1, fun _ => k2, fun w hw => ?_⟩
        have := k3 w hw
        rw [sv w]
        simp only [oppositeTail, oppositeHead]
        rw [Sym2.eq_swap, Sym2.eq_swap (a := c (!f) (j + 1))] at this
        rw [Sym2.eq_swap (a := c f (j + 1))]
        unfold rungsSide
        linarith
  have hits : ∀ z ∈ I, ∃ E, C z E ∧ modesUse E P ≠ 0 := by
    rintro (v | j) hz
    · obtain ⟨⟨i, i1, i2, i3, -⟩, -⟩ := t2 v (il.1 hz).1 (il.1 hz).2
      exact ⟨_, ⟨i, i1, i2, rfl⟩, i3⟩
    · obtain ⟨a, ha⟩ := longRungs_gap H hP (ir.1 hz).1
      exact ⟨_, ⟨a, rfl⟩, ha⟩
  obtain ⟨W, w1, w2, w3, w4⟩ : ∃ W, ModesOnline W ∧ (∀ w, LooksWay G B g e (W w)) ∧ (∀ w, ∀ v ∈ P, v ∈ W w) ∧
      ∀ w, ChordsOk G B lo θ w → walkWeight w (W w) + ∑ z ∈ I, τ z w ≤ walkWeight w P := by
    obtain ⟨l, rfl⟩ : ∃ l, P = g :: l := by
      have := hP.head
      cases P with
      | nil => simp at this
      | cons x l => exact ⟨l, by rw [show x = g by simpa using this]⟩
    obtain ⟨W, w1, w2, w3, w4⟩ := shortSides_walk hC step l [] g (fun _ => [g]) rfl (modes_online_const _)
      (fun _ => ⟨rfl, rfl, List.isChain_singleton _, fun v hv => by rw [List.mem_singleton.1 hv]; exact (hP.mem g).1 (by simp)⟩) (fun _ v hv => hv) hP.chain hP.last
    refine ⟨W, w1, w2, w3, fun w hw => ?_⟩
    have := w4 w hw
    rw [Finset.filter_true_of_mem hits] at this
    simpa [walkWeight] using this
  refine ⟨n, W, fun w i => T i w, w1, w2, fun w a i _ hi => w3 w _ ((hP.mem _).2 (H.node a hi)), fun w i => t0 i w, (sums lo).le, fun w hw => ?_, fun i _ hi => longRungs_gap H hP hi, ?_⟩
  · rw [sums w]
    refine le_trans (le_of_eq ?_) (w4 w hw)
    have e1 : ∑ i ∈ Finset.Ico 0 (K + 1), T i w = ∑ i ∈ (Finset.range (K + 1)).filter fun v => v = K ∨ Q v, T i w := by
      rw [← Finset.range_eq_Ico]
      refine (Finset.sum_filter_of_ne fun i _ h => ?_).symm
      by_contra h'
      exact h (t1 i (fun h'' => h' h''.2) w)
    have e2 : ∑ j ∈ Finset.Ico 0 K, unevenSidesSave S D c w n j = ∑ j ∈ (Finset.range K).filter fun j => S j ∧ Q j, unevenSidesSave S D c w n j := by
      rw [← Finset.range_eq_Ico]
      refine (Finset.sum_filter_of_ne fun j _ h => ?_).symm
      by_contra h'
      apply h
      unfold unevenSidesSave
      by_cases hs : S j
      · exact (ite_eq_left hs).trans ((ite_eq_right fun h => h' ⟨hs, _, h⟩).trans (ite_eq_right fun h => h' ⟨hs, _, h⟩))
      · exact ite_eq_right hs
    rw [e1, e2, hI, Finset.sum_disjSum, add_assoc]
    rfl
  · intro u v _ huv hv hu hv' hall
    obtain rfl : u = U v := by
      rcases Nat.lt_trichotomy u (U v) with h | h | h
      · rcases u2 v with h0 | ⟨i, h1, a, h2⟩
        · omega
        · exact absurd h2 (hall i (by omega) (by have := u1 v; omega) a)
      · exact h
      · rcases hu with h0 | ⟨i, h1, h2⟩
        · omega
        · exact absurd h2 (u3 v i (by omega) (by omega))
    obtain ⟨⟨i, i1, i2, i3, i4⟩, -⟩ := t2 v hv hv'
    exact Or.inr ⟨i, i1, i2, i3, i4⟩

end Part

/-! ## The ratio, for `s` and `t` in any two columns -/

section Ratio

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {lo : Sym2 V → ℝ} {θ ρ : ℝ} {g e : V}

/-- **The gain against every offline walk, for walks between any two nodes of the ladder**: `unevenSidesUnit θ ρ` times the sum of the shorter side links. -/
theorem shortSides_gain [DecidableEq V] {K : ℕ} {c : Bool → ℕ → V} {P : List V} (H : RungsLadder G B K c) (hθ : 1 < θ) (hρ : 1 ≤ ρ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b))
    (hside : ∀ f, ∀ j < K, rungsSide c lo f j ≤ ρ * rungsSide c lo (!f) j) (hP : ModesTour G B g e P) (hmin : ∀ Q, ModesTour G B g e Q → walkWeight lo P ≤ walkWeight lo Q) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B g e (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z →
      walkWeight w (W w) + unevenSidesUnit θ ρ * ∑ j ∈ Finset.range K, unevenSidesMin c lo j ≤ θ * walkWeight w Z :=
  unevenSides_gain_of_part H hθ hρ hlo hside hmin fun _ _ hS => shortSides_part H hθ.le hlo hS hP

/-- **A ladder in which the two side links of every gap have lower ends within the factor `ρ`.**  Nothing is asked of different gaps, of the rungs, of the number of columns, of the upper ends, or of the
columns in which a walk starts and ends. -/
def ShortSides (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (ρ : ℝ) : Prop :=
  ∃ (K : ℕ) (c : Bool → ℕ → V), RungsLadder G B K c ∧ ∀ f, ∀ j < K, rungsSide c lo f j ≤ ρ * rungsSide c lo (!f) j

/-- The class of `EstimatesUnevenSides` is the part with `g` and `e` in opposite end columns. -/
theorem shortSides_of_uneven (h : UnevenSides G B lo ρ g e) : ShortSides G B lo ρ ∧ g ∈ B ∧ e ∈ B := by
  obtain ⟨K, c, p, q, H, rfl, rfl, hside⟩ := h
  exact ⟨⟨K, c, H, hside⟩, H.node p (Nat.zero_le K), H.node q le_rfl⟩

/-- **A plan with ratio `θ - c(θ, ρ)` between any two nodes `g` and `e`**, with the same `c` as for opposite end columns, for every number of rungs. -/
theorem ShortSides.plan [Fintype V] [DecidableEq V] (h : ShortSides G B lo ρ) (hg : g ∈ B) (he : e ∈ B) (hθ : 1 < θ) (hρ : 1 ≤ ρ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - unevenSidesGain θ ρ) W := by
  obtain ⟨K, c, H, hside⟩ := h
  obtain ⟨a, k, hk, rfl⟩ := (H.mem g).1 hg
  obtain ⟨b, l, hl, rfl⟩ := (H.mem e).1 he
  exact unevenSides_plan_of_gain H hk hl hθ hρ hlo hside fun P hP hmin => shortSides_gain H hθ hρ hlo hside hP hmin

/-- The gain in numbers, for `5/3 ≤ θ ≤ 2`. -/
theorem shortSides_gain_num (hρ : 1 ≤ ρ) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) : 1 / (2700000 * (1 + ρ) ^ 2) ≤ unevenSidesGain θ ρ := by
  have hΛ : 0 < 1 + ρ := by linarith
  have ht : 0 < θ - 1 := by linarith
  have ht0 : 0 < θ := by linarith
  have e1 : unevenSidesGain θ ρ = (θ - 1) ^ 4 / (θ ^ 3 * (θ + 2) * (480 * (16 * θ + 4 * (θ - 1))) * (1 + ρ) ^ 2) := by
    unfold unevenSidesGain unevenSidesUnit unevenSidesShort
    field_simp
    ring
  have b1 : θ ^ 3 ≤ (5 / 2 * (θ - 1)) ^ 3 := pow_le_pow_left₀ ht0.le (by linarith) 3
  have b2 : θ ^ 3 * (θ + 2) ≤ (5 / 2 * (θ - 1)) ^ 3 * 4 := mul_le_mul b1 (by linarith) (by linarith) (by positivity)
  have b3 : θ ^ 3 * (θ + 2) * (480 * (16 * θ + 4 * (θ - 1))) ≤ (5 / 2 * (θ - 1)) ^ 3 * 4 * (480 * (44 * (θ - 1))) := mul_le_mul b2 (by linarith) (by linarith) (by positivity)
  have b4 : (5 / 2 * (θ - 1)) ^ 3 * 4 * (480 * (44 * (θ - 1))) ≤ (θ - 1) ^ 4 * 2700000 := by
    have : 0 ≤ (θ - 1) ^ 4 := by positivity
    nlinarith
  rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
  have b5 := mul_le_mul_of_nonneg_right (b3.trans b4) (sq_nonneg (1 + ρ))
  linarith

end Ratio

section Rule

variable {I : Instance} {ρ : ℝ}

/-- **The ratio of the rule `unevenSidesRule ρ` on ladders with `s` and `t` in any two columns** (also in one column): at most `ϑ - c(ϑ, ρ)`, for every number of rungs, rungs of any length, and any lengths
of different gaps.  On every instance its ratio is at most `ϑ` (`unevenSidesRule_solves`). -/
theorem shortSides_ratio (h : ShortSides I.known.G Finset.univ I.known.lo ρ) (hρ : 1 ≤ ρ) (hθ : 1 < I.known.vartheta) :
    Solves (unevenSidesRule ρ) I ∧ ratio (unevenSidesRule ρ) I ≤ I.known.vartheta - unevenSidesGain I.known.vartheta ρ := by
  have hex : ∃ W, ModesGlobal I.known (I.known.vartheta - unevenSidesGain I.known.vartheta ρ) W := by
    obtain ⟨W, hW⟩ := h.plan (Finset.mem_univ I.known.s) (Finset.mem_univ I.known.t) hθ hρ fun a b hab => I.known.lo_pos _ hab.1
    exact ⟨W, opposite_global le_rfl hW fun w hw a b hab => ⟨(hw _ hab.1).1, (hw _ hab.1).2.trans (hi_le_vartheta_mul I.known hab.1)⟩⟩
  have hW := Classical.choose_spec hex
  obtain ⟨h1, h2⟩ := modes_follow (A := unevenSidesRule ρ) hW.online (hW.tour I.w) fun v => by
    simp only [unevenSidesRule]; exact dite_eq_left hex
  exact ⟨h1, lowTheta_ratio_of_tours (by linarith [unevenSidesGain_le hθ hρ]) fun P hP => h2.trans (hW.cost I.w I.w_mem P hP)⟩

/-- **Below `min(ϑ, 2)` by `1/(2700000 (1 + ρ)²)` for `5/3 ≤ ϑ ≤ 2`**, whatever the number of rungs, their lengths, the lengths of different gaps, and the columns of `s` and `t`. -/
theorem shortSides_ratio_gain (h : ShortSides I.known.G Finset.univ I.known.lo ρ) (hρ : 1 ≤ ρ) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (unevenSidesRule ρ) I ≤ min I.known.vartheta 2 - 1 / (2700000 * (1 + ρ) ^ 2) := by
  have h3 := (shortSides_ratio h hρ (by linarith)).2
  have h4 := shortSides_gain_num hρ h1 h2
  rw [min_eq_left h2]
  linarith

end Rule

/-! ## Example: `s` and `t` anywhere in a ladder with very different gaps -/

section Example

variable {K : ℕ}

/-- **Gaps of length `1` and `v` in turn, rungs `1`, all with the factor `θ`, between any two nodes**: `s` in column `i` on the side `p`, `t` in column `j` on the side `q`. -/
noncomputable def shortSidesKnown (hK : 1 ≤ K) {θ v : ℝ} (hθ : 1 ≤ θ) (hv : 0 < v) (p q : Bool) (i j : ℕ) (hi : i ≤ K) (hj : j ≤ K) (hne : ¬ (p = q ∧ i = j)) : Known :=
  { oppositeKnown K hK true (unevenSidesOdd K) θ v hθ hv with
    s := rungsNode K p i
    t := rungsNode K q j
    s_ne_t := fun h => hne (rungsNode_inj hi hj h) }

/-- It has `ϑ = θ` and lies in the class with `ρ = 1`. -/
theorem shortSidesKnown_class (hK : 1 ≤ K) {θ v : ℝ} (hθ : 1 ≤ θ) (hv : 0 < v) (p q : Bool) (i j : ℕ) (hi : i ≤ K) (hj : j ≤ K) (hne : ¬ (p = q ∧ i = j)) :
    (shortSidesKnown hK hθ hv p q i j hi hj hne).vartheta = θ ∧
      ShortSides (shortSidesKnown hK hθ hv p q i j hi hj hne).G Finset.univ (shortSidesKnown hK hθ hv p q i j hi hj hne).lo 1 := by
  obtain ⟨k1, k2, -⟩ := unevenSides_alternating hK true hθ hv
  exact ⟨k1, (shortSides_of_uneven k2).1⟩

/-- **The ratio on it** is at most `min(θ, 2) - 1/10800000` for `5/3 ≤ θ ≤ 2`, for every `K ≥ 1`, every `v > 0`, any two different nodes `s` and `t`, and all true weights. -/
theorem shortSidesKnown_ratio (hK : 1 ≤ K) {θ v : ℝ} (hθ : 1 ≤ θ) (hv : 0 < v) (p q : Bool) (i j : ℕ) (hi : i ≤ K) (hj : j ≤ K) (hne : ¬ (p = q ∧ i = j)) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2)
    (I : Instance) (hI : I.known = shortSidesKnown hK hθ hv p q i j hi hj hne) : ratio (unevenSidesRule 1) I ≤ min θ 2 - 1 / 10800000 := by
  obtain ⟨k1, k2⟩ := shortSidesKnown_class hK hθ hv p q i j hi hj hne
  rw [← hI] at k1 k2
  have := shortSides_ratio_gain k2 le_rfl (by rw [k1]; exact h1) (by rw [k1]; exact h2)
  rw [k1] at this
  norm_num at this ⊢
  exact this

end Example

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesShortSides
