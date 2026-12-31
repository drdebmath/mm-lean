module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanAboveForceRow
@[expose] public section
/-!
# Online exploration, variant `estimates`: ladders with rungs `q ^ i`, `q > 1`: the fixed walk fails only after the robot has seen a loud link

Hub task #8143 (continues `EstimatesFanAboveForceRow`, #8128), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances and completions; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 1827/500` (`EstimatesFanAboveForce`).
**Item (1)**, a growing family that forces the ratio `2`, or a proof that such games stop: **not proved**.  (For games with at most `n` nodes such a proof is known: `EstimatesNested`, #7537, for `1 < ϑ < 2 + (1/7)^(n-1)/6`.)
**Item (2)**, a long pair for `q < 49/20`, `q ≠ 2`: **reduced to one state, not solved**.  **Item (3)**, `ϑ` from about `2 q` on: the same reduction, and a class of ladders with shorter links in full.

## Results

A ladder (`RungsLadder`) has the columns `0, …, N`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  A *completion* is a choice `w` of the true weights in their intervals.
In the instances here (`FanAboveForceLongLadder`) the lower ends are at most `q ^ j` for the side links of gap `j`, at least `q ^ i` for rung `i ≥ 1`, and at most `1` for rung `0`; every upper end is at most `θ` times the lower end; `s = (b, x)`, `t = (b', y)`.
So the theorems hold in particular if the upper ends are exactly `θ` times the lower ends, which is the largest set of completions; `fanAboveForceLong_exists` states `ϑ = θ`.
The walk is the fixed walk of `EstimatesFanAboveLast`: along the sides and over rung `0`; it passes each side link once or twice.

A **loud link** (`FanAboveForceLongLoud`), at the level `γ`, is a side link or rung `0` whose **own true weight** allows a long link or a long pair: its weight `z` is above `γ q ^ (j + 1)`, or the walk passes it twice and `2 z + θ L > γ (q ^ (j + 1) + q ^ (i + 1))` for the lower end `L` of a link of a later gap `i` that the walk passes once.  For rung `0` read `j = 0`; the pair counts only if `s` and `t` are on the same side.  Weights are **quiet** if no link is loud.

1. `fanAboveForceLong_ratio`: for every `q > 1` and **every `θ ≥ 1`**, one algorithm, the fixed walk, explores all completions, with ratio at most `β < 2` on every quiet one, whether the lower ends have a long pair or not.
2. `fanAboveForceLong_state`, `fanAboveForceLong_state_ratio`: **what is left is one state.**  The robot has followed the fixed walk and sees a loud link for the first time.  If it can go on from there with ratio `β` (`FanAboveForceLongAfter`), then there is a plan with ratio `β` for all completions.
3. `fanAboveForceLong_least`: for `θ ≤ γ q` a loud link is one that the walk passes twice, and its weight is above `q (γ (q + 1) - θ) / 2` times its size `q ^ j`.
   `fanAboveForceLong_two_ratio`: so for all `q ≥ 19/10` and `1 ≤ θ ≤ 15/4` the ratio is at most `3999/2000` on every completion where the links passed twice weigh at most `19/10` times their size; the links passed once may have any weight.
4. `fanAboveForceLong_rest`, `fanAboveForceLong_smaller`: what is left lies in `FanAboveForceRowRest`, all that is taken out is settled with one `β < 2` for given `q`, `θ`, `γ`, and it is strictly smaller.
5. `fanAboveForceLong_shorter`: **all completions**, every `q > 1`, every `θ ≥ 1`, `s` and `t` on different sides, if the side links are at most `ρ q ^ j` and rung `0` at most `ρ`, with `θ ρ ≤ γ q` and `θ ρ (q + 2) ≤ γ q (q + 1)`.
   `fanAboveForceLong_half`: for `q ≥ 3/2`, `2 < θ ≤ 15/4` (so also `θ ≥ 2 q`) and `ρ = 1/2` the ratio is at most `min(θ, 2) - 1/2000`.
6. `fanAboveForceLong_uniform`: one constant for all `q ≥ q₀ > 1` and all `θ ≤ Θ`; before, one constant was given for `q ≥ 19/10` only.

**What this does not say.**  The adversary chooses the completion.  So for an instance with a long pair, results 1 to 4 settle a part of its completions, not the instance: its game value may still be `2`.  Only result 5 settles whole instances, and not those with rung `0` of size exactly `1` for `θ > γ q`.

## Proof

*True weights* (`fanAboveForceLong_compare`).  A weight `w` between `lo` and `θ lo` also lies between `w / θ` and `θ (w / θ)`.  So on the side links and rung `0` the lower ends may be replaced by `w / θ`, and `fanAboveForceRow_compare` then speaks about `w` itself.  The other rungs keep their lower ends, because their size is needed from below.
*One state* (`fanAboveForceLong_join`).  That a link is loud depends on its own weight only.  So where a quiet completion and another one lead to different walks, the robot has just seen a link on which the two differ, and the two plans together are online.

*Why one look does not settle the state* (by hand, not in Lean).  Let `q` be near `12/5` and `θ = 15/4`, and let the robot turn round at a loud link `(b, j)`.  This costs nothing by itself.  If rung `j + 1` is then dear, the way back costs up to twice the cheapest known way between the two nodes of column `j`; this can be near `θ q ^ j / (q - 1)`, more than the slack of a tour that uses `(b, j)` once.  So a deeper tree of decisions is needed.

No search and no computation outside Lean was made for this file, and it has no large kernel computation.

## Status

"Ladder" means `RungsLadder`, "positive" means lower ends `> 0`, "sizes" means `FanAboveInsideRestSizes`, "in the intervals" means `ChordsOk`, "condition" means `FanAboveForceRowRatio γ q θ β`, "instance" means `FanAboveForceLongLadder`.  No source has any of these; they are our own.

| source | Lean | status |
|---|---|---|
| (none) **the walk against a tour, true weights** | `fanAboveForceLong_compare` | PROVED (hypotheses: ladder, positive, sizes, `θ ≥ 1`, `w` in the intervals, condition, `FanAboveForceRowShort` for `w` with factor `1`, `x, y ≤ K`, a tour) |
| (none) loud links; quiet weights | `FanAboveForceLongLoud`, `FanAboveForceLongQuiet` | DEFINED |
| (none) quiet weights have no long link and no long pair | `fanAboveForceLong_quiet_short` | PROVED (hypotheses: ladder, positive, in the intervals, quiet) |
| (none) **how heavy a loud link is** | `fanAboveForceLong_least` | PROVED (hypotheses: ladder, positive, sizes, in the intervals, `q > 1`, `0 ≤ θ ≤ γ q`, a loud link) |
| (none) loud only if `γ q < θ` or the lower ends have a long pair | `fanAboveForceLong_loud_pair` | PROVED (hypotheses: ladder, positive, sizes, in the intervals, `q > 1`, `θ ≥ 0`, not quiet) |
| (none) a continuation from the first loud link | `FanAboveForceLongAfter` | DEFINED |
| (none) **the fixed walk and a continuation are one online plan** | `fanAboveForceLong_join` | PROVED (hypotheses: a tour `F`, its bound for quiet weights, a continuation) |
| (none) **only one state is left** | `fanAboveForceLong_state`; `fanAboveForceLong_state_ratio` | PROVED (hypotheses: ladder, positive, sizes, `θ ≥ 1`, condition, `x, y ≤ K`; instance, `θ ≥ 1`, condition.  That a continuation exists is the premise of the implication inside the statement; it is **not proved**) |
| (none) the instances | `FanAboveForceLongLadder` | DEFINED |
| (none) there are such instances | `fanAboveForceLong_exists` | PROVED (hypotheses: `q > 0`, `θ ≥ 1`, side links in `(0, q ^ j]`, `0 < r 0 ≤ 1`, `r (i + 1) ≥ q ^ (i + 1)`, `x, y ≤ N`, two different nodes) |
| (none) positive; in the intervals; an algorithm that follows a walk; tours | `FanAboveForceLongLadder.pos`; `.ok`; `fanAboveForceLong_follow`; `fanAboveForceLong_tour` | PROVED (hypotheses: instance; instance and weights between the ends; a tour; the places of `s`, `t`) |
| (none) **every `q > 1`, every `θ ≥ 1`, quiet weights** | `fanAboveForceLong_ratio` | PROVED (hypotheses: instance, `θ ≥ 1`, condition; quiet for the ratio) |
| (none) **one constant for `q ≥ q₀`, `θ ≤ Θ`** | `fanAboveForceLong_uniform` | PROVED (hypotheses: `1 < q₀ ≤ q`, `0 ≤ θ ≤ Θ`, `1 ≤ γ < 2`) |
| (none) what is left | `FanAboveForceLongLeft` | DEFINED |
| (none) **it lies in the old rest; the others are settled** | `fanAboveForceLong_rest` | PROVED (hypotheses: `q > 1`, `1 ≤ γ < 2`, `θ ≥ 1`, instance) |
| (none) **`q ≥ 19/10`, `θ ≤ 15/4`** | `fanAboveForceLong_two_ratio` | PROVED (hypotheses: instance, `q ≥ 19/10`, `1 ≤ θ ≤ 15/4`; for the ratio: links passed twice at most `19/10` times their size, rung `0` too if `b = b'`) |
| (none) **shorter links, all completions** | `fanAboveForceLong_shorter`; `fanAboveForceLong_half` | PROVED (hypotheses: instance, `b ≠ b'`, and: `θ ≥ 1`, condition, side links at most `ρ q ^ j`, rung `0` at most `ρ`, `θ ρ ≤ γ q`, `θ ρ (q + 2) ≤ γ q (q + 1)`; `q ≥ 3/2`, `2 < θ ≤ 15/4`, the same with `ρ = 1/2`) |
| (none) strictly smaller | `fanAboveForceLong_smaller` | PROVED (no hypotheses; `q = 21/10`, `θ = 15/4`, `N = 2`) |
| (none) a continuation from the first loud link (rest of items (2), (3)) | none | NOT STATED: open |
| (none) item (1) | none | NOT STATED: open |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 1827/500` |

## What is not covered

1. Row E2 for `5/3 < ϑ < 1827/500`: neither a proof nor an algorithm with a ratio below `min(ϑ, 2)` on all instances.
2. **Item (1)**: no family of growing size, and no proof that games of unbounded size stop.
3. **Item (2), the state at the first loud link**, for `1 < q < 49/20` and `2 q (q + 1) / (q + 2) ≤ ϑ`: no rule for it, and no proof that there is none.  So no instance with a long pair is settled here as a whole.  Only `q = 2` with rungs exactly `2 ^ i` is known, for `ϑ ≤ 15/4` (`fanAboveInsideWeights_ratio`).
4. **Item (3), `ϑ > γ q`**: with rung `0` exactly `1`, only the quiet completions; whole instances only under the conditions of `fanAboveForceLong_shorter`, which exclude rung `0` of size `1`, and `s`, `t` on the same side.
5. One constant for all `q > 1`: it tends to `2` as `q₀` tends to `1`.
6. The bound `ϑ` of row E2 for `ϑ ≤ 2`: the ratio here is compared with `2` only.
7. That the fixed walk really fails on completions that are not quiet, and any lower bound for a rule.  The reduction goes one way: a continuation from the state at the first loud link is enough, but if there is none, a rule that leaves the fixed walk earlier may still do.
8. Factors `q ≤ 1`; side links of gap `j` above `q ^ j`; rungs `i ≥ 1` below `q ^ i`; rung `0` above `1`; the case `s = t`; ladders with rungs `q ^ min(j, n - j)`; graphs that are not ladders; randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveForceLong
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanHubs
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAbove
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveLast
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveInsideRest
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveForceRow

/-! ## The fixed walk, measured with the true weights -/

section Walk

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo w w' : Sym2 V → ℝ} {γ q θ β : ℝ} {x y : ℕ} {b b' : Bool}

/-- **The fixed walk against a tour, with the true weights in the place of `θ` times the lower ends**: only the weights `w` of the side links and of rung `0` have to be free of long links and long pairs. -/
theorem fanAboveForceLong_compare (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (g : FanAboveInsideRestSizes c lo K q) (h1 : 1 ≤ θ) (hw : ChordsOk G B lo θ w)
    (r : FanAboveForceRowRatio γ q θ β) (sh : FanAboveForceRowShort γ q 1 (rungsRung c w 0) (rungsSide c w) K b x b' y) (hx : x ≤ K) (hy : y ≤ K)
    {Q : List V} (hQ : ModesTour G B (c b x) (c b' y) Q) : fanAboveLastPrice K c w b x b' y ≤ β * walkWeight w Q := by
  classical
  have θ0 : 0 < θ := by linarith
  have ok := H.ok hlo hw
  -- lower ends that fit the true weights on the side links and on rung `0`
  let lo' : Sym2 V → ℝ := fun e => if ∃ i < K, e = s(c false (i + 1), c true (i + 1)) then lo e else w e / θ
  have side : ∀ a, ∀ j < K, rungsSide c lo' a j = rungsSide c w a j / θ := fun a j hj => by
    refine ite_eq_right ?_
    rintro ⟨i, hi, e⟩
    rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have a1 := (H.inj _ _ _ _ hj.le hi e1).1
      have a2 := (H.inj _ _ _ _ hj hi e2).1
      rw [a1] at a2; cases a2
    · have a1 := (H.inj _ _ _ _ hj.le hi e1).1
      have a2 := (H.inj _ _ _ _ hj hi e2).1
      rw [a1] at a2; cases a2
  have first : rungsRung c lo' 0 = rungsRung c w 0 / θ := by
    refine ite_eq_right ?_
    rintro ⟨i, hi, e⟩
    rcases Sym2.eq_iff.1 e with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact absurd (H.inj _ _ _ _ (Nat.zero_le _) hi e1).2 (by omega)
    · exact absurd (H.inj _ _ _ _ (Nat.zero_le _) hi e1).1 (by simp)
  have rung : ∀ j < K, rungsRung c lo' (j + 1) = rungsRung c lo (j + 1) := fun j hj => ite_eq_left ⟨j, hj, rfl⟩
  have up : ∀ z : ℝ, θ * (z / θ) = z := fun z => mul_div_cancel₀ z θ0.ne'
  have pos : ∀ a b, BranchLink G B a b → 0 < lo' s(a, b) := fun a b hab => by
    have a1 := hlo a b hab
    have a2 := (hw a b hab).1
    show 0 < ite _ _ _
    split_ifs
    · exact a1
    · exact div_pos (a1.trans_le a2) θ0
  have hw' : ChordsOk G B lo' θ w := fun a b hab => by
    have a1 := hlo a b hab
    have a2 := hw a b hab
    show ite _ _ _ ≤ _ ∧ _ ≤ θ * ite _ _ _
    split_ifs
    · exact a2
    · exact ⟨div_le_self (a1.le.trans a2.1) h1, (up _).ge⟩
  have g' : FanAboveInsideRestSizes c lo' K q := by
    refine ⟨fun a j hj => ?_, fun j hj => ?_, ?_⟩
    · rw [side a j hj, div_le_iff₀ θ0]
      linarith [(ok.1 a j hj).2.2, mul_le_mul_of_nonneg_left (g.side a j hj) θ0.le]
    · rw [rung j hj]; exact g.rung j hj
    · rw [first, div_le_iff₀ θ0]
      linarith [(ok.2 0 (Nat.zero_le _)).2.2, mul_le_mul_of_nonneg_left g.first θ0.le]
  refine fanAboveForceRow_compare H pos g' hw' r ⟨fun a j hj => ?_, ?_, fun a c' j i ji hi p1 p2 => ?_, fun hb c' i i0 hi p2 => ?_⟩ hx hy hQ
  · rw [side a j hj, up]; linarith [sh.single a j hj]
  · rw [first, up]; linarith [sh.first]
  · rw [side a j (ji.trans hi), side c' i hi, mul_add, mul_left_comm, up, up]; linarith [sh.pair a c' j i ji hi p1 p2]
  · rw [first, side c' i hi, mul_add, mul_left_comm, up, up]; linarith [sh.first_pair hb c' i i0 hi p2]

/-- **A loud link**: a link `e` whose own weight `z` tells the robot, as soon as it sees it, that there may be a long link or a long pair.
A side link of gap `j` is loud if `z > γ q ^ (j + 1)`, or if the walk passes it twice and it makes a long pair with a later link at the upper end of its interval; the same for rung `0`, for the pair if `s` and `t` are on the same side. -/
def FanAboveForceLongLoud (γ q θ : ℝ) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (K : ℕ) (b : Bool) (x : ℕ) (b' : Bool) (y : ℕ) (e : Sym2 V) (z : ℝ) : Prop :=
  (∃ a j, j < K ∧ e = s(c a j, c a (j + 1)) ∧ (γ * q ^ (j + 1) < z ∨
    ∃ c' i, j < i ∧ i < K ∧ fanAboveLastPass b x b' y a j = 2 ∧ fanAboveLastPass b x b' y c' i = 1 ∧ γ * (q ^ (j + 1) + q ^ (i + 1)) < 2 * z + θ * rungsSide c lo c' i)) ∨
  (e = s(c false 0, c true 0) ∧ (γ * q < z ∨
    b = b' ∧ ∃ c' i, 0 < i ∧ i < K ∧ fanAboveLastPass b x b' y c' i = 1 ∧ γ * (q + q ^ (i + 1)) < 2 * z + θ * rungsSide c lo c' i))

/-- **Quiet weights**: no link is loud. -/
def FanAboveForceLongQuiet (γ q θ : ℝ) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (K : ℕ) (b : Bool) (x : ℕ) (b' : Bool) (y : ℕ) (w : Sym2 V → ℝ) : Prop :=
  ∀ e, ¬ FanAboveForceLongLoud γ q θ c lo K b x b' y e (w e)

omit [DecidableEq V] in
/-- Quiet weights have no long link and no long pair. -/
theorem fanAboveForceLong_quiet_short (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hw : ChordsOk G B lo θ w) (h : FanAboveForceLongQuiet γ q θ c lo K b x b' y w) :
    FanAboveForceRowShort γ q 1 (rungsRung c w 0) (rungsSide c w) K b x b' y := by
  have ok := H.ok hlo hw
  refine ⟨fun a j hj => ?_, ?_, fun a c' j i ji hi p1 p2 => ?_, fun hb c' i i0 hi p2 => ?_⟩
  · rw [one_mul]; exact not_lt.1 fun h3 => h _ (Or.inl ⟨a, j, hj, rfl, Or.inl h3⟩)
  · rw [one_mul]; exact not_lt.1 fun h3 => h _ (Or.inr ⟨rfl, Or.inl h3⟩)
  · have := (ok.1 c' i hi).2.2
    have a1 : 2 * rungsSide c w a j + θ * rungsSide c lo c' i ≤ _ := not_lt.1 fun h3 => h _ (Or.inl ⟨a, j, ji.trans hi, rfl, Or.inr ⟨c', i, ji, hi, p1, p2, h3⟩⟩)
    linarith
  · have := (ok.1 c' i hi).2.2
    have a1 : 2 * rungsRung c w 0 + θ * rungsSide c lo c' i ≤ _ := not_lt.1 fun h3 => h _ (Or.inr ⟨rfl, Or.inr ⟨hb, c', i, i0, hi, p2, h3⟩⟩)
    linarith

omit [DecidableEq V] in
/-- **What the robot has seen when a link is loud**, for `θ ≤ γ q`: it is a link that the walk passes twice, a side link of a gap `j` or rung `0` (then `j = 0`), and its weight is above `q (γ (q + 1) - θ) / 2` times the size `q ^ j`. -/
theorem fanAboveForceLong_least (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (g : FanAboveInsideRestSizes c lo K q) (hw : ChordsOk G B lo θ w) (hq : 1 < q) (h0 : 0 ≤ θ) (h : θ ≤ γ * q)
    {e : Sym2 V} (l : FanAboveForceLongLoud γ q θ c lo K b x b' y e (w e)) :
    (∃ a j, j < K ∧ e = s(c a j, c a (j + 1)) ∧ fanAboveLastPass b x b' y a j = 2 ∧ q * (γ * (q + 1) - θ) / 2 * q ^ j < rungsSide c w a j) ∨
      (e = s(c false 0, c true 0) ∧ b = b' ∧ q * (γ * (q + 1) - θ) / 2 < rungsRung c w 0) := by
  have ok := H.ok hlo hw
  have q0 : 0 < q := by linarith
  -- the later link at the upper end is cheapest in the next gap
  have far : ∀ c' i j, j < i → i < K → γ * q ^ (i + 1) - θ * rungsSide c lo c' i ≥ (γ * q - θ) * q ^ (j + 1) := fun c' i j ji hi => by
    have a1 := mul_le_mul_of_nonneg_left (g.side c' i hi) h0
    have a2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le (show j + 1 ≤ i from ji)) (show 0 ≤ γ * q - θ by linarith)
    rw [pow_succ q i]; linarith
  rcases l with ⟨a, j, hj, rfl, h3 | ⟨c', i, ji, hi, p1, p2, h3⟩⟩ | ⟨rfl, h3 | ⟨hb, c', i, i0, hi, p2, h3⟩⟩
  · exfalso
    have a1 := (ok.1 a j hj).2.2
    have a2 := mul_le_mul_of_nonneg_left (g.side a j hj) h0
    have a3 := mul_le_mul_of_nonneg_right h (pow_pos q0 j).le
    have a4 : γ * q ^ (j + 1) < rungsSide c w a j := h3
    rw [pow_succ] at a4; linarith
  · refine Or.inl ⟨a, j, hj, rfl, p1, ?_⟩
    have a1 : γ * (q ^ (j + 1) + q ^ (i + 1)) < 2 * rungsSide c w a j + θ * rungsSide c lo c' i := h3
    have a2 := far c' i j ji hi
    rw [pow_succ q j] at a1 a2
    linarith
  · exfalso
    have a1 := (ok.2 0 (Nat.zero_le _)).2.2
    have a2 := mul_le_mul_of_nonneg_left g.first h0
    have a4 : γ * q < rungsRung c w 0 := h3
    linarith
  · refine Or.inr ⟨rfl, hb, ?_⟩
    have a1 : γ * (q + q ^ (i + 1)) < 2 * rungsRung c w 0 + θ * rungsSide c lo c' i := h3
    have a2 := far c' i 0 i0 hi
    rw [zero_add, pow_one] at a2
    linarith

omit [DecidableEq V] in
/-- **A loud link lies in the rest left before**: if a link is loud, then `γ q < θ` or the lower ends have a long pair. -/
theorem fanAboveForceLong_loud_pair (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (g : FanAboveInsideRestSizes c lo K q) (hw : ChordsOk G B lo θ w) (hq : 1 < q) (h0 : 0 ≤ θ)
    (l : ¬ FanAboveForceLongQuiet γ q θ c lo K b x b' y w) : γ * q < θ ∨ FanAboveForceRowPair γ q θ (rungsSide c lo) K b x b' y := by
  rcases lt_or_ge (γ * q) θ with h | h
  · exact Or.inl h
  refine Or.inr ?_
  have ok := H.ok hlo hw
  have q0 : 0 < q := by linarith
  obtain ⟨e, he⟩ := not_forall_not.1 l
  rcases he with ⟨a, j, hj, rfl, h3 | ⟨c', i, ji, hi, p1, p2, h3⟩⟩ | ⟨rfl, h3 | ⟨hb, c', i, i0, hi, p2, h3⟩⟩
  · exfalso
    have a1 := (ok.1 a j hj).2.2
    have a2 := mul_le_mul_of_nonneg_left (g.side a j hj) h0
    have a3 := mul_le_mul_of_nonneg_right h (pow_pos q0 j).le
    have a4 : γ * q ^ (j + 1) < rungsSide c w a j := h3
    rw [pow_succ] at a4; linarith
  · have a1 : γ * (q ^ (j + 1) + q ^ (i + 1)) < 2 * rungsSide c w a j + θ * rungsSide c lo c' i := h3
    exact ⟨c', i, hi, p2, Or.inl ⟨a, j, ji, p1, by linarith [(ok.1 a j (ji.trans hi)).2.2]⟩⟩
  · exfalso
    have a1 := (ok.2 0 (Nat.zero_le _)).2.2
    have a2 := mul_le_mul_of_nonneg_left g.first h0
    have a4 : γ * q < rungsRung c w 0 := h3
    linarith
  · have a1 : γ * (q + q ^ (i + 1)) < 2 * rungsRung c w 0 + θ * rungsSide c lo c' i := h3
    exact ⟨c', i, hi, p2, Or.inr ⟨hb, i0, by linarith [(ok.2 0 (Nat.zero_le _)).2.2, mul_le_mul_of_nonneg_left g.first h0]⟩⟩

/-! ## What is left is one state -/

/-- **A continuation from the first loud link**: walks `W w` for the weights that are not quiet, such that the robot goes along the fixed walk `F` until it has seen a loud link, reads only weights it has seen, and pays at most `β` times any tour. -/
structure FanAboveForceLongAfter (G : SimpleGraph V) (B : Finset V) (Ok Quiet : (Sym2 V → ℝ) → Prop) (Loud : Sym2 V → ℝ → Prop) (F : List V) (s t : V) (β : ℝ) (W : (Sym2 V → ℝ) → List V) : Prop where
  start : ∀ w, ¬ Quiet w → ∃ p e, p <+: F ∧ p <+: W w ∧ (∃ v ∈ p, v ∈ e) ∧ Loud e (w e)
  online : ∀ w w', ¬ Quiet w → ¬ Quiet w' → W w = W w' ∨ ∃ p e, p <+: W w ∧ p <+: W w' ∧ (∃ v ∈ p, v ∈ e) ∧ w e ≠ w' e
  tour : ∀ w, ¬ Quiet w → ModesTour G B s t (W w)
  cost : ∀ w, Ok w → ¬ Quiet w → ∀ P, ModesTour G B s t P → walkWeight w (W w) ≤ β * walkWeight w P

omit [DecidableEq V] in
/-- **Only the state at the first loud link is left**: the fixed walk for quiet weights and a continuation from the first loud link are together one online plan. -/
theorem fanAboveForceLong_join {Ok : (Sym2 V → ℝ) → Prop} {Loud : Sym2 V → ℝ → Prop} {F : List V} {s t : V} {W : (Sym2 V → ℝ) → List V} (hF : ModesTour G B s t F)
    (h1 : ∀ w, Ok w → (∀ e, ¬ Loud e (w e)) → ∀ P, ModesTour G B s t P → walkWeight w F ≤ β * walkWeight w P)
    (h2 : FanAboveForceLongAfter G B Ok (fun w => ∀ e, ¬ Loud e (w e)) Loud F s t β W) : ∃ W', ModesPlan G Ok B s t β W' := by
  classical
  have mixed : ∀ w w' : Sym2 V → ℝ, (∀ e, ¬ Loud e (w e)) → (¬ ∀ e, ¬ Loud e (w' e)) → ∃ p e, p <+: F ∧ p <+: W w' ∧ (∃ v ∈ p, v ∈ e) ∧ w e ≠ w' e := fun (w w' : Sym2 V → ℝ) a a' => by
    obtain ⟨p, e, b1, b2, b3, b4⟩ := h2.start w' a'
    exact ⟨p, e, b1, b2, b3, fun h => a e (h ▸ b4)⟩
  refine ⟨fun w => if ∀ e, ¬ Loud e (w e) then F else W w, fun w w' => ?_, fun w => ?_, fun w hw P hP => ?_⟩
  · split_ifs with a a' a'
    · exact Or.inl rfl
    · exact Or.inr (mixed w w' a a')
    · obtain ⟨p, e, b1, b2, b3, b4⟩ := mixed w' w a' a
      exact Or.inr ⟨p, e, b2, b1, b3, b4.symm⟩
    · exact h2.online w w' a a'
  · split_ifs with a
    · exact hF
    · exact h2.tour w a
  · split_ifs with a
    · exact h1 w hw a P hP
    · exact h2.cost w hw a P hP

/-- **The ladders, up to one state**: there is one walk `F`, the fixed walk, with ratio at most `β` for all quiet weights; and if the robot can go on from the first loud link with ratio `β`, then there is a plan with ratio `β` for all weights. -/
theorem fanAboveForceLong_state (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (g : FanAboveInsideRestSizes c lo K q) (h1 : 1 ≤ θ) (r : FanAboveForceRowRatio γ q θ β) (hx : x ≤ K) (hy : y ≤ K) :
    ∃ F, ModesTour G B (c b x) (c b' y) F ∧ (∀ w, walkWeight w F = fanAboveLastPrice K c w b x b' y) ∧
      (∀ w, ChordsOk G B lo θ w → FanAboveForceLongQuiet γ q θ c lo K b x b' y w → ∀ P, ModesTour G B (c b x) (c b' y) P → walkWeight w F ≤ β * walkWeight w P) ∧
      ∀ W, FanAboveForceLongAfter G B (ChordsOk G B lo θ) (FanAboveForceLongQuiet γ q θ c lo K b x b' y) (FanAboveForceLongLoud γ q θ c lo K b x b' y) F (c b x) (c b' y) β W →
        ∃ W', ModesPlan G (ChordsOk G B lo θ) B (c b x) (c b' y) β W' := by
  obtain ⟨F, f1, f2⟩ := fanAboveLast_walk H hx hy b b'
  have key : ∀ w, ChordsOk G B lo θ w → FanAboveForceLongQuiet γ q θ c lo K b x b' y w → ∀ P, ModesTour G B (c b x) (c b' y) P → walkWeight w F ≤ β * walkWeight w P := fun w hw h P hP => by
    rw [f2]; exact fanAboveForceLong_compare H hlo g h1 hw r (fanAboveForceLong_quiet_short H hlo hw h) hx hy hP
  exact ⟨F, f1, f2, key, fun W hW => fanAboveForceLong_join f1 key hW⟩

end Walk

/-! ## The instances -/

section Instances

/-- **The instances**: a ladder with the columns `0, …, N`, `ϑ ≤ θ`, lower ends at most `q ^ j` for the side links of gap `j` and at most `1` for rung `0`, at least `q ^ i` for rung `i ≥ 1`; `s = (b, x)`, `t = (b', y)`. -/
structure FanAboveForceLongLadder (I : Known) (N : ℕ) (c : Bool → ℕ → Fin I.n) (q θ : ℝ) (b : Bool) (x : ℕ) (b' : Bool) (y : ℕ) : Prop where
  ladder : RungsLadder I.G Finset.univ N c
  theta : I.vartheta ≤ θ
  sizes : FanAboveInsideRestSizes c I.lo N q
  hs : I.s = c b x
  ht : I.t = c b' y
  hx : x ≤ N
  hy : y ≤ N

variable {I : Known} {N x y : ℕ} {c : Bool → ℕ → Fin I.n} {γ q θ β : ℝ} {b b' : Bool}

/-- **There are such instances**: with any rungs `r i ≥ q ^ i` for `i ≥ 1` and `0 < r 0 ≤ 1`, any side links in `(0, q ^ j]`, and `ϑ = θ`. -/
theorem fanAboveForceLong_exists {L : Bool → ℕ → ℝ} {r : ℕ → ℝ} (hq : 0 < q) (h1 : 1 ≤ θ) (size : ∀ a j, 0 < L a j ∧ L a j ≤ q ^ j) (r0 : 0 < r 0 ∧ r 0 ≤ 1) (r1 : ∀ i, q ^ (i + 1) ≤ r (i + 1)) (hx : x ≤ N) (hy : y ≤ N) (hne : (b, x) ≠ (b', y)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, FanAboveForceLongLadder I N c q θ b x b' y ∧ I.vartheta = θ ∧ (∀ i ≤ N, rungsRung c I.lo i = r i) ∧ ∀ a, ∀ j < N, rungsSide c I.lo a j = L a j := by
  have rp : ∀ i, 0 < r i := fun i => by
    cases i with
    | zero => exact r0.1
    | succ i => exact (pow_pos hq _).trans_le (r1 i)
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := N) (α := L false) (β := L true) rp (fun j => (size false j).1) (fun j => (size true j).1) h1 hx hy hne
  have ends : ∀ a, ∀ j < N, rungsSide c I.lo a j = L a j := fun a j hj => by cases a; exacts [e3 j hj, e2 j hj]
  exact ⟨I, c, ⟨H, hv.le, ⟨fun a j hj => by rw [ends a j hj]; exact (size a j).2, fun j hj => by rw [e1 (j + 1) hj]; exact r1 j, by rw [e1 0 (Nat.zero_le _)]; exact r0.2⟩, g1, g2, hx, hy⟩, hv, e1, ends⟩

theorem FanAboveForceLongLadder.pos (_ : FanAboveForceLongLadder I N c q θ b x b' y) : ∀ u v, BranchLink I.G Finset.univ u v → 0 < I.lo s(u, v) := fun _ _ hab => I.lo_pos _ hab.1

theorem FanAboveForceLongLadder.ok (h : FanAboveForceLongLadder I N c q θ b x b' y) {w : Sym2 (Fin I.n) → ℝ} (hw : ∀ e ∈ I.G.edgeSet, I.lo e ≤ w e ∧ w e ≤ I.hi e) : ChordsOk I.G Finset.univ I.lo θ w := fun _ _ hab =>
  ⟨(hw _ hab.1).1, ((hw _ hab.1).2.trans (hi_le_vartheta_mul I hab.1)).trans (mul_le_mul_of_nonneg_right h.theta (I.lo_pos _ hab.1).le)⟩

/-- An algorithm that follows a given walk on a given instance. -/
theorem fanAboveForceLong_follow (I : Known) {l : List (Fin I.n)} (hl : IsTour I l) :
    ∃ A : Algorithm, ∀ w (hw : ∀ e ∈ I.G.edgeSet, I.lo e ≤ w e ∧ w e ≤ I.hi e), Solves A ⟨I, w, hw⟩ ∧ travelled A ⟨I, w, hw⟩ ≤ walkWeight w l := by
  classical
  let F : (K : Known) → List (Fin K.n) := fun K => if h : K = I then h ▸ l else K.tour
  have F1 : F I = l := by simp [F]
  refine ⟨⟨fun K v => modesFollow K (fun _ => F K) v⟩, fun w hw => ?_⟩
  have key := modes_follow (I := ⟨I, w, hw⟩) (W := fun _ => F I) (A := ⟨fun K v => modesFollow K (fun _ => F K) v⟩) (fun _ _ => Or.inl rfl) (by rw [F1]; exact hl) (fun v => rfl)
  refine ⟨key.1, key.2.trans_eq ?_⟩
  show walkWeight w (F I) = _
  rw [F1]

/-- Walks through all nodes, as tours of the instance and as tours of the block of all nodes. -/
theorem fanAboveForceLong_tour (hs : I.s = c b x) (ht : I.t = c b' y) (P : List (Fin I.n)) : IsTour I P ↔ ModesTour I.G Finset.univ (c b x) (c b' y) P := by
  have hR : BranchLink I.G Finset.univ = I.G.Adj := by funext a b; simp [BranchLink]
  rw [← hs, ← ht]
  exact ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩, fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩

/-- **The fixed walk as an algorithm, every `q > 1` and every `θ ≥ 1`**: it explores every completion, and its ratio is at most `β` on every completion with quiet weights. -/
theorem fanAboveForceLong_ratio (h : FanAboveForceLongLadder I N c q θ b x b' y) (h1 : 1 ≤ θ) (R : FanAboveForceRowRatio γ q θ β) :
    ∃ A : Algorithm, ∀ w (hw : ∀ e ∈ I.G.edgeSet, I.lo e ≤ w e ∧ w e ≤ I.hi e), Solves A ⟨I, w, hw⟩ ∧ (FanAboveForceLongQuiet γ q θ c I.lo N b x b' y w → ratio A ⟨I, w, hw⟩ ≤ β) := by
  obtain ⟨F, f1, -, f3, -⟩ := fanAboveForceLong_state (b := b) (b' := b') h.ladder h.pos h.sizes h1 R h.hx h.hy
  obtain ⟨A, hA⟩ := fanAboveForceLong_follow I ((fanAboveForceLong_tour h.hs h.ht F).2 f1)
  exact ⟨A, fun w hw => ⟨(hA w hw).1, fun quiet => lowTheta_ratio_of_tours (by linarith [R.one]) fun P hP =>
    (hA w hw).2.trans (f3 w (h.ok hw) quiet P ((fanAboveForceLong_tour h.hs h.ht P).1 hP))⟩⟩

/-- **The ratio from the one state that is left**: if the robot can go on from the first loud link with ratio `β`, for the fixed walk `F`, then `fanAboveLastRule β` has ratio at most `β` on every completion. -/
theorem fanAboveForceLong_state_ratio (h : FanAboveForceLongLadder I N c q θ b x b' y) (h1 : 1 ≤ θ) (R : FanAboveForceRowRatio γ q θ β) :
    ∃ F, IsTour I F ∧ (∀ w, walkWeight w F = fanAboveLastPrice N c w b x b' y) ∧
      ((∃ W, FanAboveForceLongAfter I.G Finset.univ (ChordsOk I.G Finset.univ I.lo θ) (FanAboveForceLongQuiet γ q θ c I.lo N b x b' y) (FanAboveForceLongLoud γ q θ c I.lo N b x b' y) F (c b x) (c b' y) β W) →
        ∀ J : Instance, J.known = I → Solves (fanAboveLastRule β) J ∧ ratio (fanAboveLastRule β) J ≤ β) := by
  obtain ⟨F, f1, f2, -, f4⟩ := fanAboveForceLong_state (b := b) (b' := b') h.ladder h.pos h.sizes h1 R h.hx h.hy
  refine ⟨F, (fanAboveForceLong_tour h.hs h.ht F).2 f1, f2, fun ⟨W, hW⟩ J hJ => ?_⟩
  obtain ⟨W', hW'⟩ := f4 W hW
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  rw [← h.hs, ← h.ht] at hW'
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (by linarith [R.one]) ⟨W', opposite_global le_rfl hW' fun w hw => h.ok hw⟩

/-- **One constant for all `q ≥ q₀` and all `θ ≤ Θ`**: the ratio for `q₀` and `Θ` satisfies the condition for all of them. -/
theorem fanAboveForceLong_uniform {q₀ Θ : ℝ} (h0 : 1 < q₀) (hq : q₀ ≤ q) (hθ : 0 ≤ θ) (h : θ ≤ Θ) (g1 : 1 ≤ γ) (g2 : γ < 2) : FanAboveForceRowRatio γ q θ (fanAboveForceRowWorth γ q₀ Θ) := by
  obtain ⟨a1, R⟩ := fanAboveForceRow_worth h0 (hθ.trans h) g1 g2
  generalize fanAboveForceRowWorth γ q₀ Θ = β at *
  have l := R.level
  have b1 : (2 - β) * θ ≤ (2 - β) * Θ := mul_le_mul_of_nonneg_left h (by linarith)
  have b0 : 0 ≤ (2 - β) * Θ := mul_nonneg (by linarith) R.low
  have b2 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ q + 1 by linarith)
  generalize (2 - β) * Θ = k at *
  have b3 : 0 ≤ β - γ - k := by
    have : 0 ≤ (q₀ - 1) * (β - γ - k) := by linarith
    exact nonneg_of_mul_nonneg_right this (by linarith)
  have b4 := mul_nonneg (show 0 ≤ q - q₀ by linarith) b3
  exact ⟨by linarith, hθ, R.one, R.two, by linarith⟩

/-- **What is left now**, for a completion `w`: the condition left out by `EstimatesFanAboveInsideRest`, and a loud link. -/
def FanAboveForceLongLeft (I : Known) (N : ℕ) (c : Bool → ℕ → Fin I.n) (γ q θ : ℝ) (b : Bool) (x : ℕ) (b' : Bool) (y : ℕ) (w : Sym2 (Fin I.n) → ℝ) : Prop :=
  2 * q * (q + 1) ≤ θ * (q + 2) ∧ ¬ FanAboveForceLongQuiet γ q θ c I.lo N b x b' y w

/-- **What is left lies in the rest left before, and all that is taken out is settled**: for given `q > 1`, `θ ≥ 1` and level `γ` there is one `β < 2` for all these ladders; one algorithm explores all completions of the instance, and its ratio is at most `β` on each completion that is not left. -/
theorem fanAboveForceLong_rest (hq : 1 < q) (g1 : 1 ≤ γ) (g2 : γ < 2) (h1 : 1 ≤ θ) : ∃ β < 2, ∀ (I : Known) (N x y : ℕ) (c : Bool → ℕ → Fin I.n) (b b' : Bool), FanAboveForceLongLadder I N c q θ b x b' y →
    ∃ A : Algorithm, ∀ w (hw : ∀ e ∈ I.G.edgeSet, I.lo e ≤ w e ∧ w e ≤ I.hi e), Solves A ⟨I, w, hw⟩ ∧
      (FanAboveForceLongLeft I N c γ q θ b x b' y w → FanAboveForceRowRest γ q θ (rungsSide c I.lo) N b x b' y) ∧ (¬ FanAboveForceLongLeft I N c γ q θ b x b' y w → ratio A ⟨I, w, hw⟩ ≤ β) := by
  have inside : ∀ {I : Known} {N x y : ℕ} {c : Bool → ℕ → Fin I.n} {b b' : Bool}, FanAboveForceLongLadder I N c q θ b x b' y → ∀ w, (∀ e ∈ I.G.edgeSet, I.lo e ≤ w e ∧ w e ≤ I.hi e) →
      FanAboveForceLongLeft I N c γ q θ b x b' y w → FanAboveForceRowRest γ q θ (rungsSide c I.lo) N b x b' y := fun h w hw l =>
    ⟨l.1, fanAboveForceLong_loud_pair h.ladder h.pos h.sizes (h.ok hw) hq (by linarith) l.2⟩
  rcases lt_or_ge (θ * (q + 2)) (2 * q * (q + 1)) with e | e
  · have R := fanAboveInsideRest_worth hq (by linarith) e
    refine ⟨_, fanAboveInsideRest_worth_lt hq (by linarith) e, fun I N x y c b b' h => ?_⟩
    obtain ⟨F, f1, f2⟩ := fanAboveLast_walk h.ladder h.hx h.hy b b'
    obtain ⟨A, hA⟩ := fanAboveForceLong_follow I ((fanAboveForceLong_tour h.hs h.ht F).2 f1)
    refine ⟨A, fun w hw => ⟨(hA w hw).1, inside h w hw, fun _ => lowTheta_ratio_of_tours (by linarith [R.one]) fun P hP => (hA w hw).2.trans ?_⟩⟩
    rw [f2]
    exact fanAboveInsideRest_compare h.ladder h.pos h.sizes (h.ok hw) R h.hx h.hy ((fanAboveForceLong_tour h.hs h.ht P).1 hP)
  · have R := fanAboveForceRow_worth hq (by linarith : 0 ≤ θ) g1 g2
    refine ⟨_, R.1, fun I N x y c b b' h => ?_⟩
    obtain ⟨A, hA⟩ := fanAboveForceLong_ratio h h1 R.2
    exact ⟨A, fun w hw => ⟨(hA w hw).1, inside h w hw, fun no => (hA w hw).2 (not_not.1 fun l => no ⟨e, l⟩)⟩⟩

/-- **`q ≥ 19/10`, `θ ≤ 15/4`, long pairs or not**: one algorithm explores all completions, and its ratio is at most `3999/2000` on every completion in which the side links that the walk passes twice (and rung `0`, if `s` and `t` are on the same side) weigh at most `19/10` times their size.  The other links may have any weight of their intervals. -/
theorem fanAboveForceLong_two_ratio (h : FanAboveForceLongLadder I N c q θ b x b' y) (hq : 19 / 10 ≤ q) (h1 : 1 ≤ θ) (h2 : θ ≤ 15 / 4) :
    ∃ A : Algorithm, ∀ w (hw : ∀ e ∈ I.G.edgeSet, I.lo e ≤ w e ∧ w e ≤ I.hi e), Solves A ⟨I, w, hw⟩ ∧
      ((∀ a, ∀ j < N, fanAboveLastPass b x b' y a j = 2 → rungsSide c w a j ≤ 19 / 10 * q ^ j) → (b = b' → rungsRung c w 0 ≤ 19 / 10) → ratio A ⟨I, w, hw⟩ ≤ 3999 / 2000) := by
  obtain ⟨A, hA⟩ := fanAboveForceLong_ratio h h1 (fanAboveForceRow_uniform hq (by linarith) h2)
  refine ⟨A, fun w hw => ⟨(hA w hw).1, fun k1 k2 => (hA w hw).2 fun e l => ?_⟩⟩
  have big : 19 / 10 ≤ q * (199 / 100 * (q + 1) - θ) / 2 := by
    have := mul_le_mul hq (show (2 : ℝ) ≤ 199 / 100 * (q + 1) - θ by linarith) (by norm_num) (by linarith)
    linarith
  rcases fanAboveForceLong_least h.ladder h.pos h.sizes (h.ok hw) (by linarith) (by linarith) (by linarith) l with ⟨a, j, hj, -, p, h3⟩ | ⟨-, hb, h3⟩
  · linarith [k1 a j hj p, mul_le_mul_of_nonneg_right big (pow_pos (show 0 < q by linarith) j).le]
  · linarith [k2 hb]

/-- **Shorter links, all completions, also for `θ` above `2 q`**: `s` and `t` on different sides, side links at most `ρ q ^ j`, rung `0` at most `ρ`, with `θ ρ ≤ γ q` and `θ ρ (q + 2) ≤ γ q (q + 1)`.
With `fanAboveForceLong_uniform` the ratio `β` is one constant below `2` for all `q ≥ q₀ > 1` and all `θ ≤ Θ`. -/
theorem fanAboveForceLong_shorter {ρ : ℝ} (h : FanAboveForceLongLadder I N c q θ b x b' y) (h1 : 1 ≤ θ) (R : FanAboveForceRowRatio γ q θ β) (hb : b ≠ b')
    (k1 : ∀ a, ∀ j < N, rungsSide c I.lo a j ≤ ρ * q ^ j) (k2 : rungsRung c I.lo 0 ≤ ρ) (k3 : θ * ρ ≤ γ * q) (k4 : θ * ρ * (q + 2) ≤ γ * (q * (q + 1))) :
    ∀ J : Instance, J.known = I → Solves (fanAboveLastRule β) J ∧ ratio (fanAboveLastRule β) J ≤ β := by
  intro J hJ
  have θ0 : 0 ≤ θ := by linarith
  have hq := R.grow
  have q0 : 0 < q := by linarith
  have no : ¬ FanAboveForceRowPair γ q θ (fun a j => if j < N then rungsSide c I.lo a j else ρ * q ^ j) N b x b' y :=
    fanAboveForceRow_pair_shorter (ρ := ρ) hq θ0 hb (fun a j => by split_ifs with hj; exacts [k1 a j hj, le_rfl]) k3 k4
  have sh : FanAboveForceRowShort γ q θ (rungsRung c I.lo 0) (rungsSide c I.lo) N b x b' y := by
    refine ⟨fun a j hj => ?_, ?_, fun a c' j i ji hi p1 p2 => ?_, fun e => absurd e hb⟩
    · have a1 := mul_le_mul_of_nonneg_left (k1 a j hj) θ0
      have a2 := mul_le_mul_of_nonneg_right k3 (pow_pos q0 j).le
      rw [pow_succ]; linarith
    · linarith [mul_le_mul_of_nonneg_left k2 θ0]
    · refine not_lt.1 fun h3 => no ⟨c', i, hi, p2, Or.inl ⟨a, j, ji, p1, ?_⟩⟩
      simpa only [hi, ji.trans hi, ite_true] using h3
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  obtain ⟨W, hW⟩ := fanAboveForceRow_plan h.ladder h.pos h.sizes R h.hx h.hy sh
  rw [← h.hs, ← h.ht] at hW
  exact fanAboveLast_rule (I := ⟨I', w, h'⟩) (by linarith [R.one]) ⟨W, opposite_global le_rfl hW fun w hw => h.ok hw⟩

/-- **`q ≥ 3/2` and `2 < θ ≤ 15/4`, so also `θ ≥ 2 q`: one constant, for all completions**, if the side links of gap `j` are at most `q ^ j / 2`, rung `0` at most `1/2`, and `s`, `t` on different sides. -/
theorem fanAboveForceLong_half (h : FanAboveForceLongLadder I N c q θ b x b' y) (hq : 3 / 2 ≤ q) (h1 : 2 < θ) (h2 : θ ≤ 15 / 4) (hb : b ≠ b') (k1 : ∀ a, ∀ j < N, rungsSide c I.lo a j ≤ 1 / 2 * q ^ j) (k2 : rungsRung c I.lo 0 ≤ 1 / 2) :
    ∀ J : Instance, J.known = I → Solves (fanAboveLastRule (min θ 2 - 1 / 2000)) J ∧ ratio (fanAboveLastRule (min θ 2 - 1 / 2000)) J ≤ min θ 2 - 1 / 2000 := by
  rw [min_eq_right h1.le, show (2 : ℝ) - 1 / 2000 = 3999 / 2000 by norm_num]
  have a1 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ q + 1 by linarith)
  have a2 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ q + 2 by linarith)
  have a3 := mul_nonneg (show 0 ≤ q - 3 / 2 by linarith) (show 0 ≤ q by linarith)
  exact fanAboveForceLong_shorter (γ := 199 / 100) h (by linarith) ⟨by linarith, by linarith, by norm_num, by norm_num, by linarith⟩ hb k1 k2 (by linarith) (by linarith)

/-- **What is left is strictly smaller**: at `q = 21/10`, `θ = 15/4` there is a ladder with a long pair, so in the rest left before, that has a completion (all weights at the lower ends) which is not left. -/
theorem fanAboveForceLong_smaller : ∃ (I : Known) (c : Bool → ℕ → Fin I.n), FanAboveForceLongLadder I 2 c (21 / 10) (15 / 4) false 0 true 2 ∧ I.vartheta = 15 / 4 ∧
    FanAboveForceRowRest (199 / 100) (21 / 10) (15 / 4) (rungsSide c I.lo) 2 false 0 true 2 ∧ ¬ FanAboveForceLongLeft I 2 c (199 / 100) (21 / 10) (15 / 4) false 0 true 2 I.lo := by
  obtain ⟨I, c, h, hv, -, e2⟩ := fanAboveForceLong_exists (N := 2) (x := 0) (y := 2) (b := false) (b' := true) (q := 21 / 10) (θ := 15 / 4) (L := fun _ j => (21 / 10) ^ j) (r := fun i => (21 / 10) ^ i) (by norm_num) (by norm_num)
    (fun _ j => ⟨by positivity, le_rfl⟩) (by norm_num) (fun _ => le_rfl) (by norm_num) le_rfl (by simp)
  refine ⟨I, c, h, hv, ⟨by norm_num, Or.inr ⟨true, 1, by norm_num, by decide, Or.inl ⟨false, 0, by norm_num, by decide, ?_⟩⟩⟩, fun l => l.2 fun e he => ?_⟩
  · rw [e2 false 0 (by norm_num), e2 true 1 (by norm_num)]; norm_num
  · rcases fanAboveForceLong_least h.ladder h.pos h.sizes (h.ok fun e he => ⟨le_rfl, I.lo_le_hi e he⟩) (by norm_num) (by norm_num) (by norm_num) he with ⟨a, j, hj, -, -, h3⟩ | ⟨-, hb, -⟩
    · rw [e2 a j hj] at h3
      have : (0 : ℝ) < (21 / 10) ^ j := by positivity
      linarith
    · cases hb

end Instances

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAboveForceLong
