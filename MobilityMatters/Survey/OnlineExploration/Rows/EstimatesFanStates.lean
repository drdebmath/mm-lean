module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanHubs
@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders whose short side changes any number of times at heavy rungs, an absolute constant if the long links next to the changes are at least as long as the rungs

Hub task #7690 (continues `EstimatesFanChange`, #7684), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  The task asks for a gain that is an absolute part of the rungs at the changes for **all** ladders.  **This is not reached.**  Proved is its case (a): **any number of changes**, each long link next to a change at least as long as the rung there, and `s`, `t`
on the short side before the first change (`s = t` is allowed for the plans; the problem itself has `s ≠ t`).

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  `f j` names a side in each gap.  Column `i` is a **change** if `f (i - 1) ≠ f i`; `S` is the sum of the lower ends of the rungs at the changes (`fanHubsRungs`).  A **run** is the part between two neighbouring changes, or between a change and an end.  `5/3 ≤ ϑ ≤ 2`.

1. **The ratio** (`fanStates_ratio`) is at most `min(ϑ, 2) - 10⁻³⁹³`, if `f j` is a side with the shorter link in each gap, by any factor; at each change `i` the rung is at most the long link of gap `i - 1` and that of gap `i`; and `s` and `t` lie on the side `f 0` in columns up to the first change.  The number and the weights of the rungs do not matter.  `fanStates_example` gives the instances.
2. **The gain** (`fanStates_gain_long`) in the same class is `S / 10¹⁸⁰`.
3. **The gain for other sides `f`** (`fanStates_gain`).  Let `f` be any choice of sides such that no way that switches is shorter than the rung of a change that it avoids (`FanStatesWays`); long links shorter than the rung are allowed here.  Let `μ i` be at most the rung and the two links on the other side at the change `i`.
   Then the gain is `1/200` of the sum of the `μ i`, up to `10` times the links on the sides `f` and `6` times the ways that join `s` and `t` to the first node.

## Proof

*Jumps.*  In run `r` let `a` be the side that `f` does not name there.  Contract the links on the sides `f` to hubs `H₀, H₁, …`.  A closed walk through all nodes is then a sum of independent **jumps**, one for each run: jump `r` leads from `H₍ᵣ₋₁₎` to `H₍ᵣ₊₁₎`, both on the side `a`, and visits all nodes of run `r` on this side.  It starts with the side link or with the rung, and it ends with one of them.

*Offline* (`FanStatesTour.jump`, `fanStates_run`).  A closed walk is written as numbers of passages (`fanStates_count`).  In a run, a side link at a cut that is used an even number of times begins a way to a rung or to the other end; one copy of this way is left over (`fanStates_left`, `fanStates_right`).  If no such way exists, the jump takes the rung.  The numbers that remain are those of one
walk (`fanStates_euler`, a form of Euler's theorem for ladders; `fanStates_jump`).

*A cut* (`fanStates_pays`).  Its two jumps are paid by the passages of its rung, but for one case: the rung is not used, and only one jump needs it.  Then this jump gets the rung at its lower end, and the way that is left over on the other side pays for it.  Both jumps cannot need an unused rung, since the walk is connected (`FanStatesTour.cut`); and a run never has to pay at both ends (`FanStatesTour.apart`).
So at each cut at least one jump is paid with the true weights.

*Online* (`fanStates_pick`, `fanStates_runs`).  The robot goes out along one side `σ` and comes back along the other one.  In each run it follows the side `f` on one of the two ways and jumps on the other one.  At the start of a jump it sees all links there.  It takes a nearly best jump over a cheap one, if there is one, and otherwise a best jump.
Then it loses nothing against the jump of the offline walk, and it gains a fixed part of the least link there if that jump is paid with the true weights at this end.  At each change where `f` leaves the side `σ`, both jumps start; so these changes all give a gain.  One of the two sides `σ` has at least half of `S`.

*The ratio.*  If the short links are not light against `S`, `fanSides_gain` (#7679) is enough.  If `S` is light against every tour, `FanHubs.plan` (#7681) is used; otherwise `S` is a fixed part of a best tour.

The idea in the notes of #7684 asked in addition that the two patterns with one state in all runs are both nearly best, and used one decision at a cut.  The first is not needed.  One decision is not enough: if the offline walk uses only the side link in front of the cut, twice, then only the jump back over the run in front of the cut is paid with true weights.

No program was run for this file.

## Status

"Ladder data" means: `RungsLadder`, lower ends `> 0` on the links.  "Sides `f`" means `FanStatesWays`.  "Run" means `FanStatesRun`, "closed walk" the passages `FanStatesTour` of a closed walk that starts in column `0` on the side `f 0`.

| source | Lean | status |
|---|---|---|
| (none) one passage of a link, and back | `fanStates_side`, `fanStates_rung`, `fanStates_rung'`, `FanStatesStep.symm` | PROVED (hypotheses: the link is in the ladder; a passage) |
| (none) links and passages | `fanStates_step`, `FanStatesStep.link` | PROVED (hypotheses: `RungsLadder`; a link, or a passage) |
| (none) sums of passages | `fanStates_cost_add`, `fanStates_total_add`, `fanStates_deg_add` | PROVED (no hypothesis) |
| (none) a walk, counted | `fanStates_count`, `fanStates_tour` | PROVED (hypotheses: `RungsLadder`; a way between two nodes of the ladder, or a closed tour from column `0` on the side `f 0`) |
| (none) a walk from numbers of passages | `fanStates_take`, `fanStates_trail`, `fanStates_euler` | PROVED (hypotheses: passages of the ladder only; for the first a passage at the node; for the others `RungsLadder`, even numbers up to the two ends; for `fanStates_trail` a passage at the first node if the ends are equal; for `fanStates_euler` two different ends) |
| (none) numbers of passages in a run without rungs | `fanStates_chain`, `fanStates_left_even`, `fanStates_right_even` | PROVED (hypotheses: `p < q` for the last two, even numbers inside the run; no rung is used up to the column, or no way leads on from the end, with an even number at an end that is no cut) |
| (none) a way that is left over | `fanStates_left`, `fanStates_right` | PROVED (hypotheses: `p < q`, even numbers inside the run, a way leads on from the side link, this link is used an even number of times, not: a cut at the other end, no rung used and all links used) |
| (none) the numbers of a jump | `fanStates_run` | PROVED (hypotheses: `p < q`, even numbers inside the run and at an end that is no cut, no part is cut off; the price for rungs `≥ 0` and payments that are at most each way to a rung, and together at most the whole side if no rung is used) |
| (none) the jump | `fanStates_jump`, `fanStates_some` | PROVED (hypotheses: `RungsLadder`; for the first `p < q ≤ K`, numbers as in `fanStates_run`; for the second a run; ends on the side `a` at a cut and on the other side at an end of the ladder) |
| (none) a sum over some gaps, the columns of a run | `fanStates_sum`, `fanStates_ends` | PROVED (hypotheses: `q ≤ K` and the other terms are `0`; `p < q`) |
| (none) a shortest way of a class | `fanStates_shortest` | PROVED (hypotheses: lower ends `> 0`, the class is not empty and has walks along links only) |
| (none) the first link | `fanStates_first` | PROVED (hypotheses: a way with two different ends) |
| (none) the choice at the first node, any graph | `fanStates_pick` | PROVED (hypotheses: `5/3 ≤ θ ≤ 2`, lower ends `> 0`, a class of ways with the same ends that is not empty, `μ ≥ 0`, each of them uses a link of the first node of lower end at least `μ`) |
| (none) no part of a run is cut off, a cut, a run between two cuts | `FanStatesTour.whole`, `FanStatesTour.cut`, `FanStatesTour.apart` | PROVED (hypotheses: closed walk; a run; for `cut` two neighbouring runs without a way on to the cut; for `apart` neighbouring runs without a way on, and no rung used in the run) |
| (none) the links over a cut | `FanStatesTour.cross` | PROVED (hypotheses: closed walk, a run that ends at a change) |
| (none) what a closed walk leaves in a run | `FanStatesTour.jump` | PROVED (hypotheses: ladder data, sides `f`, a run, closed walk, weights between the lower ends and `θ` times these, ends as in `fanStates_jump`) |
| (none) the two prices at a cut | `fanStates_pays` | PROVED (real inequality; hypotheses: those in the statement) |
| (none) the jump online, forwards and backwards | `fanStates_forward`, `fanStates_back` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, sides `f`, a run, ends as in `fanStates_jump`, `μ ≥ 0`, at a cut at the start `μ` is at most the rung and the side link) |
| (none) one run, out and back; the next change | `fanStates_segment`, `fanStates_next` | PROVED (hypotheses: for the first ladder data, `5/3 ≤ θ ≤ 2`, sides `f`, a run, `μ i ≥ 0`, at each end that is a cut `μ` is at most the rung and the side link of the run; for the second `p < K`, and `p` is `0` or a change) |
| (none) all runs | `fanStates_runs` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, sides `f`, `μ i ≥ 0`, at each change `μ i` is at most the rung and the two links of the other side, a run) |
| (none) the gain, sides `f` | `fanStates_gain` | PROVED (hypotheses: as before without the run, `K > 0`, ways from `g` to the first node and from there to `e` of price at most `D` together) |
| (none) long links give sides `f` | `fanStates_ways` | PROVED (hypotheses: ladder data, the rung at each change is at most the two long links next to it) |
| (none) case (a), the gain | `fanStates_gain_long` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, link on the side `f j` at most the other one in each gap, the rung at each change at most the two long links next to it, both ends on the side `f 0` in columns up to the first change) |
| (none) case (a), the ratio | `fanStates_ratio` | PROVED (hypotheses: as before, on all nodes, with `s` and `t` as the ends) |
| (none) the instances | `fanStates_example` | PROVED (hypotheses: rungs and short links `> 0`, `ε j ≤ l j`, the rung at each change at most the two long links next to it, `5/3 ≤ θ ≤ 2`, two different columns `i, k ≤ n` up to the first change for the ends) |
| (none) a gain that is an absolute part of `S` for all ladders, item (1); two heavy changes with any ends and any long links, case (b) | none | NOT STATED: open, see below |
| (none) a family of ladders that forces `min(ϑ, 2)` | none | NOT STATED: there is none in the class above for `5/3 ≤ ϑ ≤ 2` |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

What is left for ladders and `5/3 ≤ ϑ ≤ 2` are ladders with at least two changes for every choice `f` of the sides with the shorter links, `S` neither light against every tour nor at most `10` times the short links (`EstimatesFanHubs`), and in addition one of these:

* **A long link next to a change is shorter than the rung there.**  Then `fanStates_gain` gives only a part of the shorter link, and only if `f` satisfies `FanStatesWays`.  One change of this kind is settled in `EstimatesFanChange` with a segment that grows; the same at many cuts at once is not proved.
* **Other ends**: `s` or `t` on the long side, or behind the first change.  This includes `s` and `t` both behind the last change, the same ladder read from right to left, which is not stated here, and `s = t` in column `0` on the long side.  If changes lie between `s` and `t`, one way leads over the cuts between them, and the jumps there are not independent in the way used here.

Also not covered: `ϑ > 2` and `ϑ < 5/3`; graphs that are not ladders (only `fanStates_pick` holds in any graph); randomised algorithms; lower bounds.  The constants are not optimised.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanStates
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

/-! ## A walk in a ladder, as numbers of passages -/

section Count

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V}

/-- The passages at the node `x = (a, j)`, if the side link of gap `j` on the side `a` is used `m a j` times and the rung `i` is used `n i` times. -/
def fanStatesDeg (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) (x : Bool × ℕ) : ℕ := n x.2 + (if x.2 = 0 then 0 else m x.1 (x.2 - 1)) + m x.1 x.2

/-- The price of all passages. -/
noncomputable def fanStatesCost (K : ℕ) (c : Bool → ℕ → V) (w : Sym2 V → ℝ) (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) : ℝ :=
  ∑ j ∈ Finset.range K, ((m false j : ℝ) * rungsSide c w false j + (m true j : ℝ) * rungsSide c w true j) + ∑ i ∈ Finset.range (K + 1), (n i : ℝ) * rungsRung c w i

/-- The number of all passages. -/
def fanStatesTotal (K : ℕ) (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range K, (m false j + m true j) + ∑ i ∈ Finset.range (K + 1), n i

/-- No used link leads out of the set `U`. -/
def FanStatesClosed (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) (U : Bool → ℕ → Prop) : Prop := (∀ a j, m a j ≠ 0 → (U a j ↔ U a (j + 1))) ∧ ∀ i, n i ≠ 0 → (U false i ↔ U true i)

/-- Only links of the ladder are used. -/
def FanStatesIn (K : ℕ) (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) : Prop := (∀ a j, m a j ≠ 0 → j < K) ∧ ∀ i, n i ≠ 0 → i ≤ K

/-- **One passage** of the link between the nodes `x` and `z`: the numbers `m`, `n` count this link once and no other. -/
structure FanStatesStep (K : ℕ) (x z : Bool × ℕ) (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) : Prop where
  inside : FanStatesIn K m n
  deg : ∀ v, fanStatesDeg m n v = (if v = x then 1 else 0) + if v = z then 1 else 0
  cost : ∀ {V : Type} (c : Bool → ℕ → V) (w : Sym2 V → ℝ), fanStatesCost K c w m n = w s(c x.1 x.2, c z.1 z.2)
  total : fanStatesTotal K m n = 1
  side : ∀ a j, m a j ≠ 0 → ((a, j) = x ∧ (a, j + 1) = z) ∨ ((a, j) = z ∧ (a, j + 1) = x)
  rung : ∀ j, n j ≠ 0 → ((false, j) = x ∧ (true, j) = z) ∨ ((false, j) = z ∧ (true, j) = x)
  ne : x ≠ z
  col : x.2 ≤ K ∧ z.2 ≤ K

/-- The same passage backwards. -/
theorem FanStatesStep.symm {x z : Bool × ℕ} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ} (h : FanStatesStep K x z m n) : FanStatesStep K z x m n :=
  ⟨h.inside, fun v => by rw [h.deg v, add_comm], fun c w => by rw [h.cost c w, Sym2.eq_swap], h.total, fun a j e => (h.side a j e).symm, fun j e => (h.rung j e).symm, h.ne.symm, h.col.symm⟩

/-- A side link, once. -/
theorem fanStates_side (a : Bool) {j : ℕ} (hj : j < K) : FanStatesStep K (a, j) (a, j + 1) (fun b i => if b = a ∧ i = j then 1 else 0) (fun _ => 0) := by
  refine ⟨⟨fun b i h => ?_, fun i h => absurd rfl h⟩, ?_, fun c w => ?_, ?_, fun b i h => ?_, fun i h => absurd rfl h, by simp, ⟨hj.le, hj⟩⟩
  · by_contra h'
    exact h (ite_eq_right fun e : b = a ∧ i = j => h' (e.2 ▸ hj))
  · rintro ⟨b, i⟩
    simp only [fanStatesDeg, Prod.mk.injEq]
    by_cases hb : b = a
    · subst hb
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · by_cases h0 : j = 0
        · subst h0; simp
        · simp [Ne.symm h0]
      · by_cases h1 : i = j
        · subst h1; simp; omega
        · by_cases h2 : i = j + 1
          · subst h2; simp
          · simp [h1, h2]; omega
    · simp [hb]
  · cases a <;> simp [fanStatesCost, rungsSide, Finset.sum_ite_eq', hj]
  · cases a <;> simp [fanStatesTotal, Finset.sum_ite_eq', hj]
  · by_cases h' : b = a ∧ i = j
    · obtain ⟨rfl, rfl⟩ := h'; exact Or.inl ⟨rfl, rfl⟩
    · exact absurd (ite_eq_right h') h

/-- A rung, once. -/
theorem fanStates_rung {j : ℕ} (hj : j ≤ K) : FanStatesStep K (false, j) (true, j) (fun _ _ => 0) (fun i => if i = j then 1 else 0) := by
  refine ⟨⟨fun b i h => absurd rfl h, fun i h => ?_⟩, ?_, fun c w => ?_, ?_, fun b i h => absurd rfl h, fun i h => ?_, by simp, ⟨hj, hj⟩⟩
  · by_contra h'
    exact h (ite_eq_right fun e : i = j => h' (e ▸ hj))
  · rintro ⟨b, i⟩
    by_cases h : i = j <;> cases b <;> simp [fanStatesDeg, h]
  · simp [fanStatesCost, rungsRung, Finset.sum_ite_eq', Nat.lt_succ_of_le hj]
  · simp [fanStatesTotal, Finset.sum_ite_eq', Nat.lt_succ_of_le hj]
  · by_cases h' : i = j
    · subst h'; exact Or.inl ⟨rfl, rfl⟩
    · exact absurd (ite_eq_right h') h

/-- A rung, from the side `a`. -/
theorem fanStates_rung' (a : Bool) {j : ℕ} (hj : j ≤ K) : ∃ m n, FanStatesStep K (a, j) (!a, j) m n ∧ (∀ b i, m b i = 0) ∧ ∀ i, n i ≠ 0 → i = j := by
  have h : ∀ i, (if i = j then 1 else 0 : ℕ) ≠ 0 → i = j := fun i h => by_contra fun e => h (ite_eq_right e)
  cases a
  exacts [⟨_, _, fanStates_rung hj, fun _ _ => rfl, h⟩, ⟨_, _, (fanStates_rung hj).symm, fun _ _ => rfl, h⟩]

/-- Each link of the ladder is a step. -/
theorem fanStates_step (H : RungsLadder G B K c) {u v : V} (h : BranchLink G B u v) : ∃ x z m n, FanStatesStep K x z m n ∧ u = c x.1 x.2 ∧ v = c z.1 z.2 := by
  rcases (H.link _ _).1 h with ⟨a, j, hj, rfl, rfl⟩ | ⟨a, j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · obtain ⟨m, n, h1, -⟩ := fanStates_rung' a hj
    exact ⟨_, _, m, n, h1, rfl, rfl⟩
  · exact ⟨_, _, _, _, fanStates_side a hj, rfl, rfl⟩
  · exact ⟨_, _, _, _, (fanStates_side a hj).symm, rfl, rfl⟩

/-- A step is a link of the ladder. -/
theorem FanStatesStep.link (H : RungsLadder G B K c) {x z : Bool × ℕ} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ} (h : FanStatesStep K x z m n) : BranchLink G B (c x.1 x.2) (c z.1 z.2) := by
  by_cases h1 : ∃ a j, m a j ≠ 0
  · obtain ⟨a, j, h1⟩ := h1
    have hj := h.inside.1 a j h1
    rcases h.side a j h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [H.side a hj, looks_symm (H.side a hj)]
  · by_cases h2 : ∃ j, n j ≠ 0
    · obtain ⟨j, h2⟩ := h2
      have hj := h.inside.2 j h2
      rcases h.rung j h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [H.rung false hj, H.rung true hj]
    · push Not at h1 h2
      have := h.total
      simp [fanStatesTotal, h1, h2] at this

/-- Prices add up. -/
theorem fanStates_cost_add (w : Sym2 V → ℝ) (m m' : Bool → ℕ → ℕ) (n n' : ℕ → ℕ) : fanStatesCost K c w (fun a j => m a j + m' a j) (fun i => n i + n' i) = fanStatesCost K c w m n + fanStatesCost K c w m' n' := by
  simp only [fanStatesCost, Nat.cast_add, add_mul, Finset.sum_add_distrib]; ring

/-- Numbers of passages add up. -/
theorem fanStates_total_add (m m' : Bool → ℕ → ℕ) (n n' : ℕ → ℕ) : fanStatesTotal K (fun a j => m a j + m' a j) (fun i => n i + n' i) = fanStatesTotal K m n + fanStatesTotal K m' n' := by
  simp only [fanStatesTotal, Finset.sum_add_distrib]; ring

/-- The passages at a node add up. -/
theorem fanStates_deg_add (m m' : Bool → ℕ → ℕ) (n n' : ℕ → ℕ) (x : Bool × ℕ) : fanStatesDeg (fun a j => m a j + m' a j) (fun i => n i + n' i) x = fanStatesDeg m n x + fanStatesDeg m' n' x := by
  simp only [fanStatesDeg]; split_ifs <;> ring

/-- **A walk in a ladder, counted**: the price for all weights; the passages at a node are even in number, up to the two ends; and a set of nodes that no used link leaves contains the whole walk, if it contains the first node. -/
theorem fanStates_count (H : RungsLadder G B K c) : ∀ (l : List V) (x y : Bool × ℕ), x.2 ≤ K → y.2 ≤ K → LooksWay G B (c x.1 x.2) (c y.1 y.2) l →
    ∃ m n, FanStatesIn K m n ∧ (∀ w, fanStatesCost K c w m n = walkWeight w l) ∧ (∀ v, Even (fanStatesDeg m n v + (if v = x then 1 else 0) + if v = y then 1 else 0)) ∧
      ∀ U, FanStatesClosed m n U → U x.1 x.2 → ∀ a j, j ≤ K → c a j ∈ l → U a j
  | [], x, y, _, _, h => by simpa using h.head
  | [u], x, y, hx, hy, h => by
    obtain rfl : u = c x.1 x.2 := by simpa using h.head
    obtain ⟨h1, h2⟩ := H.inj _ _ _ _ hx hy (by simpa using h.last)
    obtain rfl : x = y := Prod.ext h1 h2
    refine ⟨fun _ _ => 0, fun _ => 0, ⟨fun _ _ h => absurd rfl h, fun _ h => absurd rfl h⟩, fun w => by simp [fanStatesCost, walkWeight], fun v => ?_, fun U _ h0 a j hj hm => ?_⟩
    · simp only [fanStatesDeg, ite_self, zero_add]; exact ⟨_, rfl⟩
    · obtain ⟨h1, h2⟩ := H.inj _ _ _ _ hj hx (List.mem_singleton.1 hm)
      rw [h1, h2]; exact h0
  | u :: v :: l, x, y, hx, hy, h => by
    have hc := List.isChain_cons_cons.1 h.chain
    obtain ⟨x', z, m₀, n₀, s1, e1, e2⟩ := fanStates_step H hc.1
    obtain rfl : u = c x.1 x.2 := by simpa using h.head
    obtain ⟨h1, h2⟩ := H.inj _ _ _ _ hx s1.col.1 e1
    obtain rfl : x = x' := Prod.ext h1 h2
    subst e2
    obtain ⟨m, n, i1, i2, i3, i4⟩ := fanStates_count H (c z.1 z.2 :: l) z y s1.col.2 hy ⟨rfl, by simpa using h.last, hc.2, fun a ha => h.sub a (List.mem_cons_of_mem _ ha)⟩
    refine ⟨fun a j => m₀ a j + m a j, fun i => n₀ i + n i, ⟨fun a j e => ?_, fun j e => ?_⟩, fun w => ?_, fun p => ?_, fun U hU h0 a j hj hm => ?_⟩
    · by_cases e' : m₀ a j = 0
      exacts [i1.1 a j fun e'' => e (by dsimp only; omega), s1.inside.1 a j e']
    · by_cases e' : n₀ j = 0
      exacts [i1.2 j fun e'' => e (by dsimp only; omega), s1.inside.2 j e']
    · rw [fanStates_cost_add, s1.cost, i2]; rfl
    · have a1 := i3 p
      rw [fanStates_deg_add, s1.deg]
      rw [Nat.even_iff] at a1 ⊢
      omega
    · have U' : FanStatesClosed m n U := ⟨fun a j e => hU.1 a j (by dsimp only; omega), fun j e => hU.2 j (by dsimp only; omega)⟩
      rcases List.mem_cons.1 hm with hm | hm
      · obtain ⟨h1, h2⟩ := H.inj _ _ _ _ hj hx hm
        rw [h1, h2]; exact h0
      · refine i4 U U' ?_ a j hj hm
        by_cases k1 : ∃ a j, m₀ a j ≠ 0
        · obtain ⟨a, j, k1⟩ := k1
          have k2 := hU.1 a j (by dsimp only; omega)
          rcases s1.side a j k1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [k2.1 h0, k2.2 h0]
        · by_cases k3 : ∃ j, n₀ j ≠ 0
          · obtain ⟨j, k3⟩ := k3
            have k2 := hU.2 j (by dsimp only; omega)
            rcases s1.rung j k3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [k2.1 h0, k2.2 h0]
          · push Not at k1 k3
            have := s1.total
            simp [fanStatesTotal, k1, k3] at this

/-! ### A walk from the numbers -/

/-- **A walk that uses some of the passages** `m`, `n`; the numbers `m'`, `n'` are left. -/
structure FanStatesTrail (G : SimpleGraph V) (B : Finset V) (K : ℕ) (c : Bool → ℕ → V) (x y : Bool × ℕ) (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) (l : List V) (m' : Bool → ℕ → ℕ) (n' : ℕ → ℕ) : Prop where
  way : LooksWay G B (c x.1 x.2) (c y.1 y.2) l
  cost : ∀ w, walkWeight w l + fanStatesCost K c w m' n' = fanStatesCost K c w m n
  le : (∀ a j, m' a j ≤ m a j) ∧ ∀ i, n' i ≤ n i
  side : ∀ a j, m' a j ≠ m a j → c a j ∈ l ∧ c a (j + 1) ∈ l
  rung : ∀ i, n' i ≠ n i → c false i ∈ l ∧ c true i ∈ l
  even : ∀ v, Even (fanStatesDeg m' n' v)
  total : fanStatesTotal K m' n' < fanStatesTotal K m n
  stay : ∀ U, FanStatesClosed m n U → U x.1 x.2 → ∀ a j, j ≤ K → c a j ∈ l → U a j

/-- A passage at a node can be taken away. -/
theorem fanStates_take {m : Bool → ℕ → ℕ} {n : ℕ → ℕ} (hi : FanStatesIn K m n) {x : Bool × ℕ} (h : fanStatesDeg m n x ≠ 0) :
    ∃ (z : Bool × ℕ) (m₀ : Bool → ℕ → ℕ) (n₀ : ℕ → ℕ) (m₁ : Bool → ℕ → ℕ) (n₁ : ℕ → ℕ), FanStatesStep K x z m₀ n₀ ∧ m = (fun a j => m₀ a j + m₁ a j) ∧ n = fun i => n₀ i + n₁ i := by
  obtain ⟨a, j⟩ := x
  have key : ∀ z m₀ n₀, FanStatesStep K (a, j) z m₀ n₀ → (∀ b i, m₀ b i ≤ m b i) → (∀ i, n₀ i ≤ n i) →
      ∃ (z : Bool × ℕ) (m₀ : Bool → ℕ → ℕ) (n₀ : ℕ → ℕ) (m₁ : Bool → ℕ → ℕ) (n₁ : ℕ → ℕ), FanStatesStep K (a, j) z m₀ n₀ ∧ m = (fun a j => m₀ a j + m₁ a j) ∧ n = fun i => n₀ i + n₁ i := fun z m₀ n₀ s h1 h2 =>
    ⟨z, m₀, n₀, fun b i => m b i - m₀ b i, fun i => n i - n₀ i, s, by funext b i; have := h1 b i; dsimp only; omega, by funext i; have := h2 i; dsimp only; omega⟩
  by_cases h1 : n j = 0
  · by_cases h2 : m a j = 0
    · have h3 : j ≠ 0 ∧ m a (j - 1) ≠ 0 := by
        constructor <;> intro h3 <;> apply h
        · subst h3; simp [fanStatesDeg, h1, h2]
        · simp [fanStatesDeg, h1, h2, h3]
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h3.1
      refine key _ _ _ (fanStates_side a (hi.1 a i (by simpa using h3.2))).symm (fun b k => ?_) fun k => Nat.zero_le _
      split_ifs with e
      · obtain ⟨rfl, rfl⟩ := e; exact Nat.one_le_iff_ne_zero.2 (by simpa using h3.2)
      · exact Nat.zero_le _
    · refine key _ _ _ (fanStates_side a (hi.1 a j h2)) (fun b k => ?_) fun k => Nat.zero_le _
      split_ifs with e
      · obtain ⟨rfl, rfl⟩ := e; exact Nat.one_le_iff_ne_zero.2 h2
      · exact Nat.zero_le _
  · have hs : FanStatesStep K (a, j) (!a, j) (fun _ _ => 0) (fun i => if i = j then 1 else 0) := by
      cases a
      exacts [fanStates_rung (hi.2 j h1), (fanStates_rung (hi.2 j h1)).symm]
    refine key _ _ _ hs (fun _ _ => Nat.zero_le _) fun k => ?_
    split_ifs with e
    · subst e; exact Nat.one_le_iff_ne_zero.2 h1
    · exact Nat.zero_le _

/-- A walk along unused passages from `x` to `y`, as long as there is a passage at `x`. -/
theorem fanStates_trail (H : RungsLadder G B K c) : ∀ (N : ℕ) (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) (x y : Bool × ℕ), fanStatesTotal K m n = N → FanStatesIn K m n → y.2 ≤ K →
    (∀ v, Even (fanStatesDeg m n v + (if v = x then 1 else 0) + if v = y then 1 else 0)) → (x = y → fanStatesDeg m n x ≠ 0) → ∃ l m' n', FanStatesTrail G B K c x y m n l m' n' := by
  intro N
  induction N with
  | zero =>
    intro m n x y hN hi _ he h0
    exfalso
    have hd : fanStatesDeg m n x ≠ 0 := by
      by_cases hxy : x = y
      · exact h0 hxy
      · intro h
        have := he x
        rw [h, ite_eq_left rfl, ite_eq_right hxy] at this
        exact absurd this (by decide)
    obtain ⟨z, m₀, n₀, m₁, n₁, s, rfl, rfl⟩ := fanStates_take hi hd
    rw [fanStates_total_add, s.total] at hN
    omega
  | succ N ih =>
    intro m n x y hN hi hy he h0
    have hd : fanStatesDeg m n x ≠ 0 := by
      by_cases hxy : x = y
      · exact h0 hxy
      · intro h
        have := he x
        rw [h, ite_eq_left rfl, ite_eq_right hxy] at this
        exact absurd this (by decide)
    obtain ⟨z, m₀, n₀, m₁, n₁, s, rfl, rfl⟩ := fanStates_take hi hd
    rw [fanStates_total_add, s.total] at hN
    have hl := s.link H
    have next : ∀ U, FanStatesClosed (fun a j => m₀ a j + m₁ a j) (fun i => n₀ i + n₁ i) U → U x.1 x.2 → U z.1 z.2 := fun U hU h0 => by
      by_cases k1 : ∃ a j, m₀ a j ≠ 0
      · obtain ⟨a, j, k1⟩ := k1
        have k2 := hU.1 a j (by dsimp only; omega)
        rcases s.side a j k1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [k2.1 h0, k2.2 h0]
      · by_cases k3 : ∃ j, n₀ j ≠ 0
        · obtain ⟨j, k3⟩ := k3
          have k2 := hU.2 j (by dsimp only; omega)
          rcases s.rung j k3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [k2.1 h0, k2.2 h0]
        · push Not at k1 k3
          have := s.total
          simp [fanStatesTotal, k1, k3] at this
    have evn : ∀ v, Even (fanStatesDeg m₁ n₁ v + (if v = z then 1 else 0) + if v = y then 1 else 0) := fun v => by
      have a1 := he v
      rw [fanStates_deg_add, s.deg] at a1
      rw [Nat.even_iff] at a1 ⊢
      omega
    by_cases hzy : z = y
    · subst hzy
      refine ⟨[c x.1 x.2, c z.1 z.2], m₁, n₁, rungs_pair hl, fun w => ?_, ⟨fun _ _ => Nat.le_add_left _ _, fun _ => Nat.le_add_left _ _⟩, fun a j e => ?_, fun j e => ?_, fun v => ?_, ?_, fun U hU h0 a j hj hm => ?_⟩
      · rw [fanStates_cost_add, s.cost, rungs_pair_weight]
      · rcases s.side a j (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · rcases s.rung j (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · have := evn v
        rw [Nat.even_iff] at this ⊢
        omega
      · rw [fanStates_total_add, s.total]; omega
      · have k := next U hU h0
        rcases List.mem_cons.1 hm with hm | hm
        · obtain ⟨h1, h2⟩ := H.inj _ _ _ _ hj s.col.1 hm
          rw [h1, h2]; exact h0
        · obtain ⟨h1, h2⟩ := H.inj _ _ _ _ hj s.col.2 (List.mem_singleton.1 hm)
          rw [h1, h2]; exact k
    · obtain ⟨l, m', n', t⟩ := ih m₁ n₁ z y (by omega) ⟨fun a j e => hi.1 a j (by dsimp only; omega), fun j e => hi.2 j (by dsimp only; omega)⟩ hy evn fun e => absurd e hzy
      obtain ⟨l', rfl⟩ : ∃ l', l = c z.1 z.2 :: l' := by
        have := t.way.head
        cases l with
        | nil => simp at this
        | cons a l' => exact ⟨l', by simpa using this⟩
      refine ⟨c x.1 x.2 :: c z.1 z.2 :: l', m', n', ⟨rfl, by simpa using t.way.last, List.isChain_cons_cons.2 ⟨hl, t.way.chain⟩, fun v hv => ?_⟩, fun w => ?_, ⟨fun a j => (t.le.1 a j).trans (Nat.le_add_left _ _), fun j => (t.le.2 j).trans (Nat.le_add_left _ _)⟩,
        fun a j e => ?_, fun j e => ?_, t.even, ?_, fun U hU h0 a j hj hm => ?_⟩
      · rcases List.mem_cons.1 hv with rfl | hv
        exacts [hl.2.1, t.way.sub v hv]
      · have := t.cost w
        rw [fanStates_cost_add, s.cost, ← this]
        simp only [walkWeight]; ring
      · by_cases e' : m' a j = m₁ a j
        · rcases s.side a j (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        · exact ⟨List.mem_cons_of_mem _ (t.side a j e').1, List.mem_cons_of_mem _ (t.side a j e').2⟩
      · by_cases e' : n' j = n₁ j
        · rcases s.rung j (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        · exact ⟨List.mem_cons_of_mem _ (t.rung j e').1, List.mem_cons_of_mem _ (t.rung j e').2⟩
      · rw [fanStates_total_add, s.total]
        have := t.total; omega
      · rcases List.mem_cons.1 hm with hm | hm
        · obtain ⟨h1, h2⟩ := H.inj _ _ _ _ hj s.col.1 hm
          rw [h1, h2]; exact h0
        · exact t.stay U ⟨fun a j e => hU.1 a j (by dsimp only; omega), fun j e => hU.2 j (by dsimp only; omega)⟩ (next U hU h0) a j hj hm

/-- **A walk from numbers of passages** (Euler): if the passages at each node are even in number, up to the two different ends, there is a walk that uses no link more often than given and visits, with a node, all nodes joined to it by passages. -/
theorem fanStates_euler (H : RungsLadder G B K c) {m : Bool → ℕ → ℕ} {n : ℕ → ℕ} {x y : Bool × ℕ} (hi : FanStatesIn K m n) (hy : y.2 ≤ K) (hne : x ≠ y)
    (he : ∀ v, Even (fanStatesDeg m n v + (if v = x then 1 else 0) + if v = y then 1 else 0)) :
    ∃ l, LooksWay G B (c x.1 x.2) (c y.1 y.2) l ∧ (∀ w, (∀ a b, BranchLink G B a b → 0 ≤ w s(a, b)) → walkWeight w l ≤ fanStatesCost K c w m n) ∧ FanStatesClosed m n (fun a j => c a j ∈ l) ∧
      ∀ U, FanStatesClosed m n U → U x.1 x.2 → ∀ a j, j ≤ K → c a j ∈ l → U a j := by
  classical
  have hex : ∃ N, ∃ l m' n', FanStatesTrail G B K c x y m n l m' n' ∧ fanStatesTotal K m' n' = N := by
    obtain ⟨l, m', n', t⟩ := fanStates_trail H _ m n x y rfl hi hy he fun e => absurd e hne
    exact ⟨_, l, m', n', t, rfl⟩
  obtain ⟨l, m', n', t, hN⟩ := Nat.find_spec hex
  have hmin : ∀ l₁ m₁ n₁, FanStatesTrail G B K c x y m n l₁ m₁ n₁ → fanStatesTotal K m' n' ≤ fanStatesTotal K m₁ n₁ := fun l₁ m₁ n₁ t₁ => hN.le.trans (Nat.find_min' hex ⟨l₁, m₁, n₁, t₁, rfl⟩)
  have hi' : FanStatesIn K m' n' := ⟨fun a j e => hi.1 a j fun e' => e (Nat.le_zero.1 (e' ▸ t.le.1 a j)), fun j e => hi.2 j fun e' => e (Nat.le_zero.1 (e' ▸ t.le.2 j))⟩
  have zero : ∀ z : Bool × ℕ, z.2 ≤ K → c z.1 z.2 ∈ l → fanStatesDeg m' n' z = 0 := fun z hz hm => by
    by_contra h0
    obtain ⟨l₁, m₁, n₁, t₁⟩ := fanStates_trail H _ m' n' z z rfl hi' hz (fun v => by rw [add_assoc]; exact (t.even v).add ⟨_, rfl⟩) fun _ => h0
    obtain ⟨A, R, rfl⟩ := List.append_of_mem hm
    obtain ⟨c1, c2⟩ := fanGate_cut t.way
    have g1 := t₁.way.glue c2
    have g2 := c1.glue g1
    have mm : ∀ v, v ∈ (A ++ [c z.1 z.2]).dropLast ++ (l₁.dropLast ++ c z.1 z.2 :: R) ↔ v ∈ A ++ c z.1 z.2 :: R ∨ v ∈ l₁ := fun v => by
      rw [looks_glue_mem c1.last g1.head, looks_glue_mem t₁.way.last c2.head]
      simp only [List.mem_append, List.mem_cons]; tauto
    have := hmin _ m₁ n₁ ⟨g2, fun w => by
        have a1 := t.cost w
        have a2 := t₁.cost w
        rw [modes_append_weight] at a1
        rw [looks_glue_weight w c1.last g1.head, looks_glue_weight w t₁.way.last c2.head]; linarith,
      ⟨fun a j => (t₁.le.1 a j).trans (t.le.1 a j), fun j => (t₁.le.2 j).trans (t.le.2 j)⟩, fun a j e => by
        rw [mm, mm]
        by_cases e' : m₁ a j = m' a j
        · exact ⟨Or.inl (t.side a j (e' ▸ e)).1, Or.inl (t.side a j (e' ▸ e)).2⟩
        · exact ⟨Or.inr (t₁.side a j e').1, Or.inr (t₁.side a j e').2⟩, fun j e => by
        rw [mm, mm]
        by_cases e' : n₁ j = n' j
        · exact ⟨Or.inl (t.rung j (e' ▸ e)).1, Or.inl (t.rung j (e' ▸ e)).2⟩
        · exact ⟨Or.inr (t₁.rung j e').1, Or.inr (t₁.rung j e').2⟩, t₁.even, t₁.total.trans t.total, fun U hU h0 a j hj hv => by
        rcases (mm _).1 hv with hv | hv
        · exact t.stay U hU h0 a j hj hv
        · exact t₁.stay U ⟨fun a j e => hU.1 a j fun e' => e (Nat.le_zero.1 (e' ▸ t.le.1 a j)), fun j e => hU.2 j fun e' => e (Nat.le_zero.1 (e' ▸ t.le.2 j))⟩ (t.stay U hU h0 _ _ hz hm) a j hj hv⟩
    exact absurd t₁.total (not_lt.2 this)
  refine ⟨l, t.way, fun w hw => ?_, ⟨fun a j e => ?_, fun j e => ?_⟩, t.stay⟩
  · rw [← t.cost w]
    have : 0 ≤ fanStatesCost K c w m' n' := add_nonneg (Finset.sum_nonneg fun j hj => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw _ _ (H.side false (Finset.mem_range.1 hj)))) (mul_nonneg (Nat.cast_nonneg _) (hw _ _ (H.side true (Finset.mem_range.1 hj)))))
      (Finset.sum_nonneg fun j hj => mul_nonneg (Nat.cast_nonneg _) (hw _ _ (H.rung false (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))))
    linarith
  · have hj := hi.1 a j e
    constructor <;> intro h
    · have := zero (a, j) hj.le h
      exact (t.side a j (by simp only [fanStatesDeg] at this; omega)).2
    · have := zero (a, j + 1) hj h
      exact (t.side a j (by simp [fanStatesDeg] at this; omega)).1
  · have hj := hi.2 j e
    constructor <;> intro h
    · have := zero (false, j) hj h
      exact (t.rung j (by simp only [fanStatesDeg] at this; omega)).2
    · have := zero (true, j) hj h
      exact (t.rung j (by simp only [fanStatesDeg] at this; omega)).1

end Count

/-! ## One run: ways that are left over -/

section Run

/-- At the left end `p` of a run there is no way from the link `p` to a rung of the run or to its right end: the used links `L` stop before, and no rung `n` is passed. -/
def FanStatesLeft (p q : ℕ) (rc : Prop) (L n : ℕ → ℕ) : Prop := ∃ h, p ≤ h ∧ h ≤ q ∧ (h = q → ¬ rc) ∧ (h < q → L h = 0) ∧ ∀ i, p < i → i ≤ h → n i = 0

/-- The same at the right end `q`. -/
def FanStatesRight (p q : ℕ) (lc : Prop) (L n : ℕ → ℕ) : Prop := ∃ h, p ≤ h ∧ h ≤ q ∧ (h = p → ¬ lc) ∧ (p < h → L (h - 1) = 0) ∧ ∀ i, h ≤ i → i < q → n i = 0

variable {p q : ℕ} {lc rc : Prop} {L n : ℕ → ℕ}

/-- Without rungs the links are all even or all odd in number. -/
theorem fanStates_chain (mid : ∀ i, p < i → i < q → Even (n i + L (i - 1) + L i)) : ∀ h, p ≤ h → h < q → (∀ i, p < i → i ≤ h → n i = 0) → (Even (L p) ↔ Even (L h)) := fun h hp => by
  induction h, hp using Nat.le_induction with
  | base => intro _ _; exact Iff.rfl
  | succ h hp ih =>
    intro h1 h2
    have a1 := ih (by omega) fun i i1 i2 => h2 i i1 (by omega)
    have a2 := mid (h + 1) (by omega) h1
    rw [h2 (h + 1) (by omega) le_rfl, Nat.add_sub_cancel, zero_add] at a2
    rw [a1, ← Nat.even_add.1 a2]

/-- What is left over at the left end: a way from the link `p` to a rung, if it is used an even number of times. -/
theorem fanStates_left (hpq : p < q) (mid : ∀ i, p < i → i < q → Even (n i + L (i - 1) + L i))
    (hD : ¬ (rc ∧ (∀ i, p < i → i < q → n i = 0) ∧ ∀ j, p ≤ j → j < q → L j ≠ 0)) (hA : ¬ FanStatesLeft p q rc L n) (hE : Even (L p)) :
    ∃ i₀, p < i₀ ∧ i₀ ≤ q ∧ (i₀ = q → ¬ rc) ∧ n i₀ ≠ 0 ∧ (∀ i, p < i → i < i₀ → n i = 0) ∧ ∀ j, p ≤ j → j < i₀ → 2 ≤ L j ∧ Even (L j) := by
  classical
  have hex : ∃ i, p < i ∧ i ≤ q ∧ (i = q → ¬ rc) ∧ n i ≠ 0 := by
    by_contra hn
    push Not at hn
    by_cases hr : rc
    · refine hD ⟨hr, fun i i1 i2 => hn i i1 i2.le fun e => absurd e i2.ne, fun j j1 j2 h0 => hA ⟨j, j1, j2.le, fun e => absurd e j2.ne, fun _ => h0, fun i i1 i2 => hn i i1 (by omega) fun e => absurd e (by omega)⟩⟩
    · exact hA ⟨q, hpq.le, le_rfl, fun _ => hr, fun h => absurd h (lt_irrefl _), fun i i1 i2 => hn i i1 i2 fun _ => hr⟩
  obtain ⟨a1, a2, a3, a4⟩ := Nat.find_spec hex
  have a5 : ∀ i, p < i → i < Nat.find hex → n i = 0 := fun i i1 i2 => by
    by_contra h
    exact Nat.find_min hex i2 ⟨i1, by omega, fun e => by omega, h⟩
  refine ⟨_, a1, a2, a3, a4, a5, fun j j1 j2 => ?_⟩
  have b1 : ∀ i, p < i → i ≤ j → n i = 0 := fun i i1 i2 => a5 i i1 (by omega)
  have b2 : L j ≠ 0 := fun h0 => hA ⟨j, j1, by omega, fun e => by omega, fun _ => h0, b1⟩
  have b3 := (fanStates_chain mid j j1 (by omega) b1).1 hE
  exact ⟨by rw [Nat.even_iff] at b3; omega, b3⟩

/-- The same at the right end. -/
theorem fanStates_right (hpq : p < q) (mid : ∀ i, p < i → i < q → Even (n i + L (i - 1) + L i))
    (hD : ¬ (lc ∧ (∀ i, p < i → i < q → n i = 0) ∧ ∀ j, p ≤ j → j < q → L j ≠ 0)) (hB : ¬ FanStatesRight p q lc L n) (hE : Even (L (q - 1))) :
    ∃ i₁, p ≤ i₁ ∧ i₁ < q ∧ (i₁ = p → ¬ lc) ∧ n i₁ ≠ 0 ∧ (∀ i, i₁ < i → i < q → n i = 0) ∧ ∀ j, i₁ ≤ j → j < q → 2 ≤ L j ∧ Even (L j) := by
  classical
  have hex : ∃ i, p ≤ i ∧ i < q ∧ (i = p → ¬ lc) ∧ n i ≠ 0 := by
    by_contra hn
    push Not at hn
    by_cases hr : lc
    · refine hD ⟨hr, fun i i1 i2 => hn i i1.le i2 fun e => absurd e i1.ne', fun j j1 j2 h0 => hB ⟨j + 1, by omega, j2, fun e => by omega, fun _ => h0, fun i i1 i2 => hn i (by omega) i2 fun e => absurd e (by omega)⟩⟩
    · exact hB ⟨p, le_rfl, hpq.le, fun _ => hr, fun h => absurd h (lt_irrefl _), fun i i1 i2 => hn i i1 i2 fun _ => hr⟩
  obtain ⟨i₁, ⟨a1, a2, a3, a4⟩, a5⟩ : ∃ i₁, (p ≤ i₁ ∧ i₁ < q ∧ (i₁ = p → ¬ lc) ∧ n i₁ ≠ 0) ∧ ∀ i, i₁ < i → i < q → n i = 0 := by
    obtain ⟨i, hi⟩ := hex
    have k := Nat.findGreatest_spec (P := fun i => p ≤ i ∧ i < q ∧ (i = p → ¬ lc) ∧ n i ≠ 0) (n := q) hi.2.1.le hi
    refine ⟨_, k, fun i' i1 i2 => ?_⟩
    by_contra h
    exact Nat.findGreatest_is_greatest i1 i2.le ⟨k.1.trans i1.le, i2, fun e => absurd (k.1.trans_lt i1) (by omega), h⟩
  have b3 : ∀ j, j < q → i₁ ≤ j → Even (L j) := fun j j1 j2 => by
    obtain ⟨d, hd⟩ : ∃ d, j + d = q - 1 := ⟨q - 1 - j, by omega⟩
    induction d generalizing j with
    | zero =>
      rw [Nat.add_zero] at hd
      rw [hd]; exact hE
    | succ d ih =>
      have c1 := ih (j + 1) (by omega) (by omega) (by omega)
      have c2 := mid (j + 1) (by omega) (by omega)
      rw [a5 (j + 1) (by omega) (by omega), Nat.add_sub_cancel, zero_add] at c2
      exact (Nat.even_add.1 c2).2 c1
  refine ⟨i₁, a1, a2, a3, a4, a5, fun j j1 j2 => ?_⟩
  have b2 : L j ≠ 0 := fun h0 => hB ⟨j + 1, by omega, j2, fun e => by omega, fun _ => h0, fun i i1 i2 => a5 i (by omega) i2⟩
  have b4 := b3 j j2 j1
  exact ⟨by rw [Nat.even_iff] at b4; omega, b4⟩

/-- If the way stops at the left end, the link `p` is used an even number of times. -/
theorem fanStates_left_even (hpq : p < q) (mid : ∀ i, p < i → i < q → Even (n i + L (i - 1) + L i)) (hi : ¬ rc → Even (n q + L (q - 1))) (h : FanStatesLeft p q rc L n) : Even (L p) := by
  obtain ⟨h, h1, h2, h3, h4, h5⟩ := h
  rcases h2.lt_or_eq with h6 | rfl
  · exact (fanStates_chain mid h h1 h6 h5).2 (by rw [h4 h6]; exact Even.zero)
  · have := hi (h3 rfl)
    rw [h5 h hpq le_rfl, zero_add] at this
    exact (fanStates_chain mid (h - 1) (by omega) (by omega) fun i i1 i2 => h5 i i1 (by omega)).2 this

/-- The same at the right end. -/
theorem fanStates_right_even (hpq : p < q) (mid : ∀ i, p < i → i < q → Even (n i + L (i - 1) + L i)) (hl : ¬ lc → Even (n p + L p)) (h : FanStatesRight p q lc L n) : Even (L (q - 1)) := by
  obtain ⟨h, h1, h2, h3, h4, h5⟩ := h
  have key : ∀ x, p ≤ x → x < q → h ≤ x + 1 → Even (L x) → Even (L (q - 1)) := fun x x1 x2 x3 hx => by
    obtain ⟨d, hd⟩ : ∃ d, x + d = q - 1 := ⟨q - 1 - x, by omega⟩
    induction d generalizing x with
    | zero =>
      rw [Nat.add_zero] at hd
      rw [← hd]; exact hx
    | succ d ih =>
      refine ih (x + 1) (by omega) (by omega) (by omega) ?_ (by omega)
      have c2 := mid (x + 1) (by omega) (by omega)
      rw [h5 (x + 1) (by omega) (by omega), Nat.add_sub_cancel, zero_add] at c2
      exact (Nat.even_add.1 c2).1 hx
  rcases h1.lt_or_eq with h6 | rfl
  · exact key (h - 1) (by omega) (by omega) (by omega) (by rw [h4 h6]; exact Even.zero)
  · have := hl (h3 rfl)
    rw [h5 p le_rfl hpq, zero_add] at this
    exact key p le_rfl hpq (by omega) this

/-- No set of columns inside the run is cut off. -/
def FanStatesWhole (p q : ℕ) (lc rc : Prop) (L n : ℕ → ℕ) : Prop :=
  ∀ U : ℕ → Prop, (∀ i, U i → p ≤ i ∧ i ≤ q ∧ (i = p → ¬ lc) ∧ (i = q → ¬ rc) ∧ n i = 0) → (∀ j, p ≤ j → j < q → L j ≠ 0 → (U j ↔ U (j + 1))) → ∀ i, ¬ U i

open Classical in
/-- The rungs of a jump: at a cut one rung if there is no way from the side link, and none otherwise; inside the run as given. -/
noncomputable def fanStatesEnds (p q : ℕ) (lc rc : Prop) (L n : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = p ∧ lc then (if FanStatesLeft p q rc L n then 1 else 0) else if i = q ∧ rc then (if FanStatesRight p q lc L n then 1 else 0) else n i

open Classical in
/-- **The numbers of a jump.**  From the passages of a closed walk in one run one gets the passages of a walk that goes through the run once: at a cut it takes the side link once more often than not, or the rung.  Where the side link was used an even number of times and a way goes on from it, the way is left over; it pays `r₀` at the left cut and `r₁` at the right one. -/
theorem fanStates_run (hpq : p < q) (mid : ∀ i, p < i → i < q → Even (n i + L (i - 1) + L i)) (hl : ¬ lc → Even (n p + L p)) (hr : ¬ rc → Even (n q + L (q - 1))) (iso : FanStatesWhole p q lc rc L n) :
    ∃ L' n' : ℕ → ℕ, (∀ i, p < i → i < q → Even (n' i + L' (i - 1) + L' i)) ∧ ((¬ lc → Even (n' p + L' p)) ∧ (lc → Odd (n' p + L' p))) ∧ ((¬ rc → Even (n' q + L' (q - 1))) ∧ (rc → Odd (n' q + L' (q - 1)))) ∧
      FanStatesWhole p q lc rc L' n' ∧
      ∀ (l ρ : ℕ → ℝ) (r₀ r₁ : ℝ), (∀ i, p ≤ i → i ≤ q → 0 ≤ ρ i) → (lc → ∀ i, p < i → i ≤ q → (i = q → ¬ rc) → r₀ ≤ ∑ j ∈ Finset.Ico p i, l j + ρ i) →
        (rc → ∀ i, p ≤ i → i < q → (i = p → ¬ lc) → r₁ ≤ ρ i + ∑ j ∈ Finset.Ico i q, l j) → (lc → rc → (∀ i, p < i → i < q → n i = 0) → r₀ + r₁ ≤ ∑ j ∈ Finset.Ico p q, l j) →
        ∑ j ∈ Finset.Ico p q, (L' j : ℝ) * l j + ∑ i ∈ Finset.Ico p (q + 1), (n' i : ℝ) * ρ i + (if lc ∧ ¬ FanStatesLeft p q rc L n ∧ Even (L p) then r₀ else 0) + (if rc ∧ ¬ FanStatesRight p q lc L n ∧ Even (L (q - 1)) then r₁ else 0) ≤
          ∑ j ∈ Finset.Ico p q, (L j : ℝ) * l j + ∑ i ∈ Finset.Ico p (q + 1), (fanStatesEnds p q lc rc L n i : ℝ) * ρ i := by
  classical
  have endp : lc → fanStatesEnds p q lc rc L n p = if FanStatesLeft p q rc L n then 1 else 0 := fun h => ite_eq_left ⟨rfl, h⟩
  have endq : rc → fanStatesEnds p q lc rc L n q = if FanStatesRight p q lc L n then 1 else 0 := fun h => by
    unfold fanStatesEnds; rw [ite_eq_right (fun e => hpq.ne' e.1), ite_eq_left ⟨rfl, h⟩]
  have endi : ∀ i, (i = p → ¬ lc) → (i = q → ¬ rc) → fanStatesEnds p q lc rc L n i = n i := fun i h1 h2 => by
    unfold fanStatesEnds; rw [ite_eq_right (fun e => h1 e.1 e.2), ite_eq_right (fun e => h2 e.1 e.2)]
  by_cases hD : lc ∧ rc ∧ (∀ i, p < i → i < q → n i = 0) ∧ (∀ j, p ≤ j → j < q → L j ≠ 0) ∧ Even (L p)
  · obtain ⟨d1, d2, d3, d4, d5⟩ := hD
    have ev : ∀ j, p ≤ j → j < q → 2 ≤ L j ∧ Even (L j) := fun j j1 j2 => by
      have := (fanStates_chain mid j j1 j2 fun i i1 i2 => d3 i i1 (by omega)).1 d5
      have h0 := d4 j j1 j2
      exact ⟨by rw [Nat.even_iff] at this; omega, this⟩
    refine ⟨fun j => L j - 1, fun i => if i = p ∨ i = q then 0 else n i, fun i i1 i2 => ?_, ⟨fun h => absurd d1 h, fun _ => ?_⟩, ⟨fun h => absurd d2 h, fun _ => ?_⟩, fun U h1 h2 => ?_, fun l ρ r₀ r₁ ρ0 _ _ W3 => ?_⟩
    · have a1 := ev (i - 1) (by omega) (by omega)
      have a2 := ev i i1.le i2
      dsimp only
      rw [ite_eq_right (by omega), d3 i i1 i2]
      rw [Nat.even_iff] at a1 a2 ⊢; omega
    · have a2 := ev p le_rfl hpq
      simp only [true_or, ite_true]
      rw [Nat.even_iff] at a2
      rw [Nat.odd_iff]; omega
    · have a2 := ev (q - 1) (by omega) (by omega)
      simp only [or_true, ite_true]
      rw [Nat.even_iff] at a2
      rw [Nat.odd_iff]; omega
    · refine iso U (fun i hi => ?_) fun j j1 j2 _ => h2 j j1 j2 (by have := (ev j j1 j2).1; dsimp only; omega)
      obtain ⟨b1, b2, b3, b4, b5⟩ := h1 i hi
      have n1 : i ≠ p := fun e => b3 e d1
      have n2 : i ≠ q := fun e => b4 e d2
      exact ⟨b1, b2, b3, b4, d3 i (by omega) (by omega)⟩
    · have a1 : ∑ j ∈ Finset.Ico p q, ((L j - 1 : ℕ) : ℝ) * l j = ∑ j ∈ Finset.Ico p q, (L j : ℝ) * l j - ∑ j ∈ Finset.Ico p q, l j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj := Finset.mem_Ico.1 hj
        rw [Nat.cast_sub (by have := (ev j hj.1 hj.2).1; omega)]; push_cast; ring
      have a2 : ∑ i ∈ Finset.Ico p (q + 1), ((if i = p ∨ i = q then 0 else n i : ℕ) : ℝ) * ρ i ≤ ∑ i ∈ Finset.Ico p (q + 1), (fanStatesEnds p q lc rc L n i : ℝ) * ρ i := Finset.sum_le_sum fun i hi => by
        have hi := Finset.mem_Ico.1 hi
        refine mul_le_mul_of_nonneg_right ?_ (ρ0 i hi.1 (by omega))
        split_ifs with h
        · rw [Nat.cast_zero]; exact Nat.cast_nonneg _
        · rw [endi i (fun e => absurd (Or.inl e) h) fun e => absurd (Or.inr e) h]
      have a3 := W3 d1 d2 d3
      have a4 : ¬ FanStatesLeft p q rc L n := fun ⟨h, k1, k2, k3, k4, k5⟩ => by
        rcases k2.lt_or_eq with k6 | k6
        exacts [d4 h k1 k6 (k4 k6), k3 k6 d2]
      have a5 : ¬ FanStatesRight p q lc L n := fun ⟨h, k1, k2, k3, k4, k5⟩ => by
        rcases k1.lt_or_eq with k6 | k6
        exacts [d4 (h - 1) (by omega) (by omega) (k4 k6), k3 k6.symm d1]
      dsimp only
      rw [a1, ite_eq_left ⟨d1, a4, d5⟩, ite_eq_left ⟨d2, a5, (ev (q - 1) (by omega) (by omega)).2⟩]
      linarith
  -- the way at the left cut
  obtain ⟨dl, el, l1, l2, l3, l4, l5, l6, l7, l8⟩ : ∃ dl el : ℕ → ℕ, (∀ j, dl j = 0 ∨ dl j = 1 ∧ p ≤ j ∧ j < q ∧ 2 ≤ L j ∧ Even (L j) ∧ (∀ i, p < i → i ≤ j → n i = 0) ∧ ∃ i, j < i ∧ el i = 1) ∧
      (∀ i, el i = 0 ∨ el i = 1 ∧ p < i ∧ i ≤ q ∧ (i = q → ¬ rc) ∧ n i ≠ 0 ∧ dl (i - 1) = 1) ∧ (∀ i, p < i → i ≤ q → Even (el i + dl (i - 1) + if i = q then 0 else dl i)) ∧
      ((lc ∧ ¬ FanStatesLeft p q rc L n ∧ Even (L p)) → dl p = 1) ∧ (¬ (lc ∧ ¬ FanStatesLeft p q rc L n ∧ Even (L p)) → (∀ j, dl j = 0) ∧ ∀ i, el i = 0) ∧
      (∀ U : ℕ → Prop, (∀ j, dl j ≠ 0 → (U j ↔ U (j + 1))) → ∀ i, el i ≠ 0 → U i → U p) ∧ (∀ j, dl j ≠ 0 → lc) ∧
      ∀ (l ρ : ℕ → ℝ) (r₀ : ℝ), (lc → ∀ i, p < i → i ≤ q → (i = q → ¬ rc) → r₀ ≤ ∑ j ∈ Finset.Ico p i, l j + ρ i) →
        (if lc ∧ ¬ FanStatesLeft p q rc L n ∧ Even (L p) then r₀ else 0) ≤ ∑ j ∈ Finset.Ico p q, (dl j : ℝ) * l j + ∑ i ∈ Finset.Ico p (q + 1), (el i : ℝ) * ρ i := by
    by_cases hA : lc ∧ ¬ FanStatesLeft p q rc L n ∧ Even (L p)
    · obtain ⟨i₀, a1, a2, a3, a4, a5, a6⟩ := fanStates_left hpq mid (fun h => hD ⟨hA.1, h.1, h.2.1, h.2.2, hA.2.2⟩) hA.2.1 hA.2.2
      refine ⟨fun j => if p ≤ j ∧ j < i₀ then 1 else 0, fun i => if i = i₀ then 1 else 0, fun j => ?_, fun i => ?_, fun i i1 i2 => ?_, fun _ => ite_eq_left ⟨le_rfl, a1⟩, fun h => absurd hA h, fun U hU i hi h0 => ?_, fun j _ => hA.1, fun l ρ r₀ W => ?_⟩
      · by_cases h : p ≤ j ∧ j < i₀
        · exact Or.inr ⟨ite_eq_left h, h.1, by omega, (a6 j h.1 h.2).1, (a6 j h.1 h.2).2, fun i i1 i2 => a5 i i1 (by omega), i₀, h.2, ite_eq_left rfl⟩
        · exact Or.inl (ite_eq_right h)
      · by_cases h : i = i₀
        · subst h; exact Or.inr ⟨ite_eq_left rfl, a1, a2, a3, a4, ite_eq_left ⟨by omega, by omega⟩⟩
        · exact Or.inl (ite_eq_right h)
      · rw [Nat.even_iff]
        dsimp only
        split_ifs <;> omega
      · obtain rfl : i = i₀ := by_contra fun e => hi (ite_eq_right e)
        have k : ∀ d, p + d ≤ i → (U (p + d) ↔ U p) := fun d => by
          induction d with
          | zero => intro _; exact Iff.rfl
          | succ d ih => intro h; rw [← ih (by omega)]; exact (hU (p + d) (by dsimp only; rw [ite_eq_left ⟨by omega, by omega⟩]; exact one_ne_zero)).symm
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt a1
        exact (k (d + 1) (by omega)).1 h0
      · rw [ite_eq_left hA]
        refine (W hA.1 i₀ a1 a2 a3).trans (add_le_add ?_ ?_)
        · rw [← Finset.sum_Ico_consecutive _ a1.le a2]
          have b1 : ∑ j ∈ Finset.Ico p i₀, ((if p ≤ j ∧ j < i₀ then 1 else 0 : ℕ) : ℝ) * l j = ∑ j ∈ Finset.Ico p i₀, l j := Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_Ico.1 hj)]; simp
          have b2 : ∑ j ∈ Finset.Ico i₀ q, ((if p ≤ j ∧ j < i₀ then 1 else 0 : ℕ) : ℝ) * l j = 0 := Finset.sum_eq_zero fun j hj => by rw [ite_eq_right (by have := Finset.mem_Ico.1 hj; omega)]; simp
          rw [b1, b2, add_zero]
        · have : i₀ ∈ Finset.Ico p (q + 1) := Finset.mem_Ico.2 ⟨by omega, by omega⟩
          simp [Finset.sum_ite_eq', this]
    · exact ⟨fun _ => 0, fun _ => 0, fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun i _ _ => by simp, fun h => absurd h hA, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ _ h => absurd rfl h, fun _ h => absurd rfl h, fun l ρ r₀ _ => by rw [ite_eq_right hA]; simp⟩
  -- the way at the right cut
  obtain ⟨dr, er, s1, s2, s3, s4, s5, s6, s7, s8⟩ : ∃ dr er : ℕ → ℕ, (∀ j, dr j = 0 ∨ dr j = 1 ∧ p ≤ j ∧ j < q ∧ 2 ≤ L j ∧ Even (L j) ∧ (∀ i, j < i → i < q → n i = 0) ∧ ∃ i, i ≤ j ∧ er i = 1) ∧
      (∀ i, er i = 0 ∨ er i = 1 ∧ p ≤ i ∧ i < q ∧ (i = p → ¬ lc) ∧ n i ≠ 0 ∧ dr i = 1) ∧ (∀ i, p ≤ i → i < q → Even (er i + (if i = p then 0 else dr (i - 1)) + dr i)) ∧
      ((rc ∧ ¬ FanStatesRight p q lc L n ∧ Even (L (q - 1))) → dr (q - 1) = 1) ∧ (¬ (rc ∧ ¬ FanStatesRight p q lc L n ∧ Even (L (q - 1))) → (∀ j, dr j = 0) ∧ ∀ i, er i = 0) ∧
      (∀ U : ℕ → Prop, (∀ j, dr j ≠ 0 → (U j ↔ U (j + 1))) → ∀ i, er i ≠ 0 → U i → U q) ∧ (∀ j, dr j ≠ 0 → rc) ∧
      ∀ (l ρ : ℕ → ℝ) (r₁ : ℝ), (rc → ∀ i, p ≤ i → i < q → (i = p → ¬ lc) → r₁ ≤ ρ i + ∑ j ∈ Finset.Ico i q, l j) →
        (if rc ∧ ¬ FanStatesRight p q lc L n ∧ Even (L (q - 1)) then r₁ else 0) ≤ ∑ j ∈ Finset.Ico p q, (dr j : ℝ) * l j + ∑ i ∈ Finset.Ico p (q + 1), (er i : ℝ) * ρ i := by
    by_cases hB : rc ∧ ¬ FanStatesRight p q lc L n ∧ Even (L (q - 1))
    · obtain ⟨i₁, a1, a2, a3, a4, a5, a6⟩ := fanStates_right hpq mid (fun h => hD ⟨h.1, hB.1, h.2.1, h.2.2, (fanStates_chain mid (q - 1) (by omega) (by omega) fun i i1 i2 => h.2.1 i i1 (by omega)).2 hB.2.2⟩) hB.2.1 hB.2.2
      refine ⟨fun j => if i₁ ≤ j ∧ j < q then 1 else 0, fun i => if i = i₁ then 1 else 0, fun j => ?_, fun i => ?_, fun i i1 i2 => ?_, fun _ => ite_eq_left ⟨by omega, by omega⟩, fun h => absurd hB h, fun U hU i hi h0 => ?_, fun j _ => hB.1, fun l ρ r₁ W => ?_⟩
      · by_cases h : i₁ ≤ j ∧ j < q
        · exact Or.inr ⟨ite_eq_left h, by omega, h.2, (a6 j h.1 h.2).1, (a6 j h.1 h.2).2, fun i i1 i2 => a5 i (by omega) i2, i₁, h.1, ite_eq_left rfl⟩
        · exact Or.inl (ite_eq_right h)
      · by_cases h : i = i₁
        · subst h; exact Or.inr ⟨ite_eq_left rfl, a1, a2, a3, a4, ite_eq_left ⟨le_rfl, a2⟩⟩
        · exact Or.inl (ite_eq_right h)
      · rw [Nat.even_iff]
        dsimp only
        split_ifs <;> omega
      · obtain rfl : i = i₁ := by_contra fun e => hi (ite_eq_right e)
        have k : ∀ d, i + d ≤ q → (U (i + d) ↔ U i) := fun d => by
          induction d with
          | zero => intro _; exact Iff.rfl
          | succ d ih => intro h; rw [← ih (by omega)]; exact (hU (i + d) (by dsimp only; rw [ite_eq_left ⟨by omega, by omega⟩]; exact one_ne_zero)).symm
        have := k (q - i) (by omega)
        rw [show i + (q - i) = q by omega] at this
        exact this.2 h0
      · rw [ite_eq_left hB]
        refine (W hB.1 i₁ a1 a2 a3).trans ?_
        rw [add_comm]
        refine add_le_add ?_ ?_
        · rw [← Finset.sum_Ico_consecutive _ a1 a2.le]
          have b1 : ∑ j ∈ Finset.Ico i₁ q, ((if i₁ ≤ j ∧ j < q then 1 else 0 : ℕ) : ℝ) * l j = ∑ j ∈ Finset.Ico i₁ q, l j := Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_Ico.1 hj)]; simp
          have b2 : ∑ j ∈ Finset.Ico p i₁, ((if i₁ ≤ j ∧ j < q then 1 else 0 : ℕ) : ℝ) * l j = 0 := Finset.sum_eq_zero fun j hj => by rw [ite_eq_right (by have := Finset.mem_Ico.1 hj; omega)]; simp
          rw [b1, b2, zero_add]
        · have : i₁ ∈ Finset.Ico p (q + 1) := Finset.mem_Ico.2 ⟨by omega, by omega⟩
          simp [Finset.sum_ite_eq', this]
    · exact ⟨fun _ => 0, fun _ => 0, fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun i _ _ => by simp, fun h => absurd h hB, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ _ h => absurd rfl h, fun _ h => absurd rfl h, fun l ρ r₁ _ => by rw [ite_eq_right hB]; simp⟩
  -- the two ways use different passages
  have t1 : ∀ j, dl j + dr j ≤ 1 := fun j => by
    rcases l1 j with h | ⟨h, h1, h2, -, -, h3, i, h4, h5⟩
    · rcases s1 j with h' | h' <;> omega
    · rcases s1 j with h' | ⟨h', -, -, -, -, h6, -⟩
      · omega
      · exfalso
        rcases l2 i with h7 | ⟨-, -, h7, h8, h9, -⟩
        · omega
        · rcases h7.lt_or_eq with h10 | h10
          exacts [h9 (h6 i h4 h10), h8 h10 (s7 j (by omega))]
  have t2 : ∀ j, dl j + dr j ≤ L j := fun j => by
    have := t1 j
    rcases l1 j with h | ⟨h, -, -, h1, -⟩
    · rcases s1 j with h' | ⟨h', -, -, h1, -⟩ <;> omega
    · omega
  have t3 : ∀ i, el i + er i ≤ fanStatesEnds p q lc rc L n i := fun i => by
    rcases l2 i with h | ⟨h, h1, h2, h3, h4, h5⟩
    · rcases s2 i with h' | ⟨h', h1, h2, h3, h4, h5⟩
      · omega
      · rw [endi i h3 fun e => absurd e h2.ne]; omega
    · rw [endi i (fun e => absurd e h1.ne') h3]
      rcases s2 i with h' | ⟨h', h1', h2', h3', h4', h5'⟩
      · omega
      · have a1 := mid i h1 h2'
        rcases l1 (i - 1) with a2 | ⟨-, -, -, -, a2, -⟩
        · omega
        · rcases s1 i with a3 | ⟨-, -, -, -, a3, -⟩
          · omega
          · rw [Nat.even_iff] at a1 a2 a3; omega
  have el0 : el p = 0 := (l2 p).resolve_right fun h => absurd h.2.1 (lt_irrefl _)
  have er0 : er q = 0 := (s2 q).resolve_right fun h => absurd h.2.2.1 (lt_irrefl _)
  have dq : rc → dl (q - 1) = 0 := fun h => by
    have a1 := l3 q hpq le_rfl
    have a2 : el q = 0 := (l2 q).resolve_right fun h' => h'.2.2.2.1 rfl h
    rw [a2, ite_eq_left rfl, Nat.even_iff] at a1
    rcases l1 (q - 1) with h' | ⟨h', -⟩ <;> omega
  have dp : lc → dr p = 0 := fun h => by
    have a1 := s3 p le_rfl hpq
    have a2 : er p = 0 := (s2 p).resolve_right fun h' => h'.2.2.2.1 rfl h
    rw [a2, ite_eq_left rfl, Nat.even_iff] at a1
    rcases s1 p with h' | ⟨h', -⟩ <;> omega
  refine ⟨fun j => L j - dl j - dr j, fun i => fanStatesEnds p q lc rc L n i - el i - er i, fun i i1 i2 => ?_, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, fun U h1 h2 => ?_, fun l ρ r₀ r₁ _ W1 W2 _ => ?_⟩
  · have a1 := mid i i1 i2
    have a2 := l3 i i1 i2.le
    have a3 := s3 i i1.le i2
    have a4 := t2 (i - 1)
    have a5 := t2 i
    have a6 := t3 i
    rw [endi i (fun e => absurd e i1.ne') fun e => absurd e i2.ne] at a6
    dsimp only
    rw [endi i (fun e => absurd e i1.ne') fun e => absurd e i2.ne]
    rw [ite_eq_right i2.ne] at a2
    rw [ite_eq_right i1.ne'] at a3
    rw [Nat.even_iff] at a1 a2 a3 ⊢
    omega
  · have a1 := hl h
    have a2 := (l5 fun h' => h h'.1).1 p
    have a3 := s3 p le_rfl hpq
    have a5 := t2 p
    have a6 := t3 p
    rw [endi p (fun _ => h) fun e => absurd e hpq.ne] at a6
    dsimp only
    rw [endi p (fun _ => h) fun e => absurd e hpq.ne]
    rw [ite_eq_left rfl] at a3
    rw [Nat.even_iff] at a1 a3 ⊢
    omega
  · have a1 := dp h
    have a2 : er p = 0 := (s2 p).resolve_right fun h' => h'.2.2.2.1 rfl h
    dsimp only
    rw [endp h, a1, a2, el0]
    by_cases hL : FanStatesLeft p q rc L n
    · have b1 := (l5 fun h' => h'.2.1 hL).1 p
      have b2 := fanStates_left_even hpq mid hr hL
      rw [ite_eq_left hL, b1]
      rw [Nat.even_iff] at b2
      rw [Nat.odd_iff]; omega
    · rw [ite_eq_right hL]
      by_cases hE : Even (L p)
      · have b1 := l4 ⟨h, hL, hE⟩
        have b2 := t2 p
        rw [Nat.even_iff] at hE
        rw [Nat.odd_iff]; omega
      · have b1 := (l5 fun h' => hE h'.2.2).1 p
        rw [b1]
        rw [Nat.not_even_iff_odd, Nat.odd_iff] at hE
        rw [Nat.odd_iff]; omega
  · have a1 := hr h
    have a2 := (s5 fun h' => h h'.1).1 (q - 1)
    have a3 := l3 q hpq le_rfl
    have a5 := t2 (q - 1)
    have a6 := t3 q
    rw [endi q (fun e => absurd e hpq.ne') fun _ => h] at a6
    dsimp only
    rw [endi q (fun e => absurd e hpq.ne') fun _ => h]
    rw [ite_eq_left rfl] at a3
    rw [Nat.even_iff] at a1 a3 ⊢
    omega
  · have a1 := dq h
    have a2 : el q = 0 := (l2 q).resolve_right fun h' => h'.2.2.2.1 rfl h
    dsimp only
    rw [endq h, a1, a2, er0]
    by_cases hL : FanStatesRight p q lc L n
    · have b1 := (s5 fun h' => h'.2.1 hL).1 (q - 1)
      have b2 := fanStates_right_even hpq mid hl hL
      rw [ite_eq_left hL, b1]
      rw [Nat.even_iff] at b2
      rw [Nat.odd_iff]; omega
    · rw [ite_eq_right hL]
      by_cases hE : Even (L (q - 1))
      · have b1 := s4 ⟨h, hL, hE⟩
        have b2 := t2 (q - 1)
        rw [Nat.even_iff] at hE
        rw [Nat.odd_iff]; omega
      · have b1 := (s5 fun h' => hE h'.2.2).1 (q - 1)
        rw [b1]
        rw [Nat.not_even_iff_odd, Nat.odd_iff] at hE
        rw [Nat.odd_iff]; omega
  · have k1 : ∀ j, L j ≠ 0 → L j - dl j - dr j ≠ 0 := fun j h0 => by
      have := t1 j
      rcases l1 j with h | ⟨h, -, -, h1, -⟩
      · rcases s1 j with h' | ⟨h', -, -, h1, -⟩ <;> omega
      · omega
    have k2 : ∀ j, p ≤ j → j < q → L j ≠ 0 → (U j ↔ U (j + 1)) := fun j j1 j2 h0 => h2 j j1 j2 (k1 j h0)
    refine iso U (fun i hi => ?_) k2
    obtain ⟨b1, b2, b3, b4, b5⟩ := h1 i hi
    refine ⟨b1, b2, b3, b4, ?_⟩
    dsimp only at b5
    rw [endi i b3 b4] at b5
    by_contra h0
    by_cases h3 : el i = 0
    · have h4 : er i ≠ 0 := by omega
      have h5 := s6 U (fun j hj => by
        rcases s1 j with h | ⟨-, j1, j2, j3, -⟩
        exacts [absurd h hj, k2 j j1 j2 (by omega)]) i h4 hi
      exact (h1 q h5).2.2.2.1 rfl (s7 i (by
        rcases s2 i with h | ⟨-, -, -, -, -, h⟩
        exacts [absurd h h4, by omega]))
    · have h5 := l6 U (fun j hj => by
        rcases l1 j with h | ⟨-, j1, j2, j3, -⟩
        exacts [absurd h hj, k2 j j1 j2 (by omega)]) i h3 hi
      exact (h1 p h5).2.2.1 rfl (l7 (i - 1) (by
        rcases l2 i with h | ⟨-, -, -, -, -, h⟩
        exacts [absurd h h3, by omega]))
  · have b1 := l8 l ρ r₀ W1
    have b2 := s8 l ρ r₁ W2
    have b3 : ∑ j ∈ Finset.Ico p q, ((L j - dl j - dr j : ℕ) : ℝ) * l j = ∑ j ∈ Finset.Ico p q, (L j : ℝ) * l j - ∑ j ∈ Finset.Ico p q, (dl j : ℝ) * l j - ∑ j ∈ Finset.Ico p q, (dr j : ℝ) * l j := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := t2 j
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
    have b4 : ∑ i ∈ Finset.Ico p (q + 1), ((fanStatesEnds p q lc rc L n i - el i - er i : ℕ) : ℝ) * ρ i =
        ∑ i ∈ Finset.Ico p (q + 1), (fanStatesEnds p q lc rc L n i : ℝ) * ρ i - ∑ i ∈ Finset.Ico p (q + 1), (el i : ℝ) * ρ i - ∑ i ∈ Finset.Ico p (q + 1), (er i : ℝ) * ρ i := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := t3 i
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
    dsimp only
    rw [b3, b4]; linarith

end Run

/-! ## One run: the jump -/

section Jump

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {p q : ℕ} {lc rc : Prop} {L n : ℕ → ℕ} {a u v : Bool}

/-- **A jump over the columns `p, …, q`**: a way from the column `p` to the column `q` that stays in these columns and visits all their nodes on the side `a`. -/
structure FanStatesJump (G : SimpleGraph V) (B : Finset V) (c : Bool → ℕ → V) (a u v : Bool) (p q : ℕ) (l : List V) : Prop where
  way : LooksWay G B (c u p) (c v q) l
  mem : ∀ i, p ≤ i → i ≤ q → c a i ∈ l
  inside : ∀ x ∈ l, ∃ b i, p ≤ i ∧ i ≤ q ∧ x = c b i

/-- A sum over some of the gaps. -/
theorem fanStates_sum {K p q : ℕ} (hq : q ≤ K) {f g : ℕ → ℝ} (h1 : ∀ j, p ≤ j → j < q → f j = g j) (h2 : ∀ j, ¬ (p ≤ j ∧ j < q) → f j = 0) : ∑ j ∈ Finset.range K, f j = ∑ j ∈ Finset.Ico p q, g j := by
  rw [← Finset.sum_congr rfl fun j hj => h1 j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2]
  exact (Finset.sum_subset (fun j hj => Finset.mem_range.2 (by have := Finset.mem_Ico.1 hj; omega)) fun j _ hj => h2 j fun h => hj (Finset.mem_Ico.2 h)).symm

/-- **The jump from its numbers.**  The links of the other side are used once or twice each. -/
theorem fanStates_jump (H : RungsLadder G B K c) (hpq : p < q) (hq : q ≤ K) (hu : lc ↔ u = a) (hv : rc ↔ v = a) (mid : ∀ i, p < i → i < q → Even (n i + L (i - 1) + L i))
    (hl : (¬ lc → Even (n p + L p)) ∧ (lc → Odd (n p + L p))) (hr : (¬ rc → Even (n q + L (q - 1))) ∧ (rc → Odd (n q + L (q - 1)))) (iso : FanStatesWhole p q lc rc L n) :
    ∃ l, FanStatesJump G B c a u v p q l ∧ ∀ w, (∀ x y, BranchLink G B x y → 0 ≤ w s(x, y)) →
      walkWeight w l ≤ ∑ j ∈ Finset.Ico p q, (L j : ℝ) * rungsSide c w a j + ∑ i ∈ Finset.Ico p (q + 1), (n i : ℝ) * rungsRung c w i + 2 * ∑ j ∈ Finset.Ico p q, rungsSide c w (!a) j := by
  classical
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℕ, ∀ j, (t j = 1 ∧ L j % 2 = 0) ∨ (t j = 2 ∧ L j % 2 = 1) := ⟨fun j => 1 + L j % 2, fun j => by dsimp only; omega⟩
  obtain ⟨m, m1, m2, m3⟩ : ∃ m : Bool → ℕ → ℕ, (∀ j, p ≤ j → j < q → m a j = L j) ∧ (∀ j, p ≤ j → j < q → m (!a) j = t j) ∧ ∀ b j, ¬ (p ≤ j ∧ j < q) → m b j = 0 :=
    ⟨fun b j => if p ≤ j ∧ j < q then (if b = a then L j else t j) else 0, fun j h1 h2 => by simp [h1, h2], fun j h1 h2 => by simp [h1, h2], fun b j h => ite_eq_right h⟩
  obtain ⟨r, r1, r2⟩ : ∃ r : ℕ → ℕ, (∀ i, p ≤ i → i ≤ q → r i = n i) ∧ ∀ i, ¬ (p ≤ i ∧ i ≤ q) → r i = 0 := ⟨fun i => if p ≤ i ∧ i ≤ q then n i else 0, fun i h1 h2 => ite_eq_left ⟨h1, h2⟩, fun i h => ite_eq_right h⟩
  have sides : ∀ b, b = a ∨ b = !a := fun b => by cases a <;> cases b <;> simp
  have hin : FanStatesIn K m r := ⟨fun b j h => by_contra fun h' => h (m3 b j (by omega)), fun i h => by_contra fun h' => h (r2 i (by omega))⟩
  have par : ∀ x, Even (fanStatesDeg m r x + (if x = (u, p) then 1 else 0) + if x = (v, q) then 1 else 0) := by
    rintro ⟨b, i⟩
    simp only [fanStatesDeg, Prod.mk.injEq]
    rcases lt_or_ge i p with h | h
    · rw [r2 i (by omega), m3 b i (by omega), m3 b (i - 1) (by omega), ite_eq_right (c := b = u ∧ i = p) (fun e => absurd e.2 (by omega)), ite_eq_right (c := b = v ∧ i = q) (fun e => absurd e.2 (by omega))]; simp
    rcases lt_or_ge q i with h' | h'
    · rw [r2 i (by omega), m3 b i (by omega), m3 b (i - 1) (by omega), ite_eq_right (c := b = u ∧ i = p) (fun e => absurd e.2 (by omega)), ite_eq_right (c := b = v ∧ i = q) (fun e => absurd e.2 (by omega))]; simp
    rw [r1 i h h']
    rcases h.lt_or_eq with h | rfl
    · rcases h'.lt_or_eq with h' | rfl
      · have a1 := mid i h h'
        rw [ite_eq_right (c := i = 0) (by omega), ite_eq_right (c := b = u ∧ i = p) (fun e => absurd e.2 (by omega)), ite_eq_right (c := b = v ∧ i = q) (fun e => absurd e.2 (by omega))]
        rcases sides b with rfl | rfl
        · rw [m1 i h.le h', m1 (i - 1) (by omega) (by omega)]; exact a1
        · rw [m2 i h.le h', m2 (i - 1) (by omega) (by omega)]
          have a2 := ht i
          have a3 := ht (i - 1)
          rw [Nat.even_iff] at a1 ⊢; omega
      · rw [m3 b i (by omega), ite_eq_right (c := i = 0) (by omega), ite_eq_right (c := b = u ∧ i = p) (fun e => absurd e.2 (by omega))]
        have a3 := ht (i - 1)
        rcases sides b with rfl | rfl
        · rw [m1 (i - 1) (by omega) (by omega)]
          by_cases hc : rc
          · have a1 := hr.2 hc
            rw [ite_eq_left ⟨(hv.1 hc).symm, rfl⟩]
            rw [Nat.odd_iff] at a1
            rw [Nat.even_iff]; omega
          · have a1 := hr.1 hc
            rw [ite_eq_right fun e => hc (hv.2 e.1.symm)]
            rw [Nat.even_iff] at a1 ⊢; omega
        · rw [m2 (i - 1) (by omega) (by omega)]
          by_cases hc : rc
          · have a1 := hr.2 hc
            rw [ite_eq_right fun e => by have := hv.1 hc; rw [← e.1] at this; cases a <;> simp at this]
            rw [Nat.odd_iff] at a1
            rw [Nat.even_iff]; omega
          · have a1 := hr.1 hc
            rw [ite_eq_left ⟨((sides v).resolve_left fun e => hc (hv.2 e)).symm, rfl⟩]
            rw [Nat.even_iff] at a1 ⊢; omega
    · have a0 : (if p = 0 then 0 else m b (p - 1)) = 0 := by
        split_ifs
        exacts [rfl, m3 b _ (by omega)]
      rw [a0, ite_eq_right (c := b = v ∧ p = q) (fun e => absurd e.2 (by omega))]
      have a3 := ht p
      rcases sides b with rfl | rfl
      · rw [m1 p le_rfl hpq]
        by_cases hc : lc
        · have a1 := hl.2 hc
          rw [ite_eq_left ⟨(hu.1 hc).symm, rfl⟩]
          rw [Nat.odd_iff] at a1
          rw [Nat.even_iff]; omega
        · have a1 := hl.1 hc
          rw [ite_eq_right fun e => hc (hu.2 e.1.symm)]
          rw [Nat.even_iff] at a1 ⊢; omega
      · rw [m2 p le_rfl hpq]
        by_cases hc : lc
        · have a1 := hl.2 hc
          rw [ite_eq_right fun e => by have := hu.1 hc; rw [← e.1] at this; cases a <;> simp at this]
          rw [Nat.odd_iff] at a1
          rw [Nat.even_iff]; omega
        · have a1 := hl.1 hc
          rw [ite_eq_left ⟨((sides u).resolve_left fun e => hc (hu.2 e)).symm, rfl⟩]
          rw [Nat.even_iff] at a1 ⊢; omega
  obtain ⟨l, l1, l2, l3, l4⟩ := fanStates_euler H (x := (u, p)) (y := (v, q)) hin hq (fun e => absurd (congrArg Prod.snd e) hpq.ne) par
  have rg : ∀ i, p ≤ i → i ≤ q → n i ≠ 0 → (c a i ∈ l ↔ c (!a) i ∈ l) := fun i i1 i2 h => by
    have := l3.2 i (by rwa [r1 i i1 i2])
    cases a
    exacts [this, this.symm]
  have hub : ∀ i, p ≤ i → i ≤ q → (c (!a) i ∈ l ↔ c (!a) p ∈ l) := fun i i1 => by
    induction i, i1 using Nat.le_induction with
    | base => exact fun _ => Iff.rfl
    | succ i i1 ih =>
      intro i2
      rw [← ih (by omega)]
      exact (l3.1 (!a) i (by rw [m2 i i1 (by omega)]; have := ht i; omega)).symm
  have ms : c u p ∈ l := List.mem_of_mem_head? l1.head
  have me : c v q ∈ l := List.mem_of_getLast? l1.last
  refine ⟨l, ⟨l1, ?_, fun x hx => ?_⟩, fun w hw => (l2 w hw).trans ?_⟩
  · by_cases h : c (!a) p ∈ l
    · have := iso (fun i => p ≤ i ∧ i ≤ q ∧ c a i ∉ l) (fun i hi => ⟨hi.1, hi.2.1, fun e hc => hi.2.2 (by rw [e, ← hu.1 hc]; exact ms), fun e hc => hi.2.2 (by rw [e, ← hv.1 hc]; exact me),
        by_contra fun h0 => hi.2.2 ((rg i hi.1 hi.2.1 h0).2 ((hub i hi.1 hi.2.1).2 h))⟩) fun j j1 j2 h0 => by
          have := l3.1 a j (by rwa [m1 j j1 j2])
          constructor
          · exact fun h => ⟨by omega, by omega, fun h' => h.2.2 (this.2 h')⟩
          · exact fun h => ⟨j1, j2.le, fun h' => h.2.2 (this.1 h')⟩
      exact fun i i1 i2 => by_contra fun h' => this i ⟨i1, i2, h'⟩
    · have ua : u = a := (sides u).resolve_right fun e => h (e ▸ ms)
      have r0 : ∀ i, p ≤ i → i ≤ q → c a i ∈ l → n i = 0 := fun i i1 i2 hm => by_contra fun h0 => h ((hub i i1 i2).1 ((rg i i1 i2 h0).1 hm))
      have k : ∀ i, p ≤ i → i ≤ q → c a i ∈ l ∧ (i < q → L i % 2 = 1) := fun i i1 => by
        induction i, i1 using Nat.le_induction with
        | base =>
          intro _
          have m0 : c a p ∈ l := ua ▸ ms
          refine ⟨m0, fun _ => ?_⟩
          have a1 := hl.2 (hu.2 ua)
          rw [r0 p le_rfl hpq.le m0, Nat.odd_iff] at a1; omega
        | succ i i1 ih =>
          intro i2
          have a1 := ih (by omega)
          have a2 := a1.2 (by omega)
          have m0 := (l3.1 a i (by rw [m1 i i1 (by omega)]; omega)).1 a1.1
          refine ⟨m0, fun i3 => ?_⟩
          have a3 := mid (i + 1) (by omega) i3
          rw [r0 (i + 1) (by omega) i2 m0, Nat.add_sub_cancel, Nat.even_iff] at a3; omega
      exact fun i i1 i2 => (k i i1 i2).1
  · obtain ⟨b, i, hi, rfl⟩ := (H.mem x).1 (l1.sub x hx)
    have := l4 (fun _ i => p ≤ i ∧ i ≤ q) ⟨fun b j h => by
      have : p ≤ j ∧ j < q := by_contra fun h' => h (m3 b j h')
      constructor <;> intro <;> omega, fun _ _ => Iff.rfl⟩ ⟨le_rfl, hpq.le⟩ b i hi hx
    exact ⟨b, i, this.1, this.2, rfl⟩
  · unfold fanStatesCost
    rw [fanStates_sum hq (g := fun j => (L j : ℝ) * rungsSide c w a j + (t j : ℝ) * rungsSide c w (!a) j) (fun j j1 j2 => by
        have b1 := m1 j j1 j2
        have b2 := m2 j j1 j2
        cases a
        · rw [Bool.not_false] at b2 ⊢; rw [b1, b2]
        · rw [Bool.not_true] at b2 ⊢; rw [b1, b2, add_comm]) (fun j hj => by rw [m3 _ j hj, m3 _ j hj]; simp),
      fanStates_sum (p := p) (q := q + 1) (by omega) (g := fun i => (n i : ℝ) * rungsRung c w i) (fun i i1 i2 => by rw [r1 i i1 (by omega)]) (fun i hi => by rw [r2 i (by omega)]; simp), Finset.sum_add_distrib, Finset.mul_sum]
    have : ∑ j ∈ Finset.Ico p q, (t j : ℝ) * rungsSide c w (!a) j ≤ ∑ j ∈ Finset.Ico p q, 2 * rungsSide c w (!a) j := Finset.sum_le_sum fun j hj => by
      refine mul_le_mul_of_nonneg_right ?_ (hw _ _ (H.side (!a) (by have := Finset.mem_Ico.1 hj; omega)))
      have : t j ≤ 2 := by have := ht j; omega
      exact_mod_cast this
    linarith

end Jump

/-! ## The choice at the start of a jump -/

section Pick

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {lo : Sym2 V → ℝ} {θ : ℝ} {g e : V}

/-- A least price in a class of ways. -/
theorem fanStates_shortest [Fintype V] [DecidableEq V] {T : List V → Prop} (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hT : ∀ l, T l → l.IsChain (BranchLink G B)) (h : ∃ l, T l) : ∃ P, T P ∧ ∀ Q, T Q → walkWeight lo P ≤ walkWeight lo Q := by
  obtain ⟨l₀, h₀⟩ := h
  obtain ⟨m, hm, hb⟩ : ∃ m : ℝ, 0 < m ∧ ∀ a b, BranchLink G B a b → m ≤ lo s(a, b) := by
    rcases (chordsLinks G B).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun a b hab => absurd (chordsLinks_mk.2 hab) (h ▸ Finset.notMem_empty _)⟩
    · obtain ⟨E, hE, hmin⟩ := Finset.exists_min_image _ lo h
      refine ⟨lo E, ?_, fun a b hab => hmin _ (chordsLinks_mk.2 hab)⟩
      induction E using Sym2.ind with
      | _ a b => exact hlo a b (chordsLinks_mk.1 hE)
  have hfin : {P | T P ∧ walkWeight lo P ≤ walkWeight lo l₀}.Finite := by
    refine (List.finite_length_le V ⌈(walkWeight lo l₀ + m) / m⌉₊).subset ?_
    rintro P ⟨hP, hle⟩
    have h1 := length_mul_le hm.le hb P (hT P hP)
    have h2 : (P.length : ℝ) ≤ (walkWeight lo l₀ + m) / m := by
      rw [le_div_iff₀ hm]; linarith
    exact_mod_cast h2.trans (Nat.le_ceil _)
  obtain ⟨P, hP, hmin⟩ := Set.exists_min_image _ (walkWeight lo) hfin ⟨l₀, h₀, le_rfl⟩
  refine ⟨P, hP.1, fun Q hQ => ?_⟩
  rcases le_total (walkWeight lo Q) (walkWeight lo l₀) with h | h
  · exact hmin Q ⟨hQ, h⟩
  · exact hP.2.trans h

/-- A way between two different nodes uses a link of its first node. -/
theorem fanStates_first [DecidableEq V] {l : List V} (h : LooksWay G B g e l) (hne : g ≠ e) : ∃ z, BranchLink G B g z ∧ modesUse s(g, z) l ≠ 0 ∧ z ∈ l := by
  match l, h with
  | [], h => simpa using h.head
  | [x], h =>
    exact absurd ((show x = g by simpa using h.head).symm.trans (by simpa using h.last)) hne
  | x :: z :: l, h =>
    obtain rfl : x = g := by simpa using h.head
    refine ⟨z, (List.isChain_cons_cons.1 h.chain).1, ?_, by simp⟩
    rw [shortSides_use, ite_eq_left rfl]; omega

/-- **The choice at the first node.**  `T` is a class of ways from `g`, each of which uses a link of `g` of lower end at least `μ`.  The robot sees these links at once.  It takes a nearly best way over a cheap one, if there is one, and otherwise a best way.
Then it loses nothing against `θ` times any way of the class, and it gains `μ / 100` if that way pays the true weights at `g`. -/
theorem fanStates_pick [Fintype V] [DecidableEq V] {T : List V → Prop} {μ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hT : ∀ l, T l → LooksWay G B g e l) (h : ∃ l, T l) (hμ : 0 ≤ μ)
    (hs : ∀ l, T l → ∃ z, modesUse s(g, z) l ≠ 0 ∧ μ ≤ lo s(g, z)) :
    ∃ J, ModesOnline J ∧ (∀ w, T (J w)) ∧ ∀ w w', ChordsOk G B lo θ w → ChordsOk G B lo θ w' → ∀ l, T l → walkWeight w (J w) ≤ θ * walkWeight w' l ∧
      ((∀ z, modesUse s(g, z) l ≠ 0 → w s(g, z) = w' s(g, z)) → walkWeight w (J w) + μ / 100 ≤ θ * walkWeight w' l) := by
  classical
  obtain ⟨P, hP, hmin⟩ := fanStates_shortest hlo (fun l hl => (hT l hl).chain) h
  have pick : ∀ z, ∃ Q, T Q ∧ ((∃ l, T l ∧ modesUse s(g, z) l ≠ 0) → modesUse s(g, z) Q ≠ 0 ∧ ∀ l, T l → modesUse s(g, z) l ≠ 0 → walkWeight lo Q ≤ walkWeight lo l) := fun z => by
    by_cases h : ∃ l, T l ∧ modesUse s(g, z) l ≠ 0
    · obtain ⟨Q, hQ, hQ'⟩ := fanStates_shortest (T := fun l => T l ∧ modesUse s(g, z) l ≠ 0) hlo (fun l hl => (hT l hl.1).chain) h
      exact ⟨Q, hQ.1, fun _ => ⟨hQ.2, fun l hl hz => hQ' l ⟨hl, hz⟩⟩⟩
    · exact ⟨P, hP, fun h' => absurd h' h⟩
  choose Q q1 q2 using pick
  let good : (V → ℝ) → V → Prop := fun ν z => (∃ l, T l ∧ modesUse s(g, z) l ≠ 0) ∧ μ ≤ lo s(g, z) ∧ walkWeight lo (Q z) ≤ walkWeight lo P + μ / 100 ∧ ν z ≤ 4 / 3 * lo s(g, z)
  let F : (V → ℝ) → List V := fun ν => if h : ∃ z, good ν z then Q h.choose else P
  have f1 : ∀ ν, T (F ν) := fun ν => by dsimp only [F]; split_ifs; exacts [q1 _, hP]
  refine ⟨fun w => F fun z => w s(g, z), fun w w' => ?_, fun w => f1 _, fun w w' hw hw' l hl => ?_⟩
  · by_cases hall : ∀ z, w s(g, z) = w' s(g, z)
    · exact Or.inl (by dsimp only; rw [funext hall])
    · push Not at hall
      obtain ⟨z, hz⟩ := hall
      have pre : ∀ ν, [g] <+: F ν := fun ν => by
        have := (hT _ (f1 ν)).head
        cases hF : F ν with
        | nil => rw [hF] at this; simp at this
        | cons x R =>
          rw [hF] at this
          obtain rfl : x = g := by simpa using this
          exact ⟨R, rfl⟩
      exact Or.inr ⟨[g], s(g, z), pre _, pre _, ⟨g, by simp, by simp⟩, hz⟩
  · have ll := (hT l hl).chain
    have a1 : walkWeight lo l ≤ walkWeight w' l := by simpa using walkWeight_le_mul (c := 1) (fun x y h => by rw [one_mul]; exact (hw' x y h).1) l ll
    have a2 := hmin l hl
    have a0 : 0 ≤ walkWeight lo P := fanLadders_nonneg hlo (hT P hP).chain
    have θ0 : 0 ≤ θ := by linarith
    dsimp only [F]
    split_ifs with hz
    · obtain ⟨⟨l', k1, k2⟩, g1, g2, g3⟩ := hz.choose_spec
      set z := hz.choose
      have b1 := (q2 z ⟨l', k1, k2⟩).1
      have b2 := (fanLadders_lin θ (-1) lo w (Q z))
      have ch := (hT _ (q1 z)).chain
      have b3 := fanGate_uses (ψ := fun E => θ * lo E + -1 * w E) (fun x y h => by linarith [(hw x y h).2]) s(g, z) (Q z) ch
      have b4 : (1 : ℝ) ≤ modesUse s(g, z) (Q z) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 b1
      have b5 := (hw g z (fanTwoGates_link _ ch b1)).2
      have b6 := le_mul_of_one_le_left (show 0 ≤ θ * lo s(g, z) + -1 * w s(g, z) by linarith) b4
      rw [b2] at b3
      have b7 : 1 / 3 * μ ≤ (θ - 4 / 3) * lo s(g, z) := mul_le_mul (by linarith) g1 hμ (by linarith)
      have b8 : θ * walkWeight lo (Q z) ≤ θ * walkWeight lo P + 2 * (μ / 100) := by
        have := mul_le_mul_of_nonneg_left g2 θ0
        have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ μ / 100 by positivity)
        linarith
      have b9 := mul_le_mul_of_nonneg_left (a2.trans a1) θ0
      exact ⟨by linarith, fun _ => by linarith⟩
    · have b1 := walkWeight_le_mul (fun x y h => (hw x y h).2) P (hT P hP).chain
      have b2 := mul_le_mul_of_nonneg_left (a2.trans a1) θ0
      refine ⟨b1.trans b2, fun ht => ?_⟩
      obtain ⟨z, z1, z2⟩ := hs l hl
      have c1 := ht z z1
      by_cases c2 : walkWeight lo (Q z) ≤ walkWeight lo P + μ / 100
      · have c3 : 4 / 3 * lo s(g, z) < w s(g, z) := by
          by_contra h'
          exact hz ⟨z, ⟨l, hl, z1⟩, z2, c2, not_lt.1 h'⟩
        have c4 := fanLadders_lin 1 (-1) w' lo l
        have c5 := fanGate_uses (ψ := fun E => 1 * w' E + -1 * lo E) (fun x y h => by linarith [(hw' x y h).1]) s(g, z) l ll
        have c6 : (1 : ℝ) ≤ modesUse s(g, z) l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 z1
        have c7 := le_mul_of_one_le_left (show 0 ≤ 1 * w' s(g, z) + -1 * lo s(g, z) by linarith) c6
        rw [c4] at c5
        have c8 := mul_le_mul_of_nonneg_left (show walkWeight lo P + μ / 3 ≤ walkWeight w' l by linarith) θ0
        have c9 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ μ / 3 by positivity)
        linarith
      · have c3 := (q2 z ⟨l, hl, z1⟩).2 l hl z1
        have c8 := mul_le_mul_of_nonneg_left (show walkWeight lo P + μ / 100 ≤ walkWeight w' l by linarith) θ0
        have c9 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ μ / 100 by positivity)
        linarith

end Pick

/-! ## One run against a closed walk -/

section Runs

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {f : ℕ → Bool} {p q : ℕ} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ}

/-- **A run**: the columns `p, …, q` between two neighbouring changes of the side `f`, or between a change and an end of the ladder. -/
structure FanStatesRun (K : ℕ) (f : ℕ → Bool) (p q : ℕ) : Prop where
  lt : p < q
  le : q ≤ K
  same : ∀ j, p ≤ j → j < q → f j = f p
  left : 0 < p → f (p - 1) ≠ f p
  right : q < K → f (q - 1) ≠ f q

/-- **The sides `f` are not longer than a way that switches**: inside each run, a way along the other side and over a rung, or along the other side of the whole run, is at least as long as the rung of each change that it avoids. -/
structure FanStatesWays (K : ℕ) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (f : ℕ → Bool) : Prop where
  left : ∀ p q, FanStatesRun K f p q → 0 < p → ∀ i, p < i → i ≤ q → (i = q → ¬ q < K) → rungsRung c lo p ≤ ∑ j ∈ Finset.Ico p i, rungsSide c lo (!f p) j + rungsRung c lo i
  right : ∀ p q, FanStatesRun K f p q → q < K → ∀ i, p ≤ i → i < q → (i = p → ¬ 0 < p) → rungsRung c lo q ≤ rungsRung c lo i + ∑ j ∈ Finset.Ico i q, rungsSide c lo (!f p) j
  both : ∀ p q, FanStatesRun K f p q → 0 < p → q < K → rungsRung c lo p ≤ ∑ j ∈ Finset.Ico p q, rungsSide c lo (!f p) j ∧ rungsRung c lo q ≤ ∑ j ∈ Finset.Ico p q, rungsSide c lo (!f p) j

/-- **The passages of a closed walk** through all nodes that starts at the node of column `0` on the side `f 0`. -/
structure FanStatesTour (K : ℕ) (f : ℕ → Bool) (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) : Prop where
  inside : FanStatesIn K m n
  even : ∀ v, Even (fanStatesDeg m n v)
  join : ∀ U, FanStatesClosed m n U → U (f 0) 0 → ∀ a j, j ≤ K → U a j

/-- The passages of a closed walk. -/
theorem fanStates_tour (H : RungsLadder G B K c) (f : ℕ → Bool) {Z : List V} (hZ : ModesTour G B (c (f 0) 0) (c (f 0) 0) Z) : ∃ m n, FanStatesTour K f m n ∧ ∀ w, fanStatesCost K c w m n = walkWeight w Z := by
  obtain ⟨m, n, h1, h2, h3, h4⟩ := fanStates_count H Z (f 0, 0) (f 0, 0) (Nat.zero_le _) (Nat.zero_le _) (looks_way hZ)
  refine ⟨m, n, ⟨h1, fun v => ?_, fun U hU h0 a j hj => h4 U hU h0 a j hj ((hZ.mem _).2 (H.node a hj))⟩, h2⟩
  have := h3 v
  rw [Nat.even_iff] at this ⊢; omega

/-- No used link leads out at the left end `p` of the run. -/
def FanStatesTour.L (_ : FanStatesTour K f m n) (p q : ℕ) : Prop := FanStatesLeft p q (q < K) (m (!f p)) n

/-- The same at the right end `q`. -/
def FanStatesTour.R (_ : FanStatesTour K f m n) (p q : ℕ) : Prop := FanStatesRight p q (0 < p) (m (!f p)) n

/-- The run on the left of the change `p` has no way on to it. -/
def FanStatesTour.stuckR (T : FanStatesTour K f m n) (p : ℕ) : Prop := ∃ p', FanStatesRun K f p' p ∧ T.R p' p

/-- The run on the right of the change `q` has no way on to it. -/
def FanStatesTour.stuckL (T : FanStatesTour K f m n) (q : ℕ) : Prop := ∃ r, FanStatesRun K f q r ∧ T.L q r

/-- **A run is not cut off at both ends**: if the runs on both sides have no way on to it, one of its rungs is used. -/
theorem FanStatesTour.apart (T : FanStatesTour K f m n) (h : FanStatesRun K f p q) (hR : T.stuckR p) (hL : T.stuckL q) (h1 : n p = 0) (h2 : n q = 0) (h3 : ∀ i, p < i → i < q → n i = 0) : False := by
  obtain ⟨p', h', x, x1, x2, x3, x4, x5⟩ := hR
  obtain ⟨r, h'', y, y1, y2, y3, y4, y5⟩ := hL
  have pp := h'.lt
  have pq := h.lt
  have qr := h''.lt
  have rK := h''.le
  have e0 : f p' ≠ f p := by
    have := h'.right (by omega)
    rwa [h'.same (p - 1) (by omega) (by omega)] at this
  have e1 : (!f p') = f p := by revert e0; cases f p' <;> cases f p <;> simp
  have e2 : (!f q) = f p := by
    have := h.right (by omega)
    rw [h.same (q - 1) (by omega) (by omega)] at this
    revert this; cases f q <;> cases f p <;> simp
  rw [e1] at x4
  rw [e2] at y4
  have := T.join (fun b i => ¬ (b = f p ∧ x ≤ i ∧ i ≤ y)) ⟨fun b j e => ?_, fun j e => ?_⟩ ?_ (f p) p (by omega)
  · exact this ⟨rfl, x2, by omega⟩
  · have hj := T.inside.1 b j e
    by_cases hb : b = f p
    · subst hb
      have n1 : j + 1 ≠ x := fun e' => by
        subst e'
        rcases x1.lt_or_eq with k | k
        · exact e (by have := x4 k; rwa [Nat.add_sub_cancel] at this)
        · exact x3 k.symm (by omega)
      have n2 : j ≠ y := fun e' => by
        subst e'
        rcases y2.lt_or_eq with k | k
        · exact e (y4 k)
        · exact y3 k (by omega)
      simp only [true_and]; omega
    · simp [hb]
  · have k : ¬ (x ≤ j ∧ j ≤ y) := fun k => by
      rcases lt_trichotomy j p with k' | k' | k'
      · exact e (x5 j k.1 k')
      · exact e (k' ▸ h1)
      · rcases lt_trichotomy j q with k'' | k'' | k''
        exacts [e (h3 j k' k''), e (k'' ▸ h2), e (y5 j k'' k.2)]
    simp [k]
  · rintro ⟨k1, k2, -⟩
    have hp : p' = 0 := by
      have : x = 0 := by omega
      by_contra h0
      exact x3 (by omega) (by omega)
    rw [hp] at e0
    exact e0 k1

open Classical in
/-- The price of one end of a jump at a cut, for a rung that is used `k` times, has the weight `r` and the lower end `r₀`: `s` says that the jump must take the rung, `x` is the number of passages of the side link, and `t` says that the jump on the other side of the cut must take the rung.  If only that one must and the rung is not used, a way that is left over pays for it. -/
noncomputable def fanStatesPay (s t : Prop) (k x : ℕ) (r r₀ : ℝ) : ℝ := (if s then (if k = 0 then r₀ else r) else 0) - if (¬ s ∧ Even x) ∧ t ∧ k = 0 then r₀ else 0

/-- The price at the left end of a run. -/
noncomputable def FanStatesTour.payL (T : FanStatesTour K f m n) (c : Bool → ℕ → V) (lo w : Sym2 V → ℝ) (p q : ℕ) : ℝ :=
  if 0 < p then fanStatesPay (T.L p q) (T.stuckR p) (n p) (m (!f p) p) (rungsRung c w p) (rungsRung c lo p) else (n p : ℝ) * rungsRung c w p

/-- The price at the right end of a run. -/
noncomputable def FanStatesTour.payR (T : FanStatesTour K f m n) (c : Bool → ℕ → V) (lo w : Sym2 V → ℝ) (p q : ℕ) : ℝ :=
  if q < K then fanStatesPay (T.R p q) (T.stuckL q) (n q) (m (!f p) (q - 1)) (rungsRung c w q) (rungsRung c lo q) else (n q : ℝ) * rungsRung c w q

/-- **The price of a run** in a closed walk. -/
noncomputable def FanStatesTour.pay (T : FanStatesTour K f m n) (c : Bool → ℕ → V) (lo w : Sym2 V → ℝ) (p q : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico p q, (m (!f p) j : ℝ) * rungsSide c w (!f p) j + T.payL c lo w p q + ∑ i ∈ Finset.Ico (p + 1) q, (n i : ℝ) * rungsRung c w i + T.payR c lo w p q

/-- A sum over the columns of a run, with the two ends apart. -/
theorem fanStates_ends (h : p < q) (g : ℕ → ℝ) : ∑ i ∈ Finset.Ico p (q + 1), g i = g p + ∑ i ∈ Finset.Ico (p + 1) q, g i + g q := by
  rw [Finset.sum_Ico_succ_top h.le, Finset.sum_eq_sum_Ico_succ_bot h]

/-- A set of columns that is closed for the links inside a run and has no rung is empty. -/
theorem FanStatesTour.whole (T : FanStatesTour K f m n) (h : FanStatesRun K f p q) : FanStatesWhole p q (0 < p) (q < K) (m (!f p)) n := by
  intro U h1 h2 i hi
  have := T.join (fun b j => ¬ (b = !f p ∧ U j)) ⟨fun b j e => ?_, fun j e => ?_⟩ ?_ (!f p) i ((h1 i hi).2.1.trans h.le)
  · exact this ⟨rfl, hi⟩
  · by_cases hb : b = !f p
    · subst hb
      have hj := T.inside.1 _ j e
      by_cases k : p ≤ j ∧ j < q
      · simp only [true_and]; exact not_congr (h2 j k.1 k.2 e)
      · have k1 : ¬ U j := fun hu => by
          obtain ⟨b1, b2, b3, b4, -⟩ := h1 j hu
          exact b4 (by omega) (by omega)
        have k2 : ¬ U (j + 1) := fun hu => by
          obtain ⟨b1, b2, b3, b4, -⟩ := h1 (j + 1) hu
          exact b3 (by omega) (by omega)
        simp [k1, k2]
    · simp [hb]
  · have : ¬ U j := fun hu => e (h1 j hu).2.2.2.2
    simp [this]
  · rintro ⟨e, hu⟩
    obtain ⟨b1, -, b3, -⟩ := h1 0 hu
    have : p = 0 := by omega
    subst this
    simp at e

/-- **The jump that a closed walk leaves in a run**: weights `w'` between `lo` and `w`, and a jump whose price for `w'` is at most the price of the run, up to twice the links on the side `f`.  If the rung at an end is used, or a way goes on from the side link there, `w'` is true at this end. -/
theorem FanStatesTour.jump (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (W : FanStatesWays K c lo f) (h : FanStatesRun K f p q) {u v : Bool} (hu : 0 < p ↔ u = !f p) (hv : q < K ↔ v = !f p)
    (T : FanStatesTour K f m n) {w : Sym2 V → ℝ} (hw : ChordsOk G B lo θ w) :
    ∃ w' l, ChordsOk G B lo θ w' ∧ FanStatesJump G B c (!f p) u v p q l ∧ walkWeight w' l ≤ T.pay c lo w p q + 2 * ∑ j ∈ Finset.Ico p q, rungsSide c w (f p) j ∧
      (0 < p → ¬ T.L p q ∨ n p ≠ 0 → ∀ z, w s(c u p, z) = w' s(c u p, z)) ∧ (q < K → ¬ T.R p q ∨ n q ≠ 0 → ∀ z, w s(c v q, z) = w' s(c v q, z)) := by
  classical
  set a := !f p with ha
  have hpq := h.lt
  have hq := h.le
  have mid : ∀ i, p < i → i < q → Even (n i + m a (i - 1) + m a i) := fun i i1 _ => by
    have := T.even (a, i)
    simp only [fanStatesDeg] at this
    rwa [ite_eq_right (by omega)] at this
  have hl : ¬ 0 < p → Even (n p + m a p) := fun h0 => by
    have := T.even (a, p)
    simp only [fanStatesDeg] at this
    rwa [ite_eq_left (by omega), add_zero] at this
  have hr : ¬ q < K → Even (n q + m a (q - 1)) := fun h0 => by
    have := T.even (a, q)
    simp only [fanStatesDeg] at this
    have h3 : m a q = 0 := by_contra fun e => h0 (T.inside.1 a q e)
    rwa [ite_eq_right (by omega), h3, add_zero] at this
  obtain ⟨L', n', r1, r2, r3, r4, r5⟩ := fanStates_run (lc := 0 < p) (rc := q < K) (L := m a) (n := n) hpq mid hl hr (T.whole h)
  obtain ⟨l, l1, l2⟩ := fanStates_jump H hpq hq hu hv r1 r2 r3 r4
  let X : Sym2 V → Prop := fun E => (E = s(c false p, c true p) ∧ 0 < p ∧ T.L p q ∧ n p = 0) ∨ (E = s(c false q, c true q) ∧ q < K ∧ T.R p q ∧ n q = 0)
  let w' : Sym2 V → ℝ := fun E => if X E then lo E else w E
  have w1 : ChordsOk G B lo θ w' := fun x y hxy => by
    dsimp only [w']
    split_ifs
    · have := hlo x y hxy
      have a1 := hw x y hxy
      exact ⟨le_rfl, a1.1.trans a1.2⟩
    · exact hw x y hxy
  have w2 : ∀ x y, BranchLink G B x y → w' s(x, y) ≤ w s(x, y) := fun x y hxy => by
    dsimp only [w']
    split_ifs
    exacts [(hw x y hxy).1, le_rfl]
  have rn : ∀ b i, i ≤ K → ∀ b' j, j ≤ K → ∀ z, s(c b i, z) = s(c b' j, c (!b') j) → i = j := fun b i hi b' j hj z e => by
    rcases Sym2.eq_iff.1 e with ⟨e, -⟩ | ⟨e, -⟩
    exacts [(H.inj _ _ _ _ hi hj e).2, (H.inj _ _ _ _ hi hj e).2]
  refine ⟨w', l, w1, l1, (l2 w' fun x y hxy => (hlo x y hxy).le.trans (w1 x y hxy).1).trans ?_, fun p0 hp z => ?_, fun q0 hp z => ?_⟩
  · have pos : ∀ i ≤ K, 0 ≤ rungsRung c lo i := fun i hi => (hlo _ _ (H.rung false hi)).le
    have big : ∀ i ≤ K, rungsRung c lo i ≤ rungsRung c w' i := fun i hi => (w1 _ _ (H.rung false hi)).1
    have sb : ∀ i j, p ≤ i → j ≤ q → ∑ k ∈ Finset.Ico i j, rungsSide c lo a k ≤ ∑ k ∈ Finset.Ico i j, rungsSide c w' a k := fun i j i1 i2 =>
      Finset.sum_le_sum fun k hk => (w1 _ _ (H.side a (by have := Finset.mem_Ico.1 hk; omega))).1
    obtain ⟨x₀, x1, x2, x3⟩ : ∃ x₀ : ℝ, (T.stuckR p ∧ n p = 0 → x₀ = rungsRung c lo p) ∧ (¬ (T.stuckR p ∧ n p = 0) → x₀ = 0) ∧ x₀ ≤ rungsRung c lo p :=
      ⟨if T.stuckR p ∧ n p = 0 then rungsRung c lo p else 0, fun h => ite_eq_left h, fun h => ite_eq_right h, by split_ifs; exacts [le_rfl, pos p (by omega)]⟩
    obtain ⟨y₀, y1, y2, y3⟩ : ∃ y₀ : ℝ, (T.stuckL q ∧ n q = 0 → y₀ = rungsRung c lo q) ∧ (¬ (T.stuckL q ∧ n q = 0) → y₀ = 0) ∧ y₀ ≤ rungsRung c lo q :=
      ⟨if T.stuckL q ∧ n q = 0 then rungsRung c lo q else 0, fun h => ite_eq_left h, fun h => ite_eq_right h, by split_ifs; exacts [le_rfl, pos q hq]⟩
    have b1 := r5 (rungsSide c w' a) (rungsRung c w') x₀ y₀ (fun i _ i2 => (pos i (by omega)).trans (big i (by omega)))
      (fun p0 i i1 i2 i3 => (x3.trans (W.left p q h p0 i i1 i2 i3)).trans (add_le_add (sb p i le_rfl i2) (big i (by omega))))
      (fun q0 i i1 i2 i3 => (y3.trans (W.right p q h q0 i i1 i2 i3)).trans (add_le_add (big i (by omega)) (sb i q i1 le_rfl)))
      fun p0 q0 h3 => by
        have c1 := (W.both p q h p0 q0).1.trans (sb p q le_rfl le_rfl)
        have c2 := (W.both p q h p0 q0).2.trans (sb p q le_rfl le_rfl)
        by_cases g1 : T.stuckR p ∧ n p = 0
        · by_cases g2 : T.stuckL q ∧ n q = 0
          · exact (T.apart h g1.1 g2.1 g1.2 g2.2 h3).elim
          · rw [y2 g2, add_zero]; exact x3.trans c1
        · rw [x2 g1, zero_add]; exact y3.trans c2
    have b2 : ∑ j ∈ Finset.Ico p q, (m a j : ℝ) * rungsSide c w' a j ≤ ∑ j ∈ Finset.Ico p q, (m a j : ℝ) * rungsSide c w a j := Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (w2 _ _ (H.side a (by have := Finset.mem_Ico.1 hj; omega))) (Nat.cast_nonneg _)
    have b3 : ∑ j ∈ Finset.Ico p q, rungsSide c w' (!a) j ≤ ∑ j ∈ Finset.Ico p q, rungsSide c w (f p) j := by
      rw [ha, Bool.not_not]
      exact Finset.sum_le_sum fun j hj => w2 _ _ (H.side (f p) (by have := Finset.mem_Ico.1 hj; omega))
    have b4 : ∑ i ∈ Finset.Ico (p + 1) q, (fanStatesEnds p q (0 < p) (q < K) (m a) n i : ℝ) * rungsRung c w' i ≤ ∑ i ∈ Finset.Ico (p + 1) q, (n i : ℝ) * rungsRung c w i := Finset.sum_le_sum fun i hi => by
      have hi := Finset.mem_Ico.1 hi
      have : fanStatesEnds p q (0 < p) (q < K) (m a) n i = n i := by
        unfold fanStatesEnds; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [this]
      exact mul_le_mul_of_nonneg_left (w2 _ _ (H.rung false (by omega))) (Nat.cast_nonneg _)
    have b5 : (fanStatesEnds p q (0 < p) (q < K) (m a) n p : ℝ) * rungsRung c w' p - (if 0 < p ∧ ¬ FanStatesLeft p q (q < K) (m a) n ∧ Even (m a p) then x₀ else 0) ≤ T.payL c lo w p q := by
      unfold FanStatesTour.payL fanStatesPay
      have e : T.L p q = FanStatesLeft p q (q < K) (m a) n := rfl
      by_cases p0 : 0 < p
      · rw [ite_eq_left p0]
        have : fanStatesEnds p q (0 < p) (q < K) (m a) n p = if FanStatesLeft p q (q < K) (m a) n then 1 else 0 := by
          unfold fanStatesEnds; rw [ite_eq_left ⟨rfl, p0⟩]
        rw [this, e]
        have e' : (if 0 < p ∧ ¬ FanStatesLeft p q (q < K) (m a) n ∧ Even (m a p) then x₀ else 0) = if (¬ FanStatesLeft p q (q < K) (m a) n ∧ Even (m a p)) ∧ T.stuckR p ∧ n p = 0 then rungsRung c lo p else 0 := by
          by_cases g1 : ¬ FanStatesLeft p q (q < K) (m a) n ∧ Even (m a p)
          · rw [ite_eq_left ⟨p0, g1⟩]
            by_cases g2 : T.stuckR p ∧ n p = 0
            · rw [x1 g2, ite_eq_left ⟨g1, g2⟩]
            · rw [x2 g2, ite_eq_right fun h' => g2 h'.2]
          · rw [ite_eq_right fun h' => g1 h'.2, ite_eq_right fun h' => g1 h'.1]
        rw [e']
        refine sub_le_sub ?_ (le_of_eq (by congr))
        by_cases hL : FanStatesLeft p q (q < K) (m a) n
        · rw [ite_eq_left hL, ite_eq_left hL, Nat.cast_one, one_mul]
          by_cases k0 : n p = 0
          · rw [ite_eq_left k0]
            exact (ite_eq_left (Or.inl ⟨rfl, p0, hL, k0⟩) : w' s(c false p, c true p) = _).le
          · rw [ite_eq_right k0]; exact w2 _ _ (H.rung false (by omega))
        · rw [ite_eq_right hL, ite_eq_right hL, Nat.cast_zero, zero_mul]
      · rw [ite_eq_right p0, ite_eq_right fun h' => p0 h'.1, sub_zero]
        have : fanStatesEnds p q (0 < p) (q < K) (m a) n p = n p := by
          unfold fanStatesEnds; rw [ite_eq_right (fun h' => p0 h'.2), ite_eq_right (by omega)]
        rw [this]
        exact mul_le_mul_of_nonneg_left (w2 _ _ (H.rung false (by omega))) (Nat.cast_nonneg _)
    have b6 : (fanStatesEnds p q (0 < p) (q < K) (m a) n q : ℝ) * rungsRung c w' q - (if q < K ∧ ¬ FanStatesRight p q (0 < p) (m a) n ∧ Even (m a (q - 1)) then y₀ else 0) ≤ T.payR c lo w p q := by
      unfold FanStatesTour.payR fanStatesPay
      have e : T.R p q = FanStatesRight p q (0 < p) (m a) n := rfl
      by_cases q0 : q < K
      · rw [ite_eq_left q0]
        have : fanStatesEnds p q (0 < p) (q < K) (m a) n q = if FanStatesRight p q (0 < p) (m a) n then 1 else 0 := by
          unfold fanStatesEnds; rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, q0⟩]
        rw [this, e]
        have e' : (if q < K ∧ ¬ FanStatesRight p q (0 < p) (m a) n ∧ Even (m a (q - 1)) then y₀ else 0) = if (¬ FanStatesRight p q (0 < p) (m a) n ∧ Even (m a (q - 1))) ∧ T.stuckL q ∧ n q = 0 then rungsRung c lo q else 0 := by
          by_cases g1 : ¬ FanStatesRight p q (0 < p) (m a) n ∧ Even (m a (q - 1))
          · rw [ite_eq_left ⟨q0, g1⟩]
            by_cases g2 : T.stuckL q ∧ n q = 0
            · rw [y1 g2, ite_eq_left ⟨g1, g2⟩]
            · rw [y2 g2, ite_eq_right fun h' => g2 h'.2]
          · rw [ite_eq_right fun h' => g1 h'.2, ite_eq_right fun h' => g1 h'.1]
        rw [e']
        refine sub_le_sub ?_ (le_of_eq (by congr))
        by_cases hL : FanStatesRight p q (0 < p) (m a) n
        · rw [ite_eq_left hL, ite_eq_left hL, Nat.cast_one, one_mul]
          by_cases k0 : n q = 0
          · rw [ite_eq_left k0]
            exact (ite_eq_left (Or.inr ⟨rfl, q0, hL, k0⟩) : w' s(c false q, c true q) = _).le
          · rw [ite_eq_right k0]; exact w2 _ _ (H.rung false (by omega))
        · rw [ite_eq_right hL, ite_eq_right hL, Nat.cast_zero, zero_mul]
      · rw [ite_eq_right q0, ite_eq_right fun h' => q0 h'.1, sub_zero]
        have : fanStatesEnds p q (0 < p) (q < K) (m a) n q = n q := by
          unfold fanStatesEnds; rw [ite_eq_right (by omega), ite_eq_right (fun h' => q0 h'.2)]
        rw [this]
        exact mul_le_mul_of_nonneg_left (w2 _ _ (H.rung false (by omega))) (Nat.cast_nonneg _)
    rw [fanStates_ends hpq] at b1
    rw [fanStates_ends hpq fun i => (fanStatesEnds p q (0 < p) (q < K) (m a) n i : ℝ) * rungsRung c w' i] at b1
    rw [fanStates_ends hpq]
    unfold FanStatesTour.pay
    rw [← ha]
    by_cases g1 : 0 < p ∧ ¬ FanStatesLeft p q (q < K) (m a) n ∧ Even (m a p)
    all_goals by_cases g2 : q < K ∧ ¬ FanStatesRight p q (0 < p) (m a) n ∧ Even (m a (q - 1))
    · rw [ite_eq_left g1, ite_eq_left g2] at b1; rw [ite_eq_left g1] at b5; rw [ite_eq_left g2] at b6; linarith
    · rw [ite_eq_left g1, ite_eq_right g2] at b1; rw [ite_eq_left g1] at b5; rw [ite_eq_right g2] at b6; linarith
    · rw [ite_eq_right g1, ite_eq_left g2] at b1; rw [ite_eq_right g1] at b5; rw [ite_eq_left g2] at b6; linarith
    · rw [ite_eq_right g1, ite_eq_right g2] at b1; rw [ite_eq_right g1] at b5; rw [ite_eq_right g2] at b6; linarith
  · refine (ite_eq_right ?_ : w' _ = _).symm
    rintro (⟨-, -, k1, k2⟩ | ⟨e, -⟩)
    · exact hp.elim (fun h' => h' k1) fun h' => h' k2
    · exact absurd (rn _ _ (by omega) false _ hq _ e) hpq.ne
  · refine (ite_eq_right ?_ : w' _ = _).symm
    rintro (⟨e, -⟩ | ⟨-, -, k1, k2⟩)
    · exact absurd (rn _ _ hq false _ (by omega) _ e) hpq.ne'
    · exact hp.elim (fun h' => h' k1) fun h' => h' k2

/-- There is a jump in each run. -/
theorem fanStates_some (H : RungsLadder G B K c) (h : FanStatesRun K f p q) {u v : Bool} (hu : 0 < p ↔ u = !f p) (hv : q < K ↔ v = !f p) : ∃ l, FanStatesJump G B c (!f p) u v p q l := by
  classical
  have hpq := h.lt
  obtain ⟨n, n1, n2, n3⟩ : ∃ n : ℕ → ℕ, n p = (if 0 < p then 0 else 1) ∧ n q = (if q < K then 0 else 1) ∧ ∀ i, p < i → i < q → n i = 0 :=
    ⟨fun i => if i = p then (if 0 < p then 0 else 1) else if i = q then (if q < K then 0 else 1) else 0, by simp, by simp [hpq.ne'], fun i i1 i2 => by simp [i1.ne', i2.ne]⟩
  obtain ⟨l, hl, -⟩ := fanStates_jump (L := fun _ => 1) (n := n) H hpq h.le hu hv (fun i i1 i2 => by rw [n3 i i1 i2]; decide) ⟨fun h' => by rw [n1, ite_eq_right h']; decide, fun h' => by rw [n1, ite_eq_left h']; decide⟩
    ⟨fun h' => by rw [n2, ite_eq_right h']; decide, fun h' => by rw [n2, ite_eq_left h']; decide⟩ fun U h1 h2 i hi => by
      have k : ∀ d, p + d ≤ q → U (p + d) → U p := fun d => by
        induction d with
        | zero => exact fun _ h => h
        | succ d ih => exact fun h h' => ih (by omega) ((h2 (p + d) (by omega) (by omega) one_ne_zero).2 h')
      obtain ⟨b1, b2, -⟩ := h1 i hi
      have hp := k (i - p) (by omega) (by rwa [show p + (i - p) = i by omega])
      obtain ⟨-, -, b3, -, b5⟩ := h1 p hp
      rw [n1, ite_eq_right (b3 rfl)] at b5
      exact one_ne_zero b5
  exact ⟨l, hl⟩

open Classical in
/-- **The jump over a run, forwards**: an online way that loses nothing against the price of the run in any closed walk, up to the links on the side `f`; it gains a part of `μ` if the closed walk uses the rung at the start or has a way from the side link there. -/
theorem fanStates_forward [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (W : FanStatesWays K c lo f) (h : FanStatesRun K f p q) {u v : Bool} (hu : 0 < p ↔ u = !f p) (hv : q < K ↔ v = !f p)
    {μ : ℝ} (hμ : 0 ≤ μ) (m1 : 0 < p → μ ≤ rungsRung c lo p ∧ μ ≤ rungsSide c lo (!f p) p) :
    ∃ J, ModesOnline J ∧ (∀ w, FanStatesJump G B c (!f p) u v p q (J w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) (T : FanStatesTour K f m n),
      walkWeight w (J w) + (if 0 < p ∧ (¬ T.L p q ∨ n p ≠ 0) then μ / 100 else 0) ≤ θ * T.pay c lo w p q + 4 * ∑ j ∈ Finset.Ico p q, rungsSide c w (f p) j := by
  have hpq := h.lt
  have hq := h.le
  have ne : c u p ≠ c v q := fun e => hpq.ne (H.inj _ _ _ _ (by omega) hq e).2
  obtain ⟨μ', e1, e2, e3⟩ : ∃ μ' : ℝ, 0 ≤ μ' ∧ (0 < p → μ' = μ) ∧ (¬ 0 < p → μ' = 0) := ⟨if 0 < p then μ else 0, by split_ifs; exacts [hμ, le_rfl], fun h => ite_eq_left h, fun h => ite_eq_right h⟩
  obtain ⟨J, j1, j2, j3⟩ := fanStates_pick (T := FanStatesJump G B c (!f p) u v p q) (μ := μ') h1 h2 hlo (fun l hl => hl.way) (fanStates_some H h hu hv) e1 fun l hl => by
    obtain ⟨z, z1, z2, z3⟩ := fanStates_first hl.way ne
    refine ⟨z, z2, ?_⟩
    by_cases p0 : 0 < p
    · rw [e2 p0]
      obtain ⟨b, i, i1, i2, rfl⟩ := hl.inside z z3
      rw [hu.1 p0] at z1 ⊢
      rcases (H.link _ _).1 z1 with ⟨a, j, hj, k1, k2⟩ | ⟨a, j, hj, ⟨k1, k2⟩ | ⟨k1, k2⟩⟩
      · obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ (by omega) hj k1
        rw [k2, rungs_rung lo]; exact (m1 p0).1
      · obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ (by omega) hj.le k1
        rw [k2]; exact (m1 p0).2
      · obtain ⟨-, k1⟩ := H.inj _ _ _ _ (by omega) (by omega) k1
        obtain ⟨-, k2⟩ := H.inj _ _ _ _ (by omega) (by omega) k2
        omega
    · rw [e3 p0]; exact (hlo _ _ z1).le
  refine ⟨J, j1, j2, fun w hw m n T => ?_⟩
  obtain ⟨w', l, w1, l1, l2, l3, -⟩ := T.jump H hlo W h hu hv hw
  obtain ⟨a1, a2⟩ := j3 w w' hw w1 l l1
  have s0 : 0 ≤ ∑ j ∈ Finset.Ico p q, rungsSide c w (f p) j := Finset.sum_nonneg fun j hj => by
    have := H.side (f p) (show j < K by have := Finset.mem_Ico.1 hj; omega)
    exact (hlo _ _ this).le.trans (hw _ _ this).1
  have a3 := mul_le_mul_of_nonneg_left l2 (show 0 ≤ θ by linarith)
  have a4 := mul_le_mul_of_nonneg_right h2 s0
  split_ifs with hc
  · have := a2 fun z _ => l3 hc.1 hc.2 z
    rw [e2 hc.1] at this
    linarith
  · linarith

open Classical in
/-- **The jump over a run, backwards.** -/
theorem fanStates_back [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (W : FanStatesWays K c lo f) (h : FanStatesRun K f p q) {u v : Bool} (hu : 0 < p ↔ u = !f p) (hv : q < K ↔ v = !f p)
    {μ : ℝ} (hμ : 0 ≤ μ) (m1 : q < K → μ ≤ rungsRung c lo q ∧ μ ≤ rungsSide c lo (!f p) (q - 1)) :
    ∃ J, ModesOnline J ∧ (∀ w, FanStatesJump G B c (!f p) u v p q (J w).reverse) ∧ ∀ w, ChordsOk G B lo θ w → ∀ (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) (T : FanStatesTour K f m n),
      walkWeight w (J w) + (if q < K ∧ (¬ T.R p q ∨ n q ≠ 0) then μ / 100 else 0) ≤ θ * T.pay c lo w p q + 4 * ∑ j ∈ Finset.Ico p q, rungsSide c w (f p) j := by
  have hpq := h.lt
  have hq := h.le
  have ne : c v q ≠ c u p := fun e => hpq.ne' (H.inj _ _ _ _ hq (by omega) e).2
  obtain ⟨μ', e1, e2, e3⟩ : ∃ μ' : ℝ, 0 ≤ μ' ∧ (q < K → μ' = μ) ∧ (¬ q < K → μ' = 0) := ⟨if q < K then μ else 0, by split_ifs; exacts [hμ, le_rfl], fun h => ite_eq_left h, fun h => ite_eq_right h⟩
  have rv : ∀ l : List V, FanStatesJump G B c (!f p) u v p q l.reverse → LooksWay G B (c v q) (c u p) l := fun l hl => by
    have := fanHubs_reverse hl.way; rwa [List.reverse_reverse] at this
  obtain ⟨J, j1, j2, j3⟩ := fanStates_pick (T := fun l => FanStatesJump G B c (!f p) u v p q l.reverse) (μ := μ') h1 h2 hlo rv (by
      obtain ⟨l, hl⟩ := fanStates_some H h hu hv
      exact ⟨l.reverse, by rwa [List.reverse_reverse]⟩) e1 fun l hl => by
    obtain ⟨z, z1, z2, z3⟩ := fanStates_first (rv l hl) ne
    refine ⟨z, z2, ?_⟩
    by_cases p0 : q < K
    · rw [e2 p0]
      obtain ⟨b, i, i1, i2, rfl⟩ := hl.inside z (List.mem_reverse.2 z3)
      rw [hv.1 p0] at z1 ⊢
      rcases (H.link _ _).1 z1 with ⟨a, j, hj, k1, k2⟩ | ⟨a, j, hj, ⟨k1, k2⟩ | ⟨k1, k2⟩⟩
      · obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ hq hj k1
        rw [k2, rungs_rung lo]; exact (m1 p0).1
      · obtain ⟨-, k1⟩ := H.inj _ _ _ _ hq hj.le k1
        obtain ⟨-, k2⟩ := H.inj _ _ _ _ (by omega) (by omega) k2
        omega
      · obtain ⟨rfl, rfl⟩ := H.inj _ _ _ _ hq hj k1
        rw [k2, Sym2.eq_swap]
        exact (m1 p0).2
    · rw [e3 p0]; exact (hlo _ _ z1).le
  refine ⟨J, j1, j2, fun w hw m n T => ?_⟩
  obtain ⟨w', l, w1, l1, l2, -, l3⟩ := T.jump H hlo W h hu hv hw
  obtain ⟨a1, a2⟩ := j3 w w' hw w1 l.reverse (by rwa [List.reverse_reverse])
  rw [looks_reverse] at a1 a2
  have s0 : 0 ≤ ∑ j ∈ Finset.Ico p q, rungsSide c w (f p) j := Finset.sum_nonneg fun j hj => by
    have := H.side (f p) (show j < K by have := Finset.mem_Ico.1 hj; omega)
    exact (hlo _ _ this).le.trans (hw _ _ this).1
  have a3 := mul_le_mul_of_nonneg_left l2 (show 0 ≤ θ by linarith)
  have a4 := mul_le_mul_of_nonneg_right h2 s0
  split_ifs with hc
  · have := a2 fun z _ => l3 hc.1 hc.2 z
    rw [e2 hc.1] at this
    linarith
  · linarith

end Runs

/-! ## All runs: out along one side and back along the other one -/

section Tour

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {f : ℕ → Bool} {p q r : ℕ} {m : Bool → ℕ → ℕ} {n : ℕ → ℕ}

/-- **Not both jumps at a cut are without a true link**: if neither side link leads on and the rung is not used, the walk does not get over the cut. -/
theorem FanStatesTour.cut (T : FanStatesTour K f m n) (h : FanStatesRun K f p q) (h' : FanStatesRun K f q r) (hR : T.R p q) (hL : T.L q r) : n q ≠ 0 := by
  intro h0
  obtain ⟨x, x1, x2, x3, x4, x5⟩ := hR
  obtain ⟨y, y1, y2, y3, y4, y5⟩ := hL
  have hq : q < K := h'.lt.trans_le h'.le
  have e1 : f q = !f p := by
    have a1 := h.right hq
    rw [h.same (q - 1) (by have := h.lt; omega) (by have := h.lt; omega)] at a1
    revert a1; cases f p <;> cases f q <;> simp
  set a := !f p with ha
  rw [e1] at y4
  have := T.join (fun b i => ¬ ((b = a ∧ x ≤ i) ∨ (b = !a ∧ y < i))) ⟨fun b j e => ?_, fun j e => ?_⟩ ?_ a q hq.le
  · exact this (Or.inl ⟨rfl, x2⟩)
  · have hj := T.inside.1 b j e
    have sides : b = a ∨ b = !a := by cases a <;> cases b <;> simp
    rcases sides with rfl | rfl
    · have : j + 1 ≠ x := fun e' => by
        subst e'
        rcases x1.lt_or_eq with k | k
        · exact e (by have := x4 k; rwa [Nat.add_sub_cancel] at this)
        · exact x3 k.symm (by omega)
      have k : (a = !a) = False := by cases a <;> simp
      simp only [true_and, k, false_and, or_false]; omega
    · have : j ≠ y := fun e' => by
        subst e'
        rcases y2.lt_or_eq with k | k
        · exact e (y4 k)
        · exact y3 k (by omega)
      have k : ((!a) = a) = False := by cases a <;> simp
      simp only [true_and, k, false_and, false_or]; omega
  · have k : ¬ (x ≤ j ∧ j ≤ y) := fun k => by
      rcases lt_trichotomy j q with k' | k' | k'
      exacts [e (x5 j k.1 k'), e (k' ▸ h0), e (y5 j k' k.2)]
    cases a <;> simp <;> omega
  · rintro (⟨k1, k2⟩ | ⟨-, k2⟩)
    · have hx : x = 0 := by omega
      have hp : p = 0 := by omega
      have := x3 (by omega)
      rw [hp] at ha
      rw [← k1] at ha
      revert ha; cases f 0 <;> simp
    · omega

/-- The links that cross a cut are even in number. -/
theorem FanStatesTour.cross (T : FanStatesTour K f m n) (h : FanStatesRun K f p q) (hq : q < K) : Even (m (!f p) (q - 1) + m (!f q) q + n q) := by
  have gap : ∀ j, Even (m false j + m true j) := fun j => by
    induction j with
    | zero =>
      have a1 := T.even (false, 0)
      have a2 := T.even (true, 0)
      simp only [fanStatesDeg, ite_true] at a1 a2
      rw [Nat.even_iff] at a1 a2 ⊢; omega
    | succ j ih =>
      have a1 := T.even (false, j + 1)
      have a2 := T.even (true, j + 1)
      simp only [fanStatesDeg, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false] at a1 a2
      rw [Nat.even_iff] at a1 a2 ih ⊢; omega
  have hpq := h.lt
  have e1 : f q = !f p := by
    have a1 := h.right hq
    rw [h.same (q - 1) (by omega) (by omega)] at a1
    revert a1; cases f p <;> cases f q <;> simp
  have a1 := T.even (f p, q)
  have a2 := gap (q - 1)
  simp only [fanStatesDeg] at a1
  rw [ite_eq_right (by omega)] at a1
  rw [e1, Bool.not_not]
  rw [Nat.even_iff] at a1 a2 ⊢
  revert a1; cases f p <;> intro a1 <;> simp only [Bool.not_false, Bool.not_true] <;> omega

/-- The prices of the two jumps at a cut are together at most the price of its rung in the closed walk. -/
theorem fanStates_pays {s t s' t' : Prop} {k x y : ℕ} {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hs' : s → s') (ht' : t → t') (hs : s → Even x) (ht : t → Even y) (he : Even (x + y + k)) (hst : s → t → k ≠ 0) :
    fanStatesPay s t' k x b a + fanStatesPay t s' k y b a ≤ k * b := by
  have two : 2 ≤ k → 2 * b ≤ k * b := fun h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) (h0.trans hab)
  have one : k ≠ 0 → b ≤ k * b := fun h => le_mul_of_one_le_left (h0.trans hab) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h)
  have zero : 0 ≤ (k : ℝ) * b := mul_nonneg (Nat.cast_nonneg _) (h0.trans hab)
  unfold fanStatesPay
  by_cases h1 : s <;> by_cases h2 : t
  · have a1 := hs h1
    have a2 := ht h2
    have a3 := hst h1 h2
    have : 2 ≤ k := by rw [Nat.even_iff] at a1 a2 he; omega
    simp only [h1, h2, a3, ite_true, ite_false, not_true, false_and]; linarith [two this]
  · have a1 := hs h1
    by_cases a3 : k = 0
    · have a2 : Even y := by rw [Nat.even_iff] at a1 he ⊢; omega
      simp [h1, h2, a3, a2, hs' h1]
    · simp only [h1, h2, a3, ite_true, ite_false, not_true, and_false, false_and]
      linarith [one a3]
  · have a1 := ht h2
    by_cases a3 : k = 0
    · have a2 : Even x := by rw [Nat.even_iff] at a1 he ⊢; omega
      simp [h1, h2, a3, a2, ht' h2]
    · simp only [h1, h2, a3, ite_true, ite_false, not_true, and_false, false_and]
      linarith [one a3]
  · simp only [h1, h2, ite_false]
    split_ifs <;> linarith

open Classical in
/-- **One run, out and back**: the robot goes through the run along the side `σ` and later back along the other one.  On one of the two ways it jumps, on the other one it follows the side `f`. -/
theorem fanStates_segment [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (W : FanStatesWays K c lo f) (h : FanStatesRun K f p q) (σ : Bool)
    {μ : ℕ → ℝ} (hμ : ∀ i, 0 ≤ μ i) (m1 : 0 < p → μ p ≤ rungsRung c lo p ∧ μ p ≤ rungsSide c lo (!f p) p) (m2 : q < K → μ q ≤ rungsRung c lo q ∧ μ q ≤ rungsSide c lo (!f p) (q - 1)) :
    ∃ J₁ J₂, ModesOnline J₁ ∧ ModesOnline J₂ ∧ (∀ w, LooksWay G B (c (if 0 < p then σ else f 0) p) (c (if q < K then σ else f p) q) (J₁ w)) ∧
      (∀ w, LooksWay G B (c (if q < K then !σ else f p) q) (c (if 0 < p then !σ else f 0) p) (J₂ w)) ∧ (∀ w b i, p ≤ i → i ≤ q → c b i ∈ J₁ w ∨ c b i ∈ J₂ w) ∧
      ∀ w, ChordsOk G B lo θ w → ∀ (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) (T : FanStatesTour K f m n),
        walkWeight w (J₁ w) + walkWeight w (J₂ w) + (if f p ≠ σ ∧ 0 < p ∧ (¬ T.L p q ∨ n p ≠ 0) then μ p / 100 else 0) + (if f p = σ ∧ q < K ∧ (¬ T.R p q ∨ n q ≠ 0) then μ q / 100 else 0) ≤
          θ * T.pay c lo w p q + 5 * ∑ j ∈ Finset.Ico p q, rungsSide c w (f p) j := by
  have hpq := h.lt
  have hq := h.le
  have f0 : ¬ 0 < p → f 0 = f p := fun h0 => by rw [show p = 0 by omega]
  obtain ⟨l, l1, l2, l3, l4⟩ := fanLadders_leg H (f p) hpq.le hq
  have sides : ∀ b, b = f p ∨ b = !f p := fun b => by cases f p <;> cases b <;> simp
  have nn : (!f p) ≠ f p := by cases f p <;> simp
  by_cases hs : f p = σ
  · subst hs
    obtain ⟨J, j1, j2, j3⟩ := fanStates_back H h1 h2 hlo W h (u := if 0 < p then !f p else f 0) (v := if q < K then !f p else f p)
      ⟨fun h0 => ite_eq_left h0, fun e => by_contra fun h0 => nn (by rw [ite_eq_right h0, f0 h0] at e; exact e.symm)⟩ ⟨fun h0 => ite_eq_left h0, fun e => by_contra fun h0 => nn (by rw [ite_eq_right h0] at e; exact e.symm)⟩ (hμ q) m2
    refine ⟨fun _ => l, J, modes_online_const l, j1, fun w => ?_, fun w => ?_, fun w b i i1 i2 => ?_, fun w hw m n T => ?_⟩
    · have e1 : (if 0 < p then f p else f 0) = f p := by split_ifs with h0; exacts [rfl, f0 h0]
      rw [e1, ite_self]; exact l1
    · have := fanHubs_reverse (j2 w).way; rwa [List.reverse_reverse] at this
    · rcases sides b with rfl | rfl
      exacts [Or.inl (l4 i i1 i2), Or.inr (List.mem_reverse.1 ((j2 w).mem i i1 i2))]
    · have := j3 w hw m n T
      rw [l3 w, ite_eq_right fun h' => h'.1 rfl]
      simp only [true_and]
      linarith
  · obtain rfl : σ = !f p := (sides σ).resolve_left fun e => hs e.symm
    obtain ⟨J, j1, j2, j3⟩ := fanStates_forward H h1 h2 hlo W h (u := if 0 < p then !f p else f 0) (v := if q < K then !f p else f p)
      ⟨fun h0 => ite_eq_left h0, fun e => by_contra fun h0 => nn (by rw [ite_eq_right h0, f0 h0] at e; exact e.symm)⟩ ⟨fun h0 => ite_eq_left h0, fun e => by_contra fun h0 => nn (by rw [ite_eq_right h0] at e; exact e.symm)⟩ (hμ p) m1
    refine ⟨J, fun _ => l.reverse, j1, modes_online_const _, fun w => (j2 w).way, fun w => ?_, fun w b i i1 i2 => ?_, fun w hw m n T => ?_⟩
    · have e1 : (if 0 < p then f p else f 0) = f p := by split_ifs with h0; exacts [rfl, f0 h0]
      rw [Bool.not_not, e1, ite_self]; exact l2
    · rcases sides b with rfl | rfl
      exacts [Or.inr (List.mem_reverse.2 (l4 i i1 i2)), Or.inl ((j2 w).mem i i1 i2)]
    · have := j3 w hw m n T
      rw [looks_reverse, l3 w, ite_eq_right (c := f p = !f p ∧ _) fun h' => hs h'.1]
      simp only [ne_eq, hs, not_false_eq_true, true_and]
      linarith

/-- The next change behind the column `p`, or the last column. -/
theorem fanStates_next (hp : p < K) (hl : 0 < p → f (p - 1) ≠ f p) : ∃ q, FanStatesRun K f p q := by
  classical
  have hex : ∃ q, p < q ∧ (q = K ∨ f (q - 1) ≠ f q) := ⟨K, hp, Or.inl rfl⟩
  obtain ⟨a1, a2⟩ := Nat.find_spec hex
  have a3 : ∀ q, p < q → q < Nat.find hex → q ≠ K ∧ f (q - 1) = f q := fun q q1 q2 => by
    have := Nat.find_min hex q2
    push Not at this
    exact this q1
  have a4 : Nat.find hex ≤ K := Nat.find_min' hex ⟨hp, Or.inl rfl⟩
  refine ⟨_, a1, a4, fun j j1 => ?_, hl, fun h => a2.resolve_left h.ne⟩
  induction j, j1 using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ j j1 ih =>
    intro j2
    have := (a3 (j + 1) (by omega) j2).2
    rw [Nat.add_sub_cancel] at this
    rw [← this]; exact ih (by omega)

/-- The gains at the changes behind the column `p` where the robot jumps away on both of its ways. -/
noncomputable def fanStatesGain (K : ℕ) (f : ℕ → Bool) (μ : ℕ → ℝ) (σ : Bool) (p : ℕ) : ℝ := ∑ i ∈ Finset.Ico (p + 1) K, if f (i - 1) ≠ f i ∧ f i ≠ σ then μ i / 100 else 0

open Classical in
/-- **All runs from the column `p` on**, by induction from the right: out along the side `σ`, the runs behind, and back along the other side. -/
theorem fanStates_runs [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (W : FanStatesWays K c lo f) (σ : Bool)
    {μ : ℕ → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hm : ∀ i, 0 < i → i < K → f (i - 1) ≠ f i → μ i ≤ rungsRung c lo i ∧ μ i ≤ rungsSide c lo (!f i) i ∧ μ i ≤ rungsSide c lo (!f (i - 1)) (i - 1)) :
    ∀ d p q, K - p ≤ d → FanStatesRun K f p q → ∃ J, ModesOnline J ∧ (∀ w, LooksWay G B (c (if 0 < p then σ else f 0) p) (c (if 0 < p then !σ else f 0) p) (J w)) ∧ (∀ w b i, p ≤ i → i ≤ K → c b i ∈ J w) ∧
      ∀ w, ChordsOk G B lo θ w → ∀ (m : Bool → ℕ → ℕ) (n : ℕ → ℕ) (T : FanStatesTour K f m n),
        walkWeight w (J w) + fanStatesGain K f μ σ p + (if f p ≠ σ ∧ 0 < p ∧ (¬ T.L p q ∨ n p ≠ 0) then μ p / 100 else 0) ≤
          θ * (∑ j ∈ Finset.Ico p K, (m (!f j) j : ℝ) * rungsSide c w (!f j) j + T.payL c lo w p q + ∑ i ∈ Finset.Ico (p + 1) (K + 1), (n i : ℝ) * rungsRung c w i) + 5 * ∑ j ∈ Finset.Ico p K, rungsSide c w (f j) j := by
  intro d
  induction d with
  | zero => intro p q hd h; have := h.lt; have := h.le; omega
  | succ d ih =>
    intro p q hd h
    have hpq := h.lt
    have hq := h.le
    have last : f (q - 1) = f p := h.same (q - 1) (by omega) (by omega)
    obtain ⟨J₁, J₂, o1, o2, w1, w2, mm, cost⟩ := fanStates_segment H h1 h2 hlo W h σ hμ (fun p0 => ⟨(hm p p0 (by omega) (h.left p0)).1, (hm p p0 (by omega) (h.left p0)).2.1⟩)
      (fun q0 => ⟨(hm q (by omega) q0 (h.right q0)).1, by have := (hm q (by omega) q0 (h.right q0)).2.2; rwa [last] at this⟩)
    have s1 : ∀ (g : Bool → ℕ → ℝ), ∑ j ∈ Finset.Ico p q, g (f p) j = ∑ j ∈ Finset.Ico p q, g (f j) j := fun g => Finset.sum_congr rfl fun j hj => by rw [h.same j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2]
    rcases hq.lt_or_eq with q0 | rfl
    · obtain ⟨r, h'⟩ := fanStates_next q0 fun _ => h.right q0
      obtain ⟨J₃, o3, w3, m3, cost'⟩ := ih q r (by omega) h'
      have qp : 0 < q := by omega
      simp only [q0, ite_true] at w1 w2
      simp only [qp, ite_true] at w3
      obtain ⟨J₄, o4, w4, c4, m4⟩ := fanGate_then o1 w1 o3 w3
      obtain ⟨J, o5, w5, c5, m5⟩ := fanGate_then o4 w4 o2 w2
      refine ⟨J, o5, w5, fun w b i i1 i2 => ?_, fun w hw m n T => ?_⟩
      · rw [m5, m4]
        rcases le_or_gt i q with h' | h'
        · rcases mm w b i i1 h' with k | k
          exacts [Or.inl (Or.inl k), Or.inr k]
        · exact Or.inl (Or.inr (m3 w b i h'.le i2))
      · have a1 := cost w hw m n T
        have a2 := cost' w hw m n T
        have rq := H.rung false hq
        have a3 := fanStates_pays (s := T.R p q) (t := T.L q r) (s' := T.stuckR q) (t' := T.stuckL q) (k := n q) (x := m (!f p) (q - 1)) (y := m (!f q) q) (a := rungsRung c lo q) (b := rungsRung c w q) (hlo _ _ rq).le (hw _ _ rq).1 (fun hR => ⟨p, h, hR⟩) (fun hL => ⟨r, h', hL⟩)
          (fun hR => fanStates_right_even hpq (fun i i1 _ => by
            have := T.even (!f p, i)
            simp only [fanStatesDeg] at this
            rwa [ite_eq_right (by omega)] at this) (fun h0 => by
            have := T.even (!f p, p)
            simp only [fanStatesDeg] at this
            rwa [ite_eq_left (by omega), add_zero] at this) hR)
          (fun hL => fanStates_left_even h'.lt (fun i i1 _ => by
            have := T.even (!f q, i)
            simp only [fanStatesDeg] at this
            rwa [ite_eq_right (by omega)] at this) (fun h0 => by
            have := T.even (!f q, r)
            have h3 : m (!f q) r = 0 := by_contra fun e => h0 (T.inside.1 _ r e)
            simp only [fanStatesDeg] at this
            rwa [ite_eq_right (by have := h'.lt; omega), h3, add_zero] at this) hL) (T.cross h q0) (T.cut h h')
        have e1 : T.payR c lo w p q = fanStatesPay (T.R p q) (T.stuckL q) (n q) (m (!f p) (q - 1)) (rungsRung c w q) (rungsRung c lo q) := ite_eq_left q0
        have e2 : T.payL c lo w q r = fanStatesPay (T.L q r) (T.stuckR q) (n q) (m (!f q) q) (rungsRung c w q) (rungsRung c lo q) := ite_eq_left qp
        rw [← e1, ← e2] at a3
        have e3 : fanStatesGain K f μ σ p ≤ fanStatesGain K f μ σ q + (if f p = σ ∧ q < K ∧ (¬ T.R p q ∨ n q ≠ 0) then μ q / 100 else 0) + (if f q ≠ σ ∧ 0 < q ∧ (¬ T.L q r ∨ n q ≠ 0) then μ q / 100 else 0) := by
          have g0 : 0 ≤ μ q / 100 := div_nonneg (hμ q) (by norm_num)
          have g1 : fanStatesGain K f μ σ p = (if f (q - 1) ≠ f q ∧ f q ≠ σ then μ q / 100 else 0) + fanStatesGain K f μ σ q := by
            unfold fanStatesGain
            rw [← Finset.sum_Ico_consecutive _ (show p + 1 ≤ q by omega) hq, Finset.sum_eq_zero fun i hi => ?_, zero_add, Finset.sum_eq_sum_Ico_succ_bot q0]
            have hi := Finset.mem_Ico.1 hi
            exact ite_eq_right fun e => e.1 (by rw [h.same i (by omega) hi.2, h.same (i - 1) (by omega) (by omega)])
          rw [g1]
          by_cases k : f q ≠ σ
          · have k1 : f p = σ := by
              have := h.right q0
              rw [last] at this
              revert this k; cases f p <;> cases f q <;> cases σ <;> simp
            have k2 : (¬ T.R p q ∨ n q ≠ 0) ∨ (¬ T.L q r ∨ n q ≠ 0) := by
              by_contra k3
              push Not at k3
              exact T.cut h h' k3.1.1 k3.2.1 k3.1.2
            rw [ite_eq_left ⟨h.right q0, k⟩]
            rcases k2 with k2 | k2
            · rw [ite_eq_left (c := f p = σ ∧ _) ⟨k1, q0, k2⟩]
              split_ifs <;> linarith
            · rw [ite_eq_left (c := f q ≠ σ ∧ _) ⟨k, qp, k2⟩]
              split_ifs <;> linarith
          · rw [ite_eq_right (c := f (q - 1) ≠ f q ∧ _) fun e => k e.2]
            split_ifs <;> linarith
        have e4 := Finset.sum_Ico_consecutive (fun j => (m (!f j) j : ℝ) * rungsSide c w (!f j) j) hpq.le hq
        have e5 := Finset.sum_Ico_consecutive (fun j => rungsSide c w (f j) j) hpq.le hq
        have e6 : ∑ i ∈ Finset.Ico (p + 1) (K + 1), (n i : ℝ) * rungsRung c w i = ∑ i ∈ Finset.Ico (p + 1) q, (n i : ℝ) * rungsRung c w i + (n q * rungsRung c w q + ∑ i ∈ Finset.Ico (q + 1) (K + 1), (n i : ℝ) * rungsRung c w i) := by
          rw [← Finset.sum_Ico_consecutive _ (show p + 1 ≤ q by omega) (show q ≤ K + 1 by omega), Finset.sum_eq_sum_Ico_succ_bot (show q < K + 1 by omega)]
        have e7 := s1 fun b j => (m (!b) j : ℝ) * rungsSide c w (!b) j
        have e8 := s1 fun b j => rungsSide c w b j
        have e9 : T.pay c lo w p q + (∑ j ∈ Finset.Ico q K, (m (!f j) j : ℝ) * rungsSide c w (!f j) j + T.payL c lo w q r + ∑ i ∈ Finset.Ico (q + 1) (K + 1), (n i : ℝ) * rungsRung c w i) ≤
            ∑ j ∈ Finset.Ico p K, (m (!f j) j : ℝ) * rungsSide c w (!f j) j + T.payL c lo w p q + ∑ i ∈ Finset.Ico (p + 1) (K + 1), (n i : ℝ) * rungsRung c w i := by
          unfold FanStatesTour.pay
          rw [e6, ← e4, e7]; linarith
        have e10 := mul_le_mul_of_nonneg_left e9 (show 0 ≤ θ by linarith)
        rw [mul_add] at e10
        rw [c5, c4, ← e5, ← e8]
        linarith
    · simp only [lt_irrefl, ite_false] at w1 w2
      obtain ⟨J, o5, w5, c5, m5⟩ := fanGate_then o1 w1 o2 w2
      refine ⟨J, o5, w5, fun w b i i1 i2 => (m5 w _).2 (mm w b i i1 i2), fun w hw m n T => ?_⟩
      have a1 := cost w hw m n T
      have e3 : fanStatesGain q f μ σ p = 0 := Finset.sum_eq_zero fun i hi => by
        have hi := Finset.mem_Ico.1 hi
        exact ite_eq_right fun e => e.1 (by rw [h.same i (by omega) hi.2, h.same (i - 1) (by omega) (by omega)])
      have e1 : T.payR c lo w p q = (n q : ℝ) * rungsRung c w q := ite_eq_right (lt_irrefl _)
      have e7 := s1 fun b j => (m (!b) j : ℝ) * rungsSide c w (!b) j
      have e8 := s1 fun b j => rungsSide c w b j
      rw [ite_eq_right (c := f p = σ ∧ _) fun e => absurd e.2.1 (lt_irrefl _)] at a1
      unfold FanStatesTour.pay at a1
      rw [e1, e7, e8] at a1
      rw [c5, e3, Finset.sum_Ico_succ_top (show p + 1 ≤ q by omega)]
      rw [show ∀ x y z t : ℝ, x + y + (z + t) = x + y + z + t from fun _ _ _ _ => by ring]
      linarith

end Tour

/-! ## The gain and the ratio -/

section Gain

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {g e : V} {f : ℕ → Bool}

omit [DecidableEq V] in
/-- **The gain at all changes at once.**  `f` is any choice of sides that is not longer than a way that switches; `μ i` is at most the rung and the two links of the other side at each change `i`.  The two ends are joined to the node of column `0` on the side `f 0` by ways of price at most `D` together.
The gain is `1/200` of the sum of the `μ i`, up to the links on the sides `f` and to `D`. -/
theorem fanStates_gain [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hK : 0 < K) (W : FanStatesWays K c lo f)
    {μ : ℕ → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hm : ∀ i, 0 < i → i < K → f (i - 1) ≠ f i → μ i ≤ rungsRung c lo i ∧ μ i ≤ rungsSide c lo (!f i) i ∧ μ i ≤ rungsSide c lo (!f (i - 1)) (i - 1))
    {l₁ l₂ : List V} (k1 : LooksWay G B g (c (f 0) 0) l₁) (k2 : LooksWay G B (c (f 0) 0) e l₂) {D : ℝ} (hD : walkWeight lo l₁ + walkWeight lo l₂ ≤ D) :
    ∃ J, ModesOnline J ∧ (∀ w, ModesTour G B g e (J w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z →
      walkWeight w (J w) + (∑ i ∈ Finset.Ico 1 K, if f (i - 1) ≠ f i then μ i else 0) / 200 ≤ θ * walkWeight w Z + 10 * ∑ j ∈ Finset.range K, rungsSide c lo (f j) j + 6 * D := by
  classical
  obtain ⟨σ, hσ⟩ : ∃ σ, (∑ i ∈ Finset.Ico 1 K, if f (i - 1) ≠ f i then μ i else 0) / 200 ≤ fanStatesGain K f μ σ 0 := by
    have : fanStatesGain K f μ false 0 + fanStatesGain K f μ true 0 = (∑ i ∈ Finset.Ico 1 K, if f (i - 1) ≠ f i then μ i else 0) / 100 := by
      unfold fanStatesGain
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : f (i - 1) ≠ f i
      · cases h' : f i <;> rw [h'] at h <;> simp [h]
      · simp [h]
    by_contra hn
    push Not at hn
    have a1 := hn false
    have a2 := hn true
    linarith
  obtain ⟨q, hq⟩ := fanStates_next (f := f) hK fun h => absurd h (lt_irrefl _)
  obtain ⟨J, o1, w1, m1, cost⟩ := fanStates_runs H h1 h2 hlo W σ hμ hm K 0 q (by omega) hq
  simp only [lt_irrefl, ite_false] at w1
  obtain ⟨J₁, o2, w2, c2, m2⟩ := fanGate_then (modes_online_const l₁) (fun _ => k1) o1 w1
  obtain ⟨J₂, o3, w3, c3, m3⟩ := fanGate_then o2 w2 (modes_online_const l₂) fun _ => k2
  refine ⟨J₂, o3, fun w => (w3 w).tour fun v hv => ?_, fun w hw Z hZ => ?_⟩
  · obtain ⟨b, i, hi, rfl⟩ := (H.mem v).1 hv
    exact (m3 w _).2 (Or.inl ((m2 w _).2 (Or.inr (m1 w b i (Nat.zero_le _) hi))))
  · have r1 := fanHubs_reverse k1
    have r2 := fanHubs_reverse k2
    have r3 := (looks_way hZ).glue r2
    have r4 := r1.glue r3
    obtain ⟨m, n, T, hT⟩ := fanStates_tour H f (r4.tour fun v hv => (looks_glue_mem r1.last r3.head v).2 (Or.inr ((looks_glue_mem hZ.last r2.head v).2 (Or.inl ((hZ.mem v).2 hv)))))
    have a1 := cost w hw m n T
    have a2 := hT w
    rw [looks_glue_weight w r1.last r3.head, looks_glue_weight w hZ.last r2.head, looks_reverse, looks_reverse] at a2
    have a3 : T.payL c lo w 0 q = (n 0 : ℝ) * rungsRung c w 0 := ite_eq_right (lt_irrefl _)
    rw [ite_eq_right (c := f 0 ≠ σ ∧ _) fun h => absurd h.2.1 (lt_irrefl _), add_zero, a3, ← Finset.range_eq_Ico, add_assoc (∑ j ∈ Finset.range K, _),
      show (n 0 : ℝ) * rungsRung c w 0 + ∑ i ∈ Finset.Ico (0 + 1) (K + 1), (n i : ℝ) * rungsRung c w i = ∑ i ∈ Finset.range (K + 1), (n i : ℝ) * rungsRung c w i by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < K + 1 by omega)]] at a1
    have pos : ∀ b, ∀ j < K, 0 ≤ rungsSide c w b j := fun b j hj => (hlo _ _ (H.side b hj)).le.trans (hw _ _ (H.side b hj)).1
    have a4 : ∑ j ∈ Finset.range K, (m (!f j) j : ℝ) * rungsSide c w (!f j) j ≤ ∑ j ∈ Finset.range K, ((m false j : ℝ) * rungsSide c w false j + (m true j : ℝ) * rungsSide c w true j) := Finset.sum_le_sum fun j hj => by
      have b1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (m false j)) (pos false j (Finset.mem_range.1 hj))
      have b2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (m true j)) (pos true j (Finset.mem_range.1 hj))
      cases f j
      · rw [Bool.not_false]; linarith
      · rw [Bool.not_true]; linarith
    unfold fanStatesCost at a2
    have a5 : ∑ j ∈ Finset.range K, rungsSide c w (f j) j ≤ 2 * ∑ j ∈ Finset.range K, rungsSide c lo (f j) j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => ((hw _ _ (H.side (f j) (Finset.mem_range.1 hj))).2).trans (mul_le_mul_of_nonneg_right h2 (hlo _ _ (H.side (f j) (Finset.mem_range.1 hj))).le)
    have b1 := walkWeight_le_mul (c := 2) (fun x y h => ((hw x y h).2).trans (mul_le_mul_of_nonneg_right h2 (hlo x y h).le)) l₁ k1.chain
    have b2 := walkWeight_le_mul (c := 2) (fun x y h => ((hw x y h).2).trans (mul_le_mul_of_nonneg_right h2 (hlo x y h).le)) l₂ k2.chain
    have wp : ∀ x y, BranchLink G B x y → 0 < w s(x, y) := fun x y h => (hlo x y h).trans_le (hw x y h).1
    have b3 := fanLadders_nonneg wp k1.chain
    have b4 := fanLadders_nonneg wp k2.chain
    have b5 := mul_le_mul_of_nonneg_left (show ∑ j ∈ Finset.range K, (m (!f j) j : ℝ) * rungsSide c w (!f j) j + ∑ i ∈ Finset.range (K + 1), (n i : ℝ) * rungsRung c w i ≤ walkWeight w l₁ + (walkWeight w Z + walkWeight w l₂) by linarith) (show 0 ≤ θ by linarith)
    have b6 := mul_le_mul_of_nonneg_right h2 (add_nonneg b3 b4)
    rw [c3, c2]
    linarith

omit [DecidableEq V] in
/-- **Long links next to each change**: at each change the rung is at most the link of the long side before it and the one behind it.  Then no way that switches is shorter than the rung of a change that it avoids. -/
theorem fanStates_ways (H : RungsLadder G B K c) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hx : ∀ i, 0 < i → i < K → f (i - 1) ≠ f i → rungsRung c lo i ≤ rungsSide c lo (!f i) i ∧ rungsRung c lo i ≤ rungsSide c lo (!f (i - 1)) (i - 1)) :
    FanStatesWays K c lo f := by
  have side : ∀ b, ∀ j < K, 0 ≤ rungsSide c lo b j := fun b j hj => (hlo _ _ (H.side b hj)).le
  have rung : ∀ j ≤ K, 0 ≤ rungsRung c lo j := fun j hj => (hlo _ _ (H.rung false hj)).le
  have one : ∀ {p q i k j}, FanStatesRun K f p q → k ≤ q → j ∈ Finset.Ico i k → rungsSide c lo (!f p) j ≤ ∑ j ∈ Finset.Ico i k, rungsSide c lo (!f p) j := fun h hk hj =>
    Finset.single_le_sum (f := fun j => rungsSide c lo (!f _) j) (fun j hj => side _ j (by have := h.le; have := Finset.mem_Ico.1 hj; omega)) hj
  have left : ∀ {p q}, FanStatesRun K f p q → 0 < p → rungsRung c lo p ≤ rungsSide c lo (!f p) p := fun h p0 => (hx _ p0 (h.lt.trans_le h.le) (h.left p0)).1
  have right : ∀ {p q}, FanStatesRun K f p q → q < K → rungsRung c lo q ≤ rungsSide c lo (!f p) (q - 1) := fun {p q} h q0 => by
    have hpq := h.lt
    have := (hx q (by omega) q0 (h.right q0)).2
    rwa [h.same (q - 1) (by omega) (by omega)] at this
  refine ⟨fun p q h p0 i i1 i2 _ => ?_, fun p q h q0 i i1 i2 _ => ?_, fun p q h p0 q0 => ?_⟩
  · have hq := h.le
    linarith [left h p0, one h i2 (Finset.mem_Ico.2 ⟨le_rfl, i1⟩), rung i (by omega)]
  · have hq := h.le
    linarith [right h q0, one h le_rfl (Finset.mem_Ico.2 ⟨show i ≤ q - 1 by omega, by omega⟩), rung i (by omega)]
  · have hpq := h.lt
    exact ⟨(left h p0).trans (one h le_rfl (Finset.mem_Ico.2 ⟨le_rfl, hpq⟩)), (right h q0).trans (one h le_rfl (Finset.mem_Ico.2 ⟨by omega, by omega⟩))⟩

/-- **An absolute part of the rungs at the changes**, for any number of changes: `f` names a side with the shorter link in each gap, the links of the other side next to each change are at least as long as the rung there, and both ends lie on the side `f 0` before the first change.  The gain is `S / 10¹⁸⁰`. -/
theorem fanStates_gain_long [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hs : ∀ j < K, rungsSide c lo (f j) j ≤ rungsSide c lo (!f j) j)
    (hx : ∀ i, 0 < i → i < K → f (i - 1) ≠ f i → rungsRung c lo i ≤ rungsSide c lo (!f i) i ∧ rungsRung c lo i ≤ rungsSide c lo (!f (i - 1)) (i - 1))
    {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K) (h0 : ∀ j, j < i ∨ j < k → f j = f 0) :
    ∃ J, ModesOnline J ∧ (∀ w, ModesTour G B (c (f 0) i) (c (f 0) k) (J w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c (f 0) i) (c (f 0) k) Z →
      walkWeight w (J w) + fanHubsRungs c lo K f / 10 ^ 180 ≤ θ * walkWeight w Z := by
  obtain ⟨W₀, w1, w2, w3⟩ := fanSides_gain H h1 h2 hlo (H.node (f 0) hi) (H.node (f 0) hk)
  have side : ∀ b, ∀ j < K, 0 ≤ rungsSide c lo b j := fun b j hj => (hlo _ _ (H.side b hj)).le
  have hM : ∑ j ∈ Finset.range K, rungsSide c lo (f j) j = ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j := Finset.sum_congr rfl fun j hj => by
    have := hs j (Finset.mem_range.1 hj)
    revert this
    cases f j
    · exact fun this => (min_eq_left this).symm
    · exact fun this => (min_eq_right this).symm
  rw [← hM] at w3
  set M := ∑ j ∈ Finset.range K, rungsSide c lo (f j) j with hMd
  have M0 : 0 ≤ M := Finset.sum_nonneg fun j hj => side _ j (Finset.mem_range.1 hj)
  by_cases hc : M ≤ fanHubsRungs c lo K f / 10 ^ 4 ∧ 0 < K
  · obtain ⟨hc, hK⟩ := hc
    have leg : ∀ i ≤ K, (∀ j < i, f j = f 0) → ∃ l, LooksWay G B (c (f 0) 0) (c (f 0) i) l ∧ LooksWay G B (c (f 0) i) (c (f 0) 0) l.reverse ∧ walkWeight lo l ≤ M := fun i hi h => by
      obtain ⟨l, l1, l2, l3, -⟩ := fanLadders_leg H (f 0) (Nat.zero_le i) hi
      refine ⟨l, l1, l2, ?_⟩
      rw [l3, Finset.sum_congr rfl fun j hj => by rw [← h j (Finset.mem_Ico.1 hj).2], hMd, ← Finset.range_eq_Ico]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi) fun j hj _ => side _ j (Finset.mem_range.1 hj)
    obtain ⟨l₁, -, a1, a2⟩ := leg i hi fun j hj => h0 j (Or.inl hj)
    obtain ⟨l₂, b1, -, b2⟩ := leg k hk fun j hj => h0 j (Or.inr hj)
    obtain ⟨J, j1, j2, j3⟩ := fanStates_gain H h1 h2 hlo hK (fanStates_ways H hlo hx) (μ := fun i => if 0 < i ∧ i < K then rungsRung c lo i else 0)
      (fun i => by split_ifs with h; exacts [(hlo _ _ (H.rung false h.2.le)).le, le_rfl]) (fun i i1 i2 i3 => by rw [ite_eq_left ⟨i1, i2⟩]; exact ⟨le_rfl, hx i i1 i2 i3⟩) a1 b1 (D := 2 * M) (by rw [looks_reverse]; linarith)
    refine ⟨J, j1, j2, fun w hw Z hZ => ?_⟩
    have a3 := j3 w hw Z hZ
    have a4 : ∑ i ∈ Finset.Ico 1 K, (if f (i - 1) ≠ f i then (if 0 < i ∧ i < K then rungsRung c lo i else 0) else 0) = fanHubsRungs c lo K f := by
      unfold fanHubsRungs
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.1 hj
      rw [ite_eq_left (c := 0 < 1 + j ∧ _) ⟨by omega, by omega⟩, Nat.add_sub_cancel_left, Nat.add_comm 1 j]
    rw [a4] at a3
    have S0 : 0 ≤ fanHubsRungs c lo K f := by
      have := M0.trans hc
      rwa [le_div_iff₀ (by positivity), zero_mul] at this
    have a5 : fanHubsRungs c lo K f / 10 ^ 180 ≤ fanHubsRungs c lo K f / 400 := div_le_div_of_nonneg_left S0 (by norm_num) (by norm_num)
    norm_num at hc
    linarith
  · refine ⟨W₀, w1, w2, fun w hw Z hZ => le_trans (add_le_add_right ?_ _) (w3 w hw Z hZ)⟩
    rcases Nat.eq_zero_or_pos K with hK | hK
    · have : fanHubsRungs c lo K f = 0 := by rw [hK]; rfl
      rw [this, zero_div]; positivity
    · have : fanHubsRungs c lo K f / 10 ^ 4 < M := not_le.1 fun h => hc ⟨h, hK⟩
      rw [div_lt_iff₀ (by positivity)] at this
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have a1 := mul_le_mul_of_nonneg_right this.le (show (0 : ℝ) ≤ 3 * 10 ^ 175 by positivity)
      refine a1.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by norm_num) M0

end Gain

section Ratio

variable {I : Instance} {K : ℕ}

/-- **Any number of changes, long links next to each of them, both ends before the first change**: the ratio is at most `min(ϑ, 2) - 10⁻³⁹³`.  Nothing is asked of the weight of the rungs, neither at the changes nor elsewhere. -/
theorem fanStates_ratio {c : Bool → ℕ → Fin I.known.n} (H : RungsLadder I.known.G Finset.univ K c) (f : ℕ → Bool) (hs : ∀ j < K, rungsSide c I.known.lo (f j) j ≤ rungsSide c I.known.lo (!f j) j)
    (hx : ∀ i, 0 < i → i < K → f (i - 1) ≠ f i → rungsRung c I.known.lo i ≤ rungsSide c I.known.lo (!f i) i ∧ rungsRung c I.known.lo i ≤ rungsSide c I.known.lo (!f (i - 1)) (i - 1))
    {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K) (h0 : ∀ j, j < i ∨ j < k → f j = f 0) (hg : I.known.s = c (f 0) i) (he : I.known.t = c (f 0) k)
    (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / 10 ^ 393)) I ≤ min I.known.vartheta 2 - 1 / 10 ^ 393 := by
  have hlo : ∀ a b, BranchLink I.known.G Finset.univ a b → 0 < I.known.lo s(a, b) := fun a b hab => I.known.lo_pos _ hab.1
  set θ := I.known.vartheta with hθ
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / 10 ^ 393 := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have η1 : η ≤ 1 / (10 ^ 208 * 10) := by
    rw [hη]; exact one_div_le_one_div_of_le (by positivity) (by rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  have η2 : η * (2 * 10 ^ 212) ≤ 1 / 10 ^ 180 := by
    rw [hη, one_div, inv_mul_le_iff₀ (by positivity), mul_one_div, le_div_iff₀ (by positivity), show (10 : ℝ) ^ 393 = 10 * 10 ^ 212 * 10 ^ 180 by rw [← pow_succ', ← pow_add]]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  have η3 : η < 1 := η1.trans_lt (by norm_num)
  rw [← hη]
  refine fanManyGates_rule h2 η3 ?_
  by_cases hL : ∀ Q, ModesTour I.known.G Finset.univ I.known.s I.known.t Q → 10 ^ 212 * fanHubsRungs c I.known.lo K f ≤ walkWeight I.known.lo Q
  · have hM : ∑ j ∈ Finset.range K, rungsSide c I.known.lo (f j) j = ∑ j ∈ Finset.range K, fanTwoGatesMin c I.known.lo j := Finset.sum_congr rfl fun j hj => by
      have := hs j (Finset.mem_range.1 hj)
      revert this
      cases f j
      · exact fun this => (min_eq_left this).symm
      · exact fun this => (min_eq_right this).symm
    have hF : FanHubs 10 I.known.G Finset.univ I.known.lo I.known.s I.known.t := ⟨K, c, f, H, fun Q hQ => by
      have a1 := fanLadders_nonneg hlo hQ.chain
      have a2 : 0 ≤ ∑ j ∈ Finset.range K, rungsSide c I.known.lo (f j) j := Finset.sum_nonneg fun j hj => (hlo _ _ (H.side (f j) (Finset.mem_range.1 hj))).le
      rw [← hM]; linarith, fun Q hQ => by
      rw [show (10 : ℝ) ^ 211 * 10 = 10 ^ 212 by norm_num]; exact hL Q hQ⟩
    obtain ⟨W, hW⟩ := hF.plan (by norm_num) (Finset.mem_univ _) (Finset.mem_univ _) h1 h2 hlo
    refine ⟨W, hW.online, hW.tour, fun w hw Z hZ => (hW.cost w hw Z hZ).trans (mul_le_mul_of_nonneg_right ?_ (fanLadders_nonneg (fun u v h => (hlo u v h).trans_le (hw u v h).1) hZ.chain))⟩
    exact sub_le_sub_left η1 θ
  · push Not at hL
    obtain ⟨Q, hQ, hL⟩ := hL
    obtain ⟨W, w1, w2, w3⟩ := fanStates_gain_long H h1 h2 hlo hs hx hi hk h0
    rw [← hg, ← he] at w2 w3
    refine ⟨W, w1, w2, fun w hw Z hZ => ?_⟩
    obtain ⟨P, hP, hmin⟩ := chords_shortest ⟨Z, hZ⟩ fun a b h => (hlo a b h).trans_le (hw a b h).1
    have a1 := w3 w hw P hP
    have a2 := hmin Q hQ
    have a3 := walkWeight_le_mul (fun a b h => (hw a b h).2) Q hQ.chain
    have a0 := fanLadders_nonneg hlo hQ.chain
    have a4 := mul_le_mul_of_nonneg_right h2 a0
    have a5 := mul_le_mul_of_nonneg_left (hmin Z hZ) (show 0 ≤ θ - η by linarith)
    set S := fanHubsRungs c I.known.lo K f with hS
    have S0 : 0 ≤ S := by
      by_contra h
      have := mul_neg_of_pos_of_neg (show (0 : ℝ) < 10 ^ 212 by positivity) (not_le.1 h)
      linarith
    have b1 : walkWeight w P ≤ 2 * 10 ^ 212 * S := by linarith
    have b2 := mul_le_mul_of_nonneg_left b1 η0.le
    have b3 := mul_le_mul_of_nonneg_right η2 S0
    have b4 : 1 / 10 ^ 180 * S = S / 10 ^ 180 := by ring
    rw [b4] at b3
    linarith

/-- **The instances**: `n` gaps; **any** choice `f j` of the short side in each gap, so any number of changes; any short links `ε j > 0`, any long links `l j ≥ ε j`, any rungs `r > 0`, also heavy ones at every change, as long as each rung at a change is at most the long links next to it;
any two different nodes on the side `f 0` up to the first change for `s` and `t`. -/
theorem fanStates_example {n : ℕ} (f : ℕ → Bool) {r ε l : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hε : ∀ j, 0 < ε j) (hl : ∀ j, ε j ≤ l j) (hx : ∀ i, 0 < i → i < n → f (i - 1) ≠ f i → r i ≤ l i ∧ r i ≤ l (i - 1))
    {θ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) (hne : i ≠ k) (h0 : ∀ j, j < i ∨ j < k → f j = f 0) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo (f j) j = ε j) ∧ (∀ j < n, rungsSide c I.lo (!f j) j = l j) ∧ I.s = c (f 0) i ∧ I.t = c (f 0) k ∧
      ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 10 ^ 393)) J ≤ min θ 2 - 1 / 10 ^ 393 := by
  have l0 : ∀ j, 0 < l j := fun j => (hε j).trans_le (hl j)
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanHubs_instance (n := n) (r := r) (α := fun j => if f j then l j else ε j) (β := fun j => if f j then ε j else l j) hr (fun j => by split_ifs; exacts [l0 j, hε j])
    (fun j => by split_ifs; exacts [hε j, l0 j]) (by linarith : 1 ≤ θ) (a := f 0) (b := f 0) hi hk fun h => hne (congrArg Prod.snd h)
  have f1 : ∀ j < n, rungsSide c I.lo (f j) j = ε j := fun j hj => by
    have a1 := e2 j hj
    have a2 := e3 j hj
    cases h : f j <;> simp only [h] at a1 a2 <;> simpa using ‹_›
  have f2 : ∀ j < n, rungsSide c I.lo (!f j) j = l j := fun j hj => by
    have a1 := e2 j hj
    have a2 := e3 j hj
    cases h : f j <;> simp only [h] at a1 a2 <;> simpa using ‹_›
  refine ⟨I, c, H, hv, e1, f1, f2, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have := fanStates_ratio (I := ⟨_, w, h'⟩) H f (fun j hj => by
    change rungsSide c I'.lo (f j) j ≤ rungsSide c I'.lo (!f j) j
    rw [f1 j hj, f2 j hj]; exact hl j) (fun j j1 j2 j3 => by
    change rungsRung c I'.lo j ≤ rungsSide c I'.lo (!f j) j ∧ rungsRung c I'.lo j ≤ rungsSide c I'.lo (!f (j - 1)) (j - 1)
    rw [e1 j j2.le, f2 j j2, f2 (j - 1) (by omega)]; exact hx j j1 j2 j3) hi hk h0 g1 g2 (h1.trans hv.ge) (hv.le.trans h2)
  rwa [hv] at this

end Ratio

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanStates
