module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesPortPlans

@[expose] public section

/-!
# Online exploration, variant `estimates`: a ratio below `2` at `ϑ = 2` on rows of any length with full cuts, at any growth of the weights and any depth

Hub task #7582 (continues #7581, `EstimatesPortPlans`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem
is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  What is shown is that more families of graphs cannot prove it at `ϑ = 2`.

## Results

A cut is *full* if all four links between its two pairs of ports are there.  `N` cuts have lower ends `≥ o` and upper ends `≤ t ≤ 201/100 o`; the inner cuts are full, have three links or are pairs, in any order.

1. **There and back** (`fullCuts_circle`): a round trip through the row costs `o/20` less for **each** full cut than twice the least links and `t - o` for each cut, whatever its neighbours are.
2. **Few full cuts** (`fullCuts_long`): if at most one cut in `400` is full, the way through still gains `19/1000 o` per cut (up to `6/25 o` once) against the bound for tours, as in `EstimatesPortPlans.port_long`.
3. **Any depth** (`FullCutsNest`, `fullCuts_nested`): `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on rows of such rows, mixed with the nested rows of `EstimatesPortPlans`, as long as the numbers fulfil the conditions in `FullCutsNest`.
4. **Levels, without a condition on the growth** (`fullCuts_levels`): rows of `m` boxes at every level, `m ≥ 1` any number, weights that grow by any factor `≥ 9/5`, inner cuts full, three links or pairs in any order, each link with its own lower end in
   `[o n, (1 + 10^-10) o n]`.  `fullCuts_critical` shows that every pattern of cuts occurs at the critical growth `o n = m ^ (n + 1)`.
5. **No family of these instances, or of those of `EstimatesPortPlans` and `EstimatesThreeRow`, proves row E2 at `ϑ = 2`** (`fullCuts_no_family`).

**The constant is tiny**, and so is the band `1 + 10^-10` for the lower ends in one row; `EstimatesPortPlans` has `2 - 1/10000` and the band `1001/1000` without full cuts.  Neither is optimised.

**Not reached**: rows of different lengths or cuts of different weights in one level (the conditions of `FullCutsNest` must be checked by hand there); one-sided cuts.

## Why it works

*There and back.*  The robot leaves the first part and comes back to it.  Let `x`, `y` be the costs of the way home from the two ports of a part.  `EstimatesThreeRow` bounds their mean; here `fullCutsMean x y = (x + y)/2 - |x - y|/10` takes its place.
At a cut with three links or two nothing is lost by this (`fullCuts_rich`, `fullCuts_poor`), and a full cut gains `o/20` (`fullCuts_all`): with four links the robot can choose the port at which it arrives, and the port that is left over is still linked to both ports.

*The way through.*  For the way through, one link of every inner full cut is left out (`fullCutsThin`), and `PortRow.through` of `EstimatesPortPlans` applies to the smaller graph.  The offline walk may use the links left out, which is worth at most `2 o` in each such cut
(`fullCuts_thin_route`); with few full cuts the gain pays for this.

*Levels.*  A row at the critical growth either has few full cuts, and gains on the way through, or has many, and then its round trips are cheaper by a fixed share.  `fullCuts_levels_good` carries this from level to level, with three kinds of numbers: `FullCutsStrong`
(walks gain much), `FullCutsWeak` (little, and closed tours have a gap or round trips are cheap) and `FullCutsCritical` (almost none, but closed tours cost the offline walk more).  All boxes of a level are of one kind.  A level after a critical one is weak, since one of the
two gains is there.

## Program, not a Lean proof

`ω = 1`, a round trip costs `1` more than a walk, links in a grid of `[1, 2]`.  Closing the set of value vectors under all kinds of cuts: with full cuts only, the way through gains nothing per cut, and there and back at least `3/8`, also when closed tours have no gap
offline.  With the potential above (slope `1/10`), the least gain per cut on the grids tried is `0` for cuts with three links or two and at least `0.066` for full ones; `1/20` is used.

## Status

| source | Lean | status |
|---|---|---|
| (none) one cut, there and back | `fullCuts_all`, `fullCuts_rich`, `fullCuts_poor` | PROVED (hypotheses: `0 < o`, `2 o ≤ t ≤ 201/100 o` (`fullCuts_poor` without the lower bound), the weights of the links in `[o, t]`, that the direct move is too dear, and `hy`: `y ≥ 9/5 o`, or `y` at least the first link's weight, or `y` at least the second link's lower end) |
| (none) one cut there and back in a row whose ends need not be single nodes | `fullCuts_core_all`, `fullCuts_core_some`, `fullCuts_core_walk_le` | PROVED (hypotheses: `ThreeRowCore` with one weight `o`, `t ≤ 201/100 o`; the first two: the next part, and the cut is full, or `ThreeOpen` without bonus; the third, the bound for tours: `κ i ≥ 0` for `i ≤ N`, `GrowthOk`) |
| (none) the bound for tours is not far above the least links | `fullCuts_walk_le` | PROVED (hypotheses: `ThreeRowRun` with one weight `o`, `t ≤ 201/100 o`, `κ i ≥ 0` for `i ≤ N`, `GrowthOk`) |
| (none) a row of boxes is a row of parts | `fullCuts_box_row` | PROVED (hypotheses: every box has numbers satisfying `Inv` and is `FullCutsGood` with the same `H`, `0 < o`, `H ≤ o`, the glue weights in `[1, fullCutsBand]`, `ThreePattern`, `9/5 o ≤ H'`) |
| (none) the rule from a plan | `fullCutsRule_of_plan` | PROVED (no hypothesis but the instance `I`) |
| (none) a good box is an instance, `ϑ = 2` | `FullCutsGood.known` | PROVED (hypotheses: `FullCutsGood`, some interval is `[ℓ, 2 ℓ]`) |
| (none) item (1): a gain of `o/20` for each full cut there and back, any length | `fullCuts_turn`, `fullCuts_circle` | PROVED (hypotheses: `ThreeRowRun`, that is plans for the parts and the cuts as above, and `t ≤ 201/100 o`) |
| (none) leaving out one link of a full cut costs the offline walk at most `2 o` | `fullCuts_thin_route`, `fullCuts_arrive_le`, `fullCuts_back_le` | PROVED (hypotheses: `MissFrame`, weights in the intervals, `κ` between `0` and the bound in each statement; for the last two `PortRow` on the smaller graph) |
| (none) a row with the least-link bound is a part again | `fullCuts_light` | PROVED (hypotheses: `ThreeLayout`, the parts are `FullCutsPart`, `t ≤ 201/100 o`, `κ ≥ -d` for all parts, and the bounds on the new numbers `g'`, `L'`, `κ'`) |
| (none) a long row with few full cuts is a part again | `fullCuts_long` | PROVED (hypotheses: `ThreeLayout`, the parts are `FullCutsPart`, `t ≤ 201/100 o`, inner parts have two ports, `L + g ≤ 23/20 o` and `κ ≥ 3/10 o` for the inner parts, `κ ≥ 0` at both ends, bonus sum `≤ N/8000`, and the bounds on `g'`, `L'`, `κ'`) |
| (none) both halves for nested rows; ratio at most `2 - 1/(1.5 · 10^11)` | `FullCutsNest.part`, `FullCutsChain.plan`, `fullCuts_nested` | PROVED (hypothesis: `FullCutsNest`, or an instance that is `FullCutsNested`) |
| (none) the numbers from level to level | `fullCuts_strong_step`, `fullCuts_weak_step`, `fullCuts_critical_few`, `fullCuts_critical_many`, `fullCuts_levels_good` | PROVED (hypotheses: `0 < o`, `252 o ≤ P`, and `0 < o'` except in the first; for the levels `m ≥ 251`, `o 0 ≥ 9/5` and `o (n + 1) ≥ 9/5 o n`) |
| (none) full, three-link and two-link cuts in any order, any length, any depth, one row length `m` | `fullCuts_levels` | PROVED (hypotheses: `m ≥ 1`, `o 0 ≥ 9/5`, `o (n + 1) ≥ 9/5 o n`, `FullCutsLevels`) |
| (none) every pattern of cuts, at the critical growth, at every depth | `fullCuts_critical` | PROVED (hypotheses: `m ≥ 2`, `ThreePattern m k`) |
| (none) no family of these instances proves row E2 at `ϑ = 2` | `fullCuts_no_family` | PROVED (no hypothesis but the lower bound itself) |
| (none) levels with rows of different lengths | none | NOT STATED |
| (none) one-sided cuts | none | NOT STATED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesFullCuts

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

/-! ## There and back, against the least links -/

section Pair

/-- **What the ways home from the two ports of a part count**: their mean, less a tenth of their difference. -/
noncomputable def fullCutsMean (x y : ℝ) : ℝ := min (3 / 5 * x + 2 / 5 * y) (2 / 5 * x + 3 / 5 * y)

theorem fullCuts_mean_le (x y : ℝ) : fullCutsMean x y ≤ 3 / 5 * x + 2 / 5 * y ∧ fullCutsMean x y ≤ 2 / 5 * x + 3 / 5 * y := ⟨min_le_left _ _, min_le_right _ _⟩

theorem fullCuts_mean_eq (x y : ℝ) : (fullCutsMean x y = 3 / 5 * x + 2 / 5 * y ∧ x ≤ y) ∨ fullCutsMean x y = 2 / 5 * x + 3 / 5 * y ∧ y ≤ x := by
  unfold fullCutsMean
  rcases le_total x y with h | h
  · exact Or.inl ⟨min_eq_left (by linarith), h⟩
  · exact Or.inr ⟨min_eq_right (by linarith), h⟩

theorem fullCuts_mean_comm (x y : ℝ) : fullCutsMean x y = fullCutsMean y x := by
  unfold fullCutsMean; rw [min_comm]; congr 1 <;> ring

theorem fullCuts_mean_home (x y : ℝ) : min x y ≤ fullCutsMean x y := by
  have a := min_le_left x y
  have b := min_le_right x y
  exact le_min (by linarith) (by linarith)

/-- What a cut with all links gains there and back, as a share of its lower end. -/
noncomputable def fullCutsBonus : MissKind → ℝ
  | .full => 1 / 20
  | _ => 0

theorem fullCuts_bonus_nonneg (k : MissKind) : 0 ≤ fullCutsBonus k := by cases k <;> norm_num [fullCutsBonus]
theorem fullCuts_bonus_rev (k : MissKind) : fullCutsBonus k.rev = fullCutsBonus k := by cases k <;> rfl

/-- A cut with all links, after a walk through the part before it: `1/20 o` less than `t - o` is lost. -/
theorem fullCuts_all {o t A B c c' n n' z z' y : ℝ} (h0 : 0 < o) (t1 : t ≤ 201 / 100 * o) (hc : fullCutsMean A B + 2 * o + (t - o) - o / 20 < c + fullCutsMean (c + B) (min (c' + B) (t + A))) (c0 : o ≤ c) (t0 : 2 * o ≤ t)
    (cc : c ≤ c') (c1 : c' ≤ t) (e : (n = c ∧ n' = c') ∨ (n = c' ∧ n' = c)) (z0 : o ≤ z) (zz : z ≤ z') (z1 : z' ≤ t) (hy : 9 / 5 * o ≤ y ∨ c ≤ y ∨ z ≤ y) :
    z + fullCutsMean (min (n + A) (z + B)) (min (n' + A) (z' + B)) ≤ fullCutsMean A B + 2 * y + (t - o) - o / 20 := by
  obtain ⟨a1, a2⟩ := fullCuts_mean_le (c + B) (min (c' + B) (t + A))
  obtain ⟨b1, b2⟩ := fullCuts_mean_le (min (n + A) (z + B)) (min (n' + A) (z' + B))
  have m1 := min_le_left (c' + B) (t + A)
  have m2 := min_le_right (c' + B) (t + A)
  have m3 := min_le_left (n + A) (z + B)
  have m4 := min_le_right (n + A) (z + B)
  have m5 := min_le_left (n' + A) (z' + B)
  have m6 := min_le_right (n' + A) (z' + B)
  rcases fullCuts_mean_eq A B with ⟨q, hAB⟩ | ⟨q, hAB⟩ <;> rw [q] at hc ⊢ <;> rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy with hy | hy | hy <;> linarith

/-- A port with two links, after a walk through its part. -/
theorem fullCuts_rich {o t A B c c' n n' z y : ℝ} (h0 : 0 < o) (t1 : t ≤ 201 / 100 * o) (hc : fullCutsMean A B + 2 * o + (t - o) < c + fullCutsMean (c + B) (c' + B)) (c0 : o ≤ c) (t0 : 2 * o ≤ t)
    (cc : c ≤ c') (c1 : c' ≤ t) (e : (n = c ∧ n' = c') ∨ (n = c' ∧ n' = c)) (z0 : o ≤ z) (z1 : z ≤ t) (hy : 9 / 5 * o ≤ y ∨ c ≤ y ∨ z ≤ y) :
    z + fullCutsMean (min (n + A) (z + B)) (n' + A) ≤ fullCutsMean A B + 2 * y + (t - o) := by
  obtain ⟨a1, a2⟩ := fullCuts_mean_le (c + B) (c' + B)
  obtain ⟨b1, b2⟩ := fullCuts_mean_le (min (n + A) (z + B)) (n' + A)
  have m3 := min_le_left (n + A) (z + B)
  have m4 := min_le_right (n + A) (z + B)
  rcases fullCuts_mean_eq A B with ⟨q, hAB⟩ | ⟨q, hAB⟩ <;> rw [q] at hc ⊢ <;> rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy with hy | hy | hy <;> linarith

/-- A port with one link, after a walk through its part. -/
theorem fullCuts_poor {o t A B n z z' y : ℝ} (h0 : 0 < o) (t1 : t ≤ 201 / 100 * o) (hc : fullCutsMean A B + 2 * o + (t - o) < n + fullCutsMean (n + B) (t + A))
    (n1 : n ≤ t) (z0 : o ≤ z) (z1 : z ≤ z') (z2 : z' ≤ t) (hy : 9 / 5 * o ≤ y ∨ n ≤ y ∨ z ≤ y) :
    z + fullCutsMean (n + A) (z' + B) ≤ fullCutsMean A B + 2 * y + (t - o) := by
  obtain ⟨a1, a2⟩ := fullCuts_mean_le (n + B) (t + A)
  obtain ⟨b1, b2⟩ := fullCuts_mean_le (n + A) (z' + B)
  rcases fullCuts_mean_eq A B with ⟨q, hAB⟩ | ⟨q, hAB⟩ <;> rw [q] at hc ⊢ <;> rcases hy with hy | hy | hy <;> linarith

end Pair

section Turn

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ}
  {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {o t : ℝ} {k : ℕ → MissKind} {H : ℝ} {i : ℕ} {a a' b b' c e : V} {w : Sym2 V → ℝ}
  {Kn : (Sym2 V → ℝ) → Prop} {U : Finset V} {C T : (Sym2 V → ℝ) → ℝ}

/-- **Ways home from both ports**, as `MissPast`, but counted by `fullCutsMean`. -/
def FullCutsPast (G : SimpleGraph V) (B : Finset V) (Kn : (Sym2 V → ℝ) → Prop) (a a' e : V) (U : Finset V) (T : (Sym2 V → ℝ) → ℝ) (EA EB : ℝ) : Prop :=
  ∃ Q : (Sym2 V → ℝ) → ℝ, GrowthPlan G B Kn a e U (fun w => EA + Q w) ∧ GrowthPlan G B Kn a' e U (fun w => EB + Q w) ∧ ∀ w, Kn w → Q w + fullCutsMean EA EB ≤ T w

theorem FullCutsPast.home {EA EB : ℝ} (P : FullCutsPast G B Kn a a e U T EA EB) : GrowthPlan G B Kn a e U T := by
  obtain ⟨Q, p1, p2, h⟩ := P
  have m := fullCuts_mean_home EA EB
  rcases min_choice EA EB with h1 | h1 <;> rw [h1] at m
  · exact p1.mono (fun _ h => h) subset_rfl fun w hw => by linarith [h w hw]
  · exact p2.mono (fun _ h => h) subset_rfl fun w hw => by linarith [h w hw]

/-- What the parts and cuts from part `i` on cost at most there and back, against the least links. -/
noncomputable def fullCutsRest (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (A g : ℕ → ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (o t : ℝ) (k : ℕ → MissKind) (H : ℝ) (i : ℕ) (w : Sym2 V → ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico i N, (2 * Z j w - A j / 5000 - g j + 2 * missCut G p q H (fun _ => o) j w + (t - o) - fullCutsBonus (k j) * o) + (2 * Z N w - A N / 5000 - g N)

theorem fullCuts_rest_succ (hN : i < N) : fullCutsRest G N p q A g Z o t k H i w =
    (2 * Z i w - A i / 5000 - g i + 2 * missCut G p q H (fun _ => o) i w + (t - o) - fullCutsBonus (k i) * o) + fullCutsRest G N p q A g Z o t k H (i + 1) w := by
  unfold fullCutsRest; rw [Finset.sum_eq_sum_Ico_succ_bot hN]; ring

variable [DecidableEq V]

/-- On from part `i` and back to `e`, when there are ways home from both ports. -/
def FullCutsTwo (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (A g : ℕ → ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (o t : ℝ) (k : ℕ → MissKind) (H : ℝ) (e : V) (i : ℕ) : Prop :=
  ∀ a a', GrowthPair p q i a a' → ∀ Kn : (Sym2 V → ℝ) → Prop, (∀ w, Kn w → GrowthOk G B lo hi w) → ∀ (U : Finset V) (T : (Sym2 V → ℝ) → ℝ) (EA EB : ℝ), FullCutsPast G B Kn a a' e U T EA EB →
    GrowthPlan G B Kn a e (U ∪ (Finset.Icc i N).biUnion S) fun w => T w + fullCutsRest G N p q A g Z o t k H i w

section Core

variable (R : ThreeRowCore G B lo hi N S p q A L g Z (fun _ => o) (fun _ => t) k H)

include R

/-- **A cut with all links, there and back**: at most `t - o - o/20` is lost, whatever its neighbours are. -/
theorem fullCuts_core_all (up : t ≤ 201 / 100 * o) (hN : i < N) (hk : k i = .full) (F : FullCutsTwo G B lo hi N S p q A g Z o t k H e (i + 1)) : FullCutsTwo G B lo hi N S p q A g Z o t k H e i := by
  intro a a' h Kn hK U T EA EB P
  obtain ⟨Q, p1, p2, hQ⟩ := P
  have o0 : 0 < o := R.pos i hN
  have t0 : 2 * o ≤ t := (R.up i hN).1
  have full := R.cut i hN
  rw [hk] at full
  have adj : ∀ {x y}, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y := fun hx hy => full _ _ hx hy
  have lim : ∀ {w x y}, Kn w → (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → o ≤ w s(x, y) ∧ w s(x, y) ≤ t := fun hw hx hy => R.lim hN (hK _ hw) hx hy (adj hx hy)
  have low : ∀ {w}, Kn w → o ≤ missCut G p q H (fun _ => o) i w := fun {w} hw =>
    (miss_spec (ω := fun _ => o) (R.pos i hN) (R.cap i hN) (fun hx hy hxy => (R.lim hN (hK w hw) hx hy hxy).1) h (b := p (i + 1)) (b' := q (i + 1)) (Or.inl ⟨rfl, rfl⟩)).1
  have bon : fullCutsBonus (k i) = 1 / 20 := by rw [hk]; rfl
  refine growth_look (R.mem i hN.le a h.left) fun ν => ?_
  obtain ⟨c, c', hc, hcc⟩ := growth_pick p q (i + 1) a ν
  by_cases hl : ν s(a, c) + fullCutsMean (ν s(a, c) + EB) (min (ν s(a, c') + EB) (t + EA)) ≤ fullCutsMean EA EB + 2 * o + (t - o) - o / 20
  · refine growth_cross (R.link hN h.left hc.left (adj h.left hc.left)) fun ν₂ => ?_
    refine (F c c' hc _ (fun w hw => hK w hw.1.1) (U ∪ S i) (fun w => Q w + (2 * Z i w - A i / 5000 - g i) + fullCutsMean (ν s(a, c) + EB) (min (ν s(a, c') + EB) (t + EA))) (ν s(a, c) + EB) (min (ν s(a, c') + EB) (t + EA))
      ⟨fun w => Q w + (2 * Z i w - A i / 5000 - g i), ?_, miss_better ?_ ?_, fun _ _ => le_rfl⟩).mono (fun _ h => h) (miss_cover hN S U) fun w hw => ?_
    · refine (R.via hN h hc.left (adj h.left hc.left) (fun w hw => hK w hw.1.1) (p2.mono (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.1.2 _ (Sym2.mem_mk_left a c)]; linarith
    · refine (R.via hN h hc.right (adj h.left hc.right) (fun w hw => hK w hw.1.1) (p2.mono (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.1.2 _ (Sym2.mem_mk_left a c')]; linarith
    · refine (R.via hN (miss_swap h) hc.right (adj h.right hc.right) (fun w hw => hK w hw.1.1) (p1.mono (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      linarith [(lim hw.1.1 h.right hc.right).2]
    · obtain ⟨⟨hw, hν⟩, -⟩ := hw
      rw [fullCuts_rest_succ hN, hν _ (Sym2.mem_mk_left a c), bon]
      linarith [hQ w hw, low hw]
  have hl := not_le.1 hl
  refine ((R.walk hN h).mono (fun w hw => hK w hw.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := U ∪ (Finset.Icc (i + 1) N).biUnion S) (fun ν₁ => ?_) (miss_cover' hN S U)
  obtain ⟨x, x', hx, hxx⟩ := growth_pick p q (i + 1) a' ν₁
  refine growth_cross (R.link hN h.right hx.left (adj h.right hx.left)) fun ν₂ => ?_
  have hm : ∀ w, (((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, a' ∈ e → w e = ν₁ e) ∧ ∀ e, x ∈ e → w e = ν₂ e) → Kn w := fun w hw => hw.1.1.1
  have home : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → GrowthPlan G B (fun w => ((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, a' ∈ e → w e = ν₁ e) ∧ ∀ e, x ∈ e → w e = ν₂ e) y e U fun w => min (ν s(a, y) + EA) (ν₁ s(a', y) + EB) + Q w := fun y hy => by
    refine miss_better ?_ ?_
    · refine (R.cross hN h.left hy (adj h.left hy) (p1.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.1.1.2 _ (Sym2.mem_mk_left a y)]; linarith
    · refine (R.cross hN h.right hy (adj h.right hy) (p2.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.1.2 _ (Sym2.mem_mk_left a' y)]; linarith
  refine (F x x' hx _ (fun w hw => hK w (hm w hw)) U (fun w => Q w + fullCutsMean (min (ν s(a, x) + EA) (ν₁ s(a', x) + EB)) (min (ν s(a, x') + EA) (ν₁ s(a', x') + EB))) _ _
    ⟨Q, home x hx.left, home x' hx.right, fun _ _ => le_rfl⟩).mono (fun _ h => h) subset_rfl fun w hw => ?_
  obtain ⟨⟨⟨hw, hν⟩, hν₁⟩, -⟩ := hw
  have ho := hK w hw
  rw [fullCuts_rest_succ hN, bon]
  rw [← hν _ (Sym2.mem_mk_left a c), ← hν _ (Sym2.mem_mk_left a c')] at hl hcc
  rw [← hν₁ _ (Sym2.mem_mk_left a' x), ← hν₁ _ (Sym2.mem_mk_left a' x')] at hxx
  rw [← hν _ (Sym2.mem_mk_left a x), ← hν _ (Sym2.mem_mk_left a x'), ← hν₁ _ (Sym2.mem_mk_left a' x), ← hν₁ _ (Sym2.mem_mk_left a' x')]
  have all : ∀ {y}, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj a y → w s(a, c) ≤ w s(a, y) := fun hy _ => by
    rcases miss_port hc hy with rfl | rfl
    exacts [le_rfl, hcc]
  obtain ⟨-, hy⟩ := R.least hN ho h hx (all hx.left) (all hx.right) fun _ => hxx
  have e : (w s(a, x) = w s(a, c) ∧ w s(a, x') = w s(a, c')) ∨ (w s(a, x) = w s(a, c') ∧ w s(a, x') = w s(a, c)) := by
    rcases miss_pair_eq hx hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]
  have := fullCuts_all o0 up hl (lim hw h.left hc.left).1 t0 hcc (lim hw h.left hc.right).2 e (lim hw h.right hx.left).1 hxx (lim hw h.right hx.right).2 hy
  linarith [hQ w hw]

/-- **Any other cut, there and back**: at most `t - o` is lost. -/
theorem fullCuts_core_some (up : t ≤ 201 / 100 * o) (hN : i < N) (hk₀ : ThreeOpen (k i)) (hk : fullCutsBonus (k i) = 0) (F : FullCutsTwo G B lo hi N S p q A g Z o t k H e (i + 1)) : FullCutsTwo G B lo hi N S p q A g Z o t k H e i := by
  intro a a' h Kn hK U T EA EB P
  obtain ⟨Q, p1, p2, hQ⟩ := P
  have o0 : 0 < o := R.pos i hN
  have t0 : 2 * o ≤ t := (R.up i hN).1
  have low : ∀ {w}, Kn w → o ≤ missCut G p q H (fun _ => o) i w := fun {w} hw =>
    (miss_spec (ω := fun _ => o) (R.pos i hN) (R.cap i hN) (fun hx hy hxy => (R.lim hN (hK w hw) hx hy hxy).1) h (b := p (i + 1)) (b' := q (i + 1)) (Or.inl ⟨rfl, rfl⟩)).1
  refine growth_look (R.mem i hN.le a h.left) fun ν => ?_
  rcases R.ends hk₀ hN h with ⟨b₀, b₀', hb₀, l1, l2, l3⟩ | ⟨b, b', hb, l1, l2, l3⟩
  · -- the port of entry has two links
    have adj : ∀ {y}, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj a y := fun hy => by
      rcases miss_port hb₀ hy with rfl | rfl <;> assumption
    obtain ⟨c, c', hc, hcc⟩ := growth_pick p q (i + 1) a ν
    by_cases hl : ν s(a, c) + fullCutsMean (ν s(a, c) + EB) (ν s(a, c') + EB) ≤ fullCutsMean EA EB + 2 * o + (t - o)
    · refine growth_cross (R.link hN h.left hc.left (adj hc.left)) fun ν₂ => ?_
      refine (F c c' hc _ (fun w hw => hK w hw.1.1) (U ∪ S i) (fun w => Q w + (2 * Z i w - A i / 5000 - g i) + fullCutsMean (ν s(a, c) + EB) (ν s(a, c') + EB)) (ν s(a, c) + EB) (ν s(a, c') + EB)
        ⟨fun w => Q w + (2 * Z i w - A i / 5000 - g i), ?_, ?_, fun _ _ => le_rfl⟩).mono (fun _ h => h) (miss_cover hN S U) fun w hw => ?_
      · refine (R.via hN h hc.left (adj hc.left) (fun w hw => hK w hw.1.1) (p2.mono (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
        rw [hw.1.2 _ (Sym2.mem_mk_left a c)]; linarith
      · refine (R.via hN h hc.right (adj hc.right) (fun w hw => hK w hw.1.1) (p2.mono (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
        rw [hw.1.2 _ (Sym2.mem_mk_left a c')]; linarith
      · obtain ⟨⟨hw, hν⟩, -⟩ := hw
        rw [fullCuts_rest_succ hN, hν _ (Sym2.mem_mk_left a c), hk]
        linarith [hQ w hw, low hw]
    have hl := not_le.1 hl
    refine ((R.walk hN h).mono (fun w hw => hK w hw.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := U ∪ (Finset.Icc (i + 1) N).biUnion S) (fun ν₁ => ?_) (miss_cover' hN S U)
    obtain ⟨x, x', hx, hax, hxx⟩ := MissRow.near (G := G) hb₀.left l3 ν₁
    refine growth_cross (R.link hN h.right hx.left hax) fun ν₂ => ?_
    have hm : ∀ w, (((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, a' ∈ e → w e = ν₁ e) ∧ ∀ e, x ∈ e → w e = ν₂ e) → Kn w := fun w hw => hw.1.1.1
    refine (F x x' hx _ (fun w hw => hK w (hm w hw)) U (fun w => Q w + fullCutsMean (min (ν s(a, x) + EA) (ν₁ s(a', x) + EB)) (ν s(a, x') + EA)) (min (ν s(a, x) + EA) (ν₁ s(a', x) + EB)) (ν s(a, x') + EA)
      ⟨Q, miss_better ?_ ?_, ?_, fun _ _ => le_rfl⟩).mono (fun _ h => h) subset_rfl fun w hw => ?_
    · refine (R.cross hN h.left hx.left (adj hx.left) (p1.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.1.1.2 _ (Sym2.mem_mk_left a x)]; linarith
    · refine (R.cross hN h.right hx.left hax (p2.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.1.2 _ (Sym2.mem_mk_left a' x)]; linarith
    · refine (R.cross hN h.left hx.right (adj hx.right) (p1.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.1.1.2 _ (Sym2.mem_mk_left a x')]; linarith
    · obtain ⟨⟨⟨hw, hν⟩, hν₁⟩, -⟩ := hw
      have ho := hK w hw
      rw [fullCuts_rest_succ hN, hk]
      rw [← hν _ (Sym2.mem_mk_left a c), ← hν _ (Sym2.mem_mk_left a c')] at hl hcc
      rw [← hν₁ _ (Sym2.mem_mk_left a' x), ← hν₁ _ (Sym2.mem_mk_left a' x')] at hxx
      rw [← hν _ (Sym2.mem_mk_left a x), ← hν _ (Sym2.mem_mk_left a x'), ← hν₁ _ (Sym2.mem_mk_left a' x)]
      have all : ∀ {y}, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj a y → w s(a, c) ≤ w s(a, y) := fun hy _ => by
        rcases miss_port hc hy with rfl | rfl
        exacts [le_rfl, hcc]
      obtain ⟨-, hy⟩ := R.least hN ho h hx (all hx.left) (all hx.right) hxx
      have e : (w s(a, x) = w s(a, c) ∧ w s(a, x') = w s(a, c')) ∨ (w s(a, x) = w s(a, c') ∧ w s(a, x') = w s(a, c)) := by
        rcases miss_pair_eq hx hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]
      have z := R.lim hN ho h.right hx.left hax
      have := fullCuts_rich o0 up hl (R.lim hN ho h.left hc.left (adj hc.left)).1 t0 hcc (R.lim hN ho h.left hc.right (adj hc.right)).2 e z.1 z.2 hy
      linarith [hQ w hw]
  · -- the port of entry has one link
    by_cases hl : ν s(a, b) + fullCutsMean (ν s(a, b) + EB) (t + EA) ≤ fullCutsMean EA EB + 2 * o + (t - o)
    · refine growth_cross (R.link hN h.left hb.left l1) fun ν₂ => ?_
      refine (F b b' hb _ (fun w hw => hK w hw.1.1) (U ∪ S i) (fun w => Q w + (2 * Z i w - A i / 5000 - g i) + fullCutsMean (ν s(a, b) + EB) (t + EA)) (ν s(a, b) + EB) (t + EA)
        ⟨fun w => Q w + (2 * Z i w - A i / 5000 - g i), ?_, ?_, fun _ _ => le_rfl⟩).mono (fun _ h => h) (miss_cover hN S U) fun w hw => ?_
      · refine (R.via hN h hb.left l1 (fun w hw => hK w hw.1.1) (p2.mono (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
        rw [hw.1.2 _ (Sym2.mem_mk_left a b)]; linarith
      · refine (R.via hN (miss_swap h) hb.right l2 (fun w hw => hK w hw.1.1) (p1.mono (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
        linarith [(R.lim hN (hK w hw.1.1) h.right hb.right l2).2]
      · obtain ⟨⟨hw, hν⟩, -⟩ := hw
        rw [fullCuts_rest_succ hN, hν _ (Sym2.mem_mk_left a b), hk]
        linarith [hQ w hw, low hw]
    have hl := not_le.1 hl
    refine ((R.walk hN h).mono (fun w hw => hK w hw.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := U ∪ (Finset.Icc (i + 1) N).biUnion S) (fun ν₁ => ?_) (miss_cover' hN S U)
    obtain ⟨x, x', hx, hax, hxx⟩ := MissRow.near (G := G) hb.right l2 ν₁
    refine growth_cross (R.link hN h.right hx.left hax) fun ν₂ => ?_
    have hm : ∀ w, (((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, a' ∈ e → w e = ν₁ e) ∧ ∀ e, x ∈ e → w e = ν₂ e) → Kn w := fun w hw => hw.1.1.1
    have q1 : GrowthPlan G B (fun w => ((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, a' ∈ e → w e = ν₁ e) ∧ ∀ e, x ∈ e → w e = ν₂ e) b e U fun w => (ν s(a, b) + EA) + Q w := by
      refine (R.cross hN h.left hb.left l1 (p1.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.1.1.2 _ (Sym2.mem_mk_left a b)]; linarith
    have q2 : GrowthPlan G B (fun w => ((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, a' ∈ e → w e = ν₁ e) ∧ ∀ e, x ∈ e → w e = ν₂ e) b' e U fun w => (ν₁ s(a', b') + EB) + Q w := by
      refine (R.cross hN h.right hb.right l2 (p2.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.1.2 _ (Sym2.mem_mk_left a' b')]; linarith
    have go : GrowthPlan G B (fun w => ((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, a' ∈ e → w e = ν₁ e) ∧ ∀ e, x ∈ e → w e = ν₂ e) x e (U ∪ (Finset.Icc (i + 1) N).biUnion S)
        fun w => (Q w + fullCutsMean (ν s(a, b) + EA) (ν₁ s(a', b') + EB)) + fullCutsRest G N p q A g Z o t k H (i + 1) w := by
      rcases miss_pair_eq hx hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact F _ _ hx _ (fun w hw => hK w (hm w hw)) U _ _ _ ⟨Q, q1, q2, fun _ _ => le_rfl⟩
      · exact F _ _ hx _ (fun w hw => hK w (hm w hw)) U _ _ _ ⟨Q, q2, q1, fun _ _ => by rw [fullCuts_mean_comm]⟩
    refine go.mono (fun _ h => h) subset_rfl fun w hw => ?_
    obtain ⟨⟨⟨hw, hν⟩, hν₁⟩, -⟩ := hw
    have ho := hK w hw
    rw [fullCuts_rest_succ hN, hk]
    rw [← hν _ (Sym2.mem_mk_left a b)] at hl ⊢
    rw [← hν₁ _ (Sym2.mem_mk_left a' x), ← hν₁ _ (Sym2.mem_mk_left a' x')] at hxx
    rw [← hν₁ _ (Sym2.mem_mk_left a' b')]
    have one : ∀ {y}, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj a y → w s(a, b) ≤ w s(a, y) := fun hy hh => by
      rcases miss_port hb hy with rfl | rfl
      exacts [le_rfl, absurd hh l3]
    obtain ⟨-, hy⟩ := R.least hN ho h hx (one hx.left) (one hx.right) hxx
    have z1 : w s(a', x) ≤ w s(a', b') := by
      rcases miss_port hx hb.right with rfl | rfl
      exacts [le_rfl, hxx l2]
    have := fullCuts_poor o0 up hl (R.lim hN ho h.left hb.left l1).2 (R.lim hN ho h.right hx.left hax).1 z1 (R.lim hN ho h.right hb.right l2).2 hy
    linarith [hQ w hw]

end Core

variable (R : ThreeRowRun G B lo hi N S p q A L g Z (fun _ => o) (fun _ => t) k H)

include R

/-- **A cut with all links, there and back**: at most `t - o - o/20` is lost, whatever its neighbours are. -/
theorem fullCuts_two_all (up : t ≤ 201 / 100 * o) (hN : i < N) (hk : k i = .full) (F : FullCutsTwo G B lo hi N S p q A g Z o t k H e (i + 1)) : FullCutsTwo G B lo hi N S p q A g Z o t k H e i :=
  fullCuts_core_all R.core up hN hk F

/-- **Any other cut, there and back**: at most `t - o` is lost. -/
theorem fullCuts_two_some (up : t ≤ 201 / 100 * o) (hN : i < N) (hk : fullCutsBonus (k i) = 0) (F : FullCutsTwo G B lo hi N S p q A g Z o t k H e (i + 1)) : FullCutsTwo G B lo hi N S p q A g Z o t k H e i :=
  fullCuts_core_some R.core up hN (R.kind i hN) hk F

/-- **There and back.** -/
theorem fullCuts_turn (up : t ≤ 201 / 100 * o) (e : V) : ∀ d i, i + d = N → FullCutsTwo G B lo hi N S p q A g Z o t k H e i
  | 0, i, hd => by
    obtain rfl : i = N := by omega
    intro a a' h Kn hK U T EA EB P
    obtain ⟨rfl, rfl⟩ := R.pair_last h
    refine (R.enter le_rfl h hK P.home).mono (fun _ h => h) (by simp) fun w _ => ?_
    simp only [fullCutsRest, Finset.Ico_self, Finset.sum_empty]; linarith
  | d + 1, i, hd => by
    have F := fullCuts_turn up e d (i + 1) (by omega)
    by_cases hk : k i = .full
    · exact fullCuts_two_all R up (by omega) hk F
    · refine fullCuts_two_some R up (by omega) ?_ F
      cases h : k i <;> first | rfl | exact absurd h hk

/-- **A round trip through a row, against the least links**: it costs `t - o` more for each cut, and `1/20 o` less for each cut with all links. -/
theorem fullCuts_circle (up : t ≤ 201 / 100 * o) : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S)
    fun w => 2 * missLow G N p q H (fun _ => o) Z w - (∑ j ∈ Finset.range (N + 1), A j) / 5000 + (N * (t - o) - (∑ j ∈ Finset.range N, fullCutsBonus (k j)) * o) := by
  have st : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) ∅ fun _ => 0 := growth_stay (R.mem (Nat.zero_le _) (Or.inl rfl)) (by simp) fun _ _ => le_rfl
  refine ((fullCuts_turn R up (p 0) N 0 (by omega)) (p 0) (p 0) (Or.inl ⟨rfl, R.first⟩) _ (fun w hw => hw) ∅ (fun _ => 0) 0 0
    ⟨fun _ => 0, by simpa using st, by simpa using st, fun _ _ => by simp [fullCutsMean]⟩).mono (fun _ h => h) (by rw [Finset.empty_union]; exact (growth_nodes_Icc N S).le) fun w _ => ?_
  have g0 : 0 ≤ ∑ j ∈ Finset.range (N + 1), g j := Finset.sum_nonneg fun j hj => R.gain_nonneg (by have := Finset.mem_range.1 hj; omega)
  rw [Finset.sum_range_succ] at g0
  simp only [fullCutsRest, missLow, ← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith

end Turn

/-! ## Few cuts with all links: leave out one link of each -/

section Thin

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ}
  {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g κ : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {o t : ℝ} {k : ℕ → MissKind} {H : ℕ → ℝ} {H' : ℝ} {i : ℕ} {w : Sym2 V → ℝ} {x y : V}

/-- The links that are left out: one in each inner cut with all links. -/
def FullCutsDrop (N : ℕ) (q : ℕ → V) (k : ℕ → MissKind) (e : Sym2 V) : Prop := ∃ i, 0 < i ∧ i + 1 < N ∧ k i = .full ∧ e = s(q i, q (i + 1))

/-- The graph without these links. -/
def fullCutsThin (G : SimpleGraph V) (N : ℕ) (q : ℕ → V) (k : ℕ → MissKind) : SimpleGraph V := G.deleteEdges {e | FullCutsDrop N q k e}

theorem fullCuts_thin_adj : (fullCutsThin G N q k).Adj x y ↔ G.Adj x y ∧ ¬ FullCutsDrop N q k s(x, y) := SimpleGraph.deleteEdges_adj

/-- The kinds of its cuts. -/
def fullCutsKind (N : ℕ) (k : ℕ → MissKind) (i : ℕ) : MissKind := match k i with
  | .full => if 0 < i ∧ i + 1 < N then .three else .full
  | x => x

theorem fullCuts_kind_full (h : k i = .full) (h' : 0 < i ∧ i + 1 < N) : fullCutsKind N k i = .three := by
  unfold fullCutsKind; rw [h]; exact ite_eq_left h'

theorem fullCuts_kind_same (h : ¬ (0 < i ∧ i + 1 < N ∧ k i = .full)) : fullCutsKind N k i = k i := by
  unfold fullCutsKind
  cases hk : k i <;> simp only
  exact ite_eq_right fun c => h ⟨c.1, c.2, hk⟩

/-- A plan stays a plan if all links that may be used are still there. -/
theorem fullCuts_plan_sub {G' : SimpleGraph V} {B' : Finset V} {Kn Kn' : (Sym2 V → ℝ) → Prop} {a b : V} {U : Finset V} {C : (Sym2 V → ℝ) → ℝ} (h : GrowthPlan G B Kn a b U C) (hG : ∀ x y, BranchLink G B x y → BranchLink G' B' x y) (hB : B ⊆ B')
    (hK : ∀ w, Kn' w → Kn w) : GrowthPlan G' B' Kn' a b U C := by
  obtain ⟨W, h1, h2⟩ := h
  exact ⟨W, h1, fun w => ⟨⟨(h2 w).1.head, (h2 w).1.last, (h2 w).1.chain.imp hG, fun v hv => hB ((h2 w).1.sub v hv)⟩, (h2 w).2.1, fun hw => (h2 w).2.2 (hK w hw)⟩⟩

theorem fullCuts_ok_sub {G' : SimpleGraph V} {B' : Finset V} (hG : ∀ x y, BranchLink G B x y → BranchLink G' B' x y) (h : GrowthOk G' B' lo hi w) : GrowthOk G B lo hi w := fun a b hab => h a b (hG a b hab)

section Frame

variable (F : MissFrame G lo N S p q H (fun _ => o) k H') (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i)

include F

theorem fullCuts_part {i j : ℕ} (hi' : i ≤ N) (hj : j ≤ N) (h : x ∈ S i) (h' : x ∈ S j) : i = j := by
  by_contra c
  exact Finset.disjoint_left.1 (F.apart i hi' j hj c) h h'

include hm

omit F in
theorem fullCuts_port_mem (hi' : i ≤ N) (h : x = p i ∨ x = q i) : x ∈ S i := by
  rcases h with rfl | rfl
  exacts [(hm i hi').1, (hm i hi').2]

theorem fullCuts_drop_inside (hi' : i ≤ N) (hx : x ∈ S i) (hy : y ∈ S i) : ¬ FullCutsDrop N q k s(x, y) := by
  rintro ⟨j, -, h2, -, e⟩
  rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := fullCuts_part F hi' (by omega) hx (hm j (by omega)).2
    have := fullCuts_part F hi' (by omega) hy (hm (j + 1) (by omega)).2
    omega
  · have := fullCuts_part F hi' (by omega) hy (hm j (by omega)).2
    have := fullCuts_part F hi' (by omega) hx (hm (j + 1) (by omega)).2
    omega

theorem fullCuts_drop_cut (hN : i < N) (hx : x = p i ∨ x = q i) (hy : y = p (i + 1) ∨ y = q (i + 1)) (h : FullCutsDrop N q k s(x, y)) : 0 < i ∧ i + 1 < N ∧ k i = .full ∧ x = q i ∧ y = q (i + 1) := by
  obtain ⟨j, h1, h2, h3, e⟩ := h
  have mx := fullCuts_port_mem hm hN.le hx
  have my := fullCuts_port_mem hm hN hy
  rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain rfl := fullCuts_part F hN.le (by omega) mx (hm j (by omega)).2
    exact ⟨h1, h2, h3, rfl, rfl⟩
  · have := fullCuts_part F hN (by omega) my (hm j (by omega)).2
    have := fullCuts_part F hN.le (by omega) mx (hm (j + 1) (by omega)).2
    omega

/-- **The cuts of the thinner graph**: every inner cut with all links now has three, all others are as before. -/
theorem fullCuts_thin_cut (hd : ∀ i, 0 < i → i < N → p i ≠ q i) (hN : i < N) : MissCut (fullCutsThin G N q k) p q i (fullCutsKind N k i) := by
  have c := F.cut i hN
  by_cases h : 0 < i ∧ i + 1 < N ∧ k i = .full
  · obtain ⟨h1, h2, h3⟩ := h
    rw [fullCuts_kind_full h3 ⟨h1, h2⟩]
    rw [h3] at c
    refine ⟨p i, q i, p (i + 1), q (i + 1), Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, fullCuts_thin_adj.2 ⟨c _ _ (Or.inl rfl) (Or.inl rfl), fun d => ?_⟩, fullCuts_thin_adj.2 ⟨c _ _ (Or.inl rfl) (Or.inr rfl), fun d => ?_⟩,
      fullCuts_thin_adj.2 ⟨c _ _ (Or.inr rfl) (Or.inl rfl), fun d => ?_⟩, fun d => (fullCuts_thin_adj.1 d).2 ⟨i, h1, h2, h3, rfl⟩⟩
    · exact hd i h1 hN (fullCuts_drop_cut F hm hN (Or.inl rfl) (Or.inl rfl) d).2.2.2.1
    · exact hd i h1 hN (fullCuts_drop_cut F hm hN (Or.inl rfl) (Or.inr rfl) d).2.2.2.1
    · exact hd (i + 1) (by omega) h2 (fullCuts_drop_cut F hm hN (Or.inr rfl) (Or.inl rfl) d).2.2.2.2
  · rw [fullCuts_kind_same h]
    exact miss_cut_copy (Function.Embedding.refl V) c fun {x y} hx hy => ⟨fun a => (fullCuts_thin_adj.1 a).1, fun a => fullCuts_thin_adj.2 ⟨a, fun d => h (by
      have := fullCuts_drop_cut F hm hN hx hy d
      exact ⟨this.1, this.2.1, this.2.2.1⟩)⟩⟩

theorem fullCuts_weight_ge [DecidableEq V] (hw : GrowthOk G (growthNodes N S) lo hi w) (hN : i < N) (x y : Bool) : o ≤ portWeight G p q o w i x y := by
  have o0 : 0 < o := F.pos i hN
  by_cases h : PortLink G p q i x y
  · rw [port_weight_link h]
    have hx := (port_pair p q i x).left
    have hy := (port_pair p q (i + 1) y).left
    exact (F.low i hN _ _ hx hy h).trans (hw _ _ ⟨h, growth_sub hN.le S (fullCuts_port_mem hm hN.le hx), growth_sub hN S (fullCuts_port_mem hm hN hy)⟩).1
  · rw [port_weight_not h]; linarith

/-- The links that are left cost what they cost; a link is missing only in a cut that had all links. -/
theorem fullCuts_thin_weight (hN : i < N) (hk : k i ≠ .full) (x y : Bool) : portWeight (fullCutsThin G N q k) p q o w i x y = portWeight G p q o w i x y := by
  by_cases h : PortLink G p q i x y
  · have h' : PortLink (fullCutsThin G N q k) p q i x y := fullCuts_thin_adj.2 ⟨h, fun d => hk (fullCuts_drop_cut F hm hN (port_pair p q i x).left (port_pair p q (i + 1) y).left d).2.2.1⟩
    rw [port_weight_link h, port_weight_link h']
  · have h' : ¬ PortLink (fullCutsThin G N q k) p q i x y := fun a => h (fullCuts_thin_adj.1 a).1
    rw [port_weight_not h, port_weight_not h']

end Frame

variable [DecidableEq V]

/-- **The cheapest route of the tours of `G`, read in the thinner graph**: a cut that had all links counts at most `2 o` more. -/
theorem fullCuts_thin_route (F : MissFrame G lo N S p q H (fun _ => o) k H') (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i) (hw : GrowthOk G (growthNodes N S) lo hi w) (hκ : ∀ i ≤ N, 0 ≤ κ i) :
    ∃ (e : ℕ → Option (Bool × Bool)) (c K : ℕ → ℝ), (∀ i ≤ N, Z i w ≤ c i) ∧
      (∀ i, i + 1 < N → ∀ x y x' y', e i = some (x, y) → e (i + 1) = some (x', y') → y = x' → Z (i + 1) w + κ (i + 1) ≤ c (i + 1)) ∧
      (∀ i < N, ∀ x y, e i = some (x, y) → portWeight (fullCutsThin G N q k) p q o w i x y ≤ K i) ∧ (∀ i < N, e i = none → 3 * o ≤ K i) ∧
      portTour G N p q H' o Z κ w + 40 * o * ∑ i ∈ Finset.range N, fullCutsBonus (k i) = ∑ i ∈ Finset.range N, (c i + K i) + c N := by
  classical
  obtain ⟨e, c, K, h1, h2, h4, h5, h6⟩ := port_walk_route (Z := Z) F hm hw hκ
  have sub : ∀ {i a}, (if k i = .full then none else e i) = some a → k i ≠ .full ∧ e i = some a := fun {i a} h => by
    by_cases c : k i = .full
    · rw [ite_eq_left c] at h; cases h
    · rw [ite_eq_right c] at h; exact ⟨c, h⟩
  refine ⟨fun i => if k i = .full then none else e i, c, fun i => K i + 40 * o * fullCutsBonus (k i), h1, fun i hi' x y x' y' a b => h2 i hi' x y x' y' (sub a).2 (sub b).2, fun i hi' x y a => ?_, fun i hi' a => ?_, ?_⟩
  · obtain ⟨a1, a2⟩ := sub a
    have o0 : 0 < o := F.pos i hi'
    have := fullCuts_bonus_nonneg (k i)
    rw [fullCuts_thin_weight F hm hi' a1]
    have : 0 ≤ 40 * o * fullCutsBonus (k i) := by positivity
    linarith [h4 i hi' x y a2]
  · have o0 : 0 < o := F.pos i hi'
    beta_reduce at a ⊢
    by_cases c : k i = .full
    · have K0 : o ≤ K i := by
        rcases he : e i with _ | ⟨x, y⟩
        · linarith [h5 i hi' he]
        · exact (fullCuts_weight_ge F hm hw hi' x y).trans (h4 i hi' x y he)
      rw [c, fullCutsBonus]; linarith
    · rw [ite_eq_right c] at a
      have := fullCuts_bonus_nonneg (k i)
      have : 0 ≤ 40 * o * fullCutsBonus (k i) := by positivity
      linarith [h5 i hi' a]
  · rw [h6, Finset.mul_sum]
    simp only [Finset.sum_add_distrib]; ring

/-- **The port costs of the thinner graph against the tours of `G`**, read forwards. -/
theorem fullCuts_arrive_le (R : PortRow (fullCutsThin G N q k) B lo hi N S p q A L g κ Z o t (fullCutsKind N k) H') (F : MissFrame G lo N S p q H (fun _ => o) k H') (hw' : GrowthOk G (growthNodes N S) lo hi w)
    (hw : GrowthOk (fullCutsThin G N q k) B lo hi w) (h3 : ∀ i ≤ N, κ i ≤ 99 / 100 * o) :
    portArrive (fullCutsThin G N q k) p q κ Z o w N + Z N w ≤ portTour G N p q H' o Z κ w + 40 * o * ∑ i ∈ Finset.range N, fullCutsBonus (k i) := by
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi' => ⟨(R.row.run i hi').memp, (R.row.run i hi').memq⟩
  obtain ⟨e, c, K, h1, h2, h4, h5, h6⟩ := fullCuts_thin_route (Z := Z) F hm hw' R.kap
  have up := R.up
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := F.some; omega⟩
  have key := port_route (κ := κ) (z := fun j => Z j w) (W := portWeight (fullCutsThin G (n + 1) q k) p q o w) (o := o) (t := t) (e := e) (c := fun i => if i = n + 1 then Z i w + κ i else c i) (K := K) (N := n + 1)
    (fun i hi' => ⟨R.kap i hi', by linarith [h3 i hi']⟩) (fun i hi' => by
      split_ifs
      · linarith [R.kap i hi']
      · exact h1 i hi') (fun i hi' x y x' y' a b d => by
      split_ifs with u
      · rfl
      · exact h2 i (by omega) x y x' y' a b d) h4 h5 (fun i hi' y => R.enter hw hi' y) (n + 1) le_rfl
  have s : ∑ i ∈ Finset.range (n + 1), ((if i = n + 1 then Z i w + κ i else c i) + K i) = ∑ i ∈ Finset.range (n + 1), (c i + K i) := Finset.sum_congr rfl fun i hi' => by
    have := Finset.mem_range.1 hi'
    rw [ite_eq_right (by omega)]
  beta_reduce at key
  rw [s] at key
  rw [h6]
  have : ∃ y, ∀ i x' y', n + 1 = i + 1 → e i = some (x', y') → y = y' := by
    rcases hh : e n with _ | ⟨a, b⟩
    · exact ⟨false, fun i _ _ h h' => by obtain rfl : n = i := by omega
                                         rw [hh] at h'; cases h'⟩
    · exact ⟨b, fun i _ _ h h' => by obtain rfl : n = i := by omega
                                     rw [hh] at h'; cases h'; rfl⟩
  obtain ⟨y, hy⟩ := this
  have a1 := key y hy
  have a2 := port_min_le (κ := κ) (z := fun j => Z j w) (W := portWeight (fullCutsThin G (n + 1) q k) p q o w) (n := n + 1) y
  have a3 := h1 (n + 1) le_rfl
  unfold portArrive
  linarith

/-- **The port costs of the thinner graph against the tours of `G`**, read backwards. -/
theorem fullCuts_back_le (R : PortRow (fullCutsThin G N q k) B lo hi N S p q A L g κ Z o t (fullCutsKind N k) H') (F : MissFrame G lo N S p q H (fun _ => o) k H') (hw' : GrowthOk G (growthNodes N S) lo hi w)
    (hw : GrowthOk (fullCutsThin G N q k) B lo hi w) (h3 : ∀ i ≤ N, κ i ≤ 99 / 100 * o) :
    portArrive (fullCutsThin G N q k) (fun j => q (N - j)) (fun j => p (N - j)) (fun j => κ (N - j)) (fun j => Z (N - j)) o w N + Z 0 w ≤ portTour G N p q H' o Z κ w + 40 * o * ∑ i ∈ Finset.range N, fullCutsBonus (k i) := by
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi' => ⟨(R.row.run i hi').memp, (R.row.run i hi').memq⟩
  obtain ⟨e, c, K, h1, h2, h4, h5, h6⟩ := fullCuts_thin_route (Z := Z) F hm hw' R.kap
  have up := R.up
  have N0 := F.some
  have key := port_route (κ := fun j => κ (N - j)) (z := fun j => Z (N - j) w) (W := portWeight (fullCutsThin G N q k) (fun j => q (N - j)) (fun j => p (N - j)) o w) (o := o) (t := t)
    (e := fun i => (e (N - 1 - i)).map fun a => (!a.2, !a.1)) (c := fun i => if i = N then Z (N - i) w + κ (N - i) else c (N - i)) (K := fun i => K (N - 1 - i)) (N := N)
    (fun i hi' => ⟨R.kap _ (Nat.sub_le _ _), by linarith [h3 (N - i) (Nat.sub_le _ _)]⟩) (fun i hi' => by
      split_ifs
      · linarith [R.kap (N - i) (Nat.sub_le _ _)]
      · exact h1 _ (Nat.sub_le _ _)) (fun i hi' x y x' y' a b d => by
      split_ifs with u
      · rfl
      · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := Option.map_eq_some_iff.1 a
        obtain ⟨⟨b1, b2⟩, b3, b4⟩ := Option.map_eq_some_iff.1 b
        obtain ⟨j, rfl⟩ : ∃ j, N = j + 2 + i := ⟨N - 2 - i, by omega⟩
        rw [show j + 2 + i - 1 - i = j + 1 by omega] at a3
        rw [show j + 2 + i - 1 - (i + 1) = j by omega] at b3
        rw [show j + 2 + i - (i + 1) = j + 1 by omega]
        refine h2 j (by omega) _ _ _ _ b3 a3 ?_
        simp only [Prod.mk.injEq] at a4 b4
        have := a4.2.trans (d.trans b4.1.symm)
        simpa using this.symm) (fun i hi' x y a => by
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := Option.map_eq_some_iff.1 a
      simp only [Prod.mk.injEq] at a4
      rw [port_weight_rev hi', ← a4.1, ← a4.2, Bool.not_not, Bool.not_not]
      exact h4 _ (by omega) _ _ a3) (fun i hi' a => h5 _ (by omega) (by simpa using a)) (fun i hi' y => R.rev.enter hw hi' y) N le_rfl
  have : ∃ y, ∀ i x' y', N = i + 1 → (e (N - 1 - i)).map (fun a => (!a.2, !a.1)) = some (x', y') → y = y' := by
    rcases hh : e 0 with _ | ⟨a, b⟩
    · exact ⟨false, fun i _ _ h h' => by rw [show N - 1 - i = 0 by omega, hh] at h'; cases h'⟩
    · exact ⟨!a, fun i _ _ h h' => by rw [show N - 1 - i = 0 by omega, hh] at h'; cases h'; rfl⟩
  obtain ⟨y, hy⟩ := this
  have a1 := key y hy
  have a2 := port_min_le (κ := fun j => κ (N - j)) (z := fun j => Z (N - j) w) (W := portWeight (fullCutsThin G N q k) (fun j => q (N - j)) (fun j => p (N - j)) o w) (n := N) y
  have a3 := h1 0 (Nat.zero_le _)
  have s1 : ∑ i ∈ Finset.range N, ((if i = N then Z (N - i) w + κ (N - i) else c (N - i)) + K (N - 1 - i)) = ∑ i ∈ Finset.range N, c (N - i) + ∑ i ∈ Finset.range N, K i := by
    rw [← Finset.sum_range_reflect K N, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi' => by rw [ite_eq_right (Finset.mem_range.1 hi').ne]
  have s2 : ∑ i ∈ Finset.range N, c (N - i) + c 0 = ∑ i ∈ Finset.range N, c i + c N := by
    have := growth_sum_rev N c
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self] at this
    exact this
  beta_reduce at a1
  rw [s1] at a1
  rw [h6, Finset.sum_add_distrib]
  unfold portArrive
  linarith

/-- **The bound for tours is not far above the least links**, for cuts with four, three or two links: as `PortRow.walk_le`. -/
theorem fullCuts_core_walk_le (R : ThreeRowCore G B lo hi N S p q A L g Z (fun _ => o) (fun _ => t) k H') (up : t ≤ 201 / 100 * o) (kap : ∀ i ≤ N, 0 ≤ κ i) (hw : GrowthOk G B lo hi w) :
    portTour G N p q H' o Z κ w ≤ missLow G N p q H' (fun _ => o) Z w + ∑ i ∈ Finset.range (N + 1), κ i + 21 / 100 * (N * o) := by
  have ex : ∀ i, ∃ x y, i < N → closedLink G p q (missCut G p q H' (fun _ => o) i w) w i x y ≤ missCut G p q H' (fun _ => o) i w + 21 / 100 * o := fun i => by
    by_cases hN : i < N
    · have o0 : 0 < o := R.pos i hN
      obtain ⟨-, h⟩ := miss_spec (ω := fun _ => o) (R.pos i hN) (R.cap i hN) (fun hx hy hxy => (R.lim hN hw hx hy hxy).1) (port_pair p q i false) (port_pair p q (i + 1) false)
      have lk : ∀ x y, PortLink G p q i x y → closedLink G p q (missCut G p q H' (fun _ => o) i w) w i x y = w s(closedPort p q i x, closedPort p q (i + 1) y) := fun x y h => missWeight_adj h
      rcases h with h | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩
      · obtain ⟨b, h1, h2⟩ := R.start i hN _ (port_pair p q i false).left
        obtain ⟨y, rfl, -⟩ := closed_port h1
        have : w s(closedPort p q i false, closedPort p q (i + 1) y) ≤ t := (R.lim hN hw (port_pair p q i false).left h1 h2).2
        exact ⟨false, y, fun _ => by rw [lk _ _ h2]; linarith⟩
      all_goals exact ⟨_, _, fun _ => by rw [lk _ _ h1, h]; linarith⟩
    · exact ⟨false, false, fun h => absurd h hN⟩
  choose x y hxy using ex
  let c : ℕ → ClosedCross := fun i => match i with | 0 => .one false false | i + 1 => .one (x i) (y i)
  have hc : ∀ i ≤ N, c i ∈ closedStates true := fun i _ => closed_mem.2 (by cases i <;> rfl)
  have key := closed_least_le (P := fun i => closedPay (p i = q i) (i = 0) (Z i w) (Z i w + κ i) (Z i w + κ i)) (K := fun i => closedCut G p q true N (missCut G p q H' (fun _ => o) i w) w i) hc
  have pay : ∀ i ≤ N, ∀ σ σ', closedPay (p i = q i) (i = 0) (Z i w) (Z i w + κ i) (Z i w + κ i) σ σ' ≤ Z i w + κ i := fun i hi' σ σ' => by
    have := kap i hi'
    unfold closedPay; split_ifs <;> linarith
  have s : closedSum (fun i => closedPay (p i = q i) (i = 0) (Z i w) (Z i w + κ i) (Z i w + κ i)) (fun i => closedCut G p q true N (missCut G p q H' (fun _ => o) i w) w i) c N ≤
      ∑ i ∈ Finset.range N, ((Z i w + κ i) + (missCut G p q H' (fun _ => o) i w + 21 / 100 * o)) := Finset.sum_le_sum fun i hi' => by
    have := Finset.mem_range.1 hi'
    exact add_le_add (pay i this.le _ _) (hxy i this)
  have := pay N le_rfl (c N) .zero
  unfold portTour closedWalk closedRow missLow
  refine key.trans ((add_le_add s this).trans (le_of_eq ?_))
  simp only [Finset.sum_add_distrib, Finset.sum_range_succ, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- The same for a row between two nodes. -/
theorem fullCuts_walk_le (R : ThreeRowRun G B lo hi N S p q A L g Z (fun _ => o) (fun _ => t) k H') (up : t ≤ 201 / 100 * o) (kap : ∀ i ≤ N, 0 ≤ κ i) (hw : GrowthOk G B lo hi w) :
    portTour G N p q H' o Z κ w ≤ missLow G N p q H' (fun _ => o) Z w + ∑ i ∈ Finset.range (N + 1), κ i + 21 / 100 * (N * o) :=
  fullCuts_core_walk_le R.core up kap hw

end Thin

/-! ## Rows are parts -/

section Rows

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ}
  {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g κ H : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} {o t : ℝ} {k : ℕ → MissKind} {H' : ℝ} {w : Sym2 V → ℝ}

/-- **What a part is**: as `PortPart`, but the offline bound may be `3 · 10^7 A` instead of `2 A`.  So a cut has to pay only `10^-7` of its lower end into `A`, and a part keeps nearly all of its gain. -/
structure FullCutsPart (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) (A L g κ H : ℝ) (Y : (Sym2 V → ℝ) → ℝ) : Prop where
  run : ∀ B, S ⊆ B → MixedRun G B lo hi S p q A (threeW g) L Y
  off : ClosedPart G lo hi S p q Y (fun w => Y w + max 0 κ) (fun w => Y w + κ)
  posH : 0 ≤ H
  gap : -H ≤ κ
  two : ∀ w, GrowthOk G S lo hi w → Y w ≤ 30000000 * A

omit [DecidableEq V] in
theorem fullCuts_part_port {S : Finset V} {p q : V} {A L g κ H : ℝ} {Y : (Sym2 V → ℝ) → ℝ} (h : PortPart G lo hi S p q A L g κ H Y) : FullCutsPart G lo hi S p q A L g κ H Y :=
  ⟨h.run, h.off, h.posH, h.gap, fun w hw => by linarith [h.two w hw, (h.run S subset_rfl).posA]⟩

/-- The number `A` of a row. -/
noncomputable def fullCutsAll (N : ℕ) (A : ℕ → ℝ) (o : ℝ) : ℝ := ∑ j ∈ Finset.range (N + 1), A j + N * o / 10000000

theorem fullCuts_row_run (X : ThreeLayout G lo hi N S p q H (fun _ => o) (fun _ => t) k H') (h : ∀ i ≤ N, FullCutsPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) (H i) (Y i)) {B : Finset V} (hB : growthNodes N S ⊆ B) :
    ThreeRowRun G B lo hi N S p q A L g Y (fun _ => o) (fun _ => t) k H' :=
  ⟨fun i hi => (h i hi).run B ((growth_sub hi S).trans hB), fun _ hi => (growth_sub hi S).trans hB, X.frame.first, X.frame.last, X.frame.pos, X.up, X.frame.cut, X.kind,
    fun i hi x y hx hy h => ⟨X.frame.low i hi x y hx hy h, X.high i hi x y hx hy h⟩, X.frame.cap⟩

theorem fullCuts_low_two (h : ∀ i ≤ N, FullCutsPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) (H i) (Y i)) (hw : GrowthOk G (growthNodes N S) lo hi w) :
    missLow G N p q H' (fun _ => o) Y w ≤ 30000000 * ∑ j ∈ Finset.range (N + 1), A j + 2 * (N * o) := by
  unfold missLow
  rw [Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun j hj => ?_) ?_
  · have hj : j ≤ N := by have := Finset.mem_range.1 hj; omega
    exact (h j hj).two w (port_row_sub hj hw)
  · refine (Finset.sum_le_card_nsmul _ _ (2 * o) fun j _ => (min_le_right _ _).trans (min_le_right _ _)).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]; ring

omit [DecidableEq V] in
theorem fullCuts_bonus_sum_rev (N : ℕ) (k : ℕ → MissKind) : ∑ j ∈ Finset.range N, fullCutsBonus (k (N - 1 - j)).rev = ∑ j ∈ Finset.range N, fullCutsBonus (k j) := by
  simp only [fullCuts_bonus_rev]
  exact Finset.sum_range_reflect (fun j => fullCutsBonus (k j)) N

/-- The round trip from the other end. -/
theorem fullCuts_circle_back {B : Finset V} (F : MissFrame G lo N S p q H (fun _ => o) k H') (R : ThreeRowRun G B lo hi N S p q A L g Y (fun _ => o) (fun _ => t) k H') (up : t ≤ 201 / 100 * o) :
    GrowthPlan G B (GrowthOk G B lo hi) (p N) (p N) (growthNodes N S)
      fun w => 2 * missLow G N p q H' (fun _ => o) Y w - (∑ j ∈ Finset.range (N + 1), A j) / 5000 + (N * (t - o) - (∑ j ∈ Finset.range N, fullCutsBonus (k j)) * o) := by
  have c := fullCuts_circle (o := o) (t := t) R.rev up
  have e2 := miss_low_rev (G := G) (N := N) (p := p) (q := q) (H := H') (ω := fun _ => o) (Z := Y)
  beta_reduce at e2
  simp only [firstLinks_nodes_rev, Nat.sub_zero, ← F.last, e2, fullCuts_bonus_sum_rev, growth_sum_rev] at c
  exact c

/-- **A row of unequal parts with the least-link bound.**  As `fullCuts_light`, but the gains `g'` and the gaps `κ'` are sums over the parts, not `N` times the worst part.  The summand is written out because `rowLengthsGain` is defined in `EstimatesRowLengths`. -/
theorem fullCuts_light_aux (X : ThreeLayout G lo hi N S p q H (fun _ => o) (fun _ => t) k H') (h : ∀ i ≤ N, FullCutsPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) (H i) (Y i)) (up : t ≤ 201 / 100 * o)
    {g' κ' L' : ℝ} (h0 : 0 ≤ g') (h1 : g' ≤ ∑ j ∈ Finset.range N, (threeGain o t (L j) (g j) + (1 / 5000 - 1 / 50000000000) * o)) (h1' : g' ≤ ∑ j ∈ Finset.range N, (threeGain o t (L (j + 1)) (g (j + 1)) + (1 / 5000 - 1 / 50000000000) * o))
    (L0 : 0 ≤ L') (h2 : N * (t - o) + N * o / 50000000000 - (∑ j ∈ Finset.range N, fullCutsBonus (k j)) * o ≤ L')
    (k1 : -H' ≤ κ') (k2 : κ' = -H' ∨ κ' ≤ N * o - ∑ j ∈ Finset.range (N + 1), max 0 (-κ j) - 4 * o) :
    FullCutsPart G lo hi (growthNodes N S) (p 0) (p N) (fullCutsAll N A o) L' g' κ' H' (missLow G N p q H' (fun _ => o) Y) := by
  have F := X.frame
  have o0 : 0 < o := F.pos 0 F.some
  have No : 0 ≤ N * o := by positivity
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(h i hi).off.memp, (h i hi).off.memq⟩
  have H0 : 0 ≤ H' := by have := F.cap 0 F.some; beta_reduce at this; linarith
  have mem : ∀ i ≤ N, p i ∈ growthNodes N S := fun i hi => growth_sub hi S (hm i hi).1
  have R := fun B (hB : growthNodes N S ⊆ B) => fullCuts_row_run X h hB
  have sum0 : 0 ≤ ∑ j ∈ Finset.range (N + 1), A j := Finset.sum_nonneg fun j hj => ((R _ subset_rfl).run j (by have := Finset.mem_range.1 hj; omega)).posA
  have all : growthAll N A (fun _ => o) = ∑ j ∈ Finset.range (N + 1), A j + N * o := by unfold growthAll; simp
  have g0 : ∀ i ≤ N, 0 ≤ g i := fun i hi => (R _ subset_rfl).gain_nonneg hi
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1 h1'
  refine ⟨fun B hB => ⟨mem 0 (Nat.zero_le _), mem N le_rfl, by unfold fullCutsAll; linarith, by unfold threeW; linarith, L0, ?_, ?_, ?_, ?_⟩, ?_, H0, k1, fun w hw => ?_⟩
  · refine ((R B hB).total le_rfl).mono (fun _ h => h) subset_rfl fun w _ => ?_
    have := g0 N le_rfl
    rw [threeRow_thru, threeRow_thru, all]; unfold fullCutsAll; linarith
  · have e : ∑ j ∈ Finset.range N, threeGain o t (L (N - j)) (g (N - j)) = ∑ j ∈ Finset.range N, threeGain o t (L (j + 1)) (g (j + 1)) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.1 hj
      rw [show N - (N - 1 - j) = j + 1 by omega]
    have T := (R B hB).rev.total le_rfl
    have e2 := miss_low_rev (G := G) (N := N) (p := p) (q := q) (H := H') (ω := fun _ => o) (Z := Y)
    have e3 := firstLinks_all_rev N A fun _ => o
    beta_reduce at e2 e3
    simp only [firstLinks_nodes_rev, Nat.sub_zero, Nat.sub_self, ← F.first, ← F.last, e2, e3, e] at T
    refine T.mono (fun _ h => h) subset_rfl fun w _ => ?_
    have := g0 0 (Nat.zero_le _)
    rw [threeRow_thru, threeRow_thru, all]; unfold fullCutsAll; linarith
  · exact (fullCuts_circle (R B hB) up).mono (fun _ h => h) subset_rfl fun w _ => by unfold fullCutsAll; linarith
  · exact (fullCuts_circle_back F (R B hB) up).mono (fun _ h => h) subset_rfl fun w _ => by unfold fullCutsAll; linarith
  · have C := closed_row F fun i hi => (h i hi).off
    have low : ∀ w, GrowthOk G (growthNodes N S) lo hi w → missLow G N p q H' (fun _ => o) Y w ≤ closedWalk G N p q H' (fun _ => o) Y (fun i w => Y i w + max 0 (κ i)) (fun i w => Y i w + κ i) w ∧
        missLow G N p q H' (fun _ => o) Y w + max 0 κ' ≤ closedRound G N p q H' (fun _ => o) Y (fun i w => Y i w + max 0 (κ i)) (fun i w => Y i w + κ i) w ∧
        missLow G N p q H' (fun _ => o) Y w + κ' ≤ closedSplit G N p q H' (fun _ => o) Y (fun i w => Y i w + max 0 (κ i)) (fun i w => Y i w + κ i) w := fun w hw => by
      obtain ⟨a, b, c⟩ := closed_ge_low (Z := Y) (X := Y) (C := fun i w => Y i w + max 0 (κ i)) (D := fun i w => Y i w + κ i) F hm hw fun i hi =>
        ⟨le_rfl, le_add_of_nonneg_right (le_max_left _ _), by linarith [(h i hi).gap]⟩
      rcases k2 with e | k2
      · rw [e, max_eq_left (by linarith)]
        exact ⟨a, by linarith, by linarith⟩
      · obtain ⟨b', c'⟩ := closed_round_ge (z := fun i => Y i w - max 0 (-κ i)) (X := Y) (C := fun i w => Y i w + max 0 (κ i)) (D := fun i w => Y i w + κ i) F hm hw (fun i _ =>
          ⟨by linarith [le_max_left 0 (-κ i)], by linarith [le_max_left 0 (κ i), le_max_left 0 (-κ i)], by linarith [le_max_right 0 (-κ i)]⟩) (M := 2 * o) fun i _ => (min_le_right _ _).trans (min_le_right _ _)
        have s : N * o ≤ ∑ i ∈ Finset.range N, missCut G p q H' (fun _ => o) i w := by
          simpa using Finset.card_nsmul_le_sum (Finset.range N) (fun i => missCut G p q H' (fun _ => o) i w) o fun i hi' => closed_miss_ge F hm hw (Finset.mem_range.1 hi')
        simp only [Finset.sum_sub_distrib] at b' c'
        unfold missLow at *
        refine ⟨a, ?_, by linarith⟩
        rcases max_choice 0 κ' with e | e <;> rw [e] <;> linarith
    exact ⟨C.memp, C.memq, fun w hw μ U ho => (low w hw).1.trans (C.walk w hw μ U ho), fun w hw μ U he J => (low w hw).2.1.trans (C.round w hw μ U he J), fun w hw μ U he => (low w hw).2.2.trans (C.split w hw μ U he)⟩
  · have := fullCuts_low_two (H' := H') (o := o) h hw
    unfold fullCutsAll; linarith

/-- **A row with the least-link bound**, cuts with four, three or two links in any order: a walk keeps `r` for each cut, and a round trip costs `1/20 o` less for each cut with all links.  This is the special case of `fullCuts_light_aux` with one `r` and one `d` for all parts. -/
theorem fullCuts_light (X : ThreeLayout G lo hi N S p q H (fun _ => o) (fun _ => t) k H') (h : ∀ i ≤ N, FullCutsPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) (H i) (Y i)) (up : t ≤ 201 / 100 * o)
    {r g' κ' L' d : ℝ} (h0 : 0 ≤ g') (hr : ∀ i ≤ N, r ≤ threeGain o t (L i) (g i)) (h1 : g' ≤ N * r + (1 / 5000 - 1 / 50000000000) * (N * o))
    (L0 : 0 ≤ L') (h2 : N * (t - o) + N * o / 50000000000 - (∑ j ∈ Finset.range N, fullCutsBonus (k j)) * o ≤ L')
    (d0 : 0 ≤ d) (hd : ∀ i ≤ N, -d ≤ κ i) (k1 : -H' ≤ κ') (k2 : κ' = -H' ∨ κ' ≤ N * o - (N + 1) * d - 4 * o) :
    FullCutsPart G lo hi (growthNodes N S) (p 0) (p N) (fullCutsAll N A o) L' g' κ' H' (missLow G N p q H' (fun _ => o) Y) := by
  have F := X.frame
  have o0 : 0 < o := F.pos 0 F.some
  have sumr : ∀ f : ℕ → ℝ, (∀ j < N, r ≤ f j) → N * r ≤ ∑ j ∈ Finset.range N, f j := fun f hf => by
    simpa using Finset.card_nsmul_le_sum (Finset.range N) f r fun j hj => hf j (Finset.mem_range.1 hj)
  have A1 : g' ≤ ∑ j ∈ Finset.range N, (threeGain o t (L j) (g j) + (1 / 5000 - 1 / 50000000000) * o) := by
    have hs := sumr (fun j => threeGain o t (L j) (g j)) fun j hj => hr j hj.le
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have heq : (N : ℝ) * ((1 / 5000 - 1 / 50000000000) * o) = (1 / 5000 - 1 / 50000000000) * ((N : ℝ) * o) := by ring
    linarith
  have A2 : g' ≤ ∑ j ∈ Finset.range N, (threeGain o t (L (j + 1)) (g (j + 1)) + (1 / 5000 - 1 / 50000000000) * o) := by
    have hs := sumr (fun j => threeGain o t (L (j + 1)) (g (j + 1))) fun j hj => hr (j + 1) (Nat.succ_le_of_lt hj)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have heq : (N : ℝ) * ((1 / 5000 - 1 / 50000000000) * o) = (1 / 5000 - 1 / 50000000000) * ((N : ℝ) * o) := by ring
    linarith
  have K2 : κ' = -H' ∨ κ' ≤ N * o - ∑ j ∈ Finset.range (N + 1), max 0 (-κ j) - 4 * o := by
    rcases k2 with e | hle
    · exact Or.inl e
    · refine Or.inr ?_
      have hs : ∑ j ∈ Finset.range (N + 1), max 0 (-κ j) ≤ ((N : ℝ) + 1) * d := by
        have h1 := Finset.sum_le_card_nsmul (Finset.range (N + 1)) (fun j => max 0 (-κ j)) d fun j hj => by
          have hj' : j ≤ N := by have := Finset.mem_range.1 hj; omega
          exact max_le d0 (by linarith [hd j hj'])
        rw [Finset.card_range] at h1
        simpa [Nat.cast_add, Nat.cast_one, nsmul_eq_mul] using h1
      linarith
  exact fullCuts_light_aux X h up h0 A1 A2 L0 h2 k1 K2

/-- **A row at the critical growth with few full cuts**: at most every 400th cut has all links, the others are pairs or have three links, in any order.  The row gains `19/1000 o` for each cut (up to `6/25 o` once) on the way through. -/
theorem fullCuts_long (X : ThreeLayout G lo hi N S p q H (fun _ => o) (fun _ => t) k H') (h : ∀ i ≤ N, FullCutsPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) (H i) (Y i)) (up : t ≤ 201 / 100 * o)
    (hd : ∀ i, 0 < i → i < N → p i ≠ q i) (hs : ∑ j ∈ Finset.range N, fullCutsBonus (k j) ≤ N / 8000) (hL : ∀ i, 0 < i → i < N → L i + g i ≤ 23 / 20 * o ∧ 3 / 10 * o ≤ κ i) (h0 : 0 ≤ κ 0) (hN : 0 ≤ κ N)
    {g' κ' L' : ℝ} (g0 : 0 ≤ g') (h1 : g' ≤ (19 / 1000 * N - 6 / 25) * o) (L0 : 0 ≤ L') (h2 : N * (t - o) + N * o / 50000000000 ≤ L') (k0 : 0 ≤ κ') (k1 : κ' ≤ (49 / 100 * N - 4) * o) :
    FullCutsPart G lo hi (growthNodes N S) (p 0) (p N) (fullCutsAll N A o) L' g' κ' H' (portTour G N p q H' o Y (portKap N o)) := by
  have F := X.frame
  have o0 : 0 < o := F.pos 0 F.some
  have No : 0 ≤ N * o := by positivity
  have H0 : 0 ≤ H' := by have := F.cap 0 F.some; beta_reduce at this; linarith
  have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(h i hi).off.memp, (h i hi).off.memq⟩
  have hs' := mul_le_mul_of_nonneg_right hs o0.le
  have s0 : 0 ≤ (∑ j ∈ Finset.range N, fullCutsBonus (k j)) * o := mul_nonneg (Finset.sum_nonneg fun j _ => fullCuts_bonus_nonneg _) o0.le
  have u0 : ∀ i, 0 ≤ portKap N o i ∧ portKap N o i ≤ 3 / 10 * o := fun i => by unfold portKap; split_ifs <;> constructor <;> linarith
  have u1 : ∀ i ≤ N, portKap N o i ≤ κ i := fun i hi' => by
    unfold portKap; split_ifs with c
    · exact (hL i c.1 c.2).2
    · have : i = 0 ∨ i = N := by omega
      rcases this with rfl | rfl <;> assumption
  have R := fun B (hB : growthNodes N S ⊆ B) => fullCuts_row_run X h hB
  let T := fullCutsThin G N q k
  have back : ∀ B x y, BranchLink T B x y → BranchLink G B x y := fun B x y h => ⟨(fullCuts_thin_adj.1 h.1).1, h.2⟩
  have P : ∀ B, growthNodes N S ⊆ B → PortRow T B lo hi N S p q A L g (portKap N o) Y o t (fullCutsKind N k) H' := fun B hB => by
    refine ⟨⟨fun i hi' => ?_, (R B hB).sub, F.first, F.last, F.pos, X.up, fun i hi' => fullCuts_thin_cut F hm hd hi', fun i hi' => ?_, fun i hi' x y hx hy a => (R B hB).range i hi' x y hx hy (fullCuts_thin_adj.1 a).1, F.cap⟩,
      up, fun i _ => (u0 i).1, fun i a b => ⟨(hL i a b).1, by unfold portKap; rw [ite_eq_left ⟨a, b⟩]⟩, fun i a b => ?_⟩
    · have K := (h i hi').run (S i) subset_rfl
      have sub := (growth_sub hi' S).trans hB
      have hG : ∀ x y, BranchLink G (S i) x y → BranchLink T B x y := fun x y l => ⟨fullCuts_thin_adj.2 ⟨l.1, fullCuts_drop_inside F hm hi' l.2.1 l.2.2⟩, sub l.2.1, sub l.2.2⟩
      have ok : ∀ w, GrowthOk T B lo hi w → GrowthOk G (S i) lo hi w := fun w hw => fullCuts_ok_sub hG hw
      exact ⟨K.memp, K.memq, K.posA, K.posW, K.posL, fullCuts_plan_sub K.thru hG sub ok, fullCuts_plan_sub K.back hG sub ok, fullCuts_plan_sub K.loop hG sub ok, fullCuts_plan_sub K.pool hG sub ok⟩
    · by_cases c : 0 < i ∧ i + 1 < N ∧ k i = .full
      · rw [fullCuts_kind_full c.2.2 ⟨c.1, c.2.1⟩]; exact Or.inr (Or.inr rfl)
      · rw [fullCuts_kind_same c]; exact X.kind i hi'
    · by_cases c : k i = .full
      · exact Or.inr (fullCuts_kind_full c ⟨a, b⟩)
      · rw [fullCuts_kind_same fun d => c d.2.2]
        exact (X.kind i (by omega)).resolve_left c
  have mem : ∀ i ≤ N, p i ∈ growthNodes N S := fun i hi => growth_sub hi S (hm i hi).1
  have low : ∀ w, GrowthOk G (growthNodes N S) lo hi w → missLow G N p q H' (fun _ => o) Y w ≤ portTour G N p q H' o Y (portKap N o) w := fun w hw =>
    (closed_ge_low (Z := Y) (X := Y) (C := fun i w => Y i w + portKap N o i) (D := fun i w => Y i w + portKap N o i) F hm hw fun i hi =>
      ⟨le_rfl, le_add_of_nonneg_right (u0 i).1, by linarith [(h i hi).posH, (u0 i).1]⟩).1
  have ok : ∀ B w, growthNodes N S ⊆ B → GrowthOk G B lo hi w → GrowthOk G (growthNodes N S) lo hi w := fun B w hB hw a b h => hw a b ⟨h.1, hB h.2.1, hB h.2.2⟩
  have sum0 : 0 ≤ ∑ j ∈ Finset.range (N + 1), A j := Finset.sum_nonneg fun j hj => by
    have hj : j ≤ N := by have := Finset.mem_range.1 hj; omega
    exact ((h j hj).run _ (growth_sub hj S)).posA
  have sumg : 0 ≤ ∑ j ∈ Finset.range (N + 1), g j := Finset.sum_nonneg fun j hj => (R _ subset_rfl).gain_nonneg (by have := Finset.mem_range.1 hj; omega)
  have paid : ∀ A g : ℕ → ℝ, portPaid N A g 0 = (∑ j ∈ Finset.range (N + 1), A j) / 5000 + ∑ j ∈ Finset.range (N + 1), g j := fun A g => by
    unfold portPaid; rw [← Finset.range_eq_Ico, Finset.sum_add_distrib, Finset.sum_div]
  have sumκ : ∑ i ∈ Finset.range (N + 1), portKap N o i ≤ 3 / 10 * (N * o) := by
    rw [Finset.sum_range_succ', show portKap N o 0 = 0 by simp [portKap], add_zero]
    have := Finset.sum_le_card_nsmul (Finset.range N) (fun i => portKap N o (i + 1)) (3 / 10 * o) fun i _ => (u0 _).2
    rw [Finset.card_range, nsmul_eq_mul] at this
    linarith
  have high : ∀ w, GrowthOk G (growthNodes N S) lo hi w → portTour G N p q H' o Y (portKap N o) w ≤ missLow G N p q H' (fun _ => o) Y w + 51 / 100 * (N * o) := fun w hw => by
    linarith [fullCuts_walk_le (κ := portKap N o) (R _ subset_rfl) up (fun i _ => (u0 i).1) hw]
  have κ1 : ∀ i ≤ N, portKap N o i ≤ 99 / 100 * o := fun i _ => by linarith [(u0 i).2]
  refine ⟨fun B hB => ⟨mem 0 (Nat.zero_le _), mem N le_rfl, by unfold fullCutsAll; linarith, by unfold threeW; linarith, L0, ?_, ?_, ?_, ?_⟩, ?_, H0, by linarith, fun w hw => ?_⟩
  · refine (fullCuts_plan_sub ((P B hB).through F.some) (back B) subset_rfl fun w hw => fullCuts_ok_sub (back B) hw).mono (fun _ h => h) subset_rfl fun w hw => ?_
    have := fullCuts_arrive_le (P B hB) F (ok B w hB hw) (fullCuts_ok_sub (back B) hw) κ1
    rw [threeRow_thru, paid]
    unfold fullCutsAll; linarith
  · have h := (P B hB).rev.through F.some
    simp only [firstLinks_nodes_rev, Nat.sub_zero, Nat.sub_self, ← F.first, ← F.last] at h
    refine (fullCuts_plan_sub h (back B) subset_rfl fun w hw => fullCuts_ok_sub (back B) hw).mono (fun _ h => h) subset_rfl fun w hw => ?_
    have := fullCuts_back_le (P B hB) F (ok B w hB hw) (fullCuts_ok_sub (back B) hw) κ1
    rw [threeRow_thru]
    rw [paid, growth_sum_rev, growth_sum_rev]
    unfold fullCutsAll; linarith
  · refine (fullCuts_circle (R B hB) up).mono (fun _ h => h) subset_rfl fun w hw => ?_
    have := low w (ok B w hB hw)
    unfold fullCutsAll; linarith
  · refine (fullCuts_circle_back F (R B hB) up).mono (fun _ h => h) subset_rfl fun w hw => ?_
    have := low w (ok B w hB hw)
    unfold fullCutsAll; linarith
  · have K : ∀ i ≤ N, ClosedPart G lo hi (S i) (p i) (q i) (Y i) (fun w => Y i w + portKap N o i) (fun w => Y i w + portKap N o i) := fun i hi' => by
      have O := (h i hi').off
      have := u1 i hi'
      exact ⟨O.memp, O.memq, O.walk, fun w hw μ U he J => le_trans (by linarith [le_max_right 0 (κ i)]) (O.round w hw μ U he J), fun w hw μ U he => le_trans (by linarith) (O.split w hw μ U he)⟩
    have C := closed_row F K
    have gap : ∀ w, GrowthOk G (growthNodes N S) lo hi w →
        portTour G N p q H' o Y (portKap N o) w + κ' ≤ closedRound G N p q H' (fun _ => o) Y (fun i w => Y i w + portKap N o i) (fun i w => Y i w + portKap N o i) w ∧
        portTour G N p q H' o Y (portKap N o) w + κ' ≤ closedSplit G N p q H' (fun _ => o) Y (fun i w => Y i w + portKap N o i) (fun i w => Y i w + portKap N o i) w := fun w hw => by
      obtain ⟨b, c⟩ := closed_round_ge (z := fun i => Y i w) (X := Y) (C := fun i w => Y i w + portKap N o i) (D := fun i w => Y i w + portKap N o i) F hm hw (fun i _ =>
        ⟨le_rfl, le_add_of_nonneg_right (u0 i).1, le_add_of_nonneg_right (u0 i).1⟩) (M := 2 * o) fun i _ => (min_le_right _ _).trans (min_le_right _ _)
      have s : N * o ≤ ∑ i ∈ Finset.range N, missCut G p q H' (fun _ => o) i w := by
        simpa using Finset.card_nsmul_le_sum (Finset.range N) (fun i => missCut G p q H' (fun _ => o) i w) o fun i hi' => closed_miss_ge F hm hw (Finset.mem_range.1 hi')
      have u := high w hw
      unfold missLow at u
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

/-- **Nested rows.**  A part is one of `EstimatesPortPlans`; or a row with the least-link bound (`light`), whose round trip is cheaper for each cut with all links; or a row at the critical growth with few such cuts (`long`), with the bound for tours. -/
inductive FullCutsNest (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → ℝ → ℝ → ℝ → ℝ → ((Sym2 V → ℝ) → ℝ) → Prop
  | old {S : Finset V} {p q : V} {A L g κ H : ℝ} {Y : (Sym2 V → ℝ) → ℝ} (h : PortNest G lo hi S p q A L g κ H Y) : FullCutsNest G lo hi S p q A L g κ H Y
  | light {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g κ H : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} {o t : ℝ} {k : ℕ → MissKind} {H' r g' κ' L' d : ℝ}
      (X : ThreeLayout G lo hi N S p q H (fun _ => o) (fun _ => t) k H') (h : ∀ i, i ≤ N → FullCutsNest G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) (H i) (Y i)) (up : t ≤ 201 / 100 * o)
      (h0 : 0 ≤ g') (hr : ∀ i ≤ N, r ≤ threeGain o t (L i) (g i)) (h1 : g' ≤ N * r + (1 / 5000 - 1 / 50000000000) * (N * o))
      (L0 : 0 ≤ L') (h2 : N * (t - o) + N * o / 50000000000 - (∑ j ∈ Finset.range N, fullCutsBonus (k j)) * o ≤ L')
      (d0 : 0 ≤ d) (hd : ∀ i ≤ N, -d ≤ κ i) (k1 : -H' ≤ κ') (k2 : κ' = -H' ∨ κ' ≤ N * o - (N + 1) * d - 4 * o) :
      FullCutsNest G lo hi (growthNodes N S) (p 0) (p N) (fullCutsAll N A o) L' g' κ' H' (missLow G N p q H' (fun _ => o) Y)
  | long {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g κ H : ℕ → ℝ} {Y : ℕ → (Sym2 V → ℝ) → ℝ} {o t : ℝ} {k : ℕ → MissKind} {H' g' κ' L' : ℝ}
      (X : ThreeLayout G lo hi N S p q H (fun _ => o) (fun _ => t) k H') (h : ∀ i, i ≤ N → FullCutsNest G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (κ i) (H i) (Y i)) (up : t ≤ 201 / 100 * o)
      (hd : ∀ i, 0 < i → i < N → p i ≠ q i) (hs : ∑ j ∈ Finset.range N, fullCutsBonus (k j) ≤ N / 8000) (hL : ∀ i, 0 < i → i < N → L i + g i ≤ 23 / 20 * o ∧ 3 / 10 * o ≤ κ i) (h0 : 0 ≤ κ 0) (hN : 0 ≤ κ N)
      (g0 : 0 ≤ g') (h1 : g' ≤ (19 / 1000 * N - 6 / 25) * o) (L0 : 0 ≤ L') (h2 : N * (t - o) + N * o / 50000000000 ≤ L') (k0 : 0 ≤ κ') (k1 : κ' ≤ (49 / 100 * N - 4) * o) :
      FullCutsNest G lo hi (growthNodes N S) (p 0) (p N) (fullCutsAll N A o) L' g' κ' H' (portTour G N p q H' o Y (portKap N o))

theorem FullCutsNest.part {S : Finset V} {p q : V} {A L g κ H : ℝ} {Y : (Sym2 V → ℝ) → ℝ} (h : FullCutsNest G lo hi S p q A L g κ H Y) : FullCutsPart G lo hi S p q A L g κ H Y := by
  induction h with
  | old h => exact fullCuts_part_port h.part
  | light X h up h0 hr h1 L0 h2 d0 hd k1 k2 ih => exact fullCuts_light X ih up h0 hr h1 L0 h2 d0 hd k1 k2
  | long X h up hd hs hL h0 hN g0 h1 L0 h2 k0 k1 ih => exact fullCuts_long X ih up hd hs hL h0 hN g0 h1 L0 h2 k0 k1

/-- A copy of nested rows inside another graph. -/
theorem FullCutsNest.copy {V' : Type} [DecidableEq V'] (f : V ↪ V') {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} {S : Finset V} {p q : V} {A L g κ H : ℝ}
    {Y : (Sym2 V → ℝ) → ℝ} (h : FullCutsNest G lo hi S p q A L g κ H Y) : (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧
      (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → ∃ A' Y', FullCutsNest G' lo' hi' (S.map f) (f p) (f q) A' L g κ H Y' := by
  induction h with
  | old h =>
    intro hf
    obtain ⟨A', Y', h'⟩ := h.copy f hf
    exact ⟨A', Y', .old h'⟩
  | @light N S p q A L g κ H Y o t k H' r g' κ' L' d X h up h0 hr h1 L0 h2 d0 hd k1 k2 ih =>
    intro hf
    have hp : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(h i hi).part.off.memp, (h i hi).part.off.memq⟩
    choose! A' Y' hY' using fun i (hi : i ≤ N) => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)
    rw [firstLinks_nodes_map]
    exact ⟨_, _, FullCutsNest.light (p := fun i => f (p i)) (q := fun i => f (q i)) (X.copy f hp hf) hY' up h0 hr h1 L0 h2 d0 hd k1 k2⟩
  | @long N S p q A L g κ H Y o t k H' g' κ' L' X h up hd hs hL h0 hN g0 h1 L0 h2 k0 k1 ih =>
    intro hf
    have hp : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => ⟨(h i hi).part.off.memp, (h i hi).part.off.memq⟩
    choose! A' Y' hY' using fun i (hi : i ≤ N) => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)
    rw [firstLinks_nodes_map]
    exact ⟨_, _, FullCutsNest.long (p := fun i => f (p i)) (q := fun i => f (q i)) (X.copy f hp hf) hY' up (fun i a b => f.injective.ne (hd i a b)) hs hL h0 hN g0 h1 L0 h2 k0 k1⟩

/-- **Nested rows of this file with nodes `S`** from `p` to `q`. -/
def FullCutsChain (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) : Prop := ∃ A L g κ H Y, FullCutsNest G lo hi S p q A L g κ H Y

/-- **The ratio**: `2 - 1/(1.5 · 10^11)`, for every number of nodes. -/
noncomputable def fullCutsRatio : ℝ := 2 - 1 / 150000000000

/-- **A plan for nested rows**, from one end to the other. -/
theorem FullCutsChain.plan {S : Finset V} {p q : V} (h : FullCutsChain G lo hi S p q) : ∃ T, ModesPlan G (GrowthOk G S lo hi) S p q fullCutsRatio T := by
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

theorem fullCuts_ratio_bounds : 1 < fullCutsRatio ∧ fullCutsRatio < 2 ∧ growthRatio ≤ fullCutsRatio := by unfold fullCutsRatio growthRatio; refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- The graph with its announced intervals consists of nested rows of this file from `s` to `t`. -/
def FullCutsNested (K : Known) : Prop := FullCutsChain K.G K.lo K.hi Finset.univ K.s K.t

theorem fullCuts_global {K : Known} (h : FullCutsNested K) : ∃ T, ModesGlobal K fullCutsRatio T := by
  obtain ⟨T, hT⟩ := h.plan
  have hR : BranchLink K.G Finset.univ = K.G.Adj := by
    funext a b; simp [BranchLink]
  have hM : ∀ T, IsTour K T ↔ ModesTour K.G Finset.univ K.s K.t T := fun T =>
    ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩,
      fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
  exact ⟨T, hT.online, fun w => (hM _).2 (hT.tour w), fun w hw P hP => hT.cost w (fun a b hab => hw _ hab.1) P ((hM P).1 hP)⟩

/-- A plan with a smaller ratio is a plan. -/
theorem fullCuts_global_mono {K : Known} {β γ : ℝ} (h : β ≤ γ) (H : ∃ T, ModesGlobal K β T) : ∃ T, ModesGlobal K γ T := by
  obtain ⟨T, hT⟩ := H
  refine ⟨T, hT.online, hT.tour, fun w hw P hP => (hT.cost w hw P hP).trans (mul_le_mul_of_nonneg_right h ?_)⟩
  exact walkWeight_nonneg (R := K.G.Adj) (fun x y hxy => (K.lo_pos _ hxy).le.trans (hw _ hxy).1) P hP.2.2.1

open Classical in
/-- **The rule**: if `ϑ` is at least `fullCutsRatio` and there is a plan with this ratio, follow it; otherwise `nestedRule`. -/
noncomputable def fullCutsRule : Algorithm where
  next K v := if h : fullCutsRatio ≤ K.vartheta ∧ ∃ W, ModesGlobal K fullCutsRatio W then modesFollow K (Classical.choose h.2) v else nestedRule.next K v

variable {I : Instance}

/-- **The rule explores every instance, with ratio at most `ϑ`**, and at most `fullCutsRatio` if there is such a plan. -/
theorem fullCutsRule_of_plan (I : Instance) : Solves fullCutsRule I ∧ ratio fullCutsRule I ≤ I.known.vartheta ∧
    ((∃ W, ModesGlobal I.known fullCutsRatio W) → ratio fullCutsRule I ≤ min I.known.vartheta fullCutsRatio) := by
  by_cases h : fullCutsRatio ≤ I.known.vartheta ∧ ∃ W, ModesGlobal I.known fullCutsRatio W
  · have hW := Classical.choose_spec h.2
    obtain ⟨h1, h2⟩ := modes_follow (A := fullCutsRule) hW.online (hW.tour I.w) fun v => by
      simp only [fullCutsRule]; exact dite_eq_left h
    have h3 : ratio fullCutsRule I ≤ fullCutsRatio :=
      lowTheta_ratio_of_tours (by linarith [fullCuts_ratio_bounds.1]) fun P hP => h2.trans (hW.cost I.w I.w_mem P hP)
    exact ⟨h1, h3.trans h.1, fun _ => le_min (h3.trans h.1) h3⟩
  · have hr : run fullCutsRule I = run nestedRule I := lowTheta_run_eq fun v => by
      simp only [fullCutsRule]; exact dite_eq_right h
    have h1 := nestedRule_ratio I
    have h2 : ratio fullCutsRule I ≤ I.known.vartheta := by
      rw [(lowTheta_same hr).2]
      rcases (chords_one_le I.known).eq_or_lt with e | e
      · have := h1.2
        rw [← e, nestedGain_one (nested_two_le I.known)] at this
        rw [← e]; linarith
      · exact (nestedRule_lt I e).le
    refine ⟨(lowTheta_same hr).1.2 h1.1, h2, fun hp => le_min h2 (h2.trans ?_)⟩
    by_contra hlt
    exact h ⟨(not_le.1 hlt).le, hp⟩

/-- **Nested rows with full, three-link and two-link cuts in any order**: `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)`, for all true weights. -/
theorem fullCuts_nested (h : FullCutsNested I.known) : ratio fullCutsRule I ≤ 2 - 1 / 150000000000 :=
  ((fullCutsRule_of_plan I).2.2 (fullCuts_global h)).trans (min_le_right _ _)

/-- The instances of `EstimatesPortPlans` and `EstimatesThreeRow` have a plan with the ratio `2 - 1/10000`. -/
theorem fullCuts_old_global {K : Known} (h : PortNested K ∨ ThreeTree K) : ∃ T, ModesGlobal K growthRatio T := by
  rcases h with h | h | h | ⟨C, hC, h⟩
  · exact port_global h
  · exact threeRow_global h
  · rcases h with h | (h | h | ⟨C, hC, h⟩) | ⟨C, hC, h⟩
    exacts [miss_global h, middle_global h, mixed_global h, middle_layout_plan hC h, miss_layout_plan hC h]
  · exact threeRow_layout_plan hC h

theorem fullCutsRule_old (h : PortNested I.known ∨ ThreeTree I.known) : ratio fullCutsRule I ≤ 2 - 1 / 150000000000 :=
  ((fullCutsRule_of_plan I).2.2 (fullCuts_global_mono fullCuts_ratio_bounds.2.2 (fullCuts_old_global h))).trans (min_le_right _ _)

/-- **No family of these instances, or of those of `EstimatesPortPlans` and `EstimatesThreeRow`, proves row E2 at `ϑ = 2`**: a bound that some of them force on every strategy is at most `2 - 1/(1.5 · 10^11)`. -/
theorem fullCuts_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, (FullCutsNested I.known ∨ PortNested I.known ∨ ThreeTree I.known) ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 150000000000 := by
  obtain ⟨I, h1, h2⟩ := h fullCutsRule fun I => (fullCutsRule_of_plan I).1
  rcases h1 with h1 | h1
  exacts [h2.trans (fullCuts_nested h1), h2.trans (fullCutsRule_old h1)]

end Rule

/-! ## The numbers from level to level -/

section Numbers

/-- Lower ends in a cut differ by at most this factor. -/
noncomputable def fullCutsBand : ℝ := 1 + 1 / 10000000000

/-- **Strong**: a round trip is cheap against the next cuts `o`, or a walk gains a tenth. -/
def FullCutsStrong (o L g κ : ℝ) : Prop := 0 ≤ g ∧ -o ≤ κ ∧ (L ≤ 17 / 20 * o ∨ 1 / 10 * o ≤ g)
/-- **Weak**: a round trip is a little cheaper than the critical one, or a walk gains a little. -/
def FullCutsWeak (o L g κ : ℝ) : Prop := 0 ≤ g ∧ -(3 / 10 * o) ≤ κ ∧ (L ≤ 99996 / 100000 * o ∨ 2 / 100000 * o ≤ g)
/-- **Critical**: neither, but the closed tours have a gap. -/
def FullCutsCritical (o L g κ : ℝ) : Prop := 199987 / 10000000000 * o ≤ g ∧ L + g ≤ 23 / 20 * o ∧ 3 / 10 * o ≤ κ

theorem fullCuts_gain_ge (o L g : ℝ) : g - 1 / 5000000000 * o - o / 5000 ≤ threeGain o (2 * fullCutsBand * o) L g ∧ ((2 - 1 / 5000000000) * o + g - 2 * L) / 3 - o / 5000 ≤ threeGain o (2 * fullCutsBand * o) L g := by
  unfold threeGain fullCutsBand
  have m1 := le_max_left (g - (2 * (1 + 1 / 10000000000) * o - 2 * o)) ((4 * o - 2 * (1 + 1 / 10000000000) * o + g - 2 * L) / 3)
  have m2 := le_max_right (g - (2 * (1 + 1 / 10000000000) * o - 2 * o)) ((4 * o - 2 * (1 + 1 / 10000000000) * o + g - 2 * L) / 3)
  constructor <;> linarith

variable {o o' L g κ P : ℝ}

theorem fullCuts_gain_zero (h0 : 0 < o) : 1 / 2 * o ≤ threeGain o (2 * fullCutsBand * o) 0 0 := by linarith [(fullCuts_gain_ge o 0 0).2]

theorem FullCutsStrong.gain (h0 : 0 < o) (h : FullCutsStrong o L g κ) : 998 / 10000 * o - 1 / 1000000 * o ≤ threeGain o (2 * fullCutsBand * o) L g := by
  obtain ⟨a, -, b⟩ := h
  obtain ⟨g1, g2⟩ := fullCuts_gain_ge o L g
  rcases b with b | b <;> linarith

theorem FullCutsWeak.gain (h0 : 0 < o) (h : FullCutsWeak o L g κ) : (2 / 100000 - 1 / 5000000000 - 1 / 5000) * o ≤ threeGain o (2 * fullCutsBand * o) L g := by
  obtain ⟨a, -, b⟩ := h
  obtain ⟨g1, g2⟩ := fullCuts_gain_ge o L g
  rcases b with b | b <;> linarith

theorem FullCutsCritical.gain (h : FullCutsCritical o L g κ) : (199987 / 10000000000 - 1 / 5000000000 - 1 / 5000) * o ≤ threeGain o (2 * fullCutsBand * o) L g := by
  linarith [(fullCuts_gain_ge o L g).1, h.1]

/-- **After a strong level**, whatever the next weight `o'` is; `P` is the weight of all cuts of the row. -/
theorem fullCuts_strong_step (h0 : 0 < o) (hP : 252 * o ≤ P) (o' : ℝ) :
    FullCutsStrong o' ((1 + 1 / 4000000000) * P) (997 / 10000 * P) (max (-o') (-(5 * o))) ∨ FullCutsWeak o' ((1 + 1 / 4000000000) * P) (997 / 10000 * P) (max (-o') (-(5 * o))) := by
  by_cases a : o' ≤ 99 / 100 * P
  · exact Or.inl ⟨by linarith, le_max_left _ _, Or.inr (by linarith)⟩
  by_cases b : 6 / 5 * P ≤ o'
  · exact Or.inl ⟨by linarith, le_max_left _ _, Or.inl (by linarith)⟩
  have a := not_le.1 a
  have b := not_le.1 b
  exact Or.inr ⟨by linarith, (by linarith : -(3 / 10 * o') ≤ -(5 * o)).trans (le_max_right _ _), Or.inr (by linarith)⟩

/-- **After a weak level.** -/
theorem fullCuts_weak_step (h0 : 0 < o) (hP : 252 * o ≤ P) (h' : 0 < o') :
    FullCutsWeak o' ((1 + 1 / 4000000000) * P) ((2 / 100000 - 22 / 100000000000) * P) (7 / 10 * P - 43 / 10 * o) ∨ FullCutsCritical o' ((1 + 1 / 4000000000) * P) ((2 / 100000 - 22 / 100000000000) * P) (7 / 10 * P - 43 / 10 * o) := by
  by_cases a : o' ≤ 99998 / 100000 * P
  · exact Or.inl ⟨by linarith, by linarith, Or.inr (by linarith)⟩
  by_cases b : 100005 / 100000 * P ≤ o'
  · exact Or.inl ⟨by linarith, by linarith, Or.inl (by linarith)⟩
  have a := not_le.1 a
  have b := not_le.1 b
  exact Or.inr ⟨by linarith, by linarith, by linarith⟩

/-- **After a critical level, if few cuts have all links**: the walk through gains. -/
theorem fullCuts_critical_few (h0 : 0 < o) (hP : 252 * o ≤ P) (h' : 0 < o') : FullCutsWeak o' ((1 + 1 / 4000000000) * P) (19 / 1000 * P - 6 / 25 * o) (49 / 100 * P - 4 * o) := by
  refine ⟨by linarith, by linarith, ?_⟩
  by_cases a : o' ≤ 2 * P
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith [not_le.1 a])

/-- **After a critical level, if many cuts have all links**: the round trip is cheaper, and this is worth more than what the walk loses. -/
theorem fullCuts_critical_many (h0 : 0 < o) (hP : 252 * o ≤ P) (h' : 0 < o') :
    FullCutsWeak o' ((1 + 1 / 4000000000 - 1 / 8000) * P) ((199987 / 10000000000 - 22 / 100000000000) * P) (P - 4 * o) := by
  refine ⟨by linarith, by linarith, ?_⟩
  by_cases a : o' ≤ 99992 / 100000 * P
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith [not_le.1 a])

end Numbers

/-! ## The instances exist -/

/-- The box consists of nested rows of this file with the numbers `L`, `g`, `κ`, links from outside weigh at least `H`, and all intervals are `[ℓ, u]` with `0 < ℓ ≤ u ≤ 2 ℓ`. -/
def FullCutsGood (X : GrowthBox) (L g κ H : ℝ) : Prop :=
  (∃ A Y, @FullCutsNest X.V X.dec X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) A L g κ H Y) ∧
    (∀ a b, X.G.Adj a b → 0 < X.lo s(a, b) ∧ X.lo s(a, b) ≤ X.hi s(a, b) ∧ X.hi s(a, b) ≤ 2 * X.lo s(a, b)) ∧ X.port false ≠ X.port true

section Boxes

variable {M : ℕ} {X : Fin M → GrowthBox}

/-- **A row of boxes**, whose numbers satisfy `Inv`: its layout, its parts and its links.  The two ends are single nodes, with the numbers `0`. -/
theorem fullCuts_box_row {Inv : ℝ → ℝ → ℝ → Prop} {H : ℝ} (h : ∀ j, ∃ L g κ, Inv L g κ ∧ FullCutsGood (X j) L g κ H) {o H' : ℝ} (h0 : 0 < o) (hH : H ≤ o) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand)
    {k : ℕ → MissKind} (hk : ThreePattern M k) (hH' : 9 / 5 * o ≤ H') :
    (∀ a b, (missBox X o c k).G.Adj a b → 0 < (missBox X o c k).lo s(a, b) ∧ (missBox X o c k).lo s(a, b) ≤ (missBox X o c k).hi s(a, b) ∧ (missBox X o c k).hi s(a, b) ≤ 2 * (missBox X o c k).lo s(a, b)) ∧
    (missBox X o c k).port false ≠ (missBox X o c k).port true ∧
    ∃ (S : ℕ → Finset (GrowthSum X)) (a L g κ h' : ℕ → ℝ) (y : ℕ → (Sym2 (GrowthSum X) → ℝ) → ℝ), (∀ i u, u ∈ S i ↔ growthPos u = i) ∧
      ThreeLayout (missBox X o c k).G (missBox X o c k).lo (missBox X o c k).hi (M + 1) S (firstDoor X false) (firstDoor X true) h' (fun _ => o) (fun _ => 2 * fullCutsBand * o) k H' ∧
      (∀ i ≤ M + 1, @FullCutsNest _ (missBox X o c k).dec (missBox X o c k).G (missBox X o c k).lo (missBox X o c k).hi (S i) (firstDoor X false i) (firstDoor X true i) (a i) (L i) (g i) (κ i) (h' i) (y i)) ∧
      (∀ i ≤ M + 1, ((i = 0 ∨ i = M + 1) ∧ L i = 0 ∧ g i = 0 ∧ κ i = 0) ∨ Inv (L i) (g i) (κ i)) ∧ ∀ i, 0 < i → i < M + 1 → firstDoor X false i ≠ firstDoor X true i := by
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
  have node : ∀ v, FullCutsNest G l u' {v} v v 0 0 0 0 0 fun _ => 0 := fun v => by
    have := ThreePart.old (MissPart.middle (.node (G := G) (lo := l) (hi := u') v))
    rw [mul_zero] at this
    exact .old (.old this (fun x y hxy => absurd ((Finset.mem_singleton.1 hxy.2.1).trans (Finset.mem_singleton.1 hxy.2.2).symm) hxy.1.ne) le_rfl neg_zero.symm)
  have parts : ∀ i, ∃ a L g κ h' y, i ≤ M + 1 → (FullCutsNest G l u' (S i) (firstDoor X false i) (firstDoor X true i) a L g κ h' y ∧ (((i = 0 ∨ i = M + 1) ∧ L = 0 ∧ g = 0 ∧ κ = 0) ∨ Inv L g κ)) ∧ h' ≤ o := fun i => by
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
        refine ⟨a', Lj, gj, κj, H, z', fun _ => ⟨⟨?_, Or.inr hI⟩, hH⟩⟩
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

/-- **A row of boxes with the least-link bound.** -/
theorem fullCuts_box_light {Inv : ℝ → ℝ → ℝ → Prop} {H : ℝ} (h : ∀ j, ∃ L g κ, Inv L g κ ∧ FullCutsGood (X j) L g κ H) {o H' : ℝ} (h0 : 0 < o) (hH : H ≤ o) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand)
    {k : ℕ → MissKind} (hk : ThreePattern M k) (hH' : 9 / 5 * o ≤ H') {r d b L' g' κ' : ℝ} (hr : ∀ L g κ, Inv L g κ → r ≤ threeGain o (2 * fullCutsBand * o) L g ∧ -d ≤ κ) (r0 : r ≤ 1 / 2 * o) (d0 : 0 ≤ d)
    (hb : b ≤ ∑ j ∈ Finset.range (M + 1), fullCutsBonus (k j)) (g0 : 0 ≤ g') (h1 : g' ≤ ((M + 1 : ℕ) : ℝ) * r + (1 / 5000 - 1 / 50000000000) * (((M + 1 : ℕ) : ℝ) * o)) (L0 : 0 ≤ L') (h2 : (1 + 1 / 4000000000) * (((M + 1 : ℕ) : ℝ) * o) - b * o ≤ L')
    (k1 : -H' ≤ κ') (k2 : κ' = -H' ∨ κ' ≤ ((M + 1 : ℕ) : ℝ) * o - (((M + 1 : ℕ) : ℝ) + 1) * d - 4 * o) : FullCutsGood (missBox X o c k) L' g' κ' H' := by
  obtain ⟨r1, r2, S, a, L, g, κ, h', y, hS, K, P, I, -⟩ := fullCuts_box_row h h0 hH hc hk hH'
  refine ⟨?_, r1, r2⟩
  let fR : Fintype (GrowthSum X) := (missBox X o c k).fin
  let dR : DecidableEq (GrowthSum X) := (missBox X o c k).dec
  have No : 0 ≤ ((M + 1 : ℕ) : ℝ) * o := by positivity
  have hb' := mul_le_mul_of_nonneg_right hb h0.le
  have := FullCutsNest.light (V := GrowthSum X) (G := (missBox X o c k).G) (r := r) (g' := g') (κ' := κ') (L' := L') (d := d) K P (by unfold fullCutsBand; linarith) g0
    (fun i hi => by
      rcases I i hi with ⟨-, e1, e2, -⟩ | e
      · rw [e1, e2]; exact r0.trans (fullCuts_gain_zero h0)
      · exact (hr _ _ _ e).1) h1 L0
    (by
      have e : ((M + 1 : ℕ) : ℝ) * (2 * fullCutsBand * o - o) = (1 + 1 / 5000000000) * (((M + 1 : ℕ) : ℝ) * o) := by unfold fullCutsBand; ring
      rw [e]; linarith) d0
    (fun i hi => by
      rcases I i hi with ⟨-, -, -, e⟩ | e
      · rw [e]; linarith
      · exact (hr _ _ _ e).2) k1 k2
  rw [firstLinks_box_nodes fun i _ => hS i, firstLinks_door_zero, firstLinks_door_last] at this
  exact ⟨_, _, this⟩

/-- **A row of boxes at the critical growth with few full cuts.** -/
theorem fullCuts_box_long {H : ℝ} {o H' : ℝ} (h : ∀ j, ∃ L g κ, FullCutsCritical o L g κ ∧ FullCutsGood (X j) L g κ H) (h0 : 0 < o) (hH : H ≤ o) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand)
    {k : ℕ → MissKind} (hk : ThreePattern M k) (hH' : 9 / 5 * o ≤ H') (hs : ∑ j ∈ Finset.range (M + 1), fullCutsBonus (k j) ≤ ((M + 1 : ℕ) : ℝ) / 8000) (hP : 252 * o ≤ ((M + 1 : ℕ) : ℝ) * o) :
    FullCutsGood (missBox X o c k) ((1 + 1 / 4000000000) * (((M + 1 : ℕ) : ℝ) * o)) (19 / 1000 * (((M + 1 : ℕ) : ℝ) * o) - 6 / 25 * o) (49 / 100 * (((M + 1 : ℕ) : ℝ) * o) - 4 * o) H' := by
  obtain ⟨r1, r2, S, a, L, g, κ, h', y, hS, K, P, I, ne⟩ := fullCuts_box_row h h0 hH hc hk hH'
  refine ⟨?_, r1, r2⟩
  let fR : Fintype (GrowthSum X) := (missBox X o c k).fin
  let dR : DecidableEq (GrowthSum X) := (missBox X o c k).dec
  have pos : ∀ i ≤ M + 1, 0 ≤ κ i := fun i hi => by
    rcases I i hi with ⟨-, -, -, e⟩ | e
    · exact e.ge
    · linarith [e.2.2]
  have := FullCutsNest.long (V := GrowthSum X) (G := (missBox X o c k).G) (g' := 19 / 1000 * (((M + 1 : ℕ) : ℝ) * o) - 6 / 25 * o) (κ' := 49 / 100 * (((M + 1 : ℕ) : ℝ) * o) - 4 * o) (L' := (1 + 1 / 4000000000) * (((M + 1 : ℕ) : ℝ) * o))
    K P (by unfold fullCutsBand; linarith) ne hs
    (fun i i0 i1 => by
      rcases I i i1.le with ⟨e, -⟩ | e
      · omega
      · exact e.2) (pos 0 (Nat.zero_le _)) (pos _ le_rfl) (by linarith) (le_of_eq (by ring)) (by linarith)
    (by
      have e : ((M + 1 : ℕ) : ℝ) * (2 * fullCutsBand * o - o) = (1 + 1 / 5000000000) * (((M + 1 : ℕ) : ℝ) * o) := by unfold fullCutsBand; ring
      rw [e]; linarith) (by linarith) (le_of_eq (by ring))
  rw [firstLinks_box_nodes fun i _ => hS i, firstLinks_door_zero, firstLinks_door_last] at this
  exact ⟨_, _, this⟩

end Boxes

/-- A copy of a good box, inside any graph on `Fin m`. -/
theorem FullCutsGood.chain {X : GrowthBox} {L g κ H : ℝ} (h : FullCutsGood X L g κ H) {m : ℕ} (e : X.V ≃ Fin m) {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ}
    (h1 : ∀ a b, G.Adj (e a) (e b) ↔ X.G.Adj a b) (h2 : ∀ a b, lo s(e a, e b) = X.lo s(a, b) ∧ hi s(e a, e b) = X.hi s(a, b)) :
    FullCutsChain G lo hi Finset.univ (e (X.port false)) (e (X.port true)) := by
  obtain ⟨⟨A, Z, hP⟩, -, -⟩ := h
  let fX := X.fin
  let dX := X.dec
  obtain ⟨A', Z', hZ'⟩ := hP.copy e.toEmbedding (G' := G) (lo' := lo) (hi' := hi) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩
  exact ⟨A', L, g, κ, H, Z', by simpa using hZ'⟩

/-- A copy of a good box is an instance of this file. -/
theorem FullCutsGood.nested {X : GrowthBox} {L g κ H : ℝ} (h : FullCutsGood X L g κ H) {K : Known} (hK : FirstCopy X K) : FullCutsNested K := by
  obtain ⟨e, h1, h2, h3, h4⟩ := hK
  unfold FullCutsNested
  rw [h3, h4]
  exact h.chain e h1 h2

/-- **Every good box is an instance of the model**, with `ϑ = 2` if some interval is `[ℓ, 2 ℓ]`.  (`miss_known_of` asks for a plan with the ratio `growthRatio`.) -/
theorem FullCutsGood.known {X : GrowthBox} {L g κ H : ℝ} (h : FullCutsGood X L g κ H) (h2 : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b)) : ∃ K : Known, FirstCopy X K ∧ K.vartheta = 2 := by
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

/-! ## Levels of every depth -/

/-- **Levels.**  Level `0` is a single link `[1, 2]`.  A box of level `n + 1` is a row of `m` boxes of level `n`, which may differ; its inner cuts have all links, are pairs or have three links, in any order, each row its own; every link has a
lower end of its own in `[o n, (1 + 10^-10) o n]`, and twice that as upper end. -/
inductive FullCutsLevels (m : ℕ) (o : ℕ → ℝ) : ℕ → GrowthBox → Prop
  | zero : FullCutsLevels m o 0 (missBox (M := 0) (fun j => j.elim0) 1 (fun _ => 1) fun _ => .full)
  | succ {n : ℕ} {X : Fin m → GrowthBox} (h : ∀ j, FullCutsLevels m o n (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ fullCutsBand) {k : ℕ → MissKind} (hk : ThreePattern m k) :
      FullCutsLevels m o (n + 1) (missBox X (o n) c k)

theorem FullCutsLevels.three {m : ℕ} {o : ℕ → ℝ} {n : ℕ} {X : GrowthBox} (h : FullCutsLevels m o n X) : ThreeLevels m o n X := by
  induction h with
  | zero => exact .zero
  | succ h hc hk ih => exact .succ ih (fun e => ⟨(hc e).1, (hc e).2.trans (by unfold fullCutsBand; norm_num)⟩) hk

/-- All boxes of level `n` have numbers that satisfy `Inv`. -/
def FullCutsAt (m : ℕ) (o : ℕ → ℝ) (n : ℕ) (Inv : ℝ → ℝ → ℝ → ℝ → Prop) : Prop := ∀ X, FullCutsLevels m o n X → ∃ L g κ, Inv (o n) L g κ ∧ FullCutsGood X L g κ (o n)

/-- **Every level of long rows is strong, weak or critical**, for all weights that grow by `9/5` or more. -/
theorem fullCuts_levels_good {m : ℕ} (hm : 251 ≤ m) {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (n : ℕ) :
    FullCutsAt m o n FullCutsStrong ∨ FullCutsAt m o n FullCutsWeak ∨ FullCutsAt m o n FullCutsCritical := by
  have pos : ∀ n, 0 < o n := fun n => by
    induction n with
    | zero => linarith
    | succ n ih => linarith [h1 n]
  have m1 : (252 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 252 ≤ m + 1)
  induction n with
  | zero =>
    have a := threeGain_zero 1
    have zero := threeBox_good (M := 0) (X := fun j => j.elim0) (L := fun j => j.elim0) (g := fun j => j.elim0) (H := fun j => j.elim0) (fun j => j.elim0) one_pos (fun j => j.elim0) (lam := 1001 / 1000) (by norm_num)
      (c := fun _ => 1) (fun _ => by norm_num) (κ := fun _ => .full) (fun _ _ => Or.inl rfl) (H' := o 0) (by linarith) (by simp only [Finset.univ_eq_empty, Finset.sum_empty]; linarith)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at zero
    refine Or.inl fun X hX => ?_
    cases hX
    obtain ⟨⟨A, Z, hP⟩, z1, z2⟩ := zero
    let dR := (missBox (M := 0) (fun j => j.elim0) 1 (fun _ => 1) fun _ => .full).dec
    refine ⟨max 0 ((((0 : ℕ) : ℝ) + 1) * (2 * (1001 / 1000) * 1 - 1 + 1 / 5000) - 0), threeGain 1 (2 * (1001 / 1000) * 1) 0 0, -o 0, ⟨by linarith, le_rfl, Or.inl (max_le (by linarith) (by push_cast; linarith))⟩,
      ⟨⟨A, Z, .old (.old hP (fun x y hxy => (z1 x y hxy.1).1.le) (by linarith) rfl)⟩, z1, z2⟩⟩
  | succ n ih =>
    have o0 := pos n
    have o1 := pos (n + 1)
    have hP : 252 * o n ≤ ((m + 1 : ℕ) : ℝ) * o n := mul_le_mul_of_nonneg_right m1 o0.le
    have bon : ∀ k : ℕ → MissKind, 0 ≤ ∑ j ∈ Finset.range (m + 1), fullCutsBonus (k j) := fun k => Finset.sum_nonneg fun j _ => fullCuts_bonus_nonneg _
    rcases ih with ih | ih | ih
    · have good : ∀ X, FullCutsLevels m o (n + 1) X → FullCutsGood X ((1 + 1 / 4000000000) * (((m + 1 : ℕ) : ℝ) * o n)) (997 / 10000 * (((m + 1 : ℕ) : ℝ) * o n)) (max (-o (n + 1)) (-(5 * o n))) (o (n + 1)) := fun X hX => by
        cases hX with
        | succ hX hc hk =>
          refine fullCuts_box_light (r := 998 / 10000 * o n - 1 / 1000000 * o n) (d := o n) (b := 0) (fun j => ih _ (hX j)) o0 le_rfl hc hk (h1 n) (fun L g κ I => ⟨I.gain o0, I.2.1⟩) (by linarith) o0.le (bon _) (by linarith)
            (by linarith) (by linarith) (by linarith) (le_max_left _ _) ?_
          exact (max_choice (-o (n + 1)) (-(5 * o n))).imp id fun e => by rw [e]; linarith
      rcases fullCuts_strong_step o0 hP (o (n + 1)) with I | I
      exacts [Or.inl fun X hX => ⟨_, _, _, I, good X hX⟩, Or.inr (Or.inl fun X hX => ⟨_, _, _, I, good X hX⟩)]
    · have good : ∀ X, FullCutsLevels m o (n + 1) X → FullCutsGood X ((1 + 1 / 4000000000) * (((m + 1 : ℕ) : ℝ) * o n)) ((2 / 100000 - 22 / 100000000000) * (((m + 1 : ℕ) : ℝ) * o n)) (7 / 10 * (((m + 1 : ℕ) : ℝ) * o n) - 43 / 10 * o n) (o (n + 1)) := fun X hX => by
        cases hX with
        | succ hX hc hk =>
          exact fullCuts_box_light (r := (2 / 100000 - 1 / 5000000000 - 1 / 5000) * o n) (d := 3 / 10 * o n) (b := 0) (fun j => ih _ (hX j)) o0 le_rfl hc hk (h1 n) (fun L g κ I => ⟨I.gain o0, I.2.1⟩) (by linarith) (by linarith) (bon _) (by linarith)
            (by linarith) (by linarith) (by linarith) (by linarith) (Or.inr (by linarith))
      rcases fullCuts_weak_step o0 hP o1 with I | I
      exacts [Or.inr (Or.inl fun X hX => ⟨_, _, _, I, good X hX⟩), Or.inr (Or.inr fun X hX => ⟨_, _, _, I, good X hX⟩)]
    · refine Or.inr (Or.inl fun X hX => ?_)
      cases hX with
      | @succ _ _ hX c hc k hk =>
        by_cases hs : ∑ j ∈ Finset.range (m + 1), fullCutsBonus (k j) ≤ ((m + 1 : ℕ) : ℝ) / 8000
        · exact ⟨_, _, _, fullCuts_critical_few o0 hP o1, fullCuts_box_long (fun j => ih _ (hX j)) o0 le_rfl hc hk (h1 n) hs hP⟩
        · exact ⟨_, _, _, fullCuts_critical_many o0 hP o1, fullCuts_box_light (r := (199987 / 10000000000 - 1 / 5000000000 - 1 / 5000) * o n) (d := 0) (b := ((m + 1 : ℕ) : ℝ) / 8000) (fun j => ih _ (hX j)) o0 le_rfl hc hk (h1 n)
            (fun L g κ I => ⟨I.gain, by linarith [I.2.2]⟩) (by linarith) le_rfl (not_le.1 hs).le (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (Or.inr (by linarith))⟩

/-- **The box is an instance of the model** with `ϑ = 2` and at least `n + 2` nodes, and `fullCutsRule` has ratio at most `2 - 1/(1.5 · 10^11)` on it, for all true weights. -/
def FullCutsSolved (n : ℕ) (X : GrowthBox) : Prop :=
  (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2 ∧ n + 2 ≤ K.n) ∧ ∀ I : Instance, FirstCopy X I.known → ratio fullCutsRule I ≤ 2 - 1 / 150000000000

/-- **Rows of any length, any depth, any growth, with full, three-link and two-link cuts in any order.**  In particular at the critical growth `o (n + 1) = m o n`. -/
theorem fullCuts_levels {m : ℕ} (hm : 1 ≤ m) {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) {n : ℕ} {X : GrowthBox} (h : FullCutsLevels m o n X) : FullCutsSolved n X := by
  by_cases hs : m ≤ 250
  · obtain ⟨L, g, hX⟩ := threeLevels_good hm h0 h1 (Or.inl hs) h.three
    exact ⟨(threeRow_levels hm h0 h1 (Or.inl hs) h.three).1, fun I hI => fullCutsRule_old (Or.inr (Or.inl (hX.nested hI)))⟩
  obtain ⟨L, g, κ, hX⟩ : ∃ L g κ, FullCutsGood X L g κ (o n) := by
    rcases fullCuts_levels_good (m := m) (by omega) h0 h1 n with a | a | a <;> obtain ⟨L, g, κ, -, hX⟩ := a X h <;> exact ⟨L, g, κ, hX⟩
  obtain ⟨K, h2, h3⟩ := hX.known (threeLevels_link h.three)
  refine ⟨⟨K, h2, h3, ?_⟩, fun I hI => fullCuts_nested (hX.nested hI)⟩
  obtain ⟨e, -⟩ := h2
  have := threeLevels_card hm h.three
  rwa [Nat.card_congr e, Nat.card_fin] at this

/-- **Every pattern of cuts occurs, at every depth and at the critical growth**: for every `m ≥ 2`, `o n = m ^ (n + 1)` and every pattern `k` of full, three-link and two-link inner cuts there is a box of level `n + 1` whose own cuts
follow `k`, and it is solved.  (In the proof all rows inside it have full cuts only; with `k = fun _ => .full` so has the box.) -/
theorem fullCuts_critical {m : ℕ} (hm : 2 ≤ m) (n : ℕ) {k : ℕ → MissKind} (hk : ThreePattern m k) : ∃ (Y : Fin m → GrowthBox) (c : Sym2 (GrowthSum Y) → ℝ),
    FullCutsLevels m (fun n => (m : ℝ) ^ (n + 1)) (n + 1) (missBox Y ((m : ℝ) ^ (n + 1)) c k) ∧ FullCutsSolved (n + 1) (missBox Y ((m : ℝ) ^ (n + 1)) c k) ∧
      ∀ i, 1 ≤ i → i < m → MissCut (missBox Y ((m : ℝ) ^ (n + 1)) c k).G (firstDoor Y false) (firstDoor Y true) i (k i) := by
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h0 : (9 / 5 : ℝ) ≤ (fun n : ℕ => (m : ℝ) ^ (n + 1)) 0 := by simp; linarith
  have h1 : ∀ n : ℕ, 9 / 5 * (fun n : ℕ => (m : ℝ) ^ (n + 1)) n ≤ (fun n : ℕ => (m : ℝ) ^ (n + 1)) (n + 1) := fun n => by
    have : (0 : ℝ) < (m : ℝ) ^ (n + 1) := by positivity
    beta_reduce
    rw [pow_succ _ (n + 1)]; nlinarith
  have one : (1 : ℝ) ≤ 1 ∧ 1 ≤ fullCutsBand := ⟨le_rfl, by unfold fullCutsBand; norm_num⟩
  have ex : ∀ n, ∃ X, FullCutsLevels m (fun n => (m : ℝ) ^ (n + 1)) n X := fun n => by
    induction n with
    | zero => exact ⟨_, .zero⟩
    | succ n ih =>
      obtain ⟨X, hX⟩ := ih
      exact ⟨_, .succ (fun _ => hX) (c := fun _ => 1) (fun _ => one) (k := fun _ => .full) fun _ _ => Or.inl rfl⟩
  obtain ⟨Y, hY⟩ := ex n
  have lev := FullCutsLevels.succ (m := m) (o := fun n => (m : ℝ) ^ (n + 1)) (fun _ => hY) (c := fun _ => 1) (fun _ => one) hk
  have ne : Y.port false ≠ Y.port true := by cases hY <;> exact fun h => by cases h
  exact ⟨fun _ => Y, fun _ => 1, lev, fullCuts_levels (by omega) h0 h1 lev, fun i i1 i2 =>
    miss_box_cut_of (X := fun _ : Fin m => Y) (κ := k) (fun i hi => (hk i hi).imp id fun h => Or.inr (Or.inr h.2)) (fun _ => ne)
      (g := (missBox (fun _ : Fin m => Y) ((m : ℝ) ^ (n + 1)) (fun _ => 1) k).G) (fun _ _ => Iff.rfl) (i := i) (by omega)⟩

end MobilityMatters.Survey.OnlineExploration.EstimatesFullCuts
