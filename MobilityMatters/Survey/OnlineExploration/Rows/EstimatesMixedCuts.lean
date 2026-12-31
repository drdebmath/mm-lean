module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFirstLinks

@[expose] public section

/-!
# Online exploration, variant `estimates`: ratio `2 - 1/10000` at `ϑ = 2` on nested rows whose cuts have different lower ends, or start just above the lower ends beside them

Hub task #7553 (continues #7548, `EstimatesFirstLinks`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  What is shown is that more families of graphs cannot prove it at `ϑ = 2`.

## Results

1. **Different lower ends in a cut** (`mixedCuts_levels`).  Levels of every depth, any number `k ≥ 1` of components: each link of a cut has a lower end of its own, anywhere between `ω` and `lam ω`, and twice
   that as upper end, for `lam < 397/200` (`MixedSteps` asks `o 0 ≥ (4801/5000) / (397/200 - lam)` of the first cut, so it cannot hold for `lam = 397/200`).  `EstimatesGrowth.growthRule` has ratio at most `2 - 1/10000` for **all** true weights, if every component is *light* or *long* against the cuts beside it (`MixedSteps`).
   `mixedCuts_spread`: factor `lam = 3/2`, every `k ≥ 1`, cuts from `2 (9 (k + 1)) ^ n` on.  `mixedCuts_spread_long`: factor `3/2`, `k ≥ 155`, cuts from `2 (301/200) ^ n` on.
2. **Cuts that start below `19/25` of the upper ends beside them** (`mixedCuts_slow`).  Equal lower ends in a cut, every depth, every `k ≥ 1`: each level may start at `201/200` of the lower ends of the level
   below, that is at `201/400` of its upper ends; the growth from level to level is otherwise free.  The links of depth `0` are `[1, 2]`, and the first cuts start at `38/25` or above.
3. **No family of trees of such blocks proves row E2 at `ϑ = 2`** (`mixedCuts_no_family`).  `MixedTree` contains all instances of `EstimatesFirstLinks.firstLinks_no_family` (`mixed_tree_of_first`).

The general class is `MixedPart`: a part of `EstimatesFirstLinks`, or a row of parts (`MixedLayout`) in which the lower ends of cut `i` lie in `[ω i, lam i ω i]` and the parts beside it satisfy `MixedSide`.

## First step: the smallest games, by program

One level with links of depth `0` in `[ℓ, 2 ℓ]`, cuts with lower ends `1` and `lam`; every true weight is the lower or the upper end of its interval, so the numbers are lower bounds for the values of the
games.  Bisection in `10` steps for two components and `8` for three.  This is a computation, not a Lean proof, and no theorem uses it.

| components, `ℓ` | equal lower ends | largest value with two lower ends |
|---|---|---|
| 2, `ℓ = 1`, all 255 patterns | 1.4004 | 1.4121 (`lam = 1.1`), 1.4590 (`1.25`), 1.5000 (`1.5`), 1.5000 (`2`) |
| 2, `ℓ = 1/2`, all 255 patterns | 1.4004 | none is larger (`lam = 1.1`, `1.25`, `1.5`, `2`) |
| 3, `ℓ = 1`, 39 of the 4095 patterns | 1.4297 | 1.5000 (`lam = 1.5`) |

So different lower ends **do** raise the value of the smallest games, but it stays far below `2`.

## Why it works

*Round trips.*  The factor `38/25` of `EstimatesFirstLinks` comes only from round trips.  A walk through a row uses a round trip through a part only if the part is light against the next cut.  Here every part has
its own number `L`, the excess of a round trip.  On two rails (`MixedRow.rails`) it is at most `(4 lam - 199/100) ω` for each cut, for all lower ends; where the round trip of `EstimatesFirstLinks` applies, it
is `4801/5000 ω` (`MixedRow.turn`).
*One cut* (`mixed_step`).  After a walk through the part the robot pays at most `2 lam ω`, and the cut may count only `ω`.
* *Light part*, `L ≤ (397/200 - lam) ω`: if a link at the first port is at most `(lam + 1/200) ω`, a round trip and this link are cheap enough.  Otherwise the cut counts more than `(lam + 1/200) ω`, or the robot takes
  its least link.
* *Long part*, `49 W ≥ 50 (200 lam - 199) ω`: the gain `49 W / 5000` on the walk through the part pays for the dearest link.  For `lam = 1` this is `W ≥ 50/49 ω`.  A part with two or more equal cuts has it whenever
  the next cut starts below `49/25` of their lower ends, so the round trip that fails below `19/25` is never needed there.

*Offline* (`MixedLayout.off`).  A cut counts at most `min H (2 ω)`: its links are given the lower end `ω` and are capped, and `GrowthLayout.off` applies to these weights.

## Status

| source | Lean | status |
|---|---|---|
| (none) a row of parts with mixed cuts, online | `MixedRow.onward`, `MixedRow.rails`, `MixedRow.turn`, `MixedRow.join` | PROVED (hypotheses: `MixedRow`, that is links, intervals, plans for the parts, each part light or long; for `turn` equal lower ends and `FirstCap`; for `join` `MixedLoop`) |
| (none) the same, offline | `MixedLayout.off` | PROVED (hypotheses: `MixedLayout`, the same bound for the parts, their bounds read only links inside them) |
| (none) both halves for nested rows | `MixedPart.main`, `MixedChain.plan` | PROVED (hypothesis: `MixedPart`; for the plan also lower ends `≥ 0`) |
| (none) ratio at most `2 - 1/10000` on nested rows with mixed cuts | `mixedRule_nested` | PROVED (hypothesis: `MixedNested`) |
| (none) the same on trees of blocks | `mixedRule_tree` | PROVED (hypotheses: a layout `BranchTree` whose blocks are `MixedBlock`) |
| (none) item (1), different lower ends; the instances exist, with `ϑ = 2` and at least `n + 2` nodes | `mixedCuts_levels` | PROVED (hypotheses: `k ≥ 1`, `1 ≤ lam ≤ 397/200`, `MixedSteps`, `MixedLevels`) |
| (none) the factor `3/2` | `mixedCuts_spread`, `mixedCuts_spread_long` | PROVED (hypotheses: `MixedLevels` with the named `o`; `k ≥ 1`, or `k ≥ 155`) |
| (none) item (1), cuts from `201/400` of the upper ends beside them on; the instances exist | `mixedCuts_slow` | PROVED (hypotheses: `k ≥ 1`, `o 0 ≥ 38/25`, `o (n + 1) ≥ 201/200 o n`, `MixedLevels` with `lam = 1`) |
| (none) such levels exist at every depth, with lower ends `o n` and `lam o n` in one cut | `mixedLevels_differ` | PROVED (hypotheses: `k ≥ 1`, `lam ≥ 1`) |
| (none) item (3): no family of these instances proves row E2 at `ϑ = 2` | `mixedCuts_no_family` | PROVED (no hypothesis but the lower bound itself) |
| (none) item (2): cuts with missing links between parts that are not single nodes | none | NOT STATED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* Parts of middle weight, neither light nor long: `(397/200 - lam) ω < L` and `49 W < 50 (200 lam - 199) ω`.  For `lam = 3/2` and parts with the round trip on two rails these are the parts with
  about `0.12 ω < W < 103 ω`.  There the least link may be at the port where the robot entered and all links at the other port cost `2 lam ω`; neither the gain in the parts nor the offline bound here pays for this.
* Different lower ends beside dear links of depth `0` (the constructor `level` of `FirstPart` still needs one lower end), and first cuts below `38/25` in `mixedCuts_slow`.
* Cuts that start below `201/200` of the lower ends beside them.  Cuts with missing links.  `s` or `t` inside a part.
* `ϑ > 2` is not excluded by `MixedTree` itself: `MixedBlock` includes a single link, whose interval may have `hi/lo > 2`.  What is not proved is a bound below `min(ϑ, 2)` for `ϑ > 2` that depends on `ϑ`; the bound proved here is `2 - 1/10000` for all instances of `MixedTree`.  For `ϑ < 2 - 1/10000` the bound says nothing new.  The best ratio on these instances.  Other graphs.  Randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesMixedCuts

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

/-! ## Rows with mixed cuts, online -/

section Online

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ}
  {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A W L : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {ω lam : ℕ → ℝ} {H : ℝ} {i : ℕ} {a a' b b' : V} {w : Sym2 V → ℝ}

/-- **The online half of a part**, as `GrowthRun`, but a round trip through the part may cost any number `L` more than `2 Z - A / 5000` (there it is `4801/5000 W`). -/
structure MixedRun (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) (A W L : ℝ) (Z : (Sym2 V → ℝ) → ℝ) : Prop where
  memp : p ∈ S
  memq : q ∈ S
  posA : 0 ≤ A
  posW : 0 ≤ W
  posL : 0 ≤ L
  thru : GrowthPlan G B (GrowthOk G B lo hi) p q S (growthThru A W Z)
  back : GrowthPlan G B (GrowthOk G B lo hi) q p S (growthThru A W Z)
  loop : GrowthPlan G B (GrowthOk G B lo hi) p p S fun w => 2 * Z w - A / 5000 + L
  pool : GrowthPlan G B (GrowthOk G B lo hi) q q S fun w => 2 * Z w - A / 5000 + L

omit [DecidableEq V] in
theorem mixed_of_run {S : Finset V} {p q : V} {A W : ℝ} {Z : (Sym2 V → ℝ) → ℝ} (h : GrowthRun G B lo hi S p q A W Z) : MixedRun G B lo hi S p q A W (4801 / 5000 * W) Z :=
  ⟨h.memp, h.memq, h.posA, h.posW, mul_nonneg (by norm_num) h.posW, h.thru, h.back, h.loop, h.pool⟩

/-- What a cut counts at most offline: the cap `H` of the row, and twice the least lower end in the cut. -/
noncomputable def mixedCap (H : ℝ) (ω : ℕ → ℝ) (i : ℕ) : ℝ := min H (2 * ω i)

/-- **A part beside a cut** whose lower ends lie between `ω` and `lam ω`, in a row with cap `H`.  Either the part is *light*, a round trip through it costs little against `ω`; then the cap must be a
little above `lam ω`.  Or it is *long*: its cuts weigh so much that the gain on the walk through it pays for the dearest link of the cut; then the cap `ω` is enough. -/
def MixedSide (lam ω H W L : ℝ) : Prop :=
  (L ≤ (397 / 200 - lam) * ω ∧ (lam + 1 / 200) * ω ≤ H) ∨ (50 * (200 * lam - 199) * ω ≤ 49 * W ∧ ω ≤ H)

/-- **A row with mixed cuts**: the links of cut `i` have lower ends from `ω i` on and upper ends up to `2 lam i ω i`; the parts on both sides of a cut are light or long. -/
structure MixedRow (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (A W L : ℕ → ℝ)
    (Z : ℕ → (Sym2 V → ℝ) → ℝ) (ω lam : ℕ → ℝ) (H : ℝ) : Prop where
  run : ∀ i ≤ N, MixedRun G B lo hi (S i) (p i) (q i) (A i) (W i) (L i) (Z i)
  sub : ∀ i ≤ N, S i ⊆ B
  first : p 0 = q 0
  last : p N = q N
  pos : ∀ i < N, 0 < ω i
  one : ∀ i < N, 1 ≤ lam i
  cut : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y ∧ ω i ≤ lo s(x, y) ∧ hi s(x, y) ≤ 2 * lam i * ω i
  side : ∀ i < N, MixedSide (lam i) (ω i) H (W i) (L i) ∧ MixedSide (lam i) (ω i) H (W (i + 1)) (L (i + 1))

theorem mixed_side_cap {lam ω H W L : ℝ} (h : MixedSide lam ω H W L) (h0 : 0 < ω) (h1 : 1 ≤ lam) : ω ≤ H := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · nlinarith
  · exact h

omit [DecidableEq V] in
theorem MixedRow.link (R : MixedRow G B lo hi N S p q A W L Z ω lam H) (hi' : i < N) {x y : V} (hx : x = p i ∨ x = q i) (hy : y = p (i + 1) ∨ y = q (i + 1)) :
    BranchLink G B x y := by
  refine ⟨(R.cut i hi' x y hx hy).1, R.sub i hi'.le ?_, R.sub (i + 1) hi' ?_⟩
  · rcases hx with rfl | rfl
    exacts [(R.run i hi'.le).memp, (R.run i hi'.le).memq]
  · rcases hy with rfl | rfl
    exacts [(R.run _ hi').memp, (R.run _ hi').memq]

omit [DecidableEq V] in
theorem MixedRow.range (R : MixedRow G B lo hi N S p q A W L Z ω lam H) (hi' : i < N) (hw : GrowthOk G B lo hi w) {x y : V} (hx : x = p i ∨ x = q i)
    (hy : y = p (i + 1) ∨ y = q (i + 1)) : ω i ≤ w s(x, y) ∧ w s(x, y) ≤ 2 * lam i * ω i := by
  obtain ⟨-, h1, h2⟩ := R.cut i hi' x y hx hy
  have := hw x y (R.link hi' hx hy)
  exact ⟨h1.trans this.1, this.2.trans h2⟩

omit [DecidableEq V] in
theorem MixedRow.mem (R : MixedRow G B lo hi N S p q A W L Z ω lam H) (hi' : i ≤ N) (h : a = p i ∨ a = q i) : a ∈ B := by
  refine R.sub i hi' ?_
  rcases h with rfl | rfl
  exacts [(R.run i hi').memp, (R.run i hi').memq]

omit [DecidableEq V] in
theorem MixedRow.walk (R : MixedRow G B lo hi N S p q A W L Z ω lam H) (hi' : i ≤ N) (h : GrowthPair p q i a a') :
    GrowthPlan G B (GrowthOk G B lo hi) a a' (S i) (growthThru (A i) (W i) (Z i)) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [(R.run i hi').thru, (R.run i hi').back]

omit [DecidableEq V] in
theorem MixedRow.round (R : MixedRow G B lo hi N S p q A W L Z ω lam H) (hi' : i ≤ N) (h : GrowthPair p q i a a') :
    GrowthPlan G B (GrowthOk G B lo hi) a a (S i) fun w => 2 * Z i w - A i / 5000 + L i := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [(R.run i hi').loop, (R.run i hi').pool]

omit [DecidableEq V] in
theorem MixedRow.pair_last (R : MixedRow G B lo hi N S p q A W L Z ω lam H) (h : GrowthPair p q N a a') : a = p N ∧ a' = p N := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨rfl, R.last.symm⟩, ⟨R.last.symm, rfl⟩]

omit [DecidableEq V] in
/-- What a capped cut counts. -/
theorem MixedRow.spec (R : MixedRow G B lo hi N S p q A W L Z ω lam H) (hi' : i < N) (hw : GrowthOk G B lo hi w) :
    ω i ≤ growthCut p q i w ∧ ω i ≤ firstCut (mixedCap H ω i) p q i w ∧
      (firstCut (mixedCap H ω i) p q i w = growthCut p q i w ∨ firstCut (mixedCap H ω i) p q i w = H ∨ firstCut (mixedCap H ω i) p q i w = 2 * ω i) := by
  have o0 := R.pos i hi'
  have z0 : ω i ≤ growthCut p q i w := by
    rcases growthCut_cases (p := p) (q := q) (i := i) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) w with h1 | h1 | h1 | h1 <;> rw [h1] <;>
      exact (R.range hi' hw (by simp) (by simp)).1
  have hH := mixed_side_cap (R.side i hi').1 o0 (R.one i hi')
  unfold firstCut mixedCap
  refine ⟨z0, le_min z0 (le_min hH (by linarith)), ?_⟩
  rcases min_choice (growthCut p q i w) (min H (2 * ω i)) with h | h
  · exact Or.inl h
  · rcases min_choice H (2 * ω i) with h' | h'
    · exact Or.inr (Or.inl (h.trans h'))
    · exact Or.inr (Or.inr (h.trans h'))

/-- **One cut after a walk through the part before it.**  `x` is the best link seen at the first port, `f` the one taken at the other port, `z` the least link of the cut, `y` what the cut counts. -/
theorem mixed_step {lam ω H W L f x y z : ℝ} (h0 : 0 < ω) (hW : 0 ≤ W) (hL : 0 ≤ L) (hS : MixedSide lam ω H W L) (f2 : f ≤ 2 * lam * ω) (hz : x ≤ z ∨ f ≤ z)
    (z0 : ω ≤ z) (y0 : ω ≤ y) (hy : y = z ∨ y = H ∨ y = 2 * ω) (hx : ¬ (L ≤ (397 / 200 - lam) * ω ∧ x ≤ (lam + 1 / 200) * ω)) : f ≤ 2 * y - ω / 100 + 49 * W / 5000 := by
  rcases hS with ⟨s1, s2⟩ | ⟨s1, -⟩
  · have hx : (lam + 1 / 200) * ω < x := by by_contra h; exact hx ⟨s1, not_lt.1 h⟩
    rcases hy with rfl | rfl | rfl
    · rcases hz with h | h <;> linarith
    · linarith
    · linarith
  · linarith

/-- **From end to end.**  If the part is light and a link at its first port is cheap, the robot makes a round trip through the part and takes that link; otherwise it goes through the part and takes the
best link at the other port.  A round trip through a long part is never needed. -/
theorem MixedRow.onward (R : MixedRow G B lo hi N S p q A W L Z ω lam H) : ∀ d i, i + d = N → ∀ a a', GrowthPair p q i a a' →
    GrowthPlan G B (GrowthOk G B lo hi) a (p N) ((Finset.Icc i N).biUnion S) fun w =>
      ∑ j ∈ Finset.Ico i N, (2 * Z j w + 2 * firstCut (mixedCap H ω j) p q j w - A j / 5000 - ω j / 100) + (2 * Z N w - A N / 5000)
  | 0, i, hd, a, a', h => by
    obtain rfl : i = N := by omega
    obtain ⟨rfl, rfl⟩ := R.pair_last h
    refine (R.walk le_rfl h).mono (fun _ h => h) (by simp) fun w _ => ?_
    have := (R.run i le_rfl).posW
    simp only [growthThru, Finset.Ico_self, Finset.sum_empty]
    linarith
  | d + 1, i, hd, a, a', h => by
    have hN : i < N := by omega
    refine growth_look (R.mem hN.le h.left) fun ν => ?_
    obtain ⟨b, b', hb, hbb⟩ := growth_pick p q (i + 1) a ν
    by_cases hc : L i ≤ (397 / 200 - lam i) * ω i ∧ ν s(a, b) ≤ (lam i + 1 / 200) * ω i
    · refine ((R.round hN.le h).mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := (Finset.Icc (i + 1) N).biUnion S) (fun _ => ?_) fun v hv => growth_cover hN S hv
      refine growth_cross (R.link hN h.left hb.left) fun _ => ?_
      refine (R.onward d (i + 1) (by omega) b b' hb).mono (fun _ h => h.1.1.1) subset_rfl fun w hw => ?_
      obtain ⟨⟨⟨hw, hν⟩, -⟩, -⟩ := hw
      rw [Finset.sum_eq_sum_Ico_succ_bot hN, hν s(a, b) (Sym2.mem_mk_left a b)]
      have z0 := (R.spec hN hw).2.1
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
      obtain ⟨z0, y0, hy⟩ := R.spec hN hw
      have hz : w s(a, b) ≤ growthCut p q i w ∨ w s(a', e) ≤ growthCut p q i w := by
        rcases growthCut_cases h hb w with h1 | h1 | h1 | h1
        · exact Or.inl h1.ge
        · exact Or.inl (h1 ▸ hbb)
        all_goals
          right; rw [h1]
          rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact le_rfl | exact hee
      have key := mixed_step (R.pos i hN) (R.run i hN.le).posW (R.run i hN.le).posL (R.side i hN).1 (R.range hN hw h.right he.left).2 hz z0 y0 hy hc
      simp only [growthThru]
      linarith

/-- **Forward and back on two rails**: forward over the links alone, and through every part on the way back.  This works for all lower ends in the cuts. -/
theorem MixedRow.rails (R : MixedRow G B lo hi N S p q A W L Z ω lam H) : ∀ d i, i + d = N → ∀ a a', GrowthPair p q i a a' →
    GrowthPlan G B (GrowthOk G B lo hi) a a ((Finset.Icc i N).biUnion S) fun w =>
      ∑ j ∈ Finset.Ico i N, (growthThru (A j) (W j) (Z j) w + 4 * lam j * ω j) + growthThru (A N) (W N) (Z N) w
  | 0, i, hd, a, a', h => by
    obtain rfl : i = N := by omega
    obtain ⟨rfl, rfl⟩ := R.pair_last h
    exact (R.walk le_rfl h).mono (fun _ h => h) (by simp) fun w _ => by simp
  | d + 1, i, hd, a, a', h => by
    have hN : i < N := by omega
    have h' : GrowthPair p q i a' a := h.symm.imp And.symm And.symm
    refine growth_cross (R.link hN h.left (Or.inl rfl)) fun _ => ?_
    refine ((R.rails d (i + 1) (by omega) (p (i + 1)) (q (i + 1)) (Or.inl ⟨rfl, rfl⟩)).mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := S i) (fun _ => ?_)
      fun v hv => (growth_cover hN S hv).symm
    refine growth_cross (R.link hN h.right (Or.inl rfl)).symm fun _ => ?_
    refine (R.walk hN.le h').mono (fun _ h => h.1.1.1) subset_rfl fun w hw => ?_
    have f1 := (R.range hN hw.1.1.1 h.left (Or.inl rfl)).2
    have f2 := (R.range hN hw.1.1.1 h.right (Or.inl rfl)).2
    rw [Finset.sum_eq_sum_Ico_succ_bot hN, Sym2.eq_swap (a := p (i + 1))]
    linarith

/-- The offline bound of a row in which cut `j` counts at most `C j`.  `firstLow` is the case of one cap. -/
noncomputable def mixedLow (N : ℕ) (p q : ℕ → V) (C : ℕ → ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (w : Sym2 V → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), Z j w + ∑ j ∈ Finset.range N, firstCut (C j) p q j w

/-- **When a round trip through the row costs at most `L'` more than `2 Z - A / 5000`**: on two rails this holds for `∑ (4 lam - 199/100) ω`.  If all lower ends in a cut are equal and the cap is
`38/25 ω` or an upper end, the round trip of `EstimatesFirstLinks` gives `4801/5000 ∑ ω`. -/
def MixedLoop (lo hi : Sym2 V → ℝ) (N : ℕ) (p q : ℕ → V) (ω lam : ℕ → ℝ) (H L' : ℝ) : Prop :=
  ∑ j ∈ Finset.range N, (4 * lam j - 199 / 100) * ω j ≤ L' ∨ (4801 / 5000 * ∑ j ∈ Finset.range N, ω j ≤ L' ∧
    (∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → lo s(x, y) = ω i ∧ hi s(x, y) ≤ 2 * ω i) ∧ FirstCap hi N p q ω H)

/-- From the first node of a row to the last one. -/
theorem MixedRow.total (R : MixedRow G B lo hi N S p q A W L Z ω lam H) : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p N) (growthNodes N S)
    (growthThru (growthAll N A ω) (∑ j ∈ Finset.range N, ω j) (mixedLow N p q (mixedCap H ω) Z)) := by
  refine (R.onward N 0 (by omega) _ _ (Or.inl ⟨rfl, rfl⟩)).mono (fun _ h => h) (growth_nodes_Icc N S).le fun w _ => le_of_eq ?_
  simp only [growthThru, growthAll, mixedLow, ← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  ring

/-- A round trip on two rails. -/
theorem MixedRow.circle (R : MixedRow G B lo hi N S p q A W L Z ω lam H) : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S)
    fun w => 2 * mixedLow N p q (mixedCap H ω) Z w - growthAll N A ω / 5000 + ∑ j ∈ Finset.range N, (4 * lam j - 199 / 100) * ω j := by
  refine (R.rails N 0 (by omega) (p 0) (q 0) (Or.inl ⟨rfl, rfl⟩)).mono (fun _ h => h) (growth_nodes_Icc N S).le fun w hw => ?_
  have k : ∀ j ∈ Finset.range N, growthThru (A j) (W j) (Z j) w + 4 * lam j * ω j ≤
      2 * Z j w - A j / 5000 + (2 * firstCut (mixedCap H ω j) p q j w - ω j / 5000 + (4 * lam j - 199 / 100) * ω j) := fun j hj => by
    have hj := Finset.mem_range.1 hj
    have h1 := (R.run j hj.le).posW
    have h2 := (R.spec hj hw).2.1
    have h3 := R.pos j hj
    simp only [growthThru]
    linarith
  have k := Finset.sum_le_sum k
  have w1 := (R.run N le_rfl).posW
  rw [← Finset.range_eq_Ico]
  refine (add_le_add_left k _).trans ?_
  simp only [growthThru, growthAll, mixedLow, Finset.sum_range_succ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  linarith

/-- **The round trip of `EstimatesFirstLinks` for parts with any `L`.**  `firstLinks_turn` uses only the walks through the parts, so the parts may be given a larger `W` with a larger `Z`. -/
theorem MixedRow.turn (R : MixedRow G B lo hi N S p q A W L Z ω lam H)
    (h1 : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → lo s(x, y) = ω i ∧ hi s(x, y) ≤ 2 * ω i) (hC : FirstCap hi N p q ω H) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S)
      fun w => 2 * mixedLow N p q (mixedCap H ω) Z w - growthAll N A ω / 5000 + 4801 / 5000 * ∑ j ∈ Finset.range N, ω j := by
  have R' : GrowthRow G B lo hi N S p q A (fun j => W j + 2 * L j) (fun j w => Z j w + 49 * L j / 5000) ω := by
    refine ⟨fun i hi => ?_, R.sub, R.first, R.last, R.pos, fun i hi x y hx hy => ⟨(R.cut i hi x y hx hy).1, h1 i hi x y hx hy⟩⟩
    have r := R.run i hi
    have l0 := r.posL
    have w0 := r.posW
    have t : ∀ w, growthThru (A i) (W i) (Z i) w ≤ growthThru (A i) (W i + 2 * L i) (fun w => Z i w + 49 * L i / 5000) w := fun w => by
      simp only [growthThru]; linarith
    have l : ∀ w, 2 * Z i w - A i / 5000 + L i ≤ growthLoop (A i) (W i + 2 * L i) (fun w => Z i w + 49 * L i / 5000) w := fun w => by
      simp only [growthLoop]; linarith
    exact ⟨r.memp, r.memq, r.posA, by linarith, r.thru.mono (fun _ h => h) subset_rfl fun w _ => t w, r.back.mono (fun _ h => h) subset_rfl fun w _ => t w,
      r.loop.mono (fun _ h => h) subset_rfl fun w _ => l w, r.pool.mono (fun _ h => h) subset_rfl fun w _ => l w⟩
  have hB : p 0 ∈ B := R.mem (Nat.zero_le _) (Or.inl rfl)
  have st : ∀ Kn : (Sym2 V → ℝ) → Prop, GrowthPlan G B Kn (p 0) (p 0) ∅ fun _ => 0 := fun Kn => growth_stay hB (by simp) fun _ _ => le_rfl
  have st' : ∀ Kn : (Sym2 V → ℝ) → Prop, GrowthPlan G B Kn (q 0) (p 0) ∅ fun _ => 0 := fun Kn => by rw [← R.first]; exact st Kn
  refine growth_look hB fun ν => ?_
  refine (firstLinks_turn R' hC N 0 (by omega) (p 0) (q 0) (Or.inl ⟨rfl, rfl⟩) _ ν (fun w hw => hw) ∅ (fun _ => 0) 0 0 0
    ⟨_, _, _, st _, st' _, st _, fun w _ => by norm_num⟩).mono (fun _ h => h) (by rw [Finset.empty_union]; exact (growth_nodes_Icc N S).le) fun w hw => ?_
  have k : ∀ j ∈ Finset.range N, growthThru (A j) (W j + 2 * L j) (fun w => Z j w + 49 * L j / 5000) w + 2 * firstCut H p q j w + 24 / 25 * ω j ≤
      2 * Z j w - A j / 5000 + (2 * firstCut (mixedCap H ω j) p q j w - ω j / 5000 + 4801 / 5000 * ω j) := fun j hj => by
    have hj := Finset.mem_range.1 hj
    have w0 := (R.run j hj.le).posW
    have e : firstCut (mixedCap H ω j) p q j w = firstCut H p q j w := by
      have z2 := (growthCut_le p q (Or.inl rfl) (Or.inl rfl) w).trans (R'.range hj hw.1 (Or.inl rfl) (Or.inl rfl)).2
      unfold firstCut mixedCap
      rw [min_comm H, ← min_assoc, min_eq_left z2]
    rw [e]; simp only [growthThru]; linarith
  have k := Finset.sum_le_sum k
  have w1 := (R.run N le_rfl).posW
  rw [← Finset.range_eq_Ico]
  refine (add_le_add_left (add_le_add_right k _) _).trans ?_
  simp only [growthThru, growthAll, mixedLow, Finset.sum_range_succ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  linarith

theorem MixedRow.spin (R : MixedRow G B lo hi N S p q A W L Z ω lam H) {L' : ℝ} (hL : MixedLoop lo hi N p q ω lam H L') : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S)
    fun w => 2 * mixedLow N p q (mixedCap H ω) Z w - growthAll N A ω / 5000 + L' := by
  rcases hL with h | ⟨h, h1, h2⟩
  · exact R.circle.mono (fun _ h => h) subset_rfl fun w _ => by linarith
  · exact (R.turn h1 h2).mono (fun _ h => h) subset_rfl fun w _ => by linarith

omit [DecidableEq V] in
/-- **The row read from the other end.** -/
theorem MixedRow.rev (R : MixedRow G B lo hi N S p q A W L Z ω lam H) : MixedRow G B lo hi N (fun j => S (N - j)) (fun j => q (N - j)) (fun j => p (N - j))
    (fun j => A (N - j)) (fun j => W (N - j)) (fun j => L (N - j)) (fun j => Z (N - j)) (fun j => ω (N - 1 - j)) (fun j => lam (N - 1 - j)) H where
  run i _ := by
    have h := R.run (N - i) (Nat.sub_le _ _)
    exact ⟨h.memq, h.memp, h.posA, h.posW, h.posL, h.back, h.thru, h.pool, h.loop⟩
  sub i _ := R.sub _ (Nat.sub_le _ _)
  first := by simpa using R.last.symm
  last := by simpa using R.first.symm
  pos i hi := R.pos _ (by omega)
  one i hi := R.one _ (by omega)
  cut i hi x y hx hy := by
    have e1 : N - i = N - 1 - i + 1 := by omega
    have e2 : N - (i + 1) = N - 1 - i := by omega
    simp only [e1, e2] at hx hy
    have := R.cut (N - 1 - i) (by omega) y x hy.symm hx.symm
    rw [Sym2.eq_swap (a := x)]
    exact ⟨this.1.symm, this.2⟩
  side i hi := by
    have e1 : N - i = N - 1 - i + 1 := by omega
    have e2 : N - (i + 1) = N - 1 - i := by omega
    simp only [e1, e2]
    exact (R.side (N - 1 - i) (by omega)).symm

omit [DecidableEq V] in
theorem MixedLoop.rev {L' : ℝ} (h : MixedLoop lo hi N p q ω lam H L') :
    MixedLoop lo hi N (fun j => q (N - j)) (fun j => p (N - j)) (fun j => ω (N - 1 - j)) (fun j => lam (N - 1 - j)) H L' := by
  rcases h with h | ⟨h, h1, h2⟩
  · exact Or.inl ((Finset.sum_range_reflect (fun j => (4 * lam j - 199 / 100) * ω j) N).le.trans h)
  · refine Or.inr ⟨by rwa [Finset.sum_range_reflect ω N], fun i hi x y hx hy => ?_, h2.rev⟩
    have e1 : N - i = N - 1 - i + 1 := by omega
    have e2 : N - (i + 1) = N - 1 - i := by omega
    simp only [e1, e2] at hx hy
    rw [Sym2.eq_swap (a := x)]
    exact h1 (N - 1 - i) (by omega) y x hy.symm hx.symm

omit [DecidableEq V] in
theorem mixed_low_rev (H : ℝ) (ω : ℕ → ℝ) : mixedLow N (fun j => q (N - j)) (fun j => p (N - j)) (mixedCap H fun j => ω (N - 1 - j)) (fun j => Z (N - j)) = mixedLow N p q (mixedCap H ω) Z := by
  funext w
  rw [mixedLow, mixedLow, growth_sum_rev N fun j => Z j w, ← Finset.sum_range_reflect (fun j => firstCut (mixedCap H ω j) p q j w) N]
  exact congrArg _ (Finset.sum_congr rfl fun j hj => by rw [firstCut, firstCut, growthCut_rev p q (Finset.mem_range.1 hj) w]; rfl)

/-- **A row of parts with mixed cuts is a part**, online. -/
theorem MixedRow.join (R : MixedRow G B lo hi N S p q A W L Z ω lam H) {L' : ℝ} (hL : MixedLoop lo hi N p q ω lam H L') :
    MixedRun G B lo hi (growthNodes N S) (p 0) (p N) (growthAll N A ω) (∑ j ∈ Finset.range N, ω j) L' (mixedLow N p q (mixedCap H ω) Z) := by
  have o0 : 0 ≤ ∑ j ∈ Finset.range N, ω j := Finset.sum_nonneg fun j hj => (R.pos j (Finset.mem_range.1 hj)).le
  have mem : ∀ i ≤ N, p i ∈ growthNodes N S := fun i hi => Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (by omega), (R.run i hi).memp⟩
  have l0 : 0 ≤ L' := by
    rcases hL with h | ⟨h, -⟩
    · refine (Finset.sum_nonneg fun j hj => ?_).trans h
      have hj := Finset.mem_range.1 hj
      exact mul_nonneg (by linarith [R.one j hj]) (R.pos j hj).le
    · exact (by positivity : (0 : ℝ) ≤ 4801 / 5000 * ∑ j ∈ Finset.range N, ω j).trans h
  have t := R.rev.total
  have c := R.rev.spin hL.rev
  have e2 : ∑ j ∈ Finset.range N, ω (N - 1 - j) = ∑ j ∈ Finset.range N, ω j := Finset.sum_range_reflect ω N
  simp only [firstLinks_nodes_rev, e2, firstLinks_all_rev, mixed_low_rev, Nat.sub_zero, Nat.sub_self, ← R.first, ← R.last] at t c
  exact ⟨mem 0 (Nat.zero_le _), mem N le_rfl, add_nonneg (Finset.sum_nonneg fun j hj => (R.run j (by have := Finset.mem_range.1 hj; omega)).posA) o0, o0, l0, R.total, t, R.spin hL, c⟩

end Online

/-! ## Rows with mixed cuts, offline -/

section Offline

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ}
  {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A W L H : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {ω lam : ℕ → ℝ} {H' L' : ℝ}

/-- **The layout of a row with mixed cuts.**  `H i` is a lower bound for the links into part `i` from outside, `H'` for those into the row, `L'` what a round trip through the row costs more.
For equal lower ends (`lam = 1`) and long parts the cap `H'` may be as low as `ω`, so the next cuts may start there. -/
structure MixedLayout (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (W L H ω lam : ℕ → ℝ) (H' L' : ℝ) : Prop where
  some : 0 < N
  first : p 0 = q 0
  last : p N = q N
  pos : ∀ i < N, 0 < ω i
  one : ∀ i < N, 1 ≤ lam i
  cut : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y ∧ ω i ≤ lo s(x, y) ∧ hi s(x, y) ≤ 2 * lam i * ω i
  apart : ∀ i ≤ N, ∀ j ≤ N, i ≠ j → Disjoint (S i) (S j)
  only : ∀ i j, i < j → j ≤ N → ∀ x ∈ S i, ∀ y ∈ S j, G.Adj x y → j = i + 1 ∧ (x = p i ∨ x = q i) ∧ (y = p j ∨ y = q j)
  heavy : ∀ i < N, H i ≤ ω i ∧ H (i + 1) ≤ ω i
  side : ∀ i < N, MixedSide (lam i) (ω i) H' (W i) (L i) ∧ MixedSide (lam i) (ω i) H' (W (i + 1)) (L (i + 1))
  loop : MixedLoop lo hi N p q ω lam H' L'

/-- `Z` reads only the weights of links of `G` inside `S`. -/
def MixedLocal (G : SimpleGraph V) (S : Finset V) (Z : (Sym2 V → ℝ) → ℝ) : Prop :=
  ∀ w w' : Sym2 V → ℝ, (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → w s(a, b) = w' s(a, b)) → Z w = Z w'

theorem mixed_low_local {C : ℕ → ℝ} (hc : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y) (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i)
    (hZ : ∀ i ≤ N, MixedLocal G (S i) (Z i)) : MixedLocal G (growthNodes N S) (mixedLow N p q C Z) := by
  intro w w' h
  have port : ∀ {i x}, i ≤ N → (x = p i ∨ x = q i) → x ∈ growthNodes N S := fun hi hx => growth_sub hi S (by
    rcases hx with rfl | rfl
    exacts [(hm _ hi).1, (hm _ hi).2])
  unfold mixedLow
  refine congrArg₂ _ (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i hi => ?_)
  · have hi : i ≤ N := by have := Finset.mem_range.1 hi; omega
    exact hZ i hi w w' fun a ha b hb hab => h a (growth_sub hi S ha) b (growth_sub hi S hb) hab
  · have hi := Finset.mem_range.1 hi
    exact firstLinks_cut_congr _ fun x y hx hy => h x (port hi.le hx) y (port hi hy) (hc i hi x y hx hy)

theorem mixed_first_local {S : Finset V} {p q : V} {A W H : ℝ} {Z : (Sym2 V → ℝ) → ℝ} (h : FirstPart G lo hi S p q A W H Z) : MixedLocal G S Z := by
  induction h with
  | node v => exact fun _ _ _ => rfl
  | @row N S p q A W H Z ω H' L h ih =>
    exact mixed_low_local (C := fun _ => H') (fun i hi x y hx hy => (L.base.cut i hi x y hx hy).1)
      (fun i hi => by have := ((h i hi).main (B := S i) subset_rfl).1; exact ⟨this.memp, this.memq⟩) ih
  | @level N p q ℓ ω H' L D =>
    refine mixed_low_local (C := fun _ => H') (fun i hi x y hx hy => (L.base.cut i hi x y hx hy).1) (fun i _ => by simp [firstPair]) fun i _ w w' h => ?_
    unfold firstLink
    by_cases hi : 0 < i ∧ i < N
    · rw [ite_eq_left hi, ite_eq_left hi, h _ (by simp [firstPair]) _ (by simp [firstPair]) (D.link i hi.1 hi.2).1]
    · rw [ite_eq_right hi, ite_eq_right hi]

/-- Weights read by position: `h` for a node and itself, `g` inside a part, and `c i` of the weight between part `i` and a later one. -/
noncomputable def mixedAt (ρ : V → ℕ) (h : ℝ) (g : Sym2 V → ℝ) (c : ℕ → ℝ → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => if x = y then h else if ρ x = ρ y then g s(x, y) else c (min (ρ x) (ρ y)) (g s(x, y)), fun x y => by
    by_cases e : x = y
    · subst e; rfl
    · beta_reduce
      rw [ite_eq_right e, ite_eq_right (Ne.symm e), Sym2.eq_swap (a := x), min_comm (ρ x)]
      by_cases e' : ρ x = ρ y
      · rw [ite_eq_left e', ite_eq_left e'.symm]
      · rw [ite_eq_right e', ite_eq_right (Ne.symm e')]⟩

theorem mixedAt_self (ρ : V → ℕ) (h : ℝ) (g : Sym2 V → ℝ) (c : ℕ → ℝ → ℝ) (x : V) : mixedAt ρ h g c s(x, x) = h := by
  show (if x = x then h else _) = h
  exact ite_eq_left rfl

theorem mixedAt_in {ρ : V → ℕ} (h : ℝ) (g : Sym2 V → ℝ) (c : ℕ → ℝ → ℝ) {x y : V} (e : x ≠ y) (e' : ρ x = ρ y) : mixedAt ρ h g c s(x, y) = g s(x, y) := by
  show (if x = y then h else if ρ x = ρ y then g s(x, y) else c (min (ρ x) (ρ y)) (g s(x, y))) = _
  rw [ite_eq_right e, ite_eq_left e']

theorem mixedAt_cut {ρ : V → ℕ} (h : ℝ) (g : Sym2 V → ℝ) (c : ℕ → ℝ → ℝ) {x y : V} {i : ℕ} (e : ρ x = i) (e' : ρ y = i + 1) : mixedAt ρ h g c s(x, y) = c i (g s(x, y)) := by
  show (if x = y then h else if ρ x = ρ y then g s(x, y) else c (min (ρ x) (ρ y)) (g s(x, y))) = _
  rw [ite_eq_right (fun k => by rw [k] at e; omega), ite_eq_right (by omega), e, e', min_eq_left (Nat.le_succ i)]

/-- **A row of parts with mixed cuts is a part**, offline.  The links of cut `i` are given the lower end `ω i` and capped at `min H' (2 ω i)`; then `GrowthLayout.off` applies.
Entries into the row from outside are moved to pairs `s(v, v)`, which are no links, with weight `H'`. -/
theorem MixedLayout.off (X : MixedLayout G lo hi N S p q W L H ω lam H' L') (hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i)
    (h : ∀ i ≤ N, GrowthOff G (S i) lo hi (S i) (p i) (q i) (H i) (Z i)) (hZ : ∀ i ≤ N, MixedLocal G (S i) (Z i)) :
    GrowthOff G (growthNodes N S) lo hi (growthNodes N S) (p 0) (p N) H' (mixedLow N p q (mixedCap H' ω) Z) := by
  classical
  intro w hw r u f hr hf hmin hu
  obtain ⟨ρ, hρ⟩ : ∃ ρ : V → ℕ, ∀ i ≤ N, ∀ v ∈ S i, ρ v = i := by
    have key : ∀ v, ∃ j, ∀ i ≤ N, v ∈ S i → j = i := fun v => by
      by_cases hv : ∃ j ≤ N, v ∈ S j
      · obtain ⟨j, hj, hv⟩ := hv
        exact ⟨j, fun i hi hv' => by by_contra hne; exact Finset.disjoint_left.1 (X.apart j hj i hi hne) hv hv'⟩
      · exact ⟨0, fun i hi hv' => absurd ⟨i, hi, hv'⟩ hv⟩
    choose ρ hρ using key
    exact ⟨ρ, fun i hi v hv => hρ v i hi hv⟩
  have port : ∀ {i x}, i ≤ N → (x = p i ∨ x = q i) → x ∈ S i := fun hi hx => by
    rcases hx with rfl | rfl
    exacts [(hm _ hi).1, (hm _ hi).2]
  have capω : ∀ i < N, ω i ≤ mixedCap H' ω i := fun i hi => le_min (mixed_side_cap (X.side i hi).1 (X.pos i hi) (X.one i hi)) (by linarith [X.pos i hi])
  set lo₁ := mixedAt ρ H' lo fun i _ => ω i with hlo
  set hi₁ := mixedAt ρ H' hi fun i _ => mixedCap H' ω i with hhi
  set w₁ := mixedAt ρ H' w fun i z => min z (mixedCap H' ω i) with hw₁
  have inn : ∀ {i x y}, i ≤ N → x ∈ S i → y ∈ S i → G.Adj x y → ∀ g c, mixedAt ρ H' g c s(x, y) = g s(x, y) := fun hi hx hy hxy g c =>
    mixedAt_in H' g c hxy.ne ((hρ _ hi _ hx).trans (hρ _ hi _ hy).symm)
  have cut : ∀ {i x y}, i < N → (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → ∀ g c, mixedAt ρ H' g c s(x, y) = c i (g s(x, y)) := fun hi hx hy g c =>
    mixedAt_cut H' g c (hρ _ hi.le _ (port hi.le hx)) (hρ _ hi _ (port hi hy))
  have facts : ∀ a b, BranchLink G (growthNodes N S) a b → (lo₁ s(a, b) ≤ w₁ s(a, b) ∧ w₁ s(a, b) ≤ hi₁ s(a, b)) ∧ w₁ s(a, b) ≤ w s(a, b) := by
    have up : ∀ i j, i < j → j ≤ N → ∀ a ∈ S i, ∀ b ∈ S j, BranchLink G (growthNodes N S) a b →
        (lo₁ s(a, b) ≤ w₁ s(a, b) ∧ w₁ s(a, b) ≤ hi₁ s(a, b)) ∧ w₁ s(a, b) ≤ w s(a, b) := fun i j hij hj a ha b hb hab => by
      obtain ⟨rfl, ka, kb⟩ := X.only i j hij hj a ha b hb hab.1
      have hN : i < N := by omega
      rw [hlo, hhi, hw₁, cut hN ka kb, cut hN ka kb, cut hN ka kb]
      exact ⟨⟨le_min ((X.cut i hN a b ka kb).2.1.trans (hw a b hab).1) (capω i hN), min_le_right _ _⟩, min_le_left _ _⟩
    intro a b hab
    obtain ⟨i, hi, ha⟩ := Finset.mem_biUnion.1 hab.2.1
    obtain ⟨j, hj, hb⟩ := Finset.mem_biUnion.1 hab.2.2
    have hi : i ≤ N := by have := Finset.mem_range.1 hi; omega
    have hj : j ≤ N := by have := Finset.mem_range.1 hj; omega
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact up i j hij hj a ha b hb hab
    · rw [hlo, hhi, hw₁, inn hi ha hb hab.1, inn hi ha hb hab.1, inn hi ha hb hab.1]
      exact ⟨hw a b hab, le_rfl⟩
    · rw [Sym2.eq_swap]; exact up j i hij hi b hb a ha hab.symm
  have L₁ : GrowthLayout G lo₁ hi₁ N S p q H ω H' := ⟨X.some, X.first, X.last, X.pos, fun i hi x y hx hy => by
    rw [hlo, hhi, cut hi hx hy, cut hi hx hy]
    exact ⟨(X.cut i hi x y hx hy).1, rfl, min_le_right _ _, min_le_left _ _⟩, X.apart, X.only, X.heavy⟩
  have parts : ∀ i ≤ N, GrowthOff G (growthNodes N S) lo₁ hi₁ (S i) (p i) (q i) (H i) (Z i) := fun i hi w' hw' => h i hi w' fun a b hab => by
    have := hw' a b ⟨hab.1, growth_sub hi S hab.2.1, growth_sub hi S hab.2.2⟩
    rwa [hlo, hhi, inn hi hab.2.1 hab.2.2 hab.1, inn hi hab.2.1 hab.2.2 hab.1] at this
  let u' : V → V := fun v => if u v ∈ growthNodes N S ∧ G.Adj (u v) v ∧ r (u v) < r v then u v else v
  have key := L₁.off subset_rfl hm parts w₁ (fun a b hab => (facts a b hab).1) r u' f hr hf hmin fun v hv hne => by
    by_cases c : u v ∈ growthNodes N S ∧ G.Adj (u v) v ∧ r (u v) < r v
    · have e : u' v = u v := ite_eq_left c
      rw [e]; exact Or.inl c
    · have e : u' v = v := ite_eq_right c
      rw [e]; exact Or.inr ⟨((hu v hv hne).resolve_left c).1, (mixedAt_self ρ H' w _ v).ge⟩
  have low : growthLow N p q Z w₁ = mixedLow N p q (mixedCap H' ω) Z w := by
    have md : ∀ a b c : ℝ, min (min a b) c = min (min a c) (min b c) := fun a b c => inf_inf_distrib_right a b c
    unfold growthLow mixedLow
    refine congrArg₂ _ (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i hi => ?_)
    · have hi : i ≤ N := by have := Finset.mem_range.1 hi; omega
      exact hZ i hi _ _ fun a ha b hb hab => inn hi ha hb hab _ _
    · have hi := Finset.mem_range.1 hi
      unfold firstCut growthCut
      rw [hw₁, cut hi (Or.inl rfl) (Or.inl rfl), cut hi (Or.inl rfl) (Or.inr rfl), cut hi (Or.inr rfl) (Or.inl rfl), cut hi (Or.inr rfl) (Or.inr rfl), ← md, ← md, ← md]
  rw [← low]
  refine key.trans (Finset.sum_le_sum fun v hv => ?_)
  obtain ⟨hne, hv⟩ := Finset.mem_erase.1 hv
  by_cases c : u v ∈ growthNodes N S ∧ G.Adj (u v) v ∧ r (u v) < r v
  · have e : u' v = u v := ite_eq_left c
    rw [e]; exact (facts _ _ ⟨c.2.1, c.1, hv⟩).2
  · have e : u' v = v := ite_eq_right c
    rw [e, hw₁, mixedAt_self]; exact ((hu v hv hne).resolve_left c).2

end Offline

/-! ## Nested rows with mixed cuts -/

section Nest

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ}

/-- **Nested rows with mixed cuts.**  A part is one of `EstimatesFirstLinks.FirstPart`, or a row of parts with the layout `MixedLayout`.  The numbers are `A` (lower weight of all cuts), `W` (of the
outermost cuts), `L` (excess of a round trip), `H` (what links from outside weigh at least) and the offline bound `Z`. -/
inductive MixedPart (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → ℝ → ℝ → ℝ → ((Sym2 V → ℝ) → ℝ) → Prop
  | first {S : Finset V} {p q : V} {A W H : ℝ} {Z : (Sym2 V → ℝ) → ℝ} (h : FirstPart G lo hi S p q A W H Z) : MixedPart G lo hi S p q A W (4801 / 5000 * W) H Z
  | row {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A W L H : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {ω lam : ℕ → ℝ} {H' L' : ℝ}
      (X : MixedLayout G lo hi N S p q W L H ω lam H' L') (h : ∀ i, i ≤ N → MixedPart G lo hi (S i) (p i) (q i) (A i) (W i) (L i) (H i) (Z i)) :
      MixedPart G lo hi (growthNodes N S) (p 0) (p N) (growthAll N A ω) (∑ j ∈ Finset.range N, ω j) L' H' (mixedLow N p q (mixedCap H' ω) Z)

/-- **What holds for every part**: the plans, the offline bound, `Z ≤ 2 A`, and `Z` reads only links inside the part. -/
theorem MixedPart.main {S : Finset V} {p q : V} {A W L H : ℝ} {Z : (Sym2 V → ℝ) → ℝ} (h : MixedPart G lo hi S p q A W L H Z) :
    (∀ B, S ⊆ B → MixedRun G B lo hi S p q A W L Z) ∧ GrowthOff G S lo hi S p q H Z ∧ (∀ w, GrowthOk G S lo hi w → Z w ≤ 2 * A) ∧ MixedLocal G S Z := by
  induction h with
  | first h =>
    obtain ⟨-, h2, h3, -⟩ := h.main subset_rfl
    exact ⟨fun B hB => mixed_of_run (h.main hB).1, h2, h3, mixed_first_local h⟩
  | @row N S p q A W L H Z ω lam H' L' X h ih =>
    have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => by have := (ih i hi).1 _ subset_rfl; exact ⟨this.memp, this.memq⟩
    refine ⟨fun B hB => ?_, X.off hm (fun i hi => (ih i hi).2.1) fun i hi => (ih i hi).2.2.2, fun w hw => ?_,
      mixed_low_local (fun i hi x y hx hy => (X.cut i hi x y hx hy).1) hm fun i hi => (ih i hi).2.2.2⟩
    · have R : MixedRow G B lo hi N S p q A W L Z ω lam H' := ⟨fun i hi => (ih i hi).1 B ((growth_sub hi S).trans hB), fun i hi => (growth_sub hi S).trans hB, X.first, X.last, X.pos, X.one, X.cut, X.side⟩
      exact R.join X.loop
    · unfold mixedLow growthAll
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      refine add_le_add (Finset.sum_le_sum fun j hj => ?_) (Finset.sum_le_sum fun j _ => (min_le_right _ _).trans (min_le_right _ _))
      have hj : j ≤ N := by have := Finset.mem_range.1 hj; omega
      exact (ih j hj).2.2.1 w fun a b hab => hw a b ⟨hab.1, growth_sub hj S hab.2.1, growth_sub hj S hab.2.2⟩

/-- **Nested rows with mixed cuts and nodes `S`** from `p` to `q`. -/
def MixedChain (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) : Prop := ∃ A W L H Z, MixedPart G lo hi S p q A W L H Z

theorem mixed_of_first {S : Finset V} {p q : V} (h : FirstChain G lo hi S p q) : MixedChain G lo hi S p q := by
  obtain ⟨A, W, H, Z, h⟩ := h
  exact ⟨A, W, _, H, Z, .first h⟩

/-- **A plan for nested rows with mixed cuts**, from one end to the other. -/
theorem MixedChain.plan {S : Finset V} {p q : V} (h : MixedChain G lo hi S p q) (h0 : ∀ a b, BranchLink G S a b → 0 ≤ lo s(a, b)) :
    ∃ T, ModesPlan G (GrowthOk G S lo hi) S p q growthRatio T := by
  obtain ⟨A, W, L, H, Z, h⟩ := h
  obtain ⟨R, O, hZ, -⟩ := h.main
  have R := R S subset_rfl
  obtain ⟨T, t1, t2⟩ := R.thru
  refine ⟨T, t1, fun w => (t2 w).1.tour (t2 w).2.1, fun w hw P hP => ((t2 w).2.2 hw).trans ?_⟩
  have key := firstLinks_tour_ge O R.memp h0 hw hP
  have := hZ w hw
  have := R.posW
  unfold growthThru growthRatio
  linarith

end Nest

/-! ## The strategy -/

section Rule

variable {I : Instance}

/-- **The instances of this file**: the graph with its announced intervals consists of nested rows with mixed cuts from `s` to `t`. -/
def MixedNested (K : Known) : Prop := MixedChain K.G K.lo K.hi Finset.univ K.s K.t

/-- A block that is a single link, or consists of nested rows with mixed cuts from its entry `g` to its exit `e`. -/
def MixedBlock (K : Known) (B : Finset (Fin K.n)) (g e : Fin K.n) : Prop :=
  ((∃ a b, K.G.Adj a b ∧ B = {a, b}) ∨ B.card ≤ 1) ∨ MixedChain K.G K.lo K.hi B g e

theorem mixed_plan_block {K : Known} {B : Finset (Fin K.n)} {g e : Fin K.n} (h : MixedChain K.G K.lo K.hi B g e) :
    ∃ T, ModesPlan K.G (fun w => ∀ e ∈ K.G.edgeSet, K.lo e ≤ w e ∧ w e ≤ K.hi e) B g e growthRatio T := by
  obtain ⟨T, hT⟩ := h.plan fun a b hab => (K.lo_pos _ hab.1).le
  exact ⟨T, hT.online, hT.tour, fun w hw => hT.cost w fun a b hab => hw _ hab.1⟩

theorem mixed_global {K : Known} (h : MixedNested K) : ∃ T, ModesGlobal K growthRatio T := by
  obtain ⟨W, hW⟩ := mixed_plan_block h
  have hR : BranchLink K.G Finset.univ = K.G.Adj := by
    funext a b; simp [BranchLink]
  have hM : ∀ T, IsTour K T ↔ ModesTour K.G Finset.univ K.s K.t T := fun T =>
    ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩,
      fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
  exact ⟨W, hW.online, fun w => (hM _).2 (hW.tour w), fun w hw P hP => hW.cost w hw P ((hM P).1 hP)⟩

theorem mixed_layout_plan {K : Known} {C : BranchLayout K.n} (hC : BranchTree K C) (h : ∀ j, MixedBlock K (C.block j) (C.gate j) (C.exit K.s K.t j)) :
    ∃ T, ModesGlobal K growthRatio T := by
  have hβ := growthRatio_bounds.1
  refine modes_compose hC (by linarith) fun j => ?_
  have hg := C.gate_mem j
  have he := hC.exit_mem j
  rcases h j with hs | hl
  · exact chords_small (chords_tour_small hs hg he) hg (by
      rcases hs with ⟨a, b, -, hs⟩ | hs
      · rw [hs]; exact Finset.card_le_two
      · omega) hβ.le fun w hw a b hab => (K.lo_pos _ hab.1).trans_le (hw _ hab.1).1
  · exact mixed_plan_block hl

/-- **Nested rows with mixed cuts, any number of nodes and any depth**: `growthRule` has ratio at most `2 - 1/10000`. -/
theorem mixedRule_nested (h : MixedNested I.known) : ratio growthRule I ≤ 2 - 1 / 10000 :=
  ((growthRule_of_plan I).2.2 (mixed_global h)).trans (min_le_right _ _)

/-- **Trees of blocks**, each a single link or nested rows with mixed cuts from its entry to its exit: the same ratio. -/
theorem mixedRule_tree {C : BranchLayout I.known.n} (hC : BranchTree I.known C) (h : ∀ j, MixedBlock I.known (C.block j) (C.gate j) (C.exit I.known.s I.known.t j)) :
    ratio growthRule I ≤ 2 - 1 / 10000 :=
  ((growthRule_of_plan I).2.2 (mixed_layout_plan hC h)).trans (min_le_right _ _)

/-- **The instances of this file, all together.** -/
def MixedTree (K : Known) : Prop :=
  MixedNested K ∨ ∃ C : BranchLayout K.n, BranchTree K C ∧ ∀ j, MixedBlock K (C.block j) (C.gate j) (C.exit K.s K.t j)

/-- The instances of `EstimatesFirstLinks.firstLinks_no_family` are among them. -/
theorem mixed_tree_of_first {K : Known} (h : FirstTree K) : MixedTree K :=
  h.imp mixed_of_first fun ⟨C, hC, h⟩ => ⟨C, hC, fun j => (h j).imp id mixed_of_first⟩

/-- **No family of trees of blocks with mixed cuts proves row E2 at `ϑ = 2`**: a bound that some of these instances force on every strategy is at most `2 - 1/10000`. -/
theorem mixedCuts_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, MixedTree I.known ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 10000 := by
  obtain ⟨I, h1, h2⟩ := h growthRule fun I => (growthRule_of_plan I).1
  exact h2.trans (h1.elim mixedRule_nested fun ⟨_, hC, h⟩ => mixedRule_tree hC h)

end Rule

/-! ## The instances exist -/

section Copy

variable {V V' : Type} [DecidableEq V] [DecidableEq V']

omit [DecidableEq V'] in
/-- A copy of a layout inside another graph. -/
theorem MixedLayout.copy (f : V ↪ V') {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V}
    {W L H ω lam : ℕ → ℝ} {H' L' : ℝ} (X : MixedLayout G lo hi N S p q W L H ω lam H' L') (hp : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i)
    (hf : ∀ x ∈ growthNodes N S, ∀ y ∈ growthNodes N S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) :
    MixedLayout G' lo' hi' N (fun i => (S i).map f) (fun i => f (p i)) (fun i => f (q i)) W L H ω lam H' L' := by
  have cut : ∀ i < N, ∀ x y, (x = f (p i) ∨ x = f (q i)) → (y = f (p (i + 1)) ∨ y = f (q (i + 1))) → ∃ x' y', (x' = p i ∨ x' = q i) ∧ (y' = p (i + 1) ∨ y' = q (i + 1)) ∧
      G'.Adj x y ∧ lo' s(x, y) = lo s(x', y') ∧ hi' s(x, y) = hi s(x', y') := fun i hi x y hx hy => by
    obtain ⟨x, rfl, kx⟩ : ∃ x', x = f x' ∧ (x' = p i ∨ x' = q i) := by rcases hx with rfl | rfl <;> exact ⟨_, rfl, by simp⟩
    obtain ⟨y, rfl, ky⟩ : ∃ y', y = f y' ∧ (y' = p (i + 1) ∨ y' = q (i + 1)) := by rcases hy with rfl | rfl <;> exact ⟨_, rfl, by simp⟩
    have mx : x ∈ S i := by rcases kx with rfl | rfl; exacts [(hp i hi.le).1, (hp i hi.le).2]
    have my : y ∈ S (i + 1) := by rcases ky with rfl | rfl; exacts [(hp _ hi).1, (hp _ hi).2]
    obtain ⟨k1, k2⟩ := hf x (growth_sub hi.le S mx) y (growth_sub hi S my)
    have c := (X.cut i hi x y kx ky).1
    exact ⟨x, y, kx, ky, k1.2 c, k2 c⟩
  refine ⟨X.some, congrArg f X.first, congrArg f X.last, X.pos, X.one, fun i hi x y hx hy => ?_, fun i hi j hj hij => (Finset.disjoint_map f).2 (X.apart i hi j hj hij),
    fun i j hij hj x hx y hy hxy => ?_, X.heavy, X.side, X.loop.imp id fun ⟨h, h1, h2⟩ => ⟨h, fun i hi x y hx hy => ?_, fun i hi x y hx hy => ?_⟩⟩
  · obtain ⟨x', y', kx, ky, c1, c2, c3⟩ := cut i hi x y hx hy
    rw [c2, c3]; exact ⟨c1, (X.cut i hi x' y' kx ky).2⟩
  · obtain ⟨x, mx, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨y, my, rfl⟩ := Finset.mem_map.1 hy
    obtain ⟨c1, c2, c3⟩ := X.only i j hij hj x mx y my ((hf x (growth_sub (by omega) S mx) y (growth_sub hj S my)).1.1 hxy)
    exact ⟨c1, c2.imp (congrArg f) (congrArg f), c3.imp (congrArg f) (congrArg f)⟩
  · obtain ⟨x', y', kx, ky, -, c2, c3⟩ := cut i hi x y hx hy
    rw [c2, c3]; exact h1 i hi x' y' kx ky
  · obtain ⟨x', y', kx, ky, -, -, c3⟩ := cut i hi x y hx hy
    rw [c3]; exact h2 i hi x' y' kx ky

/-- A copy of nested rows inside another graph. -/
theorem MixedPart.copy (f : V ↪ V') {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} {S : Finset V} {p q : V} {A W L H : ℝ}
    {Z : (Sym2 V → ℝ) → ℝ} (h : MixedPart G lo hi S p q A W L H Z) : (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧
      (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → ∃ Z', MixedPart G' lo' hi' (S.map f) (f p) (f q) A W L H Z' := by
  induction h with
  | first h => exact fun hf => let ⟨_, h⟩ := h.copy f hf; ⟨_, .first h⟩
  | @row N S p q A W L H Z ω lam H' L' X h ih =>
    intro hf
    have hp : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => by
      have := (h i hi).main.1 _ subset_rfl; exact ⟨this.memp, this.memq⟩
    choose! Z' hZ' using fun i (hi : i ≤ N) => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)
    rw [firstLinks_nodes_map]
    exact ⟨_, MixedPart.row (p := fun i => f (p i)) (q := fun i => f (q i)) (X.copy f hp hf) hZ'⟩

end Copy

/-- The box consists of nested rows with mixed cuts with numbers `W`, `L`, `H`, and all intervals are `[ℓ, u]` with `0 < ℓ ≤ u ≤ 2 ℓ`. -/
def MixedGood (X : GrowthBox) (W L H : ℝ) : Prop :=
  (∃ A Z, @MixedPart X.V X.dec X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) A W L H Z) ∧
    (∀ a b, X.G.Adj a b → 0 < X.lo s(a, b) ∧ X.lo s(a, b) ≤ X.hi s(a, b) ∧ X.hi s(a, b) ≤ 2 * X.lo s(a, b)) ∧ X.port false ≠ X.port true

section Boxes

variable {M : ℕ} {X : Fin M → GrowthBox}

/-- `growthGlue` with a number of its own for every pair of nodes at different positions. -/
noncomputable def mixedGlue (g : ∀ j, Sym2 (X j).V → ℝ) (c : Sym2 (GrowthSum X) → ℝ) : Sym2 (GrowthSum X) → ℝ :=
  Sym2.lift ⟨fun u v => if growthPos u = growthPos v then growthGlue g 0 u v else c s(u, v), fun u v => by
    beta_reduce
    rw [growthGlue_symm g 0 u v, Sym2.eq_swap (a := u)]
    by_cases h : growthPos u = growthPos v
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]⟩

theorem mixedGlue_in (g : ∀ j, Sym2 (X j).V → ℝ) (c : Sym2 (GrowthSum X) → ℝ) (j : Fin M) (x y : (X j).V) : mixedGlue g c s(Sum.inr ⟨j, x⟩, Sum.inr ⟨j, y⟩) = g j s(x, y) := by
  show (if growthPos (X := X) (Sum.inr ⟨j, x⟩) = growthPos (X := X) (Sum.inr ⟨j, y⟩) then growthGlue g 0 _ _ else _) = _
  exact (ite_eq_left rfl).trans (growthGlue_in g 0 j x y)

theorem mixedGlue_out (g : ∀ j, Sym2 (X j).V → ℝ) (c : Sym2 (GrowthSum X) → ℝ) {u v : GrowthSum X} (h : growthPos u ≠ growthPos v) : mixedGlue g c s(u, v) = c s(u, v) := by
  show (if growthPos u = growthPos v then growthGlue g 0 u v else c s(u, v)) = _
  exact ite_eq_right h

/-- **A row of boxes with mixed cuts**: the graph of `growthRow`, where the link `e` of a cut has the interval `[c e ω, 2 c e ω]`. -/
noncomputable def mixedRow (X : Fin M → GrowthBox) (ω : ℝ) (c : Sym2 (GrowthSum X) → ℝ) : GrowthBox :=
  { growthRow X ω with
    lo := mixedGlue (fun j => (X j).lo) fun e => c e * ω
    hi := mixedGlue (fun j => (X j).hi) fun e => 2 * (c e * ω) }

/-- **A row of boxes with mixed cuts is good**, if its links start at the numbers `H j` of the boxes or above, their lower ends differ by at most the factor `lam`, and every box is light or long.
The number `H'` of the row need only be `(lam + 1/200) ω`. -/
theorem mixedRow_good {W L H : Fin M → ℝ} (h : ∀ j, MixedGood (X j) (W j) (L j) (H j)) {ω lam H' L' : ℝ} (h0 : 0 < ω) (h1 : 1 ≤ lam) (h2 : lam ≤ 397 / 200) (hH : ∀ j, H j ≤ ω)
    (hs : ∀ j, L j ≤ (397 / 200 - lam) * ω ∨ 50 * (200 * lam - 199) * ω ≤ 49 * W j) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ lam) (hH' : (lam + 1 / 200) * ω ≤ H')
    (hL : (4 * lam - 199 / 100) * ((M + 1) * ω) ≤ L' ∨ (lam = 1 ∧ 38 / 25 * ω ≤ H' ∧ 4801 / 5000 * ((M + 1) * ω) ≤ L')) : MixedGood (mixedRow X ω c) ((M + 1) * ω) L' H' := by
  have cω : ∀ e, ω ≤ c e * ω ∧ c e * ω ≤ lam * ω := fun e => ⟨by nlinarith [(hc e).1], mul_le_mul_of_nonneg_right (hc e).2 h0.le⟩
  refine ⟨?_, fun u v huv => ?_, fun h => by cases h⟩
  swap
  · show 0 < mixedGlue (fun j => (X j).lo) (fun e => c e * ω) s(u, v) ∧ mixedGlue (fun j => (X j).lo) (fun e => c e * ω) s(u, v) ≤ mixedGlue (fun j => (X j).hi) (fun e => 2 * (c e * ω)) s(u, v) ∧
      mixedGlue (fun j => (X j).hi) (fun e => 2 * (c e * ω)) s(u, v) ≤ 2 * mixedGlue (fun j => (X j).lo) (fun e => c e * ω) s(u, v)
    rcases (show growthAdj X u v from huv) with ⟨j, x, y, rfl, rfl, hxy⟩ | ⟨-, -, hh⟩
    · rw [mixedGlue_in, mixedGlue_in]; exact (h j).2.1 x y hxy
    · have ne : growthPos u ≠ growthPos v := by omega
      rw [mixedGlue_out _ _ ne, mixedGlue_out _ _ ne]
      have := (cω s(u, v)).1
      exact ⟨by linarith, by linarith, le_rfl⟩
  let fR : Fintype (GrowthSum X) := (mixedRow X ω c).fin
  let dR : DecidableEq (GrowthSum X) := (mixedRow X ω c).dec
  let g : SimpleGraph (GrowthSum X) := (growthRow X ω).G
  let l : Sym2 (GrowthSum X) → ℝ := mixedGlue (fun j => (X j).lo) fun e => c e * ω
  let u' : Sym2 (GrowthSum X) → ℝ := mixedGlue (fun j => (X j).hi) fun e => 2 * (c e * ω)
  let S : ℕ → Finset (GrowthSum X) := fun i => Finset.univ.filter fun u : GrowthSum X => growthPos (X := X) u = i
  have hS : ∀ i u, u ∈ S i ↔ growthPos u = i := fun i u => by simp [S]
  have node : (0 : ℝ) ≤ (397 / 200 - lam) * ω := mul_nonneg (by linarith) h0.le
  have parts : ∀ i, ∃ a w b h z, i ≤ M + 1 → MixedPart g l u' (S i) (firstDoor X false i) (firstDoor X true i) a w b h z ∧ h ≤ ω ∧
      (b ≤ (397 / 200 - lam) * ω ∨ 50 * (200 * lam - 199) * ω ≤ 49 * w) := fun i => by
    have single : ∀ v : GrowthSum X, MixedPart g l u' {v} v v 0 0 0 0 fun _ => 0 := fun v => by
      have := MixedPart.first (FirstPart.node (G := g) (lo := l) (hi := u') v)
      rwa [mul_zero] at this
    by_cases hi : i ≤ M + 1
    · rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · refine ⟨0, 0, 0, 0, fun _ => 0, fun _ => ⟨?_, h0.le, Or.inl (by simpa using node)⟩⟩
        have e : S 0 = {Sum.inl false} := by
          ext u; rw [hS]; rcases u with (_ | _) | ⟨j, x⟩ <;> simp [growthPos]
        rw [e]; exact single _
      · refine ⟨0, 0, 0, 0, fun _ => 0, fun _ => ⟨?_, h0.le, Or.inl (by simpa using node)⟩⟩
        have e : S (M + 1) = {Sum.inl true} := by
          ext u; rw [hS]; rcases u with (_ | _) | ⟨j, x⟩ <;> simp [growthPos]; exact fun h => absurd h (Nat.ne_of_lt j.isLt)
        rw [e, firstLinks_door_last, firstLinks_door_last]; exact single _
      · obtain ⟨⟨a, z, hP⟩, -, -⟩ := h j
        let fj := (X j).fin
        let dj := (X j).dec
        let f : (X j).V ↪ GrowthSum X := ⟨fun x => Sum.inr ⟨j, x⟩, fun x y h => by simpa using h⟩
        obtain ⟨z', hz'⟩ := hP.copy f (G' := g) (lo' := l) (hi' := u') fun x _ y _ => by
          refine ⟨⟨fun hh => ?_, fun hh => Or.inl ⟨j, x, y, rfl, rfl, hh⟩⟩, fun _ => ⟨mixedGlue_in _ _ j x y, mixedGlue_in _ _ j x y⟩⟩
          rcases (show growthAdj X _ _ from hh) with ⟨j', x', y', e1, e2, e3⟩ | ⟨-, -, e3⟩
          · have e1 : (⟨j, x⟩ : Σ j, (X j).V) = ⟨j', x'⟩ := Sum.inr.inj e1
            have e2 : (⟨j, y⟩ : Σ j, (X j).V) = ⟨j', y'⟩ := Sum.inr.inj e2
            cases e1; cases e2; exact e3
          · have : growthPos (f x) = growthPos (f y) := rfl
            omega
        refine ⟨a, W j, L j, H j, z', fun _ => ⟨?_, hH j, hs j⟩⟩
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
    · exact ⟨0, 0, 0, 0, fun _ => 0, fun h => absurd h hi⟩
  choose a w b h' z hP using parts
  have base := (firstLinks_box_layout h0 (fun i hi => (hP i hi).2.1) (fun i _ => hS i) (g := g) (l := (growthRow X ω).lo) (u' := (growthRow X ω).hi)
    (fun _ _ => Iff.rfl) (fun _ _ => rfl) fun _ _ => rfl).base
  have cut : ∀ i < M + 1, ∀ x y, (x = firstDoor X false i ∨ x = firstDoor X true i) → (y = firstDoor X false (i + 1) ∨ y = firstDoor X true (i + 1)) →
      l s(x, y) = c s(x, y) * ω ∧ u' s(x, y) = 2 * (c s(x, y) * ω) := fun i hi x y hx hy => by
    have px : growthPos x = i := by rcases hx with rfl | rfl <;> exact (firstLinks_door_pos _ hi.le).1
    have py : growthPos y = i + 1 := by rcases hy with rfl | rfl <;> exact (firstLinks_door_pos _ hi).1
    have ne : growthPos x ≠ growthPos y := by omega
    exact ⟨mixedGlue_out _ _ ne, mixedGlue_out _ _ ne⟩
  have side : ∀ i ≤ M + 1, MixedSide lam ω H' (w i) (b i) := fun i hi => (hP i hi).2.2.imp (fun h => ⟨h, hH'⟩) fun h => ⟨h, by nlinarith⟩
  have K : MixedLayout g l u' (M + 1) S (firstDoor X false) (firstDoor X true) w b h' (fun _ => ω) (fun _ => lam) H' L' := by
    refine ⟨base.some, base.first, base.last, fun _ _ => h0, fun _ _ => h1, fun i hi x y hx hy => ?_, base.apart, base.only, base.heavy, fun i hi => ⟨side i hi.le, side (i + 1) hi⟩, ?_⟩
    · obtain ⟨c1, c2⟩ := cut i hi x y hx hy
      rw [c1, c2]
      exact ⟨(base.cut i hi x y hx hy).1, (cω _).1, by linarith [(cω s(x, y)).2]⟩
    · rcases hL with hL | ⟨rfl, k1, k2⟩
      · refine Or.inl (le_trans (le_of_eq ?_) hL)
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
      · refine Or.inr ⟨le_trans (le_of_eq ?_) k2, fun i hi x y hx hy => ?_, fun i hi x y hx hy => Or.inr k1⟩
        · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        · obtain ⟨c1, c2⟩ := cut i hi x y hx hy
          have e := le_antisymm (hc s(x, y)).2 (hc s(x, y)).1
          rw [c1, c2, e, one_mul]; exact ⟨rfl, le_rfl⟩
  have := MixedPart.row K fun i hi => (hP i hi).1
  rw [firstLinks_box_nodes fun i _ => hS i, firstLinks_door_zero, firstLinks_door_last] at this
  have e : ∑ _j ∈ Finset.range (M + 1), ω = (M + 1) * ω := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [e] at this
  exact ⟨_, _, this⟩

end Boxes

/-- A copy of a good box, inside any graph on `Fin m`. -/
theorem MixedGood.chain {X : GrowthBox} {W L H : ℝ} (h : MixedGood X W L H) {m : ℕ} (e : X.V ≃ Fin m) {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ}
    (h1 : ∀ a b, G.Adj (e a) (e b) ↔ X.G.Adj a b) (h2 : ∀ a b, lo s(e a, e b) = X.lo s(a, b) ∧ hi s(e a, e b) = X.hi s(a, b)) :
    MixedChain G lo hi Finset.univ (e (X.port false)) (e (X.port true)) := by
  obtain ⟨⟨A, Z, hP⟩, -, -⟩ := h
  let fX := X.fin
  let dX := X.dec
  obtain ⟨Z', hZ'⟩ := hP.copy e.toEmbedding (G' := G) (lo' := lo) (hi' := hi) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩
  exact ⟨A, W, L, H, Z', by simpa using hZ'⟩

/-- A copy of a good box is an instance of this file. -/
theorem MixedGood.nested {X : GrowthBox} {W L H : ℝ} (h : MixedGood X W L H) {K : Known} (hK : FirstCopy X K) : MixedNested K := by
  obtain ⟨e, h1, h2, h3, h4⟩ := hK
  unfold MixedNested
  rw [h3, h4]
  exact h.chain e h1 h2

/-- **Every good box is an instance of the model**, with `ϑ = 2` if some interval is `[ℓ, 2 ℓ]`. -/
theorem MixedGood.known {X : GrowthBox} {W L H : ℝ} (h : MixedGood X W L H) (h2 : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b)) :
    ∃ K : Known, FirstCopy X K ∧ K.vartheta = 2 := by
  obtain ⟨-, hX, hne⟩ := id h
  let fX := X.fin
  let e : X.V ≃ Fin (Fintype.card X.V) := Fintype.equivFin X.V
  let G' : SimpleGraph (Fin (Fintype.card X.V)) := X.G.comap e.symm
  let lo' : Sym2 (Fin (Fintype.card X.V)) → ℝ := fun E => X.lo (E.map e.symm)
  let hi' : Sym2 (Fin (Fintype.card X.V)) → ℝ := fun E => X.hi (E.map e.symm)
  have hG : ∀ a b, G'.Adj (e a) (e b) ↔ X.G.Adj a b := fun a b => by simp [G']
  have hl : ∀ a b, lo' s(e a, e b) = X.lo s(a, b) ∧ hi' s(e a, e b) = X.hi s(a, b) := fun a b => by simp [lo', hi']
  have hE : ∀ E ∈ G'.edgeSet, 0 < lo' E ∧ lo' E ≤ hi' E ∧ hi' E ≤ 2 * lo' E := fun E hE => by
    induction E using Sym2.ind with
    | _ a b => exact hX (e.symm a) (e.symm b) hE
  obtain ⟨T, hT⟩ := (h.chain e hG hl).plan fun a b hab => (hE s(a, b) hab.1).1.le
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
  obtain ⟨a, b, h1, h2⟩ := h2
  have h3 : s(e a, e b) ∈ K.G.edgeSet := (hG a b).2 h1
  refine ⟨K, ⟨e, hG, hl, rfl, rfl⟩, le_antisymm ?_ ?_⟩
  · have : Nonempty K.G.edgeSet := ⟨⟨_, h3⟩⟩
    exact ciSup_le fun E => (div_le_iff₀ (hE E.1 E.2).1).2 (hE E.1 E.2).2.2
  · have h4 := hi_le_vartheta_mul K h3
    rw [show K.hi s(e a, e b) = 2 * K.lo s(e a, e b) from ((hl a b).2.trans h2).trans (congrArg _ (hl a b).1.symm)] at h4
    exact le_of_mul_le_mul_right h4 (hE _ h3).1

/-! ## Levels of every depth -/

/-- **Levels with mixed cuts.**  Level `0` is one link in `[1, 2]`.  Level `n + 1` is a row of `k` boxes of level `n`; every link of its cuts has a lower end of its own, anywhere between `o n` and
`lam o n`, and twice that as upper end.  The boxes of one level need not be equal. -/
inductive MixedLevels (k : ℕ) (lam : ℝ) (o : ℕ → ℝ) : ℕ → GrowthBox → Prop
  | zero : MixedLevels k lam o 0 (mixedRow (M := 0) (fun j => j.elim0) 1 fun _ => 1)
  | succ {n : ℕ} {X : Fin k → GrowthBox} (h : ∀ j, MixedLevels k lam o n (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ lam) :
      MixedLevels k lam o (n + 1) (mixedRow X (o n) c)

/-- A box that may stand beside cuts from `ω` on. -/
def MixedReady (lam ω : ℝ) (X : GrowthBox) : Prop :=
  ∃ W L H, MixedGood X W L H ∧ H ≤ ω ∧ (L ≤ (397 / 200 - lam) * ω ∨ 50 * (200 * lam - 199) * ω ≤ 49 * W)

theorem mixed_ready_zero {lam ω : ℝ} (h1 : 38 / 25 ≤ ω) (h2 : 4801 / 5000 ≤ (397 / 200 - lam) * ω) : MixedReady lam ω (mixedRow (M := 0) (fun j => j.elim0) 1 fun _ => 1) := by
  refine ⟨_, 4801 / 5000, 38 / 25, mixedRow_good (W := fun j => j.elim0) (L := fun j => j.elim0) (H := fun j => j.elim0) (lam := 1) (fun j => j.elim0) one_pos le_rfl (by norm_num) (fun j => j.elim0)
    (fun j => j.elim0) (fun _ => ⟨le_rfl, le_rfl⟩) (by norm_num) (Or.inr ⟨rfl, by norm_num, by norm_num⟩), h1, Or.inl h2⟩

theorem mixed_ready_succ {k : ℕ} {lam ω H' L' : ℝ} {X : Fin k → GrowthBox} (h : ∀ j, MixedReady lam ω (X j)) (h0 : 0 < ω) (h1 : 1 ≤ lam) (h2 : lam ≤ 397 / 200) {c : Sym2 (GrowthSum X) → ℝ}
    (hc : ∀ e, 1 ≤ c e ∧ c e ≤ lam) (hH' : (lam + 1 / 200) * ω ≤ H')
    (hL : (4 * lam - 199 / 100) * ((k + 1) * ω) ≤ L' ∨ (lam = 1 ∧ 38 / 25 * ω ≤ H' ∧ 4801 / 5000 * ((k + 1) * ω) ≤ L')) : MixedGood (mixedRow X ω c) ((k + 1) * ω) L' H' := by
  choose W L H g1 g2 g3 using h
  exact mixedRow_good g1 h0 h1 h2 g2 g3 hc hH' hL

/-- **How the levels may grow when the lower ends in a cut differ by the factor `lam`**: the next cuts start a little above the lower ends `lam o n`, and a row of level `n + 1` is light or long. -/
def MixedSteps (k : ℕ) (lam : ℝ) (o : ℕ → ℝ) : Prop :=
  38 / 25 ≤ o 0 ∧ 4801 / 5000 ≤ (397 / 200 - lam) * o 0 ∧ ∀ n, (lam + 1 / 200) * o n ≤ o (n + 1) ∧
    ((4 * lam - 199 / 100) * ((k + 1) * o n) ≤ (397 / 200 - lam) * o (n + 1) ∨ 50 * (200 * lam - 199) * o (n + 1) ≤ 49 * ((k + 1) * o n))

theorem mixedLevels_ready {k : ℕ} {lam : ℝ} {o : ℕ → ℝ} (h1 : 1 ≤ lam) (h2 : lam ≤ 397 / 200) (ho : MixedSteps k lam o) {n : ℕ} {X : GrowthBox} (h : MixedLevels k lam o n X) :
    MixedReady lam (o n) X := by
  have pos : ∀ n, 0 < o n := fun n => by
    induction n with
    | zero => linarith [ho.1]
    | succ n ih => exact (mul_pos (by linarith) ih).trans_le (ho.2.2 n).1
  induction h with
  | zero => exact mixed_ready_zero ho.1 ho.2.1
  | succ h hc ih => exact ⟨_, _, _, mixed_ready_succ ih (pos _) h1 h2 hc le_rfl (Or.inl le_rfl), (ho.2.2 _).1, (ho.2.2 _).2⟩

/-- **Equal lower ends in a cut**: the levels may grow as slowly as by the factor `201/200`. -/
theorem mixedLevels_ready_slow {k : ℕ} (hk : 1 ≤ k) {o : ℕ → ℝ} (h0 : 38 / 25 ≤ o 0) (h1 : ∀ n, 201 / 200 * o n ≤ o (n + 1)) {n : ℕ} {X : GrowthBox} (h : MixedLevels k 1 o n X) :
    MixedReady 1 (o n) X := by
  have pos : ∀ n, 0 < o n := fun n => by
    induction n with
    | zero => linarith
    | succ n ih => linarith [h1 n]
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk
  induction h with
  | zero => exact mixed_ready_zero h0 (by linarith)
  | @succ n X h c hc ih =>
    have p := pos n
    have p1 := pos (n + 1)
    have kp : o n ≤ k * o n := by nlinarith
    by_cases hs : 38 / 25 * o n ≤ o (n + 1)
    · refine ⟨_, _, _, mixed_ready_succ ih p le_rfl (by norm_num) hc (by linarith : (1 + 1 / 200) * o n ≤ 38 / 25 * o n) (Or.inr ⟨rfl, le_rfl, le_rfl⟩), hs, ?_⟩
      by_cases hl : 50 * o (n + 1) ≤ 49 * ((k + 1) * o n)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith [not_le.1 hl])
    · exact ⟨_, _, _, mixed_ready_succ ih p le_rfl (by norm_num) hc le_rfl (Or.inl le_rfl), by linarith [h1 n], Or.inr (by linarith [not_le.1 hs])⟩

/-- The first cut of a row of boxes: links from the first node to both ports of the next part. -/
theorem mixedRow_first_cut {M : ℕ} (X : Fin M → GrowthBox) (ω : ℝ) (c : Sym2 (GrowthSum X) → ℝ) (b : Bool) : (mixedRow X ω c).G.Adj (firstDoor X b 0) (firstDoor X b 1) ∧
    (mixedRow X ω c).lo s(firstDoor X b 0, firstDoor X b 1) = c s(firstDoor X b 0, firstDoor X b 1) * ω ∧
      (mixedRow X ω c).hi s(firstDoor X b 0, firstDoor X b 1) = 2 * (c s(firstDoor X b 0, firstDoor X b 1) * ω) := by
  obtain ⟨p0, d0⟩ := firstLinks_door_pos (X := X) b (Nat.zero_le _)
  obtain ⟨p1, d1⟩ := firstLinks_door_pos (X := X) b (i := 1) (by omega)
  have ne : growthPos (firstDoor X b 0) ≠ growthPos (firstDoor X b 1) := by omega
  exact ⟨Or.inr ⟨d0, d1, Or.inl (by omega)⟩, mixedGlue_out (fun j => (X j).lo) (fun e => c e * ω) ne, mixedGlue_out (fun j => (X j).hi) (fun e => 2 * (c e * ω)) ne⟩

theorem mixedLevels_link {k : ℕ} {lam : ℝ} {o : ℕ → ℝ} {n : ℕ} {X : GrowthBox} (h : MixedLevels k lam o n X) : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b) := by
  cases h with
  | zero => obtain ⟨h1, h2, h3⟩ := mixedRow_first_cut (M := 0) (fun j => j.elim0) 1 (fun _ => 1) false; exact ⟨_, _, h1, h3.trans (congrArg _ h2.symm)⟩
  | succ h hc => obtain ⟨h1, h2, h3⟩ := mixedRow_first_cut _ (o _) _ false; exact ⟨_, _, h1, h3.trans (congrArg _ h2.symm)⟩

theorem mixedLevels_card {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} {o : ℕ → ℝ} {n : ℕ} {X : GrowthBox} (h : MixedLevels k lam o n X) : n + 2 ≤ Nat.card X.V := by
  have fin : ∀ X : GrowthBox, Finite X.V := fun X => let _ := X.fin; Finite.of_fintype _
  induction h with
  | zero =>
    have := fin (mixedRow (M := 0) (fun j => j.elim0) 1 fun _ => 1)
    have h := Nat.card_le_card_of_injective (β := (mixedRow (M := 0) (fun j => j.elim0) 1 fun _ => 1).V) (Sum.inl : Bool → GrowthSum fun j : Fin 0 => j.elim0) Sum.inl_injective
    simpa using h
  | @succ n X h c hc ih =>
    have := fin (mixedRow X (o n) c)
    have := fin (X ⟨0, hk⟩)
    let f : Bool ⊕ (X ⟨0, hk⟩).V → GrowthSum X := Sum.map id fun x => ⟨⟨0, hk⟩, x⟩
    have hf : Function.Injective f := Function.injective_id.sumMap fun a b h => by simpa using h
    have h := Nat.card_le_card_of_injective (β := (mixedRow X (o n) c).V) f hf
    rw [Nat.card_sum] at h
    have h2 : Nat.card Bool = 2 := by simp
    have := ih ⟨0, hk⟩
    omega

/-- What is shown for a box `X` of level `n`: it is an instance of the model with `ϑ = 2` and at least `n + 2` nodes, and for all true weights `growthRule` has ratio at most `2 - 1/10000`. -/
def MixedSolved (n : ℕ) (X : GrowthBox) : Prop :=
  (∃ K : Known, FirstCopy X K ∧ K.vartheta = 2 ∧ n + 2 ≤ K.n) ∧ ∀ I : Instance, FirstCopy X I.known → ratio growthRule I ≤ 2 - 1 / 10000

theorem mixedLevels_solved {k : ℕ} (hk : 1 ≤ k) {lam ω : ℝ} {o : ℕ → ℝ} {n : ℕ} {X : GrowthBox} (h : MixedLevels k lam o n X) (hr : MixedReady lam ω X) : MixedSolved n X := by
  obtain ⟨W, L, H, hg, -⟩ := hr
  obtain ⟨K, h1, h2⟩ := hg.known (mixedLevels_link h)
  refine ⟨⟨K, h1, h2, ?_⟩, fun I hI => mixedRule_nested (hg.nested hI)⟩
  obtain ⟨e, -⟩ := h1
  have := mixedLevels_card hk h
  rwa [Nat.card_congr e, Nat.card_fin] at this

/-- **Cuts with different lower ends, every depth and every `k ≥ 1`**: levels that satisfy `MixedSteps`, with any lower ends in a cut that differ by at most the factor `lam ≤ 397/200`. -/
theorem mixedCuts_levels {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} {o : ℕ → ℝ} (h1 : 1 ≤ lam) (h2 : lam ≤ 397 / 200) (ho : MixedSteps k lam o) {n : ℕ} {X : GrowthBox} (h : MixedLevels k lam o n X) :
    MixedSolved n X := mixedLevels_solved hk h (mixedLevels_ready h1 h2 ho h)

/-- **Lower ends that differ by the factor `3/2`**: steep levels, `o n = 2 (9 (k + 1)) ^ n`. -/
theorem mixedCuts_spread {k : ℕ} (hk : 1 ≤ k) {n : ℕ} {X : GrowthBox} (h : MixedLevels k (3 / 2) (fun n => 2 * (9 * ((k : ℝ) + 1)) ^ n) n X) : MixedSolved n X := by
  refine mixedCuts_levels hk (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, fun n => ?_⟩ h
  have h0 : 0 < 2 * (9 * ((k : ℝ) + 1)) ^ n := by positivity
  have hk0 : (0 : ℝ) ≤ k * (2 * (9 * ((k : ℝ) + 1)) ^ n) := by positivity
  have e : 2 * (9 * ((k : ℝ) + 1)) ^ (n + 1) = 9 * (k * (2 * (9 * ((k : ℝ) + 1)) ^ n)) + 9 * (2 * (9 * ((k : ℝ) + 1)) ^ n) := by rw [pow_succ]; ring
  simp only [e]
  exact ⟨by linarith, Or.inl (by linarith)⟩

/-- **Lower ends that differ by the factor `3/2`, slow levels**: `k ≥ 155` and `o n = 2 (301/200) ^ n`.  Here the parts are long, and the cuts start below `19/25` of the upper ends beside them. -/
theorem mixedCuts_spread_long {k : ℕ} (hk : 155 ≤ k) {n : ℕ} {X : GrowthBox} (h : MixedLevels k (3 / 2) (fun n => 2 * (301 / 200 : ℝ) ^ n) n X) : MixedSolved n X := by
  refine mixedCuts_levels (by omega) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, fun n => ?_⟩ h
  have h0 : 0 < 2 * (301 / 200 : ℝ) ^ n := by positivity
  have hk : (155 : ℝ) ≤ k := by exact_mod_cast hk
  have e : 2 * (301 / 200 : ℝ) ^ (n + 1) = 301 / 200 * (2 * (301 / 200 : ℝ) ^ n) := by rw [pow_succ]; ring
  simp only [e]
  exact ⟨by linarith, Or.inr (by nlinarith)⟩

/-- **Cuts that start below `19/25` of the upper ends beside them, every depth and every `k ≥ 1`**: each level may start at `201/200` of the lower ends of the level below, that is at `201/400` of its
upper ends.  The numbers `o n` are otherwise free. -/
theorem mixedCuts_slow {k : ℕ} (hk : 1 ≤ k) {o : ℕ → ℝ} (h0 : 38 / 25 ≤ o 0) (h1 : ∀ n, 201 / 200 * o n ≤ o (n + 1)) {n : ℕ} {X : GrowthBox} (h : MixedLevels k 1 o n X) : MixedSolved n X :=
  mixedLevels_solved hk h (mixedLevels_ready_slow hk h0 h1 h)

/-- **Such levels exist at every depth**, and with links of one cut whose lower ends are `o n` and `lam o n`. -/
theorem mixedLevels_differ {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (h1 : 1 ≤ lam) (o : ℕ → ℝ) (n : ℕ) : ∃ X, MixedLevels k lam o (n + 1) X ∧
    ∃ a b b', X.G.Adj a b ∧ X.G.Adj a b' ∧ X.lo s(a, b) = o n ∧ X.lo s(a, b') = lam * o n := by
  classical
  have ex : ∀ n, ∃ X, MixedLevels k lam o n X ∧ X.port false ≠ X.port true := fun n => by
    induction n with
    | zero => exact ⟨_, .zero, fun h => by cases h⟩
    | succ n ih => obtain ⟨X, hX, -⟩ := ih; exact ⟨_, .succ (X := fun _ => X) (fun _ => hX) (c := fun _ => 1) fun _ => ⟨le_rfl, h1⟩, fun h => by cases h⟩
  obtain ⟨Y, hY, hne⟩ := ex n
  let X : Fin k → GrowthBox := fun _ => Y
  let c : Sym2 (GrowthSum X) → ℝ := fun e => if firstDoor X true 1 ∈ e then lam else 1
  have hc : ∀ e, 1 ≤ c e ∧ c e ≤ lam := fun e => by
    by_cases h : firstDoor X true 1 ∈ e
    · rw [show c e = lam from ite_eq_left h]; exact ⟨h1, le_rfl⟩
    · rw [show c e = 1 from ite_eq_right h]; exact ⟨le_rfl, h1⟩
  have d : ∀ b, firstDoor X b 1 = Sum.inr ⟨⟨0, hk⟩, Y.port b⟩ := fun b => firstLinks_door_box b ⟨0, hk⟩
  obtain ⟨a1, a2, -⟩ := mixedRow_first_cut X (o n) c false
  obtain ⟨b1, b2, -⟩ := mixedRow_first_cut X (o n) c true
  refine ⟨mixedRow X (o n) c, .succ (fun _ => hY) hc, firstDoor X false 0, firstDoor X false 1, firstDoor X true 1, a1, b1, a2.trans ?_, b2.trans ?_⟩
  · have : c s(firstDoor X false 0, firstDoor X false 1) = 1 := ite_eq_right fun h => by
      rw [Sym2.mem_iff, d, d, firstLinks_door_zero] at h
      rcases h with h | h
      · cases h
      · exact hne (by simpa using h.symm)
    rw [this, one_mul]
  · have : c s(firstDoor X true 0, firstDoor X true 1) = lam := ite_eq_left (Sym2.mem_mk_right _ _)
    rw [this]

end MobilityMatters.Survey.OnlineExploration.EstimatesMixedCuts
