module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesMissingLinks

@[expose] public section

/-!
# Online exploration, variant `estimates`: ratio `2 - 1/10000` at `ϑ = 2` on nested rows with three-link cuts next to each other

Hub task #7573 (continues #7568, `EstimatesThreeLinks`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  What is shown is that more families of graphs cannot prove it at `ϑ = 2`.

## Results

In this file every cut has all four links, or two links without a common port (`pair`), or exactly three links (`ThreeOpen`), **in any order**: nothing is asked of neighbouring cuts.

1. **One level, any length** (`threeRow_level`): the parts are any parts of `EstimatesMissingLinks`, of any weight.  As in the older files a cut starts at `9/5` of the numbers `ω` of the outermost cuts of the parts beside it, or
   above (`MissFrame.heavy`, `cap`); there is no other condition on the weights.  With `threeRow_nested`, `EstimatesGrowth.growthRule` has ratio at most `2 - 1/10000`.
2. **Any depth** (`ThreePart`, `threeRow_nested`, `threeRow_tree`): the same ratio for rows of such rows, as long as every row keeps a gain `g' ≥ 0`, one more condition on the weights.
3. **When this condition holds** (`threeRow_levels`, `ThreeGrowth`): levels of every depth whose rows all have the same number `m ≤ 250` of boxes, with all weights that grow by `9/5` or more from level to level; and rows of any length `m`
   if no factor from level to level lies strictly between `9/10 m` and `11/10 (m + 1)`.  All inner cuts may have three links, at every depth (`threeRow_exist`), and `m` may be any number (`threeGrowth_exists`).
4. **No family of these instances, of trees of them, or of the older ones, proves row E2 at `ϑ = 2`** (`threeRow_no_family`).

**Not reached**: rows with more than `250` parts whose weights grow at nearly the critical rate (`ThreeGrowth` excludes this at every single level; see below), rows of different lengths in one tree of levels (there the conditions of `ThreePart.row` must be checked by hand), and item (2) of the task (one-sided cuts next to each other, to a pair or to a heavier cut).

## Why it works

The older files keep one number `L` per part (a round trip costs `L` more than `2 Z - A / 5000`), and a walk from port to port must gain `2/3 L`.  Then a cut may lose less than `ω` there and back, and a three-link cut
between other such cuts loses `ω`.  Here a part has **two numbers**, `L` and the gain `g` of a walk, and they are not tied to each other.  With `τ` the greatest upper end in the cut (`2 ω ≤ τ ≤ 103/50 ω`):
* *There and back* (`ThreeRowRun.two`): any cut of the three kinds loses at most `τ - ω`, with ways home from both ports behind it.  The robot leaves the part out if the known links at its port are cheap enough, and
  otherwise walks through it and takes the cheapest link at the other port (`threeRow_rich`, `threeRow_poor`).  So `L' = max 0 (∑ (τ - ω + ω / 5000) - ∑ g)` (`threeLoop`).
* *Forward* (`ThreeRowRun.onward`, `threeRow_walk`): a cut gains `threeGain = max (g - (τ - 2 ω)) ((4 ω - τ + g - 2 L) / 3) - ω / 5000`, by a round trip or a walk before the cut.
* *Offline*: `EstimatesMissingLinks.MissFrame.off`; it never needed the condition on neighbouring cuts.
* *Levels*: the first part of a row is a single node, and the cut behind it gains `3329/5000 ω`.  In rows of at most `250` boxes this pays for what the other cuts lose at each level (`threeShort_step`).  In longer rows
  either the parts are light against the next cuts, or many gains `g` add up (`threeLong_step`).

## What stays open, and why

With `τ = 2 ω` and a part with `L + g = ω`, a forward cut gains exactly `g`, and a row of `m` such parts has `L' + g' = m ω` up to its ends.  If the next cuts weigh `m ω`, the same happens again: the gain is a fixed share of the
**last** weights only, while the offline cost adds up over the levels.  For `m → ∞` and depth `→ ∞` this accounting gives no constant gain.  This describes the bounds used here; it is not a lower bound for all strategies.

By program, not a Lean proof (model of #7568: `ω = 1`, links `1` or `2`, parts with `L + g = 1`, `48` cuts, reserve at most `10`): **if a cut counts offline only its least link**, as here and in all files since
`EstimatesFirstLinks`, an adversary keeps both bounds (way through; there and back) at once on **every** periodic word of three-link cuts of length at most `4` (`4`, `16`, `64`, `256` words).  If the offline tour also pays for
changing ports inside a part, it does so on none of the words with links `1` and `2` of these lengths.  So the critical case needs a better offline bound, one that counts closed tours through a part, before a better strategy can help.

## Status

| source | Lean | status |
|---|---|---|
| (none) one cut, forward and there and back | `threeRow_walk`, `threeRow_rich`, `threeRow_poor` | PROVED (real inequalities; hypotheses: the bounds on the links, and that the other choice was too dear) |
| (none) a row with cuts of these kinds in any order, online | `ThreeRowRun.two`, `turn`, `onward`, `join` | PROVED (hypothesis: `ThreeRowRun`, that is kinds, intervals, plans for the parts, `9/5 ω ≤ H`; `two` also asks for the next part; `join` for `0 ≤ g'` and `g'` at most the gains in both directions) |
| (none) the same for rows whose ends need not be single nodes, online | `ThreeRowRun.core`, `ThreeRowRun.stop`, `ThreeRowCore.onward`, `ThreeRowCore.two` | PROVED (hypotheses: `ThreeRowCore`, that is plans for the parts before the last one, a link ahead at every port, intervals with `2 ω ≤ τ ≤ 103/50 ω`, `9/5 ω ≤ H`; `onward` also `ThreeRowStop`, plans from both ports of the last part to the target; `two` also `ThreeOpen` for its cut and the next part; `core` and `stop`: `ThreeRowRun`) |
| (none) both halves for nested rows | `ThreePart.main`, `ThreeChain.plan` | PROVED (hypothesis: `ThreePart`; for the plan also lower ends `≥ 0`) |
| (none) item (1), one level, any length, parts of any weight | `threeRow_level` | PROVED (hypotheses: `ThreeLayout`, and the parts are `MissPart`) |
| (none) item (1), any depth: ratio at most `2 - 1/10000` | `threeRow_nested`, `threeRow_tree` | PROVED (hypotheses: `ThreeNested`; or a layout `BranchTree` whose blocks are `ThreeBlock`.  `ThreePart.row` contains `g' ≥ 0`) |
| (none) levels of every depth keep a gain; they are instances with `ϑ = 2` and at least `n + 2` nodes | `threeLevels_good`, `threeRow_levels` | PROVED (hypotheses: `m ≥ 1`, `o 0 ≥ 9/5`, `o (n + 1) ≥ 9/5 o n`, `ThreeGrowth m o`, `ThreeLevels`) |
| (none) all inner cuts have exactly three links, at every depth | `threeRow_exist` | PROVED (hypotheses: the same on `m` and `o`; there are such cuts from `m ≥ 2` on, and neighbouring ones from `m ≥ 3` on) |
| (none) weights for every `m` | `threeGrowth_exists` | PROVED (hypothesis: `m ≥ 1`) |
| (none) item (3): no family of these instances proves row E2 at `ϑ = 2` | `threeRow_no_family` | PROVED (no hypothesis but the lower bound itself) |
| (none) item (1) for rows of more than `250` parts at the critical growth | none | NOT STATED |
| (none) item (2): one-sided cuts next to each other, to a pair, or to a heavier cut; an offline bound for closed tours | none | NOT STATED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesThreeRow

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

/-! ## One cut: the numbers -/

/-- The number `W` of `growthThru` for which a walk through a part costs `2 Z - A / 5000 - g`. -/
noncomputable def threeW (g : ℝ) : ℝ := 5000 / 49 * g

/-- **What the robot gains at a cut on the way from end to end**, against `2 Z - A / 5000` for the part and twice the least link of the cut.  `o` is the least lower end, `t` the greatest upper end; the part before
the cut costs `L` more on a round trip and `g` less on a walk. -/
noncomputable def threeGain (o t L g : ℝ) : ℝ := max (g - (t - 2 * o)) ((4 * o - t + g - 2 * L) / 3) - o / 5000

/-- Forward, when a round trip through the part is too dear: a walk, and then the least link at the other port. -/
theorem threeRow_walk {o t L g x f y : ℝ} (h0 : 0 < o) (t0 : 2 * o ≤ t) (t1 : t ≤ 103 / 50 * o) (L0 : 0 ≤ L) (g0 : 0 ≤ g) (hx : 2 * o - o / 5000 - threeGain o t L g < L + x)
    (f1 : f ≤ t) (y0 : o ≤ y) (hy : 9 / 5 * o ≤ y ∨ x ≤ y ∨ f ≤ y) : f - g ≤ 2 * y - o / 5000 - threeGain o t L g := by
  unfold threeGain at *
  rcases max_cases (g - (t - 2 * o)) ((4 * o - t + g - 2 * L) / 3) with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] at hx ⊢
  · linarith
  · rcases hy with hy | hy | hy <;> linarith

/-- There and back, at a port with two links, when leaving the part out is too dear. -/
theorem threeRow_rich {o t A B c c' n n' z y : ℝ} (h0 : 0 < o) (t1 : t ≤ 103 / 50 * o) (hc : (A + B) / 2 + 2 * o + (t - o) < c + ((c + B) + (c' + B)) / 2)
    (c1 : c' ≤ t) (e : n + n' = c + c') (n1 : n' ≤ t) (z0 : o ≤ z) (z1 : z ≤ t) (hy : 9 / 5 * o ≤ y ∨ c ≤ y ∨ z ≤ y) :
    z + (min (n + A) (z + B) + (n' + A)) / 2 ≤ (A + B) / 2 + 2 * y + (t - o) := by
  have m1 := min_le_left (n + A) (z + B)
  have m2 := min_le_right (n + A) (z + B)
  by_cases hAB : A ≤ B
  · rcases hy with hy | hy | hy <;> linarith
  · rcases hy with hy | hy | hy <;> linarith

/-- There and back, at a port with one link, when leaving the part out is too dear. -/
theorem threeRow_poor {o t A B n z z' y : ℝ} (h0 : 0 < o) (t1 : t ≤ 103 / 50 * o) (hc : (A + B) / 2 + 2 * o + (t - o) < n + ((n + B) + (t + A)) / 2)
    (n1 : n ≤ t) (z0 : o ≤ z) (z1 : z ≤ z') (z2 : z' ≤ t) (hy : 9 / 5 * o ≤ y ∨ n ≤ y ∨ z ≤ y) :
    z + ((n + A) + (z' + B)) / 2 ≤ (A + B) / 2 + 2 * y + (t - o) := by
  rcases hy with hy | hy | hy <;> linarith

/-- **The kinds of this file**: every port on either side of the cut has a link. -/
def ThreeOpen (k : MissKind) : Prop := k = .full ∨ k = .pair ∨ k = .three

/-! ## The row, online -/

section Online

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ}
  {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {ω τ : ℕ → ℝ} {k : ℕ → MissKind} {H : ℝ} {i : ℕ} {a a' b b' c e : V} {w : Sym2 V → ℝ}
  {Kn : (Sym2 V → ℝ) → Prop} {U : Finset V} {C : (Sym2 V → ℝ) → ℝ}

/-- **A row of parts with cuts of four links, two links without a common port, or three links, in any order**, online.  Part `i` costs `L i` more on a round trip and `g i` less on a walk.  The links of cut `i` lie in
`[ω i, τ i]`, with `2 ω ≤ τ ≤ 103/50 ω`.  Nothing is asked of neighbouring cuts. -/
structure ThreeRowRun (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (A L g : ℕ → ℝ)
    (Z : ℕ → (Sym2 V → ℝ) → ℝ) (ω τ : ℕ → ℝ) (k : ℕ → MissKind) (H : ℝ) : Prop where
  run : ∀ i ≤ N, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Z i)
  sub : ∀ i ≤ N, S i ⊆ B
  first : p 0 = q 0
  last : p N = q N
  pos : ∀ i < N, 0 < ω i
  up : ∀ i < N, 2 * ω i ≤ τ i ∧ τ i ≤ 103 / 50 * ω i
  cut : ∀ i < N, MissCut G p q i (k i)
  kind : ∀ i < N, ThreeOpen (k i)
  range : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → ω i ≤ lo s(x, y) ∧ hi s(x, y) ≤ τ i
  cap : ∀ i < N, 9 / 5 * ω i ≤ H

/-- **The part of a row that the plans use**, for rows whose ends need not be single nodes.  As `ThreeRowRun`, but nothing is asked of the ports of the first and the last part, and only the parts before the last one have plans; what the robot does
at the last part is a hypothesis of its own (`ThreeRowStop`).  A cut may be of any kind if every port before it has a link. -/
structure ThreeRowCore (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (A L g : ℕ → ℝ)
    (Z : ℕ → (Sym2 V → ℝ) → ℝ) (ω τ : ℕ → ℝ) (k : ℕ → MissKind) (H : ℝ) : Prop where
  run : ∀ i < N, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Z i)
  mem : ∀ i ≤ N, ∀ a, (a = p i ∨ a = q i) → a ∈ B
  pos : ∀ i < N, 0 < ω i
  up : ∀ i < N, 2 * ω i ≤ τ i ∧ τ i ≤ 103 / 50 * ω i
  cut : ∀ i < N, MissCut G p q i (k i)
  start : ∀ i < N, ∀ a, (a = p i ∨ a = q i) → ∃ b, (b = p (i + 1) ∨ b = q (i + 1)) ∧ G.Adj a b
  range : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → ω i ≤ lo s(x, y) ∧ hi s(x, y) ≤ τ i
  cap : ∀ i < N, 9 / 5 * ω i ≤ H

/-- From both ports of the last part the robot can visit the nodes `S N` and end at `e`, at the cost that a walk through a part has. -/
def ThreeRowStop (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (A g : ℕ → ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (e : V) : Prop :=
  ∀ a, (a = p N ∨ a = q N) → GrowthPlan G B (GrowthOk G B lo hi) a e (S N) fun w => 2 * Z N w - A N / 5000 - g N

theorem threeRow_thru (A g : ℝ) (Z : (Sym2 V → ℝ) → ℝ) (w : Sym2 V → ℝ) : growthThru A (threeW g) Z w = 2 * Z w - A / 5000 - g := by
  unfold growthThru threeW; ring

/-- What the parts and cuts from part `i` on cost at most on the way from end to end. -/
noncomputable def threeRowOn (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (A L g : ℕ → ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (ω τ : ℕ → ℝ) (H : ℝ) (i : ℕ) (w : Sym2 V → ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico i N, (2 * Z j w + 2 * missCut G p q H ω j w - A j / 5000 - ω j / 5000 - threeGain (ω j) (τ j) (L j) (g j)) + (2 * Z N w - A N / 5000 - g N)

theorem threeRowOn_succ (hN : i < N) : threeRowOn G N p q A L g Z ω τ H i w =
    (2 * Z i w + 2 * missCut G p q H ω i w - A i / 5000 - ω i / 5000 - threeGain (ω i) (τ i) (L i) (g i)) + threeRowOn G N p q A L g Z ω τ H (i + 1) w := by
  unfold threeRowOn; rw [Finset.sum_eq_sum_Ico_succ_bot hN]; ring

/-- What the parts and cuts from part `i` on cost at most there and back. -/
noncomputable def threeRest (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (A g : ℕ → ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (ω τ : ℕ → ℝ) (H : ℝ) (i : ℕ) (w : Sym2 V → ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico i N, (2 * Z j w - A j / 5000 - g j + 2 * missCut G p q H ω j w + (τ j - ω j)) + (2 * Z N w - A N / 5000 - g N)

theorem threeRest_succ (hN : i < N) : threeRest G N p q A g Z ω τ H i w =
    (2 * Z i w - A i / 5000 - g i + 2 * missCut G p q H ω i w + (τ i - ω i)) + threeRest G N p q A g Z ω τ H (i + 1) w := by
  unfold threeRest; rw [Finset.sum_eq_sum_Ico_succ_bot hN]; ring

/-- What a round trip through a row costs more than `2 Z - A / 5000`. -/
noncomputable def threeLoop (N : ℕ) (g ω τ : ℕ → ℝ) : ℝ := max 0 (∑ j ∈ Finset.range N, (τ j - ω j + ω j / 5000) - ∑ j ∈ Finset.range (N + 1), g j)

namespace ThreeRowCore

variable (R : ThreeRowCore G B lo hi N S p q A L g Z ω τ k H)

include R

theorem gain_nonneg (hi' : i < N) : 0 ≤ g i := by
  have := (R.run i hi').posW
  unfold threeW at this; linarith

theorem link (hi' : i < N) (hx : a = p i ∨ a = q i) (hy : b = p (i + 1) ∨ b = q (i + 1)) (h : G.Adj a b) : BranchLink G B a b :=
  ⟨h, R.mem i hi'.le a hx, R.mem _ hi' b hy⟩

theorem lim (hi' : i < N) (hw : GrowthOk G B lo hi w) (hx : a = p i ∨ a = q i) (hy : b = p (i + 1) ∨ b = q (i + 1)) (h : G.Adj a b) : ω i ≤ w s(a, b) ∧ w s(a, b) ≤ τ i := by
  obtain ⟨h1, h2⟩ := R.range i hi' a b hx hy h
  have := hw a b (R.link hi' hx hy h)
  exact ⟨h1.trans this.1, this.2.trans h2⟩

theorem walk (hi' : i < N) (h : GrowthPair p q i a a') : GrowthPlan G B (GrowthOk G B lo hi) a a' (S i) fun w => 2 * Z i w - A i / 5000 - g i := by
  have e : (fun w => 2 * Z i w - A i / 5000 - g i) = growthThru (A i) (threeW (g i)) (Z i) := funext fun w => (threeRow_thru _ _ _ _).symm
  rw [e]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [(R.run i hi').thru, (R.run i hi').back]

theorem round (hi' : i < N) (h : GrowthPair p q i a a') : GrowthPlan G B (GrowthOk G B lo hi) a a (S i) fun w => 2 * Z i w - A i / 5000 + L i := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [(R.run i hi').loop, (R.run i hi').pool]

/-- What a cut counts, when `b` is the nearest port behind `a'` and `x` is at most each link at `a`. -/
theorem least (hi' : i < N) (hw : GrowthOk G B lo hi w) (h : GrowthPair p q i a a') (h' : GrowthPair p q (i + 1) b b') {x : ℝ} (x1 : G.Adj a b → x ≤ w s(a, b)) (x2 : G.Adj a b' → x ≤ w s(a, b'))
    (hn : G.Adj a' b' → w s(a', b) ≤ w s(a', b')) :
    ω i ≤ missCut G p q H ω i w ∧ (9 / 5 * ω i ≤ missCut G p q H ω i w ∨ x ≤ missCut G p q H ω i w ∨ w s(a', b) ≤ missCut G p q H ω i w) := by
  obtain ⟨h0, h1⟩ := miss_spec (R.pos i hi') (R.cap i hi') (fun hx hy hxy => (R.lim hi' hw hx hy hxy).1) h h'
  refine ⟨h0, ?_⟩
  rcases h1 with h1 | ⟨h2, h1⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩
  exacts [Or.inl h1, Or.inr (Or.inl (h1 ▸ x1 h2)), Or.inr (Or.inl (h1 ▸ x2 h2)), Or.inr (Or.inr h1.ge), Or.inr (Or.inr (h1 ▸ hn h2))]

/-- **The links of a cut, seen from the port of entry `a`**: two links at `a`, or one link at `a` and one from the other port to the port that `a` does not reach. -/
theorem ends (hk : ThreeOpen (k i)) (hN : i < N) (h : GrowthPair p q i a a') : (∃ b b', GrowthPair p q (i + 1) b b' ∧ G.Adj a b ∧ G.Adj a b' ∧ G.Adj a' b) ∨
    ∃ b b', GrowthPair p q (i + 1) b b' ∧ G.Adj a b ∧ G.Adj a' b' ∧ ¬ G.Adj a b' := by
  have := R.cut i hN
  rcases hk with hk | hk | hk <;> rw [hk] at this
  · exact Or.inl ⟨_, _, Or.inl ⟨rfl, rfl⟩, this _ _ h.left (Or.inl rfl), this _ _ h.left (Or.inr rfl), this _ _ h.right (Or.inl rfl)⟩
  · obtain ⟨x, x', y, y', h1, h2, h3, h4, h5, h6⟩ := this
    rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inr ⟨y, y', h2, h3, h4, h5⟩, Or.inr ⟨y', y, miss_swap h2, h4, h3, h6⟩]
  · obtain ⟨x, x', y, y', h1, h2, h3, h4, h5, h6⟩ := this
    rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl ⟨y, y', h2, h3, h4, h5⟩, Or.inr ⟨y, y', h2, h5, h4, h6⟩]

/-- Back over one link. -/
theorem cross (hN : i < N) (h : a = p i ∨ a = q i) (hb : b = p (i + 1) ∨ b = q (i + 1)) (hab : G.Adj a b)
    (P : GrowthPlan G B Kn a c U C) : GrowthPlan G B Kn b c U fun w => w s(a, b) + C w := by
  refine growth_cross (R.link hN h hb hab).symm fun _ => ?_
  refine P.mono (fun _ h => h.1) subset_rfl fun w _ => ?_
  rw [Sym2.eq_swap (a := b)]; linarith

variable [DecidableEq V]

/-- A walk through a part, then a plan. -/
theorem enter (hN : i < N) (h : GrowthPair p q i a a') (hK : ∀ w, Kn w → GrowthOk G B lo hi w) (P : GrowthPlan G B Kn a' c U C) :
    GrowthPlan G B Kn a c (U ∪ S i) fun w => 2 * Z i w - A i / 5000 - g i + C w :=
  ((R.walk hN h).mono hK subset_rfl fun _ _ => le_rfl).seq (U₂ := U) (fun _ => P.mono (fun _ h => h.1) subset_rfl fun w _ => by linarith) fun v hv => (Finset.mem_union.1 hv).symm

/-- Back over one link, then through the part that was left out. -/
theorem via (hN : i < N) (h : GrowthPair p q i a a') (hb : b = p (i + 1) ∨ b = q (i + 1)) (hab : G.Adj a b)
    (hK : ∀ w, Kn w → GrowthOk G B lo hi w) (P : GrowthPlan G B Kn a' c U C) :
    GrowthPlan G B Kn b c (U ∪ S i) fun w => w s(a, b) + (2 * Z i w - A i / 5000 - g i + C w) :=
  R.cross hN h.left hb hab (R.enter hN h hK P)

/-- **From any part to the end**, if the robot can go on from both ports of the last part. -/
theorem onward {e₁ : V} (F₀ : ThreeRowStop G B lo hi N S p q A g Z e₁) : ∀ d i, i + d = N → ∀ a a', GrowthPair p q i a a' → GrowthPlan G B (GrowthOk G B lo hi) a e₁ ((Finset.Icc i N).biUnion S) (threeRowOn G N p q A L g Z ω τ H i)
  | 0, i, hd, a, a', h => by
    obtain rfl : i = N := by omega
    refine (F₀ a h.left).mono (fun _ h => h) (by simp) fun w _ => ?_
    simp [threeRowOn]
  | d + 1, i, hd, a, a', h => by
    have hN : i < N := by omega
    have F := onward F₀ d (i + 1) (by omega)
    have o0 := R.pos i hN
    obtain ⟨t0, t1⟩ := R.up i hN
    refine growth_look (R.mem i hN.le a h.left) fun ν => ?_
    obtain ⟨b₀, hb₀, hab₀⟩ := R.start i hN a h.left
    obtain ⟨b, b', hb, hab, hbb⟩ := MissRow.near (G := G) hb₀ hab₀ ν
    by_cases hc : L i + ν s(a, b) ≤ 2 * ω i - ω i / 5000 - threeGain (ω i) (τ i) (L i) (g i)
    · refine ((R.round hN h).mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := (Finset.Icc (i + 1) N).biUnion S) (fun _ => ?_) fun v hv => growth_cover hN S hv
      refine growth_cross (R.link hN h.left hb.left hab) fun _ => ?_
      refine (F b b' hb).mono (fun _ h => h.1.1.1) subset_rfl fun w hw => ?_
      obtain ⟨⟨⟨hw, hν⟩, -⟩, -⟩ := hw
      rw [threeRowOn_succ hN]
      rw [← hν s(a, b) (Sym2.mem_mk_left a b)] at hc
      linarith [(miss_spec (R.pos i hN) (R.cap i hN) (fun hx hy hxy => (R.lim hN hw hx hy hxy).1) h hb).1]
    · refine ((R.walk hN h).mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := (Finset.Icc (i + 1) N).biUnion S) (fun ν' => ?_) fun v hv => growth_cover hN S hv
      obtain ⟨e₀, he₀, hae₀⟩ := R.start i hN a' h.right
      obtain ⟨e, e', he, hae, hee⟩ := MissRow.near (G := G) he₀ hae₀ ν'
      refine growth_cross (R.link hN h.right he.left hae) fun _ => ?_
      refine (F e e' he).mono (fun _ h => h.1.1.1) subset_rfl fun w hw => ?_
      obtain ⟨⟨⟨hw, hν⟩, hν'⟩, -⟩ := hw
      rw [threeRowOn_succ hN]
      rw [← hν' _ (Sym2.mem_mk_left a' e), ← hν' _ (Sym2.mem_mk_left a' e')] at hee
      rw [← hν _ (Sym2.mem_mk_left a b), ← hν _ (Sym2.mem_mk_left a b')] at hbb
      rw [← hν _ (Sym2.mem_mk_left a b)] at hc
      have all : ∀ {y}, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj a y → w s(a, b) ≤ w s(a, y) := fun hy hh => by
        rcases miss_port hb hy with rfl | rfl
        exacts [le_rfl, hbb hh]
      obtain ⟨y0, hy⟩ := R.least hN hw h he (all he.left) (all he.right) hee
      have l1 := R.lim hN hw h.right he.left hae
      have := threeRow_walk o0 t0 t1 (R.run i hN).posL (R.gain_nonneg hN) (not_le.1 hc) l1.2 y0 hy
      linarith

end ThreeRowCore

namespace ThreeRowRun

variable (R : ThreeRowRun G B lo hi N S p q A L g Z ω τ k H)

include R

theorem gain_nonneg (hi' : i ≤ N) : 0 ≤ g i := by
  have := (R.run i hi').posW
  unfold threeW at this; linarith

theorem mem (hi' : i ≤ N) (h : a = p i ∨ a = q i) : a ∈ B := by
  refine R.sub i hi' ?_
  rcases h with rfl | rfl
  exacts [(R.run i hi').memp, (R.run i hi').memq]

theorem link (hi' : i < N) (hx : a = p i ∨ a = q i) (hy : b = p (i + 1) ∨ b = q (i + 1)) (h : G.Adj a b) : BranchLink G B a b :=
  ⟨h, R.mem hi'.le hx, R.mem hi' hy⟩

theorem lim (hi' : i < N) (hw : GrowthOk G B lo hi w) (hx : a = p i ∨ a = q i) (hy : b = p (i + 1) ∨ b = q (i + 1)) (h : G.Adj a b) : ω i ≤ w s(a, b) ∧ w s(a, b) ≤ τ i := by
  obtain ⟨h1, h2⟩ := R.range i hi' a b hx hy h
  have := hw a b (R.link hi' hx hy h)
  exact ⟨h1.trans this.1, this.2.trans h2⟩

theorem walk (hi' : i ≤ N) (h : GrowthPair p q i a a') : GrowthPlan G B (GrowthOk G B lo hi) a a' (S i) fun w => 2 * Z i w - A i / 5000 - g i := by
  have e : (fun w => 2 * Z i w - A i / 5000 - g i) = growthThru (A i) (threeW (g i)) (Z i) := funext fun w => (threeRow_thru _ _ _ _).symm
  rw [e]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [(R.run i hi').thru, (R.run i hi').back]

theorem round (hi' : i ≤ N) (h : GrowthPair p q i a a') : GrowthPlan G B (GrowthOk G B lo hi) a a (S i) fun w => 2 * Z i w - A i / 5000 + L i := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [(R.run i hi').loop, (R.run i hi').pool]

theorem pair_last (h : GrowthPair p q N a a') : a = p N ∧ a' = p N := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨rfl, R.last.symm⟩, ⟨R.last.symm, rfl⟩]

/-- A row between two nodes in the sense of `ThreeRowCore`. -/
theorem core : ThreeRowCore G B lo hi N S p q A L g Z ω τ k H := by
  refine ⟨fun i hi => R.run i hi.le, fun i hi a h => R.mem hi h, R.pos, R.up, R.cut, fun i hi a h => ?_, R.range, R.cap⟩
  have c := R.cut i hi
  rcases R.kind i hi with e | e | e <;> rw [e] at c
  · exact ⟨_, Or.inl rfl, c _ _ h (Or.inl rfl)⟩
  · obtain ⟨x, x', y, y', h1, h2, h3, h4, -⟩ := c
    rcases miss_port h1 h with rfl | rfl
    exacts [⟨y, h2.left, h3⟩, ⟨y', h2.right, h4⟩]
  · obtain ⟨x, x', y, y', h1, h2, h3, -, h5, -⟩ := c
    rcases miss_port h1 h with rfl | rfl
    exacts [⟨y, h2.left, h3⟩, ⟨y, h2.left, h5⟩]

theorem stop : ThreeRowStop G B lo hi N S p q A g Z (p N) := fun a h => by
  rcases h with rfl | rfl
  · have := R.walk le_rfl (a := p N) (a' := q N) (Or.inl ⟨rfl, rfl⟩)
    rwa [← R.last] at this
  · exact R.walk le_rfl (Or.inr ⟨rfl, rfl⟩)

/-- What a cut counts, when `b` is the nearest port behind `a'` and `x` is at most each link at `a`. -/
theorem least (hi' : i < N) (hw : GrowthOk G B lo hi w) (h : GrowthPair p q i a a') (h' : GrowthPair p q (i + 1) b b') {x : ℝ} (x1 : G.Adj a b → x ≤ w s(a, b)) (x2 : G.Adj a b' → x ≤ w s(a, b'))
    (hn : G.Adj a' b' → w s(a', b) ≤ w s(a', b')) :
    ω i ≤ missCut G p q H ω i w ∧ (9 / 5 * ω i ≤ missCut G p q H ω i w ∨ x ≤ missCut G p q H ω i w ∨ w s(a', b) ≤ missCut G p q H ω i w) :=
  R.core.least hi' hw h h' x1 x2 hn

/-- **The links of a cut, seen from the port of entry `a`**: two links at `a`, or one link at `a` and one from the other port to the port that `a` does not reach. -/
theorem ends (hN : i < N) (h : GrowthPair p q i a a') : (∃ b b', GrowthPair p q (i + 1) b b' ∧ G.Adj a b ∧ G.Adj a b' ∧ G.Adj a' b) ∨
    ∃ b b', GrowthPair p q (i + 1) b b' ∧ G.Adj a b ∧ G.Adj a' b' ∧ ¬ G.Adj a b' :=
  R.core.ends (R.kind i hN) hN h

theorem ahead (hN : i < N) (h : GrowthPair p q i a a') : ∃ b, (b = p (i + 1) ∨ b = q (i + 1)) ∧ G.Adj a b := R.core.start i hN a h.left

/-- Back over one link. -/
theorem cross (hN : i < N) (h : a = p i ∨ a = q i) (hb : b = p (i + 1) ∨ b = q (i + 1)) (hab : G.Adj a b)
    (P : GrowthPlan G B Kn a c U C) : GrowthPlan G B Kn b c U fun w => w s(a, b) + C w :=
  R.core.cross hN h hb hab P

variable [DecidableEq V]

/-- A walk through a part, then a plan. -/
theorem enter (hN : i ≤ N) (h : GrowthPair p q i a a') (hK : ∀ w, Kn w → GrowthOk G B lo hi w) (P : GrowthPlan G B Kn a' c U C) :
    GrowthPlan G B Kn a c (U ∪ S i) fun w => 2 * Z i w - A i / 5000 - g i + C w :=
  ((R.walk hN h).mono hK subset_rfl fun _ _ => le_rfl).seq (U₂ := U) (fun _ => P.mono (fun _ h => h.1) subset_rfl fun w _ => by linarith) fun v hv => (Finset.mem_union.1 hv).symm

/-- Back over one link, then through the part that was left out. -/
theorem via (hN : i < N) (h : GrowthPair p q i a a') (hb : b = p (i + 1) ∨ b = q (i + 1)) (hab : G.Adj a b)
    (hK : ∀ w, Kn w → GrowthOk G B lo hi w) (P : GrowthPlan G B Kn a' c U C) :
    GrowthPlan G B Kn b c (U ∪ S i) fun w => w s(a, b) + (2 * Z i w - A i / 5000 - g i + C w) :=
  R.core.via hN h hb hab hK P

/-- **From end to end.** -/
theorem onward (d i : ℕ) (hd : i + d = N) (a a' : V) (h : GrowthPair p q i a a') : GrowthPlan G B (GrowthOk G B lo hi) a (p N) ((Finset.Icc i N).biUnion S) (threeRowOn G N p q A L g Z ω τ H i) :=
  R.core.onward R.stop d i hd a a' h

end ThreeRowRun

/-! ## There and back -/

section Back

variable [DecidableEq V]

/-- On from part `i` and back to `e`, when there are ways home from both ports. -/
def ThreeTwo (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (A g : ℕ → ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (ω τ : ℕ → ℝ) (H : ℝ) (e : V) (i : ℕ) : Prop :=
  ∀ a a', GrowthPair p q i a a' → ∀ Kn : (Sym2 V → ℝ) → Prop, (∀ w, Kn w → GrowthOk G B lo hi w) → ∀ (U : Finset V) (T : (Sym2 V → ℝ) → ℝ) (EA EB : ℝ), MissPast G B Kn a a' e U T EA EB →
    GrowthPlan G B Kn a e (U ∪ (Finset.Icc i N).biUnion S) fun w => T w + threeRest G N p q A g Z ω τ H i w

namespace ThreeRowCore

variable (R : ThreeRowCore G B lo hi N S p q A L g Z ω τ k H)

include R

/-- **One cut there and back, whatever its neighbours are**: it loses at most `τ - ω`. -/
theorem two (hk : ThreeOpen (k i)) (hN : i < N) (F : ThreeTwo G B lo hi N S p q A g Z ω τ H e (i + 1)) : ThreeTwo G B lo hi N S p q A g Z ω τ H e i := by
  intro a a' h Kn hK U T EA EB P
  obtain ⟨Q, p1, p2, hQ⟩ := P
  have o0 := R.pos i hN
  obtain ⟨t0, t1⟩ := R.up i hN
  have low : ∀ {w}, Kn w → ω i ≤ missCut G p q H ω i w := fun {w} hw =>
    (miss_spec (R.pos i hN) (R.cap i hN) (fun hx hy hxy => (R.lim hN (hK w hw) hx hy hxy).1) h (b := p (i + 1)) (b' := q (i + 1)) (Or.inl ⟨rfl, rfl⟩)).1
  refine growth_look (R.mem i hN.le a h.left) fun ν => ?_
  rcases R.ends hk hN h with ⟨b₀, b₀', hb₀, l1, l2, l3⟩ | ⟨b, b', hb, l1, l2, l3⟩
  · -- the port of entry has two links
    have adj : ∀ {y}, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj a y := fun hy => by
      rcases miss_port hb₀ hy with rfl | rfl <;> assumption
    obtain ⟨c, c', hc, hcc⟩ := growth_pick p q (i + 1) a ν
    by_cases hl : ν s(a, c) + ((ν s(a, c) + EB) + (ν s(a, c') + EB)) / 2 ≤ (EA + EB) / 2 + 2 * ω i + (τ i - ω i)
    · refine growth_cross (R.link hN h.left hc.left (adj hc.left)) fun ν₂ => ?_
      refine (F c c' hc _ (fun w hw => hK w hw.1.1) (U ∪ S i) (fun w => Q w + (2 * Z i w - A i / 5000 - g i) + ((ν s(a, c) + EB) + (ν s(a, c') + EB)) / 2) (ν s(a, c) + EB) (ν s(a, c') + EB)
        ⟨fun w => Q w + (2 * Z i w - A i / 5000 - g i), ?_, ?_, fun _ _ => le_rfl⟩).mono (fun _ h => h) (miss_cover hN S U) fun w hw => ?_
      · refine (R.via hN h hc.left (adj hc.left) (fun w hw => hK w hw.1.1) (p2.mono (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
        rw [hw.1.2 _ (Sym2.mem_mk_left a c)]; linarith
      · refine (R.via hN h hc.right (adj hc.right) (fun w hw => hK w hw.1.1) (p2.mono (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
        rw [hw.1.2 _ (Sym2.mem_mk_left a c')]; linarith
      · obtain ⟨⟨hw, hν⟩, -⟩ := hw
        rw [threeRest_succ hN, hν _ (Sym2.mem_mk_left a c)]
        linarith [hQ w hw, low hw]
    have hl := not_le.1 hl
    refine ((R.walk hN h).mono (fun w hw => hK w hw.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := U ∪ (Finset.Icc (i + 1) N).biUnion S) (fun ν₁ => ?_) (miss_cover' hN S U)
    obtain ⟨x, x', hx, hax, hxx⟩ := MissRow.near (G := G) hb₀.left l3 ν₁
    refine growth_cross (R.link hN h.right hx.left hax) fun ν₂ => ?_
    have hm : ∀ w, (((Kn w ∧ ∀ e, a ∈ e → w e = ν e) ∧ ∀ e, a' ∈ e → w e = ν₁ e) ∧ ∀ e, x ∈ e → w e = ν₂ e) → Kn w := fun w hw => hw.1.1.1
    refine (F x x' hx _ (fun w hw => hK w (hm w hw)) U (fun w => Q w + (min (ν s(a, x) + EA) (ν₁ s(a', x) + EB) + (ν s(a, x') + EA)) / 2) (min (ν s(a, x) + EA) (ν₁ s(a', x) + EB)) (ν s(a, x') + EA)
      ⟨Q, miss_better ?_ ?_, ?_, fun _ _ => le_rfl⟩).mono (fun _ h => h) subset_rfl fun w hw => ?_
    · refine (R.cross hN h.left hx.left (adj hx.left) (p1.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.1.1.2 _ (Sym2.mem_mk_left a x)]; linarith
    · refine (R.cross hN h.right hx.left hax (p2.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.1.2 _ (Sym2.mem_mk_left a' x)]; linarith
    · refine (R.cross hN h.left hx.right (adj hx.right) (p1.mono hm subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
      rw [hw.1.1.2 _ (Sym2.mem_mk_left a x')]; linarith
    · obtain ⟨⟨⟨hw, hν⟩, hν₁⟩, -⟩ := hw
      have ho := hK w hw
      rw [threeRest_succ hN]
      rw [← hν _ (Sym2.mem_mk_left a c), ← hν _ (Sym2.mem_mk_left a c')] at hl hcc
      rw [← hν₁ _ (Sym2.mem_mk_left a' x), ← hν₁ _ (Sym2.mem_mk_left a' x')] at hxx
      rw [← hν _ (Sym2.mem_mk_left a x), ← hν _ (Sym2.mem_mk_left a x'), ← hν₁ _ (Sym2.mem_mk_left a' x)]
      have all : ∀ {y}, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj a y → w s(a, c) ≤ w s(a, y) := fun hy _ => by
        rcases miss_port hc hy with rfl | rfl
        exacts [le_rfl, hcc]
      obtain ⟨-, hy⟩ := R.least hN ho h hx (all hx.left) (all hx.right) hxx
      have sum : w s(a, x) + w s(a, x') = w s(a, c) + w s(a, c') := by
        rcases miss_pair_eq hx hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [rfl, add_comm _ _]
      have z := R.lim hN ho h.right hx.left hax
      have := threeRow_rich o0 t1 hl (R.lim hN ho h.left hc.right (adj hc.right)).2 sum (R.lim hN ho h.left hx.right (adj hx.right)).2 z.1 z.2 hy
      linarith [hQ w hw]
  · -- the port of entry has one link
    by_cases hl : ν s(a, b) + ((ν s(a, b) + EB) + (τ i + EA)) / 2 ≤ (EA + EB) / 2 + 2 * ω i + (τ i - ω i)
    · refine growth_cross (R.link hN h.left hb.left l1) fun ν₂ => ?_
      refine (F b b' hb _ (fun w hw => hK w hw.1.1) (U ∪ S i) (fun w => Q w + (2 * Z i w - A i / 5000 - g i) + ((ν s(a, b) + EB) + (τ i + EA)) / 2) (ν s(a, b) + EB) (τ i + EA)
        ⟨fun w => Q w + (2 * Z i w - A i / 5000 - g i), ?_, ?_, fun _ _ => le_rfl⟩).mono (fun _ h => h) (miss_cover hN S U) fun w hw => ?_
      · refine (R.via hN h hb.left l1 (fun w hw => hK w hw.1.1) (p2.mono (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
        rw [hw.1.2 _ (Sym2.mem_mk_left a b)]; linarith
      · refine (R.via hN (miss_swap h) hb.right l2 (fun w hw => hK w hw.1.1) (p1.mono (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
        linarith [(R.lim hN (hK w hw.1.1) h.right hb.right l2).2]
      · obtain ⟨⟨hw, hν⟩, -⟩ := hw
        rw [threeRest_succ hN, hν _ (Sym2.mem_mk_left a b)]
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
        fun w => (Q w + ((ν s(a, b) + EA) + (ν₁ s(a', b') + EB)) / 2) + threeRest G N p q A g Z ω τ H (i + 1) w := by
      rcases miss_pair_eq hx hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact F _ _ hx _ (fun w hw => hK w (hm w hw)) U _ _ _ ⟨Q, q1, q2, fun _ _ => le_rfl⟩
      · exact F _ _ hx _ (fun w hw => hK w (hm w hw)) U _ _ _ ⟨Q, q2, q1, fun _ _ => by linarith⟩
    refine go.mono (fun _ h => h) subset_rfl fun w hw => ?_
    obtain ⟨⟨⟨hw, hν⟩, hν₁⟩, -⟩ := hw
    have ho := hK w hw
    rw [threeRest_succ hN]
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
    have := threeRow_poor o0 t1 hl (R.lim hN ho h.left hb.left l1).2 (R.lim hN ho h.right hx.left hax).1 z1 (R.lim hN ho h.right hb.right l2).2 hy
    linarith [hQ w hw]

end ThreeRowCore

namespace ThreeRowRun

variable (R : ThreeRowRun G B lo hi N S p q A L g Z ω τ k H)

include R

/-- **One cut there and back, whatever its neighbours are**: it loses at most `τ - ω`. -/
theorem two (hN : i < N) (F : ThreeTwo G B lo hi N S p q A g Z ω τ H e (i + 1)) : ThreeTwo G B lo hi N S p q A g Z ω τ H e i :=
  R.core.two (R.kind i hN) hN F

/-- **There and back.** -/
theorem turn (e : V) : ∀ d i, i + d = N → ThreeTwo G B lo hi N S p q A g Z ω τ H e i
  | 0, i, hd => by
    obtain rfl : i = N := by omega
    intro a a' h Kn hK U T EA EB P
    obtain ⟨rfl, rfl⟩ := R.pair_last h
    refine (R.enter le_rfl h hK P.home).mono (fun _ h => h) (by simp) fun w _ => ?_
    simp only [threeRest, Finset.Ico_self, Finset.sum_empty]; linarith
  | d + 1, i, hd => R.two (by omega) (turn e d (i + 1) (by omega))

end ThreeRowRun

/-! ## A row is a part, online -/

omit [DecidableEq V] in
theorem threeOpen_rev {κ : MissKind} (h : ThreeOpen κ) : ThreeOpen κ.rev := by
  rcases h with rfl | rfl | rfl
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

omit [DecidableEq V] in
/-- **The row read from the other end.** -/
theorem ThreeRowRun.rev (R : ThreeRowRun G B lo hi N S p q A L g Z ω τ k H) : ThreeRowRun G B lo hi N (fun j => S (N - j)) (fun j => q (N - j)) (fun j => p (N - j))
    (fun j => A (N - j)) (fun j => L (N - j)) (fun j => g (N - j)) (fun j => Z (N - j)) (fun j => ω (N - 1 - j)) (fun j => τ (N - 1 - j)) (fun j => (k (N - 1 - j)).rev) H where
  run i _ := by
    have h := R.run (N - i) (Nat.sub_le _ _)
    exact ⟨h.memq, h.memp, h.posA, h.posW, h.posL, h.back, h.thru, h.pool, h.loop⟩
  sub i _ := R.sub _ (Nat.sub_le _ _)
  first := by simpa using R.last.symm
  last := by simpa using R.first.symm
  pos i hi := R.pos _ (by omega)
  up i hi := R.up _ (by omega)
  cut i hi := miss_cut_rev hi (R.cut _ (by omega))
  kind i hi := threeOpen_rev (R.kind _ (by omega))
  range i hi x y hx hy hxy := by
    have e1 : N - i = N - 1 - i + 1 := by omega
    have e2 : N - (i + 1) = N - 1 - i := by omega
    simp only [e1, e2] at hx hy
    rw [Sym2.eq_swap (a := x)]
    exact R.range (N - 1 - i) (by omega) y x hy.symm hx.symm hxy.symm
  cap i hi := R.cap _ (by omega)

/-- From the first node of a row to the last one. -/
theorem ThreeRowRun.total (R : ThreeRowRun G B lo hi N S p q A L g Z ω τ k H) {g' : ℝ} (h1 : g' ≤ ∑ j ∈ Finset.range N, threeGain (ω j) (τ j) (L j) (g j) + g N) :
    GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p N) (growthNodes N S) (growthThru (growthAll N A ω) (threeW g') (missLow G N p q H ω Z)) := by
  refine (R.onward N 0 (by omega) _ _ (Or.inl ⟨rfl, rfl⟩)).mono (fun _ h => h) (growth_nodes_Icc N S).le fun w _ => ?_
  rw [threeRow_thru]
  refine le_trans (le_of_eq ?_) (sub_le_sub_left h1 _)
  simp only [threeRowOn, growthAll, missLow, ← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  ring

/-- A round trip through a row. -/
theorem ThreeRowRun.circle (R : ThreeRowRun G B lo hi N S p q A L g Z ω τ k H) : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S)
    fun w => 2 * missLow G N p q H ω Z w - growthAll N A ω / 5000 + threeLoop N g ω τ := by
  have hB : p 0 ∈ B := R.mem (Nat.zero_le _) (Or.inl rfl)
  have st : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) ∅ fun _ => 0 := growth_stay hB (by simp) fun _ _ => le_rfl
  refine ((R.turn (p 0) N 0 (by omega)) (p 0) (p 0) (Or.inl ⟨rfl, R.first⟩) _ (fun w hw => hw) ∅ (fun _ => 0) 0 0 (MissPast.single st)).mono (fun _ h => h)
    (by rw [Finset.empty_union]; exact (growth_nodes_Icc N S).le) fun w _ => ?_
  have h : ∑ j ∈ Finset.range N, (τ j - ω j + ω j / 5000) - ∑ j ∈ Finset.range (N + 1), g j ≤ threeLoop N g ω τ := le_max_right _ _
  refine le_trans (le_of_eq ?_) (add_le_add_right h _)
  simp only [threeRest, growthAll, missLow, ← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  ring

/-- **A row is a part**, online: with every gain `g' ≥ 0` that both directions reach. -/
theorem ThreeRowRun.join (R : ThreeRowRun G B lo hi N S p q A L g Z ω τ k H) {g' : ℝ} (h0 : 0 ≤ g') (h1 : g' ≤ ∑ j ∈ Finset.range N, threeGain (ω j) (τ j) (L j) (g j) + g N)
    (h2 : g' ≤ ∑ j ∈ Finset.range N, threeGain (ω j) (τ j) (L (j + 1)) (g (j + 1)) + g 0) :
    MixedRun G B lo hi (growthNodes N S) (p 0) (p N) (growthAll N A ω) (threeW g') (threeLoop N g ω τ) (missLow G N p q H ω Z) := by
  have o0 : 0 ≤ ∑ j ∈ Finset.range N, ω j := Finset.sum_nonneg fun j hj => (R.pos j (Finset.mem_range.1 hj)).le
  have mem : ∀ i ≤ N, p i ∈ growthNodes N S := fun i hi => Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (by omega), (R.run i hi).memp⟩
  have h2' : g' ≤ ∑ j ∈ Finset.range N, threeGain (ω (N - 1 - j)) (τ (N - 1 - j)) (L (N - j)) (g (N - j)) + g (N - N) := by
    rw [Nat.sub_self]
    refine h2.trans (le_of_eq (congrArg (· + g 0) ?_))
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    rw [show N - 1 - j + 1 = N - j by omega]
  have t := R.rev.total h2'
  have c := R.rev.circle
  have e : threeLoop N (fun j => g (N - j)) (fun j => ω (N - 1 - j)) (fun j => τ (N - 1 - j)) = threeLoop N g ω τ := by
    unfold threeLoop; rw [Finset.sum_range_reflect (fun j => τ j - ω j + ω j / 5000) N, growth_sum_rev N g]
  simp only [firstLinks_nodes_rev, e, firstLinks_all_rev, miss_low_rev, Nat.sub_zero, Nat.sub_self, ← R.first, ← R.last] at t c
  exact ⟨mem 0 (Nat.zero_le _), mem N le_rfl, add_nonneg (Finset.sum_nonneg fun j hj => (R.run j (by have := Finset.mem_range.1 hj; omega)).posA) o0,
    mul_nonneg (by norm_num) h0, le_max_left _ _, R.total h1, t, R.circle, c⟩

end Back

end Online

/-! ## Nested rows -/

section Nest

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ}

/-- **The layout of a row**: `MissFrame`, upper ends up to `τ i` with `2 ω ≤ τ ≤ 103/50 ω`, and every cut has four links, two links without a common port, or three links.  Nothing is asked of neighbouring cuts. -/
structure ThreeLayout (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (H ω τ : ℕ → ℝ) (k : ℕ → MissKind) (H' : ℝ) : Prop where
  frame : MissFrame G lo N S p q H ω k H'
  up : ∀ i < N, 2 * ω i ≤ τ i ∧ τ i ≤ 103 / 50 * ω i
  kind : ∀ i < N, ThreeOpen (k i)
  high : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → hi s(x, y) ≤ τ i

/-- **Nested rows with cuts of four links, pairs and three links in any order.**  A part is one of `EstimatesMissingLinks.MissPart`, or a row of parts.  The numbers: `A` (lower weight of all cuts), `L` (what a round
trip costs more than `2 Z - A / 5000`), `g` (what a walk costs less), `H` (what links from outside weigh at least), `Z` (offline bound).  Besides `MissFrame.heavy` and `cap` the only condition on the weights is that the row keeps a gain `g' ≥ 0`. -/
inductive ThreePart (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → ℝ → ℝ → ℝ → ((Sym2 V → ℝ) → ℝ) → Prop
  | old {S : Finset V} {p q : V} {A L H : ℝ} {Z : (Sym2 V → ℝ) → ℝ} (h : MissPart G lo hi S p q A L H Z) : ThreePart G lo hi S p q A L (2 / 3 * L) H Z
  | row {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g H : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {ω τ : ℕ → ℝ} {k : ℕ → MissKind} {H' g' : ℝ}
      (X : ThreeLayout G lo hi N S p q H ω τ k H') (h : ∀ i, i ≤ N → ThreePart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (H i) (Z i)) (h0 : 0 ≤ g')
      (h1 : g' ≤ ∑ j ∈ Finset.range N, threeGain (ω j) (τ j) (L j) (g j) + g N) (h2 : g' ≤ ∑ j ∈ Finset.range N, threeGain (ω j) (τ j) (L (j + 1)) (g (j + 1)) + g 0) :
      ThreePart G lo hi (growthNodes N S) (p 0) (p N) (growthAll N A ω) (threeLoop N g ω τ) g' H' (missLow G N p q H' ω Z)

/-- **What holds for every part**: the plans, the offline bound, `Z ≤ 2 A`, and `Z` reads only links inside the part. -/
theorem ThreePart.main {S : Finset V} {p q : V} {A L g H : ℝ} {Z : (Sym2 V → ℝ) → ℝ} (h : ThreePart G lo hi S p q A L g H Z) :
    (∀ B, S ⊆ B → MixedRun G B lo hi S p q A (threeW g) L Z) ∧ GrowthOff G S lo hi S p q H Z ∧ (∀ w, GrowthOk G S lo hi w → Z w ≤ 2 * A) ∧ MixedLocal G S Z := by
  induction h with
  | @old S p q A L H Z h =>
    rw [show threeW (2 / 3 * L) = middleW L by unfold threeW middleW; ring]
    exact h.main
  | @row N S p q A L g H Z ω τ k H' g' X h h0 h1 h2 ih =>
    have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => by have := (ih i hi).1 _ subset_rfl; exact ⟨this.memp, this.memq⟩
    refine ⟨fun B hB => ?_, X.frame.off hm (fun i hi => (ih i hi).2.1) fun i hi => (ih i hi).2.2.2, fun w hw => ?_, miss_low_local hm fun i hi => (ih i hi).2.2.2⟩
    · have R : ThreeRowRun G B lo hi N S p q A L g Z ω τ k H' :=
        ⟨fun i hi => (ih i hi).1 B ((growth_sub hi S).trans hB), fun i hi => (growth_sub hi S).trans hB, X.frame.first, X.frame.last, X.frame.pos, X.up, X.frame.cut, X.kind,
          fun i hi x y hx hy h => ⟨X.frame.low i hi x y hx hy h, X.high i hi x y hx hy h⟩, X.frame.cap⟩
      exact R.join h0 h1 h2
    · unfold missLow growthAll
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      refine add_le_add (Finset.sum_le_sum fun j hj => ?_) (Finset.sum_le_sum fun j _ => (min_le_right _ _).trans (min_le_right _ _))
      have hj : j ≤ N := by have := Finset.mem_range.1 hj; omega
      exact (ih j hj).2.2.1 w fun a b hab => hw a b ⟨hab.1, growth_sub hj S hab.2.1, growth_sub hj S hab.2.2⟩

/-- With parts of `EstimatesMissingLinks` every cut keeps a gain. -/
theorem threeGain_miss {o t L : ℝ} (h0 : 0 < o) (t1 : t ≤ 103 / 50 * o) : 0 ≤ threeGain o t L (2 / 3 * L) := by
  unfold threeGain
  have m1 := le_max_left (2 / 3 * L - (t - 2 * o)) ((4 * o - t + 2 / 3 * L - 2 * L) / 3)
  have m2 := le_max_right (2 / 3 * L - (t - 2 * o)) ((4 * o - t + 2 / 3 * L - 2 * L) / 3)
  rcases le_total L (o / 2) with h | h <;> linarith

/-- **One level, parts of any weight**: a row of any length whose parts are any parts of `EstimatesMissingLinks`, and whose cuts have four links, are pairs or have three links in any order, is a part. -/
theorem threeRow_level {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L H : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {ω τ : ℕ → ℝ} {k : ℕ → MissKind} {H' : ℝ}
    (X : ThreeLayout G lo hi N S p q H ω τ k H') (h : ∀ i, i ≤ N → MissPart G lo hi (S i) (p i) (q i) (A i) (L i) (H i) (Z i)) :
    ThreePart G lo hi (growthNodes N S) (p 0) (p N) (growthAll N A ω) (threeLoop N (fun i => 2 / 3 * L i) ω τ) 0 H' (missLow G N p q H' ω Z) := by
  have l0 : ∀ i ≤ N, 0 ≤ 2 / 3 * L i := fun i hi => mul_nonneg (by norm_num) ((h i hi).main.1 _ subset_rfl).posL
  refine .row (L := L) X (fun i hi => .old (h i hi)) le_rfl (add_nonneg (Finset.sum_nonneg fun j hj => ?_) (l0 N le_rfl)) (add_nonneg (Finset.sum_nonneg fun j hj => ?_) (l0 0 (Nat.zero_le _))) <;>
    exact threeGain_miss (X.frame.pos j (Finset.mem_range.1 hj)) (X.up j (Finset.mem_range.1 hj)).2

/-- **Nested rows of this file with nodes `S`** from `p` to `q`. -/
def ThreeChain (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) : Prop := ∃ A L g H Z, ThreePart G lo hi S p q A L g H Z

/-- **A plan for nested rows**, from one end to the other. -/
theorem ThreeChain.plan {S : Finset V} {p q : V} (h : ThreeChain G lo hi S p q) (h0 : ∀ a b, BranchLink G S a b → 0 ≤ lo s(a, b)) :
    ∃ T, ModesPlan G (GrowthOk G S lo hi) S p q growthRatio T := by
  obtain ⟨A, L, g, H, Z, h⟩ := h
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

/-- The graph with its announced intervals consists of nested rows of this file from `s` to `t`. -/
def ThreeNested (K : Known) : Prop := ThreeChain K.G K.lo K.hi Finset.univ K.s K.t

/-- A block of `EstimatesMissingLinks`, or nested rows of this file from its entry to its exit. -/
def ThreeBlock (K : Known) (B : Finset (Fin K.n)) (g e : Fin K.n) : Prop := MissBlock K B g e ∨ ThreeChain K.G K.lo K.hi B g e

theorem threeRow_plan_block {K : Known} {B : Finset (Fin K.n)} {g e : Fin K.n} (h : ThreeChain K.G K.lo K.hi B g e) :
    ∃ T, ModesPlan K.G (fun w => ∀ e ∈ K.G.edgeSet, K.lo e ≤ w e ∧ w e ≤ K.hi e) B g e growthRatio T := by
  obtain ⟨T, hT⟩ := h.plan fun a b hab => (K.lo_pos _ hab.1).le
  exact ⟨T, hT.online, hT.tour, fun w hw => hT.cost w fun a b hab => hw _ hab.1⟩

theorem threeRow_global {K : Known} (h : ThreeNested K) : ∃ T, ModesGlobal K growthRatio T := by
  obtain ⟨W, hW⟩ := threeRow_plan_block h
  have hR : BranchLink K.G Finset.univ = K.G.Adj := by
    funext a b; simp [BranchLink]
  have hM : ∀ T, IsTour K T ↔ ModesTour K.G Finset.univ K.s K.t T := fun T =>
    ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩,
      fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
  exact ⟨W, hW.online, fun w => (hM _).2 (hW.tour w), fun w hw P hP => hW.cost w hw P ((hM P).1 hP)⟩

theorem threeRow_layout_plan {K : Known} {C : BranchLayout K.n} (hC : BranchTree K C) (h : ∀ j, ThreeBlock K (C.block j) (C.gate j) (C.exit K.s K.t j)) :
    ∃ T, ModesGlobal K growthRatio T := by
  have hβ := growthRatio_bounds.1
  refine modes_compose hC (by linarith) fun j => ?_
  have hg := C.gate_mem j
  have he := hC.exit_mem j
  rcases h j with (((hs | hl) | hl) | hl) | hl
  · exact chords_small (chords_tour_small hs hg he) hg (by
      rcases hs with ⟨a, b, -, hs⟩ | hs
      · rw [hs]; exact Finset.card_le_two
      · omega) hβ.le fun w hw a b hab => (K.lo_pos _ hab.1).trans_le (hw _ hab.1).1
  · exact mixed_plan_block hl
  · exact middle_plan_block hl
  · exact miss_plan_block hl
  · exact threeRow_plan_block hl

/-- **Nested rows with full, pair and three-link cuts in any order**: `growthRule` has ratio at most `2 - 1/10000`, for any number of nodes, any depth and all true weights. -/
theorem threeRow_nested (h : ThreeNested I.known) : ratio growthRule I ≤ 2 - 1 / 10000 :=
  ((growthRule_of_plan I).2.2 (threeRow_global h)).trans (min_le_right _ _)

/-- **Trees of blocks**: the same ratio.  A block may also be one of `EstimatesMissingLinks`. -/
theorem threeRow_tree {C : BranchLayout I.known.n} (hC : BranchTree I.known C) (h : ∀ j, ThreeBlock I.known (C.block j) (C.gate j) (C.exit I.known.s I.known.t j)) :
    ratio growthRule I ≤ 2 - 1 / 10000 :=
  ((growthRule_of_plan I).2.2 (threeRow_layout_plan hC h)).trans (min_le_right _ _)

/-- **The instances of this file and of `EstimatesMissingLinks`, all together.** -/
def ThreeTree (K : Known) : Prop :=
  ThreeNested K ∨ MissTree K ∨ ∃ C : BranchLayout K.n, BranchTree K C ∧ ∀ j, ThreeBlock K (C.block j) (C.gate j) (C.exit K.s K.t j)

/-- **No family of these trees proves row E2 at `ϑ = 2`**: a bound that some of these instances force on every strategy is at most `2 - 1/10000`. -/
theorem threeRow_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, ThreeTree I.known ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 10000 := by
  obtain ⟨I, h1, h2⟩ := h growthRule fun I => (growthRule_of_plan I).1
  rcases h1 with h | h | ⟨C, hC, h⟩
  · exact h2.trans (threeRow_nested h)
  · rcases h with h | (h | h | ⟨C, hC, h⟩) | ⟨C, hC, h⟩
    exacts [h2.trans (missRule_nested h), h2.trans (middleRule_nested h), h2.trans (mixedRule_nested h), h2.trans (middleRule_tree hC h), h2.trans (missRule_tree hC h)]
  · exact h2.trans (threeRow_tree hC h)

end Rule

/-! ## The instances exist -/

section Copy

variable {V V' : Type} [DecidableEq V] [DecidableEq V']

omit [DecidableEq V'] in
/-- A copy of a layout inside another graph. -/
theorem ThreeLayout.copy (f : V ↪ V') {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V}
    {H ω τ : ℕ → ℝ} {k : ℕ → MissKind} {H' : ℝ} (X : ThreeLayout G lo hi N S p q H ω τ k H') (hp : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i)
    (hf : ∀ x ∈ growthNodes N S, ∀ y ∈ growthNodes N S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) :
    ThreeLayout G' lo' hi' N (fun i => (S i).map f) (fun i => f (p i)) (fun i => f (q i)) H ω τ k H' := by
  have Y := X.frame
  have port : ∀ {i x}, i ≤ N → (x = p i ∨ x = q i) → x ∈ growthNodes N S := fun hi hx => growth_sub hi S (by
    rcases hx with rfl | rfl
    exacts [(hp _ hi).1, (hp _ hi).2])
  have out : ∀ {i : ℕ} {x' : V'}, (x' = f (p i) ∨ x' = f (q i)) → ∃ x, x' = f x ∧ (x = p i ∨ x = q i) := fun h => by
    rcases h with rfl | rfl
    exacts [⟨_, rfl, Or.inl rfl⟩, ⟨_, rfl, Or.inr rfl⟩]
  have adj : ∀ {i x y}, i < N → (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → (G'.Adj (f x) (f y) ↔ G.Adj x y) := fun hi hx hy => (hf _ (port hi.le hx) _ (port hi hy)).1
  refine ⟨⟨Y.some, congrArg f Y.first, congrArg f Y.last, Y.pos, fun i hi => miss_cut_copy f (Y.cut i hi) (adj hi), fun i hi x' y' hx hy hxy => ?_, fun i hi j hj hij => ?_,
    fun i j hij hj x' hx y' hy hxy => ?_, Y.heavy, Y.cap⟩, X.up, X.kind, fun i hi x' y' hx hy hxy => ?_⟩
  · obtain ⟨x, rfl, kx⟩ := out hx
    obtain ⟨y, rfl, ky⟩ := out hy
    have h := (adj hi kx ky).1 hxy
    rw [((hf _ (port hi.le kx) _ (port hi ky)).2 h).1]
    exact Y.low i hi x y kx ky h
  · exact (Finset.disjoint_map f).2 (Y.apart i hi j hj hij)
  · obtain ⟨x, kx, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨y, ky, rfl⟩ := Finset.mem_map.1 hy
    obtain ⟨h1, h2, h3⟩ := Y.only i j hij hj x kx y ky ((hf _ (growth_sub (by omega) S kx) _ (growth_sub hj S ky)).1.1 hxy)
    exact ⟨h1, h2.imp (congrArg f) (congrArg f), h3.imp (congrArg f) (congrArg f)⟩
  · obtain ⟨x, rfl, kx⟩ := out hx
    obtain ⟨y, rfl, ky⟩ := out hy
    have h := (adj hi kx ky).1 hxy
    rw [((hf _ (port hi.le kx) _ (port hi ky)).2 h).2]
    exact X.high i hi x y kx ky h

/-- A copy of nested rows inside another graph. -/
theorem ThreePart.copy (f : V ↪ V') {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} {S : Finset V} {p q : V} {A L g H : ℝ}
    {Z : (Sym2 V → ℝ) → ℝ} (h : ThreePart G lo hi S p q A L g H Z) : (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧
      (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → ∃ Z', ThreePart G' lo' hi' (S.map f) (f p) (f q) A L g H Z' := by
  induction h with
  | old h =>
    intro hf
    obtain ⟨Z', hZ'⟩ := h.copy f hf
    exact ⟨Z', .old hZ'⟩
  | @row N S p q A L g H Z ω τ k H' g' X h h0 h1 h2 ih =>
    intro hf
    have hp : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => by
      have := (h i hi).main.1 _ subset_rfl; exact ⟨this.memp, this.memq⟩
    choose! Z' hZ' using fun i (hi : i ≤ N) => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)
    rw [firstLinks_nodes_map]
    exact ⟨_, ThreePart.row (p := fun i => f (p i)) (q := fun i => f (q i)) (X.copy f hp hf) hZ' h0 h1 h2⟩

end Copy

/-- The box consists of nested rows of this file with the numbers `L` and `g`, links from outside weigh at least `H`, and all intervals are `[ℓ, u]` with `0 < ℓ ≤ u ≤ 2 ℓ`. -/
def ThreeGood (X : GrowthBox) (L g H : ℝ) : Prop :=
  (∃ A Z, @ThreePart X.V X.dec X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) A L g H Z) ∧
    (∀ a b, X.G.Adj a b → 0 < X.lo s(a, b) ∧ X.lo s(a, b) ≤ X.hi s(a, b) ∧ X.hi s(a, b) ≤ 2 * X.lo s(a, b)) ∧ X.port false ≠ X.port true

/-- **Which cuts may be of which kind** in a row with `M` boxes: the first and the last cut have all links (there one part is a single node); every other cut has all links, is a pair or has three links. -/
def ThreePattern (M : ℕ) (κ : ℕ → MissKind) : Prop := ∀ i ≤ M, κ i = .full ∨ (ThreeOpen (κ i) ∧ 1 ≤ i ∧ i < M)

section Boxes

variable {M : ℕ} {X : Fin M → GrowthBox}

/-- **A row of good boxes is good**: `M + 1` cuts with lower ends in `[ω, lam ω]`, in any pattern.  Its numbers are `L' = max 0 ((M + 1) (2 lam ω - ω + ω / 5000) - ∑ g)` and `g' = threeGain … 0 0 + ∑ threeGain … L g`, if
the latter is not negative. -/
theorem threeBox_good {L g H : Fin M → ℝ} (h : ∀ j, ThreeGood (X j) (L j) (g j) (H j)) {ω H' lam : ℝ} (h0 : 0 < ω) (hH : ∀ j, H j ≤ ω) (hl : 1 ≤ lam ∧ lam ≤ 103 / 100)
    {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ lam) {κ : ℕ → MissKind} (hκ : ThreePattern M κ) (hH' : 9 / 5 * ω ≤ H')
    (hg : 0 ≤ threeGain ω (2 * lam * ω) 0 0 + ∑ j, threeGain ω (2 * lam * ω) (L j) (g j)) :
    ThreeGood (missBox X ω c κ) (max 0 ((M + 1) * (2 * lam * ω - ω + ω / 5000) - ∑ j, g j)) (threeGain ω (2 * lam * ω) 0 0 + ∑ j, threeGain ω (2 * lam * ω) (L j) (g j)) H' := by
  have cω : ∀ e, ω ≤ c e * ω ∧ c e * ω ≤ lam * ω := fun e => ⟨by nlinarith [(hc e).1], mul_le_mul_of_nonneg_right (hc e).2 h0.le⟩
  refine ⟨?_, fun u v huv => ?_, fun h => by cases h⟩
  swap
  · show 0 < mixedGlue (fun j => (X j).lo) (fun e => c e * ω) s(u, v) ∧ mixedGlue (fun j => (X j).lo) (fun e => c e * ω) s(u, v) ≤ mixedGlue (fun j => (X j).hi) (fun e => 2 * (c e * ω)) s(u, v) ∧
      mixedGlue (fun j => (X j).hi) (fun e => 2 * (c e * ω)) s(u, v) ≤ 2 * mixedGlue (fun j => (X j).lo) (fun e => c e * ω) s(u, v)
    rcases miss_adj_sub (show missAdj X κ u v from huv) with ⟨j, x, y, rfl, rfl, hxy⟩ | ⟨-, -, hh⟩
    · rw [mixedGlue_in, mixedGlue_in]; exact (h j).2.1 x y hxy
    · have ne : growthPos u ≠ growthPos v := by omega
      rw [mixedGlue_out _ _ ne, mixedGlue_out _ _ ne]
      have := (cω s(u, v)).1
      exact ⟨by linarith, by linarith, le_rfl⟩
  let fR : Fintype (GrowthSum X) := (missBox X ω c κ).fin
  let dR : DecidableEq (GrowthSum X) := (missBox X ω c κ).dec
  let G : SimpleGraph (GrowthSum X) := (missBox X ω c κ).G
  let l : Sym2 (GrowthSum X) → ℝ := mixedGlue (fun j => (X j).lo) fun e => c e * ω
  let u' : Sym2 (GrowthSum X) → ℝ := mixedGlue (fun j => (X j).hi) fun e => 2 * (c e * ω)
  let S : ℕ → Finset (GrowthSum X) := fun i => Finset.univ.filter fun u : GrowthSum X => growthPos (X := X) u = i
  have hS : ∀ i u, u ∈ S i ↔ growthPos u = i := fun i u => by simp [S]
  have node : ∀ v, ThreePart G l u' {v} v v 0 0 0 0 fun _ => 0 := fun v => by
    have := ThreePart.old (MissPart.middle (.node (G := G) (lo := l) (hi := u') v))
    rwa [mul_zero] at this
  have parts : ∀ i, ∃ a L' g' h' z, (i ≤ M + 1 → ThreePart G l u' (S i) (firstDoor X false i) (firstDoor X true i) a L' g' h' z ∧ h' ≤ ω) ∧ (∀ j : Fin M, i = j + 1 → L' = L j ∧ g' = g j) ∧
      (i = 0 ∨ i = M + 1 → L' = 0 ∧ g' = 0) := fun i => by
    by_cases hi : i ≤ M + 1
    · rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · refine ⟨0, 0, 0, 0, fun _ => 0, fun _ => ⟨?_, h0.le⟩, fun j hj => by omega, fun _ => ⟨rfl, rfl⟩⟩
        have e : S 0 = {Sum.inl false} := by
          ext u; rw [hS]; rcases u with (_ | _) | ⟨j, x⟩ <;> simp [growthPos]
        rw [e]; exact node _
      · refine ⟨0, 0, 0, 0, fun _ => 0, fun _ => ⟨?_, h0.le⟩, fun j hj => by have := j.isLt; omega, fun _ => ⟨rfl, rfl⟩⟩
        have e : S (M + 1) = {Sum.inl true} := by
          ext u; rw [hS]; rcases u with (_ | _) | ⟨j, x⟩ <;> simp [growthPos]; exact fun h => absurd h (Nat.ne_of_lt j.isLt)
        rw [e, firstLinks_door_last, firstLinks_door_last]; exact node _
      · obtain ⟨⟨a, z, hP⟩, -, -⟩ := h j
        let fj := (X j).fin
        let dj := (X j).dec
        let f : (X j).V ↪ GrowthSum X := ⟨fun x => Sum.inr ⟨j, x⟩, fun x y h => by simpa using h⟩
        obtain ⟨z', hz'⟩ := hP.copy f (G' := G) (lo' := l) (hi' := u') fun x _ y _ => by
          refine ⟨⟨fun hh => ?_, fun hh => Or.inl ⟨j, x, y, rfl, rfl, hh⟩⟩, fun _ => ⟨mixedGlue_in _ _ j x y, mixedGlue_in _ _ j x y⟩⟩
          rcases miss_adj_sub (show missAdj X κ _ _ from hh) with ⟨j', x', y', e1, e2, e3⟩ | ⟨-, -, e3⟩
          · have e1 : (⟨j, x⟩ : Σ j, (X j).V) = ⟨j', x'⟩ := Sum.inr.inj e1
            have e2 : (⟨j, y⟩ : Σ j, (X j).V) = ⟨j', y'⟩ := Sum.inr.inj e2
            cases e1; cases e2; exact e3
          · have : growthPos (f x) = growthPos (f y) := rfl
            omega
        refine ⟨a, L j, g j, H j, z', fun _ => ⟨?_, hH j⟩, fun j' hj => ?_, fun hj => by have := j.isLt; omega⟩
        · have e : S (j + 1) = Finset.univ.map f := by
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
        · obtain rfl : j = j' := Fin.ext (by omega)
          exact ⟨rfl, rfl⟩
    · exact ⟨0, 0, 0, 0, fun _ => 0, fun h => absurd h hi, fun j hj => by have := j.isLt; omega, fun _ => ⟨rfl, rfl⟩⟩
  choose a L' g' h' z hP hj hn using parts
  have base := (firstLinks_box_layout h0 (fun i hi => (hP i hi).2) (fun i _ => hS i) (g := (growthRow X ω).G) (l := (growthRow X ω).lo) (u' := (growthRow X ω).hi)
    (fun _ _ => Iff.rfl) (fun _ _ => rfl) fun _ _ => rfl).base
  have pos : ∀ {i x y}, i < M + 1 → (x = firstDoor X false i ∨ x = firstDoor X true i) → (y = firstDoor X false (i + 1) ∨ y = firstDoor X true (i + 1)) → growthPos x ≠ growthPos y := fun {i x y} hi hx hy => by
    have px : growthPos x = i := by rcases hx with rfl | rfl <;> exact (firstLinks_door_pos _ hi.le).1
    have py : growthPos y = i + 1 := by rcases hy with rfl | rfl <;> exact (firstLinks_door_pos _ hi).1
    omega
  have K : ThreeLayout G l u' (M + 1) S (firstDoor X false) (firstDoor X true) h' (fun _ => ω) (fun _ => 2 * lam * ω) κ H' := by
    refine ⟨⟨base.some, base.first, base.last, fun _ _ => h0, fun i hi => miss_box_cut_of (fun i hi => (hκ i hi).imp id fun h => Or.inr (Or.inr h.2)) (fun j => (h j).2.2) (fun _ _ => Iff.rfl) (Nat.le_of_lt_succ hi),
      fun i hi x y hx hy _ => ?_, base.apart, fun i j hij hj x hx y hy hxy => base.only i j hij hj x hx y hy (miss_adj_sub hxy), base.heavy, fun _ _ => hH'⟩,
      fun _ _ => ⟨by nlinarith [hl.1], by nlinarith [hl.2]⟩, fun i hi => (hκ i (by omega)).elim Or.inl And.left, fun i hi x y hx hy _ => ?_⟩
    · rw [show l s(x, y) = c s(x, y) * ω from mixedGlue_out _ _ (pos hi hx hy)]
      exact (cω _).1
    · rw [show u' s(x, y) = 2 * (c s(x, y) * ω) from mixedGlue_out _ _ (pos hi hx hy)]
      linarith [(cω s(x, y)).2]
  have s1 : ∑ i ∈ Finset.range M, threeGain ω (2 * lam * ω) (L' (i + 1)) (g' (i + 1)) = ∑ j, threeGain ω (2 * lam * ω) (L j) (g j) := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun j _ => by rw [(hj _ j rfl).1, (hj _ j rfl).2]
  have s2 : ∑ i ∈ Finset.range M, g' (i + 1) = ∑ j, g j := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun j _ => (hj _ j rfl).2
  obtain ⟨n1, n2⟩ := hn 0 (Or.inl rfl)
  obtain ⟨n3, n4⟩ := hn (M + 1) (Or.inr rfl)
  have := ThreePart.row (g' := threeGain ω (2 * lam * ω) 0 0 + ∑ j, threeGain ω (2 * lam * ω) (L j) (g j)) K (fun i hi => (hP i hi).1) hg
    (by rw [Finset.sum_range_succ', s1, n1, n2, n4]; linarith) (by rw [Finset.sum_range_succ, s1, n2, n3, n4]; linarith)
  have eL : threeLoop (M + 1) g' (fun _ => ω) (fun _ => 2 * lam * ω) = max 0 ((M + 1) * (2 * lam * ω - ω + ω / 5000) - ∑ j, g j) := by
    have e : ∑ j ∈ Finset.range (M + 1 + 1), g' j = ∑ j, g j := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ', s2, n2, n4]; ring
    unfold threeLoop
    rw [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; rfl
  rw [firstLinks_box_nodes fun i _ => hS i, firstLinks_door_zero, firstLinks_door_last, eL] at this
  exact ⟨_, _, this⟩

end Boxes

/-- A copy of a good box, inside any graph on `Fin m`. -/
theorem ThreeGood.chain {X : GrowthBox} {L g H : ℝ} (h : ThreeGood X L g H) {m : ℕ} (e : X.V ≃ Fin m) {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ}
    (h1 : ∀ a b, G.Adj (e a) (e b) ↔ X.G.Adj a b) (h2 : ∀ a b, lo s(e a, e b) = X.lo s(a, b) ∧ hi s(e a, e b) = X.hi s(a, b)) :
    ThreeChain G lo hi Finset.univ (e (X.port false)) (e (X.port true)) := by
  obtain ⟨⟨A, Z, hP⟩, -, -⟩ := h
  let fX := X.fin
  let dX := X.dec
  obtain ⟨Z', hZ'⟩ := hP.copy e.toEmbedding (G' := G) (lo' := lo) (hi' := hi) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩
  exact ⟨A, L, g, H, Z', by simpa using hZ'⟩

/-- A copy of a good box is an instance of this file. -/
theorem ThreeGood.nested {X : GrowthBox} {L g H : ℝ} (h : ThreeGood X L g H) {K : Known} (hK : FirstCopy X K) : ThreeNested K := by
  obtain ⟨e, h1, h2, h3, h4⟩ := hK
  unfold ThreeNested
  rw [h3, h4]
  exact h.chain e h1 h2

/-! ## Levels of every depth -/

/-- **Levels.**  Level `0` is a single link `[1, 2]`.  A box of level `n + 1` is a row of `m` boxes of level `n`, which may differ; its cuts follow any `ThreePattern`, each row its own, and every link has a lower
end of its own in `[o n, 1001/1000 o n]`, and twice that as upper end. -/
inductive ThreeLevels (m : ℕ) (o : ℕ → ℝ) : ℕ → GrowthBox → Prop
  | zero : ThreeLevels m o 0 (missBox (M := 0) (fun j => j.elim0) 1 (fun _ => 1) fun _ => .full)
  | succ {n : ℕ} {X : Fin m → GrowthBox} (h : ∀ j, ThreeLevels m o n (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ 1001 / 1000) {κ : ℕ → MissKind} (hκ : ThreePattern m κ) :
      ThreeLevels m o (n + 1) (missBox X (o n) c κ)

/-- **The condition on the weights**: rows of at most `250` boxes, or weights that grow from level to level by a factor outside `(9/10 m, 11/10 (m + 1))`. -/
def ThreeGrowth (m : ℕ) (o : ℕ → ℝ) : Prop := m ≤ 250 ∨ ∀ n, o (n + 1) ≤ 9 / 10 * m * o n ∨ 11 / 10 * (m + 1) * o n ≤ o (n + 1)

/-- What is kept from level to level in short rows: the parts are light against the next cuts, or a walk gains enough. -/
def ThreeShort (m : ℕ) (o L g : ℝ) : Prop := 0 ≤ g ∧ ((m + 1) * L ≤ m * o ∨ o ≤ 3 * (m + 1) * g)

/-- What is kept in rows of any length, if the weights do not grow at the critical rate. -/
def ThreeLong (o L g : ℝ) : Prop := 0 ≤ g ∧ (L ≤ 23 / 25 * o ∨ o ≤ 20 * g)

theorem threeGain_ge (o L g : ℝ) : g - 11 / 5000 * o ≤ threeGain o (2 * (1001 / 1000) * o) L g ∧ (1998 / 1000 * o + g - 2 * L) / 3 - o / 5000 ≤ threeGain o (2 * (1001 / 1000) * o) L g := by
  unfold threeGain
  have m1 := le_max_left (g - (2 * (1001 / 1000) * o - 2 * o)) ((4 * o - 2 * (1001 / 1000) * o + g - 2 * L) / 3)
  have m2 := le_max_right (g - (2 * (1001 / 1000) * o - 2 * o)) ((4 * o - 2 * (1001 / 1000) * o + g - 2 * L) / 3)
  constructor <;> linarith

/-- One box in a short row; `r = 1 / (m + 1)`. -/
theorem threeShort_gain {m : ℕ} {o L g r : ℝ} (h0 : 0 < o) (r0 : 0 < r) (hr : (m + 1) * r = 1) (h : ThreeShort m o L g) :
    (r / 3 - 11 / 5000) * o ≤ threeGain o (2 * (1001 / 1000) * o) L g ∧ (m * r - 33 / 5000 * m) * o ≤ 3 * m * threeGain o (2 * (1001 / 1000) * o) L g + g := by
  obtain ⟨g1, g2⟩ := threeGain_ge o L g
  obtain ⟨g0, h⟩ := h
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ro : 0 < r * o := mul_pos r0 h0
  have key : (r / 3 - 11 / 5000) * o ≤ threeGain o (2 * (1001 / 1000) * o) L g := by
    rcases h with h | h
    · have : L ≤ (1 - r) * o := by
        have h' := mul_le_mul_of_nonneg_left h r0.le
        have e1 : r * ((m + 1) * L) = L := by linear_combination L * hr
        have e2 : r * (m * o) = (1 - r) * o := by linear_combination o * hr
        rwa [e1, e2] at h'
      linarith
    · have h' := mul_le_mul_of_nonneg_left h r0.le
      have e1 : r * (3 * (m + 1) * g) = 3 * g := by linear_combination 3 * g * hr
      rw [e1] at h'
      linarith
  refine ⟨key, ?_⟩
  have := mul_le_mul_of_nonneg_left key (show (0 : ℝ) ≤ 3 * m by positivity)
  linarith

theorem threeGain_zero (o : ℝ) : 3329 / 5000 * o ≤ threeGain o (2 * (1001 / 1000) * o) 0 0 := by
  linarith [(threeGain_ge o 0 0).2]

/-- **A short row keeps `ThreeShort`**, whatever the next weight `o'` is. -/
theorem threeShort_step {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 250) {o o' : ℝ} (h0 : 0 < o) {L g : Fin m → ℝ} (h : ∀ j, ThreeShort m o (L j) (g j)) :
    ThreeShort m o' (max 0 ((m + 1) * (2 * (1001 / 1000) * o - o + o / 5000) - ∑ j, g j)) (threeGain o (2 * (1001 / 1000) * o) 0 0 + ∑ j, threeGain o (2 * (1001 / 1000) * o) (L j) (g j)) := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have m2 : (m : ℝ) ≤ 250 := by exact_mod_cast hm'
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (m + 1) * r = 1 := ⟨1 / (m + 1), by field_simp⟩
  have r0 : 0 < r := by
    by_contra hh
    nlinarith [not_lt.1 hh]
  have a := threeGain_zero o
  have s1 : m * ((r / 3 - 11 / 5000) * o) ≤ ∑ j, threeGain o (2 * (1001 / 1000) * o) (L j) (g j) := by
    simpa using Finset.card_nsmul_le_sum Finset.univ (fun j => threeGain o (2 * (1001 / 1000) * o) (L j) (g j)) _ fun j _ => (threeShort_gain h0 r0 hr (h j)).1
  have s2 : m * ((m * r - 33 / 5000 * m) * o) ≤ 3 * m * ∑ j, threeGain o (2 * (1001 / 1000) * o) (L j) (g j) + ∑ j, g j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    simpa using Finset.card_nsmul_le_sum Finset.univ (fun j => 3 * m * threeGain o (2 * (1001 / 1000) * o) (L j) (g j) + g j) _ fun j _ => (threeShort_gain h0 r0 hr (h j)).2
  set Γ := ∑ j, threeGain o (2 * (1001 / 1000) * o) (L j) (g j)
  set γ := threeGain o (2 * (1001 / 1000) * o) 0 0
  set β := ∑ j, g j
  have mo : m * o ≤ 250 * o := mul_le_mul_of_nonneg_right m2 h0.le
  have p1 : 0 < m * r * o := by positivity
  refine ⟨by linarith, ?_⟩
  by_cases hL : (m + 1) * max 0 ((m + 1) * (2 * (1001 / 1000) * o - o + o / 5000) - β) ≤ m * o'
  · exact Or.inl hL
  refine Or.inr ?_
  have hL := not_le.1 hL
  -- the main inequality, without `o`
  have q0 : 3 / 4 * (m : ℝ) - 1 / 4 ≤ m * (m * r) := by
    have e : (m : ℝ) * r = 1 - r := by linear_combination hr
    rw [e]
    have e2 : (m : ℝ) * (1 - r) = m - (1 - r) := by linear_combination -hr
    rw [e2]
    nlinarith [mul_nonneg (sub_nonneg.2 m1) (sub_nonneg.2 m1), mul_pos r0 r0]
  have q1 : (m + 1) * (5011 / 5000 : ℝ) ≤ m * (m * r - 33 / 5000 * m) + 3 * m * (3329 / 5000) := by
    nlinarith [mul_nonneg (sub_nonneg.2 m1) (sub_nonneg.2 m2)]
  have q2 := mul_le_mul_of_nonneg_right q1 h0.le
  have q3 := mul_le_mul_of_nonneg_left a (show (0 : ℝ) ≤ 3 * m by positivity)
  have q4 : (m + 1) * (2 * (1001 / 1000) * o - o + o / 5000) - β ≤ 3 * m * (γ + Γ) := by linarith
  have q5 : 0 ≤ 3 * m * (γ + Γ) := mul_nonneg (by positivity) (by linarith)
  have q6 := mul_le_mul_of_nonneg_left (max_le q5 q4) (show (0 : ℝ) ≤ m + 1 by positivity)
  have q7 : m * o' ≤ m * (3 * (m + 1) * (γ + Γ)) := by linarith
  exact le_of_mul_le_mul_left q7 (by linarith)

/-- **A row of any length keeps `ThreeLong`**, if the next weight `o'` is not near `m o`. -/
theorem threeLong_step {m : ℕ} {o o' : ℝ} (h0 : 0 < o) (ho : o' ≤ 9 / 10 * m * o ∨ 11 / 10 * (m + 1) * o ≤ o') {L g : Fin m → ℝ} (h : ∀ j, ThreeLong o (L j) (g j)) :
    ThreeLong o' (max 0 ((m + 1) * (2 * (1001 / 1000) * o - o + o / 5000) - ∑ j, g j)) (threeGain o (2 * (1001 / 1000) * o) 0 0 + ∑ j, threeGain o (2 * (1001 / 1000) * o) (L j) (g j)) := by
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have a := threeGain_zero o
  have mo : 0 ≤ m * o := mul_nonneg m0 h0.le
  have s1 : m * (239 / 5000 * o) ≤ ∑ j, threeGain o (2 * (1001 / 1000) * o) (L j) (g j) := by
    simpa using Finset.card_nsmul_le_sum Finset.univ (fun j => threeGain o (2 * (1001 / 1000) * o) (L j) (g j)) _ fun j _ => by
      obtain ⟨g1, g2⟩ := threeGain_ge o (L j) (g j)
      obtain ⟨g0, h⟩ := h j
      rcases h with h | h <;> linarith
  have s2 : 0 ≤ ∑ j, g j := Finset.sum_nonneg fun j _ => (h j).1
  refine ⟨by linarith, ?_⟩
  rcases ho with ho | ho
  · right; linarith
  · left
    refine max_le (by linarith) (by linarith)

/-- **Every level is good**, for all weights that satisfy `ThreeGrowth`. -/
theorem threeLevels_good {m : ℕ} (hm : 1 ≤ m) {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (hg : ThreeGrowth m o) {n : ℕ} {X : GrowthBox} (h : ThreeLevels m o n X) :
    ∃ L g, ThreeGood X L g (o n) := by
  have pos : ∀ n, 0 < o n := fun n => by
    induction n with
    | zero => linarith
    | succ n ih => linarith [h1 n]
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have pat : ThreePattern 0 fun _ => .full := fun _ _ => Or.inl rfl
  have zero : ThreeGood (missBox (M := 0) (fun j => j.elim0) 1 (fun _ => 1) fun _ => .full) (5011 / 5000) (threeGain 1 (2 * (1001 / 1000) * 1) 0 0) (o 0) := by
    have a := threeGain_zero 1
    have := threeBox_good (M := 0) (X := fun j => j.elim0) (L := fun j => j.elim0) (g := fun j => j.elim0) (H := fun j => j.elim0) (fun j => j.elim0) one_pos (fun j => j.elim0) (lam := 1001 / 1000) (by norm_num)
      (c := fun _ => 1) (fun _ => by norm_num) pat (H' := o 0) (by linarith) (by simp only [Finset.univ_eq_empty, Finset.sum_empty]; linarith)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at this
    rwa [show max (0 : ℝ) (((0 : ℕ) + 1) * (2 * (1001 / 1000) * 1 - 1 + 1 / 5000) - 0) = 5011 / 5000 by norm_num] at this
  have base := threeGain_zero 1
  rcases hg with hg | hg
  · suffices ∃ L g, ThreeGood X L g (o n) ∧ ThreeShort m (o n) L g from let ⟨L, g, h, _⟩ := this; ⟨L, g, h⟩
    induction h with
    | zero =>
      refine ⟨_, _, zero, by linarith, ?_⟩
      by_cases hh : (m + 1) * (5011 / 5000 : ℝ) ≤ m * o 0
      · exact Or.inl hh
      · right; nlinarith [not_le.1 hh]
    | @succ n X h c hc κ hκ ih =>
      choose L g ih ih' using ih
      have st := threeShort_step (o' := o (n + 1)) hm hg (pos n) ih'
      exact ⟨_, _, threeBox_good ih (pos n) (fun _ => le_rfl) (by norm_num) hc hκ (h1 n) st.1, st⟩
  · suffices ∃ L g, ThreeGood X L g (o n) ∧ ThreeLong (o n) L g from let ⟨L, g, h, _⟩ := this; ⟨L, g, h⟩
    induction h with
    | zero => exact ⟨_, _, zero, by linarith, Or.inl (by linarith)⟩
    | @succ n X h c hc κ hκ ih =>
      choose L g ih ih' using ih
      have st := threeLong_step (pos n) (hg n) ih'
      exact ⟨_, _, threeBox_good ih (pos n) (fun _ => le_rfl) (by norm_num) hc hκ (h1 n) st.1, st⟩

theorem threeLevels_link {m : ℕ} {o : ℕ → ℝ} {n : ℕ} {X : GrowthBox} (h : ThreeLevels m o n X) : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b) := by
  have key : ∀ {M : ℕ} (X : Fin M → GrowthBox) (ω : ℝ) (c : Sym2 (GrowthSum X) → ℝ) (κ : ℕ → MissKind), ∃ a b, (missBox X ω c κ).G.Adj a b ∧ (missBox X ω c κ).hi s(a, b) = 2 * (missBox X ω c κ).lo s(a, b) :=
    fun X ω c κ => by
      obtain ⟨-, h2, h3⟩ := mixedRow_first_cut X ω c false
      exact ⟨firstDoor X false 0, firstDoor X false 1, (missBox_adj (Nat.zero_le _) false false).2 ⟨false, false, by cases κ 0 <;> rfl, rfl, rfl⟩, h3.trans (congrArg _ h2.symm)⟩
  cases h <;> exact key _ _ _ _

theorem threeLevels_card {m : ℕ} (hm : 1 ≤ m) {o : ℕ → ℝ} {n : ℕ} {X : GrowthBox} (h : ThreeLevels m o n X) : n + 2 ≤ Nat.card X.V := by
  have fin : ∀ X : GrowthBox, Finite X.V := fun X => let _ := X.fin; Finite.of_fintype _
  have h2 : Nat.card Bool = 2 := by simp
  induction h with
  | zero =>
    have := fin (missBox (M := 0) (fun j => j.elim0) 1 (fun _ => 1) fun _ => .full)
    have h := Nat.card_le_card_of_injective (β := (missBox (M := 0) (fun j => j.elim0) 1 (fun _ => 1) fun _ => .full).V) (Sum.inl : Bool → GrowthSum _) Sum.inl_injective
    omega
  | @succ n X h c hc κ hκ ih =>
    have := fin (missBox X (o n) c κ)
    have := fin (X ⟨0, hm⟩)
    let f : Bool ⊕ (X ⟨0, hm⟩).V → GrowthSum X := Sum.map id fun x => ⟨⟨0, hm⟩, x⟩
    have hf : Function.Injective f := Function.injective_id.sumMap fun a b h => by simpa using h
    have h := Nat.card_le_card_of_injective (β := (missBox X (o n) c κ).V) f hf
    rw [Nat.card_sum] at h
    have := ih ⟨0, hm⟩
    omega

/-- **Every depth**: each box is an instance of the model with `ϑ = 2` and at least `n + 2` nodes, and `growthRule` has ratio at most `2 - 1/10000` on it for all true weights. -/
theorem threeRow_levels {m : ℕ} (hm : 1 ≤ m) {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (hg : ThreeGrowth m o) {n : ℕ} {X : GrowthBox} (h : ThreeLevels m o n X) : MixedSolved n X := by
  obtain ⟨L, g, hX⟩ := threeLevels_good hm h0 h1 hg h
  obtain ⟨K, h2, h3⟩ := miss_known_of hX.2.1 hX.2.2 (fun e _ _ _ h1 h3 h0 => (hX.chain e h1 h3).plan h0) (threeLevels_link h)
  refine ⟨⟨K, h2, h3, ?_⟩, fun I hI => threeRow_nested (hX.nested hI)⟩
  obtain ⟨e, -⟩ := h2
  have := threeLevels_card hm h
  rwa [Nat.card_congr e, Nat.card_fin] at this

/-- The pattern in which **every** cut but the first and the last has exactly three links. -/
def threeAll (m i : ℕ) : MissKind := if 1 ≤ i ∧ i < m then .three else .full

theorem threeAll_pattern (m : ℕ) : ThreePattern m (threeAll m) := fun i _ => by
  by_cases h : 1 ≤ i ∧ i < m
  · exact Or.inr ⟨Or.inr (Or.inr (ite_eq_left h)), h⟩
  · exact Or.inl (ite_eq_right h)

/-- **Three-link cuts next to each other at every depth**: for every `m ≥ 1` there is a box of level `n + 1` in which all cuts `1, …, m - 1` have exactly three links. -/
theorem threeRow_exist {m : ℕ} (hm : 1 ≤ m) {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) (hg : ThreeGrowth m o) (n : ℕ) : ∃ X : Fin m → GrowthBox,
    ThreeLevels m o (n + 1) (missBox X (o n) (fun _ => 1) (threeAll m)) ∧
      ∀ i, 1 ≤ i → i < m → MissCut (missBox X (o n) (fun _ => 1) (threeAll m)).G (firstDoor X false) (firstDoor X true) i .three := by
  have ex : ∀ n, ∃ X, ThreeLevels m o n X := fun n => by
    induction n with
    | zero => exact ⟨_, .zero⟩
    | succ n ih =>
      obtain ⟨X, hX⟩ := ih
      exact ⟨_, .succ (fun _ => hX) (c := fun _ => 1) (fun _ => by norm_num) (threeAll_pattern m)⟩
  obtain ⟨Y, hY⟩ := ex n
  obtain ⟨L, g, hg⟩ := threeLevels_good hm h0 h1 hg hY
  refine ⟨fun _ => Y, .succ (fun _ => hY) (fun _ => by norm_num) (threeAll_pattern m), fun i i1 i2 => ?_⟩
  have := miss_box_cut_of (X := fun _ : Fin m => Y) (κ := threeAll m) (fun i hi => (threeAll_pattern m i hi).imp id fun h => Or.inr (Or.inr h.2)) (fun _ => hg.2.2)
    (g := (missBox (fun _ : Fin m => Y) (o n) (fun _ => 1) (threeAll m)).G) (fun _ _ => Iff.rfl) (i := i) (by omega)
  rwa [show threeAll m i = .three from ite_eq_left ⟨i1, i2⟩] at this

/-- **Rows of any length, any depth**: for every `m ≥ 1` there are weights for which the last two theorems hold at every level. -/
theorem threeGrowth_exists {m : ℕ} (hm : 1 ≤ m) : ∃ o : ℕ → ℝ, 9 / 5 ≤ o 0 ∧ (∀ n, 9 / 5 * o n ≤ o (n + 1)) ∧ ThreeGrowth m o := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨fun n => 9 / 5 * (11 / 10 * (m + 1)) ^ n, by simp, fun n => ?_, Or.inr fun n => Or.inr (le_of_eq (by ring))⟩
  have : 0 < 9 / 5 * (11 / 10 * ((m : ℝ) + 1)) ^ n := by positivity
  beta_reduce
  rw [pow_succ]
  nlinarith

end MobilityMatters.Survey.OnlineExploration.EstimatesThreeRow
