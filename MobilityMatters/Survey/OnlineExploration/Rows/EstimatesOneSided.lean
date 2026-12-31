module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesThreeRow

@[expose] public section

/-!
# Online exploration, variant `estimates`: ratio `2 - 1/10000` at `ϑ = 2` on rows of any length with one-sided cuts in any order

Hub task #7595 (continues #7592, `EstimatesRowLengths`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3, the offline walk Definition 1, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  What is shown is that more families of graphs cannot prove it at `ϑ = 2`.

## Results

A cut is *one-sided* if, on one side at least, all its links are at one port (`MissKind.into`, `out`, `one`).  Here **all six kinds of cuts may stand in a row in any order**; no theorem asks anything about which kinds are neighbours.

1. **One row, any length** (`oneSided_row`, item (1) of the task): the parts are single nodes or single links `[o i, 2 o i]`, and the cuts weigh at least `9/5` of the links beside them.  `EstimatesGrowth.growthRule` has ratio at most
   `2 - 1/10000`.  The constant depends on nothing.  One-sided cuts beside full cuts, pairs and three-link cuts are included, which is item (3) for one row.
   `oneSided_exists`: for every length and every order of the kinds there are such instances, with `ϑ = 2`.
2. **Any depth, if the weights grow fast** (`oneSided_levels`; a part of item (2)): rows of rows, each of its own length `≤ m`, with cuts of all kinds in any order at every level, if the weights grow by a factor of at least
   `11/2 (m + 1)` from level to level.  The ratio is again at most `2 - 1/10000`, for all `m` and all depths.
   In general (`OneSidedPart`, `oneSided_nested`, `oneSided_tree`) a row may have any parts of `EstimatesThreeRow`, and rows of this file, if at each cut `OneSidedFit` holds: a round trip through the part costs at most `4/5` of the cut more, or
   the cut is no door and gains as in `EstimatesThreeRow`.
3. **No family of these instances, of trees of them, or of those of `EstimatesThreeRow`, proves row E2 at `ϑ = 2`** (`oneSided_no_family`).

**Not reached**: item (2) as asked, growth `9/5` at any length.  There a part may have `L` near or above the next weight `o`, and `OneSidedFit` fails at a door.

## Why it works

*Which gain is negative.*  Take parts whose round trip costs `1` more than a walk, on both sides, cuts of weight `1` to `2`, and in turn a cut `out` and a cut `into`, with the part behind them entered at one port and left at the other.
On the way through the robot gains `1` in two cuts.  There and back, measured against twice the offline walk **one way**, it loses `1` at the two cuts and `1` at the part that it passes twice.  The sum is `-1`, as in the docstring of
`EstimatesPortPlans`, and the negative gain is the one there and back.  But the way from `s` to `t` through one row does not need it: only the way through is compared with the offline walk.

*The way through* (`OneSidedRun.onward`).  At a door, that is a cut whose links are all at one port of the part before it, the robot sees which case it is in.  At the door it makes a round trip and takes the least link of the cut; at the other
port it walks through the part and does the same.  The cut then costs `L + x`, with `x` its least link, which is at most `2 x` less a gain if `L ≤ 4/5 o`.  At other cuts it plays as in `EstimatesThreeRow`.  A single link has `L = 5001/5000 o i`, and `o i ≤ 5/9 o`.

*There and back* (`OneSidedRun.turn`), needed for the next level only: over one link of each cut, twice; if the port of entry has no link ahead, the robot walks through the part twice.  This costs up to `max L (2 ζ) + 2 (τ - ω)` more per
cut, where `ζ` bounds the offline cost of the part.  It is a crude bound, and the reason for the growth in result 2.

*Offline* nothing new is needed: `MissFrame.off` allows all kinds of cuts in any order.

## Program, not a Lean proof

Exact integers, all words of cuts at once (dynamic program over the states of `closedWalk`), rows of `2` to `8` cuts, links `o`, `3/2 o`, `2 o`; the number is the least value of `2 closedWalk` minus the cost of the plan, per cut.  Parts that are
links `[1, 2]`, `o = 9/5`: `1.00, 0.85, 0.89, 0.82, 0.85, 0.81, 0.83` times `o`; the worst word is `one, one, …`.  Parts with `L = κ = o`: `1 / N`, so this plan has no fixed gain there; the worst word is `out, out, …`, where the robot enters at the
door.

## Status

| source | Lean | status |
|---|---|---|
| (none) the way through a row with any kinds of cuts | `OneSidedRun.onward`, `OneSidedRun.total` | PROVED (hypothesis: `OneSidedRun`, that is plans for the parts, `2 ω ≤ τ ≤ 103/50 ω`, `OneSidedFit` at both sides of each cut, `Z ≤ ζ`) |
| (none) there and back | `OneSidedRun.turn`, `OneSidedRun.circle` | PROVED (hypothesis: `OneSidedRun`) |
| (none) such a row is a part again | `OneSidedRun.join`, `OneSidedPart.main` | PROVED (hypotheses: `OneSidedRun` and `L'` at least `oneSidedLoop` from both ends; or `OneSidedPart`) |
| (none) item (1): one row of nodes and links, any length, all kinds in any order | `OneSidedRow.chain`, `oneSided_row` | PROVED (hypotheses: `OneSidedRow`, the row has all nodes, its ends are `s` and `t`) |
| (none) item (1): the instances exist, for every length and every pattern | `oneSided_exists` | PROVED (hypotheses: `M ≥ 1`, `OneSidedPattern M κ`, `o ≥ 9/5`) |
| (none) nested rows and trees of blocks; ratio at most `2 - 1/10000` | `OneSidedChain.plan`, `oneSided_nested`, `oneSided_tree` | PROVED (hypotheses: `OneSidedNested`; or a layout `BranchTree` whose blocks are `OneSidedBlock`) |
| (none) item (2) for fast growth: levels of every depth, rows of different lengths | `oneSidedBox_good`, `oneSidedLevels_good`, `oneSided_levels` | PROVED (hypotheses: `o 0 ≥ 9/5`, `o (n + 1) ≥ 11/2 (m + 1) o n`, `OneSidedLevels`, that is lengths from `1` to `m` and lower ends in `[o n, 1001/1000 o n]`) |
| (none) such levels exist, with all inner cuts of any one kind | `oneSided_levels_exist` | PROVED (hypotheses: `m ≥ 1` and the same on `o`) |
| (none) no family of these instances proves row E2 at `ϑ = 2` | `oneSided_no_family` | PROVED (no hypothesis but the lower bound itself) |
| (none) item (2) for growth `9/5` and rows of any length; item (3) at the same growth | none | NOT STATED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesOneSided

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

/-! ## The row, online -/

/-- **What a cut asks of the part before it.**  Either a round trip through the part costs at most `4/5` of the cut more than `2 Z - A / 5000`; or the cut is no door (`d` says that all its links are at one port of the part), and the
robot gains at it as in `EstimatesThreeRow`. -/
def OneSidedFit (d : Prop) (o t L g : ℝ) : Prop := L ≤ 4 / 5 * o ∨ (¬ d ∧ 0 ≤ threeGain o t L g)

theorem OneSidedFit.gain {d : Prop} {o t L g : ℝ} (h : OneSidedFit d o t L g) (h0 : 0 < o) (t1 : t ≤ 103 / 50 * o) (g0 : 0 ≤ g) : 0 ≤ threeGain o t L g := by
  rcases h with h | h
  · unfold threeGain
    linarith [le_max_right (g - (t - 2 * o)) ((4 * o - t + g - 2 * L) / 3)]
  · exact h.2

theorem oneSided_rev_rev (κ : MissKind) : κ.rev.rev = κ := by cases κ <;> rfl

section Online

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ}
  {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g ζ : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {ω τ : ℕ → ℝ} {k : ℕ → MissKind} {κ : MissKind} {H : ℝ} {i : ℕ} {a a' b b' : V} {w : Sym2 V → ℝ}
  {Kn : (Sym2 V → ℝ) → Prop} {U : Finset V} {C T : (Sym2 V → ℝ) → ℝ}

/-- **A row whose cuts are of any of the six kinds, in any order**, online.  As `ThreeRowRun`, but one-sided cuts are allowed; `fit` and `tif` are the conditions on the parts before and behind a cut (`OneSidedFit`), and `ζ i` bounds
the offline cost of part `i`. -/
structure OneSidedRun (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (A L g ζ : ℕ → ℝ)
    (Z : ℕ → (Sym2 V → ℝ) → ℝ) (ω τ : ℕ → ℝ) (k : ℕ → MissKind) (H : ℝ) : Prop where
  run : ∀ i ≤ N, MixedRun G B lo hi (S i) (p i) (q i) (A i) (threeW (g i)) (L i) (Z i)
  sub : ∀ i ≤ N, S i ⊆ B
  first : p 0 = q 0
  last : p N = q N
  pos : ∀ i < N, 0 < ω i
  up : ∀ i < N, 2 * ω i ≤ τ i ∧ τ i ≤ 103 / 50 * ω i
  cut : ∀ i < N, MissCut G p q i (k i)
  range : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → ω i ≤ lo s(x, y) ∧ hi s(x, y) ≤ τ i
  cap : ∀ i < N, 9 / 5 * ω i ≤ H
  fit : ∀ i < N, OneSidedFit (k i).Shut (ω i) (τ i) (L i) (g i)
  tif : ∀ i < N, OneSidedFit (k i).rev.Shut (ω i) (τ i) (L (i + 1)) (g (i + 1))
  zed : ∀ i ≤ N, ∀ w, GrowthOk G B lo hi w → Z i w ≤ ζ i

/-- If a cut is no door, every port of the part before it has a link. -/
theorem oneSided_ahead (hc : MissCut G p q i κ) (hκ : ¬ κ.Shut) (h : GrowthPair p q i a a') : ∃ b, (b = p (i + 1) ∨ b = q (i + 1)) ∧ G.Adj a b := by
  cases κ with
  | full => exact ⟨_, Or.inl rfl, hc _ _ h.left (Or.inl rfl)⟩
  | pair =>
    obtain ⟨x, x', y, y', h1, h2, h3, h4, -, -⟩ := hc
    rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨y, h2.left, h3⟩, ⟨y', h2.right, h4⟩]
  | into =>
    obtain ⟨y, y', h1, h2⟩ := hc
    exact ⟨y, h1.left, (h2 a h.left).1⟩
  | out => exact absurd (Or.inl rfl) hκ
  | one => exact absurd (Or.inr rfl) hκ
  | three =>
    obtain ⟨x, x', y, y', h1, h2, h3, h4, h5, -⟩ := hc
    rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨y, h2.left, h3⟩, ⟨y, h2.left, h5⟩]

/-- **A door**: one port of the part before the cut has a link, the other one has none. -/
theorem oneSided_door (hc : MissCut G p q i κ) (hκ : κ.Shut) (h : GrowthPair p q i a a') :
    ((∃ b, (b = p (i + 1) ∨ b = q (i + 1)) ∧ G.Adj a b) ∧ ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → ¬ G.Adj a' y) ∨
      ((∃ b, (b = p (i + 1) ∨ b = q (i + 1)) ∧ G.Adj a' b) ∧ ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → ¬ G.Adj a y) := by
  rcases hκ with rfl | rfl
  · obtain ⟨c, c', h1, h2⟩ := hc
    rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl ⟨⟨_, Or.inl rfl, (h2 _ (Or.inl rfl)).1⟩, fun y hy => (h2 y hy).2⟩, Or.inr ⟨⟨_, Or.inl rfl, (h2 _ (Or.inl rfl)).1⟩, fun y hy => (h2 y hy).2⟩]
  · obtain ⟨c, c', d, d', h1, h2, h3, -, h5, h6⟩ := hc
    have no : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → ¬ G.Adj c' y := fun y hy => by
      rcases miss_port h2 hy with rfl | rfl <;> assumption
    rcases miss_pair_eq h h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl ⟨⟨d, h2.left, h3⟩, no⟩, Or.inr ⟨⟨d, h2.left, h3⟩, no⟩]

theorem oneSided_other (h : a = p i ∨ a = q i) : ∃ a', GrowthPair p q i a a' := by
  rcases h with rfl | rfl
  exacts [⟨_, Or.inl ⟨rfl, rfl⟩⟩, ⟨_, Or.inr ⟨rfl, rfl⟩⟩]

/-- What the parts and cuts from part `i` on cost at most on the way from end to end. -/
noncomputable def oneSidedOn (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (A : ℕ → ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (ω : ℕ → ℝ) (H : ℝ) (i : ℕ) (w : Sym2 V → ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico i N, (2 * Z j w + 2 * missCut G p q H ω j w - A j / 5000 - ω j / 5000) + (2 * Z N w - A N / 5000)

theorem oneSidedOn_succ (hN : i < N) : oneSidedOn G N p q A Z ω H i w = (2 * Z i w + 2 * missCut G p q H ω i w - A i / 5000 - ω i / 5000) + oneSidedOn G N p q A Z ω H (i + 1) w := by
  unfold oneSidedOn; rw [Finset.sum_eq_sum_Ico_succ_bot hN]; ring

/-- What one part and the cut behind it cost more there and back. -/
noncomputable def oneSidedExtra (L ζ ω τ : ℕ → ℝ) (j : ℕ) : ℝ := max (L j) (2 * ζ j) + (2 * τ j - 2 * ω j + ω j / 5000)

/-- **What a round trip through a row costs more** than `2 Z - A / 5000`. -/
noncomputable def oneSidedLoop (N : ℕ) (L ζ ω τ : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.range N, oneSidedExtra L ζ ω τ j + L N

/-- What the parts and cuts from part `i` on cost at most there and back. -/
noncomputable def oneSidedRest (G : SimpleGraph V) (N : ℕ) (p q : ℕ → V) (A L ζ : ℕ → ℝ) (Z : ℕ → (Sym2 V → ℝ) → ℝ) (ω τ : ℕ → ℝ) (H : ℝ) (i : ℕ) (w : Sym2 V → ℝ) : ℝ :=
  oneSidedOn G N p q A Z ω H i w + (∑ j ∈ Finset.Ico i N, oneSidedExtra L ζ ω τ j + L N)

theorem oneSidedRest_succ (hN : i < N) : oneSidedRest G N p q A L ζ Z ω τ H i w =
    (2 * Z i w + 2 * missCut G p q H ω i w - A i / 5000 - ω i / 5000 + oneSidedExtra L ζ ω τ i) + oneSidedRest G N p q A L ζ Z ω τ H (i + 1) w := by
  unfold oneSidedRest; rw [oneSidedOn_succ hN, Finset.sum_eq_sum_Ico_succ_bot hN]; ring

/-- Over a link, a closed plan, and back over the same link. -/
theorem oneSided_return [DecidableEq V] (hab : BranchLink G B a b) (P : GrowthPlan G B Kn b b U C) : GrowthPlan G B Kn a a U fun w => 2 * w s(a, b) + C w := by
  refine growth_cross hab fun ν => ?_
  refine (P.mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := ∅) (fun ν' => growth_cross (looks_symm hab) fun _ => growth_stay hab.2.1 (by simp) fun w _ => ?_) fun v hv => Or.inl hv
  rw [Sym2.eq_swap (a := b)]; linarith

namespace OneSidedRun

variable (R : OneSidedRun G B lo hi N S p q A L g ζ Z ω τ k H)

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

theorem spec (hi' : i < N) (hw : GrowthOk G B lo hi w) (h : GrowthPair p q i a a') (h' : GrowthPair p q (i + 1) b b') :
    ω i ≤ missCut G p q H ω i w ∧ (9 / 5 * ω i ≤ missCut G p q H ω i w ∨ (G.Adj a b ∧ missCut G p q H ω i w = w s(a, b)) ∨ (G.Adj a b' ∧ missCut G p q H ω i w = w s(a, b')) ∨
      (G.Adj a' b ∧ missCut G p q H ω i w = w s(a', b)) ∨ (G.Adj a' b' ∧ missCut G p q H ω i w = w s(a', b'))) :=
  miss_spec (R.pos i hi') (R.cap i hi') (fun hx hy hxy => (R.lim hi' hw hx hy hxy).1) h h'

theorem low (hi' : i < N) (hw : GrowthOk G B lo hi w) : ω i ≤ missCut G p q H ω i w :=
  (R.spec hi' hw (a := p i) (a' := q i) (b := p (i + 1)) (b' := q (i + 1)) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)).1

/-- What a cut counts, when `x` is at most each link at `a` and `f` at most each link at `a'`. -/
theorem least (hi' : i < N) (hw : GrowthOk G B lo hi w) (h : GrowthPair p q i a a') {x f : ℝ} (hx : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj a y → x ≤ w s(a, y))
    (hf : ∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj a' y → f ≤ w s(a', y)) :
    9 / 5 * ω i ≤ missCut G p q H ω i w ∨ x ≤ missCut G p q H ω i w ∨ f ≤ missCut G p q H ω i w := by
  rcases (R.spec hi' hw h (b := p (i + 1)) (b' := q (i + 1)) (Or.inl ⟨rfl, rfl⟩)).2 with h1 | ⟨h2, h1⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩ | ⟨h2, h1⟩
  exacts [Or.inl h1, Or.inr (Or.inl (h1 ▸ hx _ (Or.inl rfl) h2)), Or.inr (Or.inl (h1 ▸ hx _ (Or.inr rfl) h2)), Or.inr (Or.inr (h1 ▸ hf _ (Or.inl rfl) h2)), Or.inr (Or.inr (h1 ▸ hf _ (Or.inr rfl) h2))]

variable [DecidableEq V]

omit [DecidableEq V] in
/-- Look at the links of a port, and go on over the least one. -/
theorem hop {e : V} (hN : i < N) (ha : a = p i ∨ a = q i) (h : ∃ b, (b = p (i + 1) ∨ b = q (i + 1)) ∧ G.Adj a b) (hK : ∀ w, Kn w → GrowthOk G B lo hi w)
    (F : ∀ b b', GrowthPair p q (i + 1) b b' → GrowthPlan G B (GrowthOk G B lo hi) b e U T)
    (hC : ∀ w, Kn w → ∀ b, (b = p (i + 1) ∨ b = q (i + 1)) → G.Adj a b → (∀ y, (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj a y → w s(a, b) ≤ w s(a, y)) → w s(a, b) + T w ≤ C w) :
    GrowthPlan G B Kn a e U C := by
  refine growth_look (R.mem hN.le ha) fun ν => ?_
  obtain ⟨b₀, hb₀, hab₀⟩ := h
  obtain ⟨b, b', hb, hab, hbb⟩ := MissRow.near (G := G) hb₀ hab₀ ν
  refine growth_cross (R.link hN ha hb.left hab) fun _ => ?_
  refine (F b b' hb).mono (fun w hw => hK w hw.1.1) subset_rfl fun w hw => ?_
  have := hC w hw.1.1 b hb.left hab fun y hy hay => by
    rcases miss_port hb hy with rfl | rfl
    · exact le_rfl
    · rw [hw.1.2 _ (Sym2.mem_mk_left a b), hw.1.2 _ (Sym2.mem_mk_left a y)]; exact hbb hay
  linarith

/-- **From end to end**, whatever the kinds of the cuts are. -/
theorem onward : ∀ d i, i + d = N → ∀ a a', GrowthPair p q i a a' → GrowthPlan G B (GrowthOk G B lo hi) a (p N) ((Finset.Icc i N).biUnion S) (oneSidedOn G N p q A Z ω H i)
  | 0, i, hd, a, a', h => by
    obtain rfl : i = N := by omega
    obtain ⟨rfl, rfl⟩ := R.pair_last h
    refine (R.walk le_rfl h).mono (fun _ h => h) (by simp) fun w _ => ?_
    simp only [oneSidedOn, Finset.Ico_self, Finset.sum_empty]; linarith [R.gain_nonneg le_rfl]
  | d + 1, i, hd, a, a', h => by
    have hN : i < N := by omega
    have F := onward d (i + 1) (by omega)
    have o0 := R.pos i hN
    obtain ⟨t0, t1⟩ := R.up i hN
    have g0 := R.gain_nonneg hN.le
    by_cases hκ : (k i).Shut
    · -- all links of the cut are at one port
      have hL : L i ≤ 4 / 5 * ω i := (R.fit i hN).resolve_right fun h => h.1 hκ
      rcases oneSided_door (R.cut i hN) hκ h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ((R.round hN.le h)).seq (U₂ := (Finset.Icc (i + 1) N).biUnion S) (fun ν => ?_) fun v hv => growth_cover hN S hv
        refine R.hop hN h.left h1 (fun w hw => hw.1) F fun w hw b hb hab all => ?_
        have l1 := R.lim hN hw.1 h.left hb hab
        rw [oneSidedOn_succ hN]
        rcases R.least hN hw.1 h (x := w s(a, b)) (f := w s(a, b)) all fun y hy hh => absurd hh (h2 y hy) with hy | hy | hy <;> linarith
      · refine ((R.walk hN.le h)).seq (U₂ := (Finset.Icc (i + 1) N).biUnion S) (fun ν => ?_) fun v hv => growth_cover hN S hv
        refine R.hop hN h.right h1 (fun w hw => hw.1) F fun w hw b hb hab all => ?_
        have l1 := R.lim hN hw.1 h.right hb hab
        rw [oneSidedOn_succ hN]
        rcases R.least hN hw.1 h (x := w s(a', b)) (f := w s(a', b)) (fun y hy hh => absurd hh (h2 y hy)) all with hy | hy | hy <;> linarith
    · -- both ports have links
      have Γ := (R.fit i hN).gain o0 t1 g0
      refine growth_look (R.mem hN.le h.left) fun ν => ?_
      obtain ⟨b₀, hb₀, hab₀⟩ := oneSided_ahead (R.cut i hN) hκ h
      obtain ⟨b, b', hb, hab, hbb⟩ := MissRow.near (G := G) hb₀ hab₀ ν
      by_cases hc : L i + ν s(a, b) ≤ 2 * ω i - ω i / 5000 - threeGain (ω i) (τ i) (L i) (g i)
      · refine ((R.round hN.le h).mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := (Finset.Icc (i + 1) N).biUnion S) (fun _ => ?_) fun v hv => growth_cover hN S hv
        refine growth_cross (R.link hN h.left hb.left hab) fun _ => ?_
        refine (F b b' hb).mono (fun _ h => h.1.1.1) subset_rfl fun w hw => ?_
        obtain ⟨⟨⟨hw, hν⟩, -⟩, -⟩ := hw
        rw [oneSidedOn_succ hN]
        rw [← hν s(a, b) (Sym2.mem_mk_left a b)] at hc
        linarith [R.low hN hw]
      · refine ((R.walk hN.le h).mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := (Finset.Icc (i + 1) N).biUnion S) (fun ν' => ?_) fun v hv => growth_cover hN S hv
        refine R.hop hN h.right (oneSided_ahead (R.cut i hN) hκ (miss_swap h)) (fun w hw => hw.1.1) F fun w hw e he hae all => ?_
        obtain ⟨⟨hw, hν⟩, -⟩ := hw
        rw [oneSidedOn_succ hN]
        rw [← hν _ (Sym2.mem_mk_left a b), ← hν _ (Sym2.mem_mk_left a b')] at hbb
        rw [← hν _ (Sym2.mem_mk_left a b)] at hc
        have hy := R.least hN hw h (x := w s(a, b)) (fun y hy hh => by
          rcases miss_port hb hy with rfl | rfl
          exacts [le_rfl, hbb hh]) all
        have := threeRow_walk o0 t0 t1 (R.run i hN.le).posL g0 (not_le.1 hc) (R.lim hN hw h.right he hae).2 (R.low hN hw) hy
        linarith

/-- **There and back**: over one link of each cut, twice.  If the port of entry has no link ahead, the robot walks through the part twice. -/
theorem turn : ∀ d i, i + d = N → ∀ a a', GrowthPair p q i a a' → GrowthPlan G B (GrowthOk G B lo hi) a a ((Finset.Icc i N).biUnion S) (oneSidedRest G N p q A L ζ Z ω τ H i)
  | 0, i, hd, a, a', h => by
    obtain rfl : i = N := by omega
    refine (R.round le_rfl h).mono (fun _ h => h) (by simp) fun w _ => ?_
    simp only [oneSidedRest, oneSidedOn, Finset.Ico_self, Finset.sum_empty]; linarith
  | d + 1, i, hd, a, a', h => by
    have hN : i < N := by omega
    have F := turn d (i + 1) (by omega)
    have o0 := R.pos i hN
    have m1 := le_max_left (L i) (2 * ζ i)
    have m2 := le_max_right (L i) (2 * ζ i)
    by_cases hx : ∃ b, (b = p (i + 1) ∨ b = q (i + 1)) ∧ G.Adj a b
    · obtain ⟨b, hb, hab⟩ := hx
      obtain ⟨b', hb'⟩ := oneSided_other hb
      refine (R.round hN.le h).seq (U₂ := (Finset.Icc (i + 1) N).biUnion S) (fun _ => ?_) fun v hv => growth_cover hN S hv
      refine (oneSided_return (R.link hN h.left hb hab) (F b b' hb')).mono (fun _ h => h.1) subset_rfl fun w hw => ?_
      have l1 := R.lim hN hw.1 h.left hb hab
      rw [oneSidedRest_succ hN, oneSidedExtra]
      linarith [R.low hN hw.1]
    · have hκ : (k i).Shut := by_contra fun hκ => hx (oneSided_ahead (R.cut i hN) hκ h)
      obtain ⟨b, hb, hab⟩ : ∃ b, (b = p (i + 1) ∨ b = q (i + 1)) ∧ G.Adj a' b := by
        rcases oneSided_door (R.cut i hN) hκ h with h1 | h1
        exacts [absurd h1.1 hx, h1.1]
      obtain ⟨b', hb'⟩ := oneSided_other hb
      refine (R.walk hN.le h).seq (U₂ := (Finset.Icc (i + 1) N).biUnion S) (fun _ => ?_) fun v hv => growth_cover hN S hv
      refine ((oneSided_return (R.link hN h.right hb hab) (F b b' hb')).mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := ∅) (fun _ => ?_) fun v hv => Or.inl hv
      refine (R.walk hN.le (miss_swap h)).mono (fun _ h => h.1.1) (Finset.empty_subset _) fun w hw => ?_
      have hw := hw.1.1
      have l1 := R.lim hN hw h.right hb hab
      rw [oneSidedRest_succ hN, oneSidedExtra]
      linarith [R.low hN hw, R.zed i hN.le w hw, (R.run i hN.le).posA, R.gain_nonneg hN.le]

omit [DecidableEq V] in
/-- **The row read from the other end.** -/
theorem rev : OneSidedRun G B lo hi N (fun j => S (N - j)) (fun j => q (N - j)) (fun j => p (N - j))
    (fun j => A (N - j)) (fun j => L (N - j)) (fun j => g (N - j)) (fun j => ζ (N - j)) (fun j => Z (N - j)) (fun j => ω (N - 1 - j)) (fun j => τ (N - 1 - j)) (fun j => (k (N - 1 - j)).rev) H where
  run i _ := by
    have h := R.run (N - i) (Nat.sub_le _ _)
    exact ⟨h.memq, h.memp, h.posA, h.posW, h.posL, h.back, h.thru, h.pool, h.loop⟩
  sub i _ := R.sub _ (Nat.sub_le _ _)
  first := by simpa using R.last.symm
  last := by simpa using R.first.symm
  pos i hi := R.pos _ (by omega)
  up i hi := R.up _ (by omega)
  cut i hi := miss_cut_rev hi (R.cut _ (by omega))
  range i hi x y hx hy hxy := by
    have e1 : N - i = N - 1 - i + 1 := by omega
    have e2 : N - (i + 1) = N - 1 - i := by omega
    simp only [e1, e2] at hx hy
    rw [Sym2.eq_swap (a := x)]
    exact R.range (N - 1 - i) (by omega) y x hy.symm hx.symm hxy.symm
  cap i hi := R.cap _ (by omega)
  fit i hi := by
    have := R.tif (N - 1 - i) (by omega)
    rwa [show N - 1 - i + 1 = N - i by omega] at this
  tif i hi := by
    have := R.fit (N - 1 - i) (by omega)
    rwa [oneSided_rev_rev, show N - (i + 1) = N - 1 - i by omega]
  zed i _ := R.zed _ (Nat.sub_le _ _)

/-- From the first node of a row to the last one. -/
theorem total : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p N) (growthNodes N S) (growthThru (growthAll N A ω) (threeW 0) (missLow G N p q H ω Z)) := by
  refine (R.onward N 0 (by omega) _ _ (Or.inl ⟨rfl, rfl⟩)).mono (fun _ h => h) (growth_nodes_Icc N S).le fun w _ => ?_
  rw [threeRow_thru]
  refine le_of_eq ?_
  simp only [oneSidedOn, growthAll, missLow, ← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  ring

/-- A round trip through a row, from an end part with one or two ports. -/
theorem circle : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S) fun w => 2 * missLow G N p q H ω Z w - growthAll N A ω / 5000 + (∑ j ∈ Finset.range N, oneSidedExtra L ζ ω τ j + L N) := by
  refine (R.turn N 0 (by omega) _ _ (Or.inl ⟨rfl, rfl⟩)).mono (fun _ h => h) (growth_nodes_Icc N S).le fun w _ => ?_
  refine le_of_eq ?_
  simp only [oneSidedRest, oneSidedOn, growthAll, missLow, ← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  ring

/-- **A row with any kinds of cuts is a part**, online, for every number `L'` that both round trips allow. -/
theorem join {L' : ℝ} (h1 : oneSidedLoop N L ζ ω τ ≤ L') (h2 : oneSidedLoop N (fun j => L (N - j)) (fun j => ζ (N - j)) (fun j => ω (N - 1 - j)) (fun j => τ (N - 1 - j)) ≤ L') :
    MixedRun G B lo hi (growthNodes N S) (p 0) (p N) (growthAll N A ω) (threeW 0) L' (missLow G N p q H ω Z) := by
  have o0 : 0 ≤ ∑ j ∈ Finset.range N, ω j := Finset.sum_nonneg fun j hj => (R.pos j (Finset.mem_range.1 hj)).le
  have mem : ∀ i ≤ N, p i ∈ growthNodes N S := fun i hi => Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (by omega), (R.run i hi).memp⟩
  have L0 : 0 ≤ L' := by
    refine le_trans (add_nonneg (Finset.sum_nonneg fun j hj => ?_) (R.run N le_rfl).posL) h1
    have hj := Finset.mem_range.1 hj
    have := (R.run j hj.le).posL
    have := R.pos j hj
    unfold oneSidedExtra
    linarith [le_max_left (L j) (2 * ζ j), (R.up j hj).1]
  have t := R.rev.total
  have c := R.rev.circle
  simp only [firstLinks_nodes_rev, firstLinks_all_rev, miss_low_rev, Nat.sub_zero, Nat.sub_self, ← R.first, ← R.last] at t c
  refine ⟨mem 0 (Nat.zero_le _), mem N le_rfl, add_nonneg (Finset.sum_nonneg fun j hj => (R.run j (by have := Finset.mem_range.1 hj; omega)).posA) o0, by unfold threeW; norm_num, L0,
    R.total, t, R.circle.mono (fun _ h => h) subset_rfl fun w _ => ?_, c.mono (fun _ h => h) subset_rfl fun w _ => ?_⟩
  · have := h1; unfold oneSidedLoop at this; linarith
  · have := h2; unfold oneSidedLoop at this; simp only [Nat.sub_self] at this; linarith

end OneSidedRun

end Online

/-! ## Nested rows -/

section Nest

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ}

/-- **The layout of a row with any kinds of cuts**: `MissFrame`, which allows all six kinds in any order; upper ends up to `τ i` with `2 ω ≤ τ ≤ 103/50 ω`; and `OneSidedFit` for the parts on both sides of each cut. -/
structure OneSidedLayout (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (L g H ω τ : ℕ → ℝ) (k : ℕ → MissKind) (H' : ℝ) : Prop where
  frame : MissFrame G lo N S p q H ω k H'
  up : ∀ i < N, 2 * ω i ≤ τ i ∧ τ i ≤ 103 / 50 * ω i
  high : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → hi s(x, y) ≤ τ i
  fit : ∀ i < N, OneSidedFit (k i).Shut (ω i) (τ i) (L i) (g i)
  tif : ∀ i < N, OneSidedFit (k i).rev.Shut (ω i) (τ i) (L (i + 1)) (g (i + 1))

/-- **Nested rows with cuts of any kind in any order.**  A part is one of `EstimatesThreeRow.ThreePart`, or a row of parts, or such a part with its two ports exchanged.  The numbers are `A`, `L`, `g`, `H`, `Z` as there, and `ζ`, a
bound for `Z`. -/
inductive OneSidedPart (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → ℝ → ℝ → ℝ → ℝ → ((Sym2 V → ℝ) → ℝ) → Prop
  | old {S : Finset V} {p q : V} {A L g H : ℝ} {Z : (Sym2 V → ℝ) → ℝ} (h : ThreePart G lo hi S p q A L g H Z) : OneSidedPart G lo hi S p q A L g (2 * A) H Z
  | flip {S : Finset V} {p q : V} {A L g ζ H : ℝ} {Z : (Sym2 V → ℝ) → ℝ} (h : OneSidedPart G lo hi S p q A L g ζ H Z) : OneSidedPart G lo hi S q p A L g ζ H Z
  | row {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L g ζ H : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {ω τ : ℕ → ℝ} {k : ℕ → MissKind} {H' L' : ℝ}
      (X : OneSidedLayout G lo hi N S p q L g H ω τ k H') (h : ∀ i, i ≤ N → OneSidedPart G lo hi (S i) (p i) (q i) (A i) (L i) (g i) (ζ i) (H i) (Z i))
      (h1 : oneSidedLoop N L ζ ω τ ≤ L') (h2 : oneSidedLoop N (fun j => L (N - j)) (fun j => ζ (N - j)) (fun j => ω (N - 1 - j)) (fun j => τ (N - 1 - j)) ≤ L') :
      OneSidedPart G lo hi (growthNodes N S) (p 0) (p N) (growthAll N A ω) L' 0 (∑ j ∈ Finset.range (N + 1), ζ j + ∑ j ∈ Finset.range N, 2 * ω j) H' (missLow G N p q H' ω Z)

/-- **What holds for every part**: the plans, the offline bound, `Z ≤ 2 A`, `Z ≤ ζ`, and `Z` reads only links inside the part. -/
theorem OneSidedPart.main {S : Finset V} {p q : V} {A L g ζ H : ℝ} {Z : (Sym2 V → ℝ) → ℝ} (h : OneSidedPart G lo hi S p q A L g ζ H Z) :
    (∀ B, S ⊆ B → MixedRun G B lo hi S p q A (threeW g) L Z) ∧ GrowthOff G S lo hi S p q H Z ∧ (∀ w, GrowthOk G S lo hi w → Z w ≤ 2 * A) ∧ MixedLocal G S Z ∧
      ∀ w, GrowthOk G S lo hi w → Z w ≤ ζ := by
  induction h with
  | old h =>
    obtain ⟨h1, h2, h3, h4⟩ := h.main
    exact ⟨h1, h2, h3, h4, h3⟩
  | flip h ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    refine ⟨fun B hB => ?_, fun w hw r u f hr hf hm hu => h2 w hw r u f hr hf hm fun v hv hne => (hu v hv hne).imp id fun h => ⟨h.1.symm, h.2⟩, h3, h4, h5⟩
    have h := h1 B hB
    exact ⟨h.memq, h.memp, h.posA, h.posW, h.posL, h.back, h.thru, h.pool, h.loop⟩
  | @row N S p q A L g ζ H Z ω τ k H' L' X h h1 h2 ih =>
    have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => by have := (ih i hi).1 _ subset_rfl; exact ⟨this.memp, this.memq⟩
    have sub : ∀ {j}, j ≤ N → ∀ {w}, GrowthOk G (growthNodes N S) lo hi w → GrowthOk G (S j) lo hi w := fun hj w hw a b hab => hw a b ⟨hab.1, growth_sub hj S hab.2.1, growth_sub hj S hab.2.2⟩
    have cut : ∀ w, ∀ j ∈ Finset.range N, missCut G p q H' ω j w ≤ 2 * ω j := fun w j _ => (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨fun B hB => ?_, X.frame.off hm (fun i hi => (ih i hi).2.1) fun i hi => (ih i hi).2.2.2.1, fun w hw => ?_, miss_low_local hm fun i hi => (ih i hi).2.2.2.1, fun w hw => ?_⟩
    · have R : OneSidedRun G B lo hi N S p q A L g ζ Z ω τ k H' :=
        ⟨fun i hi => (ih i hi).1 B ((growth_sub hi S).trans hB), fun i hi => (growth_sub hi S).trans hB, X.frame.first, X.frame.last, X.frame.pos, X.up, X.frame.cut,
          fun i hi x y hx hy h => ⟨X.frame.low i hi x y hx hy h, X.high i hi x y hx hy h⟩, X.frame.cap, X.fit, X.tif,
          fun i hi w hw => (ih i hi).2.2.2.2 w (sub hi fun a b hab => hw a b ⟨hab.1, hB hab.2.1, hB hab.2.2⟩)⟩
      exact R.join h1 h2
    · unfold missLow growthAll
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      refine add_le_add (Finset.sum_le_sum fun j hj => ?_) (Finset.sum_le_sum (cut w))
      have hj : j ≤ N := by have := Finset.mem_range.1 hj; omega
      exact (ih j hj).2.2.1 w (sub hj hw)
    · unfold missLow
      refine add_le_add (Finset.sum_le_sum fun j hj => ?_) (Finset.sum_le_sum (cut w))
      have hj : j ≤ N := by have := Finset.mem_range.1 hj; omega
      exact (ih j hj).2.2.2.2 w (sub hj hw)

/-- **Nested rows of this file with nodes `S`** from `p` to `q`. -/
def OneSidedChain (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) : Prop := ∃ A L g ζ H Z, OneSidedPart G lo hi S p q A L g ζ H Z

/-- **A plan for nested rows**, from one end to the other. -/
theorem OneSidedChain.plan {S : Finset V} {p q : V} (h : OneSidedChain G lo hi S p q) (h0 : ∀ a b, BranchLink G S a b → 0 ≤ lo s(a, b)) :
    ∃ T, ModesPlan G (GrowthOk G S lo hi) S p q growthRatio T := by
  obtain ⟨A, L, g, ζ, H, Z, h⟩ := h
  obtain ⟨R, O, hZ, -⟩ := h.main
  have R := R S subset_rfl
  obtain ⟨T, t1, t2⟩ := R.thru
  refine ⟨T, t1, fun w => (t2 w).1.tour (t2 w).2.1, fun w hw P hP => ((t2 w).2.2 hw).trans ?_⟩
  have key := firstLinks_tour_ge O R.memp h0 hw hP
  have := hZ w hw
  have := R.posW
  unfold growthThru growthRatio
  linarith

/-! ## Item (1): one row of nodes and links -/

/-- A single node. -/
theorem oneSided_node (v : V) : ThreePart G lo hi {v} v v 0 0 0 0 fun _ => 0 := by
  have := ThreePart.old (MissPart.middle (.node (G := G) (lo := lo) (hi := hi) v))
  rwa [mul_zero] at this

/-- **A single link** `[o, 2 o]` is a part: a round trip costs `5001/5000 o` more than `2 Z - A / 5000`. -/
theorem oneSided_link {a b : V} (hab : G.Adj a b) {o H : ℝ} (h0 : 0 < o) (h1 : o ≤ lo s(a, b)) (h2 : hi s(a, b) ≤ 2 * o) (hH : 9 / 5 * o ≤ H) : ∃ Z, ThreePart G lo hi {a, b} a b o (5001 / 5000 * o) 0 H Z := by
  have lem : ∀ {i : ℕ}, i < 1 → i = 0 := fun h => by omega
  have X : ThreeLayout G lo hi 1 (fun j => if j = 0 then {a} else {b}) (fun j => if j = 0 then a else b) (fun j => if j = 0 then a else b) (fun _ => 0) (fun _ => o) (fun _ => 2 * o) (fun _ => .full) H := by
    refine ⟨⟨one_pos, rfl, rfl, fun _ _ => h0, fun i hi x y hx hy => ?_, fun i hi x y hx hy _ => ?_, fun i hi j hj hij => ?_, fun i j hij hj x hx y hy _ => ?_, fun _ _ => ⟨h0.le, h0.le⟩, fun _ _ => hH⟩,
      fun _ _ => ⟨le_rfl, by linarith⟩, fun _ _ => Or.inl rfl, fun i hi x y hx hy _ => ?_⟩
    · obtain rfl := lem hi
      simp only [ite_true, or_self, zero_add, one_ne_zero, ite_false] at hx hy
      rw [hx, hy]; exact hab
    · obtain rfl := lem hi
      simp only [ite_true, or_self, zero_add, one_ne_zero, ite_false] at hx hy
      rw [hx, hy]; exact h1
    · have : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa using hab.ne
      · simpa using hab.ne.symm
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      simp only [ite_true, one_ne_zero, ite_false, Finset.mem_singleton] at hx hy
      subst hx; subst hy
      simp
    · obtain rfl := lem hi
      simp only [ite_true, or_self, zero_add, one_ne_zero, ite_false] at hx hy
      rw [hx, hy]; exact h2
  have g0 : 0 ≤ threeGain o (2 * o) 0 0 := by
    unfold threeGain
    linarith [le_max_right (0 - (2 * o - 2 * o)) ((4 * o - 2 * o + 0 - 2 * 0) / 3)]
  have P := ThreePart.row (A := fun _ => 0) (L := fun _ => 0) (g := fun _ => 0) (Z := fun _ _ => 0) (g' := 0) X (fun i _ => by
    by_cases h : i = 0
    · simp only [h, ite_true]; exact oneSided_node a
    · simp only [h, ite_false]; exact oneSided_node b) le_rfl (by simpa using g0) (by simpa using g0)
  have e1 : growthNodes 1 (fun j => if j = 0 then ({a} : Finset V) else {b}) = {a, b} := by
    ext v; simp [growthNodes, Finset.range_add_one, or_comm]
  have e2 : growthAll 1 (fun _ => 0) (fun _ => o) = o := by simp [growthAll]
  have e3 : threeLoop 1 (fun _ => 0) (fun _ => o) (fun _ => 2 * o) = 5001 / 5000 * o := by
    simp only [threeLoop, Finset.sum_const, Finset.card_range, one_smul, smul_zero, sub_zero]
    rw [max_eq_right (by linarith)]; ring
  rw [e1, e2, e3] at P
  exact ⟨_, P⟩

/-- **One row whose parts are single nodes or single links**, with cuts of all six kinds in any order.  The links of cut `i` have lower ends `≥ ω i` and upper ends `≤ τ i`, with `2 ω ≤ τ ≤ 103/50 ω`; the link of part `i` lies in
`[o i, 2 o i]`, and a cut weighs at least `9/5` of the links beside it (`frame.heavy`). -/
structure OneSidedRow (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (o ω τ : ℕ → ℝ) (k : ℕ → MissKind) (H' : ℝ) : Prop where
  frame : MissFrame G lo N S p q (fun i => 9 / 5 * o i) ω k H'
  up : ∀ i < N, 2 * ω i ≤ τ i ∧ τ i ≤ 103 / 50 * ω i
  high : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y → hi s(x, y) ≤ τ i
  part : ∀ i ≤ N, 0 ≤ o i ∧ ((S i = {p i} ∧ q i = p i) ∨ (S i = {p i, q i} ∧ G.Adj (p i) (q i) ∧ 0 < o i ∧ o i ≤ lo s(p i, q i) ∧ hi s(p i, q i) ≤ 2 * o i))

/-- **Item (1)**: such a row is a part, whatever its length and the order of its cuts are. -/
theorem OneSidedRow.chain {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {o ω τ : ℕ → ℝ} {k : ℕ → MissKind} {H' : ℝ} (X : OneSidedRow G lo hi N S p q o ω τ k H') :
    OneSidedChain G lo hi (growthNodes N S) (p 0) (p N) := by
  have F := X.frame
  have parts : ∀ i, ∃ A L h Z, i ≤ N → OneSidedPart G lo hi (S i) (p i) (q i) A L 0 (2 * A) h Z ∧ L ≤ 4 / 5 * (9 / 5 * o i) ∧ h ≤ 9 / 5 * o i := fun i => by
    by_cases hi' : i ≤ N
    · obtain ⟨h0, ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩⟩ := X.part i hi'
      · refine ⟨0, 0, 0, fun _ => 0, fun _ => ⟨?_, by linarith, by linarith⟩⟩
        rw [h1, h2]
        exact .old (oneSided_node (p i))
      · obtain ⟨Z, hZ⟩ := oneSided_link (lo := lo) (hi := hi) h2 h3 h4 h5 le_rfl
        rw [h1]
        exact ⟨_, _, _, Z, fun _ => ⟨.old hZ, by linarith, le_rfl⟩⟩
    · exact ⟨0, 0, 0, fun _ => 0, fun h => absurd h hi'⟩
  choose A L h Z hP using parts
  have hv : ∀ i < N, 9 / 5 * o i ≤ ω i ∧ 9 / 5 * o (i + 1) ≤ ω i := F.heavy
  exact ⟨_, _, _, _, _, _, .row (L' := max (oneSidedLoop N L (fun i => 2 * A i) ω τ) (oneSidedLoop N (fun j => L (N - j)) (fun j => 2 * A (N - j)) (fun j => ω (N - 1 - j)) (fun j => τ (N - 1 - j))))
    ⟨⟨F.some, F.first, F.last, F.pos, F.cut, F.low, F.apart, F.only, fun i hi => ⟨(hP i hi.le).2.2.trans (hv i hi).1, (hP (i + 1) hi).2.2.trans (hv i hi).2⟩, F.cap⟩, X.up, X.high,
      fun i hi => Or.inl (by linarith [(hP i hi.le).2.1, (hv i hi).1]), fun i hi => Or.inl (by linarith [(hP (i + 1) hi).2.1, (hv i hi).2])⟩
    (fun i hi => (hP i hi).1) (le_max_left _ _) (le_max_right _ _)⟩

end Nest

/-! ## The strategy -/

section Rule

variable {I : Instance}

/-- The graph with its announced intervals consists of nested rows of this file from `s` to `t`. -/
def OneSidedNested (K : Known) : Prop := OneSidedChain K.G K.lo K.hi Finset.univ K.s K.t

/-- A block of `EstimatesThreeRow`, or nested rows of this file from its entry to its exit. -/
def OneSidedBlock (K : Known) (B : Finset (Fin K.n)) (g e : Fin K.n) : Prop := ThreeBlock K B g e ∨ OneSidedChain K.G K.lo K.hi B g e

theorem oneSided_plan_block {K : Known} {B : Finset (Fin K.n)} {g e : Fin K.n} (h : OneSidedChain K.G K.lo K.hi B g e) :
    ∃ T, ModesPlan K.G (fun w => ∀ e ∈ K.G.edgeSet, K.lo e ≤ w e ∧ w e ≤ K.hi e) B g e growthRatio T := by
  obtain ⟨T, hT⟩ := h.plan fun a b hab => (K.lo_pos _ hab.1).le
  exact ⟨T, hT.online, hT.tour, fun w hw => hT.cost w fun a b hab => hw _ hab.1⟩

theorem oneSided_global {K : Known} (h : OneSidedNested K) : ∃ T, ModesGlobal K growthRatio T := by
  obtain ⟨W, hW⟩ := oneSided_plan_block h
  have hR : BranchLink K.G Finset.univ = K.G.Adj := by
    funext a b; simp [BranchLink]
  have hM : ∀ T, IsTour K T ↔ ModesTour K.G Finset.univ K.s K.t T := fun T =>
    ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩,
      fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
  exact ⟨W, hW.online, fun w => (hM _).2 (hW.tour w), fun w hw P hP => hW.cost w hw P ((hM P).1 hP)⟩

theorem oneSided_layout_plan {K : Known} {C : BranchLayout K.n} (hC : BranchTree K C) (h : ∀ j, OneSidedBlock K (C.block j) (C.gate j) (C.exit K.s K.t j)) :
    ∃ T, ModesGlobal K growthRatio T := by
  have hβ := growthRatio_bounds.1
  refine modes_compose hC (by linarith) fun j => ?_
  have hg := C.gate_mem j
  have he := hC.exit_mem j
  rcases h j with ((((hs | hl) | hl) | hl) | hl) | hl
  · exact chords_small (chords_tour_small hs hg he) hg (by
      rcases hs with ⟨a, b, -, hs⟩ | hs
      · rw [hs]; exact Finset.card_le_two
      · omega) hβ.le fun w hw a b hab => (K.lo_pos _ hab.1).trans_le (hw _ hab.1).1
  · exact mixed_plan_block hl
  · exact middle_plan_block hl
  · exact miss_plan_block hl
  · exact threeRow_plan_block hl
  · exact oneSided_plan_block hl

/-- **Nested rows of this file**: `growthRule` has ratio at most `2 - 1/10000`, for all true weights. -/
theorem oneSided_nested (h : OneSidedNested I.known) : ratio growthRule I ≤ 2 - 1 / 10000 :=
  ((growthRule_of_plan I).2.2 (oneSided_global h)).trans (min_le_right _ _)

/-- **Trees of blocks**: the same ratio.  A block may also be one of `EstimatesThreeRow`. -/
theorem oneSided_tree {C : BranchLayout I.known.n} (hC : BranchTree I.known C) (h : ∀ j, OneSidedBlock I.known (C.block j) (C.gate j) (C.exit I.known.s I.known.t j)) :
    ratio growthRule I ≤ 2 - 1 / 10000 :=
  ((growthRule_of_plan I).2.2 (oneSided_layout_plan hC h)).trans (min_le_right _ _)

/-- **Item (1)**: one row of single nodes and single links, of any length, with cuts of all six kinds in any order.  `growthRule` has ratio at most `2 - 1/10000`; the constant depends on nothing. -/
theorem oneSided_row {N : ℕ} {S : ℕ → Finset (Fin I.known.n)} {p q : ℕ → Fin I.known.n} {o ω τ : ℕ → ℝ} {k : ℕ → MissKind} {H' : ℝ} (X : OneSidedRow I.known.G I.known.lo I.known.hi N S p q o ω τ k H')
    (hS : growthNodes N S = Finset.univ) (hs : p 0 = I.known.s) (ht : p N = I.known.t) : ratio growthRule I ≤ 2 - 1 / 10000 := by
  have := X.chain
  rw [hS, hs, ht] at this
  exact oneSided_nested this

/-- **The instances of this file and of `EstimatesThreeRow`, all together.**  It does not contain the instances of `EstimatesRowLengths` (`RowLengthsNested`, `RowLengthsTree` and their levels): those stand outside it, and only the later `OneSidedMixTree` of `EstimatesOneSidedMix` contains them. -/
def OneSidedTree (K : Known) : Prop :=
  OneSidedNested K ∨ ThreeTree K ∨ ∃ C : BranchLayout K.n, BranchTree K C ∧ ∀ j, OneSidedBlock K (C.block j) (C.gate j) (C.exit K.s K.t j)

/-- **No family of these trees proves row E2 at `ϑ = 2`**: a bound that some of these instances force on every strategy is at most `2 - 1/10000`. -/
theorem oneSided_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, OneSidedTree I.known ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 10000 := by
  obtain ⟨I, h1, h2⟩ := h growthRule fun I => (growthRule_of_plan I).1
  rcases h1 with h | h | ⟨C, hC, h⟩
  · exact h2.trans (oneSided_nested h)
  · rcases h with h | h | ⟨C, hC, h⟩
    · exact h2.trans (threeRow_nested h)
    · rcases h with h | (h | h | ⟨C, hC, h⟩) | ⟨C, hC, h⟩
      exacts [h2.trans (missRule_nested h), h2.trans (middleRule_nested h), h2.trans (mixedRule_nested h), h2.trans (middleRule_tree hC h), h2.trans (missRule_tree hC h)]
    · exact h2.trans (threeRow_tree hC h)
  · exact h2.trans (oneSided_tree hC h)

end Rule

/-! ## The instances exist -/

section Copy

variable {V V' : Type} [DecidableEq V] [DecidableEq V']

omit [DecidableEq V'] in
/-- A copy of a layout inside another graph. -/
theorem OneSidedLayout.copy (f : V ↪ V') {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V}
    {L g H ω τ : ℕ → ℝ} {k : ℕ → MissKind} {H' : ℝ} (X : OneSidedLayout G lo hi N S p q L g H ω τ k H') (hp : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i)
    (hf : ∀ x ∈ growthNodes N S, ∀ y ∈ growthNodes N S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) :
    OneSidedLayout G' lo' hi' N (fun i => (S i).map f) (fun i => f (p i)) (fun i => f (q i)) L g H ω τ k H' := by
  have Y := X.frame
  have port : ∀ {i x}, i ≤ N → (x = p i ∨ x = q i) → x ∈ growthNodes N S := fun hi hx => growth_sub hi S (by
    rcases hx with rfl | rfl
    exacts [(hp _ hi).1, (hp _ hi).2])
  have out : ∀ {i : ℕ} {x' : V'}, (x' = f (p i) ∨ x' = f (q i)) → ∃ x, x' = f x ∧ (x = p i ∨ x = q i) := fun h => by
    rcases h with rfl | rfl
    exacts [⟨_, rfl, Or.inl rfl⟩, ⟨_, rfl, Or.inr rfl⟩]
  have adj : ∀ {i x y}, i < N → (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → (G'.Adj (f x) (f y) ↔ G.Adj x y) := fun hi hx hy => (hf _ (port hi.le hx) _ (port hi hy)).1
  refine ⟨⟨Y.some, congrArg f Y.first, congrArg f Y.last, Y.pos, fun i hi => miss_cut_copy f (Y.cut i hi) (adj hi), fun i hi x' y' hx hy hxy => ?_, fun i hi j hj hij => ?_,
    fun i j hij hj x' hx y' hy hxy => ?_, Y.heavy, Y.cap⟩, X.up, fun i hi x' y' hx hy hxy => ?_, X.fit, X.tif⟩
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
theorem OneSidedPart.copy (f : V ↪ V') {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} {S : Finset V} {p q : V} {A L g ζ H : ℝ}
    {Z : (Sym2 V → ℝ) → ℝ} (h : OneSidedPart G lo hi S p q A L g ζ H Z) : (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧
      (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → ∃ Z', OneSidedPart G' lo' hi' (S.map f) (f p) (f q) A L g ζ H Z' := by
  induction h with
  | old h =>
    intro hf
    obtain ⟨Z', hZ'⟩ := h.copy f hf
    exact ⟨Z', .old hZ'⟩
  | flip h ih =>
    intro hf
    obtain ⟨Z', hZ'⟩ := ih hf
    exact ⟨Z', .flip hZ'⟩
  | @row N S p q A L g ζ H Z ω τ k H' L' X h h1 h2 ih =>
    intro hf
    have hp : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => by
      have := (h i hi).main.1 _ subset_rfl; exact ⟨this.memp, this.memq⟩
    choose! Z' hZ' using fun i (hi : i ≤ N) => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)
    rw [firstLinks_nodes_map]
    exact ⟨_, OneSidedPart.row (p := fun i => f (p i)) (q := fun i => f (q i)) (X.copy f hp hf) hZ' h1 h2⟩

end Copy

/-- **A good box** for cuts of weight `o` beside it: it consists of nested rows of this file, a round trip costs at most `4/5 o` more, the offline cost is at most `9/8 o`, links from outside weigh at least `o`, and all intervals are
`[ℓ, u]` with `0 < ℓ ≤ u ≤ 2 ℓ`. -/
def OneSidedGood (X : GrowthBox) (o : ℝ) : Prop :=
  (∃ A L g ζ Z, @OneSidedPart X.V X.dec X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) A L g ζ o Z ∧ L ≤ 4 / 5 * o ∧ ζ ≤ 9 / 8 * o) ∧
    (∀ a b, X.G.Adj a b → 0 < X.lo s(a, b) ∧ X.lo s(a, b) ≤ X.hi s(a, b) ∧ X.hi s(a, b) ≤ 2 * X.lo s(a, b)) ∧ X.port false ≠ X.port true

/-- **The kinds of the cuts** in a row with `M` boxes: any kind for the inner cuts.  At the first and the last cut one part is a single node, so there a cut is full or all its links lead to one port of the box. -/
def OneSidedPattern (M : ℕ) (κ : ℕ → MissKind) : Prop := ∀ i ≤ M, κ i = .full ∨ (κ i = .into ∧ i < M) ∨ (κ i = .out ∧ 1 ≤ i) ∨ (1 ≤ i ∧ i < M)

/-- The box with its two ports exchanged. -/
def oneSidedFlip (X : GrowthBox) : GrowthBox := { X with port := fun b => X.port (!b) }

theorem OneSidedGood.flip {X : GrowthBox} {o : ℝ} (h : OneSidedGood X o) : OneSidedGood (oneSidedFlip X) o := by
  obtain ⟨⟨A, L, g, ζ, Z, h1, h2⟩, h3, h4⟩ := h
  let _ : DecidableEq (oneSidedFlip X).V := X.dec
  let _ : Fintype (oneSidedFlip X).V := X.fin
  exact ⟨⟨A, L, g, ζ, Z, OneSidedPart.flip h1, h2⟩, h3, h4.symm⟩

section Boxes

variable {M : ℕ} {X : Fin M → GrowthBox}

/-- **A row of good boxes is good**, for every pattern of kinds, if the next cuts weigh at least `11/2 (M + 1)` times as much. -/
theorem oneSidedBox_good {ω H' : ℝ} (h : ∀ j, OneSidedGood (X j) ω) (h0 : 0 < ω) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ 1001 / 1000) {κ : ℕ → MissKind} (hκ : OneSidedPattern M κ)
    (hH' : 11 / 2 * ((M + 1 : ℕ) : ℝ) * ω ≤ H') : OneSidedGood (missBox X ω c κ) H' := by
  have cω : ∀ e, ω ≤ c e * ω ∧ c e * ω ≤ 1001 / 1000 * ω := fun e => ⟨by nlinarith [(hc e).1], mul_le_mul_of_nonneg_right (hc e).2 h0.le⟩
  have M0 : ω ≤ ((M + 1 : ℕ) : ℝ) * ω := le_mul_of_one_le_left h0.le (by exact_mod_cast Nat.succ_pos M)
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
  have node : ∀ v, OneSidedPart G l u' {v} v v 0 0 0 (2 * 0) 0 fun _ => 0 := fun v => .old (oneSided_node v)
  have parts : ∀ i, ∃ a L g ζ h' z, i ≤ M + 1 → OneSidedPart G l u' (S i) (firstDoor X false i) (firstDoor X true i) a L g ζ h' z ∧ h' ≤ ω ∧ L ≤ 4 / 5 * ω ∧ ζ ≤ 9 / 8 * ω ∧
      (i = 0 ∨ i = M + 1 → L = 0) := fun i => by
    by_cases hi : i ≤ M + 1
    · rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · refine ⟨0, 0, 0, 2 * 0, 0, fun _ => 0, fun _ => ⟨?_, h0.le, by linarith, by linarith, fun _ => rfl⟩⟩
        have e : S 0 = {Sum.inl false} := by
          ext u; rw [hS]; rcases u with (_ | _) | ⟨j, x⟩ <;> simp [growthPos]
        rw [e]; exact node _
      · refine ⟨0, 0, 0, 2 * 0, 0, fun _ => 0, fun _ => ⟨?_, h0.le, by linarith, by linarith, fun _ => rfl⟩⟩
        have e : S (M + 1) = {Sum.inl true} := by
          ext u; rw [hS]; rcases u with (_ | _) | ⟨j, x⟩ <;> simp [growthPos]; exact fun h => absurd h (Nat.ne_of_lt j.isLt)
        rw [e, firstLinks_door_last, firstLinks_door_last]; exact node _
      · obtain ⟨⟨a, L, g, ζ, z, hP, hL, hζ⟩, -, -⟩ := h j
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
        refine ⟨a, L, g, ζ, ω, z', fun _ => ⟨?_, le_rfl, hL, hζ, fun hj => by have := j.isLt; omega⟩⟩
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
  choose a L g ζ h' z hP using parts
  have base := (firstLinks_box_layout h0 (fun i hi => (hP i hi).2.1) (fun i _ => hS i) (g := (growthRow X ω).G) (l := (growthRow X ω).lo) (u' := (growthRow X ω).hi)
    (fun _ _ => Iff.rfl) (fun _ _ => rfl) fun _ _ => rfl).base
  have pos : ∀ {i x y}, i < M + 1 → (x = firstDoor X false i ∨ x = firstDoor X true i) → (y = firstDoor X false (i + 1) ∨ y = firstDoor X true (i + 1)) → growthPos x ≠ growthPos y := fun {i x y} hi hx hy => by
    have px : growthPos x = i := by rcases hx with rfl | rfl <;> exact (firstLinks_door_pos _ hi.le).1
    have py : growthPos y = i + 1 := by rcases hy with rfl | rfl <;> exact (firstLinks_door_pos _ hi).1
    omega
  have K : OneSidedLayout G l u' (M + 1) S (firstDoor X false) (firstDoor X true) L g h' (fun _ => ω) (fun _ => 2 * (1001 / 1000) * ω) κ H' := by
    refine ⟨⟨base.some, base.first, base.last, fun _ _ => h0, fun i hi => miss_box_cut_of hκ (fun j => (h j).2.2) (fun _ _ => Iff.rfl) (Nat.le_of_lt_succ hi),
      fun i hi x y hx hy _ => ?_, base.apart, fun i j hij hj x hx y hy hxy => base.only i j hij hj x hx y hy (miss_adj_sub hxy), base.heavy, fun _ _ => by linarith⟩,
      fun _ _ => ⟨by linarith, by linarith⟩, fun i hi x y hx hy _ => ?_, fun i hi => Or.inl (hP i hi.le).2.2.1, fun i hi => Or.inl (hP (i + 1) hi).2.2.1⟩
    · rw [show l s(x, y) = c s(x, y) * ω from mixedGlue_out _ _ (pos hi hx hy)]
      exact (cω _).1
    · rw [show u' s(x, y) = 2 * (c s(x, y) * ω) from mixedGlue_out _ _ (pos hi hx hy)]
      linarith [(cω s(x, y)).2]
  have bound : ∀ (L ζ : ℕ → ℝ), (∀ i ≤ M + 1, L i ≤ 4 / 5 * ω ∧ ζ i ≤ 9 / 8 * ω) → L (M + 1) = 0 → oneSidedLoop (M + 1) L ζ (fun _ => ω) (fun _ => 2 * (1001 / 1000) * ω) ≤ 4 / 5 * H' := fun L ζ hb hl => by
    have := Finset.sum_le_card_nsmul (Finset.range (M + 1)) (oneSidedExtra L ζ (fun _ => ω) fun _ => 2 * (1001 / 1000) * ω) (43 / 10 * ω) fun j hj => by
      obtain ⟨b1, b2⟩ := hb j (Finset.mem_range.1 hj).le
      have : max (L j) (2 * ζ j) ≤ 9 / 4 * ω := max_le (by linarith) (by linarith)
      unfold oneSidedExtra; linarith
    rw [Finset.card_range, nsmul_eq_mul] at this
    unfold oneSidedLoop
    rw [hl]
    linarith
  have := OneSidedPart.row K (fun i hi => (hP i hi).1) (bound L ζ (fun i hi => ⟨(hP i hi).2.2.1, (hP i hi).2.2.2.1⟩) ((hP _ le_rfl).2.2.2.2 (Or.inr rfl)))
    (bound (fun j => L (M + 1 - j)) (fun j => ζ (M + 1 - j)) (fun i _ => ⟨(hP _ (Nat.sub_le _ _)).2.2.1, (hP _ (Nat.sub_le _ _)).2.2.2.1⟩)
      (by rw [Nat.sub_self]; exact (hP 0 (Nat.zero_le _)).2.2.2.2 (Or.inl rfl)))
  rw [firstLinks_box_nodes fun i _ => hS i, firstLinks_door_zero, firstLinks_door_last] at this
  refine ⟨_, _, _, _, _, this, le_rfl, ?_⟩
  have s1 := Finset.sum_le_card_nsmul (Finset.range (M + 1 + 1)) ζ (9 / 8 * ω) fun j hj => (hP j (by have := Finset.mem_range.1 hj; omega)).2.2.2.1
  rw [Finset.card_range, nsmul_eq_mul] at s1
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast at s1 M0 hH' ⊢
  linarith

end Boxes

/-- The box that is a single link `[1, 2]`. -/
noncomputable def oneSidedBase : GrowthBox := missBox (M := 0) (fun j => j.elim0) 1 (fun _ => 1) fun _ => .full

theorem oneSided_base_good {o : ℝ} (h : 9 / 5 ≤ o) : OneSidedGood oneSidedBase o := by
  let fR : Fintype oneSidedBase.V := oneSidedBase.fin
  let dR : DecidableEq oneSidedBase.V := oneSidedBase.dec
  obtain ⟨-, h2, h3⟩ := mixedRow_first_cut (M := 0) (fun j => j.elim0) 1 (fun _ => 1) false
  have adj : oneSidedBase.G.Adj (oneSidedBase.port false) (oneSidedBase.port true) := (missBox_adj (M := 0) (X := fun j => j.elim0) (κ := fun _ => .full) (Nat.zero_le _) false false).2 ⟨false, false, rfl, rfl, rfl⟩
  have h2 : oneSidedBase.lo s(oneSidedBase.port false, oneSidedBase.port true) = 1 := h2.trans (by norm_num)
  have h3 : oneSidedBase.hi s(oneSidedBase.port false, oneSidedBase.port true) = 2 := h3.trans (by norm_num)
  have all : (Finset.univ : Finset oneSidedBase.V) = {oneSidedBase.port false, oneSidedBase.port true} := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases u with (_ | _) | ⟨j, x⟩
    exacts [Or.inl rfl, Or.inr rfl, j.elim0]
  obtain ⟨Z, hZ⟩ := oneSided_link (lo := oneSidedBase.lo) (hi := oneSidedBase.hi) adj one_pos h2.ge (by rw [h3]; norm_num) (H := o) (by linarith)
  refine ⟨⟨_, _, _, _, Z, by rw [all]; exact .old hZ, by linarith, by linarith⟩, fun a b hab => ?_, adj.ne⟩
  have ha := Finset.mem_univ a
  have hb := Finset.mem_univ b
  rw [all, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab.ne
  · rw [h2, h3]; norm_num
  · rw [Sym2.eq_swap, h2, h3]; norm_num
  · exact absurd rfl hab.ne

/-- A copy of a good box is an instance of this file. -/
theorem OneSidedGood.chain {X : GrowthBox} {o : ℝ} (h : OneSidedGood X o) {m : ℕ} (e : X.V ≃ Fin m) {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ}
    (h1 : ∀ a b, G.Adj (e a) (e b) ↔ X.G.Adj a b) (h2 : ∀ a b, lo s(e a, e b) = X.lo s(a, b) ∧ hi s(e a, e b) = X.hi s(a, b)) :
    OneSidedChain G lo hi Finset.univ (e (X.port false)) (e (X.port true)) := by
  obtain ⟨⟨A, L, g, ζ, Z, hP, -⟩, -, -⟩ := h
  let fX := X.fin
  let dX := X.dec
  obtain ⟨Z', hZ'⟩ := hP.copy e.toEmbedding (G' := G) (lo' := lo) (hi' := hi) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩
  exact ⟨A, L, g, ζ, o, Z', by simpa using hZ'⟩

theorem OneSidedGood.nested {X : GrowthBox} {o : ℝ} (h : OneSidedGood X o) {K : Known} (hK : FirstCopy X K) : OneSidedNested K := by
  obtain ⟨e, h1, h2, h3, h4⟩ := hK
  unfold OneSidedNested
  rw [h3, h4]
  exact h.chain e h1 h2

/-! ## Levels of every depth -/

/-- **Levels.**  Level `0` is a single link `[1, 2]`.  A box of level `n + 1` is a row of at least one and at most `m` boxes of level `n`, which may differ; each row has its own length and its own `OneSidedPattern`; every link has a
lower end of its own in `[o n, 1001/1000 o n]`, and twice that as upper end.  A box may be read from its other end (`flip`), so a one-sided cut may lead to either port. -/
inductive OneSidedLevels (m : ℕ) (o : ℕ → ℝ) : ℕ → GrowthBox → Prop
  | zero : OneSidedLevels m o 0 oneSidedBase
  | flip {n : ℕ} {X : GrowthBox} (h : OneSidedLevels m o n X) : OneSidedLevels m o n (oneSidedFlip X)
  | succ {n M : ℕ} (h1 : 1 ≤ M) (hM : M ≤ m) {X : Fin M → GrowthBox} (h : ∀ j, OneSidedLevels m o n (X j)) {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ 1001 / 1000) {κ : ℕ → MissKind}
      (hκ : OneSidedPattern M κ) : OneSidedLevels m o (n + 1) (missBox X (o n) c κ)

variable {m n : ℕ} {o : ℕ → ℝ} {X : GrowthBox}

theorem oneSidedLevels_good (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 11 / 2 * ((m + 1 : ℕ) : ℝ) * o n ≤ o (n + 1)) (h : OneSidedLevels m o n X) : OneSidedGood X (o n) := by
  have pos : ∀ n, 0 < o n := fun n => by
    induction n with
    | zero => linarith
    | succ n ih => exact lt_of_lt_of_le (by positivity) (h1 n)
  induction h with
  | zero => exact oneSided_base_good h0
  | flip _ ih => exact ih.flip
  | @succ n M _ hM X _ c hc κ hκ ih =>
    refine oneSidedBox_good ih (pos n) hc hκ (le_trans ?_ (h1 n))
    have : ((M + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hM
    exact mul_le_mul_of_nonneg_right (by linarith) (pos n).le

theorem oneSidedLevels_link (h : OneSidedLevels m o n X) : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b) := by
  have key : ∀ {M : ℕ} (X : Fin M → GrowthBox) (ω : ℝ) (c : Sym2 (GrowthSum X) → ℝ) (κ : ℕ → MissKind), ∃ a b, (missBox X ω c κ).G.Adj a b ∧ (missBox X ω c κ).hi s(a, b) = 2 * (missBox X ω c κ).lo s(a, b) :=
    fun X ω c κ => by
      obtain ⟨-, h2, h3⟩ := mixedRow_first_cut X ω c false
      exact ⟨firstDoor X false 0, firstDoor X false 1, (missBox_adj (Nat.zero_le _) false false).2 ⟨false, false, by cases κ 0 <;> rfl, rfl, rfl⟩, h3.trans (congrArg _ h2.symm)⟩
  induction h with
  | zero => exact key _ _ _ _
  | flip _ ih => exact ih
  | succ => exact key _ _ _ _

theorem oneSidedLevels_card (h : OneSidedLevels m o n X) : n + 2 ≤ Nat.card X.V := by
  have fin : ∀ X : GrowthBox, Finite X.V := fun X => let _ := X.fin; Finite.of_fintype _
  have h2 : Nat.card Bool = 2 := by simp
  induction h with
  | zero =>
    have := fin oneSidedBase
    have h := Nat.card_le_card_of_injective (β := oneSidedBase.V) (Sum.inl : Bool → GrowthSum _) Sum.inl_injective
    omega
  | flip _ ih => exact ih
  | @succ n M h1 hM X h c hc κ hκ ih =>
    have := fin (missBox X (o n) c κ)
    have := fin (X ⟨0, h1⟩)
    let f : Bool ⊕ (X ⟨0, h1⟩).V → GrowthSum X := Sum.map id fun x => ⟨⟨0, h1⟩, x⟩
    have hf : Function.Injective f := Function.injective_id.sumMap fun a b h => by simpa using h
    have h := Nat.card_le_card_of_injective (β := (missBox X (o n) c κ).V) f hf
    rw [Nat.card_sum] at h
    have := ih ⟨0, h1⟩
    omega

/-- **One-sided cuts at every depth, in any order**, if the weights grow by a factor of at least `11/2 (m + 1)` from level to level: each box is an instance of the model with `ϑ = 2` and at least `n + 2` nodes, and `growthRule` has ratio at
most `2 - 1/10000` on it for all true weights. -/
theorem oneSided_levels (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 11 / 2 * ((m + 1 : ℕ) : ℝ) * o n ≤ o (n + 1)) (h : OneSidedLevels m o n X) : MixedSolved n X := by
  have hX := oneSidedLevels_good h0 h1 h
  obtain ⟨K, h2, h3⟩ := miss_known_of hX.2.1 hX.2.2 (fun e _ _ _ h1 h3 h0 => (hX.chain e h1 h3).plan h0) (oneSidedLevels_link h)
  refine ⟨⟨K, h2, h3, ?_⟩, fun I hI => oneSided_nested (hX.nested hI)⟩
  obtain ⟨e, -⟩ := h2
  have := oneSidedLevels_card h
  rwa [Nat.card_congr e, Nat.card_fin] at this

/-- **Item (1), the instances exist, for every length and every order of the kinds**: `M` single links `[1, 2]` in a row, cuts of weight `o ≥ 9/5`, any `OneSidedPattern`, and each link read from either end (`r j`).  Each of these boxes is
an instance with `ϑ = 2`, on which `growthRule` has ratio at most `2 - 1/10000`, and its cuts have the kinds of the pattern. -/
theorem oneSided_exists {M : ℕ} (hM : 1 ≤ M) {κ : ℕ → MissKind} (hκ : OneSidedPattern M κ) (r : Fin M → Bool) {o : ℝ} (ho : 9 / 5 ≤ o) :
    ∃ Y : Fin M → GrowthBox, (∀ j, Y j = if r j then oneSidedFlip oneSidedBase else oneSidedBase) ∧ MixedSolved 1 (missBox Y o (fun _ => 1) κ) ∧
      ∀ i ≤ M, MissCut (missBox Y o (fun _ => 1) κ).G (firstDoor Y false) (firstDoor Y true) i (κ i) := by
  let O : ℕ → ℝ := fun n => o * (11 / 2 * ((M + 1 : ℕ) : ℝ)) ^ n
  have e0 : O 0 = o := by simp [O]
  have hY : ∀ j, OneSidedLevels M O 0 (if r j then oneSidedFlip oneSidedBase else oneSidedBase) := fun j => by
    split_ifs
    exacts [.flip .zero, .zero]
  have h0 : 9 / 5 ≤ O 0 := by rwa [e0]
  have h1 : ∀ n, 11 / 2 * ((M + 1 : ℕ) : ℝ) * O n ≤ O (n + 1) := fun n => le_of_eq (by simp only [O, pow_succ]; ring)
  refine ⟨fun j => if r j then oneSidedFlip oneSidedBase else oneSidedBase, fun _ => rfl, ?_, fun i hi => miss_box_cut_of hκ (fun j => (oneSidedLevels_good h0 h1 (hY j)).2.2) (fun _ _ => Iff.rfl) hi⟩
  have := oneSided_levels h0 h1 (.succ hM le_rfl hY (c := fun _ => 1) (fun _ => by norm_num) hκ)
  rwa [e0] at this

/-- The pattern in which every cut but the first and the last is of the kind `κ₀`. -/
def oneSidedAll (κ₀ : MissKind) (m i : ℕ) : MissKind := if 1 ≤ i ∧ i < m then κ₀ else .full

theorem oneSidedAll_pattern (κ₀ : MissKind) (m : ℕ) : OneSidedPattern m (oneSidedAll κ₀ m) := fun i _ => by
  by_cases h : 1 ≤ i ∧ i < m
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inl (ite_eq_right h)

/-- **At every depth** there are boxes in which all inner cuts are of one kind `κ₀`, for instance all one-sided. -/
theorem oneSided_levels_exist (κ₀ : MissKind) (hm : 1 ≤ m) (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 11 / 2 * ((m + 1 : ℕ) : ℝ) * o n ≤ o (n + 1)) (n : ℕ) : ∃ Y : Fin m → GrowthBox,
    OneSidedLevels m o (n + 1) (missBox Y (o n) (fun _ => 1) (oneSidedAll κ₀ m)) ∧
      ∀ i, 1 ≤ i → i < m → MissCut (missBox Y (o n) (fun _ => 1) (oneSidedAll κ₀ m)).G (firstDoor Y false) (firstDoor Y true) i κ₀ := by
  have ex : ∀ n, ∃ X, OneSidedLevels m o n X := fun n => by
    induction n with
    | zero => exact ⟨_, .zero⟩
    | succ n ih =>
      obtain ⟨X, hX⟩ := ih
      exact ⟨_, .succ hm le_rfl (fun _ => hX) (c := fun _ => 1) (fun _ => by norm_num) (oneSidedAll_pattern κ₀ m)⟩
  obtain ⟨Y, hY⟩ := ex n
  refine ⟨fun _ => Y, .succ hm le_rfl (fun _ => hY) (fun _ => by norm_num) (oneSidedAll_pattern κ₀ m), fun i i1 i2 => ?_⟩
  have := miss_box_cut_of (X := fun _ : Fin m => Y) (oneSidedAll_pattern κ₀ m) (fun _ => (oneSidedLevels_good h0 h1 hY).2.2)
    (g := (missBox (fun _ : Fin m => Y) (o n) (fun _ => 1) (oneSidedAll κ₀ m)).G) (fun _ _ => Iff.rfl) (i := i) i2.le
  rwa [show oneSidedAll κ₀ m i = κ₀ from ite_eq_left ⟨i1, i2⟩] at this

end MobilityMatters.Survey.OnlineExploration.EstimatesOneSided
