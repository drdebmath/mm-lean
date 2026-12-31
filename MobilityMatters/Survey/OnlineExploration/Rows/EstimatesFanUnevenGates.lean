module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanManyGates

@[expose] public section

/-!
# Online exploration, variant `estimates`: ladders with gaps that matter next to much lighter gaps, a gain that does not fall with the quotients

Hub task #7648 (continues `EstimatesFanManyGates`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  Of the task, **item (2) is proved in full** (short links `1, ε, 1, ε, …`, any length, any `ε` in `(0, 1]`, any rungs and long links, either direction, and any two ends).  **Item (1) is proved
only if no two of the gaps with arbitrary quotients are next to each other**; in general it is open.  Of item (3) only a small part is proved (at most one lighter gap on each side).

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `j` lies between the columns `j` and `j + 1` and has two side links.  `m j` is the lower weight of the shorter one (`fanTwoGatesMin`).  `Λ` is a set of gaps of which no two are next to each other; **nothing** is asked of the side links there.

1. **The gain** (`fanUnevenGates_gain`): if `τ j ≥ 0`, for each gap `j` outside `Λ`, is at most the side links in gap `j`, in each gap next to it outside `Λ`, and behind each gap of `Λ` next to it, one online plan gains `(∑ τ j) / 120000` against every offline walk, for any two ends.  `fanManyGates_gain` is
   the case that `Λ` is empty (with a better constant).
2. **The class** `FanUnevenGates C`: `m j` is at most `C` times that of the next gap outside `Λ` on either side, and the side `false` together is at most `C` times the `m j` outside `Λ`.  The ratio is at most `min(ϑ, 2) - 1 / (10³⁷ C²)` for `5/3 ≤ ϑ ≤ 2` (`FanUnevenGates.plan`, `fanUnevenGates_ratio`), for any
   number of gaps, any quotients at the gaps of `Λ`, any rungs, any long links, any two ends `s` and `t`, on the short or the long side.
3. **Item (2)** (`fanUnevenGates_pattern`): short links of two lengths in turn, beginning with either one, are in the class with `C = 3`; one algorithm has ratio at most `min(ϑ, 2) - 10⁻³⁸` on all of them (`fanUnevenGates_ratio_three`).  `fanUnevenGates_example` has the instances.
4. **A part of item (3)** (`fanUnevenGates_single`): at most three gaps, one that matters and at most one other on each side of it, any two ends.

## Proof

*Pairs of links.*  Two links are a pair if light ways lead from the ends of one to the ends of the other.  The robot follows a walk `P` of least lower weight.  At a link of `P` whose partner is not on `P` it goes along the light way, looks at the partner, and takes the cheaper one.
`fanUnevenGates_ledger` is the account of this plan for **any** family of pairs in which each link has at most one partner: a pair gains if the offline walk `Z` uses one of its links, and loses only a little if `Z` uses neither; a link without a partner gains if both walks use it.  The method is that of
`longRungs_gain`, where the pairs are the two side links of a gap.

*A light gap.*  Contract its light side link.  Its two rungs and its other side link form a triangle.  A walk that leaves out a side link in each gap next to it uses at least two links of the triangle (`fanUnevenGates_two`).  So `P` and `Z` have one of them in common.  Either one of the three is light against
the two others; then these two are a pair, and each walk uses one of them.  Or none is light, and the common one gains (`fanUnevenGates_block`, `fanUnevenGates_pays`).

*A gap that matters.*  If the two nodes of each of its columns have a light way between them, by the rung or through a light gap next to it, its two side links are a pair.  If not, the rung there is long, and so is the way through the light gap.  Then the light gap pays, by the triangle; without a light gap
there, both walks use the long rung (`longRungs_rung`).  If a gap has a common side link, it pays for itself, for its neighbours, and for the losses of the pairs in light gaps next to it.

*Point (d) of the note of #7643* (a block with light long links and heavy rungs in which `P` changes its side) is settled for blocks of two columns: there the two rungs are the pair.  The look costs only the light side links, and the block is chosen from `P` and the lower weights alone, without `Z`.

## Search (evidence only, about 15 CPU-minutes, not part of any proof)

Short links `1, ε, 1, ε, …`, `s` and `t` the short ends of the columns `0` and `K`, rungs and long links over four orders of magnitude, random and then hill climbing.  The program computes, in floating point, the exact value of a **finite** game, in which the adversary picks each true weight from `{1, θ}` times the lower end
when the robot first sees it.  For the real game this is only a bound: from below for the ratio of the instance, from above for its gain.  Largest ratio found, for `ε = 1/10`, `1/100`, `0`:

| short links | instances per entry | `θ = 5/3` | `θ = 9/5` | `θ = 2` |
|---|---|---|---|---|
| `1, ε` | about 17000 | `1.135`, `1.120`, `1.121` | `1.152`, `1.141`, `1.140` | `1.181`, `1.160`, `1.165` |
| `ε, 1, ε` | about 1200 | `1.220`, `1.115`, `1.107` | `1.234`, `1.128`, `1.127` | `1.258`, `1.135`, `1.161` |
| `1, ε, 1` | about 2700 | `1.259`, `1.302`, `1.331` | `1.299`, `1.356`, `1.370` | `1.387`, `1.420`, `1.423` |

For three gaps that matter (`1, ε, 1, ε, 1`) only 4 to 12 periodic instances per entry were computed, which says almost nothing.

## Status

"Ladder data" means: `RungsLadder`, `5/3 ≤ θ ≤ 2`, lower ends `> 0`, both ends in the ladder.

| source | Lean | status |
|---|---|---|
| (none) look along a way, then take the cheaper of two links | `fanUnevenGates_look`, `FanUnevenGatesSwap.plan` | PROVED (hypotheses: the two links and the two ways exist; for the second the ways cost at most `d`) |
| (none) a fixed walk with a local plan for each link | `fanUnevenGates_replace` | PROVED (hypotheses: `RungsLadder`, a walk through all nodes, a local plan for each link) |
| (none) the account for any family of pairs | `fanUnevenGates_ledger` | PROVED (hypotheses: `RungsLadder`, `θ > 1`, lower ends `> 0`, `P` a walk of least lower weight, each link in at most one pair, a pair of weight `m` has lower ends at least `m` and ways of at most `m (θ - 1) / (4 (θ + 2))`) |
| (none) what walks use at a light gap | `fanUnevenGates_rungs`, `fanUnevenGates_two`, `fanUnevenGates_three` | PROVED (hypotheses: `RungsLadder`, a walk through all nodes, an unused side link in each gap next to it; for the third also in the gap itself) |
| (none) the account of a light gap and of the others | `fanUnevenGates_block`, `fanUnevenGates_pays`, `fanUnevenGates_heavy` | PROVED (hypotheses: `FanUnevenGatesData`, `FanUnevenGatesBook`; for the second and third two walks through all nodes; for the second a long rung and a long way through the light gap, and no common side link next to it) |
| (none) the gain from the data | `fanUnevenGates_core` | PROVED (hypotheses: `FanUnevenGatesData`, both ends in the ladder) |
| (none) gain `(∑ τ j) / 120000`, any two ends | `fanUnevenGates_gain` | PROVED (hypotheses: ladder data, no two gaps of `Λ` next to each other, `τ` as in result 1) |
| (none) ratio for the class | `FanUnevenGates.plan`, `fanUnevenGates_ratio` | PROVED (hypotheses: `FanUnevenGates C`, `1 ≤ C`, `5/3 ≤ ϑ ≤ 2`; for the plan lower ends `> 0` and `η·10³⁷·C² ≤ 1`) |
| (none) item (2): two lengths in turn are in the class | `fanUnevenGates_pattern` | PROVED (hypotheses: `RungsLadder`, `0 < K`, `0 < u ≤ v`, short links `v` and `u` in turn, long links at least as long as the short ones, both ends in the ladder) |
| (none) item (2): ratio `min(ϑ, 2) - 10⁻³⁸` | `fanUnevenGates_ratio_three` | PROVED (hypotheses: `FanUnevenGates 3`, `5/3 ≤ ϑ ≤ 2`) |
| (none) item (2): the instances | `fanUnevenGates_example` | PROVED (hypotheses: `n ≥ 1`, `0 < ε ≤ 1`, `r > 0`, long links at least as long as the short ones, `5/3 ≤ θ ≤ 2`, `s ≠ t`) |
| (none) part of item (3): at most three gaps | `fanUnevenGates_single` | PROVED (hypotheses: `RungsLadder`, `K ≤ 3`, `j < K`, `j = 1` if `K = 3`, the side `false` at most `C m j`, both ends in the ladder; the ratio then needs `fanUnevenGates_ratio`, which asks `1 ≤ C`) |
| (none) item (1): two or more gaps next to each other that are much lighter than the gaps around them | none | NOT STATED: open |
| (none) item (3): one gap that matters among any number of lighter ones, `s` or `t` on the long side | none | NOT STATED: open |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* **Two or more much lighter gaps next to each other** between gaps that matter (general item (1)), for example short links `1, ε, ε, 1, ε, ε, …` with `ε → 0`, unless an earlier class holds.  A block then has three or more columns.
* **Gaps outside `Λ` that differ from the next gap outside `Λ` by a large factor**, for example `1, ε, ε², …` or `1, ε, δ, ε, 1, …` with `ε` and `δ` both much smaller than `1`: the gain falls with `C`.
* **A side `false` of more than `C` times the shorter side links outside `Λ`**: in particular gaps of `Λ` that are much longer than the others together on both sides, and ladders whose short side changes by large factors.
* **Item (3)** with two or more lighter gaps on one side of the gap that matters.
* `ϑ > 2` and `ϑ < 5/3`.  Randomised algorithms.  The constants are not optimised.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanUnevenGates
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

/-! ## Two links that can take each other's place -/

section Swap

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo : Sym2 V → ℝ} {θ : ℝ}

/-- **Look along a way, then take the cheaper of two links.**  The way `A` leads from `u` to `u'`, the way `A'` from `v` to `v'`; the price is the cheaper one of `uv` and `u'v'` and twice the length of the ways.  (This is `longRungs_look_ways`; `longRungs_look` is it for ways of one link.) -/
theorem fanUnevenGates_look {u v u' v' : V} {A A' : List V} (h : BranchLink G B u v) (h2 : BranchLink G B u' v') (hA : LooksWay G B u u' A) (hA' : LooksWay G B v v' A') :
    ∃ S, ModesOnline S ∧ (∀ w, LooksWay G B u v (S w)) ∧ ∀ w, ∀ d, walkWeight w A ≤ d → walkWeight w A' ≤ d → walkWeight w (S w) ≤ min (w s(u, v)) (w s(u', v')) + 2 * d :=
  longRungs_look_ways h h2 hA hA'

/-- **Two links with a light way between them on both sides**: the ways cost at most `d`, whatever the true weights are. -/
def FanUnevenGatesSwap (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (θ : ℝ) (E F : Sym2 V) (d : ℝ) : Prop :=
  ∃ u v u' v' A A', E = s(u, v) ∧ F = s(u', v') ∧ BranchLink G B u v ∧ BranchLink G B u' v' ∧ LooksWay G B u u' A ∧ LooksWay G B v v' A' ∧ θ * walkWeight lo A ≤ d ∧ θ * walkWeight lo A' ≤ d

omit [DecidableEq V] in
/-- The order of the two links does not matter. -/
theorem FanUnevenGatesSwap.symm {E F : Sym2 V} {d : ℝ} (h : FanUnevenGatesSwap G B lo θ E F d) : FanUnevenGatesSwap G B lo θ F E d := by
  obtain ⟨u, v, u', v', A, A', h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨u', v', u, v, _, _, h2, h1, h4, h3, ladders_reverse h5, ladders_reverse h6, by rwa [looks_reverse], by rwa [looks_reverse]⟩

/-- **The plan for one step** over a link that has a partner, in either direction. -/
theorem FanUnevenGatesSwap.plan {E F : Sym2 V} {d : ℝ} (h : FanUnevenGatesSwap G B lo θ E F d) {p q : V} (hpq : s(p, q) = E) :
    ∃ S, ModesOnline S ∧ (∀ w, LooksWay G B p q (S w)) ∧ ∀ w, ChordsOk G B lo θ w → walkWeight w (S w) ≤ min (w E) (w F) + 2 * d := by
  obtain ⟨u, v, u', v', A, A', rfl, rfl, h3, h4, h5, h6, h7, h8⟩ := h
  have le : ∀ w, ChordsOk G B lo θ w → walkWeight w A ≤ d ∧ walkWeight w A' ≤ d := fun w hw =>
    ⟨(walkWeight_le_mul (fun a b h => (hw a b h).2) A h5.chain).trans h7, (walkWeight_le_mul (fun a b h => (hw a b h).2) A' h6.chain).trans h8⟩
  rcases Sym2.eq_iff.1 hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨S, s1, s2, s3⟩ := fanUnevenGates_look h3 h4 h5 h6
    exact ⟨S, s1, s2, fun w hw => s3 w d (le w hw).1 (le w hw).2⟩
  · obtain ⟨S, s1, s2, s3⟩ := fanUnevenGates_look (looks_symm h3) (looks_symm h4) h6 h5
    refine ⟨S, s1, s2, fun w hw => ?_⟩
    rw [Sym2.eq_swap (a := q), Sym2.eq_swap (a := u')]
    exact s3 w d (le w hw).2 (le w hw).1

end Swap

/-! ## The account of all links, for any family of pairs -/

section Ledger

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {g e : V} {P : List V}

/-- The sum over all links of a ladder, rungs first. -/
theorem fanUnevenGates_sum (F : Option Bool × ℕ → ℝ) : ∑ x ∈ oppositeLinks K, F x = ∑ i ∈ Finset.range (K + 1), F (none, i) + ∑ i ∈ Finset.range K, (F (some false, i) + F (some true, i)) := by
  have one : ∀ a : Bool, ∑ i ∈ Finset.range (K + 1), (if i < K then F (some a, i) else 0) = ∑ i ∈ Finset.range K, F (some a, i) := fun a => by
    rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl K), add_zero]
    exact Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.1 hi)
  rw [oppositeLinks, Finset.sum_filter, Finset.sum_product, Fintype.sum_option, Fintype.sum_bool, Finset.sum_add_distrib, ← one false, ← one true]
  simp [add_comm]

variable [DecidableEq V]

/-- The price of a walk through all nodes, as one sum over the links. -/
theorem fanUnevenGates_weight (H : RungsLadder G B K c) (w : Sym2 V → ℝ) (hP : ModesTour G B g e P) :
    walkWeight w P = ∑ x ∈ oppositeLinks K, (longRungsUse c P x : ℝ) * w (oppositeEdge c x) := by
  rw [fanUnevenGates_sum, longRungs_weight H w hP]; rfl

/-- **A fixed walk with a local plan for each link.** -/
theorem fanUnevenGates_replace (H : RungsLadder G B K c) {Ok : (Sym2 V → ℝ) → Prop} (q : (Sym2 V → ℝ) → Option Bool × ℕ → ℝ)
    (h : ∀ x ∈ oppositeLinks K, ∀ u v, BranchLink G B u v → s(u, v) = oppositeEdge c x → ∃ S, ModesOnline S ∧ (∀ w, LooksWay G B u v (S w)) ∧ ∀ w, Ok w → walkWeight w (S w) ≤ q w x)
    (hP : ModesTour G B g e P) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B g e (W w)) ∧ ∀ w, Ok w → walkWeight w (W w) ≤ ∑ x ∈ oppositeLinks K, (longRungsUse c P x : ℝ) * q w x := by
  choose p hp using fun w : Sym2 V → ℝ => longRungs_extend H (q w)
  have hloc : ∀ u v, BranchLink G B u v → ∃ T, ModesOnline T ∧ (∀ w, LooksWay G B u v (T w)) ∧ ∀ w, Ok w → walkWeight w (T w) ≤ p w s(u, v) := fun u v huv => by
    obtain ⟨x, hx, hor⟩ := opposite_edge_exists H huv
    have hE : s(u, v) = oppositeEdge c x := by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    obtain ⟨S, s1, s2, s3⟩ := h x hx u v huv hE
    exact ⟨S, s1, s2, fun w hw => by rw [hE, hp w x hx]; exact s3 w hw⟩
  have hP' := hP
  obtain ⟨hh, hl, hc, hm⟩ := hP
  cases P with
  | nil => simp at hh
  | cons x l =>
    obtain rfl : x = g := by simpa using hh
    obtain ⟨W, k1, k2, k3, k4⟩ := longRungs_swap hloc e l x ((hm x).1 (by simp)) hl hc
    refine ⟨W, k1, fun w => (k2 w).tour fun v hv => k3 w v ((hm v).2 hv), fun w hw => (k4 w hw).trans (le_of_eq ?_)⟩
    rw [fanUnevenGates_weight H (p w) hP']
    exact Finset.sum_congr rfl fun i hi => by rw [hp w i hi]

/-- The length of the ways of a pair, per unit of the pair: `(θ - 1) / (4 (θ + 2))`. -/
noncomputable def fanUnevenGatesUnit (θ : ℝ) : ℝ := (θ - 1) / (4 * (θ + 2))

/-- **The account.**  `Pr x y m` says that the links `x` and `y` are a pair of weight `m`; a link is in at most one pair, both links have a lower end of at least `m`, and the ways between them cost at most `m` times `fanUnevenGatesUnit θ`.  The robot follows a walk `P` of least lower weight; at
a link of `P` whose partner is not on `P` it looks at both and takes the cheaper.  Then every link has an account `X`, together at most the gain, such that: a link without a partner never loses, and gains `(θ - 1)` times its lower end if both walks use it; a pair loses at most `(θ - 1) m / 3`, and
gains `(θ - 1) m / 2` if each walk uses one of its links, and `(θ - 1) / 2` times the lower end of a link that both walks use. -/
theorem fanUnevenGates_ledger (H : RungsLadder G B K c) (hθ : 1 < θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (Pr : Option Bool × ℕ → Option Bool × ℕ → ℝ → Prop)
    (p1 : ∀ x y m, Pr x y m → x ∈ oppositeLinks K ∧ Pr y x m ∧ 0 ≤ m ∧ m ≤ lo (oppositeEdge c x) ∧ FanUnevenGatesSwap G B lo θ (oppositeEdge c x) (oppositeEdge c y) (fanUnevenGatesUnit θ * m))
    (p2 : ∀ x y m y' m', Pr x y m → Pr x y' m' → y = y' ∧ m = m') (hP : ModesTour G B g e P) (hmin : ∀ Q, ModesTour G B g e Q → walkWeight lo P ≤ walkWeight lo Q) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B g e (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z → ∃ X : Option Bool × ℕ → ℝ,
      walkWeight w (W w) + ∑ x ∈ oppositeLinks K, X x ≤ θ * walkWeight w Z ∧
      (∀ x ∈ oppositeLinks K, (∀ y m, ¬ Pr x y m) → 0 ≤ X x ∧ (longRungsUse c P x ≠ 0 → longRungsUse c Z x ≠ 0 → (θ - 1) * lo (oppositeEdge c x) ≤ X x)) ∧
      ∀ x y m, Pr x y m → -((θ - 1) / 3 * m) ≤ X x + X y ∧
        ((longRungsUse c P x ≠ 0 ∨ longRungsUse c P y ≠ 0) → (longRungsUse c Z x ≠ 0 ∨ longRungsUse c Z y ≠ 0) → (θ - 1) / 2 * m ≤ X x + X y) ∧
        (longRungsUse c P x ≠ 0 → longRungsUse c Z x ≠ 0 → (θ - 1) / 2 * lo (oppositeEdge c x) ≤ X x + X y) := by
  classical
  have hθ1 : 1 ≤ θ := hθ.le
  have hθ0 : 0 < θ := by linarith
  have link : ∀ x ∈ oppositeLinks K, BranchLink G B (c (oppositeTail x).1 (oppositeTail x).2) (c (oppositeHead x).1 (oppositeHead x).2) := fun x hx => by
    obtain ⟨x, j⟩ := x
    obtain ⟨h1, h2⟩ := opposite_links.1 hx
    rcases x with _ | a
    · exact H.rung false h1
    · exact H.side a (show j < K by simpa using h2)
  have pos : ∀ x ∈ oppositeLinks K, 0 < lo (oppositeEdge c x) := fun x hx => hlo _ _ (link x hx)
  have oklo : ChordsOk G B lo θ lo := fun a b h => ⟨le_rfl, le_mul_of_one_le_left (hlo a b h).le hθ1⟩
  -- the walk uses every link at most twice
  have twice : ∀ x ∈ oppositeLinks K, longRungsUse c P x ≤ 2 := fun x hx => by
    have one : ∀ p q, p ≠ q → looksDir p q P ≤ 1 := fun p q hpq => by
      by_contra hc
      obtain ⟨h1, l', h2, h3⟩ := looks_save hP hpq (by omega)
      linarith [hmin l' h2, h3 lo, hlo p q h1]
    have hne := (link x hx).1.ne
    have := one _ _ hne
    have := one _ _ hne.symm
    unfold longRungsUse oppositeEdge
    rw [looksDir_use hne]
    omega
  obtain ⟨y, m, hym⟩ : ∃ (y : Option Bool × ℕ → Option Bool × ℕ) (m : Option Bool × ℕ → ℝ), ∀ x, (∃ y m, Pr x y m) → Pr x (y x) (m x) :=
    ⟨fun x => if h : ∃ y m, Pr x y m then h.choose else x, fun x => if h : ∃ y m, Pr x y m then h.choose_spec.choose else 0, fun x h => by
      simp only [dite_eq_left h]; exact h.choose_spec.choose_spec⟩
  set D : Option Bool × ℕ → Prop := fun x => ∃ y m, Pr x y m with hD
  set d : Option Bool × ℕ → ℝ := fun x => fanUnevenGatesUnit θ * m x with hd
  set L : (Sym2 V → ℝ) → Option Bool × ℕ → ℝ := fun w x => w (oppositeEdge c x) with hL
  have hplan : ∀ S : Option Bool × ℕ → Prop, (∀ x, S x → D x) → ∀ x ∈ oppositeLinks K, ∀ u v, BranchLink G B u v → s(u, v) = oppositeEdge c x →
      ∃ T, ModesOnline T ∧ (∀ w, LooksWay G B u v (T w)) ∧ ∀ w, ChordsOk G B lo θ w → walkWeight w (T w) ≤ if S x then min (L w x) (L w (y x)) + 2 * d x else L w x := fun S hS x hx u v huv hE => by
    by_cases h : S x
    · obtain ⟨T, t1, t2, t3⟩ := (p1 _ _ _ (hym x (hS x h))).2.2.2.2.plan hE
      exact ⟨T, t1, t2, fun w hw => by rw [ite_eq_left h]; exact t3 w hw⟩
    · exact ⟨fun _ => [u, v], modes_online_const _, fun _ => rungs_pair huv, fun w _ => by rw [ite_eq_right h, rungs_pair_weight, hE]⟩
  obtain ⟨S, hS⟩ : ∃ S : Option Bool × ℕ → Prop, ∀ x, S x ↔ D x ∧ longRungsUse c P (y x) = 0 := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨S', hS'⟩ : ∃ S : Option Bool × ℕ → Prop, ∀ x, S x ↔ D x ∧ L lo (y x) + 2 * d x ≤ L lo x := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨W, w1, w2, w3⟩ := fanUnevenGates_replace H (fun w x => if S x then min (L w x) (L w (y x)) + 2 * d x else L w x) (hplan S fun x h => ((hS x).1 h).1) hP
  refine ⟨W, w1, w2, fun w hw Z hZ => ?_⟩
  obtain ⟨W', -, v2, v3⟩ := fanUnevenGates_replace H (fun w x => if S' x then min (L w x) (L w (y x)) + 2 * d x else L w x) (hplan S' fun x h => ((hS' x).1 h).1) hZ
  have hcmp := (hmin _ (v2 lo)).trans (v3 lo oklo)
  rw [fanUnevenGates_weight H lo hP] at hcmp
  have hon := w3 w hw
  rw [fanUnevenGates_weight H w hZ]
  set h : Option Bool × ℕ → ℝ := fun x => if S' x then min (L lo x) (L lo (y x)) + 2 * d x else L lo x with hh
  set q : Option Bool × ℕ → ℝ := fun x => if S x then min (L w x) (L w (y x)) + 2 * d x else L w x with hq
  have ok : ∀ x ∈ oppositeLinks K, L lo x ≤ L w x ∧ L w x ≤ θ * L lo x := fun x hx => hw _ _ (link x hx)
  have hh1 : ∀ x, h x ≤ L lo x := fun x => by
    simp only [hh]
    split_ifs with h
    · exact (add_le_add_left (min_le_right _ _) _).trans ((hS' x).1 h).2
    · exact le_rfl
  have hh2 : ∀ x, D x → h x ≤ L lo (y x) + 2 * d x := fun x hx => by
    simp only [hh]
    split_ifs with h
    · exact add_le_add_left (min_le_right _ _) _
    · exact (not_le.1 fun h' => h ((hS' x).2 ⟨hx, h'⟩)).le
  set X : Option Bool × ℕ → ℝ := fun x => θ * ((longRungsUse c Z x : ℝ) * (L w x - h x)) + (longRungsUse c P x : ℝ) * (θ * L lo x - q x) with hX
  have cast1 : ∀ {n : ℕ}, n ≠ 0 → (1 : ℝ) ≤ n := fun h => by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
  have plain : ∀ x ∈ oppositeLinks K, ¬ S x → 0 ≤ X x ∧ (longRungsUse c P x ≠ 0 → longRungsUse c Z x ≠ 0 → (θ - 1) * L lo x ≤ X x) := fun x hx hs => by
    have : q x = L w x := ite_eq_right hs
    simp only [hX, this]
    exact ⟨longRungs_term_nonneg hθ1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (hh1 x) (ok x hx).1 (ok x hx).2, fun h1 h2 => longRungs_term_shared hθ1 (cast1 h2) (cast1 h1) (hh1 x) (ok x hx).1 (ok x hx).2⟩
  have none : ∀ x ∈ oppositeLinks K, longRungsUse c P x = 0 → 0 ≤ X x := fun x hx h0 => by
    simp only [hX, h0, Nat.cast_zero, zero_mul, add_zero]
    exact mul_nonneg hθ0.le (mul_nonneg (Nat.cast_nonneg _) (by linarith [hh1 x, (ok x hx).1]))
  -- a pair with exactly one link on the walk of the robot
  have one : ∀ x z k, Pr x z k → longRungsUse c P x ≠ 0 → longRungsUse c P z = 0 → -((θ - 1) / 3 * k) ≤ X x + X z ∧
      ((longRungsUse c Z x ≠ 0 ∨ longRungsUse c Z z ≠ 0) → (θ - 1) / 2 * k ≤ X x + X z) ∧ (longRungsUse c Z x ≠ 0 → (θ - 1) / 2 * L lo x ≤ X x + X z) := fun x z k hp hx0 hz0 => by
    obtain ⟨a1, a2, a3, a4, -⟩ := p1 _ _ _ hp
    obtain ⟨b1, -, -, b4, -⟩ := p1 _ _ _ a2
    have Dx : D x := ⟨z, k, hp⟩
    have Dz : D z := ⟨x, k, a2⟩
    obtain ⟨e1, e2⟩ := p2 _ _ _ _ _ (hym x Dx) hp
    obtain ⟨e3, e4⟩ := p2 _ _ _ _ _ (hym z Dz) a2
    have hs : S x := (hS x).2 ⟨Dx, by rw [e1]; exact hz0⟩
    have qx : q x = min (L w x) (L w z) + 2 * d x := by simp only [hq, ite_eq_left hs, e1]
    have dx : d x = fanUnevenGatesUnit θ * k := by simp only [hd, e2]
    have dz : d z = d x := by simp only [hd, e2, e4]
    have d1 : d x * (4 * (θ + 2)) = (θ - 1) * k := by rw [dx, fanUnevenGatesUnit]; field_simp
    have d0 : 0 ≤ d x := by rw [dx, fanUnevenGatesUnit]; exact mul_nonneg (div_nonneg (by linarith) (by linarith)) a3
    have n2 : (longRungsUse c P x : ℝ) ≤ 2 := by exact_mod_cast twice x a1
    have n1 := cast1 hx0
    have hz : h z ≤ L lo x + 2 * d x := by have := hh2 z Dz; rwa [e3, dz] at this
    have ox := ok x a1
    have oz := ok z b1
    have form : X x + X z = θ * ((longRungsUse c Z x : ℝ) * (L w x - h x)) + (longRungsUse c P x : ℝ) * (θ * L lo x - (min (L w x) (L w z) + 2 * d x)) + θ * ((longRungsUse c Z z : ℝ) * (L w z - h z)) := by
      simp only [hX, hz0, qx, Nat.cast_zero, zero_mul, add_zero]
    have sh : longRungsUse c Z x ≠ 0 → (θ - 1) / 2 * L lo x ≤ X x + X z := fun h1 => by
      rw [form]
      exact longRungs_look_shared hθ1 (cast1 h1) (Nat.cast_nonneg _) n1 n2 (hh1 x) ox.1 ox.2 (hh1 z) oz.1 d0 d1 a4
    refine ⟨?_, fun h1 => ?_, sh⟩
    · rw [form]
      have t1 : 0 ≤ θ * ((longRungsUse c Z x : ℝ) * (L w x - h x)) := mul_nonneg hθ0.le (mul_nonneg (Nat.cast_nonneg _) (by linarith [hh1 x]))
      have t2 : 0 ≤ θ * ((longRungsUse c Z z : ℝ) * (L w z - h z)) := mul_nonneg hθ0.le (mul_nonneg (Nat.cast_nonneg _) (by linarith [hh1 z]))
      have t3 : 0 ≤ (longRungsUse c P x : ℝ) * (θ * L lo x - min (L w x) (L w z)) := mul_nonneg (Nat.cast_nonneg _) (by linarith [min_le_left (L w x) (L w z)])
      have t4 : (longRungsUse c P x : ℝ) * (2 * d x) ≤ 2 * (2 * d x) := mul_le_mul_of_nonneg_right n2 (by linarith)
      have t5 : 12 * d x ≤ (θ - 1) * k := by nlinarith
      linarith
    · by_cases h2 : longRungsUse c Z x = 0
      · rw [form]
        exact longRungs_look_other hθ1 (Nat.cast_nonneg _) (cast1 (h1.resolve_left (not_not.2 h2))) n1 n2 (hh1 x) ox.1 ox.2 (hh1 z) oz.1 hz d0 d1 b4
      · exact (mul_le_mul_of_nonneg_left a4 (by linarith)).trans (sh h2)
  refine ⟨X, ?_, fun x hx hn => plain x hx fun h => ((hS x).1 h).1.elim fun y ⟨m, h⟩ => hn y m h, fun x z k hp => ?_⟩
  · have hsum : ∑ x ∈ oppositeLinks K, X x = θ * ∑ x ∈ oppositeLinks K, (longRungsUse c Z x : ℝ) * w (oppositeEdge c x) - θ * ∑ x ∈ oppositeLinks K, (longRungsUse c Z x : ℝ) * h x +
        θ * ∑ x ∈ oppositeLinks K, (longRungsUse c P x : ℝ) * lo (oppositeEdge c x) - ∑ x ∈ oppositeLinks K, (longRungsUse c P x : ℝ) * q x := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hX, hL]
      ring
    have := mul_le_mul_of_nonneg_left hcmp hθ0.le
    rw [hsum]
    linarith
  · obtain ⟨a1, a2, a3, a4, -⟩ := p1 _ _ _ hp
    obtain ⟨b1, -, -, b4, -⟩ := p1 _ _ _ a2
    have k0 : 0 ≤ (θ - 1) * k := mul_nonneg (by linarith) a3
    by_cases hx0 : longRungsUse c P x = 0
    · by_cases hz0 : longRungsUse c P z = 0
      · have u1 := none x a1 hx0
        have u2 := none z b1 hz0
        exact ⟨by linarith, fun h => absurd h (by simp [hx0, hz0]), fun h => absurd hx0 h⟩
      · obtain ⟨u1, u2, -⟩ := one z x k a2 hz0 hx0
        rw [add_comm (X x)]
        exact ⟨u1, fun _ h => u2 h.symm, fun h => absurd hx0 h⟩
    · by_cases hz0 : longRungsUse c P z = 0
      · obtain ⟨u1, u2, u3⟩ := one x z k hp hx0 hz0
        exact ⟨u1, fun _ => u2, fun _ => u3⟩
      · obtain ⟨e1, e2⟩ := p2 _ _ _ _ _ (hym x ⟨z, k, hp⟩) hp
        obtain ⟨e3, e4⟩ := p2 _ _ _ _ _ (hym z ⟨x, k, a2⟩) a2
        obtain ⟨u1, u2⟩ := plain x a1 fun h => hz0 (by have := ((hS x).1 h).2; rwa [e1] at this)
        obtain ⟨u3, u4⟩ := plain z b1 fun h => hx0 (by have := ((hS z).1 h).2; rwa [e3] at this)
        have m1 := mul_le_mul_of_nonneg_left a4 (by linarith : 0 ≤ θ - 1)
        have m2 := mul_le_mul_of_nonneg_left b4 (by linarith : 0 ≤ θ - 1)
        refine ⟨by linarith, fun _ h => ?_, fun _ h => ?_⟩
        · rcases h with h | h
          · have := u2 hx0 h; simp only [hL] at this; linarith
          · have := u4 hz0 h; simp only [hL] at this; linarith
        · have := u2 hx0 h; simp only [hL] at this; linarith

end Ledger

/-! ## The pairs of a ladder with some much lighter gaps -/

section Pairs

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {Λ : ℕ → Prop} {f : ℕ → Bool} {σ : ℕ → ℝ}

/-- **The three other links of a gap `m`** whose side link on the side `f m` is light: its two rungs and the side link on the other side.  If the light link is contracted, they form a triangle. -/
def fanUnevenGatesTri (f : ℕ → Bool) (m : ℕ) : Fin 3 → Option Bool × ℕ := ![(none, m), (none, m + 1), (some (!f m), m)]

/-- **What is asked of the data.**  `Λ` holds gaps of which no two are next to each other.  `σ j` is at most the side links in gap `j` and in the gaps next to it, as far as they are not in `Λ`; and `σ` of a gap in `Λ` is at least that of the gaps next to it.  `f m` is the side of the shorter link. -/
structure FanUnevenGatesData (G : SimpleGraph V) (B : Finset V) (K : ℕ) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (θ : ℝ) (Λ : ℕ → Prop) (f : ℕ → Bool) (σ : ℕ → ℝ) : Prop where
  ladder : RungsLadder G B K c
  one : 5 / 3 ≤ θ
  two : θ ≤ 2
  pos : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)
  lt : ∀ m, Λ m → m < K
  apart : ∀ m, Λ m → ¬ Λ (m + 1)
  short : ∀ m, rungsSide c lo (f m) m ≤ rungsSide c lo (!f m) m
  nonneg : ∀ j < K, 0 ≤ σ j
  side : ∀ a j i, j < K → i < K → ¬ Λ i → i ≤ j + 1 → j ≤ i + 1 → σ j ≤ rungsSide c lo a i
  mono : ∀ j m, j < K → ¬ Λ j → Λ m → (j + 1 = m ∨ m + 1 = j) → σ j ≤ σ m

/-- The two nodes of column `j` have a light way between them on the left of gap `j`: the rung, or through the gap before it if that is in `Λ`. -/
def FanUnevenGatesLeft (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (θ : ℝ) (Λ : ℕ → Prop) (σ : ℕ → ℝ) (j : ℕ) : Prop :=
  θ * rungsRung c lo j ≤ fanUnevenGatesUnit θ * σ j ∨ ∃ m, m + 1 = j ∧ Λ m ∧ θ * (rungsBoth c lo m + rungsRung c lo m) ≤ fanUnevenGatesUnit θ * σ j

/-- The same for column `j + 1`, on the right of gap `j`. -/
def FanUnevenGatesRight (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (θ : ℝ) (Λ : ℕ → Prop) (σ : ℕ → ℝ) (j : ℕ) : Prop :=
  θ * rungsRung c lo (j + 1) ≤ fanUnevenGatesUnit θ * σ j ∨ Λ (j + 1) ∧ θ * (rungsBoth c lo (j + 1) + rungsRung c lo (j + 2)) ≤ fanUnevenGatesUnit θ * σ j

/-- The weight of the pair `p`, `q` in the triangle of the gap `m`. -/
noncomputable def fanUnevenGatesMin (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (f : ℕ → Bool) (σ : ℕ → ℝ) (m : ℕ) (p q : Fin 3) : ℝ :=
  min (min (lo (oppositeEdge c (fanUnevenGatesTri f m p))) (lo (oppositeEdge c (fanUnevenGatesTri f m q)))) (σ m / 16)

/-- **Two links of the triangle are a pair** if the third one and the light side link are light against them. -/
def FanUnevenGatesCond (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (θ : ℝ) (f : ℕ → Bool) (σ : ℕ → ℝ) (m : ℕ) (p q r : Fin 3) : Prop :=
  p ≠ q ∧ q ≠ r ∧ p ≠ r ∧ θ * (rungsSide c lo (f m) m + lo (oppositeEdge c (fanUnevenGatesTri f m r))) ≤ fanUnevenGatesUnit θ * fanUnevenGatesMin c lo f σ m p q

/-- **All pairs**: the two side links of a gap that is not in `Λ`, if there are light ways on its left and on its right; and the pairs in the triangles of the gaps in `Λ`. -/
def FanUnevenGatesPair (K : ℕ) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (θ : ℝ) (Λ : ℕ → Prop) (f : ℕ → Bool) (σ : ℕ → ℝ) (x y : Option Bool × ℕ) (μ : ℝ) : Prop :=
  (∃ a j, j < K ∧ ¬ Λ j ∧ FanUnevenGatesLeft c lo θ Λ σ j ∧ FanUnevenGatesRight c lo θ Λ σ j ∧ x = (some a, j) ∧ y = (some (!a), j) ∧ μ = σ j) ∨
    ∃ m p q r, Λ m ∧ FanUnevenGatesCond c lo θ f σ m p q r ∧ x = fanUnevenGatesTri f m p ∧ y = fanUnevenGatesTri f m q ∧ μ = fanUnevenGatesMin c lo f σ m p q

/-- Bounds for the length of the ways. -/
theorem fanUnevenGates_unit (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) : 1 / 22 ≤ fanUnevenGatesUnit θ ∧ fanUnevenGatesUnit θ ≤ 1 / 16 := by
  unfold fanUnevenGatesUnit
  constructor <;> rw [div_le_div_iff₀ (by linarith) (by linarith)] <;> linarith

/-- A rung, read from either side. -/
theorem fanUnevenGates_edge (c : Bool → ℕ → V) (b : Bool) (i : ℕ) : oppositeEdge c (none, i) = s(c b i, c (!b) i) := by
  cases b
  · rfl
  · exact Sym2.eq_swap

/-- The way between the two nodes of column `i` through the rung of column `k`. -/
theorem fanUnevenGates_detour (H : RungsLadder G B K c) {i k : ℕ} (hk : k ≤ K) (h : ∀ a, BranchLink G B (c a i) (c a k)) (a : Bool) :
    ∃ A, LooksWay G B (c a i) (c (!a) i) A ∧ ∀ w, walkWeight w A = w s(c a i, c a k) + rungsRung c w k + w s(c (!a) i, c (!a) k) := by
  obtain ⟨M, m1, m2, -⟩ := longRungs_glue (rungs_pair (h a)) (rungs_pair (H.rung a hk))
  obtain ⟨N, n1, n2, -⟩ := longRungs_glue m1 (rungs_pair (looks_symm (h (!a))))
  refine ⟨N, n1, fun w => ?_⟩
  rw [n2, m2, rungs_pair_weight, rungs_pair_weight, rungs_pair_weight, rungs_rung w a k, Sym2.eq_swap (a := c (!a) k)]

variable (D : FanUnevenGatesData G B K c lo θ Λ f σ)
include D

/-- All links have a positive lower end. -/
theorem fanUnevenGates_pos {x : Option Bool × ℕ} (hx : x ∈ oppositeLinks K) : 0 < lo (oppositeEdge c x) := by
  obtain ⟨x, j⟩ := x
  obtain ⟨h1, h2⟩ := opposite_links.1 hx
  rcases x with _ | a
  · exact D.pos _ _ (D.ladder.rung false h1)
  · exact D.pos _ _ (D.ladder.side a (show j < K by simpa using h2))

/-- The links of a triangle are links of the ladder. -/
theorem fanUnevenGates_tri_mem {m : ℕ} (hm : Λ m) (p : Fin 3) : fanUnevenGatesTri f m p ∈ oppositeLinks K := by
  have := D.lt m hm
  fin_cases p
  · exact opposite_links.2 ⟨this.le, Or.inl rfl⟩
  · exact opposite_links.2 ⟨this, Or.inl rfl⟩
  · exact opposite_links.2 ⟨this.le, Or.inr this⟩

/-- The light way on the left. -/
theorem fanUnevenGates_left {j : ℕ} (hj : j < K) (h : FanUnevenGatesLeft c lo θ Λ σ j) (a : Bool) : ∃ A, LooksWay G B (c a j) (c (!a) j) A ∧ θ * walkWeight lo A ≤ fanUnevenGatesUnit θ * σ j := by
  rcases h with h | ⟨m, rfl, -, h⟩
  · exact ⟨_, rungs_pair (D.ladder.rung a hj.le), by rwa [rungs_pair_weight, rungs_rung lo a j]⟩
  · obtain ⟨A, a1, a2⟩ := fanUnevenGates_detour D.ladder (i := m + 1) (k := m) (by omega) (fun b => looks_symm (D.ladder.side b (by omega))) a
    refine ⟨A, a1, le_trans (le_of_eq ?_) h⟩
    rw [a2, rungs_both lo a m, Sym2.eq_swap (a := c a (m + 1)), Sym2.eq_swap (a := c (!a) (m + 1))]
    unfold rungsSide
    ring

/-- The light way on the right. -/
theorem fanUnevenGates_right {j : ℕ} (hj : j < K) (h : FanUnevenGatesRight c lo θ Λ σ j) (a : Bool) : ∃ A, LooksWay G B (c a (j + 1)) (c (!a) (j + 1)) A ∧ θ * walkWeight lo A ≤ fanUnevenGatesUnit θ * σ j := by
  rcases h with h | ⟨hm, h⟩
  · exact ⟨_, rungs_pair (D.ladder.rung a hj), by rwa [rungs_pair_weight, rungs_rung lo a (j + 1)]⟩
  · have := D.lt _ hm
    obtain ⟨A, a1, a2⟩ := fanUnevenGates_detour D.ladder (i := j + 1) (k := j + 2) (by omega) (fun b => D.ladder.side b this) a
    refine ⟨A, a1, le_trans (le_of_eq ?_) h⟩
    rw [a2, rungs_both lo a (j + 1)]
    unfold rungsSide
    ring

/-- **Two links of a triangle can take each other's place** if the light side link and the third link together are light. -/
theorem fanUnevenGates_tri_swap {m : ℕ} (hm : Λ m) {p q r : Fin 3} (h1 : p ≠ q) (h2 : q ≠ r) (h3 : p ≠ r) {d : ℝ} (h : θ * (rungsSide c lo (f m) m + lo (oppositeEdge c (fanUnevenGatesTri f m r))) ≤ d) :
    FanUnevenGatesSwap G B lo θ (oppositeEdge c (fanUnevenGatesTri f m p)) (oppositeEdge c (fanUnevenGatesTri f m q)) d := by
  have H := D.ladder
  have hK := D.lt m hm
  have hθ : 0 < θ := by linarith [D.one]
  have e0 : 0 < rungsSide c lo (f m) m := D.pos _ _ (H.side _ hK)
  have t0 := fun p => fanUnevenGates_pos D (fanUnevenGates_tri_mem D hm p)
  have d0 : 0 ≤ d := le_trans (mul_nonneg hθ.le (add_pos e0 (t0 r)).le) h
  have s01 : r = 2 → FanUnevenGatesSwap G B lo θ (oppositeEdge c (fanUnevenGatesTri f m 0)) (oppositeEdge c (fanUnevenGatesTri f m 1)) d := fun hr => by
    subst hr
    refine ⟨c (f m) m, c (!f m) m, c (f m) (m + 1), c (!f m) (m + 1), _, _, fanUnevenGates_edge c _ _, fanUnevenGates_edge c _ _, H.rung _ hK.le, H.rung _ hK, rungs_pair (H.side _ hK), rungs_pair (H.side _ hK), ?_, ?_⟩ <;> rw [rungs_pair_weight]
    · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (t0 2).le) hθ.le).trans h
    · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left e0.le) hθ.le).trans h
  have s12 : r = 0 → FanUnevenGatesSwap G B lo θ (oppositeEdge c (fanUnevenGatesTri f m 1)) (oppositeEdge c (fanUnevenGatesTri f m 2)) d := fun hr => by
    subst hr
    obtain ⟨A, a1, a2, -⟩ := longRungs_glue (rungs_pair (looks_symm (H.side (f m) hK))) (rungs_pair (H.rung (f m) hK.le))
    refine ⟨c (f m) (m + 1), c (!f m) (m + 1), c (!f m) m, c (!f m) (m + 1), A, _, fanUnevenGates_edge c _ _, rfl, H.rung _ hK, H.side _ hK, a1, opposite_stay H (!f m) (m + 1) hK, ?_, by simpa [walkWeight] using d0⟩
    rw [a2, rungs_pair_weight, rungs_pair_weight, rungs_rung lo (f m) m, Sym2.eq_swap (a := c (f m) (m + 1))]
    exact h
  have s02 : r = 1 → FanUnevenGatesSwap G B lo θ (oppositeEdge c (fanUnevenGatesTri f m 0)) (oppositeEdge c (fanUnevenGatesTri f m 2)) d := fun hr => by
    subst hr
    obtain ⟨A, a1, a2, -⟩ := longRungs_glue (rungs_pair (H.side (f m) hK)) (rungs_pair (H.rung (f m) hK))
    refine ⟨c (f m) m, c (!f m) m, c (!f m) (m + 1), c (!f m) m, A, _, fanUnevenGates_edge c _ _, Sym2.eq_swap, H.rung _ hK.le, looks_symm (H.side _ hK), a1, opposite_stay H (!f m) m hK.le, ?_, by simpa [walkWeight] using d0⟩
    rw [a2, rungs_pair_weight, rungs_pair_weight, rungs_rung lo (f m) (m + 1)]
    exact h
  fin_cases p <;> fin_cases q <;> fin_cases r <;>
    first
    | exact absurd rfl h1
    | exact absurd rfl h2
    | exact absurd rfl h3
    | exact s01 rfl
    | exact s12 rfl
    | exact s02 rfl
    | exact (s01 rfl).symm
    | exact (s12 rfl).symm
    | exact (s02 rfl).symm

/-- Triangles have no common link. -/
theorem fanUnevenGates_tri_inj {m m' : ℕ} (hm : Λ m) (hm' : Λ m') {p p' : Fin 3} (h : fanUnevenGatesTri f m p = fanUnevenGatesTri f m' p') : m = m' ∧ p = p' := by
  have h1 := D.apart m hm
  have h2 := D.apart m' hm'
  fin_cases p <;> fin_cases p' <;> simp [fanUnevenGatesTri] at h ⊢
  · exact h
  · subst h; exact h2 hm
  · subst h; exact h1 hm'
  · exact h
  · exact h.2

/-- The third link is less than half of either link of a pair. -/
theorem fanUnevenGates_cond_lt {m : ℕ} (hm : Λ m) {p q r : Fin 3} (h : FanUnevenGatesCond c lo θ f σ m p q r) :
    lo (oppositeEdge c (fanUnevenGatesTri f m r)) < lo (oppositeEdge c (fanUnevenGatesTri f m p)) ∧ lo (oppositeEdge c (fanUnevenGatesTri f m r)) < lo (oppositeEdge c (fanUnevenGatesTri f m q)) := by
  obtain ⟨-, -, -, h⟩ := h
  obtain ⟨u1, u2⟩ := fanUnevenGates_unit D.one D.two
  have e0 : 0 < rungsSide c lo (f m) m := D.pos _ _ (D.ladder.side _ (D.lt m hm))
  have t0 := fun p => fanUnevenGates_pos D (fanUnevenGates_tri_mem D hm p)
  have a1 : fanUnevenGatesMin c lo f σ m p q ≤ lo (oppositeEdge c (fanUnevenGatesTri f m p)) := (min_le_left _ _).trans (min_le_left _ _)
  have a2 : fanUnevenGatesMin c lo f σ m p q ≤ lo (oppositeEdge c (fanUnevenGatesTri f m q)) := (min_le_left _ _).trans (min_le_right _ _)
  have b : rungsSide c lo (f m) m + lo (oppositeEdge c (fanUnevenGatesTri f m r)) ≤ θ * (rungsSide c lo (f m) m + lo (oppositeEdge c (fanUnevenGatesTri f m r))) := le_mul_of_one_le_left (add_pos e0 (t0 r)).le (by linarith [D.one])
  have key : ∀ x, 0 < x → fanUnevenGatesMin c lo f σ m p q ≤ x → lo (oppositeEdge c (fanUnevenGatesTri f m r)) < x := fun x hx h' => by
    have c1 := mul_le_mul_of_nonneg_left h' (by linarith : 0 ≤ fanUnevenGatesUnit θ)
    have c2 := mul_le_mul_of_nonneg_right u2 hx.le
    linarith
  exact ⟨key _ (t0 p) a1, key _ (t0 q) a2⟩

omit D in
/-- The order in a pair of a triangle does not matter. -/
theorem fanUnevenGates_cond_symm {m : ℕ} {p q r : Fin 3} (h : FanUnevenGatesCond c lo θ f σ m p q r) : FanUnevenGatesCond c lo θ f σ m q p r ∧ fanUnevenGatesMin c lo f σ m p q = fanUnevenGatesMin c lo f σ m q p := by
  have e : fanUnevenGatesMin c lo f σ m p q = fanUnevenGatesMin c lo f σ m q p := by unfold fanUnevenGatesMin; rw [min_comm (lo _) (lo _)]
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨⟨h1.symm, h3, h2, by rwa [← e]⟩, e⟩

/-- What the account asks of a pair. -/
theorem fanUnevenGates_pair_ok (x y : Option Bool × ℕ) (μ : ℝ) (h : FanUnevenGatesPair K c lo θ Λ f σ x y μ) : x ∈ oppositeLinks K ∧ FanUnevenGatesPair K c lo θ Λ f σ y x μ ∧ 0 ≤ μ ∧ μ ≤ lo (oppositeEdge c x) ∧
    FanUnevenGatesSwap G B lo θ (oppositeEdge c x) (oppositeEdge c y) (fanUnevenGatesUnit θ * μ) := by
  rcases h with ⟨a, j, hj, h1, h2, h3, rfl, rfl, rfl⟩ | ⟨m, p, q, r, hm, h, rfl, rfl, rfl⟩
  · obtain ⟨A, a1, a2⟩ := fanUnevenGates_left D hj h2 a
    obtain ⟨A', b1, b2⟩ := fanUnevenGates_right D hj h3 a
    exact ⟨opposite_links.2 ⟨hj.le, Or.inr hj⟩, Or.inl ⟨!a, j, hj, h1, h2, h3, rfl, by rw [Bool.not_not], rfl⟩, D.nonneg j hj, D.side a j j hj hj h1 (by omega) (by omega),
      _, _, _, _, A, A', rfl, rfl, D.ladder.side a hj, D.ladder.side (!a) hj, a1, b1, a2, b2⟩
  · obtain ⟨h5, h6⟩ := fanUnevenGates_cond_symm h
    exact ⟨fanUnevenGates_tri_mem D hm p, Or.inr ⟨m, q, p, r, hm, h5, rfl, rfl, h6⟩,
      le_min (le_min (fanUnevenGates_pos D (fanUnevenGates_tri_mem D hm p)).le (fanUnevenGates_pos D (fanUnevenGates_tri_mem D hm q)).le) (div_nonneg (D.nonneg m (D.lt m hm)) (by norm_num)),
      (min_le_left _ _).trans (min_le_left _ _), fanUnevenGates_tri_swap D hm h.1 h.2.1 h.2.2.1 h.2.2.2⟩

omit D in
/-- A side link of a gap that is not in `Λ` is in no triangle. -/
theorem fanUnevenGates_tri_side {m j : ℕ} {a : Bool} {p : Fin 3} (h : (some a, j) = fanUnevenGatesTri f m p) : j = m ∧ a = !f m := by
  fin_cases p <;> simp [fanUnevenGatesTri] at h
  exact ⟨h.2, h.1⟩

/-- **A link is in at most one pair.** -/
theorem fanUnevenGates_pair_unique (x y : Option Bool × ℕ) (μ : ℝ) (y' : Option Bool × ℕ) (μ' : ℝ) (h : FanUnevenGatesPair K c lo θ Λ f σ x y μ) (h' : FanUnevenGatesPair K c lo θ Λ f σ x y' μ') : y = y' ∧ μ = μ' := by
  rcases h with ⟨a, j, hj, h1, -, -, rfl, rfl, rfl⟩ | ⟨m, p, q, r, hm, h, rfl, rfl, rfl⟩
  · rcases h' with ⟨a', j', -, -, -, -, e, rfl, rfl⟩ | ⟨m, p, q, r, hm, -, e, -, -⟩
    · obtain ⟨e1, rfl⟩ := Prod.ext_iff.1 e
      obtain rfl : a = a' := by simpa using e1
      exact ⟨rfl, rfl⟩
    · exact absurd ((fanUnevenGates_tri_side e).1 ▸ hm) h1
  · rcases h' with ⟨a', j', -, h1, -, -, e, -, -⟩ | ⟨m', p', q', r', hm', h', e, rfl, rfl⟩
    · exact absurd ((fanUnevenGates_tri_side e.symm).1 ▸ hm) h1
    · obtain ⟨rfl, rfl⟩ := fanUnevenGates_tri_inj D hm hm' e
      obtain rfl : q = q' := by
        by_contra hq
        have l1 := (fanUnevenGates_cond_lt D hm h).2
        have l2 := (fanUnevenGates_cond_lt D hm h').2
        obtain ⟨a1, a2, a3, -⟩ := h
        obtain ⟨b1, b2, b3, -⟩ := h'
        obtain rfl : r = q' := by omega
        obtain rfl : r' = q := by omega
        exact lt_asymm l1 l2
      exact ⟨rfl, rfl⟩

end Pairs

/-! ## What walks through all nodes use in the two columns of a light gap -/

section Uses

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {g e : V} {P Z : List V}

/-- **One of the two rungs of a gap is used**, if the walk leaves out a side link in each gap next to it. -/
theorem fanUnevenGates_rungs (H : RungsLadder G B K c) (hP : ModesTour G B g e P) {m : ℕ} (hm : m < K) (hl : ∀ i, i + 1 = m → ∃ q, longRungsUse c P (some q, i) = 0)
    (hr : m + 1 < K → ∃ r, longRungsUse c P (some r, m + 1) = 0) : longRungsUse c P (none, m) ≠ 0 ∨ longRungsUse c P (none, m + 1) ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨h0, h1⟩ := h
  obtain ⟨q, hq⟩ : ∃ q, ∀ i, i + 1 = m → longRungsUse c P (some q, i) = 0 := by
    cases m with
    | zero => exact ⟨false, fun i hi => by omega⟩
    | succ j => obtain ⟨q, hq⟩ := hl j rfl; exact ⟨q, fun i hi => by rw [show i = j by omega]; exact hq⟩
  obtain ⟨r, hr⟩ : ∃ r, m + 1 < K → longRungsUse c P (some r, m + 1) = 0 := by
    by_cases h : m + 1 < K
    · obtain ⟨r, hr⟩ := hr h; exact ⟨r, fun _ => hr⟩
    · exact ⟨false, fun h' => absurd h' h⟩
  have := longRungs_cut H (fun a k => (k < m ∧ q = false) ∨ ((k = m ∨ k = m + 1) ∧ a = true) ∨ (m + 1 < k ∧ r = false)) hP (fun x hx => by
    obtain ⟨x, i⟩ := x
    obtain ⟨u1, u2⟩ := opposite_mem_cut.1 hx
    rw [opposite_links] at u1
    rcases x with _ | a
    · simp only [oppositeTail, oppositeHead] at u2
      by_cases i1 : i = m
      · rw [i1]; exact h0
      by_cases i2 : i = m + 1
      · rw [i2]; exact h1
      exact absurd (by simp [i1, i2]) u2
    · have hi : i < K := by simpa using u1.2
      simp only [oppositeTail, oppositeHead] at u2
      by_cases i1 : i + 1 = m
      · have : a = q := by
          by_contra hc
          refine u2 ?_
          have e1 : i < m := by omega
          have e2 : ¬ i = m ∧ ¬ i = m + 1 ∧ ¬ m + 1 < i ∧ ¬ m + 1 < i + 1 ∧ ¬ i + 1 < m := by omega
          revert hc
          cases a <;> cases q <;> simp [e1, e2, i1]
        rw [this]; exact hq i i1
      by_cases i2 : i = m + 1
      · subst i2
        have : a = r := by
          by_contra hc
          refine u2 ?_
          revert hc
          cases a <;> cases r <;> simp
          exact fun h => absurd h (by omega)
        rw [this]; exact hr hi
      refine absurd ?_ u2
      by_cases i3 : i = m
      · subst i3; simp
      · have e2 : (i + 1 < m ↔ i < m) ∧ (m + 1 < i + 1 ↔ m + 1 < i) ∧ ¬ i = m ∧ ¬ i = m + 1 ∧ ¬ i + 1 = m ∧ ¬ i + 1 = m + 1 := by omega
        simp only [e2.1, e2.2.1, e2.2.2.1, e2.2.2.2.1, e2.2.2.2.2.1, e2.2.2.2.2.2]) (a := true) (b := false) (i := m) (k := m) hm.le hm.le
  simp at this

/-- **At least two of the three links of a triangle are used**, if the walk leaves out a side link in each gap next to it. -/
theorem fanUnevenGates_two (H : RungsLadder G B K c) (hP : ModesTour G B g e P) (f : ℕ → Bool) {m : ℕ} (hm : m < K) (hl : ∀ i, i + 1 = m → ∃ q, longRungsUse c P (some q, i) = 0)
    (hr : m + 1 < K → ∃ r, longRungsUse c P (some r, m + 1) = 0) {p q : Fin 3} (hpq : p ≠ q) : longRungsUse c P (fanUnevenGatesTri f m p) ≠ 0 ∨ longRungsUse c P (fanUnevenGatesTri f m q) ≠ 0 := by
  have a01 : longRungsUse c P (fanUnevenGatesTri f m 0) ≠ 0 ∨ longRungsUse c P (fanUnevenGatesTri f m 1) ≠ 0 := fanUnevenGates_rungs H hP hm hl hr
  have a02 : longRungsUse c P (fanUnevenGatesTri f m 0) ≠ 0 ∨ longRungsUse c P (fanUnevenGatesTri f m 2) ≠ 0 := by
    by_contra h
    push Not at h
    exact longRungs_rung H hP hm.le hl (fun _ => ⟨_, h.2⟩) h.1
  have a12 : longRungsUse c P (fanUnevenGatesTri f m 1) ≠ 0 ∨ longRungsUse c P (fanUnevenGatesTri f m 2) ≠ 0 := by
    by_contra h
    push Not at h
    exact longRungs_rung H hP (j := m + 1) hm (fun i hi => by rw [show i = m by omega]; exact ⟨_, h.2⟩) hr h.1
  fin_cases p <;> fin_cases q <;> first | exact absurd rfl hpq | exact a01 | exact a02 | exact a12 | exact a01.symm | exact a02.symm | exact a12.symm

/-- **All three are used** if the walk also leaves out the fourth link of the gap. -/
theorem fanUnevenGates_three (H : RungsLadder G B K c) (hP : ModesTour G B g e P) (f : ℕ → Bool) {m : ℕ} (hm : m < K) (hl : ∀ i, i + 1 = m → ∃ q, longRungsUse c P (some q, i) = 0)
    (hr : m + 1 < K → ∃ r, longRungsUse c P (some r, m + 1) = 0) (h0 : longRungsUse c P (some (f m), m) = 0) (p : Fin 3) : longRungsUse c P (fanUnevenGatesTri f m p) ≠ 0 := by
  have a0 : longRungsUse c P (fanUnevenGatesTri f m 0) ≠ 0 := longRungs_rung H hP hm.le hl fun _ => ⟨_, h0⟩
  have a1 : longRungsUse c P (fanUnevenGatesTri f m 1) ≠ 0 := longRungs_rung H hP (j := m + 1) hm (fun i hi => by rw [show i = m by omega]; exact ⟨_, h0⟩) hr
  have a2 : longRungsUse c P (fanUnevenGatesTri f m 2) ≠ 0 := by
    obtain ⟨a, ha⟩ := longRungs_gap H hP hm
    have : a = !f m := by
      by_contra hc
      have : a = f m := by revert hc; cases a <;> cases f m <;> simp
      exact ha (this ▸ h0)
    rw [show fanUnevenGatesTri f m 2 = (some (!f m), m) from rfl, ← this]
    exact ha
  fin_cases p <;> assumption

/-- A gap without a common side link: each walk leaves out one of the two. -/
theorem fanUnevenGates_apart (H : RungsLadder G B K c) (hP : ModesTour G B g e P) (hZ : ModesTour G B g e Z) {j : ℕ} (hj : j < K) (h : ¬ ∃ a, longRungsUse c P (some a, j) ≠ 0 ∧ longRungsUse c Z (some a, j) ≠ 0) :
    (∃ q, longRungsUse c P (some q, j) = 0) ∧ ∃ q, longRungsUse c Z (some q, j) = 0 := by
  push Not at h
  obtain ⟨a, ha⟩ := longRungs_gap H hP hj
  obtain ⟨b, hb⟩ := longRungs_gap H hZ hj
  exact ⟨⟨b, by_contra fun h' => hb (h b h')⟩, a, h a ha⟩

end Uses

/-! ## The account of a light gap -/

section Block

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {Λ : ℕ → Prop} {f : ℕ → Bool} {σ : ℕ → ℝ} {P Z : List V} {X : Option Bool × ℕ → ℝ}

/-- **What the account says** (the conclusion of `fanUnevenGates_ledger`) for the walks `P` and `Z`. -/
structure FanUnevenGatesBook (K : ℕ) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (θ : ℝ) (Λ : ℕ → Prop) (f : ℕ → Bool) (σ : ℕ → ℝ) (P Z : List V) (X : Option Bool × ℕ → ℝ) : Prop where
  single : ∀ x ∈ oppositeLinks K, (∀ y m, ¬ FanUnevenGatesPair K c lo θ Λ f σ x y m) → 0 ≤ X x ∧ (longRungsUse c P x ≠ 0 → longRungsUse c Z x ≠ 0 → (θ - 1) * lo (oppositeEdge c x) ≤ X x)
  pair : ∀ x y m, FanUnevenGatesPair K c lo θ Λ f σ x y m → -((θ - 1) / 3 * m) ≤ X x + X y ∧
    ((longRungsUse c P x ≠ 0 ∨ longRungsUse c P y ≠ 0) → (longRungsUse c Z x ≠ 0 ∨ longRungsUse c Z y ≠ 0) → (θ - 1) / 2 * m ≤ X x + X y) ∧
    (longRungsUse c P x ≠ 0 → longRungsUse c Z x ≠ 0 → (θ - 1) / 2 * lo (oppositeEdge c x) ≤ X x + X y)

/-- The account of a gap: its side links, and its rungs if it is light. -/
def fanUnevenGatesBlock (f : ℕ → Bool) (X : Option Bool × ℕ → ℝ) (m : ℕ) : ℝ := X (some (f m), m) + (X (fanUnevenGatesTri f m 0) + X (fanUnevenGatesTri f m 1) + X (fanUnevenGatesTri f m 2))

variable (D : FanUnevenGatesData G B K c lo θ Λ f σ) (Q : FanUnevenGatesBook K c lo θ Λ f σ P Z X)
include D Q

/-- The light side link has no partner. -/
theorem fanUnevenGates_block_light {m : ℕ} (hm : Λ m) : 0 ≤ X (some (f m), m) ∧ (longRungsUse c P (some (f m), m) ≠ 0 → longRungsUse c Z (some (f m), m) ≠ 0 → (θ - 1) * rungsSide c lo (f m) m ≤ X (some (f m), m)) :=
  Q.single _ (opposite_links.2 ⟨(D.lt m hm).le, Or.inr (D.lt m hm)⟩) fun y μ h => by
    rcases h with ⟨a, j, -, h1, -, -, e, -, -⟩ | ⟨m', p, q, r, -, -, e, -, -⟩
    · exact h1 ((show m = j from (Prod.ext_iff.1 e).2) ▸ hm)
    · obtain ⟨rfl, e⟩ := fanUnevenGates_tri_side e
      revert e
      cases f m <;> simp

/-- **The account of a light gap.**  It loses at most `(θ - 1) σ / 48`.  If each walk leaves out a side link in each gap next to it, it does not lose; it gains `(θ - 1) / 2` times the lower end of every link of the triangle that both walks use, and `(θ - 1) / 2` times the weight of a pair. -/
theorem fanUnevenGates_block {m : ℕ} (hm : Λ m) : -((θ - 1) / 48 * σ m) ≤ fanUnevenGatesBlock f X m ∧
    ((∀ p q, p ≠ q → (longRungsUse c P (fanUnevenGatesTri f m p) ≠ 0 ∨ longRungsUse c P (fanUnevenGatesTri f m q) ≠ 0) ∧ (longRungsUse c Z (fanUnevenGatesTri f m p) ≠ 0 ∨ longRungsUse c Z (fanUnevenGatesTri f m q) ≠ 0)) →
      0 ≤ fanUnevenGatesBlock f X m ∧ (longRungsUse c P (some (f m), m) ≠ 0 → longRungsUse c Z (some (f m), m) ≠ 0 → (θ - 1) / 2 * rungsSide c lo (f m) m ≤ fanUnevenGatesBlock f X m) ∧
      (∀ p, longRungsUse c P (fanUnevenGatesTri f m p) ≠ 0 → longRungsUse c Z (fanUnevenGatesTri f m p) ≠ 0 → (θ - 1) / 2 * lo (oppositeEdge c (fanUnevenGatesTri f m p)) ≤ fanUnevenGatesBlock f X m) ∧
      ∀ p q r, FanUnevenGatesCond c lo θ f σ m p q r → (θ - 1) / 2 * fanUnevenGatesMin c lo f σ m p q ≤ fanUnevenGatesBlock f X m) := by
  obtain ⟨s0, s1⟩ := fanUnevenGates_block_light D Q hm
  have hθ := D.one
  have hK := D.lt m hm
  have hσ := D.nonneg m hK
  have e0 : 0 < rungsSide c lo (f m) m := D.pos _ _ (D.ladder.side _ hK)
  have t0 := fun p => fanUnevenGates_pos D (fanUnevenGates_tri_mem D hm p)
  have t1 : ∀ p, 0 ≤ (θ - 1) * lo (oppositeEdge c (fanUnevenGatesTri f m p)) := fun p => mul_nonneg (by linarith) (t0 p).le
  have t2 : 0 ≤ (θ - 1) * rungsSide c lo (f m) m := mul_nonneg (by linarith) e0.le
  have t3 : 0 ≤ (θ - 1) * σ m := mul_nonneg (by linarith) hσ
  -- a link of the triangle has only partners in the triangle
  have partner : ∀ p y μ, FanUnevenGatesPair K c lo θ Λ f σ (fanUnevenGatesTri f m p) y μ → ∃ q r, FanUnevenGatesCond c lo θ f σ m p q r := fun p y μ h => by
    rcases h with ⟨a, j, -, h1, -, -, e, -, -⟩ | ⟨m', p', q, r, hm', h, e, -, -⟩
    · exact absurd ((fanUnevenGates_tri_side e.symm).1 ▸ hm) h1
    · obtain ⟨rfl, rfl⟩ := fanUnevenGates_tri_inj D hm hm' e
      exact ⟨q, r, h⟩
  by_cases hp : ∃ p q r, FanUnevenGatesCond c lo θ f σ m p q r
  · obtain ⟨p, q, r, h⟩ := hp
    obtain ⟨a1, a2, a3⟩ := Q.pair _ _ _ (Or.inr ⟨m, p, q, r, hm, h, rfl, rfl, rfl⟩)
    obtain ⟨-, -, a4⟩ := Q.pair _ _ _ (Or.inr ⟨m, q, p, r, hm, (fanUnevenGates_cond_symm h).1, rfl, rfl, rfl⟩)
    have uniq : ∀ p' q' r', FanUnevenGatesCond c lo θ f σ m p' q' r' → r' = r := fun p' q' r' h' => by
      by_contra hc
      obtain ⟨l1, l2⟩ := fanUnevenGates_cond_lt D hm h
      obtain ⟨l3, l4⟩ := fanUnevenGates_cond_lt D hm h'
      obtain ⟨b1, b2, b3, -⟩ := h
      obtain ⟨c1, c2, c3, -⟩ := h'
      rcases (by omega : r = p' ∨ r = q') with rfl | rfl <;> rcases (by omega : r' = p ∨ r' = q) with rfl | rfl <;> linarith
    obtain ⟨b1, b2⟩ := Q.single _ (fanUnevenGates_tri_mem D hm r) fun y μ hy => by
      obtain ⟨q', r', h'⟩ := partner r y μ hy
      exact h'.2.2.1 (uniq _ _ _ h').symm
    have sum : X (fanUnevenGatesTri f m 0) + X (fanUnevenGatesTri f m 1) + X (fanUnevenGatesTri f m 2) = X (fanUnevenGatesTri f m p) + X (fanUnevenGatesTri f m q) + X (fanUnevenGatesTri f m r) := by
      obtain ⟨h1, h2, h3, -⟩ := h
      clear * - h1 h2 h3
      generalize fanUnevenGatesTri f m = T
      fin_cases p <;> fin_cases q <;> fin_cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring)
    have cap : fanUnevenGatesMin c lo f σ m p q ≤ σ m / 16 := min_le_right _ _
    have mn : 0 ≤ fanUnevenGatesMin c lo f σ m p q := le_min (le_min (t0 p).le (t0 q).le) (by linarith)
    have cap' := mul_le_mul_of_nonneg_left cap (by linarith : 0 ≤ θ - 1)
    have mn' := mul_nonneg (by linarith : 0 ≤ θ - 1) mn
    unfold fanUnevenGatesBlock
    rw [sum]
    refine ⟨by linarith, fun hu => ?_⟩
    have a2 := a2 (hu p q h.1).1 (hu p q h.1).2
    refine ⟨by linarith, fun h1 h2 => by linarith [s1 h1 h2], fun x h1 h2 => ?_, fun p' q' r' h' => ?_⟩
    · obtain ⟨d1, d2, d3, -⟩ := h
      rcases (by omega : x = p ∨ x = q ∨ x = r) with rfl | rfl | rfl
      · linarith [a3 h1 h2]
      · linarith [a4 h1 h2]
      · linarith [b2 h1 h2, t1 x]
    · obtain rfl := uniq _ _ _ h'
      have : fanUnevenGatesMin c lo f σ m p' q' = fanUnevenGatesMin c lo f σ m p q := by
        have e := (fanUnevenGates_cond_symm h).2
        obtain ⟨d1, d2, d3, -⟩ := h
        obtain ⟨d4, d5, d6, -⟩ := h'
        rcases (by omega : p' = p ∧ q' = q ∨ p' = q ∧ q' = p) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [rfl, e.symm]
      rw [this]
      linarith
  · have no : ∀ p, 0 ≤ X (fanUnevenGatesTri f m p) ∧ (longRungsUse c P (fanUnevenGatesTri f m p) ≠ 0 → longRungsUse c Z (fanUnevenGatesTri f m p) ≠ 0 → (θ - 1) * lo (oppositeEdge c (fanUnevenGatesTri f m p)) ≤ X (fanUnevenGatesTri f m p)) := fun p =>
      Q.single _ (fanUnevenGates_tri_mem D hm p) fun y μ hy => by
        obtain ⟨q, r, h⟩ := partner p y μ hy
        exact hp ⟨p, q, r, h⟩
    have n0 := (no 0).1
    have n1 := (no 1).1
    have n2 := (no 2).1
    unfold fanUnevenGatesBlock
    refine ⟨by linarith, fun _ => ⟨by linarith, fun h1 h2 => by linarith [s1 h1 h2], fun p h1 h2 => ?_, fun p q r h => absurd ⟨p, q, r, h⟩ hp⟩⟩
    have a := (no p).2 h1 h2
    have b := t1 p
    fin_cases p <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at a b ⊢ <;> linarith


end Block

/-! ## Every gap that is not light is paid -/

section Local

/-- Two sets that both hold at least two of three things have one in common. -/
theorem fanUnevenGates_common {a b : Fin 3 → Prop} (h : ∀ p q, p ≠ q → a p ∨ a q) (h' : ∀ p q, p ≠ q → b p ∨ b q) : ∃ s, a s ∧ b s := by
  have key : ∀ a b c a' b' c' : Prop, (a ∨ b) → (a ∨ c) → (b ∨ c) → (a' ∨ b') → (a' ∨ c') → (b' ∨ c') → (a ∧ a') ∨ (b ∧ b') ∨ (c ∧ c') := by tauto
  rcases key _ _ _ _ _ _ (h 0 1 (by decide)) (h 0 2 (by decide)) (h 1 2 (by decide)) (h' 0 1 (by decide)) (h' 0 2 (by decide)) (h' 1 2 (by decide)) with h | h | h
  exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {Λ : ℕ → Prop} {f : ℕ → Bool} {σ : ℕ → ℝ} {g e : V} {P Z : List V} {X : Option Bool × ℕ → ℝ}

variable (D : FanUnevenGatesData G B K c lo θ Λ f σ) (Q : FanUnevenGatesBook K c lo θ Λ f σ P Z X) (hP : ModesTour G B g e P) (hZ : ModesTour G B g e Z)
include D Q hP hZ

/-- **A light gap pays for the gap next to it** if the way between the two nodes of the column between them is long: the rung there and the way through the light gap.  `p` is the number of this rung, `p'` that of the other rung. -/
theorem fanUnevenGates_pays {m : ℕ} (hm : Λ m) {τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ σ m) {p p' : Fin 3} (h1 : p ≠ p') (h2 : p ≠ 2) (h3 : p' ≠ 2)
    (hl : ∀ i, i + 1 = m → (∃ q, longRungsUse c P (some q, i) = 0) ∧ ∃ q, longRungsUse c Z (some q, i) = 0)
    (hr : m + 1 < K → (∃ q, longRungsUse c P (some q, m + 1) = 0) ∧ ∃ q, longRungsUse c Z (some q, m + 1) = 0)
    (r1 : fanUnevenGatesUnit θ * τ < θ * lo (oppositeEdge c (fanUnevenGatesTri f m p))) (r2 : fanUnevenGatesUnit θ * τ < θ * (rungsBoth c lo m + lo (oppositeEdge c (fanUnevenGatesTri f m p')))) :
    (θ - 1) / 20000 * τ ≤ fanUnevenGatesBlock f X m := by
  have hK := D.lt m hm
  have hθ := D.one
  have hθ2 := D.two
  obtain ⟨u1, -⟩ := fanUnevenGates_unit hθ hθ2
  have uP := fun p q (hpq : p ≠ q) => fanUnevenGates_two D.ladder hP f hK (fun i hi => (hl i hi).1) (fun h => (hr h).1) hpq
  have uZ := fun p q (hpq : p ≠ q) => fanUnevenGates_two D.ladder hZ f hK (fun i hi => (hl i hi).2) (fun h => (hr h).2) hpq
  have vP := fanUnevenGates_three D.ladder hP f hK (fun i hi => (hl i hi).1) fun h => (hr h).1
  have vZ := fanUnevenGates_three D.ladder hZ f hK (fun i hi => (hl i hi).2) fun h => (hr h).2
  obtain ⟨-, b1, b2, b3⟩ := (fanUnevenGates_block D Q hm).2 fun p q hpq => ⟨uP p q hpq, uZ p q hpq⟩
  have t0 := fun p => fanUnevenGates_pos D (fanUnevenGates_tri_mem D hm p)
  have e0 : 0 < rungsSide c lo (f m) m := D.pos _ _ (D.ladder.side _ hK)
  have short := D.short m
  rw [rungs_both lo (f m) m] at r2
  have ut := mul_le_mul_of_nonneg_right u1 h0
  set L : Fin 3 → ℝ := fun p => lo (oppositeEdge c (fanUnevenGatesTri f m p)) with hL
  have L2 : rungsSide c lo (!f m) m = L 2 := rfl
  rw [L2] at r2 short
  set ε := rungsSide c lo (f m) m
  have x1 : τ / 44 < L p := by
    have : θ * L p ≤ 2 * L p := mul_le_mul_of_nonneg_right hθ2 (t0 p).le
    simp only [hL] at this ⊢
    linarith
  have x2 : τ / 44 < ε + L 2 + L p' := by
    have : θ * (ε + L 2 + L p') ≤ 2 * (ε + L 2 + L p') := mul_le_mul_of_nonneg_right hθ2 (by linarith [t0 2, t0 p'])
    simp only [hL] at this r2 ⊢
    linarith
  have gain : ∀ x, τ / 10000 ≤ x → (θ - 1) / 2 * x ≤ fanUnevenGatesBlock f X m → (θ - 1) / 20000 * τ ≤ fanUnevenGatesBlock f X m := fun x h h' => by
    have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ (θ - 1) / 2)
    linarith
  by_cases he : τ / 10000 < ε
  · -- the shorter side link is not light
    by_cases p0 : longRungsUse c P (some (f m), m) = 0
    · rcases uZ p 2 h2 with h | h
      · exact gain _ (by linarith) (b2 p (vP p0 p) h)
      · exact gain (L 2) (by linarith) (b2 2 (vP p0 2) h)
    by_cases z0 : longRungsUse c Z (some (f m), m) = 0
    · rcases uP p 2 h2 with h | h
      · exact gain _ (by linarith) (b2 p h (vZ z0 p))
      · exact gain (L 2) (by linarith) (b2 2 h (vZ z0 2))
    exact gain _ he.le (b1 p0 z0)
  rw [not_lt] at he
  have three : ∀ s, s = p ∨ s = p' ∨ s = 2 := fun s => (by decide : ∀ p p' s : Fin 3, p ≠ p' → p ≠ 2 → p' ≠ 2 → s = p ∨ s = p' ∨ s = 2) p p' s h1 h2 h3
  by_cases hc : ∃ a b r, FanUnevenGatesCond c lo θ f σ m a b r
  · -- a pair: the third link is the lightest
    obtain ⟨a, b, r, h⟩ := hc
    obtain ⟨l1, l2⟩ := fanUnevenGates_cond_lt D hm h
    have k := b3 a b r h
    obtain ⟨c1, c2, c3, -⟩ := h
    have big : ∀ s, s ≠ r → L r < L s → τ / 100 ≤ L s := fun s hs hlt => by
      rcases three r with rfl | rfl | rfl
      · linarith
      · rcases three s with rfl | rfl | rfl
        · linarith
        · exact absurd rfl hs
        · linarith
      · rcases three s with rfl | rfl | rfl
        · linarith
        · linarith
        · exact absurd rfl hs
    exact gain _ (le_min (le_min (by linarith [big a c3 l1]) (by linarith [big b c2 l2])) (by linarith)) k
  · -- no pair: all three links are heavy, and both walks use one of them
    have all : ∀ r, τ / 10000 ≤ L r := fun r => by
      by_contra hlt
      rw [not_le] at hlt
      have hrp : r ≠ p := fun h => by subst h; linarith
      obtain ⟨s, s1, s2, s3⟩ : ∃ s, s ≠ p ∧ s ≠ r ∧ τ / 100 ≤ L s := by
        rcases three r with rfl | rfl | rfl
        · exact absurd rfl hrp
        · exact ⟨2, h2.symm, h3.symm, by linarith⟩
        · exact ⟨p', h1.symm, h3, by linarith⟩
      refine hc ⟨p, s, r, s1.symm, s2, hrp.symm, ?_⟩
      have c1 : τ / 100 ≤ fanUnevenGatesMin c lo f σ m p s := le_min (le_min (by simp only [hL] at x1; linarith) s3) (by linarith)
      have c2 : 1 / 22 * (τ / 100) ≤ fanUnevenGatesUnit θ * fanUnevenGatesMin c lo f σ m p s := mul_le_mul u1 c1 (by linarith) (by linarith)
      have c3 : θ * (ε + L r) ≤ 2 * (ε + L r) := mul_le_mul_of_nonneg_right hθ2 (by linarith [t0 r])
      simp only [hL] at c3 hlt ⊢
      linarith
    obtain ⟨s, s1, s2⟩ := fanUnevenGates_common uP uZ
    exact gain _ (all s) (b2 s s1 s2)

/-- **The account of a gap that is not light**: it never loses; it gains `(θ - 1) / 2` times a side link that both walks use, and `(θ - 1) / 2` times `σ` if there are light ways on both sides. -/
theorem fanUnevenGates_heavy {j : ℕ} (hj : j < K) (hn : ¬ Λ j) : 0 ≤ X (some false, j) + X (some true, j) ∧
    (∀ a, longRungsUse c P (some a, j) ≠ 0 → longRungsUse c Z (some a, j) ≠ 0 → (θ - 1) / 2 * rungsSide c lo a j ≤ X (some false, j) + X (some true, j)) ∧
    (FanUnevenGatesLeft c lo θ Λ σ j → FanUnevenGatesRight c lo θ Λ σ j → (θ - 1) / 2 * σ j ≤ X (some false, j) + X (some true, j)) := by
  have hθ := D.one
  have hσ := mul_nonneg (by linarith : 0 ≤ (θ - 1) / 2) (D.nonneg j hj)
  by_cases h : FanUnevenGatesLeft c lo θ Λ σ j ∧ FanUnevenGatesRight c lo θ Λ σ j
  · have pr := fun a => Q.pair _ _ _ (Or.inl ⟨a, j, hj, hn, h.1, h.2, rfl, rfl, rfl⟩)
    have use : ∀ {T : List V}, ModesTour G B g e T → longRungsUse c T (some false, j) ≠ 0 ∨ longRungsUse c T (some true, j) ≠ 0 := fun hT => by
      obtain ⟨a, ha⟩ := longRungs_gap D.ladder hT hj
      cases a
      exacts [Or.inl ha, Or.inr ha]
    have k := (pr false).2.1 (use hP) (use hZ)
    refine ⟨hσ.trans k, fun a => ?_, fun _ _ => k⟩
    cases a
    · exact (pr false).2.2
    · have := (pr true).2.2
      rwa [add_comm] at this
  · have no : ∀ a, 0 ≤ X (some a, j) ∧ (longRungsUse c P (some a, j) ≠ 0 → longRungsUse c Z (some a, j) ≠ 0 → (θ - 1) * rungsSide c lo a j ≤ X (some a, j)) := fun a =>
      Q.single _ (opposite_links.2 ⟨hj.le, Or.inr hj⟩) fun y μ hy => by
        rcases hy with ⟨a', j', -, -, h1, h2, e, -, -⟩ | ⟨m, p, q, r, hm, -, e, -, -⟩
        · obtain rfl : j = j' := (Prod.ext_iff.1 e).2
          exact h ⟨h1, h2⟩
        · exact hn ((fanUnevenGates_tri_side e).1 ▸ hm)
    refine ⟨add_nonneg (no false).1 (no true).1, fun a h1 h2 => ?_, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    have n1 := (no a).2 h1 h2
    have n2 := (no (!a)).1
    have n3 : 0 ≤ (θ - 1) * rungsSide c lo a j := mul_nonneg (by linarith) (D.pos _ _ (D.ladder.side a hj)).le
    cases a <;> simp only [Bool.not_false, Bool.not_true] at n2 <;> linarith

omit D hP hZ in
/-- **A rung that is in no triangle** has no partner. -/
theorem fanUnevenGates_rung {i : ℕ} (hi : i ≤ K) (h1 : ¬ Λ i) (h2 : ¬ ∃ m, m + 1 = i ∧ Λ m) : 0 ≤ X (none, i) ∧ (longRungsUse c P (none, i) ≠ 0 → longRungsUse c Z (none, i) ≠ 0 → (θ - 1) * rungsRung c lo i ≤ X (none, i)) :=
  Q.single _ (opposite_links.2 ⟨hi, Or.inl rfl⟩) fun y μ hy => by
    rcases hy with ⟨a, j, -, -, -, -, e, -, -⟩ | ⟨m, p, q, r, hm, -, e, -, -⟩
    · simp at e
    · fin_cases p <;> simp [fanUnevenGatesTri] at e
      · exact h1 (e ▸ hm)
      · exact h2 ⟨m, e.symm, hm⟩

end Local

/-! ## The gain -/

section Gain

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {Λ : ℕ → Prop} {f : ℕ → Bool} {σ : ℕ → ℝ} {g e : V}

open Classical in
/-- **All links, sorted by gaps**: each light gap takes its two rungs. -/
theorem fanUnevenGates_total (D : FanUnevenGatesData G B K c lo θ Λ f σ) (X : Option Bool × ℕ → ℝ) :
    ∑ j ∈ Finset.range K, (if Λ j then fanUnevenGatesBlock f X j else X (some false, j) + X (some true, j)) + ∑ i ∈ Finset.range (K + 1), (if Λ i ∨ ∃ m, m + 1 = i ∧ Λ m then 0 else X (none, i)) = ∑ x ∈ oppositeLinks K, X x := by
  have h1 : ∑ j ∈ Finset.range K, (if Λ j then X (none, j) else 0) = ∑ j ∈ Finset.range (K + 1), if Λ j then X (none, j) else 0 := by
    rw [Finset.sum_range_succ, ite_eq_right fun h => lt_irrefl K (D.lt K h), add_zero]
  have h2 : ∑ j ∈ Finset.range K, (if Λ j then X (none, j + 1) else 0) = ∑ i ∈ Finset.range (K + 1), if ∃ m, m + 1 = i ∧ Λ m then X (none, i) else 0 := by
    rw [Finset.sum_range_succ', ite_eq_right (by simp), add_zero]
    exact Finset.sum_congr rfl fun j _ => by simp
  have h3 : ∑ j ∈ Finset.range K, (if Λ j then fanUnevenGatesBlock f X j else X (some false, j) + X (some true, j)) =
      ∑ j ∈ Finset.range K, (X (some false, j) + X (some true, j)) + ∑ j ∈ Finset.range K, (if Λ j then X (none, j) else 0) + ∑ j ∈ Finset.range K, if Λ j then X (none, j + 1) else 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : Λ j
    · simp only [ite_eq_left h, fanUnevenGatesBlock]
      show X (some (f j), j) + (X (none, j) + X (none, j + 1) + X (some (!f j), j)) = _
      cases f j <;> simp only [Bool.not_false, Bool.not_true] <;> ring
    · simp only [ite_eq_right h, add_zero]
  have h4 : ∑ j ∈ Finset.range (K + 1), (if Λ j then X (none, j) else 0) + ∑ i ∈ Finset.range (K + 1), (if ∃ m, m + 1 = i ∧ Λ m then X (none, i) else 0) +
      ∑ i ∈ Finset.range (K + 1), (if Λ i ∨ ∃ m, m + 1 = i ∧ Λ m then 0 else X (none, i)) = ∑ i ∈ Finset.range (K + 1), X (none, i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases a : Λ i
    · have b : ¬ ∃ m, m + 1 = i ∧ Λ m := fun ⟨m, hm, h⟩ => D.apart m h (hm ▸ a)
      rw [ite_eq_left a, ite_eq_right b, ite_eq_left (Or.inl a), add_zero, add_zero]
    · by_cases b : ∃ m, m + 1 = i ∧ Λ m
      · rw [ite_eq_right a, ite_eq_left b, ite_eq_left (Or.inr b), zero_add, add_zero]
      · rw [ite_eq_right a, ite_eq_right b, ite_eq_right (not_or.2 ⟨a, b⟩), zero_add, zero_add]
  rw [h3, h1, h2, fanUnevenGates_sum]
  linarith

variable [DecidableEq V]

open Classical in
/-- **The gain, from the data.**  One online plan gains `1/120000` of the sum of `σ` over the gaps that are not in `Λ`, against every offline walk; `g` and `e` are any two nodes. -/
theorem fanUnevenGates_core [Fintype V] (D : FanUnevenGatesData G B K c lo θ Λ f σ) (hg : g ∈ B) (he : e ∈ B) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B g e (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z →
      walkWeight w (W w) + (∑ j ∈ Finset.range K, if Λ j then 0 else σ j) / 120000 ≤ θ * walkWeight w Z := by
  have H := D.ladder
  have hθ := D.one
  have hθ2 := D.two
  obtain ⟨u1, u2⟩ := fanUnevenGates_unit hθ hθ2
  obtain ⟨a, i, hi, rfl⟩ := (H.mem g).1 hg
  obtain ⟨b, k, hk, rfl⟩ := (H.mem e).1 he
  obtain ⟨P, hP, hmin⟩ := chords_shortest (fanGate_tour H a b hi hk) D.pos
  obtain ⟨W, w1, w2, w3⟩ := fanUnevenGates_ledger H (by linarith) D.pos (FanUnevenGatesPair K c lo θ Λ f σ) (fanUnevenGates_pair_ok D) (fanUnevenGates_pair_unique D) hP hmin
  refine ⟨W, w1, w2, fun w hw Z hZ => ?_⟩
  obtain ⟨X, x1, x2, x3⟩ := w3 w hw Z hZ
  have Q : FanUnevenGatesBook K c lo θ Λ f σ P Z X := ⟨x2, x3⟩
  -- the gaps with a common side link pay for the light gaps next to them
  obtain ⟨sh, hsh⟩ : ∃ sh : ℕ → Prop, ∀ j, sh j ↔ j < K ∧ ∃ a, longRungsUse c P (some a, j) ≠ 0 ∧ longRungsUse c Z (some a, j) ≠ 0 := ⟨_, fun _ => Iff.rfl⟩
  have nsh : ∀ j < K, ¬ sh j → (∃ q, longRungsUse c P (some q, j) = 0) ∧ ∃ q, longRungsUse c Z (some q, j) = 0 := fun j hj h =>
    fanUnevenGates_apart H hP hZ hj fun h' => h ((hsh j).2 ⟨hj, h'⟩)
  set F : ℕ → ℝ := fun j => if Λ j then fanUnevenGatesBlock f X j else X (some false, j) + X (some true, j) with hF
  set C : ℕ → ℝ := fun i => if Λ i ∨ ∃ m, m + 1 = i ∧ Λ m then 0 else X (none, i) with hC
  set π : ℕ → ℝ := fun m => (θ - 1) / 16 * σ m with hπ
  obtain ⟨Y, y0, y1⟩ : ∃ Y : ℕ → ℝ, Y 0 = 0 ∧ ∀ i, Y (i + 1) = (if Λ i ∧ sh (i + 1) then π i else 0) - (if Λ (i + 1) ∧ sh i then π (i + 1) else 0) :=
    ⟨fun n => Nat.casesOn n 0 fun i => (if Λ i ∧ sh (i + 1) then π i else 0) - (if Λ (i + 1) ∧ sh i then π (i + 1) else 0), rfl, fun _ => rfl⟩
  have yK : Y K = 0 := by
    cases K with
    | zero => exact y0
    | succ i =>
      rw [y1, ite_eq_right fun h => lt_irrefl _ ((hsh _).1 h.2).1, ite_eq_right fun h => lt_irrefl _ (D.lt _ h.1), sub_zero]
  set A : ℕ → ℝ := fun j => if j < K then F j + (Y (j + 1) - Y j) else 0 with hA
  have hAj : ∀ j < K, A j = F j + (Y (j + 1) - Y j) := fun j hj => ite_eq_left hj
  have sumA : ∑ j ∈ Finset.range K, A j = ∑ j ∈ Finset.range K, F j := by
    rw [Finset.sum_congr rfl fun j hj => hAj j (Finset.mem_range.1 hj), Finset.sum_add_distrib, Finset.sum_range_sub, yK, y0, sub_zero, add_zero]
  have π0 : ∀ j < K, 0 ≤ π j := fun j hj => mul_nonneg (by linarith) (D.nonneg j hj)
  have lt1 : ∀ j, sh j → j < K := fun j h => ((hsh j).1 h).1
  -- gaps that are not light
  have a1 : ∀ j < K, ¬ Λ j → ¬ sh j → A j = X (some false, j) + X (some true, j) := fun j hj hn hs => by
    have e1 : Y (j + 1) = 0 := by rw [y1, ite_eq_right fun h => hn h.1, ite_eq_right fun h => hs h.2, sub_zero]
    have e2 : Y j = 0 := by
      cases j with
      | zero => exact y0
      | succ i => rw [y1, ite_eq_right fun h => hs h.2, ite_eq_right fun h => hn h.1, sub_zero]
    rw [hAj j hj, e1, e2]
    simp only [hF, ite_eq_right hn, sub_zero, add_zero]
  have a2 : ∀ j < K, ¬ Λ j → sh j → ∃ a, (θ - 1) * (3 / 8) * rungsSide c lo a j ≤ A j := fun j hj hn hs => by
    obtain ⟨-, a, s1, s2⟩ := (hsh j).1 hs
    refine ⟨a, ?_⟩
    have h := (fanUnevenGates_heavy D Q hP hZ hj hn).2.1 a s1 s2
    have le : ∀ i, i < K → i ≤ j + 1 → j ≤ i + 1 → π i ≤ (θ - 1) / 16 * rungsSide c lo a j := fun i hi h1 h2 => mul_le_mul_of_nonneg_left (D.side a i j hi hj hn h2 h1) (by linarith)
    have r0 : 0 ≤ (θ - 1) / 16 * rungsSide c lo a j := mul_nonneg (by linarith) (D.pos _ _ (H.side a hj)).le
    have e1 : -((θ - 1) / 16 * rungsSide c lo a j) ≤ Y (j + 1) := by
      rw [y1, ite_eq_right fun h => hn h.1, zero_sub, neg_le_neg_iff]
      split_ifs with h'
      exacts [le _ (D.lt _ h'.1) (by omega) (by omega), r0]
    have e2 : Y j ≤ (θ - 1) / 16 * rungsSide c lo a j := by
      cases j with
      | zero => rw [y0]; exact r0
      | succ i =>
        rw [y1, ite_eq_right (c := Λ (i + 1) ∧ sh i) fun h => hn h.1, sub_zero]
        split_ifs with h'
        exacts [le _ (D.lt _ h'.1) (by omega) (by omega), r0]
    rw [hAj j hj]
    simp only [hF, ite_eq_right hn]
    linarith
  -- light gaps
  have b0 : ∀ m, Λ m → fanUnevenGatesBlock f X m ≤ A m ∧ ((sh (m + 1) ∨ ∃ i, i + 1 = m ∧ sh i) → (θ - 1) / 24 * σ m ≤ A m) := fun m hm => by
    have hK := D.lt m hm
    have p0 := π0 m hK
    have bl := (fanUnevenGates_block D Q hm).1
    have e1 : 0 ≤ Y (m + 1) ∧ (sh (m + 1) → π m ≤ Y (m + 1)) := by
      rw [y1, ite_eq_right (c := Λ (m + 1) ∧ sh m) fun h => D.apart m hm h.1, sub_zero]
      split_ifs with h'
      · exact ⟨p0, fun _ => le_rfl⟩
      · exact ⟨le_rfl, fun h => absurd ⟨hm, h⟩ h'⟩
    have e2 : Y m ≤ 0 ∧ ((∃ i, i + 1 = m ∧ sh i) → Y m ≤ -π m) := by
      cases m with
      | zero => exact ⟨y0.le, fun ⟨i, h, _⟩ => absurd h (by omega)⟩
      | succ i =>
        rw [y1, ite_eq_right fun h => D.apart i h.1 hm, zero_sub]
        split_ifs with h'
        · exact ⟨by linarith, fun _ => le_rfl⟩
        · exact ⟨by linarith, fun ⟨i', h, h2⟩ => absurd ⟨hm, (show i' = i by omega) ▸ h2⟩ h'⟩
    have eA : A m = fanUnevenGatesBlock f X m + (Y (m + 1) - Y m) := by
      rw [hAj m hK]; simp only [hF, ite_eq_left hm]
    have eπ : π m = (θ - 1) / 16 * σ m := rfl
    refine ⟨by linarith [e1.1, e2.1], fun h => ?_⟩
    rcases h with h | h
    · linarith [e1.2 h, e2.1]
    · linarith [e1.1, e2.2 h]
  have A0 : ∀ j, 0 ≤ A j := fun j => by
    by_cases hj : j < K
    swap
    · exact (ite_eq_right hj).ge
    by_cases hm : Λ j
    · by_cases h : sh (j + 1) ∨ ∃ i, i + 1 = j ∧ sh i
      · exact (mul_nonneg (by linarith) (D.nonneg j hj)).trans ((b0 j hm).2 h)
      · push Not at h
        obtain ⟨h1, h2⟩ := h
        have l := fun i (hi : i + 1 = j) => nsh i (by omega) (h2 i hi)
        have r := fun (hr : j + 1 < K) => nsh (j + 1) hr h1
        exact ((fanUnevenGates_block D Q hm).2 fun p q hpq => ⟨fanUnevenGates_two H hP f hj (fun i hi => (l i hi).1) (fun h => (r h).1) hpq,
          fanUnevenGates_two H hZ f hj (fun i hi => (l i hi).2) (fun h => (r h).2) hpq⟩).1.trans (b0 j hm).1
    · by_cases h : sh j
      · obtain ⟨a, ha⟩ := a2 j hj hm h
        exact (mul_nonneg (by linarith) (D.pos _ _ (H.side a hj)).le).trans ha
      · rw [a1 j hj hm h]; exact (fanUnevenGates_heavy D Q hP hZ hj hm).1
  have C0 : ∀ i ≤ K, 0 ≤ C i := fun i hi => by
    simp only [hC]
    split_ifs with h
    · exact le_rfl
    · push Not at h
      exact (fanUnevenGates_rung Q hi h.1 (by push Not; exact h.2)).1
  have hsum : ∑ x ∈ oppositeLinks K, X x = ∑ j ∈ Finset.range K, A j + ∑ i ∈ Finset.range (K + 1), C i := by rw [sumA]; exact (fanUnevenGates_total D X).symm
  -- a long rung in no triangle that both walks use
  have rung : ∀ j < K, ∀ i ≤ K, ¬ Λ i → (¬ ∃ m, m + 1 = i ∧ Λ m) → fanUnevenGatesUnit θ * σ j < θ * rungsRung c lo i → longRungsUse c P (none, i) ≠ 0 → longRungsUse c Z (none, i) ≠ 0 → (θ - 1) / 20000 * σ j ≤ C i :=
    fun j hj i hi h1 h2 h3 h4 h5 => by
      have e : C i = X (none, i) := ite_eq_right (not_or.2 ⟨h1, h2⟩)
      rw [e]
      refine le_trans ?_ ((fanUnevenGates_rung Q hi h1 h2).2 h4 h5)
      have r0 : 0 < rungsRung c lo i := D.pos _ _ (H.rung false hi)
      have c1 := mul_le_mul_of_nonneg_right u1 (D.nonneg j hj)
      have c2 := mul_le_mul_of_nonneg_right hθ2 r0.le
      have c3 : σ j / 20000 ≤ rungsRung c lo i := by linarith [D.nonneg j hj]
      have := mul_le_mul_of_nonneg_left c3 (by linarith : 0 ≤ θ - 1)
      linarith
  have shared : ∀ j < K, ∀ i < K, ¬ Λ i → sh i → i ≤ j + 1 → j ≤ i + 1 → (θ - 1) / 20000 * σ j ≤ A i := fun j hj i hi hn hs h1 h2 => by
    obtain ⟨a, ha⟩ := a2 i hi hn hs
    have c1 := mul_le_mul_of_nonneg_left (D.side a j i hj hi hn h1 h2) (by linarith : 0 ≤ (θ - 1) * (3 / 8))
    have c2 := mul_nonneg (by linarith : 0 ≤ θ - 1) (D.nonneg j hj)
    linarith
  have border : ∀ j < K, ¬ Λ j → ∀ m, Λ m → (j + 1 = m ∨ m + 1 = j) → (sh (m + 1) ∨ ∃ i, i + 1 = m ∧ sh i) → (θ - 1) / 20000 * σ j ≤ A m := fun j hj hn m hm hjm h => by
    have c1 := mul_le_mul_of_nonneg_left (D.mono j m hj hn hm hjm) (by linarith : 0 ≤ (θ - 1) / 24)
    have c2 := mul_nonneg (by linarith : 0 ≤ θ - 1) (D.nonneg j hj)
    linarith [(b0 m hm).2 h]
  have hmain := longRungs_count (A := A) (R := C) (μ := fun j => if Λ j then 0 else σ j) (K := K) (q := (θ - 1) / 20000) A0 (ite_eq_right (lt_irrefl K)) C0 fun j hj => by
    have n1 := A0 j
    have n2 := A0 (j + 1)
    have n3 := A0 (j - 1)
    have n4 := C0 j hj.le
    have n5 := C0 (j + 1) hj
    show (θ - 1) / 20000 * (if Λ j then 0 else σ j) ≤ _
    by_cases hn : Λ j
    · rw [ite_eq_left hn, mul_zero]; linarith
    rw [ite_eq_right hn]
    have s0 := D.nonneg j hj
    by_cases hs : sh j
    · linarith [shared j hj j hj hn hs (by omega) (by omega)]
    obtain ⟨⟨q, hq⟩, q', hq'⟩ := nsh j hj hs
    by_cases hL : FanUnevenGatesLeft c lo θ Λ σ j
    · by_cases hR : FanUnevenGatesRight c lo θ Λ σ j
      · have h := (fanUnevenGates_heavy D Q hP hZ hj hn).2.2 hL hR
        rw [← a1 j hj hn hs] at h
        have := mul_nonneg (by linarith : 0 ≤ θ - 1) s0
        linarith
      · -- the way on the right is long
        unfold FanUnevenGatesRight at hR
        push Not at hR
        obtain ⟨r1, r2⟩ := hR
        by_cases hm : Λ (j + 1)
        · by_cases hb : sh (j + 1 + 1) ∨ ∃ i, i + 1 = j + 1 ∧ sh i
          · linarith [border j hj hn (j + 1) hm (Or.inl rfl) hb]
          · push Not at hb
            have := fanUnevenGates_pays D Q hP hZ hm s0 (D.mono j _ hj hn hm (Or.inl rfl)) (p := 0) (p' := 1) (by decide) (by decide) (by decide)
              (fun i hi => nsh i (by omega) (hb.2 i hi)) (fun h => nsh _ h hb.1) r1 (r2 hm)
            linarith [(b0 _ hm).1]
        · by_cases hs1 : sh (j + 1)
          · linarith [shared j hj (j + 1) (lt1 _ hs1) hm hs1 (by omega) (by omega)]
          · have v1 := longRungs_rung H hP (j := j + 1) hj (fun i hi => by rw [show i = j by omega]; exact ⟨_, hq⟩) fun h => (nsh _ h hs1).1
            have v2 := longRungs_rung H hZ (j := j + 1) hj (fun i hi => by rw [show i = j by omega]; exact ⟨_, hq'⟩) fun h => (nsh _ h hs1).2
            linarith [rung j hj (j + 1) hj hm (fun ⟨m, h1, h2⟩ => hn ((show m = j by omega) ▸ h2)) r1 v1 v2]
    · -- the way on the left is long
      unfold FanUnevenGatesLeft at hL
      push Not at hL
      obtain ⟨r1, r2⟩ := hL
      cases j with
      | zero =>
        have v1 := longRungs_rung H hP (j := 0) hj.le (fun i hi => absurd hi (by omega)) fun _ => ⟨_, hq⟩
        have v2 := longRungs_rung H hZ (j := 0) hj.le (fun i hi => absurd hi (by omega)) fun _ => ⟨_, hq'⟩
        linarith [rung 0 hj 0 hj.le hn (fun ⟨m, h1, _⟩ => absurd h1 (by omega)) r1 v1 v2]
      | succ i =>
        rw [Nat.add_sub_cancel] at n3 ⊢
        by_cases hm : Λ i
        · by_cases hb : sh (i + 1) ∨ ∃ i', i' + 1 = i ∧ sh i'
          · linarith [border (i + 1) hj hn i hm (Or.inr rfl) hb]
          · push Not at hb
            have := fanUnevenGates_pays D Q hP hZ hm s0 (D.mono (i + 1) _ hj hn hm (Or.inr rfl)) (p := 1) (p' := 0) (by decide) (by decide) (by decide)
              (fun i' hi => nsh i' (by omega) (hb.2 i' hi)) (fun h => nsh _ h hb.1) r1 (r2 i rfl hm)
            linarith [(b0 _ hm).1]
        · by_cases hs1 : sh i
          · linarith [shared (i + 1) hj i (lt1 _ hs1) hm hs1 (by omega) (by omega)]
          · have n := nsh i (by omega) hs1
            have v1 := longRungs_rung H hP (j := i + 1) hj.le (fun i' hi => by rw [show i' = i by omega]; exact n.1) fun _ => ⟨_, hq⟩
            have v2 := longRungs_rung H hZ (j := i + 1) hj.le (fun i' hi => by rw [show i' = i by omega]; exact n.2) fun _ => ⟨_, hq'⟩
            linarith [rung (i + 1) hj (i + 1) hj.le hn (fun ⟨m, h1, h2⟩ => hm ((show m = i by omega) ▸ h2)) r1 v1 v2]
  have M0 : 0 ≤ ∑ j ∈ Finset.range K, (if Λ j then 0 else σ j) := Finset.sum_nonneg fun j hj => by
    split_ifs
    exacts [le_rfl, D.nonneg j (Finset.mem_range.1 hj)]
  have := mul_le_mul_of_nonneg_right (by linarith : (2 / 3 : ℝ) / 20000 ≤ (θ - 1) / 20000) M0
  rw [hsum] at x1
  linarith

end Gain

/-! ## The gain and the ratio, for any ladder with some gaps of any size -/

section Ratio

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ} {g e : V}

/-- **The gain when some gaps have any size.**  `Λ` holds gaps of which no two are next to each other; **nothing** is asked of their side links.  For a gap `j` that is not in `Λ`, `τ j` is at most the side links in gap `j`, in each gap next to it that is not in `Λ`, and behind each gap of `Λ` next to it.
One online plan gains `1/120000` of the sum of these `τ j` against every offline walk.  Nothing is asked of the rungs, of the long links, of the number of gaps, or of the ends `g` and `e`.  (`fanManyGates_gain` is the case that `Λ` is empty.) -/
theorem fanUnevenGates_gain [Fintype V] [DecidableEq V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hg : g ∈ B) (he : e ∈ B) (Λ : Finset ℕ)
    (hΛ : ∀ m, m + 1 < K → m ∈ Λ → m + 1 ∉ Λ) {τ : ℕ → ℝ} (h0 : ∀ j < K, j ∉ Λ → 0 ≤ τ j) (t1 : ∀ a j i, j < K → i < K → j ∉ Λ → i ∉ Λ → i ≤ j + 1 → j ≤ i + 1 → τ j ≤ rungsSide c lo a i)
    (t2 : ∀ a j, j + 2 < K → j + 1 ∈ Λ → τ j ≤ rungsSide c lo a (j + 2) ∧ τ (j + 2) ≤ rungsSide c lo a j) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B g e (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B g e Z →
      walkWeight w (W w) + (∑ j ∈ Finset.range K, if j ∈ Λ then 0 else τ j) / 120000 ≤ θ * walkWeight w Z := by
  classical
  have before : ∀ m, m < K → m ∈ Λ → 0 < m → m - 1 ∉ Λ := fun m hm h h0 h' => hΛ (m - 1) (by omega) h' (by rwa [Nat.sub_add_cancel h0])
  set σ : ℕ → ℝ := fun j => if j < K ∧ j ∈ Λ then max (if 0 < j then τ (j - 1) else 0) (if j + 1 < K then τ (j + 1) else 0) else τ j with hσ
  have s1 : ∀ j, j ∉ Λ → σ j = τ j := fun j h => ite_eq_right fun h' => h h'.2
  have s2 : ∀ j, j < K → j ∈ Λ → σ j = max (if 0 < j then τ (j - 1) else 0) (if j + 1 < K then τ (j + 1) else 0) := fun j h h' => ite_eq_left ⟨h, h'⟩
  have D : FanUnevenGatesData G B K c lo θ (fun j => j < K ∧ j ∈ Λ) (fun m => if rungsSide c lo false m ≤ rungsSide c lo true m then false else true) σ :=
    { ladder := H
      one := h1
      two := h2
      pos := hlo
      lt := fun m h => h.1
      apart := fun m h h' => hΛ m h'.1 h.2 h'.2
      short := fun m => by
        split_ifs with h
        · exact h
        · exact (not_le.1 h).le
      nonneg := fun j hj => by
        by_cases h : j ∈ Λ
        · rw [s2 j hj h]
          refine le_max_of_le_left ?_
          split_ifs with h'
          exacts [h0 _ (by omega) (before j hj h h'), le_rfl]
        · rw [s1 j h]; exact h0 j hj h
      side := fun a j i hj hi hn h3 h4 => by
        have hn : i ∉ Λ := fun h => hn ⟨hi, h⟩
        have p := (hlo _ _ (H.side a hi)).le
        by_cases h : j ∈ Λ
        · rw [s2 j hj h]
          have hij : i ≠ j := fun h' => hn (h' ▸ h)
          refine max_le ?_ ?_
          · split_ifs with h'
            · rcases (by omega : i = j - 1 ∨ i = j + 1) with rfl | rfl
              · exact t1 a _ _ hi hi hn hn (by omega) (by omega)
              · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
                exact (t2 a l hi h).1
            · exact p
          · split_ifs with h'
            · rcases (by omega : i = j - 1 ∨ i = j + 1) with rfl | rfl
              · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
                exact (t2 a l h' h).2
              · exact t1 a _ _ hi hi hn hn (by omega) (by omega)
            · exact p
        · rw [s1 j h]; exact t1 a j i hj hi h hn h3 h4
      mono := fun j m hj hn hm hjm => by
        rw [s1 j fun h => hn ⟨hj, h⟩, s2 m hm.1 hm.2]
        rcases hjm with rfl | rfl
        · exact le_max_of_le_left (by simp)
        · exact le_max_of_le_right (by rw [ite_eq_left hj]) }
  obtain ⟨W, w1, w2, w3⟩ := fanUnevenGates_core D hg he
  refine ⟨W, w1, w2, fun w hw Z hZ => le_trans (le_of_eq ?_) (w3 w hw Z hZ)⟩
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases h : j ∈ Λ
  · rw [ite_eq_left h, ite_eq_left ⟨Finset.mem_range.1 hj, h⟩]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.2, s1 j h]

/-- **Ladders with some gaps of any size.**  `Λ` holds gaps of which no two are next to each other, and nothing is asked of the quotients there.  Each other gap has a shorter side link at most `C` times as long as that of the next gap outside `Λ` on either side; and the side `false` is together at most
`C` times the shorter side links outside `Λ`.  `g` and `e` are any two nodes.  Nothing is asked of the rungs, the long links and the number of gaps. -/
def FanUnevenGates (C : ℝ) (G : SimpleGraph V) (B : Finset V) (lo : Sym2 V → ℝ) (g e : V) : Prop :=
  ∃ (K : ℕ) (c : Bool → ℕ → V) (Λ : Finset ℕ), RungsLadder G B K c ∧ (∀ m, m + 1 < K → m ∈ Λ → m + 1 ∉ Λ) ∧
    (∀ j, j + 1 < K → j ∉ Λ → j + 1 ∉ Λ → fanTwoGatesMin c lo j ≤ C * fanTwoGatesMin c lo (j + 1) ∧ fanTwoGatesMin c lo (j + 1) ≤ C * fanTwoGatesMin c lo j) ∧
    (∀ j, j + 2 < K → j + 1 ∈ Λ → fanTwoGatesMin c lo j ≤ C * fanTwoGatesMin c lo (j + 2) ∧ fanTwoGatesMin c lo (j + 2) ≤ C * fanTwoGatesMin c lo j) ∧
    ∑ j ∈ Finset.range K, rungsSide c lo false j ≤ C * ∑ j ∈ Finset.range K, (if j ∈ Λ then 0 else fanTwoGatesMin c lo j) ∧ g ∈ B ∧ e ∈ B

/-- **A plan with ratio `θ - η`** for every `η ≤ 1 / (10³⁷ C²)`.  The gain does not depend on the number of gaps or on the quotients at the gaps of `Λ`. -/
theorem FanUnevenGates.plan [Fintype V] [DecidableEq V] {C : ℝ} (hC : 1 ≤ C) (h : FanUnevenGates C G B lo g e) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {η : ℝ} (hη : η * (10 ^ 37 * C ^ 2) ≤ 1) :
    ∃ W, ModesPlan G (ChordsOk G B lo θ) B g e (θ - η) W := by
  obtain ⟨K, c, Λ, H, hΛ, n1, n2, hA, hg, he⟩ := h
  have hC0 : 0 < C := by linarith
  have pos : ∀ j < K, 0 < fanTwoGatesMin c lo j := fun j hj => lt_min (hlo _ _ (H.side false hj)) (hlo _ _ (H.side true hj))
  have side : ∀ a j i, fanTwoGatesMin c lo j ≤ C * fanTwoGatesMin c lo i → fanTwoGatesMin c lo j / C ≤ rungsSide c lo a i := fun a j i h => by
    rw [div_le_iff₀ hC0, mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_left (fanTwoGates_min_le c lo a i) hC0.le)
  obtain ⟨W, w1, w2, w3⟩ := fanUnevenGates_gain H h1 h2 hlo hg he Λ hΛ (τ := fun j => fanTwoGatesMin c lo j / C) (fun j hj _ => (div_pos (pos j hj) hC0).le)
    (fun a j i hj hi hn hn' h3 h4 => side a j i (by
      rcases (by omega : i = j ∨ i = j + 1 ∨ j = i + 1) with rfl | rfl | rfl
      · exact le_mul_of_one_le_left (pos i hj).le hC
      · exact (n1 j hi hn hn').1
      · exact (n1 i hj hn' hn).2))
    fun a j hj hm => ⟨side a _ _ (n2 j hj hm).1, side a _ _ (n2 j hj hm).2⟩
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have e1 : C * ∑ j ∈ Finset.range K, (if j ∈ Λ then 0 else fanTwoGatesMin c lo j / C) = ∑ j ∈ Finset.range K, (if j ∈ Λ then 0 else fanTwoGatesMin c lo j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    exacts [mul_zero _, mul_div_cancel₀ _ hC0.ne']
  refine fanThroughGates_finish H h1 h2 hlo hg he (D := 120000 * C ^ 2) (by linarith) (hA.trans (le_of_eq ?_)) w1 w2 w3 ?_
  · rw [← e1]; ring
  · rcases le_total η 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h (by positivity)).trans zero_le_one
    · refine (mul_le_mul_of_nonneg_left ?_ h).trans hη
      linarith

/-- **The ratio on the class**: at most `min(ϑ, 2) - 1 / (10³⁷ C²)` for `5/3 ≤ ϑ ≤ 2`. -/
theorem fanUnevenGates_ratio {C : ℝ} (hC : 1 ≤ C) {I : Instance} (h : FanUnevenGates C I.known.G Finset.univ I.known.lo I.known.s I.known.t) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / (10 ^ 37 * C ^ 2))) I ≤ min I.known.vartheta 2 - 1 / (10 ^ 37 * C ^ 2) := by
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hp : 0 < 10 ^ 37 * C ^ 2 := by positivity
  exact fanManyGates_rule h2 ((div_lt_one hp).2 (by linarith)) (h.plan hC h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) (le_of_eq (one_div_mul_cancel hp.ne')))

/-! ## Two lengths in turn -/

/-- The short links of two lengths `u ≤ v` in turn: together at most three times those of length `v`, if there is one. -/
theorem fanUnevenGates_turn {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (p : ℕ) : ∀ K, ∑ j ∈ Finset.range K, (if (j + p) % 2 = 0 then v else u) ≤ 2 * ∑ j ∈ Finset.range K, (if (j + p) % 2 = 0 then v else 0) + if (K + p) % 2 = 0 then v else 0
  | 0 => by
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add]
    split_ifs
    exacts [by linarith, le_rfl]
  | K + 1 => by
    have ih := fanUnevenGates_turn hu huv p K
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    rcases Nat.mod_two_eq_zero_or_one (K + p) with h | h
    · have h' : ¬ (K + 1 + p) % 2 = 0 := by omega
      simp only [ite_eq_left h, ite_eq_right h'] at ih ⊢
      linarith
    · have h' : (K + 1 + p) % 2 = 0 := by omega
      have h : ¬ (K + p) % 2 = 0 := by omega
      simp only [ite_eq_right h, ite_eq_left h'] at ih ⊢
      linarith

/-- **Item (2) in full**: the short links have two lengths `u ≤ v` in turn, beginning with either one; any quotient, any number of gaps, any rungs, any long links, any two ends.  All these ladders are in the class with the same `C = 3`. -/
theorem fanUnevenGates_pattern (H : RungsLadder G B K c) (hK : 0 < K) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (p : ℕ) (hs : ∀ j < K, rungsSide c lo false j = if (j + p) % 2 = 0 then v else u)
    (hl : ∀ j < K, rungsSide c lo false j ≤ rungsSide c lo true j) (hg : g ∈ B) (he : e ∈ B) : FanUnevenGates 3 G B lo g e := by
  have hv : 0 < v := hu.trans_le huv
  have hm : ∀ j < K, fanTwoGatesMin c lo j = if (j + p) % 2 = 0 then v else u := fun j hj => by rw [fanTwoGatesMin, min_eq_left (hl j hj), hs j hj]
  by_cases hone : K = 1 ∧ ¬ (0 + p) % 2 = 0
  · -- a single short gap
    obtain ⟨rfl, -⟩ := hone
    refine ⟨1, c, ∅, H, fun m h => by omega, fun j h => by omega, fun j h => by omega, ?_, hg, he⟩
    simp only [Finset.sum_range_one, Finset.notMem_empty, ite_false]
    rw [hm 0 hK, hs 0 hK]
    split_ifs <;> linarith
  refine ⟨K, c, (Finset.range K).filter fun j => ¬ (j + p) % 2 = 0, H, fun m h h1 h2 => ?_, fun j h h1 h2 => ?_, fun j h h1 => ?_, ?_, hg, he⟩
  · have a := (Finset.mem_filter.1 h1).2
    have b := (Finset.mem_filter.1 h2).2
    omega
  · simp only [Finset.mem_filter, Finset.mem_range, not_and, not_not] at h1 h2
    have a := h1 (by omega)
    have b := h2 h
    omega
  · have a := (Finset.mem_filter.1 h1).2
    rw [hm j (by omega), hm (j + 2) h, ite_eq_left (by omega), ite_eq_left (by omega)]
    constructor <;> linarith
  · have e1 : ∑ j ∈ Finset.range K, (if j ∈ (Finset.range K).filter (fun j => ¬ (j + p) % 2 = 0) then 0 else fanTwoGatesMin c lo j) = ∑ j ∈ Finset.range K, (if (j + p) % 2 = 0 then v else 0) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      by_cases h : (j + p) % 2 = 0
      · rw [ite_eq_right (by simp [h]), hm j (Finset.mem_range.1 hj), ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_left (Finset.mem_filter.2 ⟨hj, h⟩), ite_eq_right h]
    rw [e1, Finset.sum_congr rfl fun j hj => hs j (Finset.mem_range.1 hj)]
    have t := fanUnevenGates_turn hu huv p K
    have big : v ≤ ∑ j ∈ Finset.range K, (if (j + p) % 2 = 0 then v else 0) := by
      obtain ⟨i, hi, h⟩ : ∃ i < K, (i + p) % 2 = 0 := by
        by_cases h : (0 + p) % 2 = 0
        · exact ⟨0, hK, h⟩
        · exact ⟨1, by omega, by omega⟩
      have := Finset.single_le_sum (f := fun j => if (j + p) % 2 = 0 then v else 0) (fun j _ => by split_ifs; exacts [hv.le, le_rfl]) (Finset.mem_range.2 hi)
      simpa only [ite_eq_left h] using this
    have : (if (K + p) % 2 = 0 then v else 0) ≤ v := by split_ifs; exacts [le_rfl, hv.le]
    linarith

/-- **Two lengths in turn, one algorithm, one constant**: the ratio is at most `min(ϑ, 2) - 10⁻³⁸`. -/
theorem fanUnevenGates_ratio_three {I : Instance} (h : FanUnevenGates 3 I.known.G Finset.univ I.known.lo I.known.s I.known.t) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / 10 ^ 38)) I ≤ min I.known.vartheta 2 - 1 / 10 ^ 38 :=
  fanManyGates_rule h2 (by norm_num) (h.plan (by norm_num) h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) (by norm_num))

/-- **A part of item (3)**: at most three gaps; the gap `j` matters, and at most one other gap lies on each side of it.  The others may be lighter by any factor, and `g` and `e` are any two nodes, also on the long side. -/
theorem fanUnevenGates_single (H : RungsLadder G B K c) {j : ℕ} (hj : j < K) (hK : K ≤ 3) (hmid : K = 3 → j = 1) {C : ℝ} (hA : ∑ i ∈ Finset.range K, rungsSide c lo false i ≤ C * fanTwoGatesMin c lo j) (hg : g ∈ B) (he : e ∈ B) :
    FanUnevenGates C G B lo g e := by
  refine ⟨K, c, (Finset.range K).erase j, H, fun m h h1 h2 => ?_, fun i h h1 h2 => ?_, fun i h h1 => ?_, ?_, hg, he⟩
  · have a := (Finset.mem_erase.1 h1).1
    have b := (Finset.mem_erase.1 h2).1
    omega
  · simp only [Finset.mem_erase, Finset.mem_range, not_and] at h1 h2
    have a : i = j := by_contra fun h' => h1 h' (by omega)
    have b : i + 1 = j := by_contra fun h' => h2 h' h
    omega
  · have a := (Finset.mem_erase.1 h1).1
    omega
  · refine hA.trans (le_of_eq (congrArg _ ?_))
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj) fun i hi hij => ite_eq_left (Finset.mem_erase.2 ⟨hij, hi⟩), ite_eq_right (by simp)]

end Ratio

/-! ## Example: `1, ε, 1, ε, …`, any rungs, any long links -/

section Example

/-- **The pattern of item (2), in full.**  `n ≥ 1` gaps; the short links are `1` and `ε` in turn, beginning with `1` (`p = 0`) or with `ε` (`p = 1`), for any `0 < ε ≤ 1`; any rungs `r > 0`; any long links `β j` at least as long as the short ones; `s` and `t` are any two different nodes, on the short or the
long side, in either order.  All intervals have the factor `θ`, `5/3 ≤ θ ≤ 2`.  For every choice of true weights the ratio of one algorithm is at most `min(θ, 2) - 10⁻³⁸`, whatever `n`, `ε`, `r`, `β`, `s` and `t` are. -/
theorem fanUnevenGates_example {n : ℕ} (hn : 1 ≤ n) (p : ℕ) {ε : ℝ} (h0 : 0 < ε) (hε : ε ≤ 1) {r β : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hβ : ∀ j, (if (j + p) % 2 = 0 then 1 else ε) ≤ β j) {θ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2)
    {a b : Bool} {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) (hne : (a, i) ≠ (b, k)) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ n c ∧ I.vartheta = θ ∧ (∀ i ≤ n, rungsRung c I.lo i = r i) ∧ (∀ j < n, rungsSide c I.lo true j = β j) ∧ (∀ j < n, rungsSide c I.lo false j = if (j + p) % 2 = 0 then 1 else ε) ∧
      I.s = c a i ∧ I.t = c b k ∧ ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / 10 ^ 38)) J ≤ min θ 2 - 1 / 10 ^ 38 := by
  have H := rungsGraph_ladder n
  have α0 : ∀ j, (0 : ℝ) < if (j + p) % 2 = 0 then 1 else ε := fun j => by split_ifs; exacts [one_pos, h0]
  obtain ⟨φ, f1, f2, f3⟩ := fanLadders_list H r (fun j => if (j + p) % 2 = 0 then 1 else ε) β
  have pos : ∀ a b, BranchLink (rungsGraph n) Finset.univ a b → 0 < φ s(a, b) := fanLadders_pos H (fun i hi => by rw [f1 i hi]; exact hr i) fun a i hi => by
    cases a
    · rw [f2 i hi]; exact α0 i
    · rw [f3 i hi]; exact (α0 i).trans_le (hβ i)
  have pos' : ∀ E ∈ (rungsGraph n).edgeSet, 0 < φ E := fun E hE => by
    induction E with
    | _ a b => exact pos a b ⟨hE, Finset.mem_univ _, Finset.mem_univ _⟩
  obtain ⟨I, hI⟩ : ∃ I : Known, I = { n := 2 * (n + 1)
                                      G := rungsGraph n
                                      connected := rungsGraph_connected n
                                      lo := φ
                                      hi := fun E => θ * φ E
                                      lo_pos := pos'
                                      lo_le_hi := fun E hE => le_mul_of_one_le_left (pos' E hE).le (by linarith)
                                      s := rungsNode n a i
                                      t := rungsNode n b k
                                      s_ne_t := fun h => hne (by obtain ⟨h1, h2⟩ := rungsNode_inj hi hk h; rw [h1, h2]) } := ⟨_, rfl⟩
  have hv : I.vartheta = θ := by
    subst hI
    have : Nonempty (rungsGraph n).edgeSet := ⟨⟨s(_, _), (H.rung false (Nat.zero_le _)).1⟩⟩
    have e1 : ∀ E : (rungsGraph n).edgeSet, θ * φ E / φ E = θ := fun E => mul_div_cancel_right₀ θ (pos' _ E.2).ne'
    simp only [Known.vartheta, e1, ciSup_const]
  subst hI
  refine ⟨_, rungsNode n, H, hv, f1, f3, f2, rfl, rfl, fun J hJ => ?_⟩
  obtain ⟨K, w, h⟩ := J
  subst hJ
  have q := fanUnevenGates_ratio_three (I := ⟨_, w, h⟩) (fanUnevenGates_pattern H hn h0 hε p f2 (fun j hj => by rw [f2 j hj, f3 j hj]; exact hβ j) (Finset.mem_univ _) (Finset.mem_univ _)) (h1.trans hv.ge) (hv.le.trans h2)
  rw [hv] at q
  exact q

end Example

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanUnevenGates
