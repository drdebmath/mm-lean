module
public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesFanGroups
@[expose] public section

/-!
# Online exploration, variant `estimates`: heavy gaps behind long-side nodes with rungs and long links of any size

Hub task #7674 (continues `EstimatesFanGroups`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).
The results below are upper bounds for classes of instances; they are not in the paper.

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  Of the task, **item (1) is proved in full** as an upper bound, and **item (2) is proved** for gaps whose short links before them are very light, each compared with one long link further left.  No family that forces `min(ϑ, 2)` was found; in these classes there is none for `5/3 ≤ ϑ ≤ 2` and bounded `C`.

## Results

A ladder (`RungsLadder`) has the columns `0, …, K`; gap `n` lies between the columns `n` and `n + 1` and has two side links, on the sides `false` (short) and `true` (long).  **No theorem of this file asks anything of a rung.**

1. **One heavy gap, item (1)** (`fanRungs_one`): `κ` is at most both links of the gap, `s` is on the short side before it, and the short links between `s` and the gap are together at most `κ / 1000`.  Rungs and long links are arbitrary, `t` is behind the gap on either side.  The gain is `κ / 100`;
   the ratio is at most `min(ϑ, 2) - 1 / (10³³ C)` for `5/3 ≤ ϑ ≤ 2`, if the whole short side is at most `C κ` (`fanRungs_ratio_one`).  Instances: `fanRungs_example_one`.
   *Known before*: the case that `t` is on the short side and the short link of the gap is not the longer one (`fanTwoGates_apart_ico`, `fanThroughGates_dominant`, tasks #7632 and #7638).  New are `t` on the long side and a long link that is shorter than the short one.
2. **Any number of heavy gaps, item (2)** (`fanRungs_step`, a `FanTiesStep`; `fanRungs_gain`): the part of the ladder that belongs to gap `n` has the columns `q n, …, n`.  `κ n` is at most both links of the gap and the long link before column `q n` (if `q n ≥ 1`); the short links of the part are together at most `κ n / 10²⁸`.
   The parts do not overlap.  The gain is `(∑ κ) / (2 · 10²⁸)`.
3. **The class** `FanRungsGaps` has a set `T` of heavy gaps, each at most `C` times the long link before its part, and light short links elsewhere.  Ratio at most `min(ϑ, 2) - 1 / (10⁶³ C)` (`fanRungs_ratio`).  Instances: `N + 1` blocks of any length with any rungs and long links, and `N` equal heavy gaps (`fanRungs_example_many`), ratio at most `min(ϑ, 2) - 10⁻⁶³`.

## Proof

*One gap.*  This is the idea of `fanTwoGates_apart_ico`: follow an almost best way to the long-side node before the gap, look at the long link, and if it is dear come back by `fanTwoGates_open`, at no extra cost.  The account is by links (`fanGroups_account`, `fanTies_pay`), so it does not matter which link of the gap is the longer one, or where `t` is.
This is no `FanTiesStep`, because the way back goes over everything before the gap.

*Many gaps* (`fanRungs_step`).  Let `σ = κ / 1000`, let `y + 1` be the first column from which on all rungs up to the gap are at least `σ`, and let `Λ` be the sum of the long links from column `y` to the gap.

* `y + 1 = q`: a group with large rungs, `fanGroups_step_any`.
* `Λ ≤ 8 σ` (also if rung `n` is less than `σ`): the way down to column `y`, up its rung and along the long side is light.  The robot goes along it there and back where it first comes to it, sees **both** links of the gap and prefers a cheap one (`fanRungs_step_look`).
  If it then uses only a dear link and `Z` only the cheap one, the two tours change their ends over the light way (`fanRungs_swap`), and `Z` becomes shorter.
* One of these long links is at least `σ / 10⁶`: behind it is a group with large rungs, `fanGroups_step_any` with a smaller `κ`.
* All of them are smaller, but `Λ > 8 σ`: a part of them has a sum between `σ / (2 · 10⁴)` and `σ / 10⁴`, all rungs there are at least `σ`, and two almost shortest tours share all these links but two (`fanGroups_step_long`).  No look is needed.  This covers chains of rungs and links whose sizes change step by step; no induction over the sizes is needed.

No program was run for this file.

## Status

"Ladder data" means: `RungsLadder`, lower ends `> 0` on the links.  "At the gap" means: `n < K`, the start in the columns up to `n`, the end behind the gap.

| source | Lean | status |
|---|---|---|
| (none) a way through the columns `0, …, n` is a tour of that part | `fanRungs_block` | PROVED (hypotheses: `RungsLadder`, `n < K`, the way has exactly these nodes) |
| (none) item (1): the gain | `fanRungs_one` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, start on the side `false` in column `i ≤ n`, end on any side in column `k > n`, `0 < κ ≤` both links of the gap, short links from column `i` to the gap together at most `κ / 1000`) |
| (none) item (1): the ratio | `fanRungs_ratio_one` | PROVED (hypotheses: those of `fanRungs_one` on all nodes, `C ≥ 1`, whole short side at most `C κ`) |
| (none) item (1): the instances | `fanRungs_example_one` | PROVED (hypotheses: rungs, short links, `μ` `> 0`, `ε j ≤ l j`, `μ ≤ μ'`, `1000 ∑ ε ≤ μ`, `5/3 ≤ θ ≤ 2`, `s` on the short side before the gap, `t` in the column behind it) |
| (none) a round trip along a way; low weights vanish on it | `fanRungs_loop`, `fanRungs_low` | PROVED (hypotheses: a node of the way; for the second `RungsLadder`, the way in the columns from `q` on) |
| (none) two tours change their ends over a light way | `fanRungs_swap` | PROVED (hypotheses: ladder data, at the gap, a way between the two nodes before the gap in the columns `q, …, n`, each tour uses one link of the gap only, not the same one) |
| (none) the step by a look at both links | `fanRungs_step_look` | PROVED (hypotheses: ladder data, `θ ≥ 5/3`, at the gap, such a way of at most `κ / 100`, `0 < κ ≤` both links of the gap) |
| (none) a step counts for a later gap | `fanRungs_step_later` | PROVED (hypotheses: `FanTiesStep` at gap `j`, `j ≤ n`) |
| (none) a sum without two terms | `fanRungs_without` | PROVED (hypotheses: `0 ≤ x`, `l m ≤ x` for each `m` of `S`; no condition on `a`, `b`) |
| (none) item (2): the step | `fanRungs_step` | PROVED (hypotheses: ladder data, lower ends `≥ 0` everywhere, `θ ≥ 5/3`, at the gap, `e ∈ B`, the start not on the long side in the columns `q, …, n`, `0 < κ ≤` both links of the gap and the long link `q - 1` if `q ≥ 1`, short links of the columns `q, …, n` together at most `κ / 10²⁸`) |
| (none) item (2): the gain | `fanRungs_gain` | PROVED (hypotheses: ladder data, `5/3 ≤ θ ≤ 2`, gaps between the ends, a start on the long side lies before all parts, the conditions of the step at each gap, the parts apart) |
| (none) item (2): plan and ratio | `FanRungsGaps.plan`, `fanRungs_ratio` | PROVED (hypotheses: `RungsLadder`, `FanRungsGaps`, `C ≥ 1`, `5/3 ≤ ϑ ≤ 2`, ends on the side `false` in the columns `i ≤ k`; for the plan lower ends `> 0` and `η · 10⁶³ C ≤ 1`) |
| (none) item (2): the instances | `fanRungs_example_many` | PROVED (hypotheses: rungs, short links, `μ` `> 0`, `ε j ≤ l j`, `N ≥ 1`, `10²⁸ (m + 1) ε j ≤ μ`, `5/3 ≤ θ ≤ 2`, `s` left of `t` on the short side) |
| (none) a family of such ladders that forces `min(ϑ, 2)` | none | NOT STATED: there is none in the classes above for `5/3 ≤ ϑ ≤ 2` and bounded `C` |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

Up to the constants, `fanRungs_gain` and `fanRungs_ratio` are special cases of `fanScales_gain` and `fanScales_ratio_rungs` (`EstimatesFanScales`).  Up to the constants, `fanRungs_one` contains `fanGroups_one` and `fanTwoGates_apart_ico`; `fanRungs_step` and `fanRungs_gain` ask less of the rungs than `fanGroups_step_any` and `fanGroups_gain` (the first of these is used here), but more of the short links (`10²⁸` for `10¹⁹`).

## What is not covered

* **A short side that is not light before a heavy gap**: for one gap at most `κ / 1000` between `s` and the gap; for many gaps at most `κ / 10²⁸` in the part before each gap.  Gaps of middle weight that follow each other, so that none outweighs the short links before it, are not covered here (`EstimatesFanManyGates`, `EstimatesFanLightBlocks` have cases of this).
* **Many heavy gaps of very different sizes**: a gap is compared with the long link before its part, usually that of the heavy gap before it.  If it is more than `C` times this link and the part cannot be made longer to the left, the constant falls like `1 / C`.
* **A large short side**: in the ratio for one gap the whole short side is at most `C κ`; in `FanRungsGaps` the short links outside `T` are together at most `1/400` of those in `T`.
* **Conditions that depend on the direction**: all conditions look at the part before the gap in the direction from `s` to `t`.  For `t` to the left of `s` the ladder is read from its other end (`RungsLadder.turn`); a mixture of both directions is not covered.  Gaps that do not lie between `s` and `t` give nothing here.
* **Heavy gaps whose long link is shorter than the short one** in `FanRungsGaps` (`fanRungs_one` and `fanRungs_gain` allow them), and ladders whose short side changes.
* **Ends on the long side**: for one gap `s` is on the short side; for many gaps the gain allows both ends on the long side (the start before all parts), the ratio does not.
* `ϑ > 2` and `ϑ < 5/3`.  Graphs that are not ladders.  Randomised algorithms.  Lower bounds.  The constants are not optimised.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanRungs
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
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanUnevenGates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanLightBlocks
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanAnyBlocks
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanTies
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanGroups

/-! ## One heavy gap: any rungs, any long links, any end behind it -/

section One

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ κ : ℝ} {n : ℕ} {p e : V}

/-- A way through all nodes of the columns `0, …, n` is a tour of this part of the ladder. -/
theorem fanRungs_block (H : RungsLadder G B K c) (hn : n < K) {l : List V} (h : LooksWay G B p e l) (hm : ∀ x, x ∈ l ↔ fanTiesLeft c n x ∧ x ∈ B) : ModesTour G (fanGateBlock c 0 n) p e l := by
  have hb : ∀ x, x ∈ fanGateBlock c 0 n ↔ x ∈ l := fun x => by
    rw [hm, fanGate_mem]
    constructor
    · rintro ⟨a, i, hi, rfl⟩
      rw [Nat.zero_add]
      exact ⟨⟨a, i, hi, rfl⟩, H.node a (by omega)⟩
    · rintro ⟨⟨a, i, hi, rfl⟩, -⟩
      exact ⟨a, i, hi, by rw [Nat.zero_add]⟩
  exact ⟨h.head, h.last, fanTwoGates_inside l h.chain fun v hv => (hb v).2 hv, fun v => (hb v).symm⟩

/-- **The gain at one heavy gap, for any rungs and any long links.**  The robot starts on the short side; only the short links between its start and the gap are light.  It follows an almost best way to the long-side node before the gap, looks at the long link there and, if this is dear, comes back to the short side at no extra cost (`fanTwoGates_open`).
The end lies behind the gap on either side, and either link of the gap may be the longer one. -/
theorem fanRungs_one [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {b : Bool} {i k : ℕ} (hi : i ≤ n) (hn : n < k) (hk : k ≤ K) (κ0 : 0 < κ) (hκ : ∀ a, κ ≤ rungsSide c lo a n)
    (hs : 1000 * ∑ m ∈ Finset.Ico i n, rungsSide c lo false m ≤ κ) :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B (c false i) (c b k) (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c false i) (c b k) Z → walkWeight w (W w) + κ / 100 ≤ θ * walkWeight w Z := by
  classical
  have nK : n < K := hn.trans_le hk
  have θ0 : 0 ≤ θ := by linarith
  have hlo' : ∀ a b, BranchLink G B a b → 0 ≤ lo s(a, b) := fun a b h => (hlo a b h).le
  have hp : fanTiesLeft c n (c false i) := ⟨_, _, hi, rfl⟩
  have he : ¬ fanTiesLeft c n (c b k) := by rw [fanTies_left H nK.le hk]; omega
  have lk : ∀ a : Bool, (some a, n) ∈ oppositeLinks K := fun a => opposite_links.2 ⟨nK.le, Or.inr nK⟩
  obtain ⟨O, hO, hmin⟩ := chords_shortest (fanGate_tour H false b (hi.trans nK.le) hk) hlo
  -- an almost shortest tour gains, if a link of the gap pays
  have fin : ∀ w, ChordsOk G B lo θ w → ∀ T Z, ModesTour G B (c false i) (c b k) T → ModesTour G B (c false i) (c b k) Z → walkWeight lo T ≤ walkWeight lo O + κ / 20 → ∀ a : Bool,
      ((longRungsUse c T (some a, n) ≠ 0 ∧ longRungsUse c Z (some a, n) ≠ 0) ∨ (longRungsUse c T (some a, n) ≠ 0 ∧ w (oppositeEdge c (some a, n)) ≤ 5 / 4 * lo (oppositeEdge c (some a, n))) ∨
        (longRungsUse c Z (some a, n) ≠ 0 ∧ 5 / 4 * lo (oppositeEdge c (some a, n)) ≤ w (oppositeEdge c (some a, n)))) → walkWeight w T + κ / 100 ≤ θ * walkWeight w Z := fun w hw T Z hT hZ hTO a h => by
    have a1 := fanTies_pay H h1 hlo hw (F := oppositeLinks K) (fun _ hy => hy) (lk a) (hκ a) h
    rw [fanGroups_account H w hT hZ] at a1
    have a3 := mul_le_mul_of_nonneg_left (show walkWeight lo T - walkWeight lo Z ≤ κ / 20 by linarith [hmin Z hZ]) θ0
    have a4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ κ / 20 by linarith)
    linarith
  by_cases hex : ∃ Z, ModesTour G B (c false i) (c b k) Z ∧ walkWeight lo Z ≤ walkWeight lo O + κ / 100 ∧ ∀ f, longRungsUse c O (some f, n) ≠ 0 → longRungsUse c Z (some f, n) = 0
  swap
  · push Not at hex
    refine ⟨fun _ => O, modes_online_const _, fun _ => hO, fun w hw Z hZ => ?_⟩
    rcases le_or_gt (walkWeight lo Z) (walkWeight lo O + κ / 100) with h | h
    · obtain ⟨f, f1, f2⟩ := hex Z hZ h
      exact fin w hw O Z hO hZ (by linarith) f (Or.inl ⟨f1, f2⟩)
    · have a1 := fanGroups_account (lo := lo) (θ := θ) H w hO hZ
      have a2 : 0 ≤ ∑ x ∈ oppositeLinks K, fanTiesTerm c lo w θ O Z x := Finset.sum_nonneg fun x hx => fanTies_term H θ0 hw O Z hx
      have a3 := mul_le_mul_of_nonneg_left (show κ / 100 ≤ walkWeight lo Z - walkWeight lo O by linarith) θ0
      have a4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ κ / 100 by linarith)
      linarith
  -- a tour `P` over the short link only, and a tour `Q` over the long link only
  obtain ⟨Z, hZ, z1, z2⟩ := hex
  obtain ⟨P, Q, hP, hQ, pO, qO, p0, q0⟩ : ∃ P Q, ModesTour G B (c false i) (c b k) P ∧ ModesTour G B (c false i) (c b k) Q ∧ walkWeight lo P ≤ walkWeight lo O + κ / 100 ∧ walkWeight lo Q ≤ walkWeight lo O + κ / 100 ∧
      longRungsUse c P (some true, n) = 0 ∧ longRungsUse c Q (some false, n) = 0 := by
    obtain ⟨f, hf⟩ := longRungs_gap H hZ nK
    have hf' : longRungsUse c O (some f, n) = 0 := by_contra fun h => hf (z2 f h)
    obtain ⟨f', hf''⟩ := longRungs_gap H hO nK
    cases f <;> cases f'
    · exact absurd hf' hf''
    · exact ⟨Z, O, hZ, hO, z1, by linarith, z2 true hf'', hf'⟩
    · exact ⟨O, Z, hO, hZ, by linarith, z1, hf', z2 false hf''⟩
    · exact absurd hf' hf''
  obtain ⟨P₁, P₂, r1, r2, r3, r4, r5, -, -⟩ := fanTies_cut H nK false hp he hP p0
  obtain ⟨Q₁, Q₂, s1, s2, s3, s4, s5, -, -⟩ := fanTies_cut H nK true hp he hQ q0
  have r5 := r5 lo hlo'
  have s5 := s5 lo hlo'
  obtain ⟨h, t1, t2, t3⟩ := fanGroups_up H false (i := i) (n - i) (by omega)
  rw [Nat.add_sub_cancel' hi] at t1 t3
  have t2 := t2 lo
  rw [Nat.add_sub_cancel' hi] at t2
  have hh : ∀ x ∈ h, fanTiesLeft c n x ∧ x ∈ B := fun x hx => ⟨by obtain ⟨m, -, m2, m3⟩ := (t3 x).1 hx; exact ⟨_, m, m2, m3⟩, t1.sub x hx⟩
  have HL : RungsLadder G (fanGateBlock c 0 n) n c := by simpa only [Nat.zero_add] using fanGate_block H (m := 0) (n := n) (by omega)
  have subL : fanGateBlock c 0 n ⊆ B := fanGate_sub H (by omega)
  have inL : ∀ x ∈ fanGateBlock c 0 n, fanTiesLeft c n x ∧ x ∈ B := fun x hx => ⟨by
    obtain ⟨a, j, hj, rfl⟩ := fanGate_mem.1 hx
    exact ⟨a, 0 + j, by omega, rfl⟩, subL hx⟩
  have inL' : ∀ x, fanTiesLeft c n x ∧ x ∈ B → x ∈ fanGateBlock c 0 n := fun x ⟨⟨a, j, hj, hx⟩, _⟩ => fanGate_mem.2 ⟨a, j, hj, by rw [Nat.zero_add, hx]⟩
  obtain ⟨X, x1, x2, x3⟩ := longRungs_glue r1 (ladders_reverse t1)
  obtain ⟨Y, y, y1, y2, y3, y4, -⟩ := fanTwoGates_open n HL (fanRungs_block H nK x1 fun x => by
    rw [x3, r3, List.mem_reverse]; exact ⟨fun h' => h'.elim id (hh x), Or.inl⟩)
  have y4 := y4 lo fun x y h' => hlo' x y ⟨h'.1, subL h'.2.1, subL h'.2.2⟩
  rw [x2, looks_reverse, t2] at y4
  have yB := y1.sub
  have zB := y3.sub
  have y1 := fanGate_lift subL y1
  have y3 := fanGate_lift subL y3
  have ylo : 0 ≤ walkWeight lo y := fanTwoGates_nonneg hlo' y y3.chain
  set A := ∑ m ∈ Finset.Ico i n, rungsSide c lo false m with hA
  -- the way of `Q` to the gap is almost the best one, so coming back is paid by `P`
  have key : walkWeight lo Q₁ ≤ A + walkWeight lo Y + κ / 100 := by
    obtain ⟨T, u1, u2, u3⟩ := longRungs_glue t1 (ladders_reverse y1)
    obtain ⟨u4, u5, -⟩ := fanTies_join H nK true u1 s2 (fun x => by
      rw [u3, List.mem_reverse]
      exact ⟨fun h' => h'.elim (hh x) fun h'' => inL x (yB x h''), fun h' => Or.inr (y2 x (inL' x h'))⟩) s4
    have := hmin _ u4
    rw [u5, u2, looks_reverse, t2] at this
    linarith
  -- the two ways on
  obtain ⟨T, u1, u2, u3, u4⟩ := fanGroups_glue s1 y3
  obtain ⟨v1, v2, -, v4, -⟩ := fanTies_join H nK true s1 s2 s3 s4
  obtain ⟨g1, g2, -, g4, -⟩ := fanTies_join H nK false u1 r2 (fun x => by
    rw [u3, s3]; exact ⟨fun h' => h'.elim id fun h'' => inL x (zB x h''), Or.inl⟩) r4
  obtain ⟨W, w1, -, w3⟩ := fanTies_look (I := fun _ => True) (Good := fun w L => ModesTour G B (c false i) (c b k) L ∧ walkWeight lo L ≤ walkWeight lo O + κ / 20 ∧
      ((longRungsUse c L (some true, n) ≠ 0 ∧ rungsSide c w true n ≤ 5 / 4 * rungsSide c lo true n) ∨ (longRungsUse c L (some false, n) ≠ 0 ∧ 5 / 4 * rungsSide c lo true n ≤ rungsSide c w true n)))
    (fun w => rungsSide c w true n ≤ 5 / 4 * rungsSide c lo true n) (List.nil_prefix (l := Q₁)) (fun w w' h' => by
      rw [show rungsSide c w true n = rungsSide c w' true n from h' _ ⟨c true n, List.mem_of_getLast? s1.last, Sym2.mem_mk_left _ _⟩]) fun J => by
    by_cases hJ : J
    · exact ⟨fun _ => Q₁ ++ Q₂, modes_online_const _, fun _ => List.prefix_append _ _, fun w hw => ⟨v1, by rw [v2]; linarith, Or.inl ⟨v4, hw.2.mpr hJ⟩⟩⟩
    · exact ⟨fun _ => T ++ P₂, modes_online_const _, fun _ => u4.trans (List.prefix_append _ _), fun w hw => ⟨g1, by rw [g2, u2]; linarith, Or.inr ⟨g4, (not_le.1 fun h' => hJ (hw.2.mp h')).le⟩⟩⟩
  refine ⟨W, w1, fun w => (w3 w trivial).1, fun w hw Z hZ => ?_⟩
  obtain ⟨o1, o2, o3⟩ := w3 w trivial
  rcases o3 with ⟨o3, o4⟩ | ⟨o3, o4⟩
  · exact fin w hw _ Z o1 hZ o2 true (Or.inr (Or.inl ⟨o3, o4⟩))
  · obtain ⟨f, hf⟩ := longRungs_gap H hZ nK
    cases f
    · exact fin w hw _ Z o1 hZ o2 false (Or.inl ⟨o3, hf⟩)
    · exact fin w hw _ Z o1 hZ o2 true (Or.inr (Or.inr ⟨hf, o4⟩))

end One

/-! ## A gap whose long-side node is near the short side: one look at both links -/

section Look

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ κ : ℝ} {q n : ℕ} {p e : V}

/-- **A look along a way and back**: a round trip from any node of the way through all its nodes. -/
theorem fanRungs_loop {a b z : V} {L : List V} (hL : LooksWay G B a b L) (hz : z ∈ L) : ∃ D, LooksWay G B z z D ∧ (∀ w, walkWeight w D = 2 * walkWeight w L) ∧ ∀ v, v ∈ D ↔ v ∈ L := by
  obtain ⟨A, R, rfl⟩ := List.append_of_mem hz
  obtain ⟨h1, h2⟩ := fanGate_cut hL
  obtain ⟨M, m1, m2, m3, -⟩ := fanGroups_glue (ladders_reverse h1) h1
  obtain ⟨N, n1, n2, n3, -⟩ := fanGroups_glue h2 (ladders_reverse h2)
  obtain ⟨D, d1, d2, d3, -⟩ := fanGroups_glue m1 n1
  refine ⟨D, d1, fun w => ?_, fun v => ?_⟩
  · rw [d2, m2, n2, looks_reverse, looks_reverse, modes_append_weight w A R z]; ring
  · rw [d3, m3, n3]; simp only [List.mem_reverse, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto

variable [DecidableEq V]

/-- Low weights vanish on a way in the columns from `q` on. -/
theorem fanRungs_low (H : RungsLadder G B K c) {L : List V} (hc : L.IsChain (BranchLink G B)) (hL : ∀ x ∈ L, ∃ f i, q ≤ i ∧ i ≤ K ∧ x = c f i) {w : Sym2 V → ℝ} (hw : FanGroupsLow K c q w) : walkWeight w L = 0 := by
  have h0 := fanTwoGates_nonneg (G := G) (B := B) (fun _ _ _ => hw.1 _) L hc
  have h1 := walkWeight_le_mul (R := BranchLink G L.toFinset) (f := w) (g := w) (c := 0) (fun x y h => by
    rw [zero_mul]
    refine le_of_eq ?_
    obtain ⟨f, i, i1, i2, rfl⟩ := hL x (List.mem_toFinset.1 h.2.1)
    obtain ⟨f', j, j1, j2, rfl⟩ := hL y (List.mem_toFinset.1 h.2.2)
    rcases H.link_cases i2 j2 ⟨h.1, H.node f i2, H.node f' j2⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · cases f
      · exact hw.rung i1 i2
      · rw [Sym2.eq_swap]; exact hw.rung i1 i2
    · exact hw.2 (some f, i) (opposite_links.2 ⟨by omega, Or.inr (by omega)⟩) (by dsimp only; omega)
    · rw [Sym2.eq_swap]; exact hw.2 (some f, j) (opposite_links.2 ⟨by omega, Or.inr (by omega)⟩) (by dsimp only; omega)) L (fanTwoGates_inside L hc fun v hv => List.mem_toFinset.2 hv)
  linarith

/-- **The change of the ends over a light way**: `X` uses only the side `a` of the gap and `Z` only the other one; a way `L` joins the two nodes before the gap. -/
theorem fanRungs_swap (H : RungsLadder G B K c) (hq : q ≤ n) (hn : n < K) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hp : fanTiesLeft c n p) (he : ¬ fanTiesLeft c n e) {L : List V} (hL : LooksWay G B (c false n) (c true n) L)
    (hLc : ∀ x ∈ L, ∃ f i, q ≤ i ∧ i ≤ n ∧ x = c f i) (a : Bool) {X Z : List V} (hX : ModesTour G B p e X) (hZ : ModesTour G B p e Z) (x0 : longRungsUse c X (some (!a), n) = 0) (z0 : longRungsUse c Z (some a, n) = 0) :
    ∃ X' Z', ModesTour G B p e X' ∧ ModesTour G B p e Z' ∧ walkWeight lo X' + walkWeight lo Z' ≤ walkWeight lo X + walkWeight lo Z + 2 * walkWeight lo L ∧ FanTiesSame c q X' X ∧ FanTiesSame c q Z' Z ∧
      (∀ π, π <+: X → (∀ x ∈ π, fanTiesLeft c n x) → π <+: X') ∧ longRungsUse c X' (some (!a), n) ≠ 0 := by
  obtain ⟨L₁, k1, k2, k3⟩ : ∃ L₁, LooksWay G B (c a n) (c (!a) n) L₁ ∧ (∀ w, walkWeight w L₁ = walkWeight w L) ∧ ∀ v, v ∈ L₁ ↔ v ∈ L := by
    cases a
    · exact ⟨L, hL, fun _ => rfl, fun _ => Iff.rfl⟩
    · exact ⟨L.reverse, ladders_reverse hL, fun w => looks_reverse w L, fun _ => List.mem_reverse⟩
  have low : ∀ w, FanGroupsLow K c q w → walkWeight w L = 0 := fun w hw => fanRungs_low H hL.chain (fun x hx => by
    obtain ⟨f, i, i1, i2, i3⟩ := hLc x hx
    exact ⟨f, i, i1, by omega, i3⟩) hw
  have left : ∀ x ∈ L, fanTiesLeft c n x ∧ x ∈ B := fun x hx => ⟨by
    obtain ⟨f, i, -, i2, i3⟩ := hLc x hx
    exact ⟨f, i, i2, i3⟩, hL.sub x hx⟩
  obtain ⟨F, F', f1, f2, -, -, f5, -, f7⟩ := fanGroups_recombine H hq hn hlo hp he a hX hZ x0 z0
  obtain ⟨Y, a1, a2, a3, a4⟩ := fanGroups_glue f1.way k1
  obtain ⟨Y', b1, b2, b3, -⟩ := fanGroups_glue f2.way (ladders_reverse k1)
  obtain ⟨X', Z', c1, c2, c3, c4, c5, -, -, c8, -, c10, -⟩ := f7 Y Y' (2 * walkWeight lo L) ⟨a1, fun x => by rw [a3, f1.mem, k3]; exact ⟨fun h => h.elim id (left x), Or.inl⟩⟩
    ⟨b1, fun x => by rw [b3, f2.mem, List.mem_reverse, k3]; exact ⟨fun h => h.elim id (left x), Or.inl⟩⟩ (by rw [a2, b2, looks_reverse, k2]; linarith)
    (fun w hw => by rw [a2, k2, low w hw, add_zero]) fun w hw => by rw [b2, looks_reverse, k2, low w hw, add_zero]
  exact ⟨X', Z', c1, c2, c3, c4, c5, fun π h1 h2 => ((f5 π h1 h2).trans a4).trans c8, c10⟩

open Classical in
/-- The price of a tour that uses none of the wanted links of the gap. -/
noncomputable def fanRungsPrice (c : Bool → ℕ → V) (n : ℕ) (C : Set Bool) (T : List V) : ℝ := if ∃ a, a ∈ C ∧ longRungsUse c T (some a, n) ≠ 0 then 0 else 1

/-- **The step by a look at both links of the gap.**  A light way `L` joins the two nodes before the gap.  Where the robot first comes to `L` it goes along `L` there and back, sees both links and takes a tour over a cheap one, if there is one.  Nothing is asked of any rung or long link. -/
theorem fanRungs_step_look (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (hq : q ≤ n) (hn : n < K) (hp : fanTiesLeft c n p) (he : ¬ fanTiesLeft c n e) {L : List V} (hL : LooksWay G B (c false n) (c true n) L)
    (hLc : ∀ x ∈ L, ∃ f i, q ≤ i ∧ i ≤ n ∧ x = c f i) (hLκ : 100 * walkWeight lo L ≤ κ) (κ0 : 0 < κ) (hκ : ∀ a, κ ≤ rungsSide c lo a n) : FanTiesStep G B c lo θ p e q n {(some false, n), (some true, n)} (κ / 25) := by
  classical
  intro Y π hY p1 p2 Good hG
  have ends : ∀ f, c f n ∈ L := fun f => by cases f; exacts [List.mem_of_mem_head? hL.head, List.mem_of_getLast? hL.last]
  have left : ∀ x ∈ L, fanTiesLeft c n x := fun x hx => by
    obtain ⟨f, i, -, i2, i3⟩ := hLc x hx
    exact ⟨f, i, i2, i3⟩
  have low : ∀ w, FanGroupsLow K c q w → walkWeight w L = 0 := fun w hw => fanRungs_low H hL.chain (fun x hx => by
    obtain ⟨f, i, i1, i2, i3⟩ := hLc x hx
    exact ⟨f, i, i1, by omega, i3⟩) hw
  have L0 : 0 ≤ walkWeight lo L := fanTwoGates_nonneg (fun a b h => (hlo a b h).le) L hL.chain
  obtain ⟨ρ, z, a1, a2, -, a4, -⟩ := fanGroups_reach H (le_refl n) hn (S := (· ∈ L)) (fun f i i1 i2 => by obtain rfl : i = n := le_antisymm i2 i1; exact ends f) Y p hY.head hY.chain hp ⟨c false n, (hY.mem _).2 (H.node _ hn.le), ends _⟩
  have πρ : π <+: ρ ++ [z] := by
    obtain ⟨R, rfl⟩ := a1
    rw [List.append_assoc] at p1
    refine (fanGroups_before p1 fun hz => ?_).trans (List.prefix_append _ _)
    obtain ⟨f, i, i1, i2⟩ := p2 z hz
    obtain ⟨f', j, j1, j2, j3⟩ := hLc z a2
    have := (H.inj _ _ _ _ (by omega) (by omega) (i2.symm.trans j3)).2
    omega
  have ρway : LooksWay G B p z (ρ ++ [z]) := by
    obtain ⟨R, rfl⟩ := a1
    exact (fanGate_cut (A := ρ) (x := z) (R := R) (by simpa using looks_way hY)).1
  obtain ⟨D, d1, d2, d3⟩ := fanRungs_loop hL a2
  obtain ⟨M, m1, m2, m3, m4⟩ := fanGroups_glue ρway d1
  have lk : ∀ a : Bool, (some a, n) ∈ oppositeLinks K := fun a => opposite_links.2 ⟨hn.le, Or.inr hn⟩
  obtain ⟨W, w1, w2, w3⟩ := fanTies_look (I := fun _ => True) (Good := Good) (fun w => {a : Bool | rungsSide c w a n ≤ 5 / 4 * rungsSide c lo a n}) (πρ.trans m4) (fun w w' h' => by
    ext a
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, show rungsSide c w a n = rungsSide c w' a n from h' _ ⟨c a n, (m3 _).2 (Or.inr ((d3 _).2 (ends a))), Sym2.mem_mk_left _ _⟩]) fun C => by
    have φ0 : ∀ T, 0 ≤ fanRungsPrice c n C T ∧ fanRungsPrice c n C T ≤ 1 := fun T => by unfold fanRungsPrice; split_ifs <;> norm_num
    obtain ⟨T, ⟨x1, x2, x3⟩, x4⟩ := fanTies_near (P := fun T => ModesTour G B p e T ∧ ρ ++ [z] <+: T ∧ FanTiesSame c q T Y) (f := fun T => walkWeight lo T + κ / 10 * fanRungsPrice c n C T)
      (fun T hT => add_nonneg (fanTwoGates_nonneg (fun a b h => (hlo a b h).le) T hT.1.chain) (mul_nonneg (by linarith) (φ0 T).1)) ⟨hY, a1, fun _ _ => rfl⟩ (show 0 < κ / 100 by linarith)
    have xY := x4 Y ⟨hY, a1, fun _ _ => rfl⟩
    have yφ := mul_le_mul_of_nonneg_left (φ0 Y).2 (show 0 ≤ κ / 10 by linarith)
    have tφ := mul_nonneg (show 0 ≤ κ / 10 by linarith) (φ0 T).1
    obtain ⟨X, y1, y2, y3, y4⟩ : ∃ X, ModesTour G B p e X ∧ (∀ w, walkWeight w X = walkWeight w T + 2 * walkWeight w L) ∧ M <+: X ∧ FanTiesSame c q X T := by
      obtain ⟨R, rfl⟩ := x2
      have hT : LooksWay G B p e (ρ ++ z :: R) := by simpa using looks_way x1
      obtain ⟨X, y1, y2, y3, y4⟩ := fanGroups_glue m1 (fanGate_cut hT).2
      have e1 : ∀ w, walkWeight w X = walkWeight w (ρ ++ [z] ++ R) + 2 * walkWeight w L := fun w => by
        rw [y2, m2, d2, show ρ ++ [z] ++ R = ρ ++ z :: R by simp, modes_append_weight w ρ R z]; ring
      refine ⟨X, y1.tour fun v hv => ?_, e1, y4, fanGroups_same H (hq.trans hn.le) fun w hw => by rw [e1, low w hw, mul_zero, add_zero]⟩
      have := (x1.mem v).2 hv
      rw [y3, m3]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      tauto
    have use : ∀ x, longRungsUse c T x ≠ 0 → longRungsUse c X x ≠ 0 := fun x hx h0 => hx (by
      have b1 := y2 (fanTwoGatesMark (oppositeEdge c x))
      rw [fanTwoGates_use, fanTwoGates_use, fanTwoGates_use, show modesUse (oppositeEdge c x) X = 0 from h0, Nat.cast_zero] at b1
      have b2 := Nat.cast_nonneg (α := ℝ) (modesUse (oppositeEdge c x) L)
      have b3 : (modesUse (oppositeEdge c x) T : ℝ) ≤ 0 := by linarith
      exact_mod_cast le_antisymm b3 (Nat.cast_nonneg _))
    have y2 := y2 lo
    obtain ⟨W, w1, w2, w3⟩ := hG X M (fun w => {a : Bool | rungsSide c w a n ≤ 5 / 4 * rungsSide c lo a n} = C) y1 y3 (fun x hx => ((m3 x).1 hx).elim (a4 x) fun h => left x ((d3 x).1 h)) (fun x hx => (y4 x hx).trans (x3 x hx)) fun w hw hI Z hZ => by
      have hC : ∀ a, a ∈ C ↔ rungsSide c w a n ≤ 5 / 4 * rungsSide c lo a n := fun a => by rw [← hI]; rfl
      have pay : ∀ a : Bool, ((longRungsUse c T (some a, n) ≠ 0 ∧ longRungsUse c Z (some a, n) ≠ 0) ∨ (longRungsUse c T (some a, n) ≠ 0 ∧ a ∈ C) ∨ (longRungsUse c Z (some a, n) ≠ 0 ∧ a ∉ C)) →
          ∃ Z', ModesTour G B p e Z' ∧ FanTiesSame c q Z' Z ∧ walkWeight lo X + walkWeight lo Z' + κ / 25 ≤ walkWeight lo Y + walkWeight lo Z + (∑ x ∈ ({(some false, n), (some true, n)} : Finset (Option Bool × ℕ)), fanTiesTerm c lo w θ X Z x) / 2 := fun a h => by
        have := fanTies_pay H h1 hlo hw (F := {(some false, n), (some true, n)}) (fun x hx => by
          rcases Finset.mem_insert.1 hx with rfl | hx
          exacts [lk _, by rw [Finset.mem_singleton.1 hx]; exact lk _]) (W := X) (Z := Z) (x := (some a, n)) (by cases a <;> simp) (hκ a)
          (h.imp (fun h => ⟨use _ h.1, h.2⟩) fun h => h.imp (fun h => ⟨use _ h.1, (hC a).1 h.2⟩) fun h => ⟨h.1, (not_le.1 fun h' => h.2 ((hC a).2 h')).le⟩)
        exact ⟨Z, hZ, fun _ _ => rfl, by linarith⟩
      obtain ⟨a, xa⟩ := longRungs_gap H x1 hn
      by_cases za : longRungsUse c Z (some a, n) = 0
      swap
      · exact pay a (Or.inl ⟨xa, za⟩)
      by_cases aC : a ∈ C
      · exact pay a (Or.inr (Or.inl ⟨xa, aC⟩))
      have za' : longRungsUse c Z (some (!a), n) ≠ 0 := by
        obtain ⟨a', h'⟩ := longRungs_gap H hZ hn
        cases a <;> cases a' <;> first | exact absurd za h' | exact h'
      by_cases aC' : (!a) ∈ C
      swap
      · exact pay (!a) (Or.inr (Or.inr ⟨za', aC'⟩))
      by_cases xa' : longRungsUse c T (some (!a), n) = 0
      swap
      · exact pay (!a) (Or.inl ⟨xa', za'⟩)
      -- the robot uses only the dear link and `Z` only the cheap one
      obtain ⟨X', Z', c1, c2, c3, c4, c5, c6, c7⟩ := fanRungs_swap H hq hn hlo hp he hL hLc a x1 hZ xa' za
      have e1 : fanRungsPrice c n C T = 1 := ite_eq_right fun ⟨a', h3, h4⟩ => by
        cases a <;> cases a' <;> first | exact aC h3 | exact h4 xa'
      have e2 : fanRungsPrice c n C X' = 0 := ite_eq_left ⟨!a, aC', c7⟩
      have e3 := x4 X' ⟨c1, c6 _ x2 a4, fun x hx => (c4 x hx).trans (x3 x hx)⟩
      rw [e1, e2] at e3
      rw [e1] at xY
      have e4 : 0 ≤ ∑ x ∈ ({(some false, n), (some true, n)} : Finset (Option Bool × ℕ)), fanTiesTerm c lo w θ X Z x := Finset.sum_nonneg fun x hx => fanTies_term H (by linarith) hw X Z (by
        rcases Finset.mem_insert.1 hx with rfl | hx
        exacts [lk _, by rw [Finset.mem_singleton.1 hx]; exact lk _])
      exact ⟨Z', c2, c5, by linarith⟩
    exact ⟨W, w1, w2, fun w h => w3 w h.2⟩
  exact ⟨W, w1, w2, fun w => w3 w trivial⟩

omit [DecidableEq V] in
/-- A step that ends before gap `j` is a step before any later gap. -/
theorem fanRungs_step_later {j : ℕ} {F : Finset (Option Bool × ℕ)} {γ : ℝ} [DecidableEq V] (h : FanTiesStep G B c lo θ p e q j F γ) (hj : j ≤ n) : FanTiesStep G B c lo θ p e q n F γ :=
  fun Y π hY p1 p2 Good hG => h Y π hY p1 p2 Good fun X ρ I x1 x2 x3 => hG X ρ I x1 x2 fun x hx => by
    obtain ⟨f, i, i1, i2⟩ := x3 x hx
    exact ⟨f, i, i1.trans hj, i2⟩

end Look

/-! ## The step at a heavy gap for any rungs and any long links -/

section Step

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ κ : ℝ} {q n : ℕ} {p e : V}

/-- A sum of small terms without two of them. -/
theorem fanRungs_without {l : ℕ → ℝ} {x : ℝ} (S : Finset ℕ) (x0 : 0 ≤ x) (hl : ∀ m ∈ S, l m ≤ x) (a b : ℕ) : ∑ m ∈ S, l m ≤ ∑ m ∈ S.filter (fun m => m ≠ a ∧ m ≠ b), l m + 2 * x := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun m => m ≠ a ∧ m ≠ b) l]
  have h1 := Finset.sum_le_card_nsmul (S.filter fun m => ¬ (m ≠ a ∧ m ≠ b)) l x fun m hm => hl m (Finset.mem_filter.1 hm).1
  have h2 : (S.filter fun m => ¬ (m ≠ a ∧ m ≠ b)).card ≤ 2 := (Finset.card_le_card (t := {a, b}) fun m hm => by
    have := (Finset.mem_filter.1 hm).2
    rw [Finset.mem_insert, Finset.mem_singleton]; tauto).trans Finset.card_le_two
  rw [nsmul_eq_mul] at h1
  have h3 := mul_le_mul_of_nonneg_right (show ((S.filter fun m => ¬ (m ≠ a ∧ m ≠ b)).card : ℝ) ≤ 2 by exact_mod_cast h2) x0
  linarith

/-- **A step at every heavy gap, for any rungs and any long links before it.**  `κ` is at most both links of the gap `n` and the long link before column `q` (if `q ≥ 1`); the short links of the columns `q, …, n` are light.  **Nothing is asked of the rungs or of the long links between these columns.** -/
theorem fanRungs_step (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) (l0 : ∀ E, 0 ≤ lo E) (hq : q ≤ n) (hn : n < K) (hp : fanTiesLeft c n p) (hpv : ¬ fanGroupsTop c q n p) (he : ¬ fanTiesLeft c n e) (heB : e ∈ B)
    (κ0 : 0 < κ) (hκ : ∀ a, κ ≤ rungsSide c lo a n) (hl : ∀ m, m + 1 = q → κ ≤ rungsSide c lo true m) (hs : 10 ^ 28 * ∑ m ∈ Finset.Ico q n, rungsSide c lo false m ≤ κ) :
    ∃ y F, q ≤ y ∧ y ≤ n ∧ FanTiesStep G B c lo θ p e y n F (κ / 10 ^ 28) ∧ ∀ x ∈ F, x ∈ oppositeLinks K ∧ x.2 ≤ n ∧ y ≤ x.2 + 1 := by
  have sub : ∀ a b, q ≤ a → b ≤ n → 10 ^ 28 * ∑ m ∈ Finset.Ico a b, rungsSide c lo false m ≤ κ := fun a b ha hb =>
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico ha hb) fun _ _ _ => l0 _) (by norm_num)).trans hs
  have sn : ∀ f a b, 0 ≤ ∑ m ∈ Finset.Ico a b, rungsSide c lo f m := fun f a b => Finset.sum_nonneg fun _ _ => l0 _
  have top : ∀ y j, q ≤ y → j ≤ n → ¬ fanGroupsTop c y j p := fun y j hy hj ⟨m, m1, m2, m3⟩ => hpv ⟨m, hy.trans m1, m2.trans hj, m3⟩
  -- a group with rungs of at least `κ / 1000`
  have near : ∀ y κ', q ≤ y → FanGroupsNear c lo y n κ' → κ / 10 ^ 9 ≤ κ' → ∃ y F, q ≤ y ∧ y ≤ n ∧ FanTiesStep G B c lo θ p e y n F (κ / 10 ^ 28) ∧ ∀ x ∈ F, x ∈ oppositeLinks K ∧ x.2 ≤ n ∧ y ≤ x.2 + 1 := fun y κ' hy h hκ' => by
    obtain ⟨y', F, y1, y2, y3, y4⟩ := fanGroups_step_any H h1 hlo l0 hn hp (top y n hy le_rfl) he heB h (by linarith [sub y n hy le_rfl, sn false y n])
    exact ⟨y', F, hy.trans y1, y2, fanGroups_step_mono y3 (by linarith), y4⟩
  have ex : ∃ y, q ≤ y ∧ ∀ j, y ≤ j → j ≤ n → κ / 1000 ≤ rungsRung c lo j := ⟨n + 1, by omega, fun j j1 j2 => by omega⟩
  classical
  obtain ⟨y1, y2⟩ := Nat.find_spec ex
  have ymin : ∀ m < Nat.find ex, ¬ _ := fun m hm => Nat.find_min ex hm
  have yn : Nat.find ex ≤ n + 1 := Nat.find_min' ex ⟨by omega, fun j j1 j2 => by omega⟩
  generalize Nat.find ex = y at y1 y2 ymin yn
  rcases y1.eq_or_lt with rfl | hy
  · -- all rungs are large
    exact near q (κ / 1000) le_rfl { pos := by linarith, le := hq, rung := y2, side := fun a => by linarith [hκ a], long := fun m hm => by linarith [hl m hm] } (by linarith)
  obtain ⟨y, rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
  have ry : rungsRung c lo y < κ / 1000 := by
    by_contra h
    refine ymin y (Nat.lt_succ_self y) ⟨by omega, fun j j1 j2 => ?_⟩
    rcases j1.eq_or_lt with rfl | j1
    exacts [not_lt.1 h, y2 j j1 j2]
  have yn : y ≤ n := by omega
  by_cases hA : ∑ m ∈ Finset.Ico y n, rungsSide c lo true m ≤ 8 * (κ / 1000)
  · -- the long-side node before the gap is near the short side
    obtain ⟨l, a1, a2, a3⟩ := fanGroups_up H false (i := y) (n - y) (by omega)
    obtain ⟨l', b1, b2, b3⟩ := fanGroups_up H true (i := y) (n - y) (by omega)
    rw [Nat.add_sub_cancel' yn] at a1 a3 b1 b3
    obtain ⟨M, m1, m2, m3⟩ := longRungs_glue (ladders_reverse a1) (rungs_pair (H.rung false (yn.trans hn.le)))
    obtain ⟨L, k1, k2, k3⟩ := longRungs_glue m1 b1
    refine ⟨y, _, by omega, yn, fanGroups_step_mono (fanRungs_step_look H h1 hlo yn hn hp he k1 (fun x hx => ?_) ?_ κ0 hκ) (by linarith), fun x hx => ?_⟩
    · rw [k3, m3, List.mem_reverse, a3, b3] at hx
      rcases hx with (⟨m, m1, m2, m3⟩ | hx) | ⟨m, m1, m2, m3⟩
      · exact ⟨_, m, m1, m2, m3⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        exacts [⟨_, y, le_rfl, yn, rfl⟩, ⟨_, y, le_rfl, yn, List.mem_singleton.1 hx⟩]
      · exact ⟨_, m, m1, m2, m3⟩
    · rw [k2, m2, looks_reverse, rungs_pair_weight, a2, b2, Nat.add_sub_cancel' yn]
      change 100 * (∑ m ∈ Finset.Ico y n, rungsSide c lo false m + rungsRung c lo y + _) ≤ κ
      linarith [sub y n (by omega) le_rfl, sn false y n]
    · have : ∃ a : Bool, x = (some a, n) := by
        rcases Finset.mem_insert.1 hx with rfl | hx
        exacts [⟨_, rfl⟩, ⟨_, Finset.mem_singleton.1 hx⟩]
      obtain ⟨a, rfl⟩ := this
      exact ⟨opposite_links.2 ⟨hn.le, Or.inr hn⟩, le_rfl, by dsimp only; omega⟩
  by_cases hB : ∃ m, y ≤ m ∧ m < n ∧ κ / 10 ^ 9 ≤ rungsSide c lo true m
  · -- a long link that is not small: the group behind it
    obtain ⟨m, m1, m2, m3⟩ := hB
    exact near (m + 1) (κ / 10 ^ 9) (by omega) { pos := by positivity, le := m2, rung := fun j j1 j2 => by linarith [y2 j (by omega) j2], side := fun a => by linarith [hκ a], long := fun m' hm' => by rw [show m' = m by omega]; exact m3 } le_rfl
  -- small long links that add up
  push Not at hA hB
  have yn' : y < n := by
    by_contra h
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty] at hA
    linarith
  have ex : ∃ j, κ / (2 * 10 ^ 7) ≤ ∑ m ∈ Finset.Ico (y + 1) j, rungsSide c lo true m := ⟨n, by
    rw [Finset.sum_eq_sum_Ico_succ_bot yn'] at hA
    linarith [hB y le_rfl yn']⟩
  have j1 := Nat.find_spec ex
  have jn : Nat.find ex ≤ n := Nat.find_min' ex (by
    rw [Finset.sum_eq_sum_Ico_succ_bot yn'] at hA
    linarith [hB y le_rfl yn'])
  have jmin : ∀ m < Nat.find ex, ¬ _ := fun m hm => Nat.find_min ex hm
  generalize Nat.find ex = j at j1 jn jmin
  have hj : y + 1 < j := by
    by_contra h
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty] at j1
    have : 0 < κ / (2 * 10 ^ 7) := by positivity
    linarith
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have j2 : ∑ m ∈ Finset.Ico (y + 1) (j + 1), rungsSide c lo true m ≤ κ / 10 ^ 7 := by
    have := not_le.1 (jmin j (Nat.lt_succ_self j))
    rw [Finset.sum_Ico_succ_top (by omega)]
    linarith [hB j (by omega) (by omega)]
  refine ⟨y + 1, _, by omega, by omega, fanRungs_step_later (fanGroups_step_mono (fanGroups_step_long H h1 hlo l0 (q := y + 1) (n := j + 1) (κ := κ / 1000) (by omega) (top _ _ (by omega) jn) (fun ⟨f, i, i1, i2⟩ => he ⟨f, i, i1.trans jn, i2⟩) (fun m m1 m2 => y2 m m1 (m2.trans jn)) (fun a => ?_)
    (γ := κ / 10 ^ 9) (by positivity) (by linarith) fun a b => ?_) (by linarith)) jn, fun x hx => ?_⟩
  · cases a
    · have := sub (y + 1) (j + 1) (by omega) jn
      have := sn false (y + 1) (j + 1)
      unfold fanGroupsSum; linarith
    · unfold fanGroupsSum; linarith
  · have := fanRungs_without (l := rungsSide c lo true) (Finset.Ico (y + 1) (j + 1)) (show 0 ≤ κ / 10 ^ 9 by positivity) (fun m hm => by
      obtain ⟨m1, m2⟩ := Finset.mem_Ico.1 hm
      exact (hB m (by omega) (by omega)).le) a b
    linarith
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hx
    have := Finset.mem_Ico.1 hm
    exact ⟨opposite_links.2 ⟨by omega, Or.inr (by omega)⟩, by dsimp only; omega, by dsimp only; omega⟩

/-- **The gain at any number of heavy gaps, for any rungs and any long links between them.**  Each `n ∈ S` is a gap between the two ends; `κ n` is at most both its links and the long link before column `q n` (if `q n ≥ 1`); the short links of the columns `q n, …, n` are light.  These parts of the ladder do not overlap.  A robot that starts on the long side starts before all of them. -/
theorem fanRungs_gain [Fintype V] (H : RungsLadder G B K c) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {a b : Bool} {i k : ℕ} (hi : i ≤ K) (hk : k ≤ K) (S : Finset ℕ) (q : ℕ → ℕ) (κ : ℕ → ℝ)
    (hS : ∀ n ∈ S, i ≤ n ∧ n < k ∧ (a = true → i < q n) ∧ q n ≤ n ∧ 0 < κ n ∧ (∀ f, κ n ≤ rungsSide c lo f n) ∧ (∀ m, m + 1 = q n → κ n ≤ rungsSide c lo true m) ∧ 10 ^ 28 * ∑ m ∈ Finset.Ico (q n) n, rungsSide c lo false m ≤ κ n)
    (hsep : ∀ n ∈ S, ∀ n' ∈ S, n < n' → n < q n') :
    ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B (c a i) (c b k) (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c a i) (c b k) Z → walkWeight w (W w) + (∑ n ∈ S, κ n) / (2 * 10 ^ 28) ≤ θ * walkWeight w Z := by
  classical
  obtain ⟨lo', l0, l1⟩ := fanGroups_plus hlo
  have hlo' : ∀ a b, BranchLink G B a b → 0 < lo' s(a, b) := fun a b h => by rw [l1 a b h]; exact hlo a b h
  have steps : ∀ n, ∃ y F, n ∈ S → q n ≤ y ∧ y ≤ n ∧ FanTiesStep G B c lo' θ (c a i) (c b k) y n F (κ n / 10 ^ 28) ∧ ∀ x ∈ F, x ∈ oppositeLinks K ∧ x.2 ≤ n ∧ y ≤ x.2 + 1 := fun n => by
    by_cases hn : n ∈ S
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hS n hn
      have nK : n < K := a2.trans_le hk
      obtain ⟨y, F, h⟩ := fanRungs_step H h1 hlo' l0 a4 nK ⟨a, i, a1, rfl⟩ (fun h => by
        rw [fanGroups_top H nK.le hi] at h
        have := a3 h.1; omega) (by rw [fanTies_left H nK.le hk]; omega) (H.node b hk) a5 (fun f => (a6 f).trans_eq (l1 _ _ (H.side f nK)).symm) (fun m hm => (a7 m hm).trans_eq (l1 _ _ (H.side true (by omega))).symm) (by rw [fanGroups_sum_congr H nK.le l1]; exact a8)
      exact ⟨y, F, fun _ => h⟩
    · exact ⟨0, ∅, fun h => absurd h hn⟩
  choose y F hF using steps
  -- every second gap, so that the steps do not touch
  set R : ℕ → Finset ℕ := fun r => S.filter fun n => (S.filter (· < n)).card % 2 = r with hR
  have half : ∀ r, ∃ W, ModesOnline W ∧ (∀ w, ModesTour G B (c a i) (c b k) (W w)) ∧ ∀ w, ChordsOk G B lo θ w → ∀ Z, ModesTour G B (c a i) (c b k) Z → walkWeight w (W w) + (∑ n ∈ R r, κ n) / 10 ^ 28 ≤ θ * walkWeight w Z := fun r => by
    obtain ⟨W, w1, w2, w3⟩ := fanTies_total H h1 h2 hlo' (H.node a hi) (H.node b hk) (q := y) (F := F) (γ := fun n => κ n / 10 ^ 28) (R r) (fun n hn => by
      have hn' := (Finset.mem_filter.1 hn).1
      obtain ⟨-, b2, b3, b4⟩ := hF n hn'
      exact ⟨b3, by omega, b4, by have := (hS n hn').2.2.2.2.1; positivity⟩) fun n hn n' hn' h => by
      obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hn
      obtain ⟨c3, c4⟩ := Finset.mem_filter.1 hn'
      obtain ⟨x, x1, x2, x3⟩ := fanGroups_between c1 h (c2.trans c4.symm)
      have := hsep x x1 n' c3 x3
      have := (hF n' c3).1
      omega
    exact ⟨W, w1, w2, fun w hw Z hZ => by have := w3 w (fun a b h => by rw [l1 a b h]; exact hw a b h) Z hZ; rwa [← Finset.sum_div] at this⟩
  have hsum : ∑ n ∈ R 0, κ n + ∑ n ∈ R 1, κ n = ∑ n ∈ S, κ n := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun n => (S.filter (· < n)).card % 2 = 0) κ]
    congr 2; ext n; simp only [hR, Finset.mem_filter]; constructor <;> rintro ⟨h3, h4⟩ <;> exact ⟨h3, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r, ∑ n ∈ S, κ n ≤ 2 * ∑ n ∈ R r, κ n := by
    rcases le_total (∑ n ∈ R 0, κ n) (∑ n ∈ R 1, κ n) with h | h
    exacts [⟨1, by linarith⟩, ⟨0, by linarith⟩]
  obtain ⟨W, w1, w2, w3⟩ := half r
  exact ⟨W, w1, w2, fun w hw Z hZ => by linarith [w3 w hw Z hZ]⟩

end Step

/-! ## The ratio -/

section Ratio

variable {V : Type} {G : SimpleGraph V} {B : Finset V} {K : ℕ} {c : Bool → ℕ → V} {lo : Sym2 V → ℝ} {θ : ℝ}

/-- **One heavy gap, any rungs, any long links: the ratio** is at most `min(ϑ, 2) - 1 / (10³³ C)`, where `C` compares the whole short side with `κ`. -/
theorem fanRungs_ratio_one {I : Instance} {c : Bool → ℕ → Fin I.known.n} (H : RungsLadder I.known.G Finset.univ K c) {n i k : ℕ} {b : Bool} {κ C : ℝ} (hi : i ≤ n) (hn : n < k) (hk : k ≤ K) (κ0 : 0 < κ) (hκ : ∀ a, κ ≤ rungsSide c I.known.lo a n)
    (hl : 1000 * ∑ m ∈ Finset.Ico i n, rungsSide c I.known.lo false m ≤ κ) (hC : 1 ≤ C) (hA : ∑ j ∈ Finset.range K, rungsSide c I.known.lo false j ≤ C * κ) (hs : I.known.s = c false i) (ht : I.known.t = c b k) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) :
    ratio (fanLaddersRule (1 / (10 ^ 33 * C))) I ≤ min I.known.vartheta 2 - 1 / (10 ^ 33 * C) := by
  have C0 : 0 < C := by linarith
  have hlo : ∀ a b, BranchLink I.known.G Finset.univ a b → 0 < I.known.lo s(a, b) := fun a b hab => I.known.lo_pos _ hab.1
  refine fanManyGates_rule h2 ?_ ?_
  · rw [div_lt_one (by positivity)]; nlinarith
  · obtain ⟨W, w1, w2, w3⟩ := fanRungs_one H h1 h2 hlo (b := b) hi hn hk κ0 hκ hl
    rw [← hs, ← ht] at w2 w3
    refine fanThroughGates_finish H h1 h2 hlo (Finset.mem_univ _) (Finset.mem_univ _) (D := 100 * C) (by linarith) (by linarith) w1 w2 w3 ?_
    rw [one_div, inv_mul_le_iff₀ (by positivity)]; nlinarith

/-- **The instances of item (1)**: `n + 1` long-side nodes with **any** rungs `r j` and **any** long links `l j` between them, then a heavy gap with the links `μ ≤ μ'`, and one column behind it.  The short links `ε j` are at most the long ones, and together at most `μ / 1000`.
The ratio is at most `min(ϑ, 2) - 1 / (2 · 10³³)`, whatever `n`, the rungs and the long links are. -/
theorem fanRungs_example_one {n : ℕ} {r l ε : ℕ → ℝ} {μ μ' : ℝ} (hr : ∀ j, 0 < r j) (hε : ∀ j, 0 < ε j) (hl : ∀ j, ε j ≤ l j) (hμ : 0 < μ) (hμ' : μ ≤ μ') (a2 : 1000 * ∑ j ∈ Finset.range n, ε j ≤ μ) {θ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) {i : ℕ} (hi : i ≤ n) (b : Bool) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ (n + 1) c ∧ I.vartheta = θ ∧ (∀ j ≤ n + 1, rungsRung c I.lo j = r j) ∧ (∀ j < n, rungsSide c I.lo true j = l j ∧ rungsSide c I.lo false j = ε j) ∧ rungsSide c I.lo false n = μ ∧ rungsSide c I.lo true n = μ' ∧ I.s = c false i ∧ I.t = c b (n + 1) ∧
      ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / (10 ^ 33 * 2))) J ≤ min θ 2 - 1 / (10 ^ 33 * 2) := by
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanLightBlocks_instance (n := n + 1) (r := r) (α := fun j => if j = n then μ else ε j) (β := fun j => if j = n then μ' else l j) hr (fun j => by split_ifs; exacts [hμ, hε j]) (fun j => by split_ifs; exacts [hμ', hl j]) (by linarith : 1 ≤ θ)
    (a := false) (b := b) (i := i) (k := n + 1) (by omega) le_rfl fun h => by have := (Prod.ext_iff.1 h).2; dsimp only at this; omega
  have f1 : ∀ j < n, rungsSide c I.lo true j = l j ∧ rungsSide c I.lo false j = ε j := fun j hj => by
    rw [e2 j (by omega), e3 j (by omega)]; exact ⟨ite_eq_right hj.ne, ite_eq_right hj.ne⟩
  have f2 : rungsSide c I.lo false n = μ := by rw [e3 n (by omega)]; exact ite_eq_left rfl
  have f3 : rungsSide c I.lo true n = μ' := by rw [e2 n (by omega)]; exact ite_eq_left rfl
  refine ⟨I, c, H, hv, e1, f1, f2, f3, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have s1 : ∑ j ∈ Finset.range n, rungsSide c I'.lo false j = ∑ j ∈ Finset.range n, ε j := Finset.sum_congr rfl fun j hj => (f1 j (Finset.mem_range.1 hj)).2
  have s0 : 0 ≤ ∑ j ∈ Finset.range n, ε j := Finset.sum_nonneg fun j _ => (hε j).le
  have s2 : ∑ j ∈ Finset.Ico i n, rungsSide c I'.lo false j ≤ ∑ j ∈ Finset.range n, rungsSide c I'.lo false j := by
    rw [Finset.range_eq_Ico]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (Nat.zero_le _) le_rfl) fun j hj _ => by rw [(f1 j (Finset.mem_Ico.1 hj).2).2]; exact (hε j).le
  have := fanRungs_ratio_one (I := ⟨_, w, h'⟩) (K := n + 1) H (n := n) (i := i) (k := n + 1) (b := b) (κ := μ) (C := 2) hi (Nat.lt_succ_self n) le_rfl hμ (fun a => by cases a; exacts [f2.ge, hμ'.trans f3.ge]) (by
      change 1000 * ∑ j ∈ Finset.Ico i n, rungsSide c I'.lo false j ≤ μ
      linarith) (by norm_num) (by
      rw [Finset.sum_range_succ]
      change ∑ j ∈ Finset.range n, rungsSide c I'.lo false j + rungsSide c I'.lo false n ≤ _
      rw [s1, f2]; linarith) g1 g2 (h1.trans hv.ge) (hv.le.trans h2)
  rwa [hv] at this

/-- **Ladders with any set `T` of heavy gaps, and any rungs and long links between them.**  In a gap `n ∈ T` the side `false` is the shorter one.  The part of the ladder from column `q n` to the gap has very light short links, and its first column is column `0` or lies behind a long link that is at least `1 / C` times the short link of the gap.
These parts do not overlap, and the short links outside `T` are light together.  **Nothing is asked of the rungs, of the other long links, or of the number of gaps and columns.** -/
structure FanRungsGaps (K : ℕ) (c : Bool → ℕ → V) (lo : Sym2 V → ℝ) (T : Finset ℕ) (q : ℕ → ℕ) (C : ℝ) : Prop where
  lt : ∀ n ∈ T, n < K
  first : ∀ n ∈ T, q n ≤ n
  short : ∀ n ∈ T, rungsSide c lo false n ≤ rungsSide c lo true n
  long : ∀ n ∈ T, ∀ m, m + 1 = q n → rungsSide c lo false n ≤ C * rungsSide c lo true m
  light : ∀ n ∈ T, 10 ^ 28 * C * ∑ m ∈ Finset.Ico (q n) n, rungsSide c lo false m ≤ rungsSide c lo false n
  apart : ∀ n ∈ T, ∀ n' ∈ T, n < n' → n < q n'
  rest : 400 * ∑ m ∈ Finset.range K \ T, rungsSide c lo false m ≤ ∑ n ∈ T, rungsSide c lo false n

/-- **A plan for any number of heavy gaps**, from left to right. -/
theorem FanRungsGaps.plan [Fintype V] [DecidableEq V] {T : Finset ℕ} {q : ℕ → ℕ} {C : ℝ} (F : FanRungsGaps K c lo T q C) (H : RungsLadder G B K c) (hC : 1 ≤ C) (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) (hlo : ∀ a b, BranchLink G B a b → 0 < lo s(a, b)) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ K)
    {η : ℝ} (hη : η * (10 ^ 63 * C) ≤ 1) : ∃ W, ModesPlan G (ChordsOk G B lo θ) B (c false i) (c false k) (θ - η) W := by
  classical
  have C0 : 0 < C := by linarith
  have pos : ∀ a j, j < K → 0 < rungsSide c lo a j := fun a j hj => hlo _ _ (H.side a hj)
  have hT : T ⊆ Finset.range K := fun n hn => Finset.mem_range.2 (F.lt n hn)
  have hi := hik.trans hk
  set M := ∑ j ∈ Finset.range K, fanTwoGatesMin c lo j with hM
  have TM : ∑ n ∈ T, rungsSide c lo false n ≤ M := by
    rw [Finset.sum_congr rfl fun n hn => show rungsSide c lo false n = fanTwoGatesMin c lo n from (min_eq_left (F.short n hn)).symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg hT fun j hj _ => le_min (pos _ _ (Finset.mem_range.1 hj)).le (pos _ _ (Finset.mem_range.1 hj)).le
  have T0 : 0 ≤ ∑ n ∈ T, rungsSide c lo false n := Finset.sum_nonneg fun n hn => (pos _ _ (F.lt n hn)).le
  have total : ∑ j ∈ Finset.range K, rungsSide c lo false j ≤ 2 * M := by
    rw [← Finset.sum_sdiff hT]; linarith [F.rest]
  by_cases hL : 200 * ∑ j ∈ Finset.Ico i k, rungsSide c lo false j ≤ M
  · obtain ⟨l, l1, -, l3, -⟩ := fanLadders_leg H false hik hk
    obtain ⟨Q, q1, q2⟩ := fanTwoGates_gain H h1 h2 hlo l1 (by rw [l3]; exact hL)
    exact fanThroughGates_finish H h1 h2 hlo (H.node false hi) (H.node false hk) (D := 48 * C) (by linarith) (by
      have := mul_le_mul_of_nonneg_right hC (T0.trans TM)
      linarith) (modes_online_const Q) (fun _ => q1) q2 (fanGroups_small hη (by positivity) (by linarith))
  · push Not at hL
    set S := (Finset.Ico i k).filter (· ∈ T) with hS
    have mS : ∀ {n}, n ∈ S → n ∈ T ∧ i ≤ n ∧ n < k := fun hn => by
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hn
      exact ⟨a2, Finset.mem_Ico.1 a1⟩
    have big : M ≤ 400 * ∑ n ∈ S, rungsSide c lo false n := by
      have a1 := Finset.sum_filter_add_sum_filter_not (Finset.Ico i k) (· ∈ T) fun n => rungsSide c lo false n
      have a2 : ∑ n ∈ (Finset.Ico i k).filter (fun n => n ∉ T), rungsSide c lo false n ≤ ∑ m ∈ Finset.range K \ T, rungsSide c lo false m := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun j hj _ => (pos _ _ (Finset.mem_range.1 (Finset.mem_sdiff.1 hj).1)).le
        obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hn
        exact Finset.mem_sdiff.2 ⟨Finset.mem_range.2 ((Finset.mem_Ico.1 b1).2.trans_le hk), b2⟩
      linarith [F.rest]
    obtain ⟨W, w1, w2, w3⟩ := fanRungs_gain H h1 h2 hlo (a := false) (b := false) hi hk S q (fun n => rungsSide c lo false n / C) (fun n hn => by
      obtain ⟨a1, a2, a3⟩ := mS hn
      have a4 := pos false n (F.lt n a1)
      have a5 := div_le_self a4.le hC
      refine ⟨a2, a3, fun h => absurd h (by simp), F.first n a1, div_pos a4 C0, fun f => ?_, fun m hm => (div_le_iff₀' C0).2 (F.long n a1 m hm), (le_div_iff₀ C0).2 (by linarith [F.light n a1])⟩
      cases f
      exacts [a5, a5.trans (F.short n a1)]) fun n hn n' hn' h => F.apart n (mS hn).1 n' (mS hn').1 h
    refine fanThroughGates_finish H h1 h2 hlo (H.node false hi) (H.node false hk) (D := 1600 * 10 ^ 28 * C) (by linarith) ?_ w1 w2 w3 (fanGroups_small hη (by positivity) (by linarith))
    rw [← Finset.sum_div, show 1600 * 10 ^ 28 * C * ((∑ n ∈ S, rungsSide c lo false n) / C / (2 * 10 ^ 28)) = 800 * ∑ n ∈ S, rungsSide c lo false n by field_simp; ring]
    linarith

/-- **The ratio for any number of heavy gaps**: at most `min(ϑ, 2) - 1 / (10⁶³ C)`, whatever the number of the gaps and columns, the rungs and the long links between the gaps are.  For `t` to the left of `s` the ladder is read from its other end (`RungsLadder.turn`). -/
theorem fanRungs_ratio {I : Instance} {c : Bool → ℕ → Fin I.known.n} {T : Finset ℕ} {q : ℕ → ℕ} {C : ℝ} (H : RungsLadder I.known.G Finset.univ K c) (F : FanRungsGaps K c I.known.lo T q C) (hC : 1 ≤ C) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ K)
    (hs : I.known.s = c false i) (ht : I.known.t = c false k) (h1 : 5 / 3 ≤ I.known.vartheta) (h2 : I.known.vartheta ≤ 2) : ratio (fanLaddersRule (1 / (10 ^ 63 * C))) I ≤ min I.known.vartheta 2 - 1 / (10 ^ 63 * C) := by
  refine fanManyGates_rule h2 ?_ ?_
  · rw [div_lt_one (by positivity)]; linarith
  · rw [hs, ht]
    exact F.plan H hC h1 h2 (fun a b hab => I.known.lo_pos _ hab.1) hik hk (by rw [one_div, inv_mul_cancel₀ (by positivity)])

/-- **The instances of item (2)**: `N + 1` blocks of `m + 1` columns each and `N ≥ 1` heavy gaps `μ` between them.  **Any** rungs `r j`, **any** long links `l j` in the blocks, short links `ε j ≤ l j` in the blocks, each at most `μ / (10²⁸ (m + 1))`.
The ratio is at most `min(ϑ, 2) - 10⁻⁶³`, whatever `N`, `m`, the rungs and the long links are. -/
theorem fanRungs_example_many {N m : ℕ} (hN : 0 < N) {r l ε : ℕ → ℝ} {μ : ℝ} (hr : ∀ j, 0 < r j) (hε : ∀ j, 0 < ε j) (hl : ∀ j, ε j ≤ l j) (hμ : 0 < μ) (a2 : ∀ j, 10 ^ 28 * ((m + 1 : ℕ) : ℝ) * ε j ≤ μ)
    {θ : ℝ} (h1 : 5 / 3 ≤ θ) (h2 : θ ≤ 2) {i k : ℕ} (hik : i < k) (hk : k ≤ N * (m + 1) + m) :
    ∃ I : Known, ∃ c : Bool → ℕ → Fin I.n, RungsLadder I.G Finset.univ (N * (m + 1) + m) c ∧ I.vartheta = θ ∧ (∀ j ≤ N * (m + 1) + m, rungsRung c I.lo j = r j) ∧
      (∀ j < N * (m + 1) + m, (j + 1) % (m + 1) ≠ 0 → rungsSide c I.lo true j = l j ∧ rungsSide c I.lo false j = ε j) ∧ (∀ j < N * (m + 1) + m, (j + 1) % (m + 1) = 0 → ∀ a, rungsSide c I.lo a j = μ) ∧ I.s = c false i ∧ I.t = c false k ∧
      ∀ J : Instance, J.known = I → ratio (fanLaddersRule (1 / (10 ^ 63 * 1))) J ≤ min θ 2 - 1 / (10 ^ 63 * 1) := by
  obtain ⟨I, c, H, hv, e1, e2, e3, g1, g2⟩ := fanLightBlocks_instance (n := N * (m + 1) + m) (r := r) (α := fun j => if (j + 1) % (m + 1) = 0 then μ else ε j) (β := fun j => if (j + 1) % (m + 1) = 0 then μ else l j) hr (fun j => by split_ifs; exacts [hμ, hε j]) (fun j => by split_ifs; exacts [le_rfl, hl j])
    (by linarith : 1 ≤ θ) (a := false) (b := false) (i := i) (k := k) (hik.le.trans hk) hk fun h => hik.ne (Prod.ext_iff.1 h).2
  have f1 : ∀ j < N * (m + 1) + m, (j + 1) % (m + 1) ≠ 0 → rungsSide c I.lo true j = l j ∧ rungsSide c I.lo false j = ε j := fun j hj h => by
    rw [e2 _ hj, e3 _ hj]; exact ⟨ite_eq_right h, ite_eq_right h⟩
  have f2 : ∀ j < N * (m + 1) + m, (j + 1) % (m + 1) = 0 → ∀ a, rungsSide c I.lo a j = μ := fun j hj h a => by
    cases a
    · rw [e3 _ hj]; exact ite_eq_left h
    · rw [e2 _ hj]; exact ite_eq_left h
  -- the heavy gaps
  set T := (Finset.range N).image fun b => b * (m + 1) + m with hT
  have tT : ∀ {n}, n ∈ T ↔ n < N * (m + 1) + m ∧ (n + 1) % (m + 1) = 0 := fun {n} => by
    rw [hT, Finset.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      have := Nat.mul_le_mul_right (m + 1) (Finset.mem_range.1 hb)
      rw [Nat.succ_mul] at this
      exact ⟨by omega, by rw [show b * (m + 1) + m + 1 = (b + 1) * (m + 1) by ring]; exact Nat.mul_mod_left _ _⟩
    · rintro ⟨h3, h4⟩
      obtain ⟨b, hb⟩ := Nat.dvd_of_mod_eq_zero h4
      rw [Nat.mul_comm] at hb
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by rcases b with _ | b; exacts [absurd (hb.trans (Nat.zero_mul _)) (Nat.succ_ne_zero _), rfl]⟩
      rw [Nat.succ_mul] at hb
      refine ⟨b, Finset.mem_range.2 ?_, by omega⟩
      by_contra h'
      have := Nat.mul_le_mul_right (m + 1) (not_lt.1 h')
      omega
  have cT : T.card = N := by
    rw [hT, Finset.card_image_of_injective _ fun x y h => ?_, Finset.card_range]
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) (Nat.add_right_cancel h)
  have near : ∀ {n j}, (n + 1) % (m + 1) = 0 → n - m ≤ j → j < n → (j + 1) % (m + 1) ≠ 0 := fun {n j} h3 h4 h5 h6 => by
    have h7 : (m + 1) ∣ n - j := by
      have := Nat.dvd_sub (Nat.dvd_of_mod_eq_zero h3) (Nat.dvd_of_mod_eq_zero h6)
      rwa [Nat.add_sub_add_right] at this
    have := Nat.le_of_dvd (by omega) h7
    omega
  have mn : ∀ {n}, (n + 1) % (m + 1) = 0 → m ≤ n := fun {n} h => by have := Nat.le_of_dvd (Nat.succ_pos n) (Nat.dvd_of_mod_eq_zero h); omega
  have m0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have εb : ∀ j, ε j ≤ μ / (10 ^ 28 * ((m + 1 : ℕ) : ℝ)) := fun j => (le_div_iff₀' (by positivity)).2 (a2 j)
  have F : FanRungsGaps (N * (m + 1) + m) c I.lo T (fun n => n - m) 1 :=
    { lt := fun n hn => (tT.1 hn).1
      first := fun n _ => Nat.sub_le _ _
      short := fun n hn => by rw [f2 n (tT.1 hn).1 (tT.1 hn).2, f2 n (tT.1 hn).1 (tT.1 hn).2]
      long := fun n hn m' hm' => by
        obtain ⟨h3, h4⟩ := tT.1 hn
        have h5 := mn h4
        have h6 : (m' + 1) % (m + 1) = 0 := by
          have : n + 1 = (m' + 1) + (m + 1) := by omega
          rwa [this, Nat.add_mod_right] at h4
        rw [f2 n h3 h4, f2 m' (by omega) h6, one_mul]
      light := fun n hn => by
        obtain ⟨h3, h4⟩ := tT.1 hn
        have h5 := Finset.sum_le_card_nsmul (Finset.Ico (n - m) n) (fun j => rungsSide c I.lo false j) (μ / (10 ^ 28 * ((m + 1 : ℕ) : ℝ))) fun j hj => by
          obtain ⟨j1, j2⟩ := Finset.mem_Ico.1 hj
          rw [(f1 j (j2.trans h3) (near h4 j1 j2)).2]; exact εb j
        rw [Nat.card_Ico, nsmul_eq_mul] at h5
        have h6 := mul_le_mul_of_nonneg_right (show ((n - (n - m) : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : n - (n - m) ≤ m + 1)) (show 0 ≤ μ / (10 ^ 28 * ((m + 1 : ℕ) : ℝ)) by positivity)
        rw [show ((m + 1 : ℕ) : ℝ) * (μ / (10 ^ 28 * ((m + 1 : ℕ) : ℝ))) = μ / 10 ^ 28 by field_simp] at h6
        rw [f2 n h3 h4]
        linarith
      apart := fun n hn n' hn' h => by
        by_contra h'
        exact near (tT.1 hn').2 (not_lt.1 h') h (tT.1 hn).2
      rest := by
        have h5 := Finset.sum_le_card_nsmul (Finset.range (N * (m + 1) + m) \ T) (fun j => rungsSide c I.lo false j) (μ / (10 ^ 28 * ((m + 1 : ℕ) : ℝ))) fun j hj => by
          obtain ⟨j1, j2⟩ := Finset.mem_sdiff.1 hj
          have j1 := Finset.mem_range.1 j1
          rw [(f1 j j1 fun h => j2 (tT.2 ⟨j1, h⟩)).2]; exact εb j
        have h7 : (Finset.range (N * (m + 1) + m) \ T).card ≤ 2 * N * (m + 1) := (Finset.card_le_card Finset.sdiff_subset).trans (by
          rw [Finset.card_range]
          have := Nat.mul_le_mul_right (m + 1) hN
          rw [Nat.mul_assoc]; omega)
        have h6 := mul_le_mul_of_nonneg_right (show ((Finset.range (N * (m + 1) + m) \ T).card : ℝ) ≤ 2 * N * ((m + 1 : ℕ) : ℝ) by exact_mod_cast h7) (show 0 ≤ μ / (10 ^ 28 * ((m + 1 : ℕ) : ℝ)) by positivity)
        rw [show 2 * (N : ℝ) * ((m + 1 : ℕ) : ℝ) * (μ / (10 ^ 28 * ((m + 1 : ℕ) : ℝ))) = 2 * (N * μ) / 10 ^ 28 by field_simp] at h6
        rw [nsmul_eq_mul] at h5
        rw [Finset.sum_congr rfl fun n hn => f2 n (tT.1 hn).1 (tT.1 hn).2 false, Finset.sum_const, cT, nsmul_eq_mul]
        have : 0 ≤ (N : ℝ) * μ := by positivity
        linarith }
  refine ⟨I, c, H, hv, e1, f1, f2, g1, g2, fun J hJ => ?_⟩
  obtain ⟨I', w, h'⟩ := J
  subst hJ
  have := fanRungs_ratio (I := ⟨_, w, h'⟩) H F le_rfl hik.le hk g1 g2 (h1.trans hv.ge) (hv.le.trans h2)
  rwa [hv] at this

end Ratio

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesFanRungs
