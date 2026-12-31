module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesMixedCuts

@[expose] public section

/-!
# Online exploration, variant `estimates`: ratio `2 - 1/10000` at `ϑ = 2` on nested rows whose cuts have different lower ends and whose parts have any weight

Hub task #7556 (continues #7553, `EstimatesMixedCuts`), on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio below `min(ϑ, 2)`
([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is Definition 2, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251`.  What is shown is that more families of graphs cannot prove it at `ϑ = 2`.

## Results

1. **Parts of any weight, also of middle weight** (`middleRule_nested`, `middleParts_levels`), for the factor `lam = 26/25`.  Nested rows of any depth and any lengths: the lower ends in cut `i` lie anywhere in
   `[ω i, 26/25 ω i]`, the upper ends are at most `52/25 ω i`, and different cuts of a row may have different `ω i`.  `EstimatesGrowth.growthRule` has ratio at most `2 - 1/10000` for **all** true weights.
   **There is no condition on the weight of a part against the cuts beside it.**  The one condition between levels is that a cut starts at `9/5` of the numbers `ω` of the outermost cuts of the parts beside it,
   or above (`MiddleLayout.cap`, `MiddleLayout.heavy`).
   `middleParts_equal` is the case in which the outermost cuts of a part weigh exactly as much as the next cut; `EstimatesMixedCuts.mixedCuts_levels` does not apply to it, since `middleParts_new` refutes the numeric condition `MixedSteps` for `lam = 26/25` and `o n = 2 ^ (n + 1)` (it says nothing about membership in `MixedNested`).
2. **No family of trees of such blocks proves row E2 at `ϑ = 2`** (`middleParts_no_family`).  `MiddleTree` contains all instances of `EstimatesMixedCuts.mixedCuts_no_family` (`middle_tree_of_mixed`), and one tree
   may contain blocks of both kinds.

**The factor `3/2`, which the brief names first, is not reached.**  For parts of middle weight the factor here is `26/25`.

## Why it works

`EstimatesMixedCuts` keeps a gain of `49 W / 5000` on a walk through a part of weight `W`.  This cannot pay for a cut in which the least link is at the port of entry and all links at the other port are dear, which
loses up to `2 (lam - 1) ω = 2/25 ω`.  Here the gain is not a small constant times `W`, but **two thirds of what a round trip through the part costs too much**.
* Every part has one number `L ≥ 0`.  A round trip costs at most `2 Z - A / 5000 + L`, and a walk from port to port at most `2 Z - A / 5000 - 2/3 L` (`middleW`).
* *One cut* (`middle_step_loop`, `middle_step_walk`).  The robot sees the least link `x` at the port of entry.  If `9 x ≤ 306/25 ω - 5 L`, it makes the round trip and takes `x`.  Otherwise it goes through the part, and
  the reserve `2/3 L` pays for a dear link.  A part with small `L` gains on the round trip, one with large `L` on the walk, and in between one of the two is good enough.  So each cut leaves `63/100 ω - 4/9 L`.
* *There and back* (`middle_turn`): `189/200 ω` for each cut, less the reserves of the parts, each of which is walked through once.  The robot leaves out a part on the way there if a link at the port of
  entry is at most `149/100 ω`.  It keeps two estimates for the way back, `EA` from the port of entry and `EB` from the other port, and the potential `3/5 EA + 2/5 EB`.
* So the row has `L' = max 0 (189/200 ∑ ω - 2/3 ∑ L)` (`middleLoop`), and by the two bounds its walk has the reserve `2/3 L'`.  Nothing is lost from level to level.

*Offline* the bound is `MixedLayout.off`, unchanged.  **The bound asked for in the brief, which counts the extra walk that two cheap links at one port force, is not given**; for `lam = 26/25` it is not needed.

*Why this stops below `3/2`.*  The two conditions on the reserve `κ L` and the round trip `Λ ω` in this accounting are `κ Λ ≤ 2/3 (2 - lam)` and `κ (2 lam - 1 - Λ) ≥ 2 (lam - 1)`.  In our computations the least `Λ` for the
potentials tried is about `0.93` at `lam = 1.05` and `0.95` at `1.07`, and the two conditions exclude each other from about `lam = 1.06` on.  This is a limit of the method, not a lower bound for strategies.

## First step: the smallest games, by program

One level with `k` components `p - m - q` (two inner links in `[g, 2 g]`, so of weight `W = 2 g`) and cuts with lower ends `1` for the links between the ports `p` (also at `s` and `t`), and `lam` for all others; so both
cheap links of a component are at its port `p`.  Every true weight is the lower or the upper end of its interval, so the numbers are lower bounds for the values of the games; bisection in `8` steps.
This is a computation, not a Lean proof, and no theorem uses it.

| components, `W` | `lam = 1` | `1.04` | `1.25` | `1.5` |
|---|---|---|---|---|
| 2, `W = 0.5` | 1.400 | 1.377 | 1.271 | 1.166 |
| 2, `W = 1` | 1.400 | 1.377 | 1.334 | 1.307 |
| 2, `W = 2` | 1.287 | 1.283 | 1.268 | 1.248 |
| 3, `W = 1` | 1.428 | 1.404 | not computed | 1.350 |

So in these games two cheap links at one port make the value **smaller**: the offline walk pays for the extra way through the part.  Other patterns of cheap links were not computed for middle weight.

## Status

| source | Lean | status |
|---|---|---|
| (none) one cut, forward | `middle_step_loop`, `middle_step_walk` | PROVED (hypotheses: the intervals, the threshold, a cut counts its least link or at least `9/5 ω`) |
| (none) one cut, there and back | `middle_skip`, `middle_visit` | PROVED (the same kind of hypotheses, threshold `149/100 ω`) |
| (none) a row of parts of any weight, online | `middle_onward`, `middle_turn`, `middle_join` | PROVED (hypotheses: `MiddleRow`, that is links, intervals and plans for the parts; `9/5 ω i ≤ H`) |
| (none) the same, offline | `MiddleLayout.mixed` with `MixedLayout.off` | PROVED (hypothesis: `MiddleLayout`; `off` also needs the same bound for the parts) |
| (none) both halves for nested rows | `MiddlePart.main`, `MiddleChain.plan` | PROVED (hypothesis: `MiddlePart`; for the plan also lower ends `≥ 0`) |
| (none) ratio at most `2 - 1/10000` on nested rows with parts of any weight | `middleRule_nested` | PROVED (hypothesis: `MiddleNested`) |
| (none) the same on trees of blocks | `middleRule_tree` | PROVED (hypotheses: a layout `BranchTree` whose blocks are `MiddleBlock`) |
| (none) item (1) for the factor `26/25`; the instances exist, with `ϑ = 2` and at least `n + 2` nodes | `middleParts_levels` | PROVED (hypotheses: `k ≥ 1`, `o 0 ≥ 9/5`, `o (n + 1) ≥ 9/5 o n`, `MixedLevels` with `lam = 26/25`) |
| (none) parts that weigh as much as the next cut | `middleParts_equal`, `middleParts_new` | PROVED (hypothesis of the first: `MixedLevels` with `k = 1`, `o n = 2 ^ (n + 1)`; the second has none) |
| (none) such levels exist at every depth, with lower ends `o n` and `26/25 o n` in one cut | `EstimatesMixedCuts.mixedLevels_differ` | PROVED there |
| (none) item (3): no family of these instances proves row E2 at `ϑ = 2` | `middleParts_no_family` | PROVED (no hypothesis but the lower bound itself) |
| (none) item (1) for the factor `3/2` | none | NOT STATED |
| (none) item (2): cuts with missing links between parts that are not single nodes | none | NOT STATED |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* Parts of middle weight beside cuts whose lower ends differ by more than the factor `26/25`.  An offline bound that counts the extra walk through a part.
* Cuts that start below `9/5` of the numbers `ω` beside them, with parts of middle weight.  Rows of this file that contain parts of `EstimatesMixedCuts` or `EstimatesFirstLinks` (only trees may mix them).
* Cuts with missing links (not attempted).  `s` or `t` inside a part.
* `ϑ > 2`.  For `ϑ < 2 - 1/10000` the bound says nothing new.  The best ratio on these instances.  Other graphs.  Randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.EstimatesMiddleParts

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

/-! ## One cut: the inequalities -/

/-- **One cut after a round trip** (excess `L`) through the part before it.  `x` is the least link seen at the port of entry, `z` the least link of the cut, `y` what the cut counts. -/
theorem middle_step_loop {o L x y : ℝ} (h0 : 0 < o) (hx : 9 * x ≤ (12 + 6/25) * o - 5 * L) (x0 : o ≤ x) (y0 : o ≤ y) :
    L + x ≤ 2 * y - o / 5000 - (63/100 * o - 4/9 * L) ∧ L + x ≤ 2 * y - o / 5000 := by
  constructor <;> linarith
/-- **One cut after a walk** through the part before it; `f` is the least link at the other port.  The walk has the reserve `2/3 L`. -/
theorem middle_step_walk {o L x f z y : ℝ} (h0 : 0 < o) (hL : 0 ≤ L) (hx : (12 + 6/25) * o - 5 * L < 9 * x) (x0 : o ≤ x) (f0 : o ≤ f) (f1 : f ≤ 52 / 25 * o) (hz : x ≤ z ∨ f ≤ z) (hy : y = z ∨ 9 / 5 * o ≤ y) :
    f - 2/3 * L ≤ 2 * y - o / 5000 - (63/100 * o - 4/9 * L) ∧ f - 2/3 * L ≤ 2 * y - o / 5000 := by
  rcases hy with rfl | hy
  · rcases hz with h | h <;> constructor <;> linarith
  · constructor <;> linarith
/-- The estimate for the way back from the port `b'`, whose link to the other port of a part that was left out is still hidden. -/
noncomputable def middleGuess (o A B x x' h : ℝ) : ℝ := max (min (x' + B) (o + A)) (min (x' + B) (52 / 25 * o + A) - 2 * (min (min x h) (9 / 5 * o) - o))
/-- **There and back over one cut, when the part before it is left out on the way there.**  `x`, `x'` are the links seen at the port of entry, `h` the link seen after the crossing, `k` the hidden one;
`A`, `B` are the estimates for the way back from the two ports. -/
theorem middle_skip {o A B x x' h k z y : ℝ} (h0 : 0 < o) (x1 : x ≤ 149 / 100 * o) (x2 : x' ≤ 52 / 25 * o) (a0 : o ≤ h) (a1 : h ≤ 52 / 25 * o) (k0 : o ≤ k) (k1 : k ≤ 52 / 25 * o)
    (hz : x ≤ z ∨ z = h ∨ z = k) (z0 : o ≤ z) (hy : y = z ∨ 9 / 5 * o ≤ y) :
    x + (3/5 * min (x + B) (h + A) + 2/5 * middleGuess o A B x x' h) ≤ 3 / 5 * A + 2 / 5 * B + 2 * y + 4724/5000 * o ∧
    x + (3/5 * min (x + B) (h + A) + 2/5 * middleGuess o A B x x' h) + (min (x' + B) (k + A) - middleGuess o A B x x' h) ≤ 3 / 5 * A + 2 / 5 * B + 2 * y + 4724/5000 * o := by
  have e1 := min_le_left (x + B) (h + A)
  have e2 := min_le_right (x + B) (h + A)
  have key : x + (3/5 * min (x + B) (h + A) + 2/5 * middleGuess o A B x x' h) ≤ 3 / 5 * A + 2 / 5 * B + 2 * o + 4724/5000 * o := by
    unfold middleGuess
    rcases max_cases (min (x' + B) (o + A)) (min (x' + B) (52 / 25 * o + A) - 2 * (min (min x h) (9 / 5 * o) - o)) with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3]
    · have := min_le_left (x' + B) (o + A)
      have := min_le_right (x' + B) (o + A)
      linarith
    · have := min_le_left (x' + B) (52 / 25 * o + A)
      have := min_le_right (x' + B) (52 / 25 * o + A)
      rcases min_choice (min x h) (9 / 5 * o) with e | e <;> rw [e]
      · rcases min_choice x h with e | e <;> rw [e] <;> linarith
      · linarith
  have y0 : o ≤ y := by rcases hy with rfl | h <;> linarith
  refine ⟨by linarith, ?_⟩
  have g1 : min (x' + B) (o + A) ≤ middleGuess o A B x x' h := le_max_left _ _
  have g2 : min (x' + B) (52 / 25 * o + A) - 2 * (min (min x h) (9 / 5 * o) - o) ≤ middleGuess o A B x x' h := le_max_right _ _
  have m1 := (min_le_left (min x h) (9 / 5 * o)).trans (min_le_left _ _)
  have m2 := (min_le_left (min x h) (9 / 5 * o)).trans (min_le_right _ _)
  have m3 := min_le_right (min x h) (9 / 5 * o)
  have m4 : min (x' + B) (k + A) ≤ min (x' + B) (52 / 25 * o + A) := min_le_min_left _ (by linarith)
  have m5 : min (x' + B) (k + A) ≤ min (x' + B) (o + A) + (k - o) := by
    rcases min_choice (x' + B) (o + A) with e | e <;> rw [e]
    · linarith [min_le_left (x' + B) (k + A)]
    · linarith [min_le_right (x' + B) (k + A)]
  rcases hy with rfl | hy
  · rcases hz with h | rfl | rfl <;> linarith
  · linarith
/-- **There and back over one cut, when the part before it is visited on the way there.** -/
theorem middle_visit {o A B x x' f f' z y : ℝ} (h0 : 0 < o) (x0 : 149/100 * o ≤ x) (hxx : x ≤ x') (x2 : x' ≤ 52 / 25 * o) (f0 : o ≤ f) (hf : f ≤ f') (f2 : f' ≤ 52 / 25 * o)
    (hz : x ≤ z ∨ f ≤ z) (hy : y = z ∨ 9 / 5 * o ≤ y) :
    f + (3/5 * min (f + B) (x + A) + 2/5 * min (f' + B) (x' + A)) ≤ 3 / 5 * A + 2 / 5 * B + 2 * y + 4724/5000 * o ∧
    f + (3/5 * min (f + B) (x' + A) + 2/5 * min (f' + B) (x + A)) ≤ 3 / 5 * A + 2 / 5 * B + 2 * y + 4724/5000 * o := by
  have e1 := min_le_left (f + B) (x + A)
  have e2 := min_le_right (f + B) (x + A)
  have e3 := min_le_left (f' + B) (x' + A)
  have e4 := min_le_right (f' + B) (x' + A)
  have e5 := min_le_left (f + B) (x' + A)
  have e6 := min_le_right (f + B) (x' + A)
  have e7 := min_le_left (f' + B) (x + A)
  have e8 := min_le_right (f' + B) (x + A)
  rcases hy with rfl | hy
  · rcases hz with h | h <;> constructor <;> linarith
  · constructor <;> linarith

/-! ## Rows whose parts have any weight, online -/

section Online

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {B : Finset V} {lo hi : Sym2 V → ℝ}
  {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {ω : ℕ → ℝ} {H : ℝ} {i : ℕ} {a a' b b' c : V} {w : Sym2 V → ℝ}
  {Kn : (Sym2 V → ℝ) → Prop} {U : Finset V} {C : (Sym2 V → ℝ) → ℝ}

/-- **The reserve.**  The number `W` of `growthThru` for a part with round trip excess `L`, chosen so that a walk through the part costs at most `2 Z - A / 5000 - 2/3 L`. -/
noncomputable def middleW (L : ℝ) : ℝ := 10000 / 147 * L

/-- With this reserve every part is light or long against every cut, so `MixedRow` applies without a condition on the weights of the parts. -/
theorem middle_side {o H L : ℝ} (h0 : 0 < o) (hH : 9 / 5 * o ≤ H) : MixedSide (26 / 25) o H (middleW L) L := by
  unfold MixedSide middleW
  rcases le_total L (189 / 200 * o) with h | h
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

/-- What a round trip through a row costs more than `2 Z - A / 5000`: `189/200` of the cuts, less the reserves of the parts, and at least `0`. -/
noncomputable def middleLoop (N : ℕ) (L ω : ℕ → ℝ) : ℝ := max 0 (189 / 200 * ∑ j ∈ Finset.range N, ω j - 2 / 3 * ∑ j ∈ Finset.range (N + 1), L j)

/-- A row in which every cut has lower ends in `[ω, 26/25 ω]`. -/
abbrev MiddleRow (G : SimpleGraph V) (B : Finset V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (A L : ℕ → ℝ)
    (Z : ℕ → (Sym2 V → ℝ) → ℝ) (ω : ℕ → ℝ) (H : ℝ) : Prop :=
  MixedRow G B lo hi N S p q A (fun i => middleW (L i)) L Z ω (fun _ => 26 / 25) H

omit [DecidableEq V] in
theorem middle_spec (R : MiddleRow G B lo hi N S p q A L Z ω H) (hC : ∀ i < N, 9 / 5 * ω i ≤ H) (hi' : i < N) (hw : GrowthOk G B lo hi w) :
    ω i ≤ growthCut p q i w ∧ ω i ≤ firstCut (mixedCap H ω i) p q i w ∧
      (firstCut (mixedCap H ω i) p q i w = growthCut p q i w ∨ 9 / 5 * ω i ≤ firstCut (mixedCap H ω i) p q i w) := by
  obtain ⟨h1, h2, h3⟩ := R.spec hi' hw
  have := R.pos i hi'
  exact ⟨h1, h2, h3.imp id fun h => h.elim (fun h => (hC i hi').trans h.ge) fun h => by rw [h]; linarith⟩

omit [DecidableEq V] in
theorem middle_range (R : MiddleRow G B lo hi N S p q A L Z ω H) (hi' : i < N) (hw : GrowthOk G B lo hi w) {x y : V} (hx : x = p i ∨ x = q i)
    (hy : y = p (i + 1) ∨ y = q (i + 1)) : ω i ≤ w s(x, y) ∧ w s(x, y) ≤ 52 / 25 * ω i := by
  obtain ⟨h1, h2⟩ := R.range hi' hw hx hy
  exact ⟨h1, by linarith⟩

/-- **From end to end.**  At the port of entry the robot sees the least link `x` there.  If `9 x ≤ 306/25 ω - 5 L` it makes a round trip through the part and takes that link; otherwise it goes through the
part and takes the least link at the other port.  `θ = 1` is used if the row keeps a reserve, `θ = 0` if it keeps none. -/
theorem middle_onward (R : MiddleRow G B lo hi N S p q A L Z ω H) (hC : ∀ i < N, 9 / 5 * ω i ≤ H) {θ : ℝ} (hθ : θ = 0 ∨ θ = 1) : ∀ d i, i + d = N → ∀ a a', GrowthPair p q i a a' →
    GrowthPlan G B (GrowthOk G B lo hi) a (p N) ((Finset.Icc i N).biUnion S) fun w =>
      ∑ j ∈ Finset.Ico i N, (2 * Z j w + 2 * firstCut (mixedCap H ω j) p q j w - A j / 5000 - ω j / 5000 - θ * (63 / 100 * ω j - 4 / 9 * L j)) + (2 * Z N w - A N / 5000 + θ * (4 / 9 * L N))
  | 0, i, hd, a, a', h => by
    obtain rfl : i = N := by omega
    obtain ⟨rfl, rfl⟩ := R.pair_last h
    refine (R.walk le_rfl h).mono (fun _ h => h) (by simp) fun w _ => ?_
    have := (R.run i le_rfl).posL
    simp only [growthThru, middleW, Finset.Ico_self, Finset.sum_empty]
    rcases hθ with rfl | rfl <;> linarith
  | d + 1, i, hd, a, a', h => by
    have hN : i < N := by omega
    have l0 := (R.run i hN.le).posL
    have o0 := R.pos i hN
    refine growth_look (R.mem hN.le h.left) fun ν => ?_
    obtain ⟨b, b', hb, hbb⟩ := growth_pick p q (i + 1) a ν
    by_cases hc : 9 * ν s(a, b) ≤ (12 + 6 / 25) * ω i - 5 * L i
    · refine ((R.round hN.le h).mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := (Finset.Icc (i + 1) N).biUnion S) (fun _ => ?_) fun v hv => growth_cover hN S hv
      refine growth_cross (R.link hN h.left hb.left) fun _ => ?_
      refine (middle_onward R hC hθ d (i + 1) (by omega) b b' hb).mono (fun _ h => h.1.1.1) subset_rfl fun w hw => ?_
      obtain ⟨⟨⟨hw, hν⟩, -⟩, -⟩ := hw
      rw [Finset.sum_eq_sum_Ico_succ_bot hN]
      rw [← hν s(a, b) (Sym2.mem_mk_left a b)] at hc
      obtain ⟨-, y0, -⟩ := middle_spec R hC hN hw
      obtain ⟨k1, k2⟩ := middle_step_loop o0 hc (middle_range R hN hw h.left hb.left).1 y0
      rcases hθ with rfl | rfl <;> linarith
    · refine ((R.walk hN.le h).mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := (Finset.Icc (i + 1) N).biUnion S) (fun ν' => ?_) fun v hv => growth_cover hN S hv
      obtain ⟨e, e', he, hee⟩ := growth_pick p q (i + 1) a' ν'
      refine growth_cross (R.link hN h.right he.left) fun _ => ?_
      refine (middle_onward R hC hθ d (i + 1) (by omega) e e' he).mono (fun _ h => h.1.1.1) subset_rfl fun w hw => ?_
      obtain ⟨⟨⟨hw, hν⟩, hν'⟩, -⟩ := hw
      rw [Finset.sum_eq_sum_Ico_succ_bot hN]
      rw [← hν' _ (Sym2.mem_mk_left a' e), ← hν' _ (Sym2.mem_mk_left a' e')] at hee
      rw [← hν _ (Sym2.mem_mk_left a b), ← hν _ (Sym2.mem_mk_left a b')] at hbb
      rw [← hν _ (Sym2.mem_mk_left a b)] at hc
      obtain ⟨-, y0, hy⟩ := middle_spec R hC hN hw
      have hz : w s(a, b) ≤ growthCut p q i w ∨ w s(a', e) ≤ growthCut p q i w := by
        rcases growthCut_cases h hb w with h1 | h1 | h1 | h1
        · exact Or.inl h1.ge
        · exact Or.inl (h1 ▸ hbb)
        all_goals
          right; rw [h1]
          rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact le_rfl | exact hee
      have f := middle_range R hN hw h.right he.left
      obtain ⟨k1, k2⟩ := middle_step_walk o0 l0 (not_le.1 hc) (middle_range R hN hw h.left hb.left).1 f.1 f.2 hz hy
      simp only [growthThru, middleW]
      rcases hθ with rfl | rfl <;> linarith

/-! ### Round trips -/

/-- **The way back so far**: plans to `e` from both ports of the part where the robot stands, with the estimates `EA` (port `a`, where it came in) and `EB`, a common error `Q`, and the budget `T`.
The potential is `3/5 EA + 2/5 EB`. -/
def MiddlePast (G : SimpleGraph V) (B : Finset V) (Kn : (Sym2 V → ℝ) → Prop) (a a' e : V) (U : Finset V) (T : (Sym2 V → ℝ) → ℝ) (EA EB : ℝ) : Prop :=
  ∃ Q : (Sym2 V → ℝ) → ℝ, GrowthPlan G B Kn a e U (fun w => EA + Q w) ∧ GrowthPlan G B Kn a' e U (fun w => EB + Q w) ∧ ∀ w, Kn w → Q w + (3 / 5 * EA + 2 / 5 * EB) ≤ T w

omit [DecidableEq V] in
theorem MiddlePast.home {e : V} {T : (Sym2 V → ℝ) → ℝ} {EA EB : ℝ} (P : MiddlePast G B Kn a a e U T EA EB) : GrowthPlan G B Kn a e U T := by
  obtain ⟨Q, p1, p2, h⟩ := P
  rcases le_total EA EB with h1 | h1
  · exact p1.mono (fun _ h => h) subset_rfl fun w hw => by linarith [h w hw]
  · exact p2.mono (fun _ h => h) subset_rfl fun w hw => by linarith [h w hw]

omit [DecidableEq V] in
/-- The better of two plans. -/
theorem middle_better {x y : ℝ} {Q : (Sym2 V → ℝ) → ℝ} (h1 : GrowthPlan G B Kn a c U fun w => x + Q w) (h2 : GrowthPlan G B Kn a c U fun w => y + Q w) :
    GrowthPlan G B Kn a c U fun w => min x y + Q w := by
  rcases min_choice x y with e | e <;> rw [e]
  exacts [h1, h2]

/-- Back over one link, then through the part that was left out. -/
theorem middle_via (R : MiddleRow G B lo hi N S p q A L Z ω H) (hN : i < N) (h : GrowthPair p q i a a') (hb : b = p (i + 1) ∨ b = q (i + 1))
    (hK : ∀ w, Kn w → GrowthOk G B lo hi w) (P : GrowthPlan G B Kn a' c U C) :
    GrowthPlan G B Kn b c (U ∪ S i) fun w => w s(a, b) + growthThru (A i) (middleW (L i)) (Z i) w + C w := by
  refine growth_cross (R.link hN h.left hb).symm fun _ => ?_
  refine ((R.walk hN.le h).mono (fun _ h => hK _ h.1) subset_rfl fun _ _ => le_rfl).seq (U₂ := U) (fun _ => ?_) fun v hv => (Finset.mem_union.1 hv).symm
  refine P.mono (fun _ h => h.1.1) subset_rfl fun w _ => ?_
  rw [Sym2.eq_swap (a := b)]; linarith

omit [DecidableEq V] in
/-- Back over one link. -/
theorem middle_over (R : MiddleRow G B lo hi N S p q A L Z ω H) (hN : i < N) (h : a = p i ∨ a = q i) (hb : b = p (i + 1) ∨ b = q (i + 1))
    (P : GrowthPlan G B Kn a c U C) : GrowthPlan G B Kn b c U fun w => w s(a, b) + C w := by
  refine growth_cross (R.link hN h hb).symm fun _ => ?_
  refine P.mono (fun _ h => h.1) subset_rfl fun w _ => ?_
  rw [Sym2.eq_swap (a := b)]; linarith

/-- **Forward and back.**  On the way there the robot leaves out a part if a link at the port of entry is at most `149/100 ω`; otherwise it goes through the part. -/
theorem middle_turn (R : MiddleRow G B lo hi N S p q A L Z ω H) (hC : ∀ i < N, 9 / 5 * ω i ≤ H) : ∀ d i, i + d = N → ∀ a a', GrowthPair p q i a a' →
    ∀ (Kn : (Sym2 V → ℝ) → Prop) (ν : Sym2 V → ℝ), (∀ w, Kn w → GrowthOk G B lo hi w ∧ ∀ e, a ∈ e → w e = ν e) →
    ∀ (U : Finset V) (T : (Sym2 V → ℝ) → ℝ) (EA EB : ℝ), MiddlePast G B Kn a a' c U T EA EB →
    GrowthPlan G B Kn a c (U ∪ (Finset.Icc i N).biUnion S) fun w =>
      T w + ∑ j ∈ Finset.Ico i N, (growthThru (A j) (middleW (L j)) (Z j) w + 2 * firstCut (mixedCap H ω j) p q j w + 4724 / 5000 * ω j) + growthThru (A N) (middleW (L N)) (Z N) w
  | 0, i, hd, a, a', h, Kn, ν, hK, U, T, EA, EB, P => by
    obtain rfl : i = N := by omega
    obtain ⟨rfl, rfl⟩ := R.pair_last h
    refine ((R.walk le_rfl h).mono (fun w hw => (hK w hw).1) subset_rfl fun _ _ => le_rfl).seq (U₂ := U) (fun _ => ?_) fun v hv => by simpa [or_comm] using hv
    refine P.home.mono (fun _ h => h.1) subset_rfl fun w _ => ?_
    simp
  | d + 1, i, hd, a, a', h, Kn, ν, hK, U, T, EA, EB, P => by
    have hN : i < N := by omega
    have o0 := R.pos i hN
    obtain ⟨Q, p1, p2, hQ⟩ := P
    have h' : GrowthPair p q i a' a := h.symm.imp And.symm And.symm
    obtain ⟨b, b', hb, hbb⟩ := growth_pick p q (i + 1) a ν
    by_cases hc : ν s(a, b) ≤ 149 / 100 * ω i
    · refine growth_cross (R.link hN h.left hb.left) fun ν₂ => ?_
      let g : ℝ := middleGuess (ω i) EA EB (ν s(a, b)) (ν s(a, b')) (ν₂ s(a', b))
      let Q' : (Sym2 V → ℝ) → ℝ := fun w => Q w + growthThru (A i) (middleW (L i)) (Z i) w + max 0 (min (ν s(a, b') + EB) (w s(a', b') + EA) - g)
      have ok : ∀ w, (Kn w ∧ ∀ e, b ∈ e → w e = ν₂ e) → GrowthOk G B lo hi w := fun w hw => (hK w hw.1).1
      have P' : MiddlePast G B (fun w => Kn w ∧ ∀ e, b ∈ e → w e = ν₂ e) b b' c (U ∪ S i)
          (fun w => T w + growthThru (A i) (middleW (L i)) (Z i) w + 2 * firstCut (mixedCap H ω i) p q i w + 4724 / 5000 * ω i - w s(a, b))
          (min (ν s(a, b) + EB) (ν₂ s(a', b) + EA)) g := by
        refine ⟨Q', middle_better ?_ ?_, ?_, fun w hw => ?_⟩
        · refine (middle_via R hN h hb.left ok (p2.mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
          rw [(hK w hw.1).2 _ (Sym2.mem_mk_left a b)]
          have := le_max_left 0 (min (ν s(a, b') + EB) (w s(a', b') + EA) - g)
          simp only [Q']; linarith
        · refine (middle_via R hN h' hb.left ok (p1.mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
          rw [hw.2 _ (Sym2.mem_mk_right a' b)]
          have := le_max_left 0 (min (ν s(a, b') + EB) (w s(a', b') + EA) - g)
          simp only [Q']; linarith
        · refine growth_look (R.mem hN hb.right) fun ν₃ => ?_
          refine (middle_better (x := ν s(a, b') + EB) (y := ν₃ s(a', b') + EA) (Q := fun w => Q w + growthThru (A i) (middleW (L i)) (Z i) w) ?_ ?_).mono (fun _ h => h) subset_rfl fun w hw => ?_
          · refine (middle_via R hN h hb.right (fun w hw => ok w hw.1) (p2.mono (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
            rw [(hK w hw.1.1).2 _ (Sym2.mem_mk_left a b')]; linarith
          · refine (middle_via R hN h' hb.right (fun w hw => ok w hw.1) (p1.mono (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
            rw [hw.2 _ (Sym2.mem_mk_right a' b')]; linarith
          · rw [← hw.2 _ (Sym2.mem_mk_right a' b')]
            have := le_max_right 0 (min (ν s(a, b') + EB) (w s(a', b') + EA) - g)
            simp only [Q']; linarith
        · obtain ⟨hw, hν₂⟩ := hw
          obtain ⟨ho, hν⟩ := hK w hw
          have r := hQ w hw
          have f1 := middle_range R hN ho h.left hb.left
          have f2 := middle_range R hN ho h.left hb.right
          have f3 := middle_range R hN ho h.right hb.left
          have f4 := middle_range R hN ho h.right hb.right
          have hz : w s(a, b) ≤ growthCut p q i w ∨ growthCut p q i w = w s(a', b) ∨ growthCut p q i w = w s(a', b') := by
            rcases growthCut_cases h hb w with h1 | h1 | h1 | h1 <;> rw [h1]
            exacts [Or.inl le_rfl, Or.inl (by rw [hν _ (Sym2.mem_mk_left a b), hν _ (Sym2.mem_mk_left a b')]; exact hbb), Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
          obtain ⟨z0, -, hy⟩ := middle_spec R hC hN ho
          simp only [Q', g]
          rw [← hν₂ _ (Sym2.mem_mk_right a' b), ← hν _ (Sym2.mem_mk_left a b), ← hν _ (Sym2.mem_mk_left a b')]
          rw [← hν _ (Sym2.mem_mk_left a b), ← hν _ (Sym2.mem_mk_left a b')] at hbb
          rw [← hν _ (Sym2.mem_mk_left a b)] at hc
          obtain ⟨k1, k2⟩ := middle_skip (A := EA) (B := EB) o0 hc f2.2 f3.1 f3.2 f4.1 f4.2 hz z0 hy
          rcases max_choice 0 (min (w s(a, b') + EB) (w s(a', b') + EA) - middleGuess (ω i) EA EB (w s(a, b)) (w s(a, b')) (w s(a', b))) with e | e <;> rw [e] <;> linarith
      refine (middle_turn R hC d (i + 1) (by omega) b b' hb _ ν₂ (fun w hw => ⟨ok w hw, hw.2⟩) (U ∪ S i) _ _ _ P').mono (fun _ h => h) ?_ fun w _ => ?_
      · intro v hv
        rcases Finset.mem_union.1 hv with hv | hv
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)
        · rcases growth_cover hN S hv with hv | hv
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hv)
          · exact Finset.mem_union_right _ hv
      · rw [Finset.sum_eq_sum_Ico_succ_bot hN]; linarith
    · refine ((R.walk hN.le h).mono (fun w hw => (hK w hw).1) subset_rfl fun _ _ => le_rfl).seq (U₂ := U ∪ (Finset.Icc (i + 1) N).biUnion S) (fun ν₁ => ?_) fun v hv => ?_
      · obtain ⟨e, e', he, hee⟩ := growth_pick p q (i + 1) a' ν₁
        refine growth_cross (R.link hN h.right he.left) fun ν₂ => ?_
        have back : ∀ {x : V}, (x = p (i + 1) ∨ x = q (i + 1)) → GrowthPlan G B (fun w => (Kn w ∧ ∀ e, a' ∈ e → w e = ν₁ e) ∧ ∀ g, e ∈ g → w g = ν₂ g) x c U
            fun w => min (ν₁ s(a', x) + EB) (ν s(a, x) + EA) + Q w := fun {x} hx => by
          refine middle_better ?_ ?_
          · refine (middle_over R hN h.right hx (p2.mono (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
            rw [hw.1.2 _ (Sym2.mem_mk_left a' x)]; linarith
          · refine (middle_over R hN h.left hx (p1.mono (fun _ h => h.1.1) subset_rfl fun _ _ => le_rfl)).mono (fun _ h => h) subset_rfl fun w hw => ?_
            rw [(hK w hw.1.1).2 _ (Sym2.mem_mk_left a x)]; linarith
        refine (middle_turn R hC d (i + 1) (by omega) e e' he _ ν₂ (fun w hw => ⟨(hK w hw.1.1).1, hw.2⟩) U
          (fun w => T w + 2 * firstCut (mixedCap H ω i) p q i w + 4724 / 5000 * ω i - w s(a', e)) _ _
          ⟨Q, back he.left, back he.right, fun w hw => ?_⟩).mono (fun _ h => h) subset_rfl fun w _ => ?_
        · obtain ⟨⟨hw, hν₁⟩, -⟩ := hw
          obtain ⟨ho, hν⟩ := hK w hw
          have r := hQ w hw
          rw [← hν₁ _ (Sym2.mem_mk_left a' e), ← hν₁ _ (Sym2.mem_mk_left a' e'), ← hν _ (Sym2.mem_mk_left a e), ← hν _ (Sym2.mem_mk_left a e')]
          rw [← hν₁ _ (Sym2.mem_mk_left a' e), ← hν₁ _ (Sym2.mem_mk_left a' e')] at hee
          rw [← hν _ (Sym2.mem_mk_left a b), ← hν _ (Sym2.mem_mk_left a b')] at hbb
          rw [← hν _ (Sym2.mem_mk_left a b)] at hc
          have hc := (not_le.1 hc).le
          have f1 := middle_range R hN ho h.right he.left
          have f2 := middle_range R hN ho h.right he.right
          have f3 := middle_range R hN ho h.left hb.right
          obtain ⟨-, -, hy⟩ := middle_spec R hC hN ho
          have hz : w s(a, b) ≤ growthCut p q i w ∨ w s(a', e) ≤ growthCut p q i w := by
            rcases growthCut_cases h hb w with h1 | h1 | h1 | h1
            · exact Or.inl h1.ge
            · exact Or.inl (h1 ▸ hbb)
            all_goals
              right; rw [h1]
              rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact le_rfl | exact hee
          obtain ⟨k1, k2⟩ := middle_visit (A := EA) (B := EB) o0 hc hbb f3.2 f1.1 hee f2.2 hz hy
          rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
        · rw [Finset.sum_eq_sum_Ico_succ_bot hN]; linarith
      · rcases Finset.mem_union.1 hv with hv | hv
        · exact Or.inr (Finset.mem_union_left _ hv)
        · exact (growth_cover hN S hv).imp id (Finset.mem_union_right _)

/-- From the first node of a row to the last one: the row keeps the reserve `2/3 middleLoop`. -/
theorem middle_total (R : MiddleRow G B lo hi N S p q A L Z ω H) (hC : ∀ i < N, 9 / 5 * ω i ≤ H) : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p N) (growthNodes N S)
    (growthThru (growthAll N A ω) (middleW (middleLoop N L ω)) (mixedLow N p q (mixedCap H ω) Z)) := by
  obtain ⟨θ, hθ, e⟩ : ∃ θ : ℝ, (θ = 0 ∨ θ = 1) ∧ middleLoop N L ω = θ * (189 / 200 * ∑ j ∈ Finset.range N, ω j - 2 / 3 * ∑ j ∈ Finset.range (N + 1), L j) := by
    unfold middleLoop
    rcases max_choice 0 (189 / 200 * ∑ j ∈ Finset.range N, ω j - 2 / 3 * ∑ j ∈ Finset.range (N + 1), L j) with h | h
    exacts [⟨0, Or.inl rfl, by rw [h, zero_mul]⟩, ⟨1, Or.inr rfl, by rw [h, one_mul]⟩]
  refine (middle_onward R hC hθ N 0 (by omega) _ _ (Or.inl ⟨rfl, rfl⟩)).mono (fun _ h => h) (growth_nodes_Icc N S).le fun w _ => le_of_eq ?_
  simp only [growthThru, middleW, e, growthAll, mixedLow, ← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  ring

/-- A round trip through a row. -/
theorem middle_circle (R : MiddleRow G B lo hi N S p q A L Z ω H) (hC : ∀ i < N, 9 / 5 * ω i ≤ H) : GrowthPlan G B (GrowthOk G B lo hi) (p 0) (p 0) (growthNodes N S)
    fun w => 2 * mixedLow N p q (mixedCap H ω) Z w - growthAll N A ω / 5000 + middleLoop N L ω := by
  have hB : p 0 ∈ B := R.mem (Nat.zero_le _) (Or.inl rfl)
  have st : GrowthPlan G B (fun w => GrowthOk G B lo hi w) (p 0) (p 0) ∅ fun _ => (0 : ℝ) + 0 := growth_stay hB (by simp) fun _ _ => by simp
  refine growth_look hB fun ν => ?_
  refine (middle_turn R hC N 0 (by omega) (p 0) (q 0) (Or.inl ⟨rfl, rfl⟩) _ ν (fun w hw => hw) ∅ (fun _ => 0) 0 0
    ⟨fun _ => 0, st.mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl, by rw [← R.first]; exact st.mono (fun _ h => h.1) subset_rfl fun _ _ => le_rfl, fun w _ => by norm_num⟩).mono (fun _ h => h)
    (by rw [Finset.empty_union]; exact (growth_nodes_Icc N S).le) fun w _ => ?_
  have k : 189 / 200 * ∑ j ∈ Finset.range N, ω j - 2 / 3 * ∑ j ∈ Finset.range (N + 1), L j ≤ middleLoop N L ω := le_max_right _ _
  refine le_trans (le_of_eq ?_) (add_le_add_right k _)
  simp only [growthThru, middleW, growthAll, mixedLow, ← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  ring

/-- **A row of parts of any weight is a part**, online. -/
theorem middle_join (R : MiddleRow G B lo hi N S p q A L Z ω H) (hC : ∀ i < N, 9 / 5 * ω i ≤ H) :
    MixedRun G B lo hi (growthNodes N S) (p 0) (p N) (growthAll N A ω) (middleW (middleLoop N L ω)) (middleLoop N L ω) (mixedLow N p q (mixedCap H ω) Z) := by
  have o0 : 0 ≤ ∑ j ∈ Finset.range N, ω j := Finset.sum_nonneg fun j hj => (R.pos j (Finset.mem_range.1 hj)).le
  have mem : ∀ i ≤ N, p i ∈ growthNodes N S := fun i hi => Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (by omega), (R.run i hi).memp⟩
  have l0 : 0 ≤ middleLoop N L ω := le_max_left _ _
  have hC' : ∀ i < N, 9 / 5 * ω (N - 1 - i) ≤ H := fun i hi => hC _ (by omega)
  have t := middle_total (ω := fun j => ω (N - 1 - j)) (L := fun j => L (N - j)) R.rev hC'
  have c := middle_circle (ω := fun j => ω (N - 1 - j)) (L := fun j => L (N - j)) R.rev hC'
  have e : middleLoop N (fun j => L (N - j)) (fun j => ω (N - 1 - j)) = middleLoop N L ω := by
    unfold middleLoop; rw [Finset.sum_range_reflect ω N, growth_sum_rev N L]
  simp only [firstLinks_nodes_rev, e, firstLinks_all_rev, mixed_low_rev, Nat.sub_zero, Nat.sub_self, ← R.first, ← R.last] at t c
  exact ⟨mem 0 (Nat.zero_le _), mem N le_rfl, add_nonneg (Finset.sum_nonneg fun j hj => (R.run j (by have := Finset.mem_range.1 hj; omega)).posA) o0,
    mul_nonneg (by norm_num) l0, l0, middle_total R hC, t, middle_circle R hC, c⟩

end Online

/-! ## Nested rows whose parts have any weight -/

section Nest

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {lo hi : Sym2 V → ℝ}

/-- **The layout of a row whose parts may have any weight.**  The links of cut `i` have lower ends in `[ω i, 26/25 ω i]` and upper ends up to `52/25 ω i`.  `H i` is a lower bound for the links into part `i`
from outside, `H'` for those into the row, and `H'` is at least `9/5` of every `ω i`.  Nothing is assumed about the weights of the parts. -/
structure MiddleLayout (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (N : ℕ) (S : ℕ → Finset V) (p q : ℕ → V) (H ω : ℕ → ℝ) (H' : ℝ) : Prop where
  some : 0 < N
  first : p 0 = q 0
  last : p N = q N
  pos : ∀ i < N, 0 < ω i
  cut : ∀ i < N, ∀ x y, (x = p i ∨ x = q i) → (y = p (i + 1) ∨ y = q (i + 1)) → G.Adj x y ∧ ω i ≤ lo s(x, y) ∧ hi s(x, y) ≤ 2 * (26 / 25) * ω i
  apart : ∀ i ≤ N, ∀ j ≤ N, i ≠ j → Disjoint (S i) (S j)
  only : ∀ i j, i < j → j ≤ N → ∀ x ∈ S i, ∀ y ∈ S j, G.Adj x y → j = i + 1 ∧ (x = p i ∨ x = q i) ∧ (y = p j ∨ y = q j)
  heavy : ∀ i < N, H i ≤ ω i ∧ H (i + 1) ≤ ω i
  cap : ∀ i < N, 9 / 5 * ω i ≤ H'

variable {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {H ω : ℕ → ℝ} {H' : ℝ}

omit [DecidableEq V] in
/-- For the offline bound the numbers `W` and `L` of the parts play no role: with large `W` and `L = 0` the layout is a `MixedLayout`. -/
theorem MiddleLayout.mixed (X : MiddleLayout G lo hi N S p q H ω H') : MixedLayout G lo hi N S p q (fun _ => 10 * ∑ j ∈ Finset.range N, ω j) (fun _ => 0) H ω (fun _ => 26 / 25) H'
    (∑ j ∈ Finset.range N, (4 * (26 / 25) - 199 / 100) * ω j) := by
  refine ⟨X.some, X.first, X.last, X.pos, fun _ _ => by norm_num, X.cut, X.apart, X.only, X.heavy, fun i hi => ?_, Or.inl le_rfl⟩
  have h1 : ω i ≤ ∑ j ∈ Finset.range N, ω j := Finset.single_le_sum (f := ω) (fun j hj => (X.pos j (Finset.mem_range.1 hj)).le) (Finset.mem_range.2 hi)
  have h2 := X.pos i hi
  have h3 := X.cap i hi
  exact ⟨Or.inr ⟨by linarith, by linarith⟩, Or.inr ⟨by linarith, by linarith⟩⟩

/-- **Nested rows whose parts have any weight.**  A part is a single node, or a row of parts with the layout `MiddleLayout`.  The numbers are `A` (lower weight of all cuts), `L` (excess of a round trip),
`H` (what links from outside weigh at least) and the offline bound `Z`. -/
inductive MiddlePart (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) : Finset V → V → V → ℝ → ℝ → ℝ → ((Sym2 V → ℝ) → ℝ) → Prop
  | node (v : V) : MiddlePart G lo hi {v} v v 0 0 0 fun _ => 0
  | row {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V} {A L H : ℕ → ℝ} {Z : ℕ → (Sym2 V → ℝ) → ℝ} {ω : ℕ → ℝ} {H' : ℝ}
      (X : MiddleLayout G lo hi N S p q H ω H') (h : ∀ i, i ≤ N → MiddlePart G lo hi (S i) (p i) (q i) (A i) (L i) (H i) (Z i)) :
      MiddlePart G lo hi (growthNodes N S) (p 0) (p N) (growthAll N A ω) (middleLoop N L ω) H' (mixedLow N p q (mixedCap H' ω) Z)

/-- **What holds for every part**: the plans, the offline bound, `Z ≤ 2 A`, and `Z` reads only links inside the part. -/
theorem MiddlePart.main {S : Finset V} {p q : V} {A L H : ℝ} {Z : (Sym2 V → ℝ) → ℝ} (h : MiddlePart G lo hi S p q A L H Z) :
    (∀ B, S ⊆ B → MixedRun G B lo hi S p q A (middleW L) L Z) ∧ GrowthOff G S lo hi S p q H Z ∧ (∀ w, GrowthOk G S lo hi w → Z w ≤ 2 * A) ∧ MixedLocal G S Z := by
  induction h with
  | node v =>
    have := (MixedPart.first (FirstPart.node (G := G) (lo := lo) (hi := hi) v)).main
    rw [show middleW 0 = 0 by simp [middleW]]
    rwa [mul_zero] at this
  | @row N S p q A L H Z ω H' X h ih =>
    have hm : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => by have := (ih i hi).1 _ subset_rfl; exact ⟨this.memp, this.memq⟩
    refine ⟨fun B hB => ?_, X.mixed.off hm (fun i hi => (ih i hi).2.1) fun i hi => (ih i hi).2.2.2, fun w hw => ?_,
      mixed_low_local (fun i hi x y hx hy => (X.cut i hi x y hx hy).1) hm fun i hi => (ih i hi).2.2.2⟩
    · have R : MiddleRow G B lo hi N S p q A L Z ω H' := ⟨fun i hi => (ih i hi).1 B ((growth_sub hi S).trans hB), fun i hi => (growth_sub hi S).trans hB, X.first, X.last, X.pos,
        fun _ _ => by norm_num, X.cut, fun i hi => ⟨middle_side (X.pos i hi) (X.cap i hi), middle_side (X.pos i hi) (X.cap i hi)⟩⟩
      exact middle_join R X.cap
    · unfold mixedLow growthAll
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      refine add_le_add (Finset.sum_le_sum fun j hj => ?_) (Finset.sum_le_sum fun j _ => (min_le_right _ _).trans (min_le_right _ _))
      have hj : j ≤ N := by have := Finset.mem_range.1 hj; omega
      exact (ih j hj).2.2.1 w fun a b hab => hw a b ⟨hab.1, growth_sub hj S hab.2.1, growth_sub hj S hab.2.2⟩

/-- **Nested rows with parts of any weight and nodes `S`** from `p` to `q`. -/
def MiddleChain (G : SimpleGraph V) (lo hi : Sym2 V → ℝ) (S : Finset V) (p q : V) : Prop := ∃ A L H Z, MiddlePart G lo hi S p q A L H Z

/-- **A plan for nested rows with parts of any weight**, from one end to the other. -/
theorem MiddleChain.plan {S : Finset V} {p q : V} (h : MiddleChain G lo hi S p q) (h0 : ∀ a b, BranchLink G S a b → 0 ≤ lo s(a, b)) :
    ∃ T, ModesPlan G (GrowthOk G S lo hi) S p q growthRatio T := by
  obtain ⟨A, L, H, Z, h⟩ := h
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

/-- The graph with its announced intervals consists of nested rows with parts of any weight from `s` to `t`. -/
def MiddleNested (K : Known) : Prop := MiddleChain K.G K.lo K.hi Finset.univ K.s K.t

/-- A block of `EstimatesMixedCuts` (a single link, or rows whose parts are light or long), or nested rows with parts of any weight from its entry to its exit. -/
def MiddleBlock (K : Known) (B : Finset (Fin K.n)) (g e : Fin K.n) : Prop := MixedBlock K B g e ∨ MiddleChain K.G K.lo K.hi B g e

theorem middle_plan_block {K : Known} {B : Finset (Fin K.n)} {g e : Fin K.n} (h : MiddleChain K.G K.lo K.hi B g e) :
    ∃ T, ModesPlan K.G (fun w => ∀ e ∈ K.G.edgeSet, K.lo e ≤ w e ∧ w e ≤ K.hi e) B g e growthRatio T := by
  obtain ⟨T, hT⟩ := h.plan fun a b hab => (K.lo_pos _ hab.1).le
  exact ⟨T, hT.online, hT.tour, fun w hw => hT.cost w fun a b hab => hw _ hab.1⟩

theorem middle_global {K : Known} (h : MiddleNested K) : ∃ T, ModesGlobal K growthRatio T := by
  obtain ⟨W, hW⟩ := middle_plan_block h
  have hR : BranchLink K.G Finset.univ = K.G.Adj := by
    funext a b; simp [BranchLink]
  have hM : ∀ T, IsTour K T ↔ ModesTour K.G Finset.univ K.s K.t T := fun T =>
    ⟨fun h => ⟨h.1, h.2.1, by rw [hR]; exact h.2.2.1, fun v => by simp [h.2.2.2 v]⟩,
      fun h => ⟨h.head, h.last, hR ▸ h.chain, fun v => (h.mem v).2 (Finset.mem_univ v)⟩⟩
  exact ⟨W, hW.online, fun w => (hM _).2 (hW.tour w), fun w hw P hP => hW.cost w hw P ((hM P).1 hP)⟩

theorem middle_layout_plan {K : Known} {C : BranchLayout K.n} (hC : BranchTree K C) (h : ∀ j, MiddleBlock K (C.block j) (C.gate j) (C.exit K.s K.t j)) :
    ∃ T, ModesGlobal K growthRatio T := by
  have hβ := growthRatio_bounds.1
  refine modes_compose hC (by linarith) fun j => ?_
  have hg := C.gate_mem j
  have he := hC.exit_mem j
  rcases h j with (hs | hl) | hl
  · exact chords_small (chords_tour_small hs hg he) hg (by
      rcases hs with ⟨a, b, -, hs⟩ | hs
      · rw [hs]; exact Finset.card_le_two
      · omega) hβ.le fun w hw a b hab => (K.lo_pos _ hab.1).trans_le (hw _ hab.1).1
  · exact mixed_plan_block hl
  · exact middle_plan_block hl

/-- **Nested rows with parts of any weight, any number of nodes and any depth**: `growthRule` has ratio at most `2 - 1/10000`. -/
theorem middleRule_nested (h : MiddleNested I.known) : ratio growthRule I ≤ 2 - 1 / 10000 :=
  ((growthRule_of_plan I).2.2 (middle_global h)).trans (min_le_right _ _)

/-- **Trees of blocks**: the same ratio.  A tree may contain blocks of `EstimatesMixedCuts` and blocks with parts of any weight. -/
theorem middleRule_tree {C : BranchLayout I.known.n} (hC : BranchTree I.known C) (h : ∀ j, MiddleBlock I.known (C.block j) (C.gate j) (C.exit I.known.s I.known.t j)) :
    ratio growthRule I ≤ 2 - 1 / 10000 :=
  ((growthRule_of_plan I).2.2 (middle_layout_plan hC h)).trans (min_le_right _ _)

/-- **The instances of this file and of `EstimatesMixedCuts`, all together.** -/
def MiddleTree (K : Known) : Prop :=
  MiddleNested K ∨ MixedNested K ∨ ∃ C : BranchLayout K.n, BranchTree K C ∧ ∀ j, MiddleBlock K (C.block j) (C.gate j) (C.exit K.s K.t j)

/-- The instances of `EstimatesMixedCuts.mixedCuts_no_family` are among them. -/
theorem middle_tree_of_mixed {K : Known} (h : MixedTree K) : MiddleTree K :=
  h.elim (fun h => Or.inr (Or.inl h)) fun ⟨C, hC, h⟩ => Or.inr (Or.inr ⟨C, hC, fun j => Or.inl (h j)⟩)

/-- **No family of these trees proves row E2 at `ϑ = 2`**: a bound that some of these instances force on every strategy is at most `2 - 1/10000`. -/
theorem middleParts_no_family {v : ℝ} (h : ∀ A : Algorithm, (∀ I : Instance, Solves A I) → ∃ I : Instance, MiddleTree I.known ∧ v ≤ ratio A I) : v ≤ 2 - 1 / 10000 := by
  obtain ⟨I, h1, h2⟩ := h growthRule fun I => (growthRule_of_plan I).1
  exact h2.trans (h1.elim middleRule_nested fun h => h.elim mixedRule_nested fun ⟨_, hC, h⟩ => middleRule_tree hC h)

end Rule

/-! ## The instances exist -/

section Copy

variable {V V' : Type} [DecidableEq V] [DecidableEq V']

omit [DecidableEq V'] in
/-- A copy of a layout inside another graph. -/
theorem MiddleLayout.copy (f : V ↪ V') {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} {N : ℕ} {S : ℕ → Finset V} {p q : ℕ → V}
    {H ω : ℕ → ℝ} {H' : ℝ} (X : MiddleLayout G lo hi N S p q H ω H') (hp : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i)
    (hf : ∀ x ∈ growthNodes N S, ∀ y ∈ growthNodes N S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧ (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) :
    MiddleLayout G' lo' hi' N (fun i => (S i).map f) (fun i => f (p i)) (fun i => f (q i)) H ω H' := by
  have Y := X.mixed.copy f hp hf
  exact ⟨Y.some, Y.first, Y.last, Y.pos, Y.cut, Y.apart, Y.only, Y.heavy, X.cap⟩

/-- A copy of nested rows inside another graph. -/
theorem MiddlePart.copy (f : V ↪ V') {G : SimpleGraph V} {lo hi : Sym2 V → ℝ} {G' : SimpleGraph V'} {lo' hi' : Sym2 V' → ℝ} {S : Finset V} {p q : V} {A L H : ℝ}
    {Z : (Sym2 V → ℝ) → ℝ} (h : MiddlePart G lo hi S p q A L H Z) : (∀ x ∈ S, ∀ y ∈ S, (G'.Adj (f x) (f y) ↔ G.Adj x y) ∧
      (G.Adj x y → lo' s(f x, f y) = lo s(x, y) ∧ hi' s(f x, f y) = hi s(x, y))) → ∃ Z', MiddlePart G' lo' hi' (S.map f) (f p) (f q) A L H Z' := by
  induction h with
  | node v => exact fun _ => ⟨_, by rw [Finset.map_singleton]; exact .node (f v)⟩
  | @row N S p q A L H Z ω H' X h ih =>
    intro hf
    have hp : ∀ i ≤ N, p i ∈ S i ∧ q i ∈ S i := fun i hi => by
      have := (h i hi).main.1 _ subset_rfl; exact ⟨this.memp, this.memq⟩
    choose! Z' hZ' using fun i (hi : i ≤ N) => ih i hi fun x hx y hy => hf x (growth_sub hi S hx) y (growth_sub hi S hy)
    rw [firstLinks_nodes_map]
    exact ⟨_, MiddlePart.row (p := fun i => f (p i)) (q := fun i => f (q i)) (X.copy f hp hf) hZ'⟩

end Copy

/-- The box consists of nested rows with parts of any weight, links from outside weigh at least `H`, and all intervals are `[ℓ, u]` with `0 < ℓ ≤ u ≤ 2 ℓ`. -/
def MiddleGood (X : GrowthBox) (H : ℝ) : Prop :=
  (∃ A L Z, @MiddlePart X.V X.dec X.G X.lo X.hi (@Finset.univ X.V X.fin) (X.port false) (X.port true) A L H Z) ∧
    (∀ a b, X.G.Adj a b → 0 < X.lo s(a, b) ∧ X.lo s(a, b) ≤ X.hi s(a, b) ∧ X.hi s(a, b) ≤ 2 * X.lo s(a, b)) ∧ X.port false ≠ X.port true

section Boxes

variable {M : ℕ} {X : Fin M → GrowthBox}

/-- **A row of good boxes is good**, if its links start at the numbers `H j` of the boxes or above and their lower ends differ by at most the factor `26/25`.  No condition on the weights of the boxes. -/
theorem middleRow_good {H : Fin M → ℝ} (h : ∀ j, MiddleGood (X j) (H j)) {ω H' : ℝ} (h0 : 0 < ω) (hH : ∀ j, H j ≤ ω)
    {c : Sym2 (GrowthSum X) → ℝ} (hc : ∀ e, 1 ≤ c e ∧ c e ≤ 26 / 25) (hH' : 9 / 5 * ω ≤ H') : MiddleGood (mixedRow X ω c) H' := by
  have cω : ∀ e, ω ≤ c e * ω ∧ c e * ω ≤ 26 / 25 * ω := fun e => ⟨by nlinarith [(hc e).1], mul_le_mul_of_nonneg_right (hc e).2 h0.le⟩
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
  have parts : ∀ i, ∃ a b h z, i ≤ M + 1 → MiddlePart g l u' (S i) (firstDoor X false i) (firstDoor X true i) a b h z ∧ h ≤ ω := fun i => by
    by_cases hi : i ≤ M + 1
    · rcases firstLinks_position hi with rfl | rfl | ⟨j, rfl⟩
      · refine ⟨0, 0, 0, fun _ => 0, fun _ => ⟨?_, h0.le⟩⟩
        have e : S 0 = {Sum.inl false} := by
          ext u; rw [hS]; rcases u with (_ | _) | ⟨j, x⟩ <;> simp [growthPos]
        rw [e]; exact .node _
      · refine ⟨0, 0, 0, fun _ => 0, fun _ => ⟨?_, h0.le⟩⟩
        have e : S (M + 1) = {Sum.inl true} := by
          ext u; rw [hS]; rcases u with (_ | _) | ⟨j, x⟩ <;> simp [growthPos]; exact fun h => absurd h (Nat.ne_of_lt j.isLt)
        rw [e, firstLinks_door_last, firstLinks_door_last]; exact .node _
      · obtain ⟨⟨a, b, z, hP⟩, -, -⟩ := h j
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
        refine ⟨a, b, H j, z', fun _ => ⟨?_, hH j⟩⟩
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
    · exact ⟨0, 0, 0, fun _ => 0, fun h => absurd h hi⟩
  choose a b h' z hP using parts
  have base := (firstLinks_box_layout h0 (fun i hi => (hP i hi).2) (fun i _ => hS i) (g := g) (l := (growthRow X ω).lo) (u' := (growthRow X ω).hi)
    (fun _ _ => Iff.rfl) (fun _ _ => rfl) fun _ _ => rfl).base
  have K : MiddleLayout g l u' (M + 1) S (firstDoor X false) (firstDoor X true) h' (fun _ => ω) H' := by
    refine ⟨base.some, base.first, base.last, fun _ _ => h0, fun i hi x y hx hy => ?_, base.apart, base.only, base.heavy, fun _ _ => hH'⟩
    have px : growthPos x = i := by rcases hx with rfl | rfl <;> exact (firstLinks_door_pos _ hi.le).1
    have py : growthPos y = i + 1 := by rcases hy with rfl | rfl <;> exact (firstLinks_door_pos _ hi).1
    have ne : growthPos x ≠ growthPos y := by omega
    have c1 : l s(x, y) = c s(x, y) * ω := mixedGlue_out _ _ ne
    have c2 : u' s(x, y) = 2 * (c s(x, y) * ω) := mixedGlue_out _ _ ne
    rw [c1, c2]
    exact ⟨(base.cut i hi x y hx hy).1, (cω _).1, by linarith [(cω s(x, y)).2]⟩
  have := MiddlePart.row K fun i hi => (hP i hi).1
  rw [firstLinks_box_nodes fun i _ => hS i, firstLinks_door_zero, firstLinks_door_last] at this
  exact ⟨_, _, _, this⟩

end Boxes

/-- A copy of a good box, inside any graph on `Fin m`. -/
theorem MiddleGood.chain {X : GrowthBox} {H : ℝ} (h : MiddleGood X H) {m : ℕ} (e : X.V ≃ Fin m) {G : SimpleGraph (Fin m)} {lo hi : Sym2 (Fin m) → ℝ}
    (h1 : ∀ a b, G.Adj (e a) (e b) ↔ X.G.Adj a b) (h2 : ∀ a b, lo s(e a, e b) = X.lo s(a, b) ∧ hi s(e a, e b) = X.hi s(a, b)) :
    MiddleChain G lo hi Finset.univ (e (X.port false)) (e (X.port true)) := by
  obtain ⟨⟨A, L, Z, hP⟩, -, -⟩ := h
  let fX := X.fin
  let dX := X.dec
  obtain ⟨Z', hZ'⟩ := hP.copy e.toEmbedding (G' := G) (lo' := lo) (hi' := hi) fun x _ y _ => ⟨h1 x y, fun _ => h2 x y⟩
  exact ⟨A, L, H, Z', by simpa using hZ'⟩

/-- A copy of a good box is an instance of this file. -/
theorem MiddleGood.nested {X : GrowthBox} {H : ℝ} (h : MiddleGood X H) {K : Known} (hK : FirstCopy X K) : MiddleNested K := by
  obtain ⟨e, h1, h2, h3, h4⟩ := hK
  unfold MiddleNested
  rw [h3, h4]
  exact h.chain e h1 h2

/-- **Every good box is an instance of the model**, with `ϑ = 2` if some interval is `[ℓ, 2 ℓ]`. -/
theorem MiddleGood.known {X : GrowthBox} {H : ℝ} (h : MiddleGood X H) (h2 : ∃ a b, X.G.Adj a b ∧ X.hi s(a, b) = 2 * X.lo s(a, b)) :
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

/-- **Levels whose parts have any weight are good**: the cuts of a level start at `9/5` of those of the level below, or above. -/
theorem middleLevels_good {k : ℕ} {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) {n : ℕ} {X : GrowthBox} (h : MixedLevels k (26 / 25) o n X) : MiddleGood X (o n) := by
  have pos : ∀ n, 0 < o n := fun n => by
    induction n with
    | zero => linarith
    | succ n ih => linarith [h1 n]
  induction h with
  | zero => exact middleRow_good (H := fun j => j.elim0) (fun j => j.elim0) one_pos (fun j => j.elim0) (fun _ => ⟨le_rfl, by norm_num⟩) (by linarith)
  | @succ n X h c hc ih => exact middleRow_good ih (pos n) (fun _ => le_rfl) hc (h1 n)

/-- **Parts of any weight, every depth and every `k ≥ 1`.**  The links of depth `0` are `[1, 2]`.  In the cuts of level `n + 1` every link has a lower end of its own in `[o n, 26/25 o n]`, and twice that as
upper end.  The numbers `o n` are free, as long as each is at least `9/5` of the one before.  A part of level `n + 1` has the weight `(k + 1) o n` and stands beside cuts from `o (n + 1)` on; the quotient of
the two may be any number up to `5/9 (k + 1)`. -/
theorem middleParts_levels {k : ℕ} (hk : 1 ≤ k) {o : ℕ → ℝ} (h0 : 9 / 5 ≤ o 0) (h1 : ∀ n, 9 / 5 * o n ≤ o (n + 1)) {n : ℕ} {X : GrowthBox} (h : MixedLevels k (26 / 25) o n X) : MixedSolved n X := by
  have hg := middleLevels_good h0 h1 h
  obtain ⟨K, h2, h3⟩ := hg.known (mixedLevels_link h)
  refine ⟨⟨K, h2, h3, ?_⟩, fun I hI => middleRule_nested (hg.nested hI)⟩
  obtain ⟨e, -⟩ := h2
  have := mixedLevels_card hk h
  rwa [Nat.card_congr e, Nat.card_fin] at this

/-- **Parts that weigh exactly as much as the next cut**: `k = 1` and `o n = 2 ^ (n + 1)`, so that `(k + 1) o n = o (n + 1)` at every level. -/
theorem middleParts_equal {n : ℕ} {X : GrowthBox} (h : MixedLevels 1 (26 / 25) (fun n => (2 : ℝ) ^ (n + 1)) n X) : MixedSolved n X :=
  middleParts_levels le_rfl (by norm_num) (fun n => by have : (0 : ℝ) < 2 ^ (n + 1) := by positivity
                                                       rw [pow_succ 2 (n + 1)]; linarith) h

/-- These levels are not covered by `EstimatesMixedCuts.mixedCuts_levels`: their parts are neither light nor long there. -/
theorem middleParts_new : ¬ MixedSteps 1 (26 / 25) fun n => (2 : ℝ) ^ (n + 1) := fun h => by
  have := (h.2.2 0).2
  norm_num at this

end MobilityMatters.Survey.OnlineExploration.EstimatesMiddleParts
