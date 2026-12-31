module

public import MobilityMatters.Assemble.Plane.ProbabilisticGoalChoices
public import MobilityMatters.Assemble.Plane.Conservative
public import MobilityMatters.Formalization.Claims.Scattering.Limited
public import MobilityMatters.Formalization.TeamFromInstance.Complexity
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

/-!
# The model of `scattering/limited` on the coin runs (hub task #7063)

HAND-WRITTEN leaf model over the coin runs (`Assemble/Plane/ProbabilisticGoal.lean`,
`ProbabilisticGoalChoices.lean`). The generated model of the variant has no coins and admits other
starts, so its rows are refuted there (`Survey/Scattering/Rows/LimitedRemaining.lean`, #959).

**Source.** [Izumi2018Connectivity], Theoretical Computer Science 738 (2018) 42-52. Model p. 44:
anonymous, uniform, oblivious robots that "run a common algorithm independent of the value of n";
"O(1) random bits at each cycle"; semi-synchronous and fair; "the movement in each activation is
rigid"; "limited visibility and local-weak multiplicity detection"; no common orientation, "the scale
of local coordinate systems is agreed". Time is counted in asynchronous rounds, our epochs. The
visibility graph of the start is connected (p. 43); common points are allowed.

## The model `model_limited_coins`

* `Algo = LocalProgram`: one `CoinProgram .weak` that reads a fixed number `bits` of coins per cycle
  and no multiplicity except that of its own location (the engine's view marks every visible point).
* `World = LimitedWorld`: `n` and the start. Admitted: `1 ≤ n` and a connected visibility graph.
* `Solves = SolvesLimited`: against every allowed adversary, with probability 1, the robots have
  distinct points from some round on and the visibility graph is connected in every round (p. 45).
  The robots may keep moving (p. 45).
* `Allowed`: fair SSYNC, frames of scale 1 with any rotation or reflection, chosen again in every
  round, no crash, and decisions from the choices made, not from unused coins (`SeesChoices`).
* `time`: the least `m` such that the expected epochs until the run is scattered for good are at most
  `m` against every allowed adversary. Without such an `m`, `timeBounded` fails and `time` is the junk
  value 0, so read `time` only together with `timeBounded`.
* `size = team = teamAt = n`, the paper's `n`, not the number of occupied points.
* `colours = 0` and `bits = 0` **by type**: a program has no light and keeps nothing between cycles.
  Random bits are not in `bits`; the program's own field `LocalProgram.bits` bounds them.
  `agents = edges = degree = 0` are not costs.

## Algorithm CPS (Algorithm 1, p. 46): readings

* D1, line 7: the robot's own location is left out of `R_i`. A co-located robot has `|r| = 0`, which
  would give `d = 0`. The text on p. 46 says "nearest neighbour".
* D2, line 7: `d = 1` if there is no robot strictly inside the range (the paper gives no value).
* D3, line 14: "reduce the length of p to d" is length `min |p| d`; `p` is never made longer.
* D4, line 15 is read as printed, with `R_i`, all visible robots.
* Lines 10 to 12: `C ∩ L` is the point of the convex hull of the border robots nearest to the robot.
  `aim_chord` proves that this is the midpoint of two border robots, and that all border robots lie on
  the side of their chord away from the robot.

## Table

| Source | Lean name | Status |
|---|---|---|
| model, p. 44 | `model_limited_coins`, `model_limited_coins_assumptions` | DEFINED / PROVED |
| Definition 1 (p. 45), blocked | `Blocked`; as an arc: `blocked_iff` | DEFINED / PROVED |
| Algorithm 1 (p. 46), CPS | `cps` | DEFINED (D1 to D4) |
| lines 10 to 12, the chord midpoint | `aim_chord` | PROVED |
| Corollary 2 (p. 47) | `corollary2_fails` | FALSE; the counterexample is PROVED |
| Theorem 1 (p. 47), conservative and scattering | `LimitedCoins.lean` | see there |
| Theorem 1 (p. 47), `O(n)` expected rounds | `TheoremOneTime` | STATED ONLY |
| Theorem 2 (p. 49), `O(min{n, D² + log n})` | `TheoremTwoTime` | STATED ONLY |
| admitted instance; allowed adversary | `gathered_admitted`; `fsync_allowed` | PROVED |
| a failing algorithm, without a time bound | `idle_fails`, `idle_unbounded` | PROVED |

**Source finding.** Corollary 2 (p. 47), "If a robot r_i is non-blocked at t, it remains non-blocked at
t + 1", is false: a robot from outside the range can land at distance exactly 1. The five robots are
(0,0), (1,0), (-1,-1/4), (-1,3/4), (-3/10,4/5); the third moves alone to (-1,0) with probability 1/2 and
blocks the first. The printed proof of Theorem 1 uses Corollary 2 for `O(n)` (p. 47), and the proof of
Lemma 2 (p. 48), on which Theorem 2 rests, assumes the same.
-/

namespace MobilityMatters.Survey.Scattering.LimitedCoinModel

open MeasureTheory
open scoped ENNReal
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.CoinRuns

noncomputable section

/-- The occupied points of a weak view. -/
def points (v : Plane.View .weak) : Set P := {p | ∃ b, (p, b) ∈ (show Finset (P × Occupancy) from v.seen)}

/-- The robot stands on a multiple location. -/
def Multi (v : Plane.View .weak) : Prop := (v.own, Occupancy.multiple) ∈ (show Finset (P × Occupancy) from v.seen)

/-- A program of p. 44: one oblivious program, `O(1)` random bits per cycle, local-weak detection
(the only multiplicity it reads is that of its own location). -/
structure LocalProgram where
  /-- the oblivious program -/
  prog : CoinProgram .weak
  /-- the number of random bits per cycle -/
  bits : ℕ
  /-- it reads no other bit -/
  reads : ∀ v x y, (∀ b < bits, x b = y b) → prog v x = prog v y
  /-- it reads no multiplicity except its own -/
  localWeak : ∀ v v' x, v.own = v'.own → points v = points v' → (Multi v ↔ Multi v') →
    prog v x = prog v' x

/-- A world: `n` robots and their start. -/
structure LimitedWorld where
  /-- the number of robots -/
  n : ℕ
  /-- the initial positions, common points allowed -/
  start : Config n

/-- A nonempty team with a connected visibility graph. -/
def LimitedWorld.Admitted (w : LimitedWorld) : Prop :=
  1 ≤ w.n ∧ (visibilityGraph 1 w.start).Connected

/-- Fair SSYNC, agreed unit, no crash, decisions from the choices made. -/
def Allowed (A : LocalProgram) (w : LimitedWorld) (adv : AdaptAdv w.n) : Prop :=
  adv.Fair ∧ (∀ ω t i, (adv.frames ω t i).scale = 1) ∧ CrashBound (fun _ => 0) adv ∧
    SeesChoices (.limited 1) .rigid A.prog w.start adv

/-- The run. -/
abbrev runOf (A : LocalProgram) (w : LimitedWorld) (adv : AdaptAdv w.n) (ω : CoinOutcome w.n) :
    ℕ → Config w.n := adaptRun (.limited 1) .rigid A.prog w.start adv ω

/-- From round `T` on no two robots share a point (p. 45); the robots may still move. -/
def ScatteredFrom {k : ℕ} (c : ℕ → Config k) (T : ℕ) : Prop := ∀ t ≥ T, IsScattered (c t)

/-- Connectivity-preserving scattering with probability 1. -/
def SolvesLimited (A : LocalProgram) (w : LimitedWorld) : Prop :=
  ∀ adv : AdaptAdv w.n, Allowed A w adv → ProbOne (coinLaw w.n) fun ω =>
    (∃ T, ScatteredFrom (runOf A w adv ω) T) ∧
      ∀ t, (visibilityGraph 1 (runOf A w adv ω t)).Connected

/-- The epochs until the run is scattered for good. -/
def lastEpochs {k : ℕ} (σ : RoundSchedule (Fin k)) (c : ℕ → Config k) : ℕ∞ :=
  ⨅ (T : ℕ) (_ : ScatteredFrom c T), ((epochsUpTo σ T : ℕ) : ℕ∞)

/-- `m` bounds the expected epochs until the run is scattered for good. -/
def ExpTimeLe (A : LocalProgram) (w : LimitedWorld) (m : ℕ) : Prop :=
  ∀ adv : AdaptAdv w.n, Allowed A w adv →
    ∫⁻ ω, ((lastEpochs (adv.sched ω) (runOf A w adv ω) : ℕ∞) : ℝ≥0∞) ∂(coinLaw w.n) ≤ (m : ℝ≥0∞)

/-- The model. -/
def model_limited_coins : Model where
  assumptions := [("algorithm", "randomized"), ("body", "point"), ("faults", "none"),
    ("opacity", "transparent"), ("scheduler", "ssync")]
  World := LimitedWorld
  Algo := LocalProgram
  goal := SolvesLimited
  Solves := SolvesLimited
  team w := w.n
  size w := w.n
  edges _ := 0
  degree _ := 0
  agents _ := 0
  colours _ := 0
  bits _ _ := 0
  time A w := sInf {m | ExpTimeLe A w m}
  admits _ w := w.Admitted
  timeBounded A w := ∃ m, ExpTimeLe A w m
  teamAt _ w := w.n

/-- The model has the assumptions the survey records for the variant. -/
theorem model_limited_coins_assumptions : model_limited_coins.assumptions = Claims.scattering.assumptions_limited := rfl

/-! ## Algorithm CPS (p. 46) on the set `W` of relative positions of the points seen -/

/-- The points on the visibility border. -/
def border (W : Set P) : Set P := {r ∈ W | ‖r‖ = 1}

/-- **Blocked** (Definition 1, p. 45). -/
def Blocked (W : Set P) : Prop := (0 : P) ∈ convexHull ℝ (border W)

/-- Every number that may serve as `d` (line 7): positive, at most 1, and at most `|r|` and `1 - |r|` for the points
`r` strictly inside the range other than the own location. -/
def Margins (W : Set P) : Set ℝ :=
  {d | 0 < d ∧ d ≤ 1 ∧ ∀ r ∈ W, r ≠ 0 → ‖r‖ < 1 → d ≤ ‖r‖ ∧ d ≤ 1 - ‖r‖}

/-- Line 7: the greatest margin. -/
def margin (W : Set P) : ℝ := sSup (Margins W)

open Classical in
/-- Lines 8 to 13: the point `C ∩ L`, which is the point of the hull of the border nearest to the
robot; any unit vector if the border is empty. -/
def aim (W : Set P) : P :=
  if h : ∃ p ∈ convexHull ℝ (border W), ∀ q ∈ convexHull ℝ (border W), ‖p‖ ≤ ‖q‖ then h.choose
  else !₂[1, 0]

open Classical in
/-- The displacement of CPS: lines 6 to 22. Line 15 reads `R_i`, all visible robots: a non-blocked robot stays only
if it is alone in its range. -/
def shift (W : Set P) (m b : Prop) : P :=
  if Blocked W ∨ ((∀ r ∈ W, r = 0) ∧ ¬ m) then 0
  else ((if b then 1 / 4 else 1 / 3 : ℝ) * (min ‖aim W‖ (margin W) / ‖aim W‖)) • aim W

/-- The relative positions of the points of a view. -/
def rel (v : Plane.View .weak) : Set P := {r | v.own + r ∈ points v}

/-- **Algorithm CPS**. -/
def cps : LocalProgram where
  prog v x := v.own + shift (rel v) (Multi v) (x 0 = true)
  bits := 1
  reads v x y h := by simp only [h 0 one_pos]
  localWeak v v' x h1 h2 h3 := by
    have : rel v = rel v' := by unfold rel; rw [h1, h2]
    simp only [this, h1, propext h3]

/-- The idle program. -/
def idleLocal : LocalProgram := ⟨idle .weak, 0, fun _ _ _ _ => rfl, fun _ _ _ h _ _ => h⟩

/-! ## The arc of Definition 1 -/

/-- Blocked means that no open half-plane through the robot holds all border points; for finitely
many points of a circle this is "no arc with a centre angle less than `π` contains them". -/
theorem blocked_iff {W : Set P} (hW : W.Finite) :
    Blocked W ↔ ¬ ∃ u : P, ∀ r ∈ border W, 0 < inner ℝ u r := by
  constructor
  · rintro h ⟨u, hu⟩
    have : convexHull ℝ (border W) ⊆ {r | 0 < inner ℝ u r} :=
      convexHull_min hu (convex_halfSpace_gt (innerSL ℝ u).toLinearMap.isLinear 0)
    simpa using this h
  · intro h
    by_contra hb
    apply h
    have hc : IsClosed (convexHull ℝ (border W)) :=
      ((hW.subset (Set.sep_subset _ _)).isCompact_convexHull (𝕜 := ℝ)).isClosed
    obtain ⟨f, s, hs, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hc hb
    refine ⟨(InnerProductSpace.toDual ℝ P).symm f, fun r hr => ?_⟩
    rw [InnerProductSpace.toDual_symm_apply]
    have := hf r (subset_convexHull ℝ _ hr)
    simp at hs
    linarith

/-- The squared distance in coordinates. -/
theorem dist_sq (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- Distance at most 1 in coordinates. -/
theorem dist_le_one (x y : P) : dist x y ≤ 1 ↔ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 ≤ 1 := by
  rw [← dist_sq, sq_le_one_iff₀ dist_nonneg]

/-- Norm 1 in coordinates. -/
theorem norm_one (x : P) : ‖x‖ = 1 ↔ x 0 ^ 2 + x 1 ^ 2 = 1 := by
  have := dist_sq x 0
  simp only [dist_zero_right, PiLp.zero_apply, sub_zero] at this
  rw [← this]
  exact ⟨fun h => by rw [h]; norm_num, fun h => by nlinarith [norm_nonneg x]⟩

/-! ## The point `C ∩ L` of lines 10 to 12 -/

/-- The convex hull of a nonempty finite border has a point nearest to the robot. -/
theorem aim_spec {W : Set P} (hW : W.Finite) (hne : (border W).Nonempty) :
    aim W ∈ convexHull ℝ (border W) ∧ ∀ q ∈ convexHull ℝ (border W), ‖aim W‖ ≤ ‖q‖ := by
  have hx : ∃ p ∈ convexHull ℝ (border W), ∀ q ∈ convexHull ℝ (border W), ‖p‖ ≤ ‖q‖ := by
    obtain ⟨p, hp, h⟩ := ((hW.subset (Set.sep_subset _ _)).isCompact_convexHull (𝕜 := ℝ)
      (s := border W)).exists_isMinOn (hne.mono (subset_convexHull ℝ _)) continuous_norm.continuousOn
    exact ⟨p, hp, fun q hq => h hq⟩
  unfold aim
  rw [dite_eq_left hx]
  exact hx.choose_spec

/-- The hull lies on the far side of the line through `aim W` orthogonal to it. -/
theorem aim_le_inner {W : Set P} (hW : W.Finite) {r : P} (hr : r ∈ border W) :
    ‖aim W‖ ^ 2 ≤ inner ℝ r (aim W) := by
  obtain ⟨h1, h2⟩ := aim_spec hW ⟨r, hr⟩
  have hn : Nonempty (convexHull ℝ (border W)) := ⟨⟨_, h1⟩⟩
  have e : ‖(0 : P) - aim W‖ = ⨅ w : convexHull ℝ (border W), ‖(0 : P) - w‖ := by
    apply le_antisymm
    · exact le_ciInf fun w => by simpa using h2 w w.2
    · exact ciInf_le (f := fun w : convexHull ℝ (border W) => ‖(0 : P) - w‖)
        ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ ⟨_, h1⟩
  have h := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ _) h1).1 e r
    (subset_convexHull ℝ _ hr)
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm] at h
  linarith

/-- **`C ∩ L` is the midpoint of the chord**: for a robot that is not blocked and sees a robot on its
border, `aim W` is not the robot's own point, all border robots lie on the far side of the line through
`aim W`, and `aim W` is the midpoint of two border robots. -/
theorem aim_chord {W : Set P} (hW : W.Finite) (hb : ¬ Blocked W) (hne : (border W).Nonempty) :
    aim W ≠ 0 ∧ (∀ r ∈ border W, ‖aim W‖ ^ 2 ≤ inner ℝ r (aim W)) ∧
      ∃ e₁ ∈ border W, ∃ e₂ ∈ border W, aim W = (1 / 2 : ℝ) • (e₁ + e₂) := by
  classical
  have h0 : aim W ≠ 0 := fun h => hb (by unfold Blocked; rw [← h]; exact (aim_spec hW hne).1)
  refine ⟨h0, fun r hr => aim_le_inner hW hr, ?_⟩
  have hf : (border W).Finite := hW.subset (Set.sep_subset _ _)
  obtain ⟨w, w0, w1, hw⟩ := Finset.mem_convexHull'.1
    (show aim W ∈ convexHull ℝ ((hf.toFinset : Finset P) : Set P) by
      rw [hf.coe_toFinset]; exact (aim_spec hW hne).1)
  have hin : ∀ y ∈ hf.toFinset, ‖aim W‖ ^ 2 ≤ inner ℝ y (aim W) := fun y hy =>
    aim_le_inner hW (hf.mem_toFinset.1 hy)
  have hunit : ∀ y ∈ hf.toFinset, y 0 ^ 2 + y 1 ^ 2 = 1 := fun y hy =>
    (norm_one y).1 (hf.mem_toFinset.1 hy).2
  set p := aim W with hp
  have hin2 : ∀ x y : P, inner ℝ x y = x 0 * y 0 + x 1 * y 1 := fun x y => by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hn2 : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hin2]; ring
  have hpp : 0 < p 0 ^ 2 + p 1 ^ 2 := by
    rw [← hn2]; have := norm_pos_iff.2 h0; positivity
  simp only [hn2, hin2] at hin
  have hx : ∑ y ∈ hf.toFinset, w y * y 0 = p 0 := by
    have := congrArg (fun q : P => q 0) hw; simpa using this
  have hy : ∑ y ∈ hf.toFinset, w y * y 1 = p 1 := by
    have := congrArg (fun q : P => q 1) hw; simpa using this
  -- the weights live on the chord
  have hz : ∑ y ∈ hf.toFinset, w y * (y 0 * p 0 + y 1 * p 1 - (p 0 ^ 2 + p 1 ^ 2)) = 0 := by
    have e : ∀ y : P, w y * (y 0 * p 0 + y 1 * p 1 - (p 0 ^ 2 + p 1 ^ 2)) =
        (w y * y 0) * p 0 + (w y * y 1) * p 1 - w y * (p 0 ^ 2 + p 1 ^ 2) := fun y => by ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hx, hy, w1]
    ring
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg fun y hy =>
    mul_nonneg (w0 y hy) (sub_nonneg.2 (hin y hy))).1 hz
  have hs : ∑ y ∈ hf.toFinset, w y * (y 1 * p 0 - y 0 * p 1) = 0 := by
    have e : ∀ y : P, w y * (y 1 * p 0 - y 0 * p 1) =
        (w y * y 1) * p 0 - (w y * y 0) * p 1 := fun y => by ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.sum_mul, hx, hy]
    ring
  have key : ∀ y₁ ∈ hf.toFinset, ∀ y₂ ∈ hf.toFinset, w y₁ ≠ 0 → w y₂ ≠ 0 →
      0 ≤ y₁ 1 * p 0 - y₁ 0 * p 1 → y₂ 1 * p 0 - y₂ 0 * p 1 ≤ 0 →
      p = (1 / 2 : ℝ) • (y₁ + y₂) := by
    intro y₁ m₁ y₂ m₂ n₁ n₂ s₁ s₂
    have a₁ := (mul_eq_zero.1 (hz' y₁ m₁)).resolve_left n₁
    have a₂ := (mul_eq_zero.1 (hz' y₂ m₂)).resolve_left n₂
    have u₁ := hunit y₁ m₁
    have u₂ := hunit y₂ m₂
    have sq : (y₁ 1 * p 0 - y₁ 0 * p 1) ^ 2 = (-(y₂ 1 * p 0 - y₂ 0 * p 1)) ^ 2 := by
      have i₁ : (y₁ 0 * p 0 + y₁ 1 * p 1) ^ 2 + (y₁ 1 * p 0 - y₁ 0 * p 1) ^ 2 =
        (y₁ 0 ^ 2 + y₁ 1 ^ 2) * (p 0 ^ 2 + p 1 ^ 2) := by ring
      have i₂ : (y₂ 0 * p 0 + y₂ 1 * p 1) ^ 2 + (y₂ 1 * p 0 - y₂ 0 * p 1) ^ 2 =
        (y₂ 0 ^ 2 + y₂ 1 ^ 2) * (p 0 ^ 2 + p 1 ^ 2) := by ring
      rw [u₁, sub_eq_zero.1 a₁] at i₁
      rw [u₂, sub_eq_zero.1 a₂] at i₂
      linarith
    have hopp := (pow_left_inj₀ s₁ (neg_nonneg.2 s₂) two_ne_zero).1 sq
    have b₀ : (y₁ 0 + y₂ 0 - 2 * p 0) * (p 0 ^ 2 + p 1 ^ 2) = 0 := by
      linear_combination p 0 * a₁ + p 0 * a₂ - p 1 * hopp
    have b₁ : (y₁ 1 + y₂ 1 - 2 * p 1) * (p 0 ^ 2 + p 1 ^ 2) = 0 := by
      linear_combination p 1 * a₁ + p 1 * a₂ + p 0 * hopp
    have c₀ := (mul_eq_zero.1 b₀).resolve_right hpp.ne'
    have c₁ := (mul_eq_zero.1 b₁).resolve_right hpp.ne'
    ext l
    fin_cases l
    · simp; linarith
    · simp; linarith
  obtain ⟨y, hyf, hyw⟩ : ∃ y ∈ hf.toFinset, w y ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [Finset.sum_eq_zero hc] at w1
    exact zero_ne_one w1
  have pos : ∀ z ∈ hf.toFinset, w z ≠ 0 → 0 < w z := fun z hz h => (w0 z hz).lt_of_ne' h
  have mem : ∀ z ∈ hf.toFinset, z ∈ border W := fun z hz => hf.mem_toFinset.1 hz
  rcases le_total 0 (y 1 * p 0 - y 0 * p 1) with hs' | hs'
  · obtain ⟨z, hzf, hzw, hzs⟩ : ∃ z ∈ hf.toFinset, w z ≠ 0 ∧ z 1 * p 0 - z 0 * p 1 ≤ 0 := by
      by_contra hc
      push Not at hc
      refine (Finset.sum_pos' (fun z hz => ?_) ⟨y, hyf, mul_pos (pos y hyf hyw) (hc y hyf hyw)⟩).ne'
        hs
      by_cases h : w z = 0
      · simp [h]
      · exact (mul_pos (pos z hz h) (hc z hz h)).le
    exact ⟨y, mem y hyf, z, mem z hzf, key y hyf z hzf hyw hzw hs' hzs⟩
  · obtain ⟨z, hzf, hzw, hzs⟩ : ∃ z ∈ hf.toFinset, w z ≠ 0 ∧ 0 ≤ z 1 * p 0 - z 0 * p 1 := by
      by_contra hc
      push Not at hc
      refine (Finset.sum_neg' (fun z hz => ?_)
        ⟨y, hyf, mul_neg_of_pos_of_neg (pos y hyf hyw) (hc y hyf hyw)⟩).ne hs
      by_cases h : w z = 0
      · simp [h]
      · exact (mul_neg_of_pos_of_neg (pos z hz h) (hc z hz h)).le
    exact ⟨z, mem z hzf, y, mem y hyf, key z hzf y hyf hzw hyw hzs hs'⟩

/-! ## Sanity -/

/-- The fully synchronous adversary is allowed. -/
theorem fsync_allowed (A : LocalProgram) {w : LimitedWorld} (hw : 1 ≤ w.n) :
    Allowed A w (fsyncAdv w.n) :=
  ⟨fsyncAdv_fair hw, fun _ _ _ => rfl, fsyncAdv_crashBound _ _,
    fun _ _ _ _ => ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩⟩

/-- `n` robots on one point. -/
def gathered (n : ℕ) : LimitedWorld := ⟨n, fun _ => 0⟩

/-- An admitted instance: all robots on one point. -/
theorem gathered_admitted {n : ℕ} (hn : 1 ≤ n) : (gathered n).Admitted := by
  refine ⟨hn, ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  show (visibilityGraph 1 (fun _ : Fin n => (0 : P))).Connected
  refine ⟨fun i j => ?_⟩
  by_cases h : i = j
  · rw [h]
  · refine SimpleGraph.Adj.reachable ?_
    simp [visibilityGraph, SimpleGraph.fromRel_adj, h, SeesLimited]

/-- The idle program never scatters two robots on one point. -/
theorem idle_never {ω : CoinOutcome 2} {T : ℕ} :
    ¬ ScatteredFrom (runOf idleLocal (gathered 2) (fsyncAdv 2) ω) T := by
  intro h
  have h1 := h T le_rfl
  have e : runOf idleLocal (gathered 2) (fsyncAdv 2) ω T = (gathered 2).start :=
    adaptRun_idle _ _ _ _ _ T
  rw [e] at h1
  have h2 : Function.Injective (fun _ : Fin 2 => (0 : P)) := h1
  exact absurd (h2 (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- A failing algorithm. -/
theorem idle_fails : ¬ model_limited_coins.Solves idleLocal (gathered 2) := by
  intro h
  refine (h (fsyncAdv 2) (fsync_allowed _ one_le_two)).not_failsPos
    ⟨Set.univ, MeasurableSet.univ, by simp, ?_⟩
  rintro ω - ⟨⟨T, hT⟩, -⟩
  exact idle_never hT

/-- The failing run has no time bound. -/
theorem idle_unbounded : ¬ model_limited_coins.timeBounded idleLocal (gathered 2) := by
  rintro ⟨m, hm⟩
  have h := hm (fsyncAdv 2) (fsync_allowed _ one_le_two)
  change ∫⁻ ω : CoinOutcome 2, _ ∂(coinLaw 2) ≤ _ at h
  have e : ∀ ω, lastEpochs ((fsyncAdv 2).sched ω)
      (runOf idleLocal (gathered 2) (fsyncAdv 2) ω) = ⊤ := fun ω =>
    iInf₂_eq_top.2 fun T hT => absurd hT idle_never
  have e' : ∀ ω : CoinOutcome 2, ((lastEpochs ((fsyncAdv 2).sched ω)
      (runOf idleLocal (gathered 2) (fsyncAdv 2) ω) : ℕ∞) : ℝ≥0∞) = ⊤ := fun ω => by
    rw [e ω]; rfl
  have h1 := (lintegral_congr e' ).symm.trans_le h
  simp at h1

/-! ## Corollary 2 (p. 47) is false -/

/-- Robot `i` is blocked in the configuration `c`. -/
def BlockedAt {k : ℕ} (c : Config k) (i : Fin k) : Prop :=
  Blocked {r | ∃ j, dist (c i) (c j) ≤ 1 ∧ r = c j - c i}

/-- Five robots; robot `2` moves up towards robot `3` and lands at distance 1 from robot `0`. -/
def fiveStart : Config 5 :=
  ![!₂[0, 0], !₂[1, 0], !₂[-1, -1/4], !₂[-1, 3/4], !₂[-3/10, 4/5]]

/-- The world of `fiveStart`. -/
def five : LimitedWorld := ⟨5, fiveStart⟩

/-- The first round activates robot `2` only, every later round everybody. -/
def oneFirst : CoinAdv 5 where
  sched t := if t = 0 then {2} else Set.univ
  frames _ _ := compassFrame
  travel _ _ := 1

/-- The five robots have a connected visibility graph. -/
theorem five_admitted : five.Admitted := by
  refine ⟨show 1 ≤ 5 by decide, ?_⟩
  show (visibilityGraph 1 fiveStart).Connected
  have e : ∀ i j : Fin 5, i ≠ j → dist (fiveStart i) (fiveStart j) ≤ 1 →
      (visibilityGraph 1 fiveStart).Reachable i j := fun i j h h1 =>
    SimpleGraph.Adj.reachable (by
      rw [visibilityGraph, SimpleGraph.fromRel_adj]; exact ⟨h, Or.inl h1⟩)
  have h1 := e 0 1 (by decide) (by rw [dist_le_one]; simp [fiveStart])
  have h4 := e 0 4 (by decide) (by rw [dist_le_one]; simp [fiveStart]; norm_num)
  have h3 := e 4 3 (by decide) (by rw [dist_le_one]; simp [fiveStart]; norm_num)
  have h2 := e 3 2 (by decide) (by rw [dist_le_one]; simp [fiveStart]; norm_num)
  have h0 : ∀ i : Fin 5, (visibilityGraph 1 fiveStart).Reachable 0 i := by
    intro i
    fin_cases i
    · exact .refl _
    · exact h1
    · exact (h4.trans h3).trans h2
    · exact h4.trans h3
    · exact h4
  exact { preconnected := fun i j => (h0 i).symm.trans (h0 j), nonempty := ⟨0⟩ }

/-- `oneFirst` is an allowed adversary. -/
theorem oneFirst_allowed : Allowed cps five (ofOblivious oneFirst) := by
  have h : IsSSync oneFirst.sched := by
    refine ⟨fun t => ?_, fun a t => ⟨t + 1, by omega, ?_⟩⟩
    · by_cases h : t = 0
      · exact ⟨2, by simp [oneFirst, h]⟩
      · exact ⟨0, by simp [oneFirst, h]⟩
    · simp [oneFirst]
  exact ⟨(fair_ofOblivious_iff _).2 h,
    fun _ _ _ => rfl, crashBound_ofOblivious _ _, seesChoices_ofOblivious _ _ _⟩

/-- With one point on the border and none inside, CPS moves a quarter of the way to it. -/
theorem shift_single {W : Set P} {e : P} (he : ‖e‖ = 1) (hW : ∀ r, r ∈ W ↔ r = 0 ∨ r = e)
    (m : Prop) : shift W m True = (1 / 4 : ℝ) • e := by
  have h0 : e ≠ 0 := by rintro rfl; simp at he
  have hb : border W = {e} := by
    ext r
    simp only [border, hW, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · simp at h
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, he⟩
  have ha : aim W = e := by
    have hx : ∃ p ∈ convexHull ℝ (border W), ∀ q ∈ convexHull ℝ (border W), ‖p‖ ≤ ‖q‖ := by
      rw [hb, convexHull_singleton]
      exact ⟨e, rfl, by rintro q rfl; exact le_rfl⟩
    have h1 : ∀ x ∈ convexHull ℝ (border W), x = e := by
      rw [hb, convexHull_singleton]; exact fun _ h => h
    unfold aim
    rw [dite_eq_left hx]
    exact h1 _ hx.choose_spec.1
  have hm : margin W = 1 := by
    have : IsGreatest (Margins W) 1 := by
      refine ⟨⟨one_pos, le_rfl, fun r hr hr0 hr1 => ?_⟩, fun d hd => hd.2.1⟩
      rcases (hW r).1 hr with rfl | rfl
      · exact absurd rfl hr0
      · exact absurd he hr1.ne
    exact this.csSup_eq
  have hn : ¬ (Blocked W ∨ ((∀ r ∈ W, r = 0) ∧ ¬ m)) := by
    rw [Blocked, hb, convexHull_singleton]
    rintro (h | ⟨h, -⟩)
    · exact h0 h.symm
    · exact h0 (h e ((hW e).2 (Or.inr rfl)))
  unfold shift
  rw [ite_eq_right hn, ha, hm, he]
  simp

/-- The relative points of a view, in the global axes. -/
theorem rel_view {k : ℕ} (c : Config k) (i : Fin k) (r : P) :
    r ∈ rel ⟨({ compassFrame with origin := c i } : Frame).toLocal (c i),
      Multiplicity.observe .weak (visiblePositions (.limited 1)
        ({ compassFrame with origin := c i } : Frame) c i)⟩ ↔
      ∃ j, dist (c i) (c j) ≤ 1 ∧ r = c j - c i := by
  have e : ∀ x, ({ compassFrame with origin := c i } : Frame).toLocal x = x - c i := by
    intro x
    simp [Frame.toLocal, compassFrame, Matrix.one_mulVec]
  simp only [rel, points, Set.mem_ofPred_eq, Multiplicity.observe, Finset.mem_image,
    Multiset.mem_toFinset, visiblePositions, visibleRobots, Multiset.mem_cons, Multiset.mem_map,
    Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and, e, sub_self, zero_add,
    Prod.mk.injEq]
  constructor
  · rintro ⟨b, a, h | ⟨j, ⟨-, h1⟩, h2⟩, h3, -⟩
    · exact ⟨i, by simp, by rw [← h3, h, sub_self]⟩
    · exact ⟨j, h1, by rw [← h3, h2]⟩
  · rintro ⟨j, h1, rfl⟩
    refine ⟨_, _, ?_, rfl, rfl⟩
    by_cases h : j = i
    · left; rw [h, sub_self]
    · exact Or.inr ⟨j, ⟨h, h1⟩, rfl⟩

/-- The run of CPS from `fiveStart` against `oneFirst`. -/
def fiveRun (ω : CoinOutcome 5) : ℕ → Config 5 :=
  adaptRun (.limited 1) .rigid cps.prog fiveStart (ofOblivious oneFirst) ω

/-- **Corollary 2 is false**: in an admitted world, against an allowed adversary, robot `0` is not
blocked in round 0 and is blocked in round 1 whenever robot `2` draws 1 (probability 1/2). -/
theorem corollary2_fails : five.Admitted ∧ Allowed cps five (ofOblivious oneFirst) ∧
    fiveRun = runOf cps five (ofOblivious oneFirst) ∧
    ∀ ω : CoinOutcome 5, ¬ BlockedAt (fiveRun ω 0) (0 : Fin 5) ∧
      (ω (0, 2, 0) = true →
        BlockedAt (fiveRun ω 1) (0 : Fin 5)) := by
  refine ⟨five_admitted, oneFirst_allowed, rfl, fun ω => ⟨?_, fun hω => ?_⟩⟩
  · show ¬ BlockedAt fiveStart (0 : Fin 5)
    have hs : border {r | ∃ j, dist (fiveStart (0 : Fin 5)) (fiveStart j) ≤ 1 ∧
        r = fiveStart j - fiveStart (0 : Fin 5)} ⊆ {!₂[1, 0]} := by
      rintro r ⟨⟨j, -, rfl⟩, h⟩
      rw [norm_one] at h
      change Fin 5 at j
      fin_cases j <;> simp [fiveStart] at h ⊢
      norm_num at h
    intro h
    have := convexHull_mono hs h
    rw [convexHull_singleton] at this
    have := congrArg (fun p : P => p 0) (Set.mem_singleton_iff.1 this)
    simp at this
  · have hact : (ofOblivious oneFirst).active ω 0 = {2} := by
      simp [AdaptAdv.active, ofOblivious, oneFirst]
    have hstay : ∀ i : Fin 5, i ≠ 2 →
        fiveRun ω 1 i = fiveStart i := fun i hi => by
      show fiveRun ω (0 + 1) i = _
      rw [fiveRun, adaptRun_succ, coinStep_inactive]
      · rfl
      · rw [hact]; exact hi
    have hmove : fiveRun ω 1 (2 : Fin 5) = !₂[-1, 0] := by
      show fiveRun ω (0 + 1) (2 : Fin 5) = _
      rw [fiveRun, adaptRun_succ, coinStep_active _ _ _ _ _ _ (by rw [hact]; rfl)]
      have hg : ∀ u, ({ compassFrame with origin := fiveStart (2 : Fin 5) } : Frame).toGlobal u =
          fiveStart (2 : Fin 5) + u := by
        intro u
        simp [Frame.toGlobal, compassFrame, Matrix.one_mulVec]
      have hl : ({ compassFrame with origin := fiveStart (2 : Fin 5) } : Frame).toLocal
          (fiveStart (2 : Fin 5)) = 0 := by
        simp [Frame.toLocal]
      have hc : CoinOutcome.tape ω 0 2 0 = true := hω
      show ({ compassFrame with origin := fiveStart (2 : Fin 5) } : Frame).toGlobal
        (cps.prog ⟨({ compassFrame with origin := fiveStart (2 : Fin 5) } : Frame).toLocal
          (fiveStart (2 : Fin 5)), Multiplicity.observe .weak (visiblePositions (.limited 1)
          ({ compassFrame with origin := fiveStart (2 : Fin 5) } : Frame) fiveStart (2 : Fin 5))⟩
          (CoinOutcome.tape ω 0 2)) = _
      rw [hg]
      show fiveStart (2 : Fin 5) + (_ + shift _ _ (CoinOutcome.tape ω 0 2 0 = true)) = _
      rw [eq_true hc, shift_single (e := !₂[0, 1]) (by rw [norm_one]; simp)]
      · rw [hl]
        ext l; fin_cases l <;> simp [fiveStart]
        norm_num
      · intro r
        rw [rel_view]
        constructor
        · rintro ⟨j, h1, rfl⟩
          rw [dist_le_one] at h1
          change Fin 5 at j
          fin_cases j
          · simp [fiveStart] at h1
          · simp [fiveStart] at h1; norm_num at h1
          · left; exact sub_self _
          · right; ext l; fin_cases l <;> simp [fiveStart]; norm_num
          · simp [fiveStart] at h1; norm_num at h1
        · rintro (rfl | rfl)
          · exact ⟨(2 : Fin 5), by simp, (sub_self _).symm⟩
          · refine ⟨(3 : Fin 5), by rw [dist_le_one]; simp [fiveStart]; norm_num, ?_⟩
            ext l; fin_cases l <;> simp [fiveStart]; norm_num
    have h0 := hstay 0 (by decide)
    have h1 := hstay 1 (by decide)
    have p0 : fiveStart (0 : Fin 5) = 0 := by
      ext l; fin_cases l <;> simp [fiveStart]
    have p1 : fiveStart (1 : Fin 5) = !₂[1, 0] := rfl
    rw [p0] at h0
    rw [p1] at h1
    unfold BlockedAt Blocked
    set c := fiveRun ω 1
    have a1 : (!₂[1, 0] : P) ∈ border {r | ∃ j, dist (c (0 : Fin 5)) (c j) ≤ 1 ∧
        r = c j - c (0 : Fin 5)} := by
      refine ⟨⟨(1 : Fin 5), ?_, ?_⟩, by rw [norm_one]; simp⟩
      · rw [h0, h1, dist_le_one]; simp
      · rw [h0, h1, sub_zero]
    have a2 : (!₂[-1, 0] : P) ∈ border {r | ∃ j, dist (c (0 : Fin 5)) (c j) ≤ 1 ∧
        r = c j - c (0 : Fin 5)} := by
      refine ⟨⟨(2 : Fin 5), ?_, ?_⟩, by rw [norm_one]; simp⟩
      · rw [h0, hmove, dist_le_one]; simp
      · rw [h0, hmove, sub_zero]
    have := (convex_convexHull ℝ _) (subset_convexHull ℝ _ a1) (subset_convexHull ℝ _ a2)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    convert this using 1
    ext l; fin_cases l <;> simp

/-! ## The time bounds of the source (STATED ONLY)

The printed proofs of both use Corollary 2, which is false (`corollary2_fails`). Whether the two
statements are true is not known here. -/

/-- The time of Theorem 1 (p. 47), `O(n)` expected rounds. STATED ONLY. -/
def TheoremOneTime : Prop :=
  ∃ C : ℕ, ∀ w : LimitedWorld, w.Admitted → ExpTimeLe cps w (C * w.n)

/-- The time of Theorem 2 (p. 49), `O(min{n, D² + log n})` expected rounds. STATED ONLY. -/
def TheoremTwoTime : Prop :=
  ∃ C : ℕ, ∀ w : LimitedWorld, w.Admitted →
    ExpTimeLe cps w (C * min w.n (visDiam w.start ^ 2 + Nat.log2 w.n) + C)

end

end MobilityMatters.Survey.Scattering.LimitedCoinModel
