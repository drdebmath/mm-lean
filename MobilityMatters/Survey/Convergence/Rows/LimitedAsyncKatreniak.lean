module

public import MobilityMatters.Survey.Convergence.LimitedAsyncModel
public import MobilityMatters.Plane.FrameDist

@[expose] public section

/-!
# 1-ASYNC convergence from a connected start: [Katreniak2011Convergence] Theorem 7

Hub task #6475: the row `katreniakRow` of `LimitedAsyncModel.lean` (#369), proved over the accepted
model `model 1`.  Source: [Katreniak2011Convergence], B. Katreniak, SIROCCO 2011, model pp. 127-128,
invariant pp. 128-131, algorithm pp. 131-132, Theorem 7 p. 135.  The end of the convergence proof
follows [Kirkpatrick2024Separating] Sect. 5 (arXiv 2105.13042v1, pp. 25-29).

**The program** (`target`, `program`).  A robot at `b` takes the distant points of its view (at least
half as far as the furthest one), the point `y` of their hull nearest to `b`, and goes to
`b + (y - b) / 32`.  It uses no unit, no radius `V`, no `δ`, no light and no state.

**The proof.**
1. `Rule` states the program in global coordinates, for every frame and stopping point
   (`rule_target`); `toKRun` reads a 1-ASYNC event run as an abstract run `KRun` of positions,
   destinations, *Look*s and active robots.
2. `KRun.Edge` is the invariant of Sect. 3 at every time of the run, not only at the *Look*s:
   positions and destinations of a pair lie in one ball of radius `1/2`, and the midpoint condition
   holds unless the other robot has already looked in the current cycle (`KRun.Half`); 1-bounded
   asynchrony is used here.  Every event keeps it (`KRun.Edge.succ`).
3. The hull of positions and destinations never grows (`KRun.hull_antitone`).  If its limit is not a
   point, take the end points `A`, `B` of a diameter: near `A` the height over `A` is at least half
   the squared distance (`KRun.corner_of_diam`), so a robot that sees a robot at distance at least
   `u` gets a destination of height bounded below by a function of `u` (`Rule.far`).
4. Two robots once at distance at most `1/4` keep the invariant for ever (`KRun.edge_of_close`).
   So some robot always sees far (`KRun.exists_far_sight`), its height spreads along the connected
   graph of the pairs that keep the invariant (`Rule.contagion`, `KRun.all_out`), and all the robots
   leave `A`, which is a point of every hull: a contradiction.

**Declared deviations from the source.**
* *Destination.*  The paper goes to the point furthest from the robot in the set `T` of allowed
  targets (p. 132).  The program goes to an explicit point that meets the same restrictions: move
  toward for the distant robots, move around for the others, at most halfway in the local hull.  So
  the paper's own choice of the furthest point is NOT FORMALISED; the row asks for one program.
* *End of the proof.*  Pages 135-136 are not followed.  Two steps were not reproduced here: that a
  robot which left the neighbourhood of a corner stays out when its unit `1_R` (the distance to the
  furthest robot it sees) becomes small, and the effect of robots that are in sight only for a while.
  Step 4 replaces them.  No claim is made that these steps are wrong.
* *Model.*  As declared in `LimitedAsyncModel.lean`: frames are chosen again at every activation,
  the team is any `n ≥ 2`, and a stopped move travels at least `δ` (unknown to the program).

The survey's own row for the variant cannot be bound to `model 1`: its assumption list has no
scheduler value `k-async` (`LimitedAsyncModel.model_assumptions_ne`).

| source | Lean name | status |
|---|---|---|
| [Katreniak2011Convergence] Sect. 4, pp. 131-132, an algorithm with targets in the allowed set | `target`, `program`, `Rule` | DEFINED (explicit choice of the target) |
| pp. 131-132, the furthest point of `T` as the target | none | NOT FORMALISED |
| the program obeys the rule in every frame, for every stopping point | `rule_target` | PROVED |
| Theorems 1 and 2, pp. 130-131 (move toward, move around), for this rule | `Rule.pair`, `KRun.Edge.look` | PROVED |
| Sect. 3.1-3.2, pp. 128-130, the invariant holds for ever | `KRun.edge_init`, `KRun.Edge.succ` | PROVED |
| Theorem 3, p. 132 | `KRun.hull_antitone` | PROVED |
| Theorem 4, p. 132, the limit is a polygon | none | NOT STATED (not needed) |
| Theorem 5, p. 133 (role of), a robot that sees far leaves a corner | `Rule.far` | PROVED (for this rule, by heights) |
| [Kirkpatrick2024Separating] Sect. 5 p. 26, strong neighbours (role of) | `KRun.edge_of_close`, `KRun.strong` | PROVED (for this rule) |
| [Kirkpatrick2024Separating] Lemma 7 p. 28 and the two cases p. 29 (role of) | `Rule.contagion`, `KRun.exists_far_sight`, `KRun.all_out` | PROVED (for this rule) |
| [Katreniak2011Convergence] Theorem 7, p. 135, on abstract runs | `KRun.converges` | PROVED |
| Theorem 7 over `model 1`, every instance | `program_solves` | PROVED |
| the row of the accepted model | `katreniakRow_proved` | PROVED |
| the row for one fixed `δ > 0` | `katreniakRow_at` | PROVED |

The lemmas of the section `Bridge` are those of `GravitationalAsync.lean` for the axes of this
model; that file's imports would exceed the closure budget.

[Katreniak2011Convergence]: https://doi.org/10.1007/978-3-642-22212-2_12
[Kirkpatrick2024Separating]: https://doi.org/10.1007/s00446-024-00463-7
-/

namespace MobilityMatters.Survey.Convergence.LimitedAsyncKatreniak

open MobilityMatters.Plane
open Filter
open scoped RealInnerProductSpace Topology

noncomputable section

/-! ## The target rule, in global coordinates -/

/-- The points a robot at `c i` sees within distance `1`, its own point included. -/
def seenPts {n : ℕ} (c : Config n) (i : Fin n) : Set P :=
  {a | ∃ j, dist (c i) (c j) ≤ 1 ∧ a = c j}

/-- The **distant points** of a set seen from `b`: the points at least half as far from `b` as the
furthest one. -/
def farPts (b : P) (s : Set P) : Set P := {a | a ∈ s ∧ ∀ q ∈ s, dist b q ≤ 2 * dist b a}

/-- **The target rule**: robot `i` goes the fraction `μ ∈ [μ₀, 1/32]` of the way to the point `y`
of the hull of its distant points that is nearest to it (the last clause is what "nearest"
gives). -/
def Rule (μ₀ : ℝ) {n : ℕ} (c : Config n) (i : Fin n) (g : P) : Prop :=
  ∃ y ∈ convexHull ℝ (farPts (c i) (seenPts c i)), ∃ μ : ℝ, μ₀ ≤ μ ∧ μ ≤ 1 / 32 ∧
    g = c i + μ • (y - c i) ∧
    ∀ a ∈ farPts (c i) (seenPts c i), ‖y - c i‖ ^ 2 ≤ ⟪y - c i, a - c i⟫

/-- The hull of the distant points is within distance `1`. -/
theorem far_hull_le {n : ℕ} {c : Config n} {i : Fin n} {y : P}
    (hy : y ∈ convexHull ℝ (farPts (c i) (seenPts c i))) : ‖y - c i‖ ≤ 1 := by
  have h : convexHull ℝ (farPts (c i) (seenPts c i)) ⊆ Metric.closedBall (c i) 1 := by
    refine convexHull_min ?_ (convex_closedBall _ _)
    rintro a ⟨⟨j, hj, rfl⟩, -⟩
    rw [Metric.mem_closedBall, dist_comm]
    exact hj
  have := h hy
  rwa [Metric.mem_closedBall, dist_eq_norm] at this

/-- A move is short: at most `1/32` of the visibility radius. -/
theorem Rule.short {μ₀ : ℝ} (h0 : 0 < μ₀) {n : ℕ} {c : Config n} {i : Fin n} {g : P}
    (h : Rule μ₀ c i g) : dist (c i) g ≤ 1 / 32 := by
  obtain ⟨y, hy, μ, h1, h2, rfl, -⟩ := h
  have hz := far_hull_le hy
  rw [dist_eq_norm, show c i - (c i + μ • (y - c i)) = -(μ • (y - c i)) by abel, norm_neg,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  nlinarith [norm_nonneg (y - c i)]

/-- **The two restrictions of [Katreniak2011Convergence] Theorems 1 and 2** (pp. 130-131), for every
robot `j` in sight: the move toward a distant robot, the move around for the others. -/
theorem Rule.pair {μ₀ : ℝ} (h0 : 0 < μ₀) {n : ℕ} {c : Config n} {i j : Fin n} {g : P}
    (h : Rule μ₀ c i g) (hj : dist (c i) (c j) ≤ 1) :
    ‖(g - c i) - (1 / 4 : ℝ) • (c j - c i)‖ ≤ 1 / 4 ∧
      ‖(g - c i) - (1 / 2 : ℝ) • (c j - c i)‖ ≤ 1 / 2 := by
  have hshort := h.short h0
  obtain ⟨y, hy, μ, h1, h2, rfl, h3⟩ := h
  have hμ : 0 < μ := by linarith
  set z := y - c i with hz
  set v := c j - c i with hv
  have hvn : ‖v‖ ≤ 1 := by rw [hv, ← dist_eq_norm, dist_comm]; exact hj
  rw [add_sub_cancel_left]
  by_cases hf : ∀ q ∈ seenPts c i, dist (c i) q ≤ 2 * dist (c i) (c j)
  · have hin := h3 (c j) ⟨⟨j, hj, rfl⟩, hf⟩
    have hzz := sq_nonneg ‖z‖
    have hvv : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    have key : ∀ k : ℝ, 1 / 4 ≤ k → k ≤ 1 / 2 → ‖μ • z - k • v‖ ≤ k := by
      intro k hk hk'
      have e : ‖μ • z - k • v‖ ^ 2 = μ ^ 2 * ‖z‖ ^ 2 - 2 * (μ * k) * ⟪z, v⟫ + k ^ 2 * ‖v‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
          mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        ring
      have a1 : 2 * (μ * k) * ‖z‖ ^ 2 ≤ 2 * (μ * k) * ⟪z, v⟫ :=
        mul_le_mul_of_nonneg_left hin (by positivity)
      have a2 : μ ^ 2 * ‖z‖ ^ 2 ≤ 2 * (μ * k) * ‖z‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) hzz
      have a3 : k ^ 2 * ‖v‖ ^ 2 ≤ k ^ 2 := by nlinarith [sq_nonneg k]
      exact abs_le_of_sq_le_sq' (by rw [e]; linarith) (by linarith) |>.2
    exact ⟨key _ le_rfl (by norm_num), key _ (by norm_num) le_rfl⟩
  · push Not at hf
    obtain ⟨q, ⟨l, hl, rfl⟩, hq⟩ := hf
    have hvs : ‖v‖ ≤ 1 / 2 := by
      rw [hv, ← dist_eq_norm, dist_comm]; linarith
    have hw : ‖μ • z‖ ≤ 1 / 32 := by
      rw [dist_eq_norm, show c i - (c i + μ • z) = -(μ • z) by abel, norm_neg] at hshort
      exact hshort
    have key : ∀ k : ℝ, 0 ≤ k → ‖μ • z - k • v‖ ≤ 1 / 32 + k * (1 / 2) := by
      intro k hk
      refine (norm_sub_le _ _).trans (add_le_add hw ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk]
      exact mul_le_mul_of_nonneg_left hvs hk
    exact ⟨(key _ (by norm_num)).trans (by norm_num), (key _ (by norm_num)).trans (by norm_num)⟩

/-- The new destination lies in the hull of the robots (Theorem 3, p. 132). -/
theorem Rule.mem_of_convex {μ₀ : ℝ} (h0 : 0 < μ₀) {n : ℕ} {c : Config n} {i : Fin n} {g : P}
    (h : Rule μ₀ c i g) {K : Set P} (hK : Convex ℝ K) (hc : ∀ j, c j ∈ K) : g ∈ K := by
  obtain ⟨y, hy, μ, h1, h2, rfl, -⟩ := h
  have hyK : y ∈ K := by
    refine convexHull_min ?_ hK hy
    rintro a ⟨⟨j, -, rfl⟩, -⟩
    exact hc j
  exact hK.add_smul_sub_mem (hc i) hyK ⟨by linarith, by linarith⟩

/-! ## Heights over a point of the limit hull -/

/-- The **height** of `v` over `A` in the direction of `B` (not normalised). -/
def ht (A B v : P) : ℝ := ⟪v - A, B - A⟫

/-- The height of a point on the line through `x` and `y` is the corresponding affine combination of the heights: for any real `μ`, `ht A B (x + μ • (y - x)) = (1 - μ) * ht A B x + μ * ht A B y`. No sign condition on `μ` is needed. -/
theorem ht_comb (A B x y : P) (μ : ℝ) :
    ht A B (x + μ • (y - x)) = (1 - μ) * ht A B x + μ * ht A B y := by
  unfold ht
  rw [show x + μ • (y - x) - A = (1 - μ) • (x - A) + μ • (y - A) by module, inner_add_left,
    real_inner_smul_left, real_inner_smul_left]

/-- The height of a convex-type combination `a • x + b • y` is the same combination of the heights, whenever the coefficients sum to one (`h : a + b = 1`): `ht A B (a • x + b • y) = a * ht A B x + b * ht A B y`. The coefficients need not be nonnegative. -/
theorem ht_comb' (A B x y : P) {a b : ℝ} (h : a + b = 1) :
    ht A B (a • x + b • y) = a * ht A B x + b * ht A B y := by
  obtain rfl : a = 1 - b := by linarith
  rw [← ht_comb]
  congr 1
  module

/-- The superlevel set `{v | κ ≤ ht A B v}` of the height `ht A B` is convex over `ℝ`: a combination `a • x + b • y` with `a + b = 1` and `a, b ≥ 0` of two points of height at least `κ` again has height at least `κ`, by `ht_comb'`. -/
theorem convex_ht_ge (A B : P) (κ : ℝ) : Convex ℝ {v | κ ≤ ht A B v} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at *
  rw [ht_comb' A B x y hab]
  have e : a * κ + b * κ = κ := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- The strict superlevel set `{v | κ < ht A B v}` of the height `ht A B` is convex over `ℝ`: a combination `a • x + b • y` with `a + b = 1` and `a, b ≥ 0` of two points of height strictly greater than `κ` again has height strictly greater than `κ`, by `ht_comb'`. -/
theorem convex_ht_gt (A B : P) (κ : ℝ) : Convex ℝ {v | κ < ht A B v} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at *
  rw [ht_comb' A B x y hab]
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    simpa using hy
  · have e : a * κ + b * κ = κ := by rw [← add_mul, hab, one_mul]
    linarith [mul_lt_mul_of_pos_left hx ha, mul_le_mul_of_nonneg_left hy.le hb]

/-- The sublevel set `{v | ht A B v ≤ κ}` of the height `ht A B` is convex over `ℝ`: a combination `a • x + b • y` with `a + b = 1` and `a, b ≥ 0` of two points of height at most `κ` again has height at most `κ`, by `ht_comb'`. -/
theorem convex_ht_le (A B : P) (κ : ℝ) : Convex ℝ {v | ht A B v ≤ κ} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at *
  rw [ht_comb' A B x y hab]
  have e : a * κ + b * κ = κ := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/-- The height of the base point `A` itself is `0`: `ht A B A = 0`, since `A - A = 0`. -/
theorem ht_self (A B : P) : ht A B A = 0 := by simp [ht]

/-- **A robot that sees far leaves `A`** (the role of [Katreniak2011Convergence] Theorem 5, p. 133):
if every robot has height at least `|c j - A|² / 2 - η` and robot `i` sees a robot at distance at
least `u`, its new destination has height at least `μ₀ u² / 32 - η`. -/
theorem Rule.far {μ₀ : ℝ} (h0 : 0 < μ₀) {n : ℕ} {c : Config n} {i : Fin n} {g A B : P}
    (h : Rule μ₀ c i g) {η u : ℝ} (hu : 0 ≤ u)
    (hreg : ∀ j, ‖c j - A‖ ^ 2 / 2 ≤ ht A B (c j) + η)
    (hsee : ∃ j, dist (c i) (c j) ≤ 1 ∧ u ≤ dist (c i) (c j)) :
    μ₀ * u ^ 2 / 32 - η ≤ ht A B g := by
  obtain ⟨y, hy, μ, h1, h2, rfl, -⟩ := h
  obtain ⟨j, hj1, hj2⟩ := hsee
  rw [ht_comb]
  have hu2 := sq_nonneg u
  have hlow : ∀ l, u / 4 ≤ ‖c l - A‖ → u ^ 2 / 32 - η ≤ ht A B (c l) := by
    intro l hl
    have := hreg l
    nlinarith
  have hall : ∀ l, -η ≤ ht A B (c l) := fun l => by
    have := hreg l
    nlinarith [sq_nonneg ‖c l - A‖]
  have hb := hall i
  by_cases hc : ‖c i - A‖ ≤ u / 4
  · have hyA : u ^ 2 / 32 - η ≤ ht A B y := by
      refine convexHull_min ?_ (convex_ht_ge A B _) hy
      rintro a ⟨⟨l, -, rfl⟩, hl⟩
      refine hlow l ?_
      have h3 := hl (c j) ⟨j, hj1, rfl⟩
      have h4 := dist_triangle (c i) A (c l)
      rw [dist_eq_norm (c i) A, dist_comm A, dist_eq_norm (c l) A] at h4
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h1 hu2]
  · have hbA := hlow i (not_le.mp hc).le
    have hyA : -η ≤ ht A B y := by
      refine convexHull_min ?_ (convex_ht_ge A B _) hy
      rintro a ⟨⟨l, -, rfl⟩, -⟩
      exact hall l
    nlinarith [mul_le_mul_of_nonneg_right h1 hu2, mul_le_mul_of_nonneg_right h2 hu2]

/-- **Height is contagious** ([Kirkpatrick2024Separating] Lemma 7, p. 28, for this rule): a robot that
sees a robot of height at least `κ` gets a destination whose height is bounded below. -/
theorem Rule.contagion {μ₀ : ℝ} (h0 : 0 < μ₀) {n : ℕ} {c : Config n} {i j : Fin n} {g A B : P}
    (h : Rule μ₀ c i g) {η κ : ℝ} (hη : 0 ≤ η) (hκ : 0 < κ) (hAB : 0 < ‖B - A‖)
    (hreg : ∀ j, ‖c j - A‖ ^ 2 / 2 ≤ ht A B (c j) + η)
    (hj : dist (c i) (c j) ≤ 1) (hκj : κ ≤ ht A B (c j)) :
    min (κ / 4) (μ₀ * (κ / (2 * ‖B - A‖)) ^ 2 / 32) - η ≤ ht A B g := by
  by_cases hc : κ / 2 ≤ ht A B (c i)
  · have hyA : ∀ y ∈ convexHull ℝ (farPts (c i) (seenPts c i)), -η ≤ ht A B y := by
      intro y hy
      refine convexHull_min ?_ (convex_ht_ge A B _) hy
      rintro a ⟨⟨l, -, rfl⟩, -⟩
      have := hreg l
      simp only [Set.mem_ofPred_eq]
      nlinarith [sq_nonneg ‖c l - A‖]
    obtain ⟨y, hy, μ, h1, h2, rfl, -⟩ := h
    rw [ht_comb]
    have := hyA y hy
    have hm := min_le_left (κ / 4) (μ₀ * (κ / (2 * ‖B - A‖)) ^ 2 / 32)
    nlinarith
  · have hlip : ht A B (c j) - ht A B (c i) ≤ dist (c i) (c j) * ‖B - A‖ := by
      unfold ht
      rw [← inner_sub_left, show c j - A - (c i - A) = c j - c i by abel, dist_comm, dist_eq_norm]
      exact real_inner_le_norm _ _
    have hd : κ / (2 * ‖B - A‖) ≤ dist (c i) (c j) := by
      rw [div_le_iff₀ (by positivity)]
      linarith [not_le.mp hc]
    have := h.far h0 (by positivity) hreg ⟨j, hj, hd⟩
    exact (sub_le_sub_right (min_le_right _ _) η).trans this

/-! ## Abstract runs -/

/-- An **abstract 1-ASYNC run** of the rule: positions, destinations, the robot that looks at each
time, and the robots inside a cycle. -/
structure KRun (n : ℕ) (μ₀ : ℝ) where
  /-- the positions -/
  x : ℕ → Config n
  /-- the destinations -/
  γ : ℕ → Config n
  /-- the robot that looks at each time, if any -/
  looker : ℕ → Option (Fin n)
  /-- the robots inside a cycle -/
  act : ℕ → Fin n → Prop
  act_init : ∀ i, ¬ act 0 i
  /-- a waiting robot is at its destination -/
  idle : ∀ t i, ¬ act t i → γ t i = x t i
  look_x : ∀ t i, looker t = some i → x (t + 1) = x t
  /-- only a waiting robot looks -/
  look_idle : ∀ t i, looker t = some i → ¬ act t i
  look_act : ∀ t i, looker t = some i → ∀ j, act (t + 1) j → j = i ∨ act t j
  look_other : ∀ t i j, looker t = some i → j ≠ i → γ (t + 1) j = γ t j
  look_rule : ∀ t i, looker t = some i → Rule μ₀ (x t) i (γ (t + 1) i)
  move_γ : ∀ t, looker t = none → γ (t + 1) = γ t
  move_seg : ∀ t, looker t = none → ∀ i, x (t + 1) i ∈ segment ℝ (x t i) (γ t i)
  move_act : ∀ t, looker t = none → ∀ j, act (t + 1) j → act t j
  /-- **1-bounded asynchrony**: inside a cycle of `i` another robot looks at most once -/
  bounded : ∀ i j a s t, i ≠ j → looker a = some i → (∀ u, a < u → u ≤ t → act u i) →
    a < s → s < t → looker s = some j → looker t ≠ some j

namespace KRun

variable {n : ℕ} {μ₀ : ℝ}

/-- **Fairness**: every robot ends infinitely many cycles. -/
def Fair (r : KRun n μ₀) : Prop := ∀ i T, ∃ t ≥ T, r.act t i ∧ ¬ r.act (t + 1) i

/-- A robot inside a cycle has looked, and has been inside the cycle since. -/
theorem act_start (r : KRun n μ₀) (i : Fin n) : ∀ t, r.act t i →
    ∃ a < t, r.looker a = some i ∧ ∀ u, a < u → u ≤ t → r.act u i := by
  intro t
  induction t with
  | zero => exact fun h => absurd h (r.act_init i)
  | succ t ih =>
    intro h
    have ext : r.act t i → ∃ a < t + 1, r.looker a = some i ∧ ∀ u, a < u → u ≤ t + 1 → r.act u i := by
      intro h'
      obtain ⟨a, h1, h2, h3⟩ := ih h'
      refine ⟨a, by omega, h2, fun u hu hu' => ?_⟩
      rcases Nat.lt_or_ge t u with hlt | hge
      · obtain rfl : u = t + 1 := by omega
        exact h
      · exact h3 u hu hge
    cases hl : r.looker t with
    | none => exact ext (r.move_act t hl i h)
    | some k =>
      rcases r.look_act t k hl i h with rfl | h'
      · refine ⟨t, by omega, hl, fun u hu hu' => ?_⟩
        obtain rfl : u = t + 1 := by omega
        exact h
      · exact ext h'

/-- In a fair run `r` (`hf : r.Fair`, every robot completes infinitely many cycles), every robot `i` looks again at or after any given time `T`: there is `t ≥ T` with `r.looker t = some i`. -/
theorem exists_look (r : KRun n μ₀) (hf : r.Fair) (i : Fin n) (T : ℕ) :
    ∃ t ≥ T, r.looker t = some i := by
  obtain ⟨t₁, h1, -, h2⟩ := hf i T
  obtain ⟨t₂, h3, h4, -⟩ := hf i (t₁ + 1)
  obtain ⟨a, h5, h6, h7⟩ := r.act_start i t₂ h4
  refine ⟨a, ?_, h6⟩
  by_contra hlt
  exact h2 (h7 (t₁ + 1) (by omega) h3)

/-- Robot `j` has looked inside the current cycle of robot `i`. -/
def Flag (r : KRun n μ₀) (i j : Fin n) (t : ℕ) : Prop :=
  ∃ a s, a < s ∧ s < t ∧ r.looker a = some i ∧ r.looker s = some j ∧
    ∀ u, a < u → u ≤ t → r.act u i

/-- If `h : r.Flag i j t` — robot `j` has already looked inside the current cycle of `i` — and `i ≠ j`, then `j` cannot look at time `t` itself: `r.looker t ≠ some j`, by the 1-bounded asynchrony condition `r.bounded`. -/
theorem Flag.not_look {r : KRun n μ₀} {i j : Fin n} {t : ℕ} (h : r.Flag i j t) (hij : i ≠ j) :
    r.looker t ≠ some j := by
  obtain ⟨a, s, h1, h2, h3, h4, h5⟩ := h
  exact r.bounded i j a s t hij h3 h5 h1 h2 h4

/-- The flag persists for one step while `i` stays inside its cycle: if `h : r.Flag i j t` and `r.act (t + 1) i`, then `r.Flag i j (t + 1)`, with the same witnesses `a` and `s`. -/
theorem Flag.succ {r : KRun n μ₀} {i j : Fin n} {t : ℕ} (h : r.Flag i j t)
    (ha : r.act (t + 1) i) : r.Flag i j (t + 1) := by
  obtain ⟨a, s, h1, h2, h3, h4, h5⟩ := h
  refine ⟨a, s, h1, by omega, h3, h4, fun u hu hu' => ?_⟩
  rcases Nat.lt_or_ge t u with hlt | hge
  · obtain rfl : u = t + 1 := by omega
    exact ha
  · exact h5 u hu hge

/-- A look by `j` at time `t` becomes a flag for `i` at the next time: if `i ≠ j`, `r.looker t = some j`, and `i` is still inside its cycle at `t + 1` (`r.act (t + 1) i`), then `r.Flag i j (t + 1)`. -/
theorem flag_new (r : KRun n μ₀) {i j : Fin n} {t : ℕ} (hij : i ≠ j) (hl : r.looker t = some j)
    (ha : r.act (t + 1) i) : r.Flag i j (t + 1) := by
  have hat : r.act t i := (r.look_act t j hl i ha).resolve_left hij
  obtain ⟨a, h1, h2, h3⟩ := r.act_start i t hat
  refine ⟨a, t, h1, by omega, h2, hl, fun u hu hu' => ?_⟩
  rcases Nat.lt_or_ge t u with hlt | hge
  · obtain rfl : u = t + 1 := by omega
    exact ha
  · exact h3 u hu hge

/-! ## The pair invariant (Sect. 3) -/

/-- The distance condition of the invariant ([Katreniak2011Convergence] p. 128): the midpoint of the
position of `i` and the destination of `j` is within `1/2` of the destination of `i`; or `j` has
looked in the current cycle of `i`, and then cannot look again before `i` ends it. -/
def Half (r : KRun n μ₀) (i j : Fin n) (t : ℕ) : Prop :=
  dist (r.x t i) (r.γ t i + r.γ t i - r.γ t j) ≤ 1 ∨ r.Flag i j t

/-- **The connectivity invariant** of a pair, at every time. -/
structure Edge (r : KRun n μ₀) (p q : Fin n) (t : ℕ) : Prop where
  ball : ∃ C : P, dist (r.x t p) C ≤ 1 / 2 ∧ dist (r.x t q) C ≤ 1 / 2 ∧
    dist (r.γ t p) C ≤ 1 / 2 ∧ dist (r.γ t q) C ≤ 1 / 2
  left : r.Half p q t
  right : r.Half q p t

/-- The pair invariant `r.Edge p q t` is symmetric in the two robots: it gives `r.Edge q p t`, by swapping the two positions and the two destinations in the common centre `C` of the `ball` component and interchanging the two `Half` components. -/
theorem Edge.symm {r : KRun n μ₀} {p q : Fin n} {t : ℕ} (h : r.Edge p q t) : r.Edge q p t := by
  obtain ⟨⟨C, h1, h2, h3, h4⟩, h5, h6⟩ := h
  exact ⟨⟨C, h2, h1, h4, h3⟩, h6, h5⟩

/-- Robots satisfying the pair invariant at time `t` are within visibility distance: if `h : r.Edge p q t`, then `dist (r.x t p) (r.x t q) ≤ 1`. This follows from the `ball` component, which puts both positions within `1/2` of one centre `C`, and the triangle inequality. -/
theorem Edge.dist_le {r : KRun n μ₀} {p q : Fin n} {t : ℕ} (h : r.Edge p q t) :
    dist (r.x t p) (r.x t q) ≤ 1 := by
  obtain ⟨⟨C, h1, h2, -, -⟩, -, -⟩ := h
  linarith [dist_triangle_right (r.x t p) (r.x t q) C]

theorem dist_refl_eq (a b : P) : dist a (a + a - b) = dist a b := by
  rw [dist_eq_norm, dist_eq_norm, ← norm_neg]
  congr 1
  abel

/-- The invariant when the destinations of the pair stay. -/
theorem Edge.keep {r : KRun n μ₀} {p q : Fin n} {t : ℕ} (h : r.Edge p q t)
    (hp : r.γ (t + 1) p = r.γ t p) (hq : r.γ (t + 1) q = r.γ t q)
    (xp : r.x (t + 1) p ∈ segment ℝ (r.x t p) (r.γ t p))
    (xq : r.x (t + 1) q ∈ segment ℝ (r.x t q) (r.γ t q)) : r.Edge p q (t + 1) := by
  obtain ⟨⟨C, h1, h2, h3, h4⟩, h5, h6⟩ := h
  have hpq : dist (r.γ t p) (r.γ t q) ≤ 1 := by
    linarith [dist_triangle_right (r.γ t p) (r.γ t q) C]
  have half : ∀ i j, r.γ (t + 1) i = r.γ t i → r.γ (t + 1) j = r.γ t j →
      r.x (t + 1) i ∈ segment ℝ (r.x t i) (r.γ t i) → dist (r.γ t i) (r.γ t j) ≤ 1 →
      r.Half i j t → r.Half i j (t + 1) := by
    intro i j hi hj xi hd hh
    unfold Half
    rw [hi, hj]
    rcases hh with hh | hh
    · left
      exact (convex_closedBall (r.γ t i + r.γ t i - r.γ t j) 1).segment_subset
        (Metric.mem_closedBall.2 hh) (Metric.mem_closedBall.2 (by rw [dist_refl_eq]; exact hd)) xi
    · by_cases ha : r.act (t + 1) i
      · exact Or.inr (hh.succ ha)
      · left
        rw [← r.idle _ _ ha, hi, dist_refl_eq]
        exact hd
  refine ⟨⟨C, ?_, ?_, by rw [hp]; exact h3, by rw [hq]; exact h4⟩,
    half p q hp hq xp hpq h5, half q p hq hp xq (by rw [dist_comm]; exact hpq) h6⟩
  · exact (convex_closedBall C (1 / 2)).segment_subset (Metric.mem_closedBall.2 h1)
      (Metric.mem_closedBall.2 h3) xp
  · exact (convex_closedBall C (1 / 2)).segment_subset (Metric.mem_closedBall.2 h2)
      (Metric.mem_closedBall.2 h4) xq

/-- **Theorems 1 and 2** ([Katreniak2011Convergence] pp. 130-131): the *Look* of a robot of the pair
keeps the invariant. -/
theorem Edge.look {r : KRun n μ₀} (h0 : 0 < μ₀) {p q : Fin n} {t : ℕ} (h : r.Edge p q t)
    (hpq : p ≠ q) (hl : r.looker t = some p) : r.Edge p q (t + 1) := by
  have hd := h.dist_le
  obtain ⟨-, -, h6⟩ := h
  have hx := r.look_x t p hl
  have hγq := r.look_other t p q hl hpq.symm
  have hidle := r.idle t p (r.look_idle t p hl)
  obtain ⟨f1, f2⟩ := (r.look_rule t p hl).pair h0 hd
  have h6' : dist (r.x t q) (r.γ t q + r.γ t q - r.x t p) ≤ 1 := by
    rcases h6 with h6 | h6
    · rwa [hidle] at h6
    · exact absurd hl (h6.not_look hpq.symm)
  set b := r.x t p with hb
  set a := r.x t q with ha
  set e := r.γ t q with he
  set g := r.γ (t + 1) p with hg
  have hab : ‖a - b‖ ≤ 1 := by rw [← dist_eq_norm, dist_comm]; exact hd
  have hhalf : ‖(1 / 2 : ℝ) • (a - b)‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
  have heC : ‖e - (b + (1 / 2 : ℝ) • (a - b))‖ ≤ 1 / 2 := by
    rw [show e - (b + (1 / 2 : ℝ) • (a - b)) = -((1 / 2 : ℝ) • (a - (e + e - b))) by module,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), ← dist_eq_norm]
    linarith
  have hgC : dist g (b + (1 / 2 : ℝ) • (a - b)) ≤ 1 / 2 := by
    rw [dist_eq_norm, show g - (b + (1 / 2 : ℝ) • (a - b)) = g - b - (1 / 2 : ℝ) • (a - b) by abel]
    exact f2
  have hge : dist g e ≤ 1 := by
    have := dist_triangle_right g e (b + (1 / 2 : ℝ) • (a - b))
    rw [dist_eq_norm e] at this
    linarith
  refine ⟨⟨b + (1 / 2 : ℝ) • (a - b), ?_, ?_, hgC, ?_⟩, ?_, ?_⟩
  · rw [hx, ← hb, dist_eq_norm, show b - (b + (1 / 2 : ℝ) • (a - b)) = -((1 / 2 : ℝ) • (a - b)) by abel,
      norm_neg]
    exact hhalf
  · rw [hx, ← ha, dist_eq_norm,
      show a - (b + (1 / 2 : ℝ) • (a - b)) = (1 / 2 : ℝ) • (a - b) by module]
    exact hhalf
  · rw [hγq, dist_eq_norm]; exact heC
  · left
    rw [hx, hγq, ← hb, ← hg, dist_eq_norm,
      show b - (g + g - e) = -((2 : ℝ) • (g - b - (1 / 4 : ℝ) • (a - b))) +
        (e - (b + (1 / 2 : ℝ) • (a - b))) by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith
  · by_cases hact : r.act (t + 1) q
    · exact Or.inr (r.flag_new hpq.symm hl hact)
    · left
      rw [← r.idle _ _ hact, dist_refl_eq, hγq, dist_comm]
      exact hge

/-- **The invariant is preserved by every event.** -/
theorem Edge.succ {r : KRun n μ₀} (h0 : 0 < μ₀) {p q : Fin n} {t : ℕ} (h : r.Edge p q t)
    (hpq : p ≠ q) : r.Edge p q (t + 1) := by
  cases hl : r.looker t with
  | none =>
    exact h.keep (by rw [r.move_γ t hl]) (by rw [r.move_γ t hl]) (r.move_seg t hl p)
      (r.move_seg t hl q)
  | some k =>
    by_cases hp : k = p
    · subst hp; exact h.look h0 hpq hl
    by_cases hq : k = q
    · subst hq; exact (h.symm.look h0 hpq.symm hl).symm
    refine h.keep (r.look_other t k p hl (Ne.symm hp)) (r.look_other t k q hl (Ne.symm hq)) ?_ ?_
    · rw [r.look_x t k hl]; exact left_mem_segment ℝ _ _
    · rw [r.look_x t k hl]; exact left_mem_segment ℝ _ _

theorem Edge.of_le {r : KRun n μ₀} (h0 : 0 < μ₀) {p q : Fin n} {s t : ℕ} (h : r.Edge p q s)
    (hpq : p ≠ q) (hst : s ≤ t) : r.Edge p q t := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact ih.succ h0 hpq

/-- A robot is always close to its destination. -/
theorem short (r : KRun n μ₀) (h0 : 0 < μ₀) (t : ℕ) (i : Fin n) :
    dist (r.x t i) (r.γ t i) ≤ 1 / 32 := by
  induction t with
  | zero => rw [r.idle 0 i (r.act_init i), dist_self]; norm_num
  | succ t ih =>
    cases hl : r.looker t with
    | none =>
      rw [r.move_γ t hl]
      exact (convex_closedBall (r.γ t i) (1 / 32)).segment_subset (Metric.mem_closedBall.2 ih)
        (Metric.mem_closedBall_self (by norm_num)) (r.move_seg t hl i)
    | some k =>
      by_cases hk : i = k
      · subst hk; rw [r.look_x t i hl]; exact (r.look_rule t i hl).short h0
      · rw [r.look_x t k hl, r.look_other t k i hl hk]; exact ih

/-- **Close robots become strong neighbours** ([Kirkpatrick2024Separating] Sect. 5, p. 26, with `1/4`
for `V/2`): two robots at distance at most `1/4` satisfy the invariant. -/
theorem edge_of_close (r : KRun n μ₀) (h0 : 0 < μ₀) {p q : Fin n} {t : ℕ}
    (h : dist (r.x t p) (r.x t q) ≤ 1 / 4) : r.Edge p q t := by
  have hp := r.short h0 t p
  have hq := r.short h0 t q
  have half : ∀ i j, dist (r.x t i) (r.x t j) ≤ 1 / 4 → r.Half i j t := by
    intro i j hij
    left
    have hi := r.short h0 t i
    have hj := r.short h0 t j
    have h1 : dist (r.γ t i) (r.γ t i + r.γ t i - r.γ t j) ≤ 1 / 32 + 1 / 4 + 1 / 32 := by
      rw [dist_refl_eq]
      have := dist_triangle4 (r.γ t i) (r.x t i) (r.x t j) (r.γ t j)
      rw [dist_comm (r.γ t i) (r.x t i)] at this
      linarith
    linarith [dist_triangle (r.x t i) (r.γ t i) (r.γ t i + r.γ t i - r.γ t j)]
  refine ⟨⟨r.x t p, by rw [dist_self]; norm_num, by rw [dist_comm]; linarith,
    by rw [dist_comm]; linarith, ?_⟩, half p q h, half q p (by rw [dist_comm]; exact h)⟩
  have := dist_triangle (r.x t p) (r.x t q) (r.γ t q)
  rw [dist_comm]
  linarith

/-- The invariant holds for every pair in sight at the start (p. 128). -/
theorem edge_init (r : KRun n μ₀) {p q : Fin n} (h : dist (r.x 0 p) (r.x 0 q) ≤ 1) :
    r.Edge p q 0 := by
  have hp := r.idle 0 p (r.act_init p)
  have hq := r.idle 0 q (r.act_init q)
  have m1 : dist (r.x 0 p) (midpoint ℝ (r.x 0 p) (r.x 0 q)) ≤ 1 / 2 := by
    rw [dist_left_midpoint, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
  have m2 : dist (r.x 0 q) (midpoint ℝ (r.x 0 p) (r.x 0 q)) ≤ 1 / 2 := by
    rw [dist_right_midpoint, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
  refine ⟨⟨_, m1, m2, by rw [hp]; exact m1, by rw [hq]; exact m2⟩, Or.inl ?_, Or.inl ?_⟩
  · rw [hp, hq, dist_refl_eq]; exact h
  · rw [hp, hq, dist_refl_eq, dist_comm]; exact h

/-! ## The hull of positions and destinations (Theorem 3) -/

/-- The hull `S(t)` of all positions and all destinations ([Katreniak2011Convergence] p. 132). -/
def hull (r : KRun n μ₀) (t : ℕ) : Set P :=
  convexHull ℝ (Set.range (r.x t) ∪ Set.range (r.γ t))

theorem x_mem_hull (r : KRun n μ₀) (t : ℕ) (i : Fin n) : r.x t i ∈ r.hull t :=
  subset_convexHull ℝ _ (Or.inl ⟨i, rfl⟩)

theorem γ_mem_hull (r : KRun n μ₀) (t : ℕ) (i : Fin n) : r.γ t i ∈ r.hull t :=
  subset_convexHull ℝ _ (Or.inr ⟨i, rfl⟩)

theorem hull_subset (r : KRun n μ₀) {t : ℕ} {K : Set P} (hK : Convex ℝ K)
    (hx : ∀ i, r.x t i ∈ K) (hγ : ∀ i, r.γ t i ∈ K) : r.hull t ⊆ K := by
  refine convexHull_min ?_ hK
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact hx i
  · exact hγ i

/-- **Theorem 3** ([Katreniak2011Convergence] p. 132): the hull never grows. -/
theorem hull_antitone (r : KRun n μ₀) (h0 : 0 < μ₀) : Antitone r.hull := by
  refine antitone_nat_of_succ_le fun t => ?_
  have hK : Convex ℝ (r.hull t) := convex_convexHull ℝ _
  cases hl : r.looker t with
  | none =>
    refine r.hull_subset hK (fun i => ?_) fun i => ?_
    · exact hK.segment_subset (r.x_mem_hull t i) (r.γ_mem_hull t i) (r.move_seg t hl i)
    · rw [r.move_γ t hl]; exact r.γ_mem_hull t i
  | some k =>
    refine r.hull_subset hK (fun i => ?_) fun i => ?_
    · rw [r.look_x t k hl]; exact r.x_mem_hull t i
    · by_cases hk : i = k
      · subst hk; exact (r.look_rule t i hl).mem_of_convex h0 hK (r.x_mem_hull t)
      · rw [r.look_other t k i hl hk]; exact r.γ_mem_hull t i

theorem isCompact_hull (r : KRun n μ₀) (t : ℕ) : IsCompact (r.hull t) :=
  Set.Finite.isCompact_convexHull ℝ ((Set.finite_range _).union (Set.finite_range _))

/-- A neighbourhood of the limit hull contains the hull from some time on. -/
theorem hull_eventually (r : KRun n μ₀) (h0 : 0 < μ₀) {U : Set P} (hU : IsOpen U)
    (h : ⋂ t, r.hull t ⊆ U) : ∀ᶠ t in atTop, r.hull t ⊆ U := by
  obtain ⟨T, hT⟩ := exists_subset_nhds_of_isCompact' (V := r.hull)
    (directed_of_isDirected_le fun _ _ h => r.hull_antitone h0 h) r.isCompact_hull
    (fun t => (r.isCompact_hull t).isClosed) (hU.mem_nhdsSet.2 h)
  filter_upwards [eventually_ge_atTop T] with t ht
  exact (r.hull_antitone h0 ht).trans hT

/-! ## The strong-neighbour graph -/

/-- The **strong neighbours**: the pairs that satisfy the invariant at some time, and so for ever
([Kirkpatrick2024Separating] Sect. 5, p. 26). -/
def strong (r : KRun n μ₀) : SimpleGraph (Fin n) where
  Adj p q := p ≠ q ∧ ∃ t, r.Edge p q t
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ => Edge.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem strong_eventually (r : KRun n μ₀) (h0 : 0 < μ₀) :
    ∀ᶠ t in atTop, ∀ p q, r.strong.Adj p q → dist (r.x t p) (r.x t q) ≤ 1 := by
  rw [eventually_all]; intro p
  rw [eventually_all]; intro q
  by_cases h : r.strong.Adj p q
  · obtain ⟨hne, s, hs⟩ := h
    filter_upwards [eventually_ge_atTop s] with t ht _
    exact (hs.of_le h0 hne ht).dist_le
  · exact Eventually.of_forall fun _ h' => absurd h' h

/-- Robots that are not strong neighbours are never close. -/
theorem far_of_not_strong (r : KRun n μ₀) (h0 : 0 < μ₀) {p q : Fin n} (hne : p ≠ q)
    (h : ¬ r.strong.Adj p q) (t : ℕ) : 1 / 4 < dist (r.x t p) (r.x t q) := by
  by_contra hc
  exact h ⟨hne, t, r.edge_of_close h0 (not_lt.mp hc)⟩

theorem strong_connected (r : KRun n μ₀)
    (h : (Survey.Scattering.visibilityGraph 1 (r.x 0)).Connected) : r.strong.Connected := by
  refine h.mono ?_
  rintro p q ⟨hne, h | h⟩
  · exact ⟨hne, 0, r.edge_init h⟩
  · exact ⟨hne, 0, (r.edge_init h).symm⟩

/-- A connected graph that is not complete has a vertex with two neighbours that are not
adjacent. -/
theorem exists_open_pair {G : SimpleGraph (Fin n)} (hG : G.Connected) {p q : Fin n} (hne : p ≠ q)
    (hpq : ¬ G.Adj p q) : ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ y ≠ z ∧ ¬ G.Adj y z := by
  by_contra hcon
  have hcl : ∀ x y z, G.Adj x y → G.Adj x z → y ≠ z → G.Adj y z := by
    intro x y z h1 h2 h3
    by_contra h4
    exact hcon ⟨x, y, z, h1, h2, h3, h4⟩
  have key : ∀ (u v : Fin n) (_ : G.Walk u v), u = v ∨ G.Adj u v := by
    intro u v w
    induction w with
    | nil => exact Or.inl rfl
    | @cons a b c hab _ ih =>
      rcases ih with rfl | h
      · exact Or.inr hab
      · by_cases hac : a = c
        · exact Or.inl hac
        · exact Or.inr (hcl b a c hab.symm h hac)
  obtain ⟨w⟩ := hG.preconnected p q
  exact (key p q w).elim hne hpq

/-! ## All robots leave a corner of the limit hull -/

/-- The setting at a corner `A` of the limit hull, seen from `B`: `A` is always in the hull, and
heights over `A` are from below at least half the squared distance, up to any `η > 0`. -/
structure Corner (r : KRun n μ₀) (A B : P) : Prop where
  pos : 0 < ‖B - A‖
  mem : ∀ t, A ∈ r.hull t
  reg : ∀ η > 0, ∀ᶠ t in atTop, ∀ v ∈ r.hull t, ‖v - A‖ ^ 2 / 2 ≤ ht A B v + η

/-- The end points of a diameter of the limit hull are corners. -/
theorem corner_of_diam (r : KRun n μ₀) (h0 : 0 < μ₀) {A B : P} (hA : A ∈ ⋂ t, r.hull t)
    (hne : 0 < dist A B) (hmax : ∀ v ∈ ⋂ t, r.hull t, dist v B ≤ dist A B) : r.Corner A B := by
  refine ⟨by rwa [← dist_eq_norm, dist_comm], fun t => Set.mem_iInter.1 hA t, fun η hη => ?_⟩
  have hc : Continuous fun v : P => ht A B v + η - ‖v - A‖ ^ 2 / 2 := by
    unfold ht; fun_prop
  have hsub : ⋂ t, r.hull t ⊆ {v | 0 < ht A B v + η - ‖v - A‖ ^ 2 / 2} := by
    intro v hv
    have h1 := hmax v hv
    rw [dist_eq_norm, dist_comm, dist_eq_norm] at h1
    have h2 : ‖v - B‖ ^ 2 ≤ ‖B - A‖ ^ 2 := by
      nlinarith [norm_nonneg (v - B), norm_nonneg (B - A)]
    rw [show v - B = v - A - (B - A) by abel, norm_sub_sq_real] at h2
    simp only [Set.mem_ofPred_eq, ht]
    linarith
  filter_upwards [r.hull_eventually h0 (isOpen_lt continuous_const hc) hsub] with t ht v hv
  have := ht hv
  simp only [Set.mem_ofPred_eq] at this
  linarith

/-- Robot `i` is out of the corner: from some time on its position and its destination have height
at least `κ`. -/
def Out (r : KRun n μ₀) (A B : P) (κ : ℝ) (i : Fin n) : Prop :=
  ∀ᶠ t in atTop, κ ≤ ht A B (r.x t i) ∧ κ ≤ ht A B (r.γ t i)

/-- A property of the position and the destination of `i` that a *Look* of `i` establishes and
every event keeps holds from some time on. -/
theorem out_of_looks (r : KRun n μ₀) (hf : r.Fair) {A B : P} {κ : ℝ} {i : Fin n}
    (h : ∀ᶠ t in atTop, r.looker t = some i → κ ≤ ht A B (r.γ (t + 1) i)) : r.Out A B κ i := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 h
  obtain ⟨t₁, h1, hl1⟩ := r.exists_look hf i T
  have hγ : ∀ t ≥ t₁ + 1, κ ≤ ht A B (r.γ t i) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hT t₁ h1 hl1
    | succ t ht ih =>
      cases hl : r.looker t with
      | none => rw [r.move_γ t hl]; exact ih
      | some k =>
        by_cases hk : i = k
        · subst hk; exact hT t (by omega) hl
        · rw [r.look_other t k i hl hk]; exact ih
  obtain ⟨t₂, h2, -, hidle⟩ := hf i (t₁ + 1)
  filter_upwards [eventually_ge_atTop (t₂ + 1)] with t ht
  refine ⟨?_, hγ t (by omega)⟩
  induction t, ht using Nat.le_induction with
  | base => rw [← r.idle _ _ hidle]; exact hγ _ (by omega)
  | succ t ht ih =>
    cases hl : r.looker t with
    | none =>
      exact (convex_ht_ge A B κ).segment_subset ih (hγ t (by omega)) (r.move_seg t hl i)
    | some k => rw [r.look_x t k hl]; exact ih

/-- **A corner always has a robot near it** (a position, not only a destination). -/
theorem Corner.near {r : KRun n μ₀} (h0 : 0 < μ₀) (hf : r.Fair) {A B : P} (hC : r.Corner A B)
    {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ t in atTop, ∃ p, dist (r.x t p) A ≤ ρ := by
  set η := ρ ^ 2 / 4 with hη
  have hηp : 0 < η := by positivity
  have key : ∀ i, ∀ᶠ t in atTop, ht A B (r.γ t i) ≤ 0 → ht A B (r.x t i) ≤ η := by
    intro i
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hC.reg η hηp)
    obtain ⟨t₁, h1, hl1⟩ := r.exists_look hf i T
    have look : ∀ t ≥ T, r.looker t = some i →
        ht A B (r.γ (t + 1) i) ≤ 0 → ht A B (r.x (t + 1) i) ≤ η := by
      intro t htT hl hγ
      rw [r.look_x t i hl]
      obtain ⟨y, hy, μ, m1, m2, hg, -⟩ := r.look_rule t i hl
      rw [hg, ht_comb] at hγ
      have hyA : -η ≤ ht A B y := by
        refine convexHull_min ?_ (convex_ht_ge A B _) hy
        rintro a ⟨⟨l, -, rfl⟩, -⟩
        have := hT t htT _ (r.x_mem_hull t l)
        simp only [Set.mem_ofPred_eq]
        nlinarith [sq_nonneg ‖r.x t l - A‖]
      by_contra hcon
      nlinarith [not_le.mp hcon]
    filter_upwards [eventually_ge_atTop (t₁ + 1)] with t ht
    induction t, ht using Nat.le_induction with
    | base => exact look t₁ h1 hl1
    | succ t ht ih =>
      cases hl : r.looker t with
      | none =>
        rw [r.move_γ t hl]
        intro hγ
        exact (convex_ht_le A B η).segment_subset (ih hγ) (hγ.trans hηp.le) (r.move_seg t hl i)
      | some k =>
        by_cases hk : i = k
        · subst hk; exact look t (by omega) hl
        · rw [r.look_other t k i hl hk, r.look_x t k hl]; exact ih
  filter_upwards [eventually_all.2 key, hC.reg η hηp] with t hkey hreg
  have hex : ∃ p, ht A B (r.x t p) ≤ η := by
    by_contra hcon
    simp only [not_exists, not_le] at hcon
    have hsub : r.hull t ⊆ {v | 0 < ht A B v} := by
      refine r.hull_subset (convex_ht_gt A B 0) (fun i => hηp.trans (hcon i)) fun i => ?_
      by_contra hi
      exact absurd (hkey i (not_lt.mp hi)) (not_le.mpr (hcon i))
    have := hsub (hC.mem t)
    simp only [Set.mem_ofPred_eq, ht_self, lt_irrefl] at this
  obtain ⟨p, hp⟩ := hex
  refine ⟨p, ?_⟩
  have := hreg _ (r.x_mem_hull t p)
  rw [dist_eq_norm]
  exact (abs_le_of_sq_le_sq' (by linarith) hρ.le).2

/-- **Some robot always sees far** ([Kirkpatrick2024Separating] Sect. 5, p. 29, the two cases). -/
theorem exists_far_sight (r : KRun n μ₀) (h0 : 0 < μ₀) (hf : r.Fair)
    (hconn : r.strong.Connected) {A B : P} (hA : r.Corner A B) (hB : r.Corner B A) :
    ∃ i : Fin n, ∃ u > 0, ∀ᶠ t in atTop,
      ∃ j, dist (r.x t i) (r.x t j) ≤ 1 ∧ u ≤ dist (r.x t i) (r.x t j) := by
  by_cases hall : ∃ p q, p ≠ q ∧ ¬ r.strong.Adj p q
  · obtain ⟨p, q, hne, hpq⟩ := hall
    obtain ⟨x, y, z, h1, h2, h3, h4⟩ := exists_open_pair hconn hne hpq
    refine ⟨x, 1 / 8, by norm_num, ?_⟩
    filter_upwards [r.strong_eventually h0] with t ht
    have hyz := r.far_of_not_strong h0 h3 h4 t
    have htri := dist_triangle_left (r.x t y) (r.x t z) (r.x t x)
    by_cases hy : 1 / 8 ≤ dist (r.x t x) (r.x t y)
    · exact ⟨y, ht x y h1, hy⟩
    · exact ⟨z, ht x z h2, by linarith [not_le.mp hy]⟩
  · have hadj : ∀ p q, p ≠ q → r.strong.Adj p q := by
      intro p q hne
      by_contra h
      exact hall ⟨p, q, hne, h⟩
    have hD := hA.pos
    set D := ‖B - A‖ with hDdef
    obtain ⟨i⟩ := hconn.nonempty
    refine ⟨i, D / 4, by positivity, ?_⟩
    filter_upwards [r.strong_eventually h0, hA.near h0 hf (ρ := D / 4) (by positivity),
      hB.near h0 hf (ρ := D / 4) (by positivity)] with t ht ⟨p, hp⟩ ⟨q, hq⟩
    have see : ∀ j, D / 4 ≤ dist (r.x t i) (r.x t j) →
        ∃ j, dist (r.x t i) (r.x t j) ≤ 1 ∧ D / 4 ≤ dist (r.x t i) (r.x t j) := by
      intro j hj
      refine ⟨j, ht i j (hadj i j ?_), hj⟩
      rintro rfl
      rw [dist_self] at hj
      linarith
    have h1 : D = dist A B := by rw [hDdef, ← dist_eq_norm, dist_comm]
    have h2 := dist_triangle4 A (r.x t p) (r.x t q) B
    have h3 := dist_triangle_left (r.x t p) (r.x t q) (r.x t i)
    rw [dist_comm A (r.x t p)] at h2
    by_cases hc : D / 4 ≤ dist (r.x t i) (r.x t p)
    · exact see p hc
    · exact see q (by linarith [not_le.mp hc])

/-- **Every robot leaves the corner for ever.** -/
theorem all_out (r : KRun n μ₀) (h0 : 0 < μ₀) (hf : r.Fair)
    (hconn : r.strong.Connected) {A B : P} (hA : r.Corner A B) (hB : r.Corner B A) (j : Fin n) :
    ∃ κ > 0, r.Out A B κ j := by
  obtain ⟨i, u, hu, hi⟩ := r.exists_far_sight h0 hf hconn hA hB
  have base : ∃ κ > 0, r.Out A B κ i := by
    refine ⟨μ₀ * u ^ 2 / 64, by positivity, r.out_of_looks hf ?_⟩
    filter_upwards [hi, hA.reg (μ₀ * u ^ 2 / 64) (by positivity)] with t hsee hreg hl
    have := (r.look_rule t i hl).far h0 hu.le (fun l => hreg _ (r.x_mem_hull t l)) hsee
    linarith
  have step : ∀ a b, r.strong.Adj a b → (∃ κ > 0, r.Out A B κ a) → ∃ κ > 0, r.Out A B κ b := by
    rintro a b hab ⟨κ, hκ, ha⟩
    have hD := hA.pos
    set m := min (κ / 4) (μ₀ * (κ / (2 * ‖B - A‖)) ^ 2 / 32) with hm
    have hmp : 0 < m := lt_min (by positivity) (by positivity)
    refine ⟨m / 2, by positivity, r.out_of_looks hf ?_⟩
    filter_upwards [ha, hA.reg (m / 2) (by positivity), r.strong_eventually h0] with t hat hreg hs hl
    have := (r.look_rule t b hl).contagion h0 (by positivity) hκ hD
      (fun l => hreg _ (r.x_mem_hull t l)) (hs b a hab.symm) hat.1
    rw [← hm] at this
    linarith
  have walk : ∀ (a b : Fin n) (_ : r.strong.Walk a b), (∃ κ > 0, r.Out A B κ a) →
      ∃ κ > 0, r.Out A B κ b := by
    intro a b w
    induction w with
    | nil => exact id
    | cons hab _ ih => exact fun h => ih (step _ _ hab h)
  obtain ⟨w⟩ := hconn.preconnected i j
  exact walk i j w base

/-- **[Katreniak2011Convergence] Theorem 7** (p. 135) for the abstract runs: from a connected start
every fair 1-ASYNC run of the rule converges to one point. -/
theorem converges (r : KRun n μ₀) (h0 : 0 < μ₀) (hf : r.Fair)
    (hconn : (Survey.Scattering.visibilityGraph 1 (r.x 0)).Connected) : Specs.Converges r.x := by
  have hs := r.strong_connected hconn
  obtain ⟨i₀⟩ := hconn.nonempty
  have hne : (⋂ t, r.hull t).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed r.hull
      (fun t => r.hull_antitone h0 (Nat.le_succ t)) (fun t => ⟨_, r.x_mem_hull t i₀⟩)
      (r.isCompact_hull 0) fun t => (r.isCompact_hull t).isClosed
  have hcomp : IsCompact (⋂ t, r.hull t) :=
    (r.isCompact_hull 0).of_isClosed_subset
      (isClosed_iInter fun t => (r.isCompact_hull t).isClosed) (Set.iInter_subset _ 0)
  obtain ⟨⟨A, B⟩, hAB, hmax⟩ := (hcomp.prod hcomp).exists_isMaxOn (hne.prod hne)
    (continuous_dist (α := P)).continuousOn
  have hA : A ∈ ⋂ t, r.hull t := hAB.1
  have hB : B ∈ ⋂ t, r.hull t := hAB.2
  have hmax' : ∀ a ∈ ⋂ t, r.hull t, ∀ b ∈ ⋂ t, r.hull t, dist a b ≤ dist A B :=
    fun a ha b hb => isMaxOn_iff.1 hmax (a, b) ⟨ha, hb⟩
  rcases (dist_nonneg (x := A) (y := B)).eq_or_lt with hd | hd
  · refine ⟨A, fun ε hε => ?_⟩
    have hsub : ⋂ t, r.hull t ⊆ Metric.ball A ε := by
      intro v hv
      have := hmax' v hv A hA
      rw [← hd] at this
      exact Metric.mem_ball.2 (lt_of_le_of_lt this hε)
    obtain ⟨T, hT⟩ := eventually_atTop.1 (r.hull_eventually h0 Metric.isOpen_ball hsub)
    exact ⟨T, fun t ht i => Metric.mem_ball.1 (hT t ht (r.x_mem_hull t i))⟩
  · exfalso
    have cA : r.Corner A B := r.corner_of_diam h0 hA hd fun v hv => hmax' v hv B hB
    have cB : r.Corner B A := r.corner_of_diam h0 hB (by rwa [dist_comm]) fun v hv => by
      rw [dist_comm B A]; exact hmax' v hv A hA
    have hall : ∀ j, ∀ᶠ t in atTop, 0 < ht A B (r.x t j) ∧ 0 < ht A B (r.γ t j) := by
      intro j
      obtain ⟨κ, hκ, hj⟩ := r.all_out h0 hf hs cA cB j
      filter_upwards [hj] with t ht
      exact ⟨hκ.trans_le ht.1, hκ.trans_le ht.2⟩
    obtain ⟨t, ht⟩ := (eventually_all.2 hall).exists
    have := r.hull_subset (convex_ht_gt A B 0) (fun i => (ht i).1) (fun i => (ht i).2) (cA.mem t)
    simp only [Set.mem_ofPred_eq, ht_self, lt_irrefl] at this

end KRun

/-! ## The program -/

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.Assumptions
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Convergence.LimitedAsyncModel

/-- A point of `K` nearest to `b` (`b` itself when there is none). -/
def nearest (b : P) (K : Set P) : P :=
  open Classical in
  if h : ∃ y ∈ K, ∀ q ∈ K, dist b y ≤ dist b q then h.choose else b

theorem nearest_spec {b : P} {K : Set P} (hK : IsCompact K) (hne : K.Nonempty) :
    nearest b K ∈ K ∧ ∀ q ∈ K, dist b (nearest b K) ≤ dist b q := by
  have h : ∃ y ∈ K, ∀ q ∈ K, dist b y ≤ dist b q := by
    obtain ⟨y, hy, hm⟩ := hK.exists_isMinOn hne (f := fun q => dist b q)
      (continuous_const.dist continuous_id).continuousOn
    exact ⟨y, hy, fun q hq => isMinOn_iff.1 hm q hq⟩
  unfold nearest
  rw [dite_eq_left h]
  exact h.choose_spec

/-- **The target**, in the robot's own coordinates: `1/32` of the way from its position `b` to the
nearest point of the hull of the distant points of its view `s`.  It lies in the set `T` of allowed
targets of [Katreniak2011Convergence] p. 132. -/
def target (b : P) (s : Finset P) : P :=
  b + (1 / 32 : ℝ) • (nearest b (convexHull ℝ (farPts b (s : Set P))) - b)

/-- The nearest point of a convex set, by inner products. -/
theorem nearest_inner {K : Set P} (hK : Convex ℝ K) {b y a : P} (hy : y ∈ K)
    (hmin : ∀ q ∈ K, dist b y ≤ dist b q) (ha : a ∈ K) : ‖y - b‖ ^ 2 ≤ ⟪y - b, a - b⟫ := by
  by_contra hcon
  set z := y - b with hz
  set v := a - b with hv
  have hg : 0 < ‖z‖ ^ 2 - ⟪z, v⟫ := by linarith [not_le.mp hcon]
  set e := ‖z‖ ^ 2 - ⟪z, v⟫ with he
  set W := ‖v - z‖ ^ 2 with hW
  have hW0 : 0 ≤ W := sq_nonneg _
  have ht0 : 0 < e / (W + e) := by positivity
  have ht1 : e / (W + e) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hq := hmin _ (hK.add_smul_sub_mem hy ha ⟨ht0.le, ht1⟩)
  set s := e / (W + e) with hs
  have hsW : s * W ≤ e := by
    rw [hs, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  rw [dist_comm, dist_comm b, dist_eq_norm, dist_eq_norm,
    show y + s • (a - y) - b = z + s • (v - z) by rw [hz, hv]; module] at hq
  have h2 : ‖z‖ ^ 2 ≤ ‖z + s • (v - z)‖ ^ 2 := by
    nlinarith [norm_nonneg z, norm_nonneg (z + s • (v - z))]
  rw [norm_add_sq_real, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← hW] at h2
  have h3 : 2 * e ≤ s * W := by
    have : s * (2 * e) ≤ s * (s * W) := by rw [he]; nlinarith
    exact le_of_mul_le_mul_left this ht0
  linarith

/-! ### Frames -/

theorem toGlobal_comb (F : Frame) (u v : P) {a b : ℝ} (h : a + b = 1) :
    F.toGlobal (a • u + b • v) = a • F.toGlobal u + b • F.toGlobal v := by
  obtain rfl : a = 1 - b := by linarith
  apply WithLp.ofLp_injective
  simp only [Frame.toGlobal, WithLp.ofLp_add, WithLp.ofLp_smul]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  module

theorem toLocal_comb (F : Frame) (x y : P) {a b : ℝ} (h : a + b = 1) :
    F.toLocal (a • x + b • y) = a • F.toLocal x + b • F.toLocal y := by
  rw [← F.toLocal_toGlobal (a • F.toLocal x + b • F.toLocal y), toGlobal_comb F _ _ h,
    F.toGlobal_toLocal, F.toGlobal_toLocal]

theorem dist_toGlobal (F : Frame) (u v : P) :
    F.scale * dist (F.toGlobal u) (F.toGlobal v) = dist u v := by
  rw [← Survey.PatternFormation.Shared.frame_dist_toLocal, F.toLocal_toGlobal, F.toLocal_toGlobal]

/-- What robot `i` sees in its frame `F`: the images of the points within distance `1`. -/
theorem mem_view {n : ℕ} (F : Frame) (c : Config n) (i : Fin n) (a : P) :
    a ∈ (Multiplicity.observe .none (visiblePositions (.limited 1) F c i) : Finset P) ↔
      ∃ p ∈ seenPts c i, a = F.toLocal p := by
  have hvis : ∀ j, j ∈ (visibleRobots (.limited 1) c i).val ↔ j ≠ i ∧ dist (c i) (c j) ≤ 1 := by
    intro j
    rw [Finset.mem_val]
    unfold visibleRobots
    rw [Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ j)
  simp only [Multiplicity.observe, visiblePositions, Multiset.mem_toFinset, Multiset.mem_cons,
    Multiset.mem_map, hvis, seenPts]
  constructor
  · rintro (rfl | ⟨j, ⟨-, hj⟩, rfl⟩)
    · exact ⟨c i, ⟨i, by rw [dist_self]; norm_num, rfl⟩, rfl⟩
    · exact ⟨c j, ⟨j, hj, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    by_cases hji : j = i
    · subst hji; exact Or.inl rfl
    · exact Or.inr ⟨j, ⟨hji, hj⟩, rfl⟩

/-- **The program follows the rule**: whatever the frame (origin, axes, unit, reflection) and the
stopping point, the end of the *Move* obeys `Rule` with `μ₀ = min (1/32) δ`. -/
theorem rule_target {n : ℕ} (F : Frame) (c : Config n) (i : Fin n) (s : Finset P)
    (hs : ∀ a, a ∈ s ↔ ∃ p ∈ seenPts c i, a = F.toLocal p) (τ : ℝ) {δ : ℝ} :
    Rule (min (1 / 32) δ) c i
      (stopPoint (c i) (F.toGlobal (target (F.toLocal (c i)) s)) τ δ) := by
  set b := c i with hb
  set FL := farPts (F.toLocal b) (s : Set P) with hFL
  set FG := farPts b (seenPts c i) with hFG
  have hsc := F.scale_pos
  have hdl := Survey.PatternFormation.Shared.frame_dist_toLocal F
  have hmem : ∀ p, p ∈ FG → F.toLocal p ∈ FL := by
    rintro p ⟨hp, hp'⟩
    refine ⟨Finset.mem_coe.2 ((hs _).2 ⟨p, hp, rfl⟩), fun q hq => ?_⟩
    obtain ⟨q', hq', rfl⟩ := (hs _).1 (Finset.mem_coe.1 hq)
    rw [hdl, hdl]
    nlinarith [hp' q' hq']
  have hmem' : ∀ a, a ∈ FL → F.toGlobal a ∈ FG := by
    rintro a ⟨ha, ha'⟩
    obtain ⟨p, hp, rfl⟩ := (hs _).1 (Finset.mem_coe.1 ha)
    rw [F.toGlobal_toLocal]
    refine ⟨hp, fun q hq => ?_⟩
    have := ha' _ (Finset.mem_coe.2 ((hs _).2 ⟨q, hq, rfl⟩))
    rw [hdl, hdl] at this
    exact le_of_mul_le_mul_left (by linarith) hsc
  have hullG : ∀ u ∈ convexHull ℝ FL, F.toGlobal u ∈ convexHull ℝ FG := by
    intro u hu
    refine convexHull_min (t := {u | F.toGlobal u ∈ convexHull ℝ FG})
      (fun a ha => subset_convexHull ℝ _ (hmem' a ha)) ?_ hu
    intro x hx y hy α β hα hβ hαβ
    simp only [Set.mem_ofPred_eq] at *
    rw [toGlobal_comb F x y hαβ]
    exact convex_convexHull ℝ FG hx hy hα hβ hαβ
  have hullL : ∀ u ∈ convexHull ℝ FG, F.toLocal u ∈ convexHull ℝ FL := by
    intro u hu
    refine convexHull_min (t := {u | F.toLocal u ∈ convexHull ℝ FL})
      (fun a ha => subset_convexHull ℝ _ (hmem a ha)) ?_ hu
    intro x hx y hy α β hα hβ hαβ
    simp only [Set.mem_ofPred_eq] at *
    rw [toLocal_comb F x y hαβ]
    exact convex_convexHull ℝ FL hx hy hα hβ hαβ
  have hfin : FL.Finite := s.finite_toSet.subset fun a ha => ha.1
  have hne : FL.Nonempty := by
    have hsn : s.Nonempty := ⟨_, (hs _).2 ⟨b, ⟨i, by rw [dist_self]; norm_num, rfl⟩, rfl⟩⟩
    obtain ⟨a, ha, hmax⟩ := s.exists_max_image (fun q => dist (F.toLocal b) q) hsn
    exact ⟨a, Finset.mem_coe.2 ha, fun q hq => by
      linarith [hmax q (Finset.mem_coe.1 hq), dist_nonneg (x := F.toLocal b) (y := a)]⟩
  obtain ⟨hy, hmin⟩ := nearest_spec (b := F.toLocal b) (Set.Finite.isCompact_convexHull ℝ hfin)
    hne.convexHull
  set yl := nearest (F.toLocal b) (convexHull ℝ FL) with hyl
  set y := F.toGlobal yl with hyg
  have hyG : y ∈ convexHull ℝ FG := hullG _ hy
  have hminG : ∀ q ∈ convexHull ℝ FG, dist b y ≤ dist b q := by
    intro q hq
    have := hmin _ (hullL q hq)
    rw [← F.toLocal_toGlobal yl, hdl, hdl] at this
    exact le_of_mul_le_mul_left this hsc
  have htar : F.toGlobal (target (F.toLocal b) s) = b + (1 / 32 : ℝ) • (y - b) := by
    unfold target
    rw [← hFL, ← hyl, show F.toLocal b + (1 / 32 : ℝ) • (yl - F.toLocal b) =
      (31 / 32 : ℝ) • F.toLocal b + (1 / 32 : ℝ) • yl by module,
      toGlobal_comb F _ _ (by norm_num), F.toGlobal_toLocal]
    module
  rw [htar]
  have hinner : ∀ a ∈ FG, ‖y - b‖ ^ 2 ≤ ⟪y - b, a - b⟫ := fun a ha =>
    nearest_inner (convex_convexHull ℝ FG) hyG hminG (subset_convexHull ℝ _ ha)
  have hz : ‖y - b‖ ≤ 1 := far_hull_le hyG
  have hseg := stopPoint_mem_segment b (b + (1 / 32 : ℝ) • (y - b)) τ δ
  rcases stopPoint_reaches_or_far b (b + (1 / 32 : ℝ) • (y - b)) τ δ with h | h
  · exact ⟨y, hyG, 1 / 32, min_le_left _ _, le_rfl, h, hinner⟩
  · obtain ⟨α, β, hα, hβ, hαβ, he⟩ := hseg
    have he' : stopPoint b (b + (1 / 32 : ℝ) • (y - b)) τ δ = b + (β / 32) • (y - b) := by
      rw [← he]
      obtain rfl : α = 1 - β := by linarith
      module
    rw [he', dist_eq_norm, show b - (b + (β / 32) • (y - b)) = -((β / 32) • (y - b)) by abel,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
    refine ⟨y, hyG, β / 32, (min_le_right _ _).trans ?_, by linarith, he', hinner⟩
    nlinarith [norm_nonneg (y - b)]

/-- **The program**: go to `target`.  No light, no state; the pattern is ignored. -/
def program : PlaneUniformProgram (axesAt 1 1) where
  c := 1
  init := idleState (axesAt 1 1).memory
  initLight := idleLight (axesAt 1 1).memory
  compute := fun _ v => (idleState (axesAt 1 1).memory, idleLight (axesAt 1 1).memory,
    target (show View .none from v).own (show View .none from v).seen)

/-! ## Event runs are abstract runs -/

section Bridge

variable {δ : ℝ} {k : ℕ} {alg : PlaneAlgo (axesAt 1 δ) k}

/-- The state type of the event runs. -/
abbrev St (alg : PlaneAlgo (axesAt 1 δ) k) :=
  EState (PlaneAlgo.system (axesAt 1 δ) alg) (planeState (axesAt 1 δ).memory)

/-- The **destination** of robot `i` in a state: its position when it waits, the point where its
*Move* will end when it holds a snapshot, and its target while it moves. -/
def destS (s : St alg) (i : Fin k) : P :=
  match s.phase i with
  | .idle => (s.conf i).1.1
  | .looked a cf => (PlaneAlgo.system (axesAt 1 δ) alg).move a cf i
      ((PlaneAlgo.algorithm (axesAt 1 δ) alg).compute (s.conf i).2
        ((PlaneAlgo.system (axesAt 1 δ) alg).look a cf i)).2.2
  | .moving y => y

/-- The position of robot `i` in a state. -/
def posS (s : St alg) (i : Fin k) : P := (s.conf i).1.1

/-- The destination of a robot depends on its phase and its own configuration only. -/
theorem destS_congr {s s' : St alg} {i : Fin k} (h1 : s.phase i = s'.phase i)
    (h2 : s.conf i = s'.conf i) : destS s i = destS s' i := by
  unfold destS; rw [h1, h2]

/-- The robot that looks at time `t` (a *Look* of a waiting robot). -/
def lookerOf (r : PlaneEventRun (axesAt 1 δ) alg) (t : ℕ) : Option (Fin k) :=
  match r.ev t with
  | .look i => match (r.state t).phase i with
    | .idle => some i
    | _ => none
  | _ => none

/-- A *Look* of a robot that does not wait changes nothing. -/
theorem run_look_ne (s : St alg) (adv : (PlaneAlgo.system (axesAt 1 δ) alg).Adv) {j : Fin k}
    (hj : s.phase j ≠ .idle) :
    s.run (PlaneAlgo.algorithm (axesAt 1 δ) alg) (planePaths (axesAt 1 δ) alg) adv (.look j) = s := by
  simp only [EState.run]

/-- **An event other than the *Look* of a waiting robot** keeps every destination and moves every
robot along the segment to its destination. -/
theorem run_nonlook (s : St alg) (adv : (PlaneAlgo.system (axesAt 1 δ) alg).Adv) (e : Ev k P)
    (he : ∀ i, e = .look i → s.phase i ≠ .idle) :
    (∀ i, destS (s.run (PlaneAlgo.algorithm (axesAt 1 δ) alg) (planePaths (axesAt 1 δ) alg) adv e) i =
        destS s i) ∧
      ∀ i, posS (s.run (PlaneAlgo.algorithm (axesAt 1 δ) alg) (planePaths (axesAt 1 δ) alg) adv e) i ∈
        segment ℝ (posS s i) (destS s i) := by
  have hstay : ∀ s' : St alg, s' = s →
      (∀ i, destS s' i = destS s i) ∧ ∀ i, posS s' i ∈ segment ℝ (posS s i) (destS s i) := by
    rintro s' rfl
    exact ⟨fun _ => rfl, fun i => left_mem_segment ℝ _ _⟩
  cases e with
  | idle => exact hstay _ rfl
  | look j => exact hstay _ (run_look_ne s adv (he j rfl))
  | compute j =>
    cases hph : s.phase j with
    | idle => exact hstay _ (by simp only [EState.run, hph])
    | moving y => exact hstay _ (by simp only [EState.run, hph])
    | looked a cf =>
      simp only [EState.run, hph]
      refine ⟨fun i => ?_, fun i => ?_⟩
      · by_cases hij : i = j
        · subst hij
          unfold destS
          simp only [Function.update_self, hph]
          try rfl
        · exact destS_congr (Function.update_of_ne hij _ _) (Function.update_of_ne hij _ _)
      · unfold posS
        dsimp only
        by_cases hij : i = j
        · subst hij
          erw [Function.update_self]
          exact left_mem_segment ℝ _ _
        · erw [Function.update_of_ne hij]
          exact left_mem_segment ℝ _ _
  | progress j q =>
    cases hph : s.phase j with
    | idle => exact hstay _ (by simp only [EState.run, hph])
    | looked a cf => exact hstay _ (by simp only [EState.run, hph])
    | moving y =>
      by_cases hon : (planePaths (axesAt 1 δ) alg).on (s.conf j).1.1 y q
      · simp only [EState.run, hph, hon, ite_true]
        refine ⟨fun i => ?_, fun i => ?_⟩
        · by_cases hij : i = j
          · subst hij
            unfold destS
            simp only [hph]
            try rfl
          · exact destS_congr rfl (Function.update_of_ne hij _ _)
        · unfold posS
          dsimp only
          by_cases hij : i = j
          · subst hij
            erw [Function.update_self]
            have hd : destS s i = y := by unfold destS; simp only [hph]; try rfl
            rw [hd]
            exact hon
          · erw [Function.update_of_ne hij]
            exact left_mem_segment ℝ _ _
      · exact hstay _ (by simp only [EState.run, hph, hon, ite_false])
  | arrive j =>
    cases hph : s.phase j with
    | idle => exact hstay _ (by simp only [EState.run, hph])
    | looked a cf => exact hstay _ (by simp only [EState.run, hph])
    | moving y =>
      simp only [EState.run, hph]
      refine ⟨fun i => ?_, fun i => ?_⟩
      · by_cases hij : i = j
        · subst hij
          unfold destS
          simp only [Function.update_self, hph]
          erw [Function.update_self]
        · exact destS_congr (Function.update_of_ne hij _ _) (Function.update_of_ne hij _ _)
      · unfold posS
        dsimp only
        by_cases hij : i = j
        · subst hij
          erw [Function.update_self]
          have hd : destS s i = y := by unfold destS; simp only [hph]; try rfl
          rw [hd]
          exact right_mem_segment ℝ _ _
        · erw [Function.update_of_ne hij]
          exact left_mem_segment ℝ _ _

/-- The robot that looks at a `looker` step looks and waits. -/
theorem lookerOf_some {r : PlaneEventRun (axesAt 1 δ) alg} {t : ℕ} {i : Fin k}
    (h : lookerOf r t = some i) : r.ev t = .look i ∧ (r.state t).phase i = .idle := by
  unfold lookerOf at h
  split at h
  · next j hev =>
    split at h
    · next hph =>
      cases h
      exact ⟨hev, hph⟩
    · cases h
  · cases h

/-- Without a `looker`, no waiting robot looks. -/
theorem lookerOf_none {r : PlaneEventRun (axesAt 1 δ) alg} {t : ℕ}
    (h : lookerOf r t = none) : ∀ i, r.ev t = .look i → (r.state t).phase i ≠ .idle := by
  intro i hev hph
  unfold lookerOf at h
  rw [hev] at h
  simp only [hph] at h
  cases h

/-- A *Look* of a waiting robot is a `looker` step. -/
theorem lookerOf_of_looks {r : PlaneEventRun (axesAt 1 δ) alg} {t : ℕ} {i : Fin k}
    (h : r.Looks t i) : lookerOf r t = some i := by
  unfold lookerOf
  rw [h.1]
  simp only [h.2]

/-- The *Look* of a waiting robot `i`: positions stay, the other destinations stay, robot `i`
waited, and its destination is the end of the *Move* computed from the snapshot. -/
theorem run_look (s : St alg) (adv : (PlaneAlgo.system (axesAt 1 δ) alg).Adv) {i : Fin k}
    (hi : s.phase i = .idle) :
    let s' := s.run (PlaneAlgo.algorithm (axesAt 1 δ) alg) (planePaths (axesAt 1 δ) alg) adv (.look i)
    (∀ j, posS s' j = posS s j) ∧ destS s i = posS s i ∧ (∀ j, j ≠ i → destS s' j = destS s j) ∧
      destS s' i = (PlaneAlgo.system (axesAt 1 δ) alg).move adv s.seen i
        ((PlaneAlgo.algorithm (axesAt 1 δ) alg).compute (s.conf i).2
          ((PlaneAlgo.system (axesAt 1 δ) alg).look adv s.seen i)).2.2 := by
  intro s'
  have hs' : s' = { s with phase := Function.update s.phase i (.looked adv s.seen) } := by
    show s.run _ _ adv (.look i) = _
    simp only [EState.run, hi]
  refine ⟨fun j => by rw [hs']; rfl, by unfold destS; simp only [hi]; try rfl, fun j hj => ?_, ?_⟩
  · rw [hs']; exact destS_congr (Function.update_of_ne hj _ _) rfl
  · rw [hs']; unfold destS; simp only [Function.update_self]; try rfl

end Bridge

section Run

variable {δ : ℝ} {k : ℕ} {F : Multiset P}

/-- The program run by `k` robots with the stopping distance `δ`. -/
abbrev algAt (δ : ℝ) (k : ℕ) (F : Multiset P) : PlaneAlgo (axesAt 1 δ) k :=
  ((withStop program δ).run k).at F

/-- The *Move* computed from a snapshot obeys the rule. -/
theorem move_rule (adv : PlaneAdv k) (cf : Fin k → P × Unit) (i : Fin k)
    (st : planeState (axesAt 1 δ).memory) :
    Rule (min (1 / 32) δ) (fun j => (cf j).1) i
      ((PlaneAlgo.system (axesAt 1 δ) (algAt δ k F)).move adv cf i
        ((PlaneAlgo.algorithm (axesAt 1 δ) (algAt δ k F)).compute st
          ((PlaneAlgo.system (axesAt 1 δ) (algAt δ k F)).look adv cf i)).2.2) :=
  rule_target (adv.frames i) (fun j => (cf j).1) i
    (Multiplicity.observe .none (visiblePositions (.limited 1) (adv.frames i) (fun j => (cf j).1) i))
    (mem_view (adv.frames i) (fun j => (cf j).1) i) (adv.travel i)

/-- An event other than the *Look* of a waiting robot starts no cycle. -/
theorem run_phase_idle {alg : PlaneAlgo (axesAt 1 δ) k} (s : St alg)
    (adv : (PlaneAlgo.system (axesAt 1 δ) alg).Adv) (e : Ev k P) {i : Fin k}
    (hi : s.phase i = .idle) (he : e ≠ .look i) :
    (s.run (PlaneAlgo.algorithm (axesAt 1 δ) alg) (planePaths (axesAt 1 δ) alg) adv e).phase i =
      .idle := by
  cases e with
  | idle => exact hi
  | look j =>
    have hij : i ≠ j := fun h => he (by rw [h])
    cases hph : s.phase j <;> simp only [EState.run, hph] <;>
      first | exact hi | (rw [Function.update_of_ne hij]; exact hi)
  | compute j =>
    by_cases hij : i = j
    · subst hij; simp only [EState.run, hi]
    · cases hph : s.phase j <;> simp only [EState.run, hph] <;>
        first | exact hi | (rw [Function.update_of_ne hij]; exact hi)
  | progress j q =>
    cases hph : s.phase j <;> simp only [EState.run, hph] <;>
      first | exact hi | (split_ifs <;> exact hi)
  | arrive j =>
    by_cases hij : i = j
    · subst hij; simp only [EState.run, hi]
    · cases hph : s.phase j <;> simp only [EState.run, hph] <;>
        first | exact hi | (rw [Function.update_of_ne hij]; exact hi)

theorem destS_idle {alg : PlaneAlgo (axesAt 1 δ) k} {s : St alg} {i : Fin k}
    (h : s.phase i = .idle) : destS s i = posS s i := by
  unfold destS; simp only [h]; try rfl

/-- **The abstract run of a 1-ASYNC event run of the program.** -/
def toKRun (r : PlaneEventRun (axesAt 1 δ) (algAt δ k F)) (hb : r.KBounded 1) :
    KRun k (min (1 / 32) δ) where
  x t i := posS (r.state t) i
  γ t i := destS (r.state t) i
  looker := lookerOf r
  act t i := (r.state t).phase i ≠ .idle
  act_init i h := h rfl
  idle t i h := destS_idle (not_not.mp h)
  look_x t i h := by
    funext j
    obtain ⟨hev, hph⟩ := lookerOf_some h
    show posS ((r.state t).run _ _ (r.adv t) (r.ev t)) j = _
    rw [hev]
    exact (run_look (r.state t) (r.adv t) hph).1 j
  look_idle t i h h' := h' (lookerOf_some h).2
  look_act t i h j hj := by
    by_contra hcon
    rw [not_or, not_not] at hcon
    refine hj (run_phase_idle (r.state t) (r.adv t) (r.ev t) hcon.2 ?_)
    rw [(lookerOf_some h).1]
    intro he
    injection he with he
    exact hcon.1 he.symm
  look_other t i j h hj := by
    obtain ⟨hev, hph⟩ := lookerOf_some h
    show destS ((r.state t).run _ _ (r.adv t) (r.ev t)) j = _
    rw [hev]
    exact (run_look (r.state t) (r.adv t) hph).2.2.1 j hj
  look_rule t i h := by
    obtain ⟨hev, hph⟩ := lookerOf_some h
    show Rule _ _ i (destS ((r.state t).run _ _ (r.adv t) (r.ev t)) i)
    rw [hev, (run_look (r.state t) (r.adv t) hph).2.2.2]
    exact move_rule _ _ _ _
  move_γ t h := by
    funext i
    exact (run_nonlook (r.state t) (r.adv t) (r.ev t) (lookerOf_none h)).1 i
  move_seg t h i := (run_nonlook (r.state t) (r.adv t) (r.ev t) (lookerOf_none h)).2 i
  move_act t h j hj hcon :=
    hj (run_phase_idle (r.state t) (r.adv t) (r.ev t) hcon fun he => lookerOf_none h j he hcon)
  bounded i j a s t hij ha hact has hst hs ht := by
    classical
    have h1 := hb i j a t hij ⟨lookerOf_some ha, by omega, hact⟩
    have h2 := Finset.card_le_one.1 h1 s
      (Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨has, hst.le⟩, lookerOf_some hs⟩) t
      (Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩, lookerOf_some ht⟩)
    omega

/-- A fair event run gives a fair abstract run. -/
theorem toKRun_fair (r : PlaneEventRun (axesAt 1 δ) (algAt δ k F)) (hb : r.KBounded 1)
    (hfair : r.Fair) : (toKRun r hb).Fair := by
  intro i T
  obtain ⟨t, ht, hev, y, hy⟩ := hfair i T
  refine ⟨t, ht, ?_, fun h => h ?_⟩
  · show (r.state t).phase i ≠ .idle
    rw [hy]
    exact fun h => by cases h
  · show ((r.state t).run _ _ (r.adv t) (r.ev t)).phase i = .idle
    rw [hev]
    simp only [EState.run, hy]
    simp

end Run

/-! ## The row -/

/-- **The program solves every instance of `model 1`**: every team `n ≥ 2`, every connected start
and every stopping distance `δ > 0`. -/
theorem program_solves (w : (model 1).World) : (model 1).Solves program w := by
  obtain ⟨⟨δ, hδ⟩, w⟩ := w
  change (compose (axesAt 1 δ) goal_limited_async (partsAt 1 δ)).Solves
    (uniformRun (axesAt 1 δ) goal_limited_async
      ((partsAt 1 δ).readings (axesAt 1 δ) goal_limited_async)
      ((partsAt 1 δ).admitsIdle (axesAt 1 δ) goal_limited_async rfl) (runAt program δ) ()
      w.1.1) w
  have hrun : ∀ m (hm : TeamOk goal_limited_async.team m),
      uniformRun (axesAt 1 δ) goal_limited_async
        ((partsAt 1 δ).readings (axesAt 1 δ) goal_limited_async)
        ((partsAt 1 δ).admitsIdle (axesAt 1 δ) goal_limited_async rfl) (runAt program δ) () m =
      ⟨m, (runAt program δ).1.run m, (runAt program δ).2 m hm⟩ := by
    intro m hm
    classical
    unfold uniformRun
    exact @dite_eq_left _ (Classical.propDecidable _) hm _ _ _
  rw [hrun _ w.2.1]
  refine ⟨rfl, ?_⟩
  have hev : ((partsAt 1 δ).readings (axesAt 1 δ) goal_limited_async).events := ⟨rfl, rfl⟩
  simp only [hev, ite_true]
  intro h r d hadm
  change Specs.Converges r.posAt
  obtain ⟨hcore, hkb⟩ := (Model.Scheduler.KAsync.eventAdmitted_iff rfl).1 hadm
  obtain ⟨hc0, -, ⟨hfin, hcard⟩, hfair, -⟩ := hcore
  have hempty : d.crashed = ∅ := (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hcard)
  have hf : r.Fair := fun i T => hfair i (by rw [hempty]; exact Set.notMem_empty i)
    (PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) r i) T
  have hb : r.KBounded 1 := PlaneEventRun.kBounded_of_kBoundedOn hempty hkb
  have hx0 : (toKRun r hb).x 0 = w.1.2.start := by
    funext i
    change (r.c₀ i).1.1 = _
    rw [hc0]
    rfl
  exact (toKRun r hb).converges (lt_min (by norm_num) hδ) (toKRun_fair r hb hf)
    (by rw [hx0]; exact w.2.2.2)

/-- **[Katreniak2011Convergence] Theorem 7** (p. 135), the row `katreniakRow` of the accepted model:
one program with `0` colours converges in 1-ASYNC from every connected start, for every stopping
distance `δ > 0`, which it is not told. -/
theorem katreniakRow_proved : katreniakRow :=
  ⟨program, trivial, fun _ => le_rfl, trivial, trivial,
    ⟨togetherWorld 1 2 le_rfl ⟨1, one_pos⟩, admits_all _ _⟩, fun w _ => program_solves w⟩

/-- The row for every fixed stopping distance. -/
theorem katreniakRow_at {δ : ℝ} (hδ : 0 < δ) :
    Claim (modelAt 1 δ) (Bound.finite) (Bound.atMost (fun _ => 0)) (Bound.finite)
      (Bound.finite) :=
  claim_modelAt_of_claim katreniakRow_proved hδ

end

end MobilityMatters.Survey.Convergence.LimitedAsyncKatreniak
