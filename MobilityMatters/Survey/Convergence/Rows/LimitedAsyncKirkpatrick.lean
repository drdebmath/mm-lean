module

public import MobilityMatters.Survey.Convergence.LimitedAsyncModel
public import MobilityMatters.Plane.FrameDist
public import MobilityMatters.Assemble.Plane.EventCycles
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

/-!
# k-ASYNC convergence with limited visibility, from a connected start (hub task #6476)

[Kirkpatrick2024Separating]: D. Kirkpatrick, I. Kostitsyna, A. Navarra, G. Prencipe, N. Santoro,
*Separating bounded and unbounded asynchrony for autonomous robots: point convergence with limited
visibility* (pages of arXiv 2105.13042v1).  The model is `LimitedAsyncModel.model k` (hub task
369).

**The algorithm** (`kirkpatrickAlgo k`; Sect. 3.2, pp. 13-14, and Sect. 5, pp. 25-26).  Let `R` be
the distance from the robot to the furthest robot it sees (`V_Y` of the paper).  The robots
further than `R / 2` are *distant*.  The program moves by some vector that satisfies
the conditions `Good`, picked by choice (`planned`).  Such a vector exists (`exists_good`): the
witness is `(R / 8k) w`, where `w` is the point of least norm of the convex hull of the unit vectors
towards the distant robots.  It is not proved that the program picks this witness; the proofs below
use `Good` only.  The witness is the paper's move: if the distant robots lie in no half-plane then
`w = 0`, and otherwise `w` is the midpoint of the unit vectors towards the two extreme distant
robots, so the witness leads to the paper's midpoint of the two safe-region centres; this comparison
is a remark, it is not proved in Lean.  The program knows `k`, and it knows neither the visibility radius nor `δ`.

**Connectivity** (Theorems 3 and 4, pp. 18-19).  The paper follows the angle between the two
robots through a chain of overlapping cycles (Lemmas 1, 2 and 5, pp. 15-24).  Here a potential
replaces that induction (`KRun.Inv`): for all points `p`, `q` that still lie ahead of two robots
on their moves, `|p - q|² + α |p - A|² + β |q - B|² ≤ 1`, where `A`, `B` are the places of their
last *Look*s and `α`, `β` are `k` minus the number of *Look*s of the other robot in the current
cycle.  A *Look* of one robot costs the other one unit of credit, and the safe region pays for it
(`Inv.look`).  The potential holds at the start for robots that see each other, and at any time
for two robots at distance at most `1/2` (`inv_of_close`).

**Congregation** (Sect. 5, pp. 26-29).  The hulls of the locations and the ends of the current
moves are nested.  If their limit is not a point, take a point `c` of it and the point `e` of it
furthest from `c` (`KRun.Cap`; the paper takes the smallest enclosing circle).  A robot that looks
and sees far ends its move deep below `e` (`Cap.deep`, Lemma 6), being away from `e` spreads along
the pairs that see each other for ever (`Away.strong`, Lemma 7), and some robot always sees far
(`Cap.exists_seed`). So all robots leave `e`, a contradiction.  The limit argument replaces the
perimeter (Lemma 8).

**The bridge** (`toKRun`).  An event run is read as locations and ends of moves, as in
`GravitationalAsync.lean` for the unlimited model; `run_look`, `run_nonlook` and `lookerOf` are
the versions of the lemmas of that file for arbitrary axes (a row file is not imported).
The cycle lemmas are the shared `ERun.phase_idle_succ`, `ERun.exists_looks_of_idle`,
`ERun.phase_idle_of_completes` and `ERun.cycle_of_fair` of `Assemble/Plane/EventCycles.lean` (hub
task #6489).

| source | Lean name | status |
|---|---|---|
| Sect. 3.2 pp. 13-14, Sect. 5 pp. 25-26, a move with the properties of the paper's, scaled by `1/k` | `Good`, `planned`, `kirkpatrickAlgo` | DEFINED (by choice; the paper's exact move is NOT FORMALISED) |
| a planned move exists, and the conditions `Good` carry over between frames | `exists_good`, `Good.map`, `move_kirkpatrick` | PROVED |
| Theorem 4 (i), p. 19: robots that see each other at the start always do, k-ASYNC | `KRun.inv_zero`, `KRun.Inv.visible` | PROVED (for this algorithm) |
| Theorem 4 (ii), p. 19, and Sect. 4.2.2, p. 25: the same from a distance `≤ V/2` on | `KRun.inv_of_close`, `KRun.Inv.visible` | PROVED (for this algorithm) |
| p. 26, the hulls are nested | `KRun.K_anti` | PROVED |
| Lemma 6, p. 27, with an unspecified positive bound | `KRun.Cap.deep` | PROVED |
| Lemma 7, p. 28, with an unspecified positive bound | `KRun.Cap.Away.strong` | PROVED |
| pp. 28-29, the two cases | `KRun.Cap.exists_seed` | PROVED |
| Sect. 5, convergence of the runs in global coordinates | `KRun.converges` | PROVED |
| the algorithm solves every instance of `model k`, `k ≥ 1` | `kirkpatrick_solves` | PROVED |
| pp. 5-6 and p. 29, the survey's row `LimitedAsyncModel.kirkpatrickRow` | `kirkpatrickRow_proved` | PROVED |
| Sect. 6, errors of perception and motion; higher dimensions | | NOT STATED |

**Deviations.**  The program picks any move that satisfies `Good`, not the paper's exact move.  The
model has no errors of perception or motion.  A stopped move has the least
length `δ` (the paper: a fraction `ξ` of the way; its footnote 6, p. 10, says that `ξ` subsumes
`δ`), and `δ` is unknown to the program.  The frames are similarities, chosen anew at every
*Look*, which is more than the paper asks.  The start is any connected configuration of `n ≥ 2`
robots, robots on one point included.  The generated row of the survey is not bound: its
assumption list has no scheduler value (`LimitedAsyncModel.model_assumptions_ne`).

[Kirkpatrick2024Separating]: https://doi.org/10.1007/s00446-024-00463-7
-/

namespace MobilityMatters.Survey.Convergence.LimitedAsyncKirkpatrick

open MobilityMatters.Plane
open scoped RealInnerProductSpace

noncomputable section

/-! ## The planned move -/

/-- **A planned move** `v` of a robot at `o` that sees the points `S`, for the bound `k` on the
asynchrony; `R` is the distance to the furthest visible robot (`V_Y` of the paper), a robot is
distant when it is further than `R / 2`. -/
structure Good (k : ℕ) (S : Set P) (o : P) (R : ℝ) (v : P) : Prop where
  /-- no visible robot is further than `R` -/
  far : ∀ y ∈ S, dist o y ≤ R
  /-- the distance `R` is attained -/
  att : ∃ y ∈ S, dist o y = R
  /-- the target lies in the scaled safe region of every distant robot -/
  safe : ∀ y ∈ S, R / 2 < dist o y → 4 * k * ‖v‖ ^ 2 ≤ ⟪y - o, v⟫
  /-- the planned move is short -/
  short : ‖v‖ ≤ R / (8 * k)
  /-- the target is a convex combination of `S` with weight at least `3 / 4` on the robot -/
  hull : o + (4 : ℝ) • v ∈ convexHull ℝ S
  /-- the robot advances in every direction in which all distant robots lie ahead -/
  prog : 0 < R → ∀ (f : P →ₗ[ℝ] ℝ) (σ : ℝ), 0 ≤ σ →
    (∀ y ∈ S, R / 2 < dist o y → σ ≤ f (y - o)) → σ / (8 * k) ≤ f v

/-- **The planned move of the algorithm exists**: `v = (R / 8k) w`, where `w` is the point of least
norm of the convex hull of the unit vectors towards the distant robots ([Kirkpatrick2024Separating]
Sect. 5, pp. 25-26). -/
theorem exists_good {k : ℕ} (hk : 1 ≤ k) {S : Set P} (hS : S.Finite) {o : P} (ho : o ∈ S) :
    ∃ R v, Good k S o R v := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨z, hz, hmax⟩ := hS.exists_maximalFor (fun y => dist o y) S ⟨o, ho⟩
  have hfar : ∀ y ∈ S, dist o y ≤ dist o z := fun y hy => by
    rcases le_total (dist o y) (dist o z) with h | h
    · exact h
    · exact hmax hy h
  rcases (dist_nonneg (x := o) (y := z)).eq_or_lt with h0 | hR
  · refine ⟨dist o z, 0, hfar, ⟨z, hz, rfl⟩, fun y _ _ => by simp, ?_, ?_, ?_⟩
    · rw [← h0]; simp
    · simpa using subset_convexHull ℝ S ho
    · intro h; exact absurd h0 h.ne
  set R := dist o z with hRdef
  let u : P → P := fun y => (dist o y)⁻¹ • (y - o)
  let U : Set P := u '' {y | y ∈ S ∧ R / 2 < dist o y}
  have hUfin : U.Finite := (hS.subset fun y hy => hy.1).image _
  have hUne : U.Nonempty := ⟨u z, z, ⟨hz, by linarith⟩, rfl⟩
  have hC := convex_convexHull ℝ U
  obtain ⟨w, hw, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hUne.convexHull
    (hUfin.isCompact_convexHull ℝ).isComplete hC 0
  rw [norm_eq_iInf_iff_real_inner_le_zero hC hw] at hmin
  have hwu : ∀ y ∈ S, R / 2 < dist o y → ‖w‖ ^ 2 ≤ ⟪u y, w⟫ := by
    intro y hy hd
    have h := hmin (u y) (subset_convexHull ℝ U ⟨y, ⟨hy, hd⟩, rfl⟩)
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_comm] at h
    linarith
  set ρ := R / (8 * k) with hρ
  have h8 : (0 : ℝ) < 8 * k := by linarith
  have hρ0 : 0 < ρ := div_pos hR h8
  have hρR : ρ * (8 * k) = R := div_mul_cancel₀ _ h8.ne'
  have hu1 : ∀ y, R / 2 < dist o y → ‖u y‖ = 1 := by
    intro y hd
    have h : 0 < dist o y := by linarith
    change ‖(dist o y)⁻¹ • (y - o)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h), ← dist_eq_norm, dist_comm y o,
      inv_mul_cancel₀ h.ne']
  have hyo : ∀ y, R / 2 < dist o y → y - o = dist o y • u y := by
    intro y hd
    have h : 0 < dist o y := by linarith
    change _ = dist o y • ((dist o y)⁻¹ • (y - o))
    rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]
  refine ⟨R, ρ • w, hfar, ⟨z, hz, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro y hy hd
    rw [hyo y hd, real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hρ0]
    have h1 := hwu y hy hd
    have h2 : 0 ≤ ‖w‖ ^ 2 := by positivity
    have h3 : 4 * k * (ρ * ‖w‖) ^ 2 = (R / 2) * (ρ * ‖w‖ ^ 2) := by rw [← hρR]; ring
    rw [h3]
    have h4 : ρ * ‖w‖ ^ 2 ≤ ρ * ⟪u y, w⟫ := mul_le_mul_of_nonneg_left h1 hρ0.le
    exact mul_le_mul hd.le h4 (by positivity) (by positivity)
  · have h1 : w ∈ Metric.closedBall (0 : P) 1 := by
      refine convexHull_min ?_ (convex_closedBall _ _) hw
      rintro _ ⟨y, ⟨-, hd⟩, rfl⟩
      rw [mem_closedBall_zero_iff, hu1 y hd]
    rw [mem_closedBall_zero_iff] at h1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
    nlinarith
  · let φ : P →ₗ[ℝ] P := ((4 : ℝ) * ρ) • LinearMap.id
    have hconv : Convex ℝ {x : P | o + φ x ∈ convexHull ℝ S} := by
      intro a ha b hb s t hs ht hst
      have := convex_convexHull ℝ S ha hb hs ht hst
      change o + φ (s • a + t • b) ∈ convexHull ℝ S
      have he : o + φ (s • a + t • b) = s • (o + φ a) + t • (o + φ b) := by
        rw [map_add, map_smul, map_smul, smul_add, smul_add]
        nth_rewrite 1 [← one_smul ℝ o]
        rw [← hst, add_smul]
        abel
      rw [he]; exact this
    have h1 : w ∈ {x : P | o + φ x ∈ convexHull ℝ S} := by
      refine convexHull_min ?_ hconv hw
      rintro _ ⟨y, ⟨hy, hd⟩, rfl⟩
      have h : 0 < dist o y := by linarith
      change o + (4 * ρ) • ((dist o y)⁻¹ • (y - o)) ∈ convexHull ℝ S
      rw [smul_smul]
      have hle : 4 * ρ * (dist o y)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one h]
        nlinarith
      have hge : 0 ≤ 4 * ρ * (dist o y)⁻¹ := by positivity
      refine (convex_convexHull ℝ S).segment_subset (subset_convexHull ℝ S ho)
        (subset_convexHull ℝ S hy) ?_
      rw [segment_eq_image']
      exact ⟨_, ⟨hge, hle⟩, rfl⟩
    have h2 : (4 : ℝ) • (ρ • w) = φ w := by
      change _ = ((4 : ℝ) * ρ) • w
      rw [smul_smul]
    rw [h2]; exact h1
  · intro _ f σ hσ hf
    have h1 : w ∈ {x : P | σ / R ≤ f x} := by
      refine convexHull_min ?_ (convex_halfSpace_ge f.isLinear _) hw
      rintro _ ⟨y, ⟨hy, hd⟩, rfl⟩
      have h : 0 < dist o y := by linarith
      change σ / R ≤ f ((dist o y)⁻¹ • (y - o))
      rw [map_smul, smul_eq_mul, ← div_eq_inv_mul]
      exact div_le_div₀ (hσ.trans (hf y hy hd)) (hf y hy hd) h (hfar y hy)
    have h1 : σ / R ≤ f w := h1
    rw [map_smul, smul_eq_mul]
    calc σ / (8 * k) = ρ * (σ / R) := by rw [hρ]; field_simp
      _ ≤ ρ * f w := mul_le_mul_of_nonneg_left h1 hρ0.le

/-- **Similarities carry planned moves to planned moves**: `φ` is a similarity with the linear part
`L` and the ratio `c`. -/
theorem Good.map {k : ℕ} {S : Set P} {o v : P} {R c : ℝ} (hc : 0 < c) (L : P →ₗ[ℝ] P)
    (hL : ∀ u, ‖L u‖ = c * ‖u‖) (φ : P → P) (hφ : ∀ u w, φ u - φ w = L (u - w))
    (h : Good k S o R v) : Good k (φ '' S) (φ o) (c * R) (L v) := by
  have hd : ∀ a b, dist (φ a) (φ b) = c * dist a b := fun a b => by
    rw [dist_eq_norm, hφ, hL, dist_eq_norm]
  have hin : ∀ a b, ⟪L a, L b⟫ = c ^ 2 * ⟪a, b⟫ := fun a b => by
    have h1 := norm_add_sq_real (L a) (L b)
    have h2 := norm_add_sq_real a b
    rw [← map_add, hL, hL, hL] at h1
    linear_combination (-1 / 2 : ℝ) * h1 + (c ^ 2 / 2) * h2
  have hdist : ∀ y, c * R / 2 < dist (φ o) (φ y) → R / 2 < dist o y := fun y hy => by
    rw [hd] at hy
    have : c * (R / 2) < c * dist o y := by linarith
    exact lt_of_mul_lt_mul_left this hc.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [hd]; exact mul_le_mul_of_nonneg_left (h.far y hy) hc.le
  · obtain ⟨y, hy, he⟩ := h.att
    exact ⟨φ y, ⟨y, hy, rfl⟩, by rw [hd, he]⟩
  · rintro _ ⟨y, hy, rfl⟩ hy'
    rw [hφ, hin, hL]
    have := mul_le_mul_of_nonneg_left (h.safe y hy (hdist y hy')) (sq_nonneg c)
    linarith
  · rw [hL, mul_div_assoc]; exact mul_le_mul_of_nonneg_left h.short hc.le
  · have hφ0 : ∀ u, φ u = φ 0 + L u := fun u => by
      have := hφ u 0
      rw [sub_zero] at this
      rw [← this]; abel
    have hconv : Convex ℝ {x : P | φ x ∈ convexHull ℝ (φ '' S)} := by
      intro a ha b hb s t hs ht hst
      have := convex_convexHull ℝ (φ '' S) ha hb hs ht hst
      change φ (s • a + t • b) ∈ convexHull ℝ (φ '' S)
      have he : φ (s • a + t • b) = s • φ a + t • φ b := by
        rw [hφ0 (s • a + t • b), hφ0 a, hφ0 b, map_add, map_smul, map_smul, smul_add, smul_add]
        nth_rewrite 1 [← one_smul ℝ (φ 0)]
        rw [← hst, add_smul]
        abel
      rw [he]; exact this
    have hsub : S ⊆ {x : P | φ x ∈ convexHull ℝ (φ '' S)} := fun y hy =>
      subset_convexHull ℝ (φ '' S) ⟨y, hy, rfl⟩
    have h1 : φ (o + (4 : ℝ) • v) ∈ convexHull ℝ (φ '' S) := convexHull_min hsub hconv h.hull
    have h2 : φ (o + (4 : ℝ) • v) = φ o + (4 : ℝ) • L v := by
      rw [hφ0 (o + (4 : ℝ) • v), hφ0 o, map_add, map_smul, add_assoc]
    rw [← h2]; exact h1
  · intro hR f σ hσ hf
    refine h.prog ((mul_pos_iff_of_pos_left hc).1 hR) (f ∘ₗ L) σ hσ fun y hy hy' => ?_
    have := hf (φ y) ⟨y, hy, rfl⟩ (by rw [hd]; linarith [mul_lt_mul_of_pos_left hy' hc])
    rwa [hφ] at this

/-! ## Abstract runs -/

/-- The points that robot `i` sees in the configuration `c`: the visibility radius is `1`. -/
def seenSet {N : ℕ} (c : Config N) (i : Fin N) : Set P := {y | ∃ j, dist (c i) (c j) ≤ 1 ∧ y = c j}

/-- **A k-ASYNC run of the algorithm in global coordinates**: the locations `x`, the points `γ`
where the current moves will end (stops by the adversary included), the robot that looks at each
time, and the waiting robots. -/
structure KRun (N k : ℕ) (δ : ℝ) where
  /-- the locations of the robots -/
  x : ℕ → Config N
  /-- the ends of the current moves -/
  γ : ℕ → Config N
  /-- the robot that looks at each time, if any -/
  looker : ℕ → Option (Fin N)
  /-- the robot waits -/
  idle : ℕ → Fin N → Prop
  /-- at the start every robot waits -/
  init : ∀ i, idle 0 i
  /-- a waiting robot is at the end of its move -/
  idle_γ : ∀ t i, idle t i → γ t i = x t i
  /-- only waiting robots look -/
  look_idle : ∀ t i, looker t = some i → idle t i
  /-- a robot that has looked does not wait -/
  look_busy : ∀ t i, looker t = some i → ¬ idle (t + 1) i
  /-- a cycle starts with a *Look* -/
  busy : ∀ t i, ¬ idle (t + 1) i → ¬ idle t i ∨ looker t = some i
  /-- a *Look* moves nobody -/
  look_x : ∀ t i, looker t = some i → x (t + 1) = x t
  /-- a *Look* changes only the destination of the robot that looks -/
  look_other : ∀ t i j, looker t = some i → j ≠ i → γ (t + 1) j = γ t j
  /-- the robot that looks plans a move of the algorithm and stops on the way, at the target or
  after the distance `δ` at least -/
  look : ∀ t i, looker t = some i → ∃ R v, Good k (seenSet (x t) i) (x t i) R v ∧
    γ (t + 1) i ∈ segment ℝ (x t i) (x t i + v) ∧
    (γ (t + 1) i = x t i + v ∨ δ ≤ dist (x t i) (γ (t + 1) i))
  /-- without a *Look* the destinations stay -/
  move_γ : ∀ t, looker t = none → γ (t + 1) = γ t
  /-- without a *Look* every robot advances along the segment to its destination -/
  move_seg : ∀ t, looker t = none → ∀ i, x (t + 1) i ∈ segment ℝ (x t i) (γ t i)
  /-- k-ASYNC: inside a cycle of a robot every other robot looks at most `k` times -/
  bound : ∀ i j a b, i ≠ j → looker a = some i → a ≤ b → (∀ s, a < s → s ≤ b → ¬ idle s i) →
    ((Finset.Ico (a + 1) (b + 1)).filter fun s => looker s = some j).card ≤ k
  /-- after every time, every robot looks and later waits again -/
  fair : ∀ i T, ∃ a ≥ T, looker a = some i ∧ ∃ b > a, idle b i

namespace KRun

variable {N k : ℕ} {δ : ℝ}

/-- A robot that does not look keeps its destination and advances towards it. -/
theorem step_of_ne (r : KRun N k δ) {t : ℕ} {i : Fin N} (h : r.looker t ≠ some i) :
    r.γ (t + 1) i = r.γ t i ∧ r.x (t + 1) i ∈ segment ℝ (r.x t i) (r.γ t i) := by
  cases hl : r.looker t with
  | none => exact ⟨by rw [r.move_γ t hl], r.move_seg t hl i⟩
  | some j =>
    have hij : i ≠ j := fun e => h (by rw [hl, e])
    exact ⟨r.look_other t j i hl hij, by rw [r.look_x t j hl]; exact left_mem_segment ℝ _ _⟩

/-! ## Connectivity: the potential of a pair -/

/-- The number of *Look*s of `j` after time `a` and before time `t`. -/
def cnt (r : KRun N k δ) (a t : ℕ) (j : Fin N) : ℕ :=
  ((Finset.Ico (a + 1) t).filter fun s => r.looker s = some j).card

/-- **The credit of robot `i` against robot `j`** at time `t`: `A` is the place of its last *Look*,
`α` the number of *Look*s that `j` may still do in the current cycle of `i` (`0` when `i` waits). -/
structure Cred (r : KRun N k δ) (t : ℕ) (i j : Fin N) (A : P) (α : ℕ) : Prop where
  /-- the credit is `k` minus the *Look*s of `j` in the current cycle of `i` -/
  cred : (r.idle t i ∧ α = 0) ∨ ∃ a < t, r.looker a = some i ∧
    (∀ s, a < s → s ≤ t → ¬ r.idle s i) ∧ α + r.cnt a t j = k
  /-- the points ahead are further from `A` than from the robot, and near `A` -/
  near : ∀ q ∈ segment ℝ (r.x t i) (r.γ t i), dist q (r.x t i) ≤ dist q A ∧
    dist q A ≤ 1 / (8 * k)

/-- Two consecutive pieces of a segment. -/
theorem dist_le_of_segment {x y x' q : P} (hx : x' ∈ segment ℝ x y) (hq : q ∈ segment ℝ x' y) :
    dist q x' ≤ dist q x := by
  rw [mem_segment_iff_wbtw] at hx hq
  have hw : Wbtw ℝ x x' q := hx.trans_right_left hq
  have h := hw.dist_add_dist
  rw [dist_comm q x', dist_comm q x]
  linarith [dist_nonneg (x := x) (y := x')]

/-- One step of a robot that does not look: the credit pays for a *Look* of the other robot. -/
theorem Cred.step {r : KRun N k δ} {t : ℕ} {i j : Fin N} {A : P} {α : ℕ}
    (h : r.Cred t i j A α) (hij : i ≠ j) (hl : r.looker t ≠ some i) :
    ∃ A' α', r.Cred (t + 1) i j A' α' ∧ ∀ p ∈ segment ℝ (r.x (t + 1) i) (r.γ (t + 1) i),
      p ∈ segment ℝ (r.x t i) (r.γ t i) ∧
      (α' : ℝ) * dist p A' ^ 2 ≤ α * dist p A ^ 2 ∧
      (r.looker t = some j →
        (α' : ℝ) * dist p A' ^ 2 + dist p (r.x t i) ^ 2 ≤ α * dist p A ^ 2) := by
  obtain ⟨hγ, hx⟩ := r.step_of_ne hl
  have hsub : segment ℝ (r.x (t + 1) i) (r.γ (t + 1) i) ⊆ segment ℝ (r.x t i) (r.γ t i) := by
    rw [hγ]
    exact (convex_segment _ _).segment_subset hx (right_mem_segment ℝ _ _)
  by_cases hid : r.idle (t + 1) i
  · have hg := r.idle_γ _ _ hid
    refine ⟨r.x (t + 1) i, 0, ⟨Or.inl ⟨hid, rfl⟩, ?_⟩, ?_⟩
    · intro q hq
      rw [hg, segment_same, Set.mem_singleton_iff] at hq
      subst hq
      rw [dist_self]
      exact ⟨le_rfl, by positivity⟩
    · intro p hp
      have hp' := hsub hp
      rw [hg, segment_same, Set.mem_singleton_iff] at hp
      refine ⟨hp', by simp; positivity, fun hj => ?_⟩
      rw [hp, r.look_x t j hj, dist_self]
      simp; positivity
  · have hb : ¬ r.idle t i := (r.busy t i hid).resolve_right hl
    rcases h.cred with ⟨h0, -⟩ | ⟨a, hat, hla, hph, hc⟩
    · exact absurd h0 hb
    have hph' : ∀ s, a < s → s ≤ t + 1 → ¬ r.idle s i := by
      intro s hs hst
      rcases Nat.lt_or_ge t s with h1 | h1
      · obtain rfl : s = t + 1 := by omega
        exact hid
      · exact hph s hs h1
    have hnear : ∀ q ∈ segment ℝ (r.x (t + 1) i) (r.γ (t + 1) i),
        dist q (r.x (t + 1) i) ≤ dist q A ∧ dist q A ≤ 1 / (8 * k) := by
      intro q hq
      refine ⟨le_trans ?_ (h.near q (hsub hq)).1, (h.near q (hsub hq)).2⟩
      rw [hγ] at hq
      exact dist_le_of_segment hx hq
    have hI : Finset.Ico (a + 1) (t + 1) = insert t (Finset.Ico (a + 1) t) := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    by_cases hj : r.looker t = some j
    · have hcnt : r.cnt a (t + 1) j = r.cnt a t j + 1 := by
        unfold cnt
        rw [hI, Finset.filter_insert, ite_eq_left hj, Finset.card_insert_of_notMem (by simp)]
      have hle : r.cnt a (t + 1) j ≤ k :=
        r.bound i j a t hij hla hat.le hph
      refine ⟨A, α - 1, ⟨Or.inr ⟨a, by omega, hla, hph', by omega⟩, hnear⟩, fun p hp => ?_⟩
      have hα : ((α - 1 : ℕ) : ℝ) = α - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have h1 := (h.near p (hsub hp)).1
      have h2 : dist p (r.x t i) ^ 2 ≤ dist p A ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
      rw [hα]
      exact ⟨hsub hp, by nlinarith [sq_nonneg (dist p A)], fun _ => by linarith⟩
    · have hcnt : r.cnt a (t + 1) j = r.cnt a t j := by
        unfold cnt
        rw [hI, Finset.filter_insert, ite_eq_right hj]
      exact ⟨A, α, ⟨Or.inr ⟨a, by omega, hla, hph', by omega⟩, hnear⟩,
        fun p hp => ⟨hsub hp, le_rfl, fun h => absurd h hj⟩⟩

/-- A robot that looks gets the full credit `k`; the points ahead of it are `x + a` with `a` a part
of the planned move. -/
theorem cred_look (r : KRun N k δ) {t : ℕ} {i : Fin N} (j : Fin N)
    (hl : r.looker t = some i) :
    ∃ R v, Good k (seenSet (r.x t) i) (r.x t i) R v ∧ R ≤ 1 ∧
      r.Cred (t + 1) i j (r.x t i) k ∧
      ∀ p ∈ segment ℝ (r.x (t + 1) i) (r.γ (t + 1) i),
        ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ p = r.x t i + τ • v := by
  obtain ⟨R, v, hg, hseg, -⟩ := r.look t i hl
  have hR : R ≤ 1 := by
    obtain ⟨y, ⟨l, hl1, rfl⟩, hy⟩ := hg.att
    rw [← hy]; exact hl1
  have hx : r.x (t + 1) = r.x t := r.look_x t i hl
  have hp : ∀ p ∈ segment ℝ (r.x (t + 1) i) (r.γ (t + 1) i),
      ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ p = r.x t i + τ • v := by
    intro p hp
    rw [hx] at hp
    have h1 := (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hseg hp
    rw [segment_eq_image'] at h1
    obtain ⟨τ, ⟨h0, h1⟩, rfl⟩ := h1
    exact ⟨τ, h0, h1, by simp⟩
  refine ⟨R, v, hg, hR, ⟨Or.inr ⟨t, by omega, hl, ?_, ?_⟩, ?_⟩, hp⟩
  · intro s h1 h2
    obtain rfl : s = t + 1 := by omega
    exact r.look_busy t i hl
  · unfold cnt; simp
  · intro q hq
    rw [hx]
    refine ⟨le_rfl, ?_⟩
    obtain ⟨τ, h0, h1, rfl⟩ := hp q hq
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    calc τ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
      _ ≤ R / (8 * k) := by rw [one_mul]; exact hg.short
      _ ≤ 1 / (8 * k) := div_le_div_of_nonneg_right hR (by positivity)

/-- Every robot has a credit at every time. -/
theorem exists_cred (r : KRun N k δ) {i j : Fin N} (hij : i ≠ j) :
    ∀ t, ∃ A α, r.Cred t i j A α := by
  intro t
  induction t with
  | zero =>
    refine ⟨r.x 0 i, 0, ⟨Or.inl ⟨r.init i, rfl⟩, fun q hq => ?_⟩⟩
    rw [r.idle_γ 0 i (r.init i), segment_same, Set.mem_singleton_iff] at hq
    subst hq
    rw [dist_self]
    exact ⟨le_rfl, by positivity⟩
  | succ t ih =>
    obtain ⟨A, α, h⟩ := ih
    by_cases hl : r.looker t = some i
    · obtain ⟨R, v, -, -, h', -⟩ := r.cred_look j hl
      exact ⟨_, _, h'⟩
    · obtain ⟨A', α', h', -⟩ := h.step hij hl
      exact ⟨A', α', h'⟩

/-- **The potential of a pair** at time `t`: all points that lie ahead of the two robots on their
current moves are at distance at most `1`, with a margin for the *Look*s still to come. -/
def Inv (r : KRun N k δ) (t : ℕ) (i j : Fin N) : Prop :=
  ∃ A α B β, r.Cred t i j A α ∧ r.Cred t j i B β ∧
    ∀ p ∈ segment ℝ (r.x t i) (r.γ t i), ∀ q ∈ segment ℝ (r.x t j) (r.γ t j),
      dist p q ^ 2 + α * dist p A ^ 2 + β * dist q B ^ 2 ≤ 1

/-- The potential is symmetric. -/
theorem Inv.symm {r : KRun N k δ} {t : ℕ} {i j : Fin N} (h : r.Inv t i j) : r.Inv t j i := by
  obtain ⟨A, α, B, β, h1, h2, h3⟩ := h
  refine ⟨B, β, A, α, h2, h1, fun p hp q hq => ?_⟩
  have := h3 q hq p hp
  rw [dist_comm p q]; linarith

/-- Two robots with the potential see each other. -/
theorem Inv.dist_le {r : KRun N k δ} {t : ℕ} {i j : Fin N} (h : r.Inv t i j) :
    dist (r.x t i) (r.x t j) ≤ 1 := by
  obtain ⟨A, α, B, β, -, -, h3⟩ := h
  have h := h3 _ (left_mem_segment ℝ _ _) _ (left_mem_segment ℝ _ _)
  have h1 : 0 ≤ (α : ℝ) * dist (r.x t i) A ^ 2 := by positivity
  have h2 : 0 ≤ (β : ℝ) * dist (r.x t j) B ^ 2 := by positivity
  nlinarith [dist_nonneg (x := r.x t i) (y := r.x t j)]

/-- A credit is at most `k`. -/
theorem Cred.le {r : KRun N k δ} {t : ℕ} {i j : Fin N} {A : P} {α : ℕ}
    (h : r.Cred t i j A α) : α ≤ k := by
  rcases h.cred with ⟨-, h⟩ | ⟨a, -, -, -, h⟩ <;> omega

/-- The credit term is small. -/
theorem Cred.small {r : KRun N k δ} (hk : 1 ≤ k) {t : ℕ} {i j : Fin N} {A : P} {α : ℕ}
    (h : r.Cred t i j A α) {p : P} (hp : p ∈ segment ℝ (r.x t i) (r.γ t i)) :
    dist p (r.x t i) ≤ 1 / 8 ∧ (α : ℝ) * dist p A ^ 2 ≤ 1 / 64 := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨h1, h2⟩ := h.near p hp
  have hα : (α : ℝ) ≤ k := by exact_mod_cast h.le
  have h3 : dist p A * (8 * k) ≤ 1 := by rwa [le_div_iff₀ (by linarith)] at h2
  have h0 := dist_nonneg (x := p) (y := A)
  have h4 : dist p A ≤ 1 / 8 := by nlinarith
  refine ⟨h1.trans h4, ?_⟩
  calc (α : ℝ) * dist p A ^ 2 ≤ k * dist p A ^ 2 :=
        mul_le_mul_of_nonneg_right hα (sq_nonneg _)
    _ = (dist p A * (8 * k)) * dist p A / 8 := by ring
    _ ≤ 1 / 64 := by nlinarith

/-- **Two robots at distance at most `1/2` have the potential**, at any time. -/
theorem inv_of_close (r : KRun N k δ) (hk : 1 ≤ k) {t : ℕ} {i j : Fin N} (hij : i ≠ j)
    (h : dist (r.x t i) (r.x t j) ≤ 1 / 2) : r.Inv t i j := by
  obtain ⟨A, α, hA⟩ := r.exists_cred hij t
  obtain ⟨B, β, hB⟩ := r.exists_cred hij.symm t
  refine ⟨A, α, B, β, hA, hB, fun p hp q hq => ?_⟩
  obtain ⟨h1, h2⟩ := hA.small hk hp
  obtain ⟨h3, h4⟩ := hB.small hk hq
  have h5 : dist p q ≤ 3 / 4 := by
    have := dist_triangle4 p (r.x t i) (r.x t j) q
    rw [dist_comm (r.x t j) q] at this
    linarith
  nlinarith [dist_nonneg (x := p) (y := q)]

/-- The potential passes a *Look* of one of the two robots: the safe region pays. -/
theorem Inv.look {r : KRun N k δ} (hk : 1 ≤ k) {t : ℕ} {i j : Fin N} (hij : i ≠ j)
    (h : r.Inv t i j) (hl : r.looker t = some i) : r.Inv (t + 1) i j := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlj : r.looker t ≠ some j := fun e => hij (Option.some.inj (hl.symm.trans e))
  have hsee := h.dist_le
  have hx : r.x (t + 1) = r.x t := r.look_x t i hl
  by_cases hclose : dist (r.x t i) (r.x t j) ≤ 1 / 2
  · exact r.inv_of_close hk hij (by rw [hx]; exact hclose)
  obtain ⟨A, α, B, β, -, hB, h3⟩ := h
  obtain ⟨R, v, hg, hR, hA', hp'⟩ := r.cred_look j hl
  obtain ⟨B', β', hB', hq'⟩ := hB.step hij.symm hlj
  refine ⟨_, _, B', β', hA', hB', fun p hp q hq => ?_⟩
  obtain ⟨τ, h0, h1, rfl⟩ := hp' p hp
  obtain ⟨hq1, -, hq3⟩ := hq' q hq
  have hq3 := hq3 hl
  have h4 := h3 _ (left_mem_segment ℝ _ _) q hq1
  have h4' : 0 ≤ (α : ℝ) * dist (r.x t i) A ^ 2 := by positivity
  have hsafe := hg.safe (r.x t j) ⟨j, hsee, rfl⟩ (by linarith)
  set a := τ • v with ha
  have hna : ‖a‖ ^ 2 = τ ^ 2 * ‖v‖ ^ 2 := by
    rw [ha, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h5 : 4 * k * ‖a‖ ^ 2 ≤ ⟪r.x t j - r.x t i, a⟫ := by
    rw [hna, ha, real_inner_smul_right]
    have e1 : τ * (4 * k * ‖v‖ ^ 2) ≤ τ * ⟪r.x t j - r.x t i, v⟫ :=
      mul_le_mul_of_nonneg_left hsafe h0
    have e2 : τ ^ 2 * (4 * k * ‖v‖ ^ 2) ≤ τ * (4 * k * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  have h6 : dist (r.x t i + a) q ^ 2 =
      dist (r.x t i) q ^ 2 - 2 * ⟪r.x t j - r.x t i, a⟫ - 2 * ⟪q - r.x t j, a⟫ + ‖a‖ ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm,
      show r.x t i + a - q = (r.x t i - q) + a by abel, norm_add_sq_real,
      show r.x t i - q = -((r.x t j - r.x t i) + (q - r.x t j)) by abel, inner_neg_left,
      inner_add_left]
    ring
  have h7 : -(2 * ⟪q - r.x t j, a⟫) ≤ dist q (r.x t j) ^ 2 + ‖a‖ ^ 2 := by
    have := norm_add_sq_real (q - r.x t j) a
    rw [dist_eq_norm]
    nlinarith [sq_nonneg ‖q - r.x t j + a‖]
  have h8 : dist (r.x t i + a) (r.x t i) ^ 2 = ‖a‖ ^ 2 := by
    rw [dist_eq_norm, add_sub_cancel_left]
  have h9 : 2 * ‖a‖ ^ 2 ≤ 7 * (k * ‖a‖ ^ 2) := by nlinarith [sq_nonneg ‖a‖]
  rw [h8, h6]
  linarith

/-- **The potential is kept by every step** ([Kirkpatrick2024Separating] Theorem 4, p. 19). -/
theorem Inv.step {r : KRun N k δ} (hk : 1 ≤ k) {t : ℕ} {i j : Fin N} (hij : i ≠ j)
    (h : r.Inv t i j) : r.Inv (t + 1) i j := by
  by_cases hi : r.looker t = some i
  · exact h.look hk hij hi
  by_cases hj : r.looker t = some j
  · exact (h.symm.look hk hij.symm hj).symm
  obtain ⟨A, α, B, β, hA, hB, h3⟩ := h
  obtain ⟨A', α', hA', hp'⟩ := hA.step hij hi
  obtain ⟨B', β', hB', hq'⟩ := hB.step hij.symm hj
  refine ⟨A', α', B', β', hA', hB', fun p hp q hq => ?_⟩
  obtain ⟨h1, h2, -⟩ := hp' p hp
  obtain ⟨h4, h5, -⟩ := hq' q hq
  have := h3 p h1 q h4
  linarith

/-- **Two robots stay visible** once they have the potential. -/
theorem Inv.visible {r : KRun N k δ} (hk : 1 ≤ k) {t₀ : ℕ} {i j : Fin N} (hij : i ≠ j)
    (h : r.Inv t₀ i j) : ∀ t ≥ t₀, dist (r.x t i) (r.x t j) ≤ 1 := by
  have : ∀ t ≥ t₀, r.Inv t i j := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact h
    | succ t _ ih => exact ih.step hk hij
  exact fun t ht => (this t ht).dist_le

/-- **Robots that see each other at the start have the potential.** -/
theorem inv_zero (r : KRun N k δ) {i j : Fin N}
    (h : dist (r.x 0 i) (r.x 0 j) ≤ 1) : r.Inv 0 i j := by
  have key : ∀ l m, r.Cred 0 l m (r.x 0 l) 0 := by
    refine fun l m => ⟨Or.inl ⟨r.init l, rfl⟩, fun q hq => ?_⟩
    rw [r.idle_γ 0 l (r.init l), segment_same, Set.mem_singleton_iff] at hq
    subst hq
    rw [dist_self]
    exact ⟨le_rfl, by positivity⟩
  refine ⟨_, _, _, _, key i j, key j i, fun p hp q hq => ?_⟩
  rw [r.idle_γ 0 _ (r.init _), segment_same, Set.mem_singleton_iff] at hp hq
  subst hp hq
  simp only [Nat.cast_zero, zero_mul, add_zero]
  nlinarith [dist_nonneg (x := r.x 0 i) (y := r.x 0 j)]

/-- **Strong neighbours**: from some time on the two robots always see each other. -/
def Strong (r : KRun N k δ) (i j : Fin N) : Prop :=
  ∃ T, ∀ t ≥ T, dist (r.x t i) (r.x t j) ≤ 1

/-- Robots that are not strong neighbours are never at distance at most `1/2`
([Kirkpatrick2024Separating] Sect. 4.2.2, p. 25). -/
theorem far_of_not_strong (r : KRun N k δ) (hk : 1 ≤ k) {i j : Fin N} (h : ¬ r.Strong i j)
    (t : ℕ) : 1 / 2 < dist (r.x t i) (r.x t j) := by
  by_contra hcon
  have hij : i ≠ j := by
    rintro rfl
    exact h ⟨0, fun t _ => by rw [dist_self]; exact zero_le_one⟩
  exact h ⟨t, (r.inv_of_close hk hij (not_lt.1 hcon)).visible hk hij⟩

/-! ## Congregation: the nested hulls -/

/-- The locations and the ends of the current moves at time `t`. -/
def values (r : KRun N k δ) (t : ℕ) : Set P := Set.range (r.x t) ∪ Set.range (r.γ t)

/-- **The hull** of the locations and the ends of the current moves (`CH_t`, p. 26). -/
def K (r : KRun N k δ) (t : ℕ) : Set P := convexHull ℝ (r.values t)

/-- The locations lie in the hull. -/
theorem x_mem (r : KRun N k δ) (t : ℕ) (i : Fin N) : r.x t i ∈ r.K t :=
  subset_convexHull ℝ _ (Or.inl ⟨i, rfl⟩)

/-- The ends of the moves lie in the hull. -/
theorem γ_mem (r : KRun N k δ) (t : ℕ) (i : Fin N) : r.γ t i ∈ r.K t :=
  subset_convexHull ℝ _ (Or.inr ⟨i, rfl⟩)

/-- What a robot sees lies in the hull. -/
theorem seen_sub (r : KRun N k δ) (t : ℕ) (i : Fin N) : seenSet (r.x t) i ⊆ r.K t := by
  rintro _ ⟨j, -, rfl⟩
  exact r.x_mem t j

/-- The target of a planned move lies in the hull of what the robot sees. -/
theorem target_mem {S : Set P} {o v : P} {R : ℝ} (h : Good k S o R v) (ho : o ∈ S) :
    o + v ∈ convexHull ℝ S := by
  refine (convex_convexHull ℝ S).segment_subset (subset_convexHull ℝ S ho) h.hull ?_
  rw [segment_eq_image']
  refine ⟨1 / 4, by norm_num, ?_⟩
  simp only [add_sub_cancel_left, smul_smul]
  norm_num

/-- **The hull never grows** (p. 26). -/
theorem K_succ (r : KRun N k δ) (t : ℕ) : r.K (t + 1) ⊆ r.K t := by
  have hc : Convex ℝ (r.K t) := convex_convexHull ℝ _
  have hγ : ∀ i, r.γ (t + 1) i ∈ r.K t := by
    intro i
    by_cases hl : r.looker t = some i
    · obtain ⟨R, v, hg, hseg, -⟩ := r.look t i hl
      refine hc.segment_subset (r.x_mem t i) ?_ hseg
      exact convexHull_min (r.seen_sub t i) hc
        (target_mem hg ⟨i, by rw [dist_self]; exact zero_le_one, rfl⟩)
    · rw [(r.step_of_ne hl).1]; exact r.γ_mem t i
  have hx : ∀ i, r.x (t + 1) i ∈ r.K t := by
    intro i
    by_cases hl : r.looker t = some i
    · rw [r.look_x t i hl]; exact r.x_mem t i
    · exact hc.segment_subset (r.x_mem t i) (r.γ_mem t i) (r.step_of_ne hl).2
  refine convexHull_min ?_ hc
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact hx i
  · exact hγ i

/-- The hulls are nested. -/
theorem K_anti (r : KRun N k δ) : Antitone r.K := antitone_nat_of_succ_le r.K_succ

/-- The hulls are compact. -/
theorem K_compact (r : KRun N k δ) (t : ℕ) : IsCompact (r.K t) :=
  ((Set.finite_range _).union (Set.finite_range _)).isCompact_convexHull ℝ

/-- The limit of the hulls. -/
def Kinf (r : KRun N k δ) : Set P := ⋂ t, r.K t

/-- The limit of the hulls is not empty. -/
theorem Kinf_nonempty (r : KRun N k δ) (hN : 0 < N) : r.Kinf.Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed r.K r.K_succ
    (fun t => ⟨_, r.x_mem t ⟨0, hN⟩⟩) (r.K_compact 0) fun t => (r.K_compact t).isClosed

/-- The limit of the hulls is compact. -/
theorem Kinf_compact (r : KRun N k δ) : IsCompact r.Kinf :=
  (r.K_compact 0).of_isClosed_subset (isClosed_iInter fun t => (r.K_compact t).isClosed)
    (Set.iInter_subset _ 0)

/-- The hulls get into every open set that contains their limit. -/
theorem exists_K_subset (r : KRun N k δ) {U : Set P} (hU : IsOpen U) (h : r.Kinf ⊆ U) :
    ∃ T, r.K T ⊆ U :=
  exists_subset_nhds_of_isCompact' r.K_anti.directed_ge r.K_compact
    (fun t => (r.K_compact t).isClosed) (hU.mem_nhdsSet.2 h)

/-! ### The cap of an extreme point -/

/-- The setting of p. 27 of the paper: `e` is a point of the limit hull at the largest distance
`ρ > 0` from the point `c` of the limit hull; `f` measures the depth below `e` towards `c`. -/
structure Cap (r : KRun N k δ) (c e : P) (ρ : ℝ) (f : P →ₗ[ℝ] ℝ) : Prop where
  /-- the distance is positive -/
  pos : 0 < ρ
  /-- `c` lies in the limit hull -/
  cmem : c ∈ r.Kinf
  /-- `e` lies in the limit hull -/
  emem : e ∈ r.Kinf
  /-- the distance of `e` and `c` -/
  de : dist e c = ρ
  /-- no point of the limit hull is further from `c` -/
  furthest : ∀ y ∈ r.Kinf, dist y c ≤ ρ
  /-- the depth, times `ρ` -/
  feq : ∀ y, ρ * f y = ⟪y, c - e⟫

namespace Cap

variable {r : KRun N k δ} {c e : P} {ρ : ℝ} {f : P →ₗ[ℝ] ℝ}

/-- The hulls get into every larger ball. -/
theorem ball (h : r.Cap c e ρ f) {η : ℝ} (hη : 0 < η) :
    ∃ T, ∀ t ≥ T, ∀ y ∈ r.K t, dist y c < ρ + η := by
  obtain ⟨T, hT⟩ := r.exists_K_subset (U := Metric.ball c (ρ + η)) Metric.isOpen_ball
    fun y hy => Metric.mem_ball.2 (by have := h.furthest y hy; linarith)
  exact ⟨T, fun t ht y hy => hT (r.K_anti ht hy)⟩

/-- The depth is `1`-Lipschitz. -/
theorem lip (h : r.Cap c e ρ f) (y : P) : f y ≤ ‖y‖ := by
  have h1 := real_inner_le_norm y (c - e)
  rw [← h.feq, ← dist_eq_norm, dist_comm c e, h.de, mul_comm ‖y‖] at h1
  exact le_of_mul_le_mul_left h1 h.pos

/-- The distance to `e` in terms of the distance to `c` and the depth. -/
theorem dist_sq (h : r.Cap c e ρ f) (y : P) :
    dist y e ^ 2 = dist y c ^ 2 - ρ ^ 2 + 2 * ρ * f (y - e) := by
  have h1 := h.feq (y - e)
  have h2 : ‖c - e‖ = ρ := by rw [← dist_eq_norm, dist_comm, h.de]
  have h3 : ‖y - c‖ ^ 2 = ‖y - e‖ ^ 2 - 2 * ⟪y - e, c - e⟫ + ‖c - e‖ ^ 2 := by
    rw [← norm_sub_sq_real]; congr 2; abel
  rw [dist_eq_norm, dist_eq_norm, h3, h2, ← h1]
  ring

/-- Points of a slightly larger ball are not much above `e`. -/
theorem above (h : r.Cap c e ρ f) {y : P} {η : ℝ} (hy : dist y c < ρ + η) :
    -η ≤ f (y - e) := by
  have h1 := h.lip (c - y)
  have h2 : f (c - e) = ρ := by
    have := h.feq (c - e)
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm, h.de] at this
    nlinarith [h.pos]
  rw [← dist_eq_norm, dist_comm] at h1
  have h3 : f (y - e) = f (c - e) - f (c - y) := by rw [← map_sub]; congr 1; abel
  linarith

/-- **A robot that looks and sees far, or that is deep already, ends deep**
([Kirkpatrick2024Separating] Lemma 6, p. 27, with the stops of the model). -/
theorem deep (h : r.Cap c e ρ f) (hk : 1 ≤ k) (hδ : 0 < δ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ s > 0, ∃ T, ∀ t ≥ T, ∀ i, r.looker t = some i →
      ((∃ j, dist (r.x t i) (r.x t j) ≤ 1 ∧ ζ ≤ dist (r.x t i) (r.x t j)) ∨
        ζ ≤ f (r.x t i - e)) → s ≤ f (r.γ (t + 1) i - e) := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hρ := h.pos
  have h8 : (0 : ℝ) < 8 * k := by linarith
  -- `s₀`: a point at depth at most `s₀` of the slightly larger ball is at distance `≤ ζ/8` from `e`
  obtain ⟨s₀, hs0, hs1, hs2⟩ : ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ ζ ∧ 2 * ρ * s₀ ≤ (ζ / 8) ^ 2 / 2 := by
    refine ⟨min ζ ((ζ / 8) ^ 2 / (4 * ρ)), lt_min hζ (by positivity), min_le_left _ _, ?_⟩
    have := min_le_right ζ ((ζ / 8) ^ 2 / (4 * ρ))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set m := min 1 δ with hm
  have hm0 : 0 < m := lt_min one_pos hδ
  have hm1 : m ≤ 1 := min_le_left _ _
  set b := m * (s₀ / 2 / (8 * k)) with hb
  have hb0 : 0 < b := by positivity
  obtain ⟨η, hη0, hη1, hη2, hη3, hη4⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ ρ ∧ 3 * ρ * η ≤ (ζ / 8) ^ 2 / 2 ∧
      η ≤ s₀ / 2 ∧ η ≤ b / 2 := by
    refine ⟨min (min ρ ((ζ / 8) ^ 2 / (6 * ρ))) (min (s₀ / 2) (b / 2)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), ?_, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
    have := (min_le_left (min ρ ((ζ / 8) ^ 2 / (6 * ρ))) (min (s₀ / 2) (b / 2))).trans
      (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨T, hT⟩ := h.ball hη0
  refine ⟨min (s₀ / 4) (b / 2), by positivity, T, fun t ht i hl hor => ?_⟩
  obtain ⟨R, v, hg, hseg, hstop⟩ := r.look t i hl
  set o := r.x t i with ho
  have hoS : o ∈ seenSet (r.x t) i := ⟨i, by rw [dist_self]; exact zero_le_one, rfl⟩
  have hK : ∀ y ∈ seenSet (r.x t) i, dist y c < ρ + η := fun y hy =>
    hT t ht y (r.seen_sub t i hy)
  have hoa := h.above (hK o hoS)
  rw [segment_eq_image'] at hseg
  obtain ⟨τ, ⟨hτ0, hτ1⟩, hτ⟩ := hseg
  have hτ : r.γ (t + 1) i = o + τ • v := by rw [← hτ]; simp
  have hfγ : f (r.γ (t + 1) i - e) = f (o - e) + τ * f v := by
    rw [hτ, show o + τ • v - e = (o - e) + τ • v by abel, map_add, map_smul, smul_eq_mul]
  rw [hfγ]
  rcases le_or_gt (s₀ / 2) (f (o - e)) with hcase | hcase
  · -- the robot is deep: it keeps three quarters of its depth
    refine (min_le_left _ _).trans ?_
    have h1 : o + (4 : ℝ) • v ∈ r.K t :=
      convexHull_min (r.seen_sub t i) (convex_convexHull ℝ _) hg.hull
    have h2 := h.above (hT t ht _ h1)
    rw [show o + (4 : ℝ) • v - e = (o - e) + (4 : ℝ) • v by abel, map_add, map_smul,
      smul_eq_mul] at h2
    have h3 : -((f (o - e) + η) / 4) ≤ f v := by linarith
    have h4 : -((f (o - e) + η) / 4) ≤ τ * f v := by
      have h5 : τ * -((f (o - e) + η) / 4) ≤ τ * f v := mul_le_mul_of_nonneg_left h3 hτ0
      nlinarith
    linarith
  · -- the robot is high: it sees far, all distant robots are deep, and it advances downwards
    refine (min_le_right _ _).trans ?_
    obtain ⟨j, hj1, hj2⟩ := hor.resolve_right (by linarith)
    have hRζ : ζ ≤ R := hj2.trans (hg.far _ ⟨j, hj1, rfl⟩)
    have hR1 : R ≤ 1 := by
      obtain ⟨y, ⟨l, hl1, rfl⟩, hy⟩ := hg.att
      rw [← hy]; exact hl1
    have hnear : ∀ y, dist y c < ρ + η → f (y - e) ≤ s₀ → dist y e ≤ ζ / 8 := by
      intro y hy hys
      have h1 := h.dist_sq y
      have h2 : dist y c ^ 2 ≤ (ρ + η) ^ 2 := pow_le_pow_left₀ dist_nonneg hy.le 2
      have h3 : 2 * ρ * f (y - e) ≤ 2 * ρ * s₀ := mul_le_mul_of_nonneg_left hys (by linarith)
      have h4 : dist y e ^ 2 ≤ (ζ / 8) ^ 2 := by nlinarith
      exact le_of_sq_le_sq h4 (by positivity)
    have hoe := hnear o (hK o hoS) (by linarith)
    have hprog := hg.prog (by linarith) f (s₀ / 2) (by positivity) fun y hy hd => by
      have h1 : s₀ < f (y - e) := by
        by_contra hcon
        have h2 := hnear y (hK y hy) (not_lt.1 hcon)
        have h3 := dist_triangle_right o y e
        linarith
      rw [show y - o = (y - e) - (o - e) by abel, map_sub]
      linarith
    have hfv : 0 ≤ s₀ / 2 / (8 * k) := by positivity
    have hmτ : m ≤ τ ∨ τ • v = v := by
      rcases hstop with h1 | h1
      · right
        rw [hτ] at h1
        exact add_left_cancel h1
      · left
        have h2 : dist o (o + τ • v) = τ * ‖v‖ := by
          rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg hτ0]
        rw [hτ, h2] at h1
        have h3 : ‖v‖ ≤ 1 := hg.short.trans (by rw [div_le_one h8]; linarith)
        have h4 : τ * ‖v‖ ≤ τ * 1 := mul_le_mul_of_nonneg_left h3 hτ0
        exact (min_le_right _ _).trans (by linarith)
    have hb1 : b ≤ τ * f v := by
      rcases hmτ with h1 | h1
      · exact mul_le_mul h1 hprog hfv hτ0
      · rw [← smul_eq_mul, ← map_smul, h1]
        calc b ≤ 1 * (s₀ / 2 / (8 * k)) := mul_le_mul_of_nonneg_right hm1 hfv
          _ ≤ f v := by rw [one_mul]; exact hprog
    linarith

/-- The robot is **away** from `e` for ever, with the end of its move. -/
def Away (r : KRun N k δ) (e : P) (f : P →ₗ[ℝ] ℝ) (i : Fin N) : Prop :=
  ∃ s > 0, ∃ T, ∀ t ≥ T, s ≤ f (r.x t i - e) ∧ s ≤ f (r.γ t i - e)

/-- **A robot whose every late *Look* sees far, or finds it deep, gets away from `e`.** -/
theorem away_of_looks (h : r.Cap c e ρ f) (hk : 1 ≤ k) (hδ : 0 < δ) {ζ : ℝ} (hζ : 0 < ζ)
    {i : Fin N} {T₀ : ℕ} (hlook : ∀ t ≥ T₀, r.looker t = some i →
      (∃ j, dist (r.x t i) (r.x t j) ≤ 1 ∧ ζ ≤ dist (r.x t i) (r.x t j)) ∨
        ζ ≤ f (r.x t i - e)) : Away r e f i := by
  obtain ⟨s, hs, T, hT⟩ := h.deep hk hδ hζ
  obtain ⟨a, ha, hla, b, hab, hib⟩ := r.fair i (max T₀ T)
  have hγ : ∀ t ≥ a + 1, s ≤ f (r.γ t i - e) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      exact hT a ((le_max_right _ _).trans ha) i hla (hlook a ((le_max_left _ _).trans ha) hla)
    | succ t ht ih =>
      by_cases hl : r.looker t = some i
      · have h1 : max T₀ T ≤ t := by omega
        exact hT t ((le_max_right _ _).trans h1) i hl (hlook t ((le_max_left _ _).trans h1) hl)
      · rw [(r.step_of_ne hl).1]; exact ih
  have hconv : Convex ℝ {y : P | s ≤ f (y - e)} := by
    have h1 : {y : P | s ≤ f (y - e)} = {y : P | s + f e ≤ f y} := by
      refine Set.ext fun y => ?_
      change s ≤ f (y - e) ↔ s + f e ≤ f y
      rw [map_sub]
      constructor <;> intro h <;> linarith
    rw [h1]; exact convex_halfSpace_ge f.isLinear _
  refine ⟨s, hs, b, fun t ht => ⟨?_, hγ t (by omega)⟩⟩
  induction t, ht using Nat.le_induction with
  | base => rw [← r.idle_γ b i hib]; exact hγ b hab
  | succ t ht ih =>
    by_cases hl : r.looker t = some i
    · rw [r.look_x t i hl]; exact ih
    · exact hconv.segment_subset ih (hγ t (by omega)) (r.step_of_ne hl).2

/-- **Being away is contagious** ([Kirkpatrick2024Separating] Lemma 7, p. 28). -/
theorem Away.strong (h : r.Cap c e ρ f) (hk : 1 ≤ k) (hδ : 0 < δ) {i j : Fin N}
    (hi : Away r e f i) (hs : r.Strong i j) : Away r e f j := by
  obtain ⟨s, hs0, T, hT⟩ := hi
  obtain ⟨T', hT'⟩ := hs
  refine h.away_of_looks hk hδ (ζ := s / 2) (by linarith) (T₀ := max T T') fun t ht _ => ?_
  have h1 := (hT t ((le_max_left _ _).trans ht)).1
  have h2 := hT' t ((le_max_right _ _).trans ht)
  rcases le_or_gt (s / 2) (f (r.x t j - e)) with h3 | h3
  · exact Or.inr h3
  · refine Or.inl ⟨i, by rw [dist_comm]; exact h2, ?_⟩
    have h4 := h.lip (r.x t i - r.x t j)
    rw [← dist_eq_norm, dist_comm, show r.x t i - r.x t j = (r.x t i - e) - (r.x t j - e) by abel,
      map_sub] at h4
    linarith

/-- **Some robot always sees far** ([Kirkpatrick2024Separating] pp. 28-29, the two cases): either
all robots are strong neighbours, and then a robot that saw only near robots would make the hull
too small; or a robot has two strong neighbours that are not strong neighbours of each other. -/
theorem exists_seed (h : r.Cap c e ρ f) (hk : 1 ≤ k) (hN : 0 < N)
    (hconn : ∀ i j, Relation.ReflTransGen r.Strong i j) :
    ∃ ζ > 0, ∃ i T, ∀ t ≥ T, ∃ j, dist (r.x t i) (r.x t j) ≤ 1 ∧
      ζ ≤ dist (r.x t i) (r.x t j) := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hρ := h.pos
  have hsymm : ∀ i j, r.Strong i j → r.Strong j i := fun i j ⟨T, hT⟩ =>
    ⟨T, fun t ht => by rw [dist_comm]; exact hT t ht⟩
  by_cases hall : ∀ i j, r.Strong i j
  · choose T₁ hT₁ using hall
    obtain ⟨T₂, hT₂⟩ := h.ball (η := ρ / 2) (by linarith)
    choose a ha hla b hab hib using fun i => r.fair i T₂
    let i₀ : Fin N := ⟨0, hN⟩
    let T := max (Finset.univ.sup b) (Finset.univ.sup (T₁ i₀))
    -- the moves planned late are short
    have hshort : ∀ i, ∀ t ≥ b i, dist (r.γ t i) (r.x t i) ≤ 3 * ρ / 8 := by
      intro i t ht
      induction t, ht using Nat.le_induction with
      | base => rw [r.idle_γ _ _ (hib i), dist_self]; positivity
      | succ t ht ih =>
        by_cases hl : r.looker t = some i
        · have htT : t ≥ T₂ := by have := ha i; have := hab i; omega
          obtain ⟨R, v, hg, hseg, -⟩ := r.look t i hl
          have hR : R ≤ 3 * ρ := by
            obtain ⟨y, hy, he⟩ := hg.att
            rw [← he]
            have h1 := hT₂ t htT _ (r.x_mem t i)
            have h2 := hT₂ t htT y (r.seen_sub t i hy)
            have h3 := dist_triangle_right (r.x t i) y c
            linarith
          rw [r.look_x t i hl]
          rw [segment_eq_image'] at hseg
          obtain ⟨τ, ⟨h0, h1⟩, he⟩ := hseg
          have he : r.γ (t + 1) i = r.x t i + τ • v := by rw [← he]; simp
          rw [he, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
          have h2 := hg.short
          rw [le_div_iff₀ (by linarith)] at h2
          have h3 := norm_nonneg v
          have h4 : ‖v‖ * 8 ≤ ‖v‖ * (8 * k) := mul_le_mul_of_nonneg_left (by linarith) h3
          have h5 : τ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right h1 h3
          linarith
        · obtain ⟨h1, h2⟩ := r.step_of_ne hl
          rw [h1]
          exact (dist_le_of_segment h2 (right_mem_segment ℝ _ _)).trans ih
    refine ⟨ρ / 16, by positivity, i₀, T, fun t ht => ?_⟩
    have ht1 : ∀ j, dist (r.x t i₀) (r.x t j) ≤ 1 := fun j =>
      hT₁ i₀ j t (((Finset.le_sup (f := T₁ i₀) (Finset.mem_univ j)).trans
        (le_max_right _ _)).trans ht)
    have ht2 : ∀ j, t ≥ b j := fun j =>
      ((Finset.le_sup (f := b) (Finset.mem_univ j)).trans (le_max_left _ _)).trans ht
    by_contra hcon
    have hnear : ∀ j, dist (r.x t i₀) (r.x t j) < ρ / 16 := fun j => by
      by_contra h1
      exact hcon ⟨j, ht1 j, not_lt.1 h1⟩
    have hsub : r.K t ⊆ Metric.closedBall (r.x t i₀) (7 * ρ / 16) := by
      refine convexHull_min ?_ (convex_closedBall _ _)
      rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · rw [Metric.mem_closedBall, dist_comm]; linarith [hnear j]
      · rw [Metric.mem_closedBall]
        have h1 := dist_triangle_right (r.γ t j) (r.x t i₀) (r.x t j)
        linarith [hnear j, hshort j t (ht2 j)]
    have h1 := Metric.mem_closedBall.1 (hsub (Set.mem_iInter.1 h.emem t))
    have h2 := Metric.mem_closedBall.1 (hsub (Set.mem_iInter.1 h.cmem t))
    have h3 := dist_triangle_right e c (r.x t i₀)
    rw [h.de] at h3
    linarith
  · have hex : ∃ i j l, r.Strong i j ∧ r.Strong i l ∧ ¬ r.Strong j l := by
      by_contra hcon
      apply hall
      intro i j
      have h1 : ∀ l, Relation.ReflTransGen r.Strong i l → r.Strong i l := by
        intro l hl
        induction hl with
        | refl => exact ⟨0, fun t _ => by rw [dist_self]; exact zero_le_one⟩
        | tail _ hs ih =>
          by_contra hns
          exact hcon ⟨_, _, _, hsymm _ _ ih, hs, hns⟩
      exact h1 j (hconn i j)
    obtain ⟨i, j, l, ⟨T₁, h1⟩, ⟨T₂, h2⟩, h3⟩ := hex
    refine ⟨1 / 4, by norm_num, i, max T₁ T₂, fun t ht => ?_⟩
    have h4 := r.far_of_not_strong hk h3 t
    have h5 := dist_triangle_left (r.x t j) (r.x t l) (r.x t i)
    rcases le_or_gt (1 / 4) (dist (r.x t i) (r.x t j)) with h6 | h6
    · exact ⟨j, h1 t ((le_max_left _ _).trans ht), h6⟩
    · exact ⟨l, h2 t ((le_max_right _ _).trans ht), by linarith⟩

/-- **There is no such cap**: all robots get away from `e`, so `e` leaves the hull. -/
theorem false (h : r.Cap c e ρ f) (hk : 1 ≤ k) (hδ : 0 < δ) (hN : 0 < N)
    (hconn : ∀ i j, Relation.ReflTransGen r.Strong i j) : False := by
  obtain ⟨ζ, hζ, i₀, T₀, hT₀⟩ := h.exists_seed hk hN hconn
  have h0 : Away r e f i₀ := h.away_of_looks hk hδ hζ (T₀ := T₀) fun t ht _ => Or.inl (hT₀ t ht)
  have hall : ∀ i, Away r e f i := by
    intro i
    induction hconn i₀ i with
    | refl => exact h0
    | tail _ hs ih => exact Away.strong h hk hδ ih hs
  choose s hs T hT using hall
  let t := Finset.univ.sup T
  have ht : ∀ i, t ≥ T i := fun i => Finset.le_sup (f := T) (Finset.mem_univ i)
  have hsub : r.K t ⊆ {y : P | f e < f y} := by
    refine convexHull_min ?_ (convex_halfSpace_gt f.isLinear _)
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · have h1 := (hT i t (ht i)).1
      rw [map_sub] at h1
      change f e < _
      linarith [hs i]
    · have h1 := (hT i t (ht i)).2
      rw [map_sub] at h1
      change f e < _
      linarith [hs i]
  exact lt_irrefl (f e) (hsub (Set.mem_iInter.1 h.emem t))

end Cap

/-- **Convergence of the runs in global coordinates** ([Kirkpatrick2024Separating] Sect. 5,
pp. 26-29): from a start whose visibility graph is connected, the robots converge to a point. -/
theorem converges (r : KRun N k δ) (hk : 1 ≤ k) (hδ : 0 < δ) (hN : 0 < N)
    (hconn : ∀ i j, Relation.ReflTransGen
      (fun i j => dist (r.x 0 i) (r.x 0 j) ≤ 1) i j) : Specs.Converges r.x := by
  have hstrong : ∀ i j, Relation.ReflTransGen r.Strong i j := fun i j =>
    Relation.ReflTransGen.mono (r := fun i j => dist (r.x 0 i) (r.x 0 j) ≤ 1)
      (p := r.Strong) (fun a b hab => by
      by_cases h : a = b
      · subst h; exact ⟨0, fun t _ => by rw [dist_self]; exact zero_le_one⟩
      · exact ⟨0, (r.inv_zero hab).visible hk h⟩) i j (hconn i j)
  obtain ⟨c, hc⟩ := r.Kinf_nonempty hN
  obtain ⟨e, he, hmax⟩ := r.Kinf_compact.exists_isMaxOn ⟨c, hc⟩
    (f := fun y => dist y c) (by fun_prop)
  have hzero : dist e c = 0 := by
    by_contra hne
    have hpos : 0 < dist e c := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
    let f : P →ₗ[ℝ] ℝ := (dist e c)⁻¹ • (innerₗ P (c - e))
    have hcap : r.Cap c e (dist e c) f := by
      refine ⟨hpos, hc, he, rfl, fun y hy => hmax hy, fun y => ?_⟩
      change dist e c * ((dist e c)⁻¹ * ⟪c - e, y⟫) = _
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, real_inner_comm]
    exact hcap.false hk hδ hN hstrong
  refine ⟨c, fun ε hε => ?_⟩
  obtain ⟨T, hT⟩ := r.exists_K_subset (U := Metric.ball c ε) Metric.isOpen_ball fun y hy => by
    have h1 : dist y c ≤ dist e c := hmax hy
    rw [Metric.mem_ball]; linarith
  exact ⟨T, fun t ht i => hT (r.K_anti ht (r.x_mem t i))⟩

end KRun

end

end MobilityMatters.Survey.Convergence.LimitedAsyncKirkpatrick

namespace MobilityMatters.Survey.Convergence.LimitedAsyncKirkpatrick

open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.Assumptions
open MobilityMatters.Survey.Convergence.LimitedAsyncModel

noncomputable section

/-! ## Event runs as runs in global coordinates -/

section Bridge

variable {n : ℕ} {axes : PlaneAxes} {alg : PlaneAlgo axes n}

/-- The state type of the event runs. -/
abbrev St (alg : PlaneAlgo axes k) :=
  EState (PlaneAlgo.system axes alg) (planeState axes.memory)

/-- The **destination** of robot `i` in a state: its position when it waits, the point where its
*Move* will end when it holds a snapshot, and its target while it moves. -/
def destS (s : St alg) (i : Fin n) : P :=
  match s.phase i with
  | .idle => (s.conf i).1.1
  | .looked a cf => (PlaneAlgo.system axes alg).move a cf i
      ((PlaneAlgo.algorithm axes alg).compute (s.conf i).2
        ((PlaneAlgo.system axes alg).look a cf i)).2.2
  | .moving y => y

/-- The position of robot `i` in a state. -/
def posS (s : St alg) (i : Fin n) : P := (s.conf i).1.1

/-- The destination of a robot depends on its phase and its own configuration only. -/
theorem destS_congr {s s' : St alg} {i : Fin n} (h1 : s.phase i = s'.phase i)
    (h2 : s.conf i = s'.conf i) : destS s i = destS s' i := by
  unfold destS; rw [h1, h2]

/-- The robot that looks at time `t` (a *Look* of a waiting robot). -/
def lookerOf (r : PlaneEventRun axes alg) (t : ℕ) : Option (Fin n) :=
  match r.ev t with
  | .look i => match (r.state t).phase i with
    | .idle => some i
    | _ => none
  | _ => none

/-- A *Look* of a robot that does not wait changes nothing. -/
theorem run_look_ne (s : St alg) (adv : (PlaneAlgo.system axes alg).Adv) {j : Fin n}
    (hj : s.phase j ≠ .idle) :
    s.run (PlaneAlgo.algorithm axes alg) (planePaths axes alg) adv (.look j) = s := by
  simp only [EState.run]

/-- **An event other than the *Look* of a waiting robot** keeps every destination and moves every
robot along the segment to its destination. -/
theorem run_nonlook (s : St alg) (adv : (PlaneAlgo.system axes alg).Adv) (e : Ev n P)
    (he : ∀ i, e = .look i → s.phase i ≠ .idle) :
    (∀ i, destS (s.run (PlaneAlgo.algorithm axes alg) (planePaths axes alg) adv e) i =
        destS s i) ∧
      ∀ i, posS (s.run (PlaneAlgo.algorithm axes alg) (planePaths axes alg) adv e) i ∈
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
      by_cases hon : (planePaths axes alg).on (s.conf j).1.1 y q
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
theorem lookerOf_some {r : PlaneEventRun axes alg} {t : ℕ} {i : Fin n}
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
theorem lookerOf_none {r : PlaneEventRun axes alg} {t : ℕ}
    (h : lookerOf r t = none) : ∀ i, r.ev t = .look i → (r.state t).phase i ≠ .idle := by
  intro i hev hph
  unfold lookerOf at h
  rw [hev] at h
  simp only [hph] at h
  cases h

/-- A *Look* of a waiting robot is a `looker` step. -/
theorem lookerOf_of_looks {r : PlaneEventRun axes alg} {t : ℕ} {i : Fin n}
    (h : r.Looks t i) : lookerOf r t = some i := by
  unfold lookerOf
  rw [h.1]
  simp only [h.2]

/-- The *Look* of a waiting robot `i`: positions stay, the other destinations stay, robot `i`
waited, and its destination is the end of the *Move* computed from the snapshot. -/
theorem run_look (s : St alg) (adv : (PlaneAlgo.system axes alg).Adv) {i : Fin n}
    (hi : s.phase i = .idle) :
    let s' := s.run (PlaneAlgo.algorithm axes alg) (planePaths axes alg) adv (.look i)
    (∀ j, posS s' j = posS s j) ∧ destS s i = posS s i ∧ (∀ j, j ≠ i → destS s' j = destS s j) ∧
      destS s' i = (PlaneAlgo.system axes alg).move adv s.seen i
        ((PlaneAlgo.algorithm axes alg).compute (s.conf i).2
          ((PlaneAlgo.system axes alg).look adv s.seen i)).2.2 := by
  intro s'
  have hs' : s' = { s with phase := Function.update s.phase i (.looked adv s.seen) } := by
    show s.run _ _ adv (.look i) = _
    simp only [EState.run, hi]
  refine ⟨fun j => by rw [hs']; rfl, by unfold destS; simp only [hi]; try rfl, fun j hj => ?_, ?_⟩
  · rw [hs']; exact destS_congr (Function.update_of_ne hj _ _) rfl
  · rw [hs']; unfold destS; simp only [Function.update_self]; try rfl

end Bridge

section Program

/-- **The move of the algorithm** of a robot at `o` that sees the points `S`: a planned move
(`Good`), which exists for every finite view that contains the robot (`exists_good`). -/
def planned (k : ℕ) (S : Set P) (o : P) : P := by
  classical
  exact if h : ∃ v R, Good k S o R v then h.choose else 0

/-- The move is a planned move. -/
theorem planned_good {k : ℕ} (hk : 1 ≤ k) {S : Set P} (hS : S.Finite) {o : P} (ho : o ∈ S) :
    ∃ R, Good k S o R (planned k S o) := by
  obtain ⟨R, v, h⟩ := exists_good hk hS ho
  have hex : ∃ v R, Good k S o R v := ⟨v, R, h⟩
  unfold planned
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- **The algorithm of [Kirkpatrick2024Separating]** (Sect. 3.2 and 5) for the bound `k`, as a
team-free program: add the planned move to the own position, all in the robot's own frame.  It
reads neither the visibility radius nor `δ`, and it has no state and no light. -/
def kirkpatrickAlgo (k : ℕ) : (model k).Algo where
  c := 1
  init := idleState (axesAt k 1).memory
  initLight := idleLight (axesAt k 1).memory
  compute := fun _ v => (idleState (axesAt k 1).memory, idleLight (axesAt k 1).memory,
    (show View .none from v).own +
      planned k (show Finset P from (show View .none from v).seen : Set P)
        (show View .none from v).own)

variable {k n : ℕ} {δ : ℝ} {F : Multiset P}

/-- The algorithm for `n` robots in the model with the stopping distance `δ`. -/
abbrev kAlg (k n : ℕ) (δ : ℝ) (F : Multiset P) : PlaneAlgo (axesAt k δ) n :=
  ((withStop (kirkpatrickAlgo k) δ).run n).at F

/-- The linear part of the map from local to global coordinates. -/
def frameLin (F : Frame) : P →ₗ[ℝ] P where
  toFun u := F.toGlobal u - F.toGlobal 0
  map_add' u v := by
    apply WithLp.ofLp_injective
    simp only [Frame.toGlobal, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_zero,
      Matrix.mulVec_add, Matrix.mulVec_zero, smul_add, smul_zero]
    abel
  map_smul' a u := by
    apply WithLp.ofLp_injective
    simp only [Frame.toGlobal, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_zero,
      WithLp.ofLp_smul, Matrix.mulVec_smul, Matrix.mulVec_zero, smul_zero, RingHom.id_apply]
    rw [smul_comm]
    simp

/-- A frame is an affine map with the linear part `frameLin`. -/
theorem toGlobal_sub (F : Frame) (u w : P) :
    F.toGlobal u - F.toGlobal w = frameLin F (u - w) := by
  rw [map_sub]
  change _ = (F.toGlobal u - F.toGlobal 0) - (F.toGlobal w - F.toGlobal 0)
  abel

/-- The linear part scales every length by the inverse of the unit. -/
theorem norm_frameLin (F : Frame) (u : P) : ‖frameLin F u‖ = F.scale⁻¹ * ‖u‖ := by
  have h := MobilityMatters.Survey.PatternFormation.Shared.frame_dist_toLocal F
    (F.toGlobal u) (F.toGlobal 0)
  rw [F.toLocal_toGlobal, F.toLocal_toGlobal, dist_zero_right] at h
  change ‖F.toGlobal u - F.toGlobal 0‖ = _
  rw [h, ← dist_eq_norm, ← mul_assoc, inv_mul_cancel₀ F.scale_pos.ne', one_mul]

/-- What a robot sees under visibility `1`, in its own frame. -/
theorem mem_visible {Fr : Frame} {c : Config n} {i : Fin n} {u : P} :
    u ∈ visiblePositions (.limited 1) Fr c i ↔
      u = Fr.toLocal (c i) ∨ ∃ j, (j ≠ i ∧ dist (c i) (c j) ≤ 1) ∧ Fr.toLocal (c j) = u := by
  unfold visiblePositions visibleRobots
  rw [Multiset.mem_cons, Multiset.mem_map]
  simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- The positions that a robot sees under visibility `1`, written in global coordinates. -/
theorem image_seen (Fr : Frame) (c : Config n) (i : Fin n) :
    Fr.toGlobal '' {y | y ∈ visiblePositions (.limited 1) Fr c i} = seenSet c i := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases mem_visible.1 hu with rfl | ⟨j, hj, rfl⟩
    · exact ⟨i, by rw [dist_self]; exact zero_le_one, Fr.toGlobal_toLocal _⟩
    · exact ⟨j, hj.2, Fr.toGlobal_toLocal _⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨Fr.toLocal (c j), mem_visible.2 ?_, Fr.toGlobal_toLocal _⟩
    by_cases hij : j = i
    · subst hij; exact Or.inl rfl
    · exact Or.inr ⟨j, ⟨hij, hj⟩, rfl⟩

/-- **The *Move* computed from a snapshot**, in global coordinates: the robot heads for its position
plus a planned move and stops where the adversary's `stopPoint` says. -/
theorem move_kirkpatrick (hk : 1 ≤ k) (adv : PlaneAdv n) (cf : Fin n → P × Unit) (i : Fin n)
    (st : planeState (axesAt k δ).memory) :
    ∃ R v, Good k (seenSet (fun j => (cf j).1) i) (cf i).1 R v ∧
      (PlaneAlgo.system (axesAt k δ) (kAlg k n δ F)).move adv cf i
        ((PlaneAlgo.algorithm (axesAt k δ) (kAlg k n δ F)).compute st
          ((PlaneAlgo.system (axesAt k δ) (kAlg k n δ F)).look adv cf i)).2.2 =
      stopPoint (cf i).1 ((cf i).1 + v) (adv.travel i) δ := by
  set Fr := adv.frames i with hFr
  let S : Set P := (MobilityMatters.Common.Multiplicity.observe .none
    (visiblePositions (.limited 1) Fr (fun j => (cf j).1) i) : Finset P)
  have hS : S = {y | y ∈ visiblePositions (.limited 1) Fr (fun j => (cf j).1) i} := by
    ext y; exact MobilityMatters.Common.Multiplicity.observe_none_mem _ _
  have ho : Fr.toLocal (cf i).1 ∈ S := by
    rw [hS]; exact (mem_visible (c := fun j => (cf j).1)).2 (Or.inl rfl)
  obtain ⟨R, hR⟩ := planned_good hk (S := S) (Finset.finite_toSet _) ho
  have hm := hR.map (inv_pos.2 Fr.scale_pos) (frameLin Fr) (norm_frameLin Fr) Fr.toGlobal
    (toGlobal_sub Fr)
  rw [Fr.toGlobal_toLocal, hS, image_seen] at hm
  refine ⟨_, _, hm, ?_⟩
  change stopPoint (cf i).1 (Fr.toGlobal (Fr.toLocal (cf i).1 +
    planned k S (Fr.toLocal (cf i).1))) (adv.travel i) δ = _
  congr 1
  have h := toGlobal_sub Fr (Fr.toLocal (cf i).1 + planned k S (Fr.toLocal (cf i).1))
    (Fr.toLocal (cf i).1)
  rw [add_sub_cancel_left, Fr.toGlobal_toLocal, sub_eq_iff_eq_add'] at h
  rw [h, hS]

/-- **The global run of an admitted event run of the algorithm.** -/
def toKRun (hk : 1 ≤ k) (r : PlaneEventRun (axesAt k δ) (kAlg k n δ F)) (hfair : r.Fair)
    (hbound : r.KBounded k) : KRun n k δ where
  x t i := posS (r.state t) i
  γ t i := destS (r.state t) i
  looker := lookerOf r
  idle t i := (r.state t).phase i = .idle
  init i := rfl
  idle_γ t i h := by unfold destS; simp only [h]; try rfl
  look_idle t i h := (lookerOf_some h).2
  look_busy t i h := by
    obtain ⟨hev, hph⟩ := lookerOf_some h
    change ¬ ((r.state t).run _ _ (r.adv t) (r.ev t)).phase i = _
    rw [hev]
    simp only [EState.run, hph, Function.update_self]
    exact fun h => by cases h
  busy t i h := by
    by_contra hcon
    rw [not_or, not_not] at hcon
    exact h (ERun.phase_idle_succ r hcon.1 fun hev =>
      hcon.2 (lookerOf_of_looks ⟨hev, hcon.1⟩))
  look_x t i h := by
    funext j
    obtain ⟨hev, hph⟩ := lookerOf_some h
    change posS ((r.state t).run _ _ (r.adv t) (r.ev t)) j = _
    rw [hev]
    exact (run_look (r.state t) (r.adv t) hph).1 j
  look_other t i j h hj := by
    obtain ⟨hev, hph⟩ := lookerOf_some h
    change destS ((r.state t).run _ _ (r.adv t) (r.ev t)) j = _
    rw [hev]
    exact (run_look (r.state t) (r.adv t) hph).2.2.1 j hj
  look t i h := by
    obtain ⟨hev, hph⟩ := lookerOf_some h
    obtain ⟨R, v, hg, hm⟩ := move_kirkpatrick (F := F) (δ := δ) hk (r.adv t) (r.state t).seen i
      ((r.state t).conf i).2
    have hd : destS (r.state (t + 1)) i =
        stopPoint (posS (r.state t) i) (posS (r.state t) i + v)
          ((show PlaneAdv n from r.adv t).travel i) δ := by
      change destS ((r.state t).run _ _ (r.adv t) (r.ev t)) i = _
      rw [hev, (run_look (r.state t) (r.adv t) hph).2.2.2]
      exact hm
    refine ⟨R, v, hg, ?_, ?_⟩
    · rw [hd]; exact stopPoint_mem_segment _ _ _ _
    · rw [hd]; exact stopPoint_reaches_or_far _ _ _ _
  move_γ t h := by
    funext i
    exact (run_nonlook (r.state t) (r.adv t) (r.ev t) (lookerOf_none h)).1 i
  move_seg t h i := (run_nonlook (r.state t) (r.adv t) (r.ev t) (lookerOf_none h)).2 i
  bound i j a b hij ha hab hph := by
    classical
    have h := hbound i j a b hij ⟨⟨(lookerOf_some ha).1, (lookerOf_some ha).2⟩, hab, hph⟩
    refine le_trans (Finset.card_le_card fun s hs => ?_) h
    rw [Finset.mem_filter, Finset.mem_Ico] at hs
    rw [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨by omega, lookerOf_some hs.2⟩
  fair i T := by
    obtain ⟨a, b, hTa, hab, hla, hcb⟩ := ERun.cycle_of_fair r hfair i T
    exact ⟨a, hTa, lookerOf_of_looks hla, b + 1, by omega,
      ERun.phase_idle_of_completes r hcb⟩

end Program

/-! ## The row -/

/-- A connected visibility graph links any two robots by steps of length at most `1`. -/
theorem reach_of_connected {n : ℕ} {c : Config n}
    (h : (Survey.Scattering.visibilityGraph 1 c).Connected) (i j : Fin n) :
    Relation.ReflTransGen (fun i j => dist (c i) (c j) ≤ 1) i j := by
  obtain ⟨p⟩ := h.preconnected i j
  induction p with
  | nil => exact .refl
  | cons hadj _ ih =>
    refine .head ?_ ih
    obtain ⟨-, h1 | h1⟩ := hadj
    · exact h1
    · rw [dist_comm]; exact h1

/-- **The algorithm solves every instance of the model**: for every `k ≥ 1`, every team, every
connected start and every stopping distance `δ > 0`, the robots converge to one point in every
admitted k-ASYNC event run. -/
theorem kirkpatrick_solves {k : ℕ} (hk : 1 ≤ k) (w : (model k).World) :
    (model k).Solves (kirkpatrickAlgo k) w := by
  obtain ⟨⟨δ, hδ⟩, w⟩ := w
  change (compose (axesAt k δ) goal_limited_async (partsAt k δ)).Solves
    (uniformRun (axesAt k δ) goal_limited_async
      ((partsAt k δ).readings (axesAt k δ) goal_limited_async)
      ((partsAt k δ).admitsIdle (axesAt k δ) goal_limited_async rfl)
      (runAt (kirkpatrickAlgo k) δ) () w.1.1) w
  have hrun : ∀ n (hn : TeamOk goal_limited_async.team n),
      uniformRun (axesAt k δ) goal_limited_async
        ((partsAt k δ).readings (axesAt k δ) goal_limited_async)
        ((partsAt k δ).admitsIdle (axesAt k δ) goal_limited_async rfl)
        (runAt (kirkpatrickAlgo k) δ) () n =
      ⟨n, (runAt (kirkpatrickAlgo k) δ).1.run n, (runAt (kirkpatrickAlgo k) δ).2 n hn⟩ := by
    intro n hn
    classical
    unfold uniformRun
    exact @dite_eq_left _ (Classical.propDecidable _) hn _ _ _
  rw [hrun _ w.2.1]
  refine ⟨rfl, ?_⟩
  have hev : ((partsAt k δ).readings (axesAt k δ) goal_limited_async).events := ⟨rfl, rfl⟩
  simp only [hev, ite_true]
  rintro h r d hadm
  change Specs.Converges r.posAt
  have hN : 0 < w.1.1 := teamOk_pos w.2.1
  obtain ⟨⟨hc₀, -, ⟨hfin, hcard⟩, hcycle, -⟩, hkb⟩ :=
    (Model.Scheduler.KAsync.eventAdmitted_iff rfl).1 hadm
  have hempty : d.crashed = ∅ := (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hcard)
  have hfair : r.Fair := fun i T => hcycle i (by rw [hempty]; exact Set.notMem_empty i)
    (PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) r i) T
  have hbound := PlaneEventRun.kBounded_of_kBoundedOn hempty hkb
  refine (toKRun hk r hfair hbound).converges hk hδ hN fun i j => ?_
  have hstart : (toKRun hk r hfair hbound).x 0 = w.1.2.start := by
    funext l
    change (r.c₀ l).1.1 = _
    rw [hc₀]
    rfl
  rw [hstart]
  exact reach_of_connected w.2.2.2 i j

/-- **The survey's row `kirkpatrickRow`** ([Kirkpatrick2024Separating] pp. 5-6 and p. 29): for every
`k ≥ 1`, one program with `0` colours solves every instance of `model k`. -/
theorem kirkpatrickRow_proved : kirkpatrickRow := fun k hk =>
  ⟨kirkpatrickAlgo k, trivial, fun _ => le_of_eq (colours_eq_zero k _), trivial, trivial,
    ⟨togetherWorld k 2 le_rfl ⟨1, one_pos⟩, admits_all _ _⟩, fun w _ => kirkpatrick_solves hk w⟩

end

end MobilityMatters.Survey.Convergence.LimitedAsyncKirkpatrick
