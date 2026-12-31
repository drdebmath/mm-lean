module

public import MobilityMatters.Formalization.Bound.Evacuation.DiskSearchByzantine
public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.Evacuation.Lemmas.Shared.Helpers20
public import MobilityMatters.Techniques.Geometry.ArcWalk
public import MobilityMatters.Techniques.Search.DiskFaultFamily
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Search of the disk with one Byzantine robot in time `1 + 4π/k`

The variant `evacuation/disk_search_byzantine`: `k ≥ 3` wireless robots start at the centre of
the unit disk, one of them may lie, and the exit is on the boundary.  The goal is the certified
search of [Georgiou2023OptimalCircle] §1.1.4, p. 2: a reliable robot visits the exit and the
transcript of the messages determines its location.

| source | Lean name | status |
|---|---|---|
| [Georgiou2023OptimalCircle] Theorem 3, p. 3 (Lemmas 1-3, pp. 4-6), `k ≥ 3` | `Georgiou2023OptimalCircle_disk_search_byzantine_0` | PROVED (in the generated model, deviations below) |
| Theorem 3 with Corollary 1, p. 3 (the optimal time) | `optimal_time_disk_search_byzantine` | PROVED (in the generated model, deviations below) |
| Corollary 1, p. 3 (the lower bound), `k ≥ 2` | `DiskFaultLower.lb_Georgiou2023OptimalCircle_disk_search_byzantine_0` | PROVED (in the generated model; moved here by hub task 6420) |
| the claim in the proof of Lemma 3, p. 6: two more robots check the announcement | `react_checks` | PROVED |
| the same claim: every point is searched by a robot other than the announcing one | `react_covers` | PROVED |
| the recursion (1), p. 5, and the time of robot `1`, p. 6 | `rest`, `sweep_ok`, `verify_ok` | PROVED |
| Theorem 3 at `k = 2` (`S(2) = 1 + 2π`, pp. 3-4) | - | NOT STATED (no outside observer can be convinced at `k = 2`; ruling of #222 and #373) |

**The algorithm** (`strategy`).  Let `θ = 2π/k`.  Robot `i` walks to the angle `iθ` and searches
two sectors counter-clockwise (`base`).  Only the first announcement made before `1 + θ`, by a
robot at the point it announces, changes the walks (`First`, `react`).  Say it is made by robot
`0` at the arc `t`.  If `t < 2θ - 2 sin θ`, robot `2` walks to the announced point.  Otherwise
robot `1` leaves its sector at the arc `θ - x₁` and walks there, and robot `r = 2, …, k-2` leaves
its sector at `θ - x_r`, returns to its starting point and sweeps clockwise the arc `x_{r-1}`.  The
last robot keeps on.  One definition serves every `k ≥ 3`; for `k = 3` the threshold is `0`.

**The time.**  The arcs `x_r` are capped at `θ` (`rest`), which only shortens the sweeps.  For
`k ≥ 9` they double down the chain and reach `θ/2` (`half_le_rest`).  For `k = 4, …, 8` the
inequality is checked with rational Taylor bounds; the margin at `k = 5` is about `4·10⁻⁴`.

**The certification** (`run_certifies`).  Two instances with the same messages have the same walks
(`run_causal`).  If their exits differ, a robot reliable in both visits neither exit.  After an
announcement `react_checks` and `react_covers` give such a robot.  Without one, both exits lie in
one sector, whose robot is reliable in one of the instances and would have announced.

**Deviations of the model** (`Models/DiskSearchByzantine.lean`).  A liar follows the walk of the
algorithm and lies only in its messages, while the paper lets it change its trajectory (§1.1.3,
p. 2): the upper bound is against this weaker adversary (engine finding SE-fault-motion).  The
fault budget is `f = 1`.

The lower bound `1 + 4π/k`, for `k ≥ 2`, is
`DiskFaultLower.lb_Georgiou2023OptimalCircle_disk_search_byzantine_0`: a silent robot forces every
point of the circle to be visited twice.
-/

/-! ## The lower bound -/

namespace MobilityMatters.Survey.EvacuationRows.DiskFaultLower

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation

/-- **`disk_search_byzantine`: every solving algorithm of a team `k ≥ 2` has deadline at least `1 + 4π/k`.** -/
theorem search_byzantine_deadline (A : Models.model_disk_search_byzantine.Algo)
    (hsol : ∀ w, Models.model_disk_search_byzantine.admits A w → Models.model_disk_search_byzantine.Solves A w) (hk : 2 ≤ A.1.k) :
    1 + 4 * Real.pi / A.1.k ≤ A.1.T := by
  refine fault_lower hk (family_of (P := Models.parts_disk_search_byzantine) rfl rfl rfl rfl (Or.inr rfl) rfl rfl
    (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩)
    (fun _ _ h => nomatch h) A.1 A.2
    (by omega) ?_)
  intro p hp a
  have hS : ∃ (i : Fin A.1.k) (t : ℝ), i.val ∉ (fInst A.1.k p a.val).faulty ∧ 0 ≤ t ∧
      t ≤ A.1.T ∧ A.1.γ (fInst A.1.k p a.val) A.1.coins i t = p :=
    (hsol ⟨fInst A.1.k p a.val, fInst_wf (P := Models.parts_disk_search_byzantine) rfl rfl rfl rfl (by omega) hp _
      (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩) (fun h => nomatch h)⟩ rfl).1
  obtain ⟨i, t, hi, ht0, htT, hit⟩ := hS
  refine ⟨i, fun h => hi ?_, t, ht0, htT, hit⟩
  simp only [fInst, Finset.mem_singleton]
  exact congrArg Fin.val h

/-- **`obligation_lb_Georgiou2023OptimalCircle_disk_search_byzantine_0`** ([Georgiou2023OptimalCircle] Corollary 1), over the
generated model: for every team `k ≥ 2`, `1 + 4π/k` (attained: the instance itself). -/
theorem lb_Georgiou2023OptimalCircle_disk_search_byzantine_0 :
    Claims.evacuation.obligation_lb_Georgiou2023OptimalCircle_disk_search_byzantine_0
      Models.model_disk_search_byzantine Models.model_disk_search_byzantine_assumptions := by
  intro A hsol w₀ hw₀ hD ε hε
  refine ⟨w₀, hw₀, rfl, ?_⟩
  have hk0 : w₀.1.k = A.1.k := hw₀
  have hD' : (2 : ℝ) ≤ (w₀.1.k : ℝ) := hD
  have hk : 2 ≤ A.1.k := by rw [← hk0]; exact_mod_cast hD'
  have hT := search_byzantine_deadline A hsol hk
  show _ ≤ A.1.dist.expect (fun _ => A.1.T)
  rw [SearchDistribution.expect_const]
  show 1 + 4 * Real.pi / ((w₀.1.k : ℕ) : ℝ) - ε ≤ A.1.T
  rw [hk0]
  have e : 4 * Real.pi / (A.1.k : ℝ) = 4 * Real.pi / A.1.k := by ring
  linarith

end MobilityMatters.Survey.EvacuationRows.DiskFaultLower

namespace MobilityMatters.Survey.Evacuation.RowsDiskSearchByzantine

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Techniques.Geometry.UnitCircle
open MobilityMatters.Survey.EvacuationRows
open MobilityMatters.Survey.EvacuationRows.Split
open MobilityMatters.Survey.EvacuationRows.DiskSpread
open MobilityMatters.Survey.Evacuation.TaylorTrig

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## The arcs left to the next robot -/

/-- The length `θ = 2π/n` of a sector. -/
noncomputable def sector (n : ℕ) : ℝ := 2 * Real.pi / n

/-- The recursion (1) of the paper read from the last robot down, capped at a sector: `rest θ j`
is the paper's `x_{n-2-j}`. -/
noncomputable def rest (θ : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => min θ (θ + rest θ j - 2 * Real.sin ((θ - rest θ j) / 2))

/-- Every arc of the recursion has a length between `0` and a sector. -/
theorem rest_mem {θ : ℝ} (hθ : 0 ≤ θ) (j : ℕ) : 0 ≤ rest θ j ∧ rest θ j ≤ θ := by
  induction j with
  | zero => exact ⟨le_rfl, hθ⟩
  | succ j ih =>
    refine ⟨le_min hθ ?_, min_le_left _ _⟩
    have := Real.sin_le (show 0 ≤ (θ - rest θ j) / 2 by linarith [ih.2])
    linarith [ih.1]

/-- One step of the recursion at least doubles the arc, up to the cap. -/
theorem rest_double {θ : ℝ} (hθ : 0 ≤ θ) (j : ℕ) : min θ (2 * rest θ j) ≤ rest θ (j + 1) := by
  refine min_le_min le_rfl ?_
  have := Real.sin_le (show 0 ≤ (θ - rest θ j) / 2 by linarith [(rest_mem hθ j).2])
  linarith

/-- A rational lower bound of one step of the recursion. -/
theorem rest_step {θ a b v₀ v₁ : ℝ} {j : ℕ} (hθ : 0 ≤ θ) (hθ2 : θ ≤ 2) (ha0 : 0 ≤ a)
    (ha : a ≤ rest θ j) (hv0 : 0 ≤ v₀) (hv : v₀ ≤ (θ - a) / 2) (hv1 : (θ - a) / 2 ≤ v₁)
    (hb : b ≤ θ) (hb' : b ≤ 2 * a + v₀ ^ 3 / 3 - v₁ ^ 5 / 60) : b ≤ rest θ (j + 1) := by
  refine le_min hb ?_
  have h2 := (rest_mem hθ j).2
  have hpi := Real.pi_gt_three
  have hmono : Real.sin ((θ - rest θ j) / 2) ≤ Real.sin ((θ - a) / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have ht := sin_le_taylor5 (hv0.trans hv)
  have h3 : v₀ ^ 3 ≤ ((θ - a) / 2) ^ 3 := pow_le_pow_left₀ hv0 hv 3
  have h5 : ((θ - a) / 2) ^ 5 ≤ v₁ ^ 5 := pow_le_pow_left₀ (hv0.trans hv) hv1 5
  linarith

/-- The arc `x_k` of the sector `k` (counted from the announcing robot) that robot `k` leaves to
robot `k + 1`. -/
noncomputable def gap (n k : ℕ) : ℝ := rest (sector n) (n - 2 - k)

/-- The threshold `y = 2θ - 2 sin θ` of the paper (`0` for three robots, where robot `1` always
finishes its sector first). -/
noncomputable def early (n : ℕ) : ℝ := if n = 3 then 0 else 2 * sector n - 2 * Real.sin (sector n)

/-- A sector has positive length. -/
theorem sector_pos {n : ℕ} (hn : 3 ≤ n) : 0 < sector n := by
  unfold sector
  have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have := Real.pi_pos
  positivity

/-- `n` sectors make the circle. -/
theorem mul_sector {n : ℕ} (hn : 3 ≤ n) : (n : ℝ) * sector n = 2 * Real.pi := by
  unfold sector
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp

/-- Three sectors fit in the circle. -/
theorem three_sector_le {n : ℕ} (hn : 3 ≤ n) : 3 * sector n ≤ 2 * Real.pi := by
  rw [← mul_sector hn]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (sector_pos hn).le

/-- The verifying walk of robot `1` from rational data: `S ≥ sin θ` and `b ≤ x₁`. -/
theorem verify_of {θ x S b : ℝ} (hx : x ≤ θ) (hS : Real.sin θ ≤ S) (hS1 : S ≤ 1) (hb0 : 0 ≤ b)
    (hb : b ≤ x) (hbS : b ≤ 2 * S)
    (hnum : 2 * ((S - b / 2) - (S - b / 2) ^ 3 / 6 + (S - b / 2) ^ 5 / 120) ≤ θ + b)
    {t : ℝ} (ht : 2 * θ - 2 * Real.sin θ ≤ t) (ht' : t ≤ θ - x) :
    2 * Real.sin ((2 * θ - x - t) / 2) ≤ θ + x := by
  have hpi := Real.pi_gt_three
  have hmono : Real.sin ((2 * θ - x - t) / 2) ≤ Real.sin (S - b / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have := sin_le_taylor5 (show 0 ≤ S - b / 2 by linarith)
  linarith

/-- `n² ≤ 3 · 2^(n-4)` for `n ≥ 9`. -/
theorem sq_le_pow (m : ℕ) : (m + 9) ^ 2 ≤ 3 * 2 ^ (m + 5) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have : 2 ^ (m + 1 + 5) = 2 * 2 ^ (m + 5) := by rw [show m + 1 + 5 = (m + 5) + 1 by ring, pow_succ]; ring
    have h2 : (m + 1 + 9) ^ 2 ≤ 2 * (m + 9) ^ 2 := by
      have e : 2 * (m + 9) ^ 2 = (m + 1 + 9) ^ 2 + (m ^ 2 + 16 * m + 62) := by ring
      rw [e]
      exact Nat.le_add_right _ _
    rw [this]
    linarith

/-- For nine robots or more the recursion reaches half a sector. -/
theorem half_le_rest (m : ℕ) : sector (m + 9) / 2 ≤ rest (sector (m + 9)) (m + 6) := by
  set θ := sector (m + 9) with hθd
  have hθ : 0 < θ := sector_pos (by omega)
  have hNθ : ((m + 9 : ℕ) : ℝ) * θ = 2 * Real.pi := mul_sector (by omega)
  set u := θ / 2 with hu
  have hu0 : 0 < u := by positivity
  have hN : (9 : ℝ) ≤ ((m + 9 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hNu : ((m + 9 : ℕ) : ℝ) * u = Real.pi := by rw [hu]; linarith
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d2
  have hu1 : u ≤ 0.35 := by nlinarith
  set d := θ - 2 * Real.sin (θ / 2) with hd
  have hd1 : u ^ 3 * 0.331 ≤ d := by
    have := sin_le_taylor5 hu0.le
    have h2 : u ^ 2 ≤ 0.1225 := by nlinarith
    have h5 : u ^ 5 ≤ u ^ 3 * 0.1225 := by
      have : u ^ 5 = u ^ 3 * u ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have h3 : 0 < u ^ 3 := by positivity
    have : d = 2 * u - 2 * Real.sin u := by rw [hd, hu]; ring
    linarith
  have hd0 : 0 ≤ d := le_trans (by positivity) hd1
  have hpow : ∀ j : ℕ, min θ (2 ^ j * d) ≤ rest θ (j + 1) := by
    intro j
    induction j with
    | zero =>
      simp only [rest]
      refine min_le_min le_rfl (le_of_eq ?_)
      rw [hd]; ring_nf
    | succ j ih =>
      refine le_trans ?_ (rest_double hθ.le (j + 1))
      refine le_min (min_le_left _ _) ?_
      rcases le_total θ (2 ^ j * d) with h | h
      · rw [min_eq_left h] at ih
        exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right h] at ih
        refine (min_le_right _ _).trans ?_
        rw [pow_succ]; linarith
  refine le_trans (le_min (by linarith) ?_) (hpow (m + 5))
  have hsq : ((m + 9 : ℕ) : ℝ) ^ 2 ≤ 3 * 2 ^ (m + 5) := by exact_mod_cast sq_le_pow m
  have hP : (0 : ℝ) < 2 ^ (m + 5) := by positivity
  have hNu2 : 9.8596 ≤ ((m + 9 : ℕ) : ℝ) ^ 2 * u ^ 2 := by
    rw [← mul_pow, hNu]; nlinarith
  have h1 : 9.8596 ≤ 3 * 2 ^ (m + 5) * u ^ 2 :=
    hNu2.trans (mul_le_mul_of_nonneg_right hsq (by positivity))
  have h2 : u ≤ 2 ^ (m + 5) * (u ^ 3 * 0.331) := by
    have : 2 ^ (m + 5) * (u ^ 3 * 0.331) = (2 ^ (m + 5) * u ^ 2 * 0.331) * u := by ring
    rw [this]
    nlinarith
  exact h2.trans (mul_le_mul_of_nonneg_left hd1 hP.le)

/-- **Robot `1` verifies a late announcement in time** (Lemmas 1-3 of the paper): it leaves
its sector at the arc `θ - x₁` and walks along the chord. -/
theorem verify_ok {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht : early n ≤ t)
    (ht' : t ≤ sector n - gap n 1) :
    2 * Real.sin ((2 * sector n - gap n 1 - t) / 2) ≤ sector n + gap n 1 := by
  have hpos := sector_pos hn
  have hg := rest_mem hpos.le (n - 2 - 1)
  have hpl := Real.pi_gt_d6
  have hpu := Real.pi_lt_d6
  change 0 ≤ gap n 1 ∧ gap n 1 ≤ sector n at hg
  by_cases h3 : n = 3
  · subst h3
    have h1 := Real.sin_le_one ((2 * sector 3 - gap 3 1 - t) / 2)
    have : sector 3 = 2 * Real.pi / 3 := by simp [sector]
    linarith [hg.1]
  rw [early, ite_eq_right h3] at ht
  by_cases h9 : 9 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h9
    have hhalf := half_le_rest m
    have he : gap (m + 9) 1 = rest (sector (m + 9)) (m + 6) := by
      unfold gap; congr 1
    rw [← he] at hhalf
    have h1 := Real.sin_le (show 0 ≤ (2 * sector (m + 9) - gap (m + 9) 1 - t) / 2 by linarith)
    have h2 := Real.sin_le hpos.le
    linarith
  have hcases : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · have hs : sector 4 = Real.pi / 2 := by simp [sector]; ring
    have b1 : (0.15 : ℝ) ≤ rest (sector 4) 1 :=
      rest_step (j := 0) (a := 0) (v₀ := 0.785) (v₁ := 0.786) hpos.le (by linarith) le_rfl le_rfl
        (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num)
    exact verify_of (S := 1) (b := 0.15) hg.2 (Real.sin_le_one _) le_rfl (by norm_num) b1
      (by norm_num) (by rw [hs]; norm_num; linarith) ht ht'
  · have hs : sector 5 = 2 * Real.pi / 5 := by simp [sector]
    have b1 : (0.08105 : ℝ) ≤ rest (sector 5) 1 :=
      rest_step (j := 0) (a := 0) (v₀ := 0.6283184) (v₁ := 0.6283187) hpos.le (by linarith) le_rfl
        le_rfl (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num)
    have b2 : (0.2286 : ℝ) ≤ rest (sector 5) 2 :=
      rest_step (j := 1) (a := 0.08105) (v₀ := 0.587793) (v₁ := 0.587794) hpos.le (by linarith)
        (by norm_num) b1 (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num)
    have hS : Real.sin (sector 5) ≤ 0.95108 := by
      have e : sector 5 = 2 * (Real.pi / 5) := by rw [hs]; ring
      have hsin : Real.sin (Real.pi / 5) ≤ 0.587795 := by
        have h := sin_le_taylor5 (show 0 ≤ Real.pi / 5 by linarith)
        have a3 : (0.6283184 : ℝ) ^ 3 ≤ (Real.pi / 5) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) (by linarith) 3
        have a5 : (Real.pi / 5) ^ 5 ≤ (0.6283187 : ℝ) ^ 5 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 5
        norm_num at a3 a5 ⊢
        linarith
      have hcos : Real.cos (Real.pi / 5) ≤ 0.809018 := by
        have h5 : √5 ≤ 2.236069 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        rw [Real.cos_pi_div_five]; linarith
      have hs0 : 0 ≤ Real.sin (Real.pi / 5) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [e, Real.sin_two_mul]
      nlinarith
    exact verify_of (S := 0.95108) (b := 0.2286) hg.2 hS (by norm_num) (by norm_num) b2
      (by norm_num) (by rw [hs]; norm_num; linarith) ht ht'
  · have hs : sector 6 = Real.pi / 3 := by simp [sector]; ring
    have b1 : (0.047 : ℝ) ≤ rest (sector 6) 1 :=
      rest_step (j := 0) (a := 0) (v₀ := 0.52359) (v₁ := 0.5236) hpos.le (by linarith) le_rfl
        le_rfl (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num)
    have b2 : (0.134 : ℝ) ≤ rest (sector 6) 2 :=
      rest_step (j := 1) (a := 0.047) (v₀ := 0.50009) (v₁ := 0.5001) hpos.le (by linarith)
        (by norm_num) b1 (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num)
    have b3 : (0.298 : ℝ) ≤ rest (sector 6) 3 :=
      rest_step (j := 2) (a := 0.134) (v₀ := 0.45659) (v₁ := 0.4566) hpos.le (by linarith)
        (by norm_num) b2 (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num)
    have hS : Real.sin (sector 6) ≤ 0.867 := by
      have h := sin_le_taylor5 hpos.le
      have a3 : (1.047197 : ℝ) ^ 3 ≤ sector 6 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have a5 : sector 6 ^ 5 ≤ (1.0472 : ℝ) ^ 5 := pow_le_pow_left₀ hpos.le (by linarith) 5
      norm_num at a3 a5 ⊢
      linarith
    exact verify_of (S := 0.867) (b := 0.298) hg.2 hS (by norm_num) (by norm_num) b3
      (by norm_num) (by rw [hs]; norm_num; linarith) ht ht'
  · have hs : sector 7 = 2 * Real.pi / 7 := by simp [sector]
    have b1 : (0.029 : ℝ) ≤ rest (sector 7) 1 :=
      rest_step (j := 0) (a := 0) (v₀ := 0.44879) (v₁ := 0.4488) hpos.le (by linarith) le_rfl
        le_rfl (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num)
    have b2 : (0.084 : ℝ) ≤ rest (sector 7) 2 :=
      rest_step (j := 1) (a := 0.029) (v₀ := 0.43429) (v₁ := 0.4343) hpos.le (by linarith)
        (by norm_num) b1 (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num)
    have b3 : (0.168 : ℝ) ≤ rest (sector 7) 3 :=
      rest_step (j := 2) (a := 0.084) (v₀ := 0.4) (v₁ := 0.41) hpos.le (by linarith)
        (by norm_num) b2 (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num)
    have b4 : (0.336 : ℝ) ≤ rest (sector 7) 4 :=
      rest_step (j := 3) (a := 0.168) (v₀ := 0.36) (v₁ := 0.37) hpos.le (by linarith)
        (by norm_num) b3 (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num)
    have hS : Real.sin (sector 7) ≤ 0.79 := by
      have h := sin_le_taylor5 hpos.le
      have a3 : (0.8975 : ℝ) ^ 3 ≤ sector 7 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have a5 : sector 7 ^ 5 ≤ (0.8976 : ℝ) ^ 5 := pow_le_pow_left₀ hpos.le (by linarith) 5
      norm_num at a3 a5 ⊢
      linarith
    exact verify_of (S := 0.79) (b := 0.336) hg.2 hS (by norm_num) (by norm_num) b4
      (by norm_num) (by rw [hs]; norm_num; linarith) ht ht'
  · have hs : sector 8 = Real.pi / 4 := by simp [sector]; ring
    have b1 : (0.0199 : ℝ) ≤ rest (sector 8) 1 :=
      rest_step (j := 0) (a := 0) (v₀ := 0.39269) (v₁ := 0.3927) hpos.le (by linarith) le_rfl
        le_rfl (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num)
    have b2 : (0.057 : ℝ) ≤ rest (sector 8) 2 :=
      rest_step (j := 1) (a := 0.0199) (v₀ := 0.3827) (v₁ := 0.3828) hpos.le (by linarith)
        (by norm_num) b1 (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num)
    have b3 : (0.114 : ℝ) ≤ rest (sector 8) 3 :=
      rest_step (j := 2) (a := 0.057) (v₀ := 0.36) (v₁ := 0.37) hpos.le (by linarith)
        (by norm_num) b2 (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num)
    have b4 : (0.228 : ℝ) ≤ rest (sector 8) 4 :=
      rest_step (j := 3) (a := 0.114) (v₀ := 0.33) (v₁ := 0.34) hpos.le (by linarith)
        (by norm_num) b3 (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num)
    have b5 : (0.456 : ℝ) ≤ rest (sector 8) 5 :=
      rest_step (j := 4) (a := 0.228) (v₀ := 0.27) (v₁ := 0.28) hpos.le (by linarith)
        (by norm_num) b4 (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num)
    have hS : Real.sin (sector 8) ≤ 0.71 := by
      have h := sin_le_taylor5 hpos.le
      have a3 : (0.7853 : ℝ) ^ 3 ≤ sector 8 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      have a5 : sector 8 ^ 5 ≤ (0.7854 : ℝ) ^ 5 := pow_le_pow_left₀ hpos.le (by linarith) 5
      norm_num at a3 a5 ⊢
      linarith
    exact verify_of (S := 0.71) (b := 0.456) hg.2 hS (by norm_num) (by norm_num) b5
      (by norm_num) (by rw [hs]; norm_num; linarith) ht ht'

/-- **Robot `k + 1` has time to sweep the arc `x_k`** (the recursion (1) of the paper). -/
theorem sweep_ok {n k : ℕ} (hk : k + 1 ≤ n - 2) :
    2 * Real.sin ((sector n - gap n (k + 1)) / 2) + gap n k ≤ sector n + gap n (k + 1) := by
  have e : n - 2 - k = (n - 2 - (k + 1)) + 1 := by omega
  have h : gap n k ≤ sector n + gap n (k + 1) - 2 * Real.sin ((sector n - gap n (k + 1)) / 2) := by
    unfold gap
    rw [e]
    exact min_le_right _ _
  linarith

/-! ## Walks with one detour -/

/-- Follow `f` until the time `τ`, walk straight to `p`, then follow `g` (which starts at `p`). -/
noncomputable def detour (f : ℝ → E) (τ : ℝ) (p : E) (g : ℝ → E) : ℝ → E :=
  glue τ f (glue (dist (f τ) p) (go (f τ) p) g)

/-- Before the turn nothing changes. -/
theorem detour_before {f g : ℝ → E} {τ s : ℝ} {p : E} (h : s ≤ τ) : detour f τ p g s = f s :=
  glue_before _ _ h

/-- The two joints of a detour fit. -/
theorem detour_join {f g : ℝ → E} {τ : ℝ} {p : E} (hg : g 0 = p) :
    g 0 = go (f τ) p (dist (f τ) p) ∧
      glue (dist (f τ) p) (go (f τ) p) g 0 = f τ := by
  refine ⟨by rw [hg, go_reach _ _ le_rfl], ?_⟩
  rw [glue_before _ _ dist_nonneg, go_zero]

/-- After the chord the walk follows `g`. -/
theorem detour_after {f g : ℝ → E} {τ s : ℝ} {p : E} (hg : g 0 = p) (hs : 0 ≤ s) :
    detour f τ p g (τ + (dist (f τ) p + s)) = g s := by
  unfold detour
  rw [glue_after (detour_join hg).2 (add_nonneg dist_nonneg hs), glue_after (detour_join hg).1 hs]

/-- A detour keeps the unit speed. -/
theorem detour_lip {f g : ℝ → E} {τ : ℝ} {p : E} (hτ : 0 ≤ τ) (hf : Lip1 f) (hg : Lip1 g)
    (h0 : g 0 = p) : Lip1 (detour f τ p g) :=
  glue_lip hτ hf (glue_lip dist_nonneg (go_lip1 _ _) hg (detour_join h0).1) (detour_join h0).2

/-- A detour between points of the disk stays in the disk. -/
theorem detour_mem {f g : ℝ → E} {τ : ℝ} {p : E} (hf : ∀ t, f t ∈ unitDisk)
    (hp : p ∈ unitDisk) (hg : ∀ t, g t ∈ unitDisk) {s : ℝ} (hs : 0 ≤ s) :
    detour f τ p g s ∈ unitDisk :=
  glue_mem (fun t _ => hf t)
    (fun t ht => glue_mem (fun u _ => go_mem (convex_closedBall _ _) (hf τ) hp u)
      (fun u _ => hg u) t ht) s hs

/-- The chord between two points of the circle. -/
theorem chord_eq {a b : ℝ} (h0 : 0 ≤ a - b) (h1 : a - b ≤ 2 * Real.pi) :
    dist (circlePoint a) (circlePoint b) = 2 * Real.sin ((a - b) / 2) := by
  have hs : 0 ≤ Real.sin ((a - b) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsq := dist_circlePoint_sq a b
  have hc := Real.cos_two_mul ((a - b) / 2)
  rw [show 2 * ((a - b) / 2) = a - b by ring] at hc
  have hpy := Real.sin_sq_add_cos_sq ((a - b) / 2)
  have : dist (circlePoint a) (circlePoint b) ^ 2 = (2 * Real.sin ((a - b) / 2)) ^ 2 := by
    rw [hsq]; nlinarith
  exact (pow_left_inj₀ dist_nonneg (by linarith) (by norm_num)).1 this

/-! ## The sectors -/

/-- The walk of robot `i` before any announcement: to its starting point, then counter-clockwise. -/
noncomputable def base (n : ℕ) (i : Fin n) : ℝ → E := arcWalk (angle n i)

/-- The starting angle of robot `i` is `i` sectors. -/
theorem angle_eq (n : ℕ) (i : Fin n) : angle n i = (i : ℝ) * sector n := by
  unfold angle sector; ring

/-- The robot `q` places after `c`. -/
def shift {n : ℕ} (c : Fin n) (q : ℕ) : Fin n := ⟨(c.val + q) % n, Nat.mod_lt _ (by have := c.isLt; omega)⟩

/-- The place of the robot `i` counted from `c`. -/
def place {n : ℕ} (c i : Fin n) : ℕ := (i.val + (n - c.val)) % n

/-- The robot `q` places after `c` is at the place `q`. -/
theorem place_shift {n : ℕ} (c : Fin n) {q : ℕ} (hq : q < n) : place c (shift c q) = q := by
  have hc := c.isLt
  simp only [place, shift]
  rw [Nat.mod_add_mod, show c.val + q + (n - c.val) = q + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hq]

/-- Different places hold different robots. -/
theorem shift_ne {n : ℕ} (c : Fin n) {q r : ℕ} (hq : q < n) (hr : r < n) (h : q ≠ r) :
    shift c q ≠ shift c r := by
  intro he
  have := congrArg (place c) he
  rw [place_shift c hq, place_shift c hr] at this
  exact h this

/-- The place `0` is `c` itself. -/
theorem shift_zero {n : ℕ} (c : Fin n) : shift c 0 = c := by
  apply Fin.ext
  simp [shift, Nat.mod_eq_of_lt c.isLt]

/-- The starting points, counted from `c`. -/
theorem circlePoint_shift {n : ℕ} (hn : 3 ≤ n) (c : Fin n) {q : ℕ} (hq : q < n) (s : ℝ) :
    circlePoint (angle n (shift c q) + s) = circlePoint (angle n c + q * sector n + s) := by
  have hc := c.isLt
  rw [angle_eq, angle_eq]
  by_cases h : c.val + q < n
  · have : ((shift c q : Fin n) : ℕ) = c.val + q := Nat.mod_eq_of_lt h
    rw [this]; push_cast; congr 1; ring
  · have : ((shift c q : Fin n) : ℕ) = c.val + q - n := by
      show (c.val + q) % n = _
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [this, Nat.cast_sub (by omega), ← circlePoint_add_two_pi, ← mul_sector hn]
    push_cast; congr 1; ring

/-- Every point of the circle is in one of the sectors counted from `c`. -/
theorem exists_sector {n : ℕ} (hn : 3 ≤ n) (c : Fin n) {x : E}
    (hx : x ∈ Metric.sphere (0 : E) 1) :
    ∃ (q : ℕ) (s : ℝ), q < n ∧ 0 ≤ s ∧ s < sector n ∧
      circlePoint (angle n c + q * sector n + s) = x := by
  have hθ := sector_pos hn
  have hc := c.isLt
  have hcn : ((c.val : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hc
  have hmul := mul_sector hn
  have ha := angle_eq n c
  have ha0 : 0 ≤ angle n c := by rw [ha]; positivity
  have ha1 : angle n c < 2 * Real.pi := by rw [ha, ← hmul]; nlinarith
  obtain ⟨σ, h0, h1, hσ⟩ := sphere_angle hx
  obtain ⟨ψ, p0, p1, hψ⟩ : ∃ ψ, 0 ≤ ψ ∧ ψ < 2 * Real.pi ∧ circlePoint (angle n c + ψ) = x := by
    by_cases h : angle n c ≤ σ
    · by_cases h' : σ - angle n c < 2 * Real.pi
      · exact ⟨σ - angle n c, by linarith, h', by rw [add_sub_cancel, hσ]⟩
      · refine ⟨0, le_rfl, by linarith, ?_⟩
        rw [← hσ, show σ = (angle n c + 0) + 2 * Real.pi by linarith, circlePoint_add_two_pi]
    · refine ⟨σ + 2 * Real.pi - angle n c, by linarith, by linarith, ?_⟩
      rw [add_sub_cancel, circlePoint_add_two_pi, hσ]
  have hf := Nat.floor_le (div_nonneg p0 hθ.le)
  have hl := Nat.lt_floor_add_one (ψ / sector n)
  rw [le_div_iff₀ hθ] at hf
  rw [div_lt_iff₀ hθ] at hl
  refine ⟨⌊ψ / sector n⌋₊, ψ - ⌊ψ / sector n⌋₊ * sector n, ?_, by linarith, by linarith, ?_⟩
  · have : ((⌊ψ / sector n⌋₊ : ℕ) : ℝ) < n := by
      by_contra h
      have := mul_le_mul_of_nonneg_right (not_lt.mp h) hθ.le
      linarith
    exact_mod_cast this
  · rw [← hψ]; congr 1; ring

/-- Every point of the circle is in the sector of one robot. -/
theorem exists_robot {n : ℕ} (hn : 3 ≤ n) {x : E} (hx : x ∈ Metric.sphere (0 : E) 1) :
    ∃ (q : Fin n) (s : ℝ), 0 ≤ s ∧ s < sector n ∧ circlePoint (angle n q + s) = x := by
  let z : Fin n := ⟨0, by omega⟩
  obtain ⟨q, s, hq, h0, h1, he⟩ := exists_sector hn z hx
  exact ⟨shift z q, s, h0, h1, by rw [circlePoint_shift hn z hq, he]⟩

/-- A point lies in one sector, at one arc of it. -/
theorem sector_unique {n : ℕ} (hn : 3 ≤ n) {j q : Fin n} {t s : ℝ} (ht0 : 0 ≤ t)
    (ht : t < sector n) (hs0 : 0 ≤ s) (hs : s < sector n)
    (h : circlePoint (angle n j + t) = circlePoint (angle n q + s)) : j = q ∧ t = s := by
  have hθ := sector_pos hn
  have hmul := mul_sector hn
  have hj : ((j.val : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hq : ((q.val : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast q.isLt
  have hj0 : (0 : ℝ) ≤ (j.val : ℝ) * sector n := by positivity
  have hq0 : (0 : ℝ) ≤ (q.val : ℝ) * sector n := by positivity
  have hj1 := mul_le_mul_of_nonneg_right hj hθ.le
  have hq1 := mul_le_mul_of_nonneg_right hq hθ.le
  have hsq := dist_circlePoint_sq (angle n j + t) (angle n q + s)
  rw [h, dist_self, angle_eq, angle_eq] at hsq
  have hcos : Real.cos ((j.val : ℝ) * sector n + t - ((q.val : ℝ) * sector n + s)) = 1 := by
    linarith
  have hz := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).mp hcos
  have hjq : j.val = q.val := by
    rcases lt_trichotomy j.val q.val with hlt | heq | hlt
    · have : ((j.val : ℕ) : ℝ) + 1 ≤ q.val := by exact_mod_cast hlt
      have := mul_le_mul_of_nonneg_right this hθ.le
      linarith
    · exact heq
    · have : ((q.val : ℕ) : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
      have := mul_le_mul_of_nonneg_right this hθ.le
      linarith
  refine ⟨Fin.ext hjq, ?_⟩
  rw [hjq] at hz
  linarith

/-! ## The reaction to the first announcement -/

/-- The arc after which the robot at the place `r` leaves its sector: `x_r` before its end, or at
the announcement if that is later. -/
noncomputable def turn (n : ℕ) (t : ℝ) (r : ℕ) : ℝ := max t (sector n - gap n r)

/-- **The walks after robot `c` has announced the exit at the arc `t` of its sector.**  Before the
threshold robot `2` walks to the announced point; after it robot `1` does, and the robots
`2, …, n-2` return to their starting points and sweep clockwise the arc the previous robot has
left.  The others keep on. -/
noncomputable def react (n : ℕ) (c : Fin n) (t : ℝ) (i : Fin n) : ℝ → E :=
  if t < early n then
    if place c i = 2 then
      detour (base n i) (1 + t) (circlePoint (angle n c + t)) (fun _ => circlePoint (angle n c + t))
    else base n i
  else if place c i = 1 then
    detour (base n i) (1 + turn n t 1) (circlePoint (angle n c + t))
      (fun _ => circlePoint (angle n c + t))
  else if 2 ≤ place c i ∧ place c i ≤ n - 2 then
    detour (base n i) (1 + turn n t (place c i)) (circlePoint (angle n i))
      (fun s => circlePoint (angle n i - s))
  else base n i

/-- Until the announcement nothing changes. -/
theorem react_before {n : ℕ} (c : Fin n) {t s : ℝ} (i : Fin n) (hs : s ≤ 1 + t) :
    react n c t i s = base n i s := by
  have h : ∀ r, s ≤ 1 + turn n t r := fun r => hs.trans (by linarith [le_max_left t (sector n - gap n r), show turn n t r = max t (sector n - gap n r) from rfl])
  unfold react
  split_ifs
  · exact detour_before hs
  · rfl
  · exact detour_before (h _)
  · exact detour_before (h _)
  · rfl

/-- A clockwise walk along the circle has unit speed. -/
theorem back_lip (α : ℝ) : Lip1 (fun s => circlePoint (α - s)) := by
  intro s t _ hst
  have h := dist_circlePoint_le (α - s) (α - t)
  rwa [show α - s - (α - t) = t - s by ring, abs_of_nonneg (by linarith)] at h

/-- Standing still has unit speed. -/
theorem const_lip (p : E) : Lip1 (fun _ => p) := by
  intro s t _ hst
  rw [dist_self]; linarith

/-- The reaction keeps the unit speed. -/
theorem react_lip {n : ℕ} (c : Fin n) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) : Lip1 (react n c t i) := by
  have h : ∀ r, 0 ≤ 1 + turn n t r := fun r => by
    have : t ≤ turn n t r := le_max_left _ _
    linarith
  unfold react
  split_ifs
  · exact detour_lip (by linarith) (arcWalk_lip _) (const_lip _) rfl
  · exact arcWalk_lip _
  · exact detour_lip (h _) (arcWalk_lip _) (const_lip _) rfl
  · exact detour_lip (h _) (arcWalk_lip _) (back_lip _) (by simp)
  · exact arcWalk_lip _

/-- The reaction stays in the disk. -/
theorem react_mem {n : ℕ} (c : Fin n) {t : ℝ} (i : Fin n) {s : ℝ} (hs : 0 ≤ s) :
    react n c t i s ∈ unitDisk := by
  unfold react
  split_ifs
  · exact detour_mem (arcWalk_mem _) (circlePoint_mem_unitDisk _)
      (fun _ => circlePoint_mem_unitDisk _) hs
  · exact arcWalk_mem _ _
  · exact detour_mem (arcWalk_mem _) (circlePoint_mem_unitDisk _)
      (fun _ => circlePoint_mem_unitDisk _) hs
  · exact detour_mem (arcWalk_mem _) (circlePoint_mem_unitDisk _)
      (fun _ => circlePoint_mem_unitDisk _) hs
  · exact arcWalk_mem _ _

/-- The base walk at the arc `s` after the starting point. -/
theorem base_at (n : ℕ) (i : Fin n) {s : ℝ} (hs : 0 ≤ s) :
    base n i (1 + s) = circlePoint (angle n i + s) := arcWalk_after _ hs

/-- The base walk of the robot at the place `q`, counted from `c`. -/
theorem base_shift {n : ℕ} (hn : 3 ≤ n) (c : Fin n) {q : ℕ} (hq : q < n) {s : ℝ} (hs : 0 ≤ s) :
    base n (shift c q) (1 + s) = circlePoint (angle n c + q * sector n + s) := by
  rw [base_at n _ hs, circlePoint_shift hn c hq]

/-- The robot just before `c` never leaves its two sectors. -/
theorem react_last {n : ℕ} (hn : 3 ≤ n) (c : Fin n) (t : ℝ) (ht : 0 ≤ t) :
    react n c t (shift c (n - 1)) = base n (shift c (n - 1)) := by
  unfold react
  rw [place_shift c (by omega)]
  by_cases h : t < early n
  · have : n ≠ 3 := by
      rintro rfl
      rw [early, ite_eq_left rfl] at h
      linarith
    rw [ite_eq_left h, ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- It reaches the arc `s` of the sector of `c` one sector later. -/
theorem last_hits {n : ℕ} (hn : 3 ≤ n) (c : Fin n) {s : ℝ} (hs : 0 ≤ s) :
    base n (shift c (n - 1)) (1 + (sector n + s)) = circlePoint (angle n c + s) := by
  rw [base_shift hn c (by omega) (add_nonneg (sector_pos hn).le hs), ← circlePoint_add_two_pi (angle n c + s),
    ← mul_sector hn, Nat.cast_sub (by omega)]
  congr 1; push_cast; ring

/-- **The announced point is checked by two other robots by `1 + 2θ`** (the claim in the proof
of Lemma 3). -/
theorem react_checks {n : ℕ} (hn : 3 ≤ n) (c : Fin n) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < sector n) :
    ∃ i j : Fin n, i ≠ j ∧ i ≠ c ∧ j ≠ c ∧
      (∃ u, 0 ≤ u ∧ u ≤ 1 + 2 * sector n ∧ react n c t i u = circlePoint (angle n c + t)) ∧
      (∃ u, 0 ≤ u ∧ u ≤ 1 + 2 * sector n ∧ react n c t j u = circlePoint (angle n c + t)) := by
  have hθ := sector_pos hn
  have h3 := three_sector_le hn
  have hne : ∀ q, 0 < q → q < n → shift c q ≠ c := fun q h0 hq => by
    have := shift_ne c hq (show 0 < n by omega) h0.ne'
    rwa [shift_zero] at this
  have hlast : ∃ u, 0 ≤ u ∧ u ≤ 1 + 2 * sector n ∧
      react n c t (shift c (n - 1)) u = circlePoint (angle n c + t) :=
    ⟨1 + (sector n + t), by linarith, by linarith, by rw [react_last hn c t ht0, last_hits hn c ht0]⟩
  by_cases h : t < early n
  · have hn3 : n ≠ 3 := by
      rintro rfl
      rw [early, ite_eq_left rfl] at h
      linarith
    have hE := h
    rw [early, ite_eq_right hn3] at hE
    refine ⟨shift c 2, shift c (n - 1), shift_ne c (by omega) (by omega) (by omega),
      hne _ (by omega) (by omega), hne _ (by omega) (by omega), ?_, hlast⟩
    have hd : dist (base n (shift c 2) (1 + t)) (circlePoint (angle n c + t)) =
        2 * Real.sin (sector n) := by
      rw [base_shift hn c (by omega) ht0, chord_eq (by push_cast; linarith) (by push_cast; linarith)]
      congr 2; push_cast; ring
    refine ⟨1 + t + (dist (base n (shift c 2) (1 + t)) (circlePoint (angle n c + t)) + 0),
      add_nonneg (by linarith) (add_nonneg dist_nonneg le_rfl), by rw [hd]; linarith, ?_⟩
    unfold react
    rw [ite_eq_left h, ite_eq_left (place_shift c (by omega))]
    exact detour_after rfl le_rfl
  · refine ⟨shift c 1, shift c (n - 1), shift_ne c (by omega) (by omega) (by omega),
      hne _ (by omega) (by omega), hne _ (by omega) (by omega), ?_, hlast⟩
    have hg := rest_mem hθ.le (n - 2 - 1)
    change 0 ≤ gap n 1 ∧ gap n 1 ≤ sector n at hg
    have ht1 : t ≤ turn n t 1 := le_max_left _ _
    have ht2 : turn n t 1 ≤ sector n := max_le ht.le (by linarith)
    have hd : dist (base n (shift c 1) (1 + turn n t 1)) (circlePoint (angle n c + t)) =
        2 * Real.sin ((sector n + turn n t 1 - t) / 2) := by
      rw [base_shift hn c (by omega) (ht0.trans ht1),
        chord_eq (by push_cast; linarith) (by push_cast; linarith)]
      congr 2; push_cast; ring
    have hle : turn n t 1 + 2 * Real.sin ((sector n + turn n t 1 - t) / 2) ≤ 2 * sector n := by
      rcases le_total t (sector n - gap n 1) with hc | hc
      · have he : turn n t 1 = sector n - gap n 1 := max_eq_right hc
        have := verify_ok hn (not_lt.mp h) hc
        rw [he, show sector n + (sector n - gap n 1) - t = 2 * sector n - gap n 1 - t by ring]
        linarith
      · have he : turn n t 1 = t := max_eq_left hc
        have := Real.sin_le (show 0 ≤ sector n / 2 by linarith)
        rw [he, show sector n + t - t = sector n by ring]
        linarith
    refine ⟨1 + turn n t 1 + (dist (base n (shift c 1) (1 + turn n t 1))
      (circlePoint (angle n c + t)) + 0), add_nonneg (by linarith) (add_nonneg dist_nonneg le_rfl),
      by rw [hd]; linarith, ?_⟩
    unfold react
    rw [ite_eq_right h, ite_eq_left (place_shift c (by omega))]
    exact detour_after rfl le_rfl

/-- **Every point of the circle is searched by a robot other than the announcing one by
`1 + 2θ`** (the claim in the proof of Lemma 3). -/
theorem react_covers {n : ℕ} (hn : 3 ≤ n) (c : Fin n) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < sector n)
    {x : E} (hx : x ∈ Metric.sphere (0 : E) 1) :
    ∃ i : Fin n, i ≠ c ∧ ∃ u, 0 ≤ u ∧ u ≤ 1 + 2 * sector n ∧ react n c t i u = x := by
  have hθ := sector_pos hn
  have h3 := three_sector_le hn
  have hne : ∀ q, 0 < q → q < n → shift c q ≠ c := fun q h0 hq => by
    have := shift_ne c hq (show 0 < n by omega) h0.ne'
    rwa [shift_zero] at this
  obtain ⟨q, s, hq, hs0, hs, rfl⟩ := exists_sector hn c hx
  by_cases hq0 : q = 0
  · subst hq0
    refine ⟨shift c (n - 1), hne _ (by omega) (by omega), 1 + (sector n + s), by linarith,
      by linarith, ?_⟩
    rw [react_last hn c t ht0, last_hits hn c hs0]
    congr 1; push_cast; ring
  by_cases hq1 : q = n - 1
  · subst hq1
    exact ⟨shift c (n - 1), hne _ (by omega) (by omega), 1 + s, by linarith, by linarith,
      by rw [react_last hn c t ht0, base_shift hn c (by omega) hs0]⟩
  by_cases h : t < early n
  · by_cases hq2 : q = 2
    · subst hq2
      refine ⟨shift c 1, hne _ (by omega) (by omega), 1 + (sector n + s), by linarith,
        by linarith, ?_⟩
      unfold react
      rw [ite_eq_left h, place_shift c (by omega), ite_eq_right (by omega),
        base_shift hn c (by omega) (by linarith)]
      congr 1; push_cast; ring
    · refine ⟨shift c q, hne _ (by omega) hq, 1 + s, by linarith, by linarith, ?_⟩
      unfold react
      rw [ite_eq_left h, place_shift c hq, ite_eq_right hq2, base_shift hn c hq hs0]
  by_cases hsm : s ≤ turn n t q
  · refine ⟨shift c q, hne _ (by omega) hq, 1 + s, by linarith, by linarith, ?_⟩
    unfold react
    rw [ite_eq_right h, place_shift c hq]
    split_ifs with h1 h2
    · subst h1
      rw [detour_before (by linarith), base_shift hn c hq hs0]
    · rw [detour_before (by linarith), base_shift hn c hq hs0]
    · rw [base_shift hn c hq hs0]
  · rw [not_le] at hsm
    have hst : t < s := lt_of_le_of_lt (le_max_left _ _) hsm
    have hsx : sector n - gap n q < s := lt_of_le_of_lt (le_max_right _ _) hsm
    have hqn : q ≠ n - 2 := by
      rintro rfl
      have : gap n (n - 2) = 0 := by unfold gap; rw [Nat.sub_self]; rfl
      linarith
    have hr : q + 1 < n := by omega
    have hg := rest_mem hθ.le (n - 2 - (q + 1))
    change 0 ≤ gap n (q + 1) ∧ gap n (q + 1) ≤ sector n at hg
    have hm1 : t ≤ turn n t (q + 1) := le_max_left _ _
    have hm2 : turn n t (q + 1) ≤ sector n := max_le ht.le (by linarith)
    set i := shift c (q + 1) with hi
    have hd : dist (base n i (1 + turn n t (q + 1))) (circlePoint (angle n i)) =
        2 * Real.sin (turn n t (q + 1) / 2) := by
      rw [base_at n _ (ht0.trans hm1), chord_eq (by linarith) (by linarith)]
      congr 2; ring
    have hle : turn n t (q + 1) + 2 * Real.sin (turn n t (q + 1) / 2) + (sector n - s) ≤
        2 * sector n := by
      rcases le_total t (sector n - gap n (q + 1)) with hc | hc
      · have he : turn n t (q + 1) = sector n - gap n (q + 1) := max_eq_right hc
        have := sweep_ok (n := n) (k := q) (by omega)
        rw [he]; linarith
      · have he : turn n t (q + 1) = t := max_eq_left hc
        have := Real.sin_le (show 0 ≤ t / 2 by linarith)
        rw [he]; linarith
    refine ⟨i, hne _ (by omega) hr, 1 + turn n t (q + 1) +
      (dist (base n i (1 + turn n t (q + 1))) (circlePoint (angle n i)) + (sector n - s)),
      add_nonneg (by linarith) (add_nonneg dist_nonneg (by linarith)), by rw [hd]; linarith, ?_⟩
    unfold react
    rw [ite_eq_right h, hi, place_shift c hr, ite_eq_right (by omega), ite_eq_left (by omega), ← hi,
      detour_after (by simp) (by linarith), sub_eq_add_neg, hi, circlePoint_shift hn c hr]
    congr 1; push_cast; ring

/-! ## The strategy -/

open Classical in
/-- The message of robot `j` at the time `u` in the run of `w`, if the robots follow `p`. -/
noncomputable def message {n : ℕ} (p : Fin n → ℝ → E) (w : SearchInstance) (j : Fin n) (u : ℝ) :
    Option E :=
  if j.val ∈ w.faulty then w.lies j.val u else if p j u = w.hidden then some w.hidden else none

/-- Robot `j` announces the exit at its own position, at the arc `t`. -/
def Announces (n : ℕ) (w : SearchInstance) (j : Fin n) (t : ℝ) : Prop :=
  message (base n) w j (1 + t) = some (base n j (1 + t))

/-- **The first announcement** made in the first sectors (the least index at a tie). -/
def First (n : ℕ) (w : SearchInstance) (c : Fin n) (t : ℝ) : Prop :=
  0 ≤ t ∧ t < sector n ∧ Announces n w c t ∧
    (∀ j t', 0 ≤ t' → t' < t → ¬ Announces n w j t') ∧ ∀ j, j < c → ¬ Announces n w j t

/-- There is at most one first announcement. -/
theorem First.unique {n : ℕ} {w : SearchInstance} {c c' : Fin n} {t t' : ℝ} (h : First n w c t)
    (h' : First n w c' t') : c = c' ∧ t = t' := by
  have ht : t = t' := by
    rcases lt_trichotomy t t' with hl | he | hl
    · exact absurd h.2.2.1 (h'.2.2.2.1 _ _ h.1 hl)
    · exact he
    · exact absurd h'.2.2.1 (h.2.2.2.1 _ _ h'.1 hl)
  subst ht
  refine ⟨?_, rfl⟩
  rcases lt_trichotomy c c' with hl | he | hl
  · exact absurd h.2.2.1 (h'.2.2.2.2 _ hl)
  · exact he
  · exact absurd h'.2.2.1 (h.2.2.2.2 _ hl)

open Classical in
/-- **The run**: the base walks, and the reaction to the first announcement if there is one. -/
noncomputable def run (n : ℕ) (w : SearchInstance) : Fin n → ℝ → E :=
  if h : ∃ p : Fin n × ℝ, First n w p.1 p.2 then react n h.choose.1 h.choose.2 else base n

/-- The run after the first announcement. -/
theorem run_first {n : ℕ} {w : SearchInstance} {c : Fin n} {t : ℝ} (h : First n w c t) :
    run n w = react n c t := by
  have hex : ∃ p : Fin n × ℝ, First n w p.1 p.2 := ⟨(c, t), h⟩
  obtain ⟨h1, h2⟩ := hex.choose_spec.unique h
  unfold run
  rw [dite_eq_left hex, h1, h2]

/-- The run without a first announcement. -/
theorem run_none {n : ℕ} {w : SearchInstance} (h : ∀ c t, ¬ First n w c t) :
    run n w = base n := by
  unfold run
  rw [dite_eq_right]
  rintro ⟨p, hp⟩
  exact h _ _ hp

/-- Until the first announcement the robots follow their base walks. -/
theorem run_before {n : ℕ} {w : SearchInstance} {s : ℝ} (h : ∀ c t, First n w c t → s ≤ 1 + t)
    (i : Fin n) : run n w i s = base n i s := by
  by_cases hex : ∃ c t, First n w c t
  · obtain ⟨c, t, hc⟩ := hex
    rw [run_first hc, react_before c i (h c t hc)]
  · rw [run_none (fun c t hc => hex ⟨c, t, hc⟩)]

/-- The messages depend on the position of the sender alone. -/
theorem message_congr {n : ℕ} {p q : Fin n → ℝ → E} {w : SearchInstance} {j : Fin n} {u : ℝ}
    (h : p j u = q j u) : message p w j u = message q w j u := by
  unfold message; rw [h]

/-- Two runs with the same messages up to `s` have the same first announcement up to `s`. -/
theorem First.transfer {n : ℕ} {w w' : SearchInstance} {s : ℝ}
    (hag : ∀ j u, 0 ≤ u → u ≤ s → message (run n w) w j u = message (run n w') w' j u)
    {c : Fin n} {t : ℝ} (h : First n w c t) (hts : 1 + t ≤ s) : First n w' c t := by
  have hw : ∀ u, u ≤ 1 + t → ∀ j, message (run n w) w j u = message (base n) w j u := fun u hu j =>
    message_congr (run_before (fun c' t' h' => by rw [← (h.unique h').2]; exact hu) j)
  have hmin : ∀ c' t', First n w' c' t' → t ≤ t' := by
    intro c' t' h'
    by_contra hlt
    rw [not_le] at hlt
    have h0 := h'.1
    have e' : message (run n w') w' c' (1 + t') = message (base n) w' c' (1 + t') :=
      message_congr (run_before (fun c'' t'' h'' => by rw [(h'.unique h'').2]) c')
    refine h.2.2.2.1 c' t' h0 hlt ?_
    unfold Announces
    rw [← hw _ (by linarith) c', hag c' (1 + t') (by linarith) (by linarith), e']
    exact h'.2.2.1
  have hiff : ∀ j t', 0 ≤ t' → t' ≤ t → (Announces n w j t' ↔ Announces n w' j t') := by
    intro j t' h0 hle
    have e' : message (run n w') w' j (1 + t') = message (base n) w' j (1 + t') :=
      message_congr (run_before (fun c'' t'' h'' => by linarith [hmin _ _ h'']) j)
    unfold Announces
    rw [← hw _ (by linarith) j, hag j (1 + t') (by linarith) (by linarith), e']
  exact ⟨h.1, h.2.1, (hiff _ _ h.1 le_rfl).mp h.2.2.1,
    fun j t' h0 hlt ha => h.2.2.2.1 j t' h0 hlt ((hiff j t' h0 hlt.le).mpr ha),
    fun j hj ha => h.2.2.2.2 j hj ((hiff j t h.1 le_rfl).mpr ha)⟩

/-- **The motion is decided by the messages received**: two runs with the same messages up to
`s` have the same positions at `s`. -/
theorem run_causal {n : ℕ} {w w' : SearchInstance} {s : ℝ}
    (hag : ∀ j u, 0 ≤ u → u ≤ s → message (run n w) w j u = message (run n w') w' j u) (i : Fin n) :
    run n w i s = run n w' i s := by
  by_cases hex : ∃ c t, First n w c t ∧ 1 + t ≤ s
  · obtain ⟨c, t, hc, hts⟩ := hex
    rw [run_first hc, run_first (hc.transfer hag hts)]
  · have h1 : ∀ c t, First n w c t → s ≤ 1 + t := fun c t hc => by
      by_contra hlt
      exact hex ⟨c, t, hc, (not_le.mp hlt).le⟩
    have h2 : ∀ c t, First n w' c t → s ≤ 1 + t := fun c t hc => by
      by_contra hlt
      have hts := (not_le.mp hlt).le
      exact hex ⟨c, t, hc.transfer (fun j u h0 hu => (hag j u h0 hu).symm) hts, hts⟩
    rw [run_before h1, run_before h2]

open Classical in
/-- **The algorithm of Theorem 3** as a strategy of the search engine, with the deadline
`1 + 4π/n`. -/
noncomputable def strategy (n : ℕ) : SearchStrategy where
  k := n
  speed := fun _ => 1
  senders := Set.univ
  coins := fun _ => 0
  γ := fun w _ i t => run n w i t
  T := 1 + 4 * Real.pi / n
  reports := fun w i t => if run n w i t = w.hidden then some w.hidden else none

/-- The run starts at the centre. -/
theorem run_zero {n : ℕ} (w : SearchInstance) (i : Fin n) : run n w i 0 = 0 := by
  rw [run_before (fun c t h => by linarith [h.1])]
  exact arcWalk_zero _

/-- The run has unit speed. -/
theorem run_lip {n : ℕ} (w : SearchInstance) (i : Fin n) : Lip1 (run n w i) := by
  by_cases hex : ∃ c t, First n w c t
  · obtain ⟨c, t, hc⟩ := hex
    rw [run_first hc]; exact react_lip c hc.1 i
  · rw [run_none (fun c t hc => hex ⟨c, t, hc⟩)]; exact arcWalk_lip _

/-- The run stays in the disk. -/
theorem run_mem {n : ℕ} (w : SearchInstance) (i : Fin n) {s : ℝ} (hs : 0 ≤ s) :
    run n w i s ∈ unitDisk := by
  by_cases hex : ∃ c t, First n w c t
  · obtain ⟨c, t, hc⟩ := hex
    rw [run_first hc]; exact react_mem c i hs
  · rw [run_none (fun c t hc => hex ⟨c, t, hc⟩)]; exact arcWalk_mem _ _

/-- **The algorithm is admissible in the generated model.** -/
theorem strategy_admissible {n : ℕ} (hn : 3 ≤ n) :
    Admissible Models.parts_disk_search_byzantine (strategy n) := by
  refine ⟨show 1 ≤ n by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw r i
    exact (run_zero w i).trans hw.2.2.1.2.2.1.symm
  · intro w _ i
    exact (run_lip w i).speedBounded
  · intro w hw r i t ht
    have h : run n w i t ∈ w.domain := by
      rw [hw.2.2.1.2.1]; exact run_mem w i ht
    exact h
  · intro w w' _ _ _ r i s hne
    by_contra hno
    refine hne (run_causal (n := n) (w := w) (w' := w') (s := s) (fun j u h0 hu => ?_) i)
    by_contra hd
    exact hno ⟨j, u, h0, hu, hu, hd⟩
  · intro w _ i _
    refine ⟨fun t ht => ite_eq_left ht, fun t y hy => ?_⟩
    change (if run n w i t = w.hidden then some w.hidden else none) = some y at hy
    split_ifs at hy with h
    exact (Option.some.inj hy).symm
  · intro _ w r r' i t
    rfl
  · intro _ i
    rfl

/-! ## The exit is found and certified -/

/-- The deadline is two sectors after the time `1`. -/
theorem deadline_eq (n : ℕ) : 1 + 4 * Real.pi / (n : ℝ) = 1 + 2 * sector n := by
  unfold sector; ring

/-- With at most one liar, one of two robots is reliable. -/
theorem reliable_of_two {n : ℕ} {F : Finset ℕ} (hF : F.card ≤ 1) {i j : Fin n} (hij : i ≠ j) :
    i.val ∉ F ∨ j.val ∉ F := by
  by_contra h
  rw [not_or, not_not, not_not] at h
  exact hij (Fin.ext (Finset.card_le_one.mp hF _ h.1 _ h.2))

/-- **A reliable robot visits the exit by `1 + 4π/n`.** -/
theorem run_visits {n : ℕ} (hn : 3 ≤ n) {w : SearchInstance} (hF : w.faulty.card ≤ 1)
    (hx : w.hidden ∈ Metric.sphere (0 : E) 1) :
    ∃ (i : Fin n) (u : ℝ), i.val ∉ w.faulty ∧ 0 ≤ u ∧ u ≤ 1 + 2 * sector n ∧
      run n w i u = w.hidden := by
  by_cases hex : ∃ c t, First n w c t
  · obtain ⟨c, t, hc⟩ := hex
    by_cases hcF : c.val ∈ w.faulty
    · obtain ⟨i, hic, u, h0, hu, hi⟩ := react_covers hn c hc.1 hc.2.1 hx
      refine ⟨i, u, (reliable_of_two hF hic).resolve_right (not_not.mpr hcF), h0, hu, ?_⟩
      rw [run_first hc, hi]
    · refine ⟨c, 1 + t, hcF, by linarith [hc.1], by linarith [hc.2.1, sector_pos hn], ?_⟩
      have ha := hc.2.2.1
      unfold Announces message at ha
      rw [ite_eq_right hcF] at ha
      split_ifs at ha with h
      rw [run_first hc, react_before c c le_rfl, h]
  · obtain ⟨q, s, hs0, hs, hqs⟩ := exists_robot hn hx
    have hθ := sector_pos hn
    have hq : shift q (n - 1) ≠ q := by
      have := shift_ne q (show n - 1 < n by omega) (show 0 < n by omega) (by omega)
      rwa [shift_zero] at this
    rw [run_none (fun c t hc => hex ⟨c, t, hc⟩)]
    rcases reliable_of_two hF hq with h | h
    · exact ⟨_, 1 + (sector n + s), h, by linarith, by linarith, by rw [last_hits hn q hs0, hqs]⟩
    · exact ⟨q, 1 + s, h, by linarith, by linarith, by rw [base_at n q hs0, hqs]⟩

/-- A robot reliable in two instances with the same messages and different exits visits
neither exit. -/
theorem no_common_witness {n : ℕ} {w w' : SearchInstance} (hne : w'.hidden ≠ w.hidden)
    {i : Fin n} {u : ℝ} (hi : i.val ∉ w.faulty) (hi' : i.val ∉ w'.faulty)
    (hrun : run n w i u = run n w' i u)
    (hag : message (run n w) w i u = message (run n w') w' i u) :
    run n w i u ≠ w.hidden ∧ run n w i u ≠ w'.hidden := by
  unfold message at hag
  rw [ite_eq_right hi, ite_eq_right hi', ← hrun] at hag
  constructor
  · intro h
    rw [ite_eq_left h, ite_eq_right (by rw [h]; exact hne.symm)] at hag
    cases hag
  · intro h
    rw [ite_eq_right (by rw [h]; exact hne), ite_eq_left h] at hag
    cases hag

/-- The certification when the first announcement was made by a robot that is faulty in `w`. -/
theorem certify_first {n : ℕ} (hn : 3 ≤ n) {w w' : SearchInstance} (hF : w.faulty.card ≤ 1)
    (hF' : w'.faulty.card ≤ 1) (hx : w.hidden ∈ Metric.sphere (0 : E) 1)
    (hag : ∀ (j : Fin n) u, 0 ≤ u → u ≤ 1 + 2 * sector n →
      message (run n w) w j u = message (run n w') w' j u)
    {c : Fin n} {t : ℝ} (hc : First n w c t) (hc' : First n w' c t) (hcF : c.val ∈ w.faulty) :
    w'.hidden = w.hidden := by
  by_contra hne
  have hrun : ∀ i u, run n w i u = run n w' i u := fun i u => by
    rw [run_first hc, run_first hc']
  have hothers : ∀ i : Fin n, i ≠ c → i.val ∉ w.faulty := fun i hi =>
    (reliable_of_two hF hi).resolve_right (not_not.mpr hcF)
  by_cases hcF' : c.val ∈ w'.faulty
  · obtain ⟨i, hic, u, h0, hu, hi⟩ := react_covers hn c hc.1 hc.2.1 hx
    have hi' := (reliable_of_two hF' hic).resolve_right (not_not.mpr hcF')
    refine (no_common_witness hne (hothers i hic) hi' (hrun i u) (hag i u h0 hu)).1 ?_
    rw [run_first hc, hi]
  · have hy : circlePoint (angle n c + t) = w'.hidden := by
      have ha := hc'.2.2.1
      unfold Announces message at ha
      rw [ite_eq_right hcF'] at ha
      split_ifs at ha with h
      rw [← base_at n c hc.1, h]
    obtain ⟨i, j, hij, hic, hjc, ⟨u, h0, hu, hi⟩, ⟨v, k0, hv, hj⟩⟩ :=
      react_checks hn c hc.1 hc.2.1
    rcases reliable_of_two hF' hij with h | h
    · refine (no_common_witness hne (hothers i hic) h (hrun i u) (hag i u h0 hu)).2 ?_
      rw [run_first hc, hi, hy]
    · refine (no_common_witness hne (hothers j hjc) h (hrun j v) (hag j v k0 hv)).2 ?_
      rw [run_first hc, hj, hy]

/-- Without a first announcement: the robot of the sector of both exits is not the reliable
robot of `w` alone. -/
theorem certify_none {n : ℕ} (hn : 3 ≤ n) {w w' : SearchInstance} (hF : w.faulty.card ≤ 1)
    (hnone : ∀ c t, ¬ First n w c t) (hnone' : ∀ c t, ¬ First n w' c t)
    (hag : ∀ (j : Fin n) u, 0 ≤ u → u ≤ 1 + 2 * sector n →
      message (run n w) w j u = message (run n w') w' j u)
    {q p : Fin n} {s s' : ℝ} (hs0 : 0 ≤ s) (hs : s < sector n) (hs0' : 0 ≤ s') (hs' : s' < sector n)
    (hqs : circlePoint (angle n q + s) = w.hidden) (hqs' : circlePoint (angle n q + s') = w'.hidden)
    (hpq : p ≠ q) (hq : q.val ∉ w.faulty) (hp : p.val ∈ w.faulty) (hp' : p.val ∉ w'.faulty) :
    False := by
  have hθ := sector_pos hn
  have honly : ∀ j t, 0 ≤ t → t < sector n → Announces n w j t → j = q ∧ t = s := by
    intro j t h0 ht ha
    by_cases hj : j.val ∈ w.faulty
    · have hjp : j = p := Fin.ext (Finset.card_le_one.mp hF _ hj _ hp)
      subst hjp
      have h2 := hag j (1 + t) (by linarith) (by linarith)
      rw [run_none hnone, run_none hnone'] at h2
      unfold Announces at ha
      rw [h2] at ha
      unfold message at ha
      rw [ite_eq_right hp'] at ha
      split_ifs at ha with h
      rw [base_at n j h0, ← hqs'] at h
      exact absurd (sector_unique hn h0 ht hs0' hs' h).1 hpq
    · unfold Announces message at ha
      rw [ite_eq_right hj] at ha
      split_ifs at ha with h
      rw [base_at n j h0, ← hqs] at h
      exact sector_unique hn h0 ht hs0 hs h
  refine hnone q s ⟨hs0, hs, ?_, ?_, ?_⟩
  · unfold Announces message
    rw [ite_eq_right hq, ite_eq_left (by rw [base_at n q hs0, hqs]), base_at n q hs0, hqs]
  · intro j t' h0 hlt ha
    exact hlt.ne (honly j t' h0 (hlt.trans hs) ha).2
  · intro j hj ha
    exact hj.ne (honly j s hs0 hs ha).1

/-- **The transcript determines the exit by `1 + 4π/n`** (Theorem 3 of the paper, correctness):
two instances with at most one liar each and the same messages have the same exit. -/
theorem run_certifies {n : ℕ} (hn : 3 ≤ n) {w w' : SearchInstance} (hF : w.faulty.card ≤ 1)
    (hF' : w'.faulty.card ≤ 1) (hx : w.hidden ∈ Metric.sphere (0 : E) 1)
    (hx' : w'.hidden ∈ Metric.sphere (0 : E) 1)
    (hag : ∀ (j : Fin n) u, 0 ≤ u → u ≤ 1 + 2 * sector n →
      message (run n w) w j u = message (run n w') w' j u) : w'.hidden = w.hidden := by
  have hθ := sector_pos hn
  have hag' : ∀ (j : Fin n) u, 0 ≤ u → u ≤ 1 + 2 * sector n →
      message (run n w') w' j u = message (run n w) w j u := fun j u h0 hu => (hag j u h0 hu).symm
  by_cases hex : ∃ c t, First n w c t
  · obtain ⟨c, t, hc⟩ := hex
    have hc' : First n w' c t := hc.transfer hag (by linarith [hc.2.1])
    by_cases hcF : c.val ∈ w.faulty
    · exact certify_first hn hF hF' hx hag hc hc' hcF
    by_cases hcF' : c.val ∈ w'.faulty
    · exact (certify_first hn hF' hF hx' hag' hc' hc hcF').symm
    have h1 := hc.2.2.1
    have h2 := hc'.2.2.1
    unfold Announces message at h1 h2
    rw [ite_eq_right hcF] at h1
    rw [ite_eq_right hcF'] at h2
    split_ifs at h1 with e1
    split_ifs at h2 with e2
    rw [← e1, ← e2]
  · have hnone : ∀ c t, ¬ First n w c t := fun c t hc => hex ⟨c, t, hc⟩
    have hnone' : ∀ c t, ¬ First n w' c t := fun c t hc =>
      hnone c t (hc.transfer hag' (by linarith [hc.2.1]))
    by_contra hne
    obtain ⟨q, s, hs0, hs, hqs⟩ := exists_robot hn hx
    obtain ⟨q', s', hs0', hs', hqs'⟩ := exists_robot hn hx'
    -- every robot that visits one of the exits is faulty in one of the instances
    have hbad : ∀ (i : Fin n) (u : ℝ), 0 ≤ u → u ≤ 1 + 2 * sector n →
        (base n i u = w.hidden ∨ base n i u = w'.hidden) →
        i.val ∈ w.faulty ∨ i.val ∈ w'.faulty := by
      intro i u h0 hu hv
      by_contra hno
      rw [not_or] at hno
      have := no_common_witness hne hno.1 hno.2 (by rw [run_none hnone, run_none hnone'])
        (hag i u h0 hu)
      rw [run_none hnone] at this
      exact hv.elim this.1 this.2
    have b1 := hbad q (1 + s) (by linarith) (by linarith) (Or.inl (by rw [base_at n q hs0, hqs]))
    have b2 := hbad (shift q (n - 1)) (1 + (sector n + s)) (by linarith) (by linarith)
      (Or.inl (by rw [last_hits hn q hs0, hqs]))
    have b3 := hbad q' (1 + s') (by linarith) (by linarith)
      (Or.inr (by rw [base_at n q' hs0', hqs']))
    have b4 := hbad (shift q' (n - 1)) (1 + (sector n + s')) (by linarith) (by linarith)
      (Or.inr (by rw [last_hits hn q' hs0', hqs']))
    have huniq : ∀ {a b : Fin n}, a.val ∈ w.faulty → b.val ∈ w.faulty → a = b := fun ha hb =>
      Fin.ext (Finset.card_le_one.mp hF _ ha _ hb)
    have huniq' : ∀ {a b : Fin n}, a.val ∈ w'.faulty → b.val ∈ w'.faulty → a = b := fun ha hb =>
      Fin.ext (Finset.card_le_one.mp hF' _ ha _ hb)
    have hpv : ∀ a : Fin n, shift a (n - 1) ≠ a := fun a h => by
      have := shift_ne a (show n - 1 < n by omega) (show 0 < n by omega) (by omega)
      rw [shift_zero] at this
      exact this h
    have hqq : q' = q := by
      by_contra hd
      -- otherwise `q'` is the robot before `q` and `q` the robot before `q'`: two robots
      have key : q' = shift q (n - 1) ∧ q = shift q' (n - 1) := by
        rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2 <;> rcases b3 with b3 | b3 <;>
          rcases b4 with b4 | b4 <;>
          first
          | exact absurd (huniq b2 b1) (hpv q)
          | exact absurd (huniq' b2 b1) (hpv q)
          | exact absurd (huniq b4 b3) (hpv q')
          | exact absurd (huniq' b4 b3) (hpv q')
          | exact absurd (huniq b3 b1) hd
          | exact absurd (huniq' b3 b1) hd
          | exact ⟨huniq b3 b2, huniq' b1 b4⟩
          | exact ⟨huniq' b3 b2, huniq b1 b4⟩
      have e1 := congrArg Fin.val key.1
      have e2 := congrArg Fin.val key.2
      simp only [shift] at e1 e2
      have hq1 := q.isLt
      have hq2 := q'.isLt
      have m1 : ∀ a : ℕ, a < n → (a + (n - 1)) % n = if a = 0 then n - 1 else a - 1 := by
        intro a ha
        split_ifs with h0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [m1 _ hq1] at e1
      rw [m1 _ hq2] at e2
      split_ifs at e1 e2 <;> omega
    subst hqq
    have hp := hpv q'
    rcases b1 with b1 | b1
    · rcases b2 with b2 | b2
      · exact hp (huniq b2 b1)
      · -- `q'` is faulty in `w` only, the robot before it in `w'` only
        exact certify_none hn hF' hnone' hnone hag' hs0' hs' hs0 hs hqs' hqs hp
          (fun h => hp (huniq' b2 h)) b2 (fun h => hp (huniq h b1))
    · rcases b2 with b2 | b2
      · exact certify_none hn hF hnone hnone' hag hs0 hs hs0' hs' hqs hqs' hp
          (fun h => hp (huniq b2 h)) b2 (fun h => hp (huniq' h b1))
      · exact hp (huniq' b2 b1)

/-! ## The rows -/

/-- **[Georgiou2023OptimalCircle] Theorem 3**, over the generated model, for every team
`k ≥ 3`: one Byzantine robot, search with certification by `1 + 4π/k`. -/
theorem Georgiou2023OptimalCircle_disk_search_byzantine_0 :
    Claims.evacuation.obligation_Georgiou2023OptimalCircle_disk_search_byzantine_0_at_model := by
  intro k hk
  let A : Models.model_disk_search_byzantine.Algo := ⟨strategy k, strategy_admissible hk⟩
  obtain ⟨w₀, hw₀⟩ := admits_instanceOf_one _ _ A .disk (show 1 ≤ k by omega)
    (show 1 ≤ k by omega) rfl (disk_ok_instanceOf _ _) trivial (fun h => nomatch h)
  refine ⟨A, fun _ => rfl, trivial, trivial, ⟨w₀, hw₀, trivial⟩, fun w hw _ => ⟨?_, ?_⟩⟩
  · have hF : w.1.faulty.card ≤ 1 := w.2.card_faulty
    have hx : w.1.hidden ∈ Metric.sphere (0 : E) 1 := w.2.2.2.1.1
    have hθ := sector_pos hk
    obtain ⟨i, u, hi, h0, hu, hit⟩ := run_visits hk hF hx
    rw [← deadline_eq] at hu
    refine ⟨⟨i, u, hi, h0, hu, hit⟩, 1 + 4 * Real.pi / (k : ℝ), ?_, le_rfl, ?_⟩
    · rw [deadline_eq]; linarith
    · intro w' hok hF' hcons
      refine run_certifies hk hF hF' hx hok.1 (fun j v h0 hv => ?_)
      rw [← deadline_eq] at hv
      exact (hcons.2.1 j v h0 hv).symm
  · change (strategy k).dist.expect (fun _ => 1 + 4 * Real.pi / (k : ℝ)) ≤ _
    rw [SearchDistribution.expect_const]

/-- **The optimal time of `disk_search_byzantine`**: Theorem 3 for `k ≥ 3`, and Corollary 1
for `k ≥ 2`. -/
theorem optimal_time_disk_search_byzantine :
    Claims.evacuation.obligation_optimal_time_disk_search_byzantine_at_model :=
  ⟨Georgiou2023OptimalCircle_disk_search_byzantine_0,
    DiskFaultLower.lb_Georgiou2023OptimalCircle_disk_search_byzantine_0⟩

end MobilityMatters.Survey.Evacuation.RowsDiskSearchByzantine
