module

public import MobilityMatters.Survey.UniversalPatternFormation.ModelSanity
public import MobilityMatters.Plane.FrameDist
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Basic
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-!
# Universal pattern formation, variant `sequential`: the two rows over the generated model

Hub task 6152.  Source: [Flocchini2026Universal] (`papers/Flocchini2026Universal.pdf`),
Theorem 2 (p. 17, patterns of at least 5 points) and Theorem 3 (p. 20, patterns of 2 to 4 points):
UPF\* is solvable under a sequential scheduler by oblivious robots that agree on nothing, detect no
multiplicity and move non-rigidly.  Both rows of the variant say that one uniform program solves
every instance (`ModelSanity.obligation_Flocchini_iff_solver`,
`ModelSanity.obligation_optimal_colours_iff_solver`); `solver` is such a program.

| source | Lean name | status |
|---|---|---|
| Theorems 2 and 3, solvability of UPF\* for `2 ≤ |P| ≤ n`; row `obligation_Flocchini2026Universal_sequential_0` | `obligation_Flocchini2026Universal_sequential_0_at_model` | PROVED (by another algorithm; deviations 1-3) |
| survey: colours tight, "No colours"; row `obligation_optimal_colours_sequential` | `obligation_optimal_colours_sequential_at_model` | PROVED (the lower half `0 ≤ colours` is trivial) |
| the program solves every instance of `model_sequential` | `solver_solves` | PROVED |
| Theorem 2, at most `2(n+1)⌈ρ/δ⌉+2` epochs | — | NOT STATED (the row's time is `finite`) |
| Theorem 3, at most `2(n-2)⌈|q1q2|/δ⌉+2` epochs | — | NOT STATED (the row's time is `finite`) |
| Algorithms SqPF and SqPF' of the paper | — | NOT FORMALISED |

**Declared deviations.**
1. *The algorithm is not the paper's.*  SqPF and SqPF' are replaced by the rule `Mv` below, one rule
   for all pattern sizes.  The rows ask for a solver, so they do not depend on the choice; nothing is
   claimed about the correctness or the time of SqPF and SqPF'.
2. *The time.*  `Bound.finite` on the time is `True` in the generated model; what is proved is that
   every admitted run stops on the pattern after finitely many rounds, with no uniform bound.
3. *A stronger model.*  The adversary re-chooses every robot's frame, reflections included, at every
   activation (engine finding PE-frames-per-activation); the proof does not use any persistence.

**The rule.**  Let `S` be the pattern, `Q` the set of occupied points.  The program fixes a *hub*
`t ∈ S` and a short *tail vector* `w` (`Hub`): the points `t + l • w`, `0 < l ≤ 1`, are nearer than
`t` to every other point of `S`.
* `Q` is *ready* (`Ready`) when it holds a copy `σ(S)` and its other points lie on the tail of the
  copy.  The copy is unique (`copy_eq`, `hub_eq`: a copy through a tail point has a smaller sum of
  distances).  The robots of the copy stay, the robots of the tail walk to the hub.
* `Q` unready with `|Q| < |S|`: walk to a new point, so a robot that leaves a multiplicity adds one.
* `Q` unready with `|Q| = m ≥ |S|`: aim at a copy of `tgt m`, that is `S` and `m - |S|` tail points.
  Among the copies that already have two points in place (`Anc`), take the least number of misplaced
  points, and then the shortest unblocked walk from a misplaced point to a free target; when all
  walks are blocked, step sideways (`Best`).

**Why it stops on the pattern.**  Before readiness every move ends on a new point, so `|Q|` never
decreases, and it increases when the walker shared its point.  Otherwise the walker was alone and
the rank (misplaced points, blocked, whole units of the walk) decreases (`rk_step`), whatever ties
the robots break and wherever the adversary stops them.  So the run becomes ready
(`exists_ready`); then every robot of the tail reaches the hub, one unit at least per activation.
-/

namespace MobilityMatters.Survey.UniversalPatternFormation.RowsSequential

open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Specs (IsSimilarity)
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Survey.UniversalPatternFormation
open MobilityMatters.Survey.UniversalPatternFormation.Models
open Classical

noncomputable section

/-! ## Similarities and betweenness -/

/-- The composition of two similarities is a similarity. -/
theorem sim_comp {φ σ : P → P} (hφ : IsSimilarity φ) (hσ : IsSimilarity σ) :
    IsSimilarity (φ ∘ σ) := by
  obtain ⟨r, hr, hd⟩ := hφ
  obtain ⟨r', hr', hd'⟩ := hσ
  exact ⟨r * r', mul_pos hr hr', fun x y => by simp only [Function.comp, hd, hd']; ring⟩

/-- A similarity has an inverse, which is a similarity. -/
theorem sim_inverse {φ : P → P} (h : IsSimilarity φ) :
    ∃ ψ, IsSimilarity ψ ∧ (∀ x, ψ (φ x) = x) ∧ ∀ x, φ (ψ x) = x := by
  have hinj := isSimilarity_injective h
  obtain ⟨r, hr, hd⟩ := h
  have hs : Function.Surjective φ := by
    have hiso : Isometry (fun x => r⁻¹ • φ x) := by
      refine Isometry.of_dist_eq fun x y => ?_
      rw [dist_smul₀, hd, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), ← mul_assoc,
        inv_mul_cancel₀ hr.ne', one_mul]
    let E := (hiso.affineIsometryOfStrictConvexSpace).toAffineIsometryEquiv rfl
    intro y
    obtain ⟨x, hx⟩ := E.surjective (r⁻¹ • y)
    have h : r⁻¹ • φ x = r⁻¹ • y := hx
    exact ⟨x, smul_right_injective P (inv_ne_zero hr.ne') h⟩
  choose ψ hψ using hs
  refine ⟨ψ, ⟨r⁻¹, inv_pos.2 hr, fun x y => ?_⟩, fun x => hinj (hψ _), hψ⟩
  have h1 := hd (ψ x) (ψ y)
  rw [hψ, hψ] at h1
  rw [h1, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]

/-- Two distinct points can be sent to two distinct points by a similarity. -/
theorem sim_exists {a b p q : P} (hab : a ≠ b) (hpq : p ≠ q) :
    ∃ σ, IsSimilarity σ ∧ σ a = p ∧ σ b = q := by
  let e : ℂ ≃ₗᵢ[ℝ] P := Complex.orthonormalBasisOneI.repr
  let k : ℂ := (e.symm q - e.symm p) / (e.symm b - e.symm a)
  have h1 : e.symm b - e.symm a ≠ 0 := sub_ne_zero.2 (e.symm.injective.ne hab.symm)
  have h2 : e.symm q - e.symm p ≠ 0 := sub_ne_zero.2 (e.symm.injective.ne hpq.symm)
  refine ⟨fun x => e (e.symm p + k * (e.symm x - e.symm a)),
    ⟨‖k‖, norm_pos_iff.2 (div_ne_zero h2 h1), fun x y => ?_⟩, ?_, ?_⟩
  · have h3 : e.symm p + k * (e.symm x - e.symm a) - (e.symm p + k * (e.symm y - e.symm a)) =
        k * (e.symm x - e.symm y) := by ring
    rw [e.dist_map, dist_eq_norm, h3, norm_mul, ← dist_eq_norm, e.symm.dist_map]
  · simp
  · simp only [k]
    rw [div_mul_cancel₀ _ h1]
    simp

/-- `w` lies on the segment from `x` to `y`, said with distances. -/
def Btw (x w y : P) : Prop := dist x w + dist w y = dist x y

/-- A similarity preserves and reflects betweenness. -/
theorem btw_im {φ : P → P} (h : IsSimilarity φ) (x w y : P) :
    Btw (φ x) (φ w) (φ y) ↔ Btw x w y := by
  obtain ⟨r, hr, hd⟩ := h
  simp only [Btw, hd, ← mul_add]
  exact ⟨fun h => mul_left_cancel₀ hr.ne' h, fun h => by rw [h]⟩

/-- A point between `x` and `y` is `x + s • (y - x)` with `0 ≤ s ≤ 1`. -/
theorem btw_param {x z y : P} (h : Btw x z y) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ z = x + s • (y - x) := by
  obtain ⟨s, hs, hz⟩ := dist_add_dist_eq_iff.1 h
  refine ⟨s, hs.1, hs.2, ?_⟩
  rw [← hz, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]

/-- If `x'` is between `x` and `y`, and `p` between `x'` and `y`, then `p` is between `x` and `y`. -/
theorem btw_trans {x x' p y : P} (h : Btw x x' y) (h' : Btw x' p y) : Btw x p y := by
  unfold Btw at *
  have h1 := dist_triangle x x' p
  have h2 := dist_triangle x p y
  linarith

/-! ## A sideways step that no robot blocks -/

/-- All small enough positive numbers differ from a given number. -/
theorem exists_small_ne (r : ℝ) : ∃ ε > 0, ∀ s : ℝ, 0 < s → s ≤ ε → s ≠ r := by
  by_cases h : 0 < r
  · exact ⟨r / 2, by linarith, fun s _ hs => by intro h'; linarith⟩
  · exact ⟨1, one_pos, fun s h0 _ => by intro h'; linarith⟩

/-- The point of the sideways ray: `x` moved by `s` times the quarter turn of `τ - x`. -/
def side (x τ : P) (s : ℝ) : P := x + s • (!₂[-(τ 1 - x 1), τ 0 - x 0] : P)

/-- The first coordinate of a sideways point. -/
theorem side_zero_coord (x τ : P) (s : ℝ) : side x τ s 0 = x 0 - s * (τ 1 - x 1) := by
  simp [side]; ring

/-- The second coordinate of a sideways point. -/
theorem side_one_coord (x τ : P) (s : ℝ) : side x τ s 1 = x 1 + s * (τ 0 - x 0) := by
  simp [side]

/-- The squared distance of two distinct points, in coordinates, is positive. -/
theorem normSq_pos {x τ : P} (h : τ ≠ x) : 0 < (τ 0 - x 0) ^ 2 + (τ 1 - x 1) ^ 2 := by
  by_contra hc
  apply h
  have h0 : τ 0 - x 0 = 0 := by nlinarith [sq_nonneg (τ 0 - x 0), sq_nonneg (τ 1 - x 1)]
  have h1 : τ 1 - x 1 = 0 := by nlinarith [sq_nonneg (τ 0 - x 0), sq_nonneg (τ 1 - x 1)]
  ext i
  fin_cases i
  · exact sub_eq_zero.1 h0
  · exact sub_eq_zero.1 h1

/-- Small sideways steps avoid the point `p`, and `p` does not block the way from them to `τ`. -/
theorem side_one_point {x τ p : P} (hτ : τ ≠ x) (hp : p ≠ τ) :
    ∃ ε > 0, ∀ s : ℝ, 0 < s → s ≤ ε → side x τ s ≠ p ∧ ¬ Btw (side x τ s) p τ := by
  have hn := normSq_pos hτ
  have hm := normSq_pos hp
  obtain ⟨ε₁, h1, H1⟩ := exists_small_ne
    (((p 1 - x 1) * (τ 0 - x 0) - (p 0 - x 0) * (τ 1 - x 1)) /
      ((τ 0 - x 0) ^ 2 + (τ 1 - x 1) ^ 2))
  obtain ⟨ε₂, h2, H2⟩ := exists_small_ne
    (((x 0 - τ 0) * (p 1 - τ 1) - (x 1 - τ 1) * (p 0 - τ 0)) /
      ((τ 1 - x 1) * (p 1 - τ 1) + (τ 0 - x 0) * (p 0 - τ 0)))
  refine ⟨min ε₁ ε₂, lt_min h1 h2, fun s h0 hs => ⟨fun h => ?_, fun h => ?_⟩⟩
  · apply H1 s h0 (hs.trans (min_le_left _ _))
    rw [eq_div_iff hn.ne', ← h, side_zero_coord, side_one_coord]
    ring
  · apply H2 s h0 (hs.trans (min_le_right _ _))
    obtain ⟨r, -, -, hr⟩ := btw_param h
    have e0 : p 0 = side x τ s 0 + r * (τ 0 - side x τ s 0) := by
      conv_lhs => rw [hr]
      simp
    have e1 : p 1 = side x τ s 1 + r * (τ 1 - side x τ s 1) := by
      conv_lhs => rw [hr]
      simp
    have hc : (side x τ s 0 - τ 0) * (p 1 - τ 1) - (side x τ s 1 - τ 1) * (p 0 - τ 0) = 0 := by
      rw [e0, e1]; ring
    rw [side_zero_coord, side_one_coord] at hc
    have hB : (τ 1 - x 1) * (p 1 - τ 1) + (τ 0 - x 0) * (p 0 - τ 0) ≠ 0 := by
      intro hB
      have hA : (x 0 - τ 0) * (p 1 - τ 1) - (x 1 - τ 1) * (p 0 - τ 0) = 0 := by
        linear_combination hc + s * hB
      have : ((τ 0 - x 0) ^ 2 + (τ 1 - x 1) ^ 2) * ((p 0 - τ 0) ^ 2 + (p 1 - τ 1) ^ 2) = 0 := by
        linear_combination ((τ 1 - x 1) * (p 1 - τ 1) + (τ 0 - x 0) * (p 0 - τ 0)) * hB +
          ((x 0 - τ 0) * (p 1 - τ 1) - (x 1 - τ 1) * (p 0 - τ 0)) * hA
      exact (mul_pos hn hm).ne' this
    rw [eq_div_iff hB]
    linear_combination -hc

/-- **The sideways step**: from `x` there is a step that meets no occupied point and all of whose
stopping points see the free target `τ` unblocked. -/
theorem exists_side (Q : Finset P) {x τ : P} (hx : x ∈ Q) (hτ : τ ∉ Q) :
    ∃ y, y ≠ x ∧ (∀ p ∈ Q, Btw x p y → p = x) ∧
      ∀ z, Btw x z y → z ≠ x → ∀ p ∈ Q, ¬ Btw z p τ := by
  have hne : τ ≠ x := fun h => hτ (h ▸ hx)
  have key : ∀ R : Finset P, τ ∉ R → ∃ ε > 0, ∀ p ∈ R, ∀ s : ℝ, 0 < s → s ≤ ε →
      side x τ s ≠ p ∧ ¬ Btw (side x τ s) p τ := by
    intro R
    induction R using Finset.induction_on with
    | empty => exact fun _ => ⟨1, one_pos, by simp⟩
    | insert a R _ ih =>
      intro h
      rw [Finset.mem_insert, not_or] at h
      obtain ⟨ε₁, h1, H1⟩ := ih h.2
      obtain ⟨ε₂, h2, H2⟩ := side_one_point hne (Ne.symm h.1)
      refine ⟨min ε₁ ε₂, lt_min h1 h2, fun p hp s h0 hs => ?_⟩
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact H2 s h0 (hs.trans (min_le_right _ _))
      · exact H1 p hp s h0 (hs.trans (min_le_left _ _))
  obtain ⟨ε, hε, H⟩ := key Q hτ
  have par : ∀ z, Btw x z (side x τ ε) → z ≠ x → ∃ s, 0 < s ∧ s ≤ ε ∧ z = side x τ s := by
    intro z hz hzx
    obtain ⟨r, h0, h1, hr⟩ := btw_param hz
    have hz' : z = side x τ (r * ε) := by
      rw [hr]; simp only [side, add_sub_cancel_left, smul_smul]
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact hzx (by rw [hr]; simp)
    exact ⟨r * ε, mul_pos (lt_of_le_of_ne h0 hr0.symm) hε, by nlinarith, hz'⟩
  refine ⟨side x τ ε, (H x hx ε hε le_rfl).1, fun p hp hb => ?_, fun z hz hzx p hp => ?_⟩
  · by_contra hpx
    obtain ⟨s, h0, hs, rfl⟩ := par p hb hpx
    exact (H _ hp s h0 hs).1 rfl
  · obtain ⟨s, h0, hs, rfl⟩ := par z hz hzx
    exact (H p hp s h0 hs).2

/-! ## The hub and the tail of a pattern -/

/-- `t` is the **hub** of the pattern `S` and `w` its **tail vector**: the tail
`t + l • w` (`0 < l ≤ 1`) is short with respect to the distances of `S`, and every tail point is
closer than `t` to every other pattern point. -/
structure Hub (S : Finset P) (t w : P) : Prop where
  mem : t ∈ S
  ne : w ≠ 0
  short : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → 2 * ‖w‖ < dist s s'
  closer : ∀ l : ℝ, 0 < l → l ≤ 1 → ∀ s ∈ S, s ≠ t → dist (t + l • w) s < dist t s

/-- Every pattern of at least two points has a hub and a tail vector. -/
theorem exists_hub {S : Finset P} (hS : 1 < S.card) : ∃ t w, Hub S t w := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hS
  obtain ⟨t, ht, hmax⟩ := S.exists_max_image (fun s => dist s a) ⟨a, ha⟩
  have hD : 0 < dist t a := lt_of_lt_of_le (dist_pos.2 hab.symm) (hmax b hb)
  obtain ⟨⟨u, v⟩, huv, hmin⟩ := S.offDiag.exists_min_image (fun x => dist x.1 x.2)
    ⟨(a, b), Finset.mem_offDiag.2 ⟨ha, hb, hab⟩⟩
  have hμ : 0 < dist u v := dist_pos.2 (Finset.mem_offDiag.1 huv).2.2
  have hle : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → dist u v ≤ dist s s' := fun s hs s' hs' h =>
    hmin (s, s') (Finset.mem_offDiag.2 ⟨hs, hs', h⟩)
  have hta : t ≠ a := dist_pos.1 hD
  have hμD := hle t ht a ha hta
  set μ := dist u v
  set D := dist t a
  have hε : 0 < μ ^ 2 / (4 * D ^ 2) := by positivity
  have hεD : μ ^ 2 / (4 * D ^ 2) * D ^ 2 = μ ^ 2 / 4 := by field_simp
  set ε := μ ^ 2 / (4 * D ^ 2)
  have hnb : ‖a - t‖ = D := by rw [← dist_eq_norm, dist_comm]
  refine ⟨t, ε • (a - t), ht, smul_ne_zero hε.ne' (sub_ne_zero.2 hta.symm), ?_, ?_⟩
  · intro s hs s' hs' h
    refine lt_of_lt_of_le ?_ (hle s hs s' hs' h)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε, hnb]
    have : 2 * (ε * D) * D < μ * D := by nlinarith
    exact lt_of_mul_lt_mul_right this hD.le
  · intro l h0 h1 s hs hst
    have e1 : t + l • ε • (a - t) - s = (t - s) + (l * ε) • (a - t) := by rw [smul_smul]; abel
    have e2 : s - a = -((t - s) + (a - t)) := by abel
    have hm := hmax s hs
    have hm2 : ‖(t - s) + (a - t)‖ ^ 2 ≤ D ^ 2 := by
      have : ‖(t - s) + (a - t)‖ ≤ D := by rw [← norm_neg, ← e2, ← dist_eq_norm]; exact hm
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
    rw [norm_add_sq_real, hnb] at hm2
    have hs2 : μ ^ 2 ≤ ‖t - s‖ ^ 2 := by
      have := hle t ht s hs (Ne.symm hst)
      rw [dist_eq_norm] at this
      exact pow_le_pow_left₀ hμ.le this 2
    rw [dist_eq_norm, dist_eq_norm, e1]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [norm_add_sq_real, inner_smul_right, norm_smul, hnb, mul_pow, Real.norm_eq_abs, sq_abs]
    have hle0 : 0 < l * ε := mul_pos h0 hε
    have h5 : l * ε * D ^ 2 ≤ μ ^ 2 / 4 := by
      have : l * (ε * D ^ 2) ≤ 1 * (ε * D ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      rw [mul_assoc]; linarith
    have h6 : l * ε * D ^ 2 < ‖t - s‖ ^ 2 := by
      have : 0 < μ ^ 2 := by positivity
      linarith
    nlinarith [mul_lt_mul_of_pos_left h6 hle0, mul_le_mul_of_nonneg_left hm2 hle0.le]

variable (S : Finset P) (t w : P)

/-- `σ` **witnesses** that `Q` is ready: `Q` contains the copy `σ(S)` of the pattern, and every
other point of `Q` lies on the tail of the copy. -/
def Wit (Q : Finset P) (σ : P → P) : Prop :=
  IsSimilarity σ ∧ (∀ s ∈ S, σ s ∈ Q) ∧
    ∀ q ∈ Q, (∃ s ∈ S, q = σ s) ∨ ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ q = σ (t + l • w)

/-- `Q` is **ready**: a copy of the pattern, and possibly points on the tail of the copy. -/
def Ready (Q : Finset P) : Prop := ∃ σ, Wit S t w Q σ

/-- The auxiliary pattern of `m` points: `S` and `m - |S|` points of the tail. -/
def tgt (m : ℕ) : Finset P :=
  S ∪ (Finset.range (m - S.card)).image (fun j : ℕ => t + ((j : ℝ) + 1)⁻¹ • w)

variable {S t w}

/-- The tail points are not pattern points. -/
theorem tail_notMem (H : Hub S t w) {l : ℝ} (h0 : 0 < l) (h1 : l ≤ 1) : t + l • w ∉ S := by
  intro h
  have hw : 0 < ‖w‖ := norm_pos_iff.2 H.ne
  have hd : dist t (t + l • w) = l * ‖w‖ := by
    rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_pos h0]
  have hne : t ≠ t + l • w := dist_pos.1 (by rw [hd]; positivity)
  have := H.short t H.mem _ h hne
  rw [hd] at this
  nlinarith

/-- A point of the auxiliary pattern is a pattern point or a tail point. -/
theorem mem_tgt {m : ℕ} {p : P} (h : p ∈ tgt S t w m) :
    p ∈ S ∨ ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ p = t + l • w := by
  rcases Finset.mem_union.1 h with h | h
  · exact Or.inl h
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    exact Or.inr ⟨_, by positivity, inv_le_one_of_one_le₀ (by linarith), rfl⟩

/-- The auxiliary pattern of `m ≥ |S|` points has `m` points. -/
theorem card_tgt (H : Hub S t w) {m : ℕ} (hm : S.card ≤ m) : (tgt S t w m).card = m := by
  rw [tgt, Finset.card_union_of_disjoint, Finset.card_image_of_injective, Finset.card_range]
  · omega
  · intro i j h
    have h1 := smul_left_injective ℝ H.ne (add_left_cancel h)
    have h2 := inv_injective h1
    exact_mod_cast add_right_cancel h2
  · rw [Finset.disjoint_right]
    intro p hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    exact tail_notMem H (by positivity) (inv_le_one_of_one_le₀ (by linarith))

/-- A copy of an auxiliary pattern is ready. -/
theorem ready_of_image {m : ℕ} {σ : P → P} (hσ : IsSimilarity σ) :
    Ready S t w ((tgt S t w m).image σ) := by
  refine ⟨σ, hσ, fun s hs => Finset.mem_image_of_mem _ (Finset.mem_union_left _ hs), ?_⟩
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
  rcases mem_tgt hp with h | ⟨l, h0, h1, rfl⟩
  · exact Or.inl ⟨p, h, rfl⟩
  · exact Or.inr ⟨l, h0, h1, rfl⟩

/-! ## The copy in a ready set is unique -/

/-- The sum of the distances of the ordered pairs of points of `X`. -/
def spread (X : Finset P) : ℝ := ∑ x ∈ X, ∑ y ∈ X, dist x y

/-- A similarity of ratio `r` multiplies the sum of the distances by `r`. -/
theorem spread_image {σ : P → P} {r : ℝ} (hr : 0 < r)
    (hd : ∀ x y, dist (σ x) (σ y) = r * dist x y) (X : Finset P) :
    spread (X.image σ) = r * spread X := by
  have hi : Function.Injective σ := isSimilarity_injective ⟨r, hr, hd⟩
  simp only [spread, Finset.sum_image hi.injOn, hd, Finset.mul_sum]

/-- The sum of the distances after adding one point. -/
theorem spread_insert {e : P} {A : Finset P} (he : e ∉ A) :
    spread (insert e A) = spread A + 2 * ∑ a ∈ A, dist e a := by
  simp only [spread, Finset.sum_insert he, Finset.sum_add_distrib, dist_self]
  simp only [dist_comm _ e]
  ring

/-- Of two copies in a ready set, the one of the larger ratio is contained in the other: a copy that
uses a tail point has a smaller sum of distances. -/
theorem copy_sub (H : Hub S t w) (hS : 1 < S.card) {Q : Finset P} {σ σ' : P → P} {r r' : ℝ}
    (hr : 0 < r) (hd : ∀ x y, dist (σ x) (σ y) = r * dist x y)
    (hr' : 0 < r') (hd' : ∀ x y, dist (σ' x) (σ' y) = r' * dist x y)
    (h : Wit S t w Q σ) (h' : Wit S t w Q σ') (hrr : r ≤ r') : S.image σ' ⊆ S.image σ := by
  intro q hq
  obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.1 hq
  rcases h.2.2 _ (h'.2.1 s₁ hs₁) with ⟨s, hs, he⟩ | ⟨l, l0, l1, he⟩
  · exact Finset.mem_image.2 ⟨s, hs, he.symm⟩
  exfalso
  have hi := isSimilarity_injective h.1
  have hi' := isSimilarity_injective h'.1
  have hw : 0 < ‖w‖ := norm_pos_iff.2 H.ne
  have htail : ∀ l₁ l₂ : ℝ, 0 ≤ l₁ → l₁ ≤ 1 → 0 ≤ l₂ → l₂ ≤ 1 →
      dist (σ (t + l₁ • w)) (σ (t + l₂ • w)) ≤ r * ‖w‖ := by
    intro l₁ l₂ a b c d
    rw [hd, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    have : |l₁ - l₂| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    exact mul_le_mul_of_nonneg_left (by nlinarith) hr.le
  have hfar : ∀ s ∈ S.erase s₁, ∀ l₂ : ℝ, 0 ≤ l₂ → l₂ ≤ 1 → σ' s ≠ σ (t + l₂ • w) := by
    intro s hs l₂ c d heq
    rw [Finset.mem_erase] at hs
    have h1 := H.short s hs.2 s₁ hs₁ hs.1
    have h2 := htail l₂ l c d l0.le l1
    rw [← heq, ← he, hd'] at h2
    have h3 : r' * (2 * ‖w‖) < r' * dist s s₁ := mul_lt_mul_of_pos_left h1 hr'
    nlinarith
  have hsub : (S.erase s₁).image σ' ⊆ (S.erase t).image σ := by
    intro q hq
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hq
    rcases h.2.2 _ (h'.2.1 s (Finset.mem_of_mem_erase hs)) with ⟨s', hs', he'⟩ | ⟨l₂, a, b, he'⟩
    · refine Finset.mem_image.2 ⟨s', Finset.mem_erase.2 ⟨?_, hs'⟩, he'.symm⟩
      rintro rfl
      exact hfar s hs 0 le_rfl zero_le_one (by simpa using he')
    · exact absurd he' (hfar s hs l₂ a.le b)
  have hA : (S.erase s₁).image σ' = (S.erase t).image σ := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injective _ hi, Finset.card_image_of_injective _ hi',
      Finset.card_erase_of_mem H.mem, Finset.card_erase_of_mem hs₁]
  have e1 : S.image σ = insert (σ t) ((S.erase t).image σ) := by
    rw [← Finset.image_insert, Finset.insert_erase H.mem]
  have e2 : S.image σ' = insert (σ' s₁) ((S.erase t).image σ) := by
    rw [← hA, ← Finset.image_insert, Finset.insert_erase hs₁]
  have n1 : σ t ∉ (S.erase t).image σ := by
    intro h; obtain ⟨s, hs, hh⟩ := Finset.mem_image.1 h
    exact (Finset.mem_erase.1 hs).1 (hi hh)
  have n2 : σ' s₁ ∉ (S.erase t).image σ := by
    rw [← hA]; intro h; obtain ⟨s, hs, hh⟩ := Finset.mem_image.1 h
    exact (Finset.mem_erase.1 hs).1 (hi' hh)
  have w1 := spread_image hr hd S
  have w2 := spread_image hr' hd' S
  rw [e1, spread_insert n1] at w1
  rw [e2, spread_insert n2] at w2
  have hne : ((S.erase t).image σ).Nonempty := by
    rw [Finset.image_nonempty, ← Finset.card_pos, Finset.card_erase_of_mem H.mem]; omega
  have hlt : ∑ a ∈ (S.erase t).image σ, dist (σ' s₁) a <
      ∑ a ∈ (S.erase t).image σ, dist (σ t) a := by
    refine Finset.sum_lt_sum_of_nonempty hne fun a ha => ?_
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha
    rw [Finset.mem_erase] at hs
    rw [he, hd, hd]
    exact mul_lt_mul_of_pos_left (H.closer l l0 l1 s hs.2 hs.1) hr
  have hsp : 0 ≤ spread S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => dist_nonneg
  have := mul_le_mul_of_nonneg_right hrr hsp
  linarith

/-- **The copy of the pattern in a ready set is unique** (as a set of points). -/
theorem copy_eq (H : Hub S t w) (hS : 1 < S.card) {Q : Finset P} {σ σ' : P → P}
    (h : Wit S t w Q σ) (h' : Wit S t w Q σ') : S.image σ' = S.image σ := by
  have hc : (S.image σ').card = (S.image σ).card := by
    rw [Finset.card_image_of_injective _ (isSimilarity_injective h.1),
      Finset.card_image_of_injective _ (isSimilarity_injective h'.1)]
  obtain ⟨r, hr, hd⟩ := h.1
  obtain ⟨r', hr', hd'⟩ := h'.1
  rcases le_total r r' with hrr | hrr
  · exact Finset.eq_of_subset_of_card_le (copy_sub H hS hr hd hr' hd' h h' hrr) hc.ge
  · exact (Finset.eq_of_subset_of_card_le (copy_sub H hS hr' hd' hr hd h' h hrr) hc.le).symm

/-- When a ready set has a point outside the copy, all witnesses agree on the hub. -/
theorem hub_eq (H : Hub S t w) (hS : 1 < S.card) {Q : Finset P} {σ σ' : P → P}
    (h : Wit S t w Q σ) (h' : Wit S t w Q σ') {q : P} (hq : q ∈ Q) (hn : q ∉ S.image σ) :
    σ' t = σ t := by
  have hE := copy_eq H hS h h'
  have hn' : q ∉ S.image σ' := by rw [hE]; exact hn
  have tl : ∀ {ρ : P → P}, Wit S t w Q ρ → q ∉ S.image ρ → ∀ {r : ℝ}, 0 < r →
      (∀ x y, dist (ρ x) (ρ y) = r * dist x y) → dist q (ρ t) ≤ r * ‖w‖ := by
    intro ρ hρ hqn r hr hd
    rcases hρ.2.2 q hq with ⟨s, hs, he⟩ | ⟨l, l0, l1, he⟩
    · exact absurd (Finset.mem_image.2 ⟨s, hs, he.symm⟩) hqn
    · rw [he, hd, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos l0]
      exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg w]) hr.le
  have m1 : σ' t ∈ S.image σ := hE ▸ Finset.mem_image_of_mem _ H.mem
  have m2 : σ t ∈ S.image σ' := hE.symm ▸ Finset.mem_image_of_mem _ H.mem
  obtain ⟨s, hs, e⟩ := Finset.mem_image.1 m1
  obtain ⟨s', hs', e'⟩ := Finset.mem_image.1 m2
  obtain ⟨r, hr, hd⟩ := h.1
  obtain ⟨r', hr', hd'⟩ := h'.1
  have b1 := tl h hn hr hd
  have b2 := tl h' hn' hr' hd'
  by_contra hne
  have hst : s ≠ t := by rintro rfl; exact hne e.symm
  have hst' : s' ≠ t := by rintro rfl; exact hne e'
  have c1 := mul_lt_mul_of_pos_left (H.short s hs t H.mem hst) hr
  have c2 := mul_lt_mul_of_pos_left (H.short s' hs' t H.mem hst') hr'
  rw [← hd, e] at c1
  rw [← hd', e', dist_comm] at c2
  have := dist_triangle_left (σ' t) (σ t) q
  linarith

/-! ## The rule -/

variable (S t w)

/-- No occupied point other than `q` lies on the segment from `q` to `τ`. -/
def Free (Q : Finset P) (q τ : P) : Prop := ∀ p ∈ Q, Btw q p τ → p = q

/-- `σ` is **anchored** in `Q`: it sends two points of the auxiliary pattern of `|Q|` points to
points of `Q`. -/
def Anc (Q : Finset P) (σ : P → P) : Prop :=
  IsSimilarity σ ∧ ∃ a ∈ tgt S t w Q.card, ∃ b ∈ tgt S t w Q.card, a ≠ b ∧ σ a ∈ Q ∧ σ b ∈ Q

/-- The number of points of `Q` outside the copy `σ` of the auxiliary pattern. -/
def miss (Q : Finset P) (σ : P → P) : ℕ := (Q \ (tgt S t w Q.card).image σ).card

/-- The least number of misplaced points over the anchored copies. -/
def lvl (Q : Finset P) : ℕ := sInf {u | ∃ σ, Anc S t w Q σ ∧ miss S t w Q σ = u}

/-- `q` is a misplaced point and `τ` a free target of a copy with the least number of misplaced
points. -/
def Cand (Q : Finset P) (q τ : P) : Prop :=
  ∃ σ, Anc S t w Q σ ∧ miss S t w Q σ = lvl S t w Q ∧ q ∈ Q ∧
    q ∉ (tgt S t w Q.card).image σ ∧ τ ∈ (tgt S t w Q.card).image σ ∧ τ ∉ Q

/-- Some candidate walk is not blocked by an occupied point. -/
def HasFree (Q : Finset P) : Prop := ∃ q τ, Cand S t w Q q τ ∧ Free Q q τ

/-- **The walk of the forming phase**: the shortest unblocked candidate walk; when all are
blocked, a sideways step after which the walk is unblocked. -/
def Best (Q : Finset P) (x y : P) : Prop :=
  (Cand S t w Q x y ∧ Free Q x y ∧
      ∀ q τ, Cand S t w Q q τ → Free Q q τ → dist x y ≤ dist q τ) ∨
    (¬ HasFree S t w Q ∧ y ≠ x ∧ Free Q x y ∧
      ∃ τ, Cand S t w Q x τ ∧ ∀ z, Btw x z y → z ≠ x → ∀ p ∈ Q, ¬ Btw z p τ)

/-- **The rule**: the robot at `x` in the occupied set `Q` may walk to `y`.  In a ready set the
points outside the copy walk to its hub; with fewer points than the pattern, a robot walks to a
fresh point; otherwise the forming phase. -/
def Mv (Q : Finset P) (x y : P) : Prop :=
  (∃ σ, Wit S t w Q σ ∧ x ∉ S.image σ ∧ y = σ t) ∨
    (¬ Ready S t w Q ∧ Q.card < S.card ∧ y ≠ x ∧ Free Q x y) ∨
      (¬ Ready S t w Q ∧ S.card ≤ Q.card ∧ Best S t w Q x y)

/-! ## The rule commutes with the similarities -/

variable {S t w}

/-- Membership in the image under a similarity. -/
theorem mem_im {φ : P → P} (h : IsSimilarity φ) {Q : Finset P} {x : P} :
    φ x ∈ Q.image φ ↔ x ∈ Q := (isSimilarity_injective h).mem_finset_image

/-- A similarity keeps the number of points. -/
theorem card_im {φ : P → P} (h : IsSimilarity φ) (Q : Finset P) : (Q.image φ).card = Q.card :=
  Finset.card_image_of_injective _ (isSimilarity_injective h)

/-- Witnesses are carried by similarities. -/
theorem wit_im {φ : P → P} (h : IsSimilarity φ) {Q : Finset P} {σ : P → P}
    (hW : Wit S t w Q σ) : Wit S t w (Q.image φ) (φ ∘ σ) := by
  refine ⟨sim_comp h hW.1, fun s hs => (mem_im h).2 (hW.2.1 s hs), fun q hq => ?_⟩
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
  rcases hW.2.2 p hp with ⟨s, hs, rfl⟩ | ⟨l, l0, l1, rfl⟩
  · exact Or.inl ⟨s, hs, rfl⟩
  · exact Or.inr ⟨l, l0, l1, rfl⟩

/-- The image under a similarity and then under its inverse. -/
theorem im_inv {φ ψ : P → P} (hl : ∀ x, ψ (φ x) = x) (Q : Finset P) :
    (Q.image φ).image ψ = Q := by
  rw [Finset.image_image]
  have : ψ ∘ φ = id := funext hl
  rw [this, Finset.image_id]

/-- Readiness is invariant under similarities. -/
theorem ready_im {φ : P → P} (h : IsSimilarity φ) {Q : Finset P} :
    Ready S t w (Q.image φ) ↔ Ready S t w Q := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨ψ, hψ, hl, -⟩ := sim_inverse h
    have := wit_im hψ hσ
    rw [im_inv hl] at this
    exact ⟨_, this⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨_, wit_im h hσ⟩

/-- Being unblocked is invariant under similarities. -/
theorem free_im {φ : P → P} (h : IsSimilarity φ) {Q : Finset P} {x y : P} :
    Free (Q.image φ) (φ x) (φ y) ↔ Free Q x y := by
  constructor
  · intro H p hp hb
    exact isSimilarity_injective h (H _ ((mem_im h).2 hp) ((btw_im h _ _ _).2 hb))
  · intro H q hq hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    rw [H p hp ((btw_im h _ _ _).1 hb)]

/-- Anchored copies are carried by similarities. -/
theorem anc_im {φ : P → P} (h : IsSimilarity φ) {Q : Finset P} {σ : P → P}
    (hA : Anc S t w Q σ) : Anc S t w (Q.image φ) (φ ∘ σ) := by
  obtain ⟨hs, a, ha, b, hb, hab, h1, h2⟩ := hA
  refine ⟨sim_comp h hs, a, ?_, b, ?_, hab, (mem_im h).2 h1, (mem_im h).2 h2⟩ <;>
    rwa [card_im h]

/-- The number of misplaced points is invariant under similarities. -/
theorem miss_im {φ : P → P} (h : IsSimilarity φ) (Q : Finset P) (σ : P → P) :
    miss S t w (Q.image φ) (φ ∘ σ) = miss S t w Q σ := by
  unfold miss
  rw [card_im h, ← Finset.image_image, ← Finset.image_sdiff _ _ (isSimilarity_injective h),
    card_im h]

/-- The least number of misplaced points is invariant under similarities. -/
theorem lvl_im {φ : P → P} (h : IsSimilarity φ) (Q : Finset P) :
    lvl S t w (Q.image φ) = lvl S t w Q := by
  have key : ∀ {ρ : P → P}, IsSimilarity ρ → ∀ R : Finset P,
      {u | ∃ σ, Anc S t w R σ ∧ miss S t w R σ = u} ⊆
        {u | ∃ σ, Anc S t w (R.image ρ) σ ∧ miss S t w (R.image ρ) σ = u} := by
    rintro ρ hρ R u ⟨σ, hA, hm⟩
    exact ⟨ρ ∘ σ, anc_im hρ hA, by rw [miss_im hρ, hm]⟩
  obtain ⟨ψ, hψ, hl, -⟩ := sim_inverse h
  have h2 := key hψ (Q.image φ)
  rw [im_inv hl] at h2
  exact congrArg sInf (Set.Subset.antisymm h2 (key h Q))

/-- Candidate walks are invariant under similarities. -/
theorem cand_im {φ : P → P} (h : IsSimilarity φ) {Q : Finset P} {q τ : P} :
    Cand S t w (Q.image φ) (φ q) (φ τ) ↔ Cand S t w Q q τ := by
  have key : ∀ {ρ : P → P}, IsSimilarity ρ → ∀ (R : Finset P) (q τ : P), Cand S t w R q τ →
      Cand S t w (R.image ρ) (ρ q) (ρ τ) := by
    rintro ρ hρ R q τ ⟨σ, hA, hm, h1, h2, h3, h4⟩
    refine ⟨ρ ∘ σ, anc_im hρ hA, by rw [miss_im hρ, lvl_im hρ, hm], (mem_im hρ).2 h1, ?_, ?_,
      fun h => h4 ((mem_im hρ).1 h)⟩
    · rw [card_im hρ, ← Finset.image_image, mem_im hρ]; exact h2
    · rw [card_im hρ, ← Finset.image_image, mem_im hρ]; exact h3
  refine ⟨fun H => ?_, key h Q q τ⟩
  obtain ⟨ψ, hψ, hl, -⟩ := sim_inverse h
  have := key hψ _ _ _ H
  rwa [im_inv hl, hl, hl] at this

/-- The existence of an unblocked candidate walk is invariant under similarities. -/
theorem hasFree_im {φ : P → P} (h : IsSimilarity φ) {Q : Finset P} :
    HasFree S t w (Q.image φ) ↔ HasFree S t w Q := by
  obtain ⟨ψ, -, -, hr⟩ := sim_inverse h
  constructor
  · rintro ⟨q, τ, h1, h2⟩
    rw [← hr q, ← hr τ] at h1 h2
    exact ⟨_, _, (cand_im h).1 h1, (free_im h).1 h2⟩
  · rintro ⟨q, τ, h1, h2⟩
    exact ⟨_, _, (cand_im h).2 h1, (free_im h).2 h2⟩

/-- The walks of the forming phase are carried by similarities. -/
theorem best_im {φ : P → P} (h : IsSimilarity φ) {Q : Finset P} {x y : P}
    (H : Best S t w Q x y) : Best S t w (Q.image φ) (φ x) (φ y) := by
  obtain ⟨ψ, -, -, hr⟩ := sim_inverse h
  have hi := isSimilarity_injective h
  rcases H with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, τ, h4, h5⟩
  · refine Or.inl ⟨(cand_im h).2 h1, (free_im h).2 h2, fun q τ hq hτ => ?_⟩
    rw [← hr q, ← hr τ] at hq hτ ⊢
    have := h3 _ _ ((cand_im h).1 hq) ((free_im h).1 hτ)
    obtain ⟨r, hr0, hd⟩ := h
    rw [hd, hd]
    exact mul_le_mul_of_nonneg_left this hr0.le
  · refine Or.inr ⟨fun hh => h1 ((hasFree_im h).1 hh), fun hh => h2 (hi hh), (free_im h).2 h3,
      φ τ, (cand_im h).2 h4, fun z hz hzx p hp => ?_⟩
    obtain ⟨p, hp', rfl⟩ := Finset.mem_image.1 hp
    rw [← hr z] at hz hzx ⊢
    rw [btw_im h] at hz ⊢
    exact h5 _ hz (fun hh => hzx (by rw [hh])) p hp'

/-- The moves of the rule are carried by similarities. -/
theorem mv_im {φ : P → P} (h : IsSimilarity φ) {Q : Finset P} {x y : P}
    (H : Mv S t w Q x y) : Mv S t w (Q.image φ) (φ x) (φ y) := by
  rcases H with ⟨σ, h1, h2, rfl⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨φ ∘ σ, wit_im h h1, by rwa [← Finset.image_image, mem_im h], rfl⟩
  · exact Or.inr (Or.inl ⟨fun hh => h1 ((ready_im h).1 hh), by rwa [card_im h],
      fun hh => h3 (isSimilarity_injective h hh), (free_im h).2 h4⟩)
  · exact Or.inr (Or.inr ⟨fun hh => h1 ((ready_im h).1 hh), by rwa [card_im h], best_im h h3⟩)

/-- **The rule commutes with every similarity**, reflections included. -/
theorem mv_im_iff {φ : P → P} (h : IsSimilarity φ) {Q : Finset P} {x y : P} :
    Mv S t w (Q.image φ) (φ x) (φ y) ↔ Mv S t w Q x y := by
  refine ⟨fun H => ?_, mv_im h⟩
  obtain ⟨ψ, hψ, hl, -⟩ := sim_inverse h
  have := mv_im hψ H
  rwa [im_inv hl, hl, hl] at this

/-! ## Every move of an unready set goes to a fresh point; some robot can move -/

/-- In an unready set every move goes to a new point and meets no occupied point. -/
theorem mv_fresh {Q : Finset P} {x y : P} (hR : ¬ Ready S t w Q) (H : Mv S t w Q x y) :
    y ≠ x ∧ Free Q x y := by
  rcases H with ⟨σ, h1, -⟩ | ⟨-, -, h3, h4⟩ | ⟨-, -, h | ⟨-, h2, h3, -⟩⟩
  · exact absurd ⟨σ, h1⟩ hR
  · exact ⟨h3, h4⟩
  · obtain ⟨σ, -, -, h1, -, -, h2⟩ := h.1
    exact ⟨fun hh => h2 (hh ▸ h1), h.2.1⟩
  · exact ⟨h2, h3⟩

/-- With fewer points than the pattern every robot has a move. -/
theorem mv_small {Q : Finset P} {x : P} (hx : x ∈ Q) (hR : ¬ Ready S t w Q)
    (hc : Q.card < S.card) : ∃ y, Mv S t w Q x y := by
  obtain ⟨τ, hτ⟩ := Infinite.exists_notMem_finset Q
  obtain ⟨y, h1, h2, -⟩ := exists_side Q hx hτ
  exact ⟨y, Or.inr (Or.inl ⟨hR, hc, h1, h2⟩)⟩

/-- Two circles with distinct centres meet in finitely many points. -/
theorem circles_finite {p q : P} (hpq : p ≠ q) (a b : ℝ) :
    {τ : P | dist τ p = a ∧ dist τ q = b}.Finite := by
  by_cases h : ∃ c d : P, c ≠ d ∧ (dist c p = a ∧ dist c q = b) ∧ (dist d p = a ∧ dist d q = b)
  · obtain ⟨c, d, hcd, hc, hd⟩ := h
    refine (Set.toFinite {c, d}).subset fun τ hτ => ?_
    exact EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hpq hcd
      hc.1 hd.1 hτ.1 hc.2 hd.2 hτ.2
  · refine Set.Subsingleton.finite fun c hc d hd => ?_
    by_contra hcd
    exact h ⟨c, d, hcd, hc, hd⟩

/-- The candidate walks have finitely many targets. -/
theorem targets_finite (Q : Finset P) : {τ : P | ∃ q, Cand S t w Q q τ}.Finite := by
  let T := tgt S t w Q.card
  have hf : (⋃ a ∈ T, ⋃ b ∈ T, ⋃ p ∈ Q, ⋃ q ∈ Q, ⋃ s ∈ T, {τ : P | p ≠ q ∧
      dist τ p = dist p q / dist a b * dist s a ∧
        dist τ q = dist p q / dist a b * dist s b}).Finite := by
    refine T.finite_toSet.biUnion fun a _ => T.finite_toSet.biUnion fun b _ =>
      Q.finite_toSet.biUnion fun p _ => Q.finite_toSet.biUnion fun q _ =>
        T.finite_toSet.biUnion fun s _ => ?_
    by_cases h : p = q
    · exact Set.finite_empty.subset fun τ hτ => hτ.1 h
    · exact (circles_finite h _ _).subset fun τ hτ => hτ.2
  refine hf.subset ?_
  rintro τ ⟨q, σ, ⟨hσ, a, ha, b, hb, hab, h1, h2⟩, -, -, -, h3, -⟩
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h3
  have hi := isSimilarity_injective hσ
  obtain ⟨r, hr, hd⟩ := hσ
  have hr' : dist (σ a) (σ b) / dist a b = r := by
    rw [hd, mul_div_assoc, div_self (dist_pos.2 hab).ne', mul_one]
  simp only [Set.mem_iUnion]
  exact ⟨a, ha, b, hb, _, h1, _, h2, s, hs, fun h => hab (hi h), by rw [hr', hd], by rw [hr', hd]⟩

/-- The least number of misplaced points is attained by an anchored copy. -/
theorem exists_anc (H : Hub S t w) (hS : 1 < S.card) {Q : Finset P} (hc : S.card ≤ Q.card) :
    ∃ σ, Anc S t w Q σ ∧ miss S t w Q σ = lvl S t w Q := by
  have hT : 1 < (tgt S t w Q.card).card := by rw [card_tgt H hc]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hT
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (show 1 < Q.card by omega)
  obtain ⟨σ, hσ, h1, h2⟩ := sim_exists hab hpq
  exact Nat.sInf_mem (s := {u | ∃ σ, Anc S t w Q σ ∧ miss S t w Q σ = u})
    ⟨_, σ, ⟨hσ, a, ha, b, hb, hab, h1 ▸ hp, h2 ▸ hq⟩, rfl⟩

/-- An unready set of at least `|S|` points has a candidate walk. -/
theorem exists_cand (H : Hub S t w) (hS : 1 < S.card) {Q : Finset P} (hc : S.card ≤ Q.card)
    (hR : ¬ Ready S t w Q) : ∃ q τ, Cand S t w Q q τ := by
  obtain ⟨σ, hA, hm⟩ := exists_anc H hS hc
  have hcard : ((tgt S t w Q.card).image σ).card = Q.card := by
    rw [card_im hA.1, card_tgt H hc]
  have hne : Q ≠ (tgt S t w Q.card).image σ := by
    intro h
    apply hR
    rw [h]
    exact ready_of_image hA.1
  have h1 : ¬ Q ⊆ (tgt S t w Q.card).image σ := fun h =>
    hne (Finset.eq_of_subset_of_card_le h hcard.le)
  have h2 : ¬ (tgt S t w Q.card).image σ ⊆ Q := fun h =>
    hne (Finset.eq_of_subset_of_card_le h hcard.ge).symm
  obtain ⟨q, hq, hq'⟩ := Finset.not_subset.1 h1
  obtain ⟨τ, hτ, hτ'⟩ := Finset.not_subset.1 h2
  exact ⟨q, τ, σ, hA, hm, hq, hq', hτ, hτ'⟩

/-- In an unready set of at least `|S|` points some robot has a move. -/
theorem exists_best (H : Hub S t w) (hS : 1 < S.card) {Q : Finset P} (hc : S.card ≤ Q.card)
    (hR : ¬ Ready S t w Q) : ∃ x ∈ Q, ∃ y, Mv S t w Q x y := by
  by_cases hF : HasFree S t w Q
  · have hfin : {x : P × P | Cand S t w Q x.1 x.2 ∧ Free Q x.1 x.2}.Finite := by
      refine (Q.finite_toSet.prod (targets_finite (S := S) (t := t) (w := w) Q)).subset ?_
      rintro ⟨q, τ⟩ ⟨h1, -⟩
      exact ⟨h1.choose_spec.2.2.1, q, h1⟩
    obtain ⟨q, τ, h1, h2⟩ := hF
    obtain ⟨⟨x, y⟩, ⟨h3, h4⟩, h5⟩ := Set.exists_min_image _ (fun x : P × P => dist x.1 x.2) hfin
      ⟨(q, τ), h1, h2⟩
    exact ⟨x, h3.choose_spec.2.2.1, y, Or.inr (Or.inr ⟨hR, hc, Or.inl ⟨h3, h4,
      fun q τ a b => h5 (q, τ) ⟨a, b⟩⟩⟩)⟩
  · obtain ⟨x, τ, h1⟩ := exists_cand H hS hc hR
    have h1' := h1
    obtain ⟨σ, -, -, hx, -, -, hτ⟩ := h1'
    obtain ⟨y, a, b, c⟩ := exists_side Q hx hτ
    exact ⟨x, hx, y, Or.inr (Or.inr ⟨hR, hc, Or.inr ⟨hF, a, b, τ, h1, c⟩⟩)⟩

/-! ## The rank decreases -/

variable (S t w)

/-- The number of whole units of the shortest unblocked candidate walk. -/
def len (Q : Finset P) : ℕ :=
  sInf {d | ∃ q τ, Cand S t w Q q τ ∧ Free Q q τ ∧ ⌈dist q τ⌉₊ = d}

/-- The **rank** of an occupied set: misplaced points, blocked or not, length of the walk. -/
def rk (Q : Finset P) : ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (lvl S t w Q, toLex (if HasFree S t w Q then 0 else 1, len S t w Q))

variable {S t w}

/-- **A walk of a lone robot in the forming phase decreases the rank**, wherever it is stopped. -/
theorem rk_step {Q : Finset P} {x x' y : P} (hx : x ∈ Q) (hx' : x' ∉ Q) (hB : Best S t w Q x y)
    (hb : Btw x x' y) (hne : x' ≠ x) (hm : x' = y ∨ 1 ≤ dist x x') :
    rk S t w (insert x' (Q.erase x)) < rk S t w Q := by
  have hcard : (insert x' (Q.erase x)).card = Q.card := by
    rw [Finset.card_insert_of_notMem (fun h => hx' (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hx]
    have := Finset.card_pos.2 ⟨x, hx⟩
    omega
  set Q' := insert x' (Q.erase x) with hQ'
  -- the copy of the walker is still anchored, with no more misplaced points
  have step : ∀ τ, Cand S t w Q x τ → (lvl S t w Q' < lvl S t w Q) ∨
      (lvl S t w Q' = lvl S t w Q ∧ x' ≠ τ ∧ Cand S t w Q' x' τ) := by
    rintro τ ⟨σ, ⟨hσ, a, ha, b, hb, hab, h1, h2⟩, hmiss, -, hxT, hτT, hτ⟩
    have keep : ∀ a ∈ tgt S t w Q.card, σ a ∈ Q → σ a ∈ Q' := fun a ha h =>
      Finset.mem_insert_of_mem (Finset.mem_erase.2
        ⟨fun hh => hxT (hh ▸ Finset.mem_image_of_mem _ ha), h⟩)
    have hA : Anc S t w Q' σ :=
      ⟨hσ, a, by rwa [hcard], b, by rwa [hcard], hab, keep a ha h1, keep b hb h2⟩
    have hle : lvl S t w Q' ≤ miss S t w Q' σ := Nat.sInf_le ⟨σ, hA, rfl⟩
    have hxm : x ∈ Q \ (tgt S t w Q.card).image σ := Finset.mem_sdiff.2 ⟨hx, hxT⟩
    have hpos := Finset.card_pos.2 ⟨x, hxm⟩
    have hce := Finset.card_erase_of_mem hxm
    by_cases hxT' : x' ∈ (tgt S t w Q.card).image σ
    · left
      have hsub : Q' \ (tgt S t w Q'.card).image σ ⊆ (Q \ (tgt S t w Q.card).image σ).erase x := by
        rw [hcard]
        intro p hp
        rw [Finset.mem_sdiff, hQ', Finset.mem_insert, Finset.mem_erase] at hp
        rcases hp with ⟨rfl | ⟨h3, h4⟩, h5⟩
        · exact absurd hxT' h5
        · exact Finset.mem_erase.2 ⟨h3, Finset.mem_sdiff.2 ⟨h4, h5⟩⟩
      have := Finset.card_le_card hsub
      unfold miss at hle hmiss
      omega
    · have hsub : Q' \ (tgt S t w Q'.card).image σ ⊆
          insert x' ((Q \ (tgt S t w Q.card).image σ).erase x) := by
        rw [hcard]
        intro p hp
        rw [Finset.mem_sdiff, hQ', Finset.mem_insert, Finset.mem_erase] at hp
        rcases hp with ⟨rfl | ⟨h3, h4⟩, h5⟩
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h3, Finset.mem_sdiff.2 ⟨h4, h5⟩⟩)
      have h3 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have h4 : miss S t w Q' σ ≤ lvl S t w Q := by
        unfold miss at hmiss ⊢
        omega
      rcases lt_or_eq_of_le (hle.trans h4) with h5 | h5
      · exact Or.inl h5
      · have hxτ : x' ≠ τ := fun h => hxT' (h ▸ hτT)
        refine Or.inr ⟨h5, hxτ, σ, hA, by omega, Finset.mem_insert_self _ _, by rwa [hcard],
          by rwa [hcard], fun h => ?_⟩
        rcases Finset.mem_insert.1 h with h | h
        · exact hxτ h.symm
        · exact hτ (Finset.mem_of_mem_erase h)
  unfold rk
  rw [Prod.Lex.toLex_lt_toLex]
  rcases hB with ⟨h1, h2, h3⟩ | ⟨h1, -, -, τ, h4, h5⟩
  · rcases step y h1 with h | ⟨h, hxy, hC⟩
    · exact Or.inl h
    refine Or.inr ⟨h, ?_⟩
    have hF' : Free Q' x' y := by
      intro p hp hp'
      rcases Finset.mem_insert.1 hp with h | h
      · exact h
      · exact absurd (h2 p (Finset.mem_of_mem_erase h) (btw_trans hb hp'))
          (Finset.ne_of_mem_erase h)
    rw [ite_eq_left (show HasFree S t w Q from ⟨x, y, h1, h2⟩),
      ite_eq_left (show HasFree S t w Q' from ⟨x', y, hC, hF'⟩), Prod.Lex.toLex_lt_toLex]
    refine Or.inr ⟨rfl, ?_⟩
    have a1 : len S t w Q' ≤ ⌈dist x' y⌉₊ := Nat.sInf_le ⟨x', y, hC, hF', rfl⟩
    have a2 : ⌈dist x y⌉₊ ≤ len S t w Q := by
      obtain ⟨q, τ, b1, b2, b3⟩ := Nat.sInf_mem
        (s := {d | ∃ q τ, Cand S t w Q q τ ∧ Free Q q τ ∧ ⌈dist q τ⌉₊ = d}) ⟨_, x, y, h1, h2, rfl⟩
      change _ ≤ sInf _
      rw [← b3]
      exact Nat.ceil_mono (h3 q τ b1 b2)
    have a3 : 1 ≤ dist x x' := hm.resolve_left hxy
    have a4 : ⌈dist x' y⌉₊ < ⌈dist x y⌉₊ := by
      unfold Btw at hb
      have h6 : dist x' y + 1 ≤ dist x y := by linarith
      have h7 : ⌈dist x' y + 1⌉₊ = ⌈dist x' y⌉₊ + 1 := Nat.ceil_add_one dist_nonneg
      have := Nat.ceil_mono h6
      omega
    exact lt_of_le_of_lt a1 (lt_of_lt_of_le a4 a2)
  · rcases step τ h4 with h | ⟨h, hxy, hC⟩
    · exact Or.inl h
    refine Or.inr ⟨h, ?_⟩
    have hF' : Free Q' x' τ := by
      intro p hp hp'
      rcases Finset.mem_insert.1 hp with h | h
      · exact h
      · exact absurd hp' (h5 x' hb hne p (Finset.mem_of_mem_erase h))
    rw [ite_eq_right h1, ite_eq_left (show HasFree S t w Q' from ⟨x', τ, hC, hF'⟩),
      Prod.Lex.toLex_lt_toLex]
    exact Or.inl one_pos

/-! ## The sequential runs of the rule -/

section Runs

variable {n : ℕ}

/-- The occupied points are the positions of the robots. -/
theorem mem_occ {c : Config n} {p : P} : p ∈ Occupied c ↔ ∃ i, c i = p := by
  simp [Occupied]

/-- At most `n` points are occupied. -/
theorem occ_card_le (c : Config n) : (Occupied c).card ≤ n := by
  unfold Occupied
  exact Finset.card_image_le.trans (by simp)

variable (S t w)

/-- **One round** of the rule: only robot `i` moves; it walks towards an allowed destination and
is stopped there or after at least one unit; it stays when no destination is allowed. -/
def Stp (c c' : Config n) (i : Fin n) : Prop :=
  (∀ j ≠ i, c' j = c j) ∧
    ((∃ y, Mv S t w (Occupied c) (c i) y ∧ Btw (c i) (c' i) y ∧
        (c' i = y ∨ 1 ≤ dist (c i) (c' i))) ∨
      ((¬ ∃ y, Mv S t w (Occupied c) (c i) y) ∧ c' i = c i))

variable {S t w}

/-- In an unready set a robot that moves reaches a point that was not occupied. -/
theorem fresh_step {c c' : Config n} {i : Fin n} (hR : ¬ Ready S t w (Occupied c))
    {y : P} (hM : Mv S t w (Occupied c) (c i) y) (hb : Btw (c i) (c' i) y)
    (hm : c' i = y ∨ 1 ≤ dist (c i) (c' i)) : c' i ≠ c i ∧ c' i ∉ Occupied c := by
  obtain ⟨h1, h2⟩ := mv_fresh hR hM
  have hne : c' i ≠ c i := by
    rcases hm with h | h
    · rw [h]; exact h1
    · intro hh; rw [hh, dist_self] at h; linarith
  exact ⟨hne, fun h => hne (h2 _ h hb)⟩

/-- A robot that leaves a shared point for a new one adds an occupied point. -/
theorem occ_shared {c c' : Config n} {i j : Fin n} (ho : ∀ j ≠ i, c' j = c j)
    (hf : c' i ∉ Occupied c) (hj : j ≠ i) (hs : c j = c i) :
    (Occupied c').card = (Occupied c).card + 1 := by
  have : Occupied c' = insert (c' i) (Occupied c) := by
    ext p
    rw [Finset.mem_insert, mem_occ, mem_occ]
    constructor
    · rintro ⟨k, rfl⟩
      by_cases hk : k = i
      · exact Or.inl (by rw [hk])
      · exact Or.inr ⟨k, (ho k hk).symm⟩
    · rintro (rfl | ⟨k, rfl⟩)
      · exact ⟨i, rfl⟩
      · by_cases hk : k = i
        · exact ⟨j, by rw [ho j hj, hs, hk]⟩
        · exact ⟨k, ho k hk⟩
  rw [this, Finset.card_insert_of_notMem hf]

/-- A robot alone on its point that moves replaces its point. -/
theorem occ_lone {c c' : Config n} {i : Fin n} (ho : ∀ j ≠ i, c' j = c j)
    (hl : ∀ j ≠ i, c j ≠ c i) :
    Occupied c' = insert (c' i) ((Occupied c).erase (c i)) := by
  ext p
  rw [Finset.mem_insert, Finset.mem_erase, mem_occ, mem_occ]
  constructor
  · rintro ⟨k, rfl⟩
    by_cases hk : k = i
    · exact Or.inl (by rw [hk])
    · exact Or.inr ⟨by rw [ho k hk]; exact hl k hk, k, (ho k hk).symm⟩
  · rintro (rfl | ⟨h, k, rfl⟩)
    · exact ⟨i, rfl⟩
    · exact ⟨k, ho k (fun hk => h (by rw [hk]))⟩

/-- While the set is unready, the number of occupied points does not decrease. -/
theorem card_step {c c' : Config n} {i : Fin n} (hR : ¬ Ready S t w (Occupied c))
    (h : Stp S t w c c' i) : (Occupied c).card ≤ (Occupied c').card := by
  obtain ⟨ho, ⟨y, hM, hb, hm⟩ | ⟨-, h2⟩⟩ := h
  · obtain ⟨h1, h2⟩ := fresh_step hR hM hb hm
    by_cases hs : ∃ j ≠ i, c j = c i
    · obtain ⟨j, hj, hs⟩ := hs
      rw [occ_shared ho h2 hj hs]; omega
    · push Not at hs
      rw [occ_lone ho hs, Finset.card_insert_of_notMem (fun h => h2 (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem (mem_occ.2 ⟨i, rfl⟩)]
      omega
  · have : c' = c := by
      funext j
      by_cases hj : j = i
      · rw [hj, h2]
      · exact ho j hj
    rw [this]

variable (S t w) in
/-- The rank of a configuration: the free places of the team, then the rank of the set. -/
def crk (c : Config n) : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (n - (Occupied c).card, rk S t w (Occupied c))

/-- In an unready set of at least `|S|` points a round changes nothing or decreases the rank. -/
theorem crk_step {c c' : Config n} {i : Fin n} (hR : ¬ Ready S t w (Occupied c))
    (hc : S.card ≤ (Occupied c).card) (h : Stp S t w c c' i) :
    c' = c ∨ crk S t w c' < crk S t w c := by
  obtain ⟨ho, ⟨y, hM, hb, hm⟩ | ⟨-, h2⟩⟩ := h
  · right
    obtain ⟨h1, h2⟩ := fresh_step hR hM hb hm
    have hx : c i ∈ Occupied c := mem_occ.2 ⟨i, rfl⟩
    unfold crk
    rw [Prod.Lex.toLex_lt_toLex]
    by_cases hs : ∃ j ≠ i, c j = c i
    · obtain ⟨j, hj, hs⟩ := hs
      have h3 := occ_shared ho h2 hj hs
      have h4 := occ_card_le c'
      left
      show n - (Occupied c').card < n - (Occupied c).card
      omega
    · push Not at hs
      have h3 := occ_lone ho hs
      right
      have hB : Best S t w (Occupied c) (c i) y := by
        rcases hM with ⟨σ, hW, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩
        · exact absurd ⟨σ, hW⟩ hR
        · omega
        · exact h
      refine ⟨?_, ?_⟩
      · show n - (Occupied c').card = n - (Occupied c).card
        rw [h3, Finset.card_insert_of_notMem (fun h => h2 (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hx]
        have := Finset.card_pos.2 ⟨_, hx⟩
        omega
      · show rk S t w (Occupied c') < rk S t w (Occupied c)
        rw [h3]
        exact rk_step hx h2 hB hb h1 hm
  · left
    funext j
    by_cases hj : j = i
    · rw [hj, h2]
    · exact ho j hj

variable {c : ℕ → Config n} {act : ℕ → Fin n}

/-- The next activation of a robot: until then it stays. -/
theorem next_act (hf : ∀ i T, ∃ T' ≥ T, act T' = i)
    (hs : ∀ T, Stp S t w (c T) (c (T + 1)) (act T)) (i : Fin n) (T : ℕ) :
    ∃ T' ≥ T, act T' = i ∧ c T' i = c T i := by
  have hex : ∃ k, act (T + k) = i := by
    obtain ⟨T', h1, h2⟩ := hf i T
    exact ⟨T' - T, by rw [Nat.add_sub_cancel' h1]; exact h2⟩
  refine ⟨T + Nat.find hex, Nat.le_add_right _ _, Nat.find_spec hex, ?_⟩
  have : ∀ k ≤ Nat.find hex, c (T + k) i = c T i := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      have hne : act (T + k) ≠ i := Nat.find_min hex hk
      rw [← ih (by omega)]
      exact (hs (T + k)).1 i hne.symm
  exact this _ le_rfl

/-- **The run becomes ready.** -/
theorem exists_ready (H : Hub S t w) (hS : 1 < S.card) (hn : S.card ≤ n)
    (hf : ∀ i T, ∃ T' ≥ T, act T' = i)
    (hs : ∀ T, Stp S t w (c T) (c (T + 1)) (act T)) : ∃ T, Ready S t w (Occupied (c T)) := by
  by_contra hR
  push Not at hR
  have mono : Monotone fun T => (Occupied (c T)).card :=
    monotone_nat_of_le_succ fun T => card_step (hR T) (hs T)
  -- the occupied set reaches the size of the pattern
  have grow : ∀ T, (Occupied (c T)).card < S.card →
      ∃ T', (Occupied (c T)).card < (Occupied (c T')).card := by
    intro T hT
    by_contra hno
    push Not at hno
    obtain ⟨i, -, j, -, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := (Finset.univ : Finset (Fin n))) (t := Occupied (c T)) (f := c T)
      (by rw [Finset.card_univ, Fintype.card_fin]; omega) (fun k _ => mem_occ.2 ⟨k, rfl⟩)
    have still : ∀ T' ≥ T, c T' i = c T' j ∧ act T' ≠ i := by
      have one : ∀ T' ≥ T, ∀ i j : Fin n, i ≠ j → c T' i = c T' j → act T' ≠ i := by
        rintro T' hT' i j hij he rfl
        have hlt : (Occupied (c T')).card < S.card := lt_of_le_of_lt (hno T') hT
        obtain ⟨ho, ⟨y, hM, hb, hm⟩ | ⟨h, -⟩⟩ := hs T'
        · have h2 := (fresh_step (hR T') hM hb hm).2
          have h3 := occ_shared ho h2 hij.symm he.symm
          have h4 := hno (T' + 1)
          have h5 := mono hT'
          simp only at h5
          omega
        · exact h (mv_small (mem_occ.2 ⟨_, rfl⟩) (hR T') hlt)
      intro T' hT'
      induction T', hT' using Nat.le_induction with
      | base => exact ⟨he, one T le_rfl i j hij he⟩
      | succ T' hT' ih =>
        have h1 := one T' hT' j i hij.symm ih.1.symm
        have h2 : c (T' + 1) i = c (T' + 1) j := by
          rw [(hs T').1 i ih.2.symm, (hs T').1 j h1.symm]; exact ih.1
        exact ⟨h2, one _ (by omega) i j hij h2⟩
    obtain ⟨T', h1, h2⟩ := hf i T
    exact (still T' h1).2 h2
  have big : ∃ T, S.card ≤ (Occupied (c T)).card := by
    have : ∀ k ≤ S.card, ∃ T, k ≤ (Occupied (c T)).card := by
      intro k
      induction k with
      | zero => exact fun _ => ⟨0, Nat.zero_le _⟩
      | succ k ih =>
        intro hk
        obtain ⟨T, hT⟩ := ih (by omega)
        by_cases h : k + 1 ≤ (Occupied (c T)).card
        · exact ⟨T, h⟩
        · obtain ⟨T', hT'⟩ := grow T (by omega)
          exact ⟨T', by omega⟩
    exact this _ le_rfl
  obtain ⟨T₀, hT₀⟩ := big
  have hbig : ∀ T ≥ T₀, S.card ≤ (Occupied (c T)).card := fun T hT => hT₀.trans (mono hT)
  -- a configuration of least rank
  obtain ⟨_, ⟨T, hT, rfl⟩, hmin⟩ := WellFounded.has_min
    (wellFounded_lt (α := ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ)) {r | ∃ T ≥ T₀, crk S t w (c T) = r}
    ⟨_, T₀, le_rfl, rfl⟩
  have const : ∀ T' ≥ T, c T' = c T := by
    intro T' hT'
    induction T', hT' using Nat.le_induction with
    | base => rfl
    | succ T' hT' ih =>
      rcases crk_step (hR T') (hbig T' (by omega)) (hs T') with h | h
      · rw [h, ih]
      · rw [ih] at h
        exact absurd h (hmin _ ⟨T' + 1, by omega, rfl⟩)
  obtain ⟨x, hx, y, hy⟩ := exists_best H hS (hbig T hT) (hR T)
  obtain ⟨i, rfl⟩ := mem_occ.1 hx
  obtain ⟨T', h1, h2⟩ := hf i T
  obtain ⟨-, ⟨y', hM, hb, hm⟩ | ⟨h, -⟩⟩ := hs T'
  · apply (fresh_step (hR T') hM hb hm).1
    rw [const _ h1, const _ (by omega)]
  · rw [h2, const _ h1] at h
    exact h ⟨y, hy⟩

/-- In a ready set with witness `σ`, a robot of the copy stays, and a robot of the tail walks
to the hub. -/
theorem ready_mv (H : Hub S t w) (hS : 1 < S.card) {Q : Finset P} {σ : P → P}
    (hW : Wit S t w Q σ) {x y : P} (hx : x ∈ Q) :
    Mv S t w Q x y ↔ x ∉ S.image σ ∧ y = σ t := by
  constructor
  · rintro (⟨σ', h1, h2, h3⟩ | ⟨h, -⟩ | ⟨h, -⟩)
    · have h4 : x ∉ S.image σ := by rw [← copy_eq H hS hW h1]; exact h2
      exact ⟨h4, by rw [h3, hub_eq H hS hW h1 hx h4]⟩
    · exact absurd ⟨σ, hW⟩ h
    · exact absurd ⟨σ, hW⟩ h
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨σ, hW, h1, h2⟩

/-- A ready set stays ready, with the same copy. -/
theorem wit_step (H : Hub S t w) (hS : 1 < S.card) {c c' : Config n} {i : Fin n} {σ : P → P}
    (hW : Wit S t w (Occupied c) σ) (h : Stp S t w c c' i) : Wit S t w (Occupied c') σ := by
  obtain ⟨ho, ⟨y, hM, hb, hm⟩ | ⟨-, h2⟩⟩ := h
  · obtain ⟨h1, rfl⟩ := (ready_mv H hS hW (mem_occ.2 ⟨i, rfl⟩)).1 hM
    refine ⟨hW.1, fun s hs => ?_, fun q hq => ?_⟩
    · obtain ⟨j, hj⟩ := mem_occ.1 (hW.2.1 s hs)
      have hji : j ≠ i := by
        rintro rfl
        exact h1 (hj ▸ Finset.mem_image_of_mem _ hs)
      exact mem_occ.2 ⟨j, by rw [ho j hji, hj]⟩
    · obtain ⟨j, rfl⟩ := mem_occ.1 hq
      by_cases hji : j = i
      · subst hji
        rcases hW.2.2 _ (mem_occ.2 ⟨j, rfl⟩) with ⟨s, hs, he⟩ | ⟨l, l0, l1, he⟩
        · exact absurd (he ▸ Finset.mem_image_of_mem _ hs) h1
        · obtain ⟨ψ, -, -, hr⟩ := sim_inverse hW.1
          rw [he, ← hr (c' j), btw_im hW.1] at hb
          obtain ⟨r, r0, r1, hz⟩ := btw_param hb
          have hz' : ψ (c' j) = t + ((1 - r) * l) • w := by
            rw [hz, mul_smul, sub_smul, one_smul, sub_add_cancel_left, smul_neg]
            abel
          rcases eq_or_lt_of_le r1 with rfl | hr1
          · refine Or.inl ⟨t, H.mem, ?_⟩
            rw [← hr (c' j), hz']; simp
          · refine Or.inr ⟨(1 - r) * l, mul_pos (by linarith) l0, by nlinarith, ?_⟩
            rw [← hz', hr]
      · rw [ho j hji]
        exact hW.2.2 _ (mem_occ.2 ⟨j, rfl⟩)
  · have : c' = c := by
      funext j
      by_cases hj : j = i
      · rw [hj, h2]
      · exact ho j hj
    rw [this]; exact hW

/-- **The rule forms the pattern and stops**, in every fair sequential run. -/
theorem run_forms (H : Hub S t w) (hS : 1 < S.card) (hn : S.card ≤ n)
    (hf : ∀ i T, ∃ T' ≥ T, act T' = i)
    (hs : ∀ T, Stp S t w (c T) (c (T + 1)) (act T)) :
    ∃ T, (∀ T' ≥ T, c T' = c T) ∧ ∃ σ, IsSimilarity σ ∧ Occupied (c T) = S.image σ := by
  obtain ⟨T₀, σ, hW₀⟩ := exists_ready H hS hn hf hs
  have hW : ∀ T ≥ T₀, Wit S t w (Occupied (c T)) σ := by
    intro T hT
    induction T, hT using Nat.le_induction with
    | base => exact hW₀
    | succ T _ ih => exact wit_step H hS ih (hs T)
  -- a robot of the copy never moves again
  have stay : ∀ i, ∀ T ≥ T₀, c T i ∈ S.image σ → ∀ T' ≥ T, c T' i = c T i := by
    intro i T hT hi T' hT'
    induction T', hT' using Nat.le_induction with
    | base => rfl
    | succ T' hT' ih =>
      rw [← ih]
      by_cases ha : i = act T'
      · obtain ⟨-, ⟨y, hM, -⟩ | ⟨-, h2⟩⟩ := hs T'
        · have := ((ready_mv H hS (hW T' (by omega)) (mem_occ.2 ⟨_, rfl⟩)).1 hM).1
          rw [← ha, ih] at this
          exact absurd hi this
        · rw [ha]; exact h2
      · exact (hs T').1 i ha
  -- every robot reaches the copy
  have reach : ∀ i, ∀ N : ℕ, ∀ T ≥ T₀, ⌈dist (c T i) (σ t)⌉₊ ≤ N → ∃ T' ≥ T, c T' i ∈ S.image σ := by
    intro i N
    induction N with
    | zero =>
      intro T _ h
      have : dist (c T i) (σ t) ≤ 0 := Nat.ceil_eq_zero.1 (Nat.le_zero.1 h)
      have := dist_le_zero.1 this
      exact ⟨T, le_rfl, this ▸ Finset.mem_image_of_mem _ H.mem⟩
    | succ N ih =>
      intro T hT h
      by_cases hin : c T i ∈ S.image σ
      · exact ⟨T, le_rfl, hin⟩
      obtain ⟨T', h1, rfl, h3⟩ := next_act hf hs i T
      have hMv := (ready_mv H hS (hW T' (by omega)) (y := σ t) (mem_occ.2 ⟨act T', rfl⟩)).2
        ⟨by rw [h3]; exact hin, rfl⟩
      obtain ⟨-, ⟨y, hM, hb, hm⟩ | ⟨h, -⟩⟩ := hs T'
      · obtain ⟨-, rfl⟩ := (ready_mv H hS (hW T' (by omega)) (mem_occ.2 ⟨_, rfl⟩)).1 hM
        rcases hm with hm | hm
        · exact ⟨T' + 1, by omega, hm ▸ Finset.mem_image_of_mem _ H.mem⟩
        · have h4 : ⌈dist (c (T' + 1) (act T')) (σ t)⌉₊ ≤ N := by
            unfold Btw at hb
            rw [← h3] at h
            have h6 : dist (c (T' + 1) (act T')) (σ t) + 1 ≤ dist (c T' (act T')) (σ t) := by
              linarith
            have h7 := Nat.ceil_add_one (dist_nonneg (x := c (T' + 1) (act T')) (y := σ t))
            have := Nat.ceil_mono h6
            omega
          obtain ⟨T'', h5, h6⟩ := ih (T' + 1) (by omega) h4
          exact ⟨T'', by omega, h6⟩
      · exact absurd ⟨_, hMv⟩ h
  choose f hf1 hf2 using fun i => reach i _ T₀ le_rfl le_rfl
  have hle : ∀ i, f i ≤ Finset.univ.sup f := fun i => Finset.le_sup (Finset.mem_univ i)
  have hin : ∀ i, c (Finset.univ.sup f + T₀) i ∈ S.image σ := fun i => by
    rw [stay i (f i) (hf1 i) (hf2 i) _ ((hle i).trans (Nat.le_add_right _ _))]
    exact hf2 i
  refine ⟨Finset.univ.sup f + T₀, fun T' hT' => ?_, σ, hW₀.1, ?_⟩
  · funext i
    exact stay i _ (Nat.le_add_left _ _) (hin i) T' hT'
  · refine Finset.Subset.antisymm (fun p hp => ?_) (fun p hp => ?_)
    · obtain ⟨i, rfl⟩ := mem_occ.1 hp
      exact hin i
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hp
      exact (hW _ (Nat.le_add_left _ _)).2.1 s hs

end Runs

/-! ## The program and the model -/

/-- The hub and the tail the program fixes for the pattern `S` (junk when there is none). -/
def hubOf (S : Finset P) : P × P :=
  if h : ∃ x : P × P, Hub S x.1 x.2 then choose h else (0, 0)

/-- The program's choice is a hub and a tail vector. -/
theorem hubOf_spec {S : Finset P} (hS : 1 < S.card) : Hub S (hubOf S).1 (hubOf S).2 := by
  obtain ⟨t, w, h⟩ := exists_hub hS
  have hex : ∃ x : P × P, Hub S x.1 x.2 := ⟨(t, w), h⟩
  unfold hubOf
  rw [dite_eq_left hex]
  exact choose_spec hex

/-- The destination of the robot at `x` in the occupied set `Q`: an allowed one, or `x`. -/
def dest (S Q : Finset P) (x : P) : P :=
  if h : ∃ y, Mv S (hubOf S).1 (hubOf S).2 Q x y then choose h else x

/-- **The program**: oblivious, without colours, one for every team; it reads the pattern, the set
of occupied points and its own position, all in local coordinates. -/
def prog : PlaneUniformProgram axes_sequential where
  c := 1
  init := idleState axes_sequential.memory
  initLight := idleLight axes_sequential.memory
  compute := fun F v => (idleState axes_sequential.memory, idleLight axes_sequential.memory,
    dest F.toFinset
      (show planeView axes_sequential.multiplicity.level axes_sequential.memory.access 1 0
        from v).seen
      (show planeView axes_sequential.multiplicity.level axes_sequential.memory.access 1 0
        from v).own)

/-- The program as an algorithm of the model. -/
def solver : model_sequential.Algo :=
  (⟨prog, Parts.uniform_admissible parts_sequential axes_sequential goal_sequential rfl _⟩ :
    UniformAlgo (parts_sequential.readings axes_sequential goal_sequential) goal_sequential)

/-- The solver run by a team of `k` robots the family allows is the program run by `k` robots. -/
theorem solver_run (k : ℕ) (hk : TeamOk goal_sequential.team k) :
    uniformRun axes_sequential goal_sequential
      (parts_sequential.readings axes_sequential goal_sequential)
      (parts_sequential.admitsIdle axes_sequential goal_sequential rfl) solver () k =
    ⟨k, prog.run k, Parts.uniform_admissible parts_sequential axes_sequential goal_sequential rfl
      prog k hk⟩ := by
  unfold uniformRun
  exact @dite_eq_left _ (propDecidable _) hk _ _ _

/-- What a robot sees: the occupied set in its own coordinates. -/
theorem seen_eq {k : ℕ} (Fr : Frame) (c : Config k) (i : Fin k) :
    (visiblePositions .unlimited Fr c i).toFinset = (Occupied c).image Fr.toLocal := by
  ext p
  simp only [visiblePositions, visibleRobots, Visibility.Sees, SeesUnlimited, Occupied,
    Multiset.mem_toFinset, Multiset.mem_cons, Multiset.mem_map, Finset.mem_val, Finset.mem_filter,
    Finset.mem_univ, true_and, and_true, Finset.mem_image, exists_exists_eq_and]
  constructor
  · rintro (rfl | ⟨j, -, rfl⟩)
    · exact ⟨i, rfl⟩
    · exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    by_cases h : j = i
    · exact Or.inl (by rw [h])
    · exact Or.inr ⟨j, h, rfl⟩

/-- **A round of the engine is a round of the rule**: the frame of the robot cancels. -/
theorem engine_step {k : ℕ} (F : Multiset P)
    (e : PlaneRun axes_sequential ((prog.run k).at F)) (he : NoFaults e) {T : ℕ} {i : Fin k}
    (hi : e.sched T = {i}) :
    Stp F.toFinset (hubOf F.toFinset).1 (hubOf F.toFinset).2 (fun j => (e.conf T j).1.1)
      (fun j => (e.conf (T + 1) j).1.1) i := by
  set S := F.toFinset
  set c : Config k := fun j => (e.conf T j).1.1 with hc
  refine ⟨fun j hj => ?_, ?_⟩
  · show (e.conf (T + 1) j).1.1 = _
    rw [he T j, step_inactive _ _ _ _ _ (by rw [hi]; exact hj)]
  let Fr : Frame := (show PlaneAdv k from e.adv T).frames i
  have hsim : IsSimilarity Fr.toLocal :=
    ⟨Fr.scale, Fr.scale_pos, PatternFormation.Shared.frame_dist_toLocal Fr⟩
  have hpos : (e.conf (T + 1) i).1.1 = stopPoint (c i)
      (Fr.toGlobal (dest S ((Occupied c).image Fr.toLocal) (Fr.toLocal (c i))))
      ((show PlaneAdv k from e.adv T).travel i) 1 := by
    rw [he T i, step_active_position _ _ _ _ _ (by rw [hi]; rfl), ← seen_eq Fr c i]
    rfl
  show (∃ y, _ ∧ Btw (c i) (e.conf (T + 1) i).1.1 y ∧ ((e.conf (T + 1) i).1.1 = y ∨
    1 ≤ dist (c i) (e.conf (T + 1) i).1.1)) ∨ (_ ∧ (e.conf (T + 1) i).1.1 = c i)
  rw [hpos]
  by_cases h : ∃ y, Mv S (hubOf S).1 (hubOf S).2 ((Occupied c).image Fr.toLocal)
      (Fr.toLocal (c i)) y
  · left
    have hd : dest S ((Occupied c).image Fr.toLocal) (Fr.toLocal (c i)) = choose h := by
      unfold dest; rw [dite_eq_left h]
    have hM := choose_spec h
    rw [← hd, ← Fr.toLocal_toGlobal (dest S _ _), mv_im_iff hsim] at hM
    refine ⟨_, hM, ?_, stopPoint_reaches_or_far _ _ _ _⟩
    exact dist_add_dist_eq_iff.2 (mem_segment_iff_wbtw.1 (stopPoint_mem_segment _ _ _ _))
  · right
    have hd : dest S ((Occupied c).image Fr.toLocal) (Fr.toLocal (c i)) = Fr.toLocal (c i) := by
      unfold dest; rw [dite_eq_right h]
    refine ⟨fun ⟨y, hy⟩ => h ⟨_, (mv_im_iff hsim).2 hy⟩, ?_⟩
    rw [hd, Frame.toGlobal_toLocal, stopPoint_self_eq]

/-- **The program solves UPF\*** on every instance of the model. -/
theorem solver_solves (W : model_sequential.World) : model_sequential.Solves solver W := by
  obtain ⟨⟨k, W⟩, hk, hbody, hstart⟩ := W
  change (compose axes_sequential goal_sequential parts_sequential).Solves
    (uniformRun axes_sequential goal_sequential
      (parts_sequential.readings axes_sequential goal_sequential)
      (parts_sequential.admitsIdle axes_sequential goal_sequential rfl) solver () k)
      ⟨⟨k, W⟩, hk, hbody, hstart⟩
  rw [solver_run k hk]
  refine ⟨rfl, ?_⟩
  simp only [ModelSanity.not_events, ↓reduceIte]
  intro h e h0 hsch _ hfl
  obtain ⟨h1, h2, h3⟩ : W.pattern.Nodup ∧ 1 < Multiset.card W.pattern ∧
    Multiset.card W.pattern ≤ k := hstart
  have hcard : W.pattern.toFinset.card = Multiset.card W.pattern :=
    Multiset.toFinset_card_of_nodup h1
  refine (Assumptions.Family.UniversalPatternFormation.Goal.holdsRun_iff goal_sequential W e
    h0).2 ⟨?_, by omega, by omega, ?_⟩
  · funext i
    show (e.conf 0 i).1.1 = _
    rw [h0]; rfl
  obtain ⟨hone, hfair⟩ : IsSequential e.sched := hsch
  choose act hact using hone
  obtain ⟨T, hT, σ, hσ, hO⟩ := run_forms (c := fun T j => (e.conf T j).1.1) (act := act)
    (hubOf_spec (S := W.pattern.toFinset) (by omega)) (by omega) (by omega)
    (fun i T => by
      obtain ⟨T', h4, h5⟩ := hfair i T
      rw [hact T'] at h5
      exact ⟨T', h4, h5.symm⟩)
    (fun T => engine_step W.pattern e hfl (hact T))
  refine ⟨T, hT, σ, hσ, hO.trans ?_⟩
  ext p
  simp only [Finset.mem_image]

/-- **Some uniform program solves every instance it admits**, and it admits one. -/
theorem solver_exists : ∃ u : model_sequential.Algo, (∃ W, model_sequential.admits u W) ∧
    ∀ W, model_sequential.admits u W → model_sequential.Solves u W := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne P
  exact ⟨solver, ⟨ModelSanity.twoW p q hpq, composeT_admits parts_sequential rfl _ _⟩,
    fun W _ => solver_solves W⟩

/-- **[Flocchini2026Universal], Theorems 2 and 3** (pp. 17, 20): UPF\* is solvable under a
sequential scheduler by oblivious robots without colours, multiplicity detection or any agreement
on their frames, with non-rigid moves; at the generated model of the variant. -/
theorem obligation_Flocchini2026Universal_sequential_0_at_model :
    _root_.Claims.universal_pattern_formation.obligation_Flocchini2026Universal_sequential_0_at_model :=
  ModelSanity.obligation_Flocchini_iff_solver.2 solver_exists

/-- **No colours are needed**: the colour complexity of the variant is `0`. -/
theorem obligation_optimal_colours_sequential_at_model :
    _root_.Claims.universal_pattern_formation.obligation_optimal_colours_sequential_at_model :=
  ModelSanity.obligation_optimal_colours_iff_solver.2 solver_exists

end

end MobilityMatters.Survey.UniversalPatternFormation.RowsSequential
