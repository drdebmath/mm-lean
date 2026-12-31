module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.Sharma2015Optimal.Program
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.ViewExt
public import MobilityMatters.Survey.MutualVisibility.Shared.Inner2

@[expose] public section


/-!
# hullProg (hub task #1844, piece of #1923): a corner stays a corner

Status: `corner_persists` PROVED (CONDITIONAL: `MoverInsideStmt`, `CornerWedgeStmt`, its two
hypotheses; the lemmas `SeenFirst.seen_first` and `ViewExt.view_ext` are used as proved).
New program, no paper attribution, no row credit.

| source | Lean name | status |
|---|---|---|
| an R2 move stays strictly inside the other supporting lines | `MoverInsideStmt` | STATED ONLY (hypothesis) |
| the two edges at a corner | `CornerWedgeStmt` | STATED ONLY (hypothesis) |
| a corner stays a corner after one round (plan of #1844, CONTRACT 2/3, I2) | `corner_persists` | PROVED (CONDITIONAL: the two statements above) |
| plane facts: two vectors orthogonal to one nonzero vector are parallel; Lagrange's identity | `par2`, `lagrange` | PROVED |

Proof: the corner `u = c i` does not move (`round_fixes`, by `view_ext` and R1).  A direction
`d` (`-e` in the collinear case, `n₁ + n₂` at a wedge) has `⟪x - u, d⟫ < 0` at every other old
point; staying robots, R3 moves (to a point of an open segment of old points) and R2 moves keep
it (`sep_round`); R2 moves off both supporting lines by `MoverInsideStmt` (`off_line`), an R2
move on one supporting line by the bound on the step length (`on_line`, `key_ineq`).  Then `u`
is outside the hull of the other new points (`extIn_of_sep`).
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.CornerPersist

open MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program

/-- **An outward (R2) move stays strictly inside every other supporting line**: if every robot is
in the closed half-plane `⟪x - c j, m⟫ ≤ 0` of a supporting line through the robot `c j`, the
mover `c i` is strictly inside it, and `c j` is off the mover's line (`⟪c j - c i, n⟫ ≠ 0`), then
every point `c i + θ (outDest - c i)`, `0 < θ ≤ 1`, of the move is strictly inside it. -/
def MoverInsideStmt : Prop :=
  ∀ (k : ℕ) (c : Config k), Function.Injective c → ∀ (l : Fin k → Fin 2) (i j : Fin k)
    (a b n m : P), Bdry (c i) (pts (gview c l i)) a b n →
    (∀ x, inner ℝ (c x - c j) m ≤ 0) → inner ℝ (c i - c j) m < 0 →
    inner ℝ (c j - c i) n ≠ 0 → ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
    inner ℝ (c i + θ • (outDest (c i) a b n (pts (gview c l i)) - c i) - c j) m < 0

/-- **The two edges at a corner**: the robots at an extreme point `c i` either all lie on one ray
from it (collinear configuration, `c i` an end), or there are two supporting lines through `c i`
with unit outward normals `n₁`, `n₂`, each holding a robot `c j₁`, `c j₂` strictly inside the
other one. -/
def CornerWedgeStmt : Prop :=
  ∀ (k : ℕ) (c : Config k), Function.Injective c → ∀ i, ExtIn c i →
    (∃ e : P, e ≠ 0 ∧ ∀ j, ∃ s : ℝ, 0 ≤ s ∧ c j - c i = s • e) ∨
    ∃ (j₁ j₂ : Fin k) (n₁ n₂ : P), ‖n₁‖ = 1 ∧ ‖n₂‖ = 1 ∧
      (∀ j, inner ℝ (c j - c i) n₁ ≤ 0) ∧ (∀ j, inner ℝ (c j - c i) n₂ ≤ 0) ∧
      inner ℝ (c j₁ - c i) n₁ = 0 ∧ inner ℝ (c j₂ - c i) n₂ = 0 ∧
      inner ℝ (c j₁ - c i) n₂ < 0 ∧ inner ℝ (c j₂ - c i) n₁ < 0

/-- **A corner stays a corner after one round.** -/
def CornerPersistStmt : Prop :=
  ∀ (k : ℕ) (c c' : Config k) (l l' : Fin k → Fin 2), RoundRel c l c' l' → Inv c l →
    ∀ i, ExtIn c i → ExtIn c' i

/-- The inner product of the plane in coordinates; the proof is the shared
`Shared.Inner2.inner_coord2`. -/
theorem inner2 (x y : P) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.Inner2.inner_coord2 x y

/-- In the plane, two vectors orthogonal to the same nonzero vector are parallel. -/
theorem par2 {w n m : P} (hn : inner ℝ w n = 0) (hm : inner ℝ w m = 0) (hw : w ≠ 0) (x : P) :
    inner ℝ m m * inner ℝ n x = inner ℝ n m * inner ℝ m x := by
  rw [inner2] at hn hm
  simp only [inner2]
  have hcr : n 0 * m 1 - n 1 * m 0 = 0 := by
    by_cases h0 : w 0 = 0
    · have h1 : w 1 ≠ 0 := by
        intro h1; apply hw; ext i; fin_cases i <;> simp [h0, h1]
      apply mul_left_cancel₀ h1
      linear_combination n 0 * hm - m 0 * hn
    · apply mul_left_cancel₀ h0
      linear_combination -(n 1) * hm + m 1 * hn
  linear_combination (m 1 * x 0 - m 0 * x 1) * hcr

/-- Lagrange's identity in the plane, for a vector orthogonal to a unit vector. -/
theorem lagrange {w n₁ n₂ : P} (h : inner ℝ w n₁ = 0) (h1 : ‖n₁‖ = 1) (h2 : ‖n₂‖ = 1) :
    inner ℝ w w * (1 - inner ℝ n₁ n₂ ^ 2) ≤ inner ℝ w n₂ ^ 2 := by
  have e1 : inner ℝ n₁ n₁ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have e2 : inner ℝ n₂ n₂ = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  rw [inner2] at h e1 e2
  simp only [inner2]
  obtain ⟨X, hw0, hw1⟩ : ∃ X, w 0 = -(n₁ 1) * X ∧ w 1 = n₁ 0 * X :=
    ⟨w 1 * n₁ 0 - w 0 * n₁ 1, by linear_combination n₁ 0 * h - w 0 * e1,
      by linear_combination n₁ 1 * h - w 1 * e1⟩
  rw [hw0, hw1]
  apply le_of_eq
  linear_combination (-X^2 * (n₁ 0 ^ 2 + n₁ 1 ^ 2)) * e2
    - X ^ 2 * (n₁ 0 * n₂ 0 + n₁ 1 * n₂ 1) ^ 2 * e1

/-- Two unit normals with a vector on the first line strictly inside the second: only `0` is
orthogonal to both. -/
theorem indep {w y n₁ n₂ : P} (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) (h1 : inner ℝ w n₁ = 0)
    (h2 : inner ℝ w n₂ = 0) (hy1 : inner ℝ y n₁ = 0) (hy2 : inner ℝ y n₂ ≠ 0) : w = 0 := by
  by_contra hw
  have hp := par2 h1 h2 hw
  have e1 : inner ℝ n₁ n₁ = 1 := by rw [real_inner_self_eq_norm_sq, hn₁]; norm_num
  have e2 : inner ℝ n₂ n₂ = 1 := by rw [real_inner_self_eq_norm_sq, hn₂]; norm_num
  have hy := hp y
  rw [e2, real_inner_comm y n₁, hy1, mul_zero, real_inner_comm y n₂] at hy
  have hc : inner ℝ n₁ n₂ = 0 := by
    rcases mul_eq_zero.1 hy.symm with h | h
    · exact h
    · exact absurd h hy2
  have h3 := hp n₁
  rw [e2, e1, hc, zero_mul, mul_one] at h3
  exact one_ne_zero h3

/-- A seen point is a robot's point. -/
theorem mem_pts_gview {k : ℕ} {c : Config k} {l : Fin k → Fin 2} {j : Fin k} {x : P}
    (hx : x ∈ pts (gview c l j)) : ∃ m, c m = x := by
  unfold pts at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  unfold gview at hy
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hy
  exact ⟨m, rfl⟩

/-- A point of the coloured view is seen. -/
theorem mem_pts_of_mem {O : Finset (P × Fin 2)} {x : P} {y : Fin 2} (h : (x, y) ∈ O) :
    x ∈ pts O :=
  Finset.mem_image_of_mem Prod.fst h

/-- A robot seen by `j` is in its view. -/
theorem mem_pts_gview_of_sees {k : ℕ} {c : Config k} {l : Fin k → Fin 2} {j j' : Fin k}
    (h : SeesOpaque c j j') : c j' ∈ pts (gview c l j) := by
  classical
  unfold pts gview
  exact Finset.mem_image.2 ⟨(c j', l j'), Finset.mem_image.2
    ⟨j', Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr h⟩, rfl⟩, rfl⟩

/-- **Strict separation gives an extreme point.** -/
theorem extIn_of_sep {k : ℕ} {c : Config k} {i : Fin k} {d : P}
    (h : ∀ j, j ≠ i → inner ℝ (c j - c i) d < 0) : ExtIn c i := by
  intro hx
  have hS : Convex ℝ {x : P | inner ℝ (x - c i) d < 0} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have e : a • x + b • y - c i = a • (x - c i) + b • (y - c i) := by
      have : a • (x - c i) + b • (y - c i) = a • x + b • y - (a + b) • c i := by module
      rw [this, hab, one_smul]
    rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rcases ha.eq_or_lt with ha0 | ha0
    · rw [← ha0] at hab ⊢
      rw [zero_mul, zero_add, show b = 1 by linarith, one_mul]
      exact hy
    · nlinarith [mul_neg_of_pos_of_neg ha0 hx, mul_nonpos_of_nonneg_of_nonpos hb hy.le]
  have hsub : c '' {j | j ≠ i} ⊆ {x : P | inner ℝ (x - c i) d < 0} := by
    rintro _ ⟨j, hj, rfl⟩
    exact h j hj
  have := convexHull_min hsub hS hx
  simp only [Set.mem_ofPred_eq, sub_self, inner_zero_left] at this
  exact lt_irrefl _ this

/-- A move towards a point strictly inside stays strictly inside. -/
theorem sep_move {q D u d : P} {θ : ℝ} (hq : inner ℝ (q - u) d < 0) (hD : inner ℝ (D - u) d < 0)
    (h0 : 0 < θ) (h1 : θ ≤ 1) : inner ℝ (q + θ • (D - q) - u) d < 0 := by
  have e : q + θ • (D - q) - u = (1 - θ) • (q - u) + θ • (D - u) := by module
  rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ 1 - θ) hq.le,
    mul_neg_of_pos_of_neg h0 hD]

/-- A point of an open segment between two points inside, one strictly, is strictly inside. -/
theorem sep_openSegment {x y z u d : P} (hz : z ∈ openSegment ℝ x y)
    (hx : inner ℝ (x - u) d ≤ 0) (hy : inner ℝ (y - u) d ≤ 0)
    (h : inner ℝ (x - u) d < 0 ∨ inner ℝ (y - u) d < 0) : inner ℝ (z - u) d < 0 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have e : a • x + b • y - u = a • (x - u) + b • (y - u) := by
    have : a • (x - u) + b • (y - u) = a • x + b • y - (a + b) • u := by module
    rw [this, hab, one_smul]
  rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rcases h with h | h
  · nlinarith [mul_neg_of_pos_of_neg ha h, mul_nonpos_of_nonneg_of_nonpos hb.le hy]
  · nlinarith [mul_neg_of_pos_of_neg hb h, mul_nonpos_of_nonneg_of_nonpos ha.le hx]

/-- **A corner does not move** in a round. -/
theorem round_fixes {k : ℕ} {c c' : Config k} {l l' : Fin k → Fin 2} (hR : RoundRel c l c' l')
    (hinj : Function.Injective c) {i : Fin k} (hi : ExtIn c i) : c' i = c i := by
  have hE : IsExt (c i) (pts (gview c l i)) := (ViewExt.view_ext k c hinj l i).2 hi
  rcases hR i with ⟨hc, -⟩ | ⟨D, θ, hA, -, -, hc, -⟩
  · exact hc
  · rcases hA with ⟨-, hout⟩ | ⟨hn, -⟩ | ⟨hn, -⟩ | ⟨hn, -⟩
    · have hD : D = c i := (Prod.ext_iff.1 hout).2
      rw [hc, hD, sub_self, smul_zero, add_zero]
    all_goals exact absurd hE hn

/-- **Separation after a round**, given separation of the old points and of every R2 move. -/
theorem sep_round {k : ℕ} {c c' : Config k} {l l' : Fin k → Fin 2} (hR : RoundRel c l c' l')
    {i : Fin k} {d : P} (hi : c' i = c i)
    (hP : ∀ m, m ≠ i → inner ℝ (c m - c i) d < 0)
    (h2 : ∀ j, j ≠ i → ∀ a b n, Bdry (c j) (pts (gview c l j)) a b n → ∀ θ : ℝ, 0 < θ →
      θ ≤ 1 → inner ℝ (c j + θ • (outDest (c j) a b n (pts (gview c l j)) - c j) - c i) d < 0) :
    ExtIn c' i := by
  have hP' : ∀ m, inner ℝ (c m - c i) d ≤ 0 := fun m => by
    by_cases hm : m = i
    · rw [hm, sub_self, inner_zero_left]
    · exact (hP m hm).le
  apply extIn_of_sep (d := d)
  intro j hj
  rw [hi]
  rcases hR j with ⟨hc, -⟩ | ⟨D, θ, hA, hθ0, hθ1, hc, -⟩
  · rw [hc]
    exact hP j hj
  · rw [hc]
    rcases hA with ⟨-, hout⟩ | ⟨-, a, b, n, hb, hout⟩ | ⟨-, -, hT, -⟩ | ⟨-, -, -, hout⟩
    · have hD : D = c j := (Prod.ext_iff.1 hout).2
      rw [hD, sub_self, smul_zero, add_zero]
      exact hP j hj
    · have hD : D = outDest (c j) a b n (pts (gview c l j)) := (Prod.ext_iff.1 hout).2
      rw [hD]
      exact h2 j hj a b n hb θ hθ0 hθ1
    · obtain ⟨cc, dd, hC, hf, -⟩ := hT
      obtain ⟨hcc, hdd, hne, hseg, -⟩ := hC
      have hDeq : D = foot (c j) cc dd := hf
      obtain ⟨mc, hmc⟩ := mem_pts_gview (mem_pts_of_mem hcc)
      obtain ⟨md, hmd⟩ := mem_pts_gview (mem_pts_of_mem hdd)
      apply sep_move (hP j hj) _ hθ0 hθ1
      rw [hDeq]
      apply sep_openSegment hseg
      · rw [← hmc]; exact hP' mc
      · rw [← hmd]; exact hP' md
      · by_cases hmi : mc = i
        · right
          rw [← hmd]
          apply hP md
          intro hmdi
          apply hne
          rw [← hmc, ← hmd, hmi, hmdi]
        · left
          rw [← hmc]
          exact hP mc hmi
    · have hD : D = c j := (Prod.ext_iff.1 hout).2
      rw [hD, sub_self, smul_zero, add_zero]
      exact hP j hj

/-- An R2 move, expanded. -/
theorem move_expand (p a b n u : P) (V : Finset P) (θ : ℝ) :
    p + θ • (outDest p a b n V - p) - u = (p - u) + (θ * stepLen p a b n V) • n := by
  unfold outDest
  module

/-- **An R2 mover strictly inside a supporting line stays strictly inside it.** -/
theorem off_line (hK : MoverInsideStmt) {k : ℕ} {c : Config k} (hinj : Function.Injective c)
    (l : Fin k → Fin 2) {i j j₁ : Fin k} {a b n n₁ : P}
    (hb : Bdry (c j) (pts (gview c l j)) a b n)
    (h1 : ∀ x, inner ℝ (c x - c i) n₁ ≤ 0) (e1 : inner ℝ (c j₁ - c i) n₁ = 0)
    (hne : c j₁ ≠ c i) (hq : inner ℝ (c j - c i) n₁ < 0) {θ : ℝ} (h0 : 0 < θ) (h1' : θ ≤ 1) :
    inner ℝ (c j + θ • (outDest (c j) a b n (pts (gview c l j)) - c j) - c i) n₁ < 0 := by
  by_cases hu : inner ℝ (c i - c j) n = 0
  · by_cases hv : inner ℝ (c j₁ - c j) n = 0
    · exfalso
      have hw : inner ℝ (c j₁ - c i) n = 0 := by
        rw [show c j₁ - c i = (c j₁ - c j) - (c i - c j) by abel, inner_sub_left, hu, hv,
          sub_zero]
      have hp := par2 e1 hw (sub_ne_zero.2 hne) (c j - c i)
      have hnn : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hb.2.2.2.2.1]; norm_num
      have h3 : inner ℝ n (c j - c i) = 0 := by
        rw [real_inner_comm (c j - c i) n, show c j - c i = -(c i - c j) by abel,
          inner_neg_left, hu, neg_zero]
      rw [hnn, one_mul, h3, mul_zero, real_inner_comm (c j - c i) n₁] at hp
      linarith
    · have key : ∀ Y : P, inner ℝ (Y - c i) n₁ = inner ℝ (Y - c j₁) n₁ := fun Y => by
        rw [show Y - c i = (Y - c j₁) + (c j₁ - c i) by abel, inner_add_left, e1, add_zero]
      rw [key]
      exact hK k c hinj l j j₁ a b n n₁ hb (fun x => by rw [← key]; exact h1 x)
        (by rw [← key]; exact hq) hv θ h0 h1'
  · exact hK k c hinj l j i a b n n₁ hb h1 hq hu θ h0 h1'

/-- A corner is not beyond a seen point: if `c i` is on the ray from `c j` through `c m`, it is
at least as far. -/
theorem not_beyond {k : ℕ} {c : Config k} {i j m : Fin k} (hi : ExtIn c i) (hji : j ≠ i)
    {r : ℝ} (hr : 0 < r) (h : c i - c j = r • (c m - c j)) :
    ‖c m - c j‖ ≤ ‖c i - c j‖ := by
  by_cases hm : m = i
  · rw [hm]
  · by_contra hlt
    push Not at hlt
    have hr1 : r < 1 := by
      rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hlt
      by_contra hr1
      push Not at hr1
      nlinarith [norm_nonneg (c m - c j)]
    apply hi
    have hmem : c i ∈ segment ℝ (c j) (c m) :=
      ⟨1 - r, r, by linarith, hr.le, by ring, by rw [sub_eq_iff_eq_add.1 h]; module⟩
    have hj' : c j ∈ c '' {x | x ≠ i} := Set.mem_image_of_mem c (show j ∈ {x | x ≠ i} from hji)
    have hm' : c m ∈ c '' {x | x ≠ i} := Set.mem_image_of_mem c (show m ∈ {x | x ≠ i} from hm)
    exact segment_subset_convexHull hj' hm' hmem

/-- The real inequality behind the step-length bound. -/
theorem key_ineq {W A B Z N c : ℝ} (hW : 0 ≤ W) (hA : 0 < A) (hB : 0 < B) (_hZ : 0 ≤ Z)
    (hN : 0 ≤ N) (hc1 : -1 ≤ c) (hc2 : c ≤ 1) (hN2 : N ^ 2 = 2 - 2 * c)
    (hZN : A + B ≤ Z * N) (hlag : W ^ 2 * (1 - c ^ 2) ≤ B ^ 2) :
    W * A * (1 + c) < 4 * B * Z := by
  have h0 : 0 ≤ W ^ 2 * (1 - c ^ 2) := mul_nonneg (sq_nonneg W) (by nlinarith)
  have h1 : (W * (1 + c) * N) ^ 2 ≤ (2 * B) ^ 2 := by
    have e : (W * (1 + c) * N) ^ 2 = 2 * (1 + c) * (W ^ 2 * (1 - c ^ 2)) := by
      rw [mul_pow, hN2]; ring
    rw [e]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + c) (sub_nonneg.2 hlag),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - c) (sq_nonneg B)]
  have hX : 0 ≤ W * (1 + c) * N := mul_nonneg (mul_nonneg hW (by linarith)) hN
  have h2 : W * (1 + c) * N ≤ 2 * B := by
    by_contra h
    push Not at h
    nlinarith [mul_pos (sub_pos.2 h) (by linarith : 0 < W * (1 + c) * N + 2 * B)]
  have hNpos : 0 < N := by
    rcases hN.eq_or_lt with h | h
    · rw [← h, mul_zero] at hZN
      linarith
    · exact h
  have h3 : W * A * (1 + c) * N < 4 * B * Z * N := by
    nlinarith [mul_le_mul_of_nonneg_left h2 hA.le, mul_pos hA hB,
      mul_le_mul_of_nonneg_left hZN hB.le, mul_pos hB hB]
  exact lt_of_mul_lt_mul_right h3 hNpos.le

/-- The neighbours of an R2 mover on a supporting line (normal `n₁`) are on it, so the mover's
normal is `± n₁`. -/
theorem nbr_par {k : ℕ} {c : Config k} {l : Fin k → Fin 2} {i j : Fin k} {a b n n₁ : P}
    (hb : Bdry (c j) (pts (gview c l j)) a b n) (hn₁ : ‖n₁‖ = 1)
    (h1 : ∀ x, inner ℝ (c x - c i) n₁ ≤ 0) (hq1 : inner ℝ (c j - c i) n₁ = 0) :
    ∀ x, inner ℝ n x = inner ℝ n n₁ * inner ℝ n₁ x := by
  obtain ⟨ha, hbV, hab, hseg, -, hba, -⟩ := hb
  have e11 : inner ℝ n₁ n₁ = 1 := by rw [real_inner_self_eq_norm_sq, hn₁]; norm_num
  obtain ⟨ma, hma⟩ := mem_pts_gview ha
  obtain ⟨mb, hmb⟩ := mem_pts_gview hbV
  obtain ⟨α, β, hα, hβ, hαβ, hq⟩ := hseg
  have hqa : c j - c i = α • (a - c i) + β • (b - c i) := by
    rw [← hq]
    have : α • (a - c i) + β • (b - c i) = α • a + β • b - (α + β) • c i := by module
    rw [this, hαβ, one_smul]
  have ha1 : inner ℝ (a - c i) n₁ ≤ 0 := by rw [← hma]; exact h1 ma
  have hb1 : inner ℝ (b - c i) n₁ ≤ 0 := by rw [← hmb]; exact h1 mb
  have hsum : α * inner ℝ (a - c i) n₁ + β * inner ℝ (b - c i) n₁ = 0 := by
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, ← hqa, hq1]
  have hA1 := mul_nonpos_of_nonneg_of_nonpos hα.le ha1
  have hB1 := mul_nonpos_of_nonneg_of_nonpos hβ.le hb1
  have ha0 : inner ℝ (a - c i) n₁ = 0 :=
    (mul_eq_zero.1 (by linarith : α * inner ℝ (a - c i) n₁ = 0)).resolve_left hα.ne'
  have hb0 : inner ℝ (b - c i) n₁ = 0 :=
    (mul_eq_zero.1 (by linarith : β * inner ℝ (b - c i) n₁ = 0)).resolve_left hβ.ne'
  have hab1 : inner ℝ (b - a) n₁ = 0 := by
    rw [show b - a = (b - c i) - (a - c i) by abel, inner_sub_left, ha0, hb0, sub_zero]
  intro x
  have := par2 hba hab1 (sub_ne_zero.2 (Ne.symm hab)) x
  rwa [e11, one_mul] at this

/-- The mover's normal is `± n₁`. -/
theorem sigma_abs {n n₁ : P} (hn : ‖n‖ = 1) (hpar : ∀ x, inner ℝ n x = inner ℝ n n₁ * inner ℝ n₁ x) :
    |inner ℝ n n₁| = 1 := by
  have enn : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hσ2 : inner ℝ n n₁ * inner ℝ n n₁ = 1 := by
    have := hpar n
    rw [enn, real_inner_comm n n₁] at this
    linarith
  have : |inner ℝ n n₁| * |inner ℝ n n₁| = 1 := by rw [← abs_mul, hσ2, abs_one]
  exact (mul_self_eq_one_iff.1 this).resolve_right
    (fun h => by linarith [abs_nonneg (inner ℝ n n₁)])

/-- **The nearer line neighbour of an R2 mover is within its distance to a corner on its
line.** -/
theorem near_nbr {k : ℕ} {c : Config k} (hinj : Function.Injective c) {l : Fin k → Fin 2}
    {i j : Fin k} {a b n : P} (hi : ExtIn c i) (hji : j ≠ i)
    (hb : Bdry (c j) (pts (gview c l j)) a b n) (huq : inner ℝ (c i - c j) n = 0) :
    min (dist (c j) a) (dist (c j) b) ≤ ‖c j - c i‖ := by
  obtain ⟨ha, hbV, hab, hseg, hn, hba, -⟩ := hb
  have hn0 : n ≠ 0 := fun h => by rw [h, norm_zero] at hn; exact zero_ne_one hn
  obtain ⟨ma, hma⟩ := mem_pts_gview ha
  obtain ⟨mb, hmb⟩ := mem_pts_gview hbV
  obtain ⟨α, β, hα, hβ, hαβ, hq⟩ := hseg
  have hba0 : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have hcol := par2 (w := n) (n := c i - c j) (m := b - a)
    (by rw [real_inner_comm]; exact huq) (by rw [real_inner_comm]; exact hba) hn0
  have hG : 0 < inner ℝ (b - a) (b - a) := real_inner_self_pos.2 hba0
  obtain ⟨t, hv⟩ : ∃ t : ℝ, c i - c j = t • (b - a) := by
    refine ⟨inner ℝ (c i - c j) (b - a) / inner ℝ (b - a) (b - a), ?_⟩
    apply ext_inner_right ℝ
    intro x
    rw [real_inner_smul_left, div_mul_eq_mul_div, eq_div_iff hG.ne']
    linear_combination hcol x
  have hbq : b - c j = α • (b - a) := by
    rw [← hq, show β = 1 - α by linarith]
    module
  have haq : a - c j = (-β) • (b - a) := by
    rw [← hq, show α = 1 - β by linarith]
    module
  rw [norm_sub_rev]
  rcases lt_trichotomy t 0 with htn | ht0 | htp
  · refine (min_le_left _ _).trans ?_
    rw [dist_eq_norm, norm_sub_rev, ← hma]
    apply not_beyond hi hji (div_pos (neg_pos.2 htn) hβ)
    rw [hma, hv, haq, smul_smul]
    congr 1
    field_simp
  · exfalso
    rw [ht0, zero_smul, sub_eq_zero] at hv
    exact hji (hinj hv).symm
  · refine (min_le_right _ _).trans ?_
    rw [dist_eq_norm, norm_sub_rev, ← hmb]
    apply not_beyond hi hji (div_pos htp hα)
    rw [hmb, hv, hbq, smul_smul]
    congr 1
    field_simp

/-- **The robot seen towards `c j₂`** has sine `|⟪c j₂ - c i, n₁⟫| / ‖c j₂ - c j‖`. -/
theorem seen_sine {k : ℕ} {c : Config k} (hinj : Function.Injective c) {l : Fin k → Fin 2}
    {i j j₂ : Fin k} {n n₁ : P} (hj2 : j₂ ≠ j)
    (hpar : ∀ x, inner ℝ n x = inner ℝ n n₁ * inner ℝ n₁ x) (hσabs : |inner ℝ n n₁| = 1)
    (hq1 : inner ℝ (c j - c i) n₁ = 0) (s2 : inner ℝ (c j₂ - c i) n₁ < 0) :
    ∃ x ∈ pts (gview c l j), sineTo (c j) n x = -inner ℝ (c j₂ - c i) n₁ / ‖c j₂ - c j‖ := by
  obtain ⟨j', -, hsee, μ, hμ0, -, hμ⟩ := SeenFirst.seen_first k c hinj j j₂ hj2
  refine ⟨c j', mem_pts_gview_of_sees hsee, ?_⟩
  have hzq1 : inner ℝ n₁ (c j₂ - c j) = inner ℝ (c j₂ - c i) n₁ := by
    rw [real_inner_comm (c j₂ - c j) n₁, show c j₂ - c j = (c j₂ - c i) - (c j - c i) by abel,
      inner_sub_left, hq1, sub_zero]
  have hxq : inner ℝ (c j' - c j) n = μ * (inner ℝ n n₁ * inner ℝ (c j₂ - c i) n₁) := by
    rw [hμ, real_inner_smul_left, real_inner_comm n (c j₂ - c j), hpar (c j₂ - c j), hzq1]
  have hσ0 : inner ℝ n n₁ ≠ 0 := by
    intro h
    rw [h, abs_zero] at hσabs
    exact zero_ne_one hσabs
  have hne : inner ℝ (c j' - c j) n ≠ 0 := by
    rw [hxq]
    exact mul_ne_zero hμ0.ne' (mul_ne_zero hσ0 s2.ne)
  unfold sineTo
  rw [ite_eq_right hne, hxq, hμ, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hμ0,
    hσabs, one_mul, abs_of_neg s2]
  exact mul_div_mul_left _ _ hμ0.ne'

/-- Arithmetic step: from `L * Z ≤ W * A / 4`, the key inequality `W * A * (1 + cc) < 4 * B * Z`, `0 ≤ 1 + cc` and `0 < Z`, conclude `L * (1 + cc) < B`. -/
theorem arith_LB {L Z W A B cc : ℝ} (hLZ : L * Z ≤ W * A / 4) (hkey : W * A * (1 + cc) < 4 * B * Z)
    (h1c : 0 ≤ 1 + cc) (hZ : 0 < Z) : L * (1 + cc) < B := by
  have : L * (1 + cc) * Z < B * Z := by nlinarith [mul_le_mul_of_nonneg_right hLZ h1c]
  exact lt_of_mul_lt_mul_right this hZ.le

/-- Arithmetic step: if `L * (1 + cc) < -Q`, `0 < θ ≤ 1`, `σ ≤ 1`, `0 < L` and `0 ≤ 1 + cc`, then `0 + Q + θ * L * (σ + σ * cc) < 0`. -/
theorem arith_final {θ L σ cc Q : ℝ} (hLB : L * (1 + cc) < -Q) (hθ : θ ≤ 1) (h0 : 0 < θ)
    (hσ : σ ≤ 1) (hL : 0 < L) (h1c : 0 ≤ 1 + cc) : 0 + Q + θ * L * (σ + σ * cc) < 0 := by
  have h1 : θ * σ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hσ h0.le
    linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg hL.le h1c)]

/-- Arithmetic step: from `L ≤ M / 4 * s`, `s = A / Z`, `M ≤ W`, `0 < A` and `0 < Z`, conclude `L * Z ≤ W * A / 4`. -/
theorem arith_LZ {L M W A Z s : ℝ} (hL : L ≤ M / 4 * s) (hs : s = A / Z) (hM : M ≤ W)
    (hA : 0 < A) (hZ : 0 < Z) : L * Z ≤ W * A / 4 := by
  subst hs
  have h1 : L ≤ W / 4 * (A / Z) :=
    hL.trans (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hA.le hZ.le))
  calc L * Z ≤ W / 4 * (A / Z) * Z := mul_le_mul_of_nonneg_right h1 hZ.le
    _ = W * A / 4 := by
        rw [mul_assoc, div_mul_cancel₀ _ hZ.ne']
        ring

/-- **An R2 mover on a supporting line** (through the corner `c i`, normal `n₁`) moves less than
the other supporting line (normal `n₂`) leaves room for: the move stays in
`⟪x - c i, n₁ + n₂⟫ < 0`. -/
theorem on_line {k : ℕ} {c : Config k} (hinj : Function.Injective c) (l : Fin k → Fin 2)
    {i j j₂ : Fin k} {a b n n₁ n₂ : P} (hi : ExtIn c i) (hji : j ≠ i)
    (hb : Bdry (c j) (pts (gview c l j)) a b n) (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1)
    (h1 : ∀ x, inner ℝ (c x - c i) n₁ ≤ 0)
    (hq1 : inner ℝ (c j - c i) n₁ = 0) (hq2 : inner ℝ (c j - c i) n₂ < 0)
    (e2 : inner ℝ (c j₂ - c i) n₂ = 0) (s2 : inner ℝ (c j₂ - c i) n₁ < 0)
    {θ : ℝ} (h0 : 0 < θ) (h1' : θ ≤ 1) :
    inner ℝ (c j + θ • (outDest (c j) a b n (pts (gview c l j)) - c j) - c i) (n₁ + n₂) < 0 := by
  have hn := hb.2.2.2.2.1
  have hpar := nbr_par hb hn₁ h1 hq1
  have hσabs := sigma_abs hn hpar
  have hσ1 : inner ℝ n n₁ ≤ 1 := hσabs ▸ le_abs_self _
  have huq : inner ℝ (c i - c j) n = 0 := by
    rw [real_inner_comm n (c i - c j), hpar (c i - c j), show c i - c j = -(c j - c i) by abel,
      inner_neg_right, real_inner_comm (c j - c i) n₁, hq1, neg_zero, mul_zero]
  have hmin := near_nbr hinj hi hji hb huq
  have hj2 : j₂ ≠ j := by
    rintro rfl
    linarith
  obtain ⟨x, hx, hsine⟩ := seen_sine (l := l) hinj hj2 hpar hσabs hq1 s2
  have hA : 0 < -inner ℝ (c j₂ - c i) n₁ := neg_pos.2 s2
  have hZ : 0 < ‖c j₂ - c j‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hj2 (hinj h))
  have hL := stepLen_le (p := c j) (a := a) (b := b) (V := pts (gview c l j)) hn hx
  have hLpos := stepLen_pos hb
  have hc := abs_real_inner_le_norm n₁ n₂
  rw [hn₁, hn₂, one_mul] at hc
  have hN2 : ‖n₂ - n₁‖ ^ 2 = 2 - 2 * inner ℝ n₁ n₂ := by
    rw [norm_sub_sq_real, hn₁, hn₂, real_inner_comm n₁ n₂]
    ring
  have hZN : -inner ℝ (c j₂ - c i) n₁ + -inner ℝ (c j - c i) n₂ ≤
      ‖c j₂ - c j‖ * ‖n₂ - n₁‖ := by
    have e : inner ℝ (c j₂ - c j) (n₂ - n₁) =
        -inner ℝ (c j₂ - c i) n₁ + -inner ℝ (c j - c i) n₂ := by
      rw [show c j₂ - c j = (c j₂ - c i) - (c j - c i) by abel, inner_sub_left, inner_sub_right,
        inner_sub_right, e2, hq1]
      ring
    rw [← e]
    exact real_inner_le_norm _ _
  have hlag := lagrange hq1 hn₁ hn₂
  rw [real_inner_self_eq_norm_sq] at hlag
  have hkey := key_ineq (norm_nonneg (c j - c i)) hA (neg_pos.2 hq2) hZ.le (norm_nonneg _)
    (abs_le.1 hc).1 (abs_le.1 hc).2 hN2 hZN (by rw [neg_sq]; exact hlag)
  have hLZ := arith_LZ hL hsine hmin hA hZ
  have h1c : 0 ≤ 1 + inner ℝ n₁ n₂ := by linarith [(abs_le.1 hc).1]
  have hLB := arith_LB hLZ hkey h1c hZ
  rw [move_expand, inner_add_left, real_inner_smul_left, inner_add_right, inner_add_right, hq1,
    hpar n₂]
  exact arith_final hLB h1' h0 hσ1 hLpos h1c

/-- **A corner stays a corner after one round**, assuming `MoverInsideStmt` and `CornerWedgeStmt`: the corner does not move, and in the collinear case (direction `-e`) or at a wedge (direction `n₁ + n₂`) every other new point stays strictly separated from it, so `CornerPersistStmt` holds. -/
theorem corner_persists (hK : MoverInsideStmt) (hW : CornerWedgeStmt) : CornerPersistStmt := by
  intro k c c' l l' hR hInv i hi
  have hinj := hInv.1
  have hci : c' i = c i := round_fixes hR hinj hi
  rcases hW k c hinj i hi with ⟨e, he, hcol⟩ |
      ⟨j₁, j₂, n₁, n₂, hn₁, hn₂, h1, h2, e1, e2, s1, s2⟩
  · have hP : ∀ m, m ≠ i → inner ℝ (c m - c i) (-e) < 0 := by
      intro m hm
      obtain ⟨s, hs, hse⟩ := hcol m
      have hs0 : 0 < s := by
        rcases hs.eq_or_lt with h | h
        · exfalso
          rw [← h, zero_smul, sub_eq_zero] at hse
          exact hm (hinj hse)
        · exact h
      rw [hse, inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have := norm_pos_iff.2 he
      nlinarith [mul_pos hs0 (pow_pos this 2)]
    refine sep_round hR hci hP ?_
    intro j hj a b n hb θ h0 h1
    obtain ⟨ha, hbV, hab, -, -, hba, -⟩ := hb
    obtain ⟨ma, rfl⟩ := mem_pts_gview ha
    obtain ⟨mb, rfl⟩ := mem_pts_gview hbV
    obtain ⟨sa, -, hsa⟩ := hcol ma
    obtain ⟨sb, -, hsb⟩ := hcol mb
    have hen : inner ℝ e n = 0 := by
      have hd : c mb - c ma = (sb - sa) • e := by
        rw [sub_smul, ← hsa, ← hsb]
        abel
      rw [hd, real_inner_smul_left] at hba
      rcases mul_eq_zero.1 hba with h | h
      · exfalso
        apply hab
        have : c mb - c ma = 0 := by rw [hd, h, zero_smul]
        exact (sub_eq_zero.1 this).symm
      · exact h
    have hne' : inner ℝ n (-e) = 0 := by
      rw [inner_neg_right, real_inner_comm e n, hen, neg_zero]
    rw [move_expand, inner_add_left, real_inner_smul_left, hne', mul_zero, add_zero]
    exact hP j hj
  · have hP : ∀ m, m ≠ i → inner ℝ (c m - c i) (n₁ + n₂) < 0 := by
      intro m hm
      rw [inner_add_right]
      have a1 := h1 m
      have a2 := h2 m
      by_contra hc
      push Not at hc
      have b1 : inner ℝ (c m - c i) n₁ = 0 := by linarith
      have b2 : inner ℝ (c m - c i) n₂ = 0 := by linarith
      exact hm (hinj (sub_eq_zero.1 (indep hn₁ hn₂ b1 b2 e1 s1.ne)))
    have hne1 : c j₁ ≠ c i := by
      intro h
      rw [h, sub_self, inner_zero_left] at s1
      exact lt_irrefl _ s1
    have hne2 : c j₂ ≠ c i := by
      intro h
      rw [h, sub_self, inner_zero_left] at s2
      exact lt_irrefl _ s2
    refine sep_round hR hci hP ?_
    intro j hj a b n hb θ h0 h1'
    rcases (h1 j).lt_or_eq with hq1 | hq1 <;> rcases (h2 j).lt_or_eq with hq2 | hq2
    · rw [inner_add_right]
      have r1 := off_line hK hinj l hb h1 e1 hne1 hq1 h0 h1'
      have r2 := off_line hK hinj l hb h2 e2 hne2 hq2 h0 h1'
      linarith
    · rw [add_comm n₁ n₂]
      exact on_line hinj l hi hj hb hn₂ hn₁ h2 hq2 hq1 e1 s1 h0 h1'
    · exact on_line hinj l hi hj hb hn₁ hn₂ h1 hq1 hq2 e2 s2 h0 h1'
    · exfalso
      exact hj (hinj (sub_eq_zero.1 (indep hn₁ hn₂ hq1 hq2 e1 s1.ne)))

end MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.CornerPersist
