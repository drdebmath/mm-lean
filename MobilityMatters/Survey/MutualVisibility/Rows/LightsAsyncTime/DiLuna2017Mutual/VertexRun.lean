module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.DiLuna2017Mutual.View
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.DiLuna2017Mutual.VertexGeom
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC rigid ([DiLuna2017Mutual]): the vertex phase

Hub task #1862, part (V) of the argument in `Program.lean`.  All robots are on the boundary of the
hull and nobody has a real move pending.  Robots on the boundary have a cyclic order `ρ`; a corner
that sees only `Ext` moves by its default move, and the invariant `VertexGeom.Core` keeps weakly
convex position with stale targets.  A robot that has moved is on no line with two others, so it is
seen by all.

| source | Lean name | status |
|---|---|---|
| robots on the boundary have a cyclic order | `order_exists` | PROVED |
| the default target uses the two neighbours in this order | `CP.dflt_eq` | PROVED |
| [DiLuna2017Mutual] Lemma 4.8 pp. 38-39 in ASYNC: every event keeps the invariant | `V.step` | PROVED |
| the final configuration has no hidden pair | `all_see` | PROVED |
| [DiLuna2017Mutual] Theorem 5.1 pp. 44-45, vertex phase: no meeting, an end, complete visibility | `vertex_phase` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.VertexRun

open MobilityMatters MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Run
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.View
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.VertexGeom
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program (IsExt)

variable {k : ℕ} {ρ : Fin k ≃ Fin k} {c : Config k}

/-! ## The cyclic order of robots on the boundary -/

theorem tri_inn (p x z : P) : inner ℝ (z - p) (perp (x - p)) = tri p x z := by
  rw [inn]; simp only [perp0, perp1, PiLp.sub_apply, tri]; ring

/-- Weakly convex position in the cyclic order `ρ`. -/
def CP (ρ : Fin k ≃ Fin k) (c : Config k) : Prop :=
  ∀ i j l, cyc ρ i j l → 0 ≤ tri (c i) (c j) (c l)

/-- A point of the cone of `p`, `r` about an inner point `o` that is on a supporting line is not
inside the triangle. -/
theorem cone {o p q r n : P} (h1 : 0 ≤ tri o p q) (h2 : 0 ≤ tri o q r) (_h3 : 0 < tri o p r)
    (hp : inner ℝ (p - q) n ≤ 0) (hr : inner ℝ (r - q) n ≤ 0) (ho : inner ℝ (o - q) n < 0) :
    0 ≤ tri p q r := by
  have e : tri o p r * inner ℝ (q - o) n =
      tri o q r * inner ℝ (p - o) n + tri o p q * inner ℝ (r - o) n := by
    simp only [inn, tri, PiLp.sub_apply]; ring
  have e2 : tri p q r = tri o p q + tri o q r - tri o p r := by unfold tri; ring
  have a1 : inner ℝ (p - q) n = inner ℝ (p - o) n - inner ℝ (q - o) n := by
    rw [← inner_sub_left]; congr 1; abel
  have a2 : inner ℝ (r - q) n = inner ℝ (r - o) n - inner ℝ (q - o) n := by
    rw [← inner_sub_left]; congr 1; abel
  have a3 : inner ℝ (o - q) n = -inner ℝ (q - o) n := by rw [← inner_neg_left]; congr 1; abel
  rw [e2]
  have b1 := mul_le_mul_of_nonneg_left (show inner ℝ (p - o) n ≤ inner ℝ (q - o) n by linarith) h2
  have b2 := mul_le_mul_of_nonneg_left (show inner ℝ (r - o) n ≤ inner ℝ (q - o) n by linarith) h1
  have b3 : 0 < inner ℝ (q - o) n := by linarith
  have b4 : 0 ≤ (tri o p q + tri o q r - tri o p r) * inner ℝ (q - o) n := by linarith
  exact nonneg_of_mul_nonneg_left b4 b3

/-- **Robots that are all on the boundary have a cyclic order.** -/
theorem order_exists (hS : ∀ i, Supp c i) {a b d : Fin k} (hD : tri (c a) (c b) (c d) ≠ 0) :
    ∃ ρ : Fin k ≃ Fin k, CP ρ c := by
  set o : P := (1 / 3 : ℝ) • (c a + c b + c d) with ho
  have hin : ∀ i n, n ≠ 0 → (∀ j, inner ℝ (c j - c i) n ≤ 0) → inner ℝ (o - c i) n < 0 := by
    intro i n hn hs
    have e : inner ℝ (o - c i) n = 1 / 3 * (inner ℝ (c a - c i) n + inner ℝ (c b - c i) n +
        inner ℝ (c d - c i) n) := by
      rw [ho]; simp only [inn, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
    have ha := hs a; have hb := hs b; have hd := hs d
    rw [e]
    by_contra hno
    have ha0 : inner ℝ (c a - c i) n = 0 := by linarith
    have hb0 : inner ℝ (c b - c i) n = 0 := by linarith
    have hd0 : inner ℝ (c d - c i) n = 0 := by linarith
    apply hD
    simp only [inn, PiLp.sub_apply] at ha0 hb0 hd0
    have h2 := (ne_zero_iff n).1 hn
    have hor : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
      by_contra h; push Not at h; rw [h.1, h.2] at h2; simp at h2
    unfold tri
    rcases hor with h | h
    · apply mul_left_cancel₀ h
      linear_combination (c d 1 - c a 1) * (hb0 - ha0) - (c b 1 - c a 1) * (hd0 - ha0)
    · apply mul_left_cancel₀ h
      linear_combination -(c d 0 - c a 0) * (hb0 - ha0) + (c b 0 - c a 0) * (hd0 - ha0)
  let z : Fin k → ℂ := fun i => ⟨c i 0 - o 0, c i 1 - o 1⟩
  let θ : Fin k → ℝ := fun i => (z i).arg
  have hcr : ∀ i j, tri o (c i) (c j) = ‖z i‖ * ‖z j‖ * Real.sin (θ j - θ i) := by
    intro i j
    rw [Real.sin_sub]
    have h1 := Complex.norm_mul_cos_arg (z i)
    have h2 := Complex.norm_mul_sin_arg (z i)
    have h3 := Complex.norm_mul_cos_arg (z j)
    have h4 := Complex.norm_mul_sin_arg (z j)
    calc tri o (c i) (c j) = (z i).re * (z j).im - (z i).im * (z j).re := by unfold tri; ring
      _ = _ := by rw [← h1, ← h2, ← h3, ← h4]; ring
  have hz : ∀ i, 0 < ‖z i‖ := by
    intro i
    rw [norm_pos_iff]
    intro h
    obtain ⟨n, hn, hs⟩ := hS i
    have h1 := hin i n hn hs
    have h2 : o = c i := by
      have hr := congrArg Complex.re h; have hi := congrArg Complex.im h
      have hr' : c i 0 - o 0 = 0 := hr
      have hi' : c i 1 - o 1 = 0 := hi
      exact pext (by linarith) (by linarith)
    rw [h2, sub_self, inner_zero_left] at h1
    exact lt_irrefl _ h1
  have hge : ∀ i j, 0 ≤ Real.sin (θ j - θ i) → 0 ≤ tri o (c i) (c j) := fun i j h => by
    rw [hcr]; exact mul_nonneg (mul_pos (hz i) (hz j)).le h
  have hgt : ∀ i j, 0 < Real.sin (θ j - θ i) → 0 < tri o (c i) (c j) := fun i j h => by
    rw [hcr]; exact mul_pos (mul_pos (hz i) (hz j)) h
  have hcone : ∀ i j l, 0 ≤ Real.sin (θ j - θ i) → 0 ≤ Real.sin (θ l - θ j) →
      0 < Real.sin (θ l - θ i) → 0 ≤ tri (c i) (c j) (c l) := by
    intro i j l h1 h2 h3
    obtain ⟨n, hn, hs⟩ := hS j
    exact cone (hge _ _ h1) (hge _ _ h2) (hgt _ _ h3) (hs i) (hs l) (hin j n hn hs)
  have hsum : ∀ i j l, tri (c i) (c j) (c l) =
      tri o (c i) (c j) + tri o (c j) (c l) + tri o (c l) (c i) := by
    intro i j l; unfold tri; ring
  have hneg : ∀ x, Real.pi ≤ x → x ≤ 2 * Real.pi → 0 ≤ Real.sin (-x) := by
    intro x h1 h2
    have : Real.sin (-x) = Real.sin (2 * Real.pi - x) := by
      rw [Real.sin_two_pi_sub, Real.sin_neg]
    rw [this]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hneg' : ∀ x, Real.pi < x → x < 2 * Real.pi → 0 < Real.sin (-x) := by
    intro x h1 h2
    have : Real.sin (-x) = Real.sin (2 * Real.pi - x) := by
      rw [Real.sin_two_pi_sub, Real.sin_neg]
    rw [this]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have main : ∀ i j l, θ i ≤ θ j → θ j ≤ θ l → 0 ≤ tri (c i) (c j) (c l) := by
    intro i j l hij hjl
    have b1 := Complex.neg_pi_lt_arg (z i)
    have b2 := Complex.arg_le_pi (z l)
    have b1' : -Real.pi < θ i := b1
    have b2' : θ l ≤ Real.pi := b2
    have hpi := Real.pi_pos
    by_cases hSl : θ l - θ i < Real.pi
    · by_cases h0 : θ l - θ i = 0
      · have e1 : θ j - θ i = 0 := by linarith
        have e2 : θ l - θ j = 0 := by linarith
        have e3 : θ i - θ l = 0 := by linarith
        rw [hsum, hcr, hcr, hcr, e1, e2, e3]; simp
      · have h1 : 0 < θ l - θ i := lt_of_le_of_ne (by linarith) (Ne.symm h0)
        exact hcone i j l (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
          (Real.sin_pos_of_pos_of_lt_pi h1 hSl)
    · have h1 : Real.pi ≤ θ l - θ i := not_lt.1 hSl
      have h2 : 0 ≤ Real.sin (θ i - θ l) := by
        have := hneg (θ l - θ i) h1 (by linarith)
        rwa [neg_sub] at this
      by_cases hA : Real.pi < θ j - θ i
      · rw [← tri_rot]
        refine hcone j l i (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) h2 ?_
        have := hneg' (θ j - θ i) hA (by linarith)
        rwa [neg_sub] at this
      by_cases hB : Real.pi < θ l - θ j
      · rw [← tri_rot, ← tri_rot]
        refine hcone l i j h2 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) ?_
        have := hneg' (θ l - θ j) hB (by linarith)
        rwa [neg_sub] at this
      · rw [hsum]
        have h3 := hge i j (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
        have h4 := hge j l (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
        have h5 := hge l i h2
        linarith
  let σ := Tuple.sort θ
  have hmono : Monotone (θ ∘ σ) := Tuple.monotone_sort θ
  have hle : ∀ i j, (σ.symm i).val < (σ.symm j).val → θ i ≤ θ j := by
    intro i j h
    have := hmono (show σ.symm i ≤ σ.symm j from h.le)
    simpa using this
  refine ⟨σ.symm, fun i j l h => ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact main i j l (hle _ _ h1) (hle _ _ h2)
  · rw [← tri_rot]; exact main j l i (hle _ _ h1) (hle _ _ h2)
  · rw [← tri_rot, ← tri_rot]; exact main l i j (hle _ _ h1) (hle _ _ h2)

/-! ## Hull neighbours -/

/-- A point on the line through `p` and `x`. -/
theorem par {p x y : P} (hx : x ≠ p) (h : tri p x y = 0) : ∃ μ : ℝ, y - p = μ • (x - p) := by
  have h2 := (ne_zero_iff (x - p)).1 (sub_ne_zero.2 hx)
  simp only [PiLp.sub_apply] at h2
  refine ⟨((y 0 - p 0) * (x 0 - p 0) + (y 1 - p 1) * (x 1 - p 1)) /
    ((x 0 - p 0) * (x 0 - p 0) + (x 1 - p 1) * (x 1 - p 1)), pext ?_ ?_⟩ <;>
  · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff h2.ne']
    unfold tri at h
    first
      | linear_combination (-(x 1 - p 1)) * h
      | linear_combination (x 0 - p 0) * h

theorem seg_of_neg {p x y : P} {μ : ℝ} (hμ : μ < 0) (h : y - p = μ • (x - p)) :
    p ∈ openSegment ℝ x y := by
  have h1 : 0 < 1 - μ := by linarith
  refine ⟨-μ / (1 - μ), 1 / (1 - μ), div_pos (by linarith) h1, div_pos one_pos h1, by field_simp; ring, ?_⟩
  have hy : y = p + μ • (x - p) := by rw [← h]; abel
  rw [hy]
  apply pext <;>
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp; ring

/-- Three robots of the configuration are not on a line. -/
def NL (c : Config k) : Prop := ∃ i j l, tri (c i) (c j) (c l) ≠ 0

theorem NL.not_lined (h : NL c) (x : P) : ¬ ∃ n : P, n ≠ 0 ∧ ∀ j, inner ℝ (c j - x) n = 0 := by
  rintro ⟨n, hn, h0⟩
  obtain ⟨a, b, d, hD⟩ := h
  apply hD
  have ha0 := h0 a; have hb0 := h0 b; have hd0 := h0 d
  simp only [inn, PiLp.sub_apply] at ha0 hb0 hd0
  have h2 := (ne_zero_iff n).1 hn
  have hor : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
    by_contra h; push Not at h; rw [h.1, h.2] at h2; simp at h2
  unfold tri
  rcases hor with h | h
  · apply mul_left_cancel₀ h
    linear_combination (c d 1 - c a 1) * (hb0 - ha0) - (c b 1 - c a 1) * (hd0 - ha0)
  · apply mul_left_cancel₀ h
    linear_combination -(c d 0 - c a 0) * (hb0 - ha0) + (c b 0 - c a 0) * (hd0 - ha0)

theorem CP.supp (h : CP ρ c) (hc : Function.Injective c) (hk : 3 ≤ k) (x : Fin k) : Supp c x := by
  obtain ⟨hbx, -, -⟩ := nx_ne (ρ := ρ) hk x
  refine ⟨-perp (c (nx ρ x) - c x), ?_, fun j => ?_⟩
  · have := (ne_zero_iff (c (nx ρ x) - c x)).1 (sub_ne_zero.2 fun h => hbx (hc h))
    rw [neg_ne_zero, ne_zero_iff]; simp only [perp0, perp1]; linarith
  · rw [inner_neg_right, tri_inn]
    by_cases h1 : j = x
    · rw [h1, tri_o]; simp
    by_cases h2 : j = nx ρ x
    · rw [h2, tri_m]; simp
    · have := h _ _ _ (nx_cyc h1 h2); linarith

/-- Between its neighbours in the order, or a strict corner. -/
theorem CP.mid_of_zero (h : CP ρ c) (hc : Function.Injective c) (hk : 3 ≤ k) (hN : NL c)
    {x : Fin k} (h0 : tri (c (pv ρ x)) (c x) (c (nx ρ x)) = 0) :
    c x ∈ openSegment ℝ (c (pv ρ x)) (c (nx ρ x)) := by
  obtain ⟨hbx, hax, hba⟩ := nx_ne (ρ := ρ) hk x
  obtain ⟨μ, hμ⟩ := par (p := c x) (x := c (pv ρ x)) (y := c (nx ρ x)) (fun h => hax (hc h))
    (by rw [tri_swap, h0, neg_zero])
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_smul, sub_eq_zero] at hμ
    exact hbx (hc hμ)
  rcases lt_or_gt_of_ne hμ0 with h1 | h1
  · exact seg_of_neg h1 hμ
  · exfalso
    apply hN.not_lined (c x)
    refine ⟨perp (c (nx ρ x) - c x), ?_, fun j => ?_⟩
    · have := (ne_zero_iff (c (nx ρ x) - c x)).1 (sub_ne_zero.2 fun h => hbx (hc h))
      rw [ne_zero_iff]; simp only [perp0, perp1]; linarith
    · rw [tri_inn]
      have e : tri (c x) (c (nx ρ x)) (c j) = -(μ * tri (c (pv ρ x)) (c x) (c j)) := by
        have e0 := congrArg (fun v : P => v 0) hμ
        have e1 := congrArg (fun v : P => v 1) hμ
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at e0 e1
        unfold tri
        rw [e0, e1]; ring
      by_cases h2 : j = x
      · rw [h2, tri_o]
      by_cases h3 : j = nx ρ x
      · rw [h3, tri_m]
      by_cases h4 : j = pv ρ x
      · rw [e, h4, tri_o]; simp
      · have a1 := h _ _ _ (nx_cyc h2 h3)
        have a2 := h _ _ _ (pv_cyc h2 h4)
        have a3 := mul_nonneg h1.le a2
        linarith

theorem CP.nonneg (h : CP ρ c) (hk : 3 ≤ k) (x : Fin k) :
    0 ≤ tri (c (pv ρ x)) (c x) (c (nx ρ x)) := by
  obtain ⟨hbx, hax, hba⟩ := nx_ne (ρ := ρ) hk x
  exact h _ _ _ (pv_cyc hbx hba)

theorem CP.pos_of_ext (h : CP ρ c) (hc : Function.Injective c) (hk : 3 ≤ k) (hN : NL c) {x : Fin k}
    (hx : c x ∉ convexHull ℝ (c '' {j | j ≠ x})) : 0 < tri (c (pv ρ x)) (c x) (c (nx ρ x)) := by
  obtain ⟨hbx, hax, hba⟩ := nx_ne (ρ := ρ) hk x
  refine lt_of_le_of_ne (h.nonneg hk x) fun h0 => hx ?_
  exact segment_subset_convexHull (Set.mem_image_of_mem c (show pv ρ x ∈ {j | j ≠ x} from hax))
    (Set.mem_image_of_mem c (show nx ρ x ∈ {j | j ≠ x} from hbx))
    (openSegment_subset_segment ℝ _ _ (h.mid_of_zero hc hk hN h0.symm))

theorem CP.ext_of_pos (h : CP ρ c) {x : Fin k}
    (hD : 0 < tri (c (pv ρ x)) (c x) (c (nx ρ x))) : c x ∉ convexHull ℝ (c '' {j | j ≠ x}) := by
  set n : P := perp (c (nx ρ x) - c x) - perp (c (pv ρ x) - c x) with hn
  have e : ∀ y : P, inner ℝ (y - c x) n = tri (c x) (c (nx ρ x)) y + tri (c (pv ρ x)) (c x) y := by
    intro y; rw [hn, inner_sub_right, tri_inn, tri_inn, tri_swap (c (pv ρ x))]; ring
  have hsub : c '' {j | j ≠ x} ⊆ {y | inner ℝ (c x) n < inner ℝ y n} := by
    rintro _ ⟨j, hj, rfl⟩
    have h1 := e (c j)
    rw [inner_sub_left] at h1
    show inner ℝ (c x) n < inner ℝ (c j) n
    have a1 : 0 ≤ tri (c x) (c (nx ρ x)) (c j) := by
      by_cases h3 : j = nx ρ x
      · rw [h3, tri_m]
      · exact h _ _ _ (nx_cyc hj h3)
    have a2 : 0 ≤ tri (c (pv ρ x)) (c x) (c j) := by
      by_cases h3 : j = pv ρ x
      · rw [h3, tri_o]
      · exact h _ _ _ (pv_cyc hj h3)
    by_cases h3 : j = nx ρ x
    · rw [h3] at h1 ⊢; rw [tri_m] at h1; linarith
    by_cases h4 : j = pv ρ x
    · rw [h4] at h1 ⊢; rw [tri_o, tri_rot] at h1; linarith
    · have a3 : 0 ≤ tri (c (nx ρ x)) (c j) (c (pv ρ x)) :=
        h _ _ _ (cyc_trans (nx_cyc hj h3) (cyc_rot (pv_cyc hj h4)))
      have a4 : tri (c (nx ρ x)) (c j) (c (pv ρ x)) + tri (c (pv ρ x)) (c x) (c (nx ρ x)) =
          tri (c x) (c (nx ρ x)) (c j) + tri (c (pv ρ x)) (c x) (c j) := by unfold tri; ring
      linarith
  intro hx
  have hcv : Convex ℝ {y : P | inner ℝ (c x) n < inner ℝ y n} := by
    intro y hy z hz a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hy hz ⊢
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have := mean_pos ha hb hab (u := inner ℝ y n - inner ℝ (c x) n)
      (v := inner ℝ z n - inner ℝ (c x) n) (fun _ => by linarith) (fun _ => by linarith)
    obtain rfl : b = 1 - a := by linarith
    linarith
  have hm : inner ℝ (c x) n < inner ℝ (c x) n := convexHull_min hsub hcv hx
  exact lt_irrefl _ hm

/-- Two seen robots on one ray are the same robot. -/
theorem ray_unique (hc : Function.Injective c) {x i j : Fin k} (hi : i ≠ x) (hj : j ≠ x)
    (si : SeesOpaque c x i) (sj : SeesOpaque c x j) {μ : ℝ} (hμ : 0 < μ)
    (h : c j - c x = μ • (c i - c x)) : i = j := by
  by_contra hij
  have key : ∀ u v : Fin k, ∀ ν : ℝ, u ≠ x → u ≠ v → SeesOpaque c x v → 0 < ν → ν < 1 →
      c u - c x = ν • (c v - c x) → False := by
    intro u v ν hu huv hs h0 h1 he
    refine hs u hu huv ⟨1 - ν, ν, by linarith, h0, by ring, ?_⟩
    have : c u = c x + ν • (c v - c x) := by rw [← he]; abel
    rw [this]; module
  rcases lt_trichotomy μ 1 with h1 | h1 | h1
  · exact key j i μ hj (Ne.symm hij) si hμ h1 h
  · rw [h1, one_smul] at h
    exact hij (hc (sub_left_inj.1 h)).symm
  · refine key i j μ⁻¹ hi hij sj (inv_pos.2 hμ) (inv_lt_one_of_one_lt₀ h1) ?_
    rw [h, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]

/-- A strict corner sees its neighbours in the order. -/
theorem CP.sees_nbr (h : CP ρ c) {x : Fin k}
    (hD : 0 < tri (c (pv ρ x)) (c x) (c (nx ρ x))) :
    SeesOpaque c x (pv ρ x) ∧ SeesOpaque c x (nx ρ x) := by
  have key : ∀ l, l ≠ x → l ≠ pv ρ x → l ≠ nx ρ x →
      0 ≤ tri (c (nx ρ x)) (c l) (c (pv ρ x)) := fun l h1 h2 h3 =>
    h _ _ _ (cyc_trans (nx_cyc h1 h3) (cyc_rot (pv_cyc h1 h2)))
  constructor
  · intro l h1 h2 hl
    obtain ⟨β, h3, h4, h5⟩ :=
      MobilityMatters.Survey.MutualVisibility.Shared.openSegment_sub_common hl
    have e : c l = c x + β • (c (pv ρ x) - c x) := by rw [← h5]; abel
    by_cases h6 : l = nx ρ x
    · rw [← h6, e] at hD
      have : tri (c (pv ρ x)) (c x) (c x + β • (c (pv ρ x) - c x)) = 0 := by
        simp only [tri, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
      linarith
    · have h7 := key l h1 h2 h6
      have : tri (c (nx ρ x)) (c l) (c (pv ρ x)) =
          -((1 - β) * tri (c (pv ρ x)) (c x) (c (nx ρ x))) := by
        rw [e]; simp only [tri, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
      have := mul_pos (show 0 < 1 - β by linarith) hD
      linarith
  · intro l h1 h2 hl
    obtain ⟨β, h3, h4, h5⟩ :=
      MobilityMatters.Survey.MutualVisibility.Shared.openSegment_sub_common hl
    have e : c l = c x + β • (c (nx ρ x) - c x) := by rw [← h5]; abel
    by_cases h6 : l = pv ρ x
    · rw [← h6, e] at hD
      have : tri (c x + β • (c (nx ρ x) - c x)) (c x) (c (nx ρ x)) = 0 := by
        simp only [tri, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
      linarith
    · have h7 := key l h1 h6 h2
      have : tri (c (nx ρ x)) (c l) (c (pv ρ x)) =
          -((1 - β) * tri (c (pv ρ x)) (c x) (c (nx ρ x))) := by
        rw [e]; simp only [tri, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
      have := mul_pos (show 0 < 1 - β by linarith) hD
      linarith

/-- **The default target of a corner** is computed from its two neighbours in the order. -/
theorem CP.dflt_eq (h : CP ρ c) (hc : Function.Injective c) (hk : 3 ≤ k) {x : Fin k}
    {l : Fin k → Fin 3} (hx : c x ∉ convexHull ℝ (c '' {j | j ≠ x}))
    (hD : 0 < tri (c (pv ρ x)) (c x) (c (nx ρ x))) :
    dflt (c x) (seen (view c l x)) = mid (c x) (c (pv ρ x)) (c (nx ρ x)) := by
  classical
  obtain ⟨hbx, hax, hba⟩ := nx_ne (ρ := ρ) hk x
  obtain ⟨sa, sb⟩ := h.sees_nbr hD
  have hnz : ∀ j, j ≠ x → perp (c j - c x) ≠ 0 := by
    intro j hj
    have := (ne_zero_iff (c j - c x)).1 (sub_ne_zero.2 fun h => hj (hc h))
    rw [ne_zero_iff]; simp only [perp0, perp1]; linarith
  have hnot : ∀ i j, i ≠ x → j ≠ x → i ≠ j → SeesOpaque c x i → SeesOpaque c x j →
      tri (c x) (c i) (c j) ≠ 0 := by
    intro i j hi hj hij si sj h0
    obtain ⟨μ, hμ⟩ := par (fun h => hi (hc h)) h0
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      rw [zero_smul, sub_eq_zero] at hμ
      exact hj (hc hμ)
    rcases lt_or_gt_of_ne hμ0 with h1 | h1
    · exact hx (segment_subset_convexHull (Set.mem_image_of_mem c (show i ∈ {j | j ≠ x} from hi))
        (Set.mem_image_of_mem c (show j ∈ {j | j ≠ x} from hj))
        (openSegment_subset_segment ℝ _ _ (seg_of_neg h1 hμ)))
    · exact hij (ray_unique hc hi hj si sj h1 hμ)
  have hfil : (seen (view c l x)).filter (Nbr (c x) (seen (view c l x))) =
      {c (pv ρ x), c (nx ρ x)} := by
    ext y
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, -, hyx, n, hn, h0, hs⟩
      rw [half_view hc] at hs
      obtain ⟨j, hj, rfl⟩ := mem_seen.1 hy
      have hjx : j ≠ x := fun h => hyx (by rw [h])
      have sj := hj.resolve_left hjx
      by_contra hno
      push Not at hno
      have hja : j ≠ pv ρ x := fun h => hno.1 (by rw [h])
      have hjb : j ≠ nx ρ x := fun h => hno.2 (by rw [h])
      -- the normal is a multiple of the turned edge
      obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ∀ z : P, inner ℝ (z - c x) n = ν * tri (c x) (c j) z := by
        have h2 := (ne_zero_iff (c j - c x)).1 (sub_ne_zero.2 hyx)
        refine ⟨inner ℝ (perp (c j - c x)) n /
          ((c j - c x) 0 * (c j - c x) 0 + (c j - c x) 1 * (c j - c x) 1), fun z => ?_⟩
        rw [div_mul_eq_mul_div, eq_div_iff h2.ne']
        simp only [inn, perp0, perp1, PiLp.sub_apply, tri] at h0 ⊢
        linear_combination ((z 0 - c x 0) * (c j 0 - c x 0) + (z 1 - c x 1) * (c j 1 - c x 1)) * h0
      have ha := hs (pv ρ x)
      have hb := hs (nx ρ x)
      rw [hν] at ha hb
      have ta : 0 < tri (c x) (c j) (c (pv ρ x)) :=
        lt_of_le_of_ne (h _ _ _ (cyc_rot (pv_cyc hjx hja))) (hnot j _ hjx hax hja sj sa).symm
      have tb : tri (c x) (c j) (c (nx ρ x)) < 0 := by
        have h1 := h _ _ _ (nx_cyc hjx hjb)
        have h2 : tri (c x) (c (nx ρ x)) (c j) = -tri (c x) (c j) (c (nx ρ x)) := by
          unfold tri; ring
        exact lt_of_le_of_ne (by linarith) (hnot j _ hjx hbx hjb sj sb)
      have hν0 : ν = 0 := by
        rcases lt_trichotomy ν 0 with h1 | h1 | h1
        · have := mul_pos_of_neg_of_neg h1 tb; linarith
        · exact h1
        · have := mul_pos h1 ta; linarith
      apply hn
      have e := hν (n + c x)
      rw [hν0, zero_mul, add_sub_cancel_right] at e
      exact inner_self_eq_zero.1 e
    · rintro (rfl | rfl)
      · have hm := (mem_seen (l := l)).2 ⟨pv ρ x, Or.inr sa, rfl⟩
        refine ⟨hm, hm, fun h => hax (hc h), _, hnz _ hax, by rw [tri_inn, tri_m], ?_⟩
        rw [half_view hc]
        intro j
        rw [tri_inn, tri_swap]
        by_cases h1 : j = x
        · rw [h1, tri_m]; simp
        by_cases h2 : j = pv ρ x
        · rw [h2, tri_o]; simp
        · have := h _ _ _ (pv_cyc h1 h2); linarith
      · have hm := (mem_seen (l := l)).2 ⟨nx ρ x, Or.inr sb, rfl⟩
        refine ⟨hm, hm, fun h => hbx (hc h), -perp (c (nx ρ x) - c x),
          neg_ne_zero.2 (hnz _ hbx), by rw [inner_neg_right, tri_inn, tri_m, neg_zero], ?_⟩
        rw [half_view hc]
        intro j
        rw [inner_neg_right, tri_inn]
        by_cases h1 : j = x
        · rw [h1, tri_o]; simp
        by_cases h2 : j = nx ρ x
        · rw [h2, tri_m]; simp
        · have := h _ _ _ (nx_cyc h1 h2); linarith
  unfold dflt
  rw [hfil, Finset.sum_pair (fun h => hba (hc h).symm)]
  apply pext <;>
  · rw [mid_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.VertexRun

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.VertexRun

open MobilityMatters MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Run
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.View
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.VertexGeom

variable {k : ℕ} {ρ : Fin k ≃ Fin k} {c : Config k}

/-! ## Strict corners and the final configuration -/

/-- Robot `i` is on no line with two other robots. -/
def Str (ρ : Fin k ≃ Fin k) (c : Config k) (i : Fin k) : Prop :=
  ∀ j l, cyc ρ i j l → 0 < tri (c i) (c j) (c l)

theorem Str.ne (h : Str ρ c i) {j l : Fin k} (h1 : j ≠ i) (h2 : l ≠ i) (h3 : j ≠ l) :
    tri (c i) (c j) (c l) ≠ 0 := by
  rcases cyc_total (ρ := ρ) (Ne.symm h1) h3 (Ne.symm h2) with hc | hc
  · exact (h _ _ hc).ne'
  · have := h _ _ hc
    rw [tri_swap] at this
    have e : tri (c l) (c i) (c j) = tri (c i) (c j) (c l) := by unfold tri; ring
    intro h0
    rw [e, h0] at this
    simp at this

theorem tri_param (p q : P) (β : ℝ) : tri p q (p + β • (q - p)) = 0 := by
  simp only [tri, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring

theorem tri_seg {p q r : P} (h : r ∈ openSegment ℝ p q) : tri p q r = 0 := by
  obtain ⟨β, -, -, h5⟩ := MobilityMatters.Survey.MutualVisibility.Shared.openSegment_sub_common h
  have e : r = p + β • (q - p) := by rw [← h5]; abel
  rw [e]; exact tri_param _ _ _

theorem Str.sees (h : Str ρ c i) {j : Fin k} (hj : j ≠ i) :
    SeesOpaque c i j ∧ SeesOpaque c j i := by
  constructor
  · intro l h1 h2 hl
    exact h.ne hj h1 (Ne.symm h2) (tri_seg hl)
  · intro l h1 h2 hl
    rw [openSegment_symm] at hl
    exact h.ne hj h2 (Ne.symm h1) (tri_seg hl)

theorem wmean_eq {p q a b e : ℝ} (hp : 0 < p) (hq : 0 < q) (h : p + q = 1) (he : e = p * a + q * b)
    (h1 : (e ≤ a ∧ e ≤ b) ∨ (a ≤ e ∧ b ≤ e)) : a = e := by
  have h0 : p * (a - e) + q * (b - e) = 0 := by linear_combination -he - e * h
  have : p * (a - e) = 0 := by
    rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := mul_nonneg hp.le (sub_nonneg.2 h1); have := mul_nonneg hq.le (sub_nonneg.2 h2); linarith
    · have := mul_nonneg hp.le (sub_nonneg.2 h1); have := mul_nonneg hq.le (sub_nonneg.2 h2); linarith
  have := (mul_eq_zero.1 this).resolve_left hp.ne'
  linarith

/-- **The final configuration.** If every robot is a strict corner, or of the class `D`, or between
its two neighbours, and nobody but a strict corner is between two robots of `D`, then all robots
see each other. -/
theorem all_see (hcp : CP ρ c) (hc : Function.Injective c) (hk : 3 ≤ k) (hN : NL c)
    {D : Fin k → Prop}
    (h1 : ∀ i, Str ρ c i ∨ D i ∨ tri (c (pv ρ i)) (c i) (c (nx ρ i)) = 0)
    (h2 : ∀ i j l, i ≠ j → D i → D j → ¬ Str ρ c l → c l ∉ openSegment ℝ (c i) (c j)) :
    ∀ i j, i ≠ j → SeesOpaque c i j := by
  classical
  intro i j hij l hli hlj hl
  obtain ⟨β, hβ0, hβ1, hβ⟩ :=
    MobilityMatters.Survey.MutualVisibility.Shared.openSegment_sub_common hl
  -- the line is a supporting line
  obtain ⟨n, hn, hs⟩ := hcp.supp hc hk l
  set u : P := c j - c i with hu
  have hu0 : u ≠ 0 := sub_ne_zero.2 fun h => hij (hc h).symm
  have huu : 0 < inner ℝ u u := real_inner_self_pos.2 hu0
  have hun : inner ℝ u n = 0 := by
    have a1 := hs i; have a2 := hs j
    have e1 : c i - c l = (-β) • u := by
      have : c i - c l = -(c l - c i) := by abel
      rw [this, hβ, neg_smul]
    have e2 : c j - c l = (1 - β) • u := by
      have : c j - c l = u - (c l - c i) := by rw [hu]; abel
      rw [this, hβ]; module
    rw [e1, real_inner_smul_left] at a1
    rw [e2, real_inner_smul_left] at a2
    have b1 : 0 ≤ inner ℝ u n := by nlinarith
    have b2 : inner ℝ u n ≤ 0 := by nlinarith
    exact le_antisymm b2 b1
  have hsi : ∀ m, inner ℝ (c m - c i) n ≤ 0 := by
    intro m
    have e : c m - c i = (c m - c l) + β • u := by rw [← hβ]; abel
    rw [e, inner_add_left, real_inner_smul_left, hun, mul_zero, add_zero]; exact hs m
  let φ : Fin k → ℝ := fun m => inner ℝ (c m - c i) u
  let L : Finset (Fin k) := Finset.univ.filter fun m => tri (c i) (c j) (c m) = 0
  have hpar : ∀ m ∈ L, ∃ μ : ℝ, c m - c i = μ • u ∧ φ m = μ * inner ℝ u u := by
    intro m hm
    obtain ⟨μ, hμ⟩ := par (fun h => hij (hc h).symm) (Finset.mem_filter.1 hm).2
    exact ⟨μ, hμ, by show inner ℝ (c m - c i) u = _; rw [hμ, real_inner_smul_left]⟩
  have hiL : i ∈ L := Finset.mem_filter.2 ⟨Finset.mem_univ _, by unfold tri; ring⟩
  have hjL : j ∈ L := Finset.mem_filter.2 ⟨Finset.mem_univ _, by unfold tri; ring⟩
  have hlL : l ∈ L := Finset.mem_filter.2 ⟨Finset.mem_univ _, tri_seg hl⟩
  have hφi : φ i = 0 := by show inner ℝ (c i - c i) u = 0; simp
  have hφj : φ j = inner ℝ u u := rfl
  have hφl : φ l = β * inner ℝ u u := by
    show inner ℝ (c l - c i) u = _; rw [hβ, real_inner_smul_left]
  obtain ⟨a, haL, ha⟩ := L.exists_min_image φ ⟨i, hiL⟩
  obtain ⟨b, hbL, hb⟩ := L.exists_max_image φ ⟨i, hiL⟩
  have hal : φ a < φ l := lt_of_le_of_lt (ha i hiL) (by rw [hφi, hφl]; exact mul_pos hβ0 huu)
  have hlb : φ l < φ b := lt_of_lt_of_le (by rw [hφj, hφl]; nlinarith) (hb j hjL)
  have hla : l ≠ a := fun h => by rw [h] at hal; exact lt_irrefl _ hal
  have hlb' : l ≠ b := fun h => by rw [h] at hlb; exact lt_irrefl _ hlb
  have hab : a ≠ b := fun h => by rw [h] at hal; exact lt_asymm hal hlb
  have hcol : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, tri (c x) (c y) (c z) = 0 := by
    intro x hx y hy z hz
    have hne : c i ≠ c j := fun h => hij (hc h)
    have r : ∀ m ∈ L, tri (c m) (c i) (c j) = 0 := fun m hm => by
      have := (Finset.mem_filter.1 hm).2
      rw [← this]; unfold tri; ring
    exact tri_line hne (r x hx) (r y hy) (r z hz)
  have hnS : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, y ≠ x → z ≠ x → y ≠ z → ¬ Str ρ c x :=
    fun x hx y hy z hz h3 h4 h5 h6 => h6.ne h3 h4 h5 (hcol x hx y hy z hz)
  -- an end of the row is not between its neighbours
  have hend : ∀ e ∈ L, (∀ m ∈ L, φ e ≤ φ m) ∨ (∀ m ∈ L, φ m ≤ φ e) →
      tri (c (pv ρ e)) (c e) (c (nx ρ e)) ≠ 0 := by
    intro e he hex h0
    obtain ⟨hbx, hax, -⟩ := nx_ne (ρ := ρ) hk e
    have hsg := hcp.mid_of_zero hc hk hN h0
    obtain ⟨p, q, hp, hq, hpq, hE⟩ := hsg
    obtain ⟨μ, hμ, hμ'⟩ := hpar e he
    have hen : inner ℝ (c e - c i) n = 0 := by rw [hμ, real_inner_smul_left, hun, mul_zero]
    have hcomb : ∀ w : P, inner ℝ (c e - c i) w =
        p * inner ℝ (c (pv ρ e) - c i) w + q * inner ℝ (c (nx ρ e) - c i) w := by
      intro w
      rw [← hE]
      simp only [inn, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (-(c i 0) * w 0 - c i 1 * w 1) * (-hpq)
    have h3 := hcomb n
    rw [hen] at h3
    have h4 := hsi (pv ρ e); have h5 := hsi (nx ρ e)
    have h6 : inner ℝ (c (pv ρ e) - c i) n = 0 := by nlinarith
    have h7 : inner ℝ (c (nx ρ e) - c i) n = 0 := by nlinarith
    have hon : ∀ m, inner ℝ (c m - c i) n = 0 → m ∈ L := by
      intro m hm
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have h8 := hun
      simp only [hu, inn, PiLp.sub_apply] at hm h8
      have h2 := (ne_zero_iff n).1 hn
      have hor : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
        by_contra h; push Not at h; rw [h.1, h.2] at h2; simp at h2
      unfold tri
      rcases hor with h | h
      · apply mul_left_cancel₀ h
        linear_combination (c m 1 - c i 1) * h8 - (c j 1 - c i 1) * hm
      · apply mul_left_cancel₀ h
        linear_combination -(c m 0 - c i 0) * h8 + (c j 0 - c i 0) * hm
    have hpL := hon _ h6
    have hqL := hon _ h7
    have h9 : φ e = p * φ (pv ρ e) + q * φ (nx ρ e) := hcomb u
    have huniq : ∀ m ∈ L, φ m = φ e → m = e := by
      intro m hm h
      obtain ⟨ν, hν, hν'⟩ := hpar m hm
      rw [hν', hμ'] at h
      have : ν = μ := mul_right_cancel₀ huu.ne' h
      rw [this, ← hμ] at hν
      exact hc (sub_left_inj.1 hν)
    apply hax
    apply huniq _ hpL
    rcases hex with h | h
    · exact wmean_eq hp hq hpq h9 (Or.inl ⟨h _ hpL, h _ hqL⟩)
    · exact wmean_eq hp hq hpq h9 (Or.inr ⟨h _ hpL, h _ hqL⟩)
  have hDa : D a := by
    rcases h1 a with h | h | h
    · exact absurd h (hnS a haL l hlL b hbL hla hab.symm hlb')
    · exact h
    · exact absurd h (hend a haL (Or.inl ha))
  have hDb : D b := by
    rcases h1 b with h | h | h
    · exact absurd h (hnS b hbL l hlL a haL hlb' hab hla)
    · exact h
    · exact absurd h (hend b hbL (Or.inr hb))
  refine h2 a b l hab hDa hDb (hnS l hlL a haL b hbL hla.symm hlb'.symm hab) ?_
  obtain ⟨α, hα, hα'⟩ := hpar a haL
  obtain ⟨γ, hγ, hγ'⟩ := hpar b hbL
  have h3 : α < β := by rw [hα', hφl] at hal; exact lt_of_mul_lt_mul_right hal huu.le
  have h4 : β < γ := by rw [hγ', hφl] at hlb; exact lt_of_mul_lt_mul_right hlb huu.le
  have h5 : 0 < γ - α := by linarith
  refine ⟨(γ - β) / (γ - α), (β - α) / (γ - α), div_pos (by linarith) h5, div_pos (by linarith) h5,
    by field_simp; ring, ?_⟩
  have ea : c a = c i + α • u := by rw [← hα]; abel
  have eb : c b = c i + γ • u := by rw [← hγ]; abel
  have el : c l = c i + β • u := by rw [← hβ]; abel
  rw [ea, eb, el]
  apply pext <;>
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp; ring

/-! ## The invariant of the run -/

/-- A robot that stays at `x` with light `Off` or `Ext` and has no real move pending; `d` holds if
it has halted. -/
def Rest (x : P) (d : Prop) (p : P) (l : Fin 3) (φ : Ph) : Prop :=
  p = x ∧ (l = cO ∨ l = cE) ∧
    (φ = .idle ∨ (∃ o : Fin 3 × P, φ = .decided o false ∧ o.2 = x ∧ (o.1 = cO ∨ o.1 = cE) ∧
      (l = cE → o.1 = cE)) ∨ φ = .moving x ∨ (φ = .done ∧ l = cE ∧ d))

/-- What is known of a robot of status `s` (0: at its start `x`, 1: on its way to `y`,
2: at its target `y`). -/
def Rob (x y : P) (d : Prop) (s : Fin 3) (p : P) (l : Fin 3) (φ : Ph) : Prop :=
  (s = 0 ∧ Rest x d p l φ) ∨
  (s = 1 ∧ ((φ = .decided (cA, y) false ∧ l = cE ∧ p = x) ∨
    (φ = .moving y ∧ l = cA ∧ p ∈ segment ℝ x y))) ∨
  (s = 2 ∧ p = y ∧ ((l = cA ∧ (φ = .idle ∨ φ = .decided (cE, y) true ∨ φ = .decided (cA, y) false ∨
    φ = .moving y)) ∨ (l = cE ∧ φ = .done)))

/-- The rank of a robot. -/
def rk (s l : Fin 3) : ℕ :=
  if s = 0 then (if l = cO then 0 else 1) else if s = 1 then 2 else if l = cA then 3 else 4

/-- **The invariant of the vertex phase**, on a state. -/
structure V (ρ : Fin k ≃ Fin k) (x0 : Config k) (D : Fin k → Prop) (g : GS k)
    (st : Fin k → Fin 3) (x1 : Config k) : Prop where
  core : Core ρ x0 x1 st
  rob : ∀ i, Rob (x0 i) (x1 i) (D i) (st i) (g.pos i) (g.lt i) (g.ph i)
  nbr : ∀ y, st y ≠ 0 → g.lt (nx ρ y) ≠ cO ∧ g.lt (pv ρ y) ≠ cO

variable {x0 x1 : Config k} {D : Fin k → Prop} {g g' : GS k} {st : Fin k → Fin 3}

theorem V.at' (h : V ρ x0 D g st x1) (i : Fin k) : At x0 x1 st g.pos i := by
  rcases h.rob i with ⟨h1, h2, -⟩ | ⟨h1, h2⟩ | ⟨h1, h2, -⟩
  · exact Or.inl ⟨h1, h2⟩
  · refine Or.inr (Or.inl ⟨h1, ?_⟩)
    rcases h2 with ⟨-, -, h2⟩ | ⟨-, -, h2⟩
    · rw [h2]; exact left_mem_segment ℝ _ _
    · exact h2
  · exact Or.inr (Or.inr ⟨h1, h2⟩)

theorem V.cp (h : V ρ x0 D g st x1) : CP ρ g.pos := fun _ _ _ hc => h.core.nonneg_pos h.at' hc

theorem V.str (h : V ρ x0 D g st x1) {i : Fin k} (hi : g.pos i ≠ x0 i) : Str ρ g.pos i :=
  fun _ _ hc => h.core.pos_pos h.at' hc hi

theorem V.moved (h : V ρ x0 D g st x1) {i : Fin k} (hi : st i = 2) : g.pos i ≠ x0 i := by
  have e : g.pos i = x1 i := by
    rcases h.rob i with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h2, -⟩
    · rw [hi] at h1; exact absurd h1 (by decide)
    · rw [hi] at h1; exact absurd h1 (by decide)
    · exact h2
  obtain ⟨p, q, h1, h2, -⟩ := h.core.rec' i (by rw [hi]; decide)
  intro h0
  rw [e, h1] at h0
  have e0 := congrArg (fun v : P => v 0) h0
  have e1 := congrArg (fun v : P => v 1) h0
  simp only [mid_apply] at e0 e1
  have a0 : q 0 = 2 * x0 i 0 - p 0 := by linarith
  have a1 : q 1 = 2 * x0 i 1 - p 1 := by linarith
  unfold tri at h2
  rw [a0, a1] at h2
  have : (x0 i 0 - p 0) * (2 * x0 i 1 - p 1 - p 1) - (x0 i 1 - p 1) * (2 * x0 i 0 - p 0 - p 0) = 0 := by
    ring
  linarith

theorem V.inj (h : V ρ x0 D g st x1) (hk : 3 ≤ k) : Function.Injective g.pos := by
  intro i j hij
  by_contra hne
  have key : ∀ i j, i ≠ j → g.pos i = g.pos j → g.pos i = x0 i := by
    intro i j hne hij
    by_contra hm
    obtain ⟨h1, h2, h3⟩ := nx_ne (ρ := ρ) hk i
    obtain ⟨l, hl1, hl2⟩ : ∃ l, l ≠ i ∧ j ≠ l := by
      by_cases hj : j = nx ρ i
      · exact ⟨pv ρ i, h2, by rw [hj]; exact h3⟩
      · exact ⟨nx ρ i, h1, hj⟩
    apply (h.str hm).ne (Ne.symm hne) hl1 hl2
    rw [hij]; unfold tri; ring
  have h1 := key i j hne hij
  have h2 := key j i (Ne.symm hne) hij.symm
  exact hne (h.core.inj (by rw [← h1, ← h2, hij]))

theorem V.nl (h : V ρ x0 D g st x1) (hk : 3 ≤ k) (hN : NL x0) : NL g.pos := by
  by_cases hm : ∃ i, g.pos i ≠ x0 i
  · obtain ⟨i, hi⟩ := hm
    obtain ⟨h1, h2, h3⟩ := nx_ne (ρ := ρ) hk i
    exact ⟨i, nx ρ i, pv ρ i, (h.str hi).ne h1 h2 h3⟩
  · push Not at hm
    obtain ⟨a, b, d, hD⟩ := hN
    exact ⟨a, b, d, by rw [hm a, hm b, hm d]; exact hD⟩

/-- What the hull predicates say on a view in the vertex phase. -/
theorem V.view (h : V ρ x0 D g st x1) (hk : 3 ≤ k) (hN : NL x0) (i : Fin k) :
    (others (g.pos i) (view g.pos g.lt i)).card ≠ 0 ∧
    ¬ Lined (g.pos i) (seen (view g.pos g.lt i)) ∧ OnBdry (g.pos i) (seen (view g.pos g.lt i)) := by
  have hi := h.inj hk
  obtain ⟨h1, -, -⟩ := nx_ne (ρ := ρ) hk i
  refine ⟨(Finset.card_pos.2 (others_nonempty hi h1)).ne', ?_, (onBdry_view hi h1).2 (h.cp.supp hi hk i)⟩
  rw [lined_view hi]
  exact (h.nl hk hN).not_lined _

/-- One robot changes. -/
theorem V.upd (h : V ρ x0 D g st x1) {i : Fin k} {st' : Fin k → Fin 3} {x1' : Config k}
    (hp : ∀ j, j ≠ i → g'.pos j = g.pos j) (hl : ∀ j, j ≠ i → g'.lt j = g.lt j)
    (hf : ∀ j, j ≠ i → g'.ph j = g.ph j) (hs : ∀ j, j ≠ i → st' j = st j)
    (hx : ∀ j, j ≠ i → x1' j = x1 j) (hx' : st i ≠ 0 → x1' i = x1 i)
    (hc : Core ρ x0 x1' st')
    (hr : Rob (x0 i) (x1' i) (D i) (st' i) (g'.pos i) (g'.lt i) (g'.ph i))
    (hO : g.lt i ≠ cO → g'.lt i ≠ cO)
    (hn : st i = 0 → st' i ≠ 0 → g'.lt (nx ρ i) ≠ cO ∧ g'.lt (pv ρ i) ≠ cO)
    (hrk : rk (st i) (g.lt i) ≤ rk (st' i) (g'.lt i)) :
    ∃ st' x1', V ρ x0 D g' st' x1' ∧ (∀ j, rk (st j) (g.lt j) ≤ rk (st' j) (g'.lt j)) ∧
      ∀ j, st j ≠ 0 → x1' j = x1 j := by
  have hO' : ∀ j, g.lt j ≠ cO → g'.lt j ≠ cO := by
    intro j hj
    by_cases hji : j = i
    · subst hji; exact hO hj
    · rw [hl j hji]; exact hj
  refine ⟨st', x1', ⟨hc, fun j => ?_, fun y hy => ?_⟩, fun j => ?_, fun j hj => ?_⟩
  · by_cases hji : j = i
    · subst hji; exact hr
    · rw [hx j hji, hs j hji, hp j hji, hl j hji, hf j hji]; exact h.rob j
  · by_cases hyi : y = i
    · subst hyi
      by_cases h0 : st y = 0
      · exact hn h0 hy
      · exact ⟨hO' _ (h.nbr y h0).1, hO' _ (h.nbr y h0).2⟩
    · rw [hs y hyi] at hy
      exact ⟨hO' _ (h.nbr y hy).1, hO' _ (h.nbr y hy).2⟩
  · by_cases hji : j = i
    · subst hji; exact hrk
    · rw [hs j hji, hl j hji]
  · by_cases hji : j = i
    · subst hji; exact hx' hj
    · exact hx j hji

theorem Ph.dec_inj {o o' : Fin 3 × P} {f f' : Bool} (h : Ph.decided o f = Ph.decided o' f') :
    o = o' ∧ f = f' := by
  injection h with h1 h2; exact ⟨h1, h2⟩

/-- **Every event keeps the invariant.** -/
theorem V.step (h : V ρ x0 D g st x1) (hk : 3 ≤ k) (hN : NL x0) (hG : GStep g g') :
    ∃ st' x1', V ρ x0 D g' st' x1' ∧ (∀ j, rk (st j) (g.lt j) ≤ rk (st' j) (g'.lt j)) ∧
      ∀ j, st j ≠ 0 → x1' j = x1 j := by
  have hAE : cA ≠ cE := by decide
  have hAO : cA ≠ cO := by decide
  have hEO : cE ≠ cO := by decide
  cases hG with
  | stay => exact ⟨st, x1, h, fun _ => le_rfl, fun _ _ => rfl⟩
  | look i out fin hi ha hf =>
    obtain ⟨v1, v2, v3⟩ := h.view hk hN i
    have hR := h.rob i
    rw [hi] at hR
    have hof : ∀ j, j ≠ i → Function.update g.ph i (.decided out fin) j = g.ph j :=
      fun j hj => Function.update_of_ne hj _ _
    rcases hR with ⟨hs, hp, hl, -⟩ | ⟨hs, hR⟩ | ⟨hs, hp, hR⟩
    · -- at its start
      have hlA : g.lt i ≠ cA := by rcases hl with hl | hl <;> rw [hl] <;> decide
      have hfin : fin = false := by
        rw [Bool.eq_false_iff]; intro h1
        rcases hf.1 h1 with h2 | h2
        · exact v1 h2
        · exact hlA h2.1
      have rest : out.2 = x0 i → (out.1 = cO ∨ out.1 = cE) → (g.lt i = cE → out.1 = cE) →
          ∃ st' x1', V ρ x0 D ⟨g.pos, g.lt, Function.update g.ph i (.decided out fin)⟩ st' x1' ∧
            (∀ j, rk (st j) (g.lt j) ≤ rk (st' j) (g.lt j)) ∧ ∀ j, st j ≠ 0 → x1' j = x1 j := by
        intro h1 h2 h3
        refine h.upd (i := i) (fun _ _ => rfl) (fun _ _ => rfl) hof (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ => rfl) h.core ?_ id (fun h4 h5 => absurd h4 h5) le_rfl
        refine Or.inl ⟨hs, hp, hl, Or.inr (Or.inl ⟨out, ?_, h1, h2, h3⟩)⟩
        show Function.update g.ph i (.decided out fin) i = _
        rw [Function.update_self, hfin]
      rcases ha with ⟨-, ha⟩ | ⟨-, ha, -⟩ | ⟨-, -, ha, ho⟩ | ⟨-, -, -, -, ha⟩ | ⟨-, -, -, -, ha⟩
      · exact rest (by rw [ha]; exact hp) (Or.inr (by rw [ha])) (fun _ => by rw [ha])
      · exact absurd ha (not_breaks v2)
      · obtain ⟨hcE, -, hext, hall⟩ := ha
        have hinj := h.inj hk
        have hD := h.cp.pos_of_ext hinj hk (h.nl hk hN) ((isExt_view hinj).1 hext)
        have hsee := h.cp.sees_nbr hD
        have hlight : ∀ j, SeesOpaque g.pos i j → g.lt j = cE := fun j hj =>
          hall (g.pos j, g.lt j) (mem_view.2 ⟨j, Or.inr hj, rfl⟩)
        have hd := h.cp.dflt_eq hinj hk (l := g.lt) ((isExt_view hinj).1 hext) hD
        obtain ⟨n1, n2, n3⟩ := nx_ne (ρ := ρ) hk i
        have hpt : ∀ j, j ≠ i → g.pos j = pt x0 x1 (decide (st j = 2)) j := by
          intro j hj
          rcases h.rob j with ⟨h1, h2, -⟩ | ⟨h1, h2⟩ | ⟨h1, h2, -⟩
          · rw [h1, h2]; rfl
          · rw [h1]
            show g.pos j = x0 j
            by_contra hm
            have := hlight j ((h.str hm).sees hj.symm).2
            rcases h2 with ⟨-, -, h3⟩ | ⟨-, h3, -⟩
            · exact hm h3
            · rw [this] at h3; exact hAE h3.symm
          · rw [h1, h2]; rfl
        rw [hd] at ho
        have hC := h.core.look hk hs (hpt _ n2) (hpt _ n1) (by rw [← hp]; exact hD)
        refine h.upd (i := i) (fun _ _ => rfl) (fun _ _ => rfl) hof
          (st' := Function.update st i 1)
          (x1' := Function.update x1 i (mid (x0 i) (g.pos (pv ρ i)) (g.pos (nx ρ i))))
          (fun j hj => Function.update_of_ne hj _ _) (fun j hj => Function.update_of_ne hj _ _)
          (fun h1 => absurd hs h1) hC ?_ id ?_ ?_
        · refine Or.inr (Or.inl ⟨Function.update_self .., Or.inl ⟨?_, hcE, hp⟩⟩)
          show Function.update g.ph i (.decided out fin) i = _
          rw [Function.update_self, Function.update_self, hfin, ho, hp]
        · intro _ _
          show g.lt _ ≠ cO ∧ g.lt _ ≠ cO
          rw [hlight _ hsee.1, hlight _ hsee.2]; exact ⟨hEO, hEO⟩
        · show rk (st i) (g.lt i) ≤ rk (Function.update st i 1 i) (g.lt i)
          rw [Function.update_self, hs, hcE]; decide
      · exact absurd v3 ha.2.2.1
      · exact rest (by rw [ha]; exact hp) (by rw [ha]; exact hl) (fun h => by rw [ha]; exact h)
    · rcases hR with ⟨h1, -⟩ | ⟨h1, -⟩ <;> cases h1
    · -- at its target
      have hl : g.lt i = cA := by
        rcases hR with ⟨h1, -⟩ | ⟨-, h1⟩
        · exact h1
        · cases h1
      have go : (out = (cE, x1 i) ∧ fin = true) ∨ (out = (cA, x1 i) ∧ fin = false) →
          ∃ st' x1', V ρ x0 D ⟨g.pos, g.lt, Function.update g.ph i (.decided out fin)⟩ st' x1' ∧
            (∀ j, rk (st j) (g.lt j) ≤ rk (st' j) (g.lt j)) ∧ ∀ j, st j ≠ 0 → x1' j = x1 j := by
        intro h1
        refine h.upd (i := i) (fun _ _ => rfl) (fun _ _ => rfl) hof (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ => rfl) h.core ?_ id (fun h4 h5 => absurd h4 h5) le_rfl
        refine Or.inr (Or.inr ⟨hs, hp, Or.inl ⟨hl, Or.inr ?_⟩⟩)
        show Function.update g.ph i (.decided out fin) i = _ ∨
          Function.update g.ph i (.decided out fin) i = _ ∨ _
        rw [Function.update_self]
        rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; rw [h1, h2]
        · right; left; rw [h1, h2]
      rcases ha with ⟨hT, ha⟩ | ⟨-, ha, -⟩ | ⟨-, -, ha, ho⟩ | ⟨-, -, -, -, ha⟩ | ⟨hT, -, -, -, ha⟩
      · exact go (Or.inl ⟨by rw [ha, hp], hf.2 (Or.inr ⟨hl, hT⟩)⟩)
      · exact absurd ha (not_breaks v2)
      · exact absurd (hl.symm.trans ha.1) hAE
      · exact absurd v3 ha.2.2.1
      · refine go (Or.inr ⟨by rw [ha, hp, hl], ?_⟩)
        rw [Bool.eq_false_iff]; intro h1
        rcases hf.1 h1 with h2 | h2
        · exact v1 h2
        · exact hT h2.2
  | compute i out hi =>
    have hof : ∀ (v : Ph) j, j ≠ i → Function.update g.ph i v j = g.ph j :=
      fun v j hj => Function.update_of_ne hj _ _
    have hol : ∀ j, j ≠ i → Function.update g.lt i out.1 j = g.lt j :=
      fun j hj => Function.update_of_ne hj _ _
    have hR := h.rob i
    rw [hi] at hR
    have go : Rob (x0 i) (x1 i) (D i) (st i) (g.pos i) out.1 (.moving out.2) →
        (g.lt i ≠ cO → out.1 ≠ cO) → rk (st i) (g.lt i) ≤ rk (st i) out.1 →
        ∃ st' x1', V ρ x0 D ⟨g.pos, Function.update g.lt i out.1,
            Function.update g.ph i (.moving out.2)⟩ st' x1' ∧
          (∀ j, rk (st j) (g.lt j) ≤ rk (st' j) (Function.update g.lt i out.1 j)) ∧
            ∀ j, st j ≠ 0 → x1' j = x1 j := by
      intro h1 h2 h3
      refine h.upd (i := i) (fun _ _ => rfl) hol (hof _) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ => rfl) h.core ?_ ?_ (fun h4 h5 => absurd h4 h5) ?_
      · show Rob _ _ _ _ _ (Function.update g.lt i out.1 i) (Function.update g.ph i _ i)
        rw [Function.update_self, Function.update_self]; exact h1
      · show _ → Function.update g.lt i out.1 i ≠ cO
        rw [Function.update_self]; exact h2
      · show _ ≤ rk _ (Function.update g.lt i out.1 i)
        rw [Function.update_self]; exact h3
    rcases hR with ⟨hs, hp, hl, h1 | ⟨o, h1, h2, h3, h4⟩ | h1 | ⟨h1, -⟩⟩ |
      ⟨hs, ⟨h1, hl, hp⟩ | ⟨h1, -⟩⟩ | ⟨hs, hp, ⟨hl, h1 | h1 | h1 | h1⟩ | ⟨-, h1⟩⟩
    · cases h1
    · obtain ⟨rfl, -⟩ := Ph.dec_inj h1
      refine go (Or.inl ⟨hs, hp, h3, Or.inr (Or.inr (Or.inl (by rw [h2])))⟩) ?_ ?_
      · intro h5
        rw [h4 (hl.resolve_left h5)]; exact hEO
      · rw [hs]
        rcases hl with hl | hl
        · rw [hl]; exact Nat.zero_le _
        · rw [hl, h4 hl]
    · cases h1
    · cases h1
    · obtain ⟨rfl, -⟩ := Ph.dec_inj h1
      refine go (Or.inr (Or.inl ⟨hs, Or.inr ⟨rfl, rfl, by rw [hp]; exact left_mem_segment ℝ _ _⟩⟩))
        (fun _ => hAO) ?_
      rw [hs]; exact le_rfl
    · cases h1
    · cases h1
    · exact absurd (Ph.dec_inj h1).2 (by decide)
    · obtain ⟨rfl, -⟩ := Ph.dec_inj h1
      refine go (Or.inr (Or.inr ⟨hs, hp, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩⟩))
        (fun _ => hAO) ?_
      rw [hl]
    · cases h1
    · cases h1
  | finish i out hi =>
    have hR := h.rob i
    rw [hi] at hR
    rcases hR with ⟨hs, hp, hl, h1 | ⟨o, h1, h2, h3, h4⟩ | h1 | ⟨h1, -⟩⟩ |
      ⟨hs, ⟨h1, hl, hp⟩ | ⟨h1, -⟩⟩ | ⟨hs, hp, ⟨hl, h1 | h1 | h1 | h1⟩ | ⟨-, h1⟩⟩
    · cases h1
    · exact absurd (Ph.dec_inj h1).2 (by decide)
    · cases h1
    · cases h1
    · exact absurd (Ph.dec_inj h1).2 (by decide)
    · cases h1
    · cases h1
    · obtain ⟨rfl, -⟩ := Ph.dec_inj h1
      refine h.upd (i := i) (fun _ _ => rfl) (fun j hj => Function.update_of_ne hj _ _)
        (fun j hj => Function.update_of_ne hj _ _) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ => rfl) h.core ?_ ?_ (fun h4 h5 => absurd h4 h5) ?_
      · refine Or.inr (Or.inr ⟨hs, hp, Or.inr ⟨?_, ?_⟩⟩)
        · exact Function.update_self ..
        · exact Function.update_self ..
      · intro _
        show Function.update g.lt i cE i ≠ cO
        rw [Function.update_self]; exact hEO
      · show _ ≤ rk _ (Function.update g.lt i cE i)
        rw [Function.update_self, hs, hl]; decide
    · exact absurd (Ph.dec_inj h1).2 (by decide)
    · cases h1
    · cases h1
  | progress i y q hi hq =>
    have hR := h.rob i
    rw [hi] at hR
    have go : Rob (x0 i) (x1 i) (D i) (st i) q (g.lt i) (.moving y) →
        ∃ st' x1', V ρ x0 D ⟨Function.update g.pos i q, g.lt, g.ph⟩ st' x1' ∧
          (∀ j, rk (st j) (g.lt j) ≤ rk (st' j) (g.lt j)) ∧ ∀ j, st j ≠ 0 → x1' j = x1 j := by
      intro h1
      refine h.upd (i := i) (fun j hj => Function.update_of_ne hj _ _) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ => rfl) h.core ?_ id (fun h4 h5 => absurd h4 h5) le_rfl
      show Rob _ _ _ _ (Function.update g.pos i q i) _ (g.ph i)
      rw [Function.update_self, hi]; exact h1
    rcases hR with ⟨hs, hp, hl, h1 | ⟨o, h1, h2, h3, h4⟩ | h1 | ⟨h1, -⟩⟩ |
      ⟨hs, ⟨h1, hl, hp⟩ | ⟨h1, hl, hp⟩⟩ | ⟨hs, hp, ⟨hl, h1 | h1 | h1 | h1⟩ | ⟨-, h1⟩⟩
    · cases h1
    · cases h1
    · obtain rfl : y = x0 i := by injection h1
      rw [hp, segment_same] at hq
      exact go (Or.inl ⟨hs, hq, hl, Or.inr (Or.inr (Or.inl rfl))⟩)
    · cases h1
    · cases h1
    · obtain rfl : y = x1 i := by injection h1
      exact go (Or.inr (Or.inl ⟨hs, Or.inr ⟨rfl, hl,
        (convex_segment (x0 i) (x1 i)).segment_subset hp (right_mem_segment ℝ _ _) hq⟩⟩))
    · cases h1
    · cases h1
    · cases h1
    · obtain rfl : y = x1 i := by injection h1
      rw [hp, segment_same] at hq
      exact go (Or.inr (Or.inr ⟨hs, hq, Or.inl ⟨hl, Or.inr (Or.inr (Or.inr rfl))⟩⟩))
    · cases h1
  | arrive i y hi =>
    have hR := h.rob i
    rw [hi] at hR
    have go : ∀ st' : Fin k → Fin 3, (∀ j, j ≠ i → st' j = st j) → Core ρ x0 x1 st' →
        (st i = 0 → st' i = 0) → rk (st i) (g.lt i) ≤ rk (st' i) (g.lt i) →
        Rob (x0 i) (x1 i) (D i) (st' i) y (g.lt i) .idle →
        ∃ st' x1', V ρ x0 D ⟨Function.update g.pos i y, g.lt, Function.update g.ph i .idle⟩ st' x1' ∧
          (∀ j, rk (st j) (g.lt j) ≤ rk (st' j) (g.lt j)) ∧ ∀ j, st j ≠ 0 → x1' j = x1 j := by
      intro st' h1 h2 h3 h4 h5
      refine h.upd (i := i) (st' := st') (fun j hj => Function.update_of_ne hj _ _) (fun _ _ => rfl)
        (fun j hj => Function.update_of_ne hj _ _) h1 (fun _ _ => rfl)
        (fun _ => rfl) h2 ?_ id (fun h6 h7 => absurd (h3 h6) h7) h4
      show Rob _ _ _ _ (Function.update g.pos i y i) _ (Function.update g.ph i .idle i)
      rw [Function.update_self, Function.update_self]; exact h5
    rcases hR with ⟨hs, hp, hl, h1 | ⟨o, h1, h2, h3, h4⟩ | h1 | ⟨h1, -⟩⟩ |
      ⟨hs, ⟨h1, hl, hp⟩ | ⟨h1, hl, hp⟩⟩ | ⟨hs, hp, ⟨hl, h1 | h1 | h1 | h1⟩ | ⟨-, h1⟩⟩
    · cases h1
    · cases h1
    · obtain rfl : y = x0 i := by injection h1
      exact go st (fun _ _ => rfl) h.core id le_rfl (Or.inl ⟨hs, rfl, hl, Or.inl rfl⟩)
    · cases h1
    · cases h1
    · obtain rfl : y = x1 i := by injection h1
      refine go (Function.update st i 2) (fun j hj => Function.update_of_ne hj _ _)
        (h.core.arrive hs) (fun h0 => absurd (h0.symm.trans hs) (by decide)) ?_ ?_
      · rw [Function.update_self, hs, hl]; decide
      · rw [Function.update_self]
        exact Or.inr (Or.inr ⟨rfl, rfl, Or.inl ⟨hl, Or.inl rfl⟩⟩)
    · cases h1
    · cases h1
    · cases h1
    · obtain rfl : y = x1 i := by injection h1
      exact go st (fun _ _ => rfl) h.core id le_rfl
        (Or.inr (Or.inr ⟨hs, rfl, Or.inl ⟨hl, Or.inl rfl⟩⟩))
    · cases h1

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.VertexRun

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.VertexRun

open MobilityMatters MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Run
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.View
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.VertexGeom

variable {k : ℕ} {ρ : Fin k ≃ Fin k} {c : Config k}

/-! ## The end of the vertex phase -/

theorem mono_const (f : ℕ → ℕ) (hm : ∀ n, f n ≤ f (n + 1)) (B : ℕ) (hb : ∀ n, f n ≤ B) :
    ∃ N, ∀ n ≥ N, f n = f N := by
  classical
  obtain ⟨N, hN⟩ := Nat.findGreatest_spec (P := fun m => ∃ n, f n = m) (hb 0) ⟨0, rfl⟩
  refine ⟨N, fun n hn => le_antisymm ?_ (monotone_nat_of_le_succ hm hn)⟩
  rw [hN]
  exact Nat.le_findGreatest (P := fun m => ∃ n, f n = m) (hb n) ⟨n, rfl⟩

theorem rk_le (s l : Fin 3) : rk s l ≤ 4 := by revert s l; decide
theorem rk_st {s l s' l' : Fin 3} (h : rk s l = rk s' l') : s = s' := by
  revert s l s' l'; decide
theorem three (l : Fin 3) : l = cO ∨ l = cE ∨ l = cA := by revert l; decide

variable {start x0 : Config k} {g : ℕ → GS k} {D : Fin k → Prop}

/-- **The vertex phase**: all robots are on the boundary at time `T`, none has a real move pending
and nobody is between two halted robots. Then no two robots ever meet, and from some time on nobody
moves and all robots see each other. -/
theorem vertex_phase (hR : IsRun start g) (hk : 3 ≤ k) {T : ℕ} (hinj : Function.Injective x0)
    (hS : ∀ i, Supp x0 i) (hN : NL x0)
    (hrob : ∀ i, Rest (x0 i) (D i) ((g T).pos i) ((g T).lt i) ((g T).ph i))
    (hH : ∀ i j l, i ≠ j → D i → D j → x0 l ∉ openSegment ℝ (x0 i) (x0 j)) :
    (∀ t ≥ T, Function.Injective (g t).pos) ∧ ∃ T', ∀ t ≥ T', (g t).pos = (g T').pos ∧
      ∀ i j, i ≠ j → SeesOpaque (g T').pos i j := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin k ≃ Fin k, CP ρ x0 := by
    obtain ⟨a, b, d, hD⟩ := hN; exact order_exists hS hD
  -- the statuses and targets along the run
  let Q : ℕ → Type := fun n =>
    {s : (Fin k → Fin 3) × Config k // V ρ x0 D (g (T + n)) s.1 s.2}
  have hstep : ∀ n (s : Q n), ∃ s' : Q (n + 1),
      (∀ j, rk (s.1.1 j) ((g (T + n)).lt j) ≤ rk (s'.1.1 j) ((g (T + (n + 1))).lt j)) ∧
        ∀ j, s.1.1 j ≠ 0 → s'.1.2 j = s.1.2 j := by
    intro n s
    obtain ⟨st', x1', h1, h2, h3⟩ := s.2.step hk hN (hR.step (T + n))
    exact ⟨⟨(st', x1'), h1⟩, h2, h3⟩
  choose F hF1 hF2 using hstep
  have hV0 : V ρ x0 D (g (T + 0)) (fun _ => 0) x0 :=
    ⟨Core.init hinj hρ, fun i => Or.inl ⟨rfl, hrob i⟩, fun y hy => absurd rfl hy⟩
  let S : ∀ n, Q n := fun n => Nat.rec (motive := Q) ⟨(fun _ => 0, x0), hV0⟩ F n
  have hSs : ∀ n, S (n + 1) = F n (S n) := fun _ => rfl
  let r : Fin k → ℕ → ℕ := fun i n => rk ((S n).1.1 i) ((g (T + n)).lt i)
  have hr : ∀ i n, r i n ≤ r i (n + 1) := by
    intro i n
    show _ ≤ rk ((S (n + 1)).1.1 i) _
    rw [hSs]; exact hF1 n (S n) i
  choose N hNc using fun i => mono_const (r i) (hr i) 4 (fun n => rk_le _ _)
  let M := Finset.univ.sup N
  have hM : ∀ i, ∀ n ≥ M, r i n = r i M := by
    intro i n hn
    have h1 : N i ≤ M := Finset.le_sup (Finset.mem_univ i)
    rw [hNc i n (h1.trans hn), hNc i M h1]
  set st := (S M).1.1 with hst
  set x1 := (S M).1.2 with hx1
  have hx : ∀ m, ∀ i, st i ≠ 0 → (S (M + m)).1.2 i = x1 i := by
    intro m i hi
    induction m with
    | zero => rfl
    | succ m ih =>
      refine Eq.trans ?_ ih
      show (S (M + m + 1)).1.2 i = _
      rw [hSs]
      refine hF2 _ _ i ?_
      rwa [rk_st (hM i (M + m) (Nat.le_add_right _ _))]
  have W : ∀ t ≥ T + M, ∃ y1, V ρ x0 D (g t) st y1 ∧ (∀ i, st i ≠ 0 → y1 i = x1 i) ∧
      ∀ i, rk (st i) ((g t).lt i) = r i M := by
    intro t ht
    obtain ⟨m, rfl⟩ : ∃ m, t = T + (M + m) := ⟨t - (T + M), by omega⟩
    have hs : (S (M + m)).1.1 = st := funext fun i => rk_st (hM i (M + m) (Nat.le_add_right _ _))
    refine ⟨(S (M + m)).1.2, ?_, hx m, fun i => ?_⟩
    · have := (S (M + m)).2
      rwa [hs] at this
    · rw [← hs]; exact hM i (M + m) (Nat.le_add_right _ _)
  set T0 := T + M with hT0
  have dne : ∀ i, (∃ t, (g t).ph i = .done) → ∃ t ≥ T0, (g t).ph i = .done := fun i ⟨t, ht⟩ =>
    ⟨max t T0, le_max_right _ _, done_from hR ht _ (le_max_left _ _)⟩
  -- nobody is on its way
  have h1 : ∀ i, st i ≠ 1 := by
    intro i hi
    have mv : ∃ t ≥ T0, ∃ y, (g t).ph i = .moving y := by
      obtain ⟨y1, hV, -, -⟩ := W T0 le_rfl
      rcases hV.rob i with ⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ | ⟨h, -⟩
      · rw [hi] at h; exact absurd h (by decide)
      · obtain ⟨t', h2, -, -, h3⟩ := decided_resolves hR h
        exact ⟨t' + 1, by omega, _, h3⟩
      · exact ⟨T0, le_rfl, _, h⟩
      · rw [hi] at h; exact absurd h (by decide)
    obtain ⟨t, ht, y, hy⟩ := mv
    obtain ⟨t', h2, -, -, h3⟩ := moving_resolves hR hy
    obtain ⟨y1, hV, -, -⟩ := W (t' + 1) (by omega)
    rcases hV.rob i with ⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩ | ⟨h, -⟩
    · rw [hi] at h; exact absurd h (by decide)
    · rw [h3] at h; cases h
    · rw [h3] at h; cases h
    · rw [hi] at h; exact absurd h (by decide)
  -- a robot that has moved is halted
  have h2 : ∀ i, st i = 2 → ∀ t ≥ T0, (g t).lt i ≠ cA := by
    intro i hi t ht hl
    have hrA : r i M = 3 := by
      obtain ⟨-, -, -, h3⟩ := W t ht
      rw [← h3 i, hi, hl]; rfl
    have hlA : ∀ t ≥ T0, (g t).lt i = cA := by
      intro t ht
      obtain ⟨-, -, -, h3⟩ := W t ht
      have := h3 i
      rw [hrA, hi] at this
      revert this; generalize (g t).lt i = l; revert l; decide
    have hnd : ∀ t, (g t).ph i ≠ .done := by
      intro t0 h0
      obtain ⟨t, ht, h3⟩ := dne i ⟨t0, h0⟩
      obtain ⟨y1, hV, -, -⟩ := W t ht
      have hAt := hlA t ht
      rcases hV.rob i with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, ⟨-, h⟩ | ⟨h, -⟩⟩
      · rw [hi] at h; exact absurd h (by decide)
      · rw [hi] at h; exact absurd h (by decide)
      · rw [h3] at h; rcases h with h | h | h | h <;> cases h
      · rw [hAt] at h; exact absurd h (by decide)
    obtain ⟨t, ht, -, out, -, -, hnh, -⟩ := exists_look hR hnd T0
    obtain ⟨y1, hV, -, -⟩ := W t ht
    obtain ⟨v1, v2, v3⟩ := hV.view hk hN i
    have hnT : ¬ TurnsExt ((g t).pos i) ((g t).lt i) (view (g t).pos (g t).lt i) :=
      fun h => hnh (Or.inr ⟨hlA t ht, h⟩)
    have hno : ¬ ((∀ x ∈ view (g t).pos (g t).lt i, x.2 ≠ cO) ∨
        ∃ x ∈ view (g t).pos (g t).lt i, x.2 = cE) :=
      fun h => hnT (Or.inr (Or.inr ⟨v2, v3, Or.inl ⟨hlA t ht, h⟩⟩))
    push Not at hno
    obtain ⟨⟨x, hx, hxO⟩, hnE⟩ := hno
    obtain ⟨j, -, rfl⟩ := mem_view.1 hx
    have hsee : ∀ j, (g t).lt j ≠ cE := by
      intro j
      by_cases hj : j = i
      · rw [hj, hlA t ht]; decide
      · exact hnE ((g t).pos j, (g t).lt j)
          (mem_view.2 ⟨j, Or.inr ((hV.str (hV.moved hi)).sees hj).1, rfl⟩)
    have hall := all_of_nx (ρ := ρ) (Q := fun y => (g t).lt y = cA) (hlA t ht) (by
      intro y hy
      have hy0 : st y ≠ 0 := by
        intro h0
        rcases hV.rob y with ⟨-, -, h | h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · rw [hy] at h; exact absurd h (by decide)
        · rw [hy] at h; exact absurd h (by decide)
        · rw [h0] at h; exact absurd h (by decide)
        · rw [h0] at h; exact absurd h (by decide)
      rcases three ((g t).lt (nx ρ y)) with h | h | h
      · exact absurd h (hV.nbr y hy0).1
      · exact absurd h (hsee _)
      · exact h) j
    have : cA = cO := hall.symm.trans hxO
    exact absurd this (by decide)
  have h3 : ∀ t ≥ T0, ∀ i, (g t).lt i ≠ cA := by
    intro t ht i
    obtain ⟨y1, hV, -, -⟩ := W t ht
    rcases hV.rob i with ⟨-, -, h | h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; decide
    · rw [h]; decide
    · exact absurd h (h1 i)
    · exact h2 i h t ht
  -- everybody shows `Ext`
  have h4 : ∀ t ≥ T0, ∀ i, (g t).lt i = cE := by
    intro t ht i
    rcases three ((g t).lt i) with hl | hl | hl
    · exfalso
      have hs0 : st i = 0 := by
        obtain ⟨y1, hV, -, -⟩ := W t ht
        rcases hV.rob i with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩⟩
        · exact h
        · exact absurd h (h1 i)
        · rw [hl] at h; exact absurd h (by decide)
        · rw [hl] at h; exact absurd h (by decide)
      have hr0 : r i M = 0 := by
        obtain ⟨-, -, -, h3⟩ := W t ht
        rw [← h3 i, hs0, hl]; rfl
      have hlO : ∀ t ≥ T0, (g t).lt i = cO := by
        intro t ht
        obtain ⟨-, -, -, h3⟩ := W t ht
        have := h3 i
        rw [hr0, hs0] at this
        revert this; generalize (g t).lt i = l; revert l; decide
      have hnd : ∀ t, (g t).ph i ≠ .done := by
        intro t0 h0
        obtain ⟨t, ht, h3⟩ := dne i ⟨t0, h0⟩
        obtain ⟨y1, hV, -, -⟩ := W t ht
        have hAt := hlO t ht
        rcases hV.rob i with ⟨-, -, -, h | ⟨o, h, -⟩ | h | ⟨-, h, -⟩⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · rw [h3] at h; cases h
        · rw [h3] at h; cases h
        · rw [h3] at h; cases h
        · rw [hAt] at h; exact absurd h (by decide)
        · exact h1 i h
        · rw [hs0] at h; exact absurd h (by decide)
      obtain ⟨t, ht, -, out, -, hal, -, t', ht', hlt', -⟩ := exists_look hR hnd T0
      obtain ⟨y1, hV, -, -⟩ := W t ht
      obtain ⟨v1, v2, v3⟩ := hV.view hk hN i
      have hTE : TurnsExt ((g t).pos i) ((g t).lt i) (view (g t).pos (g t).lt i) := by
        refine Or.inr (Or.inr ⟨v2, v3, Or.inr ⟨hlO t ht, Or.inl ?_⟩⟩)
        intro x hx
        obtain ⟨j, -, rfl⟩ := mem_view.1 hx
        exact h3 t ht j
      rcases hal with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · rw [h, hlO (t' + 1) (by omega)] at hlt'; exact absurd hlt' (show ¬ cO = cE by decide)
      all_goals exact h hTE
    · exact hl
    · exact absurd hl (h3 t ht i)
  -- nobody moves
  have hpos : ∀ t ≥ T0, (g t).pos = fun i => if st i = 0 then x0 i else x1 i := by
    intro t ht
    funext i
    obtain ⟨y1, hV, hy, -⟩ := W t ht
    rcases hV.rob i with ⟨h, h', -⟩ | ⟨h, -⟩ | ⟨h, h', -⟩
    · rw [h', h]; rfl
    · exact absurd h (h1 i)
    · have h0 : st i ≠ 0 := by rw [h]; decide
      rw [h', hy i h0, ite_eq_right h0]
  have hpos' : ∀ t ≥ T0, (g t).pos = (g T0).pos := fun t ht => by
    rw [hpos t ht, hpos T0 le_rfl]
  refine ⟨fun t ht => ?_, T0, fun t ht => ⟨hpos' t ht, ?_⟩⟩
  · obtain ⟨n, rfl⟩ : ∃ n, t = T + n := ⟨t - T, by omega⟩
    exact (S n).2.inj hk
  · obtain ⟨y1, hV, -, -⟩ := W T0 le_rfl
    refine all_see hV.cp (hV.inj hk) hk (hV.nl hk hN) (D := fun i => D i ∧ st i = 0) ?_ ?_
    · intro i
      by_cases hs0 : st i = 0
      · right
        by_cases hd : ∃ t, (g t).ph i = .done
        · left
          obtain ⟨t, ht, h5⟩ := dne i hd
          obtain ⟨y1, hV, -, -⟩ := W t ht
          rcases hV.rob i with ⟨-, -, -, h | ⟨o, h, -⟩ | h | ⟨-, -, h⟩⟩ | ⟨h, -⟩ | ⟨h, -⟩
          · rw [h5] at h; cases h
          · rw [h5] at h; cases h
          · rw [h5] at h; cases h
          · exact ⟨h, hs0⟩
          · exact absurd h (h1 i)
          · rw [hs0] at h; exact absurd h (by decide)
        · right
          push Not at hd
          obtain ⟨t, ht, -, out, -, hal, -, t', ht', hlt', -⟩ := exists_look hR hd T0
          obtain ⟨y2, hV2, -, -⟩ := W t ht
          rw [← hpos' t ht]
          obtain ⟨v1, v2, v3⟩ := hV2.view hk hN i
          by_contra h0
          have hD := lt_of_le_of_ne (hV2.cp.nonneg hk i) (Ne.symm h0)
          have hA : Adjusts ((g t).pos i) ((g t).lt i) (view (g t).pos (g t).lt i) := by
            refine ⟨h4 t ht i, v2, (isExt_view (hV2.inj hk)).2 (hV2.cp.ext_of_pos hD), ?_⟩
            intro x hx
            obtain ⟨j, -, rfl⟩ := mem_view.1 hx
            exact h4 t ht j
          have hlE := h4 t ht i
          rcases hal with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, -, h⟩ | ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩
          · rcases h with h | h | ⟨-, -, h | h⟩
            · exact v1 h
            · rw [hlE] at h; exact absurd h.2 (by decide)
            · rw [hlE] at h; exact absurd h.1 (by decide)
            · rw [hlE] at h; exact absurd h.1 (by decide)
          · exact not_breaks v2 h
          · rw [h, h4 (t' + 1) (by omega)] at hlt'; exact absurd hlt' (show ¬ cE = cA by decide)
          · exact h hA
          · exact h hA
      · left
        have hs2 : st i = 2 := by
          have := h1 i; revert hs0 this; generalize st i = s; revert s; decide
        exact hV.str (hV.moved hs2)
    · rintro i j l hij ⟨hi, hi'⟩ ⟨hj, hj'⟩ hl
      have hl' : (g T0).pos l = x0 l := by by_contra h; exact hl (hV.str h)
      have ei : (g T0).pos i = x0 i := by rw [hpos T0 le_rfl]; exact ite_eq_left hi'
      have ej : (g T0).pos j = x0 j := by rw [hpos T0 le_rfl]; exact ite_eq_left hj'
      rw [hl', ei, ej]
      exact hH i j l hij hi hj

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.VertexRun
