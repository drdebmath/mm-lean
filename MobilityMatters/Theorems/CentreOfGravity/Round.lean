module

public import MobilityMatters.Theorems.CentreOfGravity.Hull
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Normed.Affine.AddTorsor

@[expose] public section

/-!
# Go to COG in full ASYNC: `Ψ` decreases in every round (Lemmas 2.6-2.8)

Subtask of hub task 136.  Source: [Cohen2005Gravitational] §2, Lemma 2.6 (p. 1521), Lemma 2.7
(p. 1522) and Lemma 2.8 (p. 1523, the full sudden-stop model), read in the plane (`d = 2`) on the
abstract runs `CogRun` of `Theorems/CentreOfGravity/Hull.lean`.  `Converges.lean` proves Theorem 2.9 from
`CogRun.Psi_round`.

| source | Lean name | status |
|---|---|---|
| Lemmas 2.6-2.8 (pp. 1521-1523) | `CogRun.Psi_round` | PROVED |
| p. 1521-1522, the sharpened move bound of Lemma 2.6 (`φ` drops by `2Δ_k/N`) | `CogRun.phi_move_sharp` | PROVED |
| Lemma 2.7 (p. 1522), a *Look* that sees a high centre of gravity | `CogRun.look_good`, `CogRun.gamma_stays`, `CogRun.x_stays` | PROVED |
| Lemmas 2.6-2.8 for the widest coordinate | `CogRun.psi_round_coord` | PROVED |

**Proof** (the plan of the parent brief).  Let `ν` be the widest coordinate at `t₀`, `m` its
`bot` and `h` its width; then `Ψ[t₀] ≤ 4h` (`Psi_le_four`).  *Case 1*: every centre of
gravity seen at a *Look* after `t₀` lies above `m + h/(2N)`.  Then every *Look* after `t₀` puts
the destination above `m + η`, `η = min (h/(4N)) (δ/(4√2N))` (`look_good`, using the sudden
stops and `dist ≤ √2 h` in the box of `t₀`); by fairness every robot looks and then reaches its
destination, after which its location and destination stay above `m + η` (`gamma_stays`,
`x_stays`), so the width drops by `η`.  *Case 2*: some *Look* at `l ≥ t₀` sees a centre of
gravity at most `m + h/(2N)`, so every location at `l` is at most `m + h/2`.  If every
destination at `l` is at most `m + 3h/4` the width drops by `h/4`; otherwise the robot `k` with
the highest destination `G` travels at least `h/4` to it (fairness, the first arrival by
`Nat.find`), and each move step lowers `φ` by `2/N` times its advance (`phi_move_sharp`), so `ψ`
drops by `h/(4N²)`.  The other coordinate's `ψ` does not increase (`psi_antitone`).
Several robots may advance in one step of `CogRun`; the bounds hold for that larger class.
-/

namespace MobilityMatters.Survey.Convergence.Gravitational

open MobilityMatters.Plane

noncomputable section

namespace CogRun

variable {N : ℕ} {δ : ℝ}

/-- `φ` never increases, over several steps. -/
theorem phi_le_of_le (r : CogRun N δ) {a b : ℕ} (hab : a ≤ b) (ν : Fin 2) :
    r.phi b ν ≤ r.phi a ν :=
  (antitone_nat_of_succ_le (f := fun t => r.phi t ν) fun t => r.phi_succ_le t ν) hab

/-- The centre of gravity stays in the slab of an earlier time. -/
theorem cog_slab (r : CogRun N δ) (hN : 0 < N) (ν : Fin 2) {t₀ t : ℕ} (ht : t₀ ≤ t) :
    r.bot t₀ ν ≤ cog (r.x t) ν ∧ cog (r.x t) ν ≤ r.top t₀ ν :=
  cog_mem (convex_slab ν _ _) hN _ fun i => (r.slab_of_le ν ht i).1

/-- Every term of `φ` is at most the width: `φ ≤ 2N h`. -/
theorem phi_le_width (r : CogRun N δ) (hN : 0 < N) (t : ℕ) (ν : Fin 2) :
    r.phi t ν ≤ 2 * N * r.width t ν := by
  have hc := r.cog_slab hN ν (le_refl t)
  have h1 : ∀ i, |cog (r.x t) ν - r.γ t i ν| ≤ r.width t ν := by
    intro i
    have := r.slab_of_le ν (le_refl t) i
    rw [abs_le]; unfold width; constructor <;> linarith [this.2.1, this.2.2, hc.1, hc.2]
  have h2 : ∀ i, |r.γ t i ν - r.x t i ν| ≤ r.width t ν := by
    intro i
    have := r.slab_of_le ν (le_refl t) i
    rw [abs_le]; unfold width; constructor <;> linarith [this.2.1, this.2.2, this.1.1, this.1.2]
  unfold phi
  have s1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  have s2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s1 s2
  linarith

/-- `ψ ≤ 2h`. -/
theorem psi_le_two_width (r : CogRun N δ) (hN : 0 < N) (t : ℕ) (ν : Fin 2) :
    r.psi t ν ≤ 2 * r.width t ν := by
  have hNr : (0 : ℝ) < 2 * N := by positivity
  have h := r.phi_le_width hN t ν
  have : r.phi t ν / (2 * N) ≤ r.width t ν := by
    rw [div_le_iff₀ hNr]; linarith
  unfold psi; linarith

/-- `Ψ ≤ 4h` for the widest coordinate. -/
theorem Psi_le_four (r : CogRun N δ) (hN : 0 < N) (t : ℕ) {ν : Fin 2}
    (hmax : ∀ μ, r.width t μ ≤ r.width t ν) : r.Psi t ≤ 4 * r.width t ν := by
  unfold Psi
  linarith [r.psi_le_two_width hN t 0, r.psi_le_two_width hN t 1, hmax 0, hmax 1]

/-- `Ψ ≥ 0`. -/
theorem Psi_nonneg (r : CogRun N δ) (hN : 0 < N) (t : ℕ) : 0 ≤ r.Psi t := by
  unfold Psi
  linarith [r.width_le_psi t 0, r.width_le_psi t 1, r.width_nonneg hN t 0,
    r.width_nonneg hN t 1]

/-- A decrease of one `ψ⁽ᵛ⁾` is a decrease of `Ψ`. -/
theorem Psi_of_psi (r : CogRun N δ) (hN : 2 ≤ N) {t₀ t : ℕ} (ht : t₀ ≤ t) (ν : Fin 2) {D : ℝ}
    (h : r.psi t ν ≤ r.psi t₀ ν - D) : r.Psi t ≤ r.Psi t₀ - D := by
  have h0 : r.psi t 0 ≤ r.psi t₀ 0 := r.psi_antitone hN 0 ht
  have h1 : r.psi t 1 ≤ r.psi t₀ 1 := r.psi_antitone hN 1 ht
  have hν : ν = 0 ∨ ν = 1 := by fin_cases ν <;> simp
  unfold Psi
  rcases hν with rfl | rfl <;> linarith

/-- **The sharpened move bound** (p. 1521-1522): while robot `k` heads for a destination whose
coordinate `G` is the largest of all coordinates, a move step lowers `φ` by `2/N` times the
advance of robot `k`. -/
theorem phi_move_sharp (r : CogRun N δ) (hN : 0 < N) {t : ℕ} (h : r.looker t = none)
    (ν : Fin 2) (k : Fin N) (hx : ∀ j, r.x t j ν ≤ r.γ t k ν)
    (hg : ∀ j, r.γ t j ν ≤ r.γ t k ν) :
    r.phi (t + 1) ν ≤ r.phi t ν - 2 / N * (r.x (t + 1) k ν - r.x t k ν) := by
  have hγ := r.move_γ t h
  choose θ h0 h1 hθ using fun i => segment_coord (r.move_seg t h i) ν
  set G := r.γ t k ν with hG
  set D : Fin N → ℝ := fun i => r.x (t + 1) i ν - r.x t i ν with hD
  have hDi : ∀ i, |D i| = θ i * |r.γ t i ν - r.x t i ν| := by
    intro i
    simp only [hD, hθ i, add_sub_cancel_left, abs_mul, abs_of_nonneg (h0 i)]
  have h2 : ∀ i, |r.γ (t + 1) i ν - r.x (t + 1) i ν| = |r.γ t i ν - r.x t i ν| - |D i| := by
    intro i
    rw [hγ, hDi i, hθ i]
    have e : r.γ t i ν - (r.x t i ν + θ i * (r.γ t i ν - r.x t i ν)) =
        (1 - θ i) * (r.γ t i ν - r.x t i ν) := by ring
    rw [e, abs_mul, abs_of_nonneg (by linarith [h1 i] : (0 : ℝ) ≤ 1 - θ i)]
    ring
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hx1 : ∀ j, r.x (t + 1) j ν ≤ G := by
    intro j
    rw [hθ j]
    nlinarith [mul_nonneg (sub_nonneg.2 (h1 j)) (sub_nonneg.2 (hx j)),
      mul_nonneg (h0 j) (sub_nonneg.2 (hg j))]
  have hcogle : ∀ s : Config N, (∀ j, s j ν ≤ G) → cog s ν ≤ G := by
    intro s hs
    rw [cog_apply]
    have : ∑ j, s j ν ≤ N * G := by
      have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hs j
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
    rw [inv_mul_le_iff₀ hNr]; exact this
  set c := cog (r.x t) ν with hc
  set c' := cog (r.x (t + 1)) ν with hc'
  have hcG : c ≤ G := hcogle _ hx
  have hc'G : c' ≤ G := hcogle _ hx1
  have hcc : c' - c = (∑ i, D i) / N := by
    simp only [hc, hc', cog_apply, hD]
    rw [← mul_sub, ← Finset.sum_sub_distrib, div_eq_inv_mul]
  -- the first part of `φ`
  obtain ⟨d, hd⟩ : ∃ d, d = c' - c := ⟨_, rfl⟩
  have hterm : ∀ i, |c' - r.γ t i ν| ≤ |c - r.γ t i ν| + |d| := by
    intro i
    have := abs_sub_le c' c (r.γ t i ν)
    rw [hd]; linarith
  have hk : |c - G| + |d| - |c' - G| = |d| + d := by
    rw [abs_of_nonpos (show c - G ≤ 0 by linarith), abs_of_nonpos (show c' - G ≤ 0 by linarith),
      hd]
    ring
  have hsum1 : ∑ i, |c' - r.γ t i ν| ≤ ∑ i, |c - r.γ t i ν| + N * |d| - (|d| + d) := by
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ |c - r.γ t i ν| + |d| - |c' - r.γ t i ν| :=
      fun i _ => by linarith [hterm i]
    have := Finset.single_le_sum hnn (Finset.mem_univ k)
    simp only at this
    rw [hk, Finset.sum_sub_distrib, Finset.sum_add_distrib] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  -- the displacements
  have hDk : 0 ≤ D k := by
    simp only [hD]; rw [hθ k]; nlinarith [h0 k, sub_nonneg.2 (hx k)]
  set A := ∑ i ∈ Finset.univ.erase k, D i with hA
  set B := ∑ i ∈ Finset.univ.erase k, |D i| with hB
  have hAB : |A| ≤ B := Finset.abs_sum_le_sum_abs _ _
  have hsD : ∑ i, D i = D k + A := (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
  have hsAD : ∑ i, |D i| = D k + B := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), abs_of_nonneg hDk]
  have hdabs : |d| ≤ (D k + B) / N := by
    rw [hd, hcc, hsD, abs_div, abs_of_pos hNr]
    apply div_le_div_of_nonneg_right _ hNr.le
    calc |D k + A| ≤ |D k| + |A| := abs_add_le _ _
      _ ≤ D k + B := by rw [abs_of_nonneg hDk]; linarith
  have hN1 : (0 : ℝ) ≤ N - 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hmul : (N - 1) * |d| ≤ (N - 1) * ((D k + B) / N) := mul_le_mul_of_nonneg_left hdabs hN1
  have key : (N - 1) * ((D k + B) / N) - (D k + A) / N - (D k + B) + 2 / N * D k =
      -(A + B) / N := by
    field_simp; ring
  have hAB' : -(A + B) / N ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ hNr.le
    linarith [neg_abs_le A]
  have hph : r.phi (t + 1) ν = ∑ i, |c' - r.γ t i ν| + ∑ i, |r.γ (t + 1) i ν - r.x (t + 1) i ν| := by
    unfold phi; rw [hγ]
  have hs2 : ∑ i, |r.γ (t + 1) i ν - r.x (t + 1) i ν| =
      ∑ i, |r.γ t i ν - r.x t i ν| - ∑ j, |D j| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => h2 i
  have hph0 : r.phi t ν = ∑ i, |c - r.γ t i ν| + ∑ i, |r.γ t i ν - r.x t i ν| := rfl
  have hdd : d = (D k + A) / N := by rw [hd, hcc, hsD]
  have hNd : (N : ℝ) * |d| = |d| + (N - 1) * |d| := by ring
  show r.phi (t + 1) ν ≤ r.phi t ν - 2 / N * D k
  rw [hph, hph0, hs2, hsAD]
  linarith

/-- The Euclidean distance between two points of the box of time `t₀` is at most `√2 h`. -/
theorem dist_le_box (r : CogRun N δ) {t₀ : ℕ} {ν : Fin 2}
    (hmax : ∀ μ, r.width t₀ μ ≤ r.width t₀ ν) {p q : P}
    (hp : ∀ μ, r.bot t₀ μ ≤ p μ ∧ p μ ≤ r.top t₀ μ)
    (hq : ∀ μ, r.bot t₀ μ ≤ q μ ∧ q μ ≤ r.top t₀ μ) :
    dist p q ≤ Real.sqrt 2 * r.width t₀ ν := by
  have hb : ∀ μ, (p μ - q μ) ^ 2 ≤ r.width t₀ ν ^ 2 := by
    intro μ
    have h1 := hp μ; have h2 := hq μ; have h3 := hmax μ
    unfold width at h3 ⊢
    apply sq_le_sq' <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hw : 0 ≤ r.width t₀ ν := by
    have h1 := hp ν; unfold width; linarith [h1.1, h1.2]
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  calc Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)
      ≤ Real.sqrt (2 * r.width t₀ ν ^ 2) := Real.sqrt_le_sqrt (by linarith [hb 0, hb 1])
    _ = Real.sqrt 2 * r.width t₀ ν := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hw]

/-- **Case 1, the look of one robot** (Lemma 2.7, p. 1522): if the centre of gravity seen at a
*Look* after `t₀` lies above `m + h/(2N)` in the widest coordinate, the new destination lies above
`m + min (h/(4N)) (δ/(4√2N))`. -/
theorem look_good (r : CogRun N δ) (hN : 2 ≤ N) {t₀ : ℕ} {ν : Fin 2}
    (hmax : ∀ μ, r.width t₀ μ ≤ r.width t₀ ν) (hh : 0 < r.width t₀ ν)
    {s : ℕ} (hs : t₀ ≤ s) {i : Fin N} (hl : r.looker s = some i)
    (hc : r.bot t₀ ν + r.width t₀ ν / (2 * N) < cog (r.x s) ν) :
    r.bot t₀ ν + min (r.width t₀ ν / (4 * N)) (δ / (4 * Real.sqrt 2 * N)) ≤
      r.γ (s + 1) i ν := by
  set m := r.bot t₀ ν with hm
  set h := r.width t₀ ν with hhdef
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hseg := r.look_seg s i hl
  rw [segment_eq_image_lineMap] at hseg
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hg⟩ := hseg
  set p := r.x s i with hp
  set c := cog (r.x s) with hcdef
  have hcoord : ∀ μ, r.γ (s + 1) i μ = p μ + θ * (c μ - p μ) := by
    intro μ
    rw [← hg, AffineMap.lineMap_apply_module]
    have e : ((1 - θ) • p + θ • c) μ = (1 - θ) * p μ + θ * c μ := rfl
    rw [e]; ring
  have hpm : m ≤ p ν := (r.slab_of_le ν hs i).1.1
  have h4 : h / (4 * N) < h / (2 * N) := by
    apply div_lt_div_of_pos_left hh (by positivity) (by linarith)
  have hη1 := min_le_left (h / (4 * N)) (δ / (4 * Real.sqrt 2 * N))
  have hη2 := min_le_right (h / (4 * N)) (δ / (4 * Real.sqrt 2 * N))
  rw [hcoord ν]
  by_cases hlow : p ν < m + h / (4 * N)
  · rcases r.look_far s i hl with hgc | hfar
    · have : r.γ (s + 1) i ν = c ν := by rw [hgc]
      rw [hcoord ν] at this
      linarith
    · -- the robot moves at least `δ`
      have hNn : 0 < N := by omega
      have hpbox : ∀ μ, r.bot t₀ μ ≤ p μ ∧ p μ ≤ r.top t₀ μ := fun μ => (r.slab_of_le μ hs i).1
      have hcbox : ∀ μ, r.bot t₀ μ ≤ c μ ∧ c μ ≤ r.top t₀ μ := fun μ => r.cog_slab hNn μ hs
      have hd := r.dist_le_box hmax hpbox hcbox
      have hdist : dist p (r.γ (s + 1) i) = θ * dist p c := by
        rw [← hg, dist_comm, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg hθ0]
      have hδθ : δ ≤ θ * (Real.sqrt 2 * h) := by
        calc δ ≤ dist p (r.γ (s + 1) i) := hfar
          _ = θ * dist p c := hdist
          _ ≤ θ * (Real.sqrt 2 * h) := mul_le_mul_of_nonneg_left hd hθ0
      have e2 : h / (2 * N) = 2 * (h / (4 * N)) := by field_simp; ring
      have hcp : h / (4 * N) < c ν - p ν := by linarith
      have hs2 : 0 < Real.sqrt 2 := by positivity
      have hstep : δ / (4 * Real.sqrt 2 * N) ≤ θ * (h / (4 * N)) := by
        rw [div_le_iff₀ (by positivity)]
        have e : θ * (h / (4 * N)) * (4 * Real.sqrt 2 * N) = θ * (Real.sqrt 2 * h) := by
          field_simp
        rw [e]; exact hδθ
      have : θ * (h / (4 * N)) ≤ θ * (c ν - p ν) := mul_le_mul_of_nonneg_left hcp.le hθ0
      linarith
  · push Not at hlow
    have : 0 ≤ θ * (c ν - p ν) ∨ θ * (c ν - p ν) < 0 := le_or_gt _ _
    nlinarith [mul_nonneg hθ0 (sub_nonneg.2 hθ1), mul_nonneg (sub_nonneg.2 hθ1)
      (sub_nonneg.2 hlow), mul_nonneg hθ0 (sub_nonneg.2 (le_of_lt (lt_trans h4 (by linarith :
        h / (2 * N) < c ν - m))))]

/-- Once a robot has looked, every later destination of it stays above a level `L` that every
later *Look* of it respects. -/
theorem gamma_stays (r : CogRun N δ) {i : Fin N} {ν : Fin 2} {L : ℝ} {a : ℕ}
    (hlook : ∀ s ≥ a, r.looker s = some i → L ≤ r.γ (s + 1) i ν) (ha : r.looker a = some i) :
    ∀ t ≥ a + 1, L ≤ r.γ t i ν := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact hlook a le_rfl ha
  | succ t ht ih =>
    cases hl : r.looker t with
    | none => rw [r.move_γ t hl]; exact ih
    | some j =>
      by_cases hji : i = j
      · subst hji; exact hlook t (by omega) hl
      · rw [r.look_other t j i hl hji]; exact ih

/-- After it reaches its destination, the location of the robot stays above `L` as well. -/
theorem x_stays (r : CogRun N δ) {i : Fin N} {ν : Fin 2} {L : ℝ} {a b : ℕ}
    (hlook : ∀ s ≥ a, r.looker s = some i → L ≤ r.γ (s + 1) i ν) (ha : r.looker a = some i)
    (hab : a < b) (hxb : r.x b i = r.γ b i) : ∀ t ≥ b, L ≤ r.x t i ν := by
  have hg := r.gamma_stays hlook ha
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => rw [hxb]; exact hg b (by omega)
  | succ t ht ih =>
    cases hl : r.looker t with
    | none =>
      obtain ⟨θ, h0, h1, he⟩ := segment_coord (r.move_seg t hl i) ν
      have hγt := hg t (by omega)
      rw [he]
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
    | some j => rw [r.look_x t j hl]; exact ih

/-- **Lemmas 2.6-2.8 for the widest coordinate**: `ψ⁽ᵛ⁾` eventually decreases by the bound of
`Psi_round`. -/
theorem psi_round_coord (r : CogRun N δ) (hN : 2 ≤ N) (hfair : r.Fair) (t₀ : ℕ)
    {ν : Fin 2} (hmax : ∀ μ, r.width t₀ μ ≤ r.width t₀ ν) :
    ∃ t ≥ t₀, r.psi t ν ≤
      r.psi t₀ ν - min (r.Psi t₀ / (32 * (N : ℝ) ^ 2)) (δ / (4 * Real.sqrt 2 * N)) := by
  have hN0 : 0 < N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  have : Nonempty (Fin N) := ⟨⟨0, hN0⟩⟩
  set m := r.bot t₀ ν with hm
  set h := r.width t₀ ν with hhdef
  have hh' : h = r.top t₀ ν - m := rfl
  set goalD := min (r.Psi t₀ / (32 * (N : ℝ) ^ 2)) (δ / (4 * Real.sqrt 2 * N)) with hgoal
  have hPsi4 : r.Psi t₀ ≤ 4 * h := r.Psi_le_four hN0 t₀ hmax
  have hg1 : goalD ≤ r.Psi t₀ / (32 * (N : ℝ) ^ 2) := min_le_left _ _
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hq : r.Psi t₀ / (32 * (N : ℝ) ^ 2) ≤ h / (8 * (N : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hPsi4 (by positivity : (0 : ℝ) ≤ 8 * (N : ℝ) ^ 2)
    linarith
  have hh0 : 0 ≤ h := r.width_nonneg hN0 t₀ ν
  have hq4N : h / (8 * (N : ℝ) ^ 2) ≤ h / (4 * N) :=
    div_le_div_of_nonneg_left hh0 (by positivity) (by nlinarith)
  have hq4 : h / (8 * (N : ℝ) ^ 2) ≤ h / 4 :=
    div_le_div_of_nonneg_left hh0 (by positivity) (by nlinarith)
  have hq4N2 : h / (8 * (N : ℝ) ^ 2) ≤ h / (4 * (N : ℝ) ^ 2) :=
    div_le_div_of_nonneg_left hh0 (by positivity) (by nlinarith)
  rcases hh0.lt_or_eq with hh | hh
  swap
  · refine ⟨t₀, le_rfl, ?_⟩
    have : h / (8 * (N : ℝ) ^ 2) = 0 := by rw [← hh]; simp
    linarith
  have hphi : ∀ t ≥ t₀, r.phi t ν / (2 * N) ≤ r.phi t₀ ν / (2 * N) := fun t ht =>
    div_le_div_of_nonneg_right (r.phi_le_of_le ht ν) (by positivity)
  have htop : ∀ t ≥ t₀, r.top t ν ≤ r.top t₀ ν := fun t ht => r.top_antitone hN0 ν ht
  have hbot : ∀ t ≥ t₀, m ≤ r.bot t ν := fun t ht => r.bot_monotone hN0 ν ht
  by_cases H1 : ∀ l ≥ t₀, ∀ j, r.looker l = some j → m + h / (2 * N) < cog (r.x l) ν
  · -- Case 1 (Lemma 2.7): every centre of gravity seen after `t₀` is high
    set η := min (h / (4 * N)) (δ / (4 * Real.sqrt 2 * N)) with hη
    have hlook : ∀ i, ∀ s ≥ t₀, r.looker s = some i → m + η ≤ r.γ (s + 1) i ν :=
      fun i s hs hl => r.look_good hN hmax hh hs hl (H1 s hs i hl)
    choose a ha hla b hb hxb using fun i => hfair i t₀
    set T := Finset.univ.sup b with hT
    have hbT : ∀ i, b i ≤ T := fun i => Finset.le_sup (Finset.mem_univ i)
    have hT0 : t₀ ≤ T := (ha ⟨0, hN0⟩).trans ((hb _).le.trans (hbT _))
    have hloc : ∀ i, m + η ≤ r.x T i ν ∧ m + η ≤ r.γ T i ν := by
      intro i
      have hl' : ∀ s ≥ a i, r.looker s = some i → m + η ≤ r.γ (s + 1) i ν :=
        fun s hs hl => hlook i s ((ha i).trans hs) hl
      exact ⟨r.x_stays hl' (hla i) (hb i) (hxb i) T (hbT i),
        r.gamma_stays hl' (hla i) T (by have := hb i; have := hbT i; omega)⟩
    have hbotT : m + η ≤ r.bot T ν := le_ciInf fun i => le_min (hloc i).1 (hloc i).2
    refine ⟨T, hT0, ?_⟩
    have hw : r.width T ν ≤ h - η := by
      unfold width; linarith [htop T hT0]
    have hgη : goalD ≤ η := min_le_min (hq.trans hq4N) le_rfl
    unfold psi; linarith [hphi T hT0]
  · -- Case 2 (Lemmas 2.6 and 2.8): some centre of gravity seen after `t₀` is low
    push Not at H1
    obtain ⟨l, hl0, j, hlj, hcl⟩ := H1
    have hsum : ∑ i, r.x l i ν = N * cog (r.x l) ν := by
      rw [cog_apply, ← mul_assoc, mul_inv_cancel₀ hNp.ne', one_mul]
    have hxlow : ∀ i, r.x l i ν ≤ m + h / 2 := by
      intro i
      have hnn : ∀ k ∈ Finset.univ, 0 ≤ r.x l k ν - m := fun k _ => by
        linarith [(r.slab_of_le ν hl0 k).1.1]
      have := Finset.single_le_sum hnn (Finset.mem_univ i)
      rw [Finset.sum_sub_distrib, hsum] at this
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      have e2 : (N : ℝ) * (m + h / (2 * N)) = N * m + h / 2 := by field_simp
      have := mul_le_mul_of_nonneg_left hcl hNp.le
      linarith
    by_cases H2 : ∀ i, r.γ l i ν ≤ m + 3 * h / 4
    · -- every destination is low: the width drops by `h/4`
      refine ⟨l, hl0, ?_⟩
      have htopl : r.top l ν ≤ m + 3 * h / 4 :=
        ciSup_le fun i => max_le (by linarith [hxlow i]) (H2 i)
      have hw : r.width l ν ≤ 3 * h / 4 := by unfold width; linarith [hbot l hl0]
      have : goalD ≤ h / 4 := hg1.trans (hq.trans hq4)
      unfold psi; linarith [hphi l hl0]
    · -- the robot `k` with the highest destination `G`: `φ` drops by `h/(2N)` (Lemma 2.6)
      push Not at H2
      obtain ⟨i0, hi0⟩ := H2
      obtain ⟨k, -, hk⟩ :=
        Finset.exists_max_image Finset.univ (fun i => r.γ l i ν) Finset.univ_nonempty
      set G := r.γ l k ν with hG
      have hGi : m + 3 * h / 4 < G := lt_of_lt_of_le hi0 (hk i0 (Finset.mem_univ _))
      have hslab : ∀ s ≥ l, ∀ i, r.x s i ν ≤ G ∧ r.γ s i ν ≤ G := by
        intro s hs i
        have := r.mem_of_convex (convex_slab ν (r.bot l ν) G) (t₀ := l)
          (fun i => ⟨⟨(r.bot_le l ν i).1, by linarith [hxlow i]⟩,
            ⟨(r.bot_le l ν i).2, hk i (Finset.mem_univ _)⟩⟩) s hs i
        exact ⟨this.1.2, this.2.2⟩
      have hex : ∃ s, l ≤ s ∧ r.x s k = r.γ s k := by
        obtain ⟨a, ha, hla, -⟩ := hfair k l
        exact ⟨a, ha, (r.look_idle a k hla).symm⟩
      classical
      obtain ⟨hlt₁, hx₁⟩ := Nat.find_spec hex
      have hmin : ∀ s, l ≤ s → s < Nat.find hex → r.x s k ≠ r.γ s k := fun s hs hst he =>
        Nat.find_min hex hst ⟨hs, he⟩
      have hinv : ∀ s ≥ l, s ≤ Nat.find hex → r.γ s k = r.γ l k ∧
          r.phi s ν + 2 / N * r.x s k ν ≤ r.phi l ν + 2 / N * r.x l k ν := by
        intro s hs
        induction s, hs using Nat.le_induction with
        | base => intro _; exact ⟨rfl, le_rfl⟩
        | succ s hs ih =>
          intro hst
          obtain ⟨ihγ, ihφ⟩ := ih (by omega)
          have hne := hmin s hs (by omega)
          cases hlk : r.looker s with
          | none =>
            have hsh := r.phi_move_sharp hN0 hlk ν k
              (fun j => by rw [ihγ]; exact (hslab s hs j).1)
              (fun j => by rw [ihγ]; exact (hslab s hs j).2)
            refine ⟨by rw [r.move_γ s hlk]; exact ihγ, ?_⟩
            have e : 2 / (N : ℝ) * (r.x (s + 1) k ν - r.x s k ν) =
                2 / N * r.x (s + 1) k ν - 2 / N * r.x s k ν := by ring
            linarith
          | some j =>
            have hjk : k ≠ j := by
              rintro rfl; exact hne (r.look_idle s k hlk).symm
            refine ⟨by rw [r.look_other s j k hlk hjk]; exact ihγ, ?_⟩
            rw [r.look_x s j hlk]
            linarith [r.phi_look hlk ν]
      obtain ⟨hγ₁, hφ₁⟩ := hinv (Nat.find hex) hlt₁ le_rfl
      have hxG : r.x (Nat.find hex) k ν = G := by rw [hx₁, hγ₁]
      have hxl : r.x l k ν ≤ m + h / 2 := hxlow k
      have ht₁ : t₀ ≤ Nat.find hex := hl0.trans hlt₁
      refine ⟨Nat.find hex, ht₁, ?_⟩
      have hdrop : r.phi (Nat.find hex) ν ≤ r.phi t₀ ν - h / (2 * N) := by
        have e : 2 / (N : ℝ) * (h / 4) = h / (2 * N) := by field_simp; ring
        have : 2 / (N : ℝ) * (h / 4) ≤ 2 / N * (G - r.x l k ν) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have e2 : 2 / (N : ℝ) * (G - r.x l k ν) = 2 / N * G - 2 / N * r.x l k ν := by ring
        rw [hxG] at hφ₁
        linarith [r.phi_le_of_le hl0 ν]
      have hw : r.width (Nat.find hex) ν ≤ h := by
        unfold width; linarith [htop _ ht₁, hbot _ ht₁]
      have e3 : (r.phi t₀ ν - h / (2 * N)) / (2 * N) = r.phi t₀ ν / (2 * N) - h / (4 * N ^ 2) := by
        field_simp; ring
      have hd' : r.phi (Nat.find hex) ν / (2 * N) ≤ (r.phi t₀ ν - h / (2 * N)) / (2 * N) :=
        div_le_div_of_nonneg_right hdrop (by positivity)
      have : goalD ≤ h / (4 * N ^ 2) := hg1.trans (hq.trans hq4N2)
      unfold psi; linarith


/-- **Lemma 2.8** of [Cohen2005Gravitational] (p. 1523), in the plane, summed over the two
coordinates: from every time `t₀` on, `Ψ` eventually decreases by the fraction `1 / (32 N²)` of
itself or by the constant `δ / (4 √2 N)`, whichever is smaller. -/
theorem Psi_round (r : CogRun N δ) (hN : 2 ≤ N) (hδ : 0 < δ) (hfair : r.Fair) (t₀ : ℕ) :
    ∃ t ≥ t₀, r.Psi t ≤
      r.Psi t₀ - min (r.Psi t₀ / (32 * (N : ℝ) ^ 2)) (δ / (4 * Real.sqrt 2 * N)) := by
  have _ := hδ -- the bound holds for every `δ`; the hypothesis of the stub is not needed
  rcases le_total (r.width t₀ 1) (r.width t₀ 0) with h01 | h10
  · obtain ⟨t, ht, hle⟩ := r.psi_round_coord (δ := δ) hN hfair t₀ (ν := 0)
      (fun μ => by fin_cases μ <;> first | exact le_rfl | exact h01)
    exact ⟨t, ht, r.Psi_of_psi hN ht 0 hle⟩
  · obtain ⟨t, ht, hle⟩ := r.psi_round_coord (δ := δ) hN hfair t₀ (ν := 1)
      (fun μ => by fin_cases μ <;> first | exact le_rfl | exact h10)
    exact ⟨t, ht, r.Psi_of_psi hN ht 1 hle⟩

end CogRun

end

end MobilityMatters.Survey.Convergence.Gravitational
