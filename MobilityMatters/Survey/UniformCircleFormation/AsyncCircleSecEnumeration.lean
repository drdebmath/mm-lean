module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01

@[expose] public section

/-!
# UCF ASYNC: list SEC points in clockwise order with lifted arguments

Source: [Flocchini2017Uniform] (arXiv version), §3.1 p. 7, §4.1 (angle sequences) and the proof of
Lemma 5.3.8 p. 63.

A set of at least five points, all on `SEC`, is listed by decreasing argument around the centre of
`SED`; the arguments are lifted by `2π` on each turn, so that every shifted range of `|S|` indices
lists the set, consecutive points are clockwise successors (`cwNext`), and the clockwise gap
`a i - a (i+1)` is positive and equals the angular distance `θ`. The gap is at most `π`: a gap
above `π` puts every point strictly inside an open half-plane through the centre, and moving the
centre towards them shrinks the enclosing radius, against the minimality of `SED`
(`sce_not_sed`). The existence of `SED` is read off the hypothesis (otherwise centre and radius are
`0` and all points coincide). Points are written as `polyVertex c ρ a 1 0`.

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform, §4.1 and Lemmas 5.3.7–5.3.8 | `sec_clockwise_enumeration` | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The squared Euclidean norm of a plane vector is the sum of the squares of its two coordinates. -/
private theorem sce_normsq (v : P) : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]


/-- The polar point `polyVertex c ρ φ 1 0` is `c` translated by `(ρ cos φ, ρ sin φ)`. -/
private theorem sce_pv (c : P) (ρ φ : ℝ) :
    polyVertex c ρ φ 1 0 = c + !₂[ρ * Real.cos φ, ρ * Real.sin φ] := by
  simp [polyVertex]

/-- The first coordinate of `polyVertex c ρ φ 1 0 - c` is `ρ cos φ`. -/
private theorem sce_pv0 (c : P) (ρ φ : ℝ) :
    (polyVertex c ρ φ 1 0 - c).ofLp 0 = ρ * Real.cos φ := by
  simp [polyVertex]

/-- The second coordinate of `polyVertex c ρ φ 1 0 - c` is `ρ sin φ`. -/
private theorem sce_pv1 (c : P) (ρ φ : ℝ) :
    (polyVertex c ρ φ 1 0 - c).ofLp 1 = ρ * Real.sin φ := by
  simp [polyVertex]

/-- Lowering the argument `φ` by `k` full turns (`2π k`, `k` a natural number) does not change the polar point `polyVertex c ρ φ 1 0`. -/
private theorem sce_pv_shift (c : P) (ρ φ : ℝ) (k : ℕ) :
    polyVertex c ρ (φ - 2 * Real.pi * (k : ℝ)) 1 0 = polyVertex c ρ φ 1 0 := by
  rw [sce_pv, sce_pv, show 2 * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) by ring,
    Real.cos_sub_nat_mul_two_pi, Real.sin_sub_nat_mul_two_pi]

/-- For `ρ > 0`, the polar point `polyVertex c ρ φ 1 0` is at distance `ρ` from `c`, whatever the argument `φ`. -/
private theorem sce_pv_norm (c : P) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) :
    ‖polyVertex c ρ φ 1 0 - c‖ = ρ := by
  have h := sce_normsq (polyVertex c ρ φ 1 0 - c)
  rw [sce_pv0, sce_pv1] at h
  have h2 : ‖polyVertex c ρ φ 1 0 - c‖ ^ 2 = ρ ^ 2 := by
    rw [h]; nlinarith [Real.sin_sq_add_cos_sq φ]
  rw [← Real.sqrt_sq (norm_nonneg _), h2, Real.sqrt_sq hρ.le]

/-- For `ρ > 0`, the argument (`argAt`) of the polar point `polyVertex c ρ s 1 0` about `c` is `s` reduced into the interval `(-π, π]` (`toIocMod`). -/
private theorem sce_arg (c : P) {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) :
    argAt c (polyVertex c ρ s 1 0) = toIocMod Real.two_pi_pos (-Real.pi) s := by
  rw [sce_pv]
  unfold argAt
  have : (⟨(c + !₂[ρ * Real.cos s, ρ * Real.sin s] - c).ofLp 0,
      (c + !₂[ρ * Real.cos s, ρ * Real.sin s] - c).ofLp 1⟩ : ℂ) =
      (ρ : ℂ) * Complex.exp (s * Complex.I) := by
    apply Complex.ext
    · simp [Complex.exp_ofReal_mul_I_re]
    · simp [Complex.exp_ofReal_mul_I_im]
  rw [this, Complex.arg_real_mul _ hρ, Complex.arg_exp_mul_I]

/-- For `ρ > 0`, the clockwise angle `cw c` from the polar point of argument `s` to the one of argument `t` is `s - t` reduced into `[0, 2π)` (`toIcoMod`). -/
private theorem sce_cw (c : P) {ρ : ℝ} (hρ : 0 < ρ) (s t : ℝ) :
    cw c (polyVertex c ρ s 1 0) (polyVertex c ρ t 1 0) =
      toIcoMod Real.two_pi_pos 0 (s - t) := by
  unfold cw
  rw [sce_arg c hρ, sce_arg c hρ,
    ← self_sub_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) s,
    ← self_sub_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) t]
  rw [show s - toIocDiv Real.two_pi_pos (-Real.pi) s • (2 * Real.pi) -
      (t - toIocDiv Real.two_pi_pos (-Real.pi) t • (2 * Real.pi)) =
      (s - t) + (toIocDiv Real.two_pi_pos (-Real.pi) t -
        toIocDiv Real.two_pi_pos (-Real.pi) s) • (2 * Real.pi) by rw [sub_zsmul]; abel]
  exact toIcoMod_add_zsmul _ _ _ _

/-- A point at distance `ρ > 0` from `c` is the polar point of its argument. -/
private theorem sce_polar {c x : P} {ρ : ℝ} (hρ : 0 < ρ) (hx : dist x c = ρ) :
    x = polyVertex c ρ (argAt c x) 1 0 := by
  have hn : ‖x - c‖ = ρ := by rw [← dist_eq_norm]; exact hx
  set z : ℂ := ⟨(x - c).ofLp 0, (x - c).ofLp 1⟩ with hzdef
  have hz : ‖z‖ = ρ := by rw [hzdef, ucf_cplx_norm, hn]
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; linarith
  have h0 : ρ * Real.cos (argAt c x) = (x - c).ofLp 0 := by
    unfold argAt
    rw [← hzdef, Complex.cos_arg hz0, hz]; field_simp; rfl
  have h1 : ρ * Real.sin (argAt c x) = (x - c).ofLp 1 := by
    unfold argAt
    rw [← hzdef, Complex.sin_arg, hz]; field_simp; rfl
  have hsub : x - c = polyVertex c ρ (argAt c x) 1 0 - c := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]; rw [sce_pv0, h0]
    · simp only [Fin.mk_one, Fin.isValue]; rw [sce_pv1, h1]
  have := congrArg (· + c) hsub
  simpa using this

/-- For `ρ > 0` and arguments with `0 ≤ α - β ≤ π`, the geometric angle at `c` between the polar points of arguments `α` and `β` equals `α - β`. -/
private theorem sce_angle (c : P) {ρ : ℝ} (hρ : 0 < ρ) {α β : ℝ} (h0 : 0 ≤ α - β)
    (hπ : α - β ≤ Real.pi) :
    EuclideanGeometry.angle (polyVertex c ρ α 1 0) c (polyVertex c ρ β 1 0) = α - β := by
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  simp only [vsub_eq_sub]
  rw [sce_pv_norm c hρ, sce_pv_norm c hρ]
  have hin : inner ℝ (polyVertex c ρ α 1 0 - c) (polyVertex c ρ β 1 0 - c) =
      ρ ^ 2 * Real.cos (α - β) := by
    rw [ucf_inner_coords, sce_pv0, sce_pv0, sce_pv1, sce_pv1, Real.cos_sub]; ring
  rw [hin, show ρ ^ 2 * Real.cos (α - β) / (ρ * ρ) = Real.cos (α - β) by
    field_simp]
  exact Real.arccos_cos h0 hπ

/-- If every point of `S` lies at distance `ρ` from `c` and strictly on the positive side of the
direction `m`, then `c, ρ` is not a smallest enclosing disk of `S`. -/
private theorem sce_not_sed {S : Finset P} (hne : S.Nonempty) {c : P} {ρ m : ℝ} (hρ : 0 < ρ)
    (hd : ∀ x ∈ S, dist x c = ρ)
    (hpos : ∀ x ∈ S, 0 < (x - c).ofLp 0 * Real.cos m + (x - c).ofLp 1 * Real.sin m)
    (hsed : IsSED S c ρ) : False := by
  set f : P → ℝ := fun x => (x - c).ofLp 0 * Real.cos m + (x - c).ofLp 1 * Real.sin m
  obtain ⟨x0, hx0, hmin⟩ := Finset.exists_min_image S f hne
  set δ := f x0
  have hδ : 0 < δ := hpos x0 hx0
  set c' : P := c + !₂[δ * Real.cos m, δ * Real.sin m]
  have hbound : ∀ x ∈ S, dist x c' ≤ Real.sqrt (ρ ^ 2 - δ ^ 2) := by
    intro x hx
    have hx2 : (x - c).ofLp 0 ^ 2 + (x - c).ofLp 1 ^ 2 = ρ ^ 2 := by
      rw [← sce_normsq, ← dist_eq_norm, hd x hx]
    have hfx : δ ≤ f x := hmin x hx
    have hsq : dist x c' ^ 2 ≤ ρ ^ 2 - δ ^ 2 := by
      rw [dist_eq_norm, sce_normsq]
      have e0 : (x - c').ofLp 0 = (x - c).ofLp 0 - δ * Real.cos m := by
        simp [c']; ring
      have e1 : (x - c').ofLp 1 = (x - c).ofLp 1 - δ * Real.sin m := by
        simp [c']; ring
      rw [e0, e1]
      have hfx' : δ ≤ (x - c).ofLp 0 * Real.cos m + (x - c).ofLp 1 * Real.sin m := hfx
      nlinarith [Real.sin_sq_add_cos_sq m]
    rw [← Real.sqrt_sq dist_nonneg]
    exact Real.sqrt_le_sqrt hsq
  have hle := hsed.2 c' _ hbound
  have hlt : Real.sqrt (ρ ^ 2 - δ ^ 2) < ρ := by
    rw [Real.sqrt_lt' hρ]; nlinarith
  linarith

/-- If `S` has at least five points, all on `SEC`, then its radius is positive and there are points `p : ℕ → P` and lifted arguments `a : ℕ → ℝ` such that: every shifted range `p k, …, p (k + |S| - 1)` lists `S`; `p (i+1)` is the clockwise successor `cwNext S (p i)`; `a (i + |S|) = a i - 2π`; `p i` is the polar point of argument `a i` about `center S` at distance `radius S`; and each clockwise gap `a i - a (i+1)` is positive and equals `theta S (p i) (p (i+1))`. -/
theorem sec_clockwise_enumeration {S : Finset P} (h5 : 5 ≤ S.card)
    (hS : ∀ x ∈ S, OnSEC S x) :
    0 < radius S ∧ ∃ (p : ℕ → P) (a : ℕ → ℝ),
      (∀ k, S = (Finset.range S.card).image (fun i => p (k + i))) ∧
      (∀ i, p (i + 1) = cwNext S (p i)) ∧
      (∀ i, a (i + S.card) = a i - 2 * Real.pi) ∧
      (∀ i, p i = polyVertex (center S) (radius S) (a i) 1 0) ∧
      (∀ i, 0 < a i - a (i + 1) ∧
        theta S (p i) (p (i + 1)) = a i - a (i + 1)) := by
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  -- the smallest enclosing disk exists, since the points are not all equal
  have hsed : IsSED S (center S) (radius S) := by
    by_cases h : ∃ c ρ, IsSED S c ρ
    · have h1 := Classical.choose_spec (Classical.choose_spec h)
      simp only [center, radius, h, ↓reduceDIte]
      exact h1
    · exfalso
      have hc : center S = 0 := by simp only [center, h, ↓reduceDIte]
      have hr : radius S = 0 := by simp only [radius, h, ↓reduceDIte]
      have hsub : S ⊆ {0} := by
        intro x hx
        have := hS x hx
        simp only [OnSEC, hc, hr, dist_eq_zero] at this
        simp [this]
      have := Finset.card_le_card hsub
      simp at this
      omega
  have hρ : 0 < radius S := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
    by_contra hle
    push Not at hle
    have hxd := hS x hx
    have hyd := hS y hy
    unfold OnSEC at hxd hyd
    have h1 : dist x (center S) = 0 := le_antisymm (hxd ▸ hle) dist_nonneg
    have h2 : dist y (center S) = 0 := le_antisymm (hyd ▸ hle) dist_nonneg
    rw [dist_eq_zero] at h1 h2
    exact hxy (h1.trans h2.symm)
  refine ⟨hρ, ?_⟩
  set c := center S with hcdef
  set ρ := radius S with hρdef
  obtain ⟨n, hn⟩ : ∃ n, S.card = n := ⟨_, rfl⟩
  rw [hn]
  rw [hn] at h5
  have hnpos : 0 < n := by omega
  have hpolar : ∀ x ∈ S, x = polyVertex c ρ (argAt c x) 1 0 := fun x hx =>
    sce_polar hρ (hS x hx)
  -- the arguments, sorted
  set A := S.image (argAt c) with hAdef
  have hA : A.card = n := by
    rw [hAdef, Finset.card_image_of_injOn, hn]
    intro x hx y hy hxy
    rw [hpolar x hx, hpolar y hy]
    rw [hxy]
  set e := A.orderEmbOfFin hA
  let g : ℕ → ℝ := fun j => if h : j < n then e ⟨n - 1 - j, by omega⟩ else 0
  have gmem : ∀ j < n, ∃ x ∈ S, argAt c x = g j := by
    intro j hj
    have : g j ∈ A := by
      simp only [g, hj, ↓reduceDIte]
      exact Finset.orderEmbOfFin_mem A hA _
    simpa [hAdef] using this
  have grange : ∀ j < n, -Real.pi < g j ∧ g j ≤ Real.pi := by
    intro j hj
    obtain ⟨x, -, hx⟩ := gmem j hj
    rw [← hx]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have ganti : ∀ j k, j < k → k < n → g k < g j := by
    intro j k hjk hk
    simp only [g, hk, show j < n by omega, ↓reduceDIte]
    apply e.strictMono
    exact Fin.mk_lt_mk.2 (by omega)
  let a : ℕ → ℝ := fun i => g (i % n) - 2 * Real.pi * ((i / n : ℕ) : ℝ)
  let p : ℕ → P := fun i => polyVertex c ρ (a i) 1 0
  have hpg : ∀ i, p i = polyVertex c ρ (g (i % n)) 1 0 := fun i => sce_pv_shift c ρ _ _
  have hpS : ∀ i, p i ∈ S := by
    intro i
    obtain ⟨x, hx, hxg⟩ := gmem (i % n) (Nat.mod_lt _ hnpos)
    rw [hpg, ← hxg, ← hpolar x hx]
    exact hx
  have ha_n : ∀ i, a (i + n) = a i - 2 * Real.pi := by
    intro i
    simp only [a, Nat.add_mod_right, Nat.add_div_right i hnpos]
    push_cast; ring
  have ha_succ : ∀ i, a (i + 1) < a i := by
    intro i
    have hd := Nat.div_add_mod i n
    have hm := Nat.mod_lt i hnpos
    by_cases hlt : i % n + 1 < n
    · have hu : (i + 1) / n = i / n ∧ (i + 1) % n = i % n + 1 := by
        apply (Nat.div_mod_unique hnpos).2
        refine ⟨?_, hlt⟩
        generalize n * (i / n) = M at hd; omega
      simp only [a, hu.1, hu.2]
      have := ganti (i % n) (i % n + 1) (by omega) hlt
      linarith
    · have hu : (i + 1) / n = i / n + 1 ∧ (i + 1) % n = 0 := by
        apply (Nat.div_mod_unique hnpos).2
        refine ⟨?_, hnpos⟩
        rw [Nat.mul_add, Nat.mul_one]
        generalize n * (i / n) = M at hd; omega
      simp only [a, hu.1, hu.2]
      have h1 := grange (i % n) hm
      have h2 := grange 0 hnpos
      push_cast
      nlinarith [Real.pi_pos]
  have hanti : StrictAnti a := strictAnti_nat_of_succ_lt ha_succ
  have hwin : ∀ i j, i < j → j < i + n → 0 < a i - a j ∧ a i - a j < 2 * Real.pi := by
    intro i j hij hjn
    have h1 := hanti hij
    have h2 := hanti hjn
    rw [ha_n] at h2
    constructor <;> linarith
  have hcw : ∀ i j, i < j → j < i + n → cw c (p i) (p j) = a i - a j := by
    intro i j hij hjn
    rw [sce_cw c hρ, toIcoMod_eq_self]
    have := hwin i j hij hjn
    constructor <;> linarith
  -- every shifted range enumerates `S`
  have henum : ∀ k, S = (Finset.range n).image (fun t => p (k + t)) := by
    intro k
    ext x
    constructor
    · intro hx
      have hxA : argAt c x ∈ A := Finset.mem_image_of_mem _ hx
      have hxR : argAt c x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact hxA
      obtain ⟨m, hm⟩ := hxR
      set j := n - 1 - m.1
      have hj : j < n := by omega
      have hgj : g j = argAt c x := by
        simp only [g, hj, ↓reduceDIte]
        rw [← hm]
        congr 1
        ext
        simp only [j]
        omega
      refine Finset.mem_image.2 ⟨(j + n - k % n) % n, Finset.mem_range.2 (Nat.mod_lt _ hnpos), ?_⟩
      have hmod : (k + (j + n - k % n) % n) % n = j := by
        rw [Nat.add_mod_mod]
        have hd := Nat.div_add_mod k n
        have hkm := Nat.mod_lt k hnpos
        have : k + (j + n - k % n) = j + n * (k / n + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          generalize n * (k / n) = M at hd; omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
      rw [hpg, hmod, hgj, ← hpolar x hx]
    · intro hx
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hx
      exact hpS _
  refine ⟨p, a, henum, ?_, ha_n, fun i => rfl, ?_⟩
  · -- the clockwise successor
    intro i
    have hne1 : p (i + 1) ≠ p i := by
      intro h
      have h1 := hcw i (i + 1) (by omega) (by omega)
      rw [h, sce_cw c hρ, sub_self, toIcoMod_eq_self _ |>.2 ⟨le_refl _, by
        simp [Real.pi_pos]⟩] at h1
      have := ha_succ i
      linarith
    have hmem1 : p (i + 1) ∈ S.erase (p i) := Finset.mem_erase.2 ⟨hne1, hpS _⟩
    have hner : (S.erase (p i)).Nonempty := ⟨_, hmem1⟩
    unfold cwNext
    simp only [hner, ↓reduceDIte]
    obtain ⟨hy, hymin⟩ := Classical.choose_spec
      (Finset.exists_min_image (S.erase (p i)) (cw (center S) (p i)) hner)
    set y := Classical.choose
      (Finset.exists_min_image (S.erase (p i)) (cw (center S) (p i)) hner)
    obtain ⟨hyi, hyS⟩ := Finset.mem_erase.1 hy
    rw [henum i] at hyS
    obtain ⟨t, ht, hty⟩ := Finset.mem_image.1 hyS
    rw [← hty] at hyi hymin ⊢
    have ht' := Finset.mem_range.1 ht
    have ht0 : t ≠ 0 := by
      rintro rfl; exact hyi (by simp)
    have hle := hymin _ hmem1
    rw [hcw i (i + t) (by omega) (by omega), hcw i (i + 1) (by omega) (by omega)] at hle
    have : a (i + 1) ≤ a (i + t) := by linarith
    have h1 : i + t ≤ i + 1 := by
      by_contra hc
      push Not at hc
      have := hanti hc
      linarith
    have : t = 1 := by omega
    subst this
    rfl
  · intro i
    have hpos := sub_pos.2 (ha_succ i)
    refine ⟨hpos, ?_⟩
    -- every clockwise gap is at most `π`
    have hgap : a i - a (i + 1) ≤ Real.pi := by
      by_contra hgt
      push Not at hgt
      set m := (a (i + 1) + a i - 2 * Real.pi) / 2
      apply sce_not_sed hne hρ (fun x hx => hS x hx) _ hsed (m := m)
      intro x hx
      rw [henum (i + 1)] at hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
      have ht' := Finset.mem_range.1 ht
      simp only [p]
      rw [sce_pv0, sce_pv1]
      have hlo : a (i + n) ≤ a (i + 1 + t) := hanti.antitone (by omega)
      have hhi : a (i + 1 + t) ≤ a (i + 1) := hanti.antitone (by omega)
      rw [ha_n] at hlo
      have hc : 0 < Real.cos (a (i + 1 + t) - m) := by
        apply Real.cos_pos_of_mem_Ioo
        constructor <;> simp only [m] <;> linarith
      have key : ∀ θ μ : ℝ, ρ * Real.cos θ * Real.cos μ + ρ * Real.sin θ * Real.sin μ =
          ρ * Real.cos (θ - μ) := fun θ μ => by rw [Real.cos_sub]; ring
      rw [key]
      exact mul_pos hρ hc
    exact sce_angle c hρ hpos.le hgap

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
