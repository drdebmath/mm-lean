module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FaComm
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FinishSamesectorIff
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FinishOrderTransport

@[expose] public section

/-!
# Reachability of a finish line with at most two internal points per sector

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform arXiv, Proposition 4.1.21, PDF p. 31 | `frt_finish_reach` | PROVED |

Proof notes. The hypothesis `hcount` (at most two internal points per occupied sector) is the
Proposition 4.1.9 bound, discharged by the sibling task in the parent file; this file proves the
reachability step under it. Clockwise angles are cut at one external point `e`:
`θ p = cw c e p`. A main sector spans less than `π` (`ft_antipodal`), so every point of the chord
from `x` to `F'(g x)` has its angle between `θ x` and `θ (g x)` (`frt_segment`, adapted from
`finish_sector_segment` of `AsyncCircleFinishAngles`, interval inclusion only). A robot `z` whose ray
meets that chord is therefore internal and in the sector of `x` (`frt_obs`). With two internal
points `p, q` of a sector, `θ p < θ q`, the clockwise successor of `p` in `S` is `q`, so the order
isomorphism gives `g q = cwNext (E ∪ F) (g p)`; cutting at `e` (fixed by the correspondence) gives
`θ (g p) < θ (g q)` (`frt_order`). If both points of the sector were blocked, or one were on its
line and the other blocked, the angles would contradict this order (paper p. 31).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The vector from `c` to `p` as a complex number. -/
noncomputable def frt_z (c p : P) : ℂ := ⟨(p - c).ofLp 0, (p - c).ofLp 1⟩

/-- The vector from `c` to itself is zero, so its complex coordinate `frt_z c c` is `0`. -/
theorem frt_z_self (c : P) : frt_z c c = 0 := by
  apply Complex.ext <;> simp [frt_z]

/-- If `p + q = 1`, then `frt_z c (p • x + q • d)` is the corresponding complex affine combination `(p : ℂ) * frt_z c x + (q : ℂ) * frt_z c d`. The hypothesis `hpq : p + q = 1` is what cancels the contribution of `c` in the coordinates. -/
theorem frt_z_comb (c x d : P) {p q : ℝ} (hpq : p + q = 1) :
    frt_z c (p • x + q • d) = (p : ℂ) * frt_z c x + (q : ℂ) * frt_z c d := by
  apply Complex.ext
  · simp [frt_z]
    linear_combination (c.ofLp 0) * hpq
  · simp [frt_z]
    linear_combination (c.ofLp 1) * hpq

/-- `SameSector c E x y` is symmetric in `x` and `y`: the two disjuncts in the definition of `SameSector` are interchanged. -/
theorem frt_comm {c : P} {E : Finset P} {x y : P} :
    SameSector c E x y ↔ SameSector c E y x :=
  sameSector_comm

/-- With the external cut point `e ∈ E` and `hab : cw c e x ≤ cw c e y`, `x` and `y` lie in the same sector iff no point `z ∈ E` has its cut angle `cw c e z` in the closed interval `Set.Icc (cw c e x) (cw c e y)` between the cut angles of `x` and `y`. -/
theorem frt_iff_le {c e : P} {E : Finset P} (he : e ∈ E) {x y : P}
    (hab : cw c e x ≤ cw c e y) :
    SameSector c E x y ↔ ∀ z ∈ E, cw c e z ∉ Set.Icc (cw c e x) (cw c e y) := by
  exact fsi_iff_le he hab

/-- Unordered form of `frt_iff_le`, for the external cut point `e ∈ E`: `x` and `y` lie in the same sector iff no point `z ∈ E` has its cut angle `cw c e z` in the closed interval from `min (cw c e x) (cw c e y)` to `max (cw c e x) (cw c e y)`, i.e. between the cut angles of `x` and `y`. -/
theorem frt_sameSector_iff {c e : P} {E : Finset P} (he : e ∈ E) (x y : P) :
    SameSector c E x y ↔ ∀ z ∈ E,
      cw c e z ∉ Set.Icc (min (cw c e x) (cw c e y)) (max (cw c e x) (cw c e y)) := by
  exact fsi_sameSector_iff he x y

/-- If `x ≠ c`, `Q ≠ 0` and `frt_z c y = frt_z c x * Q`, then the clockwise angle from `x` to `y` around `c` is `-Complex.arg Q`, reduced modulo `2 * Real.pi` into `[0, 2 * Real.pi)` by `toIcoMod Real.two_pi_pos 0`. -/
theorem frt_cw_of_mul {c x y : P} {Q : ℂ} (hx : x ≠ c) (hQ : Q ≠ 0)
    (h : frt_z c y = frt_z c x * Q) :
    cw c x y = toIcoMod Real.two_pi_pos 0 (-Complex.arg Q) :=
  fot_cw_of_mul hx hQ h

/-- The chord step, with the sector read clockwise from `x` to `d`. -/
theorem frt_core {S : Finset P} (hS : S.Nonempty) (hr : 0 < radius S)
    {e x d : P} (he : e ∈ extPts S) (hx : x ≠ center S) (hd : d ≠ center S)
    (h1 : ∀ z ∈ extPts S, cw (center S) x d < cw (center S) x z) :
    cw (center S) e x ≤ cw (center S) e d ∧
    (∀ y ∈ segment ℝ x d, y ≠ center S ∧
        cw (center S) e y ∈ Set.Icc (cw (center S) e x) (cw (center S) e d)) := by
  -- the sector spans less than `π`
  have hβπ : cw (center S) x d < Real.pi := by
    by_contra hge
    have hge' : Real.pi ≤ cw (center S) x d := not_lt.1 hge
    have hw : center S - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
    have hEs : ∀ z ∈ extPts S, cross (center S - x) (z - center S) < 0 := by
      intro z hz
      have hzc : z ≠ center S := fc_sec_ne hr (fc_ext_mem hz).2
      have h2 := h1 z hz
      obtain ⟨-, h3⟩ := ucf_cw_mem (center S) x z
      have hs := ft_sin_neg_of (by linarith) h3
      have key := ft_sin_cw hx hzc
      have n1 := norm_pos_iff.2 (ft_cplx_ne hx)
      have n2 := norm_pos_iff.2 (ft_cplx_ne hzc)
      have hneg : cross (center S - x) (z - center S) = - cross (x - center S) (z - center S) := by
        simp only [cross, PiLp.sub_apply]; ring
      have := mul_neg_of_neg_of_pos hs (mul_pos n1 n2)
      linarith
    obtain ⟨z, hz, hz0, -⟩ :=
      ft_antipodal hS hr hw (fun z hz => (hEs z hz).le) (s := 1) one_ne_zero
    linarith [hEs z hz]
  -- angles from `e`
  obtain ⟨ha0, ha1⟩ := ucf_cw_mem (center S) e x
  obtain ⟨hβ0, -⟩ := ucf_cw_mem (center S) x d
  have hθe : cw (center S) e e = 0 := fc_cw_self _ _
  have he1 := h1 e he
  have hapos : 0 < cw (center S) e x := by
    rcases eq_or_lt_of_le ha0 with h | h
    · rw [ucf_cw_ge (show cw (center S) e x ≤ cw (center S) e e by linarith)] at he1
      linarith
    · exact h
  rw [ucf_cw_lt (show cw (center S) e e < cw (center S) e x by linarith)] at he1
  have hconv : ∀ p, cw (center S) x p ≤ cw (center S) x d →
      cw (center S) e p = cw (center S) e x + cw (center S) x p := by
    intro p hp
    obtain ⟨hp0, -⟩ := ucf_cw_mem (center S) e p
    rcases le_or_gt (cw (center S) e x) (cw (center S) e p) with h | h
    · rw [ucf_cw_ge h]; ring
    · rw [ucf_cw_lt h] at hp; linarith
  have hθd := hconv d le_rfl
  -- complex coordinates
  have hX : frt_z (center S) x ≠ 0 := ft_cplx_ne hx
  have hD : frt_z (center S) d ≠ 0 := ft_cplx_ne hd
  obtain ⟨ω, hXD⟩ : ∃ ω, frt_z (center S) x * ω = frt_z (center S) d :=
    ⟨(frt_z (center S) x)⁻¹ * frt_z (center S) d, by
      linear_combination frt_z (center S) d * mul_inv_cancel₀ hX⟩
  have hω0 : ω ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hXD
    exact hD hXD.symm
  have hβω := frt_cw_of_mul hx hω0 hXD.symm
  have hargω : Complex.arg ω ≤ 0 := by
    by_contra h
    have h' : 0 < Complex.arg ω := not_le.1 h
    rw [ucf_tm_neg (by linarith [Complex.arg_le_pi ω]) (by linarith)] at hβω
    linarith [Complex.arg_le_pi ω]
  have hβ : cw (center S) x d = -Complex.arg ω := by
    rw [hβω]
    exact ucf_tm_nonneg (by linarith) (by linarith [Complex.neg_pi_lt_arg ω, Real.pi_pos])
  have hωpos : ω.im < 0 ∨ (ω.im = 0 ∧ 0 < ω.re) := by
    rcases lt_trichotomy ω.im 0 with h | h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      rcases lt_trichotomy ω.re 0 with h' | h' | h'
      · have := Complex.arg_eq_pi_iff.2 ⟨h', h⟩
        linarith [Real.pi_pos]
      · exact absurd (Complex.ext (by simp [h']) (by simp [h])) hω0
      · exact h'
    · have h1 := Complex.arg_nonneg_iff.2 h.le
      have h2 := Complex.arg_eq_zero_iff.1 (le_antisymm hargω h1)
      linarith [h2.2]
  have hωim : ω.im ≤ 0 := by rcases hωpos with h | ⟨h, -⟩ <;> linarith
  -- points of the chord
  have hmain : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p + q = 1 →
      p • x + q • d ≠ center S ∧
      cw (center S) x (p • x + q • d) = -Complex.arg ((p : ℂ) + (q : ℂ) * ω) ∧
      Complex.arg ω ≤ Complex.arg ((p : ℂ) + (q : ℂ) * ω) := by
    intro p q hp hq hpq
    have hre : ((p : ℂ) + (q : ℂ) * ω).re = p + q * ω.re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
    have him : ((p : ℂ) + (q : ℂ) * ω).im = q * ω.im := by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, zero_add]
    have hQ : ((p : ℂ) + (q : ℂ) * ω).im < 0 ∨
        (((p : ℂ) + (q : ℂ) * ω).im = 0 ∧ 0 < ((p : ℂ) + (q : ℂ) * ω).re) := by
      rw [hre, him]
      rcases eq_or_lt_of_le hq with hq0 | hqpos
      · right
        rw [← hq0]
        exact ⟨by ring, by linarith⟩
      · rcases hωpos with h | ⟨h, h'⟩
        · exact Or.inl (mul_neg_of_pos_of_neg hqpos h)
        · right
          rw [h, mul_zero]
          exact ⟨rfl, by have := mul_pos hqpos h'; linarith⟩
    have hQ0 : ((p : ℂ) + (q : ℂ) * ω) ≠ 0 := by
      intro h0
      rw [h0] at hQ
      simp at hQ
    have hy : frt_z (center S) (p • x + q • d) =
        frt_z (center S) x * ((p : ℂ) + (q : ℂ) * ω) := by
      rw [frt_z_comb _ _ _ hpq, ← hXD]; ring
    have hyc : p • x + q • d ≠ center S := by
      intro h0
      have h1 : frt_z (center S) (p • x + q • d) = 0 := by rw [h0]; exact frt_z_self _
      rw [hy] at h1
      exact mul_ne_zero hX hQ0 h1
    have hcw := frt_cw_of_mul hx hQ0 hy
    rw [ucf_tm_nonneg (by
        rcases hQ with h | ⟨h, h'⟩
        · linarith [Complex.arg_neg_iff.2 h]
        · linarith [(Complex.arg_eq_zero_iff.2 ⟨h'.le, h⟩)])
      (by linarith [Complex.neg_pi_lt_arg ((p : ℂ) + (q : ℂ) * ω), Real.pi_pos])] at hcw
    have hQR : ω * ((p : ℂ) * ω⁻¹ + q) = (p : ℂ) + (q : ℂ) * ω := by
      linear_combination (p : ℂ) * mul_inv_cancel₀ hω0
    have hR0 : ((p : ℂ) * ω⁻¹ + q) ≠ 0 := by
      intro h0
      apply hQ0
      rw [← hQR, h0, mul_zero]
    have hRim' : ((p : ℂ) * ω⁻¹ + q).im = p * (-ω.im / Complex.normSq ω) := by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, Complex.inv_im]
    have hRim : 0 ≤ ((p : ℂ) * ω⁻¹ + q).im := by
      rw [hRim']
      exact mul_nonneg hp (div_nonneg (by linarith) (Complex.normSq_nonneg ω))
    have hRarg := Complex.arg_nonneg_iff.2 hRim
    have hsum := Complex.arg_mul hω0 hR0
      ⟨by linarith [Complex.neg_pi_lt_arg ω], by linarith [Complex.arg_le_pi ((p : ℂ) * ω⁻¹ + q)]⟩
    rw [hQR] at hsum
    exact ⟨hyc, hcw, by linarith⟩
  refine ⟨by linarith, ?_⟩
  rintro y ⟨p, q, hp, hq, hpq, rfl⟩
  obtain ⟨hyc, hcw, hle⟩ := hmain p q hp hq hpq
  have hle' : cw (center S) x (p • x + q • d) ≤ cw (center S) x d := by
    rw [hcw, hβ]; linarith
  have h3 := hconv _ hle'
  obtain ⟨h4, -⟩ := ucf_cw_mem (center S) x (p • x + q • d)
  exact ⟨hyc, by linarith, by linarith⟩

/-- Every point of a chord inside an occupied sector has its angle between the end angles. -/
theorem frt_segment {S : Finset P} (hS : S.Nonempty) (hr : 0 < radius S)
    {e x d : P} (he : e ∈ extPts S) (hx : x ≠ center S) (hd : d ≠ center S)
    (hsector : SameSector (center S) (extPts S) x d) :
    ∀ y ∈ segment ℝ x d, y ≠ center S ∧ cw (center S) e y ∈
        Set.Icc (min (cw (center S) e x) (cw (center S) e d))
          (max (cw (center S) e x) (cw (center S) e d)) := by
  rcases hsector with h | h
  · obtain ⟨hle, h1⟩ := frt_core hS hr he hx hd h
    rw [min_eq_left hle, max_eq_right hle]
    exact h1
  · obtain ⟨hle, h1⟩ := frt_core hS hr he hd hx h
    rw [min_eq_right hle, max_eq_left hle, segment_symm]
    exact h1

/-- If `p ≠ c`, `q ≠ c` and `p - c` and `q - c` lie on the same ray (`SameRay ℝ (p - c) (q - c)`), then `p` and `q` have the same argument seen from `c`: `argAt c p = argAt c q`. -/
theorem frt_arg_of_sameRay {c p q : P} (hp : p ≠ c) (hq : q ≠ c)
    (h : SameRay ℝ (p - c) (q - c)) : argAt c p = argAt c q := by
  obtain ⟨r, hr, hrq⟩ := h.exists_pos_left (sub_ne_zero.2 hp) (sub_ne_zero.2 hq)
  have hz : frt_z c q = (r : ℂ) * frt_z c p := by
    simp only [frt_z]
    rw [← hrq]
    apply Complex.ext <;> simp
  show Complex.arg (frt_z c p) = Complex.arg (frt_z c q)
  rw [hz, Complex.arg_real_mul _ hr]

/-- Equality of arguments seen from `c`, `argAt c p = argAt c q`, implies equality of the clockwise angles from the cut point `e` around `c`: `cw c e p = cw c e q`. -/
theorem frt_cw_congr {c e p q : P} (h : argAt c p = argAt c q) : cw c e p = cw c e q := by
  unfold cw
  rw [h]

/-- If `p` and `q` both lie on `SEC S` (`OnSEC S p` and `OnSEC S q`, i.e. at distance `radius S` from `center S`) and have the same clockwise angle from `e` around `center S`, then `p = q`: they lie on the same ray from `center S` at the same distance from it. -/
theorem frt_eq_of_cw {S : Finset P} {e p q : P} (hp : OnSEC S p) (hq : OnSEC S q)
    (h : cw (center S) e p = cw (center S) e q) : p = q := by
  have h0 : cw (center S) p q = 0 := by
    rw [ucf_cw_trans (center S) e p q, h, sub_self, ucf_tm_zero]
  have hray := ucf_sameRay_of_arg (ucf_cw_eq_zero h0)
  have hp' : dist p (center S) = radius S := hp
  have hq' : dist q (center S) = radius S := hq
  have hn : ‖p - center S‖ = ‖q - center S‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, hp', hq']
  exact sub_left_inj.1 (hray.eq_of_norm_eq hn)

/-- Splitting a closed interval at `b`: if `t` lies in the closed interval between `a` and `c` (`min a c ≤ t` and `t ≤ max a c`), then `t` lies in the closed interval between `a` and `b` or in the closed interval between `b` and `c`. -/
theorem frt_icc_split {a b c t : ℝ} (h1 : min a c ≤ t) (h2 : t ≤ max a c) :
    (min a b ≤ t ∧ t ≤ max a b) ∨ (min b c ≤ t ∧ t ≤ max b c) := by
  simp only [min_le_iff, le_max_iff] at h1 h2 ⊢
  rcases le_total t b with htb | htb
  · rcases h1 with h | h
    · exact Or.inl ⟨Or.inl h, Or.inr htb⟩
    · exact Or.inr ⟨Or.inr h, Or.inl htb⟩
  · rcases h2 with h | h
    · exact Or.inl ⟨Or.inr htb, Or.inl h⟩
    · exact Or.inr ⟨Or.inl htb, Or.inr h⟩

/-- With the external cut point `e ∈ E`, `SameSector c E` is transitive: from `SameSector c E x y` and `SameSector c E y z` it follows that `SameSector c E x z`. -/
theorem frt_sector_trans {c e : P} {E : Finset P} (he : e ∈ E) {x y z : P}
    (h1 : SameSector c E x y) (h2 : SameSector c E y z) : SameSector c E x z := by
  rw [frt_sameSector_iff he] at h1 h2 ⊢
  intro w hw hmem
  obtain ⟨ha, hb⟩ := hmem
  rcases frt_icc_split (b := cw c e y) ha hb with h | h
  · exact h1 w hw h
  · exact h2 w hw h

/-- If every point of `F` lies on `SEC S` (`∀ x ∈ F, OnSEC S x`), `g` is a finish correspondence (`IsFinishCorr S g F`), and `x` is an internal point (`x ∈ intPts S`), then `g x ∈ extPts S ∪ F` and `g x` lies on `SEC S` (`OnSEC S (g x)`). -/
theorem frt_g_mem {S F : Finset P} (hF : ∀ x ∈ F, OnSEC S x) {g : P → P}
    (hg : IsFinishCorr S g F) {x : P} (hx : x ∈ intPts S) :
    g x ∈ extPts S ∪ F ∧ OnSEC S (g x) := by
  have hxE : x ∉ extPts S := fun h => (fc_int_mem hx).2 (fc_ext_mem h).2
  have hm := hg.1.1.mapsTo (show x ∈ (S : Set P) from Finset.mem_coe.2 (fc_int_mem hx).1)
  have hm' : g x ∈ extPts S ∪ F := by simpa [hxE] using hm
  refine ⟨hm', ?_⟩
  rcases Finset.mem_union.1 hm' with h | h
  · exact (fc_ext_mem h).2
  · exact hF _ h

/-- The correspondence keeps the clockwise order of the two internal points of a sector. -/
theorem frt_order {S F : Finset P} (hS : IsValid S) (hF : ∀ x ∈ F, OnSEC S x) {g : P → P}
    (hg : IsFinishCorr S g F) {e p q : P} (he : e ∈ extPts S)
    (hp : p ∈ intPts S) (hq : q ∈ intPts S)
    (hpq : cw (center S) e p < cw (center S) e q)
    (honly : ∀ w ∈ S, w ≠ p → cw (center S) e w ≤ cw (center S) e q →
      cw (center S) e p ≤ cw (center S) e w → w = q) :
    cw (center S) e (g p) < cw (center S) e (g q) := by
  have hSne : S.Nonempty := ft_valid_nonempty hS
  have hC : ¬ IsCoRadial S := hS.2.1
  have hpE : p ∉ extPts S := fun h => (fc_int_mem hp).2 (fc_ext_mem h).2
  have hqE : q ∉ extPts S := fun h => (fc_int_mem hq).2 (fc_ext_mem h).2
  have hpS := (fc_int_mem hp).1
  have hqS := (fc_int_mem hq).1
  have hθe : cw (center S) e e = 0 := fc_cw_self _ e
  have hnext : cwNext S p = q := by
    have hqp : q ≠ p := by
      rintro rfl
      exact lt_irrefl _ hpq
    refine fc_next_eq hC (Finset.mem_erase.2 ⟨hqp, hqS⟩) ?_
    intro w hw
    obtain ⟨hwp, hwS⟩ := Finset.mem_erase.1 hw
    rw [ucf_cw_ge hpq.le]
    obtain ⟨-, hq2⟩ := ucf_cw_mem (center S) e q
    rcases le_or_gt (cw (center S) e p) (cw (center S) e w) with h | h
    · rw [ucf_cw_ge h]
      by_contra hlt
      push Not at hlt
      have hwq := honly w hwS hwp (by linarith) h
      rw [hwq] at hlt
      linarith
    · rw [ucf_cw_lt h]
      obtain ⟨hw0, -⟩ := ucf_cw_mem (center S) e w
      linarith
  have hhom : g q = cwNext (extPts S ∪ F) (g p) := by
    have h := hg.1.2 p hpS
    rw [hnext] at h
    simpa [hpE, hqE] using h
  have hT : ∀ t ∈ extPts S ∪ F, OnSEC S t := fun t ht =>
    (Finset.mem_union.1 ht).elim (fun h => (fc_ext_mem h).2) (hF t)
  have hcB : center (extPts S ∪ F) = center S :=
    (ft_center_radius hSne (fun t ht => Finset.mem_union_left F ht) hT).1
  have hpos : ∀ x ∈ intPts S, 0 < cw (center S) e (g x) := by
    intro x hx
    have hs := (frt_sameSector_iff he x (g x)).1 (hg.2 x hx) e he
    rw [hθe] at hs
    by_contra h0
    push Not at h0
    exact hs ⟨min_le_of_right_le h0, le_trans (ucf_cw_mem (center S) e x).1 (le_max_left _ _)⟩
  have hgpq : cw (center S) e (g p) ≤ cw (center S) e (g q) := by
    by_contra hlt
    push Not at hlt
    have hgp0 := hpos p hp
    have hgpe : e ≠ g p := by
      intro h
      rw [← h, hθe] at hgp0
      exact lt_irrefl _ hgp0
    have hmem : e ∈ (extPts S ∪ F).erase (g p) :=
      Finset.mem_erase.2 ⟨hgpe, Finset.mem_union_left _ he⟩
    have hspec := (fc_next_spec ⟨e, hmem⟩).2 e hmem
    rw [← hhom, hcB] at hspec
    rw [ucf_cw_lt hlt, ucf_cw_lt (show cw (center S) e e < cw (center S) e (g p) by
      rw [hθe]; exact hgp0), hθe] at hspec
    linarith [hpos q hq]
  rcases lt_or_eq_of_le hgpq with h | h
  · exact h
  · exfalso
    have hpq' : g p = g q := frt_eq_of_cw (frt_g_mem hF hg hp).2 (frt_g_mem hF hg hq).2 h
    have hpq'' : p = q := hg.1.1.injOn (Finset.mem_coe.2 hpS) (Finset.mem_coe.2 hqS)
      (by simpa [hpE, hqE] using hpq')
    rw [hpq''] at hpq
    exact lt_irrefl _ hpq

/-- A robot whose ray meets the chord from `x` to `F'(g x)` is an internal point of the sector of
`x`, with its angle between those of `x` and `g x`. -/
theorem frt_obs {S F : Finset P} (hS : IsValid S) (hF : ∀ x ∈ F, OnSEC S x) {g : P → P}
    (hg : IsFinishCorr S g F) {e x y z : P} (he : e ∈ extPts S) (hx : x ∈ intPts S)
    (hy : y ∈ segment ℝ x (antiFoot S (g x))) (hz : z ∈ S) (hzx : z ≠ x)
    (hyz : SameRay ℝ (y - center S) (z - center S)) :
    z ∈ intPts S ∧ SameSector (center S) (extPts S) x z ∧
      min (cw (center S) e x) (cw (center S) e (g x)) ≤ cw (center S) e z ∧
      cw (center S) e z ≤ max (cw (center S) e x) (cw (center S) e (g x)) ∧
      cw (center S) e z ≠ cw (center S) e x := by
  have hSne := ft_valid_nonempty hS
  have hr := ft_radius_pos hS
  have hxS := (fc_int_mem hx).1
  have hxc : x ≠ center S := ft_ne_center hS hxS
  have hzc : z ≠ center S := ft_ne_center hS hz
  obtain ⟨-, hgsec⟩ := frt_g_mem hF hg hx
  have hgc : g x ≠ center S := fc_sec_ne hr hgsec
  have hdist : 0 < dist (g x) (center S) := dist_pos.2 hgc
  have hk : 0 < radius S / 3 / dist (g x) (center S) := div_pos (by linarith) hdist
  have ha : antiFoot S (g x) - center S =
      (radius S / 3 / dist (g x) (center S)) • (g x - center S) := by
    unfold antiFoot
    abel
  have hac : antiFoot S (g x) ≠ center S := by
    intro h
    have h0 : antiFoot S (g x) - center S = 0 := sub_eq_zero.2 h
    rw [ha] at h0
    exact (smul_ne_zero hk.ne' (sub_ne_zero.2 hgc)) h0
  have hθa : cw (center S) e (antiFoot S (g x)) = cw (center S) e (g x) :=
    frt_cw_congr (frt_arg_of_sameRay hac hgc
      (by rw [ha]; exact (SameRay.sameRay_pos_smul_right _ hk).symm))
  have hsecI := (frt_sameSector_iff he x (g x)).1 (hg.2 x hx)
  have hseca : SameSector (center S) (extPts S) x (antiFoot S (g x)) := by
    rw [frt_sameSector_iff he, hθa]
    exact hsecI
  obtain ⟨hyc, hyI⟩ := frt_segment hSne hr he hxc hac hseca y hy
  rw [hθa] at hyI
  have hθz : cw (center S) e z = cw (center S) e y :=
    (frt_cw_congr (frt_arg_of_sameRay hyc hzc hyz)).symm
  rw [← hθz] at hyI
  obtain ⟨hz1, hz2⟩ := hyI
  have hzE : z ∉ extPts S := fun h => hsecI z h ⟨hz1, hz2⟩
  have hzI : z ∈ intPts S :=
    Finset.mem_filter.2 ⟨hz, fun h => hzE (Finset.mem_filter.2 ⟨hz, h⟩)⟩
  have hxz : SameSector (center S) (extPts S) x z := by
    rw [frt_sameSector_iff he]
    intro w hw hmem
    obtain ⟨hw1, hw2⟩ := hmem
    exact hsecI w hw ⟨le_trans (le_min (min_le_left _ _) hz1) hw1,
      le_trans hw2 (max_le (le_max_left _ _) hz2)⟩
  exact ⟨hzI, hxz, hz1, hz2, fun h => hzx (fc_theta_inj hS.2.1 hz hxS h)⟩

/-- With at most two internal points per occupied sector, an off-line point can move. -/
theorem frt_finish_reach {S F : Finset P} (hS : IsValid S)
    (hcount : ∀ x ∈ intPts S,
      ((intPts S).filter fun y => SameSector (center S) (extPts S) x y).card ≤ 2)
    (hF : ∀ x ∈ F, OnSEC S x) (g : P → P) (hg : IsFinishCorr S g F)
    (hoff : ∃ x ∈ intPts S, ¬ SameRay ℝ (x - center S) (g x - center S)) :
    ∃ x ∈ intPts S, ¬ SameRay ℝ (x - center S) (g x - center S) ∧
      ∀ y ∈ segment ℝ x (antiFoot S (g x)), ∀ z ∈ S, z ≠ x →
        ¬ SameRay ℝ (y - center S) (z - center S) := by
  have hSne := ft_valid_nonempty hS
  have hr := ft_radius_pos hS
  have hC : ¬ IsCoRadial S := hS.2.1
  -- an external point, at which the angles are cut
  obtain ⟨e, he⟩ : (extPts S).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    obtain ⟨x, hx⟩ := ft_valid_nonempty hS
    have hw : x - center S ≠ 0 := sub_ne_zero.2 (ft_ne_center hS hx)
    obtain ⟨e, he, -⟩ := ft_antipodal hSne hr hw
      (fun e he => by rw [hne] at he; simp at he) (s := 1) one_ne_zero
    rw [hne] at he
    simp at he
  by_contra H
  push Not at H
  obtain ⟨x0, hx0, hoff0⟩ := hoff
  obtain ⟨y0, hy0, z, hz, hzx, hyz⟩ := H x0 hx0 hoff0
  obtain ⟨hzI, hsecz, hz1, hz2, hθne⟩ := frt_obs hS hF hg he hx0 hy0 hz hzx hyz
  have hzc : z ≠ center S := ft_ne_center hS hz
  have hgzc : g z ≠ center S := fc_sec_ne hr (frt_g_mem hF hg hzI).2
  have hself : SameSector (center S) (extPts S) x0 x0 := by
    rw [frt_sameSector_iff he]
    intro w hw hmem
    obtain ⟨h1, h2⟩ := hmem
    rw [min_self] at h1
    rw [max_self] at h2
    have hwx := fc_theta_inj hC (fc_ext_mem hw).1 (fc_int_mem hx0).1 (le_antisymm h2 h1)
    rw [hwx] at hw
    exact (fc_int_mem hx0).2 (fc_ext_mem hw).2
  -- the sector of `x0` holds exactly `x0` and `z`
  have huniq : ∀ w ∈ intPts S, SameSector (center S) (extPts S) x0 w → w = x0 ∨ w = z := by
    intro w hw hsw
    by_contra hne
    push Not at hne
    have hsub : ({x0, z, w} : Finset P) ⊆
        (intPts S).filter fun y => SameSector (center S) (extPts S) x0 y := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact Finset.mem_filter.2 ⟨hx0, hself⟩
      · exact Finset.mem_filter.2 ⟨hzI, hsecz⟩
      · exact Finset.mem_filter.2 ⟨hw, hsw⟩
    have h3 : ({x0, z, w} : Finset P).card = 3 :=
      Finset.card_eq_three.2 ⟨x0, z, w, hzx.symm, hne.1.symm, hne.2.symm, rfl⟩
    have h4 := Finset.card_le_card hsub
    have h5 := hcount x0 hx0
    omega
  have hsecI := (frt_sameSector_iff he x0 z).1 hsecz
  have hbetween : ∀ w ∈ S, min (cw (center S) e x0) (cw (center S) e z) ≤ cw (center S) e w →
      cw (center S) e w ≤ max (cw (center S) e x0) (cw (center S) e z) → w = x0 ∨ w = z := by
    intro w hw h1 h2
    have hwE : w ∉ extPts S := fun h => hsecI w h ⟨h1, h2⟩
    have hwI : w ∈ intPts S :=
      Finset.mem_filter.2 ⟨hw, fun h => hwE (Finset.mem_filter.2 ⟨hw, h⟩)⟩
    refine huniq w hwI ?_
    rw [frt_sameSector_iff he]
    intro v hv hmem
    obtain ⟨hv1, hv2⟩ := hmem
    exact hsecI v hv ⟨le_trans (le_min (min_le_left _ _) h1) hv1,
      le_trans hv2 (max_le (le_max_left _ _) h2)⟩
  rcases lt_or_gt_of_ne hθne with hlt | hlt
  · -- `θ z < θ x0`
    have hzle : cw (center S) e (g x0) ≤ cw (center S) e z := by
      rcases min_le_iff.1 hz1 with h | h
      · linarith
      · exact h
    have hord := frt_order hS hF hg he hzI hx0 hlt (fun w hw hwp h1 h2 => by
      rcases hbetween w hw (le_trans (min_le_right _ _) h2) (le_trans h1 (le_max_left _ _))
        with h | h
      · exact h
      · exact absurd h hwp)
    have hoffz : ¬ SameRay ℝ (z - center S) (g z - center S) := by
      intro hray
      have := frt_cw_congr (e := e) (frt_arg_of_sameRay hzc hgzc hray)
      linarith
    obtain ⟨y1, hy1, w, hw, hwz, hyw⟩ := H z hzI hoffz
    obtain ⟨hwI, hsecw, hw1, hw2, -⟩ := frt_obs hS hF hg he hzI hy1 hw hwz hyw
    rcases huniq w hwI (frt_sector_trans he hsecz hsecw) with rfl | rfl
    · rcases le_max_iff.1 hw2 with h | h
      · linarith
      · linarith
    · exact hwz rfl
  · -- `θ x0 < θ z`
    have hzle : cw (center S) e z ≤ cw (center S) e (g x0) := by
      rcases le_max_iff.1 hz2 with h | h
      · linarith
      · exact h
    have hord := frt_order hS hF hg he hx0 hzI hlt (fun w hw hwp h1 h2 => by
      rcases hbetween w hw (le_trans (min_le_left _ _) h2) (le_trans h1 (le_max_right _ _))
        with h | h
      · exact absurd h hwp
      · exact h)
    have hoffz : ¬ SameRay ℝ (z - center S) (g z - center S) := by
      intro hray
      have := frt_cw_congr (e := e) (frt_arg_of_sameRay hzc hgzc hray)
      linarith
    obtain ⟨y1, hy1, w, hw, hwz, hyw⟩ := H z hzI hoffz
    obtain ⟨hwI, hsecw, hw1, hw2, -⟩ := frt_obs hS hF hg he hzI hy1 hw hwz hyw
    rcases huniq w hwI (frt_sector_trans he hsecz hsecw) with rfl | rfl
    · rcases min_le_iff.1 hw1 with h | h
      · linarith
      · linarith
    · exact hwz rfl

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
