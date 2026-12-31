module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFbCwLtIff
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFsSeqSurj
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FbSectorTrans
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FinishSamesectorIff

@[expose] public section

/-!
# UCF ASYNC (#6731): shared proofs of `fa_core` and `finish_order_transport`

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform arXiv Lemma 5.3.10 pp. 65–66 | `fot_fa_core` | PROVED |
| Flocchini2017Uniform arXiv Lemma 5.3.10 pp. 65–66 | `fot_finish_order_transport` | PROVED |
| helper (map along successor sequences) | `fot_seq_map`, `fot_corr_eq` | PROVED |
| helper (co-radial points have equal angle) | `fot_cw_eq_of_sameRay` | PROVED |
| Flocchini2017Uniform arXiv Lemma 5.3.10 pp. 65–66 | `fot_finish_sector_segment`, `fot_cw_of_mul` | PROVED |

Proof notes. These are the proofs that `AsyncCircleFinishAngles` / `AsyncCircleFinishTransport`
(`fa_core`, `fb_seq_map`, `fb_corr_eq`, `finish_order_transport`) and `AsyncCirclePhaseFinishGeom`
(`fg_fa_core`, `fg_fb_seq_map`, `fg_fb_corr_eq`, `fg_finish_order_transport`) used to repeat;
each of those names is now a thin application of the theorem here.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

def fot_z (c p : P) : ℂ := ⟨(p - c).ofLp 0, (p - c).ofLp 1⟩

theorem fot_z_self (c : P) : fot_z c c = 0 := by
  apply Complex.ext <;> simp [fot_z]

theorem fot_z_comb (c x d : P) {p q : ℝ} (hpq : p + q = 1) :
    fot_z c (p • x + q • d) = (p : ℂ) * fot_z c x + (q : ℂ) * fot_z c d := by
  apply Complex.ext
  · simp [fot_z]
    linear_combination (c.ofLp 0) * hpq
  · simp [fot_z]
    linear_combination (c.ofLp 1) * hpq

theorem fot_cw_of_mul {c x y : P} {Q : ℂ} (hx : x ≠ c) (hQ : Q ≠ 0)
    (h : fot_z c y = fot_z c x * Q) :
    cw c x y = toIcoMod Real.two_pi_pos 0 (-Complex.arg Q) := by
  have hX : fot_z c x ≠ 0 := ft_cplx_ne hx
  have hA := Complex.arg_mul_coe_angle hX hQ
  rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hA
  obtain ⟨k, hk⟩ := hA
  show toIcoMod Real.two_pi_pos 0 (Complex.arg (fot_z c x) - Complex.arg (fot_z c y)) = _
  rw [h]
  refine (toIcoMod_eq_toIcoMod Real.two_pi_pos).2 ⟨k, ?_⟩
  rw [zsmul_eq_mul]
  linear_combination hk

/-- The core step, with the sector read clockwise from `x` to `d` (shared proof of `fa_core`). -/
theorem fot_fa_core {S : Finset P} (hS : S.Nonempty) (hr : 0 < radius S)
    {e x d : P} (he : e ∈ extPts S) (hx : x ≠ center S) (hd : d ≠ center S)
    (h1 : ∀ z ∈ extPts S, cw (center S) x d < cw (center S) x z) :
    cw (center S) e x ≤ cw (center S) e d ∧
    (∀ y ∈ segment ℝ x d, y ≠ center S ∧
        cw (center S) e y ∈ Set.Icc (cw (center S) e x) (cw (center S) e d)) ∧
    Set.Icc (cw (center S) e x) (cw (center S) e d) ⊆ (cw (center S) e) '' segment ℝ x d := by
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
  have hX : fot_z (center S) x ≠ 0 := ft_cplx_ne hx
  have hD : fot_z (center S) d ≠ 0 := ft_cplx_ne hd
  obtain ⟨ω, hXD⟩ : ∃ ω, fot_z (center S) x * ω = fot_z (center S) d :=
    ⟨(fot_z (center S) x)⁻¹ * fot_z (center S) d, by
      linear_combination fot_z (center S) d * mul_inv_cancel₀ hX⟩
  have hω0 : ω ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hXD
    exact hD hXD.symm
  have hβω := fot_cw_of_mul hx hω0 hXD.symm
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
      Complex.arg ω ≤ Complex.arg ((p : ℂ) + (q : ℂ) * ω) ∧
      ((p : ℂ) + (q : ℂ) * ω) ∈ Complex.slitPlane := by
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
    have hy : fot_z (center S) (p • x + q • d) =
        fot_z (center S) x * ((p : ℂ) + (q : ℂ) * ω) := by
      rw [fot_z_comb _ _ _ hpq, ← hXD]; ring
    have hyc : p • x + q • d ≠ center S := by
      intro h0
      have h1 : fot_z (center S) (p • x + q • d) = 0 := by rw [h0]; exact fot_z_self _
      rw [hy] at h1
      exact mul_ne_zero hX hQ0 h1
    have hcw := fot_cw_of_mul hx hQ0 hy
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
    refine ⟨hyc, hcw, by linarith, Complex.mem_slitPlane_iff.2 ?_⟩
    rcases hQ with h | ⟨-, h'⟩
    · exact Or.inr h.ne
    · exact Or.inl h'
  refine ⟨by linarith, ?_, ?_⟩
  · rintro y ⟨p, q, hp, hq, hpq, rfl⟩
    obtain ⟨hyc, hcw, hle, -⟩ := hmain p q hp hq hpq
    have hle' : cw (center S) x (p • x + q • d) ≤ cw (center S) x d := by
      rw [hcw, hβ]; linarith
    have h3 := hconv _ hle'
    obtain ⟨h4, -⟩ := ucf_cw_mem (center S) x (p • x + q • d)
    exact ⟨hyc, by linarith, by linarith⟩
  · intro t ht
    obtain ⟨ht1, ht2⟩ := ht
    have hcont : ContinuousOn (fun s : ℝ => Complex.arg (((1 - s : ℝ) : ℂ) + (s : ℂ) * ω))
        (Set.Icc 0 1) := by
      intro s hs
      have hmem := (hmain (1 - s) s (by linarith [hs.2]) hs.1 (by ring)).2.2.2
      exact ((Complex.continuousAt_arg hmem).comp
        (f := fun s : ℝ => (((1 - s : ℝ) : ℂ) + (s : ℂ) * ω)) (by fun_prop)).continuousWithinAt
    have hf0 : Complex.arg (((1 - 0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * ω) = 0 := by simp
    have hf1 : Complex.arg (((1 - 1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * ω) = Complex.arg ω := by simp
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont
      (show -(t - cw (center S) e x) ∈
          Set.Icc (Complex.arg (((1 - 1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * ω))
            (Complex.arg (((1 - 0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * ω)) by
        rw [hf1, hf0]; constructor <;> linarith)
    have hfs' : Complex.arg (((1 - s : ℝ) : ℂ) + (s : ℂ) * ω) = -(t - cw (center S) e x) := hfs
    obtain ⟨-, hcw, -, -⟩ := hmain (1 - s) s (by linarith [hs.2]) hs.1 (by ring)
    refine ⟨(1 - s) • x + s • d, ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, rfl⟩, ?_⟩
    have hle' : cw (center S) x ((1 - s) • x + s • d) ≤ cw (center S) x d := by
      rw [hcw, hβ, hfs']; linarith
    rw [hconv _ hle', hcw, hfs']
    ring

/-- Points of a chord inside one occupied sector stay in it, and the chord's angles fill the closed interval between the end angles (shared proof of `finish_sector_segment`). -/
theorem fot_finish_sector_segment {S : Finset P} (hS : S.Nonempty) (hr : 0 < radius S)
    {e x d : P} (he : e ∈ extPts S) (hx : x ≠ center S) (hd : d ≠ center S)
    (hsector : SameSector (center S) (extPts S) x d) :
    (∀ y ∈ segment ℝ x d, y ≠ center S ∧ SameSector (center S) (extPts S) x y) ∧
      (cw (center S) e) '' (segment ℝ x d) =
        Set.Icc (min (cw (center S) e x) (cw (center S) e d))
          (max (cw (center S) e x) (cw (center S) e d)) := by
  have hE := (fsi_sameSector_iff he x d).1 hsector
  have key : (∀ y ∈ segment ℝ x d, y ≠ center S ∧ cw (center S) e y ∈
        Set.Icc (min (cw (center S) e x) (cw (center S) e d))
          (max (cw (center S) e x) (cw (center S) e d))) ∧
      Set.Icc (min (cw (center S) e x) (cw (center S) e d))
          (max (cw (center S) e x) (cw (center S) e d)) ⊆
        (cw (center S) e) '' segment ℝ x d := by
    rcases hsector with h | h
    · obtain ⟨hle, h1, h2⟩ := fot_fa_core hS hr he hx hd h
      rw [min_eq_left hle, max_eq_right hle]
      exact ⟨h1, h2⟩
    · obtain ⟨hle, h1, h2⟩ := fot_fa_core hS hr he hd hx h
      rw [min_eq_right hle, max_eq_left hle, segment_symm]
      exact ⟨h1, h2⟩
  refine ⟨fun y hy => ⟨(key.1 y hy).1, ?_⟩,
    Set.Subset.antisymm (Set.image_subset_iff.2 fun y hy => (key.1 y hy).2) key.2⟩
  rw [fsi_sameSector_iff he]
  intro z hz hzI
  apply hE z hz
  obtain ⟨hy1, hy2⟩ := (key.1 y hy).2
  obtain ⟨hz1, hz2⟩ := hzI
  exact ⟨le_trans (le_min (min_le_left _ _) hy1) hz1,
    le_trans hz2 (max_le (le_max_left _ _) hy2)⟩

/-- Two points other than `c` on the same ray from `c` have the same clockwise angle from `e`. -/
theorem fot_cw_eq_of_sameRay {c e a b : P} (h : SameRay ℝ (a - c) (b - c)) (ha : a ≠ c)
    (hb : b ≠ c) : cw c e a = cw c e b := by
  obtain ⟨r1, r2, h1, h2, hr⟩ := h.exists_pos (sub_ne_zero.2 ha) (sub_ne_zero.2 hb)
  have hc0 : ∀ i, r1 * (a - c).ofLp i = r2 * (b - c).ofLp i := fun i => by
    have := congrArg (fun v : P => v.ofLp i) hr
    simpa using this
  have hz : fot_z c b = ((r1 / r2 : ℝ) : ℂ) * fot_z c a := by
    apply Complex.ext
    · simp only [fot_z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [div_mul_eq_mul_div, eq_div_iff h2.ne']
      linear_combination (-1 : ℝ) * hc0 0
    · simp only [fot_z, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [div_mul_eq_mul_div, eq_div_iff h2.ne']
      linear_combination (-1 : ℝ) * hc0 1
  have harg : argAt c b = argAt c a := by
    show Complex.arg (fot_z c b) = Complex.arg (fot_z c a)
    rw [hz, Complex.arg_real_mul _ (div_pos h1 h2)]
  unfold cw
  rw [harg]

/-- A map commuting with the clockwise successor on `A` commutes with the successor sequences. -/
theorem fot_seq_map {A B : Finset P} {h : P → P} {e : P} (he : e ∈ A)
    (hh : ∀ x ∈ A, h (cwNext A x) = cwNext B (h x)) (i : ℕ) :
    h (cwSeq A e i) = cwSeq B (h e) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [fc_seq_succ, fc_seq_succ, hh _ (fc_seq_mem he i), ih]

/-- Two order isomorphisms onto `B` that agree at one point agree everywhere. -/
theorem fot_corr_eq {A A' B : Finset P} (hC : ¬ IsCoRadial A) {e : P} (he : e ∈ A)
    {g h k : P → P} (hh : IsOrderIso A B h) (hg : IsOrderIso A A' g) (hk : IsOrderIso A' B k)
    (hhe : h e = k (g e)) : ∀ x ∈ A, h x = k (g x) := by
  have hkg : ∀ x ∈ A, k (g (cwNext A x)) = cwNext B (k (g x)) := by
    intro x hx
    rw [hg.2 x hx, hk.2 (g x) (hg.1.mapsTo hx)]
  intro x hx
  obtain ⟨i, rfl⟩ := dup_fs_seq_surj hC he x hx
  have h1 := fot_seq_map (h := h) he hh.2 i
  have h2 := fot_seq_map (h := fun x => k (g x)) he hkg i
  calc h (cwSeq A e i) = cwSeq B (h e) i := h1
    _ = cwSeq B (k (g e)) i := by rw [hhe]
    _ = k (g (cwSeq A e i)) := h2.symm

/-- Transport of Ready, Valid and the finish correspondence along an order-preserving bijection (shared proof of `finish_order_transport`). -/
theorem fot_finish_order_transport {n : ℕ} {W : WalkerRule} {Fs : FinishRule}
    (hR : RulesOk W Fs n) {S T : Finset P} (hcard : S.card = n)
    (hvalid : IsValid S) (hready : IsReady S) {e : P} (he : e ∈ extPts S)
    {g : P → P} (hg : Set.BijOn g (S : Set P) (T : Set P))
    (hext : ∀ x ∈ extPts S, g x = x)
    (hint : ∀ x ∈ intPts S, g x ≠ center S ∧ InSED3 S (g x) ∧
      SameSector (center S) (extPts S) x (g x))
    (horder : ∀ x ∈ S, ∀ y ∈ S,
      cw (center S) e x < cw (center S) e y ↔ cw (center S) e (g x) < cw (center S) e (g y)) :
    center T = center S ∧ radius T = radius S ∧ extPts T = extPts S ∧
      IsValid T ∧ IsReady T ∧ ∀ x ∈ intPts S, g x ∈ intPts T ∧ Fs T (g x) = Fs S x := by
  -- basic facts on `S`
  have hr : 0 < radius S := ft_radius_pos hvalid
  have hSn : S.Nonempty := Finset.card_pos.1 (by have := hvalid.1; omega)
  have hCS : ¬ IsCoRadial S := hvalid.2.1
  have heS : e ∈ S := (fc_ext_mem he).1
  have hcls : ∀ x ∈ S, x ∈ extPts S ∨ x ∈ intPts S := by
    intro x hx
    by_cases h : OnSEC S x
    · exact Or.inl (by simp only [extPts, Finset.mem_filter]; exact ⟨hx, h⟩)
    · exact Or.inr (by simp only [intPts, Finset.mem_filter]; exact ⟨hx, h⟩)
  have hgc : ∀ x ∈ S, g x ≠ center S := by
    intro x hx
    rcases hcls x hx with h | h
    · rw [hext x h]; exact fc_sec_ne hr (fc_ext_mem h).2
    · exact (hint x h).1
  -- the disk of `T`
  have hTimg : T = S.image g := by
    apply Finset.coe_injective
    rw [Finset.coe_image, hg.image_eq]
  have hcardST : T.card = S.card := by
    rw [hTimg, Finset.card_image_of_injOn hg.injOn]
  have hcardT : T.card = n := hcardST.trans hcard
  have hEsubT : extPts S ⊆ T := fun x hx => by
    rw [← hext x hx]; exact hg.mapsTo (fc_ext_mem hx).1
  have hdist : ∀ t ∈ T, dist t (center S) ≤ radius S := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := hg.surjOn ht
    rcases hcls x hx with h | h
    · rw [hext x h]; exact (fc_ext_mem h).2.le
    · have h1 := (hint x h).2.1
      unfold InSED3 at h1
      linarith
  have hTn : T.Nonempty := ⟨e, hEsubT he⟩
  have hcr := isSED_unique (isSED_center hTn) (ft_sed_super hSn hEsubT hdist)
  have hOnT : ∀ t, OnSEC T t ↔ OnSEC S t := fun t => by
    unfold OnSEC; rw [hcr.1, hcr.2]
  have hextT : extPts T = extPts S := by
    ext t
    simp only [extPts, Finset.mem_filter, hOnT]
    constructor
    · rintro ⟨ht, hto⟩
      obtain ⟨x, hx, rfl⟩ := hg.surjOn ht
      rcases hcls x hx with h | h
      · rw [hext x h] at hto ⊢
        exact ⟨(fc_ext_mem h).1, hto⟩
      · exfalso
        have h1 := (hint x h).2.1
        unfold InSED3 at h1
        unfold OnSEC at hto
        linarith
    · rintro ⟨ht, hto⟩
      exact ⟨hEsubT (by simp only [extPts, Finset.mem_filter]; exact ⟨ht, hto⟩), hto⟩
  have hintT : ∀ x ∈ intPts S, g x ∈ intPts T := fun x hx => by
    simp only [intPts, Finset.mem_filter]
    refine ⟨hg.mapsTo (fc_int_mem hx).1, fun ho => ?_⟩
    rw [hOnT] at ho
    have h1 := (hint x hx).2.1
    unfold InSED3 at h1
    unfold OnSEC at ho
    linarith
  have hintTimg : intPts T = (intPts S).image g := by
    ext t
    constructor
    · intro ht
      obtain ⟨htT, hto⟩ := fc_int_mem ht
      obtain ⟨x, hx, rfl⟩ := hg.surjOn htT
      refine Finset.mem_image.2 ⟨x, ?_, rfl⟩
      rcases hcls x hx with h | h
      · exfalso
        rw [hext x h] at hto
        exact hto ((hOnT x).2 (fc_ext_mem h).2)
      · exact h
    · intro ht
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
      exact hintT x hx
  -- `T` is not Co-radial
  have hCT : ¬ IsCoRadial T := by
    rintro ⟨t1, ht1, t2, ht2, hne, hray⟩
    rw [hcr.1] at hray
    obtain ⟨x1, hx1, rfl⟩ := hg.surjOn ht1
    obtain ⟨x2, hx2, rfl⟩ := hg.surjOn ht2
    have heq := fot_cw_eq_of_sameRay (e := e) hray (hgc x1 hx1) (hgc x2 hx2)
    have hx12 : x1 = x2 := by
      apply fc_theta_inj hCS hx1 hx2 (x := e)
      rcases lt_trichotomy (cw (center S) e x1) (cw (center S) e x2) with h | h | h
      · have := (horder x1 hx1 x2 hx2).1 h
        linarith
      · exact h
      · have := (horder x2 hx2 x1 hx1).1 h
        linarith
    exact hne (by rw [hx12])
  -- `T` is not Half-disk
  have hHT : ¬ IsHalfDisk T := by
    rintro ⟨w, hw0, hw⟩
    rw [hcr.1] at hw
    apply hvalid.2.2.1
    refine ⟨w, hw0, fun x hx => ?_⟩
    by_contra hlt
    have hlt' : 0 < cross w (x - center S) := not_le.1 hlt
    have hE : ∀ z ∈ extPts S, cross w (z - center S) ≤ 0 := fun z hz => hw z (hEsubT hz)
    rcases hcls x hx with h | h
    · exact hlt (hE x h)
    · exact dup_fb_side hSn hr hw0 hE (fc_int_ne hSn hCS h) (hint x h).1 hlt'
        (hw (g x) (hg.mapsTo hx)) (hint x h).2.2
  -- `T` is Ready
  have hrT : IsReady T := by
    refine ⟨fun t ht => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := hg.surjOn ht
      rcases hcls x hx with h | h
      · left
        rw [hext x h, hOnT]
        exact (fc_ext_mem h).2
      · right
        have h1 := (hint x h).2.1
        unfold InSED3 at h1 ⊢
        rw [hcr.1, hcr.2]
        exact h1
    · obtain ⟨R, ⟨f, hf, rfl⟩, hR'⟩ := hready.2
      have hinv : ∀ x ∈ S, Function.invFunOn g (S : Set P) (g x) = x :=
        fun x hx => hg.injOn.leftInvOn_invFunOn hx
      refine ⟨(intPts S).image f,
        ⟨fun y => f (Function.invFunOn g (S : Set P) y), ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro y1 hy1 y2 hy2 hy12
        rw [Finset.mem_coe, hintTimg] at hy1 hy2
        obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.1 hy1
        obtain ⟨x2, hx2, rfl⟩ := Finset.mem_image.1 hy2
        simp only [hinv x1 (fc_int_mem hx1).1, hinv x2 (fc_int_mem hx2).1] at hy12
        rw [hf.1 hx1 hx2 hy12]
      · intro y hy
        rw [hintTimg] at hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        simp only [hinv x (fc_int_mem hx).1]
        rw [hOnT, hcr.1, hextT]
        exact ⟨(hf.2 x hx).1, ucf_fb_sector_trans he (hint x hx).2.2 (hf.2 x hx).2⟩
      · rw [hintTimg, Finset.image_image]
        exact Finset.image_congr fun x hx => by
          simp only [Function.comp_apply, hinv x (fc_int_mem hx).1]
      · rw [hextT]
        exact hR'
  have hvT : IsValid T := ⟨by rw [hcardST]; exact hvalid.1, hCT, hHT, Or.inl hrT⟩
  -- `g` preserves the clockwise order
  have hcwlt : ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
      cw (center S) y z < cw (center S) y w ↔
        cw (center S) (g y) (g z) < cw (center S) (g y) (g w) := by
    intro y hy z hz w hw
    rw [dup_fb_cw_lt_iff (e := e) (y := g y) (z := g z) (w := g w),
      dup_fb_cw_lt_iff (e := e) (y := y) (z := z) (w := w), horder z hz y hy, horder w hw y hy,
      horder z hz w hw]
  have hiso : IsOrderIso S T g := by
    refine ⟨hg, fun y hy => ?_⟩
    have hne : (S.erase y).Nonempty :=
      Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hy]; have := hvalid.1; omega)
    obtain ⟨hm, hmin⟩ := fc_next_spec hne
    have hmS := Finset.mem_of_mem_erase hm
    have hmy := Finset.ne_of_mem_erase hm
    refine (fc_next_eq hCT
      (Finset.mem_erase.2 ⟨fun h => hmy (hg.injOn hmS hy h), hg.mapsTo hmS⟩) ?_).symm
    intro z' hz'
    obtain ⟨hz'y, hz'T⟩ := Finset.mem_erase.1 hz'
    obtain ⟨z, hz, rfl⟩ := hg.surjOn hz'T
    have hzy : z ≠ y := fun h => hz'y (by rw [h])
    have h1 := hmin z (Finset.mem_erase.2 ⟨hzy, hz⟩)
    rw [hcr.1]
    exact not_lt.1 fun hlt => not_lt.2 h1 ((hcwlt y hy z hz _ hmS).2 hlt)
  -- the finish correspondences
  have hstable := hR.finish_stable S T hcard hcardT hvalid hready hvT hrT hextT
    ⟨g, hiso, hext, fun x hx => (hint x hx).2.2⟩
  have hcS := (hR.finish_corr S hcard hvalid hready).1.1
  have hcT1 := (hR.finish_corr T hcardT hvT hrT).1.1
  rw [hstable, hextT] at hcT1
  have hcorr := fot_corr_eq hCS heS hcS hiso hcT1 (by simp [hext e he, he])
  refine ⟨hcr.1, hcr.2, hextT, hvT, hrT, fun x hx => ⟨hintT x hx, ?_⟩⟩
  have hxE : x ∉ extPts S := fun h => (fc_int_mem hx).2 (fc_ext_mem h).2
  have hgxE : g x ∉ extPts S := fun h => by
    have h0 := (fc_ext_mem h).2
    have h1 := (hint x hx).2.1
    unfold InSED3 at h1
    unfold OnSEC at h0
    linarith
  have h1 := hcorr x (fc_int_mem hx).1
  simp only [hxE, hgxE, ↓reduceIte] at h1
  exact h1.symm

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
