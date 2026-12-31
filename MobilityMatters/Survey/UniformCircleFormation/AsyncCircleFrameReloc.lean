module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrSedSub
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrCplxNe
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrSedSuper
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrMove
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameClasses
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrDistSq
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the principal relocation exists, is unique and is equivariant

Source: Flocchini2017Uniform.arxiv.pdf, §4.1, p. 23 (principal relocation, just before the
definition of Valid configurations).

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 p. 23, existence of the principal relocation | `fr_principalReloc_exists` | PROVED |
| §4.1 p. 23, uniqueness of the principal relocation | `fr_principalReloc_unique` | PROVED |
| similarity invariance of the definition | `fr_principalRelocation_frame` | PROVED |

Proof notes. For a relocation `R` of a Valid `S`, the set `T = E(S) ∪ R` lies on `SEC(S)` and
contains `E(S)`, so it has the same centre (`fr_center_radius`, which
`AsyncCircleFrameTargets` applies as `ft_center_radius`) and is not co-radial. On a circle,
`θ(u, v) = arccos (cos (cw u v))` (`fr_angle_cw`), and the last entry of `α^(x)` is the angle from
the clockwise predecessor (`fr_midpoint_iff`), so a midpoint has equal clockwise gaps on both sides
(`fr_cos_inj`: the two gaps sum to less than `2π`). Each point off `E(S)` lies in the main sector
started by the unique `a ∈ E(S)` minimising `cw a p` (`fr_IsStart`); a relocation keeps sectors
(`fr_sameSector_start`). Uniqueness (`fr_chain`): walking clockwise from `a ∈ E(S)` through `T`,
all gaps up to the next point of `E(S)` are equal, so the `k` points of `R` in that sector sit at
the clockwise angles `i · gap(a) / (k + 1)`, `1 ≤ i ≤ k`, where `k` is the number of internal points
of `S` in the sector. Existence (`fr_exists_abs`): put the internal point of rank `i` of each sector
at that angle (`fr_map`); its clockwise neighbours in `E(S) ∪ R` are the slots `i ± 1`
(`fr_next`). Frames: relocation maps transport by `fc_reloc_iff`, midpoints by
`alphaSeq_frame`/`betaSeq_frame` (a reflection swaps `α` and `β`). No hypothesis beyond the stated
ones is used; the axioms are the standard three.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-! ## Smallest enclosing disk (`AsyncCircleFrameTargets` applies `fr_center_radius`) -/

/-- Squared distance from `x` to the point `c + t • d` on the line through `c` in direction `d`, expanded as the squared distance from `x` to `c` plus a linear term in `t` and the self-dot product of `d`. -/
theorem fr_dist_sq (x c d : P) (t : ℝ) :
    dist x (c + t • d) ^ 2 = dist x c ^ 2 - 2 * t * dot d (x - c) + t ^ 2 * dot d d := by
  exact ucf_dist_sq_add_smul x c d t

/-- The dot product of a plane vector `d` with itself is nonnegative. -/
theorem fr_dot_self_nonneg (d : P) : 0 ≤ dot d d := by
  unfold dot; nlinarith [mul_self_nonneg (d.ofLp 0), mul_self_nonneg (d.ofLp 1)]

/-- Moving the centre of a smallest enclosing disk towards every point on its circle is
impossible. -/
theorem fr_move {S : Finset P} {c d : P} {r : ℝ} (h : IsSED S c r)
    (hd : ∀ e ∈ S, dist e c = r → 0 < dot d (e - c)) : False := by
  exact ucf_move h hd

/-- A smallest enclosing disk is already the smallest enclosing disk of the points on its circle. -/
theorem fr_sed_sub {S E : Finset P} {c : P} {r : ℝ} (h : IsSED S c r) (hE : E ⊆ S)
    (hEall : ∀ x ∈ S, dist x c = r → x ∈ E) : IsSED E c r :=
  ucf_sed_sub h hE hEall

/-- `E(S)` determines `SED(S)`: any set between `E(S)` and `SED(S)` has the same disk. -/
theorem fr_sed_super {S T : Finset P} (hS : S.Nonempty) (hE : extPts S ⊆ T)
    (hT : ∀ t ∈ T, dist t (center S) ≤ radius S) : IsSED T (center S) (radius S) :=
  ucf_sed_super (isSED_center hS) hE hT

/-- If `S` is nonempty, `T` contains all extreme points `extPts S`, and every point of `T` lies on the smallest enclosing circle of `S` (`OnSEC S`), then `T` has the same centre and radius as `S`. -/
theorem fr_center_radius {S T : Finset P} (hS : S.Nonempty) (hE : extPts S ⊆ T)
    (hT : ∀ t ∈ T, OnSEC S t) : center T = center S ∧ radius T = radius S := by
  have hTn : T.Nonempty := by
    obtain ⟨c, ρ, hc⟩ := exists_isSED (S := T) (by
      by_contra hTe
      rw [Finset.not_nonempty_iff_eq_empty] at hTe
      subst hTe
      have h := fr_sed_super hS hE (fun t ht => by simp at ht)
      have := h.2 (center S) (radius S - 1) (by simp)
      linarith)
    by_contra hTe
    rw [Finset.not_nonempty_iff_eq_empty] at hTe
    subst hTe
    have := hc.2 c (ρ - 1) (by simp)
    linarith
  exact isSED_unique (isSED_center hTn) (fr_sed_super hS hE fun t ht => (hT t ht).le)

/-- A valid set `S` has positive smallest-enclosing-disk radius. -/
theorem fr_radius_pos {S : Finset P} (hS : IsValid S) : 0 < radius S := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (show 1 < S.card by have := hS.1; omega)
  exact radius_pos hx hy hxy

/-- Thin application of `ucf_cplx_ne` (`Shared/FrCplxNe`). -/
theorem fr_cplx_ne {c p : P} (hp : p ≠ c) : (⟨(p - c).ofLp 0, (p - c).ofLp 1⟩ : ℂ) ≠ 0 :=
  ucf_cplx_ne hp


/-! ## Clockwise angle arithmetic -/

/-- Splitting a clockwise angle around `c` at an intermediate point: if `x` is no farther clockwise from `a` than `y`, then `cw c x y` is the difference of the angles from `a`; if `y` is strictly before `x`, the difference is wrapped by adding `2 * Real.pi`. -/
theorem fr_cw_split (c a x y : P) :
    (cw c a x ≤ cw c a y → cw c x y = cw c a y - cw c a x) ∧
      (cw c a y < cw c a x → cw c x y = cw c a y - cw c a x + 2 * Real.pi) := by
  obtain ⟨a1, a2⟩ := fc_cw_mem c a x
  obtain ⟨b1, b2⟩ := fc_cw_mem c a y
  rw [fc_cw_trans c a x y]
  exact ⟨fun h => fc_tm_nonneg (by linarith) (by linarith),
    fun h => fc_tm_neg (by linarith) (by linarith)⟩

/-- Clockwise angles around `c` add when the total is less than `2 * Real.pi`: the angle from `a` to `y` equals the angle from `a` to `x` plus that from `x` to `y`. -/
theorem fr_cw_add {c a x y : P} (h : cw c a x + cw c x y < 2 * Real.pi) :
    cw c a y = cw c a x + cw c x y := by
  rcases le_or_gt (cw c a x) (cw c a y) with h1 | h1
  · rw [(fr_cw_split c a x y).1 h1]; ring
  · rw [(fr_cw_split c a x y).2 h1] at h
    linarith [(fc_cw_mem c a y).1]

/-- If `x` and `y` have the same argument around `c`, the clockwise angle from `x` to `y` around `c` is zero. -/
theorem fr_cw_zero {c x y : P} (h : argAt c x = argAt c y) : cw c x y = 0 := by
  unfold cw; rw [h, sub_self]; exact fc_tm_zero

/-- If `x` and `y` have distinct arguments around `c`, the clockwise angles from `x` to `y` and from `y` to `x` around `c` sum to `2 * Real.pi`. -/
theorem fr_cw_anti {c x y : P} (h : argAt c x ≠ argAt c y) :
    cw c x y + cw c y x = 2 * Real.pi := by
  have h0 : cw c x y ≠ 0 := fun h' => h (fc_cw_eq_zero h')
  obtain ⟨a1, a2⟩ := fc_cw_mem c x y
  have hpos : 0 < cw c x y := lt_of_le_of_ne a1 (Ne.symm h0)
  have := (fr_cw_split c x y x).2 (by rw [fc_cw_self]; exact hpos)
  rw [fc_cw_self] at this
  linarith

/-- A clockwise angle around `c` ending at `p` determines its starting point's argument: equal angles from `a` and `b` to `p` give `argAt c a = argAt c b`. -/
theorem fr_cw_left {c a b p : P} (h : cw c a p = cw c b p) : argAt c a = argAt c b := by
  apply fc_cw_eq_zero
  have := fc_tm_sub (argAt c a - argAt c p) (argAt c b - argAt c p)
  unfold cw at h ⊢
  rw [h, sub_self, fc_tm_zero] at this
  rw [show argAt c a - argAt c b = (argAt c a - argAt c p) - (argAt c b - argAt c p) by ring]
  exact this.symm

/-- A clockwise angle around `c` starting at `a` determines its endpoint's argument: equal angles from `a` to `p` and to `q` give `argAt c p = argAt c q`. -/
theorem fr_cw_right {c a p q : P} (h : cw c a p = cw c a q) : argAt c p = argAt c q := by
  apply fc_cw_eq_zero
  rw [fc_cw_trans c a p q, ← h, sub_self, fc_tm_zero]

/-- Two points `p` and `q` at the same distance `ρ` from `c` with the same argument around `c` coincide. -/
theorem fr_circ_eq {c p q : P} {ρ : ℝ} (hp : dist p c = ρ) (hq : dist q c = ρ)
    (h : argAt c p = argAt c q) : p = q := by
  have hr := fc_sameRay_of_arg h
  have := hr.eq_of_norm_eq (by rw [← dist_eq_norm, ← dist_eq_norm, hp, hq])
  exact sub_left_inj.1 this

/-! ## Angles from clockwise angles -/

/-- The Euclidean norm of a plane vector `w` equals the complex norm of the complex number formed from its two coordinates. -/
theorem fr_norm_eq (w : P) : ‖w‖ = ‖(⟨w.ofLp 0, w.ofLp 1⟩ : ℂ)‖ := by
  rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

/-- The Euclidean angle `u c v` at `c` is `arccos (cos (cw c u v))`. The hypotheses `u ≠ c` and `v ≠ c` keep the arguments `argAt c u` and `argAt c v` defined (the corresponding complex numbers are nonzero); `cw c u v` is the clockwise angle from `u` to `v` around `c`, taken in `[0, 2 * Real.pi)`. -/
theorem fr_angle_cw {c u v : P} (hu : u ≠ c) (hv : v ≠ c) :
    EuclideanGeometry.angle u c v = Real.arccos (Real.cos (cw c u v)) := by
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  congr 1
  have hzu0 := fr_cplx_ne hu
  have hzv0 := fr_cplx_ne hv
  have hs : Real.cos (cw c u v) = Real.cos (argAt c u - argAt c v) := by
    unfold cw
    rw [toIcoMod, zsmul_eq_mul]
    exact Real.cos_sub_int_mul_two_pi _ _
  rw [hs, Real.cos_sub]
  unfold argAt
  rw [Complex.sin_arg, Complex.sin_arg, Complex.cos_arg hzu0, Complex.cos_arg hzv0]
  rw [vsub_eq_sub, vsub_eq_sub, inner_eq_dot, fr_norm_eq (u - c), fr_norm_eq (v - c)]
  have hne : 0 < ‖(⟨(u - c).ofLp 0, (u - c).ofLp 1⟩ : ℂ)‖ := norm_pos_iff.2 hzu0
  have hnp : 0 < ‖(⟨(v - c).ofLp 0, (v - c).ofLp 1⟩ : ℂ)‖ := norm_pos_iff.2 hzv0
  field_simp
  simp only [dot]

/-- Cosine is injective on nonnegative angles whose sum is less than `2 * Real.pi`: if `0 ≤ d₁`, `0 ≤ d₂`, `d₁ + d₂ < 2 * Real.pi` and `Real.cos d₁ = Real.cos d₂`, then `d₁ = d₂`. The sum bound rules out the `2 * Real.pi` periodicity ambiguity in `Real.cos_eq_cos_iff`. -/
theorem fr_cos_inj {d₁ d₂ : ℝ} (h1 : 0 ≤ d₁) (h2 : 0 ≤ d₂) (hs : d₁ + d₂ < 2 * Real.pi)
    (h : Real.cos d₁ = Real.cos d₂) : d₁ = d₂ := by
  have hp := Real.pi_pos
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 h
  · have k1 : (k : ℝ) * Real.pi < 1 * Real.pi := by linarith
    have k2 : (-1 : ℝ) * Real.pi < k * Real.pi := by linarith
    have k1' := lt_of_mul_lt_mul_right k1 hp.le
    have k2' := lt_of_mul_lt_mul_right k2 hp.le
    have : k = 0 := by
      have a1 : k < 1 := by exact_mod_cast k1'
      have a2 : -1 < k := by exact_mod_cast k2'
      omega
    subst this
    simp at hk
    linarith
  · have k1 : (k : ℝ) * Real.pi < 1 * Real.pi := by linarith
    have k2 : (-1 : ℝ) * Real.pi < k * Real.pi := by linarith
    have k1' := lt_of_mul_lt_mul_right k1 hp.le
    have k2' := lt_of_mul_lt_mul_right k2 hp.le
    have : k = 0 := by
      have a1 : k < 1 := by exact_mod_cast k1'
      have a2 : -1 < k := by exact_mod_cast k2'
      omega
    subst this
    simp at hk
    linarith

/-! ## Points on a circle at a prescribed clockwise angle -/

/-- The point of the circle of centre `c` and radius `ρ` with argument `φ`. -/
noncomputable def fr_pt (c : P) (ρ φ : ℝ) : P :=
  c + WithLp.toLp 2 ![ρ * Real.cos φ, ρ * Real.sin φ]

/-- The point `fr_pt c ρ φ` — the point of the circle of centre `c` and radius `ρ` at argument `φ`, namely `c + ρ • (cos φ, sin φ)` — is at distance `ρ` from `c`. The hypothesis `0 ≤ ρ` is needed for `Real.sqrt_sq`; the argument `φ` does not affect the distance. -/
theorem fr_pt_dist (c : P) {ρ : ℝ} (hρ : 0 ≤ ρ) (φ : ℝ) : dist (fr_pt c ρ φ) c = ρ := by
  rw [dist_eq_norm, fr_pt, add_sub_cancel_left, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  simp
  rw [show (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2 = ρ ^ 2 by
    nlinarith [Real.sin_sq_add_cos_sq φ]]
  exact Real.sqrt_sq hρ

/-- For `ρ > 0`, the point `fr_pt c ρ φ` is distinct from `c`, so its argument `argAt c (fr_pt c ρ φ)` is defined and equals `φ` up to an integer multiple of `2 * Real.pi`: there exists `k : ℤ` with `argAt c (fr_pt c ρ φ) = φ - k • (2 * Real.pi)`. The strict positivity is what makes the complex number behind `argAt` nonzero. -/
theorem fr_pt_arg (c : P) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) :
    ∃ k : ℤ, argAt c (fr_pt c ρ φ) = φ - k • (2 * Real.pi) := by
  have hz : (⟨(fr_pt c ρ φ - c).ofLp 0, (fr_pt c ρ φ - c).ofLp 1⟩ : ℂ) =
      (ρ : ℂ) * Complex.exp (φ * Complex.I) := by
    apply Complex.ext <;>
      simp [fr_pt, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  refine ⟨toIocDiv Real.two_pi_pos (-Real.pi) φ, ?_⟩
  unfold argAt
  rw [hz, Complex.arg_real_mul _ hρ, Complex.arg_exp_mul_I, ← self_sub_toIocDiv_zsmul]

/-- For `ρ > 0`, the clockwise angle from `x` to the circle point `fr_pt c ρ φ` is the difference `argAt c x - φ`, reduced modulo `2 * Real.pi` into `[0, 2 * Real.pi)` by `toIcoMod Real.two_pi_pos 0`. Positivity gives `argAt` of `fr_pt c ρ φ` modulo `2 * Real.pi` (via `fr_pt_arg`), so the reduction removes the integer multiple of `2 * Real.pi`. -/
theorem fr_cw_pt_right (c x : P) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) :
    cw c x (fr_pt c ρ φ) = toIcoMod Real.two_pi_pos 0 (argAt c x - φ) := by
  obtain ⟨k, hk⟩ := fr_pt_arg c hρ φ
  unfold cw
  rw [hk, show argAt c x - (φ - k • (2 * Real.pi)) = (argAt c x - φ) + k • (2 * Real.pi) by ring,
    toIcoMod_add_zsmul]

/-! ## Midpoints -/

/-- For a nonempty list `l` of reals, the default head `l.headI` is the first element `l[0]`. Nonemptiness (`0 < l.length`) is what makes `l[0]` defined; on the empty list `headI` would be `0` by default. -/
theorem fr_headI_eq (l : List ℝ) (h : 0 < l.length) : l.headI = l[0] := by
  cases l with
  | nil => simp at h
  | cons a l => rfl

/-- Let `T` be not co-radial, with `x, y ∈ T` and `y` the clockwise predecessor of `x` (`cwNext T y = x`). Then `x` is a midpoint in `T` (`IsMidpointIn T x`, i.e. the first entries of `α^(x)` and `β^(x)` agree) if and only if the clockwise gap from `x` to its clockwise successor `cwNext T x` equals the gap from `y` to `x`, both measured by `theta T _ _` (the Euclidean angle at `center T`). -/
theorem fr_midpoint_iff {T : Finset P} (hC : ¬ IsCoRadial T) {x y : P} (hx : x ∈ T) (hy : y ∈ T)
    (hyx : cwNext T y = x) :
    IsMidpointIn T x ↔ theta T x (cwNext T x) = theta T y x := by
  have hn : 0 < T.card := Finset.card_pos.2 ⟨x, hx⟩
  have hprev : cwSeq T x (T.card - 1) = y := by
    have h1 : cwSeq T y (T.card - 1 + 1) = cwSeq T x (T.card - 1) := by
      unfold cwSeq; rw [Function.iterate_succ_apply, hyx]
    rw [← h1, Nat.sub_add_cancel hn, fc_seq_card hC hy]
  have hlast : cwSeq T x (T.card - 1 + 1) = x := by
    rw [Nat.sub_add_cancel hn, fc_seq_card hC hx]
  have hl : 0 < (alphaSeq T x).length := by simp [alphaSeq, hn]
  unfold IsMidpointIn betaSeq
  rw [fr_headI_eq _ hl, fr_headI_eq _ (by simpa using hl)]
  simp only [alphaSeq, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
  simp only [Nat.sub_zero, hprev, hlast]
  rfl

/-! ## Main sectors of `E` -/

/-- `a ∈ E` starts the main sector of `E` containing the direction of `p`. -/
def fr_IsStart (c : P) (E : Finset P) (a p : P) : Prop := a ∈ E ∧ ∀ e ∈ E, cw c a p ≤ cw c e p

/-- The clockwise angle from `a` to the next point of `E`. -/
noncomputable def fr_gap (c : P) (E : Finset P) (a : P) : ℝ :=
  if h : (E.erase a).Nonempty then (E.erase a).inf' h (cw c a) else 2 * Real.pi

/-- If every point of `E` lies at distance `ρ` from `c`, `a ∈ E`, and `E.erase a` is nonempty, then `fr_gap c E a` — the minimum of the clockwise angles `cw c a e` over `e ∈ E \ {a}` — is positive and less than `2 * Real.pi`, is attained at some `b ∈ E.erase a`, and is a lower bound for every such `cw c a e`. Positivity uses that distinct points of the same circle have distinct arguments (via `fr_circ_eq`). -/
theorem fr_gap_spec {c : P} {E : Finset P} {ρ : ℝ} (hE : ∀ e ∈ E, dist e c = ρ) {a : P}
    (ha : a ∈ E) (h2 : (E.erase a).Nonempty) :
    0 < fr_gap c E a ∧ fr_gap c E a < 2 * Real.pi ∧
      (∃ b ∈ E.erase a, cw c a b = fr_gap c E a) ∧ ∀ e ∈ E.erase a, fr_gap c E a ≤ cw c a e := by
  have hg : fr_gap c E a = (E.erase a).inf' h2 (cw c a) := by unfold fr_gap; rw [dite_eq_left h2]
  obtain ⟨b, hb, hbe⟩ := Finset.exists_mem_eq_inf' h2 (cw c a)
  rw [hg]
  refine ⟨?_, ?_, ⟨b, hb, hbe.symm⟩, fun e he => Finset.inf'_le _ he⟩
  · rw [hbe]
    obtain ⟨hba, hbE⟩ := Finset.mem_erase.1 hb
    rcases lt_or_eq_of_le (fc_cw_mem c a b).1 with h | h
    · exact h
    · exact absurd (fr_circ_eq (hE b hbE) (hE a ha) (fc_cw_eq_zero h.symm).symm) hba
  · rw [hbe]; exact (fc_cw_mem c a b).2

/-- If every point of `E` lies at distance `ρ` from `c`, `a ∈ E`, and `E.erase a` is nonempty, then `a` starts the main sector containing `p` (`fr_IsStart c E a p`: `a ∈ E` and `cw c a p ≤ cw c e p` for all `e ∈ E`) if and only if `p` lies strictly before the next point of `E` clockwise from `a`, i.e. `cw c a p < fr_gap c E a`. -/
theorem fr_isStart_iff {c : P} {E : Finset P} {ρ : ℝ} (hE : ∀ e ∈ E, dist e c = ρ) {a : P}
    (ha : a ∈ E) (h2 : (E.erase a).Nonempty) (p : P) :
    fr_IsStart c E a p ↔ cw c a p < fr_gap c E a := by
  obtain ⟨g0, g1, ⟨b, hb, hbg⟩, hmin⟩ := fr_gap_spec hE ha h2
  constructor
  · rintro ⟨-, h⟩
    by_contra hlt
    have h3 := (fr_cw_split c a b p).1 (by rw [hbg]; exact not_lt.1 hlt)
    have h4 := h b (Finset.mem_of_mem_erase hb)
    linarith
  · intro hp
    refine ⟨ha, fun e he => ?_⟩
    by_cases hea : e = a
    · rw [hea]
    · have h1 := hmin e (Finset.mem_erase.2 ⟨hea, he⟩)
      have := (fr_cw_split c a e p).2 (by linarith)
      linarith [(fc_cw_mem c a e).2]

/-- If every point of `E` lies at distance `ρ` from `c`, the main-sector start of `p` is unique: any two `a, a'` with `fr_IsStart c E a p` and `fr_IsStart c E a' p` are equal. Both minimise `cw · p`, so they have the same argument around `c` (via `fr_cw_left`), and being at the same distance `ρ` from `c` they coincide (via `fr_circ_eq`). -/
theorem fr_start_unique {c : P} {E : Finset P} {ρ : ℝ} (hE : ∀ e ∈ E, dist e c = ρ)
    {a a' p : P} (h : fr_IsStart c E a p) (h' : fr_IsStart c E a' p) : a = a' :=
  fr_circ_eq (hE a h.1) (hE a' h'.1) (fr_cw_left (le_antisymm (h.2 a' h'.1) (h'.2 a h.1)))

/-- For a nonempty `E` and any point `p`, there is a main-sector start: some `a ∈ E` minimising the clockwise angle `cw c · p` over `E`. No hypothesis that the points of `E` lie on a common circle is needed; existence is just `Finset.exists_min_image`. -/
theorem fr_start_exists {c : P} {E : Finset P} (hE : E.Nonempty) (p : P) :
    ∃ a, fr_IsStart c E a p := by
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image E (fun e => cw c e p) hE
  exact ⟨a, ha, hmin⟩

/-- If every point of `E` lies at distance `ρ` from `c`, `a ∈ E`, `E.erase a` is nonempty, `argAt c a ≠ argAt c z`, and `w` lies strictly before every point of `E` clockwise from `z` (`cw c z w < cw c z e` for all `e ∈ E`), then `z` and `w` are on the same side of the sector boundary from `a`: `cw c a z < fr_gap c E a` if and only if `cw c a w < fr_gap c E a`. The argument hypothesis keeps `z` off the ray of `a`, so the clockwise angles from `z` are nondegenerate. -/
theorem fr_sector_iff {c : P} {E : Finset P} {ρ : ℝ} (hE : ∀ e ∈ E, dist e c = ρ) {a : P}
    (ha : a ∈ E) (h2 : (E.erase a).Nonempty) {z w : P} (hz : argAt c a ≠ argAt c z)
    (h : ∀ e ∈ E, cw c z w < cw c z e) :
    cw c a z < fr_gap c E a ↔ cw c a w < fr_gap c E a := by
  obtain ⟨g0, g1, ⟨b, hb, hbg⟩, hmin⟩ := fr_gap_spec hE ha h2
  have hanti := fr_cw_anti hz
  have hza := h a ha
  have hadd := fr_cw_add (c := c) (a := a) (x := z) (y := w) (by linarith)
  constructor
  · intro hz'
    have hzb := h b (Finset.mem_of_mem_erase hb)
    have := (fr_cw_split c a z b).1 (by linarith)
    linarith
  · intro hw'
    by_contra hz'
    have := fc_cw_mem c z w
    linarith [not_lt.1 hz']

/-- If every point of `E` lies at distance `ρ` from `c`, every `a ∈ E` has another point of `E` (`(E.erase a).Nonempty`), and neither `z` nor `w` shares its argument around `c` with any point of `E`, and `z` and `w` lie in the same main sector (hypothesis `h : SameSector c E z w`: one is strictly before every point of `E` clockwise from the other), then `a` starts the main sector of `E` containing `z` (`fr_IsStart c E a z`) if and only if `a` starts the main sector containing `w` (`fr_IsStart c E a w`); for `a ∉ E` both sides are false. -/
theorem fr_sameSector_start {c : P} {E : Finset P} {ρ : ℝ} (hE : ∀ e ∈ E, dist e c = ρ)
    (h2 : ∀ a ∈ E, (E.erase a).Nonempty) {z w : P} (hz : ∀ e ∈ E, argAt c e ≠ argAt c z)
    (hw : ∀ e ∈ E, argAt c e ≠ argAt c w) (h : SameSector c E z w) (a : P) :
    fr_IsStart c E a z ↔ fr_IsStart c E a w := by
  by_cases ha : a ∈ E
  · rw [fr_isStart_iff hE ha (h2 a ha), fr_isStart_iff hE ha (h2 a ha)]
    rcases h with h | h
    · exact fr_sector_iff hE ha (h2 a ha) (hz a ha) h
    · exact (fr_sector_iff hE ha (h2 a ha) (hw a ha) h).symm
  · exact ⟨fun h' => absurd h'.1 ha, fun h' => absurd h'.1 ha⟩

/-- If every point of `E` lies at distance `ρ` from `c`, `a ∈ E`, and `E.erase a` is nonempty, then a point `y` that lies clockwise from `a` at least as far as `x` (`cw c a x ≤ cw c a y`) and strictly before the next point of `E` after `a` (`cw c a y < fr_gap c E a`) is strictly before every point of `E` clockwise from `x`, provided `x` does not share its argument around `c` with `a` (`argAt c a ≠ argAt c x`). This is the first disjunct of `SameSector c E x y`. -/
theorem fr_sameSector_of {c : P} {E : Finset P} {ρ : ℝ} (hE : ∀ e ∈ E, dist e c = ρ) {a : P}
    (ha : a ∈ E) (h2 : (E.erase a).Nonempty) {x y : P} (hx : argAt c a ≠ argAt c x)
    (hxy : cw c a x ≤ cw c a y) (hy : cw c a y < fr_gap c E a) :
    ∀ e ∈ E, cw c x y < cw c x e := by
  obtain ⟨g0, g1, -, hmin⟩ := fr_gap_spec hE ha h2
  have hs := (fr_cw_split c a x y).1 hxy
  intro e he
  by_cases hea : e = a
  · rw [hea]
    have := fr_cw_anti hx
    linarith [(fc_cw_mem c a y).2]
  · have h1 := hmin e (Finset.mem_erase.2 ⟨hea, he⟩)
    have := (fr_cw_split c a x e).1 (by linarith)
    linarith

/-- The second point of a same-sector pair is never in `E`: if `SameSector c E z w`, then `w ∉ E`. In either disjunct of `SameSector`, `w` would have to lie strictly before itself clockwise from `z` or from `w`, which is impossible. -/
theorem fr_sameSector_ne {c : P} {E : Finset P} {z w : P} (h : SameSector c E z w) : w ∉ E := by
  intro hw
  rcases h with h | h
  · exact lt_irrefl _ (h w hw)
  · have := h w hw
    rw [fc_cw_self] at this
    linarith [(fc_cw_mem c w z).1]

/-- A set `T` whose points all lie at the same distance `ρ` from `center T` is not co-radial (`¬ IsCoRadial T`): two distinct points of `T` on the same ray from the centre would have to coincide, since they are at the same distance `ρ` from it. -/
theorem fr_noCoRad {T : Finset P} {c : P} {ρ : ℝ} (hcT : center T = c)
    (hT : ∀ t ∈ T, dist t c = ρ) : ¬ IsCoRadial T := by
  rintro ⟨x, hx, y, hy, hxy, hray⟩
  rw [hcT] at hray
  exact hxy (sub_left_inj.1 (hray.eq_of_norm_eq
    (by rw [← dist_eq_norm, ← dist_eq_norm, hT x hx, hT y hy])))

/-! ## Uniqueness: midpoint equations force equal gaps in each sector -/

open Classical in
/-- Let `T` be a set on the circle of centre `c` and radius `ρ > 0` (`center T = c` and every `t ∈ T` at distance `ρ` from `c`), not co-radial, with `E ⊆ T` and every `a ∈ E` having another point of `E`, and assume every point of `T` outside `E` is a midpoint in `T` (`IsMidpointIn T x`). Then for `a ∈ E` there is `K ≥ 1` — the clockwise index of the next point of `E` after `a` — such that the points of `T \ E` in the main sector started by `a` are exactly `K - 1` in number, each at clockwise angle `i * (fr_gap c E a / K)` from `a` for some `1 ≤ i < K`, and every such `i` occurs for some point of `T \ E` in the sector. -/
theorem fr_chain {T E : Finset P} {c : P} {ρ : ℝ} (hρ : 0 < ρ) (hcT : center T = c)
    (hT : ∀ t ∈ T, dist t c = ρ) (hET : E ⊆ T) (hC : ¬ IsCoRadial T)
    (h2 : ∀ a ∈ E, (E.erase a).Nonempty)
    (hmid : ∀ x ∈ T, x ∉ E → IsMidpointIn T x) {a : P} (ha : a ∈ E) :
    ∃ K : ℕ, 1 ≤ K ∧
      (T.filter fun p => p ∉ E ∧ fr_IsStart c E a p).card = K - 1 ∧
      (∀ p ∈ T, p ∉ E → fr_IsStart c E a p →
        ∃ i : ℕ, 1 ≤ i ∧ i < K ∧ cw c a p = i * (fr_gap c E a / K)) ∧
      (∀ i : ℕ, 1 ≤ i → i < K → ∃ p ∈ T, p ∉ E ∧ cw c a p = i * (fr_gap c E a / K)) := by
  classical
  have hE : ∀ e ∈ E, dist e c = ρ := fun e he => hT e (hET he)
  have haT : a ∈ T := hET ha
  have hsT : ∀ j, cwSeq T a j ∈ T := fun j => fc_seq_mem haT j
  have hsucc : ∀ j, cwSeq T a (j + 1) = cwNext T (cwSeq T a j) := fun j => fc_seq_succ T a j
  have hrank : ∀ j, j < T.card →
      (T.filter fun z => cw c a z < cw c a (cwSeq T a j)).card = j := by
    intro j hj
    have := fc_seq_rank hC haT j hj
    rw [hcT] at this
    exact this
  have hrk_lt : ∀ u v, u ∈ T → cw c a u < cw c a v →
      (T.filter fun z => cw c a z < cw c a u).card <
        (T.filter fun z => cw c a z < cw c a v).card := by
    intro u v hu huv
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨u, Finset.mem_filter.2 ⟨hu, huv⟩, fun h => lt_irrefl _ (Finset.mem_filter.1 h).2⟩
    · intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, lt_trans hz.2 huv⟩
  have hmono : ∀ i j, i < j → j < T.card → cw c a (cwSeq T a i) < cw c a (cwSeq T a j) := by
    intro i j hij hj
    by_contra hle
    rcases lt_or_eq_of_le (not_lt.1 hle) with h | h
    · have := hrk_lt _ _ (hsT j) h
      rw [hrank j hj, hrank i (by omega)] at this
      omega
    · have := hrank j hj
      rw [h, hrank i (by omega)] at this
      omega
  have hinj : ∀ z ∈ T, ∀ z' ∈ T, cw c a z = cw c a z' → z = z' := by
    intro z hz z' hz' h
    apply fc_theta_inj hC hz hz'
    rw [hcT]; exact h
  have hsurj : ∀ z ∈ T, ∃ j, j < T.card ∧ cwSeq T a j = z := by
    intro z hz
    have hlt : (T.filter fun w => cw c a w < cw c a z).card < T.card :=
      Finset.card_lt_card (Finset.filter_ssubset.2 ⟨z, hz, lt_irrefl _⟩)
    refine ⟨_, hlt, ?_⟩
    have hr := hrank _ hlt
    rcases lt_trichotomy (cw c a (cwSeq T a (T.filter fun w => cw c a w < cw c a z).card))
      (cw c a z) with h | h | h
    · have := hrk_lt _ _ (hsT _) h; omega
    · exact hinj _ (hsT _) _ hz h
    · have := hrk_lt _ _ hz h; omega
  have hgapj : ∀ j, j + 1 < T.card →
      cw c (cwSeq T a j) (cwSeq T a (j + 1)) = cw c a (cwSeq T a (j + 1)) - cw c a (cwSeq T a j) :=
    fun j hj => (fr_cw_split c a _ _).1 (hmono j (j + 1) (by omega) hj).le
  have hne : ∀ t ∈ T, t ≠ c := by
    intro t ht h; have := hT t ht; rw [h, dist_self] at this; linarith
  have htheta : ∀ u ∈ T, ∀ v ∈ T, theta T u v = Real.arccos (Real.cos (cw c u v)) := by
    intro u hu v hv
    unfold theta; rw [hcT]; exact fr_angle_cw (hne u hu) (hne v hv)
  have hmidgap : ∀ j, 1 ≤ j → j + 1 < T.card → cwSeq T a j ∉ E →
      cw c (cwSeq T a j) (cwSeq T a (j + 1)) = cw c (cwSeq T a (j - 1)) (cwSeq T a j) := by
    intro j hj1 hjn hjE
    have hj' : j - 1 + 1 = j := by omega
    have hprev : cwNext T (cwSeq T a (j - 1)) = cwSeq T a j := by rw [← hsucc, hj']
    have hm := (fr_midpoint_iff hC (hsT j) (hsT (j - 1)) hprev).1 (hmid _ (hsT j) hjE)
    rw [← hsucc, htheta _ (hsT j) _ (hsT _), htheta _ (hsT _) _ (hsT j)] at hm
    have hcos := (Real.arccos_inj (Real.neg_one_le_cos _) (Real.cos_le_one _)
      (Real.neg_one_le_cos _) (Real.cos_le_one _)).1 hm
    have g1 := hgapj j hjn
    have g0 := hgapj (j - 1) (by omega)
    rw [hj'] at g0
    have m1 := hmono (j - 1) j (by omega) (by omega)
    have m2 := hmono j (j + 1) (by omega) hjn
    have p0 := (fc_cw_mem c a (cwSeq T a (j - 1))).1
    have p1 := (fc_cw_mem c a (cwSeq T a (j + 1))).2
    exact fr_cos_inj (by linarith) (by linarith) (by linarith) hcos
  obtain ⟨b, hb⟩ := h2 a ha
  obtain ⟨jb, hjb, hsjb⟩ := hsurj b (hET (Finset.mem_of_mem_erase hb))
  have hjb0 : jb ≠ 0 := by
    rintro rfl; exact Finset.ne_of_mem_erase hb hsjb.symm
  have hex : ∃ j, 1 ≤ j ∧ j < T.card ∧ cwSeq T a j ∈ E :=
    ⟨jb, by omega, hjb, hsjb ▸ Finset.mem_of_mem_erase hb⟩
  obtain ⟨hK1, hKn, hKE⟩ := Nat.find_spec hex
  have hKmin : ∀ j, 1 ≤ j → j < Nat.find hex → cwSeq T a j ∉ E := by
    intro j hj1 hjK hjE
    exact Nat.find_min hex hjK ⟨hj1, by omega, hjE⟩
  set K := Nat.find hex with hKdef
  have hgapc : ∀ j, j < K → cw c (cwSeq T a j) (cwSeq T a (j + 1)) = cw c a (cwSeq T a 1) := by
    intro j hj
    induction j with
    | zero =>
      rw [hgapj 0 (by omega)]
      show cw c a (cwSeq T a 1) - cw c a a = _
      rw [fc_cw_self, sub_zero]
    | succ j ih =>
      rw [hmidgap (j + 1) (by omega) (by omega) (hKmin _ (by omega) hj)]
      simpa using ih (by omega)
  have hpos : ∀ j, j ≤ K → cw c a (cwSeq T a j) = j * cw c a (cwSeq T a 1) := by
    intro j hj
    induction j with
    | zero => show cw c a a = _; rw [fc_cw_self]; simp
    | succ j ih =>
      have := hgapj j (by omega)
      rw [hgapc j (by omega), ih (by omega)] at this
      push_cast; linarith
  obtain ⟨g0, g1, ⟨b', hb', hb'g⟩, hgmin⟩ := fr_gap_spec hE ha (h2 a ha)
  have hsKa : cwSeq T a K ≠ a := by
    intro h
    have := hmono 0 K (by omega) hKn
    rw [h] at this
    exact lt_irrefl _ this
  have hGK : fr_gap c E a = cw c a (cwSeq T a K) := by
    apply le_antisymm (hgmin _ (Finset.mem_erase.2 ⟨hsKa, hKE⟩))
    obtain ⟨jb', hjb', hsjb'⟩ := hsurj b' (hET (Finset.mem_of_mem_erase hb'))
    have hjb'0 : jb' ≠ 0 := by
      rintro rfl; exact Finset.ne_of_mem_erase hb' hsjb'.symm
    have hKle : K ≤ jb' :=
      Nat.find_min' hex ⟨by omega, hjb', hsjb' ▸ Finset.mem_of_mem_erase hb'⟩
    rw [← hb'g, ← hsjb']
    rcases lt_or_eq_of_le hKle with h | h
    · exact (hmono K jb' h hjb').le
    · rw [h]
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hdG : fr_gap c E a / K = cw c a (cwSeq T a 1) := by
    rw [hGK, hpos K le_rfl]; field_simp
  have hfilt : (T.filter fun p => p ∉ E ∧ fr_IsStart c E a p) =
      (Finset.Ico 1 K).image (cwSeq T a) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨hpT, hpE, hpS⟩
      have hlt := (fr_isStart_iff hE ha (h2 a ha) p).1 hpS
      obtain ⟨j, hjn, rfl⟩ := hsurj p hpT
      refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos j with h | h
        · subst h; exact absurd ha hpE
        · exact h
      · by_contra hjK
        rcases lt_or_eq_of_le (not_lt.1 hjK) with h | h
        · have := hmono K j h hjn; rw [← hGK] at this; linarith
        · rw [← h] at hpE; exact hpE hKE
    · rintro ⟨j, ⟨hj1, hjK⟩, rfl⟩
      refine ⟨hsT j, hKmin j hj1 hjK, (fr_isStart_iff hE ha (h2 a ha) _).2 ?_⟩
      rw [hGK]; exact hmono j K hjK hKn
  have hcard : ((Finset.Ico 1 K).image (cwSeq T a)).card = K - 1 := by
    rw [Finset.card_image_of_injOn, Nat.card_Ico]
    intro i hi j hj hij
    simp only [Finset.coe_Ico, Set.mem_Ico] at hi hj
    have := hrank i (by omega)
    rw [hij, hrank j (by omega)] at this
    exact this.symm
  refine ⟨K, hK1, by rw [hfilt, hcard], ?_, ?_⟩
  · intro p hpT hpE hpS
    have hp : p ∈ (Finset.Ico 1 K).image (cwSeq T a) := by
      rw [← hfilt]; exact Finset.mem_filter.2 ⟨hpT, hpE, hpS⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
    rw [Finset.mem_Ico] at hj
    exact ⟨j, hj.1, hj.2, by rw [hdG, hpos j hj.2.le]⟩
  · intro i hi1 hiK
    exact ⟨cwSeq T a i, hsT i, hKmin i hi1 hiK, by rw [hdG, hpos i hiK.le]⟩

/-! ## Valid sets: external points, generic directions -/

/-- A valid set `S` (`IsValid S`: at least five points, not co-radial, not in a half-disk, and ready or waiting) is nonempty. -/
theorem fr_valid_ne {S : Finset P} (hS : IsValid S) : S.Nonempty :=
  Finset.card_pos.1 (by have := hS.1; omega)

/-- A nonempty set `S` has an external point: `(extPts S).Nonempty`, where `extPts S` is the set of points of `S` on the smallest enclosing circle of `S` (`OnSEC S`). -/
theorem fr_ext_ne {S : Finset P} (hS : S.Nonempty) : (extPts S).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h1 := fr_sed_super hS (T := ∅) (by rw [h]) (fun t ht => by simp at ht)
  have := h1.2 (center S) (radius S - 1) (by simp)
  linarith

/-- A valid set `S` has at least two external points: for every `a ∈ extPts S`, `(extPts S).erase a` is nonempty. A single external point would force the smallest enclosing disk to be a point of radius `0`, contradicting the positivity of `radius S` for a valid set. -/
theorem fr_ext_two {S : Finset P} (hS : IsValid S) :
    ∀ a ∈ extPts S, ((extPts S).erase a).Nonempty := by
  intro a ha
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at h
  rcases h with h | h
  · rw [h] at ha; simp at ha
  · have hcr := fr_center_radius (fr_valid_ne hS) (subset_refl (extPts S))
      (fun t ht => (fc_ext_mem ht).2)
    rw [h] at hcr
    have hsed : IsSED ({a} : Finset P) a 0 :=
      ⟨by simp, fun c' ρ' hc' => by
        have := hc' a (by simp); linarith [dist_nonneg (x := a) (y := c')]⟩
    have h0 := (isSED_unique (isSED_center (Finset.singleton_nonempty a)) hsed).2
    have := fr_radius_pos hS
    linarith [hcr.2]

/-- In a valid set `S`, an internal point `z ∈ intPts S` (a point of `S` off the smallest enclosing circle) has an argument around `center S` distinct from that of every external point `e ∈ extPts S`. Validity includes `¬ IsCoRadial S`, so `z` and `e` cannot lie on the same ray from the centre. -/
theorem fr_gen_int {S : Finset P} (hS : IsValid S) {z : P} (hz : z ∈ intPts S) :
    ∀ e ∈ extPts S, argAt (center S) e ≠ argAt (center S) z := by
  intro e he h
  have := fc_inj hS.2.1 (fc_ext_mem he).1 (fc_int_mem hz).1 (fr_cw_zero h)
  exact (fc_int_mem hz).2 (this ▸ (fc_ext_mem he).2)

/-- A point `p` on the smallest enclosing circle of `S` (`OnSEC S p`) that is not itself an external point of `S` (`p ∉ extPts S`) has an argument around `center S` distinct from that of every `e ∈ extPts S`: equality of arguments together with the common distance `radius S` from the centre would force `p = e`, hence `p ∈ extPts S`. -/
theorem fr_gen_circ {S : Finset P} {p : P} (hp : OnSEC S p) (hpE : p ∉ extPts S) :
    ∀ e ∈ extPts S, argAt (center S) e ≠ argAt (center S) p := by
  intro e he h
  exact hpE (fr_circ_eq (fc_ext_mem he).2 hp h ▸ he)

/-- A relocation map `f` of a valid set `S` (`IsRelocationMap S f`) sends each internal point `z ∈ intPts S` to a point `f z` on the smallest enclosing circle in the same main sector (`SameSector`). Consequently, for every `a`, `a` starts the main sector of `extPts S` containing `z` (`fr_IsStart (center S) (extPts S) a z`) if and only if `a` starts the main sector containing `f z`. -/
theorem fr_start_sector {S : Finset P} (hS : IsValid S) {f : P → P} (hf : IsRelocationMap S f)
    {z : P} (hz : z ∈ intPts S) (a : P) :
    fr_IsStart (center S) (extPts S) a z ↔ fr_IsStart (center S) (extPts S) a (f z) :=
  fr_sameSector_start (fun _e he => (fc_ext_mem he).2) (fr_ext_two hS) (fr_gen_int hS hz)
    (fr_gen_circ (hf.2 z hz).1 (fr_sameSector_ne (hf.2 z hz).2)) (hf.2 z hz).2 a

/-- The number of internal points in the main sector started by `a`. -/
noncomputable def fr_k (c : P) (E I : Finset P) (a : P) : ℕ :=
  open Classical in (I.filter (fr_IsStart c E a)).card

/-- For a valid set `S` and a principal relocation `R` (`IsPrincipalRelocation S R`: a relocation whose points are all midpoints in `extPts S ∪ R`), the points of `R` in the main sector started by `a ∈ extPts S` are evenly spaced: each such `p` has clockwise angle `i * (fr_gap (center S) (extPts S) a / ((fr_k (center S) (extPts S) (intPts S) a + 1 : ℕ) : ℝ))` from `a` for some `1 ≤ i < fr_k (center S) (extPts S) (intPts S) a + 1`, and every such `i` occurs for some `p ∈ R`. Here `fr_k` counts the internal points of `S` in the sector, so the `fr_gap` is divided into `fr_k + 1` equal parts. -/
theorem fr_principal_chain {S R : Finset P} (hS : IsValid S) (h : IsPrincipalRelocation S R)
    {a : P} (ha : a ∈ extPts S) :
    (∀ p ∈ R, fr_IsStart (center S) (extPts S) a p → ∃ i : ℕ, 1 ≤ i ∧
        i < fr_k (center S) (extPts S) (intPts S) a + 1 ∧
        cw (center S) a p = i * (fr_gap (center S) (extPts S) a /
          ((fr_k (center S) (extPts S) (intPts S) a + 1 : ℕ) : ℝ))) ∧
    (∀ i : ℕ, 1 ≤ i → i < fr_k (center S) (extPts S) (intPts S) a + 1 → ∃ p ∈ R,
        cw (center S) a p = i * (fr_gap (center S) (extPts S) a /
          ((fr_k (center S) (extPts S) (intPts S) a + 1 : ℕ) : ℝ))) := by
  classical
  obtain ⟨⟨f, hf, hRf⟩, hmid⟩ := h
  have hSne := fr_valid_ne hS
  have hρ := fr_radius_pos hS
  have hTon : ∀ t ∈ extPts S ∪ R, OnSEC S t := by rw [hRf]; exact fc_union_onSEC hf
  have hcT : center (extPts S ∪ R) = center S :=
    (fr_center_radius hSne Finset.subset_union_left hTon).1
  have hCT : ¬ IsCoRadial (extPts S ∪ R) := fc_noCoRad_onSEC hTon
  have hRE : ∀ p ∈ R, p ∉ extPts S := by
    intro p hp
    rw [hRf] at hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hp
    exact fr_sameSector_ne (hf.2 z hz).2
  obtain ⟨K, hK1, hKc, hK3, hK4⟩ := fr_chain hρ hcT (fun t ht => hTon t ht)
    Finset.subset_union_left hCT (fr_ext_two hS)
    (fun x hx hxE => hmid x ((Finset.mem_union.1 hx).resolve_left hxE)) ha
  have hfilt : ((extPts S ∪ R).filter fun p => p ∉ extPts S ∧
      fr_IsStart (center S) (extPts S) a p) =
      ((intPts S).filter (fr_IsStart (center S) (extPts S) a)).image f := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hpT, hpE, hpS⟩
      have hpR : p ∈ R := hpT.resolve_left hpE
      rw [hRf] at hpR
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hpR
      exact ⟨z, ⟨hz, (fr_start_sector hS hf hz a).2 hpS⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzS⟩, rfl⟩
      exact ⟨Or.inr (hRf ▸ Finset.mem_image_of_mem f hz), fr_sameSector_ne (hf.2 z hz).2,
        (fr_start_sector hS hf hz a).1 hzS⟩
  have hcard : (((intPts S).filter (fr_IsStart (center S) (extPts S) a)).image f).card =
      fr_k (center S) (extPts S) (intPts S) a := by
    rw [Finset.card_image_of_injOn]
    · unfold fr_k; congr 1
    · intro x hx y hy hxy
      exact hf.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1
        (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).1 hxy
  have hKeq : K = fr_k (center S) (extPts S) (intPts S) a + 1 := by
    rw [hfilt, hcard] at hKc; omega
  subst hKeq
  refine ⟨fun p hp hpS => ?_, fun i hi1 hi2 => ?_⟩
  · exact hK3 p (Finset.mem_union_right _ hp) (hRE p hp) hpS
  · obtain ⟨p, hpT, hpE, hp⟩ := hK4 i hi1 hi2
    exact ⟨p, (Finset.mem_union.1 hpT).resolve_left hpE, hp⟩

/-- Every point `p` of a relocation `R` of `S` (hypothesis `h : IsRelocation S R`, i.e. `R` is the image of the internal points under a relocation map) lies on the smallest enclosing circle of `S` (`OnSEC S p`). -/
theorem fr_reloc_onSEC {S R : Finset P} (h : IsRelocation S R) {p : P} (hp : p ∈ R) :
    OnSEC S p := by
  obtain ⟨f, hf, rfl⟩ := h
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hp
  exact (hf.2 z hz).1

/-- Principal relocations of a valid set `S` are nested: if `R₁` and `R₂` are both principal relocations (`h₁`, `h₂`), then `R₁ ⊆ R₂`. Each point of `R₁` is forced by `fr_principal_chain` to be one of the evenly spaced sector points, and the same index occurs in `R₂`, so the point lies in `R₂` too. -/
theorem fr_reloc_sub {S R₁ R₂ : Finset P} (hS : IsValid S)
    (h₁ : IsPrincipalRelocation S R₁) (h₂ : IsPrincipalRelocation S R₂) : R₁ ⊆ R₂ := by
  intro p hp
  obtain ⟨a, ha⟩ := fr_start_exists (c := center S) (fr_ext_ne (fr_valid_ne hS)) p
  obtain ⟨i, hi1, hi2, hpos⟩ := (fr_principal_chain hS h₁ ha.1).1 p hp ha
  obtain ⟨q, hq, hqpos⟩ := (fr_principal_chain hS h₂ ha.1).2 i hi1 hi2
  have := fr_circ_eq (fr_reloc_onSEC h₁.1 hp) (fr_reloc_onSEC h₂.1 hq)
    (fr_cw_right (hpos.trans hqpos.symm))
  rw [this]; exact hq

/-! ## Existence: evenly spaced points in each main sector -/

/-- Hypotheses on the external points `E` and internal points `I` used for the construction. -/
structure fr_Hyp (c : P) (ρ : ℝ) (E I : Finset P) : Prop where
  pos : 0 < ρ
  onE : ∀ e ∈ E, dist e c = ρ
  ne : E.Nonempty
  two : ∀ a ∈ E, (E.erase a).Nonempty
  gen : ∀ z ∈ I, ∀ e ∈ E, argAt c e ≠ argAt c z
  inj : ∀ z ∈ I, ∀ w ∈ I, argAt c z = argAt c w → z = w

/-- `1 +` the number of internal points of the sector of `a` before `z`. -/
noncomputable def fr_rk (c : P) (E I : Finset P) (a z : P) : ℕ :=
  open Classical in (I.filter fun w => fr_IsStart c E a w ∧ cw c a w < cw c a z).card + 1

open Classical in
/-- The start of the sector of `p`. -/
noncomputable def fr_st (c : P) (E : Finset P) (p : P) : P :=
  if h : ∃ a, fr_IsStart c E a p then Classical.choose h else p

/-- The even spacing of the sector of `a`. -/
noncomputable def fr_d (c : P) (E I : Finset P) (a : P) : ℝ :=
  fr_gap c E a / ((fr_k c E I a : ℝ) + 1)

/-- The `i`-th evenly spaced point of the sector of `a`. -/
noncomputable def fr_slot (c : P) (ρ : ℝ) (E I : Finset P) (a : P) (i : ℕ) : P :=
  fr_pt c ρ (argAt c a - i * fr_d c E I a)

/-- The relocation map: each internal point goes to the slot of its rank in its sector. -/
noncomputable def fr_map (c : P) (ρ : ℝ) (E I : Finset P) (z : P) : P :=
  fr_slot c ρ E I (fr_st c E z) (fr_rk c E I (fr_st c E z) z)

/-- `E(S) ∪ R` for the constructed relocation. -/
noncomputable def fr_T (c : P) (ρ : ℝ) (E I : Finset P) : Finset P :=
  E ∪ I.image (fr_map c ρ E I)

/-- The chosen sector start `fr_st c E p` actually starts the main sector of `p`: `fr_IsStart c E (fr_st c E p) p`, i.e. it lies in `E` and minimises the clockwise angle `cw c · p` over `E`. This needs only `E` nonempty (`hE`); `fr_st` picks a witness of `fr_start_exists` when one exists. -/
theorem fr_st_spec {c : P} {E : Finset P} (hE : E.Nonempty) (p : P) :
    fr_IsStart c E (fr_st c E p) p := by
  have h : ∃ a, fr_IsStart c E a p := fr_start_exists hE p
  unfold fr_st; rw [dite_eq_left h]; exact Classical.choose_spec h

/-- For `z ∈ I` whose sector start is `a` (`hza : fr_IsStart c E a z`), the rank `fr_rk c E I a z` — one plus the number of internal points in the sector of `a` clockwise before `z` — lies between `1` and `fr_k c E I a`, the total number of internal points in that sector. No circle or hypothesis on `E` is needed beyond `hz` and `hza`. -/
theorem fr_rk_bounds {c : P} {E I : Finset P} {a z : P} (hz : z ∈ I)
    (hza : fr_IsStart c E a z) : 1 ≤ fr_rk c E I a z ∧ fr_rk c E I a z ≤ fr_k c E I a := by
  classical
  unfold fr_rk fr_k
  refine ⟨by omega, ?_⟩
  have hsub : (I.filter fun w => fr_IsStart c E a w ∧ cw c a w < cw c a z) ⊆
      (I.filter (fr_IsStart c E a)).erase z := by
    intro w hw
    rw [Finset.mem_filter] at hw
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨hw.1, hw.2.1⟩⟩
    rintro rfl; exact lt_irrefl _ hw.2.2
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hz, hza⟩)] at h1
  have hpos : 0 < (I.filter (fr_IsStart c E a)).card :=
    Finset.card_pos.2 ⟨z, Finset.mem_filter.2 ⟨hz, hza⟩⟩
  omega

/-- The rank `fr_rk c E I a ·` is strictly increasing in the clockwise angle from `a`: if `z ∈ I`, `a` starts the sector of `z` (`hza`), and `cw c a z < cw c a w`, then `fr_rk c E I a z < fr_rk c E I a w`. The point `z` itself is counted among those strictly before `w` but not before itself. -/
theorem fr_rk_lt {c : P} {E I : Finset P} {a z w : P} (hz : z ∈ I) (hza : fr_IsStart c E a z)
    (hzw : cw c a z < cw c a w) : fr_rk c E I a z < fr_rk c E I a w := by
  classical
  unfold fr_rk
  have hss : (I.filter fun v => fr_IsStart c E a v ∧ cw c a v < cw c a z) ⊂
      (I.filter fun v => fr_IsStart c E a v ∧ cw c a v < cw c a w) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨z, Finset.mem_filter.2 ⟨hz, hza, hzw⟩,
        fun h => lt_irrefl _ (Finset.mem_filter.1 h).2.2⟩
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      exact ⟨hv.1, hv.2.1, lt_trans hv.2.2 hzw⟩
  have := Finset.card_lt_card hss
  convert Nat.add_lt_add_right this 1 using 3

/-- Under the construction hypotheses `H : fr_Hyp c ρ E I`, the rank is injective within a sector: if `z, w ∈ I` both have sector start `a` (`hza`, `hwa`) and `fr_rk c E I a z = fr_rk c E I a w`, then `z = w`. Equal ranks force equal clockwise angles from `a` by `fr_rk_lt` (the strict cases are impossible), hence equal arguments, and `H.inj` identifies the points. -/
theorem fr_rk_inj {c : P} {ρ : ℝ} {E I : Finset P} (H : fr_Hyp c ρ E I) {a z w : P} (hz : z ∈ I)
    (hw : w ∈ I) (hza : fr_IsStart c E a z) (hwa : fr_IsStart c E a w)
    (h : fr_rk c E I a z = fr_rk c E I a w) : z = w := by
  rcases lt_trichotomy (cw c a z) (cw c a w) with h' | h' | h'
  · have := fr_rk_lt (I := I) hz hza h'; omega
  · exact H.inj z hz w hw (fr_cw_right h')
  · have := fr_rk_lt (I := I) hw hwa h'; omega

/-- Under `H : fr_Hyp c ρ E I`, every rank `i` with `1 ≤ i ≤ fr_k c E I a` occurs: some `z ∈ I` has sector start `a` and `fr_rk c E I a z = i`. This is a counting argument — the ranks of the sector's internal points lie in `Finset.Icc 1 (fr_k c E I a)` and are injective by `fr_rk_inj`, so the image has the full cardinality of that interval. -/
theorem fr_rk_surj {c : P} {ρ : ℝ} {E I : Finset P} (H : fr_Hyp c ρ E I) {a : P} {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ fr_k c E I a) :
    ∃ z ∈ I, fr_IsStart c E a z ∧ fr_rk c E I a z = i := by
  classical
  have hsub : (I.filter (fr_IsStart c E a)).image (fr_rk c E I a) ⊆
      Finset.Icc 1 (fr_k c E I a) := by
    intro r hr
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hr
    rw [Finset.mem_filter] at hz
    exact Finset.mem_Icc.2 (fr_rk_bounds hz.1 hz.2)
  have hcard : (Finset.Icc 1 (fr_k c E I a)).card ≤
      ((I.filter (fr_IsStart c E a)).image (fr_rk c E I a)).card := by
    rw [Nat.card_Icc, Finset.card_image_of_injOn]
    · unfold fr_k
      convert Nat.le_refl _ using 3
      omega
    · intro z hz w hw h
      have hz' := Finset.mem_filter.1 (Finset.mem_coe.1 hz)
      have hw' := Finset.mem_filter.1 (Finset.mem_coe.1 hw)
      exact fr_rk_inj H hz'.1 hw'.1 hz'.2 hw'.2 h
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hmem : i ∈ (I.filter (fr_IsStart c E a)).image (fr_rk c E I a) := by
    rw [heq]; exact Finset.mem_Icc.2 ⟨hi1, hi2⟩
  obtain ⟨z, hz, hzi⟩ := Finset.mem_image.1 hmem
  rw [Finset.mem_filter] at hz
  exact ⟨z, hz.1, hz.2, hzi⟩

/-- For `a ∈ E` under the construction hypotheses `H : fr_Hyp c ρ E I`, the sector step `fr_d c E I a = fr_gap c E a / (fr_k c E I a + 1)` is positive. The denominator is at least `1`, so positivity comes from `fr_gap_spec`, using `H.onE` (points of `E` on the circle of radius `ρ`) and `H.two a ha` (another point of `E` exists). -/
theorem fr_d_pos {c : P} {ρ : ℝ} {E I : Finset P} (H : fr_Hyp c ρ E I) {a : P} (ha : a ∈ E) :
    0 < fr_d c E I a := by
  obtain ⟨g0, -, -, -⟩ := fr_gap_spec H.onE ha (H.two a ha)
  unfold fr_d; positivity

/-- For `a ∈ E` under `H : fr_Hyp c ρ E I` and `i ≤ fr_k c E I a + 1`, the `i`-th slot `fr_slot c ρ E I a i` lies on the circle of centre `c` and radius `ρ` (`dist … c = ρ`) and sits at clockwise angle `i * fr_d c E I a` from `a`. The bound `hi` keeps that angle at most `fr_gap c E a`, so the modulo reduction in `cw` does not wrap. -/
theorem fr_slot_spec {c : P} {ρ : ℝ} {E I : Finset P} (H : fr_Hyp c ρ E I) {a : P} (ha : a ∈ E)
    {i : ℕ} (hi : i ≤ fr_k c E I a + 1) :
    dist (fr_slot c ρ E I a i) c = ρ ∧ cw c a (fr_slot c ρ E I a i) = i * fr_d c E I a := by
  obtain ⟨g0, g1, -, -⟩ := fr_gap_spec H.onE ha (H.two a ha)
  have hk : (0 : ℝ) < (fr_k c E I a : ℝ) + 1 := by positivity
  have hd0 : 0 ≤ fr_d c E I a := (fr_d_pos H ha).le
  have hle : (i : ℝ) * fr_d c E I a ≤ fr_gap c E a := by
    unfold fr_d
    rw [mul_div_assoc', div_le_iff₀ hk]
    have : (i : ℝ) ≤ fr_k c E I a + 1 := by exact_mod_cast hi
    nlinarith
  refine ⟨fr_pt_dist c H.pos.le _, ?_⟩
  unfold fr_slot
  rw [fr_cw_pt_right c a H.pos,
    show argAt c a - (argAt c a - i * fr_d c E I a) = i * fr_d c E I a by ring]
  exact fc_tm_nonneg (by positivity) (by linarith)

/-- For `z ∈ I` under `H : fr_Hyp c ρ E I`, the relocated point `fr_map c ρ E I z` lies on the circle of centre `c` and radius `ρ`, at clockwise angle `fr_rk c E I (fr_st c E z) z * fr_d c E I (fr_st c E z)` from its sector start `fr_st c E z`, strictly between `0` and `fr_gap c E (fr_st c E z)`. The rank is at least `1` by `fr_rk_bounds`, so the angle is positive; the rank is at most `fr_k`, so it stays inside the sector. -/
theorem fr_map_pos {c : P} {ρ : ℝ} {E I : Finset P} (H : fr_Hyp c ρ E I) {z : P} (hz : z ∈ I) :
    dist (fr_map c ρ E I z) c = ρ ∧
      cw c (fr_st c E z) (fr_map c ρ E I z) =
        fr_rk c E I (fr_st c E z) z * fr_d c E I (fr_st c E z) ∧
      0 < cw c (fr_st c E z) (fr_map c ρ E I z) ∧
      cw c (fr_st c E z) (fr_map c ρ E I z) < fr_gap c E (fr_st c E z) := by
  unfold fr_map
  have hs := fr_st_spec (c := c) H.ne z
  have ha := hs.1
  obtain ⟨r1, r2⟩ := fr_rk_bounds (I := I) hz hs
  obtain ⟨hd, hp⟩ := fr_slot_spec H ha (i := fr_rk c E I (fr_st c E z) z) (by omega)
  have hk : (0 : ℝ) < (fr_k c E I (fr_st c E z) : ℝ) + 1 := by positivity
  have hdp := fr_d_pos H ha
  refine ⟨hd, hp, ?_, ?_⟩
  · rw [hp]
    have : (0 : ℝ) < fr_rk c E I (fr_st c E z) z := Nat.cast_pos.2 (by omega)
    positivity
  · rw [hp]; unfold fr_d
    rw [mul_div_assoc', div_lt_iff₀ hk]
    have : (fr_rk c E I (fr_st c E z) z : ℝ) ≤ fr_k c E I (fr_st c E z) := by exact_mod_cast r2
    obtain ⟨g0, -, -, -⟩ := fr_gap_spec H.onE ha (H.two _ ha)
    nlinarith

/-- For `z ∈ I` under `H : fr_Hyp c ρ E I`, the sector start of `z` also starts the sector of its relocation: `fr_IsStart c E (fr_st c E z) (fr_map c ρ E I z)`. This follows from `fr_map_pos`: the relocated point lies strictly before the next point of `E` clockwise from `fr_st c E z`. -/
theorem fr_map_start {c : P} {ρ : ℝ} {E I : Finset P} (H : fr_Hyp c ρ E I) {z : P} (hz : z ∈ I) :
    fr_IsStart c E (fr_st c E z) (fr_map c ρ E I z) := by
  obtain ⟨-, -, -, h⟩ := fr_map_pos H hz
  have ha := (fr_st_spec (c := c) H.ne z).1
  exact (fr_isStart_iff H.onE ha (H.two _ ha) _).2 h

/-- For `z ∈ I` under `H : fr_Hyp c ρ E I`, the relocated point `fr_map c ρ E I z` shares its argument around `c` with no point `e ∈ E`: `argAt c e ≠ argAt c (fr_map c ρ E I z)`. Equality would make the clockwise angles from the sector start coincide, contradicting that the relocation lies strictly inside the sector while every other point of `E` lies at or beyond `fr_gap`. -/
theorem fr_map_gen {c : P} {ρ : ℝ} {E I : Finset P} (H : fr_Hyp c ρ E I) {z : P} (hz : z ∈ I) :
    ∀ e ∈ E, argAt c e ≠ argAt c (fr_map c ρ E I z) := by
  obtain ⟨-, -, h0, h1⟩ := fr_map_pos H hz
  have ha := (fr_st_spec (c := c) H.ne z).1
  obtain ⟨-, -, -, hmin⟩ := fr_gap_spec H.onE ha (H.two _ ha)
  intro e he h
  have hcw : cw c (fr_st c E z) e = cw c (fr_st c E z) (fr_map c ρ E I z) := by
    unfold cw; rw [h]
  by_cases hea : e = fr_st c E z
  · rw [hea, fc_cw_self] at hcw; linarith
  · have := hmin e (Finset.mem_erase.2 ⟨hea, he⟩); linarith

theorem fr_map_sector {c : P} {ρ : ℝ} {E I : Finset P} (H : fr_Hyp c ρ E I) {z : P}
    (hz : z ∈ I) : SameSector c E z (fr_map c ρ E I z) := by
  have hs := fr_st_spec (c := c) H.ne z
  have ha := hs.1
  have hzG := (fr_isStart_iff H.onE ha (H.two _ ha) z).1 hs
  obtain ⟨-, -, -, hmG⟩ := fr_map_pos H hz
  rcases le_or_gt (cw c (fr_st c E z) z) (cw c (fr_st c E z) (fr_map c ρ E I z)) with h | h
  · exact Or.inl (fr_sameSector_of H.onE ha (H.two _ ha) (H.gen z hz _ ha) h hmG)
  · exact Or.inr (fr_sameSector_of H.onE ha (H.two _ ha) (fr_map_gen H hz _ ha) h.le hzG)

theorem fr_map_inj {c : P} {ρ : ℝ} {E I : Finset P} (H : fr_Hyp c ρ E I) :
    Set.InjOn (fr_map c ρ E I) I := by
  intro z hz w hw h
  have hz' : z ∈ I := hz
  have hw' : w ∈ I := hw
  have hs1 := fr_map_start H hz'
  have hs2 := fr_map_start H hw'
  rw [h] at hs1
  have hst : fr_st c E z = fr_st c E w := fr_start_unique H.onE hs1 hs2
  obtain ⟨-, p1, -, -⟩ := fr_map_pos H hz'
  obtain ⟨-, p2, -, -⟩ := fr_map_pos H hw'
  rw [h, hst] at p1
  have hd := fr_d_pos H (fr_st_spec (c := c) H.ne w).1
  have hr : (fr_rk c E I (fr_st c E w) z : ℝ) = fr_rk c E I (fr_st c E w) w := by
    have := p1.symm.trans p2
    exact mul_right_cancel₀ hd.ne' this
  have hr' : fr_rk c E I (fr_st c E w) z = fr_rk c E I (fr_st c E w) w := by exact_mod_cast hr
  have hzs : fr_IsStart c E (fr_st c E w) z := hst ▸ fr_st_spec H.ne z
  exact fr_rk_inj H hz' hw' hzs (fr_st_spec H.ne w) hr'

theorem fr_T_on {c : P} {ρ : ℝ} {E I : Finset P} (H : fr_Hyp c ρ E I) :
    ∀ t ∈ fr_T c ρ E I, dist t c = ρ := by
  intro t ht
  rcases Finset.mem_union.1 ht with h | h
  · exact H.onE t h
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
    exact (fr_map_pos H hz).1

theorem fr_classify {c : P} {ρ : ℝ} {E I : Finset P} (H : fr_Hyp c ρ E I) {a : P} (ha : a ∈ E)
    {t : P} (ht : t ∈ fr_T c ρ E I) :
    (∃ i : ℕ, i ≤ fr_k c E I a ∧ cw c a t = i * fr_d c E I a) ∨ fr_gap c E a ≤ cw c a t := by
  obtain ⟨-, -, -, hmin⟩ := fr_gap_spec H.onE ha (H.two a ha)
  rcases Finset.mem_union.1 ht with htE | htR
  · by_cases hta : t = a
    · left; exact ⟨0, Nat.zero_le _, by rw [hta, fc_cw_self]; simp⟩
    · right; exact hmin t (Finset.mem_erase.2 ⟨hta, htE⟩)
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 htR
    by_cases hwa : fr_st c E w = a
    · left
      obtain ⟨-, p, -, -⟩ := fr_map_pos H hw
      rw [hwa] at p
      refine ⟨fr_rk c E I a w, ?_, p⟩
      exact (fr_rk_bounds (I := I) hw (hwa ▸ fr_st_spec H.ne w)).2
    · right
      by_contra hlt
      have hs : fr_IsStart c E a (fr_map c ρ E I w) :=
        (fr_isStart_iff H.onE ha (H.two a ha) _).2 (not_le.1 hlt)
      exact hwa (fr_start_unique H.onE (fr_map_start H hw) hs)

theorem fr_next {c : P} {ρ : ℝ} {E I : Finset P} (H : fr_Hyp c ρ E I)
    (hcT : center (fr_T c ρ E I) = c) {a : P} (ha : a ∈ E) {j : ℕ} (hj : j ≤ fr_k c E I a)
    {y y' : P} (hy : y ∈ fr_T c ρ E I) (hy' : y' ∈ fr_T c ρ E I)
    (hpy : cw c a y = j * fr_d c E I a) (hpy' : cw c a y' = (j + 1 : ℕ) * fr_d c E I a) :
    cwNext (fr_T c ρ E I) y = y' := by
  have hT := fr_T_on H
  have hCT := fr_noCoRad hcT hT
  have hd := fr_d_pos H ha
  obtain ⟨g0, g1, -, -⟩ := fr_gap_spec H.onE ha (H.two a ha)
  have hkd : ((fr_k c E I a : ℝ) + 1) * fr_d c E I a = fr_gap c E a := by
    unfold fr_d; field_simp
  have hj' : (j : ℝ) ≤ fr_k c E I a := by exact_mod_cast hj
  have hkj := mul_nonneg (sub_nonneg.2 hj') hd.le
  push_cast at hpy'
  have hyy' : cw c y y' = fr_d c E I a := by
    rw [(fr_cw_split c a y y').1 (by rw [hpy, hpy']; nlinarith), hpy, hpy']; ring
  have hne : y' ≠ y := by
    intro h; rw [h, hpy] at hpy'; nlinarith
  apply fc_next_eq hCT (Finset.mem_erase.2 ⟨hne, hy'⟩)
  intro t ht
  obtain ⟨hty, htT⟩ := Finset.mem_erase.1 ht
  rw [hcT, hyy']
  rcases fr_classify H ha htT with ⟨i, hik, hi⟩ | hG
  · have hi0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hd.le
    rcases lt_trichotomy i j with hij | hij | hij
    · have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      have hm := mul_le_mul_of_nonneg_right hij' hd.le
      rw [(fr_cw_split c a y t).2 (by rw [hpy, hi]; nlinarith), hpy, hi]
      nlinarith
    · subst hij
      exact absurd (fr_circ_eq (hT t htT) (hT y hy) (fr_cw_right (hi.trans hpy.symm))) hty
    · have hij' : (j : ℝ) + 1 ≤ i := by exact_mod_cast hij
      have hm := mul_le_mul_of_nonneg_right hij' hd.le
      rw [(fr_cw_split c a y t).1 (by rw [hpy, hi]; nlinarith), hpy, hi]
      nlinarith
  · rw [(fr_cw_split c a y t).1 (by rw [hpy]; nlinarith), hpy]
    nlinarith

theorem fr_exists_at {c : P} {ρ : ℝ} {E I : Finset P} (H : fr_Hyp c ρ E I) {a : P} (ha : a ∈ E)
    {i : ℕ} (hi : i ≤ fr_k c E I a + 1) :
    ∃ t ∈ fr_T c ρ E I, cw c a t = i * fr_d c E I a := by
  obtain ⟨g0, g1, ⟨b, hb, hbg⟩, -⟩ := fr_gap_spec H.onE ha (H.two a ha)
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · exact ⟨a, Finset.mem_union_left _ ha, by rw [h0, fc_cw_self]; simp⟩
  rcases lt_or_eq_of_le hi with hlt | heq
  · obtain ⟨z, hz, hza, hzr⟩ := fr_rk_surj H (a := a) h0 (by omega)
    refine ⟨fr_map c ρ E I z, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz), ?_⟩
    obtain ⟨-, p, -, -⟩ := fr_map_pos H hz
    rw [fr_start_unique H.onE (fr_st_spec H.ne z) hza, hzr] at p
    exact p
  · refine ⟨b, Finset.mem_union_left _ (Finset.mem_of_mem_erase hb), ?_⟩
    rw [hbg, heq]; unfold fr_d; push_cast; field_simp

theorem fr_exists_abs {c : P} {ρ : ℝ} {E I : Finset P} (H : fr_Hyp c ρ E I)
    (hcen : ∀ T : Finset P, E ⊆ T → (∀ t ∈ T, dist t c = ρ) → center T = c) :
    ∃ f : P → P, Set.InjOn f I ∧ (∀ z ∈ I, dist (f z) c = ρ ∧ SameSector c E z (f z)) ∧
      ∀ x ∈ I.image f, IsMidpointIn (E ∪ I.image f) x := by
  refine ⟨fr_map c ρ E I, fr_map_inj H, fun z hz => ⟨(fr_map_pos H hz).1, fr_map_sector H hz⟩, ?_⟩
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
  have hT := fr_T_on H
  have hcT : center (fr_T c ρ E I) = c := hcen (fr_T c ρ E I) Finset.subset_union_left hT
  have hCT := fr_noCoRad hcT hT
  have hs := fr_st_spec (c := c) H.ne z
  have ha := hs.1
  obtain ⟨r1, r2⟩ := fr_rk_bounds (I := I) hz hs
  obtain ⟨-, hp, -, -⟩ := fr_map_pos H hz
  have hd := fr_d_pos H ha
  have hxT : fr_map c ρ E I z ∈ fr_T c ρ E I :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
  obtain ⟨y, hyT, hy⟩ := fr_exists_at H ha (i := fr_rk c E I (fr_st c E z) z - 1) (by omega)
  obtain ⟨y', hy'T, hy'⟩ := fr_exists_at H ha (i := fr_rk c E I (fr_st c E z) z + 1) (by omega)
  have hn1 : cwNext (fr_T c ρ E I) y = fr_map c ρ E I z :=
    fr_next H hcT ha (j := fr_rk c E I (fr_st c E z) z - 1) (by omega) hyT hxT hy
      (by rw [hp, Nat.sub_add_cancel r1])
  have hn2 : cwNext (fr_T c ρ E I) (fr_map c ρ E I z) = y' :=
    fr_next H hcT ha r2 hxT hy'T hp hy'
  have hne : ∀ t ∈ fr_T c ρ E I, t ≠ c := by
    intro t ht h; have := hT t ht; rw [h, dist_self] at this; linarith [H.pos]
  show IsMidpointIn (fr_T c ρ E I) _
  rw [fr_midpoint_iff hCT hxT hyT hn1, hn2]
  unfold theta
  rw [hcT, fr_angle_cw (hne _ hxT) (hne _ hy'T), fr_angle_cw (hne _ hyT) (hne _ hxT)]
  have hr1 : ((fr_rk c E I (fr_st c E z) z - 1 : ℕ) : ℝ) = fr_rk c E I (fr_st c E z) z - 1 := by
    rw [Nat.cast_sub r1, Nat.cast_one]
  rw [hr1] at hy
  push_cast at hy'
  rw [(fr_cw_split c (fr_st c E z) (fr_map c ρ E I z) y').1 (by rw [hp, hy']; nlinarith),
    (fr_cw_split c (fr_st c E z) y (fr_map c ρ E I z)).1 (by rw [hp, hy]; nlinarith), hp, hy, hy']
  ring_nf

theorem fr_principalReloc_exists {S : Finset P} (hS : IsValid S) :
    ∃ R, IsPrincipalRelocation S R := by
  have hSne := fr_valid_ne hS
  have H : fr_Hyp (center S) (radius S) (extPts S) (intPts S) :=
    { pos := fr_radius_pos hS
      onE := fun e he => (fc_ext_mem he).2
      ne := fr_ext_ne hSne
      two := fr_ext_two hS
      gen := fun z hz => fr_gen_int hS hz
      inj := fun z hz w hw h =>
        fc_inj hS.2.1 (fc_int_mem hz).1 (fc_int_mem hw).1 (fr_cw_zero h) }
  obtain ⟨f, hinj, hmap, hmid⟩ := fr_exists_abs H
    (fun T hE hT => (fr_center_radius hSne hE hT).1)
  exact ⟨(intPts S).image f, ⟨f, ⟨hinj, hmap⟩, rfl⟩, hmid⟩

theorem fr_principalReloc_unique {S R₁ R₂ : Finset P} (hS : IsValid S)
    (h₁ : IsPrincipalRelocation S R₁) (h₂ : IsPrincipalRelocation S R₂) : R₁ = R₂ := by
  exact Finset.Subset.antisymm (fr_reloc_sub hS h₁ h₂) (fr_reloc_sub hS h₂ h₁)

theorem fr_principalRelocation_frame (F : Frame) {S R : Finset P} (hS : IsValid S)
    (h : IsPrincipalRelocation S R) :
    IsPrincipalRelocation (S.image F.toLocal) (R.image F.toLocal) := by
  have hSne := fr_valid_ne hS
  have hC := hS.2.1
  obtain ⟨⟨f, hf, rfl⟩, hmid⟩ := h
  refine ⟨⟨fun z => F.toLocal (f (F.toGlobal z)), (fc_reloc_iff F hSne hC f).2 hf, ?_⟩, ?_⟩
  · rw [intPts_frame F hSne, Finset.image_image, Finset.image_image]
    congr 1; funext z; simp only [Function.comp, Frame.toGlobal_toLocal]
  · intro x' hx'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    have hT : extPts (S.image F.toLocal) ∪ ((intPts S).image f).image F.toLocal =
        (extPts S ∪ (intPts S).image f).image F.toLocal := by
      rw [extPts_frame F hSne, Finset.image_union]
    rw [hT]
    have hxT : x ∈ extPts S ∪ (intPts S).image f := Finset.mem_union_right _ hx
    have hTC : ¬ IsCoRadial (extPts S ∪ (intPts S).image f) :=
      fc_noCoRad_onSEC (fc_union_onSEC hf)
    have hm := hmid x hx
    unfold IsMidpointIn at hm ⊢
    rw [alphaSeq_frame F ⟨x, hxT⟩ hTC hxT, betaSeq_frame F ⟨x, hxT⟩ hTC hxT]
    split_ifs
    · exact hm
    · exact hm.symm

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
