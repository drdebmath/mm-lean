module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers05
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverEqui
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveAsymClassify
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFslbAxisMin

@[expose] public section

/-!
# Five robots in ASYNC, locked symmetric case: the relocated five-point set is Bi-aperiodic

Part of `five_link_sym_locked_guard` (hub #1322). Source: Flocchini2017Uniform, proof of
Theorem 5.4.3, pp. 73-75, with §4.1-4.2.

| Source | Lean statement | Status |
| --- | --- | --- |
| Thm 5.4.3, symmetric locked case (pp. 74-75) | `fsl_T_bi` | PROVED |
| helper: an axis gives `alphaMin = betaMin` (non-Co-radial) | `fslTB_axis_min` | PROVED |
| helper: `T` is not equiangular | `fslTB_not_equi` | PROVED |

Proof. `T` is Valid with five points, so its period is `1` or `5` (`fac_period`). Period `1`
(equiangular) is excluded: every clockwise step is then `2π/5` (`eqc_gap`), so the clockwise angle
`θ` from `a` to `c` is `2kπ/5` with `k < 5` (`eqc_partial`); with `π/2 < θ < π` this forces
`θ = 4π/5`, which is excluded. (Equivalently, the gaps `θ/2, θ/2, 2π-2θ, θ/2, θ/2` are all equal
only for `θ = 4π/5`.) The reflection in the axis `v` through `a` fixes `a`, swaps `p ↔ p'` and
`c ↔ c'`, so it maps `T` onto itself; it reverses the angle sequences (`alphaSeq_frame`), so
`alphaMin T = betaMin T` (`lcl_img_eq`, `lcl_min_eq`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Helper: an axis reverses the angle sequences, so `alphaMin = betaMin` (non-Co-radial). Thin application of `dup_fslb_axis_min` (Shared/DupFslbAxisMin.lean, cleanup #6629). -/
theorem fslTB_axis_min {A : Finset P} (hC : ¬ IsCoRadial A) (hne : A.Nonempty) {v : P}
    (hax : IsAxis A v) : alphaMin A = betaMin A :=
  dup_fslb_axis_min hC hne hax

/-- Helper: in an equiangular five-point set with the centre outside, the clockwise angle between
two points is `2kπ/5` for some `k < 5`. -/
theorem fslTB_not_equi {S : Finset P} (hcard : S.card = 5) (hC : ¬ IsCoRadial S)
    (hc : center S ∉ S) (hE : IsEquiangular S) {x y : P} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ k : ℕ, k < 5 ∧ cw (center S) x y = k * (2 * Real.pi / 5) := by
  have hgap : ∀ z ∈ S, cw (center S) z (cwNext S z) = 2 * Real.pi / 5 := by
    intro z hz
    have := eqc_gap hC hc hE (by omega) hz
    rwa [hcard, Nat.cast_ofNat] at this
  obtain ⟨k, hk, hky⟩ := mlg_seq_surj hC hx hy
  have hpart := eqc_partial hC hx k hk
  have hterm : ∀ l ∈ Finset.range k,
      cw (center S) (cwSeq S x l) (cwSeq S x (l + 1)) = 2 * Real.pi / 5 := by
    intro l _
    rw [fc_seq_succ]
    exact hgap _ (fc_seq_mem hx l)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hky] at hpart
  exact ⟨k, by omega, hpart⟩

/-- Locked symmetric case of five robots in ASYNC (Flocchini2017Uniform, proof of Theorem 5.4.3, pp. 74-75): the relocated five-point set `T = {a, p, c, c', p'}` is Bi-aperiodic.

Hypotheses: `a, p, c` lie on the circle of centre `o` and radius `r > 0`, and `v ≠ 0` is the direction of the reflection axis through `o`, with `reflect o v a = a`. The clockwise angles from `a` are `θ/2` to `p`, `θ` to `c`, `2π - θ` to `c' = reflect o v c` and `2π - θ/2` to `p' = reflect o v p`, where `π/2 < θ < π` and `θ ≠ 4π/5`. `T` has five points, is Valid, and has centre `o` and radius `r`.

Result: `IsBiAperiodic T`, i.e. the period of `T` is `5` and `alphaMin T = betaMin T`. The period is `5` because period `1` (equiangular) would force `θ = 2kπ/5`, hence `θ = 4π/5` (`fslTB_not_equi`), which is excluded. The reflection in `v` is an axis of `T`, so `alphaMin = betaMin` (`fslTB_axis_min`). -/
theorem fsl_T_bi {o v a p c : P} {r θ : ℝ} (hr : 0 < r) (hv : v ≠ 0)
    (hao : dist a o = r) (hpo : dist p o = r) (hco : dist c o = r)
    (ha : reflect o v a = a) (hp : cw o a p = θ / 2) (hc : cw o a c = θ)
    (hc' : cw o a (reflect o v c) = 2 * Real.pi - θ)
    (hp' : cw o a (reflect o v p) = 2 * Real.pi - θ / 2)
    (hθ1 : Real.pi / 2 < θ) (hθ2 : θ < Real.pi) (hθ3 : θ ≠ 4 * Real.pi / 5)
    {T : Finset P} (hT : T = {a, p, c, reflect o v c, reflect o v p})
    (hcard : T.card = 5) (hval : IsValid T) (hcen : center T = o) (hrad : radius T = r) :
    IsBiAperiodic T := by
  have hC : ¬ IsCoRadial T := hval.2.1
  have hvv : dot v v ≠ 0 := by
    intro h0
    apply hv
    unfold dot at h0
    exact mlg_pt_ext (by simp; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)])
      (by simp; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)])
  have hne : T.Nonempty := Finset.card_pos.1 (by omega)
  have haT : a ∈ T := by rw [hT]; simp
  have hcT : c ∈ T := by rw [hT]; simp
  -- the reflection fixes the centre
  have hro : reflect o v o = o := by
    unfold reflect
    have h0 : dot (o - o) v = 0 := by simp [dot]
    rw [h0]
    simp
  have hne_o : ∀ x, dist x o = r → x ≠ o := by
    intro x hx he
    rw [he, dist_self] at hx
    linarith
  have hneR : ∀ x, dist x o = r → reflect o v x ≠ o := by
    intro x hx he
    apply hne_o x hx
    rw [← ucf_reflect_reflect o v x hvv, he, hro]
  have hcenT : center T ∉ T := by
    rw [hcen, hT]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(hne_o a hao).symm, (hne_o p hpo).symm, (hne_o c hco).symm,
      (hneR c hco).symm, (hneR p hpo).symm⟩
  -- the period is five
  have hper : period T = 5 := by
    rcases fac_period hcard hval with h1 | h1
    · exfalso
      obtain ⟨k, hk, hkc⟩ := fslTB_not_equi hcard hC hcenT h1 haT hcT
      rw [hcen, hc] at hkc
      have hpi := Real.pi_pos
      interval_cases k
      · norm_num at hkc; linarith
      · norm_num at hkc; linarith
      · exact hθ3 (by rw [hkc]; push_cast; ring)
      · norm_num at hkc; linarith
      · norm_num at hkc; linarith
    · exact h1
  -- the reflection is an axis of `T`
  have hax : IsAxis T v := by
    refine ⟨hv, ?_⟩
    rw [hcen, hT]
    simp only [Finset.image_insert, Finset.image_singleton, ha, ucf_reflect_reflect _ _ _ hvv]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  exact ⟨by unfold IsAperiodic; rw [hper, hcard], fslTB_axis_min hC hne hax⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
