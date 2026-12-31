module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFinite
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBiEquidStruct
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBiEquidEdge
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBiEquidCentre
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBiEquidEqual

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Biangular case (c), Pre-regular completions are equidistant

Source: [Flocchini2017Uniform] (arXiv version), Thm 5.2.19 case (c) p. 46 (asserted there without
proof), with Lemmas 5.2.1, 5.2.3, 5.2.7, 5.2.15 and Obs. 5.2.6 pp. 41-45. Subtask of #1128 (#1108).

Case (c): the points on `SEC` form a whole strong class `A = strongClass S e` (a regular
`n/2`-gon on `SEC`, consecutive points `4π/n` apart); the other class `B` lies strictly inside
`SEC` and slides radially (within `[R/3, R]`) while `A` stays. Every Pre-regular completion puts all
of `B` at one common distance from the centre: by Lemma 5.2.15 each marked edge holds a point of
`A` and its neighbour in `B` (the same side for every edge), by Lemma 5.2.7 the points of `A` lie
on consecutive marked edges, so the rotation by `4π/n` about the centre `c` of `SED` carries edge
line to edge line and the supporting polygon is centred at `c`; then the `B` point of each edge lies
at the same distance from `c`. The moving set is written `S.filter (dist · c < R)` (the internal
points), which is `biMov S S true` of AsyncPreRegularCoverBiFinite.lean (#1128), unfolded because
that file imports this one.

| Source | Lean name | Status |
| --- | --- | --- |
| Thm 5.2.19 case (c) p. 46, "every two strongly analogous robots are equidistant" | `bi_caseC_equidistant` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A vertex of the regular `m`-gon of circumradius `d > 0` about `c` lies at distance exactly `d` from `c`. -/
theorem bce1288_dist_vertex {c : P} {d θ : ℝ} {m j : ℕ} (hd : 0 < d) :
    dist (polyVertex c d θ m j) c = d := by
  rw [dist_eq_norm]
  let v := polyVertex c d θ m j - c
  change ‖v‖ = d
  have hsq : ‖v‖ ^ 2 = d ^ 2 := by
    change ‖polyVertex c d θ m j - c‖ ^ 2 = d ^ 2
    rw [eqc_normsq, eqc_pv0, eqc_pv1]
    linear_combination d ^ 2 * Real.sin_sq_add_cos_sq (θ + 2 * Real.pi * j / m)
  have hprod : (‖v‖ - d) * (‖v‖ + d) = 0 := by
    linear_combination hsq
  have hpos : 0 < ‖v‖ + d := add_pos_of_nonneg_of_pos (norm_nonneg v) hd
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hpos.ne')

/-- If `y` lies on the ray from `c` through the vertex `j` of the `m`-gon of circumradius `d`, scaled by `k` (`y - c = k • (v - c)`), then `y` is vertex `j` of the `m`-gon with circumradius `k * d` and the same phase. -/
theorem bce1288_scale_vertex {c y : P} {d θ k : ℝ} {m j : ℕ}
    (hy : y - c = k • (polyVertex c d θ m j - c)) :
    y = polyVertex c (k * d) θ m j := by
  have h : y - c = polyVertex c (k * d) θ m j - c := by
    rw [hy]
    apply pfs_ext
    · change k * (polyVertex c d θ m j - c).ofLp 0 =
        (polyVertex c (k * d) θ m j - c).ofLp 0
      simp only [eqc_pv0, mul_assoc]
    · change k * (polyVertex c d θ m j - c).ofLp 1 =
        (polyVertex c (k * d) θ m j - c).ofLp 1
      simp only [eqc_pv1, mul_assoc]
  exact sub_left_inj.mp h

/-- Thm 5.2.19 case (c): every Pre-regular radial completion of the internal points puts them at
one common distance from the centre of `SED`. -/
theorem bi_caseC_equidistant {S : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (h1 : ucfClass S = 1) (hH : ¬ IsHalfDisk S) (hc : center S ∉ S) {e : P} (he : e ∈ S)
    (heS : OnSEC S e) (hE : extPts S = strongClass S e) :
    ∀ g : P → P, Set.InjOn g S → IsPreRegular (S.image g) →
      (∀ x ∈ S, x ∉ S.filter (fun x => dist x (center S) < radius S) → g x = x) →
      (∀ x ∈ S.filter (fun x => dist x (center S) < radius S), ∃ k : ℝ, 0 < k ∧
        g x - center S = k • (x - center S) ∧
        radius S / 3 ≤ dist (g x) (center S) ∧ dist (g x) (center S) ≤ radius S) →
      ∃ lam : ℝ, ∀ x ∈ S.filter (fun x => dist x (center S) < radius S),
        dist (g x) (center S) = lam := by
  intro g hinj hpre hfix hmov
  obtain ⟨m, θ0, α, hcard, hα0, hα, hA, hB, hint⟩ := bce_struct h5 hC h1 hH hc he heS hE
  obtain ⟨-, o, ρ, φ, p, hT⟩ := hpre
  have hcardT : (S.image g).card = 2 * m := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  have hm : 3 ≤ m := by omega
  have hR : 0 < radius S := pcd_radius_pos ⟨e, he⟩ hc
  obtain ⟨hle, hon, hseg⟩ := bce_edge (T := S.image g) (by omega) hT
  have hA' (j : ℕ) (hj : j < m) :
      polyVertex (center S) (radius S) θ0 m j ∈ S.image g := by
    have hx := hA j hj
    have hfixed := hfix _ hx (by
      intro hmem
      have hlt := (Finset.mem_filter.mp hmem).2
      rw [bce1288_dist_vertex hR] at hlt
      exact lt_irrefl _ hlt)
    rw [← hfixed]
    exact Finset.mem_image_of_mem g hx
  have hmove (j : ℕ) (d : ℝ) (hd : 0 < d) (hdR : d < radius S)
      (hx : polyVertex (center S) d (θ0 + α) m j ∈ S) :
      ∃ r : ℝ, 0 < r ∧
        g (polyVertex (center S) d (θ0 + α) m j) =
          polyVertex (center S) r (θ0 + α) m j := by
    have hmem : polyVertex (center S) d (θ0 + α) m j ∈
        S.filter (fun x => dist x (center S) < radius S) :=
      Finset.mem_filter.mpr ⟨hx, by rwa [bce1288_dist_vertex hd]⟩
    obtain ⟨k, hk, hray, _, _⟩ := hmov _ hmem
    exact ⟨k * d, mul_pos hk hd, bce1288_scale_vertex hray⟩
  have hB' (j : ℕ) (hj : j < m) :
      ∃ r : ℝ, 0 < r ∧ polyVertex (center S) r (θ0 + α) m j ∈ S.image g := by
    obtain ⟨d, hd, hdR, hx⟩ := hB j hj
    obtain ⟨r, hr, hg⟩ := hmove j d hd hdR hx
    refine ⟨r, hr, ?_⟩
    rw [← hg]
    exact Finset.mem_image_of_mem g hx
  have hoc : o = center S :=
    bce_centre hm hcardT hT hle hon hseg hR hα0 hα hA' hB'
  subst o
  obtain ⟨lam, hlam, hzero⟩ := hB' 0 (by omega)
  refine ⟨lam, ?_⟩
  intro x hx
  obtain ⟨hxS, hxd⟩ := Finset.mem_filter.mp hx
  obtain ⟨j, d, hd, hvertex⟩ := hint x hxS hxd
  subst x
  have hdR : d < radius S := by
    simpa only [bce1288_dist_vertex hd] using hxd
  obtain ⟨r, hr, hg⟩ := hmove j d hd hdR hxS
  have hj : polyVertex (center S) r (θ0 + α) m j ∈ S.image g := by
    rw [← hg]
    exact Finset.mem_image_of_mem g hxS
  rw [hg, bce1288_dist_vertex hr]
  exact bce_equal hm hcardT hT hle hon hr hlam hj hzero

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
