module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixRule
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixFamilyHex
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixFamilyBuild
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixFamilyType
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixFamilyPair
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixFamilyRays

@[expose] public section

/-!
# n = 6 companion continuum: the level set of each mover is closed (#1204 piece W)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.30 pp. 53-54 (intervals `aa'`, `bb'`).
Subtask of #1204 (#1185 G2), conditional on the common hexagon type (`SixHexType`, piece U).

| Source | Lean name | Status |
| --- | --- | --- |
| the level set of each mover is closed | `sixLevels_isClosed` | PROVED (CONDITIONAL: `SixHexType`, the hypothesis `hU` of the stub) |
| vertices at distance `ρ` from the centre, side length `ρ`, closed edges in the circumdisc | `scl_vtx_dist`, `scl_side`, `scl_edge_dist` | PROVED |
| `ρ ≤ 2 |c - e|` for `c` on edge 0, `e` on edge 2 (Observation 5.2.6, `supUnique_dist`) | `scl_rho_le` | PROVED |
| edge incidence and the ray window as closed conditions | `sclEdge`, `sclRay`, `sclEdge_closed`, `sclRay_closed` | PROVED |
| the window of each moved point | `scl_win` | PROVED |
| levels of `a` = continuous image of a compact set of hexagon parameters | `scl_main` | PROVED |

Proof: with `M = {a, b}` (`sixFamily_pair`), `A1 = {c, d}`, `A2 = {e, e'}`, the parameters
`(o, ρ, qa, qb)` of the hexagons of `SixHexType` form the set `K` cut out by the closed edge
conditions (`supUnique_sv_eq`, `supUnique_sv_le`; conversely `hex_edge_of_ineq`), the closed ray
windows, and the bounds `|c - d| / 2 ≤ ρ ≤ 2 |c - e|`, `|o - c| ≤ 2 |c - e|`, so `K` is compact.
Every level of `a` is `|qa - z|` at a point of `K` (`sixFamily_rays` identifies the moved point on
`a`'s ray), and every point of `K` gives a companion completion (`sixFamily_build`; `qa ≠ qb`
because `a`, `b` are not on one ray, again by `sixFamily_rays`). Hence the level set is a
continuous image of a compact set, so it is closed. The hypotheses `hC`, `h4`, `hjob`, `hinf` are
used only through `sixFamily_pair`, `sixFamily_rays` and `sixFamily_build`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Every vertex `polyVertex o ρ φ 6 i` of the regular hexagon with centre `o`, circumradius `ρ ≥ 0` and phase `φ` is at distance exactly `ρ` from `o`, for every index `i`. -/
theorem scl_vtx_dist (o : P) {ρ : ℝ} (hρ : 0 ≤ ρ) (φ : ℝ) (i : ℕ) :
    dist (polyVertex o ρ φ 6 i) o = ρ := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp [polyVertex, Fin.sum_univ_two]
  have h := Real.sin_sq_add_cos_sq (φ + 2 * Real.pi * (i : ℝ) / 6)
  rw [show (ρ * Real.cos (φ + 2 * Real.pi * (i : ℝ) / 6)) ^ 2 +
      (ρ * Real.sin (φ + 2 * Real.pi * (i : ℝ) / 6)) ^ 2 = ρ ^ 2 by linear_combination ρ ^ 2 * h]
  exact Real.sqrt_sq hρ

/-- For `ρ ≥ 0`, every point `x` of edge `k` of the hexagon `(o, ρ, φ)` (`supEdge o ρ φ 6 k`) lies in the closed disc of radius `ρ` about `o`: `dist x o ≤ ρ`. Convexity of the closed ball applied to the two end vertices of the edge. -/
theorem scl_edge_dist (o : P) {ρ : ℝ} (hρ : 0 ≤ ρ) (φ : ℝ) (k : ℕ) {x : P}
    (hx : x ∈ supEdge o ρ φ 6 k) : dist x o ≤ ρ := by
  have h := (convex_closedBall o ρ).segment_subset
    (Metric.mem_closedBall.2 (scl_vtx_dist o hρ φ k).le)
    (Metric.mem_closedBall.2 (scl_vtx_dist o hρ φ (k + 1)).le) hx
  exact Metric.mem_closedBall.1 h

/-- For `ρ ≥ 0`, the side of the regular hexagon `(o, ρ, φ)` has length `ρ`: the vertices `0` and `1` are at distance `ρ`. -/
theorem scl_side (o : P) {ρ : ℝ} (hρ : 0 ≤ ρ) (φ : ℝ) :
    dist (polyVertex o ρ φ 6 0) (polyVertex o ρ φ 6 1) = ρ := by
  rw [hex_vtx_eq o ρ φ 0 φ (by push_cast; ring),
    hex_vtx_eq o ρ φ 1 (φ + Real.pi / 3) (by push_cast; ring), dist_add_left,
    EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.cos_add, Real.sin_add, Real.cos_pi_div_three,
    Real.sin_pi_div_three, Real.dist_eq, sq_abs]
  have h := Real.sin_sq_add_cos_sq φ
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  conv_rhs => rw [← Real.sqrt_sq hρ]
  congr 1
  linear_combination ρ ^ 2 * h +
      (ρ ^ 2 / 4) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) * h3

/-- For `ρ > 0`, if `c` lies on edge 0 and `e` on edge 2 of the hexagon `(o, ρ, φ)`, then `ρ ≤ 2 * dist c e`. Uses the distance bound of Observation 5.2.6 (`supUnique_dist`) from both end vertices of edge 0 to `e`, the side length `scl_side` and the triangle inequality. -/
theorem scl_rho_le (o : P) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) {c e : P}
    (hc : c ∈ supEdge o ρ φ 6 0) (he : e ∈ supEdge o ρ φ 6 2) : ρ ≤ 2 * dist c e := by
  have h0 := (supUnique_dist o φ (by norm_num) (by norm_num) hρ (k := 0) (l := 2) (by norm_num)
    (by norm_num) hc (left_mem_segment ℝ _ _) he).1
  have h1 := (supUnique_dist o φ (by norm_num) (by norm_num) hρ (k := 0) (l := 2) (by norm_num)
    (by norm_num) hc (right_mem_segment ℝ _ _) he).1
  have hs := scl_side o hρ.le φ
  have ht := dist_triangle (polyVertex o ρ φ 6 0) c (polyVertex o ρ φ 6 (0 + 1))
  rw [dist_comm _ c] at ht
  simp only [zero_add] at h1 ht
  linarith

/-- The incidence "`x` lies on edge `k` of the hexagon `(o, ρ, φ)`" as a set of `(o, ρ, x)`. -/
def sclEdge (φ : ℝ) (k : ℕ) : Set (P × ℝ × P) :=
  {v | inner ℝ (v.2.2 - v.1) (polyEdgesNormal φ 6 k) = v.2.1 * Real.cos (Real.pi / (6 : ℕ)) ∧
    inner ℝ (v.2.2 - v.1) (polyEdgesNormal φ 6 (k + 1)) ≤ v.2.1 * Real.cos (Real.pi / (6 : ℕ)) ∧
    inner ℝ (v.2.2 - v.1) (polyEdgesNormal φ 6 (k + 5)) ≤ v.2.1 * Real.cos (Real.pi / (6 : ℕ))}

/-- The incidence set `sclEdge φ k` is closed in `P × ℝ × P`: it is the intersection of one closed equation and two closed inequalities between continuous functions of `(o, ρ, x)`. -/
theorem sclEdge_closed (φ : ℝ) (k : ℕ) : IsClosed (sclEdge φ k) := by
  show IsClosed ({v : P × ℝ × P | inner ℝ (v.2.2 - v.1) (polyEdgesNormal φ 6 k) =
      v.2.1 * Real.cos (Real.pi / (6 : ℕ))} ∩
    ({v : P × ℝ × P | inner ℝ (v.2.2 - v.1) (polyEdgesNormal φ 6 (k + 1)) ≤
      v.2.1 * Real.cos (Real.pi / (6 : ℕ))} ∩
    {v : P × ℝ × P | inner ℝ (v.2.2 - v.1) (polyEdgesNormal φ 6 (k + 5)) ≤
      v.2.1 * Real.cos (Real.pi / (6 : ℕ))}))
  exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))

/-- For `ρ > 0`, a point `x` of edge `k` of the hexagon `(o, ρ, φ)` gives `(o, ρ, x) ∈ sclEdge φ k` (from `supUnique_sv_eq` and `supUnique_sv_le`). -/
theorem sclEdge_of_mem {o : P} {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) (k : ℕ) {x : P}
    (hx : x ∈ supEdge o ρ φ 6 k) : (o, ρ, x) ∈ sclEdge φ k :=
  ⟨supUnique_sv_eq o ρ φ 6 k hx, supUnique_sv_le o φ (by norm_num) hρ (k + 1) k hx,
    supUnique_sv_le o φ (by norm_num) hρ (k + 5) k hx⟩

/-- Converse of `sclEdge_of_mem`: for `ρ > 0`, `(o, ρ, x) ∈ sclEdge φ k` implies `x ∈ supEdge o ρ φ 6 k` (by `hex_edge_of_ineq`). -/
theorem mem_of_sclEdge {o : P} {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) (k : ℕ) {x : P}
    (h : (o, ρ, x) ∈ sclEdge φ k) : x ∈ supEdge o ρ φ 6 k :=
  hex_edge_of_ineq o hρ φ k h.1 h.2.1 h.2.2

/-- The points of the ray of `a` from `z` in the window `[R/3, R]`. -/
def sclRay (z a : P) (R : ℝ) : Set P :=
  {q | q - z = (dist q z / dist a z) • (a - z) ∧ R / 3 ≤ dist q z ∧ dist q z ≤ R}

/-- The ray window `sclRay z a R` is closed: it is cut out by one closed equation and two closed inequalities in `q`. -/
theorem sclRay_closed (z a : P) (R : ℝ) : IsClosed (sclRay z a R) := by
  show IsClosed ({q : P | q - z = (dist q z / dist a z) • (a - z)} ∩
    ({q : P | R / 3 ≤ dist q z} ∩ {q : P | dist q z ≤ R}))
  exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))

/-- If `R > 0`, `k > 0`, `q - z = k • (a - z)` and `R / 3 ≤ dist q z ≤ R`, then `q ∈ sclRay z a R`. The scalar `k` equals `dist q z / dist a z`. -/
theorem scl_ray_of {z a q : P} {k R : ℝ} (hR : 0 < R) (hk : 0 < k) (he : q - z = k • (a - z))
    (hlo : R / 3 ≤ dist q z) (hhi : dist q z ≤ R) : q ∈ sclRay z a R := by
  have hn : dist q z = k * dist a z := by
    rw [dist_eq_norm, he, norm_smul, Real.norm_of_nonneg hk.le, dist_eq_norm]
  have ha : dist a z ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hn
    linarith
  refine ⟨?_, hlo, hhi⟩
  rw [hn, mul_div_cancel_right₀ _ ha]
  exact he

/-- For `R > 0`, a point `q` of `sclRay z a R` satisfies `q ≠ z`, has positive ratio `dist q z / dist a z`, and keeps the ray equation and window bounds `R / 3 ≤ dist q z ≤ R`. -/
theorem scl_ray_pos {z a q : P} {R : ℝ} (hR : 0 < R) (h : q ∈ sclRay z a R) :
    q ≠ z ∧ 0 < dist q z / dist a z ∧ q - z = (dist q z / dist a z) • (a - z) ∧
      R / 3 ≤ dist q z ∧ dist q z ≤ R := by
  obtain ⟨he, hlo, hhi⟩ := h
  have hq : 0 < dist q z := by linarith
  have ha : 0 < dist a z := by
    refine lt_of_le_of_ne dist_nonneg fun h0 => ?_
    rw [← h0, div_zero, zero_smul, sub_eq_zero] at he
    rw [he, dist_self] at hq
    exact lt_irrefl _ hq
  exact ⟨dist_pos.1 hq, div_pos hq ha, he, hlo, hhi⟩

/-- A moved point of a radial completion that is not on the ray of `b` is the image of `a`: it
lies on `a`'s ray in the window. -/
theorem scl_win {S M T : Finset P} {a b qa : P} (hM : M = {a, b})
    (hT : T ∈ radialCompletions S M) (hq : qa ∈ T \ (S \ M))
    (hnb : ¬ OnRay (center S) b qa) :
    ∃ k : ℝ, 0 < k ∧ qa - center S = k • (a - center S) ∧
      radius S / 3 ≤ dist qa (center S) ∧ dist qa (center S) ≤ radius S := by
  obtain ⟨-, g, -, hTg, hfix, hmv⟩ := hT
  obtain ⟨hqT, hqn⟩ := Finset.mem_sdiff.1 hq
  rw [hTg, Finset.mem_image] at hqT
  obtain ⟨x, hxS, rfl⟩ := hqT
  by_cases hxM : x ∈ M
  · have hxM' := hxM
    rw [hM] at hxM'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxM'
    rcases hxM' with rfl | rfl
    · exact hmv x hxM
    · exfalso
      obtain ⟨k, hk, he, -⟩ := hmv x hxM
      exact hnb ⟨k, hk.le, by rw [← he]; abel⟩
  · exact absurd (Finset.mem_sdiff.2 ⟨hxS, hxM⟩) (hfix x hxS hxM ▸ hqn)

/-- The level set of the mover `a` is closed (`M = {a, b}`). -/
theorem scl_main {S M : Finset P} {dir : Bool} (h6 : S.card = 6) (hC : ¬ IsCoRadial S)
    (h4 : ucfClass S = 4) (hjob : cautiousJob stdWalker stdFinish S = some (dir, M))
    (hinf : ¬ (radialCompletions S M).Finite) {a b : P} (hab : a ≠ b) (hM : M = {a, b})
    {φ0 : ℝ} {A1 A2 : Finset P} (hU : SixHexType S M φ0 A1 A2) :
    IsClosed (sixLevels S M a) := by
  obtain ⟨hA1, hA2, hA, hTy⟩ := hU
  by_cases hne : (sixLevels S M a).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    exact isClosed_empty
  have hrad := fun {T : Finset P} (hT : T ∈ sixCompanion S M) =>
    sixFamily_rays h6 hC h4 hjob hinf hab hM hT
  have hMba : M = {b, a} := hM.trans (Finset.pair_comm a b)
  obtain ⟨u0, T0, hT0, p0, hp0, hpz, hpa, -⟩ := hne
  obtain ⟨qa0, qb0, hd0, hqa0z, -, -, hqb0, hnaqb0, hnbqa0⟩ := hrad hT0
  have hR : 0 < radius S := by
    obtain ⟨k, -, -, -, hhi⟩ := scl_win hM hT0.1 (by rw [hd0]; simp) hnbqa0
    exact lt_of_lt_of_le (dist_pos.2 hqa0z) hhi
  have hsep : ∀ s t : ℝ, 0 < s → 0 < t → s • (a - center S) ≠ t • (b - center S) := by
    intro s t hs ht heq
    obtain ⟨t0, ht0, hqb0e⟩ := hqb0
    refine hnaqb0 ⟨t0 * s / t, by positivity, ?_⟩
    rw [hqb0e, show t0 * s / t = (t0 / t) * s by ring, mul_smul, heq, smul_smul,
      div_mul_cancel₀ _ ht.ne']
  obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.1 hA1
  obtain ⟨e, e', -, rfl⟩ := Finset.card_eq_two.1 hA2
  obtain ⟨K, hKdef⟩ : ∃ K : Set (P × ℝ × P × P), K =
      {w | dist c d / 2 ≤ w.2.1} ∩ ({w | w.2.1 ≤ 2 * dist c e} ∩
      ({w | dist w.1 c ≤ 2 * dist c e} ∩
      ((⋂ x ∈ ({c, d} : Finset P), {w | (w.1, w.2.1, x) ∈ sclEdge φ0 0}) ∩
      ((⋂ x ∈ ({e, e'} : Finset P), {w | (w.1, w.2.1, x) ∈ sclEdge φ0 2}) ∩
      ({w | (w.1, w.2.1, w.2.2.1) ∈ sclEdge φ0 4} ∩
      ({w | (w.1, w.2.1, w.2.2.2) ∈ sclEdge φ0 4} ∩
      ({w | w.2.2.1 ∈ sclRay (center S) a (radius S)} ∩
      {w | w.2.2.2 ∈ sclRay (center S) b (radius S)}))))))) := ⟨_, rfl⟩
  have hK : IsClosed K := by
    rw [hKdef]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))))))
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_biInter fun x _ => (sclEdge_closed φ0 0).preimage (by fun_prop)
    · exact isClosed_biInter fun x _ => (sclEdge_closed φ0 2).preimage (by fun_prop)
    · exact (sclEdge_closed φ0 4).preimage (by fun_prop)
    · exact (sclEdge_closed φ0 4).preimage (by fun_prop)
    · exact (sclRay_closed _ _ _).preimage (by fun_prop)
    · exact (sclRay_closed _ _ _).preimage (by fun_prop)
  have hbox : IsCompact (Metric.closedBall c (2 * dist c e) ×ˢ
      (Set.Icc (dist c d / 2) (2 * dist c e) ×ˢ
        (Metric.closedBall (center S) (radius S) ×ˢ Metric.closedBall (center S) (radius S)))) :=
    (isCompact_closedBall _ _).prod (isCompact_Icc.prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hsub : K ⊆ Metric.closedBall c (2 * dist c e) ×ˢ
      (Set.Icc (dist c d / 2) (2 * dist c e) ×ˢ
        (Metric.closedBall (center S) (radius S) ×ˢ Metric.closedBall (center S) (radius S))) := by
    intro w hw
    rw [hKdef] at hw
    obtain ⟨h1, h2, h3, -, -, -, -, h8, h9⟩ := hw
    simp only [Set.mem_prod, Metric.mem_closedBall, Set.mem_Icc]
    exact ⟨h3, ⟨h1, h2⟩, h8.2.2, h9.2.2⟩
  have hKc : IsCompact K := hbox.of_isClosed_subset hK hsub
  have hlev : sixLevels S M a = (fun w : P × ℝ × P × P => dist w.2.2.1 (center S)) '' K := by
    ext u
    constructor
    · rintro ⟨T, hT, p, hp, -, hpa, rfl⟩
      obtain ⟨o, ρ, hMS, h1e, h2e, hmv⟩ := hTy T hT
      obtain ⟨qa, qb, hd, -, -, -, -, hnaqb, hnbqa⟩ := hrad hT
      have hρ : 0 < ρ := hMS.1
      have hpq : p = qa := by
        rw [hd] at hp
        rcases Finset.mem_insert.1 hp with h | h
        · exact h
        · rw [Finset.mem_singleton.1 h] at hpa
          exact absurd hpa hnaqb
      subst hpq
      refine ⟨(o, ρ, p, qb), ?_, rfl⟩
      have hqa : p ∈ T \ (S \ M) := by rw [hd]; simp
      have hqb : qb ∈ T \ (S \ M) := by rw [hd]; simp
      have hc0 := h1e c (by simp)
      have hd0 := h1e d (by simp)
      have he2 := h2e e (by simp)
      have hco := scl_edge_dist o hρ.le φ0 0 hc0
      have hdo := scl_edge_dist o hρ.le φ0 0 hd0
      have hρe := scl_rho_le o hρ φ0 hc0 he2
      obtain ⟨ka, hka, hkae, hlo, hhi⟩ := scl_win hM hT.1 hqa hnbqa
      obtain ⟨kb, hkb, hkbe, hlob, hhib⟩ := scl_win hMba hT.1 hqb hnaqb
      rw [hKdef]
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨?_, hρe, ?_, Set.mem_iInter₂.2 fun x hx => sclEdge_of_mem hρ φ0 0 (h1e x hx),
        Set.mem_iInter₂.2 fun x hx => sclEdge_of_mem hρ φ0 2 (h2e x hx),
        sclEdge_of_mem hρ φ0 4 (hmv p hqa), sclEdge_of_mem hρ φ0 4 (hmv qb hqb),
        scl_ray_of hR hka hkae hlo hhi, scl_ray_of hR hkb hkbe hlob hhib⟩
      · have := dist_triangle_right c d o
        linarith
      · rw [dist_comm]
        linarith
    · rintro ⟨⟨o, ρ, qa, qb⟩, hw, rfl⟩
      rw [hKdef] at hw
      obtain ⟨hw1, -, -, hw4, hw5, hw6, hw7, hw8, hw9⟩ := hw
      have hw1' : dist c d / 2 ≤ ρ := hw1
      have hρ : 0 < ρ := lt_of_lt_of_le (by have := dist_pos.2 hcd; linarith) hw1'
      obtain ⟨hqaz, hka, hkae, hlo, hhi⟩ := scl_ray_pos hR hw8
      obtain ⟨-, hkb, hkbe, hlob, hhib⟩ := scl_ray_pos hR hw9
      have hqab : qa ≠ qb := by
        intro h
        apply hsep _ _ hka hkb
        rw [← hkae, ← hkbe, h]
      obtain ⟨hTc, hdiff⟩ := sixFamily_build h6 hC h4 hjob hinf hab hM hA1 hA2 hA hρ hqab
        (fun x hx => mem_of_sclEdge hρ φ0 0 (Set.mem_iInter₂.1 hw4 x hx))
        (fun x hx => mem_of_sclEdge hρ φ0 2 (Set.mem_iInter₂.1 hw5 x hx))
        (mem_of_sclEdge hρ φ0 4 hw6) (mem_of_sclEdge hρ φ0 4 hw7)
        ⟨_, hka, hkae, hlo, hhi⟩ ⟨_, hkb, hkbe, hlob, hhib⟩
      show dist qa (center S) ∈ sixLevels S M a
      exact ⟨_, hTc, qa, by rw [hdiff]; simp, hqaz, ⟨_, hka.le, by rw [← hkae]; abel⟩, rfl⟩
  rw [hlev]
  exact (hKc.image (by fun_prop)).isClosed

/-- Under `SixHexType S M φ0 A1 A2` (hypothesis `hU`) and the standing hypotheses on the six-point set `S`, the level set `sixLevels S M m` of each mover `m ∈ M` is closed. Obtained from `scl_main` after identifying `M = {a, b}` with `sixFamily_pair`. -/
theorem sixLevels_isClosed {S M : Finset P} {dir : Bool} (h6 : S.card = 6) (hC : ¬ IsCoRadial S)
    (h4 : ucfClass S = 4) (hjob : cautiousJob stdWalker stdFinish S = some (dir, M))
    (hinf : ¬ (radialCompletions S M).Finite)
    {φ0 : ℝ} {A1 A2 : Finset P} (hU : SixHexType S M φ0 A1 A2) {m : P} (hm : m ∈ M) :
    IsClosed (sixLevels S M m) := by
  obtain ⟨a, -, b, -, hab, hM⟩ := sixFamily_pair h6 hC h4 hjob hinf
  have hm' : m = a ∨ m = b := by
    rw [hM] at hm
    simpa using hm
  rcases hm' with rfl | rfl
  · exact scl_main h6 hC h4 hjob hinf hab hM hU
  · exact scl_main h6 hC h4 hjob hinf hab.symm (hM.trans (Finset.pair_comm _ _)) hU

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
