module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.TssThetaEqCw
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrSedSub
public import MobilityMatters.Survey.UniformCircleFormation.Shared.TargetPoly
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrCplxNe
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrSedSuper
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrMove
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrDistSq
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleTargetSymUnique
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.AuConcSymm
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupAuPolySubset
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupAccNormPolar

@[expose] public section

/-!
# Uniqueness of asymmetric point-target correspondences

Source: Flocchini2017Uniform.arxiv.pdf, §4.1, pp. 25–26 (first and second cases of the
point-target correspondence: no axis of symmetry in `S'`) and Remark 4.1.13 (uniqueness).
Subtask of #967 (task #1062).

Proof. Write `T = primeSet S`. `T` lies on `SEC(S)` and contains `E(S)`, so `SED(T) = SED(S)`
and every clockwise gap of `T` is at most `π` (otherwise the centre could move towards all of
`T`, `au_gap_le`). Hence the angle sequences are the clockwise gaps (`au_theta_gap`), and:
* equal `α` sequences make two points concordant: the gap sequence is periodic under the shift,
  so the partial gap sums satisfy `G(i + k) = G(i) + G(k)` and `G(i + n) = G(i) + 2π`, whence
  `n·G(k) = 2πk` (`au_conc_of_alpha`);
* `α^(x) = β^(y)` gives a reflection of `T` onto itself, i.e. an axis (`au_axis_of_beta`);
so in an axis-free `T`, equal `μ` means concordant (`au_conc_of_mu`). An order isomorphism onto a
regular polygon centred at `c` that fixes `y` fixes every point concordant with `y` (`au_fix`).
In both cases the two chosen classes have points of equal `μ` (both are minimal), so following
concordances from a fixed point of `τ'₁` reaches a fixed point of `τ'₂` that `τ'₁` also fixes
(in the second case the chosen class meets `E(S)`: the class of a point of `E(S)` has positive
weight, so every heaviest class meets `E(S)`). The two polygons then share a vertex and coincide,
and `σ` (fixed on `E(S)`) and `τ'` (fixed at the common point) agree along the clockwise orbits.
The hypothesis `hP` of the fixed statement is not needed by this proof.

Helpers copied (renamed, private) for the import ruling of #967: polar points, reflection and
SED lemmas from `AsyncCircleTargetSymNoAxisPt`. Not copies but applications of shared lemmas: the
polygon SED (`au_norm_polar`, `au_sum_cos_sin`, `au_poly_norm`, `au_poly_center`, of
`Shared/DupAccNormPolar`) and `θ = cw` for `cw ≤ π` (of `Shared/TssThetaEqCw`). The point `auPoint` is an abbreviation of `tpPoint`, and `auDistSq` and the polar-point and polygon facts `auPoint_dist/arg/of_dist/period/cw`, `auPoly_mem/circle/step` are thin applications of `tpDistSq`, `tpPoint_*`, `tpPoly_*` of `Shared/TargetPoly` (shared with `AsyncCircleTargetSymNoAxisPt`). The polygon-phase lemma is `ucf_poly_eq` of `Shared/DupAuPolySubset`.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 p. 25, concordance (equal `μ`, no axis ⇒ concordant) | `au_conc_of_mu` (private) | PROVED |
| §4.1 p. 25, polygon correspondence fixes concordant points | `au_fix` (private) | PROVED |
| Remark 4.1.13 p. 26, axis-free cases | `target_eq_of_isTargetMap_noAxis` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- The point at polar coordinates `r` and `a` about the centre `c`: `c` shifted by `r * Real.cos a` in the first coordinate and `r * Real.sin a` in the second. No hypothesis on `r` or `a` is imposed. -/
noncomputable abbrev auPoint (c : P) (r a : ℝ) : P :=
  tpPoint c r a

/-- The squared distance between `x` and `y` is the sum of the squares of the two coordinates of `x - y`. -/
private theorem auDistSq (x y : P) :
    dist x y ^ 2 = ((x - y).ofLp 0)^2 + ((x - y).ofLp 1)^2 :=
  tpDistSq x y

/-- Under `0 ≤ r`, the point `auPoint c r a` lies at distance exactly `r` from `c`, for every angle `a`. -/
private theorem auPoint_dist (c : P) {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    dist (auPoint c r a) c = r :=
  tpPoint_dist c hr a

/-- Under `0 < r`, the argument of `auPoint c r a` about `c` is `a` reduced modulo `2 * Real.pi` into the half-open interval `(-Real.pi, Real.pi]`, via `toIocMod Real.two_pi_pos (-Real.pi) a`. -/
private theorem auPoint_arg (c : P) {r : ℝ} (hr : 0 < r) (a : ℝ) :
    argAt c (auPoint c r a) = toIocMod Real.two_pi_pos (-Real.pi) a :=
  tpPoint_arg c hr a

/-- If `dist x c = r`, then `x` is recovered from its own distance and argument about `c`: `auPoint c r (argAt c x) = x`. No sign hypothesis on `r` is needed beyond the given distance equality. -/
private theorem auPoint_of_dist {c x : P} {r : ℝ} (h : dist x c = r) :
    auPoint c r (argAt c x) = x :=
  tpPoint_of_dist h

/-- `auPoint` is periodic in its angle with period `2 * Real.pi`: shifting `a` by any integer multiple `k • (2 * Real.pi)` leaves the point unchanged, for all `c`, `r`, `a` and `k : ℤ`. -/
private theorem auPoint_period (c : P) (r a : ℝ) (k : ℤ) :
    auPoint c r (a + k • (2 * Real.pi)) = auPoint c r a :=
  tpPoint_period c r a k

/-- Cutting the angle difference `b - a` down to `[0, 2 * Real.pi)` with `toIcoMod Real.two_pi_pos 0` does not change the point: `auPoint c r (b - toIcoMod Real.two_pi_pos 0 (b - a)) = auPoint c r a`. -/
private theorem auPoint_cut (c : P) (r a b : ℝ) :
    auPoint c r (b - toIcoMod Real.two_pi_pos 0 (b - a)) = auPoint c r a := by
  rw [← self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 (b - a)]
  rw [show b - (b - a - toIcoDiv Real.two_pi_pos 0 (b - a) • (2 * Real.pi)) =
    a + toIcoDiv Real.two_pi_pos 0 (b - a) • (2 * Real.pi) by ring, auPoint_period]

/-- Under `0 < r`, the clockwise angle from `auPoint c r a` to `auPoint c r b` about `c` is `a - b` reduced modulo `2 * Real.pi` into `[0, 2 * Real.pi)`, via `toIcoMod Real.two_pi_pos 0 (a - b)`. -/
private theorem auPoint_cw (c : P) {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    cw c (auPoint c r a) (auPoint c r b) = toIcoMod Real.two_pi_pos 0 (a - b) :=
  tpPoint_cw c hr a b

/-- The squared chord length between the polar points of angles `a` and `b` on the circle of radius `r` about `c` is `2 * r^2 * (1 - Real.cos (a - b))`. -/
private theorem auPoint_dist_sq (c : P) (r a b : ℝ) :
    dist (auPoint c r a) (auPoint c r b) ^ 2 = 2 * r^2 * (1 - Real.cos (a - b)) := by
  rw [auDistSq, Real.cos_sub]
  simp [auPoint, tpPoint]
  linear_combination r^2 * Real.sin_sq_add_cos_sq a + r^2 * Real.sin_sq_add_cos_sq b

/-- Under `0 < u`, reflecting `auPoint c r a` in the axis through `c` in the direction of `auPoint 0 u b` (a nonzero vector of length `u` at angle `b`) gives the polar point of the reflected angle `2*b - a` on the same circle of radius `r` about `c`. -/
private theorem auReflect_point (c : P) {u : ℝ} (hu : 0 < u) (r a b : ℝ) :
    reflect c (auPoint 0 u b) (auPoint c r a) = auPoint c r (2*b - a) := by
  have hdd : dot (auPoint 0 u b) (auPoint 0 u b) = u ^ 2 := by
    simp [dot, auPoint, tpPoint]
    nlinarith [congrArg (fun t => u^2*t) (Real.sin_sq_add_cos_sq b)]
  have hd : dot (auPoint c r a - c) (auPoint 0 u b) = r*u*Real.cos (a-b) := by
    simp [auPoint, tpPoint, dot, Real.cos_sub]
    ring
  rw [reflect, hdd, hd, show 2 * (r * u * Real.cos (a - b)) / u^2 =
    2*r*Real.cos (a-b)/u by field_simp]
  rw [show 2*b-a = b+(b-a) by ring]
  ext i
  fin_cases i
  · simp [auPoint, tpPoint, Real.cos_add, Real.sin_sub, Real.cos_sub]
    field_simp
    linear_combination r * Real.cos a * Real.sin_sq_add_cos_sq b
  · simp [auPoint, tpPoint, Real.sin_add, Real.sin_sub, Real.cos_sub]
    field_simp
    linear_combination r * Real.sin a * Real.sin_sq_add_cos_sq b

/-- The clockwise cut from `x` back to the angle `a` about `c`: `a - argAt c x` reduced modulo `2 * Real.pi` into `[0, 2 * Real.pi)`. -/
noncomputable def auCut (c : P) (a : ℝ) (x : P) : ℝ :=
  toIcoMod Real.two_pi_pos 0 (a - argAt c x)

/-- If `dist x c = r`, then starting from the angle `a` and cutting back by `auCut c a x` recovers `x`: `auPoint c r (a - auCut c a x) = x`. -/
private theorem auCut_rep {c x : P} {r : ℝ} (hx : dist x c = r) (a : ℝ) :
    auPoint c r (a - auCut c a x) = x :=
  (auPoint_cut _ _ _ _).trans (auPoint_of_dist hx)

/-- If every `x ∈ A` is at the same distance `r` from `center A`, then `A` is not `IsCoRadial`: two distinct points of `A` on the same ray from `center A` would have the same norm from it, hence would be equal. No sign hypothesis on `r` is needed. -/
private theorem auCircle_nonCoRad {A : Finset P} {r : ℝ}
    (hA : ∀ x ∈ A, dist x (center A) = r) : ¬ IsCoRadial A := by
  rintro ⟨x, hx, y, hy, hne, hray⟩
  apply hne
  exact sub_left_injective (hray.eq_of_norm_eq (by rw [← dist_eq_norm, ← dist_eq_norm, hA x hx, hA y hy]))

/-- If `A` is not `IsCoRadial` and `a ∈ A`, then the clockwise orbit `cwSeq A a` visits every point of `A`: for each `x ∈ A` there is an index `i < A.card` with `cwSeq A a i = x`. -/
private theorem auCover_range {A : Finset P} (hC : ¬ IsCoRadial A) {a : P} (ha : a ∈ A) :
    ∀ x ∈ A, ∃ i < A.card, cwSeq A a i = x :=
  naCover_range hC ha

/-- For `x ∈ A`, the number of points of `A` with `f`-value strictly below `f x` is strictly smaller than the number with `f`-value strictly below `f y` if and only if `f x < f y`. Only membership of `x` in `A` is assumed; `y` need not lie in `A`. -/
private theorem auRank_lt {A : Finset P} {f : P → ℝ} {x y : P} (hx : x ∈ A) :
    (A.filter fun z => f z < f x).card < (A.filter fun z => f z < f y).card ↔ f x < f y :=
  naRank_lt hx

/-- Expanding the squared distance from `x` to the point obtained by moving `c` by `t • d`: `dist x (c + t • d) ^ 2 = dist x c ^ 2 - 2 * t * dot d (x - c) + t ^ 2 * dot d d`. No hypothesis on `t` or `d` is imposed. -/
private theorem au_dist_sq (x c d : P) (t : ℝ) :
    dist x (c + t • d) ^ 2 = dist x c ^ 2 - 2 * t * dot d (x - c) + t ^ 2 * dot d d := by
  exact ucf_dist_sq_add_smul x c d t

/-- The dot product of a point with itself is nonnegative: `dot d d` is the sum of the squares of the two coordinates of `d`. -/
private theorem au_dot_self_nonneg (d : P) : 0 ≤ dot d d := by
  unfold dot; nlinarith [mul_self_nonneg (d.ofLp 0), mul_self_nonneg (d.ofLp 1)]

/-- Moving the centre of a smallest enclosing disk towards every point on its circle is
impossible. -/
private theorem au_move {S : Finset P} {c d : P} {r : ℝ} (h : IsSED S c r)
    (hd : ∀ e ∈ S, dist e c = r → 0 < dot d (e - c)) : False := by
  exact ucf_move h hd

/-- A smallest enclosing disk is already the smallest enclosing disk of the points on its circle. -/
private theorem au_sed_sub {S E : Finset P} {c : P} {r : ℝ} (h : IsSED S c r) (hE : E ⊆ S)
    (hEall : ∀ x ∈ S, dist x c = r → x ∈ E) : IsSED E c r :=
  ucf_sed_sub h hE hEall

/-- `E(S)` determines `SED(S)`: any set between `E(S)` and `SED(S)` has the same disk. -/
private theorem au_sed_super {S T : Finset P} (hS : S.Nonempty) (hE : extPts S ⊆ T)
    (hT : ∀ t ∈ T, dist t (center S) ≤ radius S) : IsSED T (center S) (radius S) :=
  ucf_sed_super (su_isSED_center hS) hE hT

/-- For `0 < n`, a point `x` lies in the vertex set `(Finset.range n).image (polyVertex c r a n)` if and only if `x = auPoint c r (a + (k : ℝ) * (2 * Real.pi / n))` for some integer `k`. No hypothesis on `r` or `a` is imposed. -/
private theorem auPoly_mem {c x : P} {r a : ℝ} {n : ℕ} (hn : 0 < n) :
    x ∈ (Finset.range n).image (polyVertex c r a n) ↔
      ∃ k : ℤ, x = auPoint c r (a + (k : ℝ) * (2*Real.pi/n)) :=
  tpPoly_mem hn

/-- If `0 ≤ r` and `x` is a vertex of the regular `n`-gon `polyVertex c r a n`, then `x` lies on the circle of radius `r` about `c`: `dist x c = r`. -/
private theorem auPoly_circle {c x : P} {r a : ℝ} (hr : 0 ≤ r) {n : ℕ}
    (hx : x ∈ (Finset.range n).image (polyVertex c r a n)) : dist x c = r :=
  tpPoly_circle hr hx

/-- If `0 < r`, `2 ≤ n`, the vertex set `(Finset.range n).image (polyVertex c r a n)` has centre `c`, and `x` is one of its vertices, then the clockwise angle from `x` to its clockwise successor `cwNext` in that vertex set, about `c`, is exactly one polygon step `2 * Real.pi / n`. -/
private theorem auPoly_step {c : P} {r a : ℝ} (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n)
    (hc : center ((Finset.range n).image (polyVertex c r a n)) = c) {x : P}
    (hx : x ∈ (Finset.range n).image (polyVertex c r a n)) :
    cw c x (cwNext ((Finset.range n).image (polyVertex c r a n)) x) = 2*Real.pi/n :=
  tpPoly_step hr hn hc hx


/-! ## The closest point and target start the same clockwise order -/

/-- If `f` is a bijection from `A` onto `B` in the sense of `Set.BijOn f (A : Set P) (B : Set P)`, then the image of `A` under `f` is exactly `B`. -/
private theorem auImage_bij {A B : Finset P} {f : P → P} (h : Set.BijOn f (A : Set P) (B : Set P)) :
    A.image f = B :=
  naImage_bij h

/-- If `f` is a bijection from `A` onto `B` in the sense of `Set.BijOn f (A : Set P) (B : Set P)`, then `A` and `B` have the same cardinality. -/
private theorem auCard_bij {A B : Finset P} {f : P → P} (h : Set.BijOn f (A : Set P) (B : Set P)) :
    A.card = B.card := by
  rw [← auImage_bij h, Finset.card_image_of_injOn h.injOn]

open Classical in
/-- If `S` is `IsValid`, then its smallest-enclosing-disk radius is positive (`0 < radius S`) and every point of `primeSet S` lies on that circle: `dist x (center S) = radius S` for all `x ∈ primeSet S`. -/
private theorem auPrime_circle {S : Finset P} (hS : IsValid S) :
    0 < radius S ∧ ∀ x ∈ primeSet S, dist x (center S) = radius S :=
  naPrime_circle hS

/-- Thin application of `ucf_norm_polar` (`Shared/DupAccNormPolar`): for `0 ≤ r`, the polar displacement `!₂[r * Real.cos s, r * Real.sin s]` from `c` has norm `r`, for every angle `s`. -/
private theorem au_norm_polar (c : P) {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    ‖c + !₂[r * Real.cos s, r * Real.sin s] - c‖ = r :=
  ucf_norm_polar c hr s


/-- Thin application of `ucf_sum_cos_sin` (`Shared/DupAccNormPolar`): for `1 < n`, the cosines and sines of the angles `φ + 2 * Real.pi * j / n` for `j ∈ Finset.range n` each sum to `0`. -/
private theorem au_sum_cos_sin (φ : ℝ) {n : ℕ} (hn : 1 < n) :
    ∑ j ∈ Finset.range n, Real.cos (φ + 2 * Real.pi * j / n) = 0 ∧
      ∑ j ∈ Finset.range n, Real.sin (φ + 2 * Real.pi * j / n) = 0 :=
  ucf_sum_cos_sin φ hn


/-- Thin application of `ucf_poly_norm` (`Shared/DupAccNormPolar`): for `0 ≤ r`, every vertex `polyVertex c r φ n j` lies at norm `r` from `c`. No hypothesis on `φ`, `n` or `j` is imposed. -/
private theorem au_poly_norm (c : P) {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) (n j : ℕ) :
    ‖polyVertex c r φ n j - c‖ = r :=
  ucf_poly_norm c hr φ n j


/-- Thin application of `ucf_poly_center` (`Shared/DupAccNormPolar`): the smallest enclosing disk of a regular polygon is its circumscribed disk. -/
private theorem au_poly_center (c : P) {r : ℝ} (hr : 0 < r) (φ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    center ((Finset.range n).image (polyVertex c r φ n)) = c ∧
      radius ((Finset.range n).image (polyVertex c r φ n)) = r :=
  ucf_poly_center c hr φ hn


/-- The angular distance equals the clockwise angle when the latter is at most `π`. Thin application of `ucf_theta_eq_cw` (`Shared/TssThetaEqCw`). -/
private theorem au_theta_eq_cw (S : Finset P) {p q : P} (hp : p ≠ center S) (hq : q ≠ center S)
    (hle : cw (center S) p q ≤ Real.pi) : theta S p q = cw (center S) p q :=
  ucf_theta_eq_cw S hp hq hle

/-- Two points `p` and `q` at the same distance `r` from `c` (`dist p c = r` and `dist q c = r`) with the same argument about `c` (`argAt c p = argAt c q`) coincide: `p = q`. No sign hypothesis on `r` is imposed. -/
private theorem au_eq_of_arg {c p q : P} {r : ℝ} (hp : dist p c = r) (hq : dist q c = r)
    (h : argAt c p = argAt c q) : p = q := by
  rw [← auPoint_of_dist hp, ← auPoint_of_dist hq, h]

/-- If `argAt c p - argAt c q` is an integer multiple of `2 * Real.pi`, then `argAt c p = argAt c q`. This uses that both arguments lie in `(-Real.pi, Real.pi]`, so the integer multiple must be `0`. -/
private theorem au_arg_eq_of_mod {c p q : P} {m : ℤ}
    (hm : argAt c p - argAt c q = m * (2 * Real.pi)) : argAt c p = argAt c q := by
  have hp1 : -Real.pi < argAt c p := Complex.neg_pi_lt_arg _
  have hp2 : argAt c p ≤ Real.pi := Complex.arg_le_pi _
  have hq1 : -Real.pi < argAt c q := Complex.neg_pi_lt_arg _
  have hq2 : argAt c q ≤ Real.pi := Complex.arg_le_pi _
  have hpi := Real.pi_pos
  have h1 : (m : ℝ) < 1 := by
    by_contra h; push Not at h; nlinarith
  have h2 : (-1 : ℝ) < m := by
    by_contra h; push Not at h; nlinarith
  have hm0 : m = 0 := by
    have : m < 1 := by exact_mod_cast h1
    have : -1 < m := by exact_mod_cast h2
    omega
  rw [hm0] at hm
  simp at hm
  linarith

/-- Two points of a circle at the same clockwise angle from a third point coincide. -/
private theorem au_eq_of_cw {c w p q : P} {r : ℝ} (hp : dist p c = r) (hq : dist q c = r)
    (h : cw c w p = cw c w q) : p = q := by
  apply au_eq_of_arg hp hq
  unfold cw at h
  obtain ⟨m, hm⟩ := (toIcoMod_eq_toIcoMod Real.two_pi_pos).1 h
  rw [zsmul_eq_mul] at hm
  exact au_arg_eq_of_mod (m := m) (by linarith)

/-- Two points of a circle at the same clockwise angle to a third point coincide. -/
private theorem au_eq_of_cw' {c w p q : P} {r : ℝ} (hp : dist p c = r) (hq : dist q c = r)
    (h : cw c p w = cw c q w) : p = q := by
  apply au_eq_of_arg hp hq
  unfold cw at h
  obtain ⟨m, hm⟩ := (toIcoMod_eq_toIcoMod Real.two_pi_pos).1 h
  rw [zsmul_eq_mul] at hm
  exact au_arg_eq_of_mod (m := -m) (by push_cast; linarith)

/-! ## The clockwise order of a regular polygon -/

/-- If `0 < r`, `2 ≤ n`, and the vertex set `(Finset.range n).image (polyVertex c r a n)` has centre `c`, then the clockwise successor `cwNext` of the vertex `auPoint c r (a + (k : ℝ) * (2 * Real.pi / n))` is the previous vertex `auPoint c r (a + ((k - 1 : ℤ) : ℝ) * (2 * Real.pi / n))`, for every integer `k`. -/
private theorem au_poly_next {c : P} {r a : ℝ} (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n)
    (hc : center ((Finset.range n).image (polyVertex c r a n)) = c) (k : ℤ) :
    cwNext ((Finset.range n).image (polyVertex c r a n))
        (auPoint c r (a + (k : ℝ) * (2 * Real.pi / n))) =
      auPoint c r (a + ((k - 1 : ℤ) : ℝ) * (2 * Real.pi / n)) := by
  have hn0 : 0 < n := by omega
  have hx : auPoint c r (a + (k : ℝ) * (2 * Real.pi / n)) ∈
      (Finset.range n).image (polyVertex c r a n) := (auPoly_mem hn0).2 ⟨k, rfl⟩
  have hy : auPoint c r (a + ((k - 1 : ℤ) : ℝ) * (2 * Real.pi / n)) ∈
      (Finset.range n).image (polyVertex c r a n) := (auPoly_mem hn0).2 ⟨k - 1, rfl⟩
  have hstep := auPoly_step hr hn hc hx
  have hd : 0 < 2 * Real.pi / (n : ℝ) := by positivity
  have hdL : 2 * Real.pi / (n : ℝ) < 2 * Real.pi := by
    have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hxy : cw c (auPoint c r (a + (k : ℝ) * (2 * Real.pi / n)))
      (auPoint c r (a + ((k - 1 : ℤ) : ℝ) * (2 * Real.pi / n))) = 2 * Real.pi / n := by
    rw [auPoint_cw c hr, show a + (k : ℝ) * (2 * Real.pi / n) -
      (a + ((k - 1 : ℤ) : ℝ) * (2 * Real.pi / n)) = 2 * Real.pi / n by push_cast; ring,
      su_tm_nonneg hd.le hdL]
  exact au_eq_of_cw (auPoly_circle hr.le (su_next_mem hx)) (auPoly_circle hr.le hy)
    (hstep.trans hxy.symm)

/-- If `0 < r`, `2 ≤ n`, and the vertex set `(Finset.range n).image (polyVertex c r a n)` has centre `c`, then the `i`-th clockwise iterate `cwSeq` starting from `auPoint c r (a + (k : ℝ) * (2 * Real.pi / n))` is `auPoint c r (a + ((k - i : ℤ) : ℝ) * (2 * Real.pi / n))`, for every integer `k` and every `i : ℕ`. -/
private theorem au_poly_seq {c : P} {r a : ℝ} (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n)
    (hc : center ((Finset.range n).image (polyVertex c r a n)) = c) (k : ℤ) (i : ℕ) :
    cwSeq ((Finset.range n).image (polyVertex c r a n))
        (auPoint c r (a + (k : ℝ) * (2 * Real.pi / n))) i =
      auPoint c r (a + ((k - i : ℤ) : ℝ) * (2 * Real.pi / n)) := by
  induction i with
  | zero => simp [cwSeq]
  | succ i ih =>
    rw [su_seq_succ, ih, au_poly_next hr hn hc]
    congr 1
    push_cast
    ring

/-- On a regular polygon, the `i`-th clockwise successor lies at clockwise angle `2πi/n`. -/
private theorem au_poly_cw {c : P} {r a : ℝ} (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n)
    (hc : center ((Finset.range n).image (polyVertex c r a n)) = c) {p : P}
    (hp : p ∈ (Finset.range n).image (polyVertex c r a n)) {i : ℕ} (hi : i < n) :
    cw c p (cwSeq ((Finset.range n).image (polyVertex c r a n)) p i) =
      2 * i * Real.pi / n := by
  have hn0 : 0 < n := by omega
  obtain ⟨k, rfl⟩ := (auPoly_mem hn0).1 hp
  rw [au_poly_seq hr hn hc k i, auPoint_cw c hr]
  have e : a + (k : ℝ) * (2 * Real.pi / n) - (a + ((k - i : ℤ) : ℝ) * (2 * Real.pi / n)) =
      2 * i * Real.pi / n := by
    push_cast; ring
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hiR : (i : ℝ) < n := by exact_mod_cast hi
  rw [e, su_tm_nonneg (by positivity)]
  rw [div_lt_iff₀ hnR]
  nlinarith [Real.pi_pos]

/-! ## Counting points clockwise -/

/-- If `A` is not `IsCoRadial` and `z ∈ A`, then, counting from `x` about `center A`, the points of `A` with clockwise angle `≤ cw (center A) x z` are exactly those with angle `< cw (center A) x z` together with `z` itself, so the first count is one more than the second. No membership hypothesis on `x` is imposed. -/
private theorem au_count_le {A : Finset P} (hC : ¬ IsCoRadial A) {x z : P} (hz : z ∈ A) :
    (A.filter fun w => cw (center A) x w ≤ cw (center A) x z).card =
      (A.filter fun w => cw (center A) x w < cw (center A) x z).card + 1 := by
  have he : (A.filter fun w => cw (center A) x w ≤ cw (center A) x z) =
      insert z (A.filter fun w => cw (center A) x w < cw (center A) x z) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hw, hle⟩
      rcases hle.lt_or_eq with h | h
      · exact Or.inr ⟨hw, h⟩
      · exact Or.inl (su_theta_inj hC hw hz h)
    · rintro (rfl | ⟨hw, h⟩)
      · exact ⟨hz, le_rfl⟩
      · exact ⟨hw, h.le⟩
  rw [he, Finset.card_insert_of_notMem]
  simp

/-- If `A` is not `IsCoRadial`, `x ∈ A` and `z ∈ A`, and exactly `k + 1` points of `A` lie at clockwise angle `≤ cw (center A) x z` from `x`, then `k < A.card` and the `k`-th clockwise iterate `cwSeq A x k` is `z`. -/
private theorem au_seq_of_count {A : Finset P} (hC : ¬ IsCoRadial A) {x z : P} (hx : x ∈ A)
    (hz : z ∈ A) {k : ℕ}
    (hk : (A.filter fun w => cw (center A) x w ≤ cw (center A) x z).card = k + 1) :
    k < A.card ∧ cwSeq A x k = z := by
  obtain ⟨i, hi, rfl⟩ := auCover_range hC hx z hz
  have hr := su_seq_rank hC hx i hi
  rw [au_count_le hC (su_seq_mem hx i), hr] at hk
  have : i = k := by omega
  subst this
  exact ⟨hi, rfl⟩

/-- If `h : IsOrderIso A B g` and `p ∈ A`, then `g` carries the clockwise orbit of `p` in `A` to the clockwise orbit of `g p` in `B`: `g (cwSeq A p i) = cwSeq B (g p) i` for every `i : ℕ`. -/
private theorem au_iso_seq {A B : Finset P} {g : P → P} (h : IsOrderIso A B g) {p : P}
    (hp : p ∈ A) (i : ℕ) : g (cwSeq A p i) = cwSeq B (g p) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [su_seq_succ, su_seq_succ, h.2 _ (su_seq_mem hp i), ih]

/-- An order isomorphism onto a regular polygon that fixes `y` fixes every point concordant
with `y`. -/
private theorem au_fix {A : Finset P} {c : P} {r φ : ℝ} {n : ℕ} {g : P → P} (hr : 0 < r)
    (hcA : center A = c) (hA : ∀ x ∈ A, dist x c = r) (hcard : A.card = n) (hn : 2 ≤ n)
    (hg : IsOrderIso A ((Finset.range n).image (polyVertex c r φ n)) g)
    {y z : P} (hy : y ∈ A) (hz : z ∈ A) (hgy : g y = y) (hyz : Concordant A y z) : g z = z := by
  have hC : ¬ IsCoRadial A := auCircle_nonCoRad (r := r) (by rw [hcA]; exact hA)
  have hcB : center ((Finset.range n).image (polyVertex c r φ n)) = c :=
    (au_poly_center c hr φ hn).1
  have hB : ∀ p ∈ (Finset.range n).image (polyVertex c r φ n), dist p c = r :=
    fun p hp => auPoly_circle hr.le hp
  have hgB : ∀ p ∈ A, g p ∈ (Finset.range n).image (polyVertex c r φ n) :=
    fun p hp => hg.1.mapsTo hp
  obtain ⟨k, hk | hk⟩ := hyz
  · obtain ⟨hkn, hkz⟩ := au_seq_of_count hC hy hz hk.2
    have h1 : g z = cwSeq ((Finset.range n).image (polyVertex c r φ n)) y k := by
      rw [← hkz, au_iso_seq hg hy k, hgy]
    have hyB : y ∈ (Finset.range n).image (polyVertex c r φ n) := hgy ▸ hgB y hy
    apply au_eq_of_cw (w := y) (hB _ (hgB z hz)) (hA z hz)
    rw [h1, au_poly_cw hr hn hcB hyB (hcard ▸ hkn), ← hcA, hk.1, hcard]
  · obtain ⟨hkn, hky⟩ := au_seq_of_count hC hz hy hk.2
    have h1 : cwSeq ((Finset.range n).image (polyVertex c r φ n)) (g z) k = y := by
      rw [← au_iso_seq hg hz k, hky, hgy]
    have e1 : cw c (g z) y = 2 * k * Real.pi / n := by
      have := au_poly_cw hr hn hcB (hgB z hz) (hcard ▸ hkn)
      rwa [h1] at this
    have e2 : cw c z y = 2 * k * Real.pi / n := by
      rw [← hcA, hk.1, hcard]
    exact au_eq_of_cw' (w := y) (hB _ (hgB z hz)) (hA z hz) (e1.trans e2.symm)

/-! ## Gaps of a set on its smallest enclosing circle -/

private theorem au_dot_polar (c : P) (r m t : ℝ) :
    dot !₂[Real.cos m, Real.sin m] (auPoint c r t - c) = r * Real.cos (m - t) := by
  simp [auPoint, tpPoint, dot, Real.cos_sub]
  ring

/-- On its smallest enclosing circle, no clockwise gap of a set exceeds `π`. -/
private theorem au_gap_le {A : Finset P} {r : ℝ} (hr : 0 < r)
    (hsed : IsSED A (center A) r) (hA : ∀ x ∈ A, dist x (center A) = r) {z : P} (_hz : z ∈ A) :
    cw (center A) z (cwNext A z) ≤ Real.pi := by
  by_contra hlt
  push Not at hlt
  have hpi := Real.pi_pos
  have hne : (A.erase z).Nonempty := by
    by_contra h
    rw [su_next_self h, su_cw_self] at hlt
    linarith
  obtain ⟨-, hmin⟩ := su_next_spec hne
  have hg2 := (su_cw_mem (center A) z (cwNext A z)).2
  apply au_move hsed (d := !₂[Real.cos (argAt (center A) z +
      (2 * Real.pi - cw (center A) z (cwNext A z)) / 2),
    Real.sin (argAt (center A) z + (2 * Real.pi - cw (center A) z (cwNext A z)) / 2)])
  intro e he _
  have hrep : auPoint (center A) r (argAt (center A) z - cw (center A) z e) = e :=
    auCut_rep (hA e he) _
  rw [← hrep, au_dot_polar]
  apply mul_pos hr
  have hs0 := su_cw_mem (center A) z e
  by_cases hez : e = z
  · rw [hez, su_cw_self]
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith
  · have hs : cw (center A) z (cwNext A z) ≤ cw (center A) z e :=
      hmin e (Finset.mem_erase.2 ⟨hez, he⟩)
    rw [← Real.cos_sub_two_pi]
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith

noncomputable def auGap (A : Finset P) (z : P) : ℝ := cw (center A) z (cwNext A z)

noncomputable def auG (A : Finset P) (x : P) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, auGap A (cwSeq A x j)

private theorem au_G_succ (A : Finset P) (x : P) (i : ℕ) :
    auG A x (i + 1) = auG A x i + auGap A (cwSeq A x i) :=
  Finset.sum_range_succ _ _

private theorem au_G_zero (A : Finset P) (x : P) : auG A x 0 = 0 := by
  simp [auG]

private theorem au_seq_period {A : Finset P} (hC : ¬ IsCoRadial A) {x : P} (hx : x ∈ A)
    (i : ℕ) : cwSeq A x (i + A.card) = cwSeq A x i := by
  rw [← ucf_seq_add, fc_seq_card hC hx]

private theorem au_cw_lt {A : Finset P} (hC : ¬ IsCoRadial A) {x : P} (hx : x ∈ A) {i j : ℕ}
    (hij : i < j) (hj : j < A.card) :
    cw (center A) x (cwSeq A x i) < cw (center A) x (cwSeq A x j) := by
  have h1 := su_seq_rank hC hx i (by omega)
  have h2 := su_seq_rank hC hx j hj
  exact (auRank_lt (f := cw (center A) x) (su_seq_mem hx i)).1 (by rw [h1, h2]; exact hij)

/-- The partial sums of the gaps are the clockwise angles from the start. -/
private theorem au_G_eq {A : Finset P} (hC : ¬ IsCoRadial A) {x : P} (hx : x ∈ A) :
    ∀ i, i < A.card → auG A x i = cw (center A) x (cwSeq A x i) := by
  intro i
  induction i with
  | zero => intro _; simp [auG, cwSeq, su_cw_self]
  | succ i ih =>
    intro hi
    have hlt := au_cw_lt hC hx (Nat.lt_succ_self i) hi
    have h0 := su_cw_mem (center A) x (cwSeq A x i)
    have h1 := su_cw_mem (center A) x (cwSeq A x (i + 1))
    have e : auGap A (cwSeq A x i) =
        cw (center A) x (cwSeq A x (i + 1)) - cw (center A) x (cwSeq A x i) := by
      unfold auGap
      rw [← su_seq_succ, su_cw_trans (center A) x (cwSeq A x i) (cwSeq A x (i + 1))]
      exact su_tm_nonneg (by linarith) (by linarith)
    rw [au_G_succ, ih (by omega), e]
    ring

/-- The gaps add up to a full turn. -/
private theorem au_G_card {A : Finset P} (hC : ¬ IsCoRadial A) {x : P} (hx : x ∈ A)
    (hn : 2 ≤ A.card) : auG A x A.card = 2 * Real.pi := by
  obtain ⟨m, hm⟩ : ∃ m, A.card = m + 1 := ⟨A.card - 1, by omega⟩
  have hmA : m < A.card := by omega
  have hpos : 0 < cw (center A) x (cwSeq A x m) := by
    have := au_cw_lt hC hx (i := 0) (j := m) (by omega) hmA
    simpa [cwSeq, su_cw_self] using this
  have h1 := su_cw_mem (center A) x (cwSeq A x m)
  have e : auGap A (cwSeq A x m) = 2 * Real.pi - cw (center A) x (cwSeq A x m) := by
    unfold auGap
    rw [← su_seq_succ, ← hm, fc_seq_card hC hx, su_cw_trans (center A) x (cwSeq A x m) x,
      su_cw_self, su_tm_neg (by linarith) (by linarith)]
    ring
  rw [hm, au_G_succ, au_G_eq hC hx m hmA, e]
  ring

private theorem au_theta_gap {A : Finset P} {r : ℝ} (hr : 0 < r) (hsed : IsSED A (center A) r)
    (hA : ∀ x ∈ A, dist x (center A) = r) {x : P} (hx : x ∈ A) (i : ℕ) :
    theta A (cwSeq A x i) (cwSeq A x (i + 1)) = auGap A (cwSeq A x i) := by
  have hi := su_seq_mem hx i
  have hne : ∀ p ∈ A, p ≠ center A := fun p hp h => by
    have := hA p hp
    rw [h, dist_self] at this
    linarith
  rw [su_seq_succ]
  exact au_theta_eq_cw A (hne _ hi) (hne _ (su_next_mem hi)) (au_gap_le hr hsed hA hi)

private theorem au_get (l l' : List ℝ) (h : l = l') (i : ℕ) (hl : i < l.length)
    (hl' : i < l'.length) : l[i] = l'[i] := by
  subst h; rfl

private theorem au_alpha_get (A : Finset P) (x : P) (i : ℕ) (h : i < (alphaSeq A x).length) :
    (alphaSeq A x)[i] = theta A (cwSeq A x i) (cwSeq A x (i + 1)) := by
  simp [alphaSeq]

private theorem au_alpha_len (A : Finset P) (x : P) : (alphaSeq A x).length = A.card := by
  simp [alphaSeq]

/-! ## Equal angle sequences: rotation gives concordance, reflection gives an axis -/

/-- Equal clockwise angle sequences make two points concordant (the rotation carrying one to
the other moves every point by the same number of steps and the same angle). -/
private theorem au_conc_of_alpha {A : Finset P} {r : ℝ} (hr : 0 < r)
    (hsed : IsSED A (center A) r) (hA : ∀ x ∈ A, dist x (center A) = r) (hn : 2 ≤ A.card)
    {x y : P} (hx : x ∈ A) (hy : y ∈ A) (h : alphaSeq A x = alphaSeq A y) :
    Concordant A x y := by
  have hC : ¬ IsCoRadial A := auCircle_nonCoRad hA
  obtain ⟨k, hk, rfl⟩ := auCover_range hC hx y hy
  have hgap : ∀ i, i < A.card → auGap A (cwSeq A x i) = auGap A (cwSeq A (cwSeq A x k) i) := by
    intro i hi
    have e := au_get _ _ h i (by rw [au_alpha_len]; exact hi) (by rw [au_alpha_len]; exact hi)
    rw [au_alpha_get, au_alpha_get, au_theta_gap hr hsed hA hx,
      au_theta_gap hr hsed hA hy] at e
    exact e
  have hper : ∀ i, auGap A (cwSeq A x (i + k)) = auGap A (cwSeq A x i) := by
    intro i
    rw [← ucf_seq_add, ← ucf_seq_mod hC hy i, ← ucf_seq_mod hC hx i]
    exact (hgap _ (Nat.mod_lt _ (by omega))).symm
  have hGk : ∀ i, auG A x (i + k) = auG A x i + auG A x k := by
    intro i
    induction i with
    | zero => simp [au_G_zero]
    | succ i ih =>
      rw [show i + 1 + k = (i + k) + 1 by omega, au_G_succ, ih, hper, au_G_succ]
      ring
  have hGn : ∀ i, auG A x (i + A.card) = auG A x i + 2 * Real.pi := by
    intro i
    induction i with
    | zero => rw [zero_add, au_G_card hC hx hn, au_G_zero, zero_add]
    | succ i ih =>
      rw [show i + 1 + A.card = (i + A.card) + 1 by omega, au_G_succ, ih,
        au_seq_period hC hx, au_G_succ]
      ring
  have hmk : ∀ m : ℕ, auG A x (m * k) = m * auG A x k := by
    intro m
    induction m with
    | zero => simp [au_G_zero]
    | succ m ih => rw [Nat.succ_mul, hGk, ih]; push_cast; ring
  have hmn : ∀ m : ℕ, auG A x (m * A.card) = m * (2 * Real.pi) := by
    intro m
    induction m with
    | zero => simp [au_G_zero]
    | succ m ih => rw [Nat.succ_mul, hGn, ih]; push_cast; ring
  have hnk : (A.card : ℝ) * auG A x k = k * (2 * Real.pi) := by
    rw [← hmk, ← hmn, Nat.mul_comm]
  have hnR : (0 : ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
  have hcw : cw (center A) x (cwSeq A x k) = 2 * k * Real.pi / A.card := by
    rw [← au_G_eq hC hx k hk, eq_div_iff hnR.ne']
    linear_combination hnk
  refine ⟨k, Or.inl ⟨hcw, ?_⟩⟩
  rw [au_count_le hC (su_seq_mem hx k), su_seq_rank hC hx k hk]

/-- A clockwise angle sequence equal to a counterclockwise one gives an axis of symmetry. -/
private theorem au_axis_of_beta {A : Finset P} {r : ℝ} (hr : 0 < r)
    (hsed : IsSED A (center A) r) (hA : ∀ x ∈ A, dist x (center A) = r) (hn : 2 ≤ A.card)
    {x y : P} (hx : x ∈ A) (hy : y ∈ A) (h : alphaSeq A x = betaSeq A y) : HasAxis A := by
  have hC : ¬ IsCoRadial A := auCircle_nonCoRad hA
  have hgap : ∀ i, i < A.card →
      auGap A (cwSeq A x i) = auGap A (cwSeq A y (A.card - 1 - i)) := by
    intro i hi
    have e := au_get _ _ h i (by rw [au_alpha_len]; exact hi)
      (by simp [betaSeq, au_alpha_len, hi])
    rw [au_alpha_get, au_theta_gap hr hsed hA hx] at e
    rw [e]
    simp only [betaSeq, List.getElem_reverse]
    rw [au_alpha_get, au_theta_gap hr hsed hA hy, au_alpha_len]
  have hGy : ∀ i, i ≤ A.card → auG A y (A.card - i) = 2 * Real.pi - auG A x i := by
    intro i
    induction i with
    | zero => intro _; rw [Nat.sub_zero, au_G_card hC hy hn, au_G_zero, sub_zero]
    | succ i ih =>
      intro hi
      have h2 := ih (by omega)
      rw [show A.card - i = (A.card - 1 - i) + 1 by omega, au_G_succ,
        ← hgap i (by omega)] at h2
      rw [au_G_succ, show A.card - (i + 1) = A.card - 1 - i by omega]
      linarith
  have hrep : ∀ z w, w ∈ A →
      auPoint (center A) r (argAt (center A) z - cw (center A) z w) = w :=
    fun z w hw => auCut_rep (hA w hw) _
  obtain ⟨b, hb⟩ : ∃ b : ℝ, 2 * b = argAt (center A) x + argAt (center A) y :=
    ⟨(argAt (center A) x + argAt (center A) y) / 2, by ring⟩
  have hv : auPoint 0 1 b ≠ 0 := by
    intro h0
    have := auPoint_dist (0 : P) zero_le_one b
    rw [h0, dist_self] at this
    norm_num at this
  have hrefl : ∀ t, reflect (center A) (auPoint 0 1 b) (auPoint (center A) r t) =
      auPoint (center A) r (2 * b - t) :=
    fun t => auReflect_point (center A) one_pos r t b
  have hmaps : ∀ w ∈ A, reflect (center A) (auPoint 0 1 b) w ∈ A := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := auCover_range hC hx w hw
    rw [← hrep x _ hw, ← au_G_eq hC hx i hi, hrefl]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have e : auPoint (center A) r (2 * b - (argAt (center A) x - auG A x 0)) = y := by
        rw [show 2 * b - (argAt (center A) x - auG A x 0) =
          argAt (center A) y - cw (center A) y y by rw [su_cw_self, hb, au_G_zero]; ring]
        exact hrep y y hy
      rw [e]
      exact hy
    · have hj : A.card - i < A.card := by omega
      have hyj := hrep y (cwSeq A y (A.card - i)) (su_seq_mem hy _)
      rw [← au_G_eq hC hy _ hj, hGy i hi.le] at hyj
      have e : auPoint (center A) r (2 * b - (argAt (center A) x - auG A x i)) =
          cwSeq A y (A.card - i) := by
        rw [← hyj, show 2 * b - (argAt (center A) x - auG A x i) =
          argAt (center A) y - (2 * Real.pi - auG A x i) + (1 : ℤ) • (2 * Real.pi) by
            rw [hb, one_zsmul]; ring, auPoint_period]
      rw [e]
      exact su_seq_mem hy _
  have hinv : ∀ w ∈ A, reflect (center A) (auPoint 0 1 b)
      (reflect (center A) (auPoint 0 1 b) w) = w := by
    intro w hw
    rw [← hrep x w hw, hrefl, hrefl]
    congr 1
    ring
  have himg : A.image (reflect (center A) (auPoint 0 1 b)) = A := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hp
      exact hmaps w hw
    · rw [Finset.card_image_of_injOn]
      intro p hp q hq hpq
      have := congrArg (reflect (center A) (auPoint 0 1 b)) hpq
      rwa [hinv p hp, hinv q hq] at this
  exact ⟨auPoint 0 1 b, hv, himg⟩

/-- In an axis-free set on its smallest enclosing circle, points with equal angle sequences
are concordant. -/
private theorem au_conc_of_mu {A : Finset P} {r : ℝ} (hr : 0 < r)
    (hsed : IsSED A (center A) r) (hA : ∀ x ∈ A, dist x (center A) = r) (hn : 2 ≤ A.card)
    (ha : ¬ HasAxis A) {x y : P} (hx : x ∈ A) (hy : y ∈ A) (h : mu A x = mu A y) :
    Concordant A x y := by
  have cx : mu A x = alphaSeq A x ∨ mu A x = betaSeq A x := min_choice _ _
  have cy : mu A y = alphaSeq A y ∨ mu A y = betaSeq A y := min_choice _ _
  rcases cx with ex | ex <;> rcases cy with ey | ey
  · exact au_conc_of_alpha hr hsed hA hn hx hy (ex.symm.trans (h.trans ey))
  · exact absurd (au_axis_of_beta hr hsed hA hn hx hy (ex.symm.trans (h.trans ey))) ha
  · exact absurd (au_axis_of_beta hr hsed hA hn hy hx (ey.symm.trans (h.symm.trans ex))) ha
  · apply au_conc_of_alpha hr hsed hA hn hx hy
    have e : betaSeq A x = betaSeq A y := ex.symm.trans (h.trans ey)
    simpa [betaSeq] using e

/-! ## Concordance classes and pools -/

/-- Thin application of `ucf_conc_symm` (`Shared/AuConcSymm`). -/
private theorem au_conc_symm {S : Finset P} {x y : P} (h : Concordant S x y) : Concordant S y x :=
  ucf_conc_symm h

private theorem au_conc_refl {A : Finset P} (hC : ¬ IsCoRadial A) {x : P} (hx : x ∈ A) :
    Concordant A x x := by
  refine ⟨0, Or.inl ⟨by rw [su_cw_self]; simp, ?_⟩⟩
  rw [au_count_le hC hx]
  have : (A.filter fun z => cw (center A) x z < cw (center A) x x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro z _
    rw [su_cw_self]
    exact not_lt.2 (su_cw_mem _ _ _).1
  rw [this]
  simp

open Classical in
private theorem au_pool1_sub (T : Finset P) : pool1 T ⊆ heaviestClasses T Finset.card := by
  unfold pool1
  dsimp only
  split_ifs
  · exact Finset.filter_subset _ _
  · exact subset_rfl

open Classical in
private theorem au_pool2_sub (S T : Finset P) :
    pool2 S T ⊆ heaviestClasses T fun C => (C ∩ extPts S).card := by
  unfold pool2
  dsimp only
  split_ifs
  · exact Finset.filter_subset _ _
  · exact subset_rfl

/-! ## Uniqueness -/

open Classical in
private theorem au_agree {S : Finset P} (hS : IsValid S) (ha : ¬ HasAxis (primeSet S))
    {τ₁ τ₂ : P → P} (h₁ : IsTargetMap S τ₁) (h₂ : IsTargetMap S τ₂) :
    ∀ y ∈ S, τ₁ y = τ₂ y := by
  obtain ⟨σ₁, φ₁, t₁, h₁⟩ := h₁
  obtain ⟨σ₂, φ₂, t₂, h₂⟩ := h₂
  dsimp only at h₁ h₂
  obtain ⟨hσ₁, hE₁, ht₁, hτ₁, hc₁⟩ := h₁
  obtain ⟨hσ₂, hE₂, ht₂, hτ₂, hc₂⟩ := h₂
  have hn := hS.1
  have hn0 : 0 < S.card := by omega
  obtain ⟨hr, hA0⟩ := auPrime_circle hS
  have hcardA : (primeSet S).card = S.card := (auCard_bij hσ₁.1).symm
  have hSA : extPts S ⊆ primeSet S := by
    intro x hx
    have h := hσ₁.1.mapsTo (Finset.mem_filter.1 hx).1
    rwa [hE₁ x hx] at h
  have hsed0 : IsSED (primeSet S) (center S) (radius S) :=
    au_sed_super (Finset.card_pos.1 hn0) hSA fun t ht => (hA0 t ht).le
  have hcA : center (primeSet S) = center S :=
    (isSED_unique (isSED_center (Finset.card_pos.1 (show 0 < (primeSet S).card by omega)))
      hsed0).1
  have hsed : IsSED (primeSet S) (center (primeSet S)) (radius S) := by rw [hcA]; exact hsed0
  have hA : ∀ x ∈ primeSet S, dist x (center (primeSet S)) = radius S := by
    rw [hcA]; exact hA0
  have hCA : ¬ IsCoRadial (primeSet S) := auCircle_nonCoRad hA
  have hn2 : 2 ≤ (primeSet S).card := by omega
  have hfix₁ : ∀ y z, y ∈ primeSet S → z ∈ primeSet S → t₁ y = y →
      Concordant (primeSet S) y z → t₁ z = z :=
    fun y z hy hz hgy hyz => au_fix hr hcA hA0 hcardA (by omega) ht₁ hy hz hgy hyz
  have hmuC : ∀ x y, x ∈ primeSet S → y ∈ primeSet S → mu (primeSet S) x = mu (primeSet S) y →
      Concordant (primeSet S) x y :=
    fun x y hx hy h => au_conc_of_mu hr hsed hA hn2 ha hx hy h
  have hcommon : ∃ x ∈ primeSet S, t₁ x = x ∧ t₂ x = x := by
    by_cases hR : IsReady S
    · have k₁ : ∃ C, ChosenClass (primeSet S) (pool2 S (primeSet S)) C ∧
          ∀ x ∈ C ∩ extPts S, t₁ x = x := by
        rcases hc₁ with ⟨-, hn', -⟩ | ⟨-, -, h⟩ | ⟨hx, -⟩ | ⟨hx, -⟩
        · exact absurd hR hn'
        · exact h
        · exact absurd hx ha
        · exact absurd hx ha
      have k₂ : ∃ C, ChosenClass (primeSet S) (pool2 S (primeSet S)) C ∧
          ∀ x ∈ C ∩ extPts S, t₂ x = x := by
        rcases hc₂ with ⟨-, hn', -⟩ | ⟨-, -, h⟩ | ⟨hx, -⟩ | ⟨hx, -⟩
        · exact absurd hR hn'
        · exact h
        · exact absurd hx ha
        · exact absurd hx ha
      have hne : ∀ C, C ∈ heaviestClasses (primeSet S) (fun C => (C ∩ extPts S).card) →
          (C ∩ extPts S).Nonempty := by
        intro C hC
        obtain ⟨e, he⟩ := su_ext_nonempty (Finset.card_pos.1 hn0)
        have heA := hSA he
        have h1 := (Finset.mem_filter.1 hC).2 (concordanceClass (primeSet S) e)
          (Finset.mem_image_of_mem _ heA)
        have h2 : e ∈ concordanceClass (primeSet S) e ∩ extPts S :=
          Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨heA, au_conc_refl hCA heA⟩, he⟩
        exact Finset.card_pos.1 (lt_of_lt_of_le (Finset.card_pos.2 ⟨e, h2⟩) h1)
      obtain ⟨C₁, ⟨hC₁, x₁, hx₁, hmin₁⟩, hf₁⟩ := k₁
      obtain ⟨C₂, ⟨hC₂, x₂, hx₂, hmin₂⟩, hf₂⟩ := k₂
      have hmu : mu (primeSet S) x₁ = mu (primeSet S) x₂ :=
        le_antisymm (hmin₁ C₂ hC₂ x₂ hx₂) (hmin₂ C₁ hC₁ x₁ hx₁)
      obtain ⟨e₁, he₁⟩ := hne _ (au_pool2_sub S _ hC₁)
      obtain ⟨e₂, he₂⟩ := hne _ (au_pool2_sub S _ hC₂)
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (au_pool2_sub S _ hC₁)).1
      obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (au_pool2_sub S _ hC₂)).1
      have m₁ := Finset.mem_filter.1 (Finset.mem_inter.1 he₁).1
      have m₂ := Finset.mem_filter.1 (Finset.mem_inter.1 he₂).1
      have p₁ := Finset.mem_filter.1 hx₁
      have p₂ := Finset.mem_filter.1 hx₂
      have f1 : t₁ e₁ = e₁ := hf₁ e₁ he₁
      have f2 : t₁ a₁ = a₁ := hfix₁ e₁ a₁ m₁.1 ha₁ f1 (au_conc_symm m₁.2)
      have f3 : t₁ x₁ = x₁ := hfix₁ a₁ x₁ ha₁ p₁.1 f2 p₁.2
      have f4 : t₁ x₂ = x₂ := hfix₁ x₁ x₂ p₁.1 p₂.1 f3 (hmuC x₁ x₂ p₁.1 p₂.1 hmu)
      have f5 : t₁ a₂ = a₂ := hfix₁ x₂ a₂ p₂.1 ha₂ f4 (au_conc_symm p₂.2)
      have f6 : t₁ e₂ = e₂ := hfix₁ a₂ e₂ ha₂ m₂.1 f5 m₂.2
      exact ⟨e₂, m₂.1, f6, hf₂ e₂ he₂⟩
    · have k₁ : ∃ C, ChosenClass (primeSet S) (pool1 (primeSet S)) C ∧ ∀ x ∈ C, t₁ x = x := by
        rcases hc₁ with ⟨-, -, h⟩ | ⟨-, hR', -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩
        · exact h
        · exact absurd hR' hR
        · exact absurd hx ha
        · exact absurd hx ha
      have k₂ : ∃ C, ChosenClass (primeSet S) (pool1 (primeSet S)) C ∧ ∀ x ∈ C, t₂ x = x := by
        rcases hc₂ with ⟨-, -, h⟩ | ⟨-, hR', -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩
        · exact h
        · exact absurd hR' hR
        · exact absurd hx ha
        · exact absurd hx ha
      obtain ⟨C₁, ⟨hC₁, x₁, hx₁, hmin₁⟩, hf₁⟩ := k₁
      obtain ⟨C₂, ⟨hC₂, x₂, hx₂, hmin₂⟩, hf₂⟩ := k₂
      have hmu : mu (primeSet S) x₁ = mu (primeSet S) x₂ :=
        le_antisymm (hmin₁ C₂ hC₂ x₂ hx₂) (hmin₂ C₁ hC₁ x₁ hx₁)
      have f1 : t₁ x₁ = x₁ := hf₁ x₁ hx₁
      obtain ⟨a₁, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (au_pool1_sub _ hC₁)).1
      obtain ⟨a₂, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (au_pool1_sub _ hC₂)).1
      have p₁ := (Finset.mem_filter.1 hx₁).1
      have p₂ := (Finset.mem_filter.1 hx₂).1
      have f4 : t₁ x₂ = x₂ := hfix₁ x₁ x₂ p₁ p₂ f1 (hmuC x₁ x₂ p₁ p₂ hmu)
      exact ⟨x₂, p₂, f4, hf₂ x₂ hx₂⟩
  obtain ⟨x, hxA, hx₁, hx₂⟩ := hcommon
  have hσ := su_sigma_eq hS.1 hS.2.1 hσ₁ hσ₂ hE₁ hE₂
  have hm₁ := ht₁.1.1 hxA
  have hm₂ := ht₂.1.1 hxA
  rw [hx₁, Finset.mem_coe] at hm₁
  rw [hx₂, Finset.mem_coe] at hm₂
  have hTg := ucf_poly_eq hn0 hm₁ hm₂
  obtain ⟨s₀, hs₀, hs₀x⟩ := hσ₁.1.2.2 hxA
  have hcovT := su_cover_map hσ₁ hs₀ (su_cover hS.2.1 hs₀)
  rw [hs₀x] at hcovT
  have ht := su_agree ht₁.2 ht₂.2 hTg hxA hcovT (hx₁.trans hx₂.symm)
  intro y hy
  rw [hτ₁ y hy, hτ₂ y hy, hσ y hy]
  exact ht _ (hσ₂.1.1 hy)

/-- Remark 4.1.13 (Flocchini2017Uniform p. 26), axis-free cases: every point-target
correspondence agrees on `S` with the chosen one. -/
theorem target_eq_of_isTargetMap_noAxis {S : Finset P} (hS : IsValid S)
    (hP : IsPrincipalRelocation S (principalReloc S))
    (ha : ¬ HasAxis (primeSet S)) {τ : P → P} (hτ : IsTargetMap S τ) :
    ∀ x ∈ S, target S x = τ x := by
  have _ := hP
  have hex : ∃ τ, IsTargetMap S τ := ⟨τ, hτ⟩
  have h0 : IsTargetMap S (Classical.choose hex) := Classical.choose_spec hex
  intro x hx
  unfold target
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact au_agree hS ha h0 hτ x hx

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
