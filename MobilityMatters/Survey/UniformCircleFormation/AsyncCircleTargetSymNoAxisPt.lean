module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrSedSub
public import MobilityMatters.Survey.UniformCircleFormation.Shared.TargetPoly
public import MobilityMatters.Survey.UniformCircleFormation.Shared.IssedNonempty
public import MobilityMatters.Survey.UniformCircleFormation.Shared.IssedUnique
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrSedSuper
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrMove
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrDistSq
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers03
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FcInj
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FcThetaInj
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FcSeqMem
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FcNextSpec
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FcNextMem
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFcNextAbove

@[expose] public section

/-!
# Uniqueness of point-target correspondences without on-axis points (fourth case)

Source: Flocchini2017Uniform.arxiv.pdf, §4.1, pp. 25–26 (fourth case of the point-target
correspondence) and Remark 4.1.13 (uniqueness). Subtask of #997 (part of #983).

The helper lemmas (`su_*`) are shared with `AsyncCircleTargetSymUnique`: on a non-co-radial set the
clockwise orbit of a point covers the set (`su_cover`, from `su_seq_rank`, an application of
`ucf_seq_rank` in `Shared/DupFcNextAbove`), maps preserving `cwNext` that agree
at one point agree everywhere (`su_agree`, `su_cover_map`), `extPts S` is nonempty (`su_ext_nonempty`)
and the first map `σ` of a correspondence is unique (`su_sigma_eq`).

In case 4, pick a ray of the axis for which a nearest point lies strictly in the
first clockwise quadrant. Its chosen target is the first vertex from the same ray.
In these real angle coordinates the source and target have mean angle π, by reflection.
Successive displacements differ by the uniform polygon gap minus the source gap.
The zero sum fixes the additive constant and makes the displacement independent of the axis.
The disk arguments are restated from the frame lemmas to preserve the import budget.

| Source | Lean name | Status |
| --- | --- | --- |
| clockwise orbits, SED external points, uniqueness of `σ` | `su_cover`, `su_agree`, `su_cover_map`, `su_ext_nonempty`, `su_sigma_eq` | PROVED |
| Remark 4.1.13 p. 26, fourth case (axis, no on-axis point) | `targetMap_agree_noAxisPt` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-! ## Clockwise angles modulo `2π`

The `su_*` aliases are the old names of the `ucf_*` lemmas of `Shared/Helpers03`, kept only for
`AsyncCircleTargetAsymUnique`. -/

alias su_tm_nonneg := ucf_tm_nonneg

alias su_tm_neg := ucf_tm_neg

alias su_cw_mem := ucf_cw_mem

alias su_cw_trans := ucf_cw_trans

/-- The clockwise angle from a point `a` to itself around `c` is `0`: `cw c a a` is the
`toIcoMod` reduction of `argAt c a - argAt c a`, which is `0`. No hypothesis on `c` or `a` is needed. -/
theorem su_cw_self (c a : P) : cw c a a = 0 := by
  unfold cw; rw [sub_self]; exact ucf_tm_zero

alias su_cw_eq_zero := ucf_cw_eq_zero

/-- Thin application of `ucf_eq_of_cw_eq_zero` (`Shared/FcInj`). -/
theorem su_inj {S : Finset P} (hC : ¬ IsCoRadial S) {a b : P} (ha : a ∈ S) (hb : b ∈ S)
    (h : cw (center S) a b = 0) : a = b :=
  ucf_eq_of_cw_eq_zero hC ha hb h

/-- On a non-co-radial set `S`, the clockwise angles from a fixed reference point `x` around
`center S` distinguish members of `S`: if `a` and `b` lie in `S` and
`cw (center S) x a = cw (center S) x b`, then `a = b`. The hypothesis `hC` excludes the
co-radial case, in which two distinct points can share the same angle from `x`. -/
theorem su_theta_inj {S : Finset P} (hC : ¬ IsCoRadial S) {x a b : P} (ha : a ∈ S) (hb : b ∈ S)
    (h : cw (center S) x a = cw (center S) x b) : a = b := by
  exact ucf_theta_inj hC ha hb h

/-! ## The clockwise successor and its orbits -/

/-- When `S.erase y` is nonempty, `cwNext S y` is a point of `S.erase y` (hence a point of `S`
different from `y`) whose clockwise angle from `y` around `center S` is minimal among the points
of `S.erase y`: for every `z ∈ S.erase y`,
`cw (center S) y (cwNext S y) ≤ cw (center S) y z`. -/
theorem su_next_spec {S : Finset P} {y : P} (h : (S.erase y).Nonempty) :
    cwNext S y ∈ S.erase y ∧ ∀ z ∈ S.erase y, cw (center S) y (cwNext S y) ≤ cw (center S) y z :=
  ucf_next_spec h

/-- If `S.erase y` is empty, there is no other point of `S` to move clockwise to, so the
successor is `y` itself: `cwNext S y = y`. -/
theorem su_next_self {S : Finset P} {y : P} (h : ¬ (S.erase y).Nonempty) : cwNext S y = y := by
  unfold cwNext; rw [dite_eq_right h]

/-- Thin application of `ucf_next_mem` (`Shared/FcNextMem`). -/
theorem su_next_mem {S : Finset P} {y : P} (hy : y ∈ S) : cwNext S y ∈ S :=
  ucf_next_mem hy

/-- The next term of the clockwise orbit `cwSeq S x` is the clockwise successor of the previous
term: `cwSeq S x (i + 1) = cwNext S (cwSeq S x i)`, by unfolding `cwSeq` as iteration of
`cwNext S`. This holds for every `S`, `x` and `i`, with no membership hypothesis. -/
theorem su_seq_succ (S : Finset P) (x : P) (i : ℕ) :
    cwSeq S x (i + 1) = cwNext S (cwSeq S x i) :=
  Function.iterate_succ_apply' _ _ _

/-- Every term of the clockwise orbit stays in `S`: if `x ∈ S`, then `cwSeq S x i ∈ S` for every
`i : ℕ`, since `cwNext` sends points of `S` to points of `S`. -/
theorem su_seq_mem {S : Finset P} {x : P} (hx : x ∈ S) (i : ℕ) : cwSeq S x i ∈ S :=
  ucf_seq_mem hx i

/-- On a non-co-radial set `S`, the clockwise successor of `y` lies strictly above `y` and no
higher than any point `z` strictly above `y`, in the clockwise angle from the reference point `x`
around `center S`: if `y ∈ S`, `z ∈ S` and `cw (center S) x y < cw (center S) x z`, then
`cw (center S) x y < cw (center S) x (cwNext S y)` and
`cw (center S) x (cwNext S y) ≤ cw (center S) x z`. -/
theorem su_next_above {S : Finset P} (hC : ¬ IsCoRadial S) {x y z : P} (hy : y ∈ S)
    (hz : z ∈ S) (hyz : cw (center S) x y < cw (center S) x z) :
    cw (center S) x y < cw (center S) x (cwNext S y) ∧
      cw (center S) x (cwNext S y) ≤ cw (center S) x z :=
  ucf_next_above hC hy hz hyz

/-- The `i`-th clockwise point from `x` has exactly `i` points before it. -/
theorem su_seq_rank {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S) :
    ∀ i, i < S.card →
      (S.filter fun z => cw (center S) x z < cw (center S) x (cwSeq S x i)).card = i :=
  ucf_seq_rank hC hx

/-- On a non-co-radial set the clockwise orbit of any point covers the set. -/
theorem su_cover {S : Finset P} (hC : ¬ IsCoRadial S) {a : P} (ha : a ∈ S) :
    ∀ x ∈ S, ∃ i, cwSeq S a i = x := by
  intro x hx
  have hinj : Set.InjOn (cwSeq S a) (Finset.range S.card : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have h1 := su_seq_rank hC ha i hi
    have h2 := su_seq_rank hC ha j hj
    rw [hij] at h1
    omega
  have hsub : (Finset.range S.card).image (cwSeq S a) ⊆ S := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact su_seq_mem ha i
  have hcard : ((Finset.range S.card).image (cwSeq S a)).card = S.card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard])
  rw [← heq] at hx
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hx
  exact ⟨i, hi⟩

/-- Two maps that preserve the clockwise successor and agree at a point whose orbit covers the
domain agree on the whole domain. -/
theorem su_agree {A B₁ B₂ : Finset P} {g₁ g₂ : P → P}
    (h₁ : ∀ x ∈ A, g₁ (cwNext A x) = cwNext B₁ (g₁ x))
    (h₂ : ∀ x ∈ A, g₂ (cwNext A x) = cwNext B₂ (g₂ x)) (hB : B₁ = B₂)
    {a : P} (ha : a ∈ A) (hcov : ∀ x ∈ A, ∃ i, cwSeq A a i = x) (hag : g₁ a = g₂ a) :
    ∀ x ∈ A, g₁ x = g₂ x := by
  subst hB
  have key : ∀ i, g₁ (cwSeq A a i) = g₂ (cwSeq A a i) := by
    intro i
    induction i with
    | zero => exact hag
    | succ i ih => rw [su_seq_succ, h₁ _ (su_seq_mem ha i), h₂ _ (su_seq_mem ha i), ih]
  intro x hx
  obtain ⟨i, rfl⟩ := hcov x hx
  exact key i

/-- An order isomorphism carries a covering orbit to a covering orbit. -/
theorem su_cover_map {A B : Finset P} {g : P → P} (h : IsOrderIso A B g) {a : P} (ha : a ∈ A)
    (hcov : ∀ x ∈ A, ∃ i, cwSeq A a i = x) : ∀ y ∈ B, ∃ i, cwSeq B (g a) i = y := by
  have key : ∀ i, g (cwSeq A a i) = cwSeq B (g a) i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [su_seq_succ, su_seq_succ, h.2 _ (su_seq_mem ha i), ih]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := h.1.2.2 hy
  obtain ⟨i, rfl⟩ := hcov x hx
  exact ⟨i, (key i).symm⟩

/-! ## The smallest enclosing disk has external points -/

/-- Every nonempty finite set `S` has a smallest enclosing disk: there exist a centre `c` and a
radius `ρ` with `IsSED S c ρ`, i.e. every point of `S` lies within distance `ρ` of `c`, and no disk
of smaller radius encloses all of `S`. -/
theorem su_exists_isSED {S : Finset P} (hS : S.Nonempty) : ∃ c ρ, IsSED S c ρ := by
  obtain ⟨x0, hx0⟩ := hS
  let f : P → ℝ := fun c => S.sup' ⟨x0, hx0⟩ (fun x => dist x c)
  have hf : Continuous f :=
    Continuous.finset_sup'_apply _ (fun x _ => continuous_const.dist continuous_id)
  have hf0 : 0 ≤ f x0 := le_trans dist_nonneg (Finset.le_sup' (fun x => dist x x0) hx0)
  obtain ⟨c, -, hmin⟩ := (isCompact_closedBall x0 (f x0)).exists_isMinOn
    ⟨x0, Metric.mem_closedBall_self hf0⟩ hf.continuousOn
  have glob : ∀ c', f c ≤ f c' := by
    intro c'
    by_cases hc' : c' ∈ Metric.closedBall x0 (f x0)
    · exact isMinOn_iff.1 hmin c' hc'
    · have h0 : f x0 < dist x0 c' := by
        rw [Metric.mem_closedBall, not_le, dist_comm] at hc'
        exact hc'
      have h1 : f c ≤ f x0 := isMinOn_iff.1 hmin x0 (Metric.mem_closedBall_self hf0)
      have h2 : dist x0 c' ≤ f c' := Finset.le_sup' (fun x => dist x c') hx0
      linarith
  exact ⟨c, f c, fun x hx => Finset.le_sup' (fun x => dist x c) hx,
    fun c' ρ' h' => le_trans (glob c') (Finset.sup'_le _ _ h')⟩

/-- For a nonempty set `S`, the chosen centre and radius `center S` and `radius S` do form a
smallest enclosing disk: `IsSED S (center S) (radius S)`. The nonemptiness `hS` is what supplies
the witness used to define `center` and `radius`. -/
theorem su_isSED_center {S : Finset P} (hS : S.Nonempty) : IsSED S (center S) (radius S) := by
  have h := su_exists_isSED hS
  unfold center radius
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec (Classical.choose_spec h)

/-- A nonempty set has a point on its smallest enclosing circle. -/
theorem su_ext_nonempty {S : Finset P} (hS : S.Nonempty) : (extPts S).Nonempty := by
  have h := su_isSED_center hS
  obtain ⟨y, hy, hmax⟩ := S.exists_max_image (fun x => dist x (center S)) hS
  have h1 := h.2 (center S) (dist y (center S)) hmax
  have h2 := h.1 y hy
  exact ⟨y, Finset.mem_filter.2 ⟨hy, le_antisymm h2 h1⟩⟩

/-- The first map `σ` of a point-target correspondence is unique on a Valid set: it fixes the
(nonempty) external points and preserves the clockwise order. -/
theorem su_sigma_eq {S T : Finset P} (hn : 5 ≤ S.card) (hC : ¬ IsCoRadial S) {σ₁ σ₂ : P → P}
    (h₁ : IsOrderIso S T σ₁) (h₂ : IsOrderIso S T σ₂) (e₁ : ∀ x ∈ extPts S, σ₁ x = x)
    (e₂ : ∀ x ∈ extPts S, σ₂ x = x) : ∀ x ∈ S, σ₁ x = σ₂ x := by
  obtain ⟨e, he⟩ := su_ext_nonempty (Finset.card_pos.1 (show 0 < S.card by omega))
  have heS := (Finset.mem_filter.1 he).1
  exact su_agree h₁.2 h₂.2 rfl heS (su_cover hC heS) (by rw [e₁ e he, e₂ e he])

/-! ## Polar coordinates and clockwise order -/

/-- The point at polar coordinates `(r, a)` about the centre `c`: `c` shifted by
`r • (cos a, sin a)`, i.e. by the vector `!₂[r * Real.cos a, r * Real.sin a]`. Here `r` is the
signed radial coordinate and `a` the angle, in radians; no sign hypothesis on `r` is imposed. -/
noncomputable abbrev naPoint (c : P) (r a : ℝ) : P :=
  tpPoint c r a

/-- Squared Euclidean distance in coordinates: `dist x y ^ 2` is the sum of the squared
coordinates of `x - y`, i.e. `((x - y).ofLp 0)^2 + ((x - y).ofLp 1)^2`. -/
private theorem naDistSq (x y : P) :
    dist x y ^ 2 = ((x - y).ofLp 0)^2 + ((x - y).ofLp 1)^2 :=
  tpDistSq x y

/-- A polar point lies at distance `r` from its centre: if `0 ≤ r`, then
`dist (naPoint c r a) c = r`, for every centre `c` and angle `a`. -/
private theorem naPoint_dist (c : P) {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    dist (naPoint c r a) c = r :=
  tpPoint_dist c hr a

/-- The polar point `naPoint c r a` has argument `a`, normalized by `toIocMod Real.two_pi_pos (-Real.pi) a` to the representative in the half-open interval `(-Real.pi, Real.pi]`. The hypothesis `hr : 0 < r` gives a positive radius, so the argument is that of a nonzero vector from `c`. -/
private theorem naPoint_arg (c : P) {r : ℝ} (hr : 0 < r) (a : ℝ) :
    argAt c (naPoint c r a) = toIocMod Real.two_pi_pos (-Real.pi) a :=
  tpPoint_arg c hr a

/-- A point `x` at distance `r` from `c`, as recorded by `h : dist x c = r`, is reconstructed from its polar coordinates: `naPoint c r (argAt c x) = x`. The hypothesis `h` supplies both the radius and, implicitly, its nonnegativity. -/
private theorem naPoint_of_dist {c x : P} {r : ℝ} (h : dist x c = r) :
    naPoint c r (argAt c x) = x :=
  tpPoint_of_dist h

/-- The polar point `naPoint c r a` is unchanged when its angle `a` is shifted by an integer multiple `k • (2 * Real.pi)` of a full turn. No hypothesis on `c`, `r`, `a` or `k` is needed. -/
private theorem naPoint_period (c : P) (r a : ℝ) (k : ℤ) :
    naPoint c r (a + k • (2 * Real.pi)) = naPoint c r a :=
  tpPoint_period c r a k

/-- Cutting the angle `b` back by the normalized difference `toIcoMod Real.two_pi_pos 0 (b - a)` gives the same polar point as the angle `a`: `naPoint c r (b - toIcoMod Real.two_pi_pos 0 (b - a)) = naPoint c r a`. No hypothesis on `c`, `r`, `a` or `b` is needed. -/
private theorem naPoint_cut (c : P) (r a b : ℝ) :
    naPoint c r (b - toIcoMod Real.two_pi_pos 0 (b - a)) = naPoint c r a := by
  rw [← self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 (b - a)]
  rw [show b - (b - a - toIcoDiv Real.two_pi_pos 0 (b - a) • (2 * Real.pi)) =
    a + toIcoDiv Real.two_pi_pos 0 (b - a) • (2 * Real.pi) by ring, naPoint_period]

/-- For polar points of positive radius, the clockwise angle from `naPoint c r a` to `naPoint c r b` is the difference `a - b` normalized by `toIcoMod Real.two_pi_pos 0` to one turn. The hypothesis `hr : 0 < r` keeps both points off the centre `c`, so their arguments are well defined. -/
private theorem naPoint_cw (c : P) {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    cw c (naPoint c r a) (naPoint c r b) = toIcoMod Real.two_pi_pos 0 (a - b) :=
  tpPoint_cw c hr a b

/-- The squared distance between two polar points of the same radius `r` about `c` is `2 * r^2 * (1 - Real.cos (a - b))`, depending only on the angle difference `a - b`. No hypothesis on the sign of `r` is needed, since only `r^2` occurs. -/
private theorem naPoint_dist_sq (c : P) (r a b : ℝ) :
    dist (naPoint c r a) (naPoint c r b) ^ 2 = 2 * r^2 * (1 - Real.cos (a - b)) := by
  rw [naDistSq, Real.cos_sub]
  simp [naPoint, tpPoint]
  linear_combination r^2 * Real.sin_sq_add_cos_sq a + r^2 * Real.sin_sq_add_cos_sq b

/-- Reflecting the polar point `naPoint c r a` in the line through `c` with direction `naPoint 0 u b` gives the polar point at the reflected angle `2*b - a` and the same radius `r`. The hypothesis `hu : 0 < u` makes the direction vector nonzero; no hypothesis on the sign of `r` is needed. -/
private theorem naReflect_point (c : P) {u : ℝ} (hu : 0 < u) (r a b : ℝ) :
    reflect c (naPoint 0 u b) (naPoint c r a) = naPoint c r (2*b - a) := by
  have hdd : dot (naPoint 0 u b) (naPoint 0 u b) = u ^ 2 := by
    simp [dot, naPoint, tpPoint]
    nlinarith [congrArg (fun t => u^2*t) (Real.sin_sq_add_cos_sq b)]
  have hd : dot (naPoint c r a - c) (naPoint 0 u b) = r*u*Real.cos (a-b) := by
    simp [naPoint, tpPoint, dot, Real.cos_sub]
    ring
  rw [reflect, hdd, hd, show 2 * (r * u * Real.cos (a - b)) / u^2 =
    2*r*Real.cos (a-b)/u by field_simp]
  rw [show 2*b-a = b+(b-a) by ring]
  ext i
  fin_cases i
  · simp [naPoint, tpPoint, Real.cos_add, Real.sin_sub, Real.cos_sub]
    field_simp
    linear_combination r * Real.cos a * Real.sin_sq_add_cos_sq b
  · simp [naPoint, tpPoint, Real.sin_add, Real.sin_sub, Real.cos_sub]
    field_simp
    linear_combination r * Real.sin a * Real.sin_sq_add_cos_sq b

/-- The cross product of the direction vector `naPoint 0 u b` with the displacement `naPoint c r a - c` is `u * r * Real.sin (a - b)`. No hypothesis on the signs of `u` or `r` is needed. -/
private theorem naCross_point (c : P) (u r a b : ℝ) :
    cross (naPoint 0 u b) (naPoint c r a - c) = u*r*Real.sin (a - b) := by
  simp [cross, naPoint, tpPoint, Real.sin_sub]
  ring

/-- Reflection in the line through `c` with direction `naPoint 0 u (b + Real.pi)` is the same as reflection in the line with the opposite direction `naPoint 0 u b`, for every point `x`. The hypothesis `hu : 0 < u` makes both direction vectors nonzero. -/
private theorem naReflect_turn (c : P) {u : ℝ} (hu : 0 < u) (x : P) (b : ℝ) :
    reflect c (naPoint 0 u (b+Real.pi)) x = reflect c (naPoint 0 u b) x := by
  let r := dist x c
  rw [← naPoint_of_dist (r := r) (c := c) (x := x) rfl]
  rw [naReflect_point c hu, naReflect_point c hu]
  rw [show 2*(b+Real.pi)-argAt c x = 2*b-argAt c x + (1 : ℤ) • (2*Real.pi) by simp; ring]
  exact naPoint_period _ _ _ _

/-- Clockwise angle from a chosen ray, measured in one turn. -/
noncomputable def naCut (c : P) (a : ℝ) (x : P) : ℝ :=
  toIcoMod Real.two_pi_pos 0 (a - argAt c x)

/-- Given `hx : dist x c = r`, the point `x` is the polar point at radius `r` and angle `a - naCut c a x`, where `naCut` measures the clockwise angle from the reference angle `a`. This reconstructs `x` from its cut angle relative to `a`. -/
private theorem naCut_rep {c x : P} {r : ℝ} (hx : dist x c = r) (a : ℝ) :
    naPoint c r (a - naCut c a x) = x :=
  (naPoint_cut _ _ _ _).trans (naPoint_of_dist hx)

/-- The cut angle `naCut c a x` always lies in one turn: `0 ≤ naCut c a x ∧ naCut c a x < 2 * Real.pi`, for every centre `c`, reference angle `a` and point `x`. No hypothesis on `x` or the distances involved is needed. -/
private theorem naCut_bounds (c : P) (a : ℝ) (x : P) :
    0 ≤ naCut c a x ∧ naCut c a x < 2 * Real.pi := by
    simpa only [naCut, Set.mem_Ico, zero_add] using
      toIcoMod_mem_Ico Real.two_pi_pos 0 (a - argAt c x)

/-- The `naCut` angle of the polar point `naPoint c r (a - q)` at positive radius `r`, relative to the reference angle `a`, is the reduction of `q` modulo `2 * Real.pi` into `[0, 2 * Real.pi)`: `naCut c a (naPoint c r (a - q)) = toIcoMod Real.two_pi_pos 0 q`. The hypothesis `hr : 0 < r` is needed to read the argument of the polar point. -/
private theorem naCut_point (c : P) {r : ℝ} (hr : 0 < r) (a q : ℝ) :
    naCut c a (naPoint c r (a - q)) = toIcoMod Real.two_pi_pos 0 q := by
  rw [naCut, naPoint_arg c hr, ← self_sub_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) (a - q)]
  rw [show a - (a - q - toIocDiv Real.two_pi_pos (-Real.pi) (a-q) • (2*Real.pi)) =
    q + toIocDiv Real.two_pi_pos (-Real.pi) (a-q) • (2*Real.pi) by ring, toIcoMod_add_zsmul]

/-- For points `x` and `y` at the same positive distance `r` from `c`, the clockwise angle `cw c x y` from `x` to `y` is the reduction modulo `2 * Real.pi` into `[0, 2 * Real.pi)` of the difference of their cut angles relative to the reference angle `a`: `cw c x y = toIcoMod Real.two_pi_pos 0 (naCut c a y - naCut c a x)`. The hypotheses `hr`, `hx` and `hy` place `x` and `y` on the same circle of radius `r` around `c`. -/
private theorem naCut_cw {c x y : P} {r : ℝ} (hr : 0 < r) (hx : dist x c = r)
    (hy : dist y c = r) (a : ℝ) :
    cw c x y = toIcoMod Real.two_pi_pos 0 (naCut c a y - naCut c a x) := by
  conv_lhs => rw [← naCut_rep hx a, ← naCut_rep hy a, naPoint_cw c hr]
  congr 1
  ring

/-- For points `x` and `y` at the same positive distance `r` from `c`, the clockwise angle `cw c x y` is the difference of their cut angles relative to the reference angle `a`, plus one full turn `2 * Real.pi` exactly when the cut angle of `y` is smaller than that of `x` (the wrapped case), and plus `0` otherwise. The hypotheses `hr`, `hx` and `hy` place `x` and `y` on the same circle of radius `r` around `c`. -/
private theorem naCut_wrap {c x y : P} {r : ℝ} (hr : 0 < r) (hx : dist x c = r)
    (hy : dist y c = r) (a : ℝ) :
    cw c x y = naCut c a y - naCut c a x +
      (if naCut c a y < naCut c a x then 2 * Real.pi else 0) := by
  have hb := naCut_bounds c a x
  have hb' := naCut_bounds c a y
  rw [naCut_cw hr hx hy a]
  split
  · rw [ucf_tm_neg (by linarith) (by linarith)]
  · rw [ucf_tm_nonneg (by linarith) (by linarith), add_zero]

/-- A set `A` all of whose points lie at the same distance `r` from `center A` is not co-radial: `¬ IsCoRadial A`. Indeed, two distinct points of `A` on the same ray from `center A` would have the same direction vector, hence, having equal distance `r` from `center A`, would coincide. No hypothesis on `r` is needed. -/
private theorem naCircle_nonCoRad {A : Finset P} {r : ℝ}
    (hA : ∀ x ∈ A, dist x (center A) = r) : ¬ IsCoRadial A := by
  rintro ⟨x, hx, y, hy, hne, hray⟩
  apply hne
  exact sub_left_injective (hray.eq_of_norm_eq (by rw [← dist_eq_norm, ← dist_eq_norm, hA x hx, hA y hy]))

/-- On a non-co-radial set `A`, the clockwise orbit `cwSeq A a` starting at `a ∈ A` reaches every point `x ∈ A` at some index strictly below `A.card`: `∃ i < A.card, cwSeq A a i = x`. The hypothesis `hC : ¬ IsCoRadial A` is what makes the first `A.card` orbit terms distinct, so the orbit covers `A` before it repeats. -/
theorem naCover_range {A : Finset P} (hC : ¬ IsCoRadial A) {a : P} (ha : a ∈ A) :
    ∀ x ∈ A, ∃ i < A.card, cwSeq A a i = x := by
  have hinj : Set.InjOn (cwSeq A a) (Finset.range A.card : Set ℕ) := by
    intro i hi j hj hij
    have h1 := su_seq_rank hC ha i (Finset.mem_range.1 hi)
    have h2 := su_seq_rank hC ha j (Finset.mem_range.1 hj)
    rw [hij, h2] at h1
    exact h1.symm
  have hsub : (Finset.range A.card).image (cwSeq A a) ⊆ A := by
    rintro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact su_seq_mem ha i
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range])
  intro x hx
  rw [← heq] at hx
  obtain ⟨i, hi, he⟩ := Finset.mem_image.1 hx
  exact ⟨i, Finset.mem_range.1 hi, he⟩

/-- For a real-valued function `f` on the finite set `A` and a point `x ∈ A`, the number of points of `A` with `f`-value strictly below `f x` is strictly smaller than the number with `f`-value strictly below `f y` if and only if `f x < f y`. The hypothesis `hx : x ∈ A` is used in the reverse direction: `x` itself is counted among the points below `f y` when `f x < f y`. -/
theorem naRank_lt {A : Finset P} {f : P → ℝ} {x y : P} (hx : x ∈ A) :
    (A.filter fun z => f z < f x).card < (A.filter fun z => f z < f y).card ↔ f x < f y := by
  constructor
  · intro h
    by_contra h'
    apply (not_le_of_gt h) (Finset.card_le_card ?_)
    intro z hz
    obtain ⟨hzA, hzlt⟩ := Finset.mem_filter.1 hz
    exact Finset.mem_filter.2 ⟨hzA, hzlt.trans_le (le_of_not_gt h')⟩
  · intro h
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨hzA, hzlt⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨hzA, hzlt.trans h⟩
    intro eq
    have hm : x ∈ A.filter (fun z => f z < f y) := Finset.mem_filter.2 ⟨hx, h⟩
    rw [← eq] at hm
    exact (lt_irrefl _) (Finset.mem_filter.1 hm).2

/-- An order isomorphism `g : A → B` preserving the clockwise order, between sets `A` and `B` of equal cardinality whose points all lie at the same positive distance `r` from the common centre `c` (`center A = center B = c`), preserves strict comparisons of cut angles relative to the reference angle `a`: for `x y ∈ A`, `naCut c a (g x) < naCut c a (g y)` if and only if `naCut c a x < naCut c a y`. The hypotheses `hmA` and `hmB` say that `m` (respectively `g m`) has minimal cut angle in `A` (respectively `B`), which fixes the unwrapped comparison against `m`; `hm : m ∈ A`. -/
private theorem naCut_mono {A B : Finset P} {g : P → P} (hg : IsOrderIso A B g)
    {c : P} {r : ℝ} (hr : 0 < r) (hcA : center A = c) (hcB : center B = c)
    (hA : ∀ x ∈ A, dist x c = r) (hB : ∀ x ∈ B, dist x c = r)
    (hcard : A.card = B.card) (a : ℝ) {m : P} (hm : m ∈ A)
    (hmA : ∀ x ∈ A, naCut c a m ≤ naCut c a x)
    (hmB : ∀ x ∈ B, naCut c a (g m) ≤ naCut c a x) :
    ∀ x ∈ A, ∀ y ∈ A, naCut c a (g x) < naCut c a (g y) ↔ naCut c a x < naCut c a y := by
  have hrank : ∀ {D : Finset P} {p : P}, center D = c → (∀ x ∈ D, dist x c = r) →
      p ∈ D → (∀ x ∈ D, naCut c a p ≤ naCut c a x) → ∀ i < D.card,
      (D.filter fun z => naCut c a z < naCut c a (cwSeq D p i)).card = i := by
    intro D p hc hD hp hmin i hi
    have hh : ¬ IsCoRadial D := naCircle_nonCoRad (by simpa [hc] using hD)
    have hq : ∀ z ∈ D, cw (center D) p z = naCut c a z - naCut c a p := by
      intro z hz
      rw [hc, naCut_wrap hr (hD p hp) (hD z hz), ite_eq_right (not_lt_of_ge (hmin z hz)), add_zero]
    convert su_seq_rank hh hp i hi using 1
    congr 1
    ext z
    simp only [Finset.mem_filter]
    exact and_congr_right fun hz => by
      rw [hq z hz, hq _ (su_seq_mem hp i), sub_lt_sub_iff_right]
  have hgmem : ∀ x ∈ A, g x ∈ B := hg.1.mapsTo
  have hseq : ∀ i, g (cwSeq A m i) = cwSeq B (g m) i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [su_seq_succ, su_seq_succ, hg.2 _ (su_seq_mem hm i), ih]
  have hC : ¬ IsCoRadial A := naCircle_nonCoRad (by simpa [hcA] using hA)
  intro x hx y hy
  obtain ⟨i, hi, rfl⟩ := naCover_range hC hm x hx
  obtain ⟨j, hj, rfl⟩ := naCover_range hC hm y hy
  rw [hseq, hseq, ← naRank_lt (su_seq_mem (hgmem m hm) i), ← naRank_lt (su_seq_mem hm i)]
  rw [hrank hcB hB (hgmem m hm) hmB i (hcard ▸ hi), hrank hcB hB (hgmem m hm) hmB j (hcard ▸ hj),
    hrank hcA hA hm hmA i hi, hrank hcA hA hm hmA j hj]

/-! ## Centres of the prime set and the target polygon -/

/-- A set `S` admitting a smallest enclosing disk, as witnessed by `h : IsSED S c ρ` (every point of `S` within distance `ρ` of `c`, and no disk of smaller radius enclosing all of `S`), is nonempty: `S.Nonempty`. -/
private theorem naSED_nonempty {S : Finset P} {c : P} {ρ : ℝ} (h : IsSED S c ρ) : S.Nonempty :=
  ucf_isSED_nonempty h

/-- The smallest enclosing disk of `S` is unique: if `h : IsSED S c ρ` and `h' : IsSED S c' ρ'` both witness smallest enclosing disks of `S`, then their centres and radii agree, `c = c' ∧ ρ = ρ'`. -/
private theorem naSED_unique {S : Finset P} {c c' : P} {ρ ρ' : ℝ} (h : IsSED S c ρ)
    (h' : IsSED S c' ρ') : c = c' ∧ ρ = ρ' :=
  ucf_isSED_unique h h'

/-- The squared distance from `x` to the point `c + t • d` moved from `c` by `t` times the vector `d` expands as `dist x c ^ 2 - 2 * t * dot d (x - c) + t ^ 2 * dot d d`. No hypothesis on `x`, `c`, `d` or `t` is needed. -/
private theorem na_dist_sq (x c d : P) (t : ℝ) :
    dist x (c + t • d) ^ 2 = dist x c ^ 2 - 2 * t * dot d (x - c) + t ^ 2 * dot d d := by
  exact ucf_dist_sq_add_smul x c d t

/-- The dot product of a plane vector `d` with itself is nonnegative: `0 ≤ dot d d`, since `dot d d` is the sum of the squares of the two coordinates of `d`. No hypothesis on `d` is needed. -/
private theorem na_dot_self_nonneg (d : P) : 0 ≤ dot d d := by
  unfold dot; nlinarith [mul_self_nonneg (d.ofLp 0), mul_self_nonneg (d.ofLp 1)]

/-- Moving the centre of a smallest enclosing disk towards every point on its circle is
impossible. -/
private theorem na_move {S : Finset P} {c d : P} {r : ℝ} (h : IsSED S c r)
    (hd : ∀ e ∈ S, dist e c = r → 0 < dot d (e - c)) : False := by
  exact ucf_move h hd

/-- A smallest enclosing disk is already the smallest enclosing disk of the points on its circle. -/
private theorem na_sed_sub {S E : Finset P} {c : P} {r : ℝ} (h : IsSED S c r) (hE : E ⊆ S)
    (hEall : ∀ x ∈ S, dist x c = r → x ∈ E) : IsSED E c r :=
  ucf_sed_sub h hE hEall

/-- `E(S)` determines `SED(S)`: any set between `E(S)` and `SED(S)` has the same disk. -/
private theorem na_sed_super {S T : Finset P} (hS : S.Nonempty) (hE : extPts S ⊆ T)
    (hT : ∀ t ∈ T, dist t (center S) ≤ radius S) : IsSED T (center S) (radius S) :=
  ucf_sed_super (su_isSED_center hS) hE hT

/-- Integer lifts of the angles of a regular polygon. -/
private theorem naPoly_mem {c x : P} {r a : ℝ} {n : ℕ} (hn : 0 < n) :
    x ∈ (Finset.range n).image (polyVertex c r a n) ↔
      ∃ k : ℤ, x = naPoint c r (a + (k : ℝ) * (2*Real.pi/n)) :=
  tpPoly_mem hn

/-- Every vertex of the regular `n`-gon `(Finset.range n).image (polyVertex c r a n)` with centre `c`, radius `r` and phase `a` lies at distance `r` from `c`: if `hr : 0 ≤ r` and `x` belongs to that image, then `dist x c = r`. -/
private theorem naPoly_circle {c x : P} {r a : ℝ} (hr : 0 ≤ r) {n : ℕ}
    (hx : x ∈ (Finset.range n).image (polyVertex c r a n)) : dist x c = r :=
  tpPoly_circle hr hx

/-- The squared-distance identity for the reflection `c + (c - x)` of `x` in `c`: for any
points `c`, `x` and `o`,
`dist x o ^ 2 + dist (c + (c - x)) o ^ 2 = 2 * dist x c ^ 2 + 2 * dist c o ^ 2`.
No hypothesis on `c`, `x` or `o` is needed. -/
private theorem naDist_sq_mid (c x o : P) :
    dist x o ^ 2 + dist (c + (c - x)) o ^ 2 = 2*dist x c^2 + 2*dist c o^2 := by
  simp only [naDistSq, PiLp.sub_apply, PiLp.add_apply]
  ring

/-- A regular `n`-gon with even `n` is centrally symmetric: if `hn : 0 < n`, `he : Even n`
and `x` lies in `(Finset.range n).image (polyVertex c r a n)`, then its reflection in the
centre, `c + (c - x)`, lies in the same image. The evenness supplies a half-turn vertex
offset, so the reflected vertex is again a vertex of the polygon. -/
private theorem naPoly_anti {c x : P} {r a : ℝ} {n : ℕ} (hn : 0 < n) (he : Even n)
    (hx : x ∈ (Finset.range n).image (polyVertex c r a n)) :
    c + (c - x) ∈ (Finset.range n).image (polyVertex c r a n) := by
  obtain ⟨j, hj, rfl⟩ := (naPoly_mem hn).1 hx
  obtain ⟨m, hm⟩ := he
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have h : (m : ℝ) * (2*Real.pi/n) = Real.pi := by
    have h' : (n : ℝ) = m + m := by exact_mod_cast hm
    field_simp
    rw [h']
    ring
  refine (naPoly_mem hn).2 ⟨j + m, ?_⟩
  push_cast
  rw [add_mul, h, ← add_assoc]
  ext i
  fin_cases i <;> simp [naPoint, tpPoint, Real.cos_add_pi, Real.sin_add_pi]

/-- The centre of a regular `n`-gon with even `n` is its defining centre: if `hr : 0 ≤ r`,
`hn : 0 < n` and `he : Even n`, then
`center ((Finset.range n).image (polyVertex c r a n)) = c`. The antipodal pairs given by
`naPoly_anti` and the squared-distance identity `naDist_sq_mid` force the smallest enclosing
disk of the vertex set to be centred at `c`. -/
private theorem naPoly_center {c : P} {r a : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 0 < n)
    (he : Even n) :
    center ((Finset.range n).image (polyVertex c r a n)) = c := by
  set B := (Finset.range n).image (polyVertex c r a n)
  let x := polyVertex c r a n 0
  have hx : x ∈ B := Finset.mem_image_of_mem _ (Finset.mem_range.2 hn)
  have hy : c + (c - x) ∈ B := naPoly_anti hn he hx
  have hsed := su_isSED_center (show B.Nonempty from ⟨x, hx⟩)
  have hr' : radius B ≤ r := hsed.2 c r fun y hy => (naPoly_circle hr hy).le
  have hx' := (hsed.1 x hx).trans hr'
  have hy' := (hsed.1 _ hy).trans hr'
  have h1 : dist x (center B)^2 ≤ r^2 :=
    pow_le_pow_left₀ dist_nonneg hx' 2
  have h2 : dist (c + (c - x)) (center B)^2 ≤ r^2 :=
    pow_le_pow_left₀ dist_nonneg hy' 2
  have h := naDist_sq_mid c x (center B)
  rw [naPoly_circle hr hx] at h
  have hh : dist c (center B) = 0 := by nlinarith
  exact (dist_eq_zero.1 hh).symm

/-- Consecutive vertices of a regular `n`-gon are one polygon gap apart clockwise: if
`hr : 0 < r`, `hn : 2 ≤ n`, `hc` says the centre of
`(Finset.range n).image (polyVertex c r a n)` is `c`, and `x` lies in that image, then
`cw c x (cwNext ((Finset.range n).image (polyVertex c r a n)) x) = 2 * Real.pi / n`.
The hypothesis `hc` places the clockwise successor relative to the same centre `c` as the
vertices. -/
private theorem naPoly_step {c : P} {r a : ℝ} (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n)
    (hc : center ((Finset.range n).image (polyVertex c r a n)) = c) {x : P}
    (hx : x ∈ (Finset.range n).image (polyVertex c r a n)) :
    cw c x (cwNext ((Finset.range n).image (polyVertex c r a n)) x) = 2*Real.pi/n :=
  tpPoly_step hr hn hc hx

/-! ## The closest point and target start the same clockwise order -/

/-- Reflection in the line through `c` with direction `naPoint 0 u a` is an involution: if
`hu : 0 < u`, so the direction vector is nonzero, then `reflect c (naPoint 0 u a)` composed
with itself is the identity, i.e. `Function.Involutive (reflect c (naPoint 0 u a))`. -/
private theorem naReflect_involutive (c : P) {u : ℝ} (hu : 0 < u) (a : ℝ) :
    Function.Involutive (reflect c (naPoint 0 u a)) := by
  intro x
  conv_lhs => rw [← naPoint_of_dist (c := c) (x := x) rfl, naReflect_point c hu, naReflect_point c hu]
  rw [show 2*a - (2*a - argAt c x) = argAt c x by ring, naPoint_of_dist rfl]

/-- Reflection negates the cut angle about the reference angle `a`: if `hr : 0 < r`,
`hu : 0 < u`, `hx : dist x c = r` and `hp : 0 < naCut c a x`, then
`naCut c a (reflect c (naPoint 0 u a) x) = 2 * Real.pi - naCut c a x`. The reflected point
stays at distance `r` from `c`, and its polar angle is `2 * a - argAt c x`. -/
private theorem naReflect_angle {c x : P} {r u : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hx : dist x c = r) (a : ℝ) (hp : 0 < naCut c a x) :
    naCut c a (reflect c (naPoint 0 u a) x) = 2*Real.pi - naCut c a x := by
  have hq := naCut_bounds c a x
  conv_lhs => rw [← naCut_rep hx a, naReflect_point c hu]
  rw [show 2*a-(a-naCut c a x) = a - (2*Real.pi-naCut c a x) + (1 : ℤ) • (2*Real.pi) by
    simp; ring, naPoint_period, naCut_point _ hr, ucf_tm_nonneg (by linarith) (by linarith)]

/-- The cut angle of the reflected point relative to the opposite ray `a + Real.pi`: if
`hr : 0 < r`, `hu : 0 < u`, `hx : dist x c = r`, `hp : 0 < naCut c a x` and
`hq : naCut c a x < Real.pi`, then
`naCut c (a + Real.pi) (reflect c (naPoint 0 u a) x) = Real.pi - naCut c a x`. -/
private theorem naReflect_shift_angle {c x : P} {r u : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hx : dist x c = r) (a : ℝ) (hp : 0 < naCut c a x) (hq : naCut c a x < Real.pi) :
    naCut c (a+Real.pi) (reflect c (naPoint 0 u a) x) = Real.pi - naCut c a x := by
  conv_lhs => rw [← naCut_rep hx a, naReflect_point c hu]
  rw [show 2*a-(a-naCut c a x) = a+Real.pi-(Real.pi-naCut c a x) by ring,
    naCut_point _ hr, ucf_tm_nonneg (by linarith) (by linarith [Real.pi_pos])]

/-- The (absolute) distance from `x` to the line through `c` with direction `naPoint 0 u a`
is the sine of the cut angle, scaled: if `hr : 0 < r`, `hu : 0 < u` and `hx : dist x c = r`,
then `lineDist c (naPoint 0 u a) x = u * r * |Real.sin (naCut c a x)|`. Here `lineDist` is
the absolute cross product, so the factor `u * r` is positive and the sine enters by
absolute value. -/
private theorem naLine_sin {c x : P} {r u : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hx : dist x c = r) (a : ℝ) :
    lineDist c (naPoint 0 u a) x = u*r*|Real.sin (naCut c a x)| := by
  conv_lhs => rw [← naCut_rep hx a]
  rw [lineDist, naCross_point, show a-naCut c a x-a = -naCut c a x by ring, Real.sin_neg,
    abs_mul, abs_neg, abs_of_pos (mul_pos hu hr)]

/-- A point off the line through `c` with direction `naPoint 0 u a` has nonzero sine of its
cut angle: if `hr : 0 < r`, `hu : 0 < u`, `hx : dist x c = r` and
`h : ¬ OnLine c (naPoint 0 u a) x`, then `Real.sin (naCut c a x) ≠ 0`. By `naLine_sin`
the sine vanishes exactly when the line distance vanishes, i.e. when `x` lies on the line. -/
private theorem naSin_ne {c x : P} {r u : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hx : dist x c = r) {a : ℝ} (h : ¬ OnLine c (naPoint 0 u a) x) :
    Real.sin (naCut c a x) ≠ 0 := by
  intro hh
  apply h
  apply abs_eq_zero.1
  change lineDist c (naPoint 0 u a) x = 0
  rw [naLine_sin hr hu hx, hh, abs_zero, mul_zero]

/-- A reflection-invariant set on a circle, with no point on the axis of reflection, has even
cardinality: if `hr : 0 < r`, `hu : 0 < u`, every `x ∈ A` satisfies `dist x c = r` (`hA`),
no `x ∈ A` has `Real.sin (naCut c a x) = 0` (`hno`), and reflection in the line through `c`
with direction `naPoint 0 u a` permutes `A` (`hm`), then `Even A.card`. Reflection sends
points with positive cut-angle sine to points with negative sine, pairing the two halves. -/
private theorem naEven {A : Finset P} {c : P} {r u : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hA : ∀ x ∈ A, dist x c = r) {a : ℝ} (hno : ∀ x ∈ A, Real.sin (naCut c a x) ≠ 0)
    (hm : A.image (reflect c (naPoint 0 u a)) = A) : Even A.card := by
  let f := reflect c (naPoint 0 u a)
  let p : P → Prop := fun x => 0 < Real.sin (naCut c a x)
  have hf := naReflect_involutive c hu a
  have hmem : ∀ x ∈ A, f x ∈ A := fun x hx => hm ▸ Finset.mem_image_of_mem f hx
  have hsign : ∀ x ∈ A, Real.sin (naCut c a (f x)) = -Real.sin (naCut c a x) := by
    intro x hx
    have hpos : 0 < naCut c a x := by
      have hb := naCut_bounds c a x
      exact lt_of_le_of_ne hb.1 fun h => hno x hx (by rw [← h, Real.sin_zero])
    rw [naReflect_angle hr hu (hA x hx) a hpos, Real.sin_two_pi_sub]
  have himage : (A.filter p).image f = A.filter (fun x => ¬ p x) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨y, ⟨hy, hyp⟩, rfl⟩
      refine ⟨hmem y hy, ?_⟩
      dsimp [p] at hyp ⊢
      rw [hsign y hy]
      linarith
    · rintro ⟨hx, hxp⟩
      refine ⟨f x, ⟨hmem x hx, ?_⟩, hf x⟩
      dsimp [p] at hxp ⊢
      rw [hsign x hx]
      exact neg_pos.2 (lt_of_le_of_ne (le_of_not_gt hxp) (hno x hx))
  refine ⟨(A.filter p).card, ?_⟩
  have h := Finset.card_filter_add_card_filter_not (s := A) p
  rw [← himage, Finset.card_image_of_injective _ hf.injective] at h
  exact h.symm

/-- At most two points of a circle have cut-angle sine of absolute value `1`: if every
`x ∈ A` satisfies `dist x c = r` (`hA`) and `|Real.sin (naCut c a x)| = 1` for every `x ∈ A`,
then `A.card ≤ 2`. Such points have cut angle `Real.pi / 2` or `3 * Real.pi / 2`, i.e. they
are the two points `naPoint c r (a - Real.pi / 2)` and `naPoint c r (a + Real.pi / 2)`,
perpendicular to the ray of angle `a`. -/
private theorem naOnPerpendicular {A : Finset P} {c : P} {r a : ℝ}
    (hA : ∀ x ∈ A, dist x c = r) (h : ∀ x ∈ A, |Real.sin (naCut c a x)| = 1) :
    A.card ≤ 2 := by
  apply le_trans (Finset.card_le_card (t := {naPoint c r (a-Real.pi/2),
    naPoint c r (a+Real.pi/2)}) ?_) Finset.card_le_two
  intro x hx
  have hs := (abs_eq (zero_le_one' ℝ)).1 (h x hx)
  have hc : Real.cos (naCut c a x) = 0 := Real.cos_eq_zero_iff_sin_eq.2 hs
  rw [Finset.mem_insert, Finset.mem_singleton]
  rcases hs with hs | hs
  · left
    conv_lhs => rw [← naCut_rep (hA x hx) a]
    ext i
    fin_cases i <;> simp [naPoint, tpPoint, Real.cos_sub, Real.sin_sub, hs, hc]
  · right
    conv_lhs => rw [← naCut_rep (hA x hx) a]
    ext i
    fin_cases i <;> simp [naPoint, tpPoint, Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, hs, hc]

/-- Minimising line distance is the same as minimising absolute cut-angle sine: if
`hr : 0 < r`, `hu : 0 < u`, every `y ∈ A` satisfies `dist y c = r` (`hA`) and `x ∈ A`, then
`x` has minimal `lineDist c (naPoint 0 u a) ·` over `A` if and only if
`|Real.sin (naCut c a x)| ≤ |Real.sin (naCut c a y)|` for every `y ∈ A`. By `naLine_sin`
both quantities differ by the common positive factor `u * r`. -/
private theorem naMin_sin {A : Finset P} {c x : P} {r u : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hA : ∀ y ∈ A, dist y c = r) (hx : x ∈ A) (a : ℝ) :
    (∀ y ∈ A, lineDist c (naPoint 0 u a) x ≤ lineDist c (naPoint 0 u a) y) ↔
      ∀ y ∈ A, |Real.sin (naCut c a x)| ≤ |Real.sin (naCut c a y)| := by
  apply forall_congr'
  intro y
  apply imp_congr_right
  intro hy
  rw [naLine_sin hr hu (hA x hx), naLine_sin hr hu (hA y hy),
    mul_le_mul_iff_right₀ (mul_pos hu hr)]

private theorem naMin_not_perp {A : Finset P} {c x : P} {r a : ℝ}
    (hc : 2 < A.card) (hA : ∀ y ∈ A, dist y c = r)
    (hmin : ∀ y ∈ A, |Real.sin (naCut c a x)| ≤ |Real.sin (naCut c a y)|) :
    Real.cos (naCut c a x) ≠ 0 := by
  intro h
  have hs : |Real.sin (naCut c a x)| = 1 := by
    rcases Real.cos_eq_zero_iff_sin_eq.1 h with h | h <;> simp [h]
  exact (not_le_of_gt hc) (naOnPerpendicular hA fun y hy => by
    have hb := hmin y hy
    rw [hs] at hb
    exact le_antisymm (Real.abs_sin_le_one _) hb)

private theorem naCut_min_of_front {A : Finset P} {c x : P} {a : ℝ}
    (hfront : 0 < naCut c a x ∧ naCut c a x < Real.pi/2)
    (hno : ∀ y ∈ A, Real.sin (naCut c a y) ≠ 0)
    (hmin : ∀ y ∈ A, |Real.sin (naCut c a x)| ≤ |Real.sin (naCut c a y)|) :
    ∀ y ∈ A, naCut c a x ≤ naCut c a y := by
  intro y hy
  by_contra! h
  have hp : 0 < naCut c a y := by
    exact lt_of_le_of_ne (naCut_bounds c a y).1 fun h => hno y hy (by rw [← h, Real.sin_zero])
  have hh := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := naCut c a y) (y := naCut c a x)
    (by linarith [Real.pi_pos]) hfront.2.le h
  have hs := hmin y hy
  rw [abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hfront.1 (by linarith [Real.pi_pos])),
    abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos]))] at hs
  exact (not_le_of_gt hh) hs

private theorem naCut_positive_trig {c x : P} {a : ℝ}
    (hs : 0 < Real.sin (naCut c a x)) (hc : 0 < Real.cos (naCut c a x)) :
    0 < naCut c a x ∧ naCut c a x < Real.pi/2 := by
  obtain ⟨h0,hL⟩ := naCut_bounds c a x
  have hpos : 0 < naCut c a x := lt_of_le_of_ne h0 fun h => by rw [← h, Real.sin_zero] at hs; linarith
  have hπ : naCut c a x < Real.pi := by
    by_contra! hh
    have h := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := naCut c a x - 2*Real.pi)
      (by linarith) (by linarith)
    rw [Real.sin_sub_two_pi] at h
    linarith
  refine ⟨hpos, ?_⟩
  by_contra! hh
  have h := Real.cos_nonpos_of_pi_div_two_le_of_le hh (by linarith [Real.pi_pos])
  linarith

private theorem naChoose_ray {A : Finset P} {c : P} {r u : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hA : ∀ x ∈ A, dist x c = r) (hc : 2 < A.card) {a : ℝ}
    (hsym : A.image (reflect c (naPoint 0 u a)) = A) (hno : ∀ x ∈ A, Real.sin (naCut c a x) ≠ 0) :
    ∃ b, (b = a ∨ b = a+Real.pi) ∧ ∃ x ∈ A, (0 < naCut c b x ∧ naCut c b x < Real.pi/2) ∧
      ∀ y ∈ A, lineDist c (naPoint 0 u a) x ≤ lineDist c (naPoint 0 u a) y := by
  let f := reflect c (naPoint 0 u a)
  have hmem : ∀ x ∈ A, f x ∈ A := fun x hx => hsym ▸ Finset.mem_image_of_mem f hx
  obtain ⟨x, hx, hxmin⟩ := A.exists_min_image (lineDist c (naPoint 0 u a))
    (Finset.card_pos.1 (by omega))
  have hsxmin := (naMin_sin hr hu hA hx a).1 hxmin
  have hpos : 0 < naCut c a x := by
    exact lt_of_le_of_ne (naCut_bounds c a x).1 fun h => hno x hx (by rw [← h, Real.sin_zero])
  have hpi : naCut c a x ≠ Real.pi := fun h => hno x hx (by rw [h, Real.sin_pi])
  have hface : ∃ y ∈ A, (0 < naCut c a y ∧ naCut c a y < Real.pi) ∧
      ∀ z ∈ A, |Real.sin (naCut c a y)| ≤ |Real.sin (naCut c a z)| := by
    by_cases hh : naCut c a x < Real.pi
    · exact ⟨x, hx, ⟨hpos, hh⟩, hsxmin⟩
    · have e := naReflect_angle hr hu (hA x hx) a hpos
      have hb := naCut_bounds c a x
      refine ⟨f x, hmem x hx, ?_, ?_⟩
      · rw [e]
        have := lt_of_le_of_ne (le_of_not_gt hh) hpi.symm
        constructor <;> linarith
      · intro z hz
        rw [e, Real.sin_two_pi_sub, abs_neg]
        exact hsxmin z hz
  obtain ⟨y, hy, hyface, hymin⟩ := hface
  have hne : naCut c a y ≠ Real.pi/2 := fun h => naMin_not_perp hc hA hymin
    (by rw [h, Real.cos_pi_div_two])
  by_cases hfront : naCut c a y < Real.pi/2
  · exact ⟨a, Or.inl rfl, y, hy, ⟨hyface.1, hfront⟩, (naMin_sin hr hu hA hy a).2 hymin⟩
  · have e1 := naReflect_shift_angle hr hu (hA y hy) a hyface.1 hyface.2
    have e2 := naReflect_angle hr hu (hA y hy) a hyface.1
    refine ⟨a+Real.pi, Or.inr rfl, f y, hmem y hy, ?_, (naMin_sin hr hu hA (hmem y hy) a).2 ?_⟩
    · rw [e1]
      have := lt_of_le_of_ne (le_of_not_gt hfront) hne.symm
      constructor <;> linarith
    · intro z hz
      rw [e2, Real.sin_two_pi_sub, abs_neg]
      exact hymin z hz

private theorem naReflect_rep {c x : P} {r u : ℝ} (hu : 0 < u)
    (hx : dist x c = r) (a : ℝ) :
    reflect c (naPoint 0 u a) x = naPoint c r (a+naCut c a x) := by
  conv_lhs => rw [← naCut_rep hx a, naReflect_point c hu]
  congr 1
  ring

private theorem naPoint_anti (c : P) (r a : ℝ) :
    c + (c - naPoint c r a) = naPoint c r (a + Real.pi) := by
  ext i
  fin_cases i <;> simp [naPoint, tpPoint, Real.cos_add_pi, Real.sin_add_pi]

private theorem naLine_point {c : P} {r u : ℝ} (hr : 0 < r) (hu : 0 < u) (a b : ℝ) :
    lineDist c (naPoint 0 u a) (naPoint c r b) = u*r*|Real.sin (b-a)| := by
  rw [lineDist, naCross_point, abs_mul, abs_of_pos (mul_pos hu hr)]

private theorem naDist_to_angle {c x : P} {r : ℝ} (hx : dist x c = r) (a b : ℝ) :
    dist x (naPoint c r b)^2 = 2*r^2*(1-Real.cos (a-naCut c a x-b)) := by
  conv_lhs => rw [← naCut_rep hx a, naPoint_dist_sq]

private theorem naClosest_front {B : Finset P} {c x t : P} {r u a : ℝ}
    (hr : 0 < r) (hu : 0 < u) (hx : dist x c = r)
    (hB : ∀ y ∈ B, dist y c = r) (hcard : 2 < B.card)
    (hBsym : B.image (reflect c (naPoint 0 u a)) = B)
    (hanti : ∀ y ∈ B, c + (c - y) ∈ B)
    (hno : ∀ y ∈ B, Real.sin (naCut c a y) ≠ 0)
    (hfront : 0 < naCut c a x ∧ naCut c a x < Real.pi/2)
    (ht : t ∈ B.filter (fun y => ∀ z ∈ B,
      lineDist c (naPoint 0 u a) y ≤ lineDist c (naPoint 0 u a) z))
    (hclose : ∀ y ∈ B.filter (fun y => ∀ z ∈ B,
      lineDist c (naPoint 0 u a) y ≤ lineDist c (naPoint 0 u a) z), dist x t ≤ dist x y) :
    ∀ y ∈ B, naCut c a t ≤ naCut c a y := by
  obtain ⟨htB, htmin⟩ := Finset.mem_filter.1 ht
  let q := naCut c a t
  let p := naCut c a x
  let y := reflect c (naPoint 0 u a) t
  have hy : y ∈ B := hBsym ▸ Finset.mem_image_of_mem _ htB
  have hyr : y = naPoint c r (a+q) := naReflect_rep hu (hB t htB) a
  have hy' : c + (c-y) = naPoint c r (a+q+Real.pi) := by rw [hyr, naPoint_anti]
  have hl : ∀ b, Real.sin (b-a) = Real.sin q ∨ Real.sin (b-a) = -Real.sin q →
      naPoint c r b ∈ B → Real.cos (q-p) ≥ Real.cos (a-p-b) := by
    intro b hb hbB
    have hl := naLine_point (c := c) hr hu a b
    have hlt := naLine_sin hr hu (hB t htB) a
    have hl' : lineDist c (naPoint 0 u a) (naPoint c r b) =
        lineDist c (naPoint 0 u a) t := by
      rw [hl, hlt]
      rcases hb with hb | hb <;> simp [hb, q]
    have hd := hclose _ (Finset.mem_filter.2 ⟨hbB, fun z hz => hl'.trans_le (htmin z hz)⟩)
    have hds := pow_le_pow_left₀ dist_nonneg hd 2
    have h1 := naDist_to_angle hx a b
    have h2 : dist x t ^ 2 = 2*r^2*(1-Real.cos (q-p)) := by
      conv_lhs => rw [← naCut_rep (hB t htB) a]
      rw [naDist_to_angle hx]
      congr 3
      change a - p - (a - q) = q-p
      ring
    rw [h1, h2] at hds
    change 2*r^2*(1-Real.cos (q-p)) ≤ 2*r^2*(1-Real.cos (a-p-b)) at hds
    have hh := (mul_le_mul_iff_right₀ (show 0 < 2*r^2 by positivity)).1 hds
    linarith
  have hs : 0 < Real.sin p := Real.sin_pos_of_pos_of_lt_pi hfront.1 (by linarith [hfront.2, Real.pi_pos])
  have hc : 0 < Real.cos p := Real.cos_pos_of_mem_Ioo ⟨by linarith [hfront.1, Real.pi_pos], hfront.2⟩
  have h1 : Real.cos (q-p) ≥ Real.cos (p+q) := by
    have hh := hl (a+q) (Or.inl (by rw [show a+q-a=q by ring])) (hyr ▸ hy)
    rw [show a-p-(a+q) = -(p+q) by ring, Real.cos_neg] at hh
    exact hh
  have h2 : Real.cos (q-p) ≥ - Real.cos (p+q) := by
    have hh := hl (a+q+Real.pi)
      (Or.inr (by rw [show a+q+Real.pi-a=q+Real.pi by ring, Real.sin_add_pi]))
      (hy' ▸ hanti y hy)
    rw [show a-p-(a+q+Real.pi) = -(p+q+Real.pi) by ring, Real.cos_neg, Real.cos_add_pi] at hh
    exact hh
  rw [Real.cos_sub, Real.cos_add] at h1 h2
  have hs' : 0 < Real.sin q := by
    by_contra! h
    have hn := lt_of_le_of_ne h (hno t htB)
    nlinarith [mul_neg_of_neg_of_pos hn hs]
  have hc' : 0 < Real.cos q := by
    by_contra! h
    have hn := lt_of_le_of_ne h (naMin_not_perp hcard hB ((naMin_sin hr hu hB htB a).1 htmin))
    nlinarith [mul_neg_of_neg_of_pos hn hc]
  exact naCut_min_of_front (naCut_positive_trig hs' hc') hno ((naMin_sin hr hu hB htB a).1 htmin)

/-! ## Displacement along the clockwise orbit -/

theorem naImage_bij {A B : Finset P} {f : P → P} (h : Set.BijOn f (A : Set P) (B : Set P)) :
    A.image f = B := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact h.mapsTo hy
  · intro hx
    obtain ⟨y, hy, rfl⟩ := h.surjOn hx
    exact Finset.mem_image_of_mem _ hy

private theorem naCard_bij {A B : Finset P} {f : P → P} (h : Set.BijOn f (A : Set P) (B : Set P)) :
    A.card = B.card := by
  rw [← naImage_bij h, Finset.card_image_of_injOn h.injOn]

open scoped BigOperators in
/-- Reflection pairs the two real lifts at complementary angles. -/
private theorem naMean_cut {A : Finset P} {c : P} {r u a : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hA : ∀ x ∈ A, dist x c = r) (hno : ∀ x ∈ A, Real.sin (naCut c a x) ≠ 0)
    (hR : A.image (reflect c (naPoint 0 u a)) = A) :
    ∑ x ∈ A, naCut c a x = (A.card : ℝ)*Real.pi := by
  have h : ∑ x ∈ A, naCut c a x = ∑ x ∈ A, (2*Real.pi-naCut c a x) := by
    conv_lhs => rw [← hR, Finset.sum_image (naReflect_involutive c hu a).injective.injOn]
    apply Finset.sum_congr rfl
    intro x hx
    have hp : 0 < naCut c a x := lt_of_le_of_ne (naCut_bounds c a x).1
      fun h => hno x hx (by rw [← h, Real.sin_zero])
    exact naReflect_angle hr hu (hA x hx) a hp
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h
  linarith

private theorem naCut_displacement {c x y : P} {r : ℝ} (hy : dist y c = r) (a : ℝ) :
    naPoint c r (argAt c x - (naCut c a y - naCut c a x)) = y := by
  conv_rhs => rw [← naCut_rep hy a]
  rw [show naCut c a x = toIcoMod Real.two_pi_pos 0 (a-argAt c x) from rfl, ← self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 (a-argAt c x)]
  rw [show argAt c x - (naCut c a y -
      (a-argAt c x-toIcoDiv Real.two_pi_pos 0 (a-argAt c x) • (2*Real.pi))) =
      a-naCut c a y + (-toIcoDiv Real.two_pi_pos 0 (a-argAt c x)) • (2*Real.pi) by
    rw [neg_zsmul]; ring, naPoint_period]

open scoped BigOperators in
/-- A correspondence anchored at matching cut minima has a zero-sum displacement, whose
successor differences depend only on the source set and the uniform target gap. -/
private theorem naDisplacement_spec {A B : Finset P} {c : P} {r u a d : ℝ} {g : P → P}
    (hr : 0 < r) (hu : 0 < u) (hg : IsOrderIso A B g)
    (hcA : center A = c) (hcB : center B = c)
    (hA : ∀ x ∈ A, dist x c = r) (hB : ∀ x ∈ B, dist x c = r)
    (hnoA : ∀ x ∈ A, Real.sin (naCut c a x) ≠ 0) (hnoB : ∀ x ∈ B, Real.sin (naCut c a x) ≠ 0)
    (hRA : A.image (reflect c (naPoint 0 u a)) = A)
    (hRB : B.image (reflect c (naPoint 0 u a)) = B)
    (hgap : ∀ x ∈ B, cw c x (cwNext B x) = d) {m : P} (hm : m ∈ A)
    (hmA : ∀ x ∈ A, naCut c a m ≤ naCut c a x)
    (hmB : ∀ x ∈ B, naCut c a (g m) ≤ naCut c a x) :
    ∃ f : P → ℝ, (∑ x ∈ A, f x) = 0 ∧
      (∀ x ∈ A, f (cwNext A x) - f x = d - cw c x (cwNext A x)) ∧
      ∀ x ∈ A, naPoint c r (argAt c x - f x) = g x := by
  let f := fun x => naCut c a (g x) - naCut c a x
  have hmap : ∀ x ∈ A, g x ∈ B := hg.1.mapsTo
  have hcard := naCard_bij hg.1
  refine ⟨f, ?_, ?_, fun x hx => naCut_displacement (hB _ (hmap x hx)) a⟩
  · dsimp [f]
    rw [Finset.sum_sub_distrib, ← Finset.sum_image hg.1.injOn, naImage_bij hg.1,
      naMean_cut hr hu hB hnoB hRB, naMean_cut hr hu hA hnoA hRA, hcard, sub_self]
  · intro x hx
    let y := cwNext A x
    have hy : y ∈ A := su_next_mem hx
    have hmono := naCut_mono hg hr hcA hcB hA hB hcard a hm hmA hmB y hy x hx
    have he := naCut_wrap hr (hA x hx) (hA y hy) a
    have he' := naCut_wrap hr (hB _ (hmap x hx)) (hB _ (hmap y hy)) a
    have hh : g y = cwNext B (g x) := hg.2 x hx
    have hd : cw c (g x) (g y) = d := by rw [hh, hgap _ (hmap x hx)]
    simp only [hd, hmono] at he'
    change (naCut c a (g y)-naCut c a y)-(naCut c a (g x)-naCut c a x) = d-cw c x y
    linarith

open scoped BigOperators in
private theorem naDisplacement_unique {A : Finset P} {m : P}
    (hm : m ∈ A) (hcov : ∀ x ∈ A, ∃ i, cwSeq A m i = x) {f g d : P → ℝ} (hf : ∑ x ∈ A, f x = 0) (hg : ∑ x ∈ A, g x = 0)
    (hf' : ∀ x ∈ A, f (cwNext A x) - f x = d x)
    (hg' : ∀ x ∈ A, g (cwNext A x) - g x = d x) : ∀ x ∈ A, f x = g x := by
  have hc : ∀ i, f (cwSeq A m i) - g (cwSeq A m i) = f m - g m := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [su_seq_succ]
      have hmem := su_seq_mem hm i
      linarith [hf' _ hmem, hg' _ hmem]
  have hh : ∀ x ∈ A, f x - g x = f m - g m := by
    intro x hx
    obtain ⟨i, rfl⟩ := hcov x hx
    exact hc i
  have hsum : ∑ x ∈ A, (f x - g x) = ∑ x ∈ A, (f m - g m) :=
    Finset.sum_congr rfl hh
  rw [Finset.sum_sub_distrib, hf, hg, sub_self, Finset.sum_const, nsmul_eq_mul] at hsum
  have hn : (A.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero_of_mem hm)
  have h0 : f m - g m = 0 := (mul_eq_zero.1 hsum.symm).resolve_left hn
  exact fun x hx => sub_eq_zero.1 ((hh x hx).trans h0)

/-- If `S` is `IsValid`, then its smallest-enclosing-disk radius is positive (`0 < radius S`) and every point of `primeSet S` lies on that circle: `dist x (center S) = radius S` for all `x ∈ primeSet S`. -/
theorem naPrime_circle {S : Finset P} (hS : IsValid S) :
    0 < radius S ∧ ∀ x ∈ primeSet S, dist x (center S) = radius S := by
  have hn := hS.1
  have hsed := su_isSED_center (Finset.card_pos.1 (show 0 < S.card by omega))
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (show 1 < S.card by omega)
  have hdist := dist_triangle x (center S) y
  rw [dist_comm (center S) y] at hdist
  have hr : 0 < radius S := by
    linarith [dist_pos.2 hxy, hsed.1 x hx, hsed.1 y hy]
  refine ⟨hr, ?_⟩
  unfold primeSet
  split
  · intro t ht
    rcases Finset.mem_union.1 ht with h | h
    · exact (Finset.mem_filter.1 h).2
    · unfold principalReloc at h
      split at h
      · rename_i hp
        obtain ⟨f, hf, hrel⟩ := (Classical.choose_spec hp).1
        rw [hrel] at h
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
        exact (hf.2 z hz).1
      · simp at h
  · intro t ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ht
    have hzc : z ≠ center S := by
      intro h
      have hN : ∃ w ∈ S, w ≠ z := by
        by_contra! h'
        have hc : S.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb =>
          (h' a ha).trans (h' b hb).symm
        omega
      obtain ⟨w, hw, hwz⟩ := hN
      apply hS.2.1
      refine ⟨z, hz, w, hw, hwz.symm, ?_⟩
      rw [h, sub_self]
      exact SameRay.zero_left _
    have hd : 0 < dist z (center S) := dist_pos.2 hzc
    have he : foot S z - center S = (radius S / dist z (center S)) • (z - center S) := by
      unfold foot
      abel
    rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hd), ← dist_eq_norm]
    exact div_mul_cancel₀ _ hd.ne'

private theorem naAxis_flip (u a : ℝ) :
    naPoint 0 u (a + Real.pi) = -naPoint 0 u a := by
  ext i
  fin_cases i <;> simp [naPoint, tpPoint, Real.cos_add_pi, Real.sin_add_pi]

private theorem naLine_neg (c v x : P) : lineDist c (-v) x = lineDist c v x := by
  unfold lineDist
  rw [show cross (-v) (x-c) = -cross v (x-c) by simp [cross]; ring, abs_neg]

open scoped BigOperators in
private theorem naCase4_displacement {S : Finset P} (hS : IsValid S)
    (hna : ¬ ∃ x ∈ primeSet S, OnSomeAxis (primeSet S) x)
    {σ g : P → P} {φ : ℝ} (hσ : IsOrderIso S (primeSet S) σ)
    (hfix : ∀ x ∈ extPts S, σ x = x)
    (hg : IsOrderIso (primeSet S)
      ((Finset.range S.card).image (polyVertex (center S) (radius S) φ S.card)) g)
    (hcase : ∃ v, IsAxis (primeSet S) v ∧
      let B := (Finset.range S.card).image (polyVertex (center S) (radius S) φ S.card)
      B.image (reflect (center S) v) = B ∧ (∀ t ∈ B, ¬ OnLine (center S) v t) ∧
      ∀ x ∈ primeSet S,
        (∀ y ∈ primeSet S, lineDist (center S) v x ≤ lineDist (center S) v y) →
        g x ∈ B.filter (fun t => ∀ z ∈ B, lineDist (center S) v t ≤ lineDist (center S) v z) ∧
        ∀ t ∈ B.filter (fun t => ∀ z ∈ B, lineDist (center S) v t ≤ lineDist (center S) v z),
          dist x (g x) ≤ dist x t) :
    ∃ f : P → ℝ, (∑ x ∈ primeSet S, f x) = 0 ∧
      (∀ x ∈ primeSet S, f (cwNext (primeSet S) x) - f x =
        2*Real.pi/S.card - cw (center S) x (cwNext (primeSet S) x)) ∧
      ∀ x ∈ primeSet S, naPoint (center S) (radius S) (argAt (center S) x - f x) = g x := by
  set A := primeSet S
  set B := (Finset.range S.card).image (polyVertex (center S) (radius S) φ S.card)
  set c := center S
  set r := radius S
  have hn := hS.1
  have hn0 : 0 < S.card := by omega
  obtain ⟨hr, hA⟩ := naPrime_circle hS
  have hB : ∀ x ∈ B, dist x c = r := fun _ hx => naPoly_circle hr.le hx
  have hcardA : A.card = S.card := (naCard_bij hσ.1).symm
  have hcardB : B.card = S.card := (naCard_bij hg.1).symm.trans hcardA
  have hA2 : 2 < A.card := by omega
  have hB2 : 2 < B.card := by omega
  have hSA : extPts S ⊆ A := by
    intro x hx
    have h := hσ.1.mapsTo (Finset.mem_filter.1 hx).1
    rwa [hfix x hx] at h
  have hcA : center A = c := (naSED_unique
    (su_isSED_center (Finset.card_pos.1 (show 0 < A.card by omega)))
    (na_sed_super (Finset.card_pos.1 hn0) hSA fun t ht => (hA t ht).le)).1
  obtain ⟨v, hv, hsymB, hnoB, hnear⟩ := hcase
  have hsymA : A.image (reflect c v) = A := by
    simpa only [← hcA] using hv.2
  have hnoA : ∀ x ∈ A, ¬ OnLine c v x := fun x hx hl =>
    hna ⟨x, hx, v, hv, by rwa [hcA]⟩
  let u := dist v 0
  let a := argAt 0 v
  have hu : 0 < u := dist_pos.2 hv.1
  have hv' : v = naPoint 0 u a := (naPoint_of_dist rfl).symm
  have hnoB' : ∀ x ∈ B, ¬ OnLine c v x := hnoB
  have hsymB' : B.image (reflect c v) = B := hsymB
  obtain ⟨b, hb, m, hm, hmfront, hmmin⟩ :=
    naChoose_ray hr hu hA hA2 (hv' ▸ hsymA)
      (fun x hx => naSin_ne hr hu (hA x hx) (hv' ▸ hnoA x hx))
  have hbR : reflect c (naPoint 0 u b) = reflect c v := by
    rcases hb with rfl | rfl
    · rw [← hv']
    · funext x
      rw [naReflect_turn c hu, ← hv']
  have hbL : ∀ x, lineDist c (naPoint 0 u b) x = lineDist c v x := by
    rcases hb with rfl | rfl
    · intro x
      rw [← hv']
    · intro x
      rw [naAxis_flip, naLine_neg, ← hv']
  have hno : ∀ {D : Finset P}, (∀ x ∈ D, dist x c = r) →
      (∀ x ∈ D, ¬ OnLine c v x) → ∀ x ∈ D, Real.sin (naCut c b x) ≠ 0 := by
    intro D hD hN x hx
    apply naSin_ne hr hu (hD x hx)
    intro h
    apply hN x hx
    have he : lineDist c (naPoint 0 u b) x = 0 := abs_eq_zero.2 h
    exact abs_eq_zero.1 ((hbL x).symm.trans he)
  have hRA : A.image (reflect c (naPoint 0 u b)) = A := hbR.symm ▸ hsymA
  have hRB : B.image (reflect c (naPoint 0 u b)) = B := hbR.symm ▸ hsymB'
  have hnA := hno hA hnoA
  have hnB := hno hB hnoB'
  have heB : Even B.card := naEven hr hu hB hnB hRB
  have he : Even S.card := hcardB ▸ heB
  have hcB : center B = c := naPoly_center hr.le hn0 he
  have hstep : ∀ x ∈ B, cw c x (cwNext B x) = 2*Real.pi/S.card :=
    fun _ hx => naPoly_step hr (by omega) hcB hx
  have hmmin' : ∀ y ∈ A, lineDist c v m ≤ lineDist c v y := by
    simpa only [← hv'] using hmmin
  obtain ⟨hgm, hgclose⟩ := hnear m hm hmmin'
  have ht : g m ∈ B.filter (fun t => ∀ z ∈ B,
      lineDist c (naPoint 0 u b) t ≤ lineDist c (naPoint 0 u b) z) := by
    simpa only [hbL] using hgm
  have htclose : ∀ t ∈ B.filter (fun t => ∀ z ∈ B,
      lineDist c (naPoint 0 u b) t ≤ lineDist c (naPoint 0 u b) z), dist m (g m) ≤ dist m t := by
    simpa only [hbL] using hgclose
  apply naDisplacement_spec hr hu hg hcA hcB hA hB hnA hnB hRA hRB hstep hm
  · apply naCut_min_of_front hmfront hnA
    apply (naMin_sin hr hu hA hm b).1
    intro y hy
    exact (hbL m).trans_le ((hmmin' y hy).trans_eq (hbL y).symm)
  · exact naClosest_front hr hu (hA m hm) hB hB2 hRB (fun _ hy => naPoly_anti hn0 he hy) hnB hmfront ht htclose

/-- Fourth case of the point-target correspondence (Flocchini2017Uniform pp. 25–26, Remark 4.1.13):
when `primeSet S` has an axis of symmetry but no point on any axis, any two point-target
correspondences agree on `S`. -/
theorem targetMap_agree_noAxisPt {S : Finset P} (hS : IsValid S) (ha : HasAxis (primeSet S))
    (hno : ¬ ∃ x ∈ primeSet S, OnSomeAxis (primeSet S) x) {τ₁ τ₂ : P → P}
    (h₁ : IsTargetMap S τ₁) (h₂ : IsTargetMap S τ₂) : ∀ x ∈ S, τ₁ x = τ₂ x := by
  obtain ⟨σ₁, φ₁, g₁, hσ₁, he₁, hg₁, hτ₁, hc₁⟩ := h₁
  obtain ⟨σ₂, φ₂, g₂, hσ₂, he₂, hg₂, hτ₂, hc₂⟩ := h₂
  simp only [ha, hno, not_true_eq_false, false_and, false_or, true_and] at hc₁ hc₂
  obtain ⟨f₁, hf₁, hd₁, hp₁⟩ := naCase4_displacement hS hno hσ₁ he₁ hg₁ hc₁.2
  obtain ⟨f₂, hf₂, hd₂, hp₂⟩ := naCase4_displacement hS hno hσ₂ he₂ hg₂ hc₂.2
  have hn := hS.1
  obtain ⟨s, hs⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
  have hcov := su_cover_map hσ₁ hs (su_cover hS.2.1 hs)
  have hf := naDisplacement_unique (hσ₁.1.mapsTo hs) hcov hf₁ hf₂ hd₁ hd₂
  have heq : ∀ x ∈ primeSet S, g₁ x = g₂ x := by
    intro x hx
    rw [← hp₁ x hx, ← hp₂ x hx, hf x hx]
  have hsigma := su_sigma_eq hn hS.2.1 hσ₁ hσ₂ he₁ he₂
  intro x hx
  rw [hτ₁ x hx, hτ₂ x hx, ← hsigma x hx]
  exact heq _ (hσ₁.1.mapsTo hx)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
