module

public import MobilityMatters.Survey.PatternFormation.AsyncDisorientedThreeDefs
public import MobilityMatters.Survey.PatternFormation.Shared.DistTolocalCr
public import MobilityMatters.Survey.PatternFormation.Shared.SnapshotEqTriple
public import MobilityMatters.Survey.PatternFormation.Shared.DistSqCoordinates

@[expose] public section

/-!
# Pattern formation without agreement: three robots, shared geometry of the target sets (split of hub task 1744)

Lemmas about the target sets `threeT` of `AsyncDisorientedThreeDefs.lean` that do not depend on
the type of the pattern. The lemmas concern the straight-move adaptation of the three-robot
case of Cicerone, Di Stefano and Navarra (2019), §6, as specified in the hub task 1744
design notes (approved 4 Dec 2026).

| Statement | Lean name | Status |
| --- | --- | --- |
| a nearest point stays the unique nearest point along the segment to it | `nearest_persist` | PROVED |
| moves along the axis of an isosceles triangle keep the shape and the target | `ray_path` | PROVED |
| the rule does not depend on the order of the other two robots | `rule_symm` | PROVED |
| the target set of robot `i` of `c : Config 3` is `Rule` read with the two others | `threeT_snapshot` | PROVED |
| an injective leader configuration of three robots is not equilateral | `leader_not_equilateral` | PROVED |
| the target sets commute with every frame change (reflections included) | `threeT_equivariant` | PROVED |

Hints.  `nearest_persist`: for `t' ∈ A`, `dist z t' ≥ dist x t' - dist x z ≥ dist x t - dist x z
= dist z t`; equality forces `t'` on the ray from `x` through `z` at distance `dist x t`, so
`t' = t`.  `ray_path`: on the line `m + s • (x - m)` (`m` the midpoint, `x - m ⟂ q - p`),
`dist (m + s • v) p ^ 2 = s ^ 2 * ‖v‖ ^ 2 + (dist p q / 2) ^ 2`, strictly increasing in `s > 0`.
`threeT_equivariant`: `Frame.toLocal` is a bijective similarity; every ingredient (distances
up to one factor, `inner`/`‖·‖ ^ 2` ratios, affine combinations, `midpoint`, `SimilarTo`) is
preserved, and `kap F`, `rho F` do not move.
-/

namespace MobilityMatters.Survey.PatternFormation.AsyncDisorientedRule.Three

open MobilityMatters.Plane

/-- A point `z` on the segment from `x` to `y` is a convex combination of `x` and `y`:
there is a parameter `s` with `0 ≤ s` and `s ≤ 1` such that `z = x + s • (y - x)`.
Here `hz` records that `z` lies in `segment ℝ x y`. -/
private theorem segment_parameter {x y z : P} (hz : z ∈ segment ℝ x y) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ z = x + s • (y - x) := by
  rw [segment_eq_image] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  refine ⟨s, hs.1, hs.2, ?_⟩
  module

/-- The `i`-th coordinate of the affine point `x + s • (y - x)` is the same affine
combination of the `i`-th coordinates: `x.ofLp i + s * (y.ofLp i - x.ofLp i)`.
There are no hypotheses on `x`, `y`, `s` or `i`. -/
private theorem line_coordinate (x y : P) (s : ℝ) (i : Fin 2) :
    (x + s • (y - x)).ofLp i = x.ofLp i + s * (y.ofLp i - x.ofLp i) := rfl

/-- The squared distance between `x` and `y` in `P` is the sum of the squared
coordinate differences: `(x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2`. -/
private theorem dist_sq_coordinates (x y : P) :
    dist x y ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 :=
  MobilityMatters.Survey.PatternFormation.Shared.dist_sq_coordinates x y

/-- For nonnegative reals `a` and `b` (given by `ha : 0 ≤ a` and `hb : 0 ≤ b`), the
comparison of the squares is equivalent to the comparison of the numbers
themselves: `a ^ 2 ≤ b ^ 2 ↔ a ≤ b`. -/
private theorem sq_le_sq_iff_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 ≤ b ^ 2 ↔ a ≤ b := by
  constructor
  · intro h
    apply le_of_not_gt
    intro hba
    have hp := mul_pos (sub_pos.mpr hba) (show 0 < a + b by linarith)
    nlinarith only [h, hp]
  · intro h
    have hp := mul_nonneg (sub_nonneg.mpr h) (add_nonneg hb ha)
    nlinarith only [hp]

/-- For nonnegative reals `a` and `b` (given by `ha : 0 ≤ a` and `hb : 0 ≤ b`), equality
of the squares implies equality of the numbers: from `h : a ^ 2 = b ^ 2`, it
concludes `a = b`. -/
private theorem eq_of_sq_eq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 = b ^ 2) : a = b :=
  le_antisymm ((sq_le_sq_iff_of_nonneg ha hb).mp h.le) ((sq_le_sq_iff_of_nonneg hb ha).mp h.ge)

/-- **Nearest-point persistence**: a nearest point `t` of `A` from `x` is the only nearest point
from every point of the segment from `x` to `t` other than `x`. -/
theorem nearest_persist (A : Set P) (x t z : P) (ht : t ∈ nearest A x)
    (hz : z ∈ segment ℝ x t) (hzx : z ≠ x) : nearest A z = {t} := by
  obtain ⟨s, hs, hs₁, hzs⟩ := segment_parameter hz
  have hs' : 0 < s := by
    rcases lt_or_eq_of_le hs with h | h
    · exact h
    · exact (hzx (by simp [hzs, ← h])).elim
  have hidentity (y : P) :
      dist z y ^ 2 - dist z t ^ 2 =
        (1 - s) * (dist x y ^ 2 - dist x t ^ 2) + s * dist t y ^ 2 := by
    rw [hzs]
    simp only [dist_sq_coordinates, line_coordinate]
    ring
  have hfirst (y : P) (hy : y ∈ A) :
      0 ≤ (1 - s) * (dist x y ^ 2 - dist x t ^ 2) :=
    mul_nonneg (sub_nonneg.mpr hs₁)
      (sub_nonneg.mpr ((sq_le_sq_iff_of_nonneg dist_nonneg dist_nonneg).mpr (ht.2 y hy)))
  have hzmin : t ∈ nearest A z := by
    refine ⟨ht.1, ?_⟩
    intro y hy
    apply (sq_le_sq_iff_of_nonneg dist_nonneg dist_nonneg).mp
    have hsecond := mul_nonneg hs (sq_nonneg (dist t y))
    linarith only [hidentity y, hfirst y hy, hsecond]
  ext y
  rw [Set.mem_singleton_iff]
  constructor
  · intro hy
    apply Classical.byContradiction
    intro hne
    have hp := mul_pos hs' (pow_pos (dist_pos.mpr (fun he => hne he.symm)) 2)
    have hle := (sq_le_sq_iff_of_nonneg dist_nonneg dist_nonneg).mpr (hy.2 t ht.1)
    linarith only [hidentity y, hfirst y hy.1, hp, hle]
  · rintro rfl
    exact hzmin

/-- The midpoint `midpoint ℝ p q` of `p` and `q` lies on the line through them at the
halfway parameter: `midpoint ℝ p q = p + (1 / 2 : ℝ) • (q - p)`. -/
private theorem midpoint_on_line (p q : P) :
    midpoint ℝ p q = p + (1 / 2 : ℝ) • (q - p) := by
  rw [midpoint_eq_smul_add]
  norm_num [invOf_eq_inv]
  module

/-- The midpoint of `p` and `q` does not depend on the order of its endpoints:
`midpoint ℝ p q = midpoint ℝ q p`. -/
private theorem midpoint_swap (p q : P) : midpoint ℝ p q = midpoint ℝ q p := by
  rw [midpoint_on_line p q, midpoint_on_line q p]
  module

/-- The `i`-th coordinate of the midpoint `midpoint ℝ p q` is the average of the
`i`-th coordinates of `p` and `q`: `(midpoint ℝ p q).ofLp i = (p.ofLp i + q.ofLp i) / 2`. -/
private theorem midpoint_coordinate (p q : P) (i : Fin 2) :
    (midpoint ℝ p q).ofLp i = (p.ofLp i + q.ofLp i) / 2 := by
  rw [midpoint_on_line, line_coordinate]
  ring

/-- On the axis through the midpoint of `p` and `q`, squared leg lengths have a common
formula. Here `hx : dist x p = dist x q` says `x` is equidistant from `p` and `q`
(isosceles over `p q`); `m` is `midpoint ℝ p q` and `y = m + s • (x - m)` for an
arbitrary real `s`. Both `dist y p ^ 2` and `dist y q ^ 2` equal
`dist p q ^ 2 / 4 + s ^ 2 * dist x m ^ 2`. -/
private theorem axis_leg_squares (x p q : P) (hx : dist x p = dist x q) (s : ℝ) :
    let m := midpoint ℝ p q
    let y := m + s • (x - m)
    dist y p ^ 2 = dist p q ^ 2 / 4 + s ^ 2 * dist x m ^ 2 ∧
    dist y q ^ 2 = dist p q ^ 2 / 4 + s ^ 2 * dist x m ^ 2 := by
  dsimp only
  have h := congrArg (fun d : ℝ => d ^ 2) hx
  simp only [dist_sq_coordinates, line_coordinate, midpoint_coordinate] at h ⊢
  constructor
  · linear_combination (s / 2) * h
  · linear_combination (-s / 2) * h

/-- A point on the axis through the midpoint of `p` and `q` stays equidistant from
`p` and `q`. Here `hx : dist x p = dist x q` says `x` is equidistant from `p`
and `q`, and `y = midpoint ℝ p q + s • (x - midpoint ℝ p q)` for an arbitrary
real `s`; the conclusion is `dist y p = dist y q`. -/
private theorem axis_legs_eq (x p q : P) (hx : dist x p = dist x q) (s : ℝ) :
    let y := midpoint ℝ p q + s • (x - midpoint ℝ p q)
    dist y p = dist y q := by
  have h := axis_leg_squares x p q hx s
  exact eq_of_sq_eq_of_nonneg dist_nonneg dist_nonneg (h.1.trans h.2.symm)

/-- **Moves along the axis.** For an isosceles `x p q` (`x` off the midpoint of `pq`) and a
length `ℓ > |pq|/2`, the ray targets are one point `g`; every point `z` of the segment from `x`
to `g` is again isosceles over `pq`, has the same ray target, and its legs lie between those of
`x` and `ℓ` (strictly before `g`). -/
theorem ray_path (ℓ : ℝ) (x p q : P) (hpq : p ≠ q) (hx : dist x p = dist x q)
    (hxm : x ≠ midpoint ℝ p q) (hℓ : dist p q / 2 < ℓ) :
    ∃ g, rayTargets ℓ x p q = {g} ∧ dist g p = ℓ ∧ dist g q = ℓ ∧
      ∀ z ∈ segment ℝ x g, dist z p = dist z q ∧ z ≠ midpoint ℝ p q ∧
        rayTargets ℓ z p q = {g} ∧
        min (dist x p) ℓ ≤ dist z p ∧ dist z p ≤ max (dist x p) ℓ ∧
        (z ≠ x → dist z p ≠ dist x p) ∧ (z ≠ g → dist z p ≠ ℓ) := by
  let m := midpoint ℝ p q
  let d := dist p q / 2
  let v (s : ℝ) : P := m + s • (x - m)
  let r := Real.sqrt (ℓ ^ 2 - d ^ 2) / dist x m
  have hd : 0 < dist x m := dist_pos.mpr hxm
  have hd₀ : 0 ≤ d := (div_pos (dist_pos.mpr hpq) (by norm_num : (0 : ℝ) < 2)).le
  have hℓ₀ : 0 < ℓ := hd₀.trans_lt hℓ
  have hrad : 0 < ℓ ^ 2 - d ^ 2 := by
    have h := mul_pos (sub_pos.mpr (show d < ℓ from hℓ))
      (add_pos_of_pos_of_nonneg hℓ₀ hd₀)
    nlinarith only [h]
  have hr : 0 < r := div_pos (Real.sqrt_pos.2 hrad) hd
  have hcurve (s : ℝ) : dist (v s) p ^ 2 = d ^ 2 + s ^ 2 * dist x m ^ 2 := by
    have he : dist p q ^ 2 / 4 = d ^ 2 := by
      dsimp only [d]
      ring
    have h := (axis_leg_squares x p q hx s).1
    rw [he] at h
    exact h
  have hv1 : v 1 = x := by
    dsimp only [v]
    rw [one_smul]
    abel
  have hprod : r * dist x m = Real.sqrt (ℓ ^ 2 - d ^ 2) := by
    dsimp only [r]
    field_simp [hd.ne']
  have hrsq := congrArg (fun s : ℝ => s ^ 2) hprod
  rw [Real.sq_sqrt hrad.le] at hrsq
  have hgp : dist (v r) p = ℓ := by
    apply eq_of_sq_eq_of_nonneg dist_nonneg hℓ₀.le
    rw [hcurve]
    nlinarith only [hrsq]
  have hgq : dist (v r) q = ℓ := (axis_legs_eq x p q hx r).symm.trans hgp
  have hlt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
      dist (v a) p < dist (v b) p := by
    have hp := mul_pos (mul_pos (sub_pos.mpr hab) (show 0 < b + a by linarith))
      (pow_pos hd 2)
    have hsq : dist (v a) p ^ 2 < dist (v b) p ^ 2 := by
      rw [hcurve a, hcurve b]
      nlinarith only [hp]
    apply lt_of_not_ge
    intro hh
    exact (not_le_of_gt hsq) ((sq_le_sq_iff_of_nonneg dist_nonneg dist_nonneg).mpr hh)
  have hle {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      dist (v a) p ≤ dist (v b) p := by
    rcases lt_or_eq_of_le hab with hh | rfl
    · exact (hlt ha hh).le
    · exact le_rfl
  have hinj {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
      (he : dist (v a) p = dist (v b) p) : a = b := by
    rcases lt_trichotomy a b with h | h | h
    · exact ((ne_of_lt (hlt ha h)) he).elim
    · exact h
    · exact ((ne_of_lt (hlt hb h)) he.symm).elim
  have hline (a s : ℝ) : m + s • (v a - m) = v (s * a) := by
    change m + s • (m + a • (x - m) - m) = m + (s * a) • (x - m)
    rw [show m + a • (x - m) - m = a • (x - m) by abel, smul_smul]
  have htargets (a : ℝ) (ha : 0 < a) : rayTargets ℓ (v a) p q = {v r} := by
    ext y
    change (∃ s : ℝ, 0 < s ∧ y = m + s • (v a - m) ∧ dist y p = ℓ) ↔ y = v r
    simp only [hline]
    constructor
    · rintro ⟨s, hs, rfl, he⟩
      rw [hinj (mul_pos hs ha) hr (he.trans hgp.symm)]
    · rintro rfl
      have he : r / a * a = r := by field_simp [ha.ne']
      exact ⟨r / a, div_pos hr ha, by rw [he], hgp⟩
  refine ⟨v r, by simpa only [hv1] using htargets 1 one_pos, hgp, hgq, ?_⟩
  intro z hz
  obtain ⟨a, ha, ha₁, hza⟩ := segment_parameter hz
  let w := 1 - a + a * r
  have hw : 0 < w := by
    rcases lt_or_eq_of_le ha with h | h
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ha₁) (mul_pos h hr)
    · simp [w, ← h]
  have hzw : z = v w := by
    rw [hza]
    dsimp only [v, w]
    module
  have hb : min (dist x p) ℓ ≤ dist (v w) p ∧ dist (v w) p ≤ max (dist x p) ℓ := by
    rcases le_total 1 r with h | h
    · have h₁ := mul_nonneg ha (sub_nonneg.mpr h)
      have h₂ := mul_nonneg (sub_nonneg.mpr ha₁) (sub_nonneg.mpr h)
      have h₃ : 1 ≤ w := by dsimp only [w]; nlinarith only [h₁]
      have h₄ : w ≤ r := by dsimp only [w]; nlinarith only [h₂]
      have hl := hle one_pos h₃
      have hu := hle hw h₄
      rw [hv1] at hl
      rw [hgp] at hu
      exact ⟨(min_le_left _ _).trans hl, hu.trans (le_max_right _ _)⟩
    · have h₁ := mul_nonneg ha (sub_nonneg.mpr h)
      have h₂ := mul_nonneg (sub_nonneg.mpr ha₁) (sub_nonneg.mpr h)
      have h₃ : r ≤ w := by dsimp only [w]; nlinarith only [h₂]
      have h₄ : w ≤ 1 := by dsimp only [w]; nlinarith only [h₁]
      have hl := hle hr h₃
      have hu := hle hw h₄
      rw [hgp] at hl
      rw [hv1] at hu
      exact ⟨(min_le_right _ _).trans hl, hu.trans (le_max_left _ _)⟩
  rw [hzw]
  refine ⟨axis_legs_eq x p q hx w, ?_, htargets w hw, hb.1, hb.2, ?_, ?_⟩
  · intro he
    have hn : ‖v w - m‖ = w * dist x m := by
      rw [show v w - m = w • (x - m) by dsimp only [v]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos hw, ← dist_eq_norm]
    rw [he, sub_self, norm_zero] at hn
    exact (mul_pos hw hd).ne' hn.symm
  · intro hne he
    have he' : dist (v w) p = dist (v 1) p := by rw [hv1]; exact he
    exact hne (by rw [hinj hw one_pos he', hv1])
  · intro hne he
    exact hne (by rw [hinj hw hr (he.trans hgp.symm)])

/-- For a configuration `c : Config 3` and pairwise distinct indices `i`, `j`, `k`
(given by `hij : i ≠ j`, `hik : i ≠ k` and `hjk : j ≠ k`), the strong snapshot
of `c` is the multiset of the three positions: `strongSnapshot c = {c i, c j, c k}`. -/
private theorem snapshot_eq_triple (c : Config 3) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    strongSnapshot c = {c i, c j, c k} :=
  MobilityMatters.Survey.PatternFormation.Shared.strongSnapshot_eq_triple c i j k hij hik hjk

/-- The strong snapshot of the three-robot configuration `![p, q, t]` is the
multiset of its three positions: `strongSnapshot ![p, q, t] = {p, q, t}`. -/
private theorem snapshot_of_tuple (p q t : P) : strongSnapshot ![p, q, t] = {p, q, t} := by
  exact snapshot_eq_triple ![p, q, t] 0 1 2 (by decide) (by decide) (by decide)

/-- Swapping the first two entries of a multiset leaves it unchanged:
`p ::ₘ q ::ₘ S = q ::ₘ p ::ₘ S`. There are no hypotheses on `p`, `q` or `S`. -/
private theorem swap_first_two (p q : P) (S : Multiset P) :
    p ::ₘ q ::ₘ S = q ::ₘ p ::ₘ S :=
  Multiset.cons_swap p q S

/-- The candidate set `Cand F p q` does not depend on the order of the two other
robots: `Cand F p q = Cand F q p`. Here `F` is the pattern and `p`, `q` are the
positions of the two robots other than the robot whose candidate positions are
considered; there are no hypotheses on `F`, `p` or `q`. -/
private theorem cand_swap (F : Multiset P) (p q : P) : Cand F p q = Cand F q p := by
  have h (t : P) : MobilityMatters.Specs.SimilarTo ![p, q, t] F ↔
      MobilityMatters.Specs.SimilarTo ![q, p, t] F := by
    unfold MobilityMatters.Specs.SimilarTo
    rw [snapshot_of_tuple p q t, snapshot_of_tuple q p t]
    rw [show ({p, q, t} : Multiset P) = {q, p, t} from swap_first_two p q {t}]
  ext t
  simp only [Cand, Set.mem_ofPred_eq, h, dist_comm q p]
  tauto

/-- The squared norm of a difference expands by the inner product:
`‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * inner ℝ u v`. There are no hypotheses
on `u` or `v`. -/
private theorem norm_sub_sq (u v : P) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * inner ℝ u v := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, real_inner_comm v u]
  ring

/-- The signed parameter of the foot of the perpendicular from `x` to the line
through `p` and `q`, measured from `p` towards `q`: the foot is
`p + projection_parameter x p q • (q - p)` when `p ≠ q` (see `foot_eq_projection`).
It is defined by the formula
`(dist x p ^ 2 + dist p q ^ 2 - dist x q ^ 2) / (2 * dist p q ^ 2)`.
There are no hypotheses on `x`, `p` or `q`. -/
noncomputable def projection_parameter (x p q : P) : ℝ :=
  (dist x p ^ 2 + dist p q ^ 2 - dist x q ^ 2) / (2 * dist p q ^ 2)

/-- When `hpq : p ≠ q`, so that `dist p q ≠ 0` and the projection parameter is
well defined, the foot of the perpendicular from `x` to the line `pq` is the
affine combination `p + projection_parameter x p q • (q - p)`. -/
theorem foot_eq_projection (x p q : P) (hpq : p ≠ q) :
    foot x p q = p + projection_parameter x p q • (q - p) := by
  have hi : 2 * inner ℝ (x - p) (q - p) =
      dist x p ^ 2 + dist p q ^ 2 - dist x q ^ 2 := by
    rw [dist_comm p q, dist_eq_norm q p, dist_eq_norm x p, dist_eq_norm x q,
      show x - q = (x - p) - (q - p) by abel, norm_sub_sq (x - p) (q - p)]
    ring
  have hn : ‖q - p‖ = dist p q := by rw [dist_comm p q, dist_eq_norm]
  have hc : inner ℝ (x - p) (q - p) / dist p q ^ 2 = projection_parameter x p q := by
    unfold projection_parameter
    rw [← hi]
    field_simp [(dist_pos.mpr hpq).ne']
  rw [foot, hn, hc]

/-- The foot of the perpendicular from `x` does not depend on the order of the
endpoints of the line: `foot x p q = foot x q p`. There are no hypotheses on
`x`, `p` or `q` (the case `p = q` is included). -/
theorem foot_swap (x p q : P) : foot x p q = foot x q p := by
  by_cases h : p = q
  · subst q
    rfl
  have hc : projection_parameter x q p = 1 - projection_parameter x p q := by
    unfold projection_parameter
    rw [dist_comm q p]
    field_simp [(dist_pos.mpr h).ne']
    ring
  rw [foot_eq_projection x p q h, foot_eq_projection x q p (Ne.symm h), hc]
  module

/-- The `E2` target set `e2Targets κ x p q` does not depend on the order of the
two other robots: `e2Targets κ x p q = e2Targets κ x q p`. Here `κ` is the
constant of the `E2` condition, `x` is the robot's own position and `p`, `q`
are the positions of the two others; there are no hypotheses. -/
private theorem e2Targets_swap (κ : ℝ) (x p q : P) : e2Targets κ x p q = e2Targets κ x q p := by
  ext t
  simp only [e2Targets, Set.mem_ofPred_eq, dist_comm q p]
  constructor <;> rintro ⟨s, hs, h⟩
  · refine ⟨-s, ?_, h.elim Or.inr Or.inl⟩
    rw [hs]
    module
  · refine ⟨-s, ?_, h.elim Or.inr Or.inl⟩
    rw [hs]
    module

/-- Under `hx : dist x p = dist x q`, so that `x` is isosceles over `p q` with
apex `x`, the ray target set `rayTargets ℓ x p q` does not depend on the order
of `p` and `q`: `rayTargets ℓ x p q = rayTargets ℓ x q p`. Here `ℓ` is the
target leg length and there are no other hypotheses. -/
private theorem rayTargets_swap (ℓ : ℝ) (x p q : P) (hx : dist x p = dist x q) :
    rayTargets ℓ x p q = rayTargets ℓ x q p := by
  ext t
  simp only [rayTargets, Set.mem_ofPred_eq, midpoint_swap q p]
  constructor
  · rintro ⟨s, hs, rfl, h⟩
    exact ⟨s, hs, rfl, (axis_legs_eq x p q hx s).symm.trans h⟩
  · rintro ⟨s, hs, rfl, h⟩
    exact ⟨s, hs, rfl, (axis_legs_eq x p q hx s).trans h⟩

/-- The rule does not depend on the order of the two other robots. -/
theorem rule_symm (F : Multiset P) (x p q : P) : Rule F x p q = Rule F x q p := by
  classical
  have hk (a b c : P) : InKpq (kap F) a b c ↔ InKpq (kap F) a c b := by
    simp only [InKpq, dist_comm c b]
    exact and_comm
  have hks : KShape (kap F) x p q ↔ KShape (kap F) x q p := by
    simp only [KShape, ← hk x p q]
    tauto
  have hfoot := foot_swap x p q
  have hh : height x p q = height x q p := by simp only [height, hfoot]
  have h₁ : E1 (kap F) x p q ↔ E1 (kap F) x q p := by
    simp only [E1, ← hks, dist_comm q p, ← hh]
    tauto
  have h₂ : E2 (kap F) x p q ↔ E2 (kap F) x q p := by
    simp only [E2, ← hks, dist_comm q p, ← hh]
    tauto
  have h₃ : E3 (kap F) x p q ↔ E3 (kap F) x q p := by
    simp only [E3, ← hks, dist_comm q p]
    constructor <;> rintro ⟨hn, he, hl⟩ <;>
      exact ⟨hn, he.symm, by rw [← he]; exact hl⟩
  have hE : e1Target x p q = e1Target x q p := by
    simp only [e1Target, dist_comm q p, ← hh, ← hfoot]
  have hl : Lens x p q ↔ Lens x q p := by
    simp only [Lens, dist_comm q p]
    exact and_comm
  have ha : Apex x p q ↔ Apex x q p := by
    simp only [Apex, dist_comm q p]
    constructor <;> rintro ⟨he, hh'⟩ <;> exact ⟨he.symm, by rw [← he]; exact hh'⟩
  have hb : (x = p ∨ x = q ∨ p = q) ↔ (x = q ∨ x = p ∨ q = p) := by
    constructor
    · rintro (hp | hq | he)
      · exact Or.inr (Or.inl hp)
      · exact Or.inl hq
      · exact Or.inr (Or.inr he.symm)
    · rintro (hq | hp | he)
      · exact Or.inr (Or.inl hq)
      · exact Or.inl hp
      · exact Or.inr (Or.inr he.symm)
  simp only [Rule, ← hb]
  by_cases hbad : x = p ∨ x = q ∨ p = q
  · simp only [ite_eq_left hbad]
  · simp only [ite_eq_right hbad]
    by_cases htype : IsTypeII F
    · simp only [ite_eq_left htype, ruleII, ← hl, ← ha, ← cand_swap F p q,
        dist_comm q p]
      by_cases h : Apex x p q
      · simp only [ite_eq_left h, ← rayTargets_swap _ x p q h.1]
      · simp only [ite_eq_right h]
    · simp only [ite_eq_right htype, ruleI, ← hk x p q, ← h₁, ← h₂, ← h₃,
        ← cand_swap F p q, ← hE, ← e2Targets_swap (kap F) x p q,
        dist_comm q p]
      by_cases h : E3 (kap F) x p q
      · simp only [ite_eq_left h, ← rayTargets_swap _ x p q h.2.1]
      · simp only [ite_eq_right h]

/-- Cancelling a common head: if `h : x ::ₘ A = x ::ₘ B`, then the tails are
equal, `A = B`. There are no hypotheses on `x`, `A` or `B` beyond `h`. -/
private theorem cancel_snapshot_head (x : P) (A B : Multiset P) (h : x ::ₘ A = x ::ₘ B) :
    A = B :=
  (Multiset.cons_inj_right x).mp h

/-- A two-element multiset equality determines the pairs up to order: from
`h : ({p, q} : Multiset P) = {a, b}` it follows that either `a = p ∧ b = q` or
`a = q ∧ b = p`. There are no distinctness hypotheses on `p`, `q`, `a` or `b`. -/
private theorem pair_eq_cases (p q a b : P) (h : ({p, q} : Multiset P) = {a, b}) :
    (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
  have ha : a ∈ ({p, q} : Multiset P) := by rw [h]; simp
  have he : a = p ∨ a = q := by
    change a ∈ p ::ₘ {q} at ha
    simpa only [Multiset.mem_cons, Multiset.mem_singleton] using ha
  rcases he with hap | haq
  · subst a
    have hh : ({q} : Multiset P) = {b} := cancel_snapshot_head p _ _ h
    have hm : b ∈ ({q} : Multiset P) := by rw [hh]; simp
    exact Or.inl ⟨rfl, by simpa using hm⟩
  · subst a
    have hh : ({p} : Multiset P) = {b} :=
      cancel_snapshot_head q _ _ ((swap_first_two p q 0).symm.trans h)
    have hm : b ∈ ({p} : Multiset P) := by rw [hh]; simp
    exact Or.inr ⟨rfl, by simpa using hm⟩

/-- The target set of robot `i` of a configuration of three robots is the rule read with the two
other robots. -/
theorem threeT_snapshot (F : Multiset P) (c : Config 3) (i j k : Fin 3) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    threeT F (strongSnapshot c) (c i) = Rule F (c i) (c j) (c k) := by
  rw [snapshot_eq_triple c i j k hij hik hjk]
  ext t
  simp only [threeT, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨a, b, he, ht⟩ | ⟨hn, -⟩)
    · have hp : ({c j, c k} : Multiset P) = {a, b} :=
        cancel_snapshot_head (c i) _ _ he
      rcases pair_eq_cases (c j) (c k) a b hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ht
      · rwa [rule_symm F (c i) (c k) (c j)] at ht
    · exact (hn ⟨c j, c k, rfl⟩).elim
  · intro ht
    exact Or.inl ⟨c j, c k, rfl, ht⟩

/-- An injective leader configuration of three robots is not an equilateral triangle. -/
theorem leader_not_equilateral (c : Config 3) (hc : Function.Injective c)
    (hL : IsLeaderConfig c) :
    ¬ (dist (c 0) (c 1) = dist (c 0) (c 2) ∧ dist (c 0) (c 1) = dist (c 1) (c 2)) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨i, hi⟩ := hL
  let φ : Fin 3 → Fin 3 := ![1, 2, 0]
  have hdist : ∀ j k, dist (c (φ j)) (c (φ k)) = dist (c j) (c k) := by
    intro j k
    fin_cases j <;> fin_cases k <;>
      simp [φ, ← h₁, ← h₂, dist_comm (c 1) (c 0), dist_comm (c 2) (c 0),
        dist_comm (c 2) (c 1)]
  have hne : ∀ j, φ j ≠ j := by
    intro j
    fin_cases j <;> decide
  exact hne i (hc (hi φ hdist))

/-- A frame change scales distances by the frame's scale: for a frame `F`,
`dist (F.toLocal x) (F.toLocal y) = F.scale * dist x y`. There are no
hypotheses on `F`, `x` or `y`. -/
private theorem toLocal_dist (F : Frame) (x y : P) :
    dist (F.toLocal x) (F.toLocal y) = F.scale * dist x y :=
  MobilityMatters.Survey.PatternFormation.Shared.frame_dist_toLocal F x y

/-- A frame change preserves affine combinations along a direction: for a frame
`Fr` and any real `s`, `Fr.toLocal (x + s • (q - p))` equals
`Fr.toLocal x + s • (Fr.toLocal q - Fr.toLocal p)`. There are no hypotheses on
`Fr`, `x`, `p`, `q` or `s`. -/
private theorem toLocal_parallel (Fr : Frame) (x p q : P) (s : ℝ) :
    Fr.toLocal (x + s • (q - p)) =
      Fr.toLocal x + s • (Fr.toLocal q - Fr.toLocal p) := by
  have hc (a : P) (i : Fin 2) : (Fr.toLocal a).ofLp i =
      Fr.scale * (Fr.R i 0 * (a.ofLp 0 - Fr.origin.ofLp 0) +
                  Fr.R i 1 * (a.ofLp 1 - Fr.origin.ofLp 1)) := by
    simp only [Frame.toLocal, WithLp.ofLp_toLp, WithLp.ofLp_sub, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  apply (WithLp.equiv (2 : ENNReal) (Fin 2 → ℝ)).injective
  funext i
  have hcoord (a b c : P) (j : Fin 2) :
      (a + s • (c - b)).ofLp j = a.ofLp j + s * (c.ofLp j - b.ofLp j) := rfl
  change (Fr.toLocal (x + s • (q - p))).ofLp i =
    (Fr.toLocal x + s • (Fr.toLocal q - Fr.toLocal p)).ofLp i
  simp only [hcoord, hc]
  ring

private theorem toLocal_line (Fr : Frame) (p q : P) (s : ℝ) :
    Fr.toLocal (p + s • (q - p)) =
      Fr.toLocal p + s • (Fr.toLocal q - Fr.toLocal p) :=
  toLocal_parallel Fr p p q s

private theorem toLocal_midpoint (Fr : Frame) (p q : P) :
    Fr.toLocal (midpoint ℝ p q) = midpoint ℝ (Fr.toLocal p) (Fr.toLocal q) := by
  simp only [midpoint_on_line, toLocal_line]

private theorem toLocal_injective (Fr : Frame) : Function.Injective Fr.toLocal :=
  Function.LeftInverse.injective Fr.toGlobal_toLocal

private theorem toLocal_surjective (Fr : Frame) : Function.Surjective Fr.toLocal :=
  fun y => ⟨Fr.toGlobal y, Fr.toLocal_toGlobal y⟩

private theorem toLocal_foot (Fr : Frame) (x p q : P) :
    Fr.toLocal (foot x p q) = foot (Fr.toLocal x) (Fr.toLocal p) (Fr.toLocal q) := by
  by_cases hpq : p = q
  · subst q
    simp [foot]
  have hpq' : Fr.toLocal p ≠ Fr.toLocal q := fun h => hpq (toLocal_injective Fr h)
  have hc : projection_parameter (Fr.toLocal x) (Fr.toLocal p) (Fr.toLocal q) =
      projection_parameter x p q := by
    simp only [projection_parameter, toLocal_dist]
    field_simp [Fr.scale_pos.ne', (dist_pos.mpr hpq).ne']
  rw [foot_eq_projection x p q hpq,
    foot_eq_projection (Fr.toLocal x) (Fr.toLocal p) (Fr.toLocal q) hpq',
    hc, toLocal_line]

private theorem toLocal_height (Fr : Frame) (x p q : P) :
    height (Fr.toLocal x) (Fr.toLocal p) (Fr.toLocal q) = Fr.scale * height x p q := by
  simp only [height, ← toLocal_foot, toLocal_dist]

private theorem toLocal_e1Target (Fr : Frame) (x p q : P) :
    Fr.toLocal (e1Target x p q) = e1Target (Fr.toLocal x) (Fr.toLocal p) (Fr.toLocal q) := by
  have hc : 2 * (Fr.scale * dist p q) / (Fr.scale * height x p q) =
      2 * dist p q / height x p q := by
    by_cases h : height x p q = 0
    · simp [h]
    · field_simp [Fr.scale_pos.ne', h]
  simp only [e1Target, ← toLocal_foot, toLocal_height, toLocal_dist,
    hc, toLocal_line]

private theorem map_snapshot_triple (f : P → P) (x p q : P) :
    ({x, p, q} : Multiset P).map f = {f x, f p, f q} := by
  change Multiset.map f (x ::ₘ p ::ₘ {q}) = f x ::ₘ f p ::ₘ {f q}
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_singleton]

private theorem map_toLocal_injective (Fr : Frame) : Function.Injective (Multiset.map Fr.toLocal) := by
  intro S T h
  have he := congrArg (Multiset.map Fr.toGlobal) h
  have hid : Fr.toGlobal ∘ Fr.toLocal = id := funext Fr.toGlobal_toLocal
  simpa only [Multiset.map_map, hid, Multiset.map_id] using he

private theorem toLocal_similarTo_iff (Fr : Frame) (F : Multiset P) (p q t : P) :
    MobilityMatters.Specs.SimilarTo ![Fr.toLocal p, Fr.toLocal q, Fr.toLocal t] F ↔
      MobilityMatters.Specs.SimilarTo ![p, q, t] F := by
  have hmap : strongSnapshot ![Fr.toLocal p, Fr.toLocal q, Fr.toLocal t] =
      (strongSnapshot ![p, q, t]).map Fr.toLocal := by
    rw [snapshot_of_tuple, snapshot_of_tuple, map_snapshot_triple]
  unfold MobilityMatters.Specs.SimilarTo
  rw [hmap]
  constructor
  · rintro ⟨σ, ⟨r, hr, hσ⟩, h⟩
    refine ⟨Fr.toGlobal ∘ σ, ⟨r / Fr.scale, div_pos hr Fr.scale_pos, ?_⟩, ?_⟩
    · intro a b
      have he := toLocal_dist Fr (Fr.toGlobal (σ a)) (Fr.toGlobal (σ b))
      rw [Fr.toLocal_toGlobal, Fr.toLocal_toGlobal, hσ] at he
      change dist (Fr.toGlobal (σ a)) (Fr.toGlobal (σ b)) = r / Fr.scale * dist a b
      field_simp [Fr.scale_pos.ne']
      nlinarith only [he]
    · apply map_toLocal_injective Fr
      have he : Fr.toLocal ∘ (Fr.toGlobal ∘ σ) = σ := by
        funext a
        exact Fr.toLocal_toGlobal (σ a)
      simpa only [Multiset.map_map, he] using h
  · rintro ⟨σ, ⟨r, hr, hσ⟩, h⟩
    refine ⟨Fr.toLocal ∘ σ, ⟨Fr.scale * r, mul_pos Fr.scale_pos hr, ?_⟩, ?_⟩
    · intro a b
      change dist (Fr.toLocal (σ a)) (Fr.toLocal (σ b)) = _
      rw [toLocal_dist, hσ, mul_assoc]
    · rw [h, Multiset.map_map]

private theorem toLocal_mem_rule_iff (Fr : Frame) (F : Multiset P) (x p q t : P) :
    Fr.toLocal t ∈ Rule F (Fr.toLocal x) (Fr.toLocal p) (Fr.toLocal q) ↔
      t ∈ Rule F x p q := by
  classical
  have hinj := toLocal_injective Fr
  have hd := toLocal_dist Fr
  have hmul (a b : ℝ) : Fr.scale * a = Fr.scale * b ↔ a = b := by
    constructor
    · exact mul_left_cancel₀ Fr.scale_pos.ne'
    · exact congrArg (Fr.scale * ·)
  have hbound (a b c κ : ℝ) :
      Fr.scale * a + κ * (Fr.scale * b) ≤ Fr.scale * c ↔ a + κ * b ≤ c := by
    rw [show Fr.scale * a + κ * (Fr.scale * b) = Fr.scale * (a + κ * b) by ring,
      mul_le_mul_iff_right₀ Fr.scale_pos]
  have hk (a b c : P) :
      InKpq (kap F) (Fr.toLocal a) (Fr.toLocal b) (Fr.toLocal c) ↔ InKpq (kap F) a b c := by
    simp only [InKpq, hd, hbound]
  have hks : KShape (kap F) (Fr.toLocal x) (Fr.toLocal p) (Fr.toLocal q) ↔
      KShape (kap F) x p q := by simp only [KShape, hk]
  have htwo (a : ℝ) : 2 * (Fr.scale * a) = Fr.scale * (2 * a) := by ring
  have h₁ : E1 (kap F) (Fr.toLocal x) (Fr.toLocal p) (Fr.toLocal q) ↔ E1 (kap F) x p q := by
    simp only [E1, hks, hd, toLocal_height, htwo, mul_lt_mul_iff_right₀ Fr.scale_pos]
  have h₂ : E2 (kap F) (Fr.toLocal x) (Fr.toLocal p) (Fr.toLocal q) ↔ E2 (kap F) x p q := by
    simp only [E2, hks, hd, toLocal_height, htwo, mul_lt_mul_iff_right₀ Fr.scale_pos,
      mul_le_mul_iff_right₀ Fr.scale_pos]
  have h₃ : E3 (kap F) (Fr.toLocal x) (Fr.toLocal p) (Fr.toLocal q) ↔ E3 (kap F) x p q := by
    simp only [E3, hks, hd, hmul, mul_lt_mul_iff_right₀ Fr.scale_pos]
  have hl : Lens (Fr.toLocal x) (Fr.toLocal p) (Fr.toLocal q) ↔ Lens x p q := by
    simp only [Lens, hd, mul_lt_mul_iff_right₀ Fr.scale_pos]
  have ha : Apex (Fr.toLocal x) (Fr.toLocal p) (Fr.toLocal q) ↔ Apex x p q := by
    simp only [Apex, hd, hmul, mul_lt_mul_iff_right₀ Fr.scale_pos]
  have hc (y : P) : Fr.toLocal y ∈ Cand F (Fr.toLocal p) (Fr.toLocal q) ↔ y ∈ Cand F p q := by
    simp only [Cand, Set.mem_ofPred_eq, toLocal_similarTo_iff, hd, mul_le_mul_iff_right₀ Fr.scale_pos]
  have hn : Fr.toLocal t ∈ nearest (Cand F (Fr.toLocal p) (Fr.toLocal q)) (Fr.toLocal x) ↔
      t ∈ nearest (Cand F p q) x := by
    change (_ ∧ _) ↔ (_ ∧ _)
    constructor
    · rintro ⟨ht, h⟩
      refine ⟨(hc t).mp ht, ?_⟩
      intro y hy
      have he := h (Fr.toLocal y) ((hc y).mpr hy)
      simpa only [hd, mul_le_mul_iff_right₀ Fr.scale_pos] using he
    · rintro ⟨ht, h⟩
      refine ⟨(hc t).mpr ht, ?_⟩
      intro y hy
      obtain ⟨z, rfl⟩ := toLocal_surjective Fr y
      simp only [hd, mul_le_mul_iff_right₀ Fr.scale_pos]
      exact h z ((hc z).mp hy)
  have he₁ : Fr.toLocal t ∈ ({e1Target (Fr.toLocal x) (Fr.toLocal p) (Fr.toLocal q)} : Set P) ↔
      t ∈ ({e1Target x p q} : Set P) := by
    simp only [Set.mem_singleton_iff, ← toLocal_e1Target, hinj.eq_iff]
  have hdiff (a b c κ : ℝ) :
      Fr.scale * a - Fr.scale * b = κ * (Fr.scale * c) ↔ a - b = κ * c := by
    rw [← mul_sub, show κ * (Fr.scale * c) = Fr.scale * (κ * c) by ring, hmul]
  have he₂ : Fr.toLocal t ∈ e2Targets (kap F) (Fr.toLocal x) (Fr.toLocal p) (Fr.toLocal q) ↔
      t ∈ e2Targets (kap F) x p q := by
    simp only [e2Targets, Set.mem_ofPred_eq, ← toLocal_parallel, hinj.eq_iff, hd,
      mul_le_mul_iff_right₀ Fr.scale_pos, hdiff]
  have hr (ℓ : ℝ) :
      Fr.toLocal t ∈ rayTargets (Fr.scale * ℓ) (Fr.toLocal x) (Fr.toLocal p) (Fr.toLocal q) ↔
        t ∈ rayTargets ℓ x p q := by
    simp only [rayTargets, Set.mem_ofPred_eq, ← toLocal_midpoint, ← toLocal_line,
      hinj.eq_iff, hd, hmul]
  have hr₁ : Fr.toLocal t ∈ rayTargets (dist (Fr.toLocal p) (Fr.toLocal q) / (1 + kap F))
        (Fr.toLocal x) (Fr.toLocal p) (Fr.toLocal q) ↔
      t ∈ rayTargets (dist p q / (1 + kap F)) x p q := by
    rw [hd, mul_div_assoc]
    exact hr _
  have hr₂ : Fr.toLocal t ∈ rayTargets (rho F * dist (Fr.toLocal p) (Fr.toLocal q))
        (Fr.toLocal x) (Fr.toLocal p) (Fr.toLocal q) ↔
      t ∈ rayTargets (rho F * dist p q) x p q := by
    rw [hd, show rho F * (Fr.scale * dist p q) = Fr.scale * (rho F * dist p q) by ring]
    exact hr _
  have hstay : Fr.toLocal t ∈ ({Fr.toLocal x} : Set P) ↔ t ∈ ({x} : Set P) := by
    simp only [Set.mem_singleton_iff, hinj.eq_iff]
  simp only [Rule, hinj.eq_iff]
  split_ifs
  · exact hstay
  · simp only [ruleII, hl, ha]
    split_ifs
    · exact hn
    · exact hr₂
    · exact hstay
  · simp only [ruleI, hk, h₁, h₂, h₃]
    split_ifs
    · exact hn
    · exact he₁
    · exact he₂
    · exact hr₁
    · exact hstay

/-- **The target sets commute with every frame change** (every similarity of the plane,
reflections included): `IsFrameEquivariantSet (threeT F)` of `AsyncDisorientedManySet.lean`. -/
theorem threeT_equivariant (F : Multiset P) (Fr : Frame) (S : Multiset P) (x : P) :
    threeT F (S.map Fr.toLocal) (Fr.toLocal x) = Fr.toLocal '' threeT F S x := by
  ext y
  obtain ⟨t, rfl⟩ := toLocal_surjective Fr y
  have hinj := toLocal_injective Fr
  have hshape (p q : P) :
      S.map Fr.toLocal = {Fr.toLocal x, Fr.toLocal p, Fr.toLocal q} ↔ S = {x, p, q} := by
    rw [← map_snapshot_triple Fr.toLocal x p q]
    exact (map_toLocal_injective Fr).eq_iff
  have hs : (∃ a b : P, S.map Fr.toLocal = {Fr.toLocal x, a, b}) ↔
      ∃ p q : P, S = {x, p, q} := by
    constructor
    · rintro ⟨a, b, h⟩
      obtain ⟨p, rfl⟩ := toLocal_surjective Fr a
      obtain ⟨q, rfl⟩ := toLocal_surjective Fr b
      exact ⟨p, q, (hshape p q).mp h⟩
    · rintro ⟨p, q, h⟩
      exact ⟨Fr.toLocal p, Fr.toLocal q, (hshape p q).mpr h⟩
  have hr : (∃ a b : P, S.map Fr.toLocal = {Fr.toLocal x, a, b} ∧
        Fr.toLocal t ∈ Rule F (Fr.toLocal x) a b) ↔
      ∃ p q : P, S = {x, p, q} ∧ t ∈ Rule F x p q := by
    constructor
    · rintro ⟨a, b, h, ht⟩
      obtain ⟨p, rfl⟩ := toLocal_surjective Fr a
      obtain ⟨q, rfl⟩ := toLocal_surjective Fr b
      exact ⟨p, q, (hshape p q).mp h, (toLocal_mem_rule_iff Fr F x p q t).mp ht⟩
    · rintro ⟨p, q, h, ht⟩
      exact ⟨Fr.toLocal p, Fr.toLocal q, (hshape p q).mpr h,
        (toLocal_mem_rule_iff Fr F x p q t).mpr ht⟩
  have hmem : Fr.toLocal t ∈ threeT F (S.map Fr.toLocal) (Fr.toLocal x) ↔
      t ∈ threeT F S x := by
    simp only [threeT, Set.mem_ofPred_eq, hr, hs, hinj.eq_iff]
  rw [hmem]
  constructor
  · intro ht
    exact ⟨t, ht, rfl⟩
  · rintro ⟨u, hu, he⟩
    exact (hinj he) ▸ hu

end MobilityMatters.Survey.PatternFormation.AsyncDisorientedRule.Three
