module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrSedSub
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrMove
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrDistSq
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularSED3
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleRegularDisk

@[expose] public section

/-!
# Uniform circle formation in ASYNC: radial moves inside `SED/3` (Lemma 5.3.4)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.4 pp. 59-60.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.4 pp. 59-60 | `radial_interior_freezes` | PROVED (hypothesis `hclean`, coordinator ruling 25 Nov 2026) |
| Theorem 5.2.5 use, procedures p. 35-36 | `rif_dest` | PROVED |
| proof of Lemma 5.3.4 p. 60 (run invariant) | `rifInv`, `rif_step_geo`, `rif_run_step` | PROVED |
| proof of Lemma 5.3.4 p. 60 (termination, `delta = 1`) | `rif_robot_exits` | PROVED |

Proof. Let `c, R` be the centre and radius of `SED` at `t0`. The invariant `rifInv` (clean legs;
robots outside the interior of `SED/3` at `t0` stand still; the others stay in `SED/3`, and one
short of its pending end is in the interior) keeps `SED` fixed (`rif_inv_sed`, the points of `SEC`
stay), so every *Look* sees a configuration that is not Regular (it has an interior point),
Pre-regular (`preRegular_not_inSED3`), Central, Half-disk or Co-radial (`rif_class`), nor Valid
and Waiting; the interior robots go radially to `SEC/3`, the others stay (`rif_dest`). Radial
legs keep `LegsClean` (`rif_clean_mono`). After its first *Look* an interior robot only moves
outward and each completed *Move* reaches `SEC/3` or advances by at least `1`
(`stopPoint_reaches_or_far`), so it leaves the interior for good (`rif_robot_exits`). At the
first time with no robot in the interior every pending move has ended (frozen), and the
configuration, with `n ≥ 5` robots and not Co-radial or Half-disk, is Valid or Invalid. The SED
helpers `rif_move`, `rif_sed_sub` are copies of `fr_move`, `fr_sed_sub`
(`AsyncCircleFrameReloc`), copied to keep the import closure small.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A robot that is not frozen in Lemma 5.3.4. It stands in the interior of `SED/3`, off the
centre, and the end of its pending move lies on the segment from its position to a point of
`SEC/3` in the same open main sector of the configuration without it (p. 59). The pending end is
the non-rigid stop (`delta = 1`), so it lies on that segment rather than always on `SEC/3`. -/
def EarlyRadial (S : Finset P) (x d : P) : Prop :=
  x ≠ center S ∧ InInt3 S x ∧ ∃ q, OnSEC3 S q ∧ d ∈ segment ℝ x q ∧
    SameSector (center S) (S.erase x) x q

/-- The legs `x i → d i` are clean around the centre `c`: for every choice of points on the
legs, no point is at the centre, no two robots are co-radial, and the robots are not in a closed
half-plane through the centre. Radial moves outward keep every direction, so this is the run
invariant that the proof of Lemma 5.3.4 asserts (p. 60). Added by the coordinator ruling of
25 Nov 2026 on #1228: without it `EarlyRadial` admits overlapping wedges of adjacent movers that
stop co-radial (x = 3∠10° → 10∠25°, y = 6∠30° → 10∠15°). -/
def LegsClean {n : ℕ} (c : P) (x d : Fin n → P) : Prop :=
  ∀ y : Fin n → P, (∀ i, y i ∈ segment ℝ (x i) (d i)) →
    (∀ i, y i ≠ c) ∧ (∀ i j, i ≠ j → ¬ SameRay ℝ (y i - c) (y j - c)) ∧
      ¬ ∃ v : P, v ≠ 0 ∧ ∀ i, cross v (y i - c) ≤ 0

/-! ## Helpers: the smallest enclosing disk (copied and renamed from `AsyncCircleFrameReloc`,
to keep the import closure small) -/

/-- Squared distance from `x` to the point `c + t • d`, expanded in `t`.
The conclusion is `dist x (c + t • d) ^ 2 = dist x c ^ 2 - 2 * t * dot d (x - c) + t ^ 2 * dot d d`.
No hypothesis is imposed on `x`, `c`, `d` or `t`. -/
theorem rif_dist_sq (x c d : P) (t : ℝ) :
    dist x (c + t • d) ^ 2 = dist x c ^ 2 - 2 * t * dot d (x - c) + t ^ 2 * dot d d := by
  exact ucf_dist_sq_add_smul x c d t

/-- The dot product of a plane vector `d` with itself is nonnegative.
The conclusion is `0 ≤ dot d d`; no hypothesis is imposed on `d`. -/
theorem rif_dot_self_nonneg (d : P) : 0 ≤ dot d d := by
  unfold dot; nlinarith [mul_self_nonneg (d.ofLp 0), mul_self_nonneg (d.ofLp 1)]

/-- No direction strictly improves every boundary point of a smallest enclosing disk.
`h` says `c` and `r` are the centre and radius of a smallest enclosing disk of `S` (`IsSED`:
every point of `S` is within `r` of `c`, and no disk covering `S` has smaller radius).
`hd` says that for every `e ∈ S` on the circle, `dist e c = r`, the direction `d` has
`0 < dot d (e - c)`, i.e. moving `c` a little along `d` would strictly decrease the distance
to `e`. The hypotheses are contradictory, so the conclusion is `False`. -/
theorem rif_move {S : Finset P} {c d : P} {r : ℝ} (h : IsSED S c r)
    (hd : ∀ e ∈ S, dist e c = r → 0 < dot d (e - c)) : False := by
  exact ucf_move h hd

/-- The boundary points of a smallest enclosing disk already determine it.
`h` says `c` and `r` are the centre and radius of a smallest enclosing disk of `S` (`IsSED`).
`hE` says `E ⊆ S`, and `hEall` says every `x ∈ S` with `dist x c = r` lies in `E`.
The conclusion is `IsSED E c r`: the same `c` and `r` are a smallest enclosing disk of `E`. -/
theorem rif_sed_sub {S E : Finset P} {c : P} {r : ℝ} (h : IsSED S c r) (hE : E ⊆ S)
    (hEall : ∀ x ∈ S, dist x c = r → x ∈ E) : IsSED E c r :=
  ucf_sed_sub h hE hEall

/-- The smallest enclosing disk is kept when the points of `SEC` stay and no point leaves the
disk. -/
theorem rif_sed_keep {S T : Finset P} (hS : S.Nonempty)
    (hin : ∀ y ∈ T, dist y (center S) ≤ radius S) (hsec : ∀ y ∈ S, OnSEC S y → y ∈ T) :
    center T = center S ∧ radius T = radius S := by
  classical
  have h := isSED_center hS
  have hE := rif_sed_sub h (Finset.filter_subset (OnSEC S) S)
    (fun x hx hd => Finset.mem_filter.2 ⟨hx, hd⟩)
  have hT : IsSED T (center S) (radius S) :=
    ⟨hin, fun c' ρ' hcov => hE.2 c' ρ' fun x hx =>
      hcov x (hsec x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2)⟩
  exact isSED_unique (isSED_center (isSED_nonempty hT)) hT

/-! ## Helpers: segments and rays -/

/-- The degenerate segment from `p` to `p` contains only `p`.
The hypothesis `h` says `q ∈ segment ℝ p p`; the conclusion is `q = p`. -/
theorem rif_seg_self {p q : P} (h : q ∈ segment ℝ p p) : q = p := by
  rwa [segment_same, Set.mem_singleton_iff] at h

/-- A closed ball around `c` is convex: a point on the segment between two points in it stays in it.
`hx` and `hy` say `x` and `y` are within distance `ρ` of `c`, and `hp` says
`p ∈ segment ℝ x y`. The conclusion is `dist p c ≤ ρ`. -/
theorem rif_seg_le {c x y p : P} {ρ : ℝ} (hx : dist x c ≤ ρ) (hy : dist y c ≤ ρ)
    (hp : p ∈ segment ℝ x y) : dist p c ≤ ρ :=
  Metric.mem_closedBall.1 ((convex_closedBall c ρ).segment_subset
    (Metric.mem_closedBall.2 hx) (Metric.mem_closedBall.2 hy) hp)

/-- The strict version of `rif_seg_le`: a point on the segment between a point strictly inside
the ball of radius `ρ` around `c` and a point in the ball stays strictly inside, provided it is
not the second endpoint. `hx` is `dist x c < ρ`, `hy` is `dist y c ≤ ρ`, `hp` is
`p ∈ segment ℝ x y`, and `hne` is `p ≠ y` (without `hne`, `p = y` could lie on the boundary).
The conclusion is `dist p c < ρ`. -/
theorem rif_seg_lt {c x y p : P} {ρ : ℝ} (hx : dist x c < ρ) (hy : dist y c ≤ ρ)
    (hp : p ∈ segment ℝ x y) (hne : p ≠ y) : dist p c < ρ := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  obtain rfl : a = 1 - b := by linarith
  have ha0 : 0 < 1 - b := by
    rcases lt_or_eq_of_le ha with h | h
    · exact h
    · exfalso
      apply hne
      have hb1 : b = 1 := by linarith
      rw [hb1]
      simp
  have heq : (1 - b) • x + b • y - c = (1 - b) • (x - c) + b • (y - c) := by module
  rw [dist_eq_norm, heq]
  have h1 := norm_add_le ((1 - b) • (x - c)) (b • (y - c))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, ← dist_eq_norm,
    ← dist_eq_norm] at h1
  nlinarith [mul_lt_mul_of_pos_left hx ha0, mul_le_mul_of_nonneg_left hy hb]

/-- A point on the segment from `p` to the point `c + k • (p - c)` (the vector `p - c` scaled by
`k` about `c`) is a scalar multiple of `p - c` about `c`.
The hypothesis `hq` says `q ∈ segment ℝ p (c + k • (p - c))`. The conclusion gives
`a` and `b` with `0 ≤ a`, `0 ≤ b`, `a + b = 1` and `q - c = (a + b * k) • (p - c)`. -/
theorem rif_seg_ray {c p q : P} {k : ℝ} (hq : q ∈ segment ℝ p (c + k • (p - c))) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ q - c = (a + b * k) • (p - c) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hq
  refine ⟨a, b, ha, hb, hab, ?_⟩
  obtain rfl : a = 1 - b := by linarith
  module

/-- A convex combination `a + b * k` with `a` and `b` nonnegative and `a + b = 1` is positive
when `k` is positive: if `b > 0` then `b * k > 0`, and if `b = 0` then `a = 1`.
The hypotheses are `ha`, `hb`, `hab` and `hk`; the conclusion is `0 < a + b * k`. -/
theorem rif_pos_comb {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hk : 0 < k) :
    0 < a + b * k := by
  rcases lt_or_eq_of_le hb with h | h
  · nlinarith [mul_pos h hk]
  · subst h
    simp only [zero_mul, add_zero] at hab ⊢
    linarith

/-- On an outward radial segment, distances to the centre add up. -/
theorem rif_radial_dist {c p q : P} {k : ℝ} (hk : 1 ≤ k)
    (hq : q ∈ segment ℝ p (c + k • (p - c))) : dist q c = dist p c + dist p q := by
  obtain ⟨a, b, ha, hb, hab, h⟩ := rif_seg_ray hq
  have hl : 1 ≤ a + b * k := by nlinarith [mul_le_mul_of_nonneg_left hk hb]
  have h1 : dist q c = (a + b * k) * dist p c := by
    rw [dist_eq_norm, h, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm]
  have h3 : p - q = (1 - (a + b * k)) • (p - c) := by
    have : p - q = (p - c) - (q - c) := by abel
    rw [this, h]
    module
  have h2 : dist p q = (a + b * k - 1) * dist p c := by
    rw [dist_eq_norm, h3, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith),
      ← dist_eq_norm]
    ring
  rw [h1, h2]
  ring

/-- The cross product is linear in its second argument: scaling `w` by the real `l`
scales `cross v w` by `l`. No hypothesis is imposed on `v`, `w` or `l`. -/
theorem rif_cross_smul (v w : P) (l : ℝ) : cross v (l • w) = l * cross v w := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  ring

/-! ## Helpers: clean legs and the classes of the configuration -/

/-- `LegsClean` passes to legs whose points are positive multiples (around the centre) of points
of the old legs. -/
theorem rif_clean_mono {n : ℕ} {c : P} {x d x' d' : Fin n → P} (h : LegsClean c x d)
    (hmap : ∀ i, ∀ p ∈ segment ℝ (x' i) (d' i), ∃ q ∈ segment ℝ (x i) (d i), ∃ l : ℝ,
      0 < l ∧ p - c = l • (q - c)) : LegsClean c x' d' := by
  intro y hy
  choose q hq l hl hyq using fun i => hmap i (y i) (hy i)
  obtain ⟨h1, h2, h3⟩ := h q hq
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have := hyq i
    rw [hi, sub_self] at this
    apply h1 i
    rcases smul_eq_zero.1 this.symm with h | h
    · exact absurd h (hl i).ne'
    · exact sub_eq_zero.1 h
  · intro i j hij hs
    rw [hyq i, hyq j] at hs
    have := (hs.pos_smul_left (inv_pos.2 (hl i))).pos_smul_right (inv_pos.2 (hl j))
    rw [smul_smul, smul_smul, inv_mul_cancel₀ (hl i).ne', inv_mul_cancel₀ (hl j).ne', one_smul,
      one_smul] at this
    exact h2 i j hij this
  · rintro ⟨v, hv, hc⟩
    refine h3 ⟨v, hv, fun i => ?_⟩
    have := hc i
    rw [hyq i, rif_cross_smul] at this
    exact le_of_mul_le_mul_left (by rw [mul_zero]; exact this) (hl i)

/-- Clean positions give a configuration that is not Central, Half-disk or Co-radial. -/
theorem rif_class {n : ℕ} {x d : Fin n → P} {S : Finset P} {c : P}
    (hmem : ∀ z ∈ S, ∃ i, x i = z) (hxS : ∀ i, x i ∈ S) (hcS : center S = c)
    (h : LegsClean c x d) : center S ∉ S ∧ ¬ IsHalfDisk S ∧ ¬ IsCoRadial S := by
  obtain ⟨h1, h2, h3⟩ := h x (fun i => left_mem_segment ℝ _ _)
  refine ⟨?_, ?_, ?_⟩
  · intro hc
    obtain ⟨i, hi⟩ := hmem _ hc
    exact h1 i (hi.trans hcS)
  · rintro ⟨v, hv, hall⟩
    apply h3
    refine ⟨v, hv, fun i => ?_⟩
    have := hall (x i) (hxS i)
    rwa [hcS] at this
  · rintro ⟨a, ha, b, hb, hab, hs⟩
    obtain ⟨i, rfl⟩ := hmem a ha
    obtain ⟨j, rfl⟩ := hmem b hb
    rw [hcS] at hs
    exact h2 i j (fun hij => hab (by rw [hij])) hs

/-- Algorithm UCF on a configuration with a robot inside `SED/3` that is not Central, Half-disk or
Co-radial: robots inside `SED/3` go radially to `SEC/3`, the others stay (Regular is excluded by
the interior robot, Pre-regular by Theorem 5.2.5, Valid and Waiting by its definition). -/
theorem rif_dest {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule} {S : Finset P} {x D : P}
    (h5 : 5 ≤ S.card) (hint : ∃ y ∈ S, InInt3 S y) (hc : center S ∉ S) (hh : ¬ IsHalfDisk S)
    (hco : ¬ IsCoRadial S) (hD : D ∈ genDest W Fs Cr S x) :
    (InInt3 S x → D = antiFoot S x) ∧ (¬ InInt3 S x → D = x) := by
  obtain ⟨y, hy, hyi⟩ := hint
  have hreg : ¬ IsRegular S := by
    rintro ⟨o, ρ, φ, hρ, hS⟩
    have hcr := acc_poly_center o hρ φ (n := S.card) (by omega)
    rw [← hS] at hcr
    have hy' := hy
    rw [hS, Finset.mem_image] at hy'
    obtain ⟨j, -, hj⟩ := hy'
    have hn := acc_poly_norm o hρ.le φ S.card j
    rw [hj] at hn
    unfold InInt3 at hyi
    rw [hcr.1, hcr.2, dist_eq_norm, hn] at hyi
    linarith
  have hpre : ¬ IsPreRegular S := fun hP =>
    preRegular_not_inSED3 h5 hP y hy (show dist y (center S) ≤ radius S / 3 from le_of_lt hyi)
  have hcen : ¬ IsCentral S := hc
  have hw : ¬ (IsValid S ∧ IsWaiting S) := fun h => h.2.1 y hy hyi
  have hex : ∃ y ∈ S, InInt3 S y := ⟨y, hy, hyi⟩
  have fin : ∀ inst : Decidable (InInt3 S x),
      D ∈ orStay (@ite (Set P) (InInt3 S x) inst {antiFoot S x} {x}) x →
      (InInt3 S x → D = antiFoot S x) ∧ (¬ InInt3 S x → D = x) := by
    intro inst h
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hx), orStay,
        ite_eq_left_of_eq_true _ _ (eq_true (Set.singleton_nonempty _))] at h
      exact h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hx), orStay,
        ite_eq_left_of_eq_true _ _ (eq_true (Set.singleton_nonempty _))] at h
      exact h
  rw [genDest] at hD
  unfold genStep at hD
  rw [ite_eq_right_of_eq_false _ _ (eq_false hreg), ite_eq_right_of_eq_false _ _ (eq_false hpre),
    ite_eq_right_of_eq_false _ _ (eq_false hcen), ite_eq_right_of_eq_false _ _ (eq_false hh),
    ite_eq_right_of_eq_false _ _ (eq_false hco)] at hD
  by_cases hr : IsValid S ∧ IsReady S
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)] at hD
    unfold readyDest at hD
    rw [ite_eq_left_of_eq_true _ _ (eq_true hex)] at hD
    exact fin _ hD
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hr), ite_eq_right_of_eq_false _ _ (eq_false hw)] at hD
    unfold moveAllToSEC at hD
    rw [ite_eq_left_of_eq_true _ _ (eq_true hex)] at hD
    exact fin _ hD

/-! ## The run invariant -/

/-- The invariant of the proof of Lemma 5.3.4 around the centre `c` and radius `R` of `SED` at
`t0` (robots at `x0` at `t0`): the legs are clean; the robots outside the interior of `SED/3` at
`t0` stand still where they were; the others stay in `SED/3`, and a robot still short of its
pending end is in the interior of `SED/3`. -/
abbrev rifInv {n : ℕ} (c : P) (R : ℝ) (x0 x d : Fin n → P) : Prop :=
  LegsClean c x d ∧ (∀ i, R / 3 ≤ dist (x0 i) c → x i = x0 i ∧ d i = x0 i) ∧
    ∀ i, dist (x0 i) c < R / 3 → dist (x i) c ≤ R / 3 ∧ dist (d i) c ≤ R / 3 ∧
      (d i ≠ x i → dist (x i) c < R / 3)

/-- One event for one robot: either it keeps its pending end and advances on its leg, or it
stands still and takes a new leg towards `SEC/3` (radially) or stays. -/
abbrev rifStep (c : P) (R : ℝ) (p d p' d' : P) : Prop :=
  (d' = d ∧ p' ∈ segment ℝ p d) ∨
    (p' = p ∧ d' ∈ segment ℝ p
      (if dist p c < R / 3 then c + (R / 3 / dist p c) • (p - c) else p))

/-- One event rescales leg points positively about the centre `c`.
`hs` says the event is a `rifStep`: either the pending end is kept (`d' = d`) and `p'`
advances on the segment from `p` to `d`, or `p` is kept (`p' = p`) and the new end `d'` lies
on the segment from `p` to the radial target `c + (R / 3 / dist p c) • (p - c)` when
`dist p c < R / 3`, and to `p` otherwise. `hp` says `p ≠ c`, and `hq'` says
`q' ∈ segment ℝ p' d'`. The conclusion gives a point `q` on the original segment
`segment ℝ p d` and a scalar `l` with `0 < l` and `q' - c = l • (q - c)`. -/
theorem rif_step_map {c : P} {R : ℝ} {p d p' d' : P} (hs : rifStep c R p d p' d') (hp : p ≠ c)
    {q' : P} (hq' : q' ∈ segment ℝ p' d') :
    ∃ q ∈ segment ℝ p d, ∃ l : ℝ, 0 < l ∧ q' - c = l • (q - c) := by
  rcases hs with ⟨hdd, hp'⟩ | ⟨hpp, hd'⟩
  · rw [hdd] at hq'
    exact ⟨q', (convex_segment p d).segment_subset hp' (right_mem_segment ℝ p d) hq', 1,
      one_pos, (one_smul ℝ _).symm⟩
  · rw [hpp] at hq'
    refine ⟨p, left_mem_segment ℝ _ _, ?_⟩
    by_cases hin : dist p c < R / 3
    · rw [ite_eq_left hin] at hd'
      have hq2 := (convex_segment p _).segment_subset (left_mem_segment ℝ _ _) hd' hq'
      obtain ⟨a, b, ha, hb, hab, h⟩ := rif_seg_ray hq2
      have hpc : 0 < dist p c := dist_pos.2 hp
      have hk : 0 < R / 3 / dist p c := div_pos (by linarith) hpc
      exact ⟨_, rif_pos_comb ha hb hab hk, h⟩
    · rw [ite_eq_right hin] at hd'
      rw [rif_seg_self hd'] at hq'
      exact ⟨1, one_pos, by rw [rif_seg_self hq', one_smul]⟩

/-- One event for every robot preserves the run invariant `rifInv`.
`hinv` says `rifInv c R x0 x d`: the legs `x i → d i` are clean around `c`, robots that
started at distance at least `R / 3` from `c` stand still at their start, and robots that
started strictly inside `SED/3` stay within `R / 3` of `c`, with a robot still short of
its pending end strictly inside. `hst` says each robot's event is a `rifStep` from
`(x j, d j)` to `(x' j, d' j)`. The conclusion is `rifInv c R x0 x' d'`. -/
theorem rif_step_geo {n : ℕ} {c : P} {R : ℝ} {x0 x d x' d' : Fin n → P}
    (hinv : rifInv c R x0 x d) (hst : ∀ j, rifStep c R (x j) (d j) (x' j) (d' j)) :
    rifInv c R x0 x' d' := by
  obtain ⟨hcl, hout, hin⟩ := hinv
  have hxc : ∀ j, x j ≠ c := (hcl x fun j => left_mem_segment ℝ _ _).1
  refine ⟨rif_clean_mono hcl fun j q' hq' => rif_step_map (hst j) (hxc j) hq', ?_, ?_⟩
  · intro i hi
    obtain ⟨hx, hd⟩ := hout i hi
    have hnot : ¬ dist (x i) c < R / 3 := by rw [hx]; exact not_lt.2 hi
    rcases hst i with ⟨hdd, hp'⟩ | ⟨hpp, hd'⟩
    · rw [hx, hd] at hp'
      exact ⟨rif_seg_self hp', hdd.trans hd⟩
    · rw [ite_eq_right hnot] at hd'
      exact ⟨hpp.trans hx, (rif_seg_self hd').trans hx⟩
  · intro i hi
    obtain ⟨h1, h2, h3⟩ := hin i hi
    rcases hst i with ⟨hdd, hp'⟩ | ⟨hpp, hd'⟩
    · refine ⟨rif_seg_le h1 h2 hp', by rw [hdd]; exact h2, fun hne => ?_⟩
      rw [hdd] at hne
      have hdx : d i ≠ x i := by
        intro hdx
        rw [hdx] at hp'
        exact hne (hdx.trans (rif_seg_self hp').symm)
      exact rif_seg_lt (h3 hdx) h2 hp' (Ne.symm hne)
    · rw [hpp]
      by_cases hlt : dist (x i) c < R / 3
      · rw [ite_eq_left hlt] at hd'
        have hA : dist (c + (R / 3 / dist (x i) c) • (x i - c)) c = R / 3 :=
          pc_radial_dist (dist_pos.2 (hxc i)) (by linarith [dist_nonneg (x := x i) (y := c)])
        exact ⟨h1, rif_seg_le h1 hA.le hd', fun _ => hlt⟩
      · rw [ite_eq_right hlt] at hd'
        have he := rif_seg_self hd'
        exact ⟨h1, by rw [he]; exact h1, fun hne => absurd he hne⟩

theorem rif_rad_step {c : P} {R : ℝ} {p d p' d' : P} (hs : rifStep c R p d p' d') (hp : p ≠ c)
    (hrad : ∃ μ : ℝ, 1 ≤ μ ∧ d - c = μ • (p - c)) :
    (∃ μ : ℝ, 1 ≤ μ ∧ d' - c = μ • (p' - c)) ∧ dist p c ≤ dist p' c := by
  obtain ⟨μ, hμ, hd⟩ := hrad
  rcases hs with ⟨hdd, hp'⟩ | ⟨hpp, hd'⟩
  · have hd2 : d = c + μ • (p - c) := by rw [← hd]; abel
    rw [hd2] at hp'
    obtain ⟨a, b, ha, hb, hab, h⟩ := rif_seg_ray hp'
    obtain rfl : a = 1 - b := by linarith
    have hl : 1 ≤ 1 - b + b * μ := by nlinarith [mul_le_mul_of_nonneg_left hμ hb]
    have hl2 : 1 - b + b * μ ≤ μ := by nlinarith [mul_nonneg ha (sub_nonneg.2 hμ)]
    refine ⟨⟨μ / (1 - b + b * μ), (one_le_div (by linarith)).2 hl2, ?_⟩, ?_⟩
    · rw [hdd, h, smul_smul, div_mul_cancel₀ _ (by linarith : 1 - b + b * μ ≠ 0)]
      exact hd
    · rw [dist_eq_norm, dist_eq_norm, h, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg (p - c)]
  · rw [hpp]
    refine ⟨?_, le_rfl⟩
    by_cases hlt : dist p c < R / 3
    · rw [ite_eq_left hlt] at hd'
      obtain ⟨a, b, ha, hb, hab, h⟩ := rif_seg_ray hd'
      have hk : 1 ≤ R / 3 / dist p c := (one_le_div (dist_pos.2 hp)).2 hlt.le
      exact ⟨a + b * (R / 3 / dist p c), by nlinarith [mul_le_mul_of_nonneg_left hk hb], h⟩
    · rw [ite_eq_right hlt] at hd'
      exact ⟨1, le_rfl, by rw [rif_seg_self hd', one_smul]⟩

/-! ## The run -/

theorem rif_mem {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t : ℕ) (i : Fin n) : r.posAt t i ∈ cfgAt r t :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem rif_cfg {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t : ℕ) {z : P} (hz : z ∈ cfgAt r t) : ∃ i, r.posAt t i = z := by
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hz
  exact ⟨i, hi⟩

theorem rif_card {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    {t : ℕ} (hI : Function.Injective (r.posAt t)) : (cfgAt r t).card = n := by
  unfold cfgAt
  rw [Finset.card_image_of_injective _ hI]
  simp

theorem rif_inv_sed {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    {t0 t : ℕ} {c : P} {R : ℝ} (hc : center (cfgAt r t0) = c) (hRd : radius (cfgAt r t0) = R)
    (hne : (cfgAt r t0).Nonempty) (hR : 0 < R)
    (hinv : rifInv c R (r.posAt t0) (r.posAt t) (pcPend r t)) :
    center (cfgAt r t) = c ∧ radius (cfgAt r t) = R := by
  subst hc hRd
  obtain ⟨-, hout, hin⟩ := hinv
  have hS := isSED_center hne
  apply rif_sed_keep hne
  · intro y hy
    obtain ⟨i, rfl⟩ := rif_cfg r t hy
    by_cases hi : radius (cfgAt r t0) / 3 ≤ dist (r.posAt t0 i) (center (cfgAt r t0))
    · rw [(hout i hi).1]
      exact hS.1 _ (rif_mem r t0 i)
    · have := (hin i (lt_of_not_ge hi)).1
      linarith
  · intro y hy hon
    obtain ⟨i, rfl⟩ := rif_cfg r t0 hy
    have hi : radius (cfgAt r t0) / 3 ≤ dist (r.posAt t0 i) (center (cfgAt r t0)) := by
      unfold OnSEC at hon
      rw [hon]
      linarith
    rw [← (hout i hi).1]
    exact rif_mem r t i

theorem rif_look_dest {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (hI : ∀ t, Function.Injective (r.posAt t)) {t0 t : ℕ} {c : P} {R : ℝ}
    (hc : center (cfgAt r t0) = c) (hRd : radius (cfgAt r t0) = R) (hR : 0 < R)
    (hinv : rifInv c R (r.posAt t0) (r.posAt t) (pcPend r t))
    (hint : ∃ k, dist (r.posAt t k) c < R / 3) {x D : P}
    (hD : D ∈ genDest W Fs Cr (cfgAt r t) x) :
    (dist x c < R / 3 → D = c + (R / 3 / dist x c) • (x - c)) ∧ (¬ dist x c < R / 3 → D = x) := by
  have hne : (cfgAt r t0).Nonempty := ⟨_, rif_mem r t0 ⟨0, by omega⟩⟩
  obtain ⟨hcS, hRS⟩ := rif_inv_sed r hc hRd hne hR hinv
  obtain ⟨h1, h2, h3⟩ := rif_class (fun z hz => rif_cfg r t hz) (fun j => rif_mem r t j) hcS hinv.1
  obtain ⟨k, hk⟩ := hint
  have hD' := rif_dest (by rw [rif_card r (hI t)]; exact hn)
    ⟨r.posAt t k, rif_mem r t k, by unfold InInt3; rw [hcS, hRS]; exact hk⟩ h1 h2 h3 hD
  unfold InInt3 antiFoot at hD'
  rw [hcS, hRS] at hD'
  exact hD'

theorem rif_run_step {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target)) (hI : ∀ t, Function.Injective (r.posAt t))
    {t0 t : ℕ} {c : P} {R : ℝ} (hc : center (cfgAt r t0) = c) (hRd : radius (cfgAt r t0) = R)
    (hR : 0 < R) (hinv : rifInv c R (r.posAt t0) (r.posAt t) (pcPend r t))
    (hint : ∃ k, dist (r.posAt t k) c < R / 3) (j : Fin n) :
    rifStep c R (r.posAt t j) (pcPend r t j) (r.posAt (t + 1) j) (pcPend r (t + 1) j) := by
  by_cases hj : r.ev t = .look j ∧ (r.state t).phase j = .idle
  · obtain ⟨hp, -, D, hD, τ, hpe⟩ := pc_look hT r t j hj.2 hj.1
    right
    refine ⟨hp, ?_⟩
    rw [hpe]
    have hDe := rif_look_dest hn r hI hc hRd hR hinv hint hD
    by_cases hlt : dist (r.posAt t j) c < R / 3
    · rw [ite_eq_left hlt, hDe.1 hlt]
      exact stopPoint_mem_segment _ _ _ _
    · rw [ite_eq_right hlt, hDe.2 hlt]
      exact stopPoint_mem_segment _ _ _ _
  · left
    exact pc_other r t j hj

/-- A robot inside `SED/3` at `t0` leaves the interior of `SED/3` for good, as long as the
invariant holds and some robot is in the interior: every *Look* sends it radially outward, and
each completed *Move* reaches `SEC/3` or advances by at least `delta = 1`. -/
theorem rif_robot_exits {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule} {Cr : CritRule}
    {target : View .none → P} (hT : GenSpec target W Fs Cr)
    (r : PlaneEventRun axes_async (localAlgo n target)) (hI : ∀ t, Function.Injective (r.posAt t))
    (hF : r.Fair) {t0 : ℕ} {c : P} {R : ℝ} (hc : center (cfgAt r t0) = c)
    (hRd : radius (cfgAt r t0) = R) (hR : 0 < R)
    (H : ∀ t, t0 ≤ t → rifInv c R (r.posAt t0) (r.posAt t) (pcPend r t))
    (hint : ∀ t, t0 ≤ t → ∃ k, dist (r.posAt t k) c < R / 3) (i : Fin n) :
    ∃ T, ∀ t, T ≤ t → R / 3 ≤ dist (r.posAt t i) c := by
  by_cases hout : R / 3 ≤ dist (r.posAt t0 i) c
  · exact ⟨t0, fun t ht => by rw [((H t ht).2.1 i hout).1]; exact hout⟩
  have hin : dist (r.posAt t0 i) c < R / 3 := lt_of_not_ge hout
  have hxc : ∀ t, t0 ≤ t → r.posAt t i ≠ c := fun t ht =>
    ((H t ht).1 (r.posAt t) fun j => left_mem_segment ℝ _ _).1 i
  have hstep : ∀ t, t0 ≤ t → rifStep c R (r.posAt t i) (pcPend r t i) (r.posAt (t + 1) i)
      (pcPend r (t + 1) i) := fun t ht =>
    rif_run_step hn hT r hI hc hRd hR (H t ht) (hint t ht) i
  obtain ⟨L0, hL0, hev0, hid0⟩ := pc_look_after r hF i t0
  obtain ⟨hp0, -, D0, hD0, τ0, hpe0⟩ := pc_look hT r L0 i hid0 hev0
  have hDe0 := rif_look_dest hn r hI hc hRd hR (H L0 hL0) (hint L0 hL0) hD0
  have hrad0 : ∃ μ : ℝ, 1 ≤ μ ∧ pcPend r (L0 + 1) i - c = μ • (r.posAt (L0 + 1) i - c) := by
    rw [hpe0, hp0]
    by_cases hlt : dist (r.posAt L0 i) c < R / 3
    · rw [hDe0.1 hlt]
      obtain ⟨a, b, ha, hb, hab, h⟩ := rif_seg_ray (c := c) (k := R / 3 / dist (r.posAt L0 i) c)
        (stopPoint_mem_segment (r.posAt L0 i) _ τ0 1)
      have hk : 1 ≤ R / 3 / dist (r.posAt L0 i) c :=
        (one_le_div (dist_pos.2 (hxc L0 hL0))).2 hlt.le
      exact ⟨_, by nlinarith [mul_le_mul_of_nonneg_left hk hb], h⟩
    · rw [hDe0.2 hlt]
      exact ⟨1, le_rfl, by
        rw [rif_seg_self (stopPoint_mem_segment (r.posAt L0 i) (r.posAt L0 i) τ0 1), one_smul]⟩
  have hrad : ∀ t, L0 + 1 ≤ t → ∃ μ : ℝ, 1 ≤ μ ∧ pcPend r t i - c = μ • (r.posAt t i - c) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hrad0
    | succ t ht ih => exact (rif_rad_step (hstep t (by omega)) (hxc t (by omega)) ih).1
  have hmono1 : ∀ t, L0 + 1 ≤ t → dist (r.posAt t i) c ≤ dist (r.posAt (t + 1) i) c :=
    fun t ht => (rif_rad_step (hstep t (by omega)) (hxc t (by omega)) (hrad t ht)).2
  have hmono : ∀ s t, L0 + 1 ≤ s → s ≤ t → dist (r.posAt s i) c ≤ dist (r.posAt t i) c := by
    intro s t hs hst
    induction t, hst using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih => exact ih.trans (hmono1 t (by omega))
  have hprog : ∀ m : ℕ, ∀ T, L0 + 1 ≤ T → R / 3 - dist (r.posAt T i) c ≤ m →
      ∃ T', T ≤ T' ∧ R / 3 ≤ dist (r.posAt T' i) c := by
    intro m
    induction m with
    | zero =>
      intro T hTT hm
      exact ⟨T, le_rfl, by push_cast at hm; linarith⟩
    | succ m ih =>
      intro T hTT hm
      by_cases hdone : R / 3 ≤ dist (r.posAt T i) c
      · exact ⟨T, le_rfl, hdone⟩
      obtain ⟨L, hTL, hev, hid⟩ := pc_look_after r hF i T
      by_cases hdL : R / 3 ≤ dist (r.posAt L i) c
      · exact ⟨L, hTL, hdL⟩
      have hlt : dist (r.posAt L i) c < R / 3 := lt_of_not_ge hdL
      obtain ⟨hp, hph, D, hD, τ, hpe⟩ := pc_look hT r L i hid hev
      have hDe := (rif_look_dest hn r hI hc hRd hR (H L (by omega)) (hint L (by omega)) hD).1 hlt
      obtain ⟨c', hc'L, hc'⟩ := pc_arrives r hF L i hph
      have hxL : 0 < dist (r.posAt L i) c := dist_pos.2 (hxc L (by omega))
      have hk : 1 ≤ R / 3 / dist (r.posAt L i) c := (one_le_div hxL).2 hlt.le
      have hseg := stopPoint_mem_segment (r.posAt L i) D τ 1
      rw [hDe] at hseg
      have hdist := rif_radial_dist hk hseg
      have hTL' : dist (r.posAt T i) c ≤ dist (r.posAt L i) c := hmono T L hTT hTL
      rcases stopPoint_reaches_or_far (r.posAt L i) D τ 1 with hreach | hfar
      · refine ⟨c' + 1, by omega, ?_⟩
        have he : dist (r.posAt (c' + 1) i) c = R / 3 := by
          rw [hc', hpe, hreach, hDe, pc_radial_dist hxL (by linarith)]
        exact he.ge
      · rw [hDe] at hfar
        obtain ⟨T', h1, h2⟩ := ih (c' + 1) (by omega) (by
          rw [hc', hpe, hDe]
          push_cast at hm
          linarith)
        exact ⟨T', by omega, h2⟩
  obtain ⟨T', hT', hfin⟩ :=
    hprog ⌈R / 3 - dist (r.posAt (L0 + 1) i) c⌉₊ (L0 + 1) le_rfl (Nat.le_ceil _)
  exact ⟨T', fun t ht => hfin.trans (hmono T' t (by omega) ht)⟩

/-- Lemma 5.3.4. From a configuration that is not Regular, Pre-regular, Central, Half-disk or
Co-radial, every robot is frozen or on an `EarlyRadial` leg. A fair collision-free run of
Algorithm UCF then freezes in a Regular, Pre-regular, Valid or Invalid configuration. The paper
concludes Valid or Invalid; Regular and Pre-regular are included because a later Look may take
those branches, and both discharge `early_phases_freeze`. The hypothesis `hclean` (the legs at
`t0` are `LegsClean`) is the invariant of the paper's proof (p. 60). -/
theorem radial_interior_freezes {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} (hR : RulesOk W Fs n) (hC : CritOk W Fs Cr n) {target : View .none → P}
    (hT : GenSpec target W Fs Cr) (r : PlaneEventRun axes_async (localAlgo n target))
    (hI : ∀ t, Function.Injective (r.posAt t)) (hF : r.Fair) {t0 : ℕ}
    (hclass : ¬ IsRegular (cfgAt r t0) ∧ ¬ IsPreRegular (cfgAt r t0) ∧
      ¬ IsCentral (cfgAt r t0) ∧ ¬ IsHalfDisk (cfgAt r t0) ∧ ¬ IsCoRadial (cfgAt r t0))
    (htraj : ∀ i, pcPend r t0 i = r.posAt t0 i ∨
      EarlyRadial (cfgAt r t0) (r.posAt t0 i) (pcPend r t0 i))
    (hclean : LegsClean (center (cfgAt r t0)) (r.posAt t0) (pcPend r t0)) :
    ∃ t, t0 ≤ t ∧ FrozenAt r t ∧
      (IsRegular (cfgAt r t) ∨ IsPreRegular (cfgAt r t) ∨
        IsValid (cfgAt r t) ∨ IsInvalid (cfgAt r t)) := by
  obtain ⟨c, hc⟩ : ∃ c, center (cfgAt r t0) = c := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R, radius (cfgAt r t0) = R := ⟨_, rfl⟩
  rw [hc] at hclean
  have hn0 : 0 < n := by omega
  have hne0 : (cfgAt r t0).Nonempty := ⟨_, rif_mem r t0 ⟨0, hn0⟩⟩
  have hR : 0 < R := by
    rw [← hRd]
    exact radius_pos (rif_mem r t0 ⟨0, hn0⟩) (rif_mem r t0 ⟨1, by omega⟩)
      (fun h => absurd (hI t0 h) (Fin.ne_of_val_ne (by norm_num)))
  have hinit : rifInv c R (r.posAt t0) (r.posAt t0) (pcPend r t0) := by
    refine ⟨hclean, fun i hi => ?_, fun i hi => ?_⟩
    · rcases htraj i with h | h
      · exact ⟨rfl, h⟩
      · have h2 := h.2.1
        unfold InInt3 at h2
        rw [hc, hRd] at h2
        exact absurd h2 (not_lt.2 hi)
    · refine ⟨hi.le, ?_, fun _ => hi⟩
      rcases htraj i with h | h
      · rw [h]; exact hi.le
      · obtain ⟨-, -, q, hq, hd, -⟩ := h
        unfold OnSEC3 at hq
        rw [hc, hRd] at hq
        exact rif_seg_le hi.le (le_of_eq hq) hd
  have hexit : ∃ t, t0 ≤ t ∧ rifInv c R (r.posAt t0) (r.posAt t) (pcPend r t) ∧
      ∀ k, R / 3 ≤ dist (r.posAt t k) c := by
    by_contra hno
    push Not at hno
    have H : ∀ t, t0 ≤ t → rifInv c R (r.posAt t0) (r.posAt t) (pcPend r t) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact hinit
      | succ t ht ih => exact rif_step_geo ih (rif_run_step hn hT r hI hc hRd hR ih (hno t ht ih))
    choose T hTx using fun i =>
      rif_robot_exits hn hT r hI hF hc hRd hR H (fun t ht => hno t ht (H t ht)) i
    obtain ⟨k, hk⟩ := hno (t0 + ∑ i, T i) (by omega) (H _ (by omega))
    have hle : T k ≤ ∑ i, T i :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (T j)) (Finset.mem_univ k)
    have := hTx k (t0 + ∑ i, T i) (by omega)
    linarith
  obtain ⟨t, ht, hinv, hall⟩ := hexit
  refine ⟨t, ht, ?_, ?_⟩
  · rw [pc_frozen_iff]
    intro i
    by_cases hi : R / 3 ≤ dist (r.posAt t0 i) c
    · obtain ⟨h1, h2⟩ := hinv.2.1 i hi
      rw [h1, h2]
    · by_contra hne
      have := (hinv.2.2 i (lt_of_not_ge hi)).2.2 hne
      linarith [hall i]
  · obtain ⟨hcS, -⟩ := rif_inv_sed r hc hRd hne0 hR hinv
    have hcard : (cfgAt r t).card = n := rif_card r (hI t)
    obtain ⟨-, hh, hco⟩ :=
      rif_class (fun z hz => rif_cfg r t hz) (fun j => rif_mem r t j) hcS hinv.1
    right; right
    by_cases hv : IsValid (cfgAt r t)
    · left; exact hv
    · right; exact ⟨by omega, hco, hh, hv⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
