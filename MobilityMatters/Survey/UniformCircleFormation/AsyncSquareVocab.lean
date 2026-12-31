module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquarePolicyTwo
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquarePlans
public import MobilityMatters.Plane.FrameDist

@[expose] public section

/-!
# Square formation in ASYNC: the vocabulary of the cautious policy

`SquarePolicyTwo` (hub task #6923) is our own repaired program and invariant for four robots, not
the printed one of [Mamino2016Square]. It is parametric in `Vocab`. This file fixes the one value
for which the proof tasks are meant, and proves the first two fields of `Tasks`.

| Source | Lean name | Status |
| --- | --- | --- |
| Mamino2016Square §§3–4, pp. 3–4 (classes, blocked, hindered, thin hexagon, beacons) | `squareVocab` | DEFINED from the accepted notions |
| own interface #6923, field `vocab` | `squareVocab_ok` : `VocabOK squareVocab` | PROVED, no hypothesis |
| own interface #6923, field `frame` | `squareVocab_wayFrame` : `WayFrame squareVocab` | PROVED, no hypothesis |

The other fields of `Tasks squareVocab` (`way`, `step`, `keep`, `exit_once`, `no_stall`, `finish`)
are NOT proved here. No survey row is proved here.

## The class numbers

`squareVocab.cls` is `SquareClasses.classOf`: the first class of the list that some labelling of
the four robots fits (Mamino2016Square §4, pp. 3–4). `squareVocab.lab k` is the labelled class.

| `k` | Class | `lab k y` | Rule in `LabelledRule` |
| --- | --- | --- | --- |
| 1 | Orthogonal | the segments `0 2` and `1 3` are orthogonal and meet | the nominal destination |
| 2 | Thin Hexagon | `2`, `3` in the thin hexagon of `0 1`, not on two adjacent beacons | `ThinRule` |
| 3 | Non-Convex | the triangle `0 1 2` contains `3` | `NonConvexRule` |
| 4 | Pinwheel | all robots concordant | `PinwheelRule` |
| 5 | Scissors | `0 1` divergent, `2 3` divergent | `ScissorsRule` |
| 6 | Flowing | `0 1` divergent, `2 3` convergent | `FlowingRule` |
| 7 | One Discordant | `0 1 2` concordant, `3` discordant with each | `DiscordantRule` |

`lab 4`, …, `lab 7` also contain `SquareLabelling y`. The value `0` of `classOf` does not occur for
robots at distinct positions (`squareVocab_ok.cls_range`).

## The frame proof

A frame followed by a translation is a similarity `T`. It multiplies all distances by one positive
number, `orient` by one nonzero number, and commutes with the targets and with first change points.
A reflection exchanges the two sides of the main diagonal, hence the `Bool` that names the side of
a beacon. For a robot on the diagonal the side `havenOf` picks is arbitrary, but both havens are
then at the same distance (`haven_dist_swap`), and the rule reads only this distance.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquarePolicyTwo

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry
open MobilityMatters.Survey.UniformCircleFormation.SquareClasses
open MobilityMatters.Survey.UniformCircleFormation.SquarePlans

/-- The intended vocabulary of the cautious policy: the accepted notions of the square family. -/
noncomputable def squareVocab : Vocab where
  cls := classOf
  lab := LabelledClass
  nominal := PaperWaypoint
  hex := InThin
  beacon := SquareClasses.beacon
  blocked := BlockedAt
  hindered := HinderedAt

/-! ## Relabelling and range -/

private theorem fits_perm (k : ℕ) (x : Config 4) (σ : Fin 4 ≃ Fin 4) :
    FitsClass k (x ∘ σ) ↔ FitsClass k x :=
  ⟨fits_of_comp σ, fun ⟨e, h⟩ => ⟨e.trans σ.symm, by
    have : (x ∘ σ) ∘ (e.trans σ.symm) = x ∘ e := by funext j; simp
    rw [this]; exact h⟩⟩

private theorem classOf_perm (x : Config 4) (σ : Fin 4 ≃ Fin 4) :
    classOf (x ∘ σ) = classOf x := by
  unfold classOf
  rw [propext (fits_perm 1 x σ), propext (fits_perm 2 x σ), propext (fits_perm 3 x σ),
    propext (fits_perm 4 x σ), propext (fits_perm 5 x σ), propext (fits_perm 6 x σ),
    propext (fits_perm 7 x σ)]

/-- The class number and the nominal waypoints do not depend on the names of the robots, and four
robots at distinct positions have a class number from `1` to `7`. -/
theorem squareVocab_ok : VocabOK squareVocab where
  cls_perm := classOf_perm
  cls_range := fun x hx => ⟨(classOf_valid hx).1, (classOf_valid hx).2.1⟩
  nominal_perm := fun x σ i w h => by
    change PaperWaypoint (x ∘ σ) i w at h
    change PaperWaypoint x (σ i) w
    unfold PaperWaypoint at h ⊢
    rw [classOf_perm] at h
    obtain ⟨e, d, h1, h2, h3⟩ := h
    refine ⟨e.trans σ, d, h1, h2, ?_⟩
    have he : (e.trans σ).symm (σ i) = e.symm i := by simp
    rw [he]
    exact h3

/-! ## The similarity of a frame -/

section Similarity

variable {F : Frame} {o : P} {T : P → P} (hT : ∀ p, T p = F.toLocal p - o)
include hT

private theorem T_eq {p q : P} : T p = T q ↔ p = q :=
  ⟨fun h => cf_inj F o (by rw [← hT, ← hT, h]), fun h => by rw [h]⟩

private theorem T_surj : Function.Surjective T := fun q => by
  obtain ⟨p, hp⟩ := cf_surj F o q
  exact ⟨p, by rw [hT, hp]⟩

private theorem T_seg {a b p : P} : T p ∈ segment ℝ (T a) (T b) ↔ p ∈ segment ℝ a b := by
  simp only [hT]
  exact cf_seg F o a b p

private theorem T_sub (p q : P) : T p - T q = cfM F (p - q) := by
  simp only [hT]
  exact cf_sub F o p q

private theorem T_add (a w : P) : T a + cfM F w = T (a + w) := by
  simp only [hT]
  exact (cf_add F o a w).symm

private theorem T_line (a b : P) (t : ℝ) : T a + t • (T b - T a) = T (a + t • (b - a)) := by
  rw [T_sub hT, ← cfM_smul, T_add hT]

private theorem T_oseg {a b p : P} :
    T p ∈ openSegment ℝ (T a) (T b) ↔ p ∈ openSegment ℝ a b := by
  rw [openSegment_eq_image', openSegment_eq_image']
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, (T_eq hT).1 ((T_line hT a b t).symm.trans h)⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, T_line hT a b t⟩

private theorem T_mid (a b : P) : midpoint ℝ (T a) (T b) = T (midpoint ℝ a b) := by
  have h := cf_mid F o a b a
  rw [← cf_sub F o] at h
  simpa only [hT] using sub_left_injective h

private theorem T_dist (p q : P) : dist (T p) (T q) = F.scale * dist p q := by
  rw [hT, hT, dist_sub_right]
  exact PatternFormation.Shared.frame_dist_toLocal F p q

private theorem T_dle (a b c d : P) : dist (T a) (T b) ≤ dist (T c) (T d) ↔
    dist a b ≤ dist c d := by
  rw [T_dist hT, T_dist hT]
  exact mul_le_mul_iff_right₀ F.scale_pos

private theorem T_dlt (a b c d : P) : dist (T a) (T b) < dist (T c) (T d) ↔
    dist a b < dist c d := by
  simpa only [not_le] using not_congr (T_dle hT c d a b)

private theorem T_dot (a b c d : P) :
    sqDot (T a - T b) (T c - T d) = F.scale ^ 2 * sqDot (a - b) (c - d) := by
  rw [T_sub hT, T_sub hT, cf_dot]

private theorem T_dot0 (a b c d : P) :
    sqDot (T a - T b) (T c - T d) = 0 ↔ sqDot (a - b) (c - d) = 0 := by
  rw [T_dot hT]
  exact cf_z (cf_k F) _

private theorem T_par (a b c d : P) :
    Parallel (T a - T b) (T c - T d) ↔ Parallel (a - b) (c - d) := by
  unfold Parallel
  rw [T_sub hT, T_sub hT, cf_cross]
  exact cf_mulz (mul_ne_zero (cfD_ne F) (cf_k F).ne') _

private theorem T_orient (a b c : P) :
    orient (T a) (T b) (T c) = cfD F * F.scale ^ 2 * orient a b c := by
  simp only [hT]
  exact cf_orient F o a b c

omit hT in
private theorem factor_ne (F : Frame) : cfD F * F.scale ^ 2 ≠ 0 :=
  mul_ne_zero (cfD_ne F) (cf_k F).ne'

omit hT in
private theorem factor_mul (F : Frame) (x y : ℝ) : cfD F * F.scale ^ 2 * x *
    (cfD F * F.scale ^ 2 * y) = (cfD F * F.scale ^ 2 * (cfD F * F.scale ^ 2)) * (x * y) := by
  ring

private theorem T_or0 (a b c : P) : orient (T a) (T b) (T c) = 0 ↔ orient a b c = 0 := by
  rw [T_orient hT]
  exact cf_mulz (factor_ne F) _

private theorem T_or_pos (a b c d : P) :
    0 < orient (T a) (T b) (T c) * orient (T a) (T b) (T d) ↔
      0 < orient a b c * orient a b d := by
  rw [T_orient hT, T_orient hT, factor_mul]
  exact mul_pos_iff_of_pos_left (mul_self_pos.2 (factor_ne F))

private theorem T_or_nonpos (a b c d : P) :
    orient (T a) (T b) (T c) * orient (T a) (T b) (T d) ≤ 0 ↔
      orient a b c * orient a b d ≤ 0 := by
  simpa only [not_lt] using not_congr (T_or_pos hT a b c d)

private theorem T_or_nonneg (a b c d : P) :
    0 ≤ orient (T a) (T b) (T c) * orient (T a) (T b) (T d) ↔
      0 ≤ orient a b c * orient a b d := by
  rw [T_orient hT, T_orient hT, factor_mul]
  exact mul_nonneg_iff_of_pos_left (mul_self_pos.2 (factor_ne F))

private theorem T_or_neg (a b c d : P) :
    orient (T a) (T b) (T c) * orient (T a) (T b) (T d) < 0 ↔
      orient a b c * orient a b d < 0 := by
  simpa only [not_le] using not_congr (T_or_nonneg hT a b c d)

private theorem T_or_abs (a b c d : P) :
    |orient (T a) (T b) (T c)| ≤ |orient (T a) (T b) (T d)| ↔
      |orient a b c| ≤ |orient a b d| := by
  rw [T_orient hT, T_orient hT, cf_abs, cf_abs]
  exact mul_le_mul_iff_right₀ (cf_k F)

private theorem T_or_abs_lt (a b c d : P) :
    |orient (T a) (T b) (T c)| < |orient (T a) (T b) (T d)| ↔
      |orient a b c| < |orient a b d| := by
  simpa only [not_le] using not_congr (T_or_abs hT a b d c)

/-! ## Thin hexagon, beacons and havens -/

private theorem T_hex (a b z : P) :
    squareVocab.hex (T a) (T b) (T z) ↔ squareVocab.hex a b z := by
  simp only [hT]
  exact frame_inThin F o a b z thinCos thinSin

private theorem T_foot (a b z : P) : foot (T a) (T b) (T z) = foot a b z := by
  unfold foot
  rw [T_dot hT, T_dot hT, mul_div_mul_left _ _ (cf_k F).ne']

/-- A frame keeps or exchanges the sides of every main diagonal; `f` is its action on the sides. -/
private theorem T_side : ∃ f : Bool → Bool,
    (∀ (a b : P) (n s : Bool),
      squareVocab.beacon (T a) (T b) n (f s) = T (squareVocab.beacon a b n s)) ∧
    ∀ a b c : P, orient a b c ≠ 0 →
      decide (0 < orient (T a) (T b) (T c)) = f (decide (0 < orient a b c)) := by
  have key : ∀ (a b : P) (n s s' : Bool),
      (if s then thinSin else -thinSin) = cfD F * (if s' then thinSin else -thinSin) →
      squareVocab.beacon (T a) (T b) n s' = T (squareVocab.beacon a b n s) := by
    intro a b n s s' h
    have := (cf_beq F o (SquareClasses.beacon a b n s) a b n thinCos
      (if s' then thinSin else -thinSin)).2 (by rw [← h]; rfl)
    simp only [hT]
    exact this.symm
  rcases cf_D_cases F with hD | hD
  · refine ⟨id, fun a b n s => key a b n s s (by rw [hD, one_mul]), fun a b c _ => ?_⟩
    rw [T_orient hT, hD]
    exact decide_eq_decide.2 (cf_s1 (cf_k F) _)
  · refine ⟨not, fun a b n s => key a b n s (!s) (by rw [hD]; cases s <;> simp),
      fun a b c h => ?_⟩
    rw [T_orient hT, hD, Bool.eq_iff_iff]
    simp only [decide_eq_true_iff, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
      cf_s3 (cf_k F)]
    exact ⟨le_of_lt, fun h' => lt_of_le_of_ne h' h⟩

private theorem T_haven {a b z : P} (hz : orient a b z ≠ 0) :
    havenOf squareVocab (T a) (T b) (T z) = T (havenOf squareVocab a b z) := by
  obtain ⟨f, hb, hs⟩ := T_side hT
  unfold havenOf
  rw [hs a b z hz, hb, hb, T_mid hT]

omit hT in
/-- A point of the main diagonal is at the same distance from both havens. -/
private theorem haven_dist_swap {a b z : P} (hz : orient a b z = 0) (s s' : Bool) :
    dist z (midpoint ℝ (squareVocab.beacon a b true s) (squareVocab.beacon a b false s)) =
      dist z (midpoint ℝ (squareVocab.beacon a b true s')
        (squareVocab.beacon a b false s')) := by
  have key : dist z (midpoint ℝ (squareVocab.beacon a b true true)
      (squareVocab.beacon a b false true)) = dist z (midpoint ℝ
        (squareVocab.beacon a b true false) (squareVocab.beacon a b false false)) := by
    simp only [orient, sqCross, dot_eq, qt0, qt1, PiLp.sub_apply] at hz
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    congr 1
    simp only [Real.dist_eq, sq_abs, mid0, mid1, squareVocab, SquareClasses.beacon,
      Bool.false_eq_true, ↓reduceIte, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, qt0, qt1]
    linear_combination (-4 * thinSin) * hz
  cases s <;> cases s' <;> first | rfl | exact key | exact key.symm

private theorem T_haven_dist (a b z : P) :
    dist (T z) (havenOf squareVocab (T a) (T b) (T z)) =
      F.scale * dist z (havenOf squareVocab a b z) := by
  by_cases hz : orient a b z = 0
  · obtain ⟨f, hb, -⟩ := T_side hT
    have hz' := (T_or0 hT a b z).2 hz
    unfold havenOf
    rw [haven_dist_swap hz' _ (f (decide (0 < orient a b z))), hb, hb, T_mid hT, T_dist hT]
  · rw [T_haven hT hz, T_dist hT]

private theorem T_havenFirst (a b z u : P) :
    HavenFirst squareVocab (T a) (T b) (T z) (T u) ↔ HavenFirst squareVocab a b z u := by
  unfold HavenFirst
  rw [T_haven_dist hT, T_haven_dist hT, T_foot hT, T_foot hT,
    mul_lt_mul_iff_right₀ F.scale_pos, mul_right_inj' F.scale_pos.ne']

omit hT in
private theorem side_ex (r : ℝ) (Q : Bool → Prop) :
    (∃ s : Bool, (s = true ↔ 0 < r) ∧ Q s) ↔ Q (decide (0 < r)) := by
  constructor
  · rintro ⟨s, hs, h⟩
    have : decide (0 < r) = s := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact hs.symm
    rw [this]
    exact h
  · exact fun h => ⟨_, decide_eq_true_iff, h⟩

private theorem T_escape (a b z u w : P) :
    EscapeOK squareVocab (T a) (T b) (T z) (T u) (T w) ↔ EscapeOK squareVocab a b z u w := by
  obtain ⟨f, hb, hs⟩ := T_side hT
  have hgap : ∀ (s : Bool) (p : P), beaconGap squareVocab (T a) (T b) (f s) (T p) =
      F.scale * beaconGap squareVocab a b s p := by
    intro s p
    unfold beaconGap
    rw [hb, hb, T_dist hT, T_dist hT, mul_sub]
  have hhex : T w + (T w - (T a + foot (T a) (T b) (T w) • (T b - T a))) =
      T (w + (w - (a + foot a b w • (b - a)))) := by
    rw [T_foot hT, T_line hT, T_sub hT, T_add hT]
  unfold EscapeOK
  refine and_congr (T_dot0 hT w z b a) ?_
  by_cases hw : orient a b w = 0
  · exact ⟨fun h => absurd ((T_or0 hT a b w).2 hw) h.1, fun h => absurd hw h.1⟩
  refine and_congr (not_congr (T_or0 hT a b w)) (and_congr (T_or_nonneg hT a b z w)
    (and_congr (T_or_abs hT a b z w) (and_congr ?_ (and_congr (imp_congr
      (T_or_nonneg hT a b u w) ?_) (imp_congr (T_or_nonpos hT a b u w) ?_)))))
  · rw [hhex]
    exact T_hex hT _ _ _
  · rw [side_ex, side_ex, hs a b w hw]
    simp only [hgap, mul_lt_mul_iff_right₀ F.scale_pos]
  · rw [T_havenFirst hT, T_haven_dist hT, T_haven_dist hT, mul_lt_mul_iff_right₀ F.scale_pos]
    unfold Straddle
    rw [T_foot hT, T_foot hT]

private theorem T_firstIn {S S' : P → Prop} (hS : ∀ q, S' (T q) ↔ S q) (z d w : P) :
    FirstIn S' (T z) (T d) (T w) ↔ FirstIn S z d w := by
  unfold FirstIn
  rw [(T_surj hT).forall]
  simp only [T_seg hT, T_eq hT, ne_eq, hS]

private theorem T_inner (a b z u w : P) :
    InnerWay squareVocab (T a) (T b) (T z) (T u) (T w) ↔ InnerWay squareVocab a b z u w := by
  unfold InnerWay
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_)))
  · rw [T_or0 hT, T_or0 hT, T_escape hT, ne_eq, T_eq hT]
  · rw [T_or0 hT, ne_eq, T_or0 hT, T_escape hT, ne_eq, T_eq hT, T_or_neg hT]
  · rw [ne_eq, T_or0 hT, T_or0 hT, T_eq hT]
  · by_cases h : orient a b z * orient a b u < 0
    · have hz : orient a b z ≠ 0 := fun h0 => by simp [h0] at h
      have hu : orient a b u ≠ 0 := fun h0 => by simp [h0] at h
      refine and_congr (T_or_neg hT a b z u) ?_
      rw [T_haven hT hz, T_haven hT hu, T_havenFirst hT, T_eq hT, T_eq hT,
        T_firstIn hT (S := fun q => foot a b q = foot a b u)
          (fun q => by rw [T_foot hT, T_foot hT])]
    · exact ⟨fun h' => absurd ((T_or_neg hT a b z u).1 h'.1) h, fun h' => absurd h'.1 h⟩
  · by_cases h : 0 < orient a b z * orient a b u
    · have hz : orient a b z ≠ 0 := fun h0 => by simp [h0] at h
      obtain ⟨f, hb, hs⟩ := T_side hT
      have hgap : ∀ (s : Bool) (p : P), beaconGap squareVocab (T a) (T b) (f s) (T p) =
          F.scale * beaconGap squareVocab a b s p := by
        intro s p
        unfold beaconGap
        rw [hb, hb, T_dist hT, T_dist hT, mul_sub]
      refine and_congr (T_or_pos hT a b z u) ?_
      rw [side_ex, side_ex, hs a b z hz]
      simp only [hgap, hb, T_eq hT, T_or_abs_lt hT, mul_lt_mul_iff_right₀ F.scale_pos,
        mul_right_inj' F.scale_pos.ne']
    · exact ⟨fun h' => absurd ((T_or_pos hT a b z u).1 h'.1) h, fun h' => absurd h'.1 h⟩

/-! ## The rules on a labelled configuration -/

variable {x y : Config 4} (hy : ∀ i, y i = T (x i))
include hy

private theorem T_cls : squareVocab.cls y = squareVocab.cls x := by
  have : y = fun i => F.toLocal (x i) - o := funext fun i => by rw [hy, hT]
  rw [this]
  exact classOf_frame F x o

private theorem T_change (i : Fin 4) (d w : P) :
    FirstChange squareVocab y i (T d) (T w) ↔ FirstChange squareVocab x i d w := by
  have hu : ∀ q, squareVocab.cls (Function.update y i (T q)) =
      squareVocab.cls (Function.update x i q) := by
    intro q
    refine T_cls hT fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj, hy]
  unfold FirstChange
  rw [(T_surj hT).forall]
  simp only [hy i, T_seg hT, T_eq hT, ne_eq, hu, T_cls hT hy]

private theorem T_thin (i : Fin 4) (w : P) :
    ThinRule squareVocab y i (T w) ↔ ThinRule squareVocab x i w := by
  unfold ThinRule
  simp only [hy, T_eq hT, T_inner hT]

private theorem T_nonConvex (i : Fin 4) (w : P) :
    NonConvexRule squareVocab y i (T w) ↔ NonConvexRule squareVocab x i w := by
  have ha : ∀ p, AltitudeFoot y (T p) ↔ AltitudeFoot x p := by
    intro p
    unfold AltitudeFoot
    simp only [hy, T_oseg hT, T_dot0 hT]
  unfold NonConvexRule
  rw [(T_surj hT).exists]
  refine or_congr (by rw [hy, T_eq hT]) (and_congr Iff.rfl (exists_congr fun p => ?_))
  rw [(T_surj hT).forall]
  simp only [ha, hy 3, T_dle hT, T_change hT hy]

variable (hx : SquareLabelling x)
include hx

private theorem T_target (i : Fin 4) : vertexTarget y i = T (vertexTarget x i) := by
  rw [hT]
  exact cf_vt F o (fun j => by rw [hy, hT]) (cf_hX hx) i

private theorem T_centre : targetCentre y = T (targetCentre x) := by
  rw [hT]
  exact cf_tc F o (fun j => by rw [hy, hT]) (cf_hX hx)

private theorem T_at (i : Fin 4) : AtTarget y i ↔ AtTarget x i := by
  unfold AtTarget
  rw [T_target hT hy hx, hy, T_eq hT]

private theorem T_excess (i : Fin 4) : excess y i = excess x i := by
  unfold excess
  rw [T_target hT hy hx, T_centre hT hy hx, hy, T_dist hT, T_dist hT,
    mul_div_mul_left _ _ F.scale_pos.ne']

private theorem T_slide (i : Fin 4) (r : ℝ) : slide y i r = T (slide x i r) := by
  unfold slide
  rw [T_target hT hy hx, T_excess hT hy hx, hy, T_line hT]

private theorem T_halfway (i j : Fin 4) : halfwayStop y i j = T (halfwayStop x i j) := by
  unfold halfwayStop
  rw [T_excess hT hy hx, T_excess hT hy hx, T_slide hT hy hx, T_target hT hy hx]
  split_ifs <;> rfl

private theorem T_blocked (i : Fin 4) (p : P) :
    squareVocab.blocked y i (T p) ↔ squareVocab.blocked x i p := by
  change BlockedAt y i (T p) ↔ BlockedAt x i p
  unfold BlockedAt pathway
  simp only [T_target hT hy hx, hy, T_seg hT]

private theorem T_hindered (i : Fin 4) (p : P) :
    squareVocab.hindered y i (T p) ↔ squareVocab.hindered x i p := by
  change HinderedAt y i (T p) ↔ HinderedAt x i p
  unfold HinderedAt pathway
  simp only [T_target hT hy hx, hy, T_seg hT, T_par hT]

private theorem T_obstacle (i : Fin 4) (p : P) :
    Obstacle squareVocab y i (T p) ↔ Obstacle squareVocab x i p :=
  or_congr (T_blocked hT hy hx i p) (T_hindered hT hy hx i p)

private theorem T_hexPair (i j a b : Fin 4) (w : P) :
    HexPair squareVocab y i j a b (T w) ↔ HexPair squareVocab x i j a b w := by
  unfold HexPair
  rw [T_target hT hy hx, T_change hT hy, T_at hT hy hx, hy a, hy b, hy i, T_hex hT, T_eq hT,
    T_firstIn hT (fun q => T_hex hT (x a) (x b) q)]

private theorem T_pinwheel (i : Fin 4) (w : P) :
    PinwheelRule squareVocab y i (T w) ↔ PinwheelRule squareVocab x i w := by
  have hb := T_blocked hT hy hx
  have hh := T_hindered hT hy hx
  have b1 : ∀ i, (∃ p, squareVocab.blocked y i p) ↔ ∃ p, squareVocab.blocked x i p :=
    fun i => (T_surj hT).exists.trans (exists_congr (hb i))
  have h1 : ∀ i, (∃ p, squareVocab.hindered y i p) ↔ ∃ p, squareVocab.hindered x i p :=
    fun i => (T_surj hT).exists.trans (exists_congr (hh i))
  have b2 : ∀ i, (∀ p, ¬ squareVocab.blocked y i p) ↔ ∀ p, ¬ squareVocab.blocked x i p :=
    fun i => (T_surj hT).forall.trans (forall_congr' fun p => not_congr (hb i p))
  have h2 : ∀ i, (∀ p, ¬ squareVocab.hindered y i p) ↔ ∀ p, ¬ squareVocab.hindered x i p :=
    fun i => (T_surj hT).forall.trans (forall_congr' fun p => not_congr (hh i p))
  have b3 : ∀ i, (∃ p, squareVocab.blocked y i p ∧ FirstChange squareVocab y i p (T w)) ↔
      ∃ p, squareVocab.blocked x i p ∧ FirstChange squareVocab x i p w :=
    fun i => (T_surj hT).exists.trans (exists_congr fun p =>
      and_congr (hb i p) (T_change hT hy i p w))
  have h3 : ∀ i, (∃ p, squareVocab.hindered y i p ∧ FirstChange squareVocab y i p (T w)) ↔
      ∃ p, squareVocab.hindered x i p ∧ FirstChange squareVocab x i p w :=
    fun i => (T_surj hT).exists.trans (exists_congr fun p =>
      and_congr (hh i p) (T_change hT hy i p w))
  unfold PinwheelRule
  simp only [forall_and, b1, b2, b3, h1, h2, h3, T_at hT hy hx, T_halfway hT hy hx,
    T_change hT hy, T_hexPair hT hy hx, hy, T_dlt hT, T_dle hT, T_hex hT, T_eq hT]

private theorem T_scissors (i : Fin 4) (w : P) :
    ScissorsRule squareVocab y i (T w) ↔ ScissorsRule squareVocab x i w := by
  have ho := T_obstacle hT hy hx
  have o2 : ∀ i, (∀ p, ¬ Obstacle squareVocab y i p) ↔ ∀ p, ¬ Obstacle squareVocab x i p :=
    fun i => (T_surj hT).forall.trans (forall_congr' fun p => not_congr (ho i p))
  have o3 : (∃ p, Obstacle squareVocab y i p ∧
      (∀ p', Obstacle squareVocab y i p' → dist (y i) p ≤ dist (y i) p') ∧
        T w = midpoint ℝ (y i) p) ↔ ∃ p, Obstacle squareVocab x i p ∧
      (∀ p', Obstacle squareVocab x i p' → dist (x i) p ≤ dist (x i) p') ∧
        w = midpoint ℝ (x i) p := by
    refine (T_surj hT).exists.trans (exists_congr fun p => and_congr (ho i p) (and_congr
      ((T_surj hT).forall.trans (forall_congr' fun p' => imp_congr (ho i p') ?_)) ?_))
    · rw [hy, T_dle hT]
    · rw [hy, T_mid hT, T_eq hT]
  unfold ScissorsRule
  rw [o3]
  simp only [o2, T_excess hT hy hx, T_at hT hy hx, T_target hT hy hx, T_change hT hy,
    T_hexPair hT hy hx, hy, T_eq hT]

private theorem T_flowPair (i j : Fin 4) (w : P) :
    FlowPair squareVocab y i j (T w) ↔ FlowPair squareVocab x i j w := by
  have ho := T_obstacle hT hy hx
  have o1 : ∀ i, (∃ p, Obstacle squareVocab y i p) ↔ ∃ p, Obstacle squareVocab x i p :=
    fun i => (T_surj hT).exists.trans (exists_congr (ho i))
  have o2 : ∀ i, (∀ p, ¬ Obstacle squareVocab y i p) ↔ ∀ p, ¬ Obstacle squareVocab x i p :=
    fun i => (T_surj hT).forall.trans (forall_congr' fun p => not_congr (ho i p))
  unfold FlowPair meetLevel
  simp only [forall_and, o1, o2, T_excess hT hy hx, T_at hT hy hx, T_target hT hy hx,
    T_change hT hy, T_slide hT hy hx, hy, T_eq hT]

private theorem T_flowing (i : Fin 4) (w : P) :
    FlowingRule squareVocab y i (T w) ↔ FlowingRule squareVocab x i w := by
  unfold FlowingRule
  simp only [T_at hT hy hx, T_target hT hy hx, T_change hT hy, T_flowPair hT hy hx, hy,
    T_dle hT, T_eq hT]

private theorem T_discordant (i : Fin 4) (w : P) :
    DiscordantRule squareVocab y i (T w) ↔ DiscordantRule squareVocab x i w := by
  unfold DiscordantRule
  rw [T_target hT hy hx, T_change hT hy, hy, T_eq hT]

omit hx

/-! ## The nominal destinations of class 1 -/

private theorem T_orthPlan {d d' : Config 4} (hd : ∀ i, d' i = T (d i)) :
    OrthogonalPlan y d' ↔ OrthogonalPlan x d := by
  have hs := F.scale_pos
  have hstep : ∀ (c : P) (i : Fin 4) (t : ℝ),
      d' i = T c + t • (if y i = T c then T c - y (i + 2) else y i - T c) ↔
        d i = c + t • (if x i = c then c - x (i + 2) else x i - c) := by
    intro c i t
    rw [hd, hy, hy, T_sub hT, T_sub hT]
    simp only [T_eq hT]
    split_ifs <;> rw [← cfM_smul, T_add hT, T_eq hT]
  unfold OrthogonalPlan
  rw [(T_surj hT).exists]
  refine exists_congr fun c => and_congr (by rw [hy, hy, T_seg hT])
    (and_congr (by rw [hy, hy, T_seg hT]) ?_)
  rw [(mul_left_surjective₀ hs.ne').exists]
  refine exists_congr fun ρ => and_congr (forall_congr' fun i => ?_) (and_congr
    (exists_congr fun i => ?_) (forall_congr' fun i => exists_congr fun t =>
      and_congr Iff.rfl (and_congr (hstep c i t) ?_)))
  · rw [hy, T_dist hT, mul_le_mul_iff_right₀ hs]
  · rw [hy, T_dist hT, mul_right_inj' hs.ne']
  · rw [hd, T_dist hT, mul_right_inj' hs.ne']

private theorem T_labelled {k : ℕ} (h1 : 1 ≤ k) (h7 : k ≤ 7) :
    LabelledClass k y ↔ LabelledClass k x := by
  have : y = fun i => F.toLocal (x i) - o := funext fun i => by rw [hy, hT]
  rw [this]
  interval_cases k
  · exact labelled_frame_1 F o x
  · exact labelled_frame_2 F o x
  · exact labelled_frame_3 F o x
  · exact labelled_frame_4 F o x
  · exact labelled_frame_5 F o x
  · exact labelled_frame_6 F o x
  · exact labelled_frame_7 F o x

private theorem T_nominal (h : squareVocab.cls x = 1) (i : Fin 4) (w : P) :
    squareVocab.nominal y i (T w) ↔ squareVocab.nominal x i w := by
  have h' : classOf y = 1 := (T_cls hT hy).trans h
  replace h : classOf x = 1 := h
  change PaperWaypoint y i (T w) ↔ PaperWaypoint x i w
  unfold PaperWaypoint
  rw [h, h']
  simp only [↓reduceIte]
  refine exists_congr fun e => ?_
  rw [((T_surj hT).comp_left (α := Fin 4)).exists]
  refine exists_congr fun d => and_congr (T_labelled hT (fun j => hy (e j)) le_rfl (by norm_num))
    (and_congr (T_orthPlan hT (fun j => hy (e j)) (fun _ => rfl)) (T_eq hT))

private theorem T_rule {k : ℕ} (h1 : k ≠ 1) (hx : LabelledClass k x) (i : Fin 4) (w : P) :
    LabelledRule squareVocab k y i (T w) ↔ LabelledRule squareVocab k x i w := by
  match k, h1, hx with
  | 0, _, _ => exact Iff.rfl
  | 1, h1, _ => exact absurd rfl h1
  | 2, _, _ => exact T_thin hT hy i w
  | 3, _, _ => exact T_nonConvex hT hy i w
  | 4, _, hx => exact T_pinwheel hT hy hx.1 i w
  | 5, _, hx => exact T_scissors hT hy hx.1 i w
  | 6, _, hx => exact T_flowing hT hy hx.1 i w
  | 7, _, hx => exact T_discordant hT hy hx.1 i w
  | _ + 8, _, _ => exact Iff.rfl

end Similarity

/-- The rule does not depend on the frame: a similarity, with or without reflection, takes the
allowed waypoints of a configuration to those of its image. -/
theorem squareVocab_wayFrame : WayFrame squareVocab := by
  intro F o x i w hinj
  obtain ⟨T, hT⟩ : ∃ T : P → P, ∀ p, T p = F.toLocal p - o := ⟨_, fun _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Config 4, ∀ j, y j = T (x j) := ⟨_, fun _ => rfl⟩
  have hyx : (fun j => F.toLocal (x j) - o) = y := funext fun j => by rw [hy, hT]
  obtain ⟨h1, h7⟩ := squareVocab_ok.cls_range x hinj
  rw [hyx, ← hT w]
  unfold Way
  rw [T_cls hT hy]
  refine or_congr (and_congr_right fun h => T_nominal hT hy h i w)
    (and_congr_right fun h => exists_congr fun e => ?_)
  have hl : squareVocab.lab (squareVocab.cls x) (y ∘ e) ↔
      squareVocab.lab (squareVocab.cls x) (x ∘ e) :=
    T_labelled hT (fun j => hy (e j)) h1 h7
  rw [hl]
  exact and_congr_right fun hc => T_rule hT (fun j => hy (e j)) h hc (e.symm i) w

end MobilityMatters.Survey.UniformCircleFormation.SquarePolicyTwo
