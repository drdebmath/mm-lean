module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.GeometryNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyStep
public import MobilityMatters.Survey.MutualVisibility.Shared.FbSign
public import MobilityMatters.Survey.MutualVisibility.Shared.DupBnFilterImage

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant], f = 0): the *Compute* of `poudelProgNC` in global coordinates

Stub of hub task #1722 (split).  Status: PROVED (hub task #1786).

| source | Lean name | status |
|---|---|---|
| engine bridge: a *Compute* of an admitted run of `poudelProgNC` applies `gruleNC σ` to the global view | `compute_gruleNC` | PROVED |
| frame transport of `ruleNC` (one-axis frame: translation, scale `s > 0`, reflection of `x`) | `rule_frameNC`, `bn_epsNC_image` | PROVED |

**The engine bridge** (as `SafetyStep.compute_grule` for `Program.poudelProg`, hub task #1749): at
every *Compute* of robot `i` of an admitted event run of `poudelProgNC`, holding the snapshot
`(a, cf)` of its *Look*, its own entry is its current position, its new colour is that of
`gruleNC σ` on its own entry and its global view `gview cf i` (own entry and the robots in opaque
sight), and it starts moving to the stop point (fraction `τ`, non-rigid) of the global target of
`gruleNC σ`, for a side `σ = ±1` that is `sideS` whenever its line is nonempty.  The one-axis frame
(translation, positive scale, reflection of `x`, chosen at every *Look*) maps the local rule to the
global one: `epsNC` scales with the frame (`shadowA`: `|cross|` scales by the square, `ℓ¹` by the
scale), `slopeIdxNCσ` and `sideS` change sign together under the reflection, and the own entry
of `gview` changes nothing (`allPairs` drops pairs with zero cross product, `slopeIdxNCσ` skips
entries at `p`).  Copy and adapt `SafetyStep` and `SafetyFrame` (`rule_frame`).

Proof: the six finset helpers `bn_filter_image`, `bn_image_nonempty`, `bn_inf_image`,
`bn_sup_image`, `bn_mul_lt_zero` and `bn_find_eq` are thin applications of the shared
`Shared/DupBnFilterImage` lemmas (formerly private `sf_*` copies in `SafetyFrame`);
`bn_epsNC_image`
adds to `SafetyFrame`'s `epsS` scaling the scaling `shadowA ↦ s · shadowA` (`allPairs` maps onto
`allPairs`, the cross product scales by `e s²`, `ℓ¹` by `s`); `rule_frameNC` is `rule_frame` with the
slope index over every seen robot off `p` (injectivity of the frame keeps `x.1 ≠ p`); the engine
part reuses `SafetyStep.ss_inv`, `ss_compute`, `ss_others` (generic in the program).
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.BridgeNC

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.GeometryNC
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight

/-- If the rotation matrix `F.R` has vanishing `(0, 1)` entry and unit `(1, 1)` entry,
then its `(1, 0)` entry also vanishes. This is forced by orthogonality of `F.R`:
the two hypotheses fix the second column, and orthogonality then leaves no
nonzero off-diagonal entry in the first row of the product. -/
theorem bn_r10 (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) :
    F.R 1 0 = 0 :=
  MobilityMatters.Survey.MutualVisibility.Shared.frame_r10 F h01 h11

/-- Under the same hypotheses as `bn_r10`, the `(0, 0)` entry of the orthogonal
matrix `F.R` is a sign: it equals `1` or `-1`. Orthogonality forces its square
to be `1`, so no other value is possible. -/
theorem bn_sign (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) :
    F.R 0 0 = 1 ∨ F.R 0 0 = -1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.frame_sign F h01 h11

/-- The `x`-coordinate of the local position of `a` under `F`. Assuming only
`F.R 0 1 = 0`, the local `x`-coordinate is `F.scale` times `F.R 0 0` times the
offset of `a`'s `x`-coordinate from `F.origin 0`; there is no contribution
from the `y`-coordinate. -/
theorem bn_x (F : Frame) (h01 : F.R 0 1 = 0) (a : P) :
    F.toLocal a 0 = F.scale * (F.R 0 0 * (a 0 - F.origin 0)) := by
  simp [Frame.toLocal, h01]

/-- The `y`-coordinate of the local position of `a` under `F`. From
`F.R 0 1 = 0` and `F.R 1 1 = 1` (hence `F.R 1 0 = 0` by `bn_r10`), the local
`y`-coordinate is `F.scale` times the offset of `a`'s `y`-coordinate from
`F.origin 1`: the frame does not mix the coordinates in this entry. -/
theorem bn_y (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) (a : P) :
    F.toLocal a 1 = F.scale * (a 1 - F.origin 1) := by
  simp [Frame.toLocal, bn_r10 F h01 h11, h11]

/-- The scale `F.scale` of a frame `F` is strictly positive. This is the
frame's `scale_pos` field; it is what makes the rescaling arguments below
(order and infimum/supremum transport) preserve inequalities. -/
theorem bn_scale_pos (F : Frame) : 0 < F.scale :=
  F.scale_pos

/-- `F.toGlobal` is a left inverse of `F.toLocal`: converting a global
position `a` to local coordinates and back returns `a` unchanged. -/
theorem bn_inverse (F : Frame) (a : P) : F.toGlobal (F.toLocal a) = a := by
  exact F.toGlobal_toLocal a

/-- Filtering the image of a finset commutes with applying `f` to a filtered
finset, when the predicates match under `f`: the hypothesis `h` says that for
every `x`, `b (f x)` holds exactly when `a x` holds. Hence the elements of
`A.image f` satisfying `b` are exactly the images of the elements of `A`
satisfying `a`. -/
theorem bn_filter_image {α β : Type*} [DecidableEq β] (A : Finset α)
    (f : α → β) (a : α → Prop) (b : β → Prop) [DecidablePred a] [DecidablePred b]
    (h : ∀ x, b (f x) ↔ a x) :
    (A.image f).filter b = (A.filter a).image f :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_bn_filter_image A f a b h

/-- The image of a finset under `f` is nonempty exactly when the finset
itself is nonempty: an image element comes from some element of `A`, and any
element of `A` gives an image element `f x`. -/
theorem bn_image_nonempty {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) :
    (A.image f).Nonempty ↔ A.Nonempty :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_bn_image_nonempty A f

/-- The infimum of `g'` over `B` is `s` times the infimum of `g` over `A`,
when `B` is the image of `A` under `f`, both finsets are nonempty, `s > 0`,
and `g' (f x) = s * g x` for every `x ∈ A`. Scaling the values by the
positive factor `s` scales the infimum by the same factor. -/
theorem bn_inf_image {α β : Type*} [DecidableEq β] {A : Finset α} {B : Finset β}
    {f : α → β} (hAB : B = A.image f) (hA : A.Nonempty) (hB : B.Nonempty)
    (g : α → ℝ) (g' : β → ℝ) (s : ℝ) (hs : 0 < s)
    (hg : ∀ x ∈ A, g' (f x) = s * g x) :
    B.inf' hB g' = s * A.inf' hA g :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_bn_inf_image hAB hA hB g g' s hs hg

/-- The supremum of `g'` over `B` is `s` times the supremum of `g` over `A`,
plus `t`, when `B` is the image of `A` under `f`, both finsets are nonempty,
`s > 0`, and `g' (f x) = s * g x + t` for every `x ∈ A`. An affine rescaling
of the values by `s` (with shift `t`) rescales the supremum the same way. -/
theorem bn_sup_image {α β : Type*} [DecidableEq β] {A : Finset α} {B : Finset β}
    {f : α → β} (hAB : B = A.image f) (hA : A.Nonempty) (hB : B.Nonempty)
    (g : α → ℝ) (g' : β → ℝ) (s t : ℝ) (hs : 0 < s)
    (hg : ∀ x ∈ A, g' (f x) = s * g x + t) :
    B.sup' hB g' = s * A.sup' hA g + t :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_bn_sup_image hAB hA hB g g' s t hs hg

/-- A common nonzero factor `s` cancels in a quotient: `(s * a) / (s * b) = a / b`. -/
theorem bn_cancel_scale {s : ℝ} (hs : s ≠ 0) (a b : ℝ) :
    (s * a) / (s * b) = a / b := by
  by_cases hb : b = 0
  · simp [hb]
  · field_simp [hs, hb] <;> ring

/-- For `s ≠ 0`, `(s ^ 2 * a) / (s * b) = s * (a / b)`: one factor of `s` cancels, one remains. -/
theorem bn_ratio_scale {s : ℝ} (hs : s ≠ 0) (a b : ℝ) :
    (s ^ 2 * a) / (s * b) = s * (a / b) := by
  rw [show s ^ 2 * a = s * (s * a) by ring, bn_cancel_scale hs] <;> ring

/-- For `s ≥ 0`, `min (s * a) (s * b) = s * min a b`. -/
theorem bn_min_scale {s : ℝ} (hs : 0 ≤ s) (a b : ℝ) :
    min (s * a) (s * b) = s * min a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left (mul_le_mul_of_nonneg_left h hs), min_eq_left h]
  · rw [min_eq_right (mul_le_mul_of_nonneg_left h hs), min_eq_right h]

/-- For `s > 0`, `s * a < 0` holds exactly when `a < 0`. -/
theorem bn_mul_lt_zero {s a : ℝ} (hs : 0 < s) :
    s * a < 0 ↔ a < 0 :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_bn_mul_lt_zero hs

/-- The `Nat.find` selection is unchanged under an equivalent predicate. -/
theorem bn_find_eq (A B : ℕ → Prop) (dA : DecidablePred A) (dB : DecidablePred B)
    (eA : Decidable (∃ k, A k)) (eB : Decidable (∃ k, B k))
    (h : ∀ k, A k ↔ B k) :
    @dite ℕ (∃ k, A k) eA (fun hex => @Nat.find A dA hex) (fun _ => 0) =
      @dite ℕ (∃ k, B k) eB (fun hex => @Nat.find B dB hex) (fun _ => 0) :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_bn_find_eq A B dA dB eA eB h

/-- The North-cone step `epsNC` scales with a one-axis frame by `s`. -/
theorem bn_epsNC_image (f : P → P) (s e : ℝ) (hs : 0 < s) (he : e = 1 ∨ e = -1)
    (hf : Function.Injective f) (p : P) (O : Finset (P × Fin 3))
    (hx : ∀ a b : P, f a 0 - f b 0 = s * (e * (a 0 - b 0)))
    (hy : ∀ a b : P, f a 1 - f b 1 = s * (a 1 - b 1))
    (hSouth : southL (f p) (O.image (fun x => (f x.1, x.2))) =
      (southL p O).image (fun x => (f x.1, x.2)))
    (hLine : lineL (f p) (O.image (fun x => (f x.1, x.2))) =
      (lineL p O).image (fun x => (f x.1, x.2)))
    (hObs : (lineL p O).Nonempty ∨ (southL p O).Nonempty) :
    epsNC (f p) (O.image (fun x => (f x.1, x.2))) = s * epsNC p O := by
  classical
  let g : P × Fin 3 → P × Fin 3 := fun x => (f x.1, x.2)
  let q := f p
  let U := O.image g
  change southL q U = (southL p O).image g at hSouth
  change lineL q U = (lineL p O).image g at hLine
  change epsNC q U = s * epsNC p O
  have hSN : (southL q U).Nonempty ↔ (southL p O).Nonempty := by
    rw [hSouth]
    exact bn_image_nonempty _ _
  have hLN : (lineL q U).Nonempty ↔ (lineL p O).Nonempty := by
    rw [hLine]
    exact bn_image_nonempty _ _
  have heAbs : |e| = 1 := by rcases he with h | h <;> rw [h] <;> norm_num
  have hAbsX (a b : P) : |f a 0 - f b 0| = s * |a 0 - b 0| := by
    rw [hx, abs_mul, abs_mul, abs_of_pos hs, heAbs, one_mul]
  have hAbsY (a b : P) : |f a 1 - f b 1| = s * |a 1 - b 1| := by
    rw [hy, abs_mul, abs_of_pos hs]
  have hgapS (h : (southL p O).Nonempty) : gapS q U = s * gapS p O := by
    have hq := hSN.mpr h
    have ht (x : P × Fin 3) (_ : x ∈ southL p O) :
        (g x).1 1 = s * x.1 1 + (q 1 - s * p 1) := by
      change f x.1 1 = s * x.1 1 + (f p 1 - s * p 1)
      nlinarith only [hy x.1 p]
    have hm := bn_sup_image hSouth h hq (fun x => x.1 1) (fun x => x.1 1)
      s (q 1 - s * p 1) hs ht
    unfold gapS
    rw [dif_pos hq, dif_pos h, hm] <;> ring
  have hgapL (h : (lineL p O).Nonempty) : gapL q U = s * gapL p O := by
    have hq := hLN.mpr h
    have hm := bn_inf_image hLine h hq (fun x => |x.1 0 - p 0|)
      (fun x => |x.1 0 - q 0|) s hs (fun x _ => hAbsX x.1 p)
    unfold gapL
    rw [dif_pos hq, dif_pos h, hm]
  have hh : hS q U = s * hS p O := by
    by_cases h : (southL p O).Nonempty
    · simp only [hS, if_pos h, if_pos (hSN.mpr h), hgapS h]
    · simp only [hS, if_neg h, if_neg (mt hSN.mp h), hgapL (hObs.resolve_right h)]
  have hd : dL q U = s * dL p O := by
    by_cases h : (lineL p O).Nonempty
    · simp only [dL, if_pos h, if_pos (hLN.mpr h), hgapL h]
    · simp only [dL, if_neg h, if_neg (mt hLN.mp h), hh]
  have hg : Function.Injective g := by
    intro a b hab
    change (f a.1, a.2) = (f b.1, b.2) at hab
    have hfst := congrArg (fun x : P × Fin 3 => x.1) hab
    have hsnd := congrArg (fun x : P × Fin 3 => x.2) hab
    exact Prod.ext (hf hfst) hsnd
  have hk : slopeK q U = slopeK p O := by
    unfold slopeK
    rw [hSouth, Finset.sum_image (fun _ _ _ _ h => hg h)]
    apply Finset.sum_congr rfl
    intro x _
    change |f x.1 0 - f p 0| / (f p 1 - f x.1 1) = _
    rw [hAbsX, hy, bn_cancel_scale hs.ne']
  have hCross (a b : P) :
      crossAt (f p) (f a) (f b) = (e * s ^ 2) * crossAt p a b := by
    simp only [crossAt, hx, hy]
    ring
  have hL1 (a : P) : l1At (f p) (f a) = s * l1At p a := by
    simp only [l1At, hAbsX, hAbsY]
    ring
  let gg : (P × Fin 3) × (P × Fin 3) → (P × Fin 3) × (P × Fin 3) :=
    fun x => (g x.1, g x.2)
  have hProd : (southL q U).product (southL q U) =
      ((southL p O).product (southL p O)).image gg := by
    rw [hSouth]
    apply Finset.ext
    rintro ⟨u, v⟩
    constructor
    · intro huv
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
      obtain ⟨a, ha, hau⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, hbv⟩ := Finset.mem_image.mp hv
      refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
      change (g a, g b) = (u, v)
      exact Prod.ext hau hbv
    · intro huv
      obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_image.mp huv
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      rw [← heq]
      change (g a, g b) ∈ ((southL p O).image g).product ((southL p O).image g)
      exact Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩
  have hPairs : shadowPairs q U = (shadowPairs p O).image gg := by
    change ((southL q U).product (southL q U)).filter
        (fun x => crossAt q x.1.1 x.2.1 ≠ 0) =
      (((southL p O).product (southL p O)).filter
        (fun x => crossAt p x.1.1 x.2.1 ≠ 0)).image gg
    rw [hProd]
    apply bn_filter_image
    intro x
    change crossAt (f p) (f x.1.1) (f x.2.1) ≠ 0 ↔ crossAt p x.1.1 x.2.1 ≠ 0
    rw [hCross]
    have he0 : e ≠ 0 := by rcases he with h | h <;> rw [h] <;> norm_num
    exact ⟨fun h h0 => h (by rw [h0, mul_zero]),
      fun h => mul_ne_zero (mul_ne_zero he0 (pow_ne_zero _ hs.ne')) h⟩
  have hBN : (shadowPairs q U).Nonempty ↔ (shadowPairs p O).Nonempty := by
    rw [hPairs]
    exact bn_image_nonempty _ _
  have hRatio (a b : P) :
      |crossAt (f p) (f a) (f b)| / (l1At (f p) (f a) + l1At (f p) (f b)) =
        s * (|crossAt p a b| / (l1At p a + l1At p b)) := by
    rw [hCross, abs_mul, abs_mul, heAbs, abs_of_nonneg (sq_nonneg s), one_mul, hL1, hL1,
      ← mul_add, bn_ratio_scale hs.ne']
  have hb : shadowB q U = s * shadowB p O := by
    by_cases h : (shadowPairs p O).Nonempty
    · have hm := bn_inf_image hPairs h (hBN.mpr h)
        (fun x => |crossAt p x.1.1 x.2.1| / (l1At p x.1.1 + l1At p x.2.1))
        (fun x => |crossAt q x.1.1 x.2.1| / (l1At q x.1.1 + l1At q x.2.1))
        s hs (fun x _ => hRatio x.1.1 x.2.1)
      unfold shadowB
      rw [dif_pos (hBN.mpr h), dif_pos h, hm]
    · unfold shadowB
      rw [dif_neg (mt hBN.mp h), dif_neg h, hh]
  have hStep (d h k : ℝ) :
      (s * d) * (s * h) / (8 * (k * (s * h) + s * d)) =
        s * (d * h / (8 * (k * h + d))) := by
    rw [show (s * d) * (s * h) = s ^ 2 * (d * h) by ring,
      show 8 * (k * (s * h) + s * d) = s * (8 * (k * h + d)) by ring,
      bn_ratio_scale hs.ne']
  have hQuarter (a : ℝ) : s * a / 4 = s * (a / 4) := by ring
  have hES : epsS q U = s * epsS p O := by
    simp only [epsS, hh, hd, hk, hb, hQuarter, hStep, bn_min_scale hs.le]
  have hProdA : U ×ˢ U = (O ×ˢ O).image gg := by
    apply Finset.ext
    rintro ⟨u, v⟩
    constructor
    · intro huv
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
      obtain ⟨a, ha, hau⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb', hbv⟩ := Finset.mem_image.mp hv
      refine Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb'⟩, ?_⟩
      change (g a, g b) = (u, v)
      exact Prod.ext hau hbv
    · intro huv
      obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_image.mp huv
      obtain ⟨ha, hb'⟩ := Finset.mem_product.mp hab
      rw [← heq]
      exact Finset.mem_product.mpr
        ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, Finset.mem_image.mpr ⟨b, hb', rfl⟩⟩
  have hAll : allPairs q U = (allPairs p O).image gg := by
    unfold allPairs
    rw [hProdA]
    apply bn_filter_image
    intro x
    change crossAt (f p) (f x.1.1) (f x.2.1) ≠ 0 ↔ crossAt p x.1.1 x.2.1 ≠ 0
    rw [hCross]
    have he0 : e ≠ 0 := by rcases he with h | h <;> rw [h] <;> norm_num
    exact ⟨fun h h0 => h (by rw [h0, mul_zero]),
      fun h => mul_ne_zero (mul_ne_zero he0 (pow_ne_zero _ hs.ne')) h⟩
  have hAN : (allPairs q U).Nonempty ↔ (allPairs p O).Nonempty := by
    rw [hAll]
    exact bn_image_nonempty _ _
  have hA : shadowA q U = s * shadowA p O := by
    by_cases h : (allPairs p O).Nonempty
    · have hm := bn_inf_image hAll h (hAN.mpr h)
        (fun x => |crossAt p x.1.1 x.2.1| / (l1At p x.1.1 + l1At p x.2.1))
        (fun x => |crossAt q x.1.1 x.2.1| / (l1At q x.1.1 + l1At q x.2.1))
        s hs (fun x _ => hRatio x.1.1 x.2.1)
      unfold shadowA
      rw [dif_pos (hAN.mpr h), dif_pos h, hm]
    · unfold shadowA
      rw [dif_neg (mt hAN.mp h), dif_neg h, hh]
  simp only [epsNC, hES, hA, hQuarter, bn_min_scale hs.le]

/-- **`ruleNC` in global coordinates**: in a frame of the one-axis agreement, `ruleNC` applied to
the local view gives the colour of `gruleNC σ` and, mapped back, its destination, for a side
`σ = ±1` that is `sideS` whenever the robot's line is nonempty. -/
theorem rule_frameNC (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) (p : P) (col : Fin 3)
    (O : Finset (P × Fin 3)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ((lineL p O).Nonempty → σ = sideS p O) ∧
      (ruleNC (F.toLocal p) col (O.image (fun x => (F.toLocal x.1, x.2)))).1 =
        (gruleNC σ p col O).1 ∧
      F.toGlobal (ruleNC (F.toLocal p) col (O.image (fun x => (F.toLocal x.1, x.2)))).2 =
        (gruleNC σ p col O).2 := by
  classical
  let s := F.scale
  let e := F.R 0 0
  let q := F.toLocal p
  let g : P × Fin 3 → P × Fin 3 := fun x => (F.toLocal x.1, x.2)
  let U := O.image g
  have hs : 0 < s := bn_scale_pos F
  have he : e = 1 ∨ e = -1 := bn_sign F h01 h11
  have he0 : e ≠ 0 := by rcases he with h | h <;> rw [h] <;> norm_num
  have hx (a b : P) : F.toLocal a 0 - F.toLocal b 0 = s * (e * (a 0 - b 0)) := by
    simp only [bn_x F h01, s, e]
    ring
  have hy (a b : P) : F.toLocal a 1 - F.toLocal b 1 = s * (a 1 - b 1) := by
    simp only [bn_y F h01 h11, s]
    ring
  have hInj : Function.Injective F.toLocal := by
    intro a b hab
    simpa only [bn_inverse F] using congrArg F.toGlobal hab
  have hSouth : southL q U = (southL p O).image g := by
    unfold southL
    apply bn_filter_image
    intro x
    change F.toLocal x.1 1 < F.toLocal p 1 ↔ x.1 1 < p 1
    rw [← sub_neg, hy, bn_mul_lt_zero hs, sub_neg]
  have hLine : lineL q U = (lineL p O).image g := by
    unfold lineL
    apply bn_filter_image
    intro x
    change (F.toLocal x.1 1 = F.toLocal p 1 ∧ F.toLocal x.1 ≠ F.toLocal p) ↔
      (x.1 1 = p 1 ∧ x.1 ≠ p)
    have hyEq : F.toLocal x.1 1 = F.toLocal p 1 ↔ x.1 1 = p 1 := by
      rw [← sub_eq_zero, hy, mul_eq_zero, or_iff_right hs.ne', sub_eq_zero]
    exact and_congr hyEq (not_congr hInj.eq_iff)
  have hSN : (southL q U).Nonempty ↔ (southL p O).Nonempty := by
    rw [hSouth]
    exact bn_image_nonempty _ _
  have hLN : (lineL q U).Nonempty ↔ (lineL p O).Nonempty := by
    rw [hLine]
    exact bn_image_nonempty _ _
  have hBlocked : blocked q U ↔ blocked p O := by
    unfold blocked
    rw [hSouth]
    constructor
    · rintro ⟨x, hx, hc⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨y, hy, hc⟩
    · rintro ⟨x, hx, hc⟩
      exact ⟨g x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, hc⟩
  let W := ((lineL p O).filter (fun x => x.1 0 < p 0)).Nonempty
  let E := ((lineL p O).filter (fun x => p 0 < x.1 0)).Nonempty
  let W' := ((lineL q U).filter (fun x => x.1 0 < q 0)).Nonempty
  let E' := ((lineL q U).filter (fun x => q 0 < x.1 0)).Nonempty
  have hFilter (a b : (P × Fin 3) → Prop) [DecidablePred a] [DecidablePred b]
      (hab : ∀ x, b (g x) ↔ a x) :
      ((lineL q U).filter b).Nonempty ↔ ((lineL p O).filter a).Nonempty := by
    rw [hLine, bn_filter_image (lineL p O) g a b hab]
    exact bn_image_nonempty _ _
  have hOrder (a b : P) : F.toLocal a 0 < F.toLocal b 0 ↔ e * (a 0 - b 0) < 0 := by
    rw [← sub_neg, hx, bn_mul_lt_zero hs]
  have hForward (h : e = 1) (a b : P) :
      F.toLocal a 0 < F.toLocal b 0 ↔ a 0 < b 0 := by
    rw [hOrder, h, one_mul, sub_neg]
  have hReverse (h : e = -1) (a b : P) :
      F.toLocal a 0 < F.toLocal b 0 ↔ b 0 < a 0 := by
    rw [hOrder, h]
    constructor <;> intro ha <;> linarith only [ha]
  have hKeep (h : e = 1) : (W' ↔ W) ∧ (E' ↔ E) := by
    exact ⟨hFilter (fun x => x.1 0 < p 0) (fun x => x.1 0 < q 0)
        (fun x => hForward h x.1 p),
      hFilter (fun x => p 0 < x.1 0) (fun x => q 0 < x.1 0)
        (fun x => hForward h p x.1)⟩
  have hSwap (h : e = -1) : (W' ↔ E) ∧ (E' ↔ W) := by
    exact ⟨hFilter (fun x => p 0 < x.1 0) (fun x => x.1 0 < q 0)
        (fun x => hReverse h x.1 p),
      hFilter (fun x => x.1 0 < p 0) (fun x => q 0 < x.1 0)
        (fun x => hReverse h p x.1)⟩
  have hEndpoint : endpoint q U ↔ endpoint p O := by
    change ¬ (W' ∧ E') ↔ ¬ (W ∧ E)
    rcases he with h | h
    · exact not_congr (and_congr (hKeep h).1 (hKeep h).2)
    · exact not_congr ((and_congr (hSwap h).1 (hSwap h).2).trans and_comm)
  let σ : ℝ := if (lineL p O).Nonempty then sideS p O else -e
  have hσLine (h : (lineL p O).Nonempty) : σ = sideS p O := if_pos h
  have hσ : σ = 1 ∨ σ = -1 := by
    by_cases h : (lineL p O).Nonempty
    · rw [hσLine h]
      exact Geometry.g_side p O
    · change (if (lineL p O).Nonempty then sideS p O else -e) = 1 ∨
        (if (lineL p O).Nonempty then sideS p O else -e) = -1
      rcases he with he | he <;> simp [h, he]
  have hSide (hp : endpoint p O) : sideS q U = e * σ := by
    by_cases hl : (lineL p O).Nonempty
    · rw [hσLine hl]
      change (if W' then (1 : ℝ) else -1) = e * (if W then 1 else -1)
      rcases he with h | h
      · by_cases hw : W
        · simp only [if_pos hw, if_pos ((hKeep h).1.mpr hw), h, one_mul]
        · simp only [if_neg hw, if_neg (mt (hKeep h).1.mp hw), h, one_mul]
      · have hSome : W ∨ E := by
          obtain ⟨x, hx⟩ := hl
          have hLineX := (Finset.mem_filter.mp hx).2
          rcases lt_trichotomy (x.1 0) (p 0) with hlt | heq | hgt
          · exact Or.inl ⟨x, Finset.mem_filter.mpr ⟨hx, hlt⟩⟩
          · exact (hLineX.2 (Geometry.g_ext heq hLineX.1)).elim
          · exact Or.inr ⟨x, Finset.mem_filter.mpr ⟨hx, hgt⟩⟩
        by_cases hw : W
        · have hnE : ¬ E := fun hE => hp ⟨hw, hE⟩
          rw [if_pos hw, if_neg (mt (hSwap h).1.mp hnE), h, mul_one]
        · have hE := hSome.resolve_left hw
          rw [if_neg hw, if_pos ((hSwap h).1.mpr hE), h]
          norm_num
    · have hnW' : ¬ W' := by
        rintro ⟨x, hx⟩
        exact hl (hLN.mp ⟨x, (Finset.mem_filter.mp hx).1⟩)
      have hσ0 : σ = -e := if_neg hl
      change (if W' then (1 : ℝ) else -1) = e * σ
      rw [if_neg hnW', hσ0]
      rcases he with h | h <;> rw [h] <;> norm_num
  have hSlope (τ : ℝ) : slopeIdxNCσ (e * τ) q U = slopeIdxNCσ τ p O := by
    let A : ℕ → Prop := fun k => ∀ x ∈ U, x.1 ≠ q →
      ((k : ℝ) + 1) * (x.1 0 - q 0) ≠ (e * τ) * (q 1 - x.1 1)
    let B : ℕ → Prop := fun k => ∀ x ∈ O, x.1 ≠ p →
      ((k : ℝ) + 1) * (x.1 0 - p 0) ≠ τ * (p 1 - x.1 1)
    have hAB (k : ℕ) : A k ↔ B k := by
      have hTest (x : P × Fin 3) :
          ((k : ℝ) + 1) * (F.toLocal x.1 0 - F.toLocal p 0) ≠
              (e * τ) * (F.toLocal p 1 - F.toLocal x.1 1) ↔
            ((k : ℝ) + 1) * (x.1 0 - p 0) ≠ τ * (p 1 - x.1 1) := by
        rw [hx, hy]
        rw [show ((k : ℝ) + 1) * (s * (e * (x.1 0 - p 0))) =
            (s * e) * (((k : ℝ) + 1) * (x.1 0 - p 0)) by ring,
          show (e * τ) * (s * (p 1 - x.1 1)) = (s * e) * (τ * (p 1 - x.1 1)) by ring]
        exact not_congr ⟨mul_left_cancel₀ (mul_ne_zero hs.ne' he0),
          congrArg (fun z : ℝ => (s * e) * z)⟩
      change (∀ x ∈ U, x.1 ≠ q →
          ((k : ℝ) + 1) * (x.1 0 - q 0) ≠ (e * τ) * (q 1 - x.1 1)) ↔
        (∀ x ∈ O, x.1 ≠ p → ((k : ℝ) + 1) * (x.1 0 - p 0) ≠ τ * (p 1 - x.1 1))
      constructor
      · intro h x hx hxp
        have hm : g x ∈ U := Finset.mem_image.mpr ⟨x, hx, rfl⟩
        exact (hTest x).mp (h (g x) hm (fun h' => hxp (hInj h')))
      · intro h x hx hxq
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact (hTest y).mpr (h y hy (fun h' => hxq (congrArg F.toLocal h')))
    unfold slopeIdxNCσ
    exact bn_find_eq A B _ _ _ _ hAB
  have hMove (hp : endpoint p O) (ho : (lineL p O).Nonempty ∨ (southL p O).Nonempty) :
      destNCσ (sideS q U) q U = F.toLocal (destNCσ σ p O) := by
    have hε : epsNC q U = s * epsNC p O :=
      bn_epsNC_image F.toLocal s e hs he hInj p O hx hy hSouth hLine ho
    apply Geometry.g_ext
    · rw [nc_dest0, hSide hp, hSlope σ, hε, bn_x F h01 (destNCσ σ p O), nc_dest0]
      simp only [q, bn_x F h01 p, s, e] <;> ring
    · rw [nc_dest1, hε, bn_y F h01 h11 (destNCσ σ p O), nc_dest1]
      simp only [q, bn_y F h01 h11 p, s] <;> ring
  have hr : ruleNC q col U = ((gruleNC σ p col O).1, F.toLocal (gruleNC σ p col O).2) := by
    rw [ruleNC_eq_gruleNC]
    simp only [gruleNC, hBlocked, hEndpoint, hLN, hSN]
    split_ifs <;> try rfl
    have hObs : (lineL p O).Nonempty ∨ (southL p O).Nonempty := by
      by_cases hl : (lineL p O).Nonempty
      · exact Or.inl hl
      · exact Or.inr (by
          by_contra hn
          exact ‹¬ (¬ (lineL p O).Nonempty ∧ ¬ (southL p O).Nonempty)› ⟨hl, hn⟩)
    exact congrArg (fun d : P => (cTransit, d)) (hMove ‹endpoint p O› hObs)
  refine ⟨σ, hσ, hσLine, ?_, ?_⟩
  · change (ruleNC q col U).1 = _
    rw [hr]
  · change F.toGlobal (ruleNC q col U).2 = _
    rw [hr]
    exact bn_inverse F _

/-- **The *Compute* of an admitted run of `poudelProgNC` in global coordinates.** -/
theorem compute_gruleNC {k : ℕ} (inst : PlaneInstance k) (r : RunNC k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d) :
    ∀ t i a (cf : Fin k → P × Fin 3), r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      (cf i).1 = r.posAt t i ∧
      ∃ σ τ : ℝ, (σ = 1 ∨ σ = -1) ∧ ((lineL (cf i).1 (gview cf i)).Nonempty →
          σ = sideS (cf i).1 (gview cf i)) ∧
        ((r.state (t + 1)).conf i).1.2 = (gruleNC σ (cf i).1 (cf i).2 (gview cf i)).1 ∧
        (r.state (t + 1)).phase i =
          .moving (stopPoint (cf i).1 (gruleNC σ (cf i).1 (cf i).2 (gview cf i)).2 τ 1) := by
  intro t i a cf hev hph
  obtain ⟨-, hfr, -, -, -⟩ := hadm
  obtain ⟨⟨m, hm⟩, hpos⟩ := SafetyStep.ss_inv r t i a cf hph
  obtain ⟨adv, rfl⟩ : ∃ adv : PlaneAdv k,
      (adv : (PlaneAlgo.system axes_lights_async_one_axis
        ((poudelProgNC.run k).at inst.pattern)).Adv) = a := ⟨a, rfl⟩
  have hR : (adv.frames i).R 0 1 = 0 ∧ (adv.frames i).R 1 1 = 1 := by
    have h := hfr m i
    rw [← hm] at h
    exact mem_oneAxisFrames_similarity.1 h
  obtain ⟨σ, hσ, hside, hcol, hdest⟩ :=
    rule_frameNC (adv.frames i) hR.1 hR.2 (cf i).1 (cf i).2 (gview cf i)
  have hrun : r.state (t + 1) = (r.state t).run
      (PlaneAlgo.algorithm axes_lights_async_one_axis ((poudelProgNC.run k).at inst.pattern))
      (Assemble.PlaneEvents.planePaths axes_lights_async_one_axis
        ((poudelProgNC.run k).at inst.pattern)) (r.adv t) (.compute i) := by
    show (r.state t).run _ _ (r.adv t) (r.ev t) = _
    rw [hev]
  obtain ⟨hc1, hp1⟩ := SafetyStep.ss_compute
    (alg := PlaneAlgo.algorithm axes_lights_async_one_axis ((poudelProgNC.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_lights_async_one_axis
      ((poudelProgNC.run k).at inst.pattern))
    (r.state t) (r.adv t) i adv cf hph
  refine ⟨hpos, σ, adv.travel i, hσ, hside, ?_, ?_⟩
  · rw [hrun, hc1]
    show (ruleNC ((adv.frames i).toLocal (cf i).1) (cf i).2
      (Common.Multiplicity.observe .none (((adv.frames i).toLocal (cf i).1, (cf i).2) ::ₘ
        sightColoredRobots MobilityMatters.Plane.Visibility.unlimited
          (fun c i j => SeesOpaque c i j) (adv.frames i) (fun j => (cf j).1)
          (fun j => (cf j).2) i))).1 = _
    rw [SafetyStep.ss_others]
    exact hcol
  · rw [hrun, hp1]
    show Assemble.PlaneEvents.Phase.moving
        (sys := PlaneAlgo.system axes_lights_async_one_axis ((poudelProgNC.run k).at inst.pattern))
        (stopPoint (cf i).1 ((adv.frames i).toGlobal (ruleNC ((adv.frames i).toLocal (cf i).1)
          (cf i).2 (Common.Multiplicity.observe .none
            (((adv.frames i).toLocal (cf i).1, (cf i).2) ::ₘ
              sightColoredRobots MobilityMatters.Plane.Visibility.unlimited
                (fun c i j => SeesOpaque c i j) (adv.frames i) (fun j => (cf j).1)
                (fun j => (cf j).2) i))).2) (adv.travel i) 1) = _
    rw [SafetyStep.ss_others, hdest]

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.BridgeNC
