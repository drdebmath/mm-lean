module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyDest
public import MobilityMatters.Survey.MutualVisibility.Shared.FbSign
public import MobilityMatters.Survey.MutualVisibility.Shared.DupBnFilterImage
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant], f = 0): the rule in global coordinates

Stub of hub task #1727 (split).  Status: STATED ONLY until proved.

**Frame transport.**  A frame of the one-axis agreement (`R 0 1 = 0`, `R 1 1 = 1`, so `R 1 0 = 0`
and `R 0 0 = ±1`, scale `s > 0`) maps `x` to `(s e (x 0 - o 0), s (x 1 - o 1))`, `e = R 0 0`.  It
keeps the South / line / side filters (sides swap when `e = -1`), the colours, `blocked`,
`endpoint`; the gaps, `hS`, `dL`, `shadowB`, `epsS` scale by `s`; `slopeK` is unchanged; and the
slope index of the side `e σ` in the frame is the global slope index of `σ`.  Hence the local rule,
mapped back, is `grule σ` with `σ = sideS p O` when the line is nonempty and `σ = -e` otherwise.
Precedent: `Survey/Gathering/BhagatCrashOneAxisProgram.lean` (`bc_transport`, `toGlobal_bdest`,
`bc_toLocal_x`, ...).
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyFrame

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyDest


private theorem sf_r10 (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) :
    F.R 1 0 = 0 :=
  MobilityMatters.Survey.MutualVisibility.Shared.frame_r10 F h01 h11

private theorem sf_sign (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) :
    F.R 0 0 = 1 ∨ F.R 0 0 = -1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.frame_sign F h01 h11

private theorem sf_x (F : Frame) (h01 : F.R 0 1 = 0) (a : P) :
    F.toLocal a 0 = F.scale * (F.R 0 0 * (a 0 - F.origin 0)) := by
  simp [Frame.toLocal, h01]

private theorem sf_y (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) (a : P) :
    F.toLocal a 1 = F.scale * (a 1 - F.origin 1) := by
  simp [Frame.toLocal, sf_r10 F h01 h11, h11]

private theorem sf_scale_pos (F : Frame) : 0 < F.scale :=
  F.scale_pos

private theorem sf_inverse (F : Frame) (a : P) : F.toGlobal (F.toLocal a) = a :=
  F.toGlobal_toLocal a

private theorem sf_filter_image {α β : Type*} [DecidableEq β] (A : Finset α)
    (f : α → β) (a : α → Prop) (b : β → Prop) [DecidablePred a] [DecidablePred b]
    (h : ∀ x, b (f x) ↔ a x) :
    (A.image f).filter b = (A.filter a).image f :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_bn_filter_image A f a b h

private theorem sf_image_nonempty {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) :
    (A.image f).Nonempty ↔ A.Nonempty :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_bn_image_nonempty A f

private theorem sf_inf_image {α β : Type*} [DecidableEq β] {A : Finset α} {B : Finset β}
    {f : α → β} (hAB : B = A.image f) (hA : A.Nonempty) (hB : B.Nonempty)
    (g : α → ℝ) (g' : β → ℝ) (s : ℝ) (hs : 0 < s)
    (hg : ∀ x ∈ A, g' (f x) = s * g x) :
    B.inf' hB g' = s * A.inf' hA g :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_bn_inf_image hAB hA hB g g' s hs hg

private theorem sf_sup_image {α β : Type*} [DecidableEq β] {A : Finset α} {B : Finset β}
    {f : α → β} (hAB : B = A.image f) (hA : A.Nonempty) (hB : B.Nonempty)
    (g : α → ℝ) (g' : β → ℝ) (s t : ℝ) (hs : 0 < s)
    (hg : ∀ x ∈ A, g' (f x) = s * g x + t) :
    B.sup' hB g' = s * A.sup' hA g + t :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_bn_sup_image hAB hA hB g g' s t hs hg

private theorem sf_mul_lt_zero {s a : ℝ} (hs : 0 < s) :
    s * a < 0 ↔ a < 0 :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_bn_mul_lt_zero hs

private theorem sf_find_eq (A B : ℕ → Prop) (dA : DecidablePred A) (dB : DecidablePred B)
    (eA : Decidable (∃ k, A k)) (eB : Decidable (∃ k, B k))
    (h : ∀ k, A k ↔ B k) :
    @dite ℕ (∃ k, A k) eA (fun hex => @Nat.find A dA hex) (fun _ => 0) =
      @dite ℕ (∃ k, B k) eB (fun hex => @Nat.find B dB hex) (fun _ => 0) :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_bn_find_eq A B dA dB eA eB h

private theorem sf_cancel_scale {s : ℝ} (hs : s ≠ 0) (a b : ℝ) :
    (s * a) / (s * b) = a / b := by
  by_cases hb : b = 0
  · simp [hb]
  · field_simp [hs, hb] <;> ring

/-- For `s ≠ 0`, `(s ^ 2 * a) / (s * b) = s * (a / b)`: one factor of `s` cancels and the other remains. -/
private theorem sf_ratio_scale {s : ℝ} (hs : s ≠ 0) (a b : ℝ) :
    (s ^ 2 * a) / (s * b) = s * (a / b) := by
  rw [show s ^ 2 * a = s * (s * a) by ring, sf_cancel_scale hs] <;> ring

private theorem sf_min_scale {s : ℝ} (hs : 0 ≤ s) (a b : ℝ) :
    min (s * a) (s * b) = s * min a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left (mul_le_mul_of_nonneg_left h hs), min_eq_left h]
  · rw [min_eq_right (mul_le_mul_of_nonneg_left h hs), min_eq_right h]





private theorem sf_eps_image (f : P → P) (s e : ℝ) (hs : 0 < s) (he : e = 1 ∨ e = -1)
    (hf : Function.Injective f) (p : P) (O : Finset (P × Fin 3))
    (hx : ∀ a b : P, f a 0 - f b 0 = s * (e * (a 0 - b 0)))
    (hy : ∀ a b : P, f a 1 - f b 1 = s * (a 1 - b 1))
    (hSouth : southL (f p) (O.image (fun x => (f x.1, x.2))) =
      (southL p O).image (fun x => (f x.1, x.2)))
    (hLine : lineL (f p) (O.image (fun x => (f x.1, x.2))) =
      (lineL p O).image (fun x => (f x.1, x.2)))
    (hObs : (lineL p O).Nonempty ∨ (southL p O).Nonempty) :
    epsS (f p) (O.image (fun x => (f x.1, x.2))) = s * epsS p O := by
  classical
  let g : P × Fin 3 → P × Fin 3 := fun x => (f x.1, x.2)
  let q := f p
  let U := O.image g
  change southL q U = (southL p O).image g at hSouth
  change lineL q U = (lineL p O).image g at hLine
  change epsS q U = s * epsS p O
  have hSN : (southL q U).Nonempty ↔ (southL p O).Nonempty := by
    rw [hSouth]
    exact sf_image_nonempty _ _
  have hLN : (lineL q U).Nonempty ↔ (lineL p O).Nonempty := by
    rw [hLine]
    exact sf_image_nonempty _ _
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
    have hm := sf_sup_image hSouth h hq (fun x => x.1 1) (fun x => x.1 1)
      s (q 1 - s * p 1) hs ht
    unfold gapS
    rw [dif_pos hq, dif_pos h, hm] <;> ring
  have hgapL (h : (lineL p O).Nonempty) : gapL q U = s * gapL p O := by
    have hq := hLN.mpr h
    have hm := sf_inf_image hLine h hq (fun x => |x.1 0 - p 0|)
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
    rw [hAbsX, hy, sf_cancel_scale hs.ne']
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
    apply sf_filter_image
    intro x
    change crossAt (f p) (f x.1.1) (f x.2.1) ≠ 0 ↔ crossAt p x.1.1 x.2.1 ≠ 0
    rw [hCross]
    have he0 : e ≠ 0 := by rcases he with h | h <;> rw [h] <;> norm_num
    exact ⟨fun h h0 => h (by rw [h0, mul_zero]),
      fun h => mul_ne_zero (mul_ne_zero he0 (pow_ne_zero _ hs.ne')) h⟩
  have hBN : (shadowPairs q U).Nonempty ↔ (shadowPairs p O).Nonempty := by
    rw [hPairs]
    exact sf_image_nonempty _ _
  have hRatio (a b : P) :
      |crossAt (f p) (f a) (f b)| / (l1At (f p) (f a) + l1At (f p) (f b)) =
        s * (|crossAt p a b| / (l1At p a + l1At p b)) := by
    rw [hCross, abs_mul, abs_mul, heAbs, abs_of_nonneg (sq_nonneg s), one_mul, hL1, hL1,
      ← mul_add, sf_ratio_scale hs.ne']
  have hb : shadowB q U = s * shadowB p O := by
    by_cases h : (shadowPairs p O).Nonempty
    · have hm := sf_inf_image hPairs h (hBN.mpr h)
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
      sf_ratio_scale hs.ne']
  have hQuarter (a : ℝ) : s * a / 4 = s * (a / 4) := by ring
  simp only [epsS, hh, hd, hk, hb, hQuarter, hStep, sf_min_scale hs.le]

/-- **The rule in global coordinates**: in a frame of the one-axis agreement, the rule applied to
the local view gives the colour of `grule σ` and, mapped back, its destination, for a side
`σ = ±1` that is `sideS` whenever the robot's line is nonempty. -/
theorem rule_frame (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) (p : P) (col : Fin 3)
    (O : Finset (P × Fin 3)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ((lineL p O).Nonempty → σ = sideS p O) ∧
      (rule (F.toLocal p) col (O.image (fun x => (F.toLocal x.1, x.2)))).1 =
        (grule σ p col O).1 ∧
      F.toGlobal (rule (F.toLocal p) col (O.image (fun x => (F.toLocal x.1, x.2)))).2 =
        (grule σ p col O).2 := by
  classical
  let s := F.scale
  let e := F.R 0 0
  let q := F.toLocal p
  let g : P × Fin 3 → P × Fin 3 := fun x => (F.toLocal x.1, x.2)
  let U := O.image g
  have hs : 0 < s := sf_scale_pos F
  have he : e = 1 ∨ e = -1 := sf_sign F h01 h11
  have he0 : e ≠ 0 := by rcases he with h | h <;> rw [h] <;> norm_num
  have hx (a b : P) : F.toLocal a 0 - F.toLocal b 0 = s * (e * (a 0 - b 0)) := by
    simp only [sf_x F h01, s, e]
    ring
  have hy (a b : P) : F.toLocal a 1 - F.toLocal b 1 = s * (a 1 - b 1) := by
    simp only [sf_y F h01 h11, s]
    ring
  have hInj : Function.Injective F.toLocal := by
    intro a b hab
    simpa only [sf_inverse F] using congrArg F.toGlobal hab
  have hSouth : southL q U = (southL p O).image g := by
    unfold southL
    apply sf_filter_image
    intro x
    change F.toLocal x.1 1 < F.toLocal p 1 ↔ x.1 1 < p 1
    rw [← sub_neg, hy, sf_mul_lt_zero hs, sub_neg]
  have hLine : lineL q U = (lineL p O).image g := by
    unfold lineL
    apply sf_filter_image
    intro x
    change (F.toLocal x.1 1 = F.toLocal p 1 ∧ F.toLocal x.1 ≠ F.toLocal p) ↔
      (x.1 1 = p 1 ∧ x.1 ≠ p)
    have hyEq : F.toLocal x.1 1 = F.toLocal p 1 ↔ x.1 1 = p 1 := by
      rw [← sub_eq_zero, hy, mul_eq_zero, or_iff_right hs.ne', sub_eq_zero]
    exact and_congr hyEq (not_congr hInj.eq_iff)
  have hSN : (southL q U).Nonempty ↔ (southL p O).Nonempty := by
    rw [hSouth]
    exact sf_image_nonempty _ _
  have hLN : (lineL q U).Nonempty ↔ (lineL p O).Nonempty := by
    rw [hLine]
    exact sf_image_nonempty _ _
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
    rw [hLine, sf_filter_image (lineL p O) g a b hab]
    exact sf_image_nonempty _ _
  have hOrder (a b : P) : F.toLocal a 0 < F.toLocal b 0 ↔ e * (a 0 - b 0) < 0 := by
    rw [← sub_neg, hx, sf_mul_lt_zero hs]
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
  have hSlope (τ : ℝ) : slopeIdxσ (e * τ) q U = slopeIdxσ τ p O := by
    let A : ℕ → Prop := fun k => ∀ x ∈ southL q U,
      ((k : ℝ) + 1) * (x.1 0 - q 0) ≠ (e * τ) * (q 1 - x.1 1)
    let B : ℕ → Prop := fun k => ∀ x ∈ southL p O,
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
      change (∀ x ∈ southL q U,
          ((k : ℝ) + 1) * (x.1 0 - q 0) ≠ (e * τ) * (q 1 - x.1 1)) ↔
        (∀ x ∈ southL p O, ((k : ℝ) + 1) * (x.1 0 - p 0) ≠ τ * (p 1 - x.1 1))
      rw [hSouth]
      constructor
      · intro h x hx
        have hm : g x ∈ (southL p O).image g := Finset.mem_image.mpr ⟨x, hx, rfl⟩
        exact (hTest x).mp (h (g x) hm)
      · intro h x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact (hTest y).mpr (h y hy)
    unfold slopeIdxσ
    exact sf_find_eq A B _ _ _ _ hAB
  have hMove (hp : endpoint p O) (ho : (lineL p O).Nonempty ∨ (southL p O).Nonempty) :
      destσ (sideS q U) q U = F.toLocal (destσ σ p O) := by
    have hε : epsS q U = s * epsS p O :=
      sf_eps_image F.toLocal s e hs he hInj p O hx hy hSouth hLine ho
    apply Geometry.g_ext
    · rw [sd_dest0, hSide hp, hSlope σ, hε, sf_x F h01 (destσ σ p O), sd_dest0]
      simp only [q, sf_x F h01 p, s, e] <;> ring
    · rw [sd_dest1, hε, sf_y F h01 h11 (destσ σ p O), sd_dest1]
      simp only [q, sf_y F h01 h11 p, s] <;> ring
  have hr : rule q col U = ((grule σ p col O).1, F.toLocal (grule σ p col O).2) := by
    rw [rule_eq_grule]
    simp only [grule, hBlocked, hEndpoint, hLN, hSN]
    split_ifs <;> try rfl
    have hObs : (lineL p O).Nonempty ∨ (southL p O).Nonempty := by
      by_cases hl : (lineL p O).Nonempty
      · exact Or.inl hl
      · exact Or.inr (by
          by_contra hn
          exact ‹¬ (¬ (lineL p O).Nonempty ∧ ¬ (southL p O).Nonempty)› ⟨hl, hn⟩)
    exact congrArg (fun d : P => (cTransit, d)) (hMove ‹endpoint p O› hObs)
  refine ⟨σ, hσ, hσLine, ?_, ?_⟩
  · change (rule q col U).1 = _
    rw [hr]
  · change F.toGlobal (rule q col U).2 = _
    rw [hr]
    exact sf_inverse F _

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyFrame
