module

public import MobilityMatters.Survey.Gathering.Models.CrashOneAxisOpaque
public import MobilityMatters.Assemble.Plane.ComposeAdmissible
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

@[expose] public section

/-!
# The program of [Bhagat2016Faulttolerant] §4.2 (`GatheringObstructed`), for every team

Hub task #1164 (part of #772), subtask A: the program and its frame invariance.

**The program** (local coordinates; `p` the robot's own point, `S` the points it sees; North is
the common axis, the `x` axis may be reflected, scale and origin are arbitrary):

* some seen point is strictly North of `p` (`Up(r_i) ≠ φ`): go to the nearer **corner** (the
  point of least or greatest `x`) of the lowest occupied line strictly above `p` (`nextLine`);
  on a tie the local tie-break picks the least local `x` (`bdestB true`), which in global
  coordinates is one of the two corners (`bdestB b`, `b` read off the frame);
* otherwise (`p` is on the northernmost line, `Up(r_i) = φ`):
  - no other seen point on the line (`|Sm(r_i)| = 1`): stay;
  - seen points on the line on both sides (`p ∉ M(L(Sm(r_i)))`): `LowerPoint`, straight South by
    half the gap to the next occupied line below, or, with nothing below, by half the distance to
    the nearest seen point of the line;
  - seen points on one side only (a corner): the peak `peak p o` over `p` and the nearest seen
    point `o` of the line (`ComputeTrianglePeak`).  The paper's peak is that of the
    equilateral triangle; `peak` uses sides of slope `2` (no square root), for which the
    paper's Observation 2 holds as well.

The robots see with opaque bodies (`SeesOpaque`); a robot sees every point of the lowest occupied
line above it, and its nearest neighbours on its own line.
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.Models

/-- The **peak** over two points `p`, `o` of one horizontal line: above their midpoint, at the
height of `p` plus their horizontal distance (sides of slope `2`). -/
noncomputable def peak (p o : P) : P := !₂[(p 0 + o 0) / 2, p 1 + |p 0 - o 0|]

/-- The seen points strictly North of `p`. -/
noncomputable def upPts (p : P) (S : Finset P) : Finset P := S.filter (fun x => p 1 < x 1)

/-- The seen points strictly South of `p`. -/
noncomputable def downPts (p : P) (S : Finset P) : Finset P := S.filter (fun x => x 1 < p 1)

/-- The seen points of the horizontal line of `p`, other than `p`. -/
noncomputable def linePts (p : P) (S : Finset P) : Finset P :=
  S.filter (fun x => x 1 = p 1 ∧ x ≠ p)

open Classical in
/-- **The destination**, with the tie-break `b` between two equidistant corners (`true`: the
corner of least `x`). -/
noncomputable def bdestB (b : Bool) (p : P) (S : Finset P) : P :=
  if h : (upPts p S).Nonempty then
    let hL := (upPts p S).inf' h (fun x => x 1)
    let L := (upPts p S).filter (fun x => x 1 = hL)
    if hL' : L.Nonempty then
      let mx := L.inf' hL' (fun x => x 0)
      let Mx := L.sup' hL' (fun x => x 0)
      !₂[if |mx - p 0| < |Mx - p 0| ∨ (|mx - p 0| = |Mx - p 0| ∧ b = true) then mx else Mx, hL]
    else p
  else if hl : (linePts p S).Nonempty then
    let dmin := (linePts p S).inf' hl (fun x => |x 0 - p 0|)
    if ((linePts p S).filter (fun x => x 0 < p 0)).Nonempty ∧
        ((linePts p S).filter (fun x => p 0 < x 0)).Nonempty then
      if hd : (downPts p S).Nonempty then
        !₂[p 0, p 1 - (p 1 - (downPts p S).sup' hd (fun x => x 1)) / 2]
      else !₂[p 0, p 1 - dmin / 2]
    else if ((linePts p S).filter (fun x => x 0 < p 0)).Nonempty then
      !₂[p 0 - dmin / 2, p 1 + dmin]
    else !₂[p 0 + dmin / 2, p 1 + dmin]
  else p

/-- The destination the program computes (local tie-break: least local `x`). -/
noncomputable def bdest (p : P) (S : Finset P) : P := bdestB true p S

/-- **The uniform program** (oblivious, no colour): the destination `bdest` of the own point and
the seen points. -/
noncomputable def bhagatProg : PlaneUniformProgram axes_crash_one_axis_opaque where
  c := 1
  init := ()
  initLight := ()
  compute := fun _ v => ((), (), bdest v.own v.seen)

/-- The program as an algorithm of the generated model (the team is the instance's). -/
noncomputable def bhagatAlgo : model_crash_one_axis_opaque.Algo :=
  ⟨bhagatProg, Compose.Parts.uniform_admissible parts_crash_one_axis_opaque
    axes_crash_one_axis_opaque goal_crash_one_axis_opaque rfl bhagatProg⟩

/-- Points of the plane are equal when their coordinates are. -/
theorem bc_ext {a b : P} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem bc_vec0 (x y : ℝ) : (!₂[x, y] : P) 0 = x := by simp

theorem bc_vec1 (x y : ℝ) : (!₂[x, y] : P) 1 = y := by simp

/-- A filter of an image is the image of a filter, when the predicates correspond. -/
theorem bc_filt_img (T : P → P) (B : Finset P) (q q' : P → Prop) [DecidablePred q]
    [DecidablePred q'] (hq : ∀ x ∈ B, q' (T x) ↔ q x) :
    (B.image T).filter q' = (B.filter q).image T := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, (hq x hx).1 hy⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hqx⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, (hq x hx).2 hqx⟩

/-- `inf'` over an image, through a monotone map of the values. -/
theorem bc_inf'_mono (T : P → P) {A B : Finset P} (hAB : A = B.image T) (hA : A.Nonempty)
    (hB : B.Nonempty) (g f : P → ℝ) (m : ℝ → ℝ) (hm : Monotone m)
    (hφ : ∀ x, g (T x) = m (f x)) : A.inf' hA g = m (B.inf' hB f) := by
  subst hAB
  apply le_antisymm
  · obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_inf' hB f
    rw [hfi, ← hφ]
    exact Finset.inf'_le g (Finset.mem_image_of_mem T hi)
  · apply Finset.le_inf'
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [hφ]
    exact hm (Finset.inf'_le f hx)

/-- `inf'` over an image, through an antitone map of the values. -/
theorem bc_inf'_anti (T : P → P) {A B : Finset P} (hAB : A = B.image T) (hA : A.Nonempty)
    (hB : B.Nonempty) (g f : P → ℝ) (m : ℝ → ℝ) (hm : Antitone m)
    (hφ : ∀ x, g (T x) = m (f x)) : A.inf' hA g = m (B.sup' hB f) := by
  subst hAB
  apply le_antisymm
  · obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup' hB f
    rw [hfi, ← hφ]
    exact Finset.inf'_le g (Finset.mem_image_of_mem T hi)
  · apply Finset.le_inf'
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [hφ]
    exact hm (Finset.le_sup' f hx)

/-- `sup'` over an image, through a monotone map of the values. -/
theorem bc_sup'_mono (T : P → P) {A B : Finset P} (hAB : A = B.image T) (hA : A.Nonempty)
    (hB : B.Nonempty) (g f : P → ℝ) (m : ℝ → ℝ) (hm : Monotone m)
    (hφ : ∀ x, g (T x) = m (f x)) : A.sup' hA g = m (B.sup' hB f) := by
  subst hAB
  apply le_antisymm
  · apply Finset.sup'_le
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [hφ]
    exact hm (Finset.le_sup' f hx)
  · obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup' hB f
    rw [hfi, ← hφ]
    exact Finset.le_sup' g (Finset.mem_image_of_mem T hi)

/-- `sup'` over an image, through an antitone map of the values. -/
theorem bc_sup'_anti (T : P → P) {A B : Finset P} (hAB : A = B.image T) (hA : A.Nonempty)
    (hB : B.Nonempty) (g f : P → ℝ) (m : ℝ → ℝ) (hm : Antitone m)
    (hφ : ∀ x, g (T x) = m (f x)) : A.sup' hA g = m (B.inf' hB f) := by
  subst hAB
  apply le_antisymm
  · apply Finset.sup'_le
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [hφ]
    exact hm (Finset.inf'_le f hx)
  · obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_inf' hB f
    rw [hfi, ← hφ]
    exact Finset.le_sup' g (Finset.mem_image_of_mem T hi)

/-- The lowest line of a set, transported by a map that scales heights positively. -/
theorem bc_minline_img (T : P → P) (s c1 : ℝ) (hs : 0 < s) (hT1 : ∀ x, T x 1 = s * (x 1 - c1))
    {U U' : Finset P} (hUU : U' = U.image T) (hU : U.Nonempty) (hU' : U'.Nonempty) :
    U'.filter (fun x => x 1 = U'.inf' hU' (fun x => x 1)) =
      (U.filter (fun x => x 1 = U.inf' hU (fun x => x 1))).image T := by
  have hk : U'.inf' hU' (fun x => x 1) = s * (U.inf' hU (fun x => x 1) - c1) :=
    bc_inf'_mono T hUU hU' hU (fun x => x 1) (fun x => x 1) (fun t => s * (t - c1))
      (fun u v huv => by dsimp only; nlinarith) (fun x => hT1 x)
  rw [hk]
  subst hUU
  apply bc_filt_img
  intro x _
  dsimp only
  rw [hT1]
  constructor
  · intro h
    have := mul_left_cancel₀ hs.ne' h
    linarith
  · intro h
    rw [h]

theorem bc_absE (s e c t q : ℝ) (hs : 0 < s) (he : e = 1 ∨ e = -1) :
    |s * (e * (t - c)) - s * (e * (q - c))| = s * |t - q| := by
  rw [show s * (e * (t - c)) - s * (e * (q - c)) = s * e * (t - q) by ring, abs_mul, abs_mul,
    abs_of_pos hs]
  rcases he with rfl | rfl <;> simp

theorem bc_condpos (s A B : ℝ) (hs : 0 < s) {B1 B2 : Prop} (hB : B1 ↔ B2) :
    (s * A < s * B ∨ (s * A = s * B ∧ B1)) ↔ (A < B ∨ (A = B ∧ B2)) := by
  constructor
  · rintro (h | ⟨h, hb⟩)
    · left; nlinarith
    · right; exact ⟨mul_left_cancel₀ hs.ne' h, hB.1 hb⟩
  · rintro (h | ⟨h, hb⟩)
    · left; nlinarith
    · right; exact ⟨by rw [h], hB.2 hb⟩

theorem bc_dc (s c e X Y : ℝ) (hs : s ≠ 0) (hee : e * e = 1) (h : X = e * (Y - c) * s) :
    c + s⁻¹ * (e * X) = Y := by
  rw [h]
  have h1 : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
  linear_combination (Y - c) * e * e * h1 + (Y - c) * hee

theorem bc_dcy (s c X Y : ℝ) (hs : s ≠ 0) (h : X = (Y - c) * s) : c + s⁻¹ * X = Y := by
  rw [h]
  have h1 : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
  linear_combination (Y - c) * h1

/-- The first coordinate of the corner choice, unreflected frame. -/
theorem bc_xpos (s c0 p0 m M : ℝ) (hs : 0 < s) {B1 B2 : Prop} {i1 : Decidable B1}
    {i2 : Decidable B2} (hB : B1 ↔ B2) :
    c0 + s⁻¹ * (1 * (if |s * (1 * (m - c0)) - s * (1 * (p0 - c0))| <
        |s * (1 * (M - c0)) - s * (1 * (p0 - c0))| ∨
        (|s * (1 * (m - c0)) - s * (1 * (p0 - c0))| =
          |s * (1 * (M - c0)) - s * (1 * (p0 - c0))| ∧ B1)
      then s * (1 * (m - c0)) else s * (1 * (M - c0)))) =
    if |m - p0| < |M - p0| ∨ (|m - p0| = |M - p0| ∧ B2) then m else M := by
  rw [bc_absE s 1 c0 m p0 hs (Or.inl rfl), bc_absE s 1 c0 M p0 hs (Or.inl rfl)]
  have hc := bc_condpos s |m - p0| |M - p0| hs hB
  by_cases h : |m - p0| < |M - p0| ∨ (|m - p0| = |M - p0| ∧ B2)
  · rw [ite_eq_left (hc.2 h), ite_eq_left h]
    exact bc_dc s c0 1 _ _ hs.ne' (by norm_num) (by ring)
  · rw [ite_eq_right (fun h' => h (hc.1 h')), ite_eq_right h]
    exact bc_dc s c0 1 _ _ hs.ne' (by norm_num) (by ring)

/-- The first coordinate of the corner choice, reflected frame (the tie-break flips). -/
theorem bc_xneg (s c0 p0 m M : ℝ) (hs : 0 < s) {B1 B2 : Prop} {i1 : Decidable B1}
    {i2 : Decidable B2} (hB1 : B1) (hB2 : ¬ B2) :
    c0 + s⁻¹ * (-1 * (if |s * (-1 * (M - c0)) - s * (-1 * (p0 - c0))| <
        |s * (-1 * (m - c0)) - s * (-1 * (p0 - c0))| ∨
        (|s * (-1 * (M - c0)) - s * (-1 * (p0 - c0))| =
          |s * (-1 * (m - c0)) - s * (-1 * (p0 - c0))| ∧ B1)
      then s * (-1 * (M - c0)) else s * (-1 * (m - c0)))) =
    if |m - p0| < |M - p0| ∨ (|m - p0| = |M - p0| ∧ B2) then m else M := by
  rw [bc_absE s (-1) c0 M p0 hs (Or.inr rfl), bc_absE s (-1) c0 m p0 hs (Or.inr rfl)]
  by_cases h : |m - p0| < |M - p0|
  · have h1 : ¬ (s * |M - p0| < s * |m - p0| ∨ (s * |M - p0| = s * |m - p0| ∧ B1)) := by
      rintro (h' | ⟨h', -⟩)
      · nlinarith
      · have := mul_left_cancel₀ hs.ne' h'
        linarith
    rw [ite_eq_right h1, ite_eq_left (Or.inl h)]
    exact bc_dc s c0 (-1) _ _ hs.ne' (by norm_num) (by ring)
  · have h1 : s * |M - p0| < s * |m - p0| ∨ (s * |M - p0| = s * |m - p0| ∧ B1) := by
      rcases lt_or_eq_of_le (not_lt.1 h) with h' | h'
      · left; nlinarith
      · right; exact ⟨by rw [h'], hB1⟩
    have h2 : ¬ (|m - p0| < |M - p0| ∨ (|m - p0| = |M - p0| ∧ B2)) := by
      rintro (h' | ⟨-, h'⟩)
      · exact h h'
      · exact hB2 h'
    rw [ite_eq_left h1, ite_eq_right h2]
    exact bc_dc s c0 (-1) _ _ hs.ne' (by norm_num) (by ring)

/-- A point of the own line other than `p` lies strictly left or strictly right of `p`. -/
theorem bc_side (p : P) (S : Finset P) (hl : (linePts p S).Nonempty)
    (hL : ¬ ((linePts p S).filter (fun x => x 0 < p 0)).Nonempty) :
    ((linePts p S).filter (fun x => p 0 < x 0)).Nonempty := by
  obtain ⟨x, hx⟩ := hl
  have hx' := hx
  simp only [linePts, Finset.mem_filter] at hx'
  have h0 : x 0 ≠ p 0 := fun h => hx'.2.2 (bc_ext h hx'.2.1)
  rcases lt_or_gt_of_ne h0 with h | h
  · exact absurd (Finset.filter_nonempty_iff.2 ⟨x, hx, h⟩) hL
  · exact Finset.filter_nonempty_iff.2 ⟨x, hx, h⟩

/-- **The transport of the destination** by a map of the one-axis form (heights scaled by
`s > 0`, abscissae scaled by `s` and possibly reflected, `e = ± 1`), with its inverse `G`. -/
theorem bc_transport (T G : P → P) (s e c0 c1 : ℝ) (hs : 0 < s) (he : e = 1 ∨ e = -1)
    (hT0 : ∀ x, T x 0 = s * (e * (x 0 - c0))) (hT1 : ∀ x, T x 1 = s * (x 1 - c1))
    (hG0 : ∀ u, G u 0 = c0 + s⁻¹ * (e * u 0)) (hG1 : ∀ u, G u 1 = c1 + s⁻¹ * u 1)
    (p : P) (S : Finset P) :
    G (bdestB true (T p) (S.image T)) = bdestB (decide (e = 1)) p S := by
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  have hinj : ∀ x y, T x = T y → x = y := by
    intro x y h
    have h0 : T x 0 = T y 0 := by rw [h]
    have h1 : T x 1 = T y 1 := by rw [h]
    rw [hT0, hT0] at h0
    rw [hT1, hT1] at h1
    have h0' := mul_left_cancel₀ he0 (mul_left_cancel₀ hs.ne' h0)
    have h1' := mul_left_cancel₀ hs.ne' h1
    exact bc_ext (by linarith) (by linarith)
  have hGT : G (T p) = p := by
    apply bc_ext
    · rw [hG0, hT0]; exact bc_dc s c0 e _ _ hs.ne' hee (by ring)
    · rw [hG1, hT1]; exact bc_dcy s c1 _ _ hs.ne' (by ring)
  have hup : upPts (T p) (S.image T) = (upPts p S).image T := by
    unfold upPts
    apply bc_filt_img
    intro x _
    show T p 1 < T x 1 ↔ p 1 < x 1
    rw [hT1, hT1]
    constructor <;> intro h <;> nlinarith
  have hdown : downPts (T p) (S.image T) = (downPts p S).image T := by
    unfold downPts
    apply bc_filt_img
    intro x _
    show T x 1 < T p 1 ↔ x 1 < p 1
    rw [hT1, hT1]
    constructor <;> intro h <;> nlinarith
  have hline : linePts (T p) (S.image T) = (linePts p S).image T := by
    unfold linePts
    apply bc_filt_img
    intro x _
    show T x 1 = T p 1 ∧ T x ≠ T p ↔ x 1 = p 1 ∧ x ≠ p
    rw [hT1, hT1]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by have := mul_left_cancel₀ hs.ne' h1; linarith, fun h => h2 (by rw [h])⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1], fun h => h2 (hinj _ _ h)⟩
  unfold bdestB
  by_cases hU : (upPts p S).Nonempty
  · -- some seen point is strictly North: the corner of the next line
    have hU' : (upPts (T p) (S.image T)).Nonempty := by rw [hup]; exact hU.image T
    rw [dite_eq_left hU', dite_eq_left hU]
    dsimp only
    have hLn : ((upPts p S).filter
        (fun x => x 1 = (upPts p S).inf' hU (fun x => x 1))).Nonempty := by
      obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_inf' hU (fun x => x 1)
      exact Finset.filter_nonempty_iff.2 ⟨i, hi, hfi.symm⟩
    have hLn' : ((upPts (T p) (S.image T)).filter
        (fun x => x 1 = (upPts (T p) (S.image T)).inf' hU' (fun x => x 1))).Nonempty := by
      obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_inf' hU' (fun x => x 1)
      exact Finset.filter_nonempty_iff.2 ⟨i, hi, hfi.symm⟩
    rw [dite_eq_left hLn', dite_eq_left hLn]
    have hLL := bc_minline_img T s c1 hs hT1 hup hU hU'
    have hk : (upPts (T p) (S.image T)).inf' hU' (fun x => x 1) =
        s * ((upPts p S).inf' hU (fun x => x 1) - c1) :=
      bc_inf'_mono T hup hU' hU (fun x => x 1) (fun x => x 1) (fun t => s * (t - c1))
        (fun u v huv => by dsimp only; nlinarith) (fun x => hT1 x)
    rcases he with rfl | rfl
    · rw [bc_inf'_mono T hLL hLn' hLn (fun x => x 0) (fun x => x 0)
          (fun t => s * (1 * (t - c0))) (fun u v huv => by dsimp only; nlinarith)
          (fun x => hT0 x),
        bc_sup'_mono T hLL hLn' hLn (fun x => x 0) (fun x => x 0)
          (fun t => s * (1 * (t - c0))) (fun u v huv => by dsimp only; nlinarith)
          (fun x => hT0 x), hk, hT0 p]
      dsimp only
      apply bc_ext
      · rw [hG0, bc_vec0, bc_vec0]
        exact bc_xpos s c0 (p 0) _ _ hs (by simp)
      · rw [hG1, bc_vec1, bc_vec1]
        exact bc_dcy s c1 _ _ hs.ne' (by ring)
    · rw [bc_inf'_anti T hLL hLn' hLn (fun x => x 0) (fun x => x 0)
          (fun t => s * (-1 * (t - c0))) (fun u v huv => by dsimp only; nlinarith)
          (fun x => hT0 x),
        bc_sup'_anti T hLL hLn' hLn (fun x => x 0) (fun x => x 0)
          (fun t => s * (-1 * (t - c0))) (fun u v huv => by dsimp only; nlinarith)
          (fun x => hT0 x), hk, hT0 p]
      dsimp only
      apply bc_ext
      · rw [hG0, bc_vec0, bc_vec0]
        exact bc_xneg s c0 (p 0) _ _ hs (by trivial) (by norm_num)
      · rw [hG1, bc_vec1, bc_vec1]
        exact bc_dcy s c1 _ _ hs.ne' (by ring)
  · -- nothing strictly North
    have hU' : ¬ (upPts (T p) (S.image T)).Nonempty := by
      rw [hup, Finset.image_nonempty]; exact hU
    rw [dite_eq_right hU', dite_eq_right hU]
    by_cases hl : (linePts p S).Nonempty
    · have hl' : (linePts (T p) (S.image T)).Nonempty := by rw [hline]; exact hl.image T
      rw [dite_eq_left hl', dite_eq_left hl]
      dsimp only
      have hd : (linePts (T p) (S.image T)).inf' hl' (fun x => |x 0 - T p 0|) =
          s * (linePts p S).inf' hl (fun x => |x 0 - p 0|) :=
        bc_inf'_mono T hline hl' hl (fun x => |x 0 - T p 0|) (fun x => |x 0 - p 0|)
          (fun t => s * t) (fun u v huv => by dsimp only; nlinarith)
          (fun x => by dsimp only; rw [hT0, hT0, bc_absE s e c0 _ _ hs he])
      rw [hd, hline]
      rcases he with rfl | rfl
      · rw [bc_filt_img T (linePts p S) (fun x => x 0 < p 0) (fun x => x 0 < T p 0)
            (fun x _ => by dsimp only; rw [hT0, hT0]; constructor <;> intro h <;> nlinarith),
          bc_filt_img T (linePts p S) (fun x => p 0 < x 0) (fun x => T p 0 < x 0)
            (fun x _ => by dsimp only; rw [hT0, hT0]; constructor <;> intro h <;> nlinarith)]
        simp only [Finset.image_nonempty]
        by_cases hLR : ((linePts p S).filter (fun x => x 0 < p 0)).Nonempty ∧
            ((linePts p S).filter (fun x => p 0 < x 0)).Nonempty
        · rw [ite_eq_left hLR, ite_eq_left hLR]
          by_cases hD : (downPts p S).Nonempty
          · have hD' : (downPts (T p) (S.image T)).Nonempty := by
              rw [hdown]; exact hD.image T
            rw [dite_eq_left hD', dite_eq_left hD,
              bc_sup'_mono T hdown hD' hD (fun x => x 1) (fun x => x 1) (fun t => s * (t - c1))
                (fun u v huv => by dsimp only; nlinarith) (fun x => hT1 x)]
            dsimp only
            apply bc_ext
            · rw [hG0, bc_vec0, bc_vec0, hT0]
              exact bc_dc s c0 1 _ _ hs.ne' (by norm_num) (by ring)
            · rw [hG1, bc_vec1, bc_vec1, hT1]
              exact bc_dcy s c1 _ _ hs.ne' (by ring)
          · have hD' : ¬ (downPts (T p) (S.image T)).Nonempty := by
              rw [hdown, Finset.image_nonempty]; exact hD
            rw [dite_eq_right hD', dite_eq_right hD]
            apply bc_ext
            · rw [hG0, bc_vec0, bc_vec0, hT0]
              exact bc_dc s c0 1 _ _ hs.ne' (by norm_num) (by ring)
            · rw [hG1, bc_vec1, bc_vec1, hT1]
              exact bc_dcy s c1 _ _ hs.ne' (by ring)
        · rw [ite_eq_right hLR, ite_eq_right hLR]
          by_cases hLf : ((linePts p S).filter (fun x => x 0 < p 0)).Nonempty
          · rw [ite_eq_left hLf, ite_eq_left hLf]
            apply bc_ext
            · rw [hG0, bc_vec0, bc_vec0, hT0]
              exact bc_dc s c0 1 _ _ hs.ne' (by norm_num) (by ring)
            · rw [hG1, bc_vec1, bc_vec1, hT1]
              exact bc_dcy s c1 _ _ hs.ne' (by ring)
          · rw [ite_eq_right hLf, ite_eq_right hLf]
            apply bc_ext
            · rw [hG0, bc_vec0, bc_vec0, hT0]
              exact bc_dc s c0 1 _ _ hs.ne' (by norm_num) (by ring)
            · rw [hG1, bc_vec1, bc_vec1, hT1]
              exact bc_dcy s c1 _ _ hs.ne' (by ring)
      · rw [bc_filt_img T (linePts p S) (fun x => p 0 < x 0) (fun x => x 0 < T p 0)
            (fun x _ => by dsimp only; rw [hT0, hT0]; constructor <;> intro h <;> nlinarith),
          bc_filt_img T (linePts p S) (fun x => x 0 < p 0) (fun x => T p 0 < x 0)
            (fun x _ => by dsimp only; rw [hT0, hT0]; constructor <;> intro h <;> nlinarith)]
        simp only [Finset.image_nonempty]
        by_cases hLR : ((linePts p S).filter (fun x => x 0 < p 0)).Nonempty ∧
            ((linePts p S).filter (fun x => p 0 < x 0)).Nonempty
        · rw [ite_eq_left hLR.symm, ite_eq_left hLR]
          by_cases hD : (downPts p S).Nonempty
          · have hD' : (downPts (T p) (S.image T)).Nonempty := by
              rw [hdown]; exact hD.image T
            rw [dite_eq_left hD', dite_eq_left hD,
              bc_sup'_mono T hdown hD' hD (fun x => x 1) (fun x => x 1) (fun t => s * (t - c1))
                (fun u v huv => by dsimp only; nlinarith) (fun x => hT1 x)]
            dsimp only
            apply bc_ext
            · rw [hG0, bc_vec0, bc_vec0, hT0]
              exact bc_dc s c0 (-1) _ _ hs.ne' (by norm_num) (by ring)
            · rw [hG1, bc_vec1, bc_vec1, hT1]
              exact bc_dcy s c1 _ _ hs.ne' (by ring)
          · have hD' : ¬ (downPts (T p) (S.image T)).Nonempty := by
              rw [hdown, Finset.image_nonempty]; exact hD
            rw [dite_eq_right hD', dite_eq_right hD]
            apply bc_ext
            · rw [hG0, bc_vec0, bc_vec0, hT0]
              exact bc_dc s c0 (-1) _ _ hs.ne' (by norm_num) (by ring)
            · rw [hG1, bc_vec1, bc_vec1, hT1]
              exact bc_dcy s c1 _ _ hs.ne' (by ring)
        · rw [ite_eq_right (fun h => hLR h.symm), ite_eq_right hLR]
          by_cases hLf : ((linePts p S).filter (fun x => x 0 < p 0)).Nonempty
          · have hRf : ¬ ((linePts p S).filter (fun x => p 0 < x 0)).Nonempty :=
              fun h => hLR ⟨hLf, h⟩
            rw [ite_eq_right hRf, ite_eq_left hLf]
            apply bc_ext
            · rw [hG0, bc_vec0, bc_vec0, hT0]
              exact bc_dc s c0 (-1) _ _ hs.ne' (by norm_num) (by ring)
            · rw [hG1, bc_vec1, bc_vec1, hT1]
              exact bc_dcy s c1 _ _ hs.ne' (by ring)
          · rw [ite_eq_left (bc_side p S hl hLf), ite_eq_right hLf]
            apply bc_ext
            · rw [hG0, bc_vec0, bc_vec0, hT0]
              exact bc_dc s c0 (-1) _ _ hs.ne' (by norm_num) (by ring)
            · rw [hG1, bc_vec1, bc_vec1, hT1]
              exact bc_dcy s c1 _ _ hs.ne' (by ring)
    · have hl' : ¬ (linePts (T p) (S.image T)).Nonempty := by
        rw [hline, Finset.image_nonempty]; exact hl
      rw [dite_eq_right hl', dite_eq_right hl]
      exact hGT

/-- The frame algebra of the one-axis agreement (as in `OneAxisCrashTwo.lean`). -/
theorem bc_R10 (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) : F.R 1 0 = 0 := by
  have e01 := congrFun (congrFun F.orthogonal 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h11] at e01
  exact e01

theorem bc_R00 (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) :
    F.R 0 0 = 1 ∨ F.R 0 0 = -1 := by
  have e00 := congrFun (congrFun F.orthogonal 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, bc_R10 F h01 h11] at e00
  have hsq : F.R 0 0 ^ 2 = 1 := by nlinarith [e00]
  have h : (F.R 0 0 - 1) * (F.R 0 0 + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.1 h with h | h
  · left; linarith
  · right; linarith

theorem bc_toLocal_x (F : Frame) (h01 : F.R 0 1 = 0) (x : P) :
    F.toLocal x 0 = F.scale * (F.R 0 0 * (x 0 - F.origin 0)) := by
  simp [Frame.toLocal, h01]

theorem bc_toLocal_y (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) (x : P) :
    F.toLocal x 1 = F.scale * (x 1 - F.origin 1) := by
  simp [Frame.toLocal, h11, bc_R10 F h01 h11]

theorem bc_toGlobal_x (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) (u : P) :
    F.toGlobal u 0 = F.origin 0 + F.scale⁻¹ * (F.R 0 0 * u 0) := by
  simp [Frame.toGlobal, Matrix.transpose_apply, bc_R10 F h01 h11]

theorem bc_toGlobal_y (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) (u : P) :
    F.toGlobal u 1 = F.origin 1 + F.scale⁻¹ * u 1 := by
  simp [Frame.toGlobal, Matrix.transpose_apply, h01, h11]

/-- **Frame invariance**: in a frame of the one-axis agreement, the destination computed in
local coordinates is, in global coordinates, the destination with one of the two tie-breaks. -/
theorem toGlobal_bdest (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) (p : P)
    (S : Finset P) :
    ∃ b : Bool, F.toGlobal (bdest (F.toLocal p) (S.image F.toLocal)) = bdestB b p S := by
  exact ⟨decide (F.R 0 0 = 1), bc_transport F.toLocal F.toGlobal F.scale (F.R 0 0) (F.origin 0)
    (F.origin 1) F.scale_pos (bc_R00 F h01 h11) (bc_toLocal_x F h01) (bc_toLocal_y F h01 h11)
    (bc_toGlobal_x F h01 h11) (bc_toGlobal_y F h01 h11) p S⟩

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram
