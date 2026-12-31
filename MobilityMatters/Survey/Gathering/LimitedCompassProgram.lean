module

public import MobilityMatters.Survey.Gathering.Models.LimitedCompass
public import MobilityMatters.Assemble.Plane.ComposeAdmissible

@[expose] public section

/-!
# The gathering algorithm of [Flocchini2005Limited] §3 (pp.154-156) over `model_limited_compass`

Hub task #914 split, piece A: the program and its frame invariance.  Visibility radius `V = 1`
(the model's `.limited 1`); compass frames with the known unit (`unit := .known`) are
translations (`R = 1`, `scale = 1`).  Regions of the circle of visibility `C_t(r)` (radius 1,
boundary included, the own point excluded): `L` (`leftPts`), `R` (`rightPts`), `S` below on the
own axis (`belowPts`), `S'` above on the own axis (`abovePts`).
`Extreme := |L| = 0 ∧ |S'| = 0`; not Extreme: stay; `(|R|,|S|) = (0,0)` stay; `(0,≠0)` vertical
move to the nearest robot below; `(≠0,0)` horizontal move to `H = (φ, p₁)`, `φ` the axis of the
robot of `R` nearest in horizontal projection; `(≠0,≠0)` `Diagonal_Movement` (p.156):
`A = p - (0,1)`, `B` the upper intersection of `C_t(r)` with `Φ` (relative `(d, √(1-d²))`,
`d = φ - p₀`), rotated to elevation 30° when `β < 60°` (`d > √3/2`, `Rotate`); `H = A + B - p`
(Lemma 4.2: `◇(A,r,B,H)` is a parallelogram), i.e. `H = p + (e, √(1-e²) - 1)`, `e = min d (√3/2)`.
-/

namespace MobilityMatters.Survey.Gathering.LimitedCompassProgram

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.Models

/-- The seen points within the visibility radius `V = 1` of `p` (the circle of visibility). -/
noncomputable def nearPts (p : P) (S : Finset P) : Finset P := S.filter (fun x => dist x p ≤ 1)

/-- `L_r`: the points of the circle of visibility strictly left of `p`. -/
noncomputable def leftPts (p : P) (S : Finset P) : Finset P :=
  (nearPts p S).filter (fun x => x 0 < p 0)

/-- `R_r`: the points of the circle of visibility strictly right of `p`. -/
noncomputable def rightPts (p : P) (S : Finset P) : Finset P :=
  (nearPts p S).filter (fun x => p 0 < x 0)

/-- `S`: the points of the circle of visibility on the vertical axis of `p`, strictly below. -/
noncomputable def belowPts (p : P) (S : Finset P) : Finset P :=
  (nearPts p S).filter (fun x => x 0 = p 0 ∧ x 1 < p 1)

/-- `S'`: the points of the circle of visibility on the vertical axis of `p`, strictly above. -/
noncomputable def abovePts (p : P) (S : Finset P) : Finset P :=
  (nearPts p S).filter (fun x => x 0 = p 0 ∧ p 1 < x 1)

open Classical in
/-- **The destination** of the gathering algorithm of [Flocchini2005Limited] §3 (V = 1). -/
noncomputable def flDest (p : P) (S : Finset P) : P :=
  if (leftPts p S).Nonempty ∨ (abovePts p S).Nonempty then p
  else if hR : (rightPts p S).Nonempty then
    if (belowPts p S).Nonempty then
      !₂[p 0 + min ((rightPts p S).inf' hR (fun x => x 0) - p 0) (Real.sqrt 3 / 2),
        p 1 + Real.sqrt (1 - (min ((rightPts p S).inf' hR (fun x => x 0) - p 0)
          (Real.sqrt 3 / 2)) ^ 2) - 1]
    else !₂[(rightPts p S).inf' hR (fun x => x 0), p 1]
  else if hS : (belowPts p S).Nonempty then !₂[p 0, (belowPts p S).sup' hS (fun x => x 1)]
  else p

noncomputable def flProg : PlaneUniformProgram axes_limited_compass where
  c := 1
  init := ()
  initLight := ()
  compute := fun _ v => ((), (), flDest v.own v.seen)

noncomputable def flAlgo : model_limited_compass.Algo :=
  ⟨flProg, Compose.Parts.uniform_admissible parts_limited_compass
    axes_limited_compass goal_limited_compass rfl flProg⟩

private theorem fl_coords_ext {x y : P} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) :
    x = y := by
  have h : x.ofLp = y.ofLp := by
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
  simpa using congrArg (WithLp.toLp 2) h

private theorem fl_filter_image {f : P → P} {s : Finset P} {A B : P → Prop}
    [DecidablePred A] [DecidablePred B] (h : ∀ x, A (f x) ↔ B x) :
    (s.image f).filter A = (s.filter B).image f := by
  apply Finset.ext
  intro y
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hA⟩
    exact ⟨x, ⟨hx, (h x).mp hA⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hB⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, (h x).mpr hB⟩

private theorem fl_image_nonempty {f : P → P} {s : Finset P} :
    (s.image f).Nonempty ↔ s.Nonempty := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hy
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨f x, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩

private theorem fl_inf_image_sub (f : P → P) {s t : Finset P} (hst : t = s.image f)
    (hs : s.Nonempty) (ht : t.Nonempty) (i : Fin 2) (a : ℝ)
    (hf : ∀ x, (f x) i = x i - a) :
    t.inf' ht (fun x => x i) = s.inf' hs (fun x => x i) - a := by
  subst t
  apply le_antisymm
  · rw [le_sub_iff_add_le]
    apply Finset.le_inf'
    intro x hx
    have hy : f x ∈ s.image f := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have h : (s.image f).inf' ht (fun y => y i) ≤ (f x) i := by
      apply Finset.inf'_le <;> assumption
    rw [hf x] at h
    exact le_sub_iff_add_le.mp h
  · apply Finset.le_inf'
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have h : s.inf' hs (fun z => z i) ≤ x i := by
      apply Finset.inf'_le <;> assumption
    rw [hf x]
    exact sub_le_sub_right h a

private theorem fl_sup_image_sub (f : P → P) {s t : Finset P} (hst : t = s.image f)
    (hs : s.Nonempty) (ht : t.Nonempty) (i : Fin 2) (a : ℝ)
    (hf : ∀ x, (f x) i = x i - a) :
    t.sup' ht (fun x => x i) = s.sup' hs (fun x => x i) - a := by
  subst t
  apply le_antisymm
  · apply Finset.sup'_le
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have h : x i ≤ s.sup' hs (fun z => z i) :=
      Finset.le_sup' (fun z : P => z i) hx
    rw [hf x]
    exact sub_le_sub_right h a
  · rw [sub_le_iff_le_add]
    apply Finset.sup'_le
    intro x hx
    have hy : f x ∈ s.image f := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have h : (f x) i ≤ (s.image f).sup' ht (fun y => y i) :=
      Finset.le_sup' (fun y : P => y i) hy
    rw [hf x] at h
    exact sub_le_iff_le_add.mp h

theorem toGlobal_flDest (F : Frame) (hR : F.R = 1) (hs : F.scale = 1) (p : P) (S : Finset P) :
    F.toGlobal (flDest (F.toLocal p) (S.image F.toLocal)) = flDest p S := by
  obtain ⟨o, hlocal⟩ : ∃ o : P, ∀ x : P, F.toLocal x = x - o := by
    refine ⟨-(F.toLocal 0), fun x => ?_⟩
    have hc (i : Fin 2) :
        (F.toLocal x).ofLp i = x.ofLp i - (-(F.toLocal 0).ofLp i) := by
      simp [Frame.toLocal, hR, hs, Matrix.one_mulVec, WithLp.ofLp_sub, Pi.sub_apply]
    exact fl_coords_ext (hc 0) (hc 1)
  have hback (x : P) : F.toGlobal (F.toLocal x) = x := by
    first
    | simpa
    | have hc (i : Fin 2) :
          (F.toGlobal (F.toLocal x)).ofLp i = x.ofLp i := by
        simp [Frame.toGlobal, Frame.toLocal, hR, hs, Matrix.one_mulVec,
          WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply] <;> ring
      exact fl_coords_ext (hc 0) (hc 1)
    | exact?
  have hcoord (x : P) (i : Fin 2) : (F.toLocal x) i = x i - o i := by
    change (F.toLocal x).ofLp i = x.ofLp i - o.ofLp i
    rw [hlocal, WithLp.ofLp_sub, Pi.sub_apply]
  have hdist (x : P) : dist (F.toLocal x) (F.toLocal p) = dist x p := by
    simp only [hlocal, dist_eq_norm]
    rw [show (x - o) - (p - o) = x - p by abel]
  have hnear : nearPts (F.toLocal p) (S.image F.toLocal) =
      (nearPts p S).image F.toLocal := by
    unfold nearPts
    apply fl_filter_image
    intro x
    rw [hdist x]
  have hleft : leftPts (F.toLocal p) (S.image F.toLocal) =
      (leftPts p S).image F.toLocal := by
    unfold leftPts
    rw [hnear]
    apply fl_filter_image
    intro x
    simp only [hcoord]
    constructor <;> intro h <;> linarith
  have hright : rightPts (F.toLocal p) (S.image F.toLocal) =
      (rightPts p S).image F.toLocal := by
    unfold rightPts
    rw [hnear]
    apply fl_filter_image
    intro x
    simp only [hcoord]
    constructor <;> intro h <;> linarith
  have hbelow : belowPts (F.toLocal p) (S.image F.toLocal) =
      (belowPts p S).image F.toLocal := by
    unfold belowPts
    rw [hnear]
    apply fl_filter_image
    intro x
    simp only [hcoord]
    constructor <;> rintro ⟨he, hl⟩ <;> constructor <;> linarith
  have habove : abovePts (F.toLocal p) (S.image F.toLocal) =
      (abovePts p S).image F.toLocal := by
    unfold abovePts
    rw [hnear]
    apply fl_filter_image
    intro x
    simp only [hcoord]
    constructor <;> rintro ⟨he, hl⟩ <;> constructor <;> linarith
  have hstop :
      ((leftPts (F.toLocal p) (S.image F.toLocal)).Nonempty ∨
        (abovePts (F.toLocal p) (S.image F.toLocal)).Nonempty) ↔
      ((leftPts p S).Nonempty ∨ (abovePts p S).Nonempty) := by
    rw [hleft, habove]
    exact or_congr fl_image_nonempty fl_image_nonempty
  have hright_ne : (rightPts (F.toLocal p) (S.image F.toLocal)).Nonempty ↔
      (rightPts p S).Nonempty := by
    rw [hright]
    exact fl_image_nonempty
  have hbelow_ne : (belowPts (F.toLocal p) (S.image F.toLocal)).Nonempty ↔
      (belowPts p S).Nonempty := by
    rw [hbelow]
    exact fl_image_nonempty
  suffices h : flDest (F.toLocal p) (S.image F.toLocal) = F.toLocal (flDest p S) by
    rw [h, hback]
  simp only [flDest]
  by_cases he : (leftPts p S).Nonempty ∨ (abovePts p S).Nonempty
  · rw [if_pos (hstop.mpr he), if_pos he]
  rw [if_neg (fun h => he (hstop.mp h)), if_neg he]
  by_cases hr : (rightPts p S).Nonempty
  · have hr' := hright_ne.mpr hr
    have hmin := fl_inf_image_sub F.toLocal hright hr hr' 0 (o 0) (fun x => hcoord x 0)
    rw [dif_pos hr', dif_pos hr, hmin]
    by_cases hb : (belowPts p S).Nonempty
    · have hgap :
          (rightPts p S).inf' hr (fun x => x 0) - o 0 - (F.toLocal p) 0 =
            (rightPts p S).inf' hr (fun x => x 0) - p 0 := by
        rw [hcoord]
        ring
      rw [if_pos (hbelow_ne.mpr hb), if_pos hb, hgap]
      apply fl_coords_ext <;> simp [hcoord] <;> ring
    · rw [if_neg (fun h => hb (hbelow_ne.mp h)), if_neg hb]
      apply fl_coords_ext <;> simp [hcoord]
  · rw [dif_neg (fun h => hr (hright_ne.mp h)), dif_neg hr]
    by_cases hb : (belowPts p S).Nonempty
    · have hb' := hbelow_ne.mpr hb
      have hmax := fl_sup_image_sub F.toLocal hbelow hb hb' 1 (o 1) (fun x => hcoord x 1)
      rw [dif_pos hb', dif_pos hb, hmax]
      apply fl_coords_ext <;> simp [hcoord]
    · rw [dif_neg (fun h => hb (hbelow_ne.mp h)), dif_neg hb]

end MobilityMatters.Survey.Gathering.LimitedCompassProgram
