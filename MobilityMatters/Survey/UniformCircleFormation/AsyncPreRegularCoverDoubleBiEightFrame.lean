module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicCrit
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDoubleBiEightCore

@[expose] public section

/-!
# Uniform circle formation in ASYNC: equivariance of the n = 8 Double-biangular selection

Source: [Flocchini2017Uniform] (arXiv version), §2 (robots compute in local frames: the critical
points must commute with similarities), Lemma 5.2.21 pp. 48-49. Subtask of #1282 (#1127, #1109).

| Source | Lean name | Status |
| --- | --- | --- |
| frame invariance of `d8_sel` | `d8_sel_frame` | PROVED |

Helpers: `d8f_seg` (trajectory completions commute with frames, as `dbc_sc_frame`), `d8f_end`,
`d8f_sdiff`, `d8f_min_mul`, `d8f_map_inj`, `d8f_lead`, `d8f_lead_iff` (the lead scales by
`F.scale`), `d8f_flat`, `d8f_marked` (every marked edge of the image polygon is the image of a
marked edge; frames may reflect), `d8f_nc_mp`, `d8f_nc`, `d8f_selOf`.
Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-! ## Trajectory completions -/

/-- Forward half of the frame equivariance of the trajectory completions: the image under a
similarity frame `F` of a completion `T ∈ d8_seg S M dir` is a completion of the image
configuration, `T.image F.toLocal ∈ d8_seg (S.image F.toLocal) (M.image F.toLocal) dir`.
The proof carries the map fixing everything outside `M` and the segment condition through
`frame_segment`, and reads the foot of the image support with `foot_frame`/`antiFoot_frame`
(hence the hypothesis `S.Nonempty`). -/
theorem d8f_seg_mp (F : Frame) {S M T : Finset P} {dir : Bool} (hS : S.Nonempty)
    (hT : T ∈ d8_seg S M dir) :
    T.image F.toLocal ∈ d8_seg (S.image F.toLocal) (M.image F.toLocal) dir := by
  simp only [d8_seg, Set.mem_ofPred_eq] at hT ⊢
  obtain ⟨hpre, g, hinj, rfl, hoff, hon⟩ := hT
  refine ⟨(isPreRegular_frame F _).2 hpre, fun y => F.toLocal (g (F.toGlobal y)), ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    simp only [Frame.toGlobal_toLocal] at hab
    rw [hinj (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) (frame_injective F hab)]
  · rw [Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro x _
    simp only [Function.comp_apply, Frame.toGlobal_toLocal]
  · intro y hy hyM
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have hxM : x ∉ M := fun h => hyM (Finset.mem_image_of_mem _ h)
    simp only [Frame.toGlobal_toLocal, hoff x hx hxM]
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have h := hon x hx
    have e : (if dir then foot (S.image F.toLocal) (F.toLocal x)
        else antiFoot (S.image F.toLocal) (F.toLocal x)) =
        F.toLocal (if dir then foot S x else antiFoot S x) := by
      cases dir
      · simp only [Bool.false_eq_true, ↓reduceIte, antiFoot_frame F hS]
      · simp only [↓reduceIte, foot_frame F hS]
    simp only [Frame.toGlobal_toLocal]
    rw [e, frame_segment]
    exact Set.mem_image_of_mem _ h

/-- Frame equivariance of the completion set `d8_seg`: the completions of the image configuration
are exactly the images of the completions of `S`,
`d8_seg (S.image F.toLocal) (M.image F.toLocal) dir = (fun T => T.image F.toLocal) '' d8_seg S M dir`.
The forward inclusion is `d8f_seg_mp`; the reverse applies it to `invFrame F`. -/
theorem d8f_seg (F : Frame) {S : Finset P} (hS : S.Nonempty) (M : Finset P) (dir : Bool) :
    d8_seg (S.image F.toLocal) (M.image F.toLocal) dir =
      (fun T => T.image F.toLocal) '' d8_seg S M dir := by
  ext T'
  constructor
  · intro h
    have h2 := d8f_seg_mp (invFrame F) (hS.image F.toLocal) h
    rw [image_invFrame, image_invFrame] at h2
    refine ⟨_, h2, ?_⟩
    show (T'.image (invFrame F).toLocal).image F.toLocal = T'
    rw [Finset.image_image, show F.toLocal ∘ (invFrame F).toLocal = id from
      funext (toLocal_invFrame F), Finset.image_id]
  · rintro ⟨T, hT, rfl⟩
    exact d8f_seg_mp F hS hT

/-! ## Lead and flatness -/

/-- The endpoint `d8_end` (the foot of `S` from `x` when `dir`, the anti-foot otherwise) is
frame-equivariant: `d8_end (S.image F.toLocal) dir (F.toLocal x) = F.toLocal (d8_end S dir x)`
for a nonempty support `S`. The lead `d8_lead` and flatness `d8_flat` below are distances to
this endpoint, so this lemma is what lets those conditions be transported through frames. -/
theorem d8f_end (F : Frame) {S : Finset P} (hS : S.Nonempty) (dir : Bool) (x : P) :
    d8_end (S.image F.toLocal) dir (F.toLocal x) = F.toLocal (d8_end S dir x) := by
  cases dir
  · simp only [d8_end, Bool.false_eq_true, ↓reduceIte, antiFoot_frame F hS]
  · simp only [d8_end, ↓reduceIte, foot_frame F hS]

/-- The image under the (injective) frame map commutes with set difference:
`A.image F.toLocal \ B.image F.toLocal = (A \ B).image F.toLocal`. Applied with `A = T` and
`B = S \ M` it keeps the set `T \ (S \ M)` whose distances to `d8_end` define the lead
`d8_lead` and flatness `d8_flat` (used by `d8f_lead` and `d8f_flat`). -/
theorem d8f_sdiff (F : Frame) (A B : Finset P) :
    A.image F.toLocal \ B.image F.toLocal = (A \ B).image F.toLocal := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hn⟩
    exact ⟨x, ⟨hx, fun hb => hn ⟨x, hb, rfl⟩⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hnb⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro ⟨z, hz, hzx⟩
    apply hnb
    rw [← frame_injective F hzx]
    exact hz

theorem d8f_min_mul {c : ℝ} (hc : 0 < c) (X : Finset ℝ) :
    (X.image (fun r => c * r)).min = X.min.map (fun r => c * r) := by
  refine Finset.induction_on X (by simp) ?_
  intro a X _ ih
  rw [Finset.image_insert, Finset.min_insert, Finset.min_insert, ih]
  generalize X.min = m
  induction m using WithTop.recTopCoe
  · simp
  · simp only [WithTop.map_coe, ← WithTop.coe_min, mul_min_of_nonneg _ _ hc.le]

theorem d8f_map_inj {c : ℝ} (hc : 0 < c) (x y : WithTop ℝ) :
    x.map (fun r => c * r) = y.map (fun r => c * r) ↔ x = y := by
  induction x using WithTop.recTopCoe <;> induction y using WithTop.recTopCoe <;>
    simp only [WithTop.map_top, WithTop.map_coe, WithTop.coe_inj, WithTop.top_ne_coe,
      WithTop.coe_ne_top, mul_right_inj' hc.ne']

theorem d8f_lead (F : Frame) {S M T : Finset P} (hS : S.Nonempty) (dir : Bool) :
    d8_lead (S.image F.toLocal) (M.image F.toLocal) dir (T.image F.toLocal) =
      (d8_lead S M dir T).map (fun r => F.scale * r) := by
  unfold d8_lead
  rw [d8f_sdiff, d8f_sdiff, Finset.image_image, ← d8f_min_mul F.scale_pos, Finset.image_image]
  congr 1
  apply Finset.image_congr
  intro y _
  simp only [Function.comp_apply, d8f_end F hS, frame_dist]

theorem d8f_lead_iff (F : Frame) {S M T : Finset P} (hS : S.Nonempty) (dir : Bool) :
    d8_lead (S.image F.toLocal) (M.image F.toLocal) dir (T.image F.toLocal) =
        d8_lead (S.image F.toLocal) (M.image F.toLocal) dir (S.image F.toLocal) ↔
      d8_lead S M dir T = d8_lead S M dir S := by
  rw [d8f_lead F hS, d8f_lead F hS, d8f_map_inj F.scale_pos]

theorem d8f_flat (F : Frame) {S M T : Finset P} (hS : S.Nonempty) (dir : Bool) :
    d8_flat (S.image F.toLocal) (M.image F.toLocal) dir (T.image F.toLocal) ↔
      d8_flat S M dir T := by
  unfold d8_flat
  rw [d8f_sdiff, d8f_sdiff]
  simp only [Finset.forall_mem_image, d8f_end F hS, frame_dist, mul_right_inj' F.scale_pos.ne']

/-! ## Non-companion completions -/

/-- `marked_frame` with the edge map read backwards: every marked edge of the image polygon is the
image of a marked edge of the original one. -/
theorem d8f_marked (F : Frame) {S : Finset P} {o : P} {ρ φ : ℝ} {p : ℕ}
    (h : IsMarkedSupporting S o ρ φ p) (hn : S.card ≠ 0) :
    ∃ φ' p', IsMarkedSupporting (S.image F.toLocal) (F.toLocal o) (F.scale * ρ) φ' p' ∧
      ∀ j', ∃ j, EdgeEnds F S.card o ρ φ φ' (2 * j + p) (2 * j' + p') := by
  obtain ⟨α, hc, hs⟩ := frame_angle_exists F
  have hinj := frame_injective F
  have hcard : (S.image F.toLocal).card = S.card := Finset.card_image_of_injective _ hinj
  obtain ⟨hρ, ⟨r, hr⟩, hE⟩ := h
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hn (by simpa using hr)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hr0
  have pairT : ∀ m e, (F.R.det = 1 ∧ e = m) ∨ (F.R.det = -1 ∧ S.card ∣ e + m + 1) →
      EdgePair S o ρ φ m →
      EdgePair (S.image F.toLocal) (F.toLocal o) (F.scale * ρ) (α + F.R.det * φ) e := by
    intro m e hme hP
    unfold EdgePair at hP ⊢
    rw [hcard, (seg_of_ends F (edgeEnds_of F hc hs o ρ φ hn hme)).1]
    refine Eq.trans ?_ ((Finset.card_image_of_injective _ hinj).trans hP)
    congr 1
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hy, hyA⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_image.2 ⟨x, by
        simp only [Finset.mem_filter]; exact ⟨hx, hinj.mem_set_image.1 hyA⟩, rfl⟩
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      simp only [Finset.mem_filter] at hx
      obtain ⟨hxS, hxA⟩ := hx
      exact ⟨Finset.mem_image_of_mem _ hxS, Set.mem_image_of_mem _ hxA⟩
  have emptyT : ∀ m e, (F.R.det = 1 ∧ e = m) ∨ (F.R.det = -1 ∧ S.card ∣ e + m + 1) →
      EdgeEmpty S o ρ φ m →
      EdgeEmpty (S.image F.toLocal) (F.toLocal o) (F.scale * ρ) (α + F.R.det * φ) e := by
    intro m e hme hP
    unfold EdgeEmpty at hP ⊢
    rw [hcard, (seg_of_ends F (edgeEnds_of F hc hs o ρ φ hn hme)).2]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [hinj.mem_set_image]
    exact hP x hx
  have hev : Even (S.image F.toLocal).card := by
    rw [hcard, hr]
    exact ⟨t + 1, rfl⟩
  rcases frame_det F with hd | hd
  · exact ⟨α + F.R.det * φ, p, ⟨mul_pos F.scale_pos hρ, hev, fun j =>
      ⟨pairT _ _ (Or.inl ⟨hd, rfl⟩) (hE j).1, emptyT _ _ (Or.inl ⟨hd, rfl⟩) (hE j).2⟩⟩,
      fun j' => ⟨j', edgeEnds_of F hc hs o ρ φ hn (Or.inl ⟨hd, rfl⟩)⟩⟩
  · refine ⟨α + F.R.det * φ, p + 1, ⟨mul_pos F.scale_pos hρ, hev, fun j' => ⟨?_, ?_⟩⟩,
      fun j' => ⟨t * (j' + p + 1), edgeEnds_of F hc hs o ρ φ hn
        (Or.inr ⟨hd, ⟨j' + p + 1, by rw [hr]; ring⟩⟩)⟩⟩
    · exact pairT (2 * (t * (j' + p + 1)) + p) _
        (Or.inr ⟨hd, ⟨j' + p + 1, by rw [hr]; ring⟩⟩) (hE _).1
    · exact emptyT (2 * (t * (j' + p + 2)) + p + 1) _
        (Or.inr ⟨hd, ⟨j' + p + 2, by rw [hr]; ring⟩⟩) (hE _).2

theorem d8f_nc_mp (F : Frame) {S M T : Finset P} (hT : T.card ≠ 0) (h : d8_nc S M T) :
    d8_nc (S.image F.toLocal) (M.image F.toLocal) (T.image F.toLocal) := by
  obtain ⟨o, ρ, φ, pm, hM, hE⟩ := h
  obtain ⟨φ', p', hM', hback⟩ := d8f_marked F hM hT
  refine ⟨F.toLocal o, F.scale * ρ, φ', p', hM', ?_⟩
  intro i a b ha hb haM hbM hae hbe
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
  have hxM : x ∉ M := fun h => haM (Finset.mem_image_of_mem _ h)
  have hyM : y ∉ M := fun h => hbM (Finset.mem_image_of_mem _ h)
  rw [Finset.card_image_of_injective _ (frame_injective F)] at hae hbe
  obtain ⟨j, hj⟩ := hback i
  have key : ∀ z, F.toLocal z ∈ supEdge (F.toLocal o) (F.scale * ρ) φ' T.card (2 * i + p') →
      z ∈ supEdge o ρ φ T.card (2 * j + pm) := by
    intro z hz
    have hz' : F.toLocal z ∈ F.toLocal '' segment ℝ (polyVertex o ρ φ T.card (2 * j + pm))
        (polyVertex o ρ φ T.card (2 * j + pm + 1)) := by
      rw [← (seg_of_ends F hj).1]
      exact hz
    exact (frame_injective F).mem_set_image.1 hz'
  rw [hE j x y hx hy hxM hyM (key x hae) (key y hbe)]

theorem d8f_nc (F : Frame) {S M T : Finset P} (hT : T.card ≠ 0) :
    d8_nc (S.image F.toLocal) (M.image F.toLocal) (T.image F.toLocal) ↔ d8_nc S M T := by
  refine ⟨fun h => ?_, d8f_nc_mp F hT⟩
  have h2 := d8f_nc_mp (invFrame F)
    (by rwa [Finset.card_image_of_injective _ (frame_injective F)]) h
  rwa [image_invFrame, image_invFrame, image_invFrame] at h2

/-! ## The selection -/

theorem d8f_card {S M T : Finset P} {dir : Bool} (hT : T ∈ d8_seg S M dir) : T.card ≠ 0 := by
  simp only [d8_seg, Set.mem_ofPred_eq] at hT
  exact hT.1.1.ne'

theorem d8f_selOf (F : Frame) {S : Finset P} (hS : S.Nonempty) (M : Finset P) (dir : Bool) :
    d8_selOf (S.image F.toLocal) (M.image F.toLocal) dir =
      (fun T => T.image F.toLocal) '' d8_selOf S M dir := by
  ext T'
  simp only [d8_selOf, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨hT', hcond⟩
    rw [d8f_seg F hS] at hT'
    obtain ⟨T, hT, rfl⟩ := hT'
    have hTc : T.card ≠ 0 := d8f_card hT
    refine ⟨T, ⟨hT, ?_⟩, rfl⟩
    rwa [d8f_nc F hTc, d8f_lead_iff F hS, d8f_flat F hS] at hcond
  · rintro ⟨T, ⟨hT, hcond⟩, rfl⟩
    have hTc : T.card ≠ 0 := d8f_card hT
    refine ⟨?_, ?_⟩
    · rw [d8f_seg F hS]
      exact ⟨T, hT, rfl⟩
    · rwa [d8f_nc F hTc, d8f_lead_iff F hS, d8f_flat F hS]

theorem d8_sel_frame (F : Frame) {S : Finset P} (hC : ¬ IsCoRadial S) (h2 : ucfClass S = 2)
    (h8 : S.card = 8) :
    d8_sel (S.image F.toLocal) = (fun T => T.image F.toLocal) '' d8_sel S := by
  have hS : S.Nonempty := Finset.card_pos.1 (by rw [h8]; norm_num)
  unfold d8_sel
  rw [pcrit_job_frame F hS]
  cases cautiousJob stdWalker stdFinish S with
  | none => exact (Set.image_empty _).symm
  | some o => exact d8f_selOf F hS o.2 o.1

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
