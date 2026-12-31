module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFramePoly

@[expose] public section

/-!
# Uniform circle formation in ASYNC: point-target correspondences in every similarity frame

Source: Flocchini2017Uniform.arxiv.pdf, §4.1, pp. 25–26 (point-target correspondence,
Prop. 4.1.12): the definition only uses similarity-invariant notions, so conjugating a
correspondence by a frame gives a correspondence of the transformed set.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 pp. 25–26, frame transport of `IsTargetMap` | `tf_isTargetMap_frame` | PROVED |

The witnesses are conjugated by the frame (`σ`, `τ'` ↦ `F ∘ · ∘ F⁻¹`), the polygon phase becomes
`α + det R · φ` (`regular_image`). Helpers, all proved: `tf_iso` (order isomorphisms; for a
reflection `fc_next_refl` plus surjectivity of `cwNext`), `tf_reflect`/`tf_isAxis`/`tf_hasAxis`/
`tf_onSomeAxis`/`tf_onLine`/`tf_lineDist` (axes, lines, line distances scale by `scale²`),
`tf_arc`/`tf_conc`/`tf_ccl` (concordance: a reflection exchanges the two endpoints of a closed
clockwise arc), `tf_heaviest`, `tf_pool1`, `tf_pool2`, `tf_chosen`, `tf_reloc`, `tf_prime`.
Degenerate cases: the modified sets `(T \ A) ∪ F'(A)` and `(T \ A) ∪ R` of `pool1` have the
SED of `T` (`tf_sandwich`, using `IsMovable`), so none of their points is at the centre; the
sets `E(S) ∪ R` of `pool2` lie on `SEC(S)` (`fc_center_inside`). No extra hypothesis is used.
Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-! ## Elementary helpers -/

/-- The point at signed distance `k` from `c` along the ray from `c` through `a` is at distance `k` from `c`. Requires `0 ≤ k` (so the division by `dist a c` stays non-negative) and `a ≠ c` (so `dist a c ≠ 0`). -/
theorem tf_dist_ray {a c : P} {k : ℝ} (hk : 0 ≤ k) (ha : a ≠ c) :
    dist (c + (k / dist a c) • (a - c)) c = k := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hk dist_nonneg), ← dist_eq_norm]
  exact div_mul_cancel₀ k (dist_ne_zero.2 ha)

open Real in
/-- The `i`-th vertex of the regular `n`-gon with centre `o`, radius `ρ` and phase `φ` lies at distance `ρ` from `o`. Requires `0 ≤ ρ` to take the square root of `ρ ^ 2`. -/
theorem tf_dist_vertex (o : P) {ρ : ℝ} (hρ : 0 ≤ ρ) (φ : ℝ) (n i : ℕ) :
    dist (polyVertex o ρ φ n i) o = ρ := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  simp only [polyVertex, WithLp.ofLp_add, Pi.add_apply, add_sub_cancel_left]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := sin_sq_add_cos_sq (φ + 2 * π * i / n)
  conv_rhs => rw [← Real.sqrt_sq hρ]
  congr 1
  linear_combination ρ ^ 2 * h

/-- Reflecting a closed clockwise arc exchanges its two endpoints. -/
theorem tf_arc (c a b z : P) : cw c z a ≤ cw c b a ↔ cw c b z ≤ cw c b a := by
  rw [fc_cw_trans c b z a]
  obtain ⟨h1, h2⟩ := fc_cw_mem c b a
  obtain ⟨h3, h4⟩ := fc_cw_mem c b z
  by_cases h : cw c b z ≤ cw c b a
  · rw [fc_tm_nonneg (by linarith) (by linarith)]
    constructor <;> intro _ <;> linarith
  · push Not at h
    rw [fc_tm_neg (by linarith) (by linarith)]
    constructor <;> intro hh <;> linarith

/-- If every point of `W` lies within `radius X` of `center X` (the hypothesis `hcov`) and `X ⊆ W` with `X` nonempty, then the smallest enclosing disk of `W` is that of `X`: `center W = center X` and `radius W = radius X`. The disk of `X` is an enclosing disk of `W`, and uniqueness of the smallest enclosing disk applies. -/
theorem tf_sandwich {X W : Finset P} (hX : X.Nonempty) (hXW : X ⊆ W)
    (hcov : ∀ w ∈ W, dist w (center X) ≤ radius X) :
    center W = center X ∧ radius W = radius X := by
  have h : IsSED W (center X) (radius X) :=
    ⟨hcov, fun c' ρ' h' => (isSED_center hX).2 c' ρ' (fun x hx => h' x (hXW hx))⟩
  exact isSED_unique (isSED_center (hX.mono hXW)) h

/-- When `A` is not co-radial (`hAc`) and `x ∈ A`, some `y ∈ A` has `x` as its clockwise successor: `cwNext A y = x`. The clockwise successor cycles through all of `A` when `A` is not co-radial. -/
theorem tf_next_surj {A : Finset P} (hAc : ¬ IsCoRadial A) {x : P} (hx : x ∈ A) :
    ∃ y ∈ A, cwNext A y = x := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 ⟨x, hx⟩).ne'
  refine ⟨cwSeq A x k, fc_seq_mem hx k, ?_⟩
  have h := fc_seq_card hAc hx
  rw [hk, fc_seq_succ] at h
  exact h

/-! ## Order isomorphisms -/

/-- Conjugating a clockwise-order isomorphism by a frame gives a clockwise-order isomorphism of the transformed sets: if `g` is an `IsOrderIso` from `A` to `B` (`h`), with `A` and `B` nonempty and not co-radial, then the conjugate `F.toLocal ∘ g ∘ (invFrame F).toLocal` is an `IsOrderIso` from `A.image F.toLocal` to `B.image F.toLocal`. For an orientation-reversing frame only the proof's reflection branch goes through a predecessor in `A` (`tf_next_surj`, `fc_next_refl`); the conjugate in the statement is always `F.toLocal ∘ g ∘ (invFrame F).toLocal`. -/
theorem tf_iso (F : Frame) {A B : Finset P} {g : P → P} (hA : A.Nonempty)
    (hAc : ¬ IsCoRadial A) (hB : B.Nonempty) (hBc : ¬ IsCoRadial B) (h : IsOrderIso A B g) :
    IsOrderIso (A.image F.toLocal) (B.image F.toLocal)
      (fun y => F.toLocal (g ((invFrame F).toLocal y))) := by
  obtain ⟨⟨hmaps, hinj, hsurj⟩, hnext⟩ := h
  have hGi := invFrame_toLocal F
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    simp only [hGi]
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (hmaps (Finset.mem_coe.2 hx)))
  · intro a' ha' b' hb' hab
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha')
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb')
    simp only [hGi] at hab
    rw [hinj (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) (frame_injective F hab)]
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    obtain ⟨x, hx, rfl⟩ := hsurj (Finset.mem_coe.2 hz)
    exact ⟨F.toLocal x, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx), by simp only [hGi]⟩
  · intro y' hy'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy'
    by_cases hd : 0 < F.R.det
    · rw [fc_next_rot F hA hAc hd hx]
      simp only [hGi]
      rw [hnext x hx, fc_next_rot F hB hBc hd (hmaps (Finset.mem_coe.2 hx))]
    · obtain ⟨y, hy, rfl⟩ := tf_next_surj hAc hx
      rw [fc_next_refl F hA hAc hd hy]
      simp only [hGi]
      rw [hnext y hy, fc_next_refl F hB hBc hd (hmaps (Finset.mem_coe.2 hy))]

/-! ## Axes, lines and line distances -/

/-- Reflection commutes with a frame: reflecting `x` in the line through `c` with direction `v` and then applying `F.toLocal` is the same as reflecting `F.toLocal x` in the line through `F.toLocal c` with direction `linF F v`. No hypothesis is needed; `linF F` is the linear part of the frame. -/
theorem tf_reflect (F : Frame) (c v x : P) :
    F.toLocal (reflect c v x) = reflect (F.toLocal c) (linF F v) (F.toLocal x) := by
  have e1 : F.toLocal (reflect c v x) = F.toLocal c + linF F (reflect c v x - c) := by
    rw [← toLocal_sub']; abel
  have e2 : F.toLocal x - F.toLocal c = linF F (x - c) := toLocal_sub' F x c
  rw [e1]
  unfold reflect
  rw [e2, dot_linF, dot_linF]
  have e3 : c + (2 * dot (x - c) v / dot v v) • v - (x - c) - c =
      (2 * dot (x - c) v / dot v v) • v - (x - c) := by abel
  have hs : F.scale ^ 2 ≠ 0 := pow_ne_zero _ F.scale_pos.ne'
  have hk : 2 * (F.scale ^ 2 * dot (x - c) v) / (F.scale ^ 2 * dot v v) =
      2 * dot (x - c) v / dot v v := by
    rw [show 2 * (F.scale ^ 2 * dot (x - c) v) = F.scale ^ 2 * (2 * dot (x - c) v) by ring,
      mul_div_mul_left _ _ hs]
  rw [e3, map_sub, map_smul, hk]
  abel

/-- Reflecting a set and then applying `F.toLocal` gives the same image as applying `F.toLocal` first and then reflecting in the transformed line through `F.toLocal c` with direction `linF F v`. This is `tf_reflect` applied point by point. -/
theorem tf_image_reflect (F : Frame) (X : Finset P) (c v : P) :
    (X.image F.toLocal).image (reflect (F.toLocal c) (linF F v)) =
      (X.image (reflect c v)).image F.toLocal := by
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro x _
  exact (tf_reflect F c v x).symm

/-- `F.R` is the orthogonal (rotation/reflection) part of a frame, so its determinant is `±1`; hence `|F.R.det| = 1`. The linear part is `linF F`, which carries `F.scale`. -/
theorem tf_det_abs (F : Frame) : |F.R.det| = 1 := by
  rcases frame_det F with h | h <;> rw [h] <;> norm_num

/-- Being on the line through `c` with direction `v` is preserved by a frame: `x` satisfies `OnLine c v x` if and only if `F.toLocal x` satisfies `OnLine (F.toLocal c) (linF F v)`. The cross product scales by `F.R.det * F.scale ^ 2 ≠ 0`. -/
theorem tf_onLine (F : Frame) (c v x : P) :
    OnLine (F.toLocal c) (linF F v) (F.toLocal x) ↔ OnLine c v x := by
  unfold OnLine
  rw [toLocal_sub', cross_linF]
  have hne : F.R.det * F.scale ^ 2 ≠ 0 :=
    mul_ne_zero (fun h => by have := tf_det_abs F; rw [h, abs_zero] at this; norm_num at this)
      (pow_ne_zero _ F.scale_pos.ne')
  constructor
  · intro h; exact (mul_eq_zero.1 h).resolve_left hne
  · intro h; rw [h, mul_zero]

/-- The line distance `lineDist (F.toLocal c) (linF F v) (F.toLocal x)` is `F.scale ^ 2` times `lineDist c v x`: the cross product scales by `|F.R.det| * F.scale ^ 2`, and `|F.R.det| = 1` by `tf_det_abs`. -/
theorem tf_lineDist (F : Frame) (c v x : P) :
    lineDist (F.toLocal c) (linF F v) (F.toLocal x) = F.scale ^ 2 * lineDist c v x := by
  unfold lineDist
  rw [toLocal_sub', cross_linF, abs_mul, abs_mul, tf_det_abs, one_mul,
    abs_of_nonneg (sq_nonneg _)]

/-- An axis of symmetry transports under a frame: if `v` is an axis of the nonempty set `T` (`h : IsAxis T v`, i.e. `v ≠ 0` and reflecting `T` in the line through `center T` with direction `v` fixes `T`), then `linF F v` is an axis of `T.image F.toLocal`. -/
theorem tf_isAxis (F : Frame) {T : Finset P} (hT : T.Nonempty) {v : P} (h : IsAxis T v) :
    IsAxis (T.image F.toLocal) (linF F v) := by
  obtain ⟨hv, himg⟩ := h
  refine ⟨fun h0 => hv (linF_injective F (by rw [h0, map_zero])), ?_⟩
  rw [center_frame F hT, tf_image_reflect, himg]

/-- A nonempty set `T` has an axis of symmetry (`HasAxis T`) if and only if its image under `F.toLocal` does. The forward direction transports an axis by `tf_isAxis`; the backward direction transports one back by the inverse frame `invFrame F`. -/
theorem tf_hasAxis (F : Frame) {T : Finset P} (hT : T.Nonempty) :
    HasAxis (T.image F.toLocal) ↔ HasAxis T := by
  constructor
  · rintro ⟨v, hv⟩
    have := tf_isAxis (invFrame F) (hT.image _) hv
    rw [image_invFrame] at this
    exact ⟨_, this⟩
  · rintro ⟨v, hv⟩
    exact ⟨_, tf_isAxis F hT hv⟩

theorem tf_onSomeAxis_mp (F : Frame) {T : Finset P} (hT : T.Nonempty) {x : P}
    (h : OnSomeAxis T x) : OnSomeAxis (T.image F.toLocal) (F.toLocal x) := by
  obtain ⟨v, hv, hl⟩ := h
  exact ⟨linF F v, tf_isAxis F hT hv, by rw [center_frame F hT]; exact (tf_onLine F _ _ _).2 hl⟩

theorem tf_onSomeAxis (F : Frame) {T : Finset P} (hT : T.Nonempty) (x : P) :
    OnSomeAxis (T.image F.toLocal) (F.toLocal x) ↔ OnSomeAxis T x := by
  constructor
  · intro h
    have := tf_onSomeAxis_mp (invFrame F) (hT.image _) h
    rwa [image_invFrame, invFrame_toLocal] at this
  · exact tf_onSomeAxis_mp F hT

/-! ## Concordance -/

theorem tf_conc (F : Frame) {W : Finset P} (hW : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → a ≠ center W)
    {x y : P} (hx : x ∈ W) (hy : y ∈ W) :
    Concordant (W.image F.toLocal) (F.toLocal x) (F.toLocal y) ↔ Concordant W x y := by
  have hWn : W.Nonempty := ⟨x, hx⟩
  have hn : (W.image F.toLocal).card = W.card :=
    Finset.card_image_of_injective _ (frame_injective F)
  have hcw : ∀ a ∈ W, ∀ b ∈ W, cw (F.toLocal (center W)) (F.toLocal a) (F.toLocal b) =
      if 0 < F.R.det then cw (center W) a b else cw (center W) b a := by
    intro a ha b hb
    by_cases hab : a = b
    · subst hab
      rw [fc_cw_self, fc_cw_self]
      split_ifs <;> rfl
    · exact frame_cw F _ _ _ (hW a ha b hb hab) (hW b hb a ha (Ne.symm hab))
  have hfilt : ∀ a ∈ W, ∀ b ∈ W,
      ((W.image F.toLocal).filter fun z => cw (F.toLocal (center W)) (F.toLocal a) z ≤
          cw (F.toLocal (center W)) (F.toLocal a) (F.toLocal b)).card =
        if 0 < F.R.det then (W.filter fun z => cw (center W) a z ≤ cw (center W) a b).card
        else (W.filter fun z => cw (center W) b z ≤ cw (center W) b a).card := by
    intro a ha b hb
    rw [Finset.filter_image, Finset.card_image_of_injective _ (frame_injective F)]
    by_cases hd : 0 < F.R.det
    · rw [ite_eq_left hd]
      exact congrArg Finset.card (Finset.filter_congr fun z hz => by
        rw [hcw a ha z hz, hcw a ha b hb, ite_eq_left hd, ite_eq_left hd])
    · rw [ite_eq_right hd]
      exact congrArg Finset.card (Finset.filter_congr fun z hz => by
        rw [hcw a ha z hz, hcw a ha b hb, ite_eq_right hd, ite_eq_right hd]; exact tf_arc _ _ _ _)
  unfold Concordant
  rw [center_frame F hWn, hn, hfilt x hx y hy, hfilt y hy x hx, hcw x hx y hy, hcw y hy x hx]
  by_cases hd : 0 < F.R.det
  · simp only [ite_eq_left hd]
  · simp only [ite_eq_right hd]
    constructor
    · rintro ⟨k, h | h⟩
      · exact ⟨k, Or.inr h⟩
      · exact ⟨k, Or.inl h⟩
    · rintro ⟨k, h | h⟩
      · exact ⟨k, Or.inr h⟩
      · exact ⟨k, Or.inl h⟩

theorem tf_ccl (F : Frame) {W : Finset P} (hW : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → a ≠ center W)
    {x : P} (hx : x ∈ W) :
    concordanceClass (W.image F.toLocal) (F.toLocal x) =
      (concordanceClass W x).image F.toLocal := by
  classical
  unfold concordanceClass
  rw [Finset.filter_image]
  exact congrArg _ (Finset.filter_congr fun z hz => tf_conc F hW hx hz)

theorem tf_ccls (F : Frame) {W D : Finset P} (hW : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → a ≠ center W)
    (h : IsConcordanceClass W D) :
    IsConcordanceClass (W.image F.toLocal) (D.image F.toLocal) := by
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨F.toLocal x, Finset.mem_image_of_mem _ hx, (tf_ccl F hW hx).symm⟩

theorem tf_heaviest (F : Frame) {T : Finset P} (hT : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → a ≠ center T)
    (wt wt' : Finset P → ℕ) (hwt : ∀ C, wt' (C.image F.toLocal) = wt C) :
    heaviestClasses (T.image F.toLocal) wt' =
      (heaviestClasses T wt).image (fun C => C.image F.toLocal) := by
  classical
  have himg : (T.image F.toLocal).image (concordanceClass (T.image F.toLocal)) =
      (T.image (concordanceClass T)).image (fun C => C.image F.toLocal) := by
    rw [Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro x hx
    exact tf_ccl F hT (Finset.mem_coe.1 hx)
  unfold heaviestClasses
  rw [himg, Finset.filter_image]
  exact congrArg _ (Finset.filter_congr fun C _ => by
    rw [Finset.forall_mem_image]; simp only [hwt])

theorem tf_heavy_sub {T D : Finset P} {wt : Finset P → ℕ} (h : D ∈ heaviestClasses T wt) :
    D ⊆ T := by
  classical
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 h).1
  exact Finset.filter_subset _ _

/-! ## Relocations -/

theorem tf_reloc (F : Frame) {U R : Finset P} (hU : U.Nonempty)
    (hI : ∀ z ∈ intPts U, z ≠ center U) (h : IsRelocation U R) :
    IsRelocation (U.image F.toLocal) (R.image F.toLocal) := by
  obtain ⟨f, ⟨hinj, hmap⟩, rfl⟩ := h
  have hGi := invFrame_toLocal F
  refine ⟨fun z => F.toLocal (f ((invFrame F).toLocal z)), ⟨?_, ?_⟩, ?_⟩
  · rw [intPts_frame F hU]
    intro a' ha' b' hb' hab
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha')
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb')
    simp only [hGi] at hab
    rw [hinj (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) (frame_injective F hab)]
  · rw [intPts_frame F hU, center_frame F hU, extPts_frame F hU]
    intro z' hz'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'
    simp only [hGi]
    have hr := fc_int_pos hU hz
    obtain ⟨h1, h2⟩ := hmap z hz
    exact ⟨(onSEC_frame F hU _).2 h1, (sameSector_frame F _ _ _ _ (hI z hz) (fc_sec_ne hr h1)
      (fun e he => fc_sec_ne hr (fc_ext_mem he).2)).2 h2⟩
  · rw [intPts_frame F hU, Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro z _
    simp only [Function.comp_apply, hGi]

/-! ## The candidate pools -/

/-- The filter predicate of `pool1`. -/
def tfP1 (T C : Finset P) : Prop :=
  ∃ A, IsMovable T A ∧ Disjoint A C ∧
    ∃ R, IsRelocation ((T \ A) ∪ A.image (antiFoot T)) R ∧ IsConcordanceClass ((T \ A) ∪ R) (C ∪ R)

/-- The filter predicate of `pool2`. -/
def tfP2 (S C : Finset P) : Prop :=
  ∃ R, IsRelocation S R ∧ IsConcordanceClass (extPts S ∪ R) ((extPts S ∩ C) ∪ R)

open Classical in
theorem tf_pool1_eq (T : Finset P) :
    pool1 T = if ((heaviestClasses T Finset.card).filter (tfP1 T)).Nonempty then
      (heaviestClasses T Finset.card).filter (tfP1 T) else heaviestClasses T Finset.card := rfl

open Classical in
theorem tf_pool2_eq (S T : Finset P) :
    pool2 S T = if ((heaviestClasses T fun C => (C ∩ extPts S).card).filter (tfP2 S)).Nonempty
      then (heaviestClasses T fun C => (C ∩ extPts S).card).filter (tfP2 S)
      else heaviestClasses T fun C => (C ∩ extPts S).card := rfl

theorem tf_p1_mp (F : Frame) {T C : Finset P} (hT : T.Nonempty) (hTc : ¬ IsCoRadial T)
    (h : tfP1 T C) : tfP1 (T.image F.toLocal) (C.image F.toLocal) := by
  obtain ⟨A, ⟨⟨x, hx, hAx⟩, hne, hcen, hrad⟩, hdis, R, hR, hW⟩ := h
  have hAT : A ⊆ T := by rw [hAx]; exact Finset.filter_subset _ _
  have hxA : x ∈ A := by rw [hAx]; exact Finset.mem_filter.2 ⟨hx, rfl⟩
  obtain ⟨y, hyT, hyA⟩ : ∃ y ∈ T, y ∉ A := by
    by_contra hh
    push Not at hh
    exact hne (Finset.Subset.antisymm hAT hh)
  have hxy : x ≠ y := fun h => hyA (h ▸ hxA)
  have hr : 0 < radius T := radius_pos hx hyT hxy
  have hTne : ∀ t ∈ T, t ≠ center T := by
    intro t ht
    by_cases htx : t = x
    · rw [htx]; exact fc_ne_center hTc hx hyT hxy
    · exact fc_ne_center hTc ht hx htx
  have hD : (T \ A).Nonempty := ⟨y, Finset.mem_sdiff.2 ⟨hyT, hyA⟩⟩
  have hcovT : ∀ t ∈ T, dist t (center T) ≤ radius T := (isSED_center hT).1
  have haf : ∀ a ∈ A, dist (antiFoot T a) (center T) = radius T / 3 := fun a ha =>
    tf_dist_ray (by linarith) (hTne a (hAT ha))
  have hUc : center ((T \ A) ∪ A.image (antiFoot T)) = center (T \ A) ∧
      radius ((T \ A) ∪ A.image (antiFoot T)) = radius (T \ A) := by
    apply tf_sandwich hD Finset.subset_union_left
    rw [hcen, hrad]
    intro u hu
    rcases Finset.mem_union.1 hu with h | h
    · exact hcovT u (Finset.mem_sdiff.1 h).1
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      rw [haf a ha]; linarith
  rw [hcen, hrad] at hUc
  have hUn : ∀ u ∈ (T \ A) ∪ A.image (antiFoot T), u ≠ center ((T \ A) ∪ A.image (antiFoot T)) := by
    rw [hUc.1]
    intro u hu
    rcases Finset.mem_union.1 hu with h | h
    · exact hTne u (Finset.mem_sdiff.1 h).1
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      intro he
      have := haf a ha
      rw [he, dist_self] at this
      linarith
  have hUne : ((T \ A) ∪ A.image (antiFoot T)).Nonempty := hD.mono Finset.subset_union_left
  have hR' := tf_reloc F hUne (fun z hz => hUn z (fc_int_mem hz).1) hR
  have hRsec : ∀ r ∈ R, dist r (center T) = radius T := by
    obtain ⟨f, hf, hRf⟩ := hR
    intro r hr'
    rw [hRf] at hr'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hr'
    have := (hf.2 z hz).1
    unfold OnSEC at this
    rw [hUc.1, hUc.2] at this
    exact this
  have hWc : center ((T \ A) ∪ R) = center (T \ A) ∧ radius ((T \ A) ∪ R) = radius (T \ A) := by
    apply tf_sandwich hD Finset.subset_union_left
    rw [hcen, hrad]
    intro w hw
    rcases Finset.mem_union.1 hw with h | h
    · exact hcovT w (Finset.mem_sdiff.1 h).1
    · exact (hRsec w h).le
  have hWp : ∀ a ∈ (T \ A) ∪ R, ∀ b ∈ (T \ A) ∪ R, a ≠ b → a ≠ center ((T \ A) ∪ R) := by
    intro a ha _ _ _
    rw [hWc.1, hcen]
    rcases Finset.mem_union.1 ha with h | h
    · exact hTne a (Finset.mem_sdiff.1 h).1
    · intro he
      have := hRsec a h
      rw [he, dist_self] at this
      linarith
  have hW' := tf_ccls F hWp hW
  have hinj := frame_injective F
  refine ⟨A.image F.toLocal, ⟨⟨F.toLocal x, Finset.mem_image_of_mem _ hx, ?_⟩, ?_, ?_, ?_⟩,
    (Finset.disjoint_image hinj).2 hdis, R.image F.toLocal, ?_, ?_⟩
  · rw [hAx, analogyClass_frame F hT hTc hx]
  · intro h; exact hne (Finset.image_injective hinj h)
  · rw [← Finset.image_sdiff _ _ hinj, center_frame F hD, center_frame F hT, hcen]
  · rw [← Finset.image_sdiff _ _ hinj, radius_frame F hD, radius_frame F hT, hrad]
  · have hUimg : ((T \ A) ∪ A.image (antiFoot T)).image F.toLocal =
        (T.image F.toLocal \ A.image F.toLocal) ∪
          (A.image F.toLocal).image (antiFoot (T.image F.toLocal)) := by
      rw [Finset.image_union, Finset.image_sdiff _ _ hinj, Finset.image_image, Finset.image_image]
      congr 1
      apply Finset.image_congr
      intro a _
      exact (antiFoot_frame F hT a).symm
    rw [← hUimg]; exact hR'
  · have e : ((T \ A) ∪ R).image F.toLocal = (T.image F.toLocal \ A.image F.toLocal) ∪
        R.image F.toLocal := by
      rw [Finset.image_union, Finset.image_sdiff _ _ hinj]
    rw [← e, ← Finset.image_union]; exact hW'

theorem tf_p2_mp (F : Frame) {S C : Finset P} (hS : S.Nonempty) (hSc : ¬ IsCoRadial S)
    (h : tfP2 S C) : tfP2 (S.image F.toLocal) (C.image F.toLocal) := by
  obtain ⟨R, hR, hW⟩ := h
  have hRsec : ∀ r ∈ R, OnSEC S r := by
    obtain ⟨f, hf, hRf⟩ := hR
    intro r hr
    rw [hRf] at hr
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hr
    exact (hf.2 z hz).1
  have hWsec : ∀ w ∈ extPts S ∪ R, OnSEC S w := by
    intro w hw
    rcases Finset.mem_union.1 hw with h | h
    · exact (fc_ext_mem h).2
    · exact hRsec w h
  have hWp : ∀ a ∈ extPts S ∪ R, ∀ b ∈ extPts S ∪ R, a ≠ b → a ≠ center (extPts S ∪ R) := by
    intro a ha b hb hab he
    have h1 := fc_center_inside ha hb hab (fun t ht => hWsec t ht)
    rw [← he] at h1
    have h2 : dist a (center S) = radius S := hWsec a ha
    linarith
  have hW' := tf_ccls F hWp hW
  have hinj := frame_injective F
  refine ⟨R.image F.toLocal, tf_reloc F hS (fun z hz => fc_int_ne hS hSc hz) hR, ?_⟩
  rw [Finset.image_union, Finset.image_union, Finset.image_inter _ _ hinj,
    ← extPts_frame F hS] at hW'
  exact hW'

theorem tf_pool1 (F : Frame) {T : Finset P} (hT : T.Nonempty) (hTc : ¬ IsCoRadial T) :
    pool1 (T.image F.toLocal) = (pool1 T).image (fun C => C.image F.toLocal) := by
  classical
  have hpair : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → a ≠ center T := fun a ha b hb hab =>
    fc_ne_center hTc ha hb hab
  have hH := tf_heaviest F hpair Finset.card Finset.card
    (fun C => Finset.card_image_of_injective _ (frame_injective F))
  have hiff : ∀ C, tfP1 (T.image F.toLocal) (C.image F.toLocal) ↔ tfP1 T C := by
    intro C
    constructor
    · intro h
      have := tf_p1_mp (invFrame F) (hT.image _) (by rwa [isCoRadial_frame F hT]) h
      rwa [image_invFrame, image_invFrame] at this
    · exact tf_p1_mp F hT hTc
  have hfilt : (heaviestClasses (T.image F.toLocal) Finset.card).filter
        (tfP1 (T.image F.toLocal)) =
      ((heaviestClasses T Finset.card).filter (tfP1 T)).image (fun C => C.image F.toLocal) := by
    rw [hH, Finset.filter_image]
    exact congrArg _ (Finset.filter_congr fun C _ => hiff C)
  rw [tf_pool1_eq, tf_pool1_eq, hfilt, hH]
  by_cases hne : ((heaviestClasses T Finset.card).filter (tfP1 T)).Nonempty
  · rw [ite_eq_left (hne.image _), ite_eq_left hne]
  · rw [ite_eq_right (by rwa [Finset.image_nonempty]), ite_eq_right hne]

theorem tf_pool2 (F : Frame) {S T : Finset P} (hS : S.Nonempty) (hSc : ¬ IsCoRadial S)
    (hTc : ¬ IsCoRadial T) :
    pool2 (S.image F.toLocal) (T.image F.toLocal) =
      (pool2 S T).image (fun C => C.image F.toLocal) := by
  classical
  have hinj := frame_injective F
  have hpair : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → a ≠ center T := fun a ha b hb hab =>
    fc_ne_center hTc ha hb hab
  have hH := tf_heaviest F hpair (fun C => (C ∩ extPts S).card)
    (fun C => (C ∩ extPts (S.image F.toLocal)).card)
    (fun C => by
      rw [extPts_frame F hS, ← Finset.image_inter _ _ hinj, Finset.card_image_of_injective _ hinj])
  have hiff : ∀ C, tfP2 (S.image F.toLocal) (C.image F.toLocal) ↔ tfP2 S C := by
    intro C
    constructor
    · intro h
      have := tf_p2_mp (invFrame F) (hS.image _) (by rwa [isCoRadial_frame F hS]) h
      rwa [image_invFrame, image_invFrame] at this
    · exact tf_p2_mp F hS hSc
  have hfilt : (heaviestClasses (T.image F.toLocal)
        (fun C => (C ∩ extPts (S.image F.toLocal)).card)).filter (tfP2 (S.image F.toLocal)) =
      ((heaviestClasses T fun C => (C ∩ extPts S).card).filter (tfP2 S)).image
        (fun C => C.image F.toLocal) := by
    rw [hH, Finset.filter_image]
    exact congrArg _ (Finset.filter_congr fun C _ => hiff C)
  rw [tf_pool2_eq, tf_pool2_eq, hfilt, hH]
  by_cases hne : ((heaviestClasses T fun C => (C ∩ extPts S).card).filter (tfP2 S)).Nonempty
  · rw [ite_eq_left (hne.image _), ite_eq_left hne]
  · rw [ite_eq_right (by rwa [Finset.image_nonempty]), ite_eq_right hne]

theorem tf_pool1_sub {T D : Finset P} (h : D ∈ pool1 T) : D ⊆ T := by
  classical
  rw [tf_pool1_eq] at h
  split_ifs at h
  · exact tf_heavy_sub (Finset.mem_filter.1 h).1
  · exact tf_heavy_sub h

theorem tf_pool2_sub {S T D : Finset P} (h : D ∈ pool2 S T) : D ⊆ T := by
  classical
  rw [tf_pool2_eq] at h
  split_ifs at h
  · exact tf_heavy_sub (Finset.mem_filter.1 h).1
  · exact tf_heavy_sub h

theorem tf_chosen (F : Frame) {T C : Finset P} {pool : Finset (Finset P)} (hT : T.Nonempty)
    (hTc : ¬ IsCoRadial T) (hsub : ∀ D ∈ pool, D ⊆ T) (h : ChosenClass T pool C) :
    ChosenClass (T.image F.toLocal) (pool.image (fun D => D.image F.toLocal))
      (C.image F.toLocal) := by
  obtain ⟨hC, x, hx, hmin⟩ := h
  refine ⟨Finset.mem_image_of_mem _ hC, F.toLocal x, Finset.mem_image_of_mem _ hx, ?_⟩
  intro D' hD' y' hy'
  obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hD'
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
  rw [mu_frame F hT hTc (hsub C hC hx), mu_frame F hT hTc (hsub D hD hy)]
  exact hmin D hD y hy

/-! ## The set `S'` -/

theorem tf_prime (F : Frame) {S : Finset P} (hS : IsValid S)
    (hP : principalReloc (S.image F.toLocal) = (principalReloc S).image F.toLocal) :
    primeSet (S.image F.toLocal) = (primeSet S).image F.toLocal := by
  obtain ⟨h5, hSc, -, -⟩ := hS
  have hSn : S.Nonempty := Finset.card_pos.1 (by omega)
  unfold primeSet
  by_cases hR : IsReady S
  · rw [ite_eq_left ((isReady_frame F hSn hSc).2 hR), ite_eq_left hR, extPts_frame F hSn, hP,
      Finset.image_union]
  · rw [ite_eq_right (fun h => hR ((isReady_frame F hSn hSc).1 h)), ite_eq_right hR]
    unfold footSet
    rw [Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro x _
    exact foot_frame F hSn x

theorem tf_prime_sec {S : Finset P} (hS : IsValid S) : ∀ t ∈ primeSet S, OnSEC S t := by
  obtain ⟨h5, hSc, -, -⟩ := hS
  have hSn : S.Nonempty := Finset.card_pos.1 (by omega)
  have hr0 : 0 ≤ radius S := by
    have ⟨x, hx⟩ := hSn
    exact le_trans dist_nonneg ((isSED_center hSn).1 x hx)
  intro t ht
  unfold primeSet at ht
  split_ifs at ht with hR
  · rcases Finset.mem_union.1 ht with h | h
    · exact (fc_ext_mem h).2
    · unfold principalReloc at h
      split_ifs at h with hex
      · obtain ⟨⟨f, hf, hRf⟩, -⟩ := Classical.choose_spec hex
        rw [hRf] at h
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
        exact (hf.2 z hz).1
      · simp at h
  · unfold footSet at ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) x
    exact tf_dist_ray hr0 (fc_ne_center hSc hx hy (Ne.symm hyx))

/-! ## The main theorem -/

theorem tf_isTargetMap_frame (F : Frame) {S : Finset P} (hS : IsValid S)
    (hP : principalReloc (S.image F.toLocal) = (principalReloc S).image F.toLocal)
    {τ : P → P} (hτ : IsTargetMap S τ) :
    IsTargetMap (S.image F.toLocal) (fun y => F.toLocal (τ ((invFrame F).toLocal y))) := by
  have hS' := hS
  obtain ⟨h5, hSc, -, -⟩ := hS'
  have hSn : S.Nonempty := Finset.card_pos.1 (by omega)
  have hinj := frame_injective F
  have hGi := invFrame_toLocal F
  obtain ⟨σ, φ, τ', h⟩ := hτ
  simp only [] at h
  obtain ⟨hσ, hfix, hτ', hcomp, hcase⟩ := h
  have hTsec := tf_prime_sec hS
  have hTc : ¬ IsCoRadial (primeSet S) := fc_noCoRad_onSEC hTsec
  obtain ⟨x0, hx0⟩ := hSn
  have hTn : (primeSet S).Nonempty := ⟨σ x0, hσ.1.mapsTo hx0⟩
  have hr0 : 0 ≤ radius S := le_trans dist_nonneg ((isSED_center ⟨x0, hx0⟩).1 x0 hx0)
  have hSn : S.Nonempty := ⟨x0, hx0⟩
  have hTgsec : ∀ t ∈ (Finset.range S.card).image (polyVertex (center S) (radius S) φ S.card),
      OnSEC S t := by
    intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    exact tf_dist_vertex _ hr0 _ _ _
  have hTgc := fc_noCoRad_onSEC hTgsec
  have hTgn : ((Finset.range S.card).image (polyVertex (center S) (radius S) φ S.card)).Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega : 0 < S.card))⟩
  obtain ⟨α, hc, hs⟩ := frame_angle_exists F
  have hTg' := (regular_image F hc hs (center S) (radius S) φ (by omega : S.card ≠ 0)).symm
  refine ⟨fun y => F.toLocal (σ ((invFrame F).toLocal y)), α + F.R.det * φ,
    fun y => F.toLocal (τ' ((invFrame F).toLocal y)), ?_⟩
  simp only []
  rw [tf_prime F hS hP, center_frame F hSn, radius_frame F hSn,
    Finset.card_image_of_injective _ hinj, hTg', extPts_frame F hSn,
    isReady_frame F hSn hSc, tf_hasAxis F hTn]
  refine ⟨tf_iso F hSn hSc hTn hTc hσ, ?_, tf_iso F hTn hTc hTgn hTgc hτ', ?_, ?_⟩
  · intro x' hx'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    simp only [hGi]
    rw [hfix x hx]
  · intro x' hx'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    simp only [hGi]
    rw [hcomp x hx]
  · rcases hcase with ⟨hA, hR, C, hCh, hfC⟩ | ⟨hA, hR, C, hCh, hfC⟩ |
        ⟨hA, ⟨x, hx, hxa⟩, hfa⟩ | ⟨hA, hno, v, hv, hrefl, hnot, hmin⟩
    · refine Or.inl ⟨hA, hR, C.image F.toLocal, ?_, ?_⟩
      · rw [tf_pool1 F hTn hTc]
        exact tf_chosen F hTn hTc (fun D hD => tf_pool1_sub hD) hCh
      · intro x' hx'
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
        simp only [hGi]
        rw [hfC x hx]
    · refine Or.inr (Or.inl ⟨hA, hR, C.image F.toLocal, ?_, ?_⟩)
      · rw [tf_pool2 F hSn hSc hTc]
        exact tf_chosen F hTn hTc (fun D hD => tf_pool2_sub hD) hCh
      · intro x' hx'
        rw [← Finset.image_inter _ _ hinj] at hx'
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
        simp only [hGi]
        rw [hfC x hx]
    · refine Or.inr (Or.inr (Or.inl ⟨hA, ⟨F.toLocal x, Finset.mem_image_of_mem _ hx,
        (tf_onSomeAxis F hTn x).2 hxa⟩, ?_⟩))
      intro x' hx' ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
      simp only [hGi]
      rw [hfa x hx ((tf_onSomeAxis F hTn x).1 ha)]
    · refine Or.inr (Or.inr (Or.inr ⟨hA, ?_, linF F v, tf_isAxis F hTn hv, ?_, ?_, ?_⟩))
      · rintro ⟨x', hx', ha⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
        exact hno ⟨x, hx, (tf_onSomeAxis F hTn x).1 ha⟩
      · rw [tf_image_reflect, hrefl]
      · intro t' ht'
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ht'
        rw [tf_onLine]
        exact hnot t ht
      · have hs2 : 0 < F.scale ^ 2 := pow_pos F.scale_pos 2
        intro x' hx' hmin'
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
        have hm : ∀ y ∈ primeSet S, lineDist (center S) v x ≤ lineDist (center S) v y := by
          intro y hy
          have := hmin' (F.toLocal y) (Finset.mem_image_of_mem _ hy)
          rw [tf_lineDist, tf_lineDist] at this
          exact le_of_mul_le_mul_left this hs2
        obtain ⟨h1, h2⟩ := hmin x hx hm
        have hfeq : ∀ t ∈ (Finset.range S.card).image (polyVertex (center S) (radius S) φ S.card),
            (∀ u ∈ ((Finset.range S.card).image
                (polyVertex (center S) (radius S) φ S.card)).image F.toLocal,
              lineDist (F.toLocal (center S)) (linF F v) (F.toLocal t) ≤
                lineDist (F.toLocal (center S)) (linF F v) u) ↔
            (∀ u ∈ (Finset.range S.card).image (polyVertex (center S) (radius S) φ S.card),
              lineDist (center S) v t ≤ lineDist (center S) v u) := by
          intro t _
          rw [Finset.forall_mem_image]
          simp only [tf_lineDist]
          constructor
          · intro h u hu; exact le_of_mul_le_mul_left (h hu) hs2
          · intro h u hu; exact mul_le_mul_of_nonneg_left (h u hu) hs2.le
        rw [Finset.filter_image]
        simp only [hGi]
        obtain ⟨h1a, h1b⟩ := Finset.mem_filter.1 h1
        refine ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨h1a, (hfeq _ h1a).2 h1b⟩), ?_⟩
        intro t' ht'
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ht'
        obtain ⟨hta, htb⟩ := Finset.mem_filter.1 ht
        rw [frame_dist, frame_dist]
        exact mul_le_mul_of_nonneg_left (h2 t (Finset.mem_filter.2 ⟨hta, (hfeq t hta).1 htb⟩))
          F.scale_pos.le

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
