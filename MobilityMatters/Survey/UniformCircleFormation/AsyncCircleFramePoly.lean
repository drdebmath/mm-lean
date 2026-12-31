module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameGeom

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Regular and Pre-regular sets in every similarity frame

Source: [Flocchini2017Uniform] (arXiv version), §4.1 p. 19 and procedure Pre-regular p. 35.
Subtask of #748 (part A of #732).

A frame maps the regular polygon `(o, ρ, φ)` with `n` vertices onto the regular polygon
`(F o, F.scale * ρ, φ')`: a rotation keeps the vertex indices, a reflection reverses them
(`i ↦ n - i`, edge `j ↦ n - 1 - j`, indices modulo `n`). Hence Regular and Pre-regular sets,
supporting polygons and matching vertices commute with frames.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 Regular | `isRegular_frame` | PROVED |
| §4.1 Pre-regular | `isPreRegular_frame` | PROVED |
| p. 35 matching vertices | `matchDest_frame` | PROVED |

Helpers: `invFrame` (the inverse similarity as a frame), `frame_angle_exists`, `frame_circ`,
`frame_vertex` (vertex `m` goes to vertex `k` whenever `det R * m ≡ k (mod n)`), `EdgeEnds`,
`edgeEnds_of`, `seg_of_ends`, `marked_frame` (a supporting polygon with a marking is carried to
one), `regular_image`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- The inverse of a frame, as a frame: origin `F 0`, scale `F.scale⁻¹`, rotation `Rᵀ`. -/
noncomputable def invFrame (F : Frame) : Frame where
  origin := F.toLocal 0
  scale := F.scale⁻¹
  scale_pos := inv_pos.2 F.scale_pos
  R := F.R.transpose
  orthogonal := by rw [Matrix.transpose_transpose]; exact Frame.rot_mul_transpose F

/-- Applying `F.toLocal` and then `(invFrame F).toLocal` returns the starting point `x`: the local coordinates of `x` in frame `F`, read back in the inverse frame, are `x` itself. No hypothesis on `x` or `F` is needed beyond `F` being a frame. -/
theorem invFrame_toLocal (F : Frame) (x : P) : (invFrame F).toLocal (F.toLocal x) = x := by
  have e : F.toLocal x - (invFrame F).origin = linF F x := by
    show F.toLocal x - F.toLocal 0 = _
    rw [toLocal_sub', sub_zero]
  rw [toLocal_eq_linF, e]
  apply WithLp.ofLp_injective
  simp only [linF, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, invFrame,
    Matrix.mulVec_smul, Frame.rot_rot_transpose, smul_smul, inv_mul_cancel₀ F.scale_pos.ne',
    one_smul]

/-- Applying `(invFrame F).toLocal` and then `F.toLocal` returns the starting point `y`: the two-sided inverse of `invFrame_toLocal`, so `F.toLocal` and `(invFrame F).toLocal` are mutual inverses. -/
theorem toLocal_invFrame (F : Frame) (y : P) : F.toLocal ((invFrame F).toLocal y) = y := by
  have h := invFrame_toLocal F (F.toGlobal y)
  rw [Frame.toLocal_toGlobal] at h
  rw [h, Frame.toLocal_toGlobal]

/-- Applying `F.toLocal` and then `(invFrame F).toLocal` to a finite set `S` recovers `S` exactly: the image of `S` under the inverse frame undoes the image under `F.toLocal`. This is the set-level form of `invFrame_toLocal`. -/
theorem image_invFrame (F : Frame) (S : Finset P) :
    (S.image F.toLocal).image (invFrame F).toLocal = S := by
  ext y
  simp only [Finset.mem_image, exists_exists_and_eq_and, invFrame_toLocal, exists_eq_right]

/-- The open segment between the images `F.toLocal a` and `F.toLocal b` is the image under `F.toLocal` of the open segment between `a` and `b`: a frame, being an affine similarity, carries open segments to open segments with endpoints carried along. -/
theorem frame_openSegment (F : Frame) (a b : P) :
    openSegment ℝ (F.toLocal a) (F.toLocal b) = F.toLocal '' openSegment ℝ a b :=
  (image_openSegment ℝ (affF F) a b).symm

/-- Some angle `α` has cosine `F.R 0 0` and sine `F.R 1 0`, the entries of the first column of the orthogonal matrix `F.R`. Such an `α` exists because orthogonality makes that first column a unit vector. -/
theorem frame_angle_exists (F : Frame) :
    ∃ α : ℝ, Real.cos α = F.R 0 0 ∧ Real.sin α = F.R 1 0 := by
  have hn : ‖(⟨F.R 0 0, F.R 1 0⟩ : ℂ)‖ = 1 := by
    have h1 : ‖(⟨F.R 0 0, F.R 1 0⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      nlinarith [(frame_orth F).1]
    have h2 := norm_nonneg (⟨F.R 0 0, F.R 1 0⟩ : ℂ)
    nlinarith
  have hz : (⟨F.R 0 0, F.R 1 0⟩ : ℂ) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    norm_num at hn
  exact ⟨Complex.arg _, by rw [Complex.cos_arg hz, hn, div_one],
    by rw [Complex.sin_arg, hn, div_one]⟩

/-- The point at radius `ρ` and angle `t` from `o` is carried by `F.toLocal` to the point at radius `F.scale * ρ` and angle `α + F.R.det * t` from `F.toLocal o`. Here `hc` and `hs` say `α` is an angle for the first column of `F.R` (see `frame_angle_exists`), so the frame rotates angles by `α` and, when `F.R.det = -1`, also reverses their orientation. -/
theorem frame_circ (F : Frame) {α : ℝ} (hc : Real.cos α = F.R 0 0)
    (hs : Real.sin α = F.R 1 0) (o : P) (ρ t : ℝ) :
    F.toLocal (o + !₂[ρ * Real.cos t, ρ * Real.sin t]) =
      F.toLocal o + !₂[(F.scale * ρ) * Real.cos (α + F.R.det * t),
        (F.scale * ρ) * Real.sin (α + F.R.det * t)] := by
  have e := toLocal_sub' F (o + !₂[ρ * Real.cos t, ρ * Real.sin t]) o
  rw [add_sub_cancel_left] at e
  rw [← sub_add_cancel (F.toLocal (o + !₂[ρ * Real.cos t, ρ * Real.sin t])) (F.toLocal o), e,
    add_comm]
  congr 1
  obtain ⟨h01, h11⟩ := frame_col2 F
  rcases frame_det F with hd | hd <;>
  · rw [hd] at h01 h11 ⊢
    apply WithLp.ofLp_injective
    funext i
    fin_cases i <;>
      simp [linF_apply0, linF_apply1, h01, h11, Real.cos_add, Real.sin_add, ← hc, ← hs,
        Real.cos_neg, Real.sin_neg, sub_eq_add_neg] <;> ring

/-- Vertex `m` of the polygon `(o, ρ, φ)` with `n` vertices is carried by `F.toLocal` to vertex `k` of the polygon `(F.toLocal o, F.scale * ρ, α + F.R.det * φ)` with `n` vertices. The hypotheses `hc` and `hs` fix `α` from the first column of `F.R`; `hn` says `n ≠ 0`; and `hk` is the congruence `F.R.det * m ≡ k (mod n)`, witnessed by the integer `q`, so a reflection (`F.R.det = -1`) reverses the vertex indices modulo `n`. -/
theorem frame_vertex (F : Frame) {α : ℝ} (hc : Real.cos α = F.R 0 0)
    (hs : Real.sin α = F.R 1 0) (o : P) (ρ φ : ℝ) {n m k : ℕ} (hn : n ≠ 0) (q : ℤ)
    (hk : F.R.det * (m : ℝ) = (k : ℝ) + (q : ℝ) * n) :
    F.toLocal (polyVertex o ρ φ n m) =
      polyVertex (F.toLocal o) (F.scale * ρ) (α + F.R.det * φ) n k := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have h2 : 2 * Real.pi * ((k : ℝ) + q * n) / n = 2 * Real.pi * k / n + q * (2 * Real.pi) := by
    field_simp
  have ht : α + F.R.det * (φ + 2 * Real.pi * m / n) =
      (α + F.R.det * φ + 2 * Real.pi * k / n) + q * (2 * Real.pi) := by
    rw [mul_add, show F.R.det * (2 * Real.pi * m / n) = 2 * Real.pi * (F.R.det * m) / n by ring,
      hk, h2]
    ring
  unfold polyVertex
  rw [frame_circ F hc hs, ht, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The endpoints of edge `m` of `(o, ρ, φ)` go to the endpoints of edge `e` of
`(F o, F.scale * ρ, φ')`, in the same or the reverse order. -/
def EdgeEnds (F : Frame) (n : ℕ) (o : P) (ρ φ φ' : ℝ) (m e : ℕ) : Prop :=
  (F.toLocal (polyVertex o ρ φ n m) = polyVertex (F.toLocal o) (F.scale * ρ) φ' n e ∧
    F.toLocal (polyVertex o ρ φ n (m + 1)) =
      polyVertex (F.toLocal o) (F.scale * ρ) φ' n (e + 1)) ∨
  (F.toLocal (polyVertex o ρ φ n m) = polyVertex (F.toLocal o) (F.scale * ρ) φ' n (e + 1) ∧
    F.toLocal (polyVertex o ρ φ n (m + 1)) = polyVertex (F.toLocal o) (F.scale * ρ) φ' n e)

/-- For the transformed polygon with angle `α + F.R.det * φ`, edge `m` maps to edge `e` in the sense of `EdgeEnds`. The hypothesis `h` gives the two cases: if `F.R.det = 1` and `e = m`, the endpoints keep their order; if `F.R.det = -1` and `n ∣ e + m + 1`, the endpoints are reversed. As in `frame_vertex`, `hc` and `hs` fix `α` from `F.R`, and `hn` says `n ≠ 0`. -/
theorem edgeEnds_of (F : Frame) {α : ℝ} (hc : Real.cos α = F.R 0 0)
    (hs : Real.sin α = F.R 1 0) (o : P) (ρ φ : ℝ) {n m e : ℕ} (hn : n ≠ 0)
    (h : (F.R.det = 1 ∧ e = m) ∨ (F.R.det = -1 ∧ n ∣ e + m + 1)) :
    EdgeEnds F n o ρ φ (α + F.R.det * φ) m e := by
  unfold EdgeEnds
  rcases h with ⟨hd, rfl⟩ | ⟨hd, c, hc'⟩
  · left
    exact ⟨frame_vertex F hc hs o ρ φ hn 0 (by rw [hd]; push_cast; ring),
      frame_vertex F hc hs o ρ φ hn 0 (by rw [hd]; push_cast; ring)⟩
  · right
    have h3 : (e : ℝ) + m + 1 = n * c := by exact_mod_cast hc'
    refine ⟨frame_vertex F hc hs o ρ φ hn (-c) ?_, frame_vertex F hc hs o ρ φ hn (-c) ?_⟩
    · rw [hd]; push_cast; linear_combination (-1 : ℝ) * h3
    · rw [hd]; push_cast; linear_combination (-1 : ℝ) * h3

/-- If `h` says edge `m` of `(o, ρ, φ)` maps to edge `e` of the transformed polygon `(F.toLocal o, F.scale * ρ, φ')` (in either endpoint order), then both the closed segment and the open segment of the transformed edge are the images under `F.toLocal` of the corresponding segment of edge `m`. The case of reversed endpoints is handled by symmetry of segments before applying `frame_segment` and `frame_openSegment`. -/
theorem seg_of_ends (F : Frame) {n : ℕ} {o : P} {ρ φ φ' : ℝ} {m e : ℕ}
    (h : EdgeEnds F n o ρ φ φ' m e) :
    segment ℝ (polyVertex (F.toLocal o) (F.scale * ρ) φ' n e)
        (polyVertex (F.toLocal o) (F.scale * ρ) φ' n (e + 1)) =
      F.toLocal '' segment ℝ (polyVertex o ρ φ n m) (polyVertex o ρ φ n (m + 1)) ∧
    openSegment ℝ (polyVertex (F.toLocal o) (F.scale * ρ) φ' n e)
        (polyVertex (F.toLocal o) (F.scale * ρ) φ' n (e + 1)) =
      F.toLocal '' openSegment ℝ (polyVertex o ρ φ n m) (polyVertex o ρ φ n (m + 1)) := by
  unfold EdgeEnds at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2, frame_segment, frame_openSegment]
    exact ⟨rfl, rfl⟩
  · rw [← h1, ← h2, segment_symm ℝ (F.toLocal _), openSegment_symm ℝ (F.toLocal _),
      frame_segment, frame_openSegment]
    exact ⟨rfl, rfl⟩

/-- A supporting polygon with a marking is carried by a frame to a supporting polygon with a
marking, and every marked edge to a marked edge. -/
theorem marked_frame (F : Frame) {S : Finset P} {o : P} {ρ φ : ℝ} {p : ℕ}
    (h : IsMarkedSupporting S o ρ φ p) (hn : S.card ≠ 0) :
    ∃ φ' p', IsMarkedSupporting (S.image F.toLocal) (F.toLocal o) (F.scale * ρ) φ' p' ∧
      ∀ j, ∃ j', EdgeEnds F S.card o ρ φ φ' (2 * j + p) (2 * j' + p') := by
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
      fun j => ⟨j, edgeEnds_of F hc hs o ρ φ hn (Or.inl ⟨hd, rfl⟩)⟩⟩
  · refine ⟨α + F.R.det * φ, p + 1, ⟨mul_pos F.scale_pos hρ, hev, fun j' => ⟨?_, ?_⟩⟩,
      fun j => ⟨t * (j + p + 1), edgeEnds_of F hc hs o ρ φ hn
        (Or.inr ⟨hd, ⟨j + p + 1, by rw [hr]; ring⟩⟩)⟩⟩
    · exact pairT (2 * (t * (j' + p + 1)) + p) _
        (Or.inr ⟨hd, ⟨j' + p + 1, by rw [hr]; ring⟩⟩) (hE _).1
    · exact emptyT (2 * (t * (j' + p + 2)) + p + 1) _
        (Or.inr ⟨hd, ⟨j' + p + 2, by rw [hr]; ring⟩⟩) (hE _).2

/-- The set of vertices of `(o, ρ, φ)` with `n` vertices, carried by `F.toLocal`, is exactly the set of vertices of the transformed polygon `(F.toLocal o, F.scale * ρ, α + F.R.det * φ)` with `n` vertices. The hypotheses `hc` and `hs` fix `α` from the first column of `F.R`, and `hn` says `n ≠ 0`; a reflection reverses the indexing but not the vertex set. -/
theorem regular_image (F : Frame) {α : ℝ} (hc : Real.cos α = F.R 0 0)
    (hs : Real.sin α = F.R 1 0) (o : P) (ρ φ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ((Finset.range n).image (polyVertex o ρ φ n)).image F.toLocal =
      (Finset.range n).image (polyVertex (F.toLocal o) (F.scale * ρ) (α + F.R.det * φ) n) := by
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  rw [Finset.image_image]
  ext y
  simp only [Finset.mem_image, Finset.mem_range, Function.comp_apply]
  rcases frame_det F with hd | hd
  · have key : ∀ m : ℕ, F.toLocal (polyVertex o ρ φ n m) =
        polyVertex (F.toLocal o) (F.scale * ρ) (α + F.R.det * φ) n m :=
      fun m => frame_vertex F hc hs o ρ φ hn 0 (by rw [hd]; push_cast; ring)
    simp only [key]
  · have key : ∀ m k : ℕ, n ∣ k + m → F.toLocal (polyVertex o ρ φ n m) =
        polyVertex (F.toLocal o) (F.scale * ρ) (α + F.R.det * φ) n k := by
      rintro m k ⟨c, hcd⟩
      apply frame_vertex F hc hs o ρ φ hn (-c)
      have h3 : (k : ℝ) + m = n * c := by exact_mod_cast hcd
      rw [hd]; push_cast; linear_combination (-1 : ℝ) * h3
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨(n - i) % n, Nat.mod_lt _ hn', (key i _ ?_).symm⟩
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.mod_add_mod, Nat.sub_add_cancel hi.le, Nat.mod_self]
    · rintro ⟨k, hk, rfl⟩
      refine ⟨(n - k) % n, Nat.mod_lt _ hn', key _ k ?_⟩
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod_mod, Nat.add_sub_of_le hk.le, Nat.mod_self]

/-- If `S` is regular (`IsRegular S`), then its image under `F.toLocal` is regular. This is the forward direction only: the empty set is handled separately, and otherwise the witness polygon is transported by `regular_image`, with its radius scaled by `F.scale` and its starting angle shifted by `α + F.R.det * φ` for `α` from `frame_angle_exists`. -/
theorem isRegular_frame_mp (F : Frame) (S : Finset P) (h : IsRegular S) :
    IsRegular (S.image F.toLocal) := by
  obtain ⟨o, ρ, φ, hρ, hS⟩ := h
  have hcard : (S.image F.toLocal).card = S.card :=
    Finset.card_image_of_injective _ (frame_injective F)
  by_cases hn : S.card = 0
  · rw [Finset.card_eq_zero.1 hn, Finset.image_empty]
    exact ⟨o, 1, 0, one_pos, by simp⟩
  obtain ⟨α, hc, hs⟩ := frame_angle_exists F
  refine ⟨F.toLocal o, F.scale * ρ, α + F.R.det * φ, mul_pos F.scale_pos hρ, ?_⟩
  rw [hcard]
  conv_lhs => rw [hS]
  exact regular_image F hc hs o ρ φ hn

/-- If `S` is pre-regular (`IsPreRegular S`), then its image under `F.toLocal` is pre-regular. This is the forward direction only: the marked supporting polygon is transported by `marked_frame`, and the non-vanishing cardinality needed there is supplied by `hpos`, preserved because `F.toLocal` is injective. -/
theorem isPreRegular_frame_mp (F : Frame) (S : Finset P) (h : IsPreRegular S) :
    IsPreRegular (S.image F.toLocal) := by
  obtain ⟨hpos, o, ρ, φ, p, hM⟩ := h
  obtain ⟨φ', p', hM', -⟩ := marked_frame F hM hpos.ne'
  refine ⟨?_, F.toLocal o, F.scale * ρ, φ', p', hM'⟩
  rw [Finset.card_image_of_injective _ (frame_injective F)]
  exact hpos

theorem matchDest_frame_mp (F : Frame) {S : Finset P} {x : P} (hx : x ∈ S) {v : P}
    (hv : v ∈ matchDest S x) : F.toLocal v ∈ matchDest (S.image F.toLocal) (F.toLocal x) := by
  simp only [matchDest, Set.mem_ofPred_eq] at hv ⊢
  obtain ⟨o, ρ, φ, p, j, hM, hxs, hvv, hy⟩ := hv
  have hinj := frame_injective F
  obtain ⟨φ', p', hM', hmatch⟩ := marked_frame F hM (Finset.card_ne_zero_of_mem hx)
  obtain ⟨j', hE⟩ := hmatch j
  refine ⟨F.toLocal o, F.scale * ρ, φ', p', j', hM', ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, (seg_of_ends F hE).1]
    exact Set.mem_image_of_mem _ hxs
  · rw [Finset.card_image_of_injective _ hinj]
    unfold EdgeEnds at hE
    rcases hE with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hvv with rfl | rfl
    · exact Or.inl h1
    · exact Or.inr h2
    · exact Or.inr h1
    · exact Or.inl h2
  · intro y hy'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy'
    intro hzs
    rw [frame_segment, hinj.mem_set_image] at hzs
    rw [hy z hz hzs]

theorem isRegular_frame (F : Frame) (S : Finset P) :
    IsRegular (S.image F.toLocal) ↔ IsRegular S := by
  refine ⟨fun h => ?_, isRegular_frame_mp F S⟩
  have h' := isRegular_frame_mp (invFrame F) _ h
  rwa [image_invFrame] at h'

theorem isPreRegular_frame (F : Frame) (S : Finset P) :
    IsPreRegular (S.image F.toLocal) ↔ IsPreRegular S := by
  refine ⟨fun h => ?_, isPreRegular_frame_mp F S⟩
  have h' := isPreRegular_frame_mp (invFrame F) _ h
  rwa [image_invFrame] at h'

theorem matchDest_frame (F : Frame) {S : Finset P} {x : P} (hx : x ∈ S) :
    matchDest (S.image F.toLocal) (F.toLocal x) = F.toLocal '' matchDest S x := by
  ext y
  constructor
  · intro hy
    have h := matchDest_frame_mp (invFrame F) (Finset.mem_image_of_mem F.toLocal hx) hy
    rw [image_invFrame, invFrame_toLocal] at h
    exact ⟨_, h, toLocal_invFrame F y⟩
  · rintro ⟨v, hv, rfl⟩
    exact matchDest_frame_mp F hx hv

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
