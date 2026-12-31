module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedGap
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01

@[expose] public section

/-!
# Rotational and reflection classes of all-SEC sets

Flocchini2017Uniform, §4.1, pp. 22–28. Supporting lemmas for task #1011.

Proof notes. The clockwise angle sequences of the points of `S` are the cyclic shifts of one
list (`ucf_alpha_rot`, Shared/Helpers01.lean), so one match `α^(y) = β^(x)` makes the sets of `α`- and `β`-sequences
equal (`lcl_img_eq`), hence `alphaMin = betaMin` (`lcl_min_eq`). On SEC an equality of angle
sequences gives a rotation (`lcl_rot_img`) or a reflection (`lcl_ref_img`) of `S` onto itself; a
reflection matrix is the reflection in a line (`lcl_ref_axis`, `mlgRef_reflect`). A nontrivial
rotation preserves every analogy class (`mu_frame`) and fixes only the zero vector, so it cannot
preserve a nonempty set in a strict half-plane: the sum of the relative positions would be a
nonzero fixed vector. In the Bi-aperiodic case averaging a half-plane direction with its mirror
image gives a direction on the axis (`lcl_bi_side`); a pair of points outside the open half-plane
is consecutive (`lcl_pair_consec`).

| Source | Lean name | Status |
| --- | --- | --- |
| Obs. 4.1.2, p. 22 | `lcl_uni_class`, `lcl_bi_axis` | PROVED |
| Prop. 4.1.11, p. 24 | `lcl_periodic_movable` | PROVED |
| Prop. 4.1.18, pp. 27–28, Bi-aperiodic geometry | `lcl_bi_nonmovable_shape` | PROVED |
| helpers (frames, axis, half-plane pairs; cyclic shifts `ucf_*` imported from Shared/Helpers01.lean, aliases `lcl_seq_mul`, `lcl_alpha_rot` kept for other files) | `lcl_rev_rot`, `lcl_img_eq`, `lcl_min_eq`, `lcl_mu_cases`, `lcl_close`, `lcl_rot_img`, `lcl_ref_img`, `lcl_ref_axis`, `lcl_pair_consec`, `lcl_bi_side` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Alias of `ucf_seq_mul`, kept for the files that still use this name. -/
alias lcl_seq_mul := ucf_seq_mul


/-- Alias of `ucf_alpha_rot`, kept for the files that still use this name. -/
alias lcl_alpha_rot := ucf_alpha_rot

/-- Rotating the reversed clockwise angle sequence of `x` by `i` gives the counterclockwise angle sequence of the point `cwSeq S x (S.card - i % S.card)`. `hC` says `S` is not co-radial, so the clockwise ordering used by `alphaSeq` is well behaved; `hx` puts the starting point `x` in `S`. The index is reduced modulo `S.card` because a clockwise walk around `S` returns to its start after `S.card` steps. -/
theorem lcl_rev_rot {S : Finset P} (hC : ¬ IsCoRadial S) {x : P} (hx : x ∈ S) (i : ℕ) :
    (alphaSeq S x).reverse.rotate i = betaSeq S (cwSeq S x (S.card - i % S.card)) := by
  have hl : (alphaSeq S x).length = S.card := List.length_ofFn
  rw [List.rotate_reverse, hl, betaSeq, ucf_alpha_rot hC hx]

/-- One match `α^(y) = β^(x)` makes the sets of `α`- and `β`-sequences equal. -/
theorem lcl_img_eq {S : Finset P} (hC : ¬ IsCoRadial S) {x y : P} (hx : x ∈ S) (hy : y ∈ S)
    (h : alphaSeq S y = betaSeq S x) : S.image (alphaSeq S) = S.image (betaSeq S) := by
  ext L
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨i, -, rfl⟩ := ucf_seq_surj hC hy hz
    refine ⟨cwSeq S x (S.card - i % S.card), fc_seq_mem hx _, ?_⟩
    rw [ucf_alpha_rot hC hy, h]
    exact (lcl_rev_rot hC hx i).symm
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨i, -, rfl⟩ := ucf_seq_surj hC hx hz
    refine ⟨cwSeq S y (S.card - i % S.card), fc_seq_mem hy _, ?_⟩
    have h' : alphaSeq S x = (alphaSeq S y).reverse := by
      rw [h, betaSeq, List.reverse_reverse]
    have := lcl_rev_rot hC hy i
    rw [← h'] at this
    show _ = (alphaSeq S (cwSeq S x i)).reverse
    rw [ucf_alpha_rot hC hx, this, betaSeq, List.reverse_reverse]

/-- If `S` is nonempty and the sets of clockwise angle sequences `S.image (alphaSeq S)` and counterclockwise angle sequences `S.image (betaSeq S)` are equal, then their lexicographic minima `alphaMin S` and `betaMin S` are equal. The minima are taken over the same image set, so they coincide. -/
theorem lcl_min_eq {S : Finset P} (hne : S.Nonempty)
    (h : S.image (alphaSeq S) = S.image (betaSeq S)) : alphaMin S = betaMin S := by
  unfold alphaMin betaMin
  rw [dite_eq_left hne, dite_eq_left hne]
  have key : ∀ (A B : Finset (List ℝ)) (hA : A.Nonempty) (hB : B.Nonempty), A = B →
      A.min' hA = B.min' hB := by
    rintro A B hA hB rfl
    rfl
  exact key _ _ _ _ h

/-- The angle sequence `mu S z` is by definition the lexicographically smaller of `alphaSeq S z` and `betaSeq S z`, so it is one of the two: `alphaSeq S z` when `alphaSeq S z ≤ betaSeq S z`, and `betaSeq S z` otherwise. No hypothesis on `S` or `z` is needed. -/
theorem lcl_mu_cases (S : Finset P) (z : P) : mu S z = alphaSeq S z ∨ mu S z = betaSeq S z := by
  unfold mu
  rcases le_total (alphaSeq S z) (betaSeq S z) with h | h
  · exact Or.inl (min_eq_left h)
  · exact Or.inr (min_eq_right h)

/-- A Valid Uni-aperiodic set has singleton analogy classes, including off-SEC inputs. -/
theorem lcl_uni_class {S : Finset P} (hS : IsValid S) (hU : IsUniAperiodic S) {x : P}
    (hx : x ∈ S) : analogyClass S x = {x} := by
  have hC := hS.2.1
  have hinj : Set.InjOn (alphaSeq S) S := Finset.card_image_iff.mp hU.1
  have cross : ∀ a ∈ S, ∀ b ∈ S, alphaSeq S a ≠ betaSeq S b := fun a ha b hb h =>
    hU.2 (lcl_min_eq ⟨a, ha⟩ (lcl_img_eq hC hb ha h))
  ext y
  simp only [analogyClass, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hy, hmu⟩
    rcases lcl_mu_cases S y with h1 | h1 <;> rcases lcl_mu_cases S x with h2 | h2
    · exact hinj hy hx (by rw [← h1, ← h2]; exact hmu)
    · exact (cross y hy x hx (by rw [← h1, ← h2]; exact hmu)).elim
    · exact (cross x hx y hy (by rw [← h1, ← h2]; exact hmu.symm)).elim
    · exact hinj hy hx (List.reverse_injective (by
        show betaSeq S y = betaSeq S x
        rw [← h1, ← h2]; exact hmu))
  · rintro rfl
    exact ⟨hx, rfl⟩

/-- On SEC, a frame fixing the centre and carrying `x` to `y` with the right `α`-sequence at
`y` maps the set onto itself. -/
theorem lcl_close {A : Finset P} (hA : IsValid A) (hsec : ∀ z ∈ A, OnSEC A z) {x y : P}
    (hx : x ∈ A) (hy : y ∈ A) (R : Matrix (Fin 2) (Fin 2) ℝ) (hR : R.transpose * R = 1)
    (hFx : (mlgFrame (center A) R hR).toLocal x = y)
    (hal : alphaSeq (A.image (mlgFrame (center A) R hR).toLocal) y = alphaSeq A y) :
    A.image (mlgFrame (center A) R hR).toLocal = A := by
  have hne : A.Nonempty := ⟨x, hx⟩
  have hC := hA.2.1
  have hH := hA.2.2.1
  set F := mlgFrame (center A) R hR with hF
  have hcc : F.toLocal (center A) = center A := mlgFrame_center _ _ _
  have hcF : center (A.image F.toLocal) = center A := by rw [center_frame F hne, hcc]
  have hd : ∀ z, ‖F.toLocal z - center A‖ = ‖z - center A‖ := by
    intro z
    calc ‖F.toLocal z - center A‖ = dist (F.toLocal z) (F.toLocal (center A)) := by
          rw [hcc, dist_eq_norm]
      _ = ‖z - center A‖ := by
          rw [frame_dist, dist_eq_norm, show F.scale = 1 from rfl, one_mul]
  exact mlg_same_alpha (ρ := radius A) hcF hC ((isCoRadial_frame F hne).not.2 hC) hH
    ((isHalfDisk_frame F hne).not.2 hH)
    (fun z hz => by rw [← dist_eq_norm]; exact hsec z hz)
    (fun z hz => by
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hz
      rw [hd, ← dist_eq_norm]; exact hsec z' hz')
    (Finset.card_image_of_injective _ (frame_injective F)) (by have := hA.1; omega) hy
    (by rw [← hFx]; exact Finset.mem_image_of_mem _ hx) hal

/-- The rotation about `center A` carrying `x` to `y` maps the valid, all-on-SEC set `A` onto itself. `hsec` says every point of `A` lies on the smallest enclosing circle of `A`; `hs` says `x` is not at the centre, so the rotation `mlgRot (x - center A) (y - center A)` is defined; `hw` gives `y` the same squared distance from `center A` as `x`, so that rotation is orthogonal; and `he` says `x` and `y` induce the same clockwise angle sequence, which is what makes the rotated set equal to `A`. -/
theorem lcl_rot_img {A : Finset P} (hA : IsValid A) (hsec : ∀ z ∈ A, OnSEC A z) {x y : P}
    (hx : x ∈ A) (hy : y ∈ A) (hs : dot (x - center A) (x - center A) ≠ 0)
    (hw : dot (y - center A) (y - center A) = dot (x - center A) (x - center A))
    (he : alphaSeq A x = alphaSeq A y) :
    A.image (mlgFrame (center A) (mlgRot (x - center A) (y - center A))
      (mlgRot_orth hs hw)).toLocal = A := by
  have hne : A.Nonempty := ⟨x, hx⟩
  have hFx := mlgRot_apply hs hw
  refine lcl_close hA hsec hx hy _ _ hFx ?_
  have := alphaSeq_frame (mlgFrame (center A) (mlgRot (x - center A) (y - center A))
    (mlgRot_orth hs hw)) hne hA.2.1 hx
  rw [ite_eq_left (show 0 < (mlgFrame (center A) _ (mlgRot_orth hs hw)).R.det from
    mlgRot_det hs hw), hFx] at this
  rw [this, he]

/-- The reflection in a line through `center A` carrying `x` to `y` (see `lcl_ref_axis`) maps the valid, all-on-SEC set `A` onto itself. `hsec` says every point of `A` lies on the smallest enclosing circle of `A`; `hs` says `x` is not at the centre, so the reflection `mlgRef (x - center A) (y - center A)` is defined; `hw` gives `y` the same squared distance from `center A` as `x`, so that reflection is orthogonal; and `he` says the counterclockwise angle sequence of `x` equals the clockwise angle sequence of `y`, which is what makes the reflected set equal to `A`. -/
theorem lcl_ref_img {A : Finset P} (hA : IsValid A) (hsec : ∀ z ∈ A, OnSEC A z) {x y : P}
    (hx : x ∈ A) (hy : y ∈ A) (hs : dot (x - center A) (x - center A) ≠ 0)
    (hw : dot (y - center A) (y - center A) = dot (x - center A) (x - center A))
    (he : betaSeq A x = alphaSeq A y) :
    A.image (mlgFrame (center A) (mlgRef (x - center A) (y - center A))
      (mlgRef_orth hs hw)).toLocal = A := by
  have hne : A.Nonempty := ⟨x, hx⟩
  have hFx := mlgRef_apply hs hw
  refine lcl_close hA hsec hx hy _ _ hFx ?_
  have := alphaSeq_frame (mlgFrame (center A) (mlgRef (x - center A) (y - center A))
    (mlgRef_orth hs hw)) hne hA.2.1 hx
  rw [ite_eq_right (show ¬ 0 < (mlgFrame (center A) _ (mlgRef_orth hs hw)).R.det from
    mlgRef_det hs hw), hFx] at this
  rw [this, he]

/-- The reflection matrix carrying `u` to `w` is the reflection in a line. -/
theorem lcl_ref_axis {u w : P} (hs : dot u u ≠ 0) (hw : dot w w = dot u u) :
    ∃ v : P, dot v v ≠ 0 ∧ mlgRef v v = mlgRef u w := by
  by_cases h : u + w = 0
  · have h0 : w.ofLp 0 = -u.ofLp 0 := by
      have := congrArg (fun z : P => z.ofLp 0) h
      simp at this; linarith
    have h1 : w.ofLp 1 = -u.ofLp 1 := by
      have := congrArg (fun z : P => z.ofLp 1) h
      simp at this; linarith
    refine ⟨WithLp.toLp 2 ![-(u.ofLp 1), u.ofLp 0], ?_, ?_⟩
    · have e : dot (WithLp.toLp 2 ![-(u.ofLp 1), u.ofLp 0] : P)
          (WithLp.toLp 2 ![-(u.ofLp 1), u.ofLp 0]) = dot u u := by
        simp [dot]; ring
      rw [e]; exact hs
    · have e : dot (WithLp.toLp 2 ![-(u.ofLp 1), u.ofLp 0] : P)
          (WithLp.toLp 2 ![-(u.ofLp 1), u.ofLp 0]) = dot u u := by
        simp [dot]; ring
      unfold mlgRef secRef
      rw [e, h0, h1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      congr 1; ring_nf
  · set v := u + w with hv
    have hv0 : v.ofLp 0 = u.ofLp 0 + w.ofLp 0 := by simp [hv]
    have hv1 : v.ofLp 1 = u.ofLp 1 + w.ofLp 1 := by simp [hv]
    have hvv : dot v v ≠ 0 := by
      intro h0
      apply h
      unfold dot at h0
      exact mlg_pt_ext (by simp; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)])
        (by simp; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)])
    refine ⟨v, hvv, ?_⟩
    have hw' := hw
    unfold dot at hw'
    have eP : (v.ofLp 0 * v.ofLp 0 - v.ofLp 1 * v.ofLp 1) / dot v v =
        (u.ofLp 0 * w.ofLp 0 - u.ofLp 1 * w.ofLp 1) / dot u u := by
      rw [div_eq_div_iff hvv hs]
      unfold dot
      rw [hv0, hv1]
      linear_combination (-(u.ofLp 0) ^ 2 - u.ofLp 0 * w.ofLp 0 + u.ofLp 1 ^ 2 +
        u.ofLp 1 * w.ofLp 1) * hw'
    have eQ : (v.ofLp 1 * v.ofLp 0 + v.ofLp 0 * v.ofLp 1) / dot v v =
        (u.ofLp 1 * w.ofLp 0 + u.ofLp 0 * w.ofLp 1) / dot u u := by
      rw [div_eq_div_iff hvv hs]
      unfold dot
      rw [hv0, hv1]
      linear_combination (-2 * u.ofLp 0 * u.ofLp 1 - u.ofLp 0 * w.ofLp 1 -
        u.ofLp 1 * w.ofLp 0) * hw'
    unfold mlgRef secRef
    rw [eP, eQ]

/-- If every point of `S` but `p` and `q` lies in a strict half-plane through the centre and
`p`, `q` do not, then `p` and `q` are consecutive. -/
theorem lcl_pair_consec {S : Finset P} (hS : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    {p q : P} (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) {d : P}
    (hd : ∀ x ∈ S, x ≠ p → x ≠ q → 0 < dot d (x - center S))
    (hpn : dot d (p - center S) ≤ 0) (hqn : dot d (q - center S) ≤ 0) :
    Consecutive S p q := by
  have hr := ft_radius_pos hS
  have hC := hS.2.1
  have hpi := Real.pi_pos
  have hqE : q ∈ S.erase p := Finset.mem_erase.2 ⟨hpq.symm, hq⟩
  have hpE : p ∈ S.erase q := Finset.mem_erase.2 ⟨hpq, hp⟩
  have hd0 : d ≠ 0 := by
    rintro rfl
    obtain ⟨z, hz⟩ : ((S.erase p).erase q).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hqE, Finset.card_erase_of_mem hp]
      have := hS.1; omega
    have hzq := Finset.ne_of_mem_erase hz
    have hz' := Finset.mem_of_mem_erase hz
    have := hd z (Finset.mem_of_mem_erase hz') (Finset.ne_of_mem_erase hz') hzq
    simp [dot] at this
  obtain ⟨α, hα0, hα2, harc⟩ := lcl_arc (argAt (center S) p - argAt 0 d)
  have hP : ∀ x ∈ S, 0 < dot d (x - center S) ↔
      ((α < cw (center S) p x ∧ cw (center S) p x < α + Real.pi) ∨
        cw (center S) p x < α - Real.pi) := by
    intro x hx
    rw [lcl_sign hr hsec hd0 p hx]
    exact harc _ (fc_cw_mem _ _ _).1 (fc_cw_mem _ _ _).2
  have hα : α ≤ Real.pi := by
    by_contra h
    push Not at h
    exact absurd ((hP p hp).2 (Or.inr (by rw [fc_cw_self]; linarith))) (not_lt.2 hpn)
  have hpos : ∀ x ∈ S, x ≠ p → x ≠ q →
      α < cw (center S) p x ∧ cw (center S) p x < α + Real.pi := by
    intro x hx hxp hxq
    rcases (hP x hx).1 (hd x hx hxp hxq) with h | h
    · exact h
    · exfalso; linarith [(fc_cw_mem (center S) p x).1]
  have mq := fc_cw_mem (center S) p q
  have hqn' : ¬ ((α < cw (center S) p q ∧ cw (center S) p q < α + Real.pi) ∨
      cw (center S) p q < α - Real.pi) := fun h => absurd ((hP q hq).2 h) (not_lt.2 hqn)
  refine ⟨hpq, ?_⟩
  rcases le_or_gt (cw (center S) p q) α with hcase | hcase
  · left
    apply fc_next_eq hC hqE
    intro z hz
    have hzp := Finset.ne_of_mem_erase hz
    have hzS := Finset.mem_of_mem_erase hz
    by_cases hzq : z = q
    · subst hzq; exact le_refl _
    · linarith [(hpos z hzS hzp hzq).1]
  · right
    have hq2 : α + Real.pi ≤ cw (center S) p q := by
      by_contra h
      push Not at h
      exact hqn' (Or.inl ⟨hcase, h⟩)
    apply fc_next_eq hC hpE
    intro z hz
    have hzq := Finset.ne_of_mem_erase hz
    have hzS := Finset.mem_of_mem_erase hz
    by_cases hzp : z = p
    · subst hzp; exact le_refl _
    · have h1 := hpos z hzS hzp hzq
      have mz := fc_cw_mem (center S) p z
      rw [fc_cw_trans (center S) p q p, fc_cw_self, zero_sub,
        fc_tm_neg (d := -cw (center S) p q) (by linarith) (by linarith),
        fc_cw_trans (center S) p q z,
        fc_tm_neg (d := cw (center S) p z - cw (center S) p q) (by linarith) (by linarith)]
      linarith

/-- A nontrivial clockwise period makes all proper classes movable on SEC. -/
theorem lcl_periodic_movable {S : Finset P} (hS : IsValid S)
    (hsec : ∀ x ∈ S, OnSEC S x) (hper : period S < S.card) (hclasses : 1 < numClasses S)
    {x : P} (hx : x ∈ S) : IsMovable S (analogyClass S x) := by
  have hne : S.Nonempty := ⟨x, hx⟩
  have hC := hS.2.1
  have hr := ft_radius_pos hS
  obtain ⟨y, hy, z, hz, hyz, hal⟩ :
      ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ alphaSeq S y = alphaSeq S z := by
    by_contra hno
    have hinj : Set.InjOn (alphaSeq S) S := fun a ha b hb h =>
      by_contra fun hab => hno ⟨a, ha, b, hb, hab, h⟩
    have := Finset.card_image_iff.mpr hinj
    unfold period at hper
    omega
  have hdd : ∀ w ∈ S, dot (w - center S) (w - center S) = radius S ^ 2 := by
    intro w hw
    rw [← ucf_norm_sq, ← dist_eq_norm]
    exact congrArg (· ^ 2) (hsec w hw)
  have hs : dot (y - center S) (y - center S) ≠ 0 := by rw [hdd y hy]; positivity
  have hw : dot (z - center S) (z - center S) = dot (y - center S) (y - center S) := by
    rw [hdd y hy, hdd z hz]
  obtain ⟨F, hF⟩ : ∃ F : Frame, F = mlgFrame (center S) (mlgRot (y - center S) (z - center S))
      (mlgRot_orth hs hw) := ⟨_, rfl⟩
  have hFS : S.image F.toLocal = S := by rw [hF]; exact lcl_rot_img hS hsec hy hz hs hw hal
  have hFy : F.toLocal y = z := by rw [hF]; exact mlgRot_apply hs hw
  have hmuF : ∀ w ∈ S, mu S (F.toLocal w) = mu S w := by
    intro w hw'
    have := mu_frame F hne hC hw'
    rwa [hFS] at this
  obtain ⟨w0, hw0, hmw0⟩ : ∃ w ∈ S, mu S w ≠ mu S x := by
    by_contra hno
    have hsub : S.image (mu S) ⊆ {mu S x} := by
      intro L hL
      obtain ⟨w, hw', rfl⟩ := Finset.mem_image.1 hL
      exact Finset.mem_singleton.2 (by_contra fun h => hno ⟨w, hw', h⟩)
    have := Finset.card_le_card hsub
    unfold numClasses at hclasses
    simp only [Finset.card_singleton] at this
    omega
  have hmemC : ∀ w, w ∈ analogyClass S x ↔ w ∈ S ∧ mu S w = mu S x := fun w => Finset.mem_filter
  have hproper : analogyClass S x ≠ S := by
    intro h
    have : w0 ∈ analogyClass S x := by rw [h]; exact hw0
    exact hmw0 ((hmemC w0).1 this).2
  have hcls : IsAnalogyClass S (analogyClass S x) := ⟨x, hx, rfl⟩
  by_contra hnm
  obtain ⟨d, hd⟩ := (lcl_nonmovable_halfplane hS hsec hcls hproper).1 hnm
  have hTmem : ∀ w, w ∈ S \ analogyClass S x ↔ w ∈ S ∧ mu S w ≠ mu S x := by
    intro w
    rw [Finset.mem_sdiff, hmemC]
    tauto
  have hTimg : (S \ analogyClass S x).image F.toLocal = S \ analogyClass S x := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨w, hw', rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨hwS, hwm⟩ := (hTmem w).1 hw'
      refine (hTmem _).2 ⟨?_, by rw [hmuF w hwS]; exact hwm⟩
      rw [← hFS]
      exact Finset.mem_image_of_mem _ hwS
    · rw [Finset.card_image_of_injective _ (frame_injective F)]
  have hTne : (S \ analogyClass S x).Nonempty := ⟨w0, (hTmem w0).2 ⟨hw0, hmw0⟩⟩
  have hsum : ∀ g : P → ℝ, ∑ u ∈ S \ analogyClass S x, g (F.toLocal u) =
      ∑ u ∈ S \ analogyClass S x, g u := by
    intro g
    conv_rhs => rw [← hTimg]
    rw [Finset.sum_image (fun a _ b _ h => frame_injective F h)]
  obtain ⟨W0, hW0⟩ : ∃ W, W = ∑ u ∈ S \ analogyClass S x, (u.ofLp 0 - (center S).ofLp 0) :=
    ⟨_, rfl⟩
  obtain ⟨W1, hW1⟩ : ∃ W, W = ∑ u ∈ S \ analogyClass S x, (u.ofLp 1 - (center S).ofLp 1) :=
    ⟨_, rfl⟩
  obtain ⟨a, h00⟩ : ∃ a, mlgRot (y - center S) (z - center S) 0 0 = a := ⟨_, rfl⟩
  obtain ⟨b, h10⟩ : ∃ b, mlgRot (y - center S) (z - center S) 1 0 = b := ⟨_, rfl⟩
  have h01 : mlgRot (y - center S) (z - center S) 0 1 = -b := by rw [← h10]; simp [mlgRot, secRot]
  have h11 : mlgRot (y - center S) (z - center S) 1 1 = a := by rw [← h00]; simp [mlgRot, secRot]
  have e0 : W0 = a * W0 + -b * W1 := by
    have := hsum (fun u => u.ofLp 0 - (center S).ofLp 0)
    simp only [hF, mlgFrame_apply0, add_sub_cancel_left, h00, h01] at this
    rw [hW0, hW1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact this.symm
  have e1 : W1 = b * W0 + a * W1 := by
    have := hsum (fun u => u.ofLp 1 - (center S).ofLp 1)
    simp only [hF, mlgFrame_apply1, add_sub_cancel_left, h10, h11] at this
    rw [hW0, hW1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact this.symm
  have hpos : 0 < d.ofLp 0 * W0 + d.ofLp 1 * W1 := by
    have := Finset.sum_pos (fun u hu => hd u hu) hTne
    convert this using 1
    rw [hW0, hW1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    simp [dot]
  have h1 : ((a - 1) ^ 2 + b ^ 2) * W0 = 0 := by
    linear_combination (-(a - 1)) * e0 + (-b) * e1
  have h2 : ((a - 1) ^ 2 + b ^ 2) * W1 = 0 := by
    linear_combination b * e0 - (a - 1) * e1
  have hab : (a - 1) ^ 2 + b ^ 2 = 0 := by
    rcases eq_or_ne W0 0 with h0 | h0
    · rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · rw [h0, h] at hpos; simp at hpos
    · exact (mul_eq_zero.1 h1).resolve_right h0
  have ha : a = 1 := by nlinarith [sq_nonneg (a - 1), sq_nonneg b]
  have hb : b = 0 := by nlinarith [sq_nonneg (a - 1), sq_nonneg b]
  apply hyz
  have hz0 : z.ofLp 0 = (center S).ofLp 0 + (a * (y.ofLp 0 - (center S).ofLp 0) +
      -b * (y.ofLp 1 - (center S).ofLp 1)) := by
    rw [← hFy, hF, mlgFrame_apply0, h00, h01]
  have hz1 : z.ofLp 1 = (center S).ofLp 1 + (b * (y.ofLp 0 - (center S).ofLp 0) +
      a * (y.ofLp 1 - (center S).ofLp 1)) := by
    rw [← hFy, hF, mlgFrame_apply1, h10, h11]
  rw [ha, hb] at hz0 hz1
  exact mlg_pt_ext (by linarith) (by linarith)

/-- The reflection in an axis of a Bi-aperiodic set gives the whole orbit of each point. -/
theorem lcl_bi_axis {S : Finset P} (hS : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    (hB : IsBiAperiodic S) :
    ∃ v : P, IsAxis S v ∧
      ∀ x ∈ S, analogyClass S x = {x, reflect (center S) v x} := by
  have hne : S.Nonempty := Finset.card_pos.1 (by have := hS.1; omega)
  have hC := hS.2.1
  have hr := ft_radius_pos hS
  have hinj : Set.InjOn (alphaSeq S) S := Finset.card_image_iff.mp hB.1
  have hdd : ∀ w ∈ S, dot (w - center S) (w - center S) = radius S ^ 2 := by
    intro w hw
    rw [← ucf_norm_sq, ← dist_eq_norm]
    exact congrArg (· ^ 2) (hsec w hw)
  obtain ⟨y0, hy0, hya⟩ : ∃ y ∈ S, alphaSeq S y = alphaMin S := by
    obtain ⟨y, hy, h⟩ := Finset.mem_image.1 (Finset.min'_mem (S.image (alphaSeq S)) (hne.image _))
    exact ⟨y, hy, by rw [h, alphaMin, dite_eq_left hne]⟩
  obtain ⟨x0, hx0, hxb⟩ : ∃ x ∈ S, betaSeq S x = betaMin S := by
    obtain ⟨y, hy, h⟩ := Finset.mem_image.1 (Finset.min'_mem (S.image (betaSeq S)) (hne.image _))
    exact ⟨y, hy, by rw [h, betaMin, dite_eq_left hne]⟩
  have he : betaSeq S x0 = alphaSeq S y0 := by rw [hxb, hya, hB.2]
  have hs : dot (x0 - center S) (x0 - center S) ≠ 0 := by rw [hdd x0 hx0]; positivity
  have hw : dot (y0 - center S) (y0 - center S) = dot (x0 - center S) (x0 - center S) := by
    rw [hdd y0 hy0, hdd x0 hx0]
  obtain ⟨F, hF⟩ : ∃ F : Frame, F = mlgFrame (center S)
      (mlgRef (x0 - center S) (y0 - center S)) (mlgRef_orth hs hw) := ⟨_, rfl⟩
  have hFS : S.image F.toLocal = S := by rw [hF]; exact lcl_ref_img hS hsec hx0 hy0 hs hw he
  obtain ⟨v, hv0, hvR⟩ := lcl_ref_axis hs hw
  have hFv : ∀ z, F.toLocal z = reflect (center S) v z := by
    intro z
    rw [hF, ← mlgRef_reflect hv0 z, mlgFrame_apply, mlgFrame_apply, hvR]
  have hv : v ≠ 0 := by
    rintro rfl
    simp [dot] at hv0
  have hax : IsAxis S v := by
    refine ⟨hv, ?_⟩
    conv_rhs => rw [← hFS]
    exact Finset.image_congr (fun z _ => (hFv z).symm)
  have hRS : ∀ w ∈ S, reflect (center S) v w ∈ S := by
    intro w hw'
    rw [← hFv, ← hFS]
    exact Finset.mem_image_of_mem _ hw'
  have hmuR : ∀ w ∈ S, mu S (reflect (center S) v w) = mu S w := by
    intro w hw'
    have := mu_frame F hne hC hw'
    rwa [hFS, hFv] at this
  have hdet : ¬ 0 < F.R.det := by rw [hF]; exact mlgRef_det hs hw
  have halR : ∀ w ∈ S, alphaSeq S (reflect (center S) v w) = betaSeq S w := by
    intro w hw'
    have := alphaSeq_frame F hne hC hw'
    rwa [ite_eq_right hdet, hFS, hFv] at this
  refine ⟨v, hax, fun w hw' => ?_⟩
  have hRw := hRS w hw'
  ext y
  simp only [analogyClass, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hy, hmu⟩
    rcases lcl_mu_cases S y with h1 | h1 <;> rcases lcl_mu_cases S w with h2 | h2
    · exact Or.inl (hinj hy hw' (by rw [← h1, ← h2]; exact hmu))
    · exact Or.inr (hinj hy hRw (by rw [halR w hw', ← h1, ← h2]; exact hmu))
    · refine Or.inr (hinj hy hRw ?_)
      have e : betaSeq S y = alphaSeq S w := by rw [← h1, ← h2]; exact hmu
      rw [halR w hw']
      unfold betaSeq at e ⊢
      rw [← e, List.reverse_reverse]
    · exact Or.inl (hinj hy hw' (List.reverse_injective (by
        show betaSeq S y = betaSeq S w
        rw [← h1, ← h2]; exact hmu)))
  · rintro (rfl | rfl)
    · exact ⟨hw', rfl⟩
    · exact ⟨hRw, hmuR w hw'⟩

/-- For a Bi-aperiodic axis `v`, a non-movable class lies on the non-positive side of a multiple
of `v` and the rest of the set strictly on its positive side. -/
theorem lcl_bi_side {S : Finset P} (hS : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x) {v : P}
    (hax : IsAxis S v) (hcl : ∀ x ∈ S, analogyClass S x = {x, reflect (center S) v x})
    {x : P} (hx : x ∈ S) (hnm : ¬ IsMovable S (analogyClass S x)) :
    ∃ t : ℝ, (∀ z ∈ S, z ∉ analogyClass S x → 0 < t * dot v (z - center S)) ∧
      ∀ z ∈ analogyClass S x, t * dot v (z - center S) ≤ 0 := by
  have hne : S.Nonempty := ⟨x, hx⟩
  have hvv : dot v v ≠ 0 := by
    intro h0
    apply hax.1
    unfold dot at h0
    exact mlg_pt_ext (by simp; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)])
      (by simp; nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)])
  have hrc : ∀ z (i : Fin 2), (reflect (center S) v z - center S).ofLp i =
      (2 * dot (z - center S) v / dot v v) * v.ofLp i - (z.ofLp i - (center S).ofLp i) := by
    intro z i
    simp [reflect]
    ring
  have hsub : ∀ z (i : Fin 2), (z - center S).ofLp i = z.ofLp i - (center S).ofLp i := by
    intro z i; simp
  have hI1 : ∀ d z, dot d (z - center S) + dot d (reflect (center S) v z - center S) =
      (2 * dot d v / dot v v) * dot v (z - center S) := by
    intro d z
    rw [show dot d (reflect (center S) v z - center S) =
      d.ofLp 0 * (reflect (center S) v z - center S).ofLp 0 +
        d.ofLp 1 * (reflect (center S) v z - center S).ofLp 1 from rfl, hrc, hrc]
    unfold dot
    simp only [hsub]
    ring
  have hI2 : ∀ z, dot v (reflect (center S) v z - center S) = dot v (z - center S) := by
    intro z
    rw [show dot v (reflect (center S) v z - center S) =
      v.ofLp 0 * (reflect (center S) v z - center S).ofLp 0 +
        v.ofLp 1 * (reflect (center S) v z - center S).ofLp 1 from rfl, hrc, hrc]
    have hk : 2 * dot (z - center S) v / dot v v * dot v v = 2 * dot (z - center S) v :=
      div_mul_cancel₀ _ hvv
    unfold dot at hk ⊢
    simp only [hsub] at hk ⊢
    linear_combination hk
  have hcard : (analogyClass S x).card ≤ 2 := by
    rw [hcl x hx]
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hproper : analogyClass S x ≠ S := by
    intro h
    have := hS.1
    rw [h] at hcard
    omega
  obtain ⟨d, hd⟩ := (lcl_nonmovable_halfplane hS hsec ⟨x, hx, rfl⟩ hproper).1 hnm
  have hRS : ∀ w ∈ S, reflect (center S) v w ∈ S := by
    intro w hw'
    have := Finset.mem_image_of_mem (reflect (center S) v) hw'
    rwa [hax.2] at this
  refine ⟨2 * dot d v / dot v v, ?pos, ?_⟩
  case pos =>
    intro z hz hzC
    rw [← hI1]
    have hRz : reflect (center S) v z ∉ analogyClass S x := by
      intro h
      apply hzC
      have hm : mu S (reflect (center S) v z) = mu S z := by
        have : reflect (center S) v z ∈ analogyClass S z := by
          rw [hcl z hz]; simp
        exact (Finset.mem_filter.1 this).2
      have h' := (Finset.mem_filter.1 h).2
      exact Finset.mem_filter.2 ⟨hz, hm ▸ h'⟩
    exact add_pos (hd z (Finset.mem_sdiff.2 ⟨hz, hzC⟩))
      (hd _ (Finset.mem_sdiff.2 ⟨hRS z hz, hRz⟩))
  · have hpos : ∀ z ∈ S, z ∉ analogyClass S x →
        0 < (2 * dot d v / dot v v) * dot v (z - center S) := by
      intro z hz hzC
      rw [← hI1]
      have hRz : reflect (center S) v z ∉ analogyClass S x := by
        intro h
        apply hzC
        have hm : mu S (reflect (center S) v z) = mu S z := by
          have : reflect (center S) v z ∈ analogyClass S z := by
            rw [hcl z hz]; simp
          exact (Finset.mem_filter.1 this).2
        have h' := (Finset.mem_filter.1 h).2
        exact Finset.mem_filter.2 ⟨hz, hm ▸ h'⟩
      exact add_pos (hd z (Finset.mem_sdiff.2 ⟨hz, hzC⟩))
        (hd _ (Finset.mem_sdiff.2 ⟨hRS z hz, hRz⟩))
    obtain ⟨w, hw, hwd⟩ := lcl_not_all_pos hS.2.2.1 hne ((2 * dot d v / dot v v) • v)
    have hsm : ∀ u, dot ((2 * dot d v / dot v v) • v) u = (2 * dot d v / dot v v) * dot v u := by
      intro u; simp [dot]; ring
    rw [hsm] at hwd
    have hwC : w ∈ analogyClass S x := by
      by_contra h
      exact absurd (hpos w hw h) (not_lt.2 hwd)
    have hxneg : (2 * dot d v / dot v v) * dot v (x - center S) ≤ 0 := by
      rw [hcl x hx, Finset.mem_insert, Finset.mem_singleton] at hwC
      rcases hwC with rfl | rfl
      · exact hwd
      · rwa [hI2] at hwd
    intro z hz
    rw [hcl x hx, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hxneg
    · rwa [hI2]

/-- In the Bi-aperiodic case, a non-movable class is unique and is a singleton or a consecutive
reflection pair. -/
theorem lcl_bi_nonmovable_shape {S : Finset P} (hS : IsValid S)
    (hsec : ∀ x ∈ S, OnSEC S x) (hB : IsBiAperiodic S) {x : P} (hx : x ∈ S)
    (hnm : ¬ IsMovable S (analogyClass S x)) :
    (analogyClass S x = {x} ∨
      ∃ y ∈ S, Consecutive S x y ∧ analogyClass S x = {x, y}) ∧
    ∀ y ∈ S, ¬ IsMovable S (analogyClass S y) → analogyClass S y = analogyClass S x := by
  obtain ⟨v, hax, hcl⟩ := lcl_bi_axis hS hsec hB
  obtain ⟨t, hpos, hneg⟩ := lcl_bi_side hS hsec hax hcl hx hnm
  have hsm : ∀ u, dot (t • v) u = t * dot v u := by
    intro u; simp [dot]; ring
  have hRS : ∀ w ∈ S, reflect (center S) v w ∈ S := by
    intro w hw'
    have := Finset.mem_image_of_mem (reflect (center S) v) hw'
    rwa [hax.2] at this
  have hself : ∀ w ∈ S, w ∈ analogyClass S w := fun w hw => Finset.mem_filter.2 ⟨hw, rfl⟩
  refine ⟨?_, ?_⟩
  · by_cases hrx : reflect (center S) v x = x
    · left
      rw [hcl x hx, hrx]
      simp
    · right
      refine ⟨reflect (center S) v x, hRS x hx, ?_, hcl x hx⟩
      apply lcl_pair_consec hS hsec hx (hRS x hx) (Ne.symm hrx) (d := t • v)
      · intro z hz hzx hzr
        rw [hsm]
        apply hpos z hz
        rw [hcl x hx, Finset.mem_insert, Finset.mem_singleton]
        tauto
      · rw [hsm]; exact hneg x (hself x hx)
      · rw [hsm]
        apply hneg
        rw [hcl x hx]; simp
  · intro y hy hnmy
    obtain ⟨s, hpos', hneg'⟩ := lcl_bi_side hS hsec hax hcl hy hnmy
    by_contra hne
    have hyx : y ∉ analogyClass S x := by
      intro h
      apply hne
      have hm := (Finset.mem_filter.1 h).2
      unfold analogyClass
      rw [hm]
    have hc2 : ∀ w ∈ S, (analogyClass S w).card ≤ 2 := by
      intro w hw
      rw [hcl w hw]
      exact (Finset.card_insert_le _ _).trans (by simp)
    obtain ⟨z, hz, hzx, hzy⟩ : ∃ z ∈ S, z ∉ analogyClass S x ∧ z ∉ analogyClass S y := by
      by_contra hno
      have hsub : S ⊆ analogyClass S x ∪ analogyClass S y := by
        intro z hz
        rw [Finset.mem_union]
        by_contra h
        push Not at h
        exact hno ⟨z, hz, h.1, h.2⟩
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have := hc2 x hx
      have := hc2 y hy
      have := hS.1
      omega
    have h1 := hpos y hy hyx
    have h2 := hneg' y (hself y hy)
    have h3 := hpos z hz hzx
    have h4 := hpos' z hz hzy
    nlinarith [mul_pos h1 h4, mul_nonneg h3.le (neg_nonneg.2 h2)]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
