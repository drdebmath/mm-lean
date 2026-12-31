module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupLteReflectFix
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LctReflectFixedOnLine
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacSortedIso
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacHalfCard
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacEndData
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacQuarters
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacPolarReflect
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacCircleAngles
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacPolyAngles
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameClasses
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LteDotNe
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacGridMul
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacRankFirst
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacRankInj
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacRankLt
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacMinDepthLt
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LacMinRank
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedGap
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkLockedOrbit
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkConcordance
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleRegularDisk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkSymmetryShift
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkAxisCut
public import MobilityMatters.Survey.UniformCircleFormation.Shared.LteReflectInvol

@[expose] public section

/-!
# Shared locked-target geometry lemmas

Lemmas about clockwise angles, frames and reflection commuting with target maps
that were repeated privately in `AsyncCircleLockedCore`, `AsyncCircleTargetReadyExists`,
`AsyncManyLinkLockedTarget` and `AsyncManyLinkTargetEquivariance`. They are stated once here;
the shared geometry/concordance modules are re-exported for the copies they already provide.
Hub task 6473 adds `AsyncManyLinkAxisCut` (public `lac_cut`, `lac_unoccupied_exists`, replacing the
private suffixed `lac_*` blocks) and states `lte_dist_sq`, `lte_eq_mlg`, `lte_comp_apply`,
`lte_ref_det`, `lte_anchor`, `lte_refl_gap`, `lte_near_unique`, `lte_cut`, `lte_rot`, `lte_fixed`
and `lte_equivariant` once (they were repeated in the four files and are now removed there).
Hub task 6477 states once here the lemmas `lca_occupied_target`, `lct_axis_exists_target`,
`lct_transport`, `lct_actual_map`, `lcl_locked_has_nonmovable`, `lcl_bi_singleton_improves` and
`lte_sameSector_trans` (they were repeated in `AsyncCircleLockedCore`,
`AsyncCircleTargetReadyExists`, `AsyncManyLinkLockedTarget` and
`AsyncManyLinkLockedTargetAlignment`), and removes the unused public `lac_polar_of_arg`,
`lac_polar_of_cw`, `lac_polar_reflect`, `lac_reflected_cw`, `lac_chord_sq`, `lac_delta_bounds`
and `lac_iso_agree` (the private versions in `AsyncManyLinkAxisCut` are the ones in use).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Erasing one point of a `Valid` set `S` leaves a nonempty set: `hv` gives `5 ≤ S.card`, and `hx : x ∈ S` says the erased point is actually in `S`, so only one of at least five points is removed. -/
theorem lct_erase_nonempty {S : Finset P} (hv : IsValid S) {x : P} (hx : x ∈ S) :
    (S.erase x).Nonempty := by
  apply Finset.card_pos.1
  rw [Finset.card_erase_of_mem hx]
  have := hv.1
  omega

/-- A point `x` on the smallest enclosing circle of `S` is not the centre `center S`, provided `0 < radius S`: `OnSEC S x` means `dist x (center S) = radius S`, and at the centre the distance would be `0`. -/
theorem lct_ne_center {S : Finset P} (hr : 0 < radius S) {x : P} (hx : OnSEC S x) :
    x ≠ center S := by
  intro h
  rw [OnSEC, h, dist_self] at hx
  linarith

/-- A target map `τ` for `S` (all of whose points lie on its SEC, with `0 < radius S`) is, after choosing the phase `φ` carried by `hτ`, a clockwise-order isomorphism from `S` onto the regular `S.card`-gon of radius `radius S` about `center S` given by `polyVertex`, with `τ` as the map. -/
theorem lct_map_data {S : Finset P} (hr : 0 < radius S) (hsec : ∀ x ∈ S, OnSEC S x)
    {τ : P → P} (hτ : IsTargetMap S τ) :
    ∃ φ : ℝ, IsOrderIso S
      ((Finset.range S.card).image (polyVertex (center S) (radius S) φ S.card)) τ := by
  obtain ⟨σ, φ, g, hσ, hExt, hg, hcomp, -⟩ := hτ
  have hp := acc_primeSet hr hsec
  have he : extPts S = S := Finset.filter_true_of_mem hsec
  rw [hp] at hσ hg
  rw [he] at hExt
  exact ⟨φ, mlg_iso_congr (mlg_iso_comp hσ hg) (fun x hx => by rw [hcomp x hx, hExt x hx])⟩

/-- A point `x` at positive distance `r` from `c`, so `‖x - c‖ = r` with `0 < r`, is different from `c`. -/
theorem lte_ne {c x : P} {r : ℝ} (hr : 0 < r) (h : ‖x - c‖ = r) : x ≠ c := by
  rintro rfl
  rw [sub_self, norm_zero] at h
  linarith

/-- For a nonzero vector `v`, the dot product `dot v v` is nonzero. -/
theorem lte_dot_ne {v : P} (hv : v ≠ 0) : dot v v ≠ 0 := by
  exact ucf_dot_self_ne hv

/-- The Lagrange identity in coordinates: `dot w v ^ 2 + cross v w ^ 2 = dot v v * dot w w` for all vectors `v` and `w`. -/
theorem lte_lagrange (w v : P) : dot w v ^ 2 + cross v w ^ 2 = dot v v * dot w w := by
  simp only [dot, cross]
  ring

/-- The point `!₂[x, y] : P` has first coordinate `x` and second coordinate `y`. -/
theorem lte_vec (x y : ℝ) : (!₂[x, y] : P).ofLp 0 = x ∧ (!₂[x, y] : P).ofLp 1 = y := by
  constructor <;> simp

/-- A symmetry frame of a set with positive radius has scale one and fixes the centre. -/
theorem lte_norm {S : Finset P} (hne : S.Nonempty) (hr : 0 < radius S) (F : Frame)
    (hF : S.image F.toLocal = S) : F.scale = 1 ∧ F.toLocal (center S) = center S := by
  have hc := center_frame F hne
  have hR := radius_frame F hne
  rw [hF] at hc hR
  refine ⟨?_, hc.symm⟩
  have h : (F.scale - 1) * radius S = 0 := by linear_combination -hR
  rcases mul_eq_zero.1 h with h | h
  · linarith
  · exact absurd h hr.ne'

/-- If the frame `G` has scale `1` and fixes `c` (`G.toLocal c = c`), then `G` preserves distance to `c`: `‖G.toLocal y - c‖ = ‖y - c‖` for every `y`. -/
theorem lte_norm_pres (G : Frame) (hs : G.scale = 1) {c : P} (hc : G.toLocal c = c)
    (y : P) : ‖G.toLocal y - c‖ = ‖y - c‖ := by
  have h := frame_dist G y c
  rw [hc, hs, one_mul, dist_eq_norm, dist_eq_norm] at h
  exact h

/-- If the frame `F` has scale `1` and fixes `c` (`F.toLocal c = c`), then the coordinates of `F.toLocal z` are those of `c` plus the image under `F.R` of the displacement `z - c`, coordinate by coordinate. -/
theorem lte_coord {c : P} (F : Frame) (hs : F.scale = 1) (hc : F.toLocal c = c) (z : P) :
    (F.toLocal z).ofLp 0 =
        c.ofLp 0 + (F.R 0 0 * (z.ofLp 0 - c.ofLp 0) + F.R 0 1 * (z.ofLp 1 - c.ofLp 1)) ∧
      (F.toLocal z).ofLp 1 =
        c.ofLp 1 + (F.R 1 0 * (z.ofLp 0 - c.ofLp 0) + F.R 1 1 * (z.ofLp 1 - c.ofLp 1)) := by
  have h := toLocal_sub' F z c
  rw [hc] at h
  have h0 := congrArg (fun p : P => p.ofLp 0) h
  have h1 := congrArg (fun p : P => p.ofLp 1) h
  simp only [linF_apply0, linF_apply1, hs, one_mul, PiLp.sub_apply] at h0 h1
  constructor <;> linarith

/-- The product of two orthogonal matrices is orthogonal: if `A.transpose * A = 1` and `B.transpose * B = 1`, then `(A * B).transpose * (A * B) = 1`. -/
theorem lte_comp_orth {A B : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.transpose * A = 1)
    (hB : B.transpose * B = 1) : (A * B).transpose * (A * B) = 1 := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.transpose, hA,
    Matrix.one_mul, hB]

/-- A rotation about the centre turns every point by the same clockwise angle. -/
theorem lte_rot_cw {c x p : P} (F : Frame) (hd : 0 < F.R.det) (hc : F.toLocal c = c)
    (hx : x ≠ c) (hp : p ≠ c) : cw c p (F.toLocal p) = cw c x (F.toLocal x) := by
  have h1 := frame_cw F c x p hx hp
  rw [hc] at h1
  simp only [hd, ↓reduceIte] at h1
  unfold cw at h1 ⊢
  rw [toIcoMod_eq_toIcoMod] at h1 ⊢
  obtain ⟨m, hm⟩ := h1
  exact ⟨m, by rw [← hm]; ring⟩

/-- If the clockwise angle from `a` to `b` about `c` is `t` and `0 < t`, then the clockwise angle from `b` to `a` about `c` is `2 * Real.pi - t`. -/
theorem lte_cw_swap (c a b : P) {t : ℝ} (h : cw c a b = t) (ht : 0 < t) :
    cw c b a = 2 * Real.pi - t := by
  have h2 := (fc_cw_mem c a b).2
  rw [fc_cw_trans c a b a, fc_cw_self, h, fc_tm_neg (by linarith) (by linarith)]
  ring

/-- The `k`-th clockwise successor of a vertex of a regular polygon. -/
theorem lte_poly_seq (c : P) {r : ℝ} (hr : 0 < r) (φ : ℝ) {n : ℕ} (hn : 2 ≤ n)
    {a k : ℕ} (ha : a < n) (hk : k < n) :
    cwSeq ((Finset.range n).image (polyVertex c r φ n)) (polyVertex c r φ n a) k =
      polyVertex c r φ n ((a + n - k) % n) := by
  apply acc_seq_rank_eq (acc_poly_noCoRad c hr φ hn)
    (Finset.mem_image_of_mem _ (Finset.mem_range.2 ha))
    (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.mod_lt _ (by omega))))
  rw [(acc_poly_center c hr φ hn).1, acc_poly_w c hr φ (by omega) a hk]
  exact acc_poly_card_lt c hr φ (by omega) a hk.le

/-- Reflection in the line through `c` in direction `v` reverses the cross product with `v`: `cross v (reflect c v t - c) = -cross v (t - c)`. -/
theorem lte_refl_cross (c v t : P) : cross v (reflect c v t - c) = -cross v (t - c) := by
  simp only [reflect, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Reflecting twice in the line through `c` in direction `v` returns the original point. `hs : dot v v ≠ 0` says `v` is nonzero, so the division by `dot v v` in the reflection formula is by a nonzero number. -/
theorem lte_reflect_invol {c v : P} (hs : dot v v ≠ 0) (y : P) :
    reflect c v (reflect c v y) = y :=
  ucf_reflect_invol hs y

/-- A point `x` on the line through `c` in direction `v` is fixed by reflection in that line. `h : OnLine c v x` means `cross v (x - c) = 0`, and `hs : dot v v ≠ 0` says `v` is nonzero. -/
theorem lte_reflect_fix {c v x : P} (hs : dot v v ≠ 0) (h : OnLine c v x) :
    reflect c v x = x :=
  ucf_reflect_fix hs h

/-- The coordinates of `reflect c v z` are those of `c` plus the matrix `[[p, q], [q, -p]]` applied to the displacement `z - c`, where `hp` and `hq` identify `p` and `q` from `v`'s coordinates via `dot v v`. `hs : dot v v ≠ 0` says `v` is nonzero. -/
theorem lte_reflect_matrix {c v : P} (z : P) {p q : ℝ} (hs : dot v v ≠ 0)
    (hp : p * dot v v = v.ofLp 0 ^ 2 - v.ofLp 1 ^ 2)
    (hq : q * dot v v = 2 * v.ofLp 0 * v.ofLp 1) :
    (reflect c v z).ofLp 0 = c.ofLp 0 + (p * (z.ofLp 0 - c.ofLp 0) + q * (z.ofLp 1 - c.ofLp 1)) ∧
      (reflect c v z).ofLp 1 =
        c.ofLp 1 + (q * (z.ofLp 0 - c.ofLp 0) - p * (z.ofLp 1 - c.ofLp 1)) := by
  have hK : 2 * dot (z - c) v / dot v v * dot v v = 2 * dot (z - c) v := div_mul_cancel₀ _ hs
  simp only [reflect, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  generalize 2 * dot (z - c) v / dot v v = K at hK ⊢
  constructor
  · apply mul_left_cancel₀ hs
    simp only [dot, PiLp.sub_apply] at hK hp hq ⊢
    linear_combination v.ofLp 0 * hK - (z.ofLp 0 - c.ofLp 0) * hp - (z.ofLp 1 - c.ofLp 1) * hq
  · apply mul_left_cancel₀ hs
    simp only [dot, PiLp.sub_apply] at hK hp hq ⊢
    linear_combination v.ofLp 1 * hK - (z.ofLp 0 - c.ofLp 0) * hq + (z.ofLp 1 - c.ofLp 1) * hp

/-- An orientation-reversing symmetry of a set (with positive radius) is the reflection in an
axis through the centre. -/
theorem lte_axis_of_refl {S : Finset P} (hne : S.Nonempty) (hr : 0 < radius S)
    (F : Frame) (hF : S.image F.toLocal = S) (hd : ¬ 0 < F.R.det) : HasAxis S := by
  obtain ⟨hs1, hFc⟩ := lte_norm hne hr F hF
  obtain ⟨o00, -, o11⟩ := frame_orth F
  have hdet : F.R 0 0 * F.R 1 1 - F.R 0 1 * F.R 1 0 = -1 := by
    rw [← frame_det_eq]
    exact (frame_det F).resolve_left (fun h => hd (by rw [h]; exact one_pos))
  have hsum : (F.R 1 1 + F.R 0 0) ^ 2 + (F.R 0 1 - F.R 1 0) ^ 2 = 0 := by
    linear_combination o00 + o11 + 2 * hdet
  have e1 : F.R 1 1 = -F.R 0 0 := by
    have h : (F.R 1 1 + F.R 0 0) ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (F.R 0 1 - F.R 1 0)]) (sq_nonneg _)
    have := (pow_eq_zero_iff two_ne_zero).1 h
    linarith
  have e2 : F.R 0 1 = F.R 1 0 := by
    have h : (F.R 0 1 - F.R 1 0) ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (F.R 1 1 + F.R 0 0)]) (sq_nonneg _)
    have := (pow_eq_zero_iff two_ne_zero).1 h
    linarith
  obtain ⟨v, hs, hp, hq⟩ : ∃ v : P, dot v v ≠ 0 ∧
      F.R 0 0 * dot v v = v.ofLp 0 ^ 2 - v.ofLp 1 ^ 2 ∧
      F.R 1 0 * dot v v = 2 * v.ofLp 0 * v.ofLp 1 := by
    by_cases ha : F.R 0 0 = -1
    · have hb : F.R 1 0 = 0 := by
        have h : F.R 1 0 ^ 2 = 0 := by rw [ha] at o00; linarith
        exact (pow_eq_zero_iff two_ne_zero).1 h
      obtain ⟨f0, f1⟩ := lte_vec 0 1
      refine ⟨!₂[0, 1], ?_, ?_, ?_⟩ <;> rw [dot, f0, f1] <;> norm_num [ha, hb]
    · have h1 : 0 < 1 + F.R 0 0 := by
        have h : -1 ≤ F.R 0 0 := by nlinarith [sq_nonneg (F.R 1 0)]
        exact lt_of_le_of_ne (by linarith) (fun h' => ha (by linarith))
      obtain ⟨f0, f1⟩ := lte_vec (1 + F.R 0 0) (F.R 1 0)
      refine ⟨!₂[1 + F.R 0 0, F.R 1 0], ?_, ?_, ?_⟩ <;> rw [dot, f0, f1]
      · apply ne_of_gt
        nlinarith [mul_pos h1 h1, sq_nonneg (F.R 1 0)]
      · linear_combination (F.R 0 0 + 1) * o00
      · linear_combination F.R 1 0 * o00
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hs (by simp [dot])
  have hrefl : ∀ z, F.toLocal z = reflect (center S) v z := by
    intro z
    obtain ⟨r0, r1⟩ := lte_reflect_matrix (c := center S) z hs hp hq
    obtain ⟨f0, f1⟩ := lte_coord F hs1 hFc z
    apply mlg_pt_ext
    · rw [f0, r0, e2]
    · rw [f1, r1, e1]
      ring
  refine ⟨v, hv0, ?_⟩
  rw [show reflect (center S) v = F.toLocal from funext fun z => (hrefl z).symm]
  exact hF

/-- Two points `a` and `b` with the same dot product with `v` and the same cross product with `v` (both relative to `c`) are equal. `hs : dot v v ≠ 0` says `v` is nonzero, so the dot and cross data determine the displacement from `c`. -/
theorem lte_pt_eq {c v a b : P} (hs : dot v v ≠ 0) (h1 : dot (a - c) v = dot (b - c) v)
    (h2 : cross v (a - c) = cross v (b - c)) : a = b := by
  simp only [dot, cross, PiLp.sub_apply] at hs h1 h2
  apply mlg_pt_ext
  · apply mul_left_cancel₀ hs
    linear_combination v.ofLp 0 * h1 - v.ofLp 1 * h2
  · apply mul_left_cancel₀ hs
    linear_combination v.ofLp 1 * h1 + v.ofLp 0 * h2

/-- A target map `τ` fixes a point `p` of `S` lying on some axis of `S`. Here `hr` gives `0 < radius S`, `hsec` puts every point of `S` on its smallest enclosing circle, `hτ` says `τ` is a target map for `S`, `hp` gives `p ∈ S`, and `ha : OnSomeAxis S p` says `p` lies on the line through `center S` in the direction of an axis of `S`. -/
theorem lct_fixed_on_axis {S : Finset P} (hr : 0 < radius S)
    (hsec : ∀ x ∈ S, OnSEC S x) {τ : P → P} (hτ : IsTargetMap S τ)
    {p : P} (hp : p ∈ S) (ha : OnSomeAxis S p) : τ p = p := by
  obtain ⟨σ, φ, g, _, hExt, _, hcomp, hguard⟩ := hτ
  have he : extPts S = S := Finset.filter_true_of_mem hsec
  rw [he] at hExt
  rw [hcomp p hp, hExt p hp]
  rw [acc_primeSet hr hsec] at hguard
  have hOcc : ∃ x ∈ S, OnSomeAxis S x := ⟨p, hp, ha⟩
  obtain ⟨v, hv, hline⟩ := ha
  rcases hguard with ⟨hn, -⟩ | ⟨hn, -⟩ | ⟨-, -, hf⟩ | ⟨-, hn, -⟩
  · exact (hn ⟨v, hv⟩).elim
  · exact (hn ⟨v, hv⟩).elim
  · exact hf p hp ⟨v, hv, hline⟩
  · exact (hn hOcc).elim

/-- In a regular `n`-gon of radius `r` about `c`, the clockwise angle from a vertex `x` to its clockwise successor `cwNext` is one `n`-th of a full turn, `2 * Real.pi / n`. `hr` gives `0 < r`, `hn` gives `2 ≤ n`, and `hx` puts `x` among the vertices `polyVertex c r φ n`. -/
theorem lct_poly_step (c : P) {r : ℝ} (hr : 0 < r) (φ : ℝ) {n : ℕ} (hn : 2 ≤ n)
    {x : P} (hx : x ∈ (Finset.range n).image (polyVertex c r φ n)) :
    cw c x (cwNext ((Finset.range n).image (polyVertex c r φ n)) x) = 2 * Real.pi / n := by
  let T := (Finset.range n).image (polyVertex c r φ n)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
  have hn0 : 0 < n := by omega
  let b := polyVertex c r φ n ((a + n - 1) % n)
  have hb : b ∈ T := Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.mod_lt _ hn0))
  have hw : cw c (polyVertex c r φ n a) b = 2 * (↑(1 : ℕ) : ℝ) * Real.pi / n := by
    exact acc_poly_w c hr φ hn0 a (show 1 < n by omega)
  have hrank := acc_poly_card_lt c hr φ hn0 a (show 1 ≤ n by omega)
  have hcT := (acc_poly_center c hr φ hn).1
  have he := acc_seq_rank_eq (acc_poly_noCoRad c hr φ hn) hx hb (i := 1) (by rwa [hcT, hw])
  change cw c _ (cwSeq T (polyVertex c r φ n a) 1) = _
  rw [he, hw, Nat.cast_one, mul_one]

/-- If a target map `τ` fixes every point of a valid set `S` whose points all lie on its smallest enclosing circle, then `S` has at most one class: `numClasses S ≤ 1`. `hv` is the validity `IsValid S`, `hsec` puts every point of `S` on its smallest enclosing circle, `hτ` says `τ` is a target map for `S`, and `hf` says `τ` fixes every point of `S`. -/
theorem lct_all_fixed {S : Finset P} (hv : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    {τ : P → P} (hτ : IsTargetMap S τ) (hf : ∀ x ∈ S, τ x = x) : numClasses S ≤ 1 := by
  have hr := ft_radius_pos hv
  have hn : 2 ≤ S.card := by have := hv.1; omega
  obtain ⟨φ, hiso⟩ := lct_map_data hr hsec hτ
  have hpoly : (Finset.range S.card).image (polyVertex (center S) (radius S) φ S.card) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, hz, he⟩ := hiso.1.surjOn (Finset.mem_coe.2 hx)
      rw [hf z hz] at he
      exact he ▸ hz
    · intro hx
      simpa only [hf x hx] using Finset.mem_coe.1 (hiso.1.mapsTo (Finset.mem_coe.2 hx))
  have hstep : ∀ x ∈ S, theta S x (cwNext S x) = 2 * Real.pi / S.card := by
    intro x hx
    have hxT := hx
    rw [← hpoly] at hxT
    have hw := lct_poly_step (center S) hr φ hn hxT
    rw [hpoly] at hw
    have hnR : (2 : ℝ) ≤ S.card := by exact_mod_cast hn
    have hwle : cw (center S) x (cwNext S x) ≤ Real.pi := by
      rw [hw, div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    rw [mlg_theta_eq_cw S (lct_ne_center hr (hsec x hx))
      (lct_ne_center hr (hsec _ (fc_next_mem hx))) hwle, hw]
  have heq : ∀ x ∈ S, ∀ y ∈ S, alphaSeq S x = alphaSeq S y := by
    intro x hx y hy
    unfold alphaSeq
    congr 1
    funext i
    rw [fc_seq_succ, fc_seq_succ, hstep _ (fc_seq_mem hx _), hstep _ (fc_seq_mem hy _)]
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
  have hsub : S.image (mu S) ⊆ {mu S a} := by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hm
    simp [mu, betaSeq, heq x hx a ha]
  simpa [numClasses] using Finset.card_le_card hsub

/-- Comparing clockwise angles about `center S` from `a` is the same as comparing ranks: `cw (center S) a x < cw (center S) a y` holds exactly when fewer points of `S` lie strictly before `x` than lie strictly before `y` in that clockwise order. `hx : x ∈ S` is needed for the forward direction. -/
theorem lct_rank_lt {S : Finset P} {a x y : P} (hx : x ∈ S) :
    cw (center S) a x < cw (center S) a y ↔
      (S.filter fun z => cw (center S) a z < cw (center S) a x).card <
      (S.filter fun z => cw (center S) a z < cw (center S) a y).card := by
  constructor
  · intro h
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.2
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨hzS, hzlt⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨hzS, hzlt.trans h⟩
    · intro he
      have hh : x ∈ S.filter fun z => cw (center S) a z < cw (center S) a y :=
        Finset.mem_filter.2 ⟨hx, h⟩
      rw [← he] at hh
      exact (lt_irrefl _) ((Finset.mem_filter.1 hh).2)
  · intro h
    by_contra hn
    exact (not_le_of_gt h) (Finset.card_le_card fun z hz => by
      obtain ⟨hzS, hzlt⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨hzS, hzlt.trans_le (le_of_not_gt hn)⟩)

/-- If a target map `τ` fixes `a ∈ S`, then `τ` preserves the clockwise order about `center S`, measured from `a`, on `S`: for `x, y ∈ S`, `cw (center S) a x < cw (center S) a y` iff `cw (center S) a (τ x) < cw (center S) a (τ y)`. `hv` is the validity `IsValid S`, `hsec` puts every point of `S` on its smallest enclosing circle, and `hτ` says `τ` is a target map for `S`. -/
theorem lct_fixed_cut {S : Finset P} (hv : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    {τ : P → P} (hτ : IsTargetMap S τ) {a : P} (ha : a ∈ S) (hfix : τ a = a) :
    ∀ x ∈ S, ∀ y ∈ S, cw (center S) a x < cw (center S) a y ↔
      cw (center S) a (τ x) < cw (center S) a (τ y) := by
  have hr := ft_radius_pos hv
  have hn : 2 ≤ S.card := by have := hv.1; omega
  obtain ⟨φ, hiso⟩ := lct_map_data hr hsec hτ
  let T := (Finset.range S.card).image (polyVertex (center S) (radius S) φ S.card)
  have hcT := (acc_poly_center (center S) hr φ hn).1
  have hcard := acc_poly_card (center S) hr φ (show 0 < S.card by omega)
  have hCT := acc_poly_noCoRad (center S) hr φ hn
  have hm (x : P) (hx : x ∈ S) : τ x ∈ T := hiso.1.mapsTo hx
  have haT := hm a ha
  rw [hfix] at haT
  intro x hx y hy
  obtain ⟨i, hi, rfl⟩ := ucf_seq_surj hv.2.1 ha hx
  obtain ⟨j, hj, rfl⟩ := ucf_seq_surj hv.2.1 ha hy
  have hxT := hm _ hx
  conv_rhs => rw [← hcT]
  rw [lct_rank_lt hx, lct_rank_lt hxT, mlg_seq_iso hiso ha i,
    mlg_seq_iso hiso ha j, hfix, fc_seq_rank hv.2.1 ha i hi, fc_seq_rank hv.2.1 ha j hj,
    fc_seq_rank hCT haT i (by omega), fc_seq_rank hCT haT j (by omega)]

/-- If `q` lies strictly clockwise after `x` from `a`, and every other point `z` of `S` at or after `x` lies strictly after `q`, then `q` is reachable from `x`: `Reachable S x q` means `x` and `q` lie in the same sector about `center S` after erasing `x`. `h` is the first clause and `hb` the second. -/
theorem lct_reach_forward {S : Finset P} {a x q : P}
    (h : cw (center S) a x < cw (center S) a q)
    (hb : ∀ z ∈ S.erase x, cw (center S) a x ≤ cw (center S) a z →
      cw (center S) a q < cw (center S) a z) : Reachable S x q := by
  left
  intro z hz
  obtain ⟨x0, x1⟩ := fc_cw_mem (center S) a x
  obtain ⟨q0, q1⟩ := fc_cw_mem (center S) a q
  obtain ⟨z0, z1⟩ := fc_cw_mem (center S) a z
  rw [fc_cw_trans (center S) a x q, fc_tm_nonneg (by linarith) (by linarith),
    fc_cw_trans (center S) a x z]
  by_cases hxz : cw (center S) a x ≤ cw (center S) a z
  · rw [fc_tm_nonneg (by linarith) (by linarith)]
    linarith [hb z hz hxz]
  · rw [fc_tm_neg (by linarith) (by linarith)]
    linarith

/-- If `q` lies strictly clockwise before `x` from `a`, and every other point `z` of `S` at or before `x` lies strictly before `q`, then `q` is reachable from `x`: `Reachable S x q` means `x` and `q` lie in the same sector about `center S` after erasing `x`. `h` is the first clause and `hb` the second. -/
theorem lct_reach_backward {S : Finset P} {a x q : P}
    (h : cw (center S) a q < cw (center S) a x)
    (hb : ∀ z ∈ S.erase x, cw (center S) a z ≤ cw (center S) a x →
      cw (center S) a z < cw (center S) a q) : Reachable S x q := by
  right
  intro z hz
  obtain ⟨x0, x1⟩ := fc_cw_mem (center S) a x
  obtain ⟨q0, q1⟩ := fc_cw_mem (center S) a q
  obtain ⟨z0, z1⟩ := fc_cw_mem (center S) a z
  rw [fc_cw_trans (center S) a q x, fc_tm_nonneg (by linarith) (by linarith),
    fc_cw_trans (center S) a q z]
  by_cases hzx : cw (center S) a z ≤ cw (center S) a x
  · have hzq := hb z hz hzx
    rw [fc_tm_neg (by linarith) (by linarith)]
    linarith
  · rw [fc_tm_nonneg (by linarith) (by linarith)]
    linarith

/-- A map `τ` that preserves the clockwise order about `center S`, measured from `a`, on `S`, and that changes the clockwise angle from `a` of some point of `S`, moves some point `x ∈ S` to a different point `τ x` that is reachable from `x`. `hC : ¬ IsCoRadial S` rules out two points of `S` on the same ray from the centre, `hcut` says `τ` preserves the clockwise order from `a`, and `hdiff` supplies a point whose angle changes. -/
theorem lct_cut_reaches {S : Finset P} (hC : ¬ IsCoRadial S) {τ : P → P} {a : P}
    (hcut : ∀ x ∈ S, ∀ y ∈ S, cw (center S) a x < cw (center S) a y ↔
      cw (center S) a (τ x) < cw (center S) a (τ y))
    (hdiff : ∃ x ∈ S, cw (center S) a x ≠ cw (center S) a (τ x)) :
    ∃ x ∈ S, τ x ≠ x ∧ Reachable S x (τ x) := by
  let angle := cw (center S) a
  let B := S.filter fun x => angle x < angle (τ x)
  by_cases hB : B.Nonempty
  · obtain ⟨x, hx, hmax⟩ := B.exists_max_image angle hB
    obtain ⟨hxS, hbefore⟩ := Finset.mem_filter.1 hx
    refine ⟨x, hxS, fun he => (ne_of_lt hbefore) (congrArg angle he.symm), ?_⟩
    apply lct_reach_forward hbefore
    intro z hz hxz
    obtain ⟨hne, hzS⟩ := Finset.mem_erase.1 hz
    have hlt := lt_of_le_of_ne hxz (fun he => hne (fc_theta_inj hC hzS hxS he.symm))
    have hnot : angle (τ z) ≤ angle z := by
      by_contra! hh
      exact (not_lt_of_ge (hmax z (Finset.mem_filter.2 ⟨hzS, hh⟩))) hlt
    exact ((hcut x hxS z hzS).1 hlt).trans_le hnot
  · let A := S.filter fun x => angle (τ x) < angle x
    have hA : A.Nonempty := by
      obtain ⟨z, hzS, hne⟩ := hdiff
      exact ⟨z, Finset.mem_filter.2 ⟨hzS, lt_of_le_of_ne
        (le_of_not_gt fun hh => hB ⟨z, Finset.mem_filter.2 ⟨hzS, hh⟩⟩) hne.symm⟩⟩
    obtain ⟨x, hx, hmin⟩ := A.exists_min_image angle hA
    obtain ⟨hxS, hafter⟩ := Finset.mem_filter.1 hx
    refine ⟨x, hxS, fun he => (ne_of_lt hafter) (congrArg angle he), ?_⟩
    apply lct_reach_backward hafter
    intro z hz hzx
    obtain ⟨hne, hzS⟩ := Finset.mem_erase.1 hz
    have hlt := lt_of_le_of_ne hzx (fun he => hne (fc_theta_inj hC hzS hxS he))
    have hnot : angle z ≤ angle (τ z) := by
      by_contra! hh
      exact (not_lt_of_ge (hmin z (Finset.mem_filter.2 ⟨hzS, hh⟩))) hlt
    exact hnot.trans_lt ((hcut z hzS x hxS).1 hlt)

theorem lct_reflect_fixed_on_line {c v p : P} (h : reflect c v p = p) :
    OnLine c v p := by
  exact ucf_reflect_fixed_on_line h

theorem lte_dist_sq (a b : P) :
    dist a b ^ 2 = (a.ofLp 0 - b.ofLp 0) ^ 2 + (a.ofLp 1 - b.ofLp 1) ^ 2 := by
  rw [dist_eq_norm, ucf_norm_sq]
  simp only [dot, PiLp.sub_apply]
  ring

theorem lte_eq_mlg {c : P} (F : Frame) (hs : F.scale = 1) (hc : F.toLocal c = c)
    (z : P) : F.toLocal z = (mlgFrame c F.R F.orthogonal).toLocal z := by
  obtain ⟨h0, h1⟩ := lte_coord F hs hc z
  apply mlg_pt_ext
  · rw [h0, mlgFrame_apply0]
  · rw [h1, mlgFrame_apply1]

theorem lte_comp_apply (c : P) {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.transpose * A = 1) (hB : B.transpose * B = 1) (z : P) :
    (mlgFrame c (A * B) (lte_comp_orth hA hB)).toLocal z =
      (mlgFrame c A hA).toLocal ((mlgFrame c B hB).toLocal z) := by
  apply mlg_pt_ext
  · simp only [mlgFrame_apply0, mlgFrame_apply1, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp only [mlgFrame_apply0, mlgFrame_apply1, Matrix.mul_apply, Fin.sum_univ_two]
    ring

theorem lte_ref_det (v : P) : ¬ 0 < (mlgRef v v).det := by
  rw [mlgRef, secRef, Matrix.det_fin_two_of]
  intro h
  nlinarith [mul_self_nonneg ((v.ofLp 0 * v.ofLp 0 - v.ofLp 1 * v.ofLp 1) / dot v v),
    mul_self_nonneg ((v.ofLp 1 * v.ofLp 0 + v.ofLp 0 * v.ofLp 1) / dot v v)]

/-- If a reflection symmetry of both sets commutes with an order isomorphism at one point, it
commutes everywhere. -/
theorem lte_anchor {S T : Finset P} (hC : ¬ IsCoRadial S) (hCT : ¬ IsCoRadial T)
    {g : P → P} (hg : IsOrderIso S T g) (G : Frame) (hGS : S.image G.toLocal = S)
    (hGT : T.image G.toLocal = T) (hd : ¬ 0 < G.R.det)
    (hinv : ∀ y, G.toLocal (G.toLocal y) = y) {x : P} (hx : x ∈ S)
    (hax : g (G.toLocal x) = G.toLocal (g x)) :
    ∀ z ∈ S, g (G.toLocal z) = G.toLocal (g z) := by
  have hne : S.Nonempty := ⟨x, hx⟩
  have hTne : T.Nonempty := ⟨g x, Finset.mem_coe.1 (hg.1.mapsTo hx)⟩
  have hGmem : ∀ y ∈ S, G.toLocal y ∈ S := fun y hy => hGS ▸ Finset.mem_image_of_mem _ hy
  have hstep : ∀ y ∈ S, G.toLocal (g (G.toLocal (cwNext S y))) =
      cwNext T (G.toLocal (g (G.toLocal y))) := by
    intro y hy
    have ha : G.toLocal (cwNext S y) ∈ S := hGmem _ (fc_next_mem hy)
    have e1 := fc_next_refl G hne hC hd hy
    rw [hGS] at e1
    have e2 := hg.2 _ ha
    rw [e1] at e2
    have e3 := fc_next_refl G hTne hCT hd (Finset.mem_coe.1 (hg.1.mapsTo ha))
    rw [hGT, ← e2] at e3
    exact e3.symm
  have hseq : ∀ i, G.toLocal (g (G.toLocal (cwSeq S x i))) =
      cwSeq T (G.toLocal (g (G.toLocal x))) i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [fc_seq_succ, fc_seq_succ, hstep _ (fc_seq_mem hx i), ih]
  have hhx : G.toLocal (g (G.toLocal x)) = g x := by rw [hax, hinv]
  intro z hz
  obtain ⟨i, -, rfl⟩ := ucf_seq_surj hC hx hz
  have e := hseq i
  rw [hhx, ← mlg_seq_iso hg hx i] at e
  rw [← e, hinv]

/-- The squared-distance gap between a target and its mirror image. -/
theorem lte_refl_gap (c v x t : P) (hs : dot v v ≠ 0) :
    dot v v * (dist x (reflect c v t) ^ 2 - dist x t ^ 2) =
      4 * cross v (x - c) * cross v (t - c) := by
  have hK : 2 * dot (t - c) v / dot v v * dot v v = 2 * dot (t - c) v := div_mul_cancel₀ _ hs
  rw [lte_dist_sq, lte_dist_sq]
  simp only [reflect, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  generalize 2 * dot (t - c) v / dot v v = K at hK ⊢
  simp only [dot, cross, PiLp.sub_apply] at hK ⊢
  linear_combination (K * (v.ofLp 0 * v.ofLp 0 + v.ofLp 1 * v.ofLp 1) -
    2 * ((x.ofLp 0 - c.ofLp 0) * v.ofLp 0 + (x.ofLp 1 - c.ofLp 1) * v.ofLp 1)) * hK

/-- Among targets of equal distance from the axis, closed under the reflection, the nearest one
to a point off the axis and off its perpendicular is unique. -/
theorem lte_near_unique {c v x t1 t2 : P} (hs : dot v v ≠ 0) (M : Finset P)
    (hM : ∀ t ∈ M, reflect c v t ∈ M) (h1 : t1 ∈ M) (h2 : t2 ∈ M)
    (hn1 : ∀ t ∈ M, dist x t1 ≤ dist x t) (hn2 : ∀ t ∈ M, dist x t2 ≤ dist x t)
    (hl : |cross v (t1 - c)| = |cross v (t2 - c)|) (hb1 : cross v (t1 - c) ≠ 0)
    (hbx : cross v (x - c) ≠ 0) (hax : dot (x - c) v ≠ 0)
    (hw : dot (t1 - c) (t1 - c) = dot (t2 - c) (t2 - c)) : t1 = t2 := by
  have hvv : 0 < dot v v :=
    lt_of_le_of_ne (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Ne.symm hs)
  have hpos : ∀ t ∈ M, (∀ s ∈ M, dist x t ≤ dist x s) →
      0 ≤ cross v (x - c) * cross v (t - c) := by
    intro t ht hn
    have h := hn _ (hM t ht)
    have hsq : dist x t ^ 2 ≤ dist x (reflect c v t) ^ 2 := by
      nlinarith [dist_nonneg (x := x) (y := t)]
    have hg := lte_refl_gap c v x t hs
    have := mul_nonneg hvv.le (sub_nonneg.2 hsq)
    linarith
  have hb2 : cross v (t2 - c) ≠ 0 := by
    intro h
    rw [h, abs_zero] at hl
    exact hb1 (abs_eq_zero.1 hl)
  have p1 := hpos t1 h1 hn1
  have p2 := hpos t2 h2 hn2
  have hbeq : cross v (t1 - c) = cross v (t2 - c) := by
    rcases abs_eq_abs.1 hl with h | h
    · exact h
    · exfalso
      rw [h, mul_neg] at p1
      exact mul_ne_zero hbx hb2 (le_antisymm (by linarith) p2)
  have hd12 : dist x t1 = dist x t2 := le_antisymm (hn1 t2 h2) (hn2 t1 h1)
  have hid : dot v v * (dist x t1 ^ 2 - dist x t2 ^ 2) =
      -2 * (dot (x - c) v * (dot (t1 - c) v - dot (t2 - c) v) +
        cross v (x - c) * (cross v (t1 - c) - cross v (t2 - c))) := by
    rw [lte_dist_sq, lte_dist_sq]
    simp only [dot, cross, PiLp.sub_apply] at hw ⊢
    linear_combination (v.ofLp 0 * v.ofLp 0 + v.ofLp 1 * v.ofLp 1) * hw
  rw [hd12, sub_self, mul_zero, hbeq, sub_self, mul_zero, add_zero] at hid
  have hα : dot (t1 - c) v = dot (t2 - c) v := by
    rcases mul_eq_zero.1 (show dot (x - c) v * (dot (t1 - c) v - dot (t2 - c) v) = 0 by
      linarith) with h | h
    · exact absurd h hax
    · linarith
  exact lte_pt_eq hs hα hbeq

/-- Fourth guard: the reflection in the guard's (unoccupied) axis commutes with the target map. -/
theorem lte_cut {S T : Finset P} {c v : P} {R2 : ℝ} (hC : ¬ IsCoRadial S)
    (hCT : ¬ IsCoRadial T) {g : P → P} (hg : IsOrderIso S T g) (hs : dot v v ≠ 0)
    (hSs : S.image (reflect c v) = S) (hTs : T.image (reflect c v) = T)
    (hSo : ∀ x ∈ S, ¬ OnLine c v x) (hTo : ∀ t ∈ T, ¬ OnLine c v t)
    (hSn : ∀ x ∈ S, dot (x - c) (x - c) = R2) (hTn : ∀ t ∈ T, dot (t - c) (t - c) = R2)
    (hcard : 2 < S.card)
    (hmin : ∀ x ∈ S, (∀ y ∈ S, lineDist c v x ≤ lineDist c v y) →
      g x ∈ T.filter (fun t => ∀ u ∈ T, lineDist c v t ≤ lineDist c v u) ∧
      ∀ t ∈ T.filter (fun t => ∀ u ∈ T, lineDist c v t ≤ lineDist c v u),
        dist x (g x) ≤ dist x t) :
    ∀ z ∈ S, g (reflect c v z) = reflect c v (g z) := by
  have hGf : (mlgFrame c (mlgRef v v) (mlgRef_orth hs rfl)).toLocal = reflect c v :=
    funext (mlgRef_reflect hs)
  have hρ2 : ∀ y, reflect c v (reflect c v y) = y := lte_reflect_invol hs
  have hρS : ∀ y ∈ S, reflect c v y ∈ S := fun y hy => hSs ▸ Finset.mem_image_of_mem _ hy
  have hρT : ∀ y ∈ T, reflect c v y ∈ T := fun y hy => hTs ▸ Finset.mem_image_of_mem _ hy
  have hld : ∀ y, lineDist c v (reflect c v y) = lineDist c v y := fun y => by
    unfold lineDist
    rw [lte_refl_cross, abs_neg]
  have hdist : ∀ a b, dist (reflect c v a) (reflect c v b) = dist a b := fun a b => by
    have h := frame_dist (mlgFrame c (mlgRef v v) (mlgRef_orth hs rfl)) a b
    rw [mlgRef_reflect hs, mlgRef_reflect hs] at h
    rw [h]
    show (1 : ℝ) * dist a b = dist a b
    ring
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨x, hx, hxmin⟩ := Finset.exists_min_image S (lineDist c v) hne
  have hax : dot (x - c) v ≠ 0 := by
    intro h0
    have hL : ∀ y ∈ S, dot (y - c) v ^ 2 + cross v (y - c) ^ 2 = dot v v * R2 :=
      fun y hy => by rw [lte_lagrange, hSn y hy]
    have hα : ∀ y ∈ S, dot (y - c) v = 0 := by
      intro y hy
      have e1 := hL y hy
      have e2 := hL x hx
      have e3 : cross v (x - c) ^ 2 ≤ cross v (y - c) ^ 2 := sq_le_sq.2 (hxmin y hy)
      rw [h0] at e2
      have e4 : dot (y - c) v ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
      exact (pow_eq_zero_iff two_ne_zero).1 e4
    have hβ : ∀ y ∈ S, cross v (y - c) = cross v (x - c) ∨
        cross v (y - c) = -cross v (x - c) := by
      intro y hy
      have e1 := hL y hy
      have e2 := hL x hx
      rw [hα y hy] at e1
      rw [hα x hx] at e2
      exact sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith)
    have hc2 : S.card ≤ ({cross v (x - c), -cross v (x - c)} : Finset ℝ).card :=
      Finset.card_le_card_of_injOn (fun y => cross v (y - c))
        (fun y hy => by
          rcases hβ y hy with h | h
          · simp [h]
          · simp [h])
        (fun a ha b hb hab => lte_pt_eq hs ((hα a ha).trans (hα b hb).symm) hab)
    have h2 : ({cross v (x - c), -cross v (x - c)} : Finset ℝ).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    omega
  have hanch : g (reflect c v x) = reflect c v (g x) := by
    have hM : ∀ t ∈ T.filter (fun t => ∀ u ∈ T, lineDist c v t ≤ lineDist c v u),
        reflect c v t ∈ T.filter (fun t => ∀ u ∈ T, lineDist c v t ≤ lineDist c v u) := by
      intro t ht
      obtain ⟨htT, htm⟩ := Finset.mem_filter.1 ht
      exact Finset.mem_filter.2 ⟨hρT t htT, by rw [hld]; exact htm⟩
    obtain ⟨h1M, hn1⟩ := hmin x hx hxmin
    obtain ⟨h2M, hn2⟩ := hmin (reflect c v x) (hρS x hx)
      (fun y hy => by rw [hld]; exact hxmin y hy)
    have ht2 := hM _ h2M
    have hn2' : ∀ t ∈ T.filter (fun t => ∀ u ∈ T, lineDist c v t ≤ lineDist c v u),
        dist x (reflect c v (g (reflect c v x))) ≤ dist x t := by
      intro t ht
      have e1 : dist x (reflect c v (g (reflect c v x))) =
          dist (reflect c v x) (g (reflect c v x)) := by
        rw [← hdist (reflect c v x) (g (reflect c v x)), hρ2]
      rw [e1, ← hdist x t]
      exact hn2 _ (hM t ht)
    have hgxT := (Finset.mem_filter.1 h1M).1
    have ht2T := (Finset.mem_filter.1 ht2).1
    have hl : |cross v (g x - c)| = |cross v (reflect c v (g (reflect c v x)) - c)| :=
      le_antisymm ((Finset.mem_filter.1 h1M).2 _ ht2T) ((Finset.mem_filter.1 ht2).2 _ hgxT)
    have heq := lte_near_unique hs _ hM h1M ht2 hn1 hn2' hl (hTo _ hgxT) (hSo x hx) hax
      (by rw [hTn _ hgxT, hTn _ ht2T])
    rw [heq, hρ2]
  have key := lte_anchor hC hCT hg (mlgFrame c (mlgRef v v) (mlgRef_orth hs rfl))
    (by rw [hGf]; exact hSs) (by rw [hGf]; exact hTs) (lte_ref_det v)
    (fun y => by rw [hGf]; exact hρ2 y) hx (by rw [hGf]; exact hanch)
  intro z hz
  have h := key z hz
  rwa [hGf] at h

/-- Rotation symmetries commute with the target map. -/
theorem lte_rot {S : Finset P} (hv : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x) {φ : ℝ}
    {g : P → P}
    (hg : IsOrderIso S ((Finset.range S.card).image
      (polyVertex (center S) (radius S) φ S.card)) g)
    (F : Frame) (hF : S.image F.toLocal = S) (hd : 0 < F.R.det) :
    ∀ z ∈ S, g (F.toLocal z) = F.toLocal (g z) := by
  have hr := ft_radius_pos hv
  have hn : 5 ≤ S.card := hv.1
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨hs1, hFc⟩ := lte_norm hne hr F hF
  obtain ⟨k, hk, hrot⟩ := lss_rot_shift hv hsec F hF hd
  intro z hz
  obtain ⟨hFz, hang⟩ := hrot z hz
  have hzn : ‖z - center S‖ = radius S := by
    rw [← dist_eq_norm]
    exact hsec z hz
  rw [hFz, mlg_seq_iso hg hz k]
  obtain ⟨a, ha, hpa⟩ := Finset.mem_image.1 (Finset.mem_coe.1 (hg.1.mapsTo hz))
  rw [← hpa, lte_poly_seq _ hr φ (by omega) (Finset.mem_range.1 ha) hk]
  have hpn := acc_poly_norm (center S) hr.le φ S.card a
  apply mlg_eq_of_cw (c := center S) (p := polyVertex (center S) (radius S) φ S.card a)
  · rw [acc_poly_norm _ hr.le, lte_norm_pres F hs1 hFc, hpn]
  · rw [acc_poly_w _ hr φ (by omega) a hk,
      lte_rot_cw F hd hFc (lte_ne hr hzn) (lte_ne hr hpn), hang]

/-- Third guard: a reflection symmetry fixing a robot that is its own target commutes with the
target map. -/
theorem lte_fixed {S : Finset P} (hv : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x) {φ : ℝ}
    {g : P → P}
    (hg : IsOrderIso S ((Finset.range S.card).image
      (polyVertex (center S) (radius S) φ S.card)) g)
    (G : Frame) (hG : S.image G.toLocal = S) (hd : ¬ 0 < G.R.det) {x0 : P} (hx0 : x0 ∈ S)
    (hGx : G.toLocal x0 = x0) (hgx : g x0 = x0) :
    ∀ z ∈ S, g (G.toLocal z) = G.toLocal (g z) := by
  have hr := ft_radius_pos hv
  have hn : 5 ≤ S.card := hv.1
  have hne : S.Nonempty := ⟨x0, hx0⟩
  have hC := fc_noCoRad_onSEC hsec
  obtain ⟨hs1, hGc⟩ := lte_norm hne hr G hG
  have hnR : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  intro z hz
  obtain ⟨i, hi, rfl⟩ := ucf_seq_surj hC hx0 hz
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · show g (G.toLocal x0) = G.toLocal (g x0)
    rw [hGx, hgx, hGx]
  have h1 : G.toLocal (cwSeq S x0 i) = cwSeq S x0 (S.card - i) := by
    have h := fc_seq_refl G hne hC hd hx0 (S.card - i) (by omega)
    rw [hG, hGx, Nat.sub_sub_self hi.le] at h
    exact h.symm
  rw [h1, mlg_seq_iso hg hx0, mlg_seq_iso hg hx0, hgx]
  have hx0T : x0 ∈ (Finset.range S.card).image (polyVertex (center S) (radius S) φ S.card) := by
    have h := Finset.mem_coe.1 (hg.1.mapsTo hx0)
    rwa [hgx] at h
  obtain ⟨a, ha, hpa⟩ := Finset.mem_image.1 hx0T
  have ha' := Finset.mem_range.1 ha
  have hGp : G.toLocal (polyVertex (center S) (radius S) φ S.card a) =
      polyVertex (center S) (radius S) φ S.card a := by
    rw [hpa]
    exact hGx
  rw [← hpa, lte_poly_seq _ hr φ (by omega) ha' (show S.card - i < S.card by omega),
    lte_poly_seq _ hr φ (by omega) ha' hi]
  have hpn := acc_poly_norm (center S) hr.le φ S.card a
  have hyn := acc_poly_norm (center S) hr.le φ S.card ((a + S.card - i) % S.card)
  apply mlg_eq_of_cw (c := center S) (p := polyVertex (center S) (radius S) φ S.card a)
  · rw [acc_poly_norm _ hr.le, lte_norm_pres G hs1 hGc, hyn]
  · rw [acc_poly_w _ hr φ (by omega) a (show S.card - i < S.card by omega)]
    have hf := frame_cw G (center S) _ _ (lte_ne hr hpn) (lte_ne hr hyn)
    rw [hGc, hGp] at hf
    simp only [hd, ↓reduceIte] at hf
    have hpos : (0 : ℝ) < 2 * i * Real.pi / S.card := by
      have e1 : (0 : ℝ) < i := by exact_mod_cast hi0
      have e2 : (0 : ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
      exact div_pos (mul_pos (mul_pos two_pos e1) Real.pi_pos) e2
    rw [hf, lte_cw_swap _ _ _ (acc_poly_w _ hr φ (by omega) a hi) hpos, Nat.cast_sub hi.le]
    field_simp

/-- Every target map commutes on `S` with every symmetry frame of `S`. -/
theorem lte_equivariant {S : Finset P} (hv : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x)
    {τ : P → P} (hτ : IsTargetMap S τ) (F : Frame) (hF : S.image F.toLocal = S) :
    ∀ z ∈ S, τ (F.toLocal z) = F.toLocal (τ z) := by
  have hr := ft_radius_pos hv
  have hn : 5 ≤ S.card := hv.1
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hC := fc_noCoRad_onSEC hsec
  have hE : extPts S = S := Finset.filter_true_of_mem hsec
  obtain ⟨σ, φ, g, hbody⟩ := hτ
  dsimp only at hbody
  rw [acc_primeSet hr hsec, hE] at hbody
  obtain ⟨-, hσ, hg, hτg, hguard⟩ := hbody
  have he : ∀ x ∈ S, τ x = g x := fun x hx => by rw [hτg x hx, hσ x hx]
  have hFS : ∀ z ∈ S, F.toLocal z ∈ S := fun z hz => hF ▸ Finset.mem_image_of_mem _ hz
  suffices key : ∀ z ∈ S, g (F.toLocal z) = F.toLocal (g z) by
    intro z hz
    rw [he _ (hFS z hz), he z hz, key z hz]
  by_cases hd : 0 < F.R.det
  · exact lte_rot hv hsec hg F hF hd
  obtain ⟨G, hGS, hGd, hGinv, hGc⟩ : ∃ G : Frame, S.image G.toLocal = S ∧ ¬ 0 < G.R.det ∧
      (∀ y, G.toLocal (G.toLocal y) = y) ∧ ∀ z ∈ S, g (G.toLocal z) = G.toLocal (g z) := by
    rcases hguard with ⟨hna, -⟩ | ⟨hna, -⟩ | ⟨-, ⟨x0, hx0, hax⟩, hfixA⟩ |
      ⟨-, hno, v, hvax, hTs, hTo, hmin⟩
    · exact (hna (lte_axis_of_refl hne hr F hF hd)).elim
    · exact (hna (lte_axis_of_refl hne hr F hF hd)).elim
    · obtain ⟨v, hvax, hon⟩ := hax
      have hs := lte_dot_ne hvax.1
      have hGf : (mlgFrame (center S) (mlgRef v v) (mlgRef_orth hs rfl)).toLocal =
          reflect (center S) v := funext (mlgRef_reflect hs)
      have hGS : S.image (mlgFrame (center S) (mlgRef v v) (mlgRef_orth hs rfl)).toLocal = S := by
        rw [hGf]
        exact hvax.2
      refine ⟨_, hGS, lte_ref_det v, fun y => by rw [hGf]; exact lte_reflect_invol hs y, ?_⟩
      exact lte_fixed hv hsec hg _ hGS (lte_ref_det v) hx0
        (by rw [hGf]; exact lte_reflect_fix hs hon) (hfixA x0 hx0 ⟨v, hvax, hon⟩)
    · have hs := lte_dot_ne hvax.1
      have hGf : (mlgFrame (center S) (mlgRef v v) (mlgRef_orth hs rfl)).toLocal =
          reflect (center S) v := funext (mlgRef_reflect hs)
      have hGS : S.image (mlgFrame (center S) (mlgRef v v) (mlgRef_orth hs rfl)).toLocal = S := by
        rw [hGf]
        exact hvax.2
      refine ⟨_, hGS, lte_ref_det v, fun y => by rw [hGf]; exact lte_reflect_invol hs y, ?_⟩
      intro z hz
      rw [hGf]
      exact lte_cut hC (acc_poly_noCoRad (center S) hr φ (by omega)) hg hs hvax.2 hTs
        (fun x hx h => hno ⟨x, hx, v, hvax, h⟩) hTo
        (fun x hx => by
          rw [← ucf_norm_sq, ← dist_eq_norm]
          rw [(hsec x hx : dist x (center S) = radius S)])
        (fun t ht => by
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
          rw [← ucf_norm_sq, acc_poly_norm _ hr.le])
        (by omega) hmin z hz
  obtain ⟨hFs, hFc⟩ := lte_norm hne hr F hF
  obtain ⟨hGs, hGcen⟩ := lte_norm hne hr G hGS
  have hF1 : F.R.det = -1 := (frame_det F).resolve_left (fun h => hd (by rw [h]; exact one_pos))
  have hG1 : G.R.det = -1 :=
    (frame_det G).resolve_left (fun h => hGd (by rw [h]; exact one_pos))
  obtain ⟨H, hH, hHd⟩ : ∃ H : Frame, (∀ y, H.toLocal y = F.toLocal (G.toLocal y)) ∧
      0 < H.R.det := by
    refine ⟨mlgFrame (center S) (F.R * G.R) (lte_comp_orth F.orthogonal G.orthogonal),
      fun y => ?_, ?_⟩
    · rw [lte_comp_apply _ F.orthogonal G.orthogonal, ← lte_eq_mlg G hGs hGcen, ← lte_eq_mlg F hFs hFc]
    · show 0 < (F.R * G.R).det
      rw [Matrix.det_mul, hF1, hG1]
      norm_num
  have hHS : S.image H.toLocal = S := by
    have h1 : S.image H.toLocal = (S.image G.toLocal).image F.toLocal := by
      rw [Finset.image_image]
      congr 1
      funext y
      exact hH y
    rw [h1, hGS, hF]
  have hrot := lte_rot hv hsec hg H hHS hHd
  intro z hz
  have hGz : G.toLocal z ∈ S := hGS ▸ Finset.mem_image_of_mem _ hz
  calc g (F.toLocal z) = g (H.toLocal (G.toLocal z)) := by rw [hH, hGinv]
    _ = H.toLocal (g (G.toLocal z)) := hrot _ hGz
    _ = H.toLocal (G.toLocal (g z)) := by rw [hGc z hz]
    _ = F.toLocal (g z) := by rw [hH, hGinv]

/-! ## Target-map existence and transport, locked sets (moved here in hub task 6477) -/

theorem lca_occupied_target {S : Finset P} (hv : IsValid S) (hS : ∀ x ∈ S, OnSEC S x)
    (ha : HasAxis S) (hocc : ∃ x ∈ S, OnSomeAxis S x) : ∃ τ, IsTargetMap S τ := by
  have hr := ft_radius_pos hv
  have hn5 : 5 ≤ S.card := hv.1
  have hn0 : 0 < S.card := by omega
  have hnR : (0 : ℝ) < S.card := by exact_mod_cast hn0
  have hC : ¬ IsCoRadial S := fc_noCoRad_onSEC hS
  have hP := acc_primeSet hr hS
  obtain ⟨x0, hx0S, hax0⟩ := hocc
  have hcon : ∀ z ∈ S, OnSomeAxis S z → ∃ k : ℕ, cw (center S) x0 z = 2 * k * Real.pi / S.card ∧
      (S.filter fun y => cw (center S) x0 y ≤ cw (center S) x0 z).card = k + 1 := by
    intro z hzS haz
    exact acc_of_res hC x0 hx0S hzS
      ((acc_concordant_iff hC x0 hx0S hzS).1 (lss_axis_concordant hv hS hx0S hzS hax0 haz))
  have harg : argAt (center S)
      (polyVertex (center S) (radius S) (argAt (center S) x0) S.card 0) =
      argAt (center S) x0 := by
    unfold polyVertex
    rw [acc_arg_polar _ hr]
    simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]
    rw [toIocMod_eq_self]
    constructor
    · exact Complex.neg_pi_lt_arg _
    · have := Complex.arg_le_pi
        (⟨(x0 - center S).ofLp 0, (x0 - center S).ofLp 1⟩ : ℂ)
      unfold argAt
      linarith
  have hV0 : polyVertex (center S) (radius S) (argAt (center S) x0) S.card 0 = x0 := by
    apply mlg_eq_of_cw (c := center S) (p := x0)
    · rw [acc_poly_norm _ hr.le, ← dist_eq_norm]
      exact (hS x0 hx0S).symm
    · unfold cw
      rw [harg]
  have hx0T : x0 ∈ (Finset.range S.card).image
      (polyVertex (center S) (radius S) (argAt (center S) x0) S.card) := by
    have h := Finset.mem_image_of_mem
      (polyVertex (center S) (radius S) (argAt (center S) x0) S.card) (Finset.mem_range.2 hn0)
    rw [hV0] at h
    exact h
  have hcT := (acc_poly_center (center S) hr (argAt (center S) x0) (by omega : 2 ≤ S.card)).1
  have hcardT := acc_poly_card (center S) hr (argAt (center S) x0) hn0
  have hCT := acc_poly_noCoRad (center S) hr (argAt (center S) x0) (by omega : 2 ≤ S.card)
  have hiso := acc_iso hC hCT hcardT hx0S hx0T
  have hfix : ∀ z ∈ S, OnSomeAxis S z → cwSeq ((Finset.range S.card).image
      (polyVertex (center S) (radius S) (argAt (center S) x0) S.card)) x0
      ((S.filter fun w => cw (center S) x0 w < cw (center S) x0 z).card) = z := by
    intro z hzS haz
    obtain ⟨k, hk1, hk2⟩ := hcon z hzS haz
    have hk : k < S.card := by
      have h := (fc_cw_mem (center S) x0 z).2
      rw [hk1, div_lt_iff₀ hnR] at h
      have h3 : (k : ℝ) < S.card := by nlinarith [Real.pi_pos]
      exact_mod_cast h3
    have hrank : (S.filter fun w => cw (center S) x0 w < cw (center S) x0 z).card = k := by
      rw [acc_le_card hC hzS] at hk2
      omega
    rw [hrank]
    have hw := acc_poly_w (center S) hr (argAt (center S) x0) hn0 0 hk
    rw [hV0] at hw
    have hWz : polyVertex (center S) (radius S) (argAt (center S) x0) S.card
        ((0 + S.card - k) % S.card) = z := by
      apply mlg_eq_of_cw (c := center S) (p := x0)
      · rw [acc_poly_norm _ hr.le, ← dist_eq_norm]
        exact (hS z hzS).symm
      · rw [hw, hk1]
    have hWT : polyVertex (center S) (radius S) (argAt (center S) x0) S.card
        ((0 + S.card - k) % S.card) ∈ (Finset.range S.card).image
          (polyVertex (center S) (radius S) (argAt (center S) x0) S.card) :=
      Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.mod_lt _ hn0))
    have hlt := acc_poly_card_lt (center S) hr (argAt (center S) x0) hn0 0 hk.le
    rw [hV0] at hlt
    rw [← hWz]
    apply acc_seq_rank_eq hCT hx0T hWT
    rw [hcT, hw]
    exact hlt
  refine ⟨fun z => cwSeq ((Finset.range S.card).image
      (polyVertex (center S) (radius S) (argAt (center S) x0) S.card)) x0
      ((S.filter fun w => cw (center S) x0 w < cw (center S) x0 z).card), id,
    argAt (center S) x0, fun z => cwSeq ((Finset.range S.card).image
      (polyVertex (center S) (radius S) (argAt (center S) x0) S.card)) x0
      ((S.filter fun w => cw (center S) x0 w < cw (center S) x0 z).card), ?_⟩
  dsimp only
  rw [hP]
  exact ⟨⟨Set.bijOn_id _, fun x _ => rfl⟩, fun x _ => rfl, hiso, fun x _ => rfl,
    Or.inr (Or.inr (Or.inl ⟨ha, ⟨x0, hx0S, hax0⟩, hfix⟩))⟩

/-- Both symmetric guards admit an order-preserving target map for an all-SEC set. -/
theorem lct_axis_exists_target {S : Finset P} (hv : IsValid S)
    (hsec : ∀ x ∈ S, OnSEC S x) (ha : HasAxis S) :
    ∃ τ, IsTargetMap S τ := by
  by_cases hocc : ∃ x ∈ S, OnSomeAxis S x
  · exact lca_occupied_target hv hsec ha hocc
  · exact lac_unoccupied_exists hv hsec ha hocc

/-- Satisfaction and target reachability are preserved across each analogy class. -/
theorem lct_transport {S : Finset P} (hv : IsValid S)
    (hsec : ∀ x ∈ S, OnSEC S x) {τ : P → P} (hτ : IsTargetMap S τ)
    {x y : P} (hx : x ∈ S) (hy : y ∈ S) (hmu : mu S x = mu S y) :
    (τ x = x ↔ τ y = y) ∧
      (Reachable S x (τ x) ↔ Reachable S y (τ y)) := by
  have hr := ft_radius_pos hv
  have hne : S.Nonempty := ⟨x, hx⟩
  obtain ⟨F, hF, hFx⟩ := mlg_iso hv hsec hx hy hmu
  have heq := lte_equivariant hv hsec hτ F hF x hx
  rw [hFx] at heq
  have hc : F.toLocal (center S) = center S := by rw [← center_frame F hne, hF]
  obtain ⟨φ, hiso⟩ := lct_map_data hr hsec hτ
  have hτT := hiso.1.mapsTo hx
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hτT)
  have hτx : τ x ≠ center S := by
    intro h
    have hn := acc_poly_norm (center S) hr.le φ S.card j
    rw [hj, h, sub_self, norm_zero] at hn
    linarith
  have hxc : x ≠ center S := lct_ne_center hr (hsec x hx)
  have hEc : ∀ e ∈ S.erase x, e ≠ center S :=
    fun e he => lct_ne_center hr (hsec e (Finset.mem_of_mem_erase he))
  refine ⟨?_, ?_⟩
  · rw [heq, ← hFx]
    exact ⟨fun h => by rw [h], fun h => frame_injective F h⟩
  · unfold Reachable
    rw [heq, ← hFx]
    have hE : (S.erase x).image F.toLocal = S.erase (F.toLocal x) := by
      rw [Finset.image_erase (frame_injective F), hF]
    have key := sameSector_frame F (center S) (S.erase x) x (τ x) hxc hτx hEc
    rw [hc, hE] at key
    exact key.symm

theorem lct_actual_map {S : Finset P} (hv : IsValid S) (hsec : ∀ x ∈ S, OnSEC S x) :
    IsTargetMap S (target S) := by
  have hex : ∃ τ, IsTargetMap S τ := by
    by_cases ha : HasAxis S
    · exact lct_axis_exists_target hv hsec ha
    · exact acc_exists_target hv hsec ha
  have heq : target S = Classical.choose hex := by
    funext x
    unfold target
    rw [dite_eq_left hex]
  rw [heq]
  exact Classical.choose_spec hex

/-- Every locked Valid set on SEC has a non-movable analogy class. -/
theorem lcl_locked_has_nonmovable {S : Finset P} (hS : IsValid S)
    (hsec : ∀ x ∈ S, OnSEC S x) (hl : IsLocked S) :
    ∃ x ∈ S, ¬ IsMovable S (analogyClass S x) := by
  by_contra! hm
  have hr := ft_radius_pos hS
  have hτ := lct_actual_map hS hsec
  obtain ⟨φ, hiso⟩ := lct_map_data hr hsec hτ
  have hcut : ∃ a : P, ∀ x ∈ S, ∀ y ∈ S,
      cw (center S) a x < cw (center S) a y ↔
        cw (center S) a (target S x) < cw (center S) a (target S y) := by
    by_cases hfix : ∃ a ∈ S, target S a = a
    · obtain ⟨a, ha, ha'⟩ := hfix
      exact ⟨a, lct_fixed_cut hS hsec hτ ha ha'⟩
    · push Not at hfix
      exact lac_cut hS hsec hτ hfix
  obtain ⟨a, ha⟩ := hcut
  have hdiff : ∃ x ∈ S, cw (center S) a x ≠ cw (center S) a (target S x) := by
    by_contra! he
    apply (not_le_of_gt hl.1)
    apply lct_all_fixed hS hsec hτ
    intro x hx
    have ht := hiso.1.mapsTo hx
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 ht
    symm
    apply mlg_eq_of_cw (p := a) _ (he x hx)
    rw [← dist_eq_norm, hsec x hx, ← hj, acc_poly_norm _ hr.le]
  obtain ⟨x, hx, hne, hreach⟩ := lct_cut_reaches hS.2.1 ha hdiff
  apply hl.2
  refine ⟨analogyClass S x, hm x hx, ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩, ?_⟩, ?_⟩
  · simpa [Satisfied, mlg_foot_self hr (hsec x hx), eq_comm] using hne
  · intro y hy
    obtain ⟨hyS, hmu⟩ := Finset.mem_filter.1 hy
    exact (lct_transport hS hsec hτ hx hyS hmu.symm).2.1 hreach

/-- A non-movable singleton in the Bi-aperiodic case makes its movable neighbour class
improvable. -/
theorem lcl_bi_singleton_improves {S : Finset P} (hS : IsValid S)
    (hsec : ∀ x ∈ S, OnSEC S x) (hB : IsBiAperiodic S) {p : P} (hp : p ∈ S)
    (hcl : analogyClass S p = {p}) (hnm : ¬ IsMovable S {p})
    (hm : ∀ x ∈ S, x ≠ p → IsMovable S (analogyClass S x)) :
    ∃ C, IsImprovable S C := by
  have hr := ft_radius_pos hS
  have hn5 := hS.1
  have hn2 : 2 ≤ S.card := by omega
  obtain ⟨v, hv, hclass⟩ := lcl_bi_axis hS hsec hB
  have hpfix : reflect (center S) v p = p := by
    have hh : reflect (center S) v p ∈ ({p, reflect (center S) v p} : Finset P) := by simp
    rw [← hclass p hp, hcl, Finset.mem_singleton] at hh
    exact hh
  have hτ := lct_actual_map hS hsec
  have htp : target S p = p :=
    lct_fixed_on_axis hr hsec hτ hp ⟨v, hv, lct_reflect_fixed_on_line hpfix⟩
  let q := cwNext S p
  obtain ⟨hqne, hq⟩ := Finset.mem_erase.1 (fc_next_spec (lct_erase_nonempty hS hp)).1
  have hd : dot v v ≠ 0 := by
    rw [← ucf_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.2 hv.1)
  let F := mlgFrame (center S) (mlgRef v v) (mlgRef_orth hd rfl)
  have href (x : P) : F.toLocal x = reflect (center S) v x := mlgRef_reflect hd x
  have hFS : S.image F.toLocal = S := by
    have he : F.toLocal = reflect (center S) v := funext href
    rw [he]
    exact hv.2
  have hFc : F.toLocal (center S) = center S := mlgFrame_center _ _ _
  have hFd : ¬ 0 < F.R.det := mlgRef_det hd rfl
  have hFp : F.toLocal p = p := (href p).trans hpfix
  let y := F.toLocal q
  have hy : y ∈ S := by
    rw [← hFS]
    exact Finset.mem_image_of_mem _ hq
  have hyp : cwNext S y = p := by
    have hh := fc_next_refl F ⟨p, hp⟩ hS.2.1 hFd hp
    rw [hFS, hFp] at hh
    exact hh
  have hproper : ({p} : Finset P) ≠ S := by
    intro he
    rw [← he, Finset.card_singleton] at hn5
    omega
  have hmerged : Real.pi < cw (center S) y q := by
    apply lt_of_not_ge
    intro hle
    have hes := (lcl_erase_sed_iff hS hsec hy hp hyp).2 hle
    apply hnm
    refine ⟨⟨p, hp, hcl.symm⟩, hproper, ?_⟩
    have he : S \ ({p} : Finset P) = S.erase p := by ext z; simp [and_comm]
    rw [he]
    exact isSED_unique (isSED_center (lct_erase_nonempty hS hp)) hes
  have hgaplt := mlg_gap_lt_pi hS.2.1 hS.2.2.1 hp (lct_erase_nonempty hS hp)
  have hgap : cw (center S) p q = cw (center S) y p := by
    have hh := frame_cw F (center S) q p (lct_ne_center hr (hsec q hq))
      (lct_ne_center hr (hsec p hp))
    rw [hFc, hFp, ite_eq_right hFd] at hh
    exact hh.symm
  have hqgap : Real.pi / 2 < cw (center S) p q := by
    obtain ⟨-, h1⟩ := fc_cw_mem (center S) y q
    have h0 := (fc_cw_mem (center S) y p).1
    have h := fc_cw_trans (center S) y p q
    rw [fc_tm_nonneg (by linarith) (by linarith)] at h
    linarith
  obtain ⟨φ, hiso⟩ := lct_map_data hr hsec hτ
  have htpoly : p ∈ (Finset.range S.card).image (polyVertex (center S) (radius S) φ S.card) := by
    simpa only [htp] using Finset.mem_coe.1 (hiso.1.mapsTo (Finset.mem_coe.2 hp))
  have htstep := hiso.2 p hp
  rw [htp] at htstep
  have htar : cw (center S) p (target S q) = 2 * Real.pi / S.card := by
    rw [htstep]
    exact lct_poly_step _ hr φ hn2 htpoly
  have hnR : (5 : ℝ) ≤ S.card := by exact_mod_cast hn5
  have htangle : 0 < cw (center S) p (target S q) ∧
      cw (center S) p (target S q) < cw (center S) p q := by
    rw [htar]
    constructor
    · positivity
    · calc
        _ < Real.pi / 2 := (div_lt_iff₀ (by positivity)).2 (by nlinarith [Real.pi_pos])
        _ < _ := hqgap
  have hreach : Reachable S q (target S q) := by
    apply lct_reach_backward htangle.2
    intro z hz hle
    obtain ⟨hzq, hzS⟩ := Finset.mem_erase.1 hz
    have hzp : z = p := by
      by_contra hn
      have hmin := (fc_next_spec (lct_erase_nonempty hS hp)).2 z (Finset.mem_erase.2 ⟨hn, hzS⟩)
      exact hzq (fc_theta_inj hS.2.1 hzS hq (le_antisymm hle hmin))
    simpa only [hzp, fc_cw_self] using htangle.1
  have hne : target S q ≠ q := by
    intro he
    exact (lt_irrefl _) (he ▸ htangle.2)
  refine ⟨analogyClass S q, hm q hq hqne, ⟨q, Finset.mem_filter.2 ⟨hq, rfl⟩, ?_⟩, ?_⟩
  · simpa [Satisfied, mlg_foot_self hr (hsec q hq), eq_comm] using hne
  · intro z hz
    obtain ⟨hzS, hmu⟩ := Finset.mem_filter.1 hz
    exact (lct_transport hS hsec hτ hq hzS hmu.symm).2.1 hreach

theorem lte_ss_comp {c : P} {E : Finset P} {x r q : P}
    (h1 : ∀ e ∈ E, cw c x r < cw c x e) (h2 : ∀ e ∈ E, cw c r q < cw c r e) :
    ∀ e ∈ E, cw c x q < cw c x e := by
  intro e he
  have a1 := h1 e he
  have a2 := h2 e he
  have me := fc_cw_mem c x e
  have mq := fc_cw_mem c x q
  have mr := fc_cw_mem c x r
  have t1 := fc_cw_trans c x r e
  rw [fc_tm_nonneg (by linarith) (by linarith)] at t1
  have t2 := fc_cw_trans c x r q
  by_cases hle : cw c x r ≤ cw c x q
  · rw [fc_tm_nonneg (by linarith) (by linarith [(fc_cw_mem c x r).1])] at t2
    linarith
  · push Not at hle
    linarith

theorem lte_ss_pos {c : P} {E : Finset P} {a y z : P}
    (h1 : ∀ e ∈ E, cw c a y < cw c a e) (h2 : ∀ e ∈ E, cw c a z < cw c a e) :
    SameSector c E y z := by
  have my := fc_cw_mem c a y
  have mz := fc_cw_mem c a z
  by_cases hle : cw c a y ≤ cw c a z
  · left
    intro e he
    have me := fc_cw_mem c a e
    have t1 := fc_cw_trans c a y z
    rw [fc_tm_nonneg (by linarith) (by linarith)] at t1
    have t2 := fc_cw_trans c a y e
    rw [fc_tm_nonneg (by linarith [h1 e he]) (by linarith)] at t2
    linarith [h2 e he]
  · push Not at hle
    right
    intro e he
    have me := fc_cw_mem c a e
    have t1 := fc_cw_trans c a z y
    rw [fc_tm_nonneg (by linarith) (by linarith)] at t1
    have t2 := fc_cw_trans c a z e
    rw [fc_tm_nonneg (by linarith [h2 e he]) (by linarith)] at t2
    linarith [h1 e he]

theorem lte_ss_mirror {c : P} {E : Finset P} {y z a : P}
    (h1 : ∀ e ∈ E, cw c y a < cw c y e) (h2 : ∀ e ∈ E, cw c z a < cw c z e) :
    SameSector c E y z := by
  have ma := fc_cw_mem c y a
  have mz := fc_cw_mem c y z
  by_cases hle : cw c y z ≤ cw c y a
  · left
    intro e he
    linarith [h1 e he]
  · push Not at hle
    right
    intro e he
    have me := fc_cw_mem c y e
    have t1 := fc_cw_trans c y z a
    rw [fc_tm_neg (by linarith) (by linarith)] at t1
    have t3 := fc_cw_trans c y z y
    rw [fc_cw_self, zero_sub, fc_tm_neg (by linarith) (by linarith)] at t3
    have t2 := fc_cw_trans c y z e
    have a1 := h1 e he
    have a2 := h2 e he
    by_cases hte : cw c y z ≤ cw c y e
    · rw [fc_tm_nonneg (by linarith) (by linarith)] at t2
      linarith
    · push Not at hte
      rw [fc_tm_neg (by linarith) (by linarith)] at t2
      linarith

/-- Being in the same main sector of `E` around `c` is transitive. -/
theorem lte_sameSector_trans {c : P} {E : Finset P} {x r q : P}
    (h1 : SameSector c E x r) (h2 : SameSector c E r q) : SameSector c E x q := by
  rcases h1 with A1 | B1 <;> rcases h2 with A2 | B2
  · exact Or.inl (lte_ss_comp A1 A2)
  · exact lte_ss_mirror A1 B2
  · exact lte_ss_pos B1 A2
  · exact Or.inr (lte_ss_comp B2 B1)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
