module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.PeriodicFourGap
public import MobilityMatters.Survey.UniformCircleFormation.Shared.BasSum
public import MobilityMatters.Survey.UniformCircleFormation.Shared.BasCosCw
public import MobilityMatters.Survey.UniformCircleFormation.Shared.EqcCosSum
public import MobilityMatters.Survey.UniformCircleFormation.Shared.BasTheta0
public import MobilityMatters.Survey.UniformCircleFormation.Shared.P4eRotMod
public import MobilityMatters.Survey.UniformCircleFormation.Shared.P4eRotCancel
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupP4eRot4

@[expose] public section

/-!
# Uniform circle formation in ASYNC: period-4 Bi-periodic completions, SED and angle transport

Source: [Flocchini2017Uniform] (arXiv version), Obs. 5.2.27 p. 51, Lemma 5.2.24 p. 50, Lemma 5.2.28 pp. 51-52. Subtask of #1132 (Lemma 5.2.28, #1120, Thm 5.2.29).

Restubbed 24 Nov 2026: the first stub was false (counterexample `p4sx_pt4_sed_false` by deepak,
kept in the file history of #1147: a Uni-periodic set with non-movers in a half-plane). The
hypotheses now include `IsBiPeriodic S` and that `M` is one analogy class, so the non-movers are
the union of two whole classes of size `n/4` on `SEC` (Obs. 5.2.27), each a regular polygon
centred at `center S`, which pins `SED`.

| Source | Lean name | Status |
| --- | --- | --- |
| Obs. 5.2.27 p. 51, Lemma 5.2.24 p. 50, Lemma 5.2.28 pp. 51-52 | `pt4_sed` | PROVED |

Proof notes. With period 4 the clockwise angle sequence `α` of every point is fixed by the cyclic
shift by 4 and not by the shifts by 1, 2 or 3 (`p4s_rot4`), so `4 ∣ n` (`p4s_per`). Since
`2|M| = n`, some `y ∈ S` is not in `M`. Every point `cwSeq S y (4j)` has the angle sequence of `y`,
hence the same `μ`; as `M` is one analogy class and `y ∉ M`, none of them is in `M`, so by `hF`
they all lie on `SEC(S)` and are fixed by `g`. No clockwise gap exceeds `π` and the gaps repeat with
period 4 (`p4s_gap`), so these points form the regular `n/4`-gon; its cosine sum vanishes, so every
closed half-plane through the centre contains one of them (`p4s_half`), which gives
`SED(T) = SED(S)`. Points move on their own rays, so `T` is not Co-radial and keeps the angle
sequences (`pcd_alpha`).

Helpers `p4s_*` up to `p4s_rot_mod` are copies of the `p3s_*` helpers of
AsyncPreRegularCoverPeriodicThreeSED.lean (#1144; themselves copies of `eqc_*`), restated so that
no other proof file is imported; the shared facts on `cwSeq`, `alphaSeq`, norms and inner products (`ucf_*`) come from Shared/Helpers01.lean (cleanup #4621). The aliases `p4s_*` of `ucf_*` are kept for other files.
`p4s_rot4` is not a copy: it is the thin application `ucf_rot4` of the proof in Shared/DupP4eRot4.lean (cleanup #6665).
`p4s_partial` is not a copy: it is the thin application `ucf_cw_partial hC hy` of the proof in Shared/BasSum.lean (cleanup #4863). The
hypotheses `h3` and `hB` are not needed (`hMc` already makes the non-movers whole analogy
classes). Axioms: propext, Classical.choice, Quot.sound.
-/
namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-! ## Aliases kept for other files, and copied helpers (origin: `eqc_*`) -/

/-- Alias of `ucf_seq_mul`, kept for the files that still use this name. -/
alias p4s_seq_mul := ucf_seq_mul

/-- Alias of `ucf_seq_add`, kept for the files that still use this name. -/
alias p4s_seq_add := ucf_seq_add

/-- Alias of `ucf_alpha_rot`, kept for the files that still use this name. -/
alias p4s_alpha_rot := ucf_alpha_rot

/-- Alias of `ucf_seq_surj`, kept for the files that still use this name. -/
alias p4s_seq_surj := ucf_seq_surj

/-- Copied helper: a nonzero clockwise angle and its reverse add up to `2π`. Thin application of `ucf_cw_rev` (Shared/BasSum.lean, cleanup #4947). -/
theorem p4s_cw_add {c a b : P} (h : cw c a b ≠ 0) : cw c b a = 2 * Real.pi - cw c a b :=
  ucf_cw_rev h

/-- Copied helper: for a non-Co-radial set, the clockwise angle from `y` strictly increases along
the first `|S|` points of the clockwise sequence from `y`. -/
theorem p4s_mono {S : Finset P} (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S) {i : ℕ}
    (hi : i + 1 < S.card) :
    cw (center S) y (cwSeq S y i) < cw (center S) y (cwSeq S y (i + 1)) := by
  exact ucf_cw_mono hC hy hi

/-- For `i < |S|`, the clockwise angle from `y` to its `i`-th clockwise point is the
sum of the first `i` consecutive clockwise gaps. Thin application of `ucf_cw_partial` (Shared/BasSum.lean, cleanup #4863). -/
theorem p4s_partial {S : Finset P} (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S) :
    ∀ i, i < S.card → cw (center S) y (cwSeq S y i) =
      ∑ l ∈ Finset.range i, cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) :=
  ucf_cw_partial hC hy

/-- Copied helper: for a non-Co-radial set with at least two points, the `|S|` consecutive clockwise
gaps around the centre sum to `2π`. -/
theorem p4s_sum {S : Finset P} (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S) (h2 : 2 ≤ S.card) :
    ∑ l ∈ Finset.range S.card, cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) =
      2 * Real.pi := by
  exact ucf_cw_sum hC hy h2

/-- The cosines of `m ≥ 2` equally spaced angles `β + 2πj/m`, `j < m`, sum to `0` (telescoping with
`2 sin(π/m)`). -/
theorem p4s_cos_sum (β : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    ∑ j ∈ Finset.range m, Real.cos (β + 2 * Real.pi * j / m) = 0 := by
  exact ucf_cos_sum β hm

/-- The squared norm of a point of the plane in coordinates. -/
theorem p4s_normsq (v : P) : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 :=
  ucf_p4_normsq v


/-- Alias of `ucf_cplx_norm`, kept for the files that still use this name. -/
alias p4s_cnorm := ucf_cplx_norm

/-- For `a, b` different from `c`, the unoriented angle `∠ a c b` and the clockwise angle `cw c a b`
have the same cosine. Thin application of `ucf_cos_cw` (Shared/BasCosCw.lean, cleanup #4976). -/
theorem p4s_cos_cw {c a b : P} (ha : a ≠ c) (hb : b ≠ c) :
    Real.cos (EuclideanGeometry.angle a c b) = Real.cos (cw c a b) :=
  ucf_cos_cw ha hb

/-- Points with the same angle sequence (in a nonempty set) have the same angle to their clockwise
successor, the first entry of the sequence. -/
theorem p4s_theta0 {S : Finset P} (hpos : 0 < S.card) {z y : P}
    (hal : alphaSeq S z = alphaSeq S y) :
    theta S z (cwNext S z) = theta S y (cwNext S y) :=
  ucf_theta0 hpos hal

/-! ## Cyclic shifts of a list with three distinct shifts -/

/-- If two rotations `A.rotate i` and `A.rotate j` with `i ≤ j` agree, then `A` is fixed by the
rotation by `j - i`. -/
theorem p4s_rot_cancel {A : List ℝ} {i j : ℕ} (hij : i ≤ j) (h : A.rotate i = A.rotate j) :
    A.rotate (j - i) = A :=
  ucf_rot_cancel hij h

/-- If `A` is fixed by the rotation by `d`, then the rotation by `i` equals the rotation by `i % d`.
-/
theorem p4s_rot_mod {A : List ℝ} {d : ℕ} (h : A.rotate d = A) (i : ℕ) :
    A.rotate i = A.rotate (i % d) :=
  ucf_rot_mod h i

/-! ## Cyclic shifts of a list with four distinct shifts -/

/-- If the rotations of `A` take exactly the four values of `I`, then `A` is fixed by the rotation
by 4 and not by the rotations by 1, 2 or 3. Thin application of `ucf_rot4` (Shared/DupP4eRot4.lean, cleanup #6665). -/
theorem p4s_rot4 {A : List ℝ} {I : Finset (List ℝ)} (hcard : I.card = 4)
    (hmem : ∀ i, A.rotate i ∈ I) (hsub : ∀ L ∈ I, ∃ i, L = A.rotate i) :
    A.rotate 4 = A ∧ A.rotate 1 ≠ A ∧ A.rotate 2 ≠ A ∧ A.rotate 3 ≠ A :=
  ucf_rot4 hcard hmem hsub

/-- Period 4 (`period S = 4`, four distinct angle sequences) for a non-Co-radial set of more than
five points: `4 ∣ |S|` and every angle sequence is fixed by the rotation by 4. -/
theorem p4s_per {S : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S) (hp : period S = 4) :
    S.card % 4 = 0 ∧ ∀ w ∈ S, (alphaSeq S w).rotate 4 = alphaSeq S w := by
  have hrot : ∀ w ∈ S, (alphaSeq S w).rotate 4 = alphaSeq S w ∧
      (alphaSeq S w).rotate 1 ≠ alphaSeq S w ∧ (alphaSeq S w).rotate 2 ≠ alphaSeq S w ∧
      (alphaSeq S w).rotate 3 ≠ alphaSeq S w := by
    intro w hw
    refine p4s_rot4 (I := S.image (alphaSeq S)) hp (fun i => ?_) (fun L hL => ?_)
    · rw [← ucf_alpha_rot hC hw i]; exact Finset.mem_image_of_mem _ (fc_seq_mem hw i)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hL
      obtain ⟨i, -, rfl⟩ := ucf_seq_surj hC hw hz
      exact ⟨i, ucf_alpha_rot hC hw i⟩
  obtain ⟨x0, hx0⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨h4, h1, h2, h3⟩ := hrot x0 hx0
  refine ⟨?_, fun w hw => (hrot w hw).1⟩
  have e : (alphaSeq S x0).rotate S.card = alphaSeq S x0 := by
    have hl : (alphaSeq S x0).length = S.card := List.length_ofFn
    rw [← hl, List.rotate_length]
  rw [p4s_rot_mod h4 S.card] at e
  have : S.card % 4 = 0 ∨ S.card % 4 = 1 ∨ S.card % 4 = 2 ∨ S.card % 4 = 3 := by omega
  rcases this with h | h | h | h
  · exact h
  · rw [h] at e; exact absurd e h1
  · rw [h] at e; exact absurd e h2
  · rw [h] at e; exact absurd e h3

/-! ## The clockwise gaps repeat with period 4 -/

/-- With `|S| = 4m` and the angle sequence of `y` fixed by the rotation by 4, the clockwise angle
from `y` to its `4j`-th clockwise point is `j · 2π/m` (`4j < |S|`): these points form a regular
`m`-gon around the centre. The proof shows that no clockwise gap exceeds `π`, so the gaps equal the
angles of the sequence and repeat with period 4. -/
theorem p4s_gap {S : Finset P} {m : ℕ} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (hm : S.card = 4 * m) {y : P} (hy : y ∈ S) (hB4 : (alphaSeq S y).rotate 4 = alphaSeq S y)
    (j : ℕ) (hj : 4 * j < S.card) :
    cw (center S) y (cwSeq S y (4 * j)) = j * (2 * Real.pi / m) :=
  (ucf_p4_gap h5 hC hm hy hB4).2.1 j hj

/-! ## Every closed half-plane through the centre holds a point of the regular `n/4`-gon -/

/-- Under the hypotheses of `p4s_gap`, every closed half-plane through the centre `center S` (normal
`v`) holds one of the points `cwSeq S y (4j)`, `4j < |S|`. -/
theorem p4s_half {S : Finset P} {m : ℕ} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (hm : S.card = 4 * m) {y : P} (hy : y ∈ S) (hB4 : (alphaSeq S y).rotate 4 = alphaSeq S y)
    (v : P) : ∃ j, 4 * j < S.card ∧ 0 ≤ inner ℝ (cwSeq S y (4 * j) - center S) v := by
  by_cases hv : v = 0
  · exact ⟨0, by omega, by simp [hv]⟩
  have hm2 : 2 ≤ m := by omega
  have hpc : center S + v ≠ center S := by
    intro h; apply hv
    have := congrArg (fun p => p - center S) h
    simpa using this
  obtain ⟨a, ha⟩ : ∃ a, a = cw (center S) y (center S + v) := ⟨_, rfl⟩
  have hcos : ∀ j, 4 * j < S.card →
      Real.cos (cw (center S) (cwSeq S y (4 * j)) (center S + v)) =
        Real.cos (-a + 2 * Real.pi * j / m) := by
    intro j hj
    rw [fc_cw_trans (center S) y (cwSeq S y (4 * j)) (center S + v), ← ha,
      p4s_gap h5 hC hm hy hB4 j hj, toIcoMod, zsmul_eq_mul, Real.cos_sub_int_mul_two_pi,
      ← Real.cos_neg]
    congr 1
    ring
  have hsum := p4s_cos_sum (-a) hm2
  obtain ⟨j, hj, hle⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 (by omega))
    (show ∑ j ∈ Finset.range m, (0 : ℝ) ≤
      ∑ j ∈ Finset.range m, Real.cos (-a + 2 * Real.pi * j / m) by
        rw [hsum, Finset.sum_const_zero])
  have hj4 : 4 * j < S.card := by have := Finset.mem_range.1 hj; omega
  refine ⟨j, hj4, ?_⟩
  have hk : cwSeq S y (4 * j) ≠ center S := by
    have hzS := fc_seq_mem hy (4 * j)
    have hne : cwNext S (cwSeq S y (4 * j)) ≠ cwSeq S y (4 * j) := by
      have he : (S.erase (cwSeq S y (4 * j))).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hzS]; omega
      exact Finset.ne_of_mem_erase (fc_next_spec he).1
    exact fc_ne_center hC hzS (fc_next_mem hzS) hne.symm
  have key := InnerProductGeometry.cos_angle_mul_norm_mul_norm
    (cwSeq S y (4 * j) - center S) (center S + v - center S)
  have hang : Real.cos (InnerProductGeometry.angle (cwSeq S y (4 * j) - center S)
      (center S + v - center S)) = Real.cos (cw (center S) (cwSeq S y (4 * j)) (center S + v)) :=
    p4s_cos_cw hk hpc
  rw [hang, hcos j hj4, add_sub_cancel_left] at key
  rw [← key]
  exact mul_nonneg hle (by positivity)

/-- Obs. 5.2.27 with Lemmas 5.2.24 and 5.2.28 (setup) of [Flocchini2017Uniform]: for a period-4
non-Co-radial set of more than five points whose moving set `M` is one analogy class of size `n/2`,
with every non-mover on `SEC` in a class of size `n/4`, a map `g` injective on `S` that fixes the
non-movers and moves each point of `M` along its own ray to distance between `radius S / 3` and
`radius S` gives `T = g(S)` with the same centre and radius, not Co-radial, and with the angle
sequences of `S` (`hB`, `h3` and `hMS` are not used). -/
theorem pt4_sed {S M T : Finset P} {g : P → P} (h5 : 5 < S.card)
    (hC : ¬ IsCoRadial S) (h3 : ucfClass S = 3) (hp : period S = 4)
    (hM : 2 * M.card = S.card) (hMS : M ⊆ S)
    (hF : ∀ x ∈ S, x ∉ M →
      OnSEC S x ∧ 4 * (S.filter fun y => mu S y = mu S x).card = S.card)
    (hB : IsBiPeriodic S) (hMc : ∃ z ∈ S, M = analogyClass S z)
    (hinj : Set.InjOn g S) (hT : T = S.image g) (hfix : ∀ x ∈ S, x ∉ M → g x = x)
    (hray : ∀ x ∈ M, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) ∧
      radius S / 3 ≤ dist (g x) (center S) ∧ dist (g x) (center S) ≤ radius S) :
    center T = center S ∧ radius T = radius S ∧ ¬ IsCoRadial T ∧
      ∀ x ∈ S, alphaSeq T (g x) = alphaSeq S x := by
  have _h1 := h3
  have _h2 := hB
  have _h4 := hMS
  subst hT
  obtain ⟨hn4, hrot⟩ := p4s_per h5 hC hp
  obtain ⟨m, hm⟩ : ∃ m, S.card = 4 * m := ⟨S.card / 4, by omega⟩
  obtain ⟨y, hy, hyM⟩ : ∃ y ∈ S, y ∉ M := by
    by_contra h
    push Not at h
    have := Finset.card_le_card (show S ⊆ M from fun x hx => h x hx)
    omega
  have hB4 := hrot y hy
  obtain ⟨z, -, hMz⟩ := hMc
  have horb : ∀ j, 4 * j < S.card → cwSeq S y (4 * j) ∉ M ∧ OnSEC S (cwSeq S y (4 * j)) := by
    intro j hj
    have hal : alphaSeq S (cwSeq S y (4 * j)) = alphaSeq S y := by
      rw [ucf_alpha_rot hC hy, p4s_rot_mod hB4, show 4 * j % 4 = 0 by omega, List.rotate_zero]
    have hmu : mu S (cwSeq S y (4 * j)) = mu S y := by
      unfold mu betaSeq; rw [hal]
    have hnot : cwSeq S y (4 * j) ∉ M := by
      intro h
      apply hyM
      rw [hMz, analogyClass, Finset.mem_filter] at h ⊢
      exact ⟨hy, hmu.symm.trans h.2⟩
    exact ⟨hnot, (hF _ (fc_seq_mem hy _) hnot).1⟩
  have horbT : ∀ j, 4 * j < S.card → cwSeq S y (4 * j) ∈ S.image g := by
    intro j hj
    rw [← hfix _ (fc_seq_mem hy _) (horb j hj).1]
    exact Finset.mem_image_of_mem _ (fc_seq_mem hy _)
  have hTcov : ∀ t ∈ S.image g, dist t (center S) ≤ radius S := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
    by_cases hxM : x ∈ M
    · obtain ⟨k, -, -, -, hle⟩ := hray x hxM
      exact hle
    · rw [hfix x hx hxM]
      exact (isSED_center ⟨x, hx⟩).1 x hx
  have hSED : IsSED (S.image g) (center S) (radius S) := by
    refine ⟨hTcov, fun c' ρ' hc' => ?_⟩
    obtain ⟨j, hj, hin⟩ := p4s_half h5 hC hm hy hB4 (center S - c')
    have hkT := horbT j hj
    have hkon : dist (cwSeq S y (4 * j)) (center S) = radius S := (horb j hj).2
    have hkc' := hc' _ hkT
    have e1 : cwSeq S y (4 * j) - c' = (cwSeq S y (4 * j) - center S) + (center S - c') := by
      abel
    have hsq : radius S ^ 2 ≤ dist (cwSeq S y (4 * j)) c' ^ 2 := by
      rw [dist_eq_norm, e1, norm_add_sq_real, ← dist_eq_norm, hkon]
      nlinarith [sq_nonneg ‖center S - c'‖]
    have h0 : 0 ≤ dist (cwSeq S y (4 * j)) c' := dist_nonneg
    have hR : 0 ≤ radius S := by rw [← hkon]; exact dist_nonneg
    nlinarith
  have hTne : (S.image g).Nonempty := ⟨_, horbT 0 (by omega)⟩
  obtain ⟨hcT, hrT⟩ := isSED_unique (isSED_center hTne) hSED
  have hray' : ∀ x ∈ S, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) := by
    intro x hx
    by_cases hxM : x ∈ M
    · obtain ⟨k, hk, he, -, -⟩ := hray x hxM
      exact ⟨k, hk, he⟩
    · exact ⟨1, one_pos, by rw [hfix x hx hxM, one_smul]⟩
  have hCT : ¬ IsCoRadial (S.image g) := by
    rintro ⟨a, ha, b, hb, hab, hsr⟩
    obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨x2, hx2, rfl⟩ := Finset.mem_image.1 hb
    rw [hcT] at hsr
    obtain ⟨k1, hk1, he1⟩ := hray' x1 hx1
    obtain ⟨k2, hk2, he2⟩ := hray' x2 hx2
    rw [he1, he2] at hsr
    have hx12 : x1 ≠ x2 := fun h => hab (by rw [h])
    have hne1 : x1 - center S ≠ 0 := sub_ne_zero.2 (fc_ne_center hC hx1 hx2 hx12)
    have hne2 : x2 - center S ≠ 0 := sub_ne_zero.2 (fc_ne_center hC hx2 hx1 hx12.symm)
    have hr1 : SameRay ℝ (x1 - center S) (k1 • (x1 - center S)) :=
      SameRay.sameRay_nonneg_smul_right _ hk1.le
    have hr2 : SameRay ℝ (k2 • (x2 - center S)) (x2 - center S) :=
      SameRay.sameRay_nonneg_smul_left _ hk2.le
    have h12 := hr1.trans hsr (fun h => absurd h (smul_ne_zero hk1.ne' hne1))
    have h123 := h12.trans hr2 (fun h => absurd h (smul_ne_zero hk2.ne' hne2))
    exact hC ⟨x1, hx1, x2, hx2, hx12, h123⟩
  exact ⟨hcT, hrT, hCT, fun x hx => pcd_alpha rfl hinj hcT hCT hray' hx⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
