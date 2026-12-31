module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers01
public import MobilityMatters.Survey.UniformCircleFormation.Shared.BasSum
public import MobilityMatters.Survey.UniformCircleFormation.Shared.BasCosCw
public import MobilityMatters.Survey.UniformCircleFormation.Shared.EqcCosSum
public import MobilityMatters.Survey.UniformCircleFormation.Shared.BasTheta0
public import MobilityMatters.Survey.UniformCircleFormation.Shared.P4eRotMod
public import MobilityMatters.Survey.UniformCircleFormation.Shared.P4eRotCancel
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupP3eRot3

@[expose] public section

/-!
# Uniform circle formation in ASYNC: period-3 Bi-periodic completions, SED and angle transport

Source: [Flocchini2017Uniform] (arXiv version), Obs. 5.2.25 p. 50, Lemma 5.2.24 p. 50, Lemma 5.2.26 p. 50-51. Subtask of #1131 (Lemma 5.2.26, #1120, Thm 5.2.29).

| Source | Lean name | Status |
| --- | --- | --- |
| Obs. 5.2.25 p. 50, Lemma 5.2.24 p. 50, Lemma 5.2.26 p. 50-51 | `pt3_sed` | PROVED |

Proof notes. With period 3 the clockwise angle sequence `α` of every point is fixed by the cyclic
shift by 3 and not by the shifts by 1 or 2 (`p3s_rot3`), so `3 ∣ n`. The reversal pairs the three
shifts, so some point `y` has `β^(y) = α^(y)` (or `β` is no `α` at all), and the analogy class of
`y` is its strong class `{cwSeq S y (3j)}` of size `n/3` (`p3s_class`); `hF` puts it outside `M` and
on `SEC(S)`. No clockwise gap exceeds `π` (a gap `w > π` and the gap three steps on, which has the
same `θ`, would already sum to `2π`), so the gaps equal the `θ`s and repeat with period 3; the
class is the regular `n/3`-gon (`p3s_gap`). The cosine sum over a regular polygon vanishes, so
every closed half-plane through the centre contains a class point (`p3s_half`), which gives
`SED(T) = SED(S)`. Points move on their own rays, so `T` is not Co-radial and keeps the angle
sequences (`pcd_alpha`).

Helpers `p3s_cw_add`, `p3s_mono`, `p3s_sum`, `p3s_cos_sum`, `p3s_normsq`,
`p3s_cos_cw`, `p3s_theta0` are copies of `eqc_*` (AsyncPreRegularCoverEqui.lean), restated so that
no other proof file is imported; the shared facts on `cwSeq`, `alphaSeq`, norms and inner products (`ucf_*`) come from Shared/Helpers01.lean (cleanup #4621). The aliases `p3s_alpha_rot`, `p3s_seq_surj`, `p3s_cnorm`
are kept for other files that use these names.
`p3s_partial` is not a copy: it is the thin application `ucf_cw_partial hC hy` of the proof in Shared/BasSum.lean (cleanup #4863). The hypotheses `hM` and `hMS` are not needed. Axioms: propext,
Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-! ## Copied helpers (origin: `lcl_*`, `ucf_seq_surj`, `eqc_*`) -/


/-- Alias of `ucf_alpha_rot`, kept for the files that still use this name. -/
alias p3s_alpha_rot := ucf_alpha_rot

/-- Alias of `ucf_seq_surj`, kept for the files that still use this name. -/
alias p3s_seq_surj := ucf_seq_surj

/-- If the clockwise angle from `a` to `b` around `c` is not zero, the clockwise angle from `b`
to `a` is `2π` minus it. Thin application of `ucf_cw_rev` (Shared/BasSum.lean, cleanup #4947). -/
theorem p3s_cw_add {c a b : P} (h : cw c a b ≠ 0) : cw c b a = 2 * Real.pi - cw c a b :=
  ucf_cw_rev h

/-- In a set `S` that is not Co-radial, for `i + 1 < |S|` the clockwise angle around the centre
from `y ∈ S` to its `i`-th clockwise successor is strictly less than to its `(i + 1)`-th. -/
theorem p3s_mono {S : Finset P} (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S) {i : ℕ}
    (hi : i + 1 < S.card) :
    cw (center S) y (cwSeq S y i) < cw (center S) y (cwSeq S y (i + 1)) := by
  exact ucf_cw_mono hC hy hi

/-- In a set `S` that is not Co-radial, for `i < |S|` the clockwise angle around the centre from
`y ∈ S` to its `i`-th clockwise successor is the sum of the first `i` consecutive clockwise gaps. Thin application of `ucf_cw_partial` (Shared/BasSum.lean, cleanup #4863). -/
theorem p3s_partial {S : Finset P} (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S) :
    ∀ i, i < S.card → cw (center S) y (cwSeq S y i) =
      ∑ l ∈ Finset.range i, cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) :=
  ucf_cw_partial hC hy

/-- In a set `S` of at least two points that is not Co-radial, the `|S|` consecutive clockwise
gaps around the centre, starting at `y ∈ S`, sum to `2π`. -/
theorem p3s_sum {S : Finset P} (hC : ¬ IsCoRadial S) {y : P} (hy : y ∈ S) (h2 : 2 ≤ S.card) :
    ∑ l ∈ Finset.range S.card, cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) =
      2 * Real.pi := by
  exact ucf_cw_sum hC hy h2

/-- For `m ≥ 2`, the cosines of `m` angles equally spaced by `2π / m` sum to zero. Used by
`p3s_half` for the regular `m`-gon. -/
theorem p3s_cos_sum (β : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    ∑ j ∈ Finset.range m, Real.cos (β + 2 * Real.pi * j / m) = 0 := by
  exact ucf_cos_sum β hm

/-- The squared norm of a point of the plane is the sum of the squares of its two coordinates. -/
theorem p3s_normsq (v : P) : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]


/-- Alias of `ucf_cplx_norm`, kept for the files that still use this name. -/
alias p3s_cnorm := ucf_cplx_norm

/-- For `a ≠ c` and `b ≠ c`, the cosine of the (unoriented) angle `a c b` equals the cosine of the
clockwise angle from `a` to `b` around `c`. Thin application of `ucf_cos_cw` (Shared/BasCosCw.lean, cleanup #4976). -/
theorem p3s_cos_cw {c a b : P} (ha : a ≠ c) (hb : b ≠ c) :
    Real.cos (EuclideanGeometry.angle a c b) = Real.cos (cw c a b) :=
  ucf_cos_cw ha hb

/-- For a nonempty set `S`, two points with the same clockwise angle sequence have the same first
angle `θ` to their clockwise successor. -/
theorem p3s_theta0 {S : Finset P} (hpos : 0 < S.card) {z y : P}
    (hal : alphaSeq S z = alphaSeq S y) :
    theta S z (cwNext S z) = theta S y (cwNext S y) :=
  ucf_theta0 hpos hal

/-! ## Cyclic shifts of a list with three distinct shifts -/

/-- If two rotations of a list by `i ≤ j` agree, the rotation by `j - i` fixes the list. -/
theorem p3s_rot_cancel {A : List ℝ} {i j : ℕ} (hij : i ≤ j) (h : A.rotate i = A.rotate j) :
    A.rotate (j - i) = A :=
  ucf_rot_cancel hij h

/-- If the rotation by `d` fixes a list, the rotation by `i` equals the rotation by `i % d`. -/
theorem p3s_rot_mod {A : List ℝ} {d : ℕ} (h : A.rotate d = A) (i : ℕ) :
    A.rotate i = A.rotate (i % d) :=
  ucf_rot_mod h i

/-- If every rotation of `A` lies in a set `I` of three lists and every list of `I` is a rotation
of `A`, then the rotation by 3 fixes `A` and the rotations by 1 and 2 do not. Applied in
`p3s_class` to the angle sequences of a set of period 3. -/
theorem p3s_rot3 {A : List ℝ} {I : Finset (List ℝ)} (hcard : I.card = 3)
    (hmem : ∀ i, A.rotate i ∈ I) (hsub : ∀ L ∈ I, ∃ i, L = A.rotate i) :
    A.rotate 3 = A ∧ A.rotate 1 ≠ A ∧ A.rotate 2 ≠ A :=
  ucf_rot3 hcard hmem hsub

/-- Two points have the same `mu` (the same analogy class) exactly when the angle sequence of `z`
is the clockwise or the counterclockwise angle sequence of `y`. -/
theorem p3s_mu_iff (S : Finset P) (y z : P) :
    mu S z = mu S y ↔ alphaSeq S z = alphaSeq S y ∨ alphaSeq S z = betaSeq S y := by
  have hcases : ∀ x, mu S x = alphaSeq S x ∨ mu S x = betaSeq S x := by
    intro x
    unfold mu
    rcases le_total (alphaSeq S x) (betaSeq S x) with h | h
    · exact Or.inl (min_eq_left h)
    · exact Or.inr (min_eq_right h)
  constructor
  · intro h
    rcases hcases z with hz | hz <;> rcases hcases y with hy | hy
    · exact Or.inl (hz.symm.trans (h.trans hy))
    · exact Or.inr (hz.symm.trans (h.trans hy))
    · right
      have h1 : betaSeq S z = alphaSeq S y := hz.symm.trans (h.trans hy)
      rw [betaSeq] at h1
      rw [betaSeq, ← h1, List.reverse_reverse]
    · left
      have h1 : betaSeq S z = betaSeq S y := hz.symm.trans (h.trans hy)
      exact List.reverse_injective h1
  · rintro (h | h)
    · unfold mu betaSeq; rw [h]
    · unfold mu betaSeq; rw [h, betaSeq, List.reverse_reverse, min_comm]

/-! ## The class of size `n/3` -/

/-- A set `S` of more than five points, not Co-radial and of period 3, has `3 ∣ |S|`, and some
`y ∈ S` has an angle sequence fixed by the rotation by 3 and an analogy class of `|S| / 3`
points (the points `cwSeq S y (3j)`). -/
theorem p3s_class {S : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S) (hp : period S = 3) :
    S.card % 3 = 0 ∧ ∃ y ∈ S, (alphaSeq S y).rotate 3 = alphaSeq S y ∧
      3 * (S.filter fun z => mu S z = mu S y).card = S.card := by
  have hrot : ∀ w ∈ S, (alphaSeq S w).rotate 3 = alphaSeq S w ∧
      (alphaSeq S w).rotate 1 ≠ alphaSeq S w ∧ (alphaSeq S w).rotate 2 ≠ alphaSeq S w := by
    intro w hw
    refine p3s_rot3 (I := S.image (alphaSeq S)) hp (fun i => ?_) (fun L hL => ?_)
    · rw [← ucf_alpha_rot hC hw i]; exact Finset.mem_image_of_mem _ (fc_seq_mem hw i)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hL
      obtain ⟨i, -, rfl⟩ := ucf_seq_surj hC hw hz
      exact ⟨i, ucf_alpha_rot hC hw i⟩
  obtain ⟨x0, hx0⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨h3, h1, h2⟩ := hrot x0 hx0
  have hn3 : S.card % 3 = 0 := by
    have e : (alphaSeq S x0).rotate S.card = alphaSeq S x0 := by
      have hl : (alphaSeq S x0).length = S.card := List.length_ofFn
      rw [← hl, List.rotate_length]
    rw [p3s_rot_mod h3 S.card] at e
    have : S.card % 3 = 0 ∨ S.card % 3 = 1 ∨ S.card % 3 = 2 := by omega
    rcases this with h | h | h
    · exact h
    · rw [h] at e; exact absurd e h1
    · rw [h] at e; exact absurd e h2
  refine ⟨hn3, ?_⟩
  obtain ⟨y, hy, hyc⟩ : ∃ y ∈ S, ∀ z ∈ S, alphaSeq S z = betaSeq S y →
      alphaSeq S z = alphaSeq S y := by
    by_cases hb : ∃ z ∈ S, alphaSeq S z = betaSeq S x0
    · obtain ⟨z, hz, hzb⟩ := hb
      obtain ⟨k, -, rfl⟩ := ucf_seq_surj hC hx0 hz
      have hA : (alphaSeq S x0).rotate k = (alphaSeq S x0).reverse := by
        rw [← ucf_alpha_rot hC hx0 k, hzb, betaSeq]
      obtain ⟨i0, hi0⟩ : ∃ i0, i0 = 2 * k % 3 := ⟨_, rfl⟩
      have hi03 : i0 < 3 := by omega
      have hl : (alphaSeq S x0).length = S.card := List.length_ofFn
      have hmod : (S.card - (i0 + 3)) % S.card = S.card - (i0 + 3) :=
        Nat.mod_eq_of_lt (by omega)
      have key := List.rotate_reverse (alphaSeq S x0) (S.card - (i0 + 3))
      rw [hl, hmod, show S.card - (S.card - (i0 + 3)) = 3 + i0 by omega, ← List.rotate_rotate,
        h3, ← hA, List.rotate_rotate] at key
      refine ⟨cwSeq S x0 i0, fc_seq_mem hx0 i0, fun z' _ h => ?_⟩
      rw [h, betaSeq, ucf_alpha_rot hC hx0, ← key, p3s_rot_mod h3 (k + (S.card - (i0 + 3))),
        p3s_rot_mod h3 i0]
      congr 1
      omega
    · exact ⟨x0, hx0, fun z hz h => absurd ⟨z, hz, h⟩ hb⟩
  obtain ⟨hB3, hB1, hB2⟩ := hrot y hy
  have hseq_inj : ∀ a b, a < S.card → b < S.card → cwSeq S y a = cwSeq S y b → a = b := by
    intro a b ha hb hab
    have e1 := fc_seq_rank hC hy a ha
    have e2 := fc_seq_rank hC hy b hb
    rw [hab] at e1
    exact e1.symm.trans e2
  have hfil : (S.filter fun z => mu S z = mu S y) =
      (Finset.range (S.card / 3)).image (fun j => cwSeq S y (3 * j)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hz, hmu⟩
      have hal : alphaSeq S z = alphaSeq S y := by
        rcases (p3s_mu_iff S y z).1 hmu with h | h
        · exact h
        · exact hyc z hz h
      obtain ⟨i, hi, rfl⟩ := ucf_seq_surj hC hy hz
      rw [ucf_alpha_rot hC hy, p3s_rot_mod hB3] at hal
      have hi3 : i % 3 = 0 := by
        have : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
        rcases this with h | h | h
        · exact h
        · rw [h] at hal; exact absurd hal hB1
        · rw [h] at hal; exact absurd hal hB2
      exact ⟨i / 3, by omega, by rw [show 3 * (i / 3) = i by omega]⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨fc_seq_mem hy _, (p3s_mu_iff S y _).2 (Or.inl ?_)⟩
      rw [ucf_alpha_rot hC hy, p3s_rot_mod hB3, show 3 * j % 3 = 0 by omega, List.rotate_zero]
  refine ⟨y, hy, hB3, ?_⟩
  rw [hfil, Finset.card_image_of_injOn, Finset.card_range]
  · omega
  · intro a ha b hb hab
    have ha' := Finset.mem_range.1 (Finset.mem_coe.1 ha)
    have hb' := Finset.mem_range.1 (Finset.mem_coe.1 hb)
    have := hseq_inj (3 * a) (3 * b) (by omega) (by omega) hab
    omega

/-! ## The clockwise gaps repeat with period 3 -/

/-- With `|S| = 3m`, `S` of more than five points and not Co-radial, and `y ∈ S` whose angle
sequence is fixed by the rotation by 3, the clockwise angle around the centre from `y` to its
`3j`-th clockwise successor (`3j < |S|`) is `j · 2π / m`: these points form a regular `m`-gon
around the centre. -/
theorem p3s_gap {S : Finset P} {m : ℕ} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (hm : S.card = 3 * m) {y : P} (hy : y ∈ S) (hB3 : (alphaSeq S y).rotate 3 = alphaSeq S y)
    (j : ℕ) (hj : 3 * j < S.card) :
    cw (center S) y (cwSeq S y (3 * j)) = j * (2 * Real.pi / m) := by
  have hzS : ∀ l, cwSeq S y l ∈ S := fun l => fc_seq_mem hy l
  have hnext : ∀ l, cwSeq S y (l + 1) ≠ cwSeq S y l := by
    intro l
    have he : (S.erase (cwSeq S y l)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (hzS l)]; omega
    rw [fc_seq_succ S y l]
    exact Finset.ne_of_mem_erase (fc_next_spec he).1
  have hzc : ∀ l, cwSeq S y l ≠ center S := fun l =>
    fc_ne_center hC (hzS l) (hzS (l + 1)) (hnext l).symm
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, ∀ l, w l = cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, ∀ l, t l = theta S (cwSeq S y l) (cwSeq S y (l + 1)) :=
    ⟨_, fun _ => rfl⟩
  have hwpos : ∀ l, 0 < w l := by
    intro l
    rw [hw]
    refine lt_of_le_of_ne (fc_cw_mem _ _ _).1 (fun h0 => hnext l ?_)
    exact (fc_inj hC (hzS l) (hzS (l + 1)) h0.symm).symm
  have hwlt : ∀ l, w l < 2 * Real.pi := fun l => by rw [hw]; exact (fc_cw_mem _ _ _).2
  have ht0 : ∀ l, 0 ≤ t l := fun l => by rw [ht]; exact EuclideanGeometry.angle_nonneg _ _ _
  have htpi : ∀ l, t l ≤ Real.pi := fun l => by
    rw [ht]; exact EuclideanGeometry.angle_le_pi _ _ _
  have hcos : ∀ l, Real.cos (w l) = Real.cos (t l) := by
    intro l
    rw [hw, ht]
    exact (p3s_cos_cw (hzc l) (hzc (l + 1))).symm
  have hper : ∀ l, cwSeq S y (l + S.card) = cwSeq S y l := by
    intro l
    rw [← ucf_seq_mod hC hy (l + S.card), Nat.add_mod_right, ucf_seq_mod hC hy l]
  have hrot : ∀ l, (alphaSeq S y).rotate (l + 3) = (alphaSeq S y).rotate l := by
    intro l
    rw [show l + 3 = 3 + l by omega, ← List.rotate_rotate, hB3]
  have hpos : 0 < S.card := by omega
  have ht3 : ∀ l, t (l + 3) = t l := by
    intro l
    rw [ht, ht, fc_seq_succ S y (l + 3), fc_seq_succ S y l]
    apply p3s_theta0 hpos
    rw [ucf_alpha_rot hC hy, ucf_alpha_rot hC hy, hrot]
  have htN : ∀ l, t (l + S.card) = t l := by
    intro l
    rw [ht, ht, show l + S.card + 1 = l + 1 + S.card by omega, hper, hper]
  have hwt : ∀ l, w l ≤ Real.pi → w l = t l := fun l h =>
    Real.injOn_cos ⟨(hwpos l).le, h⟩ ⟨ht0 l, htpi l⟩ (hcos l)
  have hsumN : ∑ l ∈ Finset.range S.card, w l = 2 * Real.pi := by
    rw [← p3s_sum hC hy (by omega)]
    exact Finset.sum_congr rfl (fun l _ => hw l)
  have hle : ∀ l < S.card, w l ≤ Real.pi := by
    intro l hl
    by_contra hgt
    push Not at hgt
    have hc2 : t l = 2 * Real.pi - w l := by
      apply Real.injOn_cos ⟨ht0 l, htpi l⟩ ⟨by linarith [hwlt l], by linarith⟩
      rw [Real.cos_two_pi_sub, hcos]
    obtain ⟨l', hl'N, hl'ne, htl'⟩ : ∃ l', l' < S.card ∧ l' ≠ l ∧ t l' = t l := by
      by_cases h3 : l + 3 < S.card
      · exact ⟨l + 3, h3, by omega, ht3 l⟩
      · refine ⟨l + 3 - S.card, by omega, by omega, ?_⟩
        rw [← htN (l + 3 - S.card), show l + 3 - S.card + S.card = l + 3 by omega, ht3]
    have hpair : 2 * Real.pi ≤ w l + w l' := by
      by_cases hw' : w l' ≤ Real.pi
      · rw [hwt l' hw', htl', hc2]; linarith
      · push Not at hw'; linarith
    have hlm : l ∈ Finset.range S.card := Finset.mem_range.2 hl
    have hl'm : l' ∈ (Finset.range S.card).erase l :=
      Finset.mem_erase.2 ⟨hl'ne, Finset.mem_range.2 hl'N⟩
    have hne : (((Finset.range S.card).erase l).erase l').Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hl'm, Finset.card_erase_of_mem hlm,
        Finset.card_range]; omega
    have hrest : 0 < ∑ i ∈ ((Finset.range S.card).erase l).erase l', w i :=
      Finset.sum_pos (fun i _ => hwpos i) hne
    rw [← Finset.add_sum_erase (Finset.range S.card) w hlm,
      ← Finset.add_sum_erase ((Finset.range S.card).erase l) w hl'm] at hsumN
    linarith
  have hwall : ∀ l, w l = t l := by
    intro l
    have hmod : w l = w (l % S.card) := by
      rw [hw, hw, fc_seq_succ S y l, fc_seq_succ S y (l % S.card), ucf_seq_mod hC hy l]
    apply hwt
    rw [hmod]
    exact hle _ (Nat.mod_lt _ hpos)
  have hw3 : ∀ l, w (l + 3) = w l := fun l => by rw [hwall, hwall, ht3]
  have hw3j : ∀ i r, w (3 * i + r) = w r := by
    intro i r
    induction i with
    | zero => simp
    | succ i ih => rw [show 3 * (i + 1) + r = 3 * i + r + 3 by ring, hw3, ih]
  have hsum3 : ∀ i, ∑ l ∈ Finset.range (3 * i), w l = i * (w 0 + w 1 + w 2) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h0 : w (3 * i) = w 0 := by simpa using hw3j i 0
      rw [show 3 * (i + 1) = 3 * i + 1 + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, h0, hw3j i 1,
        show 3 * i + 1 + 1 = 3 * i + 2 by omega, hw3j i 2]
      push_cast; ring
  have hs : (m : ℝ) * (w 0 + w 1 + w 2) = 2 * Real.pi := by
    rw [← hsum3 m, ← hm, hsumN]
  have hm0 : (m : ℝ) ≠ 0 := by
    have : 0 < m := by omega
    exact_mod_cast this.ne'
  have hs' : w 0 + w 1 + w 2 = 2 * Real.pi / m := by
    rw [eq_div_iff hm0]; linear_combination hs
  have e : ∑ l ∈ Finset.range (3 * j), cw (center S) (cwSeq S y l) (cwSeq S y (l + 1)) =
      ∑ l ∈ Finset.range (3 * j), w l := Finset.sum_congr rfl (fun l _ => (hw l).symm)
  rw [p3s_partial hC hy (3 * j) hj, e, hsum3 j, hs']

/-! ## Every closed half-plane through the centre holds a class point -/

/-- Under the hypotheses of `p3s_gap`, every closed half-plane through the centre contains one
of the points `cwSeq S y (3j)`, `3j < |S|`: for every vector `v` one of them has
`⟨x - center S, v⟩ ≥ 0`. Used by `pt3_sed` to keep the smallest enclosing disk. -/
theorem p3s_half {S : Finset P} {m : ℕ} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (hm : S.card = 3 * m) {y : P} (hy : y ∈ S) (hB3 : (alphaSeq S y).rotate 3 = alphaSeq S y)
    (v : P) : ∃ j, 3 * j < S.card ∧ 0 ≤ inner ℝ (cwSeq S y (3 * j) - center S) v := by
  by_cases hv : v = 0
  · exact ⟨0, by omega, by simp [hv]⟩
  have hm2 : 2 ≤ m := by omega
  have hpc : center S + v ≠ center S := by
    intro h; apply hv
    have := congrArg (fun p => p - center S) h
    simpa using this
  obtain ⟨a, ha⟩ : ∃ a, a = cw (center S) y (center S + v) := ⟨_, rfl⟩
  have hcos : ∀ j, 3 * j < S.card →
      Real.cos (cw (center S) (cwSeq S y (3 * j)) (center S + v)) =
        Real.cos (-a + 2 * Real.pi * j / m) := by
    intro j hj
    rw [fc_cw_trans (center S) y (cwSeq S y (3 * j)) (center S + v), ← ha,
      p3s_gap h5 hC hm hy hB3 j hj, toIcoMod, zsmul_eq_mul, Real.cos_sub_int_mul_two_pi,
      ← Real.cos_neg]
    congr 1
    ring
  have hsum := p3s_cos_sum (-a) hm2
  obtain ⟨j, hj, hle⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 (by omega))
    (show ∑ j ∈ Finset.range m, (0 : ℝ) ≤
      ∑ j ∈ Finset.range m, Real.cos (-a + 2 * Real.pi * j / m) by
        rw [hsum, Finset.sum_const_zero])
  have hj3 : 3 * j < S.card := by have := Finset.mem_range.1 hj; omega
  refine ⟨j, hj3, ?_⟩
  have hk : cwSeq S y (3 * j) ≠ center S := by
    have hzS := fc_seq_mem hy (3 * j)
    have hne : cwNext S (cwSeq S y (3 * j)) ≠ cwSeq S y (3 * j) := by
      have he : (S.erase (cwSeq S y (3 * j))).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hzS]; omega
      exact Finset.ne_of_mem_erase (fc_next_spec he).1
    exact fc_ne_center hC hzS (fc_next_mem hzS) hne.symm
  have key := InnerProductGeometry.cos_angle_mul_norm_mul_norm
    (cwSeq S y (3 * j) - center S) (center S + v - center S)
  have hang : Real.cos (InnerProductGeometry.angle (cwSeq S y (3 * j) - center S)
      (center S + v - center S)) = Real.cos (cw (center S) (cwSeq S y (3 * j)) (center S + v)) :=
    p3s_cos_cw hk hpc
  rw [hang, hcos j hj3, add_sub_cancel_left] at key
  rw [← key]
  exact mul_nonneg hle (by positivity)

/-- Obs. 5.2.25 and the setup of Lemma 5.2.26 (period 3). For a set `S` of more than five points,
not Co-radial, of class 3 and period 3, let `g` be injective on `S`, fix the points outside `M`
and move each point of `M` along its own ray from the centre to a distance between
`radius S / 3` and `radius S`. If every point of an analogy class of `|S| / 3` points is outside
`M` and on `SEC(S)` (`hF`), then `T = g(S)` has the centre and radius of `S`, is not
Co-radial, and `alphaSeq T (g x) = alphaSeq S x` for every `x ∈ S`. The hypotheses `hM`,
`hMS` and `h3` are not used. -/
theorem pt3_sed {S M T : Finset P} {g : P → P} (h5 : 5 < S.card)
    (hC : ¬ IsCoRadial S) (h3 : ucfClass S = 3) (hp : period S = 3)
    (hM : 3 * M.card = 2 * S.card) (hMS : M ⊆ S)
    (hF : ∀ x ∈ S, 3 * (S.filter fun y => mu S y = mu S x).card = S.card →
      x ∉ M ∧ OnSEC S x)
    (hinj : Set.InjOn g S) (hT : T = S.image g) (hfix : ∀ x ∈ S, x ∉ M → g x = x)
    (hray : ∀ x ∈ M, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) ∧
      radius S / 3 ≤ dist (g x) (center S) ∧ dist (g x) (center S) ≤ radius S) :
    center T = center S ∧ radius T = radius S ∧ ¬ IsCoRadial T ∧
      ∀ x ∈ S, alphaSeq T (g x) = alphaSeq S x := by
  have _h1 := hM
  have _h2 := hMS
  have _h3 := h3
  subst hT
  obtain ⟨hn3, y, hy, hB3, hcl⟩ := p3s_class h5 hC hp
  obtain ⟨m, hm⟩ : ∃ m, S.card = 3 * m := ⟨S.card / 3, by omega⟩
  have horb : ∀ j, 3 * j < S.card → cwSeq S y (3 * j) ∉ M ∧ OnSEC S (cwSeq S y (3 * j)) := by
    intro j hj
    have hmu : mu S (cwSeq S y (3 * j)) = mu S y := by
      refine (p3s_mu_iff S y _).2 (Or.inl ?_)
      rw [ucf_alpha_rot hC hy, p3s_rot_mod hB3, show 3 * j % 3 = 0 by omega, List.rotate_zero]
    apply hF _ (fc_seq_mem hy _)
    rw [hmu]
    exact hcl
  have horbT : ∀ j, 3 * j < S.card → cwSeq S y (3 * j) ∈ S.image g := by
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
    obtain ⟨j, hj, hin⟩ := p3s_half h5 hC hm hy hB3 (center S - c')
    have hkT := horbT j hj
    have hkon : dist (cwSeq S y (3 * j)) (center S) = radius S := (horb j hj).2
    have hkc' := hc' _ hkT
    have e1 : cwSeq S y (3 * j) - c' = (cwSeq S y (3 * j) - center S) + (center S - c') := by
      abel
    have hsq : radius S ^ 2 ≤ dist (cwSeq S y (3 * j)) c' ^ 2 := by
      rw [dist_eq_norm, e1, norm_add_sq_real, ← dist_eq_norm, hkon]
      nlinarith [sq_nonneg ‖center S - c'‖]
    have h0 : 0 ≤ dist (cwSeq S y (3 * j)) c' := dist_nonneg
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
