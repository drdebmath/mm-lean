module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFinite
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameReloc
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBiAllSEC
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers05

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Biangular completions with two strong classes on SEC (Lemma 5.2.17)

Source: [Flocchini2017Uniform] (arXiv version), Lemmas 5.2.15, 5.2.16, 5.2.17 pp. 44-45 (with
Lemma 5.2.1, Obs. 5.2.6, Lemmas 5.2.7-5.2.9, Obs. 5.2.13, Obs. 4.1.1), Thm 5.2.19 case (a) p. 46.
Subtask of #1128 (#1108, Thm 5.2.19).

If two points on `SEC` are not strongly analogous, the points strictly inside `SEC` that slide
radially (within `[R/3, R]`, the others fixed) have finitely many Pre-regular completions: the
points on `SEC(S)` stay, so a completion `T` has the same `SED`, the same angle sequences
(`pcd_alpha`) and is Biangular with two non-strongly-analogous points on `SEC(T)`; by Lemma 5.2.17
every point of `T` lies on `SEC`, so each mover goes to its footprint and `T` is unique.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.17, Thm 5.2.19 case (a) | `bi_completions_finite_two` | PROVED (via `bi_preRegular_all_on_sec`, Lemma 5.2.17 for Pre-regular sets, subtask #1353) |
| completions keep `SED` (points on `SEC` are not movers) | `btw_sed` | PROVED |
| the unique candidate completion (movers at their footprints) | `btwG` | DEFINITION |

Proof. A completion `T = S.image g` keeps the points on `SEC(S)` (they are not strictly inside) and
lies in `SED(S)`, so `SED(T) = SED(S)` (`btw_sed`, via `fr_sed_super`). Movers stay on their rays,
so `T` is not Co-radial, its centre is not in `T`, it is not Half-disk (signs of `cross` are kept)
and it has the same angle sequences (`pcd_alpha`) and class (`pcd_class`): Biangular, with the two
given points of `S` on `SEC(T)` still not strongly analogous. Lemma 5.2.17
(`bi_preRegular_all_on_sec`) puts every point of `T` on `SEC`, so each mover is at distance `R` on
its ray: `g = btwG S M` on `S`, and the completions form at most one set. Axioms:
propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- The completion with every mover on `SEC`: each point of `M` slides along its ray to its
footprint at distance `radius S`, the other points stay. -/
def btwG (S M : Finset P) (x : P) : P :=
  if x ∈ M then center S + (radius S / dist x (center S)) • (x - center S) else x

/-- A radial completion keeps `SED`: the points on `SEC(S)` are not movers (they are not strictly
inside `SEC`), and the movers stay in `SED(S)`. -/
theorem btw_sed {S M T : Finset P} (hS : S.Nonempty)
    (hM : ∀ x ∈ M, dist x (center S) < radius S) {g : P → P} (hT : T = S.image g)
    (hfix : ∀ x ∈ S, x ∉ M → g x = x) (hle : ∀ x ∈ M, dist (g x) (center S) ≤ radius S) :
    center T = center S ∧ radius T = radius S := by
  have hE : extPts S ⊆ T := by
    intro x hx
    obtain ⟨hxS, hon⟩ := fc_ext_mem hx
    have hxM : x ∉ M := fun h => by
      have := hM x h
      unfold OnSEC at hon
      linarith
    rw [hT, ← hfix x hxS hxM]
    exact Finset.mem_image_of_mem _ hxS
  have hcov : ∀ t ∈ T, dist t (center S) ≤ radius S := by
    intro t ht
    rw [hT] at ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
    by_cases hxM : x ∈ M
    · exact hle x hxM
    · rw [hfix x hx hxM]
      exact (isSED_center hS).1 x hx
  have hTne : T.Nonempty := by rw [hT]; exact hS.image g
  exact isSED_unique (isSED_center hTne) (fr_sed_super hS hE hcov)

/-- Lemma 5.2.17 (Thm 5.2.19 case (a)): with two non-strongly-analogous points on `SEC`, internal
movers have finitely many Pre-regular radial completions. -/
theorem bi_completions_finite_two {S M : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (h1 : ucfClass S = 1) (hH : ¬ IsHalfDisk S) (hc : center S ∉ S) (hMS : M ⊆ S)
    (hM : ∀ x ∈ M, dist x (center S) < radius S)
    (hxy : ∃ x ∈ S, ∃ y ∈ S, OnSEC S x ∧ OnSEC S y ∧ alphaSeq S x ≠ alphaSeq S y) :
    (radialCompletions S M).Finite := by
  have _hMS := hMS
  have hS : S.Nonempty := Finset.card_pos.1 (by omega)
  refine (Set.finite_singleton (S.image (btwG S M))).subset ?_
  rintro T ⟨hTP, g, hinj, hTe, hfix, hray⟩
  rw [Set.mem_singleton_iff]
  subst hTe
  have hray' : ∀ x ∈ S, ∃ k : ℝ, 0 < k ∧ g x - center S = k • (x - center S) := by
    intro x hx
    by_cases hxM : x ∈ M
    · obtain ⟨k, hk, he, -, -⟩ := hray x hxM
      exact ⟨k, hk, he⟩
    · exact ⟨1, one_pos, by rw [hfix x hx hxM, one_smul]⟩
  obtain ⟨hcT, hrT⟩ := btw_sed hS hM rfl hfix (fun x hx => by obtain ⟨_, _, _, _, h⟩ := hray x hx; exact h)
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
  have hal : ∀ x ∈ S, alphaSeq (S.image g) (g x) = alphaSeq S x :=
    fun x hx => pcd_alpha rfl hinj hcT hCT hray' hx
  have hcl : ucfClass (S.image g) = 1 := by rw [pcd_class rfl hinj hal, h1]
  have hB : IsBiangular (S.image g) := by
    by_contra hnb
    unfold ucfClass at hcl
    split_ifs at hcl <;> omega
  have hcard : (S.image g).card = S.card := Finset.card_image_of_injOn hinj
  have hcT' : center (S.image g) ∉ S.image g := by
    rw [hcT]
    intro h
    obtain ⟨x, hx, hgx⟩ := Finset.mem_image.1 h
    obtain ⟨k, hk, he⟩ := hray' x hx
    rw [hgx, sub_self] at he
    have hxc : x - center S ≠ 0 := sub_ne_zero.2 (fun h' => hc (h' ▸ hx))
    exact smul_ne_zero hk.ne' hxc he.symm
  have hHT : ¬ IsHalfDisk (S.image g) := by
    rintro ⟨v, hv0, hv⟩
    apply hH
    refine ⟨v, hv0, fun x hx => ?_⟩
    have h := hv (g x) (Finset.mem_image_of_mem g hx)
    obtain ⟨k, hk, he⟩ := hray' x hx
    rw [hcT, he, ucf_cross_smul_right] at h
    by_contra hpos
    push Not at hpos
    linarith [mul_pos hk hpos]
  obtain ⟨x, hxS, y, hyS, hxo, hyo, hne⟩ := hxy
  have hout : ∀ z ∈ S, OnSEC S z → z ∉ M := fun z _ hz hzM => by
    have := hM z hzM
    unfold OnSEC at hz
    linarith
  have hmem : ∀ z ∈ S, OnSEC S z → z ∈ S.image g ∧ OnSEC (S.image g) z ∧
      alphaSeq (S.image g) z = alphaSeq S z := by
    intro z hz hzo
    have hgz := hfix z hz (hout z hz hzo)
    refine ⟨hgz ▸ Finset.mem_image_of_mem g hz, ?_, ?_⟩
    · unfold OnSEC at hzo ⊢
      rw [hcT, hrT]
      exact hzo
    · have := hal z hz
      rwa [hgz] at this
  obtain ⟨hxT, hxoT, hxa⟩ := hmem x hxS hxo
  obtain ⟨hyT, hyoT, hya⟩ := hmem y hyS hyo
  have hall := bi_preRegular_all_on_sec (by rw [hcard]; omega) hCT hcT' hHT hB hTP hxT hyT
    hxoT hyoT (by rw [hxa, hya]; exact hne)
  apply Finset.image_congr
  intro x hx
  unfold btwG
  split_ifs with hxM
  · obtain ⟨k, hk, he, -, -⟩ := hray x hxM
    have hon := hall (g x) (Finset.mem_image_of_mem g hx)
    unfold OnSEC at hon
    rw [hcT, hrT] at hon
    have hd : 0 < dist x (center S) := dist_pos.2 (fun h => hc (h ▸ hx))
    have hdist : dist (g x) (center S) = k * dist x (center S) := by
      rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_pos hk, ← dist_eq_norm]
    have hk' : k = radius S / dist x (center S) := by
      rw [eq_div_iff hd.ne', ← hdist, hon]
    rw [← hk', ← he]
    abel
  · exact hfix x hx hxM

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
