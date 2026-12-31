module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleSecSymmetry

@[expose] public section

/-!
# Shared relocation helpers for `AsyncCircleTargetSymmetry` and `AsyncFiveFinishTargetAnalogous`

The sector-start and frame-relocation lemmas below were proved identically (statement and
proof) in `AsyncCircleTargetSymmetry.lean` (`tts_*`) and
`AsyncFiveFinishTargetAnalogous.lean` (`fta_*`). They live here once; both files use the
`tts_*` names. No survey claim.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

private theorem dup_inv_fix (F : Frame) {X : Finset P} (h : X.image F.toLocal = X) :
    X.image (invFrame F).toLocal = X := by
  calc X.image (invFrame F).toLocal = (X.image F.toLocal).image (invFrame F).toLocal := by rw [h]
    _ = X := image_invFrame F X

/-- An internal point and a point of `SEC` off `E(S)` with the same sector start share a sector. -/
theorem tts_sector_of_start {S : Finset P} (hS : IsValid S) {x q : P}
    (hx : x ∈ intPts S) (hq : OnSEC S q) (hqE : q ∉ extPts S)
    (h : ∀ a, fr_IsStart (center S) (extPts S) a x ↔ fr_IsStart (center S) (extPts S) a q) :
    SameSector (center S) (extPts S) x q := by
  have hE : ∀ e ∈ extPts S, dist e (center S) = radius S := fun e he => (fc_ext_mem he).2
  obtain ⟨a, ha⟩ := fr_start_exists (c := center S) (fr_ext_ne (ft_valid_nonempty hS)) x
  have haq := (h a).1 ha
  have haE : a ∈ extPts S := ha.1
  have h2 := fr_ext_two hS a haE
  have hxg := (fr_isStart_iff hE haE h2 x).1 ha
  have hqg := (fr_isStart_iff hE haE h2 q).1 haq
  rcases le_total (cw (center S) a x) (cw (center S) a q) with hle | hle
  · exact Or.inl (fr_sameSector_of hE haE h2 (fr_gen_int hS hx a haE) hle hqg)
  · exact Or.inr (fr_sameSector_of hE haE h2 (fr_gen_circ hq hqE a haE) hle hxg)

/-- A frame fixing `E(S)` and `P` setwise pulls relocations of `F(S)` back to relocations of `S`:
an internal point `x` goes through `P` (`f₀ x = F (f₀ (k x))`) to the internal point `F (k x)`
of `F(S)`, whose sector start is that of `x`. -/
theorem tts_reloc_mp {S : Finset P} (hS : IsValid S) (F : Frame)
    (hE : (extPts S).image F.toLocal = extPts S)
    (hP : (principalReloc S).image F.toLocal = principalReloc S) {R : Finset P}
    (hR : IsRelocation (S.image F.toLocal) R) : IsRelocation S R := by
  have hSn := ft_valid_nonempty hS
  have hSc : ¬ IsCoRadial S := hS.2.1
  have hU : IsValid (S.image F.toLocal) := (isValid_frame F hSn).2 hS
  have hEU : extPts (S.image F.toLocal) = extPts S := by rw [extPts_frame F hSn, hE]
  have hIU : intPts (S.image F.toLocal) = (intPts S).image F.toLocal := intPts_frame F hSn
  have hcr := ft_center_radius hSn (subset_refl (extPts S)) (fun t ht => (fc_ext_mem ht).2)
  have hcrU := ft_center_radius (ft_valid_nonempty hU) (subset_refl (extPts (S.image F.toLocal)))
    (fun t ht => (fc_ext_mem ht).2)
  rw [hEU] at hcrU
  have hc : center (S.image F.toLocal) = center S := hcrU.1.symm.trans hcr.1
  have hr : radius (S.image F.toLocal) = radius S := hcrU.2.symm.trans hcr.2
  obtain ⟨f₀, hf₀, hPf⟩ := (std_principalReloc_spec hS).1
  rw [hPf] at hP
  have hpU : IsRelocationMap (S.image F.toLocal) (fun z => F.toLocal (f₀ (F.toGlobal z))) :=
    (fc_reloc_iff F hSn hSc f₀).2 hf₀
  obtain ⟨g, hg, rfl⟩ := hR
  have hk : ∀ x ∈ intPts S, ∃ x' ∈ intPts S, F.toLocal (f₀ x') = f₀ x := by
    intro x hx
    have hm : f₀ x ∈ ((intPts S).image f₀).image F.toLocal := by
      rw [hP]; exact Finset.mem_image_of_mem _ hx
    obtain ⟨p, hp, hpx⟩ := Finset.mem_image.1 hm
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hp
    exact ⟨x', hx', hpx⟩
  choose! k hkI hkF using hk
  have hFk : ∀ x ∈ intPts S, F.toLocal (k x) ∈ intPts (S.image F.toLocal) := fun x hx => by
    rw [hIU]; exact Finset.mem_image_of_mem _ (hkI x hx)
  have hst : ∀ x ∈ intPts S, ∀ a, fr_IsStart (center S) (extPts S) a x ↔
      fr_IsStart (center S) (extPts S) a (g (F.toLocal (k x))) := by
    intro x hx a
    have s1 := fr_start_sector hS hf₀ hx a
    have s2 := fr_start_sector hU hpU (hFk x hx) a
    have s3 := fr_start_sector hU hg (hFk x hx) a
    rw [hc, hEU] at s2 s3
    simp only [Frame.toGlobal_toLocal, hkF x hx] at s2
    rw [s1, ← s2, s3]
  refine ⟨fun x => g (F.toLocal (k x)), ⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    have hx' : x ∈ intPts S := hx
    have hy' : y ∈ intPts S := hy
    have h1 := hg.1 (Finset.mem_coe.2 (hFk x hx')) (Finset.mem_coe.2 (hFk y hy')) hxy
    have h2 := frame_injective F h1
    have h3 : f₀ x = f₀ y := by rw [← hkF x hx', ← hkF y hy', h2]
    exact hf₀.1 hx hy h3
  · intro x hx
    obtain ⟨hon, hsec⟩ := hg.2 _ (hFk x hx)
    rw [hc, hEU] at hsec
    have hon' : OnSEC S (g (F.toLocal (k x))) := by
      have h' : dist (g (F.toLocal (k x))) (center (S.image F.toLocal)) =
          radius (S.image F.toLocal) := hon
      rw [hc, hr] at h'
      exact h'
    exact ⟨hon', tts_sector_of_start hS hx hon' (fr_sameSector_ne hsec) (hst x hx)⟩
  · rw [hIU]
    ext r
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨u, ⟨x'', hx'', rfl⟩, rfl⟩
      have hm : F.toLocal (f₀ x'') ∈ (intPts S).image f₀ := by
        rw [← hP]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx'')
      obtain ⟨x, hx, hfx⟩ := Finset.mem_image.1 hm
      refine ⟨x, hx, ?_⟩
      have h1 : f₀ (k x) = f₀ x'' := frame_injective F (by rw [hkF x hx, hfx])
      rw [hf₀.1 (hkI x hx) hx'' h1]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨F.toLocal (k x), ⟨k x, hkI x hx, rfl⟩, rfl⟩

/-- A frame fixing `E(S)` and `P` setwise does not change the relocations. -/
theorem tts_reloc_iff {S : Finset P} (hS : IsValid S) (F : Frame)
    (hE : (extPts S).image F.toLocal = extPts S)
    (hP : (principalReloc S).image F.toLocal = principalReloc S) (R : Finset P) :
    IsRelocation (S.image F.toLocal) R ↔ IsRelocation S R := by
  have hSn := ft_valid_nonempty hS
  have hU : IsValid (S.image F.toLocal) := (isValid_frame F hSn).2 hS
  have hEU : extPts (S.image F.toLocal) = extPts S := by rw [extPts_frame F hSn, hE]
  have hPU : principalReloc (S.image F.toLocal) = principalReloc S := by
    rw [std_principalReloc_frame F hS, hP]
  refine ⟨tts_reloc_mp hS F hE hP, fun h => ?_⟩
  have h1 := tts_reloc_mp (R := R) hU (invFrame F) (by rw [hEU]; exact dup_inv_fix F hE)
    (by rw [hPU]; exact dup_inv_fix F hP)
  rw [image_invFrame] at h1
  exact h1 h

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
