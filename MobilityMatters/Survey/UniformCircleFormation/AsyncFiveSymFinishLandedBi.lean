module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveAsymClassify
public import MobilityMatters.Survey.UniformCircleFormation.Shared.DupFslbAxisMin
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymFinishMiddle
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymFinishLandedSec
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverEqui

@[expose] public section

/-!
# Five robots, Bi finish: the landed set is Bi-aperiodic

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 74–75 | `five_sym_finish_landed_bi` | PROVED |
| helper: period of five non-Co-radial points is 1 or 5 | `fslb_period` | PROVED |
| helper: an axis gives `alphaMin = betaMin` (non-Co-radial) | `fslb_axis_min` | PROVED |
| helper: an equiangular five-point set has no antipodal pair | `fslb_not_equi` | PROVED |

Proof. `B = E(M) ∪ R` has five points (`E(M)` has three, `R` two, and a relocated point lies
strictly inside a sector of `E(M)`), all on `SEC(A) = SEC(B)` (`five_sym_finish_middle`,
`five_sym_finish_landed_sec`), so `B` is not Co-radial and its period is `1` or `5` (a nontrivial
rotation of a length-5 list generates all rotations). Period `1` is excluded: in an equiangular
five-point set every clockwise step is `2π/5` (`eqc_gap`), so the clockwise angle between two
points is `2kπ/5 ≠ π`, while the two points of `R` are antipodal. The axis `v` of `B` turns
`α`-sequences into `β`-sequences, so `alphaMin B = betaMin B`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Helper: the period of five non-Co-radial points is `1` or `5` (as `fac_period`). -/
theorem fslb_period {A : Finset P} (hcard : A.card = 5) (hC : ¬ IsCoRadial A) :
    period A = 1 ∨ period A = 5 := by
  have hne : A.Nonempty := Finset.card_pos.1 (by omega)
  by_cases hinj : Set.InjOn (alphaSeq A) A
  · right
    show (A.image (alphaSeq A)).card = 5
    rw [Finset.card_image_of_injOn hinj, hcard]
  · left
    have hex : ∃ y ∈ A, ∃ z ∈ A, alphaSeq A y = alphaSeq A z ∧ y ≠ z := by
      by_contra hno
      push Not at hno
      exact hinj (fun a ha b hb h => hno a ha b hb h)
    obtain ⟨y, hy, z, hz, hyz, hne'⟩ := hex
    obtain ⟨k, hk, hkz⟩ := mlg_seq_surj hC hy hz
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hne' hkz
    have hrot : (alphaSeq A y).rotate k = alphaSeq A y := by
      rw [← lcl_alpha_rot hC hy k, hkz, hyz]
    have hlen : (alphaSeq A y).length = 5 := by simp [alphaSeq, hcard]
    have h1 := fac_rot_one hlen (Nat.pos_of_ne_zero hk0) (by omega) hrot
    have hall : ∀ j : ℕ, (alphaSeq A y).rotate j = alphaSeq A y := by
      intro j
      have := fac_rot_mul h1 j
      rwa [one_mul] at this
    show (A.image (alphaSeq A)).card = 1
    apply le_antisymm
    · apply Finset.card_le_one.2
      intro a ha b hb
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨i, -, rfl⟩ := mlg_seq_surj hC hy hw
      obtain ⟨i', -, rfl⟩ := mlg_seq_surj hC hy hw'
      rw [lcl_alpha_rot hC hy, lcl_alpha_rot hC hy, hall, hall]
    · exact Finset.card_pos.2 (hne.image _)

/-- Helper: an axis reverses the angle sequences, so `alphaMin = betaMin` (non-Co-radial). Thin application of `dup_fslb_axis_min` (Shared/DupFslbAxisMin.lean, cleanup #6629). -/
theorem fslb_axis_min {A : Finset P} (hC : ¬ IsCoRadial A) (hne : A.Nonempty) {v : P}
    (hax : IsAxis A v) : alphaMin A = betaMin A :=
  dup_fslb_axis_min hC hne hax

/-- Helper: an equiangular set of five points with the centre outside has no two points `x`, `y`
with `y - c = -(x - c)`: every clockwise angle between its points is a multiple of `2π/5`. -/
theorem fslb_not_equi {S : Finset P} (hcard : S.card = 5) (hC : ¬ IsCoRadial S)
    (hc : center S ∉ S) (hE : IsEquiangular S) {x y : P} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : y - center S = -(x - center S)) : False := by
  have hgap : ∀ z ∈ S, cw (center S) z (cwNext S z) = 2 * Real.pi / 5 := by
    intro z hz
    have := eqc_gap hC hc hE (by omega) hz
    rwa [hcard, Nat.cast_ofNat] at this
  obtain ⟨k, hk, hky⟩ := mlg_seq_surj hC hx hy
  have hpart := eqc_partial hC hx k hk
  have hterm : ∀ l ∈ Finset.range k,
      cw (center S) (cwSeq S x l) (cwSeq S x (l + 1)) = 2 * Real.pi / 5 := by
    intro l _
    rw [fc_seq_succ]
    exact hgap _ (fc_seq_mem hx l)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hky] at hpart
  have hxc : x ≠ center S := fun h => hc (h ▸ hx)
  have hyeq : y = center S - (x - center S) := by
    calc y = (y - center S) + center S := by abel
      _ = center S - (x - center S) := by rw [hxy]; abel
  have hpi := mht_cw_pi hxc
  rw [← hyeq, hpart] at hpi
  have hpos := Real.pi_pos
  have h2k : (2 * k : ℝ) = 5 := by
    have : (k : ℝ) * (2 * Real.pi / 5) = Real.pi := hpi
    field_simp at this
    nlinarith
  have h2k' : 2 * k = 5 := by exact_mod_cast h2k
  omega

/-- Flocchini2017Uniform, Thm 5.4.3, pp. 74–75 (Bi finish, five robots): the landed set is
Bi-aperiodic.

Hypotheses: `h` is a valid chain link `A → B` of the five-robot rules (`fiveWalker`,
`fiveFinish`); `v` is an axis of both `A` and `B`; the guard says that the middle configuration
`M = (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)` is in the Bi finish case;
`B = extPts M ∪ R`, where `R` is a relocation of `M` (`hrel`) with two points (`hcard`), any two
distinct points of `R` are antipodal with respect to `M` (`hanti`), `R` is an analogy class of `B`
(`hcl`), and every point of `R` is orthogonal to `v` as seen from the centre of `A` (`hperp`).

Result: `IsBiAperiodic B`, i.e. `B` has period `5 = B.card` and `alphaMin B = betaMin B`. The
proof shows that all five points of `B` lie on `SEC(M)` (so `B` is not Co-radial), excludes
period `1` with `fslb_not_equi` (the two antipodal points of `R`), and gets `alphaMin = betaMin`
from the axis `v` of `B` (`fslb_axis_min`). -/
theorem five_sym_finish_landed_bi {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (hguard :
      let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
      FiveBiFinishCase (extPts M ∪ principalReloc M) (principalReloc M))
    {R : Finset P}
    (hB : B = extPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) ∪ R)
    (hrel : IsRelocation ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) R)
    (hcard : R.card = 2)
    (hanti : ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
      Antipodal ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) x y)
    (hcl : IsAnalogyClass B R)
    (hperp : ∀ x ∈ R, dot v (x - center A) = 0) :
    IsBiAperiodic B := by
  obtain ⟨hcB, hrB⟩ := five_sym_finish_landed_sec h hvA hvB hguard hB hrel hcard hanti hcl hperp
  have hmid : ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)).card = 5 ∧
      IsValid ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) ∧
      center ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) = center A ∧
      radius ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) = radius A :=
    five_sym_finish_middle h hvA hvB hguard
  set M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A) with hMdef
  obtain ⟨hMc, hMv, hcM, hrM⟩ := hmid
  have hr : 0 < radius M := ft_radius_pos hMv
  obtain ⟨f, hf, hRf⟩ := hrel
  -- every point of `B` lies on `SEC(M)`
  have hsecM : ∀ t ∈ B, OnSEC M t := by
    intro t ht
    rw [hB] at ht
    rcases Finset.mem_union.1 ht with he | hR
    · exact (fc_ext_mem he).2
    · rw [hRf] at hR
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hR
      exact (hf.2 x hx).1
  have hC : ¬ IsCoRadial B := fc_noCoRad_onSEC hsecM
  have hcBM : center B = center M := hcB.trans hcM.symm
  have hcen : center B ∉ B := by
    intro hm
    have h1 : dist (center B) (center M) = radius M := hsecM _ hm
    rw [hcBM, dist_self] at h1
    linarith
  -- `B` has five points
  have hIc : (intPts M).card = 2 := by
    rw [← hcard, hRf, Finset.card_image_of_injOn hf.1]
  have hEc : (extPts M).card = 3 := by
    have := Finset.card_filter_add_card_filter_not (s := M) (OnSEC M)
    have h2 : (intPts M).card = (M.filter fun x => ¬ OnSEC M x).card := rfl
    unfold extPts
    omega
  have hdisj : Disjoint (extPts M) R := by
    rw [Finset.disjoint_left]
    intro e he heR
    rw [hRf] at heR
    obtain ⟨x, hx, hfx⟩ := Finset.mem_image.1 heR
    rcases (hf.2 x hx).2 with h1 | h1
    · have := h1 e he
      rw [hfx] at this
      exact lt_irrefl _ this
    · have := h1 e he
      rw [hfx, fc_cw_self] at this
      linarith [(fc_cw_mem (center M) e x).1]
  have hBc : B.card = 5 := by
    rw [hB, Finset.card_union_of_disjoint hdisj, hEc, hcard]
  have hne : B.Nonempty := Finset.card_pos.1 (by omega)
  -- period `5`
  have hper : period B = 5 := by
    rcases fslb_period hBc hC with h1 | h1
    · exfalso
      obtain ⟨x, y, hxy, hRxy⟩ := Finset.card_eq_two.1 hcard
      have hxR : x ∈ R := by rw [hRxy]; simp
      have hyR : y ∈ R := by rw [hRxy]; simp
      have hxB : x ∈ B := by rw [hB]; exact Finset.mem_union_right _ hxR
      have hyB : y ∈ B := by rw [hB]; exact Finset.mem_union_right _ hyR
      have ha := (hanti x hxR y hyR hxy).2.2
      refine fslb_not_equi hBc hC hcen h1 hxB hyB ?_
      rw [hcBM, ha, neg_neg]
    · exact h1
  exact ⟨by unfold IsAperiodic; rw [hper, hBc], fslb_axis_min hC hne hvB⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
