module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymFinishImage
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymFinishMiddle
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymFinishRelocExists
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymFinishRelocUnique
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymFinishLandedSec
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymFinishLandedBi
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymFinishLandedSat

@[expose] public section

/-!
# Five robots in ASYNC: Bi finish produces the special walker case

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 74–75 | `five_link_sym_finish_override` | PROVED (from subtasks #1660–#1666: `five_finish_image_eq`, `five_sym_finish_middle`, `five_sym_finish_reloc_exists`, `five_sym_finish_reloc_unique`, `five_sym_finish_landed_sec`, `five_sym_finish_landed_bi`, `five_sym_finish_landed_satisfied`) |

Under the guard, the antipodal relocation `R` of `finishSet5 M` exists and is unique, so
`finishSet5 M = R` and `B = E(M) ∪ R`. `B` is Bi-aperiodic with exactly one satisfied point, and
the two points of `R` are antipodal and analogous in `B` (same SED as `A` and `M`). The hypotheses
`ht`, `hfix` of the fixed statement are not needed.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

theorem five_link_sym_finish_override {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (ht : A.image (target A) = B.image (target B))
    (hfix : ∀ x ∈ A \ fiveWalker A, target A x = target B x)
    (hguard :
      let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
      FiveBiFinishCase (extPts M ∪ principalReloc M) (principalReloc M)) :
    FiveBiWalkerCase B := by
  obtain ⟨hMc, hMv, hcM, hrM⟩ := five_sym_finish_middle h hvA hvB hguard
  obtain ⟨R, hrel, hRc, hRa, hRcl, hRp⟩ := five_sym_finish_reloc_exists h hvA hvB hguard
  have huniq := five_sym_finish_reloc_unique h hvA hvB hguard
  have hg : FiveBiFinishCase
      (extPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) ∪
        principalReloc ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)))
      (principalReloc ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A))) := hguard
  have hex : ∃! R' : Finset P,
      IsRelocation ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) R' ∧ R'.card = 2 ∧
      (∀ x ∈ R', ∀ y ∈ R', x ≠ y →
        Antipodal ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) x y) ∧
      IsAnalogyClass (extPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) ∪ R') R' :=
    ⟨R, ⟨hrel, hRc, hRa, hRcl⟩, fun R' hR' => huniq R' R hR' ⟨hrel, hRc, hRa, hRcl⟩⟩
  have hfs : finishSet5 ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) = R := by
    unfold finishSet5
    dsimp only
    rw [ite_eq_right (fun hU => hU.2.1.2 hg.1.2), ite_eq_left ⟨hMc, hg⟩, dite_eq_left hex]
    exact huniq _ _ (Classical.choose_spec hex.exists) ⟨hrel, hRc, hRa, hRcl⟩
  have hB : B = extPts ((A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)) ∪ R := by
    rw [h.2.2.2.2]
    unfold nextS
    dsimp only
    rw [five_finish_image_eq hMv, hfs]
  have hRclB : IsAnalogyClass B R := hB ▸ hRcl
  obtain ⟨hcB, hrB⟩ :=
    five_sym_finish_landed_sec h hvA hvB hguard hB hrel hRc hRa hRclB hRp
  refine ⟨five_sym_finish_landed_bi h hvA hvB hguard hB hrel hRc hRa hRclB hRp,
    five_sym_finish_landed_satisfied h hvA hvB hguard hB hrel hRc hRa hRclB hRp, ?_⟩
  obtain ⟨x, y, hxy, hRxy⟩ := Finset.card_eq_two.1 hRc
  have hxR : x ∈ R := by rw [hRxy]; simp
  have hyR : y ∈ R := by rw [hRxy]; simp
  have hxB : x ∈ B := by rw [hB]; exact Finset.mem_union_right _ hxR
  have hyB : y ∈ B := by rw [hB]; exact Finset.mem_union_right _ hyR
  obtain ⟨z, -, hz⟩ := hRclB
  have hmx : mu B x = mu B z := by
    have := hz ▸ hxR
    exact (Finset.mem_filter.1 this).2
  have hmy : mu B y = mu B z := by
    have := hz ▸ hyR
    exact (Finset.mem_filter.1 this).2
  obtain ⟨ha1, ha2, ha3⟩ := hRa x hxR y hyR hxy
  refine ⟨x, hxB, y, hyB, hxy, hmx.trans hmy.symm, ?_, ?_, ?_⟩
  · show dist x (center B) = radius B
    rw [hcB, hrB, ← hcM, ← hrM]; exact ha1
  · show dist y (center B) = radius B
    rw [hcB, hrB, ← hcM, ← hrM]; exact ha2
  · rw [hcB, ← hcM]; exact ha3

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
