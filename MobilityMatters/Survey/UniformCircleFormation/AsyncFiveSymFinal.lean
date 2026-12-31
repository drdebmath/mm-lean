module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FsfFootSelf
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymFinalWalkers
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymFinalMiddle
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymFinalFinish
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleRegularClasses

@[expose] public section

/-!
# Five robots in ASYNC: Remaining antipodal pair finishes the pentagon

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 74–75 | `five_link_sym_finish_antipodes` | PROVED (from subtasks #1667–#1670: `five_sym_final_walkers`, `five_sym_final_middle`, `five_sym_final_finish`, `regular_numClasses_one`) |
| helper: a point on `SEC` is its own footprint | `fsf_foot_self` | PROVED (thin application of `mlg_foot_self`, AsyncManyLinkGeometry) |
| helper: an unsatisfied point forces a target map onto a regular polygon | `fsf_target_regular` | PROVED |

The walkers of `A` are its antipodal pair (`five_sym_final_walkers`); moving them to `SEC/3` keeps
`SED(A)` and leaves the three satisfied points external (`five_sym_final_middle`); the ordinary
finish sends the two internal points to the targets of the pair (`five_sym_final_finish`). The
satisfied points are their own targets, so `B = target(A)`, a regular pentagon
(`fsf_target_regular`) with one analogy class (`regular_numClasses_one`), as `fiveWalker_none`
needs. The hypotheses `hvB`, `ht`, `hfix` of the fixed statement are not needed.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- A point on `SEC` is its own footprint. -/
theorem fsf_foot_self {S : Finset P} {x : P} (hr : 0 < radius S) (h : OnSEC S x) :
    foot S x = x :=
  mlg_foot_self hr h

/-- If some point of `A` is not satisfied, `A` has a target map, and the targets of `A` form a
regular polygon with `|A|` vertices. -/
theorem fsf_target_regular {A : Finset P} (hr : 0 < radius A) (hon : ∀ x ∈ A, OnSEC A x)
    (hns : ∃ x ∈ A, ¬ Satisfied A x) :
    IsRegular (A.image (target A)) ∧ (A.image (target A)).card = A.card := by
  have hex : ∃ τ, IsTargetMap A τ := by
    by_contra hex
    obtain ⟨x, hx, hnx⟩ := hns
    apply hnx
    show foot A x = target A x
    rw [fsf_foot_self hr (hon x hx)]
    unfold target
    rw [dite_eq_right hex]
  have htgt : target A = Classical.choose hex := by
    funext x
    exact dite_eq_left hex
  obtain ⟨σ, φ, τ', hσ, -, hτ, hcomp, -⟩ := Classical.choose_spec hex
  have hinj : Set.InjOn (target A) (A : Set P) := by
    intro x hx y hy he
    rw [htgt, hcomp x hx, hcomp y hy] at he
    exact hσ.1.injOn hx hy (hτ.1.injOn (hσ.1.mapsTo hx) (hσ.1.mapsTo hy) he)
  have hcard : (A.image (target A)).card = A.card := Finset.card_image_of_injOn hinj
  have himg : A.image (target A) =
      (Finset.range A.card).image (polyVertex (center A) (radius A) φ A.card) := by
    apply Finset.coe_injective
    rw [Finset.coe_image]
    have h1 : target A '' (A : Set P) = τ' '' (σ '' (A : Set P)) := by
      rw [Set.image_image]
      exact Set.image_congr fun x hx => by rw [htgt]; exact hcomp x hx
    rw [h1, hσ.1.image_eq, hτ.1.image_eq]
  refine ⟨⟨center A, radius A, φ, hr, ?_⟩, hcard⟩
  rw [hcard]
  exact himg

theorem five_link_sym_finish_antipodes {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (ht : A.image (target A) = B.image (target B))
    (hfix : ∀ x ∈ A \ fiveWalker A, target A x = target B x)
    (hpair : (antipodalPts A).card = 2)
    (hsat : ∀ x ∈ A, Satisfied A x ↔ x ∉ antipodalPts A) :
    IsRegular B ∧ numClasses B = 1 := by
  obtain ⟨hA5, hA, hon, -, hBn⟩ := h
  have hr := ft_radius_pos hA
  have hW := five_sym_final_walkers hA5 hA hon hvA hpair hsat
  obtain ⟨-, -, hext, -⟩ := five_sym_final_middle hA5 hA hon hvA hpair hsat
  have hfin := five_sym_final_finish hA5 hA hon hvA hpair hsat
  have hapA : antipodalPts A ⊆ A := Finset.filter_subset _ _
  obtain ⟨x0, hx0⟩ : (antipodalPts A).Nonempty := Finset.card_pos.1 (by omega)
  have hns : ∃ x ∈ A, ¬ Satisfied A x :=
    ⟨x0, hapA hx0, fun hs => (hsat x0 (hapA hx0)).1 hs hx0⟩
  obtain ⟨hreg, hcard⟩ := fsf_target_regular hr hon hns
  have hfixed : (A \ antipodalPts A).image (target A) = A \ antipodalPts A := by
    rw [Finset.image_congr (g := id), Finset.image_id]
    intro x hx
    obtain ⟨hxA, hxn⟩ := Finset.mem_sdiff.1 (Finset.mem_coe.1 hx)
    have hs : foot A x = target A x := (hsat x hxA).2 hxn
    rw [fsf_foot_self hr (hon x hxA)] at hs
    exact hs.symm
  have hB : B = A.image (target A) := by
    rw [hBn]
    unfold nextS
    simp only [hW]
    rw [hext, hfin]
    have hsplit : A.image (target A) =
        (A \ antipodalPts A).image (target A) ∪ (antipodalPts A).image (target A) := by
      rw [← Finset.image_union, Finset.sdiff_union_of_subset hapA]
    rw [hsplit, hfixed]
  rw [hB]
  exact ⟨hreg, regular_numClasses_one hreg (by rw [hcard, hA5]; omega)⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
