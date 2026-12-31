module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FsfFootSelf
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymUnlockedKeep
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymUnlockedLandOrd
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymUnlockedLandBi
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymUnlockedUnsat

@[expose] public section

/-!
# Five robots in ASYNC: Unlocked ordinary finish increases satisfaction

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 74–75 | `five_link_sym_unlocked_gain` | PROVED (from subtasks #1656 `five_link_sym_unlocked_keep`, #1657 `five_link_sym_unlocked_land_ordinary`, #1658 `five_link_sym_unlocked_land_bi`, #1659 `five_link_sym_unlocked_walker_unsat`) |
| helper | `fsu_foot_self` (thin application of `mlg_foot_self`, AsyncManyLinkGeometry), `fsu_target_injOn` | PROVED |

The satisfied points of `A` are a proper subset of those of `B`: a satisfied non-walker stays
and stays satisfied; a satisfied walker is its own target, where it lands; an unsatisfied walker
lands on its target, which is satisfied in `B` and (by injectivity of `target A`) was not a
satisfied point of `A`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- A point on `SEC(S)` of a set with positive radius is its own footprint: `foot S x = x`.
Used in `five_link_sym_unlocked_gain` to read `Satisfied A x` (`foot A x = target A x`) as
`target A x = x` for the points of `A`, all of which lie on `SEC(A)`. -/
theorem fsu_foot_self {S : Finset P} {x : P} (hr : 0 < radius S) (h : OnSEC S x) :
    foot S x = x :=
  mlg_foot_self hr h

/-- `target A` is injective on `A`. If a target map exists, `target A` is the chosen one,
which on `A` is a composition of two maps injective on the relevant sets; otherwise
`target A` is the identity. Used in `five_link_sym_unlocked_gain` to show that the target of an
unsatisfied walker was not a satisfied point of `A`. -/
theorem fsu_target_injOn (A : Finset P) : Set.InjOn (target A) (A : Set P) := by
  intro x hx y hy he
  by_cases htarget : ∃ τ, IsTargetMap A τ
  · have ht : target A = Classical.choose htarget := by
      funext x
      exact dite_eq_left htarget
    rw [ht] at he
    obtain ⟨σ, φ, τ, hσ, -, hτ, hcomp, -⟩ := Classical.choose_spec htarget
    rw [hcomp x hx, hcomp y hy] at he
    exact hσ.1.injOn hx hy (hτ.1.injOn (hσ.1.mapsTo hx) (hσ.1.mapsTo hy) he)
  · have hx' : target A x = x := dite_eq_right htarget
    have hy' : target A y = y := dite_eq_right htarget
    rw [hx', hy'] at he
    exact he

/-- Thm 5.4.3 (pp. 74–75), symmetric unlocked link for five robots: the number of satisfied
points strictly grows from `A` to `B`. The satisfied points of `A` are kept (satisfied
non-walkers by `five_link_sym_unlocked_keep`; a satisfied walker is its own target, which lands
satisfied in `B` by `five_link_sym_unlocked_land_bi` or `five_link_sym_unlocked_land_ordinary`),
and the target of an unsatisfied walker (`five_link_sym_unlocked_walker_unsat`) is a satisfied
point of `B` that, by `fsu_target_injOn`, was not a satisfied point of `A`. -/
theorem five_link_sym_unlocked_gain {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (ht : A.image (target A) = B.image (target B))
    (hfix : ∀ x ∈ A \ fiveWalker A, target A x = target B x)
    (hu : ¬ IsLocked A)
    (hguard :
      let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
      ¬ FiveBiFinishCase (extPts M ∪ principalReloc M) (principalReloc M)) :
    (A.filter (Satisfied A)).card < (B.filter (Satisfied B)).card := by
  have K1 := five_link_sym_unlocked_keep h hvA hvB ht hfix hu hguard
  have K2 : ∀ w ∈ fiveWalker A, target A w ∈ B ∧ Satisfied B (target A w) := by
    by_cases hb : FiveBiWalkerCase (footSet A)
    · exact five_link_sym_unlocked_land_bi h hvA hvB ht hfix hu hguard hb
    · exact five_link_sym_unlocked_land_ordinary h hvA hvB ht hfix hu hguard hb
  have K3 := five_link_sym_unlocked_walker_unsat h hvA hvB ht hfix hu hguard
  have hr := ft_radius_pos h.2.1
  have hon := h.2.2.1
  have hself (x : P) (hx : x ∈ A) (hs : Satisfied A x) : target A x = x :=
    hs.symm.trans (fsu_foot_self hr (hon x hx))
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro x hx
    obtain ⟨hxA, hs⟩ := Finset.mem_filter.mp hx
    by_cases hxW : x ∈ fiveWalker A
    · have := K2 x hxW
      rw [hself x hxA hs] at this
      exact Finset.mem_filter.mpr this
    · have := K1 x (Finset.mem_sdiff.mpr ⟨hxA, hxW⟩)
      exact Finset.mem_filter.mpr ⟨this.1, this.2 hs⟩
  · intro heq
    obtain ⟨w, hw, hns⟩ := K3
    have hwA : w ∈ A := (Finset.mem_filter.mp hw).1
    obtain ⟨hl, hls⟩ := K2 w hw
    have hmem : target A w ∈ A.filter (Satisfied A) := by
      rw [heq]; exact Finset.mem_filter.mpr ⟨hl, hls⟩
    obtain ⟨hlA, hlS⟩ := Finset.mem_filter.mp hmem
    have h1 := hself _ hlA hlS
    have h2 : target A w = w := fsu_target_injOn A hlA hwA h1
    exact hns ((fsu_foot_self hr (hon w hwA)).trans h2.symm)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
