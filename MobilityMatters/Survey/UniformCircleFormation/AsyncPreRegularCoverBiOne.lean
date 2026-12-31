module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodicFinite

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Biangular completions with one strong class on SEC (Lemma 5.2.18)

Source: [Flocchini2017Uniform] (arXiv version), Lemmas 5.2.14 and 5.2.18 pp. 44-46, Thm 5.2.19
case (b) p. 46 (Obs. 4.1.1 for the points on `SEC`). Subtask of #1128 (#1108, Thm 5.2.19).

If the points on `SEC` lie in one strong class `A = strongClass S e` and the movers are points of
`A` strictly inside `SEC`, the Pre-regular radial completions are finite: the other strong class
(`n/2` points) and `e` stay, so fewer than `n/2` points move and, for `n ≥ 7`,
`radial_completions_finite_of_small` (AsyncPreRegularCoverRadialSmall.lean) applies; for `n = 6`
the class `A` has three points, and if two of them moved, `e` would be the only point on `SEC`,
forcing `radius S = 0` (`bfo_one_ext`); so at most one point moves and the same lemma applies.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.18 via 5.2.14, Thm 5.2.19 case (b) | `bi_completions_finite_one` | PROVED |
| `SEC` touches at least two points (radius > 0) | `bfo_one_ext` | PROVED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A set whose points on `SEC` are all equal to `e` has radius `≤ 0`. -/
theorem bfo_one_ext {S : Finset P} {e : P} (he : e ∈ S) (heS : OnSEC S e)
    (hE : extPts S ⊆ {e}) : radius S ≤ 0 := by
  have hS : S.Nonempty := ⟨e, he⟩
  have h := (ft_center_radius (T := {e}) hS hE (by simpa using heS)).2
  have hsed := isSED_center (S := ({e} : Finset P)) (Finset.singleton_nonempty e)
  have := hsed.2 e 0 (by simp)
  linarith

/-- Lemma 5.2.18 (Thm 5.2.19 case (b)): with the points on `SEC` inside one strong class, internal
movers of that class have finitely many Pre-regular radial completions. -/
theorem bi_completions_finite_one {S M : Finset P} (h5 : 5 < S.card) (hC : ¬ IsCoRadial S)
    (h1 : ucfClass S = 1) (hH : ¬ IsHalfDisk S) (hc : center S ∉ S) {e : P} (he : e ∈ S)
    (heS : OnSEC S e) (hE : extPts S ⊆ strongClass S e) (hMe : M ⊆ strongClass S e)
    (hM : ∀ x ∈ M, dist x (center S) < radius S) :
    (radialCompletions S M).Finite := by
  have hp : period S = 2 := by
    unfold ucfClass IsEquiangular IsBiangular at h1
    split_ifs at h1 <;> omega
  have hcm := pjc_card_mul hC he
  rw [hp] at hcm
  have heA : e ∈ strongClass S e := Finset.mem_filter.2 ⟨he, rfl⟩
  have heM : e ∉ M := fun h => by
    have := hM e h
    rw [heS] at this
    exact lt_irrefl _ this
  have hsub : M ⊆ (strongClass S e).erase e := fun x hx =>
    Finset.mem_erase.2 ⟨fun h => heM (h ▸ hx), hMe hx⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem heA] at hcard
  have hpos : 0 < (strongClass S e).card := Finset.card_pos.2 ⟨e, heA⟩
  have h2 : 2 * M.card < S.card := by omega
  refine radial_completions_finite_of_small (by omega) hH h2 ?_
  by_cases h7 : 7 ≤ S.card
  · exact Or.inl h7
  refine Or.inr (Or.inl ?_)
  by_contra hM1
  have h3 : (strongClass S e).card = 3 := by omega
  have hMeq : M = (strongClass S e).erase e :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem heA]; omega)
  have hE1 : extPts S ⊆ {e} := by
    intro x hx
    have hxS := Finset.mem_filter.1 hx
    by_contra hxe
    have hxM : x ∈ M := by
      rw [hMeq]
      exact Finset.mem_erase.2 ⟨fun h => hxe (Finset.mem_singleton.2 h), hE hx⟩
    have := hM x hxM
    rw [hxS.2] at this
    exact lt_irrefl _ this
  have := bfo_one_ext he heS hE1
  have := pcd_radius_pos ⟨e, he⟩ hc
  linarith

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
