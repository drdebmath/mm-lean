module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleStdRulesOk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerOnePair
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerBi
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveLockedUnlocking

@[expose] public section

/-!
# Uniform circle formation in ASYNC, five robots: the walkers form a movable class

Source: [Flocchini2017Uniform] (arXiv version), Theorem 5.4.3 (pp. 73-75). Subtask of #731.

| Source | Lean name | Status |
| --- | --- | --- |
| Obs. 4.1.19 at `n = 5` and p. 73 ("in every case the walkers constitute a movable analogy class") | `fiveWalker_movable` | PROVED |
| an antipodal pair keeps `SED(S)` | `fwm_movable_of_antipodal` | PROVED |
| Obs. 4.1.19 default walkers at `n = 5` | `fwm_default` | PROVED (from #1317) |

Cases of `walkersOnSEC5` (p. 73): Uni-aperiodic without antipodal pairs, Lemma 5.4.2
(`five_antipodal_reach`) gives a movable singleton class; Uni-aperiodic with one antipodal pair,
the walker is the unique point consecutive to both (`fwm_uni_one_pair`, #1315, Valid => not
Half-disk) and the pair keeps `SED`; with two pairs the fifth point, likewise; Bi-aperiodic walker
case, the walkers are the class missing the antipodal pair (`fwm_bi_walkers`, #1316); otherwise
`walkersOnSEC` at `n = 5`: an improvable class, or in the locked case an unlocking class
(`five_locked_unlocking`, #1317). Singleton classes come from `lcl_uni_class`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

theorem fwm_antipodal_symm {S : Finset P} {x y : P} (h : Antipodal S x y) : Antipodal S y x :=
  ⟨h.2.1, h.1, by rw [h.2.2, neg_neg]⟩

/-- An analogy class missing both points of an antipodal pair is movable: the pair keeps
`SED(S)`. -/
theorem fwm_movable_of_antipodal {S C : Finset P} (hS : IsValid S) (hC : IsAnalogyClass S C)
    {a b : P} (ha : a ∈ S) (hb : b ∈ S) (hab : Antipodal S a b) (haC : a ∉ C) (hbC : b ∉ C) :
    IsMovable S C := by
  have hSn := ft_valid_nonempty hS
  have hsed := isSED_center hSn
  have haD : a ∈ S \ C := Finset.mem_sdiff.2 ⟨ha, haC⟩
  have hbD : b ∈ S \ C := Finset.mem_sdiff.2 ⟨hb, hbC⟩
  obtain ⟨hoa, -, hab'⟩ := hab
  have hba : b - center S = -(a - center S) := by rw [hab', neg_neg]
  have hd : dist a b = 2 * radius S := by
    have e : a - b = (2 : ℝ) • (a - center S) := by
      rw [show a - b = (a - center S) - (b - center S) by abel, hba, sub_neg_eq_add, two_smul]
    rw [dist_eq_norm, e, norm_smul, ← dist_eq_norm, hoa]
    norm_num
  have hT : IsSED (S \ C) (center S) (radius S) := by
    refine ⟨fun x hx => hsed.1 x (Finset.mem_sdiff.1 hx).1, fun c' ρ' hcov => ?_⟩
    have h1 := hcov a haD
    have h2 := hcov b hbD
    have := dist_triangle_right a b c'
    linarith
  obtain ⟨h1, h2⟩ := isSED_unique (isSED_center ⟨a, haD⟩) hT
  exact ⟨hC, fun h => haC (h ▸ ha), h1, h2⟩

theorem fwm_walkers5_sub (T : Finset P) : walkersOnSEC5 T ⊆ T := by
  unfold walkersOnSEC5
  split_ifs
  all_goals first
    | exact sro_pickClass_sub _ _
    | exact Finset.filter_subset _ _
    | exact Finset.sdiff_subset
    | exact sro_walkersOnSEC_sub _

/-- The default walkers `walkersOnSEC` at `n = 5` form a movable class (Obs. 4.1.19). -/
theorem fwm_default {S : Finset P} (hcard : S.card = 5) (hS : IsValid S)
    (hsec : ∀ x ∈ S, OnSEC S x) (hnum : 1 < numClasses S) : IsMovable S (walkersOnSEC S) := by
  unfold walkersOnSEC
  rw [ite_eq_right (by omega : ¬ numClasses S ≤ 1)]
  by_cases hl : IsLocked S
  · rw [ite_eq_right (not_not.2 hl), ite_eq_right (by omega : ¬ 5 < S.card)]
    obtain ⟨x, hx, hu⟩ := five_locked_unlocking hcard hS hsec hl
    exact (sro_pickClass (Q := IsUnlocking S) ⟨x, hx, hu⟩).2.1
  · rw [ite_eq_left hl]
    obtain ⟨C, hC⟩ : ∃ C, IsImprovable S C := by
      by_contra h
      exact hl ⟨hnum, h⟩
    obtain ⟨x, hx, rfl⟩ := hC.1.1
    exact (sro_pickClass (Q := IsImprovable S) ⟨x, hx, hC⟩).1

/-- `RulesOk.walker_movable` for `fiveWalker` at `n = 5` (Observation 4.1.19 and p. 73). -/
theorem fiveWalker_movable : ∀ S : Finset P, S.card = 5 → IsValid S → IsWaiting S →
    (∀ x ∈ S, OnSEC S x) → 1 < numClasses S → IsMovable S (fiveWalker S) := by
  intro S hcard hS _ hsec hnum
  have hr := ft_radius_pos hS
  have hfoot : ∀ x ∈ S, foot S x = x := fun x hx => sro_foot_self hr (hsec x hx)
  have hfs : footSet S = S := by
    show S.image (foot S) = S
    rw [Finset.image_congr (g := id) (fun x hx => hfoot x hx), Finset.image_id]
  have hwalk : fiveWalker S = walkersOnSEC5 S := by
    show S.filter (fun x => foot S x ∈ walkersOnSEC5 (footSet S)) = _
    rw [hfs]
    ext x
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hw⟩
      rwa [hfoot x hx] at hw
    · intro hw
      have hx := fwm_walkers5_sub S hw
      exact ⟨hx, by rwa [hfoot x hx]⟩
  rw [hwalk]
  have huni_mov : ∀ x ∈ S, x ∉ antipodalPts S → IsUniAperiodic S →
      (antipodalPts S).Nonempty → IsMovable S {x} := by
    intro x hx hxA hU ⟨a, haA⟩
    obtain ⟨haS, b, hbS, hab⟩ := Finset.mem_filter.1 haA
    have hbA : b ∈ antipodalPts S := Finset.mem_filter.2 ⟨hbS, a, haS, fwm_antipodal_symm hab⟩
    refine fwm_movable_of_antipodal hS ⟨x, hx, (lcl_uni_class hS hU hx).symm⟩ haS hbS hab ?_ ?_
    · rw [Finset.mem_singleton]
      rintro rfl
      exact hxA haA
    · rw [Finset.mem_singleton]
      rintro rfl
      exact hxA hbA
  unfold walkersOnSEC5
  by_cases hU : IsUniAperiodic S
  · rw [ite_eq_left ⟨hcard, hU⟩]
    by_cases h0 : antipodalPts S = ∅
    · rw [ite_eq_left h0]
      obtain ⟨x, hx, hm, y, hy, hyx, hre⟩ := five_antipodal_reach hcard hS hU hsec
        (fun x hx y hy hxy => by
          have h : x ∈ antipodalPts S := Finset.mem_filter.2 ⟨hx, y, hy, hxy⟩
          rw [h0] at h
          simp at h)
      have hcl := lcl_uni_class hS hU hx
      exact (sro_pickClass (S := S) (Q := fun C => IsMovable S C ∧
        ∃ x ∈ C, ∃ y ∈ S, y ≠ x ∧ Reachable S x (antipode S y))
        ⟨x, hx, by rw [hcl]; exact ⟨hm, x, Finset.mem_singleton_self x, y, hy, hyx, hre⟩⟩).1
    · rw [ite_eq_right h0]
      have hAne : (antipodalPts S).Nonempty := Finset.nonempty_iff_ne_empty.2 h0
      by_cases h2 : (antipodalPts S).card = 2
      · rw [ite_eq_left h2]
        obtain ⟨x, hx⟩ := fwm_uni_one_pair hcard hS hsec hU h2
        have hxm : x ∈ S.filter (fun x => x ∉ antipodalPts S ∧
            ∀ y ∈ antipodalPts S, Consecutive S x y) := by
          rw [hx]
          exact Finset.mem_singleton_self x
        obtain ⟨hxS, hxA, -⟩ := Finset.mem_filter.1 hxm
        rw [hx]
        exact huni_mov x hxS hxA hU hAne
      · rw [ite_eq_right h2]
        by_cases h4 : (antipodalPts S).card = 4
        · rw [ite_eq_left h4]
          have hc1 : (S \ antipodalPts S).card = 1 := by
            rw [Finset.card_sdiff_of_subset (show antipodalPts S ⊆ S from Finset.filter_subset _ _), hcard, h4]
          obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hc1
          have hxm : x ∈ S \ antipodalPts S := by
            rw [hx]
            exact Finset.mem_singleton_self x
          rw [hx]
          exact huni_mov x (Finset.mem_sdiff.1 hxm).1 (Finset.mem_sdiff.1 hxm).2 hU hAne
        · rw [ite_eq_right h4]
          exact fwm_default hcard hS hsec hnum
  · rw [ite_eq_right (fun h => hU h.2)]
    by_cases hB : FiveBiWalkerCase S
    · rw [ite_eq_left ⟨hcard, hB⟩]
      obtain ⟨x, hx, heq, a, ha, b, hb, hab, haC, hbC⟩ := fwm_bi_walkers hcard hS hsec hB
      rw [heq]
      exact fwm_movable_of_antipodal hS ⟨x, hx, rfl⟩ ha hb hab haC hbC
    · rw [ite_eq_right (fun h => hB h.2)]
      exact fwm_default hcard hS hsec hnum

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
