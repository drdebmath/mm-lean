module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerOk
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerMovable
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveWalkerBi
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveAsymClassify
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets

@[expose] public section

/-!
# Five robots in ASYNC: some walker is unsatisfied

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 74–75 (an unlocked link moves an unsatisfied walker) | `five_link_sym_unlocked_walker_unsat` | PROVED |

Proof: `A` lies on `SEC`, so `footSet A = A`, `foot = id` and `fiveWalker A = walkersOnSEC5 A`.
`A` has an axis, so `alphaMin A = betaMin A` (`fac_axis_min`) and `A` is not Uni-aperiodic.
* `FiveBiWalkerCase A`: the walkers are an analogy class (`fwm_bi_walkers`) holding a walker `w`
  and another point `y` with the same angle sequence, so two walkers; only one point of `A` is
  satisfied.
* Otherwise the walkers are `walkersOnSEC A`; `A` has more than one class (its walkers are
  non-empty, `fiveWalker_none`) and is unlocked, so they are the picked improvable class, which has
  an unsatisfied point.
The hypotheses `hvB`, `ht`, `hfix`, `hguard` are not needed.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Five robots in ASYNC, unlocked symmetric link: some walker is unsatisfied.

Hypotheses: `h` says `A → B` is a valid chain link for `fiveWalker`/`fiveFinish` with five robots, so `A` has five robots, positive radius, every robot of `A` on the smallest enclosing circle, and a non-empty walker set. `hvA` says `A` has axis `v`; `hu` says `A` is not locked. The hypotheses `hvB`, `ht`, `hfix` and `hguard` are not used in the proof.

Result: some walker `w ∈ fiveWalker A` is not `Satisfied A`. Proof: since `A` lies on the circle, `fiveWalker A = walkersOnSEC5 A`. Because `A` has an axis it is not Uni-aperiodic. In the `FiveBiWalkerCase` the walkers form an analogy class containing a walker and a second point with the same angle sequence, while only one point of `A` is satisfied, so a walker is unsatisfied. Otherwise the walkers are the picked improvable class of the unlocked configuration `A`, which contains an unsatisfied point.

Source: Flocchini2017Uniform, Thm 5.4.3, pp. 74–75. -/
theorem five_link_sym_unlocked_walker_unsat {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (ht : A.image (target A) = B.image (target B))
    (hfix : ∀ x ∈ A \ fiveWalker A, target A x = target B x)
    (hu : ¬ IsLocked A)
    (hguard :
      let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
      ¬ FiveBiFinishCase (extPts M ∪ principalReloc M) (principalReloc M)) :
    ∃ w ∈ fiveWalker A, ¬ Satisfied A w := by
  have _u1 := hvB
  have _u2 := ht
  have _u3 := hfix
  have _u4 := hguard
  obtain ⟨hA5, hAv, hsec, hWne, -⟩ := h
  have hr := ft_radius_pos hAv
  have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
  have hAwait : IsWaiting A := by
    refine ⟨fun x hx hlt => ?_, fun x hx => ?_⟩
    · have hd : dist x (center A) = radius A := hsec x hx
      unfold InInt3 at hlt
      linarith
    · exact False.elim ((fc_int_mem hx).2 (hsec x (fc_int_mem hx).1))
  have hk : 1 < numClasses A := by
    have hpos : 0 < numClasses A := by
      show 0 < (A.image (mu A)).card
      exact Finset.card_pos.2 (hAne.image _)
    by_contra hk
    have hw := hWne
    rw [fiveWalker_none A hA5 hAv hAwait (by omega)] at hw
    exact Finset.not_nonempty_empty hw
  -- walkers read on `A` itself
  have hff : footSet A = A := by
    show A.image (foot A) = A
    conv_rhs => rw [← Finset.image_id (s := A)]
    exact Finset.image_congr (fun t ht => mlg_foot_self hr (hsec t ht))
  have hmem : ∀ x, x ∈ fiveWalker A ↔ x ∈ walkersOnSEC5 A := by
    intro x
    show x ∈ A.filter (fun x => foot A x ∈ walkersOnSEC5 (footSet A)) ↔ _
    rw [Finset.mem_filter, hff]
    constructor
    · rintro ⟨hx, hw⟩
      rwa [mlg_foot_self hr (hsec x hx)] at hw
    · intro hw
      have hx := fwm_walkers5_sub A hw
      exact ⟨hx, by rwa [mlg_foot_self hr (hsec x hx)]⟩
  suffices hS : ∃ w ∈ walkersOnSEC5 A, ¬ Satisfied A w by
    obtain ⟨w, hw, hns⟩ := hS
    exact ⟨w, (hmem w).2 hw, hns⟩
  obtain ⟨w0, hw0⟩ := hWne
  have hw05 := (hmem w0).1 hw0
  have hU : ¬ (A.card = 5 ∧ IsUniAperiodic A) :=
    fun hc => hc.2.2 (fac_axis_min hAv hAne ⟨v, hvA⟩)
  unfold walkersOnSEC5 at hw05 ⊢
  rw [ite_eq_right hU] at hw05 ⊢
  by_cases hBW : A.card = 5 ∧ FiveBiWalkerCase A
  · rw [ite_eq_left hBW] at hw05 ⊢
    obtain ⟨x, -, hWeq, -⟩ := fwm_bi_walkers hA5 hAv hsec hBW.2
    obtain ⟨hw0A, -, y, hyA, hyne, hmuy⟩ := Finset.mem_filter.1 hw05
    have hw0' : w0 ∈ analogyClass A x := hWeq ▸ hw05
    have hy : y ∈ analogyClass A x :=
      Finset.mem_filter.2 ⟨hyA, hmuy.trans (Finset.mem_filter.1 hw0').2⟩
    rw [hWeq]
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    have hsub : ({w0, y} : Finset P) ⊆ A.filter (Satisfied A) := by
      intro z hz
      rcases Finset.mem_insert.1 hz with hz | hz
      · rw [hz]; exact Finset.mem_filter.2 ⟨hw0A, hall _ hw0'⟩
      · rw [Finset.mem_singleton.1 hz]; exact Finset.mem_filter.2 ⟨hyA, hall _ hy⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hyne), hBW.2.2.1] at h2
    omega
  · rw [ite_eq_right hBW] at hw05 ⊢
    unfold walkersOnSEC at hw05 ⊢
    rw [ite_eq_right (show ¬ numClasses A ≤ 1 by omega), ite_eq_left hu] at hw05 ⊢
    rcases pickClass_eq_empty_or_analogyClass A (IsImprovable A) with h0 | ⟨z, -, hQ, hEq⟩
    · rw [h0] at hw05
      simp at hw05
    · rw [hEq]
      obtain ⟨-, ⟨w, hw, hns⟩, -⟩ := hQ
      exact ⟨w, hw, hns⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
