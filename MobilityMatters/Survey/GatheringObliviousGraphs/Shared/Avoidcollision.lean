module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Knownchoices
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Destkind
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Flipcomm

@[expose] public section

/-!
# Avoiding an unsafe collision at the last robot: the shared proof of `avoidCollision`

Documented shared entry point for the repeated private helper `avoidCollision` of the
`HypercubeUPath3EndOutHighCOutTAQOutRStayWFar`, `...WIn` and `...WOut` branches (task #5078).
Source context: [Cicerone2025Gathering] Corollary 1 p.8, §5.2 p.9 (the round-robin adversary of
those branches).  The statement is the branches' local `SafeOrder m p q r`, `oneFlip` and
`twoFlips` unfolded, so each branch applies it by definitional unfolding of its private
definitions.  The frames come from `Shared.Knownchoices.FrameChoices`.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim) | `MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Avoidcollision.avoidCollision` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Avoidcollision

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Knownchoices

/-- **Avoiding an unsafe collision.** Let the robot at `p` be active, followed by the robots at
`q` and `r`, in a configuration satisfying the branches' safety invariant (the four clauses of
`SafeOrder m p q r`, unfolded). If the robot at `q` is one flip from `r`, or two flips from `r`
while the distance-two pair answer `m` is a move, then some frame keeps the active robot off `r`. -/
theorem avoidCollision {d : ℕ} {u : HRule} {m : Option (Fin d)}
    (hc : FrameChoices u m) {p q r : Fin d → Bool}
    (hs : (p = q → q ≠ r) ∧
      (q = r → ¬ ∃ i, p = flipR q i) ∧
      (p = q → ¬ ∃ i, r = flipR p i) ∧
      (q = r → m ≠ none → ¬ ∃ i j, i ≠ j ∧ p = flipR (flipR q i) j))
    (hd : (∃ i, q = flipR r i) ∨ (m ≠ none ∧ ∃ i j, i ≠ j ∧ q = flipR (flipR r i) j)) :
    ∃ π, nextWord u p q r π ≠ r := by
  have flipBack : ∀ {p q : Fin d → Bool} (i : Fin d), flipR p i = q → p = flipR q i := by
    intro p q i h
    rw [← h, flipR_flipR]
  by_cases hpr : p = r
  · subst p
    rcases hd with ⟨i, hi⟩ | ⟨hm, i, j, hij, hq⟩
    · rw [hi]
      exact hc.adjacent r i
    · obtain ⟨π, hπ⟩ := hc.pair r q r i j hij (by
        intro x
        rw [← hq]
        tauto)
      refine ⟨π, ?_⟩
      rw [hπ]
      cases h : m with
      | none => exact (hm h).elim
      | some l =>
        rw [destFlip]
        exact flipNe r (π l)
  · by_cases hn : ∃ k, p = flipR r k
    · obtain ⟨k, hp⟩ := hn
      rcases hd with ⟨i, hq⟩ | ⟨_, i, j, hij, hq⟩
      · have hki : k ≠ i := by
          intro he
          have hpq : p = q := by rw [hp, hq, he]
          exact hs.2.2.1 hpq ⟨k, flipBack k hp.symm⟩
        rw [hp, hq]
        exact hc.endpoint r k i hki
      · by_cases hki : k = i
        · subst k
          rw [hp, hq]
          exact hc.centre r i j hij
        · by_cases hkj : k = j
          · subst k
            rw [hp, hq, Shared.Flipcomm.flipComm r i j]
            exact hc.centre r j i hij.symm
          · rw [hp, hq]
            exact hc.outside r i j k hij hki hkj
    · refine ⟨1, ?_⟩
      intro he
      rcases Shared.Destkind.destKind p 1 (u.move d (hview .none ![p, q, r] p 1)) with
        h | ⟨i, hi⟩
      · exact hpr (h.symm.trans he)
      · exact hn ⟨i, flipBack i (hi.symm.trans he)⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Avoidcollision
