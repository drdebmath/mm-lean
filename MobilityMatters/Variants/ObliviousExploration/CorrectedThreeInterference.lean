module

public import MobilityMatters.Variants.ObliviousExploration.CorrectedThreeEnabled

@[expose] public section

/-!
# Non-interference of pending nonstay commands

The corrected source rule table has one moving robot except in the consecutive
three-robot block D. In D either endpoint may move first. The corrected RC5
then authorizes the other endpoint to complete exactly its old RC4 movement.

The endpoint below states this directly for the actual source rule function
and the actual one-node gap update, for all roots and all ring sizes at least
ten. It is the physical-command consistency lemma of the induction over
asynchronous Look/Compute/Move batches, which is carried out downstream
(`CorrectedThreePending`, `CorrectedThreeBatchGeometry`,
`CorrectedThreeBatchInvariant`); nothing downstream is assumed here.

**Survey linkage (artifact audit, hub task 336, 21 Nov 2026).** Classification (b), supporting lemma file of the corrected three-robot exclusive perpetual exploration chain. The chain ends in `CorrectedThreeSource.correctedThree_sourceTask`, which is used by `Survey.ObliviousExploration.GeneratedRing.correctedThree_solves` and `exclusive_met`. Those prove `Survey.ObliviousExploration.GeneratedRingUpper.berard_generated`, i.e. record `oblivious-exploration/ring-exclusive-perpetual/result/Berard2016Formal` (`Claims.oblivious_exploration.obligation_Berard2016Formal_ring_exclusive_perpetual_1`), and `blin_generated`, i.e. record `.../result/Blin2010Exclusive` (`obligation_Blin2010Exclusive_ring_exclusive_perpetual_0`). It is imported by `CorrectedThreePending`.
-/

namespace MobilityMatters.Variants.ObliviousExploration.CorrectedThree

open MobilityMatters.Assemble.GraphRobots

def actionTriple (n a b c : ℕ) : Fin 3 → RingStep :=
  ![orientedRule n a b c, orientedRule n b c a, orientedRule n c a b]

/-- Moving another enabled robot does not invalidate an enabled physical
command. The only possible two-enabled case is D, and corrected RC5 preserves
the other endpoint's direction after either first move. -/
theorem enabled_noninterference {n a b c : ℕ} (hn : 10 ≤ n) (ht : a+b+c+3=n)
    (i j : Fin 3) (hij : i≠j)
    (hi : actionTriple n a b c i ≠ .stay)
    (hj : actionTriple n a b c j ≠ .stay) :
    let next := moveTriple a b c j (actionTriple n a b c j)
    actionTriple n next.1 next.2.1 next.2.2 i = actionTriple n a b c i := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · obtain ⟨hb,hc⟩ := two_enabled_01 hn ht hi hj
    subst b
    subst c
    have ha : a=n-3 := by omega
    rw [ha]
    have hs : (n-3)-1=n-4 := by omega
    have hp : ¬n-3≤0 := by omega
    have hp4 : ¬n-4≤0 := by omega
    simp [actionTriple, moveTriple, orientedRule, maximalRule, flipStep,
      show ¬n<10 by omega, hp, hp4, hs]
  · obtain ⟨ha,hb⟩ := two_enabled_02 hn ht hi hj
    subst a
    subst b
    have hc : c=n-3 := by omega
    rw [hc]
    have hs : (n-3)-1=n-4 := by omega
    have hp : ¬n-3≤0 := by omega
    have hp4 : ¬n-4≤0 := by omega
    simp [actionTriple, moveTriple, orientedRule, maximalRule, flipStep,
      show ¬n<10 by omega, hp, hp4, hs]
  · obtain ⟨hb,hc⟩ := two_enabled_01 hn ht hj hi
    subst b
    subst c
    have ha : a=n-3 := by omega
    rw [ha]
    have hs : (n-3)-1=n-4 := by omega
    have hp : ¬n-3≤0 := by omega
    have hp4 : ¬n-4≤0 := by omega
    simp [actionTriple, moveTriple, orientedRule, maximalRule, flipStep,
      show ¬n<10 by omega, hp, hp4, hs]
  · exact (hij rfl).elim
  · obtain ⟨hc,ha⟩ := two_enabled_12 hn ht hi hj
    subst a
    subst c
    have hb : b=n-3 := by omega
    rw [hb]
    have hs : (n-3)-1=n-4 := by omega
    have hp : ¬n-3≤0 := by omega
    have hp4 : ¬n-4≤0 := by omega
    simp [actionTriple, moveTriple, orientedRule, maximalRule, flipStep,
      show ¬n<10 by omega, hp, hp4, hs]
  · obtain ⟨ha,hb⟩ := two_enabled_02 hn ht hj hi
    subst a
    subst b
    have hc : c=n-3 := by omega
    rw [hc]
    have hs : (n-3)-1=n-4 := by omega
    have hp : ¬n-3≤0 := by omega
    have hp4 : ¬n-4≤0 := by omega
    simp [actionTriple, moveTriple, orientedRule, maximalRule, flipStep,
      show ¬n<10 by omega, hp, hp4, hs]
  · obtain ⟨hc,ha⟩ := two_enabled_12 hn ht hj hi
    subst a
    subst c
    have hb : b=n-3 := by omega
    rw [hb]
    have hs : (n-3)-1=n-4 := by omega
    have hp : ¬n-3≤0 := by omega
    have hp4 : ¬n-4≤0 := by omega
    simp [actionTriple, moveTriple, orientedRule, maximalRule, flipStep,
      show ¬n<10 by omega, hp, hp4, hs]
  · exact (hij rfl).elim

end MobilityMatters.Variants.ObliviousExploration.CorrectedThree
