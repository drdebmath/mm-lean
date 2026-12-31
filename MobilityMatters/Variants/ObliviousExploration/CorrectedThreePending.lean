module

public import MobilityMatters.Variants.ObliviousExploration.CorrectedThreeInterference
public import MobilityMatters.Variants.ObliviousExploration.CorrectedThreeNativeStep

@[expose] public section

/-!
# Physical commands retained across another robot's move

The two-enabled configuration D has asymmetric moving endpoints. After either
endpoint moves, the other endpoint is still asymmetric and corrected RC5
retains its direction. Consequently this property holds for independently
chosen, retained Look frames, including promises whose Compute is pending.
It does not identify the two possible physical directions of a symmetric RC2
view. The full batch invariant and the source Task are proved downstream
(`CorrectedThreeBatchInvariant`, `CorrectedThreeTask`).

**Survey linkage (artifact audit, hub task 336, 21 Nov 2026).** Classification (b), supporting lemma file of the corrected three-robot exclusive perpetual exploration chain. The chain ends in `CorrectedThreeSource.correctedThree_sourceTask`, which is used by `Survey.ObliviousExploration.GeneratedRing.correctedThree_solves` and `exclusive_met`. Those prove `Survey.ObliviousExploration.GeneratedRingUpper.berard_generated`, i.e. record `oblivious-exploration/ring-exclusive-perpetual/result/Berard2016Formal` (`Claims.oblivious_exploration.obligation_Berard2016Formal_ring_exclusive_perpetual_1`), and `blin_generated`, i.e. record `.../result/Blin2010Exclusive` (`obligation_Blin2010Exclusive_ring_exclusive_perpetual_0`). It is imported by `CorrectedThreeBatchGeometry`.
-/

namespace MobilityMatters.Variants.ObliviousExploration.CorrectedThree

open MobilityMatters.Assemble.GraphRobots

theorem compute_rooted_actionTriple {n : ℕ} (g : Gaps n) (i : Fin 3) :
    compute n (reading (rootedGaps g i)) =
      actionTriple n g.first g.middle g.last i := by
  fin_cases i <;> simp [rootedGaps, Gaps.rotate, compute_reading, actionTriple]

/-- If two different robots are enabled, the two empty gaps inside D are zero. -/
theorem two_enabled_block {n : ℕ} (hn : 10 ≤ n) (g : Gaps n)
    (i j : Fin 3) (hij : i ≠ j)
    (hi : actionTriple n g.first g.middle g.last i ≠ .stay)
    (hj : actionTriple n g.first g.middle g.last j ≠ .stay) :
    (g.first = 0 ∧ g.middle = 0) ∨
      (g.middle = 0 ∧ g.last = 0) ∨ (g.last = 0 ∧ g.first = 0) := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact Or.inr (Or.inl (two_enabled_01 hn g.total hi hj))
  · exact Or.inl (two_enabled_02 hn g.total hi hj)
  · exact Or.inr (Or.inl (two_enabled_01 hn g.total hj hi))
  · exact (hij rfl).elim
  · exact Or.inr (Or.inr (two_enabled_12 hn g.total hi hj))
  · exact Or.inl (two_enabled_02 hn g.total hj hi)
  · exact Or.inr (Or.inr (two_enabled_12 hn g.total hj hi))
  · exact (hij rfl).elim

private theorem D_actions (n : ℕ) (hn : 10 ≤ n) :
    actionTriple n (n-3) 0 0 = ![.forward, .backward, .stay] ∧
    actionTriple n 0 (n-3) 0 = ![.stay, .forward, .backward] ∧
    actionTriple n 0 0 (n-3) = ![.backward, .stay, .forward] := by
  have hpos : ¬ n-3 ≤ 0 := by omega
  have hsmall : ¬ n < 10 := by omega
  have hne0 : n-3 ≠ 0 := by omega
  have hne1 : n-3 ≠ 1 := by omega
  have hne2 : n-3 ≠ 2 := by omega
  constructor
  · funext i
    fin_cases i <;> simp [actionTriple, orientedRule, maximalRule, flipStep, hpos, hsmall, hne0, hne1, hne2]
  · constructor <;> funext i <;> fin_cases i <;>
      simp [actionTriple, orientedRule, maximalRule, flipStep, hpos, hsmall, hne0, hne1, hne2]

/-- Both moving roots of D are asymmetric, as is the retained root after the
other endpoint moves. This is a property of the source table and gap update. -/
theorem two_enabled_asymmetric {n : ℕ} (hn : 10 ≤ n) (g : Gaps n)
    (i j : Fin 3) (hij : i ≠ j)
    (hi : actionTriple n g.first g.middle g.last i ≠ .stay)
    (hj : actionTriple n g.first g.middle g.last j ≠ .stay) :
    (rootedGaps g i).first ≠ (rootedGaps g i).last := by
  have ht := g.total
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · obtain ⟨hb,hc⟩ := two_enabled_01 hn ht hi hj
    simp [rootedGaps, Gaps.rotate] at *
    omega
  · obtain ⟨ha,hb⟩ := two_enabled_02 hn ht hi hj
    simp [rootedGaps, Gaps.rotate] at *
    omega
  · obtain ⟨hb,hc⟩ := two_enabled_01 hn ht hj hi
    simp [rootedGaps, Gaps.rotate] at *
    omega
  · exact (hij rfl).elim
  · obtain ⟨hc,ha⟩ := two_enabled_12 hn ht hi hj
    simp [rootedGaps, Gaps.rotate] at *
    omega
  · obtain ⟨ha,hb⟩ := two_enabled_02 hn ht hj hi
    simp [rootedGaps, Gaps.rotate] at *
    omega
  · obtain ⟨hc,ha⟩ := two_enabled_12 hn ht hj hi
    simp [rootedGaps, Gaps.rotate] at *
    omega
  · exact (hij rfl).elim

theorem retained_root_asymmetric {n : ℕ} (hn : 10 ≤ n) (g : Gaps n)
    (i j : Fin 3) (hij : i ≠ j)
    (hi : actionTriple n g.first g.middle g.last i ≠ .stay)
    (hj : actionTriple n g.first g.middle g.last j ≠ .stay)
    (hf : FreeDirection (rootedGaps g j)
      (actionTriple n g.first g.middle g.last j)) :
    let next := nextGaps g j (actionTriple n g.first g.middle g.last j) hf
    (rootedGaps next i).first ≠ (rootedGaps next i).last := by
  obtain hD := two_enabled_block hn g i j hij hi hj
  rcases g with ⟨a,b,c,ht⟩
  dsimp only at hD hi hj hf ⊢
  rcases D_actions n hn with ⟨hD0,hD1,hD2⟩
  have hlong : 6 ≤ n-4 := by omega
  have hpred : (n-3)-1=n-4 := by omega
  rcases hD with ⟨ha,hb⟩ | ⟨hb,hc⟩ | ⟨hc,ha⟩
  · have he : c=n-3 := by omega
    subst a
    subst b
    subst c
    fin_cases i <;> fin_cases j <;>
      simp [hD2, nextGaps, rootedGaps, Gaps.rotate, moveTriple, hpred] at hi hj ⊢ <;>
      omega
  · have he : a=n-3 := by omega
    subst b
    subst c
    subst a
    fin_cases i <;> fin_cases j <;>
      simp [hD0, nextGaps, rootedGaps, Gaps.rotate, moveTriple, hpred] at hi hj ⊢ <;>
      omega
  · have he : b=n-3 := by omega
    subst c
    subst a
    subst b
    fin_cases i <;> fin_cases j <;>
      simp [hD1, nextGaps, rootedGaps, Gaps.rotate, moveTriple, hpred] at hi hj ⊢ <;>
      omega

/-- Retaining a physical command across a different enabled robot's move is
valid for every independently chosen old and new local frame. -/
theorem framed_noninterference {n : ℕ} (hn : 10 ≤ n) (g : Gaps n)
    (i j : Fin 3) (hij : i ≠ j) (fi fj fi' : Bool)
    (hi : framedCommand g i fi ≠ .stay)
    (hj : framedCommand g j fj ≠ .stay) :
    let next := nextGaps g j (framedCommand g j fj) (framedCommand_free hn g j fj)
    framedCommand next i fi' = framedCommand g i fi := by
  have hi' : actionTriple n g.first g.middle g.last i ≠ .stay := by
    rw [← compute_rooted_actionTriple]
    exact fun h => hi ((framedCommand_eq_stay_iff g i fi).mpr h)
  have hj' : actionTriple n g.first g.middle g.last j ≠ .stay := by
    rw [← compute_rooted_actionTriple]
    exact fun h => hj ((framedCommand_eq_stay_iff g j fj).mpr h)
  have hci := framedCommand_eq_of_asymmetric g i fi
    (two_enabled_asymmetric hn g i j hij hi' hj')
  have hcj := framedCommand_eq_of_asymmetric g j fj
    (two_enabled_asymmetric hn g j i (Ne.symm hij) hj' hi')
  rw [compute_rooted_actionTriple] at hci hcj
  simp only [hcj]
  have hf := framedCommand_free hn g j fj
  rw [hcj] at hf
  rw [framedCommand_eq_of_asymmetric _ i fi'
    (retained_root_asymmetric hn g i j hij hi' hj' hf), hci,
    compute_rooted_actionTriple]
  exact enabled_noninterference hn g.total i j hij hi' hj'

end MobilityMatters.Variants.ObliviousExploration.CorrectedThree
