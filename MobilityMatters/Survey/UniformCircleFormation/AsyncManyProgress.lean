module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkProgress

@[expose] public section

/-!
# Uniform circle formation in ASYNC: no infinite sequence of frozen Valid configurations (n > 5)

Source: [Flocchini2017Uniform] (arXiv version). Subtask of #732; see the task brief.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.13, counting argument on p. 71 | `no_valid_chain` | PROVED (single-link progress from `AsyncManyLinkProgress`, sorry-free since its subtasks finished) |

The rank compares the number of analogy classes, absence of symmetry, the number of
unsatisfied points, and a final coordinate for locked configurations. That coordinate is
zero when unlocked and one plus the number of non-movable analogy classes when locked.
The bound `n` on satisfied points comes from the cardinality of each set in the chain.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

theorem no_valid_chain {n : ℕ} (hn : 5 < n) (S : ℕ → Finset P)
    (h : ∀ i, ValidChainLink stdWalker stdFinish n (S i) (S (i + 1))) : False := by
  classical
  let rank (A : Finset P) : ℕ × ℕ × ℕ × ℕ :=
    (numClasses A, if HasAxis A then 0 else 1, n - manySatisfiedCount A,
      if IsLocked A then manyNonmovableCount A + 1 else 0)
  let order := (inferInstance : WellFoundedRelation (ℕ × ℕ × ℕ × ℕ))
  have step (i : ℕ) : order.rel (rank (S (i + 1))) (rank (S i)) := by
    let A := S i
    let B := S (i + 1)
    have hAB : ValidChainLink stdWalker stdFinish n A B := h i
    change Prod.Lex Nat.lt (Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt)) (rank B) (rank A)
    by_cases hFewer : numClasses B < numClasses A
    · exact Prod.Lex.left _ _ hFewer
    have hClasses := le_antisymm (many_link_classes hn hAB) (Nat.le_of_not_gt hFewer)
    dsimp only [rank]
    rw [hClasses]
    apply Prod.Lex.right
    have preservesAxis : HasAxis A → HasAxis B := by
      rintro ⟨v, hv⟩
      exact ⟨v, (many_link_axis hn hAB hv).1⟩
    by_cases hAxis : HasAxis A ↔ HasAxis B
    · have hAxisRank : (if HasAxis B then 0 else 1 : ℕ) = (if HasAxis A then 0 else 1) := by
        by_cases hA : HasAxis A
        · simp [hA, hAxis.mp hA]
        · have hB : ¬ HasAxis B := fun hB => hA (hAxis.mpr hB)
          simp [hA, hB]
      rw [hAxisRank]
      apply Prod.Lex.right
      obtain ⟨hSatLe, hSatStrict⟩ := many_link_satisfied hn hAB hClasses hAxis
      by_cases hSat : manySatisfiedCount A < manySatisfiedCount B
      · have hBound : manySatisfiedCount B ≤ n :=
          (Finset.card_filter_le B (Satisfied B)).trans_eq (h (i + 1)).1
        exact Prod.Lex.left _ _ (Nat.sub_lt_sub_left (lt_of_lt_of_le hSat hBound) hSat)
      have hSatEq := le_antisymm hSatLe (Nat.le_of_not_gt hSat)
      rw [hSatEq]
      apply Prod.Lex.right
      have hLocked : IsLocked A := by
        by_contra hUnlocked
        exact hSat (hSatStrict hUnlocked)
      rcases many_link_locked hn hAB hLocked with hUnlocked | hFewer' | hNonmovable
      · simp [hLocked, hUnlocked]
      · exact (hFewer hFewer').elim
      · by_cases hLockedB : IsLocked B
        · simpa [hLocked, hLockedB] using Nat.succ_lt_succ hNonmovable
        · simp [hLocked, hLockedB]
    · have hA : ¬ HasAxis A := fun hA => hAxis ⟨preservesAxis, fun _ => hA⟩
      have hB : HasAxis B := by
        by_contra hB
        exact hAxis ⟨preservesAxis, fun h => (hB h).elim⟩
      simp only [ite_eq_left hB, ite_eq_right hA]
      exact Prod.Lex.left _ _ (Nat.zero_lt_succ 0)
  obtain ⟨a, ⟨i, hi⟩, hMin⟩ :=
    order.wf.has_min (Set.range fun i => rank (S i)) ⟨_, ⟨0, rfl⟩⟩
  exact hMin _ ⟨i + 1, rfl⟩ (hi ▸ step i)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
