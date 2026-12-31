module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Shared helper: one activation preserves a split five-ring team (both adjacent views move outward)

| Source | Lean | Status |
|---|---|---|
| [Navarra2025Oblivious] Theorem III.3, p.5 (5-ring tower start, adjacent two-node views move away) | `adjOut_preserves_split_shared` | PROVED (helper; no survey claim) |

Factored out of `FiveTowerAwayStayEndAwayInAdjOut` and `FiveTowerMoveAEndAwayInAdjOut`,
which had identical copies.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- A single activation cannot gather a split team when both adjacent views move outward. -/
theorem adjOut_preserves_split_shared (alg : RingProgram)
    (hfront : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = 1 then 1 else 0) = .bwd)
    (hback : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = 4 then 1 else 0) = .fwd)
    {c : Fin alg.robots → ZMod 5} (hc : ¬ Gathered c) (i : Fin alg.robots) :
    ¬ Gathered (Function.update c i (dest .none alg c true i)) := by
  classical
  intro hg
  have hex : ∃ j, c j ≠ c i := by
    by_contra! hall
    exact hc (fun a b => (hall a).trans (hall b).symm)
  obtain ⟨j, hj⟩ := hex
  have hji : j ≠ i := fun h => hj (congrArg c h)
  have hmerge : dest .none alg c true i = c j := by
    simpa only [Function.update_self, Function.update_of_ne hji] using hg i j
  have hother (k : Fin alg.robots) (hki : k ≠ i) : c k = c j := by
    simpa only [Function.update_of_ne hki, Function.update_of_ne hji] using hg k j
  have hview (d : ZMod 5) (hd : c j = c i + d) :
      view .none c (c i) true = fun z => if z = 0 ∨ z = d then 1 else 0 := by
    funext z
    simp only [view, cap, sign, ite_true, one_mul]
    split_ifs with hz
    · apply Nat.min_eq_right
      unfold count
      apply Finset.card_pos.mpr
      rcases hz with rfl | rfl
      · exact ⟨i, by simp⟩
      · exact ⟨j, by simpa using hd⟩
    · have hzero : count c (c i + z) = 0 := by
        simp only [count, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
          Finset.mem_univ, true_implies]
        intro k hk
        apply hz
        by_cases hki : k = i
        · subst k
          exact Or.inl (add_left_cancel (hk.symm.trans (add_zero (c i)).symm))
        · exact Or.inr (add_left_cancel (hk.symm.trans ((hother k hki).trans hd)))
      simp [hzero]
  cases hmove : alg.move 5 (view .none c (c i) true) with
  | stay =>
      exact hj (by simpa [dest, sign, hmove, Move.delta] using hmerge.symm)
  | fwd =>
      have hd : c j = c i + 1 := by
        simpa [dest, sign, hmove, Move.delta] using hmerge.symm
      rw [hview 1 hd, hfront] at hmove
      cases hmove
  | bwd =>
      have hminus : (-1 : ZMod 5) = 4 := by decide
      have hd : c j = c i + 4 := by
        simpa only [dest, sign, ite_true, one_mul, hmove, Move.delta, hminus] using hmerge.symm
      rw [hview 4 hd, hback] at hmove
      cases hmove


end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
