module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHQ3Bound
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHExec

@[expose] public section

/-!
# Algorithm `A_H` solves `Q_3` within ten epochs (13 Nov 2026, session 3)

**`ah_time_Q3`**: on the instances of the class `solvableStart_hypercube_rr` with `d = 3`, every
execution of `ahRule` in the engine gathers, and takes at most `10` epochs (`hEpochTime`).  This
is the case `d = 3` of rows 19 and 22; the rows quantify over every `d ≥ 3` and are not proved
yet (the case `d ≥ 4` needs Tasks T2–T8).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

open MobilityMatters.Assemble.ObliviousGraphGathering

/-- **Every execution from an admitted start on `Q_3` gathers within `10` epochs.** -/
theorem ah_time_Q3 (w : HInstance) (hd : w.d = 3) (hw : Models.solvableStart_hypercube_rr w)
    (e : HExecution Models.axes_hypercube_rr w ahRule) :
    Gathers e.pos ∧ hEpochTime e ≤ 10 := by
  obtain ⟨d, hd1, k, hk, start⟩ := w
  simp only at hd
  subst hd
  obtain ⟨π, hrun, hact⟩ := exec_isRun e
  have hseq : ∀ t, ∃ a, e.active t = {a} := fun t => ⟨_, hact t⟩
  have hun := hw.2
  have h0 : e.pos 0 = start := e.start
  have hn2 : ¬ IsP2 (occ (e.pos 0)) := fun h => hun (h0 ▸ unsolvable_of_P2 _ h)
  have hn3 : ¬ IsP3 (occ (e.pos 0)) := fun h => hun (h0 ▸ unsolvable_of_P3 _ h)
  have h7 : (occ (e.pos 0)).card ≤ 7 := by
    by_contra hc
    have h8 : (occ (e.pos 0)).card = 8 := by have := card_le_eight (occ (e.pos 0)); omega
    have hfull : occ (e.pos 0) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [h8]; simp)
    exact hun (h0 ▸ unsolvable_of_full _ hfull)
  obtain ⟨x, hx⟩ := gather_Q3 hrun h7 hn2 hn3
  set R := rankQ3 (occ (e.pos 0))
  have hR : R ≤ 9 := rankQ3_le_nine h7
  refine ⟨⟨(R + 1) * k, x, hx⟩, ?_⟩
  have := hEpochTime_le e hseq hx
  have hdiv : (R + 1) * k / k = R + 1 := Nat.mul_div_cancel _ hk
  simp only at this
  rw [hdiv] at this
  omega

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH
