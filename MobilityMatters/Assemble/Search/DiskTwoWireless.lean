module

public import MobilityMatters.Assemble.Search.DiskPrograms
public import MobilityMatters.Survey.EvacuationDisk.DiskTwoWireless
public import MobilityMatters.Formalization.Claims.Evacuation.DiskTwoWireless

@[expose] public section

/-!
# The models of `Search` for the variant `DiskTwoWireless`

Moved on 13 Nov 2026 from `MobilityMatters/Assemble/Search.lean`, verbatim and in the same namespaces (the full
names are unchanged): the declarations that read the generated claims, so that a change
of a statement no longer rebuilds what imports `Search.lean` (`scripts/split_claims_readers.py`).
-/

namespace MobilityMatters.Assemble.Search

open MobilityMatters.Search
open MobilityMatters.Formalization
open Classical
open MobilityMatters.Survey.EvacuationDisk
open MobilityMatters.Survey.Evacuation

/-- The assumptions of the assembled model of the variant "two wireless robots,
disk" are the ones the survey records. -/
theorem assemble_disk_two_wireless_assumptions :
    Models.model_disk_two_wireless.assumptions =
      Claims.evacuation.assumptions_disk_two_wireless := by
  rfl

/-- The **assembled model of the variant "two wireless robots, disk" agrees with
the hand-written model** of `MobilityMatters.Survey.EvacuationDisk`: the same
assumptions, the same team, and the same goal and measure. -/
theorem assemble_disk_two_wireless_agrees (w : OneExit)
    (alg : UnitStrategy 2 OneExit
      OneExit.exits) :
    Models.model_disk_two_wireless.Solves
        ⟨SearchStrategy.ofDisk alg, ofDisk_admissible alg⟩
        ⟨SearchInstance.ofDisk w, ofDisk_wellFormed w⟩ ↔
      model_disk_two_wireless.Solves alg w := by
  constructor
  · intro h
    have htask : Models.parts_disk_two_wireless.goal.within Models.parts_disk_two_wireless.algorithm (SearchStrategy.ofDisk alg)
        (SearchInstance.ofDisk w) := h
    have htask' : ∀ i, ∃ t, 0 ≤ t ∧ t ≤ alg.T ∧
        ∃ e ∈ OneExit.exits w, alg.γ w i t = e.pos := by
      intro i
      obtain ⟨t, ht0, ht1, e, he, hreach⟩ := htask i (by simp [SearchInstance.ofDisk])
      have hpos : e = w.exit.pos := by
        have he' : e ∈ ({w.exit.pos} : Finset (EuclideanSpace ℝ (Fin 2))) := by
          simpa [SearchInstance.ofDisk] using he
        exact Finset.mem_singleton.mp he'
      have hreach' : alg.γ w i t = w.exit.pos := by
        simp only [SearchStrategy.ofDisk] at hreach
        rw [OneExit.ofSearch_ofDisk] at hreach
        rw [hpos] at hreach
        exact hreach
      refine ⟨t, ht0, ht1, ?_⟩
      refine ⟨w.exit, ?_⟩
      exact ⟨by simp [OneExit.exits], hreach'⟩
    exact htask'
  · intro h
    change Models.parts_disk_two_wireless.goal.within Models.parts_disk_two_wireless.algorithm (SearchStrategy.ofDisk alg)
      (SearchInstance.ofDisk w)
    intro i _
    obtain ⟨t, ht0, ht1, e, he, hreach⟩ := h i
    have hpos : e.pos = w.exit.pos := by
      have hmem : e ∈ OneExit.exits w := he
      simp [OneExit.exits] at hmem
      exact congrArg Exit.pos hmem
    refine ⟨t, ht0, ht1, ?_⟩
    refine ⟨w.exit.pos, ?_, ?_⟩
    · simp [SearchInstance.ofDisk]
    · simp only [SearchStrategy.ofDisk]
      rw [OneExit.ofSearch_ofDisk]
      rw [hpos] at hreach
      exact hreach

end MobilityMatters.Assemble.Search
