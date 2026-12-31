module

public import MobilityMatters.Survey.Evacuation.Rows.DiskTwoWirelessAssembled
public import MobilityMatters.Survey.EvacuationRows.Tour
public import MobilityMatters.Survey.Evacuation.Models.DiskPriorityOne

@[expose] public section

/-!
# A partial upper bound for priority evacuation with one servant

Algorithm A2 of ordinary two-robot wireless evacuation also evacuates the queen.
Both robots first walk to a common boundary point and search in opposite directions;
at first discovery the robots learn the exit wirelessly and walk to it along chords.
Its deadline is `1 + 2π/3 + √3`, about 4.82645. This is weaker than the priority
bound 4.81855 and does not discharge either priority row. The existing A2 proof
establishes the causal motion, rather than giving the robots advance exit knowledge.
-/

namespace MobilityMatters.Survey.EvacuationRows.Priority

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationDisk

/-- A priority instance also meets the conditions of the ordinary wireless model;
the extra priority speed-profile condition can be discarded. -/
theorem priority_wellFormed_as_wireless {w : SearchInstance}
    (hw : WellFormed Models.parts_disk_priority_one w) :
    WellFormed Models.parts_disk_two_wireless w := by
  rcases hw with ⟨hk, he, hd, hq, ha, hf, hs, -⟩
  exact ⟨hk, he, hd, hq, ha, hf, trivial, fun h => nomatch h⟩

/-- A2 is admissible with the priority model's instance-supplied unit speeds. -/
theorem a2_priority_admissible :
    Admissible Models.parts_disk_priority_one (SearchStrategy.ofDisk TwoWireless.strategy) := by
  obtain ⟨hk, hstart, hspeed, hdomain, hcomm, hreport, hdet, hnom⟩ :=
    ofDisk_admissible TwoWireless.strategy
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw; exact hstart w (priority_wellFormed_as_wireless hw)
  · intro w hw
    apply speedOk_of_unit (by first | exact Or.inl rfl | exact Or.inr rfl) (hspeed w (priority_wellFormed_as_wireless hw))
    intro _ i
    have h := hw.speedProfile
    change (∀ i, 0 < w.speeds i) ∧ ∀ i, w.speeds i = 1 at h
    rw [h.2 i]
  · intro w hw; exact hdomain w (priority_wellFormed_as_wireless hw)
  · intro w w' hw hw'
    exact hcomm w w' (priority_wellFormed_as_wireless hw)
      (priority_wellFormed_as_wireless hw')
  · intro w hw; exact hreport w (priority_wellFormed_as_wireless hw)
  · exact hdet
  · intro h; contradiction

/-- The two-robot wireless A2 strategy, lifted to the disk with `SearchStrategy.ofDisk`, packaged as an algorithm of the one-servant priority model. Its admissibility proof is `a2_priority_admissible`; it is the algorithm used by `priority_one_a2_upper`. -/
noncomputable def a2 : Models.model_disk_priority_one.Algo :=
  ⟨SearchStrategy.ofDisk TwoWireless.strategy, a2_priority_admissible⟩

/-- The queen is at the exit by the A2 deadline on every admitted instance. -/
theorem a2_solves (w : Models.model_disk_priority_one.World)
    (hadm : Models.model_disk_priority_one.admits a2 w) :
    Models.model_disk_priority_one.Solves a2 w := by
  have hw := priority_wellFormed_as_wireless w.property
  have hq : w.val.queen < 2 := by
    have := w.property.2.2.2.1
    have hk : w.val.k = 2 := w.property.1
    omega
  change ∃ (i : Fin 2) (t : ℝ), i.val = w.val.queen ∧ 0 ≤ t ∧ t ≤ TwoWireless.bound ∧
    ∃ e ∈ w.val.exits, (SearchStrategy.ofDisk TwoWireless.strategy).γ w.val
      (SearchStrategy.ofDisk TwoWireless.strategy).coins i t = e
  refine ⟨⟨w.val.queen, hq⟩, TwoWireless.bound, rfl, TwoWireless.bound_pos.le, le_rfl,
    w.val.hidden, ?_, ?_⟩
  · rw [(wellFormed_disk_facts hw).1]
    exact Finset.mem_singleton_self _
  · exact TwoWireless.Assembled.native_all_at_bound w.val hw _ _

/-- A fully causal, non-vacuous upper bound, weaker than the survey's optimized one. -/
theorem priority_one_a2_upper :
    RClaim Models.model_disk_priority_one Bound.finite Bound.finite Bound.finite
      (RBound.atMost (1 + 2 * Real.pi / 3 + Real.sqrt 3)) := by
  refine ⟨a2, trivial, trivial, trivial, ?_,
    admits_instanceOf_one _ _ _ .disk (show 2 = 2 from rfl) (show 1 ≤ 2 by norm_num) rfl
      (disk_ok_instanceOf _ _) (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩) (fun h => nomatch h),
    a2_solves⟩
  intro w
  change (SearchStrategy.ofDisk TwoWireless.strategy).dist.expect
    (fun _ => (SearchStrategy.ofDisk TwoWireless.strategy).T) ≤ _
  rw [SearchDistribution.expect_const]
  exact le_rfl

#print axioms priority_one_a2_upper

end MobilityMatters.Survey.EvacuationRows.Priority
