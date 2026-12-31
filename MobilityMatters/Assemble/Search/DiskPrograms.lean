module

public import MobilityMatters.Assemble.Search.DiskInstances
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication
public import MobilityMatters.Survey.Evacuation.Models.DiskTwoWireless

@[expose] public section

/-! Disk-paper programs over the composed meanings of the native two-wireless variant.
The compatibility engine imports this file; its definitions are not a dependency here.
The native and old propositions at these closed assumptions are definitionally equal. -/
namespace MobilityMatters.Assemble.Search

open MobilityMatters.Search
open MobilityMatters.Survey.EvacuationDisk
open MobilityMatters.Survey.Evacuation
open Classical

/-- **The facts about an instance of the disk**: it has one exit, the hidden point,
the domain is the unit disk, and the robots start at its centre. -/
theorem wellFormed_disk_facts {w : SearchInstance} (hw : Compose.WellFormed Models.parts_disk_two_wireless w) :
    w.exits = {w.hidden} ∧ w.start = 0 ∧ w.domain = unitDisk ∧
      OneExit.ofSearch w = ⟨⟨w.hidden, hw.2.2.1.1⟩⟩ := by
  have hcard : w.exits.card = 1 := hw.2.1
  have hmem : w.hidden ∈ w.exits := hw.2.2.1.2.2.2
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  have ha' : a = w.hidden := by
    have hmem' : w.hidden ∈ ({a} : Finset (EuclideanSpace ℝ (Fin 2))) := by
      rw [ha] at hmem
      exact hmem
    exact (Finset.mem_singleton.mp hmem').symm
  have hex : ({a} : Finset (EuclideanSpace ℝ (Fin 2)))
      = ({w.hidden} : Finset (EuclideanSpace ℝ (Fin 2))) :=
    Finset.singleton_inj.mpr ha'
  refine ⟨ha.trans hex, hw.2.2.1.2.2.1, hw.2.2.1.2.1, ?_⟩
  have h : w.hidden ∈ Metric.sphere 0 1 := hw.2.2.1.1
  rw [OneExit.ofSearch]
  split
  · next h' => exact OneExit.eq_of_exit_pos_eq rfl
  · next h' => exact absurd h h'

/-- The instance that corresponds to a disk instance is well formed for the axes of
the variant "two wireless robots, disk". -/
theorem ofDisk_wellFormed (w : OneExit) :
    Compose.WellFormed Models.parts_disk_two_wireless (SearchInstance.ofDisk w) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
  · change MobilityMatters.Problems.OneExit ({w.exit.pos} : Finset (EuclideanSpace ℝ (Fin 2)))
    simp [MobilityMatters.Problems.OneExit]
  · exact ⟨w.exit.onBoundary, rfl, rfl, by simp [SearchInstance.ofDisk]⟩
  · change (0 : ℕ) < 2
    omega
  · change (0 : ℕ) < 2
    omega
  · change (∅ : Finset ℕ).card ≤ 0
    simp
  · intro h
    cases h

/-- The hand-written strategy of the variant "two wireless robots, disk" is
admissible for the axes of the variant. -/
theorem ofDisk_admissible
    (alg : UnitStrategy 2 OneExit
      OneExit.exits) :
    Compose.Admissible Models.parts_disk_two_wireless (SearchStrategy.ofDisk alg) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · intro w hw r i
    simp only [SearchStrategy.ofDisk]
    exact (alg.physical.1 (OneExit.ofSearch w) i).trans
      (wellFormed_disk_facts hw).2.1.symm
  · intro w hw
    change EqualSpeeds (fun i t => alg.γ (OneExit.ofSearch w) i t)
    intro i s t hs hst
    have h := alg.physical.2.1 (OneExit.ofSearch w) i s t hs hst
    simpa [SpeedBounded] using h
  · intro w hw r i t ht
    simp only [SearchStrategy.ofDisk]
    have h := alg.physical.2.2.1 (OneExit.ofSearch w) i t ht
    rw [(wellFormed_disk_facts hw).2.2.1]
    simpa using h
  · intro w w' hw hw' hshape r i s hne
    have hne' : alg.γ (OneExit.ofSearch w) i s
        ≠ alg.γ (OneExit.ofSearch w') i s := by
      intro hcon
      apply hne
      simp only [SearchStrategy.ofDisk]
      exact hcon
    obtain ⟨j, t, ht0, ht1, hfound⟩ :=
      alg.physical.wirelessComm (OneExit.ofSearch w)
        (OneExit.ofSearch w') i s hne'
    refine ⟨j, t, ht0, le_trans ht1 le_rfl, ?_⟩
    show (Learns .wireless (SearchStrategy.ofDisk alg).senders
          ((SearchStrategy.ofDisk alg).γ w r) j i t s ∧ Found (SearchStrategy.ofDisk alg) w j t) ∨
        (Learns .wireless (SearchStrategy.ofDisk alg).senders
          ((SearchStrategy.ofDisk alg).γ w' r) j i t s ∧ Found (SearchStrategy.ofDisk alg) w' j t)
    rcases hfound with hfound | hfound
    · refine Or.inl ⟨ht1, ?_⟩
      obtain ⟨s', hs0, hs1, e, he, hreach⟩ := hfound
      have hmem : e.pos = w.hidden := by
        have he' : e = ⟨w.hidden, hw.2.2.1.1⟩ := by
          have : e ∈ OneExit.exits (OneExit.ofSearch w) := he
          rw [(wellFormed_disk_facts hw).2.2.2] at this
          simpa [OneExit.exits] using this
        exact congrArg Exit.pos he'
      refine ⟨s', hs0, hs1, ?_⟩
      simp only [SearchStrategy.ofDisk]
      exact hreach.trans hmem
    · refine Or.inr ⟨ht1, ?_⟩
      obtain ⟨s', hs0, hs1, e, he, hreach⟩ := hfound
      have hmem : e.pos = w'.hidden := by
        have he' : e = ⟨w'.hidden, hw'.2.2.1.1⟩ := by
          have : e ∈ OneExit.exits (OneExit.ofSearch w') := he
          rw [(wellFormed_disk_facts hw').2.2.2] at this
          simpa [OneExit.exits] using this
        exact congrArg Exit.pos he'
      refine ⟨s', hs0, hs1, ?_⟩
      simp only [SearchStrategy.ofDisk]
      exact hreach.trans hmem
  · intro w hw
    change NoFaults (fun i t => alg.γ (OneExit.ofSearch w) i t) w.hidden ((SearchStrategy.ofDisk alg).reports w)
    intro i
    exact reports_reliable (γ := fun i t => alg.γ (OneExit.ofSearch w) i t) (fun _ _ => rfl) i
  · intro h
    simp [SearchStrategy.ofDisk]
  · intro h
    simp [SearchStrategy.ofDisk]

end MobilityMatters.Assemble.Search
