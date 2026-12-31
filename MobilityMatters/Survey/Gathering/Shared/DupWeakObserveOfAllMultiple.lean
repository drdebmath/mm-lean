module

public import MobilityMatters.Survey.Gathering.Bridge

@[expose] public section

/-!
# Shared weak-observation lemmas (hub task #7772)

The single proofs of the two lemmas formerly duplicated in
`MobilityMatters.Survey.Gathering.AllMultiplicity` and
`MobilityMatters.Survey.Gathering.CrashMultiplicityImpossible`:
`weak_observe_of_all_multiple` and `visiblePositions_unlimited`.
Each of those files keeps its old public name as a thin application of
the lemma here; no statement changed.
-/

namespace MobilityMatters.Survey.Gathering.Shared.DupWeakObserveOfAllMultiple

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Schedule MobilityMatters.Formalization MobilityMatters.Plane
  MobilityMatters.Survey.Gathering.Models MobilityMatters.Variants.Gathering
open MobilityMatters.Assemble.Plane.Compose

open Classical

/-- **The reduction lemma** ("both multiplicity points behave the same as two robots",
[Pattanayak2019Crash] p. 3): when every observed point holds at least two robots, weak
multiplicity detection sees the view without multiplicity detection, each point flagged
`multiple`. -/
theorem weak_observe_of_all_multiple {α : Type*} [DecidableEq α] (m : Multiset α)
    (h : ∀ p ∈ m, 2 ≤ m.count p) :
    Multiplicity.observe .weak m
      = (Multiplicity.observe .none m).image (fun p => (p, Occupancy.multiple)) := by
  show m.toFinset.image _ = m.toFinset.image _
  apply Finset.image_congr
  intro p hp
  have := h p (Multiset.mem_toFinset.1 hp)
  have h1 : m.count p ≠ 1 := by omega
  simp [Occupancy.ofCount, h1]

/-- With unlimited visibility a robot sees the positions of all the robots, its own included. -/
theorem visiblePositions_unlimited {n : ℕ} (F : Frame) (pos : Config n) (i : Fin n) :
    visiblePositions .unlimited F pos i = Finset.univ.val.map fun j => F.toLocal (pos j) := by
  have hfil : (Finset.univ.filter fun j => j ≠ i ∧ Visibility.Sees .unlimited pos i j)
      = Finset.univ.erase i := by
    ext j; simp [Visibility.Sees, SeesUnlimited]
  rw [visiblePositions, visibleRobots, hfil, Finset.erase_val]
  conv_rhs => rw [← Multiset.cons_erase (Finset.mem_univ_val i)]
  rw [Multiset.map_cons]

end MobilityMatters.Survey.Gathering.Shared.DupWeakObserveOfAllMultiple
