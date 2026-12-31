module

public import MobilityMatters.Matter.CyclicPortObservation

@[expose] public section

/-!
# Coverage of the anonymous cyclic observation interface

For an arbitrary well-formed expanded particle, the local tail direction used
by the observation interface selects a bijection between ten numeric labels
and its valid boundary slots. This is an interface/geometry bridge, not an
algorithm-correctness theorem.
-/

namespace MobilityMatters.Matter.EdgeFlags

open MobilityMatters.Matter.Ports
open MobilityMatters.Matter.CyclicPorts
open MobilityMatters.Matter.CyclicPortGeometry

/-- The anonymous local-tail observation determines a complete, injective
labeling of the expanded particle's boundary. -/
theorem localPort_expanded_coverage (a : Amp) (o : LocalOrientation)
    (hwf : a.WellFormed) (hex : a.expanded) :
    ∃ r : ZMod 6, localTail a o = some r ∧
      (∀ i : Fin 10, localPort (localTail a o) i = some (labelToSlot r i)) ∧
      (∀ s : Slot, (∃ i : Fin 10, localPort (localTail a o) i = some s) ↔
        Valid a o s) ∧
      (∀ i j : Fin 10, localPort (localTail a o) i =
        localPort (localTail a o) j → i = j) := by
  obtain ⟨r, hr⟩ := expanded_eq_framedShape a o hwf hex
  have ht : localTail a o = some r := by
    rw [hr]
    exact localTail_eq_some _ _ r rfl
  refine ⟨r, ht, ?_, ?_, ?_⟩
  · intro i
    rw [ht]
    rfl
  · intro s
    rw [ht]
    simp only [localPort, Option.some.injEq]
    rw [hr]
    exact labelToSlot_coverage a.head o r s
  · intro i j hij
    rw [ht] at hij
    exact CyclicPortGeometry.labelToSlot_injective r (Option.some.inj hij)

/-- In the contracted case, all six available labels name valid boundary
slots, and the remaining four labels are absent. -/
theorem localPort_contracted_valid (a : Amp) (o : LocalOrientation)
    (hc : a.contracted) (i : Fin 10) :
    (i.val < 6 → ∃ s, localPort (localTail a o) i = some s ∧ Valid a o s) ∧
    (6 ≤ i.val → localPort (localTail a o) i = none) := by
  have ht : localTail a o = none := localTail_none_of_contracted a o hc
  constructor
  · intro hi
    refine ⟨(false, (i.val : ZMod 6)), ?_, ?_⟩
    · simp [ht, localPort, hi]
    · have htail : a.tail = none := hc
      simp [Valid, origin, Amp.occupied, htail, dirVec_ne_zero]
  · intro hi
    simp [ht, localPort, Nat.not_lt.mpr hi]

/-- The numeric observation interface covers exactly the boundary slots of a
contracted particle. -/
theorem localPort_contracted_coverage (a : Amp) (o : LocalOrientation)
    (hc : a.contracted) (s : Slot) :
    (∃ i : Fin 10, localPort (localTail a o) i = some s) ↔ Valid a o s := by
  have ht : localTail a o = none := localTail_none_of_contracted a o hc
  have htail : a.tail = none := hc
  rcases s with ⟨b, d⟩
  cases b with
  | false =>
    constructor
    · intro _
      simp [Valid, origin, Amp.occupied, htail, dirVec_ne_zero]
    · intro _
      have hd : d.val < 6 := ZMod.val_lt d
      let i : Fin 10 := ⟨d.val, by omega⟩
      refine ⟨i, ?_⟩
      simp [ht, localPort, i, hd]
  | true =>
    simp [ht, localPort, Valid, origin, htail]

/-- The six present contracted labels never refer to the same incidence. -/
theorem localPort_contracted_injective (a : Amp) (o : LocalOrientation)
    (hc : a.contracted) (i j : Fin 10) (hi : i.val < 6) (hj : j.val < 6)
    (he : localPort (localTail a o) i = localPort (localTail a o) j) : i = j := by
  have ht : localTail a o = none := localTail_none_of_contracted a o hc
  have hd : (i.val : ZMod 6) = (j.val : ZMod 6) := by
    simpa [ht, localPort, hi, hj] using he
  apply Fin.ext
  have hv := congrArg ZMod.val hd
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hv

/-- For any well-formed particle, its anonymous numeric labels cover exactly
its valid geometric boundary incidences, regardless of expansion state. -/
theorem localPort_coverage (a : Amp) (o : LocalOrientation)
    (hwf : a.WellFormed) (s : Slot) :
    (∃ i : Fin 10, localPort (localTail a o) i = some s) ↔ Valid a o s := by
  cases ht : a.tail with
  | none => exact localPort_contracted_coverage a o ht s
  | some t =>
    obtain ⟨r, _, _, hcoverage, _⟩ :=
      localPort_expanded_coverage a o hwf ⟨t, ht⟩
    exact hcoverage s

/-- Two present numeric labels of a well-formed particle cannot identify the
same boundary incidence. Absent contracted labels are intentionally excluded. -/
theorem localPort_present_injective (a : Amp) (o : LocalOrientation)
    (hwf : a.WellFormed) (i j : Fin 10) (s : Slot)
    (hi : localPort (localTail a o) i = some s)
    (hj : localPort (localTail a o) j = some s) : i = j := by
  cases ht : a.tail with
  | none =>
    have htail : localTail a o = none := localTail_none_of_contracted a o ht
    have hia : i.val < 6 := by
      by_contra hn
      simp [htail, localPort, hn] at hi
    have hja : j.val < 6 := by
      by_contra hn
      simp [htail, localPort, hn] at hj
    exact localPort_contracted_injective a o ht i j hia hja (hi.trans hj.symm)
  | some t =>
    obtain ⟨r, _, _, _, hinj⟩ := localPort_expanded_coverage a o hwf ⟨t, ht⟩
    exact hinj i j (hi.trans hj.symm)

end MobilityMatters.Matter.EdgeFlags
