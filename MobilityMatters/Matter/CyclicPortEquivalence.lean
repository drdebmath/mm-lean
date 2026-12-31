module

public import MobilityMatters.Matter.CyclicPortGeometry

@[expose] public section

/-!
# Cyclic labels as boundary ports

The ten labels are equivalent to the valid geometric boundary incidences of
an expanded particle. This is a geometric adapter, not a source-algorithm or
movement-equivalence theorem.
-/

namespace MobilityMatters.Matter.CyclicPortEquivalence

open MobilityMatters.Matter
open MobilityMatters.Matter.Ports
open MobilityMatters.Matter.CyclicPorts
open MobilityMatters.Matter.CyclicPortGeometry

/-- The ten cyclic labels enumerate exactly the valid boundary slots. -/
noncomputable def boundaryEquiv (h : Node) (o : LocalOrientation) (r : ZMod 6) :
    Fin 10 ≃ {s : Slot // Valid (framedShape h o r) o s} :=
  Equiv.ofBijective
    (fun i => ⟨labelToSlot r i, labelToSlot_valid h o r i⟩)
    ⟨by
       intro i j hij
       exact CyclicPortGeometry.labelToSlot_injective r (congrArg Subtype.val hij),
     by
       intro s
       obtain ⟨i, hi⟩ := (labelToSlot_coverage h o r s.val).mpr s.property
       exact ⟨i, Subtype.ext hi⟩⟩

@[simp] theorem boundaryEquiv_val (h : Node) (o : LocalOrientation)
    (r : ZMod 6) (i : Fin 10) :
    (boundaryEquiv h o r i).val = labelToSlot r i := rfl

/-- The same enumeration exists for every well-formed expanded particle,
not just particles presented in framed coordinates. -/
theorem expanded_boundary_equiv (a : Amp) (o : LocalOrientation)
    (hwf : a.WellFormed) (hex : a.expanded) :
    Nonempty (Fin 10 ≃ {s : Slot // Valid a o s}) := by
  obtain ⟨r, hr⟩ := expanded_eq_framedShape a o hwf hex
  have he : Fin 10 ≃ {s : Slot // Valid (framedShape a.head o r) o s} :=
    boundaryEquiv a.head o r
  rw [← hr] at he
  exact ⟨he⟩

/-- The local tail direction of a well-formed expanded particle is unique in
any fixed local orientation. -/
theorem expanded_unique_local_tail (a : Amp) (o : LocalOrientation)
    (hwf : a.WellFormed) (hex : a.expanded) :
    ∃! r : ZMod 6, a = framedShape a.head o r := by
  obtain ⟨r, hr⟩ := expanded_eq_framedShape a o hwf hex
  refine ⟨r, hr, ?_⟩
  intro q hq
  have ht : some (a.head + dirVec (o.toGlobal q)) =
      some (a.head + dirVec (o.toGlobal r)) := by
    have h := congrArg Amp.tail (hq.symm.trans hr)
    simpa [framedShape] using h
  exact toGlobal_injective o (dirVec_injective (add_left_cancel (Option.some.inj ht)))

/-- Every well-formed expanded particle has exactly ten valid incidences. -/
theorem expanded_boundary_card (a : Amp) (o : LocalOrientation)
    (hwf : a.WellFormed) (hex : a.expanded) :
    (by classical exact Fintype.card {s : Slot // Valid a o s}) = 10 := by
  classical
  have he := Classical.choice (expanded_boundary_equiv a o hwf hex)
  simpa using (Fintype.card_congr he).symm

/-- Every well-formed expanded particle has a boundary incidence whose
outside endpoint is adjacent to exactly one occupied node. This establishes
existence only; it does not prescribe how a zero ray evolves after movement. -/
theorem expanded_outer_boundary_exists (a : Amp) (o : LocalOrientation)
    (hwf : a.WellFormed) (hex : a.expanded) :
    ∃ s : Slot, ∃ t : Node, Valid a o s ∧ target a o s = some t ∧
      ∃! x : Node, x ∈ a.occupied ∧ lattice.Adj x t := by
  obtain ⟨r, hr⟩ := expanded_eq_framedShape a o hwf hex
  let s := labelToSlot r 0
  let t := framedTarget a.head o r s
  have hv : Valid a o s := by
    rw [hr]
    exact labelToSlot_valid a.head o r 0
  have ht : target a o s = some t := by
    rw [hr]
    exact framedTarget_eq_ports a.head o r s
  have hu : ∃! x : Node, x ∈ a.occupied ∧ lattice.Adj x t := by
    rw [hr]
    exact label_zero_unique_occupied a.head o r
  exact ⟨s, t, hv, ht, hu⟩

end MobilityMatters.Matter.CyclicPortEquivalence
