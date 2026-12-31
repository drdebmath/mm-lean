module

public import MobilityMatters.Matter.CyclicPorts

@[expose] public section

/-!
# Framed and translated geometry for the cyclic port adapter

The cyclic labels depend on the local tail direction and label index only.
This file transports the canonical ten-port calculation through arbitrary
particle-local rotations/reflections and translations of the lattice.
-/

namespace MobilityMatters.Matter.CyclicPortGeometry

open MobilityMatters.Matter
open MobilityMatters.Matter.Ports
open MobilityMatters.Matter.CyclicPorts

/-- Expanded particle with head `h` and local tail direction `r`. -/
def framedShape (h : Node) (o : LocalOrientation) (r : ZMod 6) : Amp :=
  ⟨h, some (h + dirVec (o.toGlobal r))⟩

/-- Geometric target of a head or tail incidence in the local frame. -/
def framedTarget (h : Node) (o : LocalOrientation) (r : ZMod 6) (s : Slot) : Node :=
  (if s.1 then h + dirVec (o.toGlobal r) else h) + dirVec (o.toGlobal s.2)

theorem framedShape_wellFormed (h : Node) (o : LocalOrientation) (r : ZMod 6) :
    (framedShape h o r).WellFormed := by
  change lattice.Adj h (h + dirVec (o.toGlobal r))
  exact ⟨o.toGlobal r, rfl⟩

/-- Every well-formed expanded particle has this representation in every local
frame; choosing a local tail direction adds no restriction on its shape. -/
theorem expanded_eq_framedShape (a : Amp) (o : LocalOrientation)
    (hwf : a.WellFormed) (hex : a.expanded) :
    ∃ r : ZMod 6, a = framedShape a.head o r := by
  obtain ⟨t, ht⟩ := hex
  have hadj : lattice.Adj a.head t := by
    simpa [Amp.WellFormed, ht] using hwf
  obtain ⟨d, hd⟩ := hadj
  obtain ⟨r, hr⟩ := Ports.toGlobal_surjective o d
  refine ⟨r, ?_⟩
  have htail : a.tail = some (a.head + dirVec (o.toGlobal r)) := by
    rw [hr, ← hd]
    exact ht
  rcases a with ⟨h, tail⟩
  change tail = some (h + dirVec (o.toGlobal r)) at htail
  cases htail
  rfl

theorem framedTarget_eq_ports (h : Node) (o : LocalOrientation) (r : ZMod 6)
    (s : Slot) : target (framedShape h o r) o s = some (framedTarget h o r s) := by
  rcases s with ⟨b, d⟩
  cases b <;> simp [target, origin, framedShape, framedTarget]

/-- Translation preserves adjacency. Only cancellation in the node group is
needed; the translating node is unrestricted. -/
theorem latticeAdjacentTranslate (h x y : Node) :
    lattice.Adj (h + x) (h + y) ↔ lattice.Adj x y := by
  change (∃ d : ZMod 6, h + y = (h + x) + dirVec d) ↔
    (∃ d : ZMod 6, y = x + dirVec d)
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d, ?_⟩
    exact add_left_cancel (show h + y = h + (x + dirVec d) by
      simpa only [add_assoc] using hd)
  · rintro ⟨d, hd⟩
    refine ⟨d, ?_⟩
    simpa only [add_assoc] using congrArg (fun z : Node => h + z) hd

theorem framedTarget_translate (h : Node) (o : LocalOrientation) (r : ZMod 6)
    (s : Slot) : framedTarget h o r s = h + framedTarget 0 o r s := by
  rcases s with ⟨b, d⟩
  cases b <;> simp [framedTarget, add_assoc]

private theorem framedValid_iff_target (h : Node) (o : LocalOrientation)
    (r : ZMod 6) (s : Slot) :
    Valid (framedShape h o r) o s ↔
      framedTarget h o r s ≠ h ∧
      framedTarget h o r s ≠ h + dirVec (o.toGlobal r) := by
  rcases s with ⟨b, d⟩
  cases b <;> simp [Valid, origin, framedShape, Amp.occupied, framedTarget]

/-- Boundary validity in arbitrary local frames is exactly the same ten-slot
test as in the canonical frame. -/
theorem framedBoundary_iff_valid (h : Node) (o : LocalOrientation) (r : ZMod 6)
    (s : Slot) : CanonicalBoundary r s ↔ Valid (framedShape h o r) o s := by
  -- This finite statement uses decidable node equality, not an existential
  -- quantifier over all nodes in the definition of `Valid`.
  have hf : ∀ rot : ZMod 6, ∀ flip : Bool, ∀ r : ZMod 6, ∀ s : Slot,
      CanonicalBoundary r s ↔
        framedTarget 0 ⟨rot, flip⟩ r s ≠ 0 ∧
        framedTarget 0 ⟨rot, flip⟩ r s ≠
          dirVec ((⟨rot, flip⟩ : LocalOrientation).toGlobal r) := by decide
  rcases o with ⟨rot, flip⟩
  rw [framedValid_iff_target, framedTarget_translate]
  constructor
  · intro hb
    obtain ⟨hh, ht⟩ := (hf rot flip r s).mp hb
    constructor
    · intro he
      apply hh
      exact add_left_cancel (show
        h + framedTarget 0 ⟨rot, flip⟩ r s = h + 0 by
          simpa only [add_zero] using he)
    · intro he
      exact ht (add_left_cancel he)
  · rintro ⟨hh, ht⟩
    apply (hf rot flip r s).mpr
    constructor
    · intro he
      apply hh
      simpa only [add_zero] using congrArg (fun z : Node => h + z) he
    · intro he
      exact ht (congrArg (fun z : Node => h + z) he)

theorem labelToSlot_valid (h : Node) (o : LocalOrientation) (r : ZMod 6) (i : Fin 10) :
    Valid (framedShape h o r) o (labelToSlot r i) := by
  apply (framedBoundary_iff_valid h o r _).mp
  exact (CyclicPorts.labelToSlot_coverage r _).mp ⟨i, rfl⟩

/-- The labels cover precisely every valid geometric boundary incidence. -/
theorem labelToSlot_coverage (h : Node) (o : LocalOrientation) (r : ZMod 6)
    (s : Slot) :
    (∃ i : Fin 10, labelToSlot r i = s) ↔ Valid (framedShape h o r) o s := by
  rw [← framedBoundary_iff_valid]
  exact CyclicPorts.labelToSlot_coverage r s

theorem labelToSlot_injective (r : ZMod 6) : Function.Injective (labelToSlot r) :=
  CyclicPorts.labelToSlot_injective r

theorem label_zero_direction_global (o : LocalOrientation) (r : ZMod 6) :
    o.toGlobal (labelToSlot r 0).2 = o.toGlobal 0 := by
  rw [label_zero_direction]

/-- In a fixed local frame, label zero has the same global direction for any
two local tail directions. -/
theorem label_zero_direction_global_invariant (o : LocalOrientation)
    (r r' : ZMod 6) :
    o.toGlobal (labelToSlot r 0).2 = o.toGlobal (labelToSlot r' 0).2 :=
  (label_zero_direction_global o r).trans (label_zero_direction_global o r').symm

/-- The outer-neighbour condition transported to an arbitrary frame and head. -/
def FramedOuter (h : Node) (o : LocalOrientation) (r : ZMod 6) (s : Slot) : Prop :=
  (lattice.Adj h (framedTarget h o r s) ∧
    ¬ lattice.Adj (h + dirVec (o.toGlobal r)) (framedTarget h o r s)) ∨
  (¬ lattice.Adj h (framedTarget h o r s) ∧
    lattice.Adj (h + dirVec (o.toGlobal r)) (framedTarget h o r s))

theorem label_zero_outer (h : Node) (o : LocalOrientation) (r : ZMod 6) :
    FramedOuter h o r (labelToSlot r 0) := by
  -- All quantifiers here range over finite types. The adjacency witnesses
  -- are the six directions, with the computable `finiteAdjacent` instance.
  have hf : ∀ rot : ZMod 6, ∀ flip : Bool, ∀ r : ZMod 6,
      let o : LocalOrientation := ⟨rot, flip⟩
      let t := framedTarget 0 o r (labelToSlot r 0)
      (finiteAdjacent 0 t ∧ ¬ finiteAdjacent (dirVec (o.toGlobal r)) t) ∨
      (¬ finiteAdjacent 0 t ∧ finiteAdjacent (dirVec (o.toGlobal r)) t) := by decide
  have hc : FramedOuter 0 o r (labelToSlot r 0) := by
    rcases o with ⟨rot, flip⟩
    simpa only [FramedOuter, zero_add, finiteAdjacent_iff] using hf rot flip r
  have hh : lattice.Adj h (framedTarget h o r (labelToSlot r 0)) ↔
      lattice.Adj 0 (framedTarget 0 o r (labelToSlot r 0)) := by
    rw [framedTarget_translate]
    simpa only [add_zero] using
      latticeAdjacentTranslate h 0 (framedTarget 0 o r (labelToSlot r 0))
  have ht : lattice.Adj (h + dirVec (o.toGlobal r))
        (framedTarget h o r (labelToSlot r 0)) ↔
      lattice.Adj (dirVec (o.toGlobal r))
        (framedTarget 0 o r (labelToSlot r 0)) := by
    rw [framedTarget_translate]
    exact latticeAdjacentTranslate h (dirVec (o.toGlobal r))
      (framedTarget 0 o r (labelToSlot r 0))
  unfold FramedOuter at hc ⊢
  rw [hh, ht]
  simpa only [zero_add] using hc

theorem label_zero_unique_occupied (h : Node) (o : LocalOrientation) (r : ZMod 6) :
    ∃! x : Node, x ∈ (framedShape h o r).occupied ∧
      lattice.Adj x (framedTarget h o r (labelToSlot r 0)) := by
  rcases label_zero_outer h o r with ⟨hh, ht⟩ | ⟨hh, ht⟩
  · refine ⟨h, ⟨by simp [framedShape, Amp.occupied], hh⟩, ?_⟩
    intro y hy
    have hm : y = h ∨ y = h + dirVec (o.toGlobal r) := by
      simpa [framedShape, Amp.occupied] using hy.1
    rcases hm with hz | hz
    · exact hz
    · exact (ht (by simpa [hz] using hy.2)).elim
  · refine ⟨h + dirVec (o.toGlobal r), ⟨by simp [framedShape, Amp.occupied], ht⟩, ?_⟩
    intro y hy
    have hm : y = h ∨ y = h + dirVec (o.toGlobal r) := by
      simpa [framedShape, Amp.occupied] using hy.1
    rcases hm with hz | hz
    · exact (hh (by simpa [hz] using hy.2)).elim
    · exact hz

end MobilityMatters.Matter.CyclicPortGeometry
