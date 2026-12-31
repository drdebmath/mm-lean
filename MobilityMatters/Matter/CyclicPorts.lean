module

public import MobilityMatters.Matter.Ports

@[expose] public section

/-!
# A source-local cyclic adapter for expanded particles

The ten labels below are boundary *incidences*, so the two incidences at a
common neighbour remain distinct.  The canonical shape has head `0`, tail
`dirVec r`, and identity local frame.  Label zero is the direction-zero
incidence at an outer neighbour: its target is adjacent to exactly one of
the two occupied nodes.  Translation and arbitrary local frames are outside
this module's scope.
-/

namespace MobilityMatters.Matter.CyclicPorts

open MobilityMatters.Matter
open MobilityMatters.Matter.Ports

/-- Canonical expanded particle, expressed in its own local frame. -/
def canonicalShape (r : ZMod 6) : Amp := ⟨0, some (dirVec r)⟩

/-- Identity frame used only for the canonical calculation. -/
def canonicalFrame : LocalOrientation := ⟨0, false⟩

/-- Target of an incidence in the canonical shape. -/
def canonicalTarget (r : ZMod 6) (s : Slot) : Node :=
  if s.1 then dirVec r + dirVec s.2 else dirVec s.2

/-- One step along the canonical boundary incidence cycle. Within an endpoint,
 directions increase by one; at a shared external neighbour, the walk switches
 endpoints and decreases the direction by one. -/
def BoundarySuccessor (r : ZMod 6) (s t : Slot) : Prop :=
  (s.1 = t.1 ∧ t.2 = s.2 + 1) ∨
  (s.1 ≠ t.1 ∧ canonicalTarget r s = canonicalTarget r t ∧ t.2 = s.2 - 1)

instance boundarySuccessorDecidable (r : ZMod 6) (s t : Slot) :
    Decidable (BoundarySuccessor r s t) := by
  unfold BoundarySuccessor
  infer_instance

/-- The next label, with wrap from nine to zero. -/
def cyclicSucc (i : Fin 10) : Fin 10 :=
  ⟨(i.val + 1) % 10, Nat.mod_lt _ (by decide)⟩

/-- Exactly the two internal incidences are excluded. -/
def CanonicalBoundary (r : ZMod 6) (s : Slot) : Prop :=
  if s.1 then s.2 ≠ r + 3 else s.2 ≠ r

instance canonicalBoundaryDecidable (r : ZMod 6) (s : Slot) :
    Decidable (CanonicalBoundary r s) := by
  unfold CanonicalBoundary
  infer_instance

/-- Finite presentation of lattice adjacency, for the canonical calculations. -/
def finiteAdjacent (x y : Node) : Prop := ∃ d : ZMod 6, y = x + dirVec d

instance finiteAdjacentDecidable (x y : Node) : Decidable (finiteAdjacent x y) := by
  unfold finiteAdjacent
  infer_instance

/-- The target is adjacent to exactly one occupied endpoint. -/
def CanonicalOuter (r : ZMod 6) (s : Slot) : Prop :=
  (finiteAdjacent 0 (canonicalTarget r s) ∧
    ¬ finiteAdjacent (dirVec r) (canonicalTarget r s)) ∨
  (¬ finiteAdjacent 0 (canonicalTarget r s) ∧
    finiteAdjacent (dirVec r) (canonicalTarget r s))

instance canonicalOuterDecidable (r : ZMod 6) (s : Slot) :
    Decidable (CanonicalOuter r s) := by
  unfold CanonicalOuter
  infer_instance

/-- The source's cyclic list of ten boundary incidences. The Boolean selects
 the tail when true and the head when false. -/
def rawCycle (r : ZMod 6) (i : Fin 10) : Slot :=
  match i.val with
  | 0 => (true, r)
  | 1 => (true, r + 1)
  | 2 => (true, r + 2)
  | 3 => (false, r + 1)
  | 4 => (false, r + 2)
  | 5 => (false, r + 3)
  | 6 => (false, r + 4)
  | 7 => (false, r + 5)
  | 8 => (true, r + 4)
  | _ => (true, r + 5)

/-- Position of the direction-zero outer incidence. In orientations 1 and 4,
 the other direction-zero incidence leads to a common neighbour and is skipped. -/
def zeroPivot (r : ZMod 6) : Fin 10 :=
  match r.val with
  | 0 => 0
  | 1 => 9
  | 2 => 6
  | 3 => 5
  | 4 => 4
  | _ => 1

/-- Cyclic labels beginning at the direction-zero outer incidence. -/
def labelToSlot (r : ZMod 6) (i : Fin 10) : Slot :=
  rawCycle r ⟨((zeroPivot r).val + i.val) % 10,
    Nat.mod_lt _ (by decide)⟩

/-- The six contracted-particle labels, represented by head incidences. -/
def contractedLabel (d : ZMod 6) : Slot := (false, d)

/-- Canonical targets agree with the geometric port definition. -/
theorem target_canonical (r : ZMod 6) (s : Slot) :
    target (canonicalShape r) canonicalFrame s = some (canonicalTarget r s) := by
  rcases s with ⟨b, d⟩
  cases b <;> simp [target, origin, canonicalShape, canonicalFrame,
    LocalOrientation.toGlobal, canonicalTarget]

/-- Finite adjacency here is exactly the ambient lattice adjacency. -/
theorem finiteAdjacent_iff (x y : Node) : finiteAdjacent x y ↔ lattice.Adj x y := Iff.rfl

/-- The finite boundary test has the full geometric meaning for this shape. -/
theorem canonicalBoundary_iff_valid (r : ZMod 6) (s : Slot) :
    CanonicalBoundary r s ↔ Valid (canonicalShape r) canonicalFrame s := by
  have hfinite : ∀ r : ZMod 6, ∀ s : Slot,
      CanonicalBoundary r s ↔
        canonicalTarget r s ≠ 0 ∧ canonicalTarget r s ≠ dirVec r := by decide
  rw [hfinite]
  rcases s with ⟨b, d⟩
  cases b <;> simp [Valid, origin, canonicalShape, canonicalFrame,
    LocalOrientation.toGlobal, Amp.occupied, canonicalTarget]

/-- The canonical expanded shape is well formed. -/
theorem canonicalShape_wellFormed (r : ZMod 6) : (canonicalShape r).WellFormed := by
  change lattice.Adj 0 (dirVec r)
  exact ⟨r, by simp⟩

theorem rawCycle_injective (r : ZMod 6) : Function.Injective (rawCycle r) := by
  exact (by decide : ∀ r : ZMod 6, Function.Injective (rawCycle r)) r

/-- Every geometric boundary incidence occurs in the raw cycle, exactly once. -/
theorem rawCycle_coverage (r : ZMod 6) (s : Slot) :
    (∃ i : Fin 10, rawCycle r i = s) ↔ CanonicalBoundary r s := by
  exact (by decide : ∀ r : ZMod 6, ∀ s : Slot,
    (∃ i : Fin 10, rawCycle r i = s) ↔ CanonicalBoundary r s) r s

/-- The raw list follows the boundary walk, including its last-to-first step. -/
theorem rawCycle_successor (r : ZMod 6) (i : Fin 10) :
    BoundarySuccessor r (rawCycle r i) (rawCycle r (cyclicSucc i)) := by
  exact (by decide : ∀ r : ZMod 6, ∀ i : Fin 10,
    BoundarySuccessor r (rawCycle r i) (rawCycle r (cyclicSucc i))) r i

theorem zeroPivot_direction (r : ZMod 6) :
    (rawCycle r (zeroPivot r)).2 = 0 := by
  exact (by decide : ∀ r : ZMod 6, (rawCycle r (zeroPivot r)).2 = 0) r

theorem zeroPivot_outer (r : ZMod 6) : CanonicalOuter r (rawCycle r (zeroPivot r)) := by
  exact (by decide : ∀ r : ZMod 6,
    CanonicalOuter r (rawCycle r (zeroPivot r))) r

/-- Among boundary incidences, the source criterion selects a unique pivot. -/
theorem zeroPivot_unique (r : ZMod 6) (s : Slot)
    (hb : CanonicalBoundary r s) (hd : s.2 = 0) (ho : CanonicalOuter r s) :
    s = rawCycle r (zeroPivot r) := by
  exact (by decide : ∀ r : ZMod 6, ∀ s : Slot,
    CanonicalBoundary r s → s.2 = 0 → CanonicalOuter r s →
      s = rawCycle r (zeroPivot r)) r s hb hd ho

theorem labelToSlot_injective (r : ZMod 6) :
    Function.Injective (labelToSlot r) := by
  exact (by decide : ∀ r : ZMod 6, Function.Injective (labelToSlot r)) r

/-- Starting at the chosen pivot preserves the complete boundary walk,
 including the transition from label nine back to label zero. -/
theorem labelToSlot_successor (r : ZMod 6) (i : Fin 10) :
    BoundarySuccessor r (labelToSlot r i) (labelToSlot r (cyclicSucc i)) := by
  exact (by decide : ∀ r : ZMod 6, ∀ i : Fin 10,
    BoundarySuccessor r (labelToSlot r i) (labelToSlot r (cyclicSucc i))) r i

/-- The labels cover exactly the finite canonical boundary test. -/
theorem labelToSlot_coverage (r : ZMod 6) (s : Slot) :
    (∃ i : Fin 10, labelToSlot r i = s) ↔ CanonicalBoundary r s := by
  exact (by decide : ∀ r : ZMod 6, ∀ s : Slot,
    (∃ i : Fin 10, labelToSlot r i = s) ↔ CanonicalBoundary r s) r s

/-- Exact coverage of the geometric boundary ports in the canonical shape. -/
theorem labelToSlot_coverage_valid (r : ZMod 6) (s : Slot) :
    (∃ i : Fin 10, labelToSlot r i = s) ↔
      Valid (canonicalShape r) canonicalFrame s := by
  rw [labelToSlot_coverage, canonicalBoundary_iff_valid]

theorem labelToSlot_valid (r : ZMod 6) (i : Fin 10) :
    Valid (canonicalShape r) canonicalFrame (labelToSlot r i) :=
  (labelToSlot_coverage_valid r _).mp ⟨i, rfl⟩

theorem labelToSlot_range_card (r : ZMod 6) :
    (Finset.univ.image (labelToSlot r)).card = 10 := by
  rw [Finset.card_image_of_injective _ (labelToSlot_injective r)]
  simp

theorem label_zero_direction (r : ZMod 6) : (labelToSlot r 0).2 = 0 := by
  exact (by decide : ∀ r : ZMod 6, (labelToSlot r 0).2 = 0) r

theorem label_zero_outer (r : ZMod 6) : CanonicalOuter r (labelToSlot r 0) := by
  exact (by decide : ∀ r : ZMod 6, CanonicalOuter r (labelToSlot r 0)) r

/-- The finite outer criterion gives the geometric exactly-one-neighbour claim. -/
theorem outer_unique_occupied (r : ZMod 6) (s : Slot) (h : CanonicalOuter r s) :
    ∃! x : Node, x ∈ (canonicalShape r).occupied ∧
      lattice.Adj x (canonicalTarget r s) := by
  rcases h with ⟨hh, ht⟩ | ⟨hh, ht⟩
  · refine ⟨0, ⟨by simp [canonicalShape, Amp.occupied], hh⟩, ?_⟩
    intro y hy
    have hm : y = 0 ∨ y = dirVec r := by
      simpa [canonicalShape, Amp.occupied] using hy.1
    rcases hm with hzero | htail
    · exact hzero
    · exact (ht ((finiteAdjacent_iff _ _).mpr (by simpa [htail] using hy.2))).elim
  · refine ⟨dirVec r, ⟨by simp [canonicalShape, Amp.occupied], ht⟩, ?_⟩
    intro y hy
    have hm : y = 0 ∨ y = dirVec r := by
      simpa [canonicalShape, Amp.occupied] using hy.1
    rcases hm with hzero | htail
    · exact (hh ((finiteAdjacent_iff _ _).mpr (by simpa [hzero] using hy.2))).elim
    · exact htail

/-- Source zero-label criterion, expressed using occupied nodes and lattice adjacency. -/
theorem label_zero_unique_occupied (r : ZMod 6) :
    ∃! x : Node, x ∈ (canonicalShape r).occupied ∧
      lattice.Adj x (canonicalTarget r (labelToSlot r 0)) :=
  outer_unique_occupied r _ (label_zero_outer r)

theorem contractedLabel_injective : Function.Injective contractedLabel := by
  intro d e h
  exact congrArg Prod.snd h

theorem contractedLabel_direction (d : ZMod 6) : (contractedLabel d).2 = d := rfl

/-- For a contracted particle, these six labels cover exactly its valid slots. -/
theorem contractedLabel_coverage (a : Amp) (o : LocalOrientation) (ha : a.contracted)
    (s : Slot) : (∃ d : ZMod 6, contractedLabel d = s) ↔ Valid a o s := by
  have ht : a.tail = none := ha
  rcases s with ⟨b, d⟩
  cases b <;> simp [contractedLabel, Valid, origin, Amp.occupied, ht,
    dirVec_ne_zero]

end MobilityMatters.Matter.CyclicPorts
