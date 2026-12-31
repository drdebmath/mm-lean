module

public import MobilityMatters.Matter.Ports

@[expose] public section

/-!
# 2014 endpoint-owned port flags

This is the directional finite-flag interface from Derakhshandeh et al. (2014).
It is intentionally distinct from pair-shared memory and canonical public-memory
messages. The hidden particle indices below are engine data; the view exported to a
particle contains only its local slots, incoming flags, and its own shape.
-/

namespace MobilityMatters.Matter.PortCommunication

open MobilityMatters.Matter
open MobilityMatters.Matter.Ports

/-- Physical state of one indexed particle in the engine. -/
structure Particle where
  amp : Amp
  orientation : LocalOrientation

/-- A boundary port on endpoint `i` faces a boundary port on distinct endpoint `j`.
Both directional ports must be valid and point across the same lattice edge. -/
def Faces (p q : Particle) (s t : Slot) : Prop :=
  Valid p.amp p.orientation s ∧ Valid q.amp q.orientation t ∧
    target p.amp p.orientation s = origin q.amp t ∧
    target q.amp q.orientation t = origin p.amp s

/-- Endpoint-owned outgoing flag storage. Invalid slots are ignored by the physical
interface; keeping a total array makes updates straightforward. -/
abbrev FlagStore (ι : Type*) (F : Type*) := ι → Slot → F

/-- An observation at a local slot. No global node or particle index appears here. -/
abbrev AnonymousView (F : Type*) := Slot → Option F

/-- A witness that the actor's slot reads a flag owned by another endpoint. -/
structure IncomingWitness {ι : Type*} (cfg : ι → Particle) (flags : FlagStore ι F)
    (i : ι) (s : Slot) where
  endpoint : ι
  otherSlot : Slot
  distinct : endpoint ≠ i
  facing : Faces (cfg i) (cfg endpoint) s otherSlot
  value : F
  value_eq : value = flags endpoint otherSlot

/-- A hidden global lookup. The endpoint and facing slot are existentially selected
inside the engine; they are not included in the anonymous view. -/
noncomputable def incoming {ι : Type*} [Fintype ι] [DecidableEq ι] (cfg : ι → Particle)
    (flags : FlagStore ι F) (i : ι) (s : Slot) : Option F := by
  classical
  exact if h : ∃ j t, j ≠ i ∧ Faces (cfg i) (cfg j) s t then
    let j := Classical.choose h
    let t := Classical.choose (Classical.choose_spec h)
    some (flags j t)
  else none

/-- If no other endpoint faces the port, the hidden lookup is absent. -/
theorem incoming_absent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cfg : ι → Particle) (flags : FlagStore ι F) (i : ι) (s : Slot)
    (h : ¬ ∃ j t, j ≠ i ∧ Faces (cfg i) (cfg j) s t) :
    incoming cfg flags i s = none := by
  unfold incoming
  rw [dif_neg h]

/-- The lookup is absent exactly when there is no facing endpoint and slot. -/
theorem incoming_eq_none_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cfg : ι → Particle) (flags : FlagStore ι F) (i : ι) (s : Slot) :
    incoming cfg flags i s = none ↔
      ¬ ∃ j t, j ≠ i ∧ Faces (cfg i) (cfg j) s t := by
  classical
  by_cases h : ∃ j t, j ≠ i ∧ Faces (cfg i) (cfg j) s t <;>
    simp [incoming, h]

/-- Presence records a physical neighbour without exposing its hidden index. -/
theorem incoming_present_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cfg : ι → Particle) (flags : FlagStore ι F) (i : ι) (s : Slot) :
    (incoming cfg flags i s).isSome ↔
      ∃ j t, j ≠ i ∧ Faces (cfg i) (cfg j) s t := by
  classical
  by_cases h : ∃ j t, j ≠ i ∧ Faces (cfg i) (cfg j) s t <;>
    simp [incoming, h]

/-- A matching facing-port witness guarantees that the lookup is present. -/
theorem incoming_present {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cfg : ι → Particle) (flags : FlagStore ι F) (i j : ι) (s t : Slot)
    (hne : j ≠ i) (hf : Faces (cfg i) (cfg j) s t) :
    (incoming cfg flags i s).isSome := by
  classical
  exact (incoming_present_iff cfg flags i s).2 ⟨j, t, hne, hf⟩

/-- Exclusive occupancy makes the facing endpoint unique. The shared lattice node
is occupied by both purported neighbours, contradicting disjointness. -/
theorem facing_endpoint_unique {ι : Type*} (cfg : ι → Particle)
    (hex : Exclusive (fun i => (cfg i).amp)) (i j k : ι) (s t u : Slot)
    (hji : j ≠ i) (hki : k ≠ i)
    (hjt : Faces (cfg i) (cfg j) s t) (hku : Faces (cfg i) (cfg k) s u) : j = k := by
  by_contra hjk
  obtain ⟨x, hxs, _⟩ := hjt.2.1
  have hys : origin (cfg k).amp u = some x :=
    hku.2.2.1.symm.trans (hjt.2.2.1.trans hxs)
  have hxj' : x ∈ (cfg j).amp.occupied := Ports.origin_mem_occupied _ _ x hxs
  have hxk' : x ∈ (cfg k).amp.occupied := Ports.origin_mem_occupied _ _ x hys
  have hdis := hex j k hjk
  exact Finset.disjoint_left.mp hdis hxj' hxk'

/-- Once the endpoint is unique, the facing slot is unique too: both slots have
the same occupied origin and target in the same particle-local frame. -/
theorem facing_slot_unique (q : Particle) (hs : q.amp.WellFormed)
    {t u : Slot} (ht : Valid q.amp q.orientation t) (hu : Valid q.amp q.orientation u)
    (ho : origin q.amp t = origin q.amp u)
    (hd : target q.amp q.orientation t = target q.amp q.orientation u) : t = u :=
  valid_slot_eq_of_endpoints q.amp q.orientation hs ht hu ho hd

/-- Under exclusivity and well-formed shapes, a facing witness specifies the value
returned by the hidden lookup. -/
theorem incoming_eq_some {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cfg : ι → Particle) (flags : FlagStore ι F) (hex : Exclusive (fun i => (cfg i).amp))
    (hwf : ∀ i, (cfg i).amp.WellFormed) (i j : ι) (s t : Slot)
    (hne : j ≠ i) (hf : Faces (cfg i) (cfg j) s t) :
    incoming cfg flags i s = some (flags j t) := by
  classical
  unfold incoming
  split
  · rename_i hexists
    let k := Classical.choose hexists
    let u := Classical.choose (Classical.choose_spec hexists)
    have hchosen : k ≠ i ∧ Faces (cfg i) (cfg k) s u :=
      Classical.choose_spec (Classical.choose_spec hexists)
    change some (flags k u) = some (flags j t)
    have hkj : k = j :=
      facing_endpoint_unique cfg hex i k j s u t hchosen.1 hne hchosen.2 hf
    have hface : Faces (cfg i) (cfg j) s u := by
      simpa only [hkj] using hchosen.2
    have hut : u = t := facing_slot_unique (cfg j) (hwf j) hface.2.1 hf.2.1
      (hface.2.2.1.symm.trans hf.2.2.1)
      (hface.2.2.2.trans hf.2.2.2.symm)
    rw [hkj, hut]
  · rename_i hnone
    exact False.elim (hnone ⟨j, t, hne, hf⟩)

/-- Updating one particle's own flag array leaves all other endpoint-owned flags
unchanged. -/
def writeOwn {ι : Type*} [DecidableEq ι] (flags : FlagStore ι F)
    (actor : ι) (writes : Slot → Option F) : FlagStore ι F := fun i s =>
  if i = actor then (writes s).getD (flags i s) else flags i s

theorem writeOwn_other {ι : Type*} [DecidableEq ι] (flags : FlagStore ι F)
    (actor i : ι) (writes : Slot → Option F) (hne : i ≠ actor) (s : Slot) :
    writeOwn flags actor writes i s = flags i s := by
  simp [writeOwn, hne]

theorem writeOwn_actor {ι : Type*} [DecidableEq ι] (flags : FlagStore ι F)
    (actor : ι) (writes : Slot → Option F) (s : Slot) (v : F)
    (hw : writes s = some v) :
    writeOwn flags actor writes actor s = v := by
  simp [writeOwn, hw]

/-- A stationary flag write is readable on a facing port on the next observation.
The proposition states the source-level edge-flag behavior without modeling a
canonical message queue or changing either particle's private state. -/
theorem stationary_write_read {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cfg : ι → Particle) (flags : FlagStore ι F)
    (hex : Exclusive (fun i => (cfg i).amp)) (hwf : ∀ i, (cfg i).amp.WellFormed)
    (i j : ι) (s t : Slot) (hne : j ≠ i) (hf : Faces (cfg i) (cfg j) s t)
    (v : F) :
    incoming cfg (writeOwn flags j (fun u => if u = t then some v else none)) i s = some v := by
  rw [incoming_eq_some cfg _ hex hwf i j s t hne hf]
  simp [writeOwn]

end MobilityMatters.Matter.PortCommunication
