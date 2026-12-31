module

public import MobilityMatters.Matter.Handover
public import MobilityMatters.Matter.Ports

@[expose] public section

/-!
# Object-aware amoebot engine: view, writable memory, atomic handover

Task #144, Step 2 (contract approved 4 Dec 2026, items (i)-(iv) and ruling (a)).
This module is opt-in: it adds a new engine layer and changes no existing reading.

* **(i) E7/D4 object-aware view, expansion blocked by `O`.** A node seen through a
  port is empty, an object node, or a particle node ([Derakhshandeh2017Coating],
  §1.1 p.3; [Daymude2020Hull], §1.1). An expansion into an object node or an
  occupied node is not enabled.
* **(ii) E1/D5/N2 neighbour-readable/writable constant memory, union view.** An
  expanded particle sees through the ports of both endpoints ([Emek2019Deterministic]
  p.6; [Chalopin] p.6); every particle node seen carries the same-particle bit, the
  expanded bit and the occupant's memory; the actor may write the memory of the
  particles it sees ([Derakhshandeh2017Coating] p.3). The memory type is a parameter;
  `Program` requires it finite (constant memory).
* **(iii) N5/D6 atomic push and pull handover.** One whole-configuration commit through
  `Matter.Handover.transfer`: *pull* (an expanded actor contracts out of an endpoint and
  a contracted neighbour expands into it) and *push* (a contracted actor expands into a
  node of an expanded neighbour, which contracts) ([Derakhshandeh2017Coating] p.3,
  [Emek2019Deterministic] p.6, [Dufoulon2021Efficient] p.8: "performed by either p or
  q"). A failed movement leaves every body unchanged.
* **(iv) #131 initial roles.** Uniform idle memory; for the hull, a unique leader
  adjacent to `O`.
* **Ruling (a): tunnel width.** `NoNarrowTunnel O w` is the tunnel-width reading of
  "O cannot form tunnels of width less than w" (Derakhshandeh2017Coating p.5,
  Daymude p.4), with two sanity checks.

Frames are a fixed argument `frame : ι → LocalOrientation` of the engine, so they are
persistent by construction; the per-variant frame classes are #788's
(`PersistentOrientation.lean`) and are not rebuilt here. The program receives only its
own memory and its anonymous view: no index, team size or coordinate.

| Item (source) | Lean name | Status |
|---|---|---|
| object-aware cell, union view, same-particle bit | `cellAt`, `view`, `cellAt_of_mem`, `cellAt_object`, `view_tail_contracted`, `view_tail_expanded`, `sameBit_iff` | PROVED |
| expansion blocked by `O` and by particles | `ExpandOK`, `moveBody_expand_blocked_object` | PROVED |
| neighbour-readable memory | `view_reads_memory` | PROVED |
| neighbour-writable memory (single or agreeing sightings) | `writeMem`, `writeMem_self`, `writeMem_seen`, `writeMem_unseen` | PROVED |
| pull/push handover: one commit, preserved union, exactly two moves, unique partner | `pull_commit`, `push_commit`, `pullOK_unique`, `pushOK_unique` | PROVED |
| failed movement leaves bodies unchanged | `moveBody_pull_fail`, `moveBody_push_fail` | PROVED |
| physical validity (well formed, exclusive, object-free) along runs | `moveBody_valid`, `run_valid` | PROVED |
| initial roles (#131) | `UniformIdle`, `HullInitial`, `HullInitial.unique_leader` | PROVED |
| tunnel-width reading (ruling (a)) | `NoNarrowTunnel`, `noNarrowTunnel_singleton`, `not_noNarrowTunnel_figureTwo`, `coatingTunnelWidth_ge_four` | PROVED |
| half-turn pair regression (#274 C3/F1) | `halfTurn_views` | PROVED |
-/

namespace MobilityMatters.Assemble.Matter.ObjectView

open MobilityMatters.Matter
open MobilityMatters.Matter.Ports

/-! ## (i)-(ii) The object-aware view -/

/-- What a particle sees at the far end of a port. A particle node carries the
same-particle bit, the expanded bit and the occupant's memory. -/
inductive Cell (Q : Type*) where
  | empty
  | object
  | particle (same : Bool) (expanded : Bool) (memory : Q)

/-- An engine configuration: bodies and memories, indexed by hidden particle names. -/
structure Config (ι Q : Type*) where
  body : ι → Amp
  mem : ι → Q

variable {ι Q : Type*}

/-- Whether a body is expanded, as a bit. -/
def isExpanded (a : Amp) : Bool := a.tail.isSome

/-- The hidden occupant of a node, if any. -/
noncomputable def occupant (b : ι → Amp) (x : Node) : Option ι := by
  classical
  exact if h : ∃ j, x ∈ (b j).occupied then some (Classical.choose h) else none

theorem occupant_eq {b : ι → Amp} (hex : Exclusive b) {j : ι} {x : Node}
    (hx : x ∈ (b j).occupied) : occupant b x = some j := by
  classical
  have h : ∃ k, x ∈ (b k).occupied := ⟨j, hx⟩
  have hk : Classical.choose h = j := by
    by_contra hne
    exact Finset.disjoint_left.mp (hex _ _ hne) (Classical.choose_spec h) hx
  simp only [occupant, h, ↓reduceDIte, hk]

theorem occupant_none {b : ι → Amp} {x : Node} (hx : ∀ j, x ∉ (b j).occupied) :
    occupant b x = none := by
  classical
  have h : ¬ ∃ k, x ∈ (b k).occupied := fun ⟨k, hk⟩ => hx k hk
  simp only [occupant, h, ↓reduceDIte]

/-- The cell at node `x` as seen by particle `self`. -/
noncomputable def cellAt (O : Set Node) (c : Config ι Q) (self : ι) (x : Node) : Cell Q := by
  classical
  exact match occupant c.body x with
    | some j => .particle (decide (x ∈ (c.body self).occupied)) (isExpanded (c.body j)) (c.mem j)
    | none => if x ∈ O then .object else .empty

/-- The anonymous union view: every head slot, and every tail slot of an expanded
particle, shows its cell; a contracted particle has no tail slots. -/
noncomputable def view (O : Set Node) (frame : ι → LocalOrientation) (c : Config ι Q)
    (i : ι) : Slot → Option (Cell Q) :=
  fun s => (target (c.body i) (frame i) s).map (cellAt O c i)

theorem cellAt_of_mem {O : Set Node} {c : Config ι Q} (hex : Exclusive c.body)
    (self : ι) {j : ι} {x : Node} (hx : x ∈ (c.body j).occupied) :
    cellAt O c self x =
      .particle (decide (x ∈ (c.body self).occupied)) (isExpanded (c.body j)) (c.mem j) := by
  simp only [cellAt, occupant_eq hex hx]

theorem cellAt_object {O : Set Node} {c : Config ι Q} (self : ι) {x : Node}
    (hx : ∀ j, x ∉ (c.body j).occupied) (hO : x ∈ O) : cellAt O c self x = .object := by
  simp only [cellAt, occupant_none hx, hO, ↓reduceIte]

theorem cellAt_empty {O : Set Node} {c : Config ι Q} (self : ι) {x : Node}
    (hx : ∀ j, x ∉ (c.body j).occupied) (hO : x ∉ O) : cellAt O c self x = .empty := by
  simp only [cellAt, occupant_none hx, hO, ↓reduceIte]

/-- The same-particle bit is set exactly when the occupant is the viewer. -/
theorem sameBit_iff {b : ι → Amp} (hex : Exclusive b) {self j : ι} {x : Node}
    (hx : x ∈ (b j).occupied) : x ∈ (b self).occupied ↔ j = self := by
  constructor
  · intro hs
    by_contra hne
    exact Finset.disjoint_left.mp (hex _ _ hne) hx hs
  · rintro rfl; exact hx

/-- A contracted particle has no tail slots. -/
theorem view_tail_contracted (O : Set Node) (frame : ι → LocalOrientation) (c : Config ι Q)
    (i : ι) (h : (c.body i).tail = none) (d : ZMod 6) : view O frame c i (true, d) = none := by
  simp [view, target, origin, h]

/-- An expanded particle sees through its tail slots too (N2). -/
theorem view_tail_expanded (O : Set Node) (frame : ι → LocalOrientation) (c : Config ι Q)
    (i : ι) {t : Node} (h : (c.body i).tail = some t) (d : ZMod 6) :
    view O frame c i (true, d) = some (cellAt O c i (t + dirVec ((frame i).toGlobal d))) := by
  simp [view, target, origin, h]

/-- Neighbour-readable memory: a slot whose edge ends in particle `j` shows `j`'s
memory, its expanded bit and the same-particle bit. -/
theorem view_reads_memory {O : Set Node} {frame : ι → LocalOrientation} {c : Config ι Q}
    (hex : Exclusive c.body) {i j : ι} {s : Slot} {x : Node}
    (hs : target (c.body i) (frame i) s = some x) (hx : x ∈ (c.body j).occupied) :
    view O frame c i s =
      some (.particle (decide (x ∈ (c.body i).occupied)) (isExpanded (c.body j)) (c.mem j)) := by
  simp only [view, hs, Option.map_some, cellAt_of_mem hex i hx]

/-! ## (ii) Neighbour-writable memory -/

/-- Particle `j` is seen by `i` through slot `s`. -/
def Sees (b : ι → Amp) (frame : ι → LocalOrientation) (i j : ι) (s : Slot) : Prop :=
  ∃ x, target (b i) (frame i) s = some x ∧ x ∈ (b j).occupied

/-- The memory update of one activation: the actor stores `own`; each other particle
seen through a slot carrying a write takes that write. -/
noncomputable def writeMem (b : ι → Amp) (frame : ι → LocalOrientation) (mem : ι → Q)
    (i : ι) (own : Q) (w : Slot → Option Q) : ι → Q := by
  classical
  exact fun j =>
    if j = i then own
    else if h : ∃ s, (w s).isSome ∧ Sees b frame i j s then
      (w (Classical.choose h)).getD (mem j)
    else mem j

theorem writeMem_self (b : ι → Amp) (frame : ι → LocalOrientation) (mem : ι → Q)
    (i : ι) (own : Q) (w : Slot → Option Q) : writeMem b frame mem i own w i = own := by
  simp [writeMem]

theorem writeMem_unseen {b : ι → Amp} {frame : ι → LocalOrientation} {mem : ι → Q}
    {i j : ι} {own : Q} {w : Slot → Option Q} (hji : j ≠ i)
    (h : ∀ s, (w s).isSome → ¬ Sees b frame i j s) : writeMem b frame mem i own w j = mem j := by
  classical
  have h' : ¬ ∃ s, (w s).isSome ∧ Sees b frame i j s := fun ⟨s, hs, hv⟩ => h s hs hv
  simp only [writeMem, hji, ↓reduceIte, h', ↓reduceDIte]

/-- A write reaches the neighbour; when an expanded neighbour is seen through several
slots, the writes on those slots must agree. -/
theorem writeMem_seen {b : ι → Amp} {frame : ι → LocalOrientation} {mem : ι → Q}
    {i j : ι} {own q : Q} {w : Slot → Option Q} (hji : j ≠ i) {s : Slot}
    (hs : Sees b frame i j s) (hw : w s = some q)
    (hagree : ∀ s', (w s').isSome → Sees b frame i j s' → w s' = some q) :
    writeMem b frame mem i own w j = q := by
  classical
  have h : ∃ s, (w s).isSome ∧ Sees b frame i j s := ⟨s, by simp [hw], hs⟩
  have hc := Classical.choose_spec h
  simp only [writeMem, hji, ↓reduceIte, h, ↓reduceDIte, hagree _ hc.1 hc.2, Option.getD_some]

/-! ## (i), (iii) Movement -/

/-- The node in local direction `d` from the head. -/
def headTarget (a : Amp) (o : LocalOrientation) (d : ZMod 6) : Node :=
  a.head + dirVec (o.toGlobal d)

/-- The movements a program may request. -/
inductive Move where
  | stay
  | expand (d : ZMod 6)
  | contract (keepHead : Bool)
  /-- Pull through slot `s`: vacate the endpoint `s.1` to the contracted neighbour. -/
  | pull (s : Slot)
  /-- Push through head slot `d`: expand into a node of an expanded neighbour. -/
  | push (d : ZMod 6)

/-- An expansion is enabled only into a node that is neither an object node nor
occupied ([Derakhshandeh2017Coating] p.3). -/
def ExpandOK (O : Set Node) (b : ι → Amp) (frame : ι → LocalOrientation) (i : ι)
    (d : ZMod 6) : Prop :=
  (b i).contracted ∧ headTarget (b i) (frame i) d ∉ O ∧
    ∀ j, headTarget (b i) (frame i) d ∉ (b j).occupied

/-- Pull partner `j` through slot `s`. -/
def PullOK (b : ι → Amp) (frame : ι → LocalOrientation) (i : ι) (s : Slot) (j : ι) : Prop :=
  j ≠ i ∧ (b i).expanded ∧ (b j).contracted ∧ target (b i) (frame i) s = some (b j).head

/-- Push partner `j` through head slot `d`. -/
def PushOK (b : ι → Amp) (frame : ι → LocalOrientation) (i : ι) (d : ZMod 6) (j : ι) :
    Prop :=
  j ≠ i ∧ (b i).contracted ∧ (b j).expanded ∧ headTarget (b i) (frame i) d ∈ (b j).occupied

/-- Which endpoint an expanded donor keeps when node `x` is taken from it. -/
def pushKeep (a : Amp) (x : Node) : Bool := !(decide (x = a.head))

/-- The whole-configuration commit of one movement. -/
noncomputable def moveBody [DecidableEq ι] (O : Set Node) (frame : ι → LocalOrientation)
    (b : ι → Amp) (i : ι) : Move → ι → Amp := by
  classical
  exact fun m =>
    match m with
    | .stay => b
    | .expand d =>
        if ExpandOK O b frame i d then
          Function.update b i ⟨(b i).head, some (headTarget (b i) (frame i) d)⟩
        else b
    | .contract k =>
        if (b i).expanded then Function.update b i ⟨Handover.retained (b i) k, none⟩ else b
    | .pull s =>
        if h : ∃ j, PullOK b frame i s j then Handover.transfer b i (Classical.choose h) s.1
        else b
    | .push d =>
        if h : ∃ j, PushOK b frame i d j then
          Handover.transfer b (Classical.choose h) i
            (pushKeep (b (Classical.choose h)) (headTarget (b i) (frame i) d))
        else b

/-- Object-free bodies. -/
def ObjectFree (O : Set Node) (b : ι → Amp) : Prop := ∀ i x, x ∈ (b i).occupied → x ∉ O

/-- Physical validity: well formed, exclusive, disjoint from the object. -/
def Valid (O : Set Node) (b : ι → Amp) : Prop :=
  (∀ i, (b i).WellFormed) ∧ Exclusive b ∧ ObjectFree O b

theorem valid_update [DecidableEq ι] {O : Set Node} {b : ι → Amp} {i : ι} {a : Amp}
    (hv : Valid O b) (hwf : a.WellFormed)
    (hfree : ∀ x ∈ a.occupied, x ∉ O ∧ ∀ j, j ≠ i → x ∉ (b j).occupied) :
    Valid O (Function.update b i a) := by
  obtain ⟨hw, hex, hobj⟩ := hv
  refine ⟨?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst hj; simpa using hwf
    · simpa [Function.update_of_ne hj] using hw j
  · intro j k hjk
    by_cases hj : j = i
    · subst hj
      have hk : k ≠ j := Ne.symm hjk
      rw [Function.update_self, Function.update_of_ne hk]
      exact Finset.disjoint_left.mpr (fun x hx hx' => (hfree x hx).2 k hk hx')
    · by_cases hk : k = i
      · subst hk
        rw [Function.update_self, Function.update_of_ne hj]
        exact Finset.disjoint_left.mpr (fun x hx hx' => (hfree x hx').2 j hj hx)
      · rw [Function.update_of_ne hj, Function.update_of_ne hk]
        exact hex j k hjk
  · intro j x hx
    by_cases hj : j = i
    · subst hj; rw [Function.update_self] at hx; exact (hfree x hx).1
    · rw [Function.update_of_ne hj] at hx; exact hobj j x hx

theorem pull_enabled {b : ι → Amp} {frame : ι → LocalOrientation} {i j : ι} {s : Slot}
    (h : PullOK b frame i s j) : Handover.Enabled b i j s.1 := by
  obtain ⟨hji, hi, hj, ht⟩ := h
  refine ⟨Ne.symm hji, hi, hj, ?_⟩
  obtain ⟨t, htail⟩ := hi
  rcases s with ⟨e, d⟩
  cases e
  · have hh : (b i).head + dirVec ((frame i).toGlobal d) = (b j).head := by
      simpa [target, origin] using ht
    show lattice.Adj (b j).head (b i).head
    rw [← hh]
    exact (show lattice.Adj (b i).head ((b i).head + dirVec ((frame i).toGlobal d)) from
      ⟨_, rfl⟩).symm
  · have hh : t + dirVec ((frame i).toGlobal d) = (b j).head := by
      simpa [target, origin, htail] using ht
    show lattice.Adj (b j).head (b i).tailNode
    have htn : (b i).tailNode = t := by simp [Amp.tailNode, htail]
    rw [htn, ← hh]
    exact (show lattice.Adj t (t + dirVec ((frame i).toGlobal d)) from ⟨_, rfl⟩).symm

theorem vacated_pushKeep {a : Amp} {x : Node} (ha : a.expanded) (hx : x ∈ a.occupied) :
    Handover.vacated a (pushKeep a x) = x := by
  obtain ⟨t, ht⟩ := ha
  by_cases hxh : x = a.head
  · simp [pushKeep, hxh, Handover.vacated]
  · have hxt : x = t := by
      rw [Amp.occupied_of_expanded a t ht] at hx
      simpa [hxh] using hx
    subst hxt
    simp [pushKeep, hxh, Handover.vacated, Amp.tailNode, ht]

theorem push_enabled {b : ι → Amp} {frame : ι → LocalOrientation} {i j : ι} {d : ZMod 6}
    (h : PushOK b frame i d j) :
    Handover.Enabled b j i (pushKeep (b j) (headTarget (b i) (frame i) d)) := by
  obtain ⟨hji, hi, hj, hx⟩ := h
  refine ⟨hji, hj, hi, ?_⟩
  rw [vacated_pushKeep hj hx]
  exact ⟨_, rfl⟩

/-- Under exclusion the pull partner is unique. -/
theorem pullOK_unique {b : ι → Amp} (hex : Exclusive b) {frame : ι → LocalOrientation}
    {i j j' : ι} {s : Slot} (h : PullOK b frame i s j) (h' : PullOK b frame i s j') :
    j = j' := by
  have hh : (b j).head = (b j').head := Option.some.inj (h.2.2.2.symm.trans h'.2.2.2)
  by_contra hne
  exact Finset.disjoint_left.mp (hex _ _ hne) (Amp.mem_occupied_head _)
    (hh ▸ Amp.mem_occupied_head _)

/-- Under exclusion the push partner is unique. -/
theorem pushOK_unique {b : ι → Amp} (hex : Exclusive b) {frame : ι → LocalOrientation}
    {i j j' : ι} {d : ZMod 6} (h : PushOK b frame i d j) (h' : PushOK b frame i d j') :
    j = j' := by
  by_contra hne
  exact Finset.disjoint_left.mp (hex _ _ hne) h.2.2.2 h'.2.2.2

theorem transfer_valid [DecidableEq ι] {O : Set Node} {b : ι → Amp} {d r : ι} {k : Bool}
    (h : Handover.Enabled b d r k) (hv : Valid O b) : Valid O (Handover.transfer b d r k) := by
  obtain ⟨hw, hex, hobj⟩ := hv
  refine ⟨Handover.transfer_wellFormed b d r k h hw, Handover.transfer_exclusive b d r k h hw hex,
    ?_⟩
  intro j x hx
  have hmem : x ∈ occupiedNodes (Handover.transfer b d r k) := ⟨j, hx⟩
  rw [Handover.occupiedNodes_transfer b d r k h] at hmem
  obtain ⟨j', hj'⟩ := hmem
  exact hobj j' x hj'

/-- Every movement commit keeps the configuration physically valid. -/
theorem moveBody_valid [DecidableEq ι] {O : Set Node} {frame : ι → LocalOrientation}
    {b : ι → Amp} (hv : Valid O b) (i : ι) (m : Move) : Valid O (moveBody O frame b i m) := by
  classical
  cases m with
  | stay => exact hv
  | expand d =>
    simp only [moveBody]
    split_ifs with h
    · obtain ⟨hc, hO, hfree⟩ := h
      apply valid_update hv
      · exact ⟨(frame i).toGlobal d, rfl⟩
      · intro x hx
        simp only [Amp.occupied, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ⟨hv.2.2 i _ (Amp.mem_occupied_head _), fun j hj hx =>
            Finset.disjoint_left.mp (hv.2.1 i j (Ne.symm hj)) (Amp.mem_occupied_head _) hx⟩
        · exact ⟨hO, fun j _ => hfree j⟩
    · exact hv
  | contract k =>
    simp only [moveBody]
    split_ifs with h
    · apply valid_update hv
      · show True; trivial
      · intro x hx
        simp only [Amp.occupied, Finset.mem_singleton] at hx
        subst hx
        have hm := Handover.retained_mem_occupied (b i) k h
        exact ⟨hv.2.2 i _ hm, fun j hj hx =>
          Finset.disjoint_left.mp (hv.2.1 i j (Ne.symm hj)) hm hx⟩
    · exact hv
  | pull s =>
    simp only [moveBody]
    split_ifs with h
    · exact transfer_valid (pull_enabled (Classical.choose_spec h)) hv
    · exact hv
  | push d =>
    simp only [moveBody]
    split_ifs with h
    · exact transfer_valid (push_enabled (Classical.choose_spec h)) hv
    · exact hv

/-- An expansion into an object node is not enabled: nothing moves. -/
theorem moveBody_expand_blocked_object [DecidableEq ι] {O : Set Node}
    {frame : ι → LocalOrientation} {b : ι → Amp} {i : ι} {d : ZMod 6}
    (h : headTarget (b i) (frame i) d ∈ O) : moveBody O frame b i (.expand d) = b := by
  classical
  have hn : ¬ ExpandOK O b frame i d := fun hok => hok.2.1 h
  simp only [moveBody, hn, ↓reduceIte]

theorem moveBody_pull_fail [DecidableEq ι] {O : Set Node} {frame : ι → LocalOrientation}
    {b : ι → Amp} {i : ι} {s : Slot} (h : ¬ ∃ j, PullOK b frame i s j) :
    moveBody O frame b i (.pull s) = b := by
  classical
  simp only [moveBody, h, ↓reduceDIte]

theorem moveBody_push_fail [DecidableEq ι] {O : Set Node} {frame : ι → LocalOrientation}
    {b : ι → Amp} {i : ι} {d : ZMod 6} (h : ¬ ∃ j, PushOK b frame i d j) :
    moveBody O frame b i (.push d) = b := by
  classical
  simp only [moveBody, h, ↓reduceDIte]

/-- The number of executed moves of a commit: the particles whose body changed.
A disabled movement or a stay contributes zero. -/
noncomputable def movedCount [Fintype ι] (b b' : ι → Amp) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j => b' j ≠ b j)).card

theorem movedCount_self [Fintype ι] (b : ι → Amp) : movedCount b b = 0 := by
  classical
  simp [movedCount]

/-- A handover executes exactly two moves: the donor's contraction and the
recipient's expansion (#113's measure). -/
theorem transfer_movedCount [Fintype ι] [DecidableEq ι] {b : ι → Amp} {d r : ι} {k : Bool}
    (h : Handover.Enabled b d r k) : movedCount b (Handover.transfer b d r k) = 2 := by
  classical
  obtain ⟨hdr, ⟨t, ht⟩, hr, _⟩ := h
  have hset : Finset.univ.filter (fun j => Handover.transfer b d r k j ≠ b j) = {d, r} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hne
      push Not at hne
      exact hj (Handover.transfer_other b d r j k hne.1 hne.2)
    · rintro (rfl | rfl)
      · rw [Handover.transfer_donor b j r k hdr]
        intro heq
        have := congrArg Amp.tail heq
        simp [ht] at this
      · rw [Handover.transfer_recipient b d j k hdr]
        intro heq
        have := congrArg Amp.tail heq
        have hr' : (b j).tail = none := hr
        simp [hr'] at this
  simp only [movedCount]
  convert Finset.card_pair hdr using 2

/-- **Pull commit** (N5/D6): one whole-configuration commit that preserves the occupied
union and validity and executes exactly two moves. -/
theorem pull_commit [Fintype ι] [DecidableEq ι] {O : Set Node}
    {frame : ι → LocalOrientation} {b : ι → Amp} (hv : Valid O b) {i : ι} {s : Slot}
    (h : ∃ j, PullOK b frame i s j) :
    occupiedNodes (moveBody O frame b i (.pull s)) = occupiedNodes b ∧
      movedCount b (moveBody O frame b i (.pull s)) = 2 ∧
      Valid O (moveBody O frame b i (.pull s)) := by
  classical
  have he := pull_enabled (Classical.choose_spec h)
  have hm : moveBody O frame b i (.pull s) = Handover.transfer b i (Classical.choose h) s.1 := by
    simp only [moveBody, h, ↓reduceDIte]
  rw [hm]
  exact ⟨Handover.occupiedNodes_transfer b _ _ _ he, transfer_movedCount he,
    transfer_valid he hv⟩

/-- **Push commit** (N5/D6). -/
theorem push_commit [Fintype ι] [DecidableEq ι] {O : Set Node}
    {frame : ι → LocalOrientation} {b : ι → Amp} (hv : Valid O b) {i : ι} {d : ZMod 6}
    (h : ∃ j, PushOK b frame i d j) :
    occupiedNodes (moveBody O frame b i (.push d)) = occupiedNodes b ∧
      movedCount b (moveBody O frame b i (.push d)) = 2 ∧
      Valid O (moveBody O frame b i (.push d)) := by
  classical
  have he := push_enabled (Classical.choose_spec h)
  have hm : moveBody O frame b i (.push d) = Handover.transfer b (Classical.choose h) i
      (pushKeep (b (Classical.choose h)) (headTarget (b i) (frame i) d)) := by
    simp only [moveBody, h, ↓reduceDIte]
  rw [hm]
  exact ⟨Handover.occupiedNodes_transfer b _ _ _ he, transfer_movedCount he,
    transfer_valid he hv⟩

/-! ## Programs and sequential runs -/

/-- A constant-memory program: it reads only its memory and its anonymous view, and
returns its new memory, writes to the particles it sees, and a movement. -/
structure Program (Q : Type*) [Fintype Q] where
  compute : Q → (Slot → Option (Cell Q)) → Q × (Slot → Option Q) × Move

/-- One atomic activation of particle `i`. -/
noncomputable def step [DecidableEq ι] [Fintype Q] (O : Set Node)
    (frame : ι → LocalOrientation) (P : Program Q) (c : Config ι Q) (i : ι) : Config ι Q :=
  let out := P.compute (c.mem i) (view O frame c i)
  { body := moveBody O frame c.body i out.2.2
    mem := writeMem c.body frame c.mem i out.1 out.2.1 }

/-- A sequential run under the activation sequence `actor`; frames are fixed. -/
noncomputable def run [DecidableEq ι] [Fintype Q] (O : Set Node)
    (frame : ι → LocalOrientation) (P : Program Q) (c0 : Config ι Q) (actor : ℕ → ι) :
    ℕ → Config ι Q
  | 0 => c0
  | t + 1 => step O frame P (run O frame P c0 actor t) (actor t)

theorem run_valid [DecidableEq ι] [Fintype Q] {O : Set Node} {frame : ι → LocalOrientation}
    {P : Program Q} {c0 : Config ι Q} {actor : ℕ → ι} (h0 : Valid O c0.body) :
    ∀ t, Valid O (run O frame P c0 actor t).body
  | 0 => h0
  | t + 1 => moveBody_valid (run_valid h0 t) _ _

/-! ## (iv) Initial roles (#131) -/

/-- Uniform initial memory (anonymous election, coating: all idle). -/
def UniformIdle (idle : Q) (c : Config ι Q) : Prop := ∀ i, c.mem i = idle

/-- A body touches the object. -/
def AdjacentToObject (O : Set Node) (a : Amp) : Prop :=
  ∃ x ∈ a.occupied, ∃ y ∈ O, lattice.Adj x y

/-- Hull start ([Daymude2020Hull]): one leader adjacent to `O`, every other particle
idle. -/
def HullInitial (idle leader : Q) (O : Set Node) (c : Config ι Q) : Prop :=
  idle ≠ leader ∧ ∃ l, c.mem l = leader ∧ AdjacentToObject O (c.body l) ∧
    ∀ i, i ≠ l → c.mem i = idle

theorem HullInitial.unique_leader {idle leader : Q} {O : Set Node} {c : Config ι Q}
    (h : HullInitial idle leader O c) : ∃! l, c.mem l = leader := by
  obtain ⟨hne, l, hl, _, hidle⟩ := h
  refine ⟨l, hl, fun i hi => ?_⟩
  by_contra hil
  exact hne ((hidle i hil).symm.trans hi)

/-! ## Ruling (a): the tunnel-width reading -/

/-- The hexagonal norm in axial coordinates: the lattice distance from the origin. -/
def hexNorm (v : Node) : ℤ := max (max |v.1| |v.2|) |v.1 + v.2|

/-- The closed hexagon of radius `r` around `c`. -/
def InBall (c : Node) (r : ℤ) (y : Node) : Prop := hexNorm (y - c) ≤ r

/-- The radius of the test hexagon for width `w`: `r = ⌊w/2⌋`, so the hexagon is
`2r+1 ≥ w` nodes across. For odd `w` this is exactly `w`; for even `w` it is `w+1`, so
the reading is conservative: it also excludes passages exactly `w` wide (it never admits
an object the papers exclude). -/
def tunnelRadius (w : ℕ) : ℤ := ((w / 2 : ℕ) : ℤ)

/-- **No tunnel narrower than `w`**: every node off the object lies in a hexagon of
radius `tunnelRadius w` that avoids the object (the morphological opening of the
complement by hexagons). `O` is assumed simply connected separately, so the complement
is the exterior. -/
def NoNarrowTunnel (O : Set Node) (w : ℕ) : Prop :=
  ∀ x, x ∉ O → ∃ c, InBall c (tunnelRadius w) x ∧ ∀ y, InBall c (tunnelRadius w) y → y ∉ O

/-- The coating papers' width `2(⌈B/n⌉ + 1)`. -/
def coatingTunnelWidth (B n : ℕ) : ℕ := 2 * ((B + n - 1) / n + 1)

theorem coatingTunnelWidth_ge_four {B n : ℕ} (hB : 0 < B) (hn : 0 < n) :
    4 ≤ coatingTunnelWidth B n := by
  have : 1 ≤ (B + n - 1) / n := (Nat.le_div_iff_mul_le hn).2 (by omega)
  unfold coatingTunnelWidth; omega

theorem hexNorm_smul (m a b : ℤ) : hexNorm (m * a, m * b) = |m| * hexNorm (a, b) := by
  simp only [hexNorm, ← mul_add, abs_mul]
  rw [mul_max_of_nonneg _ _ (abs_nonneg m), mul_max_of_nonneg _ _ (abs_nonneg m)]

theorem hexNorm_pos {a b : ℤ} (h : (a, b) ≠ (0, 0)) : 0 < hexNorm (a, b) := by
  by_contra hle
  push Not at hle
  simp only [hexNorm, max_le_iff] at hle
  have ha : a = 0 := abs_nonpos_iff.mp hle.1.1
  have hb : b = 0 := abs_nonpos_iff.mp hle.1.2
  exact h (by rw [ha, hb])

/-- Sanity 1: a single object node passes for every width. -/
theorem noNarrowTunnel_singleton (o : Node) (w : ℕ) : NoNarrowTunnel {o} w := by
  intro x hx
  obtain ⟨p, q⟩ := o
  obtain ⟨a, b⟩ := x
  have hxo : (a - p, b - q) ≠ ((0 : ℤ), (0 : ℤ)) := by
    intro h
    simp only [Prod.mk.injEq, sub_eq_zero] at h
    exact hx (by rw [Set.mem_singleton_iff, h.1, h.2])
  have hN := hexNorm_pos hxo
  have hr : 0 ≤ tunnelRadius w := by unfold tunnelRadius; positivity
  set r := tunnelRadius w
  set N := hexNorm (a - p, b - q)
  set k : ℤ := r / N + 1
  have hk0 : 0 ≤ r / N := Int.ediv_nonneg hr hN.le
  refine ⟨(p + k * (a - p), q + k * (b - q)), ?_, ?_⟩
  · have he : ((a, b) - (p + k * (a - p), q + k * (b - q)) : Node) =
        ((1 - k) * (a - p), (1 - k) * (b - q)) := by
      simp only [Prod.mk_sub_mk, Prod.mk.injEq]; constructor <;> ring
    unfold InBall
    rw [he, hexNorm_smul]
    have hk : |1 - k| = r / N := by
      rw [abs_of_nonpos (by simp only [k]; omega)]; simp only [k]; ring
    rw [hk]
    exact Int.ediv_mul_le r hN.ne'
  · intro y hy hyo
    rw [Set.mem_singleton_iff] at hyo
    subst hyo
    unfold InBall at hy
    have he : ((p, q) - (p + k * (a - p), q + k * (b - q)) : Node) =
        ((-k) * (a - p), (-k) * (b - q)) := by
      simp only [Prod.mk_sub_mk, Prod.mk.injEq]; constructor <;> ring
    rw [he, hexNorm_smul, abs_neg, abs_of_pos (by simp only [k]; omega)] at hy
    have := Int.lt_ediv_add_one_mul_self r hN
    linarith

/-- The width-1 dead-end tunnel of the coating papers' Figure 2: a U of object nodes
around the exterior nodes `(-1,1), (0,1), (1,1)`. -/
def figureTwoTunnel : Set Node :=
  {(-1, 0), (0, 0), (1, 0), (-2, 1), (-2, 2), (-1, 2), (0, 2), (1, 2)}

/-- Sanity 2: the width-1 tunnel fails for every width `w ≥ 2` (the hull's "no width-1
tunnels", and every coating width `2(⌈B/n⌉+1)`). -/
theorem not_noNarrowTunnel_figureTwo (w : ℕ) (hw : 2 ≤ w) :
    ¬ NoNarrowTunnel figureTwoTunnel w := by
  intro h
  have hx : ((0 : ℤ), (1 : ℤ)) ∉ figureTwoTunnel := by simp [figureTwoTunnel]
  obtain ⟨⟨p, q⟩, hin, hfree⟩ := h _ hx
  have hr : 1 ≤ tunnelRadius w := by
    have : 1 ≤ w / 2 := by omega
    simp only [tunnelRadius]; exact_mod_cast this
  have m1 : ((0 : ℤ), (0 : ℤ)) ∈ figureTwoTunnel := by simp [figureTwoTunnel]
  have m2 : ((1 : ℤ), (0 : ℤ)) ∈ figureTwoTunnel := by simp [figureTwoTunnel]
  have m3 : ((0 : ℤ), (2 : ℤ)) ∈ figureTwoTunnel := by simp [figureTwoTunnel]
  have m4 : ((-1 : ℤ), (2 : ℤ)) ∈ figureTwoTunnel := by simp [figureTwoTunnel]
  have n1 := mt (hfree _) (not_not.mpr m1)
  have n2 := mt (hfree _) (not_not.mpr m2)
  have n3 := mt (hfree _) (not_not.mpr m3)
  have n4 := mt (hfree _) (not_not.mpr m4)
  set r := tunnelRadius w
  simp only [InBall, hexNorm, Prod.mk_sub_mk, max_le_iff, abs_le] at hin n1 n2 n3 n4
  omega

/-! ## Regression: the half-turn pair (#274 C3/F1) -/

/-- Two contracted particles at `(0,0)` and `(1,0)`. -/
def halfTurnBody : Fin 2 → Amp := ![⟨(0, 0), none⟩, ⟨(1, 0), none⟩]

/-- Frames a half-turn apart, same chirality. -/
def halfTurnFrame : Fin 2 → LocalOrientation := ![⟨0, false⟩, ⟨3, false⟩]

theorem halfTurn_exclusive : Exclusive halfTurnBody := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [halfTurnBody, Amp.occupied]

/-- Each particle of the half-turn pair reads the other's memory on its local head
port 0: the view is no longer blind to neighbour state (E1 fixed). -/
theorem halfTurn_views (O : Set Node) (mem : Fin 2 → Q) :
    view O halfTurnFrame ⟨halfTurnBody, mem⟩ 0 (false, 0) =
        some (.particle false false (mem 1)) ∧
      view O halfTurnFrame ⟨halfTurnBody, mem⟩ 1 (false, 0) =
        some (.particle false false (mem 0)) := by
  constructor
  · rw [view_reads_memory (c := ⟨halfTurnBody, mem⟩) halfTurn_exclusive (j := 1)
      (x := ((1 : ℤ), (0 : ℤ)))]
    · simp [halfTurnBody, Amp.occupied, isExpanded]
    · simp [target, origin, halfTurnBody, halfTurnFrame, LocalOrientation.toGlobal, dirVec]
    · simp [halfTurnBody, Amp.occupied]
  · rw [view_reads_memory (c := ⟨halfTurnBody, mem⟩) halfTurn_exclusive (j := 0)
      (x := ((0 : ℤ), (0 : ℤ)))]
    · simp [halfTurnBody, Amp.occupied, isExpanded]
    · simp [target, origin, halfTurnBody, halfTurnFrame, LocalOrientation.toGlobal, dirVec]
    · simp [halfTurnBody, Amp.occupied]

end MobilityMatters.Assemble.Matter.ObjectView
