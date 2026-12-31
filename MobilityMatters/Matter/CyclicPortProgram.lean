module

public import MobilityMatters.Matter.CyclicPortMovement

@[expose] public section

/-!
# Compiling anonymous cyclic-port programs into the flag engine

A numeric program sees only its local tail direction and the incoming/outgoing
flag arrays indexed by cyclic labels. It returns an explicit full array of flags
for its post-movement labels. The compiler uses the proved local `postTail`
calculation; it does not inspect positions, particle identifiers, neighbours'
frames, or the other participant's turn. It preserves the private-state and flag
alphabets exactly.

The endpoint `compiled_participant_output` proves that after any enabled solo or
paired event every existing output label observes exactly the requested flag.
`compiled_participant_absent` handles labels absent after contraction. This is a
shared runtime adapter for the 2014 endpoint-owned flag interface, not a proof of
any survey algorithm. Old-flag lifecycle, fairness, costs, and source-specific
capabilities remain separate obligations.
-/

namespace MobilityMatters.Matter.EdgeFlags

open MobilityMatters.Matter.Ports
open MobilityMatters.Matter.CyclicPorts
open MobilityMatters.Matter.CyclicPortGeometry
open MobilityMatters.Matter.PortCommunication

/-- Present cyclic labels identify distinct physical incidences. -/
theorem localPort_injective (tail : Option (ZMod 6)) (i j : Fin 10) (s : Slot)
    (hi : localPort tail i = some s) (hj : localPort tail j = some s) : i = j := by
  cases tail with
  | some r =>
    exact CyclicPorts.labelToSlot_injective r (Option.some.inj (hi.trans hj.symm))
  | none =>
    have hil : i.val < 6 := by
      by_contra h
      simp [localPort, h] at hi
    have hjl : j.val < 6 := by
      by_contra h
      simp [localPort, h] at hj
    have he : (i.val : ZMod 6) = (j.val : ZMod 6) := by
      have hp : (false, (i.val : ZMod 6)) = (false, (j.val : ZMod 6)) := by
        simpa only [localPort, ite_eq_left hil, ite_eq_left hjl, Option.some.injEq]
          using hi.trans hj.symm
      exact congrArg Prod.snd hp
    apply Fin.ext
    have hv := congrArg ZMod.val he
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hil, Nat.mod_eq_of_lt hjl] using hv

/-- Every present numeric port in an actual well-formed shape is a boundary port. -/
theorem localPort_valid (a : Amp) (o : LocalOrientation) (hwf : a.WellFormed)
    (i : Fin 10) (s : Slot) (hi : localPort (localTail a o) i = some s) :
    Valid a o s := by
  cases ht : a.tail with
  | none =>
    have hd := localTail_none_of_contracted a o ht
    rw [hd] at hi
    have hil : i.val < 6 := by
      by_contra h
      simp [localPort, h] at hi
    have hs : (false, (i.val : ZMod 6)) = s := by
      simpa only [localPort, ite_eq_left hil, Option.some.injEq] using hi
    rw [← hs]
    simp [Valid, origin, Amp.occupied, ht, dirVec_ne_zero]
  | some t =>
    obtain ⟨r, hr⟩ := expanded_eq_framedShape a o hwf ⟨t, ht⟩
    have hd : localTail a o = some r := by
      rw [hr]
      exact localTail_eq_some _ _ r rfl
    rw [hd] at hi
    have hs : labelToSlot r i = s := Option.some.inj hi
    rw [hr, ← hs]
    exact CyclicPortGeometry.labelToSlot_valid _ _ r i

/-- The same outgoing-observation equation for both contracted and expanded shapes. -/
theorem labeledOutgoing_at_port {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (c : Configuration ι Q F) (frames : ι → LocalOrientation) (actor : ι)
    (hwf : (c.shape actor).WellFormed) (i : Fin 10) (s : Slot)
    (hi : localPort (localTail (c.shape actor) (frames actor)) i = some s) :
    labeledOutgoing (observe c frames actor) i = some (c.flags actor s) := by
  classical
  have hv := localPort_valid _ _ hwf i s hi
  unfold labeledOutgoing
  change (localPort (localTail (c.shape actor) (frames actor)) i).bind _ = _
  rw [hi]
  change (if Valid (c.shape actor) (frames actor) s
    then some (c.flags actor s) else none) = _
  rw [ite_eq_left hv]

/-- Only the numeric anonymous observations reach a cyclic program. -/
structure CyclicView (F : Type*) where
  tailDirection : Option (ZMod 6)
  incoming : Fin 10 → Option F
  outgoing : Fin 10 → Option F

def numericView {F : Type*} (v : View F) : CyclicView F :=
  ⟨v.tailDirection, labeledIncoming v, labeledOutgoing v⟩

/-- Flags are explicitly indexed by the post-movement cyclic labels. Expansion
directions name the contracted particle's six local directions; contraction
selects the retained endpoint. -/
structure CyclicTurn (Q F : Type*) where
  command : Command
  nextState : Q
  flags : Fin 10 → F

structure CyclicProgram (Q F : Type*) where
  finiteState : Finite Q
  finiteFlags : Finite F
  initState : Q
  initFlag : F
  compute : Q → CyclicView F → CyclicTurn Q F

/-- Decode the complete new flag array. Values on invalid geometric slots are
arbitrary and masked by the actual observation; this is not old-flag transport. -/
noncomputable def numericFlags {F : Type*} (tail : Option (ZMod 6))
    (flags : Fin 10 → F) (fallback : F) (s : Slot) : F :=
  if h : ∃ i, localPort tail i = some s then flags (Classical.choose h) else fallback

theorem numericFlags_at_port {F : Type*} (tail : Option (ZMod 6))
    (flags : Fin 10 → F) (fallback : F) (i : Fin 10) (s : Slot)
    (hi : localPort tail i = some s) : numericFlags tail flags fallback s = flags i := by
  classical
  have hex : ∃ j, localPort tail j = some s := ⟨i, hi⟩
  unfold numericFlags
  rw [dite_eq_left hex]
  congr 1
  exact localPort_injective tail _ i s (Classical.choose_spec hex) hi

/-- The compiler adds no state or flag values, and its computation uses only the
numeric view and the locally predicted post-movement shape. -/
noncomputable def CyclicProgram.compile {Q F : Type*} (p : CyclicProgram Q F) : Program Q F where
  finiteState := p.finiteState
  finiteFlags := p.finiteFlags
  initState := p.initState
  initFlag := p.initFlag
  compute := fun q v =>
    let out := p.compute q (numericView v)
    ⟨out.command, out.nextState,
      numericFlags (out.command.postTail v.tailDirection) out.flags p.initFlag⟩

@[simp] theorem compile_command {Q F : Type*} (p : CyclicProgram Q F) (q : Q) (v : View F) :
    (p.compile.compute q v).command = (p.compute q (numericView v)).command := rfl

@[simp] theorem compile_nextState {Q F : Type*} (p : CyclicProgram Q F) (q : Q) (v : View F) :
    (p.compile.compute q v).nextState = (p.compute q (numericView v)).nextState := rfl

/-- The locally executing particles of an event, without exposing these indices
to their programs. -/
def Event.Participates {ι : Type*} (event : Event ι) (actor : ι) : Prop :=
  match event with
  | .solo i => actor = i
  | .pair d r => actor = d ∨ actor = r
  | .idle => False

theorem participant_postTail {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (p : Program Q F) (frames : ι → LocalOrientation) (c : Configuration ι Q F)
    (event : Event ι) (hen : EventEnabled p frames c event)
    (actor : ι) (ha : event.Participates actor) :
    localTail ((step p frames c event).shape actor) (frames actor) =
      (turn p frames c actor).command.postTail (observe c frames actor).tailDirection := by
  cases event with
  | idle => exact ha.elim
  | solo i =>
    have he : actor = i := ha
    subst actor
    exact solo_postTail p frames c i hen
  | pair d r =>
    rcases ha with ha | ha
    · subst actor
      exact pair_donor_postTail p frames c d r hen
    · subst actor
      exact pair_recipient_postTail p frames c d r hen

theorem participant_flags {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (p : Program Q F) (frames : ι → LocalOrientation) (c : Configuration ι Q F)
    (event : Event ι) (hen : EventEnabled p frames c event)
    (actor : ι) (ha : event.Participates actor) (s : Slot) :
    (step p frames c event).flags actor s = (turn p frames c actor).flags s := by
  cases event with
  | idle => exact ha.elim
  | solo i =>
    have he : actor = i := ha
    subst actor
    simp [step, writeOwn]
  | pair d r =>
    obtain ⟨k, direction, _hd, _hr, hgeom, _htarget⟩ := hen
    rcases ha with ha | ha
    · subst actor
      simp [step, writeOwn, hgeom.1]
    · subst actor
      simp [step, writeOwn]

/-- A participant's actual private-state update is its computed next state. -/
theorem participant_state {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (p : Program Q F) (frames : ι → LocalOrientation) (c : Configuration ι Q F)
    (event : Event ι) (hen : EventEnabled p frames c event)
    (actor : ι) (ha : event.Participates actor) :
    (step p frames c event).state actor = (turn p frames c actor).nextState := by
  cases event with
  | idle => exact ha.elim
  | solo i =>
    have he : actor = i := ha
    subst actor
    simp [step]
  | pair d r =>
    obtain ⟨k, direction, _hd, _hr, hgeom, _htarget⟩ := hen
    rcases ha with ha | ha
    · subst actor
      simp [step, hgeom.1]
    · subst actor
      simp [step]

/-- Complete movement/output endpoint: all existing post-movement labels read
the numeric program's requested flag, after every enabled solo or paired event. -/
theorem compiled_participant_output {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (p : CyclicProgram Q F) (frames : ι → LocalOrientation) (c : Configuration ι Q F)
    (event : Event ι) (hen : EventEnabled p.compile frames c event)
    (hc : c.PhysicallyValid) (actor : ι) (ha : event.Participates actor)
    (i : Fin 10) (s : Slot)
    (hi : localPort (localTail ((step p.compile frames c event).shape actor)
      (frames actor)) i = some s) :
    labeledOutgoing (observe (step p.compile frames c event) frames actor) i =
      some ((p.compute (c.state actor) (numericView (observe c frames actor))).flags i) := by
  have hwf := (step_physicallyValid p.compile frames c event hen hc).1 actor
  rw [labeledOutgoing_at_port _ frames actor hwf i s hi,
    participant_flags p.compile frames c event hen actor ha s]
  rw [participant_postTail p.compile frames c event hen actor ha] at hi
  change some (numericFlags _ _ _ s) = _
  apply congrArg some
  exact numericFlags_at_port _ _ _ i s (by
    simpa only [turn, CyclicProgram.compile] using hi)

/-- Nonexistent post-movement labels remain absent, irrespective of the value
the program returned at that numeric index. -/
theorem compiled_participant_absent {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (p : CyclicProgram Q F) (frames : ι → LocalOrientation) (c : Configuration ι Q F)
    (event : Event ι) (hen : EventEnabled p.compile frames c event)
    (actor : ι) (ha : event.Participates actor) (i : Fin 10)
    (hi : localPort ((p.compute (c.state actor)
      (numericView (observe c frames actor))).command.postTail
        (observe c frames actor).tailDirection) i = none) :
    labeledOutgoing (observe (step p.compile frames c event) frames actor) i = none := by
  have ht := participant_postTail p.compile frames c event hen actor ha
  unfold labeledOutgoing
  change (localPort (localTail ((step p.compile frames c event).shape actor)
    (frames actor)) i).bind _ = none
  rw [ht]
  change (localPort ((p.compute (c.state actor)
    (numericView (observe c frames actor))).command.postTail
      (observe c frames actor).tailDirection) i).bind _ = none
  rw [hi]
  rfl

/-- Every post-movement numeric label is accounted for, including absent labels.
There is no supplied port-validity or output-correctness hypothesis. -/
theorem compiled_participant_observation {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (p : CyclicProgram Q F) (frames : ι → LocalOrientation) (c : Configuration ι Q F)
    (event : Event ι) (hen : EventEnabled p.compile frames c event)
    (hc : c.PhysicallyValid) (actor : ι) (ha : event.Participates actor)
    (i : Fin 10) :
    let out := p.compute (c.state actor) (numericView (observe c frames actor))
    labeledOutgoing (observe (step p.compile frames c event) frames actor) i =
      (localPort (out.command.postTail (observe c frames actor).tailDirection) i).map
        (fun _ => out.flags i) := by
  dsimp only
  cases hi : localPort ((p.compute (c.state actor)
    (numericView (observe c frames actor))).command.postTail
      (observe c frames actor).tailDirection) i with
  | none =>
    exact compiled_participant_absent p frames c event hen actor ha i hi
  | some s =>
    apply compiled_participant_output p frames c event hen hc actor ha i s
    rw [participant_postTail p.compile frames c event hen actor ha]
    exact hi

/-- The output contract holds at every event of every legal compiled execution
from physically valid initial shapes. No extra trace-correctness premise is used. -/
theorem Execution.compiled_outputs {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    {p : CyclicProgram Q F} {frames : ι → LocalOrientation} (e : Execution p.compile frames)
    (h0 : (e.conf 0).PhysicallyValid) (t : ℕ) (actor : ι)
    (ha : (e.event t).Participates actor) (i : Fin 10) :
    let out := p.compute ((e.conf t).state actor) (numericView (observe (e.conf t) frames actor))
    labeledOutgoing (observe (e.conf (t + 1)) frames actor) i =
      (localPort (out.command.postTail (observe (e.conf t) frames actor).tailDirection) i).map
        (fun _ => out.flags i) := by
  rw [e.next t]
  exact compiled_participant_observation p frames (e.conf t) (e.event t) (e.enabled t)
    (e.physicallyValid h0 t) actor ha i

/-- A facing neighbour reads the writer's new numeric output at its own numeric
label after movement, including a paired handover. The geometric facing witness
is engine-private proof data; it is not an input to either program. -/
theorem compiled_neighbour_read {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (p : CyclicProgram Q F) (frames : ι → LocalOrientation) (c : Configuration ι Q F)
    (event : Event ι) (hen : EventEnabled p.compile frames c event)
    (hc : c.PhysicallyValid) (reader writer : ι) (hne : writer ≠ reader)
    (hw : event.Participates writer) (i j : Fin 10) (s u : Slot)
    (hread : localPort (localTail ((step p.compile frames c event).shape reader)
      (frames reader)) i = some s)
    (hwrite : localPort (localTail ((step p.compile frames c event).shape writer)
      (frames writer)) j = some u)
    (hf : Faces ((step p.compile frames c event).particles frames reader)
      ((step p.compile frames c event).particles frames writer) s u) :
    labeledIncoming (observe (step p.compile frames c event) frames reader) i =
      some ((p.compute (c.state writer) (numericView (observe c frames writer))).flags j) := by
  have hv := step_physicallyValid p.compile frames c event hen hc
  unfold labeledIncoming
  change (localPort (localTail ((step p.compile frames c event).shape reader)
    (frames reader)) i).bind _ = _
  rw [hread]
  change incoming _ _ reader s = _
  rw [incoming_eq_some _ _ hv.2 hv.1 reader writer s u hne hf,
    participant_flags p.compile frames c event hen writer hw u]
  rw [participant_postTail p.compile frames c event hen writer hw] at hwrite
  change some (numericFlags _ _ _ u) = _
  apply congrArg some
  exact numericFlags_at_port _ _ _ j u (by
    simpa only [turn, CyclicProgram.compile] using hwrite)

end MobilityMatters.Matter.EdgeFlags
