module

public import MobilityMatters.Matter.PortCommunication
public import MobilityMatters.Matter.Handover

@[expose] public section

/-!
# Atomic actions with directional boundary flags and paired handover

This engine implements deterministic local turns using the 2014 endpoint-owned
flag abstraction. A particle sees local port slots, flags and its own shape;
indices and global coordinates are confined to the engine. A paired action
computes both participants' turns from the current configuration, then updates
both shapes, private states and owned flags atomically. Orientations are fixed
parameters of an execution.

Geometric slots still require the source cyclic-label adapter. This is a legal
transition engine, not a proof of a source algorithm or its fairness/time bounds;
2015 shared cells and canonical message protocols are separate interfaces.
-/

namespace MobilityMatters.Matter.EdgeFlags

open MobilityMatters.Matter.Ports
open MobilityMatters.Matter.PortCommunication

/-- Local movement commands. Handover requests can execute only as a matched pair. -/
inductive Command where
  | stay
  | expand (direction : ZMod 6)
  | contract (keepHead : Bool)
  | handoverExpand (direction : ZMod 6)
  | handoverContract (keepHead : Bool)
  deriving DecidableEq

/-- The local shape and visible flag arrays; no index or global node is exposed. -/
structure View (F : Type*) where
  tailDirection : Option (ZMod 6)
  incoming : AnonymousView F
  outgoing : AnonymousView F

/-- A local turn sets only its own private state and outgoing flag array. Flags
are indexed in the post-movement geometric slot convention. Invalid slots are
masked in observations; the cyclic source-label adapter remains separate. -/
structure Turn (Q F : Type*) where
  command : Command
  nextState : Q
  flags : Slot → F

/-- One finite, uniform local deterministic program. -/
structure Program (Q F : Type*) where
  finiteState : Finite Q
  finiteFlags : Finite F
  initState : Q
  initFlag : F
  compute : Q → View F → Turn Q F

/-- Global storage is engine-private. Programs receive only `View`. -/
structure Configuration (ι Q F : Type*) where
  shape : ι → Amp
  state : ι → Q
  flags : FlagStore ι F

/-- Frames are fixed particle-local parameters, separate from private state. -/
def Configuration.particles {ι Q F : Type*} (c : Configuration ι Q F)
    (frames : ι → LocalOrientation) : ι → Particle :=
  fun i => ⟨c.shape i, frames i⟩

/-- Encode the tail's local direction when present. On well-formed shapes the
six directions and local orientation determine it uniquely. -/
noncomputable def localTail (a : Amp) (o : LocalOrientation) : Option (ZMod 6) :=
  open Classical in
  if h : ∃ d, a.tail = some (a.head + dirVec (o.toGlobal d)) then
    some (Classical.choose h)
  else none

@[simp] theorem localTail_none_of_contracted (a : Amp) (o : LocalOrientation)
    (ha : a.contracted) : localTail a o = none := by
  apply dif_neg
  rintro ⟨d, hd⟩
  have hnone : a.tail = none := ha
  rw [hnone] at hd
  cases hd

/-- The local direction is determined by the actual head-tail edge. -/
theorem localTail_eq_some (a : Amp) (o : LocalOrientation) (d : ZMod 6)
    (hd : a.tail = some (a.head + dirVec (o.toGlobal d))) :
    localTail a o = some d := by
  have hex : ∃ e, a.tail = some (a.head + dirVec (o.toGlobal e)) := ⟨d, hd⟩
  unfold localTail
  rw [dif_pos hex]
  congr 1
  have hc := Classical.choose_spec hex
  exact (neighbour_eq_iff a.head o (Classical.choose hex) d).mp
    (Option.some.inj (hc.symm.trans hd))

/-- The actual anonymous observation used by `Program.compute`. -/
noncomputable def observe {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (c : Configuration ι Q F) (frames : ι → LocalOrientation) (i : ι) : View F :=
  open Classical in
  { tailDirection := localTail (c.shape i) (frames i)
    incoming := incoming (c.particles frames) c.flags i
    outgoing := fun s => if Valid (c.shape i) (frames i) s then some (c.flags i s) else none }

noncomputable def turn {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (p : Program Q F) (frames : ι → LocalOrientation) (c : Configuration ι Q F)
    (i : ι) : Turn Q F := p.compute (c.state i) (observe c frames i)

/-- Handover requests are not ordinary solo movements. -/
def Command.soloAction : Command → AmpAction
  | .stay => .stay
  | .expand d => .expand d
  | .contract true => .contractHead
  | .contract false => .contractTail
  | .handoverExpand _ => .stay
  | .handoverContract _ => .stay

/-- Enabled solo commands are the source isolated turns. A failed expansion or
unmatched handover cannot silently update flags or private state as a solo turn. -/
def SoloEnabled {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (p : Program Q F) (frames : ι → LocalOrientation) (c : Configuration ι Q F)
    (i : ι) : Prop :=
  match (turn p frames c i).command with
  | .stay => True
  | .expand d => (c.shape i).contracted ∧
      ∀ j, (c.shape i).neighbour (frames i) d ∉ (c.shape j).occupied
  | .contract _ => (c.shape i).expanded
  | .handoverExpand _ => False
  | .handoverContract _ => False

/-- Both local turns must agree on the node transferred by a paired action. -/
def PairEnabled {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (p : Program Q F) (frames : ι → LocalOrientation) (c : Configuration ι Q F)
    (donor recipient : ι) : Prop :=
  ∃ keepHead direction,
    (turn p frames c donor).command = .handoverContract keepHead ∧
    (turn p frames c recipient).command = .handoverExpand direction ∧
    Handover.Enabled c.shape donor recipient keepHead ∧
    (c.shape recipient).neighbour (frames recipient) direction =
      Handover.vacated (c.shape donor) keepHead

inductive Event (ι : Type*) where
  | solo (actor : ι)
  | pair (donor recipient : ι)
  | idle

/-- Idle stuttering represents a maximal quiescent configuration, so a deadlock
cannot disappear solely because no infinite stream of enabled moves exists. -/
def EventEnabled {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (p : Program Q F) (frames : ι → LocalOrientation) (c : Configuration ι Q F) :
    Event ι → Prop
  | .solo i => SoloEnabled p frames c i
  | .pair d r => PairEnabled p frames c d r
  | .idle => (¬ ∃ i, SoloEnabled p frames c i) ∧
      ¬ ∃ d r, PairEnabled p frames c d r

/-- Every configuration has a legal next event, including quiescent stuttering. -/
theorem enabled_event_exists {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (p : Program Q F) (frames : ι → LocalOrientation) (c : Configuration ι Q F) :
    ∃ event, EventEnabled p frames c event := by
  classical
  by_cases hs : ∃ i, SoloEnabled p frames c i
  · obtain ⟨i, hi⟩ := hs
    exact ⟨.solo i, hi⟩
  · by_cases hp : ∃ d r, PairEnabled p frames c d r
    · obtain ⟨d, r, hpair⟩ := hp
      exact ⟨.pair d r, hpair⟩
    · exact ⟨.idle, hs, hp⟩

/-- The geometric update of one isolated turn. -/
noncomputable def soloShapes {ι : Type*} [DecidableEq ι]
    (c : ι → Amp) (frames : ι → LocalOrientation) (i : ι) (a : AmpAction) : ι → Amp :=
  fun j => if j = i then moveFrom c (c i) (frames i) a else c j

/-- The donor's request determines the retained endpoint. Legality separately
requires it to be a handover contraction request. -/
def keepChoice : Command → Bool
  | .handoverContract k => k
  | _ => true

/-- Execute the selected atomic event. Only events satisfying `EventEnabled`
are legal steps of `Execution`. Both pair participants compute before either is
updated, and all nonparticipants retain their private state and owned flags. -/
noncomputable def step {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (p : Program Q F) (frames : ι → LocalOrientation) (c : Configuration ι Q F) :
    Event ι → Configuration ι Q F
  | .idle => c
  | .solo i =>
    let out := turn p frames c i
    { shape := soloShapes c.shape frames i out.command.soloAction
      state := Function.update c.state i out.nextState
      flags := writeOwn c.flags i (fun s => some (out.flags s)) }
  | .pair d r =>
    let first := turn p frames c d
    let second := turn p frames c r
    { shape := Handover.transfer c.shape d r (keepChoice first.command)
      state := Function.update (Function.update c.state d first.nextState) r second.nextState
      flags := writeOwn (writeOwn c.flags d (fun s => some (first.flags s))) r
        (fun s => some (second.flags s)) }

/-- Uniform private/flag initialization; shapes belong to the instance. -/
def initial {ι Q F : Type*} (p : Program Q F) (shapes : ι → Amp) : Configuration ι Q F :=
  ⟨shapes, fun _ => p.initState, fun _ _ => p.initFlag⟩

/-- Legal transition traces with persistent frames. Fairness, source port-number
adapters, task/costs and source model assembly are separate required bridges. -/
structure Execution {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (p : Program Q F) (frames : ι → LocalOrientation) where
  conf : ℕ → Configuration ι Q F
  event : ℕ → Event ι
  enabled : ∀ t, EventEnabled p frames (conf t) (event t)
  next : ∀ t, conf (t + 1) = step p frames (conf t) (event t)

/-- Choose a legal event without claiming any source-specific fairness policy. -/
noncomputable def nextEvent {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (p : Program Q F) (frames : ι → LocalOrientation) (c : Configuration ι Q F) : Event ι :=
  Classical.choose (enabled_event_exists p frames c)

noncomputable def trace {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (p : Program Q F) (frames : ι → LocalOrientation) (c : Configuration ι Q F) :
    ℕ → Configuration ι Q F
  | 0 => c
  | t + 1 => step p frames (trace p frames c t) (nextEvent p frames (trace p frames c t))

/-- The legal execution class is inhabited for every initialized configuration.
Source fairness is a separate contract; this construction does not assert it. -/
noncomputable def executionFrom {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (p : Program Q F) (frames : ι → LocalOrientation) (c : Configuration ι Q F) :
    Execution p frames where
  conf := trace p frames c
  event := fun t => nextEvent p frames (trace p frames c t)
  enabled := fun t => Classical.choose_spec (enabled_event_exists p frames (trace p frames c t))
  next := fun _ => rfl

@[simp] theorem executionFrom_initial {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (p : Program Q F) (frames : ι → LocalOrientation) (c : Configuration ι Q F) :
    (executionFrom p frames c).conf 0 = c := rfl

@[simp] theorem step_idle {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (p : Program Q F) (frames : ι → LocalOrientation) (c : Configuration ι Q F) :
    step p frames c .idle = c := rfl

/-- A legal pair performs the actual coupled geometry update. -/
theorem step_pair_shapes {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (p : Program Q F) (frames : ι → LocalOrientation) (c : Configuration ι Q F)
    (d r : ι) (k : Bool)
    (hd : (turn p frames c d).command = .handoverContract k) :
    (step p frames c (.pair d r)).shape = Handover.transfer c.shape d r k := by
  simp [step, keepChoice, hd]

end MobilityMatters.Matter.EdgeFlags
