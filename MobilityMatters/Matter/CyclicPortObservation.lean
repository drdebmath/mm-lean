module

public import MobilityMatters.Matter.CyclicPortGeometry
public import MobilityMatters.Matter.EdgeFlagEngine

@[expose] public section

/-!
# Numeric cyclic labels as actual anonymous observations

The local numeric interface is a view adapter: it indexes the existing
incoming/outgoing observations and does not add global geometry to a program's
view.
-/

namespace MobilityMatters.Matter.EdgeFlags

open MobilityMatters.Matter
open MobilityMatters.Matter.Ports
open MobilityMatters.Matter.CyclicPorts
open MobilityMatters.Matter.CyclicPortGeometry
open MobilityMatters.Matter.PortCommunication

variable {F : Type*}

/-- Map one of ten cyclic labels to its physical boundary incidence. -/
def localPort (tail : Option (ZMod 6)) (i : Fin 10) : Option Slot :=
  match tail with
  | some r => some (labelToSlot r i)
  | none => if i.val < 6 then some (false, (i.val : ZMod 6)) else none

/-- Incoming flag at a cyclic local label, read from the ordinary anonymous view. -/
def labeledIncoming (v : View F) (i : Fin 10) : Option F :=
  (localPort v.tailDirection i).bind v.incoming

/-- Own outgoing flag at a cyclic local label, read from the ordinary anonymous view. -/
def labeledOutgoing (v : View F) (i : Fin 10) : Option F :=
  (localPort v.tailDirection i).bind v.outgoing

theorem actual_expanded_tailDirection {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (c : Configuration ι Q F) (frames : ι → LocalOrientation) (reader : ι)
    (h : Node) (r : ZMod 6)
    (hshape : c.shape reader = framedShape h (frames reader) r) :
    (observe c frames reader).tailDirection = some r := by
  change localTail (c.shape reader) (frames reader) = some r
  rw [hshape]
  exact localTail_eq_some _ _ r rfl

theorem labeledIncoming_actual_expanded {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (c : Configuration ι Q F) (frames : ι → LocalOrientation) (reader : ι)
    (h : Node) (r : ZMod 6) (i : Fin 10)
    (hshape : c.shape reader = framedShape h (frames reader) r) :
    labeledIncoming (observe c frames reader) i =
      PortCommunication.incoming (c.particles frames) c.flags reader (labelToSlot r i) := by
  have hd := actual_expanded_tailDirection c frames reader h r hshape
  unfold labeledIncoming
  rw [hd]
  rfl

theorem labeledOutgoing_actual_expanded {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (c : Configuration ι Q F) (frames : ι → LocalOrientation) (reader : ι)
    (h : Node) (r : ZMod 6) (i : Fin 10)
    (hshape : c.shape reader = framedShape h (frames reader) r) :
    labeledOutgoing (observe c frames reader) i =
      some (c.flags reader (labelToSlot r i)) := by
  classical
  have hd := actual_expanded_tailDirection c frames reader h r hshape
  have hv := CyclicPortGeometry.labelToSlot_valid h (frames reader) r i
  have hv' : Valid (c.shape reader) (frames reader) (labelToSlot r i) := by
    rw [hshape]
    exact hv
  unfold labeledOutgoing
  rw [hd]
  simp only [localPort, Option.bind_some]
  change (if Valid (c.shape reader) (frames reader) (labelToSlot r i)
      then some (c.flags reader (labelToSlot r i)) else none) = _
  rw [if_pos hv']

theorem labeledIncoming_contracted_outside_six {ι Q F : Type*} [Fintype ι]
    [DecidableEq ι] (c : Configuration ι Q F) (frames : ι → LocalOrientation)
    (reader : ι) (hc : (c.shape reader).contracted) (i : Fin 10) (hi : 6 ≤ i.val) :
    labeledIncoming (observe c frames reader) i = none := by
  have hd : (observe c frames reader).tailDirection = none := by
    change localTail (c.shape reader) (frames reader) = none
    exact localTail_none_of_contracted _ _ hc
  simp [labeledIncoming, localPort, hd, Nat.not_lt.mpr hi]

theorem labeledOutgoing_contracted_outside_six {ι Q F : Type*} [Fintype ι]
    [DecidableEq ι] (c : Configuration ι Q F) (frames : ι → LocalOrientation)
    (reader : ι) (hc : (c.shape reader).contracted) (i : Fin 10) (hi : 6 ≤ i.val) :
    labeledOutgoing (observe c frames reader) i = none := by
  have hd : (observe c frames reader).tailDirection = none := by
    change localTail (c.shape reader) (frames reader) = none
    exact localTail_none_of_contracted _ _ hc
  simp [labeledOutgoing, localPort, hd, Nat.not_lt.mpr hi]

/-- Equal anonymous views give equal values at every cyclic label. -/
theorem labeled_extensional (v w : View F) (hv : v = w) (i : Fin 10) :
    labeledIncoming v i = labeledIncoming w i ∧
    labeledOutgoing v i = labeledOutgoing w i := by
  cases hv
  exact ⟨rfl, rfl⟩

end MobilityMatters.Matter.EdgeFlags
