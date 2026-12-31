module

public import MobilityMatters.Matter.CyclicPortObservation
public import MobilityMatters.Matter.EdgeFlagInvariant

@[expose] public section

/-!
# Local cyclic port relabeling after movement

The post-movement tail direction is computable from a particle's own view and
command. In this engine a solo expansion retains the old head, whereas a paired
handover puts the recipient's head at the transferred node. Consequently the
two expansion commands have opposite post-movement tail directions.

The theorems below connect this local calculation to actual enabled engine
steps. They implement the movement part of the 2014 cyclic-label contract
(Derakhshandeh et al., Section 2), with fixed particle-local frames. They do not
prescribe transport of old flags, source fairness, or a source algorithm.
-/

namespace MobilityMatters.Matter.EdgeFlags

open MobilityMatters.Matter.Ports
open MobilityMatters.Matter.CyclicPorts
open MobilityMatters.Matter.CyclicPortGeometry

/-- Predict the post-movement local shape using only the old local shape and
command. This is asserted to match the engine only for enabled participant turns. -/
def Command.postTail (command : Command) (tail : Option (ZMod 6)) : Option (ZMod 6) :=
  match command with
  | .stay => tail
  | .expand d => some d
  | .contract _ => none
  | .handoverExpand d => some (d + 3)
  | .handoverContract _ => none

/-- Opposite local directions give opposite geometric vectors for every fixed
rotation or reflection of the particle's frame. -/
theorem dirVec_opposite_local (o : LocalOrientation) (d : ZMod 6) :
    dirVec (o.toGlobal (d + 3)) = -dirVec (o.toGlobal d) := by
  have he : o.toGlobal (d + 3) = o.toGlobal d + 3 := by
    rcases o with ⟨rot, flip⟩
    cases flip
    · change rot + (d + 3) = rot + d + 3
      abel
    · change rot - (d + 3) = rot - d + 3
      have h3 : (-(3 : ZMod 6)) = 3 := by decide
      simp only [sub_eq_add_neg, neg_add_rev, h3]
      abel
  rw [he, dirVec_add_three]

/-- Actual local shape after an enabled isolated turn. No global geometry is
needed to calculate its cyclic output labels. -/
theorem solo_postTail {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (p : Program Q F) (frames : ι → LocalOrientation) (c : Configuration ι Q F)
    (i : ι) (hen : SoloEnabled p frames c i) :
    localTail ((step p frames c (.solo i)).shape i) (frames i) =
      (turn p frames c i).command.postTail (observe c frames i).tailDirection := by
  classical
  change localTail (soloShapes c.shape frames i
    (turn p frames c i).command.soloAction i) (frames i) = _
  simp only [soloShapes, ite_true]
  cases hcmd : (turn p frames c i).command with
  | stay => rfl
  | expand d =>
    have he : (c.shape i).contracted ∧
        ∀ j, (c.shape i).neighbour (frames i) d ∉ (c.shape j).occupied := by
      simpa [SoloEnabled, hcmd] using hen
    rw [Command.soloAction, moveFrom_expand_free c.shape (c.shape i) (frames i)
      d _ he.1 rfl he.2]
    exact localTail_eq_some _ _ d rfl
  | contract keepHead =>
    have he : (c.shape i).expanded := by simpa [SoloEnabled, hcmd] using hen
    obtain ⟨t, ht⟩ := he
    cases keepHead <;>
      simp only [Command.soloAction, moveFrom, ht, Command.postTail] <;>
      exact localTail_none_of_contracted _ _ rfl
  | handoverExpand d => simp [SoloEnabled, hcmd] at hen
  | handoverContract k => simp [SoloEnabled, hcmd] at hen

/-- In a matched handover the donor is contracted, for either keep choice. -/
theorem pair_donor_postTail {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (p : Program Q F) (frames : ι → LocalOrientation) (c : Configuration ι Q F)
    (d r : ι) (hen : PairEnabled p frames c d r) :
    localTail ((step p frames c (.pair d r)).shape d) (frames d) =
      (turn p frames c d).command.postTail (observe c frames d).tailDirection := by
  obtain ⟨k, direction, hd, _hr, hgeom, _htarget⟩ := hen
  rw [step_pair_shapes p frames c d r k hd,
    Handover.transfer_donor c.shape d r k hgeom.1, hd]
  exact localTail_none_of_contracted _ _ rfl

/-- The recipient's new tail points back to its old head. The reverse local
direction is determined before the paired turn, in its own frame only. -/
theorem pair_recipient_postTail {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (p : Program Q F) (frames : ι → LocalOrientation) (c : Configuration ι Q F)
    (d r : ι) (hen : PairEnabled p frames c d r) :
    localTail ((step p frames c (.pair d r)).shape r) (frames r) =
      (turn p frames c r).command.postTail (observe c frames r).tailDirection := by
  obtain ⟨k, direction, hd, hr, hgeom, htarget⟩ := hen
  rw [step_pair_shapes p frames c d r k hd,
    Handover.transfer_recipient c.shape d r k hgeom.1, hr]
  apply localTail_eq_some _ _ (direction + 3)
  change some (c.shape r).head =
    some (Handover.vacated (c.shape d) k + dirVec ((frames r).toGlobal (direction + 3)))
  rw [dirVec_opposite_local, ← htarget]
  simp [Amp.neighbour]

/-- Every local shape has a zero port pointing in local direction zero. -/
theorem localPort_zero (tail : Option (ZMod 6)) :
    ∃ s, localPort tail 0 = some s ∧ s.2 = 0 := by
  cases tail with
  | none => exact ⟨(false, 0), rfl, rfl⟩
  | some r => exact ⟨labelToSlot r 0, rfl, label_zero_direction r⟩

/-- Reselecting the cyclic zero incidence across a shape change preserves its
physical direction. It does not preserve its origin, target, or slot identity. -/
theorem zero_direction_preserved (o : LocalOrientation)
    (before after : Option (ZMod 6)) (s t : Slot)
    (hs : localPort before 0 = some s) (ht : localPort after 0 = some t) :
    o.toGlobal s.2 = o.toGlobal t.2 := by
  obtain ⟨u, hu, hd⟩ := localPort_zero before
  obtain ⟨v, hv, he⟩ := localPort_zero after
  have hus : u = s := Option.some.inj (hu.symm.trans hs)
  have hvt : v = t := Option.some.inj (hv.symm.trans ht)
  rw [← hus, ← hvt, hd, he]

end MobilityMatters.Matter.EdgeFlags
