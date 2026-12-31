module

public import MobilityMatters.Matter.EdgeFlagEngine

@[expose] public section

/-!
# Physical invariants of the edge-flag engine

These invariants follow from the engine's actual geometric updates. They concern
well-formed shapes and exclusion; they do not assert correctness, fairness, or
connectivity preservation for arbitrary solo programs. A paired handover preserves
the occupied node set exactly and consequently preserves its connectivity.
-/

namespace MobilityMatters.Matter.EdgeFlags

/-- Every particle occupies one node or two adjacent nodes, and distinct particles
occupy disjoint sets of nodes. Private states and flags do not enter this invariant. -/
def Configuration.PhysicallyValid {ι Q F : Type*} (c : Configuration ι Q F) : Prop :=
  (∀ i, (c.shape i).WellFormed) ∧ Exclusive c.shape

/-- An isolated geometric update preserves well-formed shapes. This holds even
without `SoloEnabled`, because `moveFrom` checks expansion preconditions itself. -/
theorem soloShapes_wellFormed {ι : Type*} [DecidableEq ι]
    (c : ι → Amp) (frames : ι → LocalOrientation) (i : ι) (a : AmpAction)
    (hwf : ∀ j, (c j).WellFormed) :
    ∀ j, (soloShapes c frames i a j).WellFormed := by
  intro j
  by_cases hji : j = i
  · subst j
    simp only [soloShapes, if_pos rfl]
    exact moveFrom_wellFormed c (c i) (frames i) a (hwf i)
  · simpa only [soloShapes, if_neg hji] using hwf j

/-- A proof adapter: all particles run the same constant action; only the selected
particle is activated in the corresponding singleton round. -/
def constantAction (ι : Type*) (a : AmpAction) :
    MobilityMatters.Common.Algorithm (amoebaSystem ι) Unit where
  init := ()
  initLight := ()
  compute := fun _ _ => ((), (), a)

def shapeConfiguration {ι : Type*} (c : ι → Amp) :
    MobilityMatters.Common.Configuration (amoebaSystem ι) Unit :=
  fun j => ((c j, ()), ())

/-- The adapter uses the actual common round update, including `moveFrom`'s
occupied-node tests; its selected positions are exactly `soloShapes`. -/
private theorem singletonStep_shapes {ι : Type*} [DecidableEq ι]
    (c : ι → Amp) (frames : ι → LocalOrientation) (i : ι) (a : AmpAction) :
    (fun j => (MobilityMatters.Common.step (amoebaSystem ι) (constantAction ι a)
      ({i} : Set ι) frames (shapeConfiguration c) j).1.1) =
        soloShapes c frames i a := by
  funext j
  by_cases hji : j = i <;>
    simp [MobilityMatters.Common.step, constantAction, shapeConfiguration,
      amoebaSystem, soloShapes, hji]

/-- A solo update preserves exclusion by the existing singleton-round theorem. -/
theorem soloShapes_exclusive {ι : Type*} [DecidableEq ι]
    (c : ι → Amp) (frames : ι → LocalOrientation) (i : ι) (a : AmpAction)
    (hex : Exclusive c) : Exclusive (soloShapes c frames i a) := by
  have h := step_preserves_exclusive (constantAction ι a) (a := i) frames
    (shapeConfiguration c) hex
  rw [singletonStep_shapes c frames i a] at h
  exact h

/-- Every legal event preserves well-formed shapes and exclusion. The proof uses
the solo update, the matched handover update, and idle stuttering separately. -/
theorem step_physicallyValid {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (p : Program Q F) (frames : ι → LocalOrientation) (c : Configuration ι Q F)
    (event : Event ι) (hen : EventEnabled p frames c event)
    (hc : c.PhysicallyValid) : (step p frames c event).PhysicallyValid := by
  rcases hc with ⟨hwf, hex⟩
  cases event with
  | solo i =>
      change (∀ j, (soloShapes c.shape frames i
        (turn p frames c i).command.soloAction j).WellFormed) ∧
          Exclusive (soloShapes c.shape frames i (turn p frames c i).command.soloAction)
      exact ⟨soloShapes_wellFormed _ _ _ _ hwf,
        soloShapes_exclusive _ _ _ _ hex⟩
  | pair d r =>
      obtain ⟨k, direction, hd, _hr, hgeom, _htarget⟩ := hen
      unfold Configuration.PhysicallyValid
      rw [step_pair_shapes p frames c d r k hd]
      exact ⟨Handover.transfer_wellFormed c.shape d r k hgeom hwf,
        Handover.transfer_exclusive c.shape d r k hgeom hwf hex⟩
  | idle =>
      exact ⟨hwf, hex⟩

/-- Physical validity is invariant along every legal edge-flag execution. -/
theorem Execution.physicallyValid {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    {p : Program Q F} {frames : ι → LocalOrientation} (e : Execution p frames)
    (h0 : (e.conf 0).PhysicallyValid) : ∀ t, (e.conf t).PhysicallyValid := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
      rw [e.next t]
      exact step_physicallyValid p frames (e.conf t) (e.event t) (e.enabled t) ih

/-- A legal paired event preserves the occupied node set exactly, including when
private state and owned flags change in the same atomic update. -/
theorem step_pair_occupiedNodes {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (p : Program Q F) (frames : ι → LocalOrientation) (c : Configuration ι Q F)
    (d r : ι) (hen : PairEnabled p frames c d r) :
    occupiedNodes (step p frames c (.pair d r)).shape = occupiedNodes c.shape := by
  obtain ⟨k, direction, hd, _hr, hgeom, _htarget⟩ := hen
  rw [step_pair_shapes p frames c d r k hd]
  exact Handover.occupiedNodes_transfer c.shape d r k hgeom

/-- Connectivity of the occupied nodes is unchanged by a legal paired event. -/
theorem step_pair_connectedShape_iff {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    (p : Program Q F) (frames : ι → LocalOrientation) (c : Configuration ι Q F)
    (d r : ι) (hen : PairEnabled p frames c d r) :
    ConnectedShape (occupiedNodes (step p frames c (.pair d r)).shape) ↔
      ConnectedShape (occupiedNodes c.shape) := by
  rw [step_pair_occupiedNodes p frames c d r hen]

/-- The occupied-node invariant is also stated directly at a paired transition
of an execution, using its legal event and next-configuration equations. -/
theorem Execution.occupiedNodes_eq_of_pair {ι Q F : Type*} [Fintype ι] [DecidableEq ι]
    {p : Program Q F} {frames : ι → LocalOrientation} (e : Execution p frames)
    (t : ℕ) (d r : ι) (hevent : e.event t = .pair d r) :
    occupiedNodes (e.conf (t + 1)).shape = occupiedNodes (e.conf t).shape := by
  have hen : PairEnabled p frames (e.conf t) d r := by
    have h := e.enabled t
    rw [hevent] at h
    exact h
  rw [e.next t, hevent]
  exact step_pair_occupiedNodes p frames (e.conf t) d r hen

/-- A paired execution transition preserves connectivity in both directions. -/
theorem Execution.connectedShape_iff_of_pair {ι Q F : Type*}
    [Fintype ι] [DecidableEq ι]
    {p : Program Q F} {frames : ι → LocalOrientation} (e : Execution p frames)
    (t : ℕ) (d r : ι) (hevent : e.event t = .pair d r) :
    ConnectedShape (occupiedNodes (e.conf (t + 1)).shape) ↔
      ConnectedShape (occupiedNodes (e.conf t).shape) := by
  rw [e.occupiedNodes_eq_of_pair t d r hevent]

end MobilityMatters.Matter.EdgeFlags
