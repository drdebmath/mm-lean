module

public import MobilityMatters.Survey.ExplorationLuminous.Datta2013LowerData
public import MobilityMatters.Survey.ExplorationLuminous.Datta2013Block
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.RingObliviousFsyncStop
public import MobilityMatters.Survey.ExplorationLuminous.Models.RingObliviousFsyncStop

@[expose] public section

/-!
# Five oblivious robots are optimal (FSYNC, `φ = 1`, terminating)

The survey's optimality of the number of robots on the variant "Rings, oblivious, FSYNC,
terminating, `φ = 1`" ([Datta2013Local], Theorem 3.2 and Algorithm 1), **as generated**
(`obligation_optimal_agents_ring_oblivious_fsync_stop_proved`):

* **five suffice**: the source's Algorithm 1 from one block of five robots
  (`Datta2013Block.datta5`, `Datta2013Block.datta5_solves`; this file imports the row file
  `Datta2013Block.lean` for the solver);
* **four do not**: no algorithm of the class `TowerlessStart` with at most four robots solves
  every ring with at least eight nodes (`Datta2013LowerData.not_solves_eight`: it already fails
  on the ring of eight nodes; the same argument as the lower-bound row,
  `Datta2013Lower.obligation_lb_Datta2013Local_ring_oblivious_fsync_stop_0_proved`, repeated here
  so as not to import another row's proof file).

The solver `datta5` is itself in the class `TowerlessStart` (`Datta2013Block.datta5_towerless`),
so the lower half is not vacuous.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Datta2013LowerOptimal

open MobilityMatters.Papers.Ooshita2022Ring
open MobilityMatters.Formalization
open MobilityMatters.Assemble.LuminousRing
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Survey.ExplorationLuminous.Datta2013LowerData

/-- The lower half: no algorithm of the class with at most four robots. -/
theorem lower_half :
    Claims.exploration_luminous.obligation_lb_Datta2013Local_ring_oblivious_fsync_stop_0
      model_ring_oblivious_fsync_stop model_ring_oblivious_fsync_stop_assumptions
      (fun a => TowerlessStart a.1) := by
  rintro ⟨alg, hagents, -, -, -, -, hsolve⟩
  have h8 : ∃ w : model_ring_oblivious_fsync_stop.World, w.1 = 8 := ⟨⟨8, by norm_num⟩, rfl⟩
  obtain ⟨w, hw⟩ := h8
  have hs := hsolve w trivial (by change 8 ≤ w.1; omega)
  have ha : alg.1.1.robots ≤ 4 := hagents w
  change SolvesTerm alg.1.1 w.1 at hs
  rw [hw] at hs
  exact not_solves_eight alg.1.1 alg.1.2 alg.2 ha hs

/-- **The survey's optimality of five robots on `ring-oblivious-fsync-stop`, as generated**:
five robots suffice (the source's Algorithm 1) and no algorithm of the class `TowerlessStart`
with four or fewer does. -/
theorem obligation_optimal_agents_ring_oblivious_fsync_stop_proved :
    Claims.exploration_luminous.obligation_optimal_agents_ring_oblivious_fsync_stop
      model_ring_oblivious_fsync_stop model_ring_oblivious_fsync_stop_assumptions
      (fun a => TowerlessStart a.1) := by
  refine ⟨?_, lower_half⟩
  refine ⟨⟨⟨Datta2013Block.datta5, rfl⟩, Datta2013Block.datta5_towerless⟩, fun _ => ?_, trivial, trivial, trivial,
    ⟨⟨6, by decide⟩, trivial⟩, fun w _ => Datta2013Block.datta5_solves w.2⟩
  change 5 ≤ 5
  exact le_rfl

#print axioms obligation_optimal_agents_ring_oblivious_fsync_stop_proved

end MobilityMatters.Survey.ExplorationLuminous.Datta2013LowerOptimal
