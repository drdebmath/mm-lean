module

public import MobilityMatters.Survey.ExplorationLuminous.Datta2013LowerData
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.RingObliviousFsyncStop
public import MobilityMatters.Survey.ExplorationLuminous.Models.RingObliviousFsyncStop
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.RingObliviousFsyncStop

@[expose] public section

/-!
# At least five oblivious robots (FSYNC, `φ = 1`, terminating)

The survey's lower bound [Datta2013Local] (Theorem 3.2: with `φ = 1`, `n > 7` and `2 ≤ k < 5`
no deterministic synchronous protocol explores the ring and terminates) and the optimality of
five robots, on the variant "Rings, oblivious, FSYNC, terminating, `φ = 1`", **as generated**
(the optimality row is in `Datta2013LowerOptimal.lean`):

* `obligation_lb_Datta2013Local_ring_oblivious_fsync_stop_0_proved`: no algorithm of one colour
  with a towerless designated start (`TowerlessStart`) and at most four robots solves terminating
  exploration on every ring with at least eight nodes;
* `obligation_optimal_agents_ring_oblivious_fsync_stop_proved`: five robots suffice
  (`Datta2013Block.datta5`, the source's Algorithm 1, towerless) and four do not.

The class `TowerlessStart` has a solver (`Datta2013Block.programsMet_towerless`, the source's
Algorithm 1 from one block of five robots), so the lower bound is not vacuous; this file does not
import it, to keep its import closure small (`Datta2013LowerOptimal.lean` uses both).

## The statement is stronger than the source's

In [Datta2013Local] the start is the adversary's (Definition 2.1: every towerless start); in
the generated model the start is the **algorithm's**, one designated towerless start on each
ring.  So the proof cannot start from one block as the source's does.  It shows more: on the ring
of **eight** nodes, every one-colour well-defined rule table fails from **every** towerless
start of one to four robots (`not_solves_eight`), already against a scheduler that sends all the
robots of a node the same way.

## The proof

1. The configuration of one-colour robots with `φ = 1` is an occupancy and the rule table a
   function of `(l, o, r)` (`Datta2013LowerModel.lean`, `Datta2013LowerBridge.lean`); a failing
   run of the occupancy model gives an FSYNC execution of the paper model that does not explore
   and terminate (`not_solves_of_failsFrom`).
2. A run fails if it comes back to a rotated or reflected copy of an earlier non-terminal
   configuration (**the replay principle**, the FSYNC form of the source's Theorem 2.1, proved:
   `neverTerm_loop`), or if it stops with a node never occupied (`failsFrom_term`).
3. A decision tree over the rule entries with such a run at each leaf, for each of the 18
   towerless starts of `C_8` up to symmetry, is checked by the kernel with a checker proved sound
   (`Datta2013LowerCheck.check_sound` in `Datta2013LowerModel.lean`, `Datta2013LowerData.certs_ok`;
   1382 leaves).
4. The 162 towerless starts of one to four robots are the images of the 18 by the symmetries of
   the ring (`table_ok`, `table_complete`), and the symmetries carry failing runs to failing runs
   (`Datta2013LowerData.not_solves_eight`).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Datta2013Lower

open MobilityMatters.Papers.Ooshita2022Ring
open MobilityMatters.Formalization
open MobilityMatters.Assemble.LuminousRing
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Survey.ExplorationLuminous.Datta2013LowerModel
open MobilityMatters.Survey.ExplorationLuminous.Datta2013LowerBridge
open MobilityMatters.Survey.ExplorationLuminous.Datta2013LowerCheck
open MobilityMatters.Survey.ExplorationLuminous.Datta2013LowerData

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## The rows -/

/-- **The survey's lower bound [Datta2013Local] on `ring-oblivious-fsync-stop`, as generated**:
no algorithm of the class `TowerlessStart` with at most four robots meets the goal on every ring
with at least eight nodes. -/
theorem obligation_lb_Datta2013Local_ring_oblivious_fsync_stop_0_proved :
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

#print axioms not_solves_eight
#print axioms obligation_lb_Datta2013Local_ring_oblivious_fsync_stop_0_proved

end MobilityMatters.Survey.ExplorationLuminous.Datta2013Lower
