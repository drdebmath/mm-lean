module

public import MobilityMatters.Survey.ObliviousExploration.MultiplicityBridge
public import MobilityMatters.Survey.ObliviousExploration.RingEvenTeams
public import MobilityMatters.Survey.ObliviousExploration.PeriodicObliviousTermination

@[expose] public section

/-!
# Source weak-multiplicity ring impossibilities

The native geometric counterexamples permit exact counts. This file explicitly
transfers them to weak-multiplicity source algorithms through the actual
transition simulation in `MultiplicityBridge`. Safety remains a goal, so a
collision is retained as a counterexample. These are fixed-size source task
impossibilities; no numerical minimum is certified without a positive solver.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingSourceResults

open MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphRobots
open SourceOperational MultiplicityBridge

/-- Blin's one-robot obstruction, retaining arbitrary common private memory
and constructing the actual source run from the stronger count-view witness. -/
theorem one_robot_impossible_weak_fsync {n : ℕ} {S : Type} (hn : 3 ≤ n)
    (alg : Algorithm (obliviousRingSystem n 1 .weak) S) :
    ¬ AlgorithmRoundTask IsFSync .exclusivePerpetual alg := by
  have hp : ExclusiveContracts.PeriodicParameters n 1 :=
    ⟨hn, by decide, one_dvd n, by omega⟩
  obtain ⟨pos, hpos, e, hi, hfs, _hsafe, hfail⟩ :=
    PeriodicBridge.source_periodic_exclusive_obstruction n 1 hp S (upgrade alg)
  intro h
  exact hfail ((task_upgrade alg IsFSync .exclusivePerpetual h) pos hpos e hi hfs)

/-- Two robots cannot solve the exact source weak-view FSYNC task on any
ring of at least three nodes. The same trace argument allows private memory. -/
theorem two_robots_impossible_weak_fsync {n : ℕ} {S : Type*} (hn : 3 ≤ n)
    (alg : Algorithm (obliviousRingSystem n 2 .weak) S) :
    ¬ AlgorithmRoundTask IsFSync .exclusivePerpetual alg := by
  intro h
  exact RingEvenTeams.source_two_robot_impossible_fsync hn (upgrade alg)
    (task_upgrade alg IsFSync .exclusivePerpetual h)

/-- The full even-team source assertion at every fixed applicable `n,k`, with
the source's weak detection rather than relying on an implicit capability claim. -/
theorem even_team_impossible_weak_fsync {n k : ℕ} {S : Type*}
    (hn : 3 ≤ n) (hk : 0 < k) (heven : Even k) (hkn : k < n)
    (alg : Algorithm (obliviousRingSystem n k .weak) S) :
    ¬ AlgorithmRoundTask IsFSync .exclusivePerpetual alg := by
  intro h
  exact RingEvenTeams.source_even_team_impossible_fsync hn hk heven hkn (upgrade alg)
    (task_upgrade alg IsFSync .exclusivePerpetual h)

theorem even_team_impossible_weak_ssync {n k : ℕ} {S : Type*}
    (hn : 3 ≤ n) (hk : 0 < k) (heven : Even k) (hkn : k < n)
    (alg : Algorithm (obliviousRingSystem n k .weak) S) :
    ¬ AlgorithmRoundTask IsSSync .exclusivePerpetual alg := by
  intro h
  exact even_team_impossible_weak_fsync hn hk heven hkn alg
    (AlgorithmRoundTask.fsync_of_ssync hk h)

/-- Preserve the uniform program and its team while erasing excess counts. -/
def upgradeProgram (p : ObliviousRingProgram) : ObliviousRingProgram where
  robots := p.robots
  initPos := p.initPos
  compute := fun n v => p.compute n (weakView v)

@[simp] theorem upgrade_toAlgorithm (p : ObliviousRingProgram) (n : ℕ) :
    (upgradeProgram p).toAlgorithm n .strong = upgrade (p.toAlgorithm n .weak) := rfl

/-- Flocchini Lemma 2.1 in the exact weak-view source task, including spacing
two. The run is obtained operationally, not by assuming source/native solvability. -/
theorem divisibility_impossible_weak_fsync (p : ObliviousRingProgram)
    (w : ObliviousRingInstance)
    (hp : PeriodicObliviousTermination.DivisibilityParameters w.n p.robots) :
    ¬ SourceRoundTask p w .weak IsFSync .terminating := by
  obtain ⟨pos, hpos, e, hi, hfs, _hfair, _hsafety, hfail⟩ :=
    PeriodicObliviousTermination.source_divisibility_obstruction
      w.n p.robots hp (upgradeProgram p) rfl
  intro h
  exact hfail ((task_upgrade (p.toAlgorithm w.n .weak) IsFSync .terminating h)
    pos hpos e hi hfs)

theorem divisibility_impossible_weak_ssync (p : ObliviousRingProgram)
    (w : ObliviousRingInstance)
    (hp : PeriodicObliviousTermination.DivisibilityParameters w.n p.robots) :
    ¬ SourceRoundTask p w .weak IsSSync .terminating := by
  intro h
  exact divisibility_impossible_weak_fsync p w hp
    (AlgorithmRoundTask.fsync_of_ssync hp.positive h)

end MobilityMatters.Survey.ObliviousExploration.RingSourceResults
