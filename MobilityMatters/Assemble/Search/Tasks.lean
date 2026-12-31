module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Search.DomainsExtra

@[expose] public section

/-!
# Search in geometric domains: the tasks of the families

The axis-free **tasks** the goals of the families are built from (the split of the engine by
assumption, 13 Nov 2026): every robot reaches an exit, the queen does, a robot fetches the
treasure, the two weighted robots do, a robot reaches the target, the robots patrol the fence, the
crashed robot is carried to an exit; the causal reading of a randomised strategy.  They read no
axis.  Moved **verbatim** from `MobilityMatters/Assemble/Search.lean` (same namespace, the full
names are unchanged); the old engine imports this file.
-/

namespace MobilityMatters.Assemble.Search

open MobilityMatters.Search
open MobilityMatters.Formalization
open Classical

/-- The **task** of the family `evacuation` with the goal `all`: every robot of the
team that the adversary has **not** made faulty reaches one of the exits.

The robots the adversary has chosen are the ones that may fail
([Czyzowicz2014Evacuating]); in a fault-free variant the choice is empty, and the
condition is vacuous. -/
def EvacuationAll (alg : SearchStrategy) (w : SearchInstance) : Prop :=
  ∀ i, i.val ∉ w.faulty → ∃ t, 0 ≤ t ∧ ∃ e ∈ w.exits, alg.γ w alg.coins i t = e

/-- The **task** of the family `evacuation` with the goal `queen`: the queen reaches
one of the exits.  (The priority variants of the survey are fault-free, and the queen
is never one of the faulty robots there.) -/
def EvacuationQueen (alg : SearchStrategy) (w : SearchInstance) : Prop :=
  ∃ (i : Fin alg.k), i.val = w.queen ∧ ∃ t, 0 ≤ t ∧ ∃ e ∈ w.exits,
    alg.γ w alg.coins i t = e

/-- The **task** of the family `evacuation` with the goal `fetch`: a robot that the
adversary has **not** made faulty reaches the treasure and then one of the exits. -/
def EvacuationFetch (alg : SearchStrategy) (w : SearchInstance) : Prop :=
  ∃ i t₁ t₂, i.val ∉ w.faulty ∧ 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ alg.γ w alg.coins i t₁ = w.hidden ∧
    ∃ e ∈ w.exits, alg.γ w alg.coins i t₂ = e

/-- The **task** of the family `evacuation` with the goal `weighted`: the light robot
(robot `0`) and the heavy robot (robot `1`) both reach one of the exits and stay there.
The known weight of the heavy robot is at least `1` (an instance with a smaller weight is
not an instance of the goal, and the task holds for it trivially). -/
def EvacuationWeighted (alg : SearchStrategy) (w : SearchInstance) : Prop :=
  1 ≤ w.weight → ∀ i : Fin alg.k, i.val < 2 →
    ∃ t, 0 ≤ t ∧ ∃ e ∈ w.exits, ∀ s, t ≤ s → alg.γ w alg.coins i s = e

/-- The **task** of the family `linear-search` with the goal `search`: a robot that the
adversary has **not** made faulty reaches the target.

The robot that reaches the target is a *reliable* one: the fault condition says that
every robot the adversary has not chosen reports the target when it passes over it, so
the task of the fault-tolerant variants is the survey's own -- a reliable robot finds
the target ([Czyzowicz2019FaultyLine]). -/
def LinearSearch (alg : SearchStrategy) (w : SearchInstance) : Prop :=
  ∃ i t, i.val ∉ w.faulty ∧ 0 ≤ t ∧ alg.γ w alg.coins i t = w.hidden

/-- The **task** of the family `linear-search` with the goal `evacuation`: every robot
of the team that the adversary has **not** made faulty reaches the target. -/
def LinearEvacuation (alg : SearchStrategy) (w : SearchInstance) : Prop :=
  ∀ i, i.val ∉ w.faulty → ∃ t, 0 ≤ t ∧ alg.γ w alg.coins i t = w.hidden

/-- **The runs of the outcomes are causal** (11 Nov 2026, fix queue): `CommOk` compares the runs
of two instances at an outcome `r` but asks the discovery in the run of `alg.coins`; for a
randomised strategy that let an outcome react to the discovery of a *phantom* run (the coins
run walks right, the only outcome walks left and turns when the phantom finds the target:
ratio `3 < 4.591`).  Here every outcome of the distribution diverges between two instances of
the same shape only after a robot of **that outcome's run** has found the hidden point of one
of them. -/
def RandomCausal (alg : SearchStrategy) (w : SearchInstance) : Prop :=
  ∀ p ∈ alg.dist.support, ∀ w' : SearchInstance, SameShape w w' →
    ∀ (i : Fin alg.k) (s : ℝ), alg.γ w p.1 i s ≠ alg.γ w' p.1 i s →
      ∃ (j : Fin alg.k) (u : ℝ), 0 ≤ u ∧ u ≤ s ∧
        (alg.γ w p.1 j u = w.hidden ∨ alg.γ w' p.1 j u = w'.hidden)

/-- The **task** of the family `linear-search` with the goal `search`, for a
**randomised** strategy: a robot reaches the target in every outcome of the
distribution the strategy gives. -/
def LinearSearchRandom (alg : SearchStrategy) (w : SearchInstance) : Prop :=
  (∀ p ∈ alg.dist.support, ∀ i, SpeedBounded (alg.speed i) (alg.γ w p.1 i)) ∧
  RandomCausal alg w ∧
  ∀ p ∈ alg.dist.support, ∃ i t, 0 ≤ t ∧ alg.γ w p.1 i t = w.hidden

/-- The **task** of the family `linear-search` with the goal `evacuation`, for a
**randomised** strategy: a robot reaches the target in every outcome of the
distribution the strategy gives. -/
def LinearEvacuationRandom (alg : SearchStrategy) (w : SearchInstance) : Prop :=
  (∀ p ∈ alg.dist.support, ∀ i, SpeedBounded (alg.speed i) (alg.γ w p.1 i)) ∧
  RandomCausal alg w ∧
  ∀ p ∈ alg.dist.support, ∃ i t, 0 ≤ t ∧ alg.γ w p.1 i t = w.hidden

/-- The **task** of the family `patrolling`: the robots patrol the fence. -/
def Patrolling (alg : SearchStrategy) (w : SearchInstance) : Prop :=
  ∃ T, 0 < T ∧ Idle (alg.γ w alg.coins) w.fence T

/-- The **task** of the family `chauffeuring`: the active robot finds the crashed
robot and then carries it to one of the exits. -/
def Chauffeuring (alg : SearchStrategy) (w : SearchInstance) : Prop :=
  ∃ (i : Fin alg.k) (s t : ℝ), i.val = w.active ∧ 0 ≤ s ∧ s ≤ t ∧
    alg.γ w alg.coins i s = w.crashed ∧ ∃ e ∈ w.exits, alg.γ w alg.coins i t = e

/-- The **task** of a randomised strategy of the family `linear-search`, with the bound
the strategy claims: the **expected** time until the robot reaches the target -- the
expectation, over the distribution the strategy gives, of the time at which the robot
reaches it -- is at most the claimed ratio times the distance to the target.

This is the measure of the randomised variant of the family [Kao1996Randomized]: the
*expected* competitive ratio, and not the worst case over the outcomes of the coins.

Every outcome of the distribution moves within the strategy's speeds (11 Nov 2026, fix
queue): `Admissible` checks the speed of the trajectory at `alg.coins` only, so before this
condition a randomised strategy whose outcomes moved at speed `1000` was admissible, with
expected ratio `9/1000`, and the lower bounds of the randomised variants were false as
generated. -/
def LinearSearchRandomWithin (alg : SearchStrategy) (w : SearchInstance) : Prop :=
  (∀ p ∈ alg.dist.support, ∀ i, SpeedBounded (alg.speed i) (alg.γ w p.1 i)) ∧
  RandomCausal alg w ∧
  ∃ t : (Fin alg.k → ℝ) → ℝ,
    (∀ p ∈ alg.dist.support, ∃ i, 0 ≤ t p.1 ∧ alg.γ w p.1 i (t p.1) = w.hidden) ∧
    alg.dist.expect (fun r => t r) ≤ alg.T * dist w.start w.hidden

end MobilityMatters.Assemble.Search
