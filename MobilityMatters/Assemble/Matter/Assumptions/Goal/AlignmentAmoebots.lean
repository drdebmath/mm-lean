module

public import MobilityMatters.Assemble.Matter.Assumptions.Goal

@[expose] public section

/-!
# Programmable matter: the goal of the family `alignment-amoebots`

The family's task (the branch `.alignment` of the old engine's `MatterTask` and `MatterTaskAt`) and its
input condition (the branch of the old `familyInput`).  `Assemble/Matter/SplitCheck.lean` proves
that they are the old engine's.
-/

-- Moved verbatim (full names unchanged) from `Assemble/Matter.lean` on 13 Nov 2026:
-- the task of the family, which the old engine's `MatterTask` names.
namespace MobilityMatters.Assemble.Matter

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Specs
open MobilityMatters.Schedule
open AtlasAxis

/-- The number of particles of the execution that carry the orientation `o` in the
round `t`. -/
def spinCount {k q : ℕ} {p : MatterProgram k q} (w : MatterInstance)
    (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)) (t : ℕ)
    (o : Fin q) : ℕ :=
  ((Finset.univ : Finset (Fin w.n)).filter fun i => p.spin (e.conf t i).2 = o).card

/-- The **alignment** task: in some round, one of the orientations is carried by
at least a `1 - δ` fraction of the particles.  This is the deterministic reading
of the specification `Specs.Aligns`; the *probability* semantics of the survey
-- "with probability at least `1 - ε` in the stationary distribution"
([Kedia2022Alignment], §3.2) -- needs the randomised engine, which the
repository does not have. -/
def AlignmentTask {k q : ℕ} {p : MatterProgram k q} (w : MatterInstance)
    (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)) : Prop :=
  ∃ t o, (1 - w.δ) * w.n ≤ spinCount w e t o

end MobilityMatters.Assemble.Matter

namespace MobilityMatters.Assemble.Matter.Assumptions.Goal.AlignmentAmoebots

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Specs
open MobilityMatters.Schedule
open AtlasAxis
open MobilityMatters.Assemble.Matter

/-- The goal of the family `alignment-amoebots`: the particles agree on an orientation ([Kedia2022Alignment]); the deterministic reading of `Specs.Aligns`. -/
def meaning : Goal.Meaning where
  task p w e := AlignmentTask w e
  taskAt p w e T := by
    classical
    exact ∃ o, (1 - w.δ) * w.n ≤ spinCount w e T o
  input w := 0 ≤ w.δ ∧ w.δ ≤ 1

end MobilityMatters.Assemble.Matter.Assumptions.Goal.AlignmentAmoebots
