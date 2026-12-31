module

public import MobilityMatters.Assemble.GraphRobots.Core

@[expose] public section

/-!
# The robots on graphs: the start policy

Who chooses the initial configuration (S5): `designated` (the algorithm), `tower-free` or
`arbitrary` (the adversary).  Not a survey axis: the generator decides it per family from
the survey's data (`GRAPHROBOT_START`).

Part of the split of the graph-robot engine by assumption
(`ownscratch/assumption-split/design.md`): the **axis** file defines what the engine reads
of the axis (the structure `Meaning`), and imports the core only; each **value** has its
own file, which imports this one.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start

/-- What the engine reads of the start policy. -/
structure Meaning where
  /-- the adversary's placements the model admits an algorithm on -/
  ok : ∀ {k : ℕ} {V : Type}, (Fin k → V) → Prop
  /-- the placement the run starts from, from the program's and the adversary's -/
  pick : ∀ {k : ℕ} {V : Type}, (Fin k → V) → (Fin k → V) → Fin k → V
  /-- the starts allowed, given the program's placement (the papers' view of the ring) -/
  allows : ∀ {k : ℕ} {V : Type}, (Fin k → V) → (Fin k → V) → Prop
  /-- whether the robots start with the lights the program designates for each of them (the
  designated start: the algorithm chooses the whole initial configuration, colours included), or
  all with the program's one initial light (a start of the adversary).  Read by the egocentric grid
  (`Topology/GridEgo.lean`; stage 3 of the split, 13 Nov 2026), whose old engine read the value
  `designated` there; the other topologies give every robot the initial light. -/
  designatedLights : Bool

end MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start
