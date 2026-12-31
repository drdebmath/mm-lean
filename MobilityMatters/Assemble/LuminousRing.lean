module

public import MobilityMatters.Formalization.Framework
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Papers.Ooshita2022Ring

@[expose] public section

/-!
# The assembler of the luminous ring variants of `exploration-luminous` (FSYNC)

The graph-robots assembler (`Assemble/GraphRobots.lean`) gives a luminous robot an internal
memory of any size besides its light, tells it the size `n` of the ring, and writes its view
in a frame of the ring graph; a luminous robot of the survey has **only** its light, does not
know `n`, and sees the paper's view (`verify/survey/exploration-luminous.md`, "Triage 24 Oct").
So the paper's theorems are not theorems about that model.  This assembler builds the two
FSYNC luminous ring variants (`ring-fsync-perpetual`, `ring-fsync-stop`) on the **paper's own
model** ([Ooshita2022Ring], `Papers/Ooshita2022Ring.lean`):

* an instance is a ring `C_n`, `n ≥ 3` (the cycle graphs; a "ring" of two nodes is a multigraph);
* an algorithm is a team of robots with a light of `colours` colours, a **rule table** on the
  paper's views (`Algo (Fin colours)`), which reads nothing but the light and the view -- so no
  other memory, and no `n` --, well defined (a robot cannot tell its two views apart: no
  chirality), and a **designated start** on every ring (the survey's variants let the
  algorithm choose the initial configuration; towers are allowed);
* it solves an instance when every fully synchronous execution of the paper's model from its
  start explores the ring perpetually (resp. explores it and terminates): `SolvesFSYNC`;
* the measures are the team (`agents`) and the number of colours (`colours`); memory and time
  are not measured (`0`; no claim of the two variants bounds them).

The other variants of the family keep the graph-robots assembler (the generator switches
only these two, `LUMINOUS_RING_VARIANTS` in `scripts/generate_models.py`).
-/

namespace MobilityMatters.Assemble.LuminousRing

open MobilityMatters.Papers.Ooshita2022Ring
open MobilityMatters.Formalization

/-- An **algorithm** of the paper's model: a team, a light of `colours` colours, a rule table
on the views, well defined, and a designated start on every ring. -/
structure RingAlgo where
  /-- the number of colours of the light -/
  colours : ℕ
  /-- the number of robots -/
  robots : ℕ
  /-- there is at least one robot -/
  robots_pos : 0 < robots
  /-- the rule table -/
  rule : Algo (Fin colours)
  /-- a robot cannot tell its two views apart -/
  well : WellDefined rule
  /-- the initial configuration on the ring of `n` nodes -/
  start : ∀ n : ℕ, Config (ZMod n) (Fin colours) robots

/-- The designated start has no towers on every ring large enough to hold the team.
Smaller rings cannot have such a start. -/
def TowerlessStart (alg : RingAlgo) : Prop :=
  ∀ n, 3 ≤ n → alg.robots ≤ n → Function.Injective (fun i => (alg.start n i).1)

/-- The algorithm solves perpetual exploration of the ring of `n` nodes (FSYNC). -/
def SolvesPerp (alg : RingAlgo) (n : ℕ) : Prop :=
  SolvesFSYNC alg.rule (alg.start n) ExploresPerpetually

/-- The algorithm solves terminating exploration of the ring of `n` nodes (FSYNC). -/
def SolvesTerm (alg : RingAlgo) (n : ℕ) : Prop :=
  SolvesFSYNC alg.rule (alg.start n) ExploresTerminating

/-- **The model of the paper over the rings with `Q n`**, the goal `S`. -/
def paperRingModel (asm : Assumptions) (Q : ℕ → Prop) (S : RingAlgo → ℕ → Prop) : Model where
  assumptions := asm
  World := {n : ℕ // Q n}
  Algo := RingAlgo
  goal alg w := S alg w.1
  Solves alg w := S alg w.1
  team _ := 0
  size w := w.1
  edges w := w.1
  degree _ := 2
  agents alg := alg.robots
  colours alg := alg.colours
  bits _ _ := 0
  time _ _ := 0

/-! ## The axes and the assembler -/

/-- The goal of the variant: perpetual or terminating exploration. -/
inductive Goal where
  | perpetual
  | terminating
  deriving DecidableEq, Repr

/-- The **axes** of a luminous ring variant: the goal.  The other axes are fixed by the
assembler (FSYNC, lights, the ring, undirected, static, no faults). -/
structure LuminousRingAxes where
  goal : Goal

/-- The **assumptions** of a variant, in the survey's (alphabetical) order. -/
def axesToAssumptions (axes : LuminousRingAxes) : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"),
    ("goal", match axes.goal with | .perpetual => "perpetual" | .terminating => "terminating"),
    ("memory", "lights"), ("network", "ring"), ("scheduler", "fsync")]

/-- The goal of a variant, on the paper's model. -/
def solvesOf : Goal → RingAlgo → ℕ → Prop
  | .perpetual => SolvesPerp
  | .terminating => SolvesTerm

/-- **The model of a luminous ring variant**: the paper's model on every ring `C_n`, `n ≥ 3`. -/
def assemble (axes : LuminousRingAxes) : Model :=
  paperRingModel (axesToAssumptions axes) (fun n => 3 ≤ n) (solvesOf axes.goal)

/-- Oblivious robots have one colour and their stopping rule depends on the view. -/
def assembleObliviousStop : Model :=
  (paperRingModel
    [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"),
     ("goal", "terminating"), ("memory", "oblivious"), ("network", "ring"),
     ("scheduler", "fsync")]
    (fun n => 3 ≤ n) SolvesTerm).onPrograms (fun a => a.colours = 1)

theorem assemble_assumptions (axes : LuminousRingAxes) :
    (assemble axes).assumptions = axesToAssumptions axes := rfl

end MobilityMatters.Assemble.LuminousRing
