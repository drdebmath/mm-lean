module

public import MobilityMatters.Formalization.Framework
public import MobilityMatters.Papers.Nagahama2023Ring

@[expose] public section

/-!
# The assembler of the luminous ring variants "Rings, ASYNC, perpetual / terminating, φ ≥ 2"

The variants `ring-async-perpetual-phi2` and `ring-async-stop-phi2` of `exploration-luminous`
are assembled on the model of [Nagahama2023Ring] (`Papers/Nagahama2023Ring.lean`) with
**`φ = 2`** (the grid and torus precedents fix `φ` likewise) and its **ASYNC** executions:

* an instance is a ring `C_n` with `n ≥ 5` nodes for the perpetual variant (the range of
  Theorem 1, the survey's precondition; `5 = 2φ + 1`, the rings on which a snapshot of radius
  two shows five distinct nodes) and with `n ≥ 4` nodes for the terminating variant (the range of
  Theorem 4, the survey's precondition; on `C_4` a snapshot shows the opposite node on both
  sides); the impossibilities are proved on rings of `n ≥ 2φ + 4` nodes and more;
* an algorithm (`RingAlgo2`) is a team, a light of `colours` colours, a rule table on the views
  of radius two (`Algo2 (Fin colours)`; no memory besides the light, no knowledge of `n`), well
  defined (a robot cannot tell its two views apart: no chirality), and a designated start on
  every ring (the survey's variants let the algorithm choose its initial configuration; towers
  are allowed);
* it solves an instance when **every fair ASYNC execution** from its start explores the ring
  perpetually (`ExploresPerpA`: every node visited infinitely often) or explores it and
  terminates (`ExploresTermA`: every node visited, and from some instant on no robot enabled and
  no robot with a pending action);
* the measures are the team (`agents`) and the colours (`colours`); memory and time are not
  measured.
-/

namespace MobilityMatters.Assemble.LuminousRingPhi2

open MobilityMatters.Papers.Ooshita2022Ring (Config)
open MobilityMatters.Papers.Nagahama2023Ring
open MobilityMatters.Formalization

/-- An **algorithm** of the model with `φ = 2`: a team, a light of `colours` colours, a rule
table on the views of radius two, well defined, and a designated start on every ring. -/
structure RingAlgo2 where
  /-- the number of colours of the light -/
  colours : ℕ
  /-- the number of robots -/
  robots : ℕ
  /-- there is at least one robot -/
  robots_pos : 0 < robots
  /-- the rule table -/
  rule : Algo2 (Fin colours)
  /-- a robot cannot tell its two views apart -/
  well : WellDefined2 rule
  /-- the initial configuration on the ring of `n` nodes -/
  start : ∀ n : ℕ, Config (ZMod n) (Fin colours) robots

/-- The algorithm explores the ring of `n` nodes perpetually under every fair ASYNC scheduler. -/
def SolvesPerpPhi2 (alg : RingAlgo2) (n : ℕ) : Prop :=
  SolvesA alg.rule (alg.start n) ExploresPerpA

/-- The algorithm explores the ring of `n` nodes and terminates under every fair ASYNC
scheduler. -/
def SolvesTermPhi2 (alg : RingAlgo2) (n : ℕ) : Prop :=
  SolvesA alg.rule (alg.start n) ExploresTermA

/-- **The model with `φ = 2`** over the rings with `n ≥ m`, the goal `S`. -/
def phi2Model (asm : Assumptions) (S : RingAlgo2 → ℕ → Prop) (m : ℕ) : Model where
  assumptions := asm
  World := {n : ℕ // m ≤ n}
  Algo := RingAlgo2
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

/-- The **assumptions** of the variant "Rings, ASYNC, perpetual, φ ≥ 2", in the survey's
(alphabetical) order. -/
def assumptionsPerpetualPhi2 : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"),
    ("goal", "perpetual"), ("memory", "lights"), ("network", "ring"), ("scheduler", "async"),
    ("visibility", "phi-2")]

/-- The **assumptions** of the variant "Rings, ASYNC, terminating, φ ≥ 2". -/
def assumptionsTerminatingPhi2 : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"),
    ("goal", "terminating"), ("memory", "lights"), ("network", "ring"), ("scheduler", "async"),
    ("visibility", "phi-2")]

/-- **The model of the variant "Rings, ASYNC, perpetual, φ ≥ 2"** (`φ = 2`, rings `n ≥ 5`). -/
def assemblePerpetual : Model := phi2Model assumptionsPerpetualPhi2 SolvesPerpPhi2 5

/-- **The model of the variant "Rings, ASYNC, terminating, φ ≥ 2"** (`φ = 2`, rings
`n ≥ 4`). -/
def assembleStop : Model := phi2Model assumptionsTerminatingPhi2 SolvesTermPhi2 4

theorem assemblePerpetual_assumptions :
    assemblePerpetual.assumptions = assumptionsPerpetualPhi2 := rfl

theorem assembleStop_assumptions : assembleStop.assumptions = assumptionsTerminatingPhi2 := rfl

end MobilityMatters.Assemble.LuminousRingPhi2
