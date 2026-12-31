module

public import MobilityMatters.Assemble.LuminousRing
public import MobilityMatters.Papers.Ooshita2022RingAsync
public import MobilityMatters.Papers.Ooshita2022RingAsyncStop

@[expose] public section

/-!
# The assembler of the luminous ring variants "Rings, ASYNC, perpetual / terminating, φ = 1"

The FSYNC luminous ring variants are assembled on the paper's model by
`Assemble/LuminousRing.lean`.  This file does the same for the variant `ring-async-perpetual`
of `exploration-luminous`, with the **ASYNC** executions of the paper's model
(`Papers/Ooshita2022RingAsync.lean`: Look, end of Compute (the light changes) and Move are
separate events, a robot may move on an outdated snapshot, every robot Looks infinitely often):

* an instance is a ring `C_n`, `n ≥ 3`;
* an algorithm is a `RingAlgo` (a team, a light of `colours` colours, a well-defined rule
  table on the paper's views -- no memory besides the light, no knowledge of `n`, no
  chirality --, a designated start on every ring), as for the FSYNC variants;
* it solves an instance when **every fair ASYNC execution** from its start explores the ring
  perpetually: `SolvesPerpAsync`;
* the measures are the team (`agents`) and the colours (`colours`); memory and time are not
  measured.

Every SSYNC (hence every FSYNC) execution is an ASYNC one (`Execution.toAsync`), so the
lower bounds of the paper proved under SSYNC hold in this model.

The terminating variant `ring-async-stop` (5 Nov 2026) is assembled the same way with the goal
`SolvesTermAsync`: every fair ASYNC execution from the start visits every node and, from some
instant on, no robot is enabled **and no robot has a pending action** (`ExploresTerminatingA`,
`Papers/Ooshita2022RingAsyncStop.lean`: a robot that has looked while enabled and has not yet
moved is not terminated).  On SSYNC executions this is Definition 2
(`exploresTerminatingA_toAsync`), so the SSYNC and FSYNC lower bounds hold in this model too.
-/

namespace MobilityMatters.Assemble.LuminousRingAsync

open MobilityMatters.Papers.Ooshita2022Ring
open MobilityMatters.Formalization
open MobilityMatters.Assemble.LuminousRing

/-- The algorithm solves perpetual exploration of the ring of `n` nodes under every fair ASYNC
scheduler. -/
def SolvesPerpAsync (alg : RingAlgo) (n : ℕ) : Prop :=
  SolvesASYNC alg.rule (alg.start n) ExploresPerpetuallyA

/-- The **assumptions** of the variant, in the survey's (alphabetical) order. -/
def assumptionsPerpetual : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"),
    ("goal", "perpetual"), ("memory", "lights"), ("network", "ring"), ("scheduler", "async")]

/-- **The model of the variant "Rings, ASYNC, perpetual, φ = 1"**: the paper's model with its
ASYNC executions, on every ring `C_n`, `n ≥ 3`. -/
def assemble : Model :=
  paperRingModel assumptionsPerpetual (fun n => 3 ≤ n) SolvesPerpAsync

theorem assemble_assumptions : assemble.assumptions = assumptionsPerpetual := rfl

/-- The algorithm solves terminating exploration of the ring of `n` nodes under every fair
ASYNC scheduler: every node is visited, and eventually no robot is enabled and none has a
pending action. -/
def SolvesTermAsync (alg : RingAlgo) (n : ℕ) : Prop :=
  SolvesASYNC alg.rule (alg.start n) ExploresTerminatingA

/-- The **assumptions** of the variant "Rings, ASYNC, terminating, φ = 1", in the survey's
(alphabetical) order. -/
def assumptionsTerminating : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"),
    ("goal", "terminating"), ("memory", "lights"), ("network", "ring"), ("scheduler", "async")]

/-- **The model of the variant "Rings, ASYNC, terminating, φ = 1"**: the paper's model with its
ASYNC executions and ASYNC termination, on every ring `C_n`, `n ≥ 3`. -/
def assembleStop : Model :=
  paperRingModel assumptionsTerminating (fun n => 3 ≤ n) SolvesTermAsync

theorem assembleStop_assumptions : assembleStop.assumptions = assumptionsTerminating := rfl

end MobilityMatters.Assemble.LuminousRingAsync
