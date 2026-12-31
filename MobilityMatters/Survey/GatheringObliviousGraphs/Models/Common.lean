module

public import MobilityMatters.Assemble.ObliviousGraphGatheringTeam
public import MobilityMatters.Assemble.ObliviousCompleteGathering
public import MobilityMatters.Assemble.ObliviousGraphGatheringNVT
public import MobilityMatters.Assemble.ObliviousGridGathering
public import MobilityMatters.Assemble.ObliviousHypercubeGathering
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The family-level definitions of the models of the family `gathering-oblivious-graphs`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering

/-- The **goal** of the family `gathering-oblivious-graphs`: from some round
on, every robot stands on one node, for good ([Klasing2008Ring],
[Navarra2025Oblivious]).

It is the goal the assembler of the model already has. -/
def familyGoal : GatherGoal := gatheringGoal

/-- **The source exclusion of the family** (`SOURCE_EXCLUSIONS` of
`scripts/generate_models.py`): the start of the team of the instance is not already
gathered.  A gathered start is the trivial instance of the gathering problem: the
arguments of [Navarra2025Oblivious] (Theorems III.1, III.2) and [Klasing2008Ring]
start from a configuration with two or more occupied nodes, and the idle program
solves a gathered start. -/
def startNotGathered (_ : UniformRingProgram) (w : TeamRingInstance) : Prop :=
  ¬ Gathered w.start

/-! ### The classes of the sources' results (`SOURCE_CLASSES` of `scripts/generate_models.py`)

[Navarra2025Oblivious] Theorem V.1: GATHERRING solves GATHERING (and DISTINCT GATHERING)
"for each configuration C not belonging to the corresponding set UC"; the set UC is
given by Theorem III.2, Theorem III.3 and Corollary III.1 (GATHERING), and by
Theorem III.2 ii) and Lemmas III.2, III.3 (DISTINCT GATHERING).  [Cicerone2021Gathering]
Theorem 10: on a complete graph, a start of `k ≥ 2` FSYNC robots on distinct nodes is
gatherable iff `k` is `(n − k)`-prime (its least prime factor exceeds `n − k`, and
`n − k ≥ 1`: with `n = k` the rotation of all nodes is partitive, Theorem 1).
[Cicerone2025Gathering] Theorem 4: on `Q_d`, `d ≥ 3`, under round robin, a start is
gathered (in `O(log n)` epochs, algorithm `A_H`) iff it is not in `U_H`. -/

/-- The occupied nodes are among two adjacent nodes ([Navarra2025Oblivious] Theorem III.2 i). -/
def onTwoAdjacent {n k : ℕ} (c : Fin k → ZMod n) : Prop :=
  ∃ x : ZMod n, ∀ j, c j = x ∨ c j = x + 1

/-- The occupied nodes are exactly three consecutive nodes (Theorem III.2 ii). -/
def onThreeConsecutive {n k : ℕ} (c : Fin k → ZMod n) : Prop :=
  ∃ x : ZMod n, (∀ j, c j = x - 1 ∨ c j = x ∨ c j = x + 1) ∧
    (∃ j, c j = x - 1) ∧ (∃ j, c j = x) ∧ (∃ j, c j = x + 1)

/-- Every node is occupied (Theorem III.2 iii). -/
def everyNodeOccupied {n k : ℕ} (c : Fin k → ZMod n) : Prop :=
  ∀ x : ZMod n, ∃ j, c j = x

/-- The exceptions of the ring of five nodes: four occupied nodes with `k ≥ 5` robots
(Corollary III.1), or three occupied nodes with a tower next to another occupied node
(Theorem III.3), with `k ≥ 4` robots.  **Repaired source claim** (12 Nov 2026): Theorem
III.3 is stated for `k ≥ 5`, but the start of `4` robots with a tower of two next to
another occupied node (`0, 0, 1, 3`) is gathered by no rule
(`RingRRFive.no_rule_gathers_five_four`; GATHERRING's move `m1` swaps the two robots of the
pair forever under the order `0, 2, 1, 3`, `proof/navarra2025-five-ring-k4.md`), so the
class of Theorem V.1 must exclude it. -/
def fiveRingException {n k : ℕ} (c : Fin k → ZMod n) : Prop :=
  n = 5 ∧
    ((5 ≤ k ∧ ∃ y : ZMod n, (∀ j, c j ≠ y) ∧ ∀ x, x ≠ y → ∃ j, c j = x) ∨
     (4 ≤ k ∧ ∃ y₁ y₂ : ZMod n, y₁ ≠ y₂ ∧ (∀ j, c j ≠ y₁ ∧ c j ≠ y₂) ∧
        (∀ x, x ≠ y₁ → x ≠ y₂ → ∃ j, c j = x) ∧
        ∃ i j, i ≠ j ∧ c i = c j ∧ ∃ l, c l = c i + 1 ∨ c l = c i - 1))

/-- **The unsolvable starts of GATHERING** under round robin, the set UC of
[Navarra2025Oblivious] (Theorems III.2, III.3, Corollary III.1). -/
def ringRRUnsolvable {n k : ℕ} (c : Fin k → ZMod n) : Prop :=
  (3 ≤ k ∧ onTwoAdjacent c) ∨ onThreeConsecutive c ∨ everyNodeOccupied c ∨
    fiveRingException c

/-- Two words of the cube are **adjacent**: they differ in exactly one coordinate. -/
def cubeAdj {d : ℕ} (x y : Fin d → Bool) : Prop :=
  (Finset.univ.filter (fun i => x i ≠ y i)).card = 1

/-- The occupied nodes induce a `P₂`: exactly two adjacent nodes ([Cicerone2025Gathering]
Theorem 1). -/
def cubeOnTwoAdjacent {d k : ℕ} (c : Fin k → (Fin d → Bool)) : Prop :=
  ∃ x y, cubeAdj x y ∧ (∀ j, c j = x ∨ c j = y) ∧ (∃ j, c j = x) ∧ (∃ j, c j = y)

/-- The occupied nodes induce a `P₃`: exactly three nodes `x, y, z` with `x, z` adjacent
to `y` (in a hypercube `x` and `z` are then not adjacent; [Cicerone2025Gathering]
Corollary 1: in `Q_d` all `P₃` are equivalent). -/
def cubeOnPath3 {d k : ℕ} (c : Fin k → (Fin d → Bool)) : Prop :=
  ∃ x y z, cubeAdj x y ∧ cubeAdj y z ∧ x ≠ z ∧ (∀ j, c j = x ∨ c j = y ∨ c j = z) ∧
    (∃ j, c j = x) ∧ (∃ j, c j = y) ∧ (∃ j, c j = z)

/-- Every node of the cube is occupied ([Cicerone2025Gathering] Theorem 1). -/
def cubeEveryNode {d k : ℕ} (c : Fin k → (Fin d → Bool)) : Prop :=
  ∀ x, ∃ j, c j = x

/-- **The unsolvable starts on hypercubes**, the set `U_H` of [Cicerone2025Gathering]
(before Theorem 4: the occupied nodes induce a `P₂` or a `P₃`, or every node is occupied). -/
def hypercubeRRUnsolvable {d k : ℕ} (c : Fin k → (Fin d → Bool)) : Prop :=
  cubeOnTwoAdjacent c ∨ cubeOnPath3 c ∨ cubeEveryNode c

end MobilityMatters.Survey.GatheringObliviousGraphs.Models
