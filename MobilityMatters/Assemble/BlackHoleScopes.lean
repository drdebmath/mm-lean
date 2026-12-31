module

public import MobilityMatters.Assemble.BlackHole

@[expose] public section

/-!
# Scope models of the family `black-hole-search`: unknown size, a cut vertex (task #55, step 2a)

New, additive module (APPROVAL #55, notes of 15 Nov 2026, decision R1).  Two impossibilities of the
survey for asynchronous agents with whiteboards are stated **outside** the variants' models, because
those models exclude them by construction:

* **the size is unknown** ([Dobrev2006Searching], Cor. 2.4, p.6; [Dobrev2007Ring], Lemma 2, p.71,
  fn. 6, p.68).  In the variants' models the agents know `n` (`knowledge = none`, the survey's level
  0, "$n$ is known"): an algorithm (`KnownAlgo`) is one protocol **per size**.  Agents that do not
  know `n` run one protocol for every size: `sizeUniform`.  `assembleSizeUnknown` is the variant's
  model (same instances, goal, admitted instances and measures) with the algorithms restricted to
  the size-uniform ones.
* **a cut vertex other than the home base** ([Dobrev2006Searching], Cor. 2.3, p.6).  The variant
  `async-whiteboards` admits only 2-connected graphs (`GraphInst.twoConnected`, the paper's §2.1),
  so no admitted instance has a cut vertex.  `CutInst` is a simple connected port-labelled graph
  with a home base and a cut vertex `c ≠ h` (some node is reachable from `h` only through `c`);
  `assembleCutVertex` is the model over these instances, with the variant's algorithms
  (`KnownAlgo`: the agents know `n`) and the variant's goal and cost semantics
  (`SolvesWith`, `CostBoundWith`, read with the variant's `coverGoal` flag on arbitrary graphs).

The scope is told apart from the variant by an **appended assumption pair** (decision R1):
`("knowledge", "size-unknown")`, resp. `("connectivity", "cut-vertex-not-home")`, after the
assumptions of the axes, so that `hassumptions` of a generated obligation separates the scope model
from the variant's model.

Nothing existing changes: no definition of `Assemble/BlackHole.lean` is modified, and the
variants' models are not touched.

| declaration | meaning | status |
|---|---|---|
| `sizeUniform` | the protocol does not depend on `n` | DEFINED |
| `sizeUnknownAxes`, `assembleSizeUnknown` | the variant's model on size-uniform programs | DEFINED |
| `assembleSizeUnknown_assumptions` | its assumptions (`rfl`) | PROVED |
| `constAlgo`, `constAlgo_sizeUniform` | a size-uniform algorithm (non-vacuity) | PROVED |
| `someWorld`, `assembleSizeUnknown_inhabited` | the scope admits a program on an instance | PROVED |
| `CutInst`, `assembleCutVertex` | simple connected graphs with a cut vertex `c ≠ h` | DEFINED |
| `assembleCutVertex_assumptions` | its assumptions (`rfl`) | PROVED |
| `pathCutInst`, `assembleCutVertex_inhabited` | the path `h – c – w` is an instance (non-vacuity) | PROVED |
-/

namespace MobilityMatters.Assemble.BlackHoleScopes

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Assemble.BlackHole

/-! ## Unknown size -/

/-- An algorithm of agents that know `n` is **size-uniform** when its protocol does not read `n`:
the same protocol runs on every size (for each bound `D` on the ports).  This is an algorithm of
agents that do not know the size ([Dobrev2006Searching], Cor. 2.4: "if the size of `G` is not
known"; [Dobrev2007Ring], Lemma 2). -/
def sizeUniform {tm : Timing} (alg : KnownAlgo tm) : Prop :=
  ∀ n n' D, alg.P n D = alg.P n' D

/-- The axes of the size-unknown scope: the variant's axes, with the agents' algorithms those of
`knowledge = none` (one protocol per size), which `assembleSizeUnknown` then restricts. -/
def sizeUnknownAxes (axes : BlackHoleAxes) : BlackHoleAxes := { axes with knowledge := .none }

/-- **The size-unknown scope model** of a variant: the model `assemble (sizeUnknownAxes axes)`
with the algorithms restricted to the size-uniform ones (`sizeUniform`), and the assumption pair
`("knowledge", "size-unknown")` appended.  Instances, goal, admitted instances and every measure
are those of the variant's model, read on the underlying algorithm. -/
noncomputable def assembleSizeUnknown (axes : BlackHoleAxes) (goal : BlackHoleGoal) : Model :=
  let M := assemble (sizeUnknownAxes axes) goal
  { assumptions := axesToAssumptions (sizeUnknownAxes axes) ++ [("knowledge", "size-unknown")]
    World := M.World
    Algo := {alg : KnownAlgo axes.timing // sizeUniform alg}
    goal := fun alg w => M.goal alg.1 w
    Solves := fun alg w => M.Solves alg.1 w
    admits := fun alg w => M.admits alg.1 w
    timeBounded := fun alg w => M.timeBounded alg.1 w
    team := M.team
    size := M.size
    edges := M.edges
    degree := M.degree
    diameter := M.diameter
    agents := fun alg => M.agents alg.1
    colours := fun alg => M.colours alg.1
    bits := fun alg w => M.bits alg.1 w
    time := fun alg w => M.time alg.1 w }

/-- The assumptions of the size-unknown scope model. -/
theorem assembleSizeUnknown_assumptions (axes : BlackHoleAxes) (goal : BlackHoleGoal) :
    (assembleSizeUnknown axes goal).assumptions =
      axesToAssumptions (sizeUnknownAxes axes) ++ [("knowledge", "size-unknown")] := rfl

/-- The protocol that waits forever (it reads neither `n` nor anything else). -/
def idleProto : (tm : Timing) → (D : ℕ) → ProtoT tm D
  | .async, D => (Protocol.mk (fun _ => 0) 0 (fun s v => (s, v.board, .wait)) : Protocol ℕ ℕ D)
  | .sync, D => (Papers.BlackHoleSyncModel.SProtocol.mk (fun _ => 0) 0
      (fun s v => (s, v.board, .wait)) : Papers.BlackHoleSyncModel.SProtocol ℕ ℕ D)

/-- A **constant algorithm**: the same protocol on every size, `k` agents. -/
def constAlgo (tm : Timing) (k : ℕ) : KnownAlgo tm where
  P _ D := idleProto tm D
  k := k

/-- **Size-uniform algorithms exist** (non-vacuity of `sizeUniform`). -/
theorem constAlgo_sizeUniform (tm : Timing) (k : ℕ) : sizeUniform (constAlgo tm k) :=
  fun _ _ _ => rfl

/-- The ring of three nodes, as an instance of each topology. -/
def someWorld : (t : Topology) → World t
  | .arbitrary => (GraphInst.mk 3 2 (ring 3 le_rfl 2 le_rfl) 0 (ring_noLoops _ _) (ring_twoConnected _ _)
      (fun _ => 0) : GraphInst)
  | .ring => (RingInst.mk 3 le_rfl (fun _ => 0) 0 (fun _ => 0) : RingInst)

/-- **Non-vacuity of the size-unknown scope** (APPROVAL #55): some size-uniform algorithm admits
some instance. -/
theorem assembleSizeUnknown_inhabited (axes : BlackHoleAxes) (goal : BlackHoleGoal) :
    ∃ alg : (assembleSizeUnknown axes goal).Algo, ∃ w : (assembleSizeUnknown axes goal).World,
      (assembleSizeUnknown axes goal).admits alg w :=
  ⟨⟨constAlgo axes.timing 1, constAlgo_sizeUniform _ _⟩, someWorld axes.topology,
    fun h => absurd h (by simp [sizeUnknownAxes])⟩

/-! ## A cut vertex other than the home base -/

/-- An instance with a **cut vertex other than the home base**: a simple connected port-labelled
graph on `n` nodes, a home base `h`, and a node `c ≠ h` such that some node `x ≠ c` is reachable
from `h` only through `c` (every walk from `h` to `x` passes through `c`), as in
[Dobrev2006Searching], Cor. 2.3 ("If `G` has a cut vertex different from the home base"). -/
structure CutInst where
  /-- the number of nodes -/
  n : ℕ
  /-- the bound on the number of ports -/
  D : ℕ
  /-- the graph -/
  G : PortGraph (Fin n) D
  /-- the home base -/
  h : Fin n
  /-- the graph is simple -/
  noLoops : NoLoops G
  /-- the graph is connected -/
  connected : ∀ x, Relation.ReflTransGen (Adj G) h x
  /-- the cut vertex -/
  c : Fin n
  /-- it is not the home base -/
  c_ne_h : c ≠ h
  /-- it separates the home base from some node -/
  cut : ∃ x, x ≠ c ∧ ¬ Relation.ReflTransGen (fun a a' => a ≠ c ∧ a' ≠ c ∧ Adj G a a') h x

/-- The axes of the cut-vertex scope: the variant's axes with the agents knowing `n`, arbitrary
graphs, and the black hole present from the start. -/
def cutAxes (axes : BlackHoleAxes) : BlackHoleAxes :=
  { axes with knowledge := .none, topology := .arbitrary, appearance := .initial }

/-- The protocol an algorithm runs on a cut-vertex instance, under the variant's marking. -/
def cutProto (axes : BlackHoleAxes) (alg : KnownAlgo axes.timing) (w : CutInst) :
    ProtoT axes.timing w.D :=
  marked axes.marking axes.timing alg.tokens (alg.P w.n w.D)

/-- `m` bounds the cost on a cut-vertex instance (the variant's `CostBoundWith`). -/
def cutCostBound (axes : BlackHoleAxes) (alg : KnownAlgo axes.timing) (w : CutInst) (m : ℕ) :
    Prop :=
  CostBoundWith axes.timing (coverGoal (cutAxes axes)) w.G w.h (cutProto axes alg w) alg.k m

/-- The cost on a cut-vertex instance: the least uniform bound, `0` when there is none. -/
noncomputable def cutCost (axes : BlackHoleAxes) (alg : KnownAlgo axes.timing) (w : CutInst) :
    ℕ := by
  classical
  exact if h : ∃ m, cutCostBound axes alg w m then Nat.find h else 0

/-- The algorithm **solves** a cut-vertex instance: wherever the black hole is (not on the home
base), the variant's goal is met (`SolvesWith`, with the flag `coverGoal` of the arbitrary-graph
variant: the covering walk for asynchronous agents). -/
def cutSolves (axes : BlackHoleAxes) (alg : KnownAlgo axes.timing) (w : CutInst) : Prop :=
  ∀ b, b ≠ w.h →
    SolvesWith axes.timing (coverGoal (cutAxes axes)) w.G w.h b (cutProto axes alg w) alg.k

/-- **The cut-vertex scope model** of a variant: the instances `CutInst`, the algorithms of agents
that know `n` (`KnownAlgo`), the variant's goal and cost, and the assumption pair
`("connectivity", "cut-vertex-not-home")` appended. -/
noncomputable def assembleCutVertex (axes : BlackHoleAxes) (_goal : BlackHoleGoal) : Model where
  assumptions := axesToAssumptions (cutAxes axes) ++ [("connectivity", "cut-vertex-not-home")]
  World := CutInst
  Algo := KnownAlgo axes.timing
  goal alg w := cutSolves axes alg w
  Solves alg w := cutSolves axes alg w
  timeBounded alg w := ∃ m, cutCostBound axes alg w m
  team _ := 0
  size w := w.n
  edges w := (∑ x, w.G.degree x) / 2
  degree w := Finset.univ.sup w.G.degree
  diameter w := graphDiameter (SimpleGraph.fromRel fun u v : Fin w.n =>
    ∃ p : Fin w.D, p.val < w.G.degree u ∧ w.G.nbr u p = v)
  agents alg := alg.k
  colours _ := 0
  bits _ _ := 0
  time alg w := cutCost axes alg w

/-- The assumptions of the cut-vertex scope model. -/
theorem assembleCutVertex_assumptions (axes : BlackHoleAxes) (goal : BlackHoleGoal) :
    (assembleCutVertex axes goal).assumptions =
      axesToAssumptions (cutAxes axes) ++ [("connectivity", "cut-vertex-not-home")] := rfl

/-- The **path** `0 – 1 – 2` on three nodes with ports `Fin 2`: node `1` has the ports `0 ↦ 0`
and `1 ↦ 2`, the end nodes the port `0` to node `1`. -/
def pathGraph3 : PortGraph (Fin 3) 2 where
  degree x := if x = 1 then 2 else 1
  degree_le x := by split_ifs <;> omega
  nbr x p := if x = 1 then (if p = 0 then 0 else 2) else 1
  nbr_inj := by decide
  rev x _ := if x = 2 then 1 else 0
  rev_valid := by decide
  rev_spec := by decide

/-- **A cut-vertex instance exists** (non-vacuity): the path `h – c – x` with `h = 0`, `c = 1`,
`x = 2`. -/
def pathCutInst : CutInst where
  n := 3
  D := 2
  G := pathGraph3
  h := 0
  noLoops := by unfold NoLoops pathGraph3; decide
  connected := by
    have h01 : Adj pathGraph3 0 1 := ⟨0, by decide, by decide⟩
    have h12 : Adj pathGraph3 1 2 := ⟨1, by decide, by decide⟩
    intro x
    fin_cases x
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single h01
    · exact (Relation.ReflTransGen.single h01).tail h12
  c := 1
  c_ne_h := by decide
  cut := by
    refine ⟨2, by decide, fun hr => ?_⟩
    -- every node reachable from `0` avoiding `1` is `0`
    have key : ∀ y, Relation.ReflTransGen
        (fun a a' => a ≠ (1 : Fin 3) ∧ a' ≠ 1 ∧ Adj pathGraph3 a a') 0 y → y = 0 := by
      intro y hy
      induction hy with
      | refl => rfl
      | tail _ hab ih =>
        subst ih
        obtain ⟨-, hb, p, hp, hpb⟩ := hab
        exfalso; apply hb; rw [← hpb]; rfl
    exact absurd (key 2 hr) (by decide)

/-- **Non-vacuity of the cut-vertex scope** (APPROVAL #55): every algorithm admits an instance;
in particular the instance type is not empty. -/
theorem assembleCutVertex_inhabited (axes : BlackHoleAxes) (goal : BlackHoleGoal) :
    ∃ alg : (assembleCutVertex axes goal).Algo, ∃ w : (assembleCutVertex axes goal).World,
      (assembleCutVertex axes goal).admits alg w :=
  ⟨constAlgo axes.timing 1, pathCutInst, trivial⟩

end MobilityMatters.Assemble.BlackHoleScopes
