module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Framework

@[expose] public section

/-!
# The assembler of the family `energy-delivery`

Following `DESIGN.md` (layer 2), the model of a variant is *assembled* from the values of its
axes:

```
assemble : EDAxes → EDGoal → Formalization.Model
```

The family (`data/problems/exploration/energy-delivery.json`, statement): `k` **agents** start
at nodes of a connected undirected **graph** `G` with `n` nodes, whose edges have positive
**weights** (lengths). Agent `i` has a **budget** `B_i`: it can travel a total distance of at
most `B_i`, also along parts of edges. A **message** lies at the **source** node `v_s` and must
reach the **target** node `v_t`; an agent can pick it up where it is, carry it, and drop it
anywhere (at a node or inside an edge). A **planner** that knows everything computes a
**schedule**. **Time** is the planner's running time; the **budget factor** `γ` is that of a
planner that either correctly reports that no schedule exists or finds one in which every
agent may travel `γ B_i` (resource augmentation).

## What is assembled

* **Instance** (`EInstance`): the graph on `Fin n`, the weights (`Sym2 (Fin n) → ℝ`), the team
  `k`, the start nodes, the budgets, the source and the target. It is well formed (`InstanceOk`)
  when `G` is connected, every edge has a positive weight, every budget is positive, `k ≥ 1`,
  the budgets are equal when the variant says `uniform`, and `G` is in the variant's class:
  `arbitrary`; `planar` (`IsPlanar`: a straight-line drawing without crossings, which by
  Fáry's theorem is planarity); `path` (`IsPath`).
* **Points** (`Pt`): a node, or a point inside the edge `u – v` at distance `t` from `u`
  (`0 < t < wt(u, v)`). The distance between two points (`pdist`) is the length of a shortest
  route along the graph: through the ends of their edges, with the node distance `ndist` the
  least weight of a walk, or directly along a common edge.
* **Schedule** (`Schedule`): a list of **legs**: agent `i` picks the message up at `x` and
  drops it at `y`. It is **feasible within the factor `γ`** (`Feasible`) when the legs chain
  from the source to the target (the first pick-up at `v_s`, each pick-up where the previous
  drop was, the last drop at `v_t`; no leg when `v_s = v_t`), every point is a point of the
  graph, and every agent's **itinerary** -- its start node, then the pick-up and drop points of
  its legs, in order -- has length at most `γ B_i`. Agents may wait, so an itinerary of that
  length can always be timed to fit the order of the legs; and every physical schedule gives
  such a list, in the order in which the message is handed over.
* **Algorithm** (`EPlanner`): a budget factor `γ ≥ 1` and a planner, a function from instances
  to an optional schedule. It **solves** an instance when the instance is well formed, it
  answers `none` only if no schedule is feasible within the budgets, and every schedule it
  returns is feasible within `γ` times the budgets. An exact planner has `γ = 1`.
* **Measures**: `cost` is the budget factor `γ`. The planner's **running time is not
  modelled** (there is no model of computation here): `time` is `0` and `timeBounded` is
  `False`, so that no time upper bound (`O(k)`, polynomial) can be proved by the junk value,
  and the rows that state one stay open. `bits` and `colours` are `0` (not recorded by the
  survey). `team` is `k`, the instance's (`agents` is `0`, `teamAt` reads the instance).
-/

namespace MobilityMatters.Assemble.EnergyDelivery

open MobilityMatters.Formalization

/-! ## The axes -/

/-- The axis `budgets`. -/
inductive Budgets where
  | individual
  | uniform
  deriving DecidableEq, Repr

/-- The axis `direction`: only `undirected`. -/
inductive Direction where
  | undirected
  deriving DecidableEq, Repr

/-- The axis `dynamics`: only `static`. -/
inductive Dynamics where
  | static
  deriving DecidableEq, Repr

/-- The axis `graph`. -/
inductive GraphClass where
  | arbitrary
  | planar
  | path
  deriving DecidableEq, Repr

/-- The id of the value of `graph`, as the survey writes it. -/
def GraphClass.id : GraphClass → String
  | .arbitrary => "arbitrary"
  | .planar => "planar"
  | .path => "path"

/-- The **axes** of a variant of the family. -/
structure EDAxes where
  budgets : Budgets := .individual
  direction : Direction := .undirected
  dynamics : Dynamics := .static
  graph : GraphClass := .arbitrary

/-- The **goal** of the family: delivery. -/
inductive EDGoal where
  | delivery
  deriving DecidableEq, Repr

/-- The goal of the family `energy-delivery`. -/
def deliveryGoal : EDGoal := .delivery

/-- The **assumptions** of a variant, as the survey writes them, in alphabetical order: the
budgets when they are `uniform`, the direction, the dynamics, the graph class when it is not
`arbitrary`. -/
def axesToAssumptions (ax : EDAxes) : Assumptions :=
  (if ax.budgets = .uniform then [("budgets", "uniform")] else []) ++
    [("direction", "undirected"), ("dynamics", "static")] ++
    (if ax.graph = .arbitrary then [] else [("graph", ax.graph.id)])

/-! ## Instances -/

/-- An **instance**: the weighted graph, the agents (start nodes, budgets), source, target. -/
structure EInstance where
  n : ℕ
  G : SimpleGraph (Fin n)
  wt : Sym2 (Fin n) → ℝ
  k : ℕ
  start : Fin k → Fin n
  budget : Fin k → ℝ
  src : Fin n
  tgt : Fin n

/-- A **path**: the nodes can be listed so that two nodes are adjacent exactly when they are
consecutive. -/
def IsPath {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n ≃ Fin n, ∀ u v, G.Adj u v ↔ ((f u).val + 1 = (f v).val ∨ (f v).val + 1 = (f u).val)

/-- A **planar** graph: it has a straight-line drawing in the plane, nodes at distinct points,
in which two distinct edges meet only at common end points (Fáry's theorem: every planar graph
has one). -/
def IsPlanar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p : Fin n → ℝ × ℝ, Function.Injective p ∧ ∀ u v x y, G.Adj u v → G.Adj x y →
    s(u, v) ≠ s(x, y) →
      segment ℝ (p u) (p v) ∩ segment ℝ (p x) (p y) ⊆ ({p u, p v} : Set (ℝ × ℝ)) ∩ {p x, p y}

/-- The graph is in the class of the axis. -/
def GraphClass.holds : GraphClass → {n : ℕ} → SimpleGraph (Fin n) → Prop
  | .arbitrary, _, _ => True
  | .planar, _, G => IsPlanar G
  | .path, _, G => IsPath G

/-- A **well-formed** instance of the variant. -/
def InstanceOk (ax : EDAxes) (w : EInstance) : Prop :=
  w.G.Connected ∧ (∀ e ∈ w.G.edgeSet, 0 < w.wt e) ∧ (∀ i, 0 < w.budget i) ∧ 1 ≤ w.k ∧
    (ax.budgets = .uniform → ∀ i j, w.budget i = w.budget j) ∧ ax.graph.holds w.G

/-! ## Points and distances -/

/-- A **point** of the graph: a node, or the point inside the edge `u – v` at distance `t`
from `u`. -/
inductive Pt (n : ℕ) where
  | node (v : Fin n)
  | inner (u v : Fin n) (t : ℝ)

/-- The point is a point of the graph. -/
def Pt.Valid (w : EInstance) : Pt w.n → Prop
  | .node _ => True
  | .inner u v t => w.G.Adj u v ∧ 0 < t ∧ t < w.wt s(u, v)

/-- The **node distance**: the least weight of a walk. -/
noncomputable def ndist (w : EInstance) (u v : Fin w.n) : ℝ :=
  ⨅ p : w.G.Walk u v, (p.edges.map w.wt).sum

/-- The ends of the edge (or the node) a point lies on, with the distance to each. -/
def ends (w : EInstance) : Pt w.n → List (Fin w.n × ℝ)
  | .node v => [(v, 0)]
  | .inner u v t => [(u, t), (v, w.wt s(u, v) - t)]

/-- The least element of a list of reals (`0` for the empty list). -/
noncomputable def minList : List ℝ → ℝ
  | [] => 0
  | a :: l => l.foldl min a

/-- The **distance** between two points: the shortest route along the graph, through the ends
of their edges, or directly along a common edge. -/
noncomputable def pdist (w : EInstance) (x y : Pt w.n) : ℝ :=
  minList ((((ends w x).product (ends w y)).map fun ab => ab.1.2 + ndist w ab.1.1 ab.2.1 + ab.2.2) ++
    match x, y with
    | .inner u v t, .inner u' v' t' =>
        if u = u' ∧ v = v' then [|t - t'|]
        else if u = v' ∧ v = u' then [|t - (w.wt s(u, v) - t')|] else []
    | _, _ => [])

/-! ## Schedules -/

/-- A **leg**: the agent picks the message up at `pick` and drops it at `drop`. -/
structure Leg (n k : ℕ) where
  agent : Fin k
  pick : Pt n
  drop : Pt n

/-- A **schedule**: the legs, in the order in which the message travels. -/
abbrev Schedule (n k : ℕ) := List (Leg n k)

/-- The legs chain from the point `p` to the target. -/
def ChainFrom (w : EInstance) : Pt w.n → Schedule w.n w.k → Prop
  | p, [] => p = .node w.tgt
  | p, l :: S => l.pick = p ∧ ChainFrom w l.drop S

/-- The length of a route through a list of points. -/
noncomputable def routeLen (w : EInstance) : List (Pt w.n) → ℝ
  | a :: b :: l => pdist w a b + routeLen w (b :: l)
  | _ => 0

/-- The **itinerary** of agent `i`: its start node, then the pick-up and drop points of its
legs, in order. -/
def itinerary (w : EInstance) (S : Schedule w.n w.k) (i : Fin w.k) : List (Pt w.n) :=
  .node (w.start i) :: (S.filter fun l => l.agent = i).flatMap fun l => [l.pick, l.drop]

/-- The schedule is **feasible within the factor `γ`**. -/
def Feasible (w : EInstance) (γ : ℝ) (S : Schedule w.n w.k) : Prop :=
  ChainFrom w (.node w.src) S ∧ (∀ l ∈ S, l.pick.Valid w ∧ l.drop.Valid w) ∧
    ∀ i, routeLen w (itinerary w S i) ≤ γ * w.budget i

/-! ## Planners and the model -/

/-- A **planner**: its budget factor and its answer on every instance. -/
structure EPlanner where
  factor : ℝ
  one_le : 1 ≤ factor
  plan : (w : EInstance) → Option (Schedule w.n w.k)

/-- **The planner solves the instance**: the instance is well formed; the planner answers
`none` only when no schedule is feasible within the budgets, and every schedule it returns is
feasible within the factor. -/
def ESolves (ax : EDAxes) (alg : EPlanner) (w : EInstance) : Prop :=
  InstanceOk ax w ∧ (alg.plan w = none → ¬ ∃ S, Feasible w 1 S) ∧
    ∀ S, alg.plan w = some S → Feasible w alg.factor S

/-- The **assembled model** of a variant. -/
noncomputable def assemble (ax : EDAxes) (_goal : EDGoal) : Model where
  assumptions := axesToAssumptions ax
  World := EInstance
  Algo := EPlanner
  goal alg w := ESolves ax alg w
  Solves alg w := ESolves ax alg w
  team w := w.k
  size w := w.n
  edges w := Nat.card w.G.edgeSet
  degree w := w.n - 1
  -- the **diameter** of the graph `G` (6 Nov 2026), the parameter `D` of the survey's bounds
  diameter w := graphDiameter w.G
  agents _ := 0
  colours _ := 0
  bits _ _ := 0
  time _ _ := 0
  cost alg _ := alg.factor
  admits _ w := InstanceOk ax w
  timeBounded _ _ := False
  teamAt _ w := w.k

/-- The assembled model carries the assumptions of the variant. -/
theorem assemble_assumptions (ax : EDAxes) (g : EDGoal) :
    (assemble ax g).assumptions = axesToAssumptions ax := rfl

end MobilityMatters.Assemble.EnergyDelivery
