module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.Map
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.Known

@[expose] public section

/-!
# The map input of the graph-agent engine (knowledge `map` and `known`)

Hub task #366 (engine finding GA-map; Step-1 contract of 5 Dec 2026, approved by the coordinator
on 6 Dec 2026: `map` = unanchored, `known` = anchored, ports and node names the instance's own;
leaf route, no edit of `Knowledge.lean` or `Compose.lean`).

Before this file no knowledge value gave a graph-agent program the graph or its ports
(`scripts/generate_models.py` read `map` and `known` as `none`).  This leaf adds, without editing
an engine file:

* `withMap M sel` — the generic transformer: the algorithm is a family `m ↦ A_m` of one team
  (`MapFamily`), and on the instance `w` the program `A_(sel w)` runs; every measure of the run is
  read on it, the map-free measures (`agents`, `colours`) on `base`.  Every `Model` field is
  forwarded explicitly, with a `rfl` lemma; `assumptions := M.assumptions`.
* `withGraphMap M inst` (knowledge `map`, selector `Map.mapOf`) and `withKnownMap M inst`
  (knowledge `known`, selector `Known.anchoredMapOf`, the map and the home base).

The generator step (2b) that routes the `map`/`known` variants through this leaf is the
coordinator's; no survey row is stated or restated here.  The decontamination `trees` model and
the row `team ≥ mcsNumber` (objective items 2-3 of the brief) are a separate follow-up, as ruled.

| source | Lean name | status |
|---|---|---|
| GA-map: the program is given the map (`map`) | `withMap`, `withGraphMap` | DEFINED |
| GA-map: the program is given the anchored map (`known`) | `withKnownMap` | DEFINED |
| contract: admission read on the map's program | `withMap_admits_iff`, `withGraphMap_admits_iff`, `withKnownMap_admits_iff` | PROVED |
| contract: team on an instance | `withMap_teamAt`, `withMap_teamAt_eq_team`, `withGraphMap_teamAt`, `withKnownMap_teamAt` | PROVED |
| contract: a map-free solution lifts (knowledge never hurts) | `withMap_const`, `withMap_const_solves_iff`, `withMap_const_admits_iff` | PROVED |
| sanity: the program depends on the instance only through its map | `withMap_run_eq` | PROVED |
| sanity: a program may be chosen per map | `withMap_solves_of_choice` | PROVED |
| sanity: `known` refines `map` (forget the home base) | `MapFamily.forgetHome`, `withKnownMap_forgetHome_solves_iff`, `withKnownMap_forgetHome_admits_iff` | PROVED |
-/

namespace MobilityMatters.Assemble.GraphAgents.WithMap

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge

/-! ## The model transformer -/

/-- **A program family indexed by the map** `m ↦ A_m`, with one team for all maps: the team is a
property of the algorithm (as `BoundedFamily` for a told bound).  `base` is the member the
map-free measures (`agents`, `colours`) are read on; every member has its team. -/
structure MapFamily (M : Model) (I : Type) where
  /-- the program run when the map is `m` -/
  run : I → M.Algo
  /-- the member the map-free measures are read on -/
  base : M.Algo
  /-- every member has the team of `base` -/
  agents_run : ∀ m, M.agents (run m) = M.agents base

/-- The constant family of a program that ignores the map. -/
def MapFamily.constant (M : Model) (I : Type) (a : M.Algo) : MapFamily M I :=
  ⟨fun _ => a, a, fun _ => rfl⟩

/-- **The model where the program is given the map `sel w`** of the instance `w` before the run.
The algorithm is a family `m ↦ A_m` with one team (`MapFamily`); on `w` the program `A_(sel w)`
runs, and every measure of the run is read on it.  The map is the true one, so the world is
that of `M`; the map is not an assumption (`assumptions := M.assumptions`).  Every field of
`Model` is forwarded explicitly. -/
def withMap (M : Model) {I : Type} (sel : M.World → I) : Model where
  assumptions := M.assumptions
  World := M.World
  Algo := MapFamily M I
  goal f w := M.goal (f.run (sel w)) w
  Solves f w := M.Solves (f.run (sel w)) w
  team w := M.team w
  size w := M.size w
  edges w := M.edges w
  degree w := M.degree w
  agents f := M.agents f.base
  colours f := M.colours f.base
  bits f w := M.bits (f.run (sel w)) w
  time f w := M.time (f.run (sel w)) w
  cost f w := M.cost (f.run (sel w)) w
  admits f w := M.admits (f.run (sel w)) w
  timeBounded f w := M.timeBounded (f.run (sel w)) w
  teamAt f w := M.teamAt (f.run (sel w)) w
  coloursAt f w := M.coloursAt (f.run (sel w)) w
  diameter w := M.diameter w
  minLabel w := M.minLabel w
  labelSpace w := M.labelSpace w
  startDistance w := M.startDistance w
  knownBound w := M.knownBound w
  realParam p w := M.realParam p w
  moves f w := M.moves (f.run (sel w)) w
  movesBounded f w := M.movesBounded (f.run (sel w)) w

section withMap

variable (M : Model) {I : Type} (sel : M.World → I)

@[simp] theorem withMap_assumptions : (withMap M sel).assumptions = M.assumptions := rfl
@[simp] theorem withMap_goal (f : MapFamily M I) (w : M.World) :
    (withMap M sel).goal f w = M.goal (f.run (sel w)) w := rfl
@[simp] theorem withMap_solves (f : MapFamily M I) (w : M.World) :
    (withMap M sel).Solves f w ↔ M.Solves (f.run (sel w)) w := Iff.rfl
@[simp] theorem withMap_team (w : M.World) : (withMap M sel).team w = M.team w := rfl
@[simp] theorem withMap_size (w : M.World) : (withMap M sel).size w = M.size w := rfl
@[simp] theorem withMap_edges (w : M.World) : (withMap M sel).edges w = M.edges w := rfl
@[simp] theorem withMap_degree (w : M.World) : (withMap M sel).degree w = M.degree w := rfl
@[simp] theorem withMap_agents (f : MapFamily M I) :
    (withMap M sel).agents f = M.agents f.base := rfl
/-- The team of the family is the team of each of its members. -/
theorem withMap_agents_at (f : MapFamily M I) (m : I) :
    (withMap M sel).agents f = M.agents (f.run m) := (f.agents_run m).symm
@[simp] theorem withMap_colours (f : MapFamily M I) :
    (withMap M sel).colours f = M.colours f.base := rfl
@[simp] theorem withMap_bits (f : MapFamily M I) (w : M.World) :
    (withMap M sel).bits f w = M.bits (f.run (sel w)) w := rfl
@[simp] theorem withMap_time (f : MapFamily M I) (w : M.World) :
    (withMap M sel).time f w = M.time (f.run (sel w)) w := rfl
@[simp] theorem withMap_cost (f : MapFamily M I) (w : M.World) :
    (withMap M sel).cost f w = M.cost (f.run (sel w)) w := rfl
/-- **Admission** (contract item `withMap_admits_iff`): the family is admitted on `w` exactly when
the program it runs on the map of `w` is. -/
@[simp] theorem withMap_admits_iff (f : MapFamily M I) (w : M.World) :
    (withMap M sel).admits f w ↔ M.admits (f.run (sel w)) w := Iff.rfl
@[simp] theorem withMap_timeBounded (f : MapFamily M I) (w : M.World) :
    (withMap M sel).timeBounded f w ↔ M.timeBounded (f.run (sel w)) w := Iff.rfl
/-- **The team on an instance** (contract item `withMap_teamAt`): read on the program run on the
map of the instance. -/
@[simp] theorem withMap_teamAt (f : MapFamily M I) (w : M.World) :
    (withMap M sel).teamAt f w = M.teamAt (f.run (sel w)) w := rfl
@[simp] theorem withMap_coloursAt (f : MapFamily M I) (w : M.World) :
    (withMap M sel).coloursAt f w = M.coloursAt (f.run (sel w)) w := rfl
@[simp] theorem withMap_diameter (w : M.World) : (withMap M sel).diameter w = M.diameter w := rfl
@[simp] theorem withMap_minLabel (w : M.World) : (withMap M sel).minLabel w = M.minLabel w := rfl
@[simp] theorem withMap_labelSpace (w : M.World) :
    (withMap M sel).labelSpace w = M.labelSpace w := rfl
@[simp] theorem withMap_startDistance (w : M.World) :
    (withMap M sel).startDistance w = M.startDistance w := rfl
@[simp] theorem withMap_knownBound (w : M.World) :
    (withMap M sel).knownBound w = M.knownBound w := rfl
@[simp] theorem withMap_realParam (p : RealParam) (w : M.World) :
    (withMap M sel).realParam p w = M.realParam p w := rfl
@[simp] theorem withMap_moves (f : MapFamily M I) (w : M.World) :
    (withMap M sel).moves f w = M.moves (f.run (sel w)) w := rfl
@[simp] theorem withMap_movesBounded (f : MapFamily M I) (w : M.World) :
    (withMap M sel).movesBounded f w ↔ M.movesBounded (f.run (sel w)) w := Iff.rfl

/-- The team on an instance of a teamed model (`teamAt = team`, every composed graph-agent
model, `composeT_teamAt`) stays the instance's team under the map. -/
theorem withMap_teamAt_eq_team (h : ∀ a w, M.teamAt a w = M.team w) (f : MapFamily M I)
    (w : M.World) : (withMap M sel).teamAt f w = (withMap M sel).team w := h _ _

/-- **Knowledge never hurts** (contract item `withMap_const`): the constant family of a program
solves exactly where the program does. -/
theorem withMap_const_solves_iff (a : M.Algo) (w : M.World) :
    (withMap M sel).Solves (MapFamily.constant M I a) w ↔ M.Solves a w := Iff.rfl

/-- The constant family is admitted exactly where the program is. -/
theorem withMap_const_admits_iff (a : M.Algo) (w : M.World) :
    (withMap M sel).admits (MapFamily.constant M I a) w ↔ M.admits a w := Iff.rfl

/-- **`withMap_const`**: every map-free solution is a solution with the map, with the same team,
colours, memory, time and moves on every instance. -/
theorem withMap_const (a : M.Algo) (h : ∀ w, M.admits a w → M.Solves a w) :
    ∀ w, (withMap M sel).admits (MapFamily.constant M I a) w →
      (withMap M sel).Solves (MapFamily.constant M I a) w := h

/-- **The program depends on the instance only through its map**: two instances with the same
map run the same program. -/
theorem withMap_run_eq (f : MapFamily M I) (w w' : M.World) (h : sel w = sel w') :
    f.run (sel w) = f.run (sel w') := by rw [h]

/-- **The map is informative**: for every assignment `g` of programs to maps of one team, the
family `g` runs `g (sel w)` on `w`, so a program may be chosen per map. -/
theorem withMap_solves_of_choice (g : I → M.Algo) (b : M.Algo) (hg : ∀ m, M.agents (g m) = M.agents b)
    (w : M.World) (h : M.Solves (g (sel w)) w) :
    (withMap M sel).Solves ⟨g, b, hg⟩ w := h

end withMap

/-! ## Graph readings -/

/-- **Knowledge `map`** over a graph-agent model `M` whose instances are read by `inst` (`id` for the
composed builders): the program is given the unanchored map `mapOf` (graph and ports). -/
def withGraphMap (M : Model) (inst : M.World → GraphAgentInstance) : Model :=
  withMap M fun w => Map.mapOf (inst w)

/-- **Knowledge `known`** over a graph-agent model `M`: the program is given the anchored map
`anchoredMapOf` (graph, ports and home base). -/
def withKnownMap (M : Model) (inst : M.World → GraphAgentInstance) : Model :=
  withMap M fun w => Known.anchoredMapOf (inst w)

@[simp] theorem withGraphMap_assumptions (M : Model) (inst : M.World → GraphAgentInstance) :
    (withGraphMap M inst).assumptions = M.assumptions := rfl
@[simp] theorem withKnownMap_assumptions (M : Model) (inst : M.World → GraphAgentInstance) :
    (withKnownMap M inst).assumptions = M.assumptions := rfl

/-- The team on an instance `w` in the `map` model: for every family `f` of programs indexed by the unanchored map, it is the `teamAt` of the program `f.run (Map.mapOf (inst w))` on `w`, in `M`. Holds by `rfl` (the `withGraphMap` instance of `withMap_teamAt`). -/
theorem withGraphMap_teamAt (M : Model) (inst : M.World → GraphAgentInstance)
    (f : MapFamily M Map.MapInput) (w : M.World) :
    (withGraphMap M inst).teamAt f w = M.teamAt (f.run (Map.mapOf (inst w))) w := rfl
/-- The team on an instance `w` in the `known` model: for every family `f` of programs indexed by the anchored map (graph, ports and home base), it is the `teamAt` of the program `f.run (Known.anchoredMapOf (inst w))` on `w`, in `M`. Holds by `rfl`. -/
theorem withKnownMap_teamAt (M : Model) (inst : M.World → GraphAgentInstance)
    (f : MapFamily M Known.AnchoredMap) (w : M.World) :
    (withKnownMap M inst).teamAt f w = M.teamAt (f.run (Known.anchoredMapOf (inst w))) w := rfl

/-- Admission in the `map` model: the family `f` is admitted on `w` exactly when the program `f.run (Map.mapOf (inst w))` it runs on the map of `w` is admitted on `w` in `M`. Holds by `Iff.rfl`. -/
theorem withGraphMap_admits_iff (M : Model) (inst : M.World → GraphAgentInstance)
    (f : MapFamily M Map.MapInput) (w : M.World) :
    (withGraphMap M inst).admits f w ↔ M.admits (f.run (Map.mapOf (inst w))) w := Iff.rfl
/-- Admission in the `known` model: the family `f` is admitted on `w` exactly when the program `f.run (Known.anchoredMapOf (inst w))` it runs on the anchored map of `w` is admitted on `w` in `M`. Holds by `Iff.rfl`. -/
theorem withKnownMap_admits_iff (M : Model) (inst : M.World → GraphAgentInstance)
    (f : MapFamily M Known.AnchoredMap) (w : M.World) :
    (withKnownMap M inst).admits f w ↔ M.admits (f.run (Known.anchoredMapOf (inst w))) w := Iff.rfl

/-- **The anchored map refines the map**: a program that reads only the graph is a program of
`known`; the `known` model admits and solves with it exactly as the `map` model does. -/
def MapFamily.forgetHome {M : Model} (f : MapFamily M Map.MapInput) : MapFamily M Known.AnchoredMap :=
  ⟨fun m => f.run m.map, f.base, fun m => f.agents_run m.map⟩

/-- A `map` family `f`, viewed in `known` by forgetting the home base (`f.forgetHome`), solves `w` in `withKnownMap M inst` exactly when `f` solves `w` in `withGraphMap M inst`. Holds by `Iff.rfl`. -/
theorem withKnownMap_forgetHome_solves_iff (M : Model) (inst : M.World → GraphAgentInstance)
    (f : MapFamily M Map.MapInput) (w : M.World) :
    (withKnownMap M inst).Solves f.forgetHome w ↔ (withGraphMap M inst).Solves f w := Iff.rfl

/-- A `map` family `f`, viewed in `known` by forgetting the home base (`f.forgetHome`), is admitted on `w` in `withKnownMap M inst` exactly when `f` is admitted on `w` in `withGraphMap M inst`. Holds by `Iff.rfl`. -/
theorem withKnownMap_forgetHome_admits_iff (M : Model) (inst : M.World → GraphAgentInstance)
    (f : MapFamily M Map.MapInput) (w : M.World) :
    (withKnownMap M inst).admits f.forgetHome w ↔ (withGraphMap M inst).admits f w := Iff.rfl

end MobilityMatters.Assemble.GraphAgents.WithMap
