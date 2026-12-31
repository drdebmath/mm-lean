module

public import MobilityMatters.Survey.CollisionFreeExploration.Proofs
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.CollisionFreeExploration.Models.LabelledTrees
public import MobilityMatters.Survey.CollisionFreeExploration.Models.MapGraphs
public import MobilityMatters.Survey.CollisionFreeExploration.Models.MapTrees
public import MobilityMatters.Formalization.Claims.CollisionFreeExploration.TwoPresencePebblesBipartite
public import MobilityMatters.Formalization.Claims.CollisionFreeExploration.MapTrees
public import MobilityMatters.Formalization.Claims.CollisionFreeExploration.LabelledTrees
public import MobilityMatters.Formalization.Claims.CollisionFreeExploration.MapGraphs
public import MobilityMatters.Formalization.Claims.CollisionFreeExploration.TwoPresencePebbles

@[expose] public section

/-!
# The pilot of option A: `collision-free-exploration` in the shapes `…T`

Lane L1 of `proof/team-from-instance-plan.md`.  The assembler `Assemble/CollisionFree.lean` is
already of option A: an algorithm is one rule `act : Know → List View → CFAction` for every team,
told only what the knowledge axis says (`Know`: a bound on `n`, or a map), and the instance
carries the team `k` (`team w := w.1.k`, `agents _ := 0`).  The only change it needed is the
field `teamAt _ w := w.1.k` (`assemble_teamAt`).

This pilot stated by hand the shapes now emitted by the generator for this family:

* **`ClaimsT`** states every row of the family (`Claims.collision_free_exploration`) in the new
  shapes, name for name: `Claim ↦ ClaimT`, `Question ↦ QuestionT`,
  `NeedsOmegaTime ↦ NeedsOmegaTimeT` (with the growth clause), `ThetaBoundTime ↦
  ThetaBoundTimeT`, uniform pebble lower bounds, and the inline worst-case time bound with `admits`.
* **The nine proved rows** (three impossibilities, each recorded as a lower bound and as the
  optimality of the colours and of the time) hold in the new shapes; the transfer is
  `QuestionT_finite_iff_Question`, which holds in **every** model, so each new row is equivalent to
  its old one (`…_iff`).
* **The team-class reading is checked**: each impossibility holds on the team class `exact 2`
  (`…_exactTwo`), and the class is met (`…_metTwo`: an admissible algorithm solves an admitted
  instance of team `2`), so the rows are not vacuous.  For `anonymous-no-bound`, whose instances
  have every team `2 ≤ k ≤ n`, the class `exact 2` is a proper sub-family, and the failing ring
  has team `2` (`ring_fails_two`).
* **`NeedsAgents` is not the reading of these rows**: "at least three agents" holds in the
  two-agent variants only because the teams `0` and `1` have no instance, and its non-vacuity
  witness `NeedsAgents.Met` fails (`twoPresence_needsAgents_three`,
  `twoPresence_not_needsAgents_met`).  So the generator must emit `QuestionT` (team class
  `finite`, or `exact 2`), never `NeedsAgents`, for these rows.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TeamShapes

open MobilityMatters.Formalization
open MobilityMatters.Assemble.CollisionFree hiding Covers
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.Proofs

/-! ## The rows in the shapes `…T` -/

namespace ClaimsT

open Claims.collision_free_exploration

/-- The `map_trees` row in the `…T` shape. The hypothesis says `M` is a model for the
`map_trees` variant (`assumptions_map_trees`); the conclusion is `ClaimT M` with the team
class, the colour bound and the memory bound all `Bound.finite` (no restriction beyond
finiteness) and the time bound `Bound.atMost (fun w => M.size w * M.degree w)`, i.e. at most
`size * degree` on every instance `w`. -/
def obligation_Czyzowicz2017Collisionfree_map_trees_0 (M : Model)
    (_ : M.assumptions = assumptions_map_trees) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.finite)
    (Bound.atMost (fun w => (M.size w * M.degree w)))

/-- The lower-bound `map_trees` row, as the `Claims.collision_free_exploration` obligation of
the same name applied to `M` and `h`. The hypothesis `h` records that `M` is a model for the
`map_trees` variant (`assumptions_map_trees`); no new shape is stated here, so the conclusion
is exactly that pre-existing obligation. -/
def obligation_lb_Czyzowicz2017Collisionfree_map_trees_0 (M : Model)
    (h : M.assumptions = assumptions_map_trees) : Prop :=
  Claims.collision_free_exploration.obligation_lb_Czyzowicz2017Collisionfree_map_trees_0 M h

/-- The optimal-time `map_trees` row, as the `Claims.collision_free_exploration` obligation of
the same name applied to `M` and `h`. The hypothesis `h` records that `M` is a model for the
`map_trees` variant (`assumptions_map_trees`); no new shape is stated here, so the conclusion
is exactly that pre-existing obligation. -/
def obligation_optimal_time_map_trees (M : Model)
    (h : M.assumptions = assumptions_map_trees) : Prop :=
  Claims.collision_free_exploration.obligation_optimal_time_map_trees M h

/-- The `map_graphs` row in the `…T` shape. The hypothesis says `M` is a model for the
`map_graphs` variant (`assumptions_map_graphs`); the conclusion is `ClaimT M` with all four
bounds — team class, colours, memory and time — `Bound.finite`, i.e. finiteness only, with no
quantitative bound on any of them. -/
def obligation_Czyzowicz2017Collisionfree_map_graphs_0 (M : Model)
    (_ : M.assumptions = assumptions_map_graphs) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)

/-- The `labelled_trees` row in the `…T` shape. The hypothesis says `M` is a model for the
`labelled_trees` variant (`assumptions_labelled_trees`); the conclusion is `ClaimT M` with the
team class, the colour bound and the memory bound all `Bound.finite`, and the time bound
`Bound.bigO (fun w => M.size w ^ 2)`, i.e. time at most a constant multiple of `size ^ 2` (plus
that constant) on every instance `w`. -/
def obligation_Czyzowicz2017Collisionfree_labelled_trees_0 (M : Model)
    (_ : M.assumptions = assumptions_labelled_trees) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w ^ 2)))

/-- The lower-bound `labelled_trees` row. The hypothesis says `M` is a model for the
`labelled_trees` variant (`assumptions_labelled_trees`); the conclusion is
`NeedsOmegaTimeT M (fun w => M.size w ^ 2)`: every algorithm solving every admitted instance
has, for some `c > 0` and every `N`, an admitted instance with `N ≤ size ^ 2` whose time is
unbounded or at least `size ^ 2 / c` in the sense `size ^ 2 ≤ c * time + c`. -/
def obligation_lb_Czyzowicz2017Collisionfree_labelled_trees_0 (M : Model)
    (_ : M.assumptions = assumptions_labelled_trees) : Prop :=
  NeedsOmegaTimeT M (fun w => (M.size w ^ 2))

/-- The optimal-time `labelled_trees` row. The hypothesis says `M` is a model for the
`labelled_trees` variant (`assumptions_labelled_trees`); the conclusion is
`ThetaBoundTimeT M` with team class, colours and memory `Bound.finite`, time upper bound
`Bound.bigO (fun w => M.size w ^ 2)` and matching `Ω` function `fun w => M.size w ^ 2` — the
conjunction of the upper-bound `ClaimT` and the `NeedsOmegaTimeT` lower bound for `size ^ 2`. -/
def obligation_optimal_time_labelled_trees (M : Model)
    (_ : M.assumptions = assumptions_labelled_trees) : Prop :=
  ThetaBoundTimeT M (Bound.finite) (Bound.finite) (Bound.finite)
    (Bound.bigO (fun w => (M.size w ^ 2))) (fun w => (M.size w ^ 2))

/-- The `labelled` row in the `…T` shape. The hypothesis says `M` is a model for the
`labelled` variant (`assumptions_labelled`); the conclusion is `ClaimT M` with the team class,
the colour bound and the memory bound all `Bound.finite`, and the time bound
`Bound.bigO (fun w => (M.size w ^ 5) * Nat.log2 (M.size w))`, i.e. time at most a constant
multiple of `size ^ 5 * log₂ size` (plus that constant) on every instance `w`. -/
def obligation_Czyzowicz2017Collisionfree_labelled_0 (M : Model)
    (_ : M.assumptions = assumptions_labelled) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.finite)
    (Bound.bigO (fun w => ((M.size w ^ 5) * Nat.log2 (M.size w))))

/-- The lower-bound `labelled` row. The hypothesis says `M` is a model for the `labelled`
variant (`assumptions_labelled`); the conclusion is
`NeedsOmegaTimeT M (fun w => M.size w ^ 2)`: every algorithm solving every admitted instance
has, for some `c > 0` and every `N`, an admitted instance with `N ≤ size ^ 2` whose time is
unbounded or at least `size ^ 2 / c` in the sense `size ^ 2 ≤ c * time + c`. -/
def obligation_lb_Czyzowicz2017Collisionfree_labelled_0 (M : Model)
    (_ : M.assumptions = assumptions_labelled) : Prop :=
  NeedsOmegaTimeT M (fun w => (M.size w ^ 2))

/-- The lower-bound `anonymous_no_bound` row in the `…T` shape. The hypothesis says `M` is a
model for the `anonymous_no_bound` variant (`assumptions_anonymous_no_bound`); the conclusion
is `QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite`, i.e. the negation of a
`ClaimT` with all four bounds (team class, colours, memory, time) `Bound.finite`: no algorithm
meets the goal on all admitted instances even with finiteness the only restriction. -/
def obligation_lb_Bhagat2025Deterministic_anonymous_no_bound_0 (M : Model)
    (_ : M.assumptions = assumptions_anonymous_no_bound) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

/-- The optimal-colours `anonymous_no_bound` row in the `…T` shape. The hypothesis says `M`
is a model for the `anonymous_no_bound` variant (`assumptions_anonymous_no_bound`); the
conclusion is `QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite`, i.e. the
negation of a `ClaimT` with all four bounds (team class, colours, memory, time)
`Bound.finite`. It is stated with the same `QuestionT` form as the other
`anonymous_no_bound` rows below. -/
def obligation_optimal_colours_anonymous_no_bound (M : Model)
    (_ : M.assumptions = assumptions_anonymous_no_bound) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

/-- The optimal-time `anonymous_no_bound` row in the `…T` shape. The hypothesis says `M` is a
model for the `anonymous_no_bound` variant (`assumptions_anonymous_no_bound`); the conclusion
is `QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite`, i.e. the negation of a
`ClaimT` with all four bounds (team class, colours, memory, time) `Bound.finite`. It is
stated with the same `QuestionT` form as the other `anonymous_no_bound` rows above. -/
def obligation_optimal_time_anonymous_no_bound (M : Model)
    (_ : M.assumptions = assumptions_anonymous_no_bound) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

/-- The `two_radius_2` row in the `…T` shape. The hypothesis says `M` is a model for the `two_radius_2` variant (`assumptions_two_radius_2`); the conclusion is `ClaimT M` with all four bounds — team class, colours, memory and time — `Bound.finite`, i.e. finiteness only, with no quantitative bound on any of them. -/
def obligation_Bhagat2025Deterministic_two_radius_2_0 (M : Model)
    (_ : M.assumptions = assumptions_two_radius_2) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)

/-- The second `two_radius_2` row in the `…T` shape. The hypothesis says `M` is a model for the `two_radius_2` variant (`assumptions_two_radius_2`); the conclusion is `ClaimT M` with all four bounds — team class, colours, memory and time — `Bound.finite`, i.e. finiteness only, with no quantitative bound on any of them. -/
def obligation_Papin2026Deterministic_two_radius_2_1 (M : Model)
    (_ : M.assumptions = assumptions_two_radius_2) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)

/-- The agent slot `atMost 2` is now a team class; on the variant (team `two`) it covers every
admitted instance (`open_two_radius_2_0_iff_finite`). -/
def open_two_radius_2_collision_free_exploration_0 (M : Model)
    (_ : M.assumptions = assumptions_two_radius_2) : Prop :=
  QuestionT M (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite Bound.finite

/-- The lower-bound `two_radius_1` row in the `…T` shape. The hypothesis says `M` is a model for the `two_radius_1` variant (`assumptions_two_radius_1`); the conclusion is `QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite`, i.e. the negation of a `ClaimT` with all four bounds (team class, colours, memory, time) `Bound.finite`: no algorithm meets the goal on all admitted instances even with finiteness the only restriction. -/
def obligation_lb_Bhagat2025Deterministic_two_radius_1_0 (M : Model)
    (_ : M.assumptions = assumptions_two_radius_1) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

/-- The optimal-colours `two_radius_1` row in the `…T` shape. The hypothesis says `M` is a model for the `two_radius_1` variant (`assumptions_two_radius_1`); the conclusion is `QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite`, i.e. the negation of a `ClaimT` with all four bounds (team class, colours, memory, time) `Bound.finite`. It is stated with the same `QuestionT` form as the other `two_radius_1` rows. -/
def obligation_optimal_colours_two_radius_1 (M : Model)
    (_ : M.assumptions = assumptions_two_radius_1) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

/-- The optimal-time `two_radius_1` row in the `…T` shape. The hypothesis says `M` is a model for the `two_radius_1` variant (`assumptions_two_radius_1`); the conclusion is `QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite`, i.e. the negation of a `ClaimT` with all four bounds (team class, colours, memory, time) `Bound.finite`. It is stated with the same `QuestionT` form as the other `two_radius_1` rows. -/
def obligation_optimal_time_two_radius_1 (M : Model)
    (_ : M.assumptions = assumptions_two_radius_1) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

/-- The lower-bound `two_presence` row in the `…T` shape. The hypothesis says `M` is a model for the `two_presence` variant (`assumptions_two_presence`); the conclusion is `QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite`, i.e. the negation of a `ClaimT` with all four bounds (team class, colours, memory, time) `Bound.finite`: no algorithm meets the goal on all admitted instances even with finiteness the only restriction. -/
def obligation_lb_Das2025Collisionfree_two_presence_0 (M : Model)
    (_ : M.assumptions = assumptions_two_presence) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

/-- The optimal-colours `two_presence` row in the `…T` shape. The hypothesis says `M` is a model for the `two_presence` variant (`assumptions_two_presence`); the conclusion is `QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite`, i.e. the negation of a `ClaimT` with all four bounds (team class, colours, memory, time) `Bound.finite`. It is stated with the same `QuestionT` form as the other `two_presence` rows. -/
def obligation_optimal_colours_two_presence (M : Model)
    (_ : M.assumptions = assumptions_two_presence) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

/-- The optimal-time `two_presence` row in the `…T` shape. The hypothesis says `M` is a model for the `two_presence` variant (`assumptions_two_presence`); the conclusion is `QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite`, i.e. the negation of a `ClaimT` with all four bounds (team class, colours, memory, time) `Bound.finite`. It is stated with the same `QuestionT` form as the other `two_presence` rows. -/
def obligation_optimal_time_two_presence (M : Model)
    (_ : M.assumptions = assumptions_two_presence) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

/-- The `two_presence_pebbles` row, as the `Claims.collision_free_exploration` obligation of the same name applied to `M` and `h`. The hypothesis `h` records that `M` is a model for the `two_presence_pebbles` variant (`assumptions_two_presence_pebbles`); no new shape is stated here, so the conclusion is exactly that pre-existing obligation. -/
def obligation_Das2025Collisionfree_two_presence_pebbles_0 (M : Model)
    (h : M.assumptions = assumptions_two_presence_pebbles) : Prop :=
  Claims.collision_free_exploration.obligation_Das2025Collisionfree_two_presence_pebbles_0 M h

/-- The uniform lower bound: at most one colour cannot solve all admitted instances. -/
def obligation_lb_Das2025Collisionfree_two_presence_pebbles_0 (M : Model)
    (_ : M.assumptions = assumptions_two_presence_pebbles) : Prop :=
  QuestionT M Bound.finite (Bound.atMost (fun _ => 1)) Bound.finite Bound.finite

/-- An open `two_presence_pebbles` row in the `…T` shape. The hypothesis says `M` is a model for the `two_presence_pebbles` variant (`assumptions_two_presence_pebbles`); the conclusion is `QuestionT M Bound.finite (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite`, i.e. the negation of a `ClaimT` with at most two colours and the team class, memory and time bounds all `Bound.finite`: no algorithm meets the goal on all admitted instances with at most two colours. -/
def open_two_presence_pebbles_collision_free_exploration_0 (M : Model)
    (_ : M.assumptions = assumptions_two_presence_pebbles) : Prop :=
  QuestionT M Bound.finite (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite

/-- An open `two_presence_pebbles` row in the `…T` shape. The hypothesis says `M` is a model for the `two_presence_pebbles` variant (`assumptions_two_presence_pebbles`); the conclusion is `QuestionT M (Bound.atMost (fun _ => 2)) (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite`, i.e. the negation of a `ClaimT` with team class at most two, at most three colours, and memory and time bounds `Bound.finite`. -/
def open_two_presence_pebbles_collision_free_exploration_1 (M : Model)
    (_ : M.assumptions = assumptions_two_presence_pebbles) : Prop :=
  QuestionT M (Bound.atMost (fun _ => 2)) (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite

/-- The `two_presence_pebbles_bipartite` row in the `…T` shape. The hypothesis says `M` is a model for the `two_presence_pebbles_bipartite` variant (`assumptions_two_presence_pebbles_bipartite`); the conclusion is `ClaimT M` with team class `Bound.finite`, colour bound `Bound.atMost (fun _ => 2)` (at most two colours on every instance), and memory and time bounds `Bound.finite`. -/
def obligation_Das2025Collisionfree_two_presence_pebbles_bipartite_0 (M : Model)
    (_ : M.assumptions = assumptions_two_presence_pebbles_bipartite) : Prop :=
  ClaimT M (Bound.finite) (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

/-- The lower-bound `two_presence_pebbles_bipartite` row in the `…T` shape. The hypothesis says `M` is a model for the `two_presence_pebbles_bipartite` variant (`assumptions_two_presence_pebbles_bipartite`); the conclusion is `QuestionT M Bound.finite (Bound.atMost (fun _ => 0)) Bound.finite Bound.finite`, i.e. the negation of a `ClaimT` with at most zero colours and the team class, memory and time bounds all `Bound.finite`: no algorithm meets the goal on all admitted instances without colours. -/
def obligation_lb_Das2025Collisionfree_two_presence_pebbles_bipartite_0 (M : Model)
    (_ : M.assumptions = assumptions_two_presence_pebbles_bipartite) : Prop :=
  QuestionT M Bound.finite (Bound.atMost (fun _ => 0)) Bound.finite Bound.finite

end ClaimsT

/-! ## The shape fact: the team of the run is the team of the instance -/

/-- For the `map_trees` model, the team recorded at an algorithm `u` on a world `w` is the team's value of the world itself: `model_map_trees.teamAt u w = model_map_trees.team w`, by definition (`rfl`). The algorithm `u` plays no part in the team count. -/
theorem model_map_trees_teamAt (u : model_map_trees.Algo) (w : model_map_trees.World) :
    model_map_trees.teamAt u w = model_map_trees.team w := rfl
/-- For the `map_graphs` model, the team recorded at an algorithm `u` on a world `w` is the team's value of the world itself: `model_map_graphs.teamAt u w = model_map_graphs.team w`, by definition (`rfl`). The algorithm `u` plays no part in the team count. -/
theorem model_map_graphs_teamAt (u : model_map_graphs.Algo) (w : model_map_graphs.World) :
    model_map_graphs.teamAt u w = model_map_graphs.team w := rfl
/-- For the `labelled_trees` model, the team recorded at an algorithm `u` on a world `w` is the team's value of the world itself: `model_labelled_trees.teamAt u w = model_labelled_trees.team w`, by definition (`rfl`). The algorithm `u` plays no part in the team count. -/
theorem model_labelled_trees_teamAt (u : model_labelled_trees.Algo)
    (w : model_labelled_trees.World) :
    model_labelled_trees.teamAt u w = model_labelled_trees.team w := rfl
/-- For the `labelled` model, the team recorded at an algorithm `u` on a world `w` is the team's value of the world itself: `model_labelled.teamAt u w = model_labelled.team w`, by definition (`rfl`). The algorithm `u` plays no part in the team count. -/
theorem model_labelled_teamAt (u : model_labelled.Algo) (w : model_labelled.World) :
    model_labelled.teamAt u w = model_labelled.team w := rfl
/-- For the `anonymous_no_bound` model, the team recorded at an algorithm `u` on a world `w` is the team's value of the world itself: `model_anonymous_no_bound.teamAt u w = model_anonymous_no_bound.team w`, by definition (`rfl`). The algorithm `u` plays no part in the team count. -/
theorem model_anonymous_no_bound_teamAt (u : model_anonymous_no_bound.Algo)
    (w : model_anonymous_no_bound.World) :
    model_anonymous_no_bound.teamAt u w = model_anonymous_no_bound.team w := rfl
/-- For the `two_radius_2` model, the team recorded at an algorithm `u` on a world `w` is the team's value of the world itself: `model_two_radius_2.teamAt u w = model_two_radius_2.team w`, by definition (`rfl`). The algorithm `u` plays no part in the team count. -/
theorem model_two_radius_2_teamAt (u : model_two_radius_2.Algo)
    (w : model_two_radius_2.World) :
    model_two_radius_2.teamAt u w = model_two_radius_2.team w := rfl
/-- For the `two_radius_1` model, the team recorded at an algorithm `u` on a world `w` is the team's value of the world itself: `model_two_radius_1.teamAt u w = model_two_radius_1.team w`, by definition (`rfl`). The algorithm `u` plays no part in the team count. -/
theorem model_two_radius_1_teamAt (u : model_two_radius_1.Algo)
    (w : model_two_radius_1.World) :
    model_two_radius_1.teamAt u w = model_two_radius_1.team w := rfl
/-- For the `two_presence` model, the team recorded at an algorithm `u` on a world `w` is the team's value of the world itself: `model_two_presence.teamAt u w = model_two_presence.team w`, by definition (`rfl`). The algorithm `u` plays no part in the team count. -/
theorem model_two_presence_teamAt (u : model_two_presence.Algo)
    (w : model_two_presence.World) :
    model_two_presence.teamAt u w = model_two_presence.team w := rfl
/-- For the `two_presence_pebbles` model, the team recorded at an algorithm `u` on a world `w` is the team's value of the world itself: `model_two_presence_pebbles.teamAt u w = model_two_presence_pebbles.team w`, by definition (`rfl`). The algorithm `u` plays no part in the team count. -/
theorem model_two_presence_pebbles_teamAt (u : model_two_presence_pebbles.Algo)
    (w : model_two_presence_pebbles.World) :
    model_two_presence_pebbles.teamAt u w = model_two_presence_pebbles.team w := rfl
/-- For the `two_presence_pebbles_bipartite` model, the team recorded at an algorithm `u` on a world `w` is the team's value of the world itself: `model_two_presence_pebbles_bipartite.teamAt u w = model_two_presence_pebbles_bipartite.team w`, by definition (`rfl`). The algorithm `u` plays no part in the team count. -/
theorem model_two_presence_pebbles_bipartite_teamAt
    (u : model_two_presence_pebbles_bipartite.Algo)
    (w : model_two_presence_pebbles_bipartite.World) :
    model_two_presence_pebbles_bipartite.teamAt u w =
      model_two_presence_pebbles_bipartite.team w := rfl

/-! ## The nine proved rows, in the new shapes -/

namespace RowsT

/-- The lower-bound `two_presence` row in the `…T` shape holds for the actual `model_two_presence` model, instantiated with its assumption proof `model_two_presence_assumptions`. The proof transfers the pre-existing impossibility `twoPresence_question` through `QuestionT_finite_iff_Question`, so the `…T` statement (negation of a `ClaimT` with all four bounds `Bound.finite`) is exactly that established result in the new shape. -/
theorem obligation_lb_Das2025Collisionfree_two_presence_0 :
    ClaimsT.obligation_lb_Das2025Collisionfree_two_presence_0
      model_two_presence model_two_presence_assumptions :=
  (QuestionT_finite_iff_Question _).2 twoPresence_question

/-- The optimal-colours `two_presence` row in the `…T` shape holds for the actual `model_two_presence` model, instantiated with its assumption proof `model_two_presence_assumptions`. The proof transfers the pre-existing impossibility `twoPresence_question` through `QuestionT_finite_iff_Question`, so the `…T` statement (the negation of a `ClaimT` with all four bounds `Bound.finite`) is exactly that established result in the new shape. -/
theorem obligation_optimal_colours_two_presence :
    ClaimsT.obligation_optimal_colours_two_presence
      model_two_presence model_two_presence_assumptions :=
  (QuestionT_finite_iff_Question _).2 twoPresence_question

/-- The optimal-time `two_presence` row in the `…T` shape holds for the actual `model_two_presence` model, instantiated with its assumption proof `model_two_presence_assumptions`. The proof transfers the pre-existing impossibility `twoPresence_question` through `QuestionT_finite_iff_Question`, so the `…T` statement (the negation of a `ClaimT` with all four bounds `Bound.finite`) is exactly that established result in the new shape. -/
theorem obligation_optimal_time_two_presence :
    ClaimsT.obligation_optimal_time_two_presence
      model_two_presence model_two_presence_assumptions :=
  (QuestionT_finite_iff_Question _).2 twoPresence_question

/-- The lower-bound `two_radius_1` row in the `…T` shape holds for the actual `model_two_radius_1` model, instantiated with its assumption proof `model_two_radius_1_assumptions`. The proof transfers the pre-existing impossibility `twoRadius1_question` through `QuestionT_finite_iff_Question`, so the `…T` statement (the negation of a `ClaimT` with all four bounds `Bound.finite`) is exactly that established result in the new shape. -/
theorem obligation_lb_Bhagat2025Deterministic_two_radius_1_0 :
    ClaimsT.obligation_lb_Bhagat2025Deterministic_two_radius_1_0
      model_two_radius_1 model_two_radius_1_assumptions :=
  (QuestionT_finite_iff_Question _).2 twoRadius1_question

/-- The optimal-colours `two_radius_1` row in the `…T` shape holds for the actual `model_two_radius_1` model, instantiated with its assumption proof `model_two_radius_1_assumptions`. The proof transfers the pre-existing impossibility `twoRadius1_question` through `QuestionT_finite_iff_Question`, so the `…T` statement (the negation of a `ClaimT` with all four bounds `Bound.finite`) is exactly that established result in the new shape. -/
theorem obligation_optimal_colours_two_radius_1 :
    ClaimsT.obligation_optimal_colours_two_radius_1
      model_two_radius_1 model_two_radius_1_assumptions :=
  (QuestionT_finite_iff_Question _).2 twoRadius1_question

/-- The optimal-time `two_radius_1` row in the `…T` shape holds for the actual `model_two_radius_1` model, instantiated with its assumption proof `model_two_radius_1_assumptions`. The proof transfers the pre-existing impossibility `twoRadius1_question` through `QuestionT_finite_iff_Question`, so the `…T` statement (the negation of a `ClaimT` with all four bounds `Bound.finite`) is exactly that established result in the new shape. -/
theorem obligation_optimal_time_two_radius_1 :
    ClaimsT.obligation_optimal_time_two_radius_1
      model_two_radius_1 model_two_radius_1_assumptions :=
  (QuestionT_finite_iff_Question _).2 twoRadius1_question

/-- The lower-bound `anonymous_no_bound` row in the `…T` shape holds for the actual `model_anonymous_no_bound` model, instantiated with its assumption proof `model_anonymous_no_bound_assumptions`. The proof transfers the pre-existing impossibility `anonymousNoBound_question` through `QuestionT_finite_iff_Question`, so the `…T` statement (the negation of a `ClaimT` with all four bounds `Bound.finite`) is exactly that established result in the new shape. -/
theorem obligation_lb_Bhagat2025Deterministic_anonymous_no_bound_0 :
    ClaimsT.obligation_lb_Bhagat2025Deterministic_anonymous_no_bound_0
      model_anonymous_no_bound model_anonymous_no_bound_assumptions :=
  (QuestionT_finite_iff_Question _).2 anonymousNoBound_question

/-- The optimal-colours `anonymous_no_bound` row in the `…T` shape holds for the actual `model_anonymous_no_bound` model, instantiated with its assumption proof `model_anonymous_no_bound_assumptions`. The proof transfers the pre-existing impossibility `anonymousNoBound_question` through `QuestionT_finite_iff_Question`, so the `…T` statement (the negation of a `ClaimT` with all four bounds `Bound.finite`) is exactly that established result in the new shape. -/
theorem obligation_optimal_colours_anonymous_no_bound :
    ClaimsT.obligation_optimal_colours_anonymous_no_bound
      model_anonymous_no_bound model_anonymous_no_bound_assumptions :=
  (QuestionT_finite_iff_Question _).2 anonymousNoBound_question

/-- The optimal-time `anonymous_no_bound` row in the `…T` shape holds for the actual `model_anonymous_no_bound` model, instantiated with its assumption proof `model_anonymous_no_bound_assumptions`. The proof transfers the pre-existing impossibility `anonymousNoBound_question` through `QuestionT_finite_iff_Question`, so the `…T` statement (the negation of a `ClaimT` with all four bounds `Bound.finite`) is exactly that established result in the new shape. -/
theorem obligation_optimal_time_anonymous_no_bound :
    ClaimsT.obligation_optimal_time_anonymous_no_bound
      model_anonymous_no_bound model_anonymous_no_bound_assumptions :=
  (QuestionT_finite_iff_Question _).2 anonymousNoBound_question

end RowsT

/-! ## The switch changes nothing for these rows, in every model

The original `Question` statement and the new `QuestionT` statement of each of the nine rows
are equivalent for every model `M`, so the switch neither gains nor loses them. -/

section Iff

open Claims.collision_free_exploration

variable (M : Model)

/-- For every model `M` whose assumptions are those of the `two_presence` variant (`h : M.assumptions = assumptions_two_presence`), the lower-bound `two_presence` row in the `…T` shape, `ClaimsT.obligation_lb_Das2025Collisionfree_two_presence_0 M h`, is equivalent to the original `Question M Bound.finite Bound.finite Bound.finite Bound.finite`. The equivalence is `QuestionT_finite_iff_Question M`, so the switch from `Question` to `QuestionT` neither gains nor loses this row. -/
theorem obligation_lb_Das2025Collisionfree_two_presence_0_iff
    (h : M.assumptions = assumptions_two_presence) :
    ClaimsT.obligation_lb_Das2025Collisionfree_two_presence_0 M h ↔
      Question M Bound.finite Bound.finite Bound.finite Bound.finite := QuestionT_finite_iff_Question M
/-- For every model `M` whose assumptions are those of the `two_presence` variant (`h : M.assumptions = assumptions_two_presence`), the optimal-colours `two_presence` row in the `…T` shape, `ClaimsT.obligation_optimal_colours_two_presence M h`, is equivalent to the original `Question M Bound.finite Bound.finite Bound.finite Bound.finite`. The equivalence is `QuestionT_finite_iff_Question M`, so the switch from `Question` to `QuestionT` neither gains nor loses this row. -/
theorem obligation_optimal_colours_two_presence_iff
    (h : M.assumptions = assumptions_two_presence) :
    ClaimsT.obligation_optimal_colours_two_presence M h ↔
      Question M Bound.finite Bound.finite Bound.finite Bound.finite := QuestionT_finite_iff_Question M
/-- For every model `M` whose assumptions are those of the `two_presence` variant (`h : M.assumptions = assumptions_two_presence`), the optimal-time `two_presence` row in the `…T` shape, `ClaimsT.obligation_optimal_time_two_presence M h`, is equivalent to the original `Question M Bound.finite Bound.finite Bound.finite Bound.finite`. The equivalence is `QuestionT_finite_iff_Question M`, so the switch from `Question` to `QuestionT` neither gains nor loses this row. -/
theorem obligation_optimal_time_two_presence_iff
    (h : M.assumptions = assumptions_two_presence) :
    ClaimsT.obligation_optimal_time_two_presence M h ↔
      Question M Bound.finite Bound.finite Bound.finite Bound.finite := QuestionT_finite_iff_Question M
/-- For every model `M` whose assumptions are those of the `two_radius_1` variant (`h : M.assumptions = assumptions_two_radius_1`), the lower-bound `two_radius_1` row in the `…T` shape, `ClaimsT.obligation_lb_Bhagat2025Deterministic_two_radius_1_0 M h`, is equivalent to the original `Question M Bound.finite Bound.finite Bound.finite Bound.finite`. The equivalence is `QuestionT_finite_iff_Question M`, so the switch from `Question` to `QuestionT` neither gains nor loses this row. -/
theorem obligation_lb_Bhagat2025Deterministic_two_radius_1_0_iff
    (h : M.assumptions = assumptions_two_radius_1) :
    ClaimsT.obligation_lb_Bhagat2025Deterministic_two_radius_1_0 M h ↔
      Question M Bound.finite Bound.finite Bound.finite Bound.finite := QuestionT_finite_iff_Question M
theorem obligation_optimal_colours_two_radius_1_iff
    (h : M.assumptions = assumptions_two_radius_1) :
    ClaimsT.obligation_optimal_colours_two_radius_1 M h ↔
      Question M Bound.finite Bound.finite Bound.finite Bound.finite := QuestionT_finite_iff_Question M
theorem obligation_optimal_time_two_radius_1_iff
    (h : M.assumptions = assumptions_two_radius_1) :
    ClaimsT.obligation_optimal_time_two_radius_1 M h ↔
      Question M Bound.finite Bound.finite Bound.finite Bound.finite := QuestionT_finite_iff_Question M
theorem obligation_lb_Bhagat2025Deterministic_anonymous_no_bound_0_iff
    (h : M.assumptions = assumptions_anonymous_no_bound) :
    ClaimsT.obligation_lb_Bhagat2025Deterministic_anonymous_no_bound_0 M h ↔
      Question M Bound.finite Bound.finite Bound.finite Bound.finite :=
  QuestionT_finite_iff_Question M
theorem obligation_optimal_colours_anonymous_no_bound_iff
    (h : M.assumptions = assumptions_anonymous_no_bound) :
    ClaimsT.obligation_optimal_colours_anonymous_no_bound M h ↔
      Question M Bound.finite Bound.finite Bound.finite Bound.finite := QuestionT_finite_iff_Question M
theorem obligation_optimal_time_anonymous_no_bound_iff
    (h : M.assumptions = assumptions_anonymous_no_bound) :
    ClaimsT.obligation_optimal_time_anonymous_no_bound M h ↔
      Question M Bound.finite Bound.finite Bound.finite Bound.finite := QuestionT_finite_iff_Question M

/-- The upper bounds with no time bound and no team class transfer likewise in every model
(colour bound instance-free, memory and time `finite`): the two-radius-2 rows. -/
theorem obligation_Bhagat2025Deterministic_two_radius_2_0_iff
    (hcol : ∀ alg w, M.coloursAt alg w = M.colours alg)
    (h : M.assumptions = assumptions_two_radius_2) :
    ClaimsT.obligation_Bhagat2025Deterministic_two_radius_2_0 M h ↔
      Claim M Bound.finite Bound.finite Bound.finite Bound.finite :=
  ClaimT_finite_iff_Claim hcol trivial M.measuresAgree_finite

/-- The pebble upper bounds (an instance-free colour bound) transfer in every model. -/
theorem obligation_Das2025Collisionfree_two_presence_pebbles_0_iff
    (hcol : ∀ alg w, M.coloursAt alg w = M.colours alg)
    (hm : M.MeasuresAgree Bound.finite (Bound.bigO (fun w => M.degree w ^ M.diameter w)))
    (h : M.assumptions = assumptions_two_presence_pebbles) :
    ClaimsT.obligation_Das2025Collisionfree_two_presence_pebbles_0 M h ↔
      Claim M Bound.finite (Bound.atMost (fun _ => 3)) Bound.finite
        (Bound.bigO (fun w => M.degree w ^ M.diameter w)) :=
  ClaimT_finite_iff_Claim hcol (fun _ _ => rfl) hm

end Iff

/-! ## The team-class reading: the class `exact 2`, and non-vacuity -/

/-- Every instance of the two-agent variants has the team `2`. -/
theorem twoPresence_team (w : model_two_presence.World) : model_two_presence.team w = 2 :=
  (show WellFormed axes_two_presence w.1 from w.2).2.2.2.1.1

theorem twoRadius1_team (w : model_two_radius_1.World) : model_two_radius_1.team w = 2 :=
  (show WellFormed axes_two_radius_1 w.1 from w.2).2.2.2.1.1

theorem twoRadius2_team (w : model_two_radius_2.World) : model_two_radius_2.team w = 2 :=
  (show WellFormed axes_two_radius_2 w.1 from w.2).2.2.2.1.1

/-- In a model in which every run has the team `k`, the plain impossibility is the impossibility
on the class `exact k`. -/
theorem questionOnT_exact_of_team {M : Model} {k : ℕ} {c b t : Bound M.World}
    (hk : ∀ alg w, M.teamAt alg w = k) (h : QuestionT M .finite c b t) :
    QuestionOnT M (fun _ => True) (Bound.exact k) c b t :=
  (QuestionOnT_iff_of_class (a := .finite) (a' := Bound.exact k)
    (fun alg _ w _ => ⟨fun _ => hk alg w, fun _ => trivial⟩)).1
    (QuestionOnT_true_iff.2 h)

theorem twoPresence_exactTwo :
    QuestionOnT model_two_presence (fun _ => True) (Bound.exact 2) .finite .finite .finite :=
  questionOnT_exact_of_team (fun _ w => twoPresence_team w)
    RowsT.obligation_lb_Das2025Collisionfree_two_presence_0

theorem twoRadius1_exactTwo :
    QuestionOnT model_two_radius_1 (fun _ => True) (Bound.exact 2) .finite .finite .finite :=
  questionOnT_exact_of_team (fun _ w => twoRadius1_team w)
    RowsT.obligation_lb_Bhagat2025Deterministic_two_radius_1_0

/-- **The class of the two-presence impossibility is met**: an admissible algorithm solves an
admitted instance (of team `2`). -/
theorem twoPresence_metTwo : QuestionOnT.Met model_two_presence (fun _ => True) (Bound.exact 2) :=
  let ⟨alg, w, h⟩ := twoPresence_solvable
  ⟨alg, 0, w, ⟨trivial, twoPresence_team w⟩, trivial, h⟩

theorem twoRadius1_metTwo : QuestionOnT.Met model_two_radius_1 (fun _ => True) (Bound.exact 2) :=
  let ⟨alg, w, h⟩ := twoRadius1_solvable
  ⟨alg, 0, w, ⟨trivial, twoRadius1_team w⟩, trivial, h⟩

/-- **Every algorithm fails on some ring with two agents** (`Proofs.ring_fails`, with the team of
the failing instance made explicit). -/
theorem ring_fails_two (alg : CFAlgo) (hadm : Admissible axes_anonymous_no_bound alg) :
    ∃ w, WellFormed axes_anonymous_no_bound w ∧ w.k = 2 ∧
      ¬ Solves axes_anonymous_no_bound alg w := by
  by_cases hstop : ∃ T, (soloRing alg T).2.2.1 = true
  · obtain ⟨T, hT⟩ := hstop
    refine ⟨ringInst T, ringInst_wf T, rfl, ?_⟩
    rintro ⟨-, hcov, -⟩
    let img : Finset (Fin (rN T)) :=
      (Finset.range (T + 1)).image (fun t => ringPos T ((soloRing alg t).1 + off T 0))
    have hcard : img.card < (Finset.univ : Finset (Fin (rN T))).card := by
      calc img.card ≤ (Finset.range (T + 1)).card := Finset.card_image_le
        _ = T + 1 := Finset.card_range _
        _ < rN T := by unfold rN; omega
        _ = _ := by simp
    obtain ⟨v, -, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    obtain ⟨t, ht⟩ := (hcov : ∀ (i : Fin 2) (v : Fin (rN T)), ∃ t,
      pos axes_anonymous_no_bound alg (ringInst T) t i = v) 0 v
    apply hv
    unfold pos at ht
    rw [ring_run alg hadm T t 0] at ht
    simp only at ht
    rw [← ht]
    rcases Nat.lt_or_ge t (T + 1) with hlt | hge
    · exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show T ≤ t by omega)
      rw [soloRing_stable alg T hT d]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  · refine ⟨ringInst 0, ringInst_wf 0, rfl, ?_⟩
    rintro ⟨-, -, hstp⟩
    obtain ⟨t, ht, -⟩ := hstp 0
    rw [ring_run alg hadm 0 t 0] at ht
    exact hstop ⟨t, ht⟩

/-- **`anonymous-no-bound` on the team class `exact 2`**, a proper sub-family of the variant
(whose teams are every `2 ≤ k ≤ n`). -/
theorem anonymousNoBound_exactTwo :
    QuestionOnT model_anonymous_no_bound (fun _ => True) (Bound.exact 2) .finite .finite .finite := by
  refine QuestionOnT.of_forall fun alg _ _ => ?_
  obtain ⟨w, hw, hk, hn⟩ := ring_fails_two alg.1 alg.2
  exact ⟨⟨w, hw⟩, ⟨trivial, hk⟩, trivial, hn⟩

/-- **… and its class is met**: the four-round walk solves the path of three nodes with two
agents. -/
theorem anonymousNoBound_metTwo :
    QuestionOnT.Met model_anonymous_no_bound (fun _ => True) (Bound.exact 2) :=
  ⟨⟨planRule, fun _ _ => le_refl _, fun _ => rfl⟩, 0,
    ⟨tpInst, p3Inst_wf _ rfl rfl _ (by decide) _ (fun _ i => by fin_cases i <;> rfl)⟩,
    ⟨trivial, rfl⟩, trivial,
    planRule_solves axes_anonymous_no_bound rfl rfl (by decide) (by decide)
      (planRule_visits _ (by decide))⟩

/-- The class `finite` of the rows is met as well (the plain non-vacuity). -/
theorem anonymousNoBound_met :
    QuestionOnT.Met model_anonymous_no_bound (fun _ => True) .finite :=
  let ⟨alg, C, w, hw, hp, hs⟩ := anonymousNoBound_metTwo
  ⟨alg, C, w, ⟨hw.1, trivial⟩, hp, hs⟩

/-! ## The agent slot of the open two-radius-2 row reads as a team class -/

/-- On the variant `two-radius-2` (team `two`), the team class `atMost 2` covers every admitted
instance, so the open row reads as the plain question. -/
theorem open_two_radius_2_0_iff_finite :
    ClaimsT.open_two_radius_2_collision_free_exploration_0 model_two_radius_2
        model_two_radius_2_assumptions ↔
      QuestionT model_two_radius_2 .finite .finite .finite .finite :=
  not_congr (ClaimT_iff_of_class (fun _ _ w _ =>
    ⟨fun _ => trivial, fun _ => show model_two_radius_2.team w ≤ 2 from
      (twoRadius2_team w).le⟩))

/-! ## `NeedsAgents` is not the reading of these rows -/

/-- "At least three agents" holds on `two-presence`, but only because the teams `0` and `1` have
no instance … -/
theorem twoPresence_needsAgents_three :
    NeedsAgents model_two_presence 3 .finite .finite .finite := by
  intro j _
  by_cases h2 : j = 2
  · subst h2; exact twoPresence_exactTwo
  · refine QuestionOnT.of_not_inhabited ?_
    rintro ⟨alg, C, w, ⟨-, hT⟩, -⟩
    exact h2 ((show model_two_presence.team w = j from hT).symm.trans (twoPresence_team w))

/-- … so its non-vacuity witness fails, and the generator must not emit it. -/
theorem twoPresence_not_needsAgents_met :
    ¬ NeedsAgents.Met model_two_presence 3 (fun _ => True) := by
  rintro ⟨hsmall, -⟩
  obtain ⟨alg, w, -, hT, -⟩ := hsmall 0 (by omega)
  have : model_two_presence.team w = 0 := hT
  rw [twoPresence_team w] at this
  exact absurd this (by decide)

end MobilityMatters.Survey.CollisionFreeExploration.TeamShapes
