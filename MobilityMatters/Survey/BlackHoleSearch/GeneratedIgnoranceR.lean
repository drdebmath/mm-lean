module

public import MobilityMatters.Survey.BlackHoleSearch.GeneratedIgnorance
public import MobilityMatters.Survey.BlackHoleSearch.Lemmas.IgnoranceRCoded

@[expose] public section

/-!
# Black hole search with topological ignorance: `Δ + 1` agents, `O(n²)` moves

The generated model of `async-whiteboards` (`Models.model_async_whiteboards`): asynchronous
agents with whiteboards that know `n` and the port bound, on every simple 2-connected graph;
the goal is the covering walk (`BlackHoleModel.SolvedCover`, since 10 Nov 2026); the cost is
the number of moves before the goal is met, against every fair schedule and every position of
the black hole.

| source / obligation | Lean name | status |
|---|---|---|
| [Dobrev2006Searching] Thm 3.7 p.15, `Dobrev2006Searching_async_whiteboards_0`: for every degree class `d`, `d + 1` agents, `O(n²)` moves (one constant for all classes) | `result_async_whiteboards` | PROVED |

The algorithm is the repaired protocol **Ignorance-R** of `proof/bhs-ignorance-repair.md`, §3
(`Papers.IgnoranceR.ignoranceR`), with its states and whiteboards coded by natural numbers
(`ignoranceRCoded`), and the team `d + 1` (`ignoranceRAlgo d`).  On an instance of maximum
degree at most `d` the black hole has at most `d` links, so the team has more agents than the
black hole has links, and `Papers.IgnoranceR.ignoranceR_cost` gives: some agent survives, every
survivor stops with a walk that avoids the black hole and passes through every other node, and
at most `8 n² + 8` moves are made.  So the constant is `C = 8` for every class.

The coding, the algorithm and its cost certificate live in `Lemmas/IgnoranceRCoded.lean` (hub
task 451) and are re-exported here under their old names; the `Countable`/`Nonempty` instances
of the Ignorance-R types are declared there only.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.GeneratedIgnoranceR

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel MobilityMatters.Papers.IgnoranceR
open MobilityMatters.Assemble.BlackHole MobilityMatters.Survey.BlackHoleSearch.Models

/- The old names of the declarations moved to `Lemmas/IgnoranceRCoded.lean` (hub task 451). -/
export MobilityMatters.Survey.BlackHoleSearch.IgnoranceRCoded (modeNat pstateNat encS decS
  decS_encS encB decB decB_encB ignoranceRCoded ignoranceRAlgo run_coded movesBefore_coded
  solvedCover_coded ignoranceRAlgo_cost)

/-- **The survey's result [Dobrev2006Searching] for `async-whiteboards`: `Δ + 1` agents that
know only `n` locate the black hole with `O(n²)` moves — PROVED in the generated model**, for
the covering goal (every survivor stops with a walk through all the safe nodes), with one
constant `C = 8` for every degree class, by the repaired protocol Ignorance-R. -/
theorem result_async_whiteboards :
    Claims.black_hole_search.obligation_Dobrev2006Searching_async_whiteboards_0
      model_async_whiteboards model_async_whiteboards_assumptions :=
  DegreeClassCost.result_of_degree_class_cost
    ⟨8, fun d => ⟨ignoranceRAlgo d, rfl, fun w hw => ignoranceRAlgo_cost d w hw⟩⟩

#print axioms ignoranceR_cost
#print axioms ignoranceRAlgo_cost
#print axioms result_async_whiteboards

end MobilityMatters.Survey.BlackHoleSearch.GeneratedIgnoranceR
