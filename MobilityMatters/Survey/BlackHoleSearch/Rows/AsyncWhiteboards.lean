module

public import MobilityMatters.Survey.BlackHoleSearch.Lemmas.IgnoranceRCoded
public import MobilityMatters.Survey.BlackHoleSearch.Lemmas.DegreeClassCost
public import MobilityMatters.Survey.BlackHoleSearch.Lemmas.LowerBound

@[expose] public section

/-!
# Black hole search, `async-whiteboards`: the optimality of `Δ + 1` agents (hub task 399)

The row `obligation_optimal_agents_async_whiteboards` of
`Formalization/Claims/BlackHoleSearch/AsyncWhiteboards.lean`, proved as generated over the
variant's generated model `model_async_whiteboards`.  The row is the conjunction of the result
row and the agent lower-bound row of the variant (audit of hub task 170, W5: "W1 ∧ W2
verbatim", FAITHFUL); both halves are proved here, so the row follows by `And.intro`.

| source | Lean name | status |
|---|---|---|
| [Dobrev2006Searching] Thm 3.7 p.15 + Thm 3.4 p.9 (survey optimality of `agents`, `Δ + 1`) | `obligation_optimal_agents_async_whiteboards` | PROVED |
| upper half: [Dobrev2006Searching] Thm 3.7 p.15 (`Δ + 1` agents, `O(n²)` moves), per degree class | `upper_async_whiteboards` (same proof as `GeneratedIgnoranceR.result_async_whiteboards`) | PROVED |
| lower half: [Dobrev2006Searching] Thm 3.4 p.9 (`Δ + 1` agents needed without topological information) | `lower_async_whiteboards` (= `LowerBound.lb_async_whiteboards`, as `GeneratedWhiteboards.lb_async_whiteboards`; one proof since hub task 614) | PROVED |

**Upper half.**  For every degree class `d`, the repaired protocol Ignorance-R
(`Papers.IgnoranceR.ignoranceR`, `proof/bhs-ignorance-repair.md` §3; the printed protocol of
the paper has the defects D1-D4 recorded there) with `d + 1` agents meets the goal on every
admitted instance of maximum degree at most `d` within `8 n² + 8` moves
(`Papers.IgnoranceR.ignoranceR_cost`); one constant `C = 8` for every class, stronger than the
paper.  **Lower half.**  `d₀ = 3`: for every `d ≥ 3`, no algorithm of at most `d` agents solves
every simple 2-connected instance of maximum degree at most `d`; the hard instance is the graph
of Theorem 3.4 on `d + 4` nodes (`Papers.Dobrev2006Searching.theorem3_4_cover`, inside the
paper's range `3 ≤ Δ ≤ n - 4`), relabelled onto `Fin (d + 4)`.

**Declared deviations of the audit (hub task 170, accepted) that the proof relies on.**
- W0 / goal: the model's goal is the covering walk `SolvedCover` (D06 §1.1 p.2, the node
  reading), weaker than the per-edge goal of D06 §2.1 p.5.  The upper half is proved for the
  node goal only; the lower half, proved for the weaker goal, implies the per-edge one.  The
  per-edge goal is refuted in Lean only on an instance with `Δ = n - 1` (Theorem U,
  `BlackHoleNoLinkCertificate.no_protocol_knows_a_link`), inside D06's footnote-1 range; the
  in-range version is planned follow-up #344.
- E4 / knowledge: the algorithms receive `n` and the port bound `D`, and the rows are stated
  per degree class, so the algorithm also knows `d ≥ Δ` (D06 §3.1.1 p.6: "algorithms that know
  n and an upper bound Δ").
- E2: whiteboards and agent states are unbounded naturals; memory is not measured.
- E3: agents have distinct identifiers (D06 p.5).  E6: cost = moves.  E7: instances are the
  simple 2-connected port graphs with a home base (D06 §2.1 p.4).

**Shared lemmas (hub task 451).**  The glue this file used to copy lives in small family lemma
files: the state coding (`Lemmas/Encode.lean`, through `Lemmas/IgnoranceRCoded.lean`), the
relabelling of port graphs (`Lemmas/Relabel.lean`, through `Lemmas/LowerBound.lean` since hub
task 623), the coded Ignorance-R algorithm and its cost certificate
(`Lemmas/IgnoranceRCoded.lean`) and the reduction of the result row to a cost certificate per
degree class (`Lemmas/DegreeClassCost.lean`).  The old names in this namespace are kept by `export`.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.RowsAsyncWhiteboards

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel MobilityMatters.Papers.IgnoranceR
open MobilityMatters.Assemble.BlackHole MobilityMatters.Survey.BlackHoleSearch.Models

/- The old names of the declarations moved to the family lemma files (hub task 451). -/
export MobilityMatters.Survey.BlackHoleSearch.Encode (encConfig encProtocol step_encode
  run_encode)
export MobilityMatters.Survey.BlackHoleSearch.Relabel (relabel relabel_degree relabel_nbr
  relabel_rev trace_relabel coversSafe_relabel solvedBy_relabel solvesBy_relabel_iff
  solvesCover_relabel_iff noLoops_relabel maxDegreeLE_relabel twoConnected_relabel)
export MobilityMatters.Survey.BlackHoleSearch.IgnoranceRCoded (modeNat pstateNat encS decS
  decS_encS encB decB decB_encB ignoranceRCoded ignoranceRAlgo run_coded movesBefore_coded
  solvedCover_coded ignoranceRAlgo_cost)
export MobilityMatters.Survey.BlackHoleSearch.DegreeClassCost (solves_of_cost
  result_of_degree_class_cost)

/-! ## The two halves -/

/-- The upper half: `Dobrev2006Searching_async_whiteboards_0` (D06 Thm 3.7 p.15), by
Ignorance-R with `d + 1` agents and `C = 8`; the same proof as
`GeneratedIgnoranceR.result_async_whiteboards`. -/
theorem upper_async_whiteboards :
    Claims.black_hole_search.obligation_Dobrev2006Searching_async_whiteboards_0
      model_async_whiteboards model_async_whiteboards_assumptions :=
  result_of_degree_class_cost
    ⟨8, fun d => ⟨ignoranceRAlgo d, rfl, fun w hw => ignoranceRAlgo_cost d w hw⟩⟩

/-- The lower half: `lb_Dobrev2006Searching_async_whiteboards_0` (D06 Thm 3.4 p.9); the one
proof is `Lemmas/LowerBound.lean` (hub task 614), shared with
`GeneratedWhiteboards.lb_async_whiteboards`. -/
theorem lower_async_whiteboards :
    Claims.black_hole_search.obligation_lb_Dobrev2006Searching_async_whiteboards_0
      model_async_whiteboards model_async_whiteboards_assumptions :=
  LowerBound.lb_async_whiteboards


/-- **`obligation_optimal_agents_async_whiteboards`: `Δ + 1` agents are optimal** ([Dobrev2006Searching]
Theorems 3.7 and 3.4, p.15 and p.9), per degree class, over the generated model. -/
theorem obligation_optimal_agents_async_whiteboards :
    Claims.black_hole_search.obligation_optimal_agents_async_whiteboards
      model_async_whiteboards model_async_whiteboards_assumptions :=
  ⟨upper_async_whiteboards, lower_async_whiteboards⟩

end MobilityMatters.Survey.BlackHoleSearch.RowsAsyncWhiteboards
