module

public import MobilityMatters.Variants.BlackHoleSearch.Model
public import MobilityMatters.Survey.BlackHoleSearch.Proofs

@[expose] public section

/-!
# Asynchronous black-hole search with whiteboards

Survey linkage (audit of hub task 333, 22 Nov 2026): class (c), a result in the paper's class model. Catalogue record `black-hole-search/async-whiteboards/lower_bound/Dobrev2006Searching#f210db9440481461c65c4a42162fe920f68fe365858dd74cbb060868bbf0f61b`, row `Claims.black_hole_search.obligation_lb_Dobrev2006Searching_async_whiteboards_0`: this file states it only over `Survey.BlackHoleSearch.Proofs.paperClassModel` (VACUOUS); over the generated model `model_async_whiteboards` the row is proved independently by `Survey/BlackHoleSearch/GeneratedWhiteboards.lean` (`lb_async_whiteboards`), so no bridge from this file is needed.

The survey variant has undirected static graphs, asynchronous deterministic
agents, no faults, and whiteboards. Since 4 Nov 2026 its generated model is assembled by
`Assemble/BlackHole.lean` on the paper's model itself: simple 2-connected port-labelled
graphs, all agents initially at a home base, agents that know `n`, and a correct solution
requires a survivor to identify the black hole. Its agents can create distinct identifiers at the home base even if
initially anonymous. We state Dobrev et al.'s lower bound in that paper model.

| source (statement, page) | Lean name | status |
|---|---|---|
| Dobrev2006Searching, §2.2.2, p. 6: at least two agents | `Papers.BlackHoleModel.two_agents_needed` | PROVED in the paper model |
| Dobrev2006Searching, Lemma 2.1, p. 6: two unexplored nodes preclude a correct report | `Papers.BlackHoleModel.lemma2_1` | PROVED |
| Dobrev2006Searching, Corollary 2.3, p. 6: a non-home-base cut vertex precludes search | `Papers.Dobrev2006Searching.corollary2_3` | PROVED |
| Dobrev2006Searching, Corollary 2.4, p. 6: unknown graph size | `Papers.Dobrev2006Searching.corollary2_4` | PROVED only for the formalised 3-node/5-node ring pair |
| Dobrev2006Searching, Theorem 3.4, p. 9: `Δ + 1` agents for `3 ≤ Δ ≤ n - 4` | `theorem3_4_team` | PROVED in the paper model; survey obligation is PROVED (VACUOUS) because no solver for the class is formalised |
| Dobrev2006Searching, Theorem 3.4, p. 9: `Δ` agents for `n - 4 < Δ < n` | — | NOT STATED |
| Dobrev2006Searching, Theorem 3.6, p. 13: `Ω(n²)` moves with `Δ + 1` agents | — | STATED ONLY; cost model and adversarial basic-cell construction are not formalised |
| Dobrev2006Searching, Theorem 3.7, p. 15: Algorithm Ignorance uses `Δ + 1` agents and `O(n²)` moves | — | STATED ONLY; algorithm and its correctness/cost proof are not formalised |

The survey's `Δ + 1` lower-bound obligation was discharged in the paper-specific class
model (marked vacuous: no solver of a class is formalised); over the generated model it is
proved in `Survey/BlackHoleSearch/GeneratedWhiteboards.lean`.
-/

namespace MobilityMatters.Variants.BlackHoleSearch.AsyncWhiteboards

open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Formalization
open MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Survey.BlackHoleSearch.Models

/-- The generated axes for the survey variant. -/
abbrev axes : BlackHoleAxes := axes_async_whiteboards

/-- The family model assembled from the variant's axes and shared goal. -/
noncomputable abbrev model : Model :=
  MobilityMatters.Variants.BlackHoleSearch.ofAxes axes

/-- This variant model has exactly the assumptions recorded by the survey. -/
theorem model_assumptions :
    model.assumptions = Claims.black_hole_search.assumptions_async_whiteboards := by
  change model_async_whiteboards.assumptions = _
  exact model_async_whiteboards_assumptions

/-- Dobrev et al.'s Theorem 3.4 in team-size form: if a protocol solves every
simple 2-connected `n`-node graph of maximum degree at most `Δ`, then it uses
at least `Δ + 1` agents for `3 ≤ Δ` and `Δ + 4 ≤ n`. This is stated in the
paper-specific model, where the algorithm may know `n` and `Δ`. -/
theorem theorem3_4_team {S W : Type*} {n Δ D : ℕ}
    (hΔ : 3 ≤ Δ) (hn : Δ + 4 ≤ n) (hDΔ : Δ ≤ D)
    (P : Protocol S W D) (k : ℕ)
    (hsolves : ∀ (V : Type) (_ : Fintype V) (G : MobilityMatters.Graphs.AgentsRound.PortGraph V D)
        (h b : V), Fintype.card V = n → TwoConnected G → MaxDegreeLE G Δ → NoLoops G →
        b ≠ h → Solves G h b P k) :
    Δ + 1 ≤ k :=
  MobilityMatters.Papers.Dobrev2006Searching.theorem3_4_team
    n Δ D hΔ hn hDΔ P k hsolves

/-- The generated survey obligation is available only in the paper-specific
class model used by the existing proof. Its `_vacuous` status records that no
algorithm solving every such class is formalised here. -/
theorem survey_agent_lower_bound_vacuous :
    Claims.black_hole_search.obligation_lb_Dobrev2006Searching_async_whiteboards_0
      (MobilityMatters.Survey.BlackHoleSearch.Proofs.paperClassModel
        Claims.black_hole_search.assumptions_async_whiteboards) rfl :=
  MobilityMatters.Survey.BlackHoleSearch.Proofs.lb_agents_async_whiteboards_theorem3_4_vacuous

end MobilityMatters.Variants.BlackHoleSearch.AsyncWhiteboards
