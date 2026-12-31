module

public import MobilityMatters.Formalization.Claims.BlackHoleSearch.AsyncRing
public import MobilityMatters.Formalization.Claims.BlackHoleSearch.AsyncWhiteboards
public import MobilityMatters.Formalization.Claims.BlackHoleSearch.DynamicWhiteboards
public import MobilityMatters.Formalization.Framework.NatQuantity
public import MobilityMatters.Survey.BlackHoleSearch.ScopeModels

@[expose] public section

/-!
# Statement preview: the scoped impossibilities and the μ-interval of `black-hole-search` (task #55, step 2a, 16 Nov 2026)

NOT GENERATED.  The exact definitions `scripts/formalize.py` is to emit (step 2b, coordinator)
into `Formalization/Claims/BlackHoleSearch/{AsyncWhiteboards,AsyncRing,DynamicWhiteboards}.lean`,
namespace `Claims.black_hole_search`, for the entries the coordinator approved (APPROVAL #55,
notes of 15 Nov 2026).  They are written here in the namespace `Previews.black_hole_search` so
that they do not clash with the generated names.  They are statements only: no proof is given
(status STATED ONLY).

The scope assumption lists (`assumptions_async_ring_size_unknown`, …) are the variant's
assumptions with the scope pair appended (decision R1); they are checked below against the scope
models of `Survey/BlackHoleSearch/ScopeModels.lean` and against the variants' generated lists.

| entry | source | Lean | status |
|---|---|---|---|
| async-whiteboards, lower bound 2 (agents, impossible: `n` unknown, or not 2-connected) | [Dobrev2006Searching] Cor. 2.4 and Cor. 2.3, PDF p.6 | `obligation_lb_Dobrev2006Searching_async_whiteboards_2` | STATED ONLY |
| async-ring, lower bound 2 (agents, impossible: `n` unknown) | [Dobrev2007Ring] Lemma 2, p.71; fn. 6, p.68 | `obligation_lb_Dobrev2007Ring_async_ring_2` | STATED ONLY |
| dynamic-whiteboards, optimality agents (`2μ+2 … 6μ`) | [Kaur2026Dynamic] Thm 4.1, p.21; Thm 5.2, p.23 | `obligation_optimal_agents_dynamic_whiteboards` | STATED ONLY |
| sync-map, lower bound 0 (time, NP-hard) | [Klasing2007Hardness] Thm 1, p.208 | none | NOT STATED (report-only, APPROVAL #55 2/2: no polynomial-time reductions in the library; the decision version's cost is not the variant's time; the 389/388 precondition is not in the paper, p.220 poses it as open) |

Proved here (sanity, not results): the scope assumption lists equal the scope models' assumptions
and the variants' lists with the pair appended.
-/

namespace Previews

open MobilityMatters.Formalization

namespace black_hole_search

/-- The assumptions of the size-unknown scope of `async_ring`: the variant's, with
`("knowledge", "size-unknown")` appended (decision R1 of APPROVAL #55). -/
def assumptions_async_ring_size_unknown : Assumptions :=
  [("appearance", "initial"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("marking", "whiteboards"), ("topology", "ring"), ("knowledge", "size-unknown")]

/-- The assumptions of the size-unknown scope of `async_whiteboards`. -/
def assumptions_async_whiteboards_size_unknown : Assumptions :=
  [("appearance", "initial"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("marking", "whiteboards"), ("knowledge", "size-unknown")]

/-- The assumptions of the cut-vertex scope of `async_whiteboards`. -/
def assumptions_async_whiteboards_cut_vertex : Assumptions :=
  [("appearance", "initial"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("marking", "whiteboards"), ("connectivity", "cut-vertex-not-home")]

/-- **Survey lower bound [Dobrev2006Searching]** on the measure `agents`: at least
\\text{impossible}.  Bottleneck: asynchrony.  Precondition (survey): "if $n$ is unknown, or the
graph is not 2-connected".

Source: [Dobrev2006Searching], §2.2.2, PDF p.6:
* **Corollary 2.4**: "It is impossible to determine the location of the black hole if the size
  of G is not known."  Read on `model_async_whiteboards_size_unknown`: the variant's model with
  the algorithms restricted to one protocol for every size (`sizeUniform`); the adversary picks
  the size.  Uniform reading (`QuestionOn`, every team): no size-uniform algorithm that admits an
  instance solves every instance it admits.
* **Corollary 2.3**: "If G has a cut vertex different from the home base, then it is impossible
  to determine the location of the Bh."  Read on `model_async_whiteboards_cut_vertex`: simple
  connected graphs with a cut vertex `c ≠ h` (`CutInst`), agents that know `n`; per instance, as
  the corollary is per graph (the black hole on the cut vertex): no algorithm, of any team, solves
  an admitted instance.

**Precision.** The survey's "not 2-connected" is the paper's introduction prose (p.1-2); the paper
proves only the case of a cut vertex **other than the home base** (Cor. 2.3), which is what is
stated.  A graph whose only cut vertex is the home base is not covered.  The goal is the
variant's covering walk (`SolvedCover`); both corollaries' arguments (Lemma 2.1: two unexplored
nodes) apply to it. -/
def obligation_lb_Dobrev2006Searching_async_whiteboards_2 (M₁ M₂ : Model)
    (h₁ : M₁.assumptions = assumptions_async_whiteboards_size_unknown)
    (h₂ : M₂.assumptions = assumptions_async_whiteboards_cut_vertex) : Prop :=
  QuestionOn M₁ (fun _ => True) Bound.finite Bound.finite Bound.finite Bound.finite ∧
  ∀ alg : M₂.Algo, ∀ w : M₂.World, M₂.admits alg w → ¬ M₂.Solves alg w

/-- **Survey lower bound [Dobrev2007Ring]** on the measure `agents`: at least \\text{impossible}.
Bottleneck: asynchrony.  Precondition (survey): "if $n$ is unknown: no deterministic protocol
always terminates correctly".

Source: [Dobrev2007Ring], **Lemma 2**, p.71: "It is impossible to find the black hole if the size
of the ring is not known"; footnote 6, p.68: "no deterministic protocol exists that always
correctly terminates".  The deterministic protocols are the model's.  Read on
`model_async_ring_size_unknown`: the variant's model with the algorithms restricted to one
protocol for every ring size (`sizeUniform`).  Statement (`QuestionOn`, every team): no
size-uniform algorithm that admits a ring solves every ring it admits. -/
def obligation_lb_Dobrev2007Ring_async_ring_2 (M : Model)
    (hassumptions : M.assumptions = assumptions_async_ring_size_unknown) : Prop :=
  QuestionOn M (fun _ => True) Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `agents` of the variant "Dynamic graphs with whiteboards".
The survey records "tight": "Between 4 and 6 agents when at most one edge is missing per round;
with up to $\\mu$ missing edges, between $2\\mu+2$ and $6\\mu$, the upper bound in exponential
time."  It is an **interval**, not a tight value (survey finding: status "gap"); the recorded
interval is stated and the exact minimum stays open.

Source: [Kaur2026Dynamic] (arXiv v2; the paper writes `f` for the survey's `μ`, the number of
footprint edges the adversary may remove per round, Def. 1, p.5):
* **upper**, Thm 5.2, p.23: `6f` agents solve f-BHS (within `3Δn(Δ+1)^{2f+n}(n-1)^{2f}` rounds,
  read from Thm 1.2, p.7; the time is left finite).  The program is chosen after `μ`, since the
  paper does not say whether the `6f` agents know `f`.
* **lower**, Thm 4.1, p.21: "f-BHS cannot be solved by 2f+1 agents, even if infinite memory,
  co-located at a safe node, no prior knowledge of f" (adversary on `K_{f+2}`).  Stated per `μ`
  (an impossibility for each `f` is the same for one program as for a program per `f`).

`μ = 1` gives `4 … 6`; the six-agent `O(m^2)` row stays
`obligation_Kaur2026Dynamic_dynamic_whiteboards_0`, unchanged.  The quantity `μ` is the instance's
missing-edge budget, `M.q` of `Model.WithNat "missingEdges"`.  **No intended model yet**:
`black-hole-search` has no dynamic model (`Assemble/BlackHole.lean` assembles `static` only), as
for the variant's other rows. -/
def obligation_optimal_agents_dynamic_whiteboards (M : Model.WithNat "missingEdges")
    (hassumptions : M.assumptions = Claims.black_hole_search.assumptions_dynamic_whiteboards) :
    Prop :=
  (∀ μ : ℕ, 1 ≤ μ → ClaimOn M.toModel (fun w => M.q w = μ) (Bound.atMost (fun _ => 6 * μ))
    Bound.finite Bound.finite Bound.finite) ∧
  (∀ μ : ℕ, 1 ≤ μ → QuestionOn M.toModel (fun w => M.q w = μ)
    (Bound.atMost (fun _ => 2 * μ + 1)) Bound.finite Bound.finite Bound.finite)

/-! ## Sanity checks of the scope assumption lists -/

open MobilityMatters.Survey.BlackHoleSearch.Models in
/-- The size-unknown scope of `async_ring` carries the preview's list. -/
theorem model_async_ring_size_unknown_assumptions_check :
    model_async_ring_size_unknown.assumptions = assumptions_async_ring_size_unknown := rfl

open MobilityMatters.Survey.BlackHoleSearch.Models in
/-- The size-unknown scope of `async_whiteboards` carries the preview's list. -/
theorem model_async_whiteboards_size_unknown_assumptions_check :
    model_async_whiteboards_size_unknown.assumptions =
      assumptions_async_whiteboards_size_unknown := rfl

open MobilityMatters.Survey.BlackHoleSearch.Models in
/-- The cut-vertex scope of `async_whiteboards` carries the preview's list. -/
theorem model_async_whiteboards_cut_vertex_assumptions_check :
    model_async_whiteboards_cut_vertex.assumptions = assumptions_async_whiteboards_cut_vertex :=
  rfl

/-- The scope lists are the variants' generated lists with the scope pair appended. -/
theorem scope_lists_append :
    assumptions_async_ring_size_unknown =
        Claims.black_hole_search.assumptions_async_ring ++ [("knowledge", "size-unknown")] ∧
      assumptions_async_whiteboards_size_unknown =
        Claims.black_hole_search.assumptions_async_whiteboards ++
          [("knowledge", "size-unknown")] ∧
      assumptions_async_whiteboards_cut_vertex =
        Claims.black_hole_search.assumptions_async_whiteboards ++
          [("connectivity", "cut-vertex-not-home")] :=
  ⟨rfl, rfl, rfl⟩

end black_hole_search

end Previews
