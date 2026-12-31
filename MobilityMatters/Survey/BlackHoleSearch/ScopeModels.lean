module

public import MobilityMatters.Assemble.BlackHoleScopes
public import MobilityMatters.Survey.BlackHoleSearch.Models.AsyncRing
public import MobilityMatters.Survey.BlackHoleSearch.Models.AsyncWhiteboards

@[expose] public section

/-!
# Scope models of `black-hole-search`: unknown size and a cut vertex (task #55, step 2a)

NOT GENERATED (APPROVAL #55: outside the generated directory `Models/`).  The models over which the
survey's impossibilities "if `n` is unknown" ([Dobrev2007Ring] Lemma 2; [Dobrev2006Searching]
Cor. 2.4) and "if the graph has a cut vertex other than the home base" ([Dobrev2006Searching]
Cor. 2.3) are stated.  Each is a sibling of a variant's model, built by
`Assemble/BlackHoleScopes.lean` from the variant's own axes and the family's goal; the variants'
models (`model_async_ring`, `model_async_whiteboards`) are unchanged.

| declaration | scope of | status |
|---|---|---|
| `model_async_ring_size_unknown` | `async_ring`, size-uniform programs | DEFINED |
| `model_async_whiteboards_size_unknown` | `async_whiteboards`, size-uniform programs | DEFINED |
| `model_async_whiteboards_cut_vertex` | `async_whiteboards`, graphs with a cut vertex `c ≠ h` | DEFINED |
| `…_assumptions` | the assumption lists (`rfl`) | PROVED |
| `…_inhabited` | some program admits some instance | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BlackHole MobilityMatters.Assemble.BlackHoleScopes

/-- **The size-unknown scope of `async_ring`**: the model of the variant with the algorithms
restricted to the size-uniform ones (one protocol for every ring size; [Dobrev2007Ring], Lemma 2,
p.71). -/
noncomputable def model_async_ring_size_unknown : Model :=
  assembleSizeUnknown axes_async_ring familyGoal

/-- **The size-unknown scope of `async_whiteboards`**: the model of the variant with the
algorithms restricted to the size-uniform ones ([Dobrev2006Searching], Cor. 2.4, p.6). -/
noncomputable def model_async_whiteboards_size_unknown : Model :=
  assembleSizeUnknown axes_async_whiteboards familyGoal

/-- **The cut-vertex scope of `async_whiteboards`**: simple connected graphs with a cut vertex
other than the home base, the variant's algorithms (the agents know `n`), goal and cost
([Dobrev2006Searching], Cor. 2.3, p.6). -/
noncomputable def model_async_whiteboards_cut_vertex : Model :=
  assembleCutVertex axes_async_whiteboards familyGoal

/-- The assumptions of the size-unknown scope of `async_ring`. -/
theorem model_async_ring_size_unknown_assumptions :
    model_async_ring_size_unknown.assumptions =
      [("appearance", "initial"), ("direction", "undirected"), ("dynamics", "static"),
        ("faults", "none"), ("marking", "whiteboards"), ("topology", "ring"),
        ("knowledge", "size-unknown")] := rfl

/-- The assumptions of the size-unknown scope of `async_whiteboards`. -/
theorem model_async_whiteboards_size_unknown_assumptions :
    model_async_whiteboards_size_unknown.assumptions =
      [("appearance", "initial"), ("direction", "undirected"), ("dynamics", "static"),
        ("faults", "none"), ("marking", "whiteboards"), ("knowledge", "size-unknown")] := rfl

/-- The assumptions of the cut-vertex scope of `async_whiteboards`. -/
theorem model_async_whiteboards_cut_vertex_assumptions :
    model_async_whiteboards_cut_vertex.assumptions =
      [("appearance", "initial"), ("direction", "undirected"), ("dynamics", "static"),
        ("faults", "none"), ("marking", "whiteboards"),
        ("connectivity", "cut-vertex-not-home")] := rfl

/-- **Non-vacuity**: a size-uniform algorithm admits a ring. -/
theorem model_async_ring_size_unknown_inhabited :
    ∃ alg w, model_async_ring_size_unknown.admits alg w :=
  assembleSizeUnknown_inhabited _ _

/-- **Non-vacuity**: a size-uniform algorithm admits a simple 2-connected graph. -/
theorem model_async_whiteboards_size_unknown_inhabited :
    ∃ alg w, model_async_whiteboards_size_unknown.admits alg w :=
  assembleSizeUnknown_inhabited _ _

/-- **Non-vacuity**: an algorithm admits a graph with a cut vertex other than the home base
(the path `h – c – x`, `pathCutInst`). -/
theorem model_async_whiteboards_cut_vertex_inhabited :
    ∃ alg w, model_async_whiteboards_cut_vertex.admits alg w :=
  assembleCutVertex_inhabited _ _

end MobilityMatters.Survey.BlackHoleSearch.Models
