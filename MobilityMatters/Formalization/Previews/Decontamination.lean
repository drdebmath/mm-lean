module

public import MobilityMatters.Formalization.TeamFromInstance.Programs
public import MobilityMatters.Formalization.TeamFromInstance.TeamRatio
public import MobilityMatters.Survey.Decontamination.MonotoneSearchModel
public import MobilityMatters.Formalization.Claims.Decontamination.Hypercube

@[expose] public section

/-!
# Statement preview: `decontamination` trees / hypercube / unknown-monotone (task #56, step 2a, 16 Nov 2026)

NOT GENERATED. The exact definitions `scripts/formalize.py` is to emit (step 2b, coordinator) into
`Formalization/Claims/Decontamination/{Hypercube,UnknownMonotone}.lean`, namespace
`Claims.decontamination`, for the entries the coordinator approved (APPROVAL #56 (1/2) and (2/2),
notes of 15 Nov 2026; APPROVAL #56 step 2a (1/2) and (2/2), notes of 16 Nov 2026, which replace
the E3 shape over a free `M`).  They are written here in the namespace `Previews.decontamination` so that
they do not clash with the generated names.  Each is a statement only: no proof is given (status
STATED ONLY).

**New modules** (additive; no existing declaration changes):
`Survey/Decontamination/SearchNumber.lean` (the benchmark `mcsNumber`, the home-base class
`homeBase_unknown_monotone`, the binding `searchNumber_unknown_monotone`),
`Survey/Decontamination/MonotoneSearchModel.lean` (the pinned lower-bound sibling
`model_unknown_monotone_lb`, with `homeBase_lb` and `searchNumber_lb`) and
`Formalization/TeamFromInstance/TeamRatio.lean` (the shape `NeedsTeamRatio`).

E3 is a **closed** proposition: the model, the benchmark and the instance class are pinned, with
no free parameter (a free `opt` or `instances` would be trivialisable: `instances := True` restores
scattered starts).  If step 2b cannot emit the pinned row into
`Claims/Decontamination/UnknownMonotone.lean` within the closure budget, E3 stays here and the
Claims file keeps its `emit_note` (APPROVAL #56 step 2a (2/2)).

| entry | source | Lean | status |
|---|---|---|---|
| hypercube, optimality agents (`Θ(n/√log n)`) | [Flocchini2008Hypercubes] Thm 1 p. 169; Thms 2-4 p. 172 | `obligation_optimal_agents_hypercube` | STATED ONLY |
| its lower half is the existing lower-bound row | -- | `obligation_optimal_agents_hypercube_iff` | PROVED (`Iff.rfl`) |
| its upper half implies the existing result row | -- | `obligation_optimal_agents_hypercube_result` | PROVED |
| unknown-monotone, lower bound 0 (`Ω(n/log n)·opt`) | [Ilcinkas2009Monotonicity] Thm 2 (HAL p. 3; §1.2 p. 2) | `obligation_lb_Ilcinkas2009Monotonicity_unknown_monotone_0` (over `model_unknown_monotone_lb`) | STATED ONLY |
| it is the shape at the sibling, with the benchmark and the home-base class | -- | `obligation_lb_Ilcinkas2009Monotonicity_unknown_monotone_0_iff` | PROVED (`Iff.rfl`) |
| trees, optimality agents ("Optimal team size") | [Barriere2002Capture] Thm 1 p. 202; Lemma 8 p. 205; Lemma 9, Thm 2 p. 206 | none | NOT STATED (report-only, APPROVAL E1: no trees model populates the benchmark; Barriere's `cs(T)` is an edge-search number on weighted trees) |
| unknown-monotone, optimality agents (competitive ratio `Θ(n/log n)`) | [Ilcinkas2009Monotonicity] Thm 2; Thm 4 (HAL p. 11) | none | REPORT ONLY: asynchronous edge clearing with writable whiteboards; mc_search uses `O(n)` bits of board space (hub task 96: the upper half, Theorem 4, is NOT STATED) |
-/

namespace Previews

open MobilityMatters.Formalization

namespace decontamination

/-! ## E2: the variant `hypercube`, optimality of the measure `agents` -/

/-- **Survey optimality [Flocchini2008Hypercubes]**: the measure `agents` of the variant
"Hypercubes" is tight, `Θ(n/\\sqrt{\\log n})`.
Upper half: [Flocchini2008Hypercubes] **Theorem 3, p. 172**: Algorithm Clean decontaminates the
hypercube with `O(n/√log n)` agents, "which is optimal"; **Theorem 2, p. 172**: the cleaning is
monotone (the class `programs`, as in the lower-bound row); **Theorem 4, p. 172**: `O(n log n)`
moves and time, the time of the existing result row `obligation_Flocchini2008Hypercubes_hypercube_0`.
Lower half: [Flocchini2008Hypercubes] **Theorem 1, p. 169**: "To solve the connected monotone
search problem, Ω(n/√log n) agents are required"; it is the existing row
`obligation_lb_Flocchini2008Hypercubes_hypercube_0`, verbatim.
The source's `O(g)` agents read as a team class: every team of at least `A·g + A`.
The paper's model: a coordinator agent, distinct identifiers, `O(log n)` memory, agents that know
the hypercube (the variant's `knowledge = known`). -/
def obligation_optimal_agents_hypercube (M : Model)
    (hassumptions : M.assumptions = Claims.decontamination.assumptions_hypercube)
    (programs : M.Algo → Prop) : Prop :=
  (∃ A : ℕ, ClaimT (M.onPrograms programs)
      (Bound.atLeast (fun w => A * (M.size w / Nat.sqrt (Nat.log2 (M.size w))) + A))
      (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w * Nat.log2 (M.size w))))) ∧
    NeedsOmegaEach (M.onPrograms programs) (fun alg w => (M.onPrograms programs).teamAt alg w)
      (fun w => (M.size w / Nat.sqrt (Nat.log2 (M.size w))))

/-- The lower half of E2 is the existing lower-bound row, verbatim. -/
theorem obligation_optimal_agents_hypercube_iff (M : Model)
    (h : M.assumptions = Claims.decontamination.assumptions_hypercube) (programs : M.Algo → Prop) :
    obligation_optimal_agents_hypercube M h programs ↔
      (∃ A : ℕ, ClaimT (M.onPrograms programs)
        (Bound.atLeast (fun w => A * (M.size w / Nat.sqrt (Nat.log2 (M.size w))) + A))
        (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w * Nat.log2 (M.size w))))) ∧
      Claims.decontamination.obligation_lb_Flocchini2008Hypercubes_hypercube_0 M h programs :=
  Iff.rfl

/-- The upper half of E2 implies the existing result row (a claim in the class is a claim). -/
theorem obligation_optimal_agents_hypercube_result (M : Model)
    (h : M.assumptions = Claims.decontamination.assumptions_hypercube) (programs : M.Algo → Prop)
    (hopt : obligation_optimal_agents_hypercube M h programs) :
    Claims.decontamination.obligation_Flocchini2008Hypercubes_hypercube_0 M h := by
  obtain ⟨⟨A, hA⟩, _⟩ := hopt
  exact ⟨A, ClaimT.of_onPrograms hA⟩

/-! ## E3: the variant `unknown-monotone`, lower bound 0 (pinned at the lower-bound sibling) -/

section E3

open MobilityMatters.Survey.Decontamination.Models

/-- **Survey lower bound [Ilcinkas2009Monotonicity]** on the measure `agents`: at least
`\\Omega(n/\\log n)\\cdot\\text{opt}`.  Bottleneck: unknown topology.
Preconditions: monotone connected strategies; holds even for synchronous agents.
Source: [Ilcinkas2009Monotonicity] **Theorem 2** (HAL manuscript p. 3; §1.2, p. 2: "for any
distributed protocol P, there exists a constant c such that for any sufficiently large n, there
exists a n-node graph G with a homebase v0 ∈ V(G), such that P requires at least c·(n/log n)·
mcs(G, v0) searchers to clear G, starting from v0. Note that this n-node graph G is a tree with
maximum degree 3").
**Model.** The pinned sibling `model_unknown_monotone_lb`
(`Survey/Decontamination/MonotoneSearchModel.lean`) is the corrected variant with
`nodeMemory := .whiteboard` (adversary-written, read-only boards; hub task 96,
`axes_unknown_monotone_lb_eq_variant`).  Distinct identifiers, synchronous rounds and
`Knowledge.Unknown` are the readings for Theorem 2; `parts_unknown_monotone_lb_read` checks
monotone connected node clearing.  The engine's board snapshots are adversary-supplied and
read-only.  The source permits writes under fair mutual exclusion (§1.1); `O(n)` bits is
mc_search's use (§1.2).
**Benchmark.** `searchNumber_lb`, the search number `mcsNumber` of the instance's graph from the
home base: the node version of Ilcinkas's **edge**-search number `mcs(G, v₀)`, the family's
modelling choice (APPROVAL #56, Q2).  **Instances.** The home-base class `homeBase_lb` (all the
agents start on one node).  **Ratio.** `n / log n` reads `M.size w / Nat.log2 (M.size w)`.
The paper's witness graphs are trees of maximum degree 3; the shape asks only for some instance. -/
def obligation_lb_Ilcinkas2009Monotonicity_unknown_monotone_0 : Prop :=
  NeedsTeamRatio model_unknown_monotone_lb searchNumber_lb
    (fun w => (model_unknown_monotone_lb.size w / Nat.log2 (model_unknown_monotone_lb.size w)))
    homeBase_lb

/-- E3 unfolds to the competitive-ratio shape at the sibling. -/
theorem obligation_lb_Ilcinkas2009Monotonicity_unknown_monotone_0_iff :
    obligation_lb_Ilcinkas2009Monotonicity_unknown_monotone_0 ↔
      ∀ alg : model_unknown_monotone_lb.Algo, ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ,
        ∃ w : model_unknown_monotone_lb.World,
          model_unknown_monotone_lb.admits alg w ∧ homeBase_lb w ∧
            N ≤ model_unknown_monotone_lb.size w ∧ 0 < searchNumber_lb w ∧
            searchNumber_lb w ≤ model_unknown_monotone_lb.teamAt alg w ∧
            model_unknown_monotone_lb.size w / Nat.log2 (model_unknown_monotone_lb.size w) *
                searchNumber_lb w ≤ c * (model_unknown_monotone_lb.teamAt alg w + 1) ∧
            ¬ model_unknown_monotone_lb.Solves alg w :=
  Iff.rfl

end E3

end decontamination

end Previews
