module

public import MobilityMatters.Formalization.Framework.OutsideClass
public import MobilityMatters.Survey.Dispersion.DirectedOutside
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Directed
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.DirectedHop

@[expose] public section

/-!
# Statement preview: the lower bounds of `dispersion/directed` and `dispersion/directed_hop`
(task #43, step 2a, 16 Nov 2026)

NOT GENERATED. The exact definitions `scripts/formalize.py` is to emit (step 2b, coordinator) into
`Formalization/Claims/Dispersion/Directed.lean` and `.../DirectedHop.lean`, namespace
`Claims.dispersion`, for the entries the coordinator approved (APPROVAL #43, notes of 15 Nov 2026).
They are written here in the namespace `Previews.dispersion` so that they do not clash with the
generated names. Each is a statement only: no proof is given (status STATED ONLY).

The names follow the generator's numbering of the lower bounds of each variant (directed: `0`
`Ω(k)`, `1` `Ω(D²)`, `2` `Ω(k·min{k,φ})`, `3` impossible, `4` memory; directed_hop: `0` `Ω(k)`,
`1` `Ω(D²)`, `2` impossible, `3` memory), the existing rows `_0` and `_4` / `_3` being unchanged.

**Theorem 4 rows** (E1, E4): over the generated models `model_directed` / `model_directed_hop`,
with the existing shape `NeedsOmegaTimeT` and the existing quantity `M.diameter` (the directed
engine's largest directed distance). Nothing new in the model.

**Theorem 2 rows** (E3, E5): over a `ModelWithClass` (`Framework/OutsideClass.lean`), with the
shape `ImpossibleOnClassT`. The intended models are `model_directed_outside` /
`model_directed_hop_outside` (`Survey/Dispersion/DirectedOutside.lean`), whose `toModel` is the
generated model (`rfl`) and whose class is `RootedUnreachable`
(`Assemble/GraphAgents/DirectedOutside.lean`): `k = n` agents with distinct identifiers from
`[0, k + k²)`, all on a node `u` from which some node `v` is unreachable. The class is non-empty
(`model_directed_outside_nonempty`) and outside the admitted instances
(`model_directed_outside_not_admitted`). The checks at the end of this file show that the
intended models meet the obligations' assumption hypotheses.

**Pages.** [Italiano2022Directed]: J. Parallel Distrib. Comput. 204 (2025) 105139, pages of the
PDF (Theorem 2 p. 4; Theorems 4 and 5 p. 5). [Molla2021ByzantineGraphs]: PDF p. 19.

| entry | source | Lean | status |
|---|---|---|---|
| directed, lower bound 1 (time `Ω(D²)`, `k = n`) | [Italiano2022Directed] Thm 4, p. 5 | `obligation_lb_Italiano2022Directed_directed_1` | STATED ONLY |
| directed, lower bound 3 (impossible, not strongly connected) | [Italiano2022Directed] Thm 2 and Remark, p. 4 | `obligation_lb_Italiano2022Directed_directed_3` | STATED ONLY |
| directed_hop, lower bound 1 (time `Ω(D²)`, `k = n`) | [Italiano2022Directed] Thm 4, p. 5 | `obligation_lb_Italiano2022Directed_directed_hop_1` | STATED ONLY |
| directed_hop, lower bound 2 (impossible, not strongly connected) | [Italiano2022Directed] Thm 2 and Remark, p. 4 | `obligation_lb_Italiano2022Directed_directed_hop_2` | STATED ONLY |
| directed, lower bound 2 (time `Ω(k·min{k,φ})`, DFS-based) | [Italiano2022Directed] Thm 5, p. 5 | none (the generated `emit_note` stays) | NOT STATED (report-only, APPROVAL #43) |
| byzantine, lower bound 1 (impossible, `⌈k/n⌉ > ⌈(k-f)/n⌉`) | [Molla2021ByzantineGraphs] Thm 8, p. 19 | none (the generated `emit_note` stays) | NOT STATED (report-only, APPROVAL #43) |

**Report-only entries.**

* *directed, lower bound 2* ([Italiano2022Directed] Theorem 5, p. 5: "For deficiency `d > 0`, any
  DFS traversal based algorithm for Dispersion …"): the paper never defines the class of "DFS
  traversal based" algorithms, so there is no faithful program class to quantify over, and the
  model has no deficiency `φ` (the number of arcs to add to make the digraph Eulerian). Stating it
  over all programs would claim more than the paper; it stays omitted.
* *byzantine, lower bound 1* ([Molla2021ByzantineGraphs] Theorem 8, p. 19): the theorem is about a
  changed goal (at most `⌈(k-f)/n⌉` honest agents per node) and is "only truly meaningful when
  `k > n`" (footnote 12). The variant `byzantine` has `k ≤ n` and `f = 1`, where the precondition
  `⌈k/n⌉ > ⌈(k-f)/n⌉` holds only when `k ≤ f`; it is not a claim of this variant as recorded.
  Survey follow-up: move the entry to a `k > n` variant.
-/

namespace Previews

open MobilityMatters.Formalization

namespace dispersion

/-! ## The variant `directed` -/

/-- **Survey lower bound [Italiano2022Directed]** on the measure `time`: at least
\\Omega(D^2). Bottleneck: collaborative tree exploration. Preconditions: Theorem 4:
deterministic, `k = n`, `D = ω(1)`; a strongly connected digraph built from a tree, after the
exploration bound of [Disser2020General].
Source: [Italiano2022Directed] **Theorem 4, p. 5**: "For `k = n`, there exists a directed graph
`G` with `n` nodes and diameter `D` with `D = ω(1)` such that any deterministic algorithm for
Dispersion requires `Ω(D²)` rounds." The proof takes Disser et al.'s rooted tree of height `h`
(`k = n` robots at the root, `Ω(h²)` rounds) and replaces each edge by two opposite arcs: a
strongly connected digraph, so an admitted instance of the directed engine; its directed
diameter is at most `2h`, so `Ω(h²)` is `Ω(D²)`.
The class is `k = n` (`M.team w = M.size w`); the growth clause of `NeedsOmegaTimeT` (instances
with `D²` at least every `N`) carries `D = ω(1)`; the prover picks the instances (the rooted start
of the proof is one of the model's arbitrary starts). -/
def obligation_lb_Italiano2022Directed_directed_1 (M : Model)
    (hassumptions : M.assumptions = Claims.dispersion.assumptions_directed) : Prop :=
  NeedsOmegaTimeT M (fun w => M.diameter w ^ 2) (fun w => M.team w = M.size w)

/-- **Survey lower bound [Italiano2022Directed]** on the measure `time`: \\text{impossible}.
Bottleneck: no backtracking. Preconditions: Theorem 2: on some digraphs that are not strongly
connected; a rooted start at a node from which some node is unreachable.
Source: [Italiano2022Directed] **Theorem 2 and the Remark after it, p. 4**: "It may not always be
possible to solve Dispersion on a directed graph that is not strongly connected." The proof
(and the Remark) consider "a rooted initial configuration of `n` robots on a node `u` and a node
`v` that is not reachable from `u`": the robots stay in the nodes reachable from `u`, fewer than
`n`, so two of them always share a node.
Over a `ModelWithClass` whose class is the theorem's (intended: `model_directed_outside`, class
`RootedUnreachable`: `k = n`, distinct identifiers from `[0, k + k²)`, rooted at `u`, some `v`
unreachable from `u`; only strong connectivity is dropped from the model's instances, and the
proof's `k = n`, omitted by the survey's record, is kept). `ImpossibleOnClassT`: the class has an
instance, and no program disperses on any instance of it. -/
def obligation_lb_Italiano2022Directed_directed_3 (M : ModelWithClass)
    (hassumptions : M.assumptions = Claims.dispersion.assumptions_directed) : Prop :=
  ImpossibleOnClassT M

/-! ## The variant `directed_hop` -/

/-- **Survey lower bound [Italiano2022Directed]** on the measure `time`: at least
\\Omega(D^2). Bottleneck: collaborative tree exploration. Preconditions: Theorem 4:
deterministic, `k = n`, `D = ω(1)`; a strongly connected digraph built from a tree, after the
exploration bound of [Disser2020General]; stated for any deterministic algorithm, so it holds with
1-hop communication.
Source: [Italiano2022Directed] **Theorem 4, p. 5** (see
`obligation_lb_Italiano2022Directed_directed_1`). Disser et al.'s bound is for robots with global
communication, so it holds for the 1-hop model a fortiori. -/
def obligation_lb_Italiano2022Directed_directed_hop_1 (M : Model)
    (hassumptions : M.assumptions = Claims.dispersion.assumptions_directed_hop) : Prop :=
  NeedsOmegaTimeT M (fun w => M.diameter w ^ 2) (fun w => M.team w = M.size w)

/-- **Survey lower bound [Italiano2022Directed]** on the measure `time`: \\text{impossible}.
Bottleneck: no backtracking. Preconditions: Theorem 2: on some digraphs that are not strongly
connected; a rooted start at a node from which some node is unreachable; stated for any
deterministic algorithm, so it holds with 1-hop communication.
Source: [Italiano2022Directed] **Theorem 2 and the Remark after it, p. 4** (see
`obligation_lb_Italiano2022Directed_directed_3`); the argument (the robots stay in the nodes
reachable from `u`) does not depend on what the robots see.
Intended model: `model_directed_hop_outside` (class `RootedUnreachable`). -/
def obligation_lb_Italiano2022Directed_directed_hop_2 (M : ModelWithClass)
    (hassumptions : M.assumptions = Claims.dispersion.assumptions_directed_hop) : Prop :=
  ImpossibleOnClassT M

/-! ## The intended models meet the assumption hypotheses -/

open MobilityMatters.Survey.Dispersion.Models in
theorem intended_model_directed_assumptions :
    model_directed.assumptions = Claims.dispersion.assumptions_directed :=
  model_directed_assumptions

open MobilityMatters.Survey.Dispersion.Models in
theorem intended_model_directed_hop_assumptions :
    model_directed_hop.assumptions = Claims.dispersion.assumptions_directed_hop :=
  model_directed_hop_assumptions

open MobilityMatters.Survey.Dispersion.Models in
theorem intended_model_directed_outside_assumptions :
    model_directed_outside.assumptions = Claims.dispersion.assumptions_directed :=
  model_directed_assumptions

open MobilityMatters.Survey.Dispersion.Models in
theorem intended_model_directed_hop_outside_assumptions :
    model_directed_hop_outside.assumptions = Claims.dispersion.assumptions_directed_hop :=
  model_directed_hop_assumptions

open MobilityMatters.Survey.Dispersion.Models in
/-- The Theorem 2 rows at their intended models: the first conjunct of `ImpossibleOnClassT` (the
class is non-empty) holds there, so the rows are not vacuous. -/
theorem intended_directed_outside_class_nonempty :
    (∃ w, model_directed_outside.outside w) ∧ (∃ w, model_directed_hop_outside.outside w) :=
  ⟨model_directed_outside_nonempty, model_directed_hop_outside_nonempty⟩

end dispersion

end Previews
