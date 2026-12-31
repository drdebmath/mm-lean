module

public import MobilityMatters.Formalization.Framework.Real
public import MobilityMatters.Formalization.Framework.Beats
public import MobilityMatters.Formalization.Framework.MetricPatrolQuantities
public import MobilityMatters.Assemble.Patrolling.MetricGraph
public import MobilityMatters.Formalization.Claims.Patrolling.Segment
public import MobilityMatters.Formalization.Claims.Patrolling.GraphFaulty
public import MobilityMatters.Survey.Patrolling.Models.Segment

@[expose] public section

/-!
# Statement preview: the variants `segment` and `graph_faulty` of `patrolling` (task #57, step 2a, 16 Nov 2026)

NOT GENERATED.  The exact definitions `scripts/formalize.py` is to emit (step 2b, coordinator) into
`Formalization/Claims/Patrolling/{Segment,GraphFaulty}.lean`, namespace `Claims.patrolling`, for
the entries the coordinator approved (APPROVAL #57, notes of 15 Nov 2026, decisions D1-D7).  They
are written here in the namespace `Previews.patrolling` so that they do not clash with the
generated names.  Each is a statement only: no proof is given (status STATED ONLY).

**New shapes and quantities.**  E1 uses the new shape `RBeatsAt` (`Framework/Beats.lean`, D1).
E2 and E4 take an extra explicit argument `(Q : MetricPatrolQuantities M)`
(`Framework/MetricPatrolQuantities.lean`, D2); their intended model is the new additive metric
model `MobilityMatters.Assemble.Patrolling.MetricGraph.model_graph_faulty_metric` with its genuine
quantities `metricQuantities` (`Assemble/Patrolling/MetricGraph.lean`, D3), checked to typecheck
at the end of this file.  The generated `model_graph_faulty` is unchanged (D7).

**Non-vacuity at the intended model (revision of 16 Nov 2026, review of task #57).**  The first
version of the metric model admitted no strategy at all (an edgeless instance made every
`Strategy` have team `0`), so its lower-bound rows were vacuous and its upper-bound rows false.
The model's instances now carry an edge (the paper's robots walk in `D_G`, the union of the
edges, §1.1 p. 927), and the end of this file checks, at the intended model:
`graph_faulty_metric_solving_witness` (a strategy with the paper's `k = 2` and `f = 1` is
admitted by an instance of the rows' domain and meets the goal there) and
`graph_faulty_metric_domain_admitted` (for every team `k ≥ 2` of the upper-bound rows, a strategy
with that team admits an instance of their domain).  The definitions of the three rows are
unchanged by the revision.

**Correction pass (FOLLOW-UP #57, 16 Nov 2026).**  (1) `graph_faulty_metric_solves_all`: every
admitted instance is admitted by a strategy meeting the goal on every instance it admits, so the
`RNeedsAt` rows are not satisfied by vacuity.  (2) `graph_faulty_metric_eulerian_domain_admitted`:
for every `k ≥ 2`, an admitted Eulerian instance of the domain (the triangle), so conjunct (iii)
has a non-empty domain.  (3) `segment_beats_witness_genuine`: at the generated `model_segment`,
every witness of `obligation_lb_Kawamura2015Fence_segment_0` has positive speeds, a positive fence
length and a non-negative cost below a positive partition value -- no junk witness.  These checks
are not emitted by the generator; the three row definitions are unchanged.

**Pages.**  [Kawamura2015Fence]: arXiv 1407.8194v1, printed page = PDF page.
[Czyzowicz2017Patrolmen]: Algorithmica 79 (2017) 925-940, journal pages.

| entry | source | Lean | status |
|---|---|---|---|
| segment, lower bound 0 ("partition is not optimal", `k = 6`) | [Kawamura2015Fence] Thm 1, p. 2 (Fig. 1, pp. 2-3) | `obligation_lb_Kawamura2015Fence_segment_0` | STATED ONLY |
| graph-faulty, lower bound 0 (`(f+1)|E|/k`) | [Czyzowicz2017Patrolmen] Thm 3 p. 933, via Lemma 1 p. 932 | `obligation_lb_Czyzowicz2017Patrolmen_graph_faulty_0` | STATED ONLY |
| graph-faulty, optimality time (Thm 3 upper, Thm 3 lower, Cor 1) | [Czyzowicz2017Patrolmen] Thm 3 p. 933, Cor 1 p. 934 | `obligation_optimal_time_graph_faulty` | STATED ONLY |
| graph-faulty, optimality time, "`CPT(G)/|E| ≤ 2`" | the survey's gloss; not in the paper | none (docstring only) | NOT STATED (report-only, CORRECTION on E4 (iv)) |
| graph-faulty, lower bound 1 (NP-hard) | [Czyzowicz2017Patrolmen] Thm 4, p. 935 | none (the generated `emit_note` stays) | NOT STATED (report-only, D6: no complexity/reduction framework) |
-/

namespace Previews

open MobilityMatters.Formalization

namespace patrolling

/-! ## The variant `segment` -/

/-- **Survey lower bound [Kawamura2015Fence]** on the measure `time`: \\text{partition is not
optimal}.  Bottleneck: distinct speeds.  Precondition: counterexample with `k = 6` agents.
Source: [Kawamura2015Fence] **Theorem 1, p. 2**: "There are settings of agents' speeds for which
the partition-based strategy is not optimal."  The witness (Fig. 1, pp. 2-3): six agents of speeds
`1, 1, 1, 1, 7/3, 1/2` patrol a fence of length `7/2` with idle time `1`, while the partition-based
strategy, with idle time `1`, patrols only a fence of length `(Σ v_i)/2 = 41/12 < 7/2`.
The partition-based strategy's idle time on the model's fence of length `L` is `2L / Σ_{i<k} v_i`
(the reviewed value of `obligation_Czyzowicz2011Patrolling_segment_0`), so "not optimal" is: some
admitted instance with `k = 6` robots on which some strategy patrols with idle time strictly below
`2L / Σ_{i<k} v_i`.  The survey's `k = 6` pins the team; the witness speeds and length are not
pinned (APPROVAL D1); the paper's remark that the construction extends to every `k ≥ 6` is not
stated. -/
def obligation_lb_Kawamura2015Fence_segment_0 (M : Model)
    (hassumptions : M.assumptions = Claims.patrolling.assumptions_segment) : Prop :=
  RBeatsAt M (fun w => M.team w = 6)
    (fun w => (((2 : ℝ) * (M.realParam .fenceLength w)) /
      (∑ i ∈ Finset.range (M.team w), M.realParam (.speedOf i) w)))

/-! ## The variant `graph_faulty` -/

/-- **Survey lower bound [Czyzowicz2017Patrolmen]** on the measure `time`: at least `(f+1)|E|/k`.
Bottleneck: faulty reports.
Source: [Czyzowicz2017Patrolmen] **Theorem 3, p. 933**: "For any connected graph G, and k ≥ 2
robots, at most f of which are faulty, (f ≤ k − 1), we have that (f+1)|E|/k ≤ π^f_k(G) ≤
(f+1)CPT(G)/k"; the lower half is **Lemma 1, p. 932**, applied to the set of all edges.
Preconditions: any connected graph (the model's instances are connected), `k ≥ 2`, `f ≤ k − 1`
(the domain `D`).  The survey's second precondition, "every point must be passed by at least
`f+1` robots within each idle window", is the argument of Lemma 1 and the model's goal, not a
hypothesis.  Read per instance (`p = id`): the instance has no adversary part, the faulty set is
inside `Solves` (APPROVAL D4).  `|E|` is `Q.edgesLength`, `f` is `Q.faultBudget`, `k` is the
instance's team. -/
def obligation_lb_Czyzowicz2017Patrolmen_graph_faulty_0 (M : Model) (Q : MetricPatrolQuantities M)
    (hassumptions : M.assumptions = Claims.patrolling.assumptions_graph_faulty) : Prop :=
  RNeedsAt M (fun w => w) (fun w => 2 ≤ M.team w ∧ Q.faultBudget w + 1 ≤ M.team w)
    (fun w => (((Q.faultBudget w : ℝ) + 1) * Q.edgesLength w) / (M.team w : ℝ))

/-- **Survey optimality**: the measure `time` of the variant "Graphs with faulty patrollers" is
tight.  Survey note: "Exact on Eulerian graphs; within a factor `CPT(G)/|E| ≤ 2` in general."
Sources: [Czyzowicz2017Patrolmen] **Theorem 3, p. 933** (both sides, quoted at
`obligation_lb_Czyzowicz2017Patrolmen_graph_faulty_0`) and **Corollary 1, p. 934**: "For any
connected Eulerian graph G, and k ≥ 2 robots, at most f of which are faulty (f ≤ k − 1), we have
that π^f_k(G) = (f+1)|E|/k."  The conjunction of
(i) Theorem 3, upper bound: for every team `k ≥ 2`, a strategy for that team (robots equally
spaced along a Chinese postman tour) patrols every admitted instance of the domain within
`(f+1)·CPT(G)/k`;
(ii) Theorem 3, lower bound: the statement of `obligation_lb_Czyzowicz2017Patrolmen_graph_faulty_0`;
(iii) Corollary 1: for every team `k ≥ 2`, a strategy patrols every admitted Eulerian instance of
the domain within `(f+1)|E|/k` (with (ii), the idle time is exactly `(f+1)|E|/k` there).
The domain is `2 ≤ k` and `f + 1 ≤ k`.  The team is quantified before the strategy, as in the
segment precedent `obligation_Czyzowicz2011Patrolling_segment_0` (APPROVAL, CORRECTION on E4).
The survey's factor `CPT(G)/|E| ≤ 2` (the edge-doubling bound) is not stated in the paper and is
not stated here (APPROVAL, CORRECTION on E4 (iv), report-only). -/
def obligation_optimal_time_graph_faulty (M : Model) (Q : MetricPatrolQuantities M)
    (hassumptions : M.assumptions = Claims.patrolling.assumptions_graph_faulty) : Prop :=
  (∀ k : ℕ, 2 ≤ k → RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite)
    (fun w => 2 ≤ M.team w ∧ Q.faultBudget w + 1 ≤ M.team w)
    (fun w => (((Q.faultBudget w : ℝ) + 1) * Q.cptLength w) / (M.team w : ℝ))) ∧
  RNeedsAt M (fun w => w) (fun w => 2 ≤ M.team w ∧ Q.faultBudget w + 1 ≤ M.team w)
    (fun w => (((Q.faultBudget w : ℝ) + 1) * Q.edgesLength w) / (M.team w : ℝ)) ∧
  (∀ k : ℕ, 2 ≤ k → RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite)
    (fun w => (2 ≤ M.team w ∧ Q.faultBudget w + 1 ≤ M.team w) ∧ Q.eulerian w)
    (fun w => (((Q.faultBudget w : ℝ) + 1) * Q.edgesLength w) / (M.team w : ℝ)))

/-! ## Checks: the intended model and quantities typecheck -/

open MobilityMatters.Assemble.Patrolling.MetricGraph in
/-- The metric model's assumptions are the variant's literal list. -/
theorem model_graph_faulty_metric_assumptions :
    model_graph_faulty_metric.assumptions = Claims.patrolling.assumptions_graph_faulty := rfl

open MobilityMatters.Assemble.Patrolling.MetricGraph in
/-- The graph-faulty rows instantiated at the metric model with its genuine quantities. -/
example : Prop :=
  obligation_lb_Czyzowicz2017Patrolmen_graph_faulty_0 model_graph_faulty_metric metricQuantities
    model_graph_faulty_metric_assumptions ∧
  obligation_optimal_time_graph_faulty model_graph_faulty_metric metricQuantities
    model_graph_faulty_metric_assumptions

open MobilityMatters.Assemble.Patrolling.MetricGraph in
/-- **Non-vacuity of the graph-faulty rows' quantifiers at the intended model** (review of task
#57, 16 Nov 2026): some strategy, with the paper's team `k = 2` and budget `f = 1`, is admitted
by an instance of the rows' domain (`2 ≤ k`, `f + 1 ≤ k`) and meets the goal there.  The set of
algorithms the lower bound (`RNeedsAt`) speaks of is not excluded by the model; a strategy that
meets the goal on **every** admitted instance is Theorem 3's upper bound, which is row (i)
itself (STATED ONLY). -/
theorem graph_faulty_metric_solving_witness :
    ∃ (alg : model_graph_faulty_metric.Algo) (w : model_graph_faulty_metric.World),
      model_graph_faulty_metric.admits alg w ∧
      (2 ≤ model_graph_faulty_metric.team w ∧
        metricQuantities.faultBudget w + 1 ≤ model_graph_faulty_metric.team w) ∧
      model_graph_faulty_metric.Solves alg w :=
  ⟨sweepStrategy 2, witnessInstance, witness_admitted_solves.1, witness_admitted_solves.2.1,
    witness_admitted_solves.2.2.1⟩

open MobilityMatters.Assemble.Patrolling.MetricGraph in
/-- **The domain clause of the upper-bound rows can be met for every team they name**: for every
`k ≥ 2`, a strategy with team `k` (`Bound.exact k` on `agents`) admits an instance of the domain
of conjunct (i) of `obligation_optimal_time_graph_faulty`.  (Conjunct (iii) also asks for an
Eulerian instance: `graph_faulty_metric_eulerian_domain_admitted`.) -/
theorem graph_faulty_metric_domain_admitted (k : ℕ) (hk : 2 ≤ k) :
    ∃ alg : model_graph_faulty_metric.Algo,
      Bound.holds (Bound.exact k) (fun _ : model_graph_faulty_metric.World =>
        model_graph_faulty_metric.agents alg) ∧
      ∃ w : model_graph_faulty_metric.World, model_graph_faulty_metric.admits alg w ∧
        (2 ≤ model_graph_faulty_metric.team w ∧
          metricQuantities.faultBudget w + 1 ≤ model_graph_faulty_metric.team w) :=
  ⟨sweepStrategy k, fun _ => rfl, exists_admitted_in_domain (sweepStrategy k) hk⟩

open MobilityMatters.Assemble.Patrolling.MetricGraph in
/-- **Full non-vacuity of the lower bound at the intended model** (FOLLOW-UP #57 (1), 16 Nov
2026): every admitted instance `w₀` is admitted by a strategy -- the tour strategy with its team,
`MetricGraph.tourStrategy` -- that meets the goal on **every** instance it admits.  So the
hypothesis `∀ w, M.admits alg w → M.Solves alg w` of `RNeedsAt` in
`obligation_lb_Czyzowicz2017Patrolmen_graph_faulty_0` and in conjunct (ii) of
`obligation_optimal_time_graph_faulty` is met for every `w₀` of the domain: the rows are not true
by vacuity.  (The tour's declared idle time is crude; it is not Theorem 3's upper bound.) -/
theorem graph_faulty_metric_solves_all (w₀ : model_graph_faulty_metric.World) :
    ∃ alg : model_graph_faulty_metric.Algo, model_graph_faulty_metric.admits alg w₀ ∧
      ∀ w : model_graph_faulty_metric.World, model_graph_faulty_metric.admits alg w →
        model_graph_faulty_metric.Solves alg w :=
  ⟨tourStrategy w₀.k, rfl, tourStrategy_solves w₀.k⟩

open MobilityMatters.Assemble.Patrolling.MetricGraph in
/-- **The domain clause of conjunct (iii) can be met for every team it names** (FOLLOW-UP #57
(2), 16 Nov 2026): for every `k ≥ 2`, a strategy with team `k` admits an **Eulerian** instance of
the domain (`2 ≤ k`, `f + 1 ≤ k`): the triangle with `k` robots and `f = k - 1`. -/
theorem graph_faulty_metric_eulerian_domain_admitted (k : ℕ) (hk : 2 ≤ k) :
    ∃ alg : model_graph_faulty_metric.Algo,
      Bound.holds (Bound.exact k) (fun _ : model_graph_faulty_metric.World =>
        model_graph_faulty_metric.agents alg) ∧
      ∃ w : model_graph_faulty_metric.World, model_graph_faulty_metric.admits alg w ∧
        ((2 ≤ model_graph_faulty_metric.team w ∧
          metricQuantities.faultBudget w + 1 ≤ model_graph_faulty_metric.team w) ∧
          metricQuantities.eulerian w) :=
  ⟨tourStrategy k, fun _ => rfl, triangleInstance k hk, rfl,
    ⟨⟨show 2 ≤ k from hk, show k - 1 + 1 ≤ k by omega⟩, triangleInstance_eulerian k hk⟩⟩

/-! ## Check: no junk witness for the `segment` row at the generated model (FOLLOW-UP #57 (3)) -/

open MobilityMatters.Search MobilityMatters.Assemble.Search MobilityMatters.Survey.Patrolling.Models in
/-- At the generated `model_segment`, every robot's speed is positive (the `distinct` speed
profile, `Assemble/Search/Assumptions/Model/Speeds/Distinct.lean`). -/
theorem segment_speed_pos (w : model_segment.World) (i : ℕ) :
    0 < model_segment.realParam (.speedOf i) w := w.2.2.2.2.2.2.2.1.1 i

open MobilityMatters.Search MobilityMatters.Assemble.Search MobilityMatters.Survey.Patrolling.Models in
/-- At `model_segment`, the sum of the speeds of the team is positive (the team has `k ≥ 1`
robots, `Robots.Any`): the partition value `2L / Σ v_i` is not a division by zero. -/
theorem segment_speedSum_pos (w : model_segment.World) :
    0 < ∑ i ∈ Finset.range (model_segment.team w), model_segment.realParam (.speedOf i) w :=
  Finset.sum_pos (fun i _ => segment_speed_pos w i) ⟨0, Finset.mem_range.mpr w.2.1⟩

open MobilityMatters.Search MobilityMatters.Assemble.Search MobilityMatters.Survey.Patrolling.Models in
/-- At `model_segment`, the real measure is the declared idle time `fenceBound` (the expectation
of a value that does not depend on the coins). -/
theorem segment_cost_eq (alg : model_segment.Algo) (w : model_segment.World) :
    model_segment.cost alg w = alg.1.fenceBound w.1.len w.1.k w.1.speeds :=
  SearchDistribution.expect_const _ _

open MobilityMatters.Search MobilityMatters.Assemble.Search MobilityMatters.Survey.Patrolling.Models in
/-- At `model_segment`, a strategy that meets the goal has a non-negative real measure: the fence
contains the start, and `Idle` asks for a visit in every window `[s, s + T]`, so `T ≥ 0`. -/
theorem segment_cost_nonneg_of_solves (alg : model_segment.Algo) (w : model_segment.World)
    (h : model_segment.Solves alg w) : 0 ≤ model_segment.cost alg w := by
  rw [segment_cost_eq]
  have hstart : w.1.start ∈ w.1.fence := by
    rw [w.2.2.2.1.2.1]; exact w.2.2.2.1.2.2
  obtain ⟨_, t, ht, _⟩ := h.2 w.1.start hstart 0 le_rfl
  have := ht.1.trans ht.2
  rw [zero_add] at this
  exact this

open MobilityMatters.Search MobilityMatters.Assemble.Search MobilityMatters.Survey.Patrolling.Models in
/-- **No junk witness for `obligation_lb_Kawamura2015Fence_segment_0` at `model_segment`**
(FOLLOW-UP #57 (3), 16 Nov 2026): any witness `(alg, w)` of the `RBeatsAt` (an admitted strategy
meeting the goal with real measure below the partition value) has a positive fence length, a
positive sum of speeds, a non-negative real measure and a positive partition value.  So the
witness must genuinely beat a positive partition value: neither a zero sum of speeds (division by
zero), nor a non-positive fence, nor a negative declared idle time gives one.  (Worlds with fence
length `0` exist; they are not witnesses, since their partition value is `0`.)  The speeds and the
length of the witness are not pinned (APPROVAL D1). -/
theorem segment_beats_witness_genuine (alg : model_segment.Algo) (w : model_segment.World)
    (hs : model_segment.Solves alg w)
    (hlt : model_segment.cost alg w <
      (2 * model_segment.realParam .fenceLength w) /
        ∑ i ∈ Finset.range (model_segment.team w), model_segment.realParam (.speedOf i) w) :
    0 < model_segment.realParam .fenceLength w ∧
      0 < ∑ i ∈ Finset.range (model_segment.team w), model_segment.realParam (.speedOf i) w ∧
      0 ≤ model_segment.cost alg w ∧
      0 < (2 * model_segment.realParam .fenceLength w) /
        ∑ i ∈ Finset.range (model_segment.team w), model_segment.realParam (.speedOf i) w := by
  have hc := segment_cost_nonneg_of_solves alg w hs
  have hS := segment_speedSum_pos w
  have hpos := lt_of_le_of_lt hc hlt
  refine ⟨?_, hS, hc, hpos⟩
  have := (div_pos_iff_of_pos_right hS).mp hpos
  linarith

open MobilityMatters.Survey.Patrolling.Models in
/-- The generated `model_segment` carries the variant's assumptions, so the `segment` row
applies to it. -/
example : model_segment.assumptions = Claims.patrolling.assumptions_segment := rfl

end patrolling

end Previews
