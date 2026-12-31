module

public import MobilityMatters.Formalization.Claims.Rendezvous.LabelledInfiniteTrees
public import MobilityMatters.Formalization.Claims.Rendezvous.LabelledInfiniteTreesSimultaneous
public import MobilityMatters.Formalization.Claims.Rendezvous.Anonymous
public import MobilityMatters.Formalization.TeamFromInstance.Omega
public import MobilityMatters.Formalization.TeamFromInstance.ExpOmega
public import MobilityMatters.Formalization.Framework.NatQuantity

@[expose] public section

/-!
# Statement preview: the rendezvous rows of task #48 (step 2a, 16 Nov 2026)

NOT GENERATED.  The exact definitions `scripts/formalize.py` is to emit (step 2b, coordinator) into
the owned generated files `Formalization/Claims/Rendezvous/<Variant>.lean`, namespace
`Claims.rendezvous`, for the entries the coordinator approved (APPROVAL #48 (1/3)–(3/3), 15 Nov
2026).  They are written here in the namespace `Previews.rendezvous` so that they do not clash with
the generated names.  They are statements only: no proof is given (status STATED ONLY).

Intended model (`Survey/Rendezvous/CoverageModels.lean`): `model_anonymous_far` (`anonymous` over
the runs whose delay is at least the initial distance).  The two [Bhagat2024Deterministic] rows are
generated rows now, read on the `_startBall` models of the same file (hub tasks 310 and 311).

| entry | source | Lean | status |
|---|---|---|---|
| labelled-infinite-trees, lower bound 0 (time, `Ω(ball(d) + d log L)`) | [Bhagat2024Deterministic] Thm 2.2, Cor. 2.3 | promoted to the generated row `Claims.rendezvous.obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_0` on the class `InternalRegular` (hub task 310, R9, 28 Nov 2026); the preview copy is retired | STATED ONLY |
| labelled-infinite-trees-simultaneous, lower bound 0 (same bound) | same | promoted to the generated row `Claims.rendezvous.obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_0` on the class `InternalRegular`, read on `model_labelled_infinite_trees_simultaneous_startBall` (hub task 311, P3, 2 Dec 2026); the preview copy is retired | STATED ONLY |
| anonymous, lower bound 1 (time, `2^{Ω(d)}`) | [Pelc2019Time] Thm 4.1 (PDF p.11 = printed p.10) | `obligation_lb_Pelc2019Time_anonymous_1` | STATED ONLY |
| anonymous-trees-simultaneous, lower bound 0 (memory, `Ω(log ν + log log n)`) | [Fraigniaud2013Delays] Thms 4.2, 4.3 | none | NOT STATED (report-only: the gate of APPROVAL #48 (2/3) failed, the model's memory is not the paper's `log K`) |
| anonymous-trees-simultaneous, optimality memory | [Fraigniaud2013Delays] Thm 4.1 and Thms 4.2, 4.3 | none | NOT STATED (same gate) |
| infinite-degrees, lower bound 0 | [Pattanayak2024Treasure] Prop. 3.1 (p.9) | none | NOT STATED (report-only, APPROVAL #48 (1/3), A3 rejected: time from the later start; finite degrees) |
| node-labels-paths, lower bound 0 and optimality time | [Miller2025Fast] v1 Lemma 4.9, Thm 4.10 | none | NOT STATED (report-only, APPROVAL #48 (2/3): the variant has no model; the view has no node label) |
-/

namespace Previews

open MobilityMatters.Formalization

namespace rendezvous

/-- **Survey lower bound [Pelc2019Time]** on the measure `time`, on the variant "Anonymous agents:
memory": the survey writes "at least 2^{\\Omega(d)}".  Bottleneck: symmetry breaking.
Preconditions: symmetric start nodes at distance $d$ with a feasible delay, in a graph built from a
regular tree whose ports give the agents no information (Theorem 4.1); for an algorithm that meets
for every such start, as a universal algorithm must.

Source: [Pelc2019Time] (arXiv), **Theorem 4.1**, PDF p.11 = printed p.10: "Any algorithm that
achieves rendezvous for any STIC [(r, v), D] in Q̂_h, where D = 2k, h = 2D and v ∈ Z, must work
in time at least 2^{k−1}."  The nodes `v ∈ Z` are at distance `D` from `r` (PDF p.11), and the delay
of the STIC is `D`; `Q̂_h` is a finite 4-regular graph whose edges have ports `N − S` or `E − W` at
their extremities.  "The time of a rendezvous algorithm is the worst-case number of rounds between
the appearance of the later agent and the meeting" (PDF p.2 = printed p.2), the convention of the
model.

**Reading.** Read on `model_anonymous_far` (`Survey/Rendezvous/CoverageModels.lean`), **not** on
`model_anonymous`: there `startDistance` is `0`, so this statement is false there, and over the
delay `0` no algorithm meets from symmetric start nodes.  On `model_anonymous_far` the task, the
time and the memory are read over the runs with delay at least the initial distance `d`; those
starts are feasible (Def. 3.1, PDF p.5 = printed p.4, `Shrink(u, v) ≤ dist(u, v)`; Cor. 3.1, PDF p.9
= printed p.8), so UniversalRV (Thm 3.1) solves every admitted instance and the statement is not
vacuous.  An algorithm that meets for every start with delay at least `d` meets for the STICs of
Thm 4.1 (delay `D = d`), and the model's time (over every delay at least `d`) is at least the time
of that run; with `c = 2`, `2^{D/2} = 2^k ≤ 2 · 2^{k−1} + 2`.  The model's agents are finite
automata, a subclass of the paper's (Turing machines), so the bound applies to them.

Statement: every algorithm that solves every admitted instance needs, on admitted instances with
arbitrarily large initial distance `d`, a time `2^{Ω(d)}` (an unbounded time meets the bound). -/
def obligation_lb_Pelc2019Time_anonymous_1 (M : Model)
    (hassumptions : M.assumptions = Claims.rendezvous.assumptions_anonymous) : Prop :=
  NeedsExpOmegaTimeT M (fun w => M.startDistance w)

end rendezvous

end Previews
