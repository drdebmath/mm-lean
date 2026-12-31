module

public import MobilityMatters.Survey.Dispersion.SilentLabelled
public import MobilityMatters.Formalization.Claims.Dispersion.Silent
public import MobilityMatters.Formalization.Claims.Dispersion.SilentRing

@[expose] public section

/-!
# Statement preview: the label-space and additional-memory entries of `dispersion/silent` and
`dispersion/silent_ring` (task #44, step 2a, 15 Nov 2026)

NOT GENERATED. The exact definitions `scripts/formalize.py` is to emit (step 2b, coordinator) into
`Formalization/Claims/Dispersion/Silent.lean` and `.../SilentRing.lean`, namespace
`Claims.dispersion`, for the entries the coordinator approved (APPROVAL #44, notes of 15 Nov 2026).
They are written here in the namespace `Previews.dispersion` so that they do not clash with the
generated names. Each is a statement only: no proof is given (status STATED ONLY).

The rooted class is `R w := M.startDistance w = 0` (all agents on one node); `L` is
`M.labelSpace w` (the largest label) and `Δ` is `M.degree w`. The intended models are the
additive models of `Survey/Dispersion/SilentLabelled.lean`: the time bounds over
`model_silent_labelled` / `model_silent_ring_labelled` (all programs), the memory statements over
`model_silent_seeded` (label-seeded programs; memory = additional bits). On the generated models
`model_silent` / `model_silent_ring` the fields `labelSpace` and `startDistance` are the junk `0`,
and the statements are not meant to be read there. `intended_model_*_assumptions` below show that the
intended models meet the obligations' assumption hypothesis.

| entry | source | Lean | status |
|---|---|---|---|
| silent, result (S-R1, source-scoped: ids in `[0, L]`, memory `O(log L + log Δ)` additional bits, time `O(k log L + k² log Δ)`) | [Gorain2022Silent] Thm 2.2 p.33, §1.3 p.3 | `obligation_Gorain2022Silent_silent_0_labelled` | STATED ONLY (new, #381) |
| silent, lower bound 0 (S-R2, time `Ω(k + log L)`) | [Das2025SilentRing] Thm 16, Lemma 15, p.23 | `obligation_lb_Das2025SilentRing_silent_0` | STATED ONLY |
| silent, lower bound 1 (S-R3, memory `Ω(log L)` conjunct only) | [Gorain2022Silent] Thm 2.3 pp.33-34 | `obligation_lb_Gorain2022Silent_silent_1` | STATED ONLY |
| silent, lower bound 1, the `Ω(log Δ)` conjunct | cited [Gorain2022Silent] p.33 from [Molla2019Randomness] | none | NOT STATED (#214 ruling Q2, engine finding E5) |
| silent, optimality memory (S-R4, `Θ(log L + log Δ)`) | [Gorain2022Silent] Thm 2.2 p.33, Thm 2.3 | none | NOT STATED (#214 ruling Q2, E5: its lower side needs the `log Δ` conjunct) |
| silent_ring, lower bound 0 (time `Ω(k + log L)`) | [Das2025SilentRing] Thm 16, p.23 | `obligation_lb_Das2025SilentRing_silent_ring_0` | STATED ONLY |
| silent_ring, lower bound 1 (memory `Ω(log L)`) | [Gorain2022Silent] Thm 2.3 pp.33-34 is proved on the two-node graph, not a ring; [Das2025SilentRing] states no memory lower bound | none | NOT STATED (report-only, APPROVAL #44 Q2) |
| silent_ring, optimality memory / time (`Θ(log L)`, `Θ(k + log L)`) | upper side [Das2025SilentRing] Thm 14 p.22 needs an oriented ring and robots that know `L` (§2 p.2; `MaxSize` p.4); the model's ring is unoriented and its robots know nothing | none | NOT STATED (report-only, APPROVAL #44 Q3) |

Hub task #381 (Step 2, Step-1 contract approved by the coordinator on 2 Dec 2026). The accepted S-R1
of task #422 (`Claims.dispersion.obligation_Gorain2022Silent_silent_0` over `model_silent`, labels
`[0, k)`, counted memory; Lean 541e2921) is **kept unchanged**, with its pin and its proof: its
solver (`SilentDFS`) needs the labels `0, …, k − 1`, so it does not extend to the labelled model.
The source-scoped S-R1 is a **new, separately named** obligation,
`obligation_Gorain2022Silent_silent_0_labelled`, over `model_silent_labelled` (ids anywhere in
`[0, L]`; memory = the additional bits, no identifier charge: Gorain Thm 2.2 p.33 bounds additional
memory). The `Ω(log Δ)` conjunct of S-R3 and the memory optimality S-R4 are not stated (#214 ruling
Q2, engine finding E5: [Gorain2022Silent] cites `Ω(log Δ)` from [Molla2019Randomness], whose
proof needs the port-access axiom the engine lacks). The class witnesses (an explicit admissible
program on an admitted instance of each class) are in `Survey/Dispersion/SilentLabelled.lean`
(`model_silent_labelled_rooted_inhabited`, `…_rooted_two_inhabited`, the ring and seeded ones).
The generator patch (coordinator step 2b) is posted in the notes of task #381.
-/

namespace Previews

open MobilityMatters.Formalization

namespace dispersion

/-- **Survey result [Gorain2022Silent]**, source-scoped (S-R1 over the label range; hub task #381):
rooted starts, ids anywhere in `[0, L]`, `O(\\log L + \\log\\Delta)` additional bits and time
`O(k\\log L + k^2\\log\\Delta)`.
Source: [Gorain2022Silent] (arXiv:2202.05710v1), Theorem 2.2, p.33: "each robot uses
O(log L + log ∆) additional memory" and dispersion is achieved in `O(k log L + k² log ∆)` rounds,
from a rooted configuration (§1.3 p.3: distinct ids in `[0, L]`, `k − 1 ≤ L`, `L` unknown to the
robots). `L` is the instance's largest label, the least admissible endpoint: a bound in it implies
the bound in any larger `L`.
Intended model: `model_silent_labelled` (all programs; memory = the additional bits). The accepted
`Claims.dispersion.obligation_Gorain2022Silent_silent_0` (labels `[0, k)`, counted memory, task
#422) is a separate, restricted statement and is not changed. -/
def obligation_Gorain2022Silent_silent_0_labelled (M : Model)
    (hassumptions : M.assumptions = Claims.dispersion.assumptions_silent) : Prop :=
  ClaimTOn M (fun w => M.startDistance w = 0) Bound.finite (Bound.finite)
    (Bound.bigO (fun w => ((Nat.log2 (M.labelSpace w) + Nat.log2 (M.degree w)) + 1)))
    (Bound.bigO (fun w => (((M.team w * Nat.log2 (M.labelSpace w)) +
      ((M.team w ^ 2) * Nat.log2 (M.degree w))) + 1)))

/-- **Survey lower bound [Das2025SilentRing]** on the measure `time`: at least \\Omega(k + \\log L).
Bottleneck: timing is the only channel. Proven on rings, hence for arbitrary graphs.
Source: [Das2025SilentRing] (arXiv:2408.05491v1), §3.4, Lemma 15 and Theorem 16, p.23: "Any
algorithm that solves dispersion on a ring must take Ω(log L + k) rounds", for `k` robots starting
from one node. `Ω(k)`: some robot must reach distance `⌈k/2⌉`; `Ω(log L)`: pigeonhole on the move
vectors (the text's `y ≤ log₂ L` should read `y ≤ (log₂ L)/2` for `3^{(log L)/2} < L`; the `Ω`
survives). Arbitrary graphs: rings are graphs of the variant, and Das's robots know more (`L`, an
orientation), so the bound transfers.
The two terms are two conjuncts (`Ω(f + g)` with the growth clause): `Ω(k)` on the rooted
instances, `Ω(log L)` on the rooted instances of at most two agents, so that the distance cannot
carry the `log L` term (Lemma 15 needs only two robots).
Intended model: `model_silent_labelled` (all programs). The engine's silent agents see the number
of agents at their node, finer than the sources' alone / count-change flags. -/
def obligation_lb_Das2025SilentRing_silent_0 (M : Model)
    (hassumptions : M.assumptions = Claims.dispersion.assumptions_silent) : Prop :=
  NeedsOmegaTimeT M (fun w => M.team w) (fun w => M.startDistance w = 0) ∧
    NeedsOmegaTimeT M (fun w => Nat.log2 (M.labelSpace w) + 1)
      (fun w => M.startDistance w = 0 ∧ M.team w ≤ 2)

/-- **Survey lower bound [Gorain2022Silent]** on the measure `memory`: at least
\\Omega(\\log L) additional bits (the `\\log L` conjunct of the survey's
\\Omega(\\log L + \\log\\Delta)). Bottleneck: encoding the identifier.
Preconditions: additional bits beyond the identifier; rooted configuration; deterministic.
Source: [Gorain2022Silent] (arXiv:2202.05710v1), Theorem 2.3, pp.33-34: "dispersion can not be
achieved by a set of mobile robots if the memory available to the robots is o(log L)"; the proof
puts two robots with ids `i ≠ j` on one node of the two-node graph, and uses that "at the beginning
of round 1 … the only information available to a robot is its id" (the label fixes the round-1
state; pigeonhole on those states). Class: rooted, at most two agents.
The `Ω(log Δ)` conjunct is **not stated** (#214 ruling Q2, engine finding E5): it is cited p.33
from [Molla2019Randomness], whose proof needs the port-access axiom ("a robot with x bits of
memory has access to 2^x ports", §2 p.6) that the engine does not have.
Intended model: `model_silent_seeded` (the label-seeded programs, which read the label only in
their first Compute, as the proof of Theorem 2.3 assumes; memory = the additional bits). -/
def obligation_lb_Gorain2022Silent_silent_1 (M : Model)
    (hassumptions : M.assumptions = Claims.dispersion.assumptions_silent) : Prop :=
  NeedsOmegaT M (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.labelSpace w) + 1)
    (fun w => M.startDistance w = 0 ∧ M.team w ≤ 2)

/-- **Survey lower bound [Das2025SilentRing]** on the measure `time`: at least \\Omega(k + \\log L).
Bottleneck: timing is the only channel.
Source: [Das2025SilentRing] (arXiv:2408.05491v1), §3.4, Lemma 15 and Theorem 16, p.23, on a ring,
`k` robots starting from one node; the same shape as `obligation_lb_Das2025SilentRing_silent_0`.
Das's ring is oriented and its robots know `L` (§2, p.2; `MaxSize = ⌊log L⌋ + 1`, p.4); the model's
ring is unoriented and its robots are told nothing, so the lower bound transfers (less
information to the algorithm).
Intended model: `model_silent_ring_labelled` (all programs). -/
def obligation_lb_Das2025SilentRing_silent_ring_0 (M : Model)
    (hassumptions : M.assumptions = Claims.dispersion.assumptions_silent_ring) : Prop :=
  NeedsOmegaTimeT M (fun w => M.team w) (fun w => M.startDistance w = 0) ∧
    NeedsOmegaTimeT M (fun w => Nat.log2 (M.labelSpace w) + 1)
      (fun w => M.startDistance w = 0 ∧ M.team w ≤ 2)

/-! ## The intended models meet the assumption hypotheses -/

open MobilityMatters.Survey.Dispersion.Models in
theorem intended_model_silent_labelled_assumptions :
    model_silent_labelled.assumptions = Claims.dispersion.assumptions_silent := by
  rw [MobilityMatters.Survey.Dispersion.Models.model_silent_labelled_assumptions]; decide

open MobilityMatters.Survey.Dispersion.Models in
theorem intended_model_silent_seeded_assumptions :
    model_silent_seeded.assumptions = Claims.dispersion.assumptions_silent := by
  rw [MobilityMatters.Survey.Dispersion.Models.model_silent_seeded_assumptions]; decide

open MobilityMatters.Survey.Dispersion.Models in
theorem intended_model_silent_ring_labelled_assumptions :
    model_silent_ring_labelled.assumptions = Claims.dispersion.assumptions_silent_ring := by
  rw [MobilityMatters.Survey.Dispersion.Models.model_silent_ring_labelled_assumptions]; decide

end dispersion

end Previews
