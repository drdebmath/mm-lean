module

public import MobilityMatters.Survey.LinearSearch.Proofs
public import MobilityMatters.Formalization.Bound.LinearSearch.LineByzantine

@[expose] public section

/-!
# The row of the variant `line_byzantine` of the family `linear-search`

The upper bound of [Czyzowicz2021Byzantine] on the line with one Byzantine robot, over the generated
model `Models.model_line_byzantine` (hub task #6090).

**Source.** [Czyzowicz2021Byzantine] (arXiv 1611.08209), p. 5: the robots can always stay together as
a group and perform the doubling zig-zag strategy, which has competitive ratio 9 for a single robot;
since the reliable robots (at least `f + 1`) are always in a majority, the target is found.
Theorem 1: `S_d(n, f) ≤ 9d`, for `2f + 1 ≤ n`.

**Proof.** All `k ≥ 3` robots follow the doubling plan together (`Proofs.teamStrategy`) and reach the
target within nine times its distance. At most one robot is faulty, so two non-faulty robots stand on
the target at that time and both announce it. An instance with at most one faulty robot that explains
the same transcript has one of these two robots non-faulty, so it has the same target: the transcript
determines the location (`CertifiedSearch.Certified`).

| source | Lean name | status |
|---|---|---|
| [Czyzowicz2021Byzantine] Theorem 1, p. 5, at `f = 1` | `obligation_Czyzowicz2021Byzantine_line_byzantine_0_at_model` | PROVED for `f = 1` and every team `k ≥ 3`, exactly as generated, with the deviations below |
| [Czyzowicz2021Byzantine] Theorem 1, p. 5, for `f ≥ 2` | none | NOT STATED (the fault budget is a constant of the variant, engine finding SE-budget) |

**Declared deviations.**
* SE-fault-motion: a Byzantine robot of the engine lies only in its messages and keeps to the
  trajectory of the algorithm. The robots of the source may leave it, so the row certifies the bound
  against this weaker adversary only.
* SE-budget: the row is the slice `f = 1` of the theorem.
* The target is at distance at least `1` from the start (`Search.LineExit`), as in the audit of the
  variant (hub task #278).

**Where the proof is.** The strategy, its admissibility and the certified ratio are in
`Survey/LinearSearch/Proofs.lean` (section 4, `visit_ratio_nine_line_byzantine`, kept there by hub task
#373 for this row). Despite its name, that lemma is about the certified goal of the present model, not
about the former goal `search`. This file binds it to the generated statement and defines nothing new.
-/

namespace MobilityMatters.Survey.LinearSearch.RowsLineByzantine

/-- **[Czyzowicz2021Byzantine], Theorem 1, p. 5, at `f = 1`**: for every `k ≥ 3`, a team of `k` robots
on the line, at most one of them Byzantine, finds the target and certifies its location within nine
times its distance. The team stays together on the doubling strategy, and two non-faulty robots
announce the target at the same time. -/
theorem obligation_Czyzowicz2021Byzantine_line_byzantine_0_at_model :
    Claims.linear_search.obligation_Czyzowicz2021Byzantine_line_byzantine_0_at_model :=
  Proofs.visit_ratio_nine_line_byzantine

end MobilityMatters.Survey.LinearSearch.RowsLineByzantine
