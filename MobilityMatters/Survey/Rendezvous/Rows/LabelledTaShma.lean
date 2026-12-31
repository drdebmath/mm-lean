module

public import MobilityMatters.Survey.Rendezvous.Rows.LabelledTaShmaUTS
public import MobilityMatters.Survey.Rendezvous.Rows.LabelledTaShmaMeet
public import MobilityMatters.Survey.Rendezvous.Rows.LabelledTaShmaEngine
public import MobilityMatters.Formalization.Bound.Rendezvous.Labelled

@[expose] public section

/-!
# Ta-Shma–Zwick's labelled rendezvous bound at `model_labelled`

| Source | Lean name | Status |
|---|---|---|
| [TaShma2014Deterministic], §1.2 p. 2 and Thm 2.3 p. 9 | `obligation_TaShma2014Deterministic_labelled_2` | PROVED at `model_labelled` (restricted: a dormant agent can be met). The program uses backtracking. |

The bound counts rounds from the later wake-up and uses the smaller positive label.
`TaShmaUTS.exists_uts5` supplies universal traversal sequences. The schedule in
`TaShmaMeet.solo_meet_tz` retraces walks using reverse ports and, for sufficiently
large delays, reaches the dormant agent at its starting node. The source requires
both agents to be active at a meeting (pp. 1–2) and achieves the bound without
backtracking (§1.2 p. 2). That stronger guarantee remains unformalised here.

`TaShmaEngine.claim_of_solo` supplies the admitted instance `DelayRows.twoPathL`
for the constructed program.
-/

namespace MobilityMatters.Survey.Rendezvous.Rows.LabelledTaShma

theorem obligation_TaShma2014Deterministic_labelled_2 :
    Claims.rendezvous.obligation_TaShma2014Deterministic_labelled_2_at_model := by
  obtain ⟨U, C, hU⟩ := TaShmaUTS.exists_uts5
  obtain ⟨St, hSt, init, dec, c, p, hmeet⟩ := TaShmaMeet.solo_meet_tz U C hU
  exact @TaShmaEngine.claim_of_solo St hSt init dec c p hmeet

end MobilityMatters.Survey.Rendezvous.Rows.LabelledTaShma
