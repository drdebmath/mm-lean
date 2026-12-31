module

public import MobilityMatters.Techniques.LinearDispersion.SyncLinearDesign

@[expose] public section

/-!
# Relabelling by rank does not carry runs of `slRule` over (hub task 445)

`LinearTimeSpec.SyncLinearCert` speaks about runs with labels in `[0, k)`; the agents of
`model_no_knowledge` have labels up to `n + n²`.  `SyncLinearDesign.core` only compares labels, so one
would like to replace each label by its rank.  But `slRule` lists the co-located robots in the order
of `key`, the pairing number of label and register, and that order is not the order of the labels:
with the same two registers, the labels `0 < 1` and `5 < 6` give different lists.  `core` takes the
first match of such a list (`List.find?`), so an equivariance proof would need uniqueness facts about
the reachable registers.  This is a finding about a proof route, **not** an error in the
certificate: the bound on the labels is used only for the size of the registers.  No survey row is
proved here.  No file imports this one; it is kept as the reason why `Disp.lean` uses
`SyncLinearSettle.disperse_wide`, dispersion for all labels, and not the certificate.

| source | Lean name | status |
|---|---|---|
| finding of hub task 445: the list order of `slRule` is not invariant under relabelling | `key_order_not_label_order` | PROVED |
-/

namespace MobilityMatters.Survey.LeaderElectionAgents.Linear

open MobilityMatters.Survey.Dispersion.SyncLinearDesign
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec

/-- A light with a given label and register. -/
def lightOf (l x : ℕ) : AMem 1 0 := { mem := { entry := none, data := 0 }, label := some l, reg := x }

/-- **The list order of `slRule` is not the label order**: the registers `3` and `0` are listed in one
order under the labels `5 < 6` and in the other under `0 < 1`. -/
theorem key_order_not_label_order :
    key (lightOf 5 3) < key (lightOf 6 0) ∧ key (lightOf 1 0) < key (lightOf 0 3) := by
  decide

end MobilityMatters.Survey.LeaderElectionAgents.Linear
