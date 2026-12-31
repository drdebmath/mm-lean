module

public import MobilityMatters.Survey.Rendezvous.Models.Labelled
public import MobilityMatters.Survey.Rendezvous.DelayRowsWalk
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.Labelled

@[expose] public section

/-!
# Labelled rendezvous in finite time, for every start delay (13 Nov 2026)

The row `Claims.rendezvous.obligation_Dessmark2006Deterministic_labelled_0` **without its time bound** (the row states
one since 27 Dec 2026 and is proved in `StartupRows.lean`), over the generated model `model_labelled` (`Assemble.GraphAgentsDelay.assemble axes_labelled familyGoal`: arbitrary
connected finite port-labelled graphs, two agents with arbitrary distinct positive labels at the
adversary's starts, FSYNC from wake-up rounds chosen by the adversary, fault budget `0`).  Every
bound here is `Bound.finite`, so the claim is:
one algorithm solves every instance it admits, and admits one.  The algorithm is `dAlgorithm`
(`DelayRowsWalk.lean`): it meets under every delay and its register is bounded over all delayed
runs of an instance.
-/

namespace MobilityMatters.Survey.Rendezvous.DelayRows

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Rendezvous.Models

/-- The witness: the two-node path, labels `1, 2`, is admitted. -/
theorem labelled_admits_twoPathL : model_labelled.admits (dAlgoOf axes_labelled) twoPathL :=
  ⟨rfl, twoPathL_ok axes_labelled rfl rfl rfl rfl rfl rfl rfl⟩

/-- **`dAlgorithm` solves every instance of `model_labelled` it admits, whatever the delay.** -/
theorem labelled_solves (w : GraphAgentInstance)
    (hw : model_labelled.admits (dAlgoOf axes_labelled) w) :
    model_labelled.Solves (dAlgoOf axes_labelled) w := by
  obtain ⟨hteam, hinst⟩ := hw
  obtain ⟨-, hidsOk, -, -, -, -, hconn, -⟩ := hinst
  exact d_solves axes_labelled rfl rfl w hteam hidsOk (hconn trivial)

/-- [Dessmark2006Deterministic] Theorem 4.3 **without its time bound**, over the generated model with the start
delay. -/
theorem obligation_Dessmark2006Deterministic_labelled_0_finite_time :
    Claim model_labelled Bound.finite Bound.finite Bound.finite Bound.finite :=
  ⟨dAlgoOf axes_labelled, trivial, trivial, trivial, trivial, ⟨_, labelled_admits_twoPathL⟩,
    labelled_solves⟩

/-- **The non-vacuity witness of the time lower bounds of `labelled`** (rows 4 and following) in
the model with a delay: `dAlgorithm` solves every admitted instance and admits one. -/
theorem labelled_solver :
    ∃ alg : model_labelled.Algo, (∃ w, model_labelled.admits alg w) ∧
      ∀ w, model_labelled.admits alg w → model_labelled.Solves alg w :=
  ⟨dAlgoOf axes_labelled, ⟨_, labelled_admits_twoPathL⟩, labelled_solves⟩

end MobilityMatters.Survey.Rendezvous.DelayRows
