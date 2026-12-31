module

public import MobilityMatters.Survey.Rendezvous.FeasibleStarts
public import MobilityMatters.Survey.Rendezvous.Shared.TwopathInstanceok
public import MobilityMatters.Survey.Rendezvous.AsyncAnonymousSwap

@[expose] public section

/-!
# Non-vacuity of `model_anonymous_feasible` on symmetric starts (hub task #105 (ii))

On the two-node path `ComposeFacts.twoPathInstance` the start nodes are symmetric
(`symmetricStarts_twoPath`) and `Shrink = 1` (`shrink_twoPath`), so `model_anonymous_feasible`
reads only the runs in which one agent wakes at least one round after the other
(`FeasibleRun`).  Some algorithm is admitted and meets on all of them.  A candidate: the anonymous
program "take port `0` once, then stay" (`AsyncAnonymousSwap.crossingProgram` is of this kind):
the earlier agent crosses in its first round and finds the later one still at its start.
On delay `0` no algorithm meets (`no_algorithm_meets_anonymous`, `Proofs.lean`, untouched).

Hub task #3101 (8 Dec 2026).  The witness is `AsyncAnonymousSwap.crossingAlgorithm` (reused, not
redefined).  A run of the delayed synchronous schedule in which both agents wake in the same round
has `execDelay e ≤ firstWake e` (`execDelay_le_firstWake_of_common_wake`), so its delay between the
agents is `0 < Shrink = 1` and `FeasibleRun` excludes it; in every other run the first active
round has exactly one active agent, which crosses the edge onto the start of the other one, still
asleep.

| source | Lean | status |
|---|---|---|
| a common wake round gives delay `0` between the agents | `execDelay_le_firstWake_of_common_wake` | PROVED |
| [Pelc2019Time] Cor 3.1 (PDF p.9), symmetric starts with delay `≥ Shrink` are feasible: non-vacuity on the two-node path | `feasible_solves_twoPath` | PROVED |
-/

namespace MobilityMatters.Survey.Rendezvous.FeasibleStartsTwoPath

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Rendezvous.Models
open MobilityMatters.Survey.Rendezvous.FeasibleStarts

open MobilityMatters.Common in
/-- **A common wake round gives no delay between the agents**: if every agent acts exactly from
the round `k` on, the round by which all have acted is at most the first round in which one acts. -/
theorem execDelay_le_firstWake_of_common_wake {ι : Type*} {sys : System ι} {S : Type*}
    {alg : Algorithm sys S} (e : RelaxedExecution sys alg) (i₀ : ι) (k : ℕ)
    (hw : ∀ t i, i ∈ e.sched t ↔ k ≤ t) :
    execDelay e ≤ Compose.firstWake e := by
  classical
  have hex : ∃ t, ∀ i, ∃ t' ≤ t, i ∈ e.sched t' :=
    ⟨k, fun i => ⟨k, le_rfl, (hw k i).2 le_rfl⟩⟩
  have hfw : ∃ t, ∃ i, i ∈ e.sched t := ⟨k, i₀, (hw k i₀).2 le_rfl⟩
  have h1 : execDelay e ≤ k := by
    unfold execDelay
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact Nat.find_min' hex (fun i => ⟨k, le_rfl, (hw k i).2 le_rfl⟩)
  have h2 : k ≤ Compose.firstWake e := by
    unfold Compose.firstWake
    rw [dite_eq_left_of_eq_true (eq_true hfw)]
    obtain ⟨i, hi⟩ := Nat.find_spec hfw
    exact (hw _ i).1 hi
  omega

/-- The two-node path is well formed for `model_anonymous`. -/
theorem twoPath_instanceOk :
    parts_anonymous.instanceOk axes_anonymous ComposeFacts.twoPathInstance :=
  MobilityMatters.Survey.Rendezvous.Shared.TwopathInstanceok.twoPath_instanceOk

/-- **Non-vacuity (ii) of `model_anonymous_feasible`**: symmetric starts, delay `≥ Shrink = 1`. -/
theorem feasible_solves_twoPath :
    ∃ alg : model_anonymous_feasible.Algo,
      model_anonymous_feasible.admits alg ComposeFacts.twoPathInstance ∧
        model_anonymous_feasible.Solves alg ComposeFacts.twoPathInstance := by
  classical
  refine ⟨⟨AsyncAnonymousSwap.crossingAlgorithm, fun _ _ _ _ => rfl⟩, ⟨rfl, twoPath_instanceOk⟩, ?_⟩
  refine (show _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨rfl, ⟨fun _ _ _ _ => rfl, ⟨0, ?_⟩⟩,
    fun h => absurd (h : GraphAgentFamily.rendezvous = .exploration) (by decide),
    fun _ => rfl, ?_⟩)
  · rintro _ ⟨r, -, rfl⟩
    exact (GraphAgentProgram.regBits_of_not_usesReg _ rfl r).le
  intro h e
  change GraphAgentExecution AsyncAnonymousSwap.crossingAlgorithm ComposeFacts.twoPathInstance at e
  intro hf h0 hok hR
  have hf' : ∃ wake : Fin 2 → ℕ, ∀ t (i : Fin 2), i ∈ e.sched t ↔ wake i ≤ t := hf
  obtain ⟨wake, hwake⟩ := hf'
  have hstep : ∀ t i, e.FollowsStep t i := hok.1
  -- the two agents wake in different rounds
  have hne : wake 0 ≠ wake 1 := by
    intro heq
    have hall : ∀ i : Fin 2, wake i = wake 0 := by
      intro i
      fin_cases i
      · rfl
      · exact heq.symm
    have hle := execDelay_le_firstWake_of_common_wake e (0 : Fin 2) (wake 0)
      (fun t i => (hwake t i).trans (by rw [hall i]))
    rcases hR with hR | hR
    · exact hR symmetricStarts_twoPath
    · rw [shrink_twoPath] at hR
      omega
  have hsome : ∃ t : ℕ, ∃ i, i ∈ e.sched t := ⟨wake 0, (0 : Fin 2), (hwake _ _).2 le_rfl⟩
  let t := Nat.find hsome
  have hat : ∃ i, i ∈ e.sched t := Nat.find_spec hsome
  have hmin : ∀ i : Fin 2, i ∈ e.sched t → wake i = t := by
    intro i hi
    have h1 := (hwake t i).1 hi
    have h2 : ¬ wake i < t := fun hlt => Nat.find_min hsome hlt ⟨i, (hwake _ i).2 le_rfl⟩
    omega
  have hbefore : ∀ s ≤ t, e.conf s = e.conf 0 := by
    intro s hs
    induction s with
    | zero => rfl
    | succ s ih =>
      funext i
      have hn : i ∉ e.sched s := fun hi => Nat.find_min hsome (by omega : s < t) ⟨i, hi⟩
      exact (MobilityMatters.Common.RelaxedExecution.inactive_unchanged (hstep s i) hn).trans
        (congrFun (ih (by omega)) i)
  have hp (i : Fin 2) : (e.conf t i).1.1 = i := by
    rw [hbefore t le_rfl, h0]
    rfl
  have hop (i : Fin 2) (hi : i ∈ e.sched t) : (e.conf (t + 1) i).1.1 = 1 - i := by
    have moved := MobilityMatters.Common.step_active_position
      (graphAgentSystem ComposeFacts.twoPathInstance AsyncAnonymousSwap.crossingAlgorithm.program)
      (AsyncAnonymousSwap.crossingAlgorithm.program.toAlgorithm ComposeFacts.twoPathInstance)
      (e.sched t) (e.adv t) (e.conf t) hi
    have hpstep := (congrArg (fun c => c.1.1) (hstep t i)).trans moved
    refine hpstep.trans ?_
    rw [hbefore t le_rfl, h0]
    fin_cases i <;> simp [graphAgentSystem, Graphs.AgentsRound.labelledAgentSystem, GraphAgentProgram.toAlgorithm,
      AsyncAnonymousSwap.crossingAlgorithm, AsyncAnonymousSwap.crossingProgram,
      Compose.Parts.initialConf, ComposeFacts.twoPathInstance, ComposeFacts.twoPathPortGraph,
      Fin.cast]
  have stay (i : Fin 2) (hi : i ∉ e.sched t) : (e.conf (t + 1) i).1.1 = i := by
    rw [MobilityMatters.Common.RelaxedExecution.inactive_unchanged (hstep t i) hi, hp]
  have hdistinct : (0 : Fin 2) ≠ 1 := by decide
  by_cases hleft : (0 : Fin 2) ∈ e.sched t
  · by_cases hright : (1 : Fin 2) ∈ e.sched t
    · exact absurd ((hmin 0 hleft).trans (hmin 1 hright).symm) hne
    · exact ⟨t + 1, (0 : Fin 2), (1 : Fin 2), hdistinct,
        (hop 0 hleft).trans (stay 1 hright).symm⟩
  · have hright : (1 : Fin 2) ∈ e.sched t := by
      obtain ⟨i, hi⟩ := hat
      fin_cases i
      · exact (hleft hi).elim
      · exact hi
    exact ⟨t + 1, (0 : Fin 2), (1 : Fin 2), hdistinct, (stay 0 hleft).trans (hop 1 hright).symm⟩

end MobilityMatters.Survey.Rendezvous.FeasibleStartsTwoPath
