module

public import MobilityMatters.Survey.Rendezvous.Models.Async
public import MobilityMatters.Survey.Rendezvous.Models.AsyncAnonymous
public import MobilityMatters.Assemble.GraphAgents.Idle
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Survey.Rendezvous.Shared.UnivFair

@[expose] public section

/-!
# Sanity of the asynchronous rendezvous models (task 309, Step 2)

Two sanity facts per model, for `model_async` and `model_async_anonymous`: some algorithm meets
the goal on some admitted instance, and not every algorithm does.  The instances are the two-node
path (`ComposeFacts.twoPathPortGraph`), with the agents labelled `1` and `2` for `model_async`
(positive and distinct, as `Compose.composeArbitrary` asks) and `0`, `1` for the anonymous model
(`Compose.compose` asks for labels below the team), started on the same node or on the two nodes.  Intended
witnesses: the idle algorithm (`Idle.lean`) solves the co-located instance (round `0` is a
meeting) and does not solve the separated one (its fully synchronous idle execution never meets).
The facts hold for the node-only goal and for the goal with meetings inside an edge (task 309 D1).
-/

namespace MobilityMatters.Survey.Rendezvous.AsyncSanity

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Rendezvous.Models

/-- The two-node path with the agents labelled `1` and `2`, agent `i` on node `s i`. -/
def twoPathAt (s : Fin 2 → Fin 2) : GraphAgentInstance :=
  { ComposeFacts.twoPathInstance with start := s, labels := fun i => i.val + 1 }

/-- Both agents on node `0`. -/
def twoPathTogether : GraphAgentInstance := twoPathAt fun _ => 0

/-- Agent `i` on node `i`. -/
def twoPathApart : GraphAgentInstance := twoPathAt fun i => i

/-- The two-node path with the labels `0, 1` of `ComposeFacts.twoPathInstance` (below the team,
as `Compose.compose` asks; the anonymous agents do not see them), agent `i` on node `s i`. -/
def twoPathAnonAt (s : Fin 2 → Fin 2) : GraphAgentInstance :=
  { ComposeFacts.twoPathInstance with start := s }

/-! ## Helpers: the idle algorithm, admission, the co-located meeting, the separated fair run -/

open MobilityMatters.Assemble.GraphAgents.Compose in
/-- The two-node path with labels `1, 2` is well formed for `model_async` (any start). -/
theorem twoPathAt_ok (s : Fin 2 → Fin 2) :
    parts_async.arbitraryInstanceOk axes_async (twoPathAt s) := by
  refine ⟨(by decide : 1 ≤ 2), ?_, fun i => Nat.succ_pos _, ⟨(by decide : 1 ≤ 2), (by decide : 2 ≤ 2), fun _ => rfl⟩,
    trivial, ComposeFacts.twoPath_connected, fun _ => ComposeFacts.twoPath_connected,
    fun _ _ _ huv => huv.symm, (by decide : 1 ≤ 2), ComposeFacts.finite_ok _, rfl,
    LabelSpaceOk.of_zero _ _ rfl⟩
  intro a b hab
  exact Fin.ext (Nat.succ_injective hab)

open MobilityMatters.Assemble.GraphAgents.Compose in
/-- The two-node path with labels `0, 1` is well formed for `model_async_anonymous` (any start). -/
theorem twoPathAnonAt_ok (s : Fin 2 → Fin 2) :
    parts_async_anonymous.instanceOk axes_async_anonymous (twoPathAnonAt s) :=
  ⟨(by decide : 1 ≤ 2), trivial, fun i => i.isLt, ⟨(by decide : 1 ≤ 2), (by decide : 2 ≤ 2), fun _ => rfl⟩,
    trivial, ComposeFacts.twoPath_connected, fun _ => ComposeFacts.twoPath_connected,
    fun _ _ _ huv => huv.symm, (by decide : 1 ≤ 2), ComposeFacts.finite_ok _, rfl,
    LabelSpaceOk.of_zero _ _ rfl⟩

/-- The idle algorithm of a team of two, silent (as both models ask). -/
def idleAsync : model_async.Algo := ⟨idleAlgorithm 2 (by decide), fun _ => idleProgram_silent _ _⟩

/-- The idle algorithm of a team of two, for the anonymous model. -/
def idleAsyncAnon : model_async_anonymous.Algo :=
  ⟨idleAlgorithm 2 (by decide), fun _ => idleProgram_silent _ _⟩

/-- The fully synchronous schedule is fair. -/
theorem univ_fair {A : Type} :
    MobilityMatters.Schedule.RoundSchedule.Fair (A := A) (fun _ => Set.univ) :=
  MobilityMatters.Survey.Rendezvous.Shared.UnivFair.univ_fair

/-- Sanity for `model_async`: the idle algorithm is admitted on `twoPathTogether` (both agents on node `0`) and solves it, since round `0` is already a meeting on a node. -/
theorem async_some_solves :
    ∃ a, model_async.admits a twoPathTogether ∧ model_async.Solves a twoPathTogether := by
  refine ⟨idleAsync, ⟨rfl, twoPathAt_ok _⟩, ?_⟩
  refine (show _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨rfl, fun _ => idleProgram_silent _ _,
    fun h => absurd (h : GraphAgentFamily.rendezvous = .exploration) (by decide),
    fun _ => rfl, ?_⟩)
  intro h e _ h0 _
  refine ⟨0, ⟨0, by decide⟩, ⟨1, by decide⟩, by decide, Or.inl ?_⟩
  rw [h0]
  rfl

/-- Sanity for `model_async`: on `twoPathApart` (agents on different nodes) some admitted algorithm, the idle one, does not solve the instance: its fully synchronous fair idle execution never has two agents meet. -/
theorem async_not_all_solve :
    ∃ a, model_async.admits a twoPathApart ∧ ¬ model_async.Solves a twoPathApart := by
  refine ⟨⟨idleAlgorithm twoPathApart.team twoPathApart.hteam, fun _ => idleProgram_silent _ _⟩,
    ⟨rfl, twoPathAt_ok _⟩, ?_⟩
  intro hs
  obtain ⟨-, -, -, -, hread⟩ := (show _ ∧ _ ∧ _ ∧ _ ∧ _ from hs)
  obtain ⟨t, i, j, hij, hpos⟩ := hread rfl (parts_async.idleExecution twoPathApart).toRelaxed
    univ_fair rfl
    ⟨Compose.Parts.idleExecution_noFaults _ _, fun _ _ _ => rfl,
      fun h => absurd (h : Start.delay = .simultaneous) (by decide),
      fun h => absurd (h : GraphAgentFamily.rendezvous = .blackHoleSearch) (by decide)⟩
  rcases hpos with hpos | ⟨hpos, _⟩ <;> exact hij (Fin.ext (congrArg Fin.val hpos))

/-- Hub task 2980 (2b): the leaf `RendezvousAsyncMemory` is about the generated parts record. -/
example : parts_async_anonymous = MobilityMatters.Assemble.GraphAgents.RendezvousAsyncMemory.parts :=
  rfl

/-- Sanity for `model_async_anonymous`: the idle algorithm is admitted on the co-located two-node path (`twoPathAnonAt fun _ => 0`) and solves it, since round `0` is a meeting on a node. -/
theorem async_anonymous_some_solves :
    ∃ a, model_async_anonymous.admits a (twoPathAnonAt fun _ => 0) ∧
      model_async_anonymous.Solves a (twoPathAnonAt fun _ => 0) := by
  refine ⟨idleAsyncAnon, ⟨rfl, twoPathAnonAt_ok _⟩, ?_⟩
  refine (show _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨rfl, fun _ => idleProgram_silent _ _,
    fun h => absurd (h : GraphAgentFamily.rendezvous = .exploration) (by decide),
    fun _ => rfl, ?_⟩)
  intro h e _ h0 _
  refine ⟨0, ⟨0, by decide⟩, ⟨1, by decide⟩, by decide, Or.inl ?_⟩
  rw [h0]
  rfl

/-- Sanity for `model_async_anonymous`: on `ComposeFacts.twoPathInstance` (agents on the two different nodes) the idle algorithm is admitted but does not solve it, as its fully synchronous fair idle execution never has two agents meet. -/
theorem async_anonymous_not_all_solve :
    ∃ a, model_async_anonymous.admits a ComposeFacts.twoPathInstance ∧
      ¬ model_async_anonymous.Solves a ComposeFacts.twoPathInstance := by
  refine ⟨⟨idleAlgorithm ComposeFacts.twoPathInstance.team ComposeFacts.twoPathInstance.hteam,
    fun _ => idleProgram_silent _ _⟩, ⟨rfl, twoPathAnonAt_ok fun i => i⟩, ?_⟩
  intro hs
  obtain ⟨-, -, -, -, hread⟩ := (show _ ∧ _ ∧ _ ∧ _ ∧ _ from hs)
  obtain ⟨t, i, j, hij, hpos⟩ := hread rfl
    (parts_async_anonymous.idleExecution ComposeFacts.twoPathInstance).toRelaxed
    univ_fair rfl
    ⟨Compose.Parts.idleExecution_noFaults _ _, fun _ _ _ => rfl,
      fun h => absurd (h : Start.delay = .simultaneous) (by decide),
      fun h => absurd (h : GraphAgentFamily.rendezvous = .blackHoleSearch) (by decide)⟩
  rcases hpos with hpos | ⟨hpos, _⟩ <;> exact hij (Fin.ext (congrArg Fin.val hpos))

end MobilityMatters.Survey.Rendezvous.AsyncSanity
