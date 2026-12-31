module

public import MobilityMatters.Common.Async
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Scheduler.Async.Trace

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# The obligations of `exploration-luminous`: Fsync

Moved verbatim from `Survey/ExplorationLuminous/Proofs.lean` on 13 Nov 2026 (stage 3 of the
split of the graph-robot engine by assumption, `ownscratch/assumption-split-3/`), in the same
namespace, so every full name is unchanged; `Proofs.lean` imports this file.  This file holds
the fully synchronous execution of a program and its place among the asynchronous ones (a lemma file of the family: no model, no row).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Proofs

open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Common
open MobilityMatters.Schedule

variable {ι : Type*} {sys : Common.System ι} {S : Type*}

/-! ### The asynchronous variants admit the fully synchronous executions -/

/-- **The fully synchronous run of a program**: every robot acts in every round, and the
adversary uses the same frame in every round. -/
noncomputable def fsyncRun (alg : Common.Algorithm sys S) (c₀ : Common.Configuration sys S)
    (adv : sys.Adv) : ℕ → Common.Configuration sys S :=
  fun t => Nat.rec c₀ (fun _ c => Common.step sys alg Set.univ adv c) t

/-- **The fully synchronous execution of a program**: the run above, with the fully
synchronous schedule. -/
noncomputable def fsyncExecution (alg : Common.Algorithm sys S) (c₀ : Common.Configuration sys S)
    (adv : sys.Adv) : Common.Execution sys alg where
  conf := fsyncRun alg c₀ adv
  sched := fun _ => Set.univ
  adv := fun _ => adv
  step_eq := by
    intro t
    show fsyncRun alg c₀ adv (t + 1) = Common.step sys alg Set.univ adv (fsyncRun alg c₀ adv t)
    rfl

/-- **The fully synchronous execution is fully synchronous**: every robot acts in every
round. -/
theorem fsyncExecution_isFSync (alg : Common.Algorithm sys S) (c₀ : Common.Configuration sys S)
    (adv : sys.Adv) : ExecUnder IsFSync (fsyncExecution alg c₀ adv) := by
  intro t
  rfl

/-- **The fully synchronous execution is fair**: every robot is activated in infinitely many
rounds.  This is the schedule condition of the asynchronous semantics. -/
theorem fsyncExecution_fair (alg : Common.Algorithm sys S) (c₀ : Common.Configuration sys S)
    (adv : sys.Adv) : (fsyncExecution alg c₀ adv).sched.Fair := by
  intro a t
  refine ⟨t, le_rfl, ?_⟩
  simp [fsyncExecution]

/-- **The fully synchronous execution is the trace of a fair asynchronous execution**:
it is an admissible execution of every asynchronous variant of the family.  This is the
bridge between the two values of the *scheduler* axis (`AsyncRun.of_fair`). -/
theorem fsyncExecution_isAsync [Fintype ι] [Nonempty ι]
    (alg : Common.Algorithm sys S) (c₀ : Common.Configuration sys S)
    (adv : sys.Adv) : AsyncRun (fsyncExecution alg c₀ adv) :=
  AsyncRun.of_fair _ (fsyncExecution_fair alg c₀ adv)

/-- **The fully synchronous execution is fault-free**: every robot follows the algorithm in
every round. -/
theorem fsyncExecution_noFaults (alg : Common.Algorithm sys S) (c₀ : Common.Configuration sys S)
    (adv : sys.Adv) : NoFaults (fsyncExecution alg c₀ adv).toRelaxed :=
  (fsyncExecution alg c₀ adv).noFaults

/-- **The fully synchronous execution of a program with no robot at all is constant**. -/
theorem fsyncExecution_conf_eq [Fintype ι]
    (alg : Common.Algorithm sys S) (c₀ : Common.Configuration sys S) (adv : sys.Adv)
    (hcard : Fintype.card ι = 0) (t : ℕ) : (fsyncExecution alg c₀ adv).conf t = c₀ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [(fsyncExecution alg c₀ adv).step_eq t]
    funext i
    have hne : Nonempty ι := ⟨i⟩
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr hne
    omega

/-- **The fully synchronous execution of a program with no robot at all is the trace of a
fair asynchronous execution**: there is no robot to activate, so the fairness condition of
the asynchronous semantics is vacuous, and the execution is constant. -/
theorem fsyncExecution_isAsync_of_empty [Fintype ι]
    (alg : Common.Algorithm sys S) (c₀ : Common.Configuration sys S)
    (adv : sys.Adv) (hcard : Fintype.card ι = 0) : AsyncRun (fsyncExecution alg c₀ adv) := by
  let hae : Async.AsyncExecution sys alg :=
    { c₀ := c₀, ev := fun _ => .idle, adv := fun _ => adv }
  refine ⟨hae, ?_, ?_⟩
  · intro i
    have h : False := by
      have hne : Nonempty ι := ⟨i⟩
      have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr hne
      omega
    exact h.elim
  · intro t
    have h1 : Async.roundStart (ι := ι) t = 0 := by
      simp only [Async.roundStart, Async.roundLength, Async.N, hcard]
      simp
    rw [h1]
    have h2 : (hae.state 0).conf = c₀ := by
      simp only [Async.AsyncExecution.state]
      rfl
    rw [h2]
    rw [fsyncExecution_conf_eq alg c₀ adv hcard t]

end MobilityMatters.Survey.ExplorationLuminous.Proofs
