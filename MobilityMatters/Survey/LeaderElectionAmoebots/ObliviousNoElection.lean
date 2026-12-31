module

public import MobilityMatters.Survey.LeaderElectionAmoebots.Models.ObliviousDirection

@[expose] public section

/-!
# Leader election in programmable matter: oblivious particles elect no leader

**Engine finding N1** of the audit task 273 (25 Nov 2026), machine-checked.

The memory value `oblivious` (`Assemble/Matter/Assumptions/Model/Memory/Oblivious.lean`) admits
only programs with **at most one state** (`k ≤ 1`), and the goal of the family
`leader-election-amoebots` (`Assemble/Matter/Assumptions/Goal/LeaderElectionAmoebots.lean`) reads
the leadership of a particle from its **state** (`amoebaRun`, `Goal.lean`).  With one state every
particle believes the same thing in every round, so the symmetry obstruction
`not_goal_of_agreeing` applies: whenever the instance has two or more particles, no run elects a
leader, and no admissible program solves the instance.

The statements are **generic** over the parts of an amoebot variant whose memory is
`Oblivious.meaning` and whose goal is `Goal.LeaderElectionAmoebots.meaning`, so that they apply to
every oblivious variant of the family (`oblivious-direction` here; `silbot` and `silbot-holes`,
whose models also use `Memory.Oblivious.meaning`, for the audit task 275).  The corollary
`not_claimT_oblivious_direction` refutes the generated claim shape of the variant
`oblivious-direction`, `ClaimT model_oblivious_direction .finite .finite .finite .finite`: the line
of two particles is an admitted instance for every program.

`Readings.solves` asks for an admissible run *and* the task on every admissible run.  Both cases
are covered: if no admissible run exists, the first conjunct fails; if one exists, the task fails
on it (`not_task_of_oblivious` holds for every execution, admissible or not).

The source's leader is **positional**, not a state: [Chalopin2026Holes] p. 2, "our algorithm does
not have an explicit leader state but elects a leader based on local conditions", and Thm 1 p. 17,
"exactly one particle without neighbours in directions 0,1,2 and 5".  The theorems below are
therefore a fact about the generated model, not a refutation of the paper; the survey row of the
variant is recorded as NOT STATED until a positional goal exists (audit task 273).
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.ObliviousNoElection

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Assemble.Matter
open MobilityMatters.Assemble.Matter.Amoebot

/-- Two states of a program with at most one state are equal. -/
theorem fin_eq_of_le_one {k : ℕ} (hk : k ≤ 1) (a b : Fin k) : a = b :=
  Fin.ext (by have := a.isLt; have := b.isLt; omega)

/-- An admissible program of an oblivious variant has at most one state. -/
theorem states_le_one_of_oblivious (P : Parts)
    (hmem : P.memory = MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Oblivious.meaning)
    {k q : ℕ} {p : MatterProgram k q} (hp : Admissible P p) : k ≤ 1 := by
  have h := hp.2
  rw [hmem] at h
  obtain ⟨hk, -⟩ := h
  exact hk

/-- **Oblivious particles agree**: on every execution of an admissible program of an oblivious
variant, all the particles hold the same belief about the leadership in every round. -/
theorem oblivious_agreeing (P : Parts)
    (hmem : P.memory = MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Oblivious.meaning)
    {k q : ℕ} {p : MatterProgram k q} (hp : Admissible P p) {n : ℕ}
    (e : Execution (amoebaSystem (Fin n)) (p.toAlgorithm n)) :
    ∀ t i j, (amoebaRun e p.leader).leader t i = (amoebaRun e p.leader).leader t j := by
  have hk : k ≤ 1 := states_le_one_of_oblivious P hmem hp
  intro t i j
  show p.leader (e.conf t i).2 = p.leader (e.conf t j).2
  rw [fin_eq_of_le_one hk (e.conf t i).2 (e.conf t j).2]

/-- **No execution elects a leader** (N1): for an admissible program of an oblivious variant of
the family and an instance with at least two particles, the family's task fails on every
execution, admissible or not. -/
theorem not_task_of_oblivious (P : Parts)
    (hmem : P.memory = MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Oblivious.meaning)
    (hgoal : P.goal = MobilityMatters.Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots.meaning)
    {k q : ℕ} {p : MatterProgram k q} (hp : Admissible P p) {w : MatterInstance} (hn : 2 ≤ w.n)
    (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)) :
    ¬ P.readings.task k q p w e := by
  show ¬ P.goal.task p w e
  rw [hgoal]
  show ¬ ExecutionGoal e p.leader
  have hcard : 2 ≤ Fintype.card (Fin w.n) := by
    rw [Fintype.card_fin]
    exact hn
  exact not_goal_of_agreeing hcard (oblivious_agreeing P hmem hp e)

/-- **No oblivious program solves an instance of two or more particles** (N1, generic): for the
parts of any variant of the family whose memory is `oblivious`, every admissible program and every
instance with `w.n ≥ 2` give `¬ P.readings.solves p w`.  Whether or not an admissible run exists:
`solves` needs one, and the task fails on each (`not_task_of_oblivious`). -/
theorem not_solves_of_oblivious (P : Parts)
    (hmem : P.memory = MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Oblivious.meaning)
    (hgoal : P.goal = MobilityMatters.Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots.meaning)
    {k q : ℕ} {p : MatterProgram k q} (hp : Admissible P p) {w : MatterInstance}
    (hn : 2 ≤ w.n) : ¬ P.readings.solves p w := by
  rintro ⟨⟨e, he⟩, hall⟩
  exact not_task_of_oblivious P hmem hgoal hp hn e (hall e he).2.2

/-- The model of the variant `oblivious-direction` solves no instance of two or more particles,
whatever the program. -/
theorem not_solves_model_oblivious_direction (u : Models.model_oblivious_direction.Algo)
    (w : MatterInstance) (hn : 2 ≤ w.n) : ¬ Models.model_oblivious_direction.Solves u w := by
  intro h
  exact not_solves_of_oblivious Models.parts_oblivious_direction rfl rfl
    (p := (Uniform.run (setParticles Models.parts_oblivious_direction) u w.n).2.2.1)
    (Uniform.run (setParticles Models.parts_oblivious_direction) u w.n).2.2.2 hn h

/-- **The generated claim shape of the variant `oblivious-direction` is false over its model**
(N1): no program solves every admitted instance, because the line of two particles is admitted for
every program and no program solves it.  This is the shape of the survey's row
[Chalopin2026Holes] (`ClaimT model_oblivious_direction .finite .finite .finite .finite`), which the
audit task 273 records as NOT STATED. -/
theorem not_claimT_oblivious_direction :
    ¬ ClaimT Models.model_oblivious_direction .finite .finite .finite .finite := by
  rintro ⟨u, C, -, -, -, -, hsolve⟩
  obtain ⟨w, hw2, hconn, hpv⟩ := exists_line_instance 2 (by decide)
  have hadm : Models.model_oblivious_direction.admits u w :=
    (assembleT_admits Models.axes_oblivious_direction Models.familyGoal
      Models.parts_oblivious_direction u w).2 ⟨⟨by omega, hconn, hpv⟩, trivial⟩
  exact not_solves_model_oblivious_direction u w (by omega)
    (hsolve w ((Covers_finite _ _ _ _).2 hadm))

end MobilityMatters.Survey.LeaderElectionAmoebots.ObliviousNoElection
