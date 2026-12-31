module

public import MobilityMatters.Survey.ObliviousExploration.RingEvenTeams
public import MobilityMatters.Survey.ObliviousExploration.PeriodicBridge
public import MobilityMatters.Formalization.SourceScopes
public import MobilityMatters.Survey.ObliviousExploration.RepairedRingThreshold

@[expose] public section

/-!
# Repaired fair-SSYNC scopes

These endpoints use the existing genuine-execution round task, equivalent to
the repaired task by the adapter below. The uniform scope covers exactly rings
of size at least ten not divisible by three. No external source-fidelity
certificate or all-ring result is asserted.
The `assumptions` entries are typed string-pair provenance labels, not proofs
of their own meaning. `ObliviousRingProgram.compute` is one deterministic function
of `n` and a full-ring anonymous multiplicity view, with `Unit` state and light;
`initPos` is ignored by this task. The ring size is an explicit compute parameter,
not hidden. In each round the execution may choose an independent Boolean frame
for each robot, used for both its look and move; no common chirality is imposed.
The goal requires every robot to visit every node infinitely often, injectivity at
round boundaries, and no exchange of two endpoints in one round. Safety is a
postcondition, not an execution filter; entry into a vacated node is permitted.
This is not continuous edge-occupancy safety.

`team`, `colours`, `bits`, and `time` are zero-valued placeholders, not measured
resources; `.finite` places no bounds on them. `size` and `edges` are `n`,
`degree` is 2, and `agents` is the program's actual number of robots. Admission
requires `0 < agents < n`. The labels do not certify external-source fidelity,
and this round task is not an ASYNC contract.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RepairedScopedModel

open MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphRobots MobilityMatters.Formalization
open MobilityMatters.Survey.ObliviousExploration

/-- Genuine initialized fair-SSYNC round executions, arbitrary tower-free
starts, and safety as a goal. This is not the legacy ASYNC survey model. -/
def model (d : Multiplicity) : Model where
  assumptions := [("graph", "ring"), ("ring size", "n >= 3"),
    ("admission", "0 < agents < n"), ("scheduler", "fair SSYNC"),
    ("start", "arbitrary tower-free"), ("faults", "none"),
    ("goal", "exclusive perpetual exploration"), ("interface", "native round task"),
    ("visibility", "full ring multiplicity view"),
    ("program", "deterministic oblivious; Unit state and light; n parameter"),
    ("frames", "adversarial per-round per-robot orientations; no common chirality"),
    ("safety", "goal: round-boundary node exclusivity and no endpoint exchange"),
    ("multiplicity", match d with | .none => "none" | .weak => "weak" | .strong => "strong")]
  World := ObliviousRingInstance
  Algo := ObliviousRingProgram
  goal := fun p w => SourceOperational.SourceRoundTask p w d IsSSync .exclusivePerpetual
  Solves := fun p w => SourceOperational.SourceRoundTask p w d IsSSync .exclusivePerpetual
  team := fun _ => 0
  size := ObliviousRingInstance.n
  edges := ObliviousRingInstance.n
  degree := fun _ => 2
  agents := ObliviousRingProgram.robots
  colours := fun _ => 0
  bits := fun _ _ => 0
  time := fun _ _ => 0
  admits := fun p w => 0 < p.robots ∧ p.robots < w.n

/-- The four added provenance labels occur in every multiplicity instance.
This checks the metadata only, not its semantic or external-source fidelity. -/
theorem model_axis_labels (d : Multiplicity) :
    ("visibility", "full ring multiplicity view") ∈ (model d).assumptions ∧
    ("program", "deterministic oblivious; Unit state and light; n parameter") ∈
      (model d).assumptions ∧
    ("frames", "adversarial per-round per-robot orientations; no common chirality") ∈
      (model d).assumptions ∧
    ("safety", "goal: round-boundary node exclusivity and no endpoint exchange") ∈
      (model d).assumptions := by
  simp [model]

/-- The restriction labels are metadata, not certificates of source fidelity. -/
theorem model_scope_labels (d : Multiplicity) :
    ("ring size", "n >= 3") ∈ (model d).assumptions ∧
    ("admission", "0 < agents < n") ∈ (model d).assumptions := by
  simp [model]

/-- The world type enforces the ring-size restriction, while admission is
exactly the positive, strictly sub-ring-size robot-count condition. -/
theorem model_admits_iff (d : Multiplicity) (p : ObliviousRingProgram)
    (w : ObliviousRingInstance) :
    (model d).admits p w ↔ 3 ≤ w.n ∧ 0 < p.robots ∧ p.robots < w.n := by
  constructor
  · intro h
    exact ⟨w.hn, h⟩
  · intro h
    exact h.2

/-- Equivalence of the model's interface to the repaired round task. -/
theorem model_solves_iff_repaired (d : Multiplicity) (p : ObliviousRingProgram)
    (w : ObliviousRingInstance) :
    (model d).Solves p w ↔
      RingSafetyAdapter.RepairedRoundTask p w d IsSSync .exclusivePerpetual :=
  (RingSafetyAdapter.repairedRoundTask_ssync_iff_source p w d .exclusivePerpetual).symm

/-- A concrete program for demonstrating that a fixed positive team is admitted;
its prescribed placement is not used by the round task. -/
def idle (k : ℕ) : ObliviousRingProgram where
  robots := k
  initPos := fun _ _ _ => 0
  compute := fun _ _ => .stay

theorem admitted_example (d : Multiplicity) (n k : ℕ)
    (hn : 3 ≤ n) (hk : 0 < k) (hkn : k < n) :
    (fixedSizeTeamScope (model d) n k).programs (idle k) ∧
    (fixedSizeTeamScope (model d) n k).inhabitedFor (idle k) := by
  exact ⟨rfl, ⟨⟨n, hn⟩, ⟨hk, hkn⟩, rfl⟩⟩

/-- No zero-team program is admitted, independently of the scope. -/
theorem zero_not_admitted (d : Multiplicity) (p : ObliviousRingProgram)
    (w : ObliviousRingInstance) (hp : p.robots = 0) : ¬ (model d).admits p w := by
  intro h
  change 0 < p.robots ∧ p.robots < w.n at h
  omega

/-- Fixed-size two-robot impossibility in strong multiplicity. The candidate
program is chosen after the ring size; it must solve every tower-free start. -/
theorem two_impossible_strong (n : ℕ) (_hn : 3 ≤ n) :
    ScopedQuestion (model .strong) (fixedSizeTeamScope (model .strong) n 2)
      .finite .finite .finite .finite := by
  apply ScopedQuestion.of_counterexamples
  intro p hp _ _ _ _ hi
  obtain ⟨w, hw⟩ := hi
  refine ⟨w, hw, ?_⟩
  change p.robots = 2 at hp
  change ¬ SourceOperational.SourceRoundTask p w .strong IsSSync .exclusivePerpetual
  unfold SourceOperational.SourceRoundTask
  have h := RingEvenTeams.source_even_team_impossible_ssync w.hn
    (show 0 < p.robots by omega) (show Even p.robots by rw [hp]; decide)
    (show p.robots < w.n from hw.1.2) (p.toAlgorithm w.n .strong)
  exact h

/-- The one-robot periodic counterexecution also refutes the scoped task. -/
theorem one_impossible_strong (n : ℕ) (hn : 3 ≤ n) :
    ScopedQuestion (model .strong) (fixedSizeTeamScope (model .strong) n 1)
      .finite .finite .finite .finite := by
  apply ScopedQuestion.of_counterexamples
  intro p hp _ _ _ _ hi
  obtain ⟨w, hw⟩ := hi
  refine ⟨w, hw, ?_⟩
  change p.robots = 1 at hp
  have hs : w.n = n := hw.2
  have params : ExclusiveContracts.PeriodicParameters w.n p.robots :=
    ⟨w.hn, by omega, by rw [hp]; exact one_dvd _, by omega⟩
  obtain ⟨pos, hpos, e, he, hfs, _safe, hfail⟩ :=
    PeriodicBridge.source_periodic_exclusive_obstruction w.n p.robots params Unit
      (p.toAlgorithm w.n .strong)
  letI : Nonempty (Fin p.robots) := ⟨⟨0, by omega⟩⟩
  intro task
  change SourceOperational.SourceRoundTask p w .strong IsSSync .exclusivePerpetual at task
  exact hfail (task pos hpos e he hfs.isSSync)

/-- On each ring in the threshold range, one robot fails in every formal
multiplicity mode. The program is selected after the ring size. -/
theorem one_impossible (n : ℕ) (hn : 10 ≤ n) (hdiv : ¬ 3 ∣ n)
    (d : Multiplicity) :
    ScopedQuestion (model d) (fixedSizeTeamScope (model d) n 1)
      .finite .finite .finite .finite := by
  apply ScopedQuestion.of_counterexamples
  intro p hp _ _ _ _ hi
  obtain ⟨w, hw⟩ := hi
  refine ⟨w, hw, ?_⟩
  intro hs
  have ht := (model_solves_iff_repaired d p w).mp hs
  have heq : w.n = n := hw.2
  cases p with
  | mk k init compute =>
    change k = 1 at hp
    subst k
    change RingSafetyAdapter.RepairedAlgorithmRoundTask IsSSync .exclusivePerpetual
      ((⟨1, init, compute⟩ : ObliviousRingProgram).toAlgorithm w.n d) at ht
    rw [heq] at ht
    exact (RepairedRingThreshold.fixed_ring_threshold_all hn hdiv d).2.1 Unit _ ht

/-- The same fixed-ring lower bound for two robots and every multiplicity mode. -/
theorem two_impossible (n : ℕ) (hn : 10 ≤ n) (hdiv : ¬ 3 ∣ n)
    (d : Multiplicity) :
    ScopedQuestion (model d) (fixedSizeTeamScope (model d) n 2)
      .finite .finite .finite .finite := by
  apply ScopedQuestion.of_counterexamples
  intro p hp _ _ _ _ hi
  obtain ⟨w, hw⟩ := hi
  refine ⟨w, hw, ?_⟩
  intro hs
  have ht := (model_solves_iff_repaired d p w).mp hs
  have heq : w.n = n := hw.2
  cases p with
  | mk k init compute =>
    change k = 2 at hp
    subst k
    change RingSafetyAdapter.RepairedAlgorithmRoundTask IsSSync .exclusivePerpetual
      ((⟨2, init, compute⟩ : ObliviousRingProgram).toAlgorithm w.n d) at ht
    rw [heq] at ht
    exact (RepairedRingThreshold.fixed_ring_threshold_all hn hdiv d).2.2 Unit _ ht

/-- The existing corrected program solves the scoped task on each fixed ring. -/
theorem three_suffices (n : ℕ) (hn : 10 ≤ n) (hdiv : ¬ 3 ∣ n)
    (d : Multiplicity) :
    ScopedClaim (model d) (fixedSizeTeamScope (model d) n 3)
      .finite .finite .finite .finite := by
  let p := MobilityMatters.Variants.ObliviousExploration.CorrectedThree.program
  refine ⟨p, rfl, trivial, trivial, trivial, trivial, ?_, ?_⟩
  · exact ⟨⟨n, by omega⟩, ⟨by decide, by change 3 < n; omega⟩, rfl⟩
  · intro w hw
    apply (model_solves_iff_repaired d p w).mpr
    have heq : w.n = n := hw.2
    change RingSafetyAdapter.RepairedAlgorithmRoundTask IsSSync .exclusivePerpetual
      (p.toAlgorithm w.n d)
    rw [heq]
    exact (RepairedRingThreshold.fixed_ring_threshold_all hn hdiv d).1

/-- The scoped positive result comes with an actual initialized, fault-free,
fair successful execution of the same corrected program on the fixed ring. -/
theorem three_suffices_nonvacuous (n : ℕ) (hn : 10 ≤ n) (hdiv : ¬ 3 ∣ n)
    (d : Multiplicity) :
    ScopedClaim (model d) (fixedSizeTeamScope (model d) n 3)
      .finite .finite .finite .finite ∧
    ∃ pos : Fin 3 → ZMod n, Function.Injective pos ∧
      ∃ e : RelaxedExecution (obliviousRingSystem n 3 d)
          (MobilityMatters.Variants.ObliviousExploration.CorrectedThree.program.toAlgorithm n d),
        e.conf 0 = initialConfiguration (obliviousRingSystem n 3 d)
          (MobilityMatters.Variants.ObliviousExploration.CorrectedThree.program.toAlgorithm n d) pos ∧
        NoFaults e ∧ IsSSync e.sched ∧
        RingSafetyAdapter.RepairedGoal .exclusivePerpetual e :=
  ⟨three_suffices n hn hdiv d, (RepairedRingThreshold.nonvacuous hn hdiv d).2⟩

/-- One fixed-ring scoped threshold, with inhabited lower-bound scopes and an
actual successful execution. All resource fields except robot count are
placeholders: `.finite` asserts no colour, memory, team, or time bound.
This is neither an asymptotic nor a source-fidelity or ASYNC result, and the
admission condition excludes the full-size team `k = n`. -/
theorem fixed_ring_scoped_threshold_nonvacuous (n : ℕ) (hn : 10 ≤ n)
    (hdiv : ¬ 3 ∣ n) (d : Multiplicity) :
    ScopedQuestion (model d) (fixedSizeTeamScope (model d) n 1)
      .finite .finite .finite .finite ∧
    (∃ p, (fixedSizeTeamScope (model d) n 1).programs p ∧
      (fixedSizeTeamScope (model d) n 1).inhabitedFor p) ∧
    ScopedQuestion (model d) (fixedSizeTeamScope (model d) n 2)
      .finite .finite .finite .finite ∧
    (∃ p, (fixedSizeTeamScope (model d) n 2).programs p ∧
      (fixedSizeTeamScope (model d) n 2).inhabitedFor p) ∧
    ScopedClaim (model d) (fixedSizeTeamScope (model d) n 3)
      .finite .finite .finite .finite ∧
    ∃ pos : Fin 3 → ZMod n, Function.Injective pos ∧
      ∃ e : RelaxedExecution (obliviousRingSystem n 3 d)
          (MobilityMatters.Variants.ObliviousExploration.CorrectedThree.program.toAlgorithm n d),
        e.conf 0 = initialConfiguration (obliviousRingSystem n 3 d)
          (MobilityMatters.Variants.ObliviousExploration.CorrectedThree.program.toAlgorithm n d) pos ∧
        NoFaults e ∧ IsSSync e.sched ∧
        RingSafetyAdapter.RepairedGoal .exclusivePerpetual e := by
  exact ⟨one_impossible n hn hdiv d,
    ⟨idle 1, admitted_example d n 1 (by omega) (by omega) (by omega)⟩,
    two_impossible n hn hdiv d,
    ⟨idle 2, admitted_example d n 2 (by omega) (by omega) (by omega)⟩,
    three_suffices_nonvacuous n hn hdiv d⟩

/-- Ring worlds of size at least ten and not divisible by three. -/
def worldClass (w : ObliviousRingInstance) : Prop := 10 ≤ w.n ∧ ¬ 3 ∣ w.n

/-- The world class is independent of the program; admission is inherited from
`model`. For teams 1, 2 and 3 it includes every world in this class. -/
def nondivisibleScope (d : Multiplicity) (k : ℕ) : ClaimScope (model d) :=
  ⟨worldClass, fun p => p.robots = k⟩

/-- For any positive team of at most three, inherited admission excludes no
world in the stated class. -/
theorem nondivisible_admitted_iff (d : Multiplicity) (k : ℕ)
    (hk : 0 < k) (hk3 : k ≤ 3) (p : ObliviousRingProgram)
    (hp : p.robots = k) (w : ObliviousRingInstance) :
    (nondivisibleScope d k).admitted p w ↔ 10 ≤ w.n ∧ ¬ 3 ∣ w.n := by
  change (0 < p.robots ∧ p.robots < w.n) ∧ (10 ≤ w.n ∧ ¬ 3 ∣ w.n) ↔ _
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨by omega, by omega⟩, h⟩

/-- A concrete world in the class and an admitted candidate for each small team. -/
theorem nondivisible_admitted_example (d : Multiplicity) (k : ℕ)
    (hk : 0 < k) (hkn : k < 10) :
    (nondivisibleScope d k).programs (idle k) ∧
    (nondivisibleScope d k).inhabitedFor (idle k) := by
  exact ⟨rfl, ⟨⟨10, by decide⟩, ⟨hk, hkn⟩, by decide, by decide⟩⟩

/-- The same corrected program works for every multiplicity and every admitted
world in the class. Its compute function retains its ring-size parameter.
This is a quantifier-strengthened export of the existing corrected witness. -/
theorem uniform_three_suffices_all_multiplicities :
    ∃ p : ObliviousRingProgram, p.robots = 3 ∧
      ∀ d : Multiplicity, (nondivisibleScope d 3).inhabitedFor p ∧
        ∀ w, (nondivisibleScope d 3).admitted p w → (model d).Solves p w := by
  let p := MobilityMatters.Variants.ObliviousExploration.CorrectedThree.program
  refine ⟨p, rfl, fun d => ⟨?_, ?_⟩⟩
  · exact ⟨⟨10, by decide⟩, ⟨by decide, by decide⟩, by decide, by decide⟩
  · intro w hw
    apply (model_solves_iff_repaired d p w).mpr
    exact RepairedThreeWitness.correctedThree_repaired hw.2.1 hw.2.2 d

/-- One and the same corrected program solves all admitted worlds, not a
program selected after the ring size. -/
theorem uniform_three_suffices (d : Multiplicity) :
    ScopedClaim (model d) (nondivisibleScope d 3)
      .finite .finite .finite .finite := by
  let p := MobilityMatters.Variants.ObliviousExploration.CorrectedThree.program
  refine ⟨p, rfl, trivial, trivial, trivial, trivial, ?_, ?_⟩
  · exact ⟨⟨10, by decide⟩, ⟨by decide, by decide⟩, by decide, by decide⟩
  · intro w hw
    apply (model_solves_iff_repaired d p w).mpr
    exact RepairedThreeWitness.correctedThree_repaired hw.2.1 hw.2.2 d

/-- The fixed-ring obstructions give uniform impossibility on the same world
class. This wrapper uses the existing fixed-ring result, not a second proof. -/
theorem uniform_small_impossible (d : Multiplicity) (k : ℕ) (hk : k = 1 ∨ k = 2) :
    ScopedQuestion (model d) (nondivisibleScope d k)
      .finite .finite .finite .finite := by
  apply ScopedQuestion.of_counterexamples
  intro p hp _ _ _ _ hi
  obtain ⟨w, hw⟩ := hi
  refine ⟨w, hw, ?_⟩
  intro hs
  have ht := (model_solves_iff_repaired d p w).mp hs
  cases p with
  | mk robots init compute =>
    change robots = k at hp
    rcases hk with h | h <;> subst k <;> subst robots
    · exact (RepairedRingThreshold.fixed_ring_threshold_all hw.2.1 hw.2.2 d).2.1 Unit _ ht
    · exact (RepairedRingThreshold.fixed_ring_threshold_all hw.2.1 hw.2.2 d).2.2 Unit _ ht

/-- A uniform scoped threshold with inhabited candidate classes and an actual
successful execution on size ten. Resource fields other than agents are placeholders. -/
theorem uniform_scoped_threshold_nonvacuous (d : Multiplicity) :
    ScopedQuestion (model d) (nondivisibleScope d 1) .finite .finite .finite .finite ∧
    (∃ p, (nondivisibleScope d 1).programs p ∧ (nondivisibleScope d 1).inhabitedFor p) ∧
    ScopedQuestion (model d) (nondivisibleScope d 2) .finite .finite .finite .finite ∧
    (∃ p, (nondivisibleScope d 2).programs p ∧ (nondivisibleScope d 2).inhabitedFor p) ∧
    ScopedClaim (model d) (nondivisibleScope d 3) .finite .finite .finite .finite ∧
    ∃ pos : Fin 3 → ZMod 10, Function.Injective pos ∧
      ∃ e : RelaxedExecution (obliviousRingSystem 10 3 d)
          (MobilityMatters.Variants.ObliviousExploration.CorrectedThree.program.toAlgorithm 10 d),
        e.conf 0 = initialConfiguration (obliviousRingSystem 10 3 d)
          (MobilityMatters.Variants.ObliviousExploration.CorrectedThree.program.toAlgorithm 10 d) pos ∧
        NoFaults e ∧ IsSSync e.sched ∧
        RingSafetyAdapter.RepairedGoal .exclusivePerpetual e := by
  exact ⟨uniform_small_impossible d 1 (Or.inl rfl),
    ⟨idle 1, nondivisible_admitted_example d 1 (by decide) (by decide)⟩,
    uniform_small_impossible d 2 (Or.inr rfl),
    ⟨idle 2, nondivisible_admitted_example d 2 (by decide) (by decide)⟩,
    uniform_three_suffices d, (RepairedRingThreshold.ten_nonvacuous d).2⟩

/-- Exact uniform `QuestionOn` shape on the separately repaired model. The
agent bound holds on every world; the solver is chosen before all admitted
worlds. Zero robots are excluded only by the model's admission predicate. -/
theorem uniform_small_questionOn (d : Multiplicity) :
    QuestionOn (model d) worldClass (.atMost (fun _ => 2)) .finite .finite .finite := by
  rintro ⟨p, hbound, _, _, _, ⟨w, hadm, hw⟩, hsolve⟩
  have hpos : 0 < p.robots := hadm.1
  have hle : p.robots ≤ 2 := hbound w
  have hk : p.robots = 1 ∨ p.robots = 2 := by omega
  apply uniform_small_impossible d p.robots hk
  refine ⟨p, rfl, trivial, trivial, trivial, trivial, ?_, ?_⟩
  · exact ⟨w, hadm, hw⟩
  · intro w' h
    exact hsolve w' h.1 h.2

/-- The corrected three-robot program meets the goal on an admitted world. -/
theorem worldClass_met (d : Multiplicity) : QuestionOn.Met (model d) worldClass := by
  let p := MobilityMatters.Variants.ObliviousExploration.CorrectedThree.program
  let w : ObliviousRingInstance := ⟨10, by decide⟩
  refine ⟨p, w, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_⟩
  apply (model_solves_iff_repaired d p w).mpr
  exact RepairedThreeWitness.correctedThree_repaired (by decide) (by decide) d

/-- Explicit admitted candidate/world pairs for both sizes occurring in the
lower bound; no assertion that either candidate solves the task. -/
theorem small_candidates (d : Multiplicity) :
    (∃ p w, p.robots = 1 ∧ (model d).admits p w ∧ worldClass w) ∧
    (∃ p w, p.robots = 2 ∧ (model d).admits p w ∧ worldClass w) := by
  exact ⟨⟨idle 1, ⟨10, by decide⟩, rfl, ⟨by decide, by decide⟩,
      ⟨by decide, by decide⟩⟩,
    ⟨idle 2, ⟨10, by decide⟩, rfl, ⟨by decide, by decide⟩,
      ⟨by decide, by decide⟩⟩⟩

#print axioms uniform_small_questionOn
#print axioms worldClass_met
#print axioms small_candidates
#print axioms model_scope_labels
#print axioms model_admits_iff
#print axioms uniform_scoped_threshold_nonvacuous
#print axioms uniform_three_suffices_all_multiplicities
#print axioms uniform_three_suffices
#print axioms uniform_small_impossible
#print axioms nondivisible_admitted_example
#print axioms nondivisible_admitted_iff
#print axioms fixed_ring_scoped_threshold_nonvacuous
#print axioms three_suffices_nonvacuous
#print axioms one_impossible
#print axioms two_impossible
#print axioms three_suffices
#print axioms one_impossible_strong
#print axioms admitted_example
#print axioms zero_not_admitted
#print axioms two_impossible_strong

end MobilityMatters.Survey.ObliviousExploration.RepairedScopedModel
