module

public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.RoundRobin
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Strong
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.ByzantineStatic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal
public import MobilityMatters.Formalization.TeamFromInstance.Complexity
public import MobilityMatters.Survey.PatternFormation.ExecutionFacts

@[expose] public section

/-!
# Round-robin gathering under static Byzantine faults

| Source | Lean declaration | Status |
| --- | --- | --- |
| Frei2026Byzantine §2 pp. 4–5, Definition 1 | `model`, `exactModel` | DEFINED |
| Frei2026Byzantine Theorem 1 and Corollary 1 p. 6, budget reading | `budget_iff` | PROVED |
| Frei2026Byzantine Theorem 1 p. 6, gathering guarantee | `upperStatement` | STATED ONLY |
| Frei2026Byzantine Theorem 2 p. 7, two exact fault classes | `lowerStatement` | STATED ONLY |
| Survey colour tightness | `colourStatement` | STATED ONLY |
| Frei2026Byzantine general resilience gap and §5 open problem | — | NOT STATED |

Definitions 1–2 take `n ≥ 2` and `0 ≤ f < n`; all starts, including colocated
starts, are admitted. Theorem 1 covers the union of the exact fault classes
`4*f^2 ≤ n`, as certified by `budget_iff`. It needs one program with no fault
count as input. Theorem 2 uses the same program at each fixed team size and
compares exact counts 0 and `(n+1)/2`. Theorem 3 and the single-fault discussion
are supplemental source results outside this model task.

The program sees a strong-multiplicity snapshot centred at its own position.
The frame's linear part can change at every activation. The gathering instance
supplies no target pattern. Each admitted run measures time in rounds of the
engine (epochs for quantitative bounds); the finite result asks for eventual
permanent gathering on every run. The oblivious colour reading is zero.
-/

namespace MobilityMatters.Survey.Gathering.ByzantineRoundRobinModel

open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Assumptions
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Plane

noncomputable section

/-- The core's type-level axes. The scheduler reading is `RoundRobin.meaning`. -/
def axes : PlaneAxes where
  body := .point
  scheduler := .sequential
  memory := .oblivious
  frames := .none
  movement := .rigid
  multiplicity := .strong
  visibility := .unlimited
  opacity := .transparent
  faults := .byzantine
  faultBudget := 0
  algorithm := .deterministic
  ids := .anonymous
  recorded := ["body", "faults", "frames", "memory", "movement", "multiplicity", "opacity",
    "scheduler", "visibility"]

/-- The correct robots reach a common point and stay there. -/
def goal : PlaneGoal := { gatheringGoal .any with gatheringKind := .correct }

/-- The per-team budget in Theorem 1. -/
def budget (n : ℕ) : ℕ := Nat.sqrt n / 2

/-- For all naturals `n` and `f`, the count `f` is within `budget n = Nat.sqrt n / 2` exactly when
`4 * f ^ 2 ≤ n`. This certifies that `budget` is the fault bound of Theorem 1. -/
theorem budget_iff (n f : ℕ) : f ≤ budget n ↔ 4 * f ^ 2 ≤ n := by
  have hdiv : f ≤ budget n ↔ 2 * f ≤ Nat.sqrt n := by
    unfold budget
    omega
  rw [hdiv, ← show (2 * f) * (2 * f) = 4 * f ^ 2 by ring]
  constructor
  · intro h
    exact (Nat.mul_le_mul h h).trans (Nat.sqrt_le n)
  · intro h
    by_contra! hlarge
    have hnext : Nat.sqrt n + 1 ≤ 2 * f := hlarge
    exact (Nat.not_lt_of_ge ((Nat.mul_le_mul hnext hnext).trans h)) (Nat.lt_succ_sqrt n)

/-- The same non-fault assumptions are shared by both exact-count siblings. -/
def parts (faults : Assumptions.Model.Faults.Meaning) : Parts where
  body := Assumptions.Model.Body.Point.meaning
  scheduler := Assumptions.Model.Scheduler.RoundRobin.meaning
  memory := Assumptions.Model.Memory.Oblivious.meaning
  frames := Assumptions.Model.Frames.None.meaning
  movement := Assumptions.Model.Movement.Rigid.meaning
  multiplicity := Assumptions.Model.Multiplicity.Strong.meaning
  visibility := Assumptions.Model.Visibility.Unlimited.meaning
  opacity := Assumptions.Model.Opacity.Transparent.meaning
  faults := faults
  algorithm := Assumptions.Model.Algorithm.Deterministic.meaning
  ids := Assumptions.Model.Ids.Anonymous.meaning
  goal := Assumptions.Family.Gathering.Goal.meaning goal

/-- The active robot sees itself at the local origin. No target pattern is supplied. -/
def readings (faults : Assumptions.Model.Faults.Meaning) : Readings axes :=
  let base := (parts faults).readings axes goal
  { base with
    wellFormed := fun w => base.wellFormed w ∧ w.2.pattern = 0
    frames := fun k alg e => base.frames k alg e ∧
      ∀ t i, i ∈ e.sched t → ((e.adv t).frames i).origin = (e.conf t i).1.1 }

/-- The local own position is always zero on a robot's activation. -/
theorem active_own_zero {faults : Assumptions.Model.Faults.Meaning} {k : ℕ}
    {alg : PlaneAlgo axes k} (e : PlaneRun axes alg) (hframes : (readings faults).frames k alg e)
    (t : ℕ) (i : Fin k) (hi : i ∈ e.sched t) :
    ((e.adv t).frames i).toLocal (e.conf t i).1.1 = 0 := by
  rw [← hframes.2 t i hi]
  simp [Frame.toLocal]

def surveyAssumptions : Assumptions :=
  (axesToAssumptions axes goal).map fun (axis, value) =>
    (axis, if axis = "scheduler" then "round-robin" else value)

/-- The bounded Byzantine round-robin model, with a program uniform across teams. -/
def model : Model :=
  { modelOfT axes goal (readings (Assumptions.Model.Faults.ByzantineStatic.meaning budget))
      ((parts _).admitsIdle axes goal rfl) with assumptions := surveyAssumptions }

/-- The assumption list recorded by `model` is exactly these nine axis-value pairs. In particular
the scheduler is recorded as `"round-robin"`, the replacement made by `surveyAssumptions`. This
checks the recorded labels only, not the meanings in `readings`. -/
theorem model_assumptions : model.assumptions =
    [("body", "point"), ("faults", "byzantine"), ("frames", "none"), ("memory", "oblivious"),
     ("movement", "rigid"), ("multiplicity", "strong"), ("opacity", "transparent"),
     ("scheduler", "round-robin"), ("visibility", "unlimited")] := by
  decide

/-- Exact-count model for a program at a fixed team size. -/
def exactModel (count : ℕ → ℕ) : Model :=
  { modelOf axes goal (readings (Assumptions.Model.Faults.ByzantineStatic.meaningExact count))
    with assumptions := surveyAssumptions }

/-- The exact-count model with fault count `0` at every team size: the fault-free class compared
with `halfModel` in `lowerStatement`. -/
abbrev zeroModel : Model := exactModel (fun _ => 0)
abbrev halfModel : Model := exactModel (fun n => (n + 1) / 2)

/-- For any two fault-count functions, the exact-count models have the same type of algorithms, by
definition. Hence `lowerStatement` can run one `alg : zeroModel.Algo` in `halfModel` as well. -/
theorem exact_algorithms_eq (count count' : ℕ → ℕ) :
    (exactModel count).Algo = (exactModel count').Algo := rfl

/-- Theorem 1, with the allowable fault counts built into run admission. -/
def upperStatement : Prop :=
  ClaimT model .finite (.atMost fun _ => 0) .finite .finite

/-- Theorem 2, for every team size, with the same program in both fault classes. -/
def lowerStatement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ ∃ alg : zeroModel.Algo, zeroModel.agents alg = n ∧
    (∀ w, zeroModel.team w = n → zeroModel.Solves alg w) ∧
    (∀ w, halfModel.team w = n → halfModel.Solves alg w)

/-- The survey's zero-colour tightness row. -/
def colourStatement : Prop := ColourComplexityIsT model 0 .finite

abbrev boundedFaults := Assumptions.Model.Faults.ByzantineStatic.meaning budget
abbrev boundedReadings := readings boundedFaults

private theorem not_events (faults : Assumptions.Model.Faults.Meaning) :
    ¬ (readings faults).events :=
  fun h => Assumptions.Model.Scheduler.RoundRobin.eventGuard_iff.mp h.1

/-- The idle program will certify a gathered start and fail on a split start. -/
def idleProgram : model.Algo :=
  ⟨PlaneUniformProgram.ofProgram (PlaneProgram.ofAlgo (idlePlaneAlgo axes 0)),
    fun k hk => (parts boundedFaults).admitsIdle axes goal rfl k hk⟩

private theorem idle_run_at (k : ℕ) (hk : TeamOk goal.team k) :
    uniformRun axes goal boundedReadings ((parts boundedFaults).admitsIdle axes goal rfl)
      idleProgram () k =
      ⟨k, PlaneProgram.ofAlgo (idlePlaneAlgo axes k),
        (parts boundedFaults).admitsIdle axes goal rfl k hk⟩ := by
  classical
  unfold uniformRun
  exact dite_eq_left hk

theorem team_four : TeamOk goal.team 4 := show 2 ≤ 4 by decide

/-- Any initial positions of four robots are admitted as a world. -/
def world (pos : Fin 4 → P) : model.World :=
  ⟨⟨4, ⟨pos, 0⟩⟩, ⟨⟨team_four, trivial, trivial⟩, rfl⟩⟩

theorem idle_admits (pos : Fin 4 → P) : model.admits idleProgram (world pos) := by
  change (uniformRun axes goal boundedReadings ((parts boundedFaults).admitsIdle axes goal rfl)
    idleProgram () 4).1 = 4
  rw [idle_run_at 4 team_four]

def idleTrace (pos : Fin 4 → P) : PlaneRun axes (idlePlaneAlgo axes 4) where
  conf := fun _ i => ((pos i, ()), ())
  sched := fun t => {⟨t % 4, Nat.mod_lt _ (by decide)⟩}
  adv := fun _ => ⟨fun i => { compassFrame with origin := pos i }, fun _ => 1⟩

private theorem idleTrace_follows (pos : Fin 4 → P) (t : ℕ) (i : Fin 4) :
    (idleTrace pos).FollowsStep t i := by
  unfold RelaxedExecution.FollowsStep
  apply Prod.ext
  · apply Prod.ext
    · exact (Survey.PatternFormation.Scope.idle_step_pos axes _ _ _ i).symm
    · exact @Subsingleton.elim Unit inferInstance _ _
  · exact @Subsingleton.elim Unit inferInstance _ _

def oneFault : Set (Fin 4) := {0}

private theorem oneFault_budget : AtMostFaulty (budget 4) oneFault :=
  ⟨Set.finite_singleton _, by
    simp only [oneFault, Set.ncard_singleton]
    exact (budget_iff 4 1).2 (by decide)⟩

private theorem idleTrace_respects (pos : Fin 4 → P) (F : Set (Fin 4)) :
    Assumptions.Model.Faults.ByzantineStatic.Follows (idleTrace pos) F :=
  ⟨fun t i _ => idleTrace_follows pos t i, fun _ _ _ => rfl⟩

private theorem idleTrace_admitted (pos : Fin 4 → P) :
    Admitted boundedReadings (PlaneProgram.ofAlgo (idlePlaneAlgo axes 4)) rfl
      (world pos).1.2 (idleTrace pos) := by
  refine ⟨rfl, ⟨by decide, Equiv.refl _, fun _ => rfl⟩, ⟨?_, fun _ _ _ => rfl⟩,
    ⟨oneFault, oneFault_budget, idleTrace_respects pos oneFault⟩⟩
  intro t i
  exact Set.mem_univ _

/-- The admitted round run can carry a static singleton Byzantine set. -/
theorem admitted_nonempty_faults (pos : Fin 4 → P) :
    ∃ F : Set (Fin 4), F.Nonempty ∧ AtMostFaulty (budget 4) F ∧
      Assumptions.Model.Faults.ByzantineStatic.Follows (idleTrace pos) F ∧
      Admitted boundedReadings (PlaneProgram.ofAlgo (idlePlaneAlgo axes 4)) rfl
        (world pos).1.2 (idleTrace pos) :=
  ⟨oneFault, ⟨0, rfl⟩, oneFault_budget, idleTrace_respects pos oneFault,
    idleTrace_admitted pos⟩

/-- The already gathered start has an admitted run meeting the gathering goal. -/
theorem idle_goal_gathered (p : P) : model.goal idleProgram (world fun _ => p) := by
  change (modelOf axes goal boundedReadings).goal
    (uniformRun axes goal boundedReadings ((parts boundedFaults).admitsIdle axes goal rfl)
      idleProgram () 4) (world fun _ => p)
  rw [idle_run_at 4 team_four]
  refine ⟨rfl, ?_⟩
  simp only [not_events, ↓reduceIte]
  obtain ⟨h0, hS, hFr, hFault⟩ := idleTrace_admitted (fun _ => p)
  exact ⟨rfl, idleTrace (fun _ => p), h0, hS, hFr, hFault,
    fun _ _ _ => ⟨0, p, fun _ _ _ _ => rfl⟩⟩

/-- The idle program solves every run from the already gathered four-robot start. -/
theorem idle_solves_gathered (p : P) : model.Solves idleProgram (world fun _ => p) := by
  change (modelOf axes goal boundedReadings).Solves
    (uniformRun axes goal boundedReadings ((parts boundedFaults).admitsIdle axes goal rfl)
      idleProgram () 4) (world fun _ => p)
  rw [idle_run_at 4 team_four]
  refine ⟨rfl, ?_⟩
  simp only [not_events, ↓reduceIte]
  intro h e hstart _ _ _ F _ hF
  refine ⟨0, p, fun t _ i hi => ?_⟩
  change (e.conf t i).1.1 = p
  have hiF : i ∉ F := by simpa [correctRobots] using hi
  have hinit : (e.conf 0 i).1.1 = p := by rw [hstart]; rfl
  induction t with
  | zero => exact hinit
  | succ t ih =>
      rw [hF.1 t i hiF]
      exact (Survey.PatternFormation.Scope.idle_step_pos axes _ _ _ i).trans (ih (Nat.zero_le t))

/-- The idle program has an admitted run failing to gather two correct robots. -/
theorem idle_fails_split (p q : P) (hpq : p ≠ q) :
    ¬ model.Solves idleProgram (world fun i => if i = 1 then p else q) := by
  let pos : Fin 4 → P := fun i => if i = 1 then p else q
  change ¬ (modelOf axes goal boundedReadings).Solves
    (uniformRun axes goal boundedReadings ((parts boundedFaults).admitsIdle axes goal rfl)
      idleProgram () 4) (world pos)
  rw [idle_run_at 4 team_four]
  rintro ⟨_, hs⟩
  simp only [not_events, ↓reduceIte] at hs
  obtain ⟨h0, hS, hFr, hFault⟩ := idleTrace_admitted pos
  have hg := hs rfl (idleTrace pos) h0 hS hFr hFault oneFault oneFault_budget
    (idleTrace_respects pos oneFault)
  obtain ⟨T, z, hT⟩ := hg
  have h₁ : (1 : Fin 4) ∈ correctRobots oneFault := by
    simp [correctRobots, oneFault]
  have h₂ : (2 : Fin 4) ∈ correctRobots oneFault := by
    simp [correctRobots, oneFault]
  apply hpq
  have hp := hT T le_rfl 1 h₁
  have hq := hT T le_rfl 2 h₂
  simpa [idleTrace, pos] using hp.trans hq.symm

end

end MobilityMatters.Survey.Gathering.ByzantineRoundRobinModel
