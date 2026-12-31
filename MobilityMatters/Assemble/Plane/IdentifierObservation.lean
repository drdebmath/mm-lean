module

public import Mathlib.Analysis.Normed.Affine.Convex
public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Survey.Gathering.Goal

@[expose] public section

/-!
# Plane: robots with several programs (the identifier reading of [Asahiro2025MAS])

Hub task 786 (plane finding 14, PL-ids), after the contract approved on 8 Dec 2026.

**The discrepancy.**  The plane engine (`Assemble/Plane/Core.lean`) runs **one** program,
`PlaneAlgo axes k`, for every robot, and it never reads the `ids` axis
(`Survey/Gathering/HomonymousScope.engine_ignores_ids`).  In [Asahiro2025MAS] (arXiv v4,
§1, p. 2) a swarm of `n` robots runs a *set* `Φ` of target functions with `|Φ| ≤ n`; an
**assignment** `A : R → Φ` is a **surjection**, chosen against the algorithm, and `Φ` is an
algorithm for a problem when the swarm solves it "no matter which assignment `A` that `R`
takes".  Theorem 3 (pp. 13-14): the minimum algorithm size (MAS) of gathering under SSYNC is
`2`.

**The component of this file.**

* `stepFamily`: one round of the engine of `Common/Round.lean` in which robot `i` runs its own
  `Common.Algorithm` `algs i` over one system; `step_const_eq`: with a constant family it **is**
  `Common.step`.  `FamilyRun` and `FamilyRun.FollowsStep` are the run and its step predicate.
* `IdAlgorithm axes k l`: `l` plane programs over the axes `axes` for a team of `k` robots, with
  one number of colours; `IdAlgorithm.prog Φ j : PlaneAlgo axes k` is the `j`-th program, and
  every program runs over the same system `PlaneAlgo.system` (`IdAlgorithm.system_eq`).
* `IdAssignment k l`: the surjections `Fin k → Fin l`; `IdAlgorithm.assigned` gives every robot
  the program of its identifier.
* `IdAlgorithm.Solves` (one team) and `SolvesWithIds` (every team `k ≥ l`): for **every**
  surjective assignment, every admitted start and every run of the scheduler, the goal holds.
  Both require `l ≥ 1` (for `l = 0` no `Fin k → Fin 0` with `k ≥ 1` is surjective and the
  predicate would be vacuous; `IdAlgorithm.not_solves_zero`) and `l ≤ k` (|Φ| ≤ n, p. 2).

`Φ` is a set of **programs**, not a readable identifier: no robot reads its identifier or the
`ids` axis, exactly as in [Asahiro2025MAS], where a robot only executes its target function.

**Results.**

| source | Lean name | status |
|---|---|---|
| older reading = one program (§1 p. 2 with `|Φ| = 1`) | `ids_one_recovers_engine`, `solvesWithIds_one_iff` | PROVED, relative to this file's `EngineSolves`: for `l = 1` the new reading is the engine's solvability of `Φ.prog 0` |
| separating execution, `n = 2`, `|Φ| = 2`, SSYNC, non-rigid `δ = 1`, oblivious, no multiplicity, no common frame (the axes of the row) | `twoIds_gathers`, `twoIds_solves` | PROVED, from every start, under every fair schedule and every adversary (frames, stops) |
| one program does not suffice, same axes | `obligation_lb_Asahiro2025MAS_homonymous_0` (row, PROVED, cited, not re-derived) | PROVED elsewhere; CITED here, not proved in this file |
| [Asahiro2025MAS] Thm 3 upper half (`GATA`, every `n ≥ 2`, multiset view) | -- | NOT STATED (H-mult withheld, #258 option A) |
| row `obligation_Asahiro2025MAS_homonymous_0` | -- | NOT STATED (RESULT_NOT_STATED, #258 ruling (7)); restatement plan: over `IdAlgorithm` after the generator patch (coordinator scope) |
| row `obligation_optimal_colours_homonymous` | -- | NOT STATED (withheld with the row above) |

So the two readings differ at `l = 2`: under the axes of the row, `twoIds` gathers two robots for
both surjective assignments, while no single `PlaneAlgo` does (the row
`obligation_lb_Asahiro2025MAS_homonymous_0`, proved through `Bridge.not_solves`).  **The
separation from that row is cited, not proved here**: this file proves only the positive half
(`twoIds_gathers`, `twoIds_solves`); no theorem of this file specialises the row's negation to
`EngineSolves` on `axesTwoIds`.

**Relative to `EngineSolves`.**  `ids_one_recovers_engine` and `solvesWithIds_one_iff` compare
the new reading with this file's predicate `EngineSolves` (every `Common.Execution` of the
engine from `(start i, initLight, init)`), not with the generated model's `Solves`.  The bridge to
the generated model at `l = 1` is part of the 2b (generator scope): it must prove
`model_homonymous` `Solves` ↔ `EngineSolves` for `l = 1` (the model's scheduler, `Admitted` and
start conventions against those of `EngineSolves`).

**Affected builders.**  Only the variant `gathering/homonymous` (`axes_homonymous`,
`ids := .homonymous 1`) uses the `ids` axis among the plane models; the wiring of this component
into `Models/Homonymous.lean` needs the generator (`scripts/generate_models.py`,
`scripts/formalize.py`) and is posted as patch text for the coordinator, not done here.  This
file does **not** import `Models/Homonymous` (the 2b makes that model import this leaf): the axes
`axesTwoIds` are restated literally, and their agreement with `axes_homonymous` outside the
`ids` field belongs to the 2b.
-/

namespace MobilityMatters.Assemble.Plane.IdentifierObservation

open MobilityMatters MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Plane
  MobilityMatters.Assemble.Plane

/-! ## A program per robot in the engine of `Common/Round.lean` -/

section Family

variable {ι : Type*}

/-- **One round with a program per robot**: robot `i` runs the algorithm `algs i`; the
active robots run their cycle, the inactive ones are left as they were.  This is
`Common.step` with the program read at the robot. -/
noncomputable def stepFamily {S : Type*} (sys : System ι) (algs : ι → Algorithm sys S)
    (active : Set ι) (adv : sys.Adv) (c : Configuration sys S) : Configuration sys S :=
  open Classical in
  fun i =>
    if i ∈ active then
      let out := (algs i).compute (c i).2 (sys.look adv (fun j => (c j).1) i)
      ((sys.move adv (fun j => (c j).1) i out.2.2, out.2.1), out.1)
    else
      c i

/-- **The constant family is the engine**: when every robot runs the same algorithm, the round
with a program per robot is `Common.step`. -/
theorem step_const_eq {S : Type*} (sys : System ι) (alg : Algorithm sys S) :
    stepFamily sys (fun _ => alg) = step sys alg := rfl

theorem stepFamily_inactive {S : Type*} (sys : System ι) (algs : ι → Algorithm sys S)
    (active : Set ι) (adv : sys.Adv) (c : Configuration sys S) {i : ι} (hi : i ∉ active) :
    stepFamily sys algs active adv c i = c i := by
  simp only [stepFamily, ite_eq_right hi]

theorem stepFamily_active_position {S : Type*} (sys : System ι) (algs : ι → Algorithm sys S)
    (active : Set ι) (adv : sys.Adv) (c : Configuration sys S) {i : ι} (hi : i ∈ active) :
    (stepFamily sys algs active adv c i).1.1 =
      sys.move adv (fun j => (c j).1) i
        ((algs i).compute (c i).2 (sys.look adv (fun j => (c j).1) i)).2.2 := by
  simp only [stepFamily, ite_eq_left hi]

/-- A **run with a program per robot**: configurations, round schedule and adversary. -/
structure FamilyRun (sys : System ι) {S : Type*} (algs : ι → Algorithm sys S) where
  /-- The configuration at the beginning of round `t`. -/
  conf : ℕ → Configuration sys S
  /-- The robots activated in each round. -/
  sched : RoundSchedule ι
  /-- The adversary's choice in each round. -/
  adv : ℕ → sys.Adv

/-- Robot `i` **follows its program** in round `t`: it ends the round where `stepFamily` puts
it (the analogue of `RelaxedExecution.FollowsStep`). -/
def FamilyRun.FollowsStep {sys : System ι} {S : Type*} {algs : ι → Algorithm sys S}
    (e : FamilyRun sys algs) (t : ℕ) (i : ι) : Prop :=
  e.conf (t + 1) i = stepFamily sys algs (e.sched t) (e.adv t) (e.conf t) i

/-- The position of robot `i` in round `t`. -/
def FamilyRun.pos {sys : System ι} {S : Type*} {algs : ι → Algorithm sys S}
    (e : FamilyRun sys algs) (t : ℕ) (i : ι) : sys.Pos :=
  (e.conf t i).1.1

/-- An execution of the engine is a run of the constant family. -/
def FamilyRun.ofExecution {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) : FamilyRun sys (fun _ => alg) :=
  { conf := e.conf, sched := e.sched, adv := e.adv }

theorem FamilyRun.ofExecution_followsStep {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) (t : ℕ) (i : ι) : (FamilyRun.ofExecution e).FollowsStep t i := by
  show e.conf (t + 1) i = step sys alg (e.sched t) (e.adv t) (e.conf t) i
  rw [e.step_eq t]

/-- A run of the constant family in which every robot follows its program is an execution of
the engine. -/
def FamilyRun.toExecution {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : FamilyRun sys (fun _ => alg)) (h : ∀ t i, e.FollowsStep t i) : Execution sys alg where
  conf := e.conf
  sched := e.sched
  adv := e.adv
  step_eq t := funext fun i => by rw [← step_const_eq]; exact h t i

end Family

/-! ## Several plane programs -/

section PlanePrograms

variable {axes : PlaneAxes} {k l : ℕ}

/-- An **algorithm of `l` programs** for a team of `k` robots under the axes `axes`
([Asahiro2025MAS], §1: a set `Φ` of target functions).  The programs share the number of
colours, so that they run over one system. -/
structure IdAlgorithm (axes : PlaneAxes) (k l : ℕ) where
  /-- the number of colours of the light, common to the programs -/
  c : ℕ
  /-- the initial state of each program -/
  init : Fin l → planeState axes.memory
  /-- the initial colour of each program -/
  initLight : Fin l → planeLight axes.memory.access c
  /-- the *Compute* of each program -/
  compute : Fin l → planeView axes.multiplicity.level axes.memory.access c k →
    planeState axes.memory × planeLight axes.memory.access c × P

/-- The `j`-th program, as a program of the engine. -/
def IdAlgorithm.prog (Φ : IdAlgorithm axes k l) (j : Fin l) : PlaneAlgo axes k where
  c := Φ.c
  init := Φ.init j
  initLight := Φ.initLight j
  compute := Φ.compute j

/-- The system the programs run over (`l ≥ 1`): the engine's system of any of them. -/
noncomputable def IdAlgorithm.system (Φ : IdAlgorithm axes k l) (hl : 0 < l) : System (Fin k) :=
  PlaneAlgo.system axes (Φ.prog ⟨0, hl⟩)

/-- Every program runs over the same system. -/
theorem IdAlgorithm.system_eq (Φ : IdAlgorithm axes k l) (hl : 0 < l) (j : Fin l) :
    Φ.system hl = PlaneAlgo.system axes (Φ.prog j) := rfl

/-- The **assignments** of `l` programs to `k` robots: the surjections ([Asahiro2025MAS], p. 2). -/
abbrev IdAssignment (k l : ℕ) : Type := {A : Fin k → Fin l // Function.Surjective A}

/-- Every robot runs the program of its identifier. -/
def IdAlgorithm.assigned (Φ : IdAlgorithm axes k l) (hl : 0 < l) (A : Fin k → Fin l) :
    Fin k → Algorithm (Φ.system hl) (planeState axes.memory) :=
  fun i => PlaneAlgo.algorithm axes (Φ.prog (A i))

/-- The initial configuration: the robots at `start`, each with the initial colour and state of
its own program. -/
def IdAlgorithm.initialConf (Φ : IdAlgorithm axes k l) (hl : 0 < l) (A : Fin k → Fin l)
    (start : Config k) : Configuration (Φ.system hl) (planeState axes.memory) :=
  fun i => ((start i, Φ.initLight (A i)), Φ.init (A i))

/-- **`Φ` solves the goal** for the team `k`: `1 ≤ l ≤ k`, and for every surjective assignment,
every admitted start and every run under the scheduler predicate in which every robot follows
its program, the goal holds of the positions. -/
def IdAlgorithm.Solves (Φ : IdAlgorithm axes k l) (Admitted : Config k → Prop)
    (Sched : RoundSchedule (Fin k) → Prop) (Goal : (ℕ → Config k) → Prop) : Prop :=
  ∃ hl : 0 < l, l ≤ k ∧ ∀ A : IdAssignment k l, ∀ start, Admitted start →
    ∀ e : FamilyRun (Φ.system hl) (Φ.assigned hl A.1), e.conf 0 = Φ.initialConf hl A.1 start →
      (∀ t i, e.FollowsStep t i) → Sched e.sched → Goal (fun t i => e.pos t i)

/-- **Solvability with `l` programs** ([Asahiro2025MAS], §1), for every team `k ≥ l`. -/
def SolvesWithIds (axes : PlaneAxes) (l : ℕ) (Φ : ∀ k, IdAlgorithm axes k l)
    (Admitted : ∀ k, Config k → Prop) (Sched : ∀ k, RoundSchedule (Fin k) → Prop)
    (Goal : ∀ k, (ℕ → Config k) → Prop) : Prop :=
  0 < l ∧ ∀ k, l ≤ k → (Φ k).Solves (Admitted k) (Sched k) (Goal k)

/-- With no program at all nothing is solved: the predicate is not vacuous. -/
theorem IdAlgorithm.not_solves_zero (Φ : IdAlgorithm axes k 0) (Admitted : Config k → Prop)
    (Sched : RoundSchedule (Fin k) → Prop) (Goal : (ℕ → Config k) → Prop) :
    ¬ Φ.Solves Admitted Sched Goal := by
  rintro ⟨hl, -⟩
  exact Nat.lt_irrefl 0 hl

/-- **The engine's solvability** of one program: every execution of the engine
(`Common.Execution` of `PlaneAlgo.algorithm`) from an admitted start, under the scheduler
predicate, meets the goal. -/
def EngineSolves (alg : PlaneAlgo axes k) (Admitted : Config k → Prop)
    (Sched : RoundSchedule (Fin k) → Prop) (Goal : (ℕ → Config k) → Prop) : Prop :=
  ∀ start, Admitted start →
    ∀ e : Execution (PlaneAlgo.system axes alg) (PlaneAlgo.algorithm axes alg),
      e.conf 0 = (fun i => ((start i, alg.initLight), alg.init)) → Sched e.sched →
        Goal (fun t i => (e.conf t i).1.1)

/-- **The older reading is recovered for one program**: with `l = 1` every surjective
assignment is constant, and solvability with one program is the engine's solvability of that
program. -/
theorem ids_one_recovers_engine (Φ : IdAlgorithm axes k 1) (hk : 1 ≤ k)
    (Admitted : Config k → Prop) (Sched : RoundSchedule (Fin k) → Prop)
    (Goal : (ℕ → Config k) → Prop) :
    Φ.Solves Admitted Sched Goal ↔ EngineSolves (Φ.prog 0) Admitted Sched Goal := by
  constructor
  · rintro ⟨hl, -, h⟩ start hs e he0 hsch
    have hA : Function.Surjective (fun _ : Fin k => (0 : Fin 1)) :=
      fun j => ⟨⟨0, hk⟩, Subsingleton.elim _ _⟩
    exact h ⟨fun _ => 0, hA⟩ start hs (FamilyRun.ofExecution e) he0
      (FamilyRun.ofExecution_followsStep e) hsch
  · intro h
    refine ⟨Nat.one_pos, hk, ?_⟩
    rintro ⟨A, hA⟩ start hs e he0 hstep hsch
    have hA0 : A = fun _ => 0 := funext fun i => Subsingleton.elim _ _
    subst hA0
    exact h start hs
      { conf := e.conf, sched := e.sched, adv := e.adv,
        step_eq := fun t => funext fun i => hstep t i } he0 hsch

/-- `ids_one_recovers_engine` for every team. -/
theorem solvesWithIds_one_iff (Φ : ∀ k, IdAlgorithm axes k 1)
    (Admitted : ∀ k, Config k → Prop) (Sched : ∀ k, RoundSchedule (Fin k) → Prop)
    (Goal : ∀ k, (ℕ → Config k) → Prop) :
    SolvesWithIds axes 1 Φ Admitted Sched Goal ↔
      ∀ k, 1 ≤ k → EngineSolves ((Φ k).prog 0) (Admitted k) (Sched k) (Goal k) := by
  constructor
  · rintro ⟨-, h⟩ k hk
    exact (ids_one_recovers_engine (Φ k) hk _ _ _).1 (h k hk)
  · intro h
    exact ⟨Nat.one_pos, fun k hk => (ids_one_recovers_engine (Φ k) hk _ _ _).2 (h k hk)⟩

end PlanePrograms

/-! ## The separating execution: two robots, two programs -/

section TwoIds

open Classical

/-- The axes of the row `obligation_lb_Asahiro2025MAS_homonymous_0` (the record of
`axes_homonymous`, restated literally: SSYNC, oblivious, no multiplicity, no common frame,
non-rigid `δ = 1`, unlimited visibility, transparent) with two identifiers.  The engine does not
read the `ids` field.  The equation `{ axesTwoIds with ids := .homonymous 1 } = axes_homonymous`
is part of the 2b (in the generated Models file or a bridge file importing both). -/
def axesTwoIds : PlaneAxes where
  body := .point
  scheduler := .ssync
  memory := .oblivious
  frames := .none
  movement := .nonRigid 1
  multiplicity := .none
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .homonymous 2
  faultBudget := 0

/-- The destination of the moving program: the occupied point that is not the robot's own, if
there is one; otherwise stay. -/
noncomputable def goDest (v : Plane.View .none) : P :=
  if h : ∃ x, x ∈ (v.seen : Finset P) ∧ x ≠ v.own then h.choose else v.own

/-- Program `0` stays, program `1` moves to the other occupied point. -/
noncomputable def twoDest (j : Fin 2) (v : Plane.View .none) : P :=
  if j = 0 then v.own else goDest v

/-- **The two programs**: `{stay, move to the other occupied point}`. -/
noncomputable def twoIds : IdAlgorithm axesTwoIds 2 2 where
  c := 0
  init := fun _ => ()
  initLight := fun _ => ()
  compute := fun j v => ((), (), twoDest j (v : Plane.View .none))

theorem toLocal_injective (F : Frame) : Function.Injective F.toLocal := fun a b h => by
  rw [← F.toGlobal_toLocal a, h, F.toGlobal_toLocal]

theorem stopPoint_self (p : P) (τ δ : ℝ) : stopPoint p p τ δ = p := by
  unfold stopPoint
  split_ifs <;> simp

theorem mem_seen (F : Frame) (pos : Fin 2 → P) (i : Fin 2) (x : P) :
    x ∈ (Multiplicity.observe .none (visiblePositions .unlimited F pos i) : Finset P) ↔
      ∃ j, x = F.toLocal (pos j) := by
  rw [Multiplicity.observe_none_mem]
  simp only [visiblePositions, visibleRobots, Visibility.Sees, SeesUnlimited, Multiset.mem_cons,
    Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
  constructor
  · rintro (h | ⟨a, -, h⟩)
    · exact ⟨i, h⟩
    · exact ⟨a, h.symm⟩
  · rintro ⟨j, rfl⟩
    by_cases hj : j = i
    · subst hj; left; rfl
    · right; exact ⟨j, hj, rfl⟩

theorem fin2_other : ∀ i j m : Fin 2, j ≠ i → m ≠ i → m = j := by decide

theorem fin2_cases : ∀ s g i : Fin 2, s ≠ g → i = s ∨ i = g := by decide

/-- The moving program goes to the other robot's point (to its own point when they coincide). -/
theorem goDest_spec (F : Frame) (pos : Fin 2 → P) {i j : Fin 2} (hij : j ≠ i) :
    F.toGlobal (goDest ⟨F.toLocal (pos i),
      Multiplicity.observe .none (visiblePositions .unlimited F pos i)⟩) = pos j := by
  unfold goDest
  split_ifs with h
  · obtain ⟨hx, hne⟩ := h.choose_spec
    obtain ⟨m, hm⟩ := (mem_seen F pos i _).1 hx
    have hmi : m ≠ i := by
      rintro rfl
      exact hne hm
    rw [hm, fin2_other i j m hij hmi, F.toGlobal_toLocal]
  · simp only [not_exists, not_and, not_not] at h
    have := h (F.toLocal (pos j)) ((mem_seen F pos i _).2 ⟨j, rfl⟩)
    rw [← this, F.toGlobal_toLocal]

/-- One round of the two programs, at an active robot `i`. -/
theorem twoIds_pos_active (A : Fin 2 → Fin 2)
    (e : FamilyRun (twoIds.system Nat.zero_lt_two) (twoIds.assigned Nat.zero_lt_two A))
    {t : ℕ} {i : Fin 2} (h : e.FollowsStep t i) (hi : i ∈ e.sched t) :
    e.pos (t + 1) i =
      stopPoint (e.pos t i) ((PlaneAdv.frames (e.adv t) i).toGlobal (twoDest (A i)
        ⟨(PlaneAdv.frames (e.adv t) i).toLocal (e.pos t i),
          Multiplicity.observe .none (visiblePositions .unlimited (PlaneAdv.frames (e.adv t) i)
            (fun j => e.pos t j) i)⟩)) (PlaneAdv.travel (e.adv t) i) 1 := by
  unfold FamilyRun.pos
  rw [h, stepFamily_active_position _ _ _ _ _ hi]
  rfl

/-- An inactive robot does not move. -/
theorem twoIds_pos_inactive (A : Fin 2 → Fin 2)
    (e : FamilyRun (twoIds.system Nat.zero_lt_two) (twoIds.assigned Nat.zero_lt_two A))
    {t : ℕ} {i : Fin 2} (h : e.FollowsStep t i) (hi : i ∉ e.sched t) :
    e.pos (t + 1) i = e.pos t i := by
  unfold FamilyRun.pos
  rw [h, stepFamily_inactive _ _ _ _ _ hi]

/-- **The separating execution**: under the axes of the row (SSYNC, oblivious, no multiplicity,
no common frame, non-rigid `δ = 1`), two robots running `twoIds` gather, for **both** surjective
assignments, from **every** start, under every fair schedule and every adversary (frames and
non-rigid stops).  The robot of program `0` never moves; the robot of program `1`, when active,
reaches the other robot or travels at least `δ = 1` towards it. -/
theorem twoIds_gathers (A : IdAssignment 2 2)
    (e : FamilyRun (twoIds.system Nat.zero_lt_two) (twoIds.assigned Nat.zero_lt_two A.1))
    (hstep : ∀ t i, e.FollowsStep t i) (hfair : e.sched.Fair) :
    Survey.Gathering.Gathers (fun t i => e.pos t i) := by
  obtain ⟨s, hs⟩ := A.2 0
  obtain ⟨g, hg⟩ := A.2 1
  have hsg : s ≠ g := by
    intro h
    rw [h, hg] at hs
    exact absurd hs (by decide)
  -- the robot of program `0` never moves
  have hstay : ∀ t, e.pos (t + 1) s = e.pos t s := by
    intro t
    by_cases ht : s ∈ e.sched t
    · rw [twoIds_pos_active A.1 e (hstep t s) ht, twoDest, hs, ite_eq_left rfl]
      exact (congrArg (fun x => stopPoint (e.pos t s) x (PlaneAdv.travel (e.adv t) s) 1)
        (Frame.toGlobal_toLocal _ _)).trans (stopPoint_self _ _ _)
    · exact twoIds_pos_inactive A.1 e (hstep t s) ht
  set q : P := e.pos 0 s with hqdef
  have hq : ∀ t, e.pos t s = q := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [hstay t, ih]
  -- the robot of program `1` moves towards `q`
  have hgo : ∀ t, g ∈ e.sched t →
      e.pos (t + 1) g = stopPoint (e.pos t g) q (PlaneAdv.travel (e.adv t) g) 1 := by
    intro t ht
    rw [twoIds_pos_active A.1 e (hstep t g) ht, twoDest, hg, ite_eq_right (by decide),
      goDest_spec (PlaneAdv.frames (e.adv t) g) (fun j => e.pos t j) hsg, hq t]
  let D : ℕ → ℝ := fun t => @dist P _ (e.pos t g) q
  have hD0 : ∀ t, 0 ≤ D t := fun t => @dist_nonneg P _ _ _
  have hseg : ∀ (p : P) (τ : ℝ),
      dist p (stopPoint p q τ 1) + dist (stopPoint p q τ 1) q = dist p q :=
    fun p τ => dist_add_dist_of_mem_segment (stopPoint_mem_segment p q τ 1)
  have hmono : ∀ t, D (t + 1) ≤ D t := by
    intro t
    show @dist P _ (e.pos (t + 1) g) q ≤ @dist P _ (e.pos t g) q
    by_cases ht : g ∈ e.sched t
    · rw [hgo t ht]
      have := hseg (e.pos t g) (PlaneAdv.travel (e.adv t) g)
      have := @dist_nonneg P _ (e.pos t g) (stopPoint (e.pos t g) q
        (PlaneAdv.travel (e.adv t) g) 1)
      linarith
    · rw [twoIds_pos_inactive A.1 e (hstep t g) ht]
  have hprog : ∀ t, g ∈ e.sched t → D (t + 1) = 0 ∨ D (t + 1) + 1 ≤ D t := by
    intro t ht
    show @dist P _ (e.pos (t + 1) g) q = 0 ∨ @dist P _ (e.pos (t + 1) g) q + 1 ≤ @dist P _ (e.pos t g) q
    rw [hgo t ht]
    rcases stopPoint_reaches_or_far (e.pos t g) q (PlaneAdv.travel (e.adv t) g) 1 with h | h
    · left; rw [h, dist_self]
    · right
      have := hseg (e.pos t g) (PlaneAdv.travel (e.adv t) g)
      linarith
  have hanti : Antitone D := antitone_nat_of_succ_le hmono
  have hreach : ∀ m : ℕ, ∀ t, D t ≤ m → ∃ t', D t' = 0 := by
    intro m
    induction m with
    | zero =>
      intro t ht
      exact ⟨t, le_antisymm (by simpa using ht) (hD0 t)⟩
    | succ m ih =>
      intro t ht
      obtain ⟨t1, ht1, hact⟩ := hfair g t
      rcases hprog t1 hact with h | h
      · exact ⟨t1 + 1, h⟩
      · refine ih (t1 + 1) ?_
        have := hanti ht1
        push_cast at ht
        linarith
  obtain ⟨m, hm⟩ := exists_nat_ge (D 0)
  obtain ⟨t0, ht0⟩ := hreach m 0 hm
  show ∃ T p, ∀ t ≥ T, ∀ i, e.pos t i = p
  refine ⟨t0, q, fun t ht i => ?_⟩
  rcases fin2_cases s g i hsg with rfl | rfl
  · exact hq t
  · have h1 := hanti ht
    have h2 : D t = 0 := le_antisymm (by rw [← ht0]; exact h1) (hD0 t)
    exact (@dist_eq_zero P _ _ _).1 h2

/-- `twoIds` **solves gathering with two programs** for the team of two robots, under SSYNC
(the scheduler of the row), from every start. -/
theorem twoIds_solves :
    twoIds.Solves (fun _ => True) IsSSync Survey.Gathering.Gathers :=
  ⟨Nat.zero_lt_two, le_rfl, fun A _ _ e _ hstep hss => twoIds_gathers A e hstep hss.2⟩

end TwoIds

end MobilityMatters.Assemble.Plane.IdentifierObservation

