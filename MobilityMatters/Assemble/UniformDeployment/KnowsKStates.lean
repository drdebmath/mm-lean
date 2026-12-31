module

public import MobilityMatters.Assemble.UniformDeployment

@[expose] public section

/-!
# Uniform deployment: agents that know `k` with unboundedly many states (hub task #722)

## Why (the finding of hub task #717)

In `assembleMasked ax .team g` an algorithm is read through `UAlgorithm.knowing .team`: an agent
that knows only the team size `k` has the state type `Fin (alg.states 0 k)`. For each `k` it is
**one finite automaton for every ring size `n`**. The agents of [Shibata2022Almost], Theorem 5
(they know `k`, not `n`, `k ≥ 4`), learn `n` and store distances up to `n`: they use
`O(k log n)` bits, a number of states that grows with `n`. "They do not know `n`" means that
their behaviour does not read `n`, not that their memory is bounded independently of `n`.
Embedding capacities by `Fin.castLE` does not help (ruling on #717): `init` commutes with the
embedding and every capacity segment must be closed under `step`, so every run stays in the
smallest capacity.

## The model of this file

A **knows-`k` algorithm** (`KAlgorithm`) has its states in `ℕ`: `init k`, `halted k s` and
`step k s v` read the team size `k`, never `n`. It runs on the configurations (`Conf`), schedules
(`USchedule`, `SchedOk`), views (`viewOf`), moves (`moveResult`) and goal (`Deployed`) of
`assemble`; the adversary (`KAdversary`) sees the configuration with `ℕ` states.

**The memory** is counted, as in `assembleMasked`, by the states that **occur** on the instance
(`OccursN`: some agent is in the state at some time of some admissible run), and
`bits = ⌈log₂ usedStatesN⌉` on valid instances. The natural-valued `Set.ncard` returns `0`
for an infinite set. The model therefore requires `OccursFinite` in `Solves` so that only
algorithms with finite occurring states on an instance can witness its solver memory claims.
Finiteness is checked per instance, and every valid ring remains admitted for every algorithm.

## The bridge

`UAlgorithm.embedTeam alg` is the `KAlgorithm` of `alg.knowing .team`: the state
`s : Fin (alg.states 0 k)` is the number `s.val`. Its runs are the runs of `alg.knowing .team`
read through `Fin.val` (`runN_embedTeam`), and `knowing_team_embeds` says that it has, on every
instance, the same goal, success, memory, time, time bound, moves and move bound in
`assembleKnowsK ax g` as `alg` has in `assembleMasked ax .team g`. The assumptions and
instance parameters agree, and the embedded algorithm has finitely many occurring states
on every instance (`occursFinite_embed`). So every positive result
over `assembleMasked ax .team g` transfers to `assembleKnowsK ax g` (with the witness
`embedTeam alg`), and every lower bound over `assembleKnowsK ax g` (a statement about all
`KAlgorithm`s) transfers back to `assembleMasked ax .team g`.

| Source | Lean name | Status |
| --- | --- | --- |
| Shibata2022Almost, §4, Theorem 5 (p. 15), knowledge and memory model | `KAlgorithm`, `assembleKnowsK` | DEFINED |
| Shibata2022Almost, Theorem 5, deployment algorithm and complexity | — | NOT STATED |
| Hub #722, finite memory for model solvers | `assembleKnowsK_solves_iff`, `not_assembleKnowsK_solves_with_bits_of_infinite` | PROVED |
| Hub #722, finite-automaton embedding | `runN_embedTeam`, `knowing_team_embeds` | PROVED |
-/

namespace MobilityMatters.Assemble.UniformDeployment

open MobilityMatters.Formalization
open scoped BigOperators

/-! ## Algorithms with `ℕ` states -/

/-- A **knows-`k` algorithm** with states in `ℕ`: the initial state, which states are halted, and
the step, each reading the team size `k` only. -/
structure KAlgorithm where
  init : ℕ → ℕ
  halted : ℕ → ℕ → Bool
  step : ℕ → ℕ → View → ℕ × Move

/-- The configuration with every state mapped by `f` (positions and blocked flags unchanged). -/
def Conf.mapSt {n k : ℕ} {σ τ : Type} (f : σ → τ) (c : Conf n k σ) : Conf n k τ :=
  ⟨c.pos, fun i => f (c.st i), c.blocked⟩

/-- **One step** of a knows-`k` algorithm, as `Conf.next`. -/
def Conf.nextN (alg : KAlgorithm) (dir : Direction) (n k : ℕ) (home : Fin k → ZMod n)
    (act : Fin k → Bool) (missing : Option (ZMod n)) (c : Conf n k ℕ) : Conf n k ℕ :=
  let live : Fin k → Bool := fun i => act i && !alg.halted k (c.st i)
  let out : Fin k → ℕ × Move := fun i => alg.step k (c.st i) (viewOf home c i)
  { pos := fun i => if live i then moveResult dir missing (c.pos i) (out i).2 else c.pos i
    st := fun i => if live i then (out i).1 else c.st i
    blocked := fun i => if live i then
        decide ((out i).2 ≠ .stay ∧ moveResult dir missing (c.pos i) (out i).2 = c.pos i)
      else c.blocked i }

/-- An **adversary** against a knows-`k` algorithm: the missing edge of each step, from the step
and the configuration. -/
def KAdversary (n k : ℕ) : Type := ℕ → Conf n k ℕ → Option (ZMod n)

/-- An admissible adversary: no missing edge on a static ring (as `AdvOk`). -/
def AdvOkN (ax : UDAxes) {n k : ℕ} (adv : KAdversary n k) : Prop :=
  ax.dynamics = .static → ∀ t c, adv t c = none

/-- The initial configuration: every agent on its home, in the initial state. -/
def initConfN (alg : KAlgorithm) (w : UInstance) : Conf w.n w.k ℕ :=
  ⟨w.start, fun _ => alg.init w.k, fun _ => false⟩

/-- The **run** of a knows-`k` algorithm. -/
def runN (alg : KAlgorithm) (dir : Direction) (w : UInstance) (sch : USchedule w.k)
    (adv : KAdversary w.n w.k) : ℕ → Conf w.n w.k ℕ
  | 0 => initConfN alg w
  | t + 1 => (runN alg dir w sch adv t).nextN alg dir w.n w.k w.start (sch t)
      (adv t (runN alg dir w sch adv t))

/-- The goal holds: deployed, and every agent has halted. -/
def DoneN (ax : UDAxes) (alg : KAlgorithm) (w : UInstance) (c : Conf w.n w.k ℕ) : Prop :=
  Deployed ax.goal c.pos ∧ ∀ i, alg.halted w.k (c.st i) = true

/-- **The algorithm solves the instance** (as `USolves`). -/
def USolvesN (ax : UDAxes) (alg : KAlgorithm) (w : UInstance) : Prop :=
  InstanceOk w ∧ ∀ (sch : USchedule w.k) (adv : KAdversary w.n w.k),
    SchedOk ax sch → AdvOkN ax adv → ∃ t, DoneN ax alg w (runN alg ax.direction w sch adv t)

/-- A **time bound** `T` (as `TimeBound`). -/
def TimeBoundN (ax : UDAxes) (alg : KAlgorithm) (w : UInstance) (T : ℕ) : Prop :=
  ∀ (sch : USchedule w.k) (adv : KAdversary w.n w.k), SchedOk ax sch → AdvOkN ax adv →
    ∀ t, RoundsBy sch T t → DoneN ax alg w (runN alg ax.direction w sch adv t)

/-- The **time**: the least time bound, `0` when there is none. -/
noncomputable def instanceTimeN (ax : UDAxes) (alg : KAlgorithm) (w : UInstance) : ℕ := by
  classical
  exact if h : ∃ T, TimeBoundN ax alg w T then Nat.find h else 0

/-- The moves of a run by step `t` (as `movesBy`). -/
def movesByN (alg : KAlgorithm) (dir : Direction) (w : UInstance) (sch : USchedule w.k)
    (adv : KAdversary w.n w.k) (t : ℕ) : ℕ :=
  ∑ s ∈ Finset.range t, ∑ i : Fin w.k,
    if (runN alg dir w sch adv (s + 1)).pos i = (runN alg dir w sch adv s).pos i then 0 else 1

/-- A **move bound** `m` (as `MoveBound`). -/
def MoveBoundN (ax : UDAxes) (alg : KAlgorithm) (w : UInstance) (m : ℕ) : Prop :=
  ∀ (sch : USchedule w.k) (adv : KAdversary w.n w.k), SchedOk ax sch → AdvOkN ax adv →
    ∀ t, movesByN alg ax.direction w sch adv t ≤ m

/-- The **moves**: the least move bound, `0` when there is none. -/
noncomputable def instanceMovesN (ax : UDAxes) (alg : KAlgorithm) (w : UInstance) : ℕ := by
  classical
  exact if h : ∃ m, MoveBoundN ax alg w m then Nat.find h else 0

/-! ## The memory: the states that occur -/

/-- A state **occurs** on the instance: some agent is in it at some time of some admissible
run. -/
def OccursN (ax : UDAxes) (alg : KAlgorithm) (w : UInstance) (s : ℕ) : Prop :=
  ∃ (sch : USchedule w.k) (adv : KAdversary w.n w.k), SchedOk ax sch ∧ AdvOkN ax adv ∧
    ∃ t i, (runN alg ax.direction w sch adv t).st i = s

/-- Only finitely many states occur on the instance. -/
def OccursFinite (ax : UDAxes) (alg : KAlgorithm) (w : UInstance) : Prop :=
  {s | OccursN ax alg w s}.Finite

/-- **The number of states that occur** on the instance, valid when `OccursFinite` holds. -/
noncomputable def usedStatesN (ax : UDAxes) (alg : KAlgorithm) (w : UInstance) : ℕ :=
  {s | OccursN ax alg w s}.ncard

/-! ## The model -/

/-- **The model of a variant whose agents know `k` only, with `ℕ` states**: the instances, goal,
time and moves of `assembleMasked ax .team g`, for knows-`k` algorithms. A solver must use
finitely many states across the admissible runs on the instance. -/
noncomputable def assembleKnowsK (ax : UDAxes) (_g : UDGoal) : Model where
  assumptions := axesToAssumptions ax
  World := UInstance
  Algo := KAlgorithm
  goal alg w := USolvesN ax alg w
  Solves alg w := USolvesN ax alg w ∧ OccursFinite ax alg w
  team w := w.k
  size w := w.n
  edges w := w.n
  degree _ := 2
  agents _ := 0
  colours _ := 0
  bits alg w := by
    classical
    exact if InstanceOk w then Nat.clog 2 (usedStatesN ax alg w) else 0
  time alg w := by
    classical
    exact if InstanceOk w then instanceTimeN ax alg w else 0
  admits _ w := InstanceOk w
  timeBounded alg w := ∃ T, TimeBoundN ax alg w T
  teamAt _ w := w.k
  moves alg w := by
    classical
    exact if InstanceOk w then instanceMovesN ax alg w else 0
  movesBounded alg w := ∃ m, MoveBoundN ax alg w m

/-- The model carries the assumptions of the variant. -/
theorem assembleKnowsK_assumptions (ax : UDAxes) (g : UDGoal) :
    (assembleKnowsK ax g).assumptions = axesToAssumptions ax := rfl

/-- Model success requires deployment and finite memory on the instance. -/
theorem assembleKnowsK_solves_iff (ax : UDAxes) (g : UDGoal) (alg : KAlgorithm) (w : UInstance) :
    (assembleKnowsK ax g).Solves alg w ↔ USolvesN ax alg w ∧ OccursFinite ax alg w :=
  Iff.rfl

/-- Infinitely many occurring states rule out every finite solver memory bound, including zero. -/
theorem not_assembleKnowsK_solves_with_bits_of_infinite (ax : UDAxes) (g : UDGoal)
    (alg : KAlgorithm) (w : UInstance) (b : ℕ) (h : {s | OccursN ax alg w s}.Infinite) :
    ¬ ((assembleKnowsK ax g).Solves alg w ∧ (assembleKnowsK ax g).bits alg w ≤ b) :=
  fun hbound => h ((assembleKnowsK_solves_iff ax g alg w).mp hbound.1).2

/-! ## The bridge: every masked algorithm is a knows-`k` algorithm -/

/-- **The knows-`k` algorithm of `alg.knowing .team`**: the state `s : Fin (alg.states 0 k)` is
the number `s.val`; numbers out of range (they never occur) are halted. -/
def UAlgorithm.embedTeam (alg : UAlgorithm) : KAlgorithm where
  init k := (alg.init 0 k).val
  halted k s := if h : s < alg.states 0 k then alg.halted 0 k ⟨s, h⟩ else true
  step k s v := if h : s < alg.states 0 k then
      ((alg.step 0 k ⟨s, h⟩ v).1.val, (alg.step 0 k ⟨s, h⟩ v).2) else (s, .stay)

section Bridge

variable (alg : UAlgorithm)

theorem embedTeam_halted (k : ℕ) (s : Fin (alg.states 0 k)) :
    alg.embedTeam.halted k s.val = alg.halted 0 k s := by
  simp [UAlgorithm.embedTeam, s.isLt]

theorem embedTeam_step (k : ℕ) (s : Fin (alg.states 0 k)) (v : View) :
    alg.embedTeam.step k s.val v = ((alg.step 0 k s v).1.val, (alg.step 0 k s v).2) := by
  simp [UAlgorithm.embedTeam, s.isLt]

theorem viewOf_mapSt {n k : ℕ} {σ τ : Type} (f : σ → τ) (home : Fin k → ZMod n)
    (c : Conf n k σ) (i : Fin k) : viewOf home (c.mapSt f) i = viewOf home c i := rfl

/-- One step commutes with the embedding. -/
theorem nextN_embedTeam (dir : Direction) (n k : ℕ) (home : Fin k → ZMod n)
    (act : Fin k → Bool) (missing : Option (ZMod n))
    (c : Conf n k (Fin ((alg.knowing .team).states n k))) :
    (c.mapSt Fin.val).nextN alg.embedTeam dir n k home act missing =
      (c.next (alg.knowing .team) dir n k home act missing).mapSt Fin.val := by
  have hh : ∀ i, alg.embedTeam.halted k (@Fin.val ((alg.knowing .team).states n k) (c.st i)) =
      (alg.knowing .team).halted n k (c.st i) := fun i => embedTeam_halted alg k (c.st i)
  have hs : ∀ i, alg.embedTeam.step k (@Fin.val ((alg.knowing .team).states n k) (c.st i))
      (viewOf home c i) =
      (((alg.knowing .team).step n k (c.st i) (viewOf home c i)).1.val,
        ((alg.knowing .team).step n k (c.st i) (viewOf home c i)).2) :=
    fun i => embedTeam_step alg k (c.st i) _
  have hv : ∀ i, viewOf home (⟨c.pos, fun i => (c.st i).val, c.blocked⟩ : Conf n k ℕ) i =
      viewOf home c i := fun _ => rfl
  simp only [Conf.nextN, Conf.next, Conf.mapSt, hv, hh, hs]
  congr 1
  funext i; split_ifs <;> rfl

/-- **The runs agree up to the embedding**, for adversaries that agree up to it. -/
theorem runN_embedTeam (dir : Direction) (w : UInstance) (sch : USchedule w.k)
    (adv : UAdversary (alg.knowing .team) w.n w.k) (advN : KAdversary w.n w.k)
    (hadv : ∀ t c, advN t (c.mapSt Fin.val) = adv t c) :
    ∀ t, runN alg.embedTeam dir w sch advN t =
      (run (alg.knowing .team) dir w sch adv t).mapSt Fin.val
  | 0 => rfl
  | t + 1 => by
    simp only [runN, run]
    rw [runN_embedTeam dir w sch adv advN hadv t, hadv, nextN_embedTeam]

/-- The Fin adversary read off a knows-`k` adversary. -/
def advOfN {w : UInstance} (advN : KAdversary w.n w.k) :
    UAdversary (alg.knowing .team) w.n w.k := fun t c => advN t (c.mapSt Fin.val)

/-- The knows-`k` adversary read off a Fin adversary (a number out of range is read as the
initial state). -/
def advToN {w : UInstance} (adv : UAdversary (alg.knowing .team) w.n w.k) :
    KAdversary w.n w.k := fun t c =>
  adv t (c.mapSt fun s => if h : s < alg.states 0 w.k then (⟨s, h⟩ : Fin (alg.states 0 w.k))
    else alg.init 0 w.k)

theorem advToN_spec {w : UInstance} (adv : UAdversary (alg.knowing .team) w.n w.k) :
    ∀ t c, advToN alg adv t (c.mapSt Fin.val) = adv t c := by
  intro t c
  simp only [advToN, Conf.mapSt]
  congr
  funext i
  have := (c.st i).isLt
  simp only [UAlgorithm.knowing] at this ⊢
  simp [this]

theorem advOfN_ok (ax : UDAxes) {w : UInstance} (advN : KAdversary w.n w.k)
    (h : AdvOkN ax advN) : AdvOk ax (advOfN alg advN) := fun hs t _ => h hs t _

theorem advToN_ok (ax : UDAxes) {w : UInstance} (adv : UAdversary (alg.knowing .team) w.n w.k)
    (h : AdvOk ax adv) : AdvOkN ax (advToN alg adv) := fun hs t _ => h hs t _

theorem doneN_embedTeam (ax : UDAxes) (w : UInstance)
    (c : Conf w.n w.k (Fin ((alg.knowing .team).states w.n w.k))) :
    DoneN ax alg.embedTeam w (c.mapSt Fin.val) ↔ Done ax (alg.knowing .team) w c := by
  simp only [DoneN, Done, Conf.mapSt]
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  have h := embedTeam_halted alg w.k (c.st i)
  exact Iff.of_eq (congrArg (· = true) h)

theorem usolves_embedTeam (ax : UDAxes) (w : UInstance) :
    USolvesN ax alg.embedTeam w ↔ USolves ax (alg.knowing .team) w := by
  refine and_congr Iff.rfl ⟨fun h sch adv hs ha => ?_, fun h sch advN hs ha => ?_⟩
  · obtain ⟨t, ht⟩ := h sch (advToN alg adv) hs (advToN_ok alg ax adv ha)
    refine ⟨t, ?_⟩
    rw [runN_embedTeam alg _ w sch adv _ (advToN_spec alg adv)] at ht
    exact (doneN_embedTeam alg ax w _).1 ht
  · obtain ⟨t, ht⟩ := h sch (advOfN alg advN) hs (advOfN_ok alg ax advN ha)
    refine ⟨t, ?_⟩
    rw [runN_embedTeam alg _ w sch (advOfN alg advN) advN (fun _ _ => rfl)]
    exact (doneN_embedTeam alg ax w _).2 ht

theorem timeBound_embedTeam (ax : UDAxes) (w : UInstance) (T : ℕ) :
    TimeBoundN ax alg.embedTeam w T ↔ TimeBound ax (alg.knowing .team) w T := by
  refine ⟨fun h sch adv hs ha t hr => ?_, fun h sch advN hs ha t hr => ?_⟩
  · have ht := h sch (advToN alg adv) hs (advToN_ok alg ax adv ha) t hr
    rw [runN_embedTeam alg _ w sch adv _ (advToN_spec alg adv)] at ht
    exact (doneN_embedTeam alg ax w _).1 ht
  · rw [runN_embedTeam alg _ w sch (advOfN alg advN) advN (fun _ _ => rfl)]
    exact (doneN_embedTeam alg ax w _).2 (h sch _ hs (advOfN_ok alg ax advN ha) t hr)

theorem movesByN_embedTeam (dir : Direction) (w : UInstance) (sch : USchedule w.k)
    (adv : UAdversary (alg.knowing .team) w.n w.k) (advN : KAdversary w.n w.k)
    (hadv : ∀ t c, advN t (c.mapSt Fin.val) = adv t c) (t : ℕ) :
    movesByN alg.embedTeam dir w sch advN t = movesBy (alg.knowing .team) dir w sch adv t := by
  simp only [movesByN, movesBy, runN_embedTeam alg dir w sch adv advN hadv, Conf.mapSt]

theorem moveBound_embedTeam (ax : UDAxes) (w : UInstance) (m : ℕ) :
    MoveBoundN ax alg.embedTeam w m ↔ MoveBound ax (alg.knowing .team) w m := by
  refine ⟨fun h sch adv hs ha t => ?_, fun h sch advN hs ha t => ?_⟩
  · rw [← movesByN_embedTeam alg _ w sch adv _ (advToN_spec alg adv)]
    exact h sch _ hs (advToN_ok alg ax adv ha) t
  · rw [movesByN_embedTeam alg _ w sch (advOfN alg advN) advN (fun _ _ => rfl)]
    exact h sch _ hs (advOfN_ok alg ax advN ha) t

theorem instanceTime_embedTeam (ax : UDAxes) (w : UInstance) :
    instanceTimeN ax alg.embedTeam w = instanceTime ax (alg.knowing .team) w := by
  have e : TimeBoundN ax alg.embedTeam w = TimeBound ax (alg.knowing .team) w :=
    funext fun T => propext (timeBound_embedTeam alg ax w T)
  unfold instanceTimeN instanceTime
  rw [e]

theorem instanceMoves_embedTeam (ax : UDAxes) (w : UInstance) :
    instanceMovesN ax alg.embedTeam w = instanceMoves ax (alg.knowing .team) w := by
  have e : MoveBoundN ax alg.embedTeam w = MoveBound ax (alg.knowing .team) w :=
    funext fun m => propext (moveBound_embedTeam alg ax w m)
  unfold instanceMovesN instanceMoves
  rw [e]

/-- The occurring states of the embedded algorithm are the numbers of the occurring states. -/
theorem occursN_embedTeam (ax : UDAxes) (w : UInstance) :
    {s | OccursN ax alg.embedTeam w s} =
      Fin.val '' {s | Occurs ax (alg.knowing .team) w s} := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨sch, advN, hs, ha, t, i, rfl⟩
    refine ⟨(run (alg.knowing .team) ax.direction w sch (advOfN alg advN) t).st i,
      ⟨sch, advOfN alg advN, hs, advOfN_ok alg ax advN ha, t, i, rfl⟩, ?_⟩
    rw [runN_embedTeam alg _ w sch (advOfN alg advN) advN (fun _ _ => rfl)]
    rfl
  · rintro ⟨s', ⟨sch, adv, hs, ha, t, i, rfl⟩, rfl⟩
    refine ⟨sch, advToN alg adv, hs, advToN_ok alg ax adv ha, t, i, ?_⟩
    rw [runN_embedTeam alg _ w sch adv _ (advToN_spec alg adv)]
    rfl

/-- Only finitely many states of an embedded algorithm occur. -/
theorem occursFinite_embed (ax : UDAxes) (w : UInstance) :
    OccursFinite ax alg.embedTeam w := by
  unfold OccursFinite
  rw [occursN_embedTeam]
  exact Set.Finite.image _ (Set.toFinite _)

theorem usedStates_embedTeam (ax : UDAxes) (w : UInstance) :
    usedStatesN ax alg.embedTeam w = usedStates ax (alg.knowing .team) w := by
  classical
  unfold usedStatesN usedStates
  rw [occursN_embedTeam, Set.ncard_image_of_injective _ Fin.val_injective,
    ← Nat.card_coe_set_eq]
  exact Nat.card_eq_fintype_card

/-- **The bridge** (hub task #722): the models agree on the assumptions and instance parameters,
and `alg.embedTeam` preserves the goal, success, memory, time and moves of the masked algorithm.
Positive results transfer to `assembleKnowsK ax g` and lower bounds transfer back. -/
theorem knowing_team_embeds (ax : UDAxes) (g : UDGoal) (w : UInstance) :
    ((assembleKnowsK ax g).goal alg.embedTeam w ↔ (assembleMasked ax .team g).goal alg w) ∧
    ((assembleKnowsK ax g).Solves alg.embedTeam w ↔ (assembleMasked ax .team g).Solves alg w) ∧
    (assembleKnowsK ax g).bits alg.embedTeam w = (assembleMasked ax .team g).bits alg w ∧
    (assembleKnowsK ax g).time alg.embedTeam w = (assembleMasked ax .team g).time alg w ∧
    ((assembleKnowsK ax g).timeBounded alg.embedTeam w ↔
      (assembleMasked ax .team g).timeBounded alg w) ∧
    (assembleKnowsK ax g).moves alg.embedTeam w = (assembleMasked ax .team g).moves alg w ∧
    ((assembleKnowsK ax g).movesBounded alg.embedTeam w ↔
      (assembleMasked ax .team g).movesBounded alg w) ∧
    ((assembleKnowsK ax g).admits alg.embedTeam w ↔ (assembleMasked ax .team g).admits alg w) ∧
    (assembleKnowsK ax g).teamAt alg.embedTeam w = (assembleMasked ax .team g).teamAt alg w ∧
    (assembleKnowsK ax g).agents alg.embedTeam = (assembleMasked ax .team g).agents alg ∧
    (assembleKnowsK ax g).colours alg.embedTeam = (assembleMasked ax .team g).colours alg ∧
    (assembleKnowsK ax g).assumptions = (assembleMasked ax .team g).assumptions ∧
    (assembleKnowsK ax g).team w = (assembleMasked ax .team g).team w ∧
    (assembleKnowsK ax g).size w = (assembleMasked ax .team g).size w ∧
    (assembleKnowsK ax g).edges w = (assembleMasked ax .team g).edges w ∧
    (assembleKnowsK ax g).degree w = (assembleMasked ax .team g).degree w := by
  refine ⟨usolves_embedTeam alg ax w, ?_, ?_, ?_, ?_, ?_, ?_,
    Iff.rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact (assembleKnowsK_solves_iff ax g alg.embedTeam w).trans
      ((and_iff_left (occursFinite_embed alg ax w)).trans (usolves_embedTeam alg ax w))
  · classical
    show (if InstanceOk w then _ else 0) = (if InstanceOk w then _ else 0)
    rw [usedStates_embedTeam]
  · classical
    show (if InstanceOk w then _ else 0) = (if InstanceOk w then _ else 0)
    rw [instanceTime_embedTeam]
  · exact exists_congr fun T => timeBound_embedTeam alg ax w T
  · classical
    show (if InstanceOk w then _ else 0) = (if InstanceOk w then _ else 0)
    rw [instanceMoves_embedTeam]
  · exact exists_congr fun m => moveBound_embedTeam alg ax w m

end Bridge

end MobilityMatters.Assemble.UniformDeployment
