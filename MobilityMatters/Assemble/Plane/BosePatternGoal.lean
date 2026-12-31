module

public import MobilityMatters.Assemble.Plane.Halt
public import MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal

@[expose] public section

/-!
# Opaque pattern formation with collision freedom, a final configuration and a uniform light
(hub task 1480; Bose et al. [Bose2021Opaque] §3.2 p. 7)

| Source | Lean reading | Status |
| --- | --- | --- |
| [Bose2021Opaque] §3.2 p. 7, "the movements must be collisionless … at any time t' in [0,t]" | `PlaneEventRun.SweepFree` (event runs), `PlaneRun.SweepFree` (round runs, not routed) | DEFINED |
| §3.2 p. 7, "the lights of all the robots at t are set to the same color" | `PlaneEventRun.UniformLightAt`, `PlaneEventRun.uniformLightAt_of_oblivious` | DEFINED / PROVED |
| §3.2 p. 7, "final configuration": every robot stable, and any robot taking a snapshot at t will not decide to move or change its color | `PlaneEventRun.StableAt`, `PlaneEventRun.FinalAt` (reading R-Q, coordinator ruling of 2 Dec 2026) | DEFINED |
| §3.2 p. 7, "P can be obtained from C(t) by translation, reflection, rotation, uniform scaling" | `Specs.SimilarTo` (reused) | REUSED |
| Goal, reading R-Q (routed) | `PlaneEventRun.BoseGoal`, `PlaneEventRun.BoseGoalFrom`, `Compose.Parts.boseEvents`, `Compose.composeBoseT` | DEFINED |
| Goal, reading R-H (explicit halt of #1405, not routed) | `PlaneEventRun.BoseGoalHalt` | DEFINED |
| Old positional goal | `PlaneEventRun.boseGoal_imp_goalTerminating`, `PlaneEventRun.boseGoalHalt_imp_goalTerminating` | PROVED |
| Positive witness | `Compose.idle_solves_bose` (idle program, with or without halt, on a start similar to the pattern) | PROVED |
| NEG-collision | `collisionRun_spec` | PROVED |
| NEG-light | `frozenRun_light_neg` | PROVED |
| NEG-halt; R-Q does not imply R-H | `idle_nohalt_not_boseGoalHalt`, `Compose.boseQ_not_imp_boseH` | PROVED |
| R-H implies R-Q | — | NOT PROVED (open; see below) |

**Readings.**  All robots of the routed variants are correct (fault-free), so the final-configuration
and light clauses read every robot.  The event index `t` samples the configuration after `t` atomic
events of the ASYNC engine (`Assemble/PlaneEventModel.lean`).

**Collision freedom between samples (audit).**  One event changes the position of at most one robot,
and the new point lies on the segment from its current point to its target (`EState.pos_run`), so
`segment (posAt t i) (posAt (t+1) i)` is exactly the path swept by `i` between samples `t` and `t+1`
while every other robot stands still.  `SweepFree` asks that no other robot lies on it; sample
injectivity alone (the old `GoalTerminating` readings) misses a robot passing through a stationary
one in one `arrive` (`collisionRun_spec`).  Concurrent moves of two robots are **serialised** by the
engine: for the ∀-run readings (`solves`, `timeBound`) this is exact, since the adversary may place
`progress` events at a crossing point; for the ∃-run reading (`meets`, witnesses) `SweepFree` reads
the serialised realisation.  **Missing engine prerequisite** (named, not built): a real-time
parametrisation of concurrent moves (a common clock).

**Stable robot (deviation D1 from contract item E4, disclosed).**  The contract read "stable" as
phase `.idle`.  In ASYNC the adversary may keep some robot between *Look* and *Move* at every
instant, so that reading would make no program meet the goal, while the source's robot "is stable"
when it is not moving and has no pending move.  `StableAt` therefore accepts a robot that waits, a
robot holding a snapshot whose computation leaves it where it is with the light it shows, and a robot
"moving" to the point it occupies.

**R-Q versus R-H.**  `Compose.boseQ_not_imp_boseH`: the never-halting idle program solves the R-Q
model on every start similar to the pattern, and no admitted run of it meets R-H.  The converse
(R-H with a halting program implies R-Q) is not proved: a halting *Compute* may change the light
(it sets the final colour), after which a fresh snapshot of the same robot may ask for a move, which
R-Q forbids and R-H does not see.  Per row: the positive rows (Thm 7, Thm 8, compass Thm 4.1 of
[Flocchini2008Arbitrary]) are stated under R-Q, as is the oblivious impossibility (Thm 1); no row is
credited by this file.
-/

namespace MobilityMatters.Assemble.Plane

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Plane

noncomputable section

variable {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}

/-! ## The predicates on event runs -/

/-- The light of robot `i` after `t` events. -/
def PlaneEventRun.lightAt (r : PlaneEventRun axes alg) (t : ℕ) (i : Fin k) :
    (PlaneAlgo.system axes alg).Light :=
  ((r.state t).conf i).1.2

/-- **Collision freedom of an event run** (§3.2 p. 7): at every sample the robots occupy distinct
points, and no robot lies on the segment another robot sweeps between this sample and the next. -/
def PlaneEventRun.SweepFree (r : PlaneEventRun axes alg) : Prop :=
  ∀ t i j, i ≠ j → r.posAt t i ≠ r.posAt t j ∧
    r.posAt t j ∉ segment ℝ (r.posAt t i) (r.posAt (t + 1) i)

/-- **Uniform light** at `T`: all robots show the same colour. -/
def PlaneEventRun.UniformLightAt (r : PlaneEventRun axes alg) (T : ℕ) : Prop :=
  ∀ i j, r.lightAt T i = r.lightAt T j

/-- The *Compute* of robot `i` on the snapshot it takes with the adversary's choice `a` of the
configuration `cf` leaves it at its point at `T` and with its light at `T`. -/
def PlaneEventRun.QuietOn (r : PlaneEventRun axes alg) (T : ℕ) (i : Fin k)
    (a : (PlaneAlgo.system axes alg).Adv)
    (cf : Fin k → (PlaneAlgo.system axes alg).Pos × (PlaneAlgo.system axes alg).Light) : Prop :=
  (PlaneAlgo.system axes alg).move a cf i
      ((PlaneAlgo.algorithm axes alg).compute ((r.state T).conf i).2
        ((PlaneAlgo.system axes alg).look a cf i)).2.2 = r.posAt T i ∧
    (PlaneEvents.planePaths axes alg).write ((PlaneAlgo.system axes alg).look a cf i)
      (r.lightAt T i)
      ((PlaneAlgo.algorithm axes alg).compute ((r.state T).conf i).2
        ((PlaneAlgo.system axes alg).look a cf i)).2.1 = r.lightAt T i

/-- Robot `i` is **stable** at `T` (§3.2 p. 7, deviation D1): it waits, or the snapshot it holds
computes no move and no change of colour, or it is "moving" to the point it occupies. -/
def PlaneEventRun.StableAt (r : PlaneEventRun axes alg) (T : ℕ) (i : Fin k) : Prop :=
  match (r.state T).phase i with
  | .idle => True
  | .looked a cf => r.QuietOn T i a cf
  | .moving y => y = r.posAt T i

/-- **Final configuration** at `T` (reading R-Q): every robot is stable, and any robot taking a
snapshot at `T`, in any frame the variant admits (`ok`), decides neither to move nor to change its
colour. -/
def PlaneEventRun.FinalAt (r : PlaneEventRun axes alg) (ok : (PlaneAlgo.system axes alg).Adv → Prop)
    (T : ℕ) : Prop :=
  (∀ i, r.StableAt T i) ∧ ∀ i a, ok a → r.QuietOn T i a (r.state T).seen

/-- **The goal from `T`** (R-Q): collision freedom, a final configuration with one colour at `T`,
no robot moves from `T` on, and the configuration at `T` is similar to the pattern. -/
def PlaneEventRun.BoseGoalFrom (r : PlaneEventRun axes alg)
    (ok : (PlaneAlgo.system axes alg).Adv → Prop) (F : Multiset P) (T : ℕ) : Prop :=
  r.SweepFree ∧ r.FinalAt ok T ∧ r.UniformLightAt T ∧
    (∀ i, Survey.PatternFormation.StoppedFrom r.posAt i T) ∧ Specs.SimilarTo (r.posAt T) F

/-- **The goal** of opaque pattern formation of [Bose2021Opaque] §3.2 p. 7, reading R-Q. -/
def PlaneEventRun.BoseGoal (r : PlaneEventRun axes alg)
    (ok : (PlaneAlgo.system axes alg).Adv → Prop) (F : Multiset P) : Prop :=
  ∃ T, r.BoseGoalFrom ok F T

/-- **The goal, reading R-H** (not routed): the final configuration is replaced by the explicit
halt of every robot of `C` (#1405). -/
def PlaneEventRun.BoseGoalHalt (r : PlaneEventRun axes alg) (C : Set (Fin k)) (F : Multiset P) :
    Prop :=
  r.SweepFree ∧ ∃ T, r.AllHaltedBy C T ∧ r.UniformLightAt T ∧
    (∀ i, Survey.PatternFormation.StoppedFrom r.posAt i T) ∧ Specs.SimilarTo (r.posAt T) F

/-- Round counterpart (not routed: every Bose-routed variant is ASYNC): distinct samples, and the
segments swept by two robots in one round are disjoint. -/
def PlaneRun.SweepFree (e : PlaneRun axes alg) : Prop :=
  ∀ t, Function.Injective (e.positions t) ∧ ∀ i j, i ≠ j →
    Disjoint (segment ℝ (e.positions t i) (e.positions (t + 1) i))
      (segment ℝ (e.positions t j) (e.positions (t + 1) j))

/-! ## Basic facts -/

theorem PlaneEventRun.sweepFree_imp_injective {r : PlaneEventRun axes alg} (h : r.SweepFree)
    (t : ℕ) : Function.Injective (r.posAt t) := by
  intro i j hij
  by_contra hne
  exact (h t i j hne).1 hij

/-- Once every robot is stopped from `T`, collision freedom is a condition on the samples up to
`T`. -/
theorem PlaneEventRun.sweepFree_iff_forall_le {r : PlaneEventRun axes alg} {T : ℕ}
    (hstop : ∀ i, Survey.PatternFormation.StoppedFrom r.posAt i T) :
    r.SweepFree ↔ ∀ t ≤ T, ∀ i j, i ≠ j → r.posAt t i ≠ r.posAt t j ∧
      r.posAt t j ∉ segment ℝ (r.posAt t i) (r.posAt (t + 1) i) := by
  refine ⟨fun h t _ => h t, fun h t i j hij => ?_⟩
  by_cases ht : t ≤ T
  · exact h t ht i j hij
  · have h1 : ∀ l, r.posAt t l = r.posAt T l := fun l => hstop l t (by omega)
    have h2 : ∀ l, r.posAt (t + 1) l = r.posAt T l := fun l => hstop l (t + 1) (by omega)
    have hne := (h T le_rfl i j hij).1
    rw [h1, h1, h2, segment_same]
    exact ⟨hne, fun hm => hne (Set.mem_singleton_iff.1 hm).symm⟩

/-- For oblivious robots the light clause is trivial. -/
theorem PlaneEventRun.uniformLightAt_of_oblivious (r : PlaneEventRun axes alg)
    (h : axes.memory.access = .none) (T : ℕ) : r.UniformLightAt T := by
  have : Subsingleton (planeLight axes.memory.access alg.c) := by
    rw [h]; exact (inferInstance : Subsingleton Unit)
  intro i j
  exact Subsingleton.elim (α := planeLight axes.memory.access alg.c) _ _

/-- **Old goal check** (R-Q): the goal implies the old positional goal `terminating`. -/
theorem PlaneEventRun.boseGoal_imp_goalTerminating {r : PlaneEventRun axes alg}
    {ok : (PlaneAlgo.system axes alg).Adv → Prop} {F : Multiset P} (h : r.BoseGoal ok F) :
    patternFormationHolds .terminating r.posAt F := by
  obtain ⟨T, -, -, -, hstop, hsim⟩ := h
  exact ⟨T, hstop, hsim⟩

/-- **Old goal check** (R-H). -/
theorem PlaneEventRun.boseGoalHalt_imp_goalTerminating {r : PlaneEventRun axes alg}
    {C : Set (Fin k)} {F : Multiset P} (h : r.BoseGoalHalt C F) :
    patternFormationHolds .terminating r.posAt F := by
  obtain ⟨-, T, -, -, hstop, hsim⟩ := h
  exact ⟨T, hstop, hsim⟩

/-- The light of a one-colour program has one value. -/
theorem planeLight_one_eq (a : LightAccess) (x y : planeLight a 1) : x = y := by
  cases a <;> first
    | exact Subsingleton.elim (α := Unit) x y
    | exact Subsingleton.elim (α := Fin 1) x y

/-- Constant distinct positions sweep nothing. -/
theorem sweep_const {p : Fin k → P} (hinj : Function.Injective p) {i j : Fin k} (hij : i ≠ j) :
    p i ≠ p j ∧ p j ∉ segment ℝ (p i) (p i) := by
  rw [segment_same]
  have hne : p i ≠ p j := fun h => hij (hinj h)
  exact ⟨hne, fun hm => hne (Set.mem_singleton_iff.1 hm).symm⟩

/-! ## The positive witness, on a run level -/

/-- A program that stays where it is and has a one-valued light meets the goal (at `T = 0`) in
every event run that starts at distinct points similar to the pattern. -/
theorem PlaneEventRun.boseGoal_of_stay (r : PlaneEventRun axes alg)
    (hstay : ∀ a cf i st, (PlaneAlgo.system axes alg).move a cf i
      ((PlaneAlgo.algorithm axes alg).compute st ((PlaneAlgo.system axes alg).look a cf i)).2.2 =
        (cf i).1)
    (hlight : ∀ x y : (PlaneAlgo.system axes alg).Light, x = y)
    (ok : (PlaneAlgo.system axes alg).Adv → Prop) {F : Multiset P}
    (hinj : Function.Injective (r.posAt 0)) (hsim : Specs.SimilarTo (r.posAt 0) F) :
    r.BoseGoal ok F := by
  have hpath : ∀ x z, (PlaneEvents.planePaths axes alg).on x x z → z = x := by
    intro x z hz
    have hz' : (show P from z) ∈ segment ℝ (show P from x) (show P from x) := hz
    rw [segment_same] at hz'
    exact hz'
  have hconst : ∀ t, r.posAt t = r.posAt 0 := fun t => funext fun i =>
    ((PlaneEvents.ERun.pos_const r hstay hpath t) i).1
  refine ⟨0, ?_, ⟨fun i => trivial, fun i a _ => ⟨hstay _ _ _ _, hlight _ _⟩⟩,
    fun i j => hlight _ _, fun i t _ => congrFun (hconst t) i, hsim⟩
  intro t i j hij
  rw [hconst t, hconst (t + 1)]
  exact sweep_const hinj hij

/-! ## NEG-halt: the never-halting idle program meets no R-H goal -/

theorem idle_nohalt_not_boseGoalHalt {k : ℕ} (hk : 0 < k)
    (r : PlaneEventRun axes (idleAlgoWithHalt axes k false)) {C : Set (Fin k)}
    (hC : (⟨0, hk⟩ : Fin k) ∈ C) (F : Multiset P) : ¬ r.BoseGoalHalt C F := by
  rintro ⟨-, T, hT, -⟩
  obtain ⟨t, -, ht⟩ := hT ⟨0, hk⟩ hC
  obtain ⟨-, -, a, cf, -, hh⟩ := ht
  exact Bool.false_ne_true hh

/-! ## NEG-light: a frozen run with two colours -/

/-- The **frozen run**: from `c₀`, nothing ever happens. -/
def frozenRun (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory))
    (a : PlaneAdv k) : PlaneEventRun axes alg :=
  ⟨c₀, fun _ => .idle, fun _ => a⟩

theorem frozenRun_state (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory))
    (a : PlaneAdv k) : ∀ t, (frozenRun c₀ a).state t = ⟨c₀, fun _ => .idle⟩ := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show ((frozenRun c₀ a).state t).run _ _ _ .idle = _
    rw [ih]; rfl

/-- **NEG-light.**  A frozen run at distinct points similar to the pattern is collision free, every
robot is stable and stopped and the configuration is similar to the pattern at every time, but two
different lights defeat the goal. -/
theorem frozenRun_light_neg (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory))
    (a : PlaneAdv k) {F : Multiset P}
    (hinj : Function.Injective (fun i => (c₀ i).1.1 : Fin k → P))
    (hsim : Specs.SimilarTo (fun i => (c₀ i).1.1 : Fin k → P) F)
    {i₀ j₀ : Fin k} (hl : (c₀ i₀).1.2 ≠ (c₀ j₀).1.2)
    (ok : (PlaneAlgo.system axes alg).Adv → Prop) :
    (frozenRun c₀ a).SweepFree ∧ (∀ T i, (frozenRun c₀ a).StableAt T i) ∧
      (∀ T i, Survey.PatternFormation.StoppedFrom (frozenRun c₀ a).posAt i T) ∧
      (∀ T, Specs.SimilarTo ((frozenRun c₀ a).posAt T) F) ∧
      ¬ (frozenRun c₀ a).BoseGoal ok F := by
  have hpos : ∀ t, (frozenRun c₀ a).posAt t = fun i => (c₀ i).1.1 := fun t => by
    funext i
    show (((frozenRun c₀ a).state t).conf i).1.1 = _
    rw [frozenRun_state]
  have hlt : ∀ t i, (frozenRun c₀ a).lightAt t i = (c₀ i).1.2 := fun t i => by
    show (((frozenRun c₀ a).state t).conf i).1.2 = _
    rw [frozenRun_state]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t i j hij
    rw [hpos t, hpos (t + 1)]
    exact sweep_const hinj hij
  · intro T i
    unfold PlaneEventRun.StableAt
    rw [frozenRun_state]
    trivial
  · intro T i t _
    rw [hpos t, hpos T]
  · intro T; rw [hpos T]; exact hsim
  · rintro ⟨T, -, -, hu, -⟩
    apply hl
    rw [← hlt T i₀, ← hlt T j₀]
    exact hu i₀ j₀

/-! ## NEG-collision: a robot passes through another in one move -/

/-- The frame of origin `x`, unit scale and no rotation. -/
def frameAt (x : P) : Frame := ⟨x, 1, one_pos, 1, by simp⟩

theorem frameAt_toGlobal_zero (x : P) : (frameAt x).toGlobal 0 = x := by
  simp [Frame.toGlobal, frameAt]

/-- The program that moves to the origin of its local frame (one colour). -/
def toOriginAlgo (axes : PlaneAxes) (k : ℕ) : PlaneAlgo axes k :=
  { idlePlaneAlgo axes k with
    compute := fun v => (((idlePlaneAlgo axes k).compute v).1,
      ((idlePlaneAlgo axes k).compute v).2.1, 0) }

/-- Two robots at `-x` and `0`; robot `0` looks, computes and arrives at the origin `x` of its
frame, passing through robot `1`. -/
def collisionRun (axes : PlaneAxes) (x : P) : PlaneEventRun axes (toOriginAlgo axes 2) :=
  ⟨fun i => ((![-x, 0] i, idleLight axes.memory), idleState axes.memory),
    fun t => match t with
      | 0 => .look 0
      | 1 => .compute 0
      | 2 => .arrive 0
      | _ => .idle,
    fun _ => ⟨fun _ => frameAt x, fun _ => 1⟩⟩

theorem collisionRun_move (axes : PlaneAxes) (x : P) (a : PlaneAdv 2) (ha : a = ⟨fun _ => frameAt x, fun _ => 1⟩) (cf) :
    (PlaneAlgo.system axes (toOriginAlgo axes 2)).move a cf 0 (0 : P) = x := by
  subst ha
  show planeMove axes.movement.movement _ cf 0 (0 : P) = x
  cases axes.movement.movement with
  | rigid => exact frameAt_toGlobal_zero x
  | nonRigid δ => simp [planeMove, stopPoint, frameAt_toGlobal_zero]

theorem collisionRun_pos (axes : PlaneAxes) (x : P) :
    ∀ t, (collisionRun axes x).posAt t = if t ≤ 2 then ![-x, 0] else ![x, 0] := by
  have h3 : ∀ n, (collisionRun axes x).state (n + 3) = (collisionRun axes x).state 3 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show ((collisionRun axes x).state (n + 3)).run _ _ _ ((collisionRun axes x).ev (n + 3)) = _
      rw [ih]; rfl
  have p3 : (collisionRun axes x).posAt 3 = ![x, 0] := by
    funext i
    fin_cases i
    · show (((collisionRun axes x).state 3).conf 0).1.1 = x
      simp [PlaneEvents.ERun.state, PlaneEvents.EState.run, collisionRun]
      exact collisionRun_move axes x _ rfl _
    · show (((collisionRun axes x).state 3).conf 1).1.1 = (0 : P)
      simp [PlaneEvents.ERun.state, PlaneEvents.EState.run, collisionRun]; rfl
  have p012 : ∀ t ≤ 2, (collisionRun axes x).posAt t = ![-x, 0] := by
    intro t ht
    funext i
    show (((collisionRun axes x).state t).conf i).1.1 = _
    interval_cases t <;> fin_cases i <;>
      (simp [PlaneEvents.ERun.state, PlaneEvents.EState.run, collisionRun]; rfl)
  intro t
  split_ifs with ht
  · exact p012 t ht
  · obtain ⟨n, rfl⟩ : ∃ n, t = n + 3 := ⟨t - 3, by omega⟩
    rw [← p3]
    funext i
    show (((collisionRun axes x).state (n + 3)).conf i).1.1 = _
    rw [h3]; rfl

theorem collisionRun_spec (axes : PlaneAxes) {x : P} (hx : x ≠ 0) :
    let r := collisionRun axes x
    (∀ t, Function.Injective (r.posAt t)) ∧
      patternFormationHolds .terminating r.posAt (strongSnapshot ![x, 0]) ∧
      r.UniformLightAt 3 ∧ ¬ r.SweepFree ∧
      (∀ ok F, ¬ r.BoseGoal ok F) ∧ (∀ C F, ¬ r.BoseGoalHalt C F) := by
  intro r
  have hpos := collisionRun_pos axes x
  have hnx : -x ≠ x := by
    intro h
    apply hx
    have : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel x
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have hinj : ∀ t, Function.Injective (r.posAt t) := by
    intro t i j hij
    rw [hpos t] at hij
    split_ifs at hij <;> fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hnsf : ¬ r.SweepFree := by
    intro h
    apply (h 2 0 1 (by decide)).2
    rw [hpos 2, hpos 3]
    simp only [show (2 : ℕ) ≤ 2 from le_rfl, show ¬ (3 : ℕ) ≤ 2 by omega, ite_true, ite_false]
    simpa [midpoint_neg_self] using midpoint_mem_segment (𝕜 := ℝ) (-x) x
  refine ⟨hinj, ⟨3, fun i t ht => ?_, ⟨id, ⟨1, one_pos, fun _ _ => by simp⟩, ?_⟩⟩,
    fun i j => planeLight_one_eq _ _ _, hnsf, fun ok F h => hnsf h.choose_spec.1,
    fun C F h => hnsf h.1⟩
  · rw [hpos t, hpos 3]
    simp [show ¬ t ≤ 2 by omega]
  · rw [hpos 3]
    simp

end

end MobilityMatters.Assemble.Plane

/-! ## The readings and the model (reading R-Q, routed by the 2b patch)

`Parts.boseEvents` is `Parts.haltEvents` with the goal conjunct replaced by the source's goal: the
pattern is read from the instance, and the frames of a fresh snapshot range over the frames the
variant admits (`Parts.boseOk`).  The routed variants are fault-free, so the crash witness is empty
and the goal reads every robot.  `composeBoseT` is `composeHaltT` with these event readings (the
admission, with `HaltStays`, and the round readings are those of `Parts.haltReadings`). -/

namespace MobilityMatters.Assemble.Plane.Compose

open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- The adversary's choices a fresh snapshot may use: those the frames meaning admits. -/
def Parts.boseOk (X : Parts) (axes : PlaneAxes) {k : ℕ} (alg : PlaneAlgo axes k) :
    (PlaneAlgo.system axes alg).Adv → Prop :=
  fun a => X.framesOkRun axes alg (fun _ => a)

/-- The **event branch of the Bose goal** (R-Q). -/
def Parts.boseEvents (X : Parts) (axes : PlaneAxes) : EventReadings axes where
  meets k prog w :=
    ∃ h : w.1 = k, ∃ r : PlaneEventRun axes (prog.at w.2.pattern), ∃ d : PlaneEventCrash r,
      X.eventAdmitted axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r d ∧
      r.BoseGoal (X.boseOk axes _) w.2.pattern
  solves k prog w :=
    ∀ h : w.1 = k, ∀ r : PlaneEventRun axes (prog.at w.2.pattern), ∀ d : PlaneEventCrash r,
      X.eventAdmitted axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r d →
      r.BoseGoal (X.boseOk axes _) w.2.pattern
  timeBound k prog w m :=
    ∀ h : w.1 = k, ∀ r : PlaneEventRun axes (prog.at w.2.pattern), ∀ d : PlaneEventCrash r,
      X.eventAdmitted axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r d →
      ∀ T, r.EpochsOn d.crashedᶜ m 0 T → r.BoseGoalFrom (X.boseOk axes _) w.2.pattern T

/-- The **readings of the Bose goal**: the halt-aware readings with the Bose event branch. -/
def Parts.boseReadings (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal) : Readings axes :=
  { X.haltReadings axes goal with ev := X.boseEvents axes }

/-- The **composed model of the Bose goal, with the team in the instance**. -/
noncomputable def composeBoseT (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts)
    (h : X.memory.access = axes.memory.access) : Model :=
  modelOfHaltT axes goal (X.boseReadings axes goal) (X.haltAdmitsIdle axes goal h)

theorem composeBoseT_assumptions (axes : PlaneAxes) (goal : PlaneGoal) (X : Parts)
    (h : X.memory.access = axes.memory.access) :
    (composeBoseT axes goal X h).assumptions = axesToAssumptions axes goal := rfl

/-- **Positive witness.**  In an event variant, the idle program (with or without the halt command)
solves the Bose model on every world whose start is at distinct points similar to the pattern:
every admitted run is collision free and final, with one colour, from the start. -/
theorem idle_solves_bose (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal) (b : Bool) {k : ℕ}
    (hev : (X.boseReadings axes goal).events)
    (hadm : (X.boseReadings axes goal).admissible k
      (PlaneProgram.ofAlgo (idleAlgoWithHalt axes k b)))
    (w : (modelOfHalt axes goal (X.boseReadings axes goal)).World) (hw : w.1.1 = k)
    (hinj : Function.Injective w.1.2.start)
    (hsim : Specs.SimilarTo w.1.2.start w.1.2.pattern) :
    (modelOfHalt axes goal (X.boseReadings axes goal)).Solves
      ⟨k, PlaneProgram.ofAlgo (idleAlgoWithHalt axes k b), hadm⟩ w := by
  obtain ⟨⟨k', inst⟩, w2⟩ := w
  change k' = k at hw
  subst hw
  show _ ∧ _
  refine ⟨rfl, ?_⟩
  simp only [hev, ↓reduceIte]
  intro h r d hadmit
  obtain ⟨hc0, -⟩ := MobilityMatters.Assemble.Plane.Compose.Parts.eventAdmitted.core hadmit
  have hp0 : r.posAt 0 = inst.start := funext fun i => by
    change (r.c₀ i).1.1 = _
    rw [hc0]
    rfl
  refine r.boseGoal_of_stay (fun a cf j st => idlePlaneAlgo_stay axes k' a cf j st)
    (fun x y => planeLight_one_eq axes.memory.access x y) _ ?_ ?_
  · rw [hp0]; exact hinj
  · rw [hp0]; exact hsim

/-- **R-Q does not imply R-H (NEG-halt).**  The never-halting idle program solves the Bose model
(R-Q, hence the old positional goal `terminating` in every admitted run), while no event run of it
meets the R-H goal on a team with a robot. -/
theorem boseQ_not_imp_boseH (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal) {k : ℕ}
    (hk : 0 < k) (hev : (X.boseReadings axes goal).events)
    (hadm : (X.boseReadings axes goal).admissible k
      (PlaneProgram.ofAlgo (idleAlgoWithHalt axes k false)))
    (w : (modelOfHalt axes goal (X.boseReadings axes goal)).World) (hw : w.1.1 = k)
    (hinj : Function.Injective w.1.2.start)
    (hsim : Specs.SimilarTo w.1.2.start w.1.2.pattern) :
    (modelOfHalt axes goal (X.boseReadings axes goal)).Solves
      ⟨k, PlaneProgram.ofAlgo (idleAlgoWithHalt axes k false), hadm⟩ w ∧
    ∀ (r : PlaneEventRun axes (idleAlgoWithHalt axes k false)) (F : Multiset P),
      ¬ r.BoseGoalHalt Set.univ F :=
  ⟨idle_solves_bose X axes goal false hev hadm w hw hinj hsim,
    fun r F => idle_nohalt_not_boseGoalHalt hk r (Set.mem_univ _) F⟩

/-- The idle program, with or without the halt command, is admitted by the Bose readings. -/
theorem Parts.boseAdmissible_idle (X : Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (h : X.memory.access = axes.memory.access) (b : Bool) {k : ℕ} (hk : TeamOk goal.team k) :
    (X.boseReadings axes goal).admissible k (PlaneProgram.ofAlgo (idleAlgoWithHalt axes k b)) :=
  X.haltAdmissible_idle axes goal h b hk

end

end MobilityMatters.Assemble.Plane.Compose
