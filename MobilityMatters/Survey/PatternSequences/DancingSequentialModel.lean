module

public import MobilityMatters.Assemble.Plane.ComposeAdmissible
public import MobilityMatters.Survey.PatternSequences.Goal
public import MobilityMatters.Formalization.Claims.PatternSequences.DancingSequential
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Sequential
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Strong
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal

@[expose] public section

/-!
# `pattern-sequences/dancing-sequential`: the model, and Theorem 2 of [Feletti2026Dancing] as a statement

Hub task #6843, first delivery (contract in three notes on the task, approved 24 Dec 2026).  This
file binds the model of the variant, checks it, and states the source theorem.  It does **not**
prove Theorem 2, and it does not decide the generated row.

**Source.**  [Feletti2026Dancing] Theorem 2, p. 16: "The Universal Dancing problem
DU = ((R2)^n, (R2 x {off})^n, phi) where phi only requires that any feasible choreography has
length/period q <= C(n+k-7, k-4) for k >= 4, can be solved under LUMI SEQ by a swarm of n robots
with k colors, even assuming non-rigid movements."  Section 3.1 (p. 12) takes `n ≥ 3`.  The
choreography is part of the input of the algorithm.  The `k` colours include *off*.

**Model** (`model_dancing_sequential`).
* Fair sequential scheduler, points, unlimited visibility, transparent, strong multiplicity
  detection, no faults, anonymous, deterministic.  No common frame: a robot may get another frame
  and unit at each activation (p. 5).  The light is the only memory.
* Non-rigid moves with least distance `1`.  This loses nothing: the unit of each frame varies, the
  start is arbitrary (rescale the plane), and a program cannot read the distance.
* **Choreographies** (`Choreography`, pp. 6-7): `q` multisets of `n` points, performed once or
  repeated for ever.  Consecutive patterns are not similar, where a similarity may reflect; a
  periodic one also satisfies this from the last pattern to the first, and is primitive.  After
  a finite choreography the robots stay still (`Performs`).
* **Start** (`DanceInstance`): any positions, coincident robots allowed, all lights *off* (p. 6).
* **Programs** (`DanceProgram`): one program for all teams, which reads the choreography as data, so
  a solver for one `n` alone cannot prove a row.
* **World**: every `n ≥ 1` and every length `q`.  The bound of Theorem 2 is in its class `Class2`,
  not in the world.
* The engine file `Assemble/Plane/Sequence.lean` has set patterns, distinct starts, periodic series
  only and direct similarities, so this file has its own instance and program types over the
  same `PlaneAlgo`, `PlaneRun` and `Parts.readings`.

**Measures.**  `team`, `teamAt` and `size` are `n`, the number of robots (not of occupied points,
because starts may coincide).  `colours` is the size of the palette, *off* included.  `bits` is `0`
because there is no memory but the light.  `agents` is the usual value `0` where the team comes from
the instance; the row does not bound it.  `time` is the least number of epochs that suffices, in
every admitted run, to form the patterns once in order (`TimeBd`).

**The generated row cannot carry Theorem 2.**  The survey's bound on the length is not in it, and
over this model it says that one program with one fixed palette performs choreographies of every
length (`row_iff`).  It is expected to be false, by the argument of Theorem 1 (p. 8); this is not
proved yet.  `Theorem2` is the restated theorem, and the row must not be booked from it.

**A gap in the written proof** (not an error in Theorem 2).  Section 3.4.2 (p. 15) and Lemma 7
(p. 22) recover the centre of the target circle as the centre of the smallest enclosing circle of the
current configuration.  This can fail while the leader `L1` is away from the last vertex: for
`n = 4` and vertices at 0, 10, 120 and 240 degrees of the unit circle that centre is off by 0.42 or
0.50.  The planned proof fixes the copy of the pattern by two leaders that stay and the side of the
third, so it will prove Theorem 2 by a variant of the paper's algorithm.

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| row `obligation_Feletti2026Dancing_dancing_sequential_0` | `row_iff` | STATED ONLY (proved: the row is equivalent to one program for all lengths; expected false, not proved) |
| Theorem 2, p. 16 | `Theorem2` | STATED ONLY |
| Theorem 1, p. 8 (no palette performs all choreographies) | none | NOT STATED |
| epochs per phase, Lemmas 8-11, p. 23 | none | NOT STATED |
| the model of the variant | `model_dancing_sequential` | DEFINED |
| the model has the survey's assumptions | `model_dancing_sequential_assumptions` | PROVED |
| every program has an admitted run on every instance | `rrRun_admitted` | PROVED |
| a solved instance has a run that meets the goal | `meets_of_solves` | PROVED |
| instances of the class of Theorem 2 for `k = 4` | `one_class` | PROVED |
| the idle program solves an instance whose one pattern is its start | `idle_solves` | PROVED (no part of Theorem 2) |
| the idle program fails for three robots on one point and a pattern with two different points | `idle_fails` | PROVED |
-/

namespace MobilityMatters.Survey.PatternSequences.DancingSequentialModel

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Formalization
open MobilityMatters.Plane MobilityMatters.Specs
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.Assumptions

noncomputable section

/-- The axes of the variant: the survey's assumptions, non-rigid moves and no common frame. -/
def axes : PlaneAxes where
  body := .point
  scheduler := .sequential
  memory := .lights
  frames := .none
  movement := .nonRigid 1
  multiplicity := .strong
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0

/-- The goal record of the family: the patterns are formed; time is counted in epochs by `TimeBd`. -/
def goalRecord : PlaneGoal where
  family := .patternFormation
  reading := .goal
  measure := .rounds
  team := .any

/-- The readings of the axes, one part per assumption. -/
def parts : Compose.Parts where
  body := Model.Body.Point.meaning
  scheduler := Model.Scheduler.Sequential.meaning
  memory := Model.Memory.Lights.meaning
  frames := Model.Frames.None.meaning
  movement := Model.Movement.NonRigid.meaning 1
  multiplicity := Model.Multiplicity.Strong.meaning
  visibility := Model.Visibility.Unlimited.meaning
  opacity := Model.Opacity.Transparent.meaning
  faults := Model.Faults.None.meaning
  algorithm := Model.Algorithm.Deterministic.meaning
  ids := Model.Ids.Anonymous.meaning
  goal := Family.PatternFormation.Goal.meaning goalRecord

/-- `Π' ∈ P(Π)` (p. 6): equal up to a similarity, reflections included. -/
def SamePattern (F G : Multiset P) : Prop := ∃ σ, IsSimilarity σ ∧ G = F.map σ

/-- A **choreography** `(Π_0, …, Π_{q-1})^x`, `x ∈ {1, ∞}` (pp. 6-7), of patterns of `n` vertices. -/
structure Choreography (n q : ℕ) where
  /-- the patterns, as multisets of vertices -/
  pattern : Fin q → Multiset P
  /-- `x = ∞` -/
  periodic : Bool
  length : 0 < q
  card : ∀ i, (pattern i).card = n
  consecutive : ∀ i j : Fin q, j.1 = i.1 + 1 → ¬ SamePattern (pattern i) (pattern j)
  wrap : periodic = true → ¬ SamePattern (pattern ⟨q - 1, by omega⟩) (pattern ⟨0, length⟩)
  primitive : periodic = true → ∀ h, (h0 : 0 < h) → (hq : h < q) → h ∣ q →
    ∃ i : Fin q, pattern i ≠ pattern ⟨i.1 % h, (Nat.mod_lt _ h0).trans hq⟩

/-- An instance: at least one robot, **any** start (coincident robots allowed), a choreography. -/
structure DanceInstance (n q : ℕ) where
  robots : 0 < n
  start : Config n
  dance : Choreography n q

/-- The instances, over all numbers of robots `n` and all lengths `q`. -/
abbrev DanceWorld := Σ n q : ℕ, DanceInstance n q

/-- What a program is given: the length, the patterns, and whether to repeat. -/
abbrev DanceData := Σ q : ℕ, (Fin q → Multiset P) × Bool

/-- The data of an instance that its program is given. -/
def data (w : DanceWorld) : DanceData := ⟨w.2.1, w.2.2.dance.pattern, w.2.2.dance.periodic⟩

/-- The swarm **performs** the choreography along the run `c` of positions (pp. 6-7). -/
def Performs {n q : ℕ} (S : Choreography n q) (c : ℕ → Config n) : Prop :=
  if S.periodic then Goal S.length c S.pattern
  else ∃ τ : Fin q → ℕ, StrictMono τ ∧ (∀ i, SimilarTo (c (τ i)) (S.pattern i)) ∧
    ∀ t, τ ⟨q - 1, Nat.sub_lt S.length Nat.one_pos⟩ ≤ t →
      c t = c (τ ⟨q - 1, Nat.sub_lt S.length Nat.one_pos⟩)

/-- A **program**: one palette, one initial colour, one *Compute*, for every team and choreography. -/
structure DanceProgram where
  /-- the number of colours, *off* included -/
  c : ℕ
  /-- the initial state; there is no memory but the light -/
  init : planeState axes.memory
  /-- the initial colour *off* -/
  off : Fin c
  /-- the *Compute* step, on the choreography and the view -/
  compute : DanceData → planeView axes.multiplicity.level axes.memory.access c 0 →
    planeState axes.memory × Fin c × P

/-- The program with the choreography given, run by `k` robots. -/
def DanceProgram.at (u : DanceProgram) (D : DanceData) (k : ℕ) : PlaneAlgo axes k where
  c := u.c
  init := u.init
  initLight := u.off
  compute := fun v => u.compute D (reindexPlaneView v)

/-- The admitted programs: for every choreography and team, *Compute* respects the memory and is
deterministic. -/
abbrev Program := { u : DanceProgram // ∀ D k,
  LightConstraint parts.memory.access (PlaneAlgo.system axes (u.at D k)) ∧
    parts.algorithm.holds (u.at D k) }

/-- The start of the instance, for the engine. -/
def planeInst (w : DanceWorld) : PlaneInstance w.1 := ⟨w.2.2.start, 0⟩

/-- An admitted run of the program on the instance. -/
def Adm (u : DanceProgram) (w : DanceWorld) (e : PlaneRun axes (u.at (data w) w.1)) : Prop :=
  e.conf 0 = PlaneInstance.initialConf axes (u.at (data w) w.1) rfl (planeInst w) ∧
  (parts.readings axes goalRecord).sched w.1 _ e ∧
  (parts.readings axes goalRecord).frames w.1 _ e ∧
  (parts.readings axes goalRecord).faults w.1 _ e

/-- Every admitted run of the program on the instance performs the choreography. -/
def Solves (u : DanceProgram) (w : DanceWorld) : Prop :=
  ∀ e : PlaneRun axes (u.at (data w) w.1), Adm u w e →
    Performs w.2.2.dance (fun t i => (e.conf t i).1.1)

/-- Some admitted run of the program on the instance performs the choreography. -/
def Meets (u : DanceProgram) (w : DanceWorld) : Prop :=
  ∃ e : PlaneRun axes (u.at (data w) w.1), Adm u w e ∧
    Performs w.2.2.dance (fun t i => (e.conf t i).1.1)

/-- `B` epochs suffice, in every admitted run, to form `Π_0, …, Π_{q-1}` once in order. -/
def TimeBd (u : DanceProgram) (w : DanceWorld) (B : ℕ) : Prop :=
  ∀ e : PlaneRun axes (u.at (data w) w.1), Adm u w e → ∀ T, EpochsBetween e.sched B 0 T →
    FormedBy (fun t i => (e.conf t i).1.1) w.2.2.dance.pattern SimilarTo T

/-- The model of the variant `pattern-sequences/dancing-sequential`. -/
def model_dancing_sequential : Formalization.Model where
  assumptions := axesToAssumptions axes goalRecord
  World := DanceWorld
  Algo := Program
  goal u w := Meets u.1 w
  Solves u w := Solves u.1 w
  team w := w.1
  size w := w.1
  edges _ := 0
  degree _ := 0
  agents _ := 0
  teamAt _ w := w.1
  colours u := parts.memory.colours u.1.c
  bits _ _ := 0
  time u w := leastBound (TimeBd u.1 w)
  timeBounded u w := ∃ B, TimeBd u.1 w B

/-- The model has the assumptions that the survey records. -/
theorem model_dancing_sequential_assumptions : model_dancing_sequential.assumptions = Claims.pattern_sequences.assumptions_dancing_sequential := by
  decide

/-- The class of Theorem 2 for `k` colours. -/
def Class2 (k : ℕ) (w : DanceWorld) : Prop :=
  3 ≤ w.1 ∧ w.2.1 ≤ Nat.choose (w.1 + k - 7) (k - 4)

/-- **[Feletti2026Dancing] Theorem 2** (p. 16), as a statement; not proved here.  For every `k ≥ 4`
one program with `k` colours performs every choreography of length at most `C(n+k-7, k-4)`, for every
`n ≥ 3`, every start and every admitted run. -/
def Theorem2 : Prop := ∀ k, 4 ≤ k →
  ClaimOn model_dancing_sequential (Class2 k) .finite (.atMost fun _ => k) .finite .finite

/-- What the generated row says: one palette for every length. -/
theorem row_iff :
    Claims.pattern_sequences.obligation_Feletti2026Dancing_dancing_sequential_0
      model_dancing_sequential model_dancing_sequential_assumptions ↔
    ∃ u : Program, ∀ w, Solves u.1 w := by
  constructor
  · rintro ⟨u, -, -, -, -, -, h⟩
    exact ⟨u, fun w => h w trivial⟩
  · rintro ⟨u, h⟩
    refine ⟨u, trivial, trivial, trivial, trivial, ⟨⟨1, 1, ⟨Nat.one_pos, fun _ => 0, ?_⟩⟩, trivial⟩,
      fun w _ => h w⟩
    exact ⟨fun _ => {0}, false, Nat.one_pos, fun _ => rfl, fun i j h => by omega,
      fun h => by simp at h, fun h => by simp at h⟩

/-! ## Every program has an admitted run -/

/-- Round robin, global frame, full moves. -/
def rrRun {n : ℕ} (hn : 0 < n) (alg : PlaneAlgo axes n)
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)) :
    PlaneRun axes alg where
  conf t := Nat.rec c₀ (fun s c => step (PlaneAlgo.system axes alg)
    (PlaneAlgo.algorithm axes alg) {⟨s % n, Nat.mod_lt _ hn⟩}
    (⟨fun _ => compassFrame, fun _ => 1⟩ : PlaneAdv n) c) t
  sched t := {⟨t % n, Nat.mod_lt _ hn⟩}
  adv _ := (⟨fun _ => compassFrame, fun _ => 1⟩ : PlaneAdv n)

/-- The round robin run is admitted, for every program and every instance. -/
theorem rrRun_admitted (u : DanceProgram) (w : DanceWorld) :
    Adm u w (rrRun w.2.2.robots (u.at (data w) w.1)
      (PlaneInstance.initialConf axes (u.at (data w) w.1) rfl (planeInst w))) := by
  have hn := w.2.2.robots
  refine ⟨rfl, ⟨fun t => ⟨_, rfl⟩, fun a t => ⟨w.1 * t + a.1, ?_, ?_⟩⟩, ?_, fun _ _ => rfl⟩
  · nlinarith
  · show a ∈ ({⟨(w.1 * t + a.1) % w.1, _⟩} : Set (Fin w.1))
    rw [Set.mem_singleton_iff]
    ext
    simp [Nat.mod_eq_of_lt a.2]
  · refine Parts.frames_of_one parts ?_ (fun _ _ => rfl)
    intro t i
    exact Subgroup.mem_top _

/-- A solved instance has an admitted run that performs the choreography. -/
theorem meets_of_solves (u : DanceProgram) (w : DanceWorld) (h : Solves u w) : Meets u w :=
  ⟨_, rrRun_admitted u w, h _ (rrRun_admitted u w)⟩

/-! ## The idle program: it solves one instance of the class and fails on another -/

/-- The program with one colour whose robots never move. -/
def idleProg : DanceProgram where
  c := 1
  init := idleState axes.memory
  off := ⟨0, by decide⟩
  compute := fun _ v => idleCompute axes.memory axes.multiplicity.level v

/-- The idle program is an admitted program. -/
def idleU : Program := ⟨idleProg, fun _ k =>
  ⟨idlePlaneAlgo_lightConstraint axes k,
    parts.algorithm.holds_of_stateBlind _ (idlePlaneAlgo_stateBlind axes k)⟩⟩

/-- No robot of the idle program moves. -/
theorem idle_pos {k : ℕ} (e : PlaneRun axes (idlePlaneAlgo axes k)) (h : NoFaults e) (t : ℕ)
    (i : Fin k) : (e.conf t i).1.1 = (e.conf 0 i).1.1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [← ih]
      by_cases hi : i ∈ e.sched t
      · rw [h t i, step_active_position _ _ _ _ _ hi]
        exact congrArg Prod.fst
          (Prod.ext (idlePlaneAlgo_stay axes k (e.adv t)
            (fun j => (e.conf t j).1) i (e.conf t i).2) rfl :
            (_, (e.conf t i).1.2) = (e.conf t i).1)
      · rw [e.inactive_unchanged (h t i) hi]

/-- The choreography of the one pattern `F`, performed once. -/
def single {n : ℕ} (F : Multiset P) (h : F.card = n) : Choreography n 1 where
  pattern _ := F
  periodic := false
  length := Nat.one_pos
  card _ := h
  consecutive i j h := by omega
  wrap h := by simp at h
  primitive h := by simp at h

/-- `n` robots on the points of `s`, to form the one pattern `F`. -/
def one {n : ℕ} (hn : 0 < n) (s : Config n) (F : Multiset P) (h : F.card = n) : DanceWorld :=
  ⟨n, 1, hn, s, single F h⟩

/-- With `n ≥ 3` robots and one pattern, the instance is in the class of Theorem 2 for four colours. -/
theorem one_class {n : ℕ} (hn : 3 ≤ n) (s : Config n) (F : Multiset P) (h : F.card = n) :
    Class2 4 (one (by omega) s F h) := ⟨hn, by simp [one]⟩

/-- The idle program solves the instance whose pattern is its start. -/
theorem idle_solves {n : ℕ} (hn : 0 < n) (s : Config n) :
    Solves idleProg (one hn s (strongSnapshot s) (by simp [strongSnapshot])) := by
  intro e he
  have hp := fun t i => idle_pos e he.2.2.2 t i
  have h0 : ∀ t, (fun i => (e.conf t i).1.1) = s := fun t => funext fun i => by
    rw [hp t i, he.1]; rfl
  refine ⟨fun _ => 0, fun a b h => absurd h (by
    change Fin 1 at a b
    rw [Subsingleton.elim a b]
    exact lt_irrefl _), fun i => ?_, fun t _ => ?_⟩
  · show SimilarTo (fun i => (e.conf 0 i).1.1) _
    rw [h0 0]
    exact ⟨id, ⟨1, one_pos, by simp⟩, by simp [one, single]⟩
  · show (fun i => (e.conf t i).1.1) = fun i => (e.conf 0 i).1.1
    rw [h0, h0]

/-- The idle program fails for three robots on one point and a pattern with two different points. -/
theorem idle_fails (a b c : P) (hab : a ≠ b) :
    ¬ Solves idleProg (one (n := 3) (by norm_num) (fun _ => 0) {a, b, c} rfl) := by
  intro h
  have ha := rrRun_admitted idleProg (one (n := 3) (by norm_num) (fun _ => 0) {a, b, c} rfl)
  obtain ⟨τ, -, h1, -⟩ := h _ ha
  obtain ⟨σ, ⟨r, hr, hσ⟩, hm⟩ := h1 ⟨0, Nat.one_pos⟩
  have hz : ∀ x ∈ ({a, b, c} : Multiset P), σ x = 0 := by
    intro x hx
    have : σ x ∈ ({a, b, c} : Multiset P).map σ := Multiset.mem_map_of_mem _ hx
    erw [← hm] at this
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 this
    rw [← hi]
    exact (idle_pos _ ha.2.2.2 _ i).trans rfl
  have h2 := hσ a b
  rw [hz a (by simp), hz b (by simp), dist_self] at h2
  exact hab (dist_eq_zero.1 ((mul_eq_zero.1 h2.symm).resolve_left hr.ne'))


end

end MobilityMatters.Survey.PatternSequences.DancingSequentialModel
