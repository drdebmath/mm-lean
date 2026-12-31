module

public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Survey.Separation.Goal

@[expose] public section

/-!
# The coloured plane assembler: the family `separation`

Hub task #833 (scope granted by the coordinator's ruling of 8 Dec 2026 on the #833 contract).
The engine's plane assembler (`Assemble/Plane/Compose.lean`) reads worlds `PlaneWorld` (a start
and a pattern) and programs that choose their own lights; it cannot carry the **fixed input
colour** of each robot that the family `separation` needs: a colour "visible by the other robots,
but not by itself" ([Flocchini2025Separation] abstract p.183; [Pyati2026Separation] p.3).  This
leaf assembles such models from the existing layers, defining no engine of its own:

* **world** (`ColouredWorld`, `ColouredWorld.WellFormed`): `n` robots, the colour order `Fin m`,
  the colouring `col : Fin n → Fin m` (input, chosen by the adversary), the start; the start is
  injective ([Pyati2026Separation] p.3: "initially located at distinct positions") and every
  present colour is on at least two robots (p.3: "Each color in C is assigned to at least two
  robots"; [Flocchini2025Separation] p.184).  `0 < n` (p.3: "a set of n ... robots
  R = {r1, r2, ..., rn}"): the empty swarm is NOT FORMALISED (nothing to separate; it is also
  where the engine's algorithm record would need a colour of an empty palette);
* **system** (`colouredSystem`): the plane's light system with the FCOM access `.others` and
  `m` colours, the light of a robot being its colour: the *Look* is `planeLightSystem`'s
  (transparent) or the opaque `sightLook` with the body's sight (`Plane.SeesOpaque` for points),
  the *Move* is `planeMove` with the movement of the axes (rigid or non-rigid `δ`: a parameter,
  condition (1) of the ruling);  the robot does not read its own colour
  (`colouredSystem_fcom`, hence `colouredSystem_unconscious`, `Survey.Separation.Unconscious`);
* **algorithm** (`ColouredProgram`): one deterministic program for every `n` and every palette
  size `m` -- it knows the colour order `Fin m` and not `n` -- from the coloured view
  (`ColouredView`: own position, positions in sight, positions and colours in sight, in local
  coordinates, the frame forgotten).  It writes **no light**: the engine's state of a robot is a
  register holding its colour, which the program never reads and which is written back as the
  light (`progAlg`), so the colours stay fixed;
* **runs** (`SepRun`, `Admitted`): executions of `Common.Execution` from `startConf`, the round
  scheduler of the axes (`roundOk`: SSYNC with fairness, FSYNC, sequential; ASYNC is not a round
  scheduler and is refused by the route of `colouredModel`), the frames of the axes at every
  round (`Plane.FramesOk`, under the unit of the axes), no faults (route);
* **goal** (`SepGoal`): `opaqueGoal` reads `Survey.Separation.GoalOpaque` (Definition 1 p.4),
  `asyncGoal` reads `GoalAsync`; `holdsFrom` is the stationary separated configuration from a
  round on;
* **measures** (`colouredModel`): `team = size = teamAt = n`; colours `0` (no light, the input
  colours are not the measure: audit #314 D2); time = the least number of **epochs** of the
  round schedule (`Assemble.Plane.EpochsBetween`) after which every admitted run is in a
  stationary separated configuration (`TimeBound`), as [Pyati2026Separation] p.4 counts it.
  Collision-freedom is NOT FORMALISED (audit #314).

| source | Lean | status |
|---|---|---|
| unconscious robots (Flocchini p.183, Pyati p.3) | `colouredSystem_unconscious` | PROVED |
| fixed colours, no light (Pyati p.3) | `progAlg`, `idle_step` | definition / PROVED for the idle program |
| sanity: the idle program never moves | `idle_conf`, `idle_pos`, `idleExec` | PROVED |
| collision-freedom (Pyati Thm 1 p.23) | -- | NOT FORMALISED |
| ASYNC event runs (#832) | -- | NOT STATED here (route refuses `.async`) |
-/

namespace MobilityMatters.Assemble.Plane.Separation

open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

structure ColouredWorld where
  n : ℕ
  m : ℕ
  col : Fin n → Fin m
  start : Config n

def ColouredWorld.WellFormed (w : ColouredWorld) : Prop :=
  0 < w.n ∧ Function.Injective w.start ∧ ∀ i, ∃ j, j ≠ i ∧ w.col j = w.col i

structure ColouredView (d : Multiplicity) (m : ℕ) where
  own : P
  seen : Multiplicity.View d P
  others : Multiplicity.View d (P × Fin m)

structure ColouredProgram (d : Multiplicity) where
  dest : (m : ℕ) → ColouredView d m → P

def colouredLook (op : PlaneOpacity) (n : ℕ) (d : Multiplicity) (vis : Visibility)
    (mv : Movement) (m : ℕ) (sight : Config n → Fin n → Fin n → Prop) :
    PlaneAdv n → (Fin n → P × Fin m) → Fin n → LightSnapshot d (Fin m) n :=
  match op with
  | .transparent => (planeLightSystem n d vis mv .others m).look
  | .opaque => sightLook n d vis .others m sight

theorem colouredLook_own (op : PlaneOpacity) (n : ℕ) (d : Multiplicity) (vis : Visibility)
    (mv : Movement) (m : ℕ) (sight : Config n → Fin n → Fin n → Prop) (adv : PlaneAdv n)
    (cfg : Fin n → P × Fin m) (i : Fin n) :
    (colouredLook op n d vis mv m sight adv cfg i).own = (adv.frames i).toLocal (cfg i).1 := by
  cases op <;> rfl

theorem colouredLook_fcom (op : PlaneOpacity) (n : ℕ) (d : Multiplicity) (vis : Visibility)
    (mv : Movement) (m : ℕ) (sight : Config n → Fin n → Fin n → Prop) (adv : PlaneAdv n)
    (c c' : Fin n → P × Fin m) (i : Fin n) (hpos : ∀ j, (c j).1 = (c' j).1)
    (hl : ∀ j, LightAccess.others.Visible i j → (c j).2 = (c' j).2) :
    colouredLook op n d vis mv m sight adv c i = colouredLook op n d vis mv m sight adv c' i := by
  cases op
  · exact planeSightSystem_fcom n d vis mv m sight adv c c' i hpos hl
  · exact planeLightSystem_fcom n d vis mv m adv c c' i hpos hl

def colouredSystem (axes : PlaneAxes) (n m : ℕ) : System (Fin n) where
  Pos := P
  Light := Fin m
  Snap := LightSnapshot axes.multiplicity.level (Fin m) n
  Act := P
  Adv := PlaneAdv n
  look := colouredLook axes.opacity n axes.multiplicity.level axes.visibility.visibility
    axes.movement.movement m (fun c i j => axes.sight c i j)
  move := fun adv cfg i x => planeMove axes.movement.movement adv cfg i x

theorem colouredSystem_fcom (axes : PlaneAxes) (n m : ℕ) :
    LightConstraint .others (colouredSystem axes n m) :=
  fun adv c c' i hpos hl => colouredLook_fcom _ _ _ _ _ _ _ adv c c' i hpos hl

theorem colouredSystem_unconscious (axes : PlaneAxes) (n m : ℕ) :
    Survey.Separation.Unconscious (sys := colouredSystem axes n m) :=
  Survey.Separation.unconscious_of_fcom (colouredSystem_fcom axes n m)

def ColouredView.ofSnapshot {d : Multiplicity} {m n : ℕ} (s : LightSnapshot d (Fin m) n) :
    ColouredView d m :=
  ⟨s.own, s.seen, s.othersLights⟩

def progAlg (axes : PlaneAxes) (π : ColouredProgram axes.multiplicity.level) (n m : ℕ)
    (j0 : Fin m) : Algorithm (colouredSystem axes n m) (Fin m) where
  init := j0
  initLight := j0
  compute s snap := (s, s, π.dest m (ColouredView.ofSnapshot snap))

abbrev SepRun (axes : PlaneAxes) (π : ColouredProgram axes.multiplicity.level)
    (w : ColouredWorld) (j0 : Fin w.m) :=
  Execution (colouredSystem axes w.n w.m) (progAlg axes π w.n w.m j0)

def startConf (axes : PlaneAxes) (w : ColouredWorld) :
    Configuration (colouredSystem axes w.n w.m) (Fin w.m) :=
  fun i => ((w.start i, w.col i), w.col i)

def SepRun.pos {axes : PlaneAxes} {π : ColouredProgram axes.multiplicity.level}
    {w : ColouredWorld} {j0 : Fin w.m} (e : SepRun axes π w j0) : ℕ → Config w.n :=
  fun t i => (e.conf t i).1.1

def roundOk (s : PlaneScheduler) {k : ℕ} (σ : RoundSchedule (Fin k)) : Prop :=
  match s with
  | .ssync => IsSSync σ
  | .fsync => IsFSync σ
  | .sequential => IsSequential σ
  | .async => False
  | .kAsync _ => False

def framesValue : PlaneFrames → AxisValue Common.Plane.Similarity
  | .none => Common.Plane.noAgreement
  | .chirality => Common.Plane.chirality
  | .oneAxis => Common.Plane.oneAxis
  | .compass => Common.Plane.compass

def Admitted (axes : PlaneAxes) {π : ColouredProgram axes.multiplicity.level}
    (w : ColouredWorld) {j0 : Fin w.m} (e : SepRun axes π w j0) : Prop :=
  e.conf 0 = startConf axes w ∧ roundOk axes.scheduler e.sched ∧
    axes.unit.withUnit (∀ t, FramesOk (framesValue axes.frames) (e.adv t))
      (fun t i => ((e.adv t).frames i).scale)

structure SepGoal where
  holds : ∀ {n m : ℕ}, (Fin n → Fin m) → (ℕ → Config n) → Prop
  holdsFrom : ∀ {n m : ℕ}, (Fin n → Fin m) → (ℕ → Config n) → ℕ → Prop

def opaqueGoal : SepGoal where
  holds col c := Survey.Separation.GoalOpaque col c
  holdsFrom col c T := (∀ t ≥ T, c t = c T) ∧ Survey.Separation.SemicirclesAt col (c T)

def asyncGoal : SepGoal where
  holds col c := Survey.Separation.GoalAsync col c
  holdsFrom col c T := ∃ a : Fin 2 → ℝ, a ≠ 0 ∧ (∀ t ≥ T, c t = c T) ∧
    Survey.Separation.SeparatedAt col (Survey.Separation.ParallelLines a) (c T)

def TimeBound (axes : PlaneAxes) (G : SepGoal) (π : ColouredProgram axes.multiplicity.level)
    (w : ColouredWorld) (j0 : Fin w.m) (b : ℕ) : Prop :=
  ∀ e : SepRun axes π w j0, Admitted axes w e →
    ∀ T, EpochsBetween e.sched b 0 T → G.holdsFrom w.col e.pos T

abbrev SepWorld := { w : ColouredWorld // w.WellFormed }

def SepWorld.junk (w : SepWorld) : Fin w.1.m := w.1.col ⟨0, w.2.1⟩

def colouredModel (axes : PlaneAxes) (G : SepGoal)
    (_route : axes.memory = .fcom ∧ axes.faults = .none ∧ axes.scheduler ≠ .async := by decide) :
    Model where
  assumptions := modelAssumptions axes
  World := SepWorld
  Algo := ColouredProgram axes.multiplicity.level
  goal π w := ∃ e : SepRun axes π w.1 w.junk, Admitted axes w.1 e ∧ G.holds w.1.col e.pos
  Solves π w := ∀ e : SepRun axes π w.1 w.junk, Admitted axes w.1 e → G.holds w.1.col e.pos
  team w := w.1.n
  size w := w.1.n
  edges _ := 0
  degree _ := 0
  agents _ := 0
  colours _ := 0
  bits _ _ := 0
  time π w := by
    classical
    exact if h : ∃ b, TimeBound axes G π w.1 w.junk b then Nat.find h else 0
  timeBounded π w := ∃ b, TimeBound axes G π w.1 w.junk b
  teamAt _ w := w.1.n

/-! ## The idle program -/

def idleProgram (d : Multiplicity) : ColouredProgram d := ⟨fun _ v => v.own⟩

theorem stopPoint_self_sep (p : P) (τ δ : ℝ) : stopPoint p p τ δ = p := by
  unfold stopPoint
  split_ifs <;> simp

theorem planeMove_toLocal_self {L : Type} {n : ℕ} (mv : Movement) (adv : PlaneAdv n)
    (cfg : Fin n → P × L) (i : Fin n) :
    planeMove mv adv cfg i ((adv.frames i).toLocal (cfg i).1) = (cfg i).1 := by
  cases mv <;> simp [planeMove, Frame.toGlobal_toLocal, stopPoint_self_sep]

theorem idle_move (axes : PlaneAxes) (n m : ℕ) (j0 : Fin m)
    (adv : (colouredSystem axes n m).Adv)
    (cfg : Fin n → (colouredSystem axes n m).Pos × (colouredSystem axes n m).Light)
    (s : Fin m) (i : Fin n) :
    (colouredSystem axes n m).move adv cfg i
      ((progAlg axes (idleProgram _) n m j0).compute s
        ((colouredSystem axes n m).look adv cfg i)).2.2 = (cfg i).1 :=
  (congrArg (planeMove axes.movement.movement adv cfg i)
    (colouredLook_own axes.opacity n axes.multiplicity.level axes.visibility.visibility
      axes.movement.movement m (fun c i j => axes.sight c i j) adv cfg i)).trans
    (planeMove_toLocal_self axes.movement.movement adv cfg i)

theorem idle_step (axes : PlaneAxes) (w : ColouredWorld) (j0 : Fin w.m)
    (σ : Set (Fin w.n)) (adv : (colouredSystem axes w.n w.m).Adv) :
    step (colouredSystem axes w.n w.m) (progAlg axes (idleProgram _) w.n w.m j0) σ adv
      (startConf axes w) = startConf axes w := by
  funext i
  by_cases hi : i ∈ σ
  · refine Prod.ext (Prod.ext ?_ ?_) ?_
    · rw [step_active_position _ _ _ _ _ hi]
      exact idle_move axes w.n w.m j0 adv _ _ i
    · rw [step_active_light _ _ _ _ _ hi]; rfl
    · rw [step_active _ _ _ _ _ hi]; rfl
  · exact step_inactive _ _ _ _ _ hi

theorem idle_conf (axes : PlaneAxes) (w : ColouredWorld) (j0 : Fin w.m)
    (e : SepRun axes (idleProgram _) w j0) (h0 : e.conf 0 = startConf axes w) :
    ∀ t, e.conf t = startConf axes w
  | 0 => h0
  | t + 1 => by rw [e.step_eq t, idle_conf axes w j0 e h0 t, idle_step]

theorem idle_pos (axes : PlaneAxes) (w : ColouredWorld) (j0 : Fin w.m)
    (e : SepRun axes (idleProgram _) w j0) (h0 : e.conf 0 = startConf axes w) :
    e.pos = fun _ => w.start := by
  funext t i
  show (e.conf t i).1.1 = w.start i
  rw [idle_conf axes w j0 e h0 t]
  rfl

def idleExec (axes : PlaneAxes) (w : ColouredWorld) (j0 : Fin w.m)
    (σ : RoundSchedule (Fin w.n)) (adv : ℕ → PlaneAdv w.n) :
    SepRun axes (idleProgram _) w j0 where
  conf _ := startConf axes w
  sched := σ
  adv := adv
  step_eq t := (idle_step axes w j0 (σ t) (adv t)).symm

end

end MobilityMatters.Assemble.Plane.Separation
