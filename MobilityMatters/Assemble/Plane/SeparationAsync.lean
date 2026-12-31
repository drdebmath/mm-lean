module

public import MobilityMatters.Assemble.Plane.Separation
public import MobilityMatters.Assemble.PlaneEventModel

@[expose] public section

/-!
# The coloured plane assembler under ASYNC: the variant `async` of the family `separation`

Hub task #832 (coordinator ruling of 8 Dec 2026 on the #832 contract: a second leaf on top of
#833's `Assemble/Plane/Separation.lean`).  The round runs of `colouredModel` refuse `.async`;
this leaf reads the same coloured system (`colouredSystem`: fixed input colours shown to the
others, not to the robot itself; FCOM access; `planeMove` with the movement of the axes, rigid or
non-rigid `δ`) and the same programs (`ColouredProgram`, `progAlg`) in the **event runs** of
`Assemble/PlaneEventModel.lean` (`PlaneEvents.ERun`): *Look*, end of *Compute*, partial
progress along the segment to the target, end of *Move*, interleaved by the adversary, so that a
robot may be seen while moving and may act on an outdated snapshot ([Flocchini2025Separation]
p.185, ASYNC).  Defines no engine of its own.

* **paths** (`colouredPaths`): the segment from the position to the target; the *Compute* writes
  the computed light (`colouredPaths_plain`), which `progAlg` makes the robot's own fixed colour;
* **runs** (`SepERun`, `EAdmitted`): event runs from `startConf` (every robot waiting), **fair**
  (`ERun.Fair`: every robot completes infinitely many cycles), the frames of the axes at every
  event (`Plane.FramesOk`, under the unit of the axes); no faults (route);
* **route** (`colouredAsyncModel`'s `_route`, decided on the axes): memory FCOM, no faults,
  scheduler ASYNC, movement non-rigid (`movement ≠ .rigid`, i.e. `.nonRigid δ`:
  `route_nonRigid`) and frames one-axis;
* **non-rigid stop** (where `δ` is enforced): the stop point is fixed at the *Compute* event.
  `PlaneEvents.EState.run` sets the robot's phase to `.moving (sys.move a cf i out)`, with `a`
  the adversary's choice at the *Look*; for `colouredSystem` the *Move* is `Plane.planeMove`,
  which under `.nonRigid δ` is `Plane.stopPoint` at the fraction `a.travel i` of the segment to
  the computed destination: a point of the segment that is the destination or at least `δ` from
  the start (`colouredSystem_move_nonRigid`, from `Plane.stopPoint_nonRigid`).  The *arrive* event
  always lands at the target of `.moving` (`PlaneEvents.EState.pos_arrive`), that is at this
  stop point, not at the computed destination; *progress* events only show intermediate points
  of the segment.  So the moves are non-rigid with minimum `δ` with respect to the computed
  destination (not rigid in effect); the adversary picks the stop at the *Look*, which is the
  stop of [Flocchini2025Separation] p.185 read with the stop decided before the robot leaves;
* **goal**: a `SepGoal` of #833, read on the positions of the run (`SepERun.posAt`); the variant
  uses `asyncGoal` (`Survey.Separation.GoalAsync`: stationary from some time and the colour
  classes on distinct parallel lines);
* **measures** (`colouredAsyncModel`): as `colouredModel` (team = size = teamAt = n, colours 0,
  audit #314 D2), time = the least number of epochs (`ERun.EpochsBetween`, every robot looks and
  later completes a cycle) after which every admitted run is in a stationary separated
  configuration (`ETimeBound`); `time` is `0` when no bound exists, so it is read together with
  `timeBounded`.  The epoch bound `O(n(⌈h/δ⌉+⌈w/δ⌉))` of [Flocchini2025Separation] Thm 2 depends
  on the start, so the survey's "finite" is the row's reading;
* **non-vacuity**: every world of the model and every program have an admitted event run
  (`colouredAsyncModel_admitted`: the FSYNC round execution under global compass frames), so
  `Solves` is not vacuous (`colouredAsyncModel_goal_of_solves`).

**Collision-freedom** (part of [Flocchini2025Separation] Thm 2) is NOT FORMALISED: neither the
goal nor the admitted runs say anything about collisions, and the row's scope does not claim it.

| source | Lean | status |
|---|---|---|
| ASYNC event runs over the coloured system | `SepERun`, `EAdmitted`, `colouredAsyncModel` | definition |
| non-rigid moves with minimum `δ` (p.185) | `colouredSystem_move_nonRigid`, `route_nonRigid` | PROVED |
| the idle program never moves in any event run | `idleInv_run`, `idle_erun_inv`, `idle_erun_pos` | PROVED |
| a fair round execution gives a fair event run | `idleERun`, `idleERun_fair` | PROVED |
| a fair round execution from the start, with frames of the axes, gives an admitted event run | `roundRun_admitted`, `idleERun_admitted` | PROVED |
| every world and program have an admitted event run (`Solves` is not vacuous) | `exists_admitted`, `colouredAsyncModel_admitted`, `colouredAsyncModel_goal_of_solves` | PROVED |
| collision-freedom (Thm 2) | — | NOT FORMALISED |
-/

namespace MobilityMatters.Assemble.Plane.SeparationAsync

open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.PlaneEvents

noncomputable section

def colouredPaths (axes : PlaneAxes) (n m : ℕ) : Paths (colouredSystem axes n m) where
  on := fun (x y z : P) => z ∈ segment ℝ x y

theorem colouredPaths_plain (axes : PlaneAxes) (n m : ℕ) : (colouredPaths axes n m).Plain :=
  fun _ _ _ => rfl

abbrev SepERun (axes : PlaneAxes) (π : ColouredProgram axes.multiplicity.level)
    (w : ColouredWorld) (j0 : Fin w.m) :=
  ERun (colouredSystem axes w.n w.m) (progAlg axes π w.n w.m j0) (colouredPaths axes w.n w.m)

def SepERun.posAt {axes : PlaneAxes} {π : ColouredProgram axes.multiplicity.level}
    {w : ColouredWorld} {j0 : Fin w.m} (r : SepERun axes π w j0) : ℕ → Config w.n :=
  fun t i => r.pos t i

def EAdmitted (axes : PlaneAxes) {π : ColouredProgram axes.multiplicity.level}
    (w : ColouredWorld) {j0 : Fin w.m} (r : SepERun axes π w j0) : Prop :=
  r.c₀ = startConf axes w ∧ r.Fair ∧
    axes.unit.withUnit (∀ t, FramesOk (framesValue axes.frames) (r.adv t))
      (fun t i => ((r.adv t).frames i).scale)

def ETimeBound (axes : PlaneAxes) (G : SepGoal) (π : ColouredProgram axes.multiplicity.level)
    (w : ColouredWorld) (j0 : Fin w.m) (b : ℕ) : Prop :=
  ∀ r : SepERun axes π w j0, EAdmitted axes w r →
    ∀ T, r.EpochsBetween b 0 T → G.holdsFrom w.col r.posAt T

/-- The route's movement guard: a movement that is not rigid is `.nonRigid δ`. -/
theorem route_nonRigid {mv : PlaneMovement} (h : mv ≠ .rigid) : ∃ δ, mv = .nonRigid δ := by
  cases mv with
  | nonRigid δ => exact ⟨δ, rfl⟩
  | rigid => exact absurd rfl h

/-- **Where the non-rigid `δ` is enforced**: under `.nonRigid δ` the *Move* of the coloured
system (the target that the *Compute* event of an event run stores in `.moving`) lies on the
segment from the robot's position to its computed destination, and is the destination or at
least `δ` away from the position. -/
theorem colouredSystem_move_nonRigid (axes : PlaneAxes) (n m : ℕ) {δ : ℝ}
    (h : axes.movement = .nonRigid δ) (adv : PlaneAdv n) (cfg : Fin n → P × Fin m) (i : Fin n)
    (x : P) :
    NonRigidMove δ (cfg i).1 ((adv.frames i).toGlobal x)
      ((colouredSystem axes n m).move adv cfg i x) := by
  show NonRigidMove δ (cfg i).1 ((adv.frames i).toGlobal x)
    (planeMove axes.movement.movement adv cfg i x)
  rw [h]
  exact stopPoint_nonRigid _ _ _ _

def colouredAsyncModel (axes : PlaneAxes) (G : SepGoal)
    (_route : axes.memory = .fcom ∧ axes.faults = .none ∧ axes.scheduler = .async ∧
      axes.movement ≠ .rigid ∧ axes.frames = .oneAxis := by decide) :
    Model where
  assumptions := modelAssumptions axes
  World := SepWorld
  Algo := ColouredProgram axes.multiplicity.level
  goal π w := ∃ r : SepERun axes π w.1 w.junk, EAdmitted axes w.1 r ∧ G.holds w.1.col r.posAt
  Solves π w := ∀ r : SepERun axes π w.1 w.junk, EAdmitted axes w.1 r → G.holds w.1.col r.posAt
  team w := w.1.n
  size w := w.1.n
  edges _ := 0
  degree _ := 0
  agents _ := 0
  colours _ := 0
  bits _ _ := 0
  time π w := by
    classical
    exact if h : ∃ b, ETimeBound axes G π w.1 w.junk b then Nat.find h else 0
  timeBounded π w := ∃ b, ETimeBound axes G π w.1 w.junk b
  teamAt _ w := w.1.n

/-! ## The idle program in event runs -/

def IdleInv (axes : PlaneAxes) (w : ColouredWorld)
    (s : EState (colouredSystem axes w.n w.m) (Fin w.m)) : Prop :=
  s.conf = startConf axes w ∧
    ∀ i, (∀ a cf, s.phase i = .looked a cf → (cf i).1 = w.start i) ∧
      (∀ y, s.phase i = .moving y → y = w.start i)

theorem idleInv_run (axes : PlaneAxes) (w : ColouredWorld) (j0 : Fin w.m)
    (adv : (colouredSystem axes w.n w.m).Adv)
    (s : EState (colouredSystem axes w.n w.m) (Fin w.m)) (hs : IdleInv axes w s)
    (e : Ev w.n P) :
    IdleInv axes w (s.run (progAlg axes (idleProgram _) w.n w.m j0)
      (colouredPaths axes w.n w.m) adv e) := by
  obtain ⟨hc, hp⟩ := hs
  cases e with
  | idle => exact ⟨hc, hp⟩
  | look i =>
    cases hpi : s.phase i with
    | idle =>
      simp only [EState.run, hpi]
      refine ⟨hc, fun j => ⟨fun a cf h => ?_, fun y h => ?_⟩⟩
      · by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, Phase.looked.injEq] at h
          rw [← h.2]
          show ((s.conf j).1).1 = w.start j
          rw [hc]; rfl
        · simp only [Function.update_of_ne hj] at h
          exact (hp j).1 a cf h
      · by_cases hj : j = i
        · subst hj; simp at h
        · simp only [Function.update_of_ne hj] at h
          exact (hp j).2 y h
    | looked a cf => simp only [EState.run, hpi]; exact ⟨hc, hp⟩
    | moving y => simp only [EState.run, hpi]; exact ⟨hc, hp⟩
  | compute i =>
    cases hpi : s.phase i with
    | idle => simp only [EState.run, hpi]; exact ⟨hc, hp⟩
    | moving y => simp only [EState.run, hpi]; exact ⟨hc, hp⟩
    | looked a cf =>
      simp only [EState.run, hpi]
      have hci : s.conf i = startConf axes w i := by rw [hc]
      have hmv := idle_move axes w.n w.m j0 a cf (s.conf i).2 i
      refine ⟨?_, fun j => ⟨fun a' cf' h => ?_, fun y h => ?_⟩⟩
      · rw [← hc]
        refine Function.update_eq_self_iff.mpr ?_
        rw [hci]; rfl
      · by_cases hj : j = i
        · subst hj; simp at h
        · simp only [Function.update_of_ne hj] at h
          exact (hp j).1 a' cf' h
      · by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, Phase.moving.injEq] at h
          rw [← h, hmv]
          exact (hp j).1 a cf hpi
        · simp only [Function.update_of_ne hj] at h
          exact (hp j).2 y h
  | progress i q =>
    cases hpi : s.phase i with
    | idle => simp only [EState.run, hpi]; exact ⟨hc, hp⟩
    | looked a cf => simp only [EState.run, hpi]; exact ⟨hc, hp⟩
    | moving y =>
      have hy : y = w.start i := (hp i).2 y hpi
      have hpos : (s.conf i).1.1 = w.start i := by rw [hc]; rfl
      simp only [EState.run, hpi]
      split_ifs with hq
      · refine ⟨?_, hp⟩
        have hq' : q = w.start i := by
          have : (q : P) ∈ segment ℝ (show P from (s.conf i).1.1) (show P from y) := hq
          rw [hpos, hy, segment_same] at this
          exact this
        rw [← hc]
        refine Function.update_eq_self_iff.mpr ?_
        rw [hq', ← hpos]
      · exact ⟨hc, hp⟩
  | arrive i =>
    cases hpi : s.phase i with
    | idle => simp only [EState.run, hpi]; exact ⟨hc, hp⟩
    | looked a cf => simp only [EState.run, hpi]; exact ⟨hc, hp⟩
    | moving y =>
      have hy : y = w.start i := (hp i).2 y hpi
      have hpos : (s.conf i).1.1 = w.start i := by rw [hc]; rfl
      simp only [EState.run, hpi]
      refine ⟨?_, fun j => ⟨fun a' cf' h => ?_, fun y' h => ?_⟩⟩
      · rw [← hc]
        refine Function.update_eq_self_iff.mpr ?_
        rw [hy, ← hpos]
      · by_cases hj : j = i
        · subst hj; simp at h
        · simp only [Function.update_of_ne hj] at h
          exact (hp j).1 a' cf' h
      · by_cases hj : j = i
        · subst hj; simp at h
        · simp only [Function.update_of_ne hj] at h
          exact (hp j).2 y' h

theorem idle_erun_inv (axes : PlaneAxes) (w : ColouredWorld) (j0 : Fin w.m)
    (r : SepERun axes (idleProgram _) w j0) (h0 : r.c₀ = startConf axes w) :
    ∀ t, IdleInv axes w (r.state t)
  | 0 => by
    refine ⟨h0, fun i => ⟨fun a cf h => ?_, fun y h => ?_⟩⟩ <;> simp [ERun.state] at h
  | t + 1 => idleInv_run axes w j0 (r.adv t) _ (idle_erun_inv axes w j0 r h0 t) (r.ev t)

theorem idle_erun_pos (axes : PlaneAxes) (w : ColouredWorld) (j0 : Fin w.m)
    (r : SepERun axes (idleProgram _) w j0) (h0 : r.c₀ = startConf axes w) :
    r.posAt = fun _ => w.start := by
  funext t i
  show ((r.state t).conf i).1.1 = w.start i
  rw [(idle_erun_inv axes w j0 r h0 t).1]
  rfl

/-- The event run of the idle program's round execution. -/
def idleERun (axes : PlaneAxes) (w : ColouredWorld) (j0 : Fin w.m)
    (σ : RoundSchedule (Fin w.n)) (adv : ℕ → PlaneAdv w.n) : SepERun axes (idleProgram _) w j0 :=
  roundRun (idleExec axes w j0 σ adv) (colouredPaths axes w.n w.m)

theorem idleERun_fair (axes : PlaneAxes) (w : ColouredWorld) (j0 : Fin w.m) (hn : 0 < w.n)
    (σ : RoundSchedule (Fin w.n)) (hσ : σ.Fair) (adv : ℕ → PlaneAdv w.n) :
    (idleERun axes w j0 σ adv).Fair :=
  roundRun_fair _ (colouredPaths_plain axes w.n w.m) hn hσ

/-! ## Admitted event runs exist -/

/-- **A fair round execution from the start whose frames meet the axes is an admitted event
run.** -/
theorem roundRun_admitted {axes : PlaneAxes} {π : ColouredProgram axes.multiplicity.level}
    {w : ColouredWorld} {j0 : Fin w.m} (e : SepRun axes π w j0)
    (h0 : e.conf 0 = startConf axes w) (hn : 0 < w.n) (hσ : e.sched.Fair)
    (hadv : axes.unit.withUnit (∀ t, FramesOk (framesValue axes.frames) (e.adv t))
      (fun t i => ((e.adv t).frames i).scale)) :
    EAdmitted axes w (roundRun e (colouredPaths axes w.n w.m)) :=
  ⟨h0, roundRun_fair _ (colouredPaths_plain axes w.n w.m) hn hσ,
    hadv.map (fun h t => h (t / (3 * w.n))) (fun t => t / (3 * w.n))⟩

/-- The idle program's event run is admitted, for a fair schedule and frames of the axes. -/
theorem idleERun_admitted (axes : PlaneAxes) (w : ColouredWorld) (j0 : Fin w.m) (hn : 0 < w.n)
    (σ : RoundSchedule (Fin w.n)) (hσ : σ.Fair) (adv : ℕ → PlaneAdv w.n)
    (hadv : axes.unit.withUnit (∀ t, FramesOk (framesValue axes.frames) (adv t))
      (fun t i => ((adv t).frames i).scale)) :
    EAdmitted axes w (idleERun axes w j0 σ adv) :=
  roundRun_admitted (idleExec axes w j0 σ adv) rfl hn hσ hadv

/-- The FSYNC round execution of a program from the start. -/
def fsyncExec (axes : PlaneAxes) (π : ColouredProgram axes.multiplicity.level)
    (w : ColouredWorld) (j0 : Fin w.m) (adv : ℕ → PlaneAdv w.n) : SepRun axes π w j0 where
  conf t := Nat.rec (startConf axes w)
    (fun k c => step (colouredSystem axes w.n w.m) (progAlg axes π w.n w.m j0) Set.univ (adv k) c) t
  sched _ := Set.univ
  adv := adv
  step_eq _ := rfl

/-- The adversary of the global compass frames (unit one), stopping nowhere early. -/
def compassAdv (n : ℕ) : ℕ → PlaneAdv n := fun _ => ⟨fun _ => compassFrame, fun _ => 1⟩

/-- The compass frames meet the frames and the unit of every axes. -/
theorem compassAdv_ok (axes : PlaneAxes) (n : ℕ) :
    axes.unit.withUnit (∀ t, FramesOk (framesValue axes.frames) (compassAdv n t))
      (fun t i => ((compassAdv n t).frames i).scale) :=
  PlaneUnit.withUnit_intro (fun _ _ => (framesValue axes.frames).frames.one_mem)
    (PlaneUnit.holds_of_one _ fun _ _ => rfl)

/-- **Every world and every program have an admitted event run.** -/
theorem exists_admitted (axes : PlaneAxes) (π : ColouredProgram axes.multiplicity.level)
    (w : ColouredWorld) (j0 : Fin w.m) (hn : 0 < w.n) :
    ∃ r : SepERun axes π w j0, EAdmitted axes w r :=
  ⟨_, roundRun_admitted (fsyncExec axes π w j0 (compassAdv w.n)) rfl hn
    (fun _ t => ⟨t, le_rfl, trivial⟩) (compassAdv_ok axes w.n)⟩

/-- **`colouredAsyncModel` has an admitted run** for every world and every program. -/
theorem colouredAsyncModel_admitted (axes : PlaneAxes) (π : ColouredProgram axes.multiplicity.level)
    (w : SepWorld) : ∃ r : SepERun axes π w.1 w.junk, EAdmitted axes w.1 r :=
  exists_admitted axes π w.1 w.junk w.2.1

/-- **`Solves` is not vacuous**: a program that solves a world meets the goal there. -/
theorem colouredAsyncModel_goal_of_solves (axes : PlaneAxes) (G : SepGoal)
    (h : axes.memory = .fcom ∧ axes.faults = .none ∧ axes.scheduler = .async ∧
      axes.movement ≠ .rigid ∧ axes.frames = .oneAxis)
    (π : (colouredAsyncModel axes G h).Algo) (w : (colouredAsyncModel axes G h).World)
    (hs : (colouredAsyncModel axes G h).Solves π w) : (colouredAsyncModel axes G h).goal π w := by
  obtain ⟨r, hr⟩ := colouredAsyncModel_admitted axes π w
  exact ⟨r, hr, hs r hr⟩

end

end MobilityMatters.Assemble.Plane.SeparationAsync
