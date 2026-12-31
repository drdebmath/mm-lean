module

public import MobilityMatters.Assemble.Plane.Core

@[expose] public section

/-!
# Team-free programs and the idle program of the plane (13 Nov 2026)

Part of the split of the plane engine by assumption (`ownscratch/assumption-split-plane/`,
Stage C2).  The team-from-instance builder (`Compose.composeT`, the old `assembleT`) runs one
team-free program (`PlaneUniformProgram`) for the team of the instance, and falls back on the idle
program on the teams the family excludes (a branch no well-formed world reaches).  Both are type
layer: they read the axes record only through the core's program types.

The declarations are moved **verbatim** from `Assemble/Plane.lean` (full names kept), except the
two admissibility facts: the two conjuncts of the old `idlePlaneAlgo_admissible` that do
not read an assumption's meaning (the light constraint at the core's light access, and the
program's blindness to the state).
-/

namespace MobilityMatters.Assemble.Plane

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane

noncomputable section

/-- The **state** the idle algorithm starts in: the trivial state for the
oblivious robots, and the constant state `false` for the others. -/
def idleState (m : PlaneMemory) : planeState m :=
  match m with
  | .oblivious => ()
  | .fsta => fun _ => false
  | .fcom => fun _ => false
  | .lights => fun _ => false

/-- The **light** the idle algorithm starts with: no light for the oblivious
robots, and the first colour for the others. -/
def idleLight (m : PlaneMemory) : planeLight m.access 1 :=
  match m with
  | .oblivious => ()
  | .fsta => ⟨0, by decide⟩
  | .fcom => ⟨0, by decide⟩
  | .lights => ⟨0, by decide⟩

/-- The **program** of the idle algorithm: the robots stay where they are. -/
def idleCompute (m : PlaneMemory) (d : Multiplicity) {n : ℕ}
    (snap : planeView d m.access 1 n) :
    planeState m × planeLight m.access 1 × P :=
  match m with
  | .oblivious => ((), (), snap.own)
  | .fsta => (fun _ => false, ⟨0, by decide⟩, snap.own)
  | .fcom => (fun _ => false, ⟨0, by decide⟩, snap.own)
  | .lights => (fun _ => false, ⟨0, by decide⟩, snap.own)

/-- The **idle algorithm** of the plane: the robots stay where they are.  It is
written for a team of `n` robots, and it carries no light beyond the one the
memory axis gives. -/
def idlePlaneAlgo (axes : PlaneAxes) (n : ℕ) : PlaneAlgo axes n where
  c := 1
  init := idleState axes.memory
  initLight := idleLight axes.memory
  compute := fun snap => idleCompute axes.memory axes.multiplicity.level snap

/-- Reindex a view without exposing the team to the program. -/
def reindexPlaneView {d : Multiplicity} {a : Common.LightAccess} {c k j : ℕ} :
    planeView d a c k → planeView d a c j := by
  cases a with
  | none => exact id
  | own | others | both => exact fun v => ⟨v.own, v.seen, v.ownLight, v.othersLights⟩

/-- Reindexing a view to the same team size `k` changes nothing: `reindexPlaneView v = v`.
Holds for every light access `a` (by case analysis on `a` and the view). Used in the proof of
`PlaneUniformProgram.run_ofProgram`. -/
@[simp] theorem reindexPlaneView_self {d : Multiplicity} {a : Common.LightAccess}
    {c k : ℕ} (v : planeView d a c k) : reindexPlaneView v = v := by
  cases a <;> cases v <;> rfl

/-- Reindexing twice is reindexing once: going from team size `i` to `j` and then to `k` equals
going directly from `i` to `k`. Holds for every light access `a`. Used in the proof of
`PlaneUniformProgram.run_ofProgram`. -/
@[simp] theorem reindexPlaneView_comp {d : Multiplicity} {a : Common.LightAccess}
    {c i j k : ℕ} (v : planeView d a c i) :
    reindexPlaneView (j := k) (reindexPlaneView (j := j) v) = reindexPlaneView v := by
  cases a <;> cases v <;> rfl

/-- A single program whose view and palette do not depend on team size. -/
abbrev PlaneUniformProgram (axes : PlaneAxes) := PlaneProgram axes 0

/-- Read the same program with a view produced by a team of size `k`. -/
def PlaneUniformProgram.run {axes : PlaneAxes} (u : PlaneUniformProgram axes)
    (k : ℕ) : PlaneProgram axes k where
  c := u.c
  init := u.init
  initLight := u.initLight
  compute := fun F v => u.compute F (reindexPlaneView v)
  keep := fun F v => u.keep F (reindexPlaneView v)
  halt := fun F v => u.halt F (reindexPlaneView v)

/-- Turn a per-team program into a team-free program by forgetting its view index. -/
def PlaneUniformProgram.ofProgram {axes : PlaneAxes} {k : ℕ}
    (p : PlaneProgram axes k) : PlaneUniformProgram axes where
  c := p.c
  init := p.init
  initLight := p.initLight
  compute := fun F v => p.compute F (reindexPlaneView v)
  keep := fun F v => p.keep F (reindexPlaneView v)
  halt := fun F v => p.halt F (reindexPlaneView v)

/-- Round trip: making a per-team program `p` (for team size `k`) team-free with `ofProgram` and
reading it back at the same size `k` with `run` gives `p` again. No hypothesis beyond the
shared `axes`; the view reindexings cancel by `reindexPlaneView_comp` and
`reindexPlaneView_self`. Rewritten with in `Survey/Gathering/TwoFcomSolves.lean` and
`Assemble/Plane/ArbitraryLights/ComposeFacts.lean`. -/
@[simp] theorem PlaneUniformProgram.run_ofProgram {axes : PlaneAxes} {k : ℕ}
    (p : PlaneProgram axes k) : (PlaneUniformProgram.ofProgram p).run k = p := by
  cases p with
  | mk c init initLight compute keep halt =>
    simp only [PlaneUniformProgram.run, PlaneUniformProgram.ofProgram]
    congr 1 <;>
    · funext F v
      rw [reindexPlaneView_comp, reindexPlaneView_self]

/-- Every family team class is inhabited; used only to make the per-team adapter total
outside the instance class. -/
theorem TeamOk.exists (t : Team) : ∃ k, TeamOk t k := by
  cases t with
  | any => exact ⟨2, by show 2 ≤ 2; omega⟩
  | two => exact ⟨2, rfl⟩
  | threePlus => exact ⟨3, by show 3 ≤ 3; omega⟩

/-- The idle program meets the **light constraint** of the core's light access (the first conjunct
of the old `idlePlaneAlgo_admissible`, with the same proof). -/
theorem idlePlaneAlgo_lightConstraint (axes : PlaneAxes) (n : ℕ) :
    LightConstraint (axes.memory.access) (PlaneAlgo.system axes (idlePlaneAlgo axes n)) := by
  cases axes with
  | mk body scheduler memory frames movement multiplicity visibility opacity faults
      faultBudget algorithm ids crashAllButOne recorded connectedGatheringStart connectedGatheringStart_valid atomicAsync =>
    cases opacity with
    | transparent =>
      cases memory with
      | oblivious =>
          exact planeLightSystem_oblivious n multiplicity.level visibility.visibility
            movement.movement
      | fsta =>
          exact planeLightSystem_fsta n multiplicity.level visibility.visibility
            movement.movement 1
      | fcom =>
          exact planeLightSystem_fcom n multiplicity.level visibility.visibility
            movement.movement 1
      | lights =>
          exact planeLightSystem_lumi n multiplicity.level visibility.visibility
            movement.movement 1
    | «opaque» =>
      cases memory with
      | oblivious =>
          exact planeSightSystem_oblivious n multiplicity.level visibility.visibility
            movement.movement _
      | fsta =>
          exact planeSightSystem_fsta n multiplicity.level visibility.visibility
            movement.movement 1 _
      | fcom =>
          exact planeSightSystem_fcom n multiplicity.level visibility.visibility
            movement.movement 1 _
      | lights =>
          exact planeSightSystem_lumi n multiplicity.level visibility.visibility
            movement.movement 1 _

/-- The idle program **does not read the state** the robots carry. -/
theorem idlePlaneAlgo_stateBlind (axes : PlaneAxes) (n : ℕ) :
    StateBlind (PlaneAlgo.system axes (idlePlaneAlgo axes n))
      (PlaneAlgo.algorithm axes (idlePlaneAlgo axes n)) := by
  intro s s' v
  rfl

namespace Compose

/-- A non-rigid stop from a point to itself stays at the point. -/
theorem stopPoint_self_eq (p : P) (τ δ : ℝ) : stopPoint p p τ δ = p := by
  unfold stopPoint
  split_ifs <;> simp

/-- **The idle program targets its own position**: the *Move* of any snapshot ends at the
robot's position in the snapshot. -/
theorem idlePlaneAlgo_stay (axes : PlaneAxes) (k : ℕ) :
    ∀ a cf i st, (PlaneAlgo.system axes (idlePlaneAlgo axes k)).move a cf i
      ((PlaneAlgo.algorithm axes (idlePlaneAlgo axes k)).compute st
        ((PlaneAlgo.system axes (idlePlaneAlgo axes k)).look a cf i)).2.2 = (cf i).1 := by
  intro a cf i st
  have hdest : ((PlaneAlgo.algorithm axes (idlePlaneAlgo axes k)).compute st
      ((PlaneAlgo.system axes (idlePlaneAlgo axes k)).look a cf i)).2.2 =
      ((show PlaneAdv k from a).frames i).toLocal (cf i).1 := by
    obtain ⟨body, scheduler, memory, frames, movement, multiplicity, visibility, opacity,
      faults, faultBudget, algorithm, ids, crashAllButOne⟩ := axes
    cases memory <;> cases opacity <;> rfl
  rw [hdest]
  show planeMove axes.movement.movement a cf i
    (((show PlaneAdv k from a).frames i).toLocal (cf i).1) = (cf i).1
  cases axes.movement.movement with
  | rigid => exact Frame.toGlobal_toLocal _ _
  | nonRigid δ =>
      show stopPoint ((cf i).1 : P) (((show PlaneAdv k from a).frames i).toGlobal
        (((show PlaneAdv k from a).frames i).toLocal ((cf i).1 : P)))
        ((show PlaneAdv k from a).travel i) δ = (cf i).1
      exact (congrArg (fun D => stopPoint ((cf i).1 : P) D ((show PlaneAdv k from a).travel i) δ)
        (Frame.toGlobal_toLocal ((show PlaneAdv k from a).frames i) ((cf i).1 : P))).trans
        (stopPoint_self_eq _ _ _)

end Compose

end

end MobilityMatters.Assemble.Plane
