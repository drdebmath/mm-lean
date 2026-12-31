module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.Grid.Base

@[expose] public section

/-!
# The robots on graphs: the egocentric grid: frames, view, system, programs

The declarations of the egocentric grid engine that read no axis, moved verbatim from
`Assemble/GridEgo.lean` on 13 Nov 2026 (stage 3 of the split by assumption; namespace and full
names unchanged): the frames of the square (`GFrame`), the egocentric view and system, the
programs and algorithms.  The assembler of a variant from the meanings of its assumptions is
`Topology/GridEgo.lean`; the old assembler, which reads the axes, stays in `Assemble/GridEgo.lean`
as the reference of `Assemble/GraphRobots/SplitCheck.lean`.
-/

namespace MobilityMatters.Assemble.GridEgo

open MobilityMatters.Formalization MobilityMatters.Common MobilityMatters.Graphs
open MobilityMatters.Assemble.GraphRobots

/-! ## Frames of the square -/

/-- The quarter turn `(x, y) ↦ (−y, x)`. -/
def qRot (v : ℤ × ℤ) : ℤ × ℤ := (-v.2, v.1)
/-- Its inverse. -/
def qRotInv (v : ℤ × ℤ) : ℤ × ℤ := (v.2, -v.1)
/-- The reflection `(x, y) ↦ (x, −y)`. -/
def qMirror (v : ℤ × ℤ) : ℤ × ℤ := (v.1, -v.2)

/-- The Manhattan norm: the graph distance of a full grid. -/
def mNorm (v : ℤ × ℤ) : ℕ := v.1.natAbs + v.2.natAbs

/-- A **frame of a robot** on the grid: a symmetry of the square. -/
structure GFrame where
  /-- the number of quarter turns -/
  turns : Fin 4
  /-- whether the frame reverses the orientation -/
  mirror : Bool
  deriving DecidableEq, Repr

namespace GFrame

/-- The local name of a displacement. -/
def fwd (f : GFrame) (v : ℤ × ℤ) : ℤ × ℤ := qRot^[f.turns.val] (if f.mirror then qMirror v else v)

/-- The displacement a local name stands for. -/
def bwd (f : GFrame) (v : ℤ × ℤ) : ℤ × ℤ :=
  if f.mirror then qMirror (qRotInv^[f.turns.val] v) else qRotInv^[f.turns.val] v

/-- The frames that preserve the orientation: the four rotations. -/
def Oriented (f : GFrame) : Prop := f.mirror = false

theorem qRot_qRotInv (v : ℤ × ℤ) : qRot (qRotInv v) = v := by
  obtain ⟨x, y⟩ := v; simp [qRot, qRotInv]

theorem qRotInv_qRot (v : ℤ × ℤ) : qRotInv (qRot v) = v := by
  obtain ⟨x, y⟩ := v; simp [qRot, qRotInv]

theorem qMirror_qMirror (v : ℤ × ℤ) : qMirror (qMirror v) = v := by
  obtain ⟨x, y⟩ := v; simp [qMirror]

theorem iterate_inv (n : ℕ) (v : ℤ × ℤ) : qRotInv^[n] (qRot^[n] v) = v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', qRotInv_qRot]
    exact ih v

theorem iterate_inv' (n : ℕ) (v : ℤ × ℤ) : qRot^[n] (qRotInv^[n] v) = v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih]
    exact qRot_qRotInv v

theorem bwd_fwd (f : GFrame) (v : ℤ × ℤ) : f.bwd (f.fwd v) = v := by
  unfold bwd fwd; rw [iterate_inv]; split <;> simp [qMirror_qMirror]

theorem fwd_bwd (f : GFrame) (v : ℤ × ℤ) : f.fwd (f.bwd v) = v := by
  unfold bwd fwd; split <;> simp [qMirror_qMirror, iterate_inv']

theorem fwd_injective (f : GFrame) : Function.Injective f.fwd := fun u v h => by
  rw [← f.bwd_fwd u, h, f.bwd_fwd]

theorem iterate_qRot_add (n : ℕ) (u v : ℤ × ℤ) :
    qRot^[n] (u + v) = qRot^[n] u + qRot^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    obtain ⟨x, y⟩ := qRot^[n] u; obtain ⟨x', y'⟩ := qRot^[n] v
    simp only [qRot, Prod.mk_add_mk, neg_add]

/-- A frame is linear. -/
theorem fwd_add (f : GFrame) (u v : ℤ × ℤ) : f.fwd (u + v) = f.fwd u + f.fwd v := by
  unfold fwd
  split
  · have : qMirror (u + v) = qMirror u + qMirror v := by
      obtain ⟨x, y⟩ := u; obtain ⟨x', y'⟩ := v; simp only [qMirror, Prod.mk_add_mk, neg_add]
    rw [this, iterate_qRot_add]
  · exact iterate_qRot_add _ _ _

theorem fwd_zero (f : GFrame) : f.fwd 0 = 0 := by
  have h := fwd_add f 0 0
  simp only [add_zero] at h
  have : f.fwd 0 + f.fwd 0 - f.fwd 0 = f.fwd 0 - f.fwd 0 := by rw [← h]
  simpa using this

theorem fwd_neg (f : GFrame) (v : ℤ × ℤ) : f.fwd (-v) = -f.fwd v := by
  have h := fwd_add f v (-v)
  rw [add_neg_cancel, fwd_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem fwd_sub (f : GFrame) (u v : ℤ × ℤ) : f.fwd (u - v) = f.fwd u - f.fwd v := by
  rw [sub_eq_add_neg, fwd_add, fwd_neg, ← sub_eq_add_neg]

/-- A frame preserves the Manhattan norm. -/
theorem mNorm_fwd (f : GFrame) (v : ℤ × ℤ) : mNorm (f.fwd v) = mNorm v := by
  have hrot : ∀ n : ℕ, ∀ w : ℤ × ℤ, mNorm (qRot^[n] w) = mNorm w := by
    intro n
    induction n with
    | zero => intro w; rfl
    | succ n ih =>
      intro w
      rw [Function.iterate_succ_apply', ← ih w]
      obtain ⟨x, y⟩ := qRot^[n] w
      simp only [qRot, mNorm, Int.natAbs_neg]; omega
  unfold fwd; rw [hrot]
  split
  · obtain ⟨x, y⟩ := v; simp [qMirror, mNorm]
  · rfl

end GFrame

/-! ## The egocentric view and system -/

/-- The axial coordinates of a node of the grid. -/
def gAx {a b : ℕ} (v : Fin a × Fin b) : ℤ × ℤ := ((v.1.val : ℤ), (v.2.val : ℤ))

theorem gAx_injective (a b : ℕ) : Function.Injective (gAx (a := a) (b := b)) := by
  intro v w h
  simp only [gAx, Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

/-- **The egocentric `φ`-hop view** of the robot `i` through its frame. -/
noncomputable def egoView {C ι : Type*} [Fintype ι] [DecidableEq ι] (a b φ : ℕ)
    (adv : ι → GFrame) (c : ι → (Fin a × Fin b) × C) (i : ι) : HopView (ℤ × ℤ) C where
  visible := {δ | ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (c i).1) ≤ φ ∧
    (adv i).fwd (gAx w - gAx (c i).1) = δ}
  colours := fun δ =>
    ((Finset.univ.filter (fun j => mNorm (gAx (c j).1 - gAx (c i).1) ≤ φ ∧
      (adv i).fwd (gAx (c j).1 - gAx (c i).1) = δ)).val).map (fun j => (c j).2)
  origin := 0

/-- **The egocentric system of the robots on a grid** of `a` rows and `b` columns. -/
noncomputable def egoSystem (a b φ : ℕ) (C : Type*) (k : ℕ) : System (Fin k) where
  Pos := Fin a × Fin b
  Light := C
  Snap := HopView (ℤ × ℤ) C
  Act := RobotAct (ℤ × ℤ)
  Adv := Fin k → GFrame
  look := fun adv c i => egoView a b φ adv c i
  move := fun adv c i act =>
    match act with
    | .stay => (c i).1
    | .step δ =>
      open Classical in
      if h : ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (c i).1) = 1 ∧
          (adv i).fwd (gAx w - gAx (c i).1) = δ
      then Classical.choose h else (c i).1

/-! ## Programs, algorithms, the model -/

/-- A **program** of the robots on a grid, egocentric: as `GridRobotProgram`, with the view in
local names, and an initial light per robot for a designated start (`startLights`).

**Uniform in the sides** (engine finding GR3, fixed by hub task #1513, 8 Dec 2026): `compute` and
`staysWhenStopped` do not take the sides `a`, `b`, and the egocentric view names the nodes relative
to the robot in its frame, so one program runs on every grid, as in [Bramas2026AsyncGrid] §2 p. 3
(one algorithm for every grid; the robots do not know the sides).  Only `initPos`, the designated
start, reads `a`, `b`: placing the start on a given grid is part of the instance, not of the
robots' knowledge. -/
structure EgoProgram (c K : ℕ) where
  /-- the number of robots the program uses -- the measure `k` -/
  robots : ℕ
  /-- the **initial configuration** the program prescribes -/
  initPos : ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b → Fin robots → Fin a × Fin b
  /-- the internal state before the first round -/
  init : Fin K
  /-- the colour a robot shows before its first Compute (a start of the adversary) -/
  initLight : Fin c
  /-- the colour of every robot in the designated start -/
  startLights : Fin robots → Fin c
  /-- the *Compute* phase, in local names; it does not read the sides (GR3) -/
  compute : Fin K → HopView (ℤ × ℤ) (Fin c) → Fin K × Fin c × RobotAct (ℤ × ℤ)
  /-- the states of a robot that has stopped for good -/
  stopped : Fin K → Prop
  /-- a stopped robot does not move and keeps its state -/
  staysWhenStopped : ∀ (s : Fin K) (v : HopView (ℤ × ℤ) (Fin c)),
    stopped s → (compute s v).1 = s ∧ (compute s v).2.2 = .stay

/-- An **algorithm**. -/
structure EgoAlgorithm where
  /-- the number of colours of the light -/
  colours : ℕ
  /-- the number of states of a robot -/
  states : ℕ
  /-- the program -/
  program : EgoProgram colours states

/-- The team of an algorithm. -/
def EgoAlgorithm.team (alg : EgoAlgorithm) : ℕ := alg.program.robots

/-- The algorithm a program gives. -/
noncomputable def EgoProgram.toAlgorithm (p : EgoProgram c K) (a b φ : ℕ) :
    Algorithm (egoSystem a b φ (Fin c) p.robots) (Fin K) where
  init := p.init
  initLight := p.initLight
  compute := fun s v => p.compute s v

/-- A run of a program. -/
abbrev EgoProgram.Run (p : EgoProgram c K) (a b φ : ℕ) : Type :=
  RelaxedExecution (egoSystem a b φ (Fin c) p.robots) (p.toAlgorithm a b φ)

end MobilityMatters.Assemble.GridEgo
