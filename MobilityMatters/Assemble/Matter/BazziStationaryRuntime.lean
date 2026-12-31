module

public import Mathlib.Data.Nat.Log
public import MobilityMatters.Formalization.Framework.Core
public import MobilityMatters.Assemble.Matter.ObjectView
public import MobilityMatters.Assemble.Matter.PersistentOrientation
public import MobilityMatters.Survey.LeaderElectionAmoebots.VariantGoals

@[expose] public section

/-!
# Source runtime for `leader-election-amoebots / stationary-chirality` (hub #2982)

An opt-in runtime for [Bazzi2019Stationary] (Bazzi–Briones, SSS 2019), built over the goal layer
of #1376 (`VariantGoals.Bazzi`), the neighbour-readable memory of #144 (`ObjectView`) and the fixed
frames of #788 (`PersistentOrientation`), as approved in the Step-1 contract of #2982
(coordinator ruling, 8 Dec 2026).  Nothing here edits `Amoebot/Base.lean`, `Amoebot.lean` or a
generated file; the generator binding is the coordinator's 2b patch.

## The model (PDF pp. 2, 4–5)

* **Starts** (`World`): a nonempty finite connected support `S` of triangular-lattice nodes, one
  contracted stationary particle per node (`bodies`), holes allowed.  The particles' hidden names
  are the subtype of `S`; programs never see them, nor positions, nor the population.
* **Frames** (`LegalFrames`): one local orientation per particle, fixed for the whole run, with
  common chirality (no reflection) and an arbitrary private rotation.  This is #788's
  `FrameAllowed` at the orientation `chirality` (`frameAllowed_iff`).  Port `d` of particle `i` is
  the lattice edge in global direction `(frame i).toGlobal d`; an occupied port also tells the
  port number of the other endpoint (`reversePort`, `neighbourAt_reciprocal`), so both endpoint
  port numbers are known (`localInput`).
* **Memory and actions** (`Program`): a finite published register (`Fin nReg`) readable by the
  neighbours and written only by its owner, and a finite private state (`Fin nState`) that keeps
  earlier read samples.  The selected primitive depends only on the private state.  It is either
  an atomic **read** of the selected ports' published registers, which changes only the reader's
  private state (`stepConf_reg_of_read`), or an atomic **write** of the actor's own register from
  its own state only (`stepConf_reg_ne`).  A read with no port is a private computation.  There is
  no read–compute–write primitive: a sample can be stale when it is used
  (`stale_read_example`).  The register is the memory that #144's object-aware view shows at a
  contracted neighbour's head (`objectView_reads_register`).
* **Scheduler** (`ServiceFair`, `Admitted`): every sequence of single activations that services
  every particle infinitely often, with arbitrary finite delays.  Activation **epochs**
  (`boundary`): from `0`, the least later time by which every particle was serviced again (p. 2).
* **Goals**: the upper row reads `Bazzi.Goal` (exact stable final orbit of a rotation witnessing
  the start's symmetricity, #1376); the lower row reads `Bazzi.FewerGoal k` with `k` bound to the
  start's symmetricity (`LowerGoal`, `SymmetricStart`), as `reviews/task-1376.md` requires.

## Strong congruence versus free rotations (§5.1 pp. 12–13, §6 pp. 14–15)

§5.1 compares trees of the support by strong congruence (same rooted shape and the same six
surrounding cells, read in each particle's clockwise order); §5.3 uses `k` such trees covering
the support whose neighbourhoods correspond, and §6 calls this case `k`-symmetry.  A coherent
rotation that permutes such a partition cyclically moves every occupied node, and its order is
`k`; so `StartRotation` asks for **free** action on the support.  A rotation fixing an occupied
node is never such a witness (`fixed_point_blocks_free`); the filled seven-node wheel is preserved
by the raw sixty-degree rotation about its occupied centre, which is excluded
(`wheel_occupied_centre`), while the wheel is an admitted start (`wheel_admitted`).  The converse
(that freeness forces a particular tree partition under every schedule) is not claimed.

## Status

| Source | Lean | Status |
| --- | --- | --- |
| [Bazzi2019Stationary] §2 p. 4: starts, stationary contracted particles, holes | `World`, `bodies`, `bodies_exclusive` | DEFINED |
| §2 p. 4: common chirality, private fixed rotations, both port numbers | `LegalFrames`, `frameAllowed_iff`, `neighbourAt_reciprocal`, `localInput` | DEFINED, PROVED |
| §2 pp. 4–5: constant neighbour-readable memory, separate atomic reads and writes | `Program`, `stepConf`, `stepConf_reg_of_read`, `stepConf_reg_ne`, `objectView_reads_register`, `stale_read_example` | DEFINED, PROVED |
| p. 2: weak fair scheduler and epochs | `ServiceFair`, `Admitted`, `boundary`, `boundary_spec`, `boundary_least` | DEFINED, PROVED |
| §5.3 p. 14: the repeated read-all/write-all execution (one service per particle and epoch, reads before writes) | `epochActor`, `epochActor_admitted`, `runConf_epoch`, `epochActor_servicedIn` | PROVED |
| §5.3: equivariant port assignment `frame (g x) = rotate (frame x) g` | `equivariant_setup`, `localInput_equivariant` | PROVED |
| §5.3 Theorem p. 14: on a start of symmetricity `k > 1` no algorithm reaches a stable nonempty set of fewer than `k` leaders | `lower_impossible`, `lowerModel_questionOn` | PROVED (on this runtime; the row binding is the 2b patch) |
| §5.3: two adjacent particles (order-two edge-midpoint symmetry) | `pair_lower`, `pair_symmetric` | PROVED |
| Abstract, Table 1, §§4–6: exact `k`-orbit election in `O(n²)` | `upperModel` (`UpperSolves`, `epochTime`) | STATED ONLY: the model is bound; the code/stretches bridge of §§5.1–6 is a recorded proof obligation and the paper gives the time bound without proof |
| Non-vacuity | `epochActor_admitted`, `markAll_upper_pair`, `markAll_upper_solo`, `markAll_lower_solo`, `lowerModel_inhabited`, `lowerModel_feasible_off_class` | PROVED |
| Frame admissibility imposes no equivariance | `flatFrame_not_equivariant` | PROVED |

The measures `edges` (`0`) and, in `lowerModel`, `time` (`0`, `timeBounded := False`) are junk
values that no row of this variant reads; `colours` is the size of the published register.
-/

namespace MobilityMatters.Assemble.Matter.BazziStationaryRuntime

open MobilityMatters.Matter
open MobilityMatters.Formalization
open MobilityMatters.Survey.LeaderElectionAmoebots.VariantGoals

/-! ## 1. Starts, ports and persistent frames -/

/-- A start: a nonempty finite connected support, one contracted particle per node. -/
structure World where
  support : Finset Node
  nonempty : support.Nonempty
  connected : ConnectedShape (↑support : Set Node)

/-- The hidden particle names of a start. -/
abbrev Particle (w : World) : Type := ↥w.support

/-- Every particle is contracted at its own node and never moves. -/
def bodies (w : World) : Particle w → Amp := fun i => ⟨i.val, none⟩

noncomputable def anyParticle (w : World) : Particle w :=
  ⟨w.nonempty.choose, w.nonempty.choose_spec⟩

theorem card_pos (w : World) : 0 < Fintype.card (Particle w) :=
  Fintype.card_pos_iff.mpr ⟨anyParticle w⟩

theorem bodies_exclusive (w : World) : Exclusive (bodies w) := by
  intro i j hij
  simp only [bodies, Amp.occupied, Finset.disjoint_singleton]
  exact fun h => hij (Subtype.ext h)

/-- Legal frame tuples: common chirality, any private rotation per particle. -/
def LegalFrames {ι : Type} (frame : ι → LocalOrientation) : Prop := CommonChirality frame

theorem legalFrames_iff_chirality {ι : Type} (frame : ι → LocalOrientation) :
    MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.Chirality.meaning.holds frame ↔
      LegalFrames frame := Iff.rfl

/-- #788's fixed-frame admissibility at the orientation `chirality` is `LegalFrames`. -/
theorem frameAllowed_iff (P : MobilityMatters.Assemble.Matter.Amoebot.Parts)
    (hP : P.orientation =
      MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.Chirality.meaning)
    {ι : Type} (frame : ι → LocalOrientation) :
    MobilityMatters.Assemble.Matter.PersistentOrientation.FrameAllowed P frame ↔
      LegalFrames frame := by
  unfold MobilityMatters.Assemble.Matter.PersistentOrientation.FrameAllowed
  rw [hP]
  exact Iff.rfl

theorem constFrame_legal {ι : Type} (r : ZMod 6) :
    LegalFrames (fun _ : ι => (⟨r, false⟩ : LocalOrientation)) := fun _ => rfl

@[simp] theorem toGlobal_unflipped (r d : ZMod 6) :
    (⟨r, false⟩ : LocalOrientation).toGlobal d = r + d := rfl

theorem toGlobal_of_flip {o : LocalOrientation} (h : o.flip = false) (d : ZMod 6) :
    o.toGlobal d = o.rot + d := by
  simp [LocalOrientation.toGlobal, h]

/-- The particle at the far end of local port `d`, if any. -/
def neighbourAt (w : World) (frame : Particle w → LocalOrientation) (i : Particle w)
    (d : ZMod 6) : Option (Particle w) :=
  if h : i.val + dirVec ((frame i).toGlobal d) ∈ w.support then some ⟨_, h⟩ else none

/-- The port number of the other endpoint of port `d` (common chirality). -/
def reversePort (oi oj : LocalOrientation) (d : ZMod 6) : ZMod 6 := oi.rot + d + 3 - oj.rot

/-- The static local input: for each port, the other endpoint's port number if occupied. -/
def localInput (w : World) (frame : Particle w → LocalOrientation) (i : Particle w) :
    ZMod 6 → Option (ZMod 6) :=
  fun d => (neighbourAt w frame i d).map (fun j => reversePort (frame i) (frame j) d)

/-- The port is #144's head slot `(false, d)` of the contracted body. -/
theorem target_bodies (w : World) (frame : Particle w → LocalOrientation) (i : Particle w)
    (d : ZMod 6) :
    Ports.target (bodies w i) (frame i) (false, d) =
      some (i.val + dirVec ((frame i).toGlobal d)) := rfl

theorem neighbourAt_eq_some {w : World} {frame : Particle w → LocalOrientation}
    {i j : Particle w} {d : ZMod 6} :
    neighbourAt w frame i d = some j ↔ j.val = i.val + dirVec ((frame i).toGlobal d) := by
  unfold neighbourAt
  split_ifs with h
  · constructor
    · intro hj
      cases hj
      rfl
    · intro hj
      rw [Option.some.injEq]
      exact Subtype.ext hj.symm
  · constructor
    · intro hj
      cases hj
    · intro hj
      exact absurd (by rw [← hj]; exact j.property) h

/-- **Reciprocal ports**: the reverse port of an occupied port leads back. -/
theorem neighbourAt_reciprocal {w : World} {frame : Particle w → LocalOrientation}
    (hf : LegalFrames frame) {i j : Particle w} {d : ZMod 6}
    (h : neighbourAt w frame i d = some j) :
    neighbourAt w frame j (reversePort (frame i) (frame j) d) = some i := by
  rw [neighbourAt_eq_some] at h ⊢
  rw [toGlobal_of_flip (hf j), h, toGlobal_of_flip (hf i), reversePort,
    show (frame j).rot + ((frame i).rot + d + 3 - (frame j).rot) = ((frame i).rot + d) + 3 by
      ring, dirVec_add_three]
  abel

/-! ## 2. Programs: separate atomic reads and owner-only writes -/

/-- The primitive a particle selects: an atomic read of the selected ports' published registers
(the empty set is a private computation), or an atomic write of its own register. -/
inductive Action where
  | read (ports : Finset (ZMod 6))
  | write

def Action.isWrite : Action → Bool
  | .read _ => false
  | .write => true

/-- One anonymous constant-memory protocol for every start. -/
structure Program where
  nReg : ℕ
  nState : ℕ
  initReg : Fin nReg
  /-- uniform initialization from the static local input -/
  init : (ZMod 6 → Option (ZMod 6)) → Fin nState
  /-- the primitive selected by the private state -/
  next : Fin nState → Action
  /-- a read stores the sample: per port, unselected (`none`), empty, or the register read -/
  onRead : Fin nState → (ZMod 6 → Option (Option (Fin nReg))) → Fin nState
  /-- a write publishes from the private state only -/
  publish : Fin nState → Fin nReg × Fin nState
  /-- the final outcome: `none` unresolved, `some true` leader, `some false` follower -/
  output : Fin nState → Option Bool

/-- The effect of one activation on the actor's (register, state). -/
def Program.apply (P : Program) (s : Fin P.nState)
    (sample : Finset (ZMod 6) → ZMod 6 → Option (Option (Fin P.nReg))) (old : Fin P.nReg) :
    Fin P.nReg × Fin P.nState :=
  match P.next s with
  | .read ports => (old, P.onRead s (sample ports))
  | .write => P.publish s

theorem Program.apply_read {P : Program} {s : Fin P.nState}
    {sample : Finset (ZMod 6) → ZMod 6 → Option (Option (Fin P.nReg))} {old : Fin P.nReg}
    (h : (P.next s).isWrite = false) : (P.apply s sample old).1 = old := by
  unfold Program.apply
  cases hn : P.next s with
  | read ports => rfl
  | write => simp [hn, Action.isWrite] at h

theorem Program.apply_write {P : Program} {s : Fin P.nState}
    {sample : Finset (ZMod 6) → ZMod 6 → Option (Option (Fin P.nReg))} {old : Fin P.nReg}
    (h : (P.next s).isWrite = true) : P.apply s sample old = P.publish s := by
  unfold Program.apply
  cases hn : P.next s with
  | read ports => simp [hn, Action.isWrite] at h
  | write => rfl

/-- A configuration: published registers and private states. -/
@[ext] structure Conf (w : World) (P : Program) where
  reg : Particle w → Fin P.nReg
  st : Particle w → Fin P.nState

/-- What an atomic read of `ports` returns at configuration `c`. -/
def readResult (P : Program) (w : World) (frame : Particle w → LocalOrientation)
    (c : Conf w P) (i : Particle w) (ports : Finset (ZMod 6)) :
    ZMod 6 → Option (Option (Fin P.nReg)) :=
  fun d => if d ∈ ports then some ((neighbourAt w frame i d).map c.reg) else none

def outOf (P : Program) (w : World) (frame : Particle w → LocalOrientation) (c : Conf w P)
    (i : Particle w) : Fin P.nReg × Fin P.nState :=
  P.apply (c.st i) (readResult P w frame c i) (c.reg i)

/-- One activation of particle `i`. -/
def stepConf (P : Program) (w : World) (frame : Particle w → LocalOrientation) (c : Conf w P)
    (i : Particle w) : Conf w P :=
  ⟨Function.update c.reg i (outOf P w frame c i).1, Function.update c.st i (outOf P w frame c i).2⟩

def initConf (P : Program) (w : World) (frame : Particle w → LocalOrientation) : Conf w P :=
  ⟨fun _ => P.initReg, fun i => P.init (localInput w frame i)⟩

def runConf (P : Program) (w : World) (frame : Particle w → LocalOrientation)
    (actor : ℕ → Particle w) : ℕ → Conf w P
  | 0 => initConf P w frame
  | t + 1 => stepConf P w frame (runConf P w frame actor t) (actor t)

/-- Owner-only writes: an activation changes no other particle's register or state. -/
theorem stepConf_reg_ne {P : Program} {w : World} {frame : Particle w → LocalOrientation}
    (c : Conf w P) {i j : Particle w} (h : j ≠ i) :
    (stepConf P w frame c i).reg j = c.reg j ∧ (stepConf P w frame c i).st j = c.st j :=
  ⟨Function.update_of_ne h _ _, Function.update_of_ne h _ _⟩

/-- A read has no public effect. -/
theorem stepConf_reg_of_read {P : Program} {w : World} {frame : Particle w → LocalOrientation}
    (c : Conf w P) (i : Particle w) (h : (P.next (c.st i)).isWrite = false) :
    (stepConf P w frame c i).reg = c.reg := by
  funext j
  show Function.update c.reg i (outOf P w frame c i).1 j = c.reg j
  rw [Function.update_apply]
  split_ifs with hj
  · subst hj
    exact Program.apply_read h
  · rfl

/-! ## 3. The weak fair scheduler and activation epochs -/

def ServiceFair {ι : Type} (actor : ℕ → ι) : Prop := ∀ i T, ∃ t, T ≤ t ∧ actor t = i

structure Admitted (w : World) (frame : Particle w → LocalOrientation)
    (actor : ℕ → Particle w) : Prop where
  legal : LegalFrames frame
  fair : ServiceFair actor

/-- The outcome of every node of the support at time `t`. -/
def outcomeOf (P : Program) (w : World) (frame : Particle w → LocalOrientation)
    (actor : ℕ → Particle w) : ℕ → Node → Option Bool :=
  fun t x => if h : x ∈ w.support then P.output ((runConf P w frame actor t).st ⟨x, h⟩) else none

theorem outcomeOf_particle (P : Program) (w : World) (frame : Particle w → LocalOrientation)
    (actor : ℕ → Particle w) (t : ℕ) (j : Particle w) :
    outcomeOf P w frame actor t j.val = P.output ((runConf P w frame actor t).st j) := by
  unfold outcomeOf
  rw [dite_eq_left j.2]

/-- Every particle is serviced in `[a, b)`. -/
def ServicedIn {ι : Type} (actor : ℕ → ι) (a b : ℕ) : Prop :=
  ∀ i, ∃ t, a ≤ t ∧ t < b ∧ actor t = i

theorem exists_servicedIn {ι : Type} [Fintype ι] {actor : ℕ → ι} (hf : ServiceFair actor)
    (a : ℕ) : ∃ b, a < b ∧ ServicedIn actor a b := by
  choose f hf1 hf2 using fun i => hf i a
  refine ⟨Finset.univ.sup f + a + 1, by omega, fun i => ⟨f i, hf1 i, ?_, hf2 i⟩⟩
  have := Finset.le_sup (f := f) (Finset.mem_univ i)
  omega

open Classical in
/-- The end of the epoch starting at `a`: the least later time by which all were serviced. -/
noncomputable def nextBoundary {ι : Type} [Fintype ι] {actor : ℕ → ι} (hf : ServiceFair actor)
    (a : ℕ) : ℕ :=
  Nat.find (exists_servicedIn hf a)

/-- Epoch boundaries: `0`, then each next boundary (p. 2). -/
noncomputable def boundary {ι : Type} [Fintype ι] {actor : ℕ → ι} (hf : ServiceFair actor) :
    ℕ → ℕ
  | 0 => 0
  | e + 1 => nextBoundary hf (boundary hf e)

open Classical in
theorem boundary_spec {ι : Type} [Fintype ι] {actor : ℕ → ι} (hf : ServiceFair actor) (e : ℕ) :
    boundary hf e < boundary hf (e + 1) ∧
      ServicedIn actor (boundary hf e) (boundary hf (e + 1)) :=
  Nat.find_spec (exists_servicedIn hf (boundary hf e))

open Classical in
theorem boundary_least {ι : Type} [Fintype ι] {actor : ℕ → ι} (hf : ServiceFair actor) (e b : ℕ)
    (hb : b < boundary hf (e + 1)) :
    ¬ (boundary hf e < b ∧ ServicedIn actor (boundary hf e) b) :=
  Nat.find_min (exists_servicedIn hf (boundary hf e)) hb

/-! ## 4. Goals and models -/

/-- Upper reading: every admitted run reaches `Bazzi.Goal`. -/
def UpperSolves (P : Program) (w : World) : Prop :=
  ∀ frame actor, Admitted w frame actor → Bazzi.Goal w.support (outcomeOf P w frame actor)

/-- A uniform bound of `m` epochs over all admitted runs. -/
def EpochBound (P : Program) (w : World) (m : ℕ) : Prop :=
  ∀ frame actor (h : Admitted w frame actor),
    Bazzi.GoalAt w.support (outcomeOf P w frame actor) (boundary h.fair m)

open Classical in
noncomputable def epochTime (P : Program) (w : World) : ℕ :=
  if h : ∃ m, EpochBound P w m then Nat.find h else 0

/-- Lower reading: the `k`-orbit goal off the symmetric class, and on a start of symmetricity
`k > 1` a stable nonempty set of fewer than `k` leaders, with that very `k`. -/
def LowerGoal (S : Finset Node) (outcome : ℕ → Node → Option Bool) : Prop :=
  (Bazzi.Symmetricity 1 S → Bazzi.Goal S outcome) ∧
    ∀ k, 1 < k → Bazzi.Symmetricity k S → Bazzi.FewerGoal k S outcome

def LowerSolves (P : Program) (w : World) : Prop :=
  ∀ frame actor, Admitted w frame actor → LowerGoal w.support (outcomeOf P w frame actor)

/-- The §5.3 class: starts of symmetricity `k > 1`. -/
def SymmetricStart (w : World) : Prop := ∃ k, 1 < k ∧ Bazzi.Symmetricity k w.support

/-- The upper model (the quadratic-time row). -/
noncomputable def upperModel (asm : Assumptions) : Model where
  assumptions := asm
  World := World
  Algo := Program
  goal P w := UpperSolves P w
  Solves P w := UpperSolves P w
  team w := w.support.card
  size w := w.support.card
  edges _ := 0
  degree _ := 6
  agents _ := 0
  colours P := P.nReg
  bits P _ := Nat.clog 2 (P.nReg * P.nState)
  time P w := epochTime P w
  timeBounded P w := ∃ m, EpochBound P w m
  teamAt _ w := w.support.card

/-- The lower model (the §5.3 row). -/
noncomputable def lowerModel (asm : Assumptions) : Model where
  assumptions := asm
  World := World
  Algo := Program
  goal P w := LowerSolves P w
  Solves P w := LowerSolves P w
  team w := w.support.card
  size w := w.support.card
  edges _ := 0
  degree _ := 6
  agents _ := 0
  colours P := P.nReg
  bits P _ := Nat.clog 2 (P.nReg * P.nState)
  time _ _ := 0
  timeBounded _ _ := False
  teamAt _ w := w.support.card

/-! ## 5. The read-all/write-all epoch execution (§5.3) -/

section Epochs

variable {P : Program} {w : World} {frame : Particle w → LocalOrientation}

def isWriter (P : Program) (w : World) (c : Conf w P) (i : Particle w) : Bool :=
  (P.next (c.st i)).isWrite

/-- All particles apply their selected primitive to the same frozen configuration. -/
def syncStep (P : Program) (w : World) (frame : Particle w → LocalOrientation) (c : Conf w P) :
    Conf w P :=
  ⟨fun i => (outOf P w frame c i).1, fun i => (outOf P w frame c i).2⟩

/-- The particles of `A` have applied their frozen update. -/
def partialSync (P : Program) (w : World) (frame : Particle w → LocalOrientation) (c : Conf w P)
    (A : Finset (Particle w)) : Conf w P :=
  ⟨fun i => if i ∈ A then (outOf P w frame c i).1 else c.reg i,
    fun i => if i ∈ A then (outOf P w frame c i).2 else c.st i⟩

theorem step_partialSync {c : Conf w P} {A : Finset (Particle w)} {i : Particle w} (hi : i ∉ A)
    (hord : ∀ j ∈ A, isWriter P w c j = true → isWriter P w c i = true) :
    stepConf P w frame (partialSync P w frame c A) i = partialSync P w frame c (insert i A) := by
  have hst : (partialSync P w frame c A).st i = c.st i := ite_eq_right hi
  have hreg : (partialSync P w frame c A).reg i = c.reg i := ite_eq_right hi
  have hout : outOf P w frame (partialSync P w frame c A) i = outOf P w frame c i := by
    unfold outOf
    rw [hst, hreg]
    cases hw : isWriter P w c i
    · have hregs : (partialSync P w frame c A).reg = c.reg := by
        funext j
        show (if j ∈ A then (outOf P w frame c j).1 else c.reg j) = c.reg j
        split_ifs with hj
        · have hjr : isWriter P w c j = false := by
            cases hj' : isWriter P w c j
            · rfl
            · have := hord j hj hj'
              rw [hw] at this
              cases this
          exact Program.apply_read hjr
        · rfl
      have hr : readResult P w frame (partialSync P w frame c A) i = readResult P w frame c i := by
        funext ports d
        simp only [readResult, hregs]
      rw [hr]
    · rw [Program.apply_write hw, Program.apply_write hw]
  apply Conf.ext <;> funext j
  · show Function.update (partialSync P w frame c A).reg i
      (outOf P w frame (partialSync P w frame c A) i).1 j = _
    rw [hout, Function.update_apply]
    by_cases hji : j = i
    · subst hji
      simp [partialSync]
    · simp [partialSync, hji]
  · show Function.update (partialSync P w frame c A).st i
      (outOf P w frame (partialSync P w frame c A) i).2 j = _
    rw [hout, Function.update_apply]
    by_cases hji : j = i
    · subst hji
      simp [partialSync]
    · simp [partialSync, hji]

theorem foldl_partialSync (c : Conf w P) :
    ∀ (l : List (Particle w)) (A : Finset (Particle w)), l.Nodup → (∀ i ∈ l, i ∉ A) →
      (∀ j ∈ A, isWriter P w c j = true → ∀ i ∈ l, isWriter P w c i = true) →
      l.Pairwise (fun a b => isWriter P w c a = true → isWriter P w c b = true) →
      l.foldl (stepConf P w frame) (partialSync P w frame c A) =
        partialSync P w frame c (A ∪ l.toFinset)
  | [], A, _, _, _, _ => by simp
  | i :: l, A, hnd, hdis, hA, hpw => by
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hpw
    rw [List.foldl_cons,
      step_partialSync (hdis i (by simp)) (fun j hj hw => hA j hj hw i (by simp))]
    rw [foldl_partialSync c l (insert i A) hnd.2
      (fun a ha haA => by
        rcases Finset.mem_insert.mp haA with rfl | haA
        · exact hnd.1 ha
        · exact hdis a (by simp [ha]) haA)
      (fun j hj hw a ha => by
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hpw.1 a ha hw
        · exact hA j hj hw a (by simp [ha]))
      hpw.2]
    congr 1
    ext x
    simp

theorem pairwise_of_mem {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, ∀ b ∈ l, R a b) → l.Pairwise R
  | [], _ => List.Pairwise.nil
  | a :: l, h => List.Pairwise.cons (fun b hb => h a (by simp) b (by simp [hb]))
      (pairwise_of_mem (fun x hx y hy => h x (by simp [hx]) y (by simp [hy])))

/-- The service order of an epoch: the readers, then the writers. -/
noncomputable def order (P : Program) (w : World) (c : Conf w P) : List (Particle w) :=
  (Finset.univ.filter (fun i => isWriter P w c i = false)).toList ++
    (Finset.univ.filter (fun i => ¬ isWriter P w c i = false)).toList

theorem order_mem (P : Program) (w : World) (c : Conf w P) (i : Particle w) :
    i ∈ order P w c := by
  unfold order
  rw [List.mem_append, Finset.mem_toList, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_filter]
  by_cases h : isWriter P w c i = false
  · exact Or.inl ⟨Finset.mem_univ _, h⟩
  · exact Or.inr ⟨Finset.mem_univ _, h⟩

theorem order_length (P : Program) (w : World) (c : Conf w P) :
    (order P w c).length = Fintype.card (Particle w) := by
  unfold order
  rw [List.length_append, Finset.length_toList, Finset.length_toList,
    Finset.card_filter_add_card_filter_not, Finset.card_univ]

theorem order_nodup (P : Program) (w : World) (c : Conf w P) : (order P w c).Nodup := by
  unfold order
  refine List.Nodup.append (Finset.nodup_toList _) (Finset.nodup_toList _) ?_
  intro a h1 h2
  rw [Finset.mem_toList, Finset.mem_filter] at h1 h2
  exact h2.2 h1.2

theorem order_pairwise (P : Program) (w : World) (c : Conf w P) :
    (order P w c).Pairwise (fun a b => isWriter P w c a = true → isWriter P w c b = true) := by
  unfold order
  have hw : ∀ b ∈ (Finset.univ.filter (fun i => ¬ isWriter P w c i = false)).toList,
      isWriter P w c b = true := by
    intro b hb
    rw [Finset.mem_toList, Finset.mem_filter] at hb
    simpa using hb.2
  rw [List.pairwise_append]
  refine ⟨pairwise_of_mem ?_, pairwise_of_mem (fun a _ b hb _ => hw b hb),
    fun a _ b hb _ => hw b hb⟩
  intro a ha b _ haw
  rw [Finset.mem_toList, Finset.mem_filter] at ha
  rw [ha.2] at haw
  cases haw

theorem partialSync_empty (c : Conf w P) : partialSync P w frame c ∅ = c := by
  ext j <;> simp [partialSync]

theorem foldl_order (c : Conf w P) :
    (order P w c).foldl (stepConf P w frame) c = syncStep P w frame c := by
  have h := foldl_partialSync (frame := frame) c (order P w c) ∅ (order_nodup P w c)
    (fun _ _ h => absurd h (Finset.notMem_empty _)) (fun _ h => absurd h (Finset.notMem_empty _))
    (order_pairwise P w c)
  rw [partialSync_empty] at h
  rw [h]
  ext j <;> simp [partialSync, syncStep, order_mem]

/-- The boundary configurations of the epoch execution. -/
noncomputable def epochConf (P : Program) (w : World) (frame : Particle w → LocalOrientation)
    (m : ℕ) : Conf w P :=
  (syncStep P w frame)^[m] (initConf P w frame)

/-- The adversarial epoch schedule: epoch `m` occupies `[m n, (m + 1) n)` and services each
particle once, the readers of `epochConf m` first, then its writers. -/
noncomputable def epochActor (P : Program) (w : World) (frame : Particle w → LocalOrientation)
    (t : ℕ) : Particle w :=
  ((order P w (epochConf P w frame (t / Fintype.card (Particle w))))[t %
    Fintype.card (Particle w)]?).getD (anyParticle w)

theorem epochActor_at (m j : ℕ) (hj : j < (order P w (epochConf P w frame m)).length) :
    epochActor P w frame (m * Fintype.card (Particle w) + j) =
      (order P w (epochConf P w frame m))[j] := by
  have hjn : j < Fintype.card (Particle w) := by rwa [order_length] at hj
  have hpos := card_pos w
  have hdiv : (m * Fintype.card (Particle w) + j) / Fintype.card (Particle w) = m := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hjn, zero_add]
  have hmod : (m * Fintype.card (Particle w) + j) % Fintype.card (Particle w) = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjn]
  unfold epochActor
  rw [hdiv, hmod, List.getElem?_eq_getElem hj, Option.getD_some]

/-- **The phase-end invariant**: at every epoch boundary the run is the frozen update. -/
theorem runConf_epoch (P : Program) (w : World) (frame : Particle w → LocalOrientation) (m : ℕ) :
    runConf P w frame (epochActor P w frame) (m * Fintype.card (Particle w)) =
      epochConf P w frame m := by
  induction m with
  | zero => simp [runConf, epochConf]
  | succ m ih =>
    have inner : ∀ j, j ≤ Fintype.card (Particle w) →
        runConf P w frame (epochActor P w frame) (m * Fintype.card (Particle w) + j) =
          ((order P w (epochConf P w frame m)).take j).foldl (stepConf P w frame)
            (epochConf P w frame m) := by
      intro j hj
      induction j with
      | zero => simpa using ih
      | succ j ihj =>
        have hlen : j < (order P w (epochConf P w frame m)).length := by
          rw [order_length]; omega
        show stepConf P w frame
            (runConf P w frame (epochActor P w frame) (m * Fintype.card (Particle w) + j))
            (epochActor P w frame (m * Fintype.card (Particle w) + j)) = _
        rw [ihj (by omega), epochActor_at m j hlen, List.take_add_one,
          List.getElem?_eq_getElem hlen, Option.toList_some, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
    rw [show (m + 1) * Fintype.card (Particle w) =
        m * Fintype.card (Particle w) + Fintype.card (Particle w) by ring,
      inner _ le_rfl, List.take_of_length_le (by rw [order_length]), foldl_order,
      epochConf, epochConf, Function.iterate_succ_apply']

theorem epochActor_servicedIn (P : Program) (w : World) (frame : Particle w → LocalOrientation)
    (m : ℕ) :
    ServicedIn (epochActor P w frame) (m * Fintype.card (Particle w))
      ((m + 1) * Fintype.card (Particle w)) := by
  intro i
  obtain ⟨j, hj, hji⟩ := List.getElem_of_mem (order_mem P w (epochConf P w frame m) i)
  have hjn : j < Fintype.card (Particle w) := by rwa [order_length] at hj
  refine ⟨m * Fintype.card (Particle w) + j, by omega, by rw [Nat.add_mul]; omega, ?_⟩
  rw [epochActor_at m j hj, hji]

/-- **Admission**: the epoch execution is an admitted fair run, for every program, start and
legal frame tuple; in particular admitted runs exist. -/
theorem epochActor_admitted (P : Program) (w : World) (frame : Particle w → LocalOrientation)
    (hf : LegalFrames frame) : Admitted w frame (epochActor P w frame) := by
  refine ⟨hf, fun i T => ?_⟩
  obtain ⟨t, h1, -, h3⟩ := epochActor_servicedIn P w frame T i
  exact ⟨t, le_trans (Nat.le_mul_of_pos_right T (card_pos w)) h1, h3⟩

end Epochs

/-! ## 6. Equivariant frames (§5.3) -/

section Equivariant

open Bazzi

theorem rotate60_add (a b : Node) : rotate60 (a + b) = rotate60 a + rotate60 b := by
  ext <;> simp [rotate60] <;> ring

theorem iterate_rotate60_add (n : ℕ) (a b : Node) :
    rotate60^[n] (a + b) = rotate60^[n] a + rotate60^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, rotate60_add, ih]

theorem rotate60_dirVec : ∀ d : ZMod 6, rotate60 (dirVec d) = dirVec (d + 1) := by decide

theorem iterate_rotate60_dirVec (n : ℕ) (d : ZMod 6) :
    rotate60^[n] (dirVec d) = dirVec (d + n) := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, rotate60_dirVec, ih]
    congr 1
    push_cast
    ring

theorem dirVec_injective : ∀ a b : ZMod 6, dirVec a = dirVec b → a = b := by decide

variable {k : ℕ} {S : Finset Node} {g : Node → Node}

theorem iterate_affine {tn : ℕ} (hg : ∀ x v, g (x + v) = g x + rotate60^[tn] v) (n : ℕ)
    (x v : Node) : g^[n] (x + v) = g^[n] x + rotate60^[n * tn] v := by
  induction n generalizing x v with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hg,
      ← Function.iterate_add_apply, show (n + 1) * tn = tn + n * tn by ring]

theorem affine_of (h : StartRotation k S g) :
    ∃ tn : ℕ, ∀ x v, g (x + v) = g x + rotate60^[tn] v := by
  obtain ⟨turn, offset, rfl⟩ := h.affine
  exact ⟨turn.val, fun x v => by simp only [iterate_rotate60_add, add_assoc]⟩

theorem k_pos (h : StartRotation k S g) : 0 < k := by
  rcases h.supportedOrder with h1 | h1 | h1 | h1 <;> omega

/-- The linear part of the rotation has period dividing `k`: `k · turn ≡ 0 (mod 6)`. -/
theorem turn_period (h : StartRotation k S g) {tn : ℕ}
    (hg : ∀ x v, g (x + v) = g x + rotate60^[tn] v) : ((k * tn : ℕ) : ZMod 6) = 0 := by
  have h1 := iterate_affine hg k 0 (dirVec 0)
  rw [h.period, iterate_rotate60_dirVec] at h1
  simp only [id_eq, zero_add] at h1
  exact (dirVec_injective _ _ h1).symm

theorem iterate_mul_period (h : StartRotation k S g) (a : ℕ) (x : Node) : g^[k * a] x = x := by
  rw [Function.iterate_mul, h.period, Function.iterate_id]
  rfl

theorem iterate_mod (h : StartRotation k S g) (j : ℕ) (x : Node) : g^[j] x = g^[j % k] x := by
  conv_lhs => rw [← Nat.mod_add_div j k]
  rw [Function.iterate_add_apply, iterate_mul_period h]

theorem iterate_mem (h : StartRotation k S g) {x : Node} (hx : x ∈ S) (j : ℕ) : g^[j] x ∈ S := by
  induction j with
  | zero => exact hx
  | succ j ih => rw [Function.iterate_succ_apply']; exact h.preserves _ ih

theorem mem_of_g_mem (h : StartRotation k S g) {y : Node} (hy : g y ∈ S) : y ∈ S := by
  have : g^[k - 1] (g y) = y := by
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel (k_pos h)]
    exact congrFun h.period y
  rw [← this]
  exact iterate_mem h hy _

open Classical in
/-- The occupied part of the `g`-orbit of `x`. -/
noncomputable def orbitIn (S : Finset Node) (g : Node → Node) (x : Node) : Finset Node :=
  S.filter (fun y => ∃ j, g^[j] x = y)

theorem mem_orbitIn {x y : Node} : y ∈ orbitIn S g x ↔ y ∈ S ∧ ∃ j, g^[j] x = y := by
  classical
  unfold orbitIn
  exact Finset.mem_filter

theorem orbitIn_g (h : StartRotation k S g) (x : Node) : orbitIn S g (g x) = orbitIn S g x := by
  ext y
  simp only [mem_orbitIn]
  constructor
  · rintro ⟨hy, j, rfl⟩
    exact ⟨hy, j + 1, Function.iterate_succ_apply g j x⟩
  · rintro ⟨hy, j, rfl⟩
    refine ⟨hy, j + (k - 1), ?_⟩
    have hk := k_pos h
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one,
      show j + (k - 1) + 1 = j + k by omega, Function.iterate_add_apply]
    exact congrArg _ (congrFun h.period x)

/-- A choice of one element of a finite set. -/
noncomputable def pick (s : Finset Node) : Node := if h : s.Nonempty then h.choose else 0

/-- The representative of the orbit of `x`, the same along the orbit. -/
noncomputable def rep (S : Finset Node) (g : Node → Node) (x : Node) : Node :=
  pick (orbitIn S g x)

theorem rep_mem {x : Node} (hx : x ∈ S) : rep S g x ∈ orbitIn S g x := by
  have hne : (orbitIn S g x).Nonempty := ⟨x, mem_orbitIn.2 ⟨hx, 0, rfl⟩⟩
  unfold rep pick
  rw [dite_eq_left hne]
  exact hne.choose_spec

theorem rep_g (h : StartRotation k S g) (x : Node) : rep S g (g x) = rep S g x := by
  unfold rep
  rw [orbitIn_g h]

theorem rep_in {x : Node} (hx : x ∈ S) : rep S g x ∈ S := (mem_orbitIn.1 (rep_mem hx)).1

theorem rep_reaches (h : StartRotation k S g) {x : Node} (hx : x ∈ S) :
    ∃ j, g^[j] (rep S g x) = x := by
  obtain ⟨-, a, ha⟩ := mem_orbitIn.1 (rep_mem (g := g) hx)
  refine ⟨(k - 1) * a, ?_⟩
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (k_pos h).ne'
  rw [← ha, ← Function.iterate_add_apply,
    show (k - 1) * a + a = k * a by rw [hk', Nat.succ_sub_one, Nat.succ_mul],
    iterate_mul_period h]

open Classical in
/-- The position of `x` along its orbit, counted from the representative. -/
noncomputable def rotIndex (S : Finset Node) (g : Node → Node) (x : Node) : ℕ :=
  if hx : ∃ j, g^[j] (rep S g x) = x then hx.choose else 0

theorem rotIndex_spec (h : StartRotation k S g) {x : Node} (hx : x ∈ S) :
    g^[rotIndex S g x] (rep S g x) = x := by
  have hr := rep_reaches h hx
  unfold rotIndex
  rw [dite_eq_left hr]
  exact hr.choose_spec

theorem cast_mod_mul {k tn : ℕ} (hkt : ((k * tn : ℕ) : ZMod 6) = 0) (j : ℕ) :
    (j : ZMod 6) * tn = ((j % k : ℕ) : ZMod 6) * tn := by
  have e : (j : ZMod 6) = ((j % k : ℕ) : ZMod 6) + ((j / k : ℕ) : ZMod 6) * (k : ZMod 6) := by
    have := Nat.mod_add_div j k
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mul_comm, this]
  push_cast at hkt
  rw [e, add_mul, mul_assoc, hkt, mul_zero, add_zero]

theorem rotIndex_mul (h : StartRotation k S g) {tn : ℕ} (hkt : ((k * tn : ℕ) : ZMod 6) = 0)
    {x : Node} (hx : x ∈ S) {j : ℕ} (hj : g^[j] (rep S g x) = x) :
    (rotIndex S g x : ZMod 6) * tn = (j : ZMod 6) * tn := by
  have hr := rep_in (g := g) hx
  have h0 := rotIndex_spec h hx
  rw [iterate_mod h] at h0 hj
  have hk := k_pos h
  have heq : (⟨rotIndex S g x % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨j % k, Nat.mod_lt _ hk⟩ :=
    h.free _ hr (h0.trans hj.symm)
  rw [cast_mod_mul hkt (rotIndex S g x), cast_mod_mul hkt j]
  rw [Fin.mk.injEq] at heq
  rw [heq]

/-- The frames of the §5.3 construction: offset `j · turn` at the `j`-th orbit point. -/
noncomputable def equivFrame (w : World) (g : Node → Node) (tn : ℕ) :
    Particle w → LocalOrientation :=
  fun i => ⟨(rotIndex w.support g i.val : ZMod 6) * tn, false⟩

/-- The rotation as a permutation of the particles. -/
def turnParticle {w : World} (h : StartRotation k w.support g) (i : Particle w) : Particle w :=
  ⟨g i.val, h.preserves _ i.2⟩

theorem equivFrame_rot {w : World} (h : StartRotation k w.support g) {tn : ℕ}
    (hkt : ((k * tn : ℕ) : ZMod 6) = 0) (i : Particle w) :
    (equivFrame w g tn (turnParticle h i)).rot = (equivFrame w g tn i).rot + tn := by
  show (rotIndex w.support g (g i.val) : ZMod 6) * tn =
    (rotIndex w.support g i.val : ZMod 6) * tn + tn
  have hspec := rotIndex_spec h i.2
  have hj : g^[rotIndex w.support g i.val + 1] (rep w.support g (g i.val)) = g i.val := by
    rw [rep_g h, Function.iterate_succ_apply', hspec]
  rw [rotIndex_mul h hkt (h.preserves _ i.2) hj]
  push_cast
  ring

/-- **The equivariant port assignment** (§5.3): for every free rotation `g` of the start there
is a legal frame tuple with `frame (g x) = rotate (frame x) g`, and `g` then maps the occupied
ports of each particle to those of its image with the same local labels. -/
theorem equivariant_setup {w : World} (h : StartRotation k w.support g) :
    ∃ (frame : Particle w → LocalOrientation) (gP : Particle w → Particle w) (tn : ℕ),
      LegalFrames frame ∧ (∀ i, (gP i).val = g i.val) ∧
      (∀ i, (frame (gP i)).rot = (frame i).rot + tn) ∧
      ∀ i d, neighbourAt w frame (gP i) d = (neighbourAt w frame i d).map gP := by
  obtain ⟨tn, hg⟩ := affine_of h
  have hkt := turn_period h hg
  refine ⟨equivFrame w g tn, turnParticle h, tn, fun _ => rfl, fun _ => rfl,
    equivFrame_rot h hkt, ?_⟩
  intro i d
  have hpos : (turnParticle h i).val + dirVec ((equivFrame w g tn (turnParticle h i)).toGlobal d) =
      g (i.val + dirVec ((equivFrame w g tn i).toGlobal d)) := by
    rw [toGlobal_of_flip rfl, toGlobal_of_flip rfl, equivFrame_rot h hkt, hg,
      iterate_rotate60_dirVec]
    show g i.val + _ = g i.val + _
    congr 2
    ring
  unfold neighbourAt
  by_cases hm : i.val + dirVec ((equivFrame w g tn i).toGlobal d) ∈ w.support
  · have hm' : (turnParticle h i).val +
        dirVec ((equivFrame w g tn (turnParticle h i)).toGlobal d) ∈ w.support := by
      rw [hpos]; exact h.preserves _ hm
    rw [dite_eq_left hm', dite_eq_left hm]
    show some _ = some _
    congr 1
    exact Subtype.ext hpos
  · have hm' : (turnParticle h i).val +
        dirVec ((equivFrame w g tn (turnParticle h i)).toGlobal d) ∉ w.support := by
      rw [hpos]; exact fun h' => hm (mem_of_g_mem h h')
    rw [dite_eq_right hm', dite_eq_right hm]
    rfl

end Equivariant

/-! ## 7. The §5.3 impossibility -/

section Lower

variable {P : Program} {w : World} {frame : Particle w → LocalOrientation}

theorem localInput_equivariant {gP : Particle w → Particle w} {tn : ℕ}
    (hrot : ∀ i, (frame (gP i)).rot = (frame i).rot + tn)
    (hnb : ∀ i d, neighbourAt w frame (gP i) d = (neighbourAt w frame i d).map gP)
    (i : Particle w) : localInput w frame (gP i) = localInput w frame i := by
  funext d
  unfold localInput
  rw [hnb]
  cases neighbourAt w frame i d with
  | none => rfl
  | some j =>
    show some (reversePort (frame (gP i)) (frame (gP j)) d) =
      some (reversePort (frame i) (frame j) d)
    rw [reversePort, reversePort, hrot, hrot]
    congr 1
    ring

/-- States and registers agree along the rotation. -/
def OrbitInvariant (gP : Particle w → Particle w) (c : Conf w P) : Prop :=
  ∀ i, c.st (gP i) = c.st i ∧ c.reg (gP i) = c.reg i

theorem syncStep_invariant {gP : Particle w → Particle w}
    (hnb : ∀ i d, neighbourAt w frame (gP i) d = (neighbourAt w frame i d).map gP)
    {c : Conf w P} (hc : OrbitInvariant gP c) : OrbitInvariant gP (syncStep P w frame c) := by
  have hreg : ∀ j, c.reg (gP j) = c.reg j := fun j => (hc j).2
  have hout : ∀ i, outOf P w frame c (gP i) = outOf P w frame c i := by
    intro i
    have hr : readResult P w frame c (gP i) = readResult P w frame c i := by
      funext ports d
      unfold readResult
      rw [hnb]
      cases neighbourAt w frame i d <;> simp [hreg]
    unfold outOf
    rw [(hc i).1, (hc i).2, hr]
  intro i
  exact ⟨congrArg Prod.snd (hout i), congrArg Prod.fst (hout i)⟩

theorem epochConf_invariant {gP : Particle w → Particle w} {tn : ℕ}
    (hrot : ∀ i, (frame (gP i)).rot = (frame i).rot + tn)
    (hnb : ∀ i d, neighbourAt w frame (gP i) d = (neighbourAt w frame i d).map gP) (m : ℕ) :
    OrbitInvariant gP (epochConf P w frame m) := by
  induction m with
  | zero =>
    intro i
    exact ⟨congrArg P.init (localInput_equivariant hrot hnb i), rfl⟩
  | succ m ih =>
    unfold epochConf
    rw [Function.iterate_succ_apply']
    exact syncStep_invariant hnb ih

theorem invariant_iterate {gP : Particle w → Particle w} {c : Conf w P}
    (hc : OrbitInvariant gP c) (j : ℕ) (i : Particle w) : c.st (gP^[j] i) = c.st i := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', (hc _).1, ih]

theorem iterate_val {g : Node → Node} {gP : Particle w → Particle w}
    (hgP : ∀ i, (gP i).val = g i.val) (j : ℕ) (i : Particle w) :
    (gP^[j] i).val = g^[j] i.val := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hgP, ih]

/-- **[Bazzi2019Stationary] §5.3** (p. 14): on a start of symmetricity `k > 1`, every program
has an admitted fair run (equivariant frames, the read-all/write-all epoch schedule) in which no
stable nonempty set of fewer than `k` leaders appears. -/
theorem lower_impossible (P : Program) (w : World) (hs : SymmetricStart w) : ¬ LowerSolves P w := by
  obtain ⟨k, hk, hsym⟩ := hs
  obtain ⟨⟨g, h⟩, -⟩ := id hsym
  obtain ⟨frame, gP, tn, hlegal, hgP, hrot, hnb⟩ := equivariant_setup h
  intro hsolve
  obtain ⟨T, L, hLS, ⟨x, hx⟩, hcard, hstable⟩ :=
    (hsolve frame _ (epochActor_admitted P w frame hlegal)).2 k hk hsym
  have hinv : OrbitInvariant gP (epochConf P w frame T) := epochConf_invariant hrot hnb T
  have hrun := runConf_epoch P w frame T
  have hT : T ≤ T * Fintype.card (Particle w) := Nat.le_mul_of_pos_right T (card_pos w)
  have hxS : x ∈ w.support := hLS hx
  have hmark := (hstable _ hT x hxS).2 hx
  have e : outcomeOf P w frame (epochActor P w frame) (T * Fintype.card (Particle w)) x =
      P.output ((epochConf P w frame T).st ⟨x, hxS⟩) := by
    rw [← hrun]
    exact outcomeOf_particle P w frame _ _ ⟨x, hxS⟩
  rw [e] at hmark
  have key : ∀ j : Particle w,
      (epochConf P w frame T).st j = (epochConf P w frame T).st ⟨x, hxS⟩ → j.val ∈ L := by
    intro j hj
    apply (hstable _ hT j.val j.2).1
    rw [outcomeOf_particle, hrun, hj]
    exact hmark
  have hsub : h.orbit ⟨x, hxS⟩ ⊆ L := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hy
    show g^[i.val] x ∈ L
    rw [← iterate_val hgP i.val ⟨x, hxS⟩]
    exact key _ (invariant_iterate hinv _ _)
  have := Finset.card_le_card hsub
  rw [Bazzi.StartRotation.card_orbit] at this
  omega

/-- The §5.3 row on the lower model: no program meets the lower goal on the symmetric class. -/
theorem lowerModel_questionOn (asm : Assumptions) :
    QuestionOn (lowerModel asm) SymmetricStart .finite .finite .finite .finite := by
  rintro ⟨alg, -, -, -, -, ⟨w, -, hw⟩, hsolves⟩
  exact lower_impossible alg w hw (hsolves w trivial hw)

end Lower

/-! ## 8. Sanity checks -/

section Checks

open Bazzi

def west : Node := (0, 0)
def east : Node := (1, 0)
def pairSupport : Finset Node := {west, east}

theorem pair_connected : ConnectedShape (↑pairSupport : Set Node) := by
  let c : (↑pairSupport : Set Node) := ⟨west, by simp [pairSupport]⟩
  have reach (v : (↑pairSupport : Set Node)) :
      (induced (↑pairSupport : Set Node)).Reachable c v := by
    obtain ⟨x, hx⟩ := v
    have hx' : x = west ∨ x = east := by simpa [pairSupport] using hx
    rcases hx' with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ⟨0, rfl⟩
  exact { preconnected := fun x y => (reach x).symm.trans (reach y), nonempty := ⟨c⟩ }

/-- Two adjacent contracted particles. -/
def pairWorld : World := ⟨pairSupport, ⟨west, by simp [pairSupport]⟩, pair_connected⟩

/-- The half-turn about the midpoint of the edge. -/
def halfTurn (x : Node) : Node := (1 - x.1, -x.2)

theorem pair_halfTurn : StartRotation 2 pairSupport halfTurn where
  supportedOrder := Or.inr (Or.inl rfl)
  nonempty := ⟨west, by decide⟩
  affine := by
    refine ⟨3, east, ?_⟩
    funext x
    change halfTurn x = east + rotate60 (rotate60 (rotate60 x))
    simp [halfTurn, east, rotate60, Prod.ext_iff]
    omega
  period := by
    funext x
    change halfTurn (halfTurn x) = x
    simp [halfTurn]
  preserves := by
    intro x hx
    rcases (show x = west ∨ x = east by simpa [pairSupport] using hx) with rfl | rfl <;> decide
  free := by
    intro x hx
    rcases (show x = west ∨ x = east by simpa [pairSupport] using hx) with rfl | rfl
    · exact (by decide : ∀ i j : Fin 2, halfTurn^[i.val] west = halfTurn^[j.val] west → i = j)
    · exact (by decide : ∀ i j : Fin 2, halfTurn^[i.val] east = halfTurn^[j.val] east → i = j)

theorem pair_symmetricity : Symmetricity 2 pairSupport := by
  refine ⟨⟨halfTurn, pair_halfTurn⟩, ?_⟩
  rintro j ⟨g, h⟩
  obtain ⟨x, hx⟩ := h.nonempty
  simpa [show pairSupport.card = 2 by decide] using Finset.card_le_card (h.orbit_subset ⟨x, hx⟩)

theorem pair_symmetric : SymmetricStart pairWorld := ⟨2, by norm_num, pair_symmetricity⟩

/-- **§5.3 for two adjacent particles**: no program reaches a single stable leader. -/
theorem pair_lower (P : Program) : ¬ LowerSolves P pairWorld :=
  lower_impossible P pairWorld pair_symmetric

def soloSupport : Finset Node := {west}

theorem solo_connected : ConnectedShape (↑soloSupport : Set Node) := by
  have hsub : ∀ u v : (↑soloSupport : Set Node), u = v := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    have hu' : u = west := by simpa [soloSupport] using hu
    have hv' : v = west := by simpa [soloSupport] using hv
    subst hu' hv'
    rfl
  exact { preconnected := fun u v => by rw [hsub u v]
          nonempty := ⟨⟨west, by simp [soloSupport]⟩⟩ }

def soloWorld : World := ⟨soloSupport, ⟨west, by simp [soloSupport]⟩, solo_connected⟩

theorem solo_symmetricity : Symmetricity 1 soloSupport := by
  refine ⟨⟨id, ?_⟩, ?_⟩
  · exact ⟨Or.inl rfl, ⟨west, by simp [soloSupport]⟩, ⟨0, 0, funext (by simp)⟩, rfl,
      fun _ hx => hx, fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  · intro k h
    by_contra! hk
    exact singleton_has_no_nontrivial_free_rotation west hk h

theorem solo_not_symmetric : ¬ SymmetricStart soloWorld := by
  rintro ⟨k, hk, hs⟩
  exact singleton_has_no_nontrivial_free_rotation west hk hs.1

theorem goal_of_all_marked {k : ℕ} {S : Finset Node} {outcome : ℕ → Node → Option Bool}
    (hk : Symmetricity k S) (hcard : S.card = k) (T : ℕ)
    (hT : ∀ t, T ≤ t → ∀ x ∈ S, outcome t x = some true) : Goal S outcome := by
  obtain ⟨⟨g, rot⟩, -⟩ := id hk
  obtain ⟨x, hx⟩ := rot.nonempty
  have horbit : rot.orbit ⟨x, hx⟩ = S :=
    Finset.eq_of_subset_of_card_le (rot.orbit_subset _) (by rw [StartRotation.card_orbit, hcard])
  refine ⟨T, k, hk, g, rot, ⟨x, hx⟩, ?_⟩
  intro t ht y hy
  rw [hT t ht y hy, horbit]
  simp [hy]

/-- Read all ports, commit the mark, then stay marked. -/
abbrev markAll : Program where
  nReg := 2
  nState := 3
  initReg := 0
  init _ := 0
  next s := if s = 1 then .write else .read (if s = 0 then Finset.univ else ∅)
  onRead s _ := if s = 0 then 1 else s
  publish _ := (1, 2)
  output s := if s = 2 then some true else none

def markStep (s : Fin 3) : Fin 3 := if s = 0 then 1 else 2

theorem markAll_out {w : World} {frame : Particle w → LocalOrientation} (c : Conf w markAll)
    (i : Particle w) : (outOf markAll w frame c i).2 = markStep (c.st i) := by
  unfold outOf Program.apply
  generalize c.st i = s
  obtain ⟨v, hv⟩ := s
  change v < 3 at hv
  interval_cases v <;> rfl

theorem markAll_st_succ {w : World} {frame : Particle w → LocalOrientation}
    (actor : ℕ → Particle w) (t : ℕ) (i : Particle w) :
    (runConf markAll w frame actor (t + 1)).st i =
      if i = actor t then markStep ((runConf markAll w frame actor t).st i)
      else (runConf markAll w frame actor t).st i := by
  show Function.update (runConf markAll w frame actor t).st (actor t)
    (outOf markAll w frame (runConf markAll w frame actor t) (actor t)).2 i = _
  rw [Function.update_apply]
  by_cases h : i = actor t
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact markAll_out _ _
  · rw [ite_eq_right h, ite_eq_right h]

theorem markStep_ge : ∀ s : Fin 3, s ≤ markStep s := by decide
theorem markStep_pos : ∀ s : Fin 3, 1 ≤ markStep s := by decide
theorem markStep_of_pos : ∀ s : Fin 3, 1 ≤ s → markStep s = 2 := by decide
theorem fin3_le_two : ∀ s : Fin 3, 2 ≤ s → s = 2 := by decide

theorem markAll_settles {w : World} {frame : Particle w → LocalOrientation}
    {actor : ℕ → Particle w} (hfair : ServiceFair actor) :
    ∃ T, ∀ t, T ≤ t → ∀ i, (runConf markAll w frame actor t).st i = (2 : Fin 3) := by
  have per : ∀ i, ∃ T, ∀ t, T ≤ t → (runConf markAll w frame actor t).st i = (2 : Fin 3) := by
    intro i
    let f : ℕ → Fin 3 := fun t => (runConf markAll w frame actor t).st i
    have hstep : ∀ t, f t ≤ f (t + 1) := by
      intro t
      show (runConf markAll w frame actor t).st i ≤ (runConf markAll w frame actor (t + 1)).st i
      rw [markAll_st_succ]
      by_cases h : i = actor t
      · rw [ite_eq_left h]
        exact markStep_ge _
      · rw [ite_eq_right h]
    have mono : Monotone f := monotone_nat_of_le_succ hstep
    obtain ⟨a, -, ha⟩ := hfair i 0
    obtain ⟨b, hab, hb⟩ := hfair i (a + 1)
    have h1 : 1 ≤ f (a + 1) := by
      show (1 : Fin 3) ≤ (runConf markAll w frame actor (a + 1)).st i
      rw [markAll_st_succ, ite_eq_left ha.symm]
      exact markStep_pos _
    have h2 : f (b + 1) = 2 := by
      show (runConf markAll w frame actor (b + 1)).st i = (2 : Fin 3)
      rw [markAll_st_succ, ite_eq_left hb.symm]
      exact markStep_of_pos _ (h1.trans (mono hab))
    refine ⟨b + 1, fun t ht => fin3_le_two (f t) ?_⟩
    have := mono ht
    rwa [h2] at this
  choose T hT using per
  exact ⟨Finset.univ.sup T, fun t ht i => hT i t ((Finset.le_sup (Finset.mem_univ i)).trans ht)⟩

theorem markAll_marks {w : World} {frame : Particle w → LocalOrientation}
    {actor : ℕ → Particle w} (h : Admitted w frame actor) :
    ∃ T, ∀ t, T ≤ t → ∀ x ∈ w.support, outcomeOf markAll w frame actor t x = some true := by
  obtain ⟨T, hT⟩ := markAll_settles (frame := frame) h.fair
  refine ⟨T, fun t ht x hx => ?_⟩
  unfold outcomeOf
  rw [dite_eq_left hx, hT t ht]
  rfl

/-- The reciprocal pair: every admitted run commits both marks, one full half-turn orbit. -/
theorem markAll_upper_pair : UpperSolves markAll pairWorld := by
  intro frame actor h
  obtain ⟨T, hT⟩ := markAll_marks h
  exact goal_of_all_marked pair_symmetricity (by decide) T hT

theorem markAll_upper_solo : UpperSolves markAll soloWorld := by
  intro frame actor h
  obtain ⟨T, hT⟩ := markAll_marks h
  exact goal_of_all_marked solo_symmetricity (by decide) T hT

theorem markAll_lower_solo : LowerSolves markAll soloWorld := by
  intro frame actor h
  obtain ⟨T, hT⟩ := markAll_marks h
  exact ⟨fun _ => goal_of_all_marked solo_symmetricity (by decide) T hT,
    fun k hk hs => absurd hs.1 (singleton_has_no_nontrivial_free_rotation west hk)⟩

theorem upperModel_met (asm : Assumptions) :
    (upperModel asm).Solves markAll pairWorld ∧ (upperModel asm).Solves markAll soloWorld :=
  ⟨markAll_upper_pair, markAll_upper_solo⟩

/-- The class of the §5.3 row is inhabited, by the adjacent pair. -/
theorem lowerModel_inhabited (asm : Assumptions) :
    QuestionOn.Inhabited (lowerModel asm) SymmetricStart :=
  ⟨markAll, pairWorld, trivial, pair_symmetric⟩

/-- The lower model is not degenerate: off the class, the goal is met (the singleton). -/
theorem lowerModel_feasible_off_class (asm : Assumptions) :
    ∃ (P : (lowerModel asm).Algo) (w : (lowerModel asm).World),
      (lowerModel asm).admits P w ∧ ¬ SymmetricStart w ∧ (lowerModel asm).Solves P w :=
  ⟨markAll, soloWorld, trivial, solo_not_symmetric, markAll_lower_solo⟩

/-! ### The reciprocal pair under #144's half-turn frames -/

def westP : Particle pairWorld := ⟨west, by decide⟩
def eastP : Particle pairWorld := ⟨east, by decide⟩

def halfFrame : Particle pairWorld → LocalOrientation :=
  fun i => if i.val = west then ⟨0, false⟩ else ⟨3, false⟩

theorem halfFrame_legal : LegalFrames halfFrame := by
  intro i
  unfold halfFrame
  split_ifs <;> rfl

theorem halfFrame_agrees_objectView :
    halfFrame westP = ObjectView.halfTurnFrame 0 ∧ halfFrame eastP = ObjectView.halfTurnFrame 1 ∧
      bodies pairWorld westP = ObjectView.halfTurnBody 0 ∧
      bodies pairWorld eastP = ObjectView.halfTurnBody 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Mutual local port `0`, and the two particles have the same local input. -/
theorem halfFrame_reciprocal :
    neighbourAt pairWorld halfFrame westP 0 = some eastP ∧
      neighbourAt pairWorld halfFrame eastP 0 = some westP ∧
      reversePort (halfFrame westP) (halfFrame eastP) 0 = 0 ∧
      reversePort (halfFrame eastP) (halfFrame westP) 0 = 0 ∧
      localInput pairWorld halfFrame westP = localInput pairWorld halfFrame eastP := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  funext d
  revert d
  decide

/-! ### Frame admissibility imposes no equivariance -/

def flatFrame : Particle pairWorld → LocalOrientation := fun _ => ⟨0, false⟩

/-- Equal offsets are legal and admitted, although the half-turn does not preserve the port
labels they assign: the two particles see different local inputs. -/
theorem flatFrame_not_equivariant (P : Program) :
    LegalFrames flatFrame ∧ Admitted pairWorld flatFrame (epochActor P pairWorld flatFrame) ∧
      ¬ (∀ i, (flatFrame (turnParticle (w := pairWorld) pair_halfTurn i)).rot =
        (flatFrame i).rot + 3) ∧
      localInput pairWorld flatFrame westP ≠ localInput pairWorld flatFrame eastP :=
  ⟨constFrame_legal 0, epochActor_admitted P pairWorld flatFrame (constFrame_legal 0),
    fun h => absurd (h westP) (by decide), fun h => absurd (congrFun h 0) (by decide)⟩

/-! ### Stale reads -/

/-- Sample port `0`, then publish the negation of the sample. -/
abbrev copyNot : Program where
  nReg := 2
  nState := 4
  initReg := 0
  init _ := 0
  next s := if s = 0 then .read {0} else if s = 3 then .read ∅ else .write
  onRead s r := if s = 0 then (if r 0 = some (some 1) then 2 else 1) else s
  publish s := if s = 1 then (1, 3) else (0, 3)
  output _ := none

def pairActor (t : ℕ) : Particle pairWorld := if t % 2 = 0 then westP else eastP

/-- Both particles sample `0`; the west particle publishes `1`; the east particle still holds
its stale sample `0` and publishes `1` too.  An atomic read–compute–write by the east particle
would have read `1` and published `0`. -/
theorem stale_read_example :
    (runConf copyNot pairWorld halfFrame pairActor 3).reg westP = 1 ∧
      (runConf copyNot pairWorld halfFrame pairActor 3).st eastP = 1 ∧
      (runConf copyNot pairWorld halfFrame pairActor 4).reg eastP = 1 := by
  decide

/-! ### #144's view shows the published register -/

/-- The cell a particle's port shows: the neighbour's published register, or empty. -/
def registerCell {R : Type} (w : World) (frame : Particle w → LocalOrientation)
    (reg : Particle w → R) (i : Particle w) (d : ZMod 6) : ObjectView.Cell R :=
  match neighbourAt w frame i d with
  | some j => .particle false false (reg j)
  | none => .empty

theorem dirVec_ne_zero : ∀ d : ZMod 6, dirVec d ≠ 0 := by decide

theorem objectView_reads_register {R : Type} (w : World) (frame : Particle w → LocalOrientation)
    (reg : Particle w → R) (i : Particle w) (d : ZMod 6) :
    ObjectView.view ∅ frame ⟨bodies w, reg⟩ i (false, d) = some (registerCell w frame reg i d) := by
  have hne : i.val + dirVec ((frame i).toGlobal d) ≠ i.val :=
    fun h => dirVec_ne_zero _ (by simpa using h)
  show some (ObjectView.cellAt ∅ ⟨bodies w, reg⟩ i (i.val + dirVec ((frame i).toGlobal d))) = _
  congr 1
  unfold registerCell neighbourAt
  by_cases hm : i.val + dirVec ((frame i).toGlobal d) ∈ w.support
  · rw [dite_eq_left hm]
    have hocc : ObjectView.occupant (bodies w) (i.val + dirVec ((frame i).toGlobal d)) =
        some ⟨_, hm⟩ :=
      ObjectView.occupant_eq (bodies_exclusive w) (by simp [bodies, Amp.occupied])
    simp only [ObjectView.cellAt, hocc]
    simp [bodies, Amp.occupied, ObjectView.isExpanded, hne]
  · rw [dite_eq_right hm]
    have hocc : ObjectView.occupant (bodies w) (i.val + dirVec ((frame i).toGlobal d)) = none := by
      apply ObjectView.occupant_none
      intro j hj
      simp only [bodies, Amp.occupied, Finset.mem_singleton] at hj
      exact hm (hj ▸ j.2)
    simp [ObjectView.cellAt, hocc]

/-! ### Occupied centres are not free rotations -/

theorem fixed_point_blocks_free {S : Finset Node} {k : ℕ} {g : Node → Node} (hk : 1 < k)
    {x : Node} (hx : x ∈ S) (hfix : g x = x) : ¬ StartRotation k S g := by
  intro h
  have eq : (⟨0, by omega⟩ : Fin k) = ⟨1, hk⟩ := h.free x hx (by simpa using hfix.symm)
  exact Nat.zero_ne_one (congrArg Fin.val eq)

def wheelSupport : Finset Node := insert 0 (Finset.univ.image dirVec)

theorem wheel_connected : ConnectedShape (↑wheelSupport : Set Node) := by
  let c : (↑wheelSupport : Set Node) := ⟨0, by simp [wheelSupport]⟩
  have reach (v : (↑wheelSupport : Set Node)) :
      (induced (↑wheelSupport : Set Node)).Reachable c v := by
    obtain ⟨x, hx⟩ := v
    have hx' : x = 0 ∨ ∃ d, dirVec d = x := by simpa [wheelSupport] using hx
    rcases hx' with rfl | ⟨d, rfl⟩
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ⟨d, (zero_add _).symm⟩
  exact { preconnected := fun x y => (reach x).symm.trans (reach y), nonempty := ⟨c⟩ }

/-- The filled seven-node wheel. -/
def wheelWorld : World := ⟨wheelSupport, ⟨0, Finset.mem_insert_self _ _⟩, wheel_connected⟩

/-- **Fixed-centre regression**: the raw sixty-degree rotation preserves the wheel but fixes its
occupied centre, so it witnesses no symmetricity `k > 1`. -/
theorem wheel_occupied_centre :
    rotate60 0 = 0 ∧ (∀ x ∈ wheelSupport, rotate60 x ∈ wheelSupport) ∧
      ∀ k, 1 < k → ¬ StartRotation k wheelSupport rotate60 := by
  have h0 : rotate60 0 = 0 := by decide
  refine ⟨h0, ?_, fun k hk => fixed_point_blocks_free hk (Finset.mem_insert_self _ _) h0⟩
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · rw [h0]
    exact Finset.mem_insert_self _ _
  · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨d + 1, Finset.mem_univ _, (rotate60_dirVec d).symm⟩)

theorem wheel_admitted (P : Program) :
    Admitted wheelWorld (fun _ => ⟨0, false⟩)
      (epochActor P wheelWorld (fun _ => ⟨0, false⟩)) :=
  epochActor_admitted P wheelWorld _ (constFrame_legal 0)

end Checks

end MobilityMatters.Assemble.Matter.BazziStationaryRuntime
