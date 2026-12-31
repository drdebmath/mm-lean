module

public import MobilityMatters.Basic
public import MobilityMatters.Techniques.Geometry.UnitCircle
public import MobilityMatters.Techniques.Trajectories.DiskOppositeSearch
public import MobilityMatters.Search.Domains
public import MobilityMatters.Problems.Other
public import MobilityMatters.Specs.Search
public import MobilityMatters.Formalization.Framework
public import MobilityMatters.Formalization.TeamFromInstance
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

@[expose] public section

/-!
# Evacuation from the unit disk

The survey's family `evacuation` has 28 variants; this file models the ones whose
**domain** axis has the value `disk`: the *unit disk*, the robots start at its centre,
and the exit is an unknown point of its boundary.

The building blocks are the ones of the layer `MobilityMatters.Search` (`Search/Domains.lean`):

* `unitDisk` is the closed unit disk and `DiskExit` says that the exit is a point of
  the unit circle, its **boundary**;
* `SpeedBounded` is the speed bound, and the axis value `speeds = equal` says that
  every robot moves at unit speed;
* `FaceToFace` and `Wireless` are the two communication models, and `Reports`,
  `NoFaults`, `CrashFaults` and `ByzantineFaults` are the fault models;
* `MobilityMatters.Problems` gives the goals (`evacTime`, `queenTime`, `fetchTime`)
  and the number of robots, and `MobilityMatters.Specs` gives the causal reading of a
  strategy: the robots do not react to the exit before some robot has found it.

A **strategy** is a family of trajectories, one per robot, for every instance (the
position of the exit, or the configuration of exits).  The claims of the survey are
stated over the models built here, in the namespace `Claims.evacuation`.

The results proved in this file are the *trivial* ones and the counting argument of
the lower bound: no robot reaches the exit before time `1`, face-to-face
communication is at least as strong as wireless communication, the `k` robots
cannot have explored more of the boundary than `k (t - 1)` by time `t` (so the
exit cannot be found before `1 + 2π/k`), and the model is not vacuous (one robot
walks around the boundary and evacuates in `1 + 2π`).  The sharp bounds of the
survey (for instance `1 + 2π/3 + √3` for two wireless robots) are stated as
`stmt_` propositions, with the reason they are not proved here.
-/

namespace MobilityMatters.Survey.EvacuationDisk

open MobilityMatters.Search
open MobilityMatters.Specs
open MobilityMatters.Problems
open MobilityMatters.Formalization

variable {k : ℕ}




/-! ## The domain: the unit disk, its boundary, and the exit -/

/-- The **exit** of a disk evacuation: a point of the unit circle, which is the
boundary of the unit disk of radius `1`.  The robots start at the centre of the disk
and do not know where the exit is. -/
structure Exit where
  /-- the position of the exit -/
  pos : EuclideanSpace ℝ (Fin 2)
  /-- the exit is on the boundary of the unit disk -/
  onBoundary : pos ∈ Metric.sphere 0 1

/-- An instance with a **single exit**: the position of the exit on the boundary. -/
structure OneExit where
  /-- the position of the exit -/
  exit : Exit

/-- An instance with **two exits** at unknown positions [Pattanayak2018TwoExits]. -/
structure TwoExits where
  /-- the first exit -/
  first : Exit
  /-- the second exit -/
  second : Exit
  /-- the two exits are different points of the boundary -/
  ne : first ≠ second

/-- The length of the chord across an arc of length `α` of the unit circle: the
survey's glossary records that a chord across arc distance `x` has length
`2 sin (x / 2)`. -/
noncomputable def chordLength (α : ℝ) : ℝ := 2 * Real.sin (α / 2)

/-- An instance of **search-and-fetch** [Georgiou2019SearchFetch]: the exit, the
treasure on the boundary, and the known arc distance `α` between them.  A chord
across arc distance `α` has length `2 sin (α / 2)`. -/
structure FetchInstance where
  /-- the exit -/
  exit : Exit
  /-- the treasure, an unknown point of the boundary -/
  treasure : Exit
  /-- the known arc distance between the treasure and the exit -/
  α : ℝ
  /-- the chord across the arc distance `α` has length `2 sin (α / 2)` -/
  chord : dist exit.pos treasure.pos = chordLength α

/-- An instance of the variant with **two different speeds**: the position of the exit
and the speed `v ≥ 1` of the second robot. -/
structure SpeedsInstance where
  /-- the position of the exit -/
  exit : Exit
  /-- the speed of the second robot -/
  v : ℝ
  /-- the second robot is at least as fast as the first one -/
  hv : 1 ≤ v

/-- The exits of an instance with a single exit. -/
def OneExit.exits (w : OneExit) : List Exit := [w.exit]

/-- The exits of an instance with two exits. -/
def TwoExits.exits (w : TwoExits) : List Exit := [w.first, w.second]

/-- The exits of a search-and-fetch instance: the exit; the treasure is not an exit. -/
def FetchInstance.exits (w : FetchInstance) : List Exit := [w.exit]

/-- The exits of an instance with two different speeds. -/
def SpeedsInstance.exits (w : SpeedsInstance) : List Exit := [w.exit]

/-- The speeds of the robots of an instance with two different speeds: the first robot
moves at speed `1`, the second at speed `v`. -/
def SpeedsInstance.speed (w : SpeedsInstance) (i : Fin 2) : ℝ := if i = 0 then 1 else w.v

/-! ## Strategies -/

/-- Robot `i` has found an exit of the instance `w` by time `t`. -/
def FoundExit {W : Type*} (γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2))
    (exits : W → List Exit) (w : W) (i : Fin k) (t : ℝ) : Prop :=
  ∃ s, 0 ≤ s ∧ s ≤ t ∧ ∃ e ∈ exits w, γ w i s = e.pos

/-- The **physical constraints** on a disk evacuation strategy: every robot starts at
the centre of the disk, moves at speed at most `speed w i`, stays inside the disk, and
the robots do not react to the exit before some robot has found it.

The last clause is the causal reading of `MobilityMatters.Specs.Causal`: two instances
that no robot has reached yet produce the same movements. -/
def Physical {W : Type*} (γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2))
    (exits : W → List Exit) (speed : W → Fin k → ℝ) : Prop :=
  (∀ w i, γ w i 0 = 0) ∧
  (∀ w i, SpeedBounded (speed w i) (γ w i)) ∧
  (∀ w i t, 0 ≤ t → γ w i t ∈ unitDisk) ∧
  (∀ w w' t, (∀ i, ¬ FoundExit γ exits w i t) → (∀ i, ¬ FoundExit γ exits w' i t) →
    ∀ i s, s ≤ t → γ w i s = γ w' i s)

/-- A **disk evacuation strategy** for `k` robots: for every instance, the trajectory
of every robot, and the worst-case evacuation time the strategy claims. -/
structure Strategy (k : ℕ) (W : Type*) (exits : W → List Exit)
    (speed : W → Fin k → ℝ) where
  /-- the trajectory of each robot, for each instance -/
  γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)
  /-- the worst-case evacuation time the strategy claims -/
  T : ℝ
  /-- the robots start at the centre, move at their speed, stay inside the disk, and do
      not react to the exit before it has been found -/
  physical : Physical γ exits speed

/-- A **unit-speed** strategy: the axis value `speeds = equal`, every robot moves at
speed at most `1`. -/
abbrev UnitStrategy (k : ℕ) (W : Type*) (exits : W → List Exit) :=
  Strategy k W exits (fun _ _ => 1)

/-- **Wireless** communication: a robot may react to the exit as soon as *any* robot
has found it, because the news travels instantly. -/
def WirelessComm {W : Type*} (γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2))
    (exits : W → List Exit) : Prop :=
  ∀ w w' i s, γ w i s ≠ γ w' i s →
    ∃ j t, 0 ≤ t ∧ t ≤ s ∧ (FoundExit γ exits w j t ∨ FoundExit γ exits w' j t)

/-- **Face-to-face** communication: a robot can only react to the exit once it has met
a robot that has already found it. -/
def FaceToFaceComm {W : Type*} (γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2))
    (exits : W → List Exit) : Prop :=
  ∀ w w' i s, γ w i s ≠ γ w' i s →
    ∃ (w₀ : W) (j : Fin k) (u t : ℝ),
      0 ≤ t ∧ t ≤ u ∧ u ≤ s ∧ (w₀ = w ∨ w₀ = w') ∧
      FoundExit γ exits w₀ j t ∧ γ w₀ i u = γ w₀ j u

/-- **Sender/receiver** communication [Georgiou2022Asymmetric]: the robots of `S` send
instantly to the others, the robots outside `S` only receive and never send.  A
sender reacts to the exit as soon as it has found it; a receiver reacts only after it
has met a robot that had already found it. -/
def SenderReceiverComm {W : Type*} (γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2))
    (exits : W → List Exit) (S : Set (Fin k)) : Prop :=
  ∀ w w' i s, γ w i s ≠ γ w' i s →
    (i ∈ S ∧ ∃ t, 0 ≤ t ∧ t ≤ s ∧ (FoundExit γ exits w i t ∨ FoundExit γ exits w' i t)) ∨
    (i ∉ S ∧ ∃ (w₀ : W) (j : Fin k) (u t : ℝ),
      0 ≤ t ∧ t ≤ u ∧ u ≤ s ∧ (w₀ = w ∨ w₀ = w') ∧
      FoundExit γ exits w₀ j t ∧ γ w₀ i u = γ w₀ j u)

/-- A strategy in which the robots communicate **face-to-face**. -/
structure F2FStrategy (k : ℕ) (W : Type*) (exits : W → List Exit)
    extends Strategy k W exits (fun _ _ => 1) where
  /-- the robots only react to the exit after meeting a robot that has found it -/
  comm : FaceToFaceComm γ exits

/-- A strategy in which one robot can only send and the other only receives. -/
structure SRStrategy (k : ℕ) (W : Type*) (exits : W → List Exit) (S : Set (Fin k))
    extends Strategy k W exits (fun _ _ => 1) where
  /-- the communication is consistent with the sender/receiver model -/
  comm : SenderReceiverComm γ exits S

/-- A strategy whose robots move at **different speeds**, each at its own speed. -/
structure SpeedStrategy (k : ℕ) (W : Type*) (exits : W → List Exit)
    (speed : W → Fin k → ℝ) extends Strategy k W exits speed where
  /-- every robot moves at its own speed, and the speeds are positive -/
  speeds : ∀ w, DistinctSpeeds (speed w) (γ w)

/-- A **crash-faulty** strategy: the trajectories, the reports the robots make, and
the fault condition.  A crashed robot may stay silent, but it never reports a false
exit. -/
structure CrashStrategy (k f : ℕ) (W : Type*) (exits : W → List Exit)
    extends Strategy k W exits (fun _ _ => 1) where
  /-- what each robot reports: `some e` claims to have found the exit at `e` -/
  reports : W → Fin k → ℝ → Option Exit
  /-- up to `f` robots crash: they may fail to detect or to report the exit -/
  faults : ∀ w : W, ∀ e ∈ exits w,
    CrashFaults f (γ w) e.pos (fun i t => (reports w i t).map Exit.pos)

/-- A **Byzantine** strategy: the trajectories, the reports the robots make, and the
fault condition.  A Byzantine robot may stay silent or report a false exit. -/
structure ByzantineStrategy (k f : ℕ) (W : Type*) (exits : W → List Exit)
    extends Strategy k W exits (fun _ _ => 1) where
  /-- what each robot reports: `some e` claims to have found the exit at `e` -/
  reports : W → Fin k → ℝ → Option Exit
  /-- up to `f` robots are Byzantine -/
  faults : ∀ w : W, ∀ e ∈ exits w,
    ByzantineFaults f (γ w) e.pos (fun i t => (reports w i t).map Exit.pos)

/-! ## The goals -/

/-- The task of the variants in which **every robot** must leave: every robot reaches
one of the exits of the instance (the time is not bounded here). -/
def TaskAll {W : Type*} (γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2))
    (exits : W → List Exit) (w : W) : Prop :=
  ∀ i, ∃ t, 0 ≤ t ∧ ∃ e ∈ exits w, γ w i t = e.pos

/-- The goal of the variants in which **every robot** must leave: every robot reaches
one of the exits of the instance within the claimed time. -/
def GoalAll {W : Type*} (γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2))
    (exits : W → List Exit) (T : ℝ) (w : W) : Prop :=
  ∀ i, ∃ t, 0 ≤ t ∧ t ≤ T ∧ ∃ e ∈ exits w, γ w i t = e.pos

/-- The task of **priority evacuation** [Czyzowicz2018Priority]: the queen reaches one
of the exits of the instance (the time is not bounded here). -/
def TaskQueen {W : Type*} (γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2))
    (exits : W → List Exit) (q : Fin k) (w : W) : Prop :=
  ∃ t, 0 ≤ t ∧ ∃ e ∈ exits w, γ w q t = e.pos

/-- The goal of **priority evacuation**: the queen reaches one of the exits of the
instance within the claimed time; the servants only help. -/
def GoalQueen {W : Type*} (γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2))
    (exits : W → List Exit) (T : ℝ) (q : Fin k) (w : W) : Prop :=
  ∃ t, 0 ≤ t ∧ t ≤ T ∧ ∃ e ∈ exits w, γ w q t = e.pos

/-- The task of **search-and-fetch** [Georgiou2019SearchFetch]: some robot reaches the
treasure and then carries it to one of the exits (the time is not bounded here). -/
def TaskFetch {W : Type*} (γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2))
    (exits : W → List Exit) (treasure : W → Exit) (w : W) : Prop :=
  ∃ i t₁ t₂, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ γ w i t₁ = (treasure w).pos ∧
    ∃ e ∈ exits w, γ w i t₂ = e.pos

/-- The goal of **search-and-fetch**: some robot reaches the treasure and then carries
it to one of the exits, within the claimed time. -/
def GoalFetch {W : Type*} (γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2))
    (exits : W → List Exit) (T : ℝ) (treasure : W → Exit) (w : W) : Prop :=
  ∃ i t₁ t₂, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ T ∧ γ w i t₁ = (treasure w).pos ∧
    ∃ e ∈ exits w, γ w i t₂ = e.pos

/-- The task of the variants with **faulty** robots: every robot that has not crashed
reaches one of the exits of the instance (the time is not bounded here). -/
def TaskCrash {W : Type*} (γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2))
    (exits : W → List Exit) (f : ℕ) (w : W) : Prop :=
  ∃ F : Finset (Fin k), F.card ≤ f ∧
    ∀ i ∉ F, ∃ t, 0 ≤ t ∧ ∃ e ∈ exits w, γ w i t = e.pos

/-- The goal of the variants with **faulty** robots: every robot that has not crashed
reaches one of the exits of the instance within the claimed time. -/
def GoalCrash {W : Type*} (γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2))
    (exits : W → List Exit) (T : ℝ) (f : ℕ) (w : W) : Prop :=
  ∃ F : Finset (Fin k), F.card ≤ f ∧
    ∀ i ∉ F, ∃ t, 0 ≤ t ∧ t ≤ T ∧ ∃ e ∈ exits w, γ w i t = e.pos

/-! ## The first lower bound: no robot reaches the exit before time `1` -/

/-- **A robot cannot reach the exit before time `1`.**  The exit is at distance `1`
from the centre of the disk, the robot starts at the centre, and it moves at unit
speed.  This is the trivial lower bound on the evacuation time of every variant of
the family: the robots have to cross the disk. -/
theorem reaches_exit_ge_one {W : Type*}
    {γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hstart : ∀ w i, γ w i 0 = 0) (hspeed : ∀ w i, SpeedBounded 1 (γ w i))
    {w : W} {e : Exit} (i : Fin k) {t : ℝ} (ht : 0 ≤ t)
    (hreach : γ w i t = e.pos) : 1 ≤ t := by
  have hmem : dist (0 : EuclideanSpace ℝ (Fin 2)) e.pos = 1 := by
    rw [← dist_comm]
    exact Metric.mem_sphere.mp e.onBoundary
  have h1 : dist (γ w i 0) (γ w i t) = 1 := by
    rw [hstart w i, hreach, hmem]
  have h2 : dist (γ w i 0) (γ w i t) ≤ t := by
    have h := hspeed w i 0 t (by norm_num) ht
    linarith
  linarith

/-- **A robot cannot reach the exit before time `1`**, for one fixed trajectory
family: the exit is at distance `1` from the centre, the robot starts at the
centre, and it moves at unit speed. -/
theorem reaches_exit_ge_one' {γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hstart : ∀ i, γ i 0 = 0) (hspeed : ∀ i, SpeedBounded 1 (γ i))
    {e : Exit} (i : Fin k) {t : ℝ} (ht : 0 ≤ t)
    (hreach : γ i t = e.pos) : 1 ≤ t := by
  have hmem : dist (0 : EuclideanSpace ℝ (Fin 2)) e.pos = 1 := by
    rw [← dist_comm]
    exact Metric.mem_sphere.mp e.onBoundary
  have h1 : dist (γ i 0) (γ i t) = 1 := by
    rw [hstart i, hreach, hmem]
  have h2 : dist (γ i 0) (γ i t) ≤ t := by
    have h := hspeed i 0 t (by norm_num) ht
    linarith
  linarith

/-- **Every evacuation takes at least time `1`**: no robot reaches the exit before
time `1`, so the last robot does not either. -/
theorem goalAll_ge_one {W : Type*} {exits : W → List Exit}
    {γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} (hk : 1 ≤ k)
    (hstart : ∀ w i, γ w i 0 = 0) (hspeed : ∀ w i, SpeedBounded 1 (γ w i))
    {w : W} {T : ℝ} (h : GoalAll γ exits T w) : 1 ≤ T := by
  obtain ⟨t, ht0, ht1, e, he, hreach⟩ := h (Fin.mk 0 hk)
  have := reaches_exit_ge_one hstart hspeed (Fin.mk 0 hk) ht0 hreach
  linarith

/-- **Priority evacuation takes at least time `1`**, for the same reason. -/
theorem goalQueen_ge_one {W : Type*} {exits : W → List Exit}
    {γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hstart : ∀ w i, γ w i 0 = 0) (hspeed : ∀ w i, SpeedBounded 1 (γ w i))
    {w : W} {T : ℝ} {q : Fin k} (h : GoalQueen γ exits T q w) : 1 ≤ T := by
  obtain ⟨t, ht0, ht1, e, he, hreach⟩ := h
  have := reaches_exit_ge_one hstart hspeed q ht0 hreach
  linarith

/-! ## The communication models: face-to-face is stronger than wireless -/

/-- **Causality implies the wireless model.**  If the robots do not react to the exit
before it has been found, then a robot can only differ from the uninformed movement
after some robot has found the exit: the news travels instantly. -/
theorem Physical.wirelessComm {W : Type*} {exits : W → List Exit}
    {γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {speed : W → Fin k → ℝ}
    (h : Physical γ exits speed) : WirelessComm γ exits := by
  intro w w' i s hne
  by_contra hcon
  -- no robot has found an exit of `w` or of `w'` by time `s`
  have hfound : ∀ (j : Fin k), ¬ FoundExit γ exits w j s := by
    intro j hfj
    obtain ⟨t, ht0, ht1, e, he, hreach⟩ := hfj
    exact hcon ⟨j, t, ht0, ht1, Or.inl ⟨t, ht0, le_refl t, e, he, hreach⟩⟩
  have hfound' : ∀ (j : Fin k), ¬ FoundExit γ exits w' j s := by
    intro j hfj
    obtain ⟨t, ht0, ht1, e, he, hreach⟩ := hfj
    exact hcon ⟨j, t, ht0, ht1, Or.inr ⟨t, ht0, le_refl t, e, he, hreach⟩⟩
  have hcausal := h.2.2.2 w w' s hfound hfound' i s (le_refl s)
  exact hne hcausal

/-- **Face-to-face communication is at least as strong as wireless**: a strategy that
behaves consistently with face-to-face communication also behaves consistently with
wireless communication, because the robot that finds the exit can always tell the
others, at the meeting. -/
theorem FaceToFaceComm.wireless {W : Type*} {exits : W → List Exit}
    {γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : FaceToFaceComm γ exits) : WirelessComm γ exits := by
  intro w w' i s hne
  obtain ⟨w₀, j, u, t, ht0, ht1, hu, hw₀, hfound, hmeet⟩ := h w w' i s hne
  refine ⟨j, t, ht0, le_trans ht1 hu, ?_⟩
  rcases hw₀ with rfl | rfl
  · exact Or.inl hfound
  · exact Or.inr hfound

/-- **The sender/receiver model is at least as strong as wireless**: the sender may
always tell the receiver, at any time. -/
theorem SenderReceiverComm.wireless {W : Type*} {exits : W → List Exit}
    {γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {S : Set (Fin k)}
    (h : SenderReceiverComm γ exits S) : WirelessComm γ exits := by
  intro w w' i s hne
  rcases h w w' i s hne with hsend | hrecv
  · obtain ⟨t, ht0, ht1, hfound⟩ := hsend.2
    exact ⟨i, t, ht0, ht1, hfound⟩
  · obtain ⟨w₀, j, u, t, ht0, ht1, hu, hw₀, hfound, hmeet⟩ := hrecv.2
    refine ⟨j, t, ht0, le_trans ht1 hu, ?_⟩
    rcases hw₀ with rfl | rfl
    · exact Or.inl hfound
    · exact Or.inr hfound

/-! ## The boundary of the disk, as a circle -/

/-- Every exit is reached by the unit circle parametrization in one turn. -/
theorem exists_angle (e : Exit) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 2 * Real.pi ∧ circlePoint θ = e.pos :=
  MobilityMatters.Techniques.Geometry.UnitCircle.exists_angle e.pos e.onBoundary

/-! ## A strategy that works: walking around the boundary -/

/-- The **walk-around** strategy of one robot: it walks from the centre of the disk
to the point `startPoint` of the boundary, and then walks around the boundary at unit
speed.  It does not depend on the position of the exit, so it is causal, and it
reaches every point of the boundary within one full turn, that is within time
`1 + 2π`. -/
noncomputable def walkPos (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 1 then t • startPoint else circlePoint (t - 1)

/-- The walk-around position at time `0` is `0`: the robot starts at the centre of the disk. Since `0 ≤ 1`, the definition of `walkPos` gives `0 • startPoint`, which is `0`. -/
@[simp] theorem walkPos_zero : walkPos 0 = 0 := by
  simp [walkPos]

/-- The walk-around position at time `1` is `startPoint`: the robot reaches the boundary point `startPoint` after the initial leg from the centre. The definition of `walkPos` takes its first branch at `t = 1`, giving `1 • startPoint`. -/
theorem walkPos_one : walkPos 1 = startPoint := by
  simp [walkPos]

/-- The walk-around position moves at speed at most `1`: given `_hs : 0 ≤ s` and `ht : s ≤ t`, the distance `dist (walkPos s) (walkPos t)` is at most the elapsed time `t - s`. This is the speed bound used for `walkPos` in `walkStrategy_valid`. -/
theorem dist_walkPos_le {s t : ℝ} (_hs : 0 ≤ s) (ht : s ≤ t) :
    dist (walkPos s) (walkPos t) ≤ t - s := by
  by_cases h1 : t ≤ 1
  · have hs1 : s ≤ 1 := le_trans ht h1
    rw [walkPos, walkPos, ite_eq_left hs1, ite_eq_left h1, dist_eq_norm]
    have hsub : s • startPoint - t • startPoint = -(t - s) • startPoint := by
      simp [sub_smul]
    rw [hsub, norm_smul]
    have hnonneg : 0 ≤ t - s := sub_nonneg.mpr ht
    have habs : |-(t - s)| = t - s := by
      rw [abs_neg, abs_of_nonneg hnonneg]
    rw [norm_startPoint, Real.norm_eq_abs, habs, mul_one]
  · by_cases h2 : s ≤ 1
    · rw [walkPos, walkPos, ite_eq_left h2, ite_eq_right h1]
      have ht1 : 1 ≤ t := by linarith
      calc dist (s • startPoint) (circlePoint (t - 1))
          ≤ dist (s • startPoint) startPoint + dist startPoint (circlePoint (t - 1)) :=
            dist_triangle _ _ _
        _ ≤ (1 - s) + (t - 1) := by
            have h1' : dist (s • startPoint) startPoint = 1 - s := by
              rw [dist_eq_norm]
              have hsub : s • startPoint - startPoint = -(1 - s) • startPoint := by
                simp [sub_smul]
              rw [hsub, norm_smul]
              have hnonneg : 0 ≤ 1 - s := sub_nonneg.mpr h2
              have habs : |-(1 - s)| = 1 - s := by
                rw [abs_neg, abs_of_nonneg hnonneg]
              rw [norm_startPoint, Real.norm_eq_abs, habs]
              ring
            have h2' : dist startPoint (circlePoint (t - 1)) ≤ t - 1 := by
              have h := dist_circlePoint_le 0 (t - 1)
              have hnonpos : 1 - t ≤ 0 := by linarith
              show dist (circlePoint 0) (circlePoint (t - 1)) ≤ t - 1
              have habs : |0 - (t - 1)| = t - 1 := by
                rw [show (0 : ℝ) - (t - 1) = 1 - t by ring, abs_of_nonpos hnonpos]
                ring
              rw [habs] at h
              exact h
            exact add_le_add h1'.le h2'
        _ = t - s := by ring
    · rw [walkPos, walkPos, ite_eq_right h2, ite_eq_right h1]
      have h := dist_circlePoint_le (s - 1) (t - 1)
      have habs : |(s - 1) - (t - 1)| = t - s := by
        rw [show (s - 1) - (t - 1) = s - t by ring, abs_of_nonpos (by linarith : s - t ≤ 0)]
        ring
      rw [habs] at h
      exact h

/-- The walk-around position stays in the closed unit disk: given `ht : 0 ≤ t`, `‖walkPos t‖ ≤ 1`. For `t ≤ 1` this is the scaled boundary point `t • startPoint`; for `t > 1` it is `circlePoint (t - 1)`, a point of the unit circle. -/
theorem norm_walkPos_le {t : ℝ} (ht : 0 ≤ t) : ‖walkPos t‖ ≤ 1 := by
  by_cases h1 : t ≤ 1
  · rw [walkPos, ite_eq_left h1, norm_smul]
    rw [Real.norm_eq_abs, abs_of_nonneg ht, norm_startPoint, mul_one]
    exact h1
  · rw [walkPos, ite_eq_right h1]
    have h : ‖circlePoint (t - 1)‖ = 1 := by
      rw [circlePoint, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    exact h.le

/-- The walk-around strategy of one robot is a **valid strategy**: it starts at the
centre, moves at unit speed, stays inside the disk, and does not depend on the exit
(it is therefore causal). -/
noncomputable def walkStrategy_valid : UnitStrategy 1 OneExit OneExit.exits where
  γ := fun _ i t => walkPos t
  T := 1 + 2 * Real.pi
  physical := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w i; exact walkPos_zero
    · intro w i s t hs ht
      show dist (walkPos s) (walkPos t) ≤ 1 * (t - s)
      simpa using dist_walkPos_le hs ht
    · intro w i t ht
      rw [unitDisk, Metric.mem_closedBall]
      show dist (walkPos t) 0 ≤ 1
      rw [dist_eq_norm, sub_zero]
      exact norm_walkPos_le ht
    · intro w w' t h1 h2 i s hs
      rfl

/-- **One robot evacuates the unit disk in `1 + 2π`**: it walks to the boundary and
then around it, and it meets every exit within one full turn.  This is the trivial
upper bound of the family, and it shows that the model is not vacuous. -/
theorem walkStrategy_solves (w : OneExit) :
    GoalAll (fun _ (_ : Fin 1) (t : ℝ) => walkPos t) OneExit.exits (1 + 2 * Real.pi) w := by
  obtain ⟨θ, hθ0, hθ1, hcircle⟩ := exists_angle w.exit
  refine fun i => ⟨1 + θ, ?_, ?_, w.exit, by simp [OneExit.exits], ?_⟩
  · positivity
  · have : 1 + θ ≤ 1 + 2 * Real.pi := by linarith
    exact this
  · by_cases hle : 1 + θ ≤ 1
    · have hzero : θ = 0 := by linarith
      subst hzero
      have hone : (1 : ℝ) + 0 = 1 := by norm_num
      rw [hone]
      show walkPos 1 = w.exit.pos
      rw [walkPos_one]
      exact hcircle
    · have : 1 + θ - 1 = θ := by ring
      simp only [walkPos, ite_eq_right hle]
      rw [this]
      exact hcircle

/-! ## Inclusions between the axes -/

/-- **Priority evacuation is no harder than evacuation**: a strategy that brings
every robot to an exit brings the queen there too, in the same time.  This is the
order of the survey's axis `goal`: `queen` assumes less than `all`. -/
theorem GoalAll.queen {W : Type*} {γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
    {exits : W → List Exit} {T : ℝ} {q : Fin k} {w : W}
    (h : GoalAll γ exits T w) : GoalQueen γ exits T q w := by
  obtain ⟨t, ht0, ht1, e, he, hreach⟩ := h q
  exact ⟨t, ht0, ht1, e, he, hreach⟩

-- (the structure `F2FStrategy` extends `Strategy`, so `s.toStrategy` forgets the
-- communication condition.)

/-- **The face-to-face strategies are a subset of the wireless ones**: the
movements of a face-to-face strategy are consistent with wireless communication,
because the robot that finds the exit can always tell the others, at the meeting.
This is the order of the survey's axis `communication`. -/
theorem F2FStrategy.wirelessComm {W : Type*} {exits : W → List Exit}
    (s : F2FStrategy k W exits) : WirelessComm s.γ exits :=
  s.comm.wireless


/-! ## The goals imply the tasks -/

/-- **Meeting the goal implies meeting the task**: a strategy that brings every
robot to an exit within the claimed time meets the task of the variant. -/
theorem GoalAll.taskAll {W : Type*} {γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
    {exits : W → List Exit} {T : ℝ} {w : W} (h : GoalAll γ exits T w) : TaskAll γ exits w := by
  intro i
  obtain ⟨t, ht0, ht1, e, he, hreach⟩ := h i
  exact ⟨t, ht0, e, he, hreach⟩

/-- **Priority evacuation**: meeting the goal implies meeting the task. -/
theorem GoalQueen.taskQueen {W : Type*} {γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
    {exits : W → List Exit} {T : ℝ} {q : Fin k} {w : W} (h : GoalQueen γ exits T q w) :
    TaskQueen γ exits q w := by
  obtain ⟨t, ht0, ht1, e, he, hreach⟩ := h
  exact ⟨t, ht0, e, he, hreach⟩

/-- **Search-and-fetch**: meeting the goal implies meeting the task. -/
theorem GoalFetch.taskFetch {W : Type*} {γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
    {exits : W → List Exit} {T : ℝ} {treasure : W → Exit} {w : W}
    (h : GoalFetch γ exits T treasure w) : TaskFetch γ exits treasure w := by
  obtain ⟨i, t₁, t₂, h01, h12, h2T, htr, e, he, hreach⟩ := h
  exact ⟨i, t₁, t₂, h01, h12, htr, e, he, hreach⟩

/-- **Faulty robots**: meeting the goal implies meeting the task. -/
theorem GoalCrash.taskCrash {W : Type*} {γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
    {exits : W → List Exit} {T : ℝ} {f : ℕ} {w : W} (h : GoalCrash γ exits T f w) :
    TaskCrash γ exits f w := by
  obtain ⟨F, hF, hrest⟩ := h
  refine ⟨F, hF, ?_⟩
  intro i hi
  obtain ⟨t, ht0, ht1, e, he, hreach⟩ := hrest i hi
  exact ⟨t, ht0, e, he, hreach⟩

/-! ## The first discovery of the exit: a packing bound -/

/-- **Packing.**  If the points of the finite set `S` lie in the interval `[a, b]`
and are pairwise at distance at least `d > 0`, then `S` holds at most
`(b - a)/d + 1` points: `S.card * d ≤ b - a + d`. -/
theorem packing_le : ∀ (n : ℕ) (S : Finset ℝ) (d a b : ℝ), S.card = n → 0 < d → a ≤ b →
    (∀ x ∈ S, a ≤ x ∧ x ≤ b) → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ |x - y|) →
    S.card * d ≤ b - a + d := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih S d a b hcard hd hab hS hsep
  by_cases hEmpty : S = ∅
  · have hcard0 : S.card = 0 := by simp [hEmpty]
    rw [hcard0]
    have h0 : (0 : ℝ) ≤ b - a + d := by linarith
    simpa using h0
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
  have hn1 : 1 ≤ n := by rw [← hcard]; exact Finset.card_pos.mpr hne
  set m := S.min' hne with hm
  have hmS : m ∈ S := S.min'_mem hne
  have hmin : ∀ x ∈ S, m ≤ x := fun x hx => S.min'_le x hx
  set S' : Finset ℝ := S.erase m with hS'def
  have hcard' : S'.card = n - 1 := by
    rw [hS'def, Finset.card_erase_of_mem hmS, hcard]
  have hS' : ∀ x ∈ S', a ≤ x ∧ x ≤ b := fun x hx => hS x (Finset.mem_of_mem_erase hx)
  have hsep' : ∀ x ∈ S', ∀ y ∈ S', x ≠ y → d ≤ |x - y| :=
    fun x hx y hy hxy => hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
  have habove : ∀ x ∈ S', m + d ≤ x := by
    intro x hx
    have h1 : d ≤ |x - m| := hsep x (Finset.mem_of_mem_erase hx) m hmS (by
      rintro rfl
      exact absurd rfl (Finset.mem_erase.mp hx).1)
    have h2 : m ≤ x := hmin x (Finset.mem_of_mem_erase hx)
    rw [abs_of_nonneg (by linarith)] at h1
    linarith
  by_cases hS'0 : S' = ∅
  · have hzero : S'.card = 0 := by rw [hS'0]; simp
    rw [hzero] at hcard'
    have hn : n = 1 := by omega
    rw [hcard, hn]
    simp only [Nat.cast_one]
    linarith
  · have hmdb : m + d ≤ b := by
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS'0
      exact (habove x hx).trans (hS' x hx).2
    have hstep : S'.card * d ≤ b - (m + d) + d :=
      ih (S'.card) (by rw [hcard']; omega) S' d (m + d) b rfl hd (by linarith)
        (fun x hx => ⟨habove x hx, (hS' x hx).2⟩) hsep'
    have hma : a ≤ m := (hS m hmS).1
    have hstep' : (S'.card : ℝ) * d ≤ b - m := by
      have h := hstep
      linarith
    have hcardS : S.card = S'.card + 1 := by
      rw [hS'def, Finset.card_erase_of_mem hmS, hcard]
      omega
    rw [hcardS]
    push_cast
    linarith

/-- **The counting bound.**  Suppose the robots move along the trajectories `γ` --
which, by causality, are the movements they make until some robot has found the
exit -- they start at the centre of the disk, and they move at unit speed.  If
every point of the nonempty set `P` of exit positions, which are pairwise at
distance at least `d`, is reached by time `T`, then
`|P| · d ≤ k · (T - 1 + d)`.

This is the counting argument of [Czyzowicz2014Evacuating]: the `k` robots explore
at most `k (t - 1)` of the boundary by time `t` (each of them needs one unit of
time to reach the boundary, and then sweeps the boundary at unit speed), so the
exit can be hidden at a point of the boundary that they have not reached. -/
theorem counting_bound {k : ℕ} (_hk : 1 ≤ k)
    (γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2))
    (hstart : ∀ i, γ i 0 = 0)
    (hspeed : ∀ i, SpeedBounded 1 (γ i))
    (P : Finset Exit) (_hP : P.Nonempty) (d : ℝ) (hd : 0 < d)
    (hsep : ∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ → d ≤ dist e₁.pos e₂.pos)
    (T : ℝ) (hT : 1 ≤ T)
    (hall : ∀ e ∈ P, ∃ i, ∃ t, 0 ≤ t ∧ t ≤ T ∧ γ i t = e.pos) :
    (P.card : ℝ) * d ≤ (k : ℝ) * ((T - 1) + d) := by
  classical
  -- the points of `P` that robot `i` reaches by time `T`
  set V : Fin k → Finset Exit := fun i =>
    P.filter (fun e => ∃ t, 0 ≤ t ∧ t ≤ T ∧ γ i t = e.pos) with hV
  have hVmem : ∀ (i : Fin k) (e : Exit),
      e ∈ V i ↔ e ∈ P ∧ ∃ t, 0 ≤ t ∧ t ≤ T ∧ γ i t = e.pos := by
    intro i e
    simp [hV]
  -- for every robot, the times at which it reaches two different points of `P`
  -- are at least `d` apart
  have hpack : ∀ i : Fin k, (V i).card * d ≤ (T - 1) + d := by
    intro i
    have hchoice : ∀ e ∈ V i, ∃ t, 0 ≤ t ∧ t ≤ T ∧ γ i t = e.pos := by
      intro e he
      obtain ⟨t, ht0, ht1, hreach⟩ := (hVmem i e).mp he |>.2
      exact ⟨t, ht0, ht1, hreach⟩
    set τ : Exit → ℝ := fun e => if he : e ∈ V i then Classical.choose (hchoice e he) else 0 with hτdef
    have hτspec : ∀ e ∈ V i, 0 ≤ τ e ∧ τ e ≤ T ∧ γ i (τ e) = e.pos := by
      intro e he
      have hval : τ e = Classical.choose (hchoice e he) := by
        simp only [hτdef]
        split
        · rfl
        · contradiction
      rw [hval]
      exact Classical.choose_spec (hchoice e he)
    have hτsep : ∀ e₁ ∈ V i, ∀ e₂ ∈ V i, e₁ ≠ e₂ → d ≤ |τ e₁ - τ e₂| := by
      intro e₁ he₁ e₂ he₂ hne
      have h1 : dist (γ i (τ e₁)) (γ i (τ e₂)) ≤ |τ e₁ - τ e₂| := by
        have hs := hspeed i
        by_cases hlt : τ e₁ ≤ τ e₂
        · have h := hs (τ e₁) (τ e₂) (hτspec e₁ he₁).1 hlt
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        · have hlt2 : τ e₂ ≤ τ e₁ := le_of_not_ge hlt
          have h := hs (τ e₂) (τ e₁) (hτspec e₂ he₂).1 hlt2
          rw [dist_comm] at h
          rw [abs_of_nonneg (by linarith)]
          linarith
      have h2 : d ≤ dist e₁.pos e₂.pos :=
        hsep e₁ ((hVmem i e₁).mp he₁).1 e₂ ((hVmem i e₂).mp he₂).1 hne
      have h3 : γ i (τ e₁) = e₁.pos := (hτspec e₁ he₁).2.2
      have h4 : γ i (τ e₂) = e₂.pos := (hτspec e₂ he₂).2.2
      rw [h3, h4] at h1
      exact le_trans h2 h1
    have hτbounds : ∀ e ∈ V i, 1 ≤ τ e ∧ τ e ≤ T := by
      intro e he
      have h1 := reaches_exit_ge_one' hstart hspeed i (hτspec e he).1 (hτspec e he).2.2
      exact ⟨h1, (hτspec e he).2.1⟩
    set S : Finset ℝ := (V i).image τ with hS
    have hSbounds : ∀ x ∈ S, 1 ≤ x ∧ x ≤ T := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      exact hτbounds e he
    have hSsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ |x - y| := by
      intro x hx y hy hxy
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp hy
      have hne' : e₁ ≠ e₂ := by
        intro hcon
        subst hcon
        exact hxy rfl
      exact hτsep e₁ he₁ e₂ he₂ hne'
    have hcard : S.card = (V i).card := by
      rw [hS]
      apply Finset.card_image_of_injOn
      intro e₁ he₁ e₂ he₂ hEq
      by_contra hne
      have h := hτsep e₁ he₁ e₂ he₂ hne
      rw [hEq, sub_self, abs_zero] at h
      linarith
    have hpack' := packing_le (S.card) S d 1 T rfl hd hT hSbounds hSsep
    rw [hcard] at hpack'
    exact hpack'
  -- every point of `P` is reached by one of the robots
  have hcover : P ⊆ Finset.biUnion Finset.univ (fun i => V i) := by
    intro e he
    obtain ⟨i, t, ht0, ht1, hreach⟩ := hall e he
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (hVmem i e).2 ⟨he, ⟨t, ht0, ht1, hreach⟩⟩⟩
  have hcardsum : P.card ≤ ∑ i : Fin k, (V i).card :=
    le_trans (Finset.card_le_card hcover) (Finset.card_biUnion_le)
  have hcardsum' : (P.card : ℝ) ≤ ∑ i : Fin k, ((V i).card : ℝ) := by
    exact_mod_cast hcardsum
  have hsum' : (∑ i : Fin k, ((V i).card : ℝ)) * d ≤ (k : ℝ) * ((T - 1) + d) := by
    have h1 : ∑ i : Fin k, ((V i).card : ℝ) * d ≤ ∑ i : Fin k, ((T - 1) + d) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact_mod_cast hpack i
    calc (∑ i : Fin k, ((V i).card : ℝ)) * d = ∑ i : Fin k, ((V i).card : ℝ) * d :=
        Finset.sum_mul Finset.univ (fun i : Fin k => ((V i).card : ℝ)) d
      _ ≤ ∑ i : Fin k, ((T - 1) + d) := h1
      _ = (k : ℝ) * ((T - 1) + d) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring
  have hd0 : 0 ≤ d := hd.le
  calc (P.card : ℝ) * d ≤ (∑ i : Fin k, ((V i).card : ℝ)) * d := by
        exact mul_le_mul_of_nonneg_right hcardsum' hd0
      _ ≤ (k : ℝ) * ((T - 1) + d) := hsum'

/-- **The exit is not found too early.**  Under the assumptions of `counting_bound`,
and with `P` large enough (`|P| ≥ k + 2`), some point of `P` is not reached
before time `1 + d (|P| - k - 1) / k`.

This is the lower bound of [Czyzowicz2014Evacuating] on the time at which the exit
is found: with `k` robots, the exit cannot be found before `1 + 2π/k`, taking the
`|P|` points of `P` equally spaced on the boundary (so `d = 2 sin (π/|P|)`). -/
theorem first_discovery_ge {k : ℕ} (hk : 1 ≤ k)
    (γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 2))
    (hstart : ∀ i, γ i 0 = 0)
    (hspeed : ∀ i, SpeedBounded 1 (γ i))
    (P : Finset Exit) (hP : P.Nonempty) (hPcard : k + 2 ≤ P.card) (d : ℝ) (hd : 0 < d)
    (hsep : ∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ → d ≤ dist e₁.pos e₂.pos) :
    ∃ e ∈ P, ∀ i, ∀ t, 0 ≤ t →
      t ≤ 1 + d * ((P.card : ℝ) - (k : ℝ) - 1) / (k : ℝ) → γ i t ≠ e.pos := by
  classical
  set T : ℝ := 1 + d * ((P.card : ℝ) - (k : ℝ) - 1) / (k : ℝ) with hT
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have hT1 : 1 ≤ T := by
    have hcard' : (k : ℝ) + 2 ≤ P.card := by exact_mod_cast hPcard
    rw [hT]
    field_simp
    nlinarith
  by_contra hcon
  have hreachall : ∀ e ∈ P, ∃ i, ∃ t, 0 ≤ t ∧ t ≤ T ∧ γ i t = e.pos := by
    intro e he
    by_contra hne
    have hne' : ∀ i, ¬ ∃ t, 0 ≤ t ∧ t ≤ T ∧ γ i t = e.pos := fun i => not_exists.mp hne i
    refine hcon ⟨e, he, ?_⟩
    intro i t ht0 ht1
    by_contra hcon'
    exact hne' i ⟨t, ht0, ht1, hcon'⟩
  have hcount := counting_bound hk γ hstart hspeed P hP d hd hsep T hT1 hreachall
  have hcard' : (k : ℝ) + 2 ≤ P.card := by exact_mod_cast hPcard
  rw [hT] at hcount
  have hPcard1 : (1 : ℝ) ≤ P.card := by exact_mod_cast (Finset.card_pos.mpr hP)
  field_simp at hcount
  nlinarith [hd]


/-! ## The models, one per variant of the family with the domain `disk` -/

/-! ## The models are the models of the survey's variants

The assumptions of each model are literally the assumptions the survey records for
that variant, and solving the goal of a model means meeting the task of the
variant. -/

/-! ## The statements of the survey's bounds

The sharp bounds of the survey are **not proved here**: they are stated as `stmt_`
propositions over the models above, so that the models carry the claims of the
survey in the shape the framework expects (`Claims.evacuation`).  The reason each of
them is not proved is given in its docstring; the common reason is the length of the
geometric analysis (the counting of the arcs of the boundary that the robots can
explore by a given time, and the shape of the paths that meet the boundary at the
right place). -/

/-- The **optimal evacuation time** of a family of strategies: some strategy
achieves it, and no strategy that solves every instance does better. -/
def OptimalTime {A W : Type} (solves : A → W → Prop) (time : A → ℝ) (T : ℝ) : Prop :=
  (∃ alg : A, (∀ w, solves alg w) ∧ time alg = T) ∧
  (∀ alg : A, (∀ w, solves alg w) → T ≤ time alg)

/-- The optimal evacuation time of a family of strategies lies between `lo` and
`hi`. -/
def OptimalTimeBetween {A W : Type} (solves : A → W → Prop) (time : A → ℝ)
    (lo hi : ℝ) : Prop :=
  (∃ alg : A, (∀ w, solves alg w) ∧ time alg ≤ hi) ∧
  (∀ alg : A, (∀ w, solves alg w) → lo ≤ time alg)

/-- **Statement.**  With `k` wireless robots the evacuation time is `3 + π/k` up to
`O(k^{-4/3})` [Czyzowicz2014Evacuating]: `C` is the constant of the error term.  Not
proved here. -/
def stmt_disk_many_wireless_between (k : ℕ) (_hk : 1 ≤ k) (C : ℝ) : Prop :=
  1 ≤ k ∧ OptimalTimeBetween
    (fun alg : UnitStrategy k OneExit OneExit.exits => fun w =>
      GoalAll alg.γ OneExit.exits alg.T w)
    (fun alg => alg.T) (3 + Real.pi / k)
    (3 + Real.pi / k + C / (k : ℝ) ^ (4 / 3 : ℝ))

/-- **Statement.**  With `k` face-to-face robots the evacuation time is `3 + 2π/k` up
to `O(k^{-2})` [Czyzowicz2014Evacuating]: `C` is the constant of the error term.
Not proved here. -/
def stmt_disk_many_f2f_between (k : ℕ) (_hk : 1 ≤ k) (C : ℝ) : Prop :=
  1 ≤ k ∧ OptimalTimeBetween
    (fun alg : F2FStrategy k OneExit OneExit.exits => fun w =>
      GoalAll alg.γ OneExit.exits alg.T w)
    (fun alg => alg.T) (3 + 2 * Real.pi / k - C / (k : ℝ) ^ 2)
    (3 + 2 * Real.pi / k)

/-- **Statement.**  In priority evacuation with `σ` servants, the queen is evacuated
in at most `2 + 4(√2 - 1)π/σ` [Czyzowicz2018Priority], and at least
`1 + (2/σ) arccos(-2/σ) + √(1 - 4/σ²)`.  Not proved here. -/
def stmt_disk_priority_between (σ : ℕ) (_hσ : 2 ≤ σ) : Prop :=
  2 ≤ σ ∧ OptimalTimeBetween
    (fun alg : UnitStrategy (σ + 1) OneExit OneExit.exits => fun w =>
      GoalQueen alg.γ OneExit.exits alg.T 0 w)
    (fun alg => alg.T)
    (1 + 2 / (σ : ℝ) * Real.arccos (-2 / (σ : ℝ)) +
      Real.sqrt (1 - 4 / (σ : ℝ) ^ 2))
    (2 + 4 * (Real.sqrt 2 - 1) * Real.pi / (σ : ℝ))

/-- **Statement.**  With speeds `1` and `v ≥ 2.75`, two wireless robots evacuate the
disk optimally in `(1 + 2 arccos(-2/v))/v + √(1 - 4/v²)`
[Lamprou2020Fast].  Not proved here. -/
def stmt_disk_two_speeds_optimal (v : ℝ) (_hv : 2.75 ≤ v) : Prop :=
  2.75 ≤ v ∧ OptimalTime
    (fun alg : SpeedStrategy 2 SpeedsInstance SpeedsInstance.exits SpeedsInstance.speed =>
      fun w => GoalAll alg.γ SpeedsInstance.exits alg.T w)
    (fun alg => alg.T)
    ((1 + 2 * Real.arccos (-2 / v)) / v + Real.sqrt (1 - 4 / v ^ 2))

/-- **Statement (the lower bound of [Czyzowicz2014Evacuating], in the form of a
bound on the first discovery of the exit).**  With `k` robots, the exit cannot be
found before time `1 + 2π/k` in the worst case: for every strategy there is a
position of the exit that no robot reaches before that time.

The reason this is not proved here: the argument counts the arcs of the boundary
that the robots can explore by a given time (each robot needs one unit of time to
reach the boundary, and then sweeps the boundary at unit speed, so together they
explore at most `k (t - 1)` of the `2π` of the circumference).  That is a statement
about the *measure* of the explored arcs, and the measure of the circle is not
formalised in this file. -/
def stmt_first_discovery_ge {k : ℕ} (_hk : 1 ≤ k)
    (γ : OneExit → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  1 ≤ k ∧ ∃ w : OneExit, ∀ i, ∀ t, 0 ≤ t → t < 1 + 2 * Real.pi / k → γ w i t ≠ w.exit.pos

/-- **Statement (the average case, [Chuangpishit2019Average]).**  The average
evacuation time of one robot, over the position of the exit, is `1 + π`: the robot
walks to the boundary and then around it, and the arc it has to walk is uniform on
`[0, 2π]`, whose mean is `π`.  Not proved here: it needs the measure of the
circle. -/
def stmt_avg_one_robot : Prop :=
  (1 / (2 * Real.pi)) * ∫ θ in Set.Icc (0 : ℝ) (2 * Real.pi), (1 + θ) = 1 + Real.pi

end MobilityMatters.Survey.EvacuationDisk
