module

public import MobilityMatters.Survey.UniformCircleFormation.Goal
public import MobilityMatters.Assemble.PlaneEventModel
public import MobilityMatters.Plane.LCM
public import Mathlib.Analysis.Convex.Independent

@[expose] public section

/-!
# UCF, opaque robots with lights, ASYNC: the phase contract (hub task #6287)

An abstract form of the ASYNC event runs of `model_opaque_lights`, without the engine's types, and
the contract a **phase** of the solver meets. `Compose.lean` proves that phases compose and branch;
`Bridge.lean` proves that a solver in this form is a program of the model.

* A robot has one frame for the whole run, as in the sources ([Feletti2024Optimal] sect. 2;
  `framePersistence := .perRun`). Only the linear part of the frame (`loc`, `glo`) matters, because
  a rule reads and returns vectors relative to the robot's own position.
* A *Look* stores the colour and the destination that the rule computes from the view (`APh.pend`),
  *Compute* writes the colour, and the robot then moves along the segment (`APh.move`); other robots
  see it at any point of the segment.
* `Solvable Pre Post`: one rule with finitely many colours that takes every team of at least three
  from a quiet configuration with `Pre` to a quiet one with `Post` in a constant number of epochs.
  The `exit` clause lets the next phase start: a robot that shows the last colour and sees only the
  last colour knows that every robot has finished and that nothing moves.

| Source | Lean name | Status |
|---|---|---|
| [Feletti2024Optimal] sect. 2 (model) | `ASt.next`, `arun`, `AEpochs` | DEFINED |
| [Feletti2024Optimal] sect. 3, Figure 3 (transitions between configurations) | `Spec`, `Solvable` | DEFINED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant

open MobilityMatters.Plane
open MobilityMatters.Assemble.PlaneEvents

noncomputable section

/-- The phase of a robot: waiting, holding the outcome of its *Look*, or moving to `y`. -/
inductive APh (C : Type) where
  | idle : APh C
  | pend (c : C) (y : P) : APh C
  | move (y : P) : APh C

/-- The state of an abstract ASYNC run: positions, colours and phases. -/
structure ASt (n : ℕ) (C : Type) where
  pos : Config n
  col : Fin n → C
  ph : Fin n → APh C

/-- A **rule**: from the robot's own colour and its view (relative local positions with colours, its
own `(0, colour)` included), the new colour and the local displacement. -/
abbrev Rule (C : Type) := C → Finset (P × C) → C × P

/-- The local vector of the global vector `v`: the linear part of `Frame.toLocal`. -/
def loc (f : Frame) (v : P) : P :=
  WithLp.toLp 2 (f.scale • f.R.mulVec (WithLp.ofLp v))

/-- The global vector of the local vector `v`: the linear part of `Frame.toGlobal`. -/
def glo (f : Frame) (v : P) : P :=
  WithLp.toLp 2 (f.scale⁻¹ • f.R.transpose.mulVec (WithLp.ofLp v))

open Classical in
/-- The **view** of robot `i`: itself and the robots no third robot hides, relative to `i`. -/
def lview {n : ℕ} {C : Type} (f : Frame) (pos : Config n) (col : Fin n → C) (i : Fin n) :
    Finset (P × C) :=
  (Finset.univ.filter fun j => j = i ∨ SeesOpaque pos i j).image
    fun j => (loc f (pos j - pos i), col j)

/-- What the rule answers to robot `i` in the state `s`. -/
def out {n : ℕ} {C : Type} (R : Rule C) (f : Frame) (s : ASt n C) (i : Fin n) : C × P :=
  R (s.col i) (lview f s.pos s.col i)

open Classical in
/-- The effect of an event. -/
def ASt.next {n : ℕ} {C : Type} (R : Rule C) (f : Fin n → Frame) (s : ASt n C) :
    Ev n P → ASt n C
  | .idle => s
  | .look i =>
    match s.ph i with
    | .idle => ⟨s.pos, s.col, Function.update s.ph i
        (.pend (out R (f i) s i).1 (s.pos i + glo (f i) (out R (f i) s i).2))⟩
    | _ => s
  | .compute i =>
    match s.ph i with
    | .pend c y => ⟨s.pos, Function.update s.col i c, Function.update s.ph i (.move y)⟩
    | _ => s
  | .progress i q =>
    match s.ph i with
    | .move y => if q ∈ segment ℝ (s.pos i) y then
        ⟨Function.update s.pos i q, s.col, s.ph⟩ else s
    | _ => s
  | .arrive i =>
    match s.ph i with
    | .move y => ⟨Function.update s.pos i y, s.col, Function.update s.ph i .idle⟩
    | _ => s

/-- The abstract run from `s₀` under the events `ev`. -/
def arun {n : ℕ} {C : Type} (R : Rule C) (f : Fin n → Frame) (s₀ : ASt n C) (ev : ℕ → Ev n P) :
    ℕ → ASt n C
  | 0 => s₀
  | t + 1 => (arun R f s₀ ev t).next R f (ev t)

/-- An **epoch**: every robot looks and then completes a cycle within the times `s, …, u - 1`. -/
def AEpoch {n : ℕ} {C : Type} (σ : ℕ → ASt n C) (ev : ℕ → Ev n P) (s u : ℕ) : Prop :=
  s ≤ u ∧ ∀ i, ∃ a b, s ≤ a ∧ a ≤ b ∧ b < u ∧ (ev a = .look i ∧ (σ a).ph i = .idle) ∧
    (ev b = .arrive i ∧ ∃ y, (σ b).ph i = .move y)

/-- The times `s, …, t - 1` contain `m` consecutive epochs. -/
def AEpochs {n : ℕ} {C : Type} (σ : ℕ → ASt n C) (ev : ℕ → Ev n P) : ℕ → ℕ → ℕ → Prop
  | 0, s, t => s ≤ t
  | m + 1, s, t => ∃ u, AEpoch σ ev s u ∧ AEpochs σ ev m u t

/-- **Quiet** in the colour `c`: every robot shows `c`, and what is left of its cycle changes
neither its colour nor its position. -/
def Quiet {n : ℕ} {C : Type} (c : C) (s : ASt n C) : Prop :=
  ∀ i, s.col i = c ∧ (s.ph i = .idle ∨ s.ph i = .pend c (s.pos i) ∨ s.ph i = .move (s.pos i))

/-- A property of the configurations of every team. -/
abbrev Cfg := ∀ n : ℕ, Config n → Prop

/-- **The contract of a phase**: the rule `R`, first colour `a`, last colour `b`, `K` epochs. -/
structure Spec {C : Type} (R : Rule C) (a b : C) (K : ℕ) (Pre Post : Cfg) : Prop where
  /-- the first and the last colour differ -/
  ne : a ≠ b
  /-- a robot with the last colour does nothing -/
  stay : ∀ V, R b V = (b, 0)
  /-- a robot with the last colour that sees only the last colour: the phase is over -/
  exit : ∀ n, 3 ≤ n → ∀ (f : Fin n → Frame) (s₀ : ASt n C) (ev : ℕ → Ev n P),
    Quiet a s₀ → Pre n s₀.pos → ∀ t i, (arun R f s₀ ev t).col i = b →
      (∀ j, SeesOpaque (arun R f s₀ ev t).pos i j → (arun R f s₀ ev t).col j = b) →
      Quiet b (arun R f s₀ ev t) ∧ Post n (arun R f s₀ ev t).pos
  /-- after `K` epochs every robot shows the last colour -/
  reach : ∀ n, 3 ≤ n → ∀ (f : Fin n → Frame) (s₀ : ASt n C) (ev : ℕ → Ev n P),
    Quiet a s₀ → Pre n s₀.pos → ∀ s T, AEpochs (arun R f s₀ ev) ev K s T →
      ∀ i, (arun R f s₀ ev T).col i = b

/-- **Solvable in O(1) epochs with O(1) colours**, by one rule for every team of at least three. -/
def Solvable (Pre Post : Cfg) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (R : Rule C) (a b : C) (K : ℕ), Spec R a b K Pre Post

/-! ## The configurations between the phases -/

/-- The robots are on distinct points: the start of the problem. -/
def Distinct : Cfg := fun _ c => Function.Injective c

/-- The robots are the vertices of a strictly convex polygon: every robot sees every robot. -/
def Convex : Cfg := fun _ c => Function.Injective c ∧ ConvexIndependent ℝ c

/-- The robots are on distinct points of one circle. -/
def OnCircle : Cfg := fun _ c => Function.Injective c ∧ ∃ (o : P) (r : ℝ), 0 < r ∧ ∀ i, dist (c i) o = r

/-- The robots form a regular polygon. -/
def Regular : Cfg := fun _ c => IsRegularPolygon c

/-- **All points of `S` are equivalent**: a distance-preserving map of `S` to itself takes any point
to any other. On a circle these are the regular and the biangular sets
([Feletti2024Optimal] sect. 2.1.1, `|Φ| = n`). -/
def AllEquivalent (S : Finset P) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ e : P → P, (∀ a ∈ S, e a ∈ S) ∧ e x = y ∧
    ∀ a ∈ S, ∀ b ∈ S, dist (e a) (e b) = dist a b

open Classical in
/-- The occupied points. -/
def pts {n : ℕ} (c : Config n) : Finset P := Finset.univ.image c

end

end MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant
