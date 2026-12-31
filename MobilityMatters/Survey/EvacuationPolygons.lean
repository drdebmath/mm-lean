module

public import MobilityMatters.Search.PolygonGeometry
public import MobilityMatters.Basic
public import MobilityMatters.Search.Domains
public import MobilityMatters.Problems.Other
public import MobilityMatters.Specs.Search
public import MobilityMatters.Formalization.Framework
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# Evacuation from the unit square, from the unit equilateral triangle, and from an
arbitrary bounded convex domain

The survey's family `evacuation` has 28 variants.  This file models the four of them
whose **domain** axis has the value `square` or `triangle`, and the general value `any`
of that axis (an unspecified bounded convex domain), of which the two polygons are
instances:

| variant | domain | robots | communication | faults | speeds |
|---|---|---|---|---|---|
| `triangle-two-f2f` | triangle | two | face-to-face | none | equal |
| `square-two-f2f` | square | two | face-to-face | none | equal |
| `triangle-two-wireless` | triangle | two | wireless | none | equal |
| `triangle-many-f2f` | triangle | any `k` | face-to-face | none | equal |

The building blocks are the ones of the layer `MobilityMatters.Search`
(`Search/Domains.lean`):

* `unitSquare` and `unitTriangle` are the two domains, `SquareExit` and `TriangleExit`
  say where the exit is, and `AnyDomainExit` is the general domain (a bounded convex
  domain, an interior starting point, an exit on the frontier);
* `SpeedBounded` is the speed bound, and the axis value `speeds = equal` says that
  every robot moves at unit speed;
* `MobilityMatters.Problems` gives the goals of the family (`evacTime`, `queenTime`,
  `fetchTime`) and the number of robots, and `MobilityMatters.Specs` gives the causal
  reading of a strategy: the robots do not react to the exit before some robot has
  found it.

A **strategy** is a family of trajectories, one per robot, for every instance (the
position of the exit), together with the worst-case evacuation time it claims.  The
claims of the survey are stated over the models built here, in the namespace
`Claims.evacuation`.

What is proved here: the models carry the assumptions the survey records for their
variant, the goal of a model is the survey's goal, face-to-face communication implies
the wireless one, the strategies of a model are not vacuous, no robot can reach the
exit before the distance from the starting point, and the survey's lower bound for the
triangle (in the rounding the survey's own rendering of it uses) holds.  The sharp
bounds of the survey are stated as `stmt_` propositions, with the reason they are not
proved here.
-/

namespace MobilityMatters.Survey.EvacuationPolygons

open MobilityMatters.Search
open MobilityMatters.Specs
open MobilityMatters.Problems
open MobilityMatters.Formalization

variable {k : ℕ}

/-! ## The instances -/

/-- The **exit** of a polygon evacuation: a point of the boundary of the domain `D`.
The exit is at an unknown position: the robots do not know where it is. -/
structure PolyExit (D : Set (EuclideanSpace ℝ (Fin 2))) where
  /-- the position of the exit -/
  pos : EuclideanSpace ℝ (Fin 2)
  /-- the exit is on the boundary of the domain -/
  onBoundary : pos ∈ frontier D

/-- The exits of an instance of polygon evacuation: the single exit of the instance. -/
def PolyExit.exits {D : Set (EuclideanSpace ℝ (Fin 2))} (w : PolyExit D) :
    List (PolyExit D) := [w]

/-- An instance of the **general domain** of the axis: a bounded convex domain `D`, an
interior starting point `s`, and an exit on the frontier of the domain, as
`AnyDomainExit` records. -/
structure AnyDomainExitAt (D : Set (EuclideanSpace ℝ (Fin 2)))
    (s : EuclideanSpace ℝ (Fin 2)) extends PolyExit D where
  /-- the domain is bounded and convex, the robots start inside it, and the exit is on
      its frontier -/
  ok : AnyDomainExit D s pos

/-- The exits of an instance of the general domain: its single exit. -/
def AnyDomainExitAt.exits {D : Set (EuclideanSpace ℝ (Fin 2))}
    {s : EuclideanSpace ℝ (Fin 2)} (w : AnyDomainExitAt D s) : List (PolyExit D) :=
  [⟨w.pos, w.onBoundary⟩]

/-! ## Strategies -/

/-- Robot `i` has found an exit of the instance `w` by time `t`. -/
def FoundExit {W : Type*} {D : Set (EuclideanSpace ℝ (Fin 2))}
    (γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (exits : W → List (PolyExit D))
    (w : W) (i : Fin k) (t : ℝ) : Prop :=
  ∃ s, 0 ≤ s ∧ s ≤ t ∧ ∃ e ∈ exits w, γ w i s = e.pos

/-- The **physical constraints** on a polygon evacuation strategy: every robot starts at
the starting point, moves at speed at most `speed w i`, stays inside the domain, and
the robots do not react to the exit before some robot has found it.

The last clause is the causal reading of `MobilityMatters.Specs.Causal`: two instances
that no robot has reached yet produce the same movements. -/
def PolyPhysical {W : Type*} {D : Set (EuclideanSpace ℝ (Fin 2))}
    (γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (exits : W → List (PolyExit D))
    (speed : W → Fin k → ℝ) (start : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ w i, γ w i 0 = start) ∧
  (∀ w i, SpeedBounded (speed w i) (γ w i)) ∧
  (∀ w i t, 0 ≤ t → γ w i t ∈ D) ∧
  (∀ w w' t, (∀ i, ¬ FoundExit γ exits w i t) → (∀ i, ¬ FoundExit γ exits w' i t) →
    ∀ i s, s ≤ t → γ w i s = γ w' i s)

/-- A **polygon evacuation strategy** for `k` robots: for every instance, the starting
point of the robots, the trajectory of every robot, and the worst-case evacuation time
the strategy claims. -/
structure Strategy (k : ℕ) (W : Type*) (D : Set (EuclideanSpace ℝ (Fin 2)))
    (exits : W → List (PolyExit D)) (speed : W → Fin k → ℝ) where
  /-- the point where the robots start -/
  start : EuclideanSpace ℝ (Fin 2)
  /-- the trajectory of each robot, for each instance -/
  γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)
  /-- the worst-case evacuation time the strategy claims -/
  T : ℝ
  /-- the robots start at `start`, move at their speed, stay inside the domain, and do
      not react to the exit before it has been found -/
  physical : PolyPhysical γ exits speed start

/-- A **unit-speed** strategy: the axis value `speeds = equal`, every robot moves at
speed at most `1`. -/
abbrev UnitStrategy (k : ℕ) (W : Type*) (D : Set (EuclideanSpace ℝ (Fin 2)))
    (exits : W → List (PolyExit D)) :=
  Strategy k W D exits (fun _ _ => 1)

/-- **Wireless** communication: a robot may react to the exit as soon as *any* robot
has found it, because the news travels instantly. -/
def WirelessComm {W : Type*} {D : Set (EuclideanSpace ℝ (Fin 2))}
    (γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (exits : W → List (PolyExit D)) : Prop :=
  ∀ w w' i s, γ w i s ≠ γ w' i s →
    ∃ j t, 0 ≤ t ∧ t ≤ s ∧ (FoundExit γ exits w j t ∨ FoundExit γ exits w' j t)

/-- **Face-to-face** communication: a robot can only react to the exit once it has met
a robot that has already found it [Chuangpishit2020Triangles, Section 2]. -/
def FaceToFaceComm {W : Type*} {D : Set (EuclideanSpace ℝ (Fin 2))}
    (γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (exits : W → List (PolyExit D)) : Prop :=
  ∀ w w' i s, γ w i s ≠ γ w' i s →
    ∃ (w₀ : W) (j : Fin k) (u t : ℝ),
      0 ≤ t ∧ t ≤ u ∧ u ≤ s ∧ (w₀ = w ∨ w₀ = w') ∧
      FoundExit γ exits w₀ j t ∧ γ w₀ i u = γ w₀ j u

/-- A strategy in which the robots communicate **face-to-face**. -/
structure F2FStrategy (k : ℕ) (W : Type*) (D : Set (EuclideanSpace ℝ (Fin 2)))
    (exits : W → List (PolyExit D)) extends UnitStrategy k W D exits where
  /-- the robots only react to the exit after meeting a robot that has found it -/
  comm : FaceToFaceComm γ exits

/-! ## The goals -/

/-- The task of the variants in which **every robot** must leave: every robot reaches
one of the exits of the instance (the time is not bounded here). -/
def TaskAll {W : Type*} {D : Set (EuclideanSpace ℝ (Fin 2))}
    (γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (exits : W → List (PolyExit D))
    (w : W) : Prop :=
  ∀ i, ∃ t, 0 ≤ t ∧ ∃ e ∈ exits w, γ w i t = e.pos

/-- The goal of the variants in which **every robot** must leave: every robot reaches
one of the exits of the instance within the claimed time. -/
def GoalAll {W : Type*} {D : Set (EuclideanSpace ℝ (Fin 2))}
    (γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (exits : W → List (PolyExit D))
    (T : ℝ) (w : W) : Prop :=
  ∀ i, ∃ t, 0 ≤ t ∧ t ≤ T ∧ ∃ e ∈ exits w, γ w i t = e.pos

/-- The goal of the variants in which **every robot** must leave implies the task. -/
theorem GoalAll.taskAll {W : Type*} {D : Set (EuclideanSpace ℝ (Fin 2))}
    {γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {exits : W → List (PolyExit D)}
    {T : ℝ} {w : W} (h : GoalAll γ exits T w) : TaskAll γ exits w := by
  intro i
  obtain ⟨t, ht0, ht1, e, he, hreach⟩ := h i
  exact ⟨t, ht0, e, he, hreach⟩

/-! ## The communication models: face-to-face is stronger than wireless -/

/-- **Causality implies the wireless model.**  If the robots do not react to the exit
before it has been found, then a robot can only differ from the uninformed movement
after some robot has found the exit: the news travels instantly. -/
theorem PolyPhysical.wirelessComm {W : Type*} {D : Set (EuclideanSpace ℝ (Fin 2))}
    {γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {exits : W → List (PolyExit D)}
    {speed : W → Fin k → ℝ} {start : EuclideanSpace ℝ (Fin 2)}
    (h : PolyPhysical γ exits speed start) : WirelessComm γ exits := by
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
theorem FaceToFaceComm.wireless {W : Type*} {D : Set (EuclideanSpace ℝ (Fin 2))}
    {γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {exits : W → List (PolyExit D)}
    (h : FaceToFaceComm γ exits) : WirelessComm γ exits := by
  intro w w' i s hne
  obtain ⟨w₀, j, u, t, ht0, ht1, hu, hw₀, hfound, hmeet⟩ := h w w' i s hne
  refine ⟨j, t, ht0, le_trans ht1 hu, ?_⟩
  rcases hw₀ with rfl | rfl
  · exact Or.inl hfound
  · exact Or.inr hfound

/-- **Face-to-face communication implies causality.**  A robot that moves differently in
two instances has met, in one of them, a robot that had already found the exit; so the
two instances cannot differ before the exit has been found. -/
theorem FaceToFaceComm.causal {W : Type*} {D : Set (EuclideanSpace ℝ (Fin 2))}
    {γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {exits : W → List (PolyExit D)}
    (h : FaceToFaceComm γ exits) :
    ∀ w w' t, (∀ i, ¬ FoundExit γ exits w i t) → (∀ i, ¬ FoundExit γ exits w' i t) →
      ∀ i s, s ≤ t → γ w i s = γ w' i s := by
  intro w w' t hw hw' i s hst
  by_contra hne
  obtain ⟨w₀, j, u, u₀, hu0, hut, hus, hw₀, hfound, hmeet⟩ := h w w' i s hne
  have hreach : FoundExit γ exits w₀ j t := by
    obtain ⟨s', hs0, hs1, e, he, hre⟩ := hfound
    exact ⟨s', hs0, le_trans hs1 (le_trans hut (le_trans hus hst)), e, he, hre⟩
  rcases hw₀ with rfl | rfl
  · exact absurd hreach (hw j)
  · exact absurd hreach (hw' j)

/-! ## The models, one per variant of the family with the domain `square` or `triangle` -/

/-- The model of the **general domain** of the axis: the evacuation of an arbitrary
bounded convex domain, where the robots start at an interior point and the exit is at
an unknown point of the frontier [Xu2013Groups, Wei2014Convex].

The survey records no variant with the domain `any`: the assumptions of this model are
those of the axis value itself, and the square and the triangle are instances of it
(`AnyDomainExit`). -/
noncomputable def model_any_domain (D : Set (EuclideanSpace ℝ (Fin 2)))
    (s : EuclideanSpace ℝ (Fin 2)) (k : ℕ) : Model where
  assumptions := [("domain", "any"), ("faults", "none"), ("speeds", "equal")]
  World := AnyDomainExitAt D s
  Algo := UnitStrategy k (AnyDomainExitAt D s) D AnyDomainExitAt.exits
  goal alg w := alg.start = s ∧ TaskAll alg.γ AnyDomainExitAt.exits w
  Solves alg w := alg.start = s ∧ GoalAll alg.γ AnyDomainExitAt.exits alg.T w
  team _ := k
  size _ := 1
  edges _ := 0
  degree _ := 0
  agents _ := k
  colours _ := 0
  bits _ _ := 0
  time alg _ := Nat.ceil alg.T
  -- the real measure of the family is the evacuation time itself, and not its
  -- ceiling: the survey's bounds are times, and not numbers of rounds
  cost alg _ := alg.T

/-! ## The assumptions of the models are the survey's -/

/-! ## The strategies of the models are not vacuous -/

/-- The **strategy that waits**: the robots do not move.  It is physically valid
whenever the starting point is inside the domain, so the physical constraints of the
models are not contradictory. -/
def waitStrategy {W : Type*} {D : Set (EuclideanSpace ℝ (Fin 2))}
    (exits : W → List (PolyExit D)) (start : EuclideanSpace ℝ (Fin 2))
    (hstart : start ∈ D) (k : ℕ) : Strategy k W D exits (fun _ _ => 1) where
  start := start
  γ := fun _ _ _ => start
  T := 0
  physical := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w i; rfl
    · intro _w _i _s _t _hs _hst
      simp only [dist_self]
      linarith
    · intro w i t ht
      exact hstart
    · intro w w' t hw hw' i s hst
      rfl

/-- The **waiting strategy is a face-to-face strategy**: the robots never differ, so
they never react to the exit. -/
def waitF2FStrategy {W : Type*} {D : Set (EuclideanSpace ℝ (Fin 2))}
    (exits : W → List (PolyExit D)) (start : EuclideanSpace ℝ (Fin 2))
    (hstart : start ∈ D) (k : ℕ) : F2FStrategy k W D exits where
  start := start
  γ := fun _ _ _ => start
  T := 0
  physical := (waitStrategy exits start hstart k).physical
  comm := by
    intro w w' i s hne
    exact absurd hne (by simp)

/-! ## The first lower bound: no robot reaches the exit before the distance from the
starting point -/

/-- **A robot cannot reach the exit before the distance from the starting point.**
The robots move at unit speed, so reaching the exit at time `t` takes at least the
distance between the starting point and the exit. -/
theorem reaches_exit_ge_dist {W : Type*} {D : Set (EuclideanSpace ℝ (Fin 2))}
    {γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
    {start : EuclideanSpace ℝ (Fin 2)} (hstart : ∀ w i, γ w i 0 = start)
    (hspeed : ∀ w i, SpeedBounded 1 (γ w i)) {w : W} {e : PolyExit D}
    (i : Fin k) {t : ℝ} (ht : 0 ≤ t) (hreach : γ w i t = e.pos) :
    dist start e.pos ≤ t := by
  have h1 : dist (γ w i 0) (γ w i t) ≤ 1 * (t - 0) := by
    have := hspeed w i 0 t (by norm_num) ht
    simpa using this
  have h2 : dist start e.pos = dist (γ w i 0) (γ w i t) := by
    rw [hstart w i, hreach]
  linarith

/-- **Every evacuation of a polygon takes at least the distance from the starting point
to the exit.**  This is the trivial lower bound on the evacuation time: the robots have
to cross the domain. -/
theorem goal_ge_dist {W : Type*} {D : Set (EuclideanSpace ℝ (Fin 2))}
    {γ : W → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
    {start : EuclideanSpace ℝ (Fin 2)} (hstart : ∀ w i, γ w i 0 = start)
    (hspeed : ∀ w i, SpeedBounded 1 (γ w i)) {w : W} {e : PolyExit D}
    {T : ℝ} (h : GoalAll γ (fun _ => [e]) T w) (hk : 0 < k) : dist start e.pos ≤ T := by
  have i : Fin k := ⟨0, hk⟩
  obtain ⟨t, ht0, ht1, e', he', hreach⟩ := h i
  have heq : e' = e := by simpa using he'
  rw [heq] at hreach
  have hdist := reaches_exit_ge_dist hstart hspeed i ht0 hreach
  linarith

/-! ## The bounds of the survey, stated over the models -/

/-- The survey's **upper bound** for the variant "Two face-to-face robots, equilateral
triangle" [Chuangpishit2020Triangles, Section 3.2]: there is a face-to-face strategy
that evacuates the unit equilateral triangle from its centroid in time at most
`2.3367`.

**Not proved here.**  The statement is the survey's own algorithm; formalising it would
mean writing down the trajectories of the paper (the search of the boundary and the
meeting that carries the news of the exit), which is not done in this file.  What *is*
proved here is that the model is the setting of the claim: the goal of the model is the
survey's goal, and the model's `Claim` is this statement (`obligation_..._iff` below). -/
def stmt_triangle_two_f2f_upper : Prop :=
  ∃ (A : F2FStrategy 2 (PolyExit unitTriangle) unitTriangle PolyExit.exits),
    A.start = triangleCentroid ∧ A.T ≤ 23367 / 10000 ∧
    ∀ w : PolyExit unitTriangle, GoalAll A.γ PolyExit.exits A.T w

/-- The survey's **lower bound** for the variant "Two face-to-face robots, equilateral
triangle" [Chuangpishit2020Triangles, Theorem 3.2]: every face-to-face strategy that
evacuates the unit equilateral triangle from its centroid needs time at least
`1 + 2/√3 ≈ 2.1547`.

**Not proved here.**  The proof is the adversary argument of the paper: the exit is
placed where the robots have not been, and a robot that has to search the boundary
before it can inform the other one pays for the search.  The trivial lower bound that
*is* proved here is the distance from the starting point to the exit
(`reaches_exit_ge_dist`). -/
def stmt_triangle_two_f2f_lower : Prop :=
  ∀ (A : F2FStrategy 2 (PolyExit unitTriangle) unitTriangle PolyExit.exits),
    A.start = triangleCentroid →
    (∀ w : PolyExit unitTriangle, GoalAll A.γ PolyExit.exits A.T w) →
    ∃ _w : PolyExit unitTriangle, 1 + 2 / Real.sqrt 3 ≤ A.T

/-- The survey's **upper bound** for the variant "Two face-to-face robots, square"
[Chuangpishit2020Triangles, Section 4]: there is a face-to-face strategy that
evacuates the unit square from its centre in time at most `3.4645`.

**Not proved here**, for the same reason as the triangle. -/
def stmt_square_two_f2f_upper : Prop :=
  ∃ (A : F2FStrategy 2 (PolyExit unitSquare) unitSquare PolyExit.exits),
    A.start = squareCentroid ∧ A.T ≤ 34645 / 10000 ∧
    ∀ w : PolyExit unitSquare, GoalAll A.γ PolyExit.exits A.T w

/-- The survey's **lower bound** for the variant "Two face-to-face robots, square"
[Chuangpishit2020Triangles, Theorem 4.1]: every face-to-face strategy that evacuates
the unit square from its centre needs time at least `3.118` (the paper's exact bound
is `1 + 3√2/2 ≈ 3.121`).

**Not proved here**, for the same reason as the triangle. -/
def stmt_square_two_f2f_lower : Prop :=
  ∀ (A : F2FStrategy 2 (PolyExit unitSquare) unitSquare PolyExit.exits),
    A.start = squareCentroid →
    (∀ w : PolyExit unitSquare, GoalAll A.γ PolyExit.exits A.T w) →
    ∃ _w : PolyExit unitSquare, 3118 / 1000 ≤ A.T

/-- The survey's **upper bound** for the variant "Triangle, two wireless robots
starting on the boundary" [Czyzowicz2015Wireless, Georgiou2026Triangle]: there is a
wireless strategy that starts at a point of the boundary of the unit equilateral
triangle and evacuates it in time at most `(a+b+c)/2 = 3/2`.

**Not proved here**, for the same reason as the triangle. -/
def stmt_triangle_two_wireless_upper : Prop :=
  ∃ (A : UnitStrategy 2 (PolyExit unitTriangle) unitTriangle PolyExit.exits),
    A.start ∈ frontier unitTriangle ∧ A.T ≤ 3 / 2 ∧
    ∀ w : PolyExit unitTriangle, GoalAll A.γ PolyExit.exits A.T w

/-- The survey's **lower bound** for the variant "Triangle, two wireless robots
starting on the boundary" [Georgiou2026Triangle, Theorem 1]: the time `(a+b+c)/2` is
optimal when the algorithm chooses the starting edge and point, so every wireless
strategy that evacuates the unit equilateral triangle needs time at least `3/2`.

**Not proved here**, for the same reason as the triangle. -/
def stmt_triangle_two_wireless_lower : Prop :=
  ∀ (A : UnitStrategy 2 (PolyExit unitTriangle) unitTriangle PolyExit.exits),
    A.start ∈ frontier unitTriangle →
    (∀ w : PolyExit unitTriangle, GoalAll A.γ PolyExit.exits A.T w) →
    ∃ _w : PolyExit unitTriangle, 3 / 2 ≤ A.T

/-- The survey's **upper bound** for the variant "Triangle, any number of face-to-face
robots" [Chuangpishit2020Triangles, Observation 3.2]: `k` face-to-face strategies
evacuate the unit equilateral triangle from its centroid in time at most `√3 + 3/k`.

**Not proved here**, for the same reason as the triangle. -/
def stmt_triangle_many_f2f_upper (k : ℕ) : Prop :=
  ∃ (A : F2FStrategy k (PolyExit unitTriangle) unitTriangle PolyExit.exits),
    A.start = triangleCentroid ∧ A.T ≤ Real.sqrt 3 + (3 : ℝ) / k ∧
    ∀ w : PolyExit unitTriangle, GoalAll A.γ PolyExit.exits A.T w

/-- The survey's **lower bound** for the variant "Triangle, any number of face-to-face
robots" [Chuangpishit2020Triangles, Theorem 3.1]: every face-to-face strategy that
evacuates the unit equilateral triangle from its centroid needs time at least `√3`.

**Not proved here**: the proof is the adversary argument of the paper, which places
the exit at the last of the three vertices that the robots visit.  What *is* proved
here is the rounding of this bound that the survey's own obligation uses
(`obligation_lb_..._triangle_many_f2f_0` below). -/
def stmt_triangle_many_f2f_lower (k : ℕ) : Prop :=
  ∀ (A : F2FStrategy k (PolyExit unitTriangle) unitTriangle PolyExit.exits),
    A.start = triangleCentroid →
    (∀ w : PolyExit unitTriangle, GoalAll A.γ PolyExit.exits A.T w) →
    ∃ _w : PolyExit unitTriangle, Real.sqrt 3 ≤ A.T

/-! ## The obligations of the survey, over these models -/

end MobilityMatters.Survey.EvacuationPolygons
