module

public import MobilityMatters.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic

@[expose] public section

/-!
# Search in geometric domains

Axes `communication`, `faults`, `speeds` and `algorithm`, and the problem-specific
domains of evacuation, linear search and patrolling.

A robot's trajectory is a function `ℝ≥0 → X` into the domain `X` (a metric space),
`1`-Lipschitz for unit speed, `v`-Lipschitz for speed `v`.
-/

namespace MobilityMatters.Search

open AtlasAxis

variable {X : Type*} {k : ℕ}

/-- A trajectory with maximum speed `v`. -/
def SpeedBounded [PseudoMetricSpace X] (v : ℝ) (γ : ℝ → X) : Prop :=
  ∀ s t, 0 ≤ s → s ≤ t → dist (γ s) (γ t) ≤ v * (t - s)

/-! ## Speeds -/

-- atlas: search-in-geometric-domains/speeds/distinct
/-- **Distinct speeds**: robot `i` has its own maximum speed `v i`, known to all. -/
def DistinctSpeeds [PseudoMetricSpace X] (v : Fin k → ℝ) (γ : Fin k → ℝ → X) : Prop :=
  (∀ i, 0 < v i) ∧ ∀ i, SpeedBounded (v i) (γ i)

-- atlas: search-in-geometric-domains/speeds/equal
/-- **Equal speeds**: all robots move at most at unit speed. -/
def EqualSpeeds [PseudoMetricSpace X] (γ : Fin k → ℝ → X) : Prop := ∀ i, SpeedBounded 1 (γ i)

/-- Equal speeds are the special case of distinct speeds in which every robot has maximum speed `1`. -/
theorem EqualSpeeds.distinct [PseudoMetricSpace X] {γ : Fin k → ℝ → X} (h : EqualSpeeds γ) :
    DistinctSpeeds (fun _ => 1) γ := ⟨fun _ => one_pos, h⟩

/-! ## Communication

When does robot `j` learn what robot `i` knew at time `s`? `Learns i j s t` says that
the information is available to `j` at time `t ≥ s`. -/

-- atlas: search-in-geometric-domains/communication/f2f
/-- **Face-to-face**: information passes only when two robots are at the same point
at the same time. -/
def FaceToFace (γ : Fin k → ℝ → X) (i j : Fin k) (s t : ℝ) : Prop :=
  i = j ∨ ∃ u, s ≤ u ∧ u ≤ t ∧ γ i u = γ j u

-- atlas: search-in-geometric-domains/communication/sr
/-- **Sender/receiver**: the senders `S` transmit instantly at any distance to the
others; receivers never transmit. -/
def SenderReceiver (S : Set (Fin k)) (γ : Fin k → ℝ → X) (i j : Fin k) (s t : ℝ) : Prop :=
  FaceToFace γ i j s t ∨ (i ∈ S ∧ j ∉ S ∧ s ≤ t)

-- atlas: search-in-geometric-domains/communication/wireless
/-- **Wireless**: every robot can send to every robot instantly at any distance. -/
def Wireless (_γ : Fin k → ℝ → X) (_i _j : Fin k) (s t : ℝ) : Prop := s ≤ t

/-- Face-to-face communication is contained in sender/receiver communication: whatever passes face to face also passes in the sender/receiver model, for any set of senders `S`. -/
theorem FaceToFace.senderReceiver {S : Set (Fin k)} {γ : Fin k → ℝ → X} {i j : Fin k}
    {s t : ℝ} (h : FaceToFace γ i j s t) : SenderReceiver S γ i j s t := Or.inl h

/-- Sender/receiver communication is contained in wireless communication: for `s ≤ t`, information that reaches `j` from `i` under sender/receiver also reaches it under wireless. -/
theorem SenderReceiver.wireless {S : Set (Fin k)} {γ : Fin k → ℝ → X} {i j : Fin k}
    {s t : ℝ} (hst : s ≤ t) (_ : SenderReceiver S γ i j s t) : Wireless γ i j s t := hst

/-! ## Faults -/

/-- What robot `i` reports about the target at time `t`: `some x` claims a target at
`x`. -/
abbrev Reports (k : ℕ) (X : Type*) := Fin k → ℝ → Option X

/-- Robot `i` passes over the target `x` at time `t`. -/
def Passes (γ : Fin k → ℝ → X) (x : X) (i : Fin k) (t : ℝ) : Prop := γ i t = x

/-- A reliable robot reports the target when it passes over it, and never reports a
target where there is none. -/
def Reliable (γ : Fin k → ℝ → X) (x : X) (r : Reports k X) (i : Fin k) : Prop :=
  (∀ t, Passes γ x i t → r i t = some x) ∧ ∀ t y, r i t = some y → y = x

-- atlas: search-in-geometric-domains/faults/none
/-- **No faults**: every robot detects and reports the target. -/
def NoFaults (γ : Fin k → ℝ → X) (x : X) (r : Reports k X) : Prop := ∀ i, Reliable γ x r i

-- atlas: search-in-geometric-domains/faults/crash
/-- **Crash faults**: up to `f` robots may fail to detect or to report the target, but
never report a false one. -/
def CrashFaults (f : ℕ) (γ : Fin k → ℝ → X) (x : X) (r : Reports k X) : Prop :=
  ∃ F : Finset (Fin k), F.card ≤ f ∧ (∀ i ∉ F, Reliable γ x r i) ∧
    ∀ i ∈ F, ∀ t y, r i t = some y → y = x

-- atlas: search-in-geometric-domains/faults/byzantine
/-- **Byzantine faults**: up to `f` robots may stay silent or report a false target. -/
def ByzantineFaults (f : ℕ) (γ : Fin k → ℝ → X) (x : X) (r : Reports k X) : Prop :=
  ∃ F : Finset (Fin k), F.card ≤ f ∧ ∀ i ∉ F, Reliable γ x r i

/-- The fault-free setting is a special case of crash faults: take the empty set of faulty robots, so any budget `f` suffices. -/
theorem NoFaults.crash {f : ℕ} {γ : Fin k → ℝ → X} {x : X} {r : Reports k X}
    (h : NoFaults γ x r) : CrashFaults f γ x r :=
  ⟨∅, by simp, fun i _ => h i, by simp⟩

/-- Crash faults are a special case of Byzantine faults: the same set of at most `f` faulty robots works, since Byzantine faults only require the other robots to be reliable. -/
theorem CrashFaults.byzantine {f : ℕ} {γ : Fin k → ℝ → X} {x : X} {r : Reports k X}
    (h : CrashFaults f γ x r) : ByzantineFaults f γ x r := by
  obtain ⟨F, hF, hrel, -⟩ := h
  exact ⟨F, hF, hrel⟩

/-! ## Randomness -/

-- atlas: search-in-geometric-domains/algorithm/deterministic
/-- **Deterministic**: trajectories are fixed functions of the information received. -/
def DeterministicStrategy (Info : Type*) := Info → ℝ → X

-- atlas: search-in-geometric-domains/algorithm/randomized
/-- **Randomized**: a probability distribution over deterministic strategies, measured
by the expected competitive ratio against an oblivious adversary (the target is fixed
before the coins are tossed). -/
def RandomizedStrategy (Ω : Type*) (Info : Type*) := Ω → DeterministicStrategy (X := X) Info

/-! ## Domains (evacuation, linear search, patrolling) -/

/-- The `m`-star: `m` half-lines glued at the origin. A point is a ray index and a
distance `r ≥ 0`, with all distance-0 points identified (here, kept as a predicate). -/
def StarPoint (m : ℕ) := Fin m × NNReal

/-- Distance in the star: along one ray, or through the junction. -/
noncomputable def starDist {m : ℕ} (p q : StarPoint m) : ℝ :=
  if p.1 = q.1 then |(p.2 : ℝ) - q.2| else p.2 + q.2

-- atlas: evacuation/domain/rays
/-- **`m` rays**: `m ≥ 2` half-lines from a junction; the exit is at distance at
least `1`. -/
def RaysExit (m : ℕ) (e : StarPoint m) : Prop := 2 ≤ m ∧ 1 ≤ (e.2 : ℝ)

-- atlas: evacuation/domain/line
/-- **The infinite line**: robots start at `0`; the exit (target) is at an unknown `x`
with `|x| ≥ 1`. The line is the `2`-star. -/
def LineExit (x : ℝ) : Prop := 1 ≤ |x|

-- atlas: linear-search/domain/rays
/-- Linear search on `m ≥ 2` rays. -/
def RaysTarget (m : ℕ) (e : StarPoint m) : Prop := RaysExit m e

-- atlas: linear-search/domain/line
/-- Linear search on the line: target at `x` with `|x| ≥ 1`. -/
def LineTarget (x : ℝ) : Prop := LineExit x

/-- The competitive ratio of an evacuation time `T` against the distance `d` to the
exit. -/
noncomputable def competitiveRatio (T d : ℝ) : ℝ := T / d

/-- The closed unit disk in `ℝ²`. -/
def unitDisk : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1

-- atlas: evacuation/domain/disk
/-- **Unit disk**: start at the centre; the exit is a point of the unit circle. -/
def DiskExit (e : EuclideanSpace ℝ (Fin 2)) : Prop := e ∈ Metric.sphere 0 1

/-- The unit square `[0,1]²`. -/
def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) := {p | ∀ i, p i ∈ Set.Icc (0:ℝ) 1}

-- atlas: evacuation/domain/square
/-- **Unit square**: start at the centroid `(1/2, 1/2)`; the exit is on the boundary. -/
def SquareExit (e : EuclideanSpace ℝ (Fin 2)) : Prop :=
  e ∈ unitSquare ∧ ∃ i, e i = 0 ∨ e i = 1

/-- The equilateral triangle of unit side with vertices `(0,0)`, `(1,0)`,
`(1/2, √3/2)`. -/
noncomputable def unitTriangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ {!₂[0, 0], !₂[1, 0], !₂[1/2, Real.sqrt 3 / 2]}

-- atlas: evacuation/domain/triangle
/-- **Unit equilateral triangle**: start at the centroid; the exit is on the boundary. -/
def TriangleExit (e : EuclideanSpace ℝ (Fin 2)) : Prop := e ∈ frontier unitTriangle

-- atlas: evacuation/domain/any
/-- **Unspecified bounded domain**: a bounded convex domain, start at an interior
point, the exit on the boundary. -/
def AnyDomainExit (D : Set (EuclideanSpace ℝ (Fin 2))) (s e : EuclideanSpace ℝ (Fin 2)) :
    Prop :=
  Convex ℝ D ∧ Bornology.IsBounded D ∧ s ∈ interior D ∧ e ∈ frontier D

/-- The unit disk with start at the centre `0` and exit on the unit circle is an instance of the unspecified bounded convex domain (closed ball is convex and bounded, `0` is interior, the circle is its frontier). -/
theorem diskExit_any (e : EuclideanSpace ℝ (Fin 2)) (h : DiskExit e) :
    AnyDomainExit unitDisk 0 e := by
  refine ⟨convex_closedBall 0 1, Metric.isBounded_closedBall, ?_, ?_⟩
  · rw [unitDisk, interior_closedBall _ one_ne_zero]; simp
  · rw [unitDisk, frontier_closedBall _ one_ne_zero]; exact h

-- atlas: patrolling/domain/segment
/-- **Open fence**: the segment `[0, ℓ]`. -/
def Segment (ℓ : ℝ) : Set ℝ := Set.Icc 0 ℓ

-- atlas: patrolling/domain/circle
/-- **Closed fence**: a circle of length `ℓ`, as `ℝ / ℓℤ`. -/
abbrev Circle (ℓ : ℝ) := AddCircle ℓ

-- atlas: patrolling/domain/graph
/-- **The edges of a graph**: every point of every edge must be visited. A point of
the metric graph is an edge (as an ordered pair of adjacent nodes) and a position
`t ∈ [0, 1]` along it. -/
def EdgePoint {V : Type*} (G : SimpleGraph V) := {e : V × V // G.Adj e.1 e.2} × Set.Icc (0:ℝ) 1

/-- Patrolling idleness: the longest time some point of the fence goes unvisited.
`Idle γ T` says that every point is visited in every time window of length `T`. -/
def Idle {Y : Type*} (γ : Fin k → ℝ → Y) (fence : Set Y) (T : ℝ) : Prop :=
  ∀ y ∈ fence, ∀ s ≥ (0:ℝ), ∃ i, ∃ t ∈ Set.Icc s (s + T), γ i t = y

end MobilityMatters.Search
