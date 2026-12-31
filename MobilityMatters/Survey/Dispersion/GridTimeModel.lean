module

public import MobilityMatters.Graphs.Dynamics
public import MobilityMatters.Formalization.Framework

@[expose] public section

/-!
# A non-vacuous square-grid trajectory model for TIME lower bounds

This is a deliberate relaxation, not a local distributed algorithm: a trajectory may
use the whole instance, coordinates, the side length, and the agent's index (ID).
Only its initial positions and one-edge-per-round movement are constrained. Thus a
movement-only lower bound in this model applies also to more restrictive algorithms.
No memory or communication upper bound is asserted here.

Instances include *every* start of every positive team of size at most `s * s` on a
positive square grid. The single coordinate-route solver below works on all of them:
agent `i` goes to `(i / s, i % s)`, moving the first coordinate during the first `s`
rounds and the second afterwards. It is at its target by round `2 * s` and remains
there. Collisions before dispersion are permitted.

The idle trajectory is legal on every instance and has time measure zero. As in the
path `trajectoryModel` in `Survey/Dispersion/Proofs`, a nonsolving trajectory can have
measure zero (the infimum of the empty set of natural times is zero). Lower-bound
statements must therefore assume `Solves`; they must not prefilter the algorithm
space by a positive time requirement.

Independent of the sibling Geometry file. No local-algorithm or memory result is
encoded by the dummy non-time measures of `trajectoryModel`.
-/

namespace MobilityMatters.Survey.Dispersion.GridTime

open MobilityMatters.Graphs
open MobilityMatters.Formalization

/-- A square grid, a feasible positive team, and an arbitrary initial configuration.
The indices are available as IDs in this relaxed model. -/
structure GridInst where
  s : ℕ
  hs : 0 < s
  k : ℕ
  hk : 0 < k
  hks : k ≤ s * s
  start : Fin k → Fin s × Fin s

/-- Rooted starts are among the arbitrary starts, for every feasible positive
team and side length; in particular the world type is not empty. -/
def rootedInst (s k : ℕ) (hs : 0 < s) (hk : 0 < k) (hks : k ≤ s * s) : GridInst :=
  ⟨s, hs, k, hk, hks, fun _ => (⟨0, hs⟩, ⟨0, hs⟩)⟩

/-- The type of grid instances is nonempty: the rooted instance with side length one and one robot is an example. -/
theorem gridInst_nonempty : Nonempty GridInst :=
  ⟨rootedInst 1 1 (by decide) (by decide) (by decide)⟩

/-- The row-major target of agent `i`. Both finite-index bounds are explicit. -/
def GridInst.target (w : GridInst) (i : Fin w.k) : Fin w.s × Fin w.s :=
  (⟨i.val / w.s, (Nat.div_lt_iff_lt_mul w.hs).2
      (lt_of_lt_of_le i.isLt w.hks)⟩,
   ⟨i.val % w.s, Nat.mod_lt i.val w.hs⟩)

/-- Distinct IDs have distinct row-major targets, also when `k < s * s`. -/
theorem GridInst.target_injective (w : GridInst) : Function.Injective w.target := by
  intro i j hij
  have hx : i.val / w.s = j.val / w.s :=
    congrArg (fun p : Fin w.s × Fin w.s => p.1.val) hij
  have hy : i.val % w.s = j.val % w.s :=
    congrArg (fun p : Fin w.s × Fin w.s => p.2.val) hij
  apply Fin.ext
  calc
    i.val = i.val % w.s + w.s * (i.val / w.s) := (Nat.mod_add_div _ _).symm
    _ = j.val % w.s + w.s * (j.val / w.s) := by rw [hx, hy]
    _ = j.val := Nat.mod_add_div _ _

/-- Move monotonically toward `b`, clamping at `b` instead of overshooting. -/
def coordinate {s : ℕ} (a b : Fin s) (t : ℕ) : Fin s :=
  ⟨if a.val ≤ b.val then min (a.val + t) b.val else max (a.val - t) b.val, by
    have ha := a.isLt
    have hb := b.isLt
    split <;> omega⟩

@[simp] theorem coordinate_zero {s : ℕ} (a b : Fin s) : coordinate a b 0 = a := by
  apply Fin.ext
  simp only [coordinate, Nat.add_zero, Nat.sub_zero]
  split <;> omega

/-- Each coordinate step is a stay or a unit step, with the new value first in
the equality case. -/
theorem coordinate_step {s : ℕ} (a b : Fin s) (t : ℕ) :
    (coordinate a b (t + 1)).val = (coordinate a b t).val ∨
    (coordinate a b t).val + 1 = (coordinate a b (t + 1)).val ∨
    (coordinate a b (t + 1)).val + 1 = (coordinate a b t).val := by
  by_cases h : a.val ≤ b.val
  · simp only [coordinate, if_pos h]
    omega
  · simp only [coordinate, if_neg h]
    omega

/-- The distance to the target decreases by one at each active step, until zero.
Here `u - v + (v - u)` is the natural-number absolute difference. -/
theorem coordinate_distance {s : ℕ} (a b : Fin s) (t : ℕ) :
    (coordinate a b t).val - b.val + (b.val - (coordinate a b t).val) =
      (a.val - b.val + (b.val - a.val)) - t := by
  by_cases h : a.val ≤ b.val
  · simp only [coordinate, if_pos h]
    omega
  · simp only [coordinate, if_neg h]
    omega

/-- Every coordinate has arrived by time `s` and stays there for all later times. -/
theorem coordinate_done {s t : ℕ} (a b : Fin s) (ht : s ≤ t) :
    coordinate a b t = b := by
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  by_cases h : a.val ≤ b.val
  · simp only [coordinate, if_pos h]
    omega
  · simp only [coordinate, if_neg h]
    omega

/-- A first-coordinate unit step, with the second coordinate fixed, is legal. -/
theorem grid_step_first {s : ℕ} (x x' y : Fin s)
    (h : x'.val = x.val ∨ x.val + 1 = x'.val ∨ x'.val + 1 = x.val) :
    (x', y) = (x, y) ∨ (gridGraph s s).Adj (x, y) (x', y) := by
  rcases h with h | h | h
  · left
    exact Prod.ext (Fin.ext h) rfl
  · right
    exact Or.inr ⟨rfl, Or.inl h⟩
  · right
    exact Or.inr ⟨rfl, Or.inr h⟩

/-- A second-coordinate unit step, with the first coordinate fixed, is legal. -/
theorem grid_step_second {s : ℕ} (x y y' : Fin s)
    (h : y'.val = y.val ∨ y.val + 1 = y'.val ∨ y'.val + 1 = y.val) :
    (x, y') = (x, y) ∨ (gridGraph s s).Adj (x, y) (x, y') := by
  rcases h with h | h | h
  · left
    exact Prod.ext rfl (Fin.ext h)
  · right
    exact Or.inl ⟨rfl, Or.inl h⟩
  · right
    exact Or.inl ⟨rfl, Or.inr h⟩

/-- First move the first coordinate; after `s` rounds move the second. The fixed
phase boundary may introduce idle rounds but never permits two edges in one round. -/
def route {s : ℕ} (a b : Fin s × Fin s) (t : ℕ) : Fin s × Fin s :=
  (coordinate a.1 b.1 t, coordinate a.2 b.2 (t - s))

@[simp] theorem route_zero {s : ℕ} (a b : Fin s × Fin s) : route a b 0 = a := by
  apply Prod.ext
  · exact coordinate_zero a.1 b.1
  · change coordinate a.2 b.2 (0 - s) = a.2
    rw [Nat.zero_sub, coordinate_zero]

/-- In particular, the phase boundary is legal: the second coordinate is still
at its initial value at round `s`. -/
theorem route_step {s : ℕ} (a b : Fin s × Fin s) (t : ℕ) :
    route a b (t + 1) = route a b t ∨
      (gridGraph s s).Adj (route a b t) (route a b (t + 1)) := by
  by_cases ht : t < s
  · have h0 : t - s = 0 := by omega
    have h1 : (t + 1) - s = 0 := by omega
    simpa only [route, h0, h1] using
      grid_step_first (coordinate a.1 b.1 t) (coordinate a.1 b.1 (t + 1))
        (coordinate a.2 b.2 0) (coordinate_step a.1 b.1 t)
  · have hx0 : coordinate a.1 b.1 t = b.1 := coordinate_done _ _ (by omega)
    have hx1 : coordinate a.1 b.1 (t + 1) = b.1 := coordinate_done _ _ (by omega)
    have hy : (t + 1) - s = (t - s) + 1 := by omega
    simpa only [route, hx0, hx1, hy] using
      grid_step_second b.1 (coordinate a.2 b.2 (t - s))
        (coordinate a.2 b.2 ((t - s) + 1)) (coordinate_step a.2 b.2 (t - s))

/-- The route reaches its target by `2 * s`, permanently. -/
theorem route_done {s t : ℕ} (a b : Fin s × Fin s) (ht : 2 * s ≤ t) :
    route a b t = b := by
  apply Prod.ext
  · exact coordinate_done a.1 b.1 (by omega)
  · exact coordinate_done a.2 b.2 (by omega)

/-- A global trajectory family, uniform over all instances, IDs and times.
Legality is a predicate, not a prefilter excluding low-time nonsolvers. -/
structure Trajectory where
  pos : (w : GridInst) → ℕ → Fin w.k → Fin w.s × Fin w.s

/-- Start at the prescribed arbitrary positions; cross at most one grid edge. -/
def Trajectory.Legal (τ : Trajectory) (w : GridInst) : Prop :=
  (∀ i, τ.pos w 0 i = w.start i) ∧
    ∀ t i, τ.pos w (t + 1) i = τ.pos w t i ∨
      (gridGraph w.s w.s).Adj (τ.pos w t i) (τ.pos w (t + 1) i)

/-- Reach a dispersed configuration along a legal trajectory. This goal does
not demand stopping; the explicit witness below additionally stops forever. -/
def Trajectory.Solves (τ : Trajectory) (w : GridInst) : Prop :=
  τ.Legal w ∧ ∃ t, Function.Injective (τ.pos w t)

/-- First dispersed round; zero if no dispersed round exists. This is a TIME-only
measure, to be used in lower bounds only under a `Solves` hypothesis. -/
noncomputable def Trajectory.time (τ : Trajectory) (w : GridInst) : ℕ :=
  sInf {t | Function.Injective (τ.pos w t)}

/-- If `τ` solves `w`, the first dispersed round `τ.time w` is itself dispersed: the positions there are injective. -/
theorem Trajectory.time_spec {τ : Trajectory} {w : GridInst} (h : τ.Solves w) :
    Function.Injective (τ.pos w (τ.time w)) :=
  Nat.sInf_mem (s := {t | Function.Injective (τ.pos w t)}) h.2

/-- Any round `t` at which the positions are injective is at least `τ.time w`; `time` is a lower bound for every dispersed round. -/
theorem Trajectory.time_le {τ : Trajectory} {w : GridInst} {t : ℕ}
    (h : Function.Injective (τ.pos w t)) : τ.time w ≤ t :=
  Nat.sInf_le (s := {u | Function.Injective (τ.pos w u)}) h

/-- One explicit formula, not a per-instance choice of a solving trajectory. -/
def coordinateTrajectory : Trajectory :=
  ⟨fun w t i => route (w.start i) (w.target i) t⟩

/-- The coordinate-route trajectory is legal on every instance: it starts at the prescribed positions and crosses at most one grid edge per round. -/
theorem coordinateTrajectory_legal (w : GridInst) : coordinateTrajectory.Legal w := by
  constructor
  · intro i
    exact route_zero (w.start i) (w.target i)
  · intro t i
    exact route_step (w.start i) (w.target i) t

/-- All agents are at their distinct targets at every time at least `2 * s`. -/
theorem coordinateTrajectory_eq_target (w : GridInst) (t : ℕ) (ht : 2 * w.s ≤ t) :
    coordinateTrajectory.pos w t = w.target := by
  funext i
  exact route_done (w.start i) (w.target i) ht

/-- At every round `t ≥ 2 * w.s` the coordinate-route positions are injective, since they equal the distinct targets. -/
theorem coordinateTrajectory_dispersed (w : GridInst) (t : ℕ) (ht : 2 * w.s ≤ t) :
    Function.Injective (coordinateTrajectory.pos w t) := by
  rw [coordinateTrajectory_eq_target w t ht]
  exact w.target_injective

/-- Permanent stopping, not merely a single dispersed snapshot. -/
theorem coordinateTrajectory_stops (w : GridInst) (t : ℕ) (ht : 2 * w.s ≤ t) :
    coordinateTrajectory.pos w (t + 1) = coordinateTrajectory.pos w t := by
  rw [coordinateTrajectory_eq_target w (t + 1) (by omega),
    coordinateTrajectory_eq_target w t ht]

/-- A genuine solver on every admitted start, including agents initially alone,
simultaneous arrivals, and both `k = s * s` and `k < s * s`. -/
theorem coordinateTrajectory_solves (w : GridInst) : coordinateTrajectory.Solves w :=
  ⟨coordinateTrajectory_legal w,
    ⟨2 * w.s, coordinateTrajectory_dispersed w (2 * w.s) le_rfl⟩⟩

/-- The coordinate-route trajectory has time at most `2 * w.s` on every instance. -/
theorem coordinateTrajectory_time_le (w : GridInst) :
    coordinateTrajectory.time w ≤ 2 * w.s :=
  Trajectory.time_le (coordinateTrajectory_dispersed w (2 * w.s) le_rfl)

/-- Legal trajectories below positive time bounds exist; they are not required
to solve. In particular no lower bound is hidden in the type of algorithms. -/
def idleTrajectory : Trajectory := ⟨fun w _ => w.start⟩

/-- The idle trajectory is legal on every instance: it starts at the prescribed positions and never moves. -/
theorem idleTrajectory_legal (w : GridInst) : idleTrajectory.Legal w :=
  ⟨fun _ => rfl, fun _ _ => Or.inl rfl⟩

/-- Zero both when the start is dispersed and when idle never disperses. -/
theorem idleTrajectory_time (w : GridInst) : idleTrajectory.time w = 0 := by
  classical
  by_cases h : Function.Injective w.start
  · apply Nat.eq_zero_of_le_zero
    exact Trajectory.time_le (τ := idleTrajectory) (w := w) (t := 0) h
  · have hempty : {t | Function.Injective (idleTrajectory.pos w t)} = (∅ : Set ℕ) := by
      ext t
      change Function.Injective w.start ↔ False
      exact ⟨h, fun hf => hf.elim⟩
    change sInf {t | Function.Injective (idleTrajectory.pos w t)} = 0
    rw [hempty, Nat.sInf_empty]

/-- An already dispersed start is a genuine zero-round successful execution,
not the default time of a nonsolver. Such starts are admitted for arbitrary teams. -/
theorem idleTrajectory_solves_of_injective (w : GridInst) (h : Function.Injective w.start) :
    idleTrajectory.Solves w ∧ idleTrajectory.time w = 0 :=
  ⟨⟨idleTrajectory_legal w, ⟨0, h⟩⟩, idleTrajectory_time w⟩

/-- For every instance shape there is an admitted start with a genuine
zero-round solver, even when the team is large. -/
theorem target_start_zero_time (w : GridInst) :
    ∃ v : GridInst, v.s = w.s ∧ v.k = w.k ∧
      idleTrajectory.Solves v ∧ idleTrajectory.time v = 0 := by
  let v : GridInst := { w with start := w.target }
  exact ⟨v, rfl, rfl, idleTrajectory_solves_of_injective v w.target_injective⟩

/-- Square-grid analogue of the path trajectory model. All well-formed instances
are admitted, with arbitrary starts, and there is no local-information restriction.
`agents`, `colours` and `bits` are placeholders: use this model for TIME only. -/
noncomputable def trajectoryModel (asm : Assumptions) : Model where
  assumptions := asm
  World := GridInst
  Algo := Trajectory
  goal τ w := τ.Solves w
  Solves τ w := τ.Solves w
  team w := w.k
  size w := w.s * w.s
  edges w := 2 * w.s * (w.s - 1)
  degree w := min 4 (2 * (w.s - 1))
  agents _ := 0
  colours _ := 1
  bits _ _ := 0
  time τ w := τ.time w

/-- The goal is satisfiable by one uniform algorithm over the entire model. -/
theorem trajectoryModel_nonvacuous (asm : Assumptions) :
    ∃ τ, ∀ w, (trajectoryModel asm).Solves τ w :=
  ⟨coordinateTrajectory, coordinateTrajectory_solves⟩

/-- The model does not exclude values below a proposed positive TIME bound. -/
theorem trajectoryModel_below_bound (asm : Assumptions) (w : GridInst) (B : ℕ)
    (hB : 0 < B) :
    ∃ τ, τ.Legal w ∧ (trajectoryModel asm).time τ w < B := by
  refine ⟨idleTrajectory, idleTrajectory_legal w, ?_⟩
  change idleTrajectory.time w < B
  rw [idleTrajectory_time w]
  exact hB

end MobilityMatters.Survey.Dispersion.GridTime
