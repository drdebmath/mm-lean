module

public import MobilityMatters.Survey.MutualVisibility.Models.LightsAsyncOneAxis
public import MobilityMatters.Assemble.Plane.ComposeAdmissible

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis: the program of [Poudel2021FaultTolerant] §5 (f = 0)

Stub of hub task #1722 (split).  Status: the definitions are complete; the four rule lemmas
(`poudelProg_c`, `rule_colour_mono`, `rule_stays`, `rule_final`) are PROVED (hub task #1724, by
case analysis on the branches of `rule`).

**The program** (Algorithm 3 of [Poudel2021FaultTolerant] pp. 128-130, f = 0, three colours
`Off`, `Transit`, `Final`; local coordinates, North the common axis, the `x` axis may be
reflected, the unit arbitrary).  `South`, `line`: the seen robots strictly South of the own
point and the seen robots on its horizontal line.
* `Final`: stay, and terminate (`halt`).
* `Transit`: turn `Final` when no seen robot South is `Off` or `Transit`; never move.
* `Off`: wait while a seen robot South is `Off` or `Transit`; else, alone (no line, no South
  robot): turn `Final`; else, an endpoint of its line (seen line robots on at most one side):
  turn `Transit` and move to `dest`; else wait.
* `dest`: down by `ε / 2` and outward (away from the line neighbour) by `ε / (2 (k + 1))`, with
  `k` the least index whose direction is parallel to no ray to a seen South robot, and `ε` below
  a quarter of the South gap, a quarter of the shadow bound `shadowB` and
  `δ h / (8 (K h + δ))` (`δ` the line gap, `h` the South gap, `K` a slope bound).  This replaces
  the paper's `Visible_Area` pruning (Algorithm 4) by an explicit point; it serves the same
  purposes (stay in the strip above the South robots, see every South robot, do not block or
  meet the other endpoint of the line).

It also states the per-run statements (`EpochsStmt`, `SafetyStmt`, `ProgressStmt`) the
solver `Solver.three_colour_solver_exists` is assembled from.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models

/-- The colour `Off` (the initial colour). -/
def cOff : Fin 3 := 0
/-- The colour `Transit`. -/
def cTransit : Fin 3 := 1
/-- The colour `Final`. -/
def cFinal : Fin 3 := 2

/-- The seen robots (local position, colour) strictly South of the own point `p`. -/
noncomputable def southL (p : P) (O : Finset (P × Fin 3)) : Finset (P × Fin 3) :=
  O.filter (fun x => x.1 1 < p 1)

/-- The seen robots on the horizontal line of `p`, other than `p`. -/
noncomputable def lineL (p : P) (O : Finset (P × Fin 3)) : Finset (P × Fin 3) :=
  O.filter (fun x => x.1 1 = p 1 ∧ x.1 ≠ p)

/-- Some seen robot strictly South of `p` is not `Final`. -/
def blocked (p : P) (O : Finset (P × Fin 3)) : Prop := ∃ x ∈ southL p O, x.2 ≠ cFinal

/-- `p` is an endpoint of its line: no seen robot of its line on one of its sides. -/
def endpoint (p : P) (O : Finset (P × Fin 3)) : Prop :=
  ¬ (((lineL p O).filter (fun x => x.1 0 < p 0)).Nonempty ∧
      ((lineL p O).filter (fun x => p 0 < x.1 0)).Nonempty)

/-- The gap from `p` down to the highest seen robot South of it (`1` when there is none). -/
noncomputable def gapS (p : P) (O : Finset (P × Fin 3)) : ℝ :=
  if h : (southL p O).Nonempty then p 1 - (southL p O).sup' h (fun x => x.1 1) else 1

/-- The horizontal distance from `p` to its nearest seen robot on its line (`1` when none). -/
noncomputable def gapL (p : P) (O : Finset (P × Fin 3)) : ℝ :=
  if h : (lineL p O).Nonempty then (lineL p O).inf' h (fun x => |x.1 0 - p 0|) else 1

/-- The vertical scale `h`: the South gap, or the line gap when nothing is South. -/
noncomputable def hS (p : P) (O : Finset (P × Fin 3)) : ℝ :=
  if (southL p O).Nonempty then gapS p O else gapL p O

/-- The horizontal scale `δ`: the line gap, or `h` when the line has no other seen robot. -/
noncomputable def dL (p : P) (O : Finset (P × Fin 3)) : ℝ :=
  if (lineL p O).Nonempty then gapL p O else hS p O

/-- An upper bound of the horizontal-over-vertical slopes of the seen robots South of `p`. -/
noncomputable def slopeK (p : P) (O : Finset (P × Fin 3)) : ℝ :=
  ∑ x ∈ southL p O, |x.1 0 - p 0| / (p 1 - x.1 1)

/-- The cross product of `a - p` and `b - p`. -/
def crossAt (p a b : P) : ℝ := (a 0 - p 0) * (b 1 - p 1) - (a 1 - p 1) * (b 0 - p 0)

/-- The `ℓ¹` length of `a - p`. -/
def l1At (p a : P) : ℝ := |a 0 - p 0| + |a 1 - p 1|

open Classical in
/-- The pairs of seen robots South of `p` in different directions from `p`. -/
noncomputable def shadowPairs (p : P) (O : Finset (P × Fin 3)) :
    Finset ((P × Fin 3) × (P × Fin 3)) :=
  ((southL p O) ×ˢ (southL p O)).filter (fun x => crossAt p x.1.1 x.2.1 ≠ 0)

/-- The shadow bound: a lower bound of the distance from `p` to every line through two robots
on the rays from `p` through two seen robots South of `p` in different directions. -/
noncomputable def shadowB (p : P) (O : Finset (P × Fin 3)) : ℝ :=
  if h : (shadowPairs p O).Nonempty
  then (shadowPairs p O).inf' h
    (fun x => |crossAt p x.1.1 x.2.1| / (l1At p x.1.1 + l1At p x.2.1))
  else hS p O

/-- The step length `ε` of a move. -/
noncomputable def epsS (p : P) (O : Finset (P × Fin 3)) : ℝ :=
  min (min (hS p O / 4) (shadowB p O / 4))
    (dL p O * hS p O / (8 * (slopeK p O * hS p O + dL p O)))

/-- The outward side: `1` (move to larger local `x`) when a seen robot of the line is on the
smaller side, else `-1`. -/
noncomputable def sideS (p : P) (O : Finset (P × Fin 3)) : ℝ :=
  if ((lineL p O).filter (fun x => x.1 0 < p 0)).Nonempty then 1 else -1

open Classical in
/-- The slope index: the least `k` such that the direction `(σ / (k + 1), -1)` is parallel to no
ray from `p` through a seen robot South of `p`. -/
noncomputable def slopeIdx (p : P) (O : Finset (P × Fin 3)) : ℕ :=
  if h : ∃ k : ℕ, ∀ x ∈ southL p O,
      ((k : ℝ) + 1) * (x.1 0 - p 0) ≠ sideS p O * (p 1 - x.1 1) then Nat.find h else 0

/-- **The destination** of a moving robot: down by `ε / 2` and outward by `ε / (2 (k + 1))`. -/
noncomputable def dest (p : P) (O : Finset (P × Fin 3)) : P :=
  !₂[p 0 + epsS p O / 2 * (sideS p O / ((slopeIdx p O : ℝ) + 1)), p 1 - epsS p O / 2]

open Classical in
/-- **The rule** on the own point `p`, the own colour `col` and the seen robots `O`: the new
colour and the destination (Algorithm 3 of [Poudel2021FaultTolerant], f = 0, with the
destination `dest`). -/
noncomputable def rule (p : P) (col : Fin 3) (O : Finset (P × Fin 3)) : Fin 3 × P :=
  if col = cFinal then (cFinal, p)
  else if col = cTransit then (if blocked p O then cTransit else cFinal, p)
  else if blocked p O then (cOff, p)
  else if ¬ (lineL p O).Nonempty ∧ ¬ (southL p O).Nonempty then (cFinal, p)
  else if endpoint p O then (cTransit, dest p O)
  else (cOff, p)

/-- **The program**: three colours, `Off` at the start; a `Final` robot terminates. -/
noncomputable def poudelProg : PlaneUniformProgram axes_lights_async_one_axis where
  c := 3
  init := fun _ => false
  initLight := cOff
  compute := fun _ v =>
    (fun _ => false, (rule v.own (v.ownLight.getD cOff) v.othersLights).1,
      (rule v.own (v.ownLight.getD cOff) v.othersLights).2)
  halt := fun _ v => decide (v.ownLight = some cFinal)

/-- The program as an algorithm of the generated model. -/
noncomputable def poudelAlgo : model_lights_async_one_axis.Algo :=
  ⟨poudelProg, Compose.Parts.uniform_admissible parts_lights_async_one_axis
    axes_lights_async_one_axis goal_lights_async_one_axis rfl poudelProg⟩

/-- The program uses three colours. -/
theorem poudelProg_c : poudelProg.c = 3 := rfl

/-- A colour that is neither `Final` nor `Transit` is `Off`. -/
theorem pg_off {col : Fin 3} (h1 : ¬ col = cFinal) (h2 : ¬ col = cTransit) : col = cOff := by
  revert h1 h2
  fin_cases col <;> decide

/-- **The colour never goes back** (`Off < Transit < Final` as `0 < 1 < 2`). -/
theorem rule_colour_mono (p : P) (col : Fin 3) (O : Finset (P × Fin 3)) :
    col ≤ (rule p col O).1 := by
  by_cases h1 : col = cFinal
  · subst h1
    unfold rule
    rw [ite_eq_left rfl]
  by_cases h2 : col = cTransit
  · subst h2
    unfold rule
    rw [ite_eq_right (by decide : ¬ cTransit = cFinal), ite_eq_left rfl]
    split_ifs
    · exact le_rfl
    · show cTransit ≤ cFinal
      decide
  · rw [pg_off h1 h2]
    exact Fin.zero_le _

/-- **Only an `Off` robot moves**, and only when it turns `Transit`. -/
theorem rule_stays (p : P) (col : Fin 3) (O : Finset (P × Fin 3)) :
    (rule p col O).2 ≠ p → col = cOff ∧ (rule p col O).1 = cTransit := by
  unfold rule
  split_ifs <;> intro hne <;>
    first
    | exact absurd rfl hne
    | exact ⟨pg_off ‹¬col = cFinal› ‹¬col = cTransit›, rfl⟩

/-- **A `Final` robot stays `Final` and does not move.** -/
theorem rule_final (p : P) (O : Finset (P × Fin 3)) : rule p cFinal O = (cFinal, p) := by
  unfold rule
  exact ite_eq_left rfl

/-! ## The per-run statements the solver is assembled from -/

/-- The event runs of the program run by `k` robots on the instance `inst`. -/
abbrev Run (k : ℕ) (inst : PlaneInstance k) :=
  PlaneEventRun axes_lights_async_one_axis ((poudelProg.run k).at inst.pattern)

/-- An event run is **admitted** on the instance `inst` (initial configuration of `inst`, frames
of the one-axis group, no fault, fairness, halted robots have no event). -/
def RunAdmitted {k : ℕ} (inst : PlaneInstance k) (r : Run k inst) (d : PlaneEventCrash r) :
    Prop :=
  parts_lights_async_one_axis.eventAdmitted axes_lights_async_one_axis
    (PlaneInstance.initialConf axes_lights_async_one_axis ((poudelProg.run k).at inst.pattern)
      rfl inst) r d

/-- **Engine statement**: every admitted event run of any program of the variant has `m`
consecutive epochs of its correct robots from time `0`, for every `m`. -/
def EpochsStmt : Prop :=
  ∀ (k : ℕ) (alg : PlaneAlgo axes_lights_async_one_axis k)
    (c₀ : Configuration (PlaneAlgo.system axes_lights_async_one_axis alg)
      (planeState axes_lights_async_one_axis.memory))
    (r : PlaneEventRun axes_lights_async_one_axis alg) (d : PlaneEventCrash r),
    parts_lights_async_one_axis.eventAdmitted axes_lights_async_one_axis c₀ r d →
      ∀ m, ∃ T, r.EpochsOn d.crashedᶜ m 0 T

/-- **Safety**: no two robots ever share a point, at any event time (mid-move samples
included), on every admitted event run from an injective start of at least three robots. -/
def SafetyStmt : Prop :=
  ∀ (k : ℕ) (inst : PlaneInstance k), 3 ≤ k → Function.Injective inst.start →
    ∀ (r : Run k inst) (d : PlaneEventCrash r), RunAdmitted inst r d →
      ∀ t, NoCollisionOn Finset.univ (r.posAt t)

/-- **Progress within `10 k + 10` epochs**: after `10 k + 10` consecutive epochs of the correct
robots, every robot is still from then on and every two robots see each other at every later
time. -/
def ProgressStmt : Prop :=
  ∀ (k : ℕ) (inst : PlaneInstance k), 3 ≤ k → Function.Injective inst.start →
    ∀ (r : Run k inst) (d : PlaneEventCrash r), RunAdmitted inst r d →
      ∀ T, r.EpochsOn d.crashedᶜ (10 * k + 10) 0 T →
        (∀ i, Survey.MutualVisibility.StoppedFrom r.posAt i T) ∧
          ∀ t ≥ T, SeeEachOtherOn Finset.univ (r.posAt t)

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program
