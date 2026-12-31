module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis: the program of [Poudel2021FaultTolerant] §5 with the North-cone pruning (f = 0)

Hub task #1722 (coordinator ruling of 27 Nov 2026).  Status: the definitions are complete; the
rule lemmas `poudelProgNC_c`, `ruleNC_colour_mono`, `ruleNC_stays`, `ruleNC_final` are PROVED.

**Why a second program.**  `Program.poudelAlgo` (hub task #1724) caps its step only against the
seen robots South of the mover.  Its progress statement is refuted in Lean
(`Counter1766.progress_false`, `Lean/ownscratch/lane2/Refute1728.lean`): in a five-robot run the
left endpoint of the lowest line moves far (nothing is South of it), its line partner then moves
onto the segment from an upper robot to it, the upper robot sees only `Final` robots South,
moves, and robot 3 ends on the open segment between robots 0 and 4.  [Poudel2021FaultTolerant]
Algorithm 4 (pp. 128-130) prevents this by the cone conditions of lines 7 and 10 (no robot in the
cone `Cone(x r_j)` North of `Hor(r_i)`, cases (II), (III)) and lines 20-23 and 28-31 (cases (V),
(VI): no robot in the cone formed North of `Hor(r_i)` by the line from the neighbour `r_j`); the
aim (p. 130) is that the robots on `Hor(r_i)` and North of it see `r_i` while it is in transit and
after it arrives, until it is `Final` (Lemma 5.1, p. 131).

**The program** is `Program.rule` (Algorithm 3, pp. 127-128, f = 0, colours `Off`, `Transit`,
`Final`; unchanged) with the destination `destNC`: the point `Program.dest` with the step
`ε` further capped by a quarter of `shadowA`, and the slope index chosen against every seen robot.
* `shadowA p O`: the least `|cross(a - p, b - p)| / (‖a - p‖₁ + ‖b - p‖₁)` over the pairs of seen
  robots `a, b` (any direction: South, on the line, North) in different directions from `p`.  It
  bounds from below the distance from `p` to every line through two robots on the rays from `p`
  through two seen robots, so a step shorter than it crosses no such line: no robot, seen or
  hidden behind a seen one, gets between the mover and another robot that was still at the Look.
  For `a = r_j` (the nearest seen robot of the line) and `b` a seen robot North of the line this is
  the North cone of lines 7, 10, 20-23 and 28-31 of Algorithm 4: the segment from `b` to any point
  of the move crosses `Hor(r_i)` strictly on the mover's side of `r_j`.
* `slopeIdxNC p O`: the least `k` such that the direction `(σ / (k + 1), -1)` is parallel to no line
  from `p` through a seen robot (not only the South ones), so the move leaves every such line at
  once.
The destination remains an explicit point in the paper's region (strip above the South robots,
pruned visible area); no move is added that the paper does not make.

| source | Lean name | status |
|---|---|---|
| Alg. 4 l. 7, 10, 20-23, 28-31 (cone areas), the cap | `shadowA`, `epsNC` | DEFINED |
| Alg. 4, the destination point `d_i` as an explicit point | `slopeIdxNC`, `destNC` | DEFINED |
| Alg. 3 (pp. 127-128, f = 0) with `destNC` | `ruleNC`, `poudelProgNC`, `poudelAlgoNC` | DEFINED |
| colours, monotone colour, only `Off` moves, `Final` stays | `poudelProgNC_c`, `ruleNC_colour_mono`, `ruleNC_stays`, `ruleNC_final` | PROVED |
| per-run statements for `poudelProgNC` | `RunNC`, `RunAdmittedNC`, `SafetyStmtNC`, `ProgressStmtNC` | DEFINED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program

open Classical in
/-- The pairs of seen robots (any direction) in different directions from `p`. -/
noncomputable def allPairs (p : P) (O : Finset (P × Fin 3)) :
    Finset ((P × Fin 3) × (P × Fin 3)) :=
  (O ×ˢ O).filter (fun x => crossAt p x.1.1 x.2.1 ≠ 0)

/-- The all-pairs shadow bound (North cone of Algorithm 4): a lower bound of the distance from `p`
to every line through two robots on the rays from `p` through two seen robots in different
directions. -/
noncomputable def shadowA (p : P) (O : Finset (P × Fin 3)) : ℝ :=
  if h : (allPairs p O).Nonempty
  then (allPairs p O).inf' h
    (fun x => |crossAt p x.1.1 x.2.1| / (l1At p x.1.1 + l1At p x.2.1))
  else hS p O

/-- The step length of a move: `Program.epsS` capped by a quarter of `shadowA`. -/
noncomputable def epsNC (p : P) (O : Finset (P × Fin 3)) : ℝ :=
  min (epsS p O) (shadowA p O / 4)

open Classical in
/-- The slope index: the least `k` such that the direction `(σ / (k + 1), -1)` is parallel to no
line from `p` through a seen robot off `p`. -/
noncomputable def slopeIdxNC (p : P) (O : Finset (P × Fin 3)) : ℕ :=
  if h : ∃ k : ℕ, ∀ x ∈ O, x.1 ≠ p →
      ((k : ℝ) + 1) * (x.1 0 - p 0) ≠ sideS p O * (p 1 - x.1 1) then Nat.find h else 0

/-- **The destination** of a moving robot: down by `ε / 2` and outward by `ε / (2 (k + 1))`. -/
noncomputable def destNC (p : P) (O : Finset (P × Fin 3)) : P :=
  !₂[p 0 + epsNC p O / 2 * (sideS p O / ((slopeIdxNC p O : ℝ) + 1)), p 1 - epsNC p O / 2]

open Classical in
/-- **The rule**: `Program.rule` (Algorithm 3) with the destination `destNC`. -/
noncomputable def ruleNC (p : P) (col : Fin 3) (O : Finset (P × Fin 3)) : Fin 3 × P :=
  if col = cFinal then (cFinal, p)
  else if col = cTransit then (if blocked p O then cTransit else cFinal, p)
  else if blocked p O then (cOff, p)
  else if ¬ (lineL p O).Nonempty ∧ ¬ (southL p O).Nonempty then (cFinal, p)
  else if endpoint p O then (cTransit, destNC p O)
  else (cOff, p)

/-- **The program**: three colours, `Off` at the start; a `Final` robot terminates. -/
noncomputable def poudelProgNC : PlaneUniformProgram axes_lights_async_one_axis where
  c := 3
  init := fun _ => false
  initLight := cOff
  compute := fun _ v =>
    (fun _ => false, (ruleNC v.own (v.ownLight.getD cOff) v.othersLights).1,
      (ruleNC v.own (v.ownLight.getD cOff) v.othersLights).2)
  halt := fun _ v => decide (v.ownLight = some cFinal)

/-- The program as an algorithm of the generated model. -/
noncomputable def poudelAlgoNC : model_lights_async_one_axis.Algo :=
  ⟨poudelProgNC, Compose.Parts.uniform_admissible parts_lights_async_one_axis
    axes_lights_async_one_axis goal_lights_async_one_axis rfl poudelProgNC⟩

/-- The program uses three colours. -/
theorem poudelProgNC_c : poudelProgNC.c = 3 := rfl

/-- The colour part of `ruleNC` is that of `Program.rule`. -/
theorem ruleNC_fst (p : P) (col : Fin 3) (O : Finset (P × Fin 3)) :
    (ruleNC p col O).1 = (rule p col O).1 := by
  unfold ruleNC rule
  split_ifs <;> rfl

/-- **The colour never goes back.** -/
theorem ruleNC_colour_mono (p : P) (col : Fin 3) (O : Finset (P × Fin 3)) :
    col ≤ (ruleNC p col O).1 := by
  rw [ruleNC_fst]
  exact rule_colour_mono p col O

/-- **Only an `Off` robot moves**, and only when it turns `Transit`. -/
theorem ruleNC_stays (p : P) (col : Fin 3) (O : Finset (P × Fin 3)) :
    (ruleNC p col O).2 ≠ p → col = cOff ∧ (ruleNC p col O).1 = cTransit := by
  unfold ruleNC
  split_ifs <;> intro hne <;>
    first
    | exact absurd rfl hne
    | exact ⟨pg_off ‹¬col = cFinal› ‹¬col = cTransit›, rfl⟩

/-- **A `Final` robot stays `Final` and does not move.** -/
theorem ruleNC_final (p : P) (O : Finset (P × Fin 3)) : ruleNC p cFinal O = (cFinal, p) := by
  unfold ruleNC
  exact ite_eq_left rfl

/-! ## The per-run statements the solver is assembled from -/

/-- The event runs of the program run by `k` robots on the instance `inst`. -/
abbrev RunNC (k : ℕ) (inst : PlaneInstance k) :=
  PlaneEventRun axes_lights_async_one_axis ((poudelProgNC.run k).at inst.pattern)

/-- An event run of `poudelProgNC` is **admitted** on the instance `inst`. -/
def RunAdmittedNC {k : ℕ} (inst : PlaneInstance k) (r : RunNC k inst) (d : PlaneEventCrash r) :
    Prop :=
  parts_lights_async_one_axis.eventAdmitted axes_lights_async_one_axis
    (PlaneInstance.initialConf axes_lights_async_one_axis ((poudelProgNC.run k).at inst.pattern)
      rfl inst) r d

/-- **Safety**: no two robots ever share a point, at any event time (mid-move samples
included), on every admitted event run of `poudelProgNC` from an injective start of at least
three robots. -/
def SafetyStmtNC : Prop :=
  ∀ (k : ℕ) (inst : PlaneInstance k), 3 ≤ k → Function.Injective inst.start →
    ∀ (r : RunNC k inst) (d : PlaneEventCrash r), RunAdmittedNC inst r d →
      ∀ t, NoCollisionOn Finset.univ (r.posAt t)

/-- **Progress within `10 k + 10` epochs** for `poudelProgNC`: after `10 k + 10` consecutive
epochs of the correct robots, every robot is still from then on and every two robots see each
other at every later time. -/
def ProgressStmtNC : Prop :=
  ∀ (k : ℕ) (inst : PlaneInstance k), 3 ≤ k → Function.Injective inst.start →
    ∀ (r : RunNC k inst) (d : PlaneEventCrash r), RunAdmittedNC inst r d →
      ∀ T, r.EpochsOn d.crashedᶜ (10 * k + 10) 0 T →
        (∀ i, Survey.MutualVisibility.StoppedFrom r.posAt i T) ∧
          ∀ t ≥ T, SeeEachOtherOn Finset.univ (r.posAt t)

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC
