module

public import MobilityMatters.Variants.Gathering.TwoColourAwareSegment
public import MobilityMatters.Common.FairMeasure

@[expose] public section

/-!
# Rendezvous of two robots with external lights: Algorithm 3 of Flocchini et al.

Source: Flocchini2016Constant (arXiv:1306.1956v1), Algorithm 3 and Theorem 16
(PDF p. 12--13): two robots with an external light (FCOM: a robot sees the
other robot's colour and not its own) of three colours `A`, `B`, `C`, under a
fair SSYNC scheduler, with non-rigid moves of minimum distance `δ`, no
agreement on units or axes, and an arbitrary initial colouring, rendezvous.

The rule, read from the other robot's colour:

| other's colour | my new colour | my destination |
|---|---|---|
| `A` | `B` | the midpoint of the two positions |
| `B` | `C` | my position (stay) |
| `C` | `A` | the other robot's position |

The destination is a function of the two positions that commutes with every
similarity, so the rule is frame independent (the paper's class `L`).

| Source item | Lean declaration | Status |
|---|---|---|
| Algorithm 3, lines 1--8 | `nextColour`, `dest`, `rule` | DEFINED |
| one SSYNC non-rigid round | `step` | DEFINED |
| rendezvous configurations | `Gathered` | DEFINED |
| the termination measure of the proof of Theorem 16 (distance, colour pattern) | `pairRank`, `rank`, `measure` | DEFINED |
| the robot whose activation makes progress | `Witness` | DEFINED |
| Theorem 16 for the analytical round | `TwoFcomConvergence.lean` | separate module |
-/

namespace MobilityMatters.Variants.Gathering.TwoFcomRendezvous

open Classical MobilityMatters MobilityMatters.Plane

/-- Positions and colours of the two robots. -/
abbrev Config := Fin 2 → P × Fin 3

def cA : Fin 3 := 0
def cB : Fin 3 := 1
def cC : Fin 3 := 2

/-- The other robot. -/
def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

@[simp] theorem other_zero : other 0 = 1 := rfl
@[simp] theorem other_one : other 1 = 0 := rfl
@[simp] theorem other_other (i : Fin 2) : other (other i) = i := by fin_cases i <;> rfl
/-- `other i` is a different robot from `i`, for both `i : Fin 2`. Used for instance in
`HeribanTwoLights` and `FcomSixAsync`. -/
theorem other_ne (i : Fin 2) : other i ≠ i := by fin_cases i <;> decide
/-- There are only two robots: every `j : Fin 2` is `i` or `other i`. Used for case splits on a
robot, for instance in `HeribanTwoLights` and `FcomSixAsync`. -/
theorem eq_or_eq_other (i j : Fin 2) : j = i ∨ j = other i := by fin_cases i <;> fin_cases j <;> simp

/-- Lines 2, 5, 7: the new colour, from the other robot's colour. -/
def nextColour (c : Fin 3) : Fin 3 := if c = cA then cB else if c = cB then cC else cA

/-- Lines 3, 8 and the implicit stay of line 5: the destination, from the own
position, the other robot's position and the other robot's colour. -/
noncomputable def dest (own oth : P) (c : Fin 3) : P :=
  if c = cA then Plane.midpoint own oth else if c = cB then own else oth

/-- Algorithm 3 for robot `i` in the global configuration. -/
noncomputable def rule (cfg : Config) (i : Fin 2) : Fin 3 × P :=
  (nextColour (cfg (other i)).2, dest (cfg i).1 (cfg (other i)).1 (cfg (other i)).2)

/-- One SSYNC round with the actual non-rigid stopping rule. -/
noncomputable def step (δ : ℝ) (active : Set (Fin 2)) (τ : Fin 2 → ℝ) (cfg : Config) : Config :=
  fun i => if i ∈ active then (stopPoint (cfg i).1 (rule cfg i).2 (τ i) δ, (rule cfg i).1) else cfg i

/-- The two robots are at one point. -/
def Gathered (cfg : Config) : Prop := (cfg 0).1 = (cfg 1).1

/-- The distance between the robots. -/
noncomputable def gap (cfg : Config) : ℝ := dist (cfg 0).1 (cfg 1).1

/-- The rank of a pair of colours, following the two cycles of the proof of
Theorem 16.  Equal colours cycle `A → B → C → A` and the step `A → B` moves
both robots to the midpoint (`-δ`); unequal colours cycle through the sets
`{B, C} → {A, C} → {A, B} → {B, C}`, and the step out of `{B, C}` moves the
`B` robot to the `C` robot (`-δ`).  The ranks go up only at those two steps. -/
def pairRank (x y : Fin 3) : ℕ :=
  if x = y then (if x = cA then 4 else if x = cC then 5 else 6)
  else if (x = cB ∧ y = cC) ∨ (x = cC ∧ y = cB) then 1
  else if (x = cA ∧ y = cB) ∨ (x = cB ∧ y = cA) then 2
  else 3

/-- The rank of a configuration; `0` once gathered. -/
noncomputable def rank (cfg : Config) : ℕ :=
  if Gathered cfg then 0 else pairRank (cfg 0).2 (cfg 1).2

/-- The measure: the distance in units of `δ`, then the rank. -/
noncomputable def measure (δ : ℝ) (cfg : Config) : ℕ ×ₗ ℕ :=
  toLex (⌊gap cfg / δ⌋₊, rank cfg)

/-- The robot whose activation lowers the measure: any robot when the colours
are equal; otherwise the `B` robot facing `C`, the `C` robot facing `A`, or the
`A` robot facing `B`. -/
def Witness (cfg : Config) (i : Fin 2) : Prop :=
  ¬ Gathered cfg ∧
    ((cfg i).2 = (cfg (other i)).2 ∨
      ((cfg i).2 = cB ∧ (cfg (other i)).2 = cC) ∨
      ((cfg i).2 = cC ∧ (cfg (other i)).2 = cA) ∨
      ((cfg i).2 = cA ∧ (cfg (other i)).2 = cB))

end MobilityMatters.Variants.Gathering.TwoFcomRendezvous
