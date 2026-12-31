module

public import MobilityMatters.Survey.PatternFormation.BoseOpaque.Protocol

@[expose] public section

/-!
| Source | Lean declarations | Status |
| --- | --- | --- |
| Bose2021Opaque, Algorithm 2 and Lemma 3, pp. 11–12 and 18–20 | `GeneralLayout`, `GeneralShape`, `GeneralSightFacts`, `GeneralRules`, `GeneralInvariant` | DEFINED |

The two extremes of the initial leftmost column have the same horizontal
destination. Their transverse coordinates never change. Before both become
candidates, all other robots stay off and fixed.
-/

namespace MobilityMatters.Survey.PatternFormation.BoseOpaque

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs

structure GeneralLayout {n : ℕ} (p : Config n) (a b : Fin n) (r : ℝ) : Prop where
  injective : Function.Injective p
  distinct : a ≠ b
  sameColumn : p b 1 = p a 1
  leftmost : ∀ i, p a 1 ≤ p i 1
  extremes : p a 0 < p b 0
  interior : ∀ i, i ≠ a → i ≠ b → p i 1 = p a 1 →
    p a 0 < p i 0 ∧ p i 0 < p b 0
  gap : p a 1 < r
  nextExists : ∃ i, p i 1 = r
  nextMin : ∀ i, p a 1 < p i 1 → r ≤ p i 1

def GeneralExtreme {n : ℕ} (a b i : Fin n) : Prop :=
  i = a ∨ i = b

def generalDest {n : ℕ} (p : Config n) (a : Fin n) (r : ℝ) (i : Fin n) : P :=
  pt (p i 0) (2 * p a 1 - r)

structure GeneralShape {n : ℕ} (p : Config n) (a b : Fin n) (r : ℝ)
    (g : GS n (Fin 6)) : Prop where
  others : ∀ i, i ≠ a → i ≠ b → g.pos i = p i ∧ g.lt i = off
  track : ∀ i, GeneralExtreme a b i →
    g.pos i 0 = p i 0 ∧ 2 * p a 1 - r ≤ g.pos i 1 ∧ g.pos i 1 ≤ p a 1
  lights : ∀ i, GeneralExtreme a b i →
    (g.lt i = off ∧ g.pos i = p i) ∨ g.lt i = terminal ∨
      (g.lt i = candidate ∧ g.pos i = generalDest p a r i)

def GeneralFinished {n : ℕ} (a b : Fin n) (g : GS n (Fin 6)) : Prop :=
  g.lt a = candidate ∧ g.lt b = candidate

def GeneralReady {n : ℕ} (p : Config n) (a b : Fin n) (g : GS n (Fin 6)) (i : Fin n) : Prop :=
  (i = a ∧ (g.pos b 1 = p a 1 ∨ g.lt b = candidate)) ∨
    (i = b ∧ (g.pos a 1 = p a 1 ∨ g.lt a = candidate))

def GeneralVisible {n : ℕ} (g : GS n (Fin 6)) (i j : Fin n) : Prop :=
  j ≠ i ∧ SeesOpaque g.pos i j

def GeneralEmptyAbove {n : ℕ} (g : GS n (Fin 6)) (i : Fin n) : Prop :=
  ∀ j, GeneralVisible g i j → g.pos j 1 = g.pos i 1 → g.pos j 0 ≤ g.pos i 0

def GeneralEmptyBelow {n : ℕ} (g : GS n (Fin 6)) (i : Fin n) : Prop :=
  ∀ j, GeneralVisible g i j → g.pos j 1 = g.pos i 1 → g.pos i 0 ≤ g.pos j 0

/-- The terminal guard expressed on visible robot indices. Its unique-leftmost reset
clause is handled by `GeneralSightFacts.notStrictlyLeftmost`. -/
def GeneralTerminal {n : ℕ} (g : GS n (Fin 6)) (i : Fin n) : Prop :=
  ((∀ j, GeneralVisible g i j → g.pos i 1 ≤ g.pos j 1) ∧
    (GeneralEmptyAbove g i ∨ GeneralEmptyBelow g i)) ∨
  ∃ j, GeneralVisible g i j ∧ g.pos j 1 < g.pos i 1 ∧ g.lt j = candidate ∧
    (∀ k, GeneralVisible g i k → g.pos k 1 < g.pos i 1 → k = j) ∧
    ((g.pos i 0 < g.pos j 0 ∧ GeneralEmptyBelow g i) ∨
      (g.pos j 0 < g.pos i 0 ∧ GeneralEmptyAbove g i))

structure GeneralSightFacts {n : ℕ} (p : Config n) (a b : Fin n) (r : ℝ)
    (g : GS n (Fin 6)) : Prop where
  injective : Function.Injective g.pos
  notStrictlyLeftmost : ∀ i, g.lt i = off →
    ∃ j, GeneralVisible g i j ∧ g.pos j 1 ≤ g.pos i 1
  terminalReady : ∀ i, g.lt i = off → (GeneralTerminal g i ↔ GeneralReady p a b g i)
  nearestRight : ∀ i, g.lt i = off → GeneralExtreme a b i →
    (∃ j, GeneralVisible g i j ∧ g.pos j 1 = r) ∧
      ∀ j, GeneralVisible g i j → g.pos i 1 < g.pos j 1 → r ≤ g.pos j 1

noncomputable def generalOut {n : ℕ} (rule : Rule n) (Fr : Frame) (cf : OSnap n (Fin 6)) (i : Fin n) :
    Fin 6 × P :=
  let out := rule (oview .unlimited (opaqueSight n) Fr cf i)
  (out.1, Fr.toGlobal out.2)

def GeneralAction {n : ℕ} (p : Config n) (a b : Fin n) (r : ℝ) (i : Fin n)
    (colour : Fin 6) (x : P) (out : Fin 6 × P) : Prop :=
  out = (colour, x) ∨
    (GeneralExtreme a b i ∧ colour = off ∧ out = (terminal, generalDest p a r i)) ∨
    (GeneralExtreme a b i ∧ colour = terminal ∧ out = (candidate, x))

structure GeneralRules {n : ℕ} (p : Config n) (a b : Fin n) (r : ℝ) (rule : Rule n) : Prop where
  action : ∀ (g : GS n (Fin 6)) (Fr : Frame) (i : Fin n),
    GeneralShape p a b r g → ¬ GeneralFinished a b g →
    Fr.R 0 1 = 0 → Fr.R 1 1 = 1 →
    GeneralAction p a b r i (g.lt i) (g.pos i) (generalOut rule Fr (cur g) i)
  terminalNext : ∀ (g : GS n (Fin 6)) (Fr : Frame) (i : Fin n),
    GeneralShape p a b r g → ¬ GeneralFinished a b g →
    Fr.R 0 1 = 0 → Fr.R 1 1 = 1 → g.lt i = terminal →
    (generalOut rule Fr (cur g) i).1 = candidate
  readyNext : ∀ (g : GS n (Fin 6)) (Fr : Frame) (i : Fin n),
    GeneralShape p a b r g → ¬ GeneralFinished a b g →
    Fr.R 0 1 = 0 → Fr.R 1 1 = 1 → g.lt i = off → GeneralReady p a b g i →
    (generalOut rule Fr (cur g) i).1 = terminal

structure GeneralInvariant {n : ℕ} (p : Config n) (a b : Fin n) (r : ℝ)
    (rule : Rule n) (g : GS n (Fin 6)) : Prop where
  shape : GeneralShape p a b r g
  phase : ∀ i, match g.ph i with
    | .idle => g.lt i = terminal → g.pos i = generalDest p a r i
    | .looked Fr _ cf =>
        (g.lt i = terminal → g.pos i = generalDest p a r i) ∧
        GeneralAction p a b r i (g.lt i) (g.pos i) (generalOut rule Fr cf i)
    | .moving y =>
        (y = g.pos i ∧ (g.lt i = terminal → g.pos i = generalDest p a r i)) ∨
        (GeneralExtreme a b i ∧ g.lt i = terminal ∧ y = generalDest p a r i)

end MobilityMatters.Survey.PatternFormation.BoseOpaque
