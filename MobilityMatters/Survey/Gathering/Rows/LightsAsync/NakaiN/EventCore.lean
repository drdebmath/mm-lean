module

public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.Rule
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-!
# Shared event semantics for the every-team Nakai proof

| Source | Lean name | Status |
| --- | --- | --- |
| Nakai et al. (2021), Algorithms 1 and 4, pp. 8 and 20 | `eventStep`, `NRun` | DEFINED |
| Nakai et al. (2021), Lemma 14 and Corollary 1, pp. 21–22 | `DirtyColours`, `ElectionExit`, `OnOneLine` | DEFINED |
| Nakai et al. (2021), Algorithm 5 and Lemmas 15–24, pp. 23–30 | `CleanTwoS`, `CleanE`, `GatheredAtRest`, `diameterBudget` | DEFINED |

The event abstraction retains the actual global outcome chosen at Look, as well as the
snapshot and travel. `NRun.legalLook` checks that outcome against the rule in global
coordinates; the midpoint bit is existential and the election destination is relational.
-/

namespace MobilityMatters.Survey.Gathering.NakaiN

open Classical MobilityMatters.Plane MobilityMatters.Assemble.PlaneEvents
open Nakai (cS cM cE)

variable {n : ℕ}

/-- A held Look remembers the selected outcome until its Compute. -/
inductive NPhase (n : ℕ) where
  | idle
  | looked (travel : ℝ) (snapshot : Fin n → P × Fin 3) (outcome : Fin 3 × P)
  | moving (stop : P)

structure NState (n : ℕ) where
  pos : Fin n → P
  lt : Fin n → Fin 3
  ph : Fin n → NPhase n

def eventSnap (g : NState n) : Fin n → P × Fin 3 := fun i => (g.pos i, g.lt i)

noncomputable def eventSupport (g : NState n) : Sp := Finset.univ.image (eventSnap g)

noncomputable def eventPoints (g : NState n) : Finset P := Finset.univ.image g.pos

/-- The event engine's projected update in global coordinates. -/
noncomputable def eventStep (g : NState n) (tr : Fin n → ℝ) (out : Fin n → Fin 3 × P) :
    Ev n P → NState n
  | .idle => g
  | .look i =>
    match g.ph i with
    | .idle => { g with ph := Function.update g.ph i (.looked (tr i) (eventSnap g) (out i)) }
    | _ => g
  | .compute i =>
    match g.ph i with
    | .looked τ cf r =>
      { g with lt := Function.update g.lt i r.1
               ph := Function.update g.ph i (.moving (stopPoint (cf i).1 r.2 τ 1)) }
    | _ => g
  | .progress i q =>
    match g.ph i with
    | .moving y =>
      if q ∈ segment ℝ (g.pos i) y then { g with pos := Function.update g.pos i q } else g
    | _ => g
  | .arrive i =>
    match g.ph i with
    | .moving y =>
      { g with pos := Function.update g.pos i y, ph := Function.update g.ph i .idle }
    | _ => g

/-- Every robot completes arbitrarily late cycles. Only successful Looks select an outcome. -/
structure NRun (g : ℕ → NState n) (tr : ℕ → Fin n → ℝ)
    (out : ℕ → Fin n → Fin 3 × P) (ev : ℕ → Ev n P) : Prop where
  step : ∀ t, g (t + 1) = eventStep (g t) (tr t) (out t) (ev t)
  legalLook : ∀ t i, ev t = .look i → (g t).ph i = .idle →
    ∃ b, Out4 (eventSupport (g t)) ((g t).pos i) ((g t).lt i) b (out t i)
  fair : ∀ i T, ∃ t ≥ T, ev t = .arrive i ∧ ∃ y, (g t).ph i = .moving y

def EventInitial (g : NState n) : Prop := ∀ i, g.lt i = cS ∧ g.ph i = .idle

/-- Where the current cycle will stop, including a Look awaiting its Compute. -/
noncomputable def eventStop (g : NState n) (i : Fin n) : P :=
  match g.ph i with
  | .idle => g.pos i
  | .looked τ cf r => stopPoint (cf i).1 r.2 τ 1
  | .moving y => y

def OnOneLine (g : NState n) : Prop :=
  Col (eventPoints g ∪ Finset.univ.image (eventStop g))

/-- Conditions on the residual SIM effect at the switch. Either S/M or M/E is present,
possibly with only M. Only M can be moving, and only a stale S Look can start a move. -/
structure DirtyColours (g : NState n) : Prop where
  someM : ∃ i, g.lt i = cM
  noMixedSE : (∀ i, g.lt i ≠ cE) ∨ (∀ i, g.lt i ≠ cS)
  moving : ∀ i y, g.ph i = .moving y → g.lt i = cM ∨ y = g.pos i
  looked : ∀ i τ cf r, g.ph i = .looked τ cf r →
    cf i = (g.pos i, g.lt i) ∧
      ((r.2 = g.pos i ∧
        (r.1 = g.lt i ∨ (g.lt i = cM ∧ r.1 = cE ∧ ∀ j, g.lt j ≠ cS))) ∨
        (g.lt i = cS ∧ r.1 = cM))

/-- At the switch, all positions and queued stops are part of a single simulated round
from a noncollinear all-S configuration. Idle robots use their current positions as stops. -/
structure ElectionExit (g : NState n) : Prop where
  col : Col (eventPoints g)
  colours : DirtyColours g
  trace : ∃ p : Fin n → P, ¬ Col (Finset.univ.image p) ∧
    (∀ i, eventStop g i = p i ∨
      ∃ d, ElectDest (Finset.univ.image p) (p i) d ∧
        eventStop g i ∈ segment ℝ (p i) d) ∧
    ∀ i, g.pos i ∈ segment ℝ (p i) (eventStop g i)

/-- A current cycle is stationary, including the uncut destination of a held Look. -/
def Stationary (g : NState n) (i : Fin n) : Prop :=
  match g.ph i with
  | .idle => True
  | .looked _ cf r => (cf i).1 = g.pos i ∧ r.2 = g.pos i
  | .moving y => y = g.pos i

/-- No held Compute can change the specified colour or move its robot. -/
def Quiet (g : NState n) (c : Fin 3) : Prop :=
  ∀ i, g.lt i = c ∧ Stationary g i ∧
    ∀ τ cf r, g.ph i = .looked τ cf r → r.1 = c

/-- The start of a clean midpoint cycle. -/
def CleanTwoS (g : NState n) : Prop := (eventPoints g).card = 2 ∧ Quiet g cS

/-- The settled all-E configuration at the end of an M-to-E phase. -/
def CleanE (g : NState n) : Prop := Col (eventPoints g) ∧ Quiet g cE

/-- Positions coincide and no pending or active move can separate them. -/
def GatheredAtRest (g : NState n) : Prop :=
  ∃ q, ∀ i, g.pos i = q ∧ eventStop g i = q

/-- Natural-valued diameter at a colour-cycle boundary, in units of the minimum travel. -/
noncomputable def diameterBudget (g : NState n) : ℕ :=
  Finset.univ.sup fun i => Finset.univ.sup fun j => ⌈dist (g.pos i) (g.pos j)⌉₊

end MobilityMatters.Survey.Gathering.NakaiN
