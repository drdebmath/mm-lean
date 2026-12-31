module

public import MobilityMatters.Survey.PatternFormation.BoseOpaque.Protocol

@[expose] public section

/-!
| Source | Lean declarations | Status |
| --- | --- | --- |
| Bose2021Opaque, Lemma 4, PDF p. 20 | `ColumnLayout`, `ColumnPrefixShape`, `ColumnCandidates` | DEFINED |
| Bose2021Opaque, Algorithm 2 and Lemma 4, PDF pp. 12, 20 | `columnPrefixExpected`, `columnResetLights`, `columnResetExpected` | DEFINED (persistent off reset) |
-/

namespace MobilityMatters.Survey.PatternFormation.BoseOpaque

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs
open Classical

noncomputable section

/-- The original column and its two strict transverse extremes, in either order. -/
def ColumnLayout {n : ℕ} (p : Config n) (a b : Fin n) : Prop :=
  SameColumn p ∧ Function.Injective p ∧ a ≠ b ∧ (∃ i, i ≠ a ∧ i ≠ b) ∧
    (((∀ i ≠ a, p a 0 < p i 0) ∧ (∀ i ≠ b, p i 0 < p b 0)) ∨
     ((∀ i ≠ a, p i 0 < p a 0) ∧ (∀ i ≠ b, p b 0 < p i 0)))

/-- The configuration and lights before the second candidate appears. -/
def ColumnPrefixShape {n : ℕ} (p : Config n) (a b : Fin n) (g : GS n (Fin 6)) : Prop :=
  (∀ i, g.pos i 0 = p i 0) ∧
    (∀ i, i ≠ a → i ≠ b → g.pos i = p i ∧ g.lt i = off) ∧
    (∀ i, i = a ∨ i = b →
      g.pos i 1 ≤ p i 1 ∧
        (g.lt i = off ∨ g.lt i = terminal ∨ g.lt i = candidate) ∧
        (g.lt i = off → g.pos i 1 = p i 1) ∧
        (g.lt i = candidate → g.pos i 1 < p i 1)) ∧
    ¬ (g.lt a = candidate ∧ g.lt b = candidate)

/-- The configuration when the second candidate appears, before allowing Phase 2. -/
def ColumnCandidates {n : ℕ} (p : Config n) (a b : Fin n) (g : GS n (Fin 6)) : Prop :=
  (∀ i, g.pos i 0 = p i 0) ∧
    (∀ i, i ≠ a → i ≠ b → g.pos i = p i ∧ g.lt i = off) ∧
    (∀ i, i = a ∨ i = b → g.pos i 1 < p i 1 ∧ g.lt i = candidate)

/-- Read the output on a fresh opaque view as a colour and global destination. -/
def columnGlobalOut {n : ℕ} (rule : Rule n) (Fr : Frame) (g : GS n (Fin 6))
    (i : Fin n) : Fin 6 × P :=
  let out := rule (oview .unlimited (opaqueSight n) Fr (cur g) i)
  (out.1, Fr.toGlobal out.2)

/-- The terminal move is one local unit. An endpoint that sees a displaced terminal waits. -/
def columnPrefixExpected {n : ℕ} (p : Config n) (a b : Fin n) (Fr : Frame)
    (g : GS n (Fin 6)) (i : Fin n) : Fin 6 × P :=
  if i = a ∨ i = b then
    if g.lt i = off then
      if ∃ j, (j = a ∨ j = b) ∧ g.lt j = terminal ∧ g.pos j 1 < p j 1 then
        (off, g.pos i)
      else (terminal, pt (g.pos i 0) (g.pos i 1 - 1 / Fr.scale))
    else (candidate, g.pos i)
  else (off, g.pos i)

/-- Rule classification in the part of Phase 1 before both endpoints are candidates. -/
def ColumnPrefixRules {n : ℕ} (p : Config n) (a b : Fin n) (rule : Rule n) : Prop :=
  ∀ (g : GS n (Fin 6)) (Fr : Frame) (i : Fin n),
    ColumnPrefixShape p a b g → Fr.R 0 1 = 0 → Fr.R 1 1 = 1 →
    columnGlobalOut rule Fr g i = columnPrefixExpected p a b Fr g i

/-- Stages 0, 1 and 2 of the unequal reset: both candidates, only the right
candidate, and all off. The left endpoint is `lo` in the agreed coordinate. -/
def columnResetLights {n : ℕ} (lo hi : Fin n) (k : Fin 3) (i : Fin n) : Fin 6 :=
  if i = lo then (if k = 0 then candidate else off)
  else if i = hi then (if k = 2 then off else candidate)
  else off

/-- Exactly one robot has a light change enabled at each reset stage. -/
def columnResetExpected {n : ℕ} (q : Config n) (lo hi : Fin n) (k : Fin 3)
    (i : Fin n) : Fin 6 × P :=
  (if k = 0 ∧ i = lo then off
    else if k = 1 ∧ i = hi then off
    else if k = 2 ∧ i = lo then leader
    else columnResetLights lo hi k i, q i)

/-- Rule classification at all three stationary stages of the unequal reset. -/
def ColumnResetRules {n : ℕ} (q : Config n) (lo hi : Fin n) (rule : Rule n) : Prop :=
  ∀ (g : GS n (Fin 6)) (Fr : Frame) (i : Fin n) (k : Fin 3),
    g.pos = q → g.lt = columnResetLights lo hi k → Fr.R 0 1 = 0 → Fr.R 1 1 = 1 →
    columnGlobalOut rule Fr g i = columnResetExpected q lo hi k i

end

end MobilityMatters.Survey.PatternFormation.BoseOpaque
