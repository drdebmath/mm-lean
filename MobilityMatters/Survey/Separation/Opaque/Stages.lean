module

public import MobilityMatters.Survey.Separation.Opaque.Counting
public import MobilityMatters.Survey.Separation.Opaque.Distinct
public import MobilityMatters.Survey.Separation.Opaque.Revised

@[expose] public section

/-!
# Separation of opaque robots in SSYNC: the stages as statements, and their assembly

Hub task #6877, part of the plan of #6840 for [Pyati2026Separation], Theorem 1.  This file states what
each stage of the **revised** program (`Opaque/Revised.lean`: Con-SemCirc-Separation with the repairs G1
to G14 and R1 to R5) has to achieve, and proves that these statements together give Theorem 1.  **The
statements themselves are not proved here**, except the one about a single colour.

It also proves that **the program of #6853 does not separate every start** (`program_fails`): in the
collision of #6878 two robots of different colours meet, and then nobody ever moves again.  So the
hypothesis of `Program.theorem1_of_abstract` is false (`abstract_hypothesis_false`).  This is about that
repaired program.  It does not refute the paper's Theorem 1.

## Source

[Pyati2026Separation], arXiv version 2510.22434 (the journal version was not read).

| source | Lean name | status |
|---|---|---|
| Lemma 1, p. 16, arbitrary to triangular | `Lemma1` | STATED ONLY |
| Lemma 2, p. 18, and Lemma 3, p. 19, nobody stays above the diameter | `Lemma2` | STATED ONLY |
| Lemma 3, p. 19, to the semicircle | `Lemma3` | STATED ONLY |
| Lemma 4, p. 20, to the grid points | `Lemma4` | STATED ONLY |
| Lemma 5, p. 21, to the sectors | `Lemma5` | STATED ONLY |
| Lemma 6, p. 22, to the concentric semicircles | `Lemma6` | STATED ONLY |
| repair G9, the return to stage 1 | `ReturnG9` | STATED ONLY |
| repair G13, the return to the semicircle | `ReturnG13` | STATED ONLY |
| "without collision", p. 23, at the ends of the moves | `KeepsDistinct` | STATED ONLY for `revStep`; FALSE for the program of #6853 (`not_keepsDistinct`) |
| repair G6, one colour | `OneColour`, `oneColour_revStep` | PROVED for `revStep` |
| the statements give the final configuration in `13 * c * n` epochs | `to_done`, `holdsFrom_of_stages` | PROVED, for any step rule |
| the same for the revised program, giving `Theorem1` | `theorem1_of_stages` | PROVED (the implication only) |
| the program of #6853 fails on four robots | `four_never`, `program_fails` | PROVED |
| the hypothesis of `Program.theorem1_of_abstract` | `abstract_hypothesis_false` | FALSE for every constant, PROVED |
| all robots in sight on the semicircle | `Circle.sees` | PROVED |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

Lemma 2 of the paper says that at most one robot misreads the diameter robots.  That is a step towards
Lemma 3 and is NOT STATED here; `Lemma2` only gives the result.

## The stages

`Tri`, `Under`, `Circle`, `Grid`, `Sectors`, `Done` are predicates on one configuration.  Robots can be
in different stages at once, so **no statement says that a predicate lasts**: `LeadsTo St c A B` says
that a run which is in `A` is in `B` at some round within the next `c * n` epochs.  Such statements
can be chained without persistence (`LeadsTo.trans_or`).  `leadsTo_of_potential` derives one from a
potential, in the manner of #6854.

## The returns

* **G9** is used at most once in the proof.  It ends with leftmost and rightmost robots of one colour
  (`SameExt`), and the statements of the stages 1 to 3 keep this (the flag `f` in `Lemma1` to `Lemma4`).
* **G13** is used at most once before each of the two visits to the grid points.  It ends with all
  robots on the semicircle, and `Lemma5` and `Lemma6` lead from the grid points to the end.  Returns
  inside the time of one statement, for example a single misplaced robot that goes inside during
  `Lemma5`, are part of that statement.

This gives the path of `to_done`: Lemmas 1, 2, 3, G13, 4, G9, then 1, 2, 3, G13, 4, and 5, 6, in all 13
statements.

## In which stages all robots are in sight

* `Circle`, `Grid`, `Sectors`: yes (`Circle.sees`), if the positions are distinct.
* the last stage with robots inside: expected, but NOT PROVED for the revised program.  For the program of
  #6853 it is `InnerPoint.lastStage_sight`, from `Wide`, which `Revised.View.GeneralPos` now contains.
* `Tri`, `Under` and the arbitrary start: no.  Hidden diameter robots occur (`Distinct.nine_hidden`).

## Distinct positions

The statements about the stages are about runs without two robots at one point (`Run.inj`), and
`KeepsDistinct` is a statement of its own that supplies this.  It is the least certain one: see "What is
open" in `Opaque/Revised.lean`.  Everything is stated for a step rule `St`, so the statements and the
assembly can be used unchanged after a further change of the short moves.  `Grid` and `Legal` read the
grid of the revised rule.

## Tests (scratch simulation, no proof)

`ownscratch/lane6/t6877/props2.py`, for the revised rule, on the starts of #6853 and on states with a robot
inside on a line from a diameter robot to an empty slot; `n = 2, ..., 8`, palettes of 4 or 6
colours or of the present ones only, five kinds of schedules.  In 7 538 runs, with up to 25 rounds of every run tested as the
start of every statement, none failed, and every one held with `c = 4`.  `KeepsDistinct` is tested by the
one-round search described in `Opaque/Revised.lean`.
-/

namespace MobilityMatters.Survey.Separation.Opaque.Stages

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Program.DiscView
open MobilityMatters.Survey.Separation.Opaque.Counting
open MobilityMatters.Survey.Separation.Opaque.InnerPoint

noncomputable section

open Classical

/-! ## The stages: predicates on configurations -/

section Predicates

variable {n m : ℕ}

/-- **Triangular configuration** (p. 5; goal of Lemma 1): two robots on one level, and every other
robot above their line in the right-angled triangle or below it in the semicircle.  No other robot is
on the line. -/
def Tri (p : Config n) : Prop :=
  ∃ a b, p a 1 = p b 1 ∧ p a 0 < p b 0 ∧ ∀ i, i ≠ a → i ≠ b → InRegion (p a) (p b) (p i)

/-- **Nobody is above the diameter** (stage 2, first half): all robots but the two diameter robots
are strictly below their line, in the closed half disc.  Robots may still be inside. -/
def Under (p : Config n) : Prop := ∃ a b, Diam p a b

/-- **Semicircular configuration** (goal of Lemma 3): all robots are on the semicircle. -/
def Circle (p : Config n) : Prop := ∃ a b, Diam p a b ∧ ∀ i, OnC (unitOf p a b i)

/-- **Grid-point configuration** (goal of Lemma 4): all robots are on the semicircle, and every robot
finds all robots but the leaders on grid points, and at most one leader in each half. -/
def Grid (col : Fin n → Fin m) (p : Config n) : Prop :=
  ∃ a b, Diam p a b ∧ (∀ i, OnC (unitOf p a b i)) ∧
    ∀ i, i ≠ a → i ≠ b → (Revised.viewOf col 1 p i).GridOK

/-- **A legal state of the last stage** (repairs G11 to G13): the diameter robots have one colour, and
every other robot has a legal view of the revised rule.  This includes that the robots inside are in
general position with all robots in sight and the special places (`Revised.View.GeneralPos`, the `Wide`
of #6879).  Robots may be on the semicircle or inside. -/
def Legal (col : Fin n → Fin m) (p : Config n) : Prop :=
  ∃ a b, Diam p a b ∧ col a = col b ∧ ∀ i, i ≠ a → i ≠ b → (Revised.viewOf col 1 p i).Legit

/-- **Sectors partitioned** (goal of Lemma 5): a legal state in which nobody has gone inside. -/
def Sectors (col : Fin n → Fin m) (p : Config n) : Prop := Circle p ∧ Legal col p

/-- **The flag of repair G9**: the leftmost and the rightmost robot are unique and have one colour. -/
def SameExt (col : Fin n → Fin m) (p : Config n) : Prop :=
  ∃ a b, p a 0 < p b 0 ∧ col a = col b ∧ ∀ i, i ≠ a → i ≠ b → p a 0 < p i 0 ∧ p i 0 < p b 0

/-- The flag `f` holds: nothing for `false`, `SameExt` for `true`. -/
def Flag (f : Bool) (col : Fin n → Fin m) (p : Config n) : Prop := f = true → SameExt col p

/-- At least two colours are present. -/
def TwoColours (col : Fin n → Fin m) : Prop := ∃ i j, col i ≠ col j

/-- Every colour is on two robots (p. 3). -/
def Twice (col : Fin n → Fin m) : Prop := ∀ i, ∃ j, j ≠ i ∧ col j = col i

theorem Circle.under {p : Config n} (h : Circle p) : Under p := by
  obtain ⟨a, b, h, -⟩ := h; exact ⟨a, b, h⟩
theorem Under.tri {p : Config n} (h : Under p) : Tri p := by
  obtain ⟨a, b, h⟩ := h
  exact ⟨a, b, h.level, h.left, fun i ha hb => Or.inr (h.below i ha hb)⟩
theorem Grid.circle {col : Fin n → Fin m} {p : Config n} (h : Grid col p) : Circle p := by
  obtain ⟨a, b, h, hC, -⟩ := h; exact ⟨a, b, h, hC⟩

/-- In a legal state the flag of G9 is set. -/
theorem Legal.sameExt {col : Fin n → Fin m} {p : Config n} (h : Legal col p) : SameExt col p := by
  obtain ⟨a, b, h, hc, -⟩ := h
  exact ⟨a, b, h.left, hc, fun i ha hb => h.between ha hb⟩

/-- **All robots are in sight once all are on the semicircle**, so in `Circle`, `Grid` and
`Sectors`. -/
theorem Circle.sees {p : Config n} (h : Circle p) (hp : Function.Injective p) {i j : Fin n}
    (hij : i ≠ j) : SeesOpaque p i j := by
  obtain ⟨a, b, h, hC⟩ := h
  exact sees_of_wide h (wide_of_onC (col := fun _ => (0 : Fin 1)) hC) (hp.ne hij)

end Predicates

/-! ## The statements of the lemmas -/

/-- An abstract step: colours, active robots, one sign per robot, positions.  It is a parameter, so
that the statements and the assembly outlast a change of the rule. -/
abbrev StepRule : Type :=
  ∀ n m : ℕ, (Fin n → Fin m) → Set (Fin n) → (Fin n → ℝ) → Config n → Config n

/-- The step of the program of #6853. -/
def progStep : StepRule := fun _ _ => absStep

/-- **The step of the revised program.** -/
def revStep : StepRule := fun _ _ => Revised.stepOf Revised.revised

/-- A predicate on coloured configurations of every size. -/
abbrev Stage : Type := ∀ n m : ℕ, (Fin n → Fin m) → Config n → Prop

/-- **An abstract run with distinct positions**: a fair SSYNC schedule, every colour on two robots,
one sign per robot and round, and no two robots at one point at any time. -/
structure Run (St : StepRule) {n m : ℕ} (col : Fin n → Fin m) (σ : RoundSchedule (Fin n))
    (p : ℕ → Config n) : Prop where
  twice : Twice col
  ssync : IsSSync σ
  inj : ∀ t, Function.Injective (p t)
  step : ∀ t, ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ p (t + 1) = St n m col (σ t) s (p t)

/-- **From `A` to `B` within `c * n` epochs**: whenever a run is in `A`, it is in `B` at some round
before the end of the next `c * n` epochs.  `B` need not last. -/
def LeadsTo (St : StepRule) (c : ℕ) (A B : Stage) : Prop :=
  ∀ (n m : ℕ) (col : Fin n → Fin m) (σ : RoundSchedule (Fin n)) (p : ℕ → Config n),
    Run St col σ p → ∀ t T, A n m col (p t) → EpochsBetween σ (c * n) t T →
      ∃ u, t ≤ u ∧ u ≤ T ∧ B n m col (p u)

/-- **The final configuration**: separated (Definition 1, p. 4), and left unchanged by every step. -/
def Done (St : StepRule) : Stage := fun n m col p =>
  SemicirclesAt col p ∧ ∀ (σ : Set (Fin n)) (s : Fin n → ℝ), (∀ i, s i = 1 ∨ s i = -1) →
    St n m col σ s p = p

/-- **"Without collision"** (Theorem 1, p. 23), at the ends of the moves: distinct positions stay
distinct. -/
def KeepsDistinct (St : StepRule) : Prop :=
  ∀ (n m : ℕ) (col : Fin n → Fin m), Twice col → ∀ (σ : Set (Fin n)) (s : Fin n → ℝ) (p : Config n),
    (∀ i, s i = 1 ∨ s i = -1) → Function.Injective p → Function.Injective (St n m col σ s p)

/-- **Lemma 1** (p. 16): from any configuration to a triangular one; the flag of G9 is kept. -/
def Lemma1 (St : StepRule) (c : ℕ) : Prop := ∀ f, LeadsTo St c (fun _ _ col p => Flag f col p)
  (fun _ _ col p => Tri p ∧ Flag f col p)

/-- **Lemma 2** (p. 18; robots that misread the diameter are not excluded) **and the first half of
Lemma 3** (p. 19): from a triangular configuration to one with nobody above the diameter. -/
def Lemma2 (St : StepRule) (c : ℕ) : Prop := ∀ f, LeadsTo St c (fun _ _ col p => Tri p ∧ Flag f col p)
  (fun _ _ col p => Under p ∧ Flag f col p)

/-- **Lemma 3** (p. 19), second half: with nobody above the diameter, all robots come to the
semicircle, or the state is already a legal one of the last stage. -/
def Lemma3 (St : StepRule) (c : ℕ) : Prop := ∀ f, LeadsTo St c (fun _ _ col p => Under p ∧ Flag f col p)
  (fun _ _ col p => (Circle p ∧ Flag f col p) ∨ Legal col p)

/-- **Lemma 4** (p. 20): from the semicircle to the grid points. -/
def Lemma4 (St : StepRule) (c : ℕ) : Prop := ∀ f, LeadsTo St c
  (fun _ _ col p => TwoColours col ∧ Circle p ∧ Flag f col p)
  (fun _ _ col p => Grid col p ∧ Flag f col p)

/-- **The return of repair G9**: from the grid points to extreme robots of one colour, in any
configuration. -/
def ReturnG9 (St : StepRule) (c : ℕ) : Prop := LeadsTo St c
  (fun _ _ col p => TwoColours col ∧ Grid col p) (fun _ _ col p => SameExt col p)

/-- **Lemma 5** (p. 21): from the grid points, with diameter robots of one colour, to the sectors. -/
def Lemma5 (St : StepRule) (c : ℕ) : Prop := LeadsTo St c
  (fun _ _ col p => TwoColours col ∧ Grid col p ∧ SameExt col p) (fun _ _ col p => Sectors col p)

/-- **The return of repair G13**: a legal state with robots inside, however it was reached, ends in
the final configuration, or all robots are on the semicircle again. -/
def ReturnG13 (St : StepRule) (c : ℕ) : Prop := LeadsTo St c (fun _ _ col p => Legal col p)
  (fun n m col p => Done St n m col p ∨ (Circle p ∧ SameExt col p))

/-- **Lemma 6** (p. 22): from the sectors to the concentric semicircles. -/
def Lemma6 (St : StepRule) (c : ℕ) : Prop := LeadsTo St c (fun _ _ col p => Sectors col p) (Done St)

/-- **Repair G6**: robots of one colour stop on the semicircle. -/
def OneColour (St : StepRule) : Prop :=
  ∀ (n m : ℕ) (col : Fin n → Fin m) (p : Config n), Twice col → ¬ TwoColours col →
    Function.Injective p → Circle p → Done St n m col p

/-- **All statements about the stages**, with one constant. -/
structure StageProps (St : StepRule) (c : ℕ) : Prop where
  distinct : KeepsDistinct St
  oneColour : OneColour St
  lemma1 : Lemma1 St c
  lemma2 : Lemma2 St c
  lemma3 : Lemma3 St c
  lemma4 : Lemma4 St c
  returnG9 : ReturnG9 St c
  lemma5 : Lemma5 St c
  returnG13 : ReturnG13 St c
  lemma6 : Lemma6 St c

/-! ## Tools for `LeadsTo` -/

/-- Epochs counted from a later round are epochs counted from an earlier one. -/
theorem epochsBetween_start {k : ℕ} {σ : RoundSchedule (Fin k)} {a s s' t : ℕ} (hs : s ≤ s')
    (h : EpochsBetween σ a s' t) : EpochsBetween σ a s t := by
  cases a with
  | zero => exact le_trans hs h
  | succ a =>
    obtain ⟨u, ⟨hu, hall⟩, hrest⟩ := h
    refine ⟨u, ⟨hs.trans hu, fun i => ?_⟩, hrest⟩
    obtain ⟨r, h1, h2, h3⟩ := hall i
    exact ⟨r, hs.trans h1, h2, h3⟩

variable {St : StepRule} {A B C D : Stage} {c d : ℕ}

theorem LeadsTo.mono (hcd : c ≤ d) (h : LeadsTo St c A B) : LeadsTo St d A B :=
  fun n m col σ p hr t T hA hT => h n m col σ p hr t T hA (hT.mono (Nat.mul_le_mul_right n hcd))

/-- Weaker goal and stronger start, for the configurations of a run. -/
theorem LeadsTo.imp {A' B' : Stage} (h : LeadsTo St c A B)
    (hA : ∀ n m col p, A' n m col p → A n m col p) (hB : ∀ n m col p, B n m col p → B' n m col p) :
    LeadsTo St c A' B' := fun n m col σ p hr t T h0 hT => by
  obtain ⟨u, h1, h2, h3⟩ := h n m col σ p hr t T (hA _ _ _ _ h0) hT
  exact ⟨u, h1, h2, hB _ _ _ _ h3⟩

/-- What holds already needs no epoch. -/
theorem LeadsTo.of_imp (h : ∀ n m col p, A n m col p → B n m col p) : LeadsTo St c A B :=
  fun _ _ _ _ _ _ t _ hA hT => ⟨t, le_rfl, hT.le, h _ _ _ _ hA⟩

/-- Two starts. -/
theorem LeadsTo.or (hA : LeadsTo St c A C) (hB : LeadsTo St c B C) :
    LeadsTo St c (fun n m col p => A n m col p ∨ B n m col p) C :=
  fun n m col σ p hr t T h hT => h.elim (fun h => hA n m col σ p hr t T h hT)
    (fun h => hB n m col σ p hr t T h hT)

/-- **Two stages one after the other**, where `D` may be reached on the way. -/
theorem LeadsTo.trans_or (h : LeadsTo St c A fun n m col p => D n m col p ∨ B n m col p)
    (h' : LeadsTo St d B fun n m col p => D n m col p ∨ C n m col p) :
    LeadsTo St (c + d) A fun n m col p => D n m col p ∨ C n m col p := by
  intro n m col σ p hr t T hA hT
  rw [Nat.add_mul] at hT
  obtain ⟨v, h1, h2⟩ := epochsBetween_split hT
  obtain ⟨u, hu, huv, hD | hB⟩ := h n m col σ p hr t v hA h1
  · exact ⟨u, hu, huv.trans h2.le, Or.inl hD⟩
  · obtain ⟨w, hw, hwT, hw'⟩ := h' n m col σ p hr u T hB (epochsBetween_start huv h2)
    exact ⟨w, hu.trans hw, hwT, hw'⟩

/-- **A stage from a potential** (#6854): if from every round in `A` on there is a potential below
`c * n` that drops in every epoch in which `B` does not occur, then `A` leads to `B`. -/
theorem leadsTo_of_potential
    (h : ∀ (n m : ℕ) (col : Fin n → Fin m) (σ : RoundSchedule (Fin n)) (p : ℕ → Config n),
      Run St col σ p → ∀ t, A n m col (p t) → ∃ Φ : ℕ → ℕ, Φ t < c * n ∧
        ∀ s u, t ≤ s → RoundEpoch σ s u → (∀ r, s ≤ r → r ≤ u → ¬ B n m col (p r)) → Φ u < Φ s) :
    LeadsTo St c A B := by
  intro n m col σ p hr t T hA hT
  obtain ⟨Φ, h0, hd⟩ := h n m col σ p hr t hA
  have key : ∀ (k s : ℕ), t ≤ s → Φ s < k → EpochsBetween σ k s T →
      ∃ u, s ≤ u ∧ u ≤ T ∧ B n m col (p u) := by
    intro k
    induction k with
    | zero => intro s _ h; omega
    | succ k ih =>
      rintro s hs hk ⟨v, hv, hrest⟩
      by_cases hB : ∃ r, s ≤ r ∧ r ≤ v ∧ B n m col (p r)
      · obtain ⟨r, h1, h2, h3⟩ := hB
        exact ⟨r, h1, h2.trans hrest.le, h3⟩
      · have := hd s v hs hv fun r h1 h2 h3 => hB ⟨r, h1, h2, h3⟩
        obtain ⟨u, h1, h2, h3⟩ := ih v (hs.trans hv.1) (by omega) hrest
        exact ⟨u, hv.1.trans h1, h2, h3⟩
  exact key _ t le_rfl h0 hT

/-! ## The assembly -/

/-- **The stages up to the grid points**, once: from any configuration, the final one or the grid
points are reached.  This contains the return of G13; the flag of G9 is kept. -/
theorem to_grid (h : StageProps St c) (f : Bool) :
    LeadsTo St (5 * c) (fun _ _ col p => Flag f col p) fun n m col p =>
      Done St n m col p ∨ (TwoColours col ∧ Grid col p ∧ Flag f col p) := by
  have e1 : LeadsTo St c (fun _ _ col p => Flag f col p)
      fun n m col p => Done St n m col p ∨ (Tri p ∧ Flag f col p) :=
    (h.lemma1 f).imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inr h
  have e2 : LeadsTo St c (fun _ _ col p => Tri p ∧ Flag f col p)
      fun n m col p => Done St n m col p ∨ (Under p ∧ Flag f col p) :=
    (h.lemma2 f).imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inr h
  have e3 : LeadsTo St c (fun _ _ col p => Under p ∧ Flag f col p)
      fun n m col p => Done St n m col p ∨ ((Circle p ∧ Flag f col p) ∨ Legal col p) :=
    (h.lemma3 f).imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inr h
  have e4 : LeadsTo St c (fun _ _ col p => (Circle p ∧ Flag f col p) ∨ Legal col p)
      fun n m col p => Done St n m col p ∨ (Circle p ∧ Flag f col p) :=
    LeadsTo.or (LeadsTo.of_imp fun _ _ _ _ h => Or.inr h)
      (h.returnG13.imp (fun _ _ _ _ h => h) fun _ _ _ _ h => h.imp id fun h => ⟨h.1, fun _ => h.2⟩)
  have e5 : LeadsTo St c (fun _ _ col p => Circle p ∧ Flag f col p)
      fun n m col p => Done St n m col p ∨ (TwoColours col ∧ Grid col p ∧ Flag f col p) := by
    intro n m col σ p hr t T hA hT
    by_cases h2 : TwoColours col
    · obtain ⟨u, h3, h4, h5⟩ := h.lemma4 f n m col σ p hr t T ⟨h2, hA⟩ hT
      exact ⟨u, h3, h4, Or.inr ⟨h2, h5⟩⟩
    · exact ⟨t, le_rfl, hT.le, Or.inl (h.oneColour n m col (p t) hr.twice h2 (hr.inj t) hA.1)⟩
  exact ((((e1.trans_or e2).trans_or e3).trans_or e4).trans_or e5).mono (by omega)

/-- **From any configuration to the final one in `13 * c * n` epochs.**  The grid points are reached at
most twice: before and after the return of G9.  Each time the return of G13 is used at most once. -/
theorem to_done (h : StageProps St c) : LeadsTo St (13 * c) (fun _ _ _ _ => True) (Done St) := by
  have e1 : LeadsTo St (5 * c) (fun _ _ _ _ => True)
      fun n m col p => Done St n m col p ∨ (TwoColours col ∧ Grid col p) :=
    (to_grid h false).imp (fun _ _ _ _ _ h => by cases h)
      fun _ _ _ _ h => h.imp id fun h => ⟨h.1, h.2.1⟩
  have e2 : LeadsTo St c (fun _ _ col p => TwoColours col ∧ Grid col p)
      fun n m col p => Done St n m col p ∨ SameExt col p :=
    h.returnG9.imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inr h
  have e3 : LeadsTo St (5 * c) (fun _ _ col p => SameExt col p)
      fun n m col p => Done St n m col p ∨ (TwoColours col ∧ Grid col p ∧ SameExt col p) :=
    (to_grid h true).imp (fun _ _ _ _ h _ => h)
      fun _ _ _ _ h => h.imp id fun h => ⟨h.1, h.2.1, h.2.2 rfl⟩
  have e4 : LeadsTo St c (fun _ _ col p => TwoColours col ∧ Grid col p ∧ SameExt col p)
      fun n m col p => Done St n m col p ∨ Sectors col p :=
    h.lemma5.imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inr h
  have e5 : LeadsTo St c (fun _ _ col p => Sectors col p)
      fun n m col p => Done St n m col p ∨ Done St n m col p :=
    h.lemma6.imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inl h
  exact ((((e1.trans_or e2).trans_or e3).trans_or e4).trans_or e5).mono (by omega) |>.imp
    (fun _ _ _ _ h => h) fun _ _ _ _ h => h.elim id id

/-- **The assembly**, for any step rule: the statements about the stages give, in every abstract run
from a well-formed start, a stationary separated configuration after `13 * c * n` epochs.  For
`progStep` the conclusion is the hypothesis of `theorem1_of_abstract` with the constant `13 * c`. -/
theorem holdsFrom_of_stages (h : StageProps St c) (w : model_v_opaque.World)
    (σ : RoundSchedule (Fin w.1.n)) (s : ℕ → Fin w.1.n → ℝ) (p : ℕ → Config w.1.n)
    (hσ : IsSSync σ) (hs : ∀ t i, s t i = 1 ∨ s t i = -1) (h0 : p 0 = w.1.start)
    (hp : ∀ t, p (t + 1) = St w.1.n w.1.m w.1.col (σ t) (s t) (p t)) (T : ℕ)
    (hT : EpochsBetween σ (13 * c * w.1.n) 0 T) : opaqueGoal.holdsFrom w.1.col p T := by
  obtain ⟨-, hinj, htw⟩ := w.2
  have hr : Run St w.1.col σ p := by
    refine ⟨htw, hσ, fun t => ?_, fun t => ⟨s t, hs t, hp t⟩⟩
    induction t with
    | zero => rw [h0]; exact hinj
    | succ t ih => rw [hp t]; exact h.distinct _ _ _ htw _ _ _ (hs t) ih
  obtain ⟨u, -, huT, hsep, hfix⟩ := to_done h _ _ _ σ p hr 0 T trivial hT
  refine holdsFrom_monotone w.1.col p huT ⟨fun t ht => ?_, hsep⟩
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih => rw [hp t, ih]; exact hfix _ _ (hs t)

/-- **The assembly for the revised program**: the statements about its stages give `Theorem1`.  The
hypothesis is proved nowhere here. -/
theorem theorem1_of_stages (h : StageProps revStep c) : Theorem1 :=
  Revised.theorem1_of_rule Revised.revised_equivariant (13 * c) fun w σ s p hσ hs h0 hp T hT =>
    holdsFrom_of_stages h w σ s p hσ hs h0 hp T hT

/-! ## One colour: the robots stop on the semicircle -/

/-- **Repair G6 for the program**: with one colour, distinct robots on the semicircle are in the final
configuration. -/
theorem oneColour_revStep : OneColour revStep := by
  intro n m col p htw h1 hp hC
  have hsee : ∀ i j, i ≠ j → SeesOpaque p i j := fun i j hij => hC.sees hp hij
  obtain ⟨a, b, H, hC⟩ := hC
  have hc : ∀ i j, col i = col j := fun i j => by
    by_contra h; exact h1 ⟨i, j, h⟩
  have hr := H.radius_pos
  constructor
  · refine ⟨!₂[midX (p a) (p b), p a 1], radius (p a) (p b), false, fun _ => 1, hr, ?_, fun i => ?_⟩
    · have hP : PresentColours col = {col a} := by
        ext x
        simp only [PresentColours, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨i, hi⟩ => by rw [← hi]; exact hc i a, fun h => ⟨a, h.symm⟩⟩
      refine ⟨?_, by rw [hP]; simp⟩
      rw [hP]; intro x hx y hy _
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      rw [hx, hy]
    · refine ⟨?_, ?_⟩
      · have h := hC i
        unfold OnC unitOf Program.unit at h
        simp only at h
        have h2 : (p i 0 - midX (p a) (p b)) ^ 2 + (p i 1 - p a 1) ^ 2 = radius (p a) (p b) ^ 2 := by
          field_simp at h; linarith
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
        simp only [Real.dist_eq, sq_abs, Nat.cast_one, one_mul]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [h2, Real.sqrt_sq hr.le]
      · by_cases ha : i = a
        · subst ha; simp
        · by_cases hb : i = b
          · subst hb; simp [H.level]
          · simpa using (H.below i ha hb).1.le
  · intro σ s hs
    exact Revised.step_oneColour H hC hc hsee σ hs

/-- Sanity: two robots on one level, in one colour. -/
def pair : Config 2 := fun i => !₂[(![-1, 1] : Fin 2 → ℝ) i, 0]

/-- Sanity: the hypotheses of the statements can hold for the revised program: `pair` is on the semicircle,
and staying there is a run. -/
theorem pair_run : Circle pair ∧ Run revStep (fun _ => (0 : Fin 1)) (fun _ => Set.univ) fun _ => pair := by
  have hinj : Function.Injective pair := by
    intro i j h
    have h0 := congrArg (fun q : P => q 0) h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [pair] at h0)
  have H : Diam pair 0 1 := ⟨by simp [pair], by simp [pair], fun i h0 h1 => by
    fin_cases i
    · exact absurd rfl h0
    · exact absurd rfl h1⟩
  have hC : Circle pair := ⟨0, 1, H, fun i => by
    fin_cases i
    · show OnC (unitOf pair 0 1 0); rw [unitOf_left H]; norm_num [OnC, endL]
    · show OnC (unitOf pair 0 1 1); rw [unitOf_right H]; norm_num [OnC, endR]⟩
  have htw : Twice fun _ : Fin 2 => (0 : Fin 1) := by unfold Twice; decide
  refine ⟨hC, htw, ⟨fun _ => Set.univ_nonempty, fun _ t => ⟨t, le_rfl, trivial⟩⟩, fun _ => hinj,
    fun _ => ⟨fun _ => 1, fun _ => Or.inl rfl, ?_⟩⟩
  exact ((oneColour_revStep 2 1 _ pair htw (fun ⟨_, _, h⟩ => h rfl) hinj hC).2 _ _
    fun _ => Or.inl rfl).symm

/-! ## The program of #6853 does not separate every start -/

section Frozen

open MobilityMatters.Survey.Separation.Opaque.Distinct

/-- **Distinctness fails for the program** (`collision_stage4`, #6878). -/
theorem not_keepsDistinct : ¬ KeepsDistinct progStep := fun h =>
  (collision_stage4 (s := fun _ => 1) fun _ => Or.inl rfl).2
    (h 4 2 fourCol (by unfold Twice; decide) Set.univ _ four (fun _ => Or.inl rfl) four_injective)

/-- So the statements about the stages do not all hold for the program of #6853. -/
theorem not_stageProps (c : ℕ) : ¬ StageProps progStep c := fun h => not_keepsDistinct h.distinct

/-- The abscissas after the collision. -/
def twinX : Fin 4 → ℝ := ![-1, 1, Real.sin eps, Real.sin eps]
/-- The ordinates. -/
def twinY : Fin 4 → ℝ := ![0, 0, -Real.cos eps, -Real.cos eps]
/-- **The configuration after the collision**: two robots of different colours at the code point `0`. -/
def twin : Config 4 := fun i => !₂[twinX i, twinY i]

@[simp] theorem twin_zero (i : Fin 4) : twin i 0 = twinX i := by simp [twin]
@[simp] theorem twin_one (i : Fin 4) : twin i 1 = twinY i := by simp [twin]

theorem cosEps_pos : 0 < Real.cos eps := by
  have := eps_bounds
  have := Real.two_le_pi
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

theorem four_sees_all : ∀ i j : Fin 4, i ≠ j → SeesOpaque four i j := by
  obtain ⟨c0, c1, -⟩ := cQ_bounds
  obtain ⟨e0, e1⟩ := sinEps_bounds
  intro i j hj
  refine sees_of fun l hl hl' b h0 h1 a0 a1 => ?_
  simp only [four_zero, four_one] at a0 a1
  fin_cases i <;> fin_cases j <;> first | exact hj rfl | skip
  all_goals fin_cases l <;> first | exact hl rfl | exact hl' rfl | skip
  all_goals simp [fourX, fourY] at a0 a1
  all_goals nlinarith

theorem twin_sees : ∀ i j : Fin 4, i ≠ j → SeesOpaque twin i j := by
  have hc := cosEps_pos
  obtain ⟨e0, e1⟩ := sinEps_bounds
  intro i j hj
  refine sees_of fun l hl hl' b h0 h1 a0 a1 => ?_
  simp only [twin_zero, twin_one] at a0 a1
  fin_cases i <;> fin_cases j <;> first | exact hj rfl | skip
  all_goals fin_cases l <;> first | exact hl rfl | exact hl' rfl | skip
  all_goals simp [twinX, twinY] at a0 a1
  all_goals first | nlinarith | (rcases a1 with a1 | a1 <;> linarith)

theorem four_diam : Diam four 0 1 := by
  obtain ⟨c0, c1, c2⟩ := cQ_bounds
  obtain ⟨e0, e1⟩ := sinEps_bounds
  refine ⟨by simp [fourY], by simp [fourX], fun i h0 h1 => ?_⟩
  unfold InDisc midX radius
  simp only [four_zero, four_one]
  fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | skip
  all_goals simp [fourX, fourY]
  all_goals constructor <;> norm_num <;> nlinarith

theorem twin_diam : Diam twin 0 1 := by
  have hc := cosEps_pos
  have h2 := Real.sin_sq_add_cos_sq eps
  refine ⟨by simp [twinY], by simp [twinX], fun i h0 h1 => ?_⟩
  unfold InDisc midX radius
  simp only [twin_zero, twin_one]
  fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | skip
  all_goals simp [twinX, twinY]
  all_goals ((constructor <;> norm_num); nlinarith)

theorem twin_unit (i : Fin 4) : unitOf twin 0 1 i = (twinX i, twinY i) := by
  have h0 : midX (twin 0) (twin 1) = 0 := by simp [midX, twinX]
  have h1 : radius (twin 0) (twin 1) = 1 := by simp [radius, twinX]; norm_num
  unfold unitOf Program.unit
  rw [h0, h1]; simp [twinY]

/-- The first round leads to `twin`, for all signs. -/
theorem four_step {s : Fin 4 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    absStep fourCol Set.univ s four = twin := by
  have h := fun i => absDest_ends (col := fourCol) four_diam four_sees_all (hs i)
  funext i
  rw [absStep, ite_eq_left (Set.mem_univ i)]
  fin_cases i
  · refine (h 0).1.trans (P_ext ?_ ?_) <;> simp [fourX, fourY, twinX, twinY]
  · refine (h 1).2.trans (P_ext ?_ ?_) <;> simp [fourX, fourY, twinX, twinY]
  · refine (four_dest_two (hs 2)).trans (P_ext ?_ ?_) <;> simp [twinX, twinY]
  · refine (four_dest_three (hs 3)).trans (P_ext ?_ ?_) <;> simp [twinX, twinY]

/-- A robot of the pair stays: it sees a second robot on the signalling arc in its own half, so the
grid test fails, and stage 3 finds its arc occupied. -/
theorem twin_act {s : ℝ} (hs : s = 1 ∨ s = -1) {i j : Fin 4} (hji : j ≠ i)
    (hi : (twinX i, twinY i) = (Real.sin eps, -Real.cos eps))
    (hj : (twinX j, twinY j) = (Real.sin eps, -Real.cos eps)) (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
    (viewIn (unitOf twin 0 1) fourCol s i).act = .stay := by
  have hc := cosEps_pos
  obtain ⟨e0, e1⟩ := sinEps_bounds
  have h2 := Real.sin_sq_add_cos_sq eps
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  set D := viewIn (unitOf twin 0 1) fourCol s i with hD
  have hme : D.me = (s * Real.sin eps, -Real.cos eps) := by
    show refl s (unitOf twin 0 1 i) = _
    rw [twin_unit, hi]; rfl
  have hmem : ∀ l, l ≠ i → ((s * twinX l, twinY l), fourCol l) ∈ D.seen := by
    intro l hl
    refine Finset.mem_image.2 ⟨l, by simp [hl], ?_⟩
    show (InnerPoint.refl s (unitOf twin 0 1 l), fourCol l) = _
    rw [twin_unit]; rfl
  have hC : OnC D.me := by
    rw [hme]; show (s * Real.sin eps) ^ 2 + (-Real.cos eps) ^ 2 = 1
    rw [mul_pow, pow_two s, hss]; linarith
  have hk1 : 1 < D.k := by
    unfold DiscView.k
    refine Finset.one_lt_card.2 ⟨fourCol 0, Finset.mem_image_of_mem Prod.snd (hmem 0 hi0.symm),
      fourCol 1, Finset.mem_image_of_mem Prod.snd (hmem 1 hi1.symm), by decide⟩
  have hk2 : D.k ≤ 2 := by
    unfold DiscView.k; exact (Finset.card_le_univ _).trans (by simp)
  have hn : D.n ≤ 4 := by
    have h1 : D.seen.card ≤ (Finset.univ.filter fun l => l ≠ i).card := Finset.card_image_le
    have h3 : (Finset.univ.filter fun l : Fin 4 => l ≠ i).card = 3 := by
      clear * -; revert i; decide
    unfold DiscView.n; omega
  have hI : D.I ≤ 16 := by
    unfold DiscView.I
    calc 2 * D.n * D.k ≤ 2 * 4 * 2 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn) hk2
      _ = 16 := by norm_num
  have hI0 : 0 < D.I := by
    unfold DiscView.I DiscView.n; positivity
  have hA : D.Arc D.me := by
    refine ⟨hC, ?_⟩
    rw [hme]
    have hIr : (0 : ℝ) < D.I := by exact_mod_cast hI0
    have hIr' : (D.I : ℝ) ≤ 16 := by exact_mod_cast hI
    have hpi := Real.pi_pos
    have hal : ((D.I : ℝ) - 1) * D.alpha = Real.pi / 2 - D.alpha := by
      unfold DiscView.alpha; field_simp
    have hea : eps < D.alpha := by
      have h4 : Real.pi / 32 ≤ D.alpha := by
        unfold DiscView.alpha
        exact div_le_div_of_nonneg_left hpi.le (by positivity) (by linarith)
      have h5 : eps < Real.pi / 32 := by unfold eps; push_cast; linarith
      linarith
    have hap : D.alpha ≤ Real.pi := by
      unfold DiscView.alpha
      have : (1 : ℝ) ≤ D.I := by exact_mod_cast hI0
      rw [div_le_iff₀ (by positivity)]; nlinarith
    show -Real.cos eps < -Real.sin (((D.I : ℝ) - 1) * D.alpha)
    rw [hal, Real.sin_pi_div_two_sub]
    exact neg_lt_neg (Real.cos_lt_cos_of_nonneg_of_le_pi eps_bounds.1.le hap hea)
  -- the other robot of the pair
  have htw : (D.me, fourCol j) ∈ D.seen := by
    have := hmem j hji
    rw [(Prod.mk.inj hj).1, (Prod.mk.inj hj).2] at this
    rw [hme]; exact this
  have hoth : (D.me, fourCol j) ∈ D.others := by
    refine Finset.mem_filter.2 ⟨htw, fun h => ?_, fun h => ?_⟩ <;>
    · have := congrArg Prod.snd h
      rw [hme] at this
      simp [endL, endR] at this
      linarith
  have harc : (D.me, fourCol j) ∈ D.arcs := Finset.mem_filter.2 ⟨hoth, hA⟩
  have hG : ¬ D.GridOK := by
    rintro ⟨⟨-, h | ⟨o, ho, h⟩⟩ | ⟨h, -⟩, -⟩
    · rw [h] at harc; simp at harc
    · rw [ho, Finset.mem_singleton] at harc
      rw [← harc] at h
      have := mul_self_nonneg (side D.me)
      simp only at h
      linarith
    · exact h hA
  have hside : side D.me ≠ 0 := by
    rw [hme]
    unfold side
    rcases hs with rfl | rfl
    · rw [ite_eq_left (by simpa using e0)]; norm_num
    · rw [ite_eq_right (by simp; linarith), ite_eq_left (by simpa using e0)]; norm_num
  have hown : ownSide D.me = side D.me := by unfold ownSide; rw [ite_eq_right hside]
  have hpack : D.pack = .stay := by
    unfold DiscView.pack
    rw [ite_eq_left]
    exact ⟨_, Finset.mem_filter.2 ⟨hoth, Or.inl hown.symm⟩, min_le_right _ _, le_max_right _ _⟩
  unfold DiscView.act
  rw [ite_eq_right (by omega), ite_eq_right (not_not.2 hC), ite_eq_left hG, hpack, ite_self]

/-- **The pair is frozen**: no step changes `twin`. -/
theorem twin_step (σ : Set (Fin 4)) {s : Fin 4 → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    absStep fourCol σ s twin = twin := by
  have h := fun i => absDest_ends (col := fourCol) twin_diam twin_sees (hs i)
  funext i
  by_cases hi : i ∈ σ
  · rw [absStep, ite_eq_left hi]
    fin_cases i
    · exact (h 0).1
    · exact (h 1).2
    · refine (absDest_below twin_diam twin_sees (hs 2) (by decide) (by decide)).1 ?_
      rw [viewOf_eq twin_diam twin_sees (hs 2) (by decide) (by decide)]
      exact twin_act (hs 2) (j := 3) (by decide) rfl rfl (by decide) (by decide)
    · refine (absDest_below twin_diam twin_sees (hs 3) (by decide) (by decide)).1 ?_
      rw [viewOf_eq twin_diam twin_sees (hs 3) (by decide) (by decide)]
      exact twin_act (hs 3) (j := 2) (by decide) rfl rfl (by decide) (by decide)
  · exact absStep_inactive fourCol s twin hi

/-- Two robots of different colours at one point are not separated. -/
theorem twin_not_separated : ¬ SemicirclesAt fourCol twin := by
  rintro ⟨o, rad, up, idx, hrad, ⟨hinj, -⟩, hmem⟩
  have h2 := (hmem 2).1
  have h3 := (hmem 3).1
  have e : twin 2 = twin 3 := by refine P_ext ?_ ?_ <;> simp [twinX, twinY]
  rw [e, h3] at h2
  have h4 : idx (fourCol 3) = idx (fourCol 2) := by exact_mod_cast mul_right_cancel₀ hrad.ne' h2
  have := hinj (by simp [PresentColours]) (by simp [PresentColours]) h4
  exact absurd this (by decide)

/-- **The program of #6853 never separates the four robots of `fourWorld`** in the fully synchronous
schedule, whatever the signs of the frames are. -/
theorem four_never {s : ℕ → Fin 4 → ℝ} {p : ℕ → Config 4} (hs : ∀ t i, s t i = 1 ∨ s t i = -1)
    (h0 : p 0 = four) (hp : ∀ t, p (t + 1) = absStep fourCol Set.univ (s t) (p t)) :
    (∀ t, p (t + 1) = twin) ∧ ∀ T, ¬ opaqueGoal.holdsFrom fourCol p T := by
  have h : ∀ t, p (t + 1) = twin := by
    intro t
    induction t with
    | zero => rw [hp 0, h0, four_step (hs 0)]
    | succ t ih => rw [hp (t + 1), ih, twin_step _ (hs (t + 1))]
  refine ⟨h, fun T hT => twin_not_separated ?_⟩
  have := hT.1 (T + 1) (Nat.le_succ T)
  rw [← h T, this]; exact hT.2

/-- `fourWorld` as an instance of the model. -/
def fourW : model_v_opaque.World := ⟨fourWorld, fourWorld_wellFormed⟩

/-- **The program of #6853 does not solve the model**: it fails from a well-formed start. -/
theorem program_fails : ¬ model_v_opaque.Solves program fourW := by
  intro h
  have ha := syncRun_admitted program fourWorld (by decide) fourW.junk
  obtain ⟨s, hs, h0, h1⟩ := run_eq_absStep fourWorld _ _ ha
  obtain ⟨T, hT⟩ : GoalOpaque fourCol (syncRun program fourWorld fourW.junk).pos := h _ ha
  exact (four_never hs h0 h1).2 T hT

/-- **The hypothesis of `theorem1_of_abstract` is false for every constant**, so `Theorem1` cannot be
proved with the rule of #6853. -/
theorem abstract_hypothesis_false (C : ℕ) :
    ¬ ∀ (w : model_v_opaque.World) (σ : RoundSchedule (Fin w.1.n)) (s : ℕ → Fin w.1.n → ℝ)
      (p : ℕ → Config w.1.n), IsSSync σ → (∀ t i, s t i = 1 ∨ s t i = -1) → p 0 = w.1.start →
      (∀ t, p (t + 1) = absStep w.1.col (σ t) (s t) (p t)) →
      ∀ T, EpochsBetween σ (C * w.1.n) 0 T → opaqueGoal.holdsFrom w.1.col p T := by
  intro h
  exact program_fails (solves_of_timeBound (timeBound_of_abstract fourW (C * fourW.1.n) (h fourW)))

end Frozen

end

end MobilityMatters.Survey.Separation.Opaque.Stages
