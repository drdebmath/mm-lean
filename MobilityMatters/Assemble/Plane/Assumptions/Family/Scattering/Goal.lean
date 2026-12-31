module

public import MobilityMatters.Assemble.Plane.Assumptions.Family.Goal

@[expose] public section

/-!
# The goal of the family `scattering`

The robots reach pairwise distinct points and stay there (with a radius: without disconnecting their visibility graph).

The goal record of the variant (`PlaneGoal`) is the argument.  Part of the split of the plane engine by assumption (13 Nov 2026, `ownscratch/assumption-split-plane/`); the old engine's reading of the value (`Assemble/Plane.lean`) is this meaning (`Assemble/Plane/SplitCheck.lean`, by `rfl`).
-/

/-! ## The goal predicates (moved verbatim from `Assemble/Plane.lean`, full names kept) -/

namespace MobilityMatters.Assemble.Plane

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane

noncomputable section

/-- The **goal of the family `scattering`** on a run (5 Nov 2026): the robots reach pairwise
distinct points and stay there (`Survey.Scattering.Scatters`); with a radius `V`, from a start
whose visibility graph (radius `V`) is connected, they do so without ever disconnecting it
(`Survey.Scattering.ScattersPreservingVisibility`, [Izumi2018Connectivity]).  The connected
start is the precondition of that variant; it is read in the goal, so that the instances of the
family stay all the starts of the plane. -/
def scatteringHolds (r : Option ℝ) {m : ℕ} (c : ℕ → Config m) : Prop :=
  match r with
  | Option.none => Survey.Scattering.Scatters c
  | Option.some V => (Survey.Scattering.visibilityGraph V (c 0)).Connected →
      Survey.Scattering.ScattersPreservingVisibility V c

/-- The scattering goal **from round `T`**: the robots stand at pairwise distinct points in
round `T` and do not move afterwards (and, with a radius, the visibility graph is connected in
every round, when it is at the start). -/
def scatteringFrom (r : Option ℝ) {m : ℕ} (c : ℕ → Config m) (T : ℕ) : Prop :=
  match r with
  | Option.none => Function.Injective (c T) ∧ ∀ t ≥ T, c t = c T
  | Option.some V => (Survey.Scattering.visibilityGraph V (c 0)).Connected →
      (Function.Injective (c T) ∧ ∀ t ≥ T, c t = c T) ∧
        ∀ t, (Survey.Scattering.visibilityGraph V (c t)).Connected

/-- The scattering goal from a round is the goal. -/
theorem scatteringHolds_of_from {r : Option ℝ} {m : ℕ} {c : ℕ → Config m} {T : ℕ}
    (h : scatteringFrom r c T) : scatteringHolds r c := by
  cases r with
  | none => exact (⟨T, h⟩ : Survey.Scattering.Scatters c)
  | some V =>
      intro h0
      exact ⟨⟨T, (h h0).1⟩, (h h0).2⟩

/-- The scattering goal from a round holds from every later round. -/
theorem scatteringFrom_mono {r : Option ℝ} {m : ℕ} {c : ℕ → Config m} {T T' : ℕ}
    (hT : T ≤ T') (h : scatteringFrom r c T) : scatteringFrom r c T' := by
  have key : (Function.Injective (c T) ∧ ∀ t ≥ T, c t = c T) →
      (Function.Injective (c T') ∧ ∀ t ≥ T', c t = c T') := by
    rintro ⟨hinj, hstay⟩
    have hc := hstay T' hT
    refine ⟨?_, fun t ht => (hstay t (hT.trans ht)).trans hc.symm⟩
    rw [hc]; exact hinj
  cases r with
  | none => exact key h
  | some V =>
      intro h0
      exact ⟨key (h h0).1, (h h0).2⟩

end

end MobilityMatters.Assemble.Plane

namespace MobilityMatters.Assemble.Plane.Assumptions.Family.Scattering.Goal

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- **The goal of the family `scattering`**, for the goal record `goal`. -/
def meaning (goal : PlaneGoal) : Family.Goal.Meaning where
  start _ _ _ := True
  holdsRun F {_} {_} {_} e _ :=
    F.ifNone (scatteringHolds goal.scatterRadius (fun t i => (e.conf t i).1.1))
      (scatteringHolds goal.scatterRadius (fun t i => (e.conf t i).1.1))
  holdsRunFrom F {_} {k} {_} e _ T :=
    let pos : ℕ → Config k := fun t i => (e.conf t i).1.1
    let sc : Prop := scatteringFrom goal.scatterRadius pos T
    F.ifNone sc sc
  holdsEv F {_} pos _ _ _ :=
    F.ifNone (scatteringHolds goal.scatterRadius pos) (scatteringHolds goal.scatterRadius pos)
  holdsEvFrom F {_} pos _ _ _ T :=
    let sc : Prop := scatteringFrom goal.scatterRadius pos T
    F.ifNone sc sc

end

end MobilityMatters.Assemble.Plane.Assumptions.Family.Scattering.Goal
