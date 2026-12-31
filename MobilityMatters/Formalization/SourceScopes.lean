module

public import MobilityMatters.Formalization.Contracts

@[expose] public section

/-!
# Source-specific size and team scopes

These statement shapes depend only on the model interface. Operational model
implementations may import the generated claims without creating an import cycle.
-/
namespace MobilityMatters.Formalization

/-- Fix size and program team before asking whether a uniform solver exists. -/
def fixedSizeTeamScope (M : Model) (n k : ℕ) : ClaimScope M :=
  ⟨fun w => M.size w = n, fun p => M.agents p = k⟩

/-- The periodic exclusive-ring impossibility, retaining every fixed applicable
size/team pair. `2*k<n` expresses real half-size comparison without truncation.
The claim is unconditional impossibility in that class, not a conditional
resource lower bound requiring a successful solver within the impossible class. -/
def PeriodicRingQuestion (M : Model) : Prop :=
  ∀ n k : ℕ, 3 ≤ n → 0 < k → k ∣ n → 2 * k < n →
    ScopedQuestion M (fixedSizeTeamScope M n k) .finite .finite .finite .finite

end MobilityMatters.Formalization
