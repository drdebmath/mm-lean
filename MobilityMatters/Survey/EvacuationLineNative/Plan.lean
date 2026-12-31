module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Survey.EvacuationLineWirelessUpper
public import MobilityMatters.Survey.EvacuationLineF2FUpper

@[expose] public section

namespace MobilityMatters.Survey.EvacuationLine.Native
open MobilityMatters.Assemble.Search
open Classical

/-- Embed the existing scalar paths, retaining a fixed algorithm ratio. -/
noncomputable def nativePlan {k : ℕ}
    (γ : ℝ → Fin k → ℝ → ℝ) (ratio : ℝ) : SearchStrategy where
  k := k
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ i t => !₂[γ (w.hidden 0) i t, 0]
  T := ratio
  reports := fun w i t =>
    if (!₂[γ (w.hidden 0) i t, 0] : EuclideanSpace ℝ (Fin 2)) = w.hidden
    then some w.hidden else none
end MobilityMatters.Survey.EvacuationLine.Native
