module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07

@[expose] public section

/-!
# Shared: destinations follow the automorphism `gG`

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8 (helper of the hypercube round-robin lassos).

| Source | Lean name | Status |
| --- | --- | --- |
| helper of Corollary 1 p.8 | `hdest_gG_gen` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HdestGg

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (Wd gG hframe_gG)

/-- **Moves follow the automorphism**: the answer `m`, read in the frame `σ * ρ` at
`gG σ s y p`, leads to the image under `gG σ s y` of the node it leads to from `p` in the
frame `ρ` (`m = none`: both robots stay). -/
theorem hdest_gG_gen {d : ℕ} (σ ρ : Equiv.Perm (Fin d)) (s y p : Wd d) (m : Option (Fin d)) :
    hdest (gG σ s y p) (σ * ρ) m = gG σ s y (hdest p ρ m) := by
  cases m with
  | none => rfl
  | some j => exact hframe_gG σ ρ s y p (unitW j)

end MobilityMatters.Survey.GatheringObliviousGraphs.HdestGg
