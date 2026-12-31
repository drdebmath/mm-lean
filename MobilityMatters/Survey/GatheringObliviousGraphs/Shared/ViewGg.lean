module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers07

@[expose] public section

/-!
# Shared: views follow the automorphism `gG`

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8 (helper of the hypercube round-robin lassos).

| Source | Lean name | Status |
| --- | --- | --- |
| helper of Corollary 1 p.8 | `view_gG_gen` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.ViewGg

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Helpers07 (Wd gG gG_inj hviewN hframe_gG)

/-- **Views follow the automorphism**: without multiplicity detection, a robot at `gG σ s y p`
in the frame `σ * ρ` sees, in a configuration `c'` whose occupied nodes are the images under
`gG σ s y` of those of `c`, what a robot at `p` sees in `c` in the frame `ρ`. -/
theorem view_gG_gen {d k k' : ℕ} (σ ρ : Equiv.Perm (Fin d)) (s y : Wd d) (c : Fin k → Wd d)
    (c' : Fin k' → Wd d) (p : Wd d)
    (h : ∀ w, (∃ r, c' r = w) ↔ (∃ r, gG σ s y (c r) = w)) :
    hview .none c' (gG σ s y p) (σ * ρ) = hview .none c p ρ := by
  funext z
  rw [hviewN, hviewN, hframe_gG]
  refine if_congr ?_ rfl rfl
  rw [h]
  exact ⟨fun ⟨r, hr⟩ => ⟨r, gG_inj σ s y hr⟩, fun ⟨r, hr⟩ => ⟨r, by rw [hr]⟩⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.ViewGg
