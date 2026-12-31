module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Safety
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Live

@[expose] public section

/-!
# Rooted dispersion of `rootedRule` within `O(k)` epochs (hub task 3378)

[Pattanayak2025OptimalAsync] Thm 2 p. 19 (rooted starts, Alg. 5), for the concrete rule
`AsyncRootedLinear.Rule.rootedRule`: on every fair run from a rooted start the agents are on
pairwise distinct nodes after `C·k + C` epochs, and stay there.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Thm 2 p. 19, Alg 5 (rooted), for `rootedRule` | `rootedRule_disperses` | PROVED from `rootedRule_allSettled` (Run/Live), `allSettled_injective` (Run/Safety) and `allSettled_stable` (Run/Stable); graphs without self-loops (source p. 5: simple graph); fair SSYNC with atomic LCM (finding A1), a restriction of the paper's ASYNC |
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Disperse

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- **Dispersion within `C·k + C` epochs** of `rootedRule` from a rooted start, stable from then
on. -/
theorem rootedRule_disperses : ∃ C : ℕ, ∀ (n D k : ℕ)
    (R : ARun rootedDs rootedRule rootedInit n D k), (∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x) →
    (∀ i j, R.pos 0 i = R.pos 0 j) →
    ∀ r, EpochsBy R.act (C * k + C) r →
      ∃ r' ≤ r, (∀ i j, i ≠ j → R.pos r' i ≠ R.pos r' j) ∧
        ∀ t, r' ≤ t → ∀ i, R.pos t i = R.pos r' i := by
  obtain ⟨C, hC⟩ := Run.rootedRule_allSettled
  refine ⟨C, fun n D k R hloop hroot r hr => ?_⟩
  obtain ⟨t, htr, ht⟩ := hC n D k R hloop hroot r hr
  exact ⟨t, htr, Run.allSettled_injective R hroot ht,
    fun t' ht' i => (Run.allSettled_stable R ht t' ht').2 i⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Disperse
