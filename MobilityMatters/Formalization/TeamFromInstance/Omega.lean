module

public import MobilityMatters.Formalization.TeamFromInstance.Core
public import MobilityMatters.Formalization.Framework.Omega

@[expose] public section

/-!
# The team from the instance: Omega

Split from `Formalization/TeamFromInstance.lean` on 12 Nov 2026; `TeamFromInstance.lean`
imports every part.  A new shape goes into a new small file, never into the core.
-/

namespace MobilityMatters.Formalization

/-! ## `Ω` and `Θ`, with the growth clause -/

/-- **`Ω(f)`** (option A): every algorithm that meets the goal on every admitted instance of
`P` has, for some `c > 0` and every `N`, an admitted instance of `P` on which `f` is at least `N`
(the **growth clause**) and `f w ≤ c · μ + c`.  Without the growth clause a witness with a
team of one would meet every `Ω(g(team))` (`teamTimeModel_needsOmega_degenerate`). -/
def NeedsOmegaT (M : Model) (μ : M.Algo → M.World → ℕ) (f : M.World → ℕ)
    (P : M.World → Prop := fun _ => True) : Prop :=
  ∀ alg : M.Algo, (∀ w, M.admits alg w → P w → M.Solves alg w) →
    ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, ∃ w, M.admits alg w ∧ P w ∧ N ≤ f w ∧
      f w ≤ c * μ alg w + c

/-- **A time `Ω(f)`** (option A): an unbounded time meets the bound. -/
def NeedsOmegaTimeT (M : Model) (f : M.World → ℕ) (P : M.World → Prop := fun _ => True) : Prop :=
  ∀ alg : M.Algo, (∀ w, M.admits alg w → P w → M.Solves alg w) →
    ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, ∃ w, M.admits alg w ∧ P w ∧ N ≤ f w ∧
      (¬ M.timeBounded alg w ∨ f w ≤ c * M.time alg w + c)

theorem NeedsOmegaTimeT.of_needsOmegaT {M : Model} {f : M.World → ℕ} {P : M.World → Prop}
    (h : NeedsOmegaT M (fun alg w => M.time alg w) f P) : NeedsOmegaTimeT M f P := by
  intro alg hsol
  obtain ⟨c, hc, hN⟩ := h alg hsol
  exact ⟨c, hc, fun N => let ⟨w, h1, h2, h3, h4⟩ := hN N; ⟨w, h1, h2, h3, Or.inr h4⟩⟩

/-- **`Θ(f)`** (option A). -/
def ThetaBoundT (M : Model) (a c b t : Bound M.World) (μ : M.Algo → M.World → ℕ)
    (f : M.World → ℕ) (P : M.World → Prop := fun _ => True) : Prop :=
  ClaimT M a c b t ∧ NeedsOmegaT M μ f P

/-- **The tightness of the time** (option A). -/
def ThetaBoundTimeT (M : Model) (a c b t : Bound M.World) (f : M.World → ℕ)
    (P : M.World → Prop := fun _ => True) : Prop :=
  ClaimT M a c b t ∧ NeedsOmegaTimeT M f P

/-- **The tightness of the time on a class `P` of instances** (12 Nov 2026): the claim and the
`Ω` both on the class. -/
def ThetaBoundTimeTOn (M : Model) (P : M.World → Prop) (a c b t : Bound M.World)
    (f : M.World → ℕ) : Prop :=
  ClaimTOn M P a c b t ∧ NeedsOmegaTimeT M f P

/-- **`Ω(f)` for every size and every team** of the class `P`, from the team `K` on (11 Nov 2026,
`verify/survey/uniform-deployment-graphs.md` row 5).  `NeedsOmegaTimeT` lets the prover pick the
instances, so a family with a fixed team would meet a bound such as `Ω(k n)` whose growth comes
from the size alone; a worst case **for every team** asks, for every size `n` and every team
`k ≥ K` of the class that has an admitted instance of that size and team, such an instance on
which the measure is at least `f / c` (or unbounded).  Moved here from
`Survey/UniformDeploymentGraphs/MovesLower.lean`, verbatim. -/
def NeedsOmegaTimeEveryTeam (M : Model) (f : M.World → ℕ) (P : M.World → Prop) : Prop :=
  ∀ alg : M.Algo, (∀ w, M.admits alg w → P w → M.Solves alg w) →
    ∃ c : ℕ, 0 < c ∧ ∃ K : ℕ, ∀ n k : ℕ, K ≤ k →
      (∃ w, M.size w = n ∧ M.team w = k ∧ M.admits alg w ∧ P w) →
      ∃ w, M.size w = n ∧ M.team w = k ∧ M.admits alg w ∧ P w ∧
        (¬ M.timeBounded alg w ∨ f w ≤ c * M.time alg w + c)

/-- **Old size-indexed `Ω` proofs transfer** (`NeedsOmegaT.of_size`): when `f` grows with the
size, the old witness of size at least `N'` meets the growth clause. -/
theorem NeedsOmegaT.of_size {M : Model} {μ : M.Algo → M.World → ℕ} {f : M.World → ℕ}
    (hf : ∀ N, ∃ N', ∀ w, N' ≤ M.size w → N ≤ f w) (h : NeedsOmega M μ f) :
    NeedsOmegaT M μ f := by
  intro alg hsol
  obtain ⟨c, hc, hN⟩ := h alg (fun w hw => hsol w hw trivial)
  refine ⟨c, hc, fun N => ?_⟩
  obtain ⟨N', hN'⟩ := hf N
  obtain ⟨w, hw, hs, hle⟩ := hN N'
  exact ⟨w, hw, trivial, hN' w hs, hle⟩

theorem NeedsOmegaTimeT.of_size {M : Model} {f : M.World → ℕ}
    (hf : ∀ N, ∃ N', ∀ w, N' ≤ M.size w → N ≤ f w) (h : NeedsOmegaTime M f) :
    NeedsOmegaTimeT M f := by
  intro alg hsol
  obtain ⟨c, hc, hN⟩ := h alg (fun w hw => hsol w hw trivial)
  refine ⟨c, hc, fun N => ?_⟩
  obtain ⟨N', hN'⟩ := hf N
  obtain ⟨w, hw, hs, hle⟩ := hN N'
  exact ⟨w, hw, trivial, hN' w hs, hle⟩

end MobilityMatters.Formalization
