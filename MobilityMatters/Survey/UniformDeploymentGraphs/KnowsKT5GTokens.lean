module

public import MobilityMatters.Assemble.UniformDeployment.KnowsKStates

@[expose] public section

/-!
# Theorem 5 of [Shibata2022Almost], gathered phase: token periodicity (hub task #3435 split)

An agent that walks in one direction meets the `k` tokens (on `k` distinct homes) exactly `k`
times in any `n` consecutive nodes. This is why the `(k+1)`-st token sighting of a sweep of the
protocol `KnowsKT5GProtocol` lies exactly `n` moves after the first.

| Source | Lean name | Status |
| --- | --- | --- |
| [Shibata2022Almost] §4.1 (k+1 token sightings in one direction give `n`) | `tok_period` | PROVED |
| helper: the one-direction walk visits `n` distinct nodes in `n` steps | `walk_injOn` | PROVED |
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GTokens

/-- The walk `d ↦ y + σ (a + d)` is injective on `d < n`. -/
theorem walk_injOn {n : ℕ} (y σ : ZMod n) (hσ : σ = 1 ∨ σ = -1) (a : ℕ) :
    Set.InjOn (fun d : ℕ => y + σ * ((a + d : ℕ) : ZMod n)) (Finset.range n) := by
  have hunit : IsUnit σ := by rcases hσ with rfl | rfl <;> simp
  intro d₁ h₁ d₂ h₂ he
  simp only [Finset.coe_range, Set.mem_Iio] at h₁ h₂
  have h3 : ((a + d₁ : ℕ) : ZMod n) = ((a + d₂ : ℕ) : ZMod n) :=
    hunit.mul_left_cancel (add_left_cancel he)
  have h4 : d₁ ≡ d₂ [MOD n] :=
    Nat.ModEq.add_left_cancel' a ((ZMod.natCast_eq_natCast_iff _ _ _).1 h3)
  unfold Nat.ModEq at h4
  rwa [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at h4

/-- **Token periodicity**: on the walk `y + σ (a + d)` (`σ = ±1`), the `n` steps
`d = 0, …, n - 1` visit every node once, so exactly `k` of them carry a token. -/
theorem tok_period {n k : ℕ} [NeZero n] (home : Fin k → ZMod n) (hh : Function.Injective home)
    (y σ : ZMod n) (hσ : σ = 1 ∨ σ = -1) (a : ℕ) :
    ((Finset.range n).filter fun d => ∃ j, home j = y + σ * ((a + d : ℕ) : ZMod n)).card = k := by
  classical
  have hinj := walk_injOn y σ hσ a
  have himg : (Finset.range n).image (fun d : ℕ => y + σ * ((a + d : ℕ) : ZMod n)) =
      Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, ZMod.card]
  have hfilter : ((Finset.range n).filter fun d => ∃ j, home j = y + σ * ((a + d : ℕ) : ZMod n)).image
      (fun d : ℕ => y + σ * ((a + d : ℕ) : ZMod n)) = Finset.univ.image home := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d, ⟨_, j, hj⟩, rfl⟩
      exact ⟨j, hj⟩
    · rintro ⟨j, rfl⟩
      have hx : home j ∈ (Finset.range n).image
          (fun d : ℕ => y + σ * ((a + d : ℕ) : ZMod n)) := himg ▸ Finset.mem_univ _
      obtain ⟨d, hd, hfd⟩ := Finset.mem_image.1 hx
      exact ⟨d, ⟨hd, j, hfd.symm⟩, hfd⟩
  rw [← Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))),
    hfilter, Finset.card_image_of_injective _ hh, Finset.card_univ, Fintype.card_fin]

end MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GTokens
