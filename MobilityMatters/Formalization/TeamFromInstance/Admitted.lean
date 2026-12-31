module

public import MobilityMatters.Formalization.TeamFromInstance.Core
public import MobilityMatters.Formalization.TeamFromInstance.Complexity
public import MobilityMatters.Formalization.TeamFromInstance.Omega
public import MobilityMatters.Formalization.Framework.Complexity
public import MobilityMatters.Formalization.Framework.Omega

@[expose] public section

/-!
# The team from the instance: Admitted

Split from `Formalization/TeamFromInstance.lean` on 12 Nov 2026; `TeamFromInstance.lean`
imports every part.  A new shape goes into a new small file, never into the core.
-/

namespace MobilityMatters.Formalization

/-! ## The old optimality and class shapes, read on the admitted instances (item 30) -/

/-- **An old `Ω` is a new one when the bound tends to infinity with the size**: the old shape
grows the size of the witness, the new one the bound itself. -/
theorem NeedsOmega.toT {M : Model} {μ : M.Algo → M.World → ℕ} {f : M.World → ℕ}
    (hf : ∀ N, ∃ N', ∀ w, N' ≤ M.size w → N ≤ f w) (h : NeedsOmega M μ f) :
    NeedsOmegaT M μ f := by
  intro alg hsol
  obtain ⟨c, hc, hN⟩ := h alg (fun w hw => hsol w hw trivial)
  refine ⟨c, hc, fun N => ?_⟩
  obtain ⟨N', hN'⟩ := hf N
  obtain ⟨w, hw, hs, hb⟩ := hN N'
  exact ⟨w, hw, trivial, hN' w hs, hb⟩

/-- The same for the time. -/
theorem NeedsOmegaTime.toT {M : Model} {f : M.World → ℕ}
    (hf : ∀ N, ∃ N', ∀ w, N' ≤ M.size w → N ≤ f w) (h : NeedsOmegaTime M f) :
    NeedsOmegaTimeT M f := by
  intro alg hsol
  obtain ⟨c, hc, hN⟩ := h alg (fun w hw => hsol w hw trivial)
  refine ⟨c, hc, fun N => ?_⟩
  obtain ⟨N', hN'⟩ := hf N
  obtain ⟨w, hw, hs, hb⟩ := hN N'
  exact ⟨w, hw, trivial, hN' w hs, hb⟩

/-- **An old claim on a class is a new one**, under the hypotheses of `Claim.claimT_of_admitted`. -/
theorem ClaimOn.claimTOn_of_admitted {M : Model} {P : M.World → Prop} {a c b t : Bound M.World}
    (hfix : ∀ alg w, M.admits alg w → M.teamAt alg w = M.agents alg)
    (hcol : ∀ alg w, M.admits alg w → M.coloursAt alg w = M.colours alg)
    (h : ClaimOn M P a c b t) : ClaimTOn M P a c b t := by
  obtain ⟨alg, ha, hc, hb, ht, ⟨w₀, hw₀, hP₀⟩, hs⟩ := h
  obtain ⟨C, hC⟩ := Bound.holds_const_teamIn ha
  have key : ∀ w, (Covers M a C alg w ∧ P w) → M.coloursAt alg w = M.colours alg :=
    fun w hw => hcol alg w hw.1.1
  refine ⟨alg, C, ⟨w₀, ⟨hw₀, (hfix alg w₀ hw₀).symm ▸ hC w₀⟩, hP₀⟩, ?_, hb.holdsOn _,
    ht.timeHoldsOn (fun w hw => hw.1.1), fun w hw => hs w hw.1.1 hw.2⟩
  cases c with
  | atMost f => exact fun w hw => by beta_reduce; rw [key w hw]; exact hc w
  | atLeast f => exact fun w hw => by beta_reduce; rw [key w hw]; exact hc w
  | bigO f => obtain ⟨C', hC'⟩ := hc; exact ⟨C', fun w hw => by beta_reduce; rw [key w hw]; exact hC' w⟩
  | exact n => exact fun w hw => by beta_reduce; rw [key w hw]; exact hc w
  | finite => trivial
  | impossible => exact hc.elim

/-- **A bound in the size alone that grows with it**: `N ≤ g (size)` once the size is large. -/
theorem grows_of_size {M : Model} {f : M.World → ℕ} (g : ℕ → ℕ) (hfg : ∀ w, f w = g (M.size w))
    (hg : ∀ N, ∃ N', ∀ n, N' ≤ n → N ≤ g n) : ∀ N, ∃ N', ∀ w, N' ≤ M.size w → N ≤ f w := by
  intro N
  obtain ⟨N', hN'⟩ := hg N
  exact ⟨N', fun w hw => (hfg w).symm ▸ hN' _ hw⟩

end MobilityMatters.Formalization
