module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverDefs

@[expose] public section

/-!
# Uniform circle formation in ASYNC: helpers shared by the n = 6 cover files

Shared proofs of three helpers that `AsyncPreRegularCoverSixCoverCore` (`scc_*`) and
`AsyncPreRegularCoverSixLaggardRun` (`slr_*`) both used; those names remain as thin applications.

| Source | Lean name | Status |
| --- | --- | --- |
| (helper) a cautious job is not selected on a Pre-regular set | `dsn_not_pre` | PROVED |
| (helper) the point of a ray at a given level | `dsn_level` | PROVED |
| (helper) still points along a cautious prefix | `dsn_still` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- A cautious job is not selected on a Pre-regular set. -/
theorem dsn_not_pre {S M : Finset P} {dir : Bool}
    (h : cautiousJob stdWalker stdFinish S = some (dir, M)) : ¬ IsPreRegular S := by
  intro hp
  unfold cautiousJob at h
  by_cases hr : IsRegular S
  · simp [hr] at h
  · simp [hr, hp] at h

/-- A point `q` of the ray through `p` at distance `L` from `c` is `c + (L / dist p c) • (p - c)`. -/
theorem dsn_level {c p q : P} {κ L : ℝ} (hκ : 0 < κ) (hq : q - c = κ • (p - c))
    (hL : dist q c = L) : q = c + (L / dist p c) • (p - c) := by
  by_cases hp : p = c
  · subst hp
    rw [sub_self, smul_zero] at hq ⊢
    rw [add_zero]
    exact sub_eq_zero.1 hq
  · have hd : 0 < dist p c := dist_pos.2 hp
    have hLk : L = κ * dist p c := by
      rw [← hL, dist_eq_norm, hq, norm_smul, Real.norm_of_nonneg hκ.le, dist_eq_norm]
    rw [hLk, mul_div_cancel_right₀ _ hd.ne', ← hq]
    abel

/-- Along a cautious prefix the still points do not change. -/
theorem dsn_still {n : ℕ} {tg : View .none → P} {r : PlaneEventRun axes_async (localAlgo n tg)}
    {start t : ℕ} {movers : Finset (Fin n)} (hinj0 : Function.Injective (r.posAt start))
    (hinjt : Function.Injective (r.posAt t))
    (hstill : ∀ i ∉ movers, r.posAt t i = r.posAt start i) :
    cfgAt r t \ movers.image (r.posAt t) = cfgAt r start \ movers.image (r.posAt start) := by
  ext z
  simp only [cfgAt, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨k, rfl⟩, hn⟩
    have hk : k ∉ movers := fun hk => hn ⟨k, hk, rfl⟩
    refine ⟨⟨k, (hstill k hk).symm⟩, ?_⟩
    rintro ⟨m, hm, hmk⟩
    rw [hstill k hk] at hmk
    exact hk (hinj0 hmk ▸ hm)
  · rintro ⟨⟨k, rfl⟩, hn⟩
    have hk : k ∉ movers := fun hk => hn ⟨k, hk, rfl⟩
    refine ⟨⟨k, hstill k hk⟩, ?_⟩
    rintro ⟨m, hm, hmk⟩
    rw [← hstill k hk] at hmk
    exact hk (hinjt hmk ▸ hm)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
