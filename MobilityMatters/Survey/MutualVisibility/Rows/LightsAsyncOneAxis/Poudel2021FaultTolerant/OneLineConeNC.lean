module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyNC

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant], f = 0)

| source | Lean name | status |
|---|---|---|
| Algorithm 4, all-pairs cone with a robot on the line | `no_between_after_outward` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.OneLineConeNC

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyNC MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.GeometryNC

/-- The planar core: a point strictly above the line `A`-`b` is not between `A` and a point `B`
right of and below `b` (reflected coordinates relative to `p`). -/
theorem onc_core (U V D W δ s XB YB : ℝ) (hU : 0 < U) (hV : 0 < V) (hD : 0 < D) (hW : 0 ≤ W)
    (hδ : 0 ≤ δ) (hsh : 8 * δ * (U + V + D) ≤ D * U) (hs : 0 < s)
    (hXB : U ≤ XB) (hYB : YB ≤ 0)
    (hqX : -W = (1 - s) * (-V) + s * XB) (hqY : -δ = (1 - s) * (-D) + s * YB) : False := by
  have e1 : V - W = s * (XB + V) := by linear_combination hqX
  have e2 : D - δ = s * (YB + D) := by linear_combination hqY
  have h1 : (U + V) * (D - δ) - D * (V - W) = s * ((U + V) * YB + D * (U - XB)) := by
    rw [e1, e2]; ring
  have h2 : (U + V) * YB + D * (U - XB) ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) hYB)
      (mul_nonpos_of_nonneg_of_nonpos hD.le (by linarith))
  have h3 := mul_nonpos_of_nonneg_of_nonpos hs.le h2
  have h4 : 0 < (U + V) * (D - δ) - D * (V - W) := by
    nlinarith [mul_nonneg hδ hD.le, mul_pos hD hU, mul_nonneg hD.le hW]
  linarith

/-- An outward-moving third robot does not make the middle mover block a settled robot. -/
theorem no_between_after_outward {p A b q B : P} {O : Finset (P × Fin 3)}
    (σ ρ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hρ : ρ = 1 ∨ ρ = -1)
    (hA : ∃ x ∈ O, x.1 ≠ p ∧ ∃ α : ℝ, 1 ≤ α ∧ A = p + α • (x.1 - p))
    (hb : ∃ y ∈ O, y.1 ≠ p ∧ ∃ β : ℝ, 1 ≤ β ∧ b = p + β • (y.1 - p))
    (hb1 : b 1 = p 1) (hA1 : A 1 < p 1)
    (hb0 : ρ * p 0 < ρ * b 0) (hA0 : ρ * A 0 < ρ * p 0)
    (hq : q ∈ segment ℝ p (destNCσ σ p O)) (hq0 : ρ * q 0 ≤ ρ * p 0)
    (hB0 : ρ * b 0 ≤ ρ * B 0) (hB1 : B 1 ≤ b 1) :
    q ∉ openSegment ℝ A B := by
  obtain ⟨x, hxO, hxp, α, hα, hAeq⟩ := hA
  obtain ⟨y, hyO, hyp, β, hβ, hbeq⟩ := hb
  have hAc : ∀ i, A i = p i + α * (x.1 i - p i) := fun i => by rw [hAeq]; simp
  have hbc : ∀ i, b i = p i + β * (y.1 i - p i) := fun i => by rw [hbeq]; simp
  have hρabs : |ρ| = 1 := by rcases hρ with h | h <;> subst h <;> norm_num
  obtain ⟨a, t, ha, ht, hat, hqe⟩ := hq
  have hε := epsNC_pos p O
  have hq1 : q 1 = a * p 1 + t * (p 1 - epsNC p O / 2) := by
    rw [← hqe, ← nc_dest1 σ p O]; simp
  have hδe : p 1 - q 1 = t * epsNC p O / 2 := by
    rw [hq1]; have : a = 1 - t := by linarith
    rw [this]; ring
  have hδ0 : 0 ≤ p 1 - q 1 := by rw [hδe]; positivity
  have h8 : 8 * (p 1 - q 1) ≤ shadowA p O := by
    have := nc_eps_le_sh p O
    have : t * epsNC p O ≤ epsNC p O := by nlinarith
    rw [hδe]; linarith
  -- coordinates of the witnesses
  obtain ⟨U, hUd⟩ : ∃ r : ℝ, r = ρ * b 0 - ρ * p 0 := ⟨_, rfl⟩
  obtain ⟨V, hVd⟩ : ∃ r : ℝ, r = ρ * p 0 - ρ * A 0 := ⟨_, rfl⟩
  obtain ⟨D, hDd⟩ : ∃ r : ℝ, r = p 1 - A 1 := ⟨_, rfl⟩
  have hU : 0 < U := by rw [hUd]; linarith
  have hV : 0 < V := by rw [hVd]; linarith
  have hD : 0 < D := by rw [hDd]; linarith
  have hc1 : y.1 1 - p 1 = 0 := by
    have : β * (y.1 1 - p 1) = 0 := by linarith [hbc 1]
    exact (mul_eq_zero.mp this).resolve_left (by linarith)
  -- `a0`
  have hVx : V = α * (-(ρ * (x.1 0 - p 0))) := by rw [hVd, hAc 0]; ring
  have hxa0 : ρ * (x.1 0 - p 0) < 0 := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ α) h]
  have ha0 : |x.1 0 - p 0| = -(ρ * (x.1 0 - p 0)) := by
    rw [← abs_of_neg hxa0, abs_mul, hρabs, one_mul]
  -- `a1`
  have hDx : D = α * (-(x.1 1 - p 1)) := by rw [hDd, hAc 1]; ring
  have hxa1 : x.1 1 - p 1 < 0 := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ α) h]
  have ha1 : |x.1 1 - p 1| = -(x.1 1 - p 1) := abs_of_neg hxa1
  -- `c0`
  have hUy : U = β * (ρ * (y.1 0 - p 0)) := by rw [hUd, hbc 0]; ring
  have hyc0 : 0 < ρ * (y.1 0 - p 0) := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ β) (neg_nonneg.mpr h)]
  have hc0 : |y.1 0 - p 0| = ρ * (y.1 0 - p 0) := by
    rw [← abs_of_pos hyc0, abs_mul, hρabs, one_mul]
  -- the shadow bound at the pair `(x, y)`
  have hcr : crossAt p x.1 y.1 = -((x.1 1 - p 1) * (y.1 0 - p 0)) := by
    unfold crossAt; rw [hc1]; ring
  have hcrabs : |crossAt p x.1 y.1| = |x.1 1 - p 1| * |y.1 0 - p 0| := by
    rw [hcr, abs_neg, abs_mul]
  have hcr0 : crossAt p x.1 y.1 ≠ 0 := by
    intro h0
    have : |crossAt p x.1 y.1| = 0 := by rw [h0, abs_zero]
    rw [hcrabs, ha1, hc0] at this
    linarith [mul_pos (neg_pos.mpr hxa1) hyc0]
  have hmemP : (x, y) ∈ allPairs p O := by
    simp only [allPairs, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hxO, hyO⟩, hcr0⟩
  have hsA : shadowA p O ≤ |crossAt p x.1 y.1| / (l1At p x.1 + l1At p y.1) := by
    unfold shadowA
    split_ifs with hne
    · refine Finset.inf'_le_of_le _ hmemP ?_
      exact le_rfl
    · exact absurd ⟨_, hmemP⟩ hne
  have hl1y : l1At p y.1 = |y.1 0 - p 0| := by unfold l1At; rw [hc1, abs_zero, add_zero]
  have hl1x : l1At p x.1 = |x.1 0 - p 0| + |x.1 1 - p 1| := rfl
  rw [hcrabs, hl1x, hl1y] at hsA
  obtain ⟨g0, hg0⟩ : ∃ r : ℝ, r = |x.1 0 - p 0| := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ r : ℝ, r = |x.1 1 - p 1| := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ r : ℝ, r = |y.1 0 - p 0| := ⟨_, rfl⟩
  rw [← hg0, ← hg1, ← hg2] at hsA
  have hVg : V = α * g0 := by rw [hg0, ha0, hVx]
  have hDg : D = α * g1 := by rw [hg1, ha1, hDx]
  have hUg : U = β * g2 := by rw [hg2, hc0, hUy]
  have hg0p : 0 ≤ g0 := by rw [hg0]; exact abs_nonneg _
  have hg1p : 0 ≤ g1 := by rw [hg1]; exact abs_nonneg _
  have hg2p : 0 < g2 := by rw [hg2, hc0]; exact hyc0
  have hr : g1 * g2 / (g0 + g1 + g2) * (U + V + D) ≤ D * U := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have key : 0 ≤ g1 * g2 * (α * (β - 1) * (g0 + g1) + β * (α - 1) * g2) := by
      apply mul_nonneg (mul_nonneg hg1p hg2p.le)
      apply add_nonneg
      · exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      · exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) hg2p.le
    have iden : D * U * (g0 + g1 + g2) - g1 * g2 * (U + V + D)
        = g1 * g2 * (α * (β - 1) * (g0 + g1) + β * (α - 1) * g2) := by
      rw [hUg, hVg, hDg]; ring
    linarith
  have hUVD : 0 < U + V + D := by linarith
  have hsh : 8 * (p 1 - q 1) * (U + V + D) ≤ D * U :=
    calc 8 * (p 1 - q 1) * (U + V + D) ≤ shadowA p O * (U + V + D) :=
          mul_le_mul_of_nonneg_right h8 hUVD.le
      _ ≤ g1 * g2 / (g0 + g1 + g2) * (U + V + D) := mul_le_mul_of_nonneg_right hsA hUVD.le
      _ ≤ D * U := hr
  -- the open segment
  intro hmem
  obtain ⟨s, hs0, hs1, hco⟩ := openSegment_coord hmem
  exact onc_core U V D (ρ * p 0 - ρ * q 0) (p 1 - q 1) s (ρ * B 0 - ρ * p 0) (B 1 - p 1)
    hU hV hD (by linarith) hδ0 hsh hs0 (by rw [hUd]; linarith) (by linarith)
    (by rw [hVd]; linear_combination ρ * hco 0) (by rw [hDd]; linear_combination hco 1)

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.OneLineConeNC
