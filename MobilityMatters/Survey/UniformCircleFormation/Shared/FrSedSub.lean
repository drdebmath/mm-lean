module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrMove
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrDistSq

@[expose] public section

/-!
# Uniform circle formation: a smallest enclosing disk is determined by the points on its circle

Shared helper for the ASYNC files (`fr_sed_sub`, `ft_sed_sub`, `chg_sed_sub`, `iif_sed_sub`,
`rif_sed_sub`, `au_sed_sub`, `na_sed_sub` are thin applications of it).

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini2017Uniform §4.1 p. 19 (SED), engine support | `ucf_sed_sub` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- A smallest enclosing disk is already the smallest enclosing disk of the points on its circle. -/
theorem ucf_sed_sub {S E : Finset P} {c : P} {r : ℝ} (h : IsSED S c r) (hE : E ⊆ S)
    (hEall : ∀ x ∈ S, dist x c = r → x ∈ E) : IsSED E c r := by
  refine ⟨fun x hx => h.1 x (hE hx), fun c' ρ' hcov => ?_⟩
  by_contra hlt
  push Not at hlt
  apply ucf_move h (d := c' - c)
  intro e he her
  have h1 := hcov e (hEall e he her)
  have hsq := ucf_dist_sq_add_smul e c (c' - c) 1
  rw [one_smul, add_sub_cancel, her] at hsq
  have h2 : dist e c' ^ 2 < r ^ 2 := by
    have := dist_nonneg (x := e) (y := c')
    nlinarith
  have := ucf_dot_self_nonneg (c' - c)
  nlinarith

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
