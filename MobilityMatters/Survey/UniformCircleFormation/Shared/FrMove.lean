module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FrDistSq

@[expose] public section

/-!
# Shared helper: the centre of a smallest enclosing disk cannot move towards all its circle points

A support lemma used by the smallest-enclosing-disk arguments of `Survey/UniformCircleFormation`
(§4.1, p. 19 of [Flocchini2017Uniform]). It replaces the identical copies `fr_move`, `ft_move`,
`chg_move`, `iif_move`, `rif_move`, `au_move` and `na_move`. No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 p. 19, engine support | `ucf_dot_self_nonneg`, `ucf_move` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- A vector has nonnegative dot product with itself. -/
theorem ucf_dot_self_nonneg (d : P) : 0 ≤ dot d d := by
  unfold dot; nlinarith [mul_self_nonneg (d.ofLp 0), mul_self_nonneg (d.ofLp 1)]

/-- Moving the centre of a smallest enclosing disk towards every point on its circle is
impossible. -/
theorem ucf_move {S : Finset P} {c d : P} {r : ℝ} (h : IsSED S c r)
    (hd : ∀ e ∈ S, dist e c = r → 0 < dot d (e - c)) : False := by
  classical
  have hS : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    have := h.2 c (r - 1) (by simp)
    linarith
  have hev : ∀ x ∈ S, ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), dist x (c + t • d) < r := by
    intro x hx
    rcases lt_or_eq_of_le (h.1 x hx) with hlt | heq
    · have hc : Continuous fun t : ℝ => dist x (c + t • d) := by fun_prop
      have h0 : (fun t : ℝ => dist x (c + t • d)) 0 < r := by simpa using hlt
      exact nhdsWithin_le_nhds (hc.continuousAt.eventually_lt continuousAt_const h0)
    · have hδ := hd x hx heq
      have hpos : 0 < 2 * dot d (x - c) / (dot d d + 1) := by
        have := ucf_dot_self_nonneg d
        positivity
      filter_upwards [Ioo_mem_nhdsGT hpos] with t ht
      obtain ⟨ht0, ht1⟩ := ht
      have hdd := ucf_dot_self_nonneg d
      have h1 : t * (dot d d + 1) < 2 * dot d (x - c) := by
        rwa [lt_div_iff₀ (by linarith)] at ht1
      have hsq := ucf_dist_sq_add_smul x c d t
      rw [heq] at hsq
      have h2 : dist x (c + t • d) ^ 2 < r ^ 2 := by
        rw [hsq]; nlinarith
      have hr : 0 ≤ r := heq ▸ dist_nonneg
      exact lt_of_pow_lt_pow_left₀ 2 hr h2
  have hall := (Filter.eventually_all_finset S).2 hev
  obtain ⟨t, ht, -⟩ := (hall.and self_mem_nhdsWithin).exists
  have hlt : S.sup' hS (fun x => dist x (c + t • d)) < r := (Finset.sup'_lt_iff hS).2 ht
  have := h.2 (c + t • d) (S.sup' hS fun x => dist x (c + t • d))
    (fun x hx => Finset.le_sup' (fun x => dist x (c + t • d)) hx)
  linarith

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
