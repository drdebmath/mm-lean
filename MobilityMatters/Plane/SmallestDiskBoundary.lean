module

public import MobilityMatters.Plane.SmallestDisk

@[expose] public section

/-!
# The smallest enclosing disk depends only on the points on its circle

If `S` has the smallest enclosing disk `(c, ρ)`, and a finite set `T` lies in that disk and contains
every point of `S` on its circle, then `(c, ρ)` is also the smallest enclosing disk of `T`.

The fact is stated here once for the generic `IsSED` (hub task #6903).  Two copies typed to the
uniform-circle-formation runs exist: `ucf_sed_sub`
(`Survey/UniformCircleFormation/Shared/FrSedSub.lean`) and `ucf_sed_super`
(`Survey/UniformCircleFormation/Shared/FrSedSuper.lean`); a later cleanup can point them here.

| source | Lean name | status |
|---|---|---|
| folklore, used in [Flocchini2017Uniform] §4.1 (p. 19) | `isSED_of_boundary` | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- **The smallest enclosing disk is decided by the points on its circle.**  If a smaller disk about
`c'` enclosed `T`, moving `c` slightly towards `c'` would bring the circle points of `S` strictly
inside radius `ρ` and keep the other points of `S` strictly inside, against minimality for `S`. -/
theorem isSED_of_boundary {S T : Finset P} {c : P} {ρ : ℝ} (h : IsSED S c ρ)
    (hsub : ∀ x ∈ S, dist x c = ρ → x ∈ T) (hT : ∀ x ∈ T, dist x c ≤ ρ) : IsSED T c ρ := by
  refine ⟨hT, fun c' ρ' h' => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have ev : ∀ x ∈ S, ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      dist x (AffineMap.lineMap c c' ε) < ρ := by
    intro x hx
    rcases (h.1 x hx).lt_or_eq with hlt' | heq
    · have hc : Continuous fun ε : ℝ => dist x (AffineMap.lineMap c c' ε) :=
        continuous_const.dist (AffineMap.lineMap_continuous)
      have h0 : dist x (AffineMap.lineMap c c' (0 : ℝ)) < ρ := by simpa using hlt'
      exact (hc.continuousAt.eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
    · have hx' := h' x (hsub x hx heq)
      have h1 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε < 1 :=
        (gt_mem_nhds (zero_lt_one)).filter_mono nhdsWithin_le_nhds
      filter_upwards [h1, self_mem_nhdsWithin] with ε hε1 hε0
      have hε0 : 0 < ε := hε0
      have e : x - AffineMap.lineMap c c' ε = (1 - ε) • (x - c) + ε • (x - c') := by
        rw [AffineMap.lineMap_apply_module]; module
      rw [dist_eq_norm, e]
      calc ‖(1 - ε) • (x - c) + ε • (x - c')‖
          ≤ ‖(1 - ε) • (x - c)‖ + ‖ε • (x - c')‖ := norm_add_le _ _
        _ = (1 - ε) * dist x c + ε * dist x c' := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg hε0.le, dist_eq_norm, dist_eq_norm]
        _ < ρ := by rw [heq]; nlinarith
  obtain ⟨ε, hε⟩ := ((Filter.eventually_all_finset S).2 ev).exists
  have hne := isSED_nonempty h
  have hsup := h.2 (AffineMap.lineMap c c' ε)
    (S.sup' hne fun x => dist x (AffineMap.lineMap c c' ε))
    (fun x hx => Finset.le_sup' (fun x => dist x (AffineMap.lineMap c c' ε)) hx)
  have : S.sup' hne (fun x => dist x (AffineMap.lineMap c c' ε)) < ρ :=
    (Finset.sup'_lt_iff hne).2 hε
  linarith

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
