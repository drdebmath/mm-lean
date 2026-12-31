module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Schedule
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Runs
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Drain
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Compact

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: shape to placed line in O(n) good steps

Hub task #1737 split (geometric core). Every connected finite shape of `n` modules reaches a
placed line of `n` cells within `K n + K` good steps (`GoodStep`, Schedule.lean: pivots and
sliding lines do not move in the step that uses them, swept areas disjoint, static modules
connected).

For the first half (`compact_skyline`, #1765), we use our own schedule (based on moving modules as
holes inside a thick body, Akitaya et al., *Sliding Squares in Parallel*, arXiv 2412.05523v2),
**not** the pipelined perimeter walk of [Michail2019Transformation] Theorem 19 (p. 32).

| Source | Lean name | Status |
|---|---|---|
| own schedule (first half, idea of holes from Akitaya et al. arXiv 2412.05523v2, not [Michail2019Transformation] Thm 19 p. 32) + [Michail2019Transformation] Prop 14 p. 32 (second half, skyline drain), shape to placed line in `O(n)` good steps | `pipeline_schedule` | PROVED |

## The argument (hub task #1752)

Two good runs (`GoodRun`, Runs.lean) composed by `goodRun_append` (#1763): the connected shape
`F` is first compacted into a skyline `G` (`compact_skyline`, #1765: our own schedule, not the
pipelined perimeter walk of Theorem 19), then the skyline is drained into a placed line
(`skyline_drain`, #1764: the pipelining of Proposition 14, generalised from the ladder to
skylines). The skyline has `|F|` modules because the modules sit in distinct cells at the end of the
first run (`shapeAt_ncard_of_distinct`). Constant: `K = K₁ + K₂`.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel

open MobilityMatters.Assemble.Matter.Centralised.Parallel

/-- `n` modules in distinct cells occupy `n` cells. -/
theorem shapeAt_ncard_of_distinct {n : ℕ} {x : ℕ → ℕ → Cell} {t : ℕ}
    (hd : ∀ i < n, ∀ j < n, x i t = x j t → i = j) : (shapeAt n x t).ncard = n := by
  unfold shapeAt
  rw [Set.InjOn.ncard_image (s := Set.Iio n) (fun i hi j hj h => hd i hi j hj h),
    ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]

/-- **Shape to placed line in `O(n)` good steps** (first half by `compact_skyline`, our own
schedule; second half by `skyline_drain`, [Michail2019Transformation] Prop 14 p. 32): the `n`
modules of a connected finite shape `F` reach a placed line of `n` cells within `K n + K` good
steps. -/
theorem pipeline_schedule : ∃ K : ℕ, ∀ F : Set Cell, ConnectedShape F → F.Finite →
    ∃ (x : ℕ → ℕ → Cell) (T : ℕ), shapeAt F.ncard x 0 = F ∧
      Placed (LadderLower.line F.ncard) (shapeAt F.ncard x T) ∧ T ≤ K * F.ncard + K ∧
      ∀ t < T, GoodStep F.ncard x t := by
  obtain ⟨K₁, hK₁⟩ := compact_skyline
  obtain ⟨K₂, hK₂⟩ := skyline_drain
  refine ⟨K₁ + K₂, fun F hF hfin => ?_⟩
  obtain ⟨x₁, T₁, G, hr₁, hG, hT₁⟩ := hK₁ F hF hfin
  have hn : G.ncard = F.ncard := by
    rw [← hr₁.2.1]
    exact shapeAt_ncard_of_distinct (hr₁.2.2.1 T₁ le_rfl)
  obtain ⟨x₂, T₂, H, hr₂, hH, hT₂⟩ := hK₂ G hG
  rw [hn] at hr₂ hH hT₂
  obtain ⟨x, h0, hT, -, hstep⟩ := goodRun_append hr₁ hr₂
  refine ⟨x, T₁ + T₂, h0, hT ▸ hH, ?_, hstep⟩
  nlinarith

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel
