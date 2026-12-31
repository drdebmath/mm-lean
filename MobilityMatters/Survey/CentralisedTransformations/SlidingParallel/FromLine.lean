module

public import MobilityMatters.Survey.CentralisedTransformations.LadderLower
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Reverse
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Iso
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.Placement
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.ToLineRev

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: a line into every connected shape in O(n) parallel steps

Hub task #150 split (part B).  [Michail2019Transformation] Theorem 19 (p. 32): any connected
shape of `n` modules is transformed into any other of the same order by rotations and slidings,
connectivity preserved, in `O(n)` parallel time.  The steps are the engine's valid parallel steps
(`Assemble.Matter.Centralised.Parallel.ValidParallelStep`: allowed moves read in the shape before
the step, distinct movers and empty destinations, pairwise disjoint swept areas (§2 fn. 1 p. 6),
connected shape after the step (§5.1 p. 32)); the line is `LadderLower.line`, reached **placed**
(`Placed`: a quarter turn and a translation), as the model's goal reads it.

## The argument (hub task #1719)

The run is built from a shape-to-line run whose every move is undoable in the shape after its step
(`toLine_reversible`, #1737: pivots and sliding lines stay in place during the step).  Such a run
reverses step by step into valid parallel steps (`validParallelStep_reverse`, #1734: the reversed
swept areas lie inside the forward ones, so they stay disjoint), from the placed line it reached to
`F` itself.  That line and the given `L` are placements of each other (`placed_transport`, #1736),
and a placement maps valid parallel steps to valid parallel steps (`validParallelStep_iso`, #1735)
and `F` to a placed `F` (`placed_image`, #1736).  The constant is the one of `toLine_reversible`,
the number of steps unchanged.

The theorem states the line-to-shape half of Theorem 19; the proof is **not** the paper's.  The
shape-to-line run behind `toLine_reversible` compacts the shape into a skyline by our own schedule
(`compact_skyline`, #1765: modules move as holes inside a thick body, an idea from Akitaya et al.,
*Sliding Squares in Parallel*, arXiv 2412.05523v2), not by the pipelined perimeter walk of
Theorem 19; the skyline is then drained into a line by the pipelining of Proposition 14 (p. 32),
generalised from the ladder to skylines (`skyline_drain`, #1764).

## Table

| Source | Lean name | Status |
|---|---|---|
| [Michail2019Transformation] Thm 19 p. 32, "and inversely" (line to shape, `O(n)` valid parallel steps); own schedule, not the paper's perimeter walk | `fromLine` | PROVED |
| Thm 19 p. 32 (shape to line), with undoable moves added | `toLine_reversible` (ToLineRev.lean) | PROVED |
| reversal of a valid parallel step (not in the paper) | `validParallelStep_reverse` (Reverse.lean) | PROVED |
| placements (§2 p. 7) | `validParallelStep_iso` (Iso.lean), `placed_transport`, `placed_image` (Placement.lean) | PROVED |

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel

open MobilityMatters.Assemble.Matter.Centralised.Parallel

/-- **[Michail2019Transformation] Theorem 19 (p. 32), line to shape ("and inversely")**: a line of
`n` modules placed anywhere (`L`) becomes the connected finite shape `F` of `n` modules, placed
anywhere, within `K n + K` valid parallel steps of rotations and slidings, for one constant `K`. -/
theorem fromLine : ∃ K : ℕ, ∀ F : Set Cell, ConnectedShape F → F.Finite → ∀ L : Set Cell,
    Placed (LadderLower.line F.ncard) L →
    ∃ (c : ℕ → Set Cell) (P : ℕ → Finset Cell) (f : ℕ → Cell → Cell) (T : ℕ),
      c 0 = L ∧ Placed F (c T) ∧ T ≤ K * F.ncard + K ∧
      ∀ t < T, ValidParallelStep Problems.RotationOrSlidingMove (c t) (c (t + 1)) (P t) (f t) := by
  obtain ⟨K, hK⟩ := toLine_reversible
  refine ⟨K, fun F hF hFin L hL => ?_⟩
  obtain ⟨c, P, f, T, h0, hT, hTle, hstep⟩ := hK F hF hFin
  obtain ⟨k, -, v, hLv⟩ := placed_transport hL hT
  have hconn : ∀ s ≤ T, ConnectedShape (c s) := by
    intro s hs
    cases s with
    | zero => rw [h0]; exact hF
    | succ s => exact (hstep s (by omega)).1.2.2
  have htr : ∀ t, t < T → ∃ (P' : Finset Cell) (f' : Cell → Cell),
      ValidParallelStep Problems.RotationOrSlidingMove
        ((fun x => rotQ k x + v) '' c (T - t)) ((fun x => rotQ k x + v) '' c (T - (t + 1)))
        P' f' := by
    intro t ht
    have hs := hstep (T - (t + 1)) (by omega)
    obtain ⟨P', f', h'⟩ := validParallelStep_reverse hs.1 hs.2 (hconn _ (by omega))
    rw [show T - (t + 1) + 1 = T - t by omega] at h'
    exact validParallelStep_iso k v h'
  choose! P' f' hPf using htr
  refine ⟨fun t => (fun x => rotQ k x + v) '' c (T - t), P', f', T, ?_, ?_, hTle, ?_⟩
  · simp only [Nat.sub_zero]; exact hLv.symm
  · simp only [Nat.sub_self, h0]; exact placed_image (Placed_refl F) k v
  · intro t ht; exact hPf t ht

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel
