module

public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Survey.Dispersion.Models.Common

@[expose] public section

/-!
# Well-formedness of the canonical grid instances (shared)

| Source | Declaration | Status |
| --- | --- | --- |
| Local grid instance witnesses of `CrashGridLabelSymmetry` and `GridTimeLower` | `instanceOk_of_grid` | PROVED (abstract over the instance data) |

`CrashGridLabelSymmetry.gridInst_ok'` and `GridFaultTimeLower.gridInst_ok'` had the same proof over two
structurally identical local definitions of `gridInst`.  This lemma states the proof once, for any
instance with team `k`, anonymous nodes, identity labels, no label slack, `goodCount = k`, `k ≤ n`, a connected
footprint and the grid topology of the axes.  No new survey claim.
-/

namespace MobilityMatters.Survey.Dispersion.Shared

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models

/-- A grid-shaped instance with team `k`, labels `0, …, k-1`, all agents good and a connected
footprint satisfying the grid topology of the axes is well formed. -/
theorem instanceOk_of_grid (axes : GraphAgentAxes) (w : GraphAgentInstance) (k : ℕ)
    (hk : 1 ≤ k) (hks : k ≤ w.n) (hteamEq : w.team = k)
    (hlab : ∀ i : Fin w.team, w.labels i = i.val) (hlb : w.labelBound = 0)
    (hgood : w.goodCount = k) (hnv : w.labelsVisible = false) (hconn : w.H.Connected)
    (htop : (topologyOfAxes axes.topology familyGoal.family axes.orientation).ok w)
    (hc : axes.count = .kLeN) (hi : axes.ids = .unique)
    (hin : axes.initial = .arbitrary) (hteam : axes.team = .any)
    (hnode : axes.nodeIds = .anonymous) :
    (partsOf axes familyGoal).instanceOk axes w := by
  dsimp only [Parts.instanceOk, partsOf]
  refine ⟨?_, ?_, ?_, ?_, ?_, htop, ?_, ?_, ?_, graphSizeOf_ok_all axes.graphSize _,
    by rw [hnode]; exact hnv, LabelSpaceOk.of_zero _ _ hlb⟩
  · rw [hc]; rw [hteamEq]; exact ⟨hk, hks⟩
  · rw [hi]
    intro a b hab
    rw [hlab, hlab] at hab
    exact Fin.val_injective hab
  · intro i; rw [hlab, hlb]; exact i.isLt
  · refine ⟨by omega, by omega, fun _ => by omega⟩
  · rw [hin]; trivial
  · intro _; exact hconn
  · intro _ u v huv; exact huv.symm
  · rw [hteam]; rw [hteamEq]; exact hk

end MobilityMatters.Survey.Dispersion.Shared
