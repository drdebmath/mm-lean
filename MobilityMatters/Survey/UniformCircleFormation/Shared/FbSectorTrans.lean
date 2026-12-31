module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.FbInterval
public import MobilityMatters.Survey.UniformCircleFormation.Shared.FinishSamesectorIff

@[expose] public section

/-!
# Shared: `SameSector` is transitive through a common point

| Source | Lean name | Status |
| --- | --- | --- |
| helper (Flocchini2017Uniform, Lemma 5.3.10 sector transport, pp. 65–66) | `ucf_fb_sector_trans` | PROVED |

Replaces the identical proofs `fb_sector_trans` (AsyncCircleFinishTransport),
`fg_fb_sector_trans` (AsyncCirclePhaseFinishGeom) and `mht_trans`
(AsyncManyLinkLockedBiPairHalfTurn), which are now thin applications of `ucf_fb_sector_trans`.
All three statements are the same elaborated term over `SameSector`, `cw` and `P` of
`MobilityMatters.Plane`, so no local definition needs abstracting.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- `SameSector c E` is transitive through a common point `x`: given `e ∈ E`, if `x` shares a sector with `y` and with `z`, then `y` and `z` share a sector. -/
theorem ucf_fb_sector_trans {c e : P} {E : Finset P} (he : e ∈ E) {x y z : P}
    (hxy : SameSector c E x y) (hxz : SameSector c E x z) : SameSector c E y z := by
  rw [fsi_sameSector_iff he] at hxy hxz ⊢
  intro w hw hwI
  rcases ucf_fb_interval (a := cw c e x) hwI with h | h
  · exact hxy w hw h
  · exact hxz w hw h

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
