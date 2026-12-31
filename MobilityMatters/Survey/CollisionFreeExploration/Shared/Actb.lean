module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.Shared.Helpers13

@[expose] public section

/-!
# The action of a signalling round of an agent without a safe port

One copy of `actB` for the radius-2 algorithm `r2Algo`, shared by `TwoRadius2CycleACommon`,
`TwoRadius2DepartCycleA` and `TwoRadius2DepartCycleB` (variant `two_radius_2`). Each keeps its old
`actB` as a thin application of `Actb.actB`.

| Source | Lean name | Status |
|---|---|---|
| `r2Algo` (`TwoRadius2Algo`): `signalAct` of an agent with no safe port, not away | `Actb.actB` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.Actb

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run

/-- The action of a signalling round of an agent without a safe port, not away: it stays, or moves through a port `p` fixed by the signal `kind` and the observation. -/
theorem actB (m3 : Mem) (vw : View) (hsx : m3.sx = none) (haw : m3.away = false) :
    ((signalAct m3 vw).2 = .stay ∧
      (signalAct m3 vw).1 = { m3 with cnt := m3.cnt + 1, last := otherAt vw }) ∨
    ∃ p, (signalAct m3 vw).2 = .move p ∧
      (signalAct m3 vw).1 = { m3 with cnt := m3.cnt + 1, last := otherAt vw, away := true } ∧
      (m3.kind = .free p ∨ (m3.kind = .intoBase p ∧ otherAt vw = m3.ox ∧ m3.last = some m3.wv) ∨
        (m3.kind = .intoX p ∧ otherAt vw = some m3.wv ∧ m3.last = m3.ox)) := by
  unfold signalAct
  cases hk : m3.kind <;> simp only [hsx, haw, hk] <;> (try split_ifs) <;> simp_all

end MobilityMatters.Survey.CollisionFreeExploration.Actb
