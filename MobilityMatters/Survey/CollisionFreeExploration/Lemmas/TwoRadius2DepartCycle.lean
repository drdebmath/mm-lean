module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Frozen
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2BothCommon
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2CycleACommon

@[expose] public section

/-!
# Shared helpers of the radius-2 handshake cycle cases `A` and `B` (hub task 6433)

The files `TwoRadius2DepartCycleA` (only `A` has a safe node, hub task 568) and
`TwoRadius2DepartCycleB` (only `B` has a safe node, hub task 569) import this file and keep only
`settles_cycleA` and `settles_cycleB`. Most helpers are stated elsewhere and only re-exported here.

| source | Lean name | status |
|---|---|---|
| signalling round of the agent without a safe node, [Papin2026Deterministic] Def. 4.1 | `sigB`, `bstep` | PROVED here, from the stronger `TwoRadius2CycleACommon` versions |
| excursion, observation and small transition facts | `CycInv`, `cyc_core`, `cyc_step`, `cyc_settle_core`, `cyc_settle`, `frozen_step`, `obs_run`, `end_obs`, `count5`, `tr_stop`, `stopped_mode`, `active_of_mode`, `active_succ`, `entry_succ`, `viewOf_entry`, `sig_settle`, `occ_eq` | re-exported from `TwoRadius2BothCommon` |
| signal and settling of the agent without a safe node | `obs_extra`, `portTo_spec`, `KindSpec`, `actB`, `KOK`, `BI`, `settleB`, `PreB`, `BMoved`, `bEnd` | re-exported from `TwoRadius2CycleACommon` |

`sigB` and `bstep` are kept in both files because their statements differ. In
`TwoRadius2CycleACommon`, `sigB` has two more conjuncts (a chosen signal is kept, and a signal is
chosen once the excursion node is recorded), and the waiting case of `bstep` also gives `WaitRound`.
The row files destructure the shorter statements, so the versions here drop those parts.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2DepartCycle

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2SafeSet

export MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2BothCommon (sig_settle tr_stop stopped_mode active_of_mode active_succ entry_succ viewOf_entry CycInv cyc_core cyc_settle_core obs_run end_obs occ_eq cyc_step frozen_step cyc_settle count5)
export MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2CycleACommon (obs_extra KindSpec actB KOK BI settleB PreB BMoved bEnd portTo_spec)

/-! ## The agent without a safe node: the signalling round -/

/-- The bookkeeping of a signalling round of an agent without a safe port, not away. -/
theorem sigB (N : ℕ) (m : Mem) (vw : View) (hsx : m.sx = none) (haw : m.away = false)
    (hfs : m.fSelf = false) :
    ∃ m3 : Mem, signalStep N m vw = signalAct m3 vw ∧ m3.mode = m.mode ∧ m3.moved = m.moved ∧
      m3.sx = none ∧ m3.wv = m.wv ∧ m3.away = false ∧ m3.fSelf = false ∧ m3.last = m.last ∧
      m3.fOther = (m.fOther || !(occAt vw m.wv)) ∧
      m3.ox = (if (otherAt vw).isSome ∧ otherAt vw ≠ some m.wv then otherAt vw else m.ox) ∧
      (m3.kind = m.kind ∨ (m.kind = .none ∧ m3.fOther = true ∧ m3.ox.isSome ∧
        KindSpec vw m.wv (m3.ox.getD []) m3.kind)) := by
  obtain ⟨m3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -, -⟩ :=
    TwoRadius2CycleACommon.sigB N m vw hsx haw hfs
  exact ⟨m3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- **One signalling round of `B`** on its base `v` (no safe node): it stays (and the invariant
holds at the next round) or signals, into a neighbour other than `u` and `x`, into `u` while `A`
has just left it for `x`, or into `x` while `A` has just come back to `u`. -/
theorem bstep (w : CFInstance) (hk : w.k = 2) (T r : ℕ) (A B : Fin w.k)
    (hAB : A ≠ B) (u v x : Fin w.g.n) (wvB : List ℕ) (hwl : wvB.length ≤ 2)
    (hwe : w.g.endNode v wvB = some u)
    (hact : Active w r B) (hBr : (st w r B).pos = v) (hBr1 : (st w (r - 1) B).pos = v)
    (hAr : (st w r A).pos = u ∨ ((st w r A).pos = x ∧ T + 7 ≤ r))
    (hou : (st w r A).pos = u → otherAt (viewOf w r B) = some wvB)
    (m : Mem)
    (htr : tr w.bound (memAt w r B) (viewOf w r B) = signalStep w.bound m (viewOf w r B))
    (hI : BI w T r B m wvB u v x) :
    (Active w (r + 1) B ∧ (st w (r + 1) B).pos = v ∧
      BI w T (r + 1) B (memAt w (r + 1) B) wvB u v x) ∨
    ∃ p, p < w.g.deg v ∧ Active w (r + 1) B ∧ (st w (r + 1) B).pos = w.g.nbr v p ∧
      (st w (r + 1) B).entry = some (w.g.back v p) ∧
      (memAt w (r + 1) B).mode = 3 ∧ (memAt w (r + 1) B).moved = false ∧
      (memAt w (r + 1) B).sx = none ∧ (memAt w (r + 1) B).away = true ∧
      (memAt w (r + 1) B).fOther = true ∧ T + 7 ≤ r ∧
      ((w.g.nbr v p ≠ u ∧ w.g.nbr v p ≠ x) ∨
        (w.g.nbr v p = u ∧ (st w r A).pos = x ∧ (st w (r - 1) A).pos = u) ∨
        (w.g.nbr v p = x ∧ (st w r A).pos = u ∧ (st w (r - 1) A).pos = x)) :=
  (TwoRadius2CycleACommon.bstep w hk T r A B hAB u v x wvB hwl hwe hact hBr hBr1 hAr hou m htr
    hI).imp_left fun h => ⟨h.1, h.2.1, h.2.2.1⟩

end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2DepartCycle
