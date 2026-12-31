module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHist
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistFwdFreshDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistRetFreshSource
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistRetFreshParent
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistRetFreshSettle

@[expose] public section

/-!
# Runs of `rootedRule`: a fresh retrace decision targets a node with no settled agent (hub task 3453 split)

Piece of the joint induction over rounds of hub task 3453 (`Run/SafetyUnique.lean`): the facts
`Agree` (all stage-`4` members carry one decision record), `FwdNever` (a designated forward
target never held a settled agent) and `RetFree` (a designated retrace target holds no settled
agent) at round `t + 1`, from `Good` at every round `≤ t`.  `Run/SafetyUnique.lean` assembles the
pieces by strong induction, so this piece may use `Good` at all earlier rounds freely.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2/4/5/6, Lemma 8, for `rootedRule`: Retrace drops a helper at its vacated home | `ret_fresh` | PROVED (from the subtasks #3664 `RF.ret_fresh_source`, #3665 `RF.parent_exact`, #3666 `RF.no_settle_home`, and #3655 `FF.locFacts`) |

Proof (hub task 3551): `RF.ret_fresh_source` reduces a fresh designated retrace member `i` at `t + 1`
to its `decideRet` at round `t`: a helper in stage `ARR` at a retrace barrier, not moving, with a
settled agent `o` at its node; the port is `pAt i` with `par i = lab o + 1` (kind `4`) or `pPort o`
with `par o = lab i + 1` (kind `5`).  `FF.locFacts` gives the home `x` of the helper `i`;
`RF.parent_exact` shows that the port leads to `x`; `RF.no_settle_home` shows that no settled agent
stands on `x` at round `t + 1`.

Checked before the split by a scratch simulator of `rootedRule` (1200 runs, graphs up to 12
nodes with self-loops, synchronous / random-subset / one-at-a-time schedules, rooted starts):
`Agree`, `FwdNever`, `RetFree` never violated.  Model: fair SSYNC atomic LCM (finding A1).
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- **A fresh retrace decision targets a free node**: if `i` becomes a designated retrace member
in round `t` (`decideRet` found the helper `d = i` whose home is behind `dport`), no settled
agent stands on its target at round `t + 1` (the home was vacated and nobody else settles). -/
theorem ret_fresh {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) (t : ℕ) (i : Fin k)
    (hgood : ∀ s ≤ t, Good R s) (hagree : Agree R (t + 1))
    (hprev : ¬ (((R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3) ∧
      (decode (R.lt t i).reg).stage = 4 ∧
      ((decode (R.lt t i).reg).dkind = 4 ∨ (decode (R.lt t i).reg).dkind = 5) ∧
      R.lab i + 1 = (decode (R.lt t i).reg).dnew))
    (hcur : ((R.lt (t + 1) i).mem.data.val = 2 ∨ (R.lt (t + 1) i).mem.data.val = 3) ∧
      (decode (R.lt (t + 1) i).reg).stage = 4 ∧
      ((decode (R.lt (t + 1) i).reg).dkind = 4 ∨ (decode (R.lt (t + 1) i).reg).dkind = 5) ∧
      R.lab i + 1 = (decode (R.lt (t + 1) i).reg).dnew) :
    ∀ j, (R.lt (t + 1) j).mem.data.val = 1 → R.pos (t + 1) j ≠ stepTo R.G (R.pos (t + 1) i) (toAct D (some (decode (R.lt (t + 1) i).reg).dport)) := by
  obtain ⟨hb, hpos, o, hoPos, hoSet, hrec⟩ := RF.ret_fresh_source R hroot t i hgood hagree hprev hcur
  obtain ⟨x, hx⟩ := (FF.locFacts R hroot t hgood).2.2 i hb.1
  have htgt : stepTo R.G (R.pos (t + 1) i)
      (toAct D (some (decode (R.lt (t + 1) i).reg).dport)) = x := by
    rw [hpos, ← hoPos]
    rcases hrec with ⟨hpar, hpAt⟩ | ⟨hpar, hpp⟩
    · rw [← hpAt]; exact (RF.parent_exact R hroot t hgood).1 i x o hx hoSet hpar
    · rw [← hpp]; exact (RF.parent_exact R hroot t hgood).2 i x o hx hoSet hpar
  rw [htgt]
  exact RF.no_settle_home R hroot t i hgood hb x hx

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
