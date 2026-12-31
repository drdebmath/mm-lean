module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHist
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistFwdFreshDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistFwdFreshAnchor
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistFwdFreshGroup
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistFwdFreshScout
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistFwdFreshSource
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistFwdFreshCombine

@[expose] public section

/-!
# Runs of `rootedRule`: a fresh forward decision targets an unvisited node (hub task 3453 split)

Piece of the joint induction over rounds of hub task 3453 (`Run/SafetyUnique.lean`): the facts
`Agree` (all stage-`4` members carry one decision record), `FwdNever` (a designated forward
target never held a settled agent) and `RetFree` (a designated retrace target holds no settled
agent) at round `t + 1`, from `Good` at every round `≤ t`.  `Run/SafetyUnique.lean` assembles the
pieces by strong induction, so this piece may use `Good` at all earlier rounds freely.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2/4/5/6, Lemma 8, for `rootedRule`: probe soundness, a node resolved unvisited never held a settled agent | `fwd_fresh` | PROVED (from subtasks #3655 `FF.locFacts`, #3656 `FF.anchorFacts`, #3657 `FF.groupFacts`, #3658 `FF.scoutFacts`, #3659 `FF.fwd_fresh_source`, #3660 `FF.dfs_fresh_target`, all sorry-free; standard axioms only) |

Proof (hub task 3549): `FF.fwd_fresh_source` reduces a fresh designated forward member at `t + 1`
to its own kind-`2` DFS decision at round `t`, taken in stage `RET` at a full barrier, without
moving; `FF.dfs_fresh_target` shows that the port of such a decision leads to a node not visited
by round `t + 1`, from the four fact bundles at round `t` (owners exact and unique, helper anchors
exact within two `f`-steps, the whole group at the barrier with no settling, scout records equal
to the static walk on the settled agents).  Definitions in `Run/SafetyHistFwdFreshDefs.lean`.

Checked before the split by a scratch simulator of `rootedRule` (1200 runs, graphs up to 12
nodes with self-loops, synchronous / random-subset / one-at-a-time schedules, rooted starts):
`Agree`, `FwdNever`, `RetFree` never violated; and 1590 further runs (hub task 3549,
`ownscratch/lane3/3549/SimG.lean`): the four fact bundles never violated.  Model: fair SSYNC atomic
LCM (finding A1).
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- **A fresh forward decision targets an unvisited node** (Lemma 8, probe soundness). -/
theorem fwd_fresh {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) (t : ℕ) (i : Fin k)
    (hgood : ∀ s ≤ t, Good R s) (hagree : Agree R (t + 1))
    (hprev : ¬ (((R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3) ∧
      (decode (R.lt t i).reg).stage = 4 ∧ (decode (R.lt t i).reg).dkind ≠ 1 ∧
      (decode (R.lt t i).reg).dkind ≠ 6 ∧ (decode (R.lt t i).reg).dkind ≠ 4 ∧
      (decode (R.lt t i).reg).dkind ≠ 5 ∧ R.lab i + 1 = (decode (R.lt t i).reg).dnew))
    (hcur : ((R.lt (t + 1) i).mem.data.val = 2 ∨ (R.lt (t + 1) i).mem.data.val = 3) ∧
      (decode (R.lt (t + 1) i).reg).stage = 4 ∧ (decode (R.lt (t + 1) i).reg).dkind ≠ 1 ∧
      (decode (R.lt (t + 1) i).reg).dkind ≠ 6 ∧ (decode (R.lt (t + 1) i).reg).dkind ≠ 4 ∧
      (decode (R.lt (t + 1) i).reg).dkind ≠ 5 ∧ R.lab i + 1 = (decode (R.lt (t + 1) i).reg).dnew) :
    ∀ s ≤ t + 1, ∀ j, (R.lt s j).mem.data.val = 1 →
      R.pos s j ≠ stepTo R.G (R.pos (t + 1) i) (toAct D (some (decode (R.lt (t + 1) i).reg).dport)) := by
  obtain ⟨hw, hpos, o, ho, hkind, hport⟩ :=
    FF.fwd_fresh_source R hroot t i hgood hagree hprev hcur
  have hnv := FF.dfs_fresh_target R t i hw (FF.locFacts R hroot t hgood)
    (FF.anchorFacts R hroot t i hgood hw) (FF.groupFacts R hroot t i hgood hw)
    (FF.scoutFacts R hroot t i hgood hw) o ho hkind
  intro s hs j hj heq
  rw [hpos, hport] at heq
  exact hnv ⟨s, hs, j, hj, heq⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
