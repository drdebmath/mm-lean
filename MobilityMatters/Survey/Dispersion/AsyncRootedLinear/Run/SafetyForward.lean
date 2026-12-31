module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyForwardDecide
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyForwardPersist

@[expose] public section

/-!
# Runs of `rootedRule`: a forward move settles at a node without a settled agent (hub task 3437 split)

A designated member whose decision kind is not a retrace kind (`4`, `5`) carries a DFS forward
move (`decideDfs`, kind `2`: the minimum-label unsettled member settles behind the first probed
entry resolved as unvisited).  Its target, the node behind `dport`, has no settled (role `1`)
agent.  Proof plan: probe soundness (Alg. 4, rules R1/R3a/R3c): a scout that meets a settled
agent reports it (`rk = 1`); a scout that meets none follows at most two `f`-steps and resolves
the node against the helpers' anchor records `(fLab, aPort)`; a node with a settled agent is
never resolved `none`, because every vacated node's owner travels with the group as a helper
(role `3`) whose anchor record is exact, and `vacOK` keeps every helper within two `f`-steps of an
occupied node.  The target cannot be re-occupied between the decision and the move: only the
designated member settles, and the group waits for it.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2/4/5: a forward move settles at an unvisited node | `forward_target_free` | PROVED (from #3510 `forward_decision_free` and #3511 `forward_designated_persist`, both sorry-free; model: fair SSYNC atomic LCM, finding A1) |

Checked by simulation before the split (3000 runs of a scratch simulator of `rootedRule`).

Proof here: induction on the round.  At round `0` every stage is `0`.  At `t + 1`, if `i` was
already a designated forward member at `t`, it did not move, kept `dport`, and nobody settled
(`forward_designated_persist`), so the induction hypothesis applies; otherwise the decision is
fresh and `forward_decision_free` applies.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- **Forward moves settle on free nodes**: on a run from a rooted start, no settled agent stands
on the target of a designated member whose decision is not a retrace (`dkind ≠ 4, 5`). -/
theorem forward_target_free {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) (t : ℕ) (i : Fin k)
    (hrole : (R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3)
    (hst : (decode (R.lt t i).reg).stage = 4) (h1 : (decode (R.lt t i).reg).dkind ≠ 1)
    (h6 : (decode (R.lt t i).reg).dkind ≠ 6) (h4 : (decode (R.lt t i).reg).dkind ≠ 4)
    (h5 : (decode (R.lt t i).reg).dkind ≠ 5)
    (hnew : R.lab i + 1 = (decode (R.lt t i).reg).dnew)
    (j : Fin k) (hj : (R.lt t j).mem.data.val = 1) :
    R.pos t j ≠ stepTo R.G (R.pos t i) (toAct D (some (decode (R.lt t i).reg).dport)) := by
  induction t generalizing i j with
  | zero =>
    exfalso
    have h0 : (decode (R.lt 0 i).reg).stage = 0 := by
      rw [R.hlt0 i]; simp [rootedInit, decode_encode]
    omega
  | succ t ih =>
    by_cases hprev : ((R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3) ∧
        (decode (R.lt t i).reg).stage = 4 ∧ (decode (R.lt t i).reg).dkind ≠ 1 ∧
        (decode (R.lt t i).reg).dkind ≠ 6 ∧ (decode (R.lt t i).reg).dkind ≠ 4 ∧
        (decode (R.lt t i).reg).dkind ≠ 5 ∧ R.lab i + 1 = (decode (R.lt t i).reg).dnew
    · obtain ⟨hp, hd, hs⟩ := forward_designated_persist R hroot t i hprev
        ⟨hrole, hst, h1, h6, h4, h5, hnew⟩
      obtain ⟨hj0, hpj⟩ := hs j hj
      obtain ⟨a, b, c, d, e, f, g⟩ := hprev
      rw [hp, hd, hpj]
      exact ih i a b c d e f g j hj0
    · exact forward_decision_free R hroot t i hprev hrole hst h1 h6 h4 h5 hnew j hj


end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
