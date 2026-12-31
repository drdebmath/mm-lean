module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyUnique

@[expose] public section

/-!
# Runs of `rootedRule`: a fresh forward decision targets a node with no settled agent (hub task 3454 split)

If member `i` is not a designated forward member at round `t` (role `2`/`3`, stage `4`, `dkind`
not `1`/`4`/`5`/`6`, `dnew = label + 1`) but is one at round `t + 1`, then at round `t + 1` no
settled (role `1`) agent stands on its target (the node behind `dport`).  In effect `i` was
activated at `t` in stage `RET` (`3`) and `decideDfs` (kind `2`) named it `newOwner`.  This is the
probe soundness of [Pattanayak2025OptimalAsync] Alg. 4 (R1: a scout meeting a settled agent
reports `rk = 1`; R3a/R3c: at most two `f`-steps, resolved at the head against the helpers'
anchor records `(fLab, aPort)` by `findRec`), `vacOK` keeping every helper within two `f`-steps
of an occupied node, and self-loops (`loop0`, `lc`).  Model: fair SSYNC atomic LCM (finding A1).
Expect a reachable-state invariant of the group (one group, barrier stages, owner/tick
handshake); see `Run/MacroInv.lean` (#3456) and split further if needed.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2/4/5: a forward decision names an unvisited node | `forward_decision_free` | PROVED (model: fair SSYNC atomic LCM, finding A1; projection of `good_all`, clause `FwdNever` at round `t + 1` with `s = t + 1`, `Run/SafetyUnique.lean`) |

Implied by the parent statement `forward_target_free` at round `t + 1` (checked by 3000 runs
of a scratch simulator of `rootedRule`, no violation).  The hypothesis `hprev` (a fresh
decision) is not needed: `FwdNever` covers kept and fresh records alike.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- **A fresh forward decision is sound**. -/
theorem forward_decision_free {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) (t : ℕ) (i : Fin k)
    (hprev : ¬ (((R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3) ∧
      (decode (R.lt t i).reg).stage = 4 ∧ (decode (R.lt t i).reg).dkind ≠ 1 ∧
      (decode (R.lt t i).reg).dkind ≠ 6 ∧ (decode (R.lt t i).reg).dkind ≠ 4 ∧
      (decode (R.lt t i).reg).dkind ≠ 5 ∧ R.lab i + 1 = (decode (R.lt t i).reg).dnew))
    (hrole : (R.lt (t + 1) i).mem.data.val = 2 ∨ (R.lt (t + 1) i).mem.data.val = 3)
    (hst : (decode (R.lt (t + 1) i).reg).stage = 4) (h1 : (decode (R.lt (t + 1) i).reg).dkind ≠ 1)
    (h6 : (decode (R.lt (t + 1) i).reg).dkind ≠ 6) (h4 : (decode (R.lt (t + 1) i).reg).dkind ≠ 4)
    (h5 : (decode (R.lt (t + 1) i).reg).dkind ≠ 5)
    (hnew : R.lab i + 1 = (decode (R.lt (t + 1) i).reg).dnew)
    (j : Fin k) (hj : (R.lt (t + 1) j).mem.data.val = 1) :
    R.pos (t + 1) j ≠
      stepTo R.G (R.pos (t + 1) i) (toAct D (some (decode (R.lt (t + 1) i).reg).dport)) := by
  have := hprev
  clear this
  exact (good_all R hroot (t + 1) (t + 1) le_rfl).2.1 i hrole hst h1 h6 h4 h5 hnew
    (t + 1) le_rfl j hj

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
