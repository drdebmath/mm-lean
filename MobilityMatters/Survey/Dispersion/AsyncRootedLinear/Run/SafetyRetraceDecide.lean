module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyUnique

@[expose] public section

/-!
# Runs of `rootedRule`: a fresh retrace decision targets a free node (hub task 3455 split)

A member that becomes a designated retrace member at round `t + 1` (role `2`/`3`, stage `4`,
`dkind = 4` or `5`, `dnew = label + 1`, and not so at `t`) has just computed `decideRet`
(Alg. 6, the mode `≠ 0` branch of `stepMember`, stage `0` with all `G` members in stage `0`/`4`).
Its target, the node behind `dport`, has no settled (role `1`) agent.  Proof plan: kind `4`: the
designated helper `d` has `par = owner + 1 ∧ pAt = p`, i.e. its home is the child of the owner's
node behind port `p` (`last`/`carry`); kind `5`: `d.lab + 1 = par` of the owner, its home is the
parent behind `pPort`.  A run invariant (one group; every helper's home records `par/pAt` match
the owner's tree edge `pPort`/`last`/`sib`; the home of a helper has no settled agent: the owner
left it as a helper when vacating (Alg. 3, `vacOK`), forward moves settle only at unvisited
nodes (`forward_target_free`, #3454), each helper is dropped once).  See `Run/MacroInv.lean`
(#3456) for the group invariant; split further if needed.  Implied by the parent statement at
round `t + 1` (parent checked by 3000 runs of a scratch simulator of `rootedRule`).

The proof is the projection of the joint invariant `good_all` (`Run/SafetyUnique.lean`, #3453):
its third component `RetFree R (t + 1)` is the statement (the hypothesis `hprev` is not needed).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 6 (`Retrace`): a helper is dropped at its vacated home | `retrace_decision_free` | PROVED (projection of `good_all`; model: fair SSYNC atomic LCM, finding A1) |
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- **A fresh retrace decision is sound**. -/
theorem retrace_decision_free {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) (t : ℕ) (i : Fin k)
    (hprev : ¬ (((R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3) ∧
      (decode (R.lt t i).reg).stage = 4 ∧
      ((decode (R.lt t i).reg).dkind = 4 ∨ (decode (R.lt t i).reg).dkind = 5) ∧
      R.lab i + 1 = (decode (R.lt t i).reg).dnew))
    (hrole : (R.lt (t + 1) i).mem.data.val = 2 ∨ (R.lt (t + 1) i).mem.data.val = 3)
    (hst : (decode (R.lt (t + 1) i).reg).stage = 4)
    (hk : (decode (R.lt (t + 1) i).reg).dkind = 4 ∨ (decode (R.lt (t + 1) i).reg).dkind = 5)
    (hnew : R.lab i + 1 = (decode (R.lt (t + 1) i).reg).dnew)
    (j : Fin k) (hj : (R.lt (t + 1) j).mem.data.val = 1) :
    R.pos (t + 1) j ≠
      stepTo R.G (R.pos (t + 1) i) (toAct D (some (decode (R.lt (t + 1) i).reg).dport)) := by
  clear hprev
  exact (good_all R hroot (t + 1) (t + 1) le_rfl).2.2 i hrole hst hk hnew j hj

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
