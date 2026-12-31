module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyUnique

@[expose] public section

/-!
# Runs of `rootedRule`: a designated retrace member waits in place, and nobody settles meanwhile (hub task 3455 split)

If member `i` is a designated retrace member (role `2`/`3`, stage `4`, `dkind = 4` or `5`,
`dnew = label + 1`) at rounds `t` and `t + 1`, then it did not move, its recorded port `dport` is
unchanged, and every agent settled at `t + 1` was settled at `t` at the same node.  Proof
(coordinator ruling 17 Dec 2026): a projection of the joint induction of `Run/SafetyUnique.lean`.
`good_all` gives `Good R s` at every round `s ≤ t + 1`, hence `Agree R (t + 1)`; with them,
`ret_persist` (`Run/SafetyHistRetPersist.lean`, #3550) is exactly this statement.  The
operational argument (an activation in stage `4` executes, which settles `i`, or waits with its
fields unchanged; settled agents never move; new settled agents come only from the designated
member) is carried out in `ret_persist`.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 6 (the group waits for the dropped helper) | `retrace_designated_persist` | PROVED (model: fair SSYNC atomic LCM, finding A1; projection of `good_all` and `ret_persist`) |
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- **A designated retrace member waits in place; nobody settles meanwhile**. -/
theorem retrace_designated_persist {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) (t : ℕ) (i : Fin k)
    (hprev : ((R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3) ∧
      (decode (R.lt t i).reg).stage = 4 ∧
      ((decode (R.lt t i).reg).dkind = 4 ∨ (decode (R.lt t i).reg).dkind = 5) ∧
      R.lab i + 1 = (decode (R.lt t i).reg).dnew)
    (hcur : ((R.lt (t + 1) i).mem.data.val = 2 ∨ (R.lt (t + 1) i).mem.data.val = 3) ∧
      (decode (R.lt (t + 1) i).reg).stage = 4 ∧
      ((decode (R.lt (t + 1) i).reg).dkind = 4 ∨ (decode (R.lt (t + 1) i).reg).dkind = 5) ∧
      R.lab i + 1 = (decode (R.lt (t + 1) i).reg).dnew) :
    R.pos (t + 1) i = R.pos t i ∧
      (decode (R.lt (t + 1) i).reg).dport = (decode (R.lt t i).reg).dport ∧
      ∀ j, (R.lt (t + 1) j).mem.data.val = 1 →
        (R.lt t j).mem.data.val = 1 ∧ R.pos (t + 1) j = R.pos t j :=
  ret_persist R hroot t i (good_all R hroot t) (good_all R hroot (t + 1) (t + 1) le_rfl).1
    hprev hcur

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
