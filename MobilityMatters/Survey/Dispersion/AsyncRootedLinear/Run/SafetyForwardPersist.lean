module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyUnique

@[expose] public section

/-!
# Runs of `rootedRule`: a designated forward member waits in place, and nobody settles meanwhile (hub task 3454 split)

If member `i` is a designated forward member (role `2`/`3`, stage `4`, `dkind` not
`1`/`4`/`5`/`6`, `dnew = label + 1`) at rounds `t` and `t + 1`, then it did not move, its
recorded port `dport` is unchanged, and every agent settled at `t + 1` was settled at `t` at the
same node.  Proof plan: a designated member's activation in stage `4` either executes (then it
is settled at `t + 1`, role `1`, contradiction), or (it is not the owner of the head: its label
is `newOwner`, a role-`2` label) leaves its fields unchanged (`finish` is the identity on a
`RegOk` register, `rootedRule_regOk`); settled agents never move (`stepSettled`); an agent that
becomes settled at `t + 1` was fresh (impossible while a member is in stage `4`: the members
wait in stage `0` until everybody counted, `Run/Fresh.lean`) or designated at `t` (then it is
`i` by `designated_unique`, #3453, `Run/SafetyUnique.lean`, contradiction).  The role
transitions are `settled_cases` / `rootedRule_role_one` of `Run/Safety.lean` (not importable
here: it imports this file's parent; move them to a small lemma file via `request_file`).

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 5 (the group waits for the designated agent) | `forward_designated_persist` | PROVED (projection of `fwd_persist` #3548 with `good_all` #3453; model: fair SSYNC atomic LCM, finding A1) |
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- **A designated forward member waits in place; nobody settles meanwhile**. -/
theorem forward_designated_persist {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) (t : ℕ) (i : Fin k)
    (hprev : ((R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3) ∧
      (decode (R.lt t i).reg).stage = 4 ∧ (decode (R.lt t i).reg).dkind ≠ 1 ∧
      (decode (R.lt t i).reg).dkind ≠ 6 ∧ (decode (R.lt t i).reg).dkind ≠ 4 ∧
      (decode (R.lt t i).reg).dkind ≠ 5 ∧ R.lab i + 1 = (decode (R.lt t i).reg).dnew)
    (hcur : ((R.lt (t + 1) i).mem.data.val = 2 ∨ (R.lt (t + 1) i).mem.data.val = 3) ∧
      (decode (R.lt (t + 1) i).reg).stage = 4 ∧ (decode (R.lt (t + 1) i).reg).dkind ≠ 1 ∧
      (decode (R.lt (t + 1) i).reg).dkind ≠ 6 ∧ (decode (R.lt (t + 1) i).reg).dkind ≠ 4 ∧
      (decode (R.lt (t + 1) i).reg).dkind ≠ 5 ∧ R.lab i + 1 = (decode (R.lt (t + 1) i).reg).dnew) :
    R.pos (t + 1) i = R.pos t i ∧
      (decode (R.lt (t + 1) i).reg).dport = (decode (R.lt t i).reg).dport ∧
      ∀ j, (R.lt (t + 1) j).mem.data.val = 1 →
        (R.lt t j).mem.data.val = 1 ∧ R.pos (t + 1) j = R.pos t j := by
  exact fwd_persist R hroot t i (good_all R hroot t)
    (good_all R hroot (t + 1) (t + 1) le_rfl).1 hprev hcur

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
