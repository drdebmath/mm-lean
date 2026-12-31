module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyRetraceDecide
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyRetracePersist

@[expose] public section

/-!
# Runs of `rootedRule`: Retrace drops a helper at its vacated home (hub task 3437 split)

A designated member with a retrace decision (`decideRet`, kind `4` down to the `last`/`carry`
child, kind `5` up to the parent) is the helper (role `3`) whose recorded home is the node
behind `dport` (`par = owner + 1 ∧ pAt = p` for kind `4`, `lab + 1 = par` of the owner for kind
`5`).  That home has no settled agent: its owner left it as a helper when it vacated (Alg. 3), no
agent settles at a visited node (forward moves go to unvisited nodes only), and every helper is
dropped at most once.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 6 (`Retrace`): a helper is dropped at its vacated home | `retrace_target_free` | PROVED (model: fair SSYNC atomic LCM, finding A1; from `retrace_decision_free` #3512 and `retrace_designated_persist` #3513, both sorry-free) |

Checked by simulation before the split (3000 runs of a scratch simulator of `rootedRule`).

Proof here: induction on the round.  At round `0` every stage is `0`.  At `t + 1`, if `i` was
already a designated retrace member at `t`, it did not move, kept `dport`, and nobody settled
(`retrace_designated_persist`), so the induction hypothesis applies; otherwise the decision is
fresh and `retrace_decision_free` applies.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- **Retrace drops on free nodes**: on a run from a rooted start, no settled agent stands on the
target of a designated member whose decision is a retrace (`dkind = 4` or `5`). -/
theorem retrace_target_free {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) (t : ℕ) (i : Fin k)
    (hrole : (R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3)
    (hst : (decode (R.lt t i).reg).stage = 4)
    (hk : (decode (R.lt t i).reg).dkind = 4 ∨ (decode (R.lt t i).reg).dkind = 5)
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
        (decode (R.lt t i).reg).stage = 4 ∧
        ((decode (R.lt t i).reg).dkind = 4 ∨ (decode (R.lt t i).reg).dkind = 5) ∧
        R.lab i + 1 = (decode (R.lt t i).reg).dnew
    · obtain ⟨hp, hd, hs⟩ := retrace_designated_persist R hroot t i hprev ⟨hrole, hst, hk, hnew⟩
      obtain ⟨hj0, hpj⟩ := hs j hj
      obtain ⟨a, b, c, d⟩ := hprev
      rw [hp, hd, hpj]
      exact ih i a b c d j hj0
    · exact retrace_decision_free R hroot t i hprev hrole hst hk hnew j hj

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
