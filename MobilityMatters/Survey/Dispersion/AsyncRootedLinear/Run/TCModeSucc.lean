module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificateDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCModeHead
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCModeRec

@[expose] public section

/-!
# Runs of `rootedRule`: the traversal certificate, clause `OwnMode` after one round (hub task 3722 split)

[Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: I6a, I6b, I10, J1, J2: owner of the head, targets of recorded moves, Retrace owners and carried siblings.  Part of the round preservation
`TC.cert_succ` of the joint certificate `TC.Cert` (`Run/TraversalCertificateDefs.lean`, 17 clauses
after the restub rulings of 14 Dec on #3722: `h.dsync` (S4) excludes the first #3741 fragment).
Restub 14 Dec (after the #3741 block, ruling 17:42): `TC.Cert` now has clause 17 `h.root : TC.RootOk`
(the agent of label `0` is settled, `data = 1`, with `par = 0`).  The blocked fragment (a helper of
label `0` designating itself through the default `newOwner = 0` of `decideDfs`) violates it, so a
designated forward member is never the agent of label `0`.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2-6, for `rootedRule`: `OwnMode` holds at round `t + 1` | `TC.mode_succ` | PROVED (from the subtasks #3843 `TC.mode_head_succ`, I6a/I6b, and #3844 `TC.mode_rec_succ`, I10/J1/J2) |

Proof.  `TC.OwnMode` is the conjunction I6a ∧ I6b ∧ I10 ∧ J1 ∧ J2; the first two clauses at `t + 1`
are `TC.mode_head_succ` (`Run/TCModeHead.lean`), the last three `TC.mode_rec_succ`
(`Run/TCModeRec.lean`), both from the same certificate at round `t`.

Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- **`OwnMode` after one round**: from the certificate at round `t` (after the start phase), the
clause holds at `t + 1` with the updated homes `TC.nextHome` and stamps `TC.nextDisc`. -/
theorem TC.mode_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) :
    TC.OwnMode R (t + 1) (TC.nextHome R (t + 1) home) := by
  obtain ⟨a1, a2⟩ := TC.mode_head_succ R hroot hinit ht h
  obtain ⟨b1, b2, b3⟩ := TC.mode_rec_succ R hroot hinit ht h
  unfold TC.OwnMode
  exact ⟨a1, a2, b1, b2, b3⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
