module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameTargets

@[expose] public section

/-!
# Shared: a nonempty configuration has external points

| Source | Lean name | Status |
| --- | --- | --- |
| (helper) `extPts S` is nonempty for nonempty `S` (else the smallest enclosing disc could be shrunk) | `ext_nonempty_shared` | PROVED |

Cleanup of task #7052: one copy of the lemma previously proved separately as
`cj_ext_nonempty`, `fcd_ext_nonempty`, `fls_ext_nonempty` and `fr_ext_nonempty`.
Those names stay as thin applications. No survey claim.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- A nonempty finset has a nonempty set of external points `extPts S`
(otherwise the smallest enclosing disc could be shrunk). -/
theorem ext_nonempty_shared {S : Finset P} (h : S.Nonempty) : (extPts S).Nonempty := by
  classical
  by_contra hE
  exact ft_move (d := (0 : P)) (isSED_center h)
    (fun x hx hc => (hE ⟨x, by simp only [extPts, Finset.mem_filter]; exact ⟨hx, hc⟩⟩).elim)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
