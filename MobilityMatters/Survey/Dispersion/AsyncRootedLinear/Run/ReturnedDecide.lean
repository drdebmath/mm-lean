module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroInv
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.ReturnedBarrier

@[expose] public section

/-!
# Runs of `rootedRule`: no role changes between two `Returned` rounds without a barrier (hub task 3646 split)

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 4-5 (decision, acknowledgement, execution of a DFS batch), Thm 2 p. 19, for `rootedRule` | `returned_decide_roles` | PROVED (= `RB.decide_window` in `Run/ReturnedBarrier.lean`, proved there for #3646) |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

open Classical in
/-- **The decide window**: from a `Returned` round `a` until a later `Returned` round `u` with
no barrier in `(a, u]`, no agent changes its role (once a member records a decision, stage
`DEC`, no member is back in stage `RET` before the group enters the next barrier). -/
theorem returned_decide_roles {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0)
    (hinv : ∀ u, t0 ≤ u → MacroInv R u) {a u : ℕ} (ha : t0 ≤ a) (hret : Returned R a)
    (hau : a ≤ u) (hnb : ∀ v, a < v → v ≤ u → ¬ Barrier R v) (hret' : Returned R u) :
    ∀ j, (R.lt u j).mem.data.val = (R.lt a j).mem.data.val :=
  RB.decide_window R hroot hinit hinv ha hret hau hnb hret'

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
