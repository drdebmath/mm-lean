module

public import MobilityMatters.Survey.MutualVisibility.Shared.DupFbStep

@[expose] public section

/-!
# Mutual visibility: the pending-*Look* invariant of an event run

Shared by `Fat/Bhagat2024Fat/Bridge` (`fb_inv`) and
`LightsAsyncOneAxis/Poudel2021FaultTolerant/SafetyStep` (`ss_inv`), which stated and proved it twice.

| source | Lean name | status |
|---|---|---|
| a pending *Look* reads an adversary choice of the run and the robot's own position | `pending_look_inv` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared

open MobilityMatters

/-- Snapshot invariant along a whole event run `r`: at every time `t`, a robot `i` in phase
`looked a cf` has `a = r.adv m` for some `m`, and its own snapshot entry `(cf i).1` is its current
position. Induction on `t` with `dup_fb_step`. -/
theorem pending_look_inv {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (r : Assemble.PlaneEvents.ERun sys alg paths) :
    ∀ t i a cf, (r.state t).phase i = .looked a cf →
      (∃ m, a = r.adv m) ∧ (cf i).1 = ((r.state t).conf i).1.1 := by
  intro t
  induction t with
  | zero =>
    intro i a cf h
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih =>
    exact dup_fb_step (fun a => ∃ m, a = r.adv m) (r.state t) (r.adv t) (r.ev t) ih ⟨t, rfl⟩

end MobilityMatters.Survey.MutualVisibility.Shared
