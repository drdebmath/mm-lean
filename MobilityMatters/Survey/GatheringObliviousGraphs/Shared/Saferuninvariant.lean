module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Fin.Basic

@[expose] public section

/-!
# The round-robin safety invariant is preserved along a three-robot run

Documented shared entry point for the repeated private helper `safeRunInvariant` of the
`HypercubeUPath3EndOutHighCOutTAQOutRStayWFar`, `...WIn` and `...WOut` branches (task #5051).
The three copies differed only in the local definitions `SafeOrder`, `safeRun`, `selectFrame`
and `activeIndex`; here they are abstract: a predicate `S` on three consecutive positions
(in activation order), a successor map `next`, an activation index `act : ℕ → Fin 3` of period
three with distinct consecutive values, and a run that updates only the active robot.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim) | `MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Saferuninvariant.safeRunInvariant_of_step` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Saferuninvariant

/-- If `S p q r` implies `S q r (next p q r)`, then along a run that moves the robot `act t`
to `next` of the three positions in activation order, `S` holds at every round. -/
theorem safeRunInvariant_of_step {W : Type*} (S : W → W → W → Prop) (next : W → W → W → W)
    (act : ℕ → Fin 3) (h1 : ∀ t, act (t + 1) ≠ act t) (h2 : ∀ t, act (t + 2) ≠ act t)
    (hper : ∀ t, act (t + 3) = act t)
    (hsucc : ∀ p q r, S p q r → S q r (next p q r))
    (run : ℕ → Fin 3 → W)
    (hrun : ∀ t, run (t + 1) = Function.update (run t) (act t)
      (next (run t (act t)) (run t (act (t + 1))) (run t (act (t + 2)))))
    (hinit : S (run 0 (act 0)) (run 0 (act 1)) (run 0 (act 2))) (t : ℕ) :
    S (run t (act t)) (run t (act (t + 1))) (run t (act (t + 2))) := by
  induction t with
  | zero => exact hinit
  | succ t ih =>
    change S (run (t + 1) (act (t + 1))) (run (t + 1) (act (t + 2)))
      (run (t + 1) (act (t + 3)))
    rw [hrun t, Function.update_of_ne (h1 t), Function.update_of_ne (h2 t), hper,
      Function.update_self]
    exact hsucc _ _ _ ih

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Saferuninvariant
