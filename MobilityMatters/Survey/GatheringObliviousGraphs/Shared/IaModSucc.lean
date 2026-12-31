module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SuccModEq

@[expose] public section

/-!
# Successor modulo `k` as an `if`, explicit-argument form (dedup of hub task 5105)

One statement for `ia_mod_succ` (`RingRRUC/ThreeConsecutiveInAway`) and `os_mod_succ`
(`RingRRUC/ThreeConsecutiveOutStay`), which kept two identical proofs. The same fact already exists
as `Shared.succ_mod_eq_ite` (`Shared/SuccModEq`, implicit `k`, arguments `hk t`); the lemma below is
that one with the argument order `k t hk` of the two callers, so no proof is copied. Both old names
remain as one-line applications. No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim) | `MobilityMatters.Survey.GatheringObliviousGraphs.Shared.mod_succ_eq_ite` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared

/-- For `0 < k`, `(t + 1) % k` is `t % k + 1` unless that reaches `k`, and then `0` (`succ_mod_eq_ite`
with explicit `k t`). Used by `RingRRUC.ia_mod_succ` and `RingRRUC.os_mod_succ`. -/
theorem mod_succ_eq_ite (k t : ℕ) (hk : 0 < k) :
    (t + 1) % k = if t % k + 1 < k then t % k + 1 else 0 :=
  succ_mod_eq_ite hk t

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared
