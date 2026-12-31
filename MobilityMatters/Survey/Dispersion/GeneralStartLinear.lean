module

public import MobilityMatters.Formalization.Bound.Dispersion.Base
public import MobilityMatters.Survey.Dispersion.Rows.Base
public import MobilityMatters.Survey.Dispersion.SyncLinearSettle

@[expose] public section

/-!
# Dispersion from arbitrary starts in `O(k)` rounds with `O(log (k + D))` bits (hub task 1181)

Four rows of the variant `base` of `dispersion`, without a condition, each exactly as generated over
`model_base` with `model_base_assumptions` (the bound statements `Claims.dispersion.<row>_at_model`).
The certificate `SyncLinearSettle.exists_syncLinearCert_unconditional` (a rule, an initial light and a
constant with `SyncLinearCert`) is put into the reductions `RowsBase.obligation_*_of_syncLinearCert`.

**The program is our completion of the sketch in [Kshemkalyani2025Almost] §8.1, not the printed
algorithm.**  It is the staged rule `slRule` of `SyncLinearDesign`.

## Status

| source | Lean name | status |
|---|---|---|
| [Kshemkalyani2025Almost] Theorem 8.1 p. 21, row `base_6`: `O(k)` rounds, `O(log (k + Δ))` bits | `obligation_Kshemkalyani2025Almost_base_6_at_model` | PROVED for the generated row, by our completion of the sketch; the printed algorithm is NOT FORMALISED |
| [Kshemkalyani2021NearOptimal] Theorem 1.1 p. 2, row `base_4`: `O(min (m, k Δ))` rounds | `obligation_Kshemkalyani2021NearOptimal_base_4_at_model` | PROVED for the generated row, from `base_6`; the algorithm of the source is NOT FORMALISED |
| [Sudo2024NearLinear] Theorem 2 p. 13, row `base_5`: `O(k log k log min (k, Δ))` rounds | `obligation_Sudo2024NearLinear_base_5_at_model` | PROVED for the generated row, from `base_6`; the algorithm of the source is NOT FORMALISED |
| survey optimality (time): [Kshemkalyani2025Almost] Theorem 8.1 p. 21 and [Kshemkalyani2019Efficient] Theorem 2.1 p. 5 | `obligation_optimal_time_base_at_model` | PROVED for the generated row: the upper half is `base_6`, the lower half `Ω(k)` is `RingTimeLower.obligation_lb_Kshemkalyani2019Efficient_base_0_generated` |

## What the rows say, and what they do not say

* **`base_4` and `base_5`** follow because `O(k)` is within their bounds on the admitted instances
  (`RowsBase.team_le_minEdges`, `RowsBase.team_le_sudo`).  The algorithms of
  [Kshemkalyani2021NearOptimal] and [Sudo2024NearLinear] are not formalised.
* **Time** is the round from which the agents stay dispersed, not termination: no agent is claimed to
  know that dispersion is reached.
* **Degree.**  The program reads the degree bound `D` of the instance, which stands for `Δ` (`Δ ≤ D`).
* **Labels** are in `[0, k)`, a smaller range than the sources' identifiers polynomial in `k`.
* **Lights.**  Co-located agents read each other's lights.
* **The constant `C`** is existential: the rows name no value.

## Import closure

`scripts/check_closure.py`: 110 files, above the budget of 60 and above the 75 of the ruling on this task.
`Rows/Base.lean` alone has 95; its `RingTimeLower` (82), for the lower half `Ω(k)` of the optimality row,
is above 75 by itself.
-/

namespace MobilityMatters.Survey.Dispersion.GeneralStartLinear

/-- **Row `base_6`** ([Kshemkalyani2025Almost] Theorem 8.1, p. 21), exactly as generated: from arbitrary
starts, `k ≤ n` agents disperse in `O(k)` rounds with `O(log (k + D))` bits.  The program is our completion
of the sketch in §8.1, not the printed algorithm. -/
theorem obligation_Kshemkalyani2025Almost_base_6_at_model :
    Claims.dispersion.obligation_Kshemkalyani2025Almost_base_6_at_model :=
  RowsBase.obligation_Kshemkalyani2025Almost_base_6_of_syncLinearCert
    SyncLinearSettle.exists_syncLinearCert_unconditional

/-- **Row `base_4`** ([Kshemkalyani2021NearOptimal] Theorem 1.1, p. 2), exactly as generated, by the program
of `base_6`: `O(k)` is within `O(min (m, k D))` on connected instances with `k ≤ n`.  The algorithm of the
source is not formalised. -/
theorem obligation_Kshemkalyani2021NearOptimal_base_4_at_model :
    Claims.dispersion.obligation_Kshemkalyani2021NearOptimal_base_4_at_model :=
  RowsBase.obligation_Kshemkalyani2021NearOptimal_base_4_of_syncLinearCert
    SyncLinearSettle.exists_syncLinearCert_unconditional

/-- **Row `base_5`** ([Sudo2024NearLinear] Theorem 2, p. 13), exactly as generated, by the program of
`base_6`: `O(k)` is within `O(k log k log min (k, D))` on connected instances with `k ≤ n`.  The algorithm of
the source is not formalised. -/
theorem obligation_Sudo2024NearLinear_base_5_at_model :
    Claims.dispersion.obligation_Sudo2024NearLinear_base_5_at_model :=
  RowsBase.obligation_Sudo2024NearLinear_base_5_of_syncLinearCert
    SyncLinearSettle.exists_syncLinearCert_unconditional

/-- **Survey optimality (time)** of the variant `base`, exactly as generated: `O(k)` rounds by `base_6`, and
the lower bound `Ω(k)` of [Kshemkalyani2019Efficient] (Theorem 2.1, p. 5). -/
theorem obligation_optimal_time_base_at_model :
    Claims.dispersion.obligation_optimal_time_base_at_model :=
  RowsBase.obligation_optimal_time_base_of_syncLinearCert
    SyncLinearSettle.exists_syncLinearCert_unconditional

end MobilityMatters.Survey.Dispersion.GeneralStartLinear
