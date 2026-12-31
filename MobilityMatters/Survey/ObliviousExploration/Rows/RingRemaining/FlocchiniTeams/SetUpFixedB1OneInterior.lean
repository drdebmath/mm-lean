module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpFixedData
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpDminMono
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpStep
public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.SetUpSafeB1
public import MobilityMatters.Survey.ObliviousExploration.Shared.FixedB1oInteriorCommon

@[expose] public section

/-!
# A robot linked backward does not step backward

Subtask of hub task 2770 (`SetUpFixedB1One.lean`), [Flocchini2013Ring] Lemmas 3.1–3.5, pp. 10–13,
in atomic rounds. A robot linked to its predecessor that steps one node toward it either lands on
it (interdistance 1, a tower) or shrinks that gap to dmin - 1 < dmin.

| Source item | Lean | Status |
|---|---|---|
| A robot linked backward does not step backward | `fixed_b1_one_interior` | PROVED |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- A robot linked backward does not step backward in a fixed setup round ([Flocchini2013Ring], Lemmas 3.1–3.5, pp. 10–13).

Hypotheses: `17 ≤ k < n` with `n`, `k` coprime, and `FixedSetupRound n k c c'` (an atomic round of the fixed setup from `c` to `c'`). Exactly one robot `i0`, standing at the `j0`-th occupied node `pj n (cfgOf c) j0`, moves, and it moves one node backward (`c' i0` is `bw _ 1`); every other robot stays. The robot is linked backward: the interdistance to its predecessor, at index `j0 + kk - 1`, equals `dmin`.

Result: `False`. If that gap is 1, the robot lands on its predecessor and makes a tower, contradicting that the round keeps positions free. If the gap is at least 2, the new gap is `dmin - 1 < dmin`, contradicting that the round preserves the minimum interdistance (`dmin_le_of_pair`, `sameDistance`). -/
theorem fixed_b1_one_interior (n k : ℕ) (hk : 17 ≤ k) (hkn : k < n) (_hc : Nat.Coprime n k)
    (c c' : Fin k → ZMod n) (hr : FixedSetupRound n k c c')
    (j0 : ℕ) (hj0 : j0 < kk n (cfgOf c)) (i0 : Fin k)
    (hi0 : (c i0).val = pj n (cfgOf c) j0)
    (hmv : (c' i0).val = bw n (pj n (cfgOf c) j0) 1)
    (hstay : ∀ i, i ≠ i0 → c' i = c i)
    (hb : link n (cfgOf c) (j0 + kk n (cfgOf c) - 1) = true) : False := by
  exact fixed_b1o_interior_common n k hk hkn
    (fun c' hf i₁ i₂ d h0 hd h => dmin_le_of_pair n k (by omega) hkn c' hf i₁ i₂ d h0 hd h)
    c c' hr j0 hj0 i0 hi0 hmv hstay hb

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
