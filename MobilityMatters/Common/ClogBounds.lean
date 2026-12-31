module

public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set

@[expose] public section

/-!
# A bound on `⌈log₂ (n + n²)⌉`

One arithmetic lemma, `clog_add_sq_le`, shared by row proofs that charge an agent's identifier
drawn from a label space of size `n + n²` (the `.powTeam 2` label space): the identifier costs at
most `2 log₂ n + 3` bits.

It is used by two proof files, which previously each carried an identical copy so that one row's
proof file would not import another's (hub tasks 683 and 684):

* `Survey/Dispersion/DirectedRows.lean` (`rotor_bits_le`),
* `Survey/Dispersion/DirectedBFS.lean` (`bfs_bits_le`).

Two further files keep a local copy of the same statement, because one more file in their import
closure would exceed the closure budget of `scripts/check_closure.py` (hub task 684):
`Survey/MdsAgents/Rows/NoKnowledge.lean` (`labelCharge_le`; closure 60 of 60) and
`Survey/CollaborativeExploration/GroupDFSTransfer.lean` (`labelCharge_C`; allowlisted at 101).

This file imports Mathlib only and states no result of the survey.
-/

namespace MobilityMatters.Common

/-- `⌈log₂ (n + n²)⌉ ≤ 2 log₂ n + 3`, for every `n` (for `n = 0` both sides are trivial). -/
theorem clog_add_sq_le (n : ℕ) :
    Nat.clog 2 (n + n ^ 2) ≤ 2 * Nat.log2 n + 3 := by
  set L := Nat.log2 n
  have h1 : n < 2 ^ (L + 1) := Nat.lt_log2_self
  have hp : 2 ^ (2 * L + 3) = 2 * (2 ^ (L + 1)) ^ 2 := by
    rw [← pow_mul, show 2 * L + 3 = (L + 1) * 2 + 1 by ring, pow_succ]; ring
  have h2 : n + n ^ 2 < 2 ^ (2 * L + 3) := by
    rw [hp]
    have : n ^ 2 < (2 ^ (L + 1)) ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
    nlinarith
  exact Nat.clog_le_of_le_pow (le_of_lt h2)

end MobilityMatters.Common
