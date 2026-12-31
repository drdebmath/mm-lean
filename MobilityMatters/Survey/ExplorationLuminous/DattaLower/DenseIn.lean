module

public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInSmall
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLarge

@[expose] public section

/-!
# Datta et al. (2013), Theorem 3.1: dense rings, border robots only step in

Hub task 75, a subtask of hub task 13.  The ring is dense (`n < 2k`), `k ≥ 3`, a border robot steps into its
block under both orientations (`R 1 1 0 = some false`, `R 0 1 1 = some true`: the rule
`R_in`) and a robot inside a block stays.  This is the main case of [Datta2013Local]:
Corollary 3.1 and Lemmas 3.4 to 3.8, pp. 8-11 (towers at the ends of the block, the rules
`Tα`, `Tβ`, `Tγ`, `Tδ`, `T_sgl`, the sequences `S^x`).  The paper's proof is a sketch; it was
re-derived and repaired (Lemma 3.6's two-step replay, the parity of the peeled towers, the
odd-residual paragraph; `proof/datta2013-dense-in-large.md`) without changing this statement.
Split: `k = 3, 4` (Lemma 3.4, task 77), `k ≥ 5` (Lemmas 3.5-3.8, task 78).

| source | Lean name | status |
|---|---|---|
| Corollary 3.1, Lemmas 3.4-3.8 (`R_in` only, repaired), for `n < 2k` | `dense_in` | PROVED |
| `k = 3, 4` (Lemma 3.4) | `DenseInSmall.dense_in_small` | PROVED (task 77) |
| `k ≥ 5` (Lemmas 3.5-3.8, repaired) | `DenseInLarge.dense_in_large` | PROVED (task 78) |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseIn

open MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns

/-- **Dense ring, border robots only step in**: the scheduler defeats the rule. -/
theorem dense_in (n k : ℕ) (hk : k < n) (hd : n < 2 * k) (h3 : 3 ≤ k)
    (R : ℕ → ℕ → ℕ → Option Bool) (hX : R 1 1 0 = some false) (hY : R 0 1 1 = some true)
    (hM : R 1 1 1 = none) : Defeats n k R := by
  rcases Nat.lt_or_ge k 5 with h5 | h5
  · exact DenseInSmall.dense_in_small n k hk hd h3 (by omega) R hX hY hM
  · exact DenseInLarge.dense_in_large n k hk hd h5 R hX hY hM

end MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseIn
