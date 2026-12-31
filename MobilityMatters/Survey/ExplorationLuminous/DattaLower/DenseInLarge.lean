module

public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargeCompress
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargeOutward
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargeOneSingleton
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargeFreeze
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargePeelTowards
public import MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLargePeelAway

@[expose] public section

/-!
# Datta et al. (2013), Theorem 3.1: border robots only step in, five or more robots

Hub task 78, a subtask of hub task 75 (`DenseIn.lean`).  [Datta2013Local], Lemmas 3.5 to 3.8, pp. 8-11: with `R_in` only and
`k ≥ 5` robots the block becomes `2, 1, …, 1, 2` and the paper follows the towers at its ends
(rules `Tα`, `Tβ`, `Tγ`, `Tδ`, `T_sgl`, sequences `S^x`).  The paper's proof is a sketch; it was
re-derived and repaired in `proof/datta2013-dense-in-large.md` (15 Nov 2026), which records the
defects found in the sketch (Lemma 3.6's two-step replay, the parity of the peeled towers, the
odd-residual paragraph).  This file is the case split; each case is a proved subtask (79-84).

| source | Lean name | status |
|---|---|---|
| Lemmas 3.5-3.8 (repaired), for `5 ≤ k < n < 2k` | `dense_in_large` | PROVED |
| every inward move `B(b)` available | `DenseInLargeCompress.compress` | PROVED (task 79) |
| first missing inward move `x`, outward move `A(x)` | `DenseInLargeOutward.outward` | PROVED (task 80) |
| no `A(x)`, `k = 2x+1` | `DenseInLargeOneSingleton.oneSingleton` | PROVED (task 81) |
| no `A(x)`, `k ≥ 2x+2`, neither `G(x)` nor `D(x)` | `DenseInLargeFreeze.freeze` | PROVED (task 82) |
| no `A(x)`, `k ≥ 2x+2`, `G(x)` | `DenseInLargePeelTowards.peelTowards` | PROVED (task 83) |
| no `A(x)`, `k ≥ 2x+2`, `D(x)` but not `G(x)` | `DenseInLargePeelAway.peelAway` | PROVED (task 84) |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLarge

open MobilityMatters.Survey.ExplorationLuminous.DattaLower.FairRuns

/-- **Border robots only step in, five or more robots**: the scheduler defeats the rule. -/
theorem dense_in_large (n k : ℕ) (hk : k < n) (hd : n < 2 * k) (h5 : 5 ≤ k)
    (R : ℕ → ℕ → ℕ → Option Bool) (hX : R 1 1 0 = some false) (hY : R 0 1 1 = some true)
    (hM : R 1 1 1 = none) : Defeats n k R := by
  classical
  by_cases hall : ∀ b : ℕ, 1 ≤ b → 2 * b + 1 ≤ k → (R 0 b 1 = some true ∨ R 1 b 0 = some false)
  · exact DenseInLargeCompress.compress n k hk hd h5 R hX hY hM hall
  have hex : ∃ b : ℕ, 1 ≤ b ∧ 2 * b + 1 ≤ k ∧ ¬ (R 0 b 1 = some true ∨ R 1 b 0 = some false) := by
    by_contra hne
    exact hall (fun b hb1 hb2 => by
      by_contra hnb
      exact hne ⟨b, hb1, hb2, hnb⟩)
  let x := Nat.find hex
  have hxs : 1 ≤ x ∧ 2 * x + 1 ≤ k ∧ ¬ (R 0 x 1 = some true ∨ R 1 x 0 = some false) := Nat.find_spec hex
  have hx2 : 2 ≤ x := by
    by_contra h
    have : x = 1 := by omega
    exact hxs.2.2 (by rw [this]; exact Or.inl hY)
  have hlow : ∀ b : ℕ, 1 ≤ b → b < x → (R 0 b 1 = some true ∨ R 1 b 0 = some false) := by
    intro b hb hbx
    by_contra hnb
    exact Nat.find_min hex hbx ⟨hb, by omega, hnb⟩
  by_cases hAx : R 0 x 1 = some false ∨ R 1 x 0 = some true
  · exact DenseInLargeOutward.outward n k hk hd h5 R hX hY hM x hx2 hxs.2.1 hlow hxs.2.2 hAx
  by_cases hk1 : k = 2 * x + 1
  · exact DenseInLargeOneSingleton.oneSingleton n k hk hd h5 R hX hY hM x hx2 hxs.2.1 hlow hxs.2.2 hAx hk1
  have hk2 : 2 * x + 2 ≤ k := by have := hxs.2.1; omega
  by_cases hGx : R x 1 1 = some false ∨ R 1 1 x = some true
  · exact DenseInLargePeelTowards.peelTowards n k hk hd h5 R hX hY hM x hx2 hxs.2.1 hlow hxs.2.2 hAx hk2 hGx
  by_cases hDx : R x 1 1 = some true ∨ R 1 1 x = some false
  · exact DenseInLargePeelAway.peelAway n k hk hd h5 R hX hY hM x hx2 hxs.2.1 hlow hxs.2.2 hAx hk2 hGx hDx
  exact DenseInLargeFreeze.freeze n k hk hd h5 R hX hY hM x hx2 hxs.2.1 hlow hxs.2.2 hAx hk2 hGx hDx

end MobilityMatters.Survey.ExplorationLuminous.DattaLower.DenseInLarge
