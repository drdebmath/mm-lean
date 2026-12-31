module

public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpochParts
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochElection
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochFlood
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochFloodTime

@[expose] public section

/-!
# The build phase of one butterfly guess epoch: leader and tree data (hub task #2443 split)

[Chand2025Butterfly] Thm 3.5 p. 5 (leader and spanning tree), with the size guess `N = 2 ^ j`:
from zero registers at dispersed homes, elect a leader and grow a tree from its home in exactly
`len j ≤ C·(2^j·j) + C` rounds; every agent ends at home with build data satisfying `EpInv`, and
with one common leader once `n ≤ 2 ^ j`.  The triangle build
(`TriangleEpochBuild.exists_buildCert`: `TriangleEpochElection.buildCert_of_globalFlood` with
`TriangleEpochFlood.exists_localFloodCert`) already runs in `(2j+3)(6·2^j+3)+1 = O(2^j·j)`
rounds; its contract only states `O(2^j·j²)`.  Re-prove it with the tight bound (import those
modules and their public lemmas where they fit, copy private ones).

**Proof.**  The rule is the bitwise election `TriangleEpochElection.elRule` over the forest flood
of `TriangleEpochFlood.exists_localFloodCert` (made global by
`TriangleEpochFloodTime.reached_by_deadline`), with the explicit length
`len j = (2j+3)(6·2^j+3)+1` and the constant `C = 8·CF + 64` of
`TriangleEpochElection.buildCert_of_globalFlood`, whose proof is repeated here with the length
exposed; `bLen_le` gives `len j ≤ C·(2^j·j) + C`.

| source | Lean name | status |
|---|---|---|
| Thm 3.5 p. 5, build phase | `exists_bbuildCert` | PROVED |
| tight length bound | `bLen_le` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpochBuild

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleEpochParts
open MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpochParts

/-- The election length `(2j+3)(6·2^j+3)+1` is `O(2^j·j)`. -/
theorem bLen_le (CF j : ℕ) :
    (2 * j + 2 + 1) * (6 * 2 ^ j + 2 + 1) + 1 ≤ (8 * CF + 64) * (2 ^ j * j) + (8 * CF + 64) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · norm_num
  · have hx : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h1 : 2 * j + 2 + 1 ≤ 5 * j := by omega
    have h2 : 6 * 2 ^ j + 2 + 1 ≤ 9 * 2 ^ j := by omega
    have h3 := Nat.mul_le_mul h1 h2
    have h4 : 5 * j * (9 * 2 ^ j) = 45 * (2 ^ j * j) := by ring
    have h5 : 45 * (2 ^ j * j) ≤ (8 * CF + 64) * (2 ^ j * j) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- **The build phase** ([Chand2025Butterfly] Thm 3.5 p. 5): leader election and tree growth for
the guess `N = 2 ^ j` within `len j ≤ C·(2^j·j) + C` rounds. -/
theorem exists_bbuildCert :
    ∃ (rule : ℕ → TRule 1) (len : ℕ → ℕ) (C : ℕ), BBuildCert rule len C := by
  obtain ⟨flood, CF, hFlood⟩ := TriangleEpochFlood.exists_localFloodCert
  have hf : TriangleEpochElection.GlobalFloodCert flood CF := by
    intro j w k R seed hn hhome hstart
    obtain ⟨hBits, hHome, dat, hInv, hData, hKeep, hRoot,
      reach, hSeed, hMono, hStep, hFinish⟩ := hFlood j w k R seed hn hhome hstart
    refine ⟨hBits, hHome, dat, hInv, hData, hKeep, hRoot, ?_⟩
    intro hGuess hSource i
    obtain ⟨s, hs⟩ := hSource
    apply hFinish i
    exact TriangleEpochFloodTime.reached_by_deadline w R.hconn (3 * 2 ^ j)
      reach hMono hStep (Nat.mul_le_mul_left 3 hGuess) (hSeed s hs) (R.pos 0 i)
  refine ⟨fun j => TriangleEpochElection.elRule (flood j) (2 * j + 2) (6 * 2 ^ j + 2 + 1),
    fun j => (2 * j + 2 + 1) * (6 * 2 ^ j + 2 + 1) + 1, 8 * CF + 64, fun j => bLen_le CF j,
    fun j => TriangleEpochElection.elLen_le CF j, ?_⟩
  intro j w k R hn hbij hzero
  exact TriangleEpochElection.elCore rfl rfl R hn hzero (fun m s =>
    hf j w k (TriangleEpochElection.elFlood R (flood j) (2 * j + 2) m s)
      (TriangleEpochElection.elSeedOf R (2 * j + 2) m s) hn hbij (fun _ => rfl))

end MobilityMatters.Survey.SubgraphCountingAgents.ButterflyEpochBuild
