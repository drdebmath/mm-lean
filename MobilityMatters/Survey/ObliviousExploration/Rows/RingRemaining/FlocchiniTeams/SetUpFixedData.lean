module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules

@[expose] public section

/-!
# Progress at fixed interdistance

The Set-Up progress conditions for [Flocchini2013Ring], Lemmas 3.1–3.5, pp. 10–13, in the
atomic-round model. A block has a size of one at an isolated robot.

| Source | Lean | Status |
|---|---|---|
| Set-Up runs at fixed interdistance | `FixedSetupRound` | DEFINED |
| Isolated robots walk toward the largest eligible blocks | `FixedSetupAProgress` | DEFINED |
| Type B leads to growth among blocks above the minimum size | `FixedSetupTransfer` | DEFINED |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

open MobilityMatters.Assemble.GraphRobots

/-- The block size at a labelled robot in a tower-free configuration. -/
def fixedBlockSize {n k : ℕ} (c : Fin k → ZMod n) (i : Fin k) : ℕ :=
  bsize n (cfgOf c) ((occ n (cfgOf c)).idxOf (c i).val)

/-- The same candidates as in `playersA`, before the priorities are applied. -/
def fixedACandidates (n : ℕ) (g : ℕ → ℕ) : List (ℕ × ℕ × ℕ) :=
  ((robots n g).filter (isolated n g)).flatMap (nbIso n g)

/-- The largest size of a block neighbouring an isolated robot. -/
def fixedATargetSize (n : ℕ) (g : ℕ → ℕ) : ℕ :=
  ((fixedACandidates n g).map (·.1)).foldr max 0

/-- The shortest distance to an eligible block of largest size. -/
def fixedATargetGap (n : ℕ) (g : ℕ → ℕ) : ℕ :=
  (((fixedACandidates n g).filter fun q => q.1 == fixedATargetSize n g).map
    (·.2.1)).foldr min n

/-- An atomic round that preserves tower-freeness and interdistance. -/
structure FixedSetupRound (n k : ℕ) (c c' : Fin k → ZMod n) : Prop where
  step : Step (program k) n c c'
  free : ∀ x < n, cfgOf c x ≤ 1
  freeNext : ∀ x < n, cfgOf c' x ≤ 1
  sameDistance : dmin n (cfgOf c') = dmin n (cfgOf c)

/-- An actual type A move never decreases any robot’s block size. A robot either joins a block,
or the best distance decreases at the same target size. -/
structure FixedSetupAProgress {n k : ℕ} (c c' : Fin k → ZMod n) : Prop where
  sizes : ∀ i, fixedBlockSize c i ≤ fixedBlockSize c' i
  progress :
    (∃ i, fixedBlockSize c i = 1 ∧ max 1 (fixedATargetSize n (cfgOf c)) < fixedBlockSize c' i) ∨
    ((∀ i, fixedBlockSize c' i = fixedBlockSize c i) ∧
      kind n (cfgOf c') = .A ∧
      fixedATargetSize n (cfgOf c') = fixedATargetSize n (cfgOf c) ∧
      fixedATargetGap n (cfgOf c') < fixedATargetGap n (cfgOf c))

/-- Larger blocks retain their robots. A robot from the smaller blocks either joins a larger
one already or type A has an eligible destination of size at least the threshold. -/
def FixedSetupTransfer {n k : ℕ} (s : ℕ) (c c' : Fin k → ZMod n) : Prop :=
  1 ≤ s ∧
    (∀ i, s < fixedBlockSize c i → fixedBlockSize c i ≤ fixedBlockSize c' i) ∧
    ((∃ i, fixedBlockSize c i ≤ s ∧ s < fixedBlockSize c' i) ∨
      (kind n (cfgOf c') = .A ∧ s ≤ fixedATargetSize n (cfgOf c')))

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
