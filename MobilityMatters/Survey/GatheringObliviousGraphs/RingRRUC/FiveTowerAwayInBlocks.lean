module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Block traces for the five-ring outward-end branch

| Source | Lean name | Status |
| --- | --- | --- |
| Navarra2025Oblivious, Theorem III.3, p. 5 | `Allowed`, `BlockTrace`, `BlockOrder` | DEFINED |

A block occupies one slot in a cyclic trace. If the slot can be stretched, several
consecutively scheduled robots may take the same move. Before the last one moves,
the only possible change in the occupied set is that the destination has become occupied.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TowerAwayIn

open MobilityMatters.Assemble.ObliviousGraphGathering

/-- The occupied nodes in a block configuration. -/
def nodes {k : ℕ} (c : Fin k → ZMod 5) : Finset (ZMod 5) :=
  Finset.univ.image c

/-- The moves used by the adversary. In the four-node path, the inner robots
either all have an orientation that stays or all can cross the inner edge. -/
def Allowed (cross : Bool) (s : Finset (ZMod 5)) (p q : ZMod 5) : Prop :=
  if s.card = 4 then
    if p + 1 ∉ s then q = p - 1
    else if p - 1 ∉ s then q = p + 1
    else if cross then
      (q = p + 1 ∧ p + 2 ∈ s) ∨ (q = p - 1 ∧ p - 2 ∈ s)
    else q = p
  else if s.card = 3 then
    if ∃ z ∈ s, z + 1 ∈ s ∧ z - 1 ∈ s then
      if p + 1 ∈ s ∧ p - 1 ∈ s then q = p + 1 ∨ q = p - 1
      else (q = p + 1 ∧ p + 1 ∉ s) ∨ (q = p - 1 ∧ p - 1 ∉ s)
    else if p + 1 ∉ s ∧ p - 1 ∉ s then q = p + 1 ∨ q = p - 1
    else q = p
  else False

instance (cross : Bool) (s : Finset (ZMod 5)) (p q : ZMod 5) :
    Decidable (Allowed cross s p q) := by
  unfold Allowed
  infer_instance

/-- A destination described by `Allowed` can be realized by choosing an orientation. -/
def Realizes (alg : RingProgram) (cross : Bool) : Prop :=
  ∀ (c : Fin alg.robots → ZMod 5) j q, Allowed cross (nodes c) (c j) q →
    ∃ o, dest .none alg c o j = q

def slot {m : ℕ} (hm : 0 < m) (t : ℕ) : Fin m :=
  ⟨t % m, Nat.mod_lt t hm⟩

/-- A stretchable slot's destination must still be legal after the first robot moves. -/
def BlockStep {m : ℕ} (cross : Bool) (stretch : Fin m → Bool)
    (j : Fin m) (c d : Fin m → ZMod 5) : Prop :=
  3 ≤ (nodes c).card ∧
    (∀ i, i ≠ j → d i = c i) ∧
    Allowed cross (nodes c) (c j) (d j) ∧
    (stretch j = true → Allowed cross (insert (d j) (nodes c)) (c j) (d j))

instance {m : ℕ} (cross : Bool) (stretch : Fin m → Bool)
    (j : Fin m) (c d : Fin m → ZMod 5) : Decidable (BlockStep cross stretch j c d) := by
  unfold BlockStep
  infer_instance

/-- An infinite trace `p` of block configurations: at every time `t` the block in slot `t % m` makes one legal `BlockStep` from `p t` to `p (t + 1)`, so the slots are scheduled cyclically. -/
def BlockTrace {m : ℕ} (hm : 0 < m) (cross : Bool) (stretch : Fin m → Bool)
    (p : ℕ → Fin m → ZMod 5) : Prop :=
  ∀ t, BlockStep cross stretch (slot hm t) (p t) (p (t + 1))

/-- Index a trace that repeats its final `period` rows forever. -/
def traceIndex (pre period : ℕ) (hp : 0 < period) (t : ℕ) : Fin (pre + period) :=
  if ht : t < pre then ⟨t, by omega⟩
  else ⟨pre + (t - pre) % period, by have := Nat.mod_lt (t - pre) hp; omega⟩

/-- A finite certificate checks the prefix, one period, and the step back to the cycle start. -/
def Certificate {m : ℕ} (hm : 0 < m) (cross : Bool) (stretch : Fin m → Bool)
    (pre period : ℕ) (hp : 0 < period) (rows : Fin (pre + period) → Fin m → ZMod 5) : Prop :=
  ∀ a : Fin (pre + period),
    BlockStep cross stretch (slot hm a.val) (rows a) (rows (traceIndex pre period hp (a.val + 1)))

/-- The number of indices `j` whose entry `c j` equals the node `x`, i.e. how many robots (or blocks) sit at `x` in the configuration `c`. -/
def sizeAt {k : ℕ} (c : Fin k → ZMod 5) (x : ZMod 5) : ℕ :=
  (Finset.univ.filter (fun j => c j = x)).card

/-- Admissible initial node sizes on the five-node ring: at least two robots at node 0, at least one at node 1, at least two at node 3, and none anywhere else. -/
def StartSizes (size : ZMod 5 → ℕ) : Prop :=
  2 ≤ size 0 ∧ 1 ≤ size 1 ∧ 2 ≤ size 3 ∧
    ∀ x, x ≠ 0 → x ≠ 1 → x ≠ 3 → size x = 0

/-- There are enough robots for the slots and a stretchable slot for every excess. -/
def Fits {m : ℕ} (c : Fin m → ZMod 5) (stretch : Fin m → Bool) (size : ZMod 5 → ℕ) : Prop :=
  ∀ x, sizeAt c x ≤ size x ∧
    (sizeAt c x < size x → ∃ j, c j = x ∧ stretch j = true)

/-- A block trace template for `size`: there are a positive number `m` of blocks, a stretch flag per block, and a trace `p` satisfying `BlockTrace` whose first row `p 0` fits the sizes `size` (`Fits`), so each node can be filled with the required number of robots. -/
def Template (cross : Bool) (size : ZMod 5 → ℕ) : Prop :=
  ∃ (m : ℕ) (hm : 0 < m) (stretch : Fin m → Bool) (p : ℕ → Fin m → ZMod 5),
    BlockTrace hm cross stretch p ∧ Fits (p 0) stretch size

/-- The actual cyclic order visits all robots of each block consecutively. -/
structure BlockOrder {k m : ℕ} (s : Fin k → ZMod 5) (c : Fin m → ZMod 5)
    (stretch : Fin m → Bool) where
  perm : Equiv.Perm (Fin k)
  block : Fin k → Fin m
  mono : Monotone block
  onto : Function.Surjective block
  start : ∀ i, s (perm i) = c (block i)
  single : ∀ i j, block i = block j → stretch (block i) = false → i = j

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TowerAwayIn
