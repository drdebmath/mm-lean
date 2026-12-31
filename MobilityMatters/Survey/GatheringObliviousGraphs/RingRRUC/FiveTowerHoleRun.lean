module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Fixed-order continuation on the five-ring

| Source | Lean declarations | Status |
| --- | --- | --- |
| Navarra2025Oblivious, Theorem III.3, p. 5, omitted tower placement | `TowerHole` prefix and sweep interfaces | DEFINED |

The prefix keeps the original cyclic order and ends at full occupancy.
If the full view moves, the next robot starts a block in decreasing node order.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TowerHole

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

abbrev Config (alg : RingProgram) := Fin alg.robots → ZMod 5

/-- Node `p` of the five-ring is occupied in configuration `c`: some robot sits on it. -/
def Occupied {alg : RingProgram} (c : Config alg) (p : ZMod 5) : Prop :=
  ∃ j, c j = p

def Hole {alg : RingProgram} (c : Config alg) (h : ZMod 5) : Prop :=
  ∀ p, Occupied c p ↔ p ≠ h

/-- The occupied nodes of `c` are exactly `a`, `b` and `d`; every other node is empty. -/
def Three {alg : RingProgram} (c : Config alg) (a b d : ZMod 5) : Prop :=
  ∀ p, Occupied c p ↔ p = a ∨ p = b ∨ p = d

/-- The start shape: nodes `0`, `1`, `3` are occupied, and nodes `0` and `3` each carry a tower (at least two distinct robots). -/
def Start {alg : RingProgram} (c : Config alg) : Prop :=
  Three c 0 1 3 ∧
    (∃ i j, i ≠ j ∧ c i = 0 ∧ c j = 0) ∧
    (∃ i j, i ≠ j ∧ c i = 3 ∧ c j = 3)

/-- Robot `j` can move to `d` in `c`: some view `o` makes the algorithm's destination for `j` (with no fault) equal `d`. -/
def Legal (alg : RingProgram) (c : Config alg) (j : Fin alg.robots) (d : ZMod 5) : Prop :=
  ∃ o, dest .none alg c o j = d

/-- The destinations needed by the prefixes and the sweep. -/
structure Moves (alg : RingProgram) (moving : Prop) : Prop where
  first : ∀ c j, Three (alg := alg) c 0 1 3 → c j = 3 → Legal alg c j 2
  outward : ∀ c j, Three (alg := alg) c 1 2 3 → c j = 1 → Legal alg c j 0
  endNode : ∀ c j h, Hole (alg := alg) c h → (h = c j + 1 ∨ h = c j - 1) →
    ∀ d, (d = c j + 1 ∨ d = c j - 1) → Legal alg c j d
  full : moving → ∀ c, Function.Surjective c → ∀ j d,
    (d = c j + 1 ∨ d = c j - 1) → Legal alg c j d

/-- The robot activated at time `t` under the fixed cyclic order `π`: the one at position `t % k`. -/
def active {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) : Fin k :=
  π ⟨t % k, Nat.mod_lt _ hk⟩

/-- At time `T`, the next complete traversal visits nonempty node blocks in decreasing order. -/
def Ready {alg : RingProgram} (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots))
    (T : ℕ) (c : Config alg) : Prop :=
  ∃ (b : ZMod 5) (r : Fin alg.robots → Fin 5),
    Monotone r ∧ Function.Surjective r ∧
      ∀ i : Fin alg.robots, c (active hk π (T + i.val)) = b - (r i).val

/-- The prefix can stop at any full state if the full view stays. -/
structure Prefix (alg : RingProgram) (moving : Prop) (hk : 0 < alg.robots)
    (c : Config alg) where
  order : Equiv.Perm (Fin alg.robots)
  stop : ℕ
  pos : ℕ → Config alg
  start_eq : pos 0 = c
  step : ∀ t, t < stop → ∃ d, Legal alg (pos t) (active hk order t) d ∧
    pos (t + 1) = Function.update (pos t) (active hk order t) d
  safe : ∀ t, t ≤ stop → ¬ Gathered (pos t)
  full : Function.Surjective (pos stop)
  ready : moving → Ready (alg := alg) hk order stop (pos stop)

/-- Time in a suffix starts at zero; activations keep their phase in the original order. -/
structure Suffix (alg : RingProgram) (hk : 0 < alg.robots)
    (π : Equiv.Perm (Fin alg.robots)) (T : ℕ) (c : Config alg) where
  pos : ℕ → Config alg
  start_eq : pos 0 = c
  step : ∀ t, ∃ d, Legal alg (pos t) (active hk π (T + t)) d ∧
    pos (t + 1) = Function.update (pos t) (active hk π (T + t)) d
  safe : ∀ t, ¬ Gathered (pos t)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TowerHole
