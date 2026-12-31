module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.HypercubeRr
public import MobilityMatters.Formalization.Claims.GatheringObliviousGraphs.HypercubeRr

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path of `Q₄` is gatherable (refutation)

Source: [Cicerone2025Gathering] Theorem 3 p.7 and Corollary 1 p.8 (every algorithm must reach an
empty node with all robots on its neighbours, and then a three-node path `P₃`; "when the graph is a
hypercube, all P3 are equivalent", so every `P₃` occupancy of `Q_d` is ungatherable under RR).
User decision of 10 Dec 2026 (hub task #773): stay true to the paper's model and record the
refutation.

| source | Lean name | status |
|---|---|---|
| (counterexample) a rule of `Q₄` | `u4` | DEFINED |
| (counterexample) `u4` gathers every placement of the `P₃` occupancy `{e₀, 0, e₁}` of `Q₄`, under every round-robin order and every frame | `u4_solves_all_p3` | PROVED |
| the occupancy `{e₀, 0, e₁}` is in `U_H` | `p3Start4_unsolvable` | PROVED |
| [Cicerone2025Gathering] Corollary 1 p.8 as the generated row `obligation_lb_Cicerone2025Gathering_hypercube_rr_0` (index `⟨4, {e₀, 0, e₁}⟩` of `occClass_hypercube_rr`) | `refute_obligation_lb_0` | NEGATION PROVED |

The rule `u4 : HRule` reads only the 0/1 occupancy view in the robot's frame (no multiplicity
detection; anonymous, oblivious, deterministic, homogeneous, silent robots) and gathers every
placement `c : Fin k → (Fin 4 → Bool)` (`k ≥ 1`) whose occupied nodes are exactly `{e₀, 0, e₁}`,
under every round-robin schedule (`RoundRobin`: a fixed cyclic order, [Cicerone2025Gathering] p.3)
and every adversarial frame sequence `z ↦ p ⊕ π z`.

**Where the source's argument fails.** The proof of Theorem 3 lets the adversary choose which
robot moves next in the middle of the run (it keeps the robots away from gathering by activating a
robot of its choice at each step).  Under RR ([Cicerone2025Gathering] p.3: "Robots are activated
one at time ... In the subsequent k rounds, all the robots are again activated in the same
order") the order is fixed once for the whole run, and the adversary may not pick the moving robot
mid-run; with that order fixed, `u4` gathers every placement of the `P₃` on `Q₄`.  `P₂` and the full
cube stay ungatherable for every `d` (Theorem 1), and `P₃` stays ungatherable on `Q₂`, `Q₃`.

Imports: the variant's model, assumptions and claims files only.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeP3Refute

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## 1. Bitmask encoding of `Q₄` (`Fin 4 → Bool ≃ Fin 16`) -/

/-- Vertices of the 4-dimensional hypercube `Q₄`, as Boolean coordinate functions: `w i` is the `i`-th coordinate of `w`, for `i : Fin 4`. Encoded as a number in `Fin 16` by `toN` and decoded by `ofN`. -/
abbrev W4 := Fin 4 → Bool

/-- Encode a `Q4` vertex `w : W4` as a number in `Fin 16`: bit `i` of `w` contributes `2^i`, so the result is the usual binary number with coordinates `0, 1, 2, 3` weighted `1, 2, 4, 8`. -/
def toN (w : W4) : Fin 16 :=
  ⟨(if w 0 then 1 else 0) + (if w 1 then 2 else 0) +
   (if w 2 then 4 else 0) + (if w 3 then 8 else 0), by
    cases w 0 <;> cases w 1 <;> cases w 2 <;> cases w 3 <;> decide⟩

/-- Decode a number `x : Fin 16` as a `Q4` vertex: coordinate `i` is the `i`-th binary bit of `x.val`. -/
def ofN (x : Fin 16) : W4 := fun i => x.val.testBit i.val

/-- Encoding the decoding of `x` recovers `x`: `toN` is a left inverse of `ofN`. -/
theorem toN_ofN (x : Fin 16) : toN (ofN x) = x := by
  revert x; decide

/-- Decoding the encoding of `w` recovers `w`: `ofN` is a left inverse of `toN`, so the two encodings are inverse bijections. -/
theorem ofN_toN (w : W4) : ofN (toN w) = w := by
  funext i
  cases h0 : w 0 <;> cases h1 : w 1 <;> cases h2 : w 2 <;> cases h3 : w 3 <;>
    fin_cases i <;> simp [toN, ofN, h0, h1, h2, h3] <;> decide

/-- If two vertices `w1` and `w2` have the same encoding, then they are equal; injectivity follows from `ofN_toN`. -/
theorem toN_inj {w₁ w₂ : W4} (h : toN w₁ = toN w₂) : w₁ = w₂ := by
  rw [← ofN_toN w₁, ← ofN_toN w₂, h]

/-- If two numbers `x1` and `x2` decode to the same vertex, then they are equal; injectivity follows from `toN_ofN`. -/
theorem ofN_inj {x₁ x₂ : Fin 16} (h : ofN x₁ = ofN x₂) : x₁ = x₂ := by
  rw [← toN_ofN x₁, ← toN_ofN x₂, h]

/-- Bitwise XOR of the underlying natural numbers of `x` and `y`, staying in `Fin 16`. -/
def xorN (x y : Fin 16) : Fin 16 :=
  ⟨x.val ^^^ y.val, by
    have hx := x.isLt; have hy := y.isLt
    revert hx hy; generalize x.val = a; generalize y.val = b
    intro ha hb
    interval_cases a <;> interval_cases b <;> decide⟩

/-- Flip bit `i` of `x`, i.e. XOR `x` with the one-hot number `2^i`. -/
def flipN (x : Fin 16) (i : Fin 4) : Fin 16 :=
  xorN x ⟨1 <<< i.val, by fin_cases i <;> decide⟩

/-- The encoding of the pointwise XOR of two vertices is the bitwise XOR `xorN` of their encodings. -/
theorem toN_xor (x y : W4) : toN (fun i => xor (x i) (y i)) = xorN (toN x) (toN y) := by
  have hx := ofN_toN x; have hy := ofN_toN y
  rw [← hx, ← hy]
  generalize toN x = a; generalize toN y = b
  revert a b; decide

/-- The vertex `unitW j` (only coordinate `j` set) encodes as the one-hot number `2^j`. -/
theorem toN_unitW (j : Fin 4) : toN (unitW j) = ⟨1 <<< j.val, by fin_cases j <;> decide⟩ := by
  fin_cases j <;> decide

/-- Evaluate a coordinate tuple `p = (p1, p2, p3, p4)` at coordinate `i : Fin 4`, returning `p`'s `i`-th component. -/
def applyPerm4 (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) (i : Fin 4) : Fin 4 :=
  match i with
  | ⟨0, _⟩ => p.1
  | ⟨1, _⟩ => p.2.1
  | ⟨2, _⟩ => p.2.2.1
  | ⟨3, _⟩ => p.2.2.2

/-- Pack a permutation `pi` of `Fin 4` as the tuple `(pi 0, pi 1, pi 2, pi 3)` of its values at the four coordinates. -/
def permTuple (π : Equiv.Perm (Fin 4)) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  (π 0, π 1, π 2, π 3)

/-- Evaluating the packed tuple of `π` at `i` recovers `π i`: `applyPerm4` and `permTuple` are inverse on permutations of `Fin 4`. No hypothesis is needed beyond `π` being a permutation. -/
theorem applyPerm4_permTuple (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    applyPerm4 (permTuple π) i = π i := by
  fin_cases i <;> rfl

/-- Apply `(v, p)` to `z : Fin 16`: bit `p i` of the image gets bit `i` of `z`, XORed with `v`. -/
def frameT (v : Fin 16) (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) (z : Fin 16) : Fin 16 :=
  let b0 := if z.val.testBit 0 then (1 <<< p.1.val) else 0
  let b1 := if z.val.testBit 1 then (1 <<< p.2.1.val) else 0
  let b2 := if z.val.testBit 2 then (1 <<< p.2.2.1.val) else 0
  let b3 := if z.val.testBit 3 then (1 <<< p.2.2.2.val) else 0
  xorN v ⟨(b0 ||| b1 ||| b2 ||| b3) % 16, Nat.mod_lt _ (by decide)⟩

/-- The numeric frame `frameT v (permTuple π) z` is the encoding `toN` of the word frame `hframe (ofN v) π (ofN z)`: bit `π i` of the image is bit `i` of `z`, XORed with `v`, matching `hframe`'s `p i ⊕ z (π.symm i)`. -/
theorem frameT_eq_toN_hframe (v : Fin 16) (π : Equiv.Perm (Fin 4)) (z : Fin 16) :
    frameT v (permTuple π) z = toN (hframe (ofN v) π (ofN z)) := by
  apply ofN_inj
  rw [ofN_toN]
  funext i
  have hmem : ∀ (a b c d : Fin 4), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∀ (v z : Fin 16) (i : Fin 4),
      ofN (frameT v (a, b, c, d) z) i =
        xor (ofN v i)
          (if i = a then ofN z 0 else if i = b then ofN z 1
           else if i = c then ofN z 2 else ofN z 3) := by
    decide
  have hab : π 0 ≠ π 1 := fun h => by have := π.injective h; contradiction
  have hac : π 0 ≠ π 2 := fun h => by have := π.injective h; contradiction
  have had : π 0 ≠ π 3 := fun h => by have := π.injective h; contradiction
  have hbc : π 1 ≠ π 2 := fun h => by have := π.injective h; contradiction
  have hbd : π 1 ≠ π 3 := fun h => by have := π.injective h; contradiction
  have hcd : π 2 ≠ π 3 := fun h => by have := π.injective h; contradiction
  dsimp only [permTuple]
  rw [hmem (π 0) (π 1) (π 2) (π 3) hab hac had hbc hbd hcd v z i]
  simp only [hframe]
  congr 1
  rcases eq_or_ne (π.symm i) 0 with h0 | h0
  · have hi : i = π 0 := (Equiv.symm_apply_eq π).mp h0
    simp [hi]
  · rcases eq_or_ne (π.symm i) 1 with h1 | h1
    · have hi : i = π 1 := (Equiv.symm_apply_eq π).mp h1
      simp [hi, hab.symm]
    · rcases eq_or_ne (π.symm i) 2 with h2 | h2
      · have hi : i = π 2 := (Equiv.symm_apply_eq π).mp h2
        simp [hi, hac.symm, hbc.symm]
      · have h3 : π.symm i = 3 :=
          (by decide : ∀ q : Fin 4, q ≠ 0 → q ≠ 1 → q ≠ 2 → q = 3) _ h0 h1 h2
        have hi : i = π 3 := (Equiv.symm_apply_eq π).mp h3
        simp [hi, had.symm, hbd.symm, hcd.symm]

/-- Composing frames: viewing `z` through `π` from the node `hframe v σ u0` is the same as first viewing `z` through the relative permutation `σ.symm * π` from `u0`, then through `σ` from `v`. The permutations compose contravariantly, hence `σ.symm`. -/
theorem hframe_comp_symm (v u0 z : W4) (σ π : Equiv.Perm (Fin 4)) :
    hframe (hframe v σ u0) π z = hframe v σ (hframe u0 (σ.symm * π) z) := by
  funext i
  have hs : (σ.symm * π).symm (σ.symm i) = π.symm i := by
    change (π.symm * σ) (σ.symm i) = π.symm i
    simp [Equiv.Perm.mul_apply]
  simp only [hframe, hs, Bool.xor_assoc]

/-- For every base word `v` and permutation `σ`, the frame map `hframe v σ` is injective: XORing with `v` and permuting coordinates are both reversible, so distinct words have distinct framed images. -/
theorem hframe_inj4 (v : W4) (σ : Equiv.Perm (Fin 4)) : Function.Injective (hframe v σ) := by
  intro x y h
  funext i
  have hi := congrFun h (σ i)
  simp only [hframe, Equiv.symm_apply_apply] at hi
  cases hv : v (σ i) <;> cases hx : x i <;> cases hy : y i <;> simp_all

/-- Destination form of `hframe_comp_symm`: the node reached by answering `a` (in frame `π`) from `hframe v σ u0` is the `σ`-frame from `v` of the node reached by answering `a` (in the relative frame `σ.symm * π`) from `u0`; for `a = none` both sides stay at the respective base node. -/
theorem hdest_comp_symm (v u0 : W4) (σ π : Equiv.Perm (Fin 4)) (a : Option (Fin 4)) :
    hdest (hframe v σ u0) π a = hframe v σ (hdest u0 (σ.symm * π) a) := by
  cases a with
  | none => rfl
  | some j => exact hframe_comp_symm v u0 (unitW j) σ π

/-- Numeric destination: from `u0`, `none` stays at `u0`, and `some j` flips bit `applyPerm4 p j` of `u0` (the coordinate `j` of the frame tuple `p`), i.e. the numeric analogue of `hdest`. -/
def destT (u0 : Fin 16) (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Option (Fin 4) → Fin 16
  | none => u0
  | some j => flipN u0 (applyPerm4 p j)

/-- The numeric destination `destT u0 (permTuple π) a` is the encoding `toN` of the word destination `hdest (ofN u0) π a`: `none` encodes the base node, and `some j` flips the `π j`-th bit. -/
theorem destT_eq_toN_hdest (u0 : Fin 16) (π : Equiv.Perm (Fin 4)) (a : Option (Fin 4)) :
    destT u0 (permTuple π) a = toN (hdest (ofN u0) π a) := by
  cases a with
  | none => simp [destT, hdest, toN_ofN]
  | some j =>
    have h1 : hdest (ofN u0) π (some j) = hframe (ofN u0) π (ofN (toN (unitW j))) := by
      simp [hdest, ofN_toN]
    rw [h1, ← frameT_eq_toN_hframe, toN_unitW]
    simp only [destT, applyPerm4_permTuple]
    have h2 : ∀ (u0 : Fin 16) (a b c d j : Fin 4),
        flipN u0 (applyPerm4 (a, b, c, d) j) =
        frameT u0 (a, b, c, d) ⟨1 <<< j.val, by fin_cases j <;> decide⟩ := by
      decide
    have h3 := h2 u0 (π 0) (π 1) (π 2) (π 3) j
    have h4 : applyPerm4 (π 0, π 1, π 2, π 3) j = π j := applyPerm4_permTuple π j
    rw [h4] at h3
    exact h3

/-! ## 2. The 15-shape `Q₄` rule `u4 : HRule` -/

/-- The number of set bits among bits `0, 1, 2, 3` of `x` (bits above `3` are ignored), i.e. the Hamming weight of the low four bits. -/
def pc4 (x : Nat) : Nat :=
  (if x.testBit 0 then 1 else 0) + (if x.testBit 1 then 1 else 0) +
  (if x.testBit 2 then 1 else 0) + (if x.testBit 3 then 1 else 0)

/-- Hamming distance between `x` and `y` in `Q₄`: the number of coordinates where their bit encodings differ, counted by `pc4` of the bitwise XOR of their values. -/
def dist4 (x y : Fin 16) : Nat := pc4 (x.val ^^^ y.val)

/-- Membership of `x` in the mask `m`: whether bit `x.val` of `m` is set. -/
def hasBit (m : Nat) (x : Fin 16) : Bool := m.testBit x.val

/-- The occupancy mask of the list `xs`: the bitwise OR of the one-hot numbers `1 <<< x.val` for `x ∈ xs`, starting from `0`. -/
def mkMask (xs : List (Fin 16)) : Nat :=
  xs.foldl (fun acc x => acc ||| (1 <<< x.val)) 0

/-- The number of occupied nodes in the mask `m`: how many `x : Fin 16` have `hasBit m x` true. -/
def cardM (m : Nat) : Nat :=
  (List.finRange 16).countP (fun x => hasBit m x)

/-- The number of occupied nodes `y` in the mask `m` at Hamming distance exactly `d` from `x`, where occupancy is `hasBit m y` and distance is `dist4 x y`. -/
def cntDM (m : Nat) (x : Fin 16) (d : Nat) : Nat :=
  (List.finRange 16).countP (fun y => hasBit m y && decide (dist4 x y = d))

/-- The total number of occupied pairs `(x, y)` in the mask `m` whose Hamming distance is exactly `d`: it sums `cntDM m x d` over the occupied nodes `x` of `m`. -/
def cntPM (m : Nat) (d : Nat) : Nat :=
  (List.finRange 16).foldl (fun acc x =>
    if hasBit m x then acc + cntDM m x d else acc) 0

/-- The shape of the profile `profM m x` of a mask `m` seen from a node `x`: the first component is the number of occupied nodes (`cardM m`), the second tuple holds the numbers of occupied nodes at distances `1, 2, 3, 4` from `x` (`cntDM m x d`), and the third tuple holds the total occupied-pair distance counts for distances `1, 2, 3, 4` (`cntPM m d`). -/
abbrev Prof4 := Nat × (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat)

/-- The profile of the mask `m` seen from the node `x`: the number of occupied nodes (`cardM m`), the numbers of occupied nodes at distances `1, 2, 3, 4` from `x` (`cntDM m x d`), and the total occupied-pair distance counts for distances `1, 2, 3, 4` (`cntPM m d`). -/
def profM (m : Nat) (x : Fin 16) : Prof4 :=
  (cardM m,
   (cntDM m x 1, cntDM m x 2, cntDM m x 3, cntDM m x 4),
   (cntPM m 1, cntPM m 2, cntPM m 3, cntPM m 4))

/-- The number of occupied nodes `y` in the mask `m` whose `i`-th bit differs from the `i`-th bit of `x`. -/
def cbM (m : Nat) (x : Fin 16) (i : Fin 4) : Nat :=
  (List.finRange 16).countP (fun y => hasBit m y && (y.val.testBit i.val != x.val.testBit i.val))

/-- The first index among `0, 1, 2, 3`, in that order, at which `P` holds, or `none` if `P` holds at none of them. -/
def firstFin4 (P : Fin 4 → Bool) : Option (Fin 4) :=
  if P 0 then some 0
  else if P 1 then some 1
  else if P 2 then some 2
  else if P 3 then some 3
  else none

/-- The 15 canonical masks of `Q₄`. -/
def mP3     : Nat := mkMask [0, 1, 2]
/-- The occupancy mask of the four nodes `0, 1, 2, 4` of `Q₄`, in the current frame. -/
def mClaw   : Nat := mkMask [0, 1, 2, 4]
/-- The occupancy mask of the three nodes `1, 2, 4` of `Q₄`, in the current frame. -/
def mL      : Nat := mkMask [1, 2, 4]
/-- The occupancy mask of the three nodes `2, 4, 9` of `Q₄`, in the current frame. -/
def mT233   : Nat := mkMask [2, 4, 9]
/-- The occupancy mask of the four nodes `0, 2, 4, 15` of `Q₄`, in the current frame. -/
def mT233w  : Nat := mkMask [0, 2, 4, 15]
/-- The occupancy mask of the three nodes `0, 2, 15` of `Q₄`, in the current frame. -/
def mT134   : Nat := mkMask [0, 2, 15]
/-- The occupancy mask of the four nodes `1, 2, 4, 9` of `Q₄`, in the current frame. -/
def mLdup   : Nat := mkMask [1, 2, 4, 9]
/-- The occupancy mask of the five nodes `0, 1, 2, 4, 9` of `Q₄`, in the current frame. -/
def mLdup0  : Nat := mkMask [0, 1, 2, 4, 9]
/-- The occupancy mask of the four nodes `0, 2, 4, 9` of `Q₄`, in the current frame. -/
def mA0     : Nat := mkMask [0, 2, 4, 9]
/-- The occupancy mask of the four nodes `0, 2, 4, 11` of `Q₄`, in the current frame. -/
def mA1     : Nat := mkMask [0, 2, 4, 11]
/-- The occupancy mask of the two nodes `0, 15` of `Q₄`, at Hamming distance `4` from each other, in the current frame. -/
def mPair4  : Nat := mkMask [0, 15]
/-- The occupancy mask of the two nodes `0, 7` of `Q₄`, at Hamming distance `3` from each other, in the current frame. -/
def mPair3  : Nat := mkMask [0, 7]
/-- The occupancy mask of the three nodes `0, 1, 7` of `Q₄`, in the current frame. -/
def mHook   : Nat := mkMask [0, 1, 7]
/-- The occupancy mask of the two nodes `0, 3` of `Q₄`, at Hamming distance `2` from each other, in the current frame. -/
def mPair2  : Nat := mkMask [0, 3]
/-- The occupancy mask of the two nodes `0, 1` of `Q₄`, at Hamming distance `1` from each other, in the current frame. -/
def mPair1  : Nat := mkMask [0, 1]

/-- Action codes for `u4` at local origin `0`:
  0: stay
  1: move to an occupied neighbor (`nbr`)
  2: flip a fresh coordinate (`cbM = 0`)
  3: `T233` leaf (`to_w4`: neighbor at dist 4 from dist-3 node and dist 1 from dist-2 node)
  4: `L_dup` base (`to_0_c`: neighbor at dist 1 from all dist-2 nodes)
  5: `L_dup0` base (`to_0_5`: occupied neighbor having 3 occupied neighbors in `m`)
  6: `A0` beacon (`a0_step`: flip bit moving to dist 3 from dist-2 node and dist 2 from some dist-3 node)
  7: `A1` beacon (`a1_step`: flip bit moving to dist 4 from dist-3 node and dist 3 from dist-4 node)
  8: `Pair4` toward dist-4 node
  9: `Pair3` toward dist-3 node
  10: `Pair2` toward dist-2 node -/
def u4Act (pr : Prof4) : Nat :=
  if pr == profM mClaw 0 || pr == profM mT233w 2 || pr == profM mT134 2 ||
     pr == profM mHook 0 || pr == profM mPair1 0 then 1
  else if pr == profM mP3 0 || pr == profM mL 1 then 2
  else if pr == profM mT233 2 then 3
  else if pr == profM mLdup 1 then 4
  else if pr == profM mLdup0 1 then 5
  else if pr == profM mA0 9 then 6
  else if pr == profM mA1 11 then 7
  else if pr == profM mPair4 0 then 8
  else if pr == profM mPair3 0 then 9
  else if pr == profM mPair2 0 then 10
  else 0

/-- The move of `u4` from the local origin `0` for the occupancy mask `m`: dispatch on the action code `u4Act (profM m 0)`, and for codes `1` through `10` return the first coordinate `i` (in the order `0, 1, 2, 3`) satisfying the distance or occupancy predicate for that code, via `firstFin4`; any other code gives `none`, i.e. stay. -/
def u4OnMask (m : Nat) : Option (Fin 4) :=
  match u4Act (profM m 0) with
  | 1 => firstFin4 (fun i => hasBit m (flipN 0 i))
  | 2 => firstFin4 (fun i => decide (cbM m 0 i = 0))
  | 3 => firstFin4 (fun i =>
      (List.finRange 16).any (fun y3 => hasBit m y3 && decide (dist4 0 y3 = 3) &&
        decide (dist4 (flipN 0 i) y3 = 4)) &&
      (List.finRange 16).any (fun y2 => hasBit m y2 && decide (dist4 0 y2 = 2) &&
        decide (dist4 (flipN 0 i) y2 = 1)))
  | 4 => firstFin4 (fun i =>
      (List.finRange 16).all (fun y => !(hasBit m y && decide (dist4 0 y = 2)) ||
        decide (dist4 (flipN 0 i) y = 1)))
  | 5 => firstFin4 (fun i =>
      hasBit m (flipN 0 i) && decide (cntDM m (flipN 0 i) 1 = 3))
  | 6 => firstFin4 (fun i =>
      (List.finRange 16).any (fun y0 => hasBit m y0 && decide (dist4 0 y0 = 2) &&
        decide (dist4 (flipN 0 i) y0 = 3)) &&
      (List.finRange 16).any (fun y3 => hasBit m y3 && decide (dist4 0 y3 = 3) &&
        decide (dist4 (flipN 0 i) y3 = 2)))
  | 7 => firstFin4 (fun i =>
      (List.finRange 16).any (fun y0 => hasBit m y0 && decide (dist4 0 y0 = 3) &&
        decide (dist4 (flipN 0 i) y0 = 4)) &&
      (List.finRange 16).any (fun y4 => hasBit m y4 && decide (dist4 0 y4 = 4) &&
        decide (dist4 (flipN 0 i) y4 = 3)))
  | 8 => firstFin4 (fun i =>
      (List.finRange 16).any (fun y => hasBit m y && decide (dist4 0 y = 4) && y.val.testBit i.val))
  | 9 => firstFin4 (fun i =>
      (List.finRange 16).any (fun y => hasBit m y && decide (dist4 0 y = 3) && y.val.testBit i.val))
  | 10 => firstFin4 (fun i =>
      (List.finRange 16).any (fun y => hasBit m y && decide (dist4 0 y = 2) && y.val.testBit i.val))
  | _ => none

/-- The occupancy mask of the view `v : W₄ → Nat`: bit `x.val` is set exactly when `v (ofN x) ≠ 0`, so only whether a node is occupied matters, not how many robots are on it. -/
def viewMask (v : W4 → Nat) : Nat :=
  (List.finRange 16).foldl (fun acc x => if v (ofN x) ≠ 0 then acc ||| (1 <<< x.val) else acc) 0

/-- The counterexample rule `u4 : HRule` for `Q₄`: only in dimension `d = 4` does it move, answering with `u4OnMask` applied to the occupancy mask `viewMask` of the view (reindexed through `Fin.cast` for the equality `h : d = 4`); in every other dimension it answers `none`. -/
def u4 : HRule where
  move d v :=
    if h : d = 4 then
      (u4OnMask (viewMask (fun z => v (fun i => z (Fin.cast h i))))).map (Fin.cast h.symm)
    else none

/-- At dimension `4`, the move of `u4` on a view `v` is exactly `u4OnMask (viewMask v)`, with no remaining cast: the `Fin.cast` through `h : 4 = 4` is the identity. -/
theorem u4_move_4 (v : W4 → Nat) : u4.move 4 v = u4OnMask (viewMask v) := by
  simp [u4]

/-! ## 3. Master equivariance bridge: check all 24 frames by `decide`! -/

/-- Local view mask of a robot at `u0` in canonical mask `C` under frame tuple `p`. -/
def localMaskT (C : Nat) (u0 : Fin 16) (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Nat :=
  (List.finRange 16).foldl (fun acc z =>
    if hasBit C (frameT u0 p z) then acc ||| (1 <<< z.val) else acc) 0

/-- Whether the four components of the coordinate tuple `p` are pairwise distinct: `true` exactly when all six inequalities between distinct components hold, i.e. when `p` lists each element of `Fin 4` once. -/
def isPerm4 (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Bool :=
  decide (p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧
          p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2)

/-- The packed tuple `(π 0, π 1, π 2, π 3)` of a permutation `π` of `Fin 4` has pairwise distinct components, since `π` is injective; hence `isPerm4 (permTuple π)` holds. No hypothesis is needed beyond `π` being a permutation. -/
theorem isPerm4_permTuple (π : Equiv.Perm (Fin 4)) : isPerm4 (permTuple π) = true := by
  rw [isPerm4, permTuple, decide_eq_true_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> exact absurd (π.injective h) (by decide)

/-- Check that for EVERY coordinate frame `p ∈ S₄`, `u4` sends `u0` in mask `C` into `T`. -/
def checkDest (C : Nat) (u0 : Fin 16) (T : List (Fin 16)) : Bool :=
  (List.finRange 4).all fun a =>
  (List.finRange 4).all fun b =>
  (List.finRange 4).all fun c =>
  (List.finRange 4).all fun d =>
    let p := (a, b, c, d)
    !isPerm4 p || (destT u0 p (u4OnMask (localMaskT C u0 p)) ∈ T)

/-- Soundness of the finite certificate `checkDest`: if `checkDest C u0 T` holds (the checked destination lies in `T` for every permutation frame), then for the given permutation `τ` the numeric destination `destT u0 (permTuple τ) (u4OnMask (localMaskT C u0 (permTuple τ)))` lies in `T`. -/
theorem checkDest_sound {C : Nat} {u0 : Fin 16} {T : List (Fin 16)}
    (h : checkDest C u0 T = true) (τ : Equiv.Perm (Fin 4)) :
    destT u0 (permTuple τ) (u4OnMask (localMaskT C u0 (permTuple τ))) ∈ T := by
  simp only [checkDest, List.all_eq_true, List.mem_finRange, true_implies] at h
  have h1 := h (τ 0) (τ 1) (τ 2) (τ 3)
  have hp : isPerm4 (permTuple τ) = true := isPerm4_permTuple τ
  change (!isPerm4 (permTuple τ) || decide (destT u0 (permTuple τ) (u4OnMask (localMaskT C u0 (permTuple τ))) ∈ T)) = true at h1
  rw [hp] at h1
  simpa using h1

/-- Occupancy predicate of `c : Fin k → W4` matching canonical mask `C` under `(v, σ)`. -/
def MatchesMask {k : ℕ} (c : Fin k → W4) (C : Nat) (v : Fin 16) (σ : Equiv.Perm (Fin 4)) : Prop :=
  ∀ x : Fin 16, (∃ r, c r = hframe (ofN v) σ (ofN x)) ↔ hasBit C x = true

/-- The occupancy mask `viewMask` of the actual view `hview` of configuration `c` at the framed node `hframe (ofN v) σ (ofN u0)`, seen under frame `π`, equals the local mask `localMaskT C u0 (permTuple (σ.symm * π))`. The hypothesis `hM : MatchesMask c C v σ` says `c` occupies exactly the nodes of canonical mask `C` under the framing `(v, σ)`. -/
theorem viewMask_hview_eq_localMaskT {k : ℕ} (c : Fin k → W4) (C : Nat) (v : Fin 16)
    (σ π : Equiv.Perm (Fin 4)) (u0 : Fin 16)
    (hM : MatchesMask c C v σ) :
    viewMask (hview .none c (hframe (ofN v) σ (ofN u0)) π) =
      localMaskT C u0 (permTuple (σ.symm * π)) := by
  unfold viewMask localMaskT
  have hstep : ∀ (xs : List (Fin 16)) (acc : Nat),
      xs.foldl (fun acc z =>
        if hview .none c (hframe (ofN v) σ (ofN u0)) π (ofN z) ≠ 0
        then acc ||| (1 <<< z.val) else acc) acc =
      xs.foldl (fun acc z =>
        if hasBit C (frameT u0 (permTuple (σ.symm * π)) z)
        then acc ||| (1 <<< z.val) else acc) acc := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons z zs ih =>
      intro acc
      simp only [List.foldl_cons]
      have hcond : (hview .none c (hframe (ofN v) σ (ofN u0)) π (ofN z) ≠ 0) ↔
          hasBit C (frameT u0 (permTuple (σ.symm * π)) z) = true := by
        rw [frameT_eq_toN_hframe, ← hM]
        rw [ofN_toN, ← hframe_comp_symm]
        simp only [hview, hcount]
        change min (Finset.univ.filter (fun j => c j = hframe (hframe (ofN v) σ (ofN u0)) π (ofN z))).card 1 ≠ 0 ↔ _
        constructor
        · intro hne
          have hpos : 0 < (Finset.univ.filter (fun j => c j = hframe (hframe (ofN v) σ (ofN u0)) π (ofN z))).card := by omega
          obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact ⟨r, hr⟩
        · rintro ⟨r, hr⟩
          have hpos : 0 < (Finset.univ.filter (fun j => c j = hframe (hframe (ofN v) σ (ofN u0)) π (ofN z))).card :=
            Finset.card_pos.mpr ⟨r, by simp [hr]⟩
          omega
      by_cases hc : hasBit C (frameT u0 (permTuple (σ.symm * π)) z) = true
      · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]; exact ih _
      · rw [ite_eq_right (fun h => hc (hcond.mp h)), ite_eq_right hc]; exact ih _
  exact hstep (List.finRange 16) 0

/-- **Master step theorem**: if `checkDest C u0 T = true`, then for EVERY `c` matching `C` under
`(v, σ)`, a robot at `hframe (ofN v) σ (ofN u0)` under ANY frame `π` moves to `hframe (ofN v) σ (ofN u')`
for some `u' ∈ T`. -/
theorem u4_step {k : ℕ} (c : Fin k → W4) (C : Nat) (v : Fin 16) (σ π : Equiv.Perm (Fin 4))
    (u0 : Fin 16) (T : List (Fin 16)) (hM : MatchesMask c C v σ)
    (hchk : checkDest C u0 T = true) :
    ∃ u' ∈ T,
      hdest (hframe (ofN v) σ (ofN u0)) π
        (u4.move 4 (hview .none c (hframe (ofN v) σ (ofN u0)) π)) =
      hframe (ofN v) σ (ofN u') := by
  rw [u4_move_4, viewMask_hview_eq_localMaskT c C v σ π u0 hM]
  set τ := σ.symm * π
  have hmem := checkDest_sound hchk τ
  refine ⟨destT u0 (permTuple τ) (u4OnMask (localMaskT C u0 (permTuple τ))), hmem, ?_⟩
  rw [hdest_comp_symm, destT_eq_toN_hdest, ofN_toN]

/-- Staying case of `u4_step`: if `hM : MatchesMask c C v σ` and the certificate `checkDest C u0 [u0]` holds, then a robot at `hframe (ofN v) σ (ofN u0)` under any frame `π` stays at that node (its destination is the singleton target `u0`). -/
theorem u4_stay {k : ℕ} (c : Fin k → W4) (C : Nat) (v : Fin 16) (σ π : Equiv.Perm (Fin 4))
    (u0 : Fin 16) (hM : MatchesMask c C v σ) (hchk : checkDest C u0 [u0] = true) :
    hdest (hframe (ofN v) σ (ofN u0)) π
      (u4.move 4 (hview .none c (hframe (ofN v) σ (ofN u0)) π)) =
    hframe (ofN v) σ (ofN u0) := by
  obtain ⟨u', hu', heq⟩ := u4_step c C v σ π u0 [u0] hM hchk
  simp only [List.mem_singleton] at hu'
  rw [heq, hu']

/-! ## 4. All `checkDest` certificates for the 15 shapes (discharged by `decide`!) -/

/-- `checkDest` certificate for the gathered mask `mkMask [0]`: a robot at `0` stays at `0` under every permutation frame. Proved by `decide`. -/
theorem chk_gathered : checkDest (mkMask [0]) 0 [0] = true := by decide
/-- `checkDest` certificate for the pair mask `mPair1` (nodes `0, 1`): a robot at `0` moves to `1` under every permutation frame. Proved by `decide`. -/
theorem chk_pair1_0 : checkDest mPair1 0 [1] = true := by decide
/-- `checkDest` certificate for the pair mask `mPair1` (nodes `0, 1`): a robot at `1` moves to `0` under every permutation frame. Proved by `decide`. -/
theorem chk_pair1_1 : checkDest mPair1 1 [0] = true := by decide
/-- `checkDest` certificate for the pair mask `mPair2` (nodes `0, 3`, at distance `2`): a robot at `3` moves to one of `1, 2` under every permutation frame. Proved by `decide`. -/
theorem chk_pair2_3 : checkDest mPair2 3 [1, 2] = true := by decide
/-- `checkDest` certificate for the hook mask `mHook` (nodes `0, 1, 7`): a robot at `0` moves to `1` under every permutation frame. Proved by `decide`. -/
theorem chk_hook_0 : checkDest mHook 0 [1] = true := by decide
/-- `checkDest` certificate for the hook mask `mHook` (nodes `0, 1, 7`): a robot at `1` stays at `1` under every permutation frame. Proved by `decide`. -/
theorem chk_hook_1 : checkDest mHook 1 [1] = true := by decide
/-- `checkDest` certificate for the hook mask `mHook` (nodes `0, 1, 7`): a robot at `7` stays at `7` under every permutation frame. Proved by `decide`. -/
theorem chk_hook_7 : checkDest mHook 7 [7] = true := by decide
/-- `checkDest` certificate for the pair mask `mPair3` (nodes `0, 7`, at distance `3`): a robot at `0` moves to one of `1, 2, 4` under every permutation frame. Proved by `decide`. -/
theorem chk_pair3_0 : checkDest mPair3 0 [1, 2, 4] = true := by decide
/-- `checkDest` certificate for the pair mask `mPair4` (nodes `0, 15`, at distance `4`): a robot at `15` moves to one of its neighbours `7, 11, 13, 14` under every permutation frame. Proved by `decide`. -/
theorem chk_pair4_15 : checkDest mPair4 15 [7, 11, 13, 14] = true := by decide
/-- `checkDest` certificate for the pair mask `mPair4` (nodes `0, 15`, at distance `4`): a robot at `0` moves to one of its neighbours `1, 2, 4, 8` under every permutation frame. Proved by `decide`. -/
theorem chk_pair4_0 : checkDest mPair4 0 [1, 2, 4, 8] = true := by decide
/-- `checkDest` certificate for the mask `mT134` (nodes `0, 2, 15`): a robot at `0` stays at `0` under every permutation frame. Proved by `decide`. -/
theorem chk_t134_0 : checkDest mT134 0 [0] = true := by decide
/-- `checkDest` certificate for the mask `mT134` (nodes `0, 2, 15`): a robot at `15` stays at `15` under every permutation frame. Proved by `decide`. -/
theorem chk_t134_15 : checkDest mT134 15 [15] = true := by decide
/-- `checkDest` certificate for the mask `mT134` (nodes `0, 2, 15`): a robot at `2` moves to `0` under every permutation frame. Proved by `decide`. -/
theorem chk_t134_2 : checkDest mT134 2 [0] = true := by decide
/-- `checkDest` certificate for the mask `mT233w` (nodes `0, 2, 4, 15`): a robot at `0` stays at `0` under every permutation frame. Proved by `decide`. -/
theorem chk_t233w_0 : checkDest mT233w 0 [0] = true := by decide
/-- `checkDest` certificate for the mask `mT233w` (nodes `0, 2, 4, 15`): a robot at `15` stays at `15` under every permutation frame. Proved by `decide`. -/
theorem chk_t233w_15 : checkDest mT233w 15 [15] = true := by decide
/-- `checkDest` certificate for the mask `mT233w` (nodes `0, 2, 4, 15`): a robot at `2` moves to `0` under every permutation frame. Proved by `decide`. -/
theorem chk_t233w_2 : checkDest mT233w 2 [0] = true := by decide
/-- `checkDest` certificate for the mask `mT233w` (nodes `0, 2, 4, 15`): a robot at `4` moves to `0` under every permutation frame. Proved by `decide`. -/
theorem chk_t233w_4 : checkDest mT233w 4 [0] = true := by decide
/-- `checkDest` certificate for the mask `mT233` (nodes `2, 4, 9`): a robot at `9` stays at `9` under every permutation frame. Proved by `decide`. -/
theorem chk_t233_9 : checkDest mT233 9 [9] = true := by decide
/-- `checkDest` certificate for the `T233` mask `mT233` (nodes `2, 4, 9`): a robot at `2` moves to `6` under every permutation frame. Proved by `decide`; consumed by `u4_step` as `chk_t233_2`. -/
theorem chk_t233_2 : checkDest mT233 2 [6] = true := by decide
/-- `checkDest` certificate for the `T233` mask `mT233` (nodes `2, 4, 9`): a robot at `4` moves to `6` under every permutation frame. Proved by `decide`; consumed by `u4_step` as `chk_t233_4`. -/
theorem chk_t233_4 : checkDest mT233 4 [6] = true := by decide
/-- `checkDest` certificate for the `A1` mask `mA1` (nodes `0, 2, 4, 11`): a robot at `0` stays at `0` under every permutation frame. Proved by `decide`; consumed by `u4_stay` as `chk_a1_0`. -/
theorem chk_a1_0 : checkDest mA1 0 [0] = true := by decide
/-- `checkDest` certificate for the `A1` mask `mA1` (nodes `0, 2, 4, 11`): a robot at `2` stays at `2` under every permutation frame. Proved by `decide`; consumed by `u4_stay` as `chk_a1_2`. -/
theorem chk_a1_2 : checkDest mA1 2 [2] = true := by decide
/-- `checkDest` certificate for the `A1` mask `mA1` (nodes `0, 2, 4, 11`): a robot at `4` stays at `4` under every permutation frame. Proved by `decide`; consumed by `u4_stay` as `chk_a1_4`. -/
theorem chk_a1_4 : checkDest mA1 4 [4] = true := by decide
/-- `checkDest` certificate for the `A1` mask `mA1` (nodes `0, 2, 4, 11`): a robot at `11` moves to `15` under every permutation frame. Proved by `decide`; consumed by `u4_step` as `chk_a1_11`. -/
theorem chk_a1_11 : checkDest mA1 11 [15] = true := by decide
/-- `checkDest` certificate for the `A0` mask `mA0` (nodes `0, 2, 4, 9`): a robot at `0` stays at `0` under every permutation frame. Proved by `decide`; consumed by `u4_stay` as `chk_a0_0`. -/
theorem chk_a0_0 : checkDest mA0 0 [0] = true := by decide
/-- `checkDest` certificate for the `A0` mask `mA0` (nodes `0, 2, 4, 9`): a robot at `2` stays at `2` under every permutation frame. Proved by `decide`; consumed by `u4_stay` as `chk_a0_2`. -/
theorem chk_a0_2 : checkDest mA0 2 [2] = true := by decide
/-- `checkDest` certificate for the `A0` mask `mA0` (nodes `0, 2, 4, 9`): a robot at `4` stays at `4` under every permutation frame. Proved by `decide`; consumed by `u4_stay` as `chk_a0_4`. -/
theorem chk_a0_4 : checkDest mA0 4 [4] = true := by decide
/-- `checkDest` certificate for the `A0` mask `mA0` (nodes `0, 2, 4, 9`): a robot at `9` moves to one of `11` and `13` under every permutation frame. Proved by `decide`; consumed by `u4_step` as `chk_a0_9`. -/
theorem chk_a0_9 : checkDest mA0 9 [11, 13] = true := by decide
/-- `checkDest` certificate for the `L_dup` mask `mLdup` (nodes `1, 2, 4, 9`): a robot at `1` moves to `0` under every permutation frame. Proved by `decide`; consumed by `u4_step` as `chk_ldup_1`. -/
theorem chk_ldup_1 : checkDest mLdup 1 [0] = true := by decide
/-- `checkDest` certificate for the `L_dup` mask `mLdup` (nodes `1, 2, 4, 9`): a robot at `2` stays at `2` under every permutation frame. Proved by `decide`; consumed by `u4_stay` as `chk_ldup_2`. -/
theorem chk_ldup_2 : checkDest mLdup 2 [2] = true := by decide
/-- `checkDest` certificate for the `mLdup` mask (nodes `1, 2, 4, 9`): a robot at `4` stays at `4` under every permutation frame. Proved by `decide`; consumed by `u4_stay` as `chk_ldup_4`. -/
theorem chk_ldup_4 : checkDest mLdup 4 [4] = true := by decide
/-- `checkDest` certificate for the `mLdup` mask (nodes `1, 2, 4, 9`): a robot at `9` stays at `9` under every permutation frame. Proved by `decide`; consumed by `u4_stay` as `chk_ldup_9`. -/
theorem chk_ldup_9 : checkDest mLdup 9 [9] = true := by decide
/-- `checkDest` certificate for the `mLdup0` mask (nodes `0, 1, 2, 4, 9`): a robot at `0` stays at `0` under every permutation frame. Proved by `decide`; consumed by `u4_stay` as `chk_ldup0_0`. -/
theorem chk_ldup0_0 : checkDest mLdup0 0 [0] = true := by decide
/-- `checkDest` certificate for the `mLdup0` mask (nodes `0, 1, 2, 4, 9`): a robot at `1` moves to `0` under every permutation frame. Proved by `decide`; consumed by `hstep_1` as `chk_ldup0_1`. -/
theorem chk_ldup0_1 : checkDest mLdup0 1 [0] = true := by decide
/-- `checkDest` certificate for the `mLdup0` mask (nodes `0, 1, 2, 4, 9`): a robot at `2` stays at `2` under every permutation frame. Proved by `decide`; consumed by `u4_stay` as `chk_ldup0_2`. -/
theorem chk_ldup0_2 : checkDest mLdup0 2 [2] = true := by decide
/-- `checkDest` certificate for the `mLdup0` mask (nodes `0, 1, 2, 4, 9`): a robot at `4` stays at `4` under every permutation frame. Proved by `decide`; consumed by `u4_stay` as `chk_ldup0_4`. -/
theorem chk_ldup0_4 : checkDest mLdup0 4 [4] = true := by decide
/-- `checkDest` certificate for the `mLdup0` mask (nodes `0, 1, 2, 4, 9`): a robot at `9` stays at `9` under every permutation frame. Proved by `decide`; consumed by `u4_stay` as `chk_ldup0_9`. -/
theorem chk_ldup0_9 : checkDest mLdup0 9 [9] = true := by decide
/-- `checkDest` certificate for the `mL` mask (nodes `1, 2, 4`): a robot at `1` moves to `9` under every permutation frame. Proved by `decide`; consumed by `u4_step` as `chk_L_1`. -/
theorem chk_L_1 : checkDest mL 1 [9] = true := by decide
/-- `checkDest` certificate for the `mClaw` mask (nodes `0, 1, 2, 4`): a robot at `0` moves to one of `1`, `2` and `4` under every permutation frame. Proved by `decide`; consumed by `u4_step` as `chk_claw_0`. -/
theorem chk_claw_0 : checkDest mClaw 0 [1, 2, 4] = true := by decide
/-- `checkDest` certificate for the `mClaw` mask (nodes `0, 1, 2, 4`): a robot at `1` stays at `1` under every permutation frame. Proved by `decide`; consumed by `u4_stay` as `chk_claw_1`. -/
theorem chk_claw_1 : checkDest mClaw 1 [1] = true := by decide
/-- `checkDest` certificate for the `mClaw` mask (nodes `0, 1, 2, 4`): a robot at `2` stays at `2` under every permutation frame. Proved by `decide`; consumed by `u4_stay` as `chk_claw_2`. -/
theorem chk_claw_2 : checkDest mClaw 2 [2] = true := by decide
/-- `checkDest` certificate for the `mClaw` mask (nodes `0, 1, 2, 4`): a robot at `4` stays at `4` under every permutation frame. Proved by `decide`; consumed by `u4_stay` as `chk_claw_4`. -/
theorem chk_claw_4 : checkDest mClaw 4 [4] = true := by decide
theorem chk_p3_0 : checkDest mP3 0 [4, 8] = true := by decide
theorem chk_p3_1 : checkDest mP3 1 [1] = true := by decide
theorem chk_p3_2 : checkDest mP3 2 [2] = true := by decide

/-! ## 5. Round-robin helpers & re-anchoring -/

def rrAct {k : ℕ} (hk : 1 ≤ k) (ρ : Equiv.Perm (Fin k)) (t : ℕ) : Fin k :=
  ρ ⟨t % k, Nat.mod_lt _ hk⟩

theorem rr_step_eq {k : ℕ} {hk : 1 ≤ k} {c : Fin k → W4}
    (e : HExecution Models.axes_hypercube_rr ⟨4, by decide, k, hk, c⟩ u4)
    (ρ : Equiv.Perm (Fin k))
    (hρ : ∀ t : ℕ, ∀ j : Fin k, t % k = j.val → e.active t = {ρ j}) (t : ℕ) :
    e.pos (t + 1) = Function.update (e.pos t) (rrAct hk ρ t)
      (hdest (e.pos t (rrAct hk ρ t)) (e.frame t (rrAct hk ρ t))
        (u4.move 4 (hview .none (e.pos t) (e.pos t (rrAct hk ρ t)) (e.frame t (rrAct hk ρ t))))) := by
  have hact : e.active t = {rrAct hk ρ t} := hρ t ⟨t % k, Nat.mod_lt _ hk⟩ rfl
  funext j
  by_cases hj : j = rrAct hk ρ t
  · subst hj
    rw [Function.update_self]
    exact e.step_active t _ (by rw [hact]; exact Set.mem_singleton _)
  · rw [Function.update_of_ne hj]
    exact e.step_idle t j (by rw [hact]; exact hj)

theorem rrAct_add_k {k : ℕ} (hk : 1 ≤ k) (ρ : Equiv.Perm (Fin k)) (t : ℕ) :
    rrAct hk ρ (t + k) = rrAct hk ρ t := by
  simp [rrAct, Nat.add_mod_right]

theorem rrAct_inj_lt {k : ℕ} (hk : 1 ≤ k) (ρ : Equiv.Perm (Fin k)) (t a b : ℕ)
    (ha : a < k) (hb : b < k) (h : rrAct hk ρ (t + a) = rrAct hk ρ (t + b)) : a = b := by
  have h1 := ρ.injective h
  have h2 : (t + a) % k = (t + b) % k := congrArg Fin.val h1
  have htm : t % k < k := Nat.mod_lt t hk
  rw [Nat.add_mod, Nat.add_mod t b] at h2
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
  have h3 : t % k + a = t % k + b ∨ t % k + a = t % k + b + k ∨ t % k + b = t % k + a + k := by
    by_cases h1' : t % k + a < k <;> by_cases h2' : t % k + b < k
    · rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at h2; omega
    · have hk2 : k ≤ t % k + b := by omega
      have hlt2 : t % k + b - k < k := by omega
      rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_sub_mod hk2, Nat.mod_eq_of_lt hlt2] at h2; omega
    · have hk1 : k ≤ t % k + a := by omega
      have hlt1 : t % k + a - k < k := by omega
      rw [Nat.mod_eq_sub_mod hk1, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt h2'] at h2; omega
    · have hk1 : k ≤ t % k + a := by omega
      have hlt1 : t % k + a - k < k := by omega
      have hk2 : k ≤ t % k + b := by omega
      have hlt2 : t % k + b - k < k := by omega
      rw [Nat.mod_eq_sub_mod hk1, Nat.mod_eq_of_lt hlt1,
          Nat.mod_eq_sub_mod hk2, Nat.mod_eq_of_lt hlt2] at h2; omega
  omega

theorem rrAct_hits {k : ℕ} (hk : 1 ≤ k) (ρ : Equiv.Perm (Fin k)) (t : ℕ) (r : Fin k) :
    ∃ m, m < k ∧ rrAct hk ρ (t + m) = r := by
  let q := (ρ.symm r).val
  have hq : q < k := (ρ.symm r).isLt
  refine ⟨(q + k - t % k) % k, Nat.mod_lt _ hk, ?_⟩
  unfold rrAct
  have hm : (t + (q + k - t % k) % k) % k = q := by
    have htm : t % k < k := Nat.mod_lt t hk
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hdiv := Nat.div_add_mod t k
    rw [Nat.mul_comm] at hdiv
    have : t + (q + k - t % k) = (t / k) * k + k + q := by omega
    rw [this]
    have : ((t / k) * k + k + q) % k = q % k := by
      have : (t / k) * k + k + q = q + (t / k + 1) * k := by ring
      rw [this, Nat.add_mul_mod_self_right]
    rw [this, Nat.mod_eq_of_lt hq]
  have hfin : (⟨(t + (q + k - t % k) % k) % k, Nat.mod_lt _ hk⟩ : Fin k) = ρ.symm r :=
    Fin.ext hm
  rw [hfin, Equiv.apply_symm_apply]

/-- Waiting lemma: while active robots stay put, positions are constant until a non-staying robot is active. -/
theorem rr_wait {k : ℕ} {hk : 1 ≤ k} {c : Fin k → W4}
    (e : HExecution Models.axes_hypercube_rr ⟨4, by decide, k, hk, c⟩ u4)
    (ρ : Equiv.Perm (Fin k))
    (hρ : ∀ t : ℕ, ∀ j : Fin k, t % k = j.val → e.active t = {ρ j})
    (t : ℕ) (Stay : W4 → Prop)
    (hstay : ∀ j π, Stay (e.pos t j) →
      hdest (e.pos t j) π (u4.move 4 (hview .none (e.pos t) (e.pos t j) π)) = e.pos t j)
    (hmov : ∃ j, ¬ Stay (e.pos t j)) :
    ∃ t', t ≤ t' ∧ e.pos t' = e.pos t ∧ ¬ Stay (e.pos t' (rrAct hk ρ t')) := by
  classical
  obtain ⟨j0, hj0⟩ := hmov
  obtain ⟨m0, _, hm0⟩ := rrAct_hits hk ρ t j0
  have hex : ∃ m, ¬ Stay (e.pos t (rrAct hk ρ (t + m))) := ⟨m0, by rw [hm0]; exact hj0⟩
  let m := Nat.find hex
  have hm_spec : ¬ Stay (e.pos t (rrAct hk ρ (t + m))) := Nat.find_spec hex
  have hpos : ∀ s, s ≤ m → e.pos (t + s) = e.pos t := by
    intro s
    induction s with
    | zero => intro _; rfl
    | succ s ih =>
      intro hs
      have hprev := ih (by omega)
      have hst : Stay (e.pos t (rrAct hk ρ (t + s))) :=
        not_not.mp (Nat.find_min hex (show s < m by omega))
      rw [show t + (s + 1) = (t + s) + 1 by omega, rr_step_eq e ρ hρ (t + s), hprev,
        hstay _ _ hst, Function.update_eq_self]
  exact ⟨t + m, Nat.le_add_right t m, hpos m le_rfl, by rw [hpos m le_rfl]; exact hm_spec⟩

/-- Re-anchor `hframe (ofN v) σ (hframe (ofN w) τ (ofN x))` to `hframe (ofN (frameT v (permTuple σ) w)) (σ * τ) (ofN x)`. -/
theorem hframe_reanchor (v w : Fin 16) (σ τ : Equiv.Perm (Fin 4)) (x : Fin 16) :
    hframe (ofN (frameT v (permTuple σ) w)) (σ * τ) (ofN x) =
      hframe (ofN v) σ (hframe (ofN w) τ (ofN x)) := by
  rw [frameT_eq_toN_hframe, ofN_toN]
  have h := hframe_comp_symm (ofN v) (ofN w) (ofN x) σ (σ * τ)
  have h1 : σ.symm * (σ * τ) = τ := by ext i; simp
  rw [h1] at h
  exact h

/-- Count of robots in `pos` satisfying predicate `P`. -/
def countP4 {k : ℕ} (pos : Fin k → W4) (P : W4 → Prop) [DecidablePred P] : ℕ :=
  (Finset.univ.filter (fun r => P (pos r))).card

theorem countP4_update_dec {k : ℕ} (pos : Fin k → W4) (P : W4 → Prop) [DecidablePred P]
    (r : Fin k) (dst : W4) (hr : P (pos r)) (hdst : ¬ P dst) :
    countP4 (Function.update pos r dst) P + 1 = countP4 pos P := by
  unfold countP4
  have hsub : Finset.univ.filter (fun j => P (Function.update pos r dst j)) =
      (Finset.univ.filter (fun j => P (pos j))).erase r := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hj : j = r
    · subst hj; simp [hdst]
    · simp [hj]
  rw [hsub, Finset.card_erase_add_one (by simp [hr])]

/-! ## 6. Phase-by-phase gathering proof for `u4` (all `k ≥ 3`, all RR orders, all frames) -/

theorem gathers_of_gathered {k : ℕ} {hk : 1 ≤ k} {c : Fin k → W4}
    (e : HExecution Models.axes_hypercube_rr ⟨4, by decide, k, hk, c⟩ u4)
    (ρ : Equiv.Perm (Fin k))
    (hρ : ∀ t : ℕ, ∀ j : Fin k, t % k = j.val → e.active t = {ρ j})
    (T : ℕ) (x : Fin 16) (hg : ∀ j, e.pos T j = ofN x) : Gathers e.pos := by
  have hall : ∀ n j, e.pos (T + n) j = ofN x := by
    intro n
    induction n with
    | zero => simpa using hg
    | succ n ih =>
      have h0 : hframe (ofN x) 1 (ofN 0) = ofN x := by funext i; simp [hframe, ofN]
      have hM : MatchesMask (e.pos (T + n)) (mkMask [0]) x 1 := by
        intro y
        constructor
        · rintro ⟨r, hr⟩
          have hr' : hframe (ofN x) 1 (ofN 0) = hframe (ofN x) 1 (ofN y) :=
            h0.trans ((ih r).symm.trans hr)
          have hy : y = 0 := ofN_inj (hframe_inj4 _ _ hr'.symm)
          subst hy; decide
        · intro hb
          have hy : y = 0 := by revert y hb; decide
          subst hy; exact ⟨⟨0, hk⟩, by rw [ih, h0]⟩
      have hst := u4_stay (e.pos (T + n)) (mkMask [0]) x 1 (e.frame (T + n) (rrAct hk ρ (T + n)))
        0 hM chk_gathered
      intro j
      rw [show T + (n + 1) = (T + n) + 1 by omega, rr_step_eq e ρ hρ (T + n)]
      rw [ih (rrAct hk ρ (T + n)), ← h0, hst, h0]
      by_cases hj : j = rrAct hk ρ (T + n)
      · subst hj; simp
      · simp [Function.update_of_ne hj, ih j]
  refine ⟨T, ofN x, fun t ht => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact hall n

/-- From `Pair1 = {0, 1}` with `r0` at `1` at the back of the queue (`rrAct (t + k - 1) = r0`),
all `k - 1` robots at `0` move onto `1` consecutively, gathering at `t + k - 1`. -/
theorem pair1_gathers {k : ℕ} {hk : 1 ≤ k} {c : Fin k → W4} (hk2 : 2 ≤ k)
    (e : HExecution Models.axes_hypercube_rr ⟨4, by decide, k, hk, c⟩ u4)
    (ρ : Equiv.Perm (Fin k))
    (hρ : ∀ t : ℕ, ∀ j : Fin k, t % k = j.val → e.active t = {ρ j})
    (r0 : Fin k) (t : ℕ) (v : Fin 16) (σ : Equiv.Perm (Fin 4))
    (hr0_last : rrAct hk ρ (t + (k - 1)) = r0)
    (hpos : ∀ r, e.pos t r = if r = r0 then hframe (ofN v) σ (ofN 1) else hframe (ofN v) σ (ofN 0)) :
    Gathers e.pos := by
  have hinv : ∀ s, s ≤ k - 1 → ∀ r, e.pos (t + s) r =
      if r = r0 ∨ (∃ l, l < s ∧ r = rrAct hk ρ (t + l))
      then hframe (ofN v) σ (ofN 1) else hframe (ofN v) σ (ofN 0) := by
    intro s
    induction s with
    | zero => intro _ r; simpa using hpos r
    | succ s ih =>
      intro hs
      have hprev := ih (by omega)
      let rs := rrAct hk ρ (t + s)
      have hrs_ne : rs ≠ r0 := fun h => by
        have := rrAct_inj_lt hk ρ t s (k - 1) (by omega) (by omega) (h.trans hr0_last.symm)
        omega
      have hrs_new : ¬ ∃ l, l < s ∧ rs = rrAct hk ρ (t + l) := by
        rintro ⟨l, hl, heq⟩
        have := rrAct_inj_lt hk ρ t s l (by omega) (by omega) heq
        omega
      have hrs_pos : e.pos (t + s) rs = hframe (ofN v) σ (ofN 0) := by
        rw [hprev rs, ite_eq_right (by push Not; exact ⟨hrs_ne, fun l hl => fun h => hrs_new ⟨l, hl, h⟩⟩)]
      have hM : MatchesMask (e.pos (t + s)) mPair1 v σ := by
        intro x
        constructor
        · rintro ⟨r, hr⟩
          rw [hprev r] at hr
          split_ifs at hr
          · have hx : x = 1 := ofN_inj (hframe_inj4 _ _ hr.symm); subst hx; decide
          · have hx : x = 0 := ofN_inj (hframe_inj4 _ _ hr.symm); subst hx; decide
        · intro hb
          have hx : x = 0 ∨ x = 1 := by revert x hb; decide
          rcases hx with rfl | rfl
          · exact ⟨rs, hrs_pos⟩
          · exact ⟨r0, by rw [hprev r0, ite_eq_left (Or.inl rfl)]⟩
      obtain ⟨u', hu', hdst⟩ := u4_step (e.pos (t + s)) mPair1 v σ
        (e.frame (t + s) rs) 0 [1] hM chk_pair1_0
      simp only [List.mem_singleton] at hu'
      subst hu'
      intro r
      rw [show t + (s + 1) = (t + s) + 1 by omega, rr_step_eq e ρ hρ (t + s)]
      change Function.update (e.pos (t + s)) rs _ r = _
      rw [hrs_pos, hdst]
      by_cases hr : r = rs
      · subst hr; rw [Function.update_self, ite_eq_left (Or.inr ⟨s, by omega, rfl⟩)]
      · rw [Function.update_of_ne hr, hprev r]
        have heq : (r = r0 ∨ ∃ l, l < s ∧ r = rrAct hk ρ (t + l)) ↔
            (r = r0 ∨ ∃ l, l < s + 1 ∧ r = rrAct hk ρ (t + l)) := by
          constructor
          · rintro (h | ⟨l, hl, h⟩)
            · exact Or.inl h
            · exact Or.inr ⟨l, by omega, h⟩
          · rintro (h | ⟨l, hl, h⟩)
            · exact Or.inl h
            · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hl) with hl' | rfl
              · exact Or.inr ⟨l, hl', h⟩
              · exact absurd h hr
        by_cases hc : r = r0 ∨ ∃ l, l < s ∧ r = rrAct hk ρ (t + l)
        · rw [ite_eq_left hc, ite_eq_left (heq.mp hc)]
        · rw [ite_eq_right hc, ite_eq_right (fun h => hc (heq.mpr h))]
  apply gathers_of_gathered e ρ hρ (t + (k - 1)) (toN (hframe (ofN v) σ (ofN 1)))
  intro r
  rw [hinv (k - 1) le_rfl r, ofN_toN]
  have hall : r = r0 ∨ ∃ l, l < k - 1 ∧ r = rrAct hk ρ (t + l) := by
    by_cases hr : r = r0
    · exact Or.inl hr
    · right
      obtain ⟨m, hm, hmr⟩ := rrAct_hits hk ρ t r
      have hm_ne : m ≠ k - 1 := fun h => hr (hmr.symm.trans (by rw [h, hr0_last]))
      exact ⟨m, by omega, hmr.symm⟩
  rw [ite_eq_left hall]

/-- From `Pair2 = {0, 3}` with `r0` active NOW at `3`, `r0` moves to midpoint `1` or `2` -> `Pair1`. -/
theorem pair2_gathers {k : ℕ} {hk : 1 ≤ k} {c : Fin k → W4} (hk2 : 2 ≤ k)
    (e : HExecution Models.axes_hypercube_rr ⟨4, by decide, k, hk, c⟩ u4)
    (ρ : Equiv.Perm (Fin k))
    (hρ : ∀ t : ℕ, ∀ j : Fin k, t % k = j.val → e.active t = {ρ j})
    (r0 : Fin k) (t : ℕ) (v : Fin 16) (σ : Equiv.Perm (Fin 4))
    (hr0_now : rrAct hk ρ t = r0)
    (hpos : ∀ r, e.pos t r = if r = r0 then hframe (ofN v) σ (ofN 3) else hframe (ofN v) σ (ofN 0)) :
    Gathers e.pos := by
  have hM : MatchesMask (e.pos t) mPair2 v σ := by
    intro x; constructor
    · rintro ⟨r, hr⟩; rw [hpos r] at hr; split_ifs at hr
      · have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
      · have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
    · intro hb
      have hx : x = 0 ∨ x = 3 := by revert x hb; decide
      rcases hx with rfl | rfl
      · let r1 := rrAct hk ρ (t + 1)
        have hne : r1 ≠ r0 := fun h => by
          have := rrAct_inj_lt hk ρ t 1 0 (by omega) (by omega) (h.trans hr0_now.symm); omega
        exact ⟨r1, by rw [hpos r1, ite_eq_right hne]⟩
      · exact ⟨r0, by rw [hpos r0, ite_eq_left rfl]⟩
  obtain ⟨u', hu', hdst⟩ := u4_step (e.pos t) mPair2 v σ (e.frame t r0) 3 [1, 2] hM chk_pair2_3
  have hex : ∃ τ : Equiv.Perm (Fin 4), hframe (ofN 0) τ (ofN 0) = ofN 0 ∧
      hframe (ofN 0) τ (ofN 1) = ofN u' := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
    rcases hu' with rfl | rfl
    · exact ⟨1, by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide⟩
    · exact ⟨Equiv.swap 0 1, by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide⟩
  obtain ⟨τ, hτ0, hτ1⟩ := hex
  have hv0 : hframe (ofN (frameT v (permTuple σ) 0)) (σ * τ) (ofN 0) = hframe (ofN v) σ (ofN 0) := by
    rw [hframe_reanchor, hτ0]
  have hv1 : hframe (ofN (frameT v (permTuple σ) 0)) (σ * τ) (ofN 1) = hframe (ofN v) σ (ofN u') := by
    rw [hframe_reanchor, hτ1]
  refine pair1_gathers hk2 e ρ hρ r0 (t + 1) (frameT v (permTuple σ) 0) (σ * τ) ?_ ?_
  · rw [show t + 1 + (k - 1) = t + k by omega, rrAct_add_k, hr0_now]
  · intro r
    rw [rr_step_eq e ρ hρ t, hr0_now, hpos r0, ite_eq_left rfl, hdst, hv0, hv1]
    by_cases hr : r = r0
    · subst hr; simp
    · simp [hpos r, hr]

/-- From `Pair3 = {0, 7}` with `r0` at `7` at the back of the queue (`rrAct (t + k - 1) = r0`)
and `k ≥ 3`, all `k - 1` robots at `0` step onto a common neighbor `1` via `Hook = {0, 1, 7}`,
reaching `Pair2 = {1, 7}` with `r0` active! -/
theorem pair3_gathers {k : ℕ} {hk : 1 ≤ k} {c : Fin k → W4} (hk3 : 3 ≤ k)
    (e : HExecution Models.axes_hypercube_rr ⟨4, by decide, k, hk, c⟩ u4)
    (ρ : Equiv.Perm (Fin k))
    (hρ : ∀ t : ℕ, ∀ j : Fin k, t % k = j.val → e.active t = {ρ j})
    (r0 : Fin k) (t : ℕ) (v : Fin 16) (σ : Equiv.Perm (Fin 4))
    (hr0_last : rrAct hk ρ (t + (k - 1)) = r0)
    (hpos : ∀ r, e.pos t r = if r = r0 then hframe (ofN v) σ (ofN 7) else hframe (ofN v) σ (ofN 0)) :
    Gathers e.pos := by
  let r1 := rrAct hk ρ t
  have hr1_ne : r1 ≠ r0 := fun h => by
    have := rrAct_inj_lt hk ρ t 0 (k - 1) (by omega) (by omega) (h.trans hr0_last.symm); omega
  have hM0 : MatchesMask (e.pos t) mPair3 v σ := by
    intro x; constructor
    · rintro ⟨r, hr⟩; rw [hpos r] at hr; split_ifs at hr
      · have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
      · have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
    · intro hb
      have hx : x = 0 ∨ x = 7 := by revert x hb; decide
      rcases hx with rfl | rfl
      · exact ⟨r1, by rw [hpos r1, ite_eq_right hr1_ne]⟩
      · exact ⟨r0, by rw [hpos r0, ite_eq_left rfl]⟩
  obtain ⟨u1, hu1, hdst1⟩ := u4_step (e.pos t) mPair3 v σ (e.frame t r1) 0 [1, 2, 4] hM0 chk_pair3_0
  have hex1 : ∃ τ : Equiv.Perm (Fin 4),
      hframe (ofN 0) τ (ofN 0) = ofN 0 ∧
      hframe (ofN 0) τ (ofN 7) = ofN 7 ∧
      hframe (ofN 0) τ (ofN 1) = ofN u1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu1
    rcases hu1 with rfl | rfl | rfl
    · exact ⟨1, by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide⟩
    · exact ⟨Equiv.swap 0 1, by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide⟩
    · exact ⟨Equiv.swap 0 2, by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide⟩
  obtain ⟨τ1, hτ1_0, hτ1_7, hτ1_1⟩ := hex1
  let v1 := frameT v (permTuple σ) 0
  let σ1 := σ * τ1
  have hv1_0 : hframe (ofN v1) σ1 (ofN 0) = hframe (ofN v) σ (ofN 0) := by rw [hframe_reanchor, hτ1_0]
  have hv1_7 : hframe (ofN v1) σ1 (ofN 7) = hframe (ofN v) σ (ofN 7) := by rw [hframe_reanchor, hτ1_7]
  have hv1_1 : hframe (ofN v1) σ1 (ofN 1) = hframe (ofN v) σ (ofN u1) := by rw [hframe_reanchor, hτ1_1]
  have hinv : ∀ s, 1 ≤ s → s ≤ k - 1 → ∀ r, e.pos (t + s) r =
      if r = r0 then hframe (ofN v1) σ1 (ofN 7)
      else if ∃ l, l < s ∧ r = rrAct hk ρ (t + l) then hframe (ofN v1) σ1 (ofN 1)
      else hframe (ofN v1) σ1 (ofN 0) := by
    intro s hs1 hsk
    induction s with
    | zero => omega
    | succ s ih =>
      by_cases hs0 : s = 0
      · subst hs0
        intro r
        rw [rr_step_eq e ρ hρ t]
        change Function.update (e.pos t) r1 _ r = _
        rw [hpos r1, ite_eq_right hr1_ne, hdst1, hv1_0, hv1_7, hv1_1]
        by_cases hr : r = r1
        · subst hr; rw [Function.update_self, ite_eq_right hr1_ne, ite_eq_left ⟨0, by omega, rfl⟩]
        · rw [Function.update_of_ne hr, hpos r]
          by_cases hr0 : r = r0
          · subst hr0; simp
          · rw [ite_eq_right hr0, ite_eq_right hr0, ite_eq_right]
            rintro ⟨l, hl, h⟩
            have hl0 : l = 0 := by omega
            subst hl0
            exact hr h
      · have hprev := ih (by omega) (by omega)
        let rs := rrAct hk ρ (t + s)
        have hrs_ne0 : rs ≠ r0 := fun h => by
          have := rrAct_inj_lt hk ρ t s (k - 1) (by omega) (by omega) (h.trans hr0_last.symm); omega
        have hrs_new : ¬ ∃ l, l < s ∧ rs = rrAct hk ρ (t + l) := by
          rintro ⟨l, hl, heq⟩
          have := rrAct_inj_lt hk ρ t s l (by omega) (by omega) heq; omega
        have hrs_pos : e.pos (t + s) rs = hframe (ofN v1) σ1 (ofN 0) := by
          rw [hprev rs, ite_eq_right hrs_ne0, ite_eq_right hrs_new]
        have hr1_at1 : e.pos (t + s) r1 = hframe (ofN v1) σ1 (ofN 1) := by
          rw [hprev r1, ite_eq_right hr1_ne, ite_eq_left ⟨0, by omega, rfl⟩]
        have hM : MatchesMask (e.pos (t + s)) mHook v1 σ1 := by
          intro x; constructor
          · rintro ⟨r, hr⟩; rw [hprev r] at hr; split_ifs at hr
            · have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
            · have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
            · have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
          · intro hb
            have hx : x = 0 ∨ x = 1 ∨ x = 7 := by revert x hb; decide
            rcases hx with rfl | rfl | rfl
            · exact ⟨rs, hrs_pos⟩
            · exact ⟨r1, hr1_at1⟩
            · exact ⟨r0, by rw [hprev r0, ite_eq_left rfl]⟩
        obtain ⟨u', hu', hdst⟩ := u4_step (e.pos (t + s)) mHook v1 σ1 (e.frame (t + s) rs) 0 [1] hM chk_hook_0
        simp only [List.mem_singleton] at hu'; subst hu'
        intro r
        rw [show t + (s + 1) = (t + s) + 1 by omega, rr_step_eq e ρ hρ (t + s)]
        change Function.update (e.pos (t + s)) rs _ r = _
        rw [hrs_pos, hdst]
        by_cases hr : r = rs
        · subst hr; rw [Function.update_self, ite_eq_right hrs_ne0, ite_eq_left ⟨s, by omega, rfl⟩]
        · rw [Function.update_of_ne hr, hprev r]
          by_cases hr0 : r = r0
          · subst hr0; simp
          · rw [ite_eq_right hr0, ite_eq_right hr0]
            have heq : (∃ l, l < s ∧ r = rrAct hk ρ (t + l)) ↔ (∃ l, l < s + 1 ∧ r = rrAct hk ρ (t + l)) := by
              constructor
              · rintro ⟨l, hl, h⟩; exact ⟨l, by omega, h⟩
              · rintro ⟨l, hl, h⟩
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hl) with hl' | rfl
                · exact ⟨l, hl', h⟩
                · exact absurd h hr
            by_cases hc : ∃ l, l < s ∧ r = rrAct hk ρ (t + l)
            · rw [ite_eq_left hc, ite_eq_left (heq.mp hc)]
            · rw [ite_eq_right hc, ite_eq_right (fun h => hc (heq.mpr h))]
  -- At t + (k - 1), r0 is at 7, all others at 1; re-anchor 1 ↦ 0, 7 ↦ 3 via (w=1, τ=swap 0 2)
  let τ2 : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  have hτ2_0 : hframe (ofN 1) τ2 (ofN 0) = ofN 1 := by funext i; fin_cases i <;> decide
  have hτ2_3 : hframe (ofN 1) τ2 (ofN 3) = ofN 7 := by funext i; fin_cases i <;> decide
  have hv2_0 : hframe (ofN (frameT v1 (permTuple σ1) 1)) (σ1 * τ2) (ofN 0) = hframe (ofN v1) σ1 (ofN 1) := by
    rw [hframe_reanchor, hτ2_0]
  have hv2_3 : hframe (ofN (frameT v1 (permTuple σ1) 1)) (σ1 * τ2) (ofN 3) = hframe (ofN v1) σ1 (ofN 7) := by
    rw [hframe_reanchor, hτ2_3]
  refine pair2_gathers (by omega) e ρ hρ r0 (t + (k - 1)) (frameT v1 (permTuple σ1) 1) (σ1 * τ2) hr0_last ?_
  intro r
  rw [hinv (k - 1) (by omega) le_rfl r, hv2_0, hv2_3]
  by_cases hr : r = r0
  · subst hr; simp
  · rw [ite_eq_right hr, ite_eq_right hr]
    obtain ⟨m, hm, hmr⟩ := rrAct_hits hk ρ t r
    have hm_ne : m ≠ k - 1 := fun h => hr (hmr.symm.trans (by rw [h, hr0_last]))
    rw [ite_eq_left ⟨m, by omega, hmr.symm⟩]

/-- **Phase rotator from `Pair4 = {0, 15}`** (`r0` unique singleton at `15`, all others at `0`, `k ≥ 3`):
regardless of where `r0` sits in the RR queue, `u4` rotates until `r0` moves to `Pair3` -> gathers! -/
theorem pair4_gathers {k : ℕ} {hk : 1 ≤ k} {c : Fin k → W4} (hk3 : 3 ≤ k)
    (e : HExecution Models.axes_hypercube_rr ⟨4, by decide, k, hk, c⟩ u4)
    (ρ : Equiv.Perm (Fin k))
    (hρ : ∀ t : ℕ, ∀ j : Fin k, t % k = j.val → e.active t = {ρ j})
    (r0 : Fin k) (t : ℕ) (v : Fin 16) (σ : Equiv.Perm (Fin 4))
    (hpos : ∀ r, e.pos t r = if r = r0 then hframe (ofN v) σ (ofN 15) else hframe (ofN v) σ (ofN 0)) :
    Gathers e.pos := by
  obtain ⟨m, hm, hhit⟩ := rrAct_hits hk ρ t r0
  induction m using Nat.strong_induction_on generalizing t v σ with
  | _ m ih =>
    have hM0 : MatchesMask (e.pos t) mPair4 v σ := by
      intro x; constructor
      · rintro ⟨r, hr⟩; rw [hpos r] at hr; split_ifs at hr
        · have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
        · have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
      · intro hb
        have hx : x = 0 ∨ x = 15 := by revert x hb; decide
        rcases hx with rfl | rfl
        · let r1 := rrAct hk ρ (t + if m = 0 then 1 else 0)
          have hne : r1 ≠ r0 := by
            by_cases hm0 : m = 0
            · subst hm0; intro h
              have := rrAct_inj_lt hk ρ t 1 0 (by omega) (by omega) (h.trans (by simpa using hhit.symm)); omega
            · intro h; simp only [r1, hm0, ↓reduceIte] at h
              have := rrAct_inj_lt hk ρ t 0 m (by omega) hm (h.trans hhit.symm); omega
          exact ⟨r1, by rw [hpos r1, ite_eq_right hne]⟩
        · exact ⟨r0, by rw [hpos r0, ite_eq_left rfl]⟩
    cases m with
    | zero =>
      have hr0_now : rrAct hk ρ t = r0 := by rwa [Nat.add_zero] at hhit
      obtain ⟨u1, hu1, hdst⟩ := u4_step (e.pos t) mPair4 v σ (e.frame t r0) 15 [7, 11, 13, 14] hM0 chk_pair4_15
      have hex : ∃ τ : Equiv.Perm (Fin 4),
          hframe (ofN 0) τ (ofN 0) = ofN 0 ∧ hframe (ofN 0) τ (ofN 7) = ofN u1 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu1
        rcases hu1 with rfl | rfl | rfl | rfl
        · exact ⟨1, by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide⟩
        · exact ⟨Equiv.swap 2 3, by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide⟩
        · exact ⟨Equiv.swap 1 3, by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide⟩
        · exact ⟨Equiv.swap 0 3, by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide⟩
      obtain ⟨τ, hτ0, hτ7⟩ := hex
      refine pair3_gathers hk3 e ρ hρ r0 (t + 1) (frameT v (permTuple σ) 0) (σ * τ) ?_ ?_
      · rw [show t + 1 + (k - 1) = t + k by omega, rrAct_add_k, hr0_now]
      · intro r
        rw [rr_step_eq e ρ hρ t, hr0_now, hpos r0, ite_eq_left rfl, hdst,
          hframe_reanchor, hframe_reanchor, hτ0, hτ7]
        by_cases hr : r = r0
        · subst hr; simp
        · simp [hpos r, hr]
    | succ m' =>
      let r1 := rrAct hk ρ t
      have hr1_ne : r1 ≠ r0 := fun h => by
        have := rrAct_inj_lt hk ρ t 0 (m' + 1) (by omega) hm (h.trans hhit.symm); omega
      obtain ⟨u1, hu1, hdst1⟩ := u4_step (e.pos t) mPair4 v σ (e.frame t r1) 0 [1, 2, 4, 8] hM0 chk_pair4_0
      have hex : ∃ τ : Equiv.Perm (Fin 4),
          hframe (ofN 0) τ (ofN 0) = ofN 0 ∧
          hframe (ofN 0) τ (ofN 15) = ofN 15 ∧
          hframe (ofN 0) τ (ofN 2) = ofN u1 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu1
        rcases hu1 with rfl | rfl | rfl | rfl
        · exact ⟨Equiv.swap 0 1, by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide⟩
        · exact ⟨1, by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide⟩
        · exact ⟨Equiv.swap 1 2, by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide⟩
        · exact ⟨Equiv.swap 1 3, by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide⟩
      obtain ⟨τ, hτ0, hτ15, hτ2⟩ := hex
      let v1 := frameT v (permTuple σ) 0
      let σ1 := σ * τ
      have hv1_0 : hframe (ofN v1) σ1 (ofN 0) = hframe (ofN v) σ (ofN 0) := by rw [hframe_reanchor, hτ0]
      have hv1_15 : hframe (ofN v1) σ1 (ofN 15) = hframe (ofN v) σ (ofN 15) := by rw [hframe_reanchor, hτ15]
      have hv1_2 : hframe (ofN v1) σ1 (ofN 2) = hframe (ofN v) σ (ofN u1) := by rw [hframe_reanchor, hτ2]
      -- Find a third robot r2 ≠ r0, r1 (still at 0!)
      have hex_r2 : ∃ r2, r2 ≠ r0 ∧ r2 ≠ r1 := by
        let a := rrAct hk ρ (t + 1)
        let b := rrAct hk ρ (t + 2)
        by_cases ha : a = r0
        · refine ⟨b, ?_, ?_⟩
          · intro h; have := rrAct_inj_lt hk ρ t 2 1 (by omega) (by omega) (h.trans ha.symm); omega
          · intro h; have := rrAct_inj_lt hk ρ t 2 0 (by omega) (by omega) h; omega
        · refine ⟨a, ha, ?_⟩
          intro h; have := rrAct_inj_lt hk ρ t 1 0 (by omega) (by omega) h; omega
      obtain ⟨r2, hr2_0, hr2_1⟩ := hex_r2
      -- State at t + 1 .. t + k is T134 = {0, 2, 15}, constant during rounds t+1 .. t+k-1!
      have hpos1 : ∀ r, e.pos (t + 1) r =
          if r = r0 then hframe (ofN v1) σ1 (ofN 15)
          else if r = r1 then hframe (ofN v1) σ1 (ofN 2)
          else hframe (ofN v1) σ1 (ofN 0) := by
        intro r
        rw [rr_step_eq e ρ hρ t]
        change Function.update (e.pos t) r1 _ r = _
        rw [hpos r1, ite_eq_right hr1_ne, hdst1, hv1_0, hv1_15, hv1_2]
        by_cases hr : r = r1
        · subst hr; simp [hr1_ne]
        · rw [Function.update_of_ne hr, hpos r]; by_cases hr0 : r = r0 <;> simp [hr0, hr]
      have hstay_k : ∀ s, 1 ≤ s → s ≤ k → e.pos (t + s) = e.pos (t + 1) := by
        intro s hs1 hsk
        induction s with
        | zero => omega
        | succ s ih =>
          by_cases hs0 : s = 0
          · subst hs0; rfl
          · have hprev := ih (by omega) (by omega)
            let rs := rrAct hk ρ (t + s)
            have hrs_ne1 : rs ≠ r1 := fun h => by
              have := rrAct_inj_lt hk ρ t s 0 (by omega) (by omega) h; omega
            have hM : MatchesMask (e.pos (t + 1)) mT134 v1 σ1 := by
              intro x; constructor
              · rintro ⟨r, hr⟩; rw [hpos1 r] at hr; split_ifs at hr
                · have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
                · have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
                · have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
              · intro hb
                have hx : x = 0 ∨ x = 2 ∨ x = 15 := by revert x hb; decide
                rcases hx with rfl | rfl | rfl
                · exact ⟨r2, by rw [hpos1 r2, ite_eq_right hr2_0, ite_eq_right hr2_1]⟩
                · exact ⟨r1, by rw [hpos1 r1, ite_eq_right hr1_ne, ite_eq_left rfl]⟩
                · exact ⟨r0, by rw [hpos1 r0, ite_eq_left rfl]⟩
            rw [show t + (s + 1) = (t + s) + 1 by omega, rr_step_eq e ρ hρ (t + s), hprev]
            change Function.update (e.pos (t + 1)) rs _ = e.pos (t + 1)
            by_cases hrs0 : rs = r0
            · have hdst := u4_stay (e.pos (t + 1)) mT134 v1 σ1 (e.frame (t + s) rs) 15 hM chk_t134_15
              rw [show e.pos (t + 1) rs = hframe (ofN v1) σ1 (ofN 15) by rw [hpos1 rs, ite_eq_left hrs0],
                hdst, Function.update_eq_self_iff, hpos1 rs, ite_eq_left hrs0]
            · have hdst := u4_stay (e.pos (t + 1)) mT134 v1 σ1 (e.frame (t + s) rs) 0 hM chk_t134_0
              rw [show e.pos (t + 1) rs = hframe (ofN v1) σ1 (ofN 0) by rw [hpos1 rs, ite_eq_right hrs0, ite_eq_right hrs_ne1],
                hdst, Function.update_eq_self_iff, hpos1 rs, ite_eq_right hrs0, ite_eq_right hrs_ne1]
      -- At round t + k, r1 is active again at 2 and returns to 0!
      have htk : e.pos (t + k) = e.pos (t + 1) := hstay_k k (by omega) le_rfl
      have hM : MatchesMask (e.pos (t + 1)) mT134 v1 σ1 := by
        intro x; constructor
        · rintro ⟨r, hr⟩; rw [hpos1 r] at hr; split_ifs at hr
          · have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
          · have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
          · have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
        · intro hb
          have hx : x = 0 ∨ x = 2 ∨ x = 15 := by revert x hb; decide
          rcases hx with rfl | rfl | rfl
          · exact ⟨r2, by rw [hpos1 r2, ite_eq_right hr2_0, ite_eq_right hr2_1]⟩
          · exact ⟨r1, by rw [hpos1 r1, ite_eq_right hr1_ne, ite_eq_left rfl]⟩
          · exact ⟨r0, by rw [hpos1 r0, ite_eq_left rfl]⟩
      obtain ⟨u2, hu2, hdst2⟩ := u4_step (e.pos (t + 1)) mT134 v1 σ1 (e.frame (t + k) r1) 2 [0] hM chk_t134_2
      simp only [List.mem_singleton] at hu2; subst hu2
      have hpos_next : ∀ r, e.pos (t + k + 1) r =
          if r = r0 then hframe (ofN v) σ (ofN 15) else hframe (ofN v) σ (ofN 0) := by
        intro r
        rw [rr_step_eq e ρ hρ (t + k), htk, rrAct_add_k]
        change Function.update (e.pos (t + 1)) r1 _ r = _
        rw [show e.pos (t + 1) r1 = hframe (ofN v1) σ1 (ofN 2) by rw [hpos1 r1, ite_eq_right hr1_ne, ite_eq_left rfl],
          hdst2, hv1_0]
        by_cases hr : r = r1
        · subst hr; simp [hr1_ne]
        · rw [Function.update_of_ne hr, hpos1 r, hv1_0, hv1_15]
          by_cases hr0 : r = r0 <;> simp [hr0, hr]
      exact ih m' (by omega) (t + k + 1) v σ hpos_next (by omega)
        (by rw [show t + k + 1 + m' = t + (m' + 1) + k by omega, rrAct_add_k]; exact hhit)

/-- From any subset of `{0, 2, 4, 15}` containing `0` and `15` with `r0` unique singleton at `15`,
robots at `2` and `4` drain into `0`, reaching `Pair4` -> gathers! -/
theorem t233w_gathers {k : ℕ} {hk : 1 ≤ k} {c : Fin k → W4} (hk3 : 3 ≤ k)
    (e : HExecution Models.axes_hypercube_rr ⟨4, by decide, k, hk, c⟩ u4)
    (ρ : Equiv.Perm (Fin k))
    (hρ : ∀ t : ℕ, ∀ j : Fin k, t % k = j.val → e.active t = {ρ j})
    (r0 : Fin k) (t : ℕ) (v : Fin 16) (σ : Equiv.Perm (Fin 4))
    (hsub : ∀ r, e.pos t r = hframe (ofN v) σ (ofN 0) ∨ e.pos t r = hframe (ofN v) σ (ofN 2) ∨
                 e.pos t r = hframe (ofN v) σ (ofN 4) ∨ e.pos t r = hframe (ofN v) σ (ofN 15))
    (h0 : ∃ r, e.pos t r = hframe (ofN v) σ (ofN 0))
    (hr0 : e.pos t r0 = hframe (ofN v) σ (ofN 15))
    (huniq : ∀ r, e.pos t r = hframe (ofN v) σ (ofN 15) → r = r0) :
    Gathers e.pos := by
  let P : W4 → Prop := fun w => w = hframe (ofN v) σ (ofN 2) ∨ w = hframe (ofN v) σ (ofN 4)
  classical
  generalize hn : countP4 (e.pos t) P = n
  induction n using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    by_cases h24 : ∃ r, P (e.pos t r)
    · -- At least one of 2, 4 is occupied
      by_cases h2 : ∃ r, e.pos t r = hframe (ofN v) σ (ofN 2)
      · by_cases h4 : ∃ r, e.pos t r = hframe (ofN v) σ (ofN 4)
        · -- Both 2 and 4 occupied: mT233w
          have hM : MatchesMask (e.pos t) mT233w v σ := by
            intro x; constructor
            · rintro ⟨r, hr⟩
              rcases hsub r with h | h | h | h <;> rw [h] at hr
              · have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
              · have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
              · have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
              · have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
            · intro hb
              have hx : x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 15 := by revert x hb; decide
              rcases hx with rfl | rfl | rfl | rfl
              exacts [h0, h2, h4, ⟨r0, hr0⟩]
          let Stay : W4 → Prop := fun w => ¬ P w
          obtain ⟨t', _, hpt', hact_not_stay⟩ := rr_wait e ρ hρ t Stay (fun j π hj => by
            rcases hsub j with h | h | h | h
            · rw [h]; exact u4_stay _ mT233w v σ π 0 hM chk_t233w_0
            · exact (hj (Or.inl h)).elim
            · exact (hj (Or.inr h)).elim
            · rw [h]; exact u4_stay _ mT233w v σ π 15 hM chk_t233w_15) (by
            obtain ⟨r, hr⟩ := h24; exact ⟨r, not_not.mpr hr⟩)
          let ra := rrAct hk ρ t'
          have hra_P : P (e.pos t ra) := by
            have := not_not.mp hact_not_stay; rwa [hpt'] at this
          have hdst : hdest (e.pos t ra) (e.frame t' ra)
              (u4.move 4 (hview .none (e.pos t) (e.pos t ra) (e.frame t' ra))) =
              hframe (ofN v) σ (ofN 0) := by
            rcases hra_P with h | h
            · rw [h]
              obtain ⟨u', hu', heq⟩ := u4_step (e.pos t) mT233w v σ (e.frame t' ra) 2 [0] hM chk_t233w_2
              simp only [List.mem_singleton] at hu'; rw [heq, hu']
            · rw [h]
              obtain ⟨u', hu', heq⟩ := u4_step (e.pos t) mT233w v σ (e.frame t' ra) 4 [0] hM chk_t233w_4
              simp only [List.mem_singleton] at hu'; rw [heq, hu']
          have hupd : e.pos (t' + 1) = Function.update (e.pos t) ra (hframe (ofN v) σ (ofN 0)) := by
            rw [rr_step_eq e ρ hρ t', hpt', hdst]
          have hnotP0 : ¬ P (hframe (ofN v) σ (ofN 0)) := by
            rintro (h | h) <;> exact absurd (ofN_inj (hframe_inj4 _ _ h)) (by decide)
          have hdec : countP4 (e.pos (t' + 1)) P + 1 = n := by
            rw [hupd, ← hn]; exact countP4_update_dec (e.pos t) P ra _ hra_P hnotP0
          have hra_ne0 : ra ≠ r0 := by
            intro heq; subst heq; rw [hr0] at hra_P
            rcases hra_P with h | h <;> exact absurd (ofN_inj (hframe_inj4 _ _ h)) (by decide)
          exact ih (countP4 (e.pos (t' + 1)) P) (by omega) (t' + 1)
            (fun r => by
              rw [hupd]; by_cases hr : r = ra
              · subst hr; rw [Function.update_self]; exact Or.inl rfl
              · rw [Function.update_of_ne hr]; exact hsub r)
            ⟨ra, by rw [hupd, Function.update_self]⟩
            (by rw [hupd, Function.update_of_ne hra_ne0.symm, hr0])
            (fun r hr => by
              rw [hupd] at hr
              by_cases hrr : r = ra
              · subst hrr; rw [Function.update_self] at hr; exact absurd (ofN_inj (hframe_inj4 _ _ hr)) (by decide)
              · rw [Function.update_of_ne hrr] at hr; exact huniq r hr) rfl
        · -- Only 2 occupied: mT134
          have hM : MatchesMask (e.pos t) mT134 v σ := by
            intro x; constructor
            · rintro ⟨r, hr⟩
              rcases hsub r with h | h | h | h <;> rw [h] at hr
              · have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
              · have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
              · exact (h4 ⟨r, h⟩).elim
              · have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
            · intro hb
              have hx : x = 0 ∨ x = 2 ∨ x = 15 := by revert x hb; decide
              rcases hx with rfl | rfl | rfl
              exacts [h0, h2, ⟨r0, hr0⟩]
          let Stay : W4 → Prop := fun w => ¬ P w
          obtain ⟨t', _, hpt', hact_not_stay⟩ := rr_wait e ρ hρ t Stay (fun j π hj => by
            rcases hsub j with h | h | h | h
            · rw [h]; exact u4_stay _ mT134 v σ π 0 hM chk_t134_0
            · exact (hj (Or.inl h)).elim
            · exact (hj (Or.inr h)).elim
            · rw [h]; exact u4_stay _ mT134 v σ π 15 hM chk_t134_15) (by
            obtain ⟨r, hr⟩ := h24; exact ⟨r, not_not.mpr hr⟩)
          let ra := rrAct hk ρ t'
          have hra_P : P (e.pos t ra) := by
            have := not_not.mp hact_not_stay; rwa [hpt'] at this
          have hra_2 : e.pos t ra = hframe (ofN v) σ (ofN 2) :=
            hra_P.resolve_right (fun h => h4 ⟨ra, h⟩)
          obtain ⟨u', hu', hdst⟩ := u4_step (e.pos t) mT134 v σ (e.frame t' ra) 2 [0] hM chk_t134_2
          simp only [List.mem_singleton] at hu'; subst hu'
          have hupd : e.pos (t' + 1) = Function.update (e.pos t) ra (hframe (ofN v) σ (ofN 0)) := by
            rw [rr_step_eq e ρ hρ t', hpt', hra_2, hdst]
          have hnotP0 : ¬ P (hframe (ofN v) σ (ofN 0)) := by
            rintro (h | h) <;> exact absurd (ofN_inj (hframe_inj4 _ _ h)) (by decide)
          have hdec : countP4 (e.pos (t' + 1)) P + 1 = n := by
            rw [hupd, ← hn]; exact countP4_update_dec (e.pos t) P ra _ hra_P hnotP0
          have hra_ne0 : ra ≠ r0 := by
            intro heq; subst heq; rw [hr0] at hra_2; exact absurd (ofN_inj (hframe_inj4 _ _ hra_2)) (by decide)
          exact ih (countP4 (e.pos (t' + 1)) P) (by omega) (t' + 1)
            (fun r => by
              rw [hupd]; by_cases hr : r = ra
              · subst hr; rw [Function.update_self]; exact Or.inl rfl
              · rw [Function.update_of_ne hr]; exact hsub r)
            ⟨ra, by rw [hupd, Function.update_self]⟩
            (by rw [hupd, Function.update_of_ne hra_ne0.symm, hr0])
            (fun r hr => by
              rw [hupd] at hr
              by_cases hrr : r = ra
              · subst hrr; rw [Function.update_self] at hr; exact absurd (ofN_inj (hframe_inj4 _ _ hr)) (by decide)
              · rw [Function.update_of_ne hrr] at hr; exact huniq r hr) rfl
      · -- Only 4 occupied: swap 1 and 2 so 4 becomes 2 -> mT134!
        have h4 : ∃ r, e.pos t r = hframe (ofN v) σ (ofN 4) := by
          obtain ⟨r, hr⟩ := h24; exact ⟨r, hr.resolve_left (fun h => h2 ⟨r, h⟩)⟩
        let τ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
        have hτ0 : hframe (ofN 0) τ (ofN 0) = ofN 0 := by funext i; fin_cases i <;> decide
        have hτ2 : hframe (ofN 0) τ (ofN 2) = ofN 4 := by funext i; fin_cases i <;> decide
        have hτ15 : hframe (ofN 0) τ (ofN 15) = ofN 15 := by funext i; fin_cases i <;> decide
        let v1 := frameT v (permTuple σ) 0
        let σ1 := σ * τ
        have hv1_0 : hframe (ofN v1) σ1 (ofN 0) = hframe (ofN v) σ (ofN 0) := by rw [hframe_reanchor, hτ0]
        have hv1_2 : hframe (ofN v1) σ1 (ofN 2) = hframe (ofN v) σ (ofN 4) := by rw [hframe_reanchor, hτ2]
        have hv1_15 : hframe (ofN v1) σ1 (ofN 15) = hframe (ofN v) σ (ofN 15) := by rw [hframe_reanchor, hτ15]
        have hM : MatchesMask (e.pos t) mT134 v1 σ1 := by
          intro x; constructor
          · rintro ⟨r, hr⟩
            rcases hsub r with h | h | h | h
            · rw [h, ← hv1_0] at hr; have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
            · exact (h2 ⟨r, h⟩).elim
            · rw [h, ← hv1_2] at hr; have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
            · rw [h, ← hv1_15] at hr; have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
          · intro hb
            have hx : x = 0 ∨ x = 2 ∨ x = 15 := by revert x hb; decide
            rcases hx with rfl | rfl | rfl
            · rw [hv1_0]; exact h0
            · rw [hv1_2]; exact h4
            · rw [hv1_15]; exact ⟨r0, hr0⟩
        let Stay : W4 → Prop := fun w => ¬ P w
        obtain ⟨t', _, hpt', hact_not_stay⟩ := rr_wait e ρ hρ t Stay (fun j π hj => by
          rcases hsub j with h | h | h | h
          · rw [h, ← hv1_0]; exact u4_stay _ mT134 v1 σ1 π 0 hM chk_t134_0
          · exact (hj (Or.inl h)).elim
          · exact (hj (Or.inr h)).elim
          · rw [h, ← hv1_15]; exact u4_stay _ mT134 v1 σ1 π 15 hM chk_t134_15) (by
          obtain ⟨r, hr⟩ := h24; exact ⟨r, not_not.mpr hr⟩)
        let ra := rrAct hk ρ t'
        have hra_P : P (e.pos t ra) := by
          have := not_not.mp hact_not_stay; rwa [hpt'] at this
        have hra_4 : e.pos t ra = hframe (ofN v1) σ1 (ofN 2) := by
          rw [hv1_2]; exact hra_P.resolve_left (fun h => h2 ⟨ra, h⟩)
        obtain ⟨u', hu', hdst⟩ := u4_step (e.pos t) mT134 v1 σ1 (e.frame t' ra) 2 [0] hM chk_t134_2
        simp only [List.mem_singleton] at hu'; subst hu'
        have hupd : e.pos (t' + 1) = Function.update (e.pos t) ra (hframe (ofN v) σ (ofN 0)) := by
          rw [rr_step_eq e ρ hρ t', hpt', hra_4, hdst, hv1_0]
        have hnotP0 : ¬ P (hframe (ofN v) σ (ofN 0)) := by
          rintro (h | h) <;> exact absurd (ofN_inj (hframe_inj4 _ _ h)) (by decide)
        have hdec : countP4 (e.pos (t' + 1)) P + 1 = n := by
          rw [hupd, ← hn]; exact countP4_update_dec (e.pos t) P ra _ hra_P hnotP0
        have hra_ne0 : ra ≠ r0 := by
          intro heq; subst heq; rw [hr0, hv1_2] at hra_4; exact absurd (ofN_inj (hframe_inj4 _ _ hra_4)) (by decide)
        exact ih (countP4 (e.pos (t' + 1)) P) (by omega) (t' + 1)
          (fun r => by
            rw [hupd]; by_cases hr : r = ra
            · subst hr; rw [Function.update_self]; exact Or.inl rfl
            · rw [Function.update_of_ne hr]; exact hsub r)
          ⟨ra, by rw [hupd, Function.update_self]⟩
          (by rw [hupd, Function.update_of_ne hra_ne0.symm, hr0])
          (fun r hr => by
            rw [hupd] at hr
            by_cases hrr : r = ra
            · subst hrr; rw [Function.update_self] at hr; exact absurd (ofN_inj (hframe_inj4 _ _ hr)) (by decide)
            · rw [Function.update_of_ne hrr] at hr; exact huniq r hr) rfl
    · -- Neither 2 nor 4 occupied -> Pair4!
      push Not at h24
      refine pair4_gathers hk3 e ρ hρ r0 t v σ (fun r => ?_)
      by_cases hr : r = r0
      · subst hr; rw [ite_eq_left rfl, hr0]
      · rw [ite_eq_right hr]
        rcases hsub r with h | h | h | h
        · exact h
        · exact (h24 r (Or.inl h)).elim
        · exact (h24 r (Or.inr h)).elim
        · exact (hr (huniq r h)).elim

/-- From `T233 = {2, 4, 9}` with unique singleton `r0` at `9`: `2` or `4` moves to `6` -> `t233w_gathers`! -/
theorem t233_gathers {k : ℕ} {hk : 1 ≤ k} {c : Fin k → W4} (hk3 : 3 ≤ k)
    (e : HExecution Models.axes_hypercube_rr ⟨4, by decide, k, hk, c⟩ u4)
    (ρ : Equiv.Perm (Fin k))
    (hρ : ∀ t : ℕ, ∀ j : Fin k, t % k = j.val → e.active t = {ρ j})
    (r0 : Fin k) (t : ℕ) (v : Fin 16) (σ : Equiv.Perm (Fin 4))
    (hM : MatchesMask (e.pos t) mT233 v σ)
    (hr0 : e.pos t r0 = hframe (ofN v) σ (ofN 9))
    (huniq : ∀ r, e.pos t r = hframe (ofN v) σ (ofN 9) → r = r0) :
    Gathers e.pos := by
  have hsub : ∀ r, e.pos t r = hframe (ofN v) σ (ofN 2) ∨
                   e.pos t r = hframe (ofN v) σ (ofN 4) ∨
                   e.pos t r = hframe (ofN v) σ (ofN 9) := by
    intro r
    have hx : hasBit mT233 (toN (hframe (ofN 0) σ.symm (fun i => xor (ofN v i) (e.pos t r i)))) = true := by
      rw [← hM]
      refine ⟨r, ?_⟩
      rw [ofN_toN]
      funext i; simp [hframe, ofN]
    generalize hy : toN (hframe (ofN 0) σ.symm (fun i => xor (ofN v i) (e.pos t r i))) = y at hx
    have hre : e.pos t r = hframe (ofN v) σ (ofN y) := by
      rw [← hy, ofN_toN]; funext i; simp [hframe, ofN]
    have hy' : y = 2 ∨ y = 4 ∨ y = 9 := (show ∀ z : Fin 16, hasBit mT233 z = true → z = 2 ∨ z = 4 ∨ z = 9 by decide) y hx
    rcases hy' with rfl | rfl | rfl <;> simp [hre]
  obtain ⟨r2, hr2⟩ := (hM 2).mpr (by decide)
  let Stay : W4 → Prop := fun w => w = hframe (ofN v) σ (ofN 9)
  obtain ⟨t', _, hpt', hact_not_stay⟩ := rr_wait e ρ hρ t Stay (fun j π hj => by
    rw [hj]; exact u4_stay _ mT233 v σ π 9 hM chk_t233_9) ⟨r2, by
    intro h; rw [hr2] at h; exact absurd (ofN_inj (hframe_inj4 _ _ h)) (by decide)⟩
  let ra := rrAct hk ρ t'
  have hra_24 : e.pos t ra = hframe (ofN v) σ (ofN 2) ∨ e.pos t ra = hframe (ofN v) σ (ofN 4) := by
    rcases hsub ra with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hact_not_stay (by rw [hpt']; exact h)).elim
  have hdst : hdest (e.pos t ra) (e.frame t' ra)
      (u4.move 4 (hview .none (e.pos t) (e.pos t ra) (e.frame t' ra))) =
      hframe (ofN v) σ (ofN 6) := by
    rcases hra_24 with h | h
    · rw [h]
      obtain ⟨u', hu', heq⟩ := u4_step (e.pos t) mT233 v σ (e.frame t' ra) 2 [6] hM chk_t233_2
      simp only [List.mem_singleton] at hu'; rw [heq, hu']
    · rw [h]
      obtain ⟨u', hu', heq⟩ := u4_step (e.pos t) mT233 v σ (e.frame t' ra) 4 [6] hM chk_t233_4
      simp only [List.mem_singleton] at hu'; rw [heq, hu']
  have hupd : e.pos (t' + 1) = Function.update (e.pos t) ra (hframe (ofN v) σ (ofN 6)) := by
    rw [rr_step_eq e ρ hρ t', hpt', hdst]
  -- Re-anchor (w = 6, τ = 1): 6 ↦ 0, 9 ↦ 15, 2 ↦ 4, 4 ↦ 2
  have h6_0 : hframe (ofN 6) 1 (ofN 0) = ofN 6 := by funext i; fin_cases i <;> decide
  have h6_15 : hframe (ofN 6) 1 (ofN 15) = ofN 9 := by funext i; fin_cases i <;> decide
  have h6_4 : hframe (ofN 6) 1 (ofN 4) = ofN 2 := by funext i; fin_cases i <;> decide
  have h6_2 : hframe (ofN 6) 1 (ofN 2) = ofN 4 := by funext i; fin_cases i <;> decide
  let v1 := frameT v (permTuple σ) 6
  have hv1_0 : hframe (ofN v1) σ (ofN 0) = hframe (ofN v) σ (ofN 6) := by
    simpa using (hframe_reanchor v 6 σ 1 0).trans (by rw [h6_0])
  have hv1_15 : hframe (ofN v1) σ (ofN 15) = hframe (ofN v) σ (ofN 9) := by
    simpa using (hframe_reanchor v 6 σ 1 15).trans (by rw [h6_15])
  have hv1_4 : hframe (ofN v1) σ (ofN 4) = hframe (ofN v) σ (ofN 2) := by
    simpa using (hframe_reanchor v 6 σ 1 4).trans (by rw [h6_4])
  have hv1_2 : hframe (ofN v1) σ (ofN 2) = hframe (ofN v) σ (ofN 4) := by
    simpa using (hframe_reanchor v 6 σ 1 2).trans (by rw [h6_2])
  have hra_ne0 : ra ≠ r0 := by
    intro heq; subst heq; rw [hr0] at hra_24
    rcases hra_24 with h | h <;> exact absurd (ofN_inj (hframe_inj4 _ _ h)) (by decide)
  refine t233w_gathers hk3 e ρ hρ r0 (t' + 1) v1 σ ?_ ?_ ?_ ?_
  · intro r
    rw [hupd, hv1_0, hv1_2, hv1_4, hv1_15]
    by_cases hr : r = ra
    · subst hr; rw [Function.update_self]; exact Or.inl rfl
    · rw [Function.update_of_ne hr]
      rcases hsub r with h | h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
  · exact ⟨ra, by rw [hupd, Function.update_self, hv1_0]⟩
  · rw [hupd, Function.update_of_ne hra_ne0.symm, hv1_15, hr0]
  · intro r hr
    rw [hupd, hv1_15] at hr
    by_cases hrr : r = ra
    · subst hrr; rw [Function.update_self] at hr; exact absurd (ofN_inj (hframe_inj4 _ _ hr)) (by decide)
    · rw [Function.update_of_ne hrr] at hr; exact huniq r hr

/-- From `A1 = {0, 2, 4, 11}` with unique singleton `r0` at `11`: `r0` moves to `15` -> `t233w_gathers`! -/
theorem a1_gathers {k : ℕ} {hk : 1 ≤ k} {c : Fin k → W4} (hk3 : 3 ≤ k)
    (e : HExecution Models.axes_hypercube_rr ⟨4, by decide, k, hk, c⟩ u4)
    (ρ : Equiv.Perm (Fin k))
    (hρ : ∀ t : ℕ, ∀ j : Fin k, t % k = j.val → e.active t = {ρ j})
    (r0 : Fin k) (t : ℕ) (v : Fin 16) (σ : Equiv.Perm (Fin 4))
    (hM : MatchesMask (e.pos t) mA1 v σ)
    (hr0 : e.pos t r0 = hframe (ofN v) σ (ofN 11))
    (huniq : ∀ r, e.pos t r = hframe (ofN v) σ (ofN 11) → r = r0) :
    Gathers e.pos := by
  have hsub : ∀ r, e.pos t r = hframe (ofN v) σ (ofN 0) ∨ e.pos t r = hframe (ofN v) σ (ofN 2) ∨
                   e.pos t r = hframe (ofN v) σ (ofN 4) ∨ e.pos t r = hframe (ofN v) σ (ofN 11) := by
    intro r
    have hx : hasBit mA1 (toN (hframe (ofN 0) σ.symm (fun i => xor (ofN v i) (e.pos t r i)))) = true := by
      rw [← hM]; exact ⟨r, by rw [ofN_toN]; funext i; simp [hframe, ofN]⟩
    generalize hy : toN (hframe (ofN 0) σ.symm (fun i => xor (ofN v i) (e.pos t r i))) = y at hx
    have hre : e.pos t r = hframe (ofN v) σ (ofN y) := by
      rw [← hy, ofN_toN]; funext i; simp [hframe, ofN]
    have hy' : y = 0 ∨ y = 2 ∨ y = 4 ∨ y = 11 := (show ∀ z : Fin 16, hasBit mA1 z = true → z = 0 ∨ z = 2 ∨ z = 4 ∨ z = 11 by decide) y hx
    rcases hy' with rfl | rfl | rfl | rfl <;> simp [hre]
  let Stay : W4 → Prop := fun w => w ≠ hframe (ofN v) σ (ofN 11)
  obtain ⟨t', _, hpt', hact_not_stay⟩ := rr_wait e ρ hρ t Stay (fun j π hj => by
    rcases hsub j with h | h | h | h
    · rw [h]; exact u4_stay _ mA1 v σ π 0 hM chk_a1_0
    · rw [h]; exact u4_stay _ mA1 v σ π 2 hM chk_a1_2
    · rw [h]; exact u4_stay _ mA1 v σ π 4 hM chk_a1_4
    · exact (hj h).elim) ⟨r0, by simp [Stay, hr0]⟩
  have hact_r0 : rrAct hk ρ t' = r0 := huniq _ (by rw [← hpt']; exact not_not.mp hact_not_stay)
  obtain ⟨u', hu', hdst⟩ := u4_step (e.pos t) mA1 v σ (e.frame t' r0) 11 [15] hM chk_a1_11
  simp only [List.mem_singleton] at hu'; subst hu'
  have hupd : e.pos (t' + 1) = Function.update (e.pos t) r0 (hframe (ofN v) σ (ofN 15)) := by
    rw [rr_step_eq e ρ hρ t', hpt', hact_r0, hr0, hdst]
  obtain ⟨r_zero, hr_zero⟩ := (hM 0).mpr (by decide)
  have hr_zero_ne : r_zero ≠ r0 := fun h => by
    rw [h, hr0] at hr_zero; exact absurd (ofN_inj (hframe_inj4 _ _ hr_zero)) (by decide)
  refine t233w_gathers hk3 e ρ hρ r0 (t' + 1) v σ ?_ ⟨r_zero, by rw [hupd, Function.update_of_ne hr_zero_ne, hr_zero]⟩
    (by rw [hupd, Function.update_self]) ?_
  · intro r; rw [hupd]; by_cases hr : r = r0
    · subst hr; simp
    · rw [Function.update_of_ne hr]
      rcases hsub r with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact (hr (huniq r h)).elim
  · intro r hr; rw [hupd] at hr
    by_cases hrr : r = r0
    · exact hrr
    · rw [Function.update_of_ne hrr] at hr
      rcases hsub r with h | h | h | h <;> rw [h] at hr <;> exact absurd (ofN_inj (hframe_inj4 _ _ hr)) (by decide)

/-- From `A0 = {0, 2, 4, 9}` with unique singleton `r0` at `9`: `r0` moves to `11` or `13` -> `a1_gathers`! -/
theorem a0_gathers {k : ℕ} {hk : 1 ≤ k} {c : Fin k → W4} (hk3 : 3 ≤ k)
    (e : HExecution Models.axes_hypercube_rr ⟨4, by decide, k, hk, c⟩ u4)
    (ρ : Equiv.Perm (Fin k))
    (hρ : ∀ t : ℕ, ∀ j : Fin k, t % k = j.val → e.active t = {ρ j})
    (r0 : Fin k) (t : ℕ) (v : Fin 16) (σ : Equiv.Perm (Fin 4))
    (hM : MatchesMask (e.pos t) mA0 v σ)
    (hr0 : e.pos t r0 = hframe (ofN v) σ (ofN 9))
    (huniq : ∀ r, e.pos t r = hframe (ofN v) σ (ofN 9) → r = r0) :
    Gathers e.pos := by
  have hsub : ∀ r, e.pos t r = hframe (ofN v) σ (ofN 0) ∨ e.pos t r = hframe (ofN v) σ (ofN 2) ∨
                   e.pos t r = hframe (ofN v) σ (ofN 4) ∨ e.pos t r = hframe (ofN v) σ (ofN 9) := by
    intro r
    have hx : hasBit mA0 (toN (hframe (ofN 0) σ.symm (fun i => xor (ofN v i) (e.pos t r i)))) = true := by
      rw [← hM]; exact ⟨r, by rw [ofN_toN]; funext i; simp [hframe, ofN]⟩
    generalize hy : toN (hframe (ofN 0) σ.symm (fun i => xor (ofN v i) (e.pos t r i))) = y at hx
    have hre : e.pos t r = hframe (ofN v) σ (ofN y) := by
      rw [← hy, ofN_toN]; funext i; simp [hframe, ofN]
    have hy' : y = 0 ∨ y = 2 ∨ y = 4 ∨ y = 9 := (show ∀ z : Fin 16, hasBit mA0 z = true → z = 0 ∨ z = 2 ∨ z = 4 ∨ z = 9 by decide) y hx
    rcases hy' with rfl | rfl | rfl | rfl <;> simp [hre]
  let Stay : W4 → Prop := fun w => w ≠ hframe (ofN v) σ (ofN 9)
  obtain ⟨t', _, hpt', hact_not_stay⟩ := rr_wait e ρ hρ t Stay (fun j π hj => by
    rcases hsub j with h | h | h | h
    · rw [h]; exact u4_stay _ mA0 v σ π 0 hM chk_a0_0
    · rw [h]; exact u4_stay _ mA0 v σ π 2 hM chk_a0_2
    · rw [h]; exact u4_stay _ mA0 v σ π 4 hM chk_a0_4
    · exact (hj h).elim) ⟨r0, by simp [Stay, hr0]⟩
  have hact_r0 : rrAct hk ρ t' = r0 := huniq _ (by rw [← hpt']; exact not_not.mp hact_not_stay)
  obtain ⟨u', hu', hdst⟩ := u4_step (e.pos t) mA0 v σ (e.frame t' r0) 9 [11, 13] hM chk_a0_9
  have hupd : e.pos (t' + 1) = Function.update (e.pos t) r0 (hframe (ofN v) σ (ofN u')) := by
    rw [rr_step_eq e ρ hρ t', hpt', hact_r0, hr0, hdst]
  have hex : ∃ τ : Equiv.Perm (Fin 4),
      hframe (ofN 0) τ (ofN 0) = ofN 0 ∧
      (hframe (ofN 0) τ (ofN 2) = ofN 2 ∧ hframe (ofN 0) τ (ofN 4) = ofN 4 ∨
       hframe (ofN 0) τ (ofN 2) = ofN 4 ∧ hframe (ofN 0) τ (ofN 4) = ofN 2) ∧
      hframe (ofN 0) τ (ofN 11) = ofN u' := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
    rcases hu' with rfl | rfl
    · exact ⟨1, by funext i; fin_cases i <;> decide,
        Or.inl ⟨by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide⟩,
        by funext i; fin_cases i <;> decide⟩
    · exact ⟨Equiv.swap 1 2, by funext i; fin_cases i <;> decide,
        Or.inr ⟨by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide⟩,
        by funext i; fin_cases i <;> decide⟩
  obtain ⟨τ, hτ0, hτ24, hτ11⟩ := hex
  let v1 := frameT v (permTuple σ) 0
  let σ1 := σ * τ
  have hv1_0 : hframe (ofN v1) σ1 (ofN 0) = hframe (ofN v) σ (ofN 0) := by rw [hframe_reanchor, hτ0]
  have hv1_11 : hframe (ofN v1) σ1 (ofN 11) = hframe (ofN v) σ (ofN u') := by rw [hframe_reanchor, hτ11]
  have hv1_24 : (hframe (ofN v1) σ1 (ofN 2) = hframe (ofN v) σ (ofN 2) ∧
                 hframe (ofN v1) σ1 (ofN 4) = hframe (ofN v) σ (ofN 4)) ∨
                (hframe (ofN v1) σ1 (ofN 2) = hframe (ofN v) σ (ofN 4) ∧
                 hframe (ofN v1) σ1 (ofN 4) = hframe (ofN v) σ (ofN 2)) := by
    rcases hτ24 with ⟨h2, h4⟩ | ⟨h2, h4⟩
    · exact Or.inl ⟨by rw [hframe_reanchor, h2], by rw [hframe_reanchor, h4]⟩
    · exact Or.inr ⟨by rw [hframe_reanchor, h2], by rw [hframe_reanchor, h4]⟩
  obtain ⟨r_0, hr_0⟩ := (hM 0).mpr (by decide)
  obtain ⟨r_2, hr_2⟩ := (hM 2).mpr (by decide)
  obtain ⟨r_4, hr_4⟩ := (hM 4).mpr (by decide)
  have hne0 : r_0 ≠ r0 := fun h => by rw [h, hr0] at hr_0; exact absurd (ofN_inj (hframe_inj4 _ _ hr_0)) (by decide)
  have hne2 : r_2 ≠ r0 := fun h => by rw [h, hr0] at hr_2; exact absurd (ofN_inj (hframe_inj4 _ _ hr_2)) (by decide)
  have hne4 : r_4 ≠ r0 := fun h => by rw [h, hr0] at hr_4; exact absurd (ofN_inj (hframe_inj4 _ _ hr_4)) (by decide)
  refine a1_gathers hk3 e ρ hρ r0 (t' + 1) v1 σ1 ?_ (by rw [hupd, Function.update_self, hv1_11]) ?_
  · intro x; constructor
    · rintro ⟨r, hr⟩; rw [hupd] at hr
      by_cases hrr : r = r0
      · subst hrr; rw [Function.update_self, ← hv1_11] at hr
        have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
      · rw [Function.update_of_ne hrr] at hr
        rcases hsub r with h | h | h | h
        · rw [h, ← hv1_0] at hr; have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
        · rcases hv1_24 with ⟨h2, _⟩ | ⟨_, h4⟩
          · rw [h, ← h2] at hr; have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
          · rw [h, ← h4] at hr; have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
        · rcases hv1_24 with ⟨_, h4⟩ | ⟨h2, _⟩
          · rw [h, ← h4] at hr; have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
          · rw [h, ← h2] at hr; have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
        · exact (hrr (huniq r h)).elim
    · intro hb
      have hx : x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 11 := by revert x hb; decide
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨r_0, by rw [hupd, Function.update_of_ne hne0, hv1_0, hr_0]⟩
      · rcases hv1_24 with ⟨h2, _⟩ | ⟨h2, _⟩
        · exact ⟨r_2, by rw [hupd, Function.update_of_ne hne2, h2, hr_2]⟩
        · exact ⟨r_4, by rw [hupd, Function.update_of_ne hne4, h2, hr_4]⟩
      · rcases hv1_24 with ⟨_, h4⟩ | ⟨_, h4⟩
        · exact ⟨r_4, by rw [hupd, Function.update_of_ne hne4, h4, hr_4]⟩
        · exact ⟨r_2, by rw [hupd, Function.update_of_ne hne2, h4, hr_2]⟩
      · exact ⟨r0, by rw [hupd, Function.update_self, hv1_11]⟩
  · intro r hr; rw [hupd, hv1_11] at hr
    by_cases hrr : r = r0
    · exact hrr
    · rw [Function.update_of_ne hrr] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
      rcases hsub r with h | h | h | h <;> rw [h] at hr <;> rcases hu' with rfl | rfl <;>
        exact absurd (ofN_inj (hframe_inj4 _ _ hr)) (by decide)

/-- From `L_dup` (`{1, 2, 4, 9}`) or `L_dup0` (`{0, 1, 2, 4, 9}`) with unique singleton `r0` at `9`,
every robot at `1` drains onto `0`, reaching `A0 = {0, 2, 4, 9}` -> `a0_gathers`! -/
theorem ldup_gathers {k : ℕ} {hk : 1 ≤ k} {c : Fin k → W4} (hk3 : 3 ≤ k)
    (e : HExecution Models.axes_hypercube_rr ⟨4, by decide, k, hk, c⟩ u4)
    (ρ : Equiv.Perm (Fin k))
    (hρ : ∀ t : ℕ, ∀ j : Fin k, t % k = j.val → e.active t = {ρ j})
    (r0 : Fin k) (t : ℕ) (v : Fin 16) (σ : Equiv.Perm (Fin 4))
    (hsub : ∀ r, e.pos t r = hframe (ofN v) σ (ofN 0) ∨ e.pos t r = hframe (ofN v) σ (ofN 1) ∨
                 e.pos t r = hframe (ofN v) σ (ofN 2) ∨ e.pos t r = hframe (ofN v) σ (ofN 4) ∨
                 e.pos t r = hframe (ofN v) σ (ofN 9))
    (h1 : ∃ r, e.pos t r = hframe (ofN v) σ (ofN 1))
    (h2 : ∃ r, e.pos t r = hframe (ofN v) σ (ofN 2))
    (h4 : ∃ r, e.pos t r = hframe (ofN v) σ (ofN 4))
    (hr0 : e.pos t r0 = hframe (ofN v) σ (ofN 9))
    (huniq : ∀ r, e.pos t r = hframe (ofN v) σ (ofN 9) → r = r0) :
    Gathers e.pos := by
  let P : W4 → Prop := fun w => w = hframe (ofN v) σ (ofN 1)
  classical
  generalize hn : countP4 (e.pos t) P = n
  induction n using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    have hstep_1 : ∀ (C : Nat), MatchesMask (e.pos t) C v σ →
        (∀ j π, ¬ P (e.pos t j) → hdest (e.pos t j) π (u4.move 4 (hview .none (e.pos t) (e.pos t j) π)) = e.pos t j) →
        checkDest C 1 [0] = true → Gathers e.pos := by
      intro C hM hstay hchk1
      let Stay : W4 → Prop := fun w => ¬ P w
      obtain ⟨t', _, hpt', hact_not_stay⟩ := rr_wait e ρ hρ t Stay hstay (by
        obtain ⟨r, hr⟩ := h1; exact ⟨r, not_not.mpr hr⟩)
      let ra := rrAct hk ρ t'
      have hra_1 : e.pos t ra = hframe (ofN v) σ (ofN 1) := by
        have := not_not.mp hact_not_stay; rwa [hpt'] at this
      obtain ⟨u', hu', hdst⟩ := u4_step (e.pos t) C v σ (e.frame t' ra) 1 [0] hM hchk1
      simp only [List.mem_singleton] at hu'; subst hu'
      have hupd : e.pos (t' + 1) = Function.update (e.pos t) ra (hframe (ofN v) σ (ofN 0)) := by
        rw [rr_step_eq e ρ hρ t', hpt', hra_1, hdst]
      have hnotP0 : ¬ P (hframe (ofN v) σ (ofN 0)) := fun h => absurd (ofN_inj (hframe_inj4 _ _ h)) (by decide)
      have hdec : countP4 (e.pos (t' + 1)) P + 1 = n := by
        rw [hupd, ← hn]; exact countP4_update_dec (e.pos t) P ra _ hra_1 hnotP0
      have hra_ne0 : ra ≠ r0 := fun h => by
        rw [h, hr0] at hra_1; exact absurd (ofN_inj (hframe_inj4 _ _ hra_1)) (by decide)
      obtain ⟨r2, hr2⟩ := h2
      obtain ⟨r4, hr4⟩ := h4
      have hr2_ne : r2 ≠ ra := fun h => by rw [h, hra_1] at hr2; exact absurd (ofN_inj (hframe_inj4 _ _ hr2)) (by decide)
      have hr4_ne : r4 ≠ ra := fun h => by rw [h, hra_1] at hr4; exact absurd (ofN_inj (hframe_inj4 _ _ hr4)) (by decide)
      have hsub' : ∀ r, e.pos (t' + 1) r = hframe (ofN v) σ (ofN 0) ∨ e.pos (t' + 1) r = hframe (ofN v) σ (ofN 1) ∨
          e.pos (t' + 1) r = hframe (ofN v) σ (ofN 2) ∨ e.pos (t' + 1) r = hframe (ofN v) σ (ofN 4) ∨
          e.pos (t' + 1) r = hframe (ofN v) σ (ofN 9) := by
        intro r; rw [hupd]; by_cases hr : r = ra
        · subst hr; simp
        · rw [Function.update_of_ne hr]; exact hsub r
      have hr0' : e.pos (t' + 1) r0 = hframe (ofN v) σ (ofN 9) := by rw [hupd, Function.update_of_ne hra_ne0.symm, hr0]
      have huniq' : ∀ r, e.pos (t' + 1) r = hframe (ofN v) σ (ofN 9) → r = r0 := by
        intro r hr; rw [hupd] at hr
        by_cases hrr : r = ra
        · subst hrr; rw [Function.update_self] at hr; exact absurd (ofN_inj (hframe_inj4 _ _ hr)) (by decide)
        · rw [Function.update_of_ne hrr] at hr; exact huniq r hr
      by_cases h1' : ∃ r, e.pos (t' + 1) r = hframe (ofN v) σ (ofN 1)
      · exact ih (countP4 (e.pos (t' + 1)) P) (by omega) (t' + 1) hsub' h1'
          ⟨r2, by rw [hupd, Function.update_of_ne hr2_ne, hr2]⟩
          ⟨r4, by rw [hupd, Function.update_of_ne hr4_ne, hr4]⟩ hr0' huniq' rfl
      · -- Node 1 is now empty -> A0 = {0, 2, 4, 9}!
        refine a0_gathers hk3 e ρ hρ r0 (t' + 1) v σ ?_ hr0' huniq'
        intro x; constructor
        · rintro ⟨r, hr⟩
          rcases hsub' r with h | h | h | h | h
          · rw [h] at hr; have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
          · exact (h1' ⟨r, h⟩).elim
          · rw [h] at hr; have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
          · rw [h] at hr; have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
          · rw [h] at hr; have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
        · intro hb
          have hx : x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 9 := by revert x hb; decide
          rcases hx with rfl | rfl | rfl | rfl
          · exact ⟨ra, by rw [hupd, Function.update_self]⟩
          · exact ⟨r2, by rw [hupd, Function.update_of_ne hr2_ne, hr2]⟩
          · exact ⟨r4, by rw [hupd, Function.update_of_ne hr4_ne, hr4]⟩
          · exact ⟨r0, hr0'⟩
    by_cases h0 : ∃ r, e.pos t r = hframe (ofN v) σ (ofN 0)
    · have hM : MatchesMask (e.pos t) mLdup0 v σ := by
        intro x; constructor
        · rintro ⟨r, hr⟩
          rcases hsub r with h | h | h | h | h <;> rw [h] at hr <;>
            · have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
        · intro hb
          have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 9 := by revert x hb; decide
          rcases hx with rfl | rfl | rfl | rfl | rfl
          exacts [h0, h1, h2, h4, ⟨r0, hr0⟩]
      exact hstep_1 mLdup0 hM (fun j π hj => by
        rcases hsub j with h | h | h | h | h
        · rw [h]; exact u4_stay _ mLdup0 v σ π 0 hM chk_ldup0_0
        · exact (hj h).elim
        · rw [h]; exact u4_stay _ mLdup0 v σ π 2 hM chk_ldup0_2
        · rw [h]; exact u4_stay _ mLdup0 v σ π 4 hM chk_ldup0_4
        · rw [h]; exact u4_stay _ mLdup0 v σ π 9 hM chk_ldup0_9) chk_ldup0_1
    · have hM : MatchesMask (e.pos t) mLdup v σ := by
        intro x; constructor
        · rintro ⟨r, hr⟩
          rcases hsub r with h | h | h | h | h
          · exact (h0 ⟨r, h⟩).elim
          · rw [h] at hr; have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
          · rw [h] at hr; have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
          · rw [h] at hr; have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
          · rw [h] at hr; have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
        · intro hb
          have hx : x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 9 := by revert x hb; decide
          rcases hx with rfl | rfl | rfl | rfl
          exacts [h1, h2, h4, ⟨r0, hr0⟩]
      exact hstep_1 mLdup hM (fun j π hj => by
        rcases hsub j with h | h | h | h | h
        · exact (h0 ⟨j, h⟩).elim
        · exact (hj h).elim
        · rw [h]; exact u4_stay _ mLdup v σ π 2 hM chk_ldup_2
        · rw [h]; exact u4_stay _ mLdup v σ π 4 hM chk_ldup_4
        · rw [h]; exact u4_stay _ mLdup v σ π 9 hM chk_ldup_9) chk_ldup_1

/-- From nice star `L = {1, 2, 4}`: active robot steps out along bit 3 -> `T233` or `L_dup`! -/
theorem L_gathers {k : ℕ} {hk : 1 ≤ k} {c : Fin k → W4} (hk3 : 3 ≤ k)
    (e : HExecution Models.axes_hypercube_rr ⟨4, by decide, k, hk, c⟩ u4)
    (ρ : Equiv.Perm (Fin k))
    (hρ : ∀ t : ℕ, ∀ j : Fin k, t % k = j.val → e.active t = {ρ j})
    (t : ℕ) (v : Fin 16) (σ : Equiv.Perm (Fin 4))
    (hM : MatchesMask (e.pos t) mL v σ) : Gathers e.pos := by
  let r0 := rrAct hk ρ t
  have hsub : ∀ r, e.pos t r = hframe (ofN v) σ (ofN 1) ∨
                   e.pos t r = hframe (ofN v) σ (ofN 2) ∨
                   e.pos t r = hframe (ofN v) σ (ofN 4) := by
    intro r
    have hx : hasBit mL (toN (hframe (ofN 0) σ.symm (fun i => xor (ofN v i) (e.pos t r i)))) = true := by
      rw [← hM]; exact ⟨r, by rw [ofN_toN]; funext i; simp [hframe, ofN]⟩
    generalize hy : toN (hframe (ofN 0) σ.symm (fun i => xor (ofN v i) (e.pos t r i))) = y at hx
    have hre : e.pos t r = hframe (ofN v) σ (ofN y) := by
      rw [← hy, ofN_toN]; funext i; simp [hframe, ofN]
    have hy' : y = 1 ∨ y = 2 ∨ y = 4 := (show ∀ z : Fin 16, hasBit mL z = true → z = 1 ∨ z = 2 ∨ z = 4 by decide) y hx
    rcases hy' with rfl | rfl | rfl <;> simp [hre]
  -- Re-anchor so r0 is at 1!
  have hex : ∃ τ : Equiv.Perm (Fin 4),
      hframe (ofN v) (σ * τ) (ofN 1) = e.pos t r0 ∧
      MatchesMask (e.pos t) mL (frameT v (permTuple σ) 0) (σ * τ) := by
    rcases hsub r0 with h | h | h
    · refine ⟨1, by simp [h], fun x => ?_⟩
      have h1 : frameT v (permTuple σ) 0 = v := by
        apply ofN_inj; rw [frameT_eq_toN_hframe, ofN_toN]; funext i; simp [hframe, ofN]
      simpa [h1] using hM x
    · refine ⟨Equiv.swap 0 1, ?_, fun x => ?_⟩
      · rw [show hframe (ofN v) (σ * Equiv.swap 0 1) (ofN 1) = hframe (ofN v) σ (hframe (ofN 0) (Equiv.swap 0 1) (ofN 1)) by
          have := hframe_reanchor v 0 σ (Equiv.swap 0 1) 1
          have h0 : frameT v (permTuple σ) 0 = v := by apply ofN_inj; rw [frameT_eq_toN_hframe, ofN_toN]; funext i; simp [hframe, ofN]
          rwa [h0] at this]
        rw [show hframe (ofN 0) (Equiv.swap 0 1) (ofN 1) = ofN 2 by funext i; fin_cases i <;> decide, h]
      · rw [hframe_reanchor]
        have hx : hframe (ofN 0) (Equiv.swap 0 1) (ofN x) = ofN (toN (hframe (ofN 0) (Equiv.swap 0 1) (ofN x))) := (ofN_toN _).symm
        rw [hx, hM]
        have : ∀ y : Fin 16, hasBit mL (toN (hframe (ofN 0) (Equiv.swap 0 1) (ofN y))) = hasBit mL y := by decide
        rw [this x]
    · refine ⟨Equiv.swap 0 2, ?_, fun x => ?_⟩
      · rw [show hframe (ofN v) (σ * Equiv.swap 0 2) (ofN 1) = hframe (ofN v) σ (hframe (ofN 0) (Equiv.swap 0 2) (ofN 1)) by
          have := hframe_reanchor v 0 σ (Equiv.swap 0 2) 1
          have h0 : frameT v (permTuple σ) 0 = v := by apply ofN_inj; rw [frameT_eq_toN_hframe, ofN_toN]; funext i; simp [hframe, ofN]
          rwa [h0] at this]
        rw [show hframe (ofN 0) (Equiv.swap 0 2) (ofN 1) = ofN 4 by funext i; fin_cases i <;> decide, h]
      · rw [hframe_reanchor]
        have hx : hframe (ofN 0) (Equiv.swap 0 2) (ofN x) = ofN (toN (hframe (ofN 0) (Equiv.swap 0 2) (ofN x))) := (ofN_toN _).symm
        rw [hx, hM]
        have : ∀ y : Fin 16, hasBit mL (toN (hframe (ofN 0) (Equiv.swap 0 2) (ofN y))) = hasBit mL y := by decide
        rw [this x]
  obtain ⟨τ, hr0_1, hM1⟩ := hex
  let v1 := frameT v (permTuple σ) 0
  let σ1 := σ * τ
  have hv1_eq : v1 = v := by
    apply ofN_inj; show ofN (frameT v (permTuple σ) 0) = ofN v
    rw [frameT_eq_toN_hframe, ofN_toN]; funext i; simp [hframe, ofN]
  rw [← hv1_eq] at hr0_1
  obtain ⟨u', hu', hdst⟩ := u4_step (e.pos t) mL v1 σ1 (e.frame t r0) 1 [9] hM1 chk_L_1
  simp only [List.mem_singleton] at hu'; subst hu'
  have hupd : e.pos (t + 1) = Function.update (e.pos t) r0 (hframe (ofN v1) σ1 (ofN 9)) := by
    rw [rr_step_eq e ρ hρ t, hr0_1.symm, hdst]
  have hsub1 : ∀ r, e.pos t r = hframe (ofN v1) σ1 (ofN 1) ∨
                    e.pos t r = hframe (ofN v1) σ1 (ofN 2) ∨
                    e.pos t r = hframe (ofN v1) σ1 (ofN 4) := by
    intro r
    have hx : hasBit mL (toN (hframe (ofN 0) σ1.symm (fun i => xor (ofN v1 i) (e.pos t r i)))) = true := by
      rw [← hM1]; exact ⟨r, by
        rw [ofN_toN]; funext i
        change e.pos t r i = xor (ofN v1 i) (xor (ofN 0 (σ1.symm i)) (xor (ofN v1 (σ1 (σ1.symm i))) (e.pos t r (σ1 (σ1.symm i)))))
        simp [ofN]⟩
    generalize hy : toN (hframe (ofN 0) σ1.symm (fun i => xor (ofN v1 i) (e.pos t r i))) = y at hx
    have hre : e.pos t r = hframe (ofN v1) σ1 (ofN y) := by
      rw [← hy, ofN_toN]; funext i
      change e.pos t r i = xor (ofN v1 i) (xor (ofN 0 (σ1.symm i)) (xor (ofN v1 (σ1 (σ1.symm i))) (e.pos t r (σ1 (σ1.symm i)))))
      simp [ofN]
    have hy' : y = 1 ∨ y = 2 ∨ y = 4 := (show ∀ z : Fin 16, hasBit mL z = true → z = 1 ∨ z = 2 ∨ z = 4 by decide) y hx
    rcases hy' with rfl | rfl | rfl <;> simp [hre]
  obtain ⟨r2, hr2⟩ := (hM1 2).mpr (by decide)
  obtain ⟨r4, hr4⟩ := (hM1 4).mpr (by decide)
  have hr2_ne : r2 ≠ r0 := fun h => by rw [h, ← hr0_1] at hr2; exact absurd (ofN_inj (hframe_inj4 _ _ hr2)) (by decide)
  have hr4_ne : r4 ≠ r0 := fun h => by rw [h, ← hr0_1] at hr4; exact absurd (ofN_inj (hframe_inj4 _ _ hr4)) (by decide)
  have huniq : ∀ r, e.pos (t + 1) r = hframe (ofN v1) σ1 (ofN 9) → r = r0 := by
    intro r hr; rw [hupd] at hr
    by_cases hrr : r = r0
    · exact hrr
    · rw [Function.update_of_ne hrr] at hr
      rcases hsub1 r with h | h | h <;> rw [h] at hr <;> exact absurd (ofN_inj (hframe_inj4 _ _ hr)) (by decide)
  by_cases hdup : ∃ r, r ≠ r0 ∧ e.pos t r = hframe (ofN v1) σ1 (ofN 1)
  · obtain ⟨r1', hr1'_ne, hr1'⟩ := hdup
    refine ldup_gathers hk3 e ρ hρ r0 (t + 1) v1 σ1 ?_
      ⟨r1', by rw [hupd, Function.update_of_ne hr1'_ne, hr1']⟩
      ⟨r2, by rw [hupd, Function.update_of_ne hr2_ne, hr2]⟩
      ⟨r4, by rw [hupd, Function.update_of_ne hr4_ne, hr4]⟩
      (by rw [hupd, Function.update_self]) huniq
    intro r; rw [hupd]; by_cases hr : r = r0
    · subst hr; rw [Function.update_self]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · rw [Function.update_of_ne hr]
      rcases hsub1 r with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · push Not at hdup
    refine t233_gathers hk3 e ρ hρ r0 (t + 1) v1 σ1 ?_ (by rw [hupd, Function.update_self]) huniq
    intro x; constructor
    · rintro ⟨r, hr⟩; rw [hupd] at hr
      by_cases hrr : r = r0
      · subst hrr; rw [Function.update_self] at hr; have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
      · rw [Function.update_of_ne hrr] at hr
        rcases hsub1 r with h | h | h
        · exact (hdup r hrr h).elim
        · rw [h] at hr; have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
        · rw [h] at hr; have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
    · intro hb
      have hx : x = 2 ∨ x = 4 ∨ x = 9 := by revert x hb; decide
      rcases hx with rfl | rfl | rfl
      · exact ⟨r2, by rw [hupd, Function.update_of_ne hr2_ne, hr2]⟩
      · exact ⟨r4, by rw [hupd, Function.update_of_ne hr4_ne, hr4]⟩
      · exact ⟨r0, by rw [hupd, Function.update_self]⟩

/-- From `Claw = {0, 1, 2, 4}`: all robots at `0` drain onto `{1, 2, 4}`, reaching `L` -> `L_gathers`! -/
theorem claw_gathers {k : ℕ} {hk : 1 ≤ k} {c : Fin k → W4} (hk3 : 3 ≤ k)
    (e : HExecution Models.axes_hypercube_rr ⟨4, by decide, k, hk, c⟩ u4)
    (ρ : Equiv.Perm (Fin k))
    (hρ : ∀ t : ℕ, ∀ j : Fin k, t % k = j.val → e.active t = {ρ j})
    (t : ℕ) (v : Fin 16) (σ : Equiv.Perm (Fin 4))
    (hM : MatchesMask (e.pos t) mClaw v σ) : Gathers e.pos := by
  let P : W4 → Prop := fun w => w = hframe (ofN v) σ (ofN 0)
  classical
  generalize hn : countP4 (e.pos t) P = n
  induction n using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    have hsub : ∀ r, e.pos t r = hframe (ofN v) σ (ofN 0) ∨ e.pos t r = hframe (ofN v) σ (ofN 1) ∨
                     e.pos t r = hframe (ofN v) σ (ofN 2) ∨ e.pos t r = hframe (ofN v) σ (ofN 4) := by
      intro r
      have hx : hasBit mClaw (toN (hframe (ofN 0) σ.symm (fun i => xor (ofN v i) (e.pos t r i)))) = true := by
        rw [← hM]; exact ⟨r, by rw [ofN_toN]; funext i; simp [hframe, ofN]⟩
      generalize hy : toN (hframe (ofN 0) σ.symm (fun i => xor (ofN v i) (e.pos t r i))) = y at hx
      have hre : e.pos t r = hframe (ofN v) σ (ofN y) := by
        rw [← hy, ofN_toN]; funext i; simp [hframe, ofN]
      have hy' : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 4 := (show ∀ z : Fin 16, hasBit mClaw z = true → z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 by decide) y hx
      rcases hy' with rfl | rfl | rfl | rfl <;> simp [hre]
    obtain ⟨r_0, hr_0⟩ := (hM 0).mpr (by decide)
    obtain ⟨r_1, hr_1⟩ := (hM 1).mpr (by decide)
    obtain ⟨r_2, hr_2⟩ := (hM 2).mpr (by decide)
    obtain ⟨r_4, hr_4⟩ := (hM 4).mpr (by decide)
    let Stay : W4 → Prop := fun w => ¬ P w
    obtain ⟨t', _, hpt', hact_not_stay⟩ := rr_wait e ρ hρ t Stay (fun j π hj => by
      rcases hsub j with h | h | h | h
      · exact (hj h).elim
      · rw [h]; exact u4_stay _ mClaw v σ π 1 hM chk_claw_1
      · rw [h]; exact u4_stay _ mClaw v σ π 2 hM chk_claw_2
      · rw [h]; exact u4_stay _ mClaw v σ π 4 hM chk_claw_4) ⟨r_0, not_not.mpr hr_0⟩
    let ra := rrAct hk ρ t'
    have hra_0 : e.pos t ra = hframe (ofN v) σ (ofN 0) := by
      have := not_not.mp hact_not_stay; rwa [hpt'] at this
    obtain ⟨u', hu', hdst⟩ := u4_step (e.pos t) mClaw v σ (e.frame t' ra) 0 [1, 2, 4] hM chk_claw_0
    have hupd : e.pos (t' + 1) = Function.update (e.pos t) ra (hframe (ofN v) σ (ofN u')) := by
      rw [rr_step_eq e ρ hρ t', hpt', hra_0, hdst]
    have hnotP : ¬ P (hframe (ofN v) σ (ofN u')) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
      intro h; rcases hu' with rfl | rfl | rfl <;> exact absurd (ofN_inj (hframe_inj4 _ _ h)) (by decide)
    have hdec : countP4 (e.pos (t' + 1)) P + 1 = n := by
      rw [hupd, ← hn]; exact countP4_update_dec (e.pos t) P ra _ hra_0 hnotP
    have hne1 : r_1 ≠ ra := fun h => by rw [h, hra_0] at hr_1; exact absurd (ofN_inj (hframe_inj4 _ _ hr_1)) (by decide)
    have hne2 : r_2 ≠ ra := fun h => by rw [h, hra_0] at hr_2; exact absurd (ofN_inj (hframe_inj4 _ _ hr_2)) (by decide)
    have hne4 : r_4 ≠ ra := fun h => by rw [h, hra_0] at hr_4; exact absurd (ofN_inj (hframe_inj4 _ _ hr_4)) (by decide)
    by_cases h0' : ∃ r, e.pos (t' + 1) r = hframe (ofN v) σ (ofN 0)
    · refine ih (countP4 (e.pos (t' + 1)) P) (by omega) (t' + 1) ?_ rfl
      intro x; constructor
      · rintro ⟨r, hr⟩; rw [hupd] at hr
        by_cases hrr : r = ra
        · subst hrr; rw [Function.update_self] at hr
          have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
          rcases hu' with rfl | rfl | rfl <;> decide
        · rw [Function.update_of_ne hrr] at hr
          rcases hsub r with h | h | h | h <;> rw [h] at hr <;>
            · have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
      · intro hb
        have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 := by revert x hb; decide
        rcases hx with rfl | rfl | rfl | rfl
        · exact h0'
        · exact ⟨r_1, by rw [hupd, Function.update_of_ne hne1, hr_1]⟩
        · exact ⟨r_2, by rw [hupd, Function.update_of_ne hne2, hr_2]⟩
        · exact ⟨r_4, by rw [hupd, Function.update_of_ne hne4, hr_4]⟩
    · refine L_gathers hk3 e ρ hρ (t' + 1) v σ ?_
      intro x; constructor
      · rintro ⟨r, hr⟩; rw [hupd] at hr
        by_cases hrr : r = ra
        · subst hrr; rw [Function.update_self] at hr
          have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
          rcases hu' with rfl | rfl | rfl <;> decide
        · rw [Function.update_of_ne hrr] at hr
          rcases hsub r with h | h | h | h
          · exact (h0' ⟨r, by rw [hupd, Function.update_of_ne hrr, h]⟩).elim
          · rw [h] at hr; have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
          · rw [h] at hr; have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
          · rw [h] at hr; have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
      · intro hb
        have hx : x = 1 ∨ x = 2 ∨ x = 4 := by revert x hb; decide
        rcases hx with rfl | rfl | rfl
        · exact ⟨r_1, by rw [hupd, Function.update_of_ne hne1, hr_1]⟩
        · exact ⟨r_2, by rw [hupd, Function.update_of_ne hne2, hr_2]⟩
        · exact ⟨r_4, by rw [hupd, Function.update_of_ne hne4, hr_4]⟩

/-! ## 7. Main theorem: `u4` gathers EVERY `P₃` placement on `Q₄`, refuting Corollary 1 & row `lb_0`! -/

theorem u4_solves_all_p3 (k : ℕ) (hk : 1 ≤ k) (c : Fin k → W4)
    (hsub : ∀ j, c j = ofN 1 ∨ c j = ofN 0 ∨ c j = ofN 2)
    (hx : ∃ j, c j = ofN 1) (hy : ∃ j, c j = ofN 0) (hz : ∃ j, c j = ofN 2) :
    hSolves Models.axes_hypercube_rr u4 ⟨4, by decide, k, hk, c⟩ := by
  refine ⟨trivial, fun e => ?_⟩
  obtain ⟨ρ, hρ⟩ := e.sched.2
  have hk3 : 3 ≤ k := by
    obtain ⟨j1, hj1⟩ := hx; obtain ⟨j0, hj0⟩ := hy; obtain ⟨j2, hj2⟩ := hz
    have h01 : j0 ≠ j1 := fun h => by rw [h, hj1] at hj0; exact absurd (ofN_inj hj0) (by decide)
    have h02 : j0 ≠ j2 := fun h => by rw [h, hj2] at hj0; exact absurd (ofN_inj hj0) (by decide)
    have h12 : j1 ≠ j2 := fun h => by rw [h, hj2] at hj1; exact absurd (ofN_inj hj1) (by decide)
    have hcard : ({j0, j1, j2} : Finset (Fin k)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
          Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    calc 3 = ({j0, j1, j2} : Finset (Fin k)).card := hcard.symm
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
      _ = k := by simp
  have hstart : e.pos 0 = c := e.start
  have hid : ∀ x : Fin 16, hframe (ofN 0) 1 (ofN x) = ofN x := fun x => by
    funext i; simp [hframe, ofN]; rfl
  have hM0 : MatchesMask (e.pos 0) mP3 0 1 := by
    intro x; rw [hstart, hid]
    constructor
    · rintro ⟨r, hr⟩
      rcases hsub r with h | h | h <;> rw [h] at hr <;>
        · have := ofN_inj hr.symm; subst this; decide
    · intro hb
      have hx' : x = 0 ∨ x = 1 ∨ x = 2 := by revert x hb; decide
      rcases hx' with rfl | rfl | rfl
      exacts [hy, hx, hz]
  let Stay : W4 → Prop := fun w => w ≠ ofN 0
  obtain ⟨t1, _, hpt1, hact_not_stay⟩ := rr_wait e ρ hρ 0 Stay (fun j π hj => by
    have hsub0 : e.pos 0 j = ofN 1 ∨ e.pos 0 j = ofN 0 ∨ e.pos 0 j = ofN 2 := by rw [hstart]; exact hsub j
    rcases hsub0 with h | h | h
    · rw [h, ← hid 1]; exact u4_stay (e.pos 0) mP3 0 1 π 1 hM0 chk_p3_1
    · exact (hj h).elim
    · rw [h, ← hid 2]; exact u4_stay (e.pos 0) mP3 0 1 π 2 hM0 chk_p3_2) (by
    obtain ⟨j0, hj0⟩ := hy; exact ⟨j0, by simp [Stay, hstart, hj0]⟩)
  let ry := rrAct hk ρ t1
  have hry_0 : e.pos 0 ry = ofN 0 := by
    have := not_not.mp hact_not_stay; rwa [hpt1] at this
  obtain ⟨u1, hu1, hdst⟩ := u4_step (e.pos 0) mP3 0 1 (e.frame t1 ry) 0 [4, 8] hM0 chk_p3_0
  rw [hid 0] at hdst
  have hupd : e.pos (t1 + 1) = Function.update (e.pos 0) ry (hframe (ofN 0) 1 (ofN u1)) := by
    rw [rr_step_eq e ρ hρ t1, hpt1, hry_0, hdst]
  rw [hid u1] at hupd
  have hex : ∃ τ : Equiv.Perm (Fin 4),
      hframe (ofN 0) τ (ofN 0) = ofN 0 ∧
      hframe (ofN 0) τ (ofN 1) = ofN 1 ∧
      hframe (ofN 0) τ (ofN 2) = ofN 2 ∧
      hframe (ofN 0) τ (ofN 4) = ofN u1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu1
    rcases hu1 with rfl | rfl
    · exact ⟨1, by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide,
        by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide⟩
    · exact ⟨Equiv.swap 2 3, by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide,
        by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide⟩
  obtain ⟨τ, hτ0, hτ1, hτ2, hτ4⟩ := hex
  obtain ⟨jx, hjx⟩ := hx; obtain ⟨jz, hjz⟩ := hz
  have hjx_ne : jx ≠ ry := fun h => by rw [← hstart, h, hry_0] at hjx; exact absurd (ofN_inj hjx) (by decide)
  have hjz_ne : jz ≠ ry := fun h => by rw [← hstart, h, hry_0] at hjz; exact absurd (ofN_inj hjz) (by decide)
  by_cases hdup : ∃ r, r ≠ ry ∧ e.pos 0 r = ofN 0
  · obtain ⟨r0', hr0'_ne, hr0'⟩ := hdup
    refine claw_gathers hk3 e ρ hρ (t1 + 1) 0 τ ?_
    intro x; constructor
    · rintro ⟨r, hr⟩; rw [hupd] at hr
      by_cases hrr : r = ry
      · subst hrr; rw [Function.update_self, ← hτ4] at hr
        have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
      · rw [Function.update_of_ne hrr, hstart] at hr
        rcases hsub r with h | h | h
        · rw [h, ← hτ1] at hr; have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
        · rw [h] at hr
          have hr' : hframe (ofN 0) τ (ofN 0) = hframe (ofN 0) τ (ofN x) := hτ0.trans hr
          have := ofN_inj (hframe_inj4 _ _ hr'.symm); subst this; decide
        · rw [h, ← hτ2] at hr; have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
    · intro hb
      have hx' : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 := by revert x hb; decide
      rcases hx' with rfl | rfl | rfl | rfl
      · exact ⟨r0', by rw [hupd, Function.update_of_ne hr0'_ne, hτ0, hr0']⟩
      · exact ⟨jx, by rw [hupd, Function.update_of_ne hjx_ne, hτ1, hstart, hjx]⟩
      · exact ⟨jz, by rw [hupd, Function.update_of_ne hjz_ne, hτ2, hstart, hjz]⟩
      · exact ⟨ry, by rw [hupd, Function.update_self, hτ4]⟩
  · push Not at hdup
    refine L_gathers hk3 e ρ hρ (t1 + 1) 0 τ ?_
    intro x; constructor
    · rintro ⟨r, hr⟩; rw [hupd] at hr
      by_cases hrr : r = ry
      · subst hrr; rw [Function.update_self, ← hτ4] at hr
        have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
      · rw [Function.update_of_ne hrr, hstart] at hr
        rcases hsub r with h | h | h
        · rw [h, ← hτ1] at hr; have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
        · exact (hdup r hrr (by rw [hstart, h])).elim
        · rw [h, ← hτ2] at hr; have := ofN_inj (hframe_inj4 _ _ hr.symm); subst this; decide
    · intro hb
      have hx' : x = 1 ∨ x = 2 ∨ x = 4 := by revert x hb; decide
      rcases hx' with rfl | rfl | rfl
      · exact ⟨jx, by rw [hupd, Function.update_of_ne hjx_ne, hτ1, hstart, hjx]⟩
      · exact ⟨jz, by rw [hupd, Function.update_of_ne hjz_ne, hτ2, hstart, hjz]⟩
      · exact ⟨ry, by rw [hupd, Function.update_self, hτ4]⟩

/-! ## 8. Direct refutation of row `lb_0` (`obligation_lb_Cicerone2025Gathering_hypercube_rr_0`) -/

def p3Set4 : Finset (Fin 4 → Bool) := {ofN 1, ofN 0, ofN 2}

theorem p3Start4_unsolvable : Models.hypercubeRRUnsolvable (![ofN 1, ofN 0, ofN 2] : Fin 3 → W4) := by
  refine Or.inr (Or.inl ⟨ofN 1, ofN 0, ofN 2, ?_, ?_, ?_, ?_, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩⟩)
  · unfold Models.cubeAdj; decide
  · unfold Models.cubeAdj; decide
  · decide
  · intro j; fin_cases j <;> simp

theorem refute_obligation_lb_0 :
    ¬ Claims.gathering_oblivious_graphs.obligation_lb_Cicerone2025Gathering_hypercube_rr_0
        Models.model_hypercube_rr Models.model_hypercube_rr_assumptions
        Models.occClass_hypercube_rr := by
  intro H
  have hQ := H ⟨4, p3Set4⟩
  apply hQ
  refine ⟨u4, 0, ?_, trivial, trivial, trivial, ?_⟩
  · -- Inhabitation witness: 3 single robots on {ofN 1, ofN 0, ofN 2}
    refine ⟨⟨4, by decide, 3, by decide, ![ofN 1, ofN 0, ofN 2]⟩, ⟨trivial, trivial⟩,
      p3Start4_unsolvable, rfl, ?_⟩
    ext w
    simp only [p3Set4, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.cast_eq_self]
    constructor
    · rintro ⟨j, rfl⟩; fin_cases j <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  · -- Every instance in occClass_hypercube_rr ⟨4, p3Set4⟩ is solved by u4!
    intro w hw
    rcases hw with ⟨-, -, hd, hS⟩
    obtain ⟨d, hd1, k, hk, c⟩ := w
    dsimp only at hd hS
    subst hd
    have hmem : ∀ x : W4, (∃ j, c j = x) ↔ (x = ofN 1 ∨ x = ofN 0 ∨ x = ofN 2) := by
      intro x
      have hx := congrArg (fun s => x ∈ s) hS
      simpa [p3Set4, Finset.mem_image, Fin.cast_eq_self] using hx
    exact u4_solves_all_p3 k hk c
      (fun j => (hmem (c j)).mp ⟨j, rfl⟩)
      ((hmem (ofN 1)).mpr (Or.inl rfl))
      ((hmem (ofN 0)).mpr (Or.inr (Or.inl rfl)))
      ((hmem (ofN 2)).mpr (Or.inr (Or.inr rfl)))


end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeP3Refute
