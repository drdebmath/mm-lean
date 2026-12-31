module

public import MobilityMatters.Formalization.Bound.LeaderElectionAmoebots.ObliviousDirection

@[expose] public section

/-!
# Leader election with holes and a common direction ([Chalopin2026Holes] Theorem 1, p. 17)

Hub task #6295. The row is `HolesRuntime.ClaimHoles` (hub task #2981): some oblivious algorithm,
from every connected start (holes and expanded particles allowed), with a common compass, the
two-endpoint view with the pairing bit, atomic contract-then-expand moves and the unfair
sequential scheduler, keeps every configuration connected and reaches a configuration with a
unique positional leader (`VariantGoals.Holes.Goal`) after which no particle moves.

## Status table

| Source | Lean name | Status |
| --- | --- | --- |
| Theorem 1, p. 17 (the row) | `obligation_Chalopin2026Holes_oblivious_direction_0` | PROVED |
| Algorithm 1, p. 10 (modified, see below) | `Rule`, `alg` | DEFINED |
| the rules in coordinates | `Trans`; `rule_trans`, `trans_rule`, `trans_commit` | DEFINED; PROVED |
| moves keep the system connected (§4) | `ring_conn`, `trans_conn` | PROVED |
| Observation 1 and the boundaries of Lemma 3, p. 17 | `trans_bd` | PROVED |
| Lemma 3, p. 16 (progress, own potential) | `pot`, `trans_pot` | DEFINED; PROVED |
| Proposition 1, p. 11 (for `alg`) | `Good`, `final_good` | DEFINED; PROVED |
| Lemma 2, p. 14 (for `alg`) | `final_leader` | PROVED |
| Theorem 1 for `alg` | `alg_solves` | PROVED |

## Declared deviations

The row asks for the existence of an algorithm. The witness `alg` follows Algorithm 1 of the
paper but is not that algorithm word for word; no statement about the unmodified Algorithm 1 is
made here.

* **C2 is restricted.** A contracted particle expands to the right only when its two upper
  neighbours are the two ends of one expanded particle (seen by the pairing bit).
* **Rule `h5` is added.** `Holes.IsLeader` tests the neighbours of *both* endpoints. Let `p` be
  horizontal (head `(x, y)`, tail `(x - 1, y)`) such that: nothing is below the tail (neither
  lower neighbour of the tail is occupied), nothing is below or to the right of the head (the
  head's lower right, east and upper neighbours are all empty), the tail has an upper right
  neighbour `(x - 1, y + 1)` occupied, and the two upper neighbours of the tail are *not* the
  two ends of one expanded particle (`¬ v.paired (true, 2) (true, 1) = true`, the last premise).
  `p` has no lower neighbour, so by Observation 1 it may not descend, yet its head has no
  neighbour in directions 0, 1, 2, 5 while its tail has one in direction 5.  By `h5` such a
  particle contracts to its tail, and the upper neighbour can then descend.
  *Configuration of #6295* (argued by hand, not machine-checked): the contracted particles
  `(-1, 0)` and `(0, 1)` and the horizontal particle `p = {(0, 0), (1, 0)}` (head `(1, 0)`). In
  the paper's algorithm `p` has no move and no particle meets `Holes.IsLeader`, because that
  predicate tests both endpoints; with a head-only test `p` would be the leader.  The left
  neighbour `(-1, 0)` of the tail is part of this example, not a premise of `h5`.
* **No order among the rules.** `alg` fixes one applicable rule for each view (by choice); the
  paper lists its conditions in an order. The proof uses only that the chosen rule applies.
* **Own potential.** Instead of P1-P5 (p. 16): heights of the heads, number of diagonal
  particles, distances of the lowest leftmost endpoints to the diagonal boundary, and a charge
  weighted by `3 ^ height`, compared lexicographically.
* **Own uniqueness proof.** Instead of shortest paths: the descent `desc` (lower right, else
  right, else stay) ends in the same node from every occupied node (`ends_all`).

No case is excluded and no hypothesis is added. The row has no time bound (time: finite).
-/

namespace MobilityMatters.Survey.LeaderElectionAmoebots.Rows.ObliviousDirectionHoles

open MobilityMatters.Matter
open MobilityMatters.Matter.Ports
open MobilityMatters.Assemble.Matter
open MobilityMatters.Assemble.Matter.HolesRuntime
open MobilityMatters.Survey.LeaderElectionAmoebots.VariantGoals

/-! ## The algorithm -/

/-- The five nodes around a removed endpoint, listed cyclically from the kept endpoint: every
occupied one reaches the kept endpoint through occupied nodes of this ring. The first and the
last node are adjacent to the kept endpoint, so only the middle three need a condition. -/
def Ok (b1 b2 b3 b4 b5 : Prop) : Prop :=
  (b2 → b1 ∨ (b3 ∧ b4 ∧ b5)) ∧ (b3 → (b2 ∧ b1) ∨ (b4 ∧ b5)) ∧ (b4 → b5 ∨ (b3 ∧ b2 ∧ b1))

/-- Slot `s` shows a node occupied by another particle. -/
def Occ (v : HView) (s : Slot) : Prop := v.cells s = some (.particle false)

/-- The viewer's own tail is in direction `d` of its head. -/
def Own (v : HView) (d : ZMod 6) : Prop := v.cells (false, d) = some (.particle true)

/-- The viewer is contracted. -/
def Con (v : HView) : Prop := v.cells (true, 0) = none

/-- The rules of the algorithm on a view (directions counter-clockwise from East: `4`, `5` are
the lower ones). `c1r`, `c1l` are C1 of [Chalopin2026Holes] p. 9; `c2` is C2 restricted to a
node below both ends of an expanded particle; `r1`, `l1`, `h1` are E1; `r2`, `l2`, `h2` are E2;
`h3`, `h4` are E3; `r3`, `l3` are E4. `h5` is not in the paper: a horizontal particle whose
tail has an upper right neighbour that is not the pair of upper neighbours of one expanded
particle (the last premise), and which has nothing below it or to the right of the head,
contracts to its tail. -/
inductive Rule (v : HView) : Command → Prop
  | c1r : Con v → Occ v (false, 4) → ¬ Occ v (false, 5) → Rule v ⟨none, some 5⟩
  | c1l : Con v → Occ v (false, 5) → ¬ Occ v (false, 4) → Rule v ⟨none, some 4⟩
  | c2 : Con v → v.paired (false, 2) (false, 1) = true → ¬ Occ v (false, 0) →
      Rule v ⟨none, some 0⟩
  | r1 : Own v 1 → Ok (Occ v (true, 5)) (Occ v (true, 0)) (Occ v (true, 1)) (Occ v (true, 2))
      (Occ v (true, 3)) → Rule v ⟨some true, none⟩
  | r2 : Own v 1 → ¬ Occ v (true, 5) → Ok True (Occ v (true, 0)) (Occ v (true, 1))
      (Occ v (true, 2)) (Occ v (true, 3)) → Rule v ⟨some true, some 0⟩
  | r3 : Own v 1 → ¬ Occ v (true, 3) → v.paired (true, 2) (true, 1) = true →
      Ok (Occ v (true, 5)) (Occ v (true, 0)) (Occ v (true, 1)) (Occ v (true, 2)) True →
      Rule v ⟨some true, some 2⟩
  | l1 : Own v 2 → Ok (Occ v (true, 0)) (Occ v (true, 1)) (Occ v (true, 2)) (Occ v (true, 3))
      (Occ v (true, 4)) → Rule v ⟨some true, none⟩
  | l2 : Own v 2 → ¬ Occ v (true, 4) → Ok (Occ v (true, 0)) (Occ v (true, 1)) (Occ v (true, 2))
      (Occ v (true, 3)) True → Rule v ⟨some true, some 3⟩
  | l3 : Own v 2 → ¬ Occ v (true, 0) → v.paired (true, 2) (true, 1) = true →
      Ok True (Occ v (true, 1)) (Occ v (true, 2)) (Occ v (true, 3)) (Occ v (true, 4)) →
      Rule v ⟨some true, some 1⟩
  | h1 : Own v 3 → Ok (Occ v (true, 1)) (Occ v (true, 2)) (Occ v (true, 3)) (Occ v (true, 4))
      (Occ v (true, 5)) → Rule v ⟨some true, none⟩
  | h2 : Own v 3 → ¬ Occ v (true, 5) → (Occ v (true, 4) ∨ Occ v (false, 5)) →
      Ok (Occ v (true, 1)) (Occ v (true, 2)) (Occ v (true, 3)) (Occ v (true, 4)) True →
      Rule v ⟨some true, some 4⟩
  | h3 : Own v 3 → ¬ Occ v (true, 5) → (Occ v (true, 4) ∨ Occ v (false, 5)) →
      Ok True (Occ v (false, 5)) (Occ v (false, 0)) (Occ v (false, 1)) (Occ v (true, 1)) →
      Rule v ⟨some false, some 5⟩
  | h4 : Own v 3 → ¬ Occ v (true, 4) → (Occ v (true, 5) ∨ Occ v (false, 5)) →
      Ok (Occ v (true, 5)) (Occ v (false, 5)) (Occ v (false, 0)) (Occ v (false, 1))
        (Occ v (true, 1)) → Rule v ⟨some false, some 4⟩
  | h5 : Own v 3 → ¬ Occ v (true, 4) → ¬ Occ v (true, 5) → ¬ Occ v (false, 5) →
      ¬ Occ v (false, 0) → ¬ Occ v (false, 1) → Occ v (true, 1) →
      ¬ v.paired (true, 2) (true, 1) = true → Rule v ⟨some false, none⟩

open Classical in
/-- The algorithm: perform some rule that applies to the view, a fixed choice for each view;
stay when none applies. The proof uses no order among the rules. -/
noncomputable def alg : Algorithm := fun v =>
  if h : ∃ c, Rule v c then Classical.choose h else ⟨none, none⟩

/-! ## The rules in coordinates -/

/-- Node `z` is occupied by a particle other than `i`. -/
def O {ι : Type*} (b : ι → Amp) (i : ι) (z : Node) : Prop := ∃ j, j ≠ i ∧ z ∈ (b j).occupied

/-- Both upper neighbours of `z` are occupied by one particle other than `i`. -/
def U {ι : Type*} (b : ι → Amp) (i : ι) (z : Node) : Prop :=
  ∃ j, j ≠ i ∧ (z.1 - 1, z.2 + 1) ∈ (b j).occupied ∧ (z.1, z.2 + 1) ∈ (b j).occupied

/-- The moves of the rules in coordinates: `O` are the nodes occupied by others, `U` the nodes
below both ends of another particle. -/
inductive Trans (O U : Node → Prop) : Amp → Command → Amp → Prop
  | c1r (x y : ℤ) : O (x, y - 1) → ¬ O (x + 1, y - 1) →
      Trans O U ⟨(x, y), none⟩ ⟨none, some 5⟩ ⟨(x + 1, y - 1), some (x, y)⟩
  | c1l (x y : ℤ) : O (x + 1, y - 1) → ¬ O (x, y - 1) →
      Trans O U ⟨(x, y), none⟩ ⟨none, some 4⟩ ⟨(x, y - 1), some (x, y)⟩
  | c2 (x y : ℤ) : U (x, y) → ¬ O (x + 1, y) →
      Trans O U ⟨(x, y), none⟩ ⟨none, some 0⟩ ⟨(x + 1, y), some (x, y)⟩
  | r1 (x y : ℤ) : Ok (O (x + 1, y)) (O (x + 1, y + 1)) (O (x, y + 2)) (O (x - 1, y + 2))
      (O (x - 1, y + 1)) →
      Trans O U ⟨(x, y), some (x, y + 1)⟩ ⟨some true, none⟩ ⟨(x, y), none⟩
  | r2 (x y : ℤ) : ¬ O (x + 1, y) → Ok True (O (x + 1, y + 1)) (O (x, y + 2))
      (O (x - 1, y + 2)) (O (x - 1, y + 1)) →
      Trans O U ⟨(x, y), some (x, y + 1)⟩ ⟨some true, some 0⟩ ⟨(x + 1, y), some (x, y)⟩
  | r3 (x y : ℤ) : ¬ O (x - 1, y + 1) → U (x, y + 1) →
      Ok (O (x + 1, y)) (O (x + 1, y + 1)) (O (x, y + 2)) (O (x - 1, y + 2)) True →
      Trans O U ⟨(x, y), some (x, y + 1)⟩ ⟨some true, some 2⟩ ⟨(x, y), some (x - 1, y + 1)⟩
  | l1 (x y : ℤ) : Ok (O (x, y + 1)) (O (x - 1, y + 2)) (O (x - 2, y + 2)) (O (x - 2, y + 1))
      (O (x - 1, y)) →
      Trans O U ⟨(x, y), some (x - 1, y + 1)⟩ ⟨some true, none⟩ ⟨(x, y), none⟩
  | l2 (x y : ℤ) : ¬ O (x - 1, y) → Ok (O (x, y + 1)) (O (x - 1, y + 2)) (O (x - 2, y + 2))
      (O (x - 2, y + 1)) True →
      Trans O U ⟨(x, y), some (x - 1, y + 1)⟩ ⟨some true, some 3⟩ ⟨(x, y), some (x - 1, y)⟩
  | l3 (x y : ℤ) : ¬ O (x, y + 1) → U (x - 1, y + 1) →
      Ok True (O (x - 1, y + 2)) (O (x - 2, y + 2)) (O (x - 2, y + 1)) (O (x - 1, y)) →
      Trans O U ⟨(x, y), some (x - 1, y + 1)⟩ ⟨some true, some 1⟩ ⟨(x, y), some (x, y + 1)⟩
  | h1 (x y : ℤ) : Ok (O (x - 1, y + 1)) (O (x - 2, y + 1)) (O (x - 2, y)) (O (x - 1, y - 1))
      (O (x, y - 1)) →
      Trans O U ⟨(x, y), some (x - 1, y)⟩ ⟨some true, none⟩ ⟨(x, y), none⟩
  | h2 (x y : ℤ) : ¬ O (x, y - 1) → (O (x - 1, y - 1) ∨ O (x + 1, y - 1)) →
      Ok (O (x - 1, y + 1)) (O (x - 2, y + 1)) (O (x - 2, y)) (O (x - 1, y - 1)) True →
      Trans O U ⟨(x, y), some (x - 1, y)⟩ ⟨some true, some 4⟩ ⟨(x, y - 1), some (x, y)⟩
  | h3 (x y : ℤ) : ¬ O (x, y - 1) → (O (x - 1, y - 1) ∨ O (x + 1, y - 1)) →
      Ok True (O (x + 1, y - 1)) (O (x + 1, y)) (O (x, y + 1)) (O (x - 1, y + 1)) →
      Trans O U ⟨(x, y), some (x - 1, y)⟩ ⟨some false, some 5⟩ ⟨(x, y - 1), some (x - 1, y)⟩
  | h4 (x y : ℤ) : ¬ O (x - 1, y - 1) → (O (x, y - 1) ∨ O (x + 1, y - 1)) →
      Ok (O (x, y - 1)) (O (x + 1, y - 1)) (O (x + 1, y)) (O (x, y + 1)) (O (x - 1, y + 1)) →
      Trans O U ⟨(x, y), some (x - 1, y)⟩ ⟨some false, some 4⟩ ⟨(x - 1, y - 1), some (x - 1, y)⟩
  | h5 (x y : ℤ) : ¬ O (x - 1, y - 1) → ¬ O (x, y - 1) → ¬ O (x + 1, y - 1) → ¬ O (x + 1, y) →
      ¬ O (x, y + 1) → O (x - 1, y + 1) → ¬ U (x - 1, y) →
      Trans O U ⟨(x, y), some (x - 1, y)⟩ ⟨some false, none⟩ ⟨(x - 1, y), none⟩

/-- The displacement vector of direction `0`: one step east, `(1, 0)`. -/
theorem dv0 : dirVec 0 = (1, 0) := rfl
/-- The displacement vector of direction `1`: one step in the upper direction, `(0, 1)`. -/
theorem dv1 : dirVec 1 = (0, 1) := rfl
/-- The displacement vector of direction `2`: one step upper-left, `(-1, 1)`. -/
theorem dv2 : dirVec 2 = (-1, 1) := rfl
/-- The displacement vector of direction `3`: one step west, `(-1, 0)`. -/
theorem dv3 : dirVec 3 = (-1, 0) := rfl
/-- The displacement vector of direction `4`: one step in the lower direction, `(0, -1)`. -/
theorem dv4 : dirVec 4 = (0, -1) := rfl
/-- The displacement vector of direction `5`: one step lower-right, `(1, -1)`. -/
theorem dv5 : dirVec 5 = (1, -1) := rfl

/-- Coordinatewise addition of nodes: from `h1 : a + c = e` and `h2 : b + d = f`, the node sum `(a, b) + (c, d)` is `(e, f)`. -/
theorem ndeq {a b c d e f : ℤ} (h1 : a + c = e) (h2 : b + d = f) :
    ((a, b) : Node) + (c, d) = (e, f) := by
  rw [Prod.mk_add_mk, h1, h2]

/-- Lattice adjacency in coordinates. -/
theorem adj_iff (p q : Node) : lattice.Adj p q ↔
    (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨
    (q.1 = p.1 - 1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 - 1 ∧ q.2 = p.2) ∨
    (q.1 = p.1 ∧ q.2 = p.2 - 1) ∨ (q.1 = p.1 + 1 ∧ q.2 = p.2 - 1) := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  constructor
  · rintro ⟨d, hd⟩
    have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by clear hd; revert d; decide
    rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [dv0, dv1, dv2, dv3, dv4, dv5, Prod.mk_add_mk, Prod.mk.injEq] at hd <;>
      simp only <;> omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      simp only at h1 h2
    · exact ⟨0, by rw [h1, h2, dv0]; exact (ndeq (by omega) (by omega)).symm⟩
    · exact ⟨1, by rw [h1, h2, dv1]; exact (ndeq (by omega) (by omega)).symm⟩
    · exact ⟨2, by rw [h1, h2, dv2]; exact (ndeq (by omega) (by omega)).symm⟩
    · exact ⟨3, by rw [h1, h2, dv3]; exact (ndeq (by omega) (by omega)).symm⟩
    · exact ⟨4, by rw [h1, h2, dv4]; exact (ndeq (by omega) (by omega)).symm⟩
    · exact ⟨5, by rw [h1, h2, dv5]; exact (ndeq (by omega) (by omega)).symm⟩

/-- From the six coordinate cases for the neighbours of `(a, b)` — east, upper, upper-left, west, lower, and lower-right — conclude `lattice.Adj (a, b) (c, d)`. -/
theorem adj_mk {a b c d : ℤ} (h : (c = a + 1 ∧ d = b) ∨ (c = a ∧ d = b + 1) ∨
    (c = a - 1 ∧ d = b + 1) ∨ (c = a - 1 ∧ d = b) ∨ (c = a ∧ d = b - 1) ∨
    (c = a + 1 ∧ d = b - 1)) : lattice.Adj (a, b) (c, d) := (adj_iff _ _).mpr h

/-- A contracted particle `⟨h, none⟩` occupies exactly its head `h`: `z ∈ (⟨h, none⟩ : Amp).occupied ↔ z = h`. -/
theorem mem_none (z h : Node) : z ∈ (⟨h, none⟩ : Amp).occupied ↔ z = h := by
  simp [Amp.occupied]

/-- An expanded particle `⟨h, some t⟩` occupies exactly its two ends: `z ∈ (⟨h, some t⟩ : Amp).occupied ↔ z = h ∨ z = t`. -/
theorem mem_some (z h t : Node) : z ∈ (⟨h, some t⟩ : Amp).occupied ↔ z = h ∨ z = t := by
  simp [Amp.occupied]

section Local
variable {ι : Type*} {b : ι → Amp} {i : ι}

/-- The four shapes of a normalized, well-formed particle. -/
theorem shape {a : Amp} (hw : a.WellFormed) (hn : HolesRuntime.normalize a = a) : ∃ x y : ℤ,
    a = ⟨(x, y), none⟩ ∨ a = ⟨(x, y), some (x, y + 1)⟩ ∨ a = ⟨(x, y), some (x - 1, y + 1)⟩ ∨
      a = ⟨(x, y), some (x - 1, y)⟩ := by
  obtain ⟨⟨x, y⟩, _ | ⟨u, w⟩⟩ := a
  · exact ⟨x, y, Or.inl rfl⟩
  · have hadj : lattice.Adj (x, y) (u, w) := hw
    have hc : ¬ (w < y ∨ (w = y ∧ x < u)) := by
      intro hc
      rw [normalize_swap (x, y) (u, w) hc] at hn
      have h1 := congrArg Amp.head hn
      exact lattice.ne_of_adj hadj h1.symm
    rw [adj_iff] at hadj
    simp only at hadj
    refine ⟨x, y, ?_⟩
    simp only [Amp.mk.injEq, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false,
      false_or, true_and]
    omega

/-- Under `hex : Exclusive b`, when slot `s` of particle `i` targets the node `z` (`hs : target (b i) compass s = some z`), the view reports occupancy by another particle exactly when `z` is occupied by a particle other than `i`: `Occ (holesView b i) s ↔ O b i z`. -/
theorem occ_node (hex : Exclusive b) {s : Slot} {z : Node}
    (hs : target (b i) compass s = some z) : Occ (holesView b i) s ↔ O b i z := by
  classical
  unfold Occ
  rw [holesView_eq hex, hs, Option.map_some]
  by_cases hz : z ∈ occupiedNodes b
  · rw [ite_eq_left hz]
    simp only [Option.some.injEq, HCell.particle.injEq, decide_eq_false_iff_not]
    constructor
    · intro hi
      obtain ⟨j, hj⟩ := hz
      exact ⟨j, fun h => hi (h ▸ hj), hj⟩
    · rintro ⟨j, hj, hzj⟩ hi
      exact Finset.disjoint_left.mp (hex j i hj) hzj hi
  · rw [ite_eq_right hz]
    simp only [Option.some.injEq, reduceCtorEq, false_iff]
    rintro ⟨j, -, hj⟩
    exact hz ⟨j, hj⟩

/-- Under `hex : Exclusive b`, if `b i = ⟨h, t⟩` and direction `d` from the head reaches `z` (`hz : h + dirVec d = z`), then the head slot `(false, d)` shows another particle exactly when `z` is occupied by a particle other than `i`: `Occ (holesView b i) (false, d) ↔ O b i z`. -/
theorem occH (hex : Exclusive b) {h : Node} {t : Option Node} (hb : b i = ⟨h, t⟩) (d : ZMod 6)
    {z : Node} (hz : h + dirVec d = z) : Occ (holesView b i) (false, d) ↔ O b i z :=
  occ_node hex (by rw [target_head, hb, hz])

/-- Under `hex : Exclusive b`, if `b i = ⟨h, some t⟩` and direction `d` from the tail reaches `z` (`hz : t + dirVec d = z`), then the tail slot `(true, d)` shows another particle exactly when `z` is occupied by a particle other than `i`: `Occ (holesView b i) (true, d) ↔ O b i z`. -/
theorem occT (hex : Exclusive b) {h t : Node} (hb : b i = ⟨h, some t⟩) (d : ZMod 6)
    {z : Node} (hz : t + dirVec d = z) : Occ (holesView b i) (true, d) ↔ O b i z :=
  occ_node hex (by rw [target_tail, hb, Option.map_some, hz])

/-- Under `hex : Exclusive b`, if `b i = ⟨h, t⟩`, then the head slot in direction `d` shows the viewer's own tail exactly when the tail is the node one step from the head in direction `d`: `Own (holesView b i) d ↔ t = some (h + dirVec d)`. -/
theorem own_iff (hex : Exclusive b) {h : Node} {t : Option Node} (hb : b i = ⟨h, t⟩)
    (d : ZMod 6) : Own (holesView b i) d ↔ t = some (h + dirVec d) := by
  classical
  unfold Own
  rw [holesView_eq hex, target_head, hb, Option.map_some]
  have hne : h + dirVec d ≠ h := by
    intro h0
    exact lattice.ne_of_adj (show lattice.Adj h (h + dirVec d) from ⟨d, rfl⟩) h0.symm
  have hm : h + dirVec d ∈ (⟨h, t⟩ : Amp).occupied ↔ t = some (h + dirVec d) := by
    cases t with
    | none => simp only [mem_none, reduceCtorEq, iff_false]; exact hne
    | some t =>
      rw [mem_some, Option.some.injEq]
      exact ⟨fun h => (h.resolve_left hne).symm, fun h => Or.inr h.symm⟩
  by_cases hz : h + dirVec d ∈ occupiedNodes b
  · rw [ite_eq_left hz]
    simp only [Option.some.injEq, HCell.particle.injEq, decide_eq_true_eq]
    exact hm
  · rw [ite_eq_right hz]
    simp only [Option.some.injEq, reduceCtorEq, false_iff]
    intro ht
    exact hz ⟨i, by rw [hb]; exact hm.mpr ht⟩

/-- Under `hex : Exclusive b`, the view reports particle `i` as contracted exactly when its tail is absent: `Con (holesView b i) ↔ (b i).tail = none`. -/
theorem con_iff (hex : Exclusive b) : Con (holesView b i) ↔ (b i).tail = none := by
  classical
  unfold Con
  rw [holesView_eq hex, target_tail]
  cases (b i).tail <;> simp

/-- If slots `s` and `s'` of particle `i` target the two upper neighbours of `w`, namely `(w.1 - 1, w.2 + 1)` and `(w.1, w.2 + 1)`, then the pairing bit for `s` and `s'` is `true` exactly when `w` lies below both ends of one particle other than `i`: `(holesView b i).paired s s' = true ↔ U b i w`. -/
theorem paired_node {s s' : Slot} {z z' w : Node} (hs : target (b i) compass s = some z)
    (hs' : target (b i) compass s' = some z') (hz : z = (w.1 - 1, w.2 + 1))
    (hz' : z' = (w.1, w.2 + 1)) :
    (holesView b i).paired s s' = true ↔ U b i w := by
  rw [holesView_paired_iff]
  constructor
  · rintro ⟨x, x', h1, h2, -, j, hj, h3, h4⟩
    rw [hs, Option.some.injEq] at h1
    rw [hs', Option.some.injEq] at h2
    subst h1; subst h2; subst hz; subst hz'
    exact ⟨j, hj, h3, h4⟩
  · rintro ⟨j, hj, h3, h4⟩
    refine ⟨z, z', hs, hs', ?_, j, hj, hz ▸ h3, hz' ▸ h4⟩
    rw [hz, hz']
    intro h
    have := congrArg Prod.fst h
    simp only at this
    omega

/-- If `b i = ⟨(x, y), t⟩`, then the pairing bit for the head's upper neighbours in directions `2` and `1` is `true` exactly when `(x, y)` lies below both ends of one particle other than `i`: `(holesView b i).paired (false, 2) (false, 1) = true ↔ U b i (x, y)`. -/
theorem pairH {x y : ℤ} {t : Option Node} (hb : b i = ⟨(x, y), t⟩) :
    (holesView b i).paired (false, 2) (false, 1) = true ↔ U b i (x, y) :=
  paired_node (target_head _ _) (target_head _ _)
    (by rw [hb, dv2]; exact ndeq (by dsimp only; try omega) (by dsimp only; try omega))
    (by rw [hb, dv1]; exact ndeq (by dsimp only; try omega) (by dsimp only; try omega))

/-- If `b i = ⟨h, some (x, y)⟩`, then the pairing bit for the tail's upper neighbours in directions `2` and `1` is `true` exactly when `(x, y)` lies below both ends of one particle other than `i`: `(holesView b i).paired (true, 2) (true, 1) = true ↔ U b i (x, y)`. -/
theorem pairT {h : Node} {x y : ℤ} (hb : b i = ⟨h, some (x, y)⟩) :
    (holesView b i).paired (true, 2) (true, 1) = true ↔ U b i (x, y) :=
  paired_node (z := (x, y) + dirVec 2) (z' := (x, y) + dirVec 1)
    (by rw [target_tail, hb]; rfl) (by rw [target_tail, hb]; rfl)
    (by rw [dv2]; exact ndeq (by dsimp only; try omega) (by dsimp only; try omega))
    (by rw [dv1]; exact ndeq (by dsimp only; try omega) (by dsimp only; try omega))

/-- Under `hex : Exclusive b`, for a contracted particle `b i = ⟨(x, y), none⟩`, the head slots in directions `4`, `5` and `0` report another particle exactly at the corresponding lower, lower-right and east neighbours `(x, y - 1)`, `(x + 1, y - 1)` and `(x + 1, y)`. -/
theorem viewC (hex : Exclusive b) {x y : ℤ} (hb : b i = ⟨(x, y), none⟩) :
    (Occ (holesView b i) (false, 4) ↔ O b i (x, y - 1)) ∧
    (Occ (holesView b i) (false, 5) ↔ O b i (x + 1, y - 1)) ∧
    (Occ (holesView b i) (false, 0) ↔ O b i (x + 1, y)) := by
  refine ⟨occH hex hb _ ?_, occH hex hb _ ?_, occH hex hb _ ?_⟩ <;>
    simp only [dv0, dv4, dv5] <;> exact ndeq (by omega) (by omega)

/-- Under `hex : Exclusive b`, for a particle `b i = ⟨(x, y), some (x, y + 1)⟩` with its tail above its head, the tail slots in directions `5`, `0`, `1`, `2` and `3` report another particle exactly at `(x + 1, y)`, `(x + 1, y + 1)`, `(x, y + 2)`, `(x - 1, y + 2)` and `(x - 1, y + 1)` respectively. -/
theorem viewR (hex : Exclusive b) {x y : ℤ} (hb : b i = ⟨(x, y), some (x, y + 1)⟩) :
    (Occ (holesView b i) (true, 5) ↔ O b i (x + 1, y)) ∧
    (Occ (holesView b i) (true, 0) ↔ O b i (x + 1, y + 1)) ∧
    (Occ (holesView b i) (true, 1) ↔ O b i (x, y + 2)) ∧
    (Occ (holesView b i) (true, 2) ↔ O b i (x - 1, y + 2)) ∧
    (Occ (holesView b i) (true, 3) ↔ O b i (x - 1, y + 1)) := by
  refine ⟨occT hex hb _ ?_, occT hex hb _ ?_, occT hex hb _ ?_, occT hex hb _ ?_,
    occT hex hb _ ?_⟩ <;>
    simp only [dv0, dv1, dv2, dv3, dv5] <;> exact ndeq (by omega) (by omega)

/-- Under `hex : Exclusive b`, for a particle `b i = ⟨(x, y), some (x - 1, y + 1)⟩` with its tail upper-left of its head, the tail slots in directions `0`, `1`, `2`, `3` and `4` report another particle exactly at `(x, y + 1)`, `(x - 1, y + 2)`, `(x - 2, y + 2)`, `(x - 2, y + 1)` and `(x - 1, y)` respectively. -/
theorem viewL (hex : Exclusive b) {x y : ℤ} (hb : b i = ⟨(x, y), some (x - 1, y + 1)⟩) :
    (Occ (holesView b i) (true, 0) ↔ O b i (x, y + 1)) ∧
    (Occ (holesView b i) (true, 1) ↔ O b i (x - 1, y + 2)) ∧
    (Occ (holesView b i) (true, 2) ↔ O b i (x - 2, y + 2)) ∧
    (Occ (holesView b i) (true, 3) ↔ O b i (x - 2, y + 1)) ∧
    (Occ (holesView b i) (true, 4) ↔ O b i (x - 1, y)) := by
  refine ⟨occT hex hb _ ?_, occT hex hb _ ?_, occT hex hb _ ?_, occT hex hb _ ?_,
    occT hex hb _ ?_⟩ <;>
    simp only [dv0, dv1, dv2, dv3, dv4] <;> exact ndeq (by omega) (by omega)

/-- Under `hex : Exclusive b`, for a horizontal particle `b i = ⟨(x, y), some (x - 1, y)⟩` with its tail west of its head, the tail slots in directions `1`, `2`, `3`, `4` and `5` and the head slots in directions `5`, `0` and `1` report another particle exactly at `(x - 1, y + 1)`, `(x - 2, y + 1)`, `(x - 2, y)`, `(x - 1, y - 1)`, `(x, y - 1)`, `(x + 1, y - 1)`, `(x + 1, y)` and `(x, y + 1)` respectively. -/
theorem viewH (hex : Exclusive b) {x y : ℤ} (hb : b i = ⟨(x, y), some (x - 1, y)⟩) :
    (Occ (holesView b i) (true, 1) ↔ O b i (x - 1, y + 1)) ∧
    (Occ (holesView b i) (true, 2) ↔ O b i (x - 2, y + 1)) ∧
    (Occ (holesView b i) (true, 3) ↔ O b i (x - 2, y)) ∧
    (Occ (holesView b i) (true, 4) ↔ O b i (x - 1, y - 1)) ∧
    (Occ (holesView b i) (true, 5) ↔ O b i (x, y - 1)) ∧
    (Occ (holesView b i) (false, 5) ↔ O b i (x + 1, y - 1)) ∧
    (Occ (holesView b i) (false, 0) ↔ O b i (x + 1, y)) ∧
    (Occ (holesView b i) (false, 1) ↔ O b i (x, y + 1)) := by
  refine ⟨occT hex hb _ ?_, occT hex hb _ ?_, occT hex hb _ ?_, occT hex hb _ ?_,
    occT hex hb _ ?_, occH hex hb _ ?_, occH hex hb _ ?_, occH hex hb _ ?_⟩ <;>
    simp only [dv0, dv1, dv2, dv3, dv4, dv5] <;> exact ndeq (by omega) (by omega)

/-- Under `hex : Exclusive b`, if the view reports particle `i` as contracted (`h : Con (holesView b i)`), then `b i` is a contracted particle at some coordinates `(x, y)`: `b i = ⟨(x, y), none⟩`. -/
theorem shapeC (hex : Exclusive b) (h : Con (holesView b i)) :
    ∃ x y : ℤ, b i = ⟨(x, y), none⟩ := by
  have ht := (con_iff hex).mp h
  rcases hb : b i with ⟨⟨x, y⟩, t⟩
  rw [hb] at ht
  exact ⟨x, y, by rw [show t = none from ht]⟩

/-- Under `hex : Exclusive b`, if the view reports the tail of particle `i` in direction `d` from its head (`h : Own (holesView b i) d`), then `b i` is expanded, with head `(x, y)` for some `x y : ℤ` and tail `(x, y) + dirVec d`. -/
theorem shapeOwn (hex : Exclusive b) {d : ZMod 6} (h : Own (holesView b i) d) :
    ∃ x y : ℤ, b i = ⟨(x, y), some ((x, y) + dirVec d)⟩ := by
  rcases hb : b i with ⟨⟨x, y⟩, t⟩
  exact ⟨x, y, by rw [(own_iff hex hb d).mp h]⟩

/-- Under `hex : Exclusive b`, if the view of particle `i` reports its own tail in direction `1` (`h : Own (holesView b i) 1`), then `b i` is expanded with head `(x, y)` and tail `(x, y + 1)` for some `x y : ℤ`. -/
theorem shape1 (hex : Exclusive b) (h : Own (holesView b i) 1) :
    ∃ x y : ℤ, b i = ⟨(x, y), some (x, y + 1)⟩ := by
  obtain ⟨x, y, hb⟩ := shapeOwn hex h
  refine ⟨x, y, ?_⟩
  rw [hb, dv1, Prod.mk_add_mk, add_zero]

/-- Under `hex : Exclusive b`, if the view of particle `i` reports its own tail in direction `2` (`h : Own (holesView b i) 2`), then `b i` is expanded with head `(x, y)` and tail `(x - 1, y + 1)` for some `x y : ℤ`. -/
theorem shape2 (hex : Exclusive b) (h : Own (holesView b i) 2) :
    ∃ x y : ℤ, b i = ⟨(x, y), some (x - 1, y + 1)⟩ := by
  obtain ⟨x, y, hb⟩ := shapeOwn hex h
  refine ⟨x, y, ?_⟩
  rw [hb, dv2, Prod.mk_add_mk, ← sub_eq_add_neg]

/-- Under `hex : Exclusive b`, if the view of particle `i` reports its own tail in direction `3` (`h : Own (holesView b i) 3`), then `b i` is expanded with head `(x, y)` and tail `(x - 1, y)` for some `x y : ℤ`. -/
theorem shape3 (hex : Exclusive b) (h : Own (holesView b i) 3) :
    ∃ x y : ℤ, b i = ⟨(x, y), some (x - 1, y)⟩ := by
  obtain ⟨x, y, hb⟩ := shapeOwn hex h
  refine ⟨x, y, ?_⟩
  rw [hb, dv3, Prod.mk_add_mk, ← sub_eq_add_neg, add_zero]

/-- A rule that applies to the view is a move in coordinates. -/
theorem rule_trans (hex : Exclusive b) {c : Command} (h : Rule (holesView b i) c) :
    ∃ a', Trans (O b i) (U b i) (b i) c a' := by
  cases h with
  | c1r h0 h1 h2 =>
    obtain ⟨x, y, hb⟩ := shapeC hex h0
    obtain ⟨e4, e5, e0⟩ := viewC hex hb
    rw [hb]; exact ⟨_, .c1r x y (e4.mp h1) (mt e5.mpr h2)⟩
  | c1l h0 h1 h2 =>
    obtain ⟨x, y, hb⟩ := shapeC hex h0
    obtain ⟨e4, e5, e0⟩ := viewC hex hb
    rw [hb]; exact ⟨_, .c1l x y (e5.mp h1) (mt e4.mpr h2)⟩
  | c2 h0 h1 h2 =>
    obtain ⟨x, y, hb⟩ := shapeC hex h0
    obtain ⟨e4, e5, e0⟩ := viewC hex hb
    rw [hb]; exact ⟨_, .c2 x y ((pairH hb).mp h1) (mt e0.mpr h2)⟩
  | r1 h0 h1 =>
    obtain ⟨x, y, hb⟩ := shape1 hex h0
    obtain ⟨e5, e0, e1, e2, e3⟩ := viewR hex hb
    rw [e5, e0, e1, e2, e3] at h1
    rw [hb]; exact ⟨_, .r1 x y h1⟩
  | r2 h0 h1 h2 =>
    obtain ⟨x, y, hb⟩ := shape1 hex h0
    obtain ⟨e5, e0, e1, e2, e3⟩ := viewR hex hb
    rw [e0, e1, e2, e3] at h2
    rw [hb]; exact ⟨_, .r2 x y (mt e5.mpr h1) h2⟩
  | r3 h0 h1 h2 h3 =>
    obtain ⟨x, y, hb⟩ := shape1 hex h0
    obtain ⟨e5, e0, e1, e2, e3⟩ := viewR hex hb
    rw [e5, e0, e1, e2] at h3
    rw [hb]; exact ⟨_, .r3 x y (mt e3.mpr h1) ((pairT hb).mp h2) h3⟩
  | l1 h0 h1 =>
    obtain ⟨x, y, hb⟩ := shape2 hex h0
    obtain ⟨e0, e1, e2, e3, e4⟩ := viewL hex hb
    rw [e0, e1, e2, e3, e4] at h1
    rw [hb]; exact ⟨_, .l1 x y h1⟩
  | l2 h0 h1 h2 =>
    obtain ⟨x, y, hb⟩ := shape2 hex h0
    obtain ⟨e0, e1, e2, e3, e4⟩ := viewL hex hb
    rw [e0, e1, e2, e3] at h2
    rw [hb]; exact ⟨_, .l2 x y (mt e4.mpr h1) h2⟩
  | l3 h0 h1 h2 h3 =>
    obtain ⟨x, y, hb⟩ := shape2 hex h0
    obtain ⟨e0, e1, e2, e3, e4⟩ := viewL hex hb
    rw [e1, e2, e3, e4] at h3
    rw [hb]; exact ⟨_, .l3 x y (mt e0.mpr h1) ((pairT hb).mp h2) h3⟩
  | h1 h0 h1 =>
    obtain ⟨x, y, hb⟩ := shape3 hex h0
    obtain ⟨e1, e2, e3, e4, e5, f5, f0, f1⟩ := viewH hex hb
    rw [e1, e2, e3, e4, e5] at h1
    rw [hb]; exact ⟨_, .h1 x y h1⟩
  | h2 h0 h1 h2 h3 =>
    obtain ⟨x, y, hb⟩ := shape3 hex h0
    obtain ⟨e1, e2, e3, e4, e5, f5, f0, f1⟩ := viewH hex hb
    rw [e1, e2, e3, e4] at h3
    rw [e4, f5] at h2
    rw [hb]; exact ⟨_, .h2 x y (mt e5.mpr h1) h2 h3⟩
  | h3 h0 h1 h2 h3 =>
    obtain ⟨x, y, hb⟩ := shape3 hex h0
    obtain ⟨e1, e2, e3, e4, e5, f5, f0, f1⟩ := viewH hex hb
    rw [f5, f0, f1, e1] at h3
    rw [e4, f5] at h2
    rw [hb]; exact ⟨_, .h3 x y (mt e5.mpr h1) h2 h3⟩
  | h4 h0 h1 h2 h3 =>
    obtain ⟨x, y, hb⟩ := shape3 hex h0
    obtain ⟨e1, e2, e3, e4, e5, f5, f0, f1⟩ := viewH hex hb
    rw [e5, f5, f0, f1, e1] at h3
    rw [e5, f5] at h2
    rw [hb]; exact ⟨_, .h4 x y (mt e4.mpr h1) h2 h3⟩
  | h5 h0 h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨x, y, hb⟩ := shape3 hex h0
    obtain ⟨e1, e2, e3, e4, e5, f5, f0, f1⟩ := viewH hex hb
    rw [hb]
    exact ⟨_, .h5 x y (mt e4.mpr h1) (mt e5.mpr h2) (mt f5.mpr h3) (mt f0.mpr h4)
      (mt f1.mpr h5) (e1.mp h6) (mt (pairT hb).mpr h7)⟩

/-- Under `hex : Exclusive b`, if `b i` is expanded with head `(x, y)` and tail `(x, y + 1)` (`hb`), then the view of particle `i` reports its own tail in direction `1`: `Own (holesView b i) 1`. -/
theorem own1 (hex : Exclusive b) {x y : ℤ} (hb : b i = ⟨(x, y), some (x, y + 1)⟩) :
    Own (holesView b i) 1 := by
  rw [own_iff hex hb, dv1, Prod.mk_add_mk, add_zero]

/-- Under `hex : Exclusive b`, if `b i` is expanded with head `(x, y)` and tail `(x - 1, y + 1)` (`hb`), then the view of particle `i` reports its own tail in direction `2`: `Own (holesView b i) 2`. -/
theorem own2 (hex : Exclusive b) {x y : ℤ} (hb : b i = ⟨(x, y), some (x - 1, y + 1)⟩) :
    Own (holesView b i) 2 := by
  rw [own_iff hex hb, dv2, Prod.mk_add_mk, ← sub_eq_add_neg]

/-- Under `hex : Exclusive b`, if `b i` is expanded with head `(x, y)` and tail `(x - 1, y)` (`hb`), then the view of particle `i` reports its own tail in direction `3`: `Own (holesView b i) 3`. -/
theorem own3 (hex : Exclusive b) {x y : ℤ} (hb : b i = ⟨(x, y), some (x - 1, y)⟩) :
    Own (holesView b i) 3 := by
  rw [own_iff hex hb, dv3, Prod.mk_add_mk, ← sub_eq_add_neg, add_zero]

/-- A move in coordinates is a rule that applies to the view. -/
theorem trans_rule (hex : Exclusive b) {a a' : Amp} {c : Command} (hb : b i = a)
    (h : Trans (O b i) (U b i) a c a') : Rule (holesView b i) c := by
  cases h with
  | c1r x y h1 h2 =>
    obtain ⟨e4, e5, e0⟩ := viewC hex hb
    exact .c1r ((con_iff hex).mpr (by rw [hb])) (e4.mpr h1) (mt e5.mp h2)
  | c1l x y h1 h2 =>
    obtain ⟨e4, e5, e0⟩ := viewC hex hb
    exact .c1l ((con_iff hex).mpr (by rw [hb])) (e5.mpr h1) (mt e4.mp h2)
  | c2 x y h1 h2 =>
    obtain ⟨e4, e5, e0⟩ := viewC hex hb
    exact .c2 ((con_iff hex).mpr (by rw [hb])) ((pairH hb).mpr h1) (mt e0.mp h2)
  | r1 x y h1 =>
    obtain ⟨e5, e0, e1, e2, e3⟩ := viewR hex hb
    exact .r1 (own1 hex hb) (by rw [e5, e0, e1, e2, e3]; exact h1)
  | r2 x y h1 h2 =>
    obtain ⟨e5, e0, e1, e2, e3⟩ := viewR hex hb
    exact .r2 (own1 hex hb) (mt e5.mp h1) (by rw [e0, e1, e2, e3]; exact h2)
  | r3 x y h1 h2 h3 =>
    obtain ⟨e5, e0, e1, e2, e3⟩ := viewR hex hb
    exact .r3 (own1 hex hb) (mt e3.mp h1) ((pairT hb).mpr h2)
      (by rw [e5, e0, e1, e2]; exact h3)
  | l1 x y h1 =>
    obtain ⟨e0, e1, e2, e3, e4⟩ := viewL hex hb
    exact .l1 (own2 hex hb) (by rw [e0, e1, e2, e3, e4]; exact h1)
  | l2 x y h1 h2 =>
    obtain ⟨e0, e1, e2, e3, e4⟩ := viewL hex hb
    exact .l2 (own2 hex hb) (mt e4.mp h1) (by rw [e0, e1, e2, e3]; exact h2)
  | l3 x y h1 h2 h3 =>
    obtain ⟨e0, e1, e2, e3, e4⟩ := viewL hex hb
    exact .l3 (own2 hex hb) (mt e0.mp h1) ((pairT hb).mpr h2)
      (by rw [e1, e2, e3, e4]; exact h3)
  | h1 x y h1 =>
    obtain ⟨e1, e2, e3, e4, e5, f5, f0, f1⟩ := viewH hex hb
    exact .h1 (own3 hex hb) (by rw [e1, e2, e3, e4, e5]; exact h1)
  | h2 x y h1 h2 h3 =>
    obtain ⟨e1, e2, e3, e4, e5, f5, f0, f1⟩ := viewH hex hb
    exact .h2 (own3 hex hb) (mt e5.mp h1) (by rw [e4, f5]; exact h2)
      (by rw [e1, e2, e3, e4]; exact h3)
  | h3 x y h1 h2 h3 =>
    obtain ⟨e1, e2, e3, e4, e5, f5, f0, f1⟩ := viewH hex hb
    exact .h3 (own3 hex hb) (mt e5.mp h1) (by rw [e4, f5]; exact h2)
      (by rw [f5, f0, f1, e1]; exact h3)
  | h4 x y h1 h2 h3 =>
    obtain ⟨e1, e2, e3, e4, e5, f5, f0, f1⟩ := viewH hex hb
    exact .h4 (own3 hex hb) (mt e4.mp h1) (by rw [e5, f5]; exact h2)
      (by rw [e5, f5, f0, f1, e1]; exact h3)
  | h5 x y h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨e1, e2, e3, e4, e5, f5, f0, f1⟩ := viewH hex hb
    exact .h5 (own3 hex hb) (mt e4.mp h1) (mt e5.mp h2) (mt f5.mp h3) (mt f0.mp h4)
      (mt f1.mp h5) (e1.mpr h6) (mt (pairT hb).mp h7)

/-- If contracting particle `i` by `c` leaves the single node `k` (`hk : afterContract (b i) c = ⟨k, none⟩`), expanding in direction `d` reaches `n` (`hn : k + dirVec d = n`), `n` is not occupied by another particle (`hO : ¬ O b i n`), and normalizing the expanded particle `⟨k, some n⟩` gives `a'` (`ha`), then committing the expansion command `⟨c, some d⟩` for `i` yields `some a'` and the move is performed. -/
theorem commit_exp {c : Option Bool} {d : ZMod 6} {k n : Node} {a' : Amp}
    (hk : afterContract (b i) c = ⟨k, none⟩) (hn : k + dirVec d = n) (hO : ¬ O b i n)
    (ha : HolesRuntime.normalize ⟨k, some n⟩ = a') :
    commit b i ⟨c, some d⟩ = some a' ∧ performed b i ⟨c, some d⟩ = true := by
  classical
  subst hn
  have hL : ExpandLegal b i (afterContract (b i) c) d := by
    rw [hk]
    exact ⟨rfl, fun j hj hz => hO ⟨j, hj, hz⟩⟩
  have hc : commit b i ⟨c, some d⟩ = some a' := by
    simp only [commit, ite_eq_left hL]
    rw [hk]
    simp only [expandBody]
    rw [ha]
  exact ⟨hc, by simp [performed, hc]⟩

/-- If `b i` is expanded with head `h` and tail `t` (`hb`), then committing the contraction command `⟨some e, none⟩` for `i` yields the contracted particle at `h` when `e` is true and at `t` otherwise, and the move is performed. -/
theorem commit_con {e : Bool} {h t : Node} (hb : b i = ⟨h, some t⟩) :
    commit b i ⟨some e, none⟩ = some ⟨if e then h else t, none⟩ ∧
      performed b i ⟨some e, none⟩ = true := by
  classical
  have hc : commit b i ⟨some e, none⟩ = some ⟨if e then h else t, none⟩ := by
    simp only [commit, afterContract, hb]
    cases e <;> rfl
  exact ⟨hc, by simp [performed, hc, hb]⟩

/-- The commit performs every move in coordinates. -/
theorem trans_commit {a a' : Amp} {c : Command} (hb : b i = a)
    (h : Trans (O b i) (U b i) a c a') :
    commit b i c = some a' ∧ performed b i c = true := by
  cases h with
  | c1r x y h1 h2 =>
    refine commit_exp (k := (x, y)) (n := (x + 1, y - 1)) (by rw [hb]; rfl) ?_ h2 ?_
    · simp only [dv5]; exact ndeq (by omega) (by omega)
    · exact normalize_swap _ _ (by simp only; omega)
  | c1l x y h1 h2 =>
    refine commit_exp (k := (x, y)) (n := (x, y - 1)) (by rw [hb]; rfl) ?_ h2 ?_
    · simp only [dv4]; exact ndeq (by omega) (by omega)
    · exact normalize_swap _ _ (by simp only; omega)
  | c2 x y h1 h2 =>
    refine commit_exp (k := (x, y)) (n := (x + 1, y)) (by rw [hb]; rfl) ?_ h2 ?_
    · simp only [dv0]; exact ndeq (by omega) (by omega)
    · exact normalize_swap _ _ (by simp only [true_and]; omega)
  | r1 x y h1 => exact commit_con hb
  | r2 x y h1 h2 =>
    refine commit_exp (k := (x, y)) (n := (x + 1, y)) (by rw [hb]; rfl) ?_ h1 ?_
    · simp only [dv0]; exact ndeq (by omega) (by omega)
    · exact normalize_swap _ _ (by simp only [true_and]; omega)
  | r3 x y h1 h2 h3 =>
    refine commit_exp (k := (x, y)) (n := (x - 1, y + 1)) (by rw [hb]; rfl) ?_ h1 ?_
    · simp only [dv2]; exact ndeq (by omega) (by omega)
    · exact normalize_keep _ _ (by simp only; omega)
  | l1 x y h1 => exact commit_con hb
  | l2 x y h1 h2 =>
    refine commit_exp (k := (x, y)) (n := (x - 1, y)) (by rw [hb]; rfl) ?_ h1 ?_
    · simp only [dv3]; exact ndeq (by omega) (by omega)
    · exact normalize_keep _ _ (by simp only; omega)
  | l3 x y h1 h2 h3 =>
    refine commit_exp (k := (x, y)) (n := (x, y + 1)) (by rw [hb]; rfl) ?_ h1 ?_
    · simp only [dv1]; exact ndeq (by omega) (by omega)
    · exact normalize_keep _ _ (by simp only; omega)
  | h1 x y h1 => exact commit_con hb
  | h2 x y h1 h2 h3 =>
    refine commit_exp (k := (x, y)) (n := (x, y - 1)) (by rw [hb]; rfl) ?_ h1 ?_
    · simp only [dv4]; exact ndeq (by omega) (by omega)
    · exact normalize_swap _ _ (by simp only; omega)
  | h3 x y h1 h2 h3 =>
    refine commit_exp (k := (x - 1, y)) (n := (x, y - 1)) (by rw [hb]; rfl) ?_ h1 ?_
    · simp only [dv5]; exact ndeq (by omega) (by omega)
    · exact normalize_swap _ _ (by simp only; omega)
  | h4 x y h1 h2 h3 =>
    refine commit_exp (k := (x - 1, y)) (n := (x - 1, y - 1)) (by rw [hb]; rfl) ?_ h1 ?_
    · simp only [dv4]; exact ndeq (by omega) (by omega)
    · exact normalize_swap _ _ (by simp only; omega)
  | h5 x y h1 h2 h3 h4 h5 h6 h7 => exact commit_con hb

/-- An enabled particle of the algorithm makes one of the moves. -/
theorem enabled_step [DecidableEq ι] (hex : Exclusive b) (h : Enabled alg b i) :
    ∃ c a', Trans (O b i) (U b i) (b i) c a' ∧ stepBody alg b i = Function.update b i a' := by
  classical
  by_cases hc : ∃ c, Rule (holesView b i) c
  · have hA : alg (holesView b i) = Classical.choose hc := by simp only [alg, dite_eq_left hc]
    obtain ⟨a', ht⟩ := rule_trans hex (Classical.choose_spec hc)
    refine ⟨_, a', ht, ?_⟩
    unfold stepBody
    rw [ite_eq_left h, hA, (trans_commit rfl ht).1]
  · have hA : alg (holesView b i) = ⟨none, none⟩ := by simp only [alg, dite_eq_right hc]
    unfold Enabled at h
    rw [hA] at h
    simp [performed] at h

/-- A particle that is not enabled has no move. -/
theorem no_trans (hex : Exclusive b) (h : ¬ Enabled alg b i) {a a' : Amp} {c : Command}
    (hb : b i = a) : ¬ Trans (O b i) (U b i) a c a' := by
  classical
  intro ht
  have hc : ∃ c, Rule (holesView b i) c := ⟨c, trans_rule hex hb ht⟩
  apply h
  have hA : alg (holesView b i) = Classical.choose hc := by simp only [alg, dite_eq_left hc]
  obtain ⟨a'', ht'⟩ := rule_trans hex (Classical.choose_spec hc)
  unfold Enabled
  rw [hA]
  exact (trans_commit rfl ht').2

end Local

/-! ## Connectivity -/

/-- One lattice step inside `S`. -/
def Rel (S : Set Node) (p q : Node) : Prop := p ∈ S ∧ q ∈ S ∧ lattice.Adj p q

/-- If `p ∈ S` (`hp`) and `q` is reachable from `p` by a chain of `Rel S` steps (`h`), then `q ∈ S` as well, and the corresponding vertices `⟨p, hp⟩` and `⟨q, hq⟩` are reachable in the induced graph `induced S`. -/
theorem reach_of_rel {S : Set Node} {p q : Node} (hp : p ∈ S)
    (h : Relation.ReflTransGen (Rel S) p q) : ∃ hq : q ∈ S,
      (induced S).Reachable ⟨p, hp⟩ ⟨q, hq⟩ := by
  induction h with
  | refl => exact ⟨hp, SimpleGraph.Reachable.refl _⟩
  | tail _ h2 ih =>
    obtain ⟨hq, hr⟩ := ih
    exact ⟨h2.2.1, hr.trans (SimpleGraph.Adj.reachable
      (G := induced S) (u := ⟨_, hq⟩) (v := ⟨_, h2.2.1⟩) h2.2.2)⟩

/-- If the vertices `p` and `q` of the induced graph `induced S` are reachable from one another (`h`), then their underlying nodes `p.1` and `q.1` are joined by a chain of `Rel S` steps. -/
theorem rel_of_reach {S : Set Node} {p q : S} (h : (induced S).Reachable p q) :
    Relation.ReflTransGen (Rel S) p.1 q.1 := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact .refl
  | @tail u v _ h2 ih => exact ih.tail ⟨u.2, v.2, h2⟩

/-- Connectivity from one node. -/
theorem conn_of {S : Set Node} {k : Node} (hk : k ∈ S)
    (h : ∀ z ∈ S, Relation.ReflTransGen (Rel S) k z) : ConnectedShape S := by
  have key : ∀ z : S, (induced S).Reachable ⟨k, hk⟩ z := by
    rintro ⟨z, hz⟩
    exact (reach_of_rel hk (h z hz)).2
  exact SimpleGraph.Connected.mk (preconnected := fun u v => (key u).symm.trans (key v))
    (nonempty := ⟨⟨k, hk⟩⟩)

/-- If the shape `S` is connected (`h : ConnectedShape S`) and `p` and `q` both lie in `S` (`hp`, `hq`), then `q` is reachable from `p` by a chain of `Rel S` steps. -/
theorem conn_rel {S : Set Node} (h : ConnectedShape S) {p q : Node} (hp : p ∈ S) (hq : q ∈ S) :
    Relation.ReflTransGen (Rel S) p q :=
  rel_of_reach (h.preconnected ⟨p, hp⟩ ⟨q, hq⟩)

/-- Connectivity of a shape depends only on its membership: if `S` and `S'` have the same members (`h`) and `S` is connected (`hc`), then `S'` is connected. -/
theorem conn_congr {S S' : Set Node} (h : ∀ z, z ∈ S ↔ z ∈ S') (hc : ConnectedShape S) :
    ConnectedShape S' := by
  rwa [← Set.ext h]

/-- Adding neighbours of a node keeps a shape connected. -/
theorem conn_add {S S' : Set Node} {k : Node} (hc : ConnectedShape S) (hk : k ∈ S)
    (hsub : ∀ z ∈ S, z ∈ S') (hnew : ∀ z ∈ S', z ∈ S ∨ lattice.Adj k z) : ConnectedShape S' := by
  refine conn_of (hsub k hk) fun z hz => ?_
  rcases hnew z hz with h | h
  · have h' := conn_rel hc hk h
    clear hz h
    induction h' with
    | refl => exact .refl
    | tail _ h2 ih => exact ih.tail ⟨hsub _ h2.1, hsub _ h2.2.1, h2.2.2⟩
  · exact .single ⟨hsub k hk, hz, h⟩

/-- **Local connectivity.** Remove `r` from a connected shape, keep its neighbour `k`, and add
neighbours `N` of `k`. If the ring `k, n1, ..., n5` around `r` satisfies `Ok`, the new shape is
connected. -/
theorem ring_conn {O N : Node → Prop} {r k n1 n2 n3 n4 n5 : Node} {B1 B2 B3 B4 B5 : Prop}
    (hc : ConnectedShape {z | O z ∨ z = k ∨ z = r}) (hN : ∀ z, N z → lattice.Adj k z)
    (h01 : lattice.Adj k n1) (h12 : lattice.Adj n1 n2) (h23 : lattice.Adj n2 n3)
    (h34 : lattice.Adj n3 n4) (h45 : lattice.Adj n4 n5) (h50 : lattice.Adj n5 k)
    (hr : ∀ z, lattice.Adj r z → z = k ∨ z = n1 ∨ z = n2 ∨ z = n3 ∨ z = n4 ∨ z = n5)
    (hB : (O n1 → B1) ∧ (O n2 → B2) ∧ (O n3 → B3) ∧ (O n4 → B4) ∧ (O n5 → B5))
    (hB' : (B1 → O n1 ∨ N n1) ∧ (B2 → O n2 ∨ N n2) ∧ (B3 → O n3 ∨ N n3) ∧
      (B4 → O n4 ∨ N n4) ∧ (B5 → O n5 ∨ N n5)) (hok : Ok B1 B2 B3 B4 B5) :
    ConnectedShape {z | O z ∨ z = k ∨ N z} := by
  set S' : Set Node := {z | O z ∨ z = k ∨ N z} with hS'
  have hk : k ∈ S' := Or.inr (Or.inl rfl)
  have mem : ∀ z, O z ∨ N z → z ∈ S' := fun z h => h.elim Or.inl (fun h => Or.inr (Or.inr h))
  obtain ⟨b1, b2, b3, b4, b5⟩ := hB
  obtain ⟨c1, c2, c3, c4, c5⟩ := hB'
  have m1 := fun h => mem n1 (c1 h)
  have m2 := fun h => mem n2 (c2 h)
  have m3 := fun h => mem n3 (c3 h)
  have m4 := fun h => mem n4 (c4 h)
  have m5 := fun h => mem n5 (c5 h)
  have r1 : B1 → Relation.ReflTransGen (Rel S') k n1 := fun h => .single ⟨hk, m1 h, h01⟩
  have r5 : B5 → Relation.ReflTransGen (Rel S') k n5 := fun h => .single ⟨hk, m5 h, h50.symm⟩
  have u2 : B2 → B1 → Relation.ReflTransGen (Rel S') k n2 := fun h h' =>
    (r1 h').tail ⟨m1 h', m2 h, h12⟩
  have u3 : B3 → B2 → B1 → Relation.ReflTransGen (Rel S') k n3 := fun h h' h'' =>
    (u2 h' h'').tail ⟨m2 h', m3 h, h23⟩
  have d4 : B4 → B5 → Relation.ReflTransGen (Rel S') k n4 := fun h h' =>
    (r5 h').tail ⟨m5 h', m4 h, h45.symm⟩
  have d3 : B3 → B4 → B5 → Relation.ReflTransGen (Rel S') k n3 := fun h h' h'' =>
    (d4 h' h'').tail ⟨m4 h', m3 h, h34.symm⟩
  have r2 : B2 → Relation.ReflTransGen (Rel S') k n2 := fun h => by
    rcases hok.1 h with h1 | ⟨h3, h4, h5⟩
    · exact u2 h h1
    · exact (d3 h3 h4 h5).tail ⟨m3 h3, m2 h, h23.symm⟩
  have r3 : B3 → Relation.ReflTransGen (Rel S') k n3 := fun h => by
    rcases hok.2.1 h with ⟨h2, h1⟩ | ⟨h4, h5⟩
    · exact u3 h h2 h1
    · exact d3 h h4 h5
  have r4 : B4 → Relation.ReflTransGen (Rel S') k n4 := fun h => by
    rcases hok.2.2 h with h5 | ⟨h3, h2, h1⟩
    · exact d4 h h5
    · exact (u3 h3 h2 h1).tail ⟨m3 h3, m4 h, h34⟩
  have near : ∀ z, O z → lattice.Adj r z → Relation.ReflTransGen (Rel S') k z := by
    intro z hz ha
    rcases hr z ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .refl
    · exact r1 (b1 hz)
    · exact r2 (b2 hz)
    · exact r3 (b3 hz)
    · exact r4 (b4 hz)
    · exact r5 (b5 hz)
  have walk : ∀ z, Relation.ReflTransGen (Rel {z | O z ∨ z = k ∨ z = r}) k z →
      z = r ∨ Relation.ReflTransGen (Rel S') k z := by
    intro z hz
    induction hz with
    | refl => exact Or.inr .refl
    | @tail u v _ huv ih =>
      obtain ⟨-, hv, hadj⟩ := huv
      rcases hv with hv | hv | hv
      · right
        rcases ih with rfl | ih
        · exact near v hv hadj
        · refine ih.tail ⟨?_, Or.inl hv, hadj⟩
          rcases Relation.ReflTransGen.cases_tail ih with h | ⟨_, _, h⟩
          · rw [h]; exact hk
          · exact h.2.1
      · right; rw [hv]
      · exact Or.inl hv
  have hkS : k ∈ {z | O z ∨ z = k ∨ z = r} := Or.inr (Or.inl rfl)
  refine conn_of hk fun z hz => ?_
  rcases hz with hz | hz | hz
  · rcases walk z (conn_rel hc hkS (Or.inl hz)) with h | h
    · subst h
      -- `z = r` is occupied by another particle as well: walk to it through a neighbour
      by_cases hrk : z = k
      · rw [hrk]
      · rcases Relation.ReflTransGen.cases_tail (conn_rel hc hkS (Or.inl hz)) with h | ⟨u, hu, h⟩
        · exact absurd h hrk
        · rcases walk u hu with h' | h'
          · subst h'; exact absurd h.2.2 (lattice.irrefl)
          · refine h'.tail ⟨?_, Or.inl hz, h.2.2⟩
            rcases Relation.ReflTransGen.cases_tail h' with h'' | ⟨_, _, h''⟩
            · rw [h'']; exact hk
            · exact h''.2.1
    · exact h
  · rw [hz]
  · exact .single ⟨hk, Or.inr (Or.inr hz), hN z hz⟩

/-- If `z` is lattice-adjacent to `(x, y)` (`h`), then `z` is one of the six neighbours of `(x, y)`, in the order east, upper, upper-left, west, lower, and lower-right. -/
theorem ring_nodes {z : Node} {x y : ℤ} (h : lattice.Adj (x, y) z) : z = (x + 1, y) ∨
    z = (x, y + 1) ∨ z = (x - 1, y + 1) ∨ z = (x - 1, y) ∨ z = (x, y - 1) ∨
    z = (x + 1, y - 1) := by
  obtain ⟨u, w⟩ := z
  rw [adj_iff] at h
  simpa only [Prod.mk.injEq] using h

/-- `ring_conn` when the removed endpoint is above right of the kept head. -/
theorem ringR {O N : Node → Prop} (x y : ℤ) {B1 B2 B3 B4 B5 : Prop} {h h' : Node}
    {t t' : Option Node}
    (hc : ConnectedShape {z | O z ∨ z ∈ (⟨h, t⟩ : Amp).occupied})
    (hS : ∀ z, z ∈ (⟨h, t⟩ : Amp).occupied ↔ z = (x, y) ∨ z = (x, y + 1))
    (hS' : ∀ z, z ∈ (⟨h', t'⟩ : Amp).occupied ↔ z = (x, y) ∨ N z)
    (hN : ∀ z, N z → lattice.Adj (x, y) z)
    (hB : (O (x + 1, y) → B1) ∧ (O (x + 1, y + 1) → B2) ∧ (O (x, y + 2) → B3) ∧ (O (x - 1, y + 2) → B4) ∧
      (O (x - 1, y + 1) → B5))
    (hB' : (B1 → O (x + 1, y) ∨ N (x + 1, y)) ∧ (B2 → O (x + 1, y + 1) ∨ N (x + 1, y + 1)) ∧
      (B3 → O (x, y + 2) ∨ N (x, y + 2)) ∧ (B4 → O (x - 1, y + 2) ∨ N (x - 1, y + 2)) ∧
      (B5 → O (x - 1, y + 1) ∨ N (x - 1, y + 1))) (hok : Ok B1 B2 B3 B4 B5) :
    ConnectedShape {z | O z ∨ z ∈ (⟨h', t'⟩ : Amp).occupied} := by
  refine conn_congr (fun z => or_congr_right (hS' z).symm) (ring_conn
    (conn_congr (fun z => or_congr_right (hS z)) hc) hN (adj_mk (by omega)) (adj_mk (by omega))
    (adj_mk (by omega)) (adj_mk (by omega)) (adj_mk (by omega)) (adj_mk (by omega)) ?_
    hB hB' hok)
  rintro ⟨u, w⟩ hz
  have := ring_nodes hz
  simp only [Prod.mk.injEq] at this ⊢
  omega

/-- `ring_conn` when the removed endpoint is above left of the kept head. -/
theorem ringL {O N : Node → Prop} (x y : ℤ) {B1 B2 B3 B4 B5 : Prop} {h h' : Node}
    {t t' : Option Node}
    (hc : ConnectedShape {z | O z ∨ z ∈ (⟨h, t⟩ : Amp).occupied})
    (hS : ∀ z, z ∈ (⟨h, t⟩ : Amp).occupied ↔ z = (x, y) ∨ z = (x - 1, y + 1))
    (hS' : ∀ z, z ∈ (⟨h', t'⟩ : Amp).occupied ↔ z = (x, y) ∨ N z)
    (hN : ∀ z, N z → lattice.Adj (x, y) z)
    (hB : (O (x, y + 1) → B1) ∧ (O (x - 1, y + 2) → B2) ∧ (O (x - 2, y + 2) → B3) ∧ (O (x - 2, y + 1) → B4) ∧
      (O (x - 1, y) → B5))
    (hB' : (B1 → O (x, y + 1) ∨ N (x, y + 1)) ∧ (B2 → O (x - 1, y + 2) ∨ N (x - 1, y + 2)) ∧
      (B3 → O (x - 2, y + 2) ∨ N (x - 2, y + 2)) ∧ (B4 → O (x - 2, y + 1) ∨ N (x - 2, y + 1)) ∧
      (B5 → O (x - 1, y) ∨ N (x - 1, y))) (hok : Ok B1 B2 B3 B4 B5) :
    ConnectedShape {z | O z ∨ z ∈ (⟨h', t'⟩ : Amp).occupied} := by
  refine conn_congr (fun z => or_congr_right (hS' z).symm) (ring_conn
    (conn_congr (fun z => or_congr_right (hS z)) hc) hN (adj_mk (by omega)) (adj_mk (by omega))
    (adj_mk (by omega)) (adj_mk (by omega)) (adj_mk (by omega)) (adj_mk (by omega)) ?_
    hB hB' hok)
  rintro ⟨u, w⟩ hz
  have := ring_nodes hz
  simp only [Prod.mk.injEq] at this ⊢
  omega

/-- `ring_conn` when the removed endpoint is left of the kept head. -/
theorem ringT {O N : Node → Prop} (x y : ℤ) {B1 B2 B3 B4 B5 : Prop} {h h' : Node}
    {t t' : Option Node}
    (hc : ConnectedShape {z | O z ∨ z ∈ (⟨h, t⟩ : Amp).occupied})
    (hS : ∀ z, z ∈ (⟨h, t⟩ : Amp).occupied ↔ z = (x, y) ∨ z = (x - 1, y))
    (hS' : ∀ z, z ∈ (⟨h', t'⟩ : Amp).occupied ↔ z = (x, y) ∨ N z)
    (hN : ∀ z, N z → lattice.Adj (x, y) z)
    (hB : (O (x - 1, y + 1) → B1) ∧ (O (x - 2, y + 1) → B2) ∧ (O (x - 2, y) → B3) ∧ (O (x - 1, y - 1) → B4) ∧
      (O (x, y - 1) → B5))
    (hB' : (B1 → O (x - 1, y + 1) ∨ N (x - 1, y + 1)) ∧ (B2 → O (x - 2, y + 1) ∨ N (x - 2, y + 1)) ∧
      (B3 → O (x - 2, y) ∨ N (x - 2, y)) ∧ (B4 → O (x - 1, y - 1) ∨ N (x - 1, y - 1)) ∧
      (B5 → O (x, y - 1) ∨ N (x, y - 1))) (hok : Ok B1 B2 B3 B4 B5) :
    ConnectedShape {z | O z ∨ z ∈ (⟨h', t'⟩ : Amp).occupied} := by
  refine conn_congr (fun z => or_congr_right (hS' z).symm) (ring_conn
    (conn_congr (fun z => or_congr_right (hS z)) hc) hN (adj_mk (by omega)) (adj_mk (by omega))
    (adj_mk (by omega)) (adj_mk (by omega)) (adj_mk (by omega)) (adj_mk (by omega)) ?_
    hB hB' hok)
  rintro ⟨u, w⟩ hz
  have := ring_nodes hz
  simp only [Prod.mk.injEq] at this ⊢
  omega

/-- `ring_conn` when the removed endpoint is right of the kept tail. -/
theorem ringH {O N : Node → Prop} (x y : ℤ) {B1 B2 B3 B4 B5 : Prop} {h h' : Node}
    {t t' : Option Node}
    (hc : ConnectedShape {z | O z ∨ z ∈ (⟨h, t⟩ : Amp).occupied})
    (hS : ∀ z, z ∈ (⟨h, t⟩ : Amp).occupied ↔ z = (x - 1, y) ∨ z = (x, y))
    (hS' : ∀ z, z ∈ (⟨h', t'⟩ : Amp).occupied ↔ z = (x - 1, y) ∨ N z)
    (hN : ∀ z, N z → lattice.Adj (x - 1, y) z)
    (hB : (O (x, y - 1) → B1) ∧ (O (x + 1, y - 1) → B2) ∧ (O (x + 1, y) → B3) ∧ (O (x, y + 1) → B4) ∧
      (O (x - 1, y + 1) → B5))
    (hB' : (B1 → O (x, y - 1) ∨ N (x, y - 1)) ∧ (B2 → O (x + 1, y - 1) ∨ N (x + 1, y - 1)) ∧
      (B3 → O (x + 1, y) ∨ N (x + 1, y)) ∧ (B4 → O (x, y + 1) ∨ N (x, y + 1)) ∧
      (B5 → O (x - 1, y + 1) ∨ N (x - 1, y + 1))) (hok : Ok B1 B2 B3 B4 B5) :
    ConnectedShape {z | O z ∨ z ∈ (⟨h', t'⟩ : Amp).occupied} := by
  refine conn_congr (fun z => or_congr_right (hS' z).symm) (ring_conn
    (conn_congr (fun z => or_congr_right (hS z)) hc) hN (adj_mk (by omega)) (adj_mk (by omega))
    (adj_mk (by omega)) (adj_mk (by omega)) (adj_mk (by omega)) (adj_mk (by omega)) ?_
    hB hB' hok)
  rintro ⟨u, w⟩ hz
  have := ring_nodes hz
  simp only [Prod.mk.injEq] at this ⊢
  omega

/-- Every move keeps the shape connected. -/
theorem trans_conn {O U : Node → Prop} {a a' : Amp} {c : Command} (h : Trans O U a c a')
    (hc : ConnectedShape {z | O z ∨ z ∈ a.occupied}) :
    ConnectedShape {z | O z ∨ z ∈ a'.occupied} := by
  have grow : ∀ {k n : Node}, lattice.Adj k n →
      ConnectedShape {z | O z ∨ z ∈ (⟨k, none⟩ : Amp).occupied} →
      ConnectedShape {z | O z ∨ z ∈ (⟨n, some k⟩ : Amp).occupied} := by
    intro k n hkn hc
    refine conn_add (k := k) hc (Or.inr ((mem_none _ _).mpr rfl)) ?_ ?_
    · rintro z (hz | hz)
      · exact Or.inl hz
      · exact Or.inr ((mem_some _ _ _).mpr (Or.inr ((mem_none _ _).mp hz)))
    · rintro z (hz | hz)
      · exact Or.inl (Or.inl hz)
      · rcases (mem_some _ _ _).mp hz with rfl | rfl
        · exact Or.inr hkn
        · exact Or.inl (Or.inr ((mem_none _ _).mpr rfl))
  have single : ∀ k z : Node, z ∈ (⟨k, none⟩ : Amp).occupied ↔ z = k ∨ False := fun k z => by
    rw [mem_none, or_false]
  have swap : ∀ k n z : Node, z ∈ (⟨n, some k⟩ : Amp).occupied ↔ z = k ∨ z = n := fun k n z => by
    rw [mem_some, or_comm]
  have keep : ∀ k n z : Node, z ∈ (⟨k, some n⟩ : Amp).occupied ↔ z = k ∨ z = n := fun k n z =>
    mem_some _ _ _
  cases h with
  | c1r x y h1 h2 => exact grow (adj_mk (by omega)) hc
  | c1l x y h1 h2 => exact grow (adj_mk (by omega)) hc
  | c2 x y h1 h2 => exact grow (adj_mk (by omega)) hc
  | r1 x y h1 =>
    exact ringR x y hc (keep _ _) (single _) (fun _ h => h.elim) ⟨id, id, id, id, id⟩
      ⟨Or.inl, Or.inl, Or.inl, Or.inl, Or.inl⟩
      h1
  | r2 x y h1 h2 =>
    exact ringR (N := fun z => z = (x + 1, y)) x y hc (keep _ _) (swap _ _)
      (by rintro z rfl; exact adj_mk (by omega)) ⟨fun _ => trivial, id, id, id, id⟩
      ⟨fun _ => Or.inr rfl, Or.inl, Or.inl, Or.inl, Or.inl⟩ h2
  | r3 x y h1 h2 h3 =>
    exact ringR (N := fun z => z = (x - 1, y + 1)) x y hc (keep _ _) (keep _ _)
      (by rintro z rfl; exact adj_mk (by omega)) ⟨id, id, id, id, fun _ => trivial⟩
      ⟨Or.inl, Or.inl, Or.inl, Or.inl, fun _ => Or.inr rfl⟩ h3
  | l1 x y h1 =>
    exact ringL x y hc (keep _ _) (single _) (fun _ h => h.elim) ⟨id, id, id, id, id⟩
      ⟨Or.inl, Or.inl, Or.inl, Or.inl, Or.inl⟩
      h1
  | l2 x y h1 h2 =>
    exact ringL (N := fun z => z = (x - 1, y)) x y hc (keep _ _) (keep _ _)
      (by rintro z rfl; exact adj_mk (by omega)) ⟨id, id, id, id, fun _ => trivial⟩
      ⟨Or.inl, Or.inl, Or.inl, Or.inl, fun _ => Or.inr rfl⟩ h2
  | l3 x y h1 h2 h3 =>
    exact ringL (N := fun z => z = (x, y + 1)) x y hc (keep _ _) (keep _ _)
      (by rintro z rfl; exact adj_mk (by omega)) ⟨fun _ => trivial, id, id, id, id⟩
      ⟨fun _ => Or.inr rfl, Or.inl, Or.inl, Or.inl, Or.inl⟩ h3
  | h1 x y h1 =>
    exact ringT x y hc (keep _ _) (single _) (fun _ h => h.elim) ⟨id, id, id, id, id⟩
      ⟨Or.inl, Or.inl, Or.inl, Or.inl, Or.inl⟩
      h1
  | h2 x y h1 h2 h3 =>
    exact ringT (N := fun z => z = (x, y - 1)) x y hc (keep _ _) (swap _ _)
      (by rintro z rfl; exact adj_mk (by omega)) ⟨id, id, id, id, fun _ => trivial⟩
      ⟨Or.inl, Or.inl, Or.inl, Or.inl, fun _ => Or.inr rfl⟩ h3
  | h3 x y h1 h2 h3 =>
    exact ringH (N := fun z => z = (x, y - 1)) x y hc (swap _ _) (swap _ _)
      (by rintro z rfl; exact adj_mk (by omega)) ⟨fun _ => trivial, id, id, id, id⟩
      ⟨fun _ => Or.inr rfl, Or.inl, Or.inl, Or.inl, Or.inl⟩ h3
  | h4 x y h1 h2 h3 =>
    exact ringH (N := fun z => z = (x - 1, y - 1)) x y hc (swap _ _) (swap _ _)
      (by rintro z rfl; exact adj_mk (by omega)) ⟨id, id, id, id, id⟩
      ⟨Or.inl, Or.inl, Or.inl, Or.inl, Or.inl⟩ h3
  | h5 x y h1 h2 h3 h4 h5 h6 h7 =>
    exact ringH x y hc (swap _ _) (single _) (fun _ h => h.elim) ⟨id, id, id, id, id⟩
      ⟨Or.inl, Or.inl, Or.inl, Or.inl, Or.inl⟩
      ⟨fun h => absurd h h3, fun h => absurd h h4, fun h => absurd h h5⟩

/-! ## Bounds -/

/-- No particle goes below row `m` or beyond the diagonal `D`. -/
def Bd (m D : ℤ) (z : Node) : Prop := m ≤ z.2 ∧ z.1 + z.2 ≤ D

/-- A move in coordinates preserves the bounds `Bd m D` (row at least `m` and coordinate sum at most `D`). The move is `h`; every node with `O` holds `Bd m D` (`hO`); a node with `U` has its upper neighbour `(z.1, z.2 + 1)` with `O` (`hU`); and every node occupied by `a` holds `Bd m D` (`ha`). Then every node occupied by `a'` holds `Bd m D`. -/
theorem trans_bd {O U : Node → Prop} {a a' : Amp} {c : Command} {m D : ℤ}
    (h : Trans O U a c a') (hO : ∀ z, O z → Bd m D z) (hU : ∀ z : Node, U z → O (z.1, z.2 + 1))
    (ha : ∀ z ∈ a.occupied, Bd m D z) : ∀ z ∈ a'.occupied, Bd m D z := by
  cases h with
  | c1r x y h1 h2 =>
    have e1 := hO _ h1
    have e2 := ha _ ((mem_none _ _).mpr rfl)
    intro z hz
    rcases (mem_some _ _ _).mp hz with rfl | rfl <;> simp only [Bd] at * <;> omega
  | c1l x y h1 h2 =>
    have e1 := hO _ h1
    have e2 := ha _ ((mem_none _ _).mpr rfl)
    intro z hz
    rcases (mem_some _ _ _).mp hz with rfl | rfl <;> simp only [Bd] at * <;> omega
  | c2 x y h1 h2 =>
    have e1 := hO _ (hU _ h1)
    have e2 := ha _ ((mem_none _ _).mpr rfl)
    intro z hz
    rcases (mem_some _ _ _).mp hz with rfl | rfl <;> simp only [Bd] at * <;> omega
  | r1 x y h1 =>
    intro z hz
    exact ha z ((mem_some _ _ _).mpr (Or.inl ((mem_none _ _).mp hz)))
  | l1 x y h1 =>
    intro z hz
    exact ha z ((mem_some _ _ _).mpr (Or.inl ((mem_none _ _).mp hz)))
  | h1 x y h1 =>
    intro z hz
    exact ha z ((mem_some _ _ _).mpr (Or.inl ((mem_none _ _).mp hz)))
  | h5 x y h1 =>
    intro z hz
    exact ha z ((mem_some _ _ _).mpr (Or.inr ((mem_none _ _).mp hz)))
  | r2 x y h1 h2 =>
    have e1 := ha _ ((mem_some _ _ _).mpr (Or.inl rfl))
    have e2 := ha _ ((mem_some _ _ _).mpr (Or.inr rfl))
    intro z hz
    rcases (mem_some _ _ _).mp hz with rfl | rfl <;> simp only [Bd] at * <;> omega
  | l2 x y h1 h2 =>
    have e1 := ha _ ((mem_some _ _ _).mpr (Or.inl rfl))
    have e2 := ha _ ((mem_some _ _ _).mpr (Or.inr rfl))
    intro z hz
    rcases (mem_some _ _ _).mp hz with rfl | rfl <;> simp only [Bd] at * <;> omega
  | r3 x y h1 h2 h3 =>
    have e1 := ha _ ((mem_some _ _ _).mpr (Or.inl rfl))
    have e2 := ha _ ((mem_some _ _ _).mpr (Or.inr rfl))
    intro z hz
    rcases (mem_some _ _ _).mp hz with rfl | rfl <;> simp only [Bd] at * <;> omega
  | l3 x y h1 h2 h3 =>
    have e1 := ha _ ((mem_some _ _ _).mpr (Or.inl rfl))
    have e2 := ha _ ((mem_some _ _ _).mpr (Or.inr rfl))
    have e3 := hO _ (hU _ h2)
    intro z hz
    rcases (mem_some _ _ _).mp hz with rfl | rfl <;> simp only [Bd] at * <;> omega
  | h2 x y h1 h2 h3 =>
    have e1 := ha _ ((mem_some _ _ _).mpr (Or.inl rfl))
    have e2 := ha _ ((mem_some _ _ _).mpr (Or.inr rfl))
    have e3 : m ≤ y - 1 := h2.elim (fun h => (hO _ h).1) (fun h => (hO _ h).1)
    intro z hz
    rcases (mem_some _ _ _).mp hz with rfl | rfl <;> simp only [Bd] at * <;> omega
  | h3 x y h1 h2 h3 =>
    have e1 := ha _ ((mem_some _ _ _).mpr (Or.inl rfl))
    have e2 := ha _ ((mem_some _ _ _).mpr (Or.inr rfl))
    have e3 : m ≤ y - 1 := h2.elim (fun h => (hO _ h).1) (fun h => (hO _ h).1)
    intro z hz
    rcases (mem_some _ _ _).mp hz with rfl | rfl <;> simp only [Bd] at * <;> omega
  | h4 x y h1 h2 h3 =>
    have e1 := ha _ ((mem_some _ _ _).mpr (Or.inl rfl))
    have e2 := ha _ ((mem_some _ _ _).mpr (Or.inr rfl))
    have e3 : m ≤ y - 1 := h2.elim (fun h => (hO _ h).1) (fun h => (hO _ h).1)
    intro z hz
    rcases (mem_some _ _ _).mp hz with rfl | rfl <;> simp only [Bd] at * <;> omega

/-! ## The potential

Four sums over the particles, compared lexicographically: the heights of the heads; the number
of diagonally expanded particles; the distances of the lowest leftmost endpoints to the diagonal
boundary; and a charge `3 ^ height` that pays for the moves E4, C2 and `h5`. -/

/-- Height of the head above row `m`. -/
def f1 (m : ℤ) (a : Amp) : ℕ := (a.head.2 - m).toNat

/-- `1` for a diagonally expanded particle. -/
def f2 (a : Amp) : ℕ :=
  match a.tail with
  | none => 0
  | some t => if t.2 = a.head.2 then 0 else 1

/-- Distance to the diagonal `D` of the lowest, leftmost endpoint. -/
def f3 (D : ℤ) (a : Amp) : ℕ :=
  match a.tail with
  | none => (D - (a.head.1 + a.head.2)).toNat
  | some t => if t.2 = a.head.2 then (D - (t.1 + t.2)).toNat else (D - (a.head.1 + a.head.2)).toNat

/-- Node `z` is below both ends of one particle. -/
def Under {ι : Type*} (b : ι → Amp) (z : Node) : Prop :=
  ∃ j, (z.1 - 1, z.2 + 1) ∈ (b j).occupied ∧ (z.1, z.2 + 1) ∈ (b j).occupied

open Classical in
/-- The charge: `3 ^ height` for a horizontal particle, twice that for a contracted particle
below an expanded one, and `3 ^ height` for a diagonal particle whose tail is below one. -/
noncomputable def f4 {ι : Type*} (m : ℤ) (b : ι → Amp) (a : Amp) : ℕ :=
  match a.tail with
  | none => if Under b a.head then 2 * 3 ^ (a.head.2 - m).toNat else 0
  | some t => if t.2 = a.head.2 then 3 ^ (a.head.2 - m).toNat
      else if Under b t then 3 ^ (t.2 - m).toNat else 0

section Measure
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {b : ι → Amp} {i : ι}

/-- Updating `b` at `i` to `a'` replaces the summand `F (b i)` by `F a'` in the total sum: the sum over `Function.update b i a'` plus `F (b i)` equals the sum over `b` plus `F a'`. -/
theorem sum_upd (F : Amp → ℕ) (b : ι → Amp) (i : ι) (a' : Amp) :
    ∑ j, F (Function.update b i a' j) + F (b i) = ∑ j, F (b j) + F a' := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ) (fun j => F (b j)) (Finset.mem_univ i),
    Function.update_self]
  have : ∑ j ∈ Finset.univ.erase i, F (Function.update b i a' j) =
      ∑ j ∈ Finset.univ.erase i, F (b j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this]; omega

omit [DecidableEq ι] [Fintype ι] in
/-- The charge `f4` is monotone in the `Under` relation: if `Under b'` implies `Under b` at every node (`h`), then for every particle `a`, `f4 m b' a ≤ f4 m b a`. -/
theorem f4_mono {m : ℤ} {b b' : ι → Amp} (h : ∀ z, Under b' z → Under b z) (a : Amp) :
    f4 m b' a ≤ f4 m b a := by
  classical
  unfold f4
  cases a.tail with
  | none =>
    simp only
    by_cases h1 : Under b' a.head
    · rw [ite_eq_left h1, ite_eq_left (h _ h1)]
    · rw [ite_eq_right h1]; exact Nat.zero_le _
  | some t =>
    simp only
    by_cases ht : t.2 = a.head.2
    · rw [ite_eq_left ht, ite_eq_left ht]
    · rw [ite_eq_right ht, ite_eq_right ht]
      by_cases h1 : Under b' t
      · rw [ite_eq_left h1, ite_eq_left (h _ h1)]
      · rw [ite_eq_right h1]; exact Nat.zero_le _

omit [Fintype ι] in
/-- If `z` is below both ends of some particle in the configuration obtained by updating `b` at `i` to `a'` (`h`), then either `z` is below both ends of some particle already in `b`, or both upper neighbours `(z.1 - 1, z.2 + 1)` and `(z.1, z.2 + 1)` lie in `a'.occupied`. -/
theorem under_upd {a' : Amp} {z : Node} (h : Under (Function.update b i a') z) :
    Under b z ∨ ((z.1 - 1, z.2 + 1) ∈ a'.occupied ∧ (z.1, z.2 + 1) ∈ a'.occupied) := by
  obtain ⟨j, h1, h2⟩ := h
  by_cases hj : j = i
  · subst hj; rw [Function.update_self] at h1 h2; exact Or.inr ⟨h1, h2⟩
  · rw [Function.update_of_ne hj] at h1 h2; exact Or.inl ⟨j, h1, h2⟩

omit [Fintype ι] in
/-- The sharper form of `under_upd`: if `z` is below both ends of some particle in the configuration obtained by updating `b` at `i` to `a'` (`h`), then either `U b i z` — both upper neighbours of `z` lie in the occupied set of some particle `j ≠ i` in `b` — or both upper neighbours lie in `a'.occupied`. -/
theorem under_upd' {a' : Amp} {z : Node} (h : Under (Function.update b i a') z) :
    U b i z ∨ ((z.1 - 1, z.2 + 1) ∈ a'.occupied ∧ (z.1, z.2 + 1) ∈ a'.occupied) := by
  obtain ⟨j, h1, h2⟩ := h
  by_cases hj : j = i
  · subst hj; rw [Function.update_self] at h1 h2; exact Or.inr ⟨h1, h2⟩
  · rw [Function.update_of_ne hj] at h1 h2; exact Or.inl ⟨j, hj, h1, h2⟩

omit [DecidableEq ι] [Fintype ι] in
/-- `U b i z` says that both upper neighbours of `z` lie in the occupied set of some particle other than `i`; dropping the requirement that the particle differs from `i` gives `Under b z`. -/
theorem under_of_U {z : Node} (h : U b i z) : Under b z := by
  obtain ⟨j, -, h1, h2⟩ := h; exact ⟨j, h1, h2⟩

/-- The charge decreases when the moved particle is not horizontal afterwards. -/
theorem f4_lt {m : ℤ} {a' : Amp}
    (hna : ∀ z : Node, ¬ ((z.1 - 1, z.2 + 1) ∈ a'.occupied ∧ (z.1, z.2 + 1) ∈ a'.occupied))
    (hlt : f4 m (Function.update b i a') a' < f4 m b (b i)) :
    ∑ j, f4 m (Function.update b i a') (Function.update b i a' j) < ∑ j, f4 m b (b j) := by
  have hm : ∀ z, Under (Function.update b i a') z → Under b z := fun z hz =>
    (under_upd hz).resolve_right (hna z)
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact hlt.le
    · rw [Function.update_of_ne hj]; exact f4_mono hm _
  · rw [Function.update_self]; exact hlt

/-- The charge decreases when a contracted particle below an expanded one expands to the right:
the new horizontal particle covers at most one particle, one row lower. -/
theorem f4_c2 {m : ℤ} (hex : Exclusive b) {x y : ℤ} (hb : b i = ⟨(x, y), none⟩)
    (hU : U b i (x, y)) (hm : ∀ j, ∀ z ∈ (b j).occupied, m ≤ z.2) :
    ∑ j, f4 m (Function.update b i ⟨(x + 1, y), some (x, y)⟩)
      (Function.update b i ⟨(x + 1, y), some (x, y)⟩ j) < ∑ j, f4 m b (b j) := by
  classical
  set a' : Amp := ⟨(x + 1, y), some (x, y)⟩ with ha'
  set b' := Function.update b i a' with hb'
  have hz : ∀ z : Node, Under b' z → Under b z ∨ z = (x + 1, y - 1) := by
    rintro ⟨u, w⟩ hz
    rcases under_upd hz with h | ⟨h1, h2⟩
    · exact Or.inl h
    · right
      rw [ha', mem_some] at h1 h2
      simp only [Prod.mk.injEq] at h1 h2 ⊢
      omega
  have h0 : f4 m b (b i) = 2 * 3 ^ (y - m).toNat := by
    rw [hb]; simp only [f4]; rw [ite_eq_left (under_of_U hU)]
  have h1 : f4 m b' a' = 3 ^ (y - m).toNat := by
    simp only [f4, ha', ite_true]
  -- the other particles
  have hle : ∀ a : Amp, (x + 1, y - 1) ∉ a.occupied → f4 m b' a ≤ f4 m b a := by
    intro a hn
    unfold f4
    rcases a with ⟨h, _ | t⟩
    · have hne : h ≠ (x + 1, y - 1) := fun hh => hn ((mem_none _ _).mpr hh.symm)
      simp only
      by_cases h1 : Under b' h
      · rw [ite_eq_left h1, ite_eq_left ((hz _ h1).resolve_right hne)]
      · rw [ite_eq_right h1]; exact Nat.zero_le _
    · have hne : t ≠ (x + 1, y - 1) := fun hh => hn ((mem_some _ _ _).mpr (Or.inr hh.symm))
      simp only
      by_cases ht : t.2 = h.2
      · rw [ite_eq_left ht, ite_eq_left ht]
      · rw [ite_eq_right ht, ite_eq_right ht]
        by_cases h1 : Under b' t
        · rw [ite_eq_left h1, ite_eq_left ((hz _ h1).resolve_right hne)]
        · rw [ite_eq_right h1]; exact Nat.zero_le _
  have hle' : ∀ a : Amp, (x + 1, y - 1) ∈ a.occupied →
      f4 m b' a ≤ f4 m b a + 2 * 3 ^ (y - 1 - m).toNat := by
    intro a hin
    unfold f4
    rcases a with ⟨h, _ | t⟩
    · have he : (x + 1, y - 1) = h := (mem_none _ _).mp hin
      subst he
      simp only
      split_ifs <;> omega
    · simp only
      by_cases ht : t.2 = h.2
      · rw [ite_eq_left ht, ite_eq_left ht]; omega
      · rw [ite_eq_right ht, ite_eq_right ht]
        by_cases h1 : Under b' t
        · rw [ite_eq_left h1]
          rcases hz _ h1 with h2 | h2
          · rw [ite_eq_left h2]; omega
          · rw [h2]; simp only; omega
        · rw [ite_eq_right h1]; exact Nat.zero_le _
  have hupd : ∀ j, j ≠ i → b' j = b j := fun j hj => Function.update_of_ne hj _ _
  have hself : b' i = a' := Function.update_self _ _ _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ) (fun j => f4 m b (b j)) (Finset.mem_univ i),
    hself, h1, h0]
  have hpos : 0 < 3 ^ (y - m).toNat := Nat.pow_pos (by omega)
  by_cases hj : ∃ j, j ≠ i ∧ (x + 1, y - 1) ∈ (b j).occupied
  · obtain ⟨j0, hj0, hin⟩ := hj
    have hmy := hm j0 _ hin
    simp only at hmy
    have hpow : 3 ^ (y - m).toNat = 3 * 3 ^ (y - 1 - m).toNat := by
      rw [show (y - m).toNat = (y - 1 - m).toNat + 1 by omega, pow_succ, mul_comm]
    have hmem : j0 ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ _⟩
    have hsum : ∑ j ∈ (Finset.univ.erase i).erase j0, f4 m b' (b' j) ≤
        ∑ j ∈ (Finset.univ.erase i).erase j0, f4 m b (b j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjj := Finset.ne_of_mem_erase hj
      have hji := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      rw [hupd j hji]
      exact hle _ fun h => Finset.disjoint_left.mp (hex j j0 hjj) h hin
    have hone := hle' _ hin
    rw [← Finset.add_sum_erase _ _ hmem,
      ← Finset.add_sum_erase (Finset.univ.erase i) (fun j => f4 m b (b j)) hmem, hupd j0 hj0]
    have : 0 < 3 ^ (y - 1 - m).toNat := Nat.pow_pos (by omega)
    omega
  · have hsum : ∑ j ∈ Finset.univ.erase i, f4 m b' (b' j) ≤
        ∑ j ∈ Finset.univ.erase i, f4 m b (b j) := by
      refine Finset.sum_le_sum fun j hj' => ?_
      have hji := Finset.ne_of_mem_erase hj'
      rw [hupd j hji]
      exact hle _ fun h => hj ⟨j, hji, h⟩
    omega

/-- The potential. -/
noncomputable def pot (m D : ℤ) (b : ι → Amp) : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (∑ j, f1 m (b j), toLex (∑ j, f2 (b j), toLex (∑ j, f3 D (b j), ∑ j, f4 m b (b j))))

omit [DecidableEq ι] in
/-- The lexicographic potential `pot m D` decreases when the four component sums decrease lexicographically: the hypothesis `h` says that the `f1`-sum over `b'` is smaller than over `b`, or the `f1`-sums are equal and the `f2`-sum is smaller, or the `f1`- and `f2`-sums are equal and the `f3`-sum is smaller, or the first three sums are equal and the `f4`-sum is smaller. Then `pot m D b' < pot m D b`. -/
theorem pot_lt {m D : ℤ} {b b' : ι → Amp}
    (h : ∑ j, f1 m (b' j) < ∑ j, f1 m (b j) ∨ (∑ j, f1 m (b' j) = ∑ j, f1 m (b j) ∧
      (∑ j, f2 (b' j) < ∑ j, f2 (b j) ∨ (∑ j, f2 (b' j) = ∑ j, f2 (b j) ∧
        (∑ j, f3 D (b' j) < ∑ j, f3 D (b j) ∨ (∑ j, f3 D (b' j) = ∑ j, f3 D (b j) ∧
          ∑ j, f4 m b' (b' j) < ∑ j, f4 m b (b j))))))) : pot m D b' < pot m D b := by
  unfold pot
  simp only [Prod.Lex.toLex_lt_toLex]
  exact h

/-- Every move decreases the potential. -/
theorem trans_pot {m D : ℤ} {a a' : Amp} {c : Command} (hex : Exclusive b) (hb : b i = a)
    (h : Trans (O b i) (U b i) a c a') (hbd : ∀ j, ∀ z ∈ (b j).occupied, Bd m D z)
    (hbd' : ∀ z ∈ a'.occupied, Bd m D z) :
    pot m D (Function.update b i a') < pot m D b := by
  have s1 := sum_upd (f1 m) b i a'
  have s2 := sum_upd f2 b i a'
  have s3 := sum_upd (f3 D) b i a'
  rw [hb] at s1 s2 s3
  have hba : ∀ z ∈ a.occupied, Bd m D z := by rw [← hb]; exact hbd i
  have low : f1 m a' < f1 m a → pot m D (Function.update b i a') < pot m D b := fun h =>
    pot_lt (Or.inl (by omega))
  have mid : f1 m a' = f1 m a → f2 a' < f2 a →
      pot m D (Function.update b i a') < pot m D b := fun h h' =>
    pot_lt (Or.inr ⟨by omega, Or.inl (by omega)⟩)
  have hor : f1 m a' = f1 m a → f2 a' = f2 a → f3 D a' < f3 D a →
      pot m D (Function.update b i a') < pot m D b := fun h h' h'' =>
    pot_lt (Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩)
  have las : f1 m a' = f1 m a → f2 a' = f2 a → f3 D a' = f3 D a →
      ∑ j, f4 m (Function.update b i a') (Function.update b i a' j) < ∑ j, f4 m b (b j) →
      pot m D (Function.update b i a') < pot m D b := fun h h' h'' h''' =>
    pot_lt (Or.inr ⟨by omega, Or.inr ⟨by omega, Or.inr ⟨by omega, h'''⟩⟩⟩)
  have hy : ∀ y : ℤ, ¬ y + 1 = y := fun y => by omega
  cases h with
  | c1r x y h1 h2 =>
    have e := (hbd' _ (Amp.mem_occupied_head _)).1
    exact low (by simp only [f1] at e ⊢; omega)
  | c1l x y h1 h2 =>
    have e := (hbd' _ (Amp.mem_occupied_head _)).1
    exact low (by simp only [f1] at e ⊢; omega)
  | c2 x y h1 h2 =>
    exact las rfl (by simp only [f2, ite_true]) (by simp only [f3, ite_true])
      (f4_c2 hex hb h1 fun j z hz => (hbd j z hz).1)
  | r1 x y h1 => exact mid rfl (by simp only [f2, hy, ite_false]; omega)
  | r2 x y h1 h2 => exact mid rfl (by simp only [f2, hy, ite_false, ite_true]; omega)
  | r3 x y h1 h2 h3 =>
    refine las rfl (by simp only [f2, hy, ite_false]) (by simp only [f3, hy, ite_false])
      (f4_lt ?_ ?_)
    · rintro ⟨u, w⟩ ⟨h4, h5⟩
      rw [mem_some] at h4 h5
      simp only [Prod.mk.injEq] at h4 h5
      omega
    · have hn : ¬ Under (Function.update b i ⟨(x, y), some (x - 1, y + 1)⟩) (x - 1, y + 1) := by
        intro hu
        rcases under_upd' hu with ⟨j, hj, h4, h5⟩ | ⟨h4, h5⟩
        · obtain ⟨j', hj', h6, h7⟩ := h2
          have hjj : j = j' := by
            by_contra hne
            exact Finset.disjoint_left.mp (hex j j' hne) h5 h6
          subst hjj
          rcases hbj : b j with ⟨h, _ | t⟩
          · rw [hbj, mem_none] at h4 h5
            have := h4.trans h5.symm
            simp only [Prod.mk.injEq] at this
            omega
          · rw [hbj, mem_some] at h4 h5 h7
            obtain ⟨p, q⟩ := h
            obtain ⟨p', q'⟩ := t
            simp only [Prod.mk.injEq] at h4 h5 h7
            omega
        · rw [mem_some] at h4 h5
          simp only [Prod.mk.injEq] at h4 h5
          omega
      rw [hb]
      simp only [f4, hy, ite_false]
      rw [ite_eq_right hn, ite_eq_left (under_of_U h2)]
      exact Nat.pow_pos (by omega)
  | l1 x y h1 => exact mid rfl (by simp only [f2, hy, ite_false]; omega)
  | l2 x y h1 h2 => exact mid rfl (by simp only [f2, hy, ite_false, ite_true]; omega)
  | l3 x y h1 h2 h3 =>
    refine las rfl (by simp only [f2, hy, ite_false]) (by simp only [f3, hy, ite_false])
      (f4_lt ?_ ?_)
    · rintro ⟨u, w⟩ ⟨h4, h5⟩
      rw [mem_some] at h4 h5
      simp only [Prod.mk.injEq] at h4 h5
      omega
    · have hn : ¬ Under (Function.update b i ⟨(x, y), some (x, y + 1)⟩) (x, y + 1) := by
        intro hu
        rcases under_upd' hu with ⟨j, hj, h4, h5⟩ | ⟨h4, h5⟩
        · obtain ⟨j', hj', h6, h7⟩ := h2
          have hjj : j = j' := by
            by_contra hne
            exact Finset.disjoint_left.mp (hex j j' hne) h4 h7
          subst hjj
          rcases hbj : b j with ⟨h, _ | t⟩
          · rw [hbj, mem_none] at h4 h5
            have := h4.trans h5.symm
            simp only [Prod.mk.injEq] at this
            omega
          · rw [hbj, mem_some] at h4 h5 h6
            obtain ⟨p, q⟩ := h
            obtain ⟨p', q'⟩ := t
            simp only [Prod.mk.injEq] at h4 h5 h6
            omega
        · rw [mem_some] at h4 h5
          simp only [Prod.mk.injEq] at h4 h5
          omega
      rw [hb]
      simp only [f4, hy, ite_false]
      rw [ite_eq_right hn, ite_eq_left (under_of_U h2)]
      exact Nat.pow_pos (by omega)
  | h1 x y h1 =>
    have e := (hba _ (Amp.mem_occupied_head _)).2
    refine hor rfl (by simp only [f2, ite_true]) ?_
    simp only [f3, ite_true] at e ⊢
    omega
  | h2 x y h1 h2 h3 =>
    have e := (hbd' _ (Amp.mem_occupied_head _)).1
    exact low (by simp only [f1] at e ⊢; omega)
  | h3 x y h1 h2 h3 =>
    have e := (hbd' _ (Amp.mem_occupied_head _)).1
    exact low (by simp only [f1] at e ⊢; omega)
  | h4 x y h1 h2 h3 =>
    have e := (hbd' _ (Amp.mem_occupied_head _)).1
    exact low (by simp only [f1] at e ⊢; omega)
  | h5 x y h1 h2 h3 h4 h5 h6 h7 =>
    refine las rfl (by simp only [f2, ite_true]) (by simp only [f3, ite_true]) (f4_lt ?_ ?_)
    · rintro ⟨u, w⟩ ⟨h4, h5⟩
      rw [mem_none] at h4 h5
      simp only [Prod.mk.injEq] at h4 h5
      omega
    · have hn : ¬ Under (Function.update b i ⟨(x - 1, y), none⟩) (x - 1, y) := by
        intro hu
        rcases under_upd' hu with h | ⟨h4, h5⟩
        · exact h7 h
        · rw [mem_none] at h4
          simp only [Prod.mk.injEq] at h4
          omega
      rw [hb]
      simp only [f4, ite_true]
      rw [ite_eq_right hn]
      exact Nat.pow_pos (by omega)

end Measure

/-! ## Final configurations -/

section Final
variable {ι : Type*} {b : ι → Amp}

/-- The final shapes: contracted with zero or two lower neighbours, or horizontal with no lower
neighbour (Proposition 1, p. 11). -/
def Good (O : Node → Prop) (a : Amp) : Prop :=
  (∃ x y : ℤ, a = ⟨(x, y), none⟩ ∧ (O (x, y - 1) ↔ O (x + 1, y - 1))) ∨
    ∃ x y : ℤ, a = ⟨(x, y), some (x - 1, y)⟩ ∧ ¬ O (x - 1, y - 1) ∧ ¬ O (x, y - 1) ∧
      ¬ O (x + 1, y - 1)

/-- The upper row of a normalized particle. -/
def topRow (a : Amp) : ℤ :=
  match a.tail with
  | none => a.head.2
  | some t => t.2

/-- A node `z` lies in `occupiedNodes b` exactly when it is occupied by a particle other than `i` (`O b i z`) or by particle `i` itself (`z ∈ (b i).occupied`). -/
theorem mem_occ (i : ι) (z : Node) : z ∈ occupiedNodes b ↔ O b i z ∨ z ∈ (b i).occupied := by
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : j = i
    · subst h; exact Or.inr hj
    · exact Or.inl ⟨j, h, hj⟩
  · rintro (⟨j, -, hj⟩ | h)
    · exact ⟨j, hj⟩
    · exact ⟨i, h⟩

/-- A node of a particle of final shape has zero or two occupied lower neighbours. -/
theorem good_row {i : ι} (hg : Good (O b i) (b i)) {x y : ℤ} (hz : (x, y) ∈ (b i).occupied) :
    ((x, y - 1) ∈ occupiedNodes b ↔ (x + 1, y - 1) ∈ occupiedNodes b) := by
  rw [mem_occ i, mem_occ i]
  rcases hg with ⟨u, w, hb, h⟩ | ⟨u, w, hb, h1, h2, h3⟩
  · rw [hb] at hz ⊢
    simp only [mem_none, Prod.mk.injEq] at hz ⊢
    obtain ⟨rfl, rfl⟩ := hz
    have e1 : ¬ (x = x ∧ y - 1 = y) := by omega
    have e2 : ¬ (x + 1 = x ∧ y - 1 = y) := by omega
    rw [or_iff_left e1, or_iff_left e2]
    exact h
  · rw [hb] at hz ⊢
    simp only [mem_some, Prod.mk.injEq] at hz ⊢
    rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine iff_of_false (fun h => ?_) (fun h => ?_)
      · rcases h with h | h
        · exact h2 h
        · omega
      · rcases h with h | h
        · exact h3 h
        · omega
    · refine iff_of_false (fun h => ?_) (fun h => ?_)
      · rcases h with h | h
        · exact h1 h
        · omega
      · rcases h with h | h
        · rw [sub_add_cancel] at h; exact h2 h
        · omega

/-- Every occupied node of a well-formed, normalized particle lies at or below its top row: if `a` is well-formed (`hw`) and normalization fixes it (`hn`), and `z ∈ a.occupied` (`hz`), then `z.2 ≤ topRow a`, the head row when contracted and the tail row when expanded. -/
theorem top_ge {a : Amp} (hw : a.WellFormed) (hn : HolesRuntime.normalize a = a) {z : Node}
    (hz : z ∈ a.occupied) : z.2 ≤ topRow a := by
  obtain ⟨x, y, rfl | rfl | rfl | rfl⟩ := shape hw hn <;>
    first
      | rw [mem_none] at hz; subst hz; exact le_rfl
      | rcases (mem_some _ _ _).mp hz with rfl | rfl <;> simp only [topRow] <;> omega

/-- **Proposition 1.** When no particle is enabled every particle has a final shape. Induction
on the rows from the top. -/
theorem final_good [Fintype ι] (hv : Valid b) (hf : ∀ i, ¬ Enabled alg b i) :
    ∀ i, Good (O b i) (b i) := by
  classical
  obtain ⟨hw, hex, hn⟩ := hv
  by_contra hcon
  push Not at hcon
  obtain ⟨i0, hi0⟩ := hcon
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun i => ¬ Good (O b i) (b i)) (fun i => topRow (b i))
    ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩
  have hbad := (Finset.mem_filter.mp hi).2
  have habove : ∀ x y : ℤ, topRow (b i) < y → (x, y) ∈ occupiedNodes b →
      ((x, y - 1) ∈ occupiedNodes b ↔ (x + 1, y - 1) ∈ occupiedNodes b) := by
    rintro x y hy ⟨j, hj⟩
    have hgj : Good (O b j) (b j) := by
      by_contra hc
      have h1 := hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
      have h2 := top_ge (hw j) (hn j) hj
      simp only at h1 h2
      omega
    exact good_row hgj hj
  have no : ∀ j, ∀ {a a' : Amp} {c : Command}, b j = a → ¬ Trans (O b j) (U b j) a c a' :=
    fun j _ _ _ h => no_trans hex (hf j) h
  have toS : ∀ z, O b i z → z ∈ occupiedNodes b := fun z h => (mem_occ i z).mpr (Or.inl h)
  obtain ⟨x, y, hb | hb | hb | hb⟩ := shape (hw i) (hn i)
  · -- contracted
    apply hbad
    refine Or.inl ⟨x, y, hb, ⟨fun h => ?_, fun h => ?_⟩⟩
    · by_contra h'; exact no i hb (.c1r x y h h')
    · by_contra h'; exact no i hb (.c1l x y h h')
  · -- diagonal, tail above right
    have ht : topRow (b i) = y + 1 := by rw [hb]; rfl
    have t2 : O b i (x - 1, y + 2) → O b i (x - 1, y + 1) := by
      intro h
      have := habove (x - 1) (y + 2) (by omega) (toS _ h)
      rw [show y + 2 - 1 = y + 1 by omega, sub_add_cancel] at this
      have h' := this.mpr ⟨i, by rw [hb, mem_some]; exact Or.inr rfl⟩
      refine ((mem_occ i _).mp h').resolve_right fun hh => ?_
      rw [hb, mem_some] at hh; simp only [Prod.mk.injEq] at hh; omega
    have t1 : O b i (x, y + 2) → O b i (x + 1, y + 1) := by
      intro h
      have := habove x (y + 2) (by omega) (toS _ h)
      rw [show y + 2 - 1 = y + 1 by omega] at this
      have h' := this.mp ⟨i, by rw [hb, mem_some]; exact Or.inr rfl⟩
      refine ((mem_occ i _).mp h').resolve_right fun hh => ?_
      rw [hb, mem_some] at hh; simp only [Prod.mk.injEq] at hh; omega
    by_cases h5 : O b i (x + 1, y)
    · exact no i hb (.r1 x y ⟨fun _ => Or.inl h5, fun h => Or.inl ⟨t1 h, h5⟩,
        fun h => Or.inl (t2 h)⟩)
    · exact no i hb (.r2 x y h5 ⟨fun _ => Or.inl trivial, fun h => Or.inl ⟨t1 h, trivial⟩,
        fun h => Or.inl (t2 h)⟩)
  · -- diagonal, tail above left
    have ht : topRow (b i) = y + 1 := by rw [hb]; rfl
    have t2 : O b i (x - 2, y + 2) → O b i (x - 2, y + 1) := by
      intro h
      have := habove (x - 2) (y + 2) (by omega) (toS _ h)
      rw [show y + 2 - 1 = y + 1 by omega, show x - 2 + 1 = x - 1 by omega] at this
      have h' := this.mpr ⟨i, by rw [hb, mem_some]; exact Or.inr rfl⟩
      refine ((mem_occ i _).mp h').resolve_right fun hh => ?_
      rw [hb, mem_some] at hh; simp only [Prod.mk.injEq] at hh; omega
    have t1 : O b i (x - 1, y + 2) → O b i (x, y + 1) := by
      intro h
      have := habove (x - 1) (y + 2) (by omega) (toS _ h)
      rw [show y + 2 - 1 = y + 1 by omega, sub_add_cancel] at this
      have h' := this.mp ⟨i, by rw [hb, mem_some]; exact Or.inr rfl⟩
      refine ((mem_occ i _).mp h').resolve_right fun hh => ?_
      rw [hb, mem_some] at hh; simp only [Prod.mk.injEq] at hh; omega
    by_cases h4 : O b i (x - 1, y)
    · exact no i hb (.l1 x y ⟨fun h => Or.inl (t1 h), fun h => Or.inr ⟨t2 h, h4⟩,
        fun _ => Or.inl h4⟩)
    · exact no i hb (.l2 x y h4 ⟨fun h => Or.inl (t1 h), fun h => Or.inr ⟨t2 h, trivial⟩,
        fun _ => Or.inl trivial⟩)
  · -- horizontal
    have ht : topRow (b i) = y := by rw [hb]; rfl
    have t2 : O b i (x - 2, y + 1) → O b i (x - 2, y) := by
      intro h
      have := habove (x - 2) (y + 1) (by omega) (toS _ h)
      rw [add_sub_cancel_right, show x - 2 + 1 = x - 1 by omega] at this
      have h' := this.mpr ⟨i, by rw [hb, mem_some]; exact Or.inr rfl⟩
      refine ((mem_occ i _).mp h').resolve_right fun hh => ?_
      rw [hb, mem_some] at hh; simp only [Prod.mk.injEq] at hh; omega
    have h1 : O b i (x, y + 1) → O b i (x + 1, y) := by
      intro h
      have := habove x (y + 1) (by omega) (toS _ h)
      rw [add_sub_cancel_right] at this
      have h' := this.mp ⟨i, by rw [hb, mem_some]; exact Or.inl rfl⟩
      refine ((mem_occ i _).mp h').resolve_right fun hh => ?_
      rw [hb, mem_some] at hh; simp only [Prod.mk.injEq] at hh; omega
    by_cases hB : O b i (x, y - 1)
    · by_cases hA : O b i (x - 1, y - 1)
      · exact no i hb (.h1 x y ⟨fun h => Or.inr ⟨t2 h, hA, hB⟩, fun _ => Or.inr ⟨hA, hB⟩,
          fun _ => Or.inl hB⟩)
      · by_cases hC : O b i (x + 1, y - 1)
        · exact no i hb (.h4 x y hA (Or.inl hB) ⟨fun _ => Or.inl hB, fun _ => Or.inl ⟨hC, hB⟩,
            fun h => Or.inr ⟨h1 h, hC, hB⟩⟩)
        · -- the particle below is the only support: it can move
          obtain ⟨j, hji, hj⟩ := hB
          have hU : U b j (x, y - 1) := by
            refine ⟨i, Ne.symm hji, ?_, ?_⟩ <;> rw [hb, mem_some, sub_add_cancel]
            · exact Or.inr rfl
            · exact Or.inl rfl
          have mine : ∀ z, z ∈ (b j).occupied → z = (x, y) ∨ z = (x - 1, y) → False :=
            fun z hz h => Finset.disjoint_left.mp (hex j i hji) hz
              (by rw [hb, mem_some]; exact h)
          have others : ∀ z, O b j z → z ≠ (x, y) → z ≠ (x - 1, y) → O b i z := by
            intro z hz h h'
            refine ((mem_occ i z).mp ((mem_occ j z).mpr (Or.inl hz))).resolve_right fun hh => ?_
            rw [hb, mem_some] at hh
            exact hh.elim h h'
          have hOx : O b j (x, y) := ⟨i, Ne.symm hji, by rw [hb, mem_some]; exact Or.inl rfl⟩
          have hOx' : O b j (x - 1, y) :=
            ⟨i, Ne.symm hji, by rw [hb, mem_some]; exact Or.inr rfl⟩
          have nA : ¬ O b j (x - 1, y - 1) := fun h => hA (others _ h
            (by simp only [ne_eq, Prod.mk.injEq]; omega) (by simp only [ne_eq, Prod.mk.injEq]; omega))
          have nC : ¬ O b j (x + 1, y - 1) := fun h => hC (others _ h
            (by simp only [ne_eq, Prod.mk.injEq]; omega) (by simp only [ne_eq, Prod.mk.injEq]; omega))
          obtain ⟨u, w, hq | hq | hq | hq⟩ := shape (hw j) (hn j)
          · rw [hq, mem_none, Prod.mk.injEq] at hj
            obtain ⟨rfl, rfl⟩ := hj
            exact no j hq (.c2 x (y - 1) hU nC)
          · rw [hq, mem_some, Prod.mk.injEq, Prod.mk.injEq] at hj
            rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, hj⟩
            · exact mine (x, y) (by rw [hq, mem_some, sub_add_cancel]; exact Or.inr rfl)
                (Or.inl rfl)
            · obtain rfl : w = y - 2 := by omega
              refine no j hq (.r3 x (y - 2) ?_ ?_ ⟨?_, ?_, ?_⟩)
              · rw [show y - 2 + 1 = y - 1 by omega]; exact nA
              · rw [show y - 2 + 1 = y - 1 by omega]; exact hU
              · rw [show y - 2 + 1 = y - 1 by omega]; exact fun h => absurd h nC
              · rw [sub_add_cancel]; exact fun _ => Or.inr ⟨hOx', trivial⟩
              · exact fun _ => Or.inl trivial
          · rw [hq, mem_some, Prod.mk.injEq, Prod.mk.injEq] at hj
            rcases hj with ⟨rfl, rfl⟩ | ⟨hj', hj⟩
            · exact mine (x - 1, y) (by rw [hq, mem_some, sub_add_cancel]; exact Or.inr rfl)
                (Or.inr rfl)
            · obtain rfl : w = y - 2 := by omega
              obtain rfl : u = x + 1 := by omega
              refine no j hq (.l3 (x + 1) (y - 2) ?_ ?_ ⟨?_, ?_, ?_⟩)
              · rw [show y - 2 + 1 = y - 1 by omega]; exact nC
              · rw [show y - 2 + 1 = y - 1 by omega, add_sub_cancel_right]; exact hU
              · exact fun _ => Or.inl trivial
              · rw [sub_add_cancel, add_sub_cancel_right]; exact fun _ => Or.inl ⟨hOx, trivial⟩
              · rw [show y - 2 + 1 = y - 1 by omega, show x + 1 - 2 = x - 1 by omega]
                exact fun h => absurd h nA
          · rw [hq, mem_some, Prod.mk.injEq, Prod.mk.injEq] at hj
            rcases hj with ⟨rfl, rfl⟩ | ⟨hj', rfl⟩
            · exact hA ⟨j, hji, by rw [hq, mem_some]; exact Or.inr rfl⟩
            · obtain rfl : u = x + 1 := by omega
              exact hC ⟨j, hji, by rw [hq, mem_some]; exact Or.inl rfl⟩
    · by_cases hA : O b i (x - 1, y - 1)
      · exact no i hb (.h2 x y hB (Or.inl hA) ⟨fun h => Or.inr ⟨t2 h, hA, trivial⟩,
          fun _ => Or.inr ⟨hA, trivial⟩, fun _ => Or.inl trivial⟩)
      · by_cases hC : O b i (x + 1, y - 1)
        · exact no i hb (.h3 x y hB (Or.inr hC) ⟨fun _ => Or.inl trivial,
            fun _ => Or.inl ⟨hC, trivial⟩, fun h => Or.inr ⟨h1 h, hC, trivial⟩⟩)
        · exact hbad (Or.inr ⟨x, y, hb, hA, hB, hC⟩)

/-! ## The descent to the leader node -/

open Classical in
/-- From an occupied node go to the lower right neighbour if it is occupied, otherwise to the
right neighbour if it is occupied, otherwise stay. -/
noncomputable def desc (S : Set Node) (z : Node) : Node :=
  if (z.1 + 1, z.2 - 1) ∈ S then (z.1 + 1, z.2 - 1)
  else if (z.1 + 1, z.2) ∈ S then (z.1 + 1, z.2) else z

/-- The descent from `z` ends in `L`. -/
def Ends (S : Set Node) (L z : Node) : Prop := ∃ n, (desc S)^[n] z = L

/-- One descent step does not change whether the descent ends in `L`: when `L` is a fixed point of `desc S` (`hL`), the descent from `z` reaches `L` (`Ends S L z`) exactly when the descent from `desc S z` does. -/
theorem ends_desc {S : Set Node} {L : Node} (hL : desc S L = L) (z : Node) :
    Ends S L z ↔ Ends S L (desc S z) := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => refine ⟨0, ?_⟩; rw [Function.iterate_zero, id] at hn ⊢; rw [hn, hL]
    | succ n => exact ⟨n, by rwa [Function.iterate_succ_apply] at hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, by rwa [Function.iterate_succ_apply]⟩

/-- In a connected shape `S` with a lower bound `m` on rows and the row-pairing condition `hrow` — for `(x, y) ∈ S`, the lower neighbour `(x, y - 1)` lies in `S` exactly when `(x + 1, y - 1)` does — the descent ends in `L` from every node of `S`, provided `L ∈ S` (`hLS`) and `L` is a fixed point of `desc S` (`hL`). -/
theorem ends_all {S : Set Node} {L : Node} {m : ℤ} (hS : ConnectedShape S) (hLS : L ∈ S)
    (hL : desc S L = L) (hm : ∀ z ∈ S, m ≤ z.2)
    (hrow : ∀ x y : ℤ, (x, y) ∈ S → ((x, y - 1) ∈ S ↔ (x + 1, y - 1) ∈ S)) :
    ∀ z ∈ S, Ends S L z := by
  have se : ∀ x y : ℤ, (x + 1, y - 1) ∈ S → (Ends S L (x, y) ↔ Ends S L (x + 1, y - 1)) := by
    intro x y h
    rw [ends_desc hL (x, y)]
    simp only [desc, ite_eq_left h]
  have hor : ∀ n : ℕ, ∀ x y : ℤ, y ≤ m + n → (x, y) ∈ S → (x + 1, y) ∈ S →
      (Ends S L (x, y) ↔ Ends S L (x + 1, y)) := by
    intro n
    induction n with
    | zero =>
      intro x y hy h1 h2
      have hn : (x + 1, y - 1) ∉ S := fun h => by
        have := hm _ h
        simp only at this
        push_cast at hy
        omega
      rw [ends_desc hL (x, y)]
      simp only [desc, ite_eq_right hn, ite_eq_left h2]
    | succ n ih =>
      intro x y hy h1 h2
      by_cases h : (x + 1, y - 1) ∈ S
      · have h' := (hrow (x + 1) y h2).mp h
        rw [se x y h, se (x + 1) y h']
        exact ih (x + 1) (y - 1) (by push_cast at hy; omega) h h'
      · rw [ends_desc hL (x, y)]
        simp only [desc, ite_eq_right h, ite_eq_left h2]
  have hor' : ∀ x y : ℤ, (x, y) ∈ S → (x + 1, y) ∈ S →
      (Ends S L (x, y) ↔ Ends S L (x + 1, y)) := fun x y =>
    hor (y - m).toNat x y (by omega)
  have sw : ∀ x y : ℤ, (x, y) ∈ S → (x, y - 1) ∈ S →
      (Ends S L (x, y) ↔ Ends S L (x, y - 1)) := by
    intro x y h1 h2
    have h3 := (hrow x y h1).mp h2
    rw [se x y h3]
    exact (hor' x (y - 1) h2 h3).symm
  have step : ∀ p q : Node, Rel S p q → (Ends S L p ↔ Ends S L q) := by
    rintro ⟨x, y⟩ ⟨u, w⟩ ⟨hp, hq, hadj⟩
    rw [adj_iff] at hadj
    simp only at hadj
    rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hor' _ _ hp hq
    · have := sw u (y + 1) hq (by rw [add_sub_cancel_right]; exact hp)
      rw [add_sub_cancel_right] at this
      exact this.symm
    · have := se (x - 1) (y + 1) (by rw [add_sub_cancel_right, sub_add_cancel]; exact hp)
      rw [add_sub_cancel_right, sub_add_cancel] at this
      exact this.symm
    · have := hor' (x - 1) w hq (by rw [sub_add_cancel]; exact hp)
      rw [sub_add_cancel] at this
      exact this.symm
    · exact sw _ _ hp hq
    · exact se _ _ hq
  intro z hz
  have hr := conn_rel hS hLS hz
  clear hz
  induction hr with
  | refl => exact ⟨0, rfl⟩
  | tail _ h2 ih => exact (step _ _ h2).mp ih

theorem ends_fixed {S : Set Node} {L z : Node} (hz : desc S z = z) (h : Ends S L z) : z = L := by
  obtain ⟨n, hn⟩ := h
  rwa [Function.iterate_fixed hz] at hn

/-- **Lemma 2.** A final connected configuration has exactly one leader. -/
theorem final_leader [Fintype ι] (hv : Valid b) (hf : ∀ i, ¬ Enabled alg b i)
    (hc : ConnectedShape (occupiedNodes b)) : ∃! p, Holes.IsLeader b p := by
  classical
  have hgood := final_good hv hf
  have hex := hv.2.1
  set S := occupiedNodes b with hS
  have hrow : ∀ x y : ℤ, (x, y) ∈ S → ((x, y - 1) ∈ S ↔ (x + 1, y - 1) ∈ S) := by
    rintro x y ⟨i, hi⟩
    exact good_row (hgood i) hi
  -- the lowest row and its rightmost node
  let F : Finset Node := Finset.univ.biUnion fun i => (b i).occupied
  have hF : ∀ z, z ∈ F ↔ z ∈ S := by
    intro z
    simp only [F, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Iff.rfl
  obtain ⟨⟨z0, hz0⟩⟩ := hc.nonempty
  obtain ⟨l, hl, hlow⟩ := Finset.exists_min_image F (fun z => z.2) ⟨z0, (hF _).mpr hz0⟩
  obtain ⟨L, hL, hright⟩ := Finset.exists_max_image (F.filter fun z => z.2 = l.2) (fun z => z.1)
    ⟨l, Finset.mem_filter.mpr ⟨hl, rfl⟩⟩
  obtain ⟨hLF, hLl⟩ := Finset.mem_filter.mp hL
  obtain ⟨X, Y⟩ := L
  simp only at hLl
  have hm : ∀ z ∈ S, Y ≤ z.2 := fun z hz => by rw [hLl]; exact hlow z ((hF z).mpr hz)
  have hLS : (X, Y) ∈ S := (hF _).mp hLF
  have nE : (X + 1, Y) ∉ S := fun h => by
    have := hright _ (Finset.mem_filter.mpr ⟨(hF _).mpr h, hLl⟩)
    simp only at this
    omega
  have nlow : ∀ u w : ℤ, w < Y → (u, w) ∉ S := fun u w hw h => by
    have := hm _ h
    simp only at this
    omega
  have nNE : (X, Y + 1) ∉ S := fun h => by
    have := hrow X (Y + 1) h
    rw [add_sub_cancel_right] at this
    exact nE (this.mp hLS)
  have hfix : desc S (X, Y) = (X, Y) := by
    simp only [desc, ite_eq_right (nlow (X + 1) (Y - 1) (by omega)), ite_eq_right nE]
  have hends := ends_all hc hLS hfix hm hrow
  obtain ⟨p, hp⟩ := hLS
  have dirs : ∀ d ∈ ({0, 1, 2, 5} : Finset (ZMod 6)), dirVec (Holes.paperDirection d) = (1, 0) ∨
      dirVec (Holes.paperDirection d) = (1, -1) ∨ dirVec (Holes.paperDirection d) = (0, -1) ∨
      dirVec (Holes.paperDirection d) = (0, 1) := by decide
  refine ⟨p, ?_, ?_⟩
  · -- the particle on the lowest rightmost node is a leader
    intro x hx d hd q hq hqx
    have hO : O b p (x + dirVec (Holes.paperDirection d)) := ⟨q, hq, hqx⟩
    have hSS : x + dirVec (Holes.paperDirection d) ∈ S := ⟨q, hqx⟩
    rcases hgood p with ⟨u, w, hb, h⟩ | ⟨u, w, hb, h1, h2, h3⟩
    · rw [hb, mem_none] at hp hx
      rw [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      subst hx
      rcases dirs d hd with e | e | e | e <;> rw [e, Prod.mk_add_mk] at hSS
      · rw [add_zero] at hSS; exact nE hSS
      · exact nlow _ _ (by omega) hSS
      · exact nlow _ _ (by omega) hSS
      · rw [add_zero] at hSS; exact nNE hSS
    · rw [hb, mem_some, Prod.mk.injEq, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl⟩ | ⟨hp, rfl⟩
      · rw [hb, mem_some] at hx
        rcases hx with rfl | rfl
        · rcases dirs d hd with e | e | e | e <;> rw [e, Prod.mk_add_mk] at hSS
          · rw [add_zero] at hSS; exact nE hSS
          · exact nlow _ _ (by omega) hSS
          · exact nlow _ _ (by omega) hSS
          · rw [add_zero] at hSS; exact nNE hSS
        · rcases dirs d hd with e | e | e | e
          · rw [e, Prod.mk_add_mk, sub_add_cancel, add_zero] at hO
            obtain ⟨j, hj, hjz⟩ := hO
            exact Finset.disjoint_left.mp (hex j p hj) hjz
              (by rw [hb, mem_some]; exact Or.inl rfl)
          · rw [e, Prod.mk_add_mk] at hSS; exact nlow _ _ (by omega) hSS
          · rw [e, Prod.mk_add_mk] at hSS; exact nlow _ _ (by omega) hSS
          · -- the added rule `h5` applies
            rw [e, Prod.mk_add_mk, add_zero] at hO
            have out : ∀ z, z ∉ S → ¬ O b p z := fun z hz h => hz ((mem_occ p z).mpr (Or.inl h))
            refine no_trans hex (hf p) hb (.h5 X Y h1 h2 h3 (out _ nE) (out _ nNE) hO ?_)
            rintro ⟨j, hj, h4, h5⟩
            have own : O b j (X - 1, Y) :=
              ⟨p, Ne.symm hj, by rw [hb, mem_some]; exact Or.inr rfl⟩
            rcases hgood j with ⟨u, w, hq, -⟩ | ⟨u, w, hq, -, k2, -⟩
            · rw [hq, mem_none, Prod.mk.injEq] at h4 h5
              omega
            · rw [hq, mem_some, Prod.mk.injEq, Prod.mk.injEq] at h4 h5
              simp only at h4 h5
              obtain rfl : u = X - 1 := by omega
              obtain rfl : w = Y + 1 := by omega
              rw [add_sub_cancel_right] at k2
              exact k2 own
      · exact absurd (⟨p, by rw [hb, mem_some, Prod.mk.injEq]; left; constructor <;> omega⟩ :
          (X + 1, Y) ∈ S) nE
  · -- every leader stands on that node
    intro q hq
    have key : ∀ x y : ℤ, (x, y) ∈ (b q).occupied → (x + 1, y) ∉ (b q).occupied →
        (x + 1, y - 1) ∉ (b q).occupied → q = p := by
      intro x y h1 h2 h3
      have n1 : (x + 1, y) ∉ S := fun h => by
        obtain ⟨j, hj, hz⟩ := ((mem_occ q _).mp h).resolve_right h2
        refine hq (x, y) h1 0 (by decide) j hj ?_
        rw [show dirVec (Holes.paperDirection 0) = (1, 0) by decide, Prod.mk_add_mk, add_zero]
        exact hz
      have n2 : (x + 1, y - 1) ∉ S := fun h => by
        obtain ⟨j, hj, hz⟩ := ((mem_occ q _).mp h).resolve_right h3
        refine hq (x, y) h1 1 (by decide) j hj ?_
        rw [show dirVec (Holes.paperDirection 1) = (1, -1) by decide, Prod.mk_add_mk,
          ← sub_eq_add_neg]
        exact hz
      have hd : desc S (x, y) = (x, y) := by simp only [desc, ite_eq_right n2, ite_eq_right n1]
      have he := ends_fixed hd (hends _ ⟨q, h1⟩)
      rw [he] at h1
      by_contra hne
      exact Finset.disjoint_left.mp (hex q p hne) h1 hp
    rcases hgood q with ⟨u, w, hb, -⟩ | ⟨u, w, hb, -⟩
    · refine key u w ?_ ?_ ?_ <;> rw [hb, mem_none] <;> simp only [Prod.mk.injEq] <;> omega
    · refine key u w (by rw [hb, mem_some]; exact Or.inl rfl) ?_ ?_ <;>
        rw [hb, mem_some] <;> simp only [Prod.mk.injEq] <;> omega

end Final

/-! ## Theorem 1 -/

theorem occ_update {ι : Type*} [DecidableEq ι] {b : ι → Amp} {i : ι} {a' : Amp} (z : Node) :
    z ∈ occupiedNodes (Function.update b i a') ↔ O b i z ∨ z ∈ a'.occupied := by
  rw [mem_occ i, Function.update_self]
  refine or_congr_left ⟨?_, ?_⟩ <;> rintro ⟨j, hj, h⟩
  · rw [Function.update_of_ne hj] at h; exact ⟨j, hj, h⟩
  · exact ⟨j, hj, by rw [Function.update_of_ne hj]; exact h⟩

/-- The algorithm meets the reading of [Chalopin2026Holes] Theorem 1: every configuration is
connected, and the run reaches a unique positional leader after which nothing moves. -/
theorem alg_solves : Solves alg := by
  intro n b0 hs actor hsch
  set r := run alg b0 actor with hr
  have hval : ∀ t, Valid (r t) := run_valid hs.valid actor
  -- bounds of the start
  obtain ⟨m, D, hbd0⟩ : ∃ m D : ℤ, ∀ j, ∀ z ∈ (b0 j).occupied, Bd m D z := by
    let F : Finset Node := Finset.univ.biUnion fun i => (b0 i).occupied
    have hF : ∀ j, ∀ z ∈ (b0 j).occupied, z ∈ F := fun j z hz =>
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hz⟩
    obtain ⟨i0⟩ := hs.nonempty
    have hne : F.Nonempty := ⟨_, hF i0 _ (Amp.mem_occupied_head _)⟩
    obtain ⟨l, -, hl⟩ := Finset.exists_min_image F (fun z => z.2) hne
    obtain ⟨u, -, hu⟩ := Finset.exists_max_image F (fun z => z.1 + z.2) hne
    exact ⟨l.2, u.1 + u.2, fun j z hz => ⟨hl z (hF j z hz), hu z (hF j z hz)⟩⟩
  have stay : ∀ t, actor t = none → r (t + 1) = r t := fun t h => run_succ_none h
  have move : ∀ t i, actor t = some i → ∃ c a', Trans (O (r t) i) (U (r t) i) (r t i) c a' ∧
      r (t + 1) = Function.update (r t) i a' := by
    intro t i h
    obtain ⟨c, a', h1, h2⟩ := enabled_step (hval t).2.1 (hsch.picks t i h)
    exact ⟨c, a', h1, (run_succ_some h).trans h2⟩
  have hbd : ∀ t, ∀ j, ∀ z ∈ (r t j).occupied, Bd m D z := by
    intro t
    induction t with
    | zero => exact hbd0
    | succ t ih =>
      cases h : actor t with
      | none => rw [stay t h]; exact ih
      | some i =>
        obtain ⟨c, a', h1, h2⟩ := move t i h
        have := trans_bd h1 (fun z ⟨j, _, hz⟩ => ih j z hz) (fun z ⟨j, hj, _, hz⟩ => ⟨j, hj, hz⟩)
          (ih i)
        rw [h2]
        intro j
        by_cases hj : j = i
        · subst hj; rw [Function.update_self]; exact this
        · rw [Function.update_of_ne hj]; exact ih j
  have hconn : ∀ t, ConnectedShape (occupiedNodes (r t)) := by
    intro t
    induction t with
    | zero => exact hs.connected
    | succ t ih =>
      cases h : actor t with
      | none => rw [stay t h]; exact ih
      | some i =>
        obtain ⟨c, a', h1, h2⟩ := move t i h
        rw [h2]
        exact conn_congr (fun z => (occ_update z).symm)
          (trans_conn h1 (conn_congr (fun z => mem_occ i z) ih))
  refine ⟨hconn, ?_⟩
  -- some step is padded: the potential cannot decrease forever
  have hstop : ∃ T, actor T = none := by
    by_contra hcon
    push Not at hcon
    have dec : ∀ t, pot m D (r (t + 1)) < pot m D (r t) := by
      intro t
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp (hcon t)
      obtain ⟨c, a', h1, h2⟩ := move t i hi
      have hb' := hbd (t + 1) i
      rw [h2, Function.update_self] at hb'
      rw [h2]
      exact trans_pot (hval t).2.1 rfl h1 (hbd t) hb'
    exact (RelEmbedding.natGT (fun t => pot m D (r t)) dec).not_wellFounded
      (wellFounded_lt)
  obtain ⟨T, hT⟩ := hstop
  have hf : ∀ i, ¬ Enabled alg (r T) i := hsch.pads T hT
  have hconst : ∀ k, r (T + k) = r T := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      cases h : actor (T + k) with
      | none => exact (stay _ h).trans ih
      | some i =>
        have := hsch.picks _ i h
        change Enabled alg (r (T + k)) i at this
        rw [ih] at this
        exact absurd this (hf i)
  refine ⟨T, ?_, final_leader (hval T) hf (hconn T)⟩
  rintro t ht ⟨i, -, hE⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  change Enabled alg (r (T + k)) i at hE
  rw [hconst k] at hE
  exact hf i hE

/-- **[Chalopin2026Holes] Theorem 1 (p. 17)**: some oblivious algorithm elects a unique leader
from every connected start, holes and expanded particles allowed, with a common compass under
the unfair sequential scheduler, keeping the system connected and ending without moves. -/
theorem obligation_Chalopin2026Holes_oblivious_direction_0 :
    Claims.leader_election_amoebots.obligation_Chalopin2026Holes_oblivious_direction_0_at_model :=
  ⟨alg, alg_solves⟩

end MobilityMatters.Survey.LeaderElectionAmoebots.Rows.ObliviousDirectionHoles
