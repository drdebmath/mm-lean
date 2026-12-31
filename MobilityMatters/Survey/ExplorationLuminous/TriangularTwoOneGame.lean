module

public import MobilityMatters.Survey.ExplorationLuminous.TriangularOneRobot

@[expose] public section

/-!
# Two robots, one colour, `φ = 1` on a triangular grid: the abstract game (definitions)

Stub of hub task #904 (row `obligation_lb_Das2025Triangular_triangular_fsync_perpetual_1`,
[Das2025Triangular] Theorem 3.2, p. 251, here for robots that keep their chirality).

The **depth** of a node is its distance to the border of the rectangle enclosed triangular grid
(`a` columns of `b` nodes, column `c`, height `r`): `min c (a-1-c) r (b-1-r)`.  A node is
complete for `φ = 1` (all six neighbours exist) iff its depth is at least one.

The **abstract step** `AStep R` records what the positions of the two robots can do in one FSYNC
round when the adversary (rotations only, every mirror bit `false`) plays as follows:
* a robot on a complete node that sees nothing (lone) or stands in a tower: when the program
  steps, it is sent to `down x`, a neighbour of depth one less;
* a robot on a complete node with its partner on a neighbour: the adversary names the partner
  `(1,0)` in the robot's frame, so the robot moves by the fixed relative rule `R.pair`
  (rotate the direction to the partner `k` times, or stay);
* a robot on a border node (depth 0): anything (stay or move to a neighbour).
`Rules` is the behaviour of the program in these frozen views.
Simulated first (`ownscratch/lane8/game*.py`): `Inv` is inductive for every rule class and every
choice of `down`, on grids up to 15 × 15.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.TriangularTwoOne

open MobilityMatters.Graphs
open MobilityMatters.Survey.ExplorationLuminous.TriangularOneRobot

variable {a b : ℕ}

/-- The **depth** of a node: its distance to the border of the grid. -/
def depth (p : Fin a × Fin b) : ℕ :=
  min (min p.1.val (a - 1 - p.1.val)) (min p.2.val (b - 1 - p.2.val))

/-- A node is complete for `φ = 1` iff its depth is at least one. -/
theorem complete_one_iff (p : Fin a × Fin b) : Complete a b 1 p ↔ 1 ≤ depth p := by
  obtain ⟨⟨c, hc⟩, ⟨r, hr⟩⟩ := p
  change _ ↔ 1 ≤ min (min c (a - 1 - c)) (min r (b - 1 - r))
  constructor
  · intro h
    obtain ⟨⟨⟨c1, hc1⟩, ⟨r1, hr1⟩⟩, h1⟩ := h (-1, 0) (by decide)
    obtain ⟨⟨⟨c2, hc2⟩, ⟨r2, hr2⟩⟩, h2⟩ := h (1, 0) (by decide)
    obtain ⟨⟨⟨c3, hc3⟩, ⟨r3, hr3⟩⟩, h3⟩ := h (0, -1) (by decide)
    obtain ⟨⟨⟨c4, hc4⟩, ⟨r4, hr4⟩⟩, h4⟩ := h (0, 1) (by decide)
    simp only [triAxial, Prod.mk_add_mk, Prod.mk.injEq] at h1 h2 h3 h4
    omega
  · intro h v hv
    obtain ⟨x, y⟩ := v
    have hb : -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 ∧ -1 ≤ x + y ∧ x + y ≤ 1 := by
      simp only [hexNorm] at hv; omega
    set c' : ℕ := ((c : ℤ) + x).toNat with hc'
    have hc'v : (c' : ℤ) = (c : ℤ) + x := by rw [hc']; omega
    set r' : ℕ := ((r : ℤ) - ((c / 2 : ℕ) : ℤ) + y + ((c' / 2 : ℕ) : ℤ)).toNat with hr'
    have hr'v : (r' : ℤ) = (r : ℤ) - ((c / 2 : ℕ) : ℤ) + y + ((c' / 2 : ℕ) : ℤ) := by
      rw [hr']; omega
    refine ⟨(⟨c', by omega⟩, ⟨r', by omega⟩), ?_⟩
    simp only [triAxial, Prod.mk_add_mk, Prod.mk.injEq]
    constructor
    · exact hc'v
    · rw [hr'v]; ring

/-- The depth is 1-Lipschitz along the edges of the grid. -/
theorem depth_le_of_adj {p q : Fin a × Fin b} (h : (triGraph a b).Adj p q) :
    depth q ≤ depth p + 1 := by
  have h' : hexNorm (triAxial q - triAxial p) = 1 := h
  obtain ⟨⟨c, hc⟩, ⟨r, hr⟩⟩ := p
  obtain ⟨⟨c', hc'⟩, ⟨r', hr'⟩⟩ := q
  simp only [triAxial, hexNorm, Prod.fst_sub, Prod.snd_sub] at h'
  change min (min c' (a - 1 - c')) (min r' (b - 1 - r')) ≤
    min (min c (a - 1 - c)) (min r (b - 1 - r)) + 1
  omega

/-- A node of positive depth has a neighbour of depth one less (step towards the nearest
side). -/
theorem exists_down (p : Fin a × Fin b) (h : 1 ≤ depth p) :
    ∃ q, (triGraph a b).Adj p q ∧ depth q + 1 = depth p := by
  obtain ⟨⟨c, hc⟩, ⟨r, hr⟩⟩ := p
  change 1 ≤ min (min c (a - 1 - c)) (min r (b - 1 - r)) at h
  have key : ∀ (c' r' : ℕ) (hc' : c' < a) (hr' : r' < b),
      hexNorm (triAxial ((⟨c', hc'⟩, ⟨r', hr'⟩) : Fin a × Fin b) -
        triAxial ((⟨c, hc⟩, ⟨r, hr⟩) : Fin a × Fin b)) = 1 →
      min (min c' (a - 1 - c')) (min r' (b - 1 - r')) + 1 =
        min (min c (a - 1 - c)) (min r (b - 1 - r)) →
      ∃ q, (triGraph a b).Adj ((⟨c, hc⟩, ⟨r, hr⟩) : Fin a × Fin b) q ∧
        depth q + 1 = depth ((⟨c, hc⟩, ⟨r, hr⟩) : Fin a × Fin b) :=
    fun c' r' hc' hr' h1 h2 => ⟨(⟨c', hc'⟩, ⟨r', hr'⟩), h1, h2⟩
  by_cases h1 : c ≤ a - 1 - c ∧ c ≤ r ∧ c ≤ b - 1 - r
  · exact key (c - 1) r (by omega) hr
      (by simp only [triAxial, hexNorm, Prod.fst_sub, Prod.snd_sub]; omega) (by omega)
  by_cases h2 : a - 1 - c ≤ r ∧ a - 1 - c ≤ b - 1 - r
  · exact key (c + 1) r (by omega) hr
      (by simp only [triAxial, hexNorm, Prod.fst_sub, Prod.snd_sub]; omega) (by omega)
  by_cases h3 : r ≤ b - 1 - r
  · exact key c (r - 1) hc (by omega)
      (by simp only [triAxial, hexNorm, Prod.fst_sub, Prod.snd_sub]; omega) (by omega)
  · exact key c (r + 1) hc (by omega)
      (by simp only [triAxial, hexNorm, Prod.fst_sub, Prod.snd_sub]; omega) (by omega)

open Classical in
/-- A neighbour of depth one less (the node itself if there is none). -/
noncomputable def down (p : Fin a × Fin b) : Fin a × Fin b :=
  if h : ∃ q, (triGraph a b).Adj p q ∧ depth q + 1 = depth p then Classical.choose h else p

/-- A node of positive depth has a neighbour of depth one less, and `down` is one. -/
theorem down_spec (p : Fin a × Fin b) (h : 1 ≤ depth p) :
    (triGraph a b).Adj p (down p) ∧ depth (down p) + 1 = depth p := by
  have hex := exists_down p h
  unfold down
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- The behaviour of a two-robot, one-colour, one-state program in the frozen views of a
complete node. -/
structure Rules where
  /-- a lone robot on a complete node steps -/
  lone : Bool
  /-- a robot of a tower on a complete node steps -/
  tower : Bool
  /-- a robot on a complete node whose partner is on a neighbour: `none` (stay) or `some k`
  (move in the direction to the partner rotated `k` times by 60 degrees) -/
  pair : Option (Fin 6)

/-- The move of a robot on a complete node with its partner on a neighbour. -/
def PairMove : Option (Fin 6) → Fin a × Fin b → Fin a × Fin b → Fin a × Fin b → Prop
  | none, x, _, x' => x' = x
  | some k, x, y, x' => triAxial x' = triAxial x + triRot^[k.val] (triAxial y - triAxial x)

/-- The moves of the robot at `x`, whose partner is at `y`, to `x'`, under the adversary. -/
def RMove (R : Rules) (x y x' : Fin a × Fin b) : Prop :=
  (depth x = 0 → x' = x ∨ (triGraph a b).Adj x x') ∧
  (1 ≤ depth x → x = y → x' = (if R.tower then down x else x)) ∧
  (1 ≤ depth x → (triGraph a b).Adj x y → PairMove R.pair x y x') ∧
  (1 ≤ depth x → x ≠ y → ¬ (triGraph a b).Adj x y → x' = (if R.lone then down x else x))

/-- **The abstract round** of the two robots. -/
def AStep (R : Rules) (s t : (Fin a × Fin b) × (Fin a × Fin b)) : Prop :=
  RMove R s.1 s.2 t.1 ∧ RMove R s.2 s.1 t.2

/-- **The invariant**: a robot of depth at most one, or the shallower robot at depth two and the
two robots on distinct, non-adjacent nodes. -/
def Inv (s : (Fin a × Fin b) × (Fin a × Fin b)) : Prop :=
  min (depth s.1) (depth s.2) ≤ 1 ∨
    (min (depth s.1) (depth s.2) = 2 ∧ s.1 ≠ s.2 ∧ ¬ (triGraph a b).Adj s.1 s.2)

end MobilityMatters.Survey.ExplorationLuminous.TriangularTwoOne
