module

public import MobilityMatters.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section

/-!
# Problem-specific axes outside the exploration family

Problems `rendezvous`, `treasure-hunt`, `gathering`, `evacuation`, `linear-search`,
`chauffeuring`, `leader-election-amoebots`, `hybrid-shape-formation` and
`centralised-transformations`.
-/

namespace MobilityMatters.Problems

variable {V : Type*}

/-! ## Graph size (rendezvous, treasure hunt) -/

-- atlas: rendezvous/graph-size/countable
-- atlas: treasure-hunt/graph-size/countable
/-- **Countable**: finite or countably infinite; degrees may be infinite. -/
def CountableGraph (_ : SimpleGraph V) : Prop := Countable V

-- atlas: rendezvous/graph-size/locally-finite
-- atlas: treasure-hunt/graph-size/locally-finite
/-- **Locally finite**: countable, every degree finite. -/
def LocallyFiniteGraph (G : SimpleGraph V) : Prop :=
  Countable V ∧ ∀ v, (G.neighborSet v).Finite

-- atlas: rendezvous/graph-size/finite
-- atlas: treasure-hunt/graph-size/finite
/-- **Finite**. -/
def FiniteGraph (_ : SimpleGraph V) : Prop := Finite V

theorem FiniteGraph.locallyFinite {G : SimpleGraph V} (h : FiniteGraph G) :
    LocallyFiniteGraph G :=
  haveI : Finite V := h; ⟨inferInstance, fun _ => Set.toFinite _⟩

theorem LocallyFiniteGraph.countable {G : SimpleGraph V} (h : LocallyFiniteGraph G) :
    CountableGraph G := h.1

/-! ## Start (rendezvous) -/

-- atlas: rendezvous/start/delay
/-- **Arbitrary delay**: the adversary wakes the agents at `t₁` and `t₂`; the delay
`τ = |t₁ - t₂|` is unknown. -/
def Delay (t₁ t₂ : ℕ) : ℕ := Nat.dist t₁ t₂

-- atlas: rendezvous/start/simultaneous
/-- **Simultaneous start**: `τ = 0`. -/
def Simultaneous (t₁ t₂ : ℕ) : Prop := t₁ = t₂

theorem simultaneous_iff_delay_zero (t₁ t₂ : ℕ) : Simultaneous t₁ t₂ ↔ Delay t₁ t₂ = 0 := by
  simp only [Simultaneous, Delay, Nat.dist]; omega

/-! ## External help (treasure hunt) -/

-- atlas: treasure-hunt/help/none
/-- **No help**: the agent's program is the same for every instance. -/
def NoHelp {Inst Prog : Type*} (alg : Inst → Prog) : Prop := ∀ i j, alg i = alg j

-- atlas: treasure-hunt/help/advice
/-- **Advice**: an oracle that knows the instance gives a binary string; the program
depends only on that string. The size of advice is the maximum length used. -/
def WithAdvice {Inst Prog : Type*} (alg : Inst → Prog) (size : ℕ) : Prop :=
  ∃ (oracle : Inst → List Bool) (prog : List Bool → Prog),
    (∀ i, (oracle i).length ≤ size) ∧ ∀ i, alg i = prog (oracle i)

-- atlas: treasure-hunt/help/pebbles
/-- **Pebbles**: an oracle places pebbles on at most `p` nodes (at most one per node)
before the agent starts. -/
def WithPebbles {Inst : Type*} (place : Inst → Finset V) (p : ℕ) : Prop :=
  ∀ i, (place i).card ≤ p

/-- No help is advice of size 0. -/
theorem NoHelp.withAdvice {Inst Prog : Type*} [Nonempty Inst] {alg : Inst → Prog}
    (h : NoHelp alg) : WithAdvice alg 0 :=
  ⟨fun _ => [], fun _ => alg (Classical.arbitrary _), fun _ => le_rfl,
    fun i => h i _⟩

/-! ## Team sizes (gathering, evacuation, linear search) -/

-- atlas: gathering/team/any
/-- Any `n ≥ 2` robots. -/
def GatherAny (n : ℕ) : Prop := 2 ≤ n
-- atlas: gathering/team/two
/-- Exactly two robots (rendezvous). -/
def GatherTwo (n : ℕ) : Prop := n = 2
-- atlas: gathering/team/three-plus
/-- `n ≥ 3` robots. -/
def GatherThreePlus (n : ℕ) : Prop := 3 ≤ n

theorem gatherAny_iff (n : ℕ) : GatherAny n ↔ GatherTwo n ∨ GatherThreePlus n := by
  simp only [GatherAny, GatherTwo, GatherThreePlus]; omega

-- atlas: evacuation/robots/any
-- atlas: linear-search/robots/any
/-- Any `k ≥ 1` robots. -/
def RobotsAny (k : ℕ) : Prop := 1 ≤ k
-- atlas: linear-search/robots/one
/-- One robot. -/
def RobotsOne (k : ℕ) : Prop := k = 1
-- atlas: evacuation/robots/two
-- atlas: linear-search/robots/two
/-- Two robots. -/
def RobotsTwo (k : ℕ) : Prop := k = 2
-- atlas: evacuation/robots/three
/-- Three robots. -/
def RobotsThree (k : ℕ) : Prop := k = 3

/-! ## Goals (evacuation, linear search)

`arr i` is the time robot `i` reaches the exit (target). -/

-- atlas: evacuation/goal/all
-- atlas: linear-search/goal/evacuation
/-- **Evacuation**: the task ends when the last robot reaches the exit. -/
noncomputable def evacTime {k : ℕ} (arr : Fin k → ℝ) : ℝ := ⨆ i, arr i

-- atlas: linear-search/goal/search
/-- **Search**: the task ends when the first robot reaches the target. -/
noncomputable def searchTime {k : ℕ} (arr : Fin k → ℝ) : ℝ := ⨅ i, arr i

-- atlas: evacuation/goal/queen
/-- **Priority evacuation**: the task ends when the queen `q` exits. -/
def queenTime {k : ℕ} (arr : Fin k → ℝ) (q : Fin k) : ℝ := arr q

/-- Priority evacuation ends no later than evacuation, and search no later than
priority evacuation: the goals get easier along the atlas order. -/
theorem queenTime_le_evacTime {k : ℕ} (arr : Fin k → ℝ) (q : Fin k) :
    queenTime arr q ≤ evacTime arr :=
  le_ciSup (Set.finite_range arr).bddAbove q

theorem searchTime_le_queenTime {k : ℕ} (arr : Fin k → ℝ) (q : Fin k) :
    searchTime arr ≤ queenTime arr q :=
  ciInf_le (Set.finite_range arr).bddBelow q

-- atlas: evacuation/goal/fetch
/-- **Search-and-fetch**: a treasure at an unknown boundary point `τ`, the exit at arc
distance `α` from it; `carry i` is the time robot `i` delivers the treasure to the
exit (`⊤` if never). The task ends at the first delivery. -/
noncomputable def fetchTime {k : ℕ} (carry : Fin k → WithTop ℝ) : WithTop ℝ := ⨅ i, carry i

/-! ## Exits (evacuation, chauffeuring) -/

-- atlas: evacuation/exits/one
-- atlas: chauffeuring/exits/one
/-- **One exit** at an unknown boundary point. -/
def OneExit {X : Type*} (E : Finset X) : Prop := E.card = 1

-- atlas: evacuation/exits/two
-- atlas: chauffeuring/exits/two
/-- **Two exits** at unknown boundary points; every robot must reach one of them. -/
def TwoExits {X : Type*} (E : Finset X) : Prop := E.card = 2

-- atlas: chauffeuring/exits/any
/-- **`k ≥ 1` exits**. -/
def SomeExits {X : Type*} (E : Finset X) : Prop := 1 ≤ E.card

/-- With two exits, the evacuation time of a robot is its arrival at the nearer one. -/
noncomputable def twoExitArrival (arr₁ arr₂ : ℝ) : ℝ := min arr₁ arr₂

/-! ## Leader election by amoebots: movement -/

-- atlas: leader-election-amoebots/movement/stationary
/-- **Stationary**: no particle ever expands or contracts; only states change. -/
def Stationary {ι N : Type*} (occ : ℕ → ι → N) : Prop := ∀ t p, occ t p = occ 0 p

-- atlas: leader-election-amoebots/movement/moving
/-- **Moving**: particles may expand and contract. -/
def Moving {ι N : Type*} (_ : ℕ → ι → N) : Prop := True

/-! ## Hybrid shape formation: space -/

/-- The face-centred cubic lattice: points of `ℤ³` with even coordinate sum, adjacent
when they differ by one of the 12 vectors `(±1, ±1, 0)` up to permutation. -/
def fccAdj (x y : ℤ × ℤ × ℤ) : Prop :=
  let d := y - x
  |d.1| ≤ 1 ∧ |d.2.1| ≤ 1 ∧ |d.2.2| ≤ 1 ∧ |d.1| + |d.2.1| + |d.2.2| = 2

-- atlas: hybrid-shape-formation/space/3d
/-- **Three dimensions**: tiles occupy nodes of the fcc lattice. -/
def FCCNode (x : ℤ × ℤ × ℤ) : Prop := Even (x.1 + x.2.1 + x.2.2)

/-- The triangular lattice, coordinates as in `MobilityMatters.Matter`. -/
def triAdj (x y : ℤ × ℤ) : Prop :=
  y - x ∈ ({(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)} : Set (ℤ × ℤ))

-- atlas: hybrid-shape-formation/space/2d
/-- **Two dimensions**: the triangular lattice, embedded in the fcc lattice as the
plane `x + y + z = 0`. -/
def triToFCC (x : ℤ × ℤ) : ℤ × ℤ × ℤ := (x.1, x.2, -x.1 - x.2)

theorem triToFCC_node (x : ℤ × ℤ) : FCCNode (triToFCC x) := by
  simp [FCCNode, triToFCC]

/-- **Planar structures are a special case**: the triangular lattice is a subgraph of
the fcc lattice. -/
theorem triToFCC_adj {x y : ℤ × ℤ} (h : triAdj x y) : fccAdj (triToFCC x) (triToFCC y) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp only [triAdj, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk,
    Prod.mk.injEq] at h
  simp only [fccAdj, triToFCC, Prod.mk_sub_mk]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · have e3 : -c - d - (-a - b) = -(c - a) - (d - b) := by ring
    rw [e3, h1, h2]; norm_num

/-! ## Centralised transformations: mechanism

Modules occupy cells of the square grid `ℤ²`. -/

/-- The four unit vectors of the square grid. -/
def unit4 : Set (ℤ × ℤ) := {(1, 0), (0, 1), (-1, 0), (0, -1)}

/-- Rotate a vector by 90° counter-clockwise. -/
def rot90 (v : ℤ × ℤ) : ℤ × ℤ := (-v.2, v.1)

-- atlas: centralised-transformations/mechanism/rotation
/-- **Rotation**: the module at `p` rotates 90° (either way) around an adjacent module at
`q = p + u`, if the corner cell it sweeps and its target cell are empty. -/
def RotationMove (S : Set (ℤ × ℤ)) (p p' : ℤ × ℤ) : Prop :=
  p ∈ S ∧ ∃ u ∈ unit4, ∃ w ∈ ({rot90 u, -rot90 u} : Set (ℤ × ℤ)),
    p + u ∈ S ∧ p + w ∉ S ∧ p' = p + u + w ∧ p' ∉ S

/-- **Sliding**: the module at `p` slides one cell in direction `w` along a line of
modules: `p + v` and `p + w + v` are occupied for a perpendicular unit `v`. -/
def SlidingMove (S : Set (ℤ × ℤ)) (p p' : ℤ × ℤ) : Prop :=
  p ∈ S ∧ ∃ w ∈ unit4, ∃ v ∈ ({rot90 w, -rot90 w} : Set (ℤ × ℤ)),
    p + v ∈ S ∧ p + w + v ∈ S ∧ p' = p + w ∧ p' ∉ S

-- atlas: centralised-transformations/mechanism/sliding
/-- **Rotation and sliding**. -/
def RotationOrSlidingMove (S : Set (ℤ × ℤ)) (p p' : ℤ × ℤ) : Prop :=
  RotationMove S p p' ∨ SlidingMove S p p'

theorem RotationMove.rotationOrSliding {S : Set (ℤ × ℤ)} {p p' : ℤ × ℤ}
    (h : RotationMove S p p') : RotationOrSlidingMove S p p' := Or.inl h

end MobilityMatters.Problems
