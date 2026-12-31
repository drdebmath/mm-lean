module

public import MobilityMatters.Matter.Amoebots
public import MobilityMatters.Problems.Other
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Problem specifications: programmable matter

`S t` is the set of occupied lattice nodes at time `t`. Each specification is tagged
`-- problem: <id>`.
-/

namespace MobilityMatters.Specs

open MobilityMatters.Matter Classical

-- problem: scattering-amoebots
/-- **Scattering of particles**: no two particles on neighbouring nodes, and they stop. -/
def ScattersParticles (S : ℕ → Set Node) : Prop :=
  ∃ T, (∀ x ∈ S T, ∀ y ∈ S T, ¬ lattice.Adj x y) ∧ ∀ t ≥ T, S t = S T

/-- `S` is the shape `F` moved by a translation. -/
def IsTranslateOf (S F : Set Node) : Prop := ∃ v : Node, S = (· + v) '' F

-- problem: shape-formation-amoebots
-- problem: hybrid-shape-formation
/-- **Shape formation**: the particles (or tiles) form the target shape `F`, up to
translation, and stay. -/
def FormsShape (S : ℕ → Set Node) (F : Set Node) : Prop :=
  ∃ T, IsTranslateOf (S T) F ∧ ∀ t ≥ T, S t = S T

/-- `x` is at distance exactly `i` from the object `O`. -/
def InLayer (O : Set Node) (i : ℕ) (x : Node) : Prop :=
  (∃ o ∈ O, lattice.dist o x = i) ∧ ∀ o ∈ O, i ≤ lattice.dist o x

-- problem: coating-amoebots
/-- **Coating** the object `O`: the particles fill the layers around `O` in order:
every node of layers `1, …, ℓ` is occupied, and no particle is beyond layer `ℓ + 1`. -/
def Coats (O : Set Node) (S : ℕ → Set Node) : Prop :=
  ∃ T ℓ, (∀ x i, 1 ≤ i → i ≤ ℓ → InLayer O i x → x ∈ S T) ∧
    ∀ x ∈ S T, ∃ i, 1 ≤ i ∧ i ≤ ℓ + 1 ∧ InLayer O i x

-- problem: leader-election-amoebots
/-- **Leader election** among particles: from some time on exactly one particle is the
leader (same predicate as for agents, over particles). -/
def ElectsParticleLeader {ι : Type*} (leader : ℕ → ι → Prop) : Prop :=
  ∃ T p, ∀ t ≥ T, ∀ q, leader t q ↔ q = p

-- problem: energy-distribution-amoebots
/-- **Energy distribution**: every action is paid from the acting particle's stored
energy, energy enters only at the sources, and every particle acts again and again. -/
def DistributesEnergy {ι : Type*} [Fintype ι] (sources : Set ι) (cost : ℕ)
    (energy : ℕ → ι → ℕ) (harvest : ℕ → ι → ℕ) (acts : ℕ → ι → Prop) : Prop :=
  (∀ t p, acts t p → cost ≤ energy t p) ∧
  (∀ t p, p ∉ sources → harvest t p = 0) ∧
  (∀ t, ∑ p, energy (t + 1) p + cost * (Finset.univ.filter (acts t)).card ≤
      ∑ p, energy t p + ∑ p, harvest t p) ∧
  ∀ p t, ∃ t' ≥ t, acts t' p

-- problem: centralised-transformations
/-- **Centralised transformation** with an allowed move relation `Move` (rotation, or
rotation and sliding): a sequence of shapes from `S₀` to `F`, each step moving one
module from `p` to `p'`. -/
def Transforms (Move : Set (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → Prop) (S₀ F : Set (ℤ × ℤ)) : Prop :=
  ∃ (T : ℕ) (S : ℕ → Set (ℤ × ℤ)), S 0 = S₀ ∧ S T = F ∧
    ∀ t < T, ∃ p p', Move (S t) p p' ∧ S (t + 1) = insert p' (S t \ {p})

/-- A transformation with rotations only is one with rotations and sliding. -/
theorem Transforms.mono {S₀ F : Set (ℤ × ℤ)}
    (h : Transforms Problems.RotationMove S₀ F) : Transforms Problems.RotationOrSlidingMove S₀ F := by
  obtain ⟨T, S, h0, hT, hstep⟩ := h
  refine ⟨T, S, h0, hT, fun t ht => ?_⟩
  obtain ⟨p, p', hm, hs⟩ := hstep t ht
  exact ⟨p, p', Or.inl hm, hs⟩

/-! ### Markov-chain problems

These problems ask that a property hold *with high probability in the stationary
distribution* of the particles' Markov chain. A distribution over configurations is a
finitely supported function `π`; a property holds with probability at least `1 - ε` if
the configurations that fail it carry total weight at most `ε`. -/

/-- `P` holds with probability at least `1 - ε` under `π`. -/
def HoldsWithProb {Ω : Type*} (π : Ω →₀ ℝ) (P : Ω → Prop) (ε : ℝ) : Prop :=
  ∑ x ∈ π.support.filter (fun x => ¬ P x), π x ≤ ε

/-- The number of lattice edges between occupied nodes (each edge counted once). -/
noncomputable def edgeCount (S : Finset Node) : ℕ :=
  ((S ×ˢ S).filter fun xy => lattice.Adj xy.1 xy.2).card / 2

/-- The **perimeter** of a connected configuration without holes, through the identity
`e = 3n - p - 3` between its numbers of edges `e`, particles `n` and perimeter `p`. -/
noncomputable def perimeter (S : Finset Node) : ℤ := 3 * S.card - edgeCount S - 3

/-- The minimum perimeter of a configuration of `m` particles. -/
noncomputable def minPerimeter (m : ℕ) : ℤ :=
  sInf {p | ∃ S : Finset Node, S.card = m ∧ ConnectedShape (S : Set Node) ∧ perimeter S = p}

-- problem: compression-amoebots
/-- **Compression**: the configuration is `α`-compressed (perimeter at most `α` times the
minimum possible) with probability at least `1 - ε` in the stationary distribution. -/
def Compresses (α ε : ℝ) (π : Finset Node →₀ ℝ) : Prop :=
  HoldsWithProb π (fun S => (perimeter S : ℝ) ≤ α * minPerimeter S.card) ε

/-- The number of neighbouring pairs of particles with different colours. -/
noncomputable def heteroPairs {C : Type*} (S : Finset Node) (col : Node → C) : ℕ :=
  ((S ×ˢ S).filter fun xy => lattice.Adj xy.1 xy.2 ∧ col xy.1 ≠ col xy.2).card / 2

-- problem: separation-amoebots
/-- **Separation**: the configuration is `α`-compressed and has at most `h` neighbouring
pairs of different colours, with probability at least `1 - ε`. -/
def SeparatesColours (α ε : ℝ) (h : ℕ) (π : (Finset Node × (Node → Bool)) →₀ ℝ) : Prop :=
  HoldsWithProb π (fun S => (perimeter S.1 : ℝ) ≤ α * minPerimeter S.1.card ∧
    heteroPairs S.1 S.2 ≤ h) ε

-- problem: alignment-amoebots
/-- **Alignment**: one of the `q` orientations is carried by at least a `1 - δ` fraction of
the particles, with probability at least `1 - ε`. -/
def Aligns (q : ℕ) (δ ε : ℝ) (π : (Finset Node × (Node → Fin q)) →₀ ℝ) : Prop :=
  HoldsWithProb π (fun S => ∃ o : Fin q,
    (1 - δ) * S.1.card ≤ ((S.1.filter fun x => S.2 x = o).card : ℝ)) ε

-- problem: bridging-amoebots
/-- **Bridging**: the particles form a connected structure that contains both fixed sites
`s₁` and `s₂`, with probability at least `1 - ε`. -/
def Bridges (s₁ s₂ : Node) (ε : ℝ) (π : Finset Node →₀ ℝ) : Prop :=
  HoldsWithProb π (fun S => s₁ ∈ S ∧ s₂ ∈ S ∧ ConnectedShape (S : Set Node)) ε

/-- The plane position of a lattice node: `(a, b) ↦ a·(1, 0) + b·(1/2, √3/2)`. -/
noncomputable def embed (x : Node) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x.1 + x.2 / 2, x.2 * Real.sqrt 3 / 2]

/-! ### The hull of an object

[Daymude2020Hull] forms the **strong `O_Δ`-hull** of an **object**: the
intersection of the six **half-planes**, bounded by the extreme **lattice lines**
of the three orientations of the triangular lattice, that contain the object.
The paper's hull `H(O)` is the set of nodes outside the object that are
**adjacent** to that region.  The region is the notion the survey's glossary
calls the `O_Δ`-hull ("the smallest region of the triangular lattice that
contains the object and is bounded by six straight sides parallel to the
lattice's three directions"). -/

/-- The nodes of the **ordinary convex hull** of the embedded object `O`: the
nodes whose image lies in the convex hull of the images of the nodes of `O`.

This is *not* the hull of [Daymude2020Hull]: the ordinary convex hull of a
lattice object may have sides in directions other than the three orientations
of the lattice, and the paper's strong `O_Δ`-hull contains it. -/
def euclideanHullNodes (O : Set Node) : Set Node :=
  {x | embed x ∈ convexHull ℝ (embed '' O)}

/-- The **strong `O_Δ`-hull** of the object `O`, as a set of **nodes** of the
triangular lattice: the intersection of the six half-planes bounded by the
extreme lattice lines of the three orientations of the lattice that contain `O`.

[Daymude2020Hull], §1.1: "Let `O` be the orientation set of `G_Δ`, i.e. the
three orientations of axes of the triangular lattice", and §1.1: "The strong
`O`-hull of a geometric object `A` is defined as the minimal `O`-block
containing `A`", where an `O`-block is "the intersection of all half-planes
defined by lines with orientations in `O` and containing both points".  The
six half-planes of the hull are the two sides of each of the three
orientations; the paper labels them `N, NE, SE, S, SW, NW` (§2, Figure 3a).

The three orientations of the lines of the lattice `ℤ × ℤ` are the lines of
direction `(1, 0)` (the nodes of constant second coordinate), of direction
`(0, 1)` (the nodes of constant first coordinate) and of direction `(1, -1)`
(the nodes of constant sum of the coordinates).  A node lies in the hull
exactly when it is between the two extreme lines of each of the three
orientations. -/
def strongODeltaHull (O : Set Node) : Set Node :=
  {x | (∃ y ∈ O, x.1 ≤ y.1) ∧ (∃ y ∈ O, y.1 ≤ x.1) ∧
    (∃ y ∈ O, x.2 ≤ y.2) ∧ (∃ y ∈ O, y.2 ≤ x.2) ∧
    (∃ y ∈ O, x.1 + x.2 ≤ y.1 + y.2) ∧ (∃ y ∈ O, y.1 + y.2 ≤ x.1 + x.2)}

/-- The **strong `O_Δ`-hull** `H(O)` of the object `O` in the sense of
[Daymude2020Hull], §1.1: "the set of nodes in `V \ O` adjacent to the strong
`O`-hull of `O` in `ℝ²`".

Two nodes are **adjacent** when they are neighbours in the triangular lattice:
the paper's own notion of adjacency, which it uses for the boundary `B(O)` of
an object (§1.1: "The boundary `B(O)` of an object `O` is the set of all nodes
in `V \ O` that are adjacent to `O`").  We read "adjacent to the strong
`O`-hull of `O` in `ℝ²`" in the same sense: a node of the lattice is adjacent
to the region when it is adjacent to one of the nodes of the region.  The
strong `O_Δ`-hull contains the object, so the nodes of `H(O)` are outside the
object: this is the closed curve of nodes the particles have to occupy
([Daymude2020Hull], §1.2: "P is reconfigured so that every node of `H(O)` is
occupied by a contracted particle"). -/
def oDeltaHullNodes (O : Set Node) : Set Node :=
  {x | x ∉ strongODeltaHull O ∧ ∃ y ∈ strongODeltaHull O, lattice.Adj x y}

/-- The strong `O_Δ`-hull **contains the object**: the six half-planes that
bound it are the ones that contain the object ([Daymude2020Hull], §1.1). -/
theorem strongODeltaHull_contains (O : Set Node) : O ⊆ strongODeltaHull O := by
  intro x hx
  exact ⟨⟨x, hx, le_rfl⟩, ⟨x, hx, le_rfl⟩, ⟨x, hx, le_rfl⟩,
    ⟨x, hx, le_rfl⟩, ⟨x, hx, le_rfl⟩, ⟨x, hx, le_rfl⟩⟩

/-- The nodes of the hull `H(O)` lie **outside the object**, because the strong
`O_Δ`-hull contains it ([Daymude2020Hull], §1.1). -/
theorem not_mem_oDeltaHullNodes_of_mem (O : Set Node) {x : Node} (hx : x ∈ O) :
    x ∉ oDeltaHullNodes O := by
  intro h
  exact h.1 (strongODeltaHull_contains O hx)

/-! ### The two hulls compared

The strong `O_Δ`-hull contains the **ordinary convex hull** of the embedded
object: each of the six half-planes that bound it is convex and contains the
object, so it contains the ordinary convex hull as well.  The containment is
strict in general: the ordinary convex hull of a lattice object may have sides
in directions other than the three orientations of the lattice. -/

/-- The **first lattice coordinate** of a point of the plane: at the image of
the node `(a, b)` it is the real number `a`. -/
noncomputable def coordA (q : EuclideanSpace ℝ (Fin 2)) : ℝ := q 0 - q 1 / Real.sqrt 3

/-- The **second lattice coordinate** of a point of the plane: at the image of
the node `(a, b)` it is the real number `b`. -/
noncomputable def coordB (q : EuclideanSpace ℝ (Fin 2)) : ℝ := 2 * q 1 / Real.sqrt 3

/-- The **third lattice coordinate** of a point of the plane: at the image of the
node `(a, b)` it is the real number `a + b`. -/
noncomputable def coordC (q : EuclideanSpace ℝ (Fin 2)) : ℝ := coordA q + coordB q

theorem coordA_add (q r : EuclideanSpace ℝ (Fin 2)) : coordA (q + r) = coordA q + coordA r := by
  simp only [coordA, PiLp.add_apply]
  ring

theorem coordA_smul (c : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : coordA (c • q) = c * coordA q := by
  simp only [coordA, PiLp.smul_apply, smul_eq_mul]
  ring

theorem coordB_add (q r : EuclideanSpace ℝ (Fin 2)) : coordB (q + r) = coordB q + coordB r := by
  simp only [coordB, PiLp.add_apply]
  ring

theorem coordB_smul (c : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : coordB (c • q) = c * coordB q := by
  simp only [coordB, PiLp.smul_apply, smul_eq_mul]
  ring

theorem coordC_add (q r : EuclideanSpace ℝ (Fin 2)) : coordC (q + r) = coordC q + coordC r := by
  simp only [coordC, coordA_add, coordB_add]
  ring

theorem coordC_smul (c : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : coordC (c • q) = c * coordC q := by
  simp only [coordC, coordA_smul, coordB_smul]
  ring

/-- The image of a node has first lattice coordinate `a`. -/
theorem coordA_embed (x : Node) : coordA (embed x) = x.1 := by
  rw [coordA]
  have h0 : (embed x).ofLp 0 = (x.1 : ℝ) + (x.2 : ℝ) / 2 := rfl
  have h1 : (embed x).ofLp 1 = (x.2 : ℝ) * Real.sqrt 3 / 2 := rfl
  rw [h0, h1]
  have h3 : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith [h3]

/-- The image of a node has second lattice coordinate `b`. -/
theorem coordB_embed (x : Node) : coordB (embed x) = x.2 := by
  rw [coordB]
  have h1 : (embed x).ofLp 1 = (x.2 : ℝ) * Real.sqrt 3 / 2 := rfl
  rw [h1]
  field_simp

/-- The image of a node has third lattice coordinate `a + b`. -/
theorem coordC_embed (x : Node) : coordC (embed x) = x.1 + x.2 := by
  rw [coordC, coordA_embed, coordB_embed]

/-- A **convex combination** of two numbers, with the weight `a` on the larger
one, is at most the larger one. -/
theorem convex_comb_le_left {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (huv : u ≤ v) : a * v + b * u ≤ v := by
  calc a * v + b * u ≤ a * v + b * v :=
        add_le_add_right (mul_le_mul_of_nonneg_left huv hb) (a * v)
    _ = (a + b) * v := by ring
    _ = v := by rw [hab]; ring

/-- A **convex combination** of two numbers, with the weight `b` on the larger
one, is at most the larger one. -/
theorem convex_comb_le_right {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (huv : u ≤ v) : a * u + b * v ≤ v := by
  calc a * u + b * v ≤ a * v + b * v :=
        add_le_add_left (mul_le_mul_of_nonneg_left huv ha) (b * v)
    _ = (a + b) * v := by ring
    _ = v := by rw [hab]; ring

/-- A **convex combination** of two numbers, with the weight `a` on the larger
one, is at least the smaller one. -/
theorem convex_comb_ge_left {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (huv : u ≤ v) : u ≤ a * v + b * u := by
  calc u = (a + b) * u := by rw [hab]; ring
    _ = a * u + b * u := by ring
    _ ≤ a * v + b * u := add_le_add_left (mul_le_mul_of_nonneg_left huv ha) (b * u)

/-- A **convex combination** of two numbers, with the weight `b` on the larger
one, is at least the smaller one. -/
theorem convex_comb_ge_right {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (huv : u ≤ v) : u ≤ a * u + b * v := by
  calc u = (a + b) * u := by rw [hab]; ring
    _ = a * u + b * u := by ring
    _ ≤ a * u + b * v := add_le_add_right (mul_le_mul_of_nonneg_left huv hb) (a * u)

/-- The **half-plane** that bounds the hull on the side of the coordinate `L`:
the points of the plane that are on the `L`-side of one of the nodes of `O`. -/
def halfPlane (L : EuclideanSpace ℝ (Fin 2) → ℝ) (f : Node → ℝ) (O : Set Node) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | ∃ y ∈ O, L q ≤ f y}

/-- The **half-plane** that bounds the hull on the other side of the coordinate
`L`. -/
def halfPlane' (L : EuclideanSpace ℝ (Fin 2) → ℝ) (f : Node → ℝ) (O : Set Node) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | ∃ y ∈ O, f y ≤ L q}

/-- The half-plane that bounds the hull on the side of the coordinate `L` is
**convex**: it is a half-plane of the plane. -/
theorem convex_halfPlane {L : EuclideanSpace ℝ (Fin 2) → ℝ} {f : Node → ℝ}
    (hL : ∀ q r : EuclideanSpace ℝ (Fin 2), L (q + r) = L q + L r)
    (hLsmul : ∀ c : ℝ, ∀ q : EuclideanSpace ℝ (Fin 2), L (c • q) = c * L q)
    (O : Set Node) : Convex ℝ (halfPlane L f O) := by
  intro q hq r hr a b ha hb hab
  obtain ⟨y1, hy1, h1⟩ := hq
  obtain ⟨y2, hy2, h2⟩ := hr
  by_cases h : f y2 ≤ f y1
  · refine ⟨y1, hy1, ?_⟩
    have h1' : a * L q ≤ a * f y1 := mul_le_mul_of_nonneg_left h1 ha
    have h2' : b * L r ≤ b * f y2 := mul_le_mul_of_nonneg_left h2 hb
    calc L (a • q + b • r) = a * L q + b * L r := by rw [hL, hLsmul, hLsmul]
      _ ≤ a * f y1 + b * f y2 := add_le_add h1' h2'
      _ ≤ f y1 := convex_comb_le_left ha hb hab h
  · refine ⟨y2, hy2, ?_⟩
    have h' : f y1 ≤ f y2 := le_of_not_ge h
    have h1' : a * L q ≤ a * f y1 := mul_le_mul_of_nonneg_left h1 ha
    have h2' : b * L r ≤ b * f y2 := mul_le_mul_of_nonneg_left h2 hb
    calc L (a • q + b • r) = a * L q + b * L r := by rw [hL, hLsmul, hLsmul]
      _ ≤ a * f y1 + b * f y2 := add_le_add h1' h2'
      _ ≤ f y2 := convex_comb_le_right ha hb hab h'

/-- The half-plane that bounds the hull on the other side of the coordinate `L`
is **convex**. -/
theorem convex_halfPlane' {L : EuclideanSpace ℝ (Fin 2) → ℝ} {f : Node → ℝ}
    (hL : ∀ q r : EuclideanSpace ℝ (Fin 2), L (q + r) = L q + L r)
    (hLsmul : ∀ c : ℝ, ∀ q : EuclideanSpace ℝ (Fin 2), L (c • q) = c * L q)
    (O : Set Node) : Convex ℝ (halfPlane' L f O) := by
  intro q hq r hr a b ha hb hab
  obtain ⟨y1, hy1, h1⟩ := hq
  obtain ⟨y2, hy2, h2⟩ := hr
  by_cases h : f y2 ≤ f y1
  · refine ⟨y2, hy2, ?_⟩
    have h1' : a * f y1 ≤ a * L q := mul_le_mul_of_nonneg_left h1 ha
    have h2' : b * f y2 ≤ b * L r := mul_le_mul_of_nonneg_left h2 hb
    calc L (a • q + b • r) = a * L q + b * L r := by rw [hL, hLsmul, hLsmul]
      _ ≥ a * f y1 + b * f y2 := add_le_add h1' h2'
      _ ≥ f y2 := convex_comb_ge_left ha hb hab h
  · refine ⟨y1, hy1, ?_⟩
    have h' : f y1 ≤ f y2 := le_of_not_ge h
    have h1' : a * f y1 ≤ a * L q := mul_le_mul_of_nonneg_left h1 ha
    have h2' : b * f y2 ≤ b * L r := mul_le_mul_of_nonneg_left h2 hb
    calc L (a • q + b • r) = a * L q + b * L r := by rw [hL, hLsmul, hLsmul]
      _ ≥ a * f y1 + b * f y2 := add_le_add h1' h2'
      _ ≥ f y1 := convex_comb_ge_right ha hb hab h'

/-- The node `x` is **between two nodes of the object** in the coordinate `f`. -/
theorem between_of_mem_convexHull {L : EuclideanSpace ℝ (Fin 2) → ℝ} {f : Node → ℝ}
    (hL : ∀ q r : EuclideanSpace ℝ (Fin 2), L (q + r) = L q + L r)
    (hLsmul : ∀ c : ℝ, ∀ q : EuclideanSpace ℝ (Fin 2), L (c • q) = c * L q)
    (hf : ∀ x : Node, L (embed x) = f x) (O : Set Node) {x : Node}
    (hx : embed x ∈ convexHull ℝ (embed '' O)) :
    (∃ y ∈ O, f x ≤ f y) ∧ (∃ y ∈ O, f y ≤ f x) := by
  constructor
  · have hconv : Convex ℝ (halfPlane L f O) := convex_halfPlane hL hLsmul O
    have hsub : embed '' O ⊆ halfPlane L f O := by
      intro q hq
      obtain ⟨y, hy, rfl⟩ := hq
      exact ⟨y, hy, by rw [hf]⟩
    obtain ⟨y, hy, hle⟩ := (convexHull_min hsub hconv) hx
    exact ⟨y, hy, by rw [← hf x]; exact hle⟩
  · have hconv : Convex ℝ (halfPlane' L f O) := convex_halfPlane' hL hLsmul O
    have hsub : embed '' O ⊆ halfPlane' L f O := by
      intro q hq
      obtain ⟨y, hy, rfl⟩ := hq
      exact ⟨y, hy, by rw [hf]⟩
    obtain ⟨y, hy, hle⟩ := (convexHull_min hsub hconv) hx
    exact ⟨y, hy, by rw [← hf x]; exact hle⟩

/-- The ordinary convex hull of the embedded object is **contained in the strong
`O_Δ`-hull** of the object: each of the six half-planes that bound the hull is
convex and contains the object, so it contains the ordinary convex hull too. -/
theorem euclideanHullNodes_subset_strongODeltaHull (O : Set Node) :
    euclideanHullNodes O ⊆ strongODeltaHull O := by
  intro x hx
  have hmem : embed x ∈ convexHull ℝ (embed '' O) := hx
  have hA := between_of_mem_convexHull (L := coordA) (f := fun y => (y.1 : ℝ))
    coordA_add coordA_smul coordA_embed O hmem
  have hB := between_of_mem_convexHull (L := coordB) (f := fun y => (y.2 : ℝ))
    coordB_add coordB_smul coordB_embed O hmem
  have hC := between_of_mem_convexHull (L := coordC) (f := fun y => (y.1 : ℝ) + (y.2 : ℝ))
    coordC_add coordC_smul coordC_embed O hmem
  obtain ⟨ya, hya, hA1⟩ := hA.1
  obtain ⟨yb, hyb, hA2⟩ := hA.2
  obtain ⟨yc, hyc, hB1⟩ := hB.1
  obtain ⟨yd, hyd, hB2⟩ := hB.2
  obtain ⟨ye, hye, hC1⟩ := hC.1
  obtain ⟨yf, hyf, hC2⟩ := hC.2
  refine ⟨⟨ya, hya, ?_⟩, ⟨yb, hyb, ?_⟩, ⟨yc, hyc, ?_⟩, ⟨yd, hyd, ?_⟩,
    ⟨ye, hye, ?_⟩, ⟨yf, hyf, ?_⟩⟩
  · exact_mod_cast hA1
  · exact_mod_cast hA2
  · exact_mod_cast hB1
  · exact_mod_cast hB2
  · exact_mod_cast hC1
  · exact_mod_cast hC2

-- problem: convex-hull-amoebots
/-- **Convex hull formation** ([Daymude2020Hull], §1.2): the particles occupy
exactly the nodes of the strong `O_Δ`-hull `H(O)` of the object -- the closed
curve of nodes around it -- and they stay there. -/
def FormsConvexHull (O : Set Node) (S : ℕ → Set Node) : Prop :=
  ∃ T, S T = oDeltaHullNodes O ∧ ∀ t ≥ T, S t = S T

/-- The goal of the family with the **ordinary convex hull** of the embedded
object in place of the paper's strong `O_Δ`-hull: the particles occupy the
nodes of the ordinary convex hull that lie outside the object and next to a node
outside the hull.

This is the specification the family used before the paper's hull was
introduced; it is kept, under an honest name, because the ordinary convex hull
is *not* the hull of [Daymude2020Hull]: it is contained in the strong
`O_Δ`-hull, and the two differ. -/
def FormsEuclideanConvexHull (O : Set Node) (S : ℕ → Set Node) : Prop :=
  ∃ T, (S T = {x | x ∈ euclideanHullNodes O ∧ x ∉ O ∧
      ∃ y, lattice.Adj x y ∧ y ∉ euclideanHullNodes O}) ∧
    ∀ t ≥ T, S t = S T

end MobilityMatters.Specs
