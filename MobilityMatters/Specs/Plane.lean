module

public import MobilityMatters.Plane.Robots

@[expose] public section

/-!
# Problem specifications: robots in the plane

`c t` is the configuration (the robots' positions) at time `t`. Each specification is
tagged `-- problem: <id>`.
-/

namespace MobilityMatters.Specs

open MobilityMatters.Plane Classical

variable {n : ℕ}

-- problem: gathering
/-- **Gathering**: all robots reach one point and stay there. -/
def GathersPlane (c : ℕ → Config n) : Prop := ∃ T p, ∀ t ≥ T, ∀ i, c t i = p

-- problem: convergence
/-- **Convergence**: the robots get arbitrarily close to one common limit point. -/
def Converges (c : ℕ → Config n) : Prop :=
  ∃ p, ∀ ε > 0, ∃ T, ∀ t ≥ T, ∀ i, dist (c t i) p < ε

theorem GathersPlane.converges {c : ℕ → Config n} (h : GathersPlane c) : Converges c := by
  obtain ⟨T, p, hp⟩ := h
  exact ⟨p, fun ε hε => ⟨T, fun t ht i => by rw [hp t ht i, dist_self]; exact hε⟩⟩

-- problem: scattering
/-- **Scattering**: all positions become distinct, and stay. -/
def Scatters (c : ℕ → Config n) : Prop :=
  ∃ T, Function.Injective (c T) ∧ ∀ t ≥ T, c t = c T

/-- A similarity of the plane: it scales every distance by the same factor `r > 0`
(translation, rotation, uniform scaling and possibly reflection). -/
def IsSimilarity (σ : P → P) : Prop := ∃ r > 0, ∀ x y, dist (σ x) (σ y) = r * dist x y

/-- The configuration is similar to the pattern `F` (a multiset of `n` points). -/
def SimilarTo (c : Config n) (F : Multiset P) : Prop :=
  ∃ σ, IsSimilarity σ ∧ strongSnapshot c = F.map σ

-- problem: pattern-formation
/-- **Pattern formation**: the robots form a configuration similar to `F`, and stay
similar to it. -/
def FormsPattern (c : ℕ → Config n) (F : Multiset P) : Prop :=
  ∃ T, ∀ t ≥ T, SimilarTo (c t) F

-- problem: universal-pattern-formation
/-- **Universal pattern formation**: an algorithm (a run for every pattern) forms every
pattern of `n` points. -/
def FormsEveryPattern (c : Multiset P → ℕ → Config n) : Prop :=
  ∀ F : Multiset P, Multiset.card F = n → FormsPattern (c F) F

-- problem: pattern-sequences
/-- **Pattern sequences**: the robots form `F 0, F 1, …, F (m-1)` in order, again and
again. -/
def FormsSequence {m : ℕ} (hm : 0 < m) (c : ℕ → Config n) (F : Fin m → Multiset P) : Prop :=
  ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ i, SimilarTo (c (τ i)) (F ⟨i % m, Nat.mod_lt i hm⟩)

-- problem: mutual-visibility
/-- **Mutual visibility**: no collision ever happens, and the robots reach a
configuration in which every robot sees every other (opaque robots). -/
def ReachesMutualVisibility (c : ℕ → Config n) : Prop :=
  (∀ t, Function.Injective (c t)) ∧ ∃ T, ∀ i j, i ≠ j → SeesOpaque (c T) i j

/-- Mutual visibility means no three robots on a line, in the sense that no robot lies
strictly between two others. -/
theorem seesOpaque_all_iff (c : Config n) :
    (∀ i j, i ≠ j → SeesOpaque c i j) ↔
      ∀ i j l, i ≠ j → l ≠ i → l ≠ j → c l ∉ openSegment ℝ (c i) (c j) := by
  simp only [SeesOpaque]
  exact ⟨fun h i j l hij hli hlj => h i j hij l hli hlj,
    fun h i j hij l hli hlj => h i j l hij hli hlj⟩

-- problem: ring-deployment
/-- **Uniform deployment on a ring** of length `L`: the robots stop at positions
`x₀ + i·L/n`, one robot at each. -/
def DeploysUniformly (L : ℝ) (c : ℕ → Fin n → AddCircle L) : Prop :=
  ∃ (T : ℕ) (x₀ : AddCircle L) (σ : Fin n ≃ Fin n), (∀ t ≥ T, c t = c T) ∧
    ∀ i, c T (σ i) = x₀ + (((i : ℕ) : ℝ) * (L / n) : ℝ)

-- problem: separation
/-- **Separation**: the robots of each colour class end up in their own region of an
allowed kind (`Shape`: points, parallel lines, concentric semicircles, …), the regions
pairwise disjoint. -/
def Separates {m : ℕ} (col : Fin n → Fin m) (Shape : Set (Set P)) (c : ℕ → Config n) : Prop :=
  ∃ (T : ℕ) (R : Fin m → Set P), (∀ j, R j ∈ Shape) ∧ Pairwise (fun j j' => Disjoint (R j) (R j')) ∧
    ∀ i, c T i ∈ R (col i)

-- problem: k-grouping
/-- **k-grouping**: the robots occupy exactly `k` distinct points, and stay. -/
def FormsGroups (k : ℕ) (c : ℕ → Config n) : Prop :=
  ∃ T, (Finset.univ.image (c T)).card = k ∧ ∀ t ≥ T, c t = c T

theorem formsGroups_one_iff_gathers [NeZero n] (c : ℕ → Config n) :
    FormsGroups 1 c → GathersPlane c := by
  rintro ⟨T, hcard, hstay⟩
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hcard
  refine ⟨T, p, fun t ht i => ?_⟩
  rw [hstay t ht]
  have : c T i ∈ Finset.univ.image (c T) := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [hp] at this
  exact Finset.mem_singleton.1 this

-- problem: near-gathering
/-- **Near-gathering** with visibility radius `V`: no collision ever, and eventually
every robot sees all others. -/
def NearGathers (V : ℝ) (c : ℕ → Config n) : Prop :=
  (∀ t, Function.Injective (c t)) ∧ ∃ T, ∀ i j, dist (c T i) (c T j) ≤ V

-- problem: leader-election-plane
/-- **Leader election in the plane**: each robot decides from its own snapshot whether
it is the leader, and exactly one robot decides yes. -/
def ElectsPlaneLeader (decide : Fin n → Prop) : Prop := ∃! i, decide i

-- problem: flocking
/-- **Flocking**: the robots keep a formation (up to translation) while following a
leader's trajectory `ℓ`, with offsets `F i`. -/
def Flocks (c : ℕ → Config n) (ℓ : ℕ → P) (F : Fin n → P) : Prop :=
  ∃ T, ∀ t ≥ T, ∀ i, c t i = ℓ t + F i

-- problem: circle-formation
/-- **Circle formation**: the robots reach distinct points of one circle, and stay. -/
def FormsCircle (c : ℕ → Config n) : Prop :=
  ∃ (T : ℕ) (o : P) (r : ℝ), 0 < r ∧ Function.Injective (c T) ∧
    (∀ i, dist (c T i) o = r) ∧ ∀ t ≥ T, c t = c T

/-- The `i`-th vertex of the regular `n`-gon with centre `o`, radius `r`, turned by `θ`. -/
noncomputable def ngonVertex (o : P) (r θ : ℝ) (i : Fin n) : P :=
  o + !₂[r * Real.cos (θ + 2 * Real.pi * i / n), r * Real.sin (θ + 2 * Real.pi * i / n)]

-- problem: uniform-circle-formation
/-- **Uniform circle formation**: the robots reach the vertices of a regular `n`-gon (in
any position and size), one robot per vertex, and stay. -/
def FormsRegularPolygon (c : ℕ → Config n) : Prop :=
  ∃ (T : ℕ) (o : P) (r θ : ℝ) (σ : Fin n ≃ Fin n), 0 < r ∧
    (∀ i, c T (σ i) = ngonVertex o r θ i) ∧ ∀ t ≥ T, c t = c T

-- problem: partitioning-plane
/-- **Partitioning**: with `k` dividing `n`, the robots form `k` groups of exactly `n / k`
robots, each gathered at its own given point of `Q`, and stay. -/
def Partitions (Q : Finset P) (c : ℕ → Config n) : Prop :=
  ∃ T, (∀ i, c T i ∈ Q) ∧ (∀ q ∈ Q, (Finset.univ.filter fun i => c T i = q).card = n / Q.card) ∧
    ∀ t ≥ T, c t = c T

end MobilityMatters.Specs
