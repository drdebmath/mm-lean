module

public import MobilityMatters.Techniques.CompleteVisibility.Clocked
public import MobilityMatters.Techniques.CompleteVisibility.Sight

@[expose] public section

/-!
# Two-round FSYNC interior depletion

| Source | Lean declaration | Status |
| --- | --- | --- |
| Sharma2016Complete, pp. 331–332 and 334–338 | `p1Algo` | DEFINED |

The first round uses a small eligible move at each exposed corner. The second round
uses affine coordinates relative to a directed edge and the centroid of the marked
corners to place the remaining robots at distinct points on the boundary.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

/-- A strict supporting functional with a unit gap at every other point. -/
def P1Exposed (S : Set P) (x : P) : Prop :=
  ∃ L : P →ₗ[ℝ] ℝ, ∀ y ∈ S, y ≠ x → 1 ≤ L (y - x)

/-- Other points can be hidden farther out on the same rays. Exclude their pair lines. -/
def P1Clear (S : Set P) (x q : P) : Prop :=
  ∀ a ∈ S, a ≠ x → ∀ b ∈ S, b ≠ x → ∀ r s : ℝ, 1 ≤ r → 1 ≤ s →
    x + r • (a - x) ≠ x + s • (b - x) →
      ¬ Collinear ℝ ({q, x + r • (a - x), x + s • (b - x)} : Set P)

/-- An eligible destination leaves more than two thirds of the convex combination
at the old corner and stays inside the corner's separating strip. -/
def P1Eligible (S : Set P) (x q : P) : Prop :=
  (∃ a ∈ S, ∃ b ∈ S, ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u + v < 1 / 3 ∧
    q = x + u • (a - x) + v • (b - x)) ∧
  (∃ L : P →ₗ[ℝ] ℝ, (∀ y ∈ S, y ≠ x → 1 ≤ L (y - x)) ∧ L (q - x) < 1 / 3) ∧
  P1Clear S x q

/-- Positions visible to a robot, together with its own position, before the frame change. -/
def p1Sight {k : ℕ} (p : Fin k → P) (i : Fin k) : Set P :=
  p '' {j | j = i ∨ SeesOpaque p i j}

/-- The directed edge between two marked corners, exposed by a strict supporting line. -/
def P1Edge (C : Finset P) (a b : P) : Prop :=
  a ∈ C ∧ b ∈ C ∧ a ≠ b ∧ ∃ L : P →ₗ[ℝ] ℝ, L (b - a) = 0 ∧
    ∀ y ∈ C, y ≠ a → y ≠ b → 0 < L (y - a)

/-- One fixed injection from affine coordinate pairs into the first third of an edge. -/
structure P1Code where
  encode : ℝ × ℝ → ℝ
  injective : Function.Injective encode
  bounds : ∀ uv, 0 < encode uv ∧ encode uv < 1 / 3

/-- The outputs allowed by the directed-edge rule. Arbitrary ties between edges are allowed. -/
noncomputable def P1Land (E : P1Code) (C : Finset P) (x q : P) : Prop :=
  ∃ a b : P, ∃ u v : ℝ, P1Edge C a b ∧
    x = a + u • (b - a) + v • (C.centroid ℝ id - a) ∧
    q = a + E.encode (u, v) • (b - a)

/-- The positions a robot can use in the first round: its own position v.own together with the positions recorded in v.seen. The result is a Finset P, so duplicates in the view collapse; it is the local set against which p1Step0 tests P1Eligible for a destination. -/
noncomputable def p1Seen (v : CView 2) : Finset P := by
  classical
  exact insert v.own v.seen

/-- The positions of the robots seen with light 1 in this view: from the pairs in v.othersLights, keep those whose colour is 1 and take their first components. These are the marked corners as this robot sees them, used as the set C of P1Land in the second round; the robot's own light is not consulted here. -/
noncomputable def p1SeenMarked (v : CView 2) : Finset P := by
  classical
  exact (v.othersLights.filter fun z => z.2 = 1).image Prod.fst

/-- The global marked set of a full configuration x: the positions (x i).1 of exactly those indices i whose light (x i).2 is 1. Duplicates collapse, so this is a Finset P of marked positions, not a list of marked robots. It is the set C in P1AfterFirst and the argument of P1Exposed there. -/
noncomputable def p1Marked {k : ℕ} (x : Fin k → P × Fin 2) : Finset P := by
  classical
  exact (Finset.univ.filter fun i => (x i).2 = 1).image fun i => (x i).1

/-- Move the exposed corners, retaining all other positions. -/
noncomputable def p1Step0 (v : CView 2) : P × Fin 2 := by
  classical
  exact if h : ∃ q, P1Eligible (p1Seen v : Set P) v.own q then
    (Classical.choose h, 1)
  else (v.own, 0)

/-- Retain marked corners and land the other robots on directed edges. -/
noncomputable def p1Step1 (E : P1Code) (v : CView 2) : P × Fin 2 := by
  classical
  exact if v.ownLight = some 1 then (v.own, 1)
  else if h : ∃ q, P1Land E (p1SeenMarked v) v.own q then (Classical.choose h, 0)
  else (v.own, 0)

/-- The two-round clocked algorithm built from the edge code E: it uses 2 colours, lasts T = 2 rounds, and starts every robot with light init = 0. At round 0 it applies p1Step0 (move to a P1Eligible destination and mark the corner, or stay unmarked); at every later round it applies p1Step1 E (retain a light-1 corner, or land on a directed edge via P1Land and clear the light, or stay). No hypothesis is imposed on E beyond the P1Code fields. -/
noncomputable def p1Algo (E : P1Code) : ClockedAlgo where
  c := 2
  T := 2
  init := 0
  step t v := if t = 0 then p1Step0 v else p1Step1 E v

/-- Global description of the first round after converting each local destination. -/
def P1Moves {k : ℕ} (p q : Fin k → P) (marked : Fin k → Prop) : Prop :=
  ∀ i, (marked i → P1Eligible (p1Sight p i) (p i) (q i)) ∧
    (¬ marked i → q i = p i) ∧ (marked i ↔ P1Exposed (Set.range p) (p i))

/-- The shifted corners remain exposed and are visible to all unmarked robots. -/
structure P1AfterFirst {k : ℕ} (x : Fin k → P × Fin 2) : Prop where
  injective : Function.Injective (fun i => (x i).1)
  team : 3 ≤ k
  visible : ∀ i j, (x i).2 ≠ 1 → (x j).2 = 1 → SeesOpaque (fun l => (x l).1) i j
  noncollinear : ¬ Collinear ℝ (p1Marked x : Set P)
  exposed : ∀ z ∈ (p1Marked x : Set P), P1Exposed (p1Marked x : Set P) z

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
