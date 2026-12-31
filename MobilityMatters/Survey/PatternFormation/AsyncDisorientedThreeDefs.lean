module

public import MobilityMatters.Survey.PatternFormation.AsyncDisorientedChoice

@[expose] public section

/-!
# Pattern formation without agreement: three robots, the target sets (split of hub task 1744)

Definitions only.  The frame-free target sets `threeT F S x` of the three-robot rule designed in
the hub task 1744 notes (lane 2, 3 Dec 2026; approved by the coordinator on 4 Dec 2026), after
[Cicerone2019Asynchronous] Thm 2 (§6 p.11-12) with the rotation along a circle replaced by
straight moves.  At most one robot moves in a good configuration; the others have their own
position as only target.

Notation for a robot at `x` that sees the two others at `p` and `q`.  `aF ≤ bF ≤ cF` are the
sides of the pattern `F`.

* **Types of `F`.** I: `0 < aF`, `bF < cF` (strictly longest side, collinear `F` included);
  II/III: `0 < aF`, `bF = cF` (isosceles with legs at least the base; III equilateral);
  IV: `aF = 0` (a double point `{A, B, B}`).
* **Types I and IV** (`ruleI`), with `κ = kap F ∈ (0, 1/2]` and `K = {c - b ≥ κ a}`:
  - `InKpq κ x p q` (`pq` strictly longest, `x` in the convex region `Kpq`): `x` moves to a
    nearest point of `Cand F p q` (the points `t` with `{p, q, t}` similar to `F` and `pq` a
    longest side); the adversary chooses between tied nearest points;
  - `E1`: not in `K`, `pq` the unique shortest side, height of `x` over `pq` below `2|pq|`:
    `x` moves perpendicular to `pq`, away from it, to height `2|pq|` (`e1Target`);
  - `E2`: as `E1` with height at least `2|pq|`: `x` moves parallel to `pq`, towards the nearer
    of `p`, `q`, to the point with `||tp| - |tq|| = κ|pq|` (`e2Targets`; both sides if tied);
  - `E3`: not in `K`, isosceles with legs shorter than the base `pq`: the apex moves along the
    axis towards `pq` until its legs are `|pq|/(1+κ)` (`rayTargets`).
* **Types II and III** (`ruleII`): `pq` strictly longest: `x` moves to a nearest point of
  `Cand F p q`; isosceles with legs longer than the base `pq`: the apex moves along the axis
  until legs/base is `cF/aF` (`rayTargets`).
* Two robots at one point, or a snapshot that is not `{x, p, q}`: stay.

`ThreeCert F` is `SetCert (threeT F) F 3` (`AsyncDisorientedManySet.lean`) written out, so that
the pieces need not import that stub file.

| Statement | Lean name | Status |
| --- | --- | --- |
| a snapshot that is not `{x, p, q}` gives `{x}` | `threeT_of_not_shape` | PROVED |
-/

namespace MobilityMatters.Survey.PatternFormation.AsyncDisorientedRule.Three

open MobilityMatters.Plane

/-- The pattern's points in some fixed order (by choice; the pattern is never moved). -/
noncomputable def fpt (F : Multiset P) (i : ℕ) : P := F.toList.getD i 0

/-- The three distances of the pattern. -/
noncomputable def fd01 (F : Multiset P) : ℝ := dist (fpt F 0) (fpt F 1)
/-- The distance between the pattern points `fpt F 0` and `fpt F 2`. -/
noncomputable def fd02 (F : Multiset P) : ℝ := dist (fpt F 0) (fpt F 2)
/-- The distance between the pattern points `fpt F 1` and `fpt F 2`. -/
noncomputable def fd12 (F : Multiset P) : ℝ := dist (fpt F 1) (fpt F 2)

/-- Shortest, longest and middle side of the pattern. -/
noncomputable def aF (F : Multiset P) : ℝ := min (min (fd01 F) (fd02 F)) (fd12 F)
/-- The longest side of the pattern `F`: the maximum of the three distances `fd01 F`, `fd02 F` and `fd12 F`. -/
noncomputable def cF (F : Multiset P) : ℝ := max (max (fd01 F) (fd02 F)) (fd12 F)
/-- The middle side of the pattern `F`: the sum of the three distances `fd01 F`, `fd02 F` and `fd12 F` minus the shortest side `aF F` and the longest side `cF F`. -/
noncomputable def bF (F : Multiset P) : ℝ := fd01 F + fd02 F + fd12 F - aF F - cF F

/-- Types II and III: no double point, the two longest sides equal. -/
def IsTypeII (F : Multiset P) : Prop := 0 < aF F ∧ bF F = cF F

/-- The constant `κ` of the region `K = {c - b ≥ κ a}` (types I and IV). -/
noncomputable def kap (F : Multiset P) : ℝ :=
  if 0 < aF F then min (1 / 2) ((cF F - bF F) / aF F) else 1 / 2

/-- The ratio legs/base of an isosceles pattern (types II and III). -/
noncomputable def rho (F : Multiset P) : ℝ := cF F / aF F

/-- `x` lies in the convex region `Kpq` of the side `pq`: `|xq| + κ|xp| ≤ |pq|` and
`|xp| + κ|xq| ≤ |pq|` (that is `c - b ≥ κ a` with `pq` the longest side). -/
def InKpq (κ : ℝ) (x p q : P) : Prop :=
  dist x q + κ * dist x p ≤ dist p q ∧ dist x p + κ * dist x q ≤ dist p q

/-- The shape of the triangle `x p q` lies in `K`. -/
def KShape (κ : ℝ) (x p q : P) : Prop := InKpq κ x p q ∨ InKpq κ p x q ∨ InKpq κ q x p

/-- The candidate final positions of the robot opposite `pq`: `{p, q, t}` is similar to `F`
and `pq` is a longest side. -/
def Cand (F : Multiset P) (p q : P) : Set P :=
  {t | MobilityMatters.Specs.SimilarTo ![p, q, t] F ∧ dist t p ≤ dist p q ∧ dist t q ≤ dist p q}

/-- The points of `A` nearest to `x`. -/
def nearest (A : Set P) (x : P) : Set P := {t | t ∈ A ∧ ∀ t' ∈ A, dist x t ≤ dist x t'}

/-- The foot of the perpendicular from `x` to the line `pq`. -/
noncomputable def foot (x p q : P) : P :=
  p + (inner ℝ (x - p) (q - p) / ‖q - p‖ ^ 2) • (q - p)

/-- The height of `x` over the line `pq`. -/
noncomputable def height (x p q : P) : ℝ := dist x (foot x p q)

/-- `E1`: away from the line `pq`, perpendicular to it, to height `2|pq|`. -/
noncomputable def e1Target (x p q : P) : P :=
  foot x p q + (2 * dist p q / height x p q) • (x - foot x p q)

/-- `E2`: parallel to `pq`, towards the nearer of `p`, `q`, to `||tp| - |tq|| = κ|pq|`. -/
def e2Targets (κ : ℝ) (x p q : P) : Set P :=
  {t | ∃ s : ℝ, t = x + s • (q - p) ∧
    ((dist x q ≤ dist x p ∧ dist t p - dist t q = κ * dist p q) ∨
      (dist x p ≤ dist x q ∧ dist t q - dist t p = κ * dist p q))}

/-- Along the ray from the midpoint of `pq` through `x`, to the point at distance `ℓ` from `p`
(and from `q`). -/
def rayTargets (ℓ : ℝ) (x p q : P) : Set P :=
  {t | ∃ s : ℝ, 0 < s ∧ t = midpoint ℝ p q + s • (x - midpoint ℝ p q) ∧ dist t p = ℓ}

/-- `E1` (not in `K`, `pq` the unique shortest side, low). -/
def E1 (κ : ℝ) (x p q : P) : Prop :=
  ¬ KShape κ x p q ∧ dist p q < dist x p ∧ dist p q < dist x q ∧ height x p q < 2 * dist p q

/-- `E2` (not in `K`, `pq` the unique shortest side, high). -/
def E2 (κ : ℝ) (x p q : P) : Prop :=
  ¬ KShape κ x p q ∧ dist p q < dist x p ∧ dist p q < dist x q ∧ 2 * dist p q ≤ height x p q

/-- `E3` (not in `K`, isosceles with apex `x` and legs shorter than the base `pq`). -/
def E3 (κ : ℝ) (x p q : P) : Prop :=
  ¬ KShape κ x p q ∧ dist x p = dist x q ∧ dist x p < dist p q

open Classical in
/-- The rule for patterns of types I and IV. -/
noncomputable def ruleI (F : Multiset P) (x p q : P) : Set P :=
  if InKpq (kap F) x p q then nearest (Cand F p q) x
  else if E1 (kap F) x p q then {e1Target x p q}
  else if E2 (kap F) x p q then e2Targets (kap F) x p q
  else if E3 (kap F) x p q then rayTargets (dist p q / (1 + kap F)) x p q
  else {x}

/-- `pq` is strictly the longest side (the open lens). -/
def Lens (x p q : P) : Prop := dist x p < dist p q ∧ dist x q < dist p q

/-- Isosceles with apex `x` and legs longer than the base `pq`. -/
def Apex (x p q : P) : Prop := dist x p = dist x q ∧ dist p q < dist x p

open Classical in
/-- The rule for patterns of types II and III. -/
noncomputable def ruleII (F : Multiset P) (x p q : P) : Set P :=
  if Lens x p q then nearest (Cand F p q) x
  else if Apex x p q then rayTargets (rho F * dist p q) x p q
  else {x}

open Classical in
/-- The target set of a robot at `x` that sees the others at `p` and `q`. -/
noncomputable def Rule (F : Multiset P) (x p q : P) : Set P :=
  if x = p ∨ x = q ∨ p = q then {x}
  else if IsTypeII F then ruleII F x p q
  else ruleI F x p q

/-- **The target sets** of the three-robot rule: the snapshot `S` (with multiplicities) and the
robot's own position `x`. -/
def threeT (F S : Multiset P) (x : P) : Set P :=
  {t | (∃ p q : P, S = {x, p, q} ∧ t ∈ Rule F x p q) ∨
    ((¬ ∃ p q : P, S = {x, p, q}) ∧ t = x)}

/-- `SetCert (threeT F) F 3` written out (`AsyncDisorientedManySet.lean`). -/
structure ThreeCert (F : Multiset P) where
  Good : Config 3 → Prop
  measure : Config 3 → ℕ
  start : ∀ c : Config 3, Function.Injective c → IsLeaderConfig c → Good c
  stay : ∀ c, Good c → ∀ i, c i ∈ threeT F (strongSnapshot c) (c i) →
    threeT F (strongSnapshot c) (c i) = {c i}
  final : ∀ c, Good c → (∀ i, threeT F (strongSnapshot c) (c i) = {c i}) →
    MobilityMatters.Specs.SimilarTo c F
  single : ∀ c, Good c → ∀ m, c m ∉ threeT F (strongSnapshot c) (c m) → ∀ j, j ≠ m →
    threeT F (strongSnapshot c) (c j) = {c j}
  keep : ∀ c, Good c → ∀ m, c m ∉ threeT F (strongSnapshot c) (c m) →
    ∀ g ∈ threeT F (strongSnapshot c) (c m), ∀ z ∈ segment ℝ (c m) g, z ≠ c m → z ≠ g →
      threeT F (strongSnapshot (Function.update c m z)) z = {g} ∧
        ∀ j, j ≠ m → threeT F (strongSnapshot (Function.update c m z)) (c j) = {c j}
  next : ∀ c, Good c → ∀ m, c m ∉ threeT F (strongSnapshot c) (c m) →
    ∀ g ∈ threeT F (strongSnapshot c) (c m),
      Good (Function.update c m g) ∧ measure (Function.update c m g) < measure c

/-- A snapshot that is not `{x, p, q}` gives the robot its own position as only target. -/
theorem threeT_of_not_shape (F S : Multiset P) (x : P) (h : ¬ ∃ p q : P, S = {x, p, q}) :
    threeT F S x = {x} := by
  ext t
  simp only [threeT, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro (⟨p, q, hS, -⟩ | ⟨-, ht⟩)
    · exact absurd ⟨p, q, hS⟩ h
    · exact ht
  · intro ht
    exact Or.inr ⟨h, ht⟩

end MobilityMatters.Survey.PatternFormation.AsyncDisorientedRule.Three
