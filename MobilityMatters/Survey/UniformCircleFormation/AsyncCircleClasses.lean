module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly
public import MobilityMatters.Plane.SmallestDisk
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the configuration classes of Flocchini et al.

Source: [Flocchini2017Uniform] (arXiv version), §4.1, pp. 19-31.

Definitions for finite sets `S` of points of the plane (the robots' positions in global
coordinates): smallest enclosing disk and circle, `SED/3`, co-radial, Central and Half-disk sets,
angular distances, clockwise and counterclockwise angle sequences, periods, analogy and strong
analogy classes, concordance, footprints, external and internal points, main and occupied
sectors, relocations and the principal relocation, Ready, Waiting, Valid and Invalid sets,
movable classes, targets and the point-target correspondence, satisfied, improvable, locked and
unlocking classes. `IsSED`, `center` and `radius` are in
`Plane/SmallestDisk.lean`. The propositions of §4.1 are proved where they are used (subtasks of #732).

Readings (each checked against the text and the later uses):
* `β_i = α_{n-1-i}` (`betaSeq` is the reverse of `alphaSeq`): the printed `β_i = α_{n-i}` would
  give `β_0 = α_0`, so every point would be a midpoint (p. 23).
* Half-disk includes collinear sets (some open half-plane bounded by a line through the centre is
  empty): §3.4 (p. 10) and the first case of procedure Half-disk (p. 36) treat them as Half-disk,
  although the definition on p. 20 says "exactly one".
* Main sectors are arcs between clockwise-consecutive points around the centre of `SED(S)` (also
  for `S \ {x}` in "reachable").
* The point-target correspondence is a predicate (`IsTargetMap`); its uniqueness (Remark 4.1.13)
  is a statement for the subtasks, and `target` reads a chosen one.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 SED, SEC, SED/3, Central, Co-radial, Half-disk | `IsSED`, `center`, `radius`, `IsCentral`, `IsCoRadial`, `IsHalfDisk` | DEFINITION |
| §4.1 angle sequences, periods, analogy | `alphaSeq`, `betaSeq`, `mu`, `period`, `analogyClass`, `strongClass`, `IsDoubleBiangular` | DEFINITION |
| §4.1 concordance, axes of symmetry | `Concordant`, `concordanceClass`, `IsAxis`, `OnSomeAxis` | DEFINITION |
| §4.1 footprints, sectors, relocations, well occupied | `foot`, `antiFoot`, `extPts`, `intPts`, `SameSector`, `IsRelocation`, `principalReloc`, `WellOccupied` | DEFINITION |
| §4.1 Valid (Ready, Waiting), Invalid, movable | `IsReady`, `IsWaiting`, `IsValid`, `IsInvalid`, `IsMovable` | DEFINITION |
| §4.1 targets, correspondence (pp. 25-26) | `IsTargetMap`, `target` | DEFINITION |
| §4.1 satisfied, improvable, locked, unlocking | `Satisfied`, `IsImprovable`, `IsLocked`, `IsUnlocking` | DEFINITION |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

noncomputable section

/-! ## Coordinates and smallest enclosing disk -/

/-- The cross product of two vectors of the plane. -/
def cross (u v : P) : ℝ := u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0

/-- The dot product of two vectors of the plane. -/
def dot (u v : P) : ℝ := u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1

/-- `x` lies on `SEC(S)`. -/
def OnSEC (S : Finset P) (x : P) : Prop := dist x (center S) = radius S

/-- `x` lies in `SED/3(S)` (closed). -/
def InSED3 (S : Finset P) (x : P) : Prop := dist x (center S) ≤ radius S / 3

/-- `x` lies in the interior of `SED/3(S)`. -/
def InInt3 (S : Finset P) (x : P) : Prop := dist x (center S) < radius S / 3

/-- `x` lies on `SEC/3(S)`. -/
def OnSEC3 (S : Finset P) (x : P) : Prop := dist x (center S) = radius S / 3

/-- The point of `SEC(S)` antipodal to the direction of `x`. -/
def antipode (S : Finset P) (x : P) : P := center S - (x - center S)

/-- Two points on `SEC(S)` are antipodal. -/
def Antipodal (S : Finset P) (x y : P) : Prop :=
  OnSEC S x ∧ OnSEC S y ∧ x - center S = -(y - center S)

/-! ## Centrality, co-radiality, Half-disk -/

/-- `x` and `y` are distinct and lie on the same ray from the centre of `SED(S)`. -/
def CoRadialWith (S : Finset P) (x y : P) : Prop :=
  x ≠ y ∧ SameRay ℝ (x - center S) (y - center S)

/-- `x` is a co-radial point of `S`. -/
def IsCoRadialPt (S : Finset P) (x : P) : Prop := ∃ y ∈ S, CoRadialWith S x y

/-- **Central**: a point of `S` is the centre of `SED(S)`. -/
def IsCentral (S : Finset P) : Prop := center S ∈ S

/-- **Co-radial**: `S` has co-radial points (a Central set with two points is Co-radial). -/
def IsCoRadial (S : Finset P) : Prop := ∃ x ∈ S, IsCoRadialPt S x

/-- `v` spans a **principal line** of `S`: the open half-plane on the left of the line through the
centre with direction `v` contains no point of `S`. -/
def IsPrincipalDir (S : Finset P) (v : P) : Prop :=
  v ≠ 0 ∧ ∀ x ∈ S, cross v (x - center S) ≤ 0

/-- **Half-disk**: all of `S` lies in a closed half-disk of `SED(S)` (collinear sets included,
as §3.4 p. 10 and procedure Half-disk p. 36 require). -/
def IsHalfDisk (S : Finset P) : Prop := ∃ v, IsPrincipalDir S v

/-! ## Angles, angle sequences, periods, analogy -/

/-- The angular distance `θ(a, b)` around the centre of `SED(S)`. -/
def theta (S : Finset P) (a b : P) : ℝ := EuclideanGeometry.angle a (center S) b

/-- The argument of `x` seen from `c`. -/
def argAt (c x : P) : ℝ := Complex.arg ⟨(x - c).ofLp 0, (x - c).ofLp 1⟩

/-- The clockwise angle from `x` to `y` around `c`, in `[0, 2π)`. -/
def cw (c x y : P) : ℝ := toIcoMod Real.two_pi_pos 0 (argAt c x - argAt c y)

/-- The next point of `S` clockwise after `x`. -/
def cwNext (S : Finset P) (x : P) : P :=
  if h : (S.erase x).Nonempty then
    Classical.choose (Finset.exists_min_image (S.erase x) (cw (center S) x) h)
  else x

/-- The `i`-th point of `S` clockwise from `x` (`x` itself for `i = 0`). -/
def cwSeq (S : Finset P) (x : P) (i : ℕ) : P := (cwNext S)^[i] x

/-- The clockwise angle sequence `α^(x)` induced by `x`. -/
def alphaSeq (S : Finset P) (x : P) : List ℝ :=
  List.ofFn fun i : Fin S.card => theta S (cwSeq S x i) (cwSeq S x (i + 1))

/-- The counterclockwise angle sequence `β^(x)`: `β_i = α_{n-1-i}` (the reading under which
`β_0` is the angle to the counterclockwise neighbour, as the definition of midpoints needs). -/
def betaSeq (S : Finset P) (x : P) : List ℝ := (alphaSeq S x).reverse

/-- The angle sequence `μ^(x)` induced by `x`: the lexicographically smaller of `α^(x)`, `β^(x)`. -/
def mu (S : Finset P) (x : P) : List ℝ := min (alphaSeq S x) (betaSeq S x)

/-- The lexicographically smallest clockwise angle sequence `α` of `S`. -/
def alphaMin (S : Finset P) : List ℝ :=
  if h : S.Nonempty then (S.image (alphaSeq S)).min' (h.image _) else []

/-- The lexicographically smallest counterclockwise angle sequence `β` of `S`. -/
def betaMin (S : Finset P) : List ℝ :=
  if h : S.Nonempty then (S.image (betaSeq S)).min' (h.image _) else []

/-- The **period**: the number of distinct clockwise angle sequences. -/
def period (S : Finset P) : ℕ := (S.image (alphaSeq S)).card

/-- **Equiangular**: `S` has exactly one distinct clockwise angle sequence, that is, `period S = 1`. -/
def IsEquiangular (S : Finset P) : Prop := period S = 1
/-- **Biangular**: `S` has exactly two distinct clockwise angle sequences, that is, `period S = 2`. -/
def IsBiangular (S : Finset P) : Prop := period S = 2
/-- **Periodic**: `S` has more than two distinct clockwise angle sequences but fewer than `S.card`, that is, `2 < period S ∧ period S < S.card`. -/
def IsPeriodic (S : Finset P) : Prop := 2 < period S ∧ period S < S.card
/-- **Aperiodic**: every point of `S` induces a distinct clockwise angle sequence, that is, `period S = S.card`. -/
def IsAperiodic (S : Finset P) : Prop := period S = S.card
/-- **Uniperiodic**: `S` is periodic and its lexicographically smallest clockwise angle sequence `alphaMin S` differs from its lexicographically smallest counterclockwise angle sequence `betaMin S`. -/
def IsUniPeriodic (S : Finset P) : Prop := IsPeriodic S ∧ alphaMin S ≠ betaMin S
/-- **Biperiodic**: `S` is periodic and its lexicographically smallest clockwise angle sequence `alphaMin S` equals its lexicographically smallest counterclockwise angle sequence `betaMin S`. -/
def IsBiPeriodic (S : Finset P) : Prop := IsPeriodic S ∧ alphaMin S = betaMin S
/-- **Uniaperiodic**: `S` is aperiodic and its lexicographically smallest clockwise angle sequence `alphaMin S` differs from its lexicographically smallest counterclockwise angle sequence `betaMin S`. -/
def IsUniAperiodic (S : Finset P) : Prop := IsAperiodic S ∧ alphaMin S ≠ betaMin S
/-- **Biaperiodic**: `S` is aperiodic and its lexicographically smallest clockwise angle sequence `alphaMin S` equals its lexicographically smallest counterclockwise angle sequence `betaMin S`. -/
def IsBiAperiodic (S : Finset P) : Prop := IsAperiodic S ∧ alphaMin S = betaMin S

/-- The analogy class of `x` in `S`. -/
def analogyClass (S : Finset P) (x : P) : Finset P := S.filter fun y => mu S y = mu S x

/-- `C` is an analogy class of `S`. -/
def IsAnalogyClass (S C : Finset P) : Prop := ∃ x ∈ S, C = analogyClass S x

/-- The strong analogy class of `x` in `S`. -/
def strongClass (S : Finset P) (x : P) : Finset P := S.filter fun y => alphaSeq S y = alphaSeq S x

/-- The number of analogy classes of `S`. -/
def numClasses (S : Finset P) : ℕ := (S.image (mu S)).card

/-- **Double-biangular**: Bi-periodic of period 4 with exactly two analogy classes. -/
def IsDoubleBiangular (S : Finset P) : Prop :=
  IsBiPeriodic S ∧ period S = 4 ∧ numClasses S = 2

/-- Among the analogy classes satisfying `Q`, the one whose points induce the lexicographically
smallest angle sequence (empty if there is none). -/
def pickClass (S : Finset P) (Q : Finset P → Prop) : Finset P :=
  if h : (S.filter fun x => Q (analogyClass S x)).Nonempty then
    S.filter fun y => mu S y = ((S.filter fun x => Q (analogyClass S x)).image (mu S)).min'
      (h.image _)
  else ∅

/-! ## Symmetry and concordance -/

/-- The reflection of `x` in the line through `c` with direction `v`. -/
def reflect (c v x : P) : P := c + (2 * dot (x - c) v / dot v v) • v - (x - c)

/-- `v` spans an axis of symmetry of `S` (axes pass through the centre of `SED(S)`). -/
def IsAxis (S : Finset P) (v : P) : Prop := v ≠ 0 ∧ S.image (reflect (center S) v) = S

/-- `S` has an axis of symmetry. -/
def HasAxis (S : Finset P) : Prop := ∃ v, IsAxis S v

/-- `x` lies on the line through `c` with direction `v`. -/
def OnLine (c v x : P) : Prop := cross v (x - c) = 0

/-- `x` lies on some axis of symmetry of `S`. -/
def OnSomeAxis (S : Finset P) (x : P) : Prop := ∃ v, IsAxis S v ∧ OnLine (center S) v x

/-- `x` and `y` are **concordant** in `S`: their angular distance is `2kπ/n` and the sector they
define holds `k + 1` points (either clockwise arc may be taken: the two readings agree). -/
def Concordant (S : Finset P) (x y : P) : Prop :=
  ∃ k : ℕ,
    (cw (center S) x y = 2 * k * Real.pi / S.card ∧
      (S.filter fun z => cw (center S) x z ≤ cw (center S) x y).card = k + 1) ∨
    (cw (center S) y x = 2 * k * Real.pi / S.card ∧
      (S.filter fun z => cw (center S) y z ≤ cw (center S) y x).card = k + 1)

/-- The concordance class of `x` in `S`. -/
def concordanceClass (S : Finset P) (x : P) : Finset P := S.filter (Concordant S x)

/-- `C` is a concordance class of `S`. -/
def IsConcordanceClass (S C : Finset P) : Prop := ∃ x ∈ S, C = concordanceClass S x

/-! ## Footprints, external and internal points, sectors, relocations -/

/-- The footprint `F(x)`: the point of `SEC(S)` co-radial with `x`. -/
def foot (S : Finset P) (x : P) : P :=
  center S + (radius S / dist x (center S)) • (x - center S)

/-- The anti-footprint `F'(x)`: the point of `SEC/3(S)` co-radial with `x`. -/
def antiFoot (S : Finset P) (x : P) : P :=
  center S + (radius S / 3 / dist x (center S)) • (x - center S)

/-- The footprint set `F(S)`. -/
def footSet (S : Finset P) : Finset P := S.image (foot S)

/-- The external points `E(S) = S ∩ SEC(S)`. -/
def extPts (S : Finset P) : Finset P := S.filter (OnSEC S)

/-- The internal points `I(S) = S \ E(S)`. -/
def intPts (S : Finset P) : Finset P := S.filter fun x => ¬ OnSEC S x

/-- `x` and `y` are consecutive points of `S`. -/
def Consecutive (S : Finset P) (x y : P) : Prop := x ≠ y ∧ (cwNext S x = y ∨ cwNext S y = x)

/-- `x` and `y` lie in the interior of the same main sector of `E` around `c`. -/
def SameSector (c : P) (E : Finset P) (x y : P) : Prop :=
  (∀ e ∈ E, cw c x y < cw c x e) ∨ (∀ e ∈ E, cw c y x < cw c y e)

/-- The point `q` is **reachable** by `x ∈ S`: same main sector of `S \ {x}`. -/
def Reachable (S : Finset P) (x q : P) : Prop := SameSector (center S) (S.erase x) x q

/-- `x` is a **midpoint** in `T`: `α_0^(x) = β_0^(x)`. -/
def IsMidpointIn (T : Finset P) (x : P) : Prop := (alphaSeq T x).headI = (betaSeq T x).headI

/-- `f` maps every internal point of `S` injectively into `SEC(S)`, inside its occupied sector. -/
def IsRelocationMap (S : Finset P) (f : P → P) : Prop :=
  Set.InjOn f (intPts S : Set P) ∧
    ∀ x ∈ intPts S, OnSEC S (f x) ∧ SameSector (center S) (extPts S) x (f x)

/-- `R` is a **relocation** of `I(S)`. -/
def IsRelocation (S R : Finset P) : Prop :=
  ∃ f, IsRelocationMap S f ∧ R = (intPts S).image f

/-- The **principal relocation**: every point is a midpoint in `E(S) ∪ R`. -/
def IsPrincipalRelocation (S R : Finset P) : Prop :=
  IsRelocation S R ∧ ∀ x ∈ R, IsMidpointIn (extPts S ∪ R) x

/-- The principal relocation of `I(S)` (empty if none). -/
def principalReloc (S : Finset P) : Finset P :=
  if h : ∃ R, IsPrincipalRelocation S R then Classical.choose h else ∅

/-- **Well occupied**: some relocation of `I(S)` is an analogy class of `E(S) ∪ R`. -/
def WellOccupied (S : Finset P) : Prop :=
  ∃ R, IsRelocation S R ∧ IsAnalogyClass (extPts S ∪ R) R

/-! ## Valid, Invalid, movable -/

/-- **Ready**. -/
def IsReady (S : Finset P) : Prop := (∀ x ∈ S, OnSEC S x ∨ InSED3 S x) ∧ WellOccupied S

/-- **Waiting**. -/
def IsWaiting (S : Finset P) : Prop :=
  (∀ x ∈ S, ¬ InInt3 S x) ∧ ∀ x ∈ intPts S, ∀ y ∈ intPts S, mu S x = mu S y

/-- **Valid**. -/
def IsValid (S : Finset P) : Prop :=
  5 ≤ S.card ∧ ¬ IsCoRadial S ∧ ¬ IsHalfDisk S ∧ (IsReady S ∨ IsWaiting S)

/-- **Invalid**. -/
def IsInvalid (S : Finset P) : Prop :=
  5 ≤ S.card ∧ ¬ IsCoRadial S ∧ ¬ IsHalfDisk S ∧ ¬ IsValid S

/-- A **movable** analogy class: `C ≠ S` and `SED(S) = SED(S \ C)`. -/
def IsMovable (S C : Finset P) : Prop :=
  IsAnalogyClass S C ∧ C ≠ S ∧ center (S \ C) = center S ∧ radius (S \ C) = radius S

/-! ## Regular polygons, targets -/

/-- The `i`-th vertex of the regular `n`-gon with centre `o`, radius `ρ` and phase `φ`. -/
def polyVertex (o : P) (ρ φ : ℝ) (n i : ℕ) : P :=
  o + !₂[ρ * Real.cos (φ + 2 * Real.pi * i / n), ρ * Real.sin (φ + 2 * Real.pi * i / n)]

/-- `g` is a bijection of `A` onto `B` that preserves the clockwise order. -/
def IsOrderIso (A B : Finset P) (g : P → P) : Prop :=
  Set.BijOn g (A : Set P) (B : Set P) ∧ ∀ x ∈ A, g (cwNext A x) = cwNext B (g x)

/-- The set `S'` of the target definition: `E(S) ∪ P` if `S` is Ready, `F(S)` otherwise. -/
def primeSet (S : Finset P) : Finset P :=
  if IsReady S then extPts S ∪ principalReloc S else footSet S

/-- The concordance classes of `T` of greatest weight. -/
def heaviestClasses (T : Finset P) (wt : Finset P → ℕ) : Finset (Finset P) :=
  (T.image (concordanceClass T)).filter fun C => ∀ D ∈ T.image (concordanceClass T), wt D ≤ wt C

/-- The candidate classes of the first case (no axis, not Ready). -/
def pool1 (T : Finset P) : Finset (Finset P) :=
  let H := heaviestClasses T Finset.card
  let H' := H.filter fun C => ∃ A, IsMovable T A ∧ Disjoint A C ∧
    ∃ R, IsRelocation ((T \ A) ∪ A.image (antiFoot T)) R ∧ IsConcordanceClass ((T \ A) ∪ R) (C ∪ R)
  if H'.Nonempty then H' else H

/-- The candidate classes of the second case (no axis, Ready). -/
def pool2 (S T : Finset P) : Finset (Finset P) :=
  let H := heaviestClasses T fun C => (C ∩ extPts S).card
  let H' := H.filter fun C => ∃ R, IsRelocation S R ∧
    IsConcordanceClass (extPts S ∪ R) ((extPts S ∩ C) ∪ R)
  if H'.Nonempty then H' else H

/-- `C` is the class of the pool containing the points of lexicographically smallest angle sequence. -/
def ChosenClass (T : Finset P) (pool : Finset (Finset P)) (C : Finset P) : Prop :=
  C ∈ pool ∧ ∃ x ∈ C, ∀ D ∈ pool, ∀ y ∈ D, mu T x ≤ mu T y

/-- The distance of `x` from the line through `c` with direction `v`, up to the factor `‖v‖`. -/
def lineDist (c v x : P) : ℝ := |cross v (x - c)|

/-- `τ` is a **point-target correspondence** of the Valid set `S` (§4.1, pp. 25-26). -/
def IsTargetMap (S : Finset P) (τ : P → P) : Prop :=
  ∃ (σ : P → P) (φ : ℝ) (τ' : P → P),
    let c := center S
    let T := primeSet S
    let Tg := (Finset.range S.card).image (polyVertex c (radius S) φ S.card)
    IsOrderIso S T σ ∧ (∀ x ∈ extPts S, σ x = x) ∧ IsOrderIso T Tg τ' ∧
    (∀ x ∈ S, τ x = τ' (σ x)) ∧
    ((¬ HasAxis T ∧ ¬ IsReady S ∧ ∃ C, ChosenClass T (pool1 T) C ∧ ∀ x ∈ C, τ' x = x) ∨
     (¬ HasAxis T ∧ IsReady S ∧ ∃ C, ChosenClass T (pool2 S T) C ∧
        ∀ x ∈ C ∩ extPts S, τ' x = x) ∨
     (HasAxis T ∧ (∃ x ∈ T, OnSomeAxis T x) ∧ ∀ x ∈ T, OnSomeAxis T x → τ' x = x) ∨
     (HasAxis T ∧ (¬ ∃ x ∈ T, OnSomeAxis T x) ∧ ∃ v, IsAxis T v ∧
        Tg.image (reflect c v) = Tg ∧ (∀ t ∈ Tg, ¬ OnLine c v t) ∧
        ∀ x ∈ T, (∀ y ∈ T, lineDist c v x ≤ lineDist c v y) →
          τ' x ∈ Tg.filter (fun t => ∀ u ∈ Tg, lineDist c v t ≤ lineDist c v u) ∧
          ∀ t ∈ Tg.filter (fun t => ∀ u ∈ Tg, lineDist c v t ≤ lineDist c v u),
            dist x (τ' x) ≤ dist x t))

/-- The target of `x` in `S`. -/
def target (S : Finset P) (x : P) : P :=
  if h : ∃ τ, IsTargetMap S τ then Classical.choose h x else x

/-! ## Satisfied, improvable, locked, unlocking -/

/-- `x` is **satisfied**: its footprint is its target. -/
def Satisfied (S : Finset P) (x : P) : Prop := foot S x = target S x

/-- An **improvable** analogy class. -/
def IsImprovable (S C : Finset P) : Prop :=
  IsMovable S C ∧ (∃ x ∈ C, ¬ Satisfied S x) ∧ ∀ x ∈ C, Reachable S x (target S x)

/-- **Locked**: more than one analogy class and none improvable. -/
def IsLocked (S : Finset P) : Prop := 1 < numClasses S ∧ ¬ ∃ C, IsImprovable S C

/-- An **unlocking** analogy class. -/
def IsUnlocking (S C : Finset P) : Prop :=
  IsLocked S ∧ IsMovable S C ∧
    ∃ x ∈ C, ∃ y ∈ S, Consecutive S x y ∧ ¬ IsMovable S (analogyClass S y)

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
