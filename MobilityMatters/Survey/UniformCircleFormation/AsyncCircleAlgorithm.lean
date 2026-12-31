module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleClasses

@[expose] public section

/-!
# Uniform circle formation in ASYNC: Algorithm UCF, parametric in walkers, finish set and
critical points

Source: [Flocchini2017Uniform] (arXiv version), §4.2, pp. 32-37, and the walker and finish-set
definitions of §4.1, pp. 29-30. This file also holds the Regular and Pre-regular sets (§4.1
p. 19, procedure Pre-regular p. 35) and procedure Cautious Move (§4.2.1, pp. 33-34); the modules
`AsyncPreRegular` and `AsyncCautiousMove` only re-export it (merged to keep import closures small).

`cautiousDest S M C toSEC x` is the destination of the robot at `x` executing Cautious Move with
moving set `M`, input critical points `C` and direction `SEC` (`toSEC = true`) or `SEC/3`. The path
of a robot is its ray from the centre of `SED`; the pseudo-code's "points collinear with `c` and
`(0, 0)`" is read as this ray (the endpoint `d` is "`P ∩ SEC`", one point). Final, transposed and
intermediate critical points are added as in the text; the loop of the pseudo-code selects the
critical point nearest to the robot among those strictly nearer to the endpoint.

Readings of the Pre-regular definition: the printed definition (p. 19) does not say that the edges
holding two points alternate with the empty ones; read literally it accepts every regular
heptagon, and a heptagon with one vertex moved to an edge midpoint violates Observation 5.2.6
(Lean counterexamples in the notes of #750). §5.2 (p. 40) states that a Pre-regular `S` has even
`n`, and the companion and matching-vertex arguments use one alternating set of edges, so a
supporting polygon carries a marking `p` (`IsMarkedSupporting`): `|S|` even, the edges `2j + p`
hold two points each, the edges `2j + p + 1` have empty relative interiors, and matching vertices
use marked edges only.

Readings of the finish set: each choice the text calls unique (the point antipodal to `r''`, the
antipodal relocation `R'` of the Bi-aperiodic case, the correspondence of Proposition 4.1.20) is
taken only when it is unique (`∃!`), otherwise the default of the text (`R`, or staying) is used.
Uniqueness under the hypotheses of the text is Propositions 4.1.18 and 4.1.20; the `∃!` guard
makes the finish rule commute with similarities by construction. `stdFinish S x = x` off the
internal points.

`genDest W Fs Cr S x` is the set of global destinations that Algorithm UCF allows to the robot at
`x` when the robots stand at `S`, with the walker rule `W`, the finish rule `Fs` and the input
critical points `Cr S` of the cautious moves (§5.2 chooses these case by case and only
existentially: they are a parameter). The n = 5 algorithm of §5.4 (pp. 73-74) plugs in other
walker and finish rules. Choices the text leaves to the robot (a point of `SEC/3` for Central, the
side of a lateral move) are sets; the robot's own frame picks one. In the second case of
Half-disk every principal ray without a robot in `SED/3` sends its robot (§3.4: both rays are
resolved). If a procedure gives a robot no destination, it stays (`orStay`).

`GenSpec target W Fs Cr` says that the local rule `target`, read in any similarity frame, picks a
destination of `genDest` (as `TriSpec` in `AsyncTriangleSpec`).

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 Regular | `IsRegular` | DEFINITION |
| §4.1 Pre-regular, supporting polygon (with marking) | `EdgePair`, `EdgeEmpty`, `IsMarkedSupporting`, `IsSupporting`, `IsPreRegular` | DEFINITION |
| §4.1 matching vertex, procedure Pre-regular | `matchDest` | DEFINITION |
| §4.2.1 Procedure Cautious Move | `OnRay`, `pathCritical`, `cautiousDest` | DEFINITION |
| §4.2 Algorithm UCF and its procedures | `genStep`, `genDest`, `centralDest`, `halfDiskDest`, `coRadialDest`, `readyDest`, `waitingDest`, `moveAllToSEC`, `walkersToSEC3`, `selectC` | DEFINITION |
| §4.2 the rule uses only the local view | `GenSpec` | DEFINITION |
| §4.1 walkers (p. 29) | `walkersOnSEC`, `stdWalker` | DEFINITION |
| §4.1 tentative finish set, finish set, correspondence (pp. 29-30) | `tentativeFinish`, `finishSet`, `IsFinishCorr`, `stdFinish` | DEFINITION |
| §4.1 finish set, locked/unlocking override (p. 30; pp. 15, 29, 68, Prop. 4.1.18) | `FinishOverride` | DEVIATION: the printed rule overrides whenever `S' = E(S) ∪ R` is locked and `R` unlocking; here also only when `n ≤ 5`, `R` differs from the target image, or some point of `R` is unsatisfied in `S'`. Without the guard Lemma 5.3.11 (pp. 67-68) fails: six points at 0°, 105°, 180°, 240°, 255°, 270° (hub #984/#990, coordinator ruling of 23 Nov 2026) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

noncomputable section

/-! ## Regular and Pre-regular sets (§4.1 p. 19, procedure Pre-regular p. 35, §5.2) -/

/-- **Regular**: the points of `S` are the vertices of a regular `|S|`-gon. -/
def IsRegular (S : Finset P) : Prop :=
  ∃ (o : P) (ρ φ : ℝ), 0 < ρ ∧ S = (Finset.range S.card).image (polyVertex o ρ φ S.card)

/-- Edge `j` of the polygon `(o, ρ, φ)` with `|S|` vertices holds exactly two points of `S`. -/
def EdgePair (S : Finset P) (o : P) (ρ φ : ℝ) (j : ℕ) : Prop :=
  (S.filter fun x => x ∈ segment ℝ (polyVertex o ρ φ S.card j)
    (polyVertex o ρ φ S.card (j + 1))).card = 2

/-- The relative interior of edge `j` holds no point of `S`. -/
def EdgeEmpty (S : Finset P) (o : P) (ρ φ : ℝ) (j : ℕ) : Prop :=
  ∀ x ∈ S, x ∉ openSegment ℝ (polyVertex o ρ φ S.card j) (polyVertex o ρ φ S.card (j + 1))

/-- `(o, ρ, φ)` is a supporting polygon of `S` with **marking** `p`: `|S|` is even, every edge
`2j + p` (a marked edge) holds exactly two points of `S` and the relative interior of every edge
`2j + p + 1` holds none (§4.1, p. 19, as used in §5.2, p. 40: "n must be even", companions are the
two points of a marked edge). -/
def IsMarkedSupporting (S : Finset P) (o : P) (ρ φ : ℝ) (p : ℕ) : Prop :=
  0 < ρ ∧ Even S.card ∧
    ∀ j : ℕ, EdgePair S o ρ φ (2 * j + p) ∧ EdgeEmpty S o ρ φ (2 * j + p + 1)

/-- `(o, ρ, φ)` is a **supporting polygon** of `S`: of each pair of adjacent edges, one holds
exactly two points of `S` and the other's relative interior holds none, the two kinds of edges
alternating consistently around the polygon (§4.1, p. 19; §5.2, p. 40). -/
def IsSupporting (S : Finset P) (o : P) (ρ φ : ℝ) : Prop := ∃ p, IsMarkedSupporting S o ρ φ p

/-- **Pre-regular**. -/
def IsPreRegular (S : Finset P) : Prop := 0 < S.card ∧ ∃ o ρ φ, IsSupporting S o ρ φ

/-- The **matching vertices** of `x`: an endpoint `v` of a marked edge of a supporting polygon
holding `x` (and its companion), with no other point of `S` on the segment `vx`. -/
def matchDest (S : Finset P) (x : P) : Set P :=
  {v | ∃ (o : P) (ρ φ : ℝ) (p j : ℕ), IsMarkedSupporting S o ρ φ p ∧
    x ∈ segment ℝ (polyVertex o ρ φ S.card (2 * j + p))
      (polyVertex o ρ φ S.card (2 * j + p + 1)) ∧
    (v = polyVertex o ρ φ S.card (2 * j + p) ∨ v = polyVertex o ρ φ S.card (2 * j + p + 1)) ∧
    ∀ y ∈ S, y ∈ segment ℝ v x → y = x}

/-! ## Procedure Cautious Move (§4.2.1, pp. 33-34) -/

/-- `y` lies on the ray from `c` through `x`. -/
def OnRay (c x y : P) : Prop := ∃ t : ℝ, 0 ≤ t ∧ y = c + t • (x - c)

/-- The critical points on the path of the robot at `x`: the endpoint `d`, the input points on
the path and their transposed copies, then all midpoints of pairs (§4.2.1, p. 34). -/
def pathCritical (S C : Finset P) (d x : P) : Finset P :=
  let c := center S
  let C1 := (insert d (C ∪ C.image fun q => c + (dist q c / dist x c) • (x - c))).filter (OnRay c x)
  C1 ∪ Finset.image₂ (midpoint ℝ) C1 C1

/-- **Procedure Cautious Move** `(S, M, C, dir)` for the robot at `x` (§4.2.1, p. 34):
`toSEC = true` moves `M` radially to `SEC`, `false` to `SEC/3`. Only the robots of `M` farthest
from the endpoints of their paths move, to the next critical point. -/
def cautiousDest (S M C : Finset P) (toSEC : Bool) (x : P) : Set P :=
  if x ∈ M then
    let c := center S
    let d := if toSEC then foot S x else antiFoot S x
    if (if toSEC then ∀ y ∈ M, dist x c ≤ dist y c else ∀ y ∈ M, dist y c ≤ dist x c) then
      let cand := (insert d (pathCritical S C d x)).filter fun q => dist q d < dist x d
      if cand.Nonempty then {q | q ∈ cand ∧ ∀ q' ∈ cand, dist x q ≤ dist x q'} else {d}
    else {x}
  else {x}

/-- A **walker rule**: the set of walkers of a Valid and Waiting configuration. -/
abbrev WalkerRule := Finset P → Finset P

/-- A **finish rule**: for a Valid and Ready configuration `S` and an internal point `x`, the
point of `SEC(S)` on the finish line corresponding to `x`. -/
abbrev FinishRule := Finset P → P → P

/-- A **critical-point rule**: the input critical points of the cautious move of `S` (§5.2 gives
them case by case and only existentially, so they are a parameter). -/
abbrev CritRule := Finset P → Finset P

/-- A destination set, or staying put if it is empty. -/
def orStay (A : Set P) (x : P) : Set P := if A.Nonempty then A else {x}

/-- The points of `SEC/3(S)` at angular distance `γ` from `x`. -/
def turnPts (S : Finset P) (x : P) (γ : ℝ) : Set P := {y | OnSEC3 S y ∧ theta S x y = γ}

/-! ## Central, Half-disk, Co-radial -/

/-- **Procedure Central**: the robot at the centre moves to a point of `SEC/3` co-radial with no
other robot. -/
def centralDest (S : Finset P) (x : P) : Set P :=
  if x = center S then
    {y | OnSEC3 S y ∧ ∀ z ∈ S, z ≠ x → ¬ SameRay ℝ (y - center S) (z - center S)}
  else {x}

/-- The points of `S` on the principal ray of sign `s` of the principal line `v`. -/
def rayPts (S : Finset P) (v : P) (s : ℝ) : Finset P :=
  S.filter fun z => cross v (z - center S) = 0 ∧ 0 < s * dot v (z - center S)

/-- `x` is a point of `A` closest to the centre of `SED(S)`. -/
def ClosestIn (S A : Finset P) (x : P) : Prop :=
  x ∈ A ∧ ∀ w ∈ A, dist x (center S) ≤ dist w (center S)

/-- First case of Half-disk: all robots collinear and a principal ray with fewer than three. -/
def HalfCaseA (S : Finset P) (v : P) : Prop :=
  (∀ z ∈ S, cross v (z - center S) = 0) ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (rayPts S v s).card < 3

/-- Second case of Half-disk: a principal ray meets `SED/3` in no robot. -/
def HalfCaseB (S : Finset P) (v : P) : Prop :=
  ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ z ∈ rayPts S v s, ¬ InSED3 S z

/-- **Procedure Half-disk** (p. 36) for principal direction `v`: the moves it gives to `x`. Every
principal ray satisfying the case condition sends its robot (§3.4: both rays are resolved). -/
def halfDiskMoves (S : Finset P) (v x : P) : Set P :=
  if HalfCaseA S v then
    {y | ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (rayPts S v s).card < 3 ∧ ClosestIn S (rayPts S v (-s)) x ∧
      if InSED3 S x then y ∈ turnPts S x (Real.pi / 3) else y = antiFoot S x}
  else if HalfCaseB S v then
    {y | ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (∀ z ∈ rayPts S v s, ¬ InSED3 S z) ∧
      ∃ e ∈ rayPts S v s, OnSEC S e ∧ x ≠ e ∧
        (∀ z ∈ S, z ≠ e → theta S e x ≤ theta S e z) ∧
        (∀ z ∈ S, z ≠ e → theta S e z = theta S e x → dist x (center S) ≤ dist z (center S)) ∧
        y = antiFoot S e}
  else
    {y | ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ClosestIn S (rayPts S v s) x ∧
      y ∈ turnPts S x (Real.pi / 3) ∧
      (0 < cross v (y - center S) ∨
        (cross v (y - center S) < 0 ∧ ∀ z ∈ S, 0 ≤ cross v (z - center S)))}

/-- Procedure Half-disk for the robot at `x`, over the principal lines of `S`. -/
def halfDiskDest (S : Finset P) (x : P) : Set P :=
  {y | ∃ v, IsPrincipalDir S v ∧ y ∈ halfDiskMoves S v x}

/-- `x` is co-radial and the closest to the centre among the robots co-radial with it. -/
def ClosestCoRadial (S : Finset P) (x : P) : Prop :=
  IsCoRadialPt S x ∧ ∀ y ∈ S, CoRadialWith S x y → dist x (center S) < dist y (center S)

/-- The smallest positive angular distance between two points of `S`. -/
def minGap (S : Finset P) : ℝ :=
  let A := ((S ×ˢ S).image fun q : P × P => theta S q.1 q.2).filter fun a => 0 < a
  if h : A.Nonempty then A.min' h else 0

/-- **Procedure Co-radial** (p. 36). -/
def coRadialDest (S : Finset P) (x : P) : Set P :=
  if ∃ y ∈ S, ¬ IsCoRadialPt S y ∧ InInt3 S y then
    (if ¬ IsCoRadialPt S x ∧ InInt3 S x then {antiFoot S x} else {x})
  else if ∃ y ∈ S, ClosestCoRadial S y ∧ ¬ InSED3 S y then
    (if ClosestCoRadial S x ∧ ¬ InSED3 S x then {antiFoot S x} else {x})
  else if ClosestCoRadial S x then turnPts S x (minGap S / 3) else {x}

/-! ## Move All to SEC, Move Walkers to SEC/3, Valid procedures -/

/-- Some analogy class (under `cls`) of an external point holds every external point and some
internal point; then it is that class (it is unique). -/
def extClass (cls : P → Finset P) (S : Finset P) : Option (Finset P) :=
  if h : ∃ C, (∃ e ∈ extPts S, C = cls e) ∧ extPts S ⊆ C ∧ ∃ y ∈ C, ¬ OnSEC S y then
    some (Classical.choose h)
  else none

/-- The class `C` that **Move All to SEC** sends to `SEC` (p. 35). -/
def selectC (S : Finset P) : Finset P :=
  match (if IsBiangular S then extClass (strongClass S) S else none),
      (if IsDoubleBiangular S then extClass (analogyClass S) S else none) with
  | some C, _ => C
  | none, some C => C
  | none, none => pickClass S fun C => (∃ y ∈ C, ¬ OnSEC S y) ∧
      ∀ z ∈ S, (∃ y ∈ analogyClass S z, ¬ OnSEC S y) → C.card ≤ (analogyClass S z).card

/-- **Procedure Move All to SEC** (p. 35): first the robots inside `SED/3` move radially to
`SEC/3`, then the class `selectC S` moves cautiously to `SEC`. -/
def moveAllToSEC (Cr : CritRule) (S : Finset P) (x : P) : Set P :=
  if ∃ y ∈ S, InInt3 S y then (if InInt3 S x then {antiFoot S x} else {x})
  else cautiousDest S (selectC S) (Cr S) true x

/-- **Procedure Move Walkers to SEC/3** (p. 35). -/
def walkersToSEC3 (W : WalkerRule) (Cr : CritRule) (S : Finset P) (x : P) : Set P :=
  cautiousDest S (W S) (Cr S) false x

/-- **Procedure Valid and Waiting** (p. 36). -/
def waitingDest (W : WalkerRule) (Cr : CritRule) (S : Finset P) (x : P) : Set P :=
  if intPts S ⊆ W S then walkersToSEC3 W Cr S x else moveAllToSEC Cr S x

/-- `x` lies on its finish line. -/
def OnFinishLine (Fs : FinishRule) (S : Finset P) (x : P) : Prop :=
  SameRay ℝ (x - center S) (Fs S x - center S)

/-- The intersection of the finish line of `x` with `SEC/3`. -/
def finishTarget (Fs : FinishRule) (S : Finset P) (x : P) : P := antiFoot S (Fs S x)

/-- The point `finishTarget` is **reachable** by `x`: no other robot is co-radial with a point of
the segment from `x` to it. -/
def ReachesFinish (Fs : FinishRule) (S : Finset P) (x : P) : Prop :=
  ∀ y ∈ segment ℝ x (finishTarget Fs S x), ∀ z ∈ S, z ≠ x →
    ¬ SameRay ℝ (y - center S) (z - center S)

/-- **Procedure Valid and Ready** (p. 36), with Move to Finish Line (p. 35). -/
def readyDest (W : WalkerRule) (Fs : FinishRule) (Cr : CritRule) (S : Finset P) (x : P) : Set P :=
  if ∃ y ∈ S, InInt3 S y then (if InInt3 S x then {antiFoot S x} else {x})
  else if ∃ y ∈ intPts S, ¬ OnFinishLine Fs S y then
    (if x ∈ intPts S ∧ ReachesFinish Fs S x then {finishTarget Fs S x} else {x})
  else waitingDest W Cr S x

/-- **Algorithm UCF** (§4.2, p. 32): the ordered tests and their procedures. -/
def genStep (W : WalkerRule) (Fs : FinishRule) (Cr : CritRule) (S : Finset P) (x : P) : Set P :=
  if IsRegular S then {x}
  else if IsPreRegular S then matchDest S x
  else if IsCentral S then centralDest S x
  else if IsHalfDisk S then halfDiskDest S x
  else if IsCoRadial S then coRadialDest S x
  else if IsValid S ∧ IsReady S then readyDest W Fs Cr S x
  else if IsValid S ∧ IsWaiting S then waitingDest W Cr S x
  else moveAllToSEC Cr S x

/-- The destinations that the algorithm, with walker rule `W`, finish rule `Fs` and critical
points `Cr`, allows to the robot at `x` when the robots stand at `S` (global coordinates). -/
def genDest (W : WalkerRule) (Fs : FinishRule) (Cr : CritRule) (S : Finset P) (x : P) : Set P :=
  orStay (genStep W Fs Cr S x) x

/-- A local rule **realizes** the algorithm: in every similarity frame of the robot at `x`, the
global destination of its view is one that `genDest` allows. -/
def GenSpec (target : View .none → P) (W : WalkerRule) (Fs : FinishRule) (Cr : CritRule) : Prop :=
  ∀ (F : Frame) (S : Finset P) (x : P), x ∈ S →
    F.toGlobal (target ⟨F.toLocal x, S.image F.toLocal⟩) ∈ genDest W Fs Cr S x

/-- A walker rule commutes with similarities on Valid sets. -/
def WalkerEquivariant (W : WalkerRule) : Prop :=
  ∀ (F : Frame) (S : Finset P), IsValid S → W (S.image F.toLocal) = (W S).image F.toLocal

/-- A finish rule commutes with similarities on Valid and Ready sets. -/
def FinishEquivariant (Fs : FinishRule) : Prop :=
  ∀ (F : Frame) (S : Finset P) (x : P), IsValid S → IsReady S → x ∈ S →
    Fs (S.image F.toLocal) (F.toLocal x) = F.toLocal (Fs S x)

/-- A critical-point rule commutes with similarities. -/
def CritEquivariant (Cr : CritRule) : Prop :=
  ∀ (F : Frame) (S : Finset P), Cr (S.image F.toLocal) = (Cr S).image F.toLocal

/-! ## The standard walker and finish rules (n > 5) -/

/-- The walkers `W(S)` of a Valid set all of whose points lie on `SEC` (p. 29). -/
def walkersOnSEC (S : Finset P) : Finset P :=
  if numClasses S ≤ 1 then ∅
  else if ¬ IsLocked S then pickClass S (IsImprovable S)
  else if 5 < S.card then pickClass S fun C => IsUnlocking S C ∧ ∃ x ∈ C, ¬ Satisfied S x
  else pickClass S (IsUnlocking S)

/-- The **standard walkers** `W(S) = {x ∈ S | F(x) ∈ W(F(S))}` (p. 29). -/
def stdWalker : WalkerRule := fun S => S.filter fun x => foot S x ∈ walkersOnSEC (footSet S)

/-- The **tentative finish set** (pp. 29-30). -/
def tentativeFinish (S : Finset P) : Finset P :=
  if ∃ C, IsAnalogyClass (extPts S ∪ principalReloc S) C ∧ principalReloc S ⊂ C then
    principalReloc S
  else if IsRelocation S ((intPts S).image (target S)) then (intPts S).image (target S)
  else principalReloc S

/-- The point of the finish set in the Uni-aperiodic locked case: antipodal to `r''`. -/
def UniFinishPt (S T R : Finset P) (q : P) : Prop :=
  ∃ r ∈ R, ∃ r' ∈ T, ∃ r'' ∈ T, Consecutive T r r' ∧ ¬ IsMovable T (analogyClass T r') ∧
    Consecutive T r' r'' ∧ r'' ≠ r ∧ q = antipode S r''

/-- **Deviation** (hub #984, coordinator ruling of 23 Nov 2026). The locked/unlocking override of
the finish set applies only for `n ≤ 5`, or when the tentative finish set `R` is not the target
image of `I(S)`, or when some point of `R` is not satisfied in `E(S) ∪ R`. The printed rule (p. 30)
has no such condition, but Lemma 5.3.11 (pp. 67-68) relies on a fully satisfied target relocation
being kept, and the rationale (pp. 15, 29, Prop. 4.1.18) is to unlock a class that is not yet
satisfied. Counterexample to the printed rule: six points at 0°, 105°, 180°, 240°, 255°, 270°. -/
def FinishOverride (S R : Finset P) : Prop :=
  S.card ≤ 5 ∨ R ≠ (intPts S).image (target S) ∨ ∃ x ∈ R, ¬ Satisfied (extPts S ∪ R) x

/-- The finish set of `I(S)`, as its points on `SEC(S)` (p. 30), with the guard
`FinishOverride` on the locked/unlocking override (a deviation, see there). -/
def finishSet (S : Finset P) : Finset P :=
  let R := tentativeFinish S
  let T := extPts S ∪ R
  if IsLocked T ∧ IsUnlocking T R ∧ FinishOverride S R then
    if IsUniAperiodic T then
      (if h : ∃! q, UniFinishPt S T R q then {Classical.choose h.exists} else R)
    else
      (if h : ∃! R', IsRelocation S R' ∧ R'.card = 2 ∧
          (∀ x ∈ R', ∀ y ∈ R', x ≠ y → Antipodal S x y) ∧ IsAnalogyClass (extPts S ∪ R') R'
        then Classical.choose h.exists else R)
  else R

/-- `g` is the order-preserving correspondence of `I(S)` onto `Fset` within occupied sectors
(Proposition 4.1.20). -/
def IsFinishCorr (S : Finset P) (g : P → P) (Fset : Finset P) : Prop :=
  IsOrderIso S (extPts S ∪ Fset) (fun x => if x ∈ extPts S then x else g x) ∧
    ∀ x ∈ intPts S, SameSector (center S) (extPts S) x (g x)

/-- The **standard finish rule**: the finish-set point corresponding to `x`, when the
correspondence determines it uniquely (Proposition 4.1.20: for every internal point of a Valid and
Ready set); otherwise (external points, points off `S`) `x` itself. -/
def stdFinish : FinishRule := fun S x =>
  if h : ∃! y, ∃ g, IsFinishCorr S g (finishSet S) ∧ g x = y then Classical.choose h.exists
  else x

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
