module

public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.PodRule

@[expose] public section

/-!
# Design of a serialised one-axis rule with a batch certificate for every odd non-vertical pattern

Hub task 6924 (proof design for `pond_cert`, hub task 1757).  The rule is **our own (repaired)
program in the spirit of Algorithm Pond** ([Flocchini2008Arbitrary] §5.2, pp. 425-434), *not* the
printed one: Algorithm Pond as written has no batch certificate (findings (1)-(3) of 27 Nov 2026
on task 1757: its symmetry break is not the first move, `CloseToDestination` changes the target on
a detour, and `FixOutermosts` creates frames in the middle of a leg).

**Idea.**  Similarity allows rotations ([Flocchini2008Arbitrary] p. 416: "translation, rotation,
scaling, or flipping"; `Specs.IsSimilarity`).  So the pattern `F` is first replaced by a rotated
copy `G = nf F` whose points have pairwise distinct ordinates, the bottom point strictly left of the
top point.  The robots then take the right *heights* by vertical moves and afterwards the right
*abscissae* by horizontal moves.  No path meets another robot, and no nearest robot is chosen.

**The rule** (`pondDest`), for the set `S` of positions; `X = S.erase u` for the mover `u`; classes
in this order (`pondKind`):

0. `Matched`: the heights are distinct and in the ratios of `G`.  With `T` the top and `B` the
   bottom robot, frame: origin `B`, unit `T 1 - B 1`, orientation the side of `T`.  First `T` moves
   horizontally to its place, then all the others do (one joint batch).
1. `IsAnchor S T`: `T` is the only top robot, stands beside all others at a horizontal distance at
   least its height over the bottom, and is high enough for the second highest robot.  `LastFix`
   on the heights (`IsFix`), ranks lexicographic in (height, abscissa towards `T`): vertical moves.
2. `Pod.IsQ S u`: `u` is leaving the middle axis; it goes to distance `theta` above all (`qPt`).
3. `IsUp S u`: the top robot without mirror image farthest from the axis goes to `upPt`: the
   corner of the anchored region on its side, at the only height completing matched heights.
4. `Pod.IsBrk S m`: the topmost robot on the middle axis leaves it, to `qPt` if the other robots have
   an even symmetric top row off the axis (`Pod.Bsym`), otherwise to `upPt`; side `kap`, and the local
   East only if `S` is mirror-symmetric (the symmetry break).
5. `IsSide S u`: no robot on the axis, all top robots paired: the top robot on the side `kap` farthest
   from the axis goes to `upPt`.

`pondGood`: distinct positions, not mirror-symmetric (`kap ≠ 0`).

**The three open items of task 1757.**  (B iv) class 2 recognises the breaking robot at every
interior point of its leg (at most one robot can be `IsQ`).  (D) disappears.  (E) there is no endgame
trigger: `Matched` reads heights only, and on a leg to `upPt` the mover reaches the only height that
completes matched heights (`yUp`) exactly at the end of the leg.  `Cert` needs no change.

**Tests** (not a proof; the parameters are in the notes of task 6924): exact arithmetic, every real
point of every single-mover leg, both East bits; the joint batch of class 0 at sampled stops.  All
starts of 3 robots on a 5 × 5 grid (5 patterns), all starts of 5 robots on a 4 × 4 grid up to
translation (3 patterns), and starts with coincidences and near symmetries for 3 to 9 robots: no
failure.  Four rules with one safeguard removed are all refuted by the same test.

**Limits of the tests.**  The tested rule is a Python program; the Lean rule `pondDest` was
transcribed from it by hand, so the tests support the Lean obligations only indirectly.  The final
joint batch of class 0 (all robots but the top one move horizontally at the same time) was tested at
sampled stops only.  Only odd numbers of robots and patterns without repeated points were tested, and
the obligations 3 to 10 assume both (`Odd n`, `F.Nodup`).  `F.Nodup` is needed: a pattern with a
repeated point can satisfy `IsNF`, e.g. `{(0,0), (0,0), (1,1)}`, and no configuration of distinct
positions is similar to it.

**Import closure**: 62 files, over the general budget of 60 (`Cert.lean` alone is 60); allowed for this
file by the coordinator's ruling of 24 Dec 2026 on task 6924.

| Source | Lean name | Status |
| --- | --- | --- |
| own program, in the spirit of [Flocchini2008Arbitrary] §5.2, pp. 425-434 | `pondDest`, `pondGood`, `pondMeasure` | DEFINED |
| patterns up to rotation, [Flocchini2008Arbitrary] p. 416 | `NormalFormObl` | STATED here; PROVED as `normalFormObl` in `PondNormalForm.lean` |
| no common origin and unit, [Flocchini2008Arbitrary] §5 | `EquivariantObl` | STATED here; PROVED as `equivariantObl` in `PondEquivariant.lean` |
| `Cert.agree` | `AgreeObl` | STATED here; PROVED as `agreeObl` in `PondAgreeFinal.lean` |
| `Cert.final` | `FinalObl` | STATED here; PROVED as `finalObl` in `PondAgreeFinal.lean` |
| `Cert.keep`, `Cert.next`, one class each | `PhaseObl 0`, …, `PhaseObl 5` | STATED here; PROVED as `phaseObl_zero`, …, `phaseObl_five` in `PondMatched`, `PondAnchored`, `PondLeaving`, `PondUp`, `PondBrk` |
| `Cert.start` (replaces GetUnbalanced, p. 425) | `StartObl` | STATED here; PROVED as `startObl` in `PondStart.lean` |
| odd non-vertical patterns have at least three points | `three_le_card` | PROVED |
| the classes are exhausted by `0, …, 5` | `pondKind_le` | PROVED |
| the statement of `pond_cert` from the obligations | `pond_cert_of_obligations` | PROVED (CONDITIONAL: `PondObligations`) |
| two points at equal height and distance from an axis are equal or mirror images | `pondDesign_eq_or_mir` | PROVED |
| the `IsKap` witness is unique | `pondDesign_IsKap_unique` | PROVED |
| no robot on the middle axis without a class 4 robot | `pondDesign_noAxis` | PROVED |

**Flat list of the proof tasks** (independent of each other; all over `PodRule` and this file):
1. `NormalFormObl`: `(x, y) ↦ (x - m y, y + m x)` for `m` outside a finite set, then `flipEast` if
   needed.
2. `EquivariantObl`: the image lemmas of `PodRule` (`ax_img`, `theta_img`, `rk_img`, …) and
   uniqueness of each mover, as `Pod.podDest_equivariant`.
3. `AgreeObl`: as `Pod.pod_agree`; `kap` changes sign under `flipEast` and is not `0`.
4. `FinalObl`: classes 1 to 5 always have a robot to move; a fixed class 0 is `G` up to
   translation, scaling and `flipEast`.
5. `PhaseObl 0` (horizontal batches), 6. `PhaseObl 1` (as `Pod.lf_move`, lexicographic ranks),
7. `PhaseObl 2` (as `Pod.pod_keep_Q`), 8. `PhaseObl 3` and `PhaseObl 5` (the leg to `upPt`),
9. `PhaseObl 4` (the legs of 7 and 8 from the axis).
10. `StartObl`: as `Pod.pod_start`; the only place where the argument needs that the number of robots
   is odd (a symmetric start has a robot on the axis).
-/

namespace MobilityMatters.Survey.PatternFormation.OneAxisAPF

open Classical MobilityMatters.Plane

namespace PondDesign

open Pod

/-! ## The pattern in normal form -/

/-- The abscissa of the point of `G` with exactly `i` points below it. -/
noncomputable def abF (G : Multiset P) (i : ℕ) : ℝ :=
  if h : ∃ q, q ∈ G ∧ (G.filter (fun v => v 1 < q 1)).card = i then (choose h) 0 else 0

/-- `G` is a normal form of `F`: similar to `F`, pairwise distinct ordinates, the bottom point
strictly left of the top point. -/
def IsNF (F G : Multiset P) : Prop :=
  (∃ ρ, Specs.IsSimilarity ρ ∧ G = F.map ρ) ∧ (∀ p ∈ G, ∀ q ∈ G, p 1 = q 1 → p = q) ∧
    abF G 0 < abF G (G.card - 1)

/-- The chosen normal form of `F` (a function of `F` only, so common to all robots). -/
noncomputable def nf (F : Multiset P) : Multiset P := if h : ∃ G, IsNF F G then choose h else F

/-- The relative height of the point of rank `i`: `0` at the bottom, `1` at the top. -/
noncomputable def ratY (G : Multiset P) (i : ℕ) : ℝ :=
  (fy G i - fy G 0) / (fy G (G.card - 1) - fy G 0)

/-- The abscissa of the point of rank `i` from the bottom point, in units of the pattern height. -/
noncomputable def ratX (G : Multiset P) (i : ℕ) : ℝ :=
  (abF G i - abF G 0) / (fy G (G.card - 1) - fy G 0)

/-- The height of rank `i` between the bottom and the top robot of `S`. -/
noncomputable def tH (G : Multiset P) (S : Finset P) (i : ℕ) : ℝ :=
  yB S + ratY G i * (yT S - yB S)

/-! ## Sides -/

/-- `u` has no mirror image in `X` for the axis `x = a`, and is the highest such robot, farthest
from the axis among ties. -/
def IsKap (a : ℝ) (X : Finset P) (u : P) : Prop :=
  u ∈ X ∧ mir a u ∉ X ∧ ∀ v ∈ X, mir a v ∉ X →
    v 1 < u 1 ∨ (v 1 = u 1 ∧ |v 0 - a| ≤ |u 0 - a|)

/-- The canonical side of `X` for the axis `x = a`: `1` (East), `-1` (West), and `0` if `X` is
mirror-symmetric. -/
noncomputable def kap (a : ℝ) (X : Finset P) : ℝ :=
  if h : ∃ u, IsKap a X u then (if a < (choose h) 0 then 1 else -1) else 0

/-- The side of the abscissa `x` for the axis `x = a`; on the axis the canonical side of `X`, and
the local East if `X` is symmetric. -/
noncomputable def side (a : ℝ) (X : Finset P) (x : ℝ) : ℝ :=
  if a < x then 1 else if x < a then -1 else if kap a X = 0 then 1 else kap a X

/-! ## The classes -/

/-- `T` is the only top robot. -/
def IsTopU (S : Finset P) (T : P) : Prop := T ∈ S ∧ ∀ v ∈ S, v ≠ T → v 1 < T 1

/-- `B` is the only bottom robot. -/
def IsBotU (S : Finset P) (B : P) : Prop := B ∈ S ∧ ∀ v ∈ S, v ≠ B → B 1 < v 1

/-- Class 0: the heights are distinct and in the ratios of the pattern. -/
def Matched (G : Multiset P) (S : Finset P) : Prop :=
  (∀ p ∈ S, ∀ q ∈ S, p 1 = q 1 → p = q) ∧ ∀ p ∈ S, p 1 = tH G S (rk S p)

/-- Class 0: the place of the robot of rank `i` in the frame of the bottom robot `B` and the
top robot `T`. -/
noncomputable def xPlace (G : Multiset P) (S : Finset P) (T B : P) (i : ℕ) : ℝ :=
  B 0 + side (B 0) S (T 0) * ratX G i * (T 1 - B 1)

/-- Class 1: `T` is the only top robot, stands beside the others at a horizontal distance at least
its height over the bottom, and is high enough for the second highest robot. -/
def IsAnchor (G : Multiset P) (S : Finset P) (T : P) : Prop :=
  IsTopU S T ∧
    yT (S.erase T) - yB (S.erase T) ≤ ratY G (G.card - 2) * (T 1 - yB (S.erase T)) ∧
    (xR (S.erase T) + (T 1 - yB (S.erase T)) ≤ T 0 ∨
      T 0 ≤ xL (S.erase T) - (T 1 - yB (S.erase T)))

/-- The side on which the anchor `T` stands. -/
noncomputable def anchorSide (S : Finset P) (T : P) : ℝ := if ax (S.erase T) < T 0 then 1 else -1

/-- The rank by height, ties ordered towards the side `σ`. -/
noncomputable def lexRk (S : Finset P) (σ : ℝ) (p : P) : ℕ :=
  (S.filter (fun q => q 1 < p 1 ∨ (q 1 = p 1 ∧ σ * q 0 < σ * p 0))).card

/-- The order by height, ties ordered towards the side `σ`. -/
def lexLe (σ : ℝ) (p q : P) : Prop := p 1 < q 1 ∨ (p 1 = q 1 ∧ σ * p 0 ≤ σ * q 0)

/-- Class 1, the target height of `p`. -/
noncomputable def hT (G : Multiset P) (S : Finset P) (σ : ℝ) (p : P) : ℝ := tH G S (lexRk S σ p)

/-- Class 1, the mover: the highest robot below its target height, else the lowest robot above
its target height. -/
def IsFix (G : Multiset P) (S : Finset P) (σ : ℝ) (r : P) : Prop :=
  r ∈ S ∧ ((r 1 < hT G S σ r ∧ ∀ v ∈ S, v 1 < hT G S σ v → lexLe σ v r) ∨
    ((∀ v ∈ S, hT G S σ v ≤ v 1) ∧ hT G S σ r < r 1 ∧ ∀ v ∈ S, hT G S σ v < v 1 → lexLe σ r v))

/-- Class 3: the top robot without mirror image farthest from the middle axis. -/
def IsUp (S : Finset P) (u : P) : Prop :=
  u ∈ top S ∧ mir (ax S) u ∉ S ∧
    ∀ v ∈ top S, mir (ax S) v ∉ S → |v 0 - ax S| ≤ |u 0 - ax S|

/-- Class 5: the top robot on the canonical side farthest from the middle axis. -/
def IsSide (S : Finset P) (u : P) : Prop :=
  kap (ax S) S ≠ 0 ∧ u ∈ top S ∧ (ax S < u 0 ↔ 0 < kap (ax S) S) ∧
    ∀ v ∈ top S, (ax S < v 0 ↔ 0 < kap (ax S) S) → |v 0 - ax S| ≤ |u 0 - ax S|

/-! ## The targets -/

/-- The only height above `X` that completes the heights of `X` to those of the pattern, if they
can be completed (one width above `X` if `X` is horizontal). -/
noncomputable def yUp (G : Multiset P) (X : Finset P) : ℝ :=
  if yB X < yT X then yB X + (yT X - yB X) / ratY G (G.card - 2) else yT X + wd X

/-- The corner of the anchored region over the other robots `X` on the side `σ`. -/
noncomputable def upPt (G : Multiset P) (X : Finset P) (σ : ℝ) : P :=
  pt (if 0 < σ then xR X + (yUp G X - yB X) else xL X - (yUp G X - yB X)) (yUp G X)

/-- The point at distance `theta` from the middle axis on the side `σ`, above all robots. -/
noncomputable def qPt (S : Finset P) (u : P) (σ : ℝ) : P :=
  pt (ax S + σ * theta (ax S) (S.erase u)) (ystar S u)

/-- The side of `x` for the middle axis of `S`. -/
noncomputable def axSide (S : Finset P) (x : ℝ) : ℝ := side (ax S) S x

/-! ## The rule -/

/-- The mover and its target in the classes 1 to 5 (one robot moves). -/
noncomputable def pondMove (G : Multiset P) (S : Finset P) : Option (P × P) :=
  if h : ∃ T, IsAnchor G S T then
    if h2 : ∃ r, IsFix G S (anchorSide S (choose h)) r then
      some (choose h2, pt ((choose h2) 0) (hT G S (anchorSide S (choose h)) (choose h2)))
    else none
  else if h : ∃ u, IsQ S u then
    some (choose h, qPt S (choose h) (axSide S ((choose h) 0)))
  else if h : ∃ u, IsUp S u then
    some (choose h, upPt G (S.erase (choose h)) (axSide S ((choose h) 0)))
  else if h : ∃ m, IsBrk S m then
    some (choose h, if Bsym (ax S) (S.erase (choose h)) then
      qPt S (choose h) (axSide S ((choose h) 0))
      else upPt G (S.erase (choose h)) (axSide S ((choose h) 0)))
  else if h : ∃ u, IsSide S u then
    some (choose h, upPt G (S.erase (choose h)) (kap (ax S) S))
  else none

/-- The destinations in class 0: the top robot first, then all the others. -/
noncomputable def matchDest (G : Multiset P) (S : Finset P) (T B p : P) : P :=
  if T 0 ≠ xPlace G S T B (G.card - 1) then
    if p = T then pt (xPlace G S T B (G.card - 1)) (T 1) else p
  else pt (xPlace G S T B (rk S p)) (p 1)

/-- The destination for a pattern in normal form. -/
noncomputable def destNF (G : Multiset P) (S : Finset P) (p : P) : P :=
  if Matched G S then
    if h : (∃ T, IsTopU S T) ∧ ∃ B, IsBotU S B then
      matchDest G S (choose h.1) (choose h.2) p
    else p
  else match pondMove G S with
    | some ut => if p = ut.1 then ut.2 else p
    | none => p

/-- **The rule**, in East-agreeing coordinates. -/
noncomputable def pondDest (F : Multiset P) (S : Finset P) (p : P) : P := destNF (nf F) S p

/-- The global target of robot `i` for the East bit `b` (`tgt` of `Cert.lean`, before the rule is
known to be equivariant). -/
noncomputable def ptgt {n : ℕ} (F : Multiset P) (c : Fin n → P) (i : Fin n) : Bool → P
  | true => pondDest F (Finset.univ.image c) (c i)
  | false => flipEast (pondDest F ((Finset.univ.image c).image flipEast) (flipEast (c i)))

/-! ## Good configurations, classes and the measure -/

/-- The class of a configuration (see the module docstring). -/
noncomputable def pondKind (G : Multiset P) (S : Finset P) : ℕ :=
  if Matched G S then 0 else if ∃ T, IsAnchor G S T then 1 else if ∃ u, IsQ S u then 2
  else if ∃ u, IsUp S u then 3 else if ∃ m, IsBrk S m then 4 else 5

/-- The good configurations: distinct positions, not mirror-symmetric. -/
def pondGood {n : ℕ} (c : Fin n → P) : Prop :=
  Function.Injective c ∧ kap (ax (Finset.univ.image c)) (Finset.univ.image c) ≠ 0

/-- The robots off their target height in class 1 (`0` without an anchor). -/
noncomputable def offHeight (G : Multiset P) (S : Finset P) : ℕ :=
  if h : ∃ T, IsAnchor G S T then
    (S.filter (fun p => p 1 ≠ hT G S (anchorSide S (choose h)) p)).card else 0

/-- The measure: `0`, `1`, `2` in class 0 (nobody, the others, the top robot must move); `3` plus the
number of misplaced heights in class 1; `n + 4` in the classes 3 and 5, `n + 5` in class 2, `n + 6` in
class 4. -/
noncomputable def pondMeasure (F : Multiset P) {n : ℕ} (c : Fin n → P) : ℕ :=
  if pondKind (nf F) (Finset.univ.image c) = 0 then
    if ∀ i, ptgt F c i true = c i then 0
    else if ∃ i, IsTopU (Finset.univ.image c) (c i) ∧ ptgt F c i true ≠ c i then 2 else 1
  else if pondKind (nf F) (Finset.univ.image c) = 1 then
    3 + offHeight (nf F) (Finset.univ.image c)
  else if pondKind (nf F) (Finset.univ.image c) = 2 then n + 5
  else if pondKind (nf F) (Finset.univ.image c) = 4 then n + 6 else n + 4

/-! ## The obligations -/

/-- **Obligation 1**: every pattern of at least two distinct points has a normal form. -/
def NormalFormObl : Prop := ∀ F : Multiset P, F.Nodup → 2 ≤ F.card → ∃ G, IsNF F G

/-- **Obligation 2**: the rule is equivariant under translations and positive scalings. -/
def EquivariantObl : Prop := ∀ (F : Multiset P) (S : Finset P) (p a : P) (s : ℝ), 0 < s →
  pondDest F (S.image (fun x => s • x + a)) (s • p + a) = s • pondDest F S p + a

/-- **Obligation 3** (`Cert.agree`): on good configurations the target does not depend on the East
bit. -/
def AgreeObl : Prop := ∀ (F : Multiset P) (n : ℕ), F.Nodup → IsNF F (nf F) → 3 ≤ n → Odd n →
  F.card = n → ∀ c : Fin n → P, pondGood c → ∀ i, ptgt F c i false = ptgt F c i true

/-- **Obligation 4** (`Cert.final`): a good configuration in which nobody moves is similar to the
pattern. -/
def FinalObl : Prop := ∀ (F : Multiset P) (n : ℕ), F.Nodup → IsNF F (nf F) → 3 ≤ n → Odd n →
  F.card = n → ∀ c : Fin n → P, pondGood c → (∀ i, ptgt F c i true = c i) → Specs.SimilarTo c F

/-- `c'` is an unfinished intermediate configuration of the batch from `c` (`BatchInter`). -/
def PInter {n : ℕ} (F : Multiset P) (c c' : Fin n → P) : Prop :=
  (∀ i, c' i ∈ segment ℝ (c i) (ptgt F c i true)) ∧ ∃ i, c' i ≠ ptgt F c i true

/-- **Obligations 5 to 9** (`Cert.keep` and `Cert.next` in the class `k`): the batch from a good
configuration of class `k` keeps its targets for both bits, and ends in a good configuration of
smaller measure. -/
def PhaseObl (k : ℕ) : Prop := ∀ (F : Multiset P) (n : ℕ), F.Nodup → IsNF F (nf F) → 3 ≤ n →
  Odd n → F.card = n → ∀ c : Fin n → P, pondGood c → pondKind (nf F) (Finset.univ.image c) = k →
    (∀ c', PInter F c c' → ∀ i b, ptgt F c' i b = ptgt F c i true) ∧
    ((∃ i, ptgt F c i true ≠ c i) → pondGood (fun i => ptgt F c i true) ∧
      pondMeasure F (fun i => ptgt F c i true) < pondMeasure F c)

/-- **Obligation 10** (`Cert.start`): a mirror-symmetric start of an odd number of robots is a
symmetry break by one robot. -/
def StartObl : Prop := ∀ (F : Multiset P) (n : ℕ), F.Nodup → IsNF F (nf F) → 3 ≤ n → Odd n →
  F.card = n → ∀ c : Fin n → P, Function.Injective c → ¬ pondGood c →
    ∃ m, (∀ i, i ≠ m → ∀ b, ptgt F c i b = c i) ∧ ∀ b, ptgt F c m b ≠ c m ∧
      pondGood (Function.update c m (ptgt F c m b)) ∧
      ∀ q ∈ segment ℝ (c m) (ptgt F c m b), q ≠ c m → q ≠ ptgt F c m b →
        pondGood (Function.update c m q) ∧
        ptgt F (Function.update c m q) m true = ptgt F c m b ∧
        ∀ i, i ≠ m → ptgt F (Function.update c m q) i true = c i

/-- All obligations of the design. -/
structure PondObligations : Prop where
  normalForm : NormalFormObl
  equivariant : EquivariantObl
  agree : AgreeObl
  final : FinalObl
  matched : PhaseObl 0
  anchored : PhaseObl 1
  leaving : PhaseObl 2
  up : PhaseObl 3
  brk : PhaseObl 4
  sided : PhaseObl 5
  start : StartObl

/-! ## The assembly -/

/-- An odd pattern that is not on one vertical line has at least three points. -/
theorem three_le_card {F : Multiset P} (hodd : Odd F.card) (hv : ¬ VerticalPattern F) :
    3 ≤ F.card := by
  by_contra h
  have h1 : F.card = 1 := by obtain ⟨k, hk⟩ := hodd; omega
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 h1
  exact hv fun x hx y hy => by rw [Multiset.mem_singleton.1 hx, Multiset.mem_singleton.1 hy]

/-- Every configuration has a class `0, …, 5`. -/
theorem pondKind_le (G : Multiset P) (S : Finset P) : pondKind G S ≤ 5 := by
  unfold pondKind; split_ifs <;> omega

/-- The chosen normal form is one, as soon as one exists. -/
theorem nf_isNF {F : Multiset P} (h : ∃ G, IsNF F G) : IsNF F (nf F) := by
  unfold nf; rw [dite_eq_left h]; exact Classical.choose_spec h

/-- The rule as a `OneAxisRule`. -/
noncomputable def pondRule (h : EquivariantObl) : OneAxisRule := ⟨pondDest, h⟩

/-- `ptgt` is the target `tgt` of `Cert.lean` for the rule. -/
theorem tgt_pondRule (h : EquivariantObl) {n : ℕ} (F : Multiset P) (c : Fin n → P) (i : Fin n)
    (b : Bool) : tgt (pondRule h) F c i b = ptgt F c i b := by cases b <;> rfl

/-- `PInter` is `BatchInter` of `Cert.lean` for the rule. -/
theorem batchInter_pondRule (h : EquivariantObl) {n : ℕ} (F : Multiset P) (c c' : Fin n → P) :
    BatchInter (pondRule h) F c c' ↔ PInter F c c' := by
  simp only [BatchInter, PInter, tgt_pondRule]

/-- The obligations of the six classes together. -/
theorem PondObligations.phase (O : PondObligations) (k : ℕ) (hk : k ≤ 5) : PhaseObl k := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [O.matched, O.anchored, O.leaving, O.up, O.brk, O.sided]

/-- **The assembly**: the obligations give the statement of `pond_cert` (`PondCert.lean`): one rule
with a one-axis batch certificate for every odd pattern of distinct points not on one vertical
line. -/
theorem pond_cert_of_obligations (O : PondObligations) :
    ∃ R : OneAxisRule, ∀ F : Multiset P, F.Nodup → Odd F.card →
      ¬ VerticalPattern F → ∀ n, F.card = n → Nonempty (Cert R F n) := by
  refine ⟨pondRule O.equivariant, fun F hnd hodd hv n hn => ?_⟩
  have h3 : 3 ≤ F.card := three_le_card hodd hv
  have hF : IsNF F (nf F) := nf_isNF (O.normalForm F hnd (by omega))
  have h3n : 3 ≤ n := hn ▸ h3
  have hon : Odd n := hn ▸ hodd
  refine ⟨{
    Good := pondGood
    measure := pondMeasure F
    agree := fun c hG i => ?_
    final := fun c hG hfix => ?_
    keep := fun c hG c' hI i b => ?_
    next := fun c hG hmv => ?_
    start := fun c hc => ?_ }⟩
  · simp only [tgt_pondRule]; exact O.agree F n hnd hF h3n hon hn c hG i
  · simp only [tgt_pondRule] at hfix; exact O.final F n hnd hF h3n hon hn c hG hfix
  · rw [batchInter_pondRule] at hI
    simp only [tgt_pondRule]
    exact (O.phase _ (pondKind_le _ _) F n hnd hF h3n hon hn c hG rfl).1 c' hI i b
  · simp only [tgt_pondRule] at hmv ⊢
    exact (O.phase _ (pondKind_le _ _) F n hnd hF h3n hon hn c hG rfl).2 hmv
  · by_cases hG : pondGood c
    · exact Or.inl hG
    · right
      simp only [tgt_pondRule]
      exact O.start F n hnd hF h3n hon hn c hc hG

/-! ## Shared `IsKap` / middle-axis facts -/

/-- Two points at the same height and at the same distance from the axis `x = a` are the
same point or mirror images of each other. -/
theorem pondDesign_eq_or_mir {a : ℝ} {u v : P} (h1 : u 1 = v 1) (h : |u 0 - a| = |v 0 - a|) :
    u = v ∨ mir a v = u := by
  rcases abs_eq_abs.mp h with h | h
  · exact Or.inl (P_ext (by linarith) h1)
  · exact Or.inr (P_ext (by simp only [mir, pt_apply0]; linarith)
      (by simp only [mir, pt_apply1]; exact h1.symm))

/-- The `IsKap` witness is unique: two robots with no mirror image in `X` for the axis
`x = a`, each highest and farthest from the axis among those, are the same robot. -/
theorem pondDesign_IsKap_unique {a : ℝ} {X : Finset P} {u v : P} (h1 : IsKap a X u)
    (h2 : IsKap a X v) : u = v := by
  obtain ⟨hu, hum, hub⟩ := h1
  obtain ⟨hv, hvm, hvb⟩ := h2
  have e : u 1 = v 1 ∧ |u 0 - a| = |v 0 - a| := by
    rcases hub v hv hvm with h | ⟨h, h'⟩ <;> rcases hvb u hu hum with g | ⟨g, g'⟩
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exact ⟨g, le_antisymm g' h'⟩
  rcases pondDesign_eq_or_mir e.1 e.2 with h | h
  · exact h
  · exact absurd (h ▸ hu) hvm

/-- Without a robot of class 4 (`IsBrk`) no robot is on the middle axis: the highest robot
on the axis would itself be a break robot. -/
theorem pondDesign_noAxis {S : Finset P} (h : ¬ ∃ m, IsBrk S m) : ∀ v ∈ S, v 0 ≠ ax S := by
  intro v hv hv0
  obtain ⟨m, hm, hmax⟩ := (S.filter (fun v => v 0 = ax S)).exists_max_image (fun v => v 1)
    ⟨v, Finset.mem_filter.mpr ⟨hv, hv0⟩⟩
  obtain ⟨hmS, hm0⟩ := Finset.mem_filter.mp hm
  exact h ⟨m, hmS, hm0, fun w hw hw0 => hmax w (Finset.mem_filter.mpr ⟨hw, hw0⟩)⟩

end PondDesign

end MobilityMatters.Survey.PatternFormation.OneAxisAPF
