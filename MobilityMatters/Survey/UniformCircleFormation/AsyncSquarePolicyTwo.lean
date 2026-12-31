module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareMotion

@[expose] public section

/-!
# Square formation in ASYNC: a cautious policy with carried reservations

This is our own repaired program and invariant, not the printed one. [Mamino2016Square] gives the
nominal moves (§4, pp. 3–4) and leaves the critical points open ("leaving out the tricky details",
p. 4). `SquarePolicy.CautiousPolicy` measured every pending move against the itinerary that
applies now. No rule satisfies it: from `(-1,0), (1,0), (-1/2,0), (1/2,0)` both inner robots can
book an escape upwards, and once one has left the diagonal the itinerary sends the other one down
(hub task #1270, a scratch proof outside the library). Here a booked move is `Held` if it is on
the way to a current waypoint, or `Carried`: valid independently of the current itinerary.

| Source | Lean name | Status |
| --- | --- | --- |
| own program; nominal moves of Mamino2016Square §4, pp. 3–4 | `Way`, `twoAct` | DEFINED |
| own invariant; the two escape cases of §4, p. 4 | `Carried`, `Held`, `BookedTwo` | DEFINED |
| own interface, replaces `SquarePolicy.CautiousPolicy` | `CautiousPolicyTwo` | DEFINED |
| proof tasks | `Tasks` and its fields | STATED ONLY |
| the rule returns an allowed waypoint in every frame | `twoAct_way` | PROVED (CONDITIONAL: `Tasks V`) |
| the tasks give the interface | `policy_of_tasks` | PROVED (CONDITIONAL: `Tasks V`) |
| the four properties of `mamino_maneuvers` | `maneuvers_of_policyTwo` | PROVED (CONDITIONAL: `VocabOK V`, `CautiousPolicyTwo V act`) |
| §5, Theorem 8, pp. 5–6, the part asked for by hub task #739 | `maneuvers_of_tasks` | PROVED (CONDITIONAL: `Tasks V`) |

No survey row is proved here.

## The vocabulary parameter

The files that define `classOf` and `PaperWaypoint` have import closures of 61 and 69 files, above
the limit of 60. So the notions of these files are the fields of `Vocab`. The consumer takes
`⟨classOf, LabelledClass, PaperWaypoint, InThin, beacon, BlockedAt, HinderedAt⟩`. Then `rankTwo`
unfolds to `SquareManeuvers.maneuverRank`, and `maneuvers_of_tasks` is the statement of
`mamino_maneuvers` word for word. The line to change there is the proof line that uses
`SquarePolicyExists.square_cautious_policy`. The proof tasks are meant for this value of `V` only.

## The program

Write `d i` for the signed distance of robot `i` from its target, in units of half the side of the
square formed by the guidelines, counted in one sense of rotation. On the pathways of a strictly
convex quadrilateral, a triple of neighbours is collinear when
`2 - d (k-1) + d (k+1) + d k * (d (k-1) + d (k+1)) = 0`, and the diagonals are perpendicular when
`d 0 + d 2 = d 1 + d 3`. `excess` is `|d i|`. The stop points come from these two conditions and
from the border of the thin hexagon.

* Orthogonal: the nominal destination.
* Thin Hexagon: an escape uses at most half of the free height and does not change which robot is
  first for the havens or which beacon each robot gets (`EscapeOK`). On the way to a haven a robot
  stops above or below its partner, where the configuration is Orthogonal. In a tie for the
  beacons only the robot nearer to the diagonal moves, so two robots never choose one beacon.
* Non-Convex: the nearest altitude foot, with a stop at the first class change.
* Pinwheel, robots of the shorter diagonal: a blocked robot first, then a hindered one, else both.
  Both stop at the border of the thin hexagon of the other two robots. A robot inside waits
  until its partner has finished. Robots of the longer diagonal: `halfwayStop` (Lemma 5, p. 5).
* Scissors: as Pinwheel if the internal robots are opposite. If they are adjacent, both stop
  halfway to their first obstacle. The paper says that no moving robot can be blocked or hindered
  here (p. 6). With `d = (1/10, -2, 1, -2/5)` robot `3` meets the line through `0` and `1` at
  `d 3 = -2/9`, so a stop is needed.
* Flowing: an unobstructed robot of the convergent pair goes first. If neither is obstructed, both
  stop at `meetLevel`, so the configuration is Orthogonal only when both have arrived.
* One Discordant: a single robot, with a stop at the first class change.

## Why three reservations are carried

1. An escape (`EscapeOK`), after the partner has left the diagonal or gone on to its haven.
2. A move to a haven begun at a tie. The plan then lets only the nearer robot move. The feet are on
   different halves, so neither robot passes the other.
3. A pathway move with at most one other robot still to move (`SweepCarry`). The plan stops
   a robot in Scissors as soon as it becomes internal while its partner is still external, and in
   Pinwheel when a finished robot enters the thin hexagon.

## Proof tasks

`WayFrame`; `WayAt k`, `StepAt k` and `KeepAt k` for `k = 1, …, 7`; `NoStallAt k` for
`k = 2, …, 7`; `ExitOnce`; `FinishOne`; and `VocabOK` for the intended vocabulary.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquarePolicyTwo

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry
open MobilityMatters.Survey.UniformCircleFormation.SquareMotion

/-! ## The class vocabulary, as a parameter -/

/-- The accepted notions of the square family that the rule reads. They are a parameter only
because their files have an import closure above 60. The intended value is
`⟨classOf, LabelledClass, PaperWaypoint, InThin, beacon, BlockedAt, HinderedAt⟩`. -/
structure Vocab where
  /-- The class number, `SquareClasses.classOf`. -/
  cls : Config 4 → ℕ
  /-- The labelled class predicates, `SquareClasses.LabelledClass`. -/
  lab : ℕ → Config 4 → Prop
  /-- The nominal waypoints of the paper, `SquarePlans.PaperWaypoint`. -/
  nominal : Config 4 → Fin 4 → P → Prop
  /-- The closed thin hexagon with a given main diagonal, `SquareClasses.InThin`. -/
  hex : P → P → P → Prop
  /-- The beacons of a thin hexagon, `SquareClasses.beacon`. -/
  beacon : P → P → Bool → Bool → P
  /-- A pathway point on a segment between two other robots, `SquarePlans.BlockedAt`. -/
  blocked : Config 4 → Fin 4 → P → Prop
  /-- A pathway point on an extension of such a segment, `SquarePlans.HinderedAt`. -/
  hindered : Config 4 → Fin 4 → P → Prop

/-- The three facts about the vocabulary that the assembly uses. -/
structure VocabOK (V : Vocab) : Prop where
  cls_perm : ∀ (x : Config 4) (σ : Fin 4 ≃ Fin 4), V.cls (x ∘ σ) = V.cls x
  cls_range : ∀ x : Config 4, Function.Injective x → 1 ≤ V.cls x ∧ V.cls x ≤ 7
  nominal_perm : ∀ (x : Config 4) (σ : Fin 4 ≃ Fin 4) (i : Fin 4) (w : P),
    V.nominal (x ∘ σ) i w → V.nominal x (σ i) w

/-! ## Stopping rules -/

/-- `w` is the first point of the way from robot `i` to `d` at which the class changes, or `d`
if the class does not change before `d`. -/
def FirstChange (V : Vocab) (y : Config 4) (i : Fin 4) (d w : P) : Prop :=
  w ∈ segment ℝ (y i) d ∧
    (∀ q ∈ segment ℝ (y i) w, q ≠ w → V.cls (Function.update y i q) = V.cls y) ∧
    (w = d ∨ V.cls (Function.update y i w) ≠ V.cls y)

/-- `w` is the first point of the segment from `z` to `d` in the set `S`, or `d` if there is
none before `d`. -/
def FirstIn (S : P → Prop) (z d w : P) : Prop :=
  w ∈ segment ℝ z d ∧ (∀ q ∈ segment ℝ z w, q ≠ w → ¬ S q) ∧ (w = d ∨ S w)

/-- Robot `i` stands on its target vertex. -/
def AtTarget (y : Config 4) (i : Fin 4) : Prop := vertexTarget y i = y i

/-- The distance of robot `i` from its target, in units of half the side of the square whose
sides carry the guidelines. Robot `i` is internal exactly when this is below `1`. -/
noncomputable def excess (y : Config 4) (i : Fin 4) : ℝ :=
  dist (y i) (vertexTarget y i) / dist (vertexTarget y i) (targetCentre y)

/-- The pathway point of robot `i` whose excess is `r`. -/
noncomputable def slide (y : Config 4) (i : Fin 4) (r : ℝ) : P :=
  vertexTarget y i + (r / excess y i) • (y i - vertexTarget y i)

/-! ## Class 2: Thin Hexagon -/

/-- The abscissa of the foot of `z` on the main diagonal `ab`: `0` at `a` and `1` at `b`. -/
noncomputable def foot (a b z : P) : ℝ := sqDot (b - a) (z - a) / sqDot (b - a) (b - a)

/-- The haven on the side of `z`. -/
noncomputable def havenOf (V : Vocab) (a b z : P) : P := by
  classical
  exact midpoint ℝ (V.beacon a b true (decide (0 < orient a b z)))
    (V.beacon a b false (decide (0 < orient a b z)))

/-- The distance of `z` to the beacon near `a` minus its distance to the beacon near `b`, for the
beacons on side `s`. The assignment of least total length sends the robot with the smaller
value to the beacon near `a`. -/
noncomputable def beaconGap (V : Vocab) (a b : P) (s : Bool) (z : P) : ℝ :=
  dist z (V.beacon a b true s) - dist z (V.beacon a b false s)

/-- `z` goes to its haven no later than `u`: it is nearer to its haven, or equally near and
its foot is at least as close to the middle of the main diagonal. -/
def HavenFirst (V : Vocab) (a b z u : P) : Prop :=
  dist z (havenOf V a b z) < dist u (havenOf V a b u) ∨
    dist z (havenOf V a b z) = dist u (havenOf V a b u) ∧
      |foot a b z - 1 / 2| ≤ |foot a b u - 1 / 2|

/-- The feet of `z` and `u` are not strictly on the same side of the middle of `ab`. -/
def Straddle (a b z u : P) : Prop := (foot a b z - 1 / 2) * (foot a b u - 1 / 2) ≤ 0

/-- `w` is a safe end of a Thin escape of the inner robot `z` with inner partner `u`, or of the
rest of such an escape. The move is orthogonal to the main diagonal, does not return towards
it, and uses at most half of the height of the hexagon there. It changes neither the order of
the two robots with respect to the beacons (partner on the same side) nor their order with
respect to the havens (partner on the other side). A partner on the diagonal may still go to
either side, so then both orders are kept. -/
def EscapeOK (V : Vocab) (a b z u w : P) : Prop :=
  sqDot (w - z) (b - a) = 0 ∧ orient a b w ≠ 0 ∧ 0 ≤ orient a b z * orient a b w ∧
    |orient a b z| ≤ |orient a b w| ∧
    V.hex a b (w + (w - (a + foot a b w • (b - a)))) ∧
    (0 ≤ orient a b u * orient a b w → ∃ s : Bool, (s = true ↔ 0 < orient a b w) ∧
      ((beaconGap V a b s z < beaconGap V a b s u ∧ beaconGap V a b s w < beaconGap V a b s u) ∨
        (beaconGap V a b s u < beaconGap V a b s z ∧
          beaconGap V a b s u < beaconGap V a b s w))) ∧
    (orient a b u * orient a b w ≤ 0 → Straddle a b z u ∨ HavenFirst V a b z u ∨
      dist u (havenOf V a b u) < dist w (havenOf V a b w))

/-- The waypoints `w` of the inner robot `z` with inner partner `u` and extremes `a`, `b`. -/
def InnerWay (V : Vocab) (a b z u w : P) : Prop :=
  (orient a b z = 0 ∧ orient a b u = 0 ∧ w ≠ z ∧ EscapeOK V a b z u w) ∨
  (orient a b z = 0 ∧ orient a b u ≠ 0 ∧ w ≠ z ∧ EscapeOK V a b z u w ∧
    orient a b w * orient a b u < 0) ∨
  (orient a b z ≠ 0 ∧ orient a b u = 0 ∧ w = z) ∨
  (orient a b z * orient a b u < 0 ∧
    ((u = havenOf V a b u ∨ HavenFirst V a b z u) ∧
        FirstIn (fun q => foot a b q = foot a b u) z (havenOf V a b z) w ∨
      ¬ (u = havenOf V a b u ∨ HavenFirst V a b z u) ∧ w = z)) ∨
  (0 < orient a b z * orient a b u ∧ ∃ s : Bool, (s = true ↔ 0 < orient a b z) ∧
    (beaconGap V a b s z < beaconGap V a b s u ∧ w = V.beacon a b true s ∨
      beaconGap V a b s u < beaconGap V a b s z ∧ w = V.beacon a b false s ∨
      beaconGap V a b s z = beaconGap V a b s u ∧
        (|orient a b z| < |orient a b u| ∧ (∃ n : Bool, w = V.beacon a b n s) ∨
          ¬ |orient a b z| < |orient a b u| ∧ w = z)))

/-- Thin Hexagon: the extremes `0` and `1` stay, `2` and `3` follow `InnerWay`. -/
def ThinRule (V : Vocab) (y : Config 4) (i : Fin 4) (w : P) : Prop :=
  (i = 0 ∨ i = 1) ∧ w = y i ∨ i = 2 ∧ InnerWay V (y 0) (y 1) (y 2) (y 3) w ∨
    i = 3 ∧ InnerWay V (y 0) (y 1) (y 3) (y 2) w

/-! ## Class 3: Non-Convex -/

/-- `p` is the foot of an altitude of the triangle `0 1 2`, inside an edge. -/
def AltitudeFoot (y : Config 4) (p : P) : Prop :=
  ∃ m n k : Fin 4, m ≠ n ∧ k ≠ m ∧ k ≠ n ∧ m ≠ 3 ∧ n ≠ 3 ∧ k ≠ 3 ∧
    p ∈ openSegment ℝ (y m) (y n) ∧ sqDot (y k - p) (y n - y m) = 0

/-- Non-Convex: robot `3` goes to a nearest altitude foot and stops at the first class change. -/
def NonConvexRule (V : Vocab) (y : Config 4) (i : Fin 4) (w : P) : Prop :=
  i ≠ 3 ∧ w = y i ∨ i = 3 ∧ ∃ p, AltitudeFoot y p ∧
    (∀ p', AltitudeFoot y p' → dist (y 3) p ≤ dist (y 3) p') ∧ FirstChange V y 3 p w

/-! ## Classes 4 to 7: moves along the pathways -/

/-- Two opposite robots `i`, `j` move while `a`, `b` stay. Outside the thin hexagon of `a`, `b`
a robot stops at its border. Inside, it waits until its partner has reached its target. So no
move is pending when both are in the hexagon. -/
def HexPair (V : Vocab) (y : Config 4) (i j a b : Fin 4) (w : P) : Prop :=
  (¬ V.hex (y a) (y b) (y i) ∧
      FirstIn (V.hex (y a) (y b)) (y i) (vertexTarget y i) w) ∨
    (V.hex (y a) (y b) (y i) ∧ AtTarget y j ∧ FirstChange V y i (vertexTarget y i) w) ∨
    (V.hex (y a) (y b) (y i) ∧ ¬ AtTarget y j ∧ w = y i)

/-- The stop point of Lemma 5. If the partner's excess is above `2`, robot `i` is hindered where
its own excess is the partner's minus `2`, and it stops halfway. Otherwise it is its target. -/
noncomputable def halfwayStop (y : Config 4) (i j : Fin 4) : P := by
  classical
  exact if 2 < excess y j then slide y i ((excess y i + excess y j - 2) / 2)
    else vertexTarget y i

/-- Pinwheel, with `0 2` the shorter diagonal. -/
def PinwheelRule (V : Vocab) (y : Config 4) (i : Fin 4) (w : P) : Prop :=
  dist (y 0) (y 2) < dist (y 1) (y 3) ∧
  ((AtTarget y 0 ∧ AtTarget y 2 ∧
      ((i = 0 ∨ i = 2 ∨ AtTarget y i ∨ ∃ m : Fin 4, (m = 0 ∨ m = 2) ∧ V.hex (y 1) (y 3) (y m) ∧
            dist (y i) (y (m + 2)) ≤ dist (y i) (y m)) ∧ w = y i ∨
        ¬ (i = 0 ∨ i = 2 ∨ AtTarget y i ∨ ∃ m : Fin 4, (m = 0 ∨ m = 2) ∧
            V.hex (y 1) (y 3) (y m) ∧ dist (y i) (y (m + 2)) ≤ dist (y i) (y m)) ∧
          FirstChange V y i (halfwayStop y i (i + 2)) w)) ∨
    (¬ (AtTarget y 0 ∧ AtTarget y 2) ∧
      ((i = 1 ∨ i = 3) ∧ w = y i ∨
        (i = 0 ∨ i = 2) ∧
          ((∃ p, V.blocked y i p ∧ FirstChange V y i p w) ∨
            (∀ p, ¬ V.blocked y i p) ∧ (∃ p, V.blocked y (i + 2) p) ∧ w = y i ∨
            (∀ p, ¬ V.blocked y i p ∧ ¬ V.blocked y (i + 2) p) ∧
              ((∃ p, V.hindered y i p ∧ FirstChange V y i p w) ∨
                (∀ p, ¬ V.hindered y i p) ∧ (∃ p, V.hindered y (i + 2) p) ∧ w = y i ∨
                (∀ p, ¬ V.hindered y i p ∧ ¬ V.hindered y (i + 2) p) ∧
                  HexPair V y i (i + 2) 1 3 w)))))

/-- `p` is a point of robot `i`'s pathway collinear with two other robots. -/
def Obstacle (V : Vocab) (y : Config 4) (i : Fin 4) (p : P) : Prop :=
  V.blocked y i p ∨ V.hindered y i p

/-- Scissors. A single external robot moves alone. When every internal robot is at its target,
the external robots move. Otherwise the internal robots move: freely if no robot is external;
by `HexPair` if they are opposite; and if they are adjacent, halfway to the first obstacle
while both are on their way, then up to the first class change. -/
def ScissorsRule (V : Vocab) (y : Config 4) (i : Fin 4) (w : P) : Prop :=
  ((∃! e, 1 ≤ excess y e) ∧
      (1 ≤ excess y i ∧ w = vertexTarget y i ∨ excess y i < 1 ∧ w = y i)) ∨
  ((¬ ∃! e, 1 ≤ excess y e) ∧ (∀ e, excess y e < 1 → AtTarget y e) ∧
      (1 ≤ excess y i ∧ w = vertexTarget y i ∨ excess y i < 1 ∧ w = y i)) ∨
  ((¬ ∃! e, 1 ≤ excess y e) ∧ (¬ ∀ e, excess y e < 1 → AtTarget y e) ∧
      ((∀ e, excess y e < 1) ∧ w = vertexTarget y i ∨
        1 ≤ excess y i ∧ w = y i ∨
        excess y i < 1 ∧ ∃ j, j ≠ i ∧ excess y j < 1 ∧ (∀ k, k ≠ i → k ≠ j → 1 ≤ excess y k) ∧
          (j = i + 2 ∧ HexPair V y i j (i + 1) (i + 3) w ∨
            j ≠ i + 2 ∧
              (AtTarget y j ∧ FirstChange V y i (vertexTarget y i) w ∨
                ¬ AtTarget y j ∧ (∀ p, ¬ Obstacle V y i p) ∧ w = vertexTarget y i ∨
                ¬ AtTarget y j ∧ ∃ p, Obstacle V y i p ∧
                  (∀ p', Obstacle V y i p' → dist (y i) p ≤ dist (y i) p') ∧
                  w = midpoint ℝ (y i) p))))

/-- The meeting level of the convergent pair when its total excess is above that of the divergent
pair `0 1`: half of the latter, or what the partner `j` leaves if `j` is already below. -/
noncomputable def meetLevel (y : Config 4) (j : Fin 4) : ℝ :=
  max ((excess y 0 + excess y 1) / 2) (excess y 0 + excess y 1 - excess y j)

/-- Flowing, both `0` and `1` unfinished: the rule of a robot `i` of the convergent pair with
partner `j`. An unobstructed robot goes before an obstructed one. If neither is obstructed they
move together, and both stop where the configuration becomes Orthogonal if that comes first. -/
def FlowPair (V : Vocab) (y : Config 4) (i j : Fin 4) (w : P) : Prop :=
  (AtTarget y i ∧ w = y i) ∨
  (¬ AtTarget y i ∧ AtTarget y j ∧ FirstChange V y i (vertexTarget y i) w) ∨
  (¬ AtTarget y i ∧ ¬ AtTarget y j ∧
    ((∃ p, Obstacle V y i p) ∧ w = y i ∨
      (∀ p, ¬ Obstacle V y i p) ∧ (∃ p, Obstacle V y j p) ∧
        FirstChange V y i (vertexTarget y i) w ∨
      (∀ p, ¬ Obstacle V y i p ∧ ¬ Obstacle V y j p) ∧
        (excess y i + excess y j < excess y 0 + excess y 1 ∧ w = vertexTarget y i ∨
          excess y 0 + excess y 1 ≤ excess y i + excess y j ∧
            (meetLevel y j < excess y i ∧ w = slide y i (meetLevel y j) ∨
              excess y i ≤ meetLevel y j ∧ w = y i))))

/-- Flowing, with `0 1` divergent and `2 3` convergent. -/
def FlowingRule (V : Vocab) (y : Config 4) (i : Fin 4) (w : P) : Prop :=
  let opp := (AtTarget y 0 ∧ AtTarget y 2) ∨ (AtTarget y 1 ∧ AtTarget y 3)
  let near := ¬ AtTarget y i ∧ ∀ k, ¬ AtTarget y k →
    dist (y i) (vertexTarget y i) ≤ dist (y k) (vertexTarget y k)
  (opp ∧ (near ∧ FirstChange V y i (vertexTarget y i) w ∨ ¬ near ∧ w = y i)) ∨
  (¬ opp ∧ AtTarget y 0 ∧
    (i = 2 ∧ FirstChange V y i (vertexTarget y i) w ∨ i ≠ 2 ∧ w = y i)) ∨
  (¬ opp ∧ ¬ AtTarget y 0 ∧ AtTarget y 1 ∧
    (i = 3 ∧ FirstChange V y i (vertexTarget y i) w ∨ i ≠ 3 ∧ w = y i)) ∨
  (¬ opp ∧ ¬ AtTarget y 0 ∧ ¬ AtTarget y 1 ∧
    ((i = 0 ∨ i = 1) ∧ w = y i ∨ i = 2 ∧ FlowPair V y 2 3 w ∨ i = 3 ∧ FlowPair V y 3 2 w))

/-- One Discordant: robot `3` moves alone up to the first class change. -/
def DiscordantRule (V : Vocab) (y : Config 4) (i : Fin 4) (w : P) : Prop :=
  i = 3 ∧ FirstChange V y i (vertexTarget y i) w ∨ i ≠ 3 ∧ w = y i

/-! ## The local rule -/

/-- The rule of class `k` on a labelled configuration, for the classes above `1`. -/
def LabelledRule (V : Vocab) : ℕ → Config 4 → Fin 4 → P → Prop
  | 2 => ThinRule V
  | 3 => NonConvexRule V
  | 4 => PinwheelRule V
  | 5 => ScissorsRule V
  | 6 => FlowingRule V
  | 7 => DiscordantRule V
  | _ => fun _ _ _ => False

/-- `w` is a waypoint that the rule allows robot `i` in `x`. In class 1 it is the nominal
destination. A symmetric view can allow two mirror images; the frame then decides. -/
def Way (V : Vocab) (x : Config 4) (i : Fin 4) (w : P) : Prop :=
  V.cls x = 1 ∧ V.nominal x i w ∨
    V.cls x ≠ 1 ∧ ∃ e : Fin 4 ≃ Fin 4, V.lab (V.cls x) (x ∘ e) ∧
      LabelledRule V (V.cls x) (x ∘ e) (e.symm i) w

/-- The local rule: from the set `S` of positions relative to the robot, choose an allowed
waypoint of the robot at the origin. -/
noncomputable def twoAct (V : Vocab) (S : Finset P) : P := by
  classical
  exact if h : ∃ w, ∃ (y : Config 4) (i : Fin 4), Function.Injective y ∧ y i = 0 ∧
      Finset.univ.image y = S ∧ Way V y i w then Classical.choose h else 0

/-! ## The invariant -/

/-- A booked move of the Thin Hexagon class that the current itinerary need not contain: the
rest of an escape, or a move to the haven begun at a tie, with the feet on different halves. -/
def ThinCarry (V : Vocab) (a b z u p : P) : Prop :=
  EscapeOK V a b z u p ∨
    orient a b z * orient a b u < 0 ∧ Straddle a b z u ∧ p ∈ segment ℝ z (havenOf V a b z)

/-- A booked move of robot `i` along its pathway when at most one other robot `j` still has to
move, for a cyclic labelling `y`. In class 4 robot `j` is opposite to `i`. In every position that
the two can still reach, the class is at least `4`, except when both are at their targets. -/
def SweepCarry (V : Vocab) (y : Config 4) (i : Fin 4) (p : P) : Prop :=
  p ∈ pathway y i ∧ ∃ j, j ≠ i ∧ (∀ k, k ≠ i → k ≠ j → AtTarget y k) ∧
    (V.cls y = 4 → j = i + 2) ∧
    ∀ q ∈ segment ℝ (y i) p, ∀ r ∈ pathway y j,
      4 ≤ V.cls (Function.update (Function.update y i q) j r) ∨
        q = vertexTarget y i ∧ r = vertexTarget y j

/-- A carried reservation: a booked endpoint that stays valid independently of the itinerary
that applies now. -/
def Carried (V : Vocab) (x : Config 4) (i : Fin 4) (p : P) : Prop :=
  V.cls x = 2 ∧ (∃ e : Fin 4 ≃ Fin 4, V.lab 2 (x ∘ e) ∧
      (i = e 2 ∧ ThinCarry V (x (e 0)) (x (e 1)) (x (e 2)) (x (e 3)) p ∨
        i = e 3 ∧ ThinCarry V (x (e 0)) (x (e 1)) (x (e 3)) (x (e 2)) p)) ∨
    (V.cls x = 4 ∨ V.cls x = 5) ∧ ∃ e : Fin 4 ≃ Fin 4, SquareLabelling (x ∘ e) ∧
      SweepCarry V (x ∘ e) (e.symm i) p

/-- Robot `i` may have `p` booked in `x`: `p` is on the way to a current waypoint, or carried. -/
def Held (V : Vocab) (x : Config 4) (i : Fin 4) (p : P) : Prop :=
  (∃ w, Way V x i w ∧ p ∈ segment ℝ (x i) w) ∨ Carried V x i p

/-- The run invariant: every booked endpoint is held. -/
def BookedTwo (V : Vocab) (s : MotionState) : Prop :=
  ∀ (i : Fin 4) (p : P), s.pending i = some p → Held V s.pos i p

/-! ## The replacement interface -/

/-- The replacement for `SquarePolicy.CautiousPolicy`. The `keep` fields preserve `Held` instead of
requiring that a current waypoint extends the booked one. `exit_once` and `no_stall` replace
the field `live` outside class 1. -/
structure CautiousPolicyTwo (V : Vocab) (act : Finset P → P) : Prop where
  waypoint : ∀ (x : Config 4) (F : Frame) (i : Fin 4), Function.Injective x →
    Way V x i (worldTarget act F x i)
  nominal : ∀ (x : Config 4) (i : Fin 4) (w : P), Function.Injective x → Way V x i w →
    V.nominal x i w
  safe : ∀ (x : Config 4) (j : Fin 4) (p q : P), Function.Injective x → Held V x j p →
    q ∈ segment ℝ (x j) p → Function.Injective (Function.update x j q)
  rank : ∀ (x : Config 4) (j : Fin 4) (p q : P), Function.Injective x → Held V x j p →
    q ∈ segment ℝ (x j) p → V.cls (Function.update x j q) ≤ V.cls x ∨
      V.cls x = 2 ∧ V.cls (Function.update x j q) = 5
  keep_self : ∀ (x : Config 4) (j : Fin 4) (p q : P), Function.Injective x → Held V x j p →
    q ∈ segment ℝ (x j) p → Held V (Function.update x j q) j p
  keep_other : ∀ (x : Config 4) (j : Fin 4) (p q : P) (i : Fin 4) (p' : P),
    Function.Injective x → Held V x j p → q ∈ segment ℝ (x j) p → i ≠ j → Held V x i p' →
    Held V (Function.update x j q) i p'
  exit_once : ∀ r : MotionRun act, (∀ t, Function.Injective (r.pos t)) →
    (∀ t, BookedTwo V (r.state t)) → ∀ s, V.cls (r.pos s) = 2 → V.cls (r.pos (s + 1)) = 5 →
    ∀ t > s, V.cls (r.pos t) ≠ 2
  no_stall : ∀ r : MotionRun act, r.Fair → (∀ t, Function.Injective (r.pos t)) →
    (∀ t, BookedTwo V (r.state t)) → ∀ k, 2 ≤ k → k ≤ 7 → ∀ T,
    ¬ ∀ t ≥ T, V.cls (r.pos t) = k
  finish : ∀ r : MotionRun act, r.Fair → (∀ t, Function.Injective (r.pos t)) →
    (∀ t, BookedTwo V (r.state t)) → ∀ T, (∀ t ≥ T, V.cls (r.pos t) = 1) →
    ∃ U ≥ T, ∃ z : Config 4, IsRegularPolygon z ∧
      ∀ t ≥ U, ∀ (i : Fin 4) (w : P), Way V (r.pos t) i w → w = z i

/-! ## The proof tasks, as named statements -/

/-- The rule does not depend on the frame. -/
def WayFrame (V : Vocab) : Prop :=
  ∀ (F : Frame) (o : P) (x : Config 4) (i : Fin 4) (w : P), Function.Injective x →
    (Way V (fun j => F.toLocal (x j) - o) i (F.toLocal w - o) ↔ Way V x i w)

/-- In class `k` every robot has a waypoint, and every waypoint is nominal. -/
def WayAt (V : Vocab) (k : ℕ) : Prop :=
  ∀ (x : Config 4) (i : Fin 4), Function.Injective x → V.cls x = k →
    (∃ w, Way V x i w) ∧ ∀ w, Way V x i w → V.nominal x i w

/-- In class `k` a held move causes no collision and no forbidden class change. -/
def StepAt (V : Vocab) (k : ℕ) : Prop :=
  ∀ (x : Config 4) (j : Fin 4) (p q : P), Function.Injective x → V.cls x = k →
    Held V x j p → q ∈ segment ℝ (x j) p → Function.Injective (Function.update x j q) ∧
      (V.cls (Function.update x j q) ≤ k ∨ k = 2 ∧ V.cls (Function.update x j q) = 5)

/-- In class `k` a held move of robot `j` keeps the reservations of all robots held. -/
def KeepAt (V : Vocab) (k : ℕ) : Prop :=
  ∀ (x : Config 4) (j : Fin 4) (p q : P), Function.Injective x → V.cls x = k →
    Held V x j p → q ∈ segment ℝ (x j) p → Held V (Function.update x j q) j p ∧
      ∀ (i : Fin 4) (p' : P), i ≠ j → Held V x i p' → Held V (Function.update x j q) i p'

/-- A run of `act` in which robots have distinct positions and all reservations are held. -/
def GoodRun (V : Vocab) (act : Finset P → P) (r : MotionRun act) : Prop :=
  (∀ (x : Config 4) (F : Frame) (i : Fin 4), Function.Injective x →
      Way V x i (worldTarget act F x i)) ∧
    (∀ t, Function.Injective (r.pos t)) ∧ ∀ t, BookedTwo V (r.state t)

/-- After a Thin Hexagon has turned into Scissors, no Thin Hexagon is formed again. -/
def ExitOnce (V : Vocab) : Prop :=
  ∀ (act : Finset P → P) (r : MotionRun act), GoodRun V act r →
    ∀ s, V.cls (r.pos s) = 2 → V.cls (r.pos (s + 1)) = 5 → ∀ t > s, V.cls (r.pos t) ≠ 2

/-- No fair run stays in class `k` forever. -/
def NoStallAt (V : Vocab) (k : ℕ) : Prop :=
  ∀ (act : Finset P → P) (r : MotionRun act), GoodRun V act r → r.Fair →
    ∀ T, ¬ ∀ t ≥ T, V.cls (r.pos t) = k

/-- A fair run that stays Orthogonal reaches a fixed square. -/
def FinishOne (V : Vocab) : Prop :=
  ∀ (act : Finset P → P) (r : MotionRun act), GoodRun V act r → r.Fair →
    ∀ T, (∀ t ≥ T, V.cls (r.pos t) = 1) → ∃ U ≥ T, ∃ z : Config 4, IsRegularPolygon z ∧
      ∀ t ≥ U, ∀ (i : Fin 4) (w : P), Way V (r.pos t) i w → w = z i

/-- All proof tasks together. -/
structure Tasks (V : Vocab) : Prop where
  vocab : VocabOK V
  frame : WayFrame V
  way : ∀ k, 1 ≤ k → k ≤ 7 → WayAt V k
  step : ∀ k, 1 ≤ k → k ≤ 7 → StepAt V k
  keep : ∀ k, 1 ≤ k → k ≤ 7 → KeepAt V k
  exit_once : ExitOnce V
  no_stall : ∀ k, 2 ≤ k → k ≤ 7 → NoStallAt V k
  finish : FinishOne V

/-! ## Assembly, part 1: the tasks give the interface -/

/-- The rule depends on the set of robots, not on their names. -/
theorem way_perm {V : Vocab} (hV : VocabOK V) (x : Config 4) (σ : Fin 4 ≃ Fin 4) (i : Fin 4)
    (w : P) (h : Way V (x ∘ σ) i w) : Way V x (σ i) w := by
  unfold Way at h ⊢
  rw [hV.cls_perm] at h
  rcases h with ⟨h1, h⟩ | ⟨h1, e, hl, hr⟩
  · exact Or.inl ⟨h1, hV.nominal_perm x σ i w h⟩
  · refine Or.inr ⟨h1, e.trans σ, hl, ?_⟩
    have he : (e.trans σ).symm (σ i) = e.symm i := by simp
    rw [he]
    exact hr

/-- In every frame, the local rule returns a waypoint allowed by `Way`. -/
theorem twoAct_way {V : Vocab} (h : Tasks V) (x : Config 4) (F : Frame) (i : Fin 4)
    (hx : Function.Injective x) : Way V x i (worldTarget (twoAct V) F x i) := by
  classical
  set y : Config 4 := fun j => F.toLocal (x j) - F.toLocal (x i) with hy
  have hyi : y i = 0 := by simp [hy]
  have hyinj : Function.Injective y := by
    intro a b hab
    have h1 : F.toLocal (x a) = F.toLocal (x b) := sub_left_injective hab
    have h2 := congrArg F.toGlobal h1
    rw [F.toGlobal_toLocal, F.toGlobal_toLocal] at h2
    exact hx h2
  obtain ⟨hk1, hk7⟩ := h.vocab.cls_range y hyinj
  have hex : ∃ w, ∃ (z : Config 4) (k : Fin 4), Function.Injective z ∧ z k = 0 ∧
      Finset.univ.image z = Finset.univ.image y ∧ Way V z k w := by
    obtain ⟨w, hw⟩ := (h.way _ hk1 hk7 y i hyinj rfl).1
    exact ⟨w, y, i, hyinj, hyi, rfl, hw⟩
  have hact : twoAct V (Finset.univ.image y) = Classical.choose hex := by
    unfold twoAct
    exact dite_eq_left_of_eq_true (eq_true hex)
  obtain ⟨z, k, hz, hzk, himg, hw⟩ := Classical.choose_spec hex
  rw [← hact] at hw
  have hsurj : ∀ j, ∃ m, y m = z j := by
    intro j
    have : z j ∈ Finset.univ.image y := himg ▸ Finset.mem_image_of_mem z (Finset.mem_univ j)
    obtain ⟨m, -, hm⟩ := Finset.mem_image.1 this
    exact ⟨m, hm⟩
  choose σ hσ using hsurj
  have hσi : Function.Injective σ := by
    intro a b hab
    apply hz
    rw [← hσ a, ← hσ b, hab]
  let τ : Fin 4 ≃ Fin 4 := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσi)
  have hzτ : z = y ∘ τ := funext fun j => (hσ j).symm
  have hτk : τ k = i := by
    apply hyinj
    change y (σ k) = y i
    rw [hσ k, hzk, hyi]
  rw [hzτ] at hw
  have hw' := way_perm h.vocab y τ k _ hw
  rw [hτk] at hw'
  have hW : F.toLocal (worldTarget (twoAct V) F x i) - F.toLocal (x i) =
      twoAct V (Finset.univ.image y) := by
    unfold worldTarget
    simp only [F.toLocal_toGlobal, hy]
    abel
  refine (h.frame F (F.toLocal (x i)) x i _ hx).1 ?_
  rw [hW]
  exact hw'

/-- The proof tasks give a policy with the replacement interface. -/
theorem policy_of_tasks {V : Vocab} (h : Tasks V) : CautiousPolicyTwo V (twoAct V) where
  waypoint := fun x F i hx => twoAct_way h x F i hx
  nominal := fun x i w hx hw => by
    obtain ⟨h1, h7⟩ := h.vocab.cls_range x hx
    exact (h.way _ h1 h7 x i hx rfl).2 w hw
  safe := fun x j p q hx hp hq => by
    obtain ⟨h1, h7⟩ := h.vocab.cls_range x hx
    exact (h.step _ h1 h7 x j p q hx rfl hp hq).1
  rank := fun x j p q hx hp hq => by
    obtain ⟨h1, h7⟩ := h.vocab.cls_range x hx
    exact (h.step _ h1 h7 x j p q hx rfl hp hq).2
  keep_self := fun x j p q hx hp hq => by
    obtain ⟨h1, h7⟩ := h.vocab.cls_range x hx
    exact (h.keep _ h1 h7 x j p q hx rfl hp hq).1
  keep_other := fun x j p q i p' hx hp hq hij hp' => by
    obtain ⟨h1, h7⟩ := h.vocab.cls_range x hx
    exact (h.keep _ h1 h7 x j p q hx rfl hp hq).2 i p' hij hp'
  exit_once := fun r hi hb =>
    h.exit_once _ r ⟨fun x F i hx => twoAct_way h x F i hx, hi, hb⟩
  no_stall := fun r hf hi hb k h2 h7 =>
    h.no_stall k h2 h7 _ r ⟨fun x F i hx => twoAct_way h x F i hx, hi, hb⟩ hf
  finish := fun r hf hi hb =>
    h.finish _ r ⟨fun x F i hx => twoAct_way h x F i hx, hi, hb⟩ hf

/-! ## Assembly, part 2: the interface gives the four properties of `mamino_maneuvers` -/

/-- The rank of `SquareManeuvers.maneuverRank`, for the class function of `V`. At `classOf` the
two definitions have the same body. -/
noncomputable def rankTwo (V : Vocab) {act : Finset P → P} (r : MotionRun act) (t : ℕ) : ℕ := by
  classical
  exact if V.cls (r.pos t) = 1 then 1
    else if ∃ s < t, V.cls (r.pos s) = 2 ∧ V.cls (r.pos (s + 1)) = 5 then 2
    else V.cls (r.pos t) + 1

/-- A step keeps every position, or moves one robot along a held reservation. -/
theorem step_held {V : Vocab} {act : Finset P → P} {s s' : MotionState} {c : Option (Fin 4)}
    (hs : MotionStep act s c s') (hb : BookedTwo V s) :
    s'.pos = s.pos ∨ ∃ (j : Fin 4) (p q : P), Held V s.pos j p ∧ q ∈ segment ℝ (s.pos j) p ∧
      s'.pos = Function.update s.pos j q := by
  cases hs with
  | idle => exact Or.inl rfl
  | book i F τ hi => exact Or.inl rfl
  | progress i p q hp hq => exact Or.inr ⟨i, p, q, hb i p hp, hq, rfl⟩
  | arrive i p hp => exact Or.inr ⟨i, p, p, hb i p hp, right_mem_segment ℝ _ _, rfl⟩

/-- A step preserves the invariant. -/
theorem bookedTwo_step {V : Vocab} {act : Finset P → P} (h : CautiousPolicyTwo V act)
    {s s' : MotionState} {c : Option (Fin 4)} (hs : MotionStep act s c s')
    (hinj : Function.Injective s.pos) (hb : BookedTwo V s) : BookedTwo V s' := by
  cases hs with
  | idle => exact hb
  | book i F τ hi =>
    intro k p hp
    dsimp only at hp ⊢
    by_cases hk : k = i
    · rw [hk, Function.update_self, Option.some.injEq] at hp
      rw [hk]
      subst hp
      exact Or.inl ⟨_, h.waypoint s.pos F i hinj, stopPoint_mem_segment _ _ _ _⟩
    · rw [Function.update_of_ne hk] at hp
      exact hb k p hp
  | progress i p q hp hq =>
    intro k p' hp'
    dsimp only at hp' ⊢
    by_cases hk : k = i
    · rw [hk] at hp' ⊢
      rw [hp, Option.some.injEq] at hp'
      subst hp'
      exact h.keep_self s.pos i p q hinj (hb i p hp) hq
    · exact h.keep_other s.pos i p q k p' hinj (hb i p hp) hq hk (hb k p' hp')
  | arrive i p hp =>
    intro k p' hp'
    dsimp only at hp' ⊢
    by_cases hk : k = i
    · rw [hk, Function.update_self] at hp'
      cases hp'
    · rw [Function.update_of_ne hk] at hp'
      exact h.keep_other s.pos i p p k p' hinj (hb i p hp) (right_mem_segment ℝ _ _) hk
        (hb k p' hp')

/-- The invariant holds along every run as long as the positions stay distinct. -/
theorem run_bookedTwo {V : Vocab} {act : Finset P → P} (h : CautiousPolicyTwo V act)
    (r : MotionRun act) :
    ∀ t, (∀ s ≤ t, Function.Injective (r.pos s)) → BookedTwo V (r.state t) := by
  intro t
  induction t with
  | zero =>
    intro _ i p hp
    rw [r.init i] at hp
    cases hp
  | succ t ih =>
    intro hinj
    exact bookedTwo_step h (r.step t) (hinj t (Nat.le_succ t))
      (ih fun s hs => hinj s (Nat.le_succ_of_le hs))

/-- Along a run the class does not increase, except from `2` to `5`. -/
theorem run_class {V : Vocab} {act : Finset P → P} (h : CautiousPolicyTwo V act)
    (r : MotionRun act) (hinj : ∀ t, Function.Injective (r.pos t)) (t : ℕ) :
    V.cls (r.pos (t + 1)) ≤ V.cls (r.pos t) ∨
      V.cls (r.pos t) = 2 ∧ V.cls (r.pos (t + 1)) = 5 := by
  change V.cls (r.state (t + 1)).pos ≤ V.cls (r.state t).pos ∨
    V.cls (r.state t).pos = 2 ∧ V.cls (r.state (t + 1)).pos = 5
  rcases step_held (r.step t) (run_bookedTwo h r t fun s _ => hinj s) with
    he | ⟨j, p, q, hp, hq, he⟩
  · rw [he]
    exact Or.inl le_rfl
  · rw [he]
    exact h.rank _ j p q (hinj t) hp hq

/-- The class condition of one step gives a nonincreasing `rankTwo`. -/
theorem rankTwo_step {V : Vocab} (hV : VocabOK V) {act : Finset P → P} (r : MotionRun act)
    (t : ℕ) (h0 : Function.Injective (r.pos t)) (h1 : Function.Injective (r.pos (t + 1)))
    (key : V.cls (r.pos (t + 1)) ≤ V.cls (r.pos t) ∨
      V.cls (r.pos t) = 2 ∧ V.cls (r.pos (t + 1)) = 5) :
    rankTwo V r (t + 1) ≤ rankTwo V r t := by
  have hv1 := (hV.cls_range _ h1).1
  have hv0 := (hV.cls_range _ h0).1
  have hmono : (∃ s < t, V.cls (r.pos s) = 2 ∧ V.cls (r.pos (s + 1)) = 5) →
      ∃ s < t + 1, V.cls (r.pos s) = 2 ∧ V.cls (r.pos (s + 1)) = 5 :=
    fun ⟨s, hs, hc⟩ => ⟨s, Nat.lt_succ_of_lt hs, hc⟩
  have hnew : ¬ (∃ s < t + 1, V.cls (r.pos s) = 2 ∧ V.cls (r.pos (s + 1)) = 5) →
      ¬ (V.cls (r.pos t) = 2 ∧ V.cls (r.pos (t + 1)) = 5) :=
    fun hn hc => hn ⟨t, Nat.lt_succ_self t, hc⟩
  unfold rankTwo
  by_cases a0 : V.cls (r.pos t) = 1
  · have a1 : V.cls (r.pos (t + 1)) = 1 := by rcases key with k | ⟨k, -⟩ <;> omega
    rw [ite_eq_left a0, ite_eq_left a1]
  rw [ite_eq_right a0]
  by_cases a1 : V.cls (r.pos (t + 1)) = 1
  · rw [ite_eq_left a1]
    split_ifs <;> omega
  rw [ite_eq_right a1]
  by_cases f0 : ∃ s < t, V.cls (r.pos s) = 2 ∧ V.cls (r.pos (s + 1)) = 5
  · rw [ite_eq_left f0, ite_eq_left (hmono f0)]
  rw [ite_eq_right f0]
  by_cases f1 : ∃ s < t + 1, V.cls (r.pos s) = 2 ∧ V.cls (r.pos (s + 1)) = 5
  · rw [ite_eq_left f1]
    omega
  · rw [ite_eq_right f1]
    rcases key with k | k
    · exact Nat.succ_le_succ k
    · exact absurd k (hnew f1)

/-- A sequence of numbers that does not increase from `U` on is constant from some time on. -/
theorem eventually_const (f : ℕ → ℕ) (U : ℕ) (hf : ∀ t ≥ U, f (t + 1) ≤ f t) :
    ∃ W ≥ U, ∀ t ≥ W, f t = f W := by
  have hanti : ∀ a ≥ U, ∀ b ≥ a, f b ≤ f a := by
    intro a ha b hb
    induction b, hb using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (hf n (le_trans ha hn)).trans ih
  have hne : ∃ v, ∃ t ≥ U, f t = v := ⟨f U, U, le_rfl, rfl⟩
  classical
  obtain ⟨W, hW, hfW⟩ := Nat.find_spec hne
  refine ⟨W, hW, fun t ht => le_antisymm (hanti W hW t ht) ?_⟩
  rw [hfW]
  exact Nat.find_min' hne ⟨t, le_trans hW ht, rfl⟩

/-- A fair run reaches class 1. -/
theorem reaches_one {V : Vocab} (hV : VocabOK V) {act : Finset P → P}
    (h : CautiousPolicyTwo V act) (r : MotionRun act) (hf : r.Fair)
    (hinj : ∀ t, Function.Injective (r.pos t)) (T : ℕ) : ∃ t ≥ T, V.cls (r.pos t) = 1 := by
  by_contra hno
  have hb : ∀ t, BookedTwo V (r.state t) := fun t => run_bookedTwo h r t fun s _ => hinj s
  have hstep := run_class h r hinj
  obtain ⟨U, hU, hmono⟩ : ∃ U ≥ T, ∀ t ≥ U, V.cls (r.pos (t + 1)) ≤ V.cls (r.pos t) := by
    by_cases hx : ∃ s ≥ T, V.cls (r.pos s) = 2 ∧ V.cls (r.pos (s + 1)) = 5
    · obtain ⟨s, hs, h2, h5⟩ := hx
      refine ⟨s + 1, by omega, fun t ht => ?_⟩
      rcases hstep t with h' | ⟨h', -⟩
      · exact h'
      · exact absurd h' (h.exit_once r hinj hb s h2 h5 t (by omega))
    · refine ⟨T, le_rfl, fun t ht => ?_⟩
      rcases hstep t with h' | h'
      · exact h'
      · exact absurd ⟨t, ht, h'⟩ hx
  obtain ⟨W, hW, hc⟩ := eventually_const (fun t => V.cls (r.pos t)) U hmono
  have hr := hV.cls_range _ (hinj W)
  have h1 : V.cls (r.pos W) ≠ 1 := fun h1 => hno ⟨W, le_trans hU hW, h1⟩
  exact h.no_stall r hf hinj hb (V.cls (r.pos W)) (by omega) hr.2 W hc

/-- A policy with the replacement interface has the four properties that `mamino_maneuvers`
asks for. This replaces `SquarePolicy.maneuvers_of_policy`. -/
theorem maneuvers_of_policyTwo {V : Vocab} (hV : VocabOK V) {act : Finset P → P}
    (h : CautiousPolicyTwo V act) :
    (∀ (x : Config 4) (F : Frame) (i : Fin 4), Function.Injective x →
        V.nominal x i (worldTarget act F x i)) ∧
      (∀ (r : MotionRun act) (t : ℕ),
        (∀ s ≤ t, Function.Injective (r.pos s)) → Function.Injective (r.pos (t + 1))) ∧
      (∀ (r : MotionRun act), (∀ t, Function.Injective (r.pos t)) →
        ∀ t, rankTwo V r (t + 1) ≤ rankTwo V r t) ∧
      (∀ (r : MotionRun act), r.Fair → (∀ t, Function.Injective (r.pos t)) →
        ∀ T, (∀ t ≥ T, rankTwo V r t = rankTwo V r T) →
        ∃ U ≥ T, ∃ z : Config 4, IsRegularPolygon z ∧
          ∀ t ≥ U, ∀ (F : Frame) (i : Fin 4), worldTarget act F (r.pos t) i = z i) := by
  refine ⟨fun x F i hx => h.nominal x i _ hx (h.waypoint x F i hx), ?_, ?_, ?_⟩
  · intro r t hinj
    have h0 : Function.Injective (r.state t).pos := hinj t le_rfl
    change Function.Injective (r.state (t + 1)).pos
    rcases step_held (r.step t) (run_bookedTwo h r t hinj) with he | ⟨j, p, q, hp, hq, he⟩
    · rw [he]
      exact h0
    · rw [he]
      exact h.safe _ j p q h0 hp hq
  · intro r hinj t
    exact rankTwo_step hV r t (hinj t) (hinj (t + 1)) (run_class h r hinj t)
  · intro r hf hinj T _
    have hb : ∀ t, BookedTwo V (r.state t) := fun t => run_bookedTwo h r t fun s _ => hinj s
    obtain ⟨T', hT', h1⟩ := reaches_one hV h r hf hinj T
    have hstay : ∀ t ≥ T', V.cls (r.pos t) = 1 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact h1
      | succ n hn ih =>
        have hge := (hV.cls_range _ (hinj (n + 1))).1
        rcases run_class h r hinj n with h' | ⟨h', -⟩ <;> omega
    obtain ⟨U, hU, z, hz, hw⟩ := h.finish r hf hinj hb T' hstay
    exact ⟨U, le_trans hT' hU, z, hz, fun t ht F i =>
      hw t ht i _ (h.waypoint _ F i (hinj t))⟩

/-- The whole reduction. The proof tasks give one local rule with the four properties of
`mamino_maneuvers`, read with the class function and the nominal waypoints of `V`. -/
theorem maneuvers_of_tasks {V : Vocab} (h : Tasks V) :
    ∃ act : Finset P → P,
      (∀ (x : Config 4) (F : Frame) (i : Fin 4), Function.Injective x →
        V.nominal x i (worldTarget act F x i)) ∧
      (∀ (r : MotionRun act) (t : ℕ),
        (∀ s ≤ t, Function.Injective (r.pos s)) → Function.Injective (r.pos (t + 1))) ∧
      (∀ (r : MotionRun act), (∀ t, Function.Injective (r.pos t)) →
        ∀ t, rankTwo V r (t + 1) ≤ rankTwo V r t) ∧
      (∀ (r : MotionRun act), r.Fair → (∀ t, Function.Injective (r.pos t)) →
        ∀ T, (∀ t ≥ T, rankTwo V r t = rankTwo V r T) →
        ∃ U ≥ T, ∃ z : Config 4, IsRegularPolygon z ∧
          ∀ t ≥ U, ∀ (F : Frame) (i : Fin 4), worldTarget act F (r.pos t) i = z i) :=
  ⟨twoAct V, maneuvers_of_policyTwo h.vocab (policy_of_tasks h)⟩

end MobilityMatters.Survey.UniformCircleFormation.SquarePolicyTwo
