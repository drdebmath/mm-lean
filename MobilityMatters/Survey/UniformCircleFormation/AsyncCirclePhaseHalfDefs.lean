module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseCautious
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhaseRadial

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the times of the Half-disk phase (Lemma 5.3.6, pp. 61-63)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.3.6 pp. 61-63. Definitions only, so that the
pieces of hub #1298 import them without importing one another's stubs (coordinator restub of
18 Dec 2026; `HalfLateral`, `HalfFilledAt`, `HalfExitAt` moved verbatim from
`AsyncCirclePhaseHalfFill.lean`).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.6 p. 62, times t3, t4 | `HalfLateral`, `HalfFilledAt`, `HalfExitAt` | DEFINITION |
| Lemma 5.3.6 p. 62, after case A | `RaysTwo` | DEFINITION |
| Lemma 5.3.6 p. 62, legs at t2 | `OneTurn` | DEFINITION |
| Lemma 5.3.6 p. 62, case-B refill | `HalfRefill` | DEFINITION |
| Lemma 5.3.6 pp. 61-62, turns at the exit | `TurnsApart` | DEFINITION |
| Lemma 5.3.6 p. 62, inner legs at the exit | `HalfInner` | DEFINITION |
| Lemma 5.3.6 p. 62, turns from `SEC/3` at the exit stay wide of the other rays | `TurnsWide` | DEFINITION |
| Lemma 5.3.6 pp. 62-63, residual legs | `halfPath` | DEFINITION |
| Lemma 5.3.6 p. 62 / p. 36, moving co-radial robots are closest on their rays | `MoversClosest` | DEFINITION |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- A lateral leg of procedure Half-disk (case "neither A nor B", p. 62): from a point of the
closed `SED/3` towards a commanded point `q` of `SEC/3`; the pending end `d` lies on the segment
`x → q` (the non-rigid stop point, `pc_look`). Every point of the commanded segment and of the
actual leg past its start is co-radial with no other robot (the move goes into an empty sector,
without collisions, p. 62 last paragraph). Coordinator restub of 18 Dec 2026 (hub #1651: `d` need
not be on `SEC/3`). -/
def HalfLateral (S : Finset P) (x d : P) : Prop :=
  InSED3 S x ∧
    (∃ q, OnSEC3 S q ∧ d ∈ segment ℝ x q ∧
      ∀ y ∈ segment ℝ x q, y ≠ x → ∀ z ∈ S, z ≠ x →
        ¬ SameRay ℝ (y - center S) (z - center S)) ∧
    x ≠ d ∧
    ∀ y ∈ segment ℝ x d, y ≠ x → ∀ z ∈ S, z ≠ x →
      ¬ SameRay ℝ (y - center S) (z - center S)

/-- At most one moving robot is on a leg that leaves its own ray from the centre; every other
pending leg is radial. Procedure Half-disk (p. 62) creates one such leg, the `π/3` turn of case A
(`halfShort_handoff_first`: at the hand-off time only the turning robot moves); its case-B and
lateral moves start from a time where this holds. Without it, two non-radial `EarlyRadial` legs can
cross each other's sectors (findings of #1650 and #4854, 18 Dec 2026). Coordinator restub of
hub #1298, 18 Dec 2026. -/
def OneTurn {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t : ℕ) : Prop :=
  ∀ i j, i ≠ j → pcPend r t i ≠ r.posAt t i → pcPend r t j ≠ r.posAt t j →
    SameRay ℝ (pcPend r t i - center (cfgAt r t)) (r.posAt t i - center (cfgAt r t)) ∨
    SameRay ℝ (pcPend r t j - center (cfgAt r t)) (r.posAt t j - center (cfgAt r t))

/-- Time `t3` of Lemma 5.3.6 (p. 62): Half-disk, not Central, not in `HalfCaseA`, each principal
ray meets `SED/3` (no principal direction in `HalfCaseB`), and every robot is frozen or on an
`EarlyRadial` leg, and at most one leg is not radial (`OneTurn`, coordinator restub of
18 Dec 2026). -/
def HalfFilledAt {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t : ℕ) : Prop :=
  ¬ IsCentral (cfgAt r t) ∧ IsHalfDisk (cfgAt r t) ∧
    (¬ ∃ v, IsPrincipalDir (cfgAt r t) v ∧ HalfCaseA (cfgAt r t) v) ∧
    (∀ v, IsPrincipalDir (cfgAt r t) v → ¬ HalfCaseB (cfgAt r t) v) ∧
    (∀ i, pcPend r t i = r.posAt t i ∨ EarlyRadial (cfgAt r t) (r.posAt t i) (pcPend r t i)) ∧
    OneTurn r t

/-- A case-B refill leg of procedure Half-disk (p. 62): the robot `x` lies on the ray of a robot
`e ≠ x` on `SEC` and moves radially towards the point `antiFoot S e` of that ray on `SEC/3`. Such a
leg can still be pending when the configuration first leaves Half-disk (finding of #1651,
18 Dec 2026). Coordinator restub of hub #1298, 18 Dec 2026. -/
def HalfRefill (S : Finset P) (x d : P) : Prop :=
  ∃ e ∈ S, e ≠ x ∧ OnSEC S e ∧ SameRay ℝ (x - center S) (e - center S) ∧
    d ∈ segment ℝ x (antiFoot S e)

/-- Distinct pending legs that leave their own rays from the centre are angularly apart: no point
of one is co-radial with a point of the other. At the first Half-disk exit the robots closest to the
centre on the two principal rays may both be turning (p. 62, "move laterally"), so `OneTurn` fails
there; the p. 61 hand-off needs only this separation. Coordinator ruling of 18 Dec 2026 (hub #1651,
replacing `OneTurn` at the exit). -/
def TurnsApart {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t : ℕ) : Prop :=
  ∀ i j, i ≠ j →
    ¬ SameRay ℝ (pcPend r t i - center (cfgAt r t)) (r.posAt t i - center (cfgAt r t)) →
    ¬ SameRay ℝ (pcPend r t j - center (cfgAt r t)) (r.posAt t j - center (cfgAt r t)) →
    ∀ y ∈ segment ℝ (r.posAt t i) (pcPend r t i), ∀ y' ∈ segment ℝ (r.posAt t j) (pcPend r t j),
      ¬ SameRay ℝ (y - center (cfgAt r t)) (y' - center (cfgAt r t))

/-- An inner leg at the first Half-disk exit (coordinator ruling of 18 Dec 2026, option (b) of the
#1651 finding): the robot `x` and the pending end `d` lie in the closed `SED/3`, the leg avoids the
centre, and every point of the leg past its start is co-radial with no other robot. Only the actual
leg `x → d` is described, not a commanded point of `SEC/3`: the first-exit invariant of #1080
(`CentralHalfExit`) records no commanded point. Such legs are the moves inside `SED/3` of robots
co-radial with no other robot (Lemma 5.3.4 radial moves and Half-disk turns already off the line),
and the waiting `π/3` turn of a robot still on the old principal line (then `x` is co-radial). -/
def HalfInner (S : Finset P) (x d : P) : Prop :=
  InSED3 S x ∧ InSED3 S d ∧ (∀ y ∈ segment ℝ x d, y ≠ center S) ∧
    ∀ y ∈ segment ℝ x d, y ≠ x → ∀ z ∈ S, z ≠ x →
      ¬ SameRay ℝ (y - center S) (z - center S)

/-- A non-radial pending leg of a robot `x` outside the open `SED/3` (a lateral or inner turn started
from `SEC/3`, p. 62: the `π/3` turn into an empty half-plane) ends at a point `d` that stays wide
of every other occupied ray: `theta S x z < 3 * theta S d z` for every robot `z` off the ray of
`x`. Since `minGap S ≤ theta S x z`, a fresh Co-radial turn (`turnPts`, angle `minGap S / 3`) of
the robot at `z` keeps an angle below `theta S d z` (coordinator repair for #4857, 19 Dec 2026;
proved at the first exit in `halfExit_turnsWide`, not assumed at `t3`). The guard also covers a
co-radial robot inside the open `SED/3` (widened 19 Dec 2026 after the second #4857 finding: such
a robot blocks neither Co-radial branch 1 nor branch 3). -/
def TurnsWide {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t : ℕ) : Prop :=
  ∀ i, (¬ InInt3 (cfgAt r t) (r.posAt t i) ∨ IsCoRadialPt (cfgAt r t) (r.posAt t i)) →
    ¬ SameRay ℝ (pcPend r t i - center (cfgAt r t)) (r.posAt t i - center (cfgAt r t)) →
    ∀ z ∈ cfgAt r t, ¬ SameRay ℝ (z - center (cfgAt r t)) (r.posAt t i - center (cfgAt r t)) →
      theta (cfgAt r t) (r.posAt t i) z < 3 * theta (cfgAt r t) (pcPend r t i) z

/-- The residual leg of robot `i` after `u` events: the segment from its position to the end of
its pending *Move* (hub #1651; shared by the pieces of `half_lateral_exit`). Moved above
`HalfExitAt` by the coordinator ruling of 19 Dec 2026 for #4857. -/
def halfPath {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (u : ℕ) (i : Fin n) : Set P :=
  segment ℝ (r.posAt u i) (pcPend r u i)

/-- Every moving robot that is co-radial with another robot is the closest to the centre on its
ray (`ClosestCoRadial`). At the first Half-disk exit the moving co-radial robots are the waiting
`π/3` turn and the case-B refill legs, both selected as the closest robot of their ray by procedure
Half-disk (p. 36); a lateral or inner leg of class 2 starts from a robot co-radial with no other
robot. Producer repair of 19 Dec 2026 for the #4857 finding (a closer co-radial robot could
otherwise turn first, while the lateral robot still waits on `SEC/3`). -/
def MoversClosest {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t : ℕ) : Prop :=
  ∀ i, pcPend r t i ≠ r.posAt t i → IsCoRadialPt (cfgAt r t) (r.posAt t i) →
    ClosestCoRadial (cfgAt r t) (r.posAt t i)

/-- Time `t4` of Lemma 5.3.6 (p. 63): the configuration is not Central and not Half-disk, every
robot is frozen, on an `EarlyRadial` leg, on a `HalfLateral` or `HalfInner` leg (`HalfInner`: ruling
of 18 Dec 2026, option (b); co-radial with some robot when it does not start inside `SED/3`,
finding of #2301) or on a `HalfRefill` leg, and if the configuration is not
Co-radial the legs are clean (`LegsClean`, the hypothesis of `radial_interior_freezes`), and the
non-radial legs are pairwise apart (`TurnsApart`, ruling of 18 Dec 2026), and the non-radial legs
starting outside the open `SED/3` stay wide of the other occupied rays (`TurnsWide`, repair of
19 Dec 2026 for #4857; added as the last conjunct so that the positional uses `.1`, `.2.1`,
`.2.2.1`, `.2.2.2.1` of the callers are unchanged), and the residual legs are pairwise disjoint
(the hypothesis of Lemma 5.3.5, p. 60, that pending trajectories do not meet; ruling of
19 Dec 2026 on the #4857 finding: a `HalfRefill` leg may otherwise pass a frozen co-radial robot,
and radial order fails at `t4`; proved at the first exit by `halfPath_disj_step`), and every moving
co-radial robot is the closest on its ray (`MoversClosest`, last conjunct, repair of 19 Dec 2026 for
#4857; it gives `IsCoRadialPt S x → ClosestCoRadial S x` for the lateral and inner legs). -/
def HalfExitAt {n : ℕ} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (t : ℕ) : Prop :=
  ¬ IsCentral (cfgAt r t) ∧ ¬ IsHalfDisk (cfgAt r t) ∧
    (∀ i, pcPend r t i = r.posAt t i ∨ EarlyRadial (cfgAt r t) (r.posAt t i) (pcPend r t i) ∨
      ((HalfLateral (cfgAt r t) (r.posAt t i) (pcPend r t i) ∨
          HalfInner (cfgAt r t) (r.posAt t i) (pcPend r t i)) ∧
        (¬ InInt3 (cfgAt r t) (r.posAt t i) → IsCoRadialPt (cfgAt r t) (r.posAt t i))) ∨
      HalfRefill (cfgAt r t) (r.posAt t i) (pcPend r t i)) ∧
    (¬ IsCoRadial (cfgAt r t) → LegsClean (center (cfgAt r t)) (r.posAt t) (pcPend r t)) ∧
    TurnsApart r t ∧ TurnsWide r t ∧ (∀ i j, i ≠ j → Disjoint (halfPath r t i) (halfPath r t j)) ∧
    MoversClosest r t

/-- Every principal ray of `S` holds at least two robots. Procedure Half-disk (p. 36) then never
re-enters its case A: a case-B mover is the robot of smallest angular distance from the ray's robot
on `SEC`, which is a robot of the ray itself, so it moves radially and the line keeps its robots.
Case A ends in this situation (the short ray keeps its two robots, the long ray keeps at least two
of its three or more). Coordinator restub of hub #1298, 18 Dec 2026. -/
def RaysTwo (S : Finset P) : Prop :=
  ∀ v, IsPrincipalDir S v → ∀ s : ℝ, (s = 1 ∨ s = -1) → 2 ≤ (rayPts S v s).card

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
