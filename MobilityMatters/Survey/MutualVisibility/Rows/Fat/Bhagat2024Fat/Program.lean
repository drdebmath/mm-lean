module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Stmts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!
# Mutual visibility, fat robots, ASYNC, rigid, one axis: the program of [Bhagat2024Fat] §3 (S1)

Piece S1 of hub task #3395 (split of `bhagat_solver`, plan of hub task #924 approved 11 Dec 2026).
The program is **fully defined** here (stub definitions are text-locked); the pieces S2-S8 are
stated about it.  Local coordinates of the one-axis frame: `x 1` is the common North axis, `x 0`
may be reflected, the unit is known (scale 1), the origin is arbitrary (the rule only reads
differences, `bRule_translate`).  `O` is the robot's view: its own entry and the robots in sight,
with their colours (access `both`).

**Colours (21, a constant palette).**  [Bhagat2024Fat] uses `off, vertical move, horizontal move,
horizontal alignment move, pivot, free, moving, vertex, expansion, expand moving, pivot expand
moving`.  Here `moving` is split by stage (`align1`, `align2` for the alignment process, `mv1`-`mv4`
for the three halting points and the final destination; `align1` is split by the side the
aligner keeps, `align1` and `align1 other`, deviation (xi)), `prefree` is an unconfirmed `free`
(deviation (xii)), `cand`/`mid` mark the robots of the
topmost line before the first vertical move (so that a corner of `HL1(t₀)` is recognised after the
other corner has left the line), and `expanded` marks a pivot that finished its expansion move
until the other pivot has too.  Explicit points replace the paper's "other suitable points".

| source | Lean name | status |
|---|---|---|
| §3 colours (Lemmas 3.3, 3.7, 3.14) | `cOff` … `cMv4`, `pivFam`, `candFam`, `movingS` | DEFINED |
| §3.2 pivots selection (S1, S2, S21, S22), marking of `HL1` | `selectRule`, `IsCorner`, `markCol`, `candRule` | DEFINED |
| §3.3 vertical move, inclined direction (θ_l / 4, 15°), `8⌈l⌉` | `vDest`, `inclAngle`, `inclPt` | DEFINED |
| §3.3 horizontal move (pseudo-positive direction, `8 |V| ⌈dist + d⌉`), alignment | `hDest`, `hSide`, `hmoveRule` | DEFINED |
| §3.4 pivotal line, `O(t)`, `S(t)`, `L_s`, window, half windows, `g` | `pivs`, `TwoPiv`, `cx`, `rad`, `secY`, `hwin`, `gRob` | DEFINED |
| §3.7 FreeSpaceChecking (`a_l ≥ 4`, `b_l ≥ 4`) | `topY`, `arcX`, `FreeS` | DEFINED |
| §3.4 robot selection, alignment process, dodging (halting points `h1`-`h3`, `u_k`) | `DodgeSel`, `AlignSel`, `alignSide`, `alignCol`, `alignTgt`, `upDest`, `upDest'`, `awayLowS`, `upAngle`, `lowGap`, `upAngle'`, `interRule`, `mvRule` | DEFINED (robot selection pp. 90-91, deviation (viii); inclination from robots at or below, deviation (ix), with the level-robot bound `upAngle'` in the dodge branch; `15°` lean of a touching robot when none, deviation (x); side kept by the aligner and free space of the target side, deviation (xi)) |
| §3.4 pivots `free` / `pivot`, §3.5 expansion start | `pivotRule`, `freeRule` | DEFINED (both half windows read, deviation (viii)) |
| §3.5 expansion (vertex move to `S*`, pivots via the circle of the vertex robots) | `vertexRule`, `expRule`, `expandedRule`, `vcX`, `vRad` | DEFINED |
| the rule, the program | `bRule`, `bhagatProg` | DEFINED |
| the rule in global coordinates (side `σ` of the frame), the global view | `gRule`, `gviewF` | DEFINED |
| the colour of a robot in a run | `colAt` | DEFINED |
| palette size (21) | `bhagatProg_c` | PROVED |
| translation equivariance of the rule | `bRule_translate` | PROVED |

Deviations from the source, recorded: (i) no termination (§3.6): the model has no halt, robots
keep their colour and stay; (ii) `moving` split by stage, `cand`/`mid`/`expanded` added (constant
palette kept); (iii) the expansion centre is read as the centre on the pivotal line equidistant
from the `vertex` robots (`vcX`), the paper's "circle through the vertex robots"; (iv) an upward
move from a contact on the side away from the target uses the inclined direction (`upDest`), as
the paper does for `h1`, also for the alignment move.
Fidelity (ruling 11 Dec 2026): (a) contact at arrival is a collision in the model
(`.touchAtRest`), not in the source; (b) sight is `SeesFatBoundary` (closed discs);
(c) no halt.
(v) `hmoveRule` waits while a `cand`/`vertical move` robot is seen, so that the lower corner
aligns with the higher one under ASYNC (the source's alignment text, p. 89, assumes the other
corner has finished; #3405 finding, coordinator ruling 11 Dec 2026).
(vi) `pivotRule`: a pivot that sees two pivots and is below the pivotal line `pY` turns
`horizontal move` (colour only, no move), so that a lower pivot realigns with a corner that pivoted
higher later under ASYNC (#3405 retry finding, coordinator ruling 11 Dec 2026 15:0x).
(vii) `hmoveRule`: before turning `pivot`, a corner also waits (`horizontal move`) while it sees a
`mid` robot and a robot of `hl2S` (the next seen line below it) that is still `off`.  It reads
[Bhagat2024Fat] §3.2 case S1, p. 87 ("r_i and r_j, the two corner robot positions on HL1(t0), are
selected as the pivots"): a corner may show `pivot` only once its start line is marked, so that the
far corner is not taken for the second pivot of case S2 (`selectRule` branch 4) while a hidden
line-mate is still `off` (#3405 2nd-retry finding, k = 4 schedule, coordinator ruling 11 Dec 2026
22:xx).  Liveness (argued): while the corner `a` waits it shows `horizontal move` ∈ `moverS1` and
is the only robot above the topmost start line HL1 that is not `cand`/`vertical move`; the robots
of HL1 still `off` see `a` (from height ≥ 8 the top point of every disc of HL1 is visible over its
line-mates) and the robots above them are in `moverS1`, so an `off` robot of HL1 next to a marked
one takes `selectRule` branch 2 and marks itself (`mid`, or `cand` at the far corner); `a`'s
neighbour on HL1 is marked (`candRule` needed it), so the marking spreads along HL1 one robot at a
time.  Branch 4 cannot fire meanwhile (it needs every robot above to be `pivot`, and `a` is
`horizontal move`).  Once HL1 holds no `off` robot the guard is false; the far corner `b` is then
`cand`/`vertical move`/`horizontal move`/`pivot`, and `a` waits or aligns by the earlier branches,
as in (v), (vi).  If `b` is lower than `a`, `hl2S` is `b`'s line, not `off`, and `a` turns `pivot`;
`b` is then demoted by (vi) and aligns with `a`.  k = 4 trace (a=(0,0), m1=(3,0), m2=(6,0),
b=(10,0)): at its `hmoveRule` Look `a` sees `m1` `mid` and `m2`, `b` `off` on HL1 → waits; `b`
cannot take branch 4 (`a` not `pivot`) and stays `off` until `m2` marks; `m2` sees `a` above and
`m1` `mid` → `mid`; `b` sees `m2` `mid` → `cand` (corner) → `vertical move`; `a` waits on `b` by
(v) and aligns with `b`'s line by the first branch.  Case S2 has no `mid` robot (#3443), so the
guard never fires there.
(viii) Robot selection of the alignment process, [Bhagat2024Fat] §3.4, pp. 90-91 ("Half-window
segment (v_i, g) does not contain any robot ... Selection of a robot"): the robot at `g`, else the
robot of `L_si(t)` closest to `g`, else, only if `S_i(t)` has free space and `S_j(t)` has none,
the robot of `L_sj(t)` closest to `g`.  `AlignSel` now reads this literally: it never selects a
robot while a half window holds a robot (`hwin O 1 = ∅ ∧ hwin O (-1) = ∅`; a robot in a half
window dodges instead), and it takes a robot from the side `j` opposite to the free pivot only if
`S_j(t)` has no free space (`¬ FreeS O j`).  The source leaves open when a `free` pivot whose
side receives no robot turns back to `pivot`; here a pivot turns `free` only when both half
windows are empty (`pivotRule`), and a `free` pivot turns `pivot` once either half window holds a
robot and no aligning robot is seen (`freeRule`), so that the robot placed in a half window then
sees both pivots `pivot` and dodges (`DodgeSel`).  This removes the #3417 finding (k = 3: with
free space on both sides the earlier `AlignSel` re-selected the robot sitting in its own half
window when the other pivot was `free`, so it moved between the half windows, never saw both
pivots `pivot`, climbed above `L_p` and was never placed; coordinator ruling 11 Dec 2026 23:5x).
(ix) Inclination of the upward moves of intermediate robots (dodging to `h1`, alignment), `upDest`.
[Bhagat2024Fat] p. 91 defines the inclined direction from `R_i`, the robots seen in `V_ik^-`
(the half plane away from the touching robot).  Read literally over the view, that set contains
the pivot of the target side, which is above `p` (on `L_p`); its elevation makes `θ > 0`, so the
move leans outward at `θ/4` and approaches a robot just below `L_s` on the outward side whose
elevation lies in `(-θ/4, 0)`, to distance `< 2` (#3464 finding, view: `p = (0,0)`, touching
`(-2,0)`, `c = (2,-1/100)`, pivots `(-14,9)`, `(12,9)`; same move in the alignment, #3465;
coordinator ruling 12 Dec 2026 02:2x).  Here, as in `vDest` (where every seen robot is below the
mover), the angle is taken only from the robots of `awayS` at or below `p` (`awayLowS`, angle
`upAngle` = `θ/4` with `θ` the least depression among them), so the move never leans towards a
robot below; when that set is empty the angle is the source's `15°` (deviation (x)).
`inclAngle`/`inclPt` (used by `vDest`) are unchanged.
(x) Mirrored touching pair, `upDest` ([Bhagat2024Fat] p. 91: the inclined direction is taken
whenever the robot touches a robot, `15°` when `R_i` is empty).  With (ix) as first restubbed, an
empty `awayLowS` gave a vertical move.  Two `off` robots touching across `g`, `i = (cx+1, L_s)`,
`j = (cx-1, L_s)`, both pivots `pivot`, have mirror-image views; both are selected (`DodgeSel`,
each nearest `v_s` on its half window) and both moved vertically, in parallel at distance exactly
`2`: a collision in the model, where contact is allowed only at rest (#3464 finding, compiled
witness `ownscratch/lane2/3464-mirror.lean` `dodge_mirror_touch`; coordinator ruling 12 Dec 2026
06:4x).  Any view-level rule moves a mirrored pair as mirror images, so the partners must
diverge.  Now a robot that touches a robot not on the side `t` always takes the inclined branch
of `upDest`, leaning to the side `t` (away from that robot); with `awayLowS` empty the angle is the
source's `15°` (`upAngle`), so the horizontal shift is `3 tan 15° ≈ 0.80`.  On the witness view the
two paths separate (distance `> 2` as soon as one robot has started, `2 + 1.61` at the end); the
lean approaches only robots above `p` on the side `t`; against the side pivot (radius `≥ 7`,
`ArrangedReady` (f′)) the scans `ownscratch/lane2/h2scan.py` (lean up to `3 tan(π/8)`) and
`ownscratch/lane1/updest_x_scan.py` give the same clearance as the vertical move for a robot at
least `5` below `L_p`, and at least `7/2 - 0.80 > 2` horizontally for a robot aligned at the middle
of a half window.  A robot that touches only robots on the side `t` still moves vertically.
(ix′) Level robots in the dodge branch (decision 400; decisions 413, 415; #4037 `UpAngleFeas`;
coordinator ruling 16 Dec 2026 20:5x item (3)).  With `upAngle`, one robot of `awayLowS` level with
the mover gives the angle `0`, and two touching dodgers on the two sides of the centre then move in
parallel at distance exactly `2` (witness W3815b).  The dodge branch of `interRule` now uses
`upDest'`, whose angle `upAngle'` is a quarter of the least bound `lowGap` over `awayLowS`: the
depression of a robot strictly below, `arccos (2/d)` for a level robot at distance `d` (`15°` when
`awayLowS` is empty).  It equals `upAngle` when no level robot is on the lean side.  The alignment
branch keeps `upDest` (two touching level robots are never both selected by `AlignSel` when
the target side has free space, as the guard of `interRule` asks since (xi),
`UpAngleFeas.align_no_level_pair`).  [Bhagat2024Fat] p. 87 reads `R_i` over all visible robots of
the half plane, pivots included; that literal reading is the one refuted by the #3464 finding (see
(ix)), so `upAngle'` keeps the restriction to robots at or below the mover.
(xi) Side kept by an aligning robot, and free space of its target side (coordinator ruling 16 Dec
2026 20:5x item (1), W3721V).  [Bhagat2024Fat] pp. 90-91 fixes the side `i` at the selection ("after
reaching `x`, `r_k` moves to the middle point of `(v_i', g')`") and does not say how the robot keeps
`i` across its next *Look*.  Recomputing `alignSide` at the second *Look* is wrong under ASYNC: once
both `free` lights are back to `pivot` the side falls through to `-1`, and a stale aligner was sent
onto the point where another aligner had landed (W3721V, from a legal start, no expansion, no
reflected frame).  (mem) The side is kept in the light, relative to the robot's own landing point,
so that it survives a reflected frame at the next *Look* (frames may be re-chosen at every
activation): `align1` means "the side of my position", `align1 other` (`cAlign1o`) "the side
opposite to my position" (`alignCol`, from the side of the landing point `upDest p O s 3`).  A robot
that lands on the centre line (the robot at `g` moving vertically) has no side of its own; it
recomputes `alignSide` (`alignTgt`); it was the only robot selected from its line (the others see it
at `g`, `gRob O = ∅` fails for them), so no other aligner of its line can land at its target.
One colour is added (19 → 20).  (afree) The alignment branch of `interRule` also requires free
space on the target side, `FreeS O (alignSide p O)` (the source's purpose: fill the free space of
`S_i(t)`; its third selection case already reads it).  It is put in the guard of `interRule`, not
in `AlignSel`, so that `AlignSel` and the accepted clause `ArrangedInv.LookPart` keep their
statements.  The new colour is `moving` (`movingS`), and `freeRule` reads it as it reads `align1`.
Simulation (evidence, not proof; `ownscratch/lane3/xi`): with (xi) and the dodge angle of (ix′), no
reservation conflict in W3721V, in the arranged trace W (which needs (afree)), nor in 3251 random
runs with touching robots; without the repair the same generator gives conflicts.

(xii)-(xiv): coordinator rulings of 22 Dec 2026 on #3721 (candidate 07:2x, edit 09:0x).
(xii) Confirmed `free` (one colour added, 20 → 21).  [Bhagat2024Fat] §3.4 turns a pivot `free` when it
sees free space and no `moving` robot; the text argues with current configurations.  Under ASYNC a
pivot could compute `free` from an old view while a robot that had seen both pivots `pivot` was about
to dodge, and an alignment then ran against that dodge (schedules W3721K, W3721L).  Now `pivotRule`
outputs `prefree` where it output `free`, and a `prefree` pivot looks again (`prefreeRule`): the same
guard `FreeOk` gives `free`, otherwise `pivot`.  `DodgeSel` needs both pivots `pivot`, so no robot
starts a dodge from a view taken after the light shows `prefree`, and one selected before is seen at
the second *Look*.  `FreeOk` also asks that no seen pivot is in an expansion (`expansion`, `pivot
expand moving`, `expanded`).  Cost: one more epoch before `free`.
(xiii) A half window blocks only on a side with free space (`HBlock`), in `FreeOk`, `freeRule` and
`AlignSel`.  A robot on the half window of a side without free space neither dodges (`DodgeSel` asks
for `FreeS`) nor leaves, so with (viii) as first written it stopped the alignment towards the other
side for ever.  In `AlignSel` the third case of (viii) (a robot of the side `j` for the side `i`) no
longer asks `¬ FreeS O j` of the robot's own view: a nearer `vertex` robot can hide a farther one, so
that the robot sees free space where the pivot of `S_j(t)` does not, and no robot moved (n = 7).  The
light says it already: `alignSide` takes the other side only if the own pivot does not show `free`.
(xiv) The third halting point `h3` is at height at least `1` above `L_p` (`h3Y`).  The paper puts it
at the topmost position of the arc; with both arcs empty that is `L_p` itself, two dodging robots
then stand on `L_p` between the pivots, each hides the far pivot from the other, and neither moves
again (n = 9).
(xv) What blocks a selection (coordinator rulings of 23 Dec 2026 on #6304, #6340).  `FreeOk` and `freeRule`
ask `¬ HBlock` on both sides as in (xiii); `AlignSel` asks it for the target side only, and that the robot
is not itself on a half window with free space.  A robot outside the window may see a robot on the other
half window and not see that the arc of that side is full; with `¬ HBlock` on both sides no robot
moved again (n = 1029, numerical).  That no half window of a side with free space holds a robot of
the highest line at a selection is proved for the runs (`PrefreeWindow.NoHBFree`, `line_clear`).
Evidence for (xii)-(xiv), not proof (`ownscratch/lane7/x3721W`): 19700 small cuts, 15.0M states, no
collision, no dead state, no cycle.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts

noncomputable section

/-- The colours of the lights. -/
abbrev Col := Fin 21

/-- `off` (initial). -/
def cOff : Col := 0
/-- A corner of the topmost line, marked before its vertical move. -/
def cCand : Col := 1
/-- A non-corner robot of the topmost line. -/
def cMid : Col := 2
/-- `vertical move`. -/
def cVmove : Col := 3
/-- `horizontal move`. -/
def cHmove : Col := 4
/-- `horizontal alignment move`. -/
def cAmove : Col := 5
/-- `pivot`. -/
def cPivot : Col := 6
/-- `free`. -/
def cFree : Col := 7
/-- `expansion`. -/
def cExpansion : Col := 8
/-- `pivot expand moving`. -/
def cPemove : Col := 9
/-- A pivot that finished its expansion move. -/
def cExpanded : Col := 10
/-- `vertex`. -/
def cVertex : Col := 11
/-- `expand moving`. -/
def cEmove : Col := 12
/-- `moving`, alignment process, vertical stage. -/
def cAlign1 : Col := 13
/-- `moving`, alignment process, horizontal stage. -/
def cAlign2 : Col := 14
/-- `moving`, towards the first halting point. -/
def cMv1 : Col := 15
/-- `moving`, towards the second halting point. -/
def cMv2 : Col := 16
/-- `moving`, towards the third halting point. -/
def cMv3 : Col := 17
/-- `moving`, towards the destination on `S(t)`. -/
def cMv4 : Col := 18
/-- `moving`, alignment process, vertical stage, towards the side opposite to the robot's own
position (deviation (xi)). -/
def cAlign1o : Col := 19
/-- A pivot that saw free space and looks once more before it turns `free` (deviation (xii)). -/
def cPrefree : Col := 20

/-- The colours of a pivot after its adjustment. -/
def pivFam : Finset Col := {cPivot, cPrefree, cFree, cExpansion, cPemove, cExpanded}
/-- The colours of a pivot during its adjustment. -/
def candFam : Finset Col := {cCand, cVmove, cHmove, cAmove}
/-- The colours of a pivot that left the topmost line. -/
def moverS1 : Finset Col := {cVmove, cHmove, cAmove, cPivot}
/-- The `moving` colours of the intermediate adjustment and expansion phases. -/
def movingS : Finset Col := {cAlign1, cAlign2, cMv1, cMv2, cMv3, cMv4, cEmove, cAlign1o}

/-- The sign of a real number (`0` at `0`). -/
def sgn (a : ℝ) : ℝ := if 0 < a then 1 else if a < 0 then -1 else 0

/-! ## Views -/

/-- The seen robots other than the own point. -/
def oth (p : P) (O : Finset (P × Col)) : Finset (P × Col) := O.filter (fun x => x.1 ≠ p)
/-- The seen robots strictly above `p`. -/
def aboveS (p : P) (O : Finset (P × Col)) : Finset (P × Col) :=
  (oth p O).filter (fun x => p 1 < x.1 1)
/-- The seen robots strictly below `p`. -/
def belowS (p : P) (O : Finset (P × Col)) : Finset (P × Col) :=
  (oth p O).filter (fun x => x.1 1 < p 1)
/-- The seen robots on the horizontal line of `p`, other than `p`. -/
def lineS (p : P) (O : Finset (P × Col)) : Finset (P × Col) :=
  (oth p O).filter (fun x => x.1 1 = p 1)
/-- The seen robots touching the robot at `p`. -/
def touchS (p : P) (O : Finset (P × Col)) : Finset (P × Col) :=
  (oth p O).filter (fun x => dist x.1 p = 2)

/-- `p` is a corner of its line: no seen robot of its line on one of its sides. -/
def IsCorner (p : P) (O : Finset (P × Col)) : Prop :=
  ¬ ((∃ x ∈ lineS p O, x.1 0 < p 0) ∧ (∃ x ∈ lineS p O, p 0 < x.1 0))

/-- The distance to the nearest seen robot (`1` when none). -/
def nearD (p : P) (O : Finset (P × Col)) : ℝ :=
  if h : (oth p O).Nonempty then (oth p O).inf' h (fun x => dist x.1 p) else 1
/-- The distance to the farthest seen robot (`0` when none). -/
def farD (p : P) (O : Finset (P × Col)) : ℝ :=
  if h : (oth p O).Nonempty then (oth p O).sup' h (fun x => dist x.1 p) else 0

/-! ## §3.3 Pivots adjustment -/

/-- `R_i` of the inclined direction: seen robots in the open half plane away from the side `κ`
(the side of the touching robot) or on the own vertical. -/
def awayS (p : P) (O : Finset (P × Col)) (κ : ℝ) : Finset (P × Col) :=
  (oth p O).filter (fun x => κ * (x.1 0 - p 0) ≤ 0)

/-- The angle of the inclined direction with North: `θ_l / 4`, `θ_l` the angle of the tangent at
the highest contact direction `q_l` with the vertical; `15°` when `R_i` is empty. -/
def inclAngle (p : P) (O : Finset (P × Col)) (κ : ℝ) : ℝ :=
  if h : (awayS p O κ).Nonempty then
    Real.arccos (Real.sqrt (1 - ((awayS p O κ).sup' h (fun x => (x.1 1 - p 1) / dist x.1 p)) ^ 2))
      / 4
  else Real.pi / 12

/-- The point at distance `len` from `p` on the inclined ray away from the side `κ`. -/
def inclPt (p : P) (O : Finset (P × Col)) (κ len : ℝ) : P :=
  !₂[p 0 - κ * len * Real.sin (inclAngle p O κ), p 1 + len * Real.cos (inclAngle p O κ)]

open Classical in
/-- **Vertical move** of a pivot on the topmost line: up by `8 ⌈l⌉` (`l` the nearest distance),
along the inclined direction when it touches a robot of its line. -/
def vDest (p : P) (O : Finset (P × Col)) : P :=
  if ∃ x ∈ lineS p O, dist x.1 p = 2 then
    inclPt p O (if ∃ x ∈ lineS p O, dist x.1 p = 2 ∧ p 0 < x.1 0 then 1 else -1)
      (8 * (⌈nearD p O⌉₊ : ℝ))
  else !₂[p 0, p 1 + 8 * (⌈nearD p O⌉₊ : ℝ)]

/-- The seen pivots (adjusting or adjusted) other than `p`. -/
def candS (p : P) (O : Finset (P × Col)) : Finset (P × Col) :=
  (oth p O).filter (fun x => x.2 ∈ candFam ∨ x.2 ∈ pivFam)
/-- The height of the next seen line below `p` (`HL2` for a robot of `HL1`). -/
def hl2Y (p : P) (O : Finset (P × Col)) : ℝ :=
  if h : (belowS p O).Nonempty then (belowS p O).sup' h (fun x => x.1 1) else p 1
/-- The seen robots of that line. -/
def hl2S (p : P) (O : Finset (P × Col)) : Finset (P × Col) :=
  (belowS p O).filter (fun x => x.1 1 = hl2Y p O)
/-- The largest horizontal distance from `p` to a seen robot of that line. -/
def hl2Far (p : P) (O : Finset (P × Col)) : ℝ :=
  if h : (hl2S p O).Nonempty then (hl2S p O).sup' h (fun x => |x.1 0 - p 0|) else 0

open Classical in
/-- The pseudo-positive direction of the `X` axis: away from another pivot when one is seen,
else away from the farthest robot of the next line (`+1` on a tie or when it is vertical). -/
def hSide (p : P) (O : Finset (P × Col)) : ℝ :=
  if (candS p O).Nonempty then (if ∃ x ∈ candS p O, x.1 0 < p 0 then 1 else -1)
  else if ∃ x ∈ hl2S p O, |x.1 0 - p 0| = hl2Far p O ∧ p 0 < x.1 0 then -1 else 1

/-- **Horizontal move**: `8 |V| ⌈dist(r_i, r_k) + d⌉` along the pseudo-positive direction. -/
def hDest (p : P) (O : Finset (P × Col)) : P :=
  !₂[p 0 + hSide p O * (8 * ((oth p O).card : ℝ) * (⌈farD p O + (p 1 - hl2Y p O)⌉₊ : ℝ)), p 1]

/-! ## §3.4 The pivots, the semicircle, the secondary line -/

/-- The seen robots with a pivot colour (the own entry included). -/
def pivs (O : Finset (P × Col)) : Finset (P × Col) := O.filter (fun x => x.2 ∈ pivFam)
/-- Least `x` of the pivots. -/
def pxMin (O : Finset (P × Col)) : ℝ :=
  if h : (pivs O).Nonempty then (pivs O).inf' h (fun x => x.1 0) else 0
/-- Largest `x` of the pivots. -/
def pxMax (O : Finset (P × Col)) : ℝ :=
  if h : (pivs O).Nonempty then (pivs O).sup' h (fun x => x.1 0) else 0
/-- Least `y` of the pivots. -/
def pyMin (O : Finset (P × Col)) : ℝ :=
  if h : (pivs O).Nonempty then (pivs O).inf' h (fun x => x.1 1) else 0
/-- The pivotal line `L_p` (largest `y` of the pivots). -/
def pY (O : Finset (P × Col)) : ℝ :=
  if h : (pivs O).Nonempty then (pivs O).sup' h (fun x => x.1 1) else 0
/-- Two pivots are seen, on one horizontal line. -/
def TwoPiv (O : Finset (P × Col)) : Prop := (pivs O).card = 2 ∧ pyMin O = pY O
/-- The `x` of the centre `O(t)` of `S(t)`. -/
def cx (O : Finset (P × Col)) : ℝ := (pxMin O + pxMax O) / 2
/-- The radius of `S(t)`. -/
def rad (O : Finset (P × Col)) : ℝ := (pxMax O - pxMin O) / 2
/-- The `x` of the pivot of side `s`. -/
def pivX (O : Finset (P × Col)) (s : ℝ) : ℝ := if 0 < s then pxMax O else pxMin O
/-- The pivot of side `s` shows the colour `c`. -/
def PivCol (O : Finset (P × Col)) (s : ℝ) (c : Col) : Prop :=
  ∃ x ∈ pivs O, 0 < s * (x.1 0 - cx O) ∧ x.2 = c
/-- Both pivots show `pivot`. -/
def BothPivot (O : Finset (P × Col)) : Prop := PivCol O 1 cPivot ∧ PivCol O (-1) cPivot

/-- The `vertex` robots on the arc `S_s(t)` (side `s`, on or above `L_p`). -/
def arcS (O : Finset (P × Col)) (s : ℝ) : Finset (P × Col) :=
  O.filter (fun x => x.2 = cVertex ∧ 0 < s * (x.1 0 - cx O) ∧ pY O ≤ x.1 1)
/-- The height of `r_l`, the robot of `S_s(t)` nearest to `u` (the pivot when none). -/
def topY (O : Finset (P × Col)) (s : ℝ) : ℝ :=
  if h : (arcS O s).Nonempty then max (pY O) ((arcS O s).sup' h (fun x => x.1 1)) else pY O
/-- The `x` of the point of `S(t)` at height `y` on side `s`. -/
def arcX (O : Finset (P × Col)) (s y : ℝ) : ℝ := cx O + s * Real.sqrt (rad O ^ 2 - (y - pY O) ^ 2)
/-- **FreeSpaceChecking** (§3.7): `a_l ≥ 4` and `b_l ≥ 4`. -/
def FreeS (O : Finset (P × Col)) (s : ℝ) : Prop :=
  5 ≤ s * (arcX O s (topY O s) - cx O) ∧ 4 ≤ pY O + rad O - topY O s

/-- The seen robots below `L_p`. -/
def lowS (O : Finset (P × Col)) : Finset (P × Col) := O.filter (fun x => x.1 1 < pY O)
/-- The secondary line `L_s`. -/
def secY (O : Finset (P × Col)) : ℝ :=
  if h : (lowS O).Nonempty then (lowS O).sup' h (fun x => x.1 1) else pY O
/-- The seen robots on `L_s`. -/
def onSec (O : Finset (P × Col)) : Finset (P × Col) :=
  (lowS O).filter (fun x => x.1 1 = secY O)
/-- The seen robots on the half window segment `(v_s, g)`. -/
def hwin (O : Finset (P × Col)) (s : ℝ) : Finset (P × Col) :=
  (onSec O).filter (fun x => 0 < s * (x.1 0 - cx O) ∧ s * (x.1 0 - pivX O s) < 0)
/-- The seen robots at `g`. -/
def gRob (O : Finset (P × Col)) : Finset (P × Col) := (onSec O).filter (fun x => x.1 0 = cx O)
/-- No seen robot has a `moving` colour. -/
def NoMoving (O : Finset (P × Col)) : Prop := ∀ x ∈ O, x.2 ∉ movingS
/-- No seen robot of the open half plane `VS_s` has a `moving` colour. -/
def NoMovingSide (O : Finset (P × Col)) (s : ℝ) : Prop :=
  ∀ x ∈ O, x.2 ∈ movingS → ¬ 0 < s * (x.1 0 - cx O)

/-! ## §3.4 Intermediate robots -/

/-- `R_i` of an upward move of an intermediate robot: the robots of `awayS` at or below the own
line (deviation (ix)). -/
def awayLowS (p : P) (O : Finset (P × Col)) (κ : ℝ) : Finset (P × Col) :=
  (awayS p O κ).filter (fun x => x.1 1 ≤ p 1)

/-- The angle with North of the inclined upward move: `θ / 4`, `θ` the least depression of a robot
of `awayLowS` (deviation (ix)); the source's `15°` when none (deviation (x)). -/
def upAngle (p : P) (O : Finset (P × Col)) (κ : ℝ) : ℝ :=
  if h : (awayLowS p O κ).Nonempty then
    Real.arccos (Real.sqrt (1 - ((awayLowS p O κ).sup' h (fun x => (x.1 1 - p 1) / dist x.1 p)) ^ 2))
      / 4
  else Real.pi / 12

open Classical in
/-- An upward move by `h` towards the side `t`: along the inclined direction (angle `upAngle`,
leaning to the side `t`) when the robot touches a robot not on the side `t`; vertical otherwise
(deviations (ix), (x)). -/
def upDest (p : P) (O : Finset (P × Col)) (t h : ℝ) : P :=
  if ∃ x ∈ touchS p O, t * (x.1 0 - p 0) ≤ 0 then
    !₂[p 0 + t * (h / Real.cos (upAngle p O (-t))) * Real.sin (upAngle p O (-t)),
      p 1 + h / Real.cos (upAngle p O (-t)) * Real.cos (upAngle p O (-t))]
  else !₂[p 0, p 1 + h]

/-- The bound a robot `x` at or below `p` puts on the lean towards it: its depression when it is
strictly below, `arccos (2/d)` when it is level at distance `d` (deviation (ix′)). -/
def lowGap (p x : P) : ℝ :=
  if x 1 < p 1 then Real.arccos (Real.sqrt (1 - ((x 1 - p 1) / dist x p) ^ 2))
  else Real.arccos (2 / dist x p)

/-- The angle with North of the inclined upward move of a dodging robot: a quarter of the least
bound `lowGap` over `awayLowS`, `15°` when it is empty (deviation (ix′)). -/
def upAngle' (p : P) (O : Finset (P × Col)) (κ : ℝ) : ℝ :=
  if h : (awayLowS p O κ).Nonempty then (awayLowS p O κ).inf' h (fun x => lowGap p x.1) / 4
  else Real.pi / 12

open Classical in
/-- The upward move by `h` of a dodging robot, leaning to the side `t`: `upDest` with the angle
`upAngle'` (deviation (ix′)). -/
def upDest' (p : P) (O : Finset (P × Col)) (t h : ℝ) : P :=
  if ∃ x ∈ touchS p O, t * (x.1 0 - p 0) ≤ 0 then
    !₂[p 0 + t * (h / Real.cos (upAngle' p O (-t))) * Real.sin (upAngle' p O (-t)),
      p 1 + h / Real.cos (upAngle' p O (-t)) * Real.cos (upAngle' p O (-t))]
  else !₂[p 0, p 1 + h]

/-- The half window of side `s` holds a robot and its side has free space (deviation (xiii)). -/
def HBlock (O : Finset (P × Col)) (s : ℝ) : Prop := (hwin O s).Nonempty ∧ FreeS O s

open Classical in
/-- The side of `S(t)` an aligning robot is moved to: its own side if that pivot is `free`, else
the side whose pivot is `free` (`+1` first). -/
def alignSide (p : P) (O : Finset (P × Col)) : ℝ :=
  if sgn (p 0 - cx O) ≠ 0 ∧ PivCol O (sgn (p 0 - cx O)) cFree then sgn (p 0 - cx O)
  else if PivCol O 1 cFree then 1 else -1

/-- The colour of a selected aligner (deviation (xi)): `align1 other` when its landing point
`upDest p O (alignSide p O) 3` lies on the side opposite to `alignSide p O`, else `align1`. -/
def alignCol (p : P) (O : Finset (P × Col)) : Col :=
  if sgn (upDest p O (alignSide p O) 3 0 - cx O) = - alignSide p O then cAlign1o else cAlign1

/-- `alignCol` is `align1` or `align1 other`. -/
theorem alignCol_cases (p : P) (O : Finset (P × Col)) :
    alignCol p O = cAlign1 ∨ alignCol p O = cAlign1o := by
  unfold alignCol; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- `alignCol` avoids every set avoiding both aligning colours of the first stage. -/
theorem alignCol_not_mem (p : P) (O : Finset (P × Col)) {S : Finset Col} (h1 : cAlign1 ∉ S)
    (h2 : cAlign1o ∉ S) : alignCol p O ∉ S := by
  rcases alignCol_cases p O with h | h <;> rw [h] <;> assumption

/-- `alignCol` differs from every colour other than the two aligning colours of the first stage. -/
theorem alignCol_ne (p : P) (O : Finset (P × Col)) {c : Col} (h1 : cAlign1 ≠ c)
    (h2 : cAlign1o ≠ c) : alignCol p O ≠ c := by
  rcases alignCol_cases p O with h | h <;> rw [h] <;> assumption

/-- The side an `align1` / `align1 other` robot moves to at its next *Look* (deviation (xi)): the side
of its position, resp. the opposite one; on the centre line, `alignSide`. -/
def alignTgt (p : P) (col : Col) (O : Finset (P × Col)) : ℝ :=
  if sgn (p 0 - cx O) = 0 then alignSide p O
  else if col = cAlign1o then - sgn (p 0 - cx O) else sgn (p 0 - cx O)

/-- **Selection for the alignment process** ([Bhagat2024Fat] pp. 90-91): no `moving` robot, a
`free` pivot, no robot on the half window of the target side (`HBlock`), and the robot not on the half
window of its own side if that side has free space; the robot at `g`, or the robot of its side closest
to `g`, taken for the other side only if that side has no robot of `L_s` (deviations (viii), (xiii),
(xv); `alignSide` takes the other side only if the own pivot is not `free`). -/
def AlignSel (p : P) (O : Finset (P × Col)) : Prop :=
  NoMoving O ∧ (PivCol O 1 cFree ∨ PivCol O (-1) cFree) ∧
  ¬ HBlock O (alignSide p O) ∧
  ¬ (sgn (p 0 - cx O) * (p 0 - pivX O (sgn (p 0 - cx O))) < 0 ∧ FreeS O (sgn (p 0 - cx O))) ∧
  (p 0 = cx O ∨
    (gRob O = ∅ ∧
      (∀ x ∈ onSec O, 0 < sgn (p 0 - cx O) * (x.1 0 - cx O) →
        sgn (p 0 - cx O) * (p 0 - cx O) ≤ sgn (p 0 - cx O) * (x.1 0 - cx O)) ∧
      (alignSide p O = sgn (p 0 - cx O) ∨
        ∀ x ∈ onSec O, ¬ 0 < alignSide p O * (x.1 0 - cx O))))

/-- **Selection for the dodging movements**: on the half window, closest to `v_s`, free space on
`S_s(t)`, no `moving` robot in `VS_s`. -/
def DodgeSel (p : P) (O : Finset (P × Col)) : Prop :=
  sgn (p 0 - cx O) ≠ 0 ∧ sgn (p 0 - cx O) * (p 0 - pivX O (sgn (p 0 - cx O))) < 0 ∧
  (∀ x ∈ hwin O (sgn (p 0 - cx O)), sgn (p 0 - cx O) * (x.1 0 - p 0) ≤ 0) ∧
  FreeS O (sgn (p 0 - cx O)) ∧ NoMovingSide O (sgn (p 0 - cx O))

open Classical in
/-- The rule of an intermediate robot (`off` or `mid`, below `L_p`). -/
def interRule (p : P) (col : Col) (O : Finset (P × Col)) : Col × P :=
  if p 1 ≠ secY O then (col, p)
  else if BothPivot O then
    (if DodgeSel p O then (cMv1, upDest' p O (sgn (p 0 - cx O)) 3) else (col, p))
  else if AlignSel p O ∧ FreeS O (alignSide p O) then
    (if sgn (upDest p O (alignSide p O) 3 0 - cx O) = - alignSide p O then
      (cAlign1o, upDest p O (alignSide p O) 3)
    else (cAlign1, upDest p O (alignSide p O) 3))
  else (col, p)

/-- The height of the third halting point: `topY`, and at least `1` above `L_p` (deviation (xiv)). -/
def h3Y (O : Finset (P × Col)) (s : ℝ) : ℝ := max (topY O s) (pY O + 1)

open Classical in
/-- The dodging movements after the first halting point: `h2` on `L_u` at distance `3` from `L_z`,
`h3` the midpoint of `r_l` and `q_l`, then `u_k` on `S(t)` three above `r_l`; then `vertex`. -/
def mvRule (p : P) (col : Col) (O : Finset (P × Col)) : Col × P :=
  if col = cMv4 then (cVertex, p)
  else if ¬ TwoPiv O then (col, p)
  else if col = cMv1 then (cMv2, !₂[cx O + 3 * sgn (p 0 - cx O), pY O + 1])
  else if col = cMv2 then
    (cMv3, !₂[(arcX O (sgn (p 0 - cx O)) (h3Y O (sgn (p 0 - cx O))) + cx O) / 2,
      h3Y O (sgn (p 0 - cx O))])
  else (cMv4, !₂[arcX O (sgn (p 0 - cx O)) (topY O (sgn (p 0 - cx O)) + 3),
      topY O (sgn (p 0 - cx O)) + 3])

/-! ## §3.2 Pivots selection -/

/-- The height of the highest seen robot above `p`. -/
def aboveY (p : P) (O : Finset (P × Col)) : ℝ :=
  if h : (aboveS p O).Nonempty then (aboveS p O).sup' h (fun x => x.1 1) else p 1
/-- The `x` of the seen robot above `p` (largest when several). -/
def aboveX (p : P) (O : Finset (P × Col)) : ℝ :=
  if h : (aboveS p O).Nonempty then (aboveS p O).sup' h (fun x => x.1 0) else p 0

open Classical in
/-- The mark of a robot of the topmost line: `cand` at a corner, `mid` otherwise. -/
def markCol (p : P) (O : Finset (P × Col)) : Col := if IsCorner p O then cCand else cMid

open Classical in
/-- **Pivots selection** for an `off` robot: S2 (alone on the topmost line: vertical move), S1
(mark the topmost line: corners `cand`), late marking on the old topmost line, S21/S22 (the
farthest robot of `HL2` from the pivot moves up to `HL1`). -/
def selectRule (p : P) (col : Col) (O : Finset (P × Col)) : Col × P :=
  if col ≠ cOff then (col, p)
  else if aboveS p O = ∅ ∧ (∀ x ∈ O, x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid) then
    (if lineS p O = ∅ then (cVmove, vDest p O) else (markCol p O, p))
  else if (aboveS p O).Nonempty ∧ (∀ x ∈ aboveS p O, x.2 ∈ moverS1) ∧
      (∃ x ∈ lineS p O, x.2 = cCand ∨ x.2 = cMid) then (markCol p O, p)
  else if (aboveS p O).card = 1 ∧ (∀ x ∈ aboveS p O, x.2 = cPivot) ∧ (pivs O).card = 1 ∧
      (∀ x ∈ O, x.2 ∉ candFam) ∧
      (∀ x ∈ lineS p O, |x.1 0 - aboveX p O| ≤ |p 0 - aboveX p O|) then
    (cVmove, !₂[p 0, aboveY p O])
  else (col, p)

open Classical in
/-- The rule of an `off` or `mid` robot. -/
def offRule (p : P) (col : Col) (O : Finset (P × Col)) : Col × P :=
  if TwoPiv O ∧ p 1 < pY O then interRule p col O else selectRule p col O

open Classical in
/-- A `cand` corner moves up once every seen robot of its line is marked. -/
def candRule (p : P) (O : Finset (P × Col)) : Col × P :=
  if ∀ x ∈ lineS p O, x.2 = cCand ∨ x.2 = cMid then (cVmove, vDest p O) else (cCand, p)

open Classical in
/-- After the horizontal move: wait for, then align with, a higher pivot; wait while a `cand` or
`vertical move` robot is seen (it may still go higher: coordinator ruling 11 Dec 2026 on the #3405
finding, ASYNC); wait while a `mid` robot is seen and a robot of the next line below is still
`off` (the topmost start line is not fully marked: coordinator ruling 11 Dec 2026 22:xx on the
#3405 2nd-retry finding, deviation (vii)); else `pivot`. -/
def hmoveRule (p : P) (O : Finset (P × Col)) : Col × P :=
  if h : ((oth p O).filter (fun x => x.2 ∈ moverS1 ∧ p 1 < x.1 1)).Nonempty then
    (if ∀ x ∈ (oth p O).filter (fun x => x.2 ∈ moverS1 ∧ p 1 < x.1 1), x.2 = cPivot then
      (cAmove, !₂[p 0, ((oth p O).filter (fun x => x.2 ∈ moverS1 ∧ p 1 < x.1 1)).sup' h
        (fun x => x.1 1)])
    else (cHmove, p))
  else if ∃ x ∈ oth p O, x.2 = cCand ∨ x.2 = cVmove then (cHmove, p)
  else if (∃ x ∈ oth p O, x.2 = cMid) ∧ (∃ x ∈ hl2S p O, x.2 = cOff) then (cHmove, p)
  else (cPivot, p)

/-! ## Pivots and vertex robots (§3.4, §3.5) -/

/-- The guard of `prefree` and `free`: no `moving` robot, free space on the own side, no blocking
half window, no pivot in an expansion. -/
def FreeOk (p : P) (O : Finset (P × Col)) : Prop :=
  NoMoving O ∧ FreeS O (sgn (p 0 - cx O)) ∧ ¬ HBlock O 1 ∧ ¬ HBlock O (-1) ∧
    ∀ x ∈ pivs O, x.2 ≠ cExpansion ∧ x.2 ≠ cPemove ∧ x.2 ≠ cExpanded

open Classical in
/-- A `pivot`: the lower of two seen pivots turns `horizontal move` (colour only; `hmoveRule` then
aligns it with the higher one: coordinator ruling 11 Dec 2026 on the #3405 retry finding, ASYNC);
`free` when its arc has free space and both half windows are empty (alignment process, deviation
(viii)); `expansion`
when neither arc has free space; else stay. -/
def pivotRule (p : P) (O : Finset (P × Col)) : Col × P :=
  if (pivs O).card = 2 ∧ p 1 < pY O then (cHmove, p)
  else if ¬ TwoPiv O ∨ lowS O = ∅ then (cPivot, p)
  else if FreeOk p O then (cPrefree, p)
  else if NoMoving O ∧ ¬ FreeS O 1 ∧ ¬ FreeS O (-1) then (cExpansion, p)
  else (cPivot, p)

open Classical in
/-- A `prefree` pivot turns `free` if the guard still holds at its second *Look*, else `pivot`. -/
def prefreeRule (p : P) (O : Finset (P × Col)) : Col × P :=
  if TwoPiv O ∧ lowS O ≠ ∅ ∧ FreeOk p O then (cFree, p) else (cPivot, p)

open Classical in
/-- A `free` pivot turns `pivot` again once a half window whose side has free space holds a
robot and no aligning robot is seen (either side, deviations (viii), (xiii)). -/
def freeRule (p : P) (O : Finset (P × Col)) : Col × P :=
  if ¬ TwoPiv O ∨ lowS O = ∅ ∨ ¬ FreeS O (sgn (p 0 - cx O)) ∨
      ((HBlock O 1 ∨ HBlock O (-1)) ∧ ∀ x ∈ O, x.2 ≠ cAlign1 ∧ x.2 ≠ cAlign2 ∧ x.2 ≠ cAlign1o)
  then (cPivot, p) else (cFree, p)

/-- The seen `vertex` robots. -/
def verts (O : Finset (P × Col)) : Finset (P × Col) := O.filter (fun x => x.2 = cVertex)

open Classical in
/-- The `x` of the centre of `S*`: the unique point of the own horizontal line equidistant from
the `vertex` robots (`p 0` when it is not unique). -/
def vcX (p : P) (O : Finset (P × Col)) : ℝ :=
  if h : ∃! X : ℝ, ∀ x ∈ verts O, ∀ z ∈ verts O, dist x.1 !₂[X, p 1] = dist z.1 !₂[X, p 1]
  then Classical.choose h.exists else p 0

/-- The radius of `S*`. -/
def vRad (p : P) (O : Finset (P × Col)) : ℝ :=
  if h : (verts O).Nonempty then (verts O).sup' h (fun x => dist x.1 !₂[vcX p O, p 1]) else 0

open Classical in
/-- An `expansion` pivot moves to `S*` along `L_p` once every `vertex` robot is on `S*` (or the
other pivot has moved). -/
def expRule (p : P) (O : Finset (P × Col)) : Col × P :=
  if (∃ x ∈ pivs O, x.1 ≠ p ∧ (x.2 = cPemove ∨ x.2 = cExpanded)) ∨
     (TwoPiv O ∧ (∀ x ∈ O, x.2 ≠ cEmove) ∧
       ∀ x ∈ verts O, dist x.1 !₂[cx O, pY O] = 2 * rad O)
  then (cPemove, !₂[vcX p O + sgn (p 0 - vcX p O) * vRad p O, p 1])
  else (cExpansion, p)

open Classical in
/-- An `expanded` pivot turns `pivot` once the other pivot is `expanded` or `pivot`. -/
def expandedRule (p : P) (O : Finset (P × Col)) : Col × P :=
  if ∃ x ∈ pivs O, x.1 ≠ p ∧ (x.2 = cExpanded ∨ x.2 = cPivot) then (cPivot, p) else (cExpanded, p)

open Classical in
/-- A `vertex` robot moves horizontally to `S*` (twice the radius) when both pivots show
`expansion`. -/
def vertexRule (p : P) (O : Finset (P × Col)) : Col × P :=
  if TwoPiv O ∧ (∀ x ∈ pivs O, x.2 = cExpansion) ∧ dist p !₂[cx O, pY O] ≠ 2 * rad O then
    (cEmove, !₂[cx O + sgn (p 0 - cx O) * Real.sqrt (4 * rad O ^ 2 - (p 1 - pY O) ^ 2), p 1])
  else (cVertex, p)

/-! ## The rule and the program -/

open Classical in
/-- **The rule** on the own point `p`, the own colour `col` and the view `O`. -/
def bRule (p : P) (col : Col) (O : Finset (P × Col)) : Col × P :=
  if col = cOff ∨ col = cMid then offRule p col O
  else if col = cCand then candRule p O
  else if col = cVmove then (cHmove, hDest p O)
  else if col = cHmove then hmoveRule p O
  else if col = cAmove then (cPivot, p)
  else if col = cPivot then pivotRule p O
  else if col = cFree then freeRule p O
  else if col = cPrefree then prefreeRule p O
  else if col = cExpansion then expRule p O
  else if col = cPemove then (cExpanded, p)
  else if col = cExpanded then expandedRule p O
  else if col = cVertex then vertexRule p O
  else if col = cEmove then (cVertex, p)
  else if col = cAlign1 ∨ col = cAlign1o then
    (if TwoPiv O then (cAlign2, !₂[(pivX O (alignTgt p col O) + cx O) / 2, p 1]) else (col, p))
  else if col = cAlign2 then (cOff, p)
  else mvRule p col O

/-- **The program of [Bhagat2024Fat] §3**: 21 colours, `off` at the start, no halt. -/
def bhagatProg : PlaneUniformProgram axes_fat where
  c := 21
  init := fun _ => false
  initLight := cOff
  compute := fun _ v =>
    (fun _ => false, (bRule v.own (v.ownLight.getD cOff) v.othersLights).1,
      (bRule v.own (v.ownLight.getD cOff) v.othersLights).2)

/-- The program uses 21 colours. -/
theorem bhagatProg_c : bhagatProg.c = 21 := rfl

/-- The reflection of the `x` axis by the side `σ` (`σ = ±1`). -/
def flipX (σ : ℝ) (x : P) : P := !₂[σ * x 0, x 1]

/-- **The rule in global coordinates** for a frame whose `x` axis has the sign `σ`. -/
def gRule (σ : ℝ) (p : P) (col : Col) (O : Finset (P × Col)) : Col × P :=
  ((bRule (flipX σ p) col (O.image (fun x => (flipX σ x.1, x.2)))).1,
    flipX σ (bRule (flipX σ p) col (O.image (fun x => (flipX σ x.1, x.2)))).2)

open Classical in
/-- The global view of robot `i` in the snapshot `cf`: its own entry and the robots in sight
(boundary sight of unit discs). -/
def gviewF {k : ℕ} (cf : Fin k → P × Col) (i : Fin k) : Finset (P × Col) :=
  (Finset.univ.filter (fun j => j = i ∨
    (j ≠ i ∧ SeesFatBoundary (fun l => (cf l).1) i j))).image cf

/-- The colour of robot `i` at time `t` of an event run of `bhagatProg`. -/
def colAt {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) (i : Fin k) :
    Col :=
  ((r.state t).conf i).1.2

/-- The view `O` translated by `a`: each entry `(x.1, x.2)` becomes `(x.1 + a, x.2)`,
so every position is shifted by `a` and every colour is unchanged. -/
def trO (a : P) (O : Finset (P × Col)) : Finset (P × Col) := O.image (fun x => (x.1 + a, x.2))

/-- Addition of points `p` and `a` is coordinatewise: the `i`-th coordinate of
`p + a` is `p i + a i`, for `i : Fin 2`. -/
theorem padd (p a : P) (i : Fin 2) : (p + a) i = p i + a i := by simp

/-- The vector `!₂[x, y]` is the translation by `a` of `!₂[x', y']` when the
hypotheses `h0 : x = x' + a 0` and `h1 : y = y' + a 1` hold, i.e. when `x` and `y`
are the coordinates of `!₂[x', y']` shifted by the coordinates of `a`. -/
theorem vec_tr' {x y x' y' : ℝ} {a : P} (h0 : x = x' + a 0) (h1 : y = y' + a 1) :
    (!₂[x, y] : P) = !₂[x', y'] + a := by
  ext i; fin_cases i <;> simp [h0, h1]

/-- If `x ∈ O`, then the translation of `x` by `a`, namely `(x.1 + a, x.2)`
with the same colour `x.2`, belongs to the translated view `trO a O`. -/
theorem trO_mem {a : P} {O : Finset (P × Col)} {x : P × Col} (hx : x ∈ O) :
    (x.1 + a, x.2) ∈ trO a O := Finset.mem_image_of_mem _ hx

/-- Filtering the translated view `trO a O` by `q` gives the translation by `a`
of the view `O` filtered by `q'`, provided `h` says `q` holds of the translated
entry `(x.1 + a, x.2)` exactly when `q'` holds of the original entry `x`. The
`DecidablePred` instances are needed to form the two filters. -/
theorem filter_trO (a : P) (O : Finset (P × Col)) (q q' : P × Col → Prop) [DecidablePred q]
    [DecidablePred q'] (h : ∀ x, q (x.1 + a, x.2) ↔ q' x) :
    (trO a O).filter q = trO a (O.filter q') := by
  ext y; simp only [trO, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hq⟩; exact ⟨x, ⟨hx, (h x).1 hq⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hq⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, (h x).2 hq⟩

/-- Translating a view by `a` does not change its cardinality: the map
`(x.1, x.2) ↦ (x.1 + a, x.2)` is injective, so `trO a O` has the same number of
entries as `O`. -/
theorem card_trO (a : P) (O : Finset (P × Col)) : (trO a O).card = O.card := by
  apply Finset.card_image_of_injective
  intro x y h
  simp only [Prod.mk.injEq, add_left_inj] at h
  exact Prod.ext h.1 h.2

/-- The translated view `trO a O` is nonempty exactly when the original view
`O` is nonempty, since translation is a bijection on entries. -/
theorem nonempty_trO {a : P} {O : Finset (P × Col)} : (trO a O).Nonempty ↔ O.Nonempty :=
  Finset.image_nonempty

/-- The translated view `trO a O` is empty exactly when the original view `O`
is empty. -/
theorem empty_trO {a : P} {O : Finset (P × Col)} : trO a O = ∅ ↔ O = ∅ := Finset.image_eq_empty

/-- A predicate `q` holds of every entry of the translated view `trO a O`
exactly when it holds of the translation `(x.1 + a, x.2)` of every entry `x` of
the original view `O`. -/
theorem forall_trO {a : P} {O : Finset (P × Col)} {q : P × Col → Prop} :
    (∀ x ∈ trO a O, q x) ↔ ∀ x ∈ O, q (x.1 + a, x.2) := by
  constructor
  · intro h x hx; exact h _ (trO_mem hx)
  · intro h y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy; exact h x hx

/-- Some entry of the translated view `trO a O` satisfies `q` exactly when
some entry `x` of the original view `O` has its translation `(x.1 + a, x.2)`
satisfying `q`. -/
theorem exists_trO {a : P} {O : Finset (P × Col)} {q : P × Col → Prop} :
    (∃ x ∈ trO a O, q x) ↔ ∃ x ∈ O, q (x.1 + a, x.2) := by
  constructor
  · rintro ⟨y, hy, hq⟩; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy; exact ⟨x, hx, hq⟩
  · rintro ⟨x, hx, hq⟩; exact ⟨_, trO_mem hx, hq⟩

/-- If `hS` says `S` is the translation by `a` of `s`, `h` and `h'` witness
that `S` and `s` are nonempty, and `hg` says `g` at a translated entry equals
`g'` at the original entry plus the constant `c`, then the supremum of `g` over
`S` is the supremum of `g'` over `s` plus `c`. -/
theorem sup'_trO {a : P} {s S : Finset (P × Col)} (hS : S = trO a s) (h : S.Nonempty)
    (h' : s.Nonempty) {g g' : P × Col → ℝ} {c : ℝ} (hg : ∀ x, g (x.1 + a, x.2) = g' x + c) :
    S.sup' h g = s.sup' h' g' + c := by
  subst hS
  apply le_antisymm
  · apply Finset.sup'_le; intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [hg]; have := Finset.le_sup' g' hx; linarith
  · have : s.sup' h' g' ≤ (trO a s).sup' h g - c := by
      apply Finset.sup'_le; intro x hx
      have := Finset.le_sup' g (trO_mem (a := a) hx); rw [hg] at this; linarith
    linarith

/-- If `hS` says `S` is the translation by `a` of `s`, `h` and `h'` witness
that `S` and `s` are nonempty, and `hg` says `g` at a translated entry equals
`g'` at the original entry plus the constant `c`, then the infimum of `g` over
`S` is the infimum of `g'` over `s` plus `c`. -/
theorem inf'_trO {a : P} {s S : Finset (P × Col)} (hS : S = trO a s) (h : S.Nonempty)
    (h' : s.Nonempty) {g g' : P × Col → ℝ} {c : ℝ} (hg : ∀ x, g (x.1 + a, x.2) = g' x + c) :
    S.inf' h g = s.inf' h' g' + c := by
  subst hS
  apply le_antisymm
  · have : (trO a s).inf' h g - c ≤ s.inf' h' g' := by
      apply Finset.le_inf'; intro x hx
      have := Finset.inf'_le g (trO_mem (a := a) hx); rw [hg] at this; linarith
    linarith
  · apply Finset.le_inf'; intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    rw [hg]; have := Finset.inf'_le g' hx; linarith

/-- If `hS` says `S` is the translation by `a` of `s`, `hg` says `g` at the
translated entry `(x.1 + a, x.2)` equals `g' x + c`, and `hd` says that when
`s` is empty the fallback `d` is `d' + c`, then the defaulted supremum of
`g` over `S` (fallback `d` when `S` is empty) is the defaulted supremum of
`g'` over `s` (fallback `d'`) plus `c`. -/
theorem dsup_trO {a : P} {s S : Finset (P × Col)} (hS : S = trO a s) {g g' : P × Col → ℝ}
    {c d d' : ℝ} (hg : ∀ x, g (x.1 + a, x.2) = g' x + c) (hd : ¬ s.Nonempty → d = d' + c) :
    (if h : S.Nonempty then S.sup' h g else d) = (if h : s.Nonempty then s.sup' h g' else d') + c := by
  by_cases hs : s.Nonempty
  · have hS' : S.Nonempty := hS ▸ nonempty_trO.2 hs
    simp only [hS', hs, ↓reduceDIte]; exact sup'_trO hS hS' hs hg
  · have hS' : ¬ S.Nonempty := by rw [hS, nonempty_trO]; exact hs
    simp only [hS', hs, ↓reduceDIte]; exact hd hs

/-- If `hS` says `S` is the translation by `a` of `s`, `hg` says `g` at the
translated entry `(x.1 + a, x.2)` equals `g' x + c`, and `hd` says that when
`s` is empty the fallback `d` is `d' + c`, then the defaulted infimum of
`g` over `S` (fallback `d` when `S` is empty) is the defaulted infimum of
`g'` over `s` (fallback `d'`) plus `c`. -/
theorem dinf_trO {a : P} {s S : Finset (P × Col)} (hS : S = trO a s) {g g' : P × Col → ℝ}
    {c d d' : ℝ} (hg : ∀ x, g (x.1 + a, x.2) = g' x + c) (hd : ¬ s.Nonempty → d = d' + c) :
    (if h : S.Nonempty then S.inf' h g else d) = (if h : s.Nonempty then s.inf' h g' else d') + c := by
  by_cases hs : s.Nonempty
  · have hS' : S.Nonempty := hS ▸ nonempty_trO.2 hs
    simp only [hS', hs, ↓reduceDIte]; exact inf'_trO hS hS' hs hg
  · have hS' : ¬ S.Nonempty := by rw [hS, nonempty_trO]; exact hs
    simp only [hS', hs, ↓reduceDIte]; exact hd hs

/-- Translation commutes with `oth`: the entries of `trO a O` other than
`p + a` are the translations by `a` of the entries of `O` other than `p`,
since `x.1 + a ≠ p + a` exactly when `x.1 ≠ p`. -/
theorem oth_tr (p a : P) (O : Finset (P × Col)) : oth (p + a) (trO a O) = trO a (oth p O) :=
  filter_trO _ _ _ _ (fun x => by simp)
/-- Translation commutes with `aboveS`: the entries of `trO a O` strictly
above `p + a` (in coordinate `1`) are the translations by `a` of the
entries of `O` strictly above `p`. -/
theorem aboveS_tr (p a : P) (O : Finset (P × Col)) : aboveS (p + a) (trO a O) = trO a (aboveS p O) := by
  unfold aboveS; rw [oth_tr]; exact filter_trO _ _ _ _ (fun x => by simp)
/-- Translation commutes with `belowS`: the entries of `trO a O` strictly
below `p + a` (in coordinate `1`) are the translations by `a` of the
entries of `O` strictly below `p`. -/
theorem belowS_tr (p a : P) (O : Finset (P × Col)) : belowS (p + a) (trO a O) = trO a (belowS p O) := by
  unfold belowS; rw [oth_tr]; exact filter_trO _ _ _ _ (fun x => by simp)
/-- Translation commutes with `lineS`: the entries of `trO a O` on the
horizontal line of `p + a` (coordinate `1` equal to `(p + a) 1`), other
than `p + a`, are the translations by `a` of the entries of `O` on the
horizontal line of `p`, other than `p`. -/
theorem lineS_tr (p a : P) (O : Finset (P × Col)) : lineS (p + a) (trO a O) = trO a (lineS p O) := by
  unfold lineS; rw [oth_tr]; exact filter_trO _ _ _ _ (fun x => by simp)
/-- Translation commutes with `touchS`: the entries of `trO a O` at
distance `2` from `p + a` are the translations by `a` of the entries of
`O` at distance `2` from `p`, as a common shift does not change distances. -/
theorem touchS_tr (p a : P) (O : Finset (P × Col)) : touchS (p + a) (trO a O) = trO a (touchS p O) := by
  unfold touchS; rw [oth_tr]; exact filter_trO _ _ _ _ (fun x => by simp)
/-- Translation commutes with `awayS` for the same side parameter `κ`:
the entries of `trO a O` with `κ * (x.1 0 - (p + a) 0) ≤ 0` are the
translations by `a` of the entries of `O` with `κ * (x.1 0 - p 0) ≤ 0`,
since the difference of the first coordinates is unchanged by the shift. -/
theorem awayS_tr (p a : P) (O : Finset (P × Col)) (κ : ℝ) : awayS (p + a) (trO a O) κ = trO a (awayS p O κ) := by
  unfold awayS; rw [oth_tr]; exact filter_trO _ _ _ _ (fun x => by simp)
/-- Translation commutes with `candS`: the entries of `trO a O` whose
colour lies in `candFam` or `pivFam` are the translations by `a` of the
entries of `O` with such a colour, as `trO` leaves colours unchanged. -/
theorem candS_tr (p a : P) (O : Finset (P × Col)) : candS (p + a) (trO a O) = trO a (candS p O) := by
  unfold candS; rw [oth_tr]; exact filter_trO _ _ _ _ (fun x => Iff.rfl)

/-- `IsCorner` is translation-invariant: `p + a` is a corner of its line
in `trO a O` exactly when `p` is a corner of its line in `O`, by
`lineS_tr` and the fact that the two sides of a line are preserved by the
shift in coordinate `0`. -/
theorem isCorner_tr (p a : P) (O : Finset (P × Col)) : IsCorner (p + a) (trO a O) ↔ IsCorner p O := by
  unfold IsCorner; simp only [lineS_tr, exists_trO]; simp

/-- `nearD` is translation-invariant: the nearest distance from `p + a`
to an entry of `trO a O` (fallback `1` when `oth (p + a) (trO a O)` is
empty) equals the nearest distance from `p` to an entry of `O` (fallback
`1`), as distances are unchanged by the common shift. -/
theorem nearD_tr (p a : P) (O : Finset (P × Col)) : nearD (p + a) (trO a O) = nearD p O := by
  rw [← add_zero (nearD p O)]; unfold nearD
  exact dinf_trO (oth_tr p a O) (fun x => by simp) (fun _ => by simp)
/-- `farD` is translation-invariant: the farthest distance from `p + a`
to an entry of `trO a O` (fallback `0` when `oth (p + a) (trO a O)` is
empty) equals the farthest distance from `p` to an entry of `O` (fallback
`0`), as distances are unchanged by the common shift. -/
theorem farD_tr (p a : P) (O : Finset (P × Col)) : farD (p + a) (trO a O) = farD p O := by
  rw [← add_zero (farD p O)]; unfold farD
  exact dsup_trO (oth_tr p a O) (fun x => by simp) (fun _ => by simp)

theorem pivs_tr (a : P) (O : Finset (P × Col)) : pivs (trO a O) = trO a (pivs O) :=
  filter_trO _ _ _ _ (fun _ => Iff.rfl)
theorem verts_tr (a : P) (O : Finset (P × Col)) : verts (trO a O) = trO a (verts O) :=
  filter_trO _ _ _ _ (fun _ => Iff.rfl)

theorem vec_add (x y : ℝ) (a : P) : (!₂[x + a 0, y + a 1] : P) = !₂[x, y] + a := vec_tr' rfl rfl

theorem pair_eq {a X Y : P} {c : Col} (h : X = Y + a) : (c, X) = ((c, Y).1, (c, Y).2 + a) := by
  rw [h]

theorem dsupF_trO {a : P} {s S : Finset (P × Col)} (hS : S = trO a s) {g g' : P × Col → ℝ}
    (F : ℝ → ℝ) {d : ℝ} (hg : ∀ x, g (x.1 + a, x.2) = g' x) :
    (if h : S.Nonempty then F (S.sup' h g) else d) =
      (if h : s.Nonempty then F (s.sup' h g') else d) := by
  by_cases hs : s.Nonempty
  · have hS' : S.Nonempty := hS ▸ nonempty_trO.2 hs
    simp only [hS', hs, ↓reduceDIte]
    rw [sup'_trO hS hS' hs (c := 0) (fun x => by rw [hg, add_zero]), add_zero]
  · have hS' : ¬ S.Nonempty := by rw [hS, nonempty_trO]; exact hs
    simp only [hS', hs, ↓reduceDIte]

theorem inclAngle_tr (p a : P) (O : Finset (P × Col)) (κ : ℝ) : inclAngle (p + a) (trO a O) κ = inclAngle p O κ := by
  unfold inclAngle
  exact dsupF_trO (awayS_tr p a O κ) (fun t => Real.arccos (Real.sqrt (1 - t ^ 2)) / 4)
    (fun x => by simp)

theorem inclPt_tr (p a : P) (O : Finset (P × Col)) (κ len : ℝ) : inclPt (p + a) (trO a O) κ len = inclPt p O κ len + a := by
  unfold inclPt; rw [inclAngle_tr]; apply vec_tr' <;> (simp only [padd]; ring)

theorem vDest_tr (p a : P) (O : Finset (P × Col)) : vDest (p + a) (trO a O) = vDest p O + a := by
  unfold vDest
  simp only [lineS_tr, exists_trO, dist_add_right, padd, add_lt_add_iff_right, nearD_tr]
  split_ifs <;> first | exact inclPt_tr p a O _ _ | (apply vec_tr' <;> try ring)

theorem hl2Y_tr (p a : P) (O : Finset (P × Col)) : hl2Y (p + a) (trO a O) = hl2Y p O + a 1 := by
  unfold hl2Y; exact dsup_trO (belowS_tr p a O) (fun x => by simp) (fun _ => by simp)

theorem hl2S_tr (p a : P) (O : Finset (P × Col)) : hl2S (p + a) (trO a O) = trO a (hl2S p O) := by
  unfold hl2S; rw [belowS_tr]; exact filter_trO _ _ _ _ (fun x => by simp [hl2Y_tr])

theorem hl2Far_tr (p a : P) (O : Finset (P × Col)) : hl2Far (p + a) (trO a O) = hl2Far p O := by
  rw [← add_zero (hl2Far p O)]; unfold hl2Far
  exact dsup_trO (hl2S_tr p a O) (fun x => by simp) (fun _ => by simp)

theorem hSide_tr (p a : P) (O : Finset (P × Col)) : hSide (p + a) (trO a O) = hSide p O := by
  unfold hSide
  simp only [candS_tr, hl2S_tr, hl2Far_tr, nonempty_trO, exists_trO, padd,
    add_lt_add_iff_right, add_sub_add_right_eq_sub]

theorem hDest_tr (p a : P) (O : Finset (P × Col)) : hDest (p + a) (trO a O) = hDest p O + a := by
  unfold hDest; rw [hSide_tr, oth_tr, card_trO, farD_tr, hl2Y_tr]
  apply vec_tr' <;> (simp only [padd, add_sub_add_right_eq_sub]; try ring)

theorem aboveY_tr (p a : P) (O : Finset (P × Col)) : aboveY (p + a) (trO a O) = aboveY p O + a 1 := by
  unfold aboveY; exact dsup_trO (aboveS_tr p a O) (fun x => by simp) (fun _ => by simp)

theorem aboveX_tr (p a : P) (O : Finset (P × Col)) : aboveX (p + a) (trO a O) = aboveX p O + a 0 := by
  unfold aboveX; exact dsup_trO (aboveS_tr p a O) (fun x => by simp) (fun _ => by simp)

theorem markCol_tr (p a : P) (O : Finset (P × Col)) : markCol (p + a) (trO a O) = markCol p O := by
  unfold markCol; rw [isCorner_tr]

theorem selectRule_tr (p a : P) (O : Finset (P × Col)) (col : Col) :
    selectRule (p + a) col (trO a O) = ((selectRule p col O).1, (selectRule p col O).2 + a) := by
  unfold selectRule
  simp only [aboveS_tr, empty_trO, forall_trO, lineS_tr, markCol_tr, vDest_tr, nonempty_trO,
    exists_trO, card_trO, pivs_tr, aboveX_tr, aboveY_tr, padd, add_sub_add_right_eq_sub, vec_add]
  split_ifs <;> rfl

theorem candRule_tr (p a : P) (O : Finset (P × Col)) : candRule (p + a) (trO a O) = ((candRule p O).1, (candRule p O).2 + a) := by
  unfold candRule; simp only [lineS_tr, forall_trO, vDest_tr]; split_ifs <;> rfl

theorem pxMin_tr {a : P} {O : Finset (P × Col)} (hn : (pivs O).Nonempty) : pxMin (trO a O) = pxMin O + a 0 := by
  unfold pxMin; exact dinf_trO (pivs_tr a O) (fun x => by simp) (fun h => absurd hn h)
theorem pxMax_tr {a : P} {O : Finset (P × Col)} (hn : (pivs O).Nonempty) : pxMax (trO a O) = pxMax O + a 0 := by
  unfold pxMax; exact dsup_trO (pivs_tr a O) (fun x => by simp) (fun h => absurd hn h)
theorem pyMin_tr {a : P} {O : Finset (P × Col)} (hn : (pivs O).Nonempty) : pyMin (trO a O) = pyMin O + a 1 := by
  unfold pyMin; exact dinf_trO (pivs_tr a O) (fun x => by simp) (fun h => absurd hn h)
theorem pY_tr {a : P} {O : Finset (P × Col)} (hn : (pivs O).Nonempty) : pY (trO a O) = pY O + a 1 := by
  unfold pY; exact dsup_trO (pivs_tr a O) (fun x => by simp) (fun h => absurd hn h)

theorem twoPiv_ne {O : Finset (P × Col)} (h : TwoPiv O) : (pivs O).Nonempty := Finset.card_pos.1 (by rw [h.1]; omega)

theorem twoPiv_tr (a : P) (O : Finset (P × Col)) : TwoPiv (trO a O) ↔ TwoPiv O := by
  constructor
  · intro h
    have h2 : (pivs O).card = 2 := by rw [← card_trO a, ← pivs_tr]; exact h.1
    have hn : (pivs O).Nonempty := Finset.card_pos.1 (by omega)
    refine ⟨h2, ?_⟩
    have := h.2; rw [pyMin_tr hn, pY_tr hn] at this; linarith
  · intro h
    have hn := twoPiv_ne h
    refine ⟨by rw [pivs_tr, card_trO]; exact h.1, ?_⟩
    rw [pyMin_tr hn, pY_tr hn, h.2]

theorem cx_tr {a : P} {O : Finset (P × Col)} (hn : (pivs O).Nonempty) : cx (trO a O) = cx O + a 0 := by
  unfold cx; rw [pxMin_tr hn, pxMax_tr hn]; ring
theorem rad_tr {a : P} {O : Finset (P × Col)} (hn : (pivs O).Nonempty) : rad (trO a O) = rad O := by
  unfold rad; rw [pxMin_tr hn, pxMax_tr hn]; ring
theorem pivX_tr {a : P} {O : Finset (P × Col)} (hn : (pivs O).Nonempty) (s : ℝ) : pivX (trO a O) s = pivX O s + a 0 := by
  unfold pivX; split_ifs
  · exact pxMax_tr hn
  · exact pxMin_tr hn
theorem pivCol_tr {a : P} {O : Finset (P × Col)} (hn : (pivs O).Nonempty) (s : ℝ) (c : Col) : PivCol (trO a O) s c ↔ PivCol O s c := by
  unfold PivCol; rw [pivs_tr, exists_trO]; simp [cx_tr hn]
theorem bothPivot_tr {a : P} {O : Finset (P × Col)} (hn : (pivs O).Nonempty) : BothPivot (trO a O) ↔ BothPivot O := by
  unfold BothPivot; rw [pivCol_tr hn, pivCol_tr hn]
theorem arcS_tr {a : P} {O : Finset (P × Col)} (hn : (pivs O).Nonempty) (s : ℝ) : arcS (trO a O) s = trO a (arcS O s) := by
  unfold arcS; exact filter_trO _ _ _ _ (fun x => by simp [cx_tr hn, pY_tr hn])
theorem topY_tr {a : P} {O : Finset (P × Col)} (hn : (pivs O).Nonempty) (s : ℝ) : topY (trO a O) s = topY O s + a 1 := by
  unfold topY
  by_cases hs : (arcS O s).Nonempty
  · have hs' : (arcS (trO a O) s).Nonempty := by rw [arcS_tr hn]; exact nonempty_trO.2 hs
    simp only [hs', hs, ↓reduceDIte]
    rw [sup'_trO (arcS_tr hn s) hs' hs (g' := fun x => x.1 1) (c := a 1) (fun x => by simp),
      pY_tr hn, max_add_add_right]
  · have hs' : ¬ (arcS (trO a O) s).Nonempty := by rw [arcS_tr hn, nonempty_trO]; exact hs
    simp only [hs', hs, ↓reduceDIte]; rw [pY_tr hn]
theorem arcX_tr {a : P} {O : Finset (P × Col)} (hn : (pivs O).Nonempty) (s y : ℝ) : arcX (trO a O) s y = arcX O s (y - a 1) + a 0 := by
  unfold arcX; rw [cx_tr hn, rad_tr hn, pY_tr hn]; ring_nf
theorem freeS_tr {a : P} {O : Finset (P × Col)} (hn : (pivs O).Nonempty) (s : ℝ) : FreeS (trO a O) s ↔ FreeS O s := by
  unfold FreeS; rw [topY_tr hn, arcX_tr hn, cx_tr hn, pY_tr hn, rad_tr hn, add_sub_cancel_right,
    add_sub_add_right_eq_sub]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
theorem lowS_tr {a : P} {O : Finset (P × Col)} (hn : (pivs O).Nonempty) : lowS (trO a O) = trO a (lowS O) := by
  unfold lowS; exact filter_trO _ _ _ _ (fun x => by simp [pY_tr hn])
theorem secY_tr {a : P} {O : Finset (P × Col)} (hn : (pivs O).Nonempty) : secY (trO a O) = secY O + a 1 := by
  unfold secY; exact dsup_trO (lowS_tr hn) (fun x => by simp) (fun _ => pY_tr hn)
theorem onSec_tr {a : P} {O : Finset (P × Col)} (hn : (pivs O).Nonempty) : onSec (trO a O) = trO a (onSec O) := by
  unfold onSec; rw [lowS_tr hn]; exact filter_trO _ _ _ _ (fun x => by simp [secY_tr hn])
theorem hwin_tr {a : P} {O : Finset (P × Col)} (hn : (pivs O).Nonempty) (s : ℝ) : hwin (trO a O) s = trO a (hwin O s) := by
  unfold hwin; rw [onSec_tr hn]
  exact filter_trO _ _ _ _ (fun x => by simp [cx_tr hn, pivX_tr hn])
theorem gRob_tr {a : P} {O : Finset (P × Col)} (hn : (pivs O).Nonempty) : gRob (trO a O) = trO a (gRob O) := by
  unfold gRob; rw [onSec_tr hn]; exact filter_trO _ _ _ _ (fun x => by simp [cx_tr hn])
theorem noMoving_tr {a : P} {O : Finset (P × Col)} : NoMoving (trO a O) ↔ NoMoving O := by
  unfold NoMoving; exact forall_trO
theorem noMovingSide_tr {a : P} {O : Finset (P × Col)} (hn : (pivs O).Nonempty) (s : ℝ) : NoMovingSide (trO a O) s ↔ NoMovingSide O s := by
  unfold NoMovingSide; rw [forall_trO]; simp [cx_tr hn]

theorem awayLowS_tr (p a : P) (O : Finset (P × Col)) (κ : ℝ) :
    awayLowS (p + a) (trO a O) κ = trO a (awayLowS p O κ) := by
  unfold awayLowS; rw [awayS_tr]; exact filter_trO _ _ _ _ (fun x => by simp)

theorem upAngle_tr (p a : P) (O : Finset (P × Col)) (κ : ℝ) :
    upAngle (p + a) (trO a O) κ = upAngle p O κ := by
  unfold upAngle
  exact dsupF_trO (awayLowS_tr p a O κ) (fun t => Real.arccos (Real.sqrt (1 - t ^ 2)) / 4)
    (fun x => by simp)

open Classical in
theorem upDest_tr (p a : P) (O : Finset (P × Col)) (t h : ℝ) : upDest (p + a) (trO a O) t h = upDest p O t h + a := by
  unfold upDest
  simp only [touchS_tr, exists_trO, padd, add_sub_add_right_eq_sub, upAngle_tr]
  split_ifs <;> (apply vec_tr' <;> ring)

open Classical in
theorem alignSide_tr (p a : P) {O : Finset (P × Col)} (hn : (pivs O).Nonempty) : alignSide (p + a) (trO a O) = alignSide p O := by
  unfold alignSide; simp only [padd, cx_tr hn, add_sub_add_right_eq_sub, pivCol_tr hn]

theorem alignCol_tr (p a : P) {O : Finset (P × Col)} (hn : (pivs O).Nonempty) :
    alignCol (p + a) (trO a O) = alignCol p O := by
  unfold alignCol
  rw [alignSide_tr p a hn, upDest_tr, padd, cx_tr hn, add_sub_add_right_eq_sub]

theorem alignTgt_tr (p a : P) {O : Finset (P × Col)} (hn : (pivs O).Nonempty) (col : Col) :
    alignTgt (p + a) col (trO a O) = alignTgt p col O := by
  unfold alignTgt
  rw [alignSide_tr p a hn, padd, cx_tr hn, add_sub_add_right_eq_sub]

theorem upAngle'_image (φ : P → P) (p : P) {O O' : Finset (P × Col)} {κ κ' : ℝ}
    (hS : awayLowS (φ p) O' κ' = (awayLowS p O κ).image (fun x => (φ x.1, x.2)))
    (hg : ∀ x, lowGap (φ p) (φ x) = lowGap p x) : upAngle' (φ p) O' κ' = upAngle' p O κ := by
  by_cases h : (awayLowS p O κ).Nonempty
  · have h' : (awayLowS (φ p) O' κ').Nonempty := by rw [hS]; exact h.image _
    unfold upAngle'
    rw [dite_eq_left h, dite_eq_left h']
    congr 1
    apply le_antisymm
    · refine Finset.le_inf' _ _ fun x hx => ?_
      have hm : (φ x.1, x.2) ∈ awayLowS (φ p) O' κ' := by
        rw [hS]; exact Finset.mem_image_of_mem _ hx
      exact (Finset.inf'_le (fun x : P × Col => lowGap (φ p) x.1) hm).trans (hg x.1).le
    · refine Finset.le_inf' _ _ fun y hy => ?_
      rw [hS] at hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact (Finset.inf'_le (fun x : P × Col => lowGap p x.1) hx).trans (hg x.1).ge
  · have h' : ¬ (awayLowS (φ p) O' κ').Nonempty := by
      rw [hS, Finset.image_nonempty]; exact h
    unfold upAngle'
    rw [dite_eq_right h, dite_eq_right h']

/-- Translation invariance of `upAngle'`, as `upAngle_tr`. -/
theorem upAngle'_tr (p a : P) (O : Finset (P × Col)) (κ : ℝ) :
    upAngle' (p + a) (trO a O) κ = upAngle' p O κ := by
  refine upAngle'_image (fun x => x + a) p (awayLowS_tr p a O κ) fun x => ?_
  unfold lowGap
  simp only [padd, add_lt_add_iff_right, dist_add_right, add_sub_add_right_eq_sub]

open Classical in
/-- Translation equivariance of `upDest'`, as `upDest_tr`. -/
theorem upDest'_tr (p a : P) (O : Finset (P × Col)) (t h : ℝ) :
    upDest' (p + a) (trO a O) t h = upDest' p O t h + a := by
  unfold upDest'
  simp only [touchS_tr, exists_trO, padd, add_sub_add_right_eq_sub, upAngle'_tr]
  split_ifs <;> (apply vec_tr' <;> ring)

open Classical in
theorem hBlock_tr {a : P} {O : Finset (P × Col)} (hn : (pivs O).Nonempty) (s : ℝ) :
    HBlock (trO a O) s ↔ HBlock O s := by
  unfold HBlock; rw [hwin_tr hn, nonempty_trO, freeS_tr hn]

theorem h3Y_tr {a : P} {O : Finset (P × Col)} (hn : (pivs O).Nonempty) (s : ℝ) :
    h3Y (trO a O) s = h3Y O s + a 1 := by
  unfold h3Y
  rw [topY_tr hn, pY_tr hn, show pY O + a 1 + 1 = pY O + 1 + a 1 by ring, max_add_add_right]

theorem freeOk_tr (p a : P) {O : Finset (P × Col)} (hn : (pivs O).Nonempty) :
    FreeOk (p + a) (trO a O) ↔ FreeOk p O := by
  unfold FreeOk
  simp only [noMoving_tr, freeS_tr hn, hBlock_tr hn, padd, cx_tr hn, add_sub_add_right_eq_sub,
    pivs_tr, forall_trO]

open Classical in
theorem alignSel_tr (p a : P) {O : Finset (P × Col)} (hn : (pivs O).Nonempty) : AlignSel (p + a) (trO a O) ↔ AlignSel p O := by
  unfold AlignSel
  simp only [noMoving_tr, pivCol_tr hn, padd, cx_tr hn, add_sub_add_right_eq_sub, gRob_tr hn,
    empty_trO, hBlock_tr hn, alignSide_tr p a hn, onSec_tr hn, forall_trO, add_left_inj,
    pivX_tr hn, freeS_tr hn]

open Classical in
theorem dodgeSel_tr (p a : P) {O : Finset (P × Col)} (hn : (pivs O).Nonempty) : DodgeSel (p + a) (trO a O) ↔ DodgeSel p O := by
  unfold DodgeSel
  simp only [padd, cx_tr hn, add_sub_add_right_eq_sub, pivX_tr hn, hwin_tr hn, forall_trO,
    freeS_tr hn, noMovingSide_tr hn]

open Classical in
theorem interRule_tr (p a : P) {O : Finset (P × Col)} (hn : (pivs O).Nonempty) (col : Col) :
    interRule (p + a) col (trO a O) = ((interRule p col O).1, (interRule p col O).2 + a) := by
  unfold interRule
  simp only [padd, secY_tr hn, add_left_inj, ne_eq, bothPivot_tr hn, dodgeSel_tr p a hn,
    alignSel_tr p a hn, cx_tr hn, add_sub_add_right_eq_sub, alignSide_tr p a hn, upDest_tr,
    upDest'_tr, freeS_tr hn]
  split_ifs <;> rfl

open Classical in
theorem offRule_tr (p a : P) (O : Finset (P × Col)) (col : Col) :
    offRule (p + a) col (trO a O) = ((offRule p col O).1, (offRule p col O).2 + a) := by
  unfold offRule
  by_cases hT : TwoPiv O
  · have hn := twoPiv_ne hT
    simp only [twoPiv_tr, hT, true_and, padd, pY_tr hn, add_lt_add_iff_right]
    split_ifs
    · exact interRule_tr p a hn col
    · exact selectRule_tr p a O col
  · simp only [twoPiv_tr, hT, false_and, ↓reduceIte]
    exact selectRule_tr p a O col

open Classical in
theorem mvRule_tr (p a : P) (O : Finset (P × Col)) (col : Col) :
    mvRule (p + a) col (trO a O) = ((mvRule p col O).1, (mvRule p col O).2 + a) := by
  unfold mvRule
  by_cases hT : TwoPiv O
  · have hn := twoPiv_ne hT
    simp only [twoPiv_tr, hT, not_true_eq_false, ↓reduceIte, padd, cx_tr hn, pY_tr hn,
      add_sub_add_right_eq_sub, topY_tr hn, h3Y_tr hn, arcX_tr hn]
    split_ifs <;> first | rfl | exact pair_eq (by apply vec_tr' <;> ring_nf)
  · simp only [twoPiv_tr, hT, not_false_eq_true, ↓reduceIte]
    split_ifs <;> rfl

open Classical in
theorem pivotRule_tr (p a : P) (O : Finset (P × Col)) : pivotRule (p + a) (trO a O) = ((pivotRule p O).1, (pivotRule p O).2 + a) := by
  have hC : ((pivs (trO a O)).card = 2 ∧ (p + a) 1 < pY (trO a O)) ↔
      ((pivs O).card = 2 ∧ p 1 < pY O) := by
    rw [pivs_tr, card_trO, padd]
    constructor
    · rintro ⟨h2, h⟩
      have hn : (pivs O).Nonempty := Finset.card_pos.1 (by omega)
      rw [pY_tr hn] at h
      exact ⟨h2, by linarith⟩
    · rintro ⟨h2, h⟩
      have hn : (pivs O).Nonempty := Finset.card_pos.1 (by omega)
      rw [pY_tr hn]
      exact ⟨h2, by linarith⟩
  unfold pivotRule
  by_cases hc : (pivs O).card = 2 ∧ p 1 < pY O
  · rw [ite_eq_left (hC.2 hc), ite_eq_left hc]
  rw [ite_eq_right (mt hC.1 hc), ite_eq_right hc]
  by_cases hT : TwoPiv O
  · have hn := twoPiv_ne hT
    simp only [twoPiv_tr, hT, not_true_eq_false, false_or, lowS_tr hn, empty_trO, noMoving_tr,
      freeOk_tr p a hn, freeS_tr hn]
    split_ifs <;> rfl
  · simp only [twoPiv_tr, hT, not_false_eq_true, true_or, ↓reduceIte]

open Classical in
theorem prefreeRule_tr (p a : P) (O : Finset (P × Col)) :
    prefreeRule (p + a) (trO a O) = ((prefreeRule p O).1, (prefreeRule p O).2 + a) := by
  unfold prefreeRule
  by_cases hT : TwoPiv O
  · have hn := twoPiv_ne hT
    simp only [twoPiv_tr, hT, true_and, lowS_tr hn, ne_eq, empty_trO, freeOk_tr p a hn]
    split_ifs <;> rfl
  · simp only [twoPiv_tr, hT, false_and, ↓reduceIte]

open Classical in
theorem freeRule_tr (p a : P) (O : Finset (P × Col)) : freeRule (p + a) (trO a O) = ((freeRule p O).1, (freeRule p O).2 + a) := by
  unfold freeRule
  by_cases hT : TwoPiv O
  · have hn := twoPiv_ne hT
    simp only [twoPiv_tr, hT, not_true_eq_false, false_or, lowS_tr hn, empty_trO, freeS_tr hn,
      hBlock_tr hn, padd, cx_tr hn, add_sub_add_right_eq_sub, forall_trO]
    split_ifs <;> rfl
  · simp only [twoPiv_tr, hT, not_false_eq_true, true_or, ↓reduceIte]

open Classical in
theorem vertexRule_tr (p a : P) (O : Finset (P × Col)) :
    vertexRule (p + a) (trO a O) = ((vertexRule p O).1, (vertexRule p O).2 + a) := by
  unfold vertexRule
  by_cases hT : TwoPiv O
  · have hn := twoPiv_ne hT
    simp only [twoPiv_tr, hT, true_and, pivs_tr, forall_trO, padd, cx_tr hn, pY_tr hn,
      rad_tr hn, vec_add, dist_add_right, add_sub_add_right_eq_sub]
    split_ifs
    · exact pair_eq (by apply vec_tr' <;> ring)
    · rfl
  · simp only [twoPiv_tr, hT, false_and, ↓reduceIte]

open Classical in
theorem expandedRule_tr (p a : P) (O : Finset (P × Col)) :
    expandedRule (p + a) (trO a O) = ((expandedRule p O).1, (expandedRule p O).2 + a) := by
  unfold expandedRule
  simp only [pivs_tr, exists_trO, ne_eq, add_left_inj]
  split_ifs <;> rfl

open Classical in
theorem vcX_tr (p a : P) (O : Finset (P × Col)) : vcX (p + a) (trO a O) = vcX p O + a 0 := by
  have key : ∀ X : ℝ, (∀ x ∈ verts (trO a O), ∀ z ∈ verts (trO a O),
      dist x.1 !₂[X + a 0, (p + a) 1] = dist z.1 !₂[X + a 0, (p + a) 1]) ↔
      (∀ x ∈ verts O, ∀ z ∈ verts O, dist x.1 !₂[X, p 1] = dist z.1 !₂[X, p 1]) := by
    intro X; simp only [verts_tr, forall_trO, padd, vec_add, dist_add_right]
  unfold vcX
  by_cases h : ∃! X : ℝ, ∀ x ∈ verts O, ∀ z ∈ verts O, dist x.1 !₂[X, p 1] = dist z.1 !₂[X, p 1]
  · have h' : ∃! Y : ℝ, ∀ x ∈ verts (trO a O), ∀ z ∈ verts (trO a O),
        dist x.1 !₂[Y, (p + a) 1] = dist z.1 !₂[Y, (p + a) 1] := by
      obtain ⟨X, hX, hu⟩ := h
      refine ⟨X + a 0, (key X).2 hX, fun Y hY => ?_⟩
      have := hu (Y - a 0) ((key _).1 (by rw [sub_add_cancel]; exact hY))
      linarith
    simp only [h', h, ↓reduceDIte]
    have h1 := Classical.choose_spec h'.exists
    have h2 := Classical.choose_spec h.exists
    have := h.unique ((key (Classical.choose h'.exists - a 0)).1
      (by rw [sub_add_cancel]; exact h1)) h2
    linarith
  · have h' : ¬ ∃! Y : ℝ, ∀ x ∈ verts (trO a O), ∀ z ∈ verts (trO a O),
        dist x.1 !₂[Y, (p + a) 1] = dist z.1 !₂[Y, (p + a) 1] := by
      rintro ⟨Y, hY, hu⟩; apply h
      refine ⟨Y - a 0, (key _).1 (by rw [sub_add_cancel]; exact hY), fun X hX => ?_⟩
      have := hu (X + a 0) ((key X).2 hX); linarith
    simp only [h', h, ↓reduceDIte]; exact padd p a 0

open Classical in
theorem vRad_tr (p a : P) (O : Finset (P × Col)) : vRad (p + a) (trO a O) = vRad p O := by
  rw [← add_zero (vRad p O)]; unfold vRad
  exact dsup_trO (verts_tr a O) (fun x => by simp [vcX_tr, vec_add]) (fun _ => by simp)

open Classical in
theorem expRule_tr (p a : P) (O : Finset (P × Col)) : expRule (p + a) (trO a O) = ((expRule p O).1, (expRule p O).2 + a) := by
  unfold expRule
  by_cases hT : TwoPiv O
  · have hn := twoPiv_ne hT
    simp only [pivs_tr, exists_trO, ne_eq, add_left_inj, twoPiv_tr, hT, true_and, forall_trO,
      verts_tr, cx_tr hn, pY_tr hn, rad_tr hn, vec_add, dist_add_right, vcX_tr, vRad_tr, padd,
      add_sub_add_right_eq_sub]
    split_ifs
    · exact pair_eq (by apply vec_tr' <;> ring)
    · rfl
  · simp only [pivs_tr, exists_trO, ne_eq, add_left_inj, twoPiv_tr, hT, false_and, or_false,
      vcX_tr, vRad_tr, padd, add_sub_add_right_eq_sub]
    split_ifs
    · exact pair_eq (by apply vec_tr' <;> ring)
    · rfl

open Classical in
theorem hmoveRule_tr (p a : P) (O : Finset (P × Col)) :
    hmoveRule (p + a) (trO a O) = ((hmoveRule p O).1, (hmoveRule p O).2 + a) := by
  have hF : (oth (p + a) (trO a O)).filter (fun x => x.2 ∈ moverS1 ∧ (p + a) 1 < x.1 1) =
      trO a ((oth p O).filter (fun x => x.2 ∈ moverS1 ∧ p 1 < x.1 1)) := by
    rw [oth_tr]; exact filter_trO _ _ _ _ (fun x => by simp)
  unfold hmoveRule
  by_cases hs : ((oth p O).filter (fun x => x.2 ∈ moverS1 ∧ p 1 < x.1 1)).Nonempty
  · have hs' : ((oth (p + a) (trO a O)).filter
        (fun x => x.2 ∈ moverS1 ∧ (p + a) 1 < x.1 1)).Nonempty := hF ▸ nonempty_trO.2 hs
    simp only [hs', hs, ↓reduceDIte]
    rw [sup'_trO hF hs' hs (g' := fun x => x.1 1) (c := a 1) (fun x => by simp)]
    simp only [hF, forall_trO]
    split_ifs
    · exact pair_eq (by apply vec_tr' <;> simp)
    · rfl
  · have hs' : ¬ ((oth (p + a) (trO a O)).filter
        (fun x => x.2 ∈ moverS1 ∧ (p + a) 1 < x.1 1)).Nonempty := by
      rw [hF, nonempty_trO]; exact hs
    simp only [hs', hs, ↓reduceDIte]
    have hc : (∃ x ∈ oth (p + a) (trO a O), x.2 = cCand ∨ x.2 = cVmove) ↔
        ∃ x ∈ oth p O, x.2 = cCand ∨ x.2 = cVmove := by rw [oth_tr, exists_trO]
    have hd : ((∃ x ∈ oth (p + a) (trO a O), x.2 = cMid) ∧
        (∃ x ∈ hl2S (p + a) (trO a O), x.2 = cOff)) ↔
        ((∃ x ∈ oth p O, x.2 = cMid) ∧ (∃ x ∈ hl2S p O, x.2 = cOff)) := by
      rw [oth_tr, hl2S_tr, exists_trO, exists_trO]
    by_cases h1 : ∃ x ∈ oth p O, x.2 = cCand ∨ x.2 = cVmove
    · rw [ite_eq_left (hc.2 h1), ite_eq_left h1]
    rw [ite_eq_right (mt hc.1 h1), ite_eq_right h1]
    by_cases h2 : (∃ x ∈ oth p O, x.2 = cMid) ∧ (∃ x ∈ hl2S p O, x.2 = cOff)
    · rw [ite_eq_left (hd.2 h2), ite_eq_left h2]
    rw [ite_eq_right (mt hd.1 h2), ite_eq_right h2]

open Classical in
theorem align1_tr (p a : P) (col : Col) (O : Finset (P × Col)) :
    (if TwoPiv (trO a O) then
      (cAlign2, !₂[(pivX (trO a O) (alignTgt (p + a) col (trO a O)) + cx (trO a O)) / 2, (p + a) 1])
     else (col, p + a)) =
    (((if TwoPiv O then (cAlign2, !₂[(pivX O (alignTgt p col O) + cx O) / 2, p 1])
       else (col, p)) : Col × P).1,
     ((if TwoPiv O then (cAlign2, !₂[(pivX O (alignTgt p col O) + cx O) / 2, p 1])
       else (col, p)) : Col × P).2 + a) := by
  by_cases hT : TwoPiv O
  · have hn := twoPiv_ne hT
    simp only [twoPiv_tr, hT, ↓reduceIte, alignTgt_tr p a hn, pivX_tr hn, cx_tr hn]
    exact pair_eq (by apply vec_tr' <;> (simp only [padd]; try ring))
  · simp only [twoPiv_tr, hT, ↓reduceIte]

/-- **Translation equivariance** of the rule (it reads only differences). -/
theorem bRule_translate (a p : P) (col : Col) (O : Finset (P × Col)) :
    bRule (p + a) col (O.image (fun x => (x.1 + a, x.2))) =
      ((bRule p col O).1, (bRule p col O).2 + a) := by
  show bRule (p + a) col (trO a O) = _
  unfold bRule
  by_cases h0 : col = cOff ∨ col = cMid
  · rw [ite_eq_left h0, ite_eq_left h0]; exact offRule_tr p a O col
  rw [ite_eq_right h0, ite_eq_right h0]
  by_cases h1 : col = cCand
  · rw [ite_eq_left h1, ite_eq_left h1]; exact candRule_tr p a O
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : col = cVmove
  · rw [ite_eq_left h2, ite_eq_left h2]; exact pair_eq (hDest_tr p a O)
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : col = cHmove
  · rw [ite_eq_left h3, ite_eq_left h3]; exact hmoveRule_tr p a O
  rw [ite_eq_right h3, ite_eq_right h3]
  by_cases h4 : col = cAmove
  · rw [ite_eq_left h4, ite_eq_left h4]
  rw [ite_eq_right h4, ite_eq_right h4]
  by_cases h5 : col = cPivot
  · rw [ite_eq_left h5, ite_eq_left h5]; exact pivotRule_tr p a O
  rw [ite_eq_right h5, ite_eq_right h5]
  by_cases h6 : col = cFree
  · rw [ite_eq_left h6, ite_eq_left h6]; exact freeRule_tr p a O
  rw [ite_eq_right h6, ite_eq_right h6]
  by_cases h6' : col = cPrefree
  · rw [ite_eq_left h6', ite_eq_left h6']; exact prefreeRule_tr p a O
  rw [ite_eq_right h6', ite_eq_right h6']
  by_cases h7 : col = cExpansion
  · rw [ite_eq_left h7, ite_eq_left h7]; exact expRule_tr p a O
  rw [ite_eq_right h7, ite_eq_right h7]
  by_cases h8 : col = cPemove
  · rw [ite_eq_left h8, ite_eq_left h8]
  rw [ite_eq_right h8, ite_eq_right h8]
  by_cases h9 : col = cExpanded
  · rw [ite_eq_left h9, ite_eq_left h9]; exact expandedRule_tr p a O
  rw [ite_eq_right h9, ite_eq_right h9]
  by_cases h10 : col = cVertex
  · rw [ite_eq_left h10, ite_eq_left h10]; exact vertexRule_tr p a O
  rw [ite_eq_right h10, ite_eq_right h10]
  by_cases h11 : col = cEmove
  · rw [ite_eq_left h11, ite_eq_left h11]
  rw [ite_eq_right h11, ite_eq_right h11]
  by_cases h12 : col = cAlign1 ∨ col = cAlign1o
  · rw [ite_eq_left h12, ite_eq_left h12]; exact align1_tr p a col O
  rw [ite_eq_right h12, ite_eq_right h12]
  by_cases h13 : col = cAlign2
  · rw [ite_eq_left h13, ite_eq_left h13]
  rw [ite_eq_right h13, ite_eq_right h13]
  exact mvRule_tr p a O col

end

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program




