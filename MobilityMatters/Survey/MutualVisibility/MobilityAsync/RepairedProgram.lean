module

public import MobilityMatters.Survey.MutualVisibility.MobilityAsyncModel
public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayerRun

@[expose] public section

/-!
# The repaired program for all starts: three small hops, seven colours (statements only)

Hub task 6917, a design contract, approved as a design on 24 Dec 2026.  Source of the row:
[Pramanick2026Mutual], publisher PDF, pp. 470-486; Theorem 1, p. 486.  **This is our own program,
not the one of [Pramanick2026Mutual].**  It was a conjectured program.
**Its hop rule fails (O3 below)**; `RepairedHop.lean` (hub task 6971) replaces it.

It uses no layers.  It is meant to replace all printed phases: the detection of the innermost layer
(pp. 475-476), Alg. 1 and Alg. 2 (pp. 478-480), Alg. 3 (pp. 479-482), Case B (pp. 481-484) and
Alg. 4 (pp. 485-486), and also both parts of our stage 1 (task 6909), the collinear part included.

**The program.**  A robot makes three hops.  It shows `move h` during hop `h` and `done h` after it.
* OFF: wait while the robot is strictly between two other seen robots that both show OFF or
  `move 0`; otherwise make hop 0.
* `done h`, `h < 2`: wait while a robot with a smaller `rank` is seen; otherwise make hop `h + 1`.
* `done 2`: stay.

A hop (`IsHop`) is at most 1/32 of the width of the view and of the least distance.  Its direction
is perpendicular to the line through the best possible centre of a half-turn symmetry
(`BestCentre`), if the view has one; otherwise it is as far as possible from all lines through a
seen robot (`Clearest`).  Its length carries a number that determines the view up to similarity
(`Mantissa`), so that two robots hop in the same proportion only if their views are alike.

**The mantissa is not computable.**  It is any injective function on the similarity classes of
coloured views; no formula or algorithm for it is given.  The model allows every function as a
program, so such a program is a program of the model, but it is not one a robot could run as it
stands.

**Slow or faulty?**  A slow robot shows `move h` and is waited for.  A robot that shows `done h` has
ended its hop, or is faulty; no robot has to know which.

## Which mantissas the statements are about

* `HopNoCollisionStmt`, `HopDetectStmt`, `HopCertifyStmt`: **every** mantissa.  The arguments we
  have for them use only that a hop is short and not zero, not that the mantissa is injective.
* `HopSpreadStmt`: **a chosen** mantissa ("there is one").  It may be false for a badly chosen
  injective mantissa, see O2.
* `WholeProgramStmt`: one chosen mantissa for all four properties.

## Open points

* **O1, PROVED.**  A mantissa exists (`MantissaExistsStmt`), by `mantissa_exists` in
  `HopSteerFree.lean`: there are at most continuum many finite coloured views.
* **O2, OPEN.**  Injectivity excludes equal proportions for two robots.  It does not exclude that
  three robots that all hop become collinear by accident.  The proof may need a stronger choice of
  the mantissa.
* **O3, REFUTED (hub task 6937, `RepairedSteering.lean`).**  A robot
  that does not see all robots may take a wrong centre,
  for example the robot at `(2,2)` among `(0,0)`, `(0,2)`, `(0,-2)`, `(1,-2)`, `(-1,2)`, `(2,-2)`,
  `(-2,2)`.  Then its hop is not perpendicular to the line through the true centre.  Such a
  hop can make the start symmetric about a dead robot, and pairs then stay hidden for ever: the first
  hop is proved in Lean (`steering`, `RepairedSteering.lean`), the continuation is an exact simulation,
  so `¬ WholeProgramStmt` is not a theorem.  `RepairedHop.lean` (rule T) replaces the hop rule by
  Margin and SteerFree: `MarginStmt` is proved (`margin`, `HopMargin.lean`), while `SteerFreeStmtT`
  is refuted (`not_steerFreeStmtT`, `HopSteerFree.lean`); `HopSpreadStmtT` and `WholeProgramStmtT`
  are refuted by a run, not in Lean (the run of #6989).
* **O4, OPEN for rule H; PROVED for rule T.**  For the hop rule H of this file the bound of `4 k + 16`
  epochs is a guess from a hand argument and from round counts of simulations; it is not derived for
  ASYNC.  For rule T of `RepairedHop.lean`, `HopDetect.lean` proves `HopDetectStmtT`
  (`hopDetect_stmtT`), and `DetectRun.all_done` shows `2 k + 5` epochs suffice, so `4 k + 16` holds.
* **O5, OPEN.**  The design uses the exclusions E0 and E1.  Whether E2 and E3 are needed was not
  examined.

## A test that every later rule must pass

An earlier version of the rule hopped along the bisector of a widest angle between the lines to the
seen robots, whether or not the view had a possible centre.  **It fails** on the start `(0,0),
(1,-1), (-4097/4096, 4097/4096), (3,1), (-3,-1)`, robots 0 to 4 in this order.  Robot 0 is faulty
and never moves.  The start is not symmetric under the half-turn about robot 0, so E0 does not
apply.  Robots 1 and 2 hop first, and both fail on the way, at two points that are opposite with
respect to `(0,0)`.  From then on the configuration, colours included, is symmetric about robot 0,
and under a symmetric schedule the robots 3 and 4, which are not faulty, stay hidden from each
other for ever.  The search found 532 such runs in 46,667 starts; random schedules had not found
any.  This is an exact simulation, not a Lean proof, and it says nothing about other rules.  The
present rule hops perpendicular to the line through the possible centre because of this run.

## What was tested, and what was not

Simulation with exact fractions (notes of task 6917); this is evidence, not a proof.  No failure of
the present rule was found.
* **The simulated rule is not exactly the rule below.**  It rounds the bisector and the unit of
  length to rational numbers and uses a hash value as the mantissa (60 bits, 12 bits in the
  exhaustive searches).
* Exhaustive searches over schedules were finished for three robots on a line (two starts, every
  fault set) and for some starts of four robots in which only one named robot may fail; for the
  start `0, 1, 2, 3` on a line, hops to one side only.
* **Every search of the three-hop rule is cut**: a branch ends once no three robots are collinear
  and all pending steps are at most 1/16 of the width.  That such a branch cannot fail is the
  width lemma, which the searches assume and do not test.
* **No exhaustive search with five robots was finished**, nor one with four robots of which several
  may fail.
* For a triangle with one robot strictly inside, three robots are never collinear at the start.
  The search of the three-hop rule is cut there by the width lemma and adds nothing to it; without
  the cut only a one-hop version was searched to the end.
* Random ASYNC schedules, 3 to 9 robots: 306 runs.  Synchronous runs with random faulty sets, 3 to
  12 robots: 268 runs, one of them excluded.
* The attack of the last section, first hop: 38,850 starts, no success; at every hop level under a
  symmetric schedule: 937 starts, no success.
* One hop instead of three fails.  With two hops one run failed with a mantissa of 12 bits; it did
  not fail with 60 bits on the same random stream, and no other failure was found.  The exhaustive
  searches above use 12 bits.  That two hops are too few is not shown.

## Status

**Nothing is proved here** except the number of colours.  In particular this file does not prove
that a program with `AgreesH` exists, without which the statements over all runs would be empty.
A proof of it, for every mantissa and every `k`, is in a scratch file that is not part of the
library (`chk_agrees`, notes of task 6917).

| source | Lean name | status |
|---|---|---|
| own, the colours | `HopColour`, `card_hopColour` | DEFINED; the count 7 is PROVED |
| own, the rule | `TableH`, `AgreesH` | DEFINED |
| own, lengths that determine the view exist (O1) | `MantissaExistsStmt` | PROVED (`mantissa_exists`, `HopSteerFree.lean`) |
| own, no two robots meet; every mantissa | `HopNoCollisionStmt` | STATED ONLY for rule H; for rule T PROVED (`hopNoCollision_stmtT`, `HopNoCollision.lean`) |
| own, everybody ends its hops; every mantissa (O4) | `HopDetectStmt` | STATED ONLY for rule H; for rule T PROVED (`hopDetect_stmtT`, `HopDetect.lean`; `DetectRun.all_done` gives `2 k + 5` epochs) |
| own, a robot still at its start after hop 0 is faulty; every mantissa | `HopCertifyStmt` | STATED ONLY for rule H; for rule T PROVED (`hopCertify_stmtT`, `HopCertify.lean`) |
| own, stillness and mutual visibility; a chosen mantissa (O2) | `HopSpreadStmt` | STATED ONLY for rule H; for rule T `HopSpreadStmtT` is refuted by a run, not in Lean (#6989) |
| own, the whole program; a chosen mantissa | `WholeProgramStmt` | STATED ONLY for rule H; for rule T `WholeProgramStmtT` is refuted by a run, not in Lean (#6989) |
| p. 486 Theorem 1, the survey row | none | STATED ONLY elsewhere; not proved here |
-/

namespace MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedProgram

open MobilityMatters.Formalization MobilityMatters.Assemble MobilityMatters.Assemble.Plane
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayer

noncomputable section

open Classical

/-! ## Colours -/

/-- The **colours**: not yet moved, in hop `h`, hop `h` ended (`h = 0, 1, 2`). -/
inductive HopColour where
  /-- the robot has not moved -/
  | off
  /-- the robot is in hop `h` -/
  | move (h : Fin 3)
  /-- the robot has ended hop `h` -/
  | done (h : Fin 3)
  deriving DecidableEq, Fintype

/-- The program has seven colours. -/
theorem card_hopColour : Fintype.card HopColour = 7 := by decide

/-- The progress a colour stands for.  It never decreases in a run. -/
def HopColour.rank : HopColour → ℕ
  | .off => 0
  | .move h => 2 * h + 1
  | .done h => 2 * h + 2

/-- A coloured view, the robot's own point included. -/
abbrev HView : Type := Finset (P × HopColour)

/-! ## The length of a hop -/

/-- The coloured view `O'` from `p'` is the view `O` from `p` in other coordinates (a similarity,
reflections included). -/
def Alike (p : P) (O : HView) (p' : P) (O' : HView) : Prop :=
  ∃ g : P ≃ᵃ[ℝ] P, ∃ s : ℝ, 0 < s ∧ (∀ x y, dist (g x) (g y) = s * dist x y) ∧
    g p = p' ∧ O' = O.image fun x => (g x.1, x.2)

/-- A **mantissa**: a number in `[1/2, 1)` for every own point, own colour and view, equal exactly
for views that are alike with the same own colour.  It is not computable, and no formula for it is
given; the model allows every function in a program. -/
structure Mantissa where
  /-- the number -/
  val : P → HopColour → HView → ℝ
  mem : ∀ p c O, val p c O ∈ Set.Ico (1 / 2 : ℝ) 1
  eq_iff : ∀ p c O p' c' O', val p c O = val p' c' O' ↔ c = c' ∧ Alike p O p' O'

/-- A mantissa exists (O1; proved in `HopSteerFree.lean`, `mantissa_exists`). -/
def MantissaExistsStmt : Prop := Nonempty Mantissa

/-- `ρ` is the distance from `p` to a nearest other seen robot. -/
def IsNear (p : P) (O : HView) (ρ : ℝ) : Prop :=
  (∃ z ∈ pts O, z ≠ p ∧ dist p z = ρ) ∧ ∀ z ∈ pts O, z ≠ p → ρ ≤ dist p z

/-- A step of length `δ` is **small**: at most 1/32 of the distance to every seen robot and of every
altitude of every non-collinear triple of the view. -/
def SmallStep (p : P) (O : HView) (δ : ℝ) : Prop :=
  (∀ z ∈ pts O, z ≠ p → 32 * δ ≤ dist p z) ∧
    ∀ a ∈ pts O, ∀ b ∈ pts O, ∀ c ∈ pts O, cr a b c ≠ 0 → 32 * (δ * dist a b) ≤ |cr a b c|

/-- `δ` is the **length of the hop**: mantissa times least distance, halved as often as needed. -/
def IsHopLength (μ : Mantissa) (p : P) (c : HopColour) (O : HView) (δ : ℝ) : Prop :=
  ∃ ρ, IsNear p O ρ ∧ ∃ n : ℕ, δ = (1 / 2 : ℝ) ^ n * (μ.val p c O * ρ) ∧ SmallStep p O δ ∧
    ∀ m < n, ¬ SmallStep p O ((1 / 2 : ℝ) ^ m * (μ.val p c O * ρ))

/-! ## The direction of a hop -/

/-- A robot may stand at `x` as far as the robot at `p` can tell: one is seen there, or `x` is
hidden behind a seen robot. -/
def MayStand (p : P) (O : HView) (x : P) : Prop :=
  x ∈ pts O ∨ ∃ b ∈ pts O, b ≠ p ∧ b ∈ openSegment ℝ p x

/-- Up to the relative error `ε`, `c` can be the centre of a half-turn symmetry: opposite to every
seen robot off the line `p c` a robot may stand, at a distance from `c` in ratio at most `1 + ε`. -/
def CentreUpTo (p : P) (O : HView) (c : P) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ z ∈ pts O, cr p c z ≠ 0 →
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 + ε ∧ 1 ≤ l * (1 + ε) ∧ MayStand p O (c + l • (c - z))

/-- The points considered as a centre: a seen robot, or a point hidden behind one and strictly
between two seen robots; some seen robot must be off the line. -/
def Candidate (p : P) (O : HView) (c : P) : Prop :=
  c ≠ p ∧ (∃ z ∈ pts O, cr p c z ≠ 0) ∧ (c ∈ pts O ∨ MayStand p O c ∧
    ∃ z ∈ pts O, ∃ w ∈ pts O, cr p c z ≠ 0 ∧ c ∈ openSegment ℝ z w)

/-- `c` is a **best possible centre**: the least error, and among these a seen robot first. -/
def BestCentre (p : P) (O : HView) (c : P) : Prop :=
  Candidate p O c ∧ ∃ ε, CentreUpTo p O c ε ∧
    ∀ c' ε', Candidate p O c' → CentreUpTo p O c' ε' →
      ε ≤ ε' ∧ (ε = ε' → c' ∈ pts O → c ∈ pts O)

/-- The unit vector `v` keeps the angle with sine at least `σ` to every line through `p` and another
seen robot. -/
def ClearBy (p : P) (O : HView) (v : P) (σ : ℝ) : Prop :=
  ‖v‖ = 1 ∧ ∀ z ∈ pts O, z ≠ p → σ * dist p z ≤ |wedge v (z - p)|

/-- `v` is a **clearest direction**: the unit vector farthest from all these lines (it halves a
widest angle between them); among those, the one that points most towards the average. -/
def Clearest (p : P) (O : HView) (v : P) : Prop :=
  ∃ σ, ClearBy p O v σ ∧ (∀ v' σ', ClearBy p O v' σ' → σ' ≤ σ) ∧
    ∀ v', ClearBy p O v' σ → inner ℝ v' (mean (pts O) - p) ≤ inner ℝ v (mean (pts O) - p)

/-- The robot at `p` may take the direction `v`.  Where several directions are left the frame
decides, so the adversary may choose. -/
def HopDirection (p : P) (O : HView) (v : P) : Prop :=
  ‖v‖ = 1 ∧ ((∃ c, BestCentre p O c ∧ inner ℝ v (c - p) = 0) ∨
    ((¬ ∃ c, BestCentre p O c) ∧ Clearest p O v))

/-- `y` is the target of a **hop** from `p`. -/
def IsHop (μ : Mantissa) (p : P) (c : HopColour) (O : HView) (y : P) : Prop :=
  ∃ δ v, IsHopLength μ p c O δ ∧ HopDirection p O v ∧ y = p + δ • v

/-! ## The rule -/

/-- An OFF robot waits: it is strictly between two other seen robots that have not ended hop 0.  The
two points must differ, since the open segment from a point to itself is that point. -/
def HopBlocked (p : P) (O : HView) : Prop :=
  ∃ a ∈ O, ∃ b ∈ O, a.1 ≠ b.1 ∧ a.2.rank < 2 ∧ b.2.rank < 2 ∧ p ∈ openSegment ℝ a.1 b.1

/-- A robot waits: a robot with less progress is seen. -/
def SeesEarlier (c : HopColour) (O : HView) : Prop := ∃ a ∈ O, a.2.rank < c.rank

/-- **The rule** as a condition on the output `(colour, target)` of the robot at `p` with colour `c`
and coloured view `O`. -/
def TableH (μ : Mantissa) (p : P) (c : HopColour) (O : HView) (out : HopColour × P) : Prop :=
  match c with
  | .off => (HopBlocked p O → out = (.off, p)) ∧
      (¬ HopBlocked p O → out.1 = .move 0 ∧ IsHop μ p .off O out.2)
  | .move h => out = (.done h, p)
  | .done h =>
      if h2 : (h : ℕ) + 1 < 3 then
        (SeesEarlier (.done h) O → out = (.done h, p)) ∧
          (¬ SeesEarlier (.done h) O →
            out.1 = .move ⟨h + 1, h2⟩ ∧ IsHop μ p (.done h) O out.2)
      else out = (.done h, p)

variable {k : ℕ}

/-- The program **agrees with the rule**: its colours are the seven colours, it starts OFF, and
every Compute from a view that shows another robot follows `TableH` in the local coordinates of the
robot. On a view that shows no other robot there is no least distance and no hop, so nothing is
asked there; such a view does not occur with two or more robots at distinct points. -/
structure AgreesH (μ : Mantissa) (alg : PlaneAlgo axes_mobility_async k)
    (ι : HopColour ≃ Fin alg.c) : Prop where
  init : alg.initLight = ι .off
  rule : ∀ (v : LightView Multiplicity.none (Fin alg.c) k) (c : HopColour),
    v.ownLight = some (ι c) → (v.own, ι c) ∈ v.othersLights →
      (∃ a ∈ v.othersLights, a.1 ≠ v.own) →
      TableH μ v.own c (Finset.image (fun x : P × Fin alg.c => (x.1, ι.symm x.2)) v.othersLights)
        (ι.symm (alg.compute v).2.1, (alg.compute v).2.2)

/-! ## The properties of one run -/

section Run

variable {alg : PlaneAlgo axes_mobility_async k}

/-- The colour of robot `i` at time `t`. -/
def hopColourAt (ι : HopColour ≃ Fin alg.c) (r : PlaneMobilityRun axes_mobility_async alg) (t : ℕ)
    (i : Fin k) : HopColour := ι.symm ((r.state t).conf i).1.2

/-- No two robots, faulty ones included, are ever at the same point in this run. -/
def NoCollisionIn (r : PlaneMobilityRun axes_mobility_async alg) : Prop :=
  ∀ t i j, i ≠ j → r.posAt t i ≠ r.posAt t j

/-- In this run progress never decreases, and after `4 k + 16` epochs every robot has ended its last
hop.  The number `4 k + 16` is a guess (O4) for rule H; for rule T of `RepairedHop.lean`,
`HopDetect.lean` proves `2 k + 5` epochs suffice (`hopDetect_stmtT`, `DetectRun.all_done`). -/
def DetectIn (ι : HopColour ≃ Fin alg.c) (r : PlaneMobilityRun axes_mobility_async alg) : Prop :=
  (∀ t t' i, t ≤ t' → (hopColourAt ι r t i).rank ≤ (hopColourAt ι r t' i).rank) ∧
    ∀ T, PlaneMobilityRun.EpochsOn r Set.univ (4 * k + 16) 0 T →
      ∀ t ≥ T, ∀ i, hopColourAt ι r t i = .done 2

/-- In this run a robot that has ended hop 0 and stands at its start is faulty and never moves. -/
def CertifyIn (ι : HopColour ≃ Fin alg.c) (r : PlaneMobilityRun axes_mobility_async alg) : Prop :=
  ∀ t i, hopColourAt ι r t i = .done 0 → r.posAt t i = r.posAt 0 i →
    i ∈ r.data.faulty ∧ ∀ t', r.posAt t' i = r.posAt 0 i

/-- In this run, after `4 k + 16` epochs (a guess, O4, for rule H), every robot stands still for ever and the
robots that are not faulty see each other pairwise. -/
def SpreadIn (r : PlaneMobilityRun axes_mobility_async alg) : Prop :=
  ∀ T, PlaneMobilityRun.EpochsOn r Set.univ (4 * k + 16) 0 T →
    (∀ i, ∀ t ≥ T, r.posAt t i = r.posAt T i) ∧
      ∀ t ≥ T, SeeEachOtherOn (correctSet r.data) (r.posAt t)

end Run

/-! ## The statements -/

/-- The property `Q` holds **in all runs for the mantissa `μ`**: for every team of two or more
robots, every program that agrees with the rule for `μ`, every start with distinct points, on a
line or not, with any number of layers, and every admitted run.  The exclusions are those of the
model (`MobilityExcluded`). -/
def InAllRuns (μ : Mantissa)
    (Q : ∀ {k : ℕ} {alg : PlaneAlgo axes_mobility_async k}, (HopColour ≃ Fin alg.c) →
      PlaneMobilityRun axes_mobility_async alg → Prop) : Prop :=
  ∀ (k : ℕ) (alg : PlaneAlgo axes_mobility_async k) (ι : HopColour ≃ Fin alg.c),
    2 ≤ k → AgreesH μ alg ι → ∀ w : PlaneInstance k, Function.Injective w.start →
      ∀ r : PlaneMobilityRun axes_mobility_async alg,
        MobilityAdmitted parts_mobility_async axes_mobility_async
          (PlaneInstance.initialConf axes_mobility_async alg rfl w) r → Q ι r

/-- **NoCollision**, for **every** mantissa: no two robots ever meet. -/
def HopNoCollisionStmt : Prop := ∀ μ, InAllRuns μ fun _ r => NoCollisionIn r

/-- **Detect**, for **every** mantissa: progress never decreases, and all hops end in time. -/
def HopDetectStmt : Prop := ∀ μ, InAllRuns μ fun ι r => DetectIn ι r

/-- **Certify**, for **every** mantissa: a robot that ended hop 0 at its start is faulty and never
moves. -/
def HopCertifyStmt : Prop := ∀ μ, InAllRuns μ fun ι r => CertifyIn ι r

/-- **Spread**, for **a chosen** mantissa: in the end all robots stand still and the robots that are
not faulty see each other.  Not claimed for every mantissa: an injective one may still let three
hopping robots become collinear (O2). -/
def HopSpreadStmt : Prop := ∃ μ, InAllRuns μ fun _ r => SpreadIn r

/-- **The whole program**: for **one chosen** mantissa all four properties hold in all runs. -/
def WholeProgramStmt : Prop :=
  ∃ μ, InAllRuns μ fun ι r => NoCollisionIn r ∧ DetectIn ι r ∧ CertifyIn ι r ∧ SpreadIn r

end

end MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedProgram
