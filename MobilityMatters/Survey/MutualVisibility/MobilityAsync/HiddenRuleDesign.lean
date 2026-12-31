module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Algebra.AlgebraicCard
public import Mathlib.Algebra.FreeAlgebra.Cardinality
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Logic.Equiv.List
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import MobilityMatters.Formalization.Claims.MutualVisibility.MobilityAsync
public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedHop
public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedStageOne
public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.SteeringForced
public import MobilityMatters.Survey.MutualVisibility.Shared.LeastboundLe

@[expose] public section

/-!
# A program for mobility faults under ASYNC: hidden robots hop in a stable direction (design)

Hub task 7069, a design, after `CentreFirst.lean` (#7035), `HiddenPair.lean` (#7028) and
`SteeringForced.lean` (#7008).  Source of the row: [Pramanick2026Mutual], publisher PDF, pp. 470-486;
Theorem 1, p. 486 (`O(N)` epochs; 35 colours by Section 1); mobility faults at any time, pp. 472,
474; mirrored frames about a dead middle robot, p. 471.  **The program is our own; the printed algorithm of
[Pramanick2026Mutual] is not proved, and nothing here speaks for or against it.  No row is booked: the row
follows only from seven open statements, B to H** (`row_of_stmts`).  Simulations are evidence, not proofs.

**Repair after the review of 25 Dec 2026.**  In the first version the hidden hop used one bit per robot seen ("it
sees the centre").  With arbitrary bits no stable rule exists: two robots on one ray at distances `1` and `1 + ε` with
different bits swap places, the view of the observer turns by 120 degrees, and `pos`, `equiv` and `stable`
contradict each other.  Now the hidden hop uses the points only.  **A stable rule exists** (`stableDirStmt`), so a
design exists (`exists_design`) and the statements C to H are not about an empty type.

**The line clause** (changed after the first ruling, approved on 25 Dec 2026).  The first table let the *inner* robots
leave a line first: a robot with neighbours on both sides hops, an end robot only when its neighbour shows DE.  The
run that refutes it (exact simulation, not in Lean): `a, b, c, d, e` start at `(-2,0), (-1,0), (0,0), (1,0), (2,0)`, all
OFF; `b`, `c`, `d` are faulty; `h` is the length of a line hop, the same for all.
1. `b`, `c`, `d` Look; all three will hop, with side up.
2. `d` is stopped at once at `(1,0)` and shows DE.
3. `e` Looks, sees only `d` with DE, hops to `(2,h)` and shows DE.
4. `c` is stopped at `(0,h/2)`, `b` is stopped at `(-1,h)`; both show DE.
Now the team is symmetric under the half-turn about `c`, which is dead and has moved, so E0 does not exclude the run.
`a` and `e` are opposite, their views stay alike, and they stay hidden from each other for ever, whatever the length
factor is.  Now the *outer* robots leave first (`MayLeave`).

## The program

* **Line** (OFF, LM, DE).  A robot with a view on a line hops perpendicular to it if it sees no LM and at most one
  robot that does not show DE; from N1 only with robots on both sides.  Hence a robot that hops has only
  immobile robots on one side (hand argument).
* **Who is facing** (N1, N2, NF, NX).  Two rounds of waiting; the facing robot, if any, hops first and alone (CM).
  If it is not facing afterwards, or nobody was, the free levels begin.
* **Stuck centre** (`c j`, CZ, CE).  Five times it asks the robots that see it (VM, VA, VB) for a hop perpendicular to
  their line to it.  Then rounds (ZG, ZF) for the robots that do not see it (HU, HM, HR, HX, HD): each makes one
  hop in the direction of a `StableRule`, whatever hides the centre from it; no dominator is used.  If some robot
  now sees the centre (HX), the five hops start again; otherwise CE.
* **Free levels** (`e n`, `m n`, `d n`).  Three hops in a direction off all lines (`Selector`).
* **Stopping rule.**  All `d 2`, or a centre CE.  No halting state is used.

The target is any function that satisfies the table; selector, factor and stable rule are not computable, and
no formula is given.  The model allows every function.

## Why `SteeringForced.LevelStep` is replaced

`LevelStep` allows a robot that does not see the balanced centre only a `HiddenHop`: perpendicular to a `block`
robot that dominates the one that hides the centre.  In the start `stuckStart` no such robot exists
(`CentreFirst.stuck_no_dominator`), so a program that obeys it can never move the two live robots, and any program
that solves this start violates it.  `StableLevel` asks for a `StableHop` instead.  `LevelStep` is untouched.

Only a robot that **sees** the centre may move perpendicular to its line to it.  The first version of `StableLevel` allowed this to
hidden robots, too, and then C fails (hand argument): `c = 0`, `±(1,0)`, `z = (3,0)`, `w = (-3-ε,0)` and a pair `±p`
off the line, for a rule whose line for the view of `z` is not perpendicular to the axis.  `z` makes a stable hop
`u` with first coordinate `ε`, `w` moves by `(0, -u₂)`, and the team is symmetric.  No robot of the program does this:
a robot that does not see the centre does not know that line.

## What F and G need beyond `mantissa_exists` (#6988)

An injective factor is not enough: with three free levels an adversary that may fix the factors of the second
of two live robots (consistent with some injective factor) keeps the pair hidden (1 of 28 starts).  `Factor` is
generic: transcendental over the shapes of all views of at most its rank and over all factors of smaller rank.
**Such a factor exists** (`exists_factor`).  Hand argument for G: a live pair `a`, `b` stays blocked by `m` in
a level only if the three hops satisfy one equation.  The robots off the line that `a` and `b` both see fix the
placement of the two views up to finitely many cases, and then a generic factor excludes the equation, except
in the level in which `m` dies and in the level in which all commonly seen robots die.  So at most two levels
are bad, and three suffice.  Two do not: there the same adversary wins (8 of 281 starts).  For F: five levels,
and the pair is blocked by the centre itself only if the two views are alike in all of them.  F and G still have to
treat views that are alike; there `NoLiveSteering` and `NoLiveSteering.no_mirrored_pair` are used.

## Why a stable rule exists (A, proved)

`StableRule.stable` has its constant in the open: it is `1`, chosen before the views and the number of robots,
because the margin may depend on the view.  With the plane as the complex numbers and the own point at `0`, take
products of the power sums `∑ z^p * conj z^q` over the robots seen (`wd`).  A product has a weight: a turn by `θ` turns
it by weight times `θ`.
* If no product of weight 1 differs from 0, the view is rotational (`rotational_of`).  Otherwise such a product is a
  direction that is the same in all coordinates.
* It is turned by an angle off all robots seen, to the side given by the sign of the imaginary part of a product of
  weight 0.  If all these are real, the view has a mirror, and its normal is taken (`mirror_of_top`).
* The triples (product, product, angle) are countable; the least one that can be used is taken (`idx`).  Close views with
  equally many robots seen are the same up to small displacements (`close_match`); a view that shows more robots
  than a close one comes first; then the smaller index comes first.  Of two close views the one that comes first has
  a small margin if the lines differ much (`dir_close`).  The margin is the greatest number for which this holds (`mrg`).
The rule is not computable and no formula for the margin is given.  `stable_pair` shows that this bound and the length
`margin^2 / 128` exclude that the two hops of a pair cancel its displacement.

## Tests (exact fractions, `ownscratch/lane6/7069`)

The selector and the factor are replaced by an oracle on classes of views (128 random bits), because the ones used
here are not computable.  The table below was compared with the tested one on 600,000 random inputs: no difference.
* Line phase, exhaustive over orders, old Looks, sides, stops at `0`, `1/2`, `1`, equal lengths: 3, 4, 5 robots, all fault
  sets, no bad state; the old clause fails.  Six robots: search cut for 7 fault sets.
* Whole ASYNC runs, with the bits: 96,087 with three robots on a line; and lines, blocked pairs, balanced centres, alike views, and hidden
  robots with a mirror view chosen on purpose: no failure.  The matching adversary wins with one free level.
* `HiddenViewStmt`: 172,696 hidden robots, no counterexample; refuted afterwards by proof (HiddenView.lean).
* The hidden hop **without bits** (`ownscratch/lane2/7069`), with an explicit rule in place of the one of `stableDirStmt`: clearest line
  among the perpendiculars and bisectors, finitely many invariants for ties, normal of the mirror.  10,549 pairs of close views of two
  partners, 753 of the views with a mirror: no pair closed.  Whole runs: 1,580 (two adversaries) with a hidden robot whose view has a mirror on purpose
  (314 such hops computed), 1,917 with alike views, 5,469 with blocked pairs or a dead balanced centre, 1,561 of the
  old families, 1,097 from the named starts: no live pair hidden at the end, no steering.  Two runs with three robots were stopped by
  the checker because the team was back on a line, which is allowed.
* **Not done**: no exhaustive search beyond the line phase; that a generic factor cannot be matched in the other levels is not
  tested, only argued.

## Status

| source | Lean name | status |
|---|---|---|
| own, colours and their number | `Col`, `card_col` | DEFINED; 34 is PROVED |
| own, the colour table and the hops | `rule`, `IsHop`, `Table`, `Agrees`, `Design` | DEFINED |
| own, I: the program exists over the model, one for all teams | `exists_agrees` | PROVED (for every selector, factor and stable rule) |
| own, a selector, a factor, a stable rule and a program exist together | `exists_design` | PROVED |
| own, the hops of the table exist | `exists_free_hop`, `exists_line_hop`, `exists_perp_hop`, `exists_hidden_hop` | PROVED (hypotheses: another robot is seen; view on a line; a centre is seen; view neither on a line nor rotational) |
| own, directions of the free hops | `Selector`, `exists_selector` | DEFINED, existence PROVED |
| own, a generic factor of the lengths | `Factor`, `Factor.eq_iff`, `exists_factor` | DEFINED, injectivity and existence PROVED |
| own, the new condition on one level | `StableHop`, `StableLevel`, `StableLevels` | DEFINED |
| own, core of C | `stable_pair` | PROVED (hypotheses: positive margins, both directions clear of the displacement, the margin bound, the two lengths) |
| own, A: a stable rule exists | `StableRule`, `StableDirStmt`, `stableDirStmt` | DEFINED, existence PROVED |
| own, B: views of robots hidden from a balanced robot | `HiddenViewStmt` | REFUTED (`not_hiddenViewStmt` in HiddenView.lean) |
| own, C: a level makes no new opposite pair | `StableSafeStmt` | PROVED (`stableSafeStmt` in StableSafe.lean, which does not use its false premise B) |
| own, D: the line phase | `LinePhaseStmt` | STATED ONLY |
| own, E: waiting, the run is cut into levels | `WaitingStmt` | REFUTED (`not_waitingStmt` in HiddenRuleWaiting.lean) |
| own, F: sight at CE | `CentreSpreadStmt` | STATED ONLY |
| own, G: sight after the free levels | `FreeSpreadStmt` | STATED ONLY |
| own, H: `C N + C` epochs | `EpochsStmt` | STATED ONLY |
| own, no live pair is steered | `noLiveSteering_of_levels` | PROVED (CONDITIONAL: `HiddenViewStmt`, `StableSafeStmt`; VACUOUS, since `HiddenViewStmt` is false; hypotheses: `StableLevels` and off the line from `T₀` on, no steering up to `T₀`) |
| own, no mirrored live pair about a dead robot | `NoLiveSteering.no_mirrored_pair` | PROVED (hypotheses: `MobilityAdmitted`, `NoLiveSteering`) |
| own, the goal in `C N + C` epochs | `Design.goal` | PROVED (CONDITIONAL: B, C, and D to H for the design; VACUOUS, since B is false) |
| p. 486 Theorem 1, the row | `row_of_stmts`, `Design.row` | PROVED (CONDITIONAL: `HiddenViewStmt`, `StableSafeStmt`, `LinePhaseStmt`, `WaitingStmt`, `CentreSpreadStmt`, `FreeSpreadStmt`, `EpochsStmt`; VACUOUS, since `HiddenViewStmt` and `WaitingStmt` are false); the row itself stays STATED ONLY |

D to H are stated for every design; `Design.row` needs them for one design only.  The runs are exactly those of
`MobilityAdmitted`: every fault set of fewer than all robots, every time of the faults, frames new at every Look,
rigid moves of correct robots; excluded are the runs of `MobilityExcluded` (E0 to E3) and nothing else.

## Proof tasks (flat; none is filed)

Files in `Survey/MutualVisibility/MobilityAsync/`.
1. `HiddenView.lean`: B.  No prerequisite.
2. `StableSafe.lean`: C, from `stable_pair`.
3. `HiddenRuleBridge.lean`: the Compute of a run obeys `Table` in global coordinates; for 4 to 8.
4. `HiddenRuleLine.lean`: D.
5. `HiddenRuleWaiting.lean`: E.
6. `HiddenRuleEpochs.lean`: H.
7. `HiddenRuleFree.lean`: G.
8. `HiddenRuleCentre.lean`: F.
-/

namespace MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleDesign

open MobilityMatters.Formalization MobilityMatters.Assemble MobilityMatters.Assemble.Plane
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayer
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedHop (Sim dirOf lin_sub)
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.SteeringForced
  (Balanced NoNewBlock PerpHop PairsFrom balanced_of_halfTurn sbtw_iff_opp)

noncomputable section

open Classical

/-! ## Colours -/

/-- The **34 colours**. -/
inductive Col where
  /-- start colour -/
  | off
  /-- hops off a line -/
  | lm
  /-- has ended its hop off a line -/
  | de
  /-- the view is not a line -/
  | n1
  /-- all robots seen know that the team is not on a line -/
  | n2
  /-- not facing -/
  | nf
  /-- not facing, and no facing robot is seen -/
  | nx
  /-- the centre hops -/
  | cm
  /-- the stuck centre asks for perpendicular hop `j` -/
  | c (j : Fin 5)
  /-- the stuck centre asks for the hops of the hidden robots -/
  | cz
  /-- the stuck centre has ended -/
  | ce
  /-- sees the centre, hops perpendicular -/
  | vm
  /-- sees the centre, has ended an odd hop (`j = 0, 2, 4`) -/
  | va
  /-- sees the centre, has ended an even hop (`j = 1, 3`) -/
  | vb
  /-- sees the centre, the hidden robots may hop -/
  | zg
  /-- sees the centre, the hidden robots it sees have acted -/
  | zf
  /-- hidden from the centre, ready -/
  | hu
  /-- hidden from the centre, hops -/
  | hm
  /-- hidden, stays in this round -/
  | hr
  /-- was hidden, now sees the centre -/
  | hx
  /-- hopped and is still hidden, hence cannot move -/
  | hd
  /-- has ended free level `n` -/
  | e (n : Fin 3)
  /-- hops in free level `n + 1` -/
  | m (n : Fin 3)
  /-- has ended the hop of free level `n + 1` -/
  | d (n : Fin 3)
  deriving DecidableEq, Fintype

/-- The program has 34 colours; the row allows 35. -/
theorem card_col : Fintype.card Col = 34 := by decide

/-- The progress in the free levels; `0` for the other colours. -/
def freeRank : Col → ℕ
  | .e n => 3 * n + 1
  | .m n => 3 * n + 2
  | .d n => 3 * n + 3
  | _ => 0

/-- The progress in the start phase. -/
def startRank : Col → ℕ
  | .off | .lm | .de => 0
  | .n1 => 1
  | .n2 => 2
  | .nx => 4
  | .e _ | .m _ | .d _ => 5
  | _ => 3

/-- The colours shown during a hop, the free hops excepted. -/
def IsHopping (c : Col) : Prop := c = .lm ∨ c = .cm ∨ c = .vm ∨ c = .hm

/-- The colours of a centre. -/
def IsCentre (c : Col) : Prop := c = .cm ∨ c = .cz ∨ c = .ce ∨ ∃ j, c = .c j

/-- The colours of a robot that did not see the centre at the beginning of the round. -/
def IsHid (c : Col) : Prop :=
  c = .hu ∨ c = .hm ∨ c = .hr ∨ c = .hx ∨ c = .hd ∨ c = .nf ∨ c = .nx

/-- The colours of a robot that sees the centre. -/
def IsVis (c : Col) : Prop := c = .vm ∨ c = .va ∨ c = .vb ∨ c = .zg ∨ c = .zf

/-- The colour that says that perpendicular hop `j` has ended. -/
def doneCol (j : Fin 5) : Col := if (j : ℕ) % 2 = 0 then .va else .vb

/-! ## Views -/

/-- What a robot knows at a Look: its point, its colour, and the coloured points it sees, its own
included. -/
abbrev Obs : Type := P × Col × Finset (P × Col)

/-- The view in the coordinates given by `g`. -/
def act (g : P ≃ᵃ[ℝ] P) (x : Obs) : Obs := (g x.1, x.2.1, x.2.2.image fun a => (g a.1, a.2))

/-- Two views are **alike**: one is the other in the coordinates of a similarity (reflections
included). -/
def Alike (x y : Obs) : Prop := ∃ g s, Sim g s ∧ act g x = y

/-- The coloured points of the other robots. -/
def oth (x : Obs) : Finset (P × Col) := x.2.2.filter fun a => a.1 ≠ x.1

/-- Another robot is seen. -/
def HasOther (x : Obs) : Prop := ∃ z ∈ pts x.2.2, z ≠ x.1

/-- Another robot with colour `c` is seen. -/
def Sees (x : Obs) (c : Col) : Prop := ∃ a ∈ oth x, a.2 = c

/-- All other robots seen have a colour with property `Q`. -/
def AllSeen (x : Obs) (Q : Col → Prop) : Prop := ∀ a ∈ oth x, Q a.2

/-- The view is on one line. -/
def LineView (x : Obs) : Prop := ∀ a ∈ oth x, ∀ b ∈ oth x, cr x.1 a.1 b.1 = 0

/-- The robot is **facing**: opposite to every robot it sees it sees a robot. -/
def FacingView (x : Obs) : Prop := ∀ a ∈ oth x, ∃ b ∈ oth x, Sbtw ℝ a.1 x.1 b.1

/-- The robot may leave the line, **outer robots first**: no robot seen is hopping, and at most one
does not show DE. -/
def MayLeave (x : Obs) : Prop :=
  ¬ Sees x .lm ∧ ∀ a ∈ oth x, ∀ b ∈ oth x, a.2 ≠ .de → b.2 ≠ .de → a = b

/-- At least two robots are seen. -/
def TwoSeen (x : Obs) : Prop := ∃ a ∈ oth x, ∃ b ∈ oth x, a ≠ b

theorem pts_act (g : P ≃ᵃ[ℝ] P) (x : Obs) : pts (act g x).2.2 = (pts x.2.2).image g := by
  simp [act, pts, Finset.image_image, Function.comp_def]

theorem act_act (g h : P ≃ᵃ[ℝ] P) (x : Obs) : act h (act g x) = act (g.trans h) x := by
  simp [act, Finset.image_image, Function.comp_def]

theorem act_refl (x : Obs) : act (AffineEquiv.refl ℝ P) x = x := by simp [act]

theorem act_symm {g : P ≃ᵃ[ℝ] P} {x y : Obs} (h : act g x = y) : act g.symm y = x := by
  rw [← h, act_act, AffineEquiv.self_trans_symm, act_refl]

theorem sim_refl : Sim (AffineEquiv.refl ℝ P) 1 := ⟨one_pos, fun x y => by simp⟩

theorem sim_trans {g h : P ≃ᵃ[ℝ] P} {s t : ℝ} (hg : Sim g s) (hh : Sim h t) :
    Sim (g.trans h) (t * s) :=
  ⟨mul_pos hh.pos hg.pos, fun x y => by
    simp only [AffineEquiv.trans_apply]; rw [hh.dist, hg.dist, mul_assoc]⟩

theorem dirOf_trans (g h : P ≃ᵃ[ℝ] P) (s t : ℝ) (v : P) :
    dirOf h t (dirOf g s v) = dirOf (g.trans h) (t * s) v := by
  simp only [dirOf, map_smul, smul_smul, mul_inv]
  rfl

theorem dirOf_symm {g : P ≃ᵃ[ℝ] P} {s : ℝ} (hg : Sim g s) (v : P) :
    dirOf g.symm s⁻¹ (dirOf g s v) = v := by
  rw [dirOf_trans, AffineEquiv.self_trans_symm, inv_mul_cancel₀ hg.pos.ne']
  simp [dirOf]

/-- Being alike is an equivalence. -/
def alikeSetoid : Setoid Obs where
  r := Alike
  iseqv := ⟨fun x => ⟨_, 1, sim_refl, act_refl x⟩,
    fun ⟨g, s, h, e⟩ => ⟨g.symm, s⁻¹, h.symm, act_symm e⟩,
    fun ⟨g, s, h, e⟩ ⟨g', s', h', e'⟩ => ⟨g.trans g', s' * s, sim_trans h h', by
      rw [← act_act, e, e']⟩⟩

theorem hasOther_act {g : P ≃ᵃ[ℝ] P} {x : Obs} (h : HasOther x) : HasOther (act g x) := by
  obtain ⟨z, hz, hne⟩ := h
  exact ⟨g z, by rw [pts_act]; exact Finset.mem_image_of_mem _ hz, fun e => hne (g.injective e)⟩

/-! ## The direction of a free hop -/

/-- A **selector** fixes the direction of the hops of the centre and of the free hops: unit vectors off
all lines to the robots seen, the same in all coordinates.  Several directions are left only where a
symmetry of the view exchanges them; there the frame, so the adversary, decides. -/
structure Selector where
  /-- the directions allowed -/
  dir : Obs → Set P
  nonempty : ∀ x, HasOther x → (dir x).Nonempty
  unit : ∀ x, ∀ v ∈ dir x, ‖v‖ = 1
  off : ∀ x, ∀ v ∈ dir x, ∀ z ∈ pts x.2.2, z ≠ x.1 → wedge v (z - x.1) ≠ 0
  equiv : ∀ g s x, Sim g s → ∀ v ∈ dir x, dirOf g s v ∈ dir (act g x)
  symm : ∀ x, ∀ v ∈ dir x, ∀ w ∈ dir x, ∃ g s, Sim g s ∧ act g x = x ∧ dirOf g s v = w

/-- A unit vector off all lines to the robots seen. -/
theorem exists_off (x : Obs) (h : HasOther x) :
    ∃ v : P, ‖v‖ = 1 ∧ ∀ z ∈ pts x.2.2, z ≠ x.1 → wedge v (z - x.1) ≠ 0 := by
  let O : RepairedProgram.HView := (pts x.2.2).image fun z => (z, RepairedProgram.HopColour.off)
  have hO : pts O = pts x.2.2 := by simp [O, pts, Finset.image_image, Function.comp_def]
  obtain ⟨v, σ, hσ, hv, hc⟩ := (RepairedHop.exists_clearest x.1 O (by rw [hO]; exact h)).2
  refine ⟨v, hv, fun z hz hne h0 => ?_⟩
  have := hc z (by rw [hO]; exact hz) hne
  rw [h0, abs_zero] at this
  exact absurd (mul_pos hσ (dist_pos.2 (Ne.symm hne))) (not_lt.2 this)

/-- **A selector exists.** -/
theorem exists_selector : Nonempty Selector := by
  let rep : Obs → Obs := fun x => (Quotient.mk alikeSetoid x).out
  have hrep : ∀ x, Alike (rep x) x := fun x => Quotient.mk_out (s := alikeSetoid) x
  have hrep' : ∀ {x y}, Alike x y → rep x = rep y := fun {x y} h =>
    congrArg Quotient.out (Quotient.sound (s := alikeSetoid) h)
  have hoth : ∀ x, HasOther (rep x) → HasOther x := fun x h => by
    obtain ⟨g, s, -, e⟩ := hrep x
    rw [← e]; exact hasOther_act h
  have hoth' : ∀ x, HasOther x → HasOther (rep x) := fun x h => by
    obtain ⟨g, s, -, e⟩ := hrep x
    rw [← act_symm e]; exact hasOther_act h
  choose! v₀ h1 h2 using exists_off
  refine ⟨⟨fun x => {w | HasOther x ∧ ∃ g s, Sim g s ∧ act g (rep x) = x ∧
      w = dirOf g s (v₀ (rep x))}, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨g, s, hg, e⟩ := hrep x
    exact ⟨_, hx, g, s, hg, e, rfl⟩
  · rintro x _ ⟨hx, g, s, hg, e, rfl⟩
    exact hg.norm_dir (h1 _ (hoth' x hx))
  · rintro x _ ⟨hx, g, s, hg, e, rfl⟩ z hz hne h0
    have hz' : z ∈ pts (act g (rep x)).2.2 := by rw [e]; exact hz
    have hx1 : x.1 = g (rep x).1 := (congrArg Prod.fst e).symm
    rw [pts_act] at hz'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz'
    rw [hx1] at hne h0
    have h3 := hg.wedge_dir (v₀ (rep x)) y (rep x).1
    rw [h0, abs_zero] at h3
    have h4 := h2 _ (hoth' x hx) y hy fun e => hne (by rw [e])
    exact absurd h3 (mul_pos hg.pos (abs_pos.2 h4)).ne
  · rintro g s x hg _ ⟨hx, g', s', hg', e, rfl⟩
    have h3 : rep (act g x) = rep x := (hrep' ⟨g, s, hg, rfl⟩).symm
    refine ⟨hasOther_act hx, g'.trans g, s * s', sim_trans hg' hg, ?_, ?_⟩
    · rw [h3, ← act_act, e]
    · rw [h3, dirOf_trans]
  · rintro x _ ⟨-, g, s, hg, e, rfl⟩ _ ⟨-, g', s', hg', e', rfl⟩
    refine ⟨g.symm.trans g', s' * s⁻¹, sim_trans hg.symm hg', ?_, ?_⟩
    · rw [← act_act, act_symm e, e']
    · rw [← dirOf_trans, dirOf_symm hg]

/-! ## The factor of the length -/

/-- The numbers that determine a view up to similarity: the quotients of its distances, and the
cosines between the directions the selector allows and the directions to the robots seen. -/
def shape (sel : Selector) (x : Obs) : Set ℝ :=
  {q | ∃ a ∈ insert x.1 (pts x.2.2), ∃ b ∈ insert x.1 (pts x.2.2), ∃ c ∈ insert x.1 (pts x.2.2),
      ∃ d ∈ insert x.1 (pts x.2.2), q = dist a b / dist c d} ∪
    {q | ∃ v ∈ sel.dir x, ∃ z ∈ pts x.2.2, q = inner ℝ v (z - x.1) / dist z x.1}

/-- A **generic factor**: a number in `[1/2, 1)` for every view, equal for views that are alike, with a
well-founded rank of the classes of views, such that the factor of a view is *transcendental* over the
shapes of all views of at most its rank and the factors of all views of smaller rank.  This is what
F and G need beyond an injective factor (`mantissa_exists` of #6988). -/
structure Factor (sel : Selector) where
  /-- the number -/
  val : Obs → ℝ
  mem : ∀ x, val x ∈ Set.Ico (1 / 2 : ℝ) 1
  alike : ∀ x y, Alike x y → val x = val y
  /-- the rank of a view -/
  rk : Obs → Ordinal.{0}
  rk_eq : ∀ x y, rk x = rk y ↔ Alike x y
  generic : ∀ x, Transcendental (Algebra.adjoin ℚ
    ((⋃ y ∈ {y | rk y ≤ rk x}, shape sel y) ∪ val '' {y | rk y < rk x})) (val x)

/-- A generic factor is injective on the classes of views. -/
theorem Factor.eq_iff {sel : Selector} (μ : Factor sel) (x y : Obs) :
    μ.val x = μ.val y ↔ Alike x y := by
  refine ⟨fun h => ?_, μ.alike x y⟩
  have key : ∀ x y, μ.val x = μ.val y → ¬ μ.rk y < μ.rk x := fun x y h hl => by
    refine μ.generic x ?_
    have hm : μ.val x ∈ Algebra.adjoin ℚ
        ((⋃ y ∈ {y | μ.rk y ≤ μ.rk x}, shape sel y) ∪ μ.val '' {y | μ.rk y < μ.rk x}) :=
      Algebra.subset_adjoin (.inr ⟨y, hl, h.symm⟩)
    exact isAlgebraic_algebraMap (⟨_, hm⟩ : Algebra.adjoin ℚ _)
  exact (μ.rk_eq x y).1 (le_antisymm (not_lt.1 (key x y h)) (not_lt.1 (key y x h.symm)))

theorem shape_act (sel : Selector) {g : P ≃ᵃ[ℝ] P} {s : ℝ} (hg : Sim g s) (x : Obs) :
    shape sel x ⊆ shape sel (act g x) := by
  have hi : ∀ a ∈ insert x.1 (pts x.2.2), g a ∈ insert (act g x).1 (pts (act g x).2.2) := by
    intro a ha
    rw [pts_act]
    rcases Finset.mem_insert.1 ha with rfl | h
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)
  rintro q (⟨a, ha, b, hb, c, hc, d, hd, rfl⟩ | ⟨v, hv, z, hz, rfl⟩)
  · refine .inl ⟨g a, hi a ha, g b, hi b hb, g c, hi c hc, g d, hi d hd, ?_⟩
    rw [hg.dist, hg.dist, mul_div_mul_left _ _ hg.pos.ne']
  · refine .inr ⟨_, sel.equiv g s x hg v hv, g z, by
      rw [pts_act]; exact Finset.mem_image_of_mem _ hz, ?_⟩
    show _ = inner ℝ (dirOf g s v) (g z - g x.1) / dist (g z) (g x.1)
    rw [hg.inner_dir, hg.dist, mul_div_mul_left _ _ hg.pos.ne']

theorem shape_alike (sel : Selector) {x y : Obs} (h : Alike x y) : shape sel x = shape sel y := by
  obtain ⟨g, s, hg, rfl⟩ := h
  refine (shape_act sel hg x).antisymm ?_
  have := shape_act sel hg.symm (act g x)
  rwa [act_symm rfl] at this

theorem shape_countable (sel : Selector) (x : Obs) : (shape sel x).Countable := by
  refine Set.Countable.union ?_ ?_
  · let S := insert x.1 (pts x.2.2)
    refine ((S ×ˢ S ×ˢ S ×ˢ S).finite_toSet.image
      fun t : P × P × P × P => dist t.1 t.2.1 / dist t.2.2.1 t.2.2.2).countable.mono ?_
    rintro q ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩
    exact ⟨(a, b, c, d), by simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
                            exact ⟨ha, hb, hc, hd⟩, rfl⟩
  · by_cases hn : (sel.dir x).Nonempty
    · obtain ⟨v, hv⟩ := hn
      refine ((pts x.2.2).finite_toSet.image
        fun z : P => inner ℝ v (z - x.1) / dist z x.1).countable.mono ?_
      rintro q ⟨w, hw, z, hz, rfl⟩
      obtain ⟨g, s, hg, e, rfl⟩ := sel.symm x w hw v hv
      have hz' : g z ∈ pts x.2.2 := by
        have : g z ∈ pts (act g x).2.2 := by rw [pts_act]; exact Finset.mem_image_of_mem _ hz
        rwa [e] at this
      have h1 : g x.1 = x.1 := congrArg Prod.fst e
      refine ⟨g z, hz', ?_⟩
      have h2 := hg.inner_dir w z x.1
      have h3 := hg.dist z x.1
      rw [h1] at h2 h3
      show inner ℝ (dirOf g s w) (g z - x.1) / dist (g z) x.1 = _
      rw [h2, h3, mul_div_mul_left _ _ hg.pos.ne']
    · refine Set.countable_empty.mono ?_
      rintro q ⟨v, hv, -⟩
      exact hn ⟨v, hv⟩

open Cardinal in
/-- Fewer than continuum many numbers leave a number in `[1/2, 1)` that is transcendental over
them. -/
theorem exists_transcendental {S : Set ℝ} (hS : #S < 𝔠) :
    ∃ q ∈ Set.Ico (1 / 2 : ℝ) 1, Transcendental (Algebra.adjoin ℚ S) q := by
  by_contra hn
  push Not at hn
  have h1 : #(Set.Ico (1 / 2 : ℝ) 1) ≤ #{q : ℝ // IsAlgebraic (Algebra.adjoin ℚ S) q} :=
    Cardinal.mk_le_mk_of_subset fun q hq => by
      have := hn q hq
      unfold Transcendental at this
      exact not_not.1 this
  rw [Cardinal.mk_Ico_real (by norm_num)] at h1
  have h2 := h1.trans (Algebraic.cardinalMk_le_max (Algebra.adjoin ℚ S) ℝ)
  have h3 : #(Algebra.adjoin ℚ S) < 𝔠 :=
    (Algebra.cardinalMk_adjoin_le ℚ S).trans_lt (max_lt (max_lt
      ((Cardinal.mk_le_aleph0).trans_lt Cardinal.aleph0_lt_continuum) hS)
      Cardinal.aleph0_lt_continuum)
  exact absurd h2 (not_le.2 (max_lt h3 Cardinal.aleph0_lt_continuum))

open Cardinal in
theorem mk_obs_le : #Obs ≤ 𝔠 := by
  have hP : #P = 𝔠 := by
    have e : P ≃ ℝ × ℝ := (EuclideanSpace.equiv (Fin 2) ℝ).toEquiv.trans (finTwoArrowEquiv ℝ)
    rw [Cardinal.mk_congr e, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_real,
      Cardinal.continuum_mul_self]
  have : Infinite P := Cardinal.infinite_iff.2 (by rw [hP]; exact Cardinal.aleph0_le_continuum)
  have hC : #Col ≤ 𝔠 := (Cardinal.lt_aleph0_of_finite Col).le.trans Cardinal.aleph0_le_continuum
  have hPC : #(P × Col) ≤ 𝔠 := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hP]
    exact (mul_le_mul' le_rfl hC).trans Cardinal.continuum_mul_self.le
  have h1 : #(Finset (P × Col)) ≤ 𝔠 := by
    have : Nonempty Col := ⟨.off⟩
    have : Infinite (P × Col) := Prod.infinite_of_left
    rw [Cardinal.mk_finset_of_infinite]
    exact hPC
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_prod, Cardinal.lift_id,
    Cardinal.lift_id, hP]
  exact (mul_le_mul' le_rfl ((mul_le_mul' hC h1).trans Cardinal.continuum_mul_self.le)).trans
    Cardinal.continuum_mul_self.le

open Cardinal in
/-- **A generic factor exists**, for every selector: along a well-order of the classes of views in
which every class has fewer than continuum many predecessors, choose each value transcendental over
what came before. -/
theorem exists_factor (sel : Selector) : Nonempty (Factor sel) := by
  let Q := Quotient alikeSetoid
  have hQ : #Q ≤ 𝔠 := Cardinal.mk_quotient_le.trans mk_obs_le
  obtain ⟨r, wo, hr⟩ := Cardinal.exists_ord_eq Q
  have small : ∀ q : Q, #{p | r p q} < 𝔠 := fun q => by
    refine lt_of_lt_of_le ?_ hQ
    exact Cardinal.card_typein_lt (r := r) q hr
  let shp : Q → Set ℝ := fun q => shape sel q.out
  have hshp : ∀ x : Obs, shp (Quotient.mk alikeSetoid x) = shape sel x := fun x =>
    shape_alike sel (Quotient.mk_out (s := alikeSetoid) x)
  have bound : ∀ (q : Q) (f : ∀ p, r p q → ℝ),
      #(((⋃ p ∈ {p | r p q ∨ p = q}, shp p) ∪ {y | ∃ p, ∃ h : r p q, y = f p h} : Set ℝ)) < 𝔠 := by
    intro q f
    have h1 : #({p | r p q ∨ p = q} : Set Q) < 𝔠 := by
      have : ({p | r p q ∨ p = q} : Set Q) = {p | r p q} ∪ {q} := by ext; simp [or_comm]
      rw [this]
      refine (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt
        Cardinal.aleph0_le_continuum (small q) ?_)
      rw [Cardinal.mk_singleton]
      exact Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum
    have h2 : #(⋃ p ∈ {p | r p q ∨ p = q}, shp p : Set ℝ) < 𝔠 := by
      refine (Cardinal.mk_biUnion_le _ _).trans_lt (Cardinal.mul_lt_of_lt
        Cardinal.aleph0_le_continuum h1 ?_)
      refine lt_of_le_of_lt (ciSup_le' fun p => ?_) Cardinal.aleph0_lt_continuum
      exact Cardinal.le_aleph0_iff_set_countable.2 (shape_countable sel _)
    have h3 : #({y | ∃ p, ∃ h : r p q, y = f p h} : Set ℝ) < 𝔠 := by
      have : ({y | ∃ p, ∃ h : r p q, y = f p h} : Set ℝ) =
          Set.range fun p : {p | r p q} => f p.1 p.2 := by
        ext y
        constructor
        · rintro ⟨p, h, rfl⟩; exact ⟨⟨p, h⟩, rfl⟩
        · rintro ⟨⟨p, h⟩, rfl⟩; exact ⟨p, h, rfl⟩
      rw [this]
      exact Cardinal.mk_range_le.trans_lt (small q)
    exact (Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum h2 h3)
  have ex := fun (q : Q) (f : ∀ p, r p q → ℝ) => exists_transcendental (bound q f)
  let F : ∀ q : Q, (∀ p, r p q → ℝ) → ℝ := fun q f => (ex q f).choose
  have hF := fun (q : Q) (f : ∀ p, r p q → ℝ) => (ex q f).choose_spec
  have wf : WellFounded r := wo.wf
  let val : Q → ℝ := wf.fix F
  have hval : ∀ q, val q = F q fun p _ => val p := fun q => wf.fix_eq F q
  refine ⟨{ val := fun x => val (Quotient.mk alikeSetoid x)
            mem := fun x => by rw [hval]; exact (hF _ _).1
            alike := fun x y h => congrArg val (Quotient.sound (s := alikeSetoid) h)
            rk := fun x => Ordinal.typein r (Quotient.mk alikeSetoid x)
            rk_eq := fun x y => by
              rw [Ordinal.typein_inj]; exact Quotient.eq (r := alikeSetoid)
            generic := fun x => ?_ }⟩
  have h := (hF (Quotient.mk alikeSetoid x) fun p _ => val p).2
  rw [show (ex (Quotient.mk alikeSetoid x) fun p _ => val p).choose = val (Quotient.mk alikeSetoid x)
    from (hval _).symm] at h
  have e : ((⋃ y ∈ {y : Obs | Ordinal.typein r (Quotient.mk alikeSetoid y) ≤
        Ordinal.typein r (Quotient.mk alikeSetoid x)}, shape sel y) ∪
      (fun x : Obs => val (Quotient.mk alikeSetoid x)) '' {y | Ordinal.typein r
        (Quotient.mk alikeSetoid y) < Ordinal.typein r (Quotient.mk alikeSetoid x)}) =
      ((⋃ p ∈ {p | r p (Quotient.mk alikeSetoid x) ∨ p = Quotient.mk alikeSetoid x}, shp p) ∪
        {y | ∃ p, ∃ _ : r p (Quotient.mk alikeSetoid x), y = val p}) := by
    ext q
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_image, exists_prop]
    refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rintro ⟨y, h1, h2⟩
      refine ⟨Quotient.mk alikeSetoid y, ?_, by rw [hshp]; exact h2⟩
      rcases h1.lt_or_eq with h3 | h3
      · exact .inl ((Ordinal.typein_lt_typein r).1 h3)
      · exact .inr ((Ordinal.typein_inj r).1 h3)
    · rintro ⟨p, h1, h2⟩
      refine ⟨p.out, ?_, h2⟩
      rw [Quotient.out_eq]
      rcases h1 with h3 | rfl
      · exact ((Ordinal.typein_lt_typein r).2 h3).le
      · exact le_rfl
    · rintro ⟨y, h1, rfl⟩
      exact ⟨_, (Ordinal.typein_lt_typein r).1 h1, rfl⟩
    · rintro ⟨p, h1, rfl⟩
      refine ⟨p.out, ?_, by rw [Quotient.out_eq]⟩
      rw [Quotient.out_eq]
      exact (Ordinal.typein_lt_typein r).2 h1
  rw [e]
  exact h

/-! ## The direction of a hidden hop -/

/-- What the hidden hop uses: the own point and the points of the other robots seen, **without any
colour or bit**. -/
abbrev HObs : Type := P × Finset P

/-- The view of the hidden hop in the coordinates given by `g`. -/
def hact (g : P ≃ᵃ[ℝ] P) (x : HObs) : HObs := (g x.1, x.2.image g)

/-- The view has a **rotational symmetry** (other than the identity): a symmetry that fixes no
direction. -/
def Rotational (x : HObs) : Prop :=
  ∃ g s, Sim g s ∧ hact g x = x ∧ ∀ v, g.linear v = v → v = 0

/-- The view has a **mirror with normal `v`**. -/
def MirrorNormal (x : HObs) (v : P) : Prop :=
  ∃ g s, Sim g s ∧ hact g x = x ∧ g.linear v = -v ∧ ∃ w, w ≠ 0 ∧ g.linear w = w

/-- The view of robot `i` in the configuration `s`. -/
def hview {k : ℕ} (s : Config k) (i : Fin k) : HObs :=
  (s i, (Finset.univ.filter fun j => j ≠ i ∧ SeesOpaque s i j).image s)

/-- `x` and `y` are the views of one robot in two configurations that differ by at most `η` times the
least distance from this robot to another one.  The two views need not show the same robots. -/
def Twin (η : ℝ) (x y : HObs) : Prop :=
  0 ≤ η ∧ ∃ (k : ℕ) (s s' : Config k) (i : Fin k),
    Function.Injective s ∧ Function.Injective s' ∧
    (∀ j l, l ≠ i → dist (s j) (s' j) ≤ η * dist (s i) (s l)) ∧ x = hview s i ∧ y = hview s' i

/-- A **stable rule** for the direction of a hidden hop: lines (unit vectors up to sign), and a margin
in `[0, 1]` that is positive unless the view is on a line or rotational.
* `sep` (it separates views): two lines are allowed only where a symmetry of the view exchanges them.
* `clear`: the line keeps an angle of sine at least the margin to all robots seen; the exception is a
  robot that is seen exactly along the normal of a mirror of the view.
* `stable`: **the margin bound, with constant 1, chosen before the views and before the number of
  robots.**  If two views differ by `η`, then the smaller margin times the sine of the angle between
  the two lines is at most `η`.
Such a rule exists: `stableDirStmt`. -/
structure StableRule where
  /-- the directions allowed -/
  line : HObs → Set P
  /-- the margin -/
  margin : HObs → ℝ
  unit : ∀ x, ∀ v ∈ line x, ‖v‖ = 1
  neg : ∀ x, ∀ v ∈ line x, -v ∈ line x
  margin_mem : ∀ x, margin x ∈ Set.Icc (0 : ℝ) 1
  pos : ∀ x, (∃ a ∈ x.2, ∃ b ∈ x.2, cr x.1 a b ≠ 0) → ¬ Rotational x →
    0 < margin x ∧ (line x).Nonempty
  equiv : ∀ g s x, Sim g s → margin (hact g x) = margin x ∧
    ∀ v ∈ line x, dirOf g s v ∈ line (hact g x)
  sep : ∀ x, ∀ v ∈ line x, ∀ w ∈ line x, w = v ∨ w = -v ∨
    ∃ g s, Sim g s ∧ hact g x = x ∧ dirOf g s v = w
  clear : ∀ x, ∀ v ∈ line x, ∀ a ∈ x.2, margin x * dist a x.1 ≤ |wedge v (a - x.1)| ∨
    (wedge v (a - x.1) = 0 ∧ MirrorNormal x v)
  stable : ∀ η x y, Twin η x y → ∀ v ∈ line x, ∀ w ∈ line y,
    min (margin x) (margin y) * |wedge v w| ≤ η

/-- **A, StableDir**: a stable rule exists.  Proved below, `stableDirStmt`. -/
def StableDirStmt : Prop := Nonempty StableRule

/-! ### A stable rule exists: products of power sums -/

open Complex in
/-- The plane as the complex numbers. -/
def cx : P ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

theorem cx_re (v : P) : (cx v).re = v 0 := by
  simp [cx, Complex.orthonormalBasisOneI_repr_symm_apply]

theorem cx_im (v : P) : (cx v).im = v 1 := by
  simp [cx, Complex.orthonormalBasisOneI_repr_symm_apply]

/-- The wedge product of complex numbers. -/
def wc (z w : ℂ) : ℝ := (starRingEnd ℂ z * w).im

theorem wedge_cx (u v : P) : wedge u v = wc (cx u) (cx v) := by
  simp only [wc, wedge, Complex.mul_im, Complex.conj_re, Complex.conj_im, cx_re, cx_im]; ring

theorem wc_real (r : ℝ) (z w : ℂ) : wc (r * z) w = r * wc z w := by
  simp only [wc, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im]; ring

theorem wc_real' (r : ℝ) (z w : ℂ) : wc z (r * w) = r * wc z w := by
  simp only [wc, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im]; ring

theorem wc_swap (z w : ℂ) : wc w z = -wc z w := by
  simp only [wc, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

theorem wc_self (z : ℂ) : wc z z = 0 := by
  simp only [wc, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

theorem wc_sub (z z' w : ℂ) : wc (z - z') w = wc z w - wc z' w := by
  simp only [wc, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

theorem abs_wc_le (z w : ℂ) : |wc z w| ≤ ‖z‖ * ‖w‖ := by
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, RCLike.norm_conj]

/-- Parallel numbers are real multiples. -/
theorem wc_zero {z w : ℂ} (hz : z ≠ 0) (h : wc z w = 0) : ∃ r : ℝ, w = r * z := by
  refine ⟨(starRingEnd ℂ z * w).re / Complex.normSq z, ?_⟩
  have h1 : (((starRingEnd ℂ z * w).re : ℝ) : ℂ) = starRingEnd ℂ z * w :=
    Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans h.symm)
  have h2 : ((Complex.normSq z : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Complex.normSq_pos.2 hz).ne'
  rw [Complex.ofReal_div, h1, div_mul_eq_mul_div, eq_div_iff h2, ← Complex.mul_conj z]
  ring

/-- Two numbers parallel to a third are parallel. -/
theorem wc_trans {z a b : ℂ} (hz : z ≠ 0) (ha : wc a z = 0) (hb : wc z b = 0) : wc a b = 0 := by
  obtain ⟨r, rfl⟩ := wc_zero hz hb
  rw [wc_real', ha, mul_zero]

/-- The power sum `∑ z ^ p * conj z ^ q` over the robots seen. -/
def mom (x : HObs) (m : ℕ × ℕ) : ℂ :=
  ∑ a ∈ x.2, cx (a - x.1) ^ m.1 * starRingEnd ℂ (cx (a - x.1)) ^ m.2

/-- A product of power sums. -/
def wd (x : HObs) (e : List (ℕ × ℕ)) : ℂ := (e.map (mom x)).prod

/-- The weight of a product: by a turn of angle `θ` the product turns by `wt e * θ`. -/
def wt (e : List (ℕ × ℕ)) : ℤ := (e.map fun m => (m.1 : ℤ) - m.2).sum

/-- The product of the conjugate power sums. -/
def swp (e : List (ℕ × ℕ)) : List (ℕ × ℕ) := e.map Prod.swap

theorem wd_append (x : HObs) (e f : List (ℕ × ℕ)) : wd x (e ++ f) = wd x e * wd x f := by
  simp [wd]

theorem wt_append (e f : List (ℕ × ℕ)) : wt (e ++ f) = wt e + wt f := by simp [wt]

theorem wd_cons (x : HObs) (m : ℕ × ℕ) (e : List (ℕ × ℕ)) : wd x (m :: e) = mom x m * wd x e := by
  simp [wd]

theorem wt_cons (m : ℕ × ℕ) (e : List (ℕ × ℕ)) : wt (m :: e) = ((m.1 : ℤ) - m.2) + wt e := by
  simp [wt]

theorem mom_swap (x : HObs) (m : ℕ × ℕ) : mom x m.swap = starRingEnd ℂ (mom x m) := by
  simp only [mom, map_sum, map_mul, map_pow, Complex.conj_conj, Prod.fst_swap, Prod.snd_swap]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem wd_swp (x : HObs) (e : List (ℕ × ℕ)) : wd x (swp e) = starRingEnd ℂ (wd x e) := by
  induction e with
  | nil => simp [wd, swp]
  | cons m e ih =>
    rw [show swp (m :: e) = m.swap :: swp e from rfl, wd_cons, wd_cons, ih, mom_swap, map_mul]

theorem wt_swp (e : List (ℕ × ℕ)) : wt (swp e) = -wt e := by
  induction e with
  | nil => simp [wt, swp]
  | cons m e ih =>
    rw [show swp (m :: e) = m.swap :: swp e from rfl, wt_cons, wt_cons, ih]
    simp only [Prod.fst_swap, Prod.snd_swap]; ring

/-! ### The power sums under a similarity -/

/-- A similarity is, up to translation, a multiplication, perhaps after a conjugation. -/
theorem sim_cx {g : P ≃ᵃ[ℝ] P} {s : ℝ} (h : Sim g s) : ∃ (c : ℂ) (τ : ℂ →+* ℂ), c ≠ 0 ∧
    (τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ) ∧ ∀ v, cx (g.linear v) = c * τ (cx v) := by
  have hs : (s : ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  let f : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toLinearEquiv := cx.symm.toLinearEquiv.trans (g.linear.trans (cx.toLinearEquiv.trans
        (LinearEquiv.smulOfNeZero ℝ ℂ s⁻¹ (inv_ne_zero h.pos.ne'))))
      norm_map' := fun z => by
        show ‖s⁻¹ • cx (g.linear (cx.symm z))‖ = ‖z‖
        rw [norm_smul, LinearIsometryEquiv.norm_map, h.norm_lin, LinearIsometryEquiv.norm_map,
          Real.norm_of_nonneg (inv_nonneg.2 h.pos.le), inv_mul_cancel_left₀ h.pos.ne'] }
  have hf : ∀ v, cx (g.linear v) = s * f (cx v) := fun v => by
    show _ = (s : ℂ) * (s⁻¹ • cx (g.linear (cx.symm (cx v))))
    rw [LinearIsometryEquiv.symm_apply_apply, Complex.real_smul, Complex.ofReal_inv,
      mul_inv_cancel_left₀ hs]
  obtain ⟨a, ha | ha⟩ := linear_isometry_complex f
  · refine ⟨s * a, RingHom.id ℂ, mul_ne_zero hs (Circle.coe_ne_zero a), .inl rfl, fun v => ?_⟩
    rw [hf, ha, rotation_apply, mul_assoc]; rfl
  · refine ⟨s * a, starRingEnd ℂ, mul_ne_zero hs (Circle.coe_ne_zero a), .inr rfl, fun v => ?_⟩
    rw [hf, ha, LinearIsometryEquiv.trans_apply, rotation_apply, mul_assoc]; rfl

theorem tau_conj {τ : ℂ →+* ℂ} (h : τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ) (z : ℂ) :
    τ (starRingEnd ℂ z) = starRingEnd ℂ (τ z) := by rcases h with rfl | rfl <;> simp

theorem tau_real {τ : ℂ →+* ℂ} (h : τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ) (r : ℝ) :
    τ r = r := by rcases h with rfl | rfl <;> simp

theorem wc_act {τ : ℂ →+* ℂ} (h : τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ) (c z w : ℂ) :
    |wc (c * τ z) (c * τ w)| = Complex.normSq c * |wc z w| := by
  have e : ∀ a b : ℂ, wc (c * a) (c * b) = Complex.normSq c * wc a b := fun a b => by
    simp only [wc, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.mul_re,
      Complex.normSq_apply]; ring
  rw [e, abs_mul, abs_of_nonneg (Complex.normSq_nonneg c)]
  rcases h with rfl | rfl
  · rfl
  · congr 1
    rw [← abs_neg]; congr 1
    simp only [wc, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

section Act

variable {g : P ≃ᵃ[ℝ] P} {c : ℂ} {τ : ℂ →+* ℂ}

theorem mom_act (hc : c ≠ 0) (hτ : τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ)
    (hg : ∀ v, cx (g.linear v) = c * τ (cx v)) (x : HObs) (m : ℕ × ℕ) :
    ∃ r : ℝ, 0 < r ∧ mom (hact g x) m = r * c ^ ((m.1 : ℤ) - m.2) * τ (mom x m) := by
  refine ⟨Complex.normSq c ^ m.2, pow_pos (Complex.normSq_pos.2 hc) _, ?_⟩
  have e : ((Complex.normSq c ^ m.2 : ℝ) : ℂ) * c ^ ((m.1 : ℤ) - m.2) =
      c ^ m.1 * starRingEnd ℂ c ^ m.2 := by
    rw [zpow_sub₀ hc, zpow_natCast, zpow_natCast, Complex.ofReal_pow, ← Complex.mul_conj c, mul_pow]
    field_simp
  rw [e]
  simp only [mom, hact]
  rw [Finset.sum_image fun a _ b _ h => g.injective h, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← lin_sub, hg, map_mul τ, map_pow, map_pow, tau_conj hτ, map_mul (starRingEnd ℂ), mul_pow,
    mul_pow]
  ring

theorem wd_act (hc : c ≠ 0) (hτ : τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ)
    (hg : ∀ v, cx (g.linear v) = c * τ (cx v)) (x : HObs) (e : List (ℕ × ℕ)) :
    ∃ r : ℝ, 0 < r ∧ wd (hact g x) e = r * c ^ wt e * τ (wd x e) := by
  induction e with
  | nil => exact ⟨1, one_pos, by simp [wd, wt]⟩
  | cons m e ih =>
    obtain ⟨r, hr, h1⟩ := ih
    obtain ⟨q, hq, h2⟩ := mom_act hc hτ hg x m
    refine ⟨q * r, mul_pos hq hr, ?_⟩
    rw [wd_cons, wd_cons, h1, h2, wt_cons, zpow_add₀ hc, map_mul, Complex.ofReal_mul]
    ring

end Act

theorem hact_symm (g : P ≃ᵃ[ℝ] P) (x : HObs) : hact g.symm (hact g x) = x := by
  simp [hact, Finset.image_image, Function.comp_def]

theorem hact_symm' (g : P ≃ᵃ[ℝ] P) (x : HObs) : hact g (hact g.symm x) = x := by
  simp [hact, Finset.image_image, Function.comp_def]

/-! ### The direction -/

/-- The sign of a number. -/
def sg (r : ℝ) : ℝ := if 0 < r then 1 else -1

/-- An index: a product of weight 1, a product of weight 0, and the tangent of an angle. -/
abbrev Idx : Type := List (ℕ × ℕ) × List (ℕ × ℕ) × ℕ

/-- The direction with a given index: the product of weight 1, turned by the angle, to the side given by
the sign of the imaginary part of the product of weight 0. -/
def vec (x : HObs) (i : Idx) : ℂ :=
  wd x i.1 * (1 + ((i.2.2 * sg (wd x i.2.1).im : ℝ) : ℂ) * Complex.I)

/-- The index can be used for the view. -/
def Ok (x : HObs) (i : Idx) : Prop :=
  wt i.1 = 1 ∧ wt i.2.1 = 0 ∧ wd x i.1 ≠ 0 ∧ (wd x i.2.1).im ≠ 0 ∧
    ∀ a ∈ x.2, a ≠ x.1 → wc (vec x i) (cx (a - x.1)) ≠ 0

/-- The least index that can be used; `⊤` if there is none (then the view has a mirror). -/
def idx (x : HObs) : ℕ∞ :=
  if h : ∃ n, ∃ i, Encodable.encode i = n ∧ Ok x i then ((Nat.find h : ℕ) : ℕ∞) else ⊤

/-- `z` gives the line of the hidden hop: the direction with the least index, or, without index, the
normal of the mirror. -/
def Dir (x : HObs) (z : ℂ) : Prop :=
  (∃ i, Ok x i ∧ idx x = (Encodable.encode i : ℕ) ∧ z = vec x i) ∨
    (idx x = ⊤ ∧ ∃ e, wt e = 1 ∧ wd x e ≠ 0 ∧ z = Complex.I * wd x e)

/-- The directions of the hidden hop. -/
def lineSet (x : HObs) : Set P := {v | ‖v‖ = 1 ∧ ∃ z, Dir x z ∧ wc (cx v) z = 0}

theorem idx_le {x : HObs} {i : Idx} (h : Ok x i) : idx x ≤ (Encodable.encode i : ℕ) := by
  have hex : ∃ n, ∃ i, Encodable.encode i = n ∧ Ok x i := ⟨_, i, rfl, h⟩
  rw [idx, dite_eq_left hex]
  exact_mod_cast Nat.find_min' hex ⟨i, rfl, h⟩

theorem idx_cases (x : HObs) : (∃ i, Ok x i ∧ idx x = (Encodable.encode i : ℕ)) ∨
    (idx x = ⊤ ∧ ∀ i, ¬ Ok x i) := by
  by_cases hex : ∃ n, ∃ i, Encodable.encode i = n ∧ Ok x i
  · obtain ⟨i, h1, h2⟩ := Nat.find_spec hex
    exact .inl ⟨i, h2, by rw [idx, dite_eq_left hex, h1]⟩
  · exact .inr ⟨by rw [idx, dite_eq_right hex], fun i h => hex ⟨_, i, rfl, h⟩⟩

theorem not_ok {x : HObs} (h : idx x = ⊤) (i : Idx) : ¬ Ok x i := fun h' => by
  have := idx_le h'
  rw [h, top_le_iff] at this
  exact ENat.natCast_ne_top _ this

/-- A product of weight 1 and a product of weight 0 that is not real give an index. -/
theorem exists_ok {x : HObs} {e f : List (ℕ × ℕ)} (h1 : wt e = 1) (h2 : wd x e ≠ 0) (h3 : wt f = 0)
    (h4 : (wd x f).im ≠ 0) : ∃ i, Ok x i := by
  have fin : ∀ a ∈ x.2, a ≠ x.1 →
      {t : ℕ | wc (vec x (e, f, t)) (cx (a - x.1)) = 0}.Finite := by
    intro a _ hne
    refine Set.Subsingleton.finite fun t ht t' ht' => ?_
    have ha : cx (a - x.1) ≠ 0 := by
      rw [Ne, LinearIsometryEquiv.map_eq_zero_iff]; exact sub_ne_zero.2 hne
    set Q := starRingEnd ℂ (wd x e) * cx (a - x.1) with hQ
    have hQ0 : Q ≠ 0 := mul_ne_zero ((map_ne_zero _).2 h2) ha
    have key : ∀ t : ℕ, wc (vec x (e, f, t)) (cx (a - x.1)) = Q.im - t * sg (wd x f).im * Q.re := by
      intro t
      simp only [wc, vec, hQ, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.mul_re,
        Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have e1 : Q.im - t * sg (wd x f).im * Q.re = 0 := (key t).symm.trans ht
    have e2 : Q.im - t' * sg (wd x f).im * Q.re = 0 := (key t').symm.trans ht'
    have hs : sg (wd x f).im ≠ 0 := by unfold sg; split_ifs <;> norm_num
    by_contra hn
    have hn' : (t : ℝ) - t' ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hn)
    have h5 : ((t : ℝ) - t') * (sg (wd x f).im * Q.re) = 0 := by linarith
    have h6 : Q.re = 0 := by
      rcases mul_eq_zero.1 h5 with h | h
      · exact absurd h hn'
      · exact (mul_eq_zero.1 h).resolve_left hs
    rw [h6] at e1
    exact hQ0 (Complex.ext h6 (by simpa using e1))
  have hfin : (⋃ a ∈ x.2, {t : ℕ | a ≠ x.1 ∧ wc (vec x (e, f, t)) (cx (a - x.1)) = 0}).Finite := by
    refine Set.Finite.biUnion x.2.finite_toSet fun a ha => ?_
    by_cases hne : a = x.1
    · refine Set.finite_empty.subset ?_
      rintro t ⟨h, -⟩; exact h hne
    · exact (fin a ha hne).subset fun t h => h.2
  obtain ⟨t, ht⟩ := hfin.exists_notMem
  refine ⟨(e, f, t), h1, h3, h2, h4, fun a ha hne h0 => ht ?_⟩
  exact Set.mem_iUnion₂.2 ⟨a, ha, hne, h0⟩

/-- Without an index all products of weight 0 are real. -/
theorem real_of_top {x : HObs} (h : idx x = ⊤) {e f : List (ℕ × ℕ)} (h1 : wt e = 1) (h2 : wd x e ≠ 0)
    (h3 : wt f = 0) : (wd x f).im = 0 := by
  by_contra h4
  obtain ⟨i, hi⟩ := exists_ok h1 h2 h3 h4
  exact not_ok h i hi

theorem Dir.ne {x : HObs} {z : ℂ} (h : Dir x z) : z ≠ 0 := by
  rcases h with ⟨i, hi, -, rfl⟩ | ⟨-, e, -, he, rfl⟩
  · refine mul_ne_zero hi.2.2.1 fun h0 => ?_
    have := congrArg Complex.re h0
    simp at this
  · exact mul_ne_zero Complex.I_ne_zero he

/-- All choices give the same line. -/
theorem Dir.par {x : HObs} {z w : ℂ} (h : Dir x z) (h' : Dir x w) : wc z w = 0 := by
  rcases h with ⟨i, hi, ei, rfl⟩ | ⟨h0, e, h1, h2, rfl⟩
  · rcases h' with ⟨j, hj, ej, rfl⟩ | ⟨h0, -⟩
    · rw [ei] at ej
      obtain rfl : i = j := Encodable.encode_injective (by exact_mod_cast ej)
      exact wc_self _
    · rw [ei] at h0; exact absurd h0 (ENat.natCast_ne_top _)
  · rcases h' with ⟨j, hj, ej, rfl⟩ | ⟨-, f, h3, h4, rfl⟩
    · exact absurd hj (not_ok h0 j)
    · have := real_of_top h0 (f := swp e ++ f) h1 h2 (by rw [wt_append, wt_swp, h1, h3]; rfl)
      rw [wd_append, wd_swp] at this
      simp only [wc, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.I_re,
        Complex.I_im] at this ⊢
      linarith

theorem line_wc {x : HObs} {v : P} (hv : v ∈ lineSet x) {z : ℂ} (h : Dir x z) :
    wc (cx v) z = 0 := by
  obtain ⟨-, w, hw, h0⟩ := hv
  exact wc_trans hw.ne h0 (hw.par h)

section Act

variable {g : P ≃ᵃ[ℝ] P} {c : ℂ} {τ : ℂ →+* ℂ}

theorem vec_act (hc : c ≠ 0) (hτ : τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ)
    (hg : ∀ v, cx (g.linear v) = c * τ (cx v)) {x : HObs} {i : Idx} (h1 : wt i.1 = 1)
    (h2 : wt i.2.1 = 0) (h3 : (wd x i.2.1).im ≠ 0) :
    (wd (hact g x) i.2.1).im ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧ vec (hact g x) i = r * (c * τ (vec x i)) := by
  obtain ⟨r, hr, e1⟩ := wd_act hc hτ hg x i.1
  obtain ⟨q, hq, e2⟩ := wd_act hc hτ hg x i.2.1
  rw [h1, zpow_one] at e1
  rw [h2, zpow_zero, mul_one] at e2
  have hI : (wd (hact g x) i.2.1).im = q * (τ (wd x i.2.1)).im := by
    rw [e2, Complex.im_ofReal_mul]
  refine ⟨?_, r, hr, ?_⟩
  · rw [hI]
    rcases hτ with rfl | rfl
    · exact mul_ne_zero hq.ne' h3
    · exact mul_ne_zero hq.ne' (by simpa using h3)
  · unfold vec
    rw [hI, e1, map_mul, map_add, map_one, map_mul, tau_real hτ]
    rcases hτ with rfl | rfl
    · have : sg (q * (wd x i.2.1).im) = sg (wd x i.2.1).im := by
        unfold sg; simp only [mul_pos_iff_of_pos_left hq]
      simp only [RingHom.id_apply, this]; ring
    · have : sg (q * (starRingEnd ℂ (wd x i.2.1)).im) = -sg (wd x i.2.1).im := by
        unfold sg
        rw [Complex.conj_im]
        simp only [mul_pos_iff_of_pos_left hq]
        rcases lt_or_gt_of_ne h3 with h | h
        · rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]; norm_num
        · rw [ite_eq_right (by linarith), ite_eq_left h]
      rw [this, Complex.conj_I]; push_cast; ring

theorem ok_act (hc : c ≠ 0) (hτ : τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ)
    (hg : ∀ v, cx (g.linear v) = c * τ (cx v)) {x : HObs} {i : Idx} (h : Ok x i) :
    Ok (hact g x) i := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h6, r, hr, h7⟩ := vec_act hc hτ hg h1 h2 h4
  refine ⟨h1, h2, ?_, h6, ?_⟩
  · obtain ⟨q, hq, e⟩ := wd_act hc hτ hg x i.1
    rw [e]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hq.ne') (zpow_ne_zero _ hc))
      ((map_ne_zero τ).2 h3)
  · intro b hb hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    show wc _ (cx (g a - g x.1)) ≠ 0
    rw [h7, ← lin_sub, hg, wc_real]
    refine mul_ne_zero hr.ne' (abs_pos.1 ?_)
    rw [wc_act hτ]
    exact mul_pos (Complex.normSq_pos.2 hc) (abs_pos.2 (h5 a ha fun e => hne (by rw [e]; rfl)))

end Act

theorem idx_act {g : P ≃ᵃ[ℝ] P} {s : ℝ} (h : Sim g s) (x : HObs) : idx (hact g x) = idx x := by
  have key : ∀ {g : P ≃ᵃ[ℝ] P} {s : ℝ}, Sim g s → ∀ x, idx (hact g x) ≤ idx x := by
    intro g s h x
    obtain ⟨c, τ, hc, hτ, hg⟩ := sim_cx h
    rcases idx_cases x with ⟨i, hi, e⟩ | ⟨e, -⟩
    · rw [e]; exact idx_le (ok_act hc hτ hg hi)
    · rw [e]; exact le_top
  refine le_antisymm (key h x) ?_
  have := key h.symm (hact g x)
  rwa [hact_symm] at this

/-- **The directions are the same in all coordinates.** -/
theorem line_act {g : P ≃ᵃ[ℝ] P} {s : ℝ} (h : Sim g s) {x : HObs} {v : P} (hv : v ∈ lineSet x) :
    dirOf g s v ∈ lineSet (hact g x) := by
  obtain ⟨c, τ, hc, hτ, hg⟩ := sim_cx h
  obtain ⟨h1, z, hz, h0⟩ := hv
  refine ⟨h.norm_dir h1, ?_⟩
  have hd : cx (dirOf g s v) = ((s⁻¹ : ℝ) : ℂ) * (c * τ (cx v)) := by
    rw [dirOf, map_smul, hg, Complex.real_smul]
  have fin : ∀ r : ℝ, wc (cx (dirOf g s v)) (r * (c * τ z)) = 0 := fun r => by
    have e : wc (c * τ (cx v)) (c * τ z) = 0 :=
      abs_eq_zero.1 (by rw [wc_act hτ, h0, abs_zero, mul_zero])
    rw [hd, wc_real, wc_real', e, mul_zero, mul_zero]
  rcases hz with ⟨i, hi, ei, rfl⟩ | ⟨e0, e, e1, e2, rfl⟩
  · obtain ⟨-, r, hr, e3⟩ := vec_act hc hτ hg hi.1 hi.2.1 hi.2.2.2.1
    exact ⟨_, .inl ⟨i, ok_act hc hτ hg hi, (idx_act h x).trans ei, rfl⟩, by rw [e3]; exact fin r⟩
  · obtain ⟨r, hr, e3⟩ := wd_act hc hτ hg x e
    rw [e1, zpow_one] at e3
    refine ⟨_, .inr ⟨(idx_act h x).trans e0, e, e1, ?_, rfl⟩, ?_⟩
    · rw [e3]
      exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hr.ne') hc) ((map_ne_zero τ).2 e2)
    · rcases hτ with rfl | rfl
      · have := fin r
        rwa [show (r : ℂ) * (c * (RingHom.id ℂ) (Complex.I * wd x e)) =
          Complex.I * wd (hact g x) e by rw [e3]; simp only [RingHom.id_apply]; ring] at this
      · have := fin (-r)
        rwa [show ((-r : ℝ) : ℂ) * (c * (starRingEnd ℂ) (Complex.I * wd x e)) =
          Complex.I * wd (hact g x) e by
            rw [e3, map_mul, Complex.conj_I]; push_cast; ring] at this

/-! ### Symmetries from power sums -/

/-- **A finite set of numbers is determined by its power sums.** -/
theorem eq_of_powerSums {A B : Finset ℂ} (h : ∀ p : ℕ, ∑ a ∈ A, a ^ p = ∑ b ∈ B, b ^ p) : A = B := by
  have key : ∀ {A B : Finset ℂ}, (∀ p : ℕ, ∑ a ∈ A, a ^ p = ∑ b ∈ B, b ^ p) → A ⊆ B := by
    intro A B h a ha
    by_contra hb
    have hf : ∀ f : Polynomial ℂ, ∑ a ∈ A, f.eval a = ∑ b ∈ B, f.eval b := fun f => by
      simp only [Polynomial.eval_eq_sum_range]
      rw [Finset.sum_comm, Finset.sum_comm (s := B)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, h]
    let f : Polynomial ℂ := ∏ d ∈ (A ∪ B).erase a, (Polynomial.X - Polynomial.C d)
    have f0 : ∀ d ∈ A ∪ B, d ≠ a → f.eval d = 0 := fun d hd hne => by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, hd⟩) (by simp)
    have fa : f.eval a ≠ 0 := by
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.2 fun d hd => ?_
      simpa using sub_ne_zero.2 (Finset.mem_erase.1 hd).1.symm
    have := hf f
    rw [Finset.sum_eq_single_of_mem a ha fun d hd hne => f0 d (Finset.mem_union_left _ hd) hne,
      Finset.sum_eq_zero fun d hd => f0 d (Finset.mem_union_right _ hd)
        fun e => hb (e ▸ hd)] at this
    exact fa this
  exact (key h).antisymm (key fun p => (h p).symm)

/-- A linear isometry that keeps the power sums is a symmetry of the view. -/
theorem symmetry_of {x : HObs} (R : ℂ ≃ₗᵢ[ℝ] ℂ)
    (h : ∀ p : ℕ, ∑ a ∈ x.2, R (cx (a - x.1)) ^ p = ∑ a ∈ x.2, cx (a - x.1) ^ p) :
    ∃ g, Sim g 1 ∧ hact g x = x ∧ ∀ v, cx (g.linear v) = R (cx v) := by
  let L : P ≃ₗᵢ[ℝ] P := (cx.trans R).trans cx.symm
  let g : P ≃ᵃ[ℝ] P := (AffineEquiv.vaddConst ℝ x.1).symm.trans
    (L.toLinearEquiv.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ x.1))
  have hg : ∀ y, g y = L (y - x.1) + x.1 := fun y => rfl
  have hinj : Function.Injective fun a : P => cx (a - x.1) := fun a b e =>
    sub_left_injective (cx.injective e)
  have hlin : ∀ v, g.linear v = L v := fun v => by
    have := lin_sub g (v + x.1) x.1
    rw [add_sub_cancel_right, hg, hg, add_sub_cancel_right, sub_self, map_zero, zero_add,
      add_sub_cancel_right] at this
    exact this
  refine ⟨g, ⟨one_pos, fun a b => ?_⟩, ?_, fun v => ?_⟩
  · rw [hg, hg, dist_add_right, L.dist_map, dist_sub_right, one_mul]
  · have e : (x.2.image fun a => cx (a - x.1)).image R = x.2.image fun a => cx (a - x.1) := by
      refine eq_of_powerSums fun p => ?_
      rw [Finset.sum_image fun a _ b _ h => R.injective h, Finset.sum_image fun a _ b _ h => hinj h,
        Finset.sum_image fun a _ b _ h => hinj h]
      exact h p
    refine Prod.ext ?_ ?_
    · show g x.1 = x.1
      rw [hg, sub_self, map_zero, zero_add]
    · show x.2.image g = x.2
      refine Finset.image_injective hinj ?_
      rw [← e, Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun a _ => ?_
      show cx (g a - x.1) = R (cx (a - x.1))
      rw [hg, add_sub_cancel_right]
      show cx (cx.symm (R (cx (a - x.1)))) = _
      rw [LinearIsometryEquiv.apply_symm_apply]
  · rw [hlin]
    show cx (cx.symm (R (cx v))) = _
    rw [LinearIsometryEquiv.apply_symm_apply]

theorem mom_zero (x : HObs) (p : ℕ) : mom x (p, 0) = ∑ a ∈ x.2, cx (a - x.1) ^ p := by simp [mom]

/-- **Without a product of weight 1 the view is rotational.** -/
theorem rotational_of {x : HObs} (h : ∀ e, wt e = 1 → wd x e = 0) : Rotational x := by
  let H : AddSubgroup ℤ :=
    { carrier := {n | ∃ e, wt e = n ∧ wd x e ≠ 0}
      zero_mem' := ⟨[], by simp [wt], by simp [wd]⟩
      add_mem' := by
        rintro a b ⟨e, rfl, he⟩ ⟨f, rfl, hf⟩
        exact ⟨e ++ f, wt_append e f, by rw [wd_append]; exact mul_ne_zero he hf⟩
      neg_mem' := by
        rintro a ⟨e, rfl, he⟩
        exact ⟨swp e, wt_swp e, by rw [wd_swp]; exact (map_ne_zero _).2 he⟩ }
  have h1 : (1 : ℤ) ∉ H := fun ⟨e, h1, h2⟩ => h2 (h e h1)
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic H
  have ha1 : a.natAbs ≠ 1 := fun e => h1 (by
    rw [ha, AddSubgroup.mem_closure_singleton]
    rcases Int.natAbs_eq a with h | h <;> rw [e] at h
    · exact ⟨1, by rw [h]; rfl⟩
    · exact ⟨-1, by rw [h]; rfl⟩)
  have hp := Nat.minFac_prime ha1
  set p := a.natAbs.minFac with hpdef
  have prim := Complex.isPrimitiveRoot_exp p hp.ne_zero
  set ζ := Complex.exp (2 * Real.pi * Complex.I / p) with hζ
  have hn : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one prim.pow_eq_one hp.ne_zero
  let c : Circle := ⟨ζ, mem_sphere_zero_iff_norm.2 hn⟩
  obtain ⟨g, g1, g2, g3⟩ := symmetry_of (x := x) (rotation c) fun q => by
    simp only [rotation_apply, mul_pow]
    rw [← Finset.mul_sum, ← mom_zero]
    by_cases hq : mom x (q, 0) = 0
    · rw [hq, mul_zero]
    · have hm : (q : ℤ) ∈ H := ⟨[(q, 0)], by simp [wt], by simpa [wd] using hq⟩
      rw [ha, AddSubgroup.mem_closure_singleton] at hm
      obtain ⟨n, hn⟩ := hm
      have hd : p ∣ q := (Nat.minFac_dvd _).trans (by
        rw [← Int.natCast_dvd_natCast, Int.natAbs_dvd]
        exact ⟨n, by rw [← hn, smul_eq_mul, mul_comm]⟩)
      obtain ⟨d, rfl⟩ := hd
      show ζ ^ (p * d) * _ = _
      rw [pow_mul, prim.pow_eq_one, one_pow, one_mul]
  refine ⟨g, 1, g1, g2, fun v hv => ?_⟩
  have h2 := g3 v
  rw [hv, rotation_apply] at h2
  have h3 : (ζ - 1) * cx v = 0 := by
    have h2' : cx v = ζ * cx v := h2
    linear_combination -h2'
  rcases mul_eq_zero.1 h3 with h | h
  · exact absurd (sub_eq_zero.1 h) (prim.ne_one hp.one_lt)
  · exact (LinearIsometryEquiv.map_eq_zero_iff cx).1 h

/-- A view that is not rotational has a direction. -/
theorem exists_dir {x : HObs} (h : ¬ Rotational x) : ∃ z, Dir x z := by
  have : ∃ e, wt e = 1 ∧ wd x e ≠ 0 := by
    by_contra hn
    push Not at hn
    exact h (rotational_of hn)
  obtain ⟨e, h1, h2⟩ := this
  rcases idx_cases x with ⟨i, hi, e1⟩ | ⟨e1, -⟩
  · exact ⟨_, .inl ⟨i, hi, e1, rfl⟩⟩
  · exact ⟨_, .inr ⟨e1, e, h1, h2, rfl⟩⟩

/-- **Without an index the direction is the normal of a mirror.** -/
theorem mirror_of_top {x : HObs} (h : idx x = ⊤) {v : P} (hv : v ∈ lineSet x) :
    MirrorNormal x v := by
  obtain ⟨h1, z, hz, h0⟩ := hv
  rcases hz with ⟨i, hi, -⟩ | ⟨-, e, e1, e2, rfl⟩
  · exact absurd hi (not_ok h i)
  set W := wd x e with hW
  have hW' : starRingEnd ℂ W ≠ 0 := (map_ne_zero _).2 e2
  have hpow : ∀ p : ℕ, ∃ f, wt f = -(p : ℤ) ∧ wd x f = starRingEnd ℂ W ^ p := by
    intro p
    induction p with
    | zero => exact ⟨[], by simp [wt], by simp [wd]⟩
    | succ p ih =>
      obtain ⟨f, f1, f2⟩ := ih
      exact ⟨f ++ swp e, by rw [wt_append, wt_swp, f1, e1]; push_cast; ring,
        by rw [wd_append, wd_swp, f2, pow_succ]⟩
  have hn : ‖W / starRingEnd ℂ W‖ = 1 := by
    rw [norm_div, RCLike.norm_conj, div_self (norm_ne_zero_iff.2 e2)]
  let c : Circle := ⟨W / starRingEnd ℂ W, mem_sphere_zero_iff_norm.2 hn⟩
  have hR : ∀ z, (Complex.conjLIE.trans (rotation c)) z = W / starRingEnd ℂ W * starRingEnd ℂ z :=
    fun z => rfl
  obtain ⟨g, g1, g2, g3⟩ := symmetry_of (x := x) (Complex.conjLIE.trans (rotation c)) fun p => by
    simp only [hR, mul_pow]
    rw [← Finset.mul_sum, ← mom_zero]
    have hs : ∑ a ∈ x.2, starRingEnd ℂ (cx (a - x.1)) ^ p = starRingEnd ℂ (mom x (p, 0)) := by
      rw [mom_zero, map_sum]; simp only [map_pow]
    rw [hs]
    obtain ⟨f, f1, f2⟩ := hpow p
    have hr := real_of_top h (f := (p, 0) :: f) e1 e2 (by rw [wt_cons, f1]; simp)
    rw [wd_cons, f2] at hr
    have hr' := Complex.conj_eq_iff_im.2 hr
    rw [map_mul, map_pow, Complex.conj_conj] at hr'
    rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hW')]
    linear_combination hr'
  have hv0 : cx v ≠ 0 := by
    rw [Ne, LinearIsometryEquiv.map_eq_zero_iff]
    rintro rfl; simp at h1
  refine ⟨g, 1, g1, g2, cx.injective ?_, cx.symm W, ?_, cx.injective ?_⟩
  · obtain ⟨r, hr⟩ := wc_zero (mul_ne_zero Complex.I_ne_zero e2)
      (by rw [wc_swap, h0, neg_zero] : wc (Complex.I * W) (cx v) = 0)
    rw [g3, hR, map_neg, hr, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]
    field_simp
  · rw [Ne, LinearIsometryEquiv.map_eq_zero_iff]; exact e2
  · rw [g3, hR, LinearIsometryEquiv.apply_symm_apply, div_mul_cancel₀ _ hW']

/-! ### Two views of one robot in close configurations -/

/-- The unit vector of a vector. -/
def dn (v : P) : P := ‖v‖⁻¹ • v

theorem norm_smul_dn (v : P) : ‖v‖ • dn v = v := by
  by_cases h : v = 0
  · simp [h, dn]
  · rw [dn, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

theorem norm_dn_le (v : P) : ‖dn v‖ ≤ 1 := by
  rw [dn, norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one

theorem dn_smul {t : ℝ} (ht : 0 < t) (v : P) : dn (t • v) = dn v := by
  rw [dn, dn, norm_smul, Real.norm_of_nonneg ht.le, smul_smul, mul_inv]
  congr 1
  field_simp

theorem dn_close {v w : P} {q : ℝ} (hv : v ≠ 0) (h : ‖w - v‖ ≤ q * ‖v‖) : ‖dn w - dn v‖ ≤ 2 * q := by
  have hp := norm_pos_iff.2 hv
  have e : ‖v‖ • (dn w - dn v) = (‖v‖ - ‖w‖) • dn w + (w - v) := by
    rw [smul_sub, norm_smul_dn, sub_smul, norm_smul_dn]; abel
  have h1 : ‖v‖ * ‖dn w - dn v‖ ≤ ‖w - v‖ + ‖w - v‖ := by
    calc ‖v‖ * ‖dn w - dn v‖ = ‖‖v‖ • (dn w - dn v)‖ := by rw [norm_smul, norm_norm]
      _ ≤ ‖(‖v‖ - ‖w‖) • dn w‖ + ‖w - v‖ := by rw [e]; exact norm_add_le _ _
      _ ≤ ‖w - v‖ + ‖w - v‖ := by
        refine add_le_add_left ?_ _
        rw [norm_smul]
        refine (mul_le_of_le_one_right (norm_nonneg _) (norm_dn_le _)).trans ?_
        rw [← norm_neg (w - v), neg_sub]
        exact abs_norm_sub_norm_le v w
  have h2 : ‖v‖ * ‖dn w - dn v‖ ≤ ‖v‖ * (2 * q) := by linarith
  exact le_of_mul_le_mul_left h2 hp

section Near

variable {k : ℕ}

/-- In the direction of every robot a robot is seen, and it is at most as far. -/
theorem exists_front {s : Config k} (hs : Function.Injective s) {i j : Fin k} (hj : j ≠ i) :
    ∃ m, m ≠ i ∧ SeesOpaque s i m ∧ dn (s m - s i) = dn (s j - s i) ∧
      ‖s m - s i‖ ≤ ‖s j - s i‖ := by
  obtain ⟨m, hm, hmin⟩ := (Finset.univ.filter fun m => m ≠ i ∧ dn (s m - s i) = dn (s j - s i)
    ).exists_min_image (fun m => ‖s m - s i‖) ⟨j, by simp [hj]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm hmin
  refine ⟨m, hm.1, fun l hl _ hb => ?_, hm.2, hmin j ⟨hj, rfl⟩⟩
  rw [openSegment_eq_image_lineMap] at hb
  obtain ⟨t, ⟨h0, h1⟩, e⟩ := hb
  have e' : s l - s i = t • (s m - s i) := by
    rw [← e, AffineMap.lineMap_apply]; simp
  have h2 := hmin l ⟨hl, by rw [e', dn_smul h0, hm.2]⟩
  rw [e', norm_smul, Real.norm_of_nonneg h0.le] at h2
  have h3 : 0 < ‖s m - s i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hs.ne hm.1))
  nlinarith

/-- In every direction at most one robot is seen. -/
theorem seen_unique {s : Config k} (hs : Function.Injective s) {i j m : Fin k} (hj : j ≠ i)
    (hm : m ≠ i) (vj : SeesOpaque s i j) (vm : SeesOpaque s i m)
    (h : dn (s j - s i) = dn (s m - s i)) : j = m := by
  have key : ∀ {j m : Fin k}, j ≠ i → m ≠ i → SeesOpaque s i m →
      dn (s j - s i) = dn (s m - s i) → ¬ ‖s j - s i‖ < ‖s m - s i‖ := by
    intro j m hj hm vm h hl
    have pj : 0 < ‖s j - s i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hs.ne hj))
    have pm : 0 < ‖s m - s i‖ := pj.trans hl
    refine vm j hj (fun e => by rw [e] at hl; exact lt_irrefl _ hl) ?_
    rw [openSegment_eq_image_lineMap]
    refine ⟨‖s j - s i‖ / ‖s m - s i‖, ⟨div_pos pj pm, (div_lt_one pm).2 hl⟩, ?_⟩
    have e : s j - s i = (‖s j - s i‖ / ‖s m - s i‖) • (s m - s i) := by
      have e1 := norm_smul_dn (s m - s i)
      rw [← h] at e1
      calc s j - s i = ‖s j - s i‖ • dn (s j - s i) := (norm_smul_dn _).symm
        _ = (‖s j - s i‖ / ‖s m - s i‖) • (‖s m - s i‖ • dn (s j - s i)) := by
          rw [smul_smul, div_mul_cancel₀ _ pm.ne']
        _ = _ := by rw [e1]
    rw [AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add]
    rw [← e]; abel
  have e : ‖s j - s i‖ = ‖s m - s i‖ :=
    le_antisymm (not_lt.1 (key hm hj vj h.symm)) (not_lt.1 (key hj hm vm h))
  refine hs (sub_left_injective (b := s i) ?_)
  show s j - s i = s m - s i
  rw [← norm_smul_dn (s j - s i), ← norm_smul_dn (s m - s i), e, h]

/-- The robots seen by `i`. -/
def seenBy (s : Config k) (i : Fin k) : Finset (Fin k) :=
  Finset.univ.filter fun j => j ≠ i ∧ SeesOpaque s i j

/-- The matching of the robots seen in two close configurations. -/
theorem exists_match {s s' : Config k} (hs : Function.Injective s) (hs' : Function.Injective s')
    {i : Fin k} {η σ : ℝ} 
    (hη : ∀ j l, l ≠ i → dist (s j) (s' j) ≤ η * dist (s i) (s l)) (h8 : 8 * η < σ)
    (hσ : ∀ j ∈ seenBy s i, ∀ l ∈ seenBy s i, dn (s j - s i) ≠ dn (s l - s i) →
      σ ≤ ‖dn (s j - s i) - dn (s l - s i)‖) (hc : (seenBy s' i).card ≤ (seenBy s i).card) :
    ∃ f : Fin k → Fin k, (seenBy s i).image f = seenBy s' i ∧
      (∀ a ∈ seenBy s i, ∀ b ∈ seenBy s i, f a = f b → a = b) ∧
      ∀ j ∈ seenBy s i, ‖(s' (f j) - s' i) - (s j - s i)‖ ≤ 6 * η * ‖s j - s i‖ := by
  have mem : ∀ {t : Config k} {j}, j ∈ seenBy t i ↔ j ≠ i ∧ SeesOpaque t i j := by
    simp [seenBy]
  have mv : ∀ j l, l ≠ i → ‖(s' j - s' i) - (s j - s i)‖ ≤ 2 * η * ‖s l - s i‖ := fun j l hl => by
    have h1 := hη j l hl
    have h2 := hη i l hl
    rw [dist_comm (s i) (s l), dist_eq_norm (s l)] at h1 h2
    rw [dist_eq_norm] at h1 h2
    calc ‖(s' j - s' i) - (s j - s i)‖ = ‖(s i - s' i) - (s j - s' j)‖ := by congr 1; abel
      _ ≤ ‖s i - s' i‖ + ‖s j - s' j‖ := norm_sub_le _ _
      _ ≤ 2 * η * ‖s l - s i‖ := by linarith
  have cl : ∀ j, j ≠ i → ‖dn (s' j - s' i) - dn (s j - s i)‖ ≤ 4 * η := fun j hj => by
    have := dn_close (sub_ne_zero.2 (hs.ne hj)) (mv j j hj)
    linarith
  have same : ∀ j ∈ seenBy s i, ∀ l ∈ seenBy s i, ‖dn (s j - s i) - dn (s l - s i)‖ ≤ 8 * η → j = l := by
    intro j hj l hl h
    by_contra hne
    have := hσ j hj l hl fun e =>
      hne (seen_unique hs (mem.1 hj).1 (mem.1 hl).1 (mem.1 hj).2 (mem.1 hl).2 e)
    linarith
  have ex : ∀ j : Fin k, ∃ m, j ≠ i → m ≠ i ∧ SeesOpaque s' i m ∧
      dn (s' m - s' i) = dn (s' j - s' i) ∧ ‖s' m - s' i‖ ≤ ‖s' j - s' i‖ := fun j => by
    by_cases hj : j = i
    · exact ⟨j, fun h => absurd hj h⟩
    · obtain ⟨m, hm⟩ := exists_front hs' hj
      exact ⟨m, fun _ => hm⟩
  choose f hf using ex
  have tri : ∀ a b c d : P, ‖b - a‖ ≤ 4 * η → ‖c - d‖ ≤ 4 * η → b = c → ‖a - d‖ ≤ 8 * η := by
    rintro a b c d h1 h2 rfl
    calc ‖a - d‖ = ‖(b - d) - (b - a)‖ := by congr 1; abel
      _ ≤ ‖b - d‖ + ‖b - a‖ := norm_sub_le _ _
      _ ≤ 8 * η := by linarith
  have inj : ∀ a ∈ seenBy s i, ∀ b ∈ seenBy s i, f a = f b → a = b := by
    intro a ha b hb e
    have h1 := (hf a (mem.1 ha).1).2.2.1
    have h2 := (hf b (mem.1 hb).1).2.2.1
    rw [e] at h1
    exact same a ha b hb (tri _ _ _ _ (cl a (mem.1 ha).1) (cl b (mem.1 hb).1) (h1.symm.trans h2))
  refine ⟨f, ?_, inj, fun j hj => ?_⟩
  · refine Finset.eq_of_subset_of_card_le (fun m hm => ?_) ?_
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hm
      have := hf j (mem.1 hj).1
      exact mem.2 ⟨this.1, this.2.1⟩
    · rw [Finset.card_image_of_injOn fun a ha b hb h => inj a ha b hb h]; exact hc
  · have hji := (mem.1 hj).1
    obtain ⟨g1, g2, g3, g4⟩ := hf j hji
    obtain ⟨m, m1, m2, m3, m4⟩ := exists_front hs g1
    have hm : m = j := same m (mem.2 ⟨m1, m2⟩) j hj (by
      rw [m3]
      exact tri _ _ _ _ (cl _ g1) (cl j hji) g3)
    subst hm
    have h1 := mv (f m) m hji
    have h2 := mv m m hji
    set A := s m - s i
    set B := s' (f m) - s' i
    set C := s' m - s' i
    have h3 : ‖s (f m) - s i‖ ≤ ‖B‖ + 2 * η * ‖A‖ := by
      calc ‖s (f m) - s i‖ = ‖B - (B - (s (f m) - s i))‖ := by congr 1; abel
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_right h1 _)
    have h4 : ‖C‖ ≤ ‖A‖ + 2 * η * ‖A‖ := by
      calc ‖C‖ = ‖A + (C - A)‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right h2 _)
    have h5 : C - B = (‖C‖ - ‖B‖) • dn C := by
      rw [sub_smul, norm_smul_dn, ← g3, norm_smul_dn]
    have h6 : ‖C - B‖ ≤ ‖C‖ - ‖B‖ := by
      rw [h5, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 g4)]
      exact mul_le_of_le_one_right (sub_nonneg.2 g4) (norm_dn_le _)
    calc ‖B - A‖ = ‖(C - A) - (C - B)‖ := by congr 1; abel
      _ ≤ ‖C - A‖ + ‖C - B‖ := norm_sub_le _ _
      _ ≤ 6 * η * ‖A‖ := by linarith

end Near

theorem hview_snd {k : ℕ} (s : Config k) (i : Fin k) : (hview s i).2 = (seenBy s i).image s := rfl

/-- `y` is a view of the same robot in a configuration that differs by a little. -/
def Close (η : ℝ) (x y : HObs) : Prop := Twin η x y ∨ Twin η y x

theorem Close.nonneg {η : ℝ} {x y : HObs} (h : Close η x y) : 0 ≤ η := by
  rcases h with h | h <;> exact h.1

/-- Closeness may be measured in either configuration. -/
theorem Close.twin {η : ℝ} {x y : HObs} (h : Close η x y) (h4 : 4 * η ≤ 1) : Twin (2 * η) x y := by
  rcases h with ⟨h0, k, s, s', i, h1, h2, h3, h5, h6⟩ | ⟨h0, k, s, s', i, h1, h2, h3, h5, h6⟩
  · refine ⟨by linarith, k, s, s', i, h1, h2, fun j l hl => (h3 j l hl).trans ?_, h5, h6⟩
    exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  · refine ⟨by linarith, k, s', s, i, h2, h1, fun j l hl => ?_, h6, h5⟩
    have a1 := h3 i l hl
    have a2 := h3 l l hl
    have a3 := h3 j l hl
    have a4 : dist (s i) (s l) ≤ dist (s i) (s' i) + dist (s' i) (s' l) + dist (s l) (s' l) := by
      rw [dist_comm (s l) (s' l)]; exact dist_triangle4 _ _ _ _
    have a5 : (0 : ℝ) ≤ dist (s i) (s l) := dist_nonneg
    have a6 : dist (s i) (s l) ≤ 2 * dist (s' i) (s' l) := by nlinarith
    rw [dist_comm]
    calc _ ≤ η * dist (s i) (s l) := a3
      _ ≤ η * (2 * dist (s' i) (s' l)) := mul_le_mul_of_nonneg_left a6 h0
      _ = _ := by ring

theorem ev_mul_le (C : ℝ) {c : ℝ} (hc : 0 < c) : ∀ᶠ μ in nhdsWithin (0 : ℝ) (Set.Ioi 0), μ * C ≤ c := by
  have h : Filter.Tendsto (fun μ : ℝ => μ * C) (nhds 0) (nhds 0) := by
    have := (continuous_mul_const C).tendsto (0 : ℝ)
    rwa [zero_mul] at this
  exact ((h.eventually (gt_mem_nhds hc)).mono fun _ h => le_of_lt h).filter_mono nhdsWithin_le_nhds

/-- The robots seen, as complex numbers. -/
def pt (x : HObs) (j : x.2) : ℂ := cx (j.1 - x.1)

/-- **Close views with at most as many robots seen are the same up to small displacements** of the robots
seen, if these are matched well. -/
theorem close_match (x : HObs) : ∃ δ > 0, ∃ C ≥ (0 : ℝ), ∀ η y, η < δ → Close η x y →
    y.2.card ≤ x.2.card → (∀ j, pt x j ≠ 0) ∧ y.2.card = x.2.card ∧ ∃ b : x.2 → ℂ,
      ‖b - pt x‖ ≤ C * η ∧ (∀ F : ℂ → ℂ, ∑ a ∈ y.2, F (cx (a - y.1)) = ∑ j, F (b j)) ∧
      ∀ a ∈ y.2, ∃ j, cx (a - y.1) = b j := by
  have hσ : ∀ᶠ σ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ a ∈ x.2, ∀ b ∈ x.2,
      dn (a - x.1) ≠ dn (b - x.1) → σ ≤ ‖dn (a - x.1) - dn (b - x.1)‖ := by
    refine (Filter.eventually_all_finset _).2 fun a _ => (Filter.eventually_all_finset _).2
      fun b _ => ?_
    by_cases h : dn (a - x.1) = dn (b - x.1)
    · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
    · exact (ev_mul_le 1 (norm_pos_iff.2 (sub_ne_zero.2 h))).mono fun σ hσ _ => by
        rwa [mul_one] at hσ
  obtain ⟨σ, hσ, hpos⟩ := (hσ.and self_mem_nhdsWithin).exists
  have hpos : 0 < σ := hpos
  refine ⟨min (1 / 8) (σ / 16), by positivity, 12 * ∑ a ∈ x.2, ‖a - x.1‖, by positivity,
    fun η y hη hc hcard => ?_⟩
  have h1 : η < 1 / 8 := hη.trans_le (min_le_left _ _)
  have h2 : η < σ / 16 := hη.trans_le (min_le_right _ _)
  have h0 := hc.nonneg
  obtain ⟨-, k, s, s', i, hs, hs', hd, rfl, rfl⟩ := hc.twin (by linarith)
  have cs : ∀ {t : Config k}, Function.Injective t → (hview t i).2.card = (seenBy t i).card :=
    fun ht => Finset.card_image_of_injective _ ht
  rw [cs hs, cs hs'] at hcard
  have ms : ∀ {j}, j ∈ seenBy s i → s j ∈ (hview s i).2 := fun h => Finset.mem_image_of_mem _ h
  obtain ⟨f, f1, f2, f3⟩ := exists_match hs hs' (σ := σ) hd (by linarith)
    (fun j hj l hl hne => hσ _ (ms hj) _ (ms hl) hne) hcard
  have : Nonempty (Fin k) := ⟨i⟩
  let F₀ : P → ℂ := fun p => cx (s' (f (Function.invFun s p)) - s' i)
  have hF₀ : ∀ j, F₀ (s j) = cx (s' (f j) - s' i) := fun j => by
    show cx (s' (f (Function.invFun s (s j))) - s' i) = _
    rw [Function.leftInverse_invFun hs j]
  refine ⟨fun j => ?_, ?_, fun j => F₀ j.1, ?_, fun F => ?_, fun a ha => ?_⟩
  · obtain ⟨m, hm, e⟩ := Finset.mem_image.1 j.2
    unfold pt
    rw [Ne, LinearIsometryEquiv.map_eq_zero_iff, sub_eq_zero, ← e]
    exact hs.ne (Finset.mem_filter.1 hm).2.1
  · rw [cs hs, cs hs', ← f1, Finset.card_image_of_injOn fun a ha b hb h => f2 a ha b hb h]
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    obtain ⟨m, hm, e⟩ := Finset.mem_image.1 j.2
    show ‖F₀ j.1 - cx (j.1 - s i)‖ ≤ _
    rw [← e, hF₀, ← map_sub, LinearIsometryEquiv.norm_map]
    refine (f3 m hm).trans ?_
    have h5 : ‖s m - s i‖ ≤ ∑ a ∈ (hview s i).2, ‖a - (hview s i).1‖ :=
      Finset.single_le_sum (f := fun a => ‖a - (hview s i).1‖) (fun _ _ => norm_nonneg _) (ms hm)
    calc 6 * (2 * η) * ‖s m - s i‖ ≤ 6 * (2 * η) * ∑ a ∈ (hview s i).2, ‖a - (hview s i).1‖ :=
          mul_le_mul_of_nonneg_left h5 (by linarith)
      _ = _ := by ring
  · rw [Finset.sum_coe_sort (hview s i).2 fun p => F (F₀ p), hview_snd, hview_snd,
      Finset.sum_image fun a _ b _ h => hs h, Finset.sum_image fun a _ b _ h => hs' h, ← f1,
      Finset.sum_image fun a ha b hb h => f2 a ha b hb h]
    exact Finset.sum_congr rfl fun j _ => by rw [hF₀]; rfl
  · rw [hview_snd, ← f1] at ha
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hm
    exact ⟨⟨s j, ms hj⟩, (hF₀ j).symm⟩

/-! ### The direction changes little, or the index changes -/

section Var

variable {ι : Type} [Fintype ι]

/-- The product of power sums as a function of the points. -/
def wdF (e : List (ℕ × ℕ)) (b : ι → ℂ) : ℂ :=
  (e.map fun m => ∑ j, b j ^ m.1 * starRingEnd ℂ (b j) ^ m.2).prod

theorem wdF_diff (e : List (ℕ × ℕ)) : Differentiable ℝ (wdF (ι := ι) e) := by
  induction e with
  | nil => exact differentiable_const 1
  | cons m e ih =>
    have h : Differentiable ℝ fun b : ι → ℂ => ∑ j, b j ^ m.1 * starRingEnd ℂ (b j) ^ m.2 := by
      refine Differentiable.fun_sum fun j _ => ?_
      have h1 : Differentiable ℝ fun b : ι → ℂ => b j := differentiable_apply j
      have h2 : Differentiable ℝ fun b : ι → ℂ => starRingEnd ℂ (b j) :=
        Complex.conjCLE.differentiable.comp h1
      exact (h1.pow _).mul (h2.pow _)
    have e' : wdF (ι := ι) (m :: e) =
        fun b => (∑ j, b j ^ m.1 * starRingEnd ℂ (b j) ^ m.2) * wdF e b := by
      funext b; simp [wdF]
    rw [e']
    exact h.mul ih

/-- A differentiable function changes at most in proportion. -/
theorem diff_bound {G : (ι → ℂ) → ℂ} (h : Differentiable ℝ G) (a : ι → ℂ) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ b in nhds a, ‖G b - G a‖ ≤ K * ‖b - a‖ := by
  obtain ⟨K, hK⟩ := (h a).isBigO_sub.bound
  exact ⟨max K 0, le_max_right _ _, hK.mono fun b hb =>
    hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩

end Var

theorem wd_eq {x y : HObs} {b : x.2 → ℂ}
    (h : ∀ F : ℂ → ℂ, ∑ a ∈ y.2, F (cx (a - y.1)) = ∑ j, F (b j)) (e : List (ℕ × ℕ)) :
    wd y e = wdF e b := by
  unfold wd wdF
  congr 1
  refine List.map_congr_left fun m _ => ?_
  exact h fun z => z ^ m.1 * starRingEnd ℂ z ^ m.2

theorem wd_self (x : HObs) (e : List (ℕ × ℕ)) : wd x e = wdF e (pt x) :=
  wd_eq (fun F => (Finset.sum_coe_sort x.2 fun a => F (cx (a - x.1))).symm) e

/-- `y` does not come before `x`: it shows fewer robots, or as many and has no smaller index. -/
def Le (x y : HObs) : Prop := y.2.card < x.2.card ∨ y.2.card = x.2.card ∧ idx x ≤ idx y

theorem le_or (x y : HObs) : Le x y ∨ Le y x := by
  unfold Le
  rcases lt_trichotomy x.2.card y.2.card with h | h | h
  · exact .inr (.inl h)
  · rcases le_total (idx x) (idx y) with h' | h'
    · exact .inl (.inr ⟨h.symm, h'⟩)
    · exact .inr (.inr ⟨h, h'⟩)
  · exact .inl (.inl h)

/-- A property of the points that holds near the points of `x` holds for all close views. -/
theorem close_of_eventually {x : HObs} (Q : (x.2 → ℂ) → Prop)
    (hQ : (∀ j, pt x j ≠ 0) → ∀ᶠ b in nhds (pt x), Q b) :
    ∃ δ > 0, ∃ C ≥ (0 : ℝ), ∀ η y, η < δ → Close η x y → Le x y →
      y.2.card = x.2.card ∧ idx x ≤ idx y ∧ ∃ b : x.2 → ℂ, Q b ∧ ‖b - pt x‖ ≤ C * η ∧
        (∀ e, wd y e = wdF e b) ∧ ∀ a ∈ y.2, ∃ j, cx (a - y.1) = b j := by
  obtain ⟨δ, hδ, C, hC, H⟩ := close_match x
  by_cases h0 : ∀ j, pt x j ≠ 0
  · obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (hQ h0)
    refine ⟨min δ (ε / (C + 1)), lt_min hδ (by positivity), C, hC, fun η y hη hc hl => ?_⟩
    obtain ⟨-, h2, b, h3, h4, h5⟩ := H η y (hη.trans_le (min_le_left _ _)) hc
      (hl.elim le_of_lt fun h => h.1.le)
    refine ⟨h2, ?_, b, hb ?_, h3, wd_eq h4, h5⟩
    · rcases hl with h | h
      · exact absurd h2 h.ne
      · exact h.2
    · rw [dist_eq_norm]
      have h6 : η < ε / (C + 1) := hη.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by linarith)] at h6
      have := hc.nonneg
      nlinarith
  · refine ⟨δ, hδ, C, hC, fun η y hη hc hl => ?_⟩
    exact absurd (H η y hη hc (hl.elim le_of_lt fun h => h.1.le)).1 h0

/-- **Key step**: in a close view that does not come before `x` the direction is close, too. -/
theorem dir_close {x : HObs} {z : ℂ} (hz : Dir x z) : ∃ δ > 0, ∃ K ≥ (0 : ℝ), ∀ η y, η < δ →
    Close η x y → Le x y → (∃ z', Dir y z') → ∃ z', Dir y z' ∧ ‖z' - z‖ ≤ K * η := by
  rcases hz with ⟨i, hi, ei, rfl⟩ | ⟨e0, e, e1, e2, rfl⟩
  · -- a direction with an index
    let σ := sg (wd x i.2.1).im
    let G : (x.2 → ℂ) → ℂ := fun b => wdF i.1 b * (1 + ((i.2.2 * σ : ℝ) : ℂ) * Complex.I)
    have hG : Differentiable ℝ G := (wdF_diff i.1).mul (differentiable_const _)
    have hGx : G (pt x) = vec x i := by show wdF i.1 _ * _ = _; rw [← wd_self]; rfl
    obtain ⟨K, hK, hb⟩ := diff_bound hG (pt x)
    have c1 : Continuous (wdF (ι := x.2) i.1) := (wdF_diff i.1).continuous
    have c2 : Continuous fun b : x.2 → ℂ => (wdF i.2.1 b).im :=
      Complex.continuous_im.comp (wdF_diff i.2.1).continuous
    have hs : (wd x i.2.1).im * (wdF i.2.1 (pt x)).im > 0 := by
      rw [← wd_self]; exact mul_self_pos.2 hi.2.2.2.1
    obtain ⟨δ, hδ, C, hC, H⟩ := close_of_eventually (x := x) (fun b => wdF i.1 b ≠ 0 ∧
        0 < (wd x i.2.1).im * (wdF i.2.1 b).im ∧ (∀ j, wc (G b) (b j) ≠ 0) ∧
        ‖G b - G (pt x)‖ ≤ K * ‖b - pt x‖) fun hne => by
      refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ hb))
      · exact c1.continuousAt.eventually_ne (by rw [← wd_self]; exact hi.2.2.1)
      · exact (continuous_const.mul c2).continuousAt.eventually (lt_mem_nhds hs)
      · refine Filter.eventually_all.2 fun j => ?_
        have c3 : Continuous fun b : x.2 → ℂ => wc (G b) (b j) := by
          unfold wc
          exact Complex.continuous_im.comp
            ((Complex.continuous_conj.comp hG.continuous).mul (continuous_apply j))
        refine c3.continuousAt.eventually_ne ?_
        rw [hGx]
        exact hi.2.2.2.2 j.1 j.2 fun e => hne j (by unfold pt; rw [e, sub_self, map_zero])
    refine ⟨δ, hδ, K * C, mul_nonneg hK hC, fun η y hη hc hl _ => ?_⟩
    obtain ⟨-, h2, b, ⟨q1, q2, q3, q4⟩, h3, h4, h5⟩ := H η y hη hc hl
    have hsg : sg (wd y i.2.1).im = σ := by
      rw [h4]
      show sg _ = sg _
      unfold sg
      rcases lt_or_gt_of_ne hi.2.2.2.1 with h | h
      · rw [ite_eq_right (not_lt.2 (neg_of_mul_pos_right q2 h.le).le), ite_eq_right (not_lt.2 h.le)]
      · rw [ite_eq_left (pos_of_mul_pos_right q2 h.le), ite_eq_left h]
    have hv : vec y i = G b := by
      show wd y i.1 * (1 + ((i.2.2 * sg (wd y i.2.1).im : ℝ) : ℂ) * Complex.I) = _
      rw [hsg, h4]
    have hy : Ok y i := by
      refine ⟨hi.1, hi.2.1, by rw [h4]; exact q1, ?_, fun a ha _ => ?_⟩
      · rw [h4]; intro h; rw [h, mul_zero] at q2; exact lt_irrefl _ q2
      · obtain ⟨j, hj⟩ := h5 a ha
        rw [hv, hj]; exact q3 j
    refine ⟨vec y i, .inl ⟨i, hy, le_antisymm (idx_le hy) (ei ▸ h2), rfl⟩, ?_⟩
    rw [hv, ← hGx]
    calc _ ≤ K * ‖b - pt x‖ := q4
      _ ≤ K * (C * η) := mul_le_mul_of_nonneg_left h3 hK
      _ = _ := by ring
  · -- the normal of a mirror
    let G : (x.2 → ℂ) → ℂ := fun b => Complex.I * wdF e b
    have hG : Differentiable ℝ G := (differentiable_const _).mul (wdF_diff e)
    obtain ⟨K, hK, hb⟩ := diff_bound hG (pt x)
    obtain ⟨δ, hδ, C, hC, H⟩ := close_of_eventually (x := x) (fun b => wdF e b ≠ 0 ∧
        ‖G b - G (pt x)‖ ≤ K * ‖b - pt x‖) fun _ =>
      ((wdF_diff e).continuous.continuousAt.eventually_ne (by rw [← wd_self]; exact e2)).and hb
    refine ⟨δ, hδ, K * C, mul_nonneg hK hC, fun η y hη hc hl _ => ?_⟩
    obtain ⟨-, h2, b, ⟨q1, q4⟩, h3, h4, -⟩ := H η y hη hc hl
    rw [e0, top_le_iff] at h2
    refine ⟨_, .inr ⟨h2, e, e1, by rw [h4]; exact q1, rfl⟩, ?_⟩
    rw [h4, wd_self x]
    calc _ ≤ K * ‖b - pt x‖ := q4
      _ ≤ K * (C * η) := mul_le_mul_of_nonneg_left h3 hK
      _ = _ := by ring

/-! ### The margin -/

/-- `μ` can be used as the margin of `x`: it bounds the angles to the robots seen, and the change of the
line in all close views that do not come before `x`. -/
def Pr (x : HObs) (μ : ℝ) : Prop :=
  (∀ a ∈ x.2, ∀ v ∈ lineSet x, (wedge v (a - x.1) = 0 ∧ MirrorNormal x v) ∨
      μ * dist a x.1 ≤ |wedge v (a - x.1)|) ∧
    ∀ η y, Close η x y → Le x y → ∀ v ∈ lineSet x, ∀ w ∈ lineSet y, μ * |wedge v w| ≤ η

/-- The margin: the greatest number that can be used. -/
def mrg (x : HObs) : ℝ := sSup {μ | μ ∈ Set.Icc (0 : ℝ) 1 ∧ Pr x μ}

theorem pr_zero (x : HObs) : Pr x 0 :=
  ⟨fun a _ v _ => .inr (by rw [zero_mul]; exact abs_nonneg _),
    fun η y h _ v _ w _ => by rw [zero_mul]; exact h.nonneg⟩

theorem mrg_bdd (x : HObs) : BddAbove {μ | μ ∈ Set.Icc (0 : ℝ) 1 ∧ Pr x μ} := ⟨1, fun _ h => h.1.2⟩

theorem mrg_mem (x : HObs) : mrg x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_csSup (mrg_bdd x) ⟨⟨le_rfl, zero_le_one⟩, pr_zero x⟩,
    csSup_le ⟨0, ⟨le_rfl, zero_le_one⟩, pr_zero x⟩ fun _ h => h.1.2⟩

theorem mrg_mul {x : HObs} {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ μ, Pr x μ → μ * c ≤ d) : mrg x * c ≤ d := by
  rcases hc.eq_or_lt with rfl | hc
  · rwa [mul_zero]
  · rw [← le_div_iff₀ hc]
    exact csSup_le ⟨0, ⟨le_rfl, zero_le_one⟩, pr_zero x⟩ fun μ hμ => (le_div_iff₀ hc).2 (h μ hμ.2)

theorem abs_wedge_le (v w : P) : |wedge v w| ≤ ‖v‖ * ‖w‖ := by
  rw [wedge_cx]
  simpa using abs_wc_le (cx v) (cx w)

/-- **The margin is positive** where there is a direction. -/
theorem mrg_pos {x : HObs} {z : ℂ} (hz : Dir x z) : 0 < mrg x := by
  have hz0 := norm_pos_iff.2 hz.ne
  -- a unit vector on the line of `z`
  have unit : ∀ v ∈ lineSet x, ∀ a : ℂ, |wc z a| = ‖z‖ * |wc (cx v) a| := by
    intro v hv a
    have hv0 : cx v ≠ 0 := by
      rw [Ne, LinearIsometryEquiv.map_eq_zero_iff]
      rintro rfl; simpa using hv.1
    obtain ⟨r, hr⟩ := wc_zero hv0 (line_wc hv hz)
    have : ‖z‖ = |r| := by
      rw [hr, norm_mul, LinearIsometryEquiv.norm_map, hv.1, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
    rw [this, ← abs_mul, ← wc_real, ← hr]
  have h1 : ∀ᶠ μ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ a ∈ x.2, ∀ v ∈ lineSet x,
      (wedge v (a - x.1) = 0 ∧ MirrorNormal x v) ∨ μ * dist a x.1 ≤ |wedge v (a - x.1)| := by
    refine (Filter.eventually_all_finset _).2 fun a ha => ?_
    by_cases h0 : wc z (cx (a - x.1)) = 0
    · refine Filter.Eventually.of_forall fun μ v hv => ?_
      rcases hz with ⟨i, hi, -, rfl⟩ | ⟨e0, -⟩
      · right
        have : a = x.1 := by
          by_contra hne; exact hi.2.2.2.2 a ha hne h0
        rw [this, dist_self, mul_zero]; exact abs_nonneg _
      · refine .inl ⟨?_, mirror_of_top e0 hv⟩
        have := unit v hv (cx (a - x.1))
        rw [h0, abs_zero] at this
        rw [wedge_cx]
        exact abs_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left hz0.ne')
    · refine (ev_mul_le (dist a x.1) (div_pos (abs_pos.2 h0) hz0)).mono fun μ hμ v hv => .inr ?_
      rwa [unit v hv, mul_div_cancel_left₀ _ hz0.ne', ← wedge_cx] at hμ
  obtain ⟨δ, hδ, K, hK, H⟩ := dir_close hz
  have h2 : ∀ η y, Close η x y → Le x y → ∀ v ∈ lineSet x, ∀ w ∈ lineSet y,
      |wedge v w| ≤ (K / ‖z‖ + 1 / δ) * η := by
    intro η y hc hl v hv w hw
    have h0 := hc.nonneg
    rcases lt_or_ge η δ with h | h
    · obtain ⟨z₁, hz₁, -⟩ := hw.2
      obtain ⟨z', hz', hd⟩ := H η y h hc hl ⟨z₁, hz₁⟩
      have e1 : wc z' (cx w) = 0 := by rw [wc_swap, line_wc hw hz', neg_zero]
      have e2 : |wc z (cx w)| ≤ K * η := by
        have : wc z (cx w) = -wc (z' - z) (cx w) := by rw [wc_sub, e1]; ring
        rw [this, abs_neg]
        refine (abs_wc_le _ _).trans ?_
        rwa [LinearIsometryEquiv.norm_map, hw.1, mul_one]
      rw [unit v hv, ← wedge_cx] at e2
      have e3 : |wedge v w| ≤ K / ‖z‖ * η := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hz0]; linarith
      have e4 : 0 ≤ 1 / δ * η := by positivity
      linarith
    · have e1 : |wedge v w| ≤ 1 := by simpa [hv.1, hw.1] using abs_wedge_le v w
      have e2 : 1 ≤ 1 / δ * η := by rw [div_mul_eq_mul_div, one_mul]; exact (one_le_div hδ).2 h
      have e3 : 0 ≤ K / ‖z‖ * η := by positivity
      linarith
  obtain ⟨μ, ⟨h3, h4, h5⟩, hμ⟩ := ((h1.and ((ev_mul_le (K / ‖z‖ + 1 / δ) one_pos).and
    (ev_mul_le 1 one_pos))).and self_mem_nhdsWithin).exists
  have hμ : 0 < μ := hμ
  refine hμ.trans_le (le_csSup (mrg_bdd x) ⟨⟨hμ.le, by simpa using h5⟩, h3,
    fun η y hc hl v hv w hw => ?_⟩)
  calc μ * |wedge v w| ≤ μ * ((K / ‖z‖ + 1 / δ) * η) :=
        mul_le_mul_of_nonneg_left (h2 η y hc hl v hv w hw) hμ.le
    _ = (μ * (K / ‖z‖ + 1 / δ)) * η := by ring
    _ ≤ 1 * η := mul_le_mul_of_nonneg_right h4 hc.nonneg
    _ = η := one_mul η

/-! ### The margin is the same in all coordinates -/

theorem hview_act (g : P ≃ᵃ[ℝ] P) {k : ℕ} (s : Config k) (i : Fin k) :
    hview (fun j => g (s j)) i = hact g (hview s i) := by
  refine Prod.ext rfl ?_
  show _ = ((Finset.univ.filter fun j => j ≠ i ∧ SeesOpaque s i j).image s).image g
  rw [Finset.image_image]
  refine Finset.image_congr ?_ |>.trans (congrArg (fun S => Finset.image (g ∘ s) S) ?_)
  · exact fun _ _ => rfl
  · refine Finset.filter_congr fun j _ => ?_
    simp only [SeesOpaque, RepairedLayer.map_openSegment]

theorem Twin.act {g : P ≃ᵃ[ℝ] P} {s : ℝ} (h : Sim g s) {η : ℝ} {x y : HObs} (H : Twin η x y) :
    Twin η (hact g x) (hact g y) := by
  obtain ⟨h0, k, t, t', i, h1, h2, h3, rfl, rfl⟩ := H
  refine ⟨h0, k, fun j => g (t j), fun j => g (t' j), i, g.injective.comp h1, g.injective.comp h2,
    fun j l hl => ?_, (hview_act g t i).symm, (hview_act g t' i).symm⟩
  rw [h.dist, h.dist]
  calc s * dist (t j) (t' j) ≤ s * (η * dist (t i) (t l)) :=
        mul_le_mul_of_nonneg_left (h3 j l hl) h.pos.le
    _ = _ := by ring

theorem Close.act {g : P ≃ᵃ[ℝ] P} {s : ℝ} (h : Sim g s) {η : ℝ} {x y : HObs} (H : Close η x y) :
    Close η (hact g x) (hact g y) := H.imp (Twin.act h) (Twin.act h)

theorem card_act (g : P ≃ᵃ[ℝ] P) (x : HObs) : (hact g x).2.card = x.2.card :=
  Finset.card_image_of_injective _ g.injective

theorem Le.act {g : P ≃ᵃ[ℝ] P} {s : ℝ} (h : Sim g s) {x y : HObs} (H : Le x y) :
    Le (hact g x) (hact g y) := by
  unfold Le
  rw [card_act, card_act, idx_act h, idx_act h]; exact H

theorem hact_trans (g h : P ≃ᵃ[ℝ] P) (x : HObs) : hact h (hact g x) = hact (g.trans h) x := by
  simp [hact, Finset.image_image, Function.comp_def]

theorem MirrorNormal.act {g : P ≃ᵃ[ℝ] P} {s : ℝ} (h : Sim g s) {x : HObs} {v : P}
    (H : MirrorNormal x v) : MirrorNormal (hact g x) (dirOf g s v) := by
  obtain ⟨m, t, h1, h2, h3, w, h4, h5⟩ := H
  have hl : ∀ u, ((g.symm.trans m).trans g).linear (g.linear u) = g.linear (m.linear u) := fun u => by
    show g.linear (m.linear (g.linear.symm (g.linear u))) = _
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨(g.symm.trans m).trans g, _, sim_trans (sim_trans h.symm h1) h, ?_, ?_, g.linear w, ?_, ?_⟩
  · rw [← hact_trans, ← hact_trans, hact_symm, h2]
  · rw [dirOf, map_smul, hl, h3, map_neg, smul_neg]
  · exact fun e => h4 ((LinearEquiv.map_eq_zero_iff _).1 e)
  · rw [hl, h5]

theorem pr_act {g : P ≃ᵃ[ℝ] P} {s : ℝ} (h : Sim g s) {x : HObs} {μ : ℝ} (H : Pr x μ) :
    Pr (hact g x) μ := by
  have back : ∀ {y : HObs} {v : P}, v ∈ lineSet (hact g y) →
      ∃ u ∈ lineSet y, v = dirOf g s u := fun {y v} hv => by
    have := line_act h.symm hv
    rw [hact_symm] at this
    exact ⟨_, this, (h.dir_symm v).symm⟩
  refine ⟨fun b hb v hv => ?_, fun η y hc hl v hv w hw => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨u, hu, rfl⟩ := back hv
    show (wedge _ (g a - g x.1) = 0 ∧ _) ∨ μ * dist (g a) (g x.1) ≤ |wedge _ (g a - g x.1)|
    rw [h.wedge_dir, h.dist]
    rcases H.1 a ha u hu with ⟨h1, h2⟩ | h1
    · refine .inl ⟨abs_eq_zero.1 ?_, h2.act h⟩
      rw [h.wedge_dir, h1, abs_zero, mul_zero]
    · right
      calc μ * (s * dist a x.1) = s * (μ * dist a x.1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 h.pos.le
  · obtain ⟨y, rfl⟩ : ∃ y', y = hact g y' := ⟨_, (hact_symm' g y).symm⟩
    obtain ⟨u, hu, rfl⟩ := back hv
    obtain ⟨u', hu', rfl⟩ := back hw
    have hc' := hc.act h.symm
    have hl' := hl.act h.symm
    rw [hact_symm, hact_symm] at hc' hl'
    have e : |wedge (dirOf g s u) (dirOf g s u')| = |wedge u u'| := by
      have : wedge (dirOf g s u) (dirOf g s u') = s⁻¹ ^ 2 * wedge (g.linear u) (g.linear u') := by
        simp [dirOf, wedge]; ring
      rw [this, abs_mul, h.abs_wedge_lin, abs_of_nonneg (by positivity), ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ h.pos.ne', one_pow, one_mul]
    rw [e]
    exact H.2 η y hc' hl' u hu u' hu'

theorem mrg_act {g : P ≃ᵃ[ℝ] P} {s : ℝ} (h : Sim g s) (x : HObs) : mrg (hact g x) = mrg x := by
  unfold mrg
  congr 1
  ext μ
  refine and_congr_right fun _ => ⟨fun H => ?_, pr_act h⟩
  have := pr_act h.symm H
  rwa [hact_symm] at this

/-- **A stable rule exists** (obligation A).  The line is given by a product of power sums of weight 1,
turned by an angle whose side is given by a product of weight 0; if all products of weight 0 are real,
it is the normal of the mirror. -/
theorem stableDirStmt : StableDirStmt := by
  refine ⟨{ line := lineSet, margin := mrg, unit := fun x v hv => hv.1, neg := ?_,
            margin_mem := mrg_mem, pos := ?_, equiv := ?_, sep := ?_, clear := ?_, stable := ?_ }⟩
  · rintro x v ⟨h1, z, hz, h0⟩
    refine ⟨by rw [norm_neg, h1], z, hz, ?_⟩
    have := wc_real (-1) (cx v) z
    rw [h0, mul_zero] at this
    rw [map_neg, ← this]; congr 1; push_cast; ring
  · intro x _ hr
    obtain ⟨z, hz⟩ := exists_dir hr
    refine ⟨mrg_pos hz, cx.symm (((‖z‖⁻¹ : ℝ) : ℂ) * z), ?_, z, hz, ?_⟩
    · rw [LinearIsometryEquiv.norm_map, norm_mul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hz.ne)]
    · rw [LinearIsometryEquiv.apply_symm_apply, wc_real, wc_self, mul_zero]
  · exact fun g s x h => ⟨mrg_act h x, fun v hv => line_act h hv⟩
  · intro x v hv w hw
    obtain ⟨z, hz, h0⟩ := hv.2
    have hv0 : cx v ≠ 0 := by
      rw [Ne, LinearIsometryEquiv.map_eq_zero_iff]
      rintro rfl; simpa using hv.1
    obtain ⟨r, hr⟩ := wc_zero hv0
      (wc_trans hz.ne h0 (by rw [wc_swap, line_wc hw hz, neg_zero] : wc z (cx w) = 0))
    have h1 : |r| = 1 := by
      have := congrArg norm hr
      rwa [norm_mul, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hv.1, hw.1, mul_one,
        Complex.norm_real, Real.norm_eq_abs, eq_comm] at this
    rcases (abs_eq zero_le_one).1 h1 with rfl | rfl
    · exact .inl (cx.injective (by rw [hr]; simp))
    · exact .inr (.inl (cx.injective (by rw [hr, map_neg]; simp)))
  · intro x v hv a ha
    by_cases h : wedge v (a - x.1) = 0 ∧ MirrorNormal x v
    · exact .inr h
    · exact .inl (mrg_mul dist_nonneg (abs_nonneg _) fun μ hμ => (hμ.1 a ha v hv).resolve_left h)
  · intro η x y H v hv w hw
    rcases le_or x y with hl | hl
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans ?_
      exact mrg_mul (abs_nonneg _) H.1 fun μ hμ => hμ.2 η y (.inl H) hl v hv w hw
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans ?_
      have e : |wedge v w| = |wedge w v| := by
        rw [← abs_neg]; congr 1; simp only [wedge]; ring
      rw [e]
      exact mrg_mul (abs_nonneg _) H.1 fun μ hμ => hμ.2 η x (.inr H) hl w hw v hv

/-! ## Hops -/

/-- The kinds of hop. -/
inductive Kind where
  /-- off the line of the team -/
  | line
  /-- of the centre, which hops first and alone -/
  | centre
  /-- perpendicular to the line to the stuck centre -/
  | perp
  /-- of a robot that does not see the stuck centre -/
  | hidden
  /-- of a free level -/
  | free

/-- A step of length `δ` is **small**: at most `1/128` of every distance and altitude of the view,
times the quotient of its least and greatest distance. -/
def SmallHop (x : Obs) (δ : ℝ) : Prop :=
  ∀ a ∈ oth x, ∀ w ∈ oth x,
    (∀ z ∈ oth x, 128 * (δ * dist x.1 w.1) ≤ dist x.1 a.1 * dist x.1 z.1) ∧
    ∀ z ∈ oth x, ∀ z' ∈ oth x, cr x.1 z.1 z'.1 ≠ 0 →
      128 * (δ * dist x.1 w.1 * dist x.1 z.1) ≤ dist x.1 a.1 * |cr x.1 z.1 z'.1|

/-- `δ` is the length of a hop with factor `t`: `t` times the least distance, halved as often as needed
for `ok`. -/
def IsLen (t : ℝ) (x : Obs) (ok : ℝ → Prop) (δ : ℝ) : Prop :=
  ∃ ρ, (∃ a ∈ oth x, dist x.1 a.1 = ρ) ∧ (∀ a ∈ oth x, ρ ≤ dist x.1 a.1) ∧
    ∃ n : ℕ, δ = (1 / 2 : ℝ) ^ n * (t * ρ) ∧ ok δ ∧ ∀ i < n, ¬ ok ((1 / 2 : ℝ) ^ i * (t * ρ))

/-- The view as the hidden hop uses it: the points only. -/
def coarse (x : Obs) : HObs := (x.1, (oth x).image Prod.fst)

/-- The view with one colour for all robots, for the factor of a hidden hop. -/
def coarseObs (x : Obs) : Obs := (x.1, .hu, (oth x).image fun a => (a.1, .hu))

/-- `y` is the target of a **hop** of the given kind from the view `x`. -/
def IsHop {sel : Selector} (μ : Factor sel) (ρ : StableRule) (κ : Kind) (x : Obs) (y : P) : Prop :=
  ∃ δ v, ‖v‖ = 1 ∧ y = x.1 + δ • v ∧
    match κ with
    | .line => IsLen (3 / 4) x (SmallHop x) δ ∧ ∀ a ∈ oth x, inner ℝ v (a.1 - x.1) = 0
    | .centre => IsLen (μ.val x) x (SmallHop x) δ ∧ v ∈ sel.dir x
    | .free => IsLen (μ.val x) x (SmallHop x) δ ∧ v ∈ sel.dir x
    | .perp => IsLen (μ.val x) x (SmallHop x) δ ∧
        ∃ a ∈ oth x, IsCentre a.2 ∧ inner ℝ v (a.1 - x.1) = 0
    | .hidden => IsLen (μ.val (coarseObs x)) x (fun δ => SmallHop x δ ∧
        ∀ a ∈ oth x, 128 * δ ≤ ρ.margin (coarse x) ^ 2 * dist x.1 a.1) δ ∧ v ∈ ρ.line (coarse x)

/-! ## The colour table -/

/-- The table for the robots that are neither centre nor in the start phase. -/
def ruleRest (x : Obs) : Col × Option Kind :=
  let own := x.2.1
  if Sees x .cm ∨ Sees x .ce then (own, none)
  else if Sees x .cz then
    if own = .va then
      if ∀ a ∈ oth x, IsHid a.2 → a.2 = .hu ∨ a.2 = .hd ∨ a.2 = .hx then (.zg, none) else (own, none)
    else if own = .zg then
      if ∀ a ∈ oth x, IsHid a.2 → a.2 = .hr ∨ a.2 = .hd ∨ a.2 = .hx then (.zf, none) else (own, none)
    else if own = .hm then (.hx, none)
    else if own = .hu ∨ own = .hr ∨ own = .hd then (.zf, none)
    else (own, none)
  else if h : ∃ j, Sees x (.c j) then
    if own = .vm ∨ own = .hu ∨ own = .hr ∨ own = .hd then (doneCol h.choose, none)
    else if own = doneCol h.choose then (own, none)
    else (.vm, some .perp)
  else
    let back := Sees x .vm ∨ Sees x .va ∨ Sees x .vb
    match own with
    | .nf => if back then (.hu, none)
        else if AllSeen x fun c => c = .nf ∨ c = .nx then (.nx, none) else (own, none)
    | .nx => if back then (.hu, none)
        else if AllSeen x fun c => c = .nx then (.e 0, none) else (own, none)
    | .hr => if back then (.hu, none) else (own, none)
    | .hu => if (¬ ∃ c, IsVis c ∧ Sees x c) ∨ back ∨ Sees x .hm then (own, none)
        else if Sees x .hx then (.hr, none) else (.hm, some .hidden)
    | .hm => if Sees x .hx ∨ Sees x .hm then (.hr, none) else (.hd, none)
    | _ => (own, none)

/-- The table outside the free levels. -/
def ruleMain (x : Obs) : Col × Option Kind :=
  match x.2.1 with
  | .lm => (.de, none)
  | .off =>
      if LineView x then if MayLeave x then (.lm, some .line) else (.off, none)
      else if Sees x .lm then (.off, none) else (.n1, none)
  | .de => if LineView x ∨ Sees x .lm then (.de, none) else (.n1, none)
  | .n1 =>
      if LineView x then if MayLeave x ∧ TwoSeen x then (.lm, some .line) else (.n1, none)
      else if AllSeen x fun c => 1 ≤ startRank c then (.n2, none) else (.n1, none)
  | .n2 =>
      if AllSeen x fun c => 2 ≤ startRank c then
        if FacingView x then (.cm, some .centre) else (.nf, none)
      else (.n2, none)
  | .cm => if FacingView x then (.c 0, none) else (.e 0, none)
  | .c j =>
      if AllSeen x fun c => c = doneCol j then
        if ¬ FacingView x then (.e 0, none)
        else if h : (j : ℕ) + 1 < 5 then (.c ⟨j + 1, h⟩, none) else (.cz, none)
      else (.c j, none)
  | .cz =>
      if AllSeen x fun c => c = .zf ∨ c = .hx then
        if ¬ FacingView x then (.e 0, none) else if Sees x .hx then (.c 0, none) else (.ce, none)
      else (.cz, none)
  | _ => ruleRest x

/-- **The colour table**: the new colour, and the kind of hop, if the robot hops. -/
def rule (x : Obs) : Col × Option Kind :=
  match x.2.1 with
  | .m n => (.d n, none)
  | .d n =>
      if h : (n : ℕ) + 1 < 3 then
        if AllSeen x fun c => freeRank (.d n) ≤ freeRank c then (.e ⟨n + 1, h⟩, none)
        else (.d n, none)
      else (.d n, none)
  | .e n =>
      if (AllSeen x fun c => freeRank (.e n) ≤ freeRank c) ∧ ∀ i, ¬ Sees x (.m i) then
        (.m n, some .free)
      else (.e n, none)
  | .ce => (.ce, none)
  | c => if ¬ IsHopping c ∧ ∃ a ∈ oth x, 0 < freeRank a.2 then (.e 0, none) else ruleMain x

/-- **The program** as a condition on the output `(colour, target)`: the colour of the table; the robot
stays, or makes a hop of the kind of the table.  If no such hop exists (a hidden robot with a
rotational view; it should not occur, `HiddenViewStmt`), the robot takes HR and stays. -/
def Table {sel : Selector} (μ : Factor sel) (ρ : StableRule) (x : Obs) (out : Col × P) : Prop :=
  match (rule x).2 with
  | none => out = ((rule x).1, x.1)
  | some κ => ((∃ y, IsHop μ ρ κ x y) → out.1 = (rule x).1 ∧ IsHop μ ρ κ x out.2) ∧
      ((¬ ∃ y, IsHop μ ρ κ x y) → out = (.hr, x.1))

/-- One program for all teams **agrees with the table**, in the local coordinates of the robot. -/
structure Agrees {sel : Selector} (μ : Factor sel) (ρ : StableRule)
    (u : PlaneUniformProgram axes_mobility_async) (ι : Col ≃ Fin u.c) : Prop where
  init : u.initLight = ι .off
  rule : ∀ (F : Multiset P) (v : LightView Multiplicity.none (Fin u.c) 0) (c : Col),
    v.ownLight = some (ι c) →
      Table μ ρ (v.own, c, Finset.image (fun a : P × Fin u.c => (a.1, ι.symm a.2)) v.othersLights)
        (ι.symm (u.compute F v).2.1, (u.compute F v).2.2)

/-- **The design**: a selector, a generic factor, a stable rule, and one program for all teams that
agrees with the table. -/
structure Design where
  /-- directions of the free hops -/
  sel : Selector
  /-- factor of the lengths -/
  μ : Factor sel
  /-- directions of the hidden hops -/
  ρ : StableRule
  /-- the program -/
  u : PlaneUniformProgram axes_mobility_async
  /-- its colours -/
  ι : Col ≃ Fin u.c
  agrees : Agrees μ ρ u ι

/-- **I, Table: the 34-colour program exists over the model**, for every selector, factor and stable
rule. -/
theorem exists_agrees {sel : Selector} (μ : Factor sel) (ρ : StableRule) :
    ∃ (u : PlaneUniformProgram axes_mobility_async) (ι : Col ≃ Fin u.c), Agrees μ ρ u ι := by
  have tot : ∀ x, ∃ out, Table μ ρ x out := by
    intro x
    unfold Table
    cases h : (rule x).2 with
    | none => exact ⟨_, rfl⟩
    | some κ =>
      by_cases hy : ∃ y, IsHop μ ρ κ x y
      · obtain ⟨y, hy'⟩ := hy
        exact ⟨((rule x).1, y), fun _ => ⟨rfl, hy'⟩, fun hn => absurd ⟨y, hy'⟩ hn⟩
      · exact ⟨_, fun h => absurd h hy, fun _ => rfl⟩
  choose T hT using tot
  let ι : Col ≃ Fin 34 := Fintype.equivFinOfCardEq card_col
  let ob (v : LightView Multiplicity.none (Fin 34) 0) : Obs :=
    (v.own, ι.symm (v.ownLight.getD 0),
      Finset.image (fun a : P × Fin 34 => (a.1, ι.symm a.2)) v.othersLights)
  refine ⟨{ c := 34, init := fun _ => false, initLight := ι .off,
            compute := fun _ v => (fun _ => false, ι (T (ob v)).1, (T (ob v)).2) }, ι, rfl, ?_⟩
  intro F v c h1
  have e : ob v = (v.own, c,
      Finset.image (fun a : P × Fin 34 => (a.1, ι.symm a.2)) v.othersLights) := by
    simp only [ob]
    rw [h1, Option.getD_some, Equiv.symm_apply_apply]
  have h2 := hT (ob v)
  rw [e] at h2
  show Table μ ρ _ (ι.symm (ι (T (ob v)).1), (T (ob v)).2)
  rw [Equiv.symm_apply_apply, e]
  exact h2

/-- The program of a design has 34 colours. -/
theorem Design.colours (d : Design) : d.u.c = 34 := by
  have := Fintype.card_congr d.ι
  rw [card_col, Fintype.card_fin] at this
  exact this.symm

/-! ### The hops of the table exist -/

theorem exists_len {t : ℝ} {x : Obs} {ok : ℝ → Prop} (h : HasOther x)
    (hok : ∀ᶠ δ in nhds (0 : ℝ), ok δ) : ∃ δ, IsLen t x ok δ := by
  obtain ⟨z, hz, hne⟩ := h
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨y, hy, hmin⟩ := (oth x).exists_min_image (fun a => dist x.1 a.1)
    ⟨a, Finset.mem_filter.2 ⟨ha, hne⟩⟩
  have ht : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * (t * dist x.1 y.1)) Filter.atTop
      (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_const (t * dist x.1 y.1)
  have hex := (ht.eventually hok).exists
  exact ⟨_, _, ⟨y, hy, rfl⟩, hmin, Nat.find hex, rfl, Nat.find_spec hex,
    fun m hm => Nat.find_min hex hm⟩

theorem small_eventually (x : Obs) : ∀ᶠ δ in nhds (0 : ℝ), SmallHop x δ := by
  have hd : ∀ a ∈ oth x, 0 < dist x.1 a.1 := fun a ha =>
    dist_pos.2 (Ne.symm (Finset.mem_filter.1 ha).2)
  have key : ∀ (f : ℝ → ℝ), Continuous f → f 0 = 0 → ∀ r > 0, ∀ᶠ δ in nhds (0 : ℝ), f δ ≤ r := by
    intro f hf h0 r hr
    have := hf.tendsto 0
    rw [h0] at this
    exact (this.eventually (gt_mem_nhds hr)).mono fun _ h => le_of_lt h
  refine (Filter.eventually_all_finset _).2 fun a ha => (Filter.eventually_all_finset _).2
    fun w _ => Filter.Eventually.and ?_ ?_
  · exact (Filter.eventually_all_finset _).2 fun z hz =>
      key (fun δ => 128 * (δ * dist x.1 w.1)) (by fun_prop) (by simp) _ (mul_pos (hd a ha) (hd z hz))
  · refine (Filter.eventually_all_finset _).2 fun z _ => (Filter.eventually_all_finset _).2
      fun z' _ => ?_
    by_cases hc : cr x.1 z.1 z'.1 = 0
    · exact Filter.Eventually.of_forall fun _ h => absurd hc h
    · exact (key (fun δ => 128 * (δ * dist x.1 w.1 * dist x.1 z.1)) (by fun_prop) (by simp) _
        (mul_pos (hd a ha) (abs_pos.2 hc))).mono fun _ h _ => h

/-- The hops of the centre and the free hops exist whenever another robot is seen. -/
theorem exists_free_hop {sel : Selector} (μ : Factor sel) (ρ : StableRule) {x : Obs}
    (h : HasOther x) : (∃ y, IsHop μ ρ .free x y) ∧ ∃ y, IsHop μ ρ .centre x y := by
  obtain ⟨δ, hδ⟩ := exists_len (t := μ.val x) h (small_eventually x)
  obtain ⟨v, hv⟩ := sel.nonempty x h
  exact ⟨⟨_, δ, v, sel.unit x v hv, rfl, hδ, hv⟩, ⟨_, δ, v, sel.unit x v hv, rfl, hδ, hv⟩⟩

/-- A unit vector perpendicular to a given one. -/
theorem exists_perp (w : P) (hw : w ≠ 0) :
    ∃ v : P, ‖v‖ = 1 ∧ ∀ z : P, wedge w z = 0 → inner ℝ v z = 0 := by
  let u : P := !₂[-w 1, w 0]
  have hu : u ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : P => x 0) h0
    have h2 := congrArg (fun x : P => x 1) h0
    apply hw
    ext i
    fin_cases i
    · simpa [u] using h2
    · simpa [u] using h1
  refine ⟨‖u‖⁻¹ • u, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)],
    fun z hz => ?_⟩
  rw [inner_smul_left]
  have : inner ℝ u z = 0 := by
    simp only [wedge] at hz
    simp only [u, PiLp.inner_apply, Fin.sum_univ_two]
    simp
    linarith
  rw [this, mul_zero]

/-- The hop off a line exists for every view on a line that shows another robot. -/
theorem exists_line_hop {sel : Selector} (μ : Factor sel) (ρ : StableRule) {x : Obs}
    (h : HasOther x) (hl : LineView x) : ∃ y, IsHop μ ρ .line x y := by
  obtain ⟨δ, hδ⟩ := exists_len (t := 3 / 4) h (small_eventually x)
  obtain ⟨z, hz, hne⟩ := h
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨v, hv, hp⟩ := exists_perp (a.1 - x.1) (sub_ne_zero.2 hne)
  exact ⟨_, δ, v, hv, rfl, hδ, fun b hb => hp _ (hl a (Finset.mem_filter.2 ⟨ha, hne⟩) b hb)⟩

/-- The perpendicular hop exists whenever a centre is seen. -/
theorem exists_perp_hop {sel : Selector} (μ : Factor sel) (ρ : StableRule) {x : Obs}
    (h : ∃ a ∈ oth x, IsCentre a.2) : ∃ y, IsHop μ ρ .perp x y := by
  obtain ⟨a, ha, hc⟩ := h
  have hne := (Finset.mem_filter.1 ha).2
  obtain ⟨δ, hδ⟩ := exists_len (t := μ.val x)
    ⟨a.1, Finset.mem_image_of_mem _ (Finset.mem_filter.1 ha).1, hne⟩ (small_eventually x)
  obtain ⟨v, hv, hp⟩ := exists_perp (a.1 - x.1) (sub_ne_zero.2 hne)
  exact ⟨_, δ, v, hv, rfl, hδ, a, ha, hc, hp _ (by simp only [wedge]; ring)⟩

/-- The hidden hop exists, and is a real hop, unless the view is on a line or rotational. -/
theorem exists_hidden_hop {sel : Selector} (μ : Factor sel) (ρ : StableRule) {x : Obs}
    (hl : ¬ LineView x) (hr : ¬ Rotational (coarse x)) : ∃ y, IsHop μ ρ .hidden x y := by
  unfold LineView at hl
  push Not at hl
  obtain ⟨a, ha, b, hb, hc⟩ := hl
  have mem : ∀ a ∈ oth x, a.1 ∈ (coarse x).2 := fun a ha => Finset.mem_image.2 ⟨a, ha, rfl⟩
  obtain ⟨hm, v, hv⟩ := ρ.pos (coarse x) ⟨_, mem a ha, _, mem b hb, hc⟩ hr
  have hne := (Finset.mem_filter.1 ha).2
  have hev : ∀ᶠ δ in nhds (0 : ℝ), ∀ a ∈ oth x,
      128 * δ ≤ ρ.margin (coarse x) ^ 2 * dist x.1 a.1 := by
    refine (Filter.eventually_all_finset _).2 fun z hz => ?_
    have hf : Continuous fun δ : ℝ => 128 * δ := by fun_prop
    have h0 := hf.tendsto 0
    simp only [mul_zero] at h0
    exact (h0.eventually (gt_mem_nhds (mul_pos (pow_pos hm 2)
      (dist_pos.2 (Ne.symm (Finset.mem_filter.1 hz).2))))).mono fun _ h => le_of_lt h
  obtain ⟨δ, hδ⟩ := exists_len (t := μ.val (coarseObs x))
    ⟨a.1, Finset.mem_image_of_mem _ (Finset.mem_filter.1 ha).1, hne⟩ ((small_eventually x).and hev)
  exact ⟨_, δ, v, ρ.unit _ v hv, rfl, hδ, hv⟩

/-! ## One level -/

section Level

variable {k : ℕ}

/-- Between `s` and `s'` robot `z`, which does not see the stuck centre `c` in `s`, made a real hop, or a
part of one, along a line of the stable rule for its view in `s`, by at most the square of the margin
times `1/128` of every distance to another robot. -/
def StableHop (ρ : StableRule) (s s' : Config k) (c z : Fin k) : Prop :=
  ¬ SeesOpaque s z c ∧ ∃ v ∈ ρ.line (hview s z), ∃ δ > 0, s' z = s z + δ • v ∧
    ∀ j, j ≠ z → 128 * δ ≤ ρ.margin (hview s z) ^ 2 * dist (s z) (s j)

/-- **The new condition on one level**, in place of `SteeringForced.LevelStep`: `s` are the positions at
its beginning, `s'` those at a later moment of it.  Robots are at distinct points, no new blocking
arises, and if `c` is balanced in `s`, then the first case is only that `c` is strictly between no two robots
in `s'`; it says nothing about whether `c` left its place, or
`c` is at its place and every robot stands still, or sees `c` and moved perpendicular to its line to `c`, or
does not see `c` and made a `StableHop`. -/
structure StableLevel (ρ : StableRule) (s s' : Config k) : Prop where
  inj : Function.Injective s'
  block : NoNewBlock s s'
  centre : ∀ c, Balanced s c → (∀ i j, ¬ Sbtw ℝ (s' i) (s' c) (s' j)) ∨
    (s' c = s c ∧ ∀ i, s' i = s i ∨ (SeesOpaque s i c ∧ PerpHop s s' c i) ∨ StableHop ρ s s' c i)

/-- From time `T₀` on the run is cut into levels, level `h` from `T h` to `T (h + 1)`; each obeys
`StableLevel`, and a robot that is balanced at its beginning does not leave its place and come back within
the level. -/
def StableLevels (ρ : StableRule) (pos : ℕ → Config k) (T₀ : ℕ) (T : ℕ → ℕ) : Prop :=
  T 0 = T₀ ∧ (∀ t ≥ T₀, ∃ h, T h ≤ t ∧ t ≤ T (h + 1)) ∧ (∀ h, T h ≤ T (h + 1)) ∧
    (∀ h t, T h ≤ t → t ≤ T (h + 1) → StableLevel ρ (pos (T h)) (pos t)) ∧
    ∀ h u t c, T h ≤ u → u ≤ t → t ≤ T (h + 1) → Balanced (pos (T h)) c →
      pos t c = pos (T h) c → pos u c = pos (T h) c

/-- **The two hops of an opposite pair do not cancel its displacement** (the core of C).  `S` is the
displacement, `v`, `w` the two directions with margins `m`, `m'`, both clear of `S`; `d` is the least
distance, and the margin bound is used with `η = ‖S‖ / d`.  The lengths are used with the constant `2` only; the
rule gives `128`, so the least distances of the two robots may differ a little. -/
theorem stable_pair {v w S : P} {a b m m' d : ℝ} (hS : 0 < ‖S‖) (hm : 0 < m) (hm' : 0 < m')
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d) (la : 2 * a ≤ m ^ 2 * d) (lb : 2 * b ≤ m' ^ 2 * d)
    (cv : m * ‖S‖ ≤ |wedge v S|) (cw : m' * ‖S‖ ≤ |wedge w S|)
    (st : min m m' * |wedge v w| ≤ ‖S‖ / d) : a • v + b • w ≠ -S := by
  intro e
  have hSe : S = -(a • v + b • w) := by rw [e, neg_neg]
  have e1 : |wedge v S| = b * |wedge v w| := by
    have : wedge v S = -(b * wedge v w) := by rw [hSe]; simp [wedge]; ring
    rw [this, abs_neg, abs_mul, abs_of_nonneg hb]
  have e2 : |wedge w S| = a * |wedge v w| := by
    have : wedge w S = a * wedge v w := by rw [hSe]; simp [wedge]; ring
    rw [this, abs_mul, abs_of_nonneg ha]
  rw [e1] at cv
  rw [e2] at cw
  rw [le_div_iff₀ hd] at st
  have W := abs_nonneg (wedge v w)
  rcases le_total m m' with h | h
  · rw [min_eq_left h] at st
    have h1 : m * (m' * ‖S‖) ≤ a * (m * |wedge v w|) := by nlinarith
    have h2 : 2 * (a * (m * |wedge v w|)) ≤ m ^ 2 * ‖S‖ := by
      calc 2 * (a * (m * |wedge v w|)) = (2 * a) * (m * |wedge v w|) := by ring
        _ ≤ (m ^ 2 * d) * (m * |wedge v w|) := mul_le_mul_of_nonneg_right la (by positivity)
        _ = m ^ 2 * (m * |wedge v w| * d) := by ring
        _ ≤ m ^ 2 * ‖S‖ := mul_le_mul_of_nonneg_left st (by positivity)
    have h3 : m ^ 2 * ‖S‖ ≤ m * (m' * ‖S‖) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hm.le) hS.le
      nlinarith
    have h4 : 0 < m * (m' * ‖S‖) := by positivity
    linarith
  · rw [min_eq_right h] at st
    have h1 : m' * (m * ‖S‖) ≤ b * (m' * |wedge v w|) := by nlinarith
    have h2 : 2 * (b * (m' * |wedge v w|)) ≤ m' ^ 2 * ‖S‖ := by
      calc 2 * (b * (m' * |wedge v w|)) = (2 * b) * (m' * |wedge v w|) := by ring
        _ ≤ (m' ^ 2 * d) * (m' * |wedge v w|) := mul_le_mul_of_nonneg_right lb (by positivity)
        _ = m' ^ 2 * (m' * |wedge v w| * d) := by ring
        _ ≤ m' ^ 2 * ‖S‖ := mul_le_mul_of_nonneg_left st (by positivity)
    have h3 : m' ^ 2 * ‖S‖ ≤ m' * (m * ‖S‖) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hm'.le) hS.le
      nlinarith
    have h4 : 0 < m' * (m * ‖S‖) := by positivity
    linarith

/-- In a level a robot about which the team becomes symmetric is at its place. -/
theorem StableLevel.fix {ρ : StableRule} {s s' : Config k} (hk : 2 ≤ k) (H : StableLevel ρ s s')
    {c : Fin k} (h : HalfTurnAbout s' c) : Balanced s c ∧ s' c = s c := by
  obtain ⟨σ, hσ, hb⟩ := balanced_of_halfTurn H.inj H.block h
  refine ⟨⟨σ, hb⟩, ?_⟩
  rcases H.centre c ⟨σ, hb⟩ with h1 | h1
  · have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
    obtain ⟨i, hi⟩ := exists_ne c
    refine absurd (sbtw_iff_opp.2 ⟨H.inj.ne hi, 1, one_pos, ?_⟩) (h1 i (σ i))
    rw [hσ, pointReflection_eq]; module
  · exact h1.1

end Level

/-! ## The properties of one run -/

section Run

variable {k : ℕ} {alg : PlaneAlgo axes_mobility_async k}

/-- The colour of robot `i` at time `t`. -/
def colAt (ι : Col ≃ Fin alg.c) (r : PlaneMobilityRun axes_mobility_async alg) (t : ℕ) (i : Fin k) :
    Col := ι.symm ((r.state t).conf i).1.2

/-- Up to time `t`, **no live pair is steered**: whenever the team is symmetric about a robot `c` and
two non-faulty robots are opposite with respect to `c`, then `c` has not moved so far, the start was
symmetric about `c`, and the two were opposite at the start.  (`SteeringForced.NoSteering` asks this for
all pairs; that fails, harmlessly, for three robots on a line of which one end cannot move.) -/
def NoLiveSteering (r : PlaneMobilityRun axes_mobility_async alg) (t : ℕ) : Prop :=
  ∀ c a b, a ≠ c → a ∉ r.data.faulty → b ∉ r.data.faulty → HalfTurnAbout (r.posAt t) c →
    r.posAt t b = Equiv.pointReflection (r.posAt t c) (r.posAt t a) →
    (∀ u ≤ t, r.posAt u c = r.posAt 0 c) ∧ HalfTurnAbout (r.posAt 0) c ∧
      r.posAt 0 b = Equiv.pointReflection (r.posAt 0 c) (r.posAt 0 a)

/-- At time `T` the run has **stopped**: all robots stand still from then on, and either there is a
centre with colour CE or all robots have ended the last free level. -/
def Stopped (ι : Col ≃ Fin alg.c) (r : PlaneMobilityRun axes_mobility_async alg) (T : ℕ) : Prop :=
  (∀ t ≥ T, r.posAt t = r.posAt T) ∧ ((∃ c, colAt ι r T c = .ce) ∨ ∀ i, colAt ι r T i = .d 2)

/-- From time `T₀` on the team is **off the line**: at `T₀` no robot is beyond the start phase (OFF, DE, N1,
N2), so no hop of the centre or of a level has begun; from then on the team is never on one line, and no
robot shows LM. -/
def OffLine (ι : Col ≃ Fin alg.c) (r : PlaneMobilityRun axes_mobility_async alg) (T₀ : ℕ) : Prop :=
  (∀ i, startRank (colAt ι r T₀ i) ≤ 2) ∧
    ∀ t ≥ T₀, NonLinear (r.posAt t) ∧ ∀ i, colAt ι r t i ≠ .lm

/-- **No mirrored live pair about a dead robot** in an admitted run without steering: at a time when the
team is symmetric about an immobile robot `c`, no two non-faulty robots are opposite. -/
theorem NoLiveSteering.no_mirrored_pair {r : PlaneMobilityRun axes_mobility_async alg}
    {c₀ : Configuration (PlaneAlgo.system axes_mobility_async alg)
      (planeState axes_mobility_async.memory)}
    (hr : MobilityAdmitted parts_mobility_async axes_mobility_async c₀ r) {t : ℕ}
    (h : NoLiveSteering r t) {c a b : Fin k} (hc : r.data.Immobile t c)
    (hs : HalfTurnAbout (r.posAt t) c) (hac : a ≠ c) (ha : a ∉ r.data.faulty)
    (hb : b ∉ r.data.faulty) :
    r.posAt t b ≠ Equiv.pointReflection (r.posAt t c) (r.posAt t a) := by
  intro e
  obtain ⟨h1, h2, h3⟩ := h c a b hac ha hb hs e
  exact hr.2.2.2.1 ⟨c, (neverMoves_iff r c).2 ⟨hc.1, fun u hu => h1 u (hu.trans hc.2)⟩,
    .inr (.inr (.inl ⟨h2, a, b, hac, ha, hb, h3⟩))⟩

end Run

/-- The property `Q` holds **in all admitted runs of the design**, for two or more robots at distinct
points, with all fault sets, times of faults, frames and ASYNC schedules of the model; `MobilityAdmitted`
excludes exactly the runs of `MobilityExcluded`. -/
def Design.InRuns (d : Design) (Q : ∀ {k : ℕ} {F : Multiset P},
    PlaneMobilityRun axes_mobility_async ((d.u.run k).at F) → Prop) : Prop :=
  ∀ k, 2 ≤ k → ∀ w : PlaneInstance k, Function.Injective w.start →
    ∀ r : PlaneMobilityRun axes_mobility_async ((d.u.run k).at w.pattern),
      MobilityAdmitted parts_mobility_async axes_mobility_async
        (PlaneInstance.initialConf axes_mobility_async ((d.u.run k).at w.pattern) rfl w) r → Q r

/-! ## The obligations -/

/-- **B, HiddenView** (OPEN): if `c` is balanced, the team is not on one line, and `z` does not see `c`,
then the points `z` sees have no rotational symmetry about `z`, and no mirror whose normal is the line
from `z` to `c`. -/
def HiddenViewStmt : Prop :=
  ∀ (k : ℕ) (s : Config k) (c z : Fin k), Function.Injective s → NonLinear s →
    Balanced s c → ¬ SeesOpaque s z c →
      ¬ Rotational (hview s z) ∧ ¬ MirrorNormal (hview s z) (s c - s z)

/-- **C, StableSafe** (OPEN), given B: in a level with the new condition, a team that becomes symmetric
about a robot has only pairs that were opposite at the beginning of the level. -/
def StableSafeStmt : Prop :=
  HiddenViewStmt → ∀ (ρ : StableRule) (k : ℕ) (s s' : Config k) (c : Fin k), 3 ≤ k →
    Function.Injective s → NonLinear s → StableLevel ρ s s' → HalfTurnAbout s' c → PairsFrom s s' c

/-- **D, LinePhase** (OPEN), for one design.  In every admitted run there is a time `T₀`, not after
`C k + C` epochs, up to which no two robots meet and no live pair is steered, and from which on the team
is off the line; a team of two robots then stands still. -/
def Design.LinePhase (d : Design) : Prop :=
  ∃ C : ℕ, d.InRuns fun {k _} r => ∃ T₀,
    (∀ T, PlaneMobilityRun.EpochsOn r Set.univ (C * k + C) 0 T → T₀ ≤ T) ∧
    (∀ t ≤ T₀, Function.Injective (r.posAt t) ∧ NoLiveSteering r t) ∧
    (3 ≤ k → OffLine (alg := (d.u.run k).at _) d.ι r T₀) ∧
    (k = 2 → ∀ t ≥ T₀, r.posAt t = r.posAt T₀)

/-- **E, Waiting** (OPEN), for one design: once the team is off the line, the run is cut into levels that
obey the new condition.  This contains that every hop of a round uses a Look at its beginning. -/
def Design.Waiting (d : Design) : Prop :=
  d.InRuns fun {k _} r => 3 ≤ k → ∀ T₀, OffLine (alg := (d.u.run k).at _) d.ι r T₀ →
    ∃ T, StableLevels d.ρ r.posAt T₀ T

/-- **F, CentreSpread** (OPEN), for one design: if the run stops with a stuck centre and no live pair was
ever steered, the non-faulty robots see each other. -/
def Design.CentreSpread (d : Design) : Prop :=
  d.InRuns fun {k _} r => 3 ≤ k → (∀ t, NoLiveSteering r t) → ∀ T,
    Stopped (alg := (d.u.run k).at _) d.ι r T → (∃ c, colAt (alg := (d.u.run k).at _) d.ι r T c = .ce) →
      SeeEachOtherOn (correctSet r.data) (r.posAt T)

/-- **G, FreeSpread** (OPEN), for one design: if the run stops after the free levels and no live pair was
ever steered, the non-faulty robots see each other. -/
def Design.FreeSpread (d : Design) : Prop :=
  d.InRuns fun {k _} r => 3 ≤ k → (∀ t, NoLiveSteering r t) → ∀ T,
    Stopped (alg := (d.u.run k).at _) d.ι r T → (∀ i, colAt (alg := (d.u.run k).at _) d.ι r T i = .d 2) →
      SeeEachOtherOn (correctSet r.data) (r.posAt T)

/-- **H, Epochs** (OPEN), for one design: a run that is off the line from `T₀` on and is cut into levels
has stopped after `C k + C` more epochs. -/
def Design.Epochs (d : Design) : Prop :=
  ∃ C : ℕ, d.InRuns fun {k _} r => 3 ≤ k → ∀ T₀ T, OffLine (alg := (d.u.run k).at _) d.ι r T₀ →
    StableLevels d.ρ r.posAt T₀ T → ∀ t, PlaneMobilityRun.EpochsOn r Set.univ (C * k + C) T₀ t →
      Stopped (alg := (d.u.run k).at _) d.ι r t

/-- **D** for every design. -/
def LinePhaseStmt : Prop := ∀ d : Design, d.LinePhase
/-- **E** for every design. -/
def WaitingStmt : Prop := ∀ d : Design, d.Waiting
/-- **F** for every design. -/
def CentreSpreadStmt : Prop := ∀ d : Design, d.CentreSpread
/-- **G** for every design. -/
def FreeSpreadStmt : Prop := ∀ d : Design, d.FreeSpread
/-- **H** for every design. -/
def EpochsStmt : Prop := ∀ d : Design, d.Epochs

/-! ## The assembly -/

section Assembly

variable {k : ℕ} {alg : PlaneAlgo axes_mobility_async k}

/-- **No live pair is ever steered**, from C, D and the levels. -/
theorem noLiveSteering_of_levels (hk : 3 ≤ k) {ρ : StableRule} (hB : HiddenViewStmt)
    (hC : StableSafeStmt) {r : PlaneMobilityRun axes_mobility_async alg} {T₀ : ℕ} {T : ℕ → ℕ}
    (H : StableLevels ρ r.posAt T₀ T) (hN : ∀ t ≥ T₀, NonLinear (r.posAt t))
    (h0 : ∀ t ≤ T₀, NoLiveSteering r t) (t : ℕ) : NoLiveSteering r t := by
  obtain ⟨hT0, hcov, hT, hL, hR⟩ := H
  have ge : ∀ h, T₀ ≤ T h := fun h => by
    induction h with
    | zero => exact hT0.ge
    | succ h ih => exact ih.trans (hT h)
  have inj : ∀ h, Function.Injective (r.posAt (T h)) := fun h => (hL h _ le_rfl (hT h)).inj
  have step : ∀ h t, T h ≤ t → t ≤ T (h + 1) → NoLiveSteering r (T h) → NoLiveSteering r t := by
    intro h t h1 h2 ih c a b hac ha hb hs e
    have L := hL h t h1 h2
    obtain ⟨hbal, hfix⟩ := L.fix (by omega) hs
    have hp := hC hB ρ k _ _ c hk (inj h) (hN _ (ge h)) L hs
    obtain ⟨g1, g2, g3⟩ := ih c a b hac ha hb (hp.halfTurn hs) (hp a b e)
    refine ⟨fun u hu => ?_, g2, g3⟩
    rcases le_total u (T h) with h3 | h3
    · exact g1 u h3
    · exact (hR h u t c h3 hu h2 hbal hfix).trans (g1 _ le_rfl)
  have base : ∀ h, NoLiveSteering r (T h) := fun h => by
    induction h with
    | zero => rw [hT0]; exact h0 _ le_rfl
    | succ h ih => exact step h _ (hT h) le_rfl ih
  rcases le_total t T₀ with h | h
  · exact h0 t h
  · obtain ⟨n, h1, h2⟩ := hcov t h
    exact step n t h1 h2 (base n)

theorem epochsOn_split {r : PlaneMobilityRun axes_mobility_async alg} {C : Set (Fin k)} :
    ∀ {m n s t : ℕ}, r.EpochsOn C (m + n) s t → ∃ u, r.EpochsOn C m s u ∧ r.EpochsOn C n u t
  | 0, n, s, t, h => ⟨s, le_rfl, by rwa [Nat.zero_add] at h⟩
  | m + 1, n, s, t, h => by
    rw [Nat.add_right_comm] at h
    obtain ⟨v, hv, h'⟩ := h
    obtain ⟨u, h1, h2⟩ := epochsOn_split h'
    exact ⟨u, ⟨v, hv, h1⟩, h2⟩

theorem epochsOn_early {r : PlaneMobilityRun axes_mobility_async alg} {C : Set (Fin k)} {m s s' t : ℕ}
    (hs : s' ≤ s) (h : r.EpochsOn C m s t) : r.EpochsOn C m s' t := by
  cases m with
  | zero => exact hs.trans h
  | succ m =>
    obtain ⟨u, ⟨h1, h2⟩, h3⟩ := h
    refine ⟨u, ⟨hs.trans h1, fun i hi => (h2 i hi).imp id ?_⟩, h3⟩
    rintro ⟨a, b, h4, h5⟩
    exact ⟨a, b, hs.trans h4, h5⟩

/-- Two robots at distinct points see each other. -/
theorem sees_two {s : Config 2} (S : Finset (Fin 2)) : SeeEachOtherOn S s := by
  intro i _ j _ hij l hl hl'
  exfalso
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all

/-- **Assembly for one design**: from B to H, every admitted run meets the goal of the model from every
time by which `C k + C` epochs have been completed, with one constant `C`. -/
theorem Design.goal (d : Design) (hB : HiddenViewStmt) (hC : StableSafeStmt) (hD : d.LinePhase)
    (hE : d.Waiting) (hF : d.CentreSpread) (hG : d.FreeSpread) (hH : d.Epochs) :
    ∃ C : ℕ, d.InRuns fun {k _} r => ∀ T, PlaneMobilityRun.EpochsOn r Set.univ (C * k + C) 0 T →
      MobilityGoalFrom r T := by
  obtain ⟨C₁, hD⟩ := hD
  obtain ⟨C₂, hH⟩ := hH
  refine ⟨C₁ + C₂, fun k hk w hw r hr T hT => ?_⟩
  obtain ⟨T₀, g1, g2, g3, g4⟩ := hD k hk w hw r hr
  have hT' : PlaneMobilityRun.EpochsOn r Set.univ ((C₁ * k + C₁) + (C₂ * k + C₂)) 0 T := by
    have : (C₁ + C₂) * k + (C₁ + C₂) = (C₁ * k + C₁) + (C₂ * k + C₂) := by ring
    rwa [this] at hT
  obtain ⟨U, hU1, hU2⟩ := epochsOn_split hT'
  have hU : T₀ ≤ U := g1 U hU1
  have hE2 := epochsOn_early hU hU2
  have hle : ∀ {m s t : ℕ}, PlaneMobilityRun.EpochsOn r Set.univ m s t → s ≤ t := by
    intro m
    induction m with
    | zero => exact fun h => h
    | succ m ih => rintro s t ⟨u, h1, h2⟩; exact h1.1.trans (ih h2)
  have hTT : T₀ ≤ T := hle hE2
  -- it suffices to know: distinct points, stillness from `T` on, sight at `T`
  have fin : (∀ t, Function.Injective (r.posAt t)) → (∀ t ≥ T, r.posAt t = r.posAt T) →
      SeeEachOtherOn (correctSet r.data) (r.posAt T) → MobilityGoalFrom r T := fun a b c =>
    ⟨fun t i _ j hij => (a t).ne hij, fun i _ t ht => congrFun (b t ht) i,
      fun t ht => by rw [b t ht]; exact c⟩
  rcases Nat.lt_or_ge 2 k with h3 | h3
  · obtain ⟨τ, hτ⟩ := hE k hk w hw r hr h3 T₀ (g3 h3)
    have hst := hH k hk w hw r hr h3 T₀ τ (g3 h3) hτ T hE2
    have hns := noLiveSteering_of_levels h3 hB hC hτ (fun t ht => ((g3 h3).2 t ht).1)
      fun t ht => (g2 t ht).2
    refine fin (fun t => ?_) hst.1 ?_
    · rcases le_total t T₀ with h | h
      · exact (g2 t h).1
      · obtain ⟨n, h1, h2⟩ := hτ.2.1 t h
        exact (hτ.2.2.2.1 n t h1 h2).inj
    · rcases hst.2 with h | h
      · exact hF k hk w hw r hr h3 hns T hst h
      · exact hG k hk w hw r hr h3 hns T hst h
  · obtain rfl : k = 2 := by omega
    have still := g4 rfl
    refine fin (fun t => ?_) (fun t ht => (still t (hTT.trans ht)).trans (still T hTT).symm)
      (sees_two _)
    rcases le_total t T₀ with h | h
    · exact (g2 t h).1
    · rw [still t h]; exact (g2 T₀ le_rfl).1

/-- The program of a design as an algorithm of the model. -/
def Design.algo (d : Design) : model_mobility_async.Algo :=
  ⟨d.u, parts_mobility_async.uniform_admissible axes_mobility_async goal_mobility_async rfl d.u⟩

/-- **Assembly for one design, the row**: from B to H for the design, the row of [Pramanick2026Mutual]
Theorem 1 at the model of the row. -/
theorem Design.row (d : Design) (hB : HiddenViewStmt) (hC : StableSafeStmt) (hD : d.LinePhase)
    (hE : d.Waiting) (hF : d.CentreSpread) (hG : d.FreeSpread) (hH : d.Epochs) :
    Claims.mutual_visibility.obligation_Pramanick2026Mutual_mobility_async_0
      model_mobility_async rfl := by
  obtain ⟨C, hg⟩ := d.goal hB hC hD hE hF hG hH
  have main : ∀ w : model_mobility_async.World,
      model_mobility_async.admits d.algo w ∧ model_mobility_async.coloursAt d.algo w ≤ 35 ∧
      model_mobility_async.Solves d.algo w ∧ model_mobility_async.timeBounded d.algo w ∧
      model_mobility_async.time d.algo w ≤ C * model_mobility_async.size w + C := by
    rintro ⟨⟨k, inst⟩, hwf⟩
    have hT : TeamOk goal_mobility_async.team k := hwf.1
    have hinj : Function.Injective inst.start := hwf.2.2.1
    have hrun : Compose.uniformRun axes_mobility_async goal_mobility_async readings_mobility_async
        (parts_mobility_async.admitsIdle axes_mobility_async goal_mobility_async rfl)
        d.algo () k = ⟨k, d.u.run k, d.algo.2 k hT⟩ := by
      unfold Compose.uniformRun; exact dite_eq_left hT
    have htb : (mobilityEvents parts_mobility_async axes_mobility_async).timeBound k
        (d.u.run k) ⟨k, inst⟩ (C * k + C) := fun _ r hadm T hE => hg k hT inst hinj r hadm T hE
    have hsz : (Finset.univ.image inst.start).card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show (Compose.modelOf axes_mobility_async goal_mobility_async readings_mobility_async).admits
        (Compose.uniformRun axes_mobility_async goal_mobility_async readings_mobility_async
          (parts_mobility_async.admitsIdle axes_mobility_async goal_mobility_async rfl)
          d.algo () k) ⟨⟨k, inst⟩, hwf⟩
      rw [hrun]
      rfl
    · show readings_mobility_async.colours
        (Compose.uniformRun axes_mobility_async goal_mobility_async readings_mobility_async
          (parts_mobility_async.admitsIdle axes_mobility_async goal_mobility_async rfl)
          d.algo () k).2.1.c ≤ 35
      rw [hrun]
      show d.u.c ≤ 35
      rw [d.colours]
      norm_num
    · show (Compose.modelOf axes_mobility_async goal_mobility_async readings_mobility_async).Solves
        (Compose.uniformRun axes_mobility_async goal_mobility_async readings_mobility_async
          (parts_mobility_async.admitsIdle axes_mobility_async goal_mobility_async rfl)
          d.algo () k) ⟨⟨k, inst⟩, hwf⟩
      rw [hrun]
      refine ⟨rfl, ?_⟩
      simp only [readings_mobility_async_events, ↓reduceIte]
      intro _ r hadm
      obtain ⟨T, hE⟩ := exists_epochs r hadm.2.2.2.2 (C * k + C) 0
      exact ⟨T, hg k hT inst hinj r hadm T hE⟩
    · show (Compose.modelOf axes_mobility_async goal_mobility_async
          readings_mobility_async).timeBounded
        (Compose.uniformRun axes_mobility_async goal_mobility_async readings_mobility_async
          (parts_mobility_async.admitsIdle axes_mobility_async goal_mobility_async rfl)
          d.algo () k) ⟨⟨k, inst⟩, hwf⟩
      rw [hrun]
      dsimp only [Compose.modelOf]
      rw [ite_eq_left readings_mobility_async_events]
      exact ⟨C * k + C, htb⟩
    · show (Compose.modelOf axes_mobility_async goal_mobility_async readings_mobility_async).time
        (Compose.uniformRun axes_mobility_async goal_mobility_async readings_mobility_async
          (parts_mobility_async.admitsIdle axes_mobility_async goal_mobility_async rfl)
          d.algo () k) ⟨⟨k, inst⟩, hwf⟩ ≤ C * (Finset.univ.image inst.start).card + C
      rw [hrun, hsz]
      dsimp only [Compose.modelOf]
      rw [ite_eq_left readings_mobility_async_events]
      exact Shared.leastBound_le_of htb
  exact ⟨d.algo, C, ⟨mobility_async_pairWorld, (main _).1, trivial⟩, fun w _ => (main w).2.1, trivial,
    ⟨⟨C, fun w _ => (main w).2.2.2.2⟩, fun w _ => (main w).2.2.2.1⟩, fun w _ => (main w).2.2.1⟩

/-- **A design exists**: a selector, a generic factor, a stable rule, and one program with 34 colours for
all teams that agrees with the table.  So C to H are not statements about an empty type. -/
theorem exists_design : Nonempty Design := by
  obtain ⟨ρ⟩ := stableDirStmt
  obtain ⟨sel⟩ := exists_selector
  obtain ⟨μ⟩ := exists_factor sel
  obtain ⟨u, ι, h⟩ := exists_agrees μ ρ
  exact ⟨⟨sel, μ, ρ, u, ι, h⟩⟩

/-- **The assembly**: the seven open statements B to H give the row of [Pramanick2026Mutual] Theorem 1 at
its model, by our own program (A and I are proved: `stableDirStmt`, `exists_agrees`). -/
theorem row_of_stmts (hB : HiddenViewStmt) (hC : StableSafeStmt) (hD : LinePhaseStmt) (hE : WaitingStmt) (hF : CentreSpreadStmt) (hG : FreeSpreadStmt)
    (hH : EpochsStmt) :
    Claims.mutual_visibility.obligation_Pramanick2026Mutual_mobility_async_0
      model_mobility_async rfl := by
  obtain ⟨d⟩ := exists_design
  exact d.row hB hC (hD d) (hE d) (hF d) (hG d) (hH d)

end Assembly

end

end MobilityMatters.Survey.MutualVisibility.MobilityAsync.HiddenRuleDesign
