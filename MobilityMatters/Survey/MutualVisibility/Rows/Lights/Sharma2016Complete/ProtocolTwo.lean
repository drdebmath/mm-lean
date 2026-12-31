module

public import MobilityMatters.Survey.MutualVisibility.Models.Lights
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Survey.MutualVisibility.Shared.GenericTargets
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.SetTheory.Cardinal.Arithmetic

@[expose] public section

/-!
# A constant-epoch rigid SSYNC protocol with lights: our own program (hub task #7005)

**Status: PROVED.**  `solver_exists` has exactly the statement of the open stub
`Solver.twelve_colour_solver_exists` (task #1918) and is proved here without an open hypothesis:
5 colours (at most 12 are allowed) and at most 4 epochs, for every team of at least two robots.
No survey row is booked by this file.

**This is our own program, not the printed one.**  [Sharma2016Complete] states the result as
Theorem 5 p. 344 (Theorem 1 p. 329); the rules of its Section 4 (p. 343) are omitted there "due to
space constraints".  The rules below share the idea "corners first, then the interior" with the
source, and nothing else is claimed about the source.  The five colours, the four epochs and the
target function are ours.

## The program (`rule`, `prog`, `algo`)

* `start`, all seen robots on one line: a robot strictly between two others leaves the line on
  the perpendicular and stays `start`; every other robot stays.
* `start`, a corner of what it sees: one small move into the open triangle that its angle cuts
  off, off all its lines of sight; colour `corner1`.
* `start`, otherwise: stay, colour `mid`.
* `corner1` that sees no `start`: stay, colour `corner2`.
* `mid` that sees a `corner2`: move to the target `τ`, colour `fin`.
* everything else: stay, keep the colour.

Epoch 1 breaks a line, epoch 2 removes `start`, epoch 3 removes `corner1`, epoch 4 removes `mid`.

**Limit: the target function `τ` is not computable.**  It is chosen by a transfinite recursion
over all pairs (view, own point) with the axiom of choice, so that the targets of all views in all
frames that show the same anchors are in general position (`Good`, `generic`).  The uniform model
`model_lights` puts no computability condition on a program, so this is a legal program of the
model; it is not a program one can run.  As in the model, moves are rigid, the scheduler is SSYNC
and fair, and collisions are read at the ends of rounds.  Only 5 colours and 4 epochs are claimed
for this program, not for the printed one.

The geometry that does not mention the program (clearances, frames, views, `generic`,
`threeCorners`) is in `Shared/GenericTargets.lean`, with unchanged names (hub task #1845).

## The ten steps, each a named `Prop`, and their proofs

| step | named `Prop` | proof | status |
|---|---|---|---|
| O1 targets in general position | `GenericStmt` | `generic` | PROVED |
| O2 a corner can move | `CornerExistsStmt` | `cornerExists` | PROVED |
| O3 a planar set has three corners | `ThreeCornersStmt` | `threeCorners` | PROVED |
| O4 one round on a line | `LineStepStmt` | `lineStep` | PROVED |
| O5 a robot inside a line leaves it | `LineMoveStmt` | `lineMove` | PROVED |
| O6 no collision in a planar round | `PlaneInjStmt` | `planeInj` | PROVED |
| O7 anchors stay corners | `PlaneHullStmt` | `planeHull` | PROVED |
| O8 sight of the anchors is kept | `PlaneSightStmt` | `planeSight` | PROVED |
| O9 targets have different own points | `PlaneBaseStmt` | `planeBase` | PROVED |
| O10 no robot hides another at the end | `SettledStmt` | `settled` | PROVED |

* `Obligations`: O2 to O10 as one structure; `obligations` proves it.
* `solver_of_design`: the assembly.  Its only hypotheses are `GenericStmt` (O1) and `Obligations`
  (O2 to O10).  PROVED.
* `solver_exists`: the assembly applied to `generic` and `obligations`.  PROVED, no hypothesis.

**List of the remaining proof tasks: none.**

## Tests of the executable copy (made before the proofs; not part of the proof)

An executable copy of the rules, with a pseudo-random target in place of `τ`, was searched over
every activated subset and every reachable state for 18 starts of 3 to 6 robots, without a
failure; the start of six unevenly spaced robots on a line did not finish in the time given and
has no result for the 5-colour rules.  With 9 directed schedulers and up to 12 robots, 1098 runs
(about 122 starts) had no failure and took at most 4 epochs.  Three weakened variants failed in
the same search.  A coincidence planted against a fixed `τ` cannot be tested this way; this is O1.
-/

namespace MobilityMatters.Survey.MutualVisibility.Lights.Sharma2016Complete.ProtocolTwo

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models

/-! ## The program -/

open Classical in
/-- **The rule** on the own point `p` and the view `O` (own robot included). -/
noncomputable def rule (τ : Targets) (p : P) (O : View) : Fin 5 × P :=
  if (p, cSt) ∈ O then
    if Planar p (pts O) then
      if IsCorner p (pts O) then
        (cOne, if h : ∃ x, CornerTo p (pts O) x then h.choose else p)
      else (cMid, p)
    else (cSt, if h : ∃ x, LineTo p (pts O) x then h.choose else p)
  else if (p, cOne) ∈ O then (if ∃ x, (x, cSt) ∈ O then cOne else cTwo, p)
  else if (p, cMid) ∈ O then
    if ∃ x, (x, cTwo) ∈ O then (cFin, τ O p) else (cMid, p)
  else if (p, cTwo) ∈ O then (cTwo, p)
  else (cFin, p)

/-- `(q, x)` is an **output the rule permits**, in global coordinates, to the robot at `p` with
the (global) view `O`.  Only the last clause mentions a frame: the target of a `mid` robot is the
value of `τ` on the view in the frame the adversary gave. -/
def Out (τ : Targets) (p : P) (O : View) (q : Fin 5) (x : P) : Prop :=
  ((p, cSt) ∈ O → 
    (¬ Planar p (pts O) → q = cSt ∧
      (LineTo p (pts O) x ∨ ((¬ ∃ y, LineTo p (pts O) y) ∧ x = p))) ∧
    (Planar p (pts O) → IsCorner p (pts O) → q = cOne ∧
      (CornerTo p (pts O) x ∨ ((¬ ∃ y, CornerTo p (pts O) y) ∧ x = p))) ∧
    (Planar p (pts O) → ¬ IsCorner p (pts O) → q = cMid ∧ x = p)) ∧
  ((p, cSt) ∉ O →
    ((p, cOne) ∈ O → x = p ∧ ((∃ y, (y, cSt) ∈ O) → q = cOne) ∧
      ((¬ ∃ y, (y, cSt) ∈ O) → q = cTwo)) ∧
    ((p, cOne) ∉ O →
      ((p, cMid) ∈ O →
        ((¬ ∃ y, (y, cTwo) ∈ O) → q = cMid ∧ x = p) ∧
        ((∃ y, (y, cTwo) ∈ O) → q = cFin ∧ ∃ (F : Frame) (O' : View) (p' : P),
          imgV F O' = O ∧ F.toGlobal p' = p ∧ x = F.toGlobal (τ O' p'))) ∧
      ((p, cMid) ∉ O → x = p ∧ ((p, cTwo) ∈ O → q = cTwo) ∧ ((p, cTwo) ∉ O → q = cFin))))

/-- **The program** for the targets `τ`: five colours, `start` at the beginning. -/
noncomputable def prog (τ : Targets) : PlaneUniformProgram axes_lights where
  c := 5
  init := fun _ => false
  initLight := cSt
  compute := fun _ v =>
    (fun _ => false, (rule τ v.own v.othersLights).1, (rule τ v.own v.othersLights).2)

/-- The program as an algorithm of the generated model. -/
noncomputable def algo (τ : Targets) : model_lights.Algo :=
  ⟨prog τ, Compose.Parts.uniform_admissible parts_lights axes_lights goal_lights rfl (prog τ)⟩

/-- **The rule in a frame is a permitted output in global coordinates.** -/
theorem rule_out (τ : Targets) (F : Frame) (p : P) (O : View)
    (hcorner : ∀ q V, Planar q V → IsCorner q V → ∃ x, CornerTo q V x) :
    Out τ (F.toGlobal p) (imgV F O) (rule τ p O).1 (F.toGlobal (rule τ p O).2) := by
  classical
  unfold Out
  rw [pts_imgV, mem_imgV, mem_imgV, mem_imgV, mem_imgV, exists_imgV, exists_imgV, planar_img,
    corner_img]
  unfold rule
  by_cases h0 : (p, cSt) ∈ O
  · rw [ite_eq_left h0]
    refine ⟨fun _ => ⟨fun hP => ?_, fun hP hC => ?_, fun hP hC => ?_⟩, fun h => absurd h0 h⟩
    · rw [ite_eq_right hP]
      refine ⟨rfl, ?_⟩
      by_cases h : ∃ x, LineTo p (pts O) x
      · left
        simp only [dite_eq_left h]
        exact (lineTo_img F _ _ _).2 h.choose_spec
      · right
        simp only [dite_eq_right h]
        refine ⟨?_, trivial⟩
        rintro ⟨y, hy⟩
        rw [← F.toGlobal_toLocal y, lineTo_img] at hy
        exact h ⟨_, hy⟩
    · rw [ite_eq_left hP, ite_eq_left hC]
      refine ⟨rfl, Or.inl ?_⟩
      have h := hcorner p _ hP hC
      simp only [dite_eq_left h]
      exact cornerTo_img F _ _ _ h.choose_spec
    · rw [ite_eq_left hP, ite_eq_right hC]
      exact ⟨rfl, rfl⟩
  · rw [ite_eq_right h0]
    refine ⟨fun h => absurd h h0, fun _ => ⟨fun h1 => ?_, fun h1 => ⟨fun h2 => ⟨fun h3 => ?_,
      fun h3 => ?_⟩, fun h2 => ?_⟩⟩⟩
    · rw [ite_eq_left h1]
      exact ⟨rfl, fun h => ite_eq_left h, fun h => ite_eq_right h⟩
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3]
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3]
      exact ⟨rfl, F, O, p, rfl, rfl, rfl⟩
    · rw [ite_eq_right h1, ite_eq_right h2]
      by_cases h4 : (p, cTwo) ∈ O
      · rw [ite_eq_left h4]
        exact ⟨rfl, fun _ => rfl, fun h => absurd h4 h⟩
      · rw [ite_eq_right h4]
        exact ⟨rfl, fun h => absurd h h4, fun _ => rfl⟩

/-! ## Configurations, rounds and the invariant -/

/-- **One round in global coordinates**: the robots outside `s` keep point and colour; the robots
of `s` make an output the rule permits on their view of the configuration `c`, `l`. -/
def Round (τ : Targets) {k : ℕ} (s : Set (Fin k)) (c : Config k) (l : Fin k → Fin 5)
    (c' : Config k) (l' : Fin k → Fin 5) : Prop :=
  ∀ i, (i ∉ s → c' i = c i ∧ l' i = l i) ∧
    (i ∈ s → Out τ (c i) (gview c l i) (l' i) (c' i))

open Classical in
/-- **The invariant** of a configuration that is not on one line. -/
structure PlaneInv (τ : Targets) {k : ℕ} (c : Config k) (l : Fin k → Fin 5) : Prop where
  /-- not all robots on one line -/
  planar : PlanarC c
  /-- `corner2` certifies that every robot has left `start` -/
  cert : (∃ i, l i = cTwo) → ∀ j, l j ≠ cSt
  /-- a `fin` robot saw a `corner2` robot -/
  fin : (∃ i, l i = cFin) → ∃ j, l j = cTwo
  /-- before the first `fin` robot, an anchor is a corner of the whole configuration -/
  ext : (∀ i, l i ≠ cFin) → ∀ i, Anch l i → ExtIn c i
  /-- the anchors are in convex position -/
  conv : ∀ i, Anch l i → c i ∉ convexHull ℝ (c '' {j | j ≠ i ∧ Anch l j})
  /-- three robots are anchors or still will be -/
  three : 3 ≤ (Finset.univ.filter (fun i => Anch l i ∨ (l i = cSt ∧ ExtIn c i))).card
  /-- a robot that is not yet an anchor or placed sees every anchor -/
  sight : ∀ i, Anch l i → ∀ j, l j = cSt ∨ l j = cMid → SeesOpaque c j i
  /-- the placed robots are at targets of `τ` for the anchors, of different old points -/
  base : ∃ b : Config k, Function.Injective b ∧ (∀ j, l j ≠ cFin → b j = c j) ∧
    ∀ j, l j = cFin → Tgt τ (anchP c l) (b j) (c j)

/-! ## The ten steps, as named statements (all proved below) -/

/-- **O2**: a corner of a planar view has a target. -/
def CornerExistsStmt : Prop :=
  ∀ q V, Planar q V → IsCorner q V → ∃ x, CornerTo q V x

/-- **O4 (all robots on one line)**: one round keeps the points distinct, and either no robot
moves or the robots are no longer on one line. -/
def LineStepStmt : Prop :=
  ∀ (τ : Targets) (k : ℕ) (s : Set (Fin k)) (c c' : Config k) (l l' : Fin k → Fin 5),
    Function.Injective c → ¬ PlanarC c → (∀ i, l i = cSt) → Round τ s c l c' l' →
      Function.Injective c' ∧ (c' = c ∨ PlanarC c')

/-- **O5 (all robots on one line, three or more)**: some robot leaves the line when activated. -/
def LineMoveStmt : Prop :=
  ∀ (k : ℕ) (c : Config k) (l : Fin k → Fin 5), 3 ≤ k → Function.Injective c → ¬ PlanarC c →
    (∀ i, l i = cSt) → ∃ i, ∀ (τ : Targets) (s : Set (Fin k)) (c' : Config k)
      (l' : Fin k → Fin 5), Round τ s c l c' l' → i ∈ s → c' i ≠ c i

/-- The hypotheses of the four statements about one round of a planar configuration. -/
def PlaneRound (τ : Targets) {k : ℕ} (s : Set (Fin k)) (c c' : Config k) (l l' : Fin k → Fin 5) :
    Prop :=
  Good τ ∧ Function.Injective c ∧ PlaneInv τ c l ∧ Round τ s c l c' l'

/-- **O6 (no collision)**: one round of a planar configuration keeps the points distinct. -/
def PlaneInjStmt : Prop :=
  ∀ (τ : Targets) (k : ℕ) (s : Set (Fin k)) (c c' : Config k) (l l' : Fin k → Fin 5),
    PlaneRound τ s c c' l l' → Function.Injective c'

open Classical in
/-- **O7 (corners)**: one round keeps the corner clauses of the invariant. -/
def PlaneHullStmt : Prop :=
  ∀ (τ : Targets) (k : ℕ) (s : Set (Fin k)) (c c' : Config k) (l l' : Fin k → Fin 5),
    PlaneRound τ s c c' l l' → PlanarC c' ∧
      ((∀ i, l' i ≠ cFin) → ∀ i, Anch l' i → ExtIn c' i) ∧
      (∀ i, Anch l' i → c' i ∉ convexHull ℝ (c' '' {j | j ≠ i ∧ Anch l' j})) ∧
      3 ≤ (Finset.univ.filter (fun i => Anch l' i ∨ (l' i = cSt ∧ ExtIn c' i))).card

/-- **O8 (robots that hide each other)**: after one round every robot that is not yet an anchor or
placed sees every anchor. -/
def PlaneSightStmt : Prop :=
  ∀ (τ : Targets) (k : ℕ) (s : Set (Fin k)) (c c' : Config k) (l l' : Fin k → Fin 5),
    PlaneRound τ s c c' l l' →
      ∀ i, Anch l' i → ∀ j, l' j = cSt ∨ l' j = cMid → SeesOpaque c' j i

/-- **O9 (placed robots)**: one round keeps the `base` clause of the invariant. -/
def PlaneBaseStmt : Prop :=
  ∀ (τ : Targets) (k : ℕ) (s : Set (Fin k)) (c c' : Config k) (l l' : Fin k → Fin 5),
    PlaneRound τ s c c' l l' →
      ∃ b : Config k, Function.Injective b ∧ (∀ j, l' j ≠ cFin → b j = c' j) ∧
        ∀ j, l' j = cFin → Tgt τ (anchP c' l') (b j) (c' j)

/-- **O10 (the end)**: when every robot is an anchor or placed, all robots see each other. -/
def SettledStmt : Prop :=
  ∀ (τ : Targets) (k : ℕ) (c : Config k) (l : Fin k → Fin 5), Good τ → Function.Injective c →
    PlaneInv τ c l → (∀ i, l i ≠ cSt ∧ l i ≠ cMid) → ∀ i j, i ≠ j → SeesOpaque c i j

/-! ## Views and colours (proved) -/

section Colours
variable {τ : Targets} {k : ℕ} {s : Set (Fin k)} {c c' : Config k} {l l' : Fin k → Fin 5}

theorem out_start (hc : Function.Injective c) (hP : PlanarC c) (hR : Round τ s c l c' l')
    {i : Fin k} (hi : i ∈ s) (h : l i = cSt) :
    (l' i = cOne ∧ IsCorner (c i) (pts (gview c l i)) ∧
      (CornerTo (c i) (pts (gview c l i)) (c' i) ∨
        ((¬ ∃ y, CornerTo (c i) (pts (gview c l i)) y) ∧ c' i = c i))) ∨
    (l' i = cMid ∧ ¬ IsCorner (c i) (pts (gview c l i)) ∧ c' i = c i) := by
  have hO := (((hR i).2 hi).1 ((own_mem hc).2 h)).2
  have hv := (view_planar (l := l) hc i).2 hP
  by_cases hC : IsCorner (c i) (pts (gview c l i))
  · exact Or.inl ⟨(hO.1 hv hC).1, hC, (hO.1 hv hC).2⟩
  · exact Or.inr ⟨(hO.2 hv hC).1, hC, (hO.2 hv hC).2⟩

theorem out_one (hc : Function.Injective c) (hR : Round τ s c l c' l') {i : Fin k} (hi : i ∈ s)
    (h : l i = cOne) : c' i = c i ∧ ((l' i = cOne ∧ ∃ j, l j = cSt) ∨
      (l' i = cTwo ∧ ¬ ∃ y, (y, cSt) ∈ gview c l i)) := by
  have h0 : (c i, cSt) ∉ gview c l i := by
    rw [own_mem hc, h]
    decide
  have hO := (((hR i).2 hi).2 h0).1 ((own_mem hc).2 h)
  refine ⟨hO.1, ?_⟩
  by_cases hs : ∃ y, (y, cSt) ∈ gview c l i
  · exact Or.inl ⟨hO.2.1 hs, seen_colour hs⟩
  · exact Or.inr ⟨hO.2.2 hs, hs⟩

theorem out_mid (hc : Function.Injective c) (hR : Round τ s c l c' l') {i : Fin k} (hi : i ∈ s)
    (h : l i = cMid) :
    ((¬ ∃ y, (y, cTwo) ∈ gview c l i) ∧ l' i = cMid ∧ c' i = c i) ∨
    ((∃ y, (y, cTwo) ∈ gview c l i) ∧ l' i = cFin ∧ ∃ (F : Frame) (O' : View) (p' : P),
      imgV F O' = gview c l i ∧ F.toGlobal p' = c i ∧ c' i = F.toGlobal (τ O' p')) := by
  have h0 : (c i, cSt) ∉ gview c l i := by
    rw [own_mem hc, h]
    decide
  have h1 : (c i, cOne) ∉ gview c l i := by
    rw [own_mem hc, h]
    decide
  have hO := ((((hR i).2 hi).2 h0).2 h1).1 ((own_mem hc).2 h)
  by_cases hs : ∃ y, (y, cTwo) ∈ gview c l i
  · exact Or.inr ⟨hs, hO.2 hs⟩
  · exact Or.inl ⟨hs, hO.1 hs⟩

theorem out_done (hc : Function.Injective c) (hR : Round τ s c l c' l') {i : Fin k} (hi : i ∈ s)
    (h : l i = cTwo ∨ l i = cFin) : c' i = c i ∧ l' i = l i := by
  have hne : ∀ q, l i ≠ q → (c i, q) ∉ gview c l i := fun q hq => by
    rw [own_mem hc]
    exact hq
  have h0 := hne cSt (by rcases h with h | h <;> rw [h] <;> decide)
  have h1 := hne cOne (by rcases h with h | h <;> rw [h] <;> decide)
  have h2 := hne cMid (by rcases h with h | h <;> rw [h] <;> decide)
  have hO := ((((hR i).2 hi).2 h0).2 h1).2 h2
  refine ⟨hO.1, ?_⟩
  rcases h with h | h
  · rw [h]
    exact hO.2.1 ((own_mem hc).2 h)
  · rw [h]
    exact hO.2.2 (hne cTwo (by rw [h]; decide))

theorem five (q : Fin 5) : q = cSt ∨ q = cOne ∨ q = cTwo ∨ q = cMid ∨ q = cFin := by
  revert q
  decide

/-- The colour of a robot after a round of a planar configuration. -/
theorem colour_step (hc : Function.Injective c) (hP : PlanarC c) (hR : Round τ s c l c' l')
    (i : Fin k) :
    (l i = cSt ∧ l' i = cSt ∧ i ∉ s ∧ c' i = c i) ∨ (l i = cSt ∧ l' i = cOne ∧ i ∈ s) ∨
    (l i = cSt ∧ l' i = cMid ∧ c' i = c i) ∨
    (l i = cOne ∧ l' i = cOne ∧ (i ∈ s → ∃ j, l j = cSt) ∧ c' i = c i) ∨
    (l i = cOne ∧ l' i = cTwo ∧ (¬ ∃ y, (y, cSt) ∈ gview c l i) ∧ c' i = c i) ∨
    (l i = cTwo ∧ l' i = cTwo ∧ c' i = c i) ∨
    (l i = cMid ∧ l' i = cMid ∧ (i ∈ s → ¬ ∃ y, (y, cTwo) ∈ gview c l i) ∧ c' i = c i) ∨
    (l i = cMid ∧ l' i = cFin ∧ i ∈ s ∧ ∃ y, (y, cTwo) ∈ gview c l i) ∨
    (l i = cFin ∧ l' i = cFin ∧ c' i = c i) := by
  by_cases hi : i ∈ s
  · rcases five (l i) with h | h | h | h | h
    · rcases out_start hc hP hR hi h with h' | h'
      · exact Or.inr (Or.inl ⟨h, h'.1, hi⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h, h'.1, h'.2.2⟩))
    · obtain ⟨hx, h' | h'⟩ := out_one hc hR hi h
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h'.1, fun _ => h'.2, hx⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h'.1, h'.2, hx⟩))))
    · have h' := out_done hc hR hi (Or.inl h)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h'.2.trans h, h'.1⟩)))))
    · rcases out_mid hc hR hi h with h' | h'
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h, h'.2.1, fun _ => h'.1, h'.2.2⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h, h'.2.1, hi, h'.1⟩)))))))
    · have h' := out_done hc hR hi (Or.inr h)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨h, h'.2.trans h, h'.1⟩)))))))
  · obtain ⟨hx, hq⟩ := (hR i).1 hi
    rw [hq, hx]
    rcases five (l i) with h | h | h | h | h <;> simp [h, hi]

/-- `corner2` appears only after a round that began without `start` robots: the certificate. -/
theorem no_start (hc : Function.Injective c) (hI : PlaneInv τ c l) (hR : Round τ s c l c' l') :
    (∃ i, l' i = cTwo) → ∀ j, l j ≠ cSt := by
  rintro ⟨i, hi⟩ j hjS
  have := colour_step hc hI.planar hR i
  rw [hi] at this
  rcases this with h | h | h | h | h | h | h | h | h
  · exact absurd h.2.1 (by decide)
  · exact absurd h.2.1 (by decide)
  · exact absurd h.2.1 (by decide)
  · exact absurd h.2.1 (by decide)
  · -- robot `i` was `corner1`; the `start` robot `j` sees it, so it sees `j`
    apply h.2.2.1
    have hs := hI.sight i (Or.inl h.1) j (Or.inl hjS)
    refine ⟨c j, mem_gview.2 ⟨j, Or.inr ?_, by rw [hjS]⟩⟩
    intro m hmi hmj hm
    exact hs m hmj hmi (by rwa [openSegment_symm])
  · exact hI.cert ⟨i, h.1⟩ j hjS
  · exact absurd h.2.1 (by decide)
  · exact absurd h.2.1 (by decide)
  · exact absurd h.2.1 (by decide)

theorem cert_step (hc : Function.Injective c) (hI : PlaneInv τ c l) (hR : Round τ s c l c' l') :
    (∃ i, l' i = cTwo) → ∀ j, l' j ≠ cSt := by
  intro h2 j hj
  have := colour_step hc hI.planar hR j
  rw [hj] at this
  rcases this with h | h | h | h | h | h | h | h | h
  · exact no_start hc hI hR h2 j h.1
  all_goals exact absurd h.2.1 (by decide)

theorem fin_step (hc : Function.Injective c) (hI : PlaneInv τ c l) (hR : Round τ s c l c' l') :
    (∃ i, l' i = cFin) → ∃ j, l' j = cTwo := by
  have key : (∃ j, l j = cTwo) → ∃ j, l' j = cTwo := by
    rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have := colour_step hc hI.planar hR j
    rw [hj] at this
    rcases this with h | h | h | h | h | h | h | h | h
    all_goals first | exact h.2.1 | exact absurd h.1 (by decide)
  rintro ⟨i, hi⟩
  have := colour_step hc hI.planar hR i
  rw [hi] at this
  rcases this with h | h | h | h | h | h | h | h | h
  · exact absurd h.2.1 (by decide)
  · exact absurd h.2.1 (by decide)
  · exact absurd h.2.1 (by decide)
  · exact absurd h.2.1 (by decide)
  · exact absurd h.2.1 (by decide)
  · exact absurd h.2.1 (by decide)
  · exact absurd h.2.1 (by decide)
  · exact key (seen_colour h.2.2.2)
  · exact key (hI.fin ⟨i, h.1⟩)

end Colours

/-! ## Obligations proved here: O5, O6 and O10 — the clearance bound is in `Shared/GenericTargets.lean` -/


/-- **What a robot does in one round of a planar configuration**: it stays, or it goes to a near
target. -/
theorem stay_or_near {τ : Targets} {k : ℕ} {s : Set (Fin k)} {c c' : Config k}
    {l l' : Fin k → Fin 5} (h : PlaneRound τ s c c' l l') (i : Fin k) :
    c' i = c i ∨ Near (c i) (pts (gview c l i)) (c' i) := by
  obtain ⟨hτ, hc, hI, hR⟩ := h
  by_cases hi : i ∈ s
  · rcases five (l i) with h | h | h | h | h
    · rcases out_start hc hI.planar hR hi h with ⟨-, -, h' | h'⟩ | h'
      · exact Or.inr (cornerTo_near h')
      · exact Or.inl h'.2
      · exact Or.inl h'.2.2
    · exact Or.inl (out_one hc hR hi h).1
    · exact Or.inl (out_done hc hR hi (Or.inl h)).1
    · rcases out_mid hc hR hi h with h' | ⟨-, -, F, O', p', h1, h2, h3⟩
      · exact Or.inl h'.2.2
      · right
        have hv := (view_planar (l := l) hc i).2 hI.planar
        rw [← h1, ← h2, pts_imgV, planar_img] at hv
        have := near_img F p' (pts O') _ (hτ.1 O' p' hv)
        rwa [h2, ← pts_imgV, h1, ← h3] at this
    · exact Or.inl (out_done hc hR hi (Or.inr h)).1
  · exact Or.inl ((hR i).1 hi).1

/-- **O6 is proved**: no collision, for every activated set. -/
theorem planeInj : PlaneInjStmt := by
  intro τ k s c c' l l' h i j hij
  by_contra hne
  have hc := h.2.1
  have hP := h.2.2.1.planar
  have hd : 0 < ‖c j - c i‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hne (hc h).symm)
  have hm : ∀ i j : Fin k, j ≠ i → ‖c' i - c i‖ ≤ ‖c j - c i‖ / 4 := by
    intro i j hj
    rcases stay_or_near h i with h' | ⟨-, t, ht, hx⟩
    · rw [h', sub_self, norm_zero]
      positivity
    · linarith [small_dist hc hP hj ht]
  have h1 := hm i j (Ne.symm hne)
  have h2 := hm j i hne
  rw [norm_sub_rev (c i) (c j)] at h2
  have h3 : ‖c j - c i‖ ≤ ‖c' i - c i‖ + ‖c' j - c j‖ := by
    have e : c j - c i = (c' i - c i) - (c' j - c j) := by
      rw [hij]
      abel
    rw [e]
    exact norm_sub_le _ _
  linarith

/-- **O10 is proved**: when every robot is an anchor or placed, all robots see each other. -/
theorem settled : SettledStmt := by
  classical
  intro τ k c l hτ hc hI hl i j hij m hmi hmj hm
  have hor : ∀ i, Anch l i ∨ l i = cFin := by
    intro i
    rcases five (l i) with h | h | h | h | h
    · exact absurd h (hl i).1
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact absurd h (hl i).2
    · exact Or.inr h
  have hmemA : ∀ i, Anch l i → c i ∈ anchP c l := fun i hi =>
    Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩
  have hA : ConvexPos (anchP c l) := by
    refine ⟨?_, ?_⟩
    · unfold anchP
      rw [Finset.card_image_of_injective _ hc]
      refine hI.three.trans (Finset.card_le_card fun i hi => ?_)
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, hi.2.resolve_right fun h => (hl i).1 h.1⟩
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
      rw [Finset.mem_filter] at hi
      intro hin
      refine hI.conv i hi.2 (convexHull_mono ?_ hin)
      intro y hy
      rw [Finset.mem_coe, Finset.mem_erase] at hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy.2
      rw [Finset.mem_filter] at hj
      exact ⟨j, ⟨fun h => hy.1 (by rw [h]), hj.2⟩, rfl⟩
  obtain ⟨b, hb, -, hbT⟩ := hI.base
  obtain ⟨g1, g2, g3⟩ := hτ.2 _ hA
  have h0 := cross_openSegment hm
  have r1 : cross (c i - c m) (c j - c m) = cross (c m - c j) (c i - c j) := by
    simp only [cross, PiLp.sub_apply]; ring
  have r2 : cross (c i - c m) (c j - c m) = cross (c j - c i) (c m - c i) := by
    simp only [cross, PiLp.sub_apply]; ring
  rcases hor m with m1 | m1 <;> rcases hor i with i1 | i1 <;> rcases hor j with j1 | j1
  · refine hI.conv m m1 ?_
    have hi' : c i ∈ c '' {j | j ≠ m ∧ Anch l j} := ⟨i, ⟨hmi.symm, i1⟩, rfl⟩
    have hj' : c j ∈ c '' {j | j ≠ m ∧ Anch l j} := ⟨j, ⟨hmj.symm, j1⟩, rfl⟩
    exact segment_subset_convexHull hi' hj' (openSegment_subset_segment ℝ _ _ hm)
  · exact g1 _ _ (hbT j j1) _ (hmemA m m1) _ (hmemA i i1) (fun h => hmi (hc h)) (r1 ▸ h0)
  · exact g1 _ _ (hbT i i1) _ (hmemA j j1) _ (hmemA m m1) (fun h => hmj (hc h).symm) (r2 ▸ h0)
  · exact g2 _ _ _ _ (hbT i i1) (hbT j j1) (fun h => hij (hb h)) _ (hmemA m m1) h0
  · exact g1 _ _ (hbT m m1) _ (hmemA i i1) _ (hmemA j j1) (fun h => hij (hc h)) h0
  · exact g2 _ _ _ _ (hbT j j1) (hbT m m1) (fun h => hmj (hb h).symm) _ (hmemA i i1) (r2 ▸ h0)
  · exact g2 _ _ _ _ (hbT m m1) (hbT i i1) (fun h => hmi (hb h)) _ (hmemA j j1) (r1 ▸ h0)
  · exact g3 _ _ _ _ _ _ (hbT i i1) (hbT j j1) (hbT m m1) (fun h => hij (hb h))
      (fun h => hmi (hb h).symm) (fun h => hmj (hb h).symm) h0

/-! ## Robots on one line: O4 and O5 -/

theorem line_out {τ : Targets} {k : ℕ} {s : Set (Fin k)} {c c' : Config k}
    {l l' : Fin k → Fin 5} (hc : Function.Injective c) (hP : ¬ PlanarC c) (hl : ∀ i, l i = cSt)
    (hR : Round τ s c l c' l') (i : Fin k) :
    c' i = c i ∨ LineTo (c i) (pts (gview c l i)) (c' i) := by
  by_cases hi : i ∈ s
  · rcases ((((hR i).2 hi).1 ((own_mem hc).2 (hl i))).1 fun h => hP ((view_planar hc i).1 h)).2
      with h | h
    · exact Or.inr h
    · exact Or.inl h.2
  · exact Or.inl ((hR i).1 hi).1

/-- **O4 is proved.** -/
theorem lineStep : LineStepStmt := by
  intro τ k s c c' l l' hc hP hl hR
  have hout := line_out hc hP hl hR
  by_cases hsame : c' = c
  · exact ⟨hsame ▸ hc, Or.inl hsame⟩
  obtain ⟨i, hi⟩ : ∃ i, c' i ≠ c i := by
    by_contra hn
    push Not at hn
    exact hsame (funext hn)
  -- coordinates on the line
  obtain ⟨a, ha, b, hb, hab, -⟩ := (hout i).resolve_left hi
  obtain ⟨ja, -, rfl⟩ := mem_pts_gview.1 ha
  obtain ⟨jb, -, rfl⟩ := mem_pts_gview.1 hb
  obtain ⟨d, f, hd, hf, hcf⟩ := line_coord hc hP (fun h => hab (by rw [h]) : ja ≠ jb)
  set q := c ja with hq
  -- every displacement is perpendicular to the line; a moved robot was strictly between two others
  have hperp : ∀ j, inner ℝ (c' j - c j) d = 0 := by
    intro j
    rcases hout j with h | ⟨a, ha, b, hb, hab, -, -, h⟩
    · rw [h, sub_self, inner_zero_left]
    · obtain ⟨u, -, rfl⟩ := mem_pts_gview.1 ha
      obtain ⟨v, -, rfl⟩ := mem_pts_gview.1 hb
      have e : c v - c u = (f v - f u) • d := by rw [hcf v, hcf u]; module
      rw [e, inner_smul_right] at h
      exact (mul_eq_zero.1 h).resolve_left
        (sub_ne_zero.2 fun h => hab (by rw [hf h]))
  have hbetween : ∀ j, c' j ≠ c j → ∃ u v, f u < f j ∧ f j < f v := by
    intro j hj
    obtain ⟨a, ha, b, hb, hab, hs, -⟩ := (hout j).resolve_left hj
    obtain ⟨u, -, rfl⟩ := mem_pts_gview.1 ha
    obtain ⟨v, -, rfl⟩ := mem_pts_gview.1 hb
    rw [hcf j, hcf u, hcf v] at hs
    rcases openSegment_line hd (fun h => hab (by rw [hf h])) hs with h | h
    · exact ⟨u, v, h.1, h.2⟩
    · exact ⟨v, u, h.1, h.2⟩
  refine ⟨?_, Or.inr ?_⟩
  · intro u v huv
    by_contra hne
    have e : (f v - f u) • d = (c' u - c u) - (c' v - c v) := by
      rw [huv, hcf u, hcf v]
      module
    have h1 : inner ℝ ((f v - f u) • d) d = 0 := by
      rw [e, inner_sub_left, hperp, hperp, sub_self]
    rw [inner_smul_left] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · exact hne (hf (sub_eq_zero.1 (by simpa using h))).symm
    · exact hd (inner_self_eq_zero.1 h)
  · have : Nonempty (Fin k) := ⟨i⟩
    obtain ⟨M, hM⟩ := Finite.exists_max f
    obtain ⟨m, hm⟩ := Finite.exists_min f
    have hMs : c' M = c M := by
      by_contra h
      obtain ⟨-, v, -, h2⟩ := hbetween M h
      exact absurd (hM v) (not_le.2 h2)
    have hms : c' m = c m := by
      by_contra h
      obtain ⟨u, -, h2, -⟩ := hbetween m h
      exact absurd (hm u) (not_le.2 h2)
    obtain ⟨u, v, h1, h2⟩ := hbetween i hi
    have hlt : f m < f M := (hm u).trans_lt (h1.trans (h2.trans_le (hM v)))
    refine ⟨M, m, i, ?_⟩
    rw [hMs, hms]
    set w := c' i - c i with hw
    have hw0 : w ≠ 0 := sub_ne_zero.2 hi
    have hwd := hperp i
    rw [← hw] at hwd
    have e : cross (c M - c' i) (c m - c' i) = (f m - f M) * cross d w := by
      have e1 : c M - c' i = (f M - f i) • d - w := by rw [hw, hcf M, hcf i]; module
      have e2 : c m - c' i = (f m - f i) • d - w := by rw [hw, hcf m, hcf i]; module
      rw [e1, e2]
      simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [e]
    refine mul_ne_zero (by linarith) fun h => hw0 ?_
    obtain ⟨r, hr⟩ := parallel_of_cross hd h
    rw [hr, inner_smul_left] at hwd
    rcases mul_eq_zero.1 hwd with h | h
    · rw [hr, show r = 0 by simpa using h, zero_smul]
    · exact absurd (inner_self_eq_zero.1 h) hd

/-- **O5 is proved.** -/
theorem lineMove : LineMoveStmt := by
  intro k c l hk hc hP hl
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1]
  have h02 : i0 ≠ i2 := by simp [i0, i2]
  have h12 : i1 ≠ i2 := by simp [i1, i2]
  obtain ⟨d, f, hd, hf, hcf⟩ := line_coord hc hP h01
  obtain ⟨u, i, v, h1, h2⟩ : ∃ u i v, f u < f i ∧ f i < f v := by
    have a := hf.ne h01
    have b := hf.ne h02
    have e := hf.ne h12
    rcases lt_or_gt_of_ne a with a | a <;> rcases lt_or_gt_of_ne b with b | b <;>
      rcases lt_or_gt_of_ne e with e | e
    · exact ⟨i0, i1, i2, a, e⟩
    · exact ⟨i0, i2, i1, b, e⟩
    · exact absurd (a.trans e) (not_lt.2 b.le)
    · exact ⟨i2, i0, i1, b, a⟩
    · exact ⟨i1, i0, i2, a, b⟩
    · exact absurd (e.trans a) (not_lt.2 b.le)
    · exact ⟨i1, i2, i0, e, b⟩
    · exact ⟨i2, i1, i0, e, a⟩
  refine ⟨i, fun τ s c' l' hR hi => ?_⟩
  have hO := ((((hR i).2 hi).1 ((own_mem hc).2 (hl i))).1 fun h =>
    hP ((view_planar hc i).1 h)).2
  rcases hO with ⟨-, -, -, -, -, -, h, -⟩ | ⟨h, -⟩
  · exact h
  · exfalso
    apply h
    -- seen robots on both sides
    obtain ⟨a, ha, -, r, hr, ea⟩ := seen_scaled (l := l) hc (fun h => h1.ne (by rw [h]) : u ≠ i)
    obtain ⟨b, hb, -, q, hq, eb⟩ := seen_scaled (l := l) hc (fun h => h2.ne' (by rw [h]) : v ≠ i)
    have hr0 : 0 < r := by linarith
    have hq0 : 0 < q := by linarith
    have ea' : a = c i + (r⁻¹ * (f u - f i)) • d := by
      have : a - c i = r⁻¹ • (c u - c i) := by rw [ea, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
      rw [← sub_eq_iff_eq_add', this, hcf u, hcf i]
      module
    have eb' : b = c i + (q⁻¹ * (f v - f i)) • d := by
      have : b - c i = q⁻¹ • (c v - c i) := by rw [eb, smul_smul, inv_mul_cancel₀ hq0.ne', one_smul]
      rw [← sub_eq_iff_eq_add', this, hcf v, hcf i]
      module
    have n1 : r⁻¹ * (f u - f i) < 0 := mul_neg_of_pos_of_neg (inv_pos.2 hr0) (by linarith)
    have n2 : 0 < q⁻¹ * (f v - f i) := mul_pos (inv_pos.2 hq0) (by linarith)
    let w : P := WithLp.toLp 2 ![-d 1, d 0]
    have hw : w ≠ 0 := by
      intro h
      apply hd
      have e0 : w 0 = 0 := by rw [h]; rfl
      have e1 : w 1 = 0 := by rw [h]; rfl
      ext n
      fin_cases n
      · simpa [w] using e1
      · simpa [w] using e0
    refine ⟨c i + w, a, ha, b, hb, ?_, ?_, by simpa using hw, ?_⟩
    · intro hab
      rw [ea', eb'] at hab
      have h3 : r⁻¹ * (f u - f i) = q⁻¹ * (f v - f i) :=
        smul_left_injective ℝ hd (add_left_cancel hab)
      linarith
    · have := mem_openSegment_line (q := c i) (d := d) n1 n2
      rw [zero_smul, add_zero] at this
      rwa [ea', eb']
    · rw [add_sub_cancel_left, ea', eb', add_sub_add_left_eq_sub, ← sub_smul, inner_smul_right]
      have : inner ℝ w d = 0 := by
        simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        ring
      rw [this, mul_zero]

/-! ## Corners: O2 and O7 — O3 (`threeCorners`) is in `Shared/GenericTargets.lean` -/

/-- **O2 is proved**: a corner of a planar view has a target. -/
theorem cornerExists : CornerExistsStmt := by
  classical
  intro q V hP hC
  obtain ⟨n0, n1, hn⟩ := sep_of_corner (Finset.finite_toSet _) hC
  set H : P → ℝ := fun v => n0 * (v - q) 0 + n1 * (v - q) 1 with hH
  set G : P → ℝ := fun v => n0 * (v - q) 1 - n1 * (v - q) 0 with hG
  have hpos : ∀ v ∈ V.erase q, 0 < H v := fun v hv => hn v (Finset.mem_coe.2 hv)
  have hid : ∀ u v, H u * G v - G u * H v = (n0 ^ 2 + n1 ^ 2) * cross (u - q) (v - q) := by
    intro u v
    simp only [hH, hG, cross]
    ring
  obtain ⟨x, hx, y, hy, hxy⟩ := hP
  have hxq : x ∈ V.erase q := Finset.mem_erase.2
    ⟨fun h => ne_zero_of_cross_left hxy (by rw [h, sub_self]), hx⟩
  have hyq : y ∈ V.erase q := Finset.mem_erase.2
    ⟨fun h => ne_zero_of_cross_right hxy (by rw [h, sub_self]), hy⟩
  obtain ⟨a, ha, hamin⟩ := (V.erase q).exists_min_image (fun v => G v / H v) ⟨x, hxq⟩
  obtain ⟨b, hb, hbmax⟩ := (V.erase q).exists_max_image (fun v => G v / H v) ⟨x, hxq⟩
  have hN : 0 < n0 ^ 2 + n1 ^ 2 := by
    rcases (by positivity : 0 ≤ n0 ^ 2 + n1 ^ 2).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : n0 = 0 := by nlinarith [sq_nonneg n0, sq_nonneg n1]
      have h1 : n1 = 0 := by nlinarith [sq_nonneg n0, sq_nonneg n1]
      have := hpos x hxq
      simp [hH, h0, h1] at this
  have hcr : ∀ u ∈ V.erase q, ∀ v ∈ V.erase q, G u / H u ≤ G v / H v →
      0 ≤ cross (u - q) (v - q) := by
    intro u hu v hv h
    rw [div_le_div_iff₀ (hpos u hu) (hpos v hv)] at h
    have := hid u v
    by_contra hlt
    push Not at hlt
    nlinarith [mul_neg_of_pos_of_neg hN hlt]
  have ha0 : ∀ v ∈ V, 0 ≤ cross (a - q) (v - q) := by
    intro v hv
    by_cases h : v = q
    · rw [h, sub_self]
      simp [cross]
    · exact hcr a ha v (Finset.mem_erase.2 ⟨h, hv⟩) (hamin v (Finset.mem_erase.2 ⟨h, hv⟩))
  have hb0 : ∀ v ∈ V, 0 ≤ cross (v - q) (b - q) := by
    intro v hv
    by_cases h : v = q
    · rw [h, sub_self]
      simp [cross]
    · exact hcr v (Finset.mem_erase.2 ⟨h, hv⟩) b hb (hbmax v (Finset.mem_erase.2 ⟨h, hv⟩))
  have haV := Finset.mem_of_mem_erase ha
  have hbV := Finset.mem_of_mem_erase hb
  have hab : 0 < cross (a - q) (b - q) := by
    rcases (ha0 b hbV).lt_or_eq with h | h
    · exact h
    · exfalso
      -- then all directions are the same
      have h1 : G b / H b = G a / H a := by
        rw [div_eq_div_iff (hpos b hb).ne' (hpos a ha).ne']
        have := hid a b
        rw [← h, mul_zero] at this
        linarith
      have h2 : ∀ v ∈ V.erase q, G v / H v = G a / H a := fun v hv =>
        le_antisymm ((hbmax v hv).trans h1.le) (hamin v hv)
      have h3 := (h2 x hxq).trans (h2 y hyq).symm
      rw [div_eq_div_iff (hpos x hxq).ne' (hpos y hyq).ne'] at h3
      have := hid x y
      have h4 : (n0 ^ 2 + n1 ^ 2) * cross (x - q) (y - q) = 0 := by linarith
      exact (mul_ne_zero hN.ne' hxy) h4
  obtain ⟨t, ht⟩ := exists_small q V
  -- a ratio of the two coefficients that avoids the lines of sight
  set bad : Finset ℝ := (V.erase q).image
    fun v => -(cross (a - q) (v - q)) / cross (b - q) (v - q) with hbad
  obtain ⟨z, hz, hzb⟩ := (Set.Ioo_infinite (zero_lt_one' ℝ)).exists_notMem_finset bad
  have hA : 0 < ‖a - q‖ := norm_pos_iff.2 (ne_zero_of_cross_left hab.ne')
  have hB : 0 < ‖b - q‖ := norm_pos_iff.2 (ne_zero_of_cross_right hab.ne')
  set δ := t / (2 * (‖a - q‖ + ‖b - q‖)) with hδ
  have hδ0 : 0 < δ := div_pos ht.1 (by positivity)
  refine ⟨q + (δ • (a - q) + (δ * z) • (b - q)), ?_, t, a, b, δ, δ * z, ht, haV, hbV, hab.ne',
    fun v hv => ⟨mul_nonneg (ha0 v hv) hab.le, mul_nonneg (hb0 v hv) hab.le⟩, hδ0,
    mul_pos hδ0 hz.1, ?_, rfl⟩
  · intro v hv hvq h0
    have hv' := Finset.mem_erase.2 ⟨hvq, hv⟩
    have e : cross (q + (δ • (a - q) + (δ * z) • (b - q)) - q) (v - q) =
        δ * (cross (a - q) (v - q) + z * cross (b - q) (v - q)) := by
      simp only [cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [e] at h0
    have h1 := (mul_eq_zero.1 h0).resolve_left hδ0.ne'
    have hbv : cross (b - q) (v - q) ≠ 0 := by
      intro h2
      rw [h2, mul_zero, add_zero] at h1
      obtain ⟨r, hr⟩ := parallel_of_cross (ne_zero_of_cross_left hab.ne') h1
      rw [hr] at h2
      have h3 : r * cross (a - q) (b - q) = 0 := by
        rw [← neg_eq_zero, ← h2]
        simp only [cross, PiLp.smul_apply, smul_eq_mul]
        ring
      have h4 := (mul_eq_zero.1 h3).resolve_right hab.ne'
      rw [h4, zero_smul] at hr
      exact hvq (sub_eq_zero.1 hr)
    apply hzb
    rw [hbad, Finset.mem_image]
    refine ⟨v, hv', ?_⟩
    rw [div_eq_iff hbv]
    linarith
  · have h1 : δ * (‖a - q‖ + ‖b - q‖) = t / 2 := by
      rw [hδ]
      field_simp
    have h2 : δ * z * ‖b - q‖ ≤ δ * ‖b - q‖ := by
      have := mul_le_mul_of_nonneg_left hz.2.le (mul_pos hδ0 hB).le
      linarith
    have := ht.1
    linarith

/-! ## One round of a planar configuration: O7, O8 and O9 -/

section Plane
variable {τ : Targets} {k : ℕ} {s : Set (Fin k)} {c c' : Config k} {l l' : Fin k → Fin 5}

/-- The members of a corner target: a small convex combination of robots, near the corner. -/
theorem cornerTo_comb (hc : Function.Injective c) (hP : PlanarC c) {i : Fin k} {x : P}
    (h : CornerTo (c i) (pts (gview c l i)) x) :
    ∃ (a b : Fin k) (α β t : ℝ), 0 < α ∧ 0 < β ∧ α + β < 1 ∧
      x = c i + (α • (c a - c i) + β • (c b - c i)) ∧ Small (c i) (pts (gview c l i)) t ∧
      ‖x - c i‖ < t ∧ cross (c a - c i) (c b - c i) ≠ 0 ∧ α * ‖c a - c i‖ + β * ‖c b - c i‖ < t ∧
      ∀ j, 0 ≤ cross (c a - c i) (c j - c i) * cross (c a - c i) (c b - c i) ∧
        0 ≤ cross (c j - c i) (c b - c i) * cross (c a - c i) (c b - c i) := by
  obtain ⟨-, t, a, b, α, β, ht, ha, hb, hab, hv, hα, hβ, hl, rfl⟩ := h
  obtain ⟨ja, -, rfl⟩ := mem_pts_gview.1 ha
  obtain ⟨jb, -, rfl⟩ := mem_pts_gview.1 hb
  have hja : ja ≠ i := fun h => ne_zero_of_cross_left hab (by rw [h, sub_self])
  have hjb : jb ≠ i := fun h => ne_zero_of_cross_right hab (by rw [h, sub_self])
  have h1 := small_dist hc hP hja ht
  have h2 := small_dist hc hP hjb ht
  have ht0 := ht.1
  refine ⟨ja, jb, α, β, t, hα, hβ, ?_, rfl, ht, ?_, hab, hl, fun j => ?_⟩
  · by_contra hn
    push Not at hn
    nlinarith [mul_le_mul_of_nonneg_left h1 hα.le, mul_le_mul_of_nonneg_left h2 hβ.le]
  · rw [add_sub_cancel_left]
    refine (norm_add_le _ _).trans_lt ?_
    rwa [norm_smul, norm_smul, Real.norm_of_nonneg hα.le, Real.norm_of_nonneg hβ.le]
  · by_cases hj : j = i
    · rw [hj, sub_self]
      simp [cross]
    · obtain ⟨v, hv', -, r, hr, ev⟩ := seen_scaled (l := l) hc hj
      have h3 := hv v hv'
      rw [ev]
      have e1 := cross_smul 1 r (c ja - c i) (v - c i)
      have e2 := cross_smul r 1 (v - c i) (c jb - c i)
      rw [one_smul] at e1 e2
      rw [e1, e2]
      have hr0 : 0 ≤ r := by linarith
      constructor
      · calc (0 : ℝ) ≤ r * (cross (c ja - c i) (v - c i) * cross (c ja - c i) (c jb - c i)) :=
              mul_nonneg hr0 h3.1
          _ = _ := by ring
      · calc (0 : ℝ) ≤ r * (cross (v - c i) (c jb - c i) * cross (c ja - c i) (c jb - c i)) :=
              mul_nonneg hr0 h3.2
          _ = _ := by ring

/-- **Corners stay corners and moved corners are corners**, whatever set of corners moves in the
round: if every robot stays or goes to a corner target, a robot that stays at a corner is still a
corner, and a robot that goes to a corner target is a corner. -/
theorem corner_round (hc : Function.Injective c) (hP : PlanarC c)
    (hq : ∀ j, c' j = c j ∨ CornerTo (c j) (pts (gview c l j)) (c' j)) (i : Fin k)
    (hi : (c' i = c i ∧ ExtIn c i) ∨ CornerTo (c i) (pts (gview c l i)) (c' i)) :
    ExtIn c' i := by
  rcases hi with ⟨hi, hE⟩ | hi
  · -- a corner that stays: separate it from the others
    obtain ⟨n0, n1, hn⟩ := sep_of_corner ((Set.toFinite _).image c) hE
    have hn' : ∀ j, 0 ≤ n0 * (c j - c i) 0 + n1 * (c j - c i) 1 := by
      intro j
      by_cases hj : j = i
      · rw [hj, sub_self]
        simp
      · exact (hn _ ⟨j, hj, rfl⟩).le
    intro hin
    have hsub : c' '' {j | j ≠ i} ⊆ {y : P | 0 < n0 * (y - c i) 0 + n1 * (y - c i) 1} := by
      rintro _ ⟨j, hj, rfl⟩
      have h1 := hn _ ⟨j, hj, rfl⟩
      rcases hq j with h | h
      · rw [h]
        exact h1
      · obtain ⟨a, b, α, β, t, hα, hβ, hαβ, hx, -⟩ := cornerTo_comb hc hP h
        have ha := hn' a
        have hb := hn' b
        show 0 < n0 * (c' j - c i) 0 + n1 * (c' j - c i) 1
        rw [hx]
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1 ha hb ⊢
        nlinarith [mul_nonneg hα.le ha, mul_nonneg hβ.le hb,
          mul_pos (by linarith : 0 < 1 - α - β) h1]
    have hconv : Convex ℝ {y : P | 0 < n0 * (y - c i) 0 + n1 * (y - c i) 1} := by
      intro x hx y hy u v hu hv huv
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul] at hx hy ⊢
      have e : n0 * (u * x 0 + v * y 0 - c i 0) + n1 * (u * x 1 + v * y 1 - c i 1) =
          u * (n0 * (x 0 - c i 0) + n1 * (x 1 - c i 1)) +
          v * (n0 * (y 0 - c i 0) + n1 * (y 1 - c i 1)) := by
        linear_combination (n0 * c i 0 + n1 * c i 1) * huv
      rw [e]
      rcases hu.lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hv hy.le)
      · have : v = 1 := by linarith
        rw [← h, this]
        linarith
    have := convexHull_min hsub hconv hin
    rw [hi] at this
    simp at this
  · -- a corner that moves: the cut at distance `t`
    obtain ⟨a, b, α, β, t, hα, hβ, hαβ, hx, ht, hxt, hab, hl, hcone⟩ := cornerTo_comb hc hP hi
    set u := c a - c i with hu
    set v := c b - c i with hv
    set D := cross u v with hD
    -- `g w` is the length of `w` measured along the two boundary rays
    set g : P → ℝ := fun w => cross w v / D * ‖u‖ + cross u w / D * ‖v‖ with hg
    have hgadd : ∀ x y : P, ∀ r q : ℝ, g (r • x + q • y) = r * g x + q * g y := by
      intro x y r q
      simp only [hg, cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hdec : ∀ w : P, w = (cross w v / D) • u + (cross u w / D) • v := by
      intro w
      ext n
      have hD' : D ≠ 0 := hab
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD']
      simp only [hD, cross]
      fin_cases n <;> simp <;> ring
    have hgcone : ∀ w : P, 0 ≤ cross w v / D → 0 ≤ cross u w / D → ‖w‖ ≤ g w := by
      intro w h1 h2
      calc ‖w‖ = ‖(cross w v / D) • u + (cross u w / D) • v‖ := by rw [← hdec w]
        _ ≤ ‖(cross w v / D) • u‖ + ‖(cross u w / D) • v‖ := norm_add_le _ _
        _ = g w := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
    have hdiv : ∀ y : ℝ, 0 ≤ y * D → 0 ≤ y / D := by
      intro y hy
      rw [show y / D = y * D / (D * D) by field_simp]
      exact div_nonneg hy (mul_self_nonneg D)
    have hr : ∀ j, 0 ≤ cross (c j - c i) v / D ∧ 0 ≤ cross u (c j - c i) / D := fun j =>
      ⟨hdiv _ (hcone j).2, hdiv _ (hcone j).1⟩
    -- new points of the other robots: in the angle, and at distance at least `t`
    have hfar : ∀ j, j ≠ i → t ≤ g (c' j - c i) := by
      intro j hj
      have h4 := small_dist hc hP hj ht
      have ht0 := ht.1
      rcases hq j with h | h
      · rw [h]
        exact (by linarith : t ≤ ‖c j - c i‖).trans (hgcone _ (hr j).1 (hr j).2)
      · obtain ⟨a', b', α', β', t', hα', hβ', hαβ', hx', ht', hxt', -⟩ := cornerTo_comb hc hP h
        have h5 := small_dist hc hP (Ne.symm hj) ht'
        rw [norm_sub_rev] at h5
        have h6 : ‖c j - c i‖ ≤ ‖c' j - c i‖ + ‖c' j - c j‖ := by
          have e : c j - c i = (c' j - c i) - (c' j - c j) := by abel
          rw [e]
          exact norm_sub_le _ _
        refine (by linarith : t ≤ ‖c' j - c i‖).trans (hgcone _ ?_ ?_)
        · have e : cross (c' j - c i) v / D = (1 - α' - β') * (cross (c j - c i) v / D) +
              α' * (cross (c a' - c i) v / D) + β' * (cross (c b' - c i) v / D) := by
            rw [hx']
            simp only [cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          rw [e]
          have := mul_nonneg (by linarith : 0 ≤ 1 - α' - β') (hr j).1
          have := mul_nonneg hα'.le (hr a').1
          have := mul_nonneg hβ'.le (hr b').1
          linarith
        · have e : cross u (c' j - c i) / D = (1 - α' - β') * (cross u (c j - c i) / D) +
              α' * (cross u (c a' - c i) / D) + β' * (cross u (c b' - c i) / D) := by
            rw [hx']
            simp only [cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          rw [e]
          have := mul_nonneg (by linarith : 0 ≤ 1 - α' - β') (hr j).2
          have := mul_nonneg hα'.le (hr a').2
          have := mul_nonneg hβ'.le (hr b').2
          linarith
    have hme : g (c' i - c i) < t := by
      rw [hx, add_sub_cancel_left, hgadd]
      have h1 : g u = ‖u‖ := by
        simp only [hg]
        rw [show cross u u = 0 by simp only [cross]; ring, ← hD, div_self hab]
        ring
      have h2 : g v = ‖v‖ := by
        simp only [hg]
        rw [show cross v v = 0 by simp only [cross]; ring, ← hD, div_self hab]
        ring
      rw [h1, h2]
      exact hl
    intro hin
    have hconv : Convex ℝ {y : P | t ≤ g (y - c i)} := by
      intro x hx y hy r q hr hq hrq
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      have e : r • x + q • y - c i = r • (x - c i) + q • (y - c i) := by
        have : c i = (r + q) • c i := by rw [hrq, one_smul]
        nth_rewrite 1 [this]
        module
      have ht1 : r * t + q * t = t := by rw [← add_mul, hrq, one_mul]
      rw [e, hgadd]
      linarith [mul_le_mul_of_nonneg_left hx hr, mul_le_mul_of_nonneg_left hy hq]
    have hsub : c' '' {j | j ≠ i} ⊆ {y : P | t ≤ g (y - c i)} := by
      rintro _ ⟨j, hj, rfl⟩
      exact hfar j hj
    exact absurd (convexHull_min hsub hconv hin) (not_le.2 hme)

/-- A corner of the configuration is a corner of its own view. -/
theorem corner_view {i : Fin k} (h : ExtIn c i) :
    IsCorner (c i) (pts (gview c l i)) := by
  intro hin
  refine h (convexHull_mono ?_ hin)
  intro y hy
  rw [Finset.mem_coe, Finset.mem_erase] at hy
  obtain ⟨j, -, rfl⟩ := mem_pts_gview.1 hy.2
  exact ⟨j, fun h => hy.1 (by rw [h]), rfl⟩

/-- A `start` robot that turns `corner1` goes to a corner target. -/
theorem start_moves (h : PlaneRound τ s c c' l l') {i : Fin k} (h0 : l i = cSt)
    (h1 : l' i = cOne) : CornerTo (c i) (pts (gview c l i)) (c' i) := by
  obtain ⟨-, hc, hI, hR⟩ := h
  have hi : i ∈ s := by
    by_contra hi
    have := ((hR i).1 hi).2
    rw [h0, h1] at this
    exact absurd this (by decide)
  rcases out_start hc hI.planar hR hi h0 with ⟨-, hC, h' | h'⟩ | h'
  · exact h'
  · exact absurd (cornerExists _ _ ((view_planar hc i).2 hI.planar) hC) h'.1
  · exact absurd (h1.symm.trans h'.1) (by decide)

/-- While nobody is placed, every robot stays or goes to a corner target. -/
theorem quiet (h : PlaneRound τ s c c' l l') (hF : ∀ i, l' i ≠ cFin) (j : Fin k) :
    c' j = c j ∨ CornerTo (c j) (pts (gview c l j)) (c' j) := by
  rcases colour_step h.2.1 h.2.2.1.planar h.2.2.2 j with g | g | g | g | g | g | g | g | g
  · exact Or.inl g.2.2.2
  · exact Or.inr (start_moves h g.1 g.2.1)
  · exact Or.inl g.2.2
  · exact Or.inl g.2.2.2
  · exact Or.inl g.2.2.2
  · exact Or.inl g.2.2
  · exact Or.inl g.2.2.2
  · exact absurd g.2.1 (hF j)
  · exact Or.inl g.2.2

/-- When somebody is placed after the round, no robot was `start`, and the anchors are the same
robots at the same points. -/
theorem late (h : PlaneRound τ s c c' l l') (hF : ∃ i, l' i = cFin) :
    (∀ j, l j ≠ cSt) ∧ (∀ j, Anch l' j ↔ Anch l j) ∧ ∀ j, l' j ≠ cFin → c' j = c j := by
  obtain ⟨-, hc, hI, hR⟩ := h
  have h0 := no_start hc hI hR (fin_step hc hI hR hF)
  refine ⟨h0, fun j => ?_, fun j hj => ?_⟩
  · rcases colour_step hc hI.planar hR j with g | g | g | g | g | g | g | g | g
    · exact absurd g.1 (h0 j)
    · exact absurd g.1 (h0 j)
    · exact absurd g.1 (h0 j)
    all_goals simp [Anch, g.1, g.2.1, cOne, cTwo, cMid, cFin]
  · rcases colour_step hc hI.planar hR j with g | g | g | g | g | g | g | g | g
    · exact absurd g.1 (h0 j)
    · exact absurd g.1 (h0 j)
    · exact absurd g.1 (h0 j)
    · exact g.2.2.2
    · exact g.2.2.2
    · exact g.2.2
    · exact g.2.2.2
    · exact absurd g.2.1 hj
    · exact g.2.2

theorem anch_not_fin {i : Fin k} (h : Anch l i) : l i ≠ cFin := by
  rcases h with h | h <;> rw [h] <;> decide

/-- **O7 is proved.** -/
theorem planeHull : PlaneHullStmt := by
  classical
  intro τ k s c c' l l' h
  have hc := h.2.1
  have hI := h.2.2.1
  have hR := h.2.2.2
  have hc' := planeInj τ k s c c' l l' h
  by_cases hF : ∃ i, l' i = cFin
  · obtain ⟨h0, hA, hs⟩ := late h hF
    have hconv : ∀ i, Anch l' i → c' i ∉ convexHull ℝ (c' '' {j | j ≠ i ∧ Anch l' j}) := by
      intro i hi
      have e : c' '' {j | j ≠ i ∧ Anch l' j} = c '' {j | j ≠ i ∧ Anch l j} := by
        ext y
        constructor
        · rintro ⟨j, hj, rfl⟩
          exact ⟨j, ⟨hj.1, (hA j).1 hj.2⟩, (hs j (anch_not_fin hj.2)).symm⟩
        · rintro ⟨j, hj, rfl⟩
          have := (hA j).2 hj.2
          exact ⟨j, ⟨hj.1, this⟩, hs j (anch_not_fin this)⟩
      rw [e, hs i (anch_not_fin hi)]
      exact hI.conv i ((hA i).1 hi)
    have h3 : 3 ≤ (Finset.univ.filter (fun i => Anch l' i)).card := by
      refine hI.three.trans (Finset.card_le_card fun i hi => ?_)
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, (hA i).2 (hi.2.resolve_right fun h => h0 i h.1)⟩
    refine ⟨planar_of_three hc' _ h3 fun i hi => ?_, fun h => ?_, hconv,
      h3.trans (Finset.card_le_card fun i hi => ?_)⟩
    · have := hconv i (Finset.mem_filter.1 hi).2
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
    · obtain ⟨i, hi⟩ := hF
      exact absurd hi (h i)
    · rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, Or.inl hi.2⟩
  · push Not at hF
    have hq := quiet h hF
    have hF0 : ∀ i, l i ≠ cFin := by
      intro i hi
      rcases colour_step hc hI.planar hR i with g | g | g | g | g | g | g | g | g
      all_goals first | exact hF i g.2.1 | exact absurd (hi.symm.trans g.1) (by decide)
    have hext : ∀ i, Anch l' i → ExtIn c' i := by
      intro i hi
      apply corner_round hc hI.planar hq
      rcases colour_step hc hI.planar hR i with g | g | g | g | g | g | g | g | g
      · exact absurd hi (by unfold Anch; rw [g.2.1]; decide)
      · exact Or.inr (start_moves h g.1 g.2.1)
      · exact absurd hi (by unfold Anch; rw [g.2.1]; decide)
      · exact Or.inl ⟨g.2.2.2, hI.ext hF0 i (Or.inl g.1)⟩
      · exact Or.inl ⟨g.2.2.2, hI.ext hF0 i (Or.inl g.1)⟩
      · exact Or.inl ⟨g.2.2, hI.ext hF0 i (Or.inr g.1)⟩
      · exact absurd hi (by unfold Anch; rw [g.2.1]; decide)
      · exact absurd hi (by unfold Anch; rw [g.2.1]; decide)
      · exact absurd hi (by unfold Anch; rw [g.2.1]; decide)
    have h3 : 3 ≤ (Finset.univ.filter
        (fun i => Anch l' i ∨ (l' i = cSt ∧ ExtIn c' i))).card := by
      refine hI.three.trans (Finset.card_le_card fun i hi => ?_)
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      rcases colour_step hc hI.planar hR i with g | g | g | g | g | g | g | g | g
      · refine Or.inr ⟨g.2.1, corner_round hc hI.planar hq i (Or.inl ⟨g.2.2.2, ?_⟩)⟩
        rcases hi.2 with h | h
        · exact absurd h (by unfold Anch; rw [g.1]; decide)
        · exact h.2
      · exact Or.inl (Or.inl g.2.1)
      · -- a corner does not turn `mid`
        exfalso
        have hE : ExtIn c i := by
          rcases hi.2 with h | h
          · exact absurd h (by unfold Anch; rw [g.1]; decide)
          · exact h.2
        have his : i ∈ s := by
          by_contra his
          have := ((hR i).1 his).2
          rw [g.1, g.2.1] at this
          exact absurd this (by decide)
        rcases out_start hc hI.planar hR his g.1 with h' | h'
        · exact absurd (g.2.1.symm.trans h'.1) (by decide)
        · exact h'.2.1 (corner_view hE)
      · exact Or.inl (Or.inl g.2.1)
      · exact Or.inl (Or.inr g.2.1)
      · exact Or.inl (Or.inr g.2.1)
      · exfalso
        rcases hi.2 with h | h
        · exact absurd h (by unfold Anch; rw [g.1]; decide)
        · exact absurd (g.1.symm.trans h.1) (by decide)
      · exact absurd g.2.1 (hF i)
      · exact absurd g.2.1 (hF i)
    refine ⟨planar_of_three hc' _ h3 fun i hi => ?_, fun _ => hext, fun i hi hin => ?_, h3⟩
    · have hE : ExtIn c' i := by
        rcases (Finset.mem_filter.1 hi).2 with h | h
        · exact hext i h
        · exact h.2
      exact fun hin => hE (convexHull_mono (Set.image_mono fun j hj => hj.1) hin)
    · exact hext i hi (convexHull_mono (Set.image_mono fun j hj => hj.1) hin)

/-- **O8 is proved**: no move hides an anchor from a robot that is not yet an anchor or placed. -/
theorem planeSight : PlaneSightStmt := by
  intro τ k s c c' l l' h i hi j hj m hmj hmi hm
  have hc := h.2.1
  have hI := h.2.2.1
  have hR := h.2.2.2
  have hij : i ≠ j := by
    rintro rfl
    rcases hi with h | h <;> rcases hj with h' | h' <;> exact absurd (h.symm.trans h') (by decide)
  -- `j` has not moved
  have hj0 : (l j = cSt ∨ l j = cMid) ∧ c' j = c j := by
    rcases colour_step hc hI.planar hR j with g | g | g | g | g | g | g | g | g
    · exact ⟨Or.inl g.1, g.2.2.2⟩
    · rcases hj with h | h <;> exact absurd (g.2.1.symm.trans h) (by decide)
    · exact ⟨Or.inl g.1, g.2.2⟩
    · rcases hj with h | h <;> exact absurd (g.2.1.symm.trans h) (by decide)
    · rcases hj with h | h <;> exact absurd (g.2.1.symm.trans h) (by decide)
    · rcases hj with h | h <;> exact absurd (g.2.1.symm.trans h) (by decide)
    · exact ⟨Or.inr g.1, g.2.2.2⟩
    · rcases hj with h | h <;> exact absurd (g.2.1.symm.trans h) (by decide)
    · rcases hj with h | h <;> exact absurd (g.2.1.symm.trans h) (by decide)
  have hz := cross_openSegment hm
  -- `i` was an anchor and stayed, or has just made its move
  have hi0 : (Anch l i ∧ c' i = c i) ∨
      (l i = cSt ∧ CornerTo (c i) (pts (gview c l i)) (c' i)) := by
    rcases colour_step hc hI.planar hR i with g | g | g | g | g | g | g | g | g
    · exact absurd hi (by unfold Anch; rw [g.2.1]; decide)
    · exact Or.inr ⟨g.1, start_moves h g.1 g.2.1⟩
    · exact absurd hi (by unfold Anch; rw [g.2.1]; decide)
    · exact Or.inl ⟨Or.inl g.1, g.2.2.2⟩
    · exact Or.inl ⟨Or.inl g.1, g.2.2.2⟩
    · exact Or.inl ⟨Or.inr g.1, g.2.2⟩
    · exact absurd hi (by unfold Anch; rw [g.2.1]; decide)
    · exact absurd hi (by unfold Anch; rw [g.2.1]; decide)
    · exact absurd hi (by unfold Anch; rw [g.2.1]; decide)
  rcases stay_or_near h m with hm0 | hm0
  · rcases hi0 with ⟨hA, hi1⟩ | ⟨-, hi1⟩
    · -- nobody of the three moved
      rw [hm0, hj0.2, hi1] at hm
      exact hI.sight i hA j hj0.1 m hmj hmi hm
    · -- only the anchor moved
      obtain ⟨ho, t, ht, hx⟩ := cornerTo_near hi1
      apply clear_pair hc hij.symm hmi hmj.symm ho ht hx
      rw [hm0, hj0.2] at hz
      rw [← neg_eq_zero, ← hz]
      simp only [cross, PiLp.sub_apply]
      ring
  · rcases hi0 with ⟨hA, hi1⟩ | ⟨hS, hi1⟩
    · -- only the robot between them moved
      obtain ⟨ho, t, ht, hx⟩ := hm0
      apply clear_pair hc hmj.symm hmi.symm hij.symm ho ht hx
      rwa [hj0.2, hi1] at hz
    · -- both moved: nobody is placed, so the new points are corners
      have hF : ∀ i, l' i ≠ cFin := fun a ha => (late h ⟨a, ha⟩).1 i hS
      have hEm : ExtIn c' m := by
        rcases quiet h hF m with h' | h'
        · exfalso
          -- `m` stands still: again only the anchor moved
          obtain ⟨ho, t, ht, hx⟩ := cornerTo_near hi1
          apply clear_pair hc hij.symm hmi hmj.symm ho ht hx
          rw [h', hj0.2] at hz
          rw [← neg_eq_zero, ← hz]
          simp only [cross, PiLp.sub_apply]
          ring
        · exact corner_round hc hI.planar (quiet h hF) m (Or.inr h')
      have h1 : c' j ∈ c' '' {a | a ≠ m} := ⟨j, hmj.symm, rfl⟩
      have h2 : c' i ∈ c' '' {a | a ≠ m} := ⟨i, hmi.symm, rfl⟩
      exact hEm (segment_subset_convexHull h1 h2 (openSegment_subset_segment ℝ _ _ hm))

/-- **O9 is proved.** -/
theorem planeBase : PlaneBaseStmt := by
  classical
  intro τ k s c c' l l' h
  have hc := h.2.1
  have hI := h.2.2.1
  have hR := h.2.2.2
  by_cases hF : ∃ i, l' i = cFin
  · obtain ⟨h0, hA, hs⟩ := late h hF
    obtain ⟨b, hb, hb1, hb2⟩ := hI.base
    have hAP : anchP c' l' = anchP c l := by
      unfold anchP
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, (hA j).1 hj, (hs j (anch_not_fin hj)).symm⟩
      · rintro ⟨j, hj, rfl⟩
        have := (hA j).2 hj
        exact ⟨j, this, hs j (anch_not_fin this)⟩
    refine ⟨b, hb, fun j hj => ?_, fun j hj => ?_⟩
    · rw [hs j hj]
      apply hb1
      intro hjF
      apply hj
      rcases colour_step hc hI.planar hR j with g | g | g | g | g | g | g | g | g
      all_goals first | exact g.2.1 | exact absurd (hjF.symm.trans g.1) (by decide)
    · rw [hAP]
      rcases colour_step hc hI.planar hR j with g | g | g | g | g | g | g | g | g
      all_goals try exact absurd (hj.symm.trans g.2.1) (by decide)
      · rcases out_mid hc hR g.2.2.1 g.1 with h' | ⟨-, -, F, O', p', h1, h2, h3⟩
        · exact absurd (hj.symm.trans h'.2.1) (by decide)
        · have hv := (view_planar (l := l) hc j).2 hI.planar
          rw [← h1, ← h2, pts_imgV, planar_img] at hv
          refine ⟨F, O', p', hv, ?_, ?_, h3.symm⟩
          · rw [h1]
            exact anch_gview fun i hi => hI.sight i hi j (Or.inr g.1)
          · rw [h2, hb1 j (by rw [g.1]; decide)]
      · rw [g.2.2]
        exact hb2 j g.1
  · push Not at hF
    exact ⟨c', planeInj τ k s c c' l l' h, fun _ _ => rfl, fun j hj => absurd hj (hF j)⟩

end Plane

/-! ## The assembly (proved) -/

/-- **One round keeps the invariant**, from O6 to O9. -/
theorem plane_step (h6 : PlaneInjStmt) (h7 : PlaneHullStmt) (h8 : PlaneSightStmt)
    (h9 : PlaneBaseStmt) {τ : Targets} {k : ℕ} {s : Set (Fin k)} {c c' : Config k}
    {l l' : Fin k → Fin 5} (h : PlaneRound τ s c c' l l') :
    Function.Injective c' ∧ PlaneInv τ c' l' := by
  obtain ⟨a, b, d, e⟩ := h7 τ k s c c' l l' h
  exact ⟨h6 τ k s c c' l l' h, a, cert_step h.2.1 h.2.2.1 h.2.2.2, fin_step h.2.1 h.2.2.1 h.2.2.2,
    b, d, e, h8 τ k s c c' l l' h, h9 τ k s c c' l l' h⟩

/-- **The invariant holds when the robots leave the line** (or start off a line). -/
theorem plane_start (h3 : ThreeCornersStmt) (τ : Targets) {k : ℕ} {c : Config k}
    {l : Fin k → Fin 5} (hc : Function.Injective c) (hP : PlanarC c) (hl : ∀ i, l i = cSt) :
    PlaneInv τ c l := by
  classical
  have hA : ∀ i, ¬ Anch l i := by
    intro i h
    unfold Anch at h
    rw [hl i] at h
    exact absurd h (by decide)
  have hne : ∀ i q, q ≠ cSt → l i ≠ q := fun i q hq h => hq (h.symm.trans (hl i))
  refine ⟨hP, ?_, ?_, fun _ i h => absurd h (hA i), fun i h => absurd h (hA i), ?_,
    fun i h => absurd h (hA i), c, hc, fun _ _ => rfl, ?_⟩
  · rintro ⟨i, hi⟩
    exact absurd hi (hne i _ (by decide))
  · rintro ⟨i, hi⟩
    exact absurd hi (hne i _ (by decide))
  · refine (h3 k c hc hP).trans (Finset.card_le_card fun i hi => ?_)
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, Or.inr ⟨hl i, hi.2⟩⟩
  · intro j hj
    exact absurd hj (hne j _ (by decide))

/-- On a line with every robot `start`, every robot stays `start`. -/
theorem line_colour {τ : Targets} {k : ℕ} {s : Set (Fin k)} {c c' : Config k}
    {l l' : Fin k → Fin 5} (hc : Function.Injective c) (hP : ¬ PlanarC c) (hl : ∀ i, l i = cSt)
    (hR : Round τ s c l c' l') (i : Fin k) : l' i = cSt := by
  by_cases hi : i ∈ s
  · exact ((((hR i).2 hi).1 ((own_mem hc).2 (hl i))).1 fun h => hP ((view_planar hc i).1 h)).1
  · rw [((hR i).1 hi).2, hl i]

/-- Two robots are on one line. -/
theorem not_planar_two {k : ℕ} (hk : k ≤ 2) (c : Config k) : ¬ PlanarC c := by
  rintro ⟨i, j, m, h⟩
  have h3 : i = m ∨ j = m ∨ i = j := by
    have := i.2; have := j.2; have := m.2
    by_contra hn
    push Not at hn
    obtain ⟨a, b, d⟩ := hn
    have a' := fun h => a (Fin.ext h)
    have b' := fun h => b (Fin.ext h)
    have d' := fun h => d (Fin.ext h)
    omega
  apply h
  rcases h3 with rfl | rfl | rfl <;> simp only [cross, PiLp.sub_apply] <;> ring

/-- The state of a run: distinct points, and on one line with every robot `start`, or the
invariant. -/
def State (τ : Targets) {k : ℕ} (c : Config k) (l : Fin k → Fin 5) : Prop :=
  Function.Injective c ∧ ((¬ PlanarC c ∧ ∀ i, l i = cSt) ∨ PlaneInv τ c l)

/-- The obligations other than the choice of the targets, together. -/
structure Obligations : Prop where
  /-- O2 -/
  cornerExists : CornerExistsStmt
  /-- O3 -/
  threeCorners : ThreeCornersStmt
  /-- O4 -/
  lineStep : LineStepStmt
  /-- O5 -/
  lineMove : LineMoveStmt
  /-- O6 -/
  planeInj : PlaneInjStmt
  /-- O7 -/
  planeHull : PlaneHullStmt
  /-- O8 -/
  planeSight : PlaneSightStmt
  /-- O9 -/
  planeBase : PlaneBaseStmt
  /-- O10 -/
  settled : SettledStmt

/-- An abstract run: a fair schedule is not needed here, only the epochs. -/
structure ARun (τ : Targets) (k : ℕ) where
  /-- the activated sets -/
  σ : MobilityMatters.Schedule.RoundSchedule (Fin k)
  /-- the points -/
  c : ℕ → Config k
  /-- the colours -/
  l : ℕ → Fin k → Fin 5
  /-- distinct starting points -/
  inj : Function.Injective (c 0)
  /-- every robot starts with `start` -/
  start : ∀ i, l 0 i = cSt
  /-- every step is a round -/
  round : ∀ t, Round τ (σ t) (c t) (l t) (c (t + 1)) (l (t + 1))

section Epochs
variable {τ : Targets} {k : ℕ}

theorem state_step (H : Obligations) (hτ : Good τ) {s : Set (Fin k)} {c c' : Config k}
    {l l' : Fin k → Fin 5} (h : State τ c l) (hR : Round τ s c l c' l') : State τ c' l' := by
  obtain ⟨hc, ⟨hP, hl⟩ | hI⟩ := h
  · obtain ⟨h1, h2⟩ := H.lineStep τ k s c c' l l' hc hP hl hR
    have hl' := line_colour hc hP hl hR
    refine ⟨h1, ?_⟩
    by_cases hP' : PlanarC c'
    · exact Or.inr (plane_start H.threeCorners τ h1 hP' hl')
    · exact Or.inl ⟨hP', hl'⟩
  · obtain ⟨h1, h2⟩ := plane_step H.planeInj H.planeHull H.planeSight H.planeBase
      ⟨hτ, hc, hI, hR⟩
    exact ⟨h1, Or.inr h2⟩

theorem state_run (H : Obligations) (hτ : Good τ) (r : ARun τ k) :
    ∀ t, State τ (r.c t) (r.l t) := by
  intro t
  induction t with
  | zero =>
    refine ⟨r.inj, ?_⟩
    by_cases hP : PlanarC (r.c 0)
    · exact Or.inr (plane_start H.threeCorners τ r.inj hP r.start)
    · exact Or.inl ⟨hP, r.start⟩
  | succ t ih => exact state_step H hτ ih (r.round t)

/-- A property kept by every round lasts. -/
theorem lasts {C : ℕ → Prop} (h : ∀ t, C t → C (t + 1)) {a b : ℕ} (hab : a ≤ b) (ha : C a) :
    C b := by
  induction hab with
  | refl => exact ha
  | step _ ih => exact h _ ih

/-- A property every robot gets when activated, and keeps, holds for all after an epoch. -/
theorem epoch_all {σ : MobilityMatters.Schedule.RoundSchedule (Fin k)} {C : ℕ → Fin k → Prop}
    {a b : ℕ} (he : RoundEpoch σ a b) (hkeep : ∀ t ≥ a, ∀ i, C t i → C (t + 1) i)
    (hget : ∀ t ≥ a, ∀ i ∈ σ t, C (t + 1) i) {t : ℕ} (ht : b ≤ t) (i : Fin k) : C t i := by
  obtain ⟨r, har, hrb, hi⟩ := he.2 i
  have h1 : r + 1 ≤ t := by omega
  induction t, h1 using Nat.le_induction with
  | base => exact hget r har i hi
  | succ n hn ih =>
    by_cases hb : b ≤ n
    · exact hkeep n (by omega) i (ih hb)
    · have : n + 1 = b := by omega
      have hrec : ∀ m, r + 1 ≤ m → C m i := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => exact hget r har i hi
        | succ m hm ih => exact hkeep m (by omega) i ih
      exact hrec _ (by omega)

/-- **All robots on one line stays so for less than one epoch** (three or more robots). -/
theorem epoch_one (H : Obligations) (hτ : Good τ) (r : ARun τ k) (hk : 3 ≤ k) {u : ℕ}
    (he : RoundEpoch r.σ 0 u) : PlaneInv τ (r.c u) (r.l u) := by
  by_contra hn
  have hS := state_run H hτ r
  have hback : ∀ t ≤ u, ¬ PlanarC (r.c t) ∧ ∀ i, r.l t i = cSt := by
    intro t ht
    rcases (hS t).2 with h | h
    · exact h
    · exfalso
      apply hn
      refine lasts (C := fun t => PlaneInv τ (r.c t) (r.l t)) (fun t h => ?_) ht h
      exact (plane_step H.planeInj H.planeHull H.planeSight H.planeBase
        ⟨hτ, (hS t).1, h, r.round t⟩).2
  have hsame : ∀ t ≤ u, r.c t = r.c 0 := by
    intro t
    induction t with
    | zero => exact fun _ => rfl
    | succ t ih =>
      intro ht
      have h := hback t (by omega)
      rcases (H.lineStep τ k _ _ _ _ _ (hS t).1 h.1 h.2 (r.round t)).2 with h' | h'
      · exact h'.trans (ih (by omega))
      · exact absurd h' (hback (t + 1) ht).1
  obtain ⟨i, hi⟩ := H.lineMove k (r.c 0) (r.l 0) hk r.inj (hback 0 (Nat.zero_le _)).1 r.start
  obtain ⟨t, -, htu, hit⟩ := he.2 i
  have hR := r.round t
  have hl : r.l t = r.l 0 := funext fun j => ((hback t htu.le).2 j).trans (r.start j).symm
  rw [hsame t htu.le, hl] at hR
  exact hi τ _ _ _ hR hit (congrFun (hsame (t + 1) htu) i)

/-- **The run is over after four epochs**: from then on nobody moves and all robots see each
other. -/
theorem done_after_four (H : Obligations) (hτ : Good τ) (r : ARun τ k) (hk : 2 ≤ k) {T : ℕ}
    (hT : EpochsBetween r.σ 4 0 T) :
    (∀ t ≥ T, r.c t = r.c T) ∧ ∀ i j, i ≠ j → SeesOpaque (r.c T) i j := by
  have hS := state_run H hτ r
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · -- two robots: nobody ever moves
    have hnp : ∀ t, ¬ PlanarC (r.c t) := fun t => not_planar_two (by omega) _
    have hst : ∀ t, ∀ i, r.l t i = cSt := by
      intro t
      rcases (hS t).2 with h | h
      · exact h.2
      · exact absurd h.planar (hnp t)
    have hsame : ∀ t, r.c (t + 1) = r.c t := fun t =>
      ((H.lineStep τ k _ _ _ _ _ (hS t).1 (hnp t) (hst t) (r.round t)).2).resolve_right
        (hnp (t + 1))
    refine ⟨fun t ht => ?_, fun i j hij m hmi hmj => ?_⟩
    · exact lasts (C := fun t => r.c t = r.c T) (fun t h => (hsame t).trans h) ht rfl
    · exfalso
      have := i.2; have := j.2; have := m.2
      have a' := fun h => hij (Fin.ext h)
      have b' := fun h => hmi (Fin.ext h)
      have d' := fun h => hmj (Fin.ext h)
      omega
  · obtain ⟨u1, e1, u2, e2, u3, e3, u4, e4, h4⟩ := hT
    have hI : ∀ t ≥ u1, PlaneInv τ (r.c t) (r.l t) := fun t ht =>
      lasts (C := fun t => PlaneInv τ (r.c t) (r.l t))
        (fun t h => (plane_step H.planeInj H.planeHull H.planeSight H.planeBase
          ⟨hτ, (hS t).1, h, r.round t⟩).2) ht (epoch_one H hτ r hk3 e1)
    have hcol : ∀ t ≥ u1, ∀ i, _ := fun t ht i =>
      colour_step (hS t).1 (hI t ht).planar (r.round t) i
    -- epoch 2: nobody shows `start`
    have h2 : ∀ t ≥ u2, ∀ i, r.l t i ≠ cSt := fun t ht i =>
      epoch_all (C := fun t i => r.l t i ≠ cSt) e2
        (fun t ht i h h' => by
          rcases hcol t ht i with g | g | g | g | g | g | g | g | g
          · exact h g.1
          all_goals exact absurd (h'.symm.trans g.2.1) (by decide))
        (fun t ht i hi h' => by
          rcases hcol t ht i with g | g | g | g | g | g | g | g | g
          · exact g.2.2.1 hi
          all_goals exact absurd (h'.symm.trans g.2.1) (by decide)) ht i
    have hu2 : u1 ≤ u2 := e2.1
    have hu3 : u2 ≤ u3 := e3.1
    have hu4 : u3 ≤ u4 := e4.1
    have h4' : u4 ≤ T := h4
    -- epoch 3: nobody shows `corner1`
    have h3 : ∀ t ≥ u3, ∀ i, r.l t i ≠ cOne := fun t ht i =>
      epoch_all (C := fun t i => r.l t i ≠ cOne) e3
        (fun t ht i h h' => by
          rcases hcol t (by omega) i with g | g | g | g | g | g | g | g | g
          · exact h2 t ht i g.1
          · exact h2 t ht i g.1
          · exact h2 t ht i g.1
          · exact h g.1
          all_goals exact absurd (h'.symm.trans g.2.1) (by decide))
        (fun t ht i hi h' => by
          rcases hcol t (by omega) i with g | g | g | g | g | g | g | g | g
          · exact h2 t ht i g.1
          · exact h2 t ht i g.1
          · exact h2 t ht i g.1
          · obtain ⟨j, hj⟩ := g.2.2.1 hi
            exact h2 t ht j hj
          all_goals exact absurd (h'.symm.trans g.2.1) (by decide)) ht i
    -- so some robot shows `corner2`, and every `mid` robot sees it
    have h3' : ∀ t ≥ u3, ∀ i, r.l t i = cMid → ∃ y, (y, cTwo) ∈ gview (r.c t) (r.l t) i := by
      classical
      intro t ht i hi
      have hthree := (hI t (by omega)).three
      obtain ⟨j, hj⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) hthree)
      rw [Finset.mem_filter] at hj
      have hj2 : r.l t j = cTwo := by
        rcases hj.2 with (h | h) | h
        · exact absurd h (h3 t ht j)
        · exact h
        · exact absurd h.1 (h2 t (by omega) j)
      have hs := (hI t (by omega)).sight j (Or.inr hj2) i (Or.inr hi)
      exact ⟨r.c t j, mem_gview.2 ⟨j, Or.inr hs, by rw [hj2]⟩⟩
    -- epoch 4: nobody shows `mid`
    have h5 : ∀ t ≥ u4, ∀ i, r.l t i ≠ cMid := fun t ht i =>
      epoch_all (C := fun t i => r.l t i ≠ cMid) e4
        (fun t ht i h h' => by
          rcases hcol t (by omega) i with g | g | g | g | g | g | g | g | g
          · exact h2 t (by omega) i g.1
          · exact h2 t (by omega) i g.1
          · exact h2 t (by omega) i g.1
          · exact absurd (h'.symm.trans g.2.1) (by decide)
          · exact absurd (h'.symm.trans g.2.1) (by decide)
          · exact absurd (h'.symm.trans g.2.1) (by decide)
          · exact h g.1
          · exact h g.1
          · exact absurd (h'.symm.trans g.2.1) (by decide))
        (fun t ht i hi h' => by
          rcases hcol t (by omega) i with g | g | g | g | g | g | g | g | g
          · exact h2 t (by omega) i g.1
          · exact h2 t (by omega) i g.1
          · exact h2 t (by omega) i g.1
          · exact absurd (h'.symm.trans g.2.1) (by decide)
          · exact absurd (h'.symm.trans g.2.1) (by decide)
          · exact absurd (h'.symm.trans g.2.1) (by decide)
          · exact g.2.2.1 hi (h3' t ht i g.1)
          · exact absurd (h'.symm.trans g.2.1) (by decide)
          · exact absurd (h'.symm.trans g.2.1) (by decide)) ht i
    refine ⟨fun t ht => ?_, H.settled τ k _ _ hτ (hS T).1 (hI T (by omega))
      fun i => ⟨h2 T (by omega) i, h5 T h4' i⟩⟩
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      rw [← ih]
      funext i
      rcases hcol t (by omega) i with g | g | g | g | g | g | g | g | g
      · exact absurd g.1 (h2 t (by omega) i)
      · exact absurd g.1 (h2 t (by omega) i)
      · exact absurd g.1 (h2 t (by omega) i)
      · exact g.2.2.2
      · exact g.2.2.2
      · exact g.2.2
      · exact absurd g.1 (h5 t (by omega) i)
      · exact absurd g.1 (h5 t (by omega) i)
      · exact g.2.2

end Epochs

/-! ## The engine bridge (proved) -/

/-- The round runs of the program run by `k` robots on the instance `inst`. -/
abbrev Run (τ : Targets) (k : ℕ) (inst : PlaneInstance k) :=
  PlaneRun axes_lights (((prog τ).run k).at inst.pattern)

/-- The positions at round `t`. -/
def pos {τ : Targets} {k : ℕ} {inst : PlaneInstance k} (e : Run τ k inst) (t : ℕ) : Config k :=
  fun i => (e.conf t i).1.1

/-- The colours at round `t`. -/
def col {τ : Targets} {k : ℕ} {inst : PlaneInstance k} (e : Run τ k inst) (t : ℕ) :
    Fin k → Fin 5 :=
  fun i => (e.conf t i).1.2

open Classical in
/-- The local view of robot `i` in frame `F`, as the engine gives it. -/
noncomputable def locView {k : ℕ} (F : Frame) (c : Config k) (l : Fin k → Fin 5) (i : Fin k) :
    View :=
  ((F.toLocal (c i), l i) ::ₘ
    (sightRobots Visibility.unlimited (fun c i j => SeesOpaque c i j) c i).val.map
      (fun j => (F.toLocal (c j), l j))).toFinset

theorem locView_image {k : ℕ} (F : Frame) (c : Config k) (l : Fin k → Fin 5) (i : Fin k) :
    imgV F (locView F c l i) = gview c l i := by
  classical
  ext ⟨x, a⟩
  simp only [imgV, locView, gview, Finset.mem_image, Multiset.mem_toFinset, Multiset.mem_cons,
    Multiset.mem_map, Finset.mem_val, sightRobots, visibleRobots, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨u, b, hu, rfl, rfl⟩
    rcases hu with ⟨rfl, rfl⟩ | ⟨j, ⟨⟨hji, -⟩, hs⟩, rfl, rfl⟩
    · exact ⟨i, Or.inl rfl, by rw [Frame.toGlobal_toLocal], rfl⟩
    · exact ⟨j, Or.inr hs, by rw [Frame.toGlobal_toLocal], rfl⟩
  · rintro ⟨j, hj, rfl, rfl⟩
    by_cases hji : j = i
    · subst hji
      exact ⟨F.toLocal (c j), l j, Or.inl ⟨rfl, rfl⟩, Frame.toGlobal_toLocal _ _, rfl⟩
    · refine ⟨F.toLocal (c j), l j, Or.inr ⟨j, ⟨⟨hji, trivial⟩, ?_⟩, rfl, rfl⟩,
        Frame.toGlobal_toLocal _ _, rfl⟩
      rcases hj with h | h
      · exact absurd h hji
      · exact h

/-- **One round of a fault-free engine run is a round of the rule.** -/
theorem engine_round (h2 : CornerExistsStmt) {τ : Targets} {k : ℕ} {inst : PlaneInstance k}
    (e : Run τ k inst) (hNF : NoFaults e) (t : ℕ) :
    Round τ (e.sched t) (pos e t) (col e t) (pos e (t + 1)) (col e (t + 1)) := by
  intro i
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have h := RelaxedExecution.inactive_unchanged (hNF t i) hi
    unfold pos col
    rw [h]
    exact ⟨rfl, rfl⟩
  · set F := (e.adv t).frames i with hF
    have h : pos e (t + 1) i = F.toGlobal
          (rule τ (F.toLocal (pos e t i)) (locView F (pos e t) (col e t) i)).2 ∧
        col e (t + 1) i =
          (rule τ (F.toLocal (pos e t i)) (locView F (pos e t) (col e t) i)).1 := by
      have h := hNF t i
      unfold RelaxedExecution.FollowsStep at h
      unfold pos col
      rw [h]
      simp only [step, hi, ↓reduceIte]
      exact ⟨rfl, rfl⟩
    rw [h.1, h.2]
    have := rule_out τ F (F.toLocal (pos e t i)) (locView F (pos e t) (col e t) i) h2
    rwa [Frame.toGlobal_toLocal, locView_image] at this

/-- An admitted engine run as an abstract run. -/
noncomputable def toARun (h2 : CornerExistsStmt) {τ : Targets} {k : ℕ} {inst : PlaneInstance k}
    (hinj : Function.Injective inst.start) (e : Run τ k inst) (hNF : NoFaults e)
    (h0 : ∀ i, pos e 0 i = inst.start i ∧ col e 0 i = cSt) : ARun τ k where
  σ := e.sched
  c := pos e
  l := col e
  inj := by
    intro i j hij
    rw [(h0 i).1, (h0 j).1] at hij
    exact hinj hij
  start := fun i => (h0 i).2
  round := engine_round h2 e hNF

/-- **The assembly**: from the ten named statements, the statement of hub task #1918
(`Solver.twelve_colour_solver_exists`), with 5 colours and `C = 4`. -/
theorem solver_of_design (h1 : GenericStmt) (H : Obligations) :
    ∃ u : model_lights.Algo, ∃ C : ℕ, ∀ w : model_lights.World,
      model_lights.admits u w →
        model_lights.coloursAt u w ≤ 12 ∧ model_lights.Solves u w ∧
        model_lights.timeBounded u w ∧ model_lights.time u w ≤ C := by
  obtain ⟨τ, hτ⟩ := h1
  refine ⟨algo τ, 4, ?_⟩
  rintro ⟨⟨k, inst⟩, hwf⟩ -
  have hT : TeamOk goal_lights.team k := hwf.1
  have hk : 2 ≤ k := hT
  have hinj : Function.Injective inst.start := hwf.2.2
  have hne : ¬ (parts_lights.readings axes_lights goal_lights).events :=
    fun h => Assumptions.Model.Scheduler.Ssync.eventGuard_iff.1 h.1
  have hrun : Compose.uniformRun axes_lights goal_lights
      (parts_lights.readings axes_lights goal_lights)
      (parts_lights.admitsIdle axes_lights goal_lights rfl) (algo τ) () k =
      ⟨k, (prog τ).run k, (algo τ).2 k hT⟩ := by
    unfold Compose.uniformRun
    exact dite_eq_left hT
  -- every admitted run is over after four epochs
  have key : ∀ e : Run τ k inst,
      Compose.Admitted (parts_lights.readings axes_lights goal_lights) ((prog τ).run k) rfl
        inst e → (∀ t, Function.Injective (pos e t)) ∧ ∀ T, EpochsBetween e.sched 4 0 T →
          (∀ t ≥ T, pos e t = pos e T) ∧ ∀ i j, i ≠ j → SeesOpaque (pos e T) i j := by
    rintro e ⟨h0, -, -, hf⟩
    have hNF : NoFaults e := (Compose.Parts.none_holdsRun parts_lights e rfl).1 hf
    have h0' : ∀ i, pos e 0 i = inst.start i ∧ col e 0 i = cSt := by
      intro i
      unfold pos col
      rw [h0]
      exact ⟨rfl, rfl⟩
    let r := toARun H.cornerExists hinj e hNF h0'
    exact ⟨fun t => (state_run H hτ r t).1, fun T hT => done_after_four H hτ r hk hT⟩
  have hbound : Compose.TimeBound (parts_lights.readings axes_lights goal_lights)
      ((prog τ).run k) ⟨k, inst⟩ 4 := by
    intro h e he T hT
    obtain ⟨h1, h2⟩ := key e he
    obtain ⟨h3, h4⟩ := h2 T hT
    show mutualVisibilityFrom .terminating Finset.univ (pos e) T
    refine ⟨fun t i _ j _ hij h => hij (h1 t h), fun i _ t ht => congrFun (h3 t ht) i,
      fun t ht i _ j _ hij => ?_⟩
    rw [h3 t ht]
    exact h4 i j hij
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (parts_lights.readings axes_lights goal_lights).colours
      (Compose.uniformRun axes_lights goal_lights
        (parts_lights.readings axes_lights goal_lights)
        (parts_lights.admitsIdle axes_lights goal_lights rfl) (algo τ) () k).2.1.c ≤ 12
    rw [hrun]
    show (5 : ℕ) ≤ 12
    norm_num
  · show (Compose.modelOf axes_lights goal_lights
        (parts_lights.readings axes_lights goal_lights)).Solves
      (Compose.uniformRun axes_lights goal_lights
        (parts_lights.readings axes_lights goal_lights)
        (parts_lights.admitsIdle axes_lights goal_lights rfl) (algo τ) () k) ⟨⟨k, inst⟩, hwf⟩
    rw [hrun]
    refine ⟨rfl, ?_⟩
    rw [ite_eq_right hne]
    intro h e he0 hs hf hfa
    have hfair : e.sched.Fair := hs.2
    obtain ⟨T, hT⟩ := exists_epochsBetween hfair 4 0
    have hg : mutualVisibilityFrom .terminating Finset.univ (pos e) T :=
      hbound h e ⟨he0, hs, hf, hfa⟩ T hT
    show mutualVisibilityHolds .terminating (pos e)
    exact mutualVisibilityFrom_univ (r := .terminating) hg
  · show (Compose.modelOf axes_lights goal_lights
        (parts_lights.readings axes_lights goal_lights)).timeBounded
      (Compose.uniformRun axes_lights goal_lights
        (parts_lights.readings axes_lights goal_lights)
        (parts_lights.admitsIdle axes_lights goal_lights rfl) (algo τ) () k) ⟨⟨k, inst⟩, hwf⟩
    rw [hrun]
    have hex : ∃ m, Compose.TimeBound (parts_lights.readings axes_lights goal_lights)
        ((prog τ).run k) ⟨k, inst⟩ m := ⟨4, hbound⟩
    exact hex
  · show (Compose.modelOf axes_lights goal_lights
        (parts_lights.readings axes_lights goal_lights)).time
      (Compose.uniformRun axes_lights goal_lights
        (parts_lights.readings axes_lights goal_lights)
        (parts_lights.admitsIdle axes_lights goal_lights rfl) (algo τ) () k) ⟨⟨k, inst⟩, hwf⟩ ≤ 4
    rw [hrun]
    show Compose.leastBound (Compose.TimeBound (parts_lights.readings axes_lights goal_lights)
      ((prog τ).run k) ⟨k, inst⟩) ≤ 4
    classical
    unfold Compose.leastBound
    have hex : ∃ m, Compose.TimeBound (parts_lights.readings axes_lights goal_lights)
        ((prog τ).run k) ⟨k, inst⟩ m := ⟨4, hbound⟩
    rw [dite_eq_left hex]
    exact Nat.find_min' _ hbound

/-- **O2 to O10 hold.** -/
theorem obligations : Obligations where
  cornerExists := cornerExists
  threeCorners := threeCorners
  lineStep := lineStep
  lineMove := lineMove
  planeInj := planeInj
  planeHull := planeHull
  planeSight := planeSight
  planeBase := planeBase
  settled := settled

/-- **A twelve-colour, constant-time solver exists**: the statement of hub task #1918, with 5
colours and at most 4 epochs, by our own program with a target function that is not computable. -/
theorem solver_exists :
    ∃ u : model_lights.Algo, ∃ C : ℕ, ∀ w : model_lights.World,
      model_lights.admits u w →
        model_lights.coloursAt u w ≤ 12 ∧ model_lights.Solves u w ∧
        model_lights.timeBounded u w ∧ model_lights.time u w ≤ C :=
  solver_of_design generic obligations

end MobilityMatters.Survey.MutualVisibility.Lights.Sharma2016Complete.ProtocolTwo
