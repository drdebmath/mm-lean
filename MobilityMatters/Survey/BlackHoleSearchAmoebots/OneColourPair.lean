module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.OneColourUnequal

@[expose] public section

/-!
# One colour and the proximity goal: a pair with equal rotations that leaves the third particle

Hub task #7405 (continues #7398). Model: `model_proximity` of `ParticleModel.lean`, unchanged, with its
declared restrictions (three particles, no Δ start), rotations fixed for the run. Source:
[DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages. The source gives the particles a common
chirality only (p. 3), so the adversary chooses the three rotations.

| Source | Lean name | Status |
|---|---|---|
| Corollary 2, second half (p. 6): 3 particles, 1 colour, proximity goal; row `obligation_lb_DiLuna2026Proximity_proximity_1` | `cor2_three_one` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| not in the source: a rule whose pair with equal rotations goes to a straight side and comes back to the third particle, again and again, each time one step deeper | `oneColourPair_shuttle` | PROVED for rotations `c, c, c + κ`, all `c` and `κ`, and every fair sequence of separate looks and moves. Hypotheses: the half-plane `x ≤ 0`, no black hole; the start `OneColourPair.start` |
| the same in the runs of the model (fair asynchronous scheduler, p. 4) | `oneColourPair_shuttle_model` | PROVED for every admissible run with these rotations, on admitted instances, for any number `N` of rounds. Hypotheses: the black hole `h` has `h.1 ≤ 0` and is not in the rows `-2, -1, 0`; the area depends on `N` and `h` |
| not in the source: each of the three outcomes of `oneColourUnequal_side` occurs, for one rule at one side | `oneColourPair_three_outcomes` | PROVED for all rotations with `K 1 = K 0`, for example `0, 0, 3` and `0, 0, 1`. Round robin; side `x = 0`; one start for each outcome; the rule depends on the rotations and is not claimed to solve any instance |
| not in the source: a solver has none of these outcomes for some unequal triple | - | NOT FORMALISED; open |
| not in the source: three different rotations; rules whose lone particle walks | - | NOT FORMALISED |

**No survey row is proved here.** The rules of this file are not solvers and do not refute Corollary 2.

## What this says about the plan of #7398

`oneColourUnequal_side` leaves three outcomes for a solver with rotations `c, c, c + 3`. The question was
whether the third one can be excluded: the two particles with equal rotations are together, the third
one waits alone, deeper and deeper. **It occurs** for a rule whose lone particles stay, and so do the other
two. So `LoneStays`, the rotations and the side alone exclude none of them. An exclusion must use more of
the hypothesis that the rule solves every admitted instance, for example several sides, areas or starts.
The same holds for every other rotation of the third particle.

Two particles with opposite rotations can be held by the scheduler (`OneColourUnequal.held`). Two
particles with equal rotations cannot always be held: in each configuration of the walk below exactly one
particle is enabled, so the schedule does not matter.

## The rule `shuttle c κ`

A particle acts only if the contracted fellows it sees are exactly those of an entry of the table `tab κ`,
and it sees nobody expanded. Let the third particle be at depth `n`.
* `play_out`: the group stands together (`Beside n`). The third particle goes to depth `n + 1`, the pair
  goes away.
* `walk_right`: the pair goes to the right in one row, one behind the other.
* `walk_turn`: the front particle reads the boundary two steps ahead and goes down.
* `walk_left`: the pair goes to the left in two rows.
* `play_in`: it meets the third particle, and the group stands together (`Beside (n + 1)`).
The walk of the pair (`walkTab`) is the same for every `κ`; what the three do near each other (`extra κ`) is not.

## The proof

* `okC_cell`, `dec_con`: the decision depends only on the displacements of the fellows (`pk`), so the steps
  near each other are computed once, for all depths (`play_path`); out of sight is out of sight (`pk_far`).
* `dec_exd`: while one particle is expanded, the others stay.
* `Go.run`: if only one particle is enabled, every fair sequence of looks and moves leads to the next
  configuration; a stale decision is a decision to stay. (`wait` follows `OneColourMotions.await`, which is
  for the rule `sweeper`.) `visits`: a walk is followed step by step.
* `model_run`: as long as nobody enters the black hole, a run of the model is such a motion.
* `cycle_period`: a group that repeats its steps up to a translation has a periodic round robin.

## The search

About 17 CPU-minutes, `ownscratch/lane6/t7405` (`s.py`, `g.cpp`, `h.cpp`): depth-first search over partial
tables in which exactly one particle is enabled in each configuration. It found the tables; the proofs
do not depend on it.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace OneColourPair

open Fresh OneColourFixedOpp OneColourProximity OneColourSide

/-! ## The rule -/

/-- One path of two steps to each of the 18 nodes within two hops. -/
def paths : List (ZMod 6 × ZMod 6) :=
  [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),
   (5, 1), (0, 2), (1, 3), (2, 4), (3, 5), (4, 0)]

/-- The displacement of a path in the frame with rotation `k`. -/
def pos (k : ZMod 6) (q : ZMod 6 × ZMod 6) : Node := dirVec (k + q.1) + dirVec (k + q.2)

/-- An entry of a table: the particle sees contracted fellows exactly at the nodes `ps`; `far` is a
condition on the node two steps ahead in direction `0` (`some true`: it is a boundary node); `d` is the
direction of the expansion. -/
structure Ent where
  ps : List Node
  far : Option Bool
  d : ZMod 6

/-- Does a cell fit, if a contracted fellow is expected there (`true`) or nobody (`false`)? -/
def okC : Cell 1 → Bool → Bool
  | .contracted _, b => b
  | .expanded _ _, _ => false
  | _, b => !b

/-- Does the entry expect a fellow at the end of the path? -/
def wants (e : Ent) (q : ZMod 6 × ZMod 6) : Bool := e.ps.any fun p => decide (p = pos 0 q)

/-- The condition on the boundary. -/
def wall (e : Ent) (w : Bool) : Bool :=
  match e.far with
  | none => true
  | some b => b == w

/-- Does the entry fit the view? The table is written for the frame with rotation `c`. -/
def fits (c : ZMod 6) (v : View 1) (e : Ent) : Bool :=
  (paths.all fun q => okC (v.far (q.1 - c) (q.2 - c)) (wants e q)) &&
    wall e (OneColourMotions.isB (v.far (0 - c) (0 - c)))

/-- The rule of a table: the first entry that fits, else stay. -/
def rule (T : List Ent) (c : ZMod 6) (v : View 1) : Option (Fin 1) × Silbot.Action :=
  match T.find? (fits c v) with
  | none => (none, .stay)
  | some e => (none, .expand (e.d - c))

/-- **The walk of the pair**, one table for all rotations of the third particle: to the right in one row,
to the left in two rows, and the turn when the front particle reads the boundary. -/
def walkTab : List Ent :=
  [⟨[(-1, 0)], some false, 0⟩, ⟨[(-1, 0)], some true, 4⟩, ⟨[(2, 0)], none, 0⟩,
   ⟨[(0, -1)], none, 3⟩, ⟨[(-1, 1)], none, 3⟩]

/-- What the three particles do near each other; it depends on the rotation of the third particle
relative to the pair. -/
def extra : ZMod 6 → List Ent
  | 0 => [⟨[(-2, 0), (-1, 0)], none, 4⟩, ⟨[(-2, 1), (2, 0)], none, 0⟩,
      ⟨[(-2, 2), (-1, 1)], none, 3⟩, ⟨[(-2, 2), (0, 1)], none, 2⟩,
      ⟨[(-1, -1), (1, -1)], none, 4⟩, ⟨[(-1, 1), (0, -1)], none, 3⟩,
      ⟨[(-1, 1), (1, 0)], none, 3⟩, ⟨[(-1, 1), (2, 0)], none, 0⟩,
      ⟨[(0, -1), (1, -2)], none, 3⟩, ⟨[(0, -1), (2, -1)], none, 3⟩,
      ⟨[(1, 0), (2, -1)], none, 4⟩]
  | 1 => [⟨[(2, -1)], none, 1⟩, ⟨[(-2, 0), (-1, 0)], none, 4⟩, ⟨[(-2, 0), (-1, 1)], none, 0⟩,
      ⟨[(-2, 0), (2, -1)], none, 5⟩, ⟨[(-2, 2), (0, 1)], none, 2⟩,
      ⟨[(-1, -1), (-1, 0)], none, 2⟩, ⟨[(-1, 1), (0, -1)], none, 3⟩,
      ⟨[(-1, 1), (1, 0)], none, 1⟩, ⟨[(0, 1), (0, 2)], none, 2⟩, ⟨[(1, -2), (1, -1)], none, 3⟩,
      ⟨[(1, -1), (2, -1)], none, 4⟩]
  | 2 => [⟨[(1, -2)], none, 0⟩, ⟨[(-2, 0), (-1, 0)], none, 4⟩, ⟨[(-2, 0), (-1, 1)], none, 0⟩,
      ⟨[(-2, 0), (2, -1)], none, 5⟩, ⟨[(-2, 2), (-1, 1)], none, 3⟩,
      ⟨[(-2, 2), (0, 1)], none, 2⟩, ⟨[(-1, -1), (0, -1)], none, 2⟩,
      ⟨[(-1, 0), (0, 1)], none, 2⟩, ⟨[(-1, 1), (1, 0)], none, 1⟩,
      ⟨[(0, -1), (1, -2)], none, 3⟩, ⟨[(1, -1), (2, -1)], none, 4⟩]
  | 3 => [⟨[(-2, 0), (-1, -1)], none, 4⟩, ⟨[(-2, 1), (-1, 2)], none, 0⟩,
      ⟨[(-2, 1), (2, 0)], none, 0⟩, ⟨[(-2, 2), (-1, 1)], none, 3⟩,
      ⟨[(-2, 2), (0, 1)], none, 2⟩, ⟨[(-2, 2), (1, 1)], none, 1⟩, ⟨[(-1, 0), (1, 0)], none, 1⟩,
      ⟨[(-1, 1), (1, 0)], none, 4⟩, ⟨[(0, -1), (1, -2)], none, 3⟩,
      ⟨[(0, 1), (1, -1)], none, 0⟩, ⟨[(1, -1), (2, -1)], none, 4⟩]
  | 4 => [⟨[(-2, 0), (-1, 0)], none, 4⟩, ⟨[(-2, 1), (2, 0)], none, 0⟩,
      ⟨[(-2, 2), (-1, 1)], none, 3⟩, ⟨[(-2, 2), (0, 1)], none, 2⟩,
      ⟨[(-1, 1), (1, 0)], none, 3⟩, ⟨[(-1, 1), (2, 0)], none, 0⟩, ⟨[(-1, 2), (1, 0)], none, 5⟩,
      ⟨[(0, -1), (1, -2)], none, 3⟩, ⟨[(0, -1), (1, 0)], none, 5⟩,
      ⟨[(0, 1), (2, -1)], none, 0⟩, ⟨[(1, 0), (2, -1)], none, 4⟩]
  | 5 => [⟨[(-1, 2)], none, 3⟩, ⟨[(-2, 0), (-1, 0)], none, 4⟩, ⟨[(-2, 0), (-1, 1)], none, 0⟩,
      ⟨[(-2, 0), (2, -1)], none, 5⟩, ⟨[(-2, 1), (-1, -1)], none, 3⟩,
      ⟨[(-2, 2), (0, 1)], none, 2⟩, ⟨[(-1, -1), (0, -1)], none, 2⟩,
      ⟨[(-1, 1), (1, 0)], none, 1⟩, ⟨[(0, -1), (1, 0)], none, 5⟩, ⟨[(0, 1), (1, 1)], none, 5⟩,
      ⟨[(0, 2), (1, 0)], none, 2⟩, ⟨[(1, -1), (2, -1)], none, 4⟩]

/-- **The table of the rule** for a third particle with rotation `κ` relative to the pair. -/
def tab (κ : ZMod 6) : List Ent := walkTab ++ extra κ

/-- **The rule of this file** (ours): one colour, rotations `c, c, c + κ`. -/
def shuttle (c κ : ZMod 6) : View 1 → Option (Fin 1) × Silbot.Action := rule (tab κ) c

theorem shuttle_loneStays (c κ : ZMod 6) : OneColourMotions.LoneStays (shuttle c κ) := by
  intro v hv
  have h1 : ∀ κ, ∀ e ∈ tab κ, ∃ q ∈ paths, wants e q = true := by decide +kernel
  unfold shuttle rule
  rw [List.find?_eq_none.2]
  intro e he hf
  obtain ⟨q, hq, hw⟩ := h1 κ e he
  have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hf).1 q hq
  rw [hw] at this
  rcases hv.2 (q.1 - c) (q.2 - c) with h | h | h <;> rw [h] at this <;> exact nomatch this

/-! ## What a contracted particle decides, from the displacements of its fellows -/

/-- The direction the table gives, in the frame with rotation `k`, if the fellows are at the displacements
`a` and `b` and `w` says whether the node two steps ahead is a boundary node. -/
def pk (T : List Ent) (k : ZMod 6) (w : Bool) (a b : Node) : Option (ZMod 6) :=
  (T.find? fun e => (paths.all fun q => (decide (pos k q = a) || decide (pos k q = b)) == wants e q) &&
    wall e w).map (·.d)

theorem pk_comm (T : List Ent) (k : ZMod 6) (w : Bool) (a b : Node) : pk T k w a b = pk T k w b a := by
  have : ∀ q, (decide (pos k q = a) || decide (pos k q = b)) =
      (decide (pos k q = b) || decide (pos k q = a)) := fun q => Bool.or_comm _ _
  unfold pk
  simp only [this]

theorem pos_box : ∀ k, ∀ q ∈ paths, Box 2 (pos k q) := by unfold Box; decide +kernel

/-- A node out of sight. -/
abbrev off : Node := (9, 9)

theorem pk_far {T : List Ent} {k : ZMod 6} {w : Bool} {a b : Node} (h : ¬ Box 2 b) :
    pk T k w a b = pk T k w a off := by
  have key : ∀ e : Ent, (paths.all fun q => (decide (pos k q = a) || decide (pos k q = b)) == wants e q) =
      paths.all fun q => (decide (pos k q = a) || decide (pos k q = off)) == wants e q := by
    intro e
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine forall_congr' fun q => forall_congr' fun hq => ?_
    have h1 : pos k q ≠ b := fun e => h (e ▸ pos_box k q hq)
    have h2 : pos k q ≠ off := fun e => by
      have := pos_box k q hq
      rw [e] at this; revert this; unfold Box; decide
    rw [decide_eq_false h1, decide_eq_false h2]
  unfold pk
  simp only [key]

section Region
variable {T : List Ent} {c : ZMod 6} {K : Fin 3 → ZMod 6} {H : Node → Prop} [DecidablePred H]

theorem c3 : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide
theorem ne1 : ∀ i : Fin 3, i + 1 ≠ i ∧ i + 2 ≠ i := by decide

theorem isB_rcell (f : Conf) (u : Node) (o : LocalOrientation) (x : Node) :
    OneColourMotions.isB (rcell H f u o x) = decide (¬ H x) := by
  unfold rcell
  by_cases h : H x
  · rw [ite_eq_right (not_not.2 h), decide_eq_false (not_not.2 h)]
    unfold pcell
    split_ifs
    · rfl
    · cases (full f).at x with
      | none => rfl
      | some j => dsimp only; cases ((full f).shape j).tail <;> rfl
  · rw [ite_eq_left h, decide_eq_true h]; rfl

theorem inj_con {g : Fin 3 → Node} (hi : Function.Injective g) : Inj (emb (con g)) := by
  intro x y S T hx hy e
  cases hx; cases hy; exact hi e

theorem okC_cell {g : Fin 3 → Node} (hi : Function.Injective g) (hH : ∀ i, H (g i)) (i : Fin 3)
    (o : LocalOrientation) (v : Node) (b : Bool) :
    okC (rcell H (emb (con g)) (g i) o (g i + v)) b =
      ((decide (v = g (i + 1) - g i) || decide (v = g (i + 2) - g i)) == b) := by
  have e1 : ∀ j, v = g j - g i ↔ g i + v = g j := fun j => by rw [eq_sub_iff_add_eq']
  simp only [e1]
  generalize g i + v = x
  unfold rcell
  by_cases hx : H x
  · rw [ite_eq_right (not_not.2 hx)]
    unfold pcell
    by_cases hu : x = g i
    · rw [ite_eq_left hu, decide_eq_false (fun e => (ne1 i).1 (hi (e.symm.trans hu))),
        decide_eq_false (fun e => (ne1 i).2 (hi (e.symm.trans hu)))]
      cases b <;> rfl
    · rw [ite_eq_right hu]
      have some : ∀ j, x = g j → (full (emb (con g))).at x = some j := fun j e => by
        rw [e]; exact at_some (inj_con hi) (S := ⟨g j, none⟩) rfl
      by_cases h1 : x = g (i + 1)
      · rw [some _ h1, decide_eq_true h1]; cases b <;> rfl
      · by_cases h2 : x = g (i + 2)
        · rw [some _ h2, decide_eq_true h2, decide_eq_false h1]; cases b <;> rfl
        · rw [at_none (fun j S hS e => ?_), decide_eq_false h1, decide_eq_false h2]
          · cases b <;> rfl
          · cases hS
            rcases c3 i j with rfl | rfl | rfl
            · exact hu e.symm
            · exact h1 e.symm
            · exact h2 e.symm
  · rw [ite_eq_left hx, decide_eq_false (fun e => hx (by rw [e]; exact hH _)),
      decide_eq_false (fun e => hx (by rw [e]; exact hH _))]
    cases b <;> rfl

/-- Particle `m` is expanded toward `x`, the others are contracted. -/
def exd (g : Fin 3 → Node) (m : Fin 3) (x : Node) : Cf := Function.update (con g) m ⟨g m, some x⟩

theorem exd_head (g : Fin 3 → Node) (m : Fin 3) (x : Node) (j : Fin 3) : (exd g m x j).head = g j := by
  by_cases h : j = m
  · subst h; simp [exd]
  · simp [exd, Function.update_of_ne h, con]

/-- An expanded fellow fits no entry, so what fits then fitted before. -/
theorem okC_exd {g : Fin 3 → Node} (hi : Function.Injective g) {m : Fin 3} {x : Node} (u : Node)
    (o : LocalOrientation) (y : Node) (b : Bool) (h : okC (rcell H (emb (exd g m x)) u o y) b = true) :
    okC (rcell H (emb (con g)) u o y) b = true := by
  have hi' : Inj (emb (exd g m x)) := by
    intro a a' S S' h1 h2 e
    cases h1; cases h2
    rw [exd_head, exd_head] at e; exact hi e
  unfold rcell at h ⊢
  by_cases hy : H y
  · rw [ite_eq_right (not_not.2 hy)] at h ⊢
    unfold pcell at h ⊢
    by_cases hu : y = u
    · rw [ite_eq_left hu] at h ⊢; exact h
    · rw [ite_eq_right hu] at h ⊢
      by_cases hj : ∃ j, g j = y
      · obtain ⟨j, rfl⟩ := hj
        have a1 : (full (emb (con g))).at (g j) = some j := at_some (inj_con hi) (S := ⟨g j, none⟩) rfl
        have a2 : (full (emb (exd g m x))).at (g j) = some j := by
          have := at_some hi' (j := j) (S := exd g m x j) rfl
          rwa [exd_head] at this
        rw [a2] at h
        rw [a1]
        by_cases hm : j = m
        · subst hm
          have e : ((full (emb (exd g j x))).shape j).tail = some x := by
            show (exd g j x j).tail = _
            simp [exd]
          simp only [e] at h
          exact nomatch h
        · have e : ((full (emb (exd g m x))).shape j).tail = none := by
            show (exd g m x j).tail = _
            simp [exd, Function.update_of_ne hm, con]
          simp only [e] at h
          exact h
      · push Not at hj
        rw [at_none fun j S hS e => hj j (by cases hS; rwa [exd_head] at e)] at h
        rwa [at_none fun j S hS e => hj j (by cases hS; exact e)]
  · rw [ite_eq_left hy] at h ⊢; exact h

theorem far_eq (f : Conf) (i : Fin 3) (k : ZMod 6) (a b : ZMod 6) :
    (rview H f i ⟨k, false⟩).far (a - c) (b - c) =
      rcell H f ((full f).shape i).head ⟨k, false⟩ (((full f).shape i).head + pos (k - c) (a, b)) := by
  show rcell H f _ _ (_ + dirVec (k + (a - c)) + dirVec (k + (b - c))) = _
  rw [show k + (a - c) = k - c + a by abel, show k + (b - c) = k - c + b by abel, add_assoc]
  rfl

variable (T c K H) in
/-- What the table gives to particle `i` of the contracted configuration `g`. -/
def sel (g : Fin 3 → Node) (i : Fin 3) : Option (ZMod 6) :=
  pk T (K i - c) (decide (¬ H (g i + pos (K i - c) (0, 0)))) (g (i + 1) - g i) (g (i + 2) - g i)

theorem dec_con {g : Fin 3 → Node} (hi : Function.Injective g) (hH : ∀ i, H (g i)) (i : Fin 3) :
    rdec (rule T c) K H (emb (con g)) i (con g i) =
      match sel T c K H g i with
      | none => .stay
      | some d => clip H (.toward (g i + dirVec (K i - c + d))) := by
  have key : ∀ e, fits c (rview H (emb (con g)) i ⟨K i, false⟩) e =
      ((paths.all fun q => (decide (pos (K i - c) q = g (i + 1) - g i) ||
        decide (pos (K i - c) q = g (i + 2) - g i)) == wants e q) &&
        wall e (decide (¬ H (g i + pos (K i - c) (0, 0))))) := by
    intro e
    unfold fits
    simp only [far_eq, isB_rcell]
    congr 1
    congr 1
    funext q
    exact okC_cell hi hH i _ _ _
  have hf : T.find? (fits c (rview H (emb (con g)) i ⟨K i, false⟩)) = T.find? _ :=
    congrArg (T.find? ·) (funext key)
  unfold rdec rule sel pk
  rw [hf, ite_eq_left (show (con g i).tail = none from rfl)]
  cases T.find? _ with
  | none => rfl
  | some e =>
    show clip H (.toward (g i + dirVec (K i + (e.d - c)))) = _
    rw [show K i + (e.d - c) = K i - c + e.d by abel]
    rfl

/-- A particle that stays among contracted fellows stays when one of them is expanded. -/
theorem dec_exd {g : Fin 3 → Node} (hi : Function.Injective g) (hH : ∀ i, H (g i)) {m : Fin 3} {x : Node}
    {i : Fin 3} (hm : i ≠ m) (h : sel T c K H g i = none) :
    rdec (rule T c) K H (emb (exd g m x)) i (exd g m x i) = .stay := by
  have hx : exd g m x i = ⟨g i, none⟩ := by simp [exd, Function.update_of_ne hm, con]
  have hs : ((full (emb (exd g m x))).shape i).head = g i := exd_head g m x i
  have h0 : T.find? (fits c (rview H (emb (con g)) i ⟨K i, false⟩)) = none := by
    have h1 := dec_con (T := T) (c := c) (K := K) hi hH i
    by_contra hne
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hne
    unfold sel pk at h
    rw [Option.map_eq_none_iff, List.find?_eq_none] at h
    refine h e (List.mem_of_find?_eq_some he) ?_
    have hfe := List.find?_some he
    unfold fits at hfe
    simp only [far_eq, isB_rcell] at hfe
    rw [Bool.and_eq_true_iff] at hfe ⊢
    refine ⟨?_, hfe.2⟩
    rw [List.all_eq_true] at hfe ⊢
    intro q hq
    rw [← okC_cell hi hH i ⟨K i, false⟩]
    exact hfe.1 q hq
  have h1 : T.find? (fits c (rview H (emb (exd g m x)) i ⟨K i, false⟩)) = none := by
    rw [List.find?_eq_none] at h0 ⊢
    intro e he hf
    apply h0 e he
    unfold fits at hf ⊢
    simp only [far_eq, isB_rcell, hs] at hf ⊢
    rw [Bool.and_eq_true_iff] at hf ⊢
    refine ⟨?_, hf.2⟩
    rw [List.all_eq_true] at hf ⊢
    exact fun q hq => okC_exd hi _ _ _ _ (hf.1 q hq)
  unfold rdec rule
  rw [h1, hx]
  rfl

end Region

/-! ## Looks and moves are separate events -/

section Async
variable (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6) (H : Node → Prop)
  [DecidablePred H]

/-- The configuration and the decisions that are taken but not yet executed. -/
abbrev Ast := Cf × (Fin 3 → Option Silbot.Decision)

/-- One event in the region `H`, without black hole. As in `State.step`, a decision can be stale when it is
executed. -/
def astep (s : Ast) : Silbot.Event (Fin 3) → Ast
  | .idle => s
  | .look i => if s.2 i = none then
      (s.1, Function.update s.2 i (some (rdec rule K H (emb s.1) i (s.1 i)))) else s
  | .move i => match s.2 i with
    | none => s
    | some a => (Function.update s.1 i (mv (emb s.1) (s.1 i) a), Function.update s.2 i none)

/-- **The motion under any sequence of looks and moves**, in the region `H`, without black hole. -/
def arun (ev : ℕ → Silbot.Event (Fin 3)) (s : Ast) : ℕ → Ast
  | 0 => s
  | t + 1 => astep rule K H (arun ev s t) (ev t)

/-- Every particle looks and moves again and again. -/
def AFair (ev : ℕ → Silbot.Event (Fin 3)) : Prop :=
  ∀ i t, (∃ u ≥ t, ev u = .look i) ∧ ∃ u ≥ t, ev u = .move i

/-- The start: all contracted, nothing decided. -/
def ast (g : Fin 3 → Node) : Ast := (con g, fun _ => none)

variable {rule K H}

/-- The configuration is `C`, the pending decision of `m` is `o`, and the others have nothing pending
but a decision to stay. -/
structure Ph1 (C : Cf) (m : Fin 3) (o : Option Silbot.Decision) (s : Ast) : Prop where
  cfg : s.1 = C
  mover : s.2 m = o
  rest : ∀ i ≠ m, s.2 i = none ∨ s.2 i = some .stay

/-- Every particle but `m` is contracted and decides to stay in `C`. -/
def By (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6) (H : Node → Prop)
    [DecidablePred H] (C : Cf) (m : Fin 3) : Prop :=
  ∀ i ≠ m, (C i).tail = none ∧ rdec rule K H (emb C) i (C i) = .stay

theorem mv_stay (f : Conf) {S : Silbot.Shape} (h : S.tail = none) : mv f S .stay = S := by
  obtain ⟨p, t⟩ := S
  change t = none at h
  subst h; rfl

/-- What the others do changes nothing. -/
theorem Ph1.other {C : Cf} {m : Fin 3} {o : Option Silbot.Decision} (hb : By rule K H C m) {s : Ast}
    (h : Ph1 C m o s) {e : Silbot.Event (Fin 3)} (h1 : e ≠ .look m) (h2 : e ≠ .move m) :
    Ph1 C m o (astep rule K H s e) := by
  obtain ⟨c, p⟩ := s
  obtain ⟨hc, hm, hr⟩ := h
  change c = C at hc
  subst hc
  change p m = o at hm
  change ∀ i ≠ m, p i = none ∨ p i = some .stay at hr
  have upd : ∀ i ≠ m, ∀ a : Option Silbot.Decision, (a = none ∨ a = some .stay) →
      Ph1 c m o (c, Function.update p i a) := by
    intro i hi a ha
    refine ⟨rfl, ?_, fun j hj => ?_⟩
    · show Function.update p i a m = o
      rw [Function.update_of_ne hi.symm]; exact hm
    · show Function.update p i a j = none ∨ Function.update p i a j = some .stay
      by_cases hji : j = i
      · subst hji; rw [Function.update_self]; exact ha
      · rw [Function.update_of_ne hji]; exact hr j hj
  cases e with
  | idle => exact ⟨rfl, hm, hr⟩
  | look i =>
    have hi : i ≠ m := fun h => h1 (by rw [h])
    simp only [astep]
    split_ifs
    · rw [(hb i hi).2]; exact upd i hi _ (Or.inr rfl)
    · exact ⟨rfl, hm, hr⟩
  | move i =>
    have hi : i ≠ m := fun h => h2 (by rw [h])
    simp only [astep]
    rcases hr i hi with hp | hp
    · rw [hp]; exact ⟨rfl, hm, hr⟩
    · rw [hp]
      dsimp only
      rw [mv_stay _ (hb i hi).1, Function.update_eq_self]
      exact upd i hi _ (Or.inl rfl)

variable {ev : ℕ → Silbot.Event (Fin 3)} {s0 : Ast}

/-- Fairness brings the awaited event; what every other event keeps holds until then. -/
theorem wait {e : Silbot.Event (Fin 3)} {I : Ast → Prop}
    (hI : ∀ t, I (arun rule K H ev s0 t) → ev t ≠ e → I (arun rule K H ev s0 (t + 1)))
    (he : ∀ t, ∃ u ≥ t, ev u = e) {t : ℕ} (h : I (arun rule K H ev s0 t)) :
    ∃ v ≥ t, ev v = e ∧ ∀ u, t ≤ u → u ≤ v → I (arun rule K H ev s0 u) := by
  obtain ⟨u, hu, hue⟩ := he t
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
  clear hu
  induction n generalizing t with
  | zero => exact ⟨t, le_rfl, hue, fun u h1 h2 => by rwa [show u = t by omega]⟩
  | succ n ih =>
    by_cases h' : ev t = e
    · exact ⟨t, le_rfl, h', fun u h1 h2 => by rwa [show u = t by omega]⟩
    · obtain ⟨v, hv, h2, h3⟩ := ih (hI t h h') (by rw [← hue]; congr 1; omega)
      refine ⟨v, by omega, h2, fun u h4 h5 => ?_⟩
      by_cases hut : u = t
      · rw [hut]; exact h
      · exact h3 u (by omega) h5

/-- The mover looks. -/
theorem Ph1.look (hf : AFair ev) {C : Cf} {m : Fin 3} (hb : By rule K H C m) {t : ℕ}
    (h : Ph1 C m none (arun rule K H ev s0 t)) :
    ∃ v > t, Ph1 C m (some (rdec rule K H (emb C) m (C m))) (arun rule K H ev s0 v) ∧
      ∀ u, t ≤ u → u ≤ v → (arun rule K H ev s0 u).1 = C := by
  obtain ⟨v, hv, he, hI⟩ := wait (e := .look m) (I := Ph1 C m none) (fun t h ht => by
    by_cases h' : ev t = .move m
    · rw [arun, h', astep, h.mover]; exact h
    · exact h.other hb ht h') (fun t => (hf m t).1) h
  have hl := hI v hv le_rfl
  have e : arun rule K H ev s0 (v + 1) = ((arun rule K H ev s0 v).1,
      Function.update (arun rule K H ev s0 v).2 m (some (rdec rule K H (emb C) m (C m)))) := by
    rw [arun, he, astep, ite_eq_left hl.mover, hl.cfg]
  refine ⟨v + 1, by omega, ?_, fun u h1 h2 => ?_⟩
  · rw [e]
    refine ⟨hl.cfg, Function.update_self _ _ _, fun i hi => ?_⟩
    dsimp only
    rw [Function.update_of_ne hi]; exact hl.rest i hi
  · by_cases hu : u = v + 1
    · rw [hu, e]; exact hl.cfg
    · exact (hI u h1 (by omega)).cfg

/-- The mover executes its decision. -/
theorem Ph1.move (hf : AFair ev) {C : Cf} {m : Fin 3} (hb : By rule K H C m) {a : Silbot.Decision} {t : ℕ}
    (h : Ph1 C m (some a) (arun rule K H ev s0 t)) :
    ∃ v > t, Ph1 (Function.update C m (mv (emb C) (C m) a)) m none (arun rule K H ev s0 v) ∧
      ∀ u, t ≤ u → u < v → (arun rule K H ev s0 u).1 = C := by
  obtain ⟨v, hv, he, hI⟩ := wait (e := .move m) (I := Ph1 C m (some a)) (fun t h ht => by
    by_cases h' : ev t = .look m
    · rw [arun, h', astep, ite_eq_right (by rw [h.mover]; exact fun h => nomatch h)]; exact h
    · exact h.other hb h' ht) (fun t => (hf m t).2) h
  have hl := hI v hv le_rfl
  have e : arun rule K H ev s0 (v + 1) = (Function.update C m (mv (emb C) (C m) a),
      Function.update (arun rule K H ev s0 v).2 m none) := by
    rw [arun, he, astep, hl.mover]
    dsimp only
    rw [hl.cfg]
  refine ⟨v + 1, by omega, ?_, fun u h1 h2 => (hI u h1 (by omega)).cfg⟩
  rw [e]
  refine ⟨rfl, Function.update_self _ _ _, fun i hi => ?_⟩
  dsimp only
  rw [Function.update_of_ne hi]; exact hl.rest i hi

/-- All contracted at the nodes `g`, and nothing pending but decisions to stay. -/
def Rest (g : Fin 3 → Node) (s : Ast) : Prop := s.1 = con g ∧ ∀ i, s.2 i = none ∨ s.2 i = some .stay

end Async

/-! ## One step of the walk -/

section Go
variable {T : List Ent} {c : ZMod 6} {K : Fin 3 → ZMod 6} {H : Node → Prop} [DecidablePred H]

variable (T c K H) in
/-- **Only particle `m` is enabled**, and it goes to the free node `x` of the region. -/
structure Go (g : Fin 3 → Node) (m : Fin 3) (x : Node) : Prop where
  inj : Function.Injective g
  inH : ∀ i, H (g i)
  tgt : H x
  free : ∀ i, g i ≠ x
  mover : ∃ d, sel T c K H g m = some d ∧ x = g m + dirVec (K m - c + d)
  rest : ∀ i ≠ m, sel T c K H g i = none

variable {ev : ℕ → Silbot.Event (Fin 3)} {s0 : Ast}

theorem not_edg (g : Fin 3 → Node) (h t : Node) : ¬ Edg (emb (con g)) h t := by
  rintro ⟨j, hj | hj⟩ <;> cases Option.some.inj hj

/-- **One step under every fair schedule.** Meanwhile nobody is anywhere else. -/
theorem Go.run (hf : AFair ev) {g : Fin 3 → Node} {m : Fin 3} {x : Node} (h : Go T c K H g m x) {t : ℕ}
    (hr : Rest g (arun (rule T c) K H ev s0 t)) :
    ∃ v > t, Rest (Function.update g m x) (arun (rule T c) K H ev s0 v) ∧
      ∀ u, t ≤ u → u ≤ v → ∀ i, ((arun (rule T c) K H ev s0 u).1 i).head = g i ∨
        ((arun (rule T c) K H ev s0 u).1 i).head = x := by
  obtain ⟨d, hd, hx⟩ := h.mover
  have b1 : By (rule T c) K H (con g) m := fun i hi =>
    ⟨rfl, by rw [dec_con h.inj h.inH, h.rest i hi]⟩
  have b2 : By (rule T c) K H (exd g m x) m := fun i hi =>
    ⟨by simp [exd, Function.update_of_ne hi, con], dec_exd h.inj h.inH hi (h.rest i hi)⟩
  have dm : rdec (rule T c) K H (emb (con g)) m (con g m) = .toward x := by
    rw [dec_con h.inj h.inH, hd]
    show clip H (.toward (g m + dirVec (K m - c + d))) = _
    rw [← hx, clip, ite_eq_left h.tgt]
  have hexd : exd g m x m = ⟨g m, some x⟩ := Function.update_self _ _ _
  have dm2 : rdec (rule T c) K H (emb (exd g m x)) m (exd g m x m) = .stay := by
    rw [hexd]; rfl
  have m1 : Function.update (con g) m (mv (emb (con g)) (con g m) (.toward x)) = exd g m x := by
    show Function.update (con g) m (if (∃ d, x = g m + dirVec d) ∧ ¬ Edg (emb (con g)) (g m) x
      then _ else _) = _
    rw [ite_eq_left ⟨⟨_, hx⟩, not_edg g _ _⟩]; rfl
  have m2 : Function.update (exd g m x) m (mv (emb (exd g m x)) (exd g m x m) .stay) =
      con (Function.update g m x) := by
    have ho : ¬ Occ (emb (exd g m x)) x := by
      rintro ⟨j, hj⟩
      exact h.free j ((exd_head g m x j).symm.trans (Option.some.inj hj))
    rw [hexd]
    show Function.update (exd g m x) m (if Occ (emb (exd g m x)) x then _ else _) = _
    rw [ite_eq_right ho]
    funext j
    by_cases hj : j = m
    · subst hj; simp [con]
    · simp [exd, Function.update_of_ne hj, con]
  -- from the moment at which the mover has nothing pending
  have main : ∀ t, Ph1 (con g) m none (arun (rule T c) K H ev s0 t) → ∃ v > t,
      Rest (Function.update g m x) (arun (rule T c) K H ev s0 v) ∧ ∀ u, t ≤ u → u ≤ v → ∀ i,
        ((arun (rule T c) K H ev s0 u).1 i).head = g i ∨ ((arun (rule T c) K H ev s0 u).1 i).head = x := by
    intro t h0
    obtain ⟨t1, l1, h1, c1⟩ := h0.look hf b1
    rw [dm] at h1
    obtain ⟨t2, l2, h2, c2⟩ := h1.move hf b1
    rw [m1] at h2
    obtain ⟨t3, l3, h3, c3⟩ := h2.look hf b2
    rw [dm2] at h3
    obtain ⟨t4, l4, h4, c4⟩ := h3.move hf b2
    rw [m2] at h4
    refine ⟨t4, by omega, ⟨h4.cfg, fun i => ?_⟩, fun u hu1 hu2 i => ?_⟩
    · by_cases hi : i = m
      · subst hi; exact Or.inl h4.mover
      · exact h4.rest i hi
    · rcases Nat.lt_or_ge u t2 with hu | hu
      · have : (arun (rule T c) K H ev s0 u).1 = con g := by
          rcases Nat.lt_or_ge u t1 with hu' | hu'
          · exact c1 u hu1 hu'.le
          · exact c2 u hu' hu
        rw [this]; exact Or.inl rfl
      · rcases Nat.lt_or_ge u t4 with hu' | hu'
        · have : (arun (rule T c) K H ev s0 u).1 = exd g m x := by
            rcases Nat.lt_or_ge u t3 with hu'' | hu''
            · exact c3 u hu hu''.le
            · exact c4 u hu'' hu'
          rw [this, exd_head]; exact Or.inl rfl
        · rw [show u = t4 by omega, h4.cfg]
          show Function.update g m x i = _ ∨ Function.update g m x i = _
          by_cases hi : i = m
          · subst hi; exact Or.inr (Function.update_self _ _ _)
          · exact Or.inl (Function.update_of_ne hi _ _)
  rcases hr.2 m with hm | hm
  · exact main t ⟨hr.1, hm, fun i _ => hr.2 i⟩
  · obtain ⟨t1, l1, h1, c1⟩ := Ph1.move hf b1 (⟨hr.1, hm, fun i _ => hr.2 i⟩ : Ph1 (con g) m _ _)
    rw [mv_stay _ rfl, Function.update_eq_self] at h1
    obtain ⟨v, hv, h2, h3⟩ := main t1 h1
    refine ⟨v, by omega, h2, fun u hu1 hu2 i => ?_⟩
    rcases Nat.lt_or_ge u t1 with hu | hu
    · rw [c1 u hu1 hu]; exact Or.inl rfl
    · exact h3 u hu hu2 i

variable (T c K H) in
/-- One step to a node with the property `P`. -/
def Step (P : Node → Prop) (g g' : Fin 3 → Node) : Prop :=
  ∃ m x, Go T c K H g m x ∧ P x ∧ g' = Function.update g m x

variable (T c K H) in
/-- **A walk**: finitely many steps, each new node has the property `P`. -/
def Path (P : Node → Prop) : (Fin 3 → Node) → (Fin 3 → Node) → Prop :=
  Relation.ReflTransGen (Step T c K H P)

/-- **A walk is followed under every fair schedule.** -/
theorem Path.run (hf : AFair ev) {P : Node → Prop} {g g' : Fin 3 → Node} (h : Path T c K H P g g')
    (hP : ∀ i, P (g i)) {t : ℕ} (hr : Rest g (arun (rule T c) K H ev s0 t)) :
    (∀ i, P (g' i)) ∧ ∃ v ≥ t, Rest g' (arun (rule T c) K H ev s0 v) ∧
      ∀ u, t ≤ u → u ≤ v → ∀ i, P ((arun (rule T c) K H ev s0 u).1 i).head := by
  induction h with
  | refl =>
    refine ⟨hP, t, le_rfl, hr, fun u h1 h2 i => ?_⟩
    rw [show u = t by omega, hr.1]; exact hP i
  | tail _ hs ih =>
    obtain ⟨hP', v, hv, hrv, hu⟩ := ih
    obtain ⟨m, x, hg, hx, rfl⟩ := hs
    obtain ⟨v', hv', hr', hu'⟩ := hg.run hf hrv
    refine ⟨fun i => ?_, v', by omega, hr', fun u h1 h2 i => ?_⟩
    · by_cases hi : i = m
      · subst hi; rw [Function.update_self]; exact hx
      · rw [Function.update_of_ne hi]; exact hP' i
    · rcases Nat.lt_or_ge u v with h3 | h3
      · exact hu u h1 h3.le i
      · rcases hu' u h3 h2 i with e | e <;> rw [e]
        · exact hP' i
        · exact hx

/-- **The walks one after the other**: the group is at `G 0`, `G 1`, `G 2`, ... at increasing times, and
everybody is at nodes with the property `P` until then. -/
theorem visits (hf : AFair ev) {P : Node → Prop} {G : ℕ → Fin 3 → Node}
    (h : ∀ n, Path T c K H P (G n) (G (n + 1))) (hP : ∀ i, P (G 0 i)) (h0 : Rest (G 0) s0) :
    ∃ u : ℕ → ℕ, Monotone u ∧ (∀ n, Rest (G n) (arun (rule T c) K H ev s0 (u n))) ∧
      ∀ n, ∀ t ≤ u n, ∀ i, P ((arun (rule T c) K H ev s0 t).1 i).head := by
  let Q : ℕ → ℕ → Prop := fun n t => (∀ i, P (G n i)) ∧ Rest (G n) (arun (rule T c) K H ev s0 t) ∧
    ∀ v ≤ t, ∀ i, P ((arun (rule T c) K H ev s0 v).1 i).head
  have hs : ∀ n t, Q n t → ∃ t' ≥ t, Q (n + 1) t' := by
    rintro n t ⟨q1, q2, q3⟩
    obtain ⟨p1, v, hv, p2, p3⟩ := (h n).run hf q1 q2
    refine ⟨v, hv, p1, p2, fun w hw i => ?_⟩
    rcases Nat.lt_or_ge w t with h' | h'
    · exact q3 w h'.le i
    · exact p3 w h' hw i
  have q0 : Q 0 0 := ⟨hP, h0, fun v hv i => by
    rw [show v = 0 by omega]
    show P (s0.1 i).head
    rw [h0.1]; exact hP i⟩
  choose! F hF1 hF2 using hs
  let u : ℕ → ℕ := fun n => Nat.rec 0 F n
  have hu : ∀ n, Q n (u n) := by
    intro n
    induction n with
    | zero => exact q0
    | succ n ih => exact hF2 n (u n) ih
  exact ⟨u, monotone_nat_of_le_succ fun n => hF1 n (u n) (hu n), fun n => (hu n).2.1, fun n => (hu n).2.2⟩

/-- Different configurations are at different times. -/
theorem Rest.ne {g g' : Fin 3 → Node} (hg : g ≠ g') {s : ℕ → Ast} {t t' : ℕ} (h : Rest g (s t))
    (h' : Rest g' (s t')) : t ≠ t' := by
  rintro rfl
  apply hg
  funext i
  have := congrFun (h.1.symm.trans h'.1) i
  exact congrArg (fun S : Silbot.Shape => S.head) this

end Go

/-! ## The group: a pair with equal rotations and a third particle -/

/-- The rotations: `c`, `c` and `c + κ`. -/
def kk (c κ : ZMod 6) : Fin 3 → ZMod 6 := ![c, c, c + κ]

/-- The pair at `p` and `q`, the third particle at `z`. For `s = true` the names of the pair are
exchanged. -/
def tri (s : Bool) (p q z : Node) : Fin 3 → Node := if s then ![q, p, z] else ![p, q, z]

theorem tri_swap (s : Bool) (p q z : Node) : tri s p q z = tri (!s) q p z := by cases s <;> rfl

theorem all3 {Q : Fin 3 → Prop} (h0 : Q 0) (h1 : Q 1) (h2 : Q 2) : ∀ i, Q i := fun i =>
  match i with
  | 0 => h0
  | 1 => h1
  | 2 => h2

theorem inj3 {p q z : Node} (h1 : p ≠ q) (h2 : p ≠ z) (h3 : q ≠ z) :
    Function.Injective (![p, q, z] : Fin 3 → Node) := by
  refine all3 (Q := fun i => ∀ ⦃j⦄, _ → i = j) (all3 ?_ ?_ ?_) (all3 ?_ ?_ ?_) (all3 ?_ ?_ ?_) <;> intro h
  · rfl
  · exact absurd h h1
  · exact absurd h h2
  · exact absurd h.symm h1
  · rfl
  · exact absurd h h3
  · exact absurd h.symm h2
  · exact absurd h.symm h3
  · rfl

section Steps
variable {T : List Ent} {c κ : ZMod 6} {H : Node → Prop} [DecidablePred H] {P : Node → Prop}

variable (H) in
/-- Is the node two steps ahead of `v` a boundary node? -/
def wl (k : ZMod 6) (v : Node) : Bool := decide (¬ H (v + pos k (0, 0)))

/-- The particle at `p`, one of the pair, goes to `x`. -/
theorem step_p {s : Bool} {p q z x : Node} {d : ZMod 6} (hp : H p) (hq : H q) (hz : H z) (hx : H x)
    (npq : p ≠ q) (npz : p ≠ z) (nqz : q ≠ z) (nxp : p ≠ x) (nxq : q ≠ x) (nxz : z ≠ x)
    (ex : x = p + dirVec d) (h1 : pk T 0 (wl H 0 p) (q - p) (z - p) = some d)
    (h2 : pk T 0 (wl H 0 q) (p - q) (z - q) = none) (h3 : pk T κ (wl H κ z) (p - z) (q - z) = none)
    (hP : P x) : Step T c (kk c κ) H P (tri s p q z) (tri s x q z) := by
  have e0 : kk c κ 0 - c = 0 := sub_self c
  have e1 : kk c κ 1 - c = 0 := sub_self c
  have e2 : kk c κ 2 - c = κ := add_sub_cancel_left c κ
  cases s with
  | false =>
    refine ⟨0, x, ⟨inj3 npq npz nqz, all3 hp hq hz, hx, all3 nxp nxq nxz, ⟨d, ?_, ?_⟩, ?_⟩, hP, ?_⟩
    · unfold sel; rw [e0]; exact h1
    · rw [e0, zero_add]; exact ex
    · refine all3 (fun h => absurd rfl h) (fun _ => ?_) (fun _ => ?_)
      · unfold sel; rw [e1, pk_comm]; exact h2
      · unfold sel; rw [e2]; exact h3
    · exact funext (all3 rfl rfl rfl)
  | true =>
    refine ⟨1, x, ⟨inj3 npq.symm nqz npz, all3 hq hp hz, hx, all3 nxq nxp nxz, ⟨d, ?_, ?_⟩, ?_⟩, hP, ?_⟩
    · unfold sel; rw [e1, pk_comm]; exact h1
    · rw [e1, zero_add]; exact ex
    · refine all3 (fun _ => ?_) (fun h => absurd rfl h) (fun _ => ?_)
      · unfold sel; rw [e0]; exact h2
      · unfold sel; rw [e2, pk_comm]; exact h3
    · exact funext (all3 rfl rfl rfl)

/-- The particle at `q`, the other one of the pair, goes to `x`. -/
theorem step_q {s : Bool} {p q z x : Node} {d : ZMod 6} (hp : H p) (hq : H q) (hz : H z) (hx : H x)
    (npq : p ≠ q) (npz : p ≠ z) (nqz : q ≠ z) (nxp : p ≠ x) (nxq : q ≠ x) (nxz : z ≠ x)
    (ex : x = q + dirVec d) (h1 : pk T 0 (wl H 0 q) (p - q) (z - q) = some d)
    (h2 : pk T 0 (wl H 0 p) (q - p) (z - p) = none) (h3 : pk T κ (wl H κ z) (p - z) (q - z) = none)
    (hP : P x) : Step T c (kk c κ) H P (tri s p q z) (tri s p x z) := by
  rw [tri_swap s p q, tri_swap s p x]
  exact step_p hq hp hz hx npq.symm nqz npz nxq nxp nxz ex h1 h2 (by rw [pk_comm]; exact h3) hP

/-- The third particle goes to `x`. -/
theorem step_z {s : Bool} {p q z x : Node} {d : ZMod 6} (hp : H p) (hq : H q) (hz : H z) (hx : H x)
    (npq : p ≠ q) (npz : p ≠ z) (nqz : q ≠ z) (nxp : p ≠ x) (nxq : q ≠ x) (nxz : z ≠ x)
    (ex : x = z + dirVec (κ + d)) (h1 : pk T κ (wl H κ z) (p - z) (q - z) = some d)
    (h2 : pk T 0 (wl H 0 p) (q - p) (z - p) = none) (h3 : pk T 0 (wl H 0 q) (p - q) (z - q) = none)
    (hP : P x) : Step T c (kk c κ) H P (tri s p q z) (tri s p q x) := by
  have e0 : kk c κ 0 - c = 0 := sub_self c
  have e1 : kk c κ 1 - c = 0 := sub_self c
  have e2 : kk c κ 2 - c = κ := add_sub_cancel_left c κ
  cases s with
  | false =>
    refine ⟨2, x, ⟨inj3 npq npz nqz, all3 hp hq hz, hx, all3 nxp nxq nxz, ⟨d, ?_, ?_⟩, ?_⟩, hP, ?_⟩
    · unfold sel; rw [e2]; exact h1
    · rw [e2]; exact ex
    · refine all3 (fun _ => ?_) (fun _ => ?_) (fun h => absurd rfl h)
      · unfold sel; rw [e0]; exact h2
      · unfold sel; rw [e1, pk_comm]; exact h3
    · exact funext (all3 rfl rfl rfl)
  | true =>
    refine ⟨2, x, ⟨inj3 npq.symm nqz npz, all3 hq hp hz, hx, all3 nxq nxp nxz, ⟨d, ?_, ?_⟩, ?_⟩, hP, ?_⟩
    · unfold sel; rw [e2, pk_comm]; exact h1
    · rw [e2]; exact ex
    · refine all3 (fun _ => ?_) (fun _ => ?_) (fun h => absurd rfl h)
      · unfold sel; rw [e0]; exact h3
      · unfold sel; rw [e1, pk_comm]; exact h2
    · exact funext (all3 rfl rfl rfl)

end Steps

/-! ## The steps near each other, computed -/

/-- The nodes of the pair and of the third particle, relative to a base node. -/
abbrev Tr := Node × Node × Node

/-- May a particle go to `x`? The node is free, in the window, and has the property `ρ`. -/
def may (ρ : Node → Bool) (t : Tr) (x : Node) : Bool :=
  decide (t.1 ≠ x ∧ t.2.1 ≠ x ∧ t.2.2 ≠ x ∧ (-5 ≤ x.1 ∧ x.1 ≤ 5) ∧ -5 ≤ x.2 ∧ x.2 ≤ 5) && ρ x

/-- The next step, if exactly one particle is enabled and no boundary is in view. -/
def nxt (κ : ZMod 6) (ρ : Node → Bool) (t : Tr) : Option Tr :=
  match pk (tab κ) 0 false (t.2.1 - t.1) (t.2.2 - t.1), pk (tab κ) 0 false (t.1 - t.2.1) (t.2.2 - t.2.1),
    pk (tab κ) κ false (t.1 - t.2.2) (t.2.1 - t.2.2) with
  | some d, none, none =>
    if may ρ t (t.1 + dirVec d) = true then some (t.1 + dirVec d, t.2.1, t.2.2) else none
  | none, some d, none =>
    if may ρ t (t.2.1 + dirVec d) = true then some (t.1, t.2.1 + dirVec d, t.2.2) else none
  | none, none, some d =>
    if may ρ t (t.2.2 + dirVec (κ + d)) = true then some (t.1, t.2.1, t.2.2 + dirVec (κ + d)) else none
  | _, _, _ => none

/-- `n` steps. -/
def play (κ : ZMod 6) (ρ : Node → Bool) : ℕ → Tr → Option Tr
  | 0, t => some t
  | n + 1, t => (nxt κ ρ t).bind (play κ ρ n)

/-- Different nodes in the window. -/
def Good (t : Tr) : Prop := (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) ∧ Box 5 t.1 ∧ Box 5 t.2.1 ∧ Box 5 t.2.2

instance (t : Tr) : Decidable (Good t) := by unfold Good Box; infer_instance

/-- The configuration with base node `b`. -/
def at3 (s : Bool) (b : Node) (t : Tr) : Fin 3 → Node := tri s (b + t.1) (b + t.2.1) (b + t.2.2)

section Play
variable {c κ : ZMod 6} {H : Node → Prop} [DecidablePred H] {P : Node → Prop} {ρ : Node → Bool} {b : Node}

theorem may_iff {t : Tr} {x : Node} (h : may ρ t x = true) :
    (t.1 ≠ x ∧ t.2.1 ≠ x ∧ t.2.2 ≠ x) ∧ Box 5 x ∧ ρ x = true := by
  unfold may at h
  rw [Bool.and_eq_true_iff, decide_eq_true_iff] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  exact ⟨⟨h1, h2, h3⟩, h4, h5⟩

theorem nxt_step (hH : ∀ v, Box 7 v → H (b + v)) (hP : ∀ v, ρ v = true → P (b + v)) (s : Bool) {t t' : Tr}
    (hg : Good t) (h : nxt κ ρ t = some t') :
    Step (tab κ) c (kk c κ) H P (at3 s b t) (at3 s b t') ∧ Good t' := by
  obtain ⟨p, q, z⟩ := t
  obtain ⟨⟨n1, n2, n3⟩, b1, b2, b3⟩ := hg
  dsimp only at n1 n2 n3 b1 b2 b3
  have hb : ∀ {v}, Box 5 v → H (b + v) := fun h => hH _ (h.mono (by norm_num))
  have hw : ∀ k {v}, Box 5 v → wl H k (b + v) = false := by
    intro k v hv
    refine decide_eq_false (not_not.2 ?_)
    rw [add_assoc]
    apply hH
    have := pos_box k (0, 0) (by decide)
    simp only [Box, Prod.fst_add, Prod.snd_add] at *; omega
  have ne : ∀ {u v : Node}, u ≠ v → b + u ≠ b + v := fun h e => h (add_left_cancel e)
  unfold nxt at h
  dsimp only at h
  split at h
  · rename_i d e1 e2 e3
    split_ifs at h with hm
    cases h
    obtain ⟨⟨m1, m2, m3⟩, m4, m5⟩ := may_iff hm
    dsimp only at m1 m2 m3
    refine ⟨?_, ⟨⟨m2.symm, m3.symm, n3⟩, m4, b2, b3⟩⟩
    refine step_p (d := d) (hb b1) (hb b2) (hb b3) (hb m4) (ne n1) (ne n2) (ne n3) (ne m1) (ne m2) (ne m3)
      (add_assoc _ _ _).symm ?_ ?_ ?_ (hP _ m5)
    · rw [hw _ b1, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]; exact e1
    · rw [hw _ b2, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]; exact e2
    · rw [hw _ b3, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]; exact e3
  · rename_i d e1 e2 e3
    split_ifs at h with hm
    cases h
    obtain ⟨⟨m1, m2, m3⟩, m4, m5⟩ := may_iff hm
    dsimp only at m1 m2 m3
    refine ⟨?_, ⟨⟨m1, n2, m3.symm⟩, b1, m4, b3⟩⟩
    refine step_q (d := d) (hb b1) (hb b2) (hb b3) (hb m4) (ne n1) (ne n2) (ne n3) (ne m1) (ne m2) (ne m3)
      (add_assoc _ _ _).symm ?_ ?_ ?_ (hP _ m5)
    · rw [hw _ b2, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]; exact e2
    · rw [hw _ b1, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]; exact e1
    · rw [hw _ b3, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]; exact e3
  · rename_i d e1 e2 e3
    split_ifs at h with hm
    cases h
    obtain ⟨⟨m1, m2, m3⟩, m4, m5⟩ := may_iff hm
    dsimp only at m1 m2 m3
    refine ⟨?_, ⟨⟨n1, m1, m2⟩, b1, b2, m4⟩⟩
    refine step_z (d := d) (hb b1) (hb b2) (hb b3) (hb m4) (ne n1) (ne n2) (ne n3) (ne m1) (ne m2) (ne m3)
      (add_assoc _ _ _).symm ?_ ?_ ?_ (hP _ m5)
    · rw [hw _ b3, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]; exact e3
    · rw [hw _ b1, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]; exact e1
    · rw [hw _ b2, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]; exact e2
  · exact nomatch h

/-- **What is computed near the base node is a walk**, if no boundary is near. -/
theorem play_path (hH : ∀ v, Box 7 v → H (b + v)) (hP : ∀ v, ρ v = true → P (b + v)) (s : Bool) (n : ℕ) :
    ∀ {t t' : Tr}, Good t → play κ ρ n t = some t' →
      Path (tab κ) c (kk c κ) H P (at3 s b t) (at3 s b t') := by
  induction n with
  | zero => intro t t' _ h; cases h; exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro t t' hg h
    obtain ⟨t1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hs, hg'⟩ := nxt_step (c := c) hH hP s hg h1
    exact Relation.ReflTransGen.head hs (ih hg' h2)

end Play

/-- The three rows of the walk. -/
def Row (v : Node) : Prop := -2 ≤ v.2 ∧ v.2 ≤ 0

/-- The same as a test. -/
def rowB (v : Node) : Bool := decide (-2 ≤ v.2 ∧ v.2 ≤ 0)

/-- The pair comes from the right, in two rows, and stands next to the third particle. -/
theorem play_in : ∀ κ, play κ rowB 7 ((5, -2), (5, -1), (0, 0)) = some ((1, -1), (2, -1), (0, 0)) := by
  decide +kernel

/-- The third particle goes one step deeper, and the pair goes away. -/
theorem play_out : ∀ κ, play κ rowB 5 ((1, -1), (2, -1), (0, 0)) = some ((2, -1), (3, -1), (-1, 0)) := by
  decide +kernel

/-! ## The pair alone -/

theorem alone_front : ∀ κ, pk (tab κ) 0 false (-1, 0) off = some 0 ∧ pk (tab κ) 0 true (-1, 0) off = some 4 ∧
    ∀ w, pk (tab κ) 0 w (-2, 0) off = none := by decide +kernel
theorem alone_rear : ∀ κ, pk (tab κ) 0 false (1, 0) off = none ∧ pk (tab κ) 0 false (2, 0) off = some 0 := by
  decide +kernel
theorem alone_low : ∀ κ w, pk (tab κ) 0 w (0, 1) off = none ∧ pk (tab κ) 0 w (-1, 1) off = some 3 := by
  decide +kernel
theorem alone_up : ∀ κ w, pk (tab κ) 0 w (0, -1) off = some 3 ∧ pk (tab κ) 0 w (1, -1) off = none := by
  decide +kernel
theorem alone_third : ∀ κ w, pk (tab κ) κ w off off = none := by decide +kernel

/-- In the rows near the walk, down to depth `M`, the region is the half-plane `x ≤ 0`. -/
def Strip (H : Node → Prop) (M : ℤ) : Prop :=
  ∀ v : Node, -4 ≤ v.2 → v.2 ≤ 2 → -M ≤ v.1 → v.1 ≤ 2 → (H v ↔ v.1 ≤ 0)

section Far
variable {c κ : ZMod 6} {H : Node → Prop} [DecidablePred H] {M n : ℤ}

/-- **A step of the pair while the third particle is out of sight**, at depth `n`. -/
theorem far_step (hH : Strip H M) (hn : 8 ≤ n) (hM : n + 3 ≤ M) (s : Bool) {p q x : Node} {d : ZMod 6}
    (ex : x = p + dirVec d) (rp : Row p) (rq : Row q) (rx : Row x) (xp : -n + 3 ≤ p.1 ∧ p.1 ≤ 0)
    (xq : -n + 3 ≤ q.1 ∧ q.1 ≤ 0) (xx : -n + 1 ≤ x.1 ∧ x.1 ≤ 0) (npq : p ≠ q) (nqx : q ≠ x)
    (h1 : pk (tab κ) 0 (decide (¬ p.1 + 2 ≤ 0)) (q - p) off = some d)
    (h2 : pk (tab κ) 0 (decide (¬ q.1 + 2 ≤ 0)) (p - q) off = none) :
    Step (tab κ) c (kk c κ) H Row (tri s p q (-n, 0)) (tri s x q (-n, 0)) := by
  obtain ⟨rp1, rp2⟩ := rp
  obtain ⟨rq1, rq2⟩ := rq
  obtain ⟨rx1, rx2⟩ := rx
  have e20 : pos 0 (0, 0) = (2, 0) := by decide
  have wp : ∀ v : Node, Row v → -n ≤ v.1 → v.1 ≤ 0 → wl H 0 v = decide (¬ v.1 + 2 ≤ 0) := by
    intro v hv h1 h2
    unfold wl
    rw [e20]
    have := hH (v + (2, 0)) (by have := hv.1; simp only [Prod.snd_add]; omega)
      (by have := hv.2; simp only [Prod.snd_add]; omega) (by simp only [Prod.fst_add]; omega)
      (by simp only [Prod.fst_add]; omega)
    simp only [this, Prod.fst_add]
  have wz : wl H κ (-n, 0) = false := by
    have hb := pos_box κ (0, 0) (by decide)
    simp only [Box] at hb
    refine decide_eq_false (not_not.2 ((hH _ ?_ ?_ ?_ ?_).2 ?_)) <;>
      simp only [Prod.fst_add, Prod.snd_add] <;> omega
  have fz : ∀ v : Node, -n + 3 ≤ v.1 → ¬ Box 2 ((-n, 0) - v) ∧ ¬ Box 2 (v - (-n, 0)) := by
    intro v hv
    simp only [Box, Prod.fst_sub, Prod.snd_sub]; omega
  have nz : ∀ v : Node, -n + 1 ≤ v.1 → v ≠ (-n, 0) := by
    rintro v hv rfl; dsimp only at hv; omega
  refine step_p (d := d) ((hH p ?_ ?_ ?_ ?_).2 xp.2) ((hH q ?_ ?_ ?_ ?_).2 xq.2)
    ((hH _ ?_ ?_ ?_ ?_).2 ?_) ((hH x ?_ ?_ ?_ ?_).2 xx.2) npq (nz p (by omega)) (nz q (by omega))
    (fun e => dir_ne' p d (ex.symm.trans e.symm)) nqx (nz x xx.1).symm ex ?_ ?_ ?_ ⟨rx1, rx2⟩
  all_goals try omega
  · rw [pk_far (fz p xp.1).1, wp p ⟨rp1, rp2⟩ (by omega) xp.2]; exact h1
  · rw [pk_far (fz q xq.1).1, wp q ⟨rq1, rq2⟩ (by omega) xq.2]; exact h2
  · rw [pk_far (fz q xq.1).2, pk_comm, pk_far (fz p xp.1).2]; exact alone_third κ _
where
  dir_ne' (p : Node) (d : ZMod 6) : p + dirVec d ≠ p := OneColourUnequal.dir_ne p d

/-- The same for the other particle of the pair. -/
theorem far_step' (hH : Strip H M) (hn : 8 ≤ n) (hM : n + 3 ≤ M) (s : Bool) {p q x : Node} {d : ZMod 6}
    (ex : x = q + dirVec d) (rp : Row p) (rq : Row q) (rx : Row x) (xp : -n + 3 ≤ p.1 ∧ p.1 ≤ 0)
    (xq : -n + 3 ≤ q.1 ∧ q.1 ≤ 0) (xx : -n + 1 ≤ x.1 ∧ x.1 ≤ 0) (npq : p ≠ q) (npx : p ≠ x)
    (h1 : pk (tab κ) 0 (decide (¬ q.1 + 2 ≤ 0)) (p - q) off = some d)
    (h2 : pk (tab κ) 0 (decide (¬ p.1 + 2 ≤ 0)) (q - p) off = none) :
    Step (tab κ) c (kk c κ) H Row (tri s p q (-n, 0)) (tri s p x (-n, 0)) := by
  rw [tri_swap s p q, tri_swap s p x]
  exact far_step hH hn hM _ ex rq rp rx xq xp xx npq.symm npx h1 h2

theorem nd {x y x' y' : ℤ} (h : x ≠ x' ∨ y ≠ y') : ((x, y) : Node) ≠ (x', y') := by
  intro e; cases e; simp at h

/-- **To the right**, in one row. -/
theorem walk_right (hH : Strip H M) (hn : 8 ≤ n) (hM : n + 3 ≤ M) (s : Bool) {y : ℤ} (hy : y ≤ -1) (k : ℕ) :
    ∀ x : ℤ, x + k = y → -n + 4 ≤ x →
      Path (tab κ) c (kk c κ) H Row (tri s (x, -1) (x - 1, -1) (-n, 0)) (tri s (y, -1) (y - 1, -1) (-n, 0)) := by
  induction k with
  | zero =>
    intro x h _
    rw [show x = y by simpa using h]; exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro x h hx
    push_cast at h
    have r1 : ∀ x : ℤ, Row (x, -1) := fun x => ⟨by norm_num, by norm_num⟩
    have hx2 : x ≤ -2 := by omega
    have s1 : Step (tab κ) c (kk c κ) H Row (tri s (x, -1) (x - 1, -1) (-n, 0))
        (tri s (x + 1, -1) (x - 1, -1) (-n, 0)) := by
      refine far_step (d := 0) hH hn hM s (Prod.ext rfl (by simp [dirVec])) (r1 _) (r1 _) (r1 _) ?_ ?_ ?_
        (nd (by omega)) (nd (by omega)) ?_ ?_ <;> dsimp only
      any_goals omega
      · rw [decide_eq_false (by omega), show ((x - 1, -1) : Node) - (x, -1) = (-1, 0) from
          Prod.ext (by simp) (by simp)]
        exact (alone_front κ).1
      · rw [decide_eq_false (by omega), show ((x, -1) : Node) - (x - 1, -1) = (1, 0) from
          Prod.ext (by simp) (by simp)]
        exact (alone_rear κ).1
    have s2 : Step (tab κ) c (kk c κ) H Row (tri s (x + 1, -1) (x - 1, -1) (-n, 0))
        (tri s (x + 1, -1) (x, -1) (-n, 0)) := by
      refine far_step' (d := 0) hH hn hM s (Prod.ext (by simp [dirVec]) (by simp [dirVec])) (r1 _) (r1 _)
        (r1 _) ?_ ?_ ?_ (nd (by omega)) (nd (by omega)) ?_ ?_ <;> dsimp only
      any_goals omega
      · rw [decide_eq_false (by omega), show ((x + 1, -1) : Node) - (x - 1, -1) = (2, 0) from
          Prod.ext (by simp only [Prod.fst_sub]; ring) (by simp)]
        exact (alone_rear κ).2
      · rw [show ((x - 1, -1) : Node) - (x + 1, -1) = (-2, 0) from
          Prod.ext (by simp only [Prod.fst_sub]; ring) (by simp)]
        exact (alone_front κ).2.2 _
    have := ih (x + 1) (by omega) (by omega)
    rw [add_sub_cancel_right] at this
    exact (Relation.ReflTransGen.head s1 (Relation.ReflTransGen.head s2 this))

/-- **The turn**: the front particle reads the boundary and goes down. -/
theorem walk_turn (hH : Strip H M) (hn : 8 ≤ n) (hM : n + 3 ≤ M) (s : Bool) :
    Path (tab κ) c (kk c κ) H Row (tri s (-1, -1) (-1 - 1, -1) (-n, 0)) (tri s (-2, -2) (-2, -1) (-n, 0)) := by
  have s1 : Step (tab κ) c (kk c κ) H Row (tri s (-1, -1) (-2, -1) (-n, 0))
      (tri s (-1, -2) (-2, -1) (-n, 0)) := by
    refine far_step (d := 4) hH hn hM s (by decide) (by unfold Row; decide) (by unfold Row; decide)
      (by unfold Row; decide) ?_ ?_ ?_ (by decide) (by decide) (alone_front κ).2.1 (alone_rear κ).1 <;>
      dsimp only <;> omega
  have s2 : Step (tab κ) c (kk c κ) H Row (tri s (-1, -2) (-2, -1) (-n, 0))
      (tri s (-2, -2) (-2, -1) (-n, 0)) := by
    refine far_step (d := 3) hH hn hM s (by decide) (by unfold Row; decide) (by unfold Row; decide)
      (by unfold Row; decide) ?_ ?_ ?_ (by decide) (by decide) (alone_low κ _).2 (alone_up κ _).2 <;>
      dsimp only <;> omega
  exact Relation.ReflTransGen.head s1 (Relation.ReflTransGen.head s2 Relation.ReflTransGen.refl)

/-- **To the left**, in two rows. -/
theorem walk_left (hH : Strip H M) (hn : 8 ≤ n) (hM : n + 3 ≤ M) (s : Bool) (k : ℕ) :
    ∀ x : ℤ, x = -n + 5 + k → x ≤ -2 →
      Path (tab κ) c (kk c κ) H Row (tri s (x, -2) (x, -1) (-n, 0))
        (tri s (-n + 5, -2) (-n + 5, -1) (-n, 0)) := by
  induction k with
  | zero =>
    intro x h _
    rw [show x = -n + 5 by simpa using h]; exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro x h hx
    push_cast at h
    have r1 : ∀ x : ℤ, Row (x, -1) := fun x => ⟨by norm_num, by norm_num⟩
    have r2 : ∀ x : ℤ, Row (x, -2) := fun x => ⟨by norm_num, by norm_num⟩
    have s1 : Step (tab κ) c (kk c κ) H Row (tri s (x, -2) (x, -1) (-n, 0))
        (tri s (x, -2) (x - 1, -1) (-n, 0)) := by
      refine far_step' (d := 3) hH hn hM s (Prod.ext (by simp [dirVec, sub_eq_add_neg]) (by simp [dirVec]))
        (r2 _) (r1 _) (r1 _) ?_ ?_ ?_ (nd (by omega)) (nd (by omega)) ?_ ?_ <;> dsimp only
      any_goals omega
      · rw [show ((x, -2) : Node) - (x, -1) = (0, -1) from Prod.ext (by simp) (by simp)]
        exact (alone_up κ _).1
      · rw [show ((x, -1) : Node) - (x, -2) = (0, 1) from Prod.ext (by simp) (by simp)]
        exact (alone_low κ _).1
    have s2 : Step (tab κ) c (kk c κ) H Row (tri s (x, -2) (x - 1, -1) (-n, 0))
        (tri s (x - 1, -2) (x - 1, -1) (-n, 0)) := by
      refine far_step (d := 3) hH hn hM s (Prod.ext (by simp [dirVec, sub_eq_add_neg]) (by simp [dirVec]))
        (r2 _) (r1 _) (r2 _) ?_ ?_ ?_ (nd (by omega)) (nd (by omega)) ?_ ?_ <;> dsimp only
      any_goals omega
      · rw [show ((x - 1, -1) : Node) - (x, -2) = (-1, 1) from Prod.ext (by simp) (by simp)]
        exact (alone_low κ _).2
      · rw [show ((x, -2) : Node) - (x - 1, -1) = (1, -1) from Prod.ext (by simp) (by simp)]
        exact (alone_up κ _).2
    exact Relation.ReflTransGen.head s1 (Relation.ReflTransGen.head s2 (ih (x - 1) (by omega) (by omega)))

end Far

/-! ## The configurations of the walk -/

/-- The third particle at depth `n`, contracted, and the pair next to it. -/
def Beside (n : ℤ) (g : Fin 3 → Node) : Prop := ∃ s, g = tri s (-n + 1, -1) (-n + 2, -1) (-n, 0)

/-- The third particle at depth `n`, contracted, and the pair in the row below with its front at `x`. -/
def Away (n x : ℤ) (g : Fin 3 → Node) : Prop := ∃ s, g = tri s (x, -1) (x - 1, -1) (-n, 0)

/-- The start: next to each other, the third particle at depth `8`. -/
def start : Fin 3 → Node := ![(-7, -1), (-6, -1), (-8, 0)]

theorem start_ok : Start start :=
  OneColourMotions.start_of 0 (by decide) (by unfold lattice; decide) ⟨1, 2, by decide, by decide⟩

theorem start_beside : Beside 8 start := ⟨false, by decide⟩

theorem Beside.row {n : ℤ} {g : Fin 3 → Node} (h : Beside n g) (i : Fin 3) : Row (g i) := by
  obtain ⟨s, rfl⟩ := h
  cases s <;> revert i <;> refine all3 ?_ ?_ ?_ <;> exact ⟨by norm_num [tri], by norm_num [tri]⟩

section Tour
variable {c κ : ZMod 6} {H : Node → Prop} [DecidablePred H] {M n : ℤ}

/-- **From the third particle to the right**: it goes one step deeper, and the pair goes away until its
front is at `x`. -/
theorem tour_out (hH : Strip H M) (hw : ∀ v, Box 7 v → H ((-n, 0) + v)) (hn : 8 ≤ n) (hM : n + 4 ≤ M)
    {x : ℤ} (h1 : -n + 3 ≤ x) (h2 : x ≤ -1) (s : Bool) :
    Path (tab κ) c (kk c κ) H Row (tri s (-n + 1, -1) (-n + 2, -1) (-n, 0))
      (tri (!s) (x, -1) (x - 1, -1) (-(n + 1), 0)) := by
  have p1 := play_path (c := c) hw (P := Row) (ρ := rowB) (fun v hv => by
    have := of_decide_eq_true hv
    simp only [Row, Prod.snd_add]; omega) s 5 (by decide) (play_out κ)
  have e1 : at3 s (-n, 0) ((1, -1), (2, -1), (0, 0)) = tri s (-n + 1, -1) (-n + 2, -1) (-n, 0) := by
    simp [at3]
  have e2 : at3 s (-n, 0) ((2, -1), (3, -1), (-1, 0)) =
      tri (!s) (-n + 3, -1) (-n + 3 - 1, -1) (-(n + 1), 0) := by
    rw [tri_swap (!s), Bool.not_not]
    unfold at3
    simp only [Prod.mk_add_mk, zero_add]
    rw [show -n + 3 - 1 = -n + 2 by ring, show -(n + 1) = -n + -1 by ring]
  rw [e1, e2] at p1
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x - (-n + 3) by omega)
  exact p1.trans (walk_right hH (by omega) (by omega) _ h2 k _ (by omega) (by omega))

/-- **To the side and back to the third particle.** -/
theorem tour_back (hH : Strip H M) (hw : ∀ v, Box 7 v → H ((-n, 0) + v)) (hn : 8 ≤ n) (hM : n + 3 ≤ M)
    {x : ℤ} (h1 : -n + 4 ≤ x) (h2 : x ≤ -1) (s : Bool) :
    Path (tab κ) c (kk c κ) H Row (tri s (x, -1) (x - 1, -1) (-n, 0))
      (tri s (-n + 1, -1) (-n + 2, -1) (-n, 0)) := by
  have p1 := play_path (c := c) hw (P := Row) (ρ := rowB) (fun v hv => by
    have := of_decide_eq_true hv
    simp only [Row, Prod.snd_add]; omega) s 7 (by decide) (play_in κ)
  have e1 : at3 s (-n, 0) ((1, -1), (2, -1), (0, 0)) = tri s (-n + 1, -1) (-n + 2, -1) (-n, 0) := by
    simp [at3]
  have e2 : at3 s (-n, 0) ((5, -2), (5, -1), (0, 0)) = tri s (-n + 5, -2) (-n + 5, -1) (-n, 0) := by
    simp [at3]
  rw [e1, e2] at p1
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -1 - x by omega)
  obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -2 - (-n + 5) by omega)
  exact (walk_right hH hn hM s le_rfl k x (by omega) h1).trans ((walk_turn hH hn hM s).trans
    ((walk_left hH hn hM s l (-2) (by omega) le_rfl).trans p1))

/-- The names of the pair in round `k`. -/
def alt (k : ℕ) : Bool := decide (k % 2 = 1)

theorem alt_succ (k : ℕ) : alt (k + 1) = !alt k := by
  unfold alt
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [h, show (k + 1) % 2 = 1 by omega]; rfl
  · rw [h, show (k + 1) % 2 = 0 by omega]; rfl

/-- The configurations at which the walk is watched: next to each other in round `k`, and then with the
front of the pair at `X k`. -/
def post (X : ℕ → ℤ) (j : ℕ) : Fin 3 → Node :=
  if j % 2 = 0 then tri (alt (j / 2)) (-((j / 2 : ℕ) + 8) + 1, -1) (-((j / 2 : ℕ) + 8) + 2, -1) (-((j / 2 : ℕ) + 8), 0)
  else tri (alt (j / 2 + 1)) (X (j / 2), -1) (X (j / 2) - 1, -1) (-((j / 2 : ℕ) + 9), 0)

theorem post_even (X : ℕ → ℤ) (k : ℕ) : post X (2 * k) =
    tri (alt k) (-((k : ℤ) + 8) + 1, -1) (-((k : ℤ) + 8) + 2, -1) (-((k : ℤ) + 8), 0) := by
  unfold post
  rw [ite_eq_left (by omega), show 2 * k / 2 = k by omega]

theorem post_odd (X : ℕ → ℤ) (k : ℕ) : post X (2 * k + 1) =
    tri (alt (k + 1)) (X k, -1) (X k - 1, -1) (-((k : ℤ) + 9), 0) := by
  unfold post
  rw [ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega]

theorem post_beside (X : ℕ → ℤ) (k : ℕ) : Beside (k + 8) (post X (2 * k)) := ⟨_, post_even X k⟩
theorem post_away (X : ℕ → ℤ) (k : ℕ) : Away (k + 9) (X k) (post X (2 * k + 1)) := ⟨_, post_odd X k⟩

theorem post_path {X : ℕ → ℤ} (hX : ∀ k : ℕ, -(k : ℤ) - 5 ≤ X k ∧ X k ≤ -1) (hH : Strip H M)
    {N : ℕ} (hw : ∀ k : ℕ, k ≤ N → ∀ v, Box 7 v → H ((-((k : ℤ) + 8), 0) + v)) (hM : (N : ℤ) + 12 ≤ M) (j : ℕ)
    (hj : j < 2 * N) : Path (tab κ) c (kk c κ) H Row (post X j) (post X (j + 1)) := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
  · have hx := hX k
    rw [post_even, post_odd, alt_succ, show -((k : ℤ) + 9) = -((k : ℤ) + 8 + 1) by ring]
    exact tour_out hH (hw k (by omega)) (by omega) (by omega) (by omega) hx.2 _
  · have hx := hX k
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, post_even, post_odd,
      show ((k + 1 : ℕ) : ℤ) + 8 = (k : ℤ) + 9 by push_cast; ring]
    have hw' := hw (k + 1) (by omega)
    rw [show ((k + 1 : ℕ) : ℤ) + 8 = (k : ℤ) + 9 by push_cast; ring] at hw'
    exact tour_back hH hw' (by omega) (by omega) (by omega) hx.2 _

/-- The third particle is elsewhere after each round, so the configurations differ. -/
theorem post_ne (X : ℕ → ℤ) (hX : ∀ k : ℕ, -(k : ℤ) - 5 ≤ X k ∧ X k ≤ -1) (j : ℕ) : post X j ≠ post X (j + 1) := by
  have h2 : ∀ s p q z, tri s p q z 2 = z := fun s p q z => by cases s <;> rfl
  obtain ⟨k, rfl | rfl⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
  · intro h
    have := congrArg Prod.fst (congrFun h 2)
    rw [post_even, post_odd, h2, h2] at this
    dsimp only at this; omega
  · intro h
    have hx := (hX k).1
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, post_even, post_odd] at h
    have h0 := congrArg Prod.fst (congrFun h 0)
    have h1 := congrArg Prod.fst (congrFun h 1)
    cases hs : alt (k + 1) <;> rw [hs] at h0 h1 <;> simp [tri] at h0 h1 <;> omega

end Tour

theorem post_zero (X : ℕ → ℤ) : post X 0 = start := by
  have := post_even X 0
  rw [Nat.mul_zero] at this
  rw [this]; decide

section Watch
variable {c κ : ZMod 6} {H : Node → Prop} [DecidablePred H] {ev : ℕ → Silbot.Event (Fin 3)}

/-- **The rounds under every fair schedule**, in every region that looks like the half-plane near the
rows of the walk. -/
theorem rounds {X : ℕ → ℤ} (hX : ∀ k : ℕ, -(k : ℤ) - 5 ≤ X k ∧ X k ≤ -1) {N : ℕ}
    (hH : Strip H ((N : ℤ) + 12)) (hw : ∀ k : ℕ, k ≤ N → ∀ v, Box 7 v → H ((-((k : ℤ) + 8), 0) + v))
    (hf : AFair ev) (n : ℕ) (hn : n < N) : ∃ t1 t2 t3, 2 * n ≤ t1 ∧ t1 < t2 ∧ t2 < t3 ∧
      (∃ g, Beside (n + 8) g ∧ (arun (shuttle c κ) (kk c κ) H ev (ast start) t1).1 = con g) ∧
      (∃ g, Away (n + 9) (X n) g ∧ (arun (shuttle c κ) (kk c κ) H ev (ast start) t2).1 = con g) ∧
      (∃ g, Beside (n + 9) g ∧ (arun (shuttle c κ) (kk c κ) H ev (ast start) t3).1 = con g) ∧
      ∀ t ≤ t3, ∀ i, Row ((arun (shuttle c κ) (kk c κ) H ev (ast start) t).1 i).head := by
  obtain ⟨u, u1, u2, u3⟩ := visits (T := tab κ) (c := c) (K := kk c κ) (H := H) (P := Row)
    (G := fun j => post X (min j (2 * N))) (s0 := ast start) hf (fun j => by
      rcases Nat.lt_or_ge j (2 * N) with h | h
      · rw [min_eq_left h.le, min_eq_left (show j + 1 ≤ 2 * N by omega)]
        exact post_path hX hH hw le_rfl j h
      · rw [min_eq_right h, min_eq_right (show 2 * N ≤ j + 1 by omega)]
        exact Relation.ReflTransGen.refl) (fun i => by
      rw [Nat.zero_min, post_zero]; exact start_beside.row i) (by
      rw [Nat.zero_min, post_zero]; exact ⟨rfl, fun _ => Or.inl rfl⟩)
  have u2' : ∀ j ≤ 2 * N, Rest (post X j) (arun (rule (tab κ) c) (kk c κ) H ev (ast start) (u j)) :=
    fun j hj => by have := u2 j; rwa [min_eq_left hj] at this
  have lt : ∀ j < 2 * N, u j < u (j + 1) := fun j hj =>
    lt_of_le_of_ne (u1 (Nat.le_succ j)) (Rest.ne (post_ne X hX j) (u2' j hj.le) (u2' (j + 1) hj))
  have ge : ∀ j ≤ 2 * N, j ≤ u j := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih => intro hj; have := ih (by omega); have := lt j (by omega); omega
  refine ⟨u (2 * n), u (2 * n + 1), u (2 * (n + 1)), ge _ (by omega), lt _ (by omega), lt _ (by omega),
    ⟨_, post_beside X n, (u2' _ (by omega)).1⟩, ⟨_, post_away X n, (u2' _ (by omega)).1⟩,
    ⟨_, ?_, (u2' _ (by omega)).1⟩, u3 _⟩
  have := post_beside X (n + 1)
  rwa [show ((n + 1 : ℕ) : ℤ) + 8 = (n : ℤ) + 9 by push_cast; ring] at this

end Watch

/-! ## The half-plane -/

theorem half_iff (v : Node) : Half 1 0 v ↔ v.1 ≤ 0 := by simp [Half, ht]

theorem half_strip (M : ℤ) : Strip (Half 1 0) M := fun v _ _ _ _ => half_iff v

theorem half_window (k : ℕ) (v : Node) (h : Box 7 v) : Half 1 0 ((-((k : ℤ) + 8), 0) + v) := by
  rw [half_iff]
  simp only [Box] at h
  simp only [Prod.fst_add]; omega

/-! ## The runs of the model -/

section Model
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {out : View 1 → Finset (List (ZMod 6))}
  {K : Fin 3 → ZMod 6} {w : World} {r : Silbot.Run (Fin 3)}

/-- **As long as nobody enters the black hole, a run of the model is a motion `arun`** in the region of the
nodes of the area. -/
theorem model_run (ho : r.orient = ori K) (t : ℕ)
    (h : ∀ v ≤ t, ∀ i, ((arun rule K w.area.Has r.ev (ast w.start) v).1 i).head ≠ w.hole) :
    Rel (states (alg rule out) w r t) (emb (arun rule K w.area.Has r.ev (ast w.start) t).1)
      (arun rule K w.area.Has r.ev (ast w.start) t).2 := by
  induction t with
  | zero => exact ⟨fun i => rfl, fun i S hS => Option.some.inj hS, fun _ _ => rfl⟩
  | succ t ih =>
    have ih := ih fun v hv => h v (by omega)
    have hne := h (t + 1) le_rfl
    have e : states (alg rule out) w r (t + 1) =
        (states (alg rule out) w r t).step (alg rule out) w (ori K) (r.ev t) := by rw [← ho]; rfl
    rw [e]
    rw [arun] at hne ⊢
    generalize states (alg rule out) w r t = s at ih
    generalize arun rule K w.area.Has r.ev (ast w.start) t = a at ih hne
    obtain ⟨f, p⟩ := a
    dsimp only at ih
    cases hev : r.ev t with
    | idle => exact ih
    | look i =>
      simp only [astep]
      by_cases hp : p i = none
      · rw [ite_eq_left hp]
        have := (st_look (rule := rule) (out := out) (w := w) (K := K) ih i fun _ => hp).2
        rw [wf_region (H := w.area.Has) (S := f i) rfl fun _ _ => Iff.rfl] at this
        exact this
      · rw [ite_eq_right hp, step_look_idle _ _ _ fun hh => hp ?_]
        · exact ih
        · have := ih.2.2 i (by simp [emb])
          rw [hh.2] at this; exact this.symm
    | move i =>
      rw [hev] at hne
      simp only [astep] at hne ⊢
      cases hp : p i with
      | none =>
        have := ih.2.2 i (by simp [emb])
        rw [hp] at this
        rw [step_move_idle _ _ _ (Or.inr (Option.map_eq_none_iff.1 this))]
        exact ih
      | some a =>
        rw [hp] at hne
        dsimp only at hne ⊢
        have h1 := (st_move (rule := rule) (out := out) (w := w) (K := K) ih i fun _ => hp).2
        have h2 := hne i
        rw [Function.update_self] at h2
        have e2 : push w.hole (emb f) i a = emb (Function.update f i (mv (emb f) (f i) a)) := by
          show Function.update (emb f) i (if (mv (emb f) (f i) a).head = w.hole then none else
            some (mv (emb f) (f i) a)) = _
          rw [ite_eq_right h2]
          funext j
          by_cases hj : j = i
          · subst hj; simp [emb]
          · simp [emb, Function.update_of_ne hj]
        rw [e2] at h1
        exact h1

end Model

/-- In the state `s` all particles are alive, contracted, and at the nodes `g`. -/
def Shows (s : State 1) (g : Fin 3 → Node) : Prop :=
  ∀ i, s.cfg.alive i = true ∧ s.cfg.shape i = ⟨g i, none⟩

/-! ## The round robin -/

/-- The round robin as a sequence of looks and moves. -/
def rrE (t : ℕ) : Silbot.Event (Fin 3) := if t % 2 = 0 then .look (tn (t / 2)) else .move (tn (t / 2))

theorem rrE_fair : AFair rrE := by
  intro i t
  have hi := i.isLt
  have e : tn (3 * t + i) = i := Fin.ext (by simp only [tn]; omega)
  refine ⟨⟨2 * (3 * t + i), by omega, ?_⟩, 2 * (3 * t + i) + 1, by omega, ?_⟩
  · unfold rrE
    rw [ite_eq_left (by omega), show 2 * (3 * t + (i : ℕ)) / 2 = 3 * t + i by omega, e]
  · unfold rrE
    rw [ite_eq_right (by omega), show (2 * (3 * t + (i : ℕ)) + 1) / 2 = 3 * t + i by omega, e]

section Robin
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {K : Fin 3 → ZMod 6} {H : Node → Prop}
  [DecidablePred H]

theorem arun_rr (g : Fin 3 → Node) (t : ℕ) :
    arun rule K H rrE (ast g) (2 * t) = (rflow rule K H (con g) t, fun _ => none) ∧
    (arun rule K H rrE (ast g) (2 * t + 1)).1 = rflow rule K H (con g) t := by
  have ev0 : ∀ t, rrE (2 * t) = .look (tn t) := fun t => by
    unfold rrE; rw [ite_eq_left (by omega), show 2 * t / 2 = t by omega]
  have ev1 : ∀ t, rrE (2 * t + 1) = .move (tn t) := fun t => by
    unfold rrE; rw [ite_eq_right (by omega), show (2 * t + 1) / 2 = t by omega]
  have look : ∀ t, arun rule K H rrE (ast g) (2 * t) = (rflow rule K H (con g) t, fun _ => none) →
      arun rule K H rrE (ast g) (2 * t + 1) = (rflow rule K H (con g) t, Function.update (fun _ => none) (tn t)
        (some (rdec rule K H (emb (rflow rule K H (con g) t)) (tn t) (rflow rule K H (con g) t (tn t))))) := by
    intro t h
    rw [arun, h, ev0]; simp only [astep, ite_true]
  have main : ∀ t, arun rule K H rrE (ast g) (2 * t) = (rflow rule K H (con g) t, fun _ => none) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, arun, look t ih, ev1]
      simp only [astep, Function.update_self, Function.update_idem]
      refine Prod.ext rfl ?_
      exact Function.update_eq_self (tn t) (fun _ : Fin 3 => (none : Option Silbot.Decision))
  exact ⟨main t, by rw [look t (main t)]⟩

theorem arun_half (g : Fin 3 → Node) (t : ℕ) :
    (arun rule K H rrE (ast g) t).1 = rflow rule K H (con g) (t / 2) := by
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · have := (arun_rr (rule := rule) (K := K) (H := H) g (t / 2)).1
    rw [show 2 * (t / 2) = t by omega] at this; rw [this]
  · have := (arun_rr (rule := rule) (K := K) (H := H) g (t / 2)).2
    rwa [show 2 * (t / 2) + 1 = t by omega] at this

/-- A configuration that comes back up to a translation, when the same particle has its turn. -/
theorem period {c : Cf} {E : Node} (hE : ∀ x, H (x + E) ↔ H x) {a b : ℕ} (hab : a < b) (h3 : a % 3 = b % 3)
    (h : rflow rule K H c b = shift E (rflow rule K H c a)) (n : ℕ) :
    rflow rule K H c (a + (b - a) + n) = shift E (rflow rule K H c (a + n)) := by
  rw [show a + (b - a) = b by omega]
  induction n with
  | zero => exact h
  | succ n ih =>
    have e : tn (b + n) = tn (a + n) := Fin.ext (by simp only [tn]; omega)
    rw [← add_assoc, ← add_assoc, rflow, rflow, ih, e, ract_shift hE]

end Robin

/-! ## Two more motions of the same rule -/

/-- The start of the motion along the side, relative to a base node. -/
def side0 (_κ : ZMod 6) : Tr := ((0, 0), (-2, 0), (-1, 0))
/-- The start of the motion away from the side. -/
def away0 (κ : ZMod 6) : Tr :=
  if κ = 1 then ((0, 0), (-1, -1), (-1, 0)) else
  if κ = 5 then ((0, 0), (-1, -1), (0, -1)) else ((0, 0), (-2, 2), (-1, 1))
/-- The translation of the motion away from the side. -/
def awayE (κ : ZMod 6) : Node := if κ = 1 ∨ κ = 5 then (-1, 1) else (-1, 0)

/-- A shifted group. -/
def shT (E : Node) (t : Tr) : Tr := (t.1 + E, t.2.1 + E, t.2.2 + E)

theorem play_side : ∀ κ, Good (side0 κ) ∧
    play κ (fun v => decide (v.1 ≤ 5)) 3 (side0 κ) = some (shT (0, -1) (side0 κ)) := by decide +kernel
theorem play_away : ∀ κ, Good (away0 κ) ∧
    play κ (fun v => decide (v.1 ≤ 5)) 3 (away0 κ) = some (shT (awayE κ) (away0 κ)) := by decide +kernel

theorem at3_shT (s : Bool) (b E : Node) (t : Tr) : at3 s b (shT E t) = at3 s (b + E) t := by
  unfold at3 shT
  congr 1 <;> (dsimp only; abel)

theorem con_at3 (b E : Node) (t : Tr) : con (at3 false (b + E) t) = shift E (con (at3 false b t)) := by
  funext i
  revert i
  refine all3 ?_ ?_ ?_ <;>
  · show (⟨b + E + _, none⟩ : Silbot.Shape) = ⟨b + _ + E, none⟩
    rw [add_right_comm]

section Cycle
variable {c κ : ZMod 6} {H : Node → Prop} [DecidablePred H]

/-- The base nodes of a periodic motion. -/
def base (E : Node) (n : ℕ) : Node := (-10 + n * E.1, n * E.2)

theorem base_succ (E : Node) (n : ℕ) : base E (n + 1) = base E n + E := by
  unfold base
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring

/-- A group that repeats three steps up to a translation that does not lead to the side. -/
theorem cycle (hH : ∀ v : Node, v.1 ≤ 0 → H v) {E : Node} (hE : E.1 ≤ 0) (hE0 : E ≠ 0) {t : Tr}
    (hg : Good t) (hp : play κ (fun v => decide (v.1 ≤ 5)) 3 t = some (shT E t)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      (∀ n, rflow (shuttle c κ) (kk c κ) H (con (at3 false (-10, 0) t)) (u n / 2) =
        con (at3 false (base E n) t)) ∧
      ∀ m i, (rflow (shuttle c κ) (kk c κ) H (con (at3 false (-10, 0) t)) m i).head.1 ≤ -5 := by
  have b0 : base E 0 = (-10, 0) := by simp [base]
  have hb : ∀ n, (base E n).1 ≤ -10 := by
    intro n
    have : (n : ℤ) * E.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hE
    show -10 + (n : ℤ) * E.1 ≤ -10
    omega
  obtain ⟨u, u1, u2, u3⟩ := visits (T := tab κ) (c := c) (K := kk c κ) (H := H) (ev := rrE)
    (P := fun v => v.1 ≤ -5) (G := fun n => at3 false (base E n) t) (s0 := ast (at3 false (-10, 0) t))
    rrE_fair (fun n => by
      rw [base_succ, ← at3_shT]
      refine play_path (fun v hv => hH _ ?_) (fun v hv => ?_) false 3 hg hp
      · have := hb n
        simp only [Box] at hv
        simp only [Prod.fst_add]; omega
      · have := hb n
        have := of_decide_eq_true hv
        simp only [Prod.fst_add]; omega) (by
      have := hb 0
      obtain ⟨-, h1, h2, h3⟩ := hg
      simp only [Box] at h1 h2 h3
      refine all3 ?_ ?_ ?_ <;> simp [at3, tri] <;> omega) (by
      rw [b0]; exact ⟨rfl, fun _ => Or.inl rfl⟩)
  have hs : StrictMono u := strictMono_nat_of_lt_succ fun n => by
    refine lt_of_le_of_ne (u1 (Nat.le_succ n)) (Rest.ne (fun h => ?_) (u2 n) (u2 (n + 1)))
    have := congrFun h 0
    rw [base_succ] at this
    change base E n + t.1 = base E n + E + t.1 at this
    exact hE0 (by simpa using add_right_cancel this)
  refine ⟨u, hs, fun n => ?_, fun m i => ?_⟩
  · rw [← arun_half]; exact (u2 n).1
  · have := u3 (2 * m) (2 * m) (hs.id_le _) i
    rw [arun_half, show 2 * m / 2 = m by omega] at this
    exact this

/-- The motion of the round robin is periodic up to a multiple of the translation. -/
theorem cycle_period (hH : ∀ v : Node, v.1 ≤ 0 → H v) {E : Node} (hE : E.1 ≤ 0) (hE0 : E ≠ 0)
    (hinv : ∀ k : ℕ, ∀ x, H (x + (k * E.1, k * E.2)) ↔ H x) {t : Tr}
    (hg : Good t) (hp : play κ (fun v => decide (v.1 ≤ 5)) 3 t = some (shT E t)) :
    ∃ k : ℕ, 0 < k ∧ ∃ r q, 0 < q ∧ ∀ n,
      rflow (shuttle c κ) (kk c κ) H (con (at3 false (-10, 0) t)) (r + q + n) = shift (k * E.1, k * E.2)
        (rflow (shuttle c κ) (kk c κ) H (con (at3 false (-10, 0) t)) (r + n)) := by
  obtain ⟨u, u1, u2, -⟩ := cycle (c := c) hH hE hE0 hg hp
  obtain ⟨a, b, hab, h3⟩ : ∃ a b, a < b ∧ u a / 2 % 3 = u b / 2 % 3 := by
    by_contra hcon
    push Not at hcon
    have h1 := hcon 0 1 (by omega)
    have h2 := hcon 0 2 (by omega)
    have h3 := hcon 0 3 (by omega)
    have h4 := hcon 1 2 (by omega)
    have h5 := hcon 1 3 (by omega)
    have h6 := hcon 2 3 (by omega)
    omega
  have hba : base E b = base E a + (((b - a : ℕ) : ℤ) * E.1, ((b - a : ℕ) : ℤ) * E.2) := by
    unfold base
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;>
      rw [Nat.cast_sub hab.le] <;> ring
  have he : rflow (shuttle c κ) (kk c κ) H (con (at3 false (-10, 0) t)) (u b / 2) =
      shift (((b - a : ℕ) : ℤ) * E.1, ((b - a : ℕ) : ℤ) * E.2)
        (rflow (shuttle c κ) (kk c κ) H (con (at3 false (-10, 0) t)) (u a / 2)) := by
    rw [u2, u2, hba, con_at3]
  have hlt : u a / 2 < u b / 2 := by
    refine lt_of_le_of_ne (Nat.div_le_div_right (u1 hab).le) fun h => ?_
    rw [h, u2, hba, con_at3] at he
    have h0 := congrArg (fun f : Cf => (f 0).head) he
    simp only [shift, shS] at h0
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    have hpos : (0 : ℤ) < ((b - a : ℕ) : ℤ) := by exact_mod_cast Nat.sub_pos_of_lt hab
    apply hE0
    refine Prod.ext ?_ ?_
    · have : ((b - a : ℕ) : ℤ) * E.1 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hpos.ne'
    · have : ((b - a : ℕ) : ℤ) * E.2 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hpos.ne'
  exact ⟨b - a, by omega, u a / 2, u b / 2 - u a / 2, by omega, period (hinv _) hlt h3 he⟩

end Cycle

theorem start_side : ∀ κ, Function.Injective (at3 false (-10, 0) (side0 κ)) ∧
    (∃ k, (∀ i, i ≠ k → ∃ d, at3 false (-10, 0) (side0 κ) i = at3 false (-10, 0) (side0 κ) k + dirVec d) ∧
      ∃ i j, i ≠ j ∧ ∀ d, at3 false (-10, 0) (side0 κ) j ≠ at3 false (-10, 0) (side0 κ) i + dirVec d) ∧
    ∀ i, (at3 false (-10, 0) (side0 κ) i).1 ≤ 0 := by unfold Function.Injective; decide +kernel

theorem start_away : ∀ κ, Function.Injective (at3 false (-10, 0) (away0 κ)) ∧
    (∃ k, (∀ i, i ≠ k → ∃ d, at3 false (-10, 0) (away0 κ) i = at3 false (-10, 0) (away0 κ) k + dirVec d) ∧
      ∃ i j, i ≠ j ∧ ∀ d, at3 false (-10, 0) (away0 κ) j ≠ at3 false (-10, 0) (away0 κ) i + dirVec d) ∧
    ∀ i, (at3 false (-10, 0) (away0 κ) i).1 ≤ 0 := by unfold Function.Injective; decide +kernel

/-- Two equal rotations: they are `kk c κ`. -/
theorem kk_of {K : Fin 3 → ZMod 6} (h : K 1 = K 0) : K = kk (K 0) (K 2 - K 0) :=
  funext (all3 rfl h (by simp [kk]))

end OneColourPair

/-! ## The results -/

open OneColourPair OneColourMotions OneColourProximity OneColourSide Fresh in
/-- **A pair with equal rotations goes to the side and comes back to the third particle, under every fair
schedule.** -/
theorem oneColourPair_shuttle (c κ : ZMod 6) : LoneStays (shuttle c κ) ∧ Start start ∧
    (∀ i, Half 1 0 (start i)) ∧ ∀ ev, AFair ev → ∀ n : ℕ, ∃ t1 t2 t3, 2 * n ≤ t1 ∧ t1 < t2 ∧ t2 < t3 ∧
      (∃ g, Beside (n + 8) g ∧ (arun (shuttle c κ) ![c, c, c + κ] (Half 1 0) ev (ast start) t1).1 = con g) ∧
      (∃ g, Away (n + 9) (-1) g ∧ (arun (shuttle c κ) ![c, c, c + κ] (Half 1 0) ev (ast start) t2).1 = con g) ∧
      ∃ g, Beside (n + 9) g ∧ (arun (shuttle c κ) ![c, c, c + κ] (Half 1 0) ev (ast start) t3).1 = con g := by
  refine ⟨shuttle_loneStays c κ, start_ok, by unfold Half; decide, fun ev hf n => ?_⟩
  obtain ⟨t1, t2, t3, h0, h1, h2, h3, h4, h5, -⟩ := rounds (c := c) (κ := κ) (H := Half 1 0) (ev := ev)
    (X := fun _ => -1) (fun k => ⟨by omega, le_rfl⟩) (N := n + 1) (half_strip _)
    (fun k _ v hv => half_window k v hv) hf n (by omega)
  exact ⟨t1, t2, t3, h0, h1, h2, h3, h4, h5⟩

open OneColourPair OneColourFixedOpp OneColourProximity OneColourSide Fresh in
/-- **The same in the runs of the model.** -/
theorem oneColourPair_shuttle_model (c κ : ZMod 6) (out : View 1 → Finset (List (ZMod 6))) (N : ℕ) (h : Node)
    (hh : h.1 ≤ 0) (hr : ¬ (-2 ≤ h.2 ∧ h.2 ≤ 0)) : ∃ w : World, w.Admitted ∧ w.hole = h ∧ w.start = start ∧
      ∀ r, Admissible (alg (shuttle c κ) out) w r → r.orient = (fun i => ⟨![c, c, c + κ] i, false⟩) →
        ∀ n < N, ∃ t1 t2 t3, t1 < t2 ∧ t2 < t3 ∧
          (∃ g, Beside (n + 8) g ∧ Shows (states (alg (shuttle c κ) out) w r t1) g) ∧
          (∃ g, Away (n + 9) (-1) g ∧ Shows (states (alg (shuttle c κ) out) w r t2) g) ∧
          ∃ g, Beside (n + 9) g ∧ Shows (states (alg (shuttle c κ) out) w r t3) g := by
  have hs : Side 1 0 := Or.inl ⟨rfl, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ, B = (N : ℤ) + 20 + |h.1| + |h.2| := ⟨_, rfl⟩
  have a1 := abs_le.1 (le_refl |h.1|)
  have a2 := abs_le.1 (le_refl |h.2|)
  have a3 := abs_nonneg h.1
  have a4 := abs_nonneg h.2
  have hA : ∀ v : Node, Box B v → ((sideArea 1 0 (2 * B)).Has v ↔ v.1 ≤ 0) := fun v hv =>
    (sideArea_has hs le_rfl hv).trans (half_iff v)
  have hrow : ∀ i, Row (start i) := start_beside.row
  refine ⟨⟨sideArea 1 0 (2 * B), h, start⟩, admitted_side hs start_ok (B := B) (by omega) le_rfl
    (fun i => Box.mono (n := 8) (by revert i; unfold Box; decide) (by omega)) (by unfold Half; decide)
    (by simp only [Box]; omega) ((half_iff h).2 hh) (fun i e => hr (e ▸ hrow i)), rfl, rfl,
    fun r ha ho n hn => ?_⟩
  obtain ⟨t1, t2, t3, -, h1, h2, ⟨g1, h3, e3⟩, ⟨g2, h4, e4⟩, ⟨g3, h5, e5⟩, h6⟩ :=
    rounds (c := c) (κ := κ) (H := (sideArea 1 0 (2 * B)).Has) (ev := r.ev) (X := fun _ => -1)
      (fun k => ⟨by omega, le_rfl⟩) (N := N) (fun v b1 b2 b3 b4 => hA v (by simp only [Box]; omega))
      (fun k hk v hv => (hA _ (by
        have hk' : (k : ℤ) ≤ N := by exact_mod_cast hk
        simp only [Box] at hv
        simp only [Box, Prod.fst_add, Prod.snd_add]; omega)).2 (by
        simp only [Box] at hv
        simp only [Prod.fst_add]; omega)) ha.2.2 n hn
  have key : ∀ t ≤ t3, ∀ g, (arun (shuttle c κ) (kk c κ) (sideArea 1 0 (2 * B)).Has r.ev (ast start) t).1 =
      con g → Shows (states (alg (shuttle c κ) out) ⟨sideArea 1 0 (2 * B), h, start⟩ r t) g := by
    intro t ht g hg i
    have hm := model_run (rule := shuttle c κ) (out := out) (K := kk c κ)
      (w := ⟨sideArea 1 0 (2 * B), h, start⟩) (r := r) ho t fun v hv i e => hr (by
        have := h6 v (by omega) i
        dsimp only at e
        rwa [e] at this)
    refine ⟨by rw [hm.1]; rfl, ?_⟩
    exact hm.2.1 i _ (congrArg some (congrFun hg i))
  exact ⟨t1, t2, t3, h1, h2, ⟨g1, h3, key _ (by omega) _ e3⟩, ⟨g2, h4, key _ (by omega) _ e4⟩,
    ⟨g3, h5, key _ le_rfl _ e5⟩⟩

open OneColourPair OneColourMotions OneColourProximity OneColourSide Fresh in
/-- **Each of the three outcomes occurs, for one and the same rule.** -/
theorem oneColourPair_three_outcomes (K : Fin 3 → ZMod 6) (hK : K 1 = K 0) :
    ∃ rule : View 1 → Option (Fin 1) × Silbot.Action, LoneStays rule ∧
    (∃ s, Start s ∧ (∀ i, Half 1 0 (s i)) ∧
      ∃ E, E ≠ 0 ∧ ht 1 0 E = 0 ∧ RDrift rule K (Half 1 0) (con s) E) ∧
    (∃ s, Start s ∧ (∀ i, Half 1 0 (s i)) ∧ ∃ D, ht 1 0 D < 0 ∧ ∃ r q, 0 < q ∧ ∀ n,
      (∀ i, ht 1 0 (rflow rule K (Half 1 0) (con s) (r + n) i).head ≤ -2) ∧
      rflow rule K (Half 1 0) (con s) (r + q + n) = shift D (rflow rule K (Half 1 0) (con s) (r + n))) ∧
    ∃ s, Start s ∧ (∀ i, Half 1 0 (s i)) ∧ ∀ R T : ℕ, ∃ r ≥ T,
      (∀ i, ht 1 0 (rflow rule K (Half 1 0) (con s) r i).head ≤ -T) ∧
      Box 1000 ((rflow rule K (Half 1 0) (con s) r 0).head - (rflow rule K (Half 1 0) (con s) r 1).head) ∧
      ¬ Box R ((rflow rule K (Half 1 0) (con s) r 2).head - (rflow rule K (Half 1 0) (con s) r 0).head) ∧
      ¬ Box R ((rflow rule K (Half 1 0) (con s) r 2).head - (rflow rule K (Half 1 0) (con s) r 1).head) := by
  rw [kk_of hK]
  generalize K 0 = c
  generalize K 2 - c = κ
  have ht1 : ∀ v : Node, ht 1 0 v = v.1 := fun v => by simp [ht]
  refine ⟨shuttle c κ, shuttle_loneStays c κ, ?_, ?_, start, start_ok, by unfold Half; decide, fun R T => ?_⟩
  · obtain ⟨h1, ⟨k, h2, h3⟩, h4⟩ := start_side κ
    refine ⟨_, start_of k h1 h2 h3, fun i => (half_iff _).2 (h4 i), ?_⟩
    obtain ⟨m, hm, r, q, hq, h⟩ := cycle_period (c := c) (H := Half 1 0) (fun v hv => (half_iff v).2 hv)
      (E := (0, -1)) le_rfl (by decide) (fun k x => half_shift (by simp [ht]) x) (play_side κ).1 (play_side κ).2
    refine ⟨_, fun e => ?_, by simp [ht], r, q, hq, h⟩
    have := congrArg Prod.snd e
    simp at this; omega
  · obtain ⟨h1, ⟨k, h2, h3⟩, h4⟩ := start_away κ
    refine ⟨_, start_of k h1 h2 h3, fun i => (half_iff _).2 (h4 i), ?_⟩
    have e1 : ∀ κ, (awayE κ).1 < 0 := by decide
    have e2 : awayE κ ≠ 0 := fun e => by have := e1 κ; rw [e] at this; exact absurd this (by decide)
    obtain ⟨m, hm, r, q, hq, h⟩ := cycle_period (c := c) (H := fun _ => True) (fun _ _ => trivial)
      (e1 κ).le e2 (fun _ _ => Iff.rfl) (play_away κ).1 (play_away κ).2
    obtain ⟨-, -, -, hd⟩ := cycle (c := c) (H := fun _ => True) (fun _ _ => trivial) (e1 κ).le e2
      (play_away κ).1 (play_away κ).2
    have hs : Side 1 0 := Or.inl ⟨rfl, rfl⟩
    have hf : ∀ n, rflow (shuttle c κ) (kk c κ) (Half 1 0) (con (at3 false (-10, 0) (away0 κ))) n =
        rflow (shuttle c κ) (kk c κ) (fun _ => True) (con (at3 false (-10, 0) (away0 κ))) n := fun n => by
      rw [← flow_eq]
      refine follow (fun l _ i => deep_half hs ?_) n le_rfl
      rw [ht1, flow_eq]; have := hd l i; omega
    refine ⟨((m : ℤ) * (awayE κ).1, (m : ℤ) * (awayE κ).2), ?_, r, q, hq, fun n => ⟨fun i => ?_, ?_⟩⟩
    rotate_left
    · rw [hf, ht1]; have := hd (r + n) i; omega
    · rw [hf, hf]; exact h n
    · rw [ht1]
      exact mul_neg_of_pos_of_neg (by exact_mod_cast hm) (e1 κ)
  · obtain ⟨n, hn⟩ : ∃ n, n = 2 * (R + T) + 20 := ⟨_, rfl⟩
    obtain ⟨t1, t, -, h0, h1, -, -, ⟨g, ⟨s, rfl⟩, e⟩, -⟩ := rounds (c := c) (κ := κ) (H := Half 1 0) (ev := rrE)
      (X := fun k => -((k / 2 : ℕ) : ℤ) - 1) (fun k => by omega) (N := n + 1) (half_strip _)
      (fun k _ v hv => half_window k v hv) rrE_fair n (by omega)
    rw [arun_half] at e
    refine ⟨t / 2, by omega, ?_⟩
    rw [e]
    simp only [ht1]
    cases s <;> refine ⟨all3 ?_ ?_ ?_, ?_, ?_, ?_⟩ <;>
      simp only [con, tri, Box, Prod.fst_sub, Prod.snd_sub, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, ite_true, Bool.false_eq_true, ite_false] <;> omega

end MobilityMatters.Survey.BlackHoleSearchAmoebots
