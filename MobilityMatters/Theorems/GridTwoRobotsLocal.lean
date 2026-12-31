module

public import MobilityMatters.Theorems.GridTwoRobotsCentre

@[expose] public section

set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

/-!
# Lemma 1 (local symmetry) for two robots

**Linkage to the survey (artifact audit, hub task 329).**  Class (d): a side development, not
used by any row proof.  No module imports it (only the root does), and the proof of Theorem 1
(`GridTwoRobotsTheorem`, row `open_grid_fsync_stop_exploration_luminous_0`) goes through
`GridTwoRobotsCentre`, `Sym`, `Iso` and the strip files instead.  Its results (`patNb_eq`,
`orbit_corner_free`, `realises_of_preserves`) are correct statements of Lemma 1 in the generated
grid model; the "Status (5 Nov 2026)" below describes this file only.

This file formalises Lemma 1 of `proof/grid-two-robots.md` §4.1 in the general grid model
of Nagahama, Ooshita and Inoue (`Assemble/LuminousGrid.lean`), for algorithms with two robots:
which frames realise the canonical view of a robot, so which moves are deterministic
and which the scheduler (adversary) chooses.

**Status (5 Nov 2026).** Stages 1, 2 and 3 are proved: the pattern lemma, the orbit
tables of every neighbourhood type (by `decide +kernel`), and the pattern of a neighbourhood on
the grid (`patNb_eq`).  Stage 3(b) gives the realising frames (`realises_of_preserves`).

## Stage 1: pattern lemma

With two robots, a neighbourhood of a robot has at most one occupied neighbour.
The neighbourhood is encoded as a pattern `Dir → Pat`, where `Pat = wall | empty | other`.
If `g0` realises the canonical view, then a frame `g ∈ syms` realises it iff it preserves
the pattern. The direction `⇐` is like `hreal` in `trap_step` of
`Theorems/GridTwoRobotsGlobal.lean`; for it the wall cell, the empty cell and the occupied
cell must be pairwise distinct `GCell`s, which holds since an occupied node has a positive
count.
-/

namespace MobilityMatters.Theorems.GridTwoRobotsLocal

open MobilityMatters.Theorems.GridTwoRobotsCentre (content_one content_none one)

open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir syms nbrPos Move opp)
open MobilityMatters.Assemble.LuminousGrid
open MobilityMatters.Theorems.GridTwoRobotsGlobal (OffB Adj newPos emptyG dist dist_nbr
  dist_self contentG_free offB_nbr)

/-- The three values of a neighbourhood pattern: a **wall** (the neighbour does not exist),
an **empty** node, or **other** (an occupied node). -/
inductive Pat where
  | wall
  | empty
  | other
  deriving DecidableEq

/-- The count list of an empty node with `k` colours: `k` zeroes. -/
def emptyCounts (k : ℕ) : List ℕ := List.ofFn (fun _ : Fin k => 0)

/-- The pattern value of a node content as a robot sees it at `φ = 1`:
a wall, an empty node, or an occupied node. -/
def patOf (k : ℕ) (c : GCell) : Pat :=
  match c with
  | .wall => .wall
  | .node counts => if counts = emptyCounts k then .empty else .other

/-- The pattern of a neighbourhood: the pattern value in each direction. -/
def patNb (k : ℕ) (N : Dir → GCell) : Dir → Pat := fun d => patOf k (N d)

lemma patOf_wall (k : ℕ) : patOf k GCell.wall = .wall := rfl

lemma patOf_emptyG (k : ℕ) : patOf k (emptyG k) = .empty := by
  unfold patOf emptyG emptyCounts
  simp

lemma emptyCounts_eq (k : ℕ) : emptyCounts k = List.replicate k 0 := by
  unfold emptyCounts
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ, ih]
    rfl

/-- The three pattern values are pairwise distinct on the contents:
a wall is not an empty node, and an occupied node is neither. -/
lemma wall_ne_emptyG (k : ℕ) : (GCell.wall : GCell) ≠ emptyG k := by
  unfold emptyG
  intro h
  cases h

lemma emptyG_ne_wall (k : ℕ) : emptyG k ≠ (GCell.wall : GCell) := by
  unfold emptyG
  intro h
  cases h

lemma patOf_eq_wall (k : ℕ) {c : GCell} (h : patOf k c = .wall) : c = .wall := by
  cases c with
  | wall => rfl
  | node counts =>
    unfold patOf at h
    by_cases hcount : counts = emptyCounts k
    · simp [hcount] at h
    · simp [hcount] at h

lemma patOf_eq_empty (k : ℕ) {c : GCell} (h : patOf k c = .empty) : c = emptyG k := by
  cases c with
  | wall =>
    unfold patOf at h
    cases h
  | node counts =>
    unfold patOf at h
    by_cases hcount : counts = emptyCounts k
    · unfold emptyG
      have heq : counts = List.ofFn (fun _ : Fin k => 0) := by
        rw [hcount]
        rfl
      rw [heq]
    · simp [hcount] at h

lemma not_wall_of_patOf_other (k : ℕ) {c : GCell} (h : patOf k c = .other) : c ≠ .wall := by
  intro heq
  rw [heq] at h
  unfold patOf at h
  cases h

lemma not_emptyG_of_patOf_other (k : ℕ) {c : GCell} (h : patOf k c = .other) : c ≠ emptyG k := by
  intro heq
  rw [heq] at h
  have h2 := patOf_emptyG k
  rw [h2] at h
  cases h

/-- From pattern equality to content equality, when the two contents have the same
pattern: if both are walls they are equal, if both are empty they are `emptyG`,
and if both are occupied the two directions coincide (there is at most one
occupied neighbour), so the contents coincide. -/
lemma eq_of_patOf_eq (k : ℕ) {N : Dir → GCell}
    (huniq : ∀ d1 d2 : Dir, patOf k (N d1) = .other → patOf k (N d2) = .other → d1 = d2)
    {d1 d2 : Dir} (h : patOf k (N d1) = patOf k (N d2)) : N d1 = N d2 := by
  by_cases hw : patOf k (N d1) = .wall
  · have hw2 : patOf k (N d2) = .wall := by rw [← h]; exact hw
    rw [patOf_eq_wall k hw, patOf_eq_wall k hw2]
  · by_cases he : patOf k (N d1) = .empty
    · have he2 : patOf k (N d2) = .empty := by rw [← h]; exact he
      rw [patOf_eq_empty k he, patOf_eq_empty k he2]
    · have ho : patOf k (N d1) = .other := by
        cases hp : patOf k (N d1) with
        | wall => exact absurd hp hw
        | empty => exact absurd hp he
        | other => rfl
      have ho2 : patOf k (N d2) = .other := by rw [← h]; exact ho
      have hd : d1 = d2 := huniq d1 d2 ho ho2
      rw [hd]

/-- **Pattern lemma (stage 1).** If `g0` realises the canonical view of a neighbourhood
with at most one occupied neighbour, then a frame `g ∈ syms` realises it iff it preserves
the neighbourhood pattern. -/
theorem realises_iff_pat (k : ℕ) (N : Dir → GCell)
    (huniq : ∀ d1 d2 : Dir, patOf k (N d1) = .other → patOf k (N d2) = .other → d1 = d2)
    (g0 g : Dir → Dir) (hg0 : ∀ j, N (g0 j) = canonG N j) :
    (∀ j, N (g j) = canonG N j) ↔ (∀ j, patOf k (N (g j)) = patOf k (N (g0 j))) := by
  constructor
  · intro h j
    have heq : N (g j) = N (g0 j) := by rw [h j, hg0 j]
    rw [heq]
  · intro hpat j
    have heq : N (g j) = N (g0 j) := eq_of_patOf_eq k huniq (hpat j)
    rw [heq, hg0 j]

/-! ## Stage 2: the orbit table

The neighbourhood of a robot with two robots on the grid is a **pattern**
`Dir → Pat`: a wall mask plus at most one `other`.  Here the pattern is encoded
explicitly.

* `w : Dir → Bool` — the wall mask, `true` where the neighbour is a wall;
* `other : Option Dir` — the direction of the unique occupied neighbour, if any.

We quantify over every pattern that can occur: the walls are none, one side, or
two adjacent sides of a corner, and `other`, if present, is not in a wall
direction.  Each pattern is `patFrom w other` (below); the `decide +kernel` checks
quantify over the finitely many wall masks `w : Dir → Bool` and directions of
`other` of each case, which is what makes them finite.  For a pattern `pat`, a frame `g0 ∈ syms` and a rule
direction `d`, the **orbit** of `d` is `{ g d | g ∈ syms, ∀ j, pat (g j) = pat (g0 j) }`.

The results are stated individually, one per geometric case:

* `orbit_free`: off the boundary with no `other`, the orbit is all four
  directions;
* `orbit_other_forced`: off the boundary with `other` in direction `u`, if
  `g0 d = u` or `g0 d` is opposite to `u`, every pattern-preserving `g` has
  `g d = g0 d`;
* `orbit_other_perp`: off the boundary with `other` in direction `u`, otherwise
  the orbit is exactly the two directions perpendicular to `u`;
* `orbit_wall_adj`: on a side with outward normal `w`, with `other` adjacent
  along the wall, every orbit is a singleton;
* `orbit_wall_free`: on a side with outward normal `w`, with `other` on the inward
  neighbour (direction opposite to `w`): `±w` are fixed, and the two along-wall
  directions form an orbit;
* `orbit_wall_free_none`: on a side with outward normal `w` and no `other`: the same
  conclusion (`±w` are fixed, the two along-wall directions form an orbit);
* `orbit_corner_adj`: on a corner, with `other` adjacent, every orbit is a
  singleton;
* `orbit_corner_free`: on a corner, otherwise: the two inward directions form
  an orbit, and so do the two wall directions.

Every statement is an `∃`-statement (for each orbit element there is a
pattern-preserving `g` with that value at `d`) together with the universal
direction (`∀ g`, pattern-preserving implies the value is in the orbit).  The
checks are `decide +kernel`, copying the style of `trap_check`, `trap_step` and
`edge_trap` in `GridTwoRobotsGlobal`.

To keep the `decide` checks small, the patterns are given by explicit tables of
functions.  `patFrom w other : Dir → Pat` is the pattern determined by a wall mask
`w` and the direction `other` of the occupied neighbour.
-/

/-- The pattern determined by a wall mask `w` and an optional `other` direction.
The `other` direction is encoded as `some u` for a direction `u : Dir`; in the
`decide +kernel` checks we quantify only over the masks `w` and the direction `u`
separately (there is no `Fintype (Option Dir)` instance, so `∀ other : Option Dir`
does not yield a decidable `∀`).  We also give the two concrete pattern functions. -/
def patFrom (w : Dir → Bool) (other : Option Dir) : Dir → Pat :=
  fun d => if w d then .wall else if other = some d then .other else .empty

/-- The pattern with no occupied neighbour: walls where `w` is true, empty elsewhere. -/
def patFree (w : Dir → Bool) : Dir → Pat :=
  fun d => if w d then .wall else .empty

/-- The pattern with an occupied neighbour in direction `u` and walls where `w` is true. -/
def patOther (w : Dir → Bool) (u : Dir) : Dir → Pat :=
  fun d => if w d then .wall else if d = u then .other else .empty

lemma patFrom_free (w : Dir → Bool) (d : Dir) :
    patFrom w none d = patFree w d := by
  unfold patFrom patFree
  by_cases h : w d = true
  · simp [h]
  · simp [h]

lemma patFrom_other (w : Dir → Bool) (u d : Dir) :
    patFrom w (some u) d = patOther w u d := by
  unfold patFrom patOther
  by_cases h : w d = true
  · simp [h]
  · by_cases h2 : d = u
    · subst h2
      simp [h]
    · simp [h, h2, Ne.symm h2]

/-- `preserves pat g0 g`: the frame `g` preserves the pattern `pat` around `g0`, i.e.
`∀ j, pat (g j) = pat (g0 j)`, as a boolean (so `decide +kernel` can check it). -/
def preserves (pat : Dir → Pat) (g0 g : Dir → Dir) : Bool :=
  (List.finRange 4).all fun j => decide (pat (g j) = pat (g0 j))

lemma preserves_eq_true_iff (pat : Dir → Pat) (g0 g : Dir → Dir) :
    preserves pat g0 g = true ↔ ∀ j, pat (g j) = pat (g0 j) := by
  unfold preserves
  rw [List.all_eq_true]
  constructor
  · intro h j
    exact of_decide_eq_true (h j (by simp))
  · intro h j _
    exact decide_eq_true (h j)

lemma preserves_self (pat : Dir → Pat) (g0 : Dir → Dir) : preserves pat g0 g0 = true := by
  unfold preserves
  rw [List.all_eq_true]
  intro j _
  exact decide_eq_true rfl

/-- **Off the boundary, no `other`: the orbit is all four directions.**  The wall mask is
all false (no walls) and there is no occupied neighbour: for every `g0 ∈ syms` and every
rule direction `d`, every target direction `e` is achieved by some pattern-preserving
`g ∈ syms`. -/
theorem orbit_free : ∀ w : Dir → Bool, (∀ δ, w δ = false) →
    ∀ g0 ∈ syms, ∀ d e : Dir,
      ∃ g ∈ syms, preserves (patFree w) g0 g = true ∧ g d = e := by
  decide +kernel

/-- **Off the boundary, with `other` in direction `u`: the forced directions are forced.**
If `g0 d = u` or `g0 d` is opposite to `u`, every pattern-preserving `g` has `g d = g0 d`. -/
theorem orbit_other_forced : ∀ w : Dir → Bool, (∀ δ, w δ = false) → ∀ u : Dir,
    ∀ g0 ∈ syms, ∀ d : Dir, g0 d = u ∨ g0 d = opp u →
      ∀ g ∈ syms, preserves (patOther w u) g0 g = true → g d = g0 d := by
  decide +kernel

/-- **Off the boundary, with `other` in direction `u`: the perpendicular orbit.**  If
`g0 d` is neither `u` nor opposite to `u`, the orbit of `d` is exactly two directions:
some direction `e` perpendicular to `u` and its opposite, each achieved by a
pattern-preserving `g`, and no pattern-preserving `g` gives any other value. -/
theorem orbit_other_perp : ∀ w : Dir → Bool, (∀ δ, w δ = false) → ∀ u : Dir,
    ∀ g0 ∈ syms, ∀ d : Dir, g0 d ≠ u → g0 d ≠ opp u →
      ∃ e : Dir, e ≠ u ∧ e ≠ opp u ∧
        (∃ g1 ∈ syms, preserves (patOther w u) g0 g1 = true ∧ g1 d = e) ∧
        (∃ g2 ∈ syms, preserves (patOther w u) g0 g2 = true ∧ g2 d = opp e) ∧
        (∀ g ∈ syms, preserves (patOther w u) g0 g = true → g d = e ∨ g d = opp e) := by
  decide +kernel

/-- **On a side, with `other` adjacent along the wall: singleton orbits.**  The walls are
exactly the outward normal `w0`, and the occupied neighbour `u` is one of the two
along-wall directions: every orbit is a singleton (`g d = g0 d`). -/
theorem orbit_wall_adj : ∀ w : Dir → Bool, ∀ w0 : Dir,
    (∀ δ, w δ = decide (δ = w0)) →
    ∀ u : Dir, u ≠ w0 → u ≠ opp w0 → ∀ g0 ∈ syms, ∀ d : Dir,
      ∀ g ∈ syms, preserves (patOther w u) g0 g = true → g d = g0 d := by
  decide +kernel

/-- **On a side, otherwise: `±w0` fixed, the two along-wall directions form an orbit.**
The walls are exactly the outward normal `w0`, and the occupied neighbour is the inward
one (in direction `opp w0`):
if `g0 d = w0` or `g0 d = opp w0` then `g d = g0 d`; otherwise
`g d ∈ {g0 d, opp (g0 d)}` and both values are achieved. -/
theorem orbit_wall_free : ∀ w : Dir → Bool, ∀ w0 : Dir,
    (∀ δ, w δ = decide (δ = w0)) →
    ∀ g0 ∈ syms, ∀ d : Dir,
      (g0 d = w0 ∨ g0 d = opp w0 →
        ∀ g ∈ syms, preserves (patOther w (opp w0)) g0 g = true → g d = g0 d) ∧
      (g0 d ≠ w0 → g0 d ≠ opp w0 →
        (∃ g1 ∈ syms, preserves (patOther w (opp w0)) g0 g1 = true ∧ g1 d = g0 d) ∧
        (∃ g2 ∈ syms, preserves (patOther w (opp w0)) g0 g2 = true ∧ g2 d = opp (g0 d)) ∧
        (∀ g ∈ syms, preserves (patOther w (opp w0)) g0 g = true →
          g d = g0 d ∨ g d = opp (g0 d))) := by
  decide +kernel

/-- **On a side, with no `other`: `±w0` fixed, the two along-wall directions form an orbit.**
The walls are exactly the outward normal `w0` and there is no occupied neighbour:
if `g0 d = w0` or `g0 d = opp w0` then `g d = g0 d`; otherwise
`g d ∈ {g0 d, opp (g0 d)}` and both values are achieved. -/
theorem orbit_wall_free_none : ∀ w : Dir → Bool, ∀ w0 : Dir,
    (∀ δ, w δ = decide (δ = w0)) →
    ∀ g0 ∈ syms, ∀ d : Dir,
      (g0 d = w0 ∨ g0 d = opp w0 →
        ∀ g ∈ syms, preserves (patFree w) g0 g = true → g d = g0 d) ∧
      (g0 d ≠ w0 → g0 d ≠ opp w0 →
        (∃ g1 ∈ syms, preserves (patFree w) g0 g1 = true ∧ g1 d = g0 d) ∧
        (∃ g2 ∈ syms, preserves (patFree w) g0 g2 = true ∧ g2 d = opp (g0 d)) ∧
        (∀ g ∈ syms, preserves (patFree w) g0 g = true →
          g d = g0 d ∨ g d = opp (g0 d))) := by
  decide +kernel

/-- **On a corner, with `other` adjacent: singleton orbits.**  The walls are exactly two
adjacent directions `a`, `b`, and the occupied neighbour `u` is one of the two inward
directions: every orbit is a singleton (`g d = g0 d`). -/
theorem orbit_corner_adj : ∀ w : Dir → Bool, ∀ a b : Dir,
    (∀ δ, w δ = (decide (δ = a) || decide (δ = b))) →
      (a ≠ b ∧ b ≠ opp a) →
      ∀ u : Dir, u ≠ a → u ≠ b → ∀ g0 ∈ syms, ∀ d : Dir,
        ∀ g ∈ syms, preserves (patOther w u) g0 g = true → g d = g0 d := by
  decide +kernel

/-- **On a corner, otherwise: the two inward directions form an orbit, and so do the two
wall directions.**  The walls are exactly two adjacent directions `a`, `b`, and there is
no occupied neighbour: if `g0 d` is one of the inward directions `opp a`, `opp b`, the
orbit of `d` is exactly `{opp a, opp b}`, both values achieved; if `g0 d` is one of the
wall directions `a`, `b`, the orbit of `d` is exactly `{a, b}`, both values achieved. -/
theorem orbit_corner_free : ∀ w : Dir → Bool, ∀ a b : Dir,
    (∀ δ, w δ = (decide (δ = a) || decide (δ = b))) →
      (a ≠ b ∧ b ≠ opp a) →
      ∀ g0 ∈ syms, ∀ d : Dir,
        ((g0 d = opp a ∨ g0 d = opp b) →
          (∃ g1 ∈ syms, preserves (patFree w) g0 g1 = true ∧ g1 d = opp a) ∧
          (∃ g2 ∈ syms, preserves (patFree w) g0 g2 = true ∧ g2 d = opp b) ∧
          (∀ g ∈ syms, preserves (patFree w) g0 g = true →
            g d = opp a ∨ g d = opp b)) ∧
        ((g0 d = a ∨ g0 d = b) →
          (∃ g1 ∈ syms, preserves (patFree w) g0 g1 = true ∧ g1 d = a) ∧
          (∃ g2 ∈ syms, preserves (patFree w) g0 g2 = true ∧ g2 d = b) ∧
          (∀ g ∈ syms, preserves (patFree w) g0 g = true →
            g d = a ∨ g d = b)) := by
  decide +kernel

/-! ## Stage 3: the pattern of a neighbourhood on the grid

Robot `i` at node `p`, robot `j` the only other robot.  The wall mask is
`w δ = (nbrPos m n p δ).isNone`, and the occupied neighbour, if any, is the
direction `u` with `nbrPos m n p u = some (c j).pos`.

(a) `patOf k (nbhdG m n c p)` is the pattern `patFrom w o` with that `w` and that
`o` (as an `Option Dir`: `some u` when `j` is on a neighbour, `none` otherwise).

(b) Combining (a) with `realises_iff_pat` and the stage-2 orbit theorems: for
every `g0` realising the view and every target in the orbit of `g0 d` given by
stage 2, there is a realising frame `g` with `g d =` that target.
-/

section Stage3
variable {k : ℕ} {c : GConfig k 2} {i j : Fin 2} {p q : ℕ × ℕ} {m n : ℕ}
  (hij : i ≠ j)

/-- Two directions with the same neighbour are equal (no hypothesis on `p`). -/
lemma nbrPos_inj' {m n : ℕ} {p q : ℕ × ℕ} {u v : Dir}
    (hu : nbrPos m n p u = some q) (hv : nbrPos m n p v = some q) : u = v := by
  obtain ⟨a, b⟩ := p
  fin_cases u <;> fin_cases v <;> simp [nbrPos] at hu hv ⊢ <;>
    (try split_ifs at hu hv) <;> simp_all [Prod.ext_iff] <;> omega

/-- The occupied neighbour of `p` among the two robots, if any: the direction `u` with
`nbrPos m n p u = some (c j).pos`, when it exists. -/
noncomputable def otherDir (m n : ℕ) (c : GConfig k 2) (p : ℕ × ℕ) (j : Fin 2) :
    Option Dir :=
  if h : ∃ u, nbrPos m n p u = some (c j).pos then some (Classical.choose h) else none

/-- When the other robot is on a neighbour of `p`, `otherDir` is that direction. -/
lemma otherDir_some (hu : nbrPos m n p u = some (c j).pos) :
    otherDir m n c p j = some u := by
  unfold otherDir
  rw [dite_eq_left_of_eq_true (eq_true ⟨u, hu⟩)]
  congr 1
  have h1 := Classical.choose_spec (⟨u, hu⟩ : ∃ u, nbrPos m n p u = some (c j).pos)
  have h2 : ∀ v, nbrPos m n p v = some (c j).pos → v = u :=
    fun v hv => nbrPos_inj' hv hu
  exact h2 (Classical.choose _) h1

/-- When the other robot is not on any neighbour of `p` (whether on `p` or elsewhere),
`otherDir` is `none`. -/
lemma otherDir_none (h : ∀ u q, nbrPos m n p u = some q → (c j).pos ≠ q) :
    otherDir m n c p j = none := by
  unfold otherDir
  split
  · rename_i hex
    obtain ⟨u, hu⟩ := hex
    exact absurd rfl (h u (c j).pos hu)
  · rfl

/-- A neighbour of `p` is not `p` itself. -/
lemma nbrPos_ne_self (h : nbrPos m n p δ = some q) : q ≠ p := by
  intro heq
  subst heq
  obtain ⟨a, b⟩ := q
  fin_cases δ <;> simp [nbrPos] at h <;> (try split_ifs at h) <;> simp_all [Prod.ext_iff] <;> omega

/-- When `otherDir` is `some d`, the other robot is on the neighbour in direction `d`. -/
lemma nbrPos_of_otherDir_some (h : otherDir m n c p j = some d) :
    nbrPos m n p d = some (c j).pos := by
  unfold otherDir at h
  split at h
  · rename_i hex
    have h1 := Classical.choose_spec hex
    have h2 : Classical.choose hex = d := Option.some.inj h
    rw [h2] at h1
    exact h1
  · exact absurd h (by simp)

include hij in
/-- With two robots, `i` at `p` and `j` the other one, the pattern of the neighbourhood of `p`
is `patFrom` of the wall mask of `p` and of `otherDir m n c p j`: in each direction `δ`, a
wall where `p` has no neighbour, `other` where the neighbour holds robot `j`, and empty
elsewhere. -/
lemma patNb_nbhdG (hall : ∀ x, x = i ∨ x = j) (hp : (c i).pos = p) (δ : Dir) :
    patOf k (nbhdG m n c p δ) =
      patFrom (fun e => (nbrPos m n p e).isNone) (otherDir m n c p j) δ := by
  unfold patFrom
  cases hδ : nbrPos m n p δ with
  | none =>
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [hδ]))]
    simp only [nbhdG, hδ]
    exact patOf_wall k
  | some q0 =>
    have hq0 : (nbrPos m n p δ).isNone = false := by simp [hδ]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hq0]))]
    have hNb : nbhdG m n c p δ = contentG c q0 := by rw [nbhdG, hδ]
    rw [hNb]
    by_cases hj : (c j).pos = q0
    · have hjd : otherDir m n c p j = some δ := otherDir_some (hδ.trans (by rw [hj]))
      rw [ite_eq_left_of_eq_true _ _ (eq_true hjd)]
      have hiq : (c i).pos ≠ q0 := by
        intro h'
        rw [← h'] at hδ
        exact nbrPos_ne_self hδ hp
      rw [show contentG c q0 = MobilityMatters.Theorems.GridTwoRobotsCentre.one k (c j).col from
        content_one c j i (Ne.symm hij) (fun x => (hall x).symm) q0 hj hiq]
      simp only [patOf, MobilityMatters.Theorems.GridTwoRobotsCentre.one]
      rw [ite_eq_right_of_eq_false]
      apply eq_false
      intro heq
      have h1 := congrArg (fun l : List ℕ => l[(c j).col.val]?) heq
      simp [emptyCounts] at h1
    · have hiq : (c i).pos ≠ q0 := by
        intro h'
        rw [← h'] at hδ
        exact nbrPos_ne_self hδ hp
      have hno : otherDir m n c p j ≠ some δ := by
        intro hno
        have := nbrPos_of_otherDir_some hno
        exact hj (Option.some.inj (this.symm.trans hδ))
      rw [ite_eq_right_of_eq_false _ _ (eq_false hno)]
      rw [content_none c i j hij hall q0 hiq hj]
      exact patOf_emptyG k

include hij in
/-- The pattern of a neighbourhood: (a). -/
lemma patNb_eq (hall : ∀ x, x = i ∨ x = j) (hp : (c i).pos = p) :
    patNb k (nbhdG m n c p) = patFrom (fun e => (nbrPos m n p e).isNone) (otherDir m n c p j) :=
  funext (patNb_nbhdG hij hall hp)


include hij in
/-- At most one direction of a neighbourhood is occupied (stage 3(b)). -/
lemma uniq_other (hall : ∀ x, x = i ∨ x = j) (hp : (c i).pos = p) (d1 d2 : Dir)
    (h1 : patOf k (nbhdG m n c p d1) = .other) (h2 : patOf k (nbhdG m n c p d2) = .other) :
    d1 = d2 := by
  rw [patNb_nbhdG hij hall hp] at h1 h2
  unfold patFrom at h1 h2
  split_ifs at h1 h2 with ha hb hc hd
  rw [hb] at hd; exact Option.some.inj hd

include hij in
/-- **Stage 3(b): pattern-preserving frames realise the view.**  If `g0` realises the
canonical view of robot `i` at `p`, then every frame `g` that preserves the pattern
`patFrom w (otherDir m n c p j)` around `g0` realises it too.  With `patFrom_free` and
`patFrom_other`, the orbit tables of stage 2 give, for each neighbourhood type, the
frames available to the scheduler. -/
theorem realises_of_preserves (hall : ∀ x, x = i ∨ x = j) (hp : (c i).pos = p)
    (g0 g : Dir → Dir) (hg0 : ∀ d, nbhdG m n c p (g0 d) = canonG (nbhdG m n c p) d)
    (hpres : preserves (patFrom (fun e => (nbrPos m n p e).isNone) (otherDir m n c p j))
      g0 g = true) :
    ∀ d, nbhdG m n c p (g d) = canonG (nbhdG m n c p) d := by
  refine (realises_iff_pat k _ (uniq_other hij hall hp) g0 g hg0).2 ?_
  intro d
  rw [preserves_eq_true_iff] at hpres
  rw [patNb_nbhdG hij hall hp, patNb_nbhdG hij hall hp]
  exact hpres d

end Stage3

end MobilityMatters.Theorems.GridTwoRobotsLocal


#print axioms MobilityMatters.Theorems.GridTwoRobotsLocal.patNb_eq
#print axioms MobilityMatters.Theorems.GridTwoRobotsLocal.orbit_corner_free
#print axioms MobilityMatters.Theorems.GridTwoRobotsLocal.realises_of_preserves
