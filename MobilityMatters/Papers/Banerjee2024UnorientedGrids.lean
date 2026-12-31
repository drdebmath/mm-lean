module

public import Mathlib.Tactic

@[expose] public section

/-!
# Optimizing robot dispersion on grids: with and without fault tolerance

Rik Banerjee, Manish Kumar, and Anisur Rahaman Molla, *Optimizing Robot Dispersion on
Grids: with and without Fault Tolerance*, arXiv:2405.02002v1 (3 May 2024).

This file formalises the diameter lower-bound argument from §1.3: if all `q²` robots start
at a corner of a `q × q` grid, any execution that covers the opposite corner needs at least
`2(q - 1)` rounds. In particular, dispersion cannot finish earlier. The three algorithms
and their memory analyses are not formalised.

## Model

The paper's graph is an anonymous, unweighted, undirected square grid with arbitrary local
port labels. Robots have identifiers, communicate locally when co-located, and move one edge
per synchronous round. Dispersion with `k = n` non-faulty robots requires every node to have
at most one robot and therefore every node to be occupied. The lower-bound formalisation uses
coordinates `Fin q × Fin q`, one-edge-or-stay moves, and the worst-case initial configuration
with every robot at `(0,0)`. It abstracts away the port labels, identifiers, communication,
and memory because none can shorten a route across the grid.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| square grid and one-edge-per-round movement, §2, pp. 3–4 | `GridAdjacent`, `GridMove` | DEFINED (coordinate abstraction) |
| trivial `Ω(√n)` round lower bound, §1.3, p. 3 | `potential_step`, `potential_le_rounds`, `corner_needs_diameter` | PROVED (for `n = q²`, all robots starting at one corner) |
| Algorithms of Sections 4–6 and their correctness and memory bounds | — | STATED ONLY |

No gap or error in the paper is claimed.
-/

namespace MobilityMatters.Papers.Banerjee2024UnorientedGrids

/-- Two grid coordinates are equal or adjacent along one row or column. -/
def GridAdjacent {q : ℕ} (a b : Fin q) : Prop :=
  a = b ∨ a.val + 1 = b.val ∨ b.val + 1 = a.val

/-- A robot moves by at most one grid edge in a round. Staying put is permitted. -/
def GridMove {q : ℕ} (a b : Fin q × Fin q) : Prop :=
  (a.1 = b.1 ∧ GridAdjacent a.2 b.2) ∨
  (a.2 = b.2 ∧ GridAdjacent a.1 b.1)

/-- The coordinate sum, which increases by at most one in a legal move. -/
def Potential {q : ℕ} (p : Fin q × Fin q) : ℕ := p.1.val + p.2.val

/-- One grid move increases the coordinate sum by at most one. -/
theorem potential_step {q : ℕ} {a b : Fin q × Fin q} (h : GridMove a b) :
    Potential b ≤ Potential a + 1 := by
  rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · rcases hy with hEq | hUp | hDown
    · simp [Potential, hx, hEq]
    · simp [Potential, hx]
      omega
    · simp [Potential, hx]
      omega
  · rcases hx with hEq | hUp | hDown
    · simp [Potential, hy, hEq]
    · simp [Potential, hy]
      omega
    · simp [Potential, hy]
      omega

/-- A path from the origin has reached coordinate sum at most its number of rounds. -/
theorem potential_le_rounds {q : ℕ} (hq : 0 < q)
    (pos : ℕ → Fin q × Fin q)
    (hstart : pos 0 = (⟨0, hq⟩, ⟨0, hq⟩))
    (hstep : ∀ t, GridMove (pos t) (pos (t + 1))) :
    ∀ t, Potential (pos t) ≤ t := by
  intro t
  induction t with
  | zero => simp [Potential, hstart]
  | succ t ih =>
      have hs := potential_step (hstep t)
      have hs' : Potential (pos (t + 1)) ≤ Potential (pos t) + 1 := by
        simpa using hs
      have hbound := hs'.trans (Nat.add_le_add_right ih 1)
      simpa using hbound

/-- The lower-right corner of the square grid. -/
def oppositeCorner (q : ℕ) (hq : 0 < q) : Fin q × Fin q :=
  (⟨q - 1, by omega⟩, ⟨q - 1, by omega⟩)

/-- With `q²` robots, dispersion means no two robots occupy the same grid node. -/
def IsDispersed {q : ℕ} (positions : Fin (q * q) → Fin q × Fin q) : Prop :=
  ∀ i j, i ≠ j → positions i ≠ positions j

/-- An injective placement of `q²` robots into the `q × q` grid occupies every node. -/
theorem dispersed_covers_corner (q : ℕ) (hq : 0 < q)
    (positions : Fin (q * q) → Fin q × Fin q)
    (hdispersed : IsDispersed positions) :
    ∃ i, positions i = oppositeCorner q hq := by
  apply Classical.byContradiction
  intro hmissing
  have hnotSurj : ¬ Function.Surjective positions := by
    intro hsurj
    obtain ⟨i, hi⟩ := hsurj (oppositeCorner q hq)
    exact hmissing ⟨i, hi⟩
  have hinj : Function.Injective positions := by
    intro i j hij
    by_contra hne
    exact hdispersed i j hne hij
  have hcard := Fintype.card_lt_of_injective_not_surjective positions hinj hnotSurj
  have hsame : Fintype.card (Fin (q * q)) = Fintype.card (Fin q × Fin q) := by simp
  omega

/-- **The diameter lower bound from §1.3.** If a robot starts at one corner and reaches
the opposite corner in a `q × q` grid, it takes at least `2(q - 1)` rounds. -/
theorem corner_needs_diameter (q : ℕ) (hq : 0 < q)
    (pos : ℕ → Fin q × Fin q)
    (hstart : pos 0 = (⟨0, hq⟩, ⟨0, hq⟩))
    (hstep : ∀ t, GridMove (pos t) (pos (t + 1)))
    (T : ℕ) (hcorner : pos T = oppositeCorner q hq) :
    2 * (q - 1) ≤ T := by
  have hpot := potential_le_rounds hq pos hstart hstep T
  rw [hcorner] at hpot
  simp [Potential, oppositeCorner] at hpot
  omega

/-- If a dispersion execution starts with all robots at the upper-left corner, the opposite
corner must be occupied at termination; hence its round count is bounded by
`corner_needs_diameter`. This is the paper's worst-case lower-bound instance. -/
theorem dispersion_needs_diameter (q : ℕ) (hq : 0 < q)
    (positions : Fin (q * q) → ℕ → Fin q × Fin q)
    (hstart : ∀ i, positions i 0 = (⟨0, hq⟩, ⟨0, hq⟩))
    (hstep : ∀ i t, GridMove (positions i t) (positions i (t + 1)))
    (T : ℕ) (hdispersed : IsDispersed (fun i => positions i T)) :
    2 * (q - 1) ≤ T := by
  obtain ⟨i, hi⟩ := dispersed_covers_corner q hq (fun j => positions j T) hdispersed
  exact corner_needs_diameter q hq (positions i) (hstart i) (hstep i) T hi

end MobilityMatters.Papers.Banerjee2024UnorientedGrids
