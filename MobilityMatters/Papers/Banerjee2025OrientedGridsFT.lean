module

public import Mathlib.Tactic

@[expose] public section

/-!
# Optimal fault-tolerant dispersion on oriented grids

Rik Banerjee, Manish Kumar, and Anisur Rahaman Molla,
*Optimal Fault-Tolerant Dispersion on Oriented Grids*, ICDCN 2025,
DOI: 10.1145/3700838.3700842 (arXiv:2410.17813v2).

This file formalises the elementary diameter lower bound stated in the introduction: when
all robots start at one corner of an `s × s` grid, a dispersed final configuration requires a
robot at the opposite corner, which takes at least `2(s - 1)` synchronous rounds. The crash
fault algorithm, its memory analysis, and the Byzantine extension are not formalised.

## Model and scope

The paper's model is an anonymous, undirected square grid with consistently oriented ports,
`n = s²` robots with unique `O(log n)`-bit IDs, local communication, and synchronous
Communicate–Compute–Move rounds. A crash fault removes a robot permanently and makes it
invisible. Dispersion means at most one robot at each node. The lower-bound argument below
uses only the grid's geometry and the synchronous one-edge-per-round movement limit, with no
faults; it is therefore a special case (`f = 0`) of the crash-tolerant setting. Grid ports,
robot IDs, and crashes are not otherwise represented.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| oriented grid and synchronous one-edge-per-round movement, §2 | `GridStep`, `Motion` | DEFINED (coordinate abstraction; ports omitted) |
| introduction: dispersion from one node requires `Ω(√n)` rounds | `potential_step_le`, `Motion.potential_le`, `dispersion_time_lower_bound` | PROVED for an `s × s` grid, all robots at a corner, and no crashes; exact lower bound `2(s - 1)` |
| crash-fault dispersion algorithm, Theorem 1, §4 | — | STATED ONLY |
| weak Byzantine algorithm, §5 | — | STATED ONLY |

No gap or error in the paper is claimed.
-/

namespace MobilityMatters.Papers.Banerjee2025OrientedGridsFT

variable {s : ℕ}

/-- A coordinate pair for a node of the `s × s` square grid. -/
abbrev GridPoint (s : ℕ) := Fin s × Fin s

/-- One synchronous grid round: stay or move along one horizontal or vertical edge. -/
def GridStep (p q : GridPoint s) : Prop :=
  p = q ∨
    (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
    (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

/-- The Manhattan potential, equal to the distance from the southwest corner. -/
def potential (p : GridPoint s) : ℕ := p.1.val + p.2.val

/-- A robot's potential increases by at most one in one grid round. -/
theorem potential_step_le {p q : GridPoint s} (h : GridStep p q) :
    potential q ≤ potential p + 1 := by
  rcases h with h | h | h
  · subst q
    omega
  · rcases h with ⟨hrow, hcol⟩
    rcases hcol with hcol | hcol
    · simp [potential, hrow]
      omega
    · simp [potential, hrow]
      omega
  · rcases h with ⟨hcol, hrow⟩
    rcases hrow with hrow | hrow
    · simp [potential, hcol]
      omega
    · simp [potential, hcol]
      omega

/-- A motion of the robots on the square grid. All robots begin at the southwest corner;
each synchronous round is a legal grid step. -/
structure Motion (Robots : Type*) (s : ℕ) where
  /-- The node occupied by robot `r` at round `t`. -/
  pos : Robots → ℕ → GridPoint s
  /-- Each round is one edge traversal or a stay. -/
  legal : ∀ r t, GridStep (pos r t) (pos r (t + 1))
  /-- Initially every robot is at the southwest corner. -/
  starts_at_corner : ∀ r, (pos r 0).1.val = 0 ∧ (pos r 0).2.val = 0

/-- By round `t`, a robot that starts at the southwest corner has potential at most `t`. -/
theorem Motion.potential_le {Robots : Type*} (M : Motion Robots s) (r : Robots) (t : ℕ) :
    potential (M.pos r t) ≤ t := by
  induction t with
  | zero =>
      obtain ⟨hx, hy⟩ := M.starts_at_corner r
      simp [potential, hx, hy]
  | succ t ih =>
      have hstep := potential_step_le (M.legal r t)
      change potential (M.pos r (t + 1)) ≤ t + 1
      omega

/-- **Diameter lower bound from the introduction.** If `s²` robots start at a corner and
their final position map is a dispersion (a bijection between robots and grid nodes), the
execution needs at least `2(s - 1)` rounds. -/
theorem dispersion_time_lower_bound (s : ℕ) (hs : 2 ≤ s)
    (M : Motion (Fin (s * s)) s) (T : ℕ)
    (hdisp : Function.Bijective (fun r => M.pos r T)) :
    2 * (s - 1) ≤ T := by
  let far : GridPoint s := (⟨s - 1, by omega⟩, ⟨s - 1, by omega⟩)
  obtain ⟨r, hr⟩ := hdisp.2 far
  have hpot := M.potential_le r T
  have hfar : potential (M.pos r T) = 2 * (s - 1) := by
    have hr' : M.pos r T = far := hr
    rw [hr']
    simp [potential, far]
    omega
  omega

end MobilityMatters.Papers.Banerjee2025OrientedGridsFT
