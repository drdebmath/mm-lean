module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo.Base

@[expose] public section

/-!
# Bramas2026AsyncGrid §4.3 (A3), the snake train on grids with rows of length at least four

Subtask of hub task 1836 (exploration-luminous / grid_async_perpetual_phi3). Three robots with
ONE colour (oblivious), visibility `φ = 3`, every one of the eight frames of the square chosen
per robot and per round (no chirality), every fair SSYNC schedule: on every `a × b` grid with
`4 ≤ a` and `3 ≤ b`, from a designated start, every node is occupied infinitely often.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi3

open MobilityMatters.Common MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo

/-!
## Status

| source | Lean | status |
|---|---|---|
| Bramas2026AsyncGrid Thm 6 (A3: 3 robots, 1 colour, `φ = 3`, no chirality), grids with `4 ≤ a` (row length) and `3 ≤ b`, per-grid certificate | `a3Train` | PROVED (witness: our own sequential rule, see below) |
| the rule: 16 local patterns, matched under all eight symmetries of the square | `A3T.table`, `A3T.snake` | definition |
| what a robot reads through any frame, rotation or reflection | `A3T.cell_view`, `A3T.match_transfer`, `A3T.bwd_symm` | PROVED |
| exactly one enabled robot; it moves as the tour says, the others stay | `A3T.snake_robot`, `A3T.spec_complete`, `A3T.spec_sound`, `A3T.spec_ok1/2` | PROVED |
| one round under any set of activated robots and any frames | `A3T.round` | PROVED |
| every fair run follows the tour | `A3T.run` | PROVED |
| the tour revisits every node | `A3T.coverage` | PROVED |
| the paper's own rule set of A3 (Figs. 20–24) | — | NOT FORMALISED (figures not machine-readable; see below) |

**The witness is not the paper's A3** but has its resources (3 oblivious robots, one colour,
visibility 3, no chirality) and its shape (§4.3, Figs. 20–24): a leader `L` alone on its row and
two followers `P` (near) and `Q` (far) on the adjacent row, `P` diagonal to the leader.  Train
coordinates as in `A2FreeWide.lean` (`A3T.tA`): `C`: `L (0,0)`, `P (-1,1)`, `Q (-2,1)`.  If the
node `(1,0)` exists the train steps forward (`S1`, `S2`: `L`, `P`, `Q` one step each).  At the
wall: if `(0,2)` is missing, a reversal (`R1`, `R2`, the sweep direction across the rows flips);
else if `(0,-1)` is missing (the leader on a boundary row), the seven-move turn `Y1`–`Y6`; else
the three-move turn of Fig. 22 (`M1`, `M2`).  After a turn the train sweeps the next row in the
opposite direction, with the old far follower (or, after `Y`, the old leader) as the new leader.
Every moving robot either sees the others in a pattern without symmetry, or a wall cell in view
breaks the symmetry; `A3T.spec_complete` checks this for all eight symmetries.  The rule (as a
function of the whole view up to symmetry) was checked by a simulator on all grids
`4 ≤ a, 3 ≤ b ≤ 15` (debasish, task 1836) and the compact table on all states of the invariant,
`4 ≤ a ≤ 11`, `3 ≤ b ≤ 10`, before the formal proof.  Start: `L (2,0)`, `P (1,1)`, `Q (0,1)`.

**Proof.**  As in `A2FreeWide.lean` (#1112), with the robot labels a permutation of the roles
(`A3T.role`); views are cut at distance 3 (`A3T.ball`, 24 offsets).  No FSYNC simulation is used.
Model notes (engine findings of task 240, cited): `async` is fair SSYNC (GR-async); towers never
occur in the tour; the rule does not depend on the grid.
-/

/-- A rule of the table, in the canonical frame. -/
structure A3T.Entry where
  self : Fin 1
  rob : List ((ℤ × ℤ) × Fin 1)
  walls : List ((ℤ × ℤ) × Bool)
  out : Fin 1
  dir : Option (ℤ × ℤ)

/-- The 24 nonzero offsets within distance three. -/
def A3T.ball : List (ℤ × ℤ) :=
  [(1,0),(-1,0),(0,1),(0,-1),(2,0),(-2,0),(0,2),(0,-2),(1,1),(1,-1),(-1,1),(-1,-1),
   (3,0),(-3,0),(0,3),(0,-3),(2,1),(2,-1),(-2,1),(-2,-1),(1,2),(1,-2),(-1,2),(-1,-2)]

/-- The eight symmetries of the square: `0`–`3` rotations, `4`–`7` reflections. -/
def A3T.symm (k : ℕ) (v : ℤ × ℤ) : ℤ × ℤ :=
  match k with
  | 0 => v
  | 1 => (-v.2, v.1)
  | 2 => (-v.1, -v.2)
  | 3 => (v.2, -v.1)
  | 4 => (v.1, -v.2)
  | 5 => (v.2, v.1)
  | 6 => (-v.1, v.2)
  | _ => (-v.2, -v.1)

/-- The table (one colour). -/
def A3T.table : List A3T.Entry :=
  [ ⟨0, [((-1,1),0),((-2,1),0)], [((1,0),true)], 0, some (1,0)⟩,
    ⟨0, [((-1,1),0),((-2,1),0)], [((1,0),false),((0,2),false)], 0, some (0,1)⟩,
    ⟨0, [((1,-1),0),((-1,0),0)], [((0,-2),false),((2,0),false)], 0, some (1,0)⟩,
    ⟨0, [((1,-1),0),((-1,0),0)], [((2,0),false),((0,1),true),((0,-2),true)], 0, some (0,1)⟩,
    ⟨0, [((2,-1),0),((-1,0),0)], [], 0, some (1,0)⟩,
    ⟨0, [((2,0),0)], [((3,0),true)], 0, some (1,0)⟩,
    ⟨0, [((1,0),0),((-1,0),0)], [((0,-1),true)], 0, some (0,-1)⟩,
    ⟨0, [((-1,-1),0),((-2,0),0)], [((1,0),false)], 0, some (0,-1)⟩,
    ⟨0, [((2,-1),0),((2,0),0)], [((0,-2),false)], 0, some (0,1)⟩,
    ⟨0, [((0,-1),0),((-2,1),0)], [], 0, some (0,1)⟩,
    ⟨0, [((0,2),0)], [((0,-1),false)], 0, some (0,1)⟩,
    ⟨0, [((2,-1),0),((2,0),0)], [((0,-2),true)], 0, some (1,0)⟩,
    ⟨0, [((0,1),0),((-1,1),0)], [((-3,0),true)], 0, some (-1,0)⟩,
    ⟨0, [((1,1),0),((0,1),0)], [((2,0),false)], 0, some (-1,0)⟩,
    ⟨0, [((-1,2),0),((-2,1),0)], [((0,-1),true)], 0, some (0,1)⟩,
    ⟨0, [((-1,1),0),((-2,0),0)], [((1,0),false)], 0, some (0,1)⟩ ]

/-- The number of robots in a cell. -/
def A3T.cnt (l : List (Fin 1)) : ℕ := l.count 0

/-- The robot part of a match: `R` lists every robot as (offset from me, colour). -/
def A3T.robB (E : A3T.Entry) (k : ℕ) (R : List ((ℤ × ℤ) × Fin 1)) : Bool :=
  (A3T.cnt ((R.filter (fun r => r.1 = 0)).map Prod.snd) == A3T.cnt [E.self]) &&
  A3T.ball.all (fun δ => A3T.cnt ((R.filter (fun r => r.1 = A3T.symm k δ)).map Prod.snd) ==
    A3T.cnt ((E.rob.filter (fun r => r.1 = δ)).map Prod.snd))

/-- The wall part of a match: `W Δ` says whether the node at offset `Δ` exists. -/
def A3T.wallB (E : A3T.Entry) (k : ℕ) (W : ℤ × ℤ → Bool) : Bool :=
  E.walls.all (fun w => W (A3T.symm k w.1) == w.2)

/-- The phases of the train. -/
inductive A3T.Ph
  | C | S1 | S2 | R1 | R2 | Y1 | Y2 | Y3 | Y4 | Y5 | Y6 | M1 | M2 deriving DecidableEq

/-- All phases. -/
def A3T.phs : List A3T.Ph := [.C, .S1, .S2, .R1, .R2, .Y1, .Y2, .Y3, .Y4, .Y5, .Y6, .M1, .M2]

/-- The roles: leader, near follower, far follower. -/
inductive A3T.Role
  | L | P | Q deriving DecidableEq

/-- Train coordinates (along the heading, towards the followers' row) of each role. -/
def A3T.off : A3T.Ph → A3T.Role → ℤ × ℤ
  | .C, .L => (0, 0) | .C, .P => (-1, 1) | .C, .Q => (-2, 1)
  | .S1, .L => (1, 0) | .S1, .P => (-1, 1) | .S1, .Q => (-2, 1)
  | .S2, .L => (1, 0) | .S2, .P => (0, 1) | .S2, .Q => (-2, 1)
  | .R1, .L => (0, 1) | .R1, .P => (-1, 1) | .R1, .Q => (-2, 1)
  | .R2, .L => (0, 1) | .R2, .P => (-1, 0) | .R2, .Q => (-2, 1)
  | .Y1, .L => (0, 0) | .Y1, .P => (0, 1) | .Y1, .Q => (-2, 1)
  | .Y2, .L => (0, 0) | .Y2, .P => (0, 1) | .Y2, .Q => (-2, 2)
  | .Y3, .L => (0, 0) | .Y3, .P => (0, 2) | .Y3, .Q => (-2, 2)
  | .Y4, .L => (0, 1) | .Y4, .P => (0, 2) | .Y4, .Q => (-2, 2)
  | .Y5, .L => (0, 1) | .Y5, .P => (0, 2) | .Y5, .Q => (-1, 2)
  | .Y6, .L => (-1, 1) | .Y6, .P => (0, 2) | .Y6, .Q => (-1, 2)
  | .M1, .L => (0, 0) | .M1, .P => (-1, 2) | .M1, .Q => (-2, 1)
  | .M2, .L => (0, 1) | .M2, .P => (-1, 2) | .M2, .Q => (-2, 1)

/-- The colour of a role: there is one colour. -/
def A3T.colR (_ : A3T.Ph) (_ : A3T.Role) : Fin 1 := 0

/-- Train coordinates to displacements: `e` heading east, `dn` followers' row below. -/
def A3T.tA (e dn : Bool) (o : ℤ × ℤ) : ℤ × ℤ :=
  (if e then o.1 else -o.1, if dn then -o.2 else o.2)

/-- The six assignments of the roles to the robots. -/
def A3T.role (p : Fin 6) (i : Fin 3) : A3T.Role :=
  match p.val, i.val with
  | 0, 0 => .L | 0, 1 => .P | 0, _ => .Q
  | 1, 0 => .L | 1, 1 => .Q | 1, _ => .P
  | 2, 0 => .P | 2, 1 => .L | 2, _ => .Q
  | 3, 0 => .P | 3, 1 => .Q | 3, _ => .L
  | 4, 0 => .Q | 4, 1 => .L | 4, _ => .P
  | _, 0 => .Q | _, 1 => .P | _, _ => .L

/-- The robot with a role. -/
def A3T.idxOf (p : Fin 6) (r : A3T.Role) : Fin 3 :=
  if A3T.role p 0 = r then 0 else if A3T.role p 1 = r then 1 else 2

/-- The roles after the reversal and after the turn of Fig. 22 (far follower leads). -/
def A3T.rmap : A3T.Role → A3T.Role
  | .L => .Q | .P => .P | .Q => .L

/-- The roles after the seven-move turn (the followers swap). -/
def A3T.ymap : A3T.Role → A3T.Role
  | .L => .L | .P => .Q | .Q => .P

def A3T.revP (p : Fin 6) : Fin 6 :=
  match p.val with
  | 0 => 5 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | _ => 0

def A3T.yP (p : Fin 6) : Fin 6 :=
  match p.val with
  | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 5 | 4 => 2 | _ => 3

theorem A3T.role_idxOf : ∀ p : Fin 6, ∀ r ∈ [A3T.Role.L, .P, .Q], A3T.role p (A3T.idxOf p r) = r := by
  decide

theorem A3T.idxOf_role : ∀ p : Fin 6, ∀ i : Fin 3, A3T.idxOf p (A3T.role p i) = i := by
  decide

theorem A3T.role_revP : ∀ p : Fin 6, ∀ i : Fin 3, A3T.role (A3T.revP p) i = A3T.rmap (A3T.role p i) := by
  decide

theorem A3T.role_yP : ∀ p : Fin 6, ∀ i : Fin 3, A3T.role (A3T.yP p) i = A3T.ymap (A3T.role p i) := by
  decide

theorem A3T.perm_roles : ∀ p : Fin 6, ((List.finRange 3).map (A3T.role p)).Perm [A3T.Role.L, .P, .Q] := by
  decide

theorem A3T.role_mem (r : A3T.Role) : r ∈ [A3T.Role.L, .P, .Q] := by
  cases r <;> simp

theorem A3T.role_idxOf' (p : Fin 6) (r : A3T.Role) : A3T.role p (A3T.idxOf p r) = r :=
  A3T.role_idxOf p r (A3T.role_mem r)

/-- Offsets (from the robot with role `r`) and colours of all robots, by role. -/
def A3T.relR (e dn : Bool) (ph : A3T.Ph) (r : A3T.Role) : List ((ℤ × ℤ) × Fin 1) :=
  [A3T.Role.L, .P, .Q].map (fun q => (A3T.tA e dn (A3T.off ph q) - A3T.tA e dn (A3T.off ph r), A3T.colR ph q))

/-- Wall requirements in train coordinates. -/
def A3T.twalls (e dn : Bool) (o : ℤ × ℤ) (E : A3T.Entry) (k : ℕ) : List ((ℤ × ℤ) × Bool) :=
  E.walls.map (fun w => (o + A3T.tA e dn (A3T.symm k w.1), w.2))

/-- The displacement in train coordinates. -/
def A3T.tdir (e dn : Bool) (E : A3T.Entry) (k : ℕ) : Option (ℤ × ℤ) :=
  E.dir.map (fun d => A3T.tA e dn (A3T.symm k d))

/-- What each role may do, in train coordinates: walls required, new colour, displacement. -/
def A3T.spec : A3T.Ph → A3T.Role → List (List ((ℤ × ℤ) × Bool) × Fin 1 × Option (ℤ × ℤ))
  | .C, .L => [([((1,0),true)], 0, some (1,0)), ([((1,0),false),((0,2),false)], 0, some (0,1))]
  | .C, .P => [([((-1,-1),false),((1,1),false)], 0, some (1,0)), ([((1,1),false),((-1,2),true),((-1,-1),true)], 0, some (0,1))]
  | .S1, .P => [([], 0, some (1,0))]
  | .S2, .Q => [([((1,1),true)], 0, some (1,0)), ([((-3,1),false)], 0, some (1,0))]
  | .R1, .P => [([((-1,0),true)], 0, some (0,-1)), ([((-1,2),true)], 0, some (0,1))]
  | .R2, .L => [([((1,1),false)], 0, some (0,-1))]
  | .R2, .Q => [([((-3,1),false)], 0, some (0,-1))]
  | .Y1, .Q => [([((-2,-1),false)], 0, some (0,1)), ([((-2,-1),true)], 0, some (1,0))]
  | .Y2, .P => [([], 0, some (0,1))]
  | .Y3, .L => [([((0,3),true)], 0, some (0,1)), ([((0,-1),false)], 0, some (0,1))]
  | .Y3, .Q => [([((1,2),true)], 0, some (1,0)), ([((-3,2),false)], 0, some (1,0))]
  | .Y4, .Q => [([((-2,0),false)], 0, some (0,1)), ([((-2,0),true)], 0, some (1,0))]
  | .Y5, .L => [([((-3,1),true)], 0, some (-1,0)), ([((-2,1),false)], 0, some (1,0))]
  | .Y5, .Q => [([((-1,-1),true)], 0, some (0,-1)), ([((-1,0),false)], 0, some (0,1))]
  | .Y6, .L => [([((2,1),true)], 0, some (1,0)), ([((1,1),false)], 0, some (-1,0))]
  | .Y6, .P => [([((0,-1),true)], 0, some (0,-1)), ([((0,0),false)], 0, some (0,1))]
  | .M1, .L => [([((0,-1),true)], 0, some (0,1)), ([((1,0),true)], 0, some (-1,0))]
  | .M2, .L => [([((1,1),false)], 0, some (0,1))]
  | .M2, .Q => [([((-3,1),false)], 0, some (0,1))]
  | _, _ => []

theorem A3T.spec_complete : ∀ e dn : Bool,
    ∀ ph ∈ A3T.phs, ∀ r ∈ [A3T.Role.L, .P, .Q],
    ∀ E ∈ A3T.table, ∀ k ∈ [0, 1, 2, 3, 4, 5, 6, 7],
    A3T.robB E k (A3T.relR e dn ph r) = true →
    (A3T.twalls e dn (A3T.off ph r) E k, E.out, A3T.tdir e dn E k) ∈ A3T.spec ph r := by
  decide +kernel

theorem A3T.spec_sound : ∀ e dn : Bool,
    ∀ ph ∈ A3T.phs, ∀ r ∈ [A3T.Role.L, .P, .Q],
    ∀ w ∈ A3T.spec ph r, ∃ E ∈ A3T.table, ∃ k < 8,
    A3T.robB E k (A3T.relR e dn ph r) = true ∧
    (A3T.twalls e dn (A3T.off ph r) E k, E.out, A3T.tdir e dn E k) = w := by
  decide +kernel

/-- The number of robots in a multiset of colours. -/
def A3T.mcnt (m : Multiset (Fin 1)) : ℕ := m.count 0

/-- What a view shows at a local offset: whether the node exists, the robot count there. -/
noncomputable def A3T.cellOf (v : HopView (ℤ × ℤ) (Fin 1)) (δ : ℤ × ℤ) : Bool × ℕ :=
  open Classical in (decide (δ ∈ v.visible), A3T.mcnt (v.colours δ))

/-- A full match of an entry, under the symmetry `k`, against local data `L`. -/
def A3T.matchL (E : A3T.Entry) (k : ℕ) (L : ℤ × ℤ → Bool × ℕ) : Bool :=
  ((L 0).2 == A3T.cnt [E.self]) &&
  A3T.ball.all (fun δ => (L (A3T.symm k δ)).2 == A3T.cnt ((E.rob.filter (fun r => r.1 = δ)).map Prod.snd)) &&
  E.walls.all (fun w => (L (A3T.symm k w.1)).1 == w.2)

/-- All entries under all eight symmetries. -/
def A3T.pairs : List (A3T.Entry × ℕ) :=
  A3T.table.flatMap (fun E => [0, 1, 2, 3, 4, 5, 6, 7].map (fun k => (E, k)))

/-- The output of an entry under the symmetry `k`. -/
def A3T.outOf (p : A3T.Entry × ℕ) : Fin 1 × RobotAct (ℤ × ℤ) :=
  (p.1.out, match p.1.dir with | none => .stay | some d => .step (A3T.symm p.2 d))

/-- **The rule**: the first matching entry; otherwise stay. -/
noncomputable def A3T.snake (v : HopView (ℤ × ℤ) (Fin 1)) : Fin 1 × RobotAct (ℤ × ℤ) :=
  match (A3T.pairs.filter (fun p => A3T.matchL p.1 p.2 (A3T.cellOf v))).head? with
  | some p => A3T.outOf p
  | none => (0, .stay)

theorem A3T.snake_eq (v : HopView (ℤ × ℤ) (Fin 1)) (o : Fin 1 × RobotAct (ℤ × ℤ))
    (h1 : ∀ p ∈ A3T.pairs, A3T.matchL p.1 p.2 (A3T.cellOf v) = true → A3T.outOf p = o)
    (h2 : ∃ p ∈ A3T.pairs, A3T.matchL p.1 p.2 (A3T.cellOf v) = true) : A3T.snake v = o := by
  unfold A3T.snake
  obtain ⟨p, hp, hm⟩ := h2
  cases h : (A3T.pairs.filter (fun p => A3T.matchL p.1 p.2 (A3T.cellOf v))).head? with
  | none =>
    rw [List.head?_eq_none_iff, List.filter_eq_nil_iff] at h
    exact absurd hm (h p hp)
  | some q =>
    have hq := List.mem_of_mem_head? h
    rw [List.mem_filter] at hq
    exact h1 q hq.1 hq.2

theorem A3T.snake_none (v : HopView (ℤ × ℤ) (Fin 1))
    (h : ∀ p ∈ A3T.pairs, A3T.matchL p.1 p.2 (A3T.cellOf v) = false) :
    A3T.snake v = (0, .stay) := by
  unfold A3T.snake
  have : A3T.pairs.filter (fun p => A3T.matchL p.1 p.2 (A3T.cellOf v)) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp; simp [h p hp]
  rw [this]; rfl

theorem A3T.matchL_abs (E : A3T.Entry) (k : ℕ) (W : ℤ × ℤ → Bool) (R : List ((ℤ × ℤ) × Fin 1)) :
    A3T.matchL E k (fun Δ => (W Δ, A3T.cnt ((R.filter (fun r => r.1 = Δ)).map Prod.snd))) =
      (A3T.robB E k R && A3T.wallB E k W) := rfl

/-! ### Symmetries and frames -/

/-- How a frame composes with a symmetry (`A3T.bwd_symm`). -/
def A3T.fc (t : ℕ) (m : Bool) (k : ℕ) : ℕ :=
  if m then ([[4,7,6,5,0,3,2,1],[5,4,7,6,1,0,3,2],[6,5,4,7,2,1,0,3],[7,6,5,4,3,2,1,0]].getD t []).getD k 0
  else ([[0,1,2,3,4,5,6,7],[3,0,1,2,7,4,5,6],[2,3,0,1,6,7,4,5],[1,2,3,0,5,6,7,4]].getD t []).getD k 0

theorem A3T.bwd_symm (f : GFrame) (k : ℕ) (hk : k < 8) (v : ℤ × ℤ) :
    f.bwd (A3T.symm k v) = A3T.symm (A3T.fc f.turns.val f.mirror k) v := by
  obtain ⟨⟨t, ht⟩, m⟩ := f
  obtain ⟨x, y⟩ := v
  simp only [GFrame.bwd]
  interval_cases t <;> cases m <;> interval_cases k <;>
    simp [A3T.symm, A3T.fc, qRotInv, qMirror]

theorem A3T.fc_surj : ∀ t < 4, ∀ m : Bool, ∀ k0 < 8, ∃ k < 8, A3T.fc t m k = k0 := by
  decide

theorem A3T.fc_lt : ∀ t < 4, ∀ m : Bool, ∀ k < 8, A3T.fc t m k < 8 := by
  decide

theorem A3T.mem_syms {k : ℕ} (hk : k < 8) : k ∈ [0, 1, 2, 3, 4, 5, 6, 7] := by
  interval_cases k <;> simp

theorem A3T.mNorm_symm (k : ℕ) (v : ℤ × ℤ) : mNorm (A3T.symm k v) = mNorm v := by
  obtain ⟨x, y⟩ := v
  unfold A3T.symm mNorm
  split <;> simp only [Int.natAbs_neg] <;> omega

theorem A3T.symm_zero (k : ℕ) : A3T.symm k 0 = 0 := by
  unfold A3T.symm
  split <;> simp

theorem A3T.table_norms : ∀ E ∈ A3T.table, ∀ w ∈ E.walls, mNorm w.1 ≤ 3 := by decide

theorem A3T.ball_norms : ∀ δ ∈ A3T.ball, mNorm δ ≤ 3 := by decide

theorem A3T.table_dirs : ∀ E ∈ A3T.table, ∀ d, E.dir = some d → mNorm d = 1 := by decide

theorem A3T.all_congr {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.all_cons]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Matching depends only on the cells within distance three. -/
theorem A3T.matchL_congr (E : A3T.Entry) (hE : E ∈ A3T.table) (k k' : ℕ)
    (L L' : ℤ × ℤ → Bool × ℕ)
    (h : ∀ δ, mNorm δ ≤ 3 → L (A3T.symm k δ) = L' (A3T.symm k' δ)) :
    A3T.matchL E k L = A3T.matchL E k' L' := by
  unfold A3T.matchL
  have h0 : L 0 = L' 0 := by
    have := h 0 (by decide); rwa [A3T.symm_zero, A3T.symm_zero] at this
  rw [h0, A3T.all_congr (l := A3T.ball)
      (g := fun δ => (L' (A3T.symm k' δ)).2 == A3T.cnt ((E.rob.filter (fun r => r.1 = δ)).map Prod.snd))
      (fun δ hδ => by rw [h δ (A3T.ball_norms δ hδ)]),
    A3T.all_congr (l := E.walls) (g := fun w => (L' (A3T.symm k' w.1)).1 == w.2)
      (fun w hw => by rw [h w.1 (A3T.table_norms E hE w hw)])]

theorem A3T.cnt_perm {R R' : List ((ℤ × ℤ) × Fin 1)} (h : R.Perm R') (P : (ℤ × ℤ) × Fin 1 → Bool) :
    A3T.cnt ((R.filter P).map Prod.snd) = A3T.cnt ((R'.filter P).map Prod.snd) := by
  have h' := (h.filter P).map Prod.snd
  simp only [A3T.cnt, h'.count_eq]

/-- A point of the plane is a node of the grid. -/
abbrev A3T.InG (a b : ℕ) (p : ℤ × ℤ) : Prop := 0 ≤ p.1 ∧ p.1 < a ∧ 0 ≤ p.2 ∧ p.2 < b

theorem A3T.inG_gAx {a b : ℕ} (w : Fin a × Fin b) : A3T.InG a b (gAx w) := by
  have := w.1.isLt; have := w.2.isLt
  simp only [A3T.InG, gAx]; omega

/-- The node at a point of the grid. -/
def A3T.nodeAt {a b : ℕ} (p : ℤ × ℤ) (h : A3T.InG a b p) : Fin a × Fin b :=
  (⟨p.1.toNat, by obtain ⟨h1, h2, -, -⟩ := h; omega⟩, ⟨p.2.toNat, by obtain ⟨-, -, h3, h4⟩ := h; omega⟩)

theorem A3T.gAx_nodeAt {a b : ℕ} (p : ℤ × ℤ) (h : A3T.InG a b p) : gAx (A3T.nodeAt p h) = p := by
  obtain ⟨x, y⟩ := p
  simp only [gAx, A3T.nodeAt, Prod.mk.injEq]
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  omega

theorem A3T.mNorm_bwd (f : GFrame) (v : ℤ × ℤ) : mNorm (f.bwd v) = mNorm v := by
  rw [← GFrame.mNorm_fwd f (f.bwd v), GFrame.fwd_bwd]

theorem A3T.fwd_eq_iff (f : GFrame) (x δ : ℤ × ℤ) : f.fwd x = δ ↔ x = f.bwd δ :=
  ⟨fun h => h ▸ (GFrame.bwd_fwd f x).symm, fun h => h ▸ GFrame.fwd_bwd f δ⟩

theorem A3T.mcnt_coe (l : List (Fin 1)) : A3T.mcnt (l : Multiset (Fin 1)) = A3T.cnt l := by
  simp [A3T.mcnt, A3T.cnt]

/-- **What a robot reads at a local offset**, in absolute terms. -/
theorem A3T.cell_view {a b : ℕ} (adv : Fin 3 → GFrame) (cfg : Fin 3 → (Fin a × Fin b) × Fin 1)
    (i : Fin 3) (δ : ℤ × ℤ) (hδ : mNorm δ ≤ 3) :
    A3T.cellOf (egoView a b 3 adv cfg i) δ =
      (decide (A3T.InG a b (gAx (cfg i).1 + (adv i).bwd δ)),
       A3T.cnt ((((List.finRange 3).map (fun k => (gAx (cfg k).1 - gAx (cfg i).1, (cfg k).2))).filter
          (fun r => r.1 = (adv i).bwd δ)).map Prod.snd)) := by
  unfold A3T.cellOf
  congr 1
  · rw [decide_eq_decide]
    simp only [egoView, Set.mem_ofPred_eq, A3T.fwd_eq_iff]
    constructor
    · rintro ⟨w, -, hw⟩
      rw [← hw, add_sub_cancel]; exact A3T.inG_gAx w
    · intro h
      refine ⟨A3T.nodeAt _ h, ?_, ?_⟩
      · rw [A3T.gAx_nodeAt, add_sub_cancel_left, A3T.mNorm_bwd]; exact hδ
      · rw [A3T.gAx_nodeAt, add_sub_cancel_left]
  · simp only [egoView]
    rw [Finset.filter_val, Finset.val_univ_fin, Multiset.filter_coe, Multiset.map_coe, A3T.mcnt_coe,
      List.filter_map, List.map_map]
    congr 2
    apply List.filter_congr
    intro j _
    simp only [Function.comp_apply, A3T.fwd_eq_iff, decide_eq_decide]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h, A3T.mNorm_bwd]; exact hδ, h⟩

/-! ### The train -/

/-- A state of the tour: leader base `(x, y)`, heading east `e`, followers' row below `dn`,
phase, and the assignment of the roles to the robots. -/
structure A3T.St where
  x : ℤ
  y : ℤ
  e : Bool
  dn : Bool
  ph : A3T.Ph
  p : Fin 6

/-- The base point. -/
def A3T.base (s : A3T.St) : ℤ × ℤ := (s.x, s.y)

/-- The position of robot `i`. -/
def A3T.posS (s : A3T.St) (i : Fin 3) : ℤ × ℤ :=
  A3T.base s + A3T.tA s.e s.dn (A3T.off s.ph (A3T.role s.p i))

/-- The colour of robot `i`. -/
def A3T.colS (s : A3T.St) (i : Fin 3) : Fin 1 := A3T.colR s.ph (A3T.role s.p i)

/-- A node in train coordinates exists. -/
def A3T.inTb (a b : ℕ) (s : A3T.St) (o : ℤ × ℤ) : Bool :=
  decide (A3T.InG a b (A3T.base s + A3T.tA s.e s.dn o))

/-- The next state of the tour. -/
def A3T.nxt (a b : ℕ) (s : A3T.St) : A3T.St :=
  match s.ph with
  | .C => if A3T.inTb a b s (1, 0) then ⟨s.x, s.y, s.e, s.dn, .S1, s.p⟩
      else if A3T.inTb a b s (0, 2) then
        (if A3T.inTb a b s (0, -1) then ⟨s.x, s.y, s.e, s.dn, .M1, s.p⟩
         else ⟨s.x, s.y, s.e, s.dn, .Y1, s.p⟩)
      else ⟨s.x, s.y, s.e, s.dn, .R1, s.p⟩
  | .S1 => ⟨s.x, s.y, s.e, s.dn, .S2, s.p⟩
  | .S2 => ⟨s.x + (A3T.tA s.e s.dn (1, 0)).1, s.y, s.e, s.dn, .C, s.p⟩
  | .R1 => ⟨s.x, s.y, s.e, s.dn, .R2, s.p⟩
  | .R2 => ⟨s.x + (A3T.tA s.e s.dn (-2, 1)).1, s.y + (A3T.tA s.e s.dn (-2, 1)).2, !s.e, !s.dn, .C,
      A3T.revP s.p⟩
  | .Y1 => ⟨s.x, s.y, s.e, s.dn, .Y2, s.p⟩
  | .Y2 => ⟨s.x, s.y, s.e, s.dn, .Y3, s.p⟩
  | .Y3 => ⟨s.x, s.y, s.e, s.dn, .Y4, s.p⟩
  | .Y4 => ⟨s.x, s.y, s.e, s.dn, .Y5, s.p⟩
  | .Y5 => ⟨s.x, s.y, s.e, s.dn, .Y6, s.p⟩
  | .Y6 => ⟨s.x + (A3T.tA s.e s.dn (-2, 1)).1, s.y + (A3T.tA s.e s.dn (-2, 1)).2, !s.e, s.dn, .C,
      A3T.yP s.p⟩
  | .M1 => ⟨s.x, s.y, s.e, s.dn, .M2, s.p⟩
  | .M2 => ⟨s.x + (A3T.tA s.e s.dn (-2, 1)).1, s.y + (A3T.tA s.e s.dn (-2, 1)).2, !s.e, s.dn, .C,
      A3T.revP s.p⟩

/-- The role of the unique enabled robot. -/
def A3T.enRole (a b : ℕ) (s : A3T.St) : A3T.Role :=
  match s.ph with
  | .C => if A3T.inTb a b s (1, 0) then .L else if A3T.inTb a b s (0, 2) then .P else .L
  | .S1 => .P | .S2 => .Q | .R1 => .P | .R2 => .L
  | .Y1 => .Q | .Y2 => .P | .Y3 => .L | .Y4 => .Q | .Y5 => .L | .Y6 => .L
  | .M1 => .L | .M2 => .L

/-- The enabled robot. -/
def A3T.en (a b : ℕ) (s : A3T.St) : Fin 3 := A3T.idxOf s.p (A3T.enRole a b s)

/-- The invariant of the tour. -/
def A3T.Inv (a b : ℕ) (s : A3T.St) : Prop :=
  4 ≤ a ∧ 3 ≤ b ∧ A3T.inTb a b s (0, 0) = true ∧ A3T.inTb a b s (-2, 1) = true ∧
  match s.ph with
  | .C => True
  | .S1 | .S2 => A3T.inTb a b s (1, 0) = true
  | .R1 | .R2 => A3T.inTb a b s (1, 0) = false ∧ A3T.inTb a b s (0, 2) = false
  | .Y1 | .Y2 | .Y3 | .Y4 | .Y5 | .Y6 =>
      A3T.inTb a b s (1, 0) = false ∧ A3T.inTb a b s (0, 2) = true ∧ A3T.inTb a b s (0, -1) = false
  | .M1 | .M2 =>
      A3T.inTb a b s (1, 0) = false ∧ A3T.inTb a b s (0, 2) = true ∧ A3T.inTb a b s (0, -1) = true

/-- Unfolding `inTb` with explicit orientation. -/
theorem A3T.inTb_iff (a b : ℕ) (s : A3T.St) (u v : ℤ) :
    A3T.inTb a b s (u, v) = true ↔
      0 ≤ s.x + (if s.e then u else -u) ∧ s.x + (if s.e then u else -u) < a ∧
      0 ≤ s.y + (if s.dn then -v else v) ∧ s.y + (if s.dn then -v else v) < b := by
  simp [A3T.inTb, A3T.InG, A3T.base, A3T.tA]

theorem A3T.inTb_false (a b : ℕ) (s : A3T.St) (u v : ℤ) :
    A3T.inTb a b s (u, v) = false ↔ ¬ A3T.inTb a b s (u, v) = true := by
  simp

theorem A3T.inv_nxt {a b : ℕ} {s : A3T.St} (h : A3T.Inv a b s) : A3T.Inv a b (A3T.nxt a b s) := by
  obtain ⟨x, y, e, dn, ph, p⟩ := s
  obtain ⟨ha, hb, h0, h1, hp⟩ := h
  cases ph <;> simp only [A3T.nxt]
  · by_cases n1 : A3T.inTb a b ⟨x, y, e, dn, .C, p⟩ (1, 0) = true
    · simp only [n1, ↓reduceIte]; exact ⟨ha, hb, h0, h1, n1⟩
    · simp only [Bool.not_eq_true] at n1
      by_cases n2 : A3T.inTb a b ⟨x, y, e, dn, .C, p⟩ (0, 2) = true
      · by_cases n3 : A3T.inTb a b ⟨x, y, e, dn, .C, p⟩ (0, -1) = true
        · simp only [n1, n2, n3, Bool.false_eq_true, ↓reduceIte]; exact ⟨ha, hb, h0, h1, n1, n2, n3⟩
        · simp only [Bool.not_eq_true] at n3
          simp only [n1, n2, n3, Bool.false_eq_true, ↓reduceIte]; exact ⟨ha, hb, h0, h1, n1, n2, n3⟩
      · simp only [Bool.not_eq_true] at n2
        simp only [n1, n2, Bool.false_eq_true, ↓reduceIte]; exact ⟨ha, hb, h0, h1, n1, n2⟩
  all_goals
    dsimp only at hp
    simp only [A3T.Inv, A3T.inTb_false, A3T.inTb_iff] at hp h0 h1 ⊢
    cases e <;> cases dn <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      Bool.not_true, A3T.tA, and_true] at hp h0 h1 ⊢ <;> omega

theorem A3T.posS_inG {a b : ℕ} {s : A3T.St} (h : A3T.Inv a b s) (i : Fin 3) :
    A3T.InG a b (A3T.posS s i) := by
  have key : ∀ r, A3T.inTb a b s (A3T.off s.ph r) = true := by
    obtain ⟨x, y, e, dn, ph, p⟩ := s
    obtain ⟨ha, hb, h0, h1, hp⟩ := h
    dsimp only at hp
    intro r
    cases ph <;> dsimp only at hp <;> cases r <;>
      simp only [A3T.off, A3T.inTb_false, A3T.inTb_iff] at hp h0 h1 ⊢ <;>
      cases e <;> cases dn <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp h0 h1 ⊢ <;> omega
  unfold A3T.posS
  simpa only [A3T.inTb, decide_eq_true_eq] using key (A3T.role s.p i)

/-- Robots other than the enabled one keep their place. -/
theorem A3T.nxt_other (a b : ℕ) (s : A3T.St) (j : Fin 3) (hj : A3T.role s.p j ≠ A3T.enRole a b s) :
    A3T.posS (A3T.nxt a b s) j = A3T.posS s j := by
  obtain ⟨x, y, e, dn, ph, p⟩ := s
  cases ph <;> simp only [A3T.nxt, A3T.enRole] at hj ⊢
  · split_ifs at hj ⊢ <;> simp only [A3T.posS] <;>
      generalize A3T.role p j = r at hj ⊢ <;> cases r <;> simp_all [A3T.off, A3T.base]
  all_goals simp only [A3T.posS, A3T.role_revP, A3T.role_yP]
  all_goals generalize A3T.role p j = r at hj ⊢
  all_goals cases r <;> cases e <;> cases dn <;>
    simp_all [A3T.base, A3T.tA, A3T.off, A3T.rmap, A3T.ymap] <;> omega

/-- The wall analysis of one state and one role. -/
def A3T.Ok1 (a b : ℕ) (s : A3T.St) (r : A3T.Role) : Prop :=
  ∀ w ∈ A3T.spec s.ph r, (∀ q ∈ w.1, A3T.inTb a b s q.1 = q.2) →
    r = A3T.enRole a b s ∧
    A3T.base s + A3T.tA s.e s.dn (A3T.off s.ph r + w.2.2.getD 0) =
      A3T.posS (A3T.nxt a b s) (A3T.idxOf s.p r)

theorem A3T.ok1_C {a b : ℕ} {x y : ℤ} {e dn : Bool} {p : Fin 6}
    (hinv : A3T.Inv a b ⟨x, y, e, dn, .C, p⟩) (r : A3T.Role) :
    A3T.Ok1 a b ⟨x, y, e, dn, .C, p⟩ r := by
  obtain ⟨ha, hb, h0, h1, hp⟩ := hinv
  intro w hw hwall
  dsimp only at hp hw ⊢
  cases r <;> simp only [A3T.spec, List.mem_cons, List.not_mem_nil, or_false] at hw
  · rcases hw with rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hwall
      simp only [A3T.enRole, A3T.nxt, hwall, ↓reduceIte, A3T.posS, A3T.role_idxOf']
      simp [A3T.off, A3T.base]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hwall
      obtain ⟨n1, n2⟩ := hwall
      simp only [A3T.enRole, A3T.nxt, n1, n2, Bool.false_eq_true, ↓reduceIte, A3T.posS,
        A3T.role_idxOf']
      simp [A3T.off, A3T.base]
  · rcases hw with rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hwall
      obtain ⟨m1, m2⟩ := hwall
      rw [A3T.inTb_false, A3T.inTb_iff] at m1 m2
      rw [A3T.inTb_iff] at h0 h1
      have n1 : A3T.inTb a b ⟨x, y, e, dn, .C, p⟩ (1, 0) = false := by
        rw [A3T.inTb_false, A3T.inTb_iff]
        cases e <;> cases dn <;> simp at m1 m2 h0 h1 ⊢ <;> omega
      have n2 : A3T.inTb a b ⟨x, y, e, dn, .C, p⟩ (0, 2) = true := by
        rw [A3T.inTb_iff]
        cases e <;> cases dn <;> simp at m1 m2 h0 h1 ⊢ <;> omega
      have n3 : A3T.inTb a b ⟨x, y, e, dn, .C, p⟩ (0, -1) = false := by
        rw [A3T.inTb_false, A3T.inTb_iff]
        cases e <;> cases dn <;> simp at m1 m2 h0 h1 ⊢ <;> omega
      simp only [A3T.enRole, A3T.nxt, n1, n2, n3, Bool.false_eq_true, ↓reduceIte, A3T.posS,
        A3T.role_idxOf']
      simp [A3T.off, A3T.base]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hwall
      obtain ⟨m1, m2, m3⟩ := hwall
      rw [A3T.inTb_false, A3T.inTb_iff] at m1
      rw [A3T.inTb_iff] at m2 m3 h0 h1
      have n1 : A3T.inTb a b ⟨x, y, e, dn, .C, p⟩ (1, 0) = false := by
        rw [A3T.inTb_false, A3T.inTb_iff]
        cases e <;> cases dn <;> simp at m1 m2 m3 h0 h1 ⊢ <;> omega
      have n2 : A3T.inTb a b ⟨x, y, e, dn, .C, p⟩ (0, 2) = true := by
        rw [A3T.inTb_iff]
        cases e <;> cases dn <;> simp at m1 m2 m3 h0 h1 ⊢ <;> omega
      have n3 : A3T.inTb a b ⟨x, y, e, dn, .C, p⟩ (0, -1) = true := by
        rw [A3T.inTb_iff]
        cases e <;> cases dn <;> simp at m1 m2 m3 h0 h1 ⊢ <;> omega
      simp only [A3T.enRole, A3T.nxt, n1, n2, n3, Bool.false_eq_true, ↓reduceIte, A3T.posS,
        A3T.role_idxOf']
      simp [A3T.off, A3T.base]

theorem A3T.ok1_S1 {a b : ℕ} {x y : ℤ} {e dn : Bool} {p : Fin 6}
    (hinv : A3T.Inv a b ⟨x, y, e, dn, .S1, p⟩) (r : A3T.Role) :
    A3T.Ok1 a b ⟨x, y, e, dn, .S1, p⟩ r := by
  obtain ⟨ha, hb, h0, h1, hp⟩ := hinv
  intro w hw hwall
  dsimp only at hp hw ⊢
  cases r <;> simp only [A3T.spec, List.mem_cons, List.not_mem_nil, or_false] at hw
  all_goals
    rcases hw with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      A3T.inTb_false] at hwall <;>
    simp only [A3T.enRole, A3T.nxt, A3T.posS, A3T.role_idxOf', A3T.role_revP, A3T.role_yP,
      A3T.base] <;>
    simp only [A3T.inTb_false, A3T.inTb_iff] at hwall hp h0 h1 <;>
    cases e <;> cases dn <;>
    simp [A3T.off, A3T.tA, A3T.rmap, A3T.ymap] at hwall hp h0 h1 ⊢ <;> omega

theorem A3T.ok1_S2 {a b : ℕ} {x y : ℤ} {e dn : Bool} {p : Fin 6}
    (hinv : A3T.Inv a b ⟨x, y, e, dn, .S2, p⟩) (r : A3T.Role) :
    A3T.Ok1 a b ⟨x, y, e, dn, .S2, p⟩ r := by
  obtain ⟨ha, hb, h0, h1, hp⟩ := hinv
  intro w hw hwall
  dsimp only at hp hw ⊢
  cases r <;> simp only [A3T.spec, List.mem_cons, List.not_mem_nil, or_false] at hw
  all_goals
    rcases hw with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      A3T.inTb_false] at hwall <;>
    simp only [A3T.enRole, A3T.nxt, A3T.posS, A3T.role_idxOf', A3T.role_revP, A3T.role_yP,
      A3T.base] <;>
    simp only [A3T.inTb_false, A3T.inTb_iff] at hwall hp h0 h1 <;>
    cases e <;> cases dn <;>
    simp [A3T.off, A3T.tA, A3T.rmap, A3T.ymap] at hwall hp h0 h1 ⊢ <;> omega

theorem A3T.ok1_R1 {a b : ℕ} {x y : ℤ} {e dn : Bool} {p : Fin 6}
    (hinv : A3T.Inv a b ⟨x, y, e, dn, .R1, p⟩) (r : A3T.Role) :
    A3T.Ok1 a b ⟨x, y, e, dn, .R1, p⟩ r := by
  obtain ⟨ha, hb, h0, h1, hp⟩ := hinv
  intro w hw hwall
  dsimp only at hp hw ⊢
  cases r <;> simp only [A3T.spec, List.mem_cons, List.not_mem_nil, or_false] at hw
  all_goals
    rcases hw with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      A3T.inTb_false] at hwall <;>
    simp only [A3T.enRole, A3T.nxt, A3T.posS, A3T.role_idxOf', A3T.role_revP, A3T.role_yP,
      A3T.base] <;>
    simp only [A3T.inTb_false, A3T.inTb_iff] at hwall hp h0 h1 <;>
    cases e <;> cases dn <;>
    simp [A3T.off, A3T.tA, A3T.rmap, A3T.ymap] at hwall hp h0 h1 ⊢ <;> omega

theorem A3T.ok1_R2 {a b : ℕ} {x y : ℤ} {e dn : Bool} {p : Fin 6}
    (hinv : A3T.Inv a b ⟨x, y, e, dn, .R2, p⟩) (r : A3T.Role) :
    A3T.Ok1 a b ⟨x, y, e, dn, .R2, p⟩ r := by
  obtain ⟨ha, hb, h0, h1, hp⟩ := hinv
  intro w hw hwall
  dsimp only at hp hw ⊢
  cases r <;> simp only [A3T.spec, List.mem_cons, List.not_mem_nil, or_false] at hw
  all_goals
    rcases hw with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      A3T.inTb_false] at hwall <;>
    simp only [A3T.enRole, A3T.nxt, A3T.posS, A3T.role_idxOf', A3T.role_revP, A3T.role_yP,
      A3T.base] <;>
    simp only [A3T.inTb_false, A3T.inTb_iff] at hwall hp h0 h1 <;>
    cases e <;> cases dn <;>
    simp [A3T.off, A3T.tA, A3T.rmap, A3T.ymap] at hwall hp h0 h1 ⊢ <;> omega

theorem A3T.ok1_Y1 {a b : ℕ} {x y : ℤ} {e dn : Bool} {p : Fin 6}
    (hinv : A3T.Inv a b ⟨x, y, e, dn, .Y1, p⟩) (r : A3T.Role) :
    A3T.Ok1 a b ⟨x, y, e, dn, .Y1, p⟩ r := by
  obtain ⟨ha, hb, h0, h1, hp⟩ := hinv
  intro w hw hwall
  dsimp only at hp hw ⊢
  cases r <;> simp only [A3T.spec, List.mem_cons, List.not_mem_nil, or_false] at hw
  all_goals
    rcases hw with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      A3T.inTb_false] at hwall <;>
    simp only [A3T.enRole, A3T.nxt, A3T.posS, A3T.role_idxOf', A3T.role_revP, A3T.role_yP,
      A3T.base] <;>
    simp only [A3T.inTb_false, A3T.inTb_iff] at hwall hp h0 h1 <;>
    cases e <;> cases dn <;>
    simp [A3T.off, A3T.tA, A3T.rmap, A3T.ymap] at hwall hp h0 h1 ⊢ <;> omega

theorem A3T.ok1_Y2 {a b : ℕ} {x y : ℤ} {e dn : Bool} {p : Fin 6}
    (hinv : A3T.Inv a b ⟨x, y, e, dn, .Y2, p⟩) (r : A3T.Role) :
    A3T.Ok1 a b ⟨x, y, e, dn, .Y2, p⟩ r := by
  obtain ⟨ha, hb, h0, h1, hp⟩ := hinv
  intro w hw hwall
  dsimp only at hp hw ⊢
  cases r <;> simp only [A3T.spec, List.mem_cons, List.not_mem_nil, or_false] at hw
  all_goals
    rcases hw with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      A3T.inTb_false] at hwall <;>
    simp only [A3T.enRole, A3T.nxt, A3T.posS, A3T.role_idxOf', A3T.role_revP, A3T.role_yP,
      A3T.base] <;>
    simp only [A3T.inTb_false, A3T.inTb_iff] at hwall hp h0 h1 <;>
    cases e <;> cases dn <;>
    simp [A3T.off, A3T.tA, A3T.rmap, A3T.ymap] at hwall hp h0 h1 ⊢ <;> omega

theorem A3T.ok1_Y3 {a b : ℕ} {x y : ℤ} {e dn : Bool} {p : Fin 6}
    (hinv : A3T.Inv a b ⟨x, y, e, dn, .Y3, p⟩) (r : A3T.Role) :
    A3T.Ok1 a b ⟨x, y, e, dn, .Y3, p⟩ r := by
  obtain ⟨ha, hb, h0, h1, hp⟩ := hinv
  intro w hw hwall
  dsimp only at hp hw ⊢
  cases r <;> simp only [A3T.spec, List.mem_cons, List.not_mem_nil, or_false] at hw
  all_goals
    rcases hw with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      A3T.inTb_false] at hwall <;>
    simp only [A3T.enRole, A3T.nxt, A3T.posS, A3T.role_idxOf', A3T.role_revP, A3T.role_yP,
      A3T.base] <;>
    simp only [A3T.inTb_false, A3T.inTb_iff] at hwall hp h0 h1 <;>
    cases e <;> cases dn <;>
    simp [A3T.off, A3T.tA, A3T.rmap, A3T.ymap] at hwall hp h0 h1 ⊢ <;> omega

theorem A3T.ok1_Y4 {a b : ℕ} {x y : ℤ} {e dn : Bool} {p : Fin 6}
    (hinv : A3T.Inv a b ⟨x, y, e, dn, .Y4, p⟩) (r : A3T.Role) :
    A3T.Ok1 a b ⟨x, y, e, dn, .Y4, p⟩ r := by
  obtain ⟨ha, hb, h0, h1, hp⟩ := hinv
  intro w hw hwall
  dsimp only at hp hw ⊢
  cases r <;> simp only [A3T.spec, List.mem_cons, List.not_mem_nil, or_false] at hw
  all_goals
    rcases hw with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      A3T.inTb_false] at hwall <;>
    simp only [A3T.enRole, A3T.nxt, A3T.posS, A3T.role_idxOf', A3T.role_revP, A3T.role_yP,
      A3T.base] <;>
    simp only [A3T.inTb_false, A3T.inTb_iff] at hwall hp h0 h1 <;>
    cases e <;> cases dn <;>
    simp [A3T.off, A3T.tA, A3T.rmap, A3T.ymap] at hwall hp h0 h1 ⊢ <;> omega

theorem A3T.ok1_Y5 {a b : ℕ} {x y : ℤ} {e dn : Bool} {p : Fin 6}
    (hinv : A3T.Inv a b ⟨x, y, e, dn, .Y5, p⟩) (r : A3T.Role) :
    A3T.Ok1 a b ⟨x, y, e, dn, .Y5, p⟩ r := by
  obtain ⟨ha, hb, h0, h1, hp⟩ := hinv
  intro w hw hwall
  dsimp only at hp hw ⊢
  cases r <;> simp only [A3T.spec, List.mem_cons, List.not_mem_nil, or_false] at hw
  all_goals
    rcases hw with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      A3T.inTb_false] at hwall <;>
    simp only [A3T.enRole, A3T.nxt, A3T.posS, A3T.role_idxOf', A3T.role_revP, A3T.role_yP,
      A3T.base] <;>
    simp only [A3T.inTb_false, A3T.inTb_iff] at hwall hp h0 h1 <;>
    cases e <;> cases dn <;>
    simp [A3T.off, A3T.tA, A3T.rmap, A3T.ymap] at hwall hp h0 h1 ⊢ <;> omega

theorem A3T.ok1_Y6 {a b : ℕ} {x y : ℤ} {e dn : Bool} {p : Fin 6}
    (hinv : A3T.Inv a b ⟨x, y, e, dn, .Y6, p⟩) (r : A3T.Role) :
    A3T.Ok1 a b ⟨x, y, e, dn, .Y6, p⟩ r := by
  obtain ⟨ha, hb, h0, h1, hp⟩ := hinv
  intro w hw hwall
  dsimp only at hp hw ⊢
  cases r <;> simp only [A3T.spec, List.mem_cons, List.not_mem_nil, or_false] at hw
  all_goals
    rcases hw with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      A3T.inTb_false] at hwall <;>
    simp only [A3T.enRole, A3T.nxt, A3T.posS, A3T.role_idxOf', A3T.role_revP, A3T.role_yP,
      A3T.base] <;>
    simp only [A3T.inTb_false, A3T.inTb_iff] at hwall hp h0 h1 <;>
    cases e <;> cases dn <;>
    simp [A3T.off, A3T.tA, A3T.rmap, A3T.ymap] at hwall hp h0 h1 ⊢ <;> omega

theorem A3T.ok1_M1 {a b : ℕ} {x y : ℤ} {e dn : Bool} {p : Fin 6}
    (hinv : A3T.Inv a b ⟨x, y, e, dn, .M1, p⟩) (r : A3T.Role) :
    A3T.Ok1 a b ⟨x, y, e, dn, .M1, p⟩ r := by
  obtain ⟨ha, hb, h0, h1, hp⟩ := hinv
  intro w hw hwall
  dsimp only at hp hw ⊢
  cases r <;> simp only [A3T.spec, List.mem_cons, List.not_mem_nil, or_false] at hw
  all_goals
    rcases hw with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      A3T.inTb_false] at hwall <;>
    simp only [A3T.enRole, A3T.nxt, A3T.posS, A3T.role_idxOf', A3T.role_revP, A3T.role_yP,
      A3T.base] <;>
    simp only [A3T.inTb_false, A3T.inTb_iff] at hwall hp h0 h1 <;>
    cases e <;> cases dn <;>
    simp [A3T.off, A3T.tA, A3T.rmap, A3T.ymap] at hwall hp h0 h1 ⊢ <;> omega

theorem A3T.ok1_M2 {a b : ℕ} {x y : ℤ} {e dn : Bool} {p : Fin 6}
    (hinv : A3T.Inv a b ⟨x, y, e, dn, .M2, p⟩) (r : A3T.Role) :
    A3T.Ok1 a b ⟨x, y, e, dn, .M2, p⟩ r := by
  obtain ⟨ha, hb, h0, h1, hp⟩ := hinv
  intro w hw hwall
  dsimp only at hp hw ⊢
  cases r <;> simp only [A3T.spec, List.mem_cons, List.not_mem_nil, or_false] at hw
  all_goals
    rcases hw with rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      A3T.inTb_false] at hwall <;>
    simp only [A3T.enRole, A3T.nxt, A3T.posS, A3T.role_idxOf', A3T.role_revP, A3T.role_yP,
      A3T.base] <;>
    simp only [A3T.inTb_false, A3T.inTb_iff] at hwall hp h0 h1 <;>
    cases e <;> cases dn <;>
    simp [A3T.off, A3T.tA, A3T.rmap, A3T.ymap] at hwall hp h0 h1 ⊢ <;> omega

/-- **The wall analysis**: which table outputs are possible, in train coordinates. -/
theorem A3T.spec_ok1 {a b : ℕ} {s : A3T.St} (hinv : A3T.Inv a b s) (r : A3T.Role) :
    ∀ w ∈ A3T.spec s.ph r, (∀ q ∈ w.1, A3T.inTb a b s q.1 = q.2) →
      r = A3T.enRole a b s ∧
      A3T.base s + A3T.tA s.e s.dn (A3T.off s.ph r + w.2.2.getD 0) =
        A3T.posS (A3T.nxt a b s) (A3T.idxOf s.p r) := by
  obtain ⟨x, y, e, dn, ph, p⟩ := s
  cases ph
  · exact A3T.ok1_C hinv r
  · exact A3T.ok1_S1 hinv r
  · exact A3T.ok1_S2 hinv r
  · exact A3T.ok1_R1 hinv r
  · exact A3T.ok1_R2 hinv r
  · exact A3T.ok1_Y1 hinv r
  · exact A3T.ok1_Y2 hinv r
  · exact A3T.ok1_Y3 hinv r
  · exact A3T.ok1_Y4 hinv r
  · exact A3T.ok1_Y5 hinv r
  · exact A3T.ok1_Y6 hinv r
  · exact A3T.ok1_M1 hinv r
  · exact A3T.ok1_M2 hinv r

theorem A3T.spec_ok2 {a b : ℕ} {s : A3T.St} (hinv : A3T.Inv a b s) :
    ∃ w ∈ A3T.spec s.ph (A3T.enRole a b s),
      ∀ q ∈ w.1, A3T.inTb a b s q.1 = q.2 := by
  obtain ⟨x, y, e, dn, ph, p⟩ := s
  obtain ⟨ha, hb, h0, h1, hp⟩ := hinv
  cases ph <;> simp only [A3T.enRole]
  case C =>
    by_cases n1 : A3T.inTb a b ⟨x, y, e, dn, .C, p⟩ (1, 0) = true
    · simp only [n1, ↓reduceIte]
      exact ⟨_, List.mem_cons_self, by simpa using n1⟩
    · simp only [Bool.not_eq_true] at n1
      by_cases n2 : A3T.inTb a b ⟨x, y, e, dn, .C, p⟩ (0, 2) = true
      · simp only [n1, n2, Bool.false_eq_true, ↓reduceIte]
        rw [A3T.inTb_false, A3T.inTb_iff] at n1
        rw [A3T.inTb_iff] at n2 h0 h1
        by_cases n3 : A3T.inTb a b ⟨x, y, e, dn, .C, p⟩ (0, -1) = true
        · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          rw [A3T.inTb_iff] at n3
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
            A3T.inTb_false, A3T.inTb_iff]
          cases e <;> cases dn <;> simp at n1 n2 n3 h0 h1 ⊢ <;> omega
        · refine ⟨_, List.mem_cons_self, ?_⟩
          rw [A3T.inTb_iff] at n3
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
            A3T.inTb_false, A3T.inTb_iff]
          cases e <;> cases dn <;> simp at n1 n2 n3 h0 h1 ⊢ <;> omega
      · simp only [Bool.not_eq_true] at n2
        simp only [n1, n2, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨n1, n2⟩
  all_goals
    dsimp only at hp
    simp only [A3T.inTb_false, A3T.inTb_iff] at hp h0 h1
  all_goals
    first
    | (refine ⟨_, List.mem_cons_self, ?_⟩; simp; done)
    | (refine ⟨_, List.mem_cons_self, ?_⟩
       simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
         A3T.inTb_false, A3T.inTb_iff]
       cases e <;> cases dn <;> simp at hp h0 h1 ⊢ <;> omega)
    | (refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
       simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
         A3T.inTb_false, A3T.inTb_iff]
       cases e <;> cases dn <;> simp at hp h0 h1 ⊢ <;> omega)

theorem A3T.tA_add (e dn : Bool) (u v : ℤ × ℤ) : A3T.tA e dn (u + v) = A3T.tA e dn u + A3T.tA e dn v := by
  obtain ⟨u1, u2⟩ := u; obtain ⟨v1, v2⟩ := v
  cases e <;> cases dn <;> ext <;> simp [A3T.tA] <;> ring

theorem A3T.tA_tA (e dn : Bool) (u : ℤ × ℤ) : A3T.tA e dn (A3T.tA e dn u) = u := by
  obtain ⟨u1, u2⟩ := u
  cases e <;> cases dn <;> simp [A3T.tA]

theorem A3T.ph_mem (ph : A3T.Ph) : ph ∈ A3T.phs := by
  cases ph <;> simp [A3T.phs]

theorem A3T.pairs_mem {p : A3T.Entry × ℕ} (hp : p ∈ A3T.pairs) :
    p.1 ∈ A3T.table ∧ p.2 < 8 := by
  unfold A3T.pairs at hp
  rw [List.mem_flatMap] at hp
  obtain ⟨E, hE, hk⟩ := hp
  rw [List.mem_map] at hk
  obtain ⟨k, hk, rfl⟩ := hk
  refine ⟨hE, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  omega

theorem A3T.mem_pairs {E : A3T.Entry} {k : ℕ} (hE : E ∈ A3T.table) (hk : k < 8) :
    (E, k) ∈ A3T.pairs := by
  unfold A3T.pairs
  rw [List.mem_flatMap]
  refine ⟨E, hE, List.mem_map.mpr ⟨k, ?_, rfl⟩⟩
  interval_cases k <;> simp

/-- The robots seen from robot `i`, listed by index, are those listed by role. -/
theorem A3T.rel_perm {a b : ℕ} {s : A3T.St} {cfg : Fin 3 → (Fin a × Fin b) × Fin 1}
    (hpos : ∀ k, gAx (cfg k).1 = A3T.posS s k) (hcol : ∀ k, (cfg k).2 = A3T.colS s k) (i : Fin 3) :
    ((List.finRange 3).map (fun j => (gAx (cfg j).1 - gAx (cfg i).1, (cfg j).2))).Perm
      (A3T.relR s.e s.dn s.ph (A3T.role s.p i)) := by
  have : (List.finRange 3).map (fun j => (gAx (cfg j).1 - gAx (cfg i).1, (cfg j).2)) =
      ((List.finRange 3).map (A3T.role s.p)).map (fun q => (A3T.tA s.e s.dn (A3T.off s.ph q) -
        A3T.tA s.e s.dn (A3T.off s.ph (A3T.role s.p i)), A3T.colR s.ph q)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro j _
    rw [hpos, hpos, hcol]
    simp only [Function.comp_apply, A3T.posS, A3T.colS, add_sub_add_left_eq_sub]
  rw [this]
  exact (A3T.perm_roles s.p).map _

/-- **The match seen through any frame is the absolute match under the composed symmetry.** -/
theorem A3T.match_transfer {a b : ℕ} {s : A3T.St} {cfg : Fin 3 → (Fin a × Fin b) × Fin 1}
    (hpos : ∀ k, gAx (cfg k).1 = A3T.posS s k) (hcol : ∀ k, (cfg k).2 = A3T.colS s k)
    (adv : Fin 3 → GFrame) (i : Fin 3)
    (E : A3T.Entry) (hE : E ∈ A3T.table) (k : ℕ) (hk : k < 8) :
    A3T.matchL E k (A3T.cellOf (egoView a b 3 adv cfg i)) =
      (A3T.robB E (A3T.fc (adv i).turns.val (adv i).mirror k) (A3T.relR s.e s.dn s.ph (A3T.role s.p i)) &&
        (A3T.twalls s.e s.dn (A3T.off s.ph (A3T.role s.p i)) E
          (A3T.fc (adv i).turns.val (adv i).mirror k)).all (fun q => A3T.inTb a b s q.1 == q.2)) := by
  set k' := A3T.fc (adv i).turns.val (adv i).mirror k
  have hR := A3T.rel_perm hpos hcol i
  rw [A3T.matchL_congr E hE k k' _
    (fun Δ => (A3T.inTb a b s (A3T.off s.ph (A3T.role s.p i) + A3T.tA s.e s.dn Δ),
      A3T.cnt (((A3T.relR s.e s.dn s.ph (A3T.role s.p i)).filter (fun r => r.1 = Δ)).map Prod.snd)))]
  · rw [A3T.matchL_abs]
    congr 1
    unfold A3T.wallB A3T.twalls
    rw [List.all_map]
    rfl
  · intro δ hδ
    rw [A3T.cell_view adv cfg i _ (by rw [A3T.mNorm_symm]; exact hδ), A3T.bwd_symm _ _ hk,
      A3T.cnt_perm hR, hpos]
    congr 1
    simp only [A3T.inTb, A3T.posS, A3T.tA_add, A3T.tA_tA, add_assoc]
    rfl

theorem A3T.getD_tA (e dn : Bool) (o : ℤ × ℤ) (dir : Option (ℤ × ℤ)) (k : ℕ) :
    A3T.tA e dn (o + (dir.map (fun d => A3T.tA e dn (A3T.symm k d))).getD 0) =
      A3T.tA e dn o + (dir.map (A3T.symm k)).getD 0 := by
  cases dir with
  | none => simp only [Option.map_none, Option.getD_none, add_zero]
  | some d => simp only [Option.map_some, Option.getD_some, A3T.tA_add, A3T.tA_tA]

/-- **One robot in one round**: its new node is that of the next state, whatever its frame. -/
theorem A3T.snake_robot {a b : ℕ} {s : A3T.St} {cfg : Fin 3 → (Fin a × Fin b) × Fin 1}
    (hinv : A3T.Inv a b s)
    (hpos : ∀ k, gAx (cfg k).1 = A3T.posS s k) (hcol : ∀ k, (cfg k).2 = A3T.colS s k)
    (adv : Fin 3 → GFrame) (i : Fin 3) :
    (A3T.snake (egoView a b 3 adv cfg i)).1 = A3T.colS (A3T.nxt a b s) i ∧
    gAx ((egoSystem a b 3 (Fin 1) 3).move adv cfg i (A3T.snake (egoView a b 3 adv cfg i)).2) =
      A3T.posS (A3T.nxt a b s) i := by
  refine ⟨Subsingleton.elim _ _, ?_⟩
  set v := egoView a b 3 adv cfg i with hv
  set t := (adv i).turns.val with ht
  set m := (adv i).mirror with hmir
  have htl : t < 4 := (adv i).turns.isLt
  have hm : ∀ p ∈ A3T.pairs, A3T.matchL p.1 p.2 (A3T.cellOf v) = true →
      A3T.role s.p i = A3T.enRole a b s ∧
      A3T.posS s i + ((p.1.dir.map (A3T.symm (A3T.fc t m p.2))).getD 0) =
        A3T.posS (A3T.nxt a b s) i := by
    intro p hp hmat
    obtain ⟨hE, hk⟩ := A3T.pairs_mem hp
    rw [A3T.match_transfer hpos hcol adv i p.1 hE p.2 hk, Bool.and_eq_true, List.all_eq_true] at hmat
    obtain ⟨hrob, hwall⟩ := hmat
    have hspec := A3T.spec_complete s.e s.dn s.ph (A3T.ph_mem _) (A3T.role s.p i) (A3T.role_mem _)
      p.1 hE _ (A3T.mem_syms (A3T.fc_lt t htl m p.2 hk)) hrob
    have := A3T.spec_ok1 hinv (A3T.role s.p i) _ hspec (fun q hq => by simpa using hwall q hq)
    rw [A3T.idxOf_role] at this
    obtain ⟨h1, h3⟩ := this
    refine ⟨h1, ?_⟩
    rw [← h3]
    simp only [A3T.tdir, A3T.posS, add_assoc, A3T.getD_tA]
  by_cases hen : A3T.role s.p i = A3T.enRole a b s
  · obtain ⟨w, hw, hwall⟩ := A3T.spec_ok2 hinv
    rw [← hen] at hw
    obtain ⟨E0, hE0, k0, hk0, hrob0, heq0⟩ :=
      A3T.spec_sound s.e s.dn s.ph (A3T.ph_mem _) (A3T.role s.p i) (A3T.role_mem _) w hw
    obtain ⟨kl, hkl, hfk⟩ := A3T.fc_surj t htl m k0 hk0
    have hmatch0 : A3T.matchL E0 kl (A3T.cellOf v) = true := by
      rw [A3T.match_transfer hpos hcol adv i E0 hE0 kl hkl, ← ht, ← hmir, hfk, hrob0, Bool.true_and,
        List.all_eq_true]
      intro q hq
      rw [show A3T.twalls s.e s.dn (A3T.off s.ph (A3T.role s.p i)) E0 k0 = w.1 by rw [← heq0]] at hq
      simp [hwall q hq]
    have hp0 := hm _ (A3T.mem_pairs hE0 hkl) hmatch0
    set o : Fin 1 × RobotAct (ℤ × ℤ) :=
      (0, if A3T.posS (A3T.nxt a b s) i = A3T.posS s i then .stay
        else .step ((adv i).fwd (A3T.posS (A3T.nxt a b s) i - A3T.posS s i))) with ho
    have hsn : A3T.snake v = o := by
      apply A3T.snake_eq v o _ ⟨_, A3T.mem_pairs hE0 hkl, hmatch0⟩
      intro p hp hmat
      obtain ⟨-, hps⟩ := hm p hp hmat
      obtain ⟨hE, hk2⟩ := A3T.pairs_mem hp
      unfold A3T.outOf
      rw [ho]
      refine Prod.ext (Subsingleton.elim _ _) ?_
      dsimp only
      cases hd : p.1.dir with
      | none =>
        rw [hd] at hps
        simp only [Option.map_none, Option.getD_none, add_zero] at hps
        rw [ite_eq_left hps.symm]
      | some d =>
        rw [hd] at hps
        simp only [Option.map_some, Option.getD_some] at hps
        have hn : mNorm (A3T.symm (A3T.fc t m p.2) d) = 1 := by
          rw [A3T.mNorm_symm]; exact A3T.table_dirs _ hE d hd
        have hne : A3T.posS (A3T.nxt a b s) i ≠ A3T.posS s i := by
          intro h; rw [h] at hps
          have : A3T.symm (A3T.fc t m p.2) d = 0 := by
            have := congrArg (fun z => z - A3T.posS s i) hps
            simpa using this
          rw [this] at hn; simp [mNorm] at hn
        rw [ite_eq_right hne, ← hps, add_sub_cancel_left, ht, hmir, ← A3T.bwd_symm _ _ hk2,
          GFrame.fwd_bwd]
    rw [hsn]
    by_cases hst : A3T.posS (A3T.nxt a b s) i = A3T.posS s i
    · simp only [ho, ite_eq_left hst]
      show gAx (cfg i).1 = _
      rw [hpos, hst]
    · simp only [ho, ite_eq_right hst]
      set D := A3T.posS (A3T.nxt a b s) i - A3T.posS s i with hD
      have hnD : mNorm D = 1 := by
        cases hd : E0.dir with
        | none =>
          rw [hd] at hp0
          simp only [Option.map_none, Option.getD_none, add_zero] at hp0
          exact absurd hp0.2.symm hst
        | some d =>
          rw [hd] at hp0
          simp only [Option.map_some, Option.getD_some] at hp0
          rw [hD, ← hp0.2, add_sub_cancel_left, A3T.mNorm_symm]
          exact A3T.table_dirs _ hE0 d hd
      have hin := A3T.posS_inG (A3T.inv_nxt hinv) i
      have hw0 : gAx (A3T.nodeAt _ hin) - gAx (cfg i).1 = D := by rw [A3T.gAx_nodeAt, hpos]
      have hex : ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (cfg i).1) = 1 ∧
          (adv i).fwd (gAx w - gAx (cfg i).1) = (adv i).fwd D :=
        ⟨_, by rw [hw0]; exact hnD, by rw [hw0]⟩
      show gAx (dite _ _ _) = _
      rw [dite_eq_left hex]
      have hs := (Classical.choose_spec hex).2
      have h' : gAx (Classical.choose hex) - gAx (cfg i).1 = D := GFrame.fwd_injective _ hs
      have h'' : gAx (Classical.choose hex) = D + gAx (cfg i).1 := eq_add_of_sub_eq h'
      rw [h'', hD, hpos, sub_add_cancel]
  · have hnone : ∀ p ∈ A3T.pairs, A3T.matchL p.1 p.2 (A3T.cellOf v) = false := by
      intro p hp
      cases h : A3T.matchL p.1 p.2 (A3T.cellOf v)
      · rfl
      · exact absurd (hm p hp h).1 hen
    rw [A3T.snake_none v hnone, A3T.nxt_other a b s i hen]
    show gAx (cfg i).1 = _
    exact hpos i

/-- A configuration realises a state of the tour. -/
def A3T.Real (a b : ℕ) (s : A3T.St) (c : Configuration (egoSystem a b 3 (Fin 1) 3) (Fin 1)) : Prop :=
  A3T.Inv a b s ∧ ∀ i, gAx (c i).1.1 = A3T.posS s i ∧ (c i).1.2 = A3T.colS s i

theorem A3T.en_iff (a b : ℕ) (s : A3T.St) (j : Fin 3) :
    A3T.role s.p j = A3T.enRole a b s ↔ j = A3T.en a b s := by
  constructor
  · intro h; rw [A3T.en, ← h, A3T.idxOf_role]
  · intro h; rw [h, A3T.en, A3T.role_idxOf']

/-- **One round**: the configuration follows the tour through the unique enabled robot, under
any frames. -/
theorem A3T.round {a b : ℕ} {s : A3T.St} (d0 : Fin 1)
    (c : Configuration (egoSystem a b 3 (Fin 1) 3) (Fin 1))
    (hR : A3T.Real a b s c) (act : Set (Fin 3)) (adv : Fin 3 → GFrame) :
    (A3T.en a b s ∈ act → A3T.Real a b (A3T.nxt a b s)
      (step (egoSystem a b 3 (Fin 1) 3)
        { init := (0 : Fin 1), initLight := d0, compute := fun _ v => (0, A3T.snake v) } act adv c)) ∧
    (A3T.en a b s ∉ act →
      step (egoSystem a b 3 (Fin 1) 3)
        { init := (0 : Fin 1), initLight := d0, compute := fun _ v => (0, A3T.snake v) } act adv c = c) := by
  obtain ⟨hinv, hc⟩ := hR
  have hpos : ∀ k, gAx (c k).1.1 = A3T.posS s k := fun k => (hc k).1
  have hcol : ∀ k, (c k).1.2 = A3T.colS s k := fun k => (hc k).2
  have key := fun j => A3T.snake_robot (cfg := fun k => (c k).1) hinv hpos hcol adv j
  constructor
  · intro hen
    refine ⟨A3T.inv_nxt hinv, fun j => ?_⟩
    by_cases hj : j ∈ act
    · simp only [step, hj, ↓reduceIte]
      exact ⟨(key j).2, (key j).1⟩
    · simp only [step, hj, ↓reduceIte]
      have hne : A3T.role s.p j ≠ A3T.enRole a b s := fun h => by
        rw [(A3T.en_iff a b s j).1 h] at hj; exact hj hen
      rw [A3T.nxt_other a b s j hne]
      exact ⟨(hc j).1, Subsingleton.elim (α := Fin 1) _ _⟩
  · intro hen
    funext j
    by_cases hj : j ∈ act
    · have hne : A3T.role s.p j ≠ A3T.enRole a b s := by
        exact fun h => hen ((A3T.en_iff a b s j).1 h ▸ hj)
      have h1 := A3T.nxt_other a b s j hne
      simp only [step, hj, ↓reduceIte]
      refine Prod.ext (Prod.ext ?_ (Subsingleton.elim (α := Fin 1) _ _)) (Subsingleton.elim _ _)
      apply gAx_injective
      have := (key j).2
      rw [h1, ← hpos] at this
      exact this
    · simp only [step, hj, ↓reduceIte]

/-- **The fair run follows the tour**, under any frames. -/
theorem A3T.run {a b : ℕ} (d0 : Fin 1)
    (e : Execution (egoSystem a b 3 (Fin 1) 3)
      { init := (0 : Fin 1), initLight := d0, compute := fun _ v => (0, A3T.snake v) })
    (s0 : A3T.St) (h0 : A3T.Real a b s0 (e.conf 0)) (hfair : e.sched.Fair) :
    ∀ n, ∃ t ≥ n, A3T.Real a b ((A3T.nxt a b)^[n] s0) (e.conf t) := by
  intro n
  induction n with
  | zero => exact ⟨0, le_rfl, h0⟩
  | succ n ih =>
    obtain ⟨t, htn, hR⟩ := ih
    set s := (A3T.nxt a b)^[n] s0
    have hex : ∃ t', t ≤ t' ∧ A3T.en a b s ∈ e.sched t' := by
      obtain ⟨t', h1, h2⟩ := hfair (A3T.en a b s) t
      exact ⟨t', h1, h2⟩
    classical
    let t' := Nat.find hex
    have ht' : t ≤ t' ∧ A3T.en a b s ∈ e.sched t' := Nat.find_spec hex
    have hconst : ∀ m, t + m ≤ t' → e.conf (t + m) = e.conf t := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro hm
        have hlt : t + m < t' := by omega
        have hnot : A3T.en a b s ∉ e.sched (t + m) := by
          intro hin
          exact Nat.find_min hex hlt ⟨by omega, hin⟩
        have hRm : A3T.Real a b s (e.conf (t + m)) := by rw [ihm (by omega)]; exact hR
        rw [← ihm (by omega), ← add_assoc, e.step_eq]
        exact (A3T.round d0 _ hRm _ _).2 hnot
    have hRt' : A3T.Real a b s (e.conf t') := by
      have := hconst (t' - t) (by omega)
      rw [show t + (t' - t) = t' by omega] at this
      rw [this]; exact hR
    refine ⟨t' + 1, by omega, ?_⟩
    rw [Function.iterate_succ_apply', e.step_eq]
    exact (A3T.round d0 _ hRt' _ _).1 ht'.2

/-! ### The tour visits every node -/

/-- The state at the start of a row sweep: the leader two nodes from the wall behind. -/
def A3T.tst (a : ℕ) (y : ℤ) (e dn : Bool) (p : Fin 6) : A3T.St :=
  ⟨if e then 2 else (a : ℤ) - 3, y, e, dn, .C, p⟩

/-- The state at the end of a row sweep: the leader on the wall ahead. -/
def A3T.wst (a : ℕ) (y : ℤ) (e dn : Bool) (p : Fin 6) : A3T.St :=
  ⟨if e then (a : ℤ) - 1 else 0, y, e, dn, .C, p⟩

/-- Some robot stands on `v` at some later state. -/
def A3T.Visits (a b : ℕ) (s : A3T.St) (v : ℤ × ℤ) : Prop :=
  ∃ n i, A3T.posS ((A3T.nxt a b)^[n] s) i = v

theorem A3T.visits_of_iterate {a b : ℕ} {s : A3T.St} {v : ℤ × ℤ} (m : ℕ)
    (h : A3T.Visits a b ((A3T.nxt a b)^[m] s) v) : A3T.Visits a b s v := by
  obtain ⟨n, i, hi⟩ := h
  exact ⟨n + m, i, by rw [Function.iterate_add_apply]; exact hi⟩

theorem A3T.step3 (a b : ℕ) (x y : ℤ) (e dn : Bool) (p : Fin 6)
    (h : A3T.inTb a b ⟨x, y, e, dn, .C, p⟩ (1, 0) = true) :
    (A3T.nxt a b)^[3] ⟨x, y, e, dn, .C, p⟩ = ⟨x + (if e then 1 else -1), y, e, dn, .C, p⟩ := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, A3T.nxt, h, ↓reduceIte]
  cases e <;> simp [A3T.tA]

theorem A3T.sweep (a b : ℕ) (y : ℤ) (e dn : Bool) (p : Fin 6) (hy : 0 ≤ y ∧ y < b) :
    ∀ k : ℕ, ∀ x : ℤ, 0 ≤ x → x < a → (if e then x + k < a else 0 ≤ x - k) →
      (A3T.nxt a b)^[3 * k] ⟨x, y, e, dn, .C, p⟩ =
        ⟨x + (if e then (k : ℤ) else -(k : ℤ)), y, e, dn, .C, p⟩ := by
  intro k
  induction k with
  | zero => intro x _ _ _; simp
  | succ k ih =>
    intro x h0 ha hk
    have hin : A3T.inTb a b ⟨x, y, e, dn, .C, p⟩ (1, 0) = true := by
      rw [A3T.inTb_iff]; cases e <;> simp at hk ⊢ <;> omega
    rw [show 3 * (k + 1) = 3 * k + 3 by ring, Function.iterate_add_apply, A3T.step3 a b x y e dn p hin,
      ih]
    · congr 1; cases e <;> simp <;> ring
    · cases e <;> simp at hk ⊢ <;> omega
    · cases e <;> simp at hk ⊢ <;> omega
    · cases e <;> simp at hk ⊢ <;> omega

theorem A3T.posS_L (x y : ℤ) (e dn : Bool) (p : Fin 6) :
    A3T.posS ⟨x, y, e, dn, .C, p⟩ (A3T.idxOf p .L) = (x, y) := by
  simp only [A3T.posS, A3T.role_idxOf', A3T.off, A3T.base, A3T.tA]
  cases e <;> cases dn <;> simp

/-- The wall state at the end of a row. -/
theorem A3T.to_wall (a b : ℕ) (ha : 4 ≤ a) (y : ℤ) (e dn : Bool) (p : Fin 6) (hy : 0 ≤ y ∧ y < b) :
    (A3T.nxt a b)^[3 * (a - 3)] (A3T.tst a y e dn p) = A3T.wst a y e dn p := by
  unfold A3T.tst A3T.wst
  rw [A3T.sweep a b y e dn p hy (a - 3)]
  · congr 1; cases e <;> simp <;> omega
  · cases e <;> simp <;> omega
  · cases e <;> simp <;> omega
  · cases e <;> simp <;> omega

/-- The turns at the wall: Fig. 22, the seven-move turn on a boundary row, the reversal. -/
theorem A3T.turn (a b : ℕ) (ha : 4 ≤ a) (y : ℤ) (e dn : Bool) (p : Fin 6) :
    (0 ≤ y + 2 * (if dn then -1 else 1) ∧ y + 2 * (if dn then -1 else 1) < b →
      0 ≤ y - (if dn then -1 else 1) ∧ y - (if dn then -1 else 1) < b →
      (A3T.nxt a b)^[3] (A3T.wst a y e dn p) =
        A3T.tst a (y + (if dn then -1 else 1)) (!e) dn (A3T.revP p)) ∧
    (0 ≤ y + 2 * (if dn then -1 else 1) ∧ y + 2 * (if dn then -1 else 1) < b →
      ¬ (0 ≤ y - (if dn then -1 else 1) ∧ y - (if dn then -1 else 1) < b) →
      (A3T.nxt a b)^[7] (A3T.wst a y e dn p) =
        A3T.tst a (y + (if dn then -1 else 1)) (!e) dn (A3T.yP p)) ∧
    (¬ (0 ≤ y + 2 * (if dn then -1 else 1) ∧ y + 2 * (if dn then -1 else 1) < b) →
      (A3T.nxt a b)^[3] (A3T.wst a y e dn p) =
        A3T.tst a (y + (if dn then -1 else 1)) (!e) (!dn) (A3T.revP p)) := by
  unfold A3T.wst
  have h1 : A3T.inTb a b ⟨if e then (a : ℤ) - 1 else 0, y, e, dn, .C, p⟩ (1, 0) = false := by
    rw [A3T.inTb_false, A3T.inTb_iff]; cases e <;> simp <;> omega
  refine ⟨fun hy2 hy3 => ?_, fun hy2 hy3 => ?_, fun hy2 => ?_⟩
  · have h2 : A3T.inTb a b ⟨if e then (a : ℤ) - 1 else 0, y, e, dn, .C, p⟩ (0, 2) = true := by
      rw [A3T.inTb_iff]; cases e <;> cases dn <;> simp at hy2 ⊢ <;> omega
    have h3 : A3T.inTb a b ⟨if e then (a : ℤ) - 1 else 0, y, e, dn, .C, p⟩ (0, -1) = true := by
      rw [A3T.inTb_iff]; cases e <;> cases dn <;> simp at hy3 ⊢ <;> omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    simp only [A3T.nxt, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
    simp only [A3T.tst]
    cases e <;> cases dn <;> simp [A3T.tA] <;> omega
  · have h2 : A3T.inTb a b ⟨if e then (a : ℤ) - 1 else 0, y, e, dn, .C, p⟩ (0, 2) = true := by
      rw [A3T.inTb_iff]; cases e <;> cases dn <;> simp at hy2 ⊢ <;> omega
    have h3 : A3T.inTb a b ⟨if e then (a : ℤ) - 1 else 0, y, e, dn, .C, p⟩ (0, -1) = false := by
      rw [A3T.inTb_false, A3T.inTb_iff]; cases e <;> cases dn <;> simp at hy3 ⊢ <;> omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    simp only [A3T.nxt, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
    simp only [A3T.tst]
    cases e <;> cases dn <;> simp [A3T.tA] <;> omega
  · have h2 : A3T.inTb a b ⟨if e then (a : ℤ) - 1 else 0, y, e, dn, .C, p⟩ (0, 2) = false := by
      rw [A3T.inTb_false, A3T.inTb_iff]; cases e <;> cases dn <;> simp at hy2 ⊢ <;> omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    simp only [A3T.nxt, h1, h2, Bool.false_eq_true, ↓reduceIte]
    simp only [A3T.tst]
    cases e <;> cases dn <;> simp [A3T.tA] <;> omega

theorem A3T.turn_tst (a b : ℕ) (ha : 4 ≤ a) (y : ℤ) (e dn : Bool) (p : Fin 6) :
    ∃ m : ℕ, ∃ p' : Fin 6, (A3T.nxt a b)^[m] (A3T.wst a y e dn p) =
      A3T.tst a (y + (if dn then -1 else 1)) (!e)
        (if 0 ≤ y + 2 * (if dn then -1 else 1) ∧ y + 2 * (if dn then -1 else 1) < b then dn else !dn)
        p' := by
  obtain ⟨T1, T2, T3⟩ := A3T.turn a b ha y e dn p
  by_cases h : 0 ≤ y + 2 * (if dn then -1 else 1) ∧ y + 2 * (if dn then -1 else 1) < b
  · rw [if_pos h]
    by_cases h' : 0 ≤ y - (if dn then -1 else 1) ∧ y - (if dn then -1 else 1) < b
    · exact ⟨3, _, T1 h h'⟩
    · exact ⟨7, _, T2 h h'⟩
  · rw [if_neg h]; exact ⟨3, _, T3 h⟩

theorem A3T.turn_tst' (a b : ℕ) (ha : 4 ≤ a) (y : ℤ) (e dn : Bool) (p : Fin 6) :
    ∃ m : ℕ, ∃ dn' : Bool, ∃ p' : Fin 6, (A3T.nxt a b)^[m] (A3T.wst a y e dn p) =
      A3T.tst a (y + (if dn then -1 else 1)) (!e) dn' p' := by
  obtain ⟨m, p', h⟩ := A3T.turn_tst a b ha y e dn p
  exact ⟨m, _, p', h⟩

/-- During the turn the two nodes of the new row next to the wall are occupied. -/
theorem A3T.turn_visits (a b : ℕ) (ha : 4 ≤ a) (y : ℤ) (e dn : Bool) (p : Fin 6) (vx : ℤ)
    (hvx : vx = (if e then (a : ℤ) - 2 else 1) ∨ vx = (if e then (a : ℤ) - 1 else 0)) :
    A3T.Visits a b (A3T.wst a y e dn p) (vx, y + (if dn then -1 else 1)) := by
  unfold A3T.wst
  have h1 : A3T.inTb a b ⟨if e then (a : ℤ) - 1 else 0, y, e, dn, .C, p⟩ (1, 0) = false := by
    rw [A3T.inTb_false, A3T.inTb_iff]; cases e <;> simp <;> omega
  rcases hvx with rfl | rfl
  · refine ⟨0, A3T.idxOf p .P, ?_⟩
    simp only [Function.iterate_zero_apply, A3T.posS, A3T.role_idxOf', A3T.off, A3T.base]
    cases e <;> cases dn <;> simp [A3T.tA] <;> omega
  · by_cases h2 : A3T.inTb a b ⟨if e then (a : ℤ) - 1 else 0, y, e, dn, .C, p⟩ (0, 2) = true
    · by_cases h3 : A3T.inTb a b ⟨if e then (a : ℤ) - 1 else 0, y, e, dn, .C, p⟩ (0, -1) = true
      · refine ⟨2, A3T.idxOf p .L, ?_⟩
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, A3T.nxt, h1, h2, h3,
          Bool.false_eq_true, ↓reduceIte, A3T.posS, A3T.role_idxOf', A3T.off, A3T.base]
        cases e <;> cases dn <;> simp [A3T.tA] <;> omega
      · simp only [Bool.not_eq_true] at h3
        refine ⟨1, A3T.idxOf p .P, ?_⟩
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, A3T.nxt, h1, h2, h3,
          Bool.false_eq_true, ↓reduceIte, A3T.posS, A3T.role_idxOf', A3T.off, A3T.base]
        cases e <;> cases dn <;> simp [A3T.tA] <;> omega
    · simp only [Bool.not_eq_true] at h2
      refine ⟨1, A3T.idxOf p .L, ?_⟩
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, A3T.nxt, h1, h2,
        Bool.false_eq_true, ↓reduceIte, A3T.posS, A3T.role_idxOf', A3T.off, A3T.base]
      cases e <;> cases dn <;> simp [A3T.tA] <;> omega

/-- From the wall state of a row, every node of the next row is occupied. -/
theorem A3T.row_visits (a b : ℕ) (ha : 4 ≤ a) (y : ℤ) (e dn : Bool) (p : Fin 6)
    (hy : 0 ≤ y + (if dn then -1 else 1) ∧ y + (if dn then -1 else 1) < b)
    (vx : ℤ) (hvx : 0 ≤ vx ∧ vx < a) :
    A3T.Visits a b (A3T.wst a y e dn p) (vx, y + (if dn then -1 else 1)) := by
  by_cases hw : vx = (if e then (a : ℤ) - 2 else 1) ∨ vx = (if e then (a : ℤ) - 1 else 0)
  · exact A3T.turn_visits a b ha y e dn p vx hw
  obtain ⟨m, dn', p', hm⟩ := A3T.turn_tst' a b ha y e dn p
  apply A3T.visits_of_iterate m
  rw [hm]
  cases e
  · have ht : A3T.tst a (y + (if dn then -1 else 1)) (!false) dn' p' =
        ⟨2, y + (if dn then -1 else 1), true, dn', .C, p'⟩ := by simp [A3T.tst]
    rw [ht]
    simp only [Bool.false_eq_true, ↓reduceIte] at hw
    refine ⟨3 * (vx - 2).toNat, A3T.idxOf p' .L, ?_⟩
    rw [A3T.sweep a b _ true dn' p' hy _ _ (by omega) (by omega) (by simp; omega), A3T.posS_L]
    simp; omega
  · have ht : A3T.tst a (y + (if dn then -1 else 1)) (!true) dn' p' =
        ⟨(a : ℤ) - 3, y + (if dn then -1 else 1), false, dn', .C, p'⟩ := by simp [A3T.tst]
    rw [ht]
    simp only [↓reduceIte] at hw
    refine ⟨3 * ((a : ℤ) - 3 - vx).toNat, A3T.idxOf p' .L, ?_⟩
    rw [A3T.sweep a b _ false dn' p' hy _ _ (by omega) (by omega) (by simp; omega), A3T.posS_L]
    simp; omega

theorem A3T.next_W (a b : ℕ) (ha : 4 ≤ a) (y : ℤ) (e dn : Bool) (p : Fin 6)
    (hy : 0 ≤ y + (if dn then -1 else 1) ∧ y + (if dn then -1 else 1) < b) :
    ∃ n ≥ 1, ∃ p' : Fin 6, (A3T.nxt a b)^[n] (A3T.wst a y e dn p) =
      A3T.wst a (y + (if dn then -1 else 1)) (!e)
        (if 0 ≤ y + 2 * (if dn then -1 else 1) ∧ y + 2 * (if dn then -1 else 1) < b then dn else !dn)
        p' := by
  obtain ⟨m, p', hm⟩ := A3T.turn_tst a b ha y e dn p
  refine ⟨3 * (a - 3) + m, by omega, p', ?_⟩
  rw [Function.iterate_add_apply, hm, A3T.to_wall a b ha _ _ _ _ hy]

/-- The leader's row and the followers' row are rows of the grid. -/
def A3T.J (b : ℕ) (y : ℤ) (dn : Bool) : Prop :=
  0 ≤ y ∧ y < b ∧ 0 ≤ y + (if dn then -1 else 1) ∧ y + (if dn then -1 else 1) < b

/-- The number of row changes before the leader sweeps the row `vy`. -/
def A3T.mu (b : ℕ) (vy y : ℤ) (dn : Bool) : ℕ :=
  if dn then (if vy ≤ y then (y - vy).toNat else (y + vy).toNat)
  else (if y ≤ vy then (vy - y).toNat else ((b : ℤ) - 1 - y + ((b : ℤ) - 1 - vy)).toNat)

theorem A3T.J_next (b : ℕ) (y : ℤ) (dn : Bool) (hy : A3T.J b y dn) :
    A3T.J b (y + (if dn then -1 else 1))
      (if 0 ≤ y + 2 * (if dn then -1 else 1) ∧ y + 2 * (if dn then -1 else 1) < b then dn else !dn) := by
  by_cases h : 0 ≤ y + 2 * (if dn then -1 else 1) ∧ y + 2 * (if dn then -1 else 1) < b
  · rw [if_pos h]; unfold A3T.J at hy ⊢; cases dn <;> simp at hy h ⊢ <;> omega
  · rw [if_neg h]; unfold A3T.J at hy ⊢; cases dn <;> simp at hy h ⊢ <;> omega

theorem A3T.mu_next (b : ℕ) (vy y : ℤ) (dn : Bool) (n : ℕ) (hvy : 0 ≤ vy ∧ vy < b)
    (hy : A3T.J b y dn) (hmu : A3T.mu b vy y dn = n + 1) :
    A3T.mu b vy (y + (if dn then -1 else 1))
      (if 0 ≤ y + 2 * (if dn then -1 else 1) ∧ y + 2 * (if dn then -1 else 1) < b then dn else !dn) = n := by
  by_cases h : 0 ≤ y + 2 * (if dn then -1 else 1) ∧ y + 2 * (if dn then -1 else 1) < b
  · rw [if_pos h]; unfold A3T.mu at hmu ⊢; unfold A3T.J at hy
    cases dn <;> simp at hmu h hy ⊢ <;> split_ifs at hmu ⊢ <;> omega
  · rw [if_neg h]; unfold A3T.mu at hmu ⊢; unfold A3T.J at hy
    cases dn <;> simp at hmu h hy ⊢ <;> split_ifs at hmu ⊢ <;> omega

theorem A3T.mu_zero (b : ℕ) (vy y : ℤ) (dn : Bool) (hvy : 0 ≤ vy ∧ vy < b) (hy : A3T.J b y dn)
    (hmu : A3T.mu b vy y dn = 0) : y = vy := by
  unfold A3T.mu at hmu; unfold A3T.J at hy
  cases dn <;> simp at hmu hy <;> split_ifs at hmu <;> omega

theorem A3T.visits_all (a b : ℕ) (ha : 4 ≤ a) (vx vy : ℤ) (hvx : 0 ≤ vx ∧ vx < a)
    (hvy : 0 ≤ vy ∧ vy < b) :
    ∀ n : ℕ, ∀ y : ℤ, ∀ e dn : Bool, ∀ p : Fin 6, A3T.J b y dn → A3T.mu b vy y dn = n + 1 →
      A3T.Visits a b (A3T.wst a y e dn p) (vx, vy) := by
  intro n
  induction n with
  | zero =>
    intro y e dn p hy hmu
    have h := A3T.mu_zero b vy _ _ hvy (A3T.J_next b y dn hy) (A3T.mu_next b vy y dn 0 hvy hy hmu)
    rw [← h]
    exact A3T.row_visits a b ha y e dn p ⟨hy.2.2.1, hy.2.2.2⟩ vx hvx
  | succ n ih =>
    intro y e dn p hy hmu
    obtain ⟨m, -, p', hm⟩ := A3T.next_W a b ha y e dn p ⟨hy.2.2.1, hy.2.2.2⟩
    apply A3T.visits_of_iterate m
    rw [hm]
    exact ih _ _ _ _ (A3T.J_next b y dn hy) (A3T.mu_next b vy y dn (n + 1) hvy hy hmu)

/-- The start of the tour: leader at `(2, 0)`, sweeping row `0` eastwards, followers above. -/
def A3T.s0 (a : ℕ) : A3T.St := A3T.tst a 0 true false 0

theorem A3T.wst_recur (a b : ℕ) (ha : 4 ≤ a) (hb : 3 ≤ b) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ y e dn p, A3T.J b y dn ∧
      (A3T.nxt a b)^[n] (A3T.s0 a) = A3T.wst a y e dn p := by
  intro N
  induction N with
  | zero =>
    exact ⟨3 * (a - 3), Nat.zero_le _, 0, true, false, 0, by simp [A3T.J] <;> omega,
      A3T.to_wall a b ha 0 true false 0 ⟨le_rfl, by omega⟩⟩
  | succ N ih =>
    obtain ⟨n, hn, y, e, dn, p, hy, hs⟩ := ih
    obtain ⟨m, hm1, p', hm⟩ := A3T.next_W a b ha y e dn p ⟨hy.2.2.1, hy.2.2.2⟩
    refine ⟨m + n, by omega, _, !e, _, p', A3T.J_next b y dn hy, ?_⟩
    rw [Function.iterate_add_apply, hs, hm]

theorem A3T.coverage (a b : ℕ) (ha : 4 ≤ a) (hb : 3 ≤ b) (vx vy : ℤ) (hvx : 0 ≤ vx ∧ vx < a)
    (hvy : 0 ≤ vy ∧ vy < b) (N : ℕ) :
    ∃ n ≥ N, ∃ i, A3T.posS ((A3T.nxt a b)^[n] (A3T.s0 a)) i = (vx, vy) := by
  obtain ⟨n, hn, y, e, dn, p, hy, hs⟩ := A3T.wst_recur a b ha hb N
  by_cases h0 : A3T.mu b vy y dn = 0
  · have hyv := A3T.mu_zero b vy y dn hvy hy h0
    obtain ⟨m, -, p', hm⟩ := A3T.next_W a b ha y e dn p ⟨hy.2.2.1, hy.2.2.2⟩
    have hJ := A3T.J_next b y dn hy
    have hne : A3T.mu b vy (y + (if dn then -1 else 1))
        (if 0 ≤ y + 2 * (if dn then -1 else 1) ∧ y + 2 * (if dn then -1 else 1) < b then dn else !dn)
          ≠ 0 := by
      intro h
      have := A3T.mu_zero b vy _ _ hvy hJ h
      cases dn <;> simp at this <;> omega
    obtain ⟨k, i, hi⟩ := A3T.visits_all a b ha vx vy hvx hvy _ _ (!e) _ p' hJ
      (Nat.succ_pred_eq_of_ne_zero hne).symm
    refine ⟨k + (m + n), by omega, i, ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, hs, hm]; exact hi
  · obtain ⟨k, i, hi⟩ := A3T.visits_all a b ha vx vy hvx hvy (A3T.mu b vy y dn - 1) y e dn p hy
      (by omega)
    refine ⟨k + n, by omega, i, ?_⟩
    rw [Function.iterate_add_apply, hs]; exact hi

theorem A3T.inv_s0 (a b : ℕ) (ha : 4 ≤ a) (hb : 3 ≤ b) : A3T.Inv a b (A3T.s0 a) := by
  refine ⟨ha, hb, ?_, ?_, trivial⟩ <;>
    simp [A3T.s0, A3T.tst, A3T.inTb, A3T.InG, A3T.base, A3T.tA] <;> omega

/-- The designated placement: leader at `(2, 0)`, followers at `(1, 1)` and `(0, 1)`. -/
def A3T.startPos (a b : ℕ) (ha : 4 ≤ a) (hb : 3 ≤ b) (i : Fin 3) : Fin a × Fin b :=
  A3T.nodeAt (A3T.posS (A3T.s0 a) i) (A3T.posS_inG (A3T.inv_s0 a b ha hb) i)

/-- **A3 train**: rows of length `a ≥ 4`, at least three rows. -/
theorem a3Train (a b : ℕ) (ha : 4 ≤ a) (hb : 3 ≤ b) :
    ∃ (start : Fin 3 → Fin a × Fin b) (rule : HopView (ℤ × ℤ) (Fin 1) → Fin 1 × RobotAct (ℤ × ℤ)),
      ∀ e : Execution (egoSystem a b 3 (Fin 1) 3)
          { init := (0 : Fin 1), initLight := (0 : Fin 1), compute := fun _ v => (0, rule v) },
        e.conf 0 = (fun i => ((start i, (0 : Fin 1)), 0)) →
        e.sched.Fair → ∀ v T, ∃ t ≥ T, ∃ i, (e.conf t i).1.1 = v := by
  refine ⟨A3T.startPos a b ha hb, A3T.snake, ?_⟩
  intro e h0 hfair v T
  have hR0 : A3T.Real a b (A3T.s0 a) (e.conf 0) := by
    refine ⟨A3T.inv_s0 a b ha hb, fun i => ?_⟩
    rw [h0]
    exact ⟨A3T.gAx_nodeAt _ (A3T.posS_inG (A3T.inv_s0 a b ha hb) i), Subsingleton.elim (α := Fin 1) _ _⟩
  have hv := A3T.inG_gAx v
  obtain ⟨n, hn, i, hi⟩ := A3T.coverage a b ha hb (gAx v).1 (gAx v).2 ⟨hv.1, hv.2.1⟩
    ⟨hv.2.2.1, hv.2.2.2⟩ T
  obtain ⟨t, ht, hRt⟩ := A3T.run 0 e (A3T.s0 a) hR0 hfair n
  refine ⟨t, by omega, i, gAx_injective _ _ ?_⟩
  rw [(hRt.2 i).1, hi]

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi3
