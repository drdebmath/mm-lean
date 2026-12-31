module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.Certificate

@[expose] public section

/-!
# Bramas2026AsyncGrid §4.2, Theorem 5 without chirality, grids with both sides at least three

Subtask of hub task 765 (exploration-luminous / grid_async_perpetual_phi2). The statement is
`Explores` of `Certificate.lean` WITHOUT the hypothesis that the frames are oriented: the rule
must work under every one of the eight frames of the square, chosen per robot and per round
(chirality none, self-inconsistent; audit #241).

| source | Lean | status |
|---|---|---|
| Thm 5 (A2: 3 robots, 2 colours, `φ = 2`, no chirality), grids with both sides ≥ 3, per-grid certificate | `a2FreeWide` | PROVED (witness: see below) |
| the rule: 11 local patterns, matched under all eight symmetries of the square | `A2F.table`, `A2F.snake` | definition |
| what a robot reads through any frame, rotation or reflection | `A2F.cell_view`, `A2F.match_transfer`, `A2F.bwd_symm` | PROVED |
| exactly one enabled robot; it moves as the tour says, the others keep light and node | `A2F.snake_robot`, `A2F.spec_complete`, `A2F.spec_sound`, `A2F.spec_ok1/2` | PROVED |
| one round under any set of activated robots and any frames | `A2F.round` | PROVED |
| every fair run follows the tour | `A2F.run` | PROVED |
| the tour revisits every node | `A2F.coverage` | PROVED |
| the paper's own rule set of A2 (Figs. 11–19: leader/follower out and back, sentinel, quarter turn, Fig. 16) | — | NOT FORMALISED (not needed, see below) |

**The witness is not the paper's A2**, but it has the paper's resources (3 robots, lights
`A, A, B`, 2 colours, visibility 2) and, like A2, assumes no chirality: the paper's figures are
not machine-readable, so the Lean witness is our own sequential algorithm in the paper's spirit
(the side of the next row is stored in the geometry, not in a colour).  A bent train: head `H`
(colour `A`) and middle `M` (`B`) on the row being swept, the side robot `R` (`A`) beside the
head on the next row.  Along the row: head, side robot, middle step forward (phases `C`, `S1`,
`S2`).  At the wall, if the row after the next one exists, the train turns onto the next row
(`U1`–`U3`: `R` up, `H` up turning `B`, `R` back, `M` up turning `A`; the old middle is the new
head); otherwise it reverses the sweep direction (`V1`–`V3`: `H` turns `B`, `R` back, `H` up,
`M` turns `A`; the old side robot is the new head and the train sweeps the last row with the side
robot on the row before it).  Every robot that moves either sees the other robots in a pattern
without symmetry or moves along the axis of the symmetry, or a wall in view breaks the symmetry;
`A2F.spec_complete` checks this for all eight symmetries.  The rows are swept back and forth
forever.  The rule was checked by a simulator on all grids `a × b` with `3 ≤ a, b ≤ 15`, for each
robot under each of the eight frames, before the formal proof.  The start: head at `(1, 0)`, side
robot at `(1, 1)`, middle at `(0, 0)` (lights `A, A, B` = `a2Lights`).

**Proof.**  As in `A2Wide.lean` (task 765's oriented certificate), with the four rotations
replaced by the eight symmetries (`A2F.symm`, `A2F.fc`) and the robot labels by a permutation of
the roles (`A2F.role`).  No FSYNC simulation is used.

Model notes (engine findings of task 240, cited): `async` is fair SSYNC (GR-async), so this
certifies fair SSYNC runs; towers never occur in the tour; the rule may depend on the grid (GR3),
but this one does not.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

open MobilityMatters.Common MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo

/-- A rule of the table, in the canonical frame. -/
structure A2F.Entry where
  self : Fin 2
  rob : List ((ℤ × ℤ) × Fin 2)
  walls : List ((ℤ × ℤ) × Bool)
  out : Fin 2
  dir : Option (ℤ × ℤ)

/-- The twelve nonzero offsets within distance two. -/
def A2F.ball : List (ℤ × ℤ) :=
  [(1,0),(-1,0),(0,1),(0,-1),(2,0),(-2,0),(0,2),(0,-2),(1,1),(1,-1),(-1,1),(-1,-1)]

/-- The eight symmetries of the square: `0`–`3` rotations, `4`–`7` reflections. -/
def A2F.symm (k : ℕ) (v : ℤ × ℤ) : ℤ × ℤ :=
  match k with
  | 0 => v
  | 1 => (-v.2, v.1)
  | 2 => (-v.1, -v.2)
  | 3 => (v.2, -v.1)
  | 4 => (v.1, -v.2)
  | 5 => (v.2, v.1)
  | 6 => (-v.1, v.2)
  | _ => (-v.2, -v.1)

/-- The table (`A = 0`, `B = 1`). -/
def A2F.table : List A2F.Entry :=
  [ ⟨0, [((-1,0),1),((0,1),0)], [((1,0),true)], 0, some (1,0)⟩,
    ⟨0, [((1,-1),0),((-1,-1),1)], [], 0, some (1,0)⟩,
    ⟨1, [((2,0),0)], [], 1, some (1,0)⟩,
    ⟨0, [((0,-1),0),((-1,-1),1)], [((1,0),false),((0,1),true)], 0, some (0,1)⟩,
    ⟨0, [((-1,0),1),((0,2),0)], [], 1, some (0,1)⟩,
    ⟨0, [((0,-1),1)], [((1,0),false)], 0, some (-1,0)⟩,
    ⟨1, [((1,1),1),((0,2),0)], [], 0, some (0,1)⟩,
    ⟨0, [((-1,0),1),((0,1),0)], [((1,0),false),((0,2),false)], 1, none⟩,
    ⟨0, [((0,-1),1),((-1,-1),1)], [((1,0),false)], 0, some (-1,0)⟩,
    ⟨1, [((-1,0),1),((-1,1),0)], [((1,0),false)], 1, some (0,1)⟩,
    ⟨1, [((1,1),1),((0,1),0)], [((-1,0),true)], 0, none⟩ ]

/-- Colour counts of a cell. -/
def A2F.cnt (l : List (Fin 2)) : ℕ × ℕ := (l.count 0, l.count 1)

/-- The robot part of a match: `R` lists every robot as (offset from me, colour). -/
def A2F.robB (E : A2F.Entry) (k : ℕ) (R : List ((ℤ × ℤ) × Fin 2)) : Bool :=
  (A2F.cnt ((R.filter (fun r => r.1 = 0)).map Prod.snd) == A2F.cnt [E.self]) &&
  A2F.ball.all (fun δ => A2F.cnt ((R.filter (fun r => r.1 = A2F.symm k δ)).map Prod.snd) ==
    A2F.cnt ((E.rob.filter (fun r => r.1 = δ)).map Prod.snd))

/-- The wall part of a match: `W Δ` says whether the node at offset `Δ` exists. -/
def A2F.wallB (E : A2F.Entry) (k : ℕ) (W : ℤ × ℤ → Bool) : Bool :=
  E.walls.all (fun w => W (A2F.symm k w.1) == w.2)

/-- The phases of the train. -/
inductive A2F.Ph
  | C | S1 | S2 | U1 | U2 | U3 | V1 | V2 | V3 deriving DecidableEq

/-- The roles: head, middle, side robot. -/
inductive A2F.Role
  | H | M | R deriving DecidableEq

/-- Train coordinates (along the heading, towards the next row) of each role. -/
def A2F.off : A2F.Ph → A2F.Role → ℤ × ℤ
  | .C, .H => (0, 0) | .C, .M => (-1, 0) | .C, .R => (0, 1)
  | .S1, .H => (1, 0) | .S1, .M => (-1, 0) | .S1, .R => (0, 1)
  | .S2, .H => (1, 0) | .S2, .M => (-1, 0) | .S2, .R => (1, 1)
  | .U1, .H => (0, 0) | .U1, .M => (-1, 0) | .U1, .R => (0, 2)
  | .U2, .H => (0, 1) | .U2, .M => (-1, 0) | .U2, .R => (0, 2)
  | .U3, .H => (0, 1) | .U3, .M => (-1, 0) | .U3, .R => (-1, 2)
  | .V1, .H => (0, 0) | .V1, .M => (-1, 0) | .V1, .R => (0, 1)
  | .V2, .H => (0, 0) | .V2, .M => (-1, 0) | .V2, .R => (-1, 1)
  | .V3, .H => (0, 1) | .V3, .M => (-1, 0) | .V3, .R => (-1, 1)

/-- The colours of the roles (no side bit: the colours do not depend on the orientation). -/
def A2F.colR : A2F.Ph → A2F.Role → Fin 2
  | _, .R => 0
  | .C, .H => 0 | .S1, .H => 0 | .S2, .H => 0 | .U1, .H => 0
  | _, _ => 1

/-- Train coordinates to displacements: `e` heading east, `dn` next row below. -/
def A2F.tA (e dn : Bool) (o : ℤ × ℤ) : ℤ × ℤ :=
  (if e then o.1 else -o.1, if dn then -o.2 else o.2)

/-- The six assignments of the roles to the robots. -/
def A2F.role (p : Fin 6) (i : Fin 3) : A2F.Role :=
  match p.val, i.val with
  | 0, 0 => .H | 0, 1 => .R | 0, _ => .M
  | 1, 0 => .H | 1, 1 => .M | 1, _ => .R
  | 2, 0 => .M | 2, 1 => .H | 2, _ => .R
  | 3, 0 => .M | 3, 1 => .R | 3, _ => .H
  | 4, 0 => .R | 4, 1 => .H | 4, _ => .M
  | _, 0 => .R | _, 1 => .M | _, _ => .H

/-- The robot with a role. -/
def A2F.idxOf (p : Fin 6) (r : A2F.Role) : Fin 3 :=
  if A2F.role p 0 = r then 0 else if A2F.role p 1 = r then 1 else 2

/-- The roles after a turn (the middle becomes the head) and after a reversal. -/
def A2F.tmap : A2F.Role → A2F.Role
  | .H => .M | .M => .H | .R => .R

def A2F.rmap : A2F.Role → A2F.Role
  | .H => .M | .M => .R | .R => .H

def A2F.turnP (p : Fin 6) : Fin 6 :=
  match p.val with
  | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | 4 => 5 | _ => 4

def A2F.revP (p : Fin 6) : Fin 6 :=
  match p.val with
  | 0 => 2 | 1 => 3 | 2 => 5 | 3 => 4 | 4 => 1 | _ => 0

theorem A2F.role_idxOf : ∀ p : Fin 6, ∀ r ∈ [A2F.Role.H, .M, .R], A2F.role p (A2F.idxOf p r) = r := by
  decide

theorem A2F.idxOf_role : ∀ p : Fin 6, ∀ i : Fin 3, A2F.idxOf p (A2F.role p i) = i := by
  decide

theorem A2F.role_turnP : ∀ p : Fin 6, ∀ i : Fin 3, A2F.role (A2F.turnP p) i = A2F.tmap (A2F.role p i) := by
  decide

theorem A2F.role_revP : ∀ p : Fin 6, ∀ i : Fin 3, A2F.role (A2F.revP p) i = A2F.rmap (A2F.role p i) := by
  decide

theorem A2F.perm_roles : ∀ p : Fin 6, ((List.finRange 3).map (A2F.role p)).Perm [A2F.Role.H, .M, .R] := by
  decide

theorem A2F.role_mem (r : A2F.Role) : r ∈ [A2F.Role.H, .M, .R] := by
  cases r <;> simp

theorem A2F.role_idxOf' (p : Fin 6) (r : A2F.Role) : A2F.role p (A2F.idxOf p r) = r :=
  A2F.role_idxOf p r (A2F.role_mem r)

/-- Offsets (from the robot with role `r`) and colours of all robots, by role. -/
def A2F.relR (e dn : Bool) (ph : A2F.Ph) (r : A2F.Role) : List ((ℤ × ℤ) × Fin 2) :=
  [A2F.Role.H, .M, .R].map (fun q => (A2F.tA e dn (A2F.off ph q) - A2F.tA e dn (A2F.off ph r), A2F.colR ph q))

/-- Wall requirements in train coordinates. -/
def A2F.twalls (e dn : Bool) (o : ℤ × ℤ) (E : A2F.Entry) (k : ℕ) : List ((ℤ × ℤ) × Bool) :=
  E.walls.map (fun w => (o + A2F.tA e dn (A2F.symm k w.1), w.2))

/-- The displacement in train coordinates. -/
def A2F.tdir (e dn : Bool) (E : A2F.Entry) (k : ℕ) : Option (ℤ × ℤ) :=
  E.dir.map (fun d => A2F.tA e dn (A2F.symm k d))

/-- What each role may do, in train coordinates: walls required, new colour, displacement. -/
def A2F.spec : A2F.Ph → A2F.Role → List (List ((ℤ × ℤ) × Bool) × Fin 2 × Option (ℤ × ℤ))
  | .C, .H => [([((1,0),false),((0,2),false)], 1, none), ([((1,0),true)], 0, some (1,0))]
  | .C, .R => [([((1,1),false),((0,2),true)], 0, some (0,1))]
  | .S1, .R => [([], 0, some (1,0))]
  | .S2, .M => [([], 1, some (1,0))]
  | .U1, .H => [([], 1, some (0,1))]
  | .U2, .R => [([((-1,2),false)], 0, some (1,0)), ([((1,2),false)], 0, some (-1,0))]
  | .U3, .M => [([], 0, some (0,1))]
  | .V1, .M => [([((-2,0),false)], 1, some (0,1))]
  | .V1, .R => [([((1,1),false)], 0, some (-1,0))]
  | .V2, .H => [([((1,0),false)], 1, some (0,1))]
  | .V2, .R => [([((-2,1),false)], 0, some (1,0))]
  | .V3, .H => [([((0,2),true)], 0, none)]
  | .V3, .M => [([((-2,0),true)], 0, none)]
  | _, _ => []

theorem A2F.spec_complete : ∀ e dn : Bool,
    ∀ ph ∈ [A2F.Ph.C, .S1, .S2, .U1, .U2, .U3, .V1, .V2, .V3], ∀ r ∈ [A2F.Role.H, .M, .R],
    ∀ E ∈ A2F.table, ∀ k ∈ [0, 1, 2, 3, 4, 5, 6, 7],
    A2F.robB E k (A2F.relR e dn ph r) = true →
    (A2F.twalls e dn (A2F.off ph r) E k, E.out, A2F.tdir e dn E k) ∈ A2F.spec ph r := by
  decide

theorem A2F.spec_sound : ∀ e dn : Bool,
    ∀ ph ∈ [A2F.Ph.C, .S1, .S2, .U1, .U2, .U3, .V1, .V2, .V3], ∀ r ∈ [A2F.Role.H, .M, .R],
    ∀ w ∈ A2F.spec ph r, ∃ E ∈ A2F.table, ∃ k < 8,
    A2F.robB E k (A2F.relR e dn ph r) = true ∧
    (A2F.twalls e dn (A2F.off ph r) E k, E.out, A2F.tdir e dn E k) = w := by
  decide

/-- Colour counts of a multiset. -/
def A2F.mcnt (m : Multiset (Fin 2)) : ℕ × ℕ := (m.count 0, m.count 1)

/-- What a view shows at a local offset: whether the node exists, the colour counts there. -/
noncomputable def A2F.cellOf (v : HopView (ℤ × ℤ) (Fin 2)) (δ : ℤ × ℤ) : Bool × (ℕ × ℕ) :=
  open Classical in (decide (δ ∈ v.visible), A2F.mcnt (v.colours δ))

/-- A full match of an entry, under the symmetry `k`, against local data `L`. -/
def A2F.matchL (E : A2F.Entry) (k : ℕ) (L : ℤ × ℤ → Bool × (ℕ × ℕ)) : Bool :=
  ((L 0).2 == A2F.cnt [E.self]) &&
  A2F.ball.all (fun δ => (L (A2F.symm k δ)).2 == A2F.cnt ((E.rob.filter (fun r => r.1 = δ)).map Prod.snd)) &&
  E.walls.all (fun w => (L (A2F.symm k w.1)).1 == w.2)

/-- All entries under all eight symmetries. -/
def A2F.pairs : List (A2F.Entry × ℕ) :=
  A2F.table.flatMap (fun E => [0, 1, 2, 3, 4, 5, 6, 7].map (fun k => (E, k)))

/-- The output of an entry under the symmetry `k`. -/
def A2F.outOf (p : A2F.Entry × ℕ) : Fin 2 × RobotAct (ℤ × ℤ) :=
  (p.1.out, match p.1.dir with | none => .stay | some d => .step (A2F.symm p.2 d))

/-- **The rule**: the first matching entry; otherwise keep the light and stay. -/
noncomputable def A2F.snake (v : HopView (ℤ × ℤ) (Fin 2)) : Fin 2 × RobotAct (ℤ × ℤ) :=
  match (A2F.pairs.filter (fun p => A2F.matchL p.1 p.2 (A2F.cellOf v))).head? with
  | some p => A2F.outOf p
  | none => (if 0 < (v.colours 0).count 1 then 1 else 0, .stay)

theorem A2F.snake_eq (v : HopView (ℤ × ℤ) (Fin 2)) (o : Fin 2 × RobotAct (ℤ × ℤ))
    (h1 : ∀ p ∈ A2F.pairs, A2F.matchL p.1 p.2 (A2F.cellOf v) = true → A2F.outOf p = o)
    (h2 : ∃ p ∈ A2F.pairs, A2F.matchL p.1 p.2 (A2F.cellOf v) = true) : A2F.snake v = o := by
  unfold A2F.snake
  obtain ⟨p, hp, hm⟩ := h2
  cases h : (A2F.pairs.filter (fun p => A2F.matchL p.1 p.2 (A2F.cellOf v))).head? with
  | none =>
    rw [List.head?_eq_none_iff, List.filter_eq_nil_iff] at h
    exact absurd hm (h p hp)
  | some q =>
    have hq := List.mem_of_mem_head? h
    rw [List.mem_filter] at hq
    exact h1 q hq.1 hq.2

theorem A2F.snake_none (v : HopView (ℤ × ℤ) (Fin 2))
    (h : ∀ p ∈ A2F.pairs, A2F.matchL p.1 p.2 (A2F.cellOf v) = false) :
    A2F.snake v = (if 0 < (v.colours 0).count 1 then 1 else 0, .stay) := by
  unfold A2F.snake
  have : A2F.pairs.filter (fun p => A2F.matchL p.1 p.2 (A2F.cellOf v)) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp; simp [h p hp]
  rw [this]; rfl

theorem A2F.matchL_abs (E : A2F.Entry) (k : ℕ) (W : ℤ × ℤ → Bool) (R : List ((ℤ × ℤ) × Fin 2)) :
    A2F.matchL E k (fun Δ => (W Δ, A2F.cnt ((R.filter (fun r => r.1 = Δ)).map Prod.snd))) =
      (A2F.robB E k R && A2F.wallB E k W) := rfl

/-! ### Symmetries and frames -/

/-- How a frame composes with a symmetry (`A2F.bwd_symm`). -/
def A2F.fc (t : ℕ) (m : Bool) (k : ℕ) : ℕ :=
  if m then ([[4,7,6,5,0,3,2,1],[5,4,7,6,1,0,3,2],[6,5,4,7,2,1,0,3],[7,6,5,4,3,2,1,0]].getD t []).getD k 0
  else ([[0,1,2,3,4,5,6,7],[3,0,1,2,7,4,5,6],[2,3,0,1,6,7,4,5],[1,2,3,0,5,6,7,4]].getD t []).getD k 0

theorem A2F.bwd_symm (f : GFrame) (k : ℕ) (hk : k < 8) (v : ℤ × ℤ) :
    f.bwd (A2F.symm k v) = A2F.symm (A2F.fc f.turns.val f.mirror k) v := by
  obtain ⟨⟨t, ht⟩, m⟩ := f
  obtain ⟨x, y⟩ := v
  simp only [GFrame.bwd]
  interval_cases t <;> cases m <;> interval_cases k <;>
    simp [A2F.symm, A2F.fc, qRotInv, qMirror]

theorem A2F.fc_surj : ∀ t < 4, ∀ m : Bool, ∀ k0 < 8, ∃ k < 8, A2F.fc t m k = k0 := by
  decide

theorem A2F.fc_lt : ∀ t < 4, ∀ m : Bool, ∀ k < 8, A2F.fc t m k < 8 := by
  decide

theorem A2F.mem_syms {k : ℕ} (hk : k < 8) : k ∈ [0, 1, 2, 3, 4, 5, 6, 7] := by
  interval_cases k <;> simp

theorem A2F.mNorm_symm (k : ℕ) (v : ℤ × ℤ) : mNorm (A2F.symm k v) = mNorm v := by
  obtain ⟨x, y⟩ := v
  unfold A2F.symm mNorm
  split <;> simp only [Int.natAbs_neg] <;> omega

theorem A2F.symm_zero (k : ℕ) : A2F.symm k 0 = 0 := by
  unfold A2F.symm
  split <;> simp

theorem A2F.table_norms : ∀ E ∈ A2F.table, ∀ w ∈ E.walls, mNorm w.1 ≤ 2 := by decide

theorem A2F.ball_norms : ∀ δ ∈ A2F.ball, mNorm δ ≤ 2 := by decide

theorem A2F.table_dirs : ∀ E ∈ A2F.table, ∀ d, E.dir = some d → mNorm d = 1 := by decide

theorem A2F.all_congr {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.all_cons]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Matching depends only on the cells within distance two. -/
theorem A2F.matchL_congr (E : A2F.Entry) (hE : E ∈ A2F.table) (k k' : ℕ)
    (L L' : ℤ × ℤ → Bool × (ℕ × ℕ))
    (h : ∀ δ, mNorm δ ≤ 2 → L (A2F.symm k δ) = L' (A2F.symm k' δ)) :
    A2F.matchL E k L = A2F.matchL E k' L' := by
  unfold A2F.matchL
  have h0 : L 0 = L' 0 := by
    have := h 0 (by decide); rwa [A2F.symm_zero, A2F.symm_zero] at this
  rw [h0, A2F.all_congr (l := A2F.ball)
      (g := fun δ => (L' (A2F.symm k' δ)).2 == A2F.cnt ((E.rob.filter (fun r => r.1 = δ)).map Prod.snd))
      (fun δ hδ => by rw [h δ (A2F.ball_norms δ hδ)]),
    A2F.all_congr (l := E.walls) (g := fun w => (L' (A2F.symm k' w.1)).1 == w.2)
      (fun w hw => by rw [h w.1 (A2F.table_norms E hE w hw)])]

theorem A2F.cnt_perm {R R' : List ((ℤ × ℤ) × Fin 2)} (h : R.Perm R') (P : (ℤ × ℤ) × Fin 2 → Bool) :
    A2F.cnt ((R.filter P).map Prod.snd) = A2F.cnt ((R'.filter P).map Prod.snd) := by
  have h' := (h.filter P).map Prod.snd
  simp only [A2F.cnt, h'.count_eq]

/-- A point of the plane is a node of the grid. -/
abbrev A2F.InG (a b : ℕ) (p : ℤ × ℤ) : Prop := 0 ≤ p.1 ∧ p.1 < a ∧ 0 ≤ p.2 ∧ p.2 < b

theorem A2F.inG_gAx {a b : ℕ} (w : Fin a × Fin b) : A2F.InG a b (gAx w) := by
  have := w.1.isLt; have := w.2.isLt
  simp only [A2F.InG, gAx]; omega

/-- The node at a point of the grid. -/
def A2F.nodeAt {a b : ℕ} (p : ℤ × ℤ) (h : A2F.InG a b p) : Fin a × Fin b :=
  (⟨p.1.toNat, by obtain ⟨h1, h2, -, -⟩ := h; omega⟩, ⟨p.2.toNat, by obtain ⟨-, -, h3, h4⟩ := h; omega⟩)

theorem A2F.gAx_nodeAt {a b : ℕ} (p : ℤ × ℤ) (h : A2F.InG a b p) : gAx (A2F.nodeAt p h) = p := by
  obtain ⟨x, y⟩ := p
  simp only [gAx, A2F.nodeAt, Prod.mk.injEq]
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  omega

theorem A2F.mNorm_bwd (f : GFrame) (v : ℤ × ℤ) : mNorm (f.bwd v) = mNorm v := by
  rw [← GFrame.mNorm_fwd f (f.bwd v), GFrame.fwd_bwd]

theorem A2F.fwd_eq_iff (f : GFrame) (x δ : ℤ × ℤ) : f.fwd x = δ ↔ x = f.bwd δ :=
  ⟨fun h => h ▸ (GFrame.bwd_fwd f x).symm, fun h => h ▸ GFrame.fwd_bwd f δ⟩

theorem A2F.mcnt_coe (l : List (Fin 2)) : A2F.mcnt (l : Multiset (Fin 2)) = A2F.cnt l := by
  simp [A2F.mcnt, A2F.cnt]

/-- **What a robot reads at a local offset**, in absolute terms. -/
theorem A2F.cell_view {a b : ℕ} (adv : Fin 3 → GFrame) (cfg : Fin 3 → (Fin a × Fin b) × Fin 2)
    (i : Fin 3) (δ : ℤ × ℤ) (hδ : mNorm δ ≤ 2) :
    A2F.cellOf (egoView a b 2 adv cfg i) δ =
      (decide (A2F.InG a b (gAx (cfg i).1 + (adv i).bwd δ)),
       A2F.cnt ((((List.finRange 3).map (fun k => (gAx (cfg k).1 - gAx (cfg i).1, (cfg k).2))).filter
          (fun r => r.1 = (adv i).bwd δ)).map Prod.snd)) := by
  unfold A2F.cellOf
  congr 1
  · rw [decide_eq_decide]
    simp only [egoView, Set.mem_ofPred_eq, A2F.fwd_eq_iff]
    constructor
    · rintro ⟨w, -, hw⟩
      rw [← hw, add_sub_cancel]; exact A2F.inG_gAx w
    · intro h
      refine ⟨A2F.nodeAt _ h, ?_, ?_⟩
      · rw [A2F.gAx_nodeAt, add_sub_cancel_left, A2F.mNorm_bwd]; exact hδ
      · rw [A2F.gAx_nodeAt, add_sub_cancel_left]
  · simp only [egoView]
    rw [Finset.filter_val, Finset.val_univ_fin, Multiset.filter_coe, Multiset.map_coe, A2F.mcnt_coe,
      List.filter_map, List.map_map]
    congr 2
    apply List.filter_congr
    intro j _
    simp only [Function.comp_apply, A2F.fwd_eq_iff, decide_eq_decide]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h, A2F.mNorm_bwd]; exact hδ, h⟩

/-! ### The train -/

/-- A state of the tour: head base `(x, y)`, heading east `e`, next row below `dn`, phase,
and the assignment of the roles to the robots. -/
structure A2F.St where
  x : ℤ
  y : ℤ
  e : Bool
  dn : Bool
  ph : A2F.Ph
  p : Fin 6

/-- The base point. -/
def A2F.base (s : A2F.St) : ℤ × ℤ := (s.x, s.y)

/-- The position of robot `i`. -/
def A2F.posS (s : A2F.St) (i : Fin 3) : ℤ × ℤ :=
  A2F.base s + A2F.tA s.e s.dn (A2F.off s.ph (A2F.role s.p i))

/-- The colour of robot `i`. -/
def A2F.colS (s : A2F.St) (i : Fin 3) : Fin 2 := A2F.colR s.ph (A2F.role s.p i)

/-- A node in train coordinates exists. -/
def A2F.inTb (a b : ℕ) (s : A2F.St) (o : ℤ × ℤ) : Bool :=
  decide (A2F.InG a b (A2F.base s + A2F.tA s.e s.dn o))

/-- The next state of the tour. -/
def A2F.nxt (a b : ℕ) (s : A2F.St) : A2F.St :=
  match s.ph with
  | .C => if A2F.inTb a b s (1, 0) then ⟨s.x, s.y, s.e, s.dn, .S1, s.p⟩
      else if A2F.inTb a b s (0, 2) then ⟨s.x, s.y, s.e, s.dn, .U1, s.p⟩
      else ⟨s.x, s.y, s.e, s.dn, .V1, s.p⟩
  | .S1 => ⟨s.x, s.y, s.e, s.dn, .S2, s.p⟩
  | .S2 => ⟨s.x + (A2F.tA s.e s.dn (1, 0)).1, s.y, s.e, s.dn, .C, s.p⟩
  | .U1 => ⟨s.x, s.y, s.e, s.dn, .U2, s.p⟩
  | .U2 => ⟨s.x, s.y, s.e, s.dn, .U3, s.p⟩
  | .U3 => ⟨s.x + (A2F.tA s.e s.dn (-1, 1)).1, s.y + (A2F.tA s.e s.dn (-1, 1)).2, !s.e, s.dn, .C,
      A2F.turnP s.p⟩
  | .V1 => ⟨s.x, s.y, s.e, s.dn, .V2, s.p⟩
  | .V2 => ⟨s.x, s.y, s.e, s.dn, .V3, s.p⟩
  | .V3 => ⟨s.x + (A2F.tA s.e s.dn (-1, 1)).1, s.y + (A2F.tA s.e s.dn (-1, 1)).2, !s.e, !s.dn, .C,
      A2F.revP s.p⟩

/-- The role of the unique enabled robot. -/
def A2F.enRole (a b : ℕ) (s : A2F.St) : A2F.Role :=
  match s.ph with
  | .C => if A2F.inTb a b s (1, 0) then .H else if A2F.inTb a b s (0, 2) then .R else .H
  | .S1 => .R
  | .S2 => .M
  | .U1 => .H
  | .U2 => .R
  | .U3 => .M
  | .V1 => .R
  | .V2 => .H
  | .V3 => .M

/-- The enabled robot. -/
def A2F.en (a b : ℕ) (s : A2F.St) : Fin 3 := A2F.idxOf s.p (A2F.enRole a b s)

/-- The invariant of the tour. -/
def A2F.Inv (a b : ℕ) (s : A2F.St) : Prop :=
  3 ≤ a ∧ 3 ≤ b ∧ A2F.inTb a b s (0, 0) = true ∧ A2F.inTb a b s (-1, 0) = true ∧
  A2F.inTb a b s (0, 1) = true ∧
  match s.ph with
  | .C => True
  | .S1 => A2F.inTb a b s (1, 0) = true
  | .S2 => A2F.inTb a b s (1, 0) = true
  | .U1 | .U2 | .U3 => A2F.inTb a b s (1, 0) = false ∧ A2F.inTb a b s (0, 2) = true
  | .V1 | .V2 | .V3 => A2F.inTb a b s (1, 0) = false ∧ A2F.inTb a b s (0, 2) = false

/-- Unfolding `inTb` with explicit orientation. -/
theorem A2F.inTb_iff (a b : ℕ) (s : A2F.St) (u v : ℤ) :
    A2F.inTb a b s (u, v) = true ↔
      0 ≤ s.x + (if s.e then u else -u) ∧ s.x + (if s.e then u else -u) < a ∧
      0 ≤ s.y + (if s.dn then -v else v) ∧ s.y + (if s.dn then -v else v) < b := by
  simp [A2F.inTb, A2F.InG, A2F.base, A2F.tA]

theorem A2F.inTb_false (a b : ℕ) (s : A2F.St) (u v : ℤ) :
    A2F.inTb a b s (u, v) = false ↔ ¬ A2F.inTb a b s (u, v) = true := by
  simp

theorem A2F.inT_mix {a b : ℕ} {s : A2F.St} {u1 v1 u2 v2 : ℤ} (h1 : A2F.inTb a b s (u1, v1) = true)
    (h2 : A2F.inTb a b s (u2, v2) = true) : A2F.inTb a b s (u1, v2) = true := by
  rw [A2F.inTb_iff] at *; omega

theorem A2F.inT_back2 {a b : ℕ} {s : A2F.St} (ha : 3 ≤ a) (h0 : A2F.inTb a b s (0, 0) = true)
    (h1 : A2F.inTb a b s (1, 0) = false) : A2F.inTb a b s (-2, 0) = true := by
  rw [A2F.inTb_false, A2F.inTb_iff] at h1; rw [A2F.inTb_iff] at *; split_ifs at * <;> omega

theorem A2F.inv_nxt {a b : ℕ} {s : A2F.St} (h : A2F.Inv a b s) : A2F.Inv a b (A2F.nxt a b s) := by
  obtain ⟨x, y, e, dn, ph, p⟩ := s
  obtain ⟨ha, hb, h0, h1, h01, hp⟩ := h
  cases ph <;> simp only [A2F.nxt]
  · by_cases n1 : A2F.inTb a b ⟨x, y, e, dn, .C, p⟩ (1, 0) = true
    · simp only [n1, ↓reduceIte]; exact ⟨ha, hb, h0, h1, h01, n1⟩
    · simp only [Bool.not_eq_true] at n1
      by_cases n2 : A2F.inTb a b ⟨x, y, e, dn, .C, p⟩ (0, 2) = true
      · simp only [n1, n2, ↓reduceIte, Bool.false_eq_true]; exact ⟨ha, hb, h0, h1, h01, n1, n2⟩
      · simp only [Bool.not_eq_true] at n2
        simp only [n1, n2, ↓reduceIte, Bool.false_eq_true]; exact ⟨ha, hb, h0, h1, h01, n1, n2⟩
  all_goals
    dsimp only at hp
    simp only [A2F.Inv, A2F.inTb_false, A2F.inTb_iff] at hp h0 h1 h01 ⊢
    cases e <;> cases dn <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      Bool.not_true, A2F.tA, and_true] at hp h0 h1 h01 ⊢ <;> omega

theorem A2F.posS_inG {a b : ℕ} {s : A2F.St} (h : A2F.Inv a b s) (i : Fin 3) :
    A2F.InG a b (A2F.posS s i) := by
  have key : ∀ r, A2F.inTb a b s (A2F.off s.ph r) = true := by
    obtain ⟨x, y, e, dn, ph, p⟩ := s
    obtain ⟨ha, hb, h0, h1, h01, hp⟩ := h
    dsimp only at hp
    intro r
    cases ph <;> dsimp only at hp <;> cases r <;>
      simp only [A2F.off, A2F.inTb_false, A2F.inTb_iff] at hp h0 h1 h01 ⊢ <;>
      cases e <;> cases dn <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp h0 h1 h01 ⊢ <;> omega
  unfold A2F.posS
  simpa only [A2F.inTb, decide_eq_true_eq] using key (A2F.role s.p i)

/-- Robots other than the enabled one keep their place and colour. -/
theorem A2F.nxt_other (a b : ℕ) (s : A2F.St) (j : Fin 3) (hj : A2F.role s.p j ≠ A2F.enRole a b s) :
    A2F.posS (A2F.nxt a b s) j = A2F.posS s j ∧ A2F.colS (A2F.nxt a b s) j = A2F.colS s j := by
  obtain ⟨x, y, e, dn, ph, p⟩ := s
  cases ph <;> simp only [A2F.nxt, A2F.enRole] at hj ⊢
  · split_ifs at hj ⊢ <;> simp only [A2F.posS, A2F.colS] <;>
      generalize A2F.role p j = r at hj ⊢ <;> cases r <;> simp_all [A2F.off, A2F.colR, A2F.base]
  all_goals simp only [A2F.posS, A2F.colS, A2F.role_turnP, A2F.role_revP]
  all_goals generalize A2F.role p j = r at hj ⊢
  all_goals cases r <;> cases e <;> cases dn <;>
    simp_all [A2F.base, A2F.tA, A2F.off, A2F.colR, A2F.tmap, A2F.rmap] <;> omega

/-- **The wall analysis**: which table outputs are possible, in train coordinates. -/
theorem A2F.spec_ok1 {a b : ℕ} {s : A2F.St} (hinv : A2F.Inv a b s) (r : A2F.Role) :
    ∀ w ∈ A2F.spec s.ph r, (∀ q ∈ w.1, A2F.inTb a b s q.1 = q.2) →
      r = A2F.enRole a b s ∧ w.2.1 = A2F.colS (A2F.nxt a b s) (A2F.idxOf s.p r) ∧
      A2F.base s + A2F.tA s.e s.dn (A2F.off s.ph r + w.2.2.getD 0) =
        A2F.posS (A2F.nxt a b s) (A2F.idxOf s.p r) := by
  obtain ⟨x, y, e, dn, ph, p⟩ := s
  obtain ⟨ha, hb, h0, h1, h01, hp⟩ := hinv
  intro w hw hwall
  cases ph <;> cases r <;> simp only [A2F.spec, List.mem_cons, List.not_mem_nil, or_false] at hw
  case C.H =>
    rcases hw with rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hwall
      obtain ⟨n1, n2⟩ := hwall
      simp only [A2F.enRole, A2F.nxt, n1, n2, Bool.false_eq_true, ↓reduceIte, A2F.colS, A2F.posS,
        A2F.role_idxOf']
      simp [A2F.off, A2F.base, A2F.colR]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hwall
      simp only [A2F.enRole, A2F.nxt, hwall, ↓reduceIte, A2F.colS, A2F.posS, A2F.role_idxOf']
      simp [A2F.off, A2F.base, A2F.colR]
  case C.R =>
    subst hw
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hwall
    obtain ⟨m1, m2⟩ := hwall
    have n1 : A2F.inTb a b ⟨x, y, e, dn, .C, p⟩ (1, 0) = false := by
      cases h : A2F.inTb a b ⟨x, y, e, dn, .C, p⟩ (1, 0)
      · rfl
      · exact absurd (A2F.inT_mix h h01) (by rw [m1]; exact Bool.false_ne_true)
    simp only [A2F.enRole, A2F.nxt, n1, m2, Bool.false_eq_true, ↓reduceIte, A2F.colS, A2F.posS,
      A2F.role_idxOf']
    simp [A2F.off, A2F.base, A2F.colR]
  case S1.R =>
    subst hw
    simp only [A2F.enRole, A2F.nxt, A2F.colS, A2F.posS, A2F.role_idxOf']
    simp [A2F.off, A2F.base, A2F.colR]
  case S2.M =>
    subst hw
    simp only [A2F.enRole, A2F.nxt, A2F.colS, A2F.posS, A2F.role_idxOf']
    refine ⟨by trivial, by trivial, ?_⟩
    cases e <;> cases dn <;> simp [A2F.off, A2F.tA, A2F.base]
  case U1.H =>
    subst hw
    simp only [A2F.enRole, A2F.nxt, A2F.colS, A2F.posS, A2F.role_idxOf']
    simp [A2F.off, A2F.base, A2F.colR]
  case U2.R =>
    rcases hw with rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hwall
      rw [A2F.inT_mix h1 hp.2] at hwall
      exact absurd hwall (by decide)
    · simp only [A2F.enRole, A2F.nxt, A2F.colS, A2F.posS, A2F.role_idxOf']
      simp [A2F.off, A2F.base, A2F.colR]
  case U3.M =>
    subst hw
    simp only [A2F.enRole, A2F.nxt, A2F.colS, A2F.posS, A2F.role_turnP, A2F.role_idxOf']
    refine ⟨by trivial, by trivial, ?_⟩
    cases e <;> cases dn <;> simp [A2F.off, A2F.tA, A2F.base, A2F.tmap]
  case V1.M =>
    subst hw
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hwall
    rw [A2F.inT_back2 ha h0 hp.1] at hwall
    exact absurd hwall (by decide)
  case V1.R =>
    subst hw
    simp only [A2F.enRole, A2F.nxt, A2F.colS, A2F.posS, A2F.role_idxOf']
    simp [A2F.off, A2F.base, A2F.colR]
  case V2.H =>
    subst hw
    simp only [A2F.enRole, A2F.nxt, A2F.colS, A2F.posS, A2F.role_idxOf']
    simp [A2F.off, A2F.base, A2F.colR]
  case V2.R =>
    subst hw
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hwall
    rw [A2F.inT_mix (A2F.inT_back2 ha h0 hp.1) h01] at hwall
    exact absurd hwall (by decide)
  case V3.H =>
    subst hw
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hwall
    rw [hp.2] at hwall
    exact absurd hwall (by decide)
  case V3.M =>
    subst hw
    simp only [A2F.enRole, A2F.nxt, A2F.colS, A2F.posS, A2F.role_revP, A2F.role_idxOf']
    refine ⟨by trivial, by trivial, ?_⟩
    cases e <;> cases dn <;> simp [A2F.off, A2F.tA, A2F.base, A2F.rmap]

theorem A2F.spec_ok2 {a b : ℕ} {s : A2F.St} (hinv : A2F.Inv a b s) :
    ∃ w ∈ A2F.spec s.ph (A2F.enRole a b s),
      ∀ q ∈ w.1, A2F.inTb a b s q.1 = q.2 := by
  obtain ⟨x, y, e, dn, ph, p⟩ := s
  obtain ⟨ha, hb, h0, h1, h01, hp⟩ := hinv
  have n11 : A2F.inTb a b ⟨x, y, e, dn, ph, p⟩ (1, 0) = false →
      A2F.inTb a b ⟨x, y, e, dn, ph, p⟩ (1, 1) = false := by
    intro n
    cases h : A2F.inTb a b ⟨x, y, e, dn, ph, p⟩ (1, 1)
    · rfl
    · exact absurd (A2F.inT_mix h h0) (by rw [n]; exact Bool.false_ne_true)
  have n12 : A2F.inTb a b ⟨x, y, e, dn, ph, p⟩ (1, 0) = false →
      A2F.inTb a b ⟨x, y, e, dn, ph, p⟩ (1, 2) = false := by
    intro n
    cases h : A2F.inTb a b ⟨x, y, e, dn, ph, p⟩ (1, 2)
    · rfl
    · exact absurd (A2F.inT_mix h h0) (by rw [n]; exact Bool.false_ne_true)
  cases ph <;> simp only [A2F.enRole]
  case C =>
    by_cases n1 : A2F.inTb a b ⟨x, y, e, dn, .C, p⟩ (1, 0) = true
    · simp only [n1, ↓reduceIte]
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simpa using n1⟩
    · simp only [Bool.not_eq_true] at n1
      by_cases n2 : A2F.inTb a b ⟨x, y, e, dn, .C, p⟩ (0, 2) = true
      · simp only [n1, n2, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, List.mem_cons_self, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨n11 n1, n2⟩
      · simp only [Bool.not_eq_true] at n2
        simp only [n1, n2, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, List.mem_cons_self, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨n1, n2⟩
  case U2 =>
    refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact n12 hp.1
  case V1 =>
    refine ⟨_, List.mem_cons_self, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact n11 hp.1
  case V2 =>
    refine ⟨_, List.mem_cons_self, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact hp.1
  case V3 =>
    refine ⟨_, List.mem_cons_self, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact A2F.inT_back2 ha h0 hp.1
  all_goals exact ⟨_, List.mem_cons_self, by simp⟩

theorem A2F.tA_add (e dn : Bool) (u v : ℤ × ℤ) : A2F.tA e dn (u + v) = A2F.tA e dn u + A2F.tA e dn v := by
  obtain ⟨u1, u2⟩ := u; obtain ⟨v1, v2⟩ := v
  cases e <;> cases dn <;> ext <;> simp [A2F.tA] <;> ring

theorem A2F.tA_tA (e dn : Bool) (u : ℤ × ℤ) : A2F.tA e dn (A2F.tA e dn u) = u := by
  obtain ⟨u1, u2⟩ := u
  cases e <;> cases dn <;> simp [A2F.tA]

theorem A2F.relR_self : ∀ e dn : Bool, ∀ ph ∈ [A2F.Ph.C, .S1, .S2, .U1, .U2, .U3, .V1, .V2, .V3],
    ∀ r ∈ [A2F.Role.H, .M, .R], (((A2F.relR e dn ph r).filter (fun q => q.1 = 0)).map Prod.snd) =
      [A2F.colR ph r] := by
  decide

theorem A2F.ph_mem (ph : A2F.Ph) : ph ∈ [A2F.Ph.C, .S1, .S2, .U1, .U2, .U3, .V1, .V2, .V3] := by
  cases ph <;> simp

theorem A2F.pairs_mem {p : A2F.Entry × ℕ} (hp : p ∈ A2F.pairs) :
    p.1 ∈ A2F.table ∧ p.2 < 8 := by
  unfold A2F.pairs at hp
  rw [List.mem_flatMap] at hp
  obtain ⟨E, hE, hk⟩ := hp
  rw [List.mem_map] at hk
  obtain ⟨k, hk, rfl⟩ := hk
  refine ⟨hE, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  omega

theorem A2F.mem_pairs {E : A2F.Entry} {k : ℕ} (hE : E ∈ A2F.table) (hk : k < 8) :
    (E, k) ∈ A2F.pairs := by
  unfold A2F.pairs
  rw [List.mem_flatMap]
  refine ⟨E, hE, List.mem_map.mpr ⟨k, ?_, rfl⟩⟩
  interval_cases k <;> simp

/-- The robots seen from robot `i`, listed by index, are those listed by role. -/
theorem A2F.rel_perm {a b : ℕ} {s : A2F.St} {cfg : Fin 3 → (Fin a × Fin b) × Fin 2}
    (hpos : ∀ k, gAx (cfg k).1 = A2F.posS s k) (hcol : ∀ k, (cfg k).2 = A2F.colS s k) (i : Fin 3) :
    ((List.finRange 3).map (fun j => (gAx (cfg j).1 - gAx (cfg i).1, (cfg j).2))).Perm
      (A2F.relR s.e s.dn s.ph (A2F.role s.p i)) := by
  have : (List.finRange 3).map (fun j => (gAx (cfg j).1 - gAx (cfg i).1, (cfg j).2)) =
      ((List.finRange 3).map (A2F.role s.p)).map (fun q => (A2F.tA s.e s.dn (A2F.off s.ph q) -
        A2F.tA s.e s.dn (A2F.off s.ph (A2F.role s.p i)), A2F.colR s.ph q)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro j _
    rw [hpos, hpos, hcol]
    simp only [Function.comp_apply, A2F.posS, A2F.colS, add_sub_add_left_eq_sub]
  rw [this]
  exact (A2F.perm_roles s.p).map _

/-- **The match seen through any frame is the absolute match under the composed symmetry.** -/
theorem A2F.match_transfer {a b : ℕ} {s : A2F.St} {cfg : Fin 3 → (Fin a × Fin b) × Fin 2}
    (hpos : ∀ k, gAx (cfg k).1 = A2F.posS s k) (hcol : ∀ k, (cfg k).2 = A2F.colS s k)
    (adv : Fin 3 → GFrame) (i : Fin 3)
    (E : A2F.Entry) (hE : E ∈ A2F.table) (k : ℕ) (hk : k < 8) :
    A2F.matchL E k (A2F.cellOf (egoView a b 2 adv cfg i)) =
      (A2F.robB E (A2F.fc (adv i).turns.val (adv i).mirror k) (A2F.relR s.e s.dn s.ph (A2F.role s.p i)) &&
        (A2F.twalls s.e s.dn (A2F.off s.ph (A2F.role s.p i)) E
          (A2F.fc (adv i).turns.val (adv i).mirror k)).all (fun q => A2F.inTb a b s q.1 == q.2)) := by
  set k' := A2F.fc (adv i).turns.val (adv i).mirror k
  have hR := A2F.rel_perm hpos hcol i
  rw [A2F.matchL_congr E hE k k' _
    (fun Δ => (A2F.inTb a b s (A2F.off s.ph (A2F.role s.p i) + A2F.tA s.e s.dn Δ),
      A2F.cnt (((A2F.relR s.e s.dn s.ph (A2F.role s.p i)).filter (fun r => r.1 = Δ)).map Prod.snd)))]
  · rw [A2F.matchL_abs]
    congr 1
    unfold A2F.wallB A2F.twalls
    rw [List.all_map]
    rfl
  · intro δ hδ
    rw [A2F.cell_view adv cfg i _ (by rw [A2F.mNorm_symm]; exact hδ), A2F.bwd_symm _ _ hk,
      A2F.cnt_perm hR, hpos]
    congr 1
    simp only [A2F.inTb, A2F.posS, A2F.tA_add, A2F.tA_tA, add_assoc]
    rfl

theorem A2F.getD_tA (e dn : Bool) (o : ℤ × ℤ) (dir : Option (ℤ × ℤ)) (k : ℕ) :
    A2F.tA e dn (o + (dir.map (fun d => A2F.tA e dn (A2F.symm k d))).getD 0) =
      A2F.tA e dn o + (dir.map (A2F.symm k)).getD 0 := by
  cases dir with
  | none => simp only [Option.map_none, Option.getD_none, add_zero]
  | some d => simp only [Option.map_some, Option.getD_some, A2F.tA_add, A2F.tA_tA]

theorem A2F.bwd_zero (f : GFrame) : f.bwd 0 = 0 := by
  have := GFrame.bwd_fwd f 0
  rwa [GFrame.fwd_zero] at this

/-- **One robot in one round**: its new colour and node are those of the next state, whatever
its frame. -/
theorem A2F.snake_robot {a b : ℕ} {s : A2F.St} {cfg : Fin 3 → (Fin a × Fin b) × Fin 2}
    (hinv : A2F.Inv a b s)
    (hpos : ∀ k, gAx (cfg k).1 = A2F.posS s k) (hcol : ∀ k, (cfg k).2 = A2F.colS s k)
    (adv : Fin 3 → GFrame) (i : Fin 3) :
    (A2F.snake (egoView a b 2 adv cfg i)).1 = A2F.colS (A2F.nxt a b s) i ∧
    gAx ((egoSystem a b 2 (Fin 2) 3).move adv cfg i (A2F.snake (egoView a b 2 adv cfg i)).2) =
      A2F.posS (A2F.nxt a b s) i := by
  set v := egoView a b 2 adv cfg i with hv
  set t := (adv i).turns.val with ht
  set m := (adv i).mirror with hmir
  have htl : t < 4 := (adv i).turns.isLt
  have hm : ∀ p ∈ A2F.pairs, A2F.matchL p.1 p.2 (A2F.cellOf v) = true →
      A2F.role s.p i = A2F.enRole a b s ∧ p.1.out = A2F.colS (A2F.nxt a b s) i ∧
      A2F.posS s i + ((p.1.dir.map (A2F.symm (A2F.fc t m p.2))).getD 0) =
        A2F.posS (A2F.nxt a b s) i := by
    intro p hp hmat
    obtain ⟨hE, hk⟩ := A2F.pairs_mem hp
    rw [A2F.match_transfer hpos hcol adv i p.1 hE p.2 hk, Bool.and_eq_true, List.all_eq_true] at hmat
    obtain ⟨hrob, hwall⟩ := hmat
    have hspec := A2F.spec_complete s.e s.dn s.ph (A2F.ph_mem _) (A2F.role s.p i) (A2F.role_mem _)
      p.1 hE _ (A2F.mem_syms (A2F.fc_lt t htl m p.2 hk)) hrob
    have := A2F.spec_ok1 hinv (A2F.role s.p i) _ hspec (fun q hq => by simpa using hwall q hq)
    rw [A2F.idxOf_role] at this
    obtain ⟨h1, h2, h3⟩ := this
    refine ⟨h1, h2, ?_⟩
    rw [← h3]
    simp only [A2F.tdir, A2F.posS, add_assoc, A2F.getD_tA]
  by_cases hen : A2F.role s.p i = A2F.enRole a b s
  · obtain ⟨w, hw, hwall⟩ := A2F.spec_ok2 hinv
    rw [← hen] at hw
    obtain ⟨E0, hE0, k0, hk0, hrob0, heq0⟩ :=
      A2F.spec_sound s.e s.dn s.ph (A2F.ph_mem _) (A2F.role s.p i) (A2F.role_mem _) w hw
    obtain ⟨kl, hkl, hfk⟩ := A2F.fc_surj t htl m k0 hk0
    have hmatch0 : A2F.matchL E0 kl (A2F.cellOf v) = true := by
      rw [A2F.match_transfer hpos hcol adv i E0 hE0 kl hkl, ← ht, ← hmir, hfk, hrob0, Bool.true_and,
        List.all_eq_true]
      intro q hq
      rw [show A2F.twalls s.e s.dn (A2F.off s.ph (A2F.role s.p i)) E0 k0 = w.1 by rw [← heq0]] at hq
      simp [hwall q hq]
    have hp0 := hm _ (A2F.mem_pairs hE0 hkl) hmatch0
    set o : Fin 2 × RobotAct (ℤ × ℤ) :=
      (A2F.colS (A2F.nxt a b s) i, if A2F.posS (A2F.nxt a b s) i = A2F.posS s i then .stay
        else .step ((adv i).fwd (A2F.posS (A2F.nxt a b s) i - A2F.posS s i))) with ho
    have hsn : A2F.snake v = o := by
      apply A2F.snake_eq v o _ ⟨_, A2F.mem_pairs hE0 hkl, hmatch0⟩
      intro p hp hmat
      obtain ⟨-, hout, hps⟩ := hm p hp hmat
      obtain ⟨hE, hk2⟩ := A2F.pairs_mem hp
      unfold A2F.outOf
      rw [ho, hout]
      congr 1
      cases hd : p.1.dir with
      | none =>
        rw [hd] at hps
        simp only [Option.map_none, Option.getD_none, add_zero] at hps
        rw [ite_eq_left hps.symm]
      | some d =>
        rw [hd] at hps
        simp only [Option.map_some, Option.getD_some] at hps
        have hn : mNorm (A2F.symm (A2F.fc t m p.2) d) = 1 := by
          rw [A2F.mNorm_symm]; exact A2F.table_dirs _ hE d hd
        have hne : A2F.posS (A2F.nxt a b s) i ≠ A2F.posS s i := by
          intro h; rw [h] at hps
          have : A2F.symm (A2F.fc t m p.2) d = 0 := by
            have := congrArg (fun z => z - A2F.posS s i) hps
            simpa using this
          rw [this] at hn; simp [mNorm] at hn
        rw [ite_eq_right hne, ← hps, add_sub_cancel_left, ht, hmir, ← A2F.bwd_symm _ _ hk2,
          GFrame.fwd_bwd]
    rw [hsn]
    refine ⟨rfl, ?_⟩
    by_cases hst : A2F.posS (A2F.nxt a b s) i = A2F.posS s i
    · simp only [ho, ite_eq_left hst]
      show gAx (cfg i).1 = _
      rw [hpos, hst]
    · simp only [ho, ite_eq_right hst]
      set D := A2F.posS (A2F.nxt a b s) i - A2F.posS s i with hD
      have hnD : mNorm D = 1 := by
        cases hd : E0.dir with
        | none =>
          rw [hd] at hp0
          simp only [Option.map_none, Option.getD_none, add_zero] at hp0
          exact absurd hp0.2.2.symm hst
        | some d =>
          rw [hd] at hp0
          simp only [Option.map_some, Option.getD_some] at hp0
          rw [hD, ← hp0.2.2, add_sub_cancel_left, A2F.mNorm_symm]
          exact A2F.table_dirs _ hE0 d hd
      have hin := A2F.posS_inG (A2F.inv_nxt hinv) i
      have hw0 : gAx (A2F.nodeAt _ hin) - gAx (cfg i).1 = D := by rw [A2F.gAx_nodeAt, hpos]
      have hex : ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (cfg i).1) = 1 ∧
          (adv i).fwd (gAx w - gAx (cfg i).1) = (adv i).fwd D :=
        ⟨_, by rw [hw0]; exact hnD, by rw [hw0]⟩
      show gAx (dite _ _ _) = _
      rw [dite_eq_left hex]
      have hs := (Classical.choose_spec hex).2
      have h' : gAx (Classical.choose hex) - gAx (cfg i).1 = D := GFrame.fwd_injective _ hs
      have h'' : gAx (Classical.choose hex) = D + gAx (cfg i).1 := eq_add_of_sub_eq h'
      rw [h'', hD, hpos, sub_add_cancel]
  · have hnone : ∀ p ∈ A2F.pairs, A2F.matchL p.1 p.2 (A2F.cellOf v) = false := by
      intro p hp
      cases h : A2F.matchL p.1 p.2 (A2F.cellOf v)
      · rfl
      · exact absurd (hm p hp h).1 hen
    obtain ⟨hpn, hcn⟩ := A2F.nxt_other a b s i hen
    rw [A2F.snake_none v hnone, hpn, hcn]
    refine ⟨?_, ?_⟩
    · have h0 := A2F.cell_view adv cfg i 0 (by decide)
      rw [A2F.bwd_zero, A2F.cnt_perm (A2F.rel_perm hpos hcol i),
        A2F.relR_self _ _ _ (A2F.ph_mem _) _ (A2F.role_mem _)] at h0
      have h1 : (v.colours 0).count 1 = [A2F.colS s i].count 1 := by
        have := congrArg (fun z => z.2.2) h0
        simpa [A2F.cellOf, A2F.mcnt, A2F.cnt, A2F.colS] using this
      rw [h1]
      generalize A2F.colS s i = c
      fin_cases c <;> rfl
    · show gAx (cfg i).1 = _
      exact hpos i

/-- A configuration realises a state of the tour. -/
def A2F.Real (a b : ℕ) (s : A2F.St) (c : Configuration (egoSystem a b 2 (Fin 2) 3) (Fin 1)) : Prop :=
  A2F.Inv a b s ∧ ∀ i, gAx (c i).1.1 = A2F.posS s i ∧ (c i).1.2 = A2F.colS s i

theorem A2F.en_iff (a b : ℕ) (s : A2F.St) (j : Fin 3) :
    A2F.role s.p j = A2F.enRole a b s ↔ j = A2F.en a b s := by
  constructor
  · intro h; rw [A2F.en, ← h, A2F.idxOf_role]
  · intro h; rw [h, A2F.en, A2F.role_idxOf']

/-- **One round**: the configuration follows the tour through the unique enabled robot, under
any frames. -/
theorem A2F.round {a b : ℕ} {s : A2F.St} (d0 : Fin 2)
    (c : Configuration (egoSystem a b 2 (Fin 2) 3) (Fin 1))
    (hR : A2F.Real a b s c) (act : Set (Fin 3)) (adv : Fin 3 → GFrame) :
    (A2F.en a b s ∈ act → A2F.Real a b (A2F.nxt a b s)
      (step (egoSystem a b 2 (Fin 2) 3)
        { init := (0 : Fin 1), initLight := d0, compute := fun _ v => (0, A2F.snake v) } act adv c)) ∧
    (A2F.en a b s ∉ act →
      step (egoSystem a b 2 (Fin 2) 3)
        { init := (0 : Fin 1), initLight := d0, compute := fun _ v => (0, A2F.snake v) } act adv c = c) := by
  obtain ⟨hinv, hc⟩ := hR
  have hpos : ∀ k, gAx (c k).1.1 = A2F.posS s k := fun k => (hc k).1
  have hcol : ∀ k, (c k).1.2 = A2F.colS s k := fun k => (hc k).2
  have key := fun j => A2F.snake_robot (cfg := fun k => (c k).1) hinv hpos hcol adv j
  constructor
  · intro hen
    refine ⟨A2F.inv_nxt hinv, fun j => ?_⟩
    by_cases hj : j ∈ act
    · simp only [step, hj, ↓reduceIte]
      exact ⟨(key j).2, (key j).1⟩
    · simp only [step, hj, ↓reduceIte]
      have hne : A2F.role s.p j ≠ A2F.enRole a b s := fun h => by
        rw [(A2F.en_iff a b s j).1 h] at hj; exact hj hen
      obtain ⟨h1, h2⟩ := A2F.nxt_other a b s j hne
      rw [h1, h2]; exact hc j
  · intro hen
    funext j
    by_cases hj : j ∈ act
    · have hne : A2F.role s.p j ≠ A2F.enRole a b s := by
        exact fun h => hen ((A2F.en_iff a b s j).1 h ▸ hj)
      obtain ⟨h1, h2⟩ := A2F.nxt_other a b s j hne
      simp only [step, hj, ↓reduceIte]
      refine Prod.ext (Prod.ext ?_ ?_) (Subsingleton.elim _ _)
      · apply gAx_injective
        have := (key j).2
        rw [h1, ← hpos] at this
        exact this
      · have := (key j).1
        rw [h2, ← hcol] at this
        exact this
    · simp only [step, hj, ↓reduceIte]

/-- **The fair run follows the tour**, under any frames. -/
theorem A2F.run {a b : ℕ} (d0 : Fin 2)
    (e : Execution (egoSystem a b 2 (Fin 2) 3)
      { init := (0 : Fin 1), initLight := d0, compute := fun _ v => (0, A2F.snake v) })
    (s0 : A2F.St) (h0 : A2F.Real a b s0 (e.conf 0)) (hfair : e.sched.Fair) :
    ∀ n, ∃ t ≥ n, A2F.Real a b ((A2F.nxt a b)^[n] s0) (e.conf t) := by
  intro n
  induction n with
  | zero => exact ⟨0, le_rfl, h0⟩
  | succ n ih =>
    obtain ⟨t, htn, hR⟩ := ih
    set s := (A2F.nxt a b)^[n] s0
    have hex : ∃ t', t ≤ t' ∧ A2F.en a b s ∈ e.sched t' := by
      obtain ⟨t', h1, h2⟩ := hfair (A2F.en a b s) t
      exact ⟨t', h1, h2⟩
    classical
    let t' := Nat.find hex
    have ht' : t ≤ t' ∧ A2F.en a b s ∈ e.sched t' := Nat.find_spec hex
    have hconst : ∀ m, t + m ≤ t' → e.conf (t + m) = e.conf t := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro hm
        have hlt : t + m < t' := by omega
        have hnot : A2F.en a b s ∉ e.sched (t + m) := by
          intro hin
          exact Nat.find_min hex hlt ⟨by omega, hin⟩
        have hRm : A2F.Real a b s (e.conf (t + m)) := by rw [ihm (by omega)]; exact hR
        rw [← ihm (by omega), ← add_assoc, e.step_eq]
        exact (A2F.round d0 _ hRm _ _).2 hnot
    have hRt' : A2F.Real a b s (e.conf t') := by
      have := hconst (t' - t) (by omega)
      rw [show t + (t' - t) = t' by omega] at this
      rw [this]; exact hR
    refine ⟨t' + 1, by omega, ?_⟩
    rw [Function.iterate_succ_apply', e.step_eq]
    exact (A2F.round d0 _ hRt' _ _).1 ht'.2

/-! ### The tour visits every node -/

/-- The state at the start of a row: the middle on the wall behind, the head next to it. -/
def A2F.tst (a : ℕ) (y : ℤ) (e dn : Bool) (p : Fin 6) : A2F.St :=
  ⟨if e then 1 else (a : ℤ) - 2, y, e, dn, .C, p⟩

/-- Some robot stands on `v` at some later state. -/
def A2F.Visits (a b : ℕ) (s : A2F.St) (v : ℤ × ℤ) : Prop :=
  ∃ n i, A2F.posS ((A2F.nxt a b)^[n] s) i = v

theorem A2F.visits_of_iterate {a b : ℕ} {s : A2F.St} {v : ℤ × ℤ} (m : ℕ)
    (h : A2F.Visits a b ((A2F.nxt a b)^[m] s) v) : A2F.Visits a b s v := by
  obtain ⟨n, i, hi⟩ := h
  exact ⟨n + m, i, by rw [Function.iterate_add_apply]; exact hi⟩

theorem A2F.step3 (a b : ℕ) (x y : ℤ) (e dn : Bool) (p : Fin 6)
    (h : A2F.inTb a b ⟨x, y, e, dn, .C, p⟩ (1, 0) = true) :
    (A2F.nxt a b)^[3] ⟨x, y, e, dn, .C, p⟩ = ⟨x + (if e then 1 else -1), y, e, dn, .C, p⟩ := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, A2F.nxt, h, ↓reduceIte]
  cases e <;> simp [A2F.tA]

theorem A2F.sweep (a b : ℕ) (y : ℤ) (e dn : Bool) (p : Fin 6) (hy : 0 ≤ y ∧ y < b) :
    ∀ k : ℕ, ∀ x : ℤ, 0 ≤ x → x < a → (if e then x + k < a else 0 ≤ x - k) →
      (A2F.nxt a b)^[3 * k] ⟨x, y, e, dn, .C, p⟩ =
        ⟨x + (if e then (k : ℤ) else -(k : ℤ)), y, e, dn, .C, p⟩ := by
  intro k
  induction k with
  | zero => intro x _ _ _; simp
  | succ k ih =>
    intro x h0 ha hk
    have hin : A2F.inTb a b ⟨x, y, e, dn, .C, p⟩ (1, 0) = true := by
      rw [A2F.inTb_iff]; cases e <;> simp at hk ⊢ <;> omega
    rw [show 3 * (k + 1) = 3 * k + 3 by ring, Function.iterate_add_apply, A2F.step3 a b x y e dn p hin,
      ih]
    · congr 1; cases e <;> simp <;> ring
    · cases e <;> simp at hk ⊢ <;> omega
    · cases e <;> simp at hk ⊢ <;> omega
    · cases e <;> simp at hk ⊢ <;> omega

theorem A2F.posS_C (x y : ℤ) (e dn : Bool) (p : Fin 6) :
    A2F.posS ⟨x, y, e, dn, .C, p⟩ (A2F.idxOf p .H) = (x, y) ∧
    A2F.posS ⟨x, y, e, dn, .C, p⟩ (A2F.idxOf p .M) = (x - (if e then 1 else -1), y) := by
  simp only [A2F.posS, A2F.role_idxOf', A2F.off, A2F.base, A2F.tA]
  cases e <;> cases dn <;> simp <;> ring_nf

/-- The wall state at the end of a row. -/
theorem A2F.to_wall (a b : ℕ) (ha : 3 ≤ a) (y : ℤ) (e dn : Bool) (p : Fin 6) (hy : 0 ≤ y ∧ y < b) :
    (A2F.nxt a b)^[3 * (a - 2)] (A2F.tst a y e dn p) =
      ⟨if e then (a : ℤ) - 1 else 0, y, e, dn, .C, p⟩ := by
  unfold A2F.tst
  rw [A2F.sweep a b y e dn p hy (a - 2)]
  · congr 1; cases e <;> simp <;> omega
  · cases e <;> simp; omega
  · cases e <;> simp; omega
  · cases e <;> simp <;> omega

/-- The turn at the wall: onto the next row, or back with the sweep direction reversed. -/
theorem A2F.turn (a b : ℕ) (ha : 3 ≤ a) (y : ℤ) (e dn : Bool) (p : Fin 6) :
    let W : A2F.St := ⟨if e then (a : ℤ) - 1 else 0, y, e, dn, .C, p⟩
    let y' := y + (if dn then -1 else 1)
    let y'' := y + 2 * (if dn then -1 else 1)
    (0 ≤ y'' ∧ y'' < b → (A2F.nxt a b)^[4] W = A2F.tst a y' (!e) dn (A2F.turnP p)) ∧
    (¬ (0 ≤ y'' ∧ y'' < b) → (A2F.nxt a b)^[4] W = A2F.tst a y' (!e) (!dn) (A2F.revP p)) := by
  intro W y' y''
  have h1 : A2F.inTb a b W (1, 0) = false := by
    rw [A2F.inTb_false, A2F.inTb_iff]; cases e <;> simp [W]
  constructor
  · intro hy'
    have h2 : A2F.inTb a b W (0, 2) = true := by
      rw [A2F.inTb_iff]; cases e <;> cases dn <;> simp [W, y''] at hy' ⊢ <;> omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    simp only [A2F.nxt, h1, h2, Bool.false_eq_true, ↓reduceIte]
    simp only [W, A2F.tst, y']
    cases e <;> cases dn <;> simp [A2F.tA] <;> omega
  · intro hy'
    have h2 : A2F.inTb a b W (0, 2) = false := by
      rw [A2F.inTb_false, A2F.inTb_iff]; cases e <;> cases dn <;> simp [W, y''] at hy' ⊢ <;> omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    simp only [A2F.nxt, h1, h2, Bool.false_eq_true, ↓reduceIte]
    simp only [W, A2F.tst, y']
    cases e <;> cases dn <;> simp [A2F.tA] <;> omega

theorem A2F.row_visits (a b : ℕ) (ha : 3 ≤ a) (y : ℤ) (e dn : Bool) (p : Fin 6) (hy : 0 ≤ y ∧ y < b)
    (vx : ℤ) (hvx : 0 ≤ vx ∧ vx < a) : A2F.Visits a b (A2F.tst a y e dn p) (vx, y) := by
  cases e
  · have ht : A2F.tst a y false dn p = ⟨(a : ℤ) - 2, y, false, dn, .C, p⟩ := by simp [A2F.tst]
    obtain ⟨hH, hM⟩ := A2F.posS_C ((a : ℤ) - 2) y false dn p
    rw [ht]
    by_cases h1 : vx = (a : ℤ) - 1
    · exact ⟨0, _, by rw [Function.iterate_zero_apply, hM]; simp; omega⟩
    refine ⟨3 * ((a : ℤ) - 2 - vx).toNat, A2F.idxOf p .H, ?_⟩
    rw [A2F.sweep a b y false dn p hy _ _ (by omega) (by omega) (by simp; omega)]
    rw [(A2F.posS_C _ y false dn p).1]
    simp; omega
  · have ht : A2F.tst a y true dn p = ⟨1, y, true, dn, .C, p⟩ := by simp [A2F.tst]
    obtain ⟨hH, hM⟩ := A2F.posS_C 1 y true dn p
    rw [ht]
    by_cases h1 : vx = 0
    · exact ⟨0, _, by rw [Function.iterate_zero_apply, hM]; simp; omega⟩
    refine ⟨3 * (vx - 1).toNat, A2F.idxOf p .H, ?_⟩
    rw [A2F.sweep a b y true dn p hy _ _ (by omega) (by omega) (by simp; omega)]
    rw [(A2F.posS_C _ y true dn p).1]
    simp; omega

theorem A2F.row_next (a b : ℕ) (ha : 3 ≤ a) (y : ℤ) (e dn : Bool) (p : Fin 6) (hy : 0 ≤ y ∧ y < b) :
    ∃ n ≥ 1, (A2F.nxt a b)^[n] (A2F.tst a y e dn p) =
      if 0 ≤ y + 2 * (if dn then -1 else 1) ∧ y + 2 * (if dn then -1 else 1) < b
      then A2F.tst a (y + (if dn then -1 else 1)) (!e) dn (A2F.turnP p)
      else A2F.tst a (y + (if dn then -1 else 1)) (!e) (!dn) (A2F.revP p) := by
  obtain ⟨hT1, hT2⟩ := A2F.turn a b ha y e dn p
  by_cases h : 0 ≤ y + 2 * (if dn then -1 else 1) ∧ y + 2 * (if dn then -1 else 1) < b
  · rw [ite_eq_left h]
    exact ⟨4 + 3 * (a - 2), by omega, by
      rw [Function.iterate_add_apply, A2F.to_wall a b ha y e dn p hy]; exact hT1 h⟩
  · rw [ite_eq_right h]
    exact ⟨4 + 3 * (a - 2), by omega, by
      rw [Function.iterate_add_apply, A2F.to_wall a b ha y e dn p hy]; exact hT2 h⟩

/-- The row of the side robot is a row of the grid. -/
def A2F.J (b : ℕ) (y : ℤ) (dn : Bool) : Prop :=
  0 ≤ y ∧ y < b ∧ 0 ≤ y + (if dn then -1 else 1) ∧ y + (if dn then -1 else 1) < b

/-- The number of row changes before the train sweeps the row `vy`. -/
def A2F.mu (b : ℕ) (vy y : ℤ) (dn : Bool) : ℕ :=
  if dn then (if vy ≤ y then (y - vy).toNat else (y + vy).toNat)
  else (if y ≤ vy then (vy - y).toNat else ((b : ℤ) - 1 - y + ((b : ℤ) - 1 - vy)).toNat)

theorem A2F.visits_all (a b : ℕ) (ha : 3 ≤ a) (vx vy : ℤ) (hvx : 0 ≤ vx ∧ vx < a)
    (hvy : 0 ≤ vy ∧ vy < b) :
    ∀ n : ℕ, ∀ y : ℤ, ∀ e dn : Bool, ∀ p : Fin 6, A2F.J b y dn → A2F.mu b vy y dn = n →
      A2F.Visits a b (A2F.tst a y e dn p) (vx, vy) := by
  intro n
  induction n with
  | zero =>
    intro y e dn p hy hmu
    have : y = vy := by
      unfold A2F.mu at hmu; unfold A2F.J at hy
      cases dn <;> simp at hmu hy <;> split_ifs at hmu <;> omega
    subst this
    exact A2F.row_visits a b ha y e dn p ⟨hy.1, hy.2.1⟩ vx hvx
  | succ n ih =>
    intro y e dn p hy hmu
    obtain ⟨m, -, hm⟩ := A2F.row_next a b ha y e dn p ⟨hy.1, hy.2.1⟩
    apply A2F.visits_of_iterate m
    rw [hm]
    by_cases h : 0 ≤ y + 2 * (if dn then -1 else 1) ∧ y + 2 * (if dn then -1 else 1) < b
    · rw [ite_eq_left h]
      apply ih
      · unfold A2F.J at hy ⊢; cases dn <;> simp at hy h ⊢ <;> omega
      · unfold A2F.mu at hmu ⊢; unfold A2F.J at hy
        cases dn <;> simp at hmu h hy ⊢ <;> split_ifs at hmu ⊢ <;> omega
    · rw [ite_eq_right h]
      apply ih
      · unfold A2F.J at hy ⊢; cases dn <;> simp at hy h ⊢ <;> omega
      · unfold A2F.mu at hmu ⊢; unfold A2F.J at hy
        cases dn <;> simp at hmu h hy ⊢ <;> split_ifs at hmu ⊢ <;> omega

/-- The start of the tour: the train at the start of row `0`, sweeping the rows upwards. -/
def A2F.s0 (a : ℕ) : A2F.St := A2F.tst a 0 true false 0

theorem A2F.tst_recur (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ y e dn p, A2F.J b y dn ∧
      (A2F.nxt a b)^[n] (A2F.s0 a) = A2F.tst a y e dn p := by
  intro N
  induction N with
  | zero => exact ⟨0, le_rfl, _, _, _, _, by simp [A2F.J]; omega, rfl⟩
  | succ N ih =>
    obtain ⟨n, hn, y, e, dn, p, hy, hs⟩ := ih
    obtain ⟨m, hm1, hm⟩ := A2F.row_next a b ha y e dn p ⟨hy.1, hy.2.1⟩
    refine ⟨m + n, by omega, ?_⟩
    rw [Function.iterate_add_apply, hs, hm]
    by_cases h : 0 ≤ y + 2 * (if dn then -1 else 1) ∧ y + 2 * (if dn then -1 else 1) < b
    · rw [ite_eq_left h]
      refine ⟨_, _, _, _, ?_, rfl⟩
      unfold A2F.J at hy ⊢; cases dn <;> simp at hy h ⊢ <;> omega
    · rw [ite_eq_right h]
      refine ⟨_, _, _, _, ?_, rfl⟩
      unfold A2F.J at hy ⊢; cases dn <;> simp at hy h ⊢ <;> omega

theorem A2F.coverage (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (vx vy : ℤ) (hvx : 0 ≤ vx ∧ vx < a)
    (hvy : 0 ≤ vy ∧ vy < b) (N : ℕ) :
    ∃ n ≥ N, ∃ i, A2F.posS ((A2F.nxt a b)^[n] (A2F.s0 a)) i = (vx, vy) := by
  obtain ⟨n, hn, y, e, dn, p, hy, hs⟩ := A2F.tst_recur a b ha hb N
  obtain ⟨m, i, hi⟩ := A2F.visits_all a b ha vx vy hvx hvy _ y e dn p hy rfl
  refine ⟨m + n, by omega, i, ?_⟩
  rw [Function.iterate_add_apply, hs]; exact hi

theorem A2F.inv_s0 (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) : A2F.Inv a b (A2F.s0 a) := by
  refine ⟨ha, hb, ?_, ?_, ?_, trivial⟩ <;>
    simp [A2F.s0, A2F.tst, A2F.inTb, A2F.InG, A2F.base, A2F.tA] <;> omega

/-- The designated placement: middle at `(0, 0)`, head at `(1, 0)`, side robot at `(1, 1)`. -/
def A2F.startPos (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (i : Fin 3) : Fin a × Fin b :=
  A2F.nodeAt (A2F.posS (A2F.s0 a) i) (A2F.posS_inG (A2F.inv_s0 a b ha hb) i)

theorem A2F.colS_s0 (a : ℕ) (i : Fin 3) : A2F.colS (A2F.s0 a) i = a2Lights i := by
  fin_cases i <;> rfl

theorem a2FreeWide (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hsize : 3 ≤ a ∧ 3 ≤ b) :
    ∃ (start : Fin 3 → Fin a × Fin b) (rule : Rule 2),
      ∀ e : Execution (egoSystem a b 2 (Fin 2) 3)
          { init := (0 : Fin 1), initLight := (0 : Fin 2), compute := fun _ v => (0, rule v) },
        e.conf 0 = (fun i => ((start i, a2Lights i), 0)) →
        e.sched.Fair → ∀ v T, ∃ t ≥ T, ∃ i, (e.conf t i).1.1 = v := by
  refine ⟨A2F.startPos a b hsize.1 hsize.2, A2F.snake, ?_⟩
  intro e h0 hfair v T
  have hR0 : A2F.Real a b (A2F.s0 a) (e.conf 0) := by
    refine ⟨A2F.inv_s0 a b hsize.1 hsize.2, fun i => ?_⟩
    rw [h0]
    exact ⟨A2F.gAx_nodeAt _ (A2F.posS_inG (A2F.inv_s0 a b hsize.1 hsize.2) i), (A2F.colS_s0 a i).symm⟩
  have hv := A2F.inG_gAx v
  obtain ⟨n, hn, i, hi⟩ := A2F.coverage a b hsize.1 hsize.2 (gAx v).1 (gAx v).2 ⟨hv.1, hv.2.1⟩
    ⟨hv.2.2.1, hv.2.2.2⟩ T
  obtain ⟨t, ht, hRt⟩ := A2F.run 0 e (A2F.s0 a) hR0 hfair n
  refine ⟨t, by omega, i, gAx_injective _ _ ?_⟩
  rw [(hRt.2 i).1, hi]

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
