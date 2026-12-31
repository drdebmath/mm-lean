module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.Certificate

@[expose] public section

/-!
# Bramas2026AsyncGrid, §4.2, Theorem 5: three two-colour robots on grids with both sides ≥ 3

The certificate `a2Wide`: on every grid `a × b` with `3 ≤ a` and `3 ≤ b` there are a placement of
three robots with the designated lights `A, A, B` (`a2Lights`, `A = 0`, `B = 1`) and a rule of
two colours with visibility two that explores the grid perpetually under **every fair atomic
(SSYNC) schedule** and **every choice of rotation frames** (per robot and per round), as
`Explores` requires.

| source | Lean | status |
|---|---|---|
| Thm 5 (A2: 3 robots, 2 colours, `φ = 2`), grids with both sides ≥ 3, per-grid certificate | `a2Wide` | PROVED (witness: see below) |
| the rule: 16 local patterns, matched under the four rotations | `A2W.table`, `A2W.snake` | definition |
| what a robot reads through any rotation frame (visibility, colour counts) | `A2W.cell_view`, `A2W.match_transfer` | PROVED |
| exactly one enabled robot; it moves as the tour says, the others keep light and node | `A2W.snake_robot`, `A2W.spec_complete`, `A2W.spec_ok1/2` | PROVED |
| one round under any set of activated robots | `A2W.round` | PROVED |
| every fair run follows the tour | `A2W.run` | PROVED |
| the tour revisits every node | `A2W.coverage` | PROVED |
| the paper's own rule set of A2 (Figs. 11–19: sentinel, quarter turn, Fig. 16 rule for width 3) | — | NOT FORMALISED (not needed, see below) |

**The witness is not the paper's A2.**  The source is an independent witness of the existence
statement; the Lean witness is our own sequential algorithm, which uses the common chirality the
variant grants (`Explores` quantifies only over oriented frames, `GFrame.Oriented`), while the
paper's A2 works without it.  A train of three robots on one line (head `B`, middle, rear `A`;
the middle's colour says on which hand the next line lies) moves along the line in three steps
(head, middle, rear: entries T1-T3).  At a wall it turns onto the next line (middle, head, rear:
U1-U3; the colours change so that the old rear is the new head).  At the wall of the last line the
head and then the rear change colour and the train runs back along the same line (V1, V2).  The
tour sweeps the lines from the last line of the start to the opposite wall and back, forever; no
exception for side three is needed.  The start: the train on line `b - 1`, columns `0, 1, 2`,
heading along increasing columns.  The algorithm was checked by a simulator on all grids up to
`15 × 15` before the formal proof.

**Proof.**  For each phase and role, a `decide` lemma (`A2W.spec_complete`, `A2W.spec_sound`)
lists the table entries whose robot pattern matches, with their wall conditions and outputs in
train coordinates; `A2W.spec_ok1/2` settle the wall conditions from the invariant `A2W.Inv`.
`A2W.snake_robot` transfers this to the egocentric view of the engine through any rotation frame.
A round in which the enabled robot is not active changes nothing; the first round in which it is
active (fairness) moves the configuration to the next state of the tour (`A2W.run`).  No FSYNC
simulation is used.

Model notes (engine findings of task 240, cited): `async` is fair SSYNC (GR-async), so this
certifies fair SSYNC runs; towers never occur in the tour; the rule may depend on the grid (GR3),
but this one does not.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

/-- A rule of the table, in the canonical frame. -/
structure A2W.Entry where
  self : Fin 2
  rob : List ((ℤ × ℤ) × Fin 2)
  walls : List ((ℤ × ℤ) × Bool)
  out : Fin 2
  dir : Option (ℤ × ℤ)

/-- The twelve nonzero offsets within distance two. -/
def A2W.ball : List (ℤ × ℤ) :=
  [(1,0),(-1,0),(0,1),(0,-1),(2,0),(-2,0),(0,2),(0,-2),(1,1),(1,-1),(-1,1),(-1,-1)]

open MobilityMatters.Assemble.GridEgo in
/-- The rotation by `k` quarter turns. -/
def A2W.rot (k : ℕ) (v : ℤ × ℤ) : ℤ × ℤ := qRot^[k] v

/-- The table. -/
def A2W.table : List A2W.Entry :=
  [ ⟨1, [((-1,0),0),((-2,0),0)], [((1,0),true)], 1, some (1,0)⟩,
    ⟨1, [((-1,0),1),((-2,0),0)], [((1,0),true)], 1, some (1,0)⟩,
    ⟨0, [((2,0),1),((-1,0),0)], [], 0, some (1,0)⟩,
    ⟨1, [((2,0),1),((-1,0),0)], [], 1, some (1,0)⟩,
    ⟨0, [((2,0),0)], [], 0, some (1,0)⟩,
    ⟨0, [((2,0),1)], [], 0, some (1,0)⟩,
    ⟨0, [((1,0),1),((-1,0),0)], [((2,0),false),((0,-1),true)], 1, some (0,-1)⟩,
    ⟨1, [((1,0),1),((-1,0),0)], [((2,0),false),((0,1),true)], 0, some (0,1)⟩,
    ⟨1, [((-1,-1),1),((-2,0),0)], [], 0, some (0,-1)⟩,
    ⟨1, [((-1,1),0),((-2,0),0)], [], 0, some (0,1)⟩,
    ⟨0, [((1,-1),1)], [], 1, some (0,-1)⟩,
    ⟨0, [((1,1),0)], [], 1, some (0,1)⟩,
    ⟨1, [((-1,0),0),((-2,0),0)], [((1,0),false),((0,-1),false)], 0, none⟩,
    ⟨1, [((-1,0),1),((-2,0),0)], [((1,0),false),((0,1),false)], 0, none⟩,
    ⟨0, [((-1,0),0),((-2,0),0)], [((0,1),false)], 1, none⟩,
    ⟨0, [((-1,0),1),((-2,0),0)], [((0,-1),false)], 1, none⟩ ]

/-- Colour counts of a cell. -/
def A2W.cnt (l : List (Fin 2)) : ℕ × ℕ := (l.count 0, l.count 1)

/-- The robot part of a match: `R` lists every robot as (offset from me, colour). -/
def A2W.robB (E : A2W.Entry) (k : ℕ) (R : List ((ℤ × ℤ) × Fin 2)) : Bool :=
  (A2W.cnt ((R.filter (fun r => r.1 = 0)).map Prod.snd) == A2W.cnt [E.self]) &&
  A2W.ball.all (fun δ => A2W.cnt ((R.filter (fun r => r.1 = A2W.rot k δ)).map Prod.snd) ==
    A2W.cnt ((E.rob.filter (fun r => r.1 = δ)).map Prod.snd))

/-- The wall part of a match: `W Δ` says whether the node at offset `Δ` exists. -/
def A2W.wallB (E : A2W.Entry) (k : ℕ) (W : ℤ × ℤ → Bool) : Bool :=
  E.walls.all (fun w => W (A2W.rot k w.1) == w.2)

/-- The phases of the train. -/
inductive A2W.Ph
  | C | S1 | S2 | U1 | U2 | V1 deriving DecidableEq

/-- The roles: head, middle, rear. -/
inductive A2W.Role
  | H | M | R deriving DecidableEq

/-- Train coordinates (along the heading, towards the next row) of each role. -/
def A2W.off : A2W.Ph → A2W.Role → ℤ × ℤ
  | .C, .H => (0, 0) | .C, .M => (-1, 0) | .C, .R => (-2, 0)
  | .S1, .H => (1, 0) | .S1, .M => (-1, 0) | .S1, .R => (-2, 0)
  | .S2, .H => (1, 0) | .S2, .M => (0, 0) | .S2, .R => (-2, 0)
  | .U1, .H => (0, 0) | .U1, .M => (-1, 1) | .U1, .R => (-2, 0)
  | .U2, .H => (0, 1) | .U2, .M => (-1, 1) | .U2, .R => (-2, 0)
  | .V1, .H => (0, 0) | .V1, .M => (-1, 0) | .V1, .R => (-2, 0)

/-- The colours of the roles; `sL` is the side bit (next row on the left of the heading). -/
def A2W.colR (ph : A2W.Ph) (sL : Bool) (r : A2W.Role) : Fin 2 :=
  match ph, r with
  | _, .R => 0
  | .U2, .H => 0
  | .V1, .H => 0
  | _, .H => 1
  | .U1, .M => if sL then 0 else 1
  | .U2, .M => if sL then 0 else 1
  | _, .M => if sL then 1 else 0

/-- Train coordinates to displacements: `e` heading east, `dn` next row below. -/
def A2W.tA (e dn : Bool) (o : ℤ × ℤ) : ℤ × ℤ :=
  (if e then o.1 else -o.1, if dn then -o.2 else o.2)

/-- The role of robot `i`. -/
def A2W.role (sw : Bool) (i : Fin 3) : A2W.Role :=
  if sw then ![A2W.Role.H, .M, .R] i else ![A2W.Role.R, .M, .H] i

/-- Offsets (from robot `i`) and colours of all robots. -/
def A2W.relIdx (e dn : Bool) (ph : A2W.Ph) (sw : Bool) (i : Fin 3) : List ((ℤ × ℤ) × Fin 2) :=
  (List.finRange 3).map (fun k => (A2W.tA e dn (A2W.off ph (A2W.role sw k)) -
    A2W.tA e dn (A2W.off ph (A2W.role sw i)), A2W.colR ph (xor e dn) (A2W.role sw k)))

/-- Wall requirements in train coordinates. -/
def A2W.twalls (e dn : Bool) (o : ℤ × ℤ) (E : A2W.Entry) (k : ℕ) : List ((ℤ × ℤ) × Bool) :=
  E.walls.map (fun w => (o + A2W.tA e dn (A2W.rot k w.1), w.2))

/-- The displacement in train coordinates. -/
def A2W.tdir (e dn : Bool) (E : A2W.Entry) (k : ℕ) : Option (ℤ × ℤ) :=
  E.dir.map (fun d => A2W.tA e dn (A2W.rot k d))

/-- What each role may do, in train coordinates: walls required, new colour, displacement. -/
def A2W.spec : A2W.Ph → Bool → A2W.Role → List (List ((ℤ × ℤ) × Bool) × Fin 2 × Option (ℤ × ℤ))
  | .C, _, .H => [([((1,0),false),((0,1),false)], 0, none), ([((1,0),true)], 1, some (1,0))]
  | .C, sL, .M => [([((1,0),false),((-1,1),true)], if sL then 0 else 1, some (0,1))]
  | .S1, sL, .M => [([], if sL then 1 else 0, some (1,0))]
  | .S2, _, .R => [([], 0, some (1,0))]
  | .U1, _, .H => [([], 0, some (0,1))]
  | .U2, _, .R => [([], 1, some (0,1))]
  | .V1, _, .H => [([((0,-1),false)], 1, none)]
  | .V1, _, .R => [([((-2,1),false)], 1, none)]
  | _, _, _ => []

theorem A2W.spec_complete : ∀ e dn : Bool, ∀ ph ∈ [A2W.Ph.C, .S1, .S2, .U1, .U2, .V1], ∀ sw : Bool, ∀ i : Fin 3,
    ∀ E ∈ A2W.table, ∀ k ∈ [0, 1, 2, 3],
    A2W.robB E k (A2W.relIdx e dn ph sw i) = true →
    (A2W.twalls e dn (A2W.off ph (A2W.role sw i)) E k, E.out, A2W.tdir e dn E k) ∈
      A2W.spec ph (xor e dn) (A2W.role sw i) := by
  decide

theorem A2W.spec_sound : ∀ e dn : Bool, ∀ ph ∈ [A2W.Ph.C, .S1, .S2, .U1, .U2, .V1], ∀ sw : Bool, ∀ i : Fin 3,
    ∀ w ∈ A2W.spec ph (xor e dn) (A2W.role sw i), ∃ E ∈ A2W.table, ∃ k ∈ [0, 1, 2, 3],
    A2W.robB E k (A2W.relIdx e dn ph sw i) = true ∧
    (A2W.twalls e dn (A2W.off ph (A2W.role sw i)) E k, E.out, A2W.tdir e dn E k) = w := by
  decide


/-- Colour counts of a multiset. -/
def A2W.mcnt (m : Multiset (Fin 2)) : ℕ × ℕ := (m.count 0, m.count 1)

open MobilityMatters.Graphs in
/-- What a view shows at a local offset: whether the node exists, the colour counts there. -/
noncomputable def A2W.cellOf (v : HopView (ℤ × ℤ) (Fin 2)) (δ : ℤ × ℤ) : Bool × (ℕ × ℕ) :=
  open Classical in (decide (δ ∈ v.visible), A2W.mcnt (v.colours δ))

/-- A full match of an entry, rotated by `k`, against local data `L`. -/
def A2W.matchL (E : A2W.Entry) (k : ℕ) (L : ℤ × ℤ → Bool × (ℕ × ℕ)) : Bool :=
  ((L 0).2 == A2W.cnt [E.self]) &&
  A2W.ball.all (fun δ => (L (A2W.rot k δ)).2 == A2W.cnt ((E.rob.filter (fun r => r.1 = δ)).map Prod.snd)) &&
  E.walls.all (fun w => (L (A2W.rot k w.1)).1 == w.2)

/-- All entries with all rotations. -/
def A2W.pairs : List (A2W.Entry × ℕ) :=
  A2W.table.flatMap (fun E => [0, 1, 2, 3].map (fun k => (E, k)))

open MobilityMatters.Graphs in
/-- The output of an entry rotated by `k`. -/
def A2W.outOf (p : A2W.Entry × ℕ) : Fin 2 × RobotAct (ℤ × ℤ) :=
  (p.1.out, match p.1.dir with | none => .stay | some d => .step (A2W.rot p.2 d))

open MobilityMatters.Graphs in
/-- **The rule**: the first matching entry; otherwise keep the light and stay. -/
noncomputable def A2W.snake (v : HopView (ℤ × ℤ) (Fin 2)) : Fin 2 × RobotAct (ℤ × ℤ) :=
  match (A2W.pairs.filter (fun p => A2W.matchL p.1 p.2 (A2W.cellOf v))).head? with
  | some p => A2W.outOf p
  | none => (if 0 < (v.colours 0).count 1 then 1 else 0, .stay)

open MobilityMatters.Graphs in
theorem A2W.snake_eq (v : HopView (ℤ × ℤ) (Fin 2)) (o : Fin 2 × RobotAct (ℤ × ℤ))
    (h1 : ∀ p ∈ A2W.pairs, A2W.matchL p.1 p.2 (A2W.cellOf v) = true → A2W.outOf p = o)
    (h2 : ∃ p ∈ A2W.pairs, A2W.matchL p.1 p.2 (A2W.cellOf v) = true) : A2W.snake v = o := by
  unfold A2W.snake
  obtain ⟨p, hp, hm⟩ := h2
  cases h : (A2W.pairs.filter (fun p => A2W.matchL p.1 p.2 (A2W.cellOf v))).head? with
  | none =>
    rw [List.head?_eq_none_iff, List.filter_eq_nil_iff] at h
    exact absurd hm (h p hp)
  | some q =>
    have hq := List.mem_of_mem_head? h
    rw [List.mem_filter] at hq
    exact h1 q hq.1 hq.2

open MobilityMatters.Graphs in
theorem A2W.snake_none (v : HopView (ℤ × ℤ) (Fin 2))
    (h : ∀ p ∈ A2W.pairs, A2W.matchL p.1 p.2 (A2W.cellOf v) = false) :
    A2W.snake v = (if 0 < (v.colours 0).count 1 then 1 else 0, .stay) := by
  unfold A2W.snake
  have : A2W.pairs.filter (fun p => A2W.matchL p.1 p.2 (A2W.cellOf v)) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp; simp [h p hp]
  rw [this]; rfl

theorem A2W.matchL_abs (E : A2W.Entry) (k : ℕ) (W : ℤ × ℤ → Bool) (R : List ((ℤ × ℤ) × Fin 2)) :
    A2W.matchL E k (fun Δ => (W Δ, A2W.cnt ((R.filter (fun r => r.1 = Δ)).map Prod.snd))) =
      (A2W.robB E k R && A2W.wallB E k W) := rfl

/-! ### Rotations -/

open MobilityMatters.Assemble.GridEgo in
theorem A2W.qRot4 (v : ℤ × ℤ) : qRot^[4] v = v := by
  obtain ⟨x, y⟩ := v; simp [qRot]

open MobilityMatters.Assemble.GridEgo in
theorem A2W.rot_mod (n : ℕ) (v : ℤ × ℤ) : A2W.rot n v = A2W.rot (n % 4) v := by
  unfold A2W.rot
  conv_lhs => rw [← Nat.mod_add_div n 4, Function.iterate_add_apply]
  congr 1
  induction n / 4 with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ, Function.iterate_add_apply, A2W.qRot4, ih]

open MobilityMatters.Assemble.GridEgo in
theorem A2W.qRotInv_eq (v : ℤ × ℤ) : qRotInv v = qRot^[3] v := by
  obtain ⟨x, y⟩ := v; simp [qRot, qRotInv]

open MobilityMatters.Assemble.GridEgo in
theorem A2W.bwd_rot (f : GFrame) (hf : f.mirror = false) (k : ℕ) (v : ℤ × ℤ) :
    f.bwd (A2W.rot k v) = A2W.rot ((3 * f.turns.val + k) % 4) v := by
  rw [← A2W.rot_mod]
  unfold GFrame.bwd A2W.rot
  rw [hf]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have : ∀ n : ℕ, ∀ w : ℤ × ℤ, qRotInv^[n] w = qRot^[3 * n] w := by
    intro n
    induction n with
    | zero => intro w; rfl
    | succ m ih =>
      intro w
      rw [Function.iterate_succ_apply, ih, A2W.qRotInv_eq, ← Function.iterate_add_apply]
      ring_nf
  rw [this, Function.iterate_add_apply]

open MobilityMatters.Assemble.GridEgo in
theorem A2W.mNorm_rot (k : ℕ) (v : ℤ × ℤ) : mNorm (A2W.rot k v) = mNorm v := by
  unfold A2W.rot
  induction k generalizing v with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    obtain ⟨x, y⟩ := v; simp only [qRot, mNorm, Int.natAbs_neg]; omega

theorem A2W.rot_zero (k : ℕ) : A2W.rot k 0 = 0 := by
  unfold A2W.rot
  induction k with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply']; rw [ih]; rfl

open MobilityMatters.Assemble.GridEgo in
theorem A2W.table_norms : ∀ E ∈ A2W.table, ∀ w ∈ E.walls, mNorm w.1 ≤ 2 := by decide

open MobilityMatters.Assemble.GridEgo in
theorem A2W.ball_norms : ∀ δ ∈ A2W.ball, mNorm δ ≤ 2 := by decide

open MobilityMatters.Assemble.GridEgo in
theorem A2W.table_dirs : ∀ E ∈ A2W.table, ∀ d, E.dir = some d → mNorm d = 1 := by decide

theorem A2W.all_congr {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.all_cons]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

open MobilityMatters.Assemble.GridEgo in
/-- Matching depends only on the cells within distance two. -/
theorem A2W.matchL_congr (E : A2W.Entry) (hE : E ∈ A2W.table) (k k' : ℕ)
    (L L' : ℤ × ℤ → Bool × (ℕ × ℕ))
    (h : ∀ δ, mNorm δ ≤ 2 → L (A2W.rot k δ) = L' (A2W.rot k' δ)) :
    A2W.matchL E k L = A2W.matchL E k' L' := by
  unfold A2W.matchL
  have h0 : L 0 = L' 0 := by
    have := h 0 (by decide); rwa [A2W.rot_zero, A2W.rot_zero] at this
  rw [h0, A2W.all_congr (l := A2W.ball)
      (g := fun δ => (L' (A2W.rot k' δ)).2 == A2W.cnt ((E.rob.filter (fun r => r.1 = δ)).map Prod.snd))
      (fun δ hδ => by rw [h δ (A2W.ball_norms δ hδ)]),
    A2W.all_congr (l := E.walls) (g := fun w => (L' (A2W.rot k' w.1)).1 == w.2)
      (fun w hw => by rw [h w.1 (A2W.table_norms E hE w hw)])]


/-- A point of the plane is a node of the grid. -/
abbrev A2W.InG (a b : ℕ) (p : ℤ × ℤ) : Prop := 0 ≤ p.1 ∧ p.1 < a ∧ 0 ≤ p.2 ∧ p.2 < b

open MobilityMatters.Assemble.GridEgo in
theorem A2W.inG_gAx {a b : ℕ} (w : Fin a × Fin b) : A2W.InG a b (gAx w) := by
  have := w.1.isLt; have := w.2.isLt
  simp only [A2W.InG, gAx]; omega

/-- The node at a point of the grid. -/
def A2W.nodeAt {a b : ℕ} (p : ℤ × ℤ) (h : A2W.InG a b p) : Fin a × Fin b :=
  (⟨p.1.toNat, by obtain ⟨h1, h2, -, -⟩ := h; omega⟩, ⟨p.2.toNat, by obtain ⟨-, -, h3, h4⟩ := h; omega⟩)

open MobilityMatters.Assemble.GridEgo in
theorem A2W.gAx_nodeAt {a b : ℕ} (p : ℤ × ℤ) (h : A2W.InG a b p) : gAx (A2W.nodeAt p h) = p := by
  obtain ⟨x, y⟩ := p
  simp only [gAx, A2W.nodeAt, Prod.mk.injEq]
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  omega

open MobilityMatters.Assemble.GridEgo in
theorem A2W.mNorm_bwd (f : GFrame) (v : ℤ × ℤ) : mNorm (f.bwd v) = mNorm v := by
  rw [← GFrame.mNorm_fwd f (f.bwd v), GFrame.fwd_bwd]

open MobilityMatters.Assemble.GridEgo in
theorem A2W.fwd_eq_iff (f : GFrame) (x δ : ℤ × ℤ) : f.fwd x = δ ↔ x = f.bwd δ :=
  ⟨fun h => h ▸ (GFrame.bwd_fwd f x).symm, fun h => h ▸ GFrame.fwd_bwd f δ⟩

theorem A2W.mcnt_coe (l : List (Fin 2)) : A2W.mcnt (l : Multiset (Fin 2)) = A2W.cnt l := by
  simp [A2W.mcnt, A2W.cnt]

open MobilityMatters.Assemble.GridEgo in
/-- **What a robot reads at a local offset**, in absolute terms. -/
theorem A2W.cell_view {a b : ℕ} (adv : Fin 3 → GFrame) (cfg : Fin 3 → (Fin a × Fin b) × Fin 2)
    (i : Fin 3) (δ : ℤ × ℤ) (hδ : mNorm δ ≤ 2) :
    A2W.cellOf (egoView a b 2 adv cfg i) δ =
      (decide (A2W.InG a b (gAx (cfg i).1 + (adv i).bwd δ)),
       A2W.cnt ((((List.finRange 3).map (fun k => (gAx (cfg k).1 - gAx (cfg i).1, (cfg k).2))).filter
          (fun r => r.1 = (adv i).bwd δ)).map Prod.snd)) := by
  unfold A2W.cellOf
  congr 1
  · rw [decide_eq_decide]
    simp only [egoView, Set.mem_ofPred_eq, A2W.fwd_eq_iff]
    constructor
    · rintro ⟨w, -, hw⟩
      rw [← hw, add_sub_cancel]; exact A2W.inG_gAx w
    · intro h
      refine ⟨A2W.nodeAt _ h, ?_, ?_⟩
      · rw [A2W.gAx_nodeAt, add_sub_cancel_left, A2W.mNorm_bwd]; exact hδ
      · rw [A2W.gAx_nodeAt, add_sub_cancel_left]
  · simp only [egoView]
    rw [Finset.filter_val, Finset.val_univ_fin, Multiset.filter_coe, Multiset.map_coe, A2W.mcnt_coe,
      List.filter_map, List.map_map]
    congr 2
    apply List.filter_congr
    intro j _
    simp only [Function.comp_apply, A2W.fwd_eq_iff, decide_eq_decide]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h, A2W.mNorm_bwd]; exact hδ, h⟩


/-! ### The train -/

/-- A state of the tour: head base `(x, y)`, heading east `e`, next row below `dn`, phase,
and whether robot `0` is the head. -/
structure A2W.St where
  x : ℤ
  y : ℤ
  e : Bool
  dn : Bool
  ph : A2W.Ph
  sw : Bool

/-- The base point. -/
def A2W.base (s : A2W.St) : ℤ × ℤ := (s.x, s.y)

/-- The position of robot `i`. -/
def A2W.posS (s : A2W.St) (i : Fin 3) : ℤ × ℤ :=
  A2W.base s + A2W.tA s.e s.dn (A2W.off s.ph (A2W.role s.sw i))

/-- The colour of robot `i`. -/
def A2W.colS (s : A2W.St) (i : Fin 3) : Fin 2 := A2W.colR s.ph (xor s.e s.dn) (A2W.role s.sw i)

/-- A node in train coordinates exists. -/
def A2W.inTb (a b : ℕ) (s : A2W.St) (o : ℤ × ℤ) : Bool :=
  decide (A2W.InG a b (A2W.base s + A2W.tA s.e s.dn o))

/-- The next state of the tour. -/
def A2W.nxt (a b : ℕ) (s : A2W.St) : A2W.St :=
  match s.ph with
  | .C => if A2W.inTb a b s (1, 0) then ⟨s.x, s.y, s.e, s.dn, .S1, s.sw⟩
      else if A2W.inTb a b s (0, 1) then ⟨s.x, s.y, s.e, s.dn, .U1, s.sw⟩
      else ⟨s.x, s.y, s.e, s.dn, .V1, s.sw⟩
  | .S1 => ⟨s.x, s.y, s.e, s.dn, .S2, s.sw⟩
  | .S2 => ⟨s.x + (A2W.tA s.e s.dn (1, 0)).1, s.y, s.e, s.dn, .C, s.sw⟩
  | .U1 => ⟨s.x, s.y, s.e, s.dn, .U2, s.sw⟩
  | .U2 => ⟨s.x + (A2W.tA s.e s.dn (-2, 1)).1, s.y + (A2W.tA s.e s.dn (-2, 1)).2, !s.e, s.dn, .C, !s.sw⟩
  | .V1 => ⟨s.x + (A2W.tA s.e s.dn (-2, 0)).1, s.y, !s.e, !s.dn, .C, !s.sw⟩

/-- The role of the unique enabled robot. -/
def A2W.enRole (a b : ℕ) (s : A2W.St) : A2W.Role :=
  match s.ph with
  | .C => if A2W.inTb a b s (1, 0) then .H else if A2W.inTb a b s (0, 1) then .M else .H
  | .S1 => .M
  | .S2 => .R
  | .U1 => .H
  | .U2 => .R
  | .V1 => .R

/-- The robot with a role. -/
def A2W.idxOf (sw : Bool) (r : A2W.Role) : Fin 3 :=
  match sw, r with
  | true, .H => 0 | true, .M => 1 | true, .R => 2
  | false, .H => 2 | false, .M => 1 | false, .R => 0

theorem A2W.role_idxOf (sw : Bool) (r : A2W.Role) : A2W.role sw (A2W.idxOf sw r) = r := by
  cases sw <;> cases r <;> rfl

theorem A2W.idxOf_role (sw : Bool) (i : Fin 3) : A2W.idxOf sw (A2W.role sw i) = i := by
  cases sw <;> fin_cases i <;> rfl

/-- The enabled robot. -/
def A2W.en (a b : ℕ) (s : A2W.St) : Fin 3 := A2W.idxOf s.sw (A2W.enRole a b s)

/-- The invariant of the tour. -/
def A2W.Inv (a b : ℕ) (s : A2W.St) : Prop :=
  3 ≤ a ∧ 3 ≤ b ∧ A2W.inTb a b s (0, 0) = true ∧ A2W.inTb a b s (-2, 0) = true ∧
  match s.ph with
  | .C => True
  | .S1 => A2W.inTb a b s (1, 0) = true
  | .S2 => A2W.inTb a b s (1, 0) = true
  | .U1 => A2W.inTb a b s (1, 0) = false ∧ A2W.inTb a b s (0, 1) = true
  | .U2 => A2W.inTb a b s (1, 0) = false ∧ A2W.inTb a b s (0, 1) = true
  | .V1 => A2W.inTb a b s (1, 0) = false ∧ A2W.inTb a b s (0, 1) = false

/-- Unfolding `inTb` with explicit orientation. -/
theorem A2W.inTb_iff (a b : ℕ) (s : A2W.St) (u v : ℤ) :
    A2W.inTb a b s (u, v) = true ↔
      0 ≤ s.x + (if s.e then u else -u) ∧ s.x + (if s.e then u else -u) < a ∧
      0 ≤ s.y + (if s.dn then -v else v) ∧ s.y + (if s.dn then -v else v) < b := by
  simp [A2W.inTb, A2W.InG, A2W.base, A2W.tA]

theorem A2W.inTb_false (a b : ℕ) (s : A2W.St) (u v : ℤ) :
    A2W.inTb a b s (u, v) = false ↔ ¬ A2W.inTb a b s (u, v) = true := by
  simp

theorem A2W.inT_mix {a b : ℕ} {s : A2W.St} {u1 v1 u2 v2 : ℤ} (h1 : A2W.inTb a b s (u1, v1) = true)
    (h2 : A2W.inTb a b s (u2, v2) = true) : A2W.inTb a b s (u1, v2) = true := by
  rw [A2W.inTb_iff] at *; omega

theorem A2W.inT_mid {a b : ℕ} {s : A2W.St} (h0 : A2W.inTb a b s (0, 0) = true)
    (h2 : A2W.inTb a b s (-2, 0) = true) : A2W.inTb a b s (-1, 0) = true := by
  rw [A2W.inTb_iff] at *; split_ifs at * <;> omega

theorem A2W.inT_back {a b : ℕ} {s : A2W.St} (hb : 3 ≤ b) (h0 : A2W.inTb a b s (0, 0) = true)
    (h1 : A2W.inTb a b s (0, 1) = false) : A2W.inTb a b s (0, -1) = true := by
  rw [A2W.inTb_false, A2W.inTb_iff] at h1; rw [A2W.inTb_iff] at *; split_ifs at * <;> omega

theorem A2W.inv_nxt {a b : ℕ} {s : A2W.St} (h : A2W.Inv a b s) : A2W.Inv a b (A2W.nxt a b s) := by
  obtain ⟨x, y, e, dn, ph, sw⟩ := s
  obtain ⟨ha, hb, h0, h2, hp⟩ := h
  cases ph <;> simp only [A2W.nxt]
  · by_cases n1 : A2W.inTb a b ⟨x, y, e, dn, .C, sw⟩ (1, 0) = true
    · simp only [n1, ↓reduceIte]; exact ⟨ha, hb, h0, h2, n1⟩
    · simp only [Bool.not_eq_true] at n1
      by_cases n2 : A2W.inTb a b ⟨x, y, e, dn, .C, sw⟩ (0, 1) = true
      · simp only [n1, n2, ↓reduceIte, Bool.false_eq_true]; exact ⟨ha, hb, h0, h2, n1, n2⟩
      · simp only [Bool.not_eq_true] at n2
        simp only [n1, n2, ↓reduceIte, Bool.false_eq_true]; exact ⟨ha, hb, h0, h2, n1, n2⟩
  all_goals
    dsimp only at hp
    simp only [A2W.Inv, A2W.inTb_false, A2W.inTb_iff] at hp h0 h2 ⊢
    cases e <;> cases dn <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      Bool.not_true, A2W.tA, and_true] at hp h0 h2 ⊢ <;> omega

theorem A2W.posS_inG {a b : ℕ} {s : A2W.St} (h : A2W.Inv a b s) (i : Fin 3) :
    A2W.InG a b (A2W.posS s i) := by
  have key : ∀ r, A2W.inTb a b s (A2W.off s.ph r) = true := by
    obtain ⟨x, y, e, dn, ph, sw⟩ := s
    obtain ⟨ha, hb, h0, h2, hp⟩ := h
    dsimp only at hp
    have hm := A2W.inT_mid h0 h2
    intro r
    cases ph <;> cases r <;> simp only [A2W.off]
    all_goals first
      | exact h0 | exact h2 | exact hm | exact hp | exact hp.2
      | exact A2W.inT_mix hm hp.2
  unfold A2W.posS
  simpa only [A2W.inTb, decide_eq_true_eq] using key (A2W.role s.sw i)

/-- Robots other than the enabled one keep their place and colour. -/
theorem A2W.nxt_other (a b : ℕ) (s : A2W.St) (j : Fin 3) (hj : A2W.role s.sw j ≠ A2W.enRole a b s) :
    A2W.posS (A2W.nxt a b s) j = A2W.posS s j ∧ A2W.colS (A2W.nxt a b s) j = A2W.colS s j := by
  obtain ⟨x, y, e, dn, ph, sw⟩ := s
  cases ph <;> simp only [A2W.nxt, A2W.enRole] at hj ⊢
  · split_ifs at hj ⊢ <;> cases e <;> cases dn <;> cases sw <;> fin_cases j <;>
      simp_all [A2W.posS, A2W.colS, A2W.base, A2W.tA, A2W.role, A2W.off, A2W.colR]
  all_goals cases e <;> cases dn <;> cases sw <;> fin_cases j <;>
      simp_all [A2W.posS, A2W.colS, A2W.base, A2W.tA, A2W.role, A2W.off, A2W.colR] <;> omega

theorem A2W.role_flip (sw : Bool) (r : A2W.Role) :
    A2W.role (!sw) (A2W.idxOf sw r) = (match r with | .H => .R | .M => .M | .R => .H) := by
  cases sw <;> cases r <;> rfl

/-- Finishing a position/colour goal. -/
theorem A2W.pos_fin (x y : ℤ) (e dn : Bool) (o d : ℤ × ℤ) (x' y' : ℤ) (e' dn' : Bool) (o' : ℤ × ℤ)
    (h : (x, y) + A2W.tA e dn (o + d) = (x', y') + A2W.tA e' dn' o') :
    (x, y) + A2W.tA e dn (o + d) = (x', y') + A2W.tA e' dn' o' := h

/-- **The wall analysis**: which table outputs are possible, in train coordinates. -/
theorem A2W.spec_ok1 {a b : ℕ} {s : A2W.St} (hinv : A2W.Inv a b s) (r : A2W.Role) :
    ∀ w ∈ A2W.spec s.ph (xor s.e s.dn) r, (∀ q ∈ w.1, A2W.inTb a b s q.1 = q.2) →
      r = A2W.enRole a b s ∧ w.2.1 = A2W.colS (A2W.nxt a b s) (A2W.idxOf s.sw r) ∧
      A2W.base s + A2W.tA s.e s.dn (A2W.off s.ph r + w.2.2.getD 0) =
        A2W.posS (A2W.nxt a b s) (A2W.idxOf s.sw r) := by
  obtain ⟨x, y, e, dn, ph, sw⟩ := s
  obtain ⟨ha, hb, h0, h2, hp⟩ := hinv
  intro w hw hwall
  cases ph <;> cases r <;> simp only [A2W.spec, List.mem_cons, List.not_mem_nil, or_false] at hw
  case C.H =>
    rcases hw with rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hwall
      obtain ⟨n1, n2⟩ := hwall
      simp only [A2W.enRole, A2W.nxt, n1, n2, Bool.false_eq_true, ↓reduceIte, A2W.colS, A2W.posS,
        A2W.role_idxOf]
      simp [A2W.off, A2W.base, A2W.colR]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hwall
      simp only [A2W.enRole, A2W.nxt, hwall, ↓reduceIte, A2W.colS, A2W.posS, A2W.role_idxOf]
      simp [A2W.off, A2W.base, A2W.colR]
  case C.M =>
    subst hw
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hwall
    obtain ⟨n1, m1⟩ := hwall
    have h01 : A2W.inTb a b ⟨x, y, e, dn, .C, sw⟩ (0, 1) = true := A2W.inT_mix h0 m1
    simp only [A2W.enRole, A2W.nxt, n1, h01, Bool.false_eq_true, ↓reduceIte, A2W.colS, A2W.posS,
      A2W.role_idxOf]
    simp [A2W.off, A2W.base, A2W.colR]
  case S1.M =>
    subst hw
    simp only [A2W.enRole, A2W.nxt, A2W.colS, A2W.posS, A2W.role_idxOf]
    simp [A2W.off, A2W.base, A2W.colR]
  case S2.R =>
    subst hw
    simp only [A2W.enRole, A2W.nxt, A2W.colS, A2W.posS, A2W.role_idxOf]
    refine ⟨by trivial, by trivial, ?_⟩
    cases e <;> cases dn <;> simp [A2W.off, A2W.tA, A2W.base] <;> omega
  case U1.H =>
    subst hw
    simp only [A2W.enRole, A2W.nxt, A2W.colS, A2W.posS, A2W.role_idxOf]
    simp [A2W.off, A2W.base, A2W.colR]
  case U2.R =>
    subst hw
    simp only [A2W.enRole, A2W.nxt, A2W.colS, A2W.posS, A2W.role_flip]
    refine ⟨by trivial, by trivial, ?_⟩
    cases e <;> cases dn <;> simp [A2W.off, A2W.tA, A2W.base]
  case V1.H =>
    subst hw
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hwall
    rw [A2W.inT_back hb h0 hp.2] at hwall
    exact absurd hwall (by decide)
  case V1.R =>
    subst hw
    simp only [A2W.enRole, A2W.nxt, A2W.colS, A2W.posS, A2W.role_flip]
    refine ⟨by trivial, by trivial, ?_⟩
    cases e <;> cases dn <;> simp [A2W.off, A2W.tA, A2W.base]

theorem A2W.spec_ok2 {a b : ℕ} {s : A2W.St} (hinv : A2W.Inv a b s) :
    ∃ w ∈ A2W.spec s.ph (xor s.e s.dn) (A2W.enRole a b s),
      ∀ q ∈ w.1, A2W.inTb a b s q.1 = q.2 := by
  obtain ⟨x, y, e, dn, ph, sw⟩ := s
  obtain ⟨ha, hb, h0, h2, hp⟩ := hinv
  cases ph <;> simp only [A2W.enRole]
  case C =>
    by_cases n1 : A2W.inTb a b ⟨x, y, e, dn, .C, sw⟩ (1, 0) = true
    · simp only [n1, ↓reduceIte]
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simpa using n1⟩
    · simp only [Bool.not_eq_true] at n1
      by_cases n2 : A2W.inTb a b ⟨x, y, e, dn, .C, sw⟩ (0, 1) = true
      · simp only [n1, n2, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, List.mem_cons_self, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨n1, A2W.inT_mix (A2W.inT_mid h0 h2) n2⟩
      · simp only [Bool.not_eq_true] at n2
        simp only [n1, n2, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, List.mem_cons_self, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨n1, n2⟩
  case V1 =>
    refine ⟨_, List.mem_cons_self, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    cases h : A2W.inTb a b ⟨x, y, e, dn, .V1, sw⟩ (-2, 1)
    · rfl
    · exact absurd (A2W.inT_mix h0 h) (by rw [hp.2]; exact Bool.false_ne_true)
  all_goals exact ⟨_, List.mem_cons_self, by simp⟩

theorem A2W.tA_add (e dn : Bool) (u v : ℤ × ℤ) : A2W.tA e dn (u + v) = A2W.tA e dn u + A2W.tA e dn v := by
  obtain ⟨u1, u2⟩ := u; obtain ⟨v1, v2⟩ := v
  cases e <;> cases dn <;> ext <;> simp [A2W.tA] <;> ring

theorem A2W.tA_tA (e dn : Bool) (u : ℤ × ℤ) : A2W.tA e dn (A2W.tA e dn u) = u := by
  obtain ⟨u1, u2⟩ := u
  cases e <;> cases dn <;> simp [A2W.tA]

theorem A2W.relIdx_self : ∀ e dn : Bool, ∀ ph ∈ [A2W.Ph.C, .S1, .S2, .U1, .U2, .V1], ∀ sw : Bool,
    ∀ i : Fin 3, (((A2W.relIdx e dn ph sw i).filter (fun r => r.1 = 0)).map Prod.snd) =
      [A2W.colR ph (xor e dn) (A2W.role sw i)] := by
  decide

theorem A2W.ph_mem (ph : A2W.Ph) : ph ∈ [A2W.Ph.C, .S1, .S2, .U1, .U2, .V1] := by
  cases ph <;> simp

theorem A2W.pairs_mem {p : A2W.Entry × ℕ} (hp : p ∈ A2W.pairs) :
    p.1 ∈ A2W.table ∧ p.2 ∈ [0, 1, 2, 3] := by
  unfold A2W.pairs at hp
  rw [List.mem_flatMap] at hp
  obtain ⟨E, hE, hk⟩ := hp
  rw [List.mem_map] at hk
  obtain ⟨k, hk, rfl⟩ := hk
  exact ⟨hE, hk⟩

theorem A2W.mem_pairs {E : A2W.Entry} {k : ℕ} (hE : E ∈ A2W.table) (hk : k ∈ [0, 1, 2, 3]) :
    (E, k) ∈ A2W.pairs := by
  unfold A2W.pairs
  rw [List.mem_flatMap]
  exact ⟨E, hE, List.mem_map.mpr ⟨k, hk, rfl⟩⟩

theorem A2W.mod4_mem (n : ℕ) : n % 4 ∈ [0, 1, 2, 3] := by
  have : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases (n % 4) <;> simp

open MobilityMatters.Assemble.GridEgo in
/-- **The match seen through any rotation frame is the absolute match.** -/
theorem A2W.match_transfer {a b : ℕ} {s : A2W.St} {cfg : Fin 3 → (Fin a × Fin b) × Fin 2}
    (hpos : ∀ k, gAx (cfg k).1 = A2W.posS s k) (hcol : ∀ k, (cfg k).2 = A2W.colS s k)
    (adv : Fin 3 → GFrame) (i : Fin 3) (hor : (adv i).mirror = false)
    (E : A2W.Entry) (hE : E ∈ A2W.table) (k : ℕ) :
    A2W.matchL E k (A2W.cellOf (egoView a b 2 adv cfg i)) =
      (A2W.robB E ((3 * (adv i).turns.val + k) % 4) (A2W.relIdx s.e s.dn s.ph s.sw i) &&
        (A2W.twalls s.e s.dn (A2W.off s.ph (A2W.role s.sw i)) E ((3 * (adv i).turns.val + k) % 4)).all
          (fun q => A2W.inTb a b s q.1 == q.2)) := by
  set k' := (3 * (adv i).turns.val + k) % 4
  have hR : ((List.finRange 3).map (fun j => (gAx (cfg j).1 - gAx (cfg i).1, (cfg j).2))) =
      A2W.relIdx s.e s.dn s.ph s.sw i := by
    unfold A2W.relIdx
    apply List.map_congr_left
    intro j _
    rw [hpos, hpos, hcol]
    simp only [A2W.posS, A2W.colS, add_sub_add_left_eq_sub]
  rw [A2W.matchL_congr E hE k k' _
    (fun Δ => (A2W.inTb a b s (A2W.off s.ph (A2W.role s.sw i) + A2W.tA s.e s.dn Δ),
      A2W.cnt (((A2W.relIdx s.e s.dn s.ph s.sw i).filter (fun r => r.1 = Δ)).map Prod.snd)))]
  · rw [A2W.matchL_abs]
    congr 1
    unfold A2W.wallB A2W.twalls
    rw [List.all_map]
    rfl
  · intro δ hδ
    rw [A2W.cell_view adv cfg i _ (by rw [A2W.mNorm_rot]; exact hδ), A2W.bwd_rot _ hor, hR, hpos]
    congr 1
    simp only [A2W.inTb, A2W.posS, A2W.tA_add, A2W.tA_tA, add_assoc]
    rfl

theorem A2W.getD_tA (e dn : Bool) (o : ℤ × ℤ) (dir : Option (ℤ × ℤ)) (k : ℕ) :
    A2W.tA e dn (o + (dir.map (fun d => A2W.tA e dn (A2W.rot k d))).getD 0) =
      A2W.tA e dn o + (dir.map (A2W.rot k)).getD 0 := by
  cases dir with
  | none => simp only [Option.map_none, Option.getD_none, add_zero]
  | some d => simp only [Option.map_some, Option.getD_some, A2W.tA_add, A2W.tA_tA]

open MobilityMatters.Assemble.GridEgo in
theorem A2W.bwd_zero (f : GFrame) : f.bwd 0 = 0 := by
  have := GFrame.bwd_fwd f 0
  rwa [GFrame.fwd_zero] at this

open MobilityMatters.Assemble.GridEgo in
/-- **One robot in one round**: its new colour and node are those of the next state. -/
theorem A2W.snake_robot {a b : ℕ} {s : A2W.St} {cfg : Fin 3 → (Fin a × Fin b) × Fin 2}
    (hinv : A2W.Inv a b s)
    (hpos : ∀ k, gAx (cfg k).1 = A2W.posS s k) (hcol : ∀ k, (cfg k).2 = A2W.colS s k)
    (adv : Fin 3 → GFrame) (i : Fin 3) (hor : (adv i).mirror = false) :
    (A2W.snake (egoView a b 2 adv cfg i)).1 = A2W.colS (A2W.nxt a b s) i ∧
    gAx ((egoSystem a b 2 (Fin 2) 3).move adv cfg i (A2W.snake (egoView a b 2 adv cfg i)).2) =
      A2W.posS (A2W.nxt a b s) i := by
  set v := egoView a b 2 adv cfg i with hv
  have hm : ∀ p ∈ A2W.pairs, A2W.matchL p.1 p.2 (A2W.cellOf v) = true →
      A2W.role s.sw i = A2W.enRole a b s ∧ p.1.out = A2W.colS (A2W.nxt a b s) i ∧
      A2W.posS s i + ((p.1.dir.map (A2W.rot ((3 * (adv i).turns.val + p.2) % 4))).getD 0) =
        A2W.posS (A2W.nxt a b s) i := by
    intro p hp hmat
    obtain ⟨hE, hk⟩ := A2W.pairs_mem hp
    rw [A2W.match_transfer hpos hcol adv i hor p.1 hE p.2, Bool.and_eq_true, List.all_eq_true] at hmat
    obtain ⟨hrob, hwall⟩ := hmat
    have hspec := A2W.spec_complete s.e s.dn s.ph (A2W.ph_mem _) s.sw i p.1 hE _
      (A2W.mod4_mem _) hrob
    have := A2W.spec_ok1 hinv (A2W.role s.sw i) _ hspec (fun q hq => by simpa using hwall q hq)
    rw [A2W.idxOf_role] at this
    obtain ⟨h1, h2, h3⟩ := this
    refine ⟨h1, h2, ?_⟩
    rw [← h3]
    simp only [A2W.tdir, A2W.posS, add_assoc, A2W.getD_tA]
  by_cases hen : A2W.role s.sw i = A2W.enRole a b s
  · obtain ⟨w, hw, hwall⟩ := A2W.spec_ok2 hinv
    rw [← hen] at hw
    obtain ⟨E0, hE0, k0, hk0, hrob0, heq0⟩ :=
      A2W.spec_sound s.e s.dn s.ph (A2W.ph_mem _) s.sw i w hw
    have hk0' : k0 < 4 := by simp at hk0; omega
    have hk' : (3 * (adv i).turns.val + (k0 + (adv i).turns.val) % 4) % 4 = k0 := by omega
    have hmatch0 : A2W.matchL E0 ((k0 + (adv i).turns.val) % 4) (A2W.cellOf v) = true := by
      rw [A2W.match_transfer hpos hcol adv i hor E0 hE0, hk', hrob0, Bool.true_and,
        List.all_eq_true]
      intro q hq
      rw [show A2W.twalls s.e s.dn (A2W.off s.ph (A2W.role s.sw i)) E0 k0 = w.1 by rw [← heq0]] at hq
      simp [hwall q hq]
    have hp0 := hm _ (A2W.mem_pairs hE0 (A2W.mod4_mem _)) hmatch0
    simp only [hk'] at hp0
    set o : Fin 2 × MobilityMatters.Graphs.RobotAct (ℤ × ℤ) :=
      (A2W.colS (A2W.nxt a b s) i, if A2W.posS (A2W.nxt a b s) i = A2W.posS s i then .stay
        else .step ((adv i).fwd (A2W.posS (A2W.nxt a b s) i - A2W.posS s i))) with ho
    have hsn : A2W.snake v = o := by
      apply A2W.snake_eq v o _ ⟨_, A2W.mem_pairs hE0 (A2W.mod4_mem _), hmatch0⟩
      intro p hp hmat
      obtain ⟨-, hout, hps⟩ := hm p hp hmat
      obtain ⟨hE, -⟩ := A2W.pairs_mem hp
      unfold A2W.outOf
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
        have hn : mNorm (A2W.rot ((3 * (adv i).turns.val + p.2) % 4) d) = 1 := by
          rw [A2W.mNorm_rot]; exact A2W.table_dirs _ hE d hd
        have hne : A2W.posS (A2W.nxt a b s) i ≠ A2W.posS s i := by
          intro h; rw [h] at hps
          have : A2W.rot ((3 * (adv i).turns.val + p.2) % 4) d = 0 := by
            have := congrArg (fun z => z - A2W.posS s i) hps
            simpa using this
          rw [this] at hn; simp [mNorm] at hn
        rw [ite_eq_right hne, ← hps, add_sub_cancel_left, ← A2W.bwd_rot _ hor, GFrame.fwd_bwd]
    rw [hsn]
    refine ⟨rfl, ?_⟩
    by_cases hst : A2W.posS (A2W.nxt a b s) i = A2W.posS s i
    · simp only [ho, ite_eq_left hst]
      show gAx (cfg i).1 = _
      rw [hpos, hst]
    · simp only [ho, ite_eq_right hst]
      set D := A2W.posS (A2W.nxt a b s) i - A2W.posS s i with hD
      have hnD : mNorm D = 1 := by
        cases hd : E0.dir with
        | none =>
          rw [hd] at hp0
          simp only [Option.map_none, Option.getD_none, add_zero] at hp0
          exact absurd hp0.2.2.symm hst
        | some d =>
          rw [hd] at hp0
          simp only [Option.map_some, Option.getD_some] at hp0
          rw [hD, ← hp0.2.2, add_sub_cancel_left, A2W.mNorm_rot]
          exact A2W.table_dirs _ hE0 d hd
      have hin := A2W.posS_inG (A2W.inv_nxt hinv) i
      have hw0 : gAx (A2W.nodeAt _ hin) - gAx (cfg i).1 = D := by rw [A2W.gAx_nodeAt, hpos]
      have hex : ∃ w : Fin a × Fin b, mNorm (gAx w - gAx (cfg i).1) = 1 ∧
          (adv i).fwd (gAx w - gAx (cfg i).1) = (adv i).fwd D :=
        ⟨_, by rw [hw0]; exact hnD, by rw [hw0]⟩
      show gAx (dite _ _ _) = _
      rw [dite_eq_left hex]
      have hs := (Classical.choose_spec hex).2
      have h' : gAx (Classical.choose hex) - gAx (cfg i).1 = D := GFrame.fwd_injective _ hs
      have h'' : gAx (Classical.choose hex) = D + gAx (cfg i).1 := eq_add_of_sub_eq h'
      rw [h'', hD, hpos, sub_add_cancel]
  · have hnone : ∀ p ∈ A2W.pairs, A2W.matchL p.1 p.2 (A2W.cellOf v) = false := by
      intro p hp
      cases h : A2W.matchL p.1 p.2 (A2W.cellOf v)
      · rfl
      · exact absurd (hm p hp h).1 hen
    obtain ⟨hpn, hcn⟩ := A2W.nxt_other a b s i hen
    rw [A2W.snake_none v hnone, hpn, hcn]
    refine ⟨?_, ?_⟩
    · have h0 := A2W.cell_view adv cfg i 0 (by decide)
      have hR : ((List.finRange 3).map (fun j => (gAx (cfg j).1 - gAx (cfg i).1, (cfg j).2))) =
          A2W.relIdx s.e s.dn s.ph s.sw i := by
        unfold A2W.relIdx
        apply List.map_congr_left
        intro j _
        rw [hpos, hpos, hcol]
        simp only [A2W.posS, A2W.colS, add_sub_add_left_eq_sub]
      rw [hR, A2W.bwd_zero, A2W.relIdx_self _ _ _ (A2W.ph_mem _)] at h0
      have h1 : (v.colours 0).count 1 = [A2W.colS s i].count 1 := by
        have := congrArg (fun z => z.2.2) h0
        simpa [A2W.cellOf, A2W.mcnt, A2W.cnt, A2W.colS] using this
      rw [h1]
      generalize A2W.colS s i = c
      fin_cases c <;> rfl
    · show gAx (cfg i).1 = _
      exact hpos i

open MobilityMatters.Common MobilityMatters.Assemble.GridEgo in
/-- A configuration realises a state of the tour. -/
def A2W.Real (a b : ℕ) (s : A2W.St) (c : Configuration (egoSystem a b 2 (Fin 2) 3) (Fin 1)) : Prop :=
  A2W.Inv a b s ∧ ∀ i, gAx (c i).1.1 = A2W.posS s i ∧ (c i).1.2 = A2W.colS s i

theorem A2W.en_iff (a b : ℕ) (s : A2W.St) (j : Fin 3) :
    A2W.role s.sw j = A2W.enRole a b s ↔ j = A2W.en a b s := by
  constructor
  · intro h; rw [A2W.en, ← h, A2W.idxOf_role]
  · intro h; rw [h, A2W.en, A2W.role_idxOf]

open MobilityMatters.Common MobilityMatters.Assemble.GridEgo in
/-- **One round**: the configuration follows the tour through the unique enabled robot. -/
theorem A2W.round {a b : ℕ} {s : A2W.St} (d0 : Fin 2)
    (c : Configuration (egoSystem a b 2 (Fin 2) 3) (Fin 1))
    (hR : A2W.Real a b s c) (act : Set (Fin 3)) (adv : Fin 3 → GFrame)
    (hor : ∀ i, (adv i).Oriented) :
    (A2W.en a b s ∈ act → A2W.Real a b (A2W.nxt a b s)
      (step (egoSystem a b 2 (Fin 2) 3)
        { init := (0 : Fin 1), initLight := d0, compute := fun _ v => (0, A2W.snake v) } act adv c)) ∧
    (A2W.en a b s ∉ act →
      step (egoSystem a b 2 (Fin 2) 3)
        { init := (0 : Fin 1), initLight := d0, compute := fun _ v => (0, A2W.snake v) } act adv c = c) := by
  obtain ⟨hinv, hc⟩ := hR
  have hpos : ∀ k, gAx (c k).1.1 = A2W.posS s k := fun k => (hc k).1
  have hcol : ∀ k, (c k).1.2 = A2W.colS s k := fun k => (hc k).2
  have key := fun j => A2W.snake_robot (cfg := fun k => (c k).1) hinv hpos hcol adv j (hor j)
  constructor
  · intro hen
    refine ⟨A2W.inv_nxt hinv, fun j => ?_⟩
    by_cases hj : j ∈ act
    · simp only [step, hj, ↓reduceIte]
      exact ⟨(key j).2, (key j).1⟩
    · simp only [step, hj, ↓reduceIte]
      have hne : A2W.role s.sw j ≠ A2W.enRole a b s := fun h => by
        rw [(A2W.en_iff a b s j).1 h] at hj; exact hj hen
      obtain ⟨h1, h2⟩ := A2W.nxt_other a b s j hne
      rw [h1, h2]; exact hc j
  · intro hen
    funext j
    by_cases hj : j ∈ act
    · have hne : A2W.role s.sw j ≠ A2W.enRole a b s := by
        exact fun h => hen ((A2W.en_iff a b s j).1 h ▸ hj)
      obtain ⟨h1, h2⟩ := A2W.nxt_other a b s j hne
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

open MobilityMatters.Common MobilityMatters.Assemble.GridEgo in
/-- **The fair run follows the tour.** -/
theorem A2W.run {a b : ℕ} (d0 : Fin 2)
    (e : Execution (egoSystem a b 2 (Fin 2) 3)
      { init := (0 : Fin 1), initLight := d0, compute := fun _ v => (0, A2W.snake v) })
    (s0 : A2W.St) (h0 : A2W.Real a b s0 (e.conf 0)) (hfair : e.sched.Fair)
    (hor : ∀ t i, (e.adv t i).Oriented) :
    ∀ n, ∃ t ≥ n, A2W.Real a b ((A2W.nxt a b)^[n] s0) (e.conf t) := by
  intro n
  induction n with
  | zero => exact ⟨0, le_rfl, h0⟩
  | succ n ih =>
    obtain ⟨t, htn, hR⟩ := ih
    set s := (A2W.nxt a b)^[n] s0
    have hex : ∃ t', t ≤ t' ∧ A2W.en a b s ∈ e.sched t' := by
      obtain ⟨t', h1, h2⟩ := hfair (A2W.en a b s) t
      exact ⟨t', h1, h2⟩
    classical
    let t' := Nat.find hex
    have ht' : t ≤ t' ∧ A2W.en a b s ∈ e.sched t' := Nat.find_spec hex
    have hconst : ∀ m, t + m ≤ t' → e.conf (t + m) = e.conf t := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro hm
        have hlt : t + m < t' := by omega
        have hnot : A2W.en a b s ∉ e.sched (t + m) := by
          intro hin
          exact Nat.find_min hex hlt ⟨by omega, hin⟩
        have hRm : A2W.Real a b s (e.conf (t + m)) := by rw [ihm (by omega)]; exact hR
        rw [← ihm (by omega), ← add_assoc, e.step_eq]
        exact (A2W.round d0 _ hRm _ _ (hor (t + m))).2 hnot
    have hRt' : A2W.Real a b s (e.conf t') := by
      have := hconst (t' - t) (by omega)
      rw [show t + (t' - t) = t' by omega] at this
      rw [this]; exact hR
    refine ⟨t' + 1, by omega, ?_⟩
    rw [Function.iterate_succ_apply', e.step_eq]
    exact (A2W.round d0 _ hRt' _ _ (hor t')).1 ht'.2

/-! ### The tour visits every node -/

/-- The state right after a turn: the train compact, its rear on the wall behind. -/
def A2W.tst (a : ℕ) (y : ℤ) (e dn sw : Bool) : A2W.St :=
  ⟨if e then 2 else (a : ℤ) - 3, y, e, dn, .C, sw⟩

/-- Some robot stands on `v` at some later state. -/
def A2W.Visits (a b : ℕ) (s : A2W.St) (v : ℤ × ℤ) : Prop :=
  ∃ n i, A2W.posS ((A2W.nxt a b)^[n] s) i = v

theorem A2W.visits_of_iterate {a b : ℕ} {s : A2W.St} {v : ℤ × ℤ} (m : ℕ)
    (h : A2W.Visits a b ((A2W.nxt a b)^[m] s) v) : A2W.Visits a b s v := by
  obtain ⟨n, i, hi⟩ := h
  exact ⟨n + m, i, by rw [Function.iterate_add_apply]; exact hi⟩

theorem A2W.step3 (a b : ℕ) (x y : ℤ) (e dn sw : Bool)
    (h : A2W.inTb a b ⟨x, y, e, dn, .C, sw⟩ (1, 0) = true) :
    (A2W.nxt a b)^[3] ⟨x, y, e, dn, .C, sw⟩ = ⟨x + (if e then 1 else -1), y, e, dn, .C, sw⟩ := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, A2W.nxt, h, ↓reduceIte]
  cases e <;> simp [A2W.tA]

theorem A2W.sweep (a b : ℕ) (y : ℤ) (e dn sw : Bool) (hy : 0 ≤ y ∧ y < b) :
    ∀ k : ℕ, ∀ x : ℤ, 0 ≤ x → x < a → (if e then x + k < a else 0 ≤ x - k) →
      (A2W.nxt a b)^[3 * k] ⟨x, y, e, dn, .C, sw⟩ =
        ⟨x + (if e then (k : ℤ) else -(k : ℤ)), y, e, dn, .C, sw⟩ := by
  intro k
  induction k with
  | zero => intro x _ _ _; simp
  | succ k ih =>
    intro x h0 ha hk
    have hin : A2W.inTb a b ⟨x, y, e, dn, .C, sw⟩ (1, 0) = true := by
      rw [A2W.inTb_iff]; cases e <;> simp at hk ⊢ <;> omega
    rw [show 3 * (k + 1) = 3 * k + 3 by ring, Function.iterate_add_apply, A2W.step3 a b x y e dn sw hin,
      ih]
    · congr 1; cases e <;> simp <;> ring
    · cases e <;> simp at hk ⊢ <;> omega
    · cases e <;> simp at hk ⊢ <;> omega
    · cases e <;> simp at hk ⊢ <;> omega

theorem A2W.posS_C (x y : ℤ) (e dn sw : Bool) :
    A2W.posS ⟨x, y, e, dn, .C, sw⟩ (A2W.idxOf sw .H) = (x, y) ∧
    A2W.posS ⟨x, y, e, dn, .C, sw⟩ (A2W.idxOf sw .M) = (x - (if e then 1 else -1), y) ∧
    A2W.posS ⟨x, y, e, dn, .C, sw⟩ (A2W.idxOf sw .R) = (x - 2 * (if e then 1 else -1), y) := by
  simp only [A2W.posS, A2W.role_idxOf, A2W.off, A2W.base, A2W.tA]
  cases e <;> cases dn <;> simp <;> ring_nf <;> simp

/-- The wall state at the end of a row. -/
theorem A2W.to_wall (a b : ℕ) (ha : 3 ≤ a) (y : ℤ) (e dn sw : Bool) (hy : 0 ≤ y ∧ y < b) :
    (A2W.nxt a b)^[3 * (a - 3)] (A2W.tst a y e dn sw) =
      ⟨if e then (a : ℤ) - 1 else 0, y, e, dn, .C, sw⟩ := by
  unfold A2W.tst
  rw [A2W.sweep a b y e dn sw hy (a - 3)]
  · congr 1; cases e <;> simp <;> omega
  · cases e <;> simp; omega
  · cases e <;> simp; omega
  · cases e <;> simp <;> omega

/-- The turn at the wall: to the next row, or back along the last row. -/
theorem A2W.turn (a b : ℕ) (ha : 3 ≤ a) (y : ℤ) (e dn sw : Bool) (hy : 0 ≤ y ∧ y < b) :
    let W : A2W.St := ⟨if e then (a : ℤ) - 1 else 0, y, e, dn, .C, sw⟩
    let y' := y + (if dn then -1 else 1)
    (0 ≤ y' ∧ y' < b → (A2W.nxt a b)^[3] W = A2W.tst a y' (!e) dn (!sw)) ∧
    (¬ (0 ≤ y' ∧ y' < b) → (A2W.nxt a b)^[2] W = A2W.tst a y (!e) (!dn) (!sw)) := by
  intro W y'
  have h1 : A2W.inTb a b W (1, 0) = false := by
    rw [A2W.inTb_false, A2W.inTb_iff]; cases e <;> simp [W]
  constructor
  · intro hy'
    have h2 : A2W.inTb a b W (0, 1) = true := by
      rw [A2W.inTb_iff]; cases e <;> cases dn <;> simp [W, y'] at hy' ⊢ <;> omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    simp only [A2W.nxt, h1, h2, Bool.false_eq_true, ↓reduceIte]
    simp only [W, A2W.tst, y']
    cases e <;> cases dn <;> simp [A2W.tA] <;> omega
  · intro hy'
    have h2 : A2W.inTb a b W (0, 1) = false := by
      rw [A2W.inTb_false, A2W.inTb_iff]; cases e <;> cases dn <;> simp [W, y'] at hy' ⊢ <;> omega
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    simp only [A2W.nxt, h1, h2, Bool.false_eq_true, ↓reduceIte]
    simp only [W, A2W.tst]
    cases e <;> cases dn <;> simp [A2W.tA] <;> omega

theorem A2W.row_visits (a b : ℕ) (ha : 3 ≤ a) (y : ℤ) (e dn sw : Bool) (hy : 0 ≤ y ∧ y < b)
    (vx : ℤ) (hvx : 0 ≤ vx ∧ vx < a) : A2W.Visits a b (A2W.tst a y e dn sw) (vx, y) := by
  cases e
  · have ht : A2W.tst a y false dn sw = ⟨(a : ℤ) - 3, y, false, dn, .C, sw⟩ := by simp [A2W.tst]
    obtain ⟨hH, hM, hR⟩ := A2W.posS_C ((a : ℤ) - 3) y false dn sw
    rw [ht]
    by_cases h1 : vx = (a : ℤ) - 2
    · exact ⟨0, _, by rw [Function.iterate_zero_apply, hM]; simp; omega⟩
    by_cases h2 : vx = (a : ℤ) - 1
    · exact ⟨0, _, by rw [Function.iterate_zero_apply, hR]; simp; omega⟩
    refine ⟨3 * ((a : ℤ) - 3 - vx).toNat, A2W.idxOf sw .H, ?_⟩
    rw [A2W.sweep a b y false dn sw hy _ _ (by omega) (by omega) (by simp; omega)]
    rw [(A2W.posS_C _ y false dn sw).1]
    simp; omega
  · have ht : A2W.tst a y true dn sw = ⟨2, y, true, dn, .C, sw⟩ := by simp [A2W.tst]
    obtain ⟨hH, hM, hR⟩ := A2W.posS_C 2 y true dn sw
    rw [ht]
    by_cases h1 : vx = 0
    · exact ⟨0, _, by rw [Function.iterate_zero_apply, hR]; simp; omega⟩
    by_cases h2 : vx = 1
    · exact ⟨0, _, by rw [Function.iterate_zero_apply, hM]; simp; omega⟩
    refine ⟨3 * (vx - 2).toNat, A2W.idxOf sw .H, ?_⟩
    rw [A2W.sweep a b y true dn sw hy _ _ (by omega) (by omega) (by simp; omega)]
    rw [(A2W.posS_C _ y true dn sw).1]
    simp; omega

theorem A2W.row_next (a b : ℕ) (ha : 3 ≤ a) (y : ℤ) (e dn sw : Bool) (hy : 0 ≤ y ∧ y < b) :
    ∃ n ≥ 1, (A2W.nxt a b)^[n] (A2W.tst a y e dn sw) =
      if 0 ≤ y + (if dn then -1 else 1) ∧ y + (if dn then -1 else 1) < b
      then A2W.tst a (y + (if dn then -1 else 1)) (!e) dn (!sw)
      else A2W.tst a y (!e) (!dn) (!sw) := by
  obtain ⟨hT1, hT2⟩ := A2W.turn a b ha y e dn sw hy
  by_cases h : 0 ≤ y + (if dn then -1 else 1) ∧ y + (if dn then -1 else 1) < b
  · rw [ite_eq_left h]
    exact ⟨3 + 3 * (a - 3), by omega, by
      rw [Function.iterate_add_apply, A2W.to_wall a b ha y e dn sw hy]; exact hT1 h⟩
  · rw [ite_eq_right h]
    exact ⟨2 + 3 * (a - 3), by omega, by
      rw [Function.iterate_add_apply, A2W.to_wall a b ha y e dn sw hy]; exact hT2 h⟩

/-- The number of turns before the train sweeps the row `vy`. -/
def A2W.mu (b : ℕ) (vy y : ℤ) (dn : Bool) : ℕ :=
  if dn then (if vy ≤ y then (y - vy).toNat else (y + 1 + vy).toNat)
  else (if y ≤ vy then (vy - y).toNat else ((b : ℤ) - 1 - y + 1 + ((b : ℤ) - 1 - vy)).toNat)

theorem A2W.visits_all (a b : ℕ) (ha : 3 ≤ a) (_hb : 3 ≤ b) (vx vy : ℤ) (hvx : 0 ≤ vx ∧ vx < a)
    (hvy : 0 ≤ vy ∧ vy < b) :
    ∀ n : ℕ, ∀ y : ℤ, ∀ e dn sw : Bool, 0 ≤ y ∧ y < b → A2W.mu b vy y dn = n →
      A2W.Visits a b (A2W.tst a y e dn sw) (vx, vy) := by
  intro n
  induction n with
  | zero =>
    intro y e dn sw hy hmu
    have : y = vy := by
      unfold A2W.mu at hmu; cases dn <;> simp at hmu <;> split_ifs at hmu <;> omega
    subst this
    exact A2W.row_visits a b ha y e dn sw hy vx hvx
  | succ n ih =>
    intro y e dn sw hy hmu
    obtain ⟨m, -, hm⟩ := A2W.row_next a b ha y e dn sw hy
    apply A2W.visits_of_iterate m
    rw [hm]
    by_cases h : 0 ≤ y + (if dn then -1 else 1) ∧ y + (if dn then -1 else 1) < b
    · rw [ite_eq_left h]
      apply ih _ _ _ _ h
      unfold A2W.mu at hmu ⊢; cases dn <;> simp at hmu h ⊢ <;> split_ifs at hmu ⊢ <;> omega
    · rw [ite_eq_right h]
      apply ih _ _ _ _ hy
      unfold A2W.mu at hmu ⊢; cases dn <;> simp at hmu h ⊢ <;> split_ifs at hmu ⊢ <;> omega

/-- The start of the tour: the train on the last line, heading along it. -/
def A2W.s0 (a b : ℕ) : A2W.St := A2W.tst a ((b : ℤ) - 1) true true false

theorem A2W.tst_recur (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ y e dn sw, (0 ≤ y ∧ y < (b : ℤ)) ∧
      (A2W.nxt a b)^[n] (A2W.s0 a b) = A2W.tst a y e dn sw := by
  intro N
  induction N with
  | zero => exact ⟨0, le_rfl, _, _, _, _, ⟨by omega, by omega⟩, rfl⟩
  | succ N ih =>
    obtain ⟨n, hn, y, e, dn, sw, hy, hs⟩ := ih
    obtain ⟨m, hm1, hm⟩ := A2W.row_next a b ha y e dn sw hy
    refine ⟨m + n, by omega, ?_⟩
    rw [Function.iterate_add_apply, hs, hm]
    by_cases h : 0 ≤ y + (if dn then -1 else 1) ∧ y + (if dn then -1 else 1) < b
    · rw [ite_eq_left h]; exact ⟨_, _, _, _, h, rfl⟩
    · rw [ite_eq_right h]; exact ⟨_, _, _, _, hy, rfl⟩

theorem A2W.coverage (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (vx vy : ℤ) (hvx : 0 ≤ vx ∧ vx < a)
    (hvy : 0 ≤ vy ∧ vy < b) (N : ℕ) :
    ∃ n ≥ N, ∃ i, A2W.posS ((A2W.nxt a b)^[n] (A2W.s0 a b)) i = (vx, vy) := by
  obtain ⟨n, hn, y, e, dn, sw, hy, hs⟩ := A2W.tst_recur a b ha hb N
  obtain ⟨m, i, hi⟩ := A2W.visits_all a b ha hb vx vy hvx hvy _ y e dn sw hy rfl
  refine ⟨m + n, by omega, i, ?_⟩
  rw [Function.iterate_add_apply, hs]; exact hi

theorem A2W.inv_s0 (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) : A2W.Inv a b (A2W.s0 a b) := by
  refine ⟨ha, hb, ?_, ?_, trivial⟩ <;>
    simp [A2W.s0, A2W.tst, A2W.inTb, A2W.InG, A2W.base, A2W.tA] <;> omega

/-- The designated placement: the train at the start of the last line. -/
def A2W.startPos (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (i : Fin 3) : Fin a × Fin b :=
  A2W.nodeAt (A2W.posS (A2W.s0 a b) i) (A2W.posS_inG (A2W.inv_s0 a b ha hb) i)

theorem A2W.colS_s0 (a b : ℕ) (i : Fin 3) : A2W.colS (A2W.s0 a b) i = a2Lights i := by
  fin_cases i <;> rfl

open MobilityMatters.Assemble.GridEgo in
/-- **The certificate**: the rule explores every grid with both sides at least three. -/
theorem A2W.main (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    Explores a2Lights 0 (A2W.startPos a b ha hb) A2W.snake := by
  intro e h0 hfair hor v T
  have hR0 : A2W.Real a b (A2W.s0 a b) (e.conf 0) := by
    refine ⟨A2W.inv_s0 a b ha hb, fun i => ?_⟩
    rw [h0]
    exact ⟨A2W.gAx_nodeAt _ (A2W.posS_inG (A2W.inv_s0 a b ha hb) i), (A2W.colS_s0 a b i).symm⟩
  have hv := A2W.inG_gAx v
  obtain ⟨n, hn, i, hi⟩ := A2W.coverage a b ha hb (gAx v).1 (gAx v).2 ⟨hv.1, hv.2.1⟩ ⟨hv.2.2.1, hv.2.2.2⟩ T
  obtain ⟨t, ht, hRt⟩ := A2W.run 0 e (A2W.s0 a b) hR0 hfair hor n
  refine ⟨t, by omega, i, gAx_injective _ _ ?_⟩
  rw [(hRt.2 i).1, hi]

/-- A per-grid certificate for A2 on the grids in the stated size range. -/
theorem a2Wide (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hsize : 3 ≤ a ∧ 3 ≤ b) :
    ∃ (start : Fin 3 → Fin a × Fin b) (rule : Rule 2),
      Explores a2Lights 0 start rule :=
  ⟨_, _, A2W.main a b hsize.1 hsize.2⟩

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2
