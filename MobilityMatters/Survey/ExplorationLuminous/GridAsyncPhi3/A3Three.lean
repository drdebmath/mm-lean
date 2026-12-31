module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo.Base

@[expose] public section

/-!
# Bramas2026AsyncGrid §4.3 (A3) on the `3 × 3` grid

Subtask of hub task 1836 (exploration-luminous / grid_async_perpetual_phi3). Three robots with
ONE colour (oblivious), visibility `φ = 3`, every frame of the square per robot and per round
(no chirality), every fair SSYNC schedule, on the `3 × 3` grid: from a designated start, every
node is occupied infinitely often.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi3

open MobilityMatters.Common MobilityMatters.Graphs MobilityMatters.Assemble.GridEgo

/-!
## Status

| source | Lean | status |
|---|---|---|
| Bramas2026AsyncGrid Thm 6 (A3: 3 robots, 1 colour, `φ = 3`, no chirality), the `3 × 3` grid (not covered by `a3Train`, which needs a side `≥ 4`) | `a3Three` | PROVED (witness: our own tour rule, see below) |
| the rule: 4 local patterns, matched under all eight symmetries of the square | `A3H.table`, `A3H.tourRule` | definition |
| what a robot reads through any frame, rotation or reflection | `A3H.cell_view`, `A3H.match_transfer`, `A3H.bwd_symm` | PROVED |
| the rule on every tour configuration: only the tour's mover matches, and moves as the tour says | `A3H.d_match`, `A3H.d_exists`, `A3H.d_other` (finite checks, `decide`) | PROVED |
| one robot, one round, any frame | `A3H.robot`, `A3H.round` | PROVED |
| every fair run follows the tour | `A3H.run` | PROVED |
| sixteen consecutive tour steps visit all nine nodes | `A3H.d_cover` | PROVED |
| the paper's own rule set of A3 (Figs. 20–24) on the `3 × 3` grid | — | NOT FORMALISED (figures not machine-readable) |

**The witness is not the paper's A3** but has its resources (3 oblivious robots, one colour,
visibility 3, no chirality).  It is the cyclic tour of 16 configurations found by a simulator
(debasish, task 1836, 28 Nov 2026), positions `(x, y)` with `x` the first coordinate:
`(0,0)(0,1)(1,1)`, `(0,0)(0,1)(2,1)`, `(0,0)(0,1)(2,0)`, `(1,0)(0,1)(2,0)`, `(1,0)(1,1)(2,0)`,
`(1,0)(1,2)(2,0)`, `(1,0)(2,2)(2,0)`, `(1,0)(2,2)(2,1)`, `(1,1)(2,2)(2,1)`, `(0,1)(2,2)(2,1)`,
`(0,2)(2,2)(2,1)`, `(0,2)(1,2)(2,1)`, `(0,2)(1,2)(1,1)`, `(0,2)(1,2)(1,0)`, `(0,2)(1,2)(0,0)`,
`(0,1)(1,2)(0,0)`; then the start with the labels shifted by one.  Exactly one robot moves per
step and no tower ever forms.  A state is the tour index and the label shift (`A3H.St`, 48
states).  The rule (`A3H.tourRule`) moves a robot only when its view (robot counts on the 24 cells
within distance 3, plus at most one wall cell) matches one of four patterns under one of the
eight symmetries; the finite checks show that in every state only the tour's mover matches, and
every match of it gives the tour's step, so the adversary's frames do not matter.

**Proof.**  As in `A3Train.lean` / `A2FreeWide.lean` (#1112), whose frame lemmas are copied here
(the namespace `A3H` keeps this file independent): `A3H.match_transfer` turns a match through
the robot's frame into an absolute match under the composed symmetry; `A3H.robot` gives each
robot's new node; `A3H.run` follows the tour under every fair SSYNC schedule.  The rule does not
depend on anything but the view.  Model notes (engine findings of task 240, cited): `async` is
fair SSYNC (GR-async); towers never occur in the tour.
-/

/-- A pattern of the table, in the canonical frame: the other robots' offsets, required wall
cells (`true` = the node exists), and the step. -/
structure A3H.Entry where
  rob : List (ℤ × ℤ)
  walls : List ((ℤ × ℤ) × Bool)
  dir : ℤ × ℤ

/-- The 24 nonzero offsets within distance three. -/
def A3H.ball : List (ℤ × ℤ) :=
  [(1,0),(-1,0),(0,1),(0,-1),(2,0),(-2,0),(0,2),(0,-2),(1,1),(1,-1),(-1,1),(-1,-1),
   (3,0),(-3,0),(0,3),(0,-3),(2,1),(2,-1),(-2,1),(-2,-1),(1,2),(1,-2),(-1,2),(-1,-2)]

/-- The eight symmetries of the square: `0`–`3` rotations, `4`–`7` reflections. -/
def A3H.symm (k : ℕ) (v : ℤ × ℤ) : ℤ × ℤ :=
  match k with
  | 0 => v
  | 1 => (-v.2, v.1)
  | 2 => (-v.1, -v.2)
  | 3 => (v.2, -v.1)
  | 4 => (v.1, -v.2)
  | 5 => (v.2, v.1)
  | 6 => (-v.1, v.2)
  | _ => (-v.2, -v.1)

/-- The table: four patterns. -/
def A3H.table : List A3H.Entry :=
  [ ⟨[(-1,-1), (-1,0)], [((-1,-2),false)], (1,0)⟩,
    ⟨[(-2,-1), (-2,0)], [((-1,-2),false)], (0,-1)⟩,
    ⟨[(0,1), (2,0)], [((1,2),true)], (1,0)⟩,
    ⟨[(1,-1), (2,-1)], [], (1,0)⟩ ]

/-- The number of robots in a cell. -/
def A3H.cnt (l : List (Fin 1)) : ℕ := l.count 0

/-- The number of robots in a multiset of colours. -/
def A3H.mcnt (m : Multiset (Fin 1)) : ℕ := m.count 0

/-- What a view shows at a local offset: whether the node exists, the robot count there. -/
noncomputable def A3H.cellOf (v : HopView (ℤ × ℤ) (Fin 1)) (δ : ℤ × ℤ) : Bool × ℕ :=
  open Classical in (decide (δ ∈ v.visible), A3H.mcnt (v.colours δ))

/-- A full match of an entry, under the symmetry `k`, against local data `L`: one robot on
my node, the other robots exactly as listed within distance 3, the listed wall cells. -/
def A3H.matchL (E : A3H.Entry) (k : ℕ) (L : ℤ × ℤ → Bool × ℕ) : Bool :=
  ((L 0).2 == 1) &&
  A3H.ball.all (fun δ => (L (A3H.symm k δ)).2 == E.rob.count δ) &&
  E.walls.all (fun w => (L (A3H.symm k w.1)).1 == w.2)

/-- All entries under all eight symmetries. -/
def A3H.pairs : List (A3H.Entry × ℕ) :=
  A3H.table.flatMap (fun E => [0, 1, 2, 3, 4, 5, 6, 7].map (fun k => (E, k)))

/-- The output of an entry under the symmetry `k`. -/
def A3H.outOf (p : A3H.Entry × ℕ) : Fin 1 × RobotAct (ℤ × ℤ) :=
  (0, .step (A3H.symm p.2 p.1.dir))

/-- **The rule**: the first matching entry; otherwise stay. -/
noncomputable def A3H.tourRule (v : HopView (ℤ × ℤ) (Fin 1)) : Fin 1 × RobotAct (ℤ × ℤ) :=
  match (A3H.pairs.filter (fun p => A3H.matchL p.1 p.2 (A3H.cellOf v))).head? with
  | some p => A3H.outOf p
  | none => (0, .stay)

theorem A3H.tourRule_cases (v : HopView (ℤ × ℤ) (Fin 1)) :
    (∃ p ∈ A3H.pairs, A3H.matchL p.1 p.2 (A3H.cellOf v) = true ∧ A3H.tourRule v = A3H.outOf p) ∨
    ((∀ p ∈ A3H.pairs, A3H.matchL p.1 p.2 (A3H.cellOf v) = false) ∧ A3H.tourRule v = (0, .stay)) := by
  unfold A3H.tourRule
  cases h : (A3H.pairs.filter (fun p => A3H.matchL p.1 p.2 (A3H.cellOf v))).head? with
  | none =>
    right
    rw [List.head?_eq_none_iff, List.filter_eq_nil_iff] at h
    exact ⟨fun p hp => by simpa using h p hp, rfl⟩
  | some q =>
    left
    have hq := List.mem_of_mem_head? h
    rw [List.mem_filter] at hq
    exact ⟨q, hq.1, hq.2, rfl⟩

/-! ### Symmetries and frames (copied from `A3Train.lean`) -/

/-- How a frame composes with a symmetry (`A3H.bwd_symm`). -/
def A3H.fc (t : ℕ) (m : Bool) (k : ℕ) : ℕ :=
  if m then ([[4,7,6,5,0,3,2,1],[5,4,7,6,1,0,3,2],[6,5,4,7,2,1,0,3],[7,6,5,4,3,2,1,0]].getD t []).getD k 0
  else ([[0,1,2,3,4,5,6,7],[3,0,1,2,7,4,5,6],[2,3,0,1,6,7,4,5],[1,2,3,0,5,6,7,4]].getD t []).getD k 0

theorem A3H.bwd_symm (f : GFrame) (k : ℕ) (hk : k < 8) (v : ℤ × ℤ) :
    f.bwd (A3H.symm k v) = A3H.symm (A3H.fc f.turns.val f.mirror k) v := by
  obtain ⟨⟨t, ht⟩, m⟩ := f
  obtain ⟨x, y⟩ := v
  simp only [GFrame.bwd]
  interval_cases t <;> cases m <;> interval_cases k <;>
    simp [A3H.symm, A3H.fc, qRotInv, qMirror]

theorem A3H.fc_surj : ∀ t < 4, ∀ m : Bool, ∀ k0 < 8, ∃ k < 8, A3H.fc t m k = k0 := by
  decide

theorem A3H.fc_lt : ∀ t < 4, ∀ m : Bool, ∀ k < 8, A3H.fc t m k < 8 := by
  decide

theorem A3H.mNorm_symm (k : ℕ) (v : ℤ × ℤ) : mNorm (A3H.symm k v) = mNorm v := by
  obtain ⟨x, y⟩ := v
  unfold A3H.symm mNorm
  split <;> simp only [Int.natAbs_neg] <;> omega

theorem A3H.symm_zero (k : ℕ) : A3H.symm k 0 = 0 := by
  unfold A3H.symm
  split <;> simp

theorem A3H.table_norms : ∀ E ∈ A3H.table, ∀ w ∈ E.walls, mNorm w.1 ≤ 3 := by decide

theorem A3H.ball_norms : ∀ δ ∈ A3H.ball, mNorm δ ≤ 3 := by decide

theorem A3H.table_dirs : ∀ E ∈ A3H.table, mNorm E.dir = 1 := by decide

theorem A3H.all_congr {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.all_cons]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Matching depends only on the cells within distance three. -/
theorem A3H.matchL_congr (E : A3H.Entry) (hE : E ∈ A3H.table) (k k' : ℕ)
    (L L' : ℤ × ℤ → Bool × ℕ)
    (h : ∀ δ, mNorm δ ≤ 3 → L (A3H.symm k δ) = L' (A3H.symm k' δ)) :
    A3H.matchL E k L = A3H.matchL E k' L' := by
  unfold A3H.matchL
  have h0 : L 0 = L' 0 := by
    have := h 0 (by decide); rwa [A3H.symm_zero, A3H.symm_zero] at this
  rw [h0, A3H.all_congr (l := A3H.ball)
      (g := fun δ => (L' (A3H.symm k' δ)).2 == E.rob.count δ)
      (fun δ hδ => by rw [h δ (A3H.ball_norms δ hδ)]),
    A3H.all_congr (l := E.walls) (g := fun w => (L' (A3H.symm k' w.1)).1 == w.2)
      (fun w hw => by rw [h w.1 (A3H.table_norms E hE w hw)])]

theorem A3H.pairs_mem {p : A3H.Entry × ℕ} (hp : p ∈ A3H.pairs) :
    p.1 ∈ A3H.table ∧ p.2 < 8 := by
  unfold A3H.pairs at hp
  rw [List.mem_flatMap] at hp
  obtain ⟨E, hE, hk⟩ := hp
  rw [List.mem_map] at hk
  obtain ⟨k, hk, rfl⟩ := hk
  refine ⟨hE, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  omega

theorem A3H.mem_pairs {E : A3H.Entry} {k : ℕ} (hE : E ∈ A3H.table) (hk : k < 8) :
    (E, k) ∈ A3H.pairs := by
  unfold A3H.pairs
  rw [List.mem_flatMap]
  refine ⟨E, hE, List.mem_map.mpr ⟨k, ?_, rfl⟩⟩
  interval_cases k <;> simp

/-- A point of the plane is a node of the grid. -/
abbrev A3H.InG (a b : ℕ) (p : ℤ × ℤ) : Prop := 0 ≤ p.1 ∧ p.1 < a ∧ 0 ≤ p.2 ∧ p.2 < b

theorem A3H.inG_gAx {a b : ℕ} (w : Fin a × Fin b) : A3H.InG a b (gAx w) := by
  have := w.1.isLt; have := w.2.isLt
  simp only [A3H.InG, gAx]; omega

/-- The node at a point of the grid. -/
def A3H.nodeAt {a b : ℕ} (p : ℤ × ℤ) (h : A3H.InG a b p) : Fin a × Fin b :=
  (⟨p.1.toNat, by obtain ⟨h1, h2, -, -⟩ := h; omega⟩, ⟨p.2.toNat, by obtain ⟨-, -, h3, h4⟩ := h; omega⟩)

theorem A3H.gAx_nodeAt {a b : ℕ} (p : ℤ × ℤ) (h : A3H.InG a b p) : gAx (A3H.nodeAt p h) = p := by
  obtain ⟨x, y⟩ := p
  simp only [gAx, A3H.nodeAt, Prod.mk.injEq]
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  omega

theorem A3H.mNorm_bwd (f : GFrame) (v : ℤ × ℤ) : mNorm (f.bwd v) = mNorm v := by
  rw [← GFrame.mNorm_fwd f (f.bwd v), GFrame.fwd_bwd]

theorem A3H.fwd_eq_iff (f : GFrame) (x δ : ℤ × ℤ) : f.fwd x = δ ↔ x = f.bwd δ :=
  ⟨fun h => h ▸ (GFrame.bwd_fwd f x).symm, fun h => h ▸ GFrame.fwd_bwd f δ⟩

theorem A3H.mcnt_coe (l : List (Fin 1)) : A3H.mcnt (l : Multiset (Fin 1)) = A3H.cnt l := by
  simp [A3H.mcnt, A3H.cnt]

/-- **What a robot reads at a local offset**, in absolute terms. -/
theorem A3H.cell_view {a b : ℕ} (adv : Fin 3 → GFrame) (cfg : Fin 3 → (Fin a × Fin b) × Fin 1)
    (i : Fin 3) (δ : ℤ × ℤ) (hδ : mNorm δ ≤ 3) :
    A3H.cellOf (egoView a b 3 adv cfg i) δ =
      (decide (A3H.InG a b (gAx (cfg i).1 + (adv i).bwd δ)),
       A3H.cnt ((((List.finRange 3).map (fun k => (gAx (cfg k).1 - gAx (cfg i).1, (cfg k).2))).filter
          (fun r => r.1 = (adv i).bwd δ)).map Prod.snd)) := by
  unfold A3H.cellOf
  congr 1
  · rw [decide_eq_decide]
    simp only [egoView, Set.mem_ofPred_eq, A3H.fwd_eq_iff]
    constructor
    · rintro ⟨w, -, hw⟩
      rw [← hw, add_sub_cancel]; exact A3H.inG_gAx w
    · intro h
      refine ⟨A3H.nodeAt _ h, ?_, ?_⟩
      · rw [A3H.gAx_nodeAt, add_sub_cancel_left, A3H.mNorm_bwd]; exact hδ
      · rw [A3H.gAx_nodeAt, add_sub_cancel_left]
  · simp only [egoView]
    rw [Finset.filter_val, Finset.val_univ_fin, Multiset.filter_coe, Multiset.map_coe, A3H.mcnt_coe,
      List.filter_map, List.map_map]
    congr 2
    apply List.filter_congr
    intro j _
    simp only [Function.comp_apply, A3H.fwd_eq_iff, decide_eq_decide]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h, A3H.mNorm_bwd]; exact hδ, h⟩

/-- The absolute local data of robot `i` when the robots stand at `P` on the `3 × 3` grid. -/
def A3H.absL (P : Fin 3 → ℤ × ℤ) (i : Fin 3) (Δ : ℤ × ℤ) : Bool × ℕ :=
  (decide (A3H.InG 3 3 (P i + Δ)),
   A3H.cnt ((((List.finRange 3).map (fun k => (P k - P i, (0 : Fin 1)))).filter
      (fun r => r.1 = Δ)).map Prod.snd))

/-- **The match seen through any frame is the absolute match under the composed symmetry.** -/
theorem A3H.match_transfer {cfg : Fin 3 → (Fin 3 × Fin 3) × Fin 1} {P : Fin 3 → ℤ × ℤ}
    (hpos : ∀ k, gAx (cfg k).1 = P k) (adv : Fin 3 → GFrame) (i : Fin 3)
    (E : A3H.Entry) (hE : E ∈ A3H.table) (k : ℕ) (hk : k < 8) :
    A3H.matchL E k (A3H.cellOf (egoView 3 3 3 adv cfg i)) =
      A3H.matchL E (A3H.fc (adv i).turns.val (adv i).mirror k) (A3H.absL P i) := by
  apply A3H.matchL_congr E hE
  intro δ hδ
  have h1 : ∀ k, (cfg k).2 = (0 : Fin 1) := fun k => Subsingleton.elim _ _
  rw [A3H.cell_view adv cfg i _ (by rw [A3H.mNorm_symm]; exact hδ), A3H.bwd_symm _ _ hk]
  simp only [A3H.absL, hpos, h1]

/-! ### The tour -/

/-- The sixteen configurations of the tour, by role. -/
def A3H.tour : List (List (ℤ × ℤ)) :=
  [[(0,0),(0,1),(1,1)], [(0,0),(0,1),(2,1)], [(0,0),(0,1),(2,0)], [(1,0),(0,1),(2,0)],
   [(1,0),(1,1),(2,0)], [(1,0),(1,2),(2,0)], [(1,0),(2,2),(2,0)], [(1,0),(2,2),(2,1)],
   [(1,1),(2,2),(2,1)], [(0,1),(2,2),(2,1)], [(0,2),(2,2),(2,1)], [(0,2),(1,2),(2,1)],
   [(0,2),(1,2),(1,1)], [(0,2),(1,2),(1,0)], [(0,2),(1,2),(0,0)], [(0,1),(1,2),(0,0)]]

/-- The node of a role at a tour index. -/
def A3H.tp (n : Fin 16) (r : Fin 3) : ℤ × ℤ := (A3H.tour.getD n.val []).getD r.val (0, 0)

/-- The role that moves at each tour index. -/
def A3H.mvR (n : Fin 16) : Fin 3 :=
  ([2, 2, 0, 1, 1, 1, 2, 0, 0, 0, 1, 2, 2, 2, 0, 1] : List (Fin 3)).getD n.val 0

/-- A state: the tour index and the label shift (robot `i` has role `i + q`). -/
abbrev A3H.St := Fin 16 × Fin 3

/-- The node of robot `i`. -/
def A3H.posS (s : A3H.St) (i : Fin 3) : ℤ × ℤ := A3H.tp s.1 (i + s.2)

/-- The next state: after index 15 the tour restarts with the labels shifted by one. -/
def A3H.nxt (s : A3H.St) : A3H.St := if s.1.val = 15 then (0, s.2 + 1) else (s.1 + 1, s.2)

/-- The robot that moves. -/
def A3H.en (s : A3H.St) : Fin 3 := A3H.mvR s.1 - s.2

theorem A3H.d_inG : ∀ n : Fin 16, ∀ q i : Fin 3, A3H.InG 3 3 (A3H.posS (n, q) i) := by
  decide +kernel

theorem A3H.d_other : ∀ n : Fin 16, ∀ q i : Fin 3,
    i ≠ A3H.en (n, q) → A3H.posS (A3H.nxt (n, q)) i = A3H.posS (n, q) i := by
  decide +kernel

/-- Every match in every state gives the tour's next node. -/
theorem A3H.d_match : ∀ n : Fin 16, ∀ q i : Fin 3, ∀ p ∈ A3H.pairs,
    A3H.matchL p.1 p.2 (A3H.absL (A3H.posS (n, q)) i) = true →
      A3H.posS (n, q) i + A3H.symm p.2 p.1.dir = A3H.posS (A3H.nxt (n, q)) i := by
  decide +kernel

/-- The mover always matches. -/
theorem A3H.d_exists : ∀ n : Fin 16, ∀ q i : Fin 3,
    A3H.posS (A3H.nxt (n, q)) i ≠ A3H.posS (n, q) i →
      ∃ p ∈ A3H.pairs, A3H.matchL p.1 p.2 (A3H.absL (A3H.posS (n, q)) i) = true := by
  decide +kernel

/-- Sixteen consecutive steps from any state visit every node. -/
theorem A3H.d_cover : ∀ n : Fin 16, ∀ q x y : Fin 3,
    ∃ m < 16, ∃ i : Fin 3, A3H.posS (A3H.nxt^[m] (n, q)) i = gAx (x, y) := by
  decide +kernel

theorem A3H.d_start : ∀ i : Fin 3,
    gAx ((![((0 : Fin 3), (0 : Fin 3)), (0, 1), (1, 1)] : Fin 3 → Fin 3 × Fin 3) i) =
      A3H.posS (0, 0) i := by
  decide +kernel

/-- **One robot in one round**: its new node is that of the next state, whatever its frame. -/
theorem A3H.robot {s : A3H.St} {cfg : Fin 3 → (Fin 3 × Fin 3) × Fin 1}
    (hpos : ∀ k, gAx (cfg k).1 = A3H.posS s k) (adv : Fin 3 → GFrame) (i : Fin 3) :
    gAx ((egoSystem 3 3 3 (Fin 1) 3).move adv cfg i (A3H.tourRule (egoView 3 3 3 adv cfg i)).2) =
      A3H.posS (A3H.nxt s) i := by
  have htl : (adv i).turns.val < 4 := (adv i).turns.isLt
  have hmv : ∀ p ∈ A3H.pairs, A3H.matchL p.1 p.2 (A3H.cellOf (egoView 3 3 3 adv cfg i)) = true →
      A3H.posS s i + A3H.symm (A3H.fc (adv i).turns.val (adv i).mirror p.2) p.1.dir =
        A3H.posS (A3H.nxt s) i := by
    intro p hp hmat
    obtain ⟨hE, hk⟩ := A3H.pairs_mem hp
    rw [A3H.match_transfer hpos adv i p.1 hE p.2 hk] at hmat
    exact A3H.d_match s.1 s.2 i _ (A3H.mem_pairs hE (A3H.fc_lt _ htl _ p.2 hk)) hmat
  rcases A3H.tourRule_cases (egoView 3 3 3 adv cfg i) with ⟨p, hp, hmat, hr⟩ | ⟨hnone, hr⟩
  · rw [hr]
    obtain ⟨hE, hk⟩ := A3H.pairs_mem hp
    have h1 := hmv p hp hmat
    have hDs : A3H.symm (A3H.fc (adv i).turns.val (adv i).mirror p.2) p.1.dir =
        A3H.posS (A3H.nxt s) i - A3H.posS s i := by
      rw [← h1, add_sub_cancel_left]
    have hnD : mNorm (A3H.posS (A3H.nxt s) i - A3H.posS s i) = 1 := by
      rw [← hDs, A3H.mNorm_symm]; exact A3H.table_dirs _ hE
    have hfD : (adv i).fwd (A3H.posS (A3H.nxt s) i - A3H.posS s i) = A3H.symm p.2 p.1.dir := by
      rw [← hDs, ← A3H.bwd_symm _ _ hk, GFrame.fwd_bwd]
    have hin := A3H.d_inG (A3H.nxt s).1 (A3H.nxt s).2 i
    have hw0 : gAx (A3H.nodeAt (a := 3) (b := 3) _ hin) - gAx (cfg i).1 =
        A3H.posS (A3H.nxt s) i - A3H.posS s i := by
      rw [A3H.gAx_nodeAt, hpos]
    have hex : ∃ w : Fin 3 × Fin 3, mNorm (gAx w - gAx (cfg i).1) = 1 ∧
        (adv i).fwd (gAx w - gAx (cfg i).1) = A3H.symm p.2 p.1.dir :=
      ⟨_, by rw [hw0]; exact hnD, by rw [hw0, hfD]⟩
    show gAx (dite _ _ _) = _
    rw [dite_eq_left hex]
    have hs := (Classical.choose_spec hex).2
    have h' : gAx (Classical.choose hex) - gAx (cfg i).1 =
        A3H.posS (A3H.nxt s) i - A3H.posS s i := GFrame.fwd_injective _ (hs.trans hfD.symm)
    calc gAx (Classical.choose hex)
        = (gAx (Classical.choose hex) - gAx (cfg i).1) + gAx (cfg i).1 := (sub_add_cancel _ _).symm
      _ = A3H.posS (A3H.nxt s) i := by rw [h', hpos, sub_add_cancel]
  · rw [hr]
    have heq : A3H.posS (A3H.nxt s) i = A3H.posS s i := by
      by_contra hne
      obtain ⟨p0, hp0, hm0⟩ := A3H.d_exists s.1 s.2 i hne
      obtain ⟨hE0, hk0⟩ := A3H.pairs_mem hp0
      obtain ⟨kl, hkl, hfk⟩ := A3H.fc_surj _ htl (adv i).mirror p0.2 hk0
      have := hnone (p0.1, kl) (A3H.mem_pairs hE0 hkl)
      dsimp only at this
      rw [A3H.match_transfer hpos adv i p0.1 hE0 kl hkl, hfk] at this
      rw [this] at hm0
      exact Bool.false_ne_true hm0
    show gAx (cfg i).1 = _
    rw [hpos, heq]

/-- A configuration realises a state of the tour. -/
def A3H.Real (s : A3H.St) (c : Configuration (egoSystem 3 3 3 (Fin 1) 3) (Fin 1)) : Prop :=
  ∀ i, gAx (c i).1.1 = A3H.posS s i

/-- **One round**: the configuration follows the tour through the unique enabled robot, under
any frames. -/
theorem A3H.round {s : A3H.St} (c : Configuration (egoSystem 3 3 3 (Fin 1) 3) (Fin 1))
    (hR : A3H.Real s c) (act : Set (Fin 3)) (adv : Fin 3 → GFrame) :
    (A3H.en s ∈ act → A3H.Real (A3H.nxt s)
      (step (egoSystem 3 3 3 (Fin 1) 3)
        { init := (0 : Fin 1), initLight := (0 : Fin 1), compute := fun _ v => (0, A3H.tourRule v) }
        act adv c)) ∧
    (A3H.en s ∉ act →
      step (egoSystem 3 3 3 (Fin 1) 3)
        { init := (0 : Fin 1), initLight := (0 : Fin 1), compute := fun _ v => (0, A3H.tourRule v) }
        act adv c = c) := by
  have key := fun j => A3H.robot (cfg := fun k => (c k).1) hR adv j
  have hoth : ∀ j, j ≠ A3H.en s → A3H.posS (A3H.nxt s) j = A3H.posS s j :=
    fun j hj => A3H.d_other s.1 s.2 j hj
  constructor
  · intro hen j
    by_cases hj : j ∈ act
    · simp only [step, hj, ↓reduceIte]
      exact key j
    · simp only [step, hj, ↓reduceIte]
      have hne : j ≠ A3H.en s := fun h => hj (h ▸ hen)
      rw [hoth j hne]
      exact hR j
  · intro hen
    funext j
    by_cases hj : j ∈ act
    · have hne : j ≠ A3H.en s := fun h => hen (h ▸ hj)
      simp only [step, hj, ↓reduceIte]
      refine Prod.ext (Prod.ext ?_ (Subsingleton.elim (α := Fin 1) _ _)) (Subsingleton.elim _ _)
      apply gAx_injective
      have := key j
      rw [hoth j hne, ← hR j] at this
      exact this
    · simp only [step, hj, ↓reduceIte]

/-- **The fair run follows the tour**, under any frames. -/
theorem A3H.run
    (e : Execution (egoSystem 3 3 3 (Fin 1) 3)
      { init := (0 : Fin 1), initLight := (0 : Fin 1), compute := fun _ v => (0, A3H.tourRule v) })
    (s0 : A3H.St) (h0 : A3H.Real s0 (e.conf 0)) (hfair : e.sched.Fair) :
    ∀ n, ∃ t ≥ n, A3H.Real (A3H.nxt^[n] s0) (e.conf t) := by
  intro n
  induction n with
  | zero => exact ⟨0, le_rfl, h0⟩
  | succ n ih =>
    obtain ⟨t, htn, hR⟩ := ih
    set s := A3H.nxt^[n] s0
    have hex : ∃ t', t ≤ t' ∧ A3H.en s ∈ e.sched t' := by
      obtain ⟨t', h1, h2⟩ := hfair (A3H.en s) t
      exact ⟨t', h1, h2⟩
    classical
    let t' := Nat.find hex
    have ht' : t ≤ t' ∧ A3H.en s ∈ e.sched t' := Nat.find_spec hex
    have hconst : ∀ m, t + m ≤ t' → e.conf (t + m) = e.conf t := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro hm
        have hlt : t + m < t' := by omega
        have hnot : A3H.en s ∉ e.sched (t + m) := by
          intro hin
          exact Nat.find_min hex hlt ⟨by omega, hin⟩
        have hRm : A3H.Real s (e.conf (t + m)) := by rw [ihm (by omega)]; exact hR
        rw [← ihm (by omega), ← add_assoc, e.step_eq]
        exact (A3H.round _ hRm _ _).2 hnot
    have hRt' : A3H.Real s (e.conf t') := by
      have := hconst (t' - t) (by omega)
      rw [show t + (t' - t) = t' by omega] at this
      rw [this]; exact hR
    refine ⟨t' + 1, by omega, ?_⟩
    rw [Function.iterate_succ_apply', e.step_eq]
    exact (A3H.round _ hRt' _ _).1 ht'.2

/-- **A3 on the `3 × 3` grid.** -/
theorem a3Three :
    ∃ (start : Fin 3 → Fin 3 × Fin 3) (rule : HopView (ℤ × ℤ) (Fin 1) → Fin 1 × RobotAct (ℤ × ℤ)),
      ∀ e : Execution (egoSystem 3 3 3 (Fin 1) 3)
          { init := (0 : Fin 1), initLight := (0 : Fin 1), compute := fun _ v => (0, rule v) },
        e.conf 0 = (fun i => ((start i, (0 : Fin 1)), 0)) →
        e.sched.Fair → ∀ v T, ∃ t ≥ T, ∃ i, (e.conf t i).1.1 = v := by
  refine ⟨![((0 : Fin 3), (0 : Fin 3)), (0, 1), (1, 1)], A3H.tourRule, ?_⟩
  intro e h0 hfair v T
  have hR0 : A3H.Real (0, 0) (e.conf 0) := by
    intro i; rw [h0]; exact A3H.d_start i
  obtain ⟨m, hm, i, hi⟩ := A3H.d_cover (A3H.nxt^[T] (0, 0)).1 (A3H.nxt^[T] (0, 0)).2 v.1 v.2
  obtain ⟨t, ht, hR⟩ := A3H.run e (0, 0) hR0 hfair (m + T)
  refine ⟨t, by omega, i, ?_⟩
  apply gAx_injective
  rw [hR i, Function.iterate_add_apply]
  exact hi

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi3
