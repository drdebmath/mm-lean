module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoFill
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, second design: the plan

Hub task #7110, proof design for obligation **P** (`PlanStmt`, CompactDesignTwo.lean, #7018) of
`compact_skyline` (#1765). **Our own schedule, not the printed one** of [Michail2019Transformation]
Theorem 19 (p. 32). The idea of moving modules as holes inside a thick body is that of Akitaya, Fekete,
Kramer, Molaei, Rieck, Stock, Wallner, *Sliding Squares in Parallel*, arXiv 2412.05523v2.

## The rule (it replaces the worm and the timetable of CompactDesignTwo.lean)

The body is a tree `H` on full blocks; its root `r` is the block of the head. The head walks along the
pieces of `F` in depth first order (`Tour`); `al` holds the cells of the pieces that are not finished.
1. Every hole on its way goes one edge **away from the root** in a macro round. Next to a leaf of `H` it
   takes one module out of the leaf, in the reverse of the filling order of TwoFill.lean (`FlowAt`).
2. If the next block is not in the body, it becomes a leaf at the root (`JoinStmt`) and is filled, one
   launch every three macro rounds (`launch`, `fill_block`).
3. If the next block is full and in the body, it becomes the root. No module moves and no hole turns
   (`Ok.reroot`).
4. If the next block is a half emptied leaf that hangs on another block `a`, it is filled from `a`, in the
   same order. Meanwhile nothing else moves and the holes rest near `a`, one in a block; then the head
   enters, and the holes go on their way one by one (`Event`, `release`).
5. A full leaf with at least as many holes as dead modules leaves the body as it is.

**Why the time is `O(n)`**: a step of the head costs `O(1)` (`enter`), and `O(1)` more for every module
that leaves a corner of a block, which happens once per module (`Go`); the tour has `O(n)` steps.

**Gap in the prose rule of CompactDesignTwo.lean** (written argument): in case 4 the modules left in the
block may hang on `a` alone, and `a` is emptied next; to wait for the holes under way costs the length of
the body, at every step if the body closes up in a ring of blocks. Hence the obligations asked for in the
brief change:

| asked for in the brief | here |
|---|---|
| a piece is made thick at most twice | not needed; the steps of the tour are counted (`TourStmt`, `tour_run`) |
| holes on the way down never wait | `Flow`; every hole moves in every macro round |
| the worm turns within the length of its thick path | no worm; `Ok.reroot` (PROVED) costs nothing |
| the material of the worm comes from the nearest thick pieces | not needed; holes may go to any leaf |
| the rest stays connected in the backward steps | `RestStmt` |
| the end is a `Chain` | `EndStmt` |

## Status

| source | Lean name | status |
|---|---|---|
| obligation P of #7018 (own) | `planStmt_of_obligations` | PROVED (CONDITIONAL: `StartStmt` (`startStmt`, TwoStart.lean), `RestStmt` (`restStmt`, TwoRest.lean), `CornerStmt` (`cornerStmt`, TwoCorner.lean), `FlowStmt` (`flowStmt`, TwoFlow.lean), `JoinStmt` (`joinStmt`, TwoJoin.lean), `EventStmt` (`eventStmt`, TwoEvent.lean), `GrowStmt` (`growStmt`, TwoGrow.lean), `TourStmt` (`tourStmt`, TwoTour.lean), `EndStmt` (`endStmt`, TwoEnd.lean)) |
| statement of hub task #1765, for [Michail2019Transformation] Thm 19 p. 32 | `compactSkyline_of_plan` | PROVED (CONDITIONAL: these nine and `BirthStmt` (`birthStmt`, TwoMain.lean), `SmallStmt` (`smallStmt`, TwoSmall.lean), `FinishStmt` (`finishStmt`, TwoSmall.lean)); the unconditional `compact_skyline` follows, #1765 (Compact.lean has `sorry`) |
| a full block of the body becomes the root (own) | `Ok.reroot` | PROVED |
| one launch from the root (own) | `launch` | PROVED |
| a hole at rest goes on its way (own) | `release` | PROVED |
| a block next to the root is filled in `O(1)` (own) | `fill_block` | PROVED (CONDITIONAL: `FlowAt K`, supplied by `flowStmt`, TwoFlow.lean) |
| a step of the head costs `O(1)` (own) | `enter` | PROVED (CONDITIONAL: `JoinStmt` (`joinStmt`, TwoJoin.lean), `Flow` (`flowStmt`, TwoFlow.lean), `Event` (`eventStmt`, TwoEvent.lean)) |
| the tour adds up (own) | `tour_run` | PROVED (CONDITIONAL: the conclusion of `enter`, with the proved hypotheses supplied) |
| the body grows (own) | `grow_run` | PROVED (CONDITIONAL: `Grow`, from `growStmt`, TwoGrow.lean) |
| parallel steps are rounds of `c ≥ 1` moves (own) | `opRun_of_parRun` | PROVED |
| **M**: the macro round (own) | `flowStmt` (TwoFlow.lean) | PROVED |
| **V**: the half emptied leaf (own) | `eventStmt` (TwoEvent.lean) | PROVED |
| **G**: the body grows (own) | `growStmt` (TwoGrow.lean) | PROVED |
| **E**: the end (own) | `endStmt` (TwoEnd.lean) | PROVED |
| **S**: a start is a state (own) | `startStmt` (TwoStart.lean) | PROVED |
| **R**: connected without the material of a leaf (own) | `restStmt` (TwoRest.lean) | PROVED |
| **C**: a corner module goes to a hole (own) | `cornerStmt` (TwoCorner.lean) | PROVED |
| **J**: a block next to the root becomes a leaf (own) | `joinStmt` (TwoJoin.lean) | PROVED |
| **T**: the tour of the head (own) | `tourStmt` (TwoTour.lean) | PROVED |

No row of the survey is booked.

## Proof tasks (flat, hardest first; all nine PROVED in their files)

1. **M** `FlowStmt` (`flowStmt`, TwoFlow.lean; #7137): the macro round. Colour the blocks modulo 5, so that the windows of one colour are
   disjoint; hop by `hopAt`; empty by `IsOrder.empty`, backwards, connected by R; corners by C, one at a
   time. A leaf that holds a hole gives it back to its parent first. The mass leaves a hole somewhere to go.
2. **V** `EventStmt` (`eventStmt`, TwoEvent.lean; #7138): case 4. With about 1600 full blocks near `a` every hole has a block to rest in;
   `release` and `Flow` do the rest.
3. **G** `GrowStmt` (`growStmt`, TwoGrow.lean; #7139): from three blocks to a large body. Each time `O(n)` steps for one more finished
   piece, a leaf of the tree of pieces: go to it along a shortest path of blocks. A half emptied leaf in
   the way is first emptied into another block that is not full.
4. **E** `EndStmt` (`endStmt`, TwoEnd.lean; #7140): no living cells. Start at the last column of the body and go right.
5. **C** `CornerStmt` (PROVED, `cornerStmt` in TwoCorner.lean): a hole walks to a neighbour of the corner, then the corner module slides in. The
   window is the whole plane, since a module outside may hang on this neighbour within every small window.
6. **T** `TourStmt` (PROVED, `tourStmt` in TwoTour.lean): depth first walk on a spanning tree of the pieces. Combinatorics only.
7. **R** `RestStmt` (PROVED, `restStmt` in TwoRest.lean): al is connected, the tree without a leaf is connected, the root touches al.
8. **J** `JoinStmt` (PROVED, `joinStmt` in TwoJoin.lean): a tree with one more leaf; `fillOrdAt` gives the order.
9. **S** `StartStmt` (PROVED, `startStmt` in TwoStart.lean): three blocks in a row are a state.

`FlowStmt`, `EventStmt`, `GrowStmt` and `EndStmt` have earlier obligations as hypotheses, so they could be
proved in any order; all four are now proved (`flowStmt`, `eventStmt`, `growStmt`, `endStmt`).
`planStmt_of_obligations` and `compactSkyline_of_plan` hold with their hypotheses supplied from the files
above, and the unconditional `compact_skyline` follows, #1765 (Compact.lean has `sorry`). `FillOrdAt` of
TwoFill.lean is all the plan needs about filling and emptying.

## Tests (evidence, not proof; numbers in the notes of hub task #7110)

Program on the level of blocks, side 6, launches 3 macro rounds apart, start with 35 blocks: `T / |F|` for
`|F|` about 1000, 2000, 4000, 8000 does not grow on any family: L-tooth combs with `R = 3m`, `3m + 1`
(at most 20), `6m - 1` (24, 24, 30, 32, then 33.0 up to 63363 modules), nested, U-shaped and two-sided
combs, the shapes of #7015 and #7016, spirals, rings, mazes; at most 25 except for `6m - 1`. The
tile-and-growth adversary of #7010 with this rule as its objective: 2449 evaluations, no failure, no growth.
Single moves simulated over 13 whole runs (side 6 and 8, up to 4621 modules), each parallel step checked by
a separate program: all correct. Rule 5 never came up in a run, so it is untested (the programs only let a
leaf without dead modules leave the body). Not tested either: side 40, `GrowStmt`.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Plan

open MobilityMatters.Assemble.Matter.Centralised.Parallel

/-! ## Cost of a run -/

/-- The corners of the blocks. -/
def corners : Set Cell := {p | ∃ b, p ∈ blk b ∧ p ∉ body b}

/-- The number of modules on corners of blocks. -/
noncomputable def cnum (S : Set Cell) : ℕ := (S ∩ corners).ncard

/-- `S'` is reached from `S` by parallel steps, at most `K` of them and `K` more for every module that
leaves a corner of a block for good. -/
def Go (K : ℕ) (S S' : Set Cell) : Prop :=
  ∃ T d : ℕ, ParRun T S S' ∧ cnum S' + d ≤ cnum S ∧ T ≤ K + K * d

/-! ## States of the plan -/

/-- The middle spot of a block. A hole on its way stops there. -/
def mid (b : Cell) : Cell := (40 * b.1 + 20, 40 * b.2 + 20)

/-- A second spot of a block, where a hole can rest. -/
def bay (b : Cell) : Cell := (40 * b.1 + 8, 40 * b.2 + 8)

/-- A state of the plan. -/
structure St where
  /-- the living cells: the pieces that are not finished -/
  al : Set Cell
  /-- the other modules, the material of the body (a cell counts also if a hole rests on it) -/
  fil : Set Cell
  /-- the blocks with a hole in the middle -/
  hol : Set Cell
  /-- the blocks with a hole at rest on the second spot -/
  stay : Set Cell
  /-- the blocks of the body -/
  T : Set Cell
  /-- the tree on the blocks of the body -/
  H : SimpleGraph Cell
  /-- the root: the block of the head -/
  r : Cell

/-- The shape of a state. -/
def St.shape (σ : St) : Set Cell :=
  (σ.al ∪ σ.fil) \ {p | (∃ b ∈ σ.hol, p = mid b) ∨ ∃ b ∈ σ.stay, p = bay b}

/-- The body of the block `b` is full, up to the holes on the two spots. -/
def Full (σ : St) (b : Cell) : Prop := body b ⊆ σ.al ∪ σ.fil

/-- The block `b` is a leaf of the tree, and it hangs on `a`. -/
def Leaf (σ : St) (a b : Cell) : Prop := σ.H.Adj a b ∧ ∀ x, σ.H.Adj x b → x = a

/-- The block `r` holds a cell of `al` or touches one. -/
def Att (al : Set Cell) (r : Cell) : Prop :=
  al = ∅ ∨ ∃ p ∈ al, p ∈ blk r ∨ ∃ q ∈ body r, grid.Adj p q

/-- **The invariant of the plan.** -/
structure Ok (σ : St) : Prop where
  fin : (σ.al ∪ σ.fil).Finite
  dis : Disjoint σ.al σ.fil
  conn : ConnectedShape σ.shape
  alive : σ.al = ∅ ∨ ConnectedShape σ.al
  home : ∀ p ∈ σ.fil, ∃ b, (b ∈ σ.T ∨ b ∈ σ.hol ∨ b ∈ σ.stay) ∧ p ∈ blk b
  root : σ.r ∈ σ.T
  edge : ∀ a b, σ.H.Adj a b → a ∈ σ.T ∧ b ∈ σ.T ∧ grid.Adj a b
  reach : ∀ b ∈ σ.T, σ.H.Reachable σ.r b
  acyc : σ.H.IsAcyclic
  rootFull : Full σ σ.r
  part : ∀ b ∈ σ.T, Full σ b ∨ ∃ (a : Cell) (m : ℕ) (y : ℕ → Cell) (j : ℕ), Leaf σ a b ∧ Full σ a ∧
    IsOrder 130 a b (σ.al ∩ blk b) m y ∧ j < m ∧ ∀ p ∈ blk b, (p ∈ σ.fil ↔ ∃ i < j, p = y i)
  hole : ∀ b, b ∈ σ.hol ∨ b ∈ σ.stay → Full σ b ∧ (b ∉ σ.T → (σ.al ∩ blk b).Nonempty ∧
    ((σ.fil ∩ blk b).ncard ≤ 1 ∨ b ∈ σ.hol ∧ b ∈ σ.stay ∧ (σ.fil ∩ blk b).ncard ≤ 2))
  gap : ∀ a ∈ σ.hol, ∀ b ∈ σ.hol, a ∈ σ.T → b ∈ σ.T → a ≠ b → 3 ≤ σ.H.dist a b
  att : Att σ.al σ.r
  dead : ∀ g ∈ σ.fil, g ∈ corners → ∀ b, g ∈ blk b → ∀ q ∈ blk b, grid.Adj q g → q ∉ σ.al

/-- There are at least `N` modules more than living cells. -/
def Mass (N : ℕ) (σ : St) : Prop := σ.al.ncard + N ≤ σ.shape.ncard

/-- No hole of the body is at rest. -/
def Tidy (σ : St) : Prop := ∀ b ∈ σ.stay, b ∉ σ.T

/-- No hole on its way is nearer than `k` to the root. -/
def Clear (k : ℕ) (σ : St) : Prop := ∀ b ∈ σ.hol, b ∈ σ.T → k ≤ σ.H.dist σ.r b

/-- The block `w` is being filled from the root. -/
def Held (σ : St) (w : Cell) : Prop := Leaf σ σ.r w ∧ ¬ Full σ w

/-- The number of cells missing in the block `w`. -/
noncomputable def miss (σ : St) (w : Cell) : ℕ := (body w \ (σ.al ∪ σ.fil)).ncard

/-- One step of the head, from the block `r` to the adjacent block `w`. The living cells that die lie in
the block that the head leaves, with their whole pieces; the others stay connected. -/
structure Step (al : Set Cell) (r : Cell) (al' : Set Cell) (w : Cell) : Prop where
  adj : grid.Adj r w
  sub : al' ⊆ al
  loc : ∀ p ∈ al, p ∉ al' → p ∈ blk r
  whole : ∀ p ∈ al, p ∉ al' → ∀ q ∈ al', grid.Adj q p → q ∉ blk r
  alive : al' = ∅ ∨ ConnectedShape al'
  att : Att al' w

/-- A tour of `k` steps of the head. -/
inductive Tour : ℕ → Set Cell → Cell → Set Cell → Cell → Prop
  | nil (al : Set Cell) (r : Cell) : Tour 0 al r al r
  | cons {k : ℕ} {al al' al'' : Set Cell} {r w r'' : Cell} : Step al r al' w → Tour k al' w al'' r'' →
      Tour (k + 1) al r al'' r''

/-! ## The obligations -/

/-- **R**: without the material of a leaf `b` the shape is connected, whatever spots of the other full
blocks are empty. This is what a backward round needs. -/
def RestStmt : Prop :=
  ∀ (σ : St) (a b : Cell) (S : Set Cell), Ok σ → Leaf σ a b → b ≠ σ.r → S ⊆ σ.al ∪ σ.fil →
    (∀ p ∈ σ.al ∪ σ.fil, p ∉ S → ∃ b', b' ≠ b ∧ Full σ b' ∧ p ∈ spots b') →
    ConnectedShape (S \ (σ.fil ∩ blk b))

/-- **C**: a dead module at a corner of a full block goes to a hole of the next thick block. -/
def CornerStmt : Prop :=
  ∃ c : ℕ, ∀ (S X : Set Cell) (A B q g : Cell), grid.Adj A B → Thick S A → body B ⊆ S → q ∈ spots A →
    q ∉ S → g ∈ S → g ∈ blk B → g ∉ body B → X ⊆ S ∩ blk B → g ∉ X → (∀ p ∈ blk B, grid.Adj p g → p ∉ X) →
    ConnectedShape S → ConnectedShape ((S \ blk B) ∪ X) → LocalRun c Set.univ S (insert q (S \ {g}))

/-- `σ'` comes from `σ` at the cost `K`, with the same living cells and the same root; the body and the
holes at rest do not grow. -/
structure Next (K : ℕ) (σ σ' : St) : Prop where
  ok : Ok σ'
  go : Go K σ.shape σ'.shape
  al : σ'.al = σ.al
  r : σ'.r = σ.r
  stay : σ'.stay ⊆ σ.stay
  T : σ'.T ⊆ σ.T

/-- One macro round of cost `K`: every hole on its way goes one edge away from the root or takes a module
out of a leaf (a full leaf with at least as many holes as dead modules leaves the body as it is, with its
holes); a block `w` that is being filled from the root stays as it is. -/
def FlowAt (K : ℕ) : Prop :=
  ∀ (σ : St) (w : Cell), Ok σ → Mass 4788 σ → ∃ σ' : St, Next K σ σ' ∧
    (∀ k, Clear k σ → Clear (k + 1) σ') ∧
    (Held σ w → Leaf σ' σ'.r w ∧ σ'.fil ∩ blk w = σ.fil ∩ blk w)

/-- The macro round costs `O(1)`. -/
def Flow : Prop := ∃ K : ℕ, FlowAt K

/-- **M**: the macro round. -/
def FlowStmt : Prop := RestStmt → CornerStmt → Flow

/-- **J**: a block next to the root that is not in the body becomes a leaf of the tree. No module moves. -/
def JoinStmt : Prop :=
  ∀ (σ : St) (w : Cell), Ok σ → Clear 3 σ → grid.Adj σ.r w → w ∉ σ.T →
    ∃ σ' : St, Ok σ' ∧ σ'.shape = σ.shape ∧ σ'.al = σ.al ∧ σ'.r = σ.r ∧ Leaf σ' σ'.r w ∧
      σ'.stay = σ.stay ∧ σ'.T = insert w σ.T

/-- The head enters a half emptied leaf `w` that hangs on another block than the root. -/
def Event : Prop :=
  ∃ K N : ℕ, ∀ (σ : St) (a w : Cell) (al' : Set Cell), Ok σ → Tidy σ → Mass N σ →
    Step σ.al σ.r al' w → Leaf σ a w → a ≠ σ.r → ¬ Full σ w →
    ∃ σ' : St, Ok σ' ∧ Tidy σ' ∧ Go K σ.shape σ'.shape ∧ σ'.al = al' ∧ σ'.r = w

/-- **V**: the half emptied leaf. -/
def EventStmt : Prop := Flow → Event

/-- One more piece dies, slowly, while the body is small. -/
def Grow : Prop :=
  ∀ N : ℕ, ∃ K : ℕ, ∀ σ : St, Ok σ → Tidy σ → Mass 4788 σ → ¬ Mass N σ → σ.al ≠ ∅ →
    ∃ (σ' : St) (T : ℕ), Ok σ' ∧ Tidy σ' ∧ ParRun T σ.shape σ'.shape ∧ σ'.al ⊆ σ.al ∧ σ'.al ≠ σ.al ∧
      T ≤ K * σ.shape.ncard + K

/-- **G**: the body grows. -/
def GrowStmt : Prop := Flow → Grow

/-- **T**: the tour of the head along the pieces. No module and no body here. -/
def TourStmt : Prop :=
  ∃ K : ℕ, ∀ (al : Set Cell) (r : Cell), al.Finite → ConnectedShape al → Att al r →
    ∃ (k : ℕ) (r' : Cell), Tour k al r ∅ r' ∧ k ≤ K * al.ncard + K

/-- From a state without living cells to a chain. -/
def End : Prop :=
  ∃ K : ℕ, ∀ σ : St, Ok σ → Tidy σ → Mass 4788 σ → σ.al = ∅ →
    ∃ (T : ℕ) (G : Set Cell), ParRun T σ.shape G ∧ Chain G ∧ T ≤ K * σ.shape.ncard + K

/-- **E**: the end. -/
def EndStmt : Prop := Flow → End

/-- **S**: the start. No module moves. -/
def StartStmt : Prop :=
  ∀ S : Set Cell, Started S → S.Finite → ∃ σ : St, Ok σ ∧ Tidy σ ∧ σ.shape = S ∧ Mass 4788 σ

/-! ## Runs and costs -/

theorem parRun_ncard {T : ℕ} {S G : Set Cell} (h : ParRun T S G) (hS : ConnectedShape S)
    (hf : S.Finite) : G.ncard = S.ncard := by
  obtain ⟨⟨x, hx⟩, -⟩ := parRun_good h hS hf
  exact (goodRun_ncard hx).1

theorem Go.refl (K : ℕ) (S : Set Cell) : Go K S S :=
  ⟨0, 0, ParRun.nil S, by omega, by omega⟩

theorem Go.mono {K K' : ℕ} {S S' : Set Cell} (h : Go K S S') (hK : K ≤ K') : Go K' S S' := by
  obtain ⟨T, d, h1, h2, h3⟩ := h
  exact ⟨T, d, h1, h2, h3.trans (Nat.add_le_add hK (Nat.mul_le_mul_right d hK))⟩

theorem Go.trans {K K' : ℕ} {S S' S'' : Set Cell} (h : Go K S S') (h' : Go K' S' S'') :
    Go (K + K') S S'' := by
  obtain ⟨T, d, h1, h2, h3⟩ := h
  obtain ⟨T', d', h1', h2', h3'⟩ := h'
  refine ⟨T + T', d + d', h1.append h1', by omega, ?_⟩
  have e : (K + K') * (d + d') = K * d + K * d' + K' * d + K' * d' := by ring
  rw [e]
  omega

theorem parRun_of_opRun {c T : ℕ} {S G : Set Cell} (h : OpRun c T S G) : ParRun (c * T) S G := by
  induction h with
  | nil S => exact ParRun.nil S
  | @cons T S S' G h1 _ ih =>
    have h2 := (opStep_parRun h1).append ih
    rwa [show c * (T + 1) = c + c * T by ring]

/-- Simultaneous local moves are a round of one move. -/
theorem opRound_of_fwd {c : ℕ} (hc : 1 ≤ c) {S S' : Set Cell} (h : FwdStep S S') : OpRound c S S' := by
  obtain ⟨I, a, b, d, W, hm, rfl⟩ := h
  refine ⟨I, fun i => insert (b i) (S \ {a i}), W, hm.disj, fun i hi => ?_, fun i hi p hp => ?_,
    fun p hp => ?_⟩
  · refine LocalRun.mono (c := 1) ?_ hc
    refine ⟨fun t => if t = 0 then S else insert (b i) (S \ {a i}), by simp, by simp, fun t ht => ?_⟩
    obtain rfl : t = 0 := by omega
    exact Or.inr ⟨a i, b i, d i, by simpa using hm.loc i hi, by simp⟩
  · constructor
    · rintro (⟨h1, h2⟩ | ⟨j, hj, rfl⟩)
      · exact Or.inr ⟨h1, h2 i hi⟩
      · obtain rfl := hm.eq_of_mem hi hj hp (hm.loc j hj).end_mem
        exact Or.inl rfl
    · rintro (rfl | ⟨h1, h2⟩)
      · exact Or.inr ⟨i, hi, rfl⟩
      · refine Or.inl ⟨h1, fun j hj he => h2 ?_⟩
        obtain rfl := hm.eq_of_mem hi hj hp (by rw [he]; exact (hm.loc j hj).start_mem)
        exact he
  · constructor
    · rintro (⟨h1, -⟩ | ⟨j, hj, rfl⟩)
      · exact h1
      · exact absurd (hm.loc j hj).end_mem (hp j hj)
    · intro h1
      refine Or.inl ⟨h1, fun j hj he => hp j hj ?_⟩
      rw [he]; exact (hm.loc j hj).start_mem

/-- **Parallel steps are rounds of the plan**, for every number `c ≥ 1` of moves per round. -/
theorem opRun_of_parRun {c T : ℕ} (hc : 1 ≤ c) {S G : Set Cell} (h : ParRun T S G) : OpRun c T S G := by
  induction h with
  | nil S => exact OpRun.nil S
  | cons h1 _ ih =>
    refine OpRun.cons ?_ ih
    rcases h1 with h1 | ⟨h0, h1⟩
    · exact Or.inl (opRound_of_fwd hc h1)
    · exact Or.inr ⟨h0, opRound_of_fwd hc h1⟩

/-- A filling needs at least one move. -/
theorem not_fillAt_zero : ¬ FillAt 0 := by
  intro h
  have hq : ((4, 4) : Cell) ∈ spots 0 := ⟨1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  have hb : ((4, 4) : Cell) ∈ body 0 := by simp [body, blk]
  have hB : ((44, 4) : Cell) ∈ body ((1, 0) : Cell) := by simp [body, blk]
  have hn : ((44, 4) : Cell) ∉ body 0 := by simp [body, blk]
  obtain ⟨y, hy, σ, h0, h1, -⟩ := h (body 0) 0 (1, 0) (4, 4) ⟨(1, 0),
      by simp [MobilityMatters.Problems.unit4], by simp⟩
    (by intro p hp; exact absurd hp.1 hp.2) hq hb ⟨_, hB, hn⟩
  have h2 : y ∈ body 0 := by
    rw [← h0, h1]; exact Or.inl rfl
  exact hy.2 h2

/-! ## Blocks -/

theorem blk_unique {a b p : Cell} (h1 : p ∈ blk a) (h2 : p ∈ blk b) : a = b := by
  obtain ⟨a1, a2, a3, a4⟩ := h1
  obtain ⟨b1, b2, b3, b4⟩ := h2
  exact Prod.ext (by omega) (by omega)

theorem mid_mem_spots (b : Cell) : mid b ∈ spots b :=
  ⟨5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by simp [mid]⟩

theorem mid_mem_body (b : Cell) : mid b ∈ body b := by
  simp only [mid, body, blk, Set.mem_ofPred_eq]
  omega

theorem bay_mem_spots (b : Cell) : bay b ∈ spots b :=
  ⟨2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by simp [bay]⟩

theorem bay_mem_body (b : Cell) : bay b ∈ body b := by
  simp only [bay, body, blk, Set.mem_ofPred_eq]
  omega

theorem bay_inj {a b : Cell} (h : bay a = bay b) : a = b :=
  blk_unique (bay_mem_body a).1 (h ▸ (bay_mem_body b).1)

theorem mid_ne_bay (a b : Cell) : mid a ≠ bay b := by
  intro h
  have h1 : 40 * a.1 + 20 = 40 * b.1 + 8 := congrArg Prod.fst h
  omega

theorem mid_inj {a b : Cell} (h : mid a = mid b) : a = b :=
  blk_unique (mid_mem_body a).1 (h ▸ (mid_mem_body b).1)

theorem body_ncard_le (b : Cell) : (body b).ncard ≤ 1600 := by
  have h : body b ⊆ ((Finset.Icc (40 * b.1) (40 * b.1 + 39) ×ˢ Finset.Icc (40 * b.2) (40 * b.2 + 39) :
      Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    rintro p ⟨⟨h1, h2, h3, h4⟩, -⟩
    simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
    omega
  refine (Set.ncard_le_ncard h (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, Finset.card_product, Int.card_Icc, Int.card_Icc]
  have e1 : (40 * b.1 + 39 + 1 - 40 * b.1).toNat = 40 := by omega
  have e2 : (40 * b.2 + 39 + 1 - 40 * b.2).toNat = 40 := by omega
  rw [e1, e2]

/-! ## States -/

theorem Ok.shape_finite {σ : St} (h : Ok σ) : σ.shape.Finite := h.fin.subset Set.sdiff_subset

theorem Leaf.unique {σ : St} {a a' b : Cell} (h : Leaf σ a b) (h' : Leaf σ a' b) : a = a' :=
  h'.2 a h.1

theorem Full.congr {σ σ' : St} {w : Cell} (h : Full σ w) (ha : σ'.al = σ.al)
    (hf : σ'.fil ∩ blk w = σ.fil ∩ blk w) : Full σ' w := by
  intro p hp
  rcases h hp with h1 | h1
  · exact Or.inl (ha ▸ h1)
  · have : p ∈ σ'.fil ∩ blk w := hf ▸ ⟨h1, hp.1⟩
    exact Or.inr this.1

theorem miss_congr {σ σ' : St} {w : Cell} (ha : σ'.al = σ.al)
    (hf : σ'.fil ∩ blk w = σ.fil ∩ blk w) : miss σ' w = miss σ w := by
  unfold miss
  congr 1
  ext p
  have : p ∈ blk w → (p ∈ σ'.fil ↔ p ∈ σ.fil) := fun hp =>
    ⟨fun h => ((Set.ext_iff.1 hf p).1 ⟨h, hp⟩).1, fun h => ((Set.ext_iff.1 hf p).2 ⟨h, hp⟩).1⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h3 => h2 ?_⟩
    rcases h3 with h3 | h3
    · exact Or.inl (ha ▸ h3)
    · exact Or.inr ((this h1.1).2 h3)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h3 => h2 ?_⟩
    rcases h3 with h3 | h3
    · exact Or.inl (ha ▸ h3)
    · exact Or.inr ((this h1.1).1 h3)

/-- The mass of a state does not drop. -/
theorem Mass.next {σ σ' : St} {N T : ℕ} (h : Mass N σ) (hσ : Ok σ) (hr : ParRun T σ.shape σ'.shape)
    (hs : σ'.al ⊆ σ.al) : Mass N σ' := by
  have h1 := parRun_ncard hr hσ.conn hσ.shape_finite
  have h2 := Set.ncard_le_ncard hs (hσ.fin.subset Set.subset_union_left)
  unfold Mass at *
  omega

theorem Mass.go {σ σ' : St} {N K : ℕ} (h : Mass N σ) (hσ : Ok σ) (hr : Go K σ.shape σ'.shape)
    (hs : σ'.al ⊆ σ.al) : Mass N σ' := by
  obtain ⟨T, d, h1, -⟩ := hr
  exact h.next hσ h1 hs

theorem Mass.mono {σ : St} {N N' : ℕ} (h : Mass N σ) (hN : N' ≤ N) : Mass N' σ := by
  unfold Mass at *
  omega

/-- **The head enters a full block of the body**: it only becomes the root; no module moves, and no hole
turns round. The pieces that die become material. -/
theorem Ok.reroot {σ : St} (h : Ok σ) {w : Cell} {al' : Set Cell} (hw : w ∈ σ.T) (hf : Full σ w)
    (hs : Step σ.al σ.r al' w) :
    ∃ σ' : St, Ok σ' ∧ σ'.shape = σ.shape ∧ σ'.al = al' ∧ σ'.r = w ∧
      σ'.stay = σ.stay ∧ σ'.T = σ.T := by
  have hun : al' ∪ (σ.fil ∪ (σ.al \ al')) = σ.al ∪ σ.fil := by
    ext p
    have := @hs.sub p
    simp only [Set.mem_union, Set.mem_sdiff]
    tauto
  have hal : ∀ b, b ≠ σ.r → al' ∩ blk b = σ.al ∩ blk b := by
    intro b hb
    ext p
    constructor
    · exact fun hp => ⟨hs.sub hp.1, hp.2⟩
    · refine fun hp => ⟨?_, hp.2⟩
      by_contra hn
      exact hb (blk_unique hp.2 (hs.loc p hp.1 hn))
  have hsh : (al' ∪ (σ.fil ∪ (σ.al \ al'))) \
      {p | (∃ b ∈ σ.hol, p = mid b) ∨ ∃ b ∈ σ.stay, p = bay b} = σ.shape := by
    rw [hun]; rfl
  refine ⟨⟨al', σ.fil ∪ (σ.al \ al'), σ.hol, σ.stay, σ.T, σ.H, w⟩, ?_, hsh, rfl, rfl, rfl, rfl⟩
  have hfull : ∀ b, Full σ b → body b ⊆ al' ∪ (σ.fil ∪ (σ.al \ al')) := fun b hb => by
    rw [hun]; exact hb
  have hfil : ∀ b, b ≠ σ.r → (σ.fil ∪ (σ.al \ al')) ∩ blk b = σ.fil ∩ blk b := by
    intro b hb
    ext p
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact ⟨h1, h2⟩
      · exact absurd (blk_unique h2 (hs.loc p h1.1 h1.2)) hb
    · exact fun h1 => ⟨Or.inl h1.1, h1.2⟩
  refine
    { fin := by change (al' ∪ (σ.fil ∪ (σ.al \ al'))).Finite; rw [hun]; exact h.fin
      dis := ?_
      conn := by have := h.conn; rw [← hsh] at this; exact this
      alive := hs.alive
      home := ?_
      root := hw
      edge := h.edge
      reach := fun b hb => (h.reach w hw).symm.trans (h.reach b hb)
      acyc := h.acyc
      rootFull := hfull w hf
      part := ?_
      hole := ?_
      gap := h.gap
      att := hs.att
      dead := ?_ }
  · refine Set.disjoint_left.2 fun p hp hq => ?_
    rcases hq with hq | hq
    · exact Set.disjoint_left.1 h.dis (hs.sub hp) hq
    · exact hq.2 hp
  · rintro p (hp | hp)
    · exact h.home p hp
    · exact ⟨σ.r, Or.inl h.root, hs.loc p hp.1 hp.2⟩
  · intro b hb
    rcases h.part b hb with h1 | ⟨a, m, y, j, h1, h2, h3, h4, h5⟩
    · exact Or.inl (hfull b h1)
    · by_cases hbr : b = σ.r
      · exact Or.inl (hfull b (hbr ▸ h.rootFull))
      · refine Or.inr ⟨a, m, y, j, h1, hfull a h2, ?_, h4, fun p hp => ?_⟩
        · change IsOrder 130 a b (al' ∩ blk b) m y
          rw [hal b hbr]; exact h3
        · rw [← h5 p hp]
          constructor
          · rintro (h6 | h6)
            · exact h6
            · exact absurd (blk_unique hp (hs.loc p h6.1 h6.2)) hbr
          · exact Or.inl
  · intro b hb
    obtain ⟨h1, h2⟩ := h.hole b hb
    refine ⟨hfull b h1, fun h3 => ?_⟩
    have hbr : b ≠ σ.r := fun he => h3 (he ▸ h.root)
    change (al' ∩ blk b).Nonempty ∧ (((σ.fil ∪ (σ.al \ al')) ∩ blk b).ncard ≤ 1 ∨
      b ∈ σ.hol ∧ b ∈ σ.stay ∧ ((σ.fil ∪ (σ.al \ al')) ∩ blk b).ncard ≤ 2)
    rw [hal b hbr, hfil b hbr]
    exact h2 h3
  · rintro g (hg | hg) hc b hb q hq hqg
    · exact fun h1 => h.dead g hg hc b hb q hq hqg (hs.sub h1)
    · intro h1
      have := blk_unique hb (hs.loc g hg.1 hg.2)
      exact hs.whole g hg.1 hg.2 q h1 hqg (this ▸ hq)

/-- **One launch**: the root gives one module to the block that is being filled. -/
theorem launch {σ : St} (h : Ok σ) {w : Cell} (hw : Held σ w) (hc : Clear 3 σ) :
    ∃ σ' : St, Next 130 σ σ' ∧ Leaf σ' σ'.r w ∧ miss σ' w + 1 = miss σ w := by
  obtain ⟨hl, hnf⟩ := hw
  obtain ⟨-, hwT, hadj⟩ := h.edge _ _ hl.1
  have hrw : σ.r ≠ w := hadj.ne
  obtain hf | ⟨a, m, y, j, h1, -, h3, h4, h5⟩ := h.part w hwT
  · exact absurd hf hnf
  obtain rfl := h1.unique hl
  have hrh : σ.r ∉ σ.hol := fun hr => by
    have := hc _ hr h.root
    simp at this
  have hwh : w ∉ σ.hol := fun hr => hnf (h.hole w (Or.inl hr)).1
  have hws : w ∉ σ.stay := fun hr => hnf (h.hole w (Or.inr hr)).1
  obtain ⟨hyB, hyX⟩ : y j ∈ body w \ (σ.al ∩ blk w) := (h3.cells _).2 ⟨j, h4, rfl⟩
  have hyal : y j ∉ σ.al := fun hy => hyX ⟨hy, hyB.1⟩
  have hyf : y j ∉ σ.fil := fun hy => by
    obtain ⟨i, hi, he⟩ := (h5 _ hyB.1).1 hy
    have := h3.inj j h4 i (by omega) he
    omega
  have hmw : ∀ b ∈ σ.hol, mid b ∉ blk w := fun b hb hm =>
    hwh (blk_unique (mid_mem_body b).1 hm ▸ hb)
  have hbw : ∀ b ∈ σ.stay, bay b ∉ blk w := fun b hb hm =>
    hws (blk_unique (bay_mem_body b).1 hm ▸ hb)
  have hmr : mid σ.r ∈ σ.shape := by
    refine ⟨h.rootFull (mid_mem_body _), ?_⟩
    rintro (⟨b, hb, he⟩ | ⟨b, hb, he⟩)
    · exact hrh (mid_inj he ▸ hb)
    · exact mid_ne_bay _ _ he
  have hym : ∀ b, b ≠ w → y j ≠ mid b := fun b hb he =>
    hb (blk_unique (mid_mem_body b).1 (he ▸ hyB.1))
  have hyb : ∀ b, b ≠ w → y j ≠ bay b := fun b hb he =>
    hb (blk_unique (bay_mem_body b).1 (he ▸ hyB.1))
  let σ' : St := ⟨σ.al, insert (y j) σ.fil, insert σ.r σ.hol, σ.stay, σ.T, σ.H, σ.r⟩
  have hsh : σ'.shape = insert (y j) (σ.shape \ {mid σ.r}) := by
    ext p
    constructor
    · rintro ⟨h6, h7⟩
      by_cases hp : p = y j
      · exact Or.inl hp
      · refine Or.inr ⟨⟨?_, ?_⟩, fun h8 => h7 (Or.inl ⟨σ.r, Or.inl rfl, h8⟩)⟩
        · rcases h6 with h6 | h6 | h6
          · exact Or.inl h6
          · exact absurd h6 hp
          · exact Or.inr h6
        · rintro (⟨b, hb, he⟩ | h8)
          · exact h7 (Or.inl ⟨b, Or.inr hb, he⟩)
          · exact h7 (Or.inr h8)
    · rintro (rfl | ⟨⟨h6, h7⟩, h8⟩)
      · refine ⟨Or.inr (Or.inl rfl), ?_⟩
        rintro (⟨b, rfl | hb, he⟩ | ⟨b, hb, he⟩)
        · exact hym _ hrw he
        · exact hym _ (fun h9 => hwh (h9 ▸ hb)) he
        · exact hyb _ (fun h9 => hws (h9 ▸ hb)) he
      · refine ⟨h6.imp id Or.inr, ?_⟩
        rintro (⟨b, rfl | hb, he⟩ | h9)
        · exact h8 he
        · exact h7 (Or.inl ⟨b, hb, he⟩)
        · exact h7 (Or.inr h9)
  have hrun : LocalRun 130 (win σ.r w) σ.shape σ'.shape := by
    rw [hsh]
    refine h3.next j h4 σ.shape (mid σ.r) (fun p hp => ?_) (fun p hp => ?_) (mid_mem_spots _) hmr
    · constructor
      · rintro ⟨h6 | h6, -⟩
        · exact Or.inl ⟨h6, hp⟩
        · exact Or.inr ((h5 p hp).1 h6)
      · intro h6
        refine ⟨?_, ?_⟩
        · rcases h6 with h6 | h6
          · exact Or.inl h6.1
          · exact Or.inr ((h5 p hp).2 h6)
        · rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
          · exact hmw b hb hp
          · exact hbw b hb hp
    · by_contra hs
      refine hp.2 ⟨h.rootFull hp.1, ?_⟩
      rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
      · obtain rfl := blk_unique (mid_mem_body b).1 hp.1.1
        exact hs (mid_mem_spots _)
      · obtain rfl := blk_unique (bay_mem_body b).1 hp.1.1
        exact hs (bay_mem_spots _)
  have hround : OpRound 130 σ.shape σ'.shape := by
    refine ⟨{0}, fun _ => σ'.shape, fun _ => win σ.r w, ?_, fun _ _ => hrun, fun _ _ _ _ => Iff.rfl,
      fun p hp => ?_⟩
    · intro i hi k hk hne
      rw [Finset.mem_singleton] at hi hk
      exact absurd (hi.trans hk.symm) hne
    · have hp' := hp 0 (Finset.mem_singleton_self 0)
      have hin : ∀ q ∈ blk σ.r ∪ blk w, q ∈ win σ.r w := fun q hq => ⟨q, hq, by simp, by simp⟩
      rw [hsh]
      constructor
      · rintro (rfl | h6)
        · exact absurd (hin _ (Or.inr hyB.1)) hp'
        · exact h6.1
      · refine fun h6 => Or.inr ⟨h6, ?_⟩
        rintro rfl
        exact hp' (hin _ (Or.inl (mid_mem_body _).1))
  have hpar : ParRun 130 σ.shape σ'.shape := opStep_parRun (Or.inl hround)
  have hfull : ∀ b, Full σ b → Full σ' b := fun b hb p hp => by
    rcases hb hp with h6 | h6
    · exact Or.inl h6
    · exact Or.inr (Or.inr h6)
  have hstep : ∀ p ∈ blk w, (p ∈ σ'.fil ↔ ∃ i < j + 1, p = y i) := by
    intro p hp
    change p = y j ∨ p ∈ σ.fil ↔ _
    rw [h5 p hp]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨j, by omega, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact Or.inr ⟨i, hi, rfl⟩
      · exact Or.inl rfl
  refine ⟨σ', ⟨?_, ⟨130, 0, hpar, ?_, by omega⟩, rfl, rfl, subset_rfl, subset_rfl⟩, hl, ?_⟩
  · refine
      { fin := ?_
        dis := ?_
        conn := (parRun_good hpar h.conn h.shape_finite).2
        alive := h.alive
        home := ?_
        root := h.root
        edge := h.edge
        reach := h.reach
        acyc := h.acyc
        rootFull := hfull _ h.rootFull
        part := ?_
        hole := ?_
        gap := ?_
        att := h.att
        dead := ?_ }
    · refine (h.fin.insert (y j)).subset ?_
      rintro p (h6 | rfl | h6)
      · exact Or.inr (Or.inl h6)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h6)
    · refine Set.disjoint_left.2 ?_
      rintro p h6 (rfl | h7)
      · exact hyal h6
      · exact Set.disjoint_left.1 h.dis h6 h7
    · rintro p (rfl | h6)
      · exact ⟨w, Or.inl hwT, hyB.1⟩
      · obtain ⟨b, h7, h8⟩ := h.home p h6
        exact ⟨b, h7.imp id (Or.imp Or.inr id), h8⟩
    · intro b hb
      by_cases hbw : b = w
      · subst hbw
        by_cases hj : j + 1 < m
        · exact Or.inr ⟨σ.r, m, y, j + 1, hl, hfull _ h.rootFull, h3, hj, hstep⟩
        · refine Or.inl fun p hp => ?_
          by_cases hpa : p ∈ σ.al
          · exact Or.inl hpa
          · obtain ⟨i, hi, rfl⟩ := (h3.cells p).1 ⟨hp, fun h6 => hpa h6.1⟩
            exact Or.inr ((hstep _ hp.1).2 ⟨i, by omega, rfl⟩)
      · rcases h.part b hb with h6 | ⟨a', m', y', j', g1, g2, g3, g4, g5⟩
        · exact Or.inl (hfull b h6)
        · refine Or.inr ⟨a', m', y', j', g1, hfull _ g2, g3, g4, fun p hp => ?_⟩
          rw [← g5 p hp]
          constructor
          · rintro (rfl | h6)
            · exact absurd (blk_unique hp hyB.1) hbw
            · exact h6
          · exact Or.inr
    · intro b hb
      by_cases hbr : b = σ.r
      · subst hbr
        exact ⟨hfull _ h.rootFull, fun h6 => absurd h.root h6⟩
      have hb' : b ∈ σ.hol ∨ b ∈ σ.stay := hb.imp (fun h6 => h6.resolve_left hbr) id
      obtain ⟨h6, h7⟩ := h.hole b hb'
      refine ⟨hfull _ h6, fun h8 => ?_⟩
      have hbw : b ≠ w := fun he => h8 (he ▸ hwT)
      have e : insert (y j) σ.fil ∩ blk b = σ.fil ∩ blk b := by
        ext p
        constructor
        · rintro ⟨rfl | h9, h10⟩
          · exact absurd (blk_unique h10 hyB.1) hbw
          · exact ⟨h9, h10⟩
        · exact fun h9 => ⟨Or.inr h9.1, h9.2⟩
      change (σ.al ∩ blk b).Nonempty ∧ ((insert (y j) σ.fil ∩ blk b).ncard ≤ 1 ∨
        b ∈ insert σ.r σ.hol ∧ b ∈ σ.stay ∧ (insert (y j) σ.fil ∩ blk b).ncard ≤ 2)
      rw [e]
      obtain ⟨h9, h10⟩ := h7 h8
      exact ⟨h9, h10.imp id fun h11 => ⟨Or.inr h11.1, h11.2⟩⟩
    · rintro b (rfl | hb) b' (rfl | hb') h6 h7 hne
      · exact absurd rfl hne
      · exact hc b' hb' h7
      · change 3 ≤ σ.H.dist b σ.r
        rw [SimpleGraph.dist_comm]; exact hc b hb h6
      · exact h.gap b hb b' hb' h6 h7 hne
    · rintro g (rfl | h6) hcg
      · obtain ⟨b, h7, h8⟩ := hcg
        obtain rfl := blk_unique h7 hyB.1
        exact absurd hyB h8
      · exact h.dead g h6 hcg
  · rw [Nat.add_zero]
    refine Set.ncard_le_ncard ?_ (h.shape_finite.subset Set.inter_subset_left)
    rintro p ⟨h6, h7⟩
    refine ⟨?_, h7⟩
    rw [hsh] at h6
    rcases h6 with rfl | h6
    · obtain ⟨b, h7, h8⟩ := h7
      obtain rfl := blk_unique h7 hyB.1
      exact absurd hyB h8
    · exact h6.1
  · have e : body w \ (σ.al ∪ σ.fil) = insert (y j) (body w \ (σ'.al ∪ σ'.fil)) := by
      ext p
      simp only [σ', Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff]
      constructor
      · intro h6
        by_cases hp : p = y j
        · exact Or.inl hp
        · exact Or.inr ⟨h6.1, by tauto⟩
      · rintro (rfl | h6)
        · exact ⟨hyB, by tauto⟩
        · exact ⟨h6.1, by tauto⟩
    unfold miss
    have hfi : (body w \ (σ'.al ∪ σ'.fil)).Finite :=
      ((blk_finite w).subset fun p hp => hp.1).subset Set.sdiff_subset
    rw [e, Set.ncard_insert_of_notMem (fun h6 => h6.2 (Or.inr (Or.inl rfl))) hfi]

/-- **A hole at rest goes on its way**: it moves from the second spot of a block to the middle, if no
other hole on its way is near. -/
theorem release {σ : St} (h : Ok σ) {b : Cell} (hbT : b ∈ σ.T) (hb : b ∈ σ.stay)
    (hc : ∀ a ∈ σ.hol, a ∈ σ.T → 3 ≤ σ.H.dist b a) :
    ∃ σ' : St, Next 152 σ σ' ∧ σ'.stay = σ.stay \ {b} ∧ σ'.hol = insert b σ.hol ∧ σ'.H = σ.H := by
  have hbf := (h.hole b (Or.inr hb)).1
  have hbh : b ∉ σ.hol := fun hr => by
    have := hc _ hr hbT
    simp at this
  have hm : mid b ∈ σ.shape := by
    refine ⟨hbf (mid_mem_body _), ?_⟩
    rintro (⟨a, ha, he⟩ | ⟨a, ha, he⟩)
    · exact hbh (mid_inj he ▸ ha)
    · exact mid_ne_bay _ _ he
  let σ' : St := ⟨σ.al, σ.fil, insert b σ.hol, σ.stay \ {b}, σ.T, σ.H, σ.r⟩
  have hsh : σ'.shape = insert (bay b) (σ.shape \ {mid b}) := by
    ext p
    constructor
    · rintro ⟨h6, h7⟩
      by_cases hp : p = bay b
      · exact Or.inl hp
      · refine Or.inr ⟨⟨h6, ?_⟩, fun h8 => h7 (Or.inl ⟨b, Or.inl rfl, h8⟩)⟩
        rintro (⟨a, ha, he⟩ | ⟨a, ha, he⟩)
        · exact h7 (Or.inl ⟨a, Or.inr ha, he⟩)
        · exact h7 (Or.inr ⟨a, ⟨ha, fun h9 => hp (by rw [he, h9])⟩, he⟩)
    · rintro (rfl | ⟨⟨h6, h7⟩, h8⟩)
      · refine ⟨hbf (bay_mem_body b), ?_⟩
        rintro (⟨a, -, he⟩ | ⟨a, ha, he⟩)
        · exact mid_ne_bay _ _ he.symm
        · exact ha.2 (bay_inj he).symm
      · refine ⟨h6, ?_⟩
        rintro (⟨a, rfl | ha, he⟩ | ⟨a, ha, he⟩)
        · exact h8 he
        · exact h7 (Or.inl ⟨a, ha, he⟩)
        · exact h7 (Or.inr ⟨a, ha.1, he⟩)
  have hth : Thick σ.shape b := by
    intro p hp
    by_contra hs
    refine hp.2 ⟨hbf hp.1, ?_⟩
    rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · obtain rfl := blk_unique (mid_mem_body a).1 hp.1.1
      exact hs (mid_mem_spots _)
    · obtain rfl := blk_unique (bay_mem_body a).1 hp.1.1
      exact hs (bay_mem_spots _)
  have hrun : LocalRun 152 (win b b) σ.shape σ'.shape := by
    rw [hsh]
    exact hopAt σ.shape b b (bay b) (mid b) (Or.inl rfl) hth hth (bay_mem_spots b)
      (fun h6 => h6.2 (Or.inr ⟨b, hb, rfl⟩)) (mid_mem_spots b) hm
  have hround : OpRound 152 σ.shape σ'.shape := by
    refine ⟨{0}, fun _ => σ'.shape, fun _ => win b b, ?_, fun _ _ => hrun, fun _ _ _ _ => Iff.rfl,
      fun p hp => ?_⟩
    · intro i hi k hk hne
      rw [Finset.mem_singleton] at hi hk
      exact absurd (hi.trans hk.symm) hne
    · have hp' := hp 0 (Finset.mem_singleton_self 0)
      have hin : ∀ q ∈ blk b, q ∈ win b b := fun q hq => ⟨q, Or.inl hq, by simp, by simp⟩
      rw [hsh]
      constructor
      · rintro (rfl | h6)
        · exact absurd (hin _ (bay_mem_body b).1) hp'
        · exact h6.1
      · refine fun h6 => Or.inr ⟨h6, ?_⟩
        rintro rfl
        exact hp' (hin _ (mid_mem_body _).1)
  have hpar : ParRun 152 σ.shape σ'.shape := opStep_parRun (Or.inl hround)
  refine ⟨σ', ⟨?_, ⟨152, 0, hpar, ?_, by omega⟩, rfl, rfl, Set.sdiff_subset, subset_rfl⟩, rfl, rfl, rfl⟩
  · exact
      { fin := h.fin
        dis := h.dis
        conn := (parRun_good hpar h.conn h.shape_finite).2
        alive := h.alive
        home := by
          intro p hp
          obtain ⟨a, h6, h7⟩ := h.home p hp
          refine ⟨a, ?_, h7⟩
          by_cases hab : a = b
          · exact Or.inl (hab ▸ hbT)
          · exact h6.imp id (Or.imp Or.inr fun h8 => ⟨h8, hab⟩)
        root := h.root
        edge := h.edge
        reach := h.reach
        acyc := h.acyc
        rootFull := h.rootFull
        part := h.part
        hole := by
          intro a ha
          by_cases hab : a = b
          · subst hab
            exact ⟨hbf, fun h6 => absurd hbT h6⟩
          · obtain ⟨h6, h7⟩ := h.hole a (ha.imp (fun h8 => h8.resolve_left hab) fun h8 => h8.1)
            refine ⟨h6, fun h8 => ⟨(h7 h8).1, (h7 h8).2.imp id fun h9 => ?_⟩⟩
            exact ⟨Or.inr h9.1, ⟨h9.2.1, hab⟩, h9.2.2⟩
        gap := by
          rintro a (rfl | ha) a' (rfl | ha') h6 h7 hne
          · exact absurd rfl hne
          · exact hc a' ha' h7
          · change 3 ≤ σ.H.dist a _
            rw [SimpleGraph.dist_comm]; exact hc a ha h6
          · exact h.gap a ha a' ha' h6 h7 hne
        att := h.att
        dead := h.dead }
  · rw [Nat.add_zero]
    refine Set.ncard_le_ncard ?_ (h.shape_finite.subset Set.inter_subset_left)
    rintro p ⟨h6, h7⟩
    refine ⟨?_, h7⟩
    rw [hsh] at h6
    rcases h6 with rfl | h6
    · obtain ⟨a, h7, h8⟩ := h7
      obtain rfl := blk_unique h7 (bay_mem_body b).1
      exact absurd (bay_mem_body _) h8
    · exact h6.1

/-! ## One step of the head -/

theorem Next.trans {K K' : ℕ} {σ σ' σ'' : St} (h : Next K σ σ') (h' : Next K' σ' σ'') :
    Next (K + K') σ σ'' :=
  ⟨h'.ok, h.go.trans h'.go, h'.al.trans h.al, h'.r.trans h.r, h'.stay.trans h.stay, h'.T.trans h.T⟩

theorem Next.mono {K K' : ℕ} {σ σ' : St} (h : Next K σ σ') (hK : K ≤ K') : Next K' σ σ' :=
  ⟨h.ok, h.go.mono hK, h.al, h.r, h.stay, h.T⟩

theorem Next.refl (K : ℕ) {σ : St} (h : Ok σ) : Next K σ σ :=
  ⟨h, Go.refl _ _, rfl, rfl, subset_rfl, subset_rfl⟩

theorem Next.tidy {K : ℕ} {σ σ' : St} (h : Next K σ σ') (ht : Tidy σ) : Tidy σ' :=
  fun b hb hT => ht b (h.stay hb) (h.T hT)

/-- Three macro rounds: the neighbourhood of the root is free of holes on their way. -/
theorem flow_three {K : ℕ} (hF : FlowAt K) {σ : St} (w : Cell) (h : Ok σ) (hm : Mass 4788 σ) :
    ∃ σ' : St, Next (K + K + K) σ σ' ∧ Clear 3 σ' ∧
      (Held σ w → Held σ' w ∧ σ'.fil ∩ blk w = σ.fil ∩ blk w) := by
  have held : ∀ {σ σ' : St}, σ'.al = σ.al →
      (Held σ w → Leaf σ' σ'.r w ∧ σ'.fil ∩ blk w = σ.fil ∩ blk w) →
      Held σ w → Held σ' w ∧ σ'.fil ∩ blk w = σ.fil ∩ blk w := by
    intro σ σ' ha hk hh
    obtain ⟨h1, h2⟩ := hk hh
    exact ⟨⟨h1, fun hf => hh.2 (hf.congr ha.symm h2.symm)⟩, h2⟩
  obtain ⟨σ₁, a1, a5, a6⟩ := hF σ w h hm
  have hm1 := hm.go h a1.go a1.al.le
  obtain ⟨σ₂, b1, b5, b6⟩ := hF σ₁ w a1.ok hm1
  have hm2 := hm1.go a1.ok b1.go b1.al.le
  obtain ⟨σ₃, c1, c5, c6⟩ := hF σ₂ w b1.ok hm2
  refine ⟨σ₃, (a1.trans b1).trans c1, c5 2 (b5 1 (a5 0 fun _ _ _ => Nat.zero_le _)), fun hh => ?_⟩
  obtain ⟨d1, d2⟩ := held a1.al a6 hh
  obtain ⟨e1, e2⟩ := held b1.al b6 d1
  obtain ⟨f1, f2⟩ := held c1.al c6 e1
  exact ⟨f1, f2.trans (e2.trans d2)⟩

/-- **Filling**: the block `w` next to the root becomes full, one launch every three macro rounds. -/
theorem fill_block {K : ℕ} (hF : FlowAt K) (w : Cell) : ∀ (n : ℕ) (σ : St),
    Ok σ → Mass 4788 σ → Leaf σ σ.r w → miss σ w ≤ n → ∃ σ' : St,
      Next (n * (K + K + K + 130)) σ σ' ∧ Leaf σ' σ'.r w ∧ Full σ' w := by
  intro n
  induction n with
  | zero =>
    intro σ h _ hl hn
    refine ⟨σ, Next.refl _ h, hl, ?_⟩
    have h1 : (body w \ (σ.al ∪ σ.fil)) = ∅ :=
      (Set.ncard_eq_zero (((blk_finite w).subset fun p hp => hp.1).subset Set.sdiff_subset)).1
        (Nat.le_zero.1 hn)
    exact Set.sdiff_eq_empty.1 h1
  | succ n ih =>
    intro σ h hm hl hn
    by_cases hf : Full σ w
    · exact ⟨σ, Next.refl _ h, hl, hf⟩
    · obtain ⟨σ₁, a1, a5, a6⟩ := flow_three hF w h hm
      obtain ⟨b1, b2⟩ := a6 ⟨hl, hf⟩
      obtain ⟨σ₂, c1, c5, c6⟩ := launch a1.ok b1 a5
      have hm1 := hm.go h a1.go a1.al.le
      have h1 := miss_congr a1.al b2
      obtain ⟨σ₃, d1, d5, d6⟩ := ih σ₂ c1.ok (hm1.go a1.ok c1.go c1.al.le) c5 (by omega)
      exact ⟨σ₃, ((a1.trans c1).trans d1).mono (le_of_eq (by ring)), d5, d6⟩

/-- **One step of the head costs `O(1)`** (and `O(1)` for every module that leaves a corner). -/
theorem enter (hJ : JoinStmt) (hF : Flow) (hV : Event) : ∃ K N : ℕ,
    ∀ (σ : St) (al' : Set Cell) (w : Cell), Ok σ → Tidy σ → Mass N σ → Step σ.al σ.r al' w →
      ∃ σ' : St, Ok σ' ∧ Tidy σ' ∧ Go K σ.shape σ'.shape ∧ σ'.al = al' ∧ σ'.r = w := by
  obtain ⟨K₁, hF⟩ := hF
  obtain ⟨K₂, N, hV⟩ := hV
  refine ⟨K₁ + K₁ + K₁ + (1600 * (K₁ + K₁ + K₁ + 130) + (K₁ + K₁ + K₁ + 152) + K₂), max N 4788,
    fun σ al' w h ht hm hs => ?_⟩
  obtain ⟨σ₁, a1, a5, -⟩ := flow_three hF w h (hm.mono (le_max_right _ _))
  have hm1 := hm.go h a1.go a1.al.le
  have ht1 := a1.tidy ht
  have hs1 : Step σ₁.al σ₁.r al' w := by rw [a1.al, a1.r]; exact hs
  have hms : ∀ σ₂ : St, σ₂.shape = σ₁.shape → σ₂.al ⊆ σ₁.al → Mass 4788 σ₂ := by
    intro σ₂ b2 b3
    have h1 := hm1.mono (le_max_right N 4788)
    have h2 := Set.ncard_le_ncard b3 (a1.ok.fin.subset Set.subset_union_left)
    unfold Mass at *
    rw [b2]
    omega
  have key : ∀ σ₂ : St, Ok σ₂ → σ₂.shape = σ₁.shape → σ₂.al = σ₁.al → σ₂.r = σ₁.r → Leaf σ₂ σ₂.r w →
      (∀ b ∈ σ₂.stay, b ∈ σ₂.T → b = w) → ∃ σ' : St, Ok σ' ∧ Tidy σ' ∧
        Go (1600 * (K₁ + K₁ + K₁ + 130) + (K₁ + K₁ + K₁ + 152)) σ₁.shape σ'.shape ∧ σ'.al = al' ∧
        σ'.r = w := by
    intro σ₂ b1 b2 b3 b4 b5 b6
    have hm2 := hms σ₂ b2 b3.le
    obtain ⟨σ₃, c1, c5, c6⟩ := fill_block hF w 1600 σ₂ b1 hm2 b5
      ((Set.ncard_le_ncard Set.sdiff_subset ((blk_finite w).subset fun p hp => hp.1)).trans
        (body_ncard_le w))
    obtain ⟨σ₄, d1, d2, d3, d4, d5, d6⟩ := c1.ok.reroot (c1.ok.edge _ _ c5.1).2.1 c6
      (by rw [c1.al, c1.r, b3, b4]; exact hs1)
    have hg : Go (1600 * (K₁ + K₁ + K₁ + 130)) σ₁.shape σ₄.shape := by rw [d2, ← b2]; exact c1.go
    have hst : ∀ b ∈ σ₄.stay, b ∈ σ₄.T → b = w := fun b hb hT =>
      b6 b (c1.stay (d5 ▸ hb)) (c1.T (d6 ▸ hT))
    have hm4 : Mass 4788 σ₄ := by
      have h1 := hm2.go b1 c1.go c1.al.le
      have h2 : σ₄.al ⊆ σ₃.al := by rw [d3, c1.al, b3]; exact hs1.sub
      have h3 := Set.ncard_le_ncard h2 (c1.ok.fin.subset Set.subset_union_left)
      unfold Mass at *
      rw [d2]
      omega
    obtain ⟨σ₅, e1, e5, -⟩ := flow_three hF w d1 hm4
    by_cases hw : w ∈ σ₅.stay
    · have hr5 : σ₅.r = w := e1.r.trans d4
      obtain ⟨σ₆, f1, f2, -, -⟩ := release e1.ok (hr5 ▸ e1.ok.root) hw
        (fun a ha haT => by have := e5 a ha haT; rwa [hr5] at this)
      refine ⟨σ₆, f1.ok, fun b hb hT => ?_, ((hg.trans e1.go).trans f1.go).mono (by omega),
        by rw [f1.al, e1.al, d3], by rw [f1.r, hr5]⟩
      rw [f2] at hb
      exact hb.2 (hst b (e1.stay hb.1) (e1.T (f1.T hT)))
    · refine ⟨σ₅, e1.ok, fun b hb hT => ?_, (hg.trans e1.go).mono (by omega), by rw [e1.al, d3],
        e1.r.trans d4⟩
      exact hw (hst b (e1.stay hb) (e1.T hT) ▸ hb)
  by_cases hw : w ∈ σ₁.T
  · by_cases hf : Full σ₁ w
    · obtain ⟨σ₂, b1, b2, b3, b4, b5, b6⟩ := a1.ok.reroot hw hf hs1
      refine ⟨σ₂, b1, fun b hb hT => ht1 b (b5 ▸ hb) (b6 ▸ hT), ?_, b3, b4⟩
      rw [b2]
      exact a1.go.mono (by omega)
    · rcases a1.ok.part w hw with h1 | ⟨a, m, y, j, h1, -⟩
      · exact absurd h1 hf
      · by_cases ha : a = σ₁.r
        · subst ha
          obtain ⟨σ₂, b1, b0, b2, b3, b4⟩ :=
            key σ₁ a1.ok rfl rfl rfl h1 fun b hb hT => absurd hT (ht1 b hb)
          exact ⟨σ₂, b1, b0, (a1.go.trans b2).mono (by omega), b3, b4⟩
        · obtain ⟨σ₂, b1, b0, b2, b3, b4⟩ :=
            hV σ₁ a w al' a1.ok ht1 (hm1.mono (le_max_left _ _)) hs1 h1 ha hf
          exact ⟨σ₂, b1, b0, (a1.go.trans b2).mono (by omega), b3, b4⟩
  · obtain ⟨σ₂, b1, b2, b3, b4, b5, b6, b7⟩ := hJ σ₁ w a1.ok a5 hs1.adj hw
    obtain ⟨σ₃, c1, c0, c2, c3, c4⟩ := key σ₂ b1 b2 b3 b4 b5 (by
      intro b hb hT
      rw [b6] at hb
      rw [b7] at hT
      exact hT.resolve_right (ht1 b hb))
    exact ⟨σ₃, c1, c0, (a1.go.trans c2).mono (by omega), c3, c4⟩

/-- **The tour**: the costs of the steps add up, since a module leaves a corner only once. -/
theorem tour_run {K N : ℕ} (hE : ∀ (σ : St) (al' : Set Cell) (w : Cell), Ok σ → Tidy σ → Mass N σ →
    Step σ.al σ.r al' w → ∃ σ' : St, Ok σ' ∧ Tidy σ' ∧ Go K σ.shape σ'.shape ∧ σ'.al = al' ∧ σ'.r = w)
    {k : ℕ} {al al'' : Set Cell} {r r'' : Cell} (ht : Tour k al r al'' r'') : ∀ σ : St, Ok σ →
    Tidy σ → Mass N σ → σ.al = al → σ.r = r → ∃ (σ' : St) (T d : ℕ), Ok σ' ∧ Tidy σ' ∧ Mass N σ' ∧
        σ'.al = al'' ∧
      ParRun T σ.shape σ'.shape ∧ cnum σ'.shape + d ≤ cnum σ.shape ∧ T ≤ K * k + K * d := by
  induction ht with
  | nil al r =>
    intro σ h ht hm ha _
    exact ⟨σ, 0, 0, h, ht, hm, ha, ParRun.nil _, by omega, by omega⟩
  | @cons k al al' al'' r w r'' hs _ ih =>
    intro σ h ht hm ha hr
    subst ha hr
    obtain ⟨σ₁, a1, a0, a2, a3, a4⟩ := hE σ al' w h ht hm hs
    have hm1 := hm.go h a2 (a3 ▸ hs.sub)
    obtain ⟨σ₂, T₂, d₂, b1, b0, b2, b3, b4, b5, b6⟩ := ih σ₁ a1 a0 hm1 a3 a4
    obtain ⟨T₁, d₁, c1, c2, c3⟩ := a2
    refine ⟨σ₂, T₁ + T₂, d₁ + d₂, b1, b0, b2, b3, c1.append b4, by omega, ?_⟩
    have e : K * (k + 1) + K * (d₁ + d₂) = (K + K * d₁) + (K * k + K * d₂) := by ring
    omega

/-- **The body grows**: after a bounded number of slow steps it has mass `N`, or no cell lives. -/
theorem grow_run (hG : Grow) (N : ℕ) : ∃ K : ℕ, ∀ (j : ℕ) (σ : St), Ok σ → Tidy σ →
    Mass 4788 σ → ∃ (σ' : St) (T : ℕ), Ok σ' ∧ Tidy σ' ∧ Mass 4788 σ' ∧ ParRun T σ.shape σ'.shape ∧
      (Mass N σ' ∨ σ'.al = ∅ ∨ Mass (4788 + j) σ') ∧ T ≤ j * (K * σ.shape.ncard + K) := by
  obtain ⟨K, hG⟩ := hG N
  refine ⟨K, fun j => ?_⟩
  induction j with
  | zero => exact fun σ h ht hm => ⟨σ, 0, h, ht, hm, ParRun.nil _, Or.inr (Or.inr hm), by omega⟩
  | succ j ih =>
    intro σ h ht hm
    obtain ⟨σ₁, T₁, a1, a0, a2, a3, a4, a5⟩ := ih σ h ht hm
    have e : (j + 1) * (K * σ.shape.ncard + K) = j * (K * σ.shape.ncard + K) + (K * σ.shape.ncard + K) := by
      ring
    by_cases h1 : Mass N σ₁
    · exact ⟨σ₁, T₁, a1, a0, a2, a3, Or.inl h1, by omega⟩
    by_cases h2 : σ₁.al = ∅
    · exact ⟨σ₁, T₁, a1, a0, a2, a3, Or.inr (Or.inl h2), by omega⟩
    have h3 : Mass (4788 + j) σ₁ := by tauto
    obtain ⟨σ₂, T₂, b1, b0, b2, b3, b4, b5⟩ := hG σ₁ a1 a0 a2 h1 h2
    have hc := parRun_ncard a3 h.conn h.shape_finite
    have hc2 := parRun_ncard b2 a1.conn a1.shape_finite
    have hlt : σ₂.al.ncard < σ₁.al.ncard :=
      Set.ncard_lt_ncard (b3.ssubset_of_ne b4) (a1.fin.subset Set.subset_union_left)
    rw [hc] at b5
    refine ⟨σ₂, T₁ + T₂, b1, b0, a2.next a1 b2 b3, a3.append b2, Or.inr (Or.inr ?_), by omega⟩
    unfold Mass at *
    omega

/-! ## The assembly -/

/-- **The plan**: from every start to a chain of blocks in `O(n)` parallel steps. -/
theorem plan_run (hS : StartStmt) (hG : Grow) (hT : TourStmt) (hJ : JoinStmt) (hF : Flow) (hV : Event)
    (hE : End) : ∃ K : ℕ, ∀ S : Set Cell, Started S → S.Finite →
      ∃ (T : ℕ) (G : Set Cell), ParRun T S G ∧ Chain G ∧ T ≤ K * S.ncard + K := by
  obtain ⟨K₁, N, hN⟩ := enter hJ hF hV
  obtain ⟨K₂, hG⟩ := grow_run hG N
  obtain ⟨K₃, hT⟩ := hT
  obtain ⟨K₄, hE⟩ := hE
  refine ⟨N * K₂ + (K₁ * K₃ + K₁) + K₄, fun S hst hf => ?_⟩
  obtain ⟨σ, h, ht0, rfl, hm⟩ := hS S hst hf
  obtain ⟨σ₁, T₁, a1, a0, a2, a3, a4, a5⟩ := hG N σ h ht0 hm
  have n1 := parRun_ncard a3 h.conn h.shape_finite
  have main : ∃ (σ₂ : St) (T₂ : ℕ), Ok σ₂ ∧ Tidy σ₂ ∧ Mass 4788 σ₂ ∧ σ₂.al = ∅ ∧ ParRun T₂ σ₁.shape σ₂.shape ∧
      T₂ ≤ (K₁ * K₃ + K₁) * σ.shape.ncard + (K₁ * K₃ + K₁) := by
    by_cases h0 : σ₁.al = ∅
    · exact ⟨σ₁, 0, a1, a0, a2, h0, ParRun.nil _, Nat.zero_le _⟩
    · have hbig : Mass N σ₁ := by
        rcases a4 with h1 | h1 | h1
        · exact h1
        · exact absurd h1 h0
        · exact h1.mono (by omega)
      obtain ⟨k, r', ht, hk⟩ := hT σ₁.al σ₁.r (a1.fin.subset Set.subset_union_left)
        (a1.alive.resolve_left h0) a1.att
      obtain ⟨σ₂, T₂, d, b1, b0, b2, b3, b4, b5, b6⟩ := tour_run hN ht σ₁ a1 a0 hbig rfl rfl
      refine ⟨σ₂, T₂, b1, b0, a2.next a1 b4 (by rw [b3]; exact Set.empty_subset _), b3, b4, ?_⟩
      have c1 : d ≤ σ.shape.ncard := by
        have : cnum σ₁.shape ≤ σ₁.shape.ncard := Set.ncard_le_ncard Set.inter_subset_left a1.shape_finite
        omega
      have c2 : σ₁.al.ncard ≤ σ.shape.ncard := by
        have := a2; unfold Mass at this; omega
      have c3 : K₁ * k ≤ K₁ * (K₃ * σ.shape.ncard + K₃) :=
        Nat.mul_le_mul_left _ (hk.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ c2) _))
      have c4 : K₁ * d ≤ K₁ * σ.shape.ncard := Nat.mul_le_mul_left _ c1
      have e : (K₁ * K₃ + K₁) * σ.shape.ncard + (K₁ * K₃ + K₁) =
        K₁ * (K₃ * σ.shape.ncard + K₃) + K₁ * σ.shape.ncard + K₁ := by ring
      omega
  obtain ⟨σ₂, T₂, b1, b0, b2, b3, b4, b5⟩ := main
  obtain ⟨T₃, G, c1, c2, c3⟩ := hE σ₂ b1 b0 b2 b3
  have n2 := parRun_ncard b4 a1.conn a1.shape_finite
  refine ⟨T₁ + T₂ + T₃, G, (a3.append b4).append c1, c2, ?_⟩
  rw [n2, n1] at c3
  have e : (N * K₂ + (K₁ * K₃ + K₁) + K₄) * σ.shape.ncard + (N * K₂ + (K₁ * K₃ + K₁) + K₄) =
      N * (K₂ * σ.shape.ncard + K₂) + ((K₁ * K₃ + K₁) * σ.shape.ncard + (K₁ * K₃ + K₁)) +
        (K₄ * σ.shape.ncard + K₄) := by ring
  omega

/-- **The assembly**: the nine obligations give `PlanStmt` of CompactDesignTwo.lean, exactly as named. -/
theorem planStmt_of_obligations (hS : StartStmt) (hR : RestStmt) (hC : CornerStmt) (hF : FlowStmt)
    (hJ : JoinStmt) (hV : EventStmt) (hG : GrowStmt) (hT : TourStmt) (hE : EndStmt) : PlanStmt := by
  have hF' := hF hR hC
  obtain ⟨K, hK⟩ := plan_run hS (hG hF') hT hJ hF' (hV hF') (hE hF')
  intro c hc _
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · exact absurd hc not_fillAt_zero
    · exact h
  refine ⟨K, fun S hst hf => ?_⟩
  obtain ⟨T, G, h1, h2, h3⟩ := hK S hst hf
  exact ⟨T, G, opRun_of_parRun hc1 h1, h2, h3⟩

/-- **The assembly to the statement of hub task #1765**, with the obligations F and H of
CompactDesignTwo.lean supplied by TwoFill.lean and TwoHop.lean. -/
theorem compactSkyline_of_plan (hB : BirthStmt) (hSm : SmallStmt) (hFi : FinishStmt) (hS : StartStmt)
    (hR : RestStmt) (hC : CornerStmt) (hF : FlowStmt) (hJ : JoinStmt) (hV : EventStmt) (hG : GrowStmt)
    (hT : TourStmt) (hE : EndStmt) : CompactSkyline :=
  compactSkyline_of_blocks hB hSm fillStmt hopStmt (planStmt_of_obligations hS hR hC hF hJ hV hG hT hE) hFi

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Plan
