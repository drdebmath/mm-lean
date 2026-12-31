module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.DesignSchedule

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: a second design for `compact_skyline`

Hub task #7018 (second proof design for hub task #1765, `compact_skyline`, Compact.lean). **Our own
schedule, not the printed one** of [Michail2019Transformation] Theorem 19 (p. 32), and not the first
design (CompactDesign.lean, #7004), whose obligations O3, O6 and O7 are false (`not_progress`,
`not_chargeLinear`, `not_lagLocal`). The idea of moving modules as holes inside a thick body is that of
Akitaya, Fekete, Kramer, Molaei, Rieck, Stock, Wallner, *Sliding Squares in Parallel*, arXiv 2412.05523v2.

**The rule.** The plane is cut into `40 x 40` blocks (`blk`). A block is *thick* (`Thick`) if all its
cells except the four corners are modules, up to holes at rest on *spots* (`spots`, 4 cells apart). A
*piece* is a component of the shape inside one block; `T` is a spanning tree of the pieces.
A module travels as a hole that goes from thick block to thick block (`HopStmt`). A block next to a thick
one is filled, one hole per module, whatever it holds and whatever is around it (`FillStmt`), and is
emptied by the same moves backwards (`OpStep`, second case). A *worm* of three blocks of extra modules
(`Started`) goes down `T` to a leaf; its tail block returns to its pending pieces. From the leaf the thick
body rises in postorder; new blocks are filled from the oldest thick leaves of the body. At a piece with an
unvisited child a new worm splits off. In the end the body climbs into empty blocks at the right, and a
chain of thick blocks is left (`Chain`).

**Why the delays add up to `O(n)`** (written argument for the prose rule; `PlanStmt` is now proved by `planStmt_of_obligations` in TwoPlan.lean):
1. a piece becomes thick at most twice (worm, rise), so at most `2 * 40^2` holes start per piece;
2. in a rising body holes only go down `T`, each piece has its own spot, and a tree has no joins on the
   way down: holes launched three rounds apart never wait, and the head never waits for them;
3. only a worm sends holes up. When it turns at a leaf, the rule waits for them, at most the length of
   the thick path of the worm, whose pieces are walked down once. The worm must take its modules from the
   nearest thick pieces above it (otherwise a comb with short teeth is quadratic);
4. if a half-emptied block is needed again, holes on the way to it go to the next leaf below them, or
   stay in a block that is still thick for another piece.
No charge depends on the contour, so the families against the first rule do not apply.

| Source | Lean name | Status |
|---|---|---|
| statement of hub task #1765, for [Michail2019Transformation] Thm 19 p. 32 | `compactSkyline_of_blocks` | PROVED (CONDITIONAL: `BirthStmt` (`birthStmt`, TwoMain.lean), `SmallStmt` (`smallStmt`, TwoSmall.lean), `FillStmt` (`fillStmt`, TwoFill.lean), `HopStmt` (`hopStmt`, TwoHop.lean), `PlanStmt` (`planStmt_of_obligations`, TwoPlan.lean), `FinishStmt` (`finishStmt`, TwoSmall.lean)) |
| statement of hub task #1765, unconditional (Compact.lean) | `compact_skyline` | follows, #1765 (Compact.lean has `sorry`) |
| B, three thick blocks of extra modules in `O(n)` steps (own) | `BirthStmt` | PROVED (`birthStmt`, TwoMain.lean) |
| P, the plan of the rule has `O(n)` rounds (own) | `PlanStmt` | PROVED (CONDITIONAL: `StartStmt`, `RestStmt`, `CornerStmt`, `FlowStmt`, `JoinStmt`, `EventStmt`, `GrowStmt`, `TourStmt`, `EndStmt`, each proved (`startStmt` TwoStart.lean, `restStmt` TwoRest.lean, `cornerStmt` TwoCorner.lean, `flowStmt` TwoFlow.lean, `joinStmt` TwoJoin.lean, `eventStmt` TwoEvent.lean, `growStmt` TwoGrow.lean, `tourStmt` TwoTour.lean, `endStmt` TwoEnd.lean); `planStmt_of_obligations`, TwoPlan.lean) |
| F, a block next to a thick block can be filled (own) | `FillStmt` | PROVED (`fillStmt`, TwoFill.lean) |
| H, a hole goes to a spot of the same or the next thick block (own) | `HopStmt` | PROVED (`hopStmt`, TwoHop.lean) |
| E, from the chain of blocks to a skyline (own) | `FinishStmt` | PROVED (`finishStmt`, TwoSmall.lean) |
| S, shapes of bounded size (own) | `SmallStmt` | PROVED (`smallStmt`, TwoSmall.lean) |
| local moves in disjoint windows keep the static modules connected (own) | `rest_conn` | PROVED |
| such moves, forwards or backwards, are one good step (own) | `parStep_good` | PROVED |
| local runs in disjoint windows run at the same time (own) | `opRound_steps`, `opStep_parRun` | PROVED |
| `T` rounds are a good run of `c T` steps (own) | `opRun_good` | PROVED |

## Proof tasks (flat, hardest first; all six PROVED in their files)

1. B `BirthStmt` (`birthStmt`, TwoMain.lean). It was the open core; the simulations start after it. Start
   with one thick `3 x 3` square and let a small worm grow it.
2. P `PlanStmt` (`planStmt_of_obligations`, TwoPlan.lean, from the nine obligations there). The
   amortisation above was the written argument for the prose rule: the tree of pieces, the postorder, the
   worm, the rising body; `FillStmt` and `HopStmt` entered as hypotheses. **Gap of the prose rule:** a
   block is emptied by fillings run backwards, and `FillAt` chooses the cell for one shape `S` only. If
   the surroundings or the resting holes change between two steps, it does not give the next backward
   step. The prose rule needs a filling order that depends only on the content of the block, or its own
   obligation for emptying. The tree of pieces, the worm and the timetable have no Lean definitions here:
   the proved plan uses the different own schedule of TwoPlan.lean (the `Two*` files).
3. E `FinishStmt` (`finishStmt`, TwoSmall.lean). A strip of height 40: fill the corners, then tidy up the
   two end blocks.
4. F `FillStmt` (`fillStmt`, TwoFill.lean). Fill column by column, away from the thick block; before a
   cell of the second row is used, fill the cell diagonally behind its neighbour. The corners are left out
   since both neighbours of a corner can be the only link of a module outside.
5. S `SmallStmt` (`smallStmt`, TwoSmall.lean). Existence of a run for every shape; there are finitely many
   shapes up to translation. `SlidingFlatten.flatten` is not enough, its intermediate shapes may be
   disconnected.
6. H `HopStmt` (`hopStmt`, TwoHop.lean). A walk of a hole in a full region, two cells away from the other
   spots.

## Tests (evidence, not proof; numbers in the notes of hub task #7018)

`FillStmt`: blocks of side 6, 8 and 12 in random surroundings, no failure; side 4 and 5 fail; side 40, the
side of this file, was not run. The rule: a
program on the level of blocks (side 6; pieces, spots and numbers of modules exact, single moves not
simulated, so connection was not checked over whole runs) finished on all families tried and on 500 random
periodic patterns, with `T / n` at most 22; the times start after `BirthStmt`. Not run: the adversary of hub
task #7010, combs with `R = 3m+1` and `6m-1`, nested and two-sided combs, the shapes of #7015 and #7016.
`BirthStmt`, `SmallStmt`, `HopStmt` and `FinishStmt` were not tested.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two

open MobilityMatters.Assemble.Matter.Centralised.Parallel
open MobilityMatters.Problems (unit4 rot90)

/-! ## Connection inside a set -/

/-- Two adjacent cells of `R`. -/
def Lk (R : Set Cell) (u v : Cell) : Prop := grid.Adj u v ∧ u ∈ R ∧ v ∈ R

/-- `v` is reached from `u` inside `R`. -/
abbrev Rch (R : Set Cell) : Cell → Cell → Prop := Relation.ReflTransGen (Lk R)

theorem rch_mono {R R' : Set Cell} (h : R ⊆ R') {u v : Cell} (hr : Rch R u v) : Rch R' u v := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hl ih => exact Relation.ReflTransGen.tail ih ⟨hl.1, h hl.2.1, h hl.2.2⟩

theorem rch_of_conn {S : Set Cell} (h : ConnectedShape S) {u v : Cell} (hu : u ∈ S) (hv : v ∈ S) :
    Rch S u v := by
  obtain ⟨p⟩ := (show (inducedGrid S).Connected from h).preconnected ⟨u, hu⟩ ⟨v, hv⟩
  have key : ∀ (y z : S), (inducedGrid S).Walk y z → Rch S y.1 z.1 := by
    intro y z p
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | @cons y y' z h p ih => exact Relation.ReflTransGen.head ⟨h, y.2, y'.2⟩ ih
  exact key _ _ p

theorem conn_of_rch {R : Set Cell} {u : Cell} (hu : u ∈ R) (h : ∀ v ∈ R, Rch R u v) :
    ConnectedShape R := by
  have key : ∀ v, Rch R u v → ∃ hv : v ∈ R, (inducedGrid R).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro v hv
    induction hv with
    | refl => exact ⟨hu, SimpleGraph.Reachable.refl _⟩
    | tail _ hl ih =>
      obtain ⟨h1, h2⟩ := ih
      have h3 : (inducedGrid R).Adj ⟨_, h1⟩ ⟨_, hl.2.2⟩ := hl.1
      exact ⟨hl.2.2, h2.trans h3.reachable⟩
  refine SimpleGraph.Connected.mk (preconnected := fun x y => ?_) (nonempty := ⟨⟨u, hu⟩⟩)
  obtain ⟨_, h1⟩ := key x.1 (h _ x.2)
  obtain ⟨_, h2⟩ := key y.1 (h _ y.2)
  exact h1.symm.trans h2

/-! ## Local moves -/

/-- The module at `a` moves to `b` (support direction `d`) inside the window `W`: a legal move over the
other modules, all cells it touches and all neighbours of `a` lie in `W`, and any two modules next to `a`
stay connected inside `W` without `a`. Only `S ∩ W` matters. -/
structure LocMv (S W : Set Cell) (a b d : Cell) : Prop where
  mem : a ∈ S
  legal : LegalMv (S \ {a}) a b d
  swept : mvSwept a b d ⊆ W
  supp : mvSupp a b d ⊆ W
  nbr : ∀ q, grid.Adj q a → q ∈ W
  detour : ∀ p q, p ∈ S → q ∈ S → grid.Adj p a → grid.Adj q a → Rch ((S ∩ W) \ {a}) p q

theorem LocMv.start_mem {S W : Set Cell} {a b d : Cell} (h : LocMv S W a b d) : a ∈ W :=
  h.swept (Or.inl rfl)

theorem LocMv.end_mem {S W : Set Cell} {a b d : Cell} (h : LocMv S W a b d) : b ∈ W :=
  h.swept (Or.inr (Or.inl rfl))

/-- A local move depends only on the modules in its window. -/
theorem LocMv.congr {S S' W : Set Cell} {a b d : Cell} (h : LocMv S W a b d)
    (he : ∀ p ∈ W, (p ∈ S' ↔ p ∈ S)) : LocMv S' W a b d := by
  have hSW : (S' ∩ W) \ {a} = (S ∩ W) \ {a} := by
    ext p
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨(he p h2).1 h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨(he p h2).2 h1, h2⟩, h3⟩
  refine ⟨(he a h.start_mem).2 h.mem, ⟨h.legal.1, h.legal.2.1, fun c hc => ?_, ?_⟩, h.swept, h.supp,
    h.nbr, fun p q hp hq h1 h2 => ?_⟩
  · exact ⟨(he c (h.supp hc)).2 (h.legal.2.2.1 hc).1, (h.legal.2.2.1 hc).2⟩
  · refine Set.disjoint_left.2 fun c hc hc' => ?_
    exact Set.disjoint_left.1 h.legal.2.2.2 hc ⟨(he c (h.swept hc)).1 hc'.1, hc'.2⟩
  · rw [hSW]
    exact h.detour p q ((he p (h.nbr p h1)).1 hp) ((he q (h.nbr q h2)).1 hq) h1 h2

/-- A finite family of local moves of `S` in pairwise disjoint windows. -/
structure Moves (S : Set Cell) (I : Finset ℕ) (a b d : ℕ → Cell) (W : ℕ → Set Cell) : Prop where
  loc : ∀ i ∈ I, LocMv S (W i) (a i) (b i) (d i)
  disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (W i) (W j)

/-- The cells `a i`, `i ∈ I`. -/
def pts (I : Finset ℕ) (a : ℕ → Cell) : Set Cell := {p | ∃ i ∈ I, p = a i}

/-- The modules that do not move. -/
def rest (S : Set Cell) (I : Finset ℕ) (a : ℕ → Cell) : Set Cell := {p | p ∈ S ∧ ∀ i ∈ I, p ≠ a i}

/-- `S'` arises from `S` by simultaneous local moves in disjoint windows. -/
def FwdStep (S S' : Set Cell) : Prop :=
  ∃ I a b d W, Moves S I a b d W ∧ S' = rest S I a ∪ pts I b

section Step

variable {S : Set Cell} {I : Finset ℕ} {a b d : ℕ → Cell} {W : ℕ → Set Cell}

theorem Moves.eq_of_mem (h : Moves S I a b d W) {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) {p : Cell}
    (h1 : p ∈ W i) (h2 : p ∈ W j) : i = j := by
  by_contra hne
  exact Set.disjoint_left.1 (h.disj i hi j hj hne) h1 h2

theorem Moves.sub_rest (h : Moves S I a b d W) {i : ℕ} (hi : i ∈ I) :
    (S ∩ W i) \ {a i} ⊆ rest S I a := by
  rintro p ⟨⟨h1, h2⟩, h3⟩
  refine ⟨h1, fun j hj hp => ?_⟩
  have h4 : p ∈ W j := by rw [hp]; exact (h.loc j hj).start_mem
  obtain rfl := h.eq_of_mem hi hj h2 h4
  exact h3 hp

/-- The move is legal over the modules that do not move. -/
theorem Moves.legal (h : Moves S I a b d W) {i : ℕ} (hi : i ∈ I) :
    LegalMv (rest S I a) (a i) (b i) (d i) := by
  have hl := h.loc i hi
  refine ⟨hl.legal.1, hl.legal.2.1, fun c hc => ?_, ?_⟩
  · exact h.sub_rest hi ⟨⟨(hl.legal.2.2.1 hc).1, hl.supp hc⟩, (hl.legal.2.2.1 hc).2⟩
  · refine Set.disjoint_left.2 fun c hc hc' => ?_
    exact Set.disjoint_left.1 hl.legal.2.2.2 hc ⟨hc'.1, hc'.2 i hi⟩

theorem Moves.split (h : Moves S I a b d W) : S = rest S I a ∪ pts I a := by
  ext p
  constructor
  · intro hp
    by_cases hq : ∃ i ∈ I, p = a i
    · exact Or.inr hq
    · exact Or.inl ⟨hp, fun i hi he => hq ⟨i, hi, he⟩⟩
  · rintro (hp | ⟨i, hi, rfl⟩)
    · exact hp.1
    · exact (h.loc i hi).mem

/-- **The modules that do not move stay connected.** -/
theorem rest_conn (h : Moves S I a b d W) (hS : ConnectedShape S) : ConnectedShape (rest S I a) := by
  have hsup : ∀ i ∈ I, a i + d i ∈ rest S I a := fun i hi => (h.legal hi).2.2.1 (Or.inl rfl)
  have hne : ∃ u, u ∈ rest S I a := by
    obtain ⟨⟨p, hp⟩⟩ := (show (inducedGrid S).Connected from hS).nonempty
    by_cases hq : ∃ i ∈ I, p = a i
    · obtain ⟨i, hi, -⟩ := hq
      exact ⟨_, hsup i hi⟩
    · exact ⟨p, hp, fun i hi he => hq ⟨i, hi, he⟩⟩
  obtain ⟨u, hu⟩ := hne
  have cas : ∀ v ∈ S, v ∉ rest S I a → ∃ i ∈ I, v = a i := by
    intro v hv hn
    by_contra hq
    exact hn ⟨hv, fun i hi he => hq ⟨i, hi, he⟩⟩
  have key : ∀ v, Rch S u v → (v ∈ rest S I a → Rch (rest S I a) u v) ∧
      ∀ i ∈ I, v = a i → ∀ q ∈ S, grid.Adj q (a i) → Rch (rest S I a) u q := by
    intro v hv
    induction hv with
    | refl =>
      exact ⟨fun _ => Relation.ReflTransGen.refl, fun i hi he => absurd he (hu.2 i hi)⟩
    | @tail v v' _ hl ih =>
      obtain ⟨hadj, hvS, hvS'⟩ := hl
      constructor
      · intro hv'
        by_cases hvr : v ∈ rest S I a
        · exact Relation.ReflTransGen.tail (ih.1 hvr) ⟨hadj, hvr, hv'⟩
        · obtain ⟨i, hi, he⟩ := cas v hvS hvr
          exact ih.2 i hi he v' hvS' (he ▸ hadj.symm)
      · intro i hi he q hq hqa
        by_cases hvr : v ∈ rest S I a
        · exact (ih.1 hvr).trans (rch_mono (h.sub_rest hi)
            ((h.loc i hi).detour v q hvS hq (he ▸ hadj) hqa))
        · exfalso
          obtain ⟨j, hj, hej⟩ := cas v hvS hvr
          have h1 : a j ∈ W i := (h.loc i hi).nbr _ (by rw [← he, ← hej]; exact hadj)
          have h2 := h.eq_of_mem hi hj h1 (h.loc j hj).start_mem
          subst h2
          rw [he, hej] at hadj
          exact hadj.ne rfl
  exact conn_of_rch hu fun v hv => (key v (rch_of_conn hS hu.1 hv.1)).1 hv

/-- The shape after the step is connected. -/
theorem after_conn (h : Moves S I a b d W) (hS : ConnectedShape S) :
    ConnectedShape (rest S I a ∪ pts I b) := by
  refine gs_connected_union (rest_conn h hS) ?_
  rintro c ⟨i, hi, rfl⟩
  obtain ⟨hd, ⟨w, hw, hb⟩, hs, -⟩ := h.legal hi
  rcases hb with hb | hb
  · refine ⟨b i + d i, hs (Or.inr ⟨?_, rfl⟩), ?_⟩
    · exact ⟨w, rv_w_unit hd hw, hb⟩
    · exact (show grid.Adj (b i) (b i + d i) from ⟨d i, hd, rfl⟩).symm
  · exact ⟨a i + d i, hs (Or.inl rfl), ⟨w, rv_w_unit hd hw, hb⟩⟩

end Step

/-- A legal move can be undone over the same modules, sweeping no more cells. -/
theorem legalMv_symm {R : Set Cell} {a b d : Cell} (h : LegalMv R a b d) :
    ∃ d', LegalMv R b a d' ∧ mvSwept b a d' ⊆ mvSwept a b d := by
  obtain ⟨hd, ⟨w, hw, hb⟩, hs, hf⟩ := h
  have hwu := rv_w_unit hd hw
  rcases hb with hb | hb
  · have hadj : grid.Adj a b := ⟨w, hwu, hb⟩
    have hsw : mvSwept b a d ⊆ mvSwept a b d := by
      rintro c (hc | hc | hc)
      · exact Or.inr (Or.inl hc)
      · exact Or.inl hc
      · exact absurd hadj.symm hc.1
    refine ⟨d, ⟨hd, ⟨-w, ?_, Or.inl (by rw [hb]; abel)⟩, ?_, hf.mono_left hsw⟩, hsw⟩
    · rcases hw with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg _)
    · rintro c (hc | hc)
      · exact hs (Or.inr ⟨hadj, hc⟩)
      · exact hs (Or.inl hc.2)
  · have hnadj : ¬ grid.Adj a b := by rw [hb]; exact not_adj_rot hd hw
    have hsw : mvSwept b a (-w) ⊆ mvSwept a b d := by
      rintro c (hc | hc | hc)
      · exact Or.inr (Or.inl hc)
      · exact Or.inl hc
      · exact Or.inr (Or.inr ⟨hnadj, by rw [hc.2, hb]; abel⟩)
    have hwn : -w ∈ unit4 := by
      have h1 := rv_unit_cases hwu
      simp only [unit4, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff, Prod.fst_neg,
        Prod.snd_neg]
      omega
    refine ⟨-w, ⟨hwn, ⟨-d, gs_rot_rev hw, Or.inr (by rw [hb]; abel)⟩, ?_, hf.mono_left hsw⟩, hsw⟩
    rintro c (hc | hc)
    · exact hs (Or.inl (by rw [hc, hb]; abel))
    · exact absurd hc.1.symm hnadj

/-- **One good step**: legal moves over the connected set `R` with disjoint swept areas. -/
theorem goodRun_one {R : Set Cell} {I : Finset ℕ} {a b d : ℕ → Cell} {W : ℕ → Set Cell}
    (hR : ConnectedShape R) (hfin : (R ∪ pts I a).Finite)
    (hl : ∀ i ∈ I, LegalMv R (a i) (b i) (d i)) (hw : ∀ i ∈ I, mvSwept (a i) (b i) (d i) ⊆ W i)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (W i) (W j)) :
    ∃ x, GoodRun (R ∪ pts I a).ncard x 1 (R ∪ pts I a) (R ∪ pts I b) := by
  classical
  obtain ⟨y, hy, hinj⟩ := exists_labelling hfin
  generalize (R ∪ pts I a).ncard = n at hy hinj ⊢
  have haW : ∀ i ∈ I, a i ∈ W i := fun i hi => hw i hi (Or.inl rfl)
  have hbW : ∀ i ∈ I, b i ∈ W i := fun i hi => hw i hi (Or.inr (Or.inl rfl))
  have huniq : ∀ i ∈ I, ∀ j ∈ I, ∀ p, p ∈ W i → p ∈ W j → i = j := by
    intro i hi j hj p h1 h2
    by_contra hne
    exact Set.disjoint_left.1 (hd i hi j hj hne) h1 h2
  have haR : ∀ i ∈ I, a i ∉ R := fun i hi =>
    Set.disjoint_left.1 (hl i hi).2.2.2 (Or.inl rfl)
  have hbR : ∀ i ∈ I, b i ∉ R := fun i hi =>
    Set.disjoint_left.1 (hl i hi).2.2.2 (Or.inr (Or.inl rfl))
  obtain ⟨f, hfa, hfr⟩ : ∃ f : Cell → Cell, (∀ i ∈ I, f (a i) = b i) ∧ ∀ c ∈ R, f c = c := by
    refine ⟨fun c => if h : ∃ i ∈ I, c = a i then b h.choose else c, fun i hi => ?_, fun c hc => ?_⟩
    · have h : ∃ j ∈ I, a i = a j := ⟨i, hi, rfl⟩
      have h1 := h.choose_spec
      have h3 : a i ∈ W h.choose := by
        have h4 := haW _ h1.1
        rwa [← h1.2] at h4
      have h2 : i = h.choose := huniq i hi _ h1.1 (a i) (haW i hi) h3
      exact (dite_eq_left h).trans (congrArg b h2.symm)
    · have h : ¬ ∃ i ∈ I, c = a i := by
        rintro ⟨i, hi, rfl⟩
        exact haR i hi hc
      exact dite_eq_right h
  obtain ⟨x, hx0, hx1⟩ : ∃ x : ℕ → ℕ → Cell, (∀ k, x k 0 = y k) ∧ ∀ k, x k 1 = f (y k) :=
    ⟨fun k t => if t = 0 then y k else f (y k), fun k => by simp, fun k => by simp⟩
  have hmem : ∀ k < n, y k ∈ R ∨ ∃ i ∈ I, y k = a i := by
    intro k hk
    have : y k ∈ R ∪ pts I a := by rw [← hy]; exact ⟨k, hk, rfl⟩
    exact this
  have hex : ∀ c ∈ R ∪ pts I a, ∃ k < n, y k = c := by
    intro c hc
    rw [← hy] at hc
    obtain ⟨k, hk, he⟩ := hc
    exact ⟨k, hk, he⟩
  have hmov : ∀ k < n, x k (0 + 1) ≠ x k 0 → ∃ i ∈ I, x k 0 = a i ∧ x k (0 + 1) = b i := by
    intro k hk hne
    have hne' : f (y k) ≠ y k := by rwa [Nat.zero_add, hx0, hx1] at hne
    rcases hmem k hk with h | ⟨i, hi, he⟩
    · exact absurd (hfr _ h) hne'
    · exact ⟨i, hi, by rw [hx0, he], by rw [Nat.zero_add, hx1, he]; exact hfa i hi⟩
  have hst : staticAt n x 0 = R := by
    ext c
    constructor
    · rintro ⟨k, ⟨hk, hs⟩, rfl⟩
      change x k 0 ∈ R
      rw [Nat.zero_add, hx0, hx1] at hs
      rw [hx0]
      rcases hmem k hk with h | ⟨i, hi, he⟩
      · exact h
      · rw [he, hfa i hi] at hs
        exact absurd hs (hl i hi).ne
    · intro hc
      obtain ⟨k, hk, he⟩ := hex c (Or.inl hc)
      refine ⟨k, ⟨hk, ?_⟩, ?_⟩
      · rw [Nat.zero_add, hx0, hx1, he]; exact hfr c hc
      · change x k 0 = c
        rw [hx0]; exact he
  have hinj0 : ∀ i < n, ∀ j < n, x i 0 = x j 0 → i = j := by
    intro i hi j hj he
    rw [hx0, hx0] at he
    exact hinj hi hj he
  have hinj1 : ∀ i < n, ∀ j < n, x i 1 = x j 1 → i = j := by
    intro i hi j hj he
    rw [hx1, hx1] at he
    apply hinj hi hj
    rcases hmem i hi with h | ⟨i', hi', h⟩ <;> rcases hmem j hj with g | ⟨j', hj', g⟩
    · rwa [hfr _ h, hfr _ g] at he
    · rw [hfr _ h, g, hfa j' hj'] at he
      exact absurd (he ▸ h) (hbR j' hj')
    · rw [hfr _ g, h, hfa i' hi'] at he
      exact absurd (he ▸ g) (hbR i' hi')
    · rw [h, g, hfa i' hi', hfa j' hj'] at he
      have h2 := huniq i' hi' j' hj' (b i') (hbW i' hi') (by rw [he]; exact hbW j' hj')
      rw [h, g, h2]
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · rw [← hy]
    exact Set.image_congr fun k _ => hx0 k
  · ext c
    constructor
    · rintro ⟨k, hk, rfl⟩
      change x k 1 ∈ _
      rw [hx1]
      rcases hmem k hk with h | ⟨i, hi, he⟩
      · rw [hfr _ h]; exact Or.inl h
      · rw [he, hfa i hi]; exact Or.inr ⟨i, hi, rfl⟩
    · rintro (hc | ⟨i, hi, rfl⟩)
      · obtain ⟨k, hk, he⟩ := hex c (Or.inl hc)
        exact ⟨k, hk, by change x k 1 = c; rw [hx1, he, hfr c hc]⟩
      · obtain ⟨k, hk, he⟩ := hex (a i) (Or.inr ⟨i, hi, rfl⟩)
        exact ⟨k, hk, by change x k 1 = b i; rw [hx1, he, hfa i hi]⟩
  · intro t ht
    obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    · exact hinj0
    · exact hinj1
  · intro t ht
    obtain rfl : t = 0 := by omega
    refine ⟨hinj0, ?_, ?_, ?_⟩
    · intro k hk hne
      obtain ⟨i, hi, h1, h2⟩ := hmov k hk hne
      rw [hst, h1, h2]
      exact (hl i hi).move (hl i hi).2.2.1
        fun q hq => Set.disjoint_left.1 (hl i hi).2.2.2 hq
    · intro k hk k' hk' hne h1 h2
      obtain ⟨i, hi, e1, e2⟩ := hmov k hk h1
      obtain ⟨j, hj, e3, e4⟩ := hmov k' hk' h2
      have hij : i ≠ j := by
        rintro rfl
        exact hne (hinj0 k hk k' hk' (e1.trans e3.symm))
      rw [hst, e1, e2, e3, e4]
      exact (hd i hi j hj hij).mono
        (((hl i hi).sweep_subset (hl i hi).2.2.1).trans (hw i hi))
        (((hl j hj).sweep_subset (hl j hj).2.2.1).trans (hw j hj))
    · rw [hst]; exact hR

/-! ## Parallel runs -/

/-- One parallel step: local moves in disjoint windows, forwards, or backwards from a connected shape. -/
def ParStep (S S' : Set Cell) : Prop := FwdStep S S' ∨ (ConnectedShape S' ∧ FwdStep S' S)

theorem FwdStep.conn {S S' : Set Cell} (h : FwdStep S S') (hS : ConnectedShape S) :
    ConnectedShape S' := by
  obtain ⟨I, a, b, d, W, hm, rfl⟩ := h
  exact after_conn hm hS

/-- **A parallel step is a good step**, and it keeps the shape connected. -/
theorem parStep_good {S S' : Set Cell} (h : ParStep S S') (hS : ConnectedShape S) (hf : S.Finite) :
    (∃ x, GoodRun S.ncard x 1 S S') ∧ ConnectedShape S' := by
  rcases h with h | ⟨hc, h⟩
  · refine ⟨?_, h.conn hS⟩
    obtain ⟨I, a, b, d, W, hm, rfl⟩ := h
    have hs := hm.split
    have h1 := goodRun_one (rest_conn hm hS) (hs ▸ hf) (fun i hi => hm.legal hi)
      (fun i hi => (hm.loc i hi).swept) hm.disj
    rwa [← hs] at h1
  · refine ⟨?_, hc⟩
    obtain ⟨I, a, b, d, W, hm, rfl⟩ := h
    have hs := hm.split
    have hex : ∀ i, ∃ d', i ∈ I → LegalMv (rest S' I a) (b i) (a i) d' ∧
        mvSwept (b i) (a i) d' ⊆ mvSwept (a i) (b i) (d i) := by
      intro i
      by_cases hi : i ∈ I
      · obtain ⟨d', hd'⟩ := legalMv_symm (hm.legal hi)
        exact ⟨d', fun _ => hd'⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose d' hd' using hex
    have h1 := goodRun_one (rest_conn hm hc) hf (fun i hi => (hd' i hi).1)
      (fun i hi => (hd' i hi).2.trans (hm.loc i hi).swept) hm.disj
    rwa [← hs] at h1

/-- `T` parallel steps. -/
inductive ParRun : ℕ → Set Cell → Set Cell → Prop
  | nil (S : Set Cell) : ParRun 0 S S
  | cons {T : ℕ} {S S' G : Set Cell} : ParStep S S' → ParRun T S' G → ParRun (T + 1) S G

/-- The number of modules at the end of a good run. -/
theorem goodRun_ncard {n T : ℕ} {x : ℕ → ℕ → Cell} {F G : Set Cell} (h : GoodRun n x T F G) :
    G.ncard = n ∧ G.Finite := by
  obtain ⟨-, rfl, hd, -⟩ := h
  have h1 : Set.InjOn (fun k => x k T) (Set.Iio n) := fun i hi j hj he => hd T le_rfl i hi j hj he
  refine ⟨?_, (Set.finite_Iio n).image _⟩
  change ((fun k => x k T) '' Set.Iio n).ncard = n
  rw [h1.ncard_image, Set.ncard_eq_toFinset_card']
  simp

/-- **Parallel runs are good runs.** -/
theorem parRun_good {T : ℕ} {S G : Set Cell} (h : ParRun T S G) :
    ConnectedShape S → S.Finite → (∃ x, GoodRun S.ncard x T S G) ∧ ConnectedShape G := by
  induction h with
  | nil S =>
    intro hS hf
    obtain ⟨y, hy, hinj⟩ := exists_labelling hf
    exact ⟨⟨fun k _ => y k, hy, hy, fun _ _ i hi j hj he => hinj hi hj he,
      fun t ht => absurd ht (Nat.not_lt_zero t)⟩, hS⟩
  | @cons T S S' G h1 _ ih =>
    intro hS hf
    obtain ⟨⟨x, hx⟩, hc⟩ := parStep_good h1 hS hf
    obtain ⟨h2, h3⟩ := goodRun_ncard hx
    obtain ⟨⟨x', hx'⟩, hG⟩ := ih hc h3
    rw [h2] at hx'
    obtain ⟨z, hz⟩ := goodRun_append hx hx'
    rw [Nat.add_comm 1 T] at hz
    exact ⟨⟨z, hz⟩, hG⟩

theorem ParRun.append {T T' : ℕ} {S G H : Set Cell} (h : ParRun T S G) :
    ParRun T' G H → ParRun (T + T') S H := by
  induction h with
  | nil S => intro h'; rwa [Nat.zero_add]
  | @cons T S S' G h1 _ ih =>
    intro h'
    rw [Nat.add_right_comm]
    exact ParRun.cons h1 (ih h')

theorem parRun_of_seq (τ : ℕ → Set Cell) : ∀ c, (∀ t < c, ParStep (τ t) (τ (t + 1))) →
    ParRun c (τ 0) (τ c) := by
  intro c
  induction c with
  | zero => exact fun _ => ParRun.nil _
  | succ c ih =>
    intro h
    exact (ih fun t ht => h t (by omega)).append (ParRun.cons (h c (by omega)) (ParRun.nil _))

/-! ## Rounds: local runs at the same time -/

/-- At most `c` local moves, one after the other, inside the window `W`. -/
def LocalRun (c : ℕ) (W S S' : Set Cell) : Prop :=
  ∃ σ : ℕ → Set Cell, σ 0 = S ∧ σ c = S' ∧ ∀ t < c, σ (t + 1) = σ t ∨
    ∃ a b d, LocMv (σ t) W a b d ∧ σ (t + 1) = insert b (σ t \ {a})

/-- A round: local runs `S → X i` in pairwise disjoint windows `W i`, all at the same time. -/
def OpRound (c : ℕ) (S S' : Set Cell) : Prop :=
  ∃ (I : Finset ℕ) (X W : ℕ → Set Cell), (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (W i) (W j)) ∧
    (∀ i ∈ I, LocalRun c (W i) S (X i)) ∧ (∀ i ∈ I, ∀ p ∈ W i, (p ∈ S' ↔ p ∈ X i)) ∧
    ∀ p, (∀ i ∈ I, p ∉ W i) → (p ∈ S' ↔ p ∈ S)

/-- **Local runs in disjoint windows run at the same time**: a round is `c` parallel steps. -/
theorem opRound_steps {c : ℕ} {S S' : Set Cell} (h : OpRound c S S') :
    ∃ τ : ℕ → Set Cell, τ 0 = S ∧ τ c = S' ∧ ∀ t < c, FwdStep (τ t) (τ (t + 1)) := by
  classical
  obtain ⟨I, X, W, hd, hrun, hin, hout⟩ := h
  have hex : ∀ i, ∃ σ : ℕ → Set Cell, i ∈ I → σ 0 = S ∧ σ c = X i ∧ ∀ t < c, σ (t + 1) = σ t ∨
      ∃ a b d, LocMv (σ t) (W i) a b d ∧ σ (t + 1) = insert b (σ t \ {a}) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨σ, hσ⟩ := hrun i hi
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨fun _ => ∅, fun h => absurd h hi⟩
  choose σ hσ using hex
  have huniq : ∀ i ∈ I, ∀ j ∈ I, ∀ p, p ∈ W i → p ∈ W j → i = j := by
    intro i hi j hj p h1 h2
    by_contra hne
    exact Set.disjoint_left.1 (hd i hi j hj hne) h1 h2
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → Set Cell, ∀ t p, p ∈ τ t ↔
      (∃ i ∈ I, p ∈ W i ∧ p ∈ σ i t) ∨ ((∀ i ∈ I, p ∉ W i) ∧ p ∈ S) :=
    ⟨fun t => {p | (∃ i ∈ I, p ∈ W i ∧ p ∈ σ i t) ∨ ((∀ i ∈ I, p ∉ W i) ∧ p ∈ S)},
      fun _ _ => Iff.rfl⟩
  have hτin : ∀ t, ∀ i ∈ I, ∀ p ∈ W i, (p ∈ τ t ↔ p ∈ σ i t) := by
    intro t i hi p hp
    rw [hτ]
    constructor
    · rintro (⟨j, hj, h1, h2⟩ | ⟨h1, -⟩)
      · obtain rfl := huniq i hi j hj p hp h1
        exact h2
      · exact absurd hp (h1 i hi)
    · exact fun h1 => Or.inl ⟨i, hi, hp, h1⟩
  have hτout : ∀ t p, (∀ i ∈ I, p ∉ W i) → (p ∈ τ t ↔ p ∈ S) := by
    intro t p hp
    rw [hτ]
    constructor
    · rintro (⟨j, hj, h1, -⟩ | ⟨-, h1⟩)
      · exact absurd h1 (hp j hj)
      · exact h1
    · exact fun h1 => Or.inr ⟨hp, h1⟩
  refine ⟨τ, ?_, ?_, fun t ht => ?_⟩
  · ext p
    by_cases hp : ∃ i ∈ I, p ∈ W i
    · obtain ⟨i, hi, hpi⟩ := hp
      rw [hτin 0 i hi p hpi, (hσ i hi).1]
    · exact hτout 0 p fun i hi h => hp ⟨i, hi, h⟩
  · ext p
    by_cases hp : ∃ i ∈ I, p ∈ W i
    · obtain ⟨i, hi, hpi⟩ := hp
      rw [hτin c i hi p hpi, (hσ i hi).2.1, hin i hi p hpi]
    · have hp' : ∀ i ∈ I, p ∉ W i := fun i hi h => hp ⟨i, hi, h⟩
      rw [hτout c p hp', hout p hp']
  · have hmv : ∀ i, ∃ a b d, i ∈ I → σ i (t + 1) ≠ σ i t →
        LocMv (σ i t) (W i) a b d ∧ σ i (t + 1) = insert b (σ i t \ {a}) := by
      intro i
      by_cases hi : i ∈ I
      · rcases (hσ i hi).2.2 t ht with h1 | ⟨a, b, d, h1⟩
        · exact ⟨0, 0, 0, fun _ h2 => absurd h1 h2⟩
        · exact ⟨a, b, d, fun _ _ => h1⟩
      · exact ⟨0, 0, 0, fun h => absurd h hi⟩
    choose a b d hmv using hmv
    set J := I.filter fun i => σ i (t + 1) ≠ σ i t with hJ
    have hJI : ∀ i ∈ J, i ∈ I ∧ σ i (t + 1) ≠ σ i t := fun i hi => Finset.mem_filter.1 hi
    have hloc : ∀ i ∈ J, LocMv (σ i t) (W i) (a i) (b i) (d i) := fun i hi =>
      (hmv i (hJI i hi).1 (hJI i hi).2).1
    refine ⟨J, a, b, d, W, ⟨fun i hi => (hloc i hi).congr (hτin t i (hJI i hi).1),
      fun i hi j hj => hd i (hJI i hi).1 j (hJI j hj).1⟩, ?_⟩
    ext p
    by_cases hp : ∃ i ∈ I, p ∈ W i
    · obtain ⟨i, hi, hpi⟩ := hp
      rw [hτin (t + 1) i hi p hpi]
      have hone : ∀ j ∈ J, p ∈ W j → j = i := fun j hj h1 => huniq j (hJI j hj).1 i hi p h1 hpi
      by_cases hiJ : i ∈ J
      · rw [(hmv i hi (hJI i hiJ).2).2]
        constructor
        · rintro (h1 | ⟨h1, h2⟩)
          · exact Or.inr ⟨i, hiJ, h1⟩
          · refine Or.inl ⟨(hτin t i hi p hpi).2 h1, fun j hj he => h2 ?_⟩
            have hji := hone j hj (by rw [he]; exact (hloc j hj).start_mem)
            rw [hji] at he
            exact he
        · rintro (⟨h1, h2⟩ | ⟨j, hj, he⟩)
          · exact Or.inr ⟨(hτin t i hi p hpi).1 h1, h2 i hiJ⟩
          · have hji := hone j hj (by rw [he]; exact (hloc j hj).end_mem)
            rw [hji] at he
            exact Or.inl he
      · have hs : σ i (t + 1) = σ i t := by
          by_contra h1
          exact hiJ (Finset.mem_filter.2 ⟨hi, h1⟩)
        rw [hs]
        constructor
        · intro h1
          refine Or.inl ⟨(hτin t i hi p hpi).2 h1, fun j hj he => hiJ ?_⟩
          have hji := hone j hj (by rw [he]; exact (hloc j hj).start_mem)
          exact hji ▸ hj
        · rintro (⟨h1, -⟩ | ⟨j, hj, he⟩)
          · exact (hτin t i hi p hpi).1 h1
          · have hji := hone j hj (by rw [he]; exact (hloc j hj).end_mem)
            exact absurd (hji ▸ hj) hiJ
    · have hp' : ∀ i ∈ I, p ∉ W i := fun i hi h => hp ⟨i, hi, h⟩
      rw [hτout (t + 1) p hp']
      constructor
      · intro h1
        refine Or.inl ⟨(hτout t p hp').2 h1, fun j hj he => hp' j (hJI j hj).1 ?_⟩
        rw [he]; exact (hloc j hj).start_mem
      · rintro (⟨h1, -⟩ | ⟨j, hj, he⟩)
        · exact (hτout t p hp').1 h1
        · refine absurd ?_ (hp' j (hJI j hj).1)
          rw [he]; exact (hloc j hj).end_mem

/-- A step of the plan: a round, or a round backwards from a connected shape (blocks are emptied by the
moves that fill them, backwards). -/
def OpStep (c : ℕ) (S S' : Set Cell) : Prop :=
  OpRound c S S' ∨ (ConnectedShape S' ∧ OpRound c S' S)

theorem opStep_parRun {c : ℕ} {S S' : Set Cell} (h : OpStep c S S') : ParRun c S S' := by
  rcases h with h | ⟨hc, h⟩
  · obtain ⟨τ, h0, h1, h2⟩ := opRound_steps h
    have h3 := parRun_of_seq τ c fun t ht => Or.inl (h2 t ht)
    rwa [h0, h1] at h3
  · obtain ⟨τ, h0, h1, h2⟩ := opRound_steps h
    have hconn : ∀ t ≤ c, ConnectedShape (τ t) := by
      intro t
      induction t with
      | zero => intro _; rw [h0]; exact hc
      | succ t ih => exact fun ht => (h2 t (by omega)).conn (ih (by omega))
    have h4 : ∀ t < c, ParStep (τ (c - t)) (τ (c - (t + 1))) := by
      intro t ht
      have h5 := h2 (c - (t + 1)) (by omega)
      rw [show c - (t + 1) + 1 = c - t by omega] at h5
      exact Or.inr ⟨hconn _ (by omega), h5⟩
    have h3 := parRun_of_seq (fun t => τ (c - t)) c h4
    simp only [Nat.sub_zero, Nat.sub_self] at h3
    rwa [h0, h1] at h3

/-- `T` steps of the plan. -/
inductive OpRun (c : ℕ) : ℕ → Set Cell → Set Cell → Prop
  | nil (S : Set Cell) : OpRun c 0 S S
  | cons {T : ℕ} {S S' G : Set Cell} : OpStep c S S' → OpRun c T S' G → OpRun c (T + 1) S G

/-- **A plan of `T` rounds is a good run of `c T` steps.** -/
theorem opRun_good {c T : ℕ} {S G : Set Cell} (h : OpRun c T S G) (hS : ConnectedShape S)
    (hf : S.Finite) : (∃ x, GoodRun S.ncard x (c * T) S G) ∧ ConnectedShape G := by
  refine parRun_good ?_ hS hf
  clear hS hf
  induction h with
  | nil S => exact ParRun.nil S
  | @cons T S S' G h1 _ ih =>
    have h2 := (opStep_parRun h1).append ih
    rwa [show c * (T + 1) = c + c * T by ring]

/-! ## Blocks -/

/-- The block `b`: the `40 x 40` cells `40 b ≤ p < 40 b + 40`. -/
def blk (b : Cell) : Set Cell :=
  {p | 40 * b.1 ≤ p.1 ∧ p.1 < 40 * b.1 + 40 ∧ 40 * b.2 ≤ p.2 ∧ p.2 < 40 * b.2 + 40}

/-- The block without its four corners. -/
def body (b : Cell) : Set Cell :=
  {p | p ∈ blk b ∧ ¬ ((p.1 = 40 * b.1 ∨ p.1 = 40 * b.1 + 39) ∧ (p.2 = 40 * b.2 ∨ p.2 = 40 * b.2 + 39))}

/-- The spots of a block: the 81 cells at the distances 4, 8, ..., 36 from its left and lower side. (A
block that the shape leaves has at most 78 pieces.) -/
def spots (b : Cell) : Set Cell :=
  {p | ∃ i j : ℤ, 1 ≤ i ∧ i ≤ 9 ∧ 1 ≤ j ∧ j ≤ 9 ∧ p = (40 * b.1 + 4 * i, 40 * b.2 + 4 * j)}

/-- The block `b` is thick: only spots are missing in its body. -/
def Thick (S : Set Cell) (b : Cell) : Prop := body b \ S ⊆ spots b

/-- The window of two blocks: all cells at distance at most 2 (in both coordinates) from them. -/
def win (A B : Cell) : Set Cell :=
  {p | ∃ q ∈ blk A ∪ blk B, |p.1 - q.1| ≤ 2 ∧ |p.2 - q.2| ≤ 2}

/-- **F** with `c` moves: let `A` be a thick block with a module at the spot `q`, and `B` an adjacent block
whose body is not full. Then some missing cell `y` of the body of `B` can be filled so that in the end
only `q` is empty instead, by local moves near `A` and `B`. Nothing is asked of the cells of `B` or of
the surroundings. -/
def FillAt (c : ℕ) : Prop :=
  ∀ (S : Set Cell) (A B q : Cell), grid.Adj A B → Thick S A → q ∈ spots A → q ∈ S →
    (body B \ S).Nonempty →
    ∃ y ∈ body B \ S, LocalRun c (win A B) S (insert y (S \ {q}))

/-- **H** with `c` moves: a hole at the spot `p` of a thick block goes to a spot `q` of the same or an
adjacent thick block. -/
def HopAt (c : ℕ) : Prop :=
  ∀ (S : Set Cell) (A B p q : Cell), (A = B ∨ grid.Adj A B) → Thick S A → Thick S B →
    p ∈ spots A → p ∉ S → q ∈ spots B → q ∈ S → LocalRun c (win A B) S (insert p (S \ {q}))

/-- The start of the rule: a connected shape made of a connected (or empty) rest `F` and of the bodies of
three blocks in a row, `b₀`, `b₁`, `b₂`, that `F` does not meet: the worm. -/
def Started (S : Set Cell) : Prop :=
  ConnectedShape S ∧ ∃ (F : Set Cell) (b₀ b₁ b₂ : Cell), (F = ∅ ∨ ConnectedShape F) ∧
    grid.Adj b₀ b₁ ∧ grid.Adj b₁ b₂ ∧ b₀ ≠ b₂ ∧ Disjoint F (blk b₀ ∪ blk b₁ ∪ blk b₂) ∧
    S = F ∪ (body b₀ ∪ body b₁ ∪ body b₂)

/-- The end of the rule: a horizontal chain of `m ≥ 1` full bodies, and nothing outside these blocks and
the next block at either end. -/
def Chain (G : Set Cell) : Prop :=
  ∃ (b : Cell) (m : ℕ), 0 < m ∧ (∀ i : ℕ, i < m → body (b.1 + i, b.2) ⊆ G) ∧
    ∀ p ∈ G, ∃ i : ℤ, -1 ≤ i ∧ i ≤ m ∧ p ∈ blk (b.1 + i, b.2)

/-! ## The obligations -/

/-- **B** (birth): every large connected shape reaches a start of the rule in `O(n)` steps. -/
def BirthStmt : Prop :=
  ∃ K N : ℕ, ∀ F : Set Cell, ConnectedShape F → F.Finite → N ≤ F.ncard →
    ∃ (x : ℕ → ℕ → Cell) (T : ℕ) (S : Set Cell), GoodRun F.ncard x T F S ∧ Started S ∧
      T ≤ K * F.ncard + K

/-- **S**: connected shapes of bounded size reach a skyline in boundedly many steps. -/
def SmallStmt : Prop :=
  ∀ N : ℕ, ∃ K : ℕ, ∀ F : Set Cell, ConnectedShape F → F.Finite → F.ncard < N →
    ∃ (x : ℕ → ℕ → Cell) (T : ℕ) (G : Set Cell), GoodRun F.ncard x T F G ∧ Skyline G ∧ T ≤ K

/-- **F**: a block next to a thick block can be filled, in boundedly many moves per module. -/
def FillStmt : Prop := ∃ c₀, ∀ c ≥ c₀, FillAt c

/-- **H**: a hole goes to the next spot in boundedly many moves. -/
def HopStmt : Prop := ∃ c₀, ∀ c ≥ c₀, HopAt c

/-- **P** (the plan and its amortisation): with fillings and hops of `c` moves the rule brings every start
to a chain of blocks in `O(n)` rounds. -/
def PlanStmt : Prop :=
  ∀ c : ℕ, FillAt c → HopAt c → ∃ K : ℕ, ∀ S : Set Cell, Started S → S.Finite →
    ∃ (T : ℕ) (G : Set Cell), OpRun c T S G ∧ Chain G ∧ T ≤ K * S.ncard + K

/-- **E** (finish): a connected chain of blocks reaches a skyline in `O(n)` steps. -/
def FinishStmt : Prop :=
  ∃ K : ℕ, ∀ G : Set Cell, ConnectedShape G → G.Finite → Chain G →
    ∃ (x : ℕ → ℕ → Cell) (T : ℕ) (H : Set Cell), GoodRun G.ncard x T G H ∧ Skyline H ∧
      T ≤ K * G.ncard + K

/-! ## The assembly -/

/-- **The assembly**: B, S, F, H, P and E give the statement of hub task #1765. -/
theorem compactSkyline_of_blocks (hB : BirthStmt) (hS : SmallStmt) (hF : FillStmt) (hH : HopStmt)
    (hP : PlanStmt) (hE : FinishStmt) : CompactSkyline := by
  obtain ⟨K₁, N, hB⟩ := hB
  obtain ⟨K₂, hS⟩ := hS N
  obtain ⟨c₁, hF⟩ := hF
  obtain ⟨c₂, hH⟩ := hH
  obtain ⟨K₃, hP⟩ := hP (max c₁ c₂) (hF _ (le_max_left _ _)) (hH _ (le_max_right _ _))
  obtain ⟨K₄, hE⟩ := hE
  generalize max c₁ c₂ = c at hP
  refine ⟨K₁ + K₂ + c * K₃ + K₄, fun F hc hf => ?_⟩
  have h2 : (K₁ + K₂ + c * K₃ + K₄) * F.ncard + (K₁ + K₂ + c * K₃ + K₄) =
      (K₁ * F.ncard + K₁) + (K₂ * F.ncard + K₂) + c * (K₃ * F.ncard + K₃) +
        (K₄ * F.ncard + K₄) := by ring
  rcases Nat.lt_or_ge F.ncard N with hn | hn
  · obtain ⟨x, T, G, hx, hG, hT⟩ := hS F hc hf hn
    refine ⟨x, T, G, hx, hG, ?_⟩
    rw [h2]
    omega
  · obtain ⟨x₁, T₁, S, hx₁, hst, hT₁⟩ := hB F hc hf hn
    obtain ⟨hcS, hfS⟩ := goodRun_ncard hx₁
    obtain ⟨T₂, G, hrun, hch, hT₂⟩ := hP S hst hfS
    obtain ⟨⟨x₂, hx₂⟩, hG⟩ := opRun_good hrun hst.1 hfS
    obtain ⟨hcG, hfG⟩ := goodRun_ncard hx₂
    obtain ⟨x₃, T₃, H, hx₃, hsk, hT₃⟩ := hE G hG hfG hch
    rw [hcS] at hcG hx₂ hT₂
    rw [hcG] at hx₃ hT₃
    obtain ⟨x₄, hx₄⟩ := goodRun_append hx₁ hx₂
    obtain ⟨x₅, hx₅⟩ := goodRun_append hx₄ hx₃
    refine ⟨x₅, _, H, hx₅, hsk, ?_⟩
    have h1 : c * T₂ ≤ c * (K₃ * F.ncard + K₃) := Nat.mul_le_mul_left c hT₂
    rw [h2]
    omega

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two
