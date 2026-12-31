module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoEvent
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoRest
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoTour
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, second design: the body grows

Hub task #7139, obligation **G** (`GrowStmt`) of the plan in TwoPlan.lean (#7110), for the second design of
`compact_skyline` (#1765). **Our own schedule, not the printed one** of [Michail2019Transformation]
Theorem 19 (p. 32). The idea of moving modules as holes inside a thick body is that of Akitaya, Fekete,
Kramer, Molaei, Rieck, Stock, Wallner, *Sliding Squares in Parallel*, arXiv 2412.05523v2.

## Proof

**A step of the head costs `O(1)` for a small body too** (`step_any`: `Event` of TwoPlan.lean with `N = 4788`
and without a condition on the leaf). So the head follows the tour of TwoTour.lean until a piece dies: at
most `2 |al| + 2` steps. The bound `¬ Mass N` of `Grow` is not used.

The hard case is a half emptied leaf `w` in the way of the head, when the body has few blocks and may hold no
free place at all (a ring of three full blocks and `w`). After 72001 macro rounds the body has at least 14400
full blocks, or it has at most 72000 blocks and no hole.
* In the first case `Evt.enter_leaf` applies.
* In the second case `w` is **emptied**, one module at a time (`hit`), into some other place:
  a hole of the body, or another block of the body that is not full. If there is no such place, then the
  highest or the lowest full block has a neighbour outside the body, which joins the body where it is
  (`join_ok`, `outer`). It is not full, or it has a hole, or it is full of living cells; in the last case go on
  from there. This ends in a place, or in 14400 full blocks without a hole (`seek`).
* When `w` has no dead module it leaves the body (`del_ok`), and `Evt.join_enter` applies.

A module leaves `w` by the filling order run backwards (`IsOrder.empty`); the shape without it is connected
by `restStmt` and `touch` (`less_ok`).

## Status

| source | Lean name | status |
|---|---|---|
| obligation G as named in TwoPlan.lean (own) | `growStmt` | PROVED (no hypothesis; `Flow` (proved by `flowStmt`, TwoFlow.lean) and the premises of `Grow` are inside the statement `GrowStmt`) |
| every step of the head costs `O(1)` from mass 4788 on (own) | `Gro.step_any` | PROVED (CONDITIONAL: `FlowAt K`, supplied by `flowStmt` in TwoFlow.lean) |
| a half filled leaf gives one module to another place (own) | `Gro.hit` | PROVED (premises: `Ok σ`, `Half σ w (j + 1)`, `σ.T.Finite`, `σ.T.ncard ≤ 72001`, `x ∈ σ.T`, `x ≠ w`, `∀ b ∈ σ.stay, b ∈ σ.T → b = x` (a resting hole of the body is at `x`), and `x ∈ σ.stay ∨ x ∈ σ.hol ∨ ¬ Full σ x` (it has a hole or is not full)) |
| a new leaf at any full block (own) | `Gro.join_ok` | PROVED (premises: `Ok σ`, `∀ b ∈ σ.hol, b ∉ σ.T` (no hole on its way in the body), `c ∈ Cores σ`, `grid.Adj c x`, `x ∉ σ.T`) |

`Flow` is proved by `flowStmt` in TwoFlow.lean (#7137). No row of the survey is booked. No computer search was run.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Plan

open MobilityMatters.Assemble.Matter.Centralised.Parallel

namespace Gro

open Evt

/-! ## Sets and shapes -/

/-- The spot of the block next to `w` where the hole waits for a module of `w`. -/
def fou (b : Cell) : Cell := (40 * b.1 + 24, 40 * b.2 + 24)

theorem fou_mem_spots (b : Cell) : fou b ∈ spots b :=
  ⟨6, 6, by norm_num, by norm_num, by norm_num, by norm_num, by simp [fou]⟩

theorem fou_ne_cue (a b : Cell) : fou a ≠ cue b := fun h => by
  have h1 : 40 * a.1 + 24 = 40 * b.1 + 32 := congrArg Prod.fst h
  omega

theorem swap_set {S : Set Cell} {t p q : Cell} (ht : t ∈ S) (hqt : q ≠ t) (hpq : p ≠ q) :
    insert t (insert p (S \ {t}) \ {q}) = insert p (S \ {q}) := by
  ext x
  constructor
  · rintro (h3 | ⟨h3 | ⟨h3, -⟩, h5⟩)
    · rw [h3]
      exact Or.inr ⟨ht, fun h4 => hqt h4.symm⟩
    · exact Or.inl h3
    · exact Or.inr ⟨h3, h5⟩
  · rintro (h3 | ⟨h3, h5⟩)
    · rw [h3]
      exact Or.inr ⟨Or.inl rfl, hpq⟩
    · by_cases h4 : x = t
      · exact Or.inl h4
      · exact Or.inr ⟨Or.inr ⟨h3, h4⟩, h5⟩

theorem conn_insert {S : Set Cell} {p y : Cell} (hS : ConnectedShape S) (hp : p ∈ S) (h : grid.Adj p y) :
    ConnectedShape (insert y S) := by
  refine conn_of_rch (u := p) (Or.inr hp) ?_
  rintro v (hv | hv)
  · rw [hv]
    exact Relation.ReflTransGen.refl.tail ⟨h, Or.inr hp, Or.inl rfl⟩
  · exact rch_mono (Set.subset_insert _ _) (rch_of_conn hS hp hv)

theorem cnum_swap {S : Set Cell} {p z b : Cell} (hS : S.Finite) (hp : p ∈ body b) :
    cnum (insert p (S \ {z})) ≤ cnum S := by
  refine Set.ncard_le_ncard ?_ (hS.subset Set.inter_subset_left)
  rintro x ⟨h1 | h1, h2⟩
  · obtain ⟨b', h3, h4⟩ := h2
    rw [show x = p from h1] at h3 h4
    obtain rfl := blk_unique h3 hp.1
    exact absurd hp h4
  · exact ⟨h1.1, h2⟩

/-- A local run backwards. -/
theorem parRun_back {c : ℕ} {S S' : Set Cell} (h : LocalRun c Set.univ S' S) (hc : ConnectedShape S') :
    ParRun c S S' := by
  refine opStep_parRun (Or.inr ⟨hc, {0}, fun _ => S, fun _ => Set.univ, fun i hi j hj hne => ?_,
    fun _ _ => h, fun _ _ _ _ => Iff.rfl, fun p hp => ?_⟩)
  · exact absurd ((Finset.mem_singleton.1 hi).trans (Finset.mem_singleton.1 hj).symm) hne
  · exact absurd (Set.mem_univ p) (hp 0 (Finset.mem_singleton_self 0))

theorem thick_shape {σ : St} {b : Cell} (hb : Full σ b) : Thick σ.shape b := by
  intro p hp
  by_contra hsp
  refine hp.2 ⟨hb hp.1, ?_⟩
  rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
  · obtain rfl := blk_unique (mid_mem_body a).1 hp.1.1
    exact hsp (mid_mem_spots _)
  · obtain rfl := blk_unique (bay_mem_body a).1 hp.1.1
    exact hsp (bay_mem_spots _)

theorem tri_shape {σ : St} {b : Cell} (hb : Full σ b) : tri b ∈ σ.shape :=
  mem_shape hb (spot_mem_body (tri_mem_spots b)) (fun a he => mid_ne_tri a b he.symm) fun a he => by
    have h1 : 40 * b.1 + 12 = 40 * a.1 + 8 := congrArg Prod.fst he
    omega

theorem cue_shape {σ : St} {b : Cell} (hb : Full σ b) : cue b ∈ σ.shape :=
  mem_shape hb (spot_mem_body (cue_mem_spots b)) (fun a he => mid_ne_cue a b he.symm) fun a he => by
    have h1 : 40 * b.1 + 32 = 40 * a.1 + 8 := congrArg Prod.fst he
    omega

theorem fou_shape {σ : St} {b : Cell} (hb : Full σ b) : fou b ∈ σ.shape :=
  mem_shape hb (spot_mem_body (fou_mem_spots b))
    (fun a he => by
      have h1 : 40 * b.1 + 24 = 40 * a.1 + 20 := congrArg Prod.fst he
      omega)
    fun a he => by
      have h1 : 40 * b.1 + 24 = 40 * a.1 + 8 := congrArg Prod.fst he
      omega

/-- The two spots for holes have a neighbour that holds a module. -/
theorem spot_link {σ : St} {b : Cell} (hb : Full σ b) :
    (∃ p ∈ σ.shape, grid.Adj p (mid b)) ∧ ∃ p ∈ σ.shape, grid.Adj p (bay b) := by
  constructor
  · refine ⟨(40 * b.1 + 21, 40 * b.2 + 20), mem_shape hb ?_ (fun a he => ?_) (fun a he => ?_),
      ⟨(-1, 0), mem_unit4_iff.2 (by simp), Prod.ext (by simp [mid]; ring) (by simp [mid])⟩⟩
    · simp only [body, blk, Set.mem_ofPred_eq]
      omega
    · have h1 : 40 * b.1 + 21 = 40 * a.1 + 20 := congrArg Prod.fst he
      omega
    · have h1 : 40 * b.1 + 21 = 40 * a.1 + 8 := congrArg Prod.fst he
      omega
  · refine ⟨(40 * b.1 + 9, 40 * b.2 + 8), mem_shape hb ?_ (fun a he => ?_) (fun a he => ?_),
      ⟨(-1, 0), mem_unit4_iff.2 (by simp), Prod.ext (by simp [bay]; ring) (by simp [bay])⟩⟩
    · simp only [body, blk, Set.mem_ofPred_eq]
      omega
    · have h1 : 40 * b.1 + 9 = 40 * a.1 + 20 := congrArg Prod.fst he
      omega
    · have h1 : 40 * b.1 + 9 = 40 * a.1 + 8 := congrArg Prod.fst he
      omega

/-! ## Half filled leaves -/

/-- The block `w` is a leaf on the full block `a`, and it holds the first `j` cells of a filling order. -/
structure Dat (σ : St) (w : Cell) (j : ℕ) (a : Cell) (m : ℕ) (y : ℕ → Cell) : Prop where
  leaf : Leaf σ a w
  full : Full σ a
  ord : IsOrder 130 a w (σ.al ∩ blk w) m y
  lt : j < m
  cont : ∀ p ∈ blk w, (p ∈ σ.fil ↔ ∃ i < j, p = y i)

/-- The block `w` is a half filled leaf with `j` dead modules. -/
def Half (σ : St) (w : Cell) (j : ℕ) : Prop := ∃ (a : Cell) (m : ℕ) (y : ℕ → Cell), Dat σ w j a m y

theorem Dat.cell {σ : St} {w a : Cell} {j m : ℕ} {y : ℕ → Cell} (D : Dat σ w j a m y) {i : ℕ} (hi : i < m) :
    y i ∈ body w ∧ y i ∉ σ.al := by
  have h1 := (D.ord.cells (y i)).2 ⟨i, hi, rfl⟩
  exact ⟨h1.1, fun h2 => h1.2 ⟨h2, h1.1.1⟩⟩

theorem Dat.not_full {σ : St} {w a : Cell} {j m : ℕ} {y : ℕ → Cell} (D : Dat σ w j a m y) : ¬ Full σ w := by
  intro hf
  obtain ⟨h1, h2⟩ := D.cell D.lt
  rcases hf h1 with h3 | h3
  · exact h2 h3
  · obtain ⟨i, hi, he⟩ := (D.cont _ h1.1).1 h3
    have := D.ord.inj j D.lt i (hi.trans D.lt) he
    omega

theorem Half.not_full {σ : St} {w : Cell} {j : ℕ} (h : Half σ w j) : ¬ Full σ w := by
  obtain ⟨a, m, y, D⟩ := h
  exact D.not_full

theorem half_of_part {σ : St} (h : Ok σ) {w : Cell} (hw : w ∈ σ.T) (hf : ¬ Full σ w) : ∃ j, Half σ w j := by
  obtain ⟨a, m, y, j, h1, h2, h3, h4, h5⟩ := (h.part w hw).resolve_left hf
  exact ⟨j, a, m, y, h1, h2, h3, h4, h5⟩

theorem Half.le {σ : St} {w : Cell} {j : ℕ} (h : Half σ w j) : j ≤ 1600 := by
  classical
  obtain ⟨a, m, y, D⟩ := h
  have h1 : ((Finset.range j).image y).card = j := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi i' hi' he
    exact D.ord.inj i ((Finset.mem_range.1 hi).trans D.lt) i' ((Finset.mem_range.1 hi').trans D.lt) he
  have h2 : (((Finset.range j).image y : Finset Cell) : Set Cell) ⊆ body w := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
    exact (D.cell ((Finset.mem_range.1 hi).trans D.lt)).1
  have h3 := (Set.ncard_le_ncard h2 ((blk_finite w).subset fun _ hp => hp.1)).trans (body_ncard_le w)
  rwa [Set.ncard_coe_finset, h1] at h3

/-- A block that is not full holds no hole. -/
theorem no_hole {σ : St} (h : Ok σ) {w : Cell} (hw : ¬ Full σ w) {p : Cell} (hp : p ∈ blk w) :
    ¬ ((∃ b ∈ σ.hol, p = mid b) ∨ ∃ b ∈ σ.stay, p = bay b) := by
  rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
  · obtain rfl := blk_unique (mid_mem_body b).1 hp
    exact hw (h.hole b (Or.inl hb)).1
  · obtain rfl := blk_unique (bay_mem_body b).1 hp
    exact hw (h.hole b (Or.inr hb)).1

theorem Dat.congr {σ σ' : St} {w a : Cell} {j m : ℕ} {y : ℕ → Cell} (D : Dat σ w j a m y)
    (hal : σ'.al = σ.al) (hH : σ'.H = σ.H) (hf : Full σ a → Full σ' a)
    (hfil : σ'.fil ∩ blk w = σ.fil ∩ blk w) : Dat σ' w j a m y where
  leaf := by unfold Leaf; rw [hH]; exact D.leaf
  full := hf D.full
  ord := by rw [hal]; exact D.ord
  lt := D.lt
  cont := by
    intro p hp
    rw [← D.cont p hp]
    have h1 := Set.ext_iff.1 hfil p
    exact ⟨fun h2 => (h1.1 ⟨h2, hp⟩).1, fun h2 => (h1.2 ⟨h2, hp⟩).1⟩

/-- **The cell `y i` of the order has a neighbour with a module**, outside `w` or before `y i`. -/
theorem touch {σ : St} (h : Ok σ) {w a : Cell} {j m : ℕ} {y : ℕ → Cell} (D : Dat σ w j a m y) {i : ℕ}
    (hi : i ≤ j) : ∃ p ∈ σ.shape, grid.Adj p (y i) ∧ (p ∈ blk w → p ∈ σ.al ∨ ∃ i' < i, p = y i') := by
  have him : i < m := hi.trans_lt D.lt
  have hin : ∀ p ∈ blk w, p ∈ σ.al ∪ σ.fil → p ∈ σ.shape := fun p hp h1 => ⟨h1, no_hole h D.not_full hp⟩
  have hsub : (σ.al ∩ blk w) ∪ {p | ∃ i' < i, p = y i'} ⊆ blk w := by
    rintro p (h1 | ⟨i', h1, rfl⟩)
    · exact h1.2
    · exact (D.cell (h1.trans him)).1.1
  have hnot : y i ∉ (σ.al ∩ blk w) ∪ {p | ∃ i' < i, p = y i'} := by
    rintro (h1 | ⟨i', h1, h2⟩)
    · exact (D.cell him).2 h1.1
    · have := D.ord.inj i him i' (h1.trans him) h2
      omega
  obtain ⟨p, hp, hpa⟩ := next_touch D.leaf.1.ne hsub ⟨(D.cell him).1, hnot⟩ (D.ord.next i him)
  rcases hp with hp | hp | ⟨i', hi', rfl⟩
  · refine ⟨p, ⟨D.full hp, ?_⟩, hpa, fun h1 => absurd (blk_unique hp.1 h1) D.leaf.1.ne⟩
    rintro (⟨b, -, rfl⟩ | ⟨b, -, rfl⟩)
    · have h1 := ((spot_nb (mid_mem_spots b)).2 _ hpa).1.1
      exact D.leaf.1.ne ((blk_unique hp.1 (mid_mem_body b).1).trans (blk_unique h1 (D.cell him).1.1))
    · have h1 := ((spot_nb (bay_mem_spots b)).2 _ hpa).1.1
      exact D.leaf.1.ne ((blk_unique hp.1 (bay_mem_body b).1).trans (blk_unique h1 (D.cell him).1.1))
  · exact ⟨p, hin p hp.2 (Or.inl hp.1), hpa, fun _ => Or.inl hp.1⟩
  · have h1 := (D.cell (hi'.trans him)).1.1
    exact ⟨y i', hin _ h1 (Or.inr ((D.cont _ h1).2 ⟨i', by omega, rfl⟩)), hpa, fun _ => Or.inr ⟨i', hi', rfl⟩⟩

/-- The clause `part` survives if the block did not change. -/
theorem part_keep {σ σ' : St} (h : Ok σ) (hal : σ'.al = σ.al) (hH : σ'.H = σ.H)
    (hf : ∀ b, Full σ b → Full σ' b) {b : Cell} (hb : b ∈ σ.T) (hfil : σ'.fil ∩ blk b = σ.fil ∩ blk b) :
    Full σ' b ∨ ∃ (a : Cell) (m : ℕ) (y : ℕ → Cell) (j : ℕ), Leaf σ' a b ∧ Full σ' a ∧
      IsOrder 130 a b (σ'.al ∩ blk b) m y ∧ j < m ∧ ∀ p ∈ blk b, (p ∈ σ'.fil ↔ ∃ i < j, p = y i) := by
  by_cases h1 : Full σ b
  · exact Or.inl (hf b h1)
  · obtain ⟨j, a, m, y, D⟩ := half_of_part h hb h1
    have D' := D.congr hal hH (hf a) hfil
    exact Or.inr ⟨a, m, y, j, D'.leaf, D'.full, D'.ord, D'.lt, D'.cont⟩

/-! ## One module less in a leaf -/

/-- The state without the dead module `z`. -/
def less (σ : St) (z : Cell) : St := ⟨σ.al, σ.fil \ {z}, σ.hol, σ.stay, σ.T, σ.H, σ.r⟩

/-- **A half filled leaf without its last module is a state.** -/
theorem less_ok {σ : St} (h : Ok σ) {w a : Cell} {j m : ℕ} {y : ℕ → Cell} (D : Dat σ w (j + 1) a m y) :
    Ok (less σ (y j)) ∧ (less σ (y j)).shape = σ.shape \ {y j} ∧
      Dat (less σ (y j)) w j a m y ∧ (∀ b, Full σ b → Full (less σ (y j)) b) ∧
      ∀ b, b ≠ w → (less σ (y j)).fil ∩ blk b = σ.fil ∩ blk b := by
  have hjm : j < m := (Nat.lt_succ_self j).trans D.lt
  have hz := D.cell hjm
  have hnf := D.not_full
  have hsh : (less σ (y j)).shape = σ.shape \ {y j} := by
    ext p
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact ⟨⟨Or.inl h1, h2⟩, fun h3 => hz.2 (h3 ▸ h1)⟩
      · exact ⟨⟨Or.inr h1.1, h2⟩, h1.2⟩
    · rintro ⟨⟨h1 | h1, h2⟩, h3⟩
      · exact ⟨Or.inl h1, h2⟩
      · exact ⟨Or.inr ⟨h1, h3⟩, h2⟩
  have hfil : ∀ b, b ≠ w → (less σ (y j)).fil ∩ blk b = σ.fil ∩ blk b := by
    intro b hb
    ext p
    constructor
    · exact fun h1 => ⟨h1.1.1, h1.2⟩
    · exact fun h1 => ⟨⟨h1.1, fun h2 => hb (blk_unique h1.2 (h2 ▸ hz.1.1))⟩, h1.2⟩
  have hfull : ∀ b, Full σ b → Full (less σ (y j)) b := by
    intro b hb p hp
    have hbw : b ≠ w := fun he => hnf (he ▸ hb)
    rcases hb hp with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, fun h2 => hbw (blk_unique hp.1 (h2 ▸ hz.1.1))⟩
  have hD : Dat (less σ (y j)) w j a m y :=
    { leaf := D.leaf
      full := hfull a D.full
      ord := D.ord
      lt := hjm
      cont := by
        intro p hp
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨i, hi, he⟩ := (D.cont p hp).1 h1
          exact ⟨i, lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) fun h3 => h2 (by rw [he, h3]; rfl), he⟩
        · rintro ⟨i, hi, he⟩
          refine ⟨(D.cont p hp).2 ⟨i, by omega, he⟩, fun h2 => ?_⟩
          have := D.ord.inj i (hi.trans hjm) j hjm (he.symm.trans h2)
          omega }
  have hwr : w ≠ σ.r := fun he => hnf (he ▸ h.rootFull)
  have base : ConnectedShape (σ.shape \ (σ.fil ∩ blk w)) := by
    refine restStmt σ a w σ.shape h D.leaf hwr Set.sdiff_subset fun p hp hpS => ?_
    by_contra hno
    refine hpS ⟨hp, ?_⟩
    rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · have h1 := (h.hole b (Or.inl hb)).1
      exact hno ⟨b, fun he => hnf (he ▸ h1), h1, mid_mem_spots b⟩
    · have h1 := (h.hole b (Or.inr hb)).1
      exact hno ⟨b, fun he => hnf (he ▸ h1), h1, bay_mem_spots b⟩
  have grow : ∀ i ≤ j, ConnectedShape ((σ.shape \ (σ.fil ∩ blk w)) ∪ {p | ∃ i' < i, p = y i'}) := by
    intro i
    induction i with
    | zero =>
      intro _
      have e : (σ.shape \ (σ.fil ∩ blk w)) ∪ {p | ∃ i' < 0, p = y i'} = σ.shape \ (σ.fil ∩ blk w) := by
        ext p
        exact ⟨fun h1 => h1.elim id fun ⟨i', h2, _⟩ => absurd h2 (Nat.not_lt_zero _), Or.inl⟩
      rw [e]
      exact base
    | succ i ih =>
      intro hi
      obtain ⟨p, h1, h2, h3⟩ := touch h D (i := i) (by omega)
      have e : (σ.shape \ (σ.fil ∩ blk w)) ∪ {p | ∃ i' < i + 1, p = y i'} =
          insert (y i) ((σ.shape \ (σ.fil ∩ blk w)) ∪ {p | ∃ i' < i, p = y i'}) := by
        ext q
        constructor
        · rintro (h4 | ⟨i', h4, h5⟩)
          · exact Or.inr (Or.inl h4)
          · rcases Nat.lt_succ_iff_lt_or_eq.1 h4 with h6 | h6
            · exact Or.inr (Or.inr ⟨i', h6, h5⟩)
            · exact Or.inl (h6 ▸ h5)
        · rintro (h4 | h4 | ⟨i', h4, h5⟩)
          · exact Or.inr ⟨i, Nat.lt_succ_self i, h4⟩
          · exact Or.inl h4
          · exact Or.inr ⟨i', by omega, h5⟩
      rw [e]
      refine conn_insert (ih (by omega)) ?_ h2
      by_cases hp : p ∈ σ.fil ∩ blk w
      · rcases h3 hp.2 with h4 | h4
        · exact absurd hp.1 (Set.disjoint_left.1 h.dis h4)
        · exact Or.inr h4
      · exact Or.inl ⟨h1, hp⟩
  have hconn : ConnectedShape (less σ (y j)).shape := by
    have h1 := grow j le_rfl
    have e : (σ.shape \ (σ.fil ∩ blk w)) ∪ {p | ∃ i' < j, p = y i'} = σ.shape \ {y j} := by
      ext p
      constructor
      · rintro (⟨h2, h3⟩ | ⟨i, h2, rfl⟩)
        · refine ⟨h2, fun h4 => h3 ?_⟩
          rw [show p = y j from h4]
          exact ⟨(D.cont _ hz.1.1).2 ⟨j, Nat.lt_succ_self j, rfl⟩, hz.1.1⟩
        · have h3 := (D.cell (h2.trans hjm)).1.1
          refine ⟨⟨Or.inr ((D.cont _ h3).2 ⟨i, by omega, rfl⟩), no_hole h hnf h3⟩, fun h4 => ?_⟩
          have := D.ord.inj i (h2.trans hjm) j hjm h4
          omega
      · rintro ⟨h2, h3⟩
        by_cases h4 : p ∈ σ.fil ∩ blk w
        · obtain ⟨i, hi, he⟩ := (D.cont p h4.2).1 h4.1
          exact Or.inr ⟨i, lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) fun h5 => h3 (by rw [he, h5]; rfl), he⟩
        · exact Or.inl ⟨h2, h4⟩
    rw [hsh, ← e]
    exact h1
  refine ⟨?_, hsh, hD, hfull, hfil⟩
  exact
    { fin := h.fin.subset (Set.union_subset_union_right _ Set.sdiff_subset)
      dis := h.dis.mono_right Set.sdiff_subset
      conn := hconn
      alive := h.alive
      home := fun p hp => h.home p hp.1
      root := h.root
      edge := h.edge
      reach := h.reach
      acyc := h.acyc
      rootFull := hfull _ h.rootFull
      part := by
        intro b hb
        by_cases hbw : b = w
        · rw [hbw]
          exact Or.inr ⟨a, m, y, j, hD.leaf, hD.full, hD.ord, hD.lt, hD.cont⟩
        · exact part_keep (σ' := less σ (y j)) h rfl rfl hfull hb (hfil b hbw)
      hole := by
        intro b hb
        obtain ⟨h1, h2⟩ := h.hole b hb
        have hbw : b ≠ w := fun he => hnf (he ▸ h1)
        refine ⟨hfull b h1, fun h3 => ?_⟩
        rw [hfil b hbw]
        exact h2 h3
      gap := h.gap
      att := h.att
      dead := fun g hg => h.dead g hg.1 }

/-! ## One module more in a leaf -/

/-- The state with one more dead module. -/
def more (σ : St) (z : Cell) : St := ⟨σ.al, insert z σ.fil, σ.hol, σ.stay, σ.T, σ.H, σ.r⟩

/-- **A half filled leaf with the next cell of its order is a state.** -/
theorem more_ok {σ : St} (h : Ok σ) {w a : Cell} {j m : ℕ} {y : ℕ → Cell} (D : Dat σ w j a m y)
    (hw : w ∈ σ.T) : Ok (more σ (y j)) ∧ (more σ (y j)).shape = insert (y j) σ.shape ∧
      (∀ b, Full σ b → Full (more σ (y j)) b) ∧
      ∀ b, b ≠ w → (more σ (y j)).fil ∩ blk b = σ.fil ∩ blk b := by
  have hz := D.cell D.lt
  have hnf := D.not_full
  have hsh : (more σ (y j)).shape = insert (y j) σ.shape := by
    ext p
    constructor
    · rintro ⟨h1 | h1 | h1, h2⟩
      · exact Or.inr ⟨Or.inl h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨Or.inr h1, h2⟩
    · rintro (h1 | ⟨h1, h2⟩)
      · rw [h1]
        exact ⟨Or.inr (Or.inl rfl), no_hole h hnf hz.1.1⟩
      · exact ⟨h1.imp id Or.inr, h2⟩
  have hfil : ∀ b, b ≠ w → (more σ (y j)).fil ∩ blk b = σ.fil ∩ blk b := by
    intro b hb
    ext p
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · rw [h1] at h2
        exact absurd (blk_unique h2 hz.1.1) hb
      · exact ⟨h1, h2⟩
    · exact fun h1 => ⟨Or.inr h1.1, h1.2⟩
  have hfull : ∀ b, Full σ b → Full (more σ (y j)) b := fun b hb p hp => (hb hp).imp id Or.inr
  refine ⟨?_, hsh, hfull, hfil⟩
  exact
    { fin := by
        refine (h.fin.insert (y j)).subset ?_
        rintro p (h1 | h1 | h1)
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
      dis := by
        refine Set.disjoint_left.2 ?_
        rintro p h1 (h2 | h2)
        · exact hz.2 (h2 ▸ h1)
        · exact Set.disjoint_left.1 h.dis h1 h2
      conn := by
        obtain ⟨p, h1, h2, -⟩ := touch h D le_rfl
        rw [hsh]
        exact conn_insert h.conn h1 h2
      alive := h.alive
      home := by
        rintro p (h1 | h1)
        · rw [h1]
          exact ⟨w, Or.inl hw, hz.1.1⟩
        · exact h.home p h1
      root := h.root
      edge := h.edge
      reach := h.reach
      acyc := h.acyc
      rootFull := hfull _ h.rootFull
      part := by
        intro b hb
        by_cases hbw : b = w
        · rw [hbw]
          have hstep : ∀ p ∈ blk w, (p ∈ (more σ (y j)).fil ↔ ∃ i < j + 1, p = y i) := by
            intro p hp
            change p = y j ∨ p ∈ σ.fil ↔ _
            rw [D.cont p hp]
            constructor
            · rintro (h1 | ⟨i, hi, h1⟩)
              · exact ⟨j, by omega, h1⟩
              · exact ⟨i, by omega, h1⟩
            · rintro ⟨i, hi, h1⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h2 | h2
              · exact Or.inr ⟨i, h2, h1⟩
              · exact Or.inl (h2 ▸ h1)
          by_cases hj : j + 1 < m
          · exact Or.inr ⟨a, m, y, j + 1, D.leaf, hfull _ D.full, D.ord, hj, hstep⟩
          · refine Or.inl fun p hp => ?_
            by_cases hpa : p ∈ σ.al
            · exact Or.inl hpa
            · obtain ⟨i, hi, h1⟩ := (D.ord.cells p).1 ⟨hp, fun h6 => hpa h6.1⟩
              exact Or.inr ((hstep p hp.1).2 ⟨i, by omega, h1⟩)
        · exact part_keep (σ' := more σ (y j)) h rfl rfl hfull hb (hfil b hbw)
      hole := by
        intro b hb
        obtain ⟨h1, h2⟩ := h.hole b hb
        have hbw : b ≠ w := fun he => hnf (he ▸ h1)
        refine ⟨hfull b h1, fun h3 => ?_⟩
        rw [hfil b hbw]
        exact h2 h3
      gap := h.gap
      att := h.att
      dead := by
        rintro g (hg | hg) hcg
        · obtain ⟨b, h1, h2⟩ := hcg
          rw [hg] at h1 h2
          obtain rfl := blk_unique h1 hz.1.1
          exact absurd hz.1 h2
        · exact h.dead g hg hcg }

/-! ## A hole is filled -/

/-- The hole in the middle of a block of the body is filled. -/
theorem plug_mid {σ : St} (h : Ok σ) {x : Cell} (hxT : x ∈ σ.T) (hx : x ∈ σ.hol) :
    Ok ⟨σ.al, σ.fil, σ.hol \ {x}, σ.stay, σ.T, σ.H, σ.r⟩ ∧
      St.shape ⟨σ.al, σ.fil, σ.hol \ {x}, σ.stay, σ.T, σ.H, σ.r⟩ = insert (mid x) σ.shape := by
  have hxf := (h.hole x (Or.inl hx)).1
  have hsh : St.shape ⟨σ.al, σ.fil, σ.hol \ {x}, σ.stay, σ.T, σ.H, σ.r⟩ = insert (mid x) σ.shape := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hp : p = mid x
      · exact Or.inl hp
      · refine Or.inr ⟨h1, ?_⟩
        rintro (⟨b, hb, he⟩ | h3)
        · exact h2 (Or.inl ⟨b, ⟨hb, fun h4 => hp (by rw [he, show b = x from h4])⟩, he⟩)
        · exact h2 (Or.inr h3)
    · rintro (h1 | ⟨h1, h2⟩)
      · rw [h1]
        refine ⟨hxf (mid_mem_body x), ?_⟩
        rintro (⟨b, hb, he⟩ | ⟨b, -, he⟩)
        · exact hb.2 (mid_inj he).symm
        · exact mid_ne_bay _ _ he
      · exact ⟨h1, fun h3 => h2 (h3.imp (fun ⟨b, hb, he⟩ => ⟨b, hb.1, he⟩) id)⟩
  refine ⟨?_, hsh⟩
  exact
    { fin := h.fin
      dis := h.dis
      conn := by
        obtain ⟨p, h1, h2⟩ := (spot_link hxf).1
        rw [hsh]
        exact conn_insert h.conn h1 h2
      alive := h.alive
      home := by
        intro p hp
        obtain ⟨b, h1, h2⟩ := h.home p hp
        refine ⟨b, ?_, h2⟩
        by_cases hb : b = x
        · exact Or.inl (hb ▸ hxT)
        · exact h1.imp id (Or.imp (fun h3 => ⟨h3, hb⟩) id)
      root := h.root
      edge := h.edge
      reach := h.reach
      acyc := h.acyc
      rootFull := h.rootFull
      part := h.part
      hole := by
        intro b hb
        obtain ⟨h1, h2⟩ := h.hole b (hb.imp And.left id)
        refine ⟨h1, fun h3 => ⟨(h2 h3).1, (h2 h3).2.imp id fun h4 => ⟨⟨h4.1, fun h5 => h3 ?_⟩, h4.2⟩⟩⟩
        rw [show b = x from h5]
        exact hxT
      gap := fun a ha b hb => h.gap a ha.1 b hb.1
      att := h.att
      dead := h.dead }

/-- The hole at rest in a block of the body is filled. -/
theorem plug_bay {σ : St} (h : Ok σ) {x : Cell} (hxT : x ∈ σ.T) (hx : x ∈ σ.stay) :
    Ok ⟨σ.al, σ.fil, σ.hol, σ.stay \ {x}, σ.T, σ.H, σ.r⟩ ∧
      St.shape ⟨σ.al, σ.fil, σ.hol, σ.stay \ {x}, σ.T, σ.H, σ.r⟩ = insert (bay x) σ.shape := by
  have hxf := (h.hole x (Or.inr hx)).1
  have hsh : St.shape ⟨σ.al, σ.fil, σ.hol, σ.stay \ {x}, σ.T, σ.H, σ.r⟩ = insert (bay x) σ.shape := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hp : p = bay x
      · exact Or.inl hp
      · refine Or.inr ⟨h1, ?_⟩
        rintro (h3 | ⟨b, hb, he⟩)
        · exact h2 (Or.inl h3)
        · exact h2 (Or.inr ⟨b, ⟨hb, fun h4 => hp (by rw [he, show b = x from h4])⟩, he⟩)
    · rintro (h1 | ⟨h1, h2⟩)
      · rw [h1]
        refine ⟨hxf (bay_mem_body x), ?_⟩
        rintro (⟨b, -, he⟩ | ⟨b, hb, he⟩)
        · exact mid_ne_bay _ _ he.symm
        · exact hb.2 (bay_inj he).symm
      · exact ⟨h1, fun h3 => h2 (h3.imp id fun ⟨b, hb, he⟩ => ⟨b, hb.1, he⟩)⟩
  refine ⟨?_, hsh⟩
  exact
    { fin := h.fin
      dis := h.dis
      conn := by
        obtain ⟨p, h1, h2⟩ := (spot_link hxf).2
        rw [hsh]
        exact conn_insert h.conn h1 h2
      alive := h.alive
      home := by
        intro p hp
        obtain ⟨b, h1, h2⟩ := h.home p hp
        refine ⟨b, ?_, h2⟩
        by_cases hb : b = x
        · exact Or.inl (hb ▸ hxT)
        · exact h1.imp id (Or.imp id fun h3 => ⟨h3, hb⟩)
      root := h.root
      edge := h.edge
      reach := h.reach
      acyc := h.acyc
      rootFull := h.rootFull
      part := h.part
      hole := by
        intro b hb
        obtain ⟨h1, h2⟩ := h.hole b (hb.imp id And.left)
        refine ⟨h1, fun h3 => ⟨(h2 h3).1, (h2 h3).2.imp id fun h4 => ⟨h4.1, ⟨h4.2.1, fun h5 => h3 ?_⟩, h4.2.2⟩⟩⟩
        rw [show b = x from h5]
        exact hxT
      gap := h.gap
      att := h.att
      dead := h.dead }

/-! ## Blocks join and leave the body -/

/-- **A block next to a full block joins the body**, if no hole on its way is in the body (`joinStmt` of
TwoJoin.lean is the case of the root). -/
theorem join_ok {σ : St} (h : Ok σ) (hhol : ∀ b ∈ σ.hol, b ∉ σ.T) {c x : Cell} (hc : c ∈ Cores σ)
    (hadj : grid.Adj c x) (hx : x ∉ σ.T) :
    Ok ⟨σ.al, σ.fil, σ.hol, σ.stay, insert x σ.T, σ.H ⊔ SimpleGraph.edge c x, σ.r⟩ := by
  have hcx : c ≠ x := hadj.ne
  have hiso : ∀ z, ¬ σ.H.Adj z x := fun z hz => hx (h.edge z x hz).2.1
  have hne : ∀ b ∈ σ.T, b ≠ x := fun b hb e => hx (e ▸ hb)
  have hnr : ¬ σ.H.Reachable c x := by
    rintro ⟨p⟩
    cases p.reverse with
    | nil => exact hcx rfl
    | cons h1 _ => exact hiso _ h1.symm
  have hcx' : (σ.H ⊔ SimpleGraph.edge c x).Adj c x := (join_adj hcx).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hleafx : ∀ z, (σ.H ⊔ SimpleGraph.edge c x).Adj z x → z = c := fun z hz => join_leaf hcx hiso hz
  refine
    { fin := h.fin
      dis := h.dis
      conn := h.conn
      alive := h.alive
      home := ?_
      root := Set.mem_insert_of_mem _ h.root
      edge := ?_
      reach := ?_
      acyc := h.acyc.sup_edge_of_not_reachable hnr
      rootFull := h.rootFull
      part := ?_
      hole := ?_
      gap := ?_
      att := h.att
      dead := h.dead }
  · intro p hp
    obtain ⟨b, hb, hpb⟩ := h.home p hp
    exact ⟨b, hb.imp_left (Set.mem_insert_of_mem _), hpb⟩
  · intro a b hab
    rcases (join_adj hcx).1 hab with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨h2, h3, h4⟩ := h.edge a b h1
      exact ⟨Set.mem_insert_of_mem _ h2, Set.mem_insert_of_mem _ h3, h4⟩
    · rw [h1, h2]
      exact ⟨Set.mem_insert_of_mem _ hc.1, Set.mem_insert _ _, hadj⟩
    · rw [h1, h2]
      exact ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ hc.1, hadj.symm⟩
  · have hrc : (σ.H ⊔ SimpleGraph.edge c x).Reachable σ.r c := (h.reach c hc.1).mono le_sup_left
    rintro b (hb | hb)
    · rw [hb]
      exact hrc.trans hcx'.reachable
    · exact (h.reach b hb).mono le_sup_left
  · rintro b (hb | hb)
    · rw [hb]
      by_cases hh : x ∈ σ.hol ∨ x ∈ σ.stay
      · exact Or.inl (h.hole x hh).1
      by_cases hf : Full σ x
      · exact Or.inl hf
      have hno : ∀ p ∈ blk x, p ∉ σ.fil := by
        intro p hp hpf
        obtain ⟨b', hb', hpb⟩ := h.home p hpf
        obtain rfl := blk_unique hp hpb
        exact hb'.elim hx hh
      obtain ⟨m, y, hy⟩ := fillOrdAt c x (σ.al ∩ blk x) hadj
      refine Or.inr ⟨c, m, y, 0, ⟨hcx', hleafx⟩, hc.2, hy, ?_, fun p hp => ?_⟩
      · obtain ⟨p, hp, hpn⟩ := Set.not_subset.1 hf
        obtain ⟨j, hj, -⟩ := (hy.cells p).1 ⟨hp, fun h1 => hpn (Or.inl h1.1)⟩
        exact Nat.lt_of_le_of_lt (Nat.zero_le _) hj
      · exact ⟨fun h1 => absurd h1 (hno p hp), fun ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero _)⟩
    · by_cases hbf : Full σ b
      · exact Or.inl hbf
      · obtain ⟨a, m, y, j, h1, h2, h3, h4, h5⟩ := (h.part b hb).resolve_left hbf
        refine Or.inr ⟨a, m, y, j, ⟨(join_adj hcx).2 (Or.inl h1.1), fun z hz => ?_⟩, h2, h3, h4, h5⟩
        rcases (join_adj hcx).1 hz with h6 | ⟨-, h6⟩ | ⟨-, h6⟩
        · exact h1.2 z h6
        · exact absurd h6 (hne b hb)
        · exact absurd (h6 ▸ hc.2) hbf
  · intro b hb
    obtain ⟨h1, h2⟩ := h.hole b hb
    exact ⟨h1, fun h3 => h2 fun h4 => h3 (Set.mem_insert_of_mem _ h4)⟩
  · rintro a ha b hb (haT | haT) (hbT | hbT) hab
    · exact absurd (haT.trans hbT.symm) hab
    · exact absurd hbT (hhol b hb)
    · exact absurd haT (hhol a ha)
    · exact absurd haT (hhol a ha)

/-- **A leaf without dead modules that is not full leaves the body.** -/
theorem del_ok {σ : St} (h : Ok σ) {w : Cell} (hH : Half σ w 0) :
    Ok ⟨σ.al, σ.fil, σ.hol, σ.stay, σ.T \ {w}, σ.H.deleteIncidenceSet w, σ.r⟩ := by
  obtain ⟨a, m, y, D⟩ := hH
  have hnf := D.not_full
  have hle : σ.H.deleteIncidenceSet w ≤ σ.H := fun u v huv => (SimpleGraph.deleteIncidenceSet_adj.1 huv).1
  have hfw : ∀ b, Full σ b → b ≠ w := fun b hb he => hnf (he ▸ hb)
  have hrw := hfw _ h.rootFull
  have hwno : ∀ p ∈ blk w, p ∉ σ.fil := fun p hp h1 => by
    obtain ⟨i, hi, -⟩ := (D.cont p hp).1 h1
    exact Nat.not_lt_zero _ hi
  have key : ∀ x, Relation.ReflTransGen σ.H.Adj σ.r x →
      (x ≠ w → (σ.H.deleteIncidenceSet w).Reachable σ.r x) ∧
      (x = w → (σ.H.deleteIncidenceSet w).Reachable σ.r a) := by
    intro x hx
    induction hx with
    | refl => exact ⟨fun _ => SimpleGraph.Reachable.refl _, fun h1 => absurd h1 hrw⟩
    | @tail u z _ huz ih =>
      by_cases hz : z = w
      · refine ⟨fun h1 => absurd hz h1, fun _ => ?_⟩
        rw [hz] at huz
        have h1 := D.leaf.2 u huz
        rw [← h1]
        exact ih.1 huz.ne
      · refine ⟨fun _ => ?_, fun h1 => absurd h1 hz⟩
        by_cases hu : u = w
        · rw [hu] at huz
          rw [D.leaf.2 z huz.symm]
          exact ih.2 hu
        · exact (ih.1 hu).trans (SimpleGraph.deleteIncidenceSet_adj.2 ⟨huz, hu, hz⟩ :
            (σ.H.deleteIncidenceSet w).Adj u z).reachable
  have hreach : ∀ b ∈ σ.T, b ≠ w → (σ.H.deleteIncidenceSet w).Reachable σ.r b := fun b hb hbw =>
    (key b ((SimpleGraph.reachable_iff_reflTransGen _ _).1 (h.reach b hb))).1 hbw
  refine
    { fin := h.fin
      dis := h.dis
      conn := h.conn
      alive := h.alive
      home := ?_
      root := ⟨h.root, hrw⟩
      edge := ?_
      reach := fun b hb => hreach b hb.1 hb.2
      acyc := fun v c hc => h.acyc (c.mapLe hle) (hc.mapLe hle)
      rootFull := h.rootFull
      part := ?_
      hole := ?_
      gap := ?_
      att := h.att
      dead := h.dead }
  · intro p hp
    obtain ⟨b, hb, hpb⟩ := h.home p hp
    exact ⟨b, hb.imp_left fun h1 => ⟨h1, fun h2 => hwno p (h2 ▸ hpb) hp⟩, hpb⟩
  · intro u v huv
    obtain ⟨h1, h2, h3⟩ := SimpleGraph.deleteIncidenceSet_adj.1 huv
    obtain ⟨h4, h5, h6⟩ := h.edge u v h1
    exact ⟨⟨h4, h2⟩, ⟨h5, h3⟩, h6⟩
  · intro b hb
    rcases h.part b hb.1 with h1 | ⟨a', m', y', j', h1, h2, h3, h4, h5⟩
    · exact Or.inl h1
    · exact Or.inr ⟨a', m', y', j', ⟨SimpleGraph.deleteIncidenceSet_adj.2 ⟨h1.1, hfw _ h2, hb.2⟩,
        fun z hz => h1.2 z (hle hz)⟩, h2, h3, h4, h5⟩
  · intro b hb
    obtain ⟨h1, h2⟩ := h.hole b hb
    exact ⟨h1, fun h3 => h2 fun h4 => h3 ⟨h4, hfw b h1⟩⟩
  · intro u hu v hv huT hvT hne
    refine (h.gap u hu v hv huT.1 hvT.1 hne).trans ?_
    obtain ⟨p, hp⟩ := ((hreach u huT.1 huT.2).symm.trans (hreach v hvT.1 hvT.2)).exists_walk_length_eq_dist
    have h1 := SimpleGraph.dist_le (p.mapLe hle)
    rw [SimpleGraph.Walk.length_map, hp] at h1
    exact h1

/-! ## A module goes from the leaf to another place -/

/-- Full blocks are linked by full blocks, from every full block. -/
theorem pred_base {σ : St} (h : Ok σ) {x b : Cell} (hx : x ∈ Cores σ) (hb : b ∈ Cores σ) {d : ℕ}
    (hd : σ.H.dist x b = d + 1) : ∃ b' ∈ Cores σ, grid.Adj b' b ∧ σ.H.dist x b' = d := by
  have hre : ∀ z ∈ σ.T, σ.H.Reachable x z := fun z hz => (h.reach x hx.1).symm.trans (h.reach z hz)
  obtain ⟨z, hz, hzd⟩ := dist_pred (hre b hb.1) hd
  have hzT := (h.edge _ _ hz).1
  by_cases hf : Full σ z
  · exact ⟨z, ⟨hzT, hf⟩, (h.edge _ _ hz).2.2, hzd⟩
  · exfalso
    rcases h.part z hzT with h1 | ⟨a, m, y, j, hl, -⟩
    · exact hf h1
    · rcases d with _ | d
      · have h1 := (hre z hzT).dist_eq_zero_iff.1 hzd
        exact hf (h1 ▸ hx.2)
      · obtain ⟨z', h1, h2⟩ := dist_pred (hre z hzT) hzd
        have h3 : z' = b := (hl.2 z' h1).trans (hl.2 b hz.symm).symm
        rw [h3] at h2
        omega

/-- A distance in the tree is less than the number of blocks. -/
theorem dist_card {σ : St} (h : Ok σ) (hT : σ.T.Finite) {x b : Cell} (hx : x ∈ σ.T) (hb : b ∈ σ.T) :
    σ.H.dist x b < σ.T.ncard := by
  have hmem : ∀ v, σ.H.Reachable x v → v ∈ σ.T := by
    intro v hv
    rcases Relation.ReflTransGen.cases_tail ((SimpleGraph.reachable_iff_reflTransGen _ _).1 hv) with
      he | ⟨w, -, hw⟩
    · rw [he]; exact hx
    · exact (h.edge _ _ hw).2.1
  obtain ⟨p, hp, hl⟩ := ((h.reach x hx).symm.trans (h.reach b hb)).exists_path_of_dist
  have h1 : p.support.toFinset.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support]
  have h2 : ((p.support.toFinset : Finset Cell) : Set Cell) ⊆ σ.T := fun v hv =>
    hmem v (p.takeUntil v (List.mem_toFinset.1 (Finset.mem_coe.1 hv))).reachable
  have h3 := Set.ncard_le_ncard h2 hT
  rw [Set.ncard_coe_finset] at h3
  omega

/-- The hole at the spot `p` of the full block `x` walks to the block on which `w` hangs and takes the last
module out of `w`. -/
theorem take {σ : St} (h : Ok σ) {w a : Cell} {j m : ℕ} {y : ℕ → Cell} (D : Dat σ w (j + 1) a m y)
    {x p : Cell} {S : Set Cell} (hx : x ∈ Cores σ) (hp : p ∈ spots x) (hpS : p ∉ S)
    (hth : ∀ b ∈ Cores σ, Thick S b) (htri : ∀ b ∈ Cores σ, tri b ∈ S) (hfou : fou a ∈ S)
    (hw : ∀ q ∈ blk w, (q ∈ S ↔ q ∈ σ.shape)) (hc : ConnectedShape (insert p (S \ {y j}))) {d : ℕ}
    (hd : σ.H.dist x a ≤ d) : ParRun (152 * (d + 1) + 130) S (insert p (S \ {y j})) := by
  have hjm : j < m := (Nat.lt_succ_self j).trans D.lt
  have hz := D.cell hjm
  have hnf := D.not_full
  have haC : a ∈ Cores σ := ⟨(h.edge _ _ D.leaf.1).1, D.full⟩
  have haw : a ≠ w := D.leaf.1.ne
  have hxw : x ≠ w := fun he => hnf (he ▸ hx.2)
  have hzf : y j ≠ fou a := fun he =>
    haw (blk_unique (spot_mem_body (fou_mem_spots a)).1 (he ▸ hz.1.1))
  have hpz : p ≠ y j := fun he => hxw (blk_unique (spot_mem_body hp).1 (he ▸ hz.1.1))
  have hpf : p ≠ fou a := fun he => hpS (he ▸ hfou)
  have hre : ∀ z ∈ σ.T, σ.H.Reachable x z := fun z hz => (h.reach x hx.1).symm.trans (h.reach z hz)
  have r1 := carry (V := Cores σ) (r := x) (δ := σ.H.dist x)
    (fun b hb hd => ((hre b hb.1).dist_eq_zero_iff.1 hd).symm)
    (fun d b hb hd => pred_base h hx hb hd) hth htri hp hpS (σ.H.dist x a) a haC rfl (fou a)
    (fou_mem_spots a) hfou
  have r2 := D.ord.empty haw hjm (S := insert p (S \ {fou a})) (q := fou a)
    (by
      intro q hq
      have h1 : q ≠ p := fun he => hxw (blk_unique (spot_mem_body hp).1 (he ▸ hq))
      have h2 : q ≠ fou a := fun he => haw (blk_unique (spot_mem_body (fou_mem_spots a)).1 (he ▸ hq))
      constructor
      · rintro (h3 | ⟨h3, -⟩)
        · exact absurd h3 h1
        · rcases ((hw q hq).1 h3).1 with h4 | h4
          · exact Or.inl ⟨h4, hq⟩
          · obtain ⟨i, hi, he⟩ := (D.cont q hq).1 h4
            exact Or.inr ⟨i, Nat.lt_succ_iff.1 hi, he⟩
      · intro h3
        refine Or.inr ⟨(hw q hq).2 ⟨?_, no_hole h hnf hq⟩, h2⟩
        rcases h3 with h3 | ⟨i, hi, he⟩
        · exact Or.inl h3.1
        · exact Or.inr ((D.cont q hq).2 ⟨i, Nat.lt_succ_iff.2 hi, he⟩))
    (thick_of (hth a haC) (fou_mem_spots a) fun q hq hqt => Or.inr ⟨hq, hqt⟩) (fou_mem_spots a)
    (by rintro (he | he); exacts [hpf he.symm, he.2 rfl])
  rw [swap_set hfou hzf hpz] at r2
  exact ((r1.mono (Nat.mul_le_mul_left _ (by omega))).parRun).append
    (parRun_back (r2.window (Set.subset_univ _)) hc)

/-- The cost of moving one module out of the leaf. -/
def gk : ℕ := 130 + (152 * (72001 + 1) + 130)

/-- **The leaf `w` gives one module to the block `x`**: into a hole of `x`, or into `x` if it is not full. -/
theorem hit {σ : St} (h : Ok σ) {w : Cell} {j : ℕ} (hH : Half σ w (j + 1))
    (hTf : σ.T.Finite) (hT : σ.T.ncard ≤ 72001) {x : Cell} (hxT : x ∈ σ.T) (hxw : x ≠ w)
    (hst : ∀ b ∈ σ.stay, b ∈ σ.T → b = x) (hx : x ∈ σ.stay ∨ x ∈ σ.hol ∨ ¬ Full σ x) :
    ∃ σ' : St, Ok σ' ∧ Tidy σ' ∧ Go gk σ.shape σ'.shape ∧ σ'.al = σ.al ∧ σ'.r = σ.r ∧ σ'.T = σ.T ∧
      Half σ' w j := by
  obtain ⟨a, m, y, D⟩ := hH
  obtain ⟨L1, L2, L3, L4, L5⟩ := less_ok h D
  have haT : a ∈ σ.T := (h.edge _ _ D.leaf.1).1
  have hth : ∀ b ∈ Cores σ, Thick σ.shape b := fun b hb => thick_shape hb.2
  have htri : ∀ b ∈ Cores σ, tri b ∈ σ.shape := fun b hb => tri_shape hb.2
  have hdist : ∀ c ∈ σ.T, σ.H.dist c a ≤ 72001 := fun c hc => (dist_card h hTf hc haT).le.trans hT
  by_cases hxs : x ∈ σ.stay
  · obtain ⟨P1, P2⟩ := plug_bay L1 (x := x) hxT hxs
    rw [L2] at P2
    have hrun := take h D ⟨hxT, (h.hole x (Or.inr hxs)).1⟩ (bay_mem_spots x)
      (fun h1 => h1.2 (Or.inr ⟨x, hxs, rfl⟩)) hth htri (fou_shape D.full) (fun _ _ => Iff.rfl)
      (P2 ▸ P1.conn) (hdist x hxT)
    refine ⟨_, P1, fun b hb hbT => hb.2 (hst b hb.1 hbT), ⟨_, 0, P2 ▸ hrun, ?_, ?_⟩, rfl, rfl, rfl,
      a, m, y, L3.leaf, L3.full, L3.ord, L3.lt, L3.cont⟩
    · rw [P2]
      exact cnum_swap h.shape_finite (bay_mem_body x)
    · unfold gk
      omega
  have htidy : ∀ b ∈ σ.stay, b ∉ σ.T := fun b hb hbT => hxs (hst b hb hbT ▸ hb)
  by_cases hxh : x ∈ σ.hol
  · obtain ⟨P1, P2⟩ := plug_mid L1 (x := x) hxT hxh
    rw [L2] at P2
    have hrun := take h D ⟨hxT, (h.hole x (Or.inl hxh)).1⟩ (mid_mem_spots x)
      (fun h1 => h1.2 (Or.inl ⟨x, hxh, rfl⟩)) hth htri (fou_shape D.full) (fun _ _ => Iff.rfl)
      (P2 ▸ P1.conn) (hdist x hxT)
    refine ⟨_, P1, htidy, ⟨_, 0, P2 ▸ hrun, ?_, ?_⟩, rfl, rfl, rfl,
      a, m, y, L3.leaf, L3.full, L3.ord, L3.lt, L3.cont⟩
    · rw [P2]
      exact cnum_swap h.shape_finite (mid_mem_body x)
    · unfold gk
      omega
  · have hxf : ¬ Full σ x := (hx.resolve_left hxs).resolve_left hxh
    obtain ⟨j', c, m', y', D'⟩ := half_of_part h hxT hxf
    have hcT : c ∈ σ.T := (h.edge _ _ D'.leaf.1).1
    have hcx : c ≠ x := D'.leaf.1.ne
    have hcw : c ≠ w := fun he => D.not_full (he ▸ D'.full)
    have E := D'.congr (σ' := less σ (y j)) rfl rfl (L4 c) (L5 x hxw)
    obtain ⟨P1, P2, P3, P4⟩ := more_ok L1 E hxT
    rw [L2] at P2
    have hz := D.cell ((Nat.lt_succ_self j).trans D.lt)
    have hz' := D'.cell D'.lt
    have hzz : y' j' ≠ y j := fun he => hxw (blk_unique hz'.1.1 (he ▸ hz.1.1))
    have hcb := (spot_mem_body (cue_mem_spots c)).1
    have hcz : y j ≠ cue c := fun he => hcw (blk_unique hcb (he ▸ hz.1.1))
    have hcz' : cue c ≠ y' j' := fun he => hcx (blk_unique hcb (he ▸ hz'.1.1))
    have hcS : cue c ∈ σ.shape := cue_shape D'.full
    have e := swap_set (S := σ.shape) (t := cue c) (p := y' j') (q := y j) hcS hcz hzz
    have r0 := D'.ord.next j' D'.lt σ.shape (cue c)
      (by
        intro p hp
        constructor
        · rintro ⟨h6 | h6, -⟩
          · exact Or.inl ⟨h6, hp⟩
          · exact Or.inr ((D'.cont p hp).1 h6)
        · intro h6
          refine ⟨?_, no_hole h hxf hp⟩
          rcases h6 with h6 | h6
          · exact Or.inl h6.1
          · exact Or.inr ((D'.cont p hp).2 h6))
      (thick_shape D'.full) (cue_mem_spots c) hcS
    have r1 := take (S := insert (y' j') (σ.shape \ {cue c})) h D ⟨hcT, D'.full⟩ (cue_mem_spots c)
      (by rintro (he | he); exacts [hcz' he, he.2 rfl])
      (fun b hb => thick_of (hth b hb) (cue_mem_spots c) fun q hq hqt => Or.inr ⟨hq, hqt⟩)
      (fun b hb => Or.inr ⟨htri b hb, tri_ne_cue b c⟩)
      (Or.inr ⟨fou_shape D.full, fou_ne_cue a c⟩)
      (by
        intro q hq
        constructor
        · rintro (h1 | h1)
          · rw [h1] at hq
            exact absurd (blk_unique hz'.1.1 hq) hxw
          · exact h1.1
        · exact fun h1 => Or.inr ⟨h1, fun h2 => hcw (blk_unique hcb (h2 ▸ hq))⟩)
      (by rw [e, ← P2]; exact P1.conn) (hdist c hcT)
    rw [e] at r1
    have hD := L3.congr (σ' := more (less σ (y j)) (y' j')) rfl rfl (P3 a) (P4 w (Ne.symm hxw))
    refine ⟨_, P1, htidy, ⟨_, 0, P2 ▸ ((r0.window (Set.subset_univ _)).parRun).append r1, ?_, ?_⟩,
      rfl, rfl, rfl, a, m, y, hD⟩
    · rw [P2]
      exact cnum_swap h.shape_finite hz'.1
    · unfold gk
      omega

/-! ## A place for the next module -/

/-- If all blocks of the body but `w` are full, then a full block has a neighbour outside the body: the
highest one above or the lowest one below. -/
theorem outer {σ : St} (h : Ok σ) {w : Cell} (hall : ∀ u ∈ σ.T, u ≠ w → Full σ u) :
    ∃ c ∈ Cores σ, ∃ x, x ∉ σ.T ∧ grid.Adj c x := by
  by_contra hno
  have hin : ∀ c ∈ Cores σ, ∀ x, grid.Adj c x → x ∈ σ.T := fun c hc x hx => by
    by_contra h1
    exact hno ⟨c, hc, x, h1, hx⟩
  have hne : (Cores σ).Nonempty := ⟨σ.r, h.root, h.rootFull⟩
  obtain ⟨c₁, h1, h2⟩ := Set.exists_max_image (Cores σ) (fun b : Cell => b.2) (cores_finite h) hne
  obtain ⟨c₂, h3, h4⟩ := Set.exists_min_image (Cores σ) (fun b : Cell => b.2) (cores_finite h) hne
  have h5 := hin c₁ h1 (c₁.1, c₁.2 + 1) ⟨(0, 1), mem_unit4_iff.2 (by simp), Prod.ext (by simp) (by simp)⟩
  have h6 := hin c₂ h3 (c₂.1, c₂.2 - 1)
    ⟨(0, -1), mem_unit4_iff.2 (by simp), Prod.ext (by simp) (by simp [sub_eq_add_neg])⟩
  have h7 : ((c₁.1, c₁.2 + 1) : Cell) = w := by
    by_contra h8
    have : c₁.2 + 1 ≤ c₁.2 := h2 _ ⟨h5, hall _ h5 h8⟩
    omega
  have h8 : ((c₂.1, c₂.2 - 1) : Cell) = w := by
    by_contra h9
    have : c₂.2 ≤ c₂.2 - 1 := h4 _ ⟨h6, hall _ h6 h9⟩
    omega
  have h9 : c₁.2 + 1 = c₂.2 - 1 := congrArg Prod.snd (h7.trans h8.symm)
  have h10 : c₂.2 ≤ c₁.2 := h4 c₁ h1
  omega

/-- **A place for the next module of `w`**, or 14400 full blocks. No module moves. -/
theorem seek {w : Cell} {j : ℕ} : ∀ (n : ℕ) (σ : St), 14400 ≤ (Cores σ).ncard + n → Ok σ → Tidy σ →
    (∀ b ∈ σ.hol, b ∉ σ.T) → w ∈ σ.T → Half σ w j → ∃ σ' : St, Ok σ' ∧ σ'.shape = σ.shape ∧ σ'.al = σ.al ∧
      σ'.r = σ.r ∧ w ∈ σ'.T ∧ Half σ' w j ∧
      ((14400 ≤ (Cores σ').ncard ∧ Tidy σ' ∧ ∀ b ∈ σ'.hol, b ∉ σ'.T) ∨
        (σ'.T.ncard ≤ 72001 ∧ ∃ x ∈ σ'.T, x ≠ w ∧ (∀ b ∈ σ'.stay, b ∈ σ'.T → b = x) ∧
          (x ∈ σ'.stay ∨ x ∈ σ'.hol ∨ ¬ Full σ' x))) := by
  intro n
  induction n with
  | zero =>
    intro σ hn h ht hh hw hH
    exact ⟨σ, h, rfl, rfl, rfl, hw, hH, Or.inl ⟨by omega, ht, hh⟩⟩
  | succ n ih =>
    intro σ hn h ht hh hw hH
    by_cases hbig : 14400 ≤ (Cores σ).ncard
    · exact ⟨σ, h, rfl, rfl, rfl, hw, hH, Or.inl ⟨hbig, ht, hh⟩⟩
    have hT := (body_blocks h).2
    by_cases hu : ∃ u ∈ σ.T, u ≠ w ∧ ¬ Full σ u
    · obtain ⟨u, hu1, hu2, hu3⟩ := hu
      exact ⟨σ, h, rfl, rfl, rfl, hw, hH, Or.inr ⟨by omega, u, hu1, hu2,
        fun b hb hbT => absurd hbT (ht b hb), Or.inr (Or.inr hu3)⟩⟩
    obtain ⟨c, hc, x, hx, hadj⟩ := outer h (w := w) fun u h1 h2 => by
      by_contra h3
      exact hu ⟨u, h1, h2, h3⟩
    have hxw : x ≠ w := fun he => hx (he ▸ hw)
    have hcw : c ≠ w := fun he => hH.not_full (he ▸ hc.2)
    have hJ := join_ok h hh hc hadj hx
    have hH' : Half ⟨σ.al, σ.fil, σ.hol, σ.stay, insert x σ.T, σ.H ⊔ SimpleGraph.edge c x, σ.r⟩ w j := by
      obtain ⟨a, m, y, D⟩ := hH
      refine ⟨a, m, y, ⟨(join_adj hadj.ne).2 (Or.inl D.leaf.1), fun z hz => ?_⟩, D.full, D.ord, D.lt, D.cont⟩
      rcases (join_adj hadj.ne).1 hz with h1 | ⟨-, h1⟩ | ⟨-, h1⟩
      · exact D.leaf.2 z h1
      · exact absurd h1.symm hxw
      · exact absurd h1.symm hcw
    by_cases hx' : x ∈ σ.stay ∨ x ∈ σ.hol ∨ ¬ Full σ x
    · refine ⟨_, hJ, rfl, rfl, rfl, Or.inr hw, hH', Or.inr ⟨?_, x, Or.inl rfl, hxw, ?_, hx'⟩⟩
      · have := Set.ncard_insert_le x σ.T
        change (insert x σ.T).ncard ≤ 72001
        omega
      · exact fun b hb hbT => hbT.resolve_right (ht b hb)
    · have hxs : x ∉ σ.stay := fun h1 => hx' (Or.inl h1)
      have hxh : x ∉ σ.hol := fun h1 => hx' (Or.inr (Or.inl h1))
      have hxf : Full σ x := by
        by_contra h1
        exact hx' (Or.inr (Or.inr h1))
      obtain ⟨σ', b1, b2, b3, b4, b5, b6, b7⟩ := ih _ (by
        have h1 : insert x (Cores σ) ⊆
            Cores ⟨σ.al, σ.fil, σ.hol, σ.stay, insert x σ.T, σ.H ⊔ SimpleGraph.edge c x, σ.r⟩ := by
          rintro z (hz | hz)
          · rw [hz]
            exact ⟨Or.inl rfl, hxf⟩
          · exact ⟨Or.inr hz.1, hz.2⟩
        have h2 := Set.ncard_le_ncard h1 (cores_finite hJ)
        rw [Set.ncard_insert_of_notMem (fun h3 => hx h3.1) (cores_finite h)] at h2
        omega) hJ
        (fun b hb hbT => hbT.elim (fun h1 => hxs (h1 ▸ hb)) (ht b hb))
        (fun b hb hbT => hbT.elim (fun h1 => hxh (h1 ▸ hb)) (hh b hb)) (Or.inr hw) hH'
      exact ⟨σ', b1, b2, b3, b4, b5, b6, b7⟩

/-- **The leaf `w` is emptied**, or the body becomes large. -/
theorem drain {w : Cell} : ∀ (j : ℕ) (σ : St), Ok σ → Tidy σ → w ∈ σ.T → Half σ w j → σ.T.ncard ≤ 72001 →
    ∃ σ' : St, Ok σ' ∧ Tidy σ' ∧ Go (j * gk) σ.shape σ'.shape ∧ σ'.al = σ.al ∧ σ'.r = σ.r ∧ w ∈ σ'.T ∧
      ¬ Full σ' w ∧ (Half σ' w 0 ∨ (14400 ≤ (Cores σ').ncard ∧ ∀ b ∈ σ'.hol, b ∉ σ'.T)) := by
  intro j
  induction j with
  | zero =>
    intro σ h ht hw hH _
    exact ⟨σ, h, ht, Go.refl _ _, rfl, rfl, hw, hH.not_full, Or.inl hH⟩
  | succ j ih =>
    intro σ h ht hw hH hT
    have go : ∀ σ₁ σ₂ : St, σ₁.shape = σ.shape → Go gk σ₁.shape σ₂.shape → ∀ σ₃ : St,
        Go (j * gk) σ₂.shape σ₃.shape → Go ((j + 1) * gk) σ.shape σ₃.shape := by
      intro σ₁ σ₂ h1 h2 σ₃ h3
      rw [h1] at h2
      exact (h2.trans h3).mono (le_of_eq (by ring))
    by_cases hh : ∃ x ∈ σ.hol, x ∈ σ.T
    · obtain ⟨x, hx, hxT⟩ := hh
      have hxw : x ≠ w := fun he => hH.not_full (he ▸ (h.hole x (Or.inl hx)).1)
      obtain ⟨σ₂, a1, a2, a3, a4, a5, a6, a7⟩ := hit h hH (body_blocks h).1 hT hxT hxw
        (fun b hb hbT => absurd hbT (ht b hb)) (Or.inr (Or.inl hx))
      obtain ⟨σ₃, b1, b2, b3, b4, b5, b6⟩ := ih σ₂ a1 a2 (a6 ▸ hw) a7 (a6 ▸ hT)
      exact ⟨σ₃, b1, b2, go σ σ₂ rfl a3 σ₃ b3, b4.trans a4, b5.trans a5, b6⟩
    · obtain ⟨σ₁, c1, c2, c3, c4, c5, c6, c7⟩ := seek 14400 σ (by omega) h ht
        (fun b hb hbT => hh ⟨b, hb, hbT⟩) hw hH
      rcases c7 with ⟨d1, d2, d3⟩ | ⟨d1, x, d2, d3, d4, d5⟩
      · exact ⟨σ₁, c1, d2, by rw [c2]; exact Go.refl _ _, c3, c4, c5, c6.not_full, Or.inr ⟨d1, d3⟩⟩
      · obtain ⟨σ₂, a1, a2, a3, a4, a5, a6, a7⟩ := hit c1 c6 (body_blocks c1).1 d1 d2 d3 d4 d5
        obtain ⟨σ₃, b1, b2, b3, b4, b5, b6⟩ := ih σ₂ a1 a2 (a6 ▸ c5) a7 (a6 ▸ d1)
        exact ⟨σ₃, b1, b2, go σ₁ σ₂ c2 a3 σ₃ b3, b4.trans (a4.trans c3), b5.trans (a5.trans c4), b6⟩

/-! ## One step of the head, and the tour -/

/-- **Every step of the head costs `O(1)`**, also when the body is small. -/
theorem step_any {K : ℕ} (hF : FlowAt K) : ∃ K' : ℕ, ∀ (σ : St) (al' : Set Cell) (w : Cell), Ok σ →
    Tidy σ → Mass 4788 σ → Step σ.al σ.r al' w →
      ∃ σ' : St, Ok σ' ∧ Tidy σ' ∧ Go K' σ.shape σ'.shape ∧ σ'.al = al' ∧ σ'.r = w := by
  obtain ⟨c, hc⟩ := fillStmt
  have hc := hc c le_rfl
  obtain ⟨E, hE⟩ : ∃ E, E = 1600 * (c + 152 * (4800 + 1)) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = 1600 * (K + K + K + 130) + (K + K + K + 152) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = 1600 * gk := ⟨_, rfl⟩
  refine ⟨72001 * K + (G + (3 * K + J)) + E, fun σ al' w h ht hm hs => ?_⟩
  obtain ⟨σ₁, a1, a2⟩ := flow_many hF h hm 72001
  have ht1 := a1.tidy ht
  have hm1 := hm.go h a1.go a1.al.le
  have hs1 : Step σ₁.al σ₁.r al' w := by rw [a1.al, a1.r]; exact hs
  by_cases hw : w ∈ σ₁.T
  swap
  · obtain ⟨σ₂, b1, b2, b3, b4, b5⟩ := join_enter hF a1.ok ht1 hm1
      (fun b hb hT => le_trans (by norm_num) (a2 b hb hT)) hs1 hw
    rw [← hJ] at b3
    exact ⟨σ₂, b1, b2, (a1.go.trans b3).mono (by omega), b4, b5⟩
  by_cases hf : Full σ₁ w
  · obtain ⟨σ₂, b1, b2, b3, b4, b5, b6⟩ := a1.ok.reroot hw hf hs1
    refine ⟨σ₂, b1, fun b hb hT => ht1 b (b5 ▸ hb) (b6 ▸ hT), ?_, b3, b4⟩
    rw [b2]
    exact a1.go.mono (by omega)
  have hTb := (body_blocks a1.ok).2
  by_cases hT : σ₁.T.ncard ≤ 72000
  swap
  · obtain ⟨σ₂, b1, b2, b3, b4, b5⟩ := enter_leaf hc a1.ok ht1 (by omega)
      (fun b hb hT => le_trans (by norm_num) (a2 b hb hT)) hs1 hw hf
    rw [← hE] at b3
    exact ⟨σ₂, b1, b2, (a1.go.trans b3).mono (by omega), b4, b5⟩
  obtain ⟨j, hH⟩ := half_of_part a1.ok hw hf
  obtain ⟨σ₂, b1, b2, b3, b4, b5, b6, b7, b8⟩ := drain j σ₁ a1.ok ht1 hw hH (by omega)
  have b3 : Go G σ₁.shape σ₂.shape := b3.mono (by
    rw [hG]
    exact Nat.mul_le_mul_right gk hH.le)
  have hs2 : Step σ₂.al σ₂.r al' w := by rw [b4, b5]; exact hs1
  rcases b8 with h0 | ⟨h1, h2⟩
  · have d1 := del_ok b1 h0
    have hm2 : Mass 4788 σ₂ := hm1.go a1.ok b3 b4.le
    obtain ⟨σ₃, e1, e2⟩ := flow_many hF d1 hm2 3
    have hm3 : Mass 4788 σ₃ := Mass.go (σ := ⟨σ₂.al, σ₂.fil, σ₂.hol, σ₂.stay, σ₂.T \ {w},
      σ₂.H.deleteIncidenceSet w, σ₂.r⟩) hm2 d1 e1.go e1.al.le
    have ht3 : Tidy σ₃ := e1.tidy fun b hb hT => b2 b hb hT.1
    obtain ⟨σ₄, f1, f2, f3, f4, f5⟩ := join_enter hF e1.ok ht3 hm3 e2
      (by rw [e1.al, e1.r]; exact hs2) (fun hw3 => (e1.T hw3).2 rfl)
    rw [← hJ] at f3
    have g1 : Go (3 * K) σ₂.shape σ₃.shape := e1.go
    exact ⟨σ₄, f1, f2, (a1.go.trans (b3.trans (g1.trans f3))).mono (by omega), f4, f5⟩
  · obtain ⟨σ₃, f1, f2, f3, f4, f5⟩ := enter_leaf hc b1 b2 h1 (fun b hb hT => absurd hT (h2 b hb)) hs2 b6 b7
    rw [← hE] at f3
    exact ⟨σ₃, f1, f2, (a1.go.trans (b3.trans f3)).mono (by omega), f4, f5⟩

/-- The head follows the tour until a piece dies. -/
theorem first_death {K : ℕ} (hE : ∀ (σ : St) (al' : Set Cell) (w : Cell), Ok σ → Tidy σ → Mass 4788 σ →
    Step σ.al σ.r al' w → ∃ σ' : St, Ok σ' ∧ Tidy σ' ∧ Go K σ.shape σ'.shape ∧ σ'.al = al' ∧ σ'.r = w)
    {k : ℕ} {al al'' : Set Cell} {r r'' : Cell} (ht : Tour k al r al'' r'') : al'' = ∅ → al ≠ ∅ →
    ∀ σ : St, Ok σ → Tidy σ → Mass 4788 σ → σ.al = al → σ.r = r → ∃ (σ' : St) (T d : ℕ), Ok σ' ∧ Tidy σ' ∧
      σ'.al ⊆ al ∧ σ'.al ≠ al ∧ ParRun T σ.shape σ'.shape ∧ cnum σ'.shape + d ≤ cnum σ.shape ∧
      T ≤ K * k + K * d := by
  induction ht with
  | nil al r => exact fun h1 h2 => absurd h1 h2
  | @cons k al al' al'' r w r'' hs _ ih =>
    intro h1 h2 σ h ht hm ha hr
    subst ha hr
    obtain ⟨σ₁, a1, a0, a2, a3, a4⟩ := hE σ al' w h ht hm hs
    have hm1 := hm.go h a2 (a3 ▸ hs.sub)
    obtain ⟨T₁, d₁, c1, c2, c3⟩ := a2
    by_cases hd : al' = σ.al
    · obtain ⟨σ₂, T₂, d₂, b1, b2, b3, b4, b5, b6, b7⟩ := ih h1 (hd ▸ h2) σ₁ a1 a0 hm1 a3 a4
      refine ⟨σ₂, T₁ + T₂, d₁ + d₂, b1, b2, hd ▸ b3, fun h3 => b4 (h3.trans hd.symm), c1.append b5,
        by omega, ?_⟩
      have e : K * (k + 1) + K * (d₁ + d₂) = (K + K * d₁) + (K * k + K * d₂) := by ring
      omega
    · refine ⟨σ₁, T₁, d₁, a1, a0, a3 ▸ hs.sub, a3 ▸ hd, c1, c2, ?_⟩
      have e : K * (k + 1) = K * k + K := by ring
      omega

end Gro

open Gro

/-- **G**: one more piece dies in `O(n)` steps. -/
theorem growStmt : GrowStmt := by
  rintro ⟨K, hF⟩ N
  obtain ⟨K₁, hE⟩ := step_any hF
  obtain ⟨K₂, hT⟩ := tourStmt
  refine ⟨K₁ * K₂ + K₁, fun σ h ht hm _ hne => ?_⟩
  obtain ⟨k, r', ht1, hk⟩ := hT σ.al σ.r (h.fin.subset Set.subset_union_left) (h.alive.resolve_left hne) h.att
  obtain ⟨σ', T, d, b1, b2, b3, b4, b5, b6, b7⟩ := first_death hE ht1 rfl hne σ h ht hm rfl rfl
  refine ⟨σ', T, b1, b2, b5, b3, b4, ?_⟩
  have c1 : cnum σ.shape ≤ σ.shape.ncard := Set.ncard_le_ncard Set.inter_subset_left h.shape_finite
  have c2 : σ.al.ncard ≤ σ.shape.ncard := by
    unfold Mass at hm
    omega
  have c3 : K₁ * k ≤ K₁ * (K₂ * σ.shape.ncard + K₂) :=
    Nat.mul_le_mul_left _ (hk.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ c2) _))
  have c4 : K₁ * d ≤ K₁ * σ.shape.ncard := Nat.mul_le_mul_left _ (by omega)
  have e : (K₁ * K₂ + K₁) * σ.shape.ncard + (K₁ * K₂ + K₁) =
      K₁ * (K₂ * σ.shape.ncard + K₂) + K₁ * σ.shape.ncard + K₁ := by ring
  omega

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Plan
