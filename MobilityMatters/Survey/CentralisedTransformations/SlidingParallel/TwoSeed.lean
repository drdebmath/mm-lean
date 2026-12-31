module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoSoak
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoPush
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, second design: the first 30 extras of the worm

Hub task #7132: the obligation `SeedStmt` of TwoBirth.lean (hub task #7109) is **true**. **Our own
schedule, not the printed one** of [Michail2019Transformation] Theorem 19 (p. 32). The idea of holes in a
thick body is that of Akitaya, Fekete, Kramer, Molaei, Rieck, Stock, Wallner, *Sliding Squares in Parallel*,
arXiv 2412.05523v2 (Phase I).

**The argument.** One module moves at a time. `U` is the component of `k` in the complement of the rest `R`.

1. *Geodesic* (`exists_geo`): more than `241 ^ 2` extras do not fit within 120 steps from `k`, so `U` holds
   a shortest path `f 0 = k, ..., f 120`.
2. *Corners* (`corner`): if the extras fill `U` around the path, the square of an inner cell `f i` lacks at
   most one cell `d`, the outer corner of a turn; `d` lies outside `R` and `U`.
3. *First full square* (`first_full`): one of `f 1`, `f 2`, `f 3` has no such corner. Otherwise the three
   turns form a staircase, and a wall cell would be alone in `R`.
4. *Repair* (`repair`): if the square of `f i` is full, the missing corner `d` of the square of `f (i + 1)`
   is filled and `f (i + 1)` is emptied instead, in at most 10 moves, whatever is around. A tree with three
   leaves, tested by `PushTree.Tree.check`. Then `d` counts as a module of the rest, `U` stays the same, and
   `Soak.all_reach` fills the squares of the path again (`steps`).
5. *Choice* (`exists_apart`, `conn_sdiff_cores`): among the 117 full cells in a row, 30 agree modulo 2 in both
   coordinates. The code proves only that neither of two chosen cells lies in the `3 x 3` square centred at
   the other (`y ∉ nb x`), not that no `3 x 3` square holds both; that pairwise separation is what the
   shape stays connected without them needs. They
   are the 30 extras; all other modules are the new rest.

**Time.** At most 121 uses of `all_reach` and 120 repairs, so `O(n)` steps with a constant that depends only
on `D`. The modules may leave the cells within `D` steps from `k`. No search program was run beforehand: the
corridors of width one (straight, turn, staircase) were settled by hand, and the proof covers every region.

| Source | Lean name | Status |
|---|---|---|
| Seed of hub task #7109 (own), for [Michail2019Transformation] Thm 19 p. 32 | `seedStmt` : `SeedStmt` | PROVED (no hypothesis beyond those inside `SeedStmt`: `R` and `R ∪ E` connected, `R ∪ E` finite, `R` and `E` disjoint, `k ∈ E` beside `R`, `E ⊆ Lv R k D`, `C ≤ |E|` with `C = 58082`; its premises `PushStmt` and `SoakStmt` are not used) |
| repair of the outer corner of a turn (own) | `repair` | PROVED (hypotheses: the shape is connected, the square of the cell before is full, the square of the turn is full but for the corner) |
| one of three inner cells in a row has no missing corner (own) | `first_full` | PROVED (hypotheses: `R` connected, `U` a region of its complement (`Region`), `f` a shortest path in `U` of length `L ≥ 4` (`Geo`)) |
| all squares along the path are filled (own) | `steps` | PROVED (hypotheses: as for `first_full`; `R` and `E` finite, `E ⊆ U`, `R ∪ E` connected, `f 0` beside `R`, `9 (L + 1) + L ≤ |E|`) |
| `BirthStmt` | `birthStmt_of_two` | PROVED (CONDITIONAL: `WalkStmt`, `DockStmt`) |

No row of the survey is booked.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Birth

open MobilityMatters.Assemble.Matter.Centralised.Parallel
open MobilityMatters.Problems (unit4 rot90)

namespace Seed

open PushTree Soak

/-! ## Taking out a module whose neighbours are linked -/

/-- A module can be taken out if known full cells link its four neighbours. -/
theorem conn_erase {k u v : Cell} (hA : Axes u v) {S : Set Cell} (hS : ConnectedShape S) (hk : k ∈ S)
    {l : List Cell} (hl : Linked l (0, 0) l = true) (hu : ∀ e ∈ units, e ∈ l)
    (hr : ∀ c ∈ l, chart k u v c ∈ S) : ConnectedShape (S \ {k}) := by
  have hR : ∀ c ∈ l, c ≠ (0, 0) → chart k u v c ∈ S \ {k} := fun c hc hne =>
    ⟨hr c hc, fun e => hne (chart_inj (k := k) hA (by rw [chart_zero]; exact e))⟩
  obtain ⟨H, hH, h⟩ := linked_rch hA hR hl
  refine conn_of_rch hH fun p hp => ?_
  rcases rch_or (rch_of_conn hS hk hp.1) with h1 | ⟨b, -, ⟨e', he', rfl⟩, h1⟩
  · exact absurd h1 hp.2
  · obtain ⟨e, he, rfl⟩ := lin_surj hA he'
    exact (h e (hu e (mem_units.2 he))).2.trans h1

theorem axes_std : Axes (1, 0) (0, 1) := ⟨by simp [unit4], Or.inl (by simp [rot90])⟩

/-- A core can be taken out. -/
theorem conn_core {S : Set Cell} (hS : ConnectedShape S) {k : Cell} (hk : nb k ⊆ S) :
    ConnectedShape (S \ {k}) := by
  refine conn_erase axes_std hS (hk (self_mem_nb k)) (l := ring) (by decide) (by decide) fun c hc => hk ?_
  have h : ∀ c ∈ ring, ((0 : ℤ) - 1 ≤ c.1 ∧ c.1 ≤ 0 + 1) ∧ (0 : ℤ) - 1 ≤ c.2 ∧ c.2 ≤ 0 + 1 := by decide
  have h1 := (mem_nb_chart (k := k) axes_std c (0, 0)).2 (h c hc)
  rwa [chart_zero] at h1

/-- Cores of which no one lies in the `3 x 3` square centred at another (pairwise `y ∉ nb x`) can be taken out together. -/
theorem conn_sdiff_cores {S : Set Cell} (hS : ConnectedShape S) (X : Finset Cell) :
    (∀ x ∈ X, nb x ⊆ S) → (∀ x ∈ X, ∀ y ∈ X, x ≠ y → y ∉ nb x) → ConnectedShape (S \ (X : Set Cell)) := by
  classical
  induction X using Finset.induction_on with
  | empty => intro _ _; simpa using hS
  | insert x X hx ih =>
    intro h1 h2
    have h3 := ih (fun y hy => h1 y (Finset.mem_insert_of_mem hy)) fun y hy z hz =>
      h2 y (Finset.mem_insert_of_mem hy) z (Finset.mem_insert_of_mem hz)
    have h4 : nb x ⊆ S \ (X : Set Cell) := fun p hp =>
      ⟨h1 x (Finset.mem_insert_self _ _) hp, fun hpX => by
        have hpX : p ∈ X := hpX
        exact h2 x (Finset.mem_insert_self _ _) p (Finset.mem_insert_of_mem hpX)
          (fun e => hx (e ▸ hpX)) hp⟩
    have h5 := conn_core h3 h4
    have : S \ ((insert x X : Finset Cell) : Set Cell) = (S \ (X : Set Cell)) \ {x} := by
      ext p
      simp only [Finset.coe_insert, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rwa [this]

/-! ## The repair -/

/-- The known full cells: the square of `(-1, 0)` and the square of `(0, 0)` without `(1, 1)`. -/
def fullR : List Cell := [(0, 0), (1, 0), (0, 1), (-1, 1), (-1, 0), (1, -1), (0, -1), (-1, -1), (-2, -1),
  (-2, 0), (-2, 1)]

/-- The case tree of the repair of `(1, 1)`. -/
def treeR : Tree :=
  (.branch (0, 2)
   (.branch (-1, 2)
    (.leaf [⟨(0, 1), (0, -1), (1, 0), false, [(0, 2), (-1, 2), (-1, 1), (-1, 0), (0, 0)]⟩,
        ⟨(0, 0), (1, 0), (0, 1), false, [(1, 0), (1, -1), (0, -1), (-1, -1), (-1, 0)]⟩]
      [])
    (.leaf [⟨(-1, 1), (1, 0), (0, 1), false, [(0, 1), (0, 0), (-1, 0), (-2, 0), (-2, 1)]⟩,
        ⟨(-1, 0), (1, 0), (0, 1), false, [(0, 0), (0, -1), (-1, -1), (-2, -1), (-2, 0)]⟩,
        ⟨(0, 1), (0, -1), (1, 0), false, [(0, 2), (-1, 2), (-1, 1), (-2, 1), (-2, 0), (-2, -1),
          (-1, -1), (0, -1), (0, 0)]⟩,
        ⟨(0, 0), (1, 0), (0, 1), false, [(1, 0), (1, -1), (0, -1)]⟩,
        ⟨(-1, 1), (-1, 0), (0, -1), false, [(-1, 2), (0, 2), (0, 1), (1, 1), (1, 0), (1, -1), (0, -1),
          (-1, -1), (-2, -1), (-2, 0), (-2, 1)]⟩]
      [⟨(-1, 1), (1, 0), (0, 1), false, [(0, 1), (1, 1), (1, 0), (1, -1), (0, -1), (-1, -1), (-1, 0),
          (-2, 0), (-2, 1)]⟩]))
   (.leaf [⟨(0, 1), (0, -1), (1, 0), false, [(-1, 1), (-1, 0), (0, 0)]⟩,
       ⟨(0, 0), (1, 0), (0, 1), false, [(1, 0), (1, -1), (0, -1), (-1, -1), (-1, 0)]⟩]
     []))

theorem treeR_check : treeR.check (1, 1) fullR [(1, 1)] = true := by decide +kernel

/-- **Repair**: the missing corner of the square of `p` is filled and `p` is emptied. -/
theorem repair {p u v : Cell} (hA : Axes u v) {S : Set Cell} (hS : ConnectedShape S)
    (hF : ∀ c ∈ fullR, chart p u v c ∈ S) (hy : chart p u v (1, 1) ∉ S) :
    ∃ T ≤ 10, ParRun T S (insert (chart p u v (1, 1)) (S \ {p})) := by
  have hp : p ∈ S := by
    have := hF (0, 0) (by decide)
    rwa [chart_zero] at this
  have hc : ConnectedShape (S \ {p}) := by
    refine conn_erase hA hS hp
      (l := [(0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1), (1, 0)]) (by decide) (by decide) ?_
    intro c hc
    exact hF c ((by decide : ∀ c ∈ ([(0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1), (1, 0)] :
      List Cell), c ∈ fullR) c hc)
  refine treeR.push hA (Small.conn_insert hc ⟨chart p u v (0, 1), ⟨hF _ (by decide), fun e => ?_⟩,
    lin u v (1, 0), lin_unit hA (by simp [unit4]), ?_⟩) fullR [(1, 1)] treeR_check (by decide)
    (by decide) hF fun c hc => by rw [List.mem_singleton.1 hc]; exact hy
  · have := chart_inj (k := p) hA (c := (0, 1)) (c' := (0, 0)) (by rw [chart_zero]; exact e)
    exact absurd this (by decide)
  · rw [← chart_add]; rfl

/-! ## Regions and corners -/

/-- `U` is a region of the complement of `R`. -/
structure Region (R U : Set Cell) : Prop where
  cn : Cn U
  cl : ∀ p ∈ U, ∀ q, grid.Adj p q → q ∈ R ∨ q ∈ U
  dj : ∀ p ∈ U, p ∉ R

/-- A cell of the square of `p` is `p`, a neighbour, or a corner with a common neighbour. -/
theorem nb_cases {p x : Cell} (hx : x ∈ nb p) :
    x = p ∨ grid.Adj p x ∨ ∃ a, grid.Adj p a ∧ grid.Adj a x := by
  obtain ⟨h1, h2⟩ := hx
  rw [abs_le] at h1 h2
  by_cases e1 : x.1 = p.1
  · by_cases e2 : x.2 = p.2
    · exact Or.inl (Prod.ext e1 e2)
    · right; left; rw [adj_iff]; omega
  · by_cases e2 : x.2 = p.2
    · right; left; rw [adj_iff]; omega
    · refine Or.inr (Or.inr ⟨(x.1, p.2), ?_, ?_⟩) <;> rw [adj_iff] <;> simp only [and_true, true_and] <;> omega

theorem adj_mem_nb {p x : Cell} (h : grid.Adj p x) : x ∈ nb p := by
  rw [adj_iff] at h
  change |x.1 - p.1| ≤ 1 ∧ |x.2 - p.2| ≤ 1
  rw [abs_le, abs_le]
  omega

/-- A corner `x` of the square of `p` that is not next to the neighbour `q` of `p` lies on the other side. -/
theorem corner_side {p q x : Cell} (h1 : grid.Adj p q) (h2 : ¬ grid.Adj q x)
    (hx : (x.1 = p.1 - 1 ∨ x.1 = p.1 + 1) ∧ (x.2 = p.2 - 1 ∨ x.2 = p.2 + 1)) :
    (q.1 = p.1 ∧ x.2 - p.2 = p.2 - q.2) ∨ (q.2 = p.2 ∧ x.1 - p.1 = p.1 - q.1) := by
  by_contra hno
  refine h2 ?_
  rw [adj_iff] at h1 ⊢
  rcases h1 with h1 | h1 | h1 | h1 <;> omega

/-- **Corners**: a cell of the square of `p` outside `R` and `U` is the outer corner of the turn from `q`
over `p` to `q'`. -/
theorem corner {R U : Set Cell} (hU : Region R U) {p q q' x : Cell} (hp : p ∈ U) (hq : q ∈ U)
    (hq' : q' ∈ U) (h1 : grid.Adj p q) (h2 : grid.Adj p q') (hne : q ≠ q') (hx : x ∈ nb p)
    (hxR : x ∉ R) (hxU : x ∉ U) :
    ((q.1 = p.1 ∧ q'.2 = p.2) ∨ (q.2 = p.2 ∧ q'.1 = p.1)) ∧
      x.1 = 3 * p.1 - q.1 - q'.1 ∧ x.2 = 3 * p.2 - q.2 - q'.2 := by
  have hn : ∀ z ∈ U, ¬ grid.Adj z x := fun z hz h => (hU.cl z hz x h).elim hxR hxU
  have hc : (x.1 = p.1 - 1 ∨ x.1 = p.1 + 1) ∧ (x.2 = p.2 - 1 ∨ x.2 = p.2 + 1) := by
    have n0 := hn p hp
    have hxp : ¬ (x.1 = p.1 ∧ x.2 = p.2) := fun h => hxU (Prod.ext h.1 h.2 ▸ hp)
    obtain ⟨h3, h4⟩ := hx
    rw [abs_le] at h3 h4
    rw [adj_iff] at n0
    clear hn h1 h2 hne
    omega
  have m1 := corner_side h1 (hn q hq) hc
  have m2 := corner_side h2 (hn q' hq') hc
  have hne' : ¬ (q.1 = q'.1 ∧ q.2 = q'.2) := fun h => hne (Prod.ext h.1 h.2)
  rw [adj_iff] at h1 h2
  clear hn hx
  rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2 <;> omega

/-- Two turns in a row on a shortest path: the first step is repeated. -/
theorem step_again {a b c d : Cell} (h1 : grid.Adj a b) (h2 : grid.Adj b c) (h3 : grid.Adj c d)
    (t : (a.1 = b.1 ∧ c.2 = b.2) ∨ (a.2 = b.2 ∧ c.1 = b.1))
    (t' : (b.1 = c.1 ∧ d.2 = c.2) ∨ (b.2 = c.2 ∧ d.1 = c.1)) (hn : ¬ grid.Adj a d) :
    d.1 - c.1 = b.1 - a.1 ∧ d.2 - c.2 = b.2 - a.2 := by
  have h2' := adj_iff.1 h2
  rw [adj_iff] at h1 h3
  have key : (d.1 - c.1 = b.1 - a.1 ∧ d.2 - c.2 = b.2 - a.2) ∨
      (d.1 - a.1 = c.1 - b.1 ∧ d.2 - a.2 = c.2 - b.2) := by
    rcases h2' with h2' | h2' | h2' | h2' <;> rcases h1 with h1 | h1 | h1 | h1 <;>
      first
        | (exfalso; omega)
        | (rcases h3 with h3 | h3 | h3 | h3 <;> first | (exfalso; omega) | (left; omega) | (right; omega))
  refine key.resolve_right fun h => hn ?_
  rw [adj_iff]
  rcases h2' with h2' | h2' | h2' | h2'
  · left; omega
  · right; left; omega
  · right; right; left; omega
  · right; right; right; omega

/-- The four neighbours of the wall cell between the cells `b` and `d = b + (b - a) + (c - b)` of a
staircase. -/
theorem wall_nbrs {a b c p w : Cell} (h1 : grid.Adj a b) (h2 : grid.Adj b c)
    (t : (a.1 = b.1 ∧ c.2 = b.2) ∨ (a.2 = b.2 ∧ c.1 = b.1)) (hw : w = (2 * b.1 - a.1, 2 * b.2 - a.2))
    (h : grid.Adj w p) :
    p = b ∨ p = (c.1 + b.1 - a.1, c.2 + b.2 - a.2) ∨ p = (3 * b.1 - a.1 - c.1, 3 * b.2 - a.2 - c.2) ∨
      p = (3 * b.1 - 2 * a.1, 3 * b.2 - 2 * a.2) := by
  subst hw
  rw [adj_iff] at h1 h2 h
  simp only at h
  simp only [Prod.ext_iff]
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
    first
      | (exfalso; omega)
      | (rcases h with h | h | h | h <;>
          first
            | (left; omega)
            | (right; left; omega)
            | (right; right; left; omega)
            | (right; right; right; omega))

/-- A shortest path in `U` of length `L`. -/
structure Geo (U : Set Cell) (f : ℕ → Cell) (L : ℕ) : Prop where
  mem : ∀ i ≤ L, f i ∈ U
  adj : ∀ i < L, grid.Adj (f i) (f (i + 1))
  inj : ∀ i j, i < j → j ≤ L → f i ≠ f j
  far : ∀ i, i + 3 ≤ L → ¬ grid.Adj (f i) (f (i + 3))

/-- **One of the first three inner cells has no missing corner.** -/
theorem first_full {R U : Set Cell} (hR : ConnectedShape R) (hU : Region R U) {f : ℕ → Cell} {L : ℕ}
    (hf : Geo U f L) (hL : 4 ≤ L) : ∃ i, 1 ≤ i ∧ i ≤ 3 ∧ nb (f i) ⊆ R ∪ U := by
  by_contra hno
  have hbad : ∀ i, 1 ≤ i → i ≤ 3 → ∃ x ∈ nb (f i), x ∉ R ∧ x ∉ U := by
    intro i h1 h2
    by_contra h
    refine hno ⟨i, h1, h2, fun x hx => ?_⟩
    by_contra h3
    exact h ⟨x, hx, fun h4 => h3 (Or.inl h4), fun h4 => h3 (Or.inr h4)⟩
  have hc : ∀ i, 1 ≤ i → i ≤ 3 → ∃ x, x ∉ R ∧ x ∉ U ∧
      (((f (i - 1)).1 = (f i).1 ∧ (f (i + 1)).2 = (f i).2) ∨
        ((f (i - 1)).2 = (f i).2 ∧ (f (i + 1)).1 = (f i).1)) ∧
      x.1 = 3 * (f i).1 - (f (i - 1)).1 - (f (i + 1)).1 ∧
      x.2 = 3 * (f i).2 - (f (i - 1)).2 - (f (i + 1)).2 := by
    intro i h1 h2
    obtain ⟨x, hx, hxR, hxU⟩ := hbad i h1 h2
    have ha := hf.adj (i - 1) (by omega)
    rw [Nat.sub_add_cancel h1] at ha
    exact ⟨x, hxR, hxU, corner hU (hf.mem i (by omega)) (hf.mem (i - 1) (by omega))
      (hf.mem (i + 1) (by omega)) ha.symm (hf.adj i (by omega))
      (hf.inj (i - 1) (i + 1) (by omega) (by omega)) hx hxR hxU⟩
  obtain ⟨x, hxR, hxU, tx, x1, x2⟩ := hc 1 le_rfl (by omega)
  obtain ⟨y, -, -, ty, -, -⟩ := hc 2 (by omega) (by omega)
  obtain ⟨z, hzR, -, tz, z1, z2⟩ := hc 3 (by omega) le_rfl
  have a0 := hf.adj 0 (by omega)
  have a1 := hf.adj 1 (by omega)
  have a2 := hf.adj 2 (by omega)
  have a3 := hf.adj 3 (by omega)
  have m1 := hf.mem 1 (by omega)
  have m3 := hf.mem 3 (by omega)
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.zero_add] at tx ty tz x1 x2 z1 z2 a0 a1 a2 a3
  have e1 := step_again a0 a1 a2 tx ty (hf.far 0 (by omega))
  have e2 := step_again a1 a2 a3 ty tz (hf.far 1 (by omega))
  -- the wall cell between `f 1` and `f 3`, and another wall cell
  have hw : ∀ w, grid.Adj (f 1) w → grid.Adj w x → w ∈ R := fun w h1 h2 =>
    (hU.cl _ m1 w h1).resolve_right fun h => (hU.cl w h x h2).elim hxR hxU
  have w1 : (2 * (f 1).1 - (f 0).1, 2 * (f 1).2 - (f 0).2) ∈ R := by
    have b0 := adj_iff.1 a0
    have b1 := adj_iff.1 a1
    clear a0 a1 a2 a3 e1 e2 z1 z2 tz ty tx
    refine hw _ ?_ ?_ <;> rw [adj_iff] <;> simp only
    · clear b1; rcases b0 with b | b | b | b <;> omega
    · clear b0; rcases b1 with b | b | b | b <;> omega
  have w2 : (2 * (f 1).1 - (f 2).1, 2 * (f 1).2 - (f 2).2) ∈ R := by
    have b0 := adj_iff.1 a0
    have b1 := adj_iff.1 a1
    clear a0 a1 a2 a3 e1 e2 z1 z2 tz ty tx
    refine hw _ ?_ ?_ <;> rw [adj_iff] <;> simp only
    · clear b0; rcases b1 with b | b | b | b <;> omega
    · clear b1; rcases b0 with b | b | b | b <;> omega
  rcases Relation.ReflTransGen.cases_head (rch_of_conn hR w1 w2) with h | ⟨c, ⟨h1, -, h2⟩, -⟩
  · have g1 := congrArg Prod.fst h
    have g2 := congrArg Prod.snd h
    simp only at g1 g2
    exact hf.inj 0 2 (by omega) (by omega) (Prod.ext (by omega) (by omega))
  · rcases wall_nbrs a0 a1 tx rfl h1 with h | h | h | h
    · exact hU.dj _ m1 (h ▸ h2)
    · refine hU.dj _ m3 ?_
      rw [show f 3 = c by rw [h]; exact Prod.ext (by simp only; omega) (by simp only; omega)]
      exact h2
    · refine hxR ?_
      rw [show x = c by rw [h]; exact Prod.ext (by simp only; omega) (by simp only; omega)]
      exact h2
    · refine hzR ?_
      rw [show z = c by rw [h]; exact Prod.ext (by simp only; omega) (by simp only; omega)]
      exact h2

/-- Coordinates at a turn: the cell before is `(-1, 0)`, the outer corner is `(1, 1)`. -/
theorem turn_axes {p q q' d : Cell} (h1 : grid.Adj p q) (h2 : grid.Adj p q')
    (k : ((q.1 = p.1 ∧ q'.2 = p.2) ∨ (q.2 = p.2 ∧ q'.1 = p.1)) ∧
      d.1 = 3 * p.1 - q.1 - q'.1 ∧ d.2 = 3 * p.2 - q.2 - q'.2) :
    ∃ u v, Axes u v ∧ d = chart p u v (1, 1) ∧ q = chart p u v (-1, 0) := by
  obtain ⟨k1, k2, k3⟩ := k
  refine ⟨p - q, p - q', ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [adj_iff] at h1
    rw [mem_unit4_iff]
    simp only [Prod.fst_sub, Prod.snd_sub]
    omega
  · rw [adj_iff] at h1 h2
    have : (p.1 - q'.1 = -(p.2 - q.2) ∧ p.2 - q'.2 = p.1 - q.1) ∨
        (p.1 - q'.1 = p.2 - q.2 ∧ p.2 - q'.2 = -(p.1 - q.1)) := by
      rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;> omega
    rcases this with h | h
    · exact Or.inl (Prod.ext (by simpa [rot90] using h.1) (by simpa [rot90] using h.2))
    · exact Or.inr (Prod.ext (by simpa [rot90] using h.1) (by simpa [rot90] using h.2))
  · refine Prod.ext ?_ ?_ <;> simp only [chart, lin, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub] <;> omega
  · refine Prod.ext ?_ ?_ <;> simp only [chart, lin, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub] <;> omega

/-- **The repair at a turn** of a path in the region `U`: the corner `d` is the only missing cell, it is next
to `R`, and it can be filled if `p` is emptied. -/
theorem fix_corner {R U S : Set Cell} (hU : Region R U) {p q q' d : Cell} (hp : p ∈ U) (hq : q ∈ U)
    (hq' : q' ∈ U) (h1 : grid.Adj p q) (h2 : grid.Adj p q') (hne : q ≠ q') (hd : d ∈ nb p)
    (hdR : d ∉ R) (hdU : d ∉ U) (hS : ConnectedShape S) (hdS : d ∉ S) (hk : nb q ⊆ S)
    (hs : ∀ x ∈ nb p, x ∈ R ∪ U → x ∈ S) :
    (∀ x ∈ nb p, x ∉ R → x ∉ U → x = d) ∧ (∃ a ∈ R, grid.Adj a d) ∧
      ∃ T ≤ 10, ParRun T S (insert d (S \ {p})) := by
  have k := corner hU hp hq hq' h1 h2 hne hd hdR hdU
  have hone : ∀ x ∈ nb p, x ∉ R → x ∉ U → x = d := fun x hx hxR hxU => by
    obtain ⟨-, e1, e2⟩ := corner hU hp hq hq' h1 h2 hne hx hxR hxU
    exact Prod.ext (e1.trans k.2.1.symm) (e2.trans k.2.2.symm)
  obtain ⟨u, v, hA, hdc, hqc⟩ := turn_axes h1 h2 k
  have g1 : grid.Adj p (chart p u v (1, 0)) := ⟨lin u v (1, 0), lin_unit hA (by simp [unit4]), rfl⟩
  have g2 : grid.Adj (chart p u v (1, 0)) d := by
    refine ⟨lin u v (0, 1), lin_unit hA (by simp [unit4]), ?_⟩
    rw [← chart_add, hdc, Prod.mk_add_mk, add_zero, zero_add]
  refine ⟨hone, ⟨_, (hU.cl p hp _ g1).resolve_right fun h => (hU.cl _ h d g2).elim hdR hdU, g2⟩, ?_⟩
  have hF : ∀ c ∈ fullR, chart p u v c ∈ S := by
    intro c hc
    have hc' := (by decide : ∀ c ∈ fullR,
      ((-1 - 1 ≤ c.1 ∧ c.1 ≤ -1 + 1) ∧ (0 : ℤ) - 1 ≤ c.2 ∧ c.2 ≤ 0 + 1) ∨
      (((0 : ℤ) - 1 ≤ c.1 ∧ c.1 ≤ 0 + 1) ∧ (0 : ℤ) - 1 ≤ c.2 ∧ c.2 ≤ 0 + 1) ∧ c ≠ (1, 1)) c hc
    rcases hc' with h3 | ⟨h3, h4⟩
    · have h5 := (mem_nb_chart (k := p) hA c (-1, 0)).2 h3
      rw [← hqc] at h5
      exact hk h5
    · have h5 := (mem_nb_chart (k := p) hA c (0, 0)).2 h3
      rw [chart_zero] at h5
      refine hs _ h5 ?_
      by_contra h6
      have h7 := hone _ h5 (fun h => h6 (Or.inl h)) fun h => h6 (Or.inr h)
      exact h4 (chart_inj (k := p) hA (h7.trans hdc))
  have := repair hA hS hF (hdc ▸ hdS)
  rwa [← hdc] at this

/-! ## Filling the squares along the path -/

/-- The cells of `U` in the squares along the path. -/
def Along (U : Set Cell) (f : ℕ → Cell) (L : ℕ) : Set Cell := {x | x ∈ U ∧ ∃ j ≤ L, x ∈ nb (f j)}

theorem along_card (U : Set Cell) (f : ℕ → Cell) (L : ℕ) :
    (Along U f L).Finite ∧ (Along U f L).ncard ≤ (L + 1) * 9 := by
  classical
  have hs : Along U f L ⊆ (((Finset.range (L + 1)).biUnion fun j =>
      Finset.Icc ((f j).1 - 1) ((f j).1 + 1) ×ˢ Finset.Icc ((f j).2 - 1) ((f j).2 + 1) : Finset Cell) :
      Set Cell) := by
    rintro x ⟨-, j, hj, h1, h2⟩
    rw [abs_le] at h1 h2
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.2 (by omega), ?_⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    omega
  refine ⟨(Finset.finite_toSet _).subset hs, (Set.ncard_le_ncard hs (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset]
  refine (Finset.card_biUnion_le_card_mul _ _ 9 fun j _ => ?_).trans (by rw [Finset.card_range])
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc,
    show ((f j).1 + 1 + 1 - ((f j).1 - 1)).toNat = 3 by omega,
    show ((f j).2 + 1 + 1 - ((f j).2 - 1)).toNat = 3 by omega]

theorem along_conn {R U : Set Cell} (hR : ConnectedShape R) (hU : Region R U) {f : ℕ → Cell} {L : ℕ}
    (hf : Geo U f L) (h0 : ∃ q ∈ R, grid.Adj q (f 0)) : ConnectedShape (R ∪ Along U f L) := by
  obtain ⟨q, hq, hq0⟩ := h0
  have hin : ∀ j ≤ L, f j ∈ R ∪ Along U f L := fun j hj => Or.inr ⟨hf.mem j hj, j, hj, self_mem_nb _⟩
  have hp : ∀ j ≤ L, Rch (R ∪ Along U f L) q (f j) := by
    intro j
    induction j with
    | zero => exact fun h => Relation.ReflTransGen.single ⟨hq0, Or.inl hq, hin 0 h⟩
    | succ j ih =>
      exact fun h => (ih (by omega)).tail ⟨hf.adj j (by omega), hin j (by omega), hin _ h⟩
  have hRr : ∀ a ∈ R, Rch (R ∪ Along U f L) q a := fun a ha =>
    rch_mono Set.subset_union_left (rch_of_conn hR hq ha)
  refine conn_of_rch (Or.inl hq) ?_
  rintro x (hx | ⟨hxU, j, hj, hx⟩)
  · exact hRr x hx
  have hxA : x ∈ R ∪ Along U f L := Or.inr ⟨hxU, j, hj, hx⟩
  rcases nb_cases hx with rfl | h | ⟨a, h1, h2⟩
  · exact hp j hj
  · exact (hp j hj).tail ⟨h, hin j hj, hxA⟩
  · rcases hU.cl _ (hf.mem j hj) a h1 with ha | ha
    · exact (hRr a ha).tail ⟨h2, Or.inl ha, hxA⟩
    · have haA : a ∈ R ∪ Along U f L := Or.inr ⟨ha, j, hj, adj_mem_nb h1⟩
      exact ((hp j hj).tail ⟨h1, hin j hj, haA⟩).tail ⟨h2, haA, hxA⟩

/-- A path from `P` to a cell outside `P` leaves `P`. -/
theorem exists_exit {V P : Set Cell} {r e : Cell} (h : Rch V r e) (hr : r ∈ P) (he : e ∉ P) :
    ∃ w ∈ P, ∃ w' ∈ V, w' ∉ P ∧ grid.Adj w w' := by
  by_contra hno
  refine he ?_
  induction h with
  | refl => exact hr
  | @tail w w' _ hl ih =>
    by_contra h2
    exact h2 (by_contra fun h3 => hno ⟨w, by_contra fun h4 => h4 (ih h4), w', hl.2.2, h3, hl.1⟩)

/-- A connected filling `A` can be enlarged by cells of `E` to any size up to that of `E`. -/
theorem exists_enlarged {R A E : Set Cell} (hR : ConnectedShape R) (hA : ConnectedShape (R ∪ A))
    (hAf : A.Finite) (hE : ConnectedShape (R ∪ E)) (hd : ∀ e ∈ E, e ∉ R) (i : ℕ) :
    A.ncard + i ≤ E.ncard →
    ∃ G : Set Cell, A ⊆ G ∧ G ⊆ A ∪ E ∧ G.Finite ∧ G.ncard = A.ncard + i ∧ ConnectedShape (R ∪ G) := by
  induction i with
  | zero => exact fun _ => ⟨A, subset_rfl, Set.subset_union_left, hAf, rfl, hA⟩
  | succ i ih =>
    intro hi
    obtain ⟨G, h1, h2, h3, h4, h5⟩ := ih (by omega)
    have hs : ¬ E ⊆ G := fun hs => by
      have := Set.ncard_le_ncard hs h3
      omega
    obtain ⟨e, he, heG⟩ := Set.not_subset.1 hs
    obtain ⟨r, hr⟩ := conn_nonempty hR
    obtain ⟨w, hw, x, hx, h6, h7⟩ := exists_exit (P := R ∪ G)
      (rch_of_conn hE (Or.inl hr) (Or.inr he)) (Or.inl hr) fun h => h.elim (hd e he) heG
    have hxG : x ∉ G := fun h => h6 (Or.inr h)
    refine ⟨insert x G, h1.trans (Set.subset_insert _ _), ?_, h3.insert x, ?_, ?_⟩
    · rintro p (rfl | hp)
      · exact Or.inr (hx.resolve_left fun h => h6 (Or.inl h))
      · exact h2 hp
    · rw [Set.ncard_insert_of_notMem hxG h3]; omega
    · rw [Set.union_insert]
      exact Small.conn_insert h5 ⟨w, hw, h7⟩

/-- The extras fill all squares along the path. -/
theorem refill {R U E : Set Cell} (hRf : R.Finite) (hR : ConnectedShape R) (hU : Region R U)
    {f : ℕ → Cell} {L : ℕ} (hf : Geo U f L) (h0 : ∃ q ∈ R, grid.Adj q (f 0)) (hE : E ⊆ U)
    (hEf : E.Finite) (hc : ConnectedShape (R ∪ E)) (hbig : (L + 1) * 9 ≤ E.ncard) :
    ∃ T ≤ 2 ^ (E.ncard + 2) * (8 * (R.ncard + E.ncard)), ∃ G : Set Cell, ParRun T (R ∪ E) (R ∪ G) ∧
      Along U f L ⊆ G ∧ G ⊆ U ∧ G.Finite ∧ G.ncard = E.ncard ∧ ConnectedShape (R ∪ G) := by
  obtain ⟨h1, h2⟩ := along_card U f L
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (h2.trans hbig)
  obtain ⟨G, g1, g2, g3, g4, g5⟩ := exists_enlarged hR (along_conn hR hU hf h0) h1 hc
    (fun e he => hU.dj e (hE he)) i hi.symm.le
  have hGU : G ⊆ U := g2.trans (Set.union_subset (fun x hx => hx.1) hE)
  obtain ⟨T, hT, hr⟩ := all_reach E.ncard R U E G hRf hR hU.cn hU.cl hU.dj hE hEf rfl hc hGU g3
    (g4.trans hi.symm) g5 rfl
  exact ⟨T, hT, G, hr, g1, hGU, g3, g4.trans hi.symm, g5⟩

/-- The state after `i` repairs: rest `R'`, extras `E'`; no corner is missing at `f i₀, ..., f (i₀ + i)`. -/
structure St (S₀ R U : Set Cell) (f : ℕ → Cell) (i₀ m N B i T : ℕ) (R' E' : Set Cell) : Prop where
  run : ParRun T S₀ (R' ∪ E')
  time : T ≤ i * (B + 10)
  sub : R ⊆ R'
  fin : R'.Finite
  conn : ConnectedShape R'
  dj : ∀ p ∈ U, p ∉ R'
  eu : E' ⊆ U
  ef : E'.Finite
  ec : ConnectedShape (R' ∪ E')
  em : E'.ncard ≤ m
  el : m ≤ E'.ncard + i
  en : R'.ncard + E'.ncard = N
  full : ∀ j, i₀ ≤ j → j ≤ i₀ + i → nb (f j) ⊆ R' ∪ U

theorem St.region {S₀ R U R' E' : Set Cell} {f : ℕ → Cell} {i₀ m N B i T : ℕ}
    (h : St S₀ R U f i₀ m N B i T R' E') (hU : Region R U) : Region R' U :=
  ⟨hU.cn, fun p hp q hq => (hU.cl p hp q hq).imp (fun h1 => h.sub h1) id, h.dj⟩

theorem time_le {a m b N : ℕ} (h : a ≤ m) (hb : b = N) :
    2 ^ (a + 2) * (8 * b) ≤ 2 ^ (m + 2) * (8 * N) := by
  rw [hb]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

/-- **One more square**: the next corner is repaired if it is missing. -/
theorem St.next {S₀ R U R' E' : Set Cell} {f : ℕ → Cell} {i₀ m N i T L : ℕ}
    (h : St S₀ R U f i₀ m N (2 ^ (m + 2) * (8 * N)) i T R' E') (hU : Region R U) (hf : Geo U f L)
    (h0 : ∃ q ∈ R, grid.Adj q (f 0)) (hi₀ : 1 ≤ i₀) (hi : i₀ + i + 2 ≤ L) (hbig : (L + 1) * 9 + L ≤ m) :
    ∃ T R' E', St S₀ R U f i₀ m N (2 ^ (m + 2) * (8 * N)) (i + 1) T R' E' := by
  have hU' := h.region hU
  obtain ⟨B, hB⟩ : ∃ B, B = 2 ^ (m + 2) * (8 * N) := ⟨_, rfl⟩
  have ht := h.time
  have hs : (i + 1) * (B + 10) = i * (B + 10) + (B + 10) := by ring
  by_cases hgood : nb (f (i₀ + i + 1)) ⊆ R' ∪ U
  · refine ⟨T, R', E', h.run, ?_, h.sub, h.fin, h.conn, h.dj, h.eu, h.ef, h.ec, h.em, ?_, h.en, ?_⟩
    · rw [← hB] at ht ⊢; omega
    · have := h.el; omega
    · intro j h1 h2
      by_cases hj : j = i₀ + i + 1
      · rw [hj]; exact hgood
      · exact h.full j h1 (by omega)
  obtain ⟨d, hd, hdn⟩ := Set.not_subset.1 hgood
  have hdR : d ∉ R' := fun h1 => hdn (Or.inl h1)
  have hdU : d ∉ U := fun h1 => hdn (Or.inr h1)
  have el := h.el
  obtain ⟨T₁, hT₁, G, r1, g1, g2, g3, g4, g5⟩ := refill h.fin h.conn hU' hf
    (h0.imp fun q hq => ⟨h.sub hq.1, hq.2⟩) h.eu h.ef h.ec (by omega)
  replace hT₁ := hT₁.trans (time_le h.em h.en)
  have hsq : ∀ j ≤ L, ∀ x ∈ nb (f j), x ∈ R' ∪ U → x ∈ R' ∪ G := fun j hj x hx h1 =>
    h1.imp id fun h2 => g1 ⟨h2, j, hj, hx⟩
  have hdG : d ∉ R' ∪ G := fun h1 => h1.elim hdR fun h2 => hdU (g2 h2)
  obtain ⟨hone, hda, T₂, hT₂, r2⟩ := fix_corner hU' (hf.mem (i₀ + i + 1) (by omega))
    (hf.mem (i₀ + i) (by omega)) (hf.mem (i₀ + i + 1 + 1) (by omega)) (hf.adj (i₀ + i) (by omega)).symm
    (hf.adj (i₀ + i + 1) (by omega)) (hf.inj _ _ (by omega) (by omega)) hd hdR hdU g5 hdG
    (fun x hx => hsq _ (by omega) x hx (h.full _ (by omega) (by omega) hx)) (hsq _ (by omega))
  have hpU := hf.mem (i₀ + i + 1) (by omega)
  obtain ⟨p, hp⟩ : ∃ p, p = f (i₀ + i + 1) := ⟨_, rfl⟩
  rw [← hp] at hone r2 hpU
  have hpG : p ∈ G := g1 ⟨hpU, i₀ + i + 1, by omega, hp ▸ self_mem_nb _⟩
  have hpR : p ∉ R' := h.dj p hpU
  have hS : insert d ((R' ∪ G) \ {p}) = insert d R' ∪ (G \ {p}) := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · tauto
    · rintro ((h1 | h1) | h1)
      · exact Or.inl h1
      · exact Or.inr ⟨Or.inl h1, fun e => hpR (e ▸ h1)⟩
      · exact Or.inr ⟨Or.inr h1.1, h1.2⟩
  rw [hS] at r2
  have hfS : (R' ∪ G).Finite := h.fin.union g3
  have hn1 := Set.ncard_sdiff_singleton_add_one hpG g3
  have hn2 := Set.ncard_insert_of_notMem hdR h.fin
  have em := h.em
  have en := h.en
  refine ⟨T + T₁ + T₂, insert d R', G \ {p}, (h.run.append r1).append r2, ?_,
    h.sub.trans (Set.subset_insert _ _), h.fin.insert d, Small.conn_insert h.conn hda, ?_,
    Set.sdiff_subset.trans g2, g3.subset Set.sdiff_subset, (ParRun.keep r2 g5 hfS).2.2, by omega,
    by omega, by omega, ?_⟩
  · rw [← hB] at ht hT₁ ⊢; omega
  · rintro x hx (rfl | h1)
    · exact hdU hx
    · exact h.dj x hx h1
  · intro j h1 h2 x hx
    by_cases hj : j = i₀ + i + 1
    · by_contra h4
      have h5 : x ∉ R' := fun h6 => h4 (Or.inl (Or.inr h6))
      have h6 : x ∉ U := fun h6 => h4 (Or.inr h6)
      rw [hj, ← hp] at hx
      exact h4 (Or.inl (Or.inl (hone x hx h5 h6)))
    · exact (h.full j h1 (by omega) hx).imp Or.inr id

/-- **All squares along the path are filled**, from one of `f 1`, `f 2`, `f 3` on. -/
theorem steps {R U E : Set Cell} (hRf : R.Finite) (hR : ConnectedShape R) (hU : Region R U)
    {f : ℕ → Cell} {L : ℕ} (hf : Geo U f L) (h0 : ∃ q ∈ R, grid.Adj q (f 0)) (hE : E ⊆ U)
    (hEf : E.Finite) (hc : ConnectedShape (R ∪ E)) (hL : 4 ≤ L) (hbig : (L + 1) * 9 + L ≤ E.ncard) :
    ∃ T ≤ (L + 1) * (2 ^ (E.ncard + 2) * (8 * (R.ncard + E.ncard)) + 10), ∃ S : Set Cell,
      ParRun T (R ∪ E) S ∧ ∃ i₀, 1 ≤ i₀ ∧ i₀ ≤ 3 ∧ ∀ j, i₀ ≤ j → j + 1 ≤ L → nb (f j) ⊆ S := by
  obtain ⟨i₀, h1, h2, h3⟩ := first_full hR hU hf hL
  obtain ⟨B, hB⟩ : ∃ B, B = 2 ^ (E.ncard + 2) * (8 * (R.ncard + E.ncard)) := ⟨_, rfl⟩
  have key : ∀ i, i₀ + i + 1 ≤ L → ∃ T R' E', St (R ∪ E) R U f i₀ E.ncard (R.ncard + E.ncard)
      (2 ^ (E.ncard + 2) * (8 * (R.ncard + E.ncard))) i T R' E' := by
    intro i
    induction i with
    | zero =>
      refine fun _ => ⟨0, R, E, ParRun.nil _, Nat.zero_le _, subset_rfl, hRf, hR, hU.dj, hE, hEf, hc,
        le_rfl, le_rfl, rfl, fun j h4 h5 => ?_⟩
      rw [show j = i₀ by omega]
      exact h3
    | succ i ih =>
      intro hi
      obtain ⟨T, R', E', h⟩ := ih (by omega)
      exact h.next hU hf h0 h1 (by omega) hbig
  obtain ⟨i, hi⟩ : ∃ i, i₀ + i + 1 = L := ⟨L - 1 - i₀, by omega⟩
  obtain ⟨T, R', E', h⟩ := key i hi.le
  have el := h.el
  obtain ⟨T₁, hT₁, G, r1, g1, -, -, -, -⟩ := refill h.fin h.conn (h.region hU) hf
    (h0.imp fun q hq => ⟨h.sub hq.1, hq.2⟩) h.eu h.ef h.ec (by omega)
  replace hT₁ := hT₁.trans (time_le h.em h.en)
  refine ⟨T + T₁, ?_, _, h.run.append r1, i₀, h1, h2, fun j h4 h5 x hx => ?_⟩
  · have ht := h.time
    rw [← hB] at ht hT₁ ⊢
    have h6 : (i + 1) * (B + 10) ≤ (L + 1) * (B + 10) := Nat.mul_le_mul_right _ (by omega)
    have h7 : (i + 1) * (B + 10) = i * (B + 10) + (B + 10) := by ring
    omega
  · exact (h.full j h4 (by omega) hx).imp id fun h6 => g1 ⟨h6, j, by omega, hx⟩

/-! ## The geodesic -/

/-- `x` is reached in exactly `d` steps. -/
def At (R : Set Cell) (k : Cell) (d : ℕ) (x : Cell) : Prop := x ∈ Lv R k d ∧ ∀ d' < d, x ∉ Lv R k d'

/-- A shortest path to a cell. -/
theorem exists_geo {R : Set Cell} {k : Cell} (d : ℕ) : ∀ x, At R k d x →
    ∃ f : ℕ → Cell, f d = x ∧ (∀ i ≤ d, At R k i (f i)) ∧ ∀ i < d, grid.Adj (f i) (f (i + 1)) := by
  induction d with
  | zero =>
    intro x hx
    refine ⟨fun _ => x, rfl, fun i hi => ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    rw [Nat.le_zero.1 hi]; exact hx
  | succ d ih =>
    intro x hx
    obtain ⟨hxR, y, hy, hyx⟩ := hx.1.resolve_left (hx.2 d (Nat.lt_succ_self d))
    obtain ⟨g, g0, g1, g2⟩ := ih y
      ⟨hy, fun d' hd' h => hx.2 (d' + 1) (by omega) (Or.inr ⟨hxR, y, h, hyx⟩)⟩
    refine ⟨fun i => if i ≤ d then g i else x, ite_eq_right (by omega), fun i hi => ?_, fun i hi => ?_⟩
    · by_cases h : i ≤ d
      · simp only [ite_eq_left h]; exact g1 i h
      · simp only [ite_eq_right h]
        rw [show i = d + 1 by omega]; exact hx
    · by_cases h : i + 1 ≤ d
      · simp only [ite_eq_left h, ite_eq_left (show i ≤ d by omega)]; exact g2 i (by omega)
      · obtain rfl : i = d := by omega
        simp only [ite_eq_right h, ite_eq_left le_rfl, g0]; exact hyx

/-- Thirty cells, no one lying in the `3 x 3` square centred at another. -/
theorem exists_apart {f : ℕ → Cell} {i₀ L : ℕ} (hinj : ∀ i j, i < j → j ≤ L → f i ≠ f j)
    (hL : i₀ + 117 ≤ L) : ∃ X : Finset Cell, X.card = 30 ∧ (∀ x ∈ X, ∃ j, i₀ ≤ j ∧ j < i₀ + 117 ∧ f j = x) ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → y ∉ nb x := by
  classical
  have h1 : ∀ j ∈ Finset.Ico i₀ (i₀ + 117), ((f j).1 % 2, (f j).2 % 2) ∈
      (Finset.Icc 0 1 ×ˢ Finset.Icc 0 1 : Finset (ℤ × ℤ)) := by
    intro j _
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    simp only
    omega
  have h2 : (Finset.Icc 0 1 ×ˢ Finset.Icc 0 1 : Finset (ℤ × ℤ)).card * 29 <
      (Finset.Ico i₀ (i₀ + 117)).card := by
    rw [Finset.card_product, Int.card_Icc, Nat.card_Ico]
    simp
  obtain ⟨c, -, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to h1 h2
  have hinj' : Set.InjOn f ({j ∈ Finset.Ico i₀ (i₀ + 117) | ((f j).1 % 2, (f j).2 % 2) = c} : Finset ℕ) := by
    intro i hi j hj he
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hinj i j h (by omega) he
    · exact hinj j i h (by omega) he.symm
  obtain ⟨X, hX, hX30⟩ := Finset.exists_subset_card_eq
    (show 30 ≤ (({j ∈ Finset.Ico i₀ (i₀ + 117) | ((f j).1 % 2, (f j).2 % 2) = c} : Finset ℕ).image f).card by
      rw [Finset.card_image_of_injOn hinj']; omega)
  have hmem : ∀ x ∈ X, (∃ j, i₀ ≤ j ∧ j < i₀ + 117 ∧ f j = x) ∧ x.1 % 2 = c.1 ∧ x.2 % 2 = c.2 := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (hX hx)
    rw [Finset.mem_filter, Finset.mem_Ico] at hj
    exact ⟨⟨j, hj.1.1, hj.1.2, rfl⟩, congrArg Prod.fst hj.2, congrArg Prod.snd hj.2⟩
  refine ⟨X, hX30, fun x hx => (hmem x hx).1, fun x hx y hy hne h => hne ?_⟩
  obtain ⟨-, a1, a2⟩ := hmem x hx
  obtain ⟨-, b1, b2⟩ := hmem y hy
  obtain ⟨h3, h4⟩ := h
  rw [abs_le] at h3 h4
  exact Prod.ext (by omega) (by omega)

/-- The region of `k` in the complement of `R`. -/
theorem exists_region {R : Set Cell} {k : Cell} (hk : k ∉ R) :
    ∃ U : Set Cell, Region R U ∧ ∀ d, Lv R k d ⊆ U := by
  obtain ⟨U, hU⟩ : ∃ U : Set Cell, U = {v | Rch Rᶜ k v} := ⟨_, rfl⟩
  have hUR : ∀ p ∈ U, p ∉ R := fun p hp => by
    rw [hU] at hp
    exact rch_mem (A := Rᶜ) hk hp
  have hcl : ∀ p ∈ U, ∀ q, grid.Adj p q → q ∈ R ∨ q ∈ U := by
    intro p hp q hpq
    by_cases hq : q ∈ R
    · exact Or.inl hq
    · right
      have hpR := hUR p hp
      rw [hU] at hp ⊢
      exact Relation.ReflTransGen.tail hp ⟨hpq, hpR, hq⟩
  refine ⟨U, ⟨by rw [hU]; exact conn_cn (conn_part k), hcl, hUR⟩, fun d => ?_⟩
  induction d with
  | zero =>
    intro p hp
    rw [show p = k from hp, hU]
    exact Relation.ReflTransGen.refl
  | succ d ih =>
    rintro p (hp | ⟨hpR, q, hq, hqp⟩)
    · exact ih hp
    · exact (hcl q (ih hq) p hqp).resolve_left hpR

end Seed

open Seed in
/-- **The obligation Seed** of the birth, exactly as named in TwoBirth.lean. -/
theorem seedStmt : SeedStmt := by
  classical
  refine fun _ _ => ⟨58082, by omega, fun D => ⟨121 * (2 ^ ((2 * D + 1) ^ 2 + 2) * 8) + 1210, ?_⟩⟩
  intro R E k hR hc hf hdis hk hkR hED hE
  have hRf : R.Finite := hf.subset Set.subset_union_left
  have hEf : E.Finite := hf.subset Set.subset_union_right
  have hEn := (Set.ncard_le_ncard hED (Soak.lv_finite D)).trans (Soak.lv_ncard D)
  obtain ⟨U, hU, hLU⟩ := exists_region (R := R) (k := k) fun h => Set.disjoint_left.1 hdis h hk
  -- a cell of `E` beyond level 120
  obtain ⟨e, he, heL⟩ : ∃ e ∈ E, e ∉ Lv R k 120 := by
    by_contra hno
    have h1 : E ⊆ Lv R k 120 := fun e he => by_contra fun h => hno ⟨e, he, h⟩
    have h2 := (Set.ncard_le_ncard h1 (Soak.lv_finite 120)).trans (Soak.lv_ncard 120)
    omega
  have hex : ∃ d, e ∈ Lv R k d := ⟨D, hED he⟩
  obtain ⟨f, -, f1, f2⟩ := exists_geo (Nat.find hex) e ⟨Nat.find_spec hex, fun d' h => Nat.find_min hex h⟩
  have hd : 120 < Nat.find hex := by
    by_contra h
    exact heL (lv_mono (by omega) (Nat.find_spec hex))
  have hgeo : Geo U f 120 := by
    refine ⟨fun i hi => hLU i (f1 i (by omega)).1, fun i hi => f2 i (by omega), ?_, ?_⟩
    · intro i j hij hj h
      exact (f1 j (by omega)).2 i hij (h ▸ (f1 i (by omega)).1)
    · intro i hi h
      have h3 := f1 (i + 3) (by omega)
      exact h3.2 (i + 1) (by omega)
        (Or.inr ⟨hU.dj _ (hLU _ h3.1), f i, (f1 i (by omega)).1, h⟩)
  have hf0 : f 0 = k := (f1 0 (Nat.zero_le _)).1
  obtain ⟨T, hT, S, hr, i₀, h1, h2, h3⟩ := steps hRf hR hU hgeo (hf0.symm ▸ hkR) (hED.trans (hLU D)) hEf hc
    (by omega) (by omega)
  obtain ⟨-, hSf, hS⟩ := ParRun.keep hr hc hf
  obtain ⟨X, x1, x2, x3⟩ := exists_apart (i₀ := i₀) hgeo.inj (by omega)
  have hXf : ∀ x ∈ X, nb x ⊆ S := by
    intro x hx
    obtain ⟨j, a, b, rfl⟩ := x2 x hx
    exact h3 j a (by omega)
  have hXS : (X : Set Cell) ⊆ S := fun x hx => hXf x hx (self_mem_nb x)
  have hSX : S \ (S \ (X : Set Cell)) = X := by
    rw [Set.sdiff_sdiff_right_self]
    exact Set.inter_eq_right.2 hXS
  refine ⟨T, S, S \ (X : Set Cell), f i₀, hr, ⟨hS, conn_sdiff_cores hS X hXf x3, Set.sdiff_subset, ?_,
    {x | ∃ j, i₀ ≤ j ∧ j < i₀ + 117 ∧ f j = x}, ?_, ⟨i₀, le_rfl, by omega, rfl⟩, ?_, ?_⟩, hT.trans ?_⟩
  · rw [hSX, Set.ncard_coe_finset, x1]
  · refine conn_of_rch (u := f i₀) ⟨i₀, le_rfl, by omega, rfl⟩ ?_
    have key : ∀ i < 117, Rch {x | ∃ j, i₀ ≤ j ∧ j < i₀ + 117 ∧ f j = x} (f i₀) (f (i₀ + i)) := by
      intro i
      induction i with
      | zero => exact fun _ => Relation.ReflTransGen.refl
      | succ i ih =>
        exact fun hi => (ih (by omega)).tail ⟨hgeo.adj (i₀ + i) (by omega),
          ⟨i₀ + i, by omega, by omega, rfl⟩, ⟨i₀ + (i + 1), by omega, by omega, rfl⟩⟩
    rintro x ⟨j, a, b, rfl⟩
    have := key (j - i₀) (by omega)
    rwa [show i₀ + (j - i₀) = j by omega] at this
  · rintro x ⟨j, a, b, rfl⟩
    exact h3 j a (by omega)
  · intro p hp
    rw [hSX] at hp
    exact ⟨p, x2 p hp, p, Or.inl rfl, self_mem_nb p⟩
  · rw [← Set.ncard_union_eq hdis hRf hEf]
    have h4 : 2 ^ (E.ncard + 2) ≤ 2 ^ ((2 * D + 1) ^ 2 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    calc (120 + 1) * (2 ^ (E.ncard + 2) * (8 * (R ∪ E).ncard) + 10)
        ≤ (120 + 1) * (2 ^ ((2 * D + 1) ^ 2 + 2) * (8 * (R ∪ E).ncard) + 10) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ h4) _)
      _ = 121 * (2 ^ ((2 * D + 1) ^ 2 + 2) * 8) * (R ∪ E).ncard + 1210 := by ring
      _ ≤ _ := by
        rw [Nat.add_mul]
        omega

/-- The obligation B of the second design with Push, Soak and Seed proved: Walk and Dock are left. -/
theorem birthStmt_of_two (hW : WalkStmt) (hD : DockStmt) : BirthStmt :=
  birthStmt_of_four pushStmt seedStmt hW hD

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Birth
