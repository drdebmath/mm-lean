module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoPlan

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, second design: the tour of the head

Hub task #7130, obligation **T** (`TourStmt`) of the plan in TwoPlan.lean (#7110), for the second design
of `compact_skyline` (#1765). **Our own schedule, not the printed one** of [Michail2019Transformation]
Theorem 19 (p. 32). The idea of holes in a thick body is that of Akitaya, Fekete, Kramer, Molaei, Rieck,
Stock, Wallner, *Sliding Squares in Parallel*, arXiv 2412.05523v2; it plays no part in this file, which is
combinatorics of cells and blocks only.

## Proof

A *piece* is a component of the living cells inside one block. `tour_clear` removes a connected set `C`
that is made of whole pieces and hangs on the rest `A` (which may be empty), and ends in a given block next
to the start. Let `P` be the piece of `C` at the head.
1. If `C = P`, one step kills it.
2. If not, let `D` be a component of `C \ P`. It touches `P`, in another block. The head steps there, no
   cell dies; it clears `D` and comes back; then it clears `C \ D`, which is connected and contains `P`.

With `f(C)` steps for `C` this gives `f(C) = 1 + f(D) + f(C \ D)`, so `f(C) ≤ 2 |C| - 1`. One step more may
be needed at the start, if the head only touches the living cells. Hence `K = 2`.

## Status

| source | Lean name | status |
|---|---|---|
| obligation T of #7110 (own) | `tourStmt` | PROVED (no hypothesis; `al.Finite`, `ConnectedShape al` and `Att al r` are premises inside the statement `TourStmt`) |
| a part of `m` cells made of whole pieces is cleared in at most `2 m - 1` steps (own) | `tour_clear` | PROVED |
| tours compose (own) | `Tour.append` | PROVED |
| a component of `C \ P` touches `P`, and `C` without it stays connected (own) | `tour_component` | PROVED |

No row of the survey is booked. The other obligations of the plan are not touched.

## Test (evidence, not proof)

The recursion was run on 6000 random connected shapes with at most 70 cells and blocks of side 3 to 6, each
step checked against the clauses of `Step`; 2416 shapes had a block with several pieces. No failure, at most
1.75 steps for each cell. Side 40 was not run; the proof does not depend on it.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Plan

/-! ## Cells and blocks -/

/-- Every cell lies in a block. -/
theorem tour_exists_blk (p : Cell) : ∃ b, p ∈ blk b := by
  refine ⟨(p.1 / 40, p.2 / 40), ?_⟩
  simp only [blk, Set.mem_ofPred_eq]
  omega

/-- The blocks of two adjacent cells are equal or adjacent. -/
theorem tour_blk_adj {p q a b : Cell} (h : grid.Adj p q) (hp : p ∈ blk a) (hq : q ∈ blk b) :
    a = b ∨ grid.Adj a b := by
  obtain ⟨u, hu, rfl⟩ := h
  have hu := mem_unit4_iff.1 hu
  simp only [blk, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at hp hq
  by_cases hab : a = b
  · exact Or.inl hab
  · refine Or.inr ⟨b - a, ?_, by abel⟩
    have hne : ¬ (a.1 = b.1 ∧ a.2 = b.2) := fun h => hab (Prod.ext h.1 h.2)
    rw [mem_unit4_iff]
    simp only [Prod.fst_sub, Prod.snd_sub]
    omega

/-! ## Components -/

/-- A cell reached from a cell of `R` lies in `R`. -/
theorem tour_rch_mem {R : Set Cell} {u v : Cell} (hu : u ∈ R) (h : Rch R u v) : v ∈ R := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨w, -, hl⟩
  · rw [h]; exact hu
  · exact hl.2.2

/-- A component is connected in itself. -/
theorem tour_rch_comp {R : Set Cell} {u v : Cell} (h : Rch R u v) : Rch {y | Rch R u y} u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail h hl ih => exact Relation.ReflTransGen.tail ih ⟨hl.1, h, Relation.ReflTransGen.tail h hl⟩

/-- Two connected shapes that touch are connected together. -/
theorem tour_conn_union {A C : Set Cell} {a c : Cell} (hA : ConnectedShape A) (hC : ConnectedShape C)
    (ha : a ∈ A) (hc : c ∈ C) (h : grid.Adj a c) : ConnectedShape (A ∪ C) := by
  refine conn_of_rch (u := a) (Or.inl ha) ?_
  rintro v (hv | hv)
  · exact rch_mono Set.subset_union_left (rch_of_conn hA ha hv)
  · exact Relation.ReflTransGen.head ⟨h, Or.inl ha, Or.inr hc⟩
      (rch_mono Set.subset_union_right (rch_of_conn hC hc hv))

/-- Let `P` be a connected part of a connected shape `C` and `D` a component of `C \ P`. Then `C \ D` is
connected, and `D` touches `P`. -/
theorem tour_component {C P : Set Cell} {c x : Cell} (hC : ConnectedShape C) (hPC : P ⊆ C) (hc : c ∈ P)
    (hP : ∀ v ∈ P, Rch P c v) (hx : x ∈ C \ P) :
    ConnectedShape (C \ {y | Rch (C \ P) x y}) ∧
      ∃ d, Rch (C \ P) x d ∧ ∃ p ∈ P, grid.Adj p d := by
  have hD : ∀ y, Rch (C \ P) x y → y ∈ C \ P := fun y => tour_rch_mem hx
  have hPE : P ⊆ C \ {y | Rch (C \ P) x y} := fun y hy => ⟨hPC hy, fun h => (hD y h).2 hy⟩
  constructor
  · have key : ∀ v, Rch C c v → Rch (C \ P) x v ∨ Rch (C \ {y | Rch (C \ P) x y}) c v := by
      intro v hv
      induction hv with
      | refl => exact Or.inr Relation.ReflTransGen.refl
      | @tail y z _ hl ih =>
        by_cases hzP : z ∈ P
        · exact Or.inr (rch_mono hPE (hP z hzP))
        by_cases hzD : Rch (C \ P) x z
        · exact Or.inl hzD
        rcases ih with ih | ih
        · exact absurd (Relation.ReflTransGen.tail ih ⟨hl.1, hD y ih, hl.2.2, hzP⟩) hzD
        · exact Or.inr (Relation.ReflTransGen.tail ih ⟨hl.1, tour_rch_mem (hPE hc) ih, hl.2.2, hzD⟩)
    refine conn_of_rch (u := c) (hPE hc) fun v hv => ?_
    exact (key v (rch_of_conn hC (hPC hc) hv.1)).resolve_left hv.2
  · have key : ∀ v, Rch C c v → Rch (C \ P) x v → ∃ d, Rch (C \ P) x d ∧ ∃ p ∈ P, grid.Adj p d := by
      intro v hv
      induction hv with
      | refl => exact fun h => absurd hc (hD c h).2
      | @tail y z _ hl ih =>
        intro hz
        by_cases hyP : y ∈ P
        · exact ⟨z, hz, y, hyP, hl.1⟩
        · exact ih (Relation.ReflTransGen.tail hz ⟨hl.1.symm, hD z hz, hl.2.1, hyP⟩)
    exact key x (rch_of_conn hC (hPC hc) hx.1) Relation.ReflTransGen.refl

/-! ## Tours -/

/-- Tours compose. -/
theorem Tour.append {k l : ℕ} {al al' al'' : Set Cell} {r r' r'' : Cell} (h : Tour k al r al' r')
    (h' : Tour l al' r' al'' r'') : Tour (k + l) al r al'' r'' := by
  induction h with
  | nil => rwa [Nat.zero_add]
  | cons hs _ ih =>
    rw [Nat.add_right_comm]
    exact Tour.cons hs (ih h')

/-- **The tour of a part.** `C` is connected, no cell of `C` has a neighbour in `A` in its own block, and
`A` is empty or connected with a cell in the block `w` that touches `c ∈ C`. From the block `r` of `c` the
head clears `C` and ends in the adjacent block `w`, in at most `2 |C| - 1` steps. -/
theorem tour_clear : ∀ (n : ℕ) (C A : Set Cell) (c r w : Cell), C.ncard = n → C.Finite →
    ConnectedShape C → c ∈ C → c ∈ blk r → grid.Adj r w →
    (∀ x ∈ C, ∀ y ∈ A, grid.Adj x y → ∀ b, x ∈ blk b → y ∉ blk b) →
    (A = ∅ ∨ ConnectedShape A ∧ ∃ a ∈ A, a ∈ blk w ∧ grid.Adj a c) →
    ∃ k, Tour k (A ∪ C) r A w ∧ k + 1 ≤ 2 * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro C A c r w hn hf hC hc hcr hrw hsep hA
  have hatt : Att A w := by
    rcases hA with h | ⟨-, a, ha, haw, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, ha, Or.inl haw⟩
  have hcP : c ∈ C ∩ blk r := ⟨hc, hcr⟩
  by_cases hall : ∀ x ∈ C, Rch (C ∩ blk r) c x
  · have hpos : 0 < C.ncard := (Set.ncard_pos hf).2 ⟨c, hc⟩
    have hr : ∀ p ∈ A ∪ C, p ∉ A → p ∈ C ∩ blk r := fun p hp hpA =>
      tour_rch_mem hcP (hall p (hp.resolve_left hpA))
    refine ⟨0 + 1, Tour.cons ⟨hrw, Set.subset_union_left, fun p hp hpA => (hr p hp hpA).2, ?_,
      hA.imp id And.left, hatt⟩ (Tour.nil A w), by omega⟩
    intro p hp hpA q hq hqp
    exact hsep p (hr p hp hpA).1 q hq hqp.symm r (hr p hp hpA).2
  · push Not at hall
    obtain ⟨x, hxC, hxP⟩ := hall
    set P : Set Cell := {y | Rch (C ∩ blk r) c y} with hPdef
    have hPmem : ∀ y ∈ P, y ∈ C ∩ blk r := fun y hy => tour_rch_mem hcP hy
    have hcc : c ∈ P := Relation.ReflTransGen.refl
    have hx : x ∈ C \ P := ⟨hxC, hxP⟩
    obtain ⟨hE, d, hd, p, hp, hpd⟩ :=
      tour_component hC (fun y hy => (hPmem y hy).1) hcc (fun v hv => tour_rch_comp hv) hx
    set D : Set Cell := {y | Rch (C \ P) x y} with hDdef
    have hDmem : ∀ y ∈ D, y ∈ C \ P := fun y hy => tour_rch_mem hx hy
    have hDC : D ⊆ C := fun y hy => (hDmem y hy).1
    have hxD : x ∈ D := Relation.ReflTransGen.refl
    have hDconn : ConnectedShape D := conn_of_rch hxD fun v hv => tour_rch_comp hv
    have hcE : c ∈ C \ D := ⟨hc, fun h => (hDmem c h).2 hcc⟩
    have hpE : p ∈ C \ D := ⟨(hPmem p hp).1, fun h => (hDmem p h).2 hp⟩
    -- a neighbour of `P` in the block `r` is in `P`
    have hPcl : ∀ y ∈ P, ∀ z ∈ C, z ∈ blk r → grid.Adj y z → z ∈ P := fun y hy z hz hzr hyz =>
      Relation.ReflTransGen.tail hy ⟨hyz, hPmem y hy, hz, hzr⟩
    have hcard : (C \ D).ncard + D.ncard = C.ncard := Set.ncard_sdiff_add_ncard_of_subset hDC hf
    have hDpos : 0 < D.ncard := (Set.ncard_pos (hf.subset hDC)).2 ⟨x, hxD⟩
    have hEpos : 0 < (C \ D).ncard := (Set.ncard_pos (hf.subset Set.sdiff_subset)).2 ⟨c, hcE⟩
    obtain ⟨w', hw'⟩ := tour_exists_blk d
    have hrw' : grid.Adj r w' := by
      rcases tour_blk_adj hpd (hPmem p hp).2 hw' with h | h
      · subst h
        exact absurd (hPcl p hp d (hDC hd) hw' hpd) (hDmem d hd).2
      · exact h
    have hAC : ConnectedShape (A ∪ C) := by
      rcases hA with h | ⟨h, a, ha, -, hac⟩
      · rw [h, Set.empty_union]; exact hC
      · exact tour_conn_union h hC ha hc hac
    have hAE : ConnectedShape (A ∪ C \ D) := by
      rcases hA with h | ⟨h, a, ha, -, hac⟩
      · rw [h, Set.empty_union]; exact hE
      · exact tour_conn_union h hE ha hcE hac
    have hU : A ∪ C \ D ∪ D = A ∪ C := by
      rw [Set.union_assoc, Set.sdiff_union_of_subset hDC]
    have hsepD : ∀ y ∈ D, ∀ z ∈ A ∪ C \ D, grid.Adj y z → ∀ b, y ∈ blk b → z ∉ blk b := by
      rintro y hy z (hz | hz) hyz b hyb hzb
      · exact hsep y (hDC hy) z hz hyz b hyb hzb
      · by_cases hzP : z ∈ P
        · have hb : b = r := blk_unique hzb (hPmem z hzP).2
          subst hb
          exact (hDmem y hy).2 (hPcl z hzP y (hDC hy) hyb hyz.symm)
        · exact hz.2 (Relation.ReflTransGen.tail hy ⟨hyz, hDmem y hy, hz.1, hzP⟩)
    obtain ⟨k₁, h₁, hk₁⟩ := IH D.ncard (by omega) D (A ∪ C \ D) d w' r rfl (hf.subset hDC) hDconn hd hw'
      hrw'.symm hsepD (Or.inr ⟨hAE, p, Or.inr hpE, (hPmem p hp).2, hpd⟩)
    obtain ⟨k₂, h₂, hk₂⟩ := IH (C \ D).ncard (by omega) (C \ D) A c r w rfl (hf.subset Set.sdiff_subset) hE
      hcE hcr hrw (fun y hy => hsep y hy.1) hA
    rw [hU] at h₁
    have hstep : Step (A ∪ C) r (A ∪ C) w' :=
      ⟨hrw', subset_rfl, fun q hq hq' => absurd hq hq', fun q hq hq' => absurd hq hq', Or.inr hAC,
        Or.inr ⟨d, Or.inr (hDC hd), Or.inl hw'⟩⟩
    exact ⟨k₁ + k₂ + 1, Tour.cons hstep (h₁.append h₂), by omega⟩

/-- **T**, obligation of the plan: the head tours a finite connected set of living cells that it holds or
touches, in at most `2 |al|` steps (the proof gives `k + 1 ≤ 2 * al.ncard`). -/
theorem tourStmt : TourStmt := by
  refine ⟨2, fun al r hf hal hatt => ?_⟩
  have main : ∀ (p s : Cell), p ∈ al → p ∈ blk s → ∃ (k : ℕ) (r' : Cell), Tour k al s ∅ r' ∧
      k + 1 ≤ 2 * al.ncard := by
    intro p s hp hps
    have hsw : grid.Adj s (s + (1, 0)) := ⟨(1, 0), mem_unit4_iff.2 (Or.inl ⟨rfl, rfl⟩), rfl⟩
    obtain ⟨k, hk, hle⟩ := tour_clear _ al ∅ p s _ rfl hf hal hp hps hsw
      (fun _ _ y hy => absurd hy (Set.notMem_empty y)) (Or.inl rfl)
    rw [Set.empty_union] at hk
    exact ⟨k, _, hk, hle⟩
  rcases hatt with h | ⟨p, hp, h⟩
  · subst h
    exact ⟨0, r, Tour.nil ∅ r, Nat.zero_le _⟩
  obtain ⟨s, hs⟩ := tour_exists_blk p
  obtain ⟨k, r', hk, hle⟩ := main p s hp hs
  by_cases hrs : r = s
  · subst hrs
    exact ⟨k, r', hk, by omega⟩
  have hadj : grid.Adj r s := by
    rcases h with h | ⟨q, hq, hpq⟩
    · exact absurd (blk_unique h hs) hrs
    · exact (tour_blk_adj hpq.symm hq.1 hs).resolve_left hrs
  exact ⟨k + 1, r', Tour.cons ⟨hadj, subset_rfl, fun q hq hq' => absurd hq hq',
    fun q hq hq' => absurd hq hq', Or.inr hal, Or.inr ⟨p, hp, Or.inl hs⟩⟩ hk, by omega⟩

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Plan
