module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoPlan

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, second design: the start is a state of the plan

Hub task #7127, obligation **S** (`StartStmt`) of the plan in TwoPlan.lean (#7110), for the second design
of `compact_skyline` (#1765). **Our own schedule, not the printed one** of [Michail2019Transformation]
Theorem 19 (p. 32). The idea of holes in a thick body is that of Akitaya, Fekete, Kramer, Molaei, Rieck,
Stock, Wallner, *Sliding Squares in Parallel*, arXiv 2412.05523v2 (Phase I). `StartStmt` itself is a
statement about our own invariant `Ok`; no paper states it.

## The state

A start is `S = F ∪ body b₀ ∪ body b₁ ∪ body b₂`, `F` empty or connected. The state has the living cells
`F`, the material `body b₀ ∪ body b₁ ∪ body b₂`, no hole, the three blocks as the body and the path
`b₀ - b₁ - b₂` as the tree. **The root is not always `b₀`**: the clause `Ok.att` wants a block that `F`
touches. There is one, because `S` is connected (`start_touch`). Every clause of `Ok` can be met.
Only a lower bound on the mass is proved: three bodies have at least `3 * 1596 = 4788` cells (`body_ncard_ge`); no exact mass is proved.

## Status

| source | Lean name | status |
|---|---|---|
| obligation S of #7110 (own) | `startStmt` | PROVED (no hypothesis) |
| the same with the living cells named: `al = F` (own) | `exists_start_state` | PROVED (hypotheses: the clauses of `Started` and `S` finite) |
| a body has at least 1596 cells (own) | `body_ncard_ge` | PROVED |
| a connected start touches one of its blocks (own) | `start_touch` | PROVED (private; `F ∪ B` connected, both parts not empty) |
| the path on three blocks is a tree (own) | `path_acyclic`, `path_reach` | PROVED (`path_acyclic`: three pairwise different blocks; `path_reach`: `b₀ ≠ b₁` and `b₁ ≠ b₂` only, no condition on `b₀` and `b₂`) |
| `Started` holds for three bodies in a row (own) | `started_row` | PROVED |
| `Started` holds for these and one living module (own) | `started_row_cell` | PROVED |
| `Ok` has inhabitants, with and without living cells (own) | `exists_ok_empty`, `exists_ok_alive` | PROVED (no hypothesis) |

No row of the survey is booked. The other eight obligations of the plan are not treated here.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Plan

open MobilityMatters.Problems

/-! ## Counting -/

/-- A body has at least `1600 - 4` cells. -/
theorem body_ncard_ge (b : Cell) : 1596 ≤ (body b).ncard := by
  let s : Finset (ℤ × ℤ) :=
    Finset.Icc (40 * b.1) (40 * b.1 + 39) ×ˢ Finset.Icc (40 * b.2) (40 * b.2 + 39)
  let k : Finset (ℤ × ℤ) := {(40 * b.1, 40 * b.2), (40 * b.1, 40 * b.2 + 39),
    (40 * b.1 + 39, 40 * b.2), (40 * b.1 + 39, 40 * b.2 + 39)}
  have hs : s.card = 1600 := by
    have e1 : (40 * b.1 + 39 + 1 - 40 * b.1).toNat = 40 := by omega
    have e2 : (40 * b.2 + 39 + 1 - 40 * b.2).toNat = 40 := by omega
    simp only [s, Finset.card_product, Int.card_Icc, e1, e2]
  have hk : k.card ≤ 4 := Finset.card_le_four
  have h1 := Finset.le_card_sdiff k s
  have h2 : ((s \ k : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ body b := by
    rintro ⟨x, y⟩ hp
    simp only [s, k, Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
    simp only [body, blk, Set.mem_ofPred_eq]
    omega
  have h3 := Set.ncard_le_ncard h2 ((blk_finite b).subset fun p hp => hp.1)
  rw [Set.ncard_coe_finset] at h3
  omega

/-- The bodies of two different blocks are disjoint. -/
theorem body_disjoint {a b : Cell} (h : a ≠ b) : Disjoint (body a) (body b) :=
  Set.disjoint_left.2 fun _ hp hq => h (blk_unique hp.1 hq.1)

/-- A cell of a body is not a corner of a block. -/
theorem not_corner_of_body {b p : Cell} (hp : p ∈ body b) : p ∉ corners := by
  rintro ⟨b', h1, h2⟩
  obtain rfl := blk_unique h1 hp.1
  exact h2 hp

/-! ## The path on three blocks -/

/-- The path `b₀ - b₁ - b₂`. -/
def path3 (b₀ b₁ b₂ : Cell) : SimpleGraph Cell := SimpleGraph.edge b₀ b₁ ⊔ SimpleGraph.edge b₁ b₂

theorem path_adj {b₀ b₁ b₂ a b : Cell} (h : (path3 b₀ b₁ b₂).Adj a b) :
    (a = b₀ ∧ b = b₁ ∨ a = b₁ ∧ b = b₀) ∨ (a = b₁ ∧ b = b₂ ∨ a = b₂ ∧ b = b₁) := by
  simp only [path3, SimpleGraph.sup_adj, SimpleGraph.edge_adj] at h
  tauto

theorem path_acyclic {b₀ b₁ b₂ : Cell} (h₀ : b₀ ≠ b₁) (h₁ : b₁ ≠ b₂) (h₂ : b₀ ≠ b₂) :
    (path3 b₀ b₁ b₂).IsAcyclic := by
  have h3 : (SimpleGraph.edge b₀ b₁).IsAcyclic := by
    have := SimpleGraph.IsAcyclic.sup_edge_of_not_reachable (G := (⊥ : SimpleGraph Cell))
      (u := b₀) (v := b₁) (by simpa using h₀) SimpleGraph.isAcyclic_bot
    rwa [bot_sup_eq] at this
  refine h3.sup_edge_of_not_reachable ?_
  rintro ⟨p⟩
  have key : ∀ (x y : Cell), (SimpleGraph.edge b₀ b₁).Walk x y → (x = b₀ ∨ x = b₁) →
      (y = b₀ ∨ y = b₁) := by
    intro x y p
    induction p with
    | nil => exact id
    | cons h _ ih =>
      intro _
      apply ih
      rw [SimpleGraph.edge_adj] at h
      tauto
  rcases key _ _ p (Or.inr rfl) with h | h
  · exact h₂ h.symm
  · exact h₁ h.symm

theorem path_reach {b₀ b₁ b₂ : Cell} (h₀ : b₀ ≠ b₁) (h₁ : b₁ ≠ b₂) {a b : Cell}
    (ha : a ∈ ({b₀, b₁, b₂} : Set Cell)) (hb : b ∈ ({b₀, b₁, b₂} : Set Cell)) :
    (path3 b₀ b₁ b₂).Reachable a b := by
  have key : ∀ x ∈ ({b₀, b₁, b₂} : Set Cell), (path3 b₀ b₁ b₂).Reachable x b₁ := by
    rintro x (rfl | rfl | rfl)
    · refine SimpleGraph.Adj.reachable ?_
      simp [path3, SimpleGraph.sup_adj, SimpleGraph.edge_adj, h₀]
    · exact SimpleGraph.Reachable.refl _
    · refine (SimpleGraph.Adj.reachable ?_).symm
      simp [path3, SimpleGraph.sup_adj, SimpleGraph.edge_adj, h₁]
  exact (key a ha).trans (key b hb).symm

/-! ## The root -/

/-- In a connected shape made of two parts that are not empty, some cell of the one touches the other.
(`Birth.Soak.exists_touch` of TwoSoak.lean is the same for disjoint parts; that proof file is not imported
here, to keep the imports small.) -/
private theorem start_touch {F B : Set Cell} (h : ConnectedShape (F ∪ B)) (hF : F.Nonempty) (hB : B.Nonempty) :
    ∃ p ∈ F, ∃ q ∈ B, p = q ∨ grid.Adj p q := by
  obtain ⟨p₀, hp₀⟩ := hF
  obtain ⟨q₀, hq₀⟩ := hB
  by_contra hn
  have key : ∀ v, Rch (F ∪ B) p₀ v → v ∈ F := by
    intro v hv
    induction hv with
    | refl => exact hp₀
    | tail _ hl ih =>
      rcases hl.2.2 with h1 | h1
      · exact h1
      · exact absurd ⟨_, ih, _, h1, Or.inr hl.1⟩ hn
  exact hn ⟨q₀, key q₀ (rch_of_conn h (Or.inl hp₀) (Or.inr hq₀)), q₀, hq₀, Or.inl rfl⟩

/-! ## The start -/

/-- The state of a start: the living cells are exactly the rest `F`. -/
theorem exists_start_state {F : Set Cell} {b₀ b₁ b₂ : Cell} (hF : F = ∅ ∨ ConnectedShape F)
    (h01 : grid.Adj b₀ b₁) (h12 : grid.Adj b₁ b₂) (h02 : b₀ ≠ b₂)
    (hd : Disjoint F (blk b₀ ∪ blk b₁ ∪ blk b₂))
    (hS : ConnectedShape (F ∪ (body b₀ ∪ body b₁ ∪ body b₂)))
    (hfin : (F ∪ (body b₀ ∪ body b₁ ∪ body b₂)).Finite) :
    ∃ σ : St, Ok σ ∧ Tidy σ ∧ σ.shape = F ∪ (body b₀ ∪ body b₁ ∪ body b₂) ∧ Mass 4788 σ ∧ σ.al = F := by
  have n01 : b₀ ≠ b₁ := h01.ne
  have n12 : b₁ ≠ b₂ := h12.ne
  have hBb : ∀ p ∈ body b₀ ∪ body b₁ ∪ body b₂, ∃ b ∈ ({b₀, b₁, b₂} : Set Cell), p ∈ body b := by
    rintro p ((hp | hp) | hp)
    · exact ⟨b₀, by simp, hp⟩
    · exact ⟨b₁, by simp, hp⟩
    · exact ⟨b₂, by simp, hp⟩
  have hbB : ∀ b ∈ ({b₀, b₁, b₂} : Set Cell), body b ⊆ body b₀ ∪ body b₁ ∪ body b₂ := by
    rintro b (rfl | rfl | rfl) p hp
    · exact Or.inl (Or.inl hp)
    · exact Or.inl (Or.inr hp)
    · exact Or.inr hp
  have hFB : Disjoint F (body b₀ ∪ body b₁ ∪ body b₂) :=
    hd.mono_right (Set.union_subset_union (Set.union_subset_union (fun _ h => h.1) fun _ h => h.1)
      fun _ h => h.1)
  obtain ⟨r, hr, hatt⟩ : ∃ r ∈ ({b₀, b₁, b₂} : Set Cell), Att F r := by
    rcases Set.eq_empty_or_nonempty F with h | h
    · exact ⟨b₀, by simp, Or.inl h⟩
    · obtain ⟨p, hp, q, hq, hpq⟩ := start_touch hS h ⟨mid b₀, Or.inl (Or.inl (mid_mem_body b₀))⟩
      obtain ⟨b, hb, hqb⟩ := hBb q hq
      rcases hpq with rfl | hpq
      · exact absurd hq (Set.disjoint_left.1 hFB hp)
      · exact ⟨b, hb, Or.inr ⟨p, hp, Or.inr ⟨q, hqb, hpq⟩⟩⟩
  let σ : St := ⟨F, body b₀ ∪ body b₁ ∪ body b₂, ∅, ∅, {b₀, b₁, b₂}, path3 b₀ b₁ b₂, r⟩
  have hsh : σ.shape = F ∪ (body b₀ ∪ body b₁ ∪ body b₂) := by
    ext p
    simp [St.shape, σ]
  have hfull : ∀ b ∈ ({b₀, b₁, b₂} : Set Cell), Full σ b := fun b hb p hp => Or.inr (hbB b hb hp)
  refine ⟨σ, ?_, fun b hb => absurd hb (Set.notMem_empty b), hsh, ?_, rfl⟩
  · refine
      { fin := hfin
        dis := hFB
        conn := by rw [hsh]; exact hS
        alive := hF
        home := fun p hp => ?_
        root := hr
        edge := fun a b hab => ?_
        reach := fun b hb => path_reach n01 n12 hr hb
        acyc := path_acyclic n01 n12 h02
        rootFull := hfull r hr
        part := fun b hb => Or.inl (hfull b hb)
        hole := fun b hb => ?_
        gap := fun a ha => absurd ha (Set.notMem_empty a)
        att := hatt
        dead := fun g hg hc => ?_ }
    · obtain ⟨b, hb, hpb⟩ := hBb p hp
      exact ⟨b, Or.inl hb, hpb.1⟩
    · change a ∈ ({b₀, b₁, b₂} : Set Cell) ∧ b ∈ ({b₀, b₁, b₂} : Set Cell) ∧ grid.Adj a b
      rcases path_adj hab with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by simp, by simp, h01⟩
      · exact ⟨by simp, by simp, h01.symm⟩
      · exact ⟨by simp, by simp, h12⟩
      · exact ⟨by simp, by simp, h12.symm⟩
    · rcases hb with hb | hb <;> exact absurd hb (Set.notMem_empty b)
    · obtain ⟨b, -, hgb⟩ := hBb g hg
      exact absurd hc (not_corner_of_body hgb)
  · unfold Mass
    rw [hsh]
    change F.ncard + 4788 ≤ _
    have f0 : ∀ b, (body b).Finite := fun b => (blk_finite b).subset fun _ h => h.1
    rw [Set.ncard_union_eq hFB (hfin.subset Set.subset_union_left) (((f0 _).union (f0 _)).union (f0 _)),
      Set.ncard_union_eq (Set.disjoint_union_left.2 ⟨body_disjoint h02, body_disjoint n12⟩)
        ((f0 _).union (f0 _)) (f0 _),
      Set.ncard_union_eq (body_disjoint n01) (f0 _) (f0 _)]
    have h0 := body_ncard_ge b₀
    have h1 := body_ncard_ge b₁
    have h2 := body_ncard_ge b₂
    omega

/-- **S** (`StartStmt` of TwoPlan.lean): every start of the rule is the shape of a state of the plan, with
no hole at rest and at least 4788 modules more than living cells. -/
theorem startStmt : StartStmt := by
  rintro S ⟨hS, F, b₀, b₁, b₂, hF, h01, h12, h02, hd, rfl⟩ hfin
  obtain ⟨σ, h1, h2, h3, h4, -⟩ := exists_start_state hF h01 h12 h02 hd hS hfin
  exact ⟨σ, h1, h2, h3, h4⟩

/-! ## Two literal starts -/

/-- Three bodies in a row. -/
def row3 : Set Cell := body (0, 0) ∪ body (1, 0) ∪ body (2, 0)

theorem mem_row3 {x y : ℤ} : (x, y) ∈ row3 ↔ 0 ≤ x ∧ x < 120 ∧ 0 ≤ y ∧ y < 40 ∧
    ((y = 0 ∨ y = 39) → x ≠ 0 ∧ x ≠ 39 ∧ x ≠ 40 ∧ x ≠ 79 ∧ x ≠ 80 ∧ x ≠ 119) := by
  simp only [row3, body, blk, Set.mem_union, Set.mem_ofPred_eq]
  omega

/-- A straight walk inside `R`. -/
theorem rch_line {R : Set Cell} {d : Cell} (hd : d ∈ unit4) (p : Cell) (n : ℕ)
    (h : ∀ i : ℕ, i ≤ n → (p.1 + i * d.1, p.2 + i * d.2) ∈ R) :
    Rch R p (p.1 + n * d.1, p.2 + n * d.2) := by
  induction n with
  | zero => simpa using (Relation.ReflTransGen.refl : Rch R p p)
  | succ n ih =>
    refine (ih fun i hi => h i (by omega)).tail ⟨⟨d, hd, ?_⟩, h n (by omega), h (n + 1) le_rfl⟩
    refine Prod.ext ?_ ?_ <;> simp <;> ring

theorem rch_row3 {v : Cell} (hv : v ∈ row3) : Rch row3 (0, 20) v := by
  obtain ⟨x, y⟩ := v
  have hv' := mem_row3.1 hv
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hv'.1
  have h1 : Rch row3 (0, 20) ((n : ℤ), 20) := by
    have := rch_line (R := row3) (d := (1, 0)) (by simp [unit4]) (0, 20) n fun i hi => by
      rw [mem_row3]; simp only; omega
    simpa using this
  refine h1.trans ?_
  rcases le_total 20 y with hy | hy
  · obtain ⟨m, rfl⟩ := Int.le.dest hy
    have := rch_line (R := row3) (d := (0, 1)) (by simp [unit4]) ((n : ℤ), 20) m fun i hi => by
      rw [mem_row3]; simp only; omega
    simpa using this
  · obtain ⟨m, hm⟩ := Int.le.dest hy
    obtain rfl : y = 20 - m := by omega
    have := rch_line (R := row3) (d := (0, -1)) (by simp [unit4]) ((n : ℤ), 20) m fun i hi => by
      rw [mem_row3]; simp only; omega
    simpa [sub_eq_add_neg] using this

theorem row3_conn : ConnectedShape row3 :=
  conn_of_rch (u := (0, 20)) (mem_row3.2 (by omega)) fun _ => rch_row3

theorem row3_finite : row3.Finite :=
  (((blk_finite _).union (blk_finite _)).union (blk_finite _)).subset
    (Set.union_subset_union (Set.union_subset_union (fun _ h => h.1) fun _ h => h.1) fun _ h => h.1)

private theorem adj_next (x y : ℤ) : grid.Adj ((x, y) : Cell) (x + 1, y) := ⟨(1, 0), by simp [unit4], by simp⟩

/-- Three bodies in a row are a start, without living cells. -/
theorem started_row : Started row3 := by
  refine ⟨row3_conn, ∅, (0, 0), (1, 0), (2, 0), Or.inl rfl, adj_next 0 0, adj_next 1 0, by simp,
    Set.empty_disjoint _, ?_⟩
  rw [Set.empty_union]; rfl

theorem cell_conn : ConnectedShape {((5, 40) : Cell)} :=
  conn_of_rch (u := (5, 40)) rfl fun v hv => by
    obtain rfl : v = (5, 40) := hv
    exact Relation.ReflTransGen.refl

theorem cell_disjoint : Disjoint {((5, 40) : Cell)} (blk (0, 0) ∪ blk (1, 0) ∪ blk (2, 0)) := by
  rw [Set.disjoint_singleton_left]
  simp [blk]

theorem row3_cell_conn : ConnectedShape ({(5, 40)} ∪ row3) := by
  have h0 : ((5, 39) : Cell) ∈ row3 := mem_row3.2 (by omega)
  refine conn_of_rch (u := (0, 20)) (Or.inr (mem_row3.2 (by omega))) ?_
  rintro v (hv | hv)
  · obtain rfl : v = (5, 40) := hv
    exact (rch_mono Set.subset_union_right (rch_row3 h0)).tail
      ⟨⟨(0, 1), by simp [unit4], by simp⟩, Or.inr h0, Or.inl rfl⟩
  · exact rch_mono Set.subset_union_right (rch_row3 hv)

/-- Three bodies in a row and one module on top of the first are a start with one living cell. -/
theorem started_row_cell : Started ({(5, 40)} ∪ row3) :=
  ⟨row3_cell_conn, {(5, 40)}, (0, 0), (1, 0), (2, 0), Or.inr cell_conn, adj_next 0 0, adj_next 1 0,
    by simp, cell_disjoint, rfl⟩

/-- `Ok` has an inhabitant without living cells. -/
theorem exists_ok_empty : ∃ σ : St, Ok σ ∧ Tidy σ ∧ σ.shape = row3 ∧ Mass 4788 σ ∧ σ.al = ∅ := by
  have h : (∅ : Set Cell) ∪ (body (0, 0) ∪ body (1, 0) ∪ body (2, 0)) = row3 := Set.empty_union _
  have := exists_start_state (F := ∅) (Or.inl rfl) (adj_next 0 0) (adj_next 1 0) (by simp)
    (Set.empty_disjoint _) (h ▸ row3_conn) (h ▸ row3_finite)
  rwa [← h]

/-- `Ok` has an inhabitant with a living cell. -/
theorem exists_ok_alive : ∃ σ : St, Ok σ ∧ Tidy σ ∧ σ.shape = {(5, 40)} ∪ row3 ∧ Mass 4788 σ ∧
    σ.al = {(5, 40)} :=
  exists_start_state (Or.inr cell_conn) (adj_next 0 0) (adj_next 1 0) (by simp) cell_disjoint
    row3_cell_conn ((Set.finite_singleton _).union row3_finite)

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Plan
