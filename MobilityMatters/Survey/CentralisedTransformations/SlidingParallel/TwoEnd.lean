module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoJoin

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, second design: from no living cells to a chain

Hub task #7140, obligation **E** (`EndStmt`) of the plan in TwoPlan.lean (#7110), for the second design of
`compact_skyline` (#1765). **Our own schedule, not the printed one** of [Michail2019Transformation]
Theorem 19 (p. 32). The idea of moving modules as holes inside a thick body is that of Akitaya, Fekete,
Kramer, Molaei, Rieck, Stock, Wallner, *Sliding Squares in Parallel*, arXiv 2412.05523v2.

## Proof

Let `n` be the number of modules. No cell lives, so any full block of the body can be the root at no cost
(`Bare.root`), and every hole lies in a block of the body.
1. The root goes to the last column of the body; a half emptied leaf there is filled first (`exists_right`).
2. `n + 1` times the block to the right of the root joins the body, is filled from the root and becomes the
   root (`go_right`, `run_right`). The body follows like a snake: its leaves pay for the new blocks.
3. No block of the old body is left. For a leaf is no passage: if a block of the body lies to the left of a
   column that is not to the right of the root, then this column has a full block of the body (`col_full`).
   An old block would give `n + 1` full blocks in the new columns, and a full block has a module that is not
   on one of the two spots (`cols_count`).
4. So the body is a part of one row. `n + 1` macro rounds more drive every hole out of it (`run_flow`,
   `dist_lt`). All its blocks but the first one are full (`col_full` again): this is a `Chain`. Dead modules on
   corners stay where they are; `Chain` allows them.

**Cost.** Steps 1 to 3 cost `O(1)` for each new block, and `O(1)` for each module that leaves a corner. The
number `d` of these modules is summed over the whole run (`Pay`), so `d ≤ n` and the total is linear.

## Status

| source | Lean name | status |
|---|---|---|
| obligation E as named in TwoPlan.lean (own) | `endStmt` | PROVED (no hypothesis; `Flow` (proved by `flowStmt`, TwoFlow.lean), `Ok σ`, `Tidy σ`, `Mass 4788 σ` and `σ.al = ∅` are premises inside the statement `EndStmt`) |
| a leaf is no passage (own) | `Last.col_full` | PROVED (premise: `Ok σ`) |
| the snake (own) | `Last.run_right` | PROVED (CONDITIONAL: `FlowAt K`, supplied by `flowStmt` in TwoFlow.lean) |
| the holes leave the body (own) | `Last.run_flow` | PROVED (CONDITIONAL: `FlowAt K`, supplied by `flowStmt` in TwoFlow.lean) |

`Flow` is proved by `flowStmt` in TwoFlow.lean (#7137). No row of the survey is booked. No computer search was run.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Plan

open MobilityMatters.Assemble.Matter.Centralised.Parallel

namespace Last

/-! ## Costs -/

/-- `S'` is reached from `S` by at most `a` parallel steps, and `C` more for every module that leaves a
corner for good. -/
def Pay (a C : ℕ) (S S' : Set Cell) : Prop :=
  ∃ T d : ℕ, ParRun T S S' ∧ cnum S' + d ≤ cnum S ∧ T ≤ a + C * d

theorem Pay.refl (C : ℕ) (S : Set Cell) : Pay 0 C S S := ⟨0, 0, ParRun.nil S, by omega, by omega⟩

theorem pay_of_go {K C : ℕ} {S S' : Set Cell} (h : Go K S S') (hC : K ≤ C) : Pay C C S S' :=
  h.mono hC

theorem Pay.trans {a b C : ℕ} {S S' S'' : Set Cell} (h : Pay a C S S') (h' : Pay b C S' S'') :
    Pay (a + b) C S S'' := by
  obtain ⟨T, d, h1, h2, h3⟩ := h
  obtain ⟨T', d', h1', h2', h3'⟩ := h'
  refine ⟨T + T', d + d', h1.append h1', by omega, ?_⟩
  have e : C * (d + d') = C * d + C * d' := by ring
  omega

/-! ## Neighbours -/

theorem adj_cases {a b : Cell} (h : grid.Adj a b) :
    (b.1 = a.1 ∧ (b.2 = a.2 + 1 ∨ b.2 = a.2 - 1)) ∨ (b.2 = a.2 ∧ (b.1 = a.1 + 1 ∨ b.1 = a.1 - 1)) := by
  obtain ⟨u, hu, rfl⟩ := h
  have hu := mem_unit4_iff.1 hu
  simp only [Prod.fst_add, Prod.snd_add]
  omega

theorem adj_right (a : Cell) : grid.Adj a (a.1 + 1, a.2) :=
  ⟨(1, 0), mem_unit4_iff.2 (by simp), Prod.ext (by simp) (by simp)⟩

/-! ## States without living cells -/

/-- A state without living cells and without holes at rest. -/
structure Bare (σ : St) : Prop where
  ok : Ok σ
  al : σ.al = ∅
  stay : σ.stay = ∅
  mass : Mass 4788 σ

theorem Bare.next {K : ℕ} {σ σ' : St} (h : Bare σ) (h' : Next K σ σ') : Bare σ' :=
  ⟨h'.ok, h'.al.trans h.al, Set.subset_empty_iff.1 (h.stay ▸ h'.stay), h.mass.go h.ok h'.go h'.al.le⟩

/-- Every full block of the body can be the root. Nothing else changes. -/
theorem Bare.root {σ : St} (h : Bare σ) {w : Cell} (hw : w ∈ σ.T) (hf : Full σ w) :
    Bare { σ with r := w } where
  ok :=
    { fin := h.ok.fin
      dis := h.ok.dis
      conn := h.ok.conn
      alive := h.ok.alive
      home := h.ok.home
      root := hw
      edge := h.ok.edge
      reach := fun b hb => (h.ok.reach w hw).symm.trans (h.ok.reach b hb)
      acyc := h.ok.acyc
      rootFull := hf
      part := h.ok.part
      hole := h.ok.hole
      gap := h.ok.gap
      att := Or.inl h.al
      dead := h.ok.dead }
  al := h.al
  stay := h.stay
  mass := h.mass

/-- A hole lies in the body. -/
theorem hole_mem {σ : St} (h : Ok σ) (ha : σ.al = ∅) {b : Cell} (hb : b ∈ σ.hol ∨ b ∈ σ.stay) : b ∈ σ.T := by
  by_contra hT
  obtain ⟨p, hp, -⟩ := ((h.hole b hb).2 hT).1
  rw [ha] at hp
  exact hp

theorem miss_le (σ : St) (w : Cell) : miss σ w ≤ 1600 :=
  (Set.ncard_le_ncard Set.sdiff_subset ((blk_finite w).subset fun _ hp => hp.1)).trans (body_ncard_le w)

/-! ## The shape of the body -/

/-- **A leaf is no passage**: a column between a block of the body and the root has a full block. -/
theorem col_full {σ : St} (h : Ok σ) {b : Cell} (hb : b ∈ σ.T) {c : ℤ} (h1 : b.1 < c) (h2 : c ≤ σ.r.1) :
    ∃ z ∈ σ.T, z.1 = c ∧ Full σ z := by
  by_contra hn
  have hn' : ∀ z ∈ σ.T, z.1 = c → ¬ Full σ z := fun z hz he hf => hn ⟨z, hz, he, hf⟩
  have hr : c < σ.r.1 := lt_of_le_of_ne h2 fun he => hn' _ h.root he.symm h.rootFull
  have key : ∀ x, Relation.ReflTransGen σ.H.Adj σ.r x → c ≤ x.1 ∧ ∀ a, Leaf σ a x → c ≤ a.1 := by
    intro x hx
    induction hx with
    | refl =>
      refine ⟨hr.le, fun a ha => ?_⟩
      have := adj_cases (h.edge _ _ ha.1).2.2
      omega
    | @tail y z _ hyz ih =>
      refine ⟨?_, fun a ha => ha.2 y hyz ▸ ih.1⟩
      have e := adj_cases (h.edge _ _ hyz).2.2
      rcases lt_or_eq_of_le ih.1 with hl | he
      · omega
      · rcases h.part y (h.edge _ _ hyz).1 with hf | ⟨a, m, yy, j, hl, -⟩
        · exact absurd hf (hn' y (h.edge _ _ hyz).1 he.symm)
        · rw [hl.2 z hyz.symm]
          exact ih.2 a hl
  have := (key b ((SimpleGraph.reachable_iff_reflTransGen _ _).1 (h.reach b hb))).1
  omega

/-- Full blocks in `k` columns need `k` modules. -/
theorem cols_count {σ : St} (h : Ok σ) {x : ℤ} {k : ℕ}
    (hz : ∀ c : ℤ, x < c → c ≤ x + k → ∃ z ∈ σ.T, z.1 = c ∧ Full σ z) : k ≤ σ.shape.ncard := by
  have h1 : ∀ i : Fin k, ∃ p ∈ σ.shape, p.1 = 40 * (x + 1 + (i.1 : ℤ)) + 1 := by
    intro i
    have hi := i.2
    obtain ⟨z, -, h2, h3⟩ := hz (x + 1 + (i.1 : ℤ)) (by omega) (by omega)
    refine ⟨(40 * z.1 + 1, 40 * z.2 + 1), ⟨h3 ?_, ?_⟩, by rw [← h2]⟩
    · simp only [body, blk, Set.mem_ofPred_eq]
      omega
    · rintro (⟨b, -, he⟩ | ⟨b, -, he⟩)
      · have : 40 * z.1 + 1 = 40 * b.1 + 20 := congrArg Prod.fst he
        omega
      · have : 40 * z.1 + 1 = 40 * b.1 + 8 := congrArg Prod.fst he
        omega
  choose f hf1 hf2 using h1
  have hinj : Function.Injective f := by
    intro i j hij
    have h2 := hf2 i
    rw [hij, hf2 j] at h2
    exact Fin.ext (by omega)
  have h2 : (f '' Set.univ).ncard = k := by
    rw [Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]
  rw [← h2]
  refine Set.ncard_le_ncard ?_ h.shape_finite
  rintro _ ⟨i, -, rfl⟩
  exact hf1 i

/-- In a body inside `k` blocks of a row every block is nearer than `k` to the root. -/
theorem dist_lt {σ : St} (h : Ok σ) {x y : ℤ} {k : ℕ}
    (hT : ∀ b ∈ σ.T, x < b.1 ∧ b.1 ≤ x + k ∧ b.2 = y) {b : Cell} (hb : b ∈ σ.T) :
    σ.H.dist σ.r b < k := by
  have hmem : ∀ v, σ.H.Reachable σ.r v → v ∈ σ.T := by
    intro v hv
    rcases Relation.ReflTransGen.cases_tail ((SimpleGraph.reachable_iff_reflTransGen _ _).1 hv) with
      he | ⟨w, -, hw⟩
    · rw [he]; exact h.root
    · exact (h.edge _ _ hw).2.1
  obtain ⟨p, hp, hl⟩ := (h.reach b hb).exists_path_of_dist
  have hs : ∀ v ∈ p.support, v ∈ σ.T := fun v hv => hmem v (p.takeUntil v hv).reachable
  have h1 : p.support.toFinset.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support]
  have h2 : p.support.toFinset.card ≤ (Finset.Ioc x (x + k)).card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro v hv
      have := hT v (hs v (List.mem_toFinset.1 hv))
      exact Finset.mem_coe.2 (Finset.mem_Ioc.2 ⟨this.1, this.2.1⟩)
    · intro v hv w hw he
      have h3 := hT v (hs v (List.mem_toFinset.1 hv))
      have h4 := hT w (hs w (List.mem_toFinset.1 hw))
      exact Prod.ext he (h3.2.2.trans h4.2.2.symm)
  rw [Int.card_Ioc] at h2
  omega

/-! ## The snake -/

/-- The root goes to the last column of the body. -/
theorem exists_right {K : ℕ} (hF : FlowAt K) {σ : St} (h : Bare σ) :
    ∃ σ' : St, Bare σ' ∧ Go (1600 * (K + K + K + 130)) σ.shape σ'.shape ∧ ∀ b ∈ σ'.T, b.1 ≤ σ'.r.1 := by
  obtain ⟨M, hM⟩ := (h.ok.fin.image Prod.fst).bddAbove
  have hfb : ∀ b, Full σ b → b.1 ≤ M.natAbs := by
    intro b hb
    have h1 : 40 * b.1 + 20 ≤ M := hM ⟨mid b, hb (mid_mem_body b), rfl⟩
    omega
  have hbd : ∀ z : ℤ, (∃ b ∈ σ.T, b.1 = z) → z ≤ (M.natAbs : ℤ) + 1 := by
    rintro z ⟨b, hb, rfl⟩
    rcases h.ok.part b hb with hf | ⟨a, m, y, j, hl, hf, -⟩
    · have := hfb b hf
      omega
    · have h1 := hfb a hf
      have h2 := adj_cases (h.ok.edge _ _ hl.1).2.2
      omega
  obtain ⟨X, ⟨b, hb, hbX⟩, hX⟩ :=
    Int.exists_greatest_of_bdd (P := fun z => ∃ b ∈ σ.T, b.1 = z) ⟨_, hbd⟩ ⟨_, σ.r, h.ok.root, rfl⟩
  have hX' : ∀ a ∈ σ.T, a.1 ≤ b.1 := fun a ha => hbX ▸ hX _ ⟨a, ha, rfl⟩
  by_cases hf : Full σ b
  · exact ⟨_, h.root hb hf, Go.refl _ _, hX'⟩
  · rcases h.ok.part b hb with h1 | ⟨a, m, y, j, hl, hfa, -⟩
    · exact absurd h1 hf
    · have hB := h.root (h.ok.edge _ _ hl.1).1 hfa
      obtain ⟨σ₁, a1, a2, a3⟩ := fill_block hF b 1600 _ hB.ok hB.mass hl (miss_le _ _)
      have hB1 := hB.next a1
      exact ⟨_, hB1.root (hB1.ok.edge _ _ a2.1).2.1 a3, a1.go, fun c hc => hX' c (a1.T hc)⟩

/-- **One step to the right**: the next block joins the body, is filled and becomes the root. -/
theorem go_right {K : ℕ} (hF : FlowAt K) {σ : St} (h : Bare σ) (hr : ∀ b ∈ σ.T, b.1 ≤ σ.r.1) :
    ∃ σ' : St, Bare σ' ∧ Go (K + K + K + 1600 * (K + K + K + 130)) σ.shape σ'.shape ∧
      σ'.r = (σ.r.1 + 1, σ.r.2) ∧ σ'.T ⊆ insert (σ.r.1 + 1, σ.r.2) σ.T := by
  obtain ⟨σ₁, a1, a2, -⟩ := flow_three hF (σ.r.1 + 1, σ.r.2) h.ok h.mass
  have hB1 := h.next a1
  have hw : ((σ.r.1 + 1, σ.r.2) : Cell) ∉ σ₁.T := fun hw => by
    have : σ.r.1 + 1 ≤ σ.r.1 := hr _ (a1.T hw)
    omega
  obtain ⟨σ₂, b1, b2, b3, -, b5, b6, b7⟩ :=
    joinStmt σ₁ _ hB1.ok a2 (by rw [a1.r]; exact adj_right σ.r) hw
  have hB2 : Bare σ₂ := ⟨b1, b3.trans hB1.al, b6.trans hB1.stay, by
    have := hB1.mass
    unfold Mass at *
    rw [b2, b3]
    exact this⟩
  obtain ⟨σ₃, c1, c2, c3⟩ := fill_block hF _ 1600 _ hB2.ok hB2.mass b5 (miss_le _ _)
  have hB3 := hB2.next c1
  refine ⟨_, hB3.root (hB3.ok.edge _ _ c2.1).2.1 c3, a1.go.trans ?_, rfl, ?_⟩
  · have := c1.go
    rw [b2] at this
    exact this
  · exact (c1.T.trans b7.le).trans (Set.insert_subset_insert a1.T)

/-- `k` steps to the right. -/
theorem run_right {K C : ℕ} (hF : FlowAt K) (hC : K + K + K + 1600 * (K + K + K + 130) ≤ C) :
    ∀ (k : ℕ) (σ : St), Bare σ → (∀ b ∈ σ.T, b.1 ≤ σ.r.1) → ∃ σ' : St, Bare σ' ∧
      Pay (k * C) C σ.shape σ'.shape ∧ σ'.r = (σ.r.1 + k, σ.r.2) ∧ (∀ b ∈ σ'.T, b.1 ≤ σ'.r.1) ∧
      ∀ b ∈ σ'.T, b ∈ σ.T ∨ (σ.r.1 < b.1 ∧ b.2 = σ.r.2) := by
  intro k
  induction k with
  | zero =>
    intro σ h hr
    exact ⟨σ, h, by rw [Nat.zero_mul]; exact Pay.refl _ _, Prod.ext (by simp) rfl, hr, fun b hb => Or.inl hb⟩
  | succ k ih =>
    intro σ h hr
    obtain ⟨σ₁, a1, a2, a3, a4⟩ := go_right hF h hr
    have e1 : σ₁.r.1 = σ.r.1 + 1 := by rw [a3]
    have e2 : σ₁.r.2 = σ.r.2 := by rw [a3]
    have hr1 : ∀ b ∈ σ₁.T, b.1 ≤ σ₁.r.1 := by
      intro b hb
      rcases a4 hb with rfl | hb
      · exact e1.ge
      · have := hr b hb
        omega
    obtain ⟨σ₂, b1, b2, b3, b4, b5⟩ := ih σ₁ a1 hr1
    refine ⟨σ₂, b1, ?_, ?_, b4, fun b hb => ?_⟩
    · have := (pay_of_go a2 hC).trans b2
      rwa [show C + k * C = (k + 1) * C by ring] at this
    · rw [b3, e1, e2]
      refine Prod.ext ?_ rfl
      push_cast
      ring
    · rcases b5 b hb with h1 | ⟨h1, h2⟩
      · rcases a4 h1 with rfl | h1
        · exact Or.inr ⟨lt_add_one σ.r.1, rfl⟩
        · exact Or.inl h1
      · exact Or.inr ⟨by omega, h2.trans e2⟩

/-- `k` macro rounds: no hole is nearer than `k` to the root. -/
theorem run_flow {K C : ℕ} (hF : FlowAt K) (hC : K ≤ C) {σ : St} (h : Bare σ) :
    ∀ k : ℕ, ∃ σ' : St, Bare σ' ∧ Pay (k * C) C σ.shape σ'.shape ∧ σ'.r = σ.r ∧ σ'.T ⊆ σ.T ∧
      Clear k σ' := by
  intro k
  induction k with
  | zero =>
    exact ⟨σ, h, by rw [Nat.zero_mul]; exact Pay.refl _ _, rfl, subset_rfl, fun _ _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨σ₁, a1, a2, a3, a4, a5⟩ := ih
    obtain ⟨σ₂, b1, b2, -⟩ := hF σ₁ σ₁.r a1.ok a1.mass
    refine ⟨σ₂, a1.next b1, ?_, b1.r.trans a3, b1.T.trans a4, b2 k a5⟩
    have := a2.trans (pay_of_go b1.go hC)
    rwa [show k * C + C = (k + 1) * C by ring] at this

/-- A body in one row without holes is a chain. -/
theorem chain_of_row {σ : St} (h : Bare σ) (hh : σ.hol = ∅) {x y : ℤ}
    (hT : ∀ b ∈ σ.T, x < b.1 ∧ b.1 ≤ σ.r.1 ∧ b.2 = y) : Chain σ.shape := by
  have hfull : ∀ b, Full σ b → body b ⊆ σ.shape := by
    intro b hb p hp
    refine ⟨hb hp, ?_⟩
    rintro (⟨a, ha, -⟩ | ⟨a, ha, -⟩)
    · rw [hh] at ha; exact ha
    · rw [h.stay] at ha; exact ha
  obtain ⟨X, ⟨b₀, hb₀, hbX⟩, hX⟩ :=
    Int.exists_least_of_bdd (P := fun z => ∃ b ∈ σ.T, b.1 = z)
      ⟨x, by rintro z ⟨b, hb, rfl⟩; exact (hT b hb).1.le⟩ ⟨_, σ.r, h.ok.root, rfl⟩
  have hry := (hT _ h.ok.root).2.2
  have hXr := hX _ ⟨σ.r, h.ok.root, rfl⟩
  obtain ⟨s, hs1, hs2, hs3⟩ : ∃ s : ℤ, s ≤ σ.r.1 ∧ s ≤ X + 1 ∧ (X < s ∨ s = σ.r.1) := by
    by_cases he : X = σ.r.1
    · exact ⟨σ.r.1, le_rfl, by omega, Or.inr rfl⟩
    · exact ⟨X + 1, by omega, le_rfl, Or.inl (by omega)⟩
  refine ⟨(s, y), (σ.r.1 - s + 1).toNat, by omega, fun i hi => ?_, fun p hp => ?_⟩
  · refine hfull _ ?_
    change Full σ (s + (i : ℤ), y)
    by_cases he : s + (i : ℤ) = σ.r.1
    · rw [he, ← hry]
      exact h.ok.rootFull
    · obtain ⟨z, hz1, hz2, hz3⟩ := col_full h.ok hb₀ (c := s + (i : ℤ)) (by omega) (by omega)
      rwa [show ((s + (i : ℤ), y) : Cell) = z from Prod.ext hz2.symm (hT z hz1).2.2.symm]
  · have hpf : p ∈ σ.fil := by
      rcases hp.1 with h1 | h1
      · rw [h.al] at h1; exact absurd h1 (Set.notMem_empty p)
      · exact h1
    obtain ⟨b, hb, hpb⟩ := h.ok.home p hpf
    have hbT : b ∈ σ.T := hb.elim id (hole_mem h.ok h.al)
    have h1 := hX _ ⟨b, hbT, rfl⟩
    have h2 := hT b hbT
    refine ⟨b.1 - s, by omega, by omega, ?_⟩
    rwa [show (((s, y) : Cell).1 + (b.1 - s), ((s, y) : Cell).2) = b from
      Prod.ext (add_sub_cancel s b.1) h2.2.2.symm]

end Last

open Last

/-- **E**: from a state without living cells to a chain of blocks, in `O(n)` parallel steps. -/
theorem endStmt : EndStmt := by
  rintro ⟨K, hF⟩
  obtain ⟨C, hC⟩ : ∃ C, C = K + K + K + 1600 * (K + K + K + 130) := ⟨_, rfl⟩
  refine ⟨3 * C, fun σ h ht hm ha => ?_⟩
  have hB : Bare σ := ⟨h, ha, Set.eq_empty_iff_forall_notMem.2 fun b hb =>
    ht b hb (hole_mem h ha (Or.inr hb)), hm⟩
  obtain ⟨σ₀, a1, a2, a3⟩ := exists_right hF hB
  obtain ⟨n, hn⟩ : ∃ n, n = σ.shape.ncard := ⟨_, rfl⟩
  obtain ⟨σ₁, b1, b2, b3, b4, b5⟩ := run_right hF hC.ge (n + 1) σ₀ a1 a3
  obtain ⟨σ₂, c1, c2, c3, c4, c5⟩ := run_flow hF (show K ≤ C by omega) b1 (n + 1)
  have hP1 := (pay_of_go a2 (show _ ≤ C by omega)).trans b2
  have hr1 : σ₁.r.1 = σ₀.r.1 + ((n + 1 : ℕ) : ℤ) := by rw [b3]
  have hrow : ∀ b ∈ σ₁.T, σ₀.r.1 < b.1 ∧ b.1 ≤ σ₀.r.1 + ((n + 1 : ℕ) : ℤ) ∧ b.2 = σ₀.r.2 := by
    intro b hb
    rcases b5 b hb with h1 | h1
    · exfalso
      have h2 := a3 b h1
      have h3 := cols_count b1.ok (x := σ₀.r.1) (k := n + 1) fun c h4 h5 =>
        col_full b1.ok hb (by omega) (by omega)
      obtain ⟨T, d, h4, -⟩ := hP1
      rw [parRun_ncard h4 h.conn h.shape_finite] at h3
      omega
    · exact ⟨h1.1, hr1 ▸ b4 b hb, h1.2⟩
  have hh : σ₂.hol = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun b hb => ?_
    have h1 := hole_mem c1.ok c1.al (Or.inl hb)
    have h2 := c5 b hb h1
    have h3 := dist_lt c1.ok (fun a ha => hrow a (c4 ha)) h1
    omega
  obtain ⟨T, d, h1, h2, h3⟩ := hP1.trans c2
  refine ⟨T, σ₂.shape, h1, chain_of_row (x := σ₀.r.1) (y := σ₀.r.2) c1 hh fun b hb => ?_, ?_⟩
  · have h4 := hrow b (c4 hb)
    refine ⟨h4.1, ?_, h4.2.2⟩
    rw [c3, hr1]
    exact h4.2.1
  · have h4 : cnum σ.shape ≤ n := hn ▸ Set.ncard_le_ncard Set.inter_subset_left h.shape_finite
    have h5 : C * d ≤ C * n := Nat.mul_le_mul_left _ (by omega)
    have e : 3 * C * n + 3 * C = C + (n + 1) * C + (n + 1) * C + C * n := by ring
    rw [← hn, e]
    omega

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Plan
