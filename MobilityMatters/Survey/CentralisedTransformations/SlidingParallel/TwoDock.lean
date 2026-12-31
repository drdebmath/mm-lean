module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoPush
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoWalk
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoSoak

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, second design: a worm builds the three thick blocks

Hub task #7133: the obligation `DockStmt` of TwoBirth.lean (hub task #7109) is **true**. **Our own
schedule, not the printed one** of [Michail2019Transformation] Theorem 19 (p. 32). The idea of moving
modules as holes inside a thick body is that of Akitaya, Fekete, Kramer, Molaei, Rieck, Stock, Wallner,
*Sliding Squares in Parallel*, arXiv 2412.05523v2.

**The argument.** Let `r = (X, Y)` be the rightmost module of the rest `R` at which the worm stands.

1. *Out* (`walk_out`): the square of `r` is full, so `(X + 1, Y)` is an extra. Count it to the rest
   (`worm_shrink`, the converse of `Worm.grow`) and walk there (`walkStmt`). After `L` rounds the rest is
   `R` with a line of `L` modules to the right, and 30 extras are left.
2. *All extras are out* (`extras_right`): if an extra had a first coordinate at most `X`, the connected set of
   cores would cross more than 30 columns to the right of `R`, and each of them would hold an extra above
   or below the line. So all `M = 30 + L` modules outside `R` are to the right of `R`.
3. *Build* (`Soak.all_reach` of TwoSoak.lean, hub task #7116): the cells to the right of `R` are in one
   component of the complement of `R`, so the `M` modules reach every set of `M` cells there that is
   connected with `R`, in `O(n)` steps.
4. *The target* (`arm`, `three`): the bodies of the blocks `(B, C)`, `(B + 1, C)`, `(B + 2, C)` with
   `B = X / 40 + 2` and `C = Y / 40`, and an arm: the row of `r` up to the column `40 B - 1`, and a part of
   this column that starts at height `40 C`. The arm has 118 cells for every `r`. So `M` is 118 more than
   the size of three bodies.

The step "walk back until all extras are near `R`" of the design is not needed, and neither is the
hypothesis `N ≤ |R|` of `DockStmt`: the proof takes `N = 0`.

| Source | Lean name | Status |
|---|---|---|
| Dock of hub task #7109 (own), for [Michail2019Transformation] Thm 19 p. 32 | `dockStmt` : `DockStmt` | PROVED (no hypothesis beyond those inside `DockStmt`: `PushStmt`, `S` finite, a worm with `M` extras at `r`, `r ∈ R` rightmost; `N ≤ |R|` is not used) |
| the worm goes `L` cells out to the right and leaves a line (own) | `Dock.walk_out` | PROVED (hypotheses: `PushStmt`, `S` finite, a worm with `30 + L` extras at a rightmost module `r ∈ R`) |
| 30 extras at the end of a line of at least 34 modules are all to the right of `R` (own) | `Dock.extras_right` | PROVED (hypotheses: `S` finite, the worm at the end of the line, `R` not to the right of `r`) |
| the target is a start of the rule (own) | `Dock.target_started` | PROVED (hypotheses: `R` connected, `r ∈ R` rightmost) |
| `BirthStmt` | `birthStmt_of_seedStmt` | PROVED (CONDITIONAL: `SeedStmt`) |

No row of the survey is booked. Test before the proof (evidence only): the target was checked by program for
all 1600 residues of `r` modulo 40 (118 cells in the arm, connected, disjoint from the three blocks).

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Birth

open MobilityMatters.Assemble.Matter.Centralised.Parallel
open MobilityMatters.Problems (unit4 rot90)

namespace Dock

/-! ## Straight walks -/

/-- A walk inside `A` along a row. -/
theorem rch_row {A : Set Cell} {y : ℤ} (n : ℕ) : ∀ a : ℤ, (∀ x, a ≤ x → x ≤ a + n → ((x, y) : Cell) ∈ A) →
    Rch A (a, y) (a + n, y) := by
  induction n with
  | zero => intro a _; simpa using (Relation.ReflTransGen.refl : Rch A (a, y) (a, y))
  | succ n ih =>
    intro a h
    push_cast at h ⊢
    exact (ih a fun x h1 h2 => h x h1 (by omega)).tail
      ⟨WalkPot.adj_iff.2 (Or.inl ⟨by dsimp only; omega, rfl⟩), h _ (by omega) (by omega),
        h _ (by omega) (by omega)⟩

/-- A walk inside `A` along a column. -/
theorem rch_col {A : Set Cell} {x : ℤ} (n : ℕ) : ∀ a : ℤ, (∀ y, a ≤ y → y ≤ a + n → ((x, y) : Cell) ∈ A) →
    Rch A (x, a) (x, a + n) := by
  induction n with
  | zero => intro a _; simpa using (Relation.ReflTransGen.refl : Rch A (x, a) (x, a))
  | succ n ih =>
    intro a h
    push_cast at h ⊢
    exact (ih a fun y h1 h2 => h y h1 (by omega)).tail
      ⟨WalkPot.adj_iff.2 (Or.inr (Or.inl ⟨rfl, by dsimp only; omega⟩)), h _ (by omega) (by omega),
        h _ (by omega) (by omega)⟩

/-- To the right along a row. -/
theorem row_to {A : Set Cell} {y a b : ℤ} (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x ≤ b → ((x, y) : Cell) ∈ A) : Rch A (a, y) (b, y) := by
  obtain ⟨n, rfl⟩ := Int.le.dest hab
  exact rch_row n a h

/-- Up or down along a column. -/
theorem col_to {A : Set Cell} {x a b : ℤ}
    (h : ∀ y, (a ≤ y ∧ y ≤ b) ∨ (b ≤ y ∧ y ≤ a) → ((x, y) : Cell) ∈ A) : Rch A (x, a) (x, b) := by
  rcases le_total a b with hab | hab
  · obtain ⟨n, rfl⟩ := Int.le.dest hab
    exact rch_col n a fun y h1 h2 => h y (Or.inl ⟨h1, h2⟩)
  · obtain ⟨n, rfl⟩ := Int.le.dest hab
    exact rch_symm (rch_col n b fun y h1 h2 => h y (Or.inr ⟨h1, h2⟩))

/-! ## The worm goes out -/

/-- The converse of `Worm.grow`: an extra beside the head is counted to the rest. -/
theorem worm_shrink {M : ℕ} {S R : Set Cell} {r s : Cell} (h : Worm (M + 1) S R r) (hf : S.Finite)
    (hr : r ∈ R) (hs : s ∈ S) (hsR : s ∉ R) (hrs : grid.Adj r s) : Worm M S (insert s R) r := by
  have hE : S \ insert s R = (S \ R) \ {s} := by
    ext p
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    tauto
  have hc := Set.ncard_sdiff_singleton_add_one (show s ∈ S \ R from ⟨hs, hsR⟩) (hf.subset Set.sdiff_subset)
  rw [h.card] at hc
  obtain ⟨K, hK, hrK, hfull, hcov⟩ := h.cores
  refine ⟨h.conn, Small.conn_insert h.rest ⟨r, hr, hrs⟩, Set.insert_subset hs h.sub, ?_, K, hK, hrK, hfull,
    fun p hp => hcov p ⟨hp.1, fun h1 => hp.2 (Or.inr h1)⟩⟩
  rw [hE]
  omega

/-- The `L` cells to the right of `r`. -/
def line (r : Cell) (L : ℕ) : Set Cell := {p | p.2 = r.2 ∧ r.1 + 1 ≤ p.1 ∧ p.1 ≤ r.1 + L}

/-- **Out**: a worm at a rightmost module goes `L` cells to the right and leaves a line there. -/
theorem walk_out (hP : PushStmt) (L : ℕ) : ∃ K : ℕ, ∀ (S R : Set Cell) (r : Cell), S.Finite →
    Worm (30 + L) S R r → r ∈ R → (∀ p ∈ R, p.1 ≤ r.1) →
    ∃ (T : ℕ) (S' : Set Cell), ParRun T S S' ∧ Worm 30 S' (R ∪ line r L) (r.1 + L, r.2) ∧
      T ≤ K * S.ncard + K := by
  induction L with
  | zero =>
    refine ⟨0, fun S R r _ hw _ _ => ⟨0, S, ParRun.nil S, ?_, Nat.zero_le _⟩⟩
    have h1 : R ∪ line r 0 = R := by
      refine Set.union_eq_left.2 fun p hp => ?_
      have h2 := hp.2.1
      have h3 := hp.2.2
      push_cast at h3
      omega
    have h2 : ((r.1 + ((0 : ℕ) : ℤ), r.2) : Cell) = r := Prod.ext (by simp) rfl
    rw [h1, h2]
    exact hw
  | succ L ih =>
    obtain ⟨K₁, h1⟩ := ih
    obtain ⟨K₂, h2⟩ := walkStmt hP (30 + L) (by omega)
    refine ⟨K₁ + K₂, fun S R r hf hw hr hmax => ?_⟩
    have hrs : grid.Adj r (r.1 + 1, r.2) := WalkPot.adj_iff.2 (Or.inl ⟨rfl, rfl⟩)
    have hsS : ((r.1 + 1, r.2) : Cell) ∈ S := by
      obtain ⟨K, -, hrK, hfull, -⟩ := hw.cores
      exact hfull r hrK (WalkPot.nb_iff.2 (by dsimp only; omega))
    have hsR : ((r.1 + 1, r.2) : Cell) ∉ R := fun h => by
      have := hmax _ h
      dsimp only at this
      omega
    obtain ⟨T₁, S₁, a1, w1, t1⟩ := h2 S _ r (r.1 + 1, r.2) hf (worm_shrink hw hf hr hsS hsR hrs) (Or.inl rfl)
    obtain ⟨c1, f1, -⟩ := ParRun.keep a1 hw.conn hf
    obtain ⟨T₂, S₂, a2, w2, t2⟩ := h1 S₁ _ (r.1 + 1, r.2) f1 w1 (Or.inl rfl) (by
      rintro p (rfl | hp)
      · exact le_rfl
      · have := hmax p hp
        dsimp only
        omega)
    refine ⟨T₁ + T₂, S₂, a1.append a2, ?_, ?_⟩
    · have e1 : insert ((r.1 + 1, r.2) : Cell) R ∪ line (r.1 + 1, r.2) L = R ∪ line r (L + 1) := by
        ext ⟨x, y⟩
        simp only [line, Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, Prod.mk.injEq]
        push_cast
        constructor
        · rintro ((h | h) | h)
          · exact Or.inr (by omega)
          · exact Or.inl h
          · exact Or.inr (by omega)
        · rintro (h | h)
          · exact Or.inl (Or.inr h)
          · by_cases hx : x = r.1 + 1
            · exact Or.inl (Or.inl ⟨hx, h.1⟩)
            · exact Or.inr (by omega)
      have e2 : ((r.1 + 1 + (L : ℤ), r.2) : Cell) = (r.1 + ((L + 1 : ℕ) : ℤ), r.2) :=
        Prod.ext (by push_cast; ring) rfl
      rw [e1] at w2
      dsimp only at w2
      rwa [e2] at w2
    · rw [c1] at t2
      have : (K₁ + K₂) * S.ncard + (K₁ + K₂) = (K₁ * S.ncard + K₁) + (K₂ * S.ncard + K₂) := by ring
      omega

/-- A connected set meets every column between two of its cells. -/
theorem meets_column {K : Set Cell} {k v : Cell} (hk : k ∈ K) (h : Rch K k v) :
    ∀ c : ℤ, k.1 ≤ c → c ≤ v.1 → ∃ q ∈ K, q.1 = c := by
  induction h with
  | refl => exact fun c h1 h2 => ⟨k, hk, by omega⟩
  | @tail v v' _ hl ih =>
    intro c h1 h2
    by_cases hc : c ≤ v.1
    · exact ih c h1 hc
    · have := WalkPot.adj_iff.1 hl.1
      exact ⟨v', hl.2.2, by omega⟩

/-- **All extras are out**: 30 extras at the end of a line of at least 34 modules are to the right of `R`. -/
theorem extras_right {S R : Set Cell} {r : Cell} {L : ℕ} (hL : 34 ≤ L) (hf : S.Finite)
    (hw : Worm 30 S (R ∪ line r L) (r.1 + L, r.2)) (hmax : ∀ p ∈ R, p.1 ≤ r.1) :
    ∀ p ∈ S \ (R ∪ line r L), r.1 + 1 ≤ p.1 := by
  intro p hp
  by_contra hlt
  obtain ⟨K, hK, htK, hfull, hcov⟩ := hw.cores
  obtain ⟨k, hk, k', hkk', hpk⟩ := hcov p hp
  have hk1 : k.1 ≤ r.1 + 2 := by
    have h1 := WalkPot.nb_iff.1 hpk
    rcases hkk' with rfl | h2
    · omega
    · have := WalkPot.adj_iff.1 h2
      omega
  have hex : ∀ i : ℕ, ∃ y : ℤ, i < 31 → ((r.1 + 3 + i, y) : Cell) ∈ S \ (R ∪ line r L) := by
    intro i
    by_cases hi : i < 31
    swap
    · exact ⟨0, fun h => absurd h hi⟩
    obtain ⟨q, hq, hqc⟩ := meets_column hk (rch_of_conn hK hk htK) (r.1 + 3 + i) (by omega)
      (by dsimp only; omega)
    have hout : ∀ y, y ≠ r.2 → ((r.1 + 3 + i, y) : Cell) ∉ R ∪ line r L := by
      rintro y hy (h | h)
      · have := hmax _ h
        dsimp only at this
        omega
      · exact hy h.1
    by_cases hy : q.2 = r.2
    · exact ⟨q.2 + 1, fun _ => ⟨hfull q hq (WalkPot.nb_iff.2 (by dsimp only; omega)), hout _ (by omega)⟩⟩
    · exact ⟨q.2, fun _ => ⟨hfull q hq (WalkPot.nb_iff.2 (by dsimp only; omega)), hout _ hy⟩⟩
  choose f hfm using hex
  have hinj : Set.InjOn (fun i : ℕ => ((r.1 + 3 + i, f i) : Cell)) (Finset.range 31 : Set ℕ) := by
    intro i _ j _ hij
    have := congrArg Prod.fst hij
    dsimp only at this
    omega
  have h1 := Set.ncard_le_ncard (s := (fun i : ℕ => ((r.1 + 3 + i, f i) : Cell)) '' (Finset.range 31 : Set ℕ))
    (t := S \ (R ∪ line r L)) (by
      rintro _ ⟨i, hi, rfl⟩
      exact hfm i (Finset.mem_range.1 (Finset.mem_coe.1 hi))) (hf.subset Set.sdiff_subset)
  rw [hinj.ncard_image, Set.ncard_coe_finset, Finset.card_range, hw.card] at h1
  omega

/-! ## The target -/

/-- The bodies of the blocks `b` and of the next two on the right. -/
def three (b : Cell) : Set Cell := body b ∪ body (b.1 + 1, b.2) ∪ body (b.1 + 2, b.2)

theorem mem_three {b p : Cell} : p ∈ three b ↔ 40 * b.1 ≤ p.1 ∧ p.1 ≤ 40 * b.1 + 119 ∧ 40 * b.2 ≤ p.2 ∧
    p.2 ≤ 40 * b.2 + 39 ∧ ((p.2 = 40 * b.2 ∨ p.2 = 40 * b.2 + 39) → p.1 ≠ 40 * b.1 ∧ p.1 ≠ 40 * b.1 + 39 ∧
      p.1 ≠ 40 * b.1 + 40 ∧ p.1 ≠ 40 * b.1 + 79 ∧ p.1 ≠ 40 * b.1 + 80 ∧ p.1 ≠ 40 * b.1 + 119) := by
  simp only [three, body, blk, Set.mem_union, Set.mem_ofPred_eq]
  omega

theorem three_finite (b : Cell) : (three b).Finite := by
  refine ((Finset.Icc (40 * b.1) (40 * b.1 + 119) ×ˢ Finset.Icc (40 * b.2) (40 * b.2 + 39) :
    Finset (ℤ × ℤ)).finite_toSet).subset fun p hp => ?_
  have := mem_three.1 hp
  simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
  omega

/-- All triples of bodies have the same size. -/
theorem three_ncard (b : Cell) : (three b).ncard = (three (0, 0)).ncard := by
  have h : three b = (fun p : Cell => ((p.1 + 40 * b.1, p.2 + 40 * b.2) : Cell)) '' three (0, 0) := by
    ext p
    constructor
    · intro hp
      refine ⟨(p.1 - 40 * b.1, p.2 - 40 * b.2), ?_, Prod.ext (by simp) (by simp)⟩
      have := mem_three.1 hp
      rw [mem_three]
      dsimp only
      omega
    · rintro ⟨q, hq, rfl⟩
      have := mem_three.1 hq
      dsimp only at this
      rw [mem_three]
      dsimp only
      omega
  rw [h, Set.ncard_image_of_injective]
  intro p q hpq
  have h1 := congrArg Prod.fst hpq
  have h2 := congrArg Prod.snd hpq
  dsimp only at h1 h2
  exact Prod.ext (by omega) (by omega)

/-- The arm from `r` to the blocks: the row of `r`, and a part of the column before the blocks. -/
def arm (r : Cell) : Finset (ℤ × ℤ) :=
  Finset.Icc (r.1 + 1) (40 * (r.1 / 40 + 2) - 2) ×ˢ Finset.Icc r.2 r.2 ∪
    Finset.Icc (40 * (r.1 / 40 + 2) - 1) (40 * (r.1 / 40 + 2) - 1) ×ˢ
      Finset.Icc (40 * (r.2 / 40)) (40 * (r.2 / 40) + 118 - (40 * (r.1 / 40 + 2) - 1 - r.1))

theorem mem_arm {r p : Cell} : p ∈ arm r ↔
    (r.1 + 1 ≤ p.1 ∧ p.1 ≤ 40 * (r.1 / 40 + 2) - 2 ∧ p.2 = r.2) ∨
    (p.1 = 40 * (r.1 / 40 + 2) - 1 ∧ 40 * (r.2 / 40) ≤ p.2 ∧
      p.2 ≤ 40 * (r.2 / 40) + 118 - (40 * (r.1 / 40 + 2) - 1 - r.1)) := by
  simp only [arm, Finset.mem_union, Finset.mem_product, Finset.mem_Icc]
  omega

/-- **The arm has 118 cells**, for every `r`. -/
theorem arm_card (r : Cell) : (arm r).card = 118 := by
  rw [arm, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product]
  · simp only [Int.card_Icc]
    have e1 : (r.2 + 1 - r.2).toNat = 1 := by omega
    have e2 : (40 * (r.1 / 40 + 2) - 1 + 1 - (40 * (r.1 / 40 + 2) - 1)).toNat = 1 := by omega
    rw [e1, e2]
    omega
  · refine Finset.disjoint_left.2 fun p h1 h2 => ?_
    simp only [Finset.mem_product, Finset.mem_Icc] at h1 h2
    omega

/-- The first block of the target. -/
def first (r : Cell) : Cell := (r.1 / 40 + 2, r.2 / 40)

/-- The cells that the extras take at the end. -/
def goal (r : Cell) : Set Cell := (arm r : Set Cell) ∪ three (first r)

theorem goal_right {r p : Cell} (hp : p ∈ goal r) : r.1 + 1 ≤ p.1 := by
  rcases hp with hp | hp
  · have := mem_arm.1 (Finset.mem_coe.1 hp)
    omega
  · have := mem_three.1 hp
    dsimp only [first] at this
    omega

theorem goal_finite (r : Cell) : (goal r).Finite := (Finset.finite_toSet _).union (three_finite _)

theorem goal_ncard (r : Cell) : (goal r).ncard = 118 + (three (0, 0)).ncard := by
  rw [goal, Set.ncard_union_eq _ (Finset.finite_toSet _) (three_finite _), Set.ncard_coe_finset, arm_card,
    three_ncard]
  refine Set.disjoint_left.2 fun p h1 h2 => ?_
  have h3 := mem_arm.1 (Finset.mem_coe.1 h1)
  have h4 := mem_three.1 h2
  dsimp only [first] at h4
  omega

theorem rch_arm {R : Set Cell} {r p : Cell} (hr : r ∈ R) (hp : p ∈ arm r) :
    Rch (R ∪ (arm r : Set Cell)) r p := by
  have hin : ∀ q, q ∈ arm r → q ∈ R ∪ (arm r : Set Cell) := fun q h => Or.inr (Finset.mem_coe.2 h)
  have hrow : ∀ b, r.1 ≤ b → b ≤ 40 * (r.1 / 40 + 2) - 1 → Rch (R ∪ (arm r : Set Cell)) r (b, r.2) := by
    intro b h1 h2
    refine row_to (a := r.1) (y := r.2) h1 fun x h3 h4 => ?_
    by_cases hx : x = r.1
    · subst hx
      exact Or.inl hr
    · refine hin _ (mem_arm.2 ?_)
      dsimp only
      omega
  obtain ⟨x, y⟩ := p
  have h := mem_arm.1 hp
  dsimp only at h
  rcases h with ⟨h1, h2, rfl⟩ | ⟨rfl, h2, h3⟩
  · exact hrow x (by omega) (by omega)
  · refine (hrow _ (by omega) le_rfl).trans (col_to fun z hz => hin _ (mem_arm.2 ?_))
    dsimp only
    omega

/-- **The target is a start of the rule.** -/
theorem target_started {R : Set Cell} {r : Cell} (hR : ConnectedShape R) (hr : r ∈ R)
    (hmax : ∀ p ∈ R, p.1 ≤ r.1) : Started (R ∪ goal r) := by
  have hF : ∀ p ∈ R ∪ (arm r : Set Cell), Rch (R ∪ (arm r : Set Cell)) r p := by
    rintro p (hp | hp)
    · exact rch_mono Set.subset_union_left (rch_of_conn hR hr hp)
    · exact rch_arm hr (Finset.mem_coe.1 hp)
  have e : R ∪ goal r = (R ∪ (arm r : Set Cell)) ∪ three (first r) := (Set.union_assoc _ _ _).symm
  have hS : ConnectedShape (R ∪ goal r) := by
    rw [e]
    refine conn_of_rch (u := r) (Or.inl (Or.inl hr)) ?_
    rintro p (hp | hp)
    · exact rch_mono Set.subset_union_left (hF p hp)
    obtain ⟨x, y⟩ := p
    have h := mem_three.1 hp
    dsimp only [first] at h
    have hdoor : ((40 * (r.1 / 40 + 2) - 1, 40 * (r.2 / 40) + 20) : Cell) ∈ arm r :=
      mem_arm.2 (by dsimp only; omega)
    refine ((rch_mono Set.subset_union_left (rch_arm hr hdoor)).trans
      (row_to (b := x) (by omega) fun z h1 h2 => ?_)).trans (col_to fun z hz => ?_)
    · by_cases hz : z = 40 * (r.1 / 40 + 2) - 1
      · subst hz
        exact Or.inl (Or.inr (Finset.mem_coe.2 hdoor))
      · refine Or.inr (mem_three.2 ?_)
        dsimp only [first]
        omega
    · refine Or.inr (mem_three.2 ?_)
      dsimp only [first]
      omega
  refine ⟨hS, R ∪ (arm r : Set Cell), first r, ((first r).1 + 1, (first r).2), ((first r).1 + 2, (first r).2),
    Or.inr (conn_of_rch (Or.inl hr) hF), WalkPot.adj_iff.2 (Or.inl ⟨rfl, rfl⟩),
    WalkPot.adj_iff.2 (Or.inl ⟨by dsimp only; omega, rfl⟩), fun h => ?_, ?_, e⟩
  · have := congrArg Prod.fst h
    dsimp only at this
    omega
  · refine Set.disjoint_left.2 fun p h1 h2 => ?_
    have h3 : p.1 ≤ 40 * (r.1 / 40 + 2) - 1 := by
      rcases h1 with h1 | h1
      · have := hmax p h1
        omega
      · have := mem_arm.1 (Finset.mem_coe.1 h1)
        omega
    simp only [blk, first, Set.mem_union, Set.mem_ofPred_eq] at h2
    omega

/-- Two cells to the right of `R` are joined outside `R`. -/
theorem right_rch {R : Set Cell} {X : ℤ} (hmax : ∀ p ∈ R, p.1 ≤ X) {y : ℤ} {p : Cell} (hp : X + 1 ≤ p.1) :
    Rch Rᶜ (X + 1, y) p := by
  have hin : ∀ q : Cell, X + 1 ≤ q.1 → q ∈ Rᶜ := fun q h1 h2 => by
    have := hmax q h2
    omega
  exact (row_to (b := p.1) hp fun x h1 _ => hin _ h1).trans
    (col_to (x := p.1) (b := p.2) fun z _ => hin _ hp)

end Dock

/-! ## The obligation -/

open Dock in
/-- **Dock**, the obligation of TwoBirth.lean as named there: a worm at a rightmost module of the rest reaches a
start of the rule in `O(n)` steps. -/
theorem dockStmt : DockStmt := by
  intro hP
  obtain ⟨β, hβ⟩ : ∃ β, β = (three (0, 0)).ncard := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := walk_out hP (88 + β)
  refine ⟨30 + (88 + β), by omega, 0, K + 2 ^ (30 + (88 + β) + 2) * 8, fun S R r hf hw hr hmax _ => ?_⟩
  obtain ⟨T₁, S₁, a1, w1, t1⟩ := hK S R r hf hw hr hmax
  obtain ⟨c1, f1, conn1⟩ := ParRun.keep a1 hw.conn hf
  have hRS : R ⊆ S₁ := Set.subset_union_left.trans w1.sub
  have hRf : R.Finite := hf.subset hw.sub
  have hun : R ∪ (S₁ \ R) = S₁ := Set.union_sdiff_cancel hRS
  have hright : ∀ p ∈ S₁ \ R, r.1 + 1 ≤ p.1 := by
    rintro p ⟨h1, h2⟩
    by_cases h3 : p ∈ line r (88 + β)
    · exact h3.2.1
    · exact extras_right (by omega) f1 w1 hmax p ⟨h1, fun h => h.elim h2 h3⟩
  have hcard := Set.ncard_sdiff_add_ncard_of_subset hRS f1
  have hcard' := hw.rest_ncard hf
  -- the component of the complement on the right of `R`
  obtain ⟨U, hU⟩ : ∃ U : Set Cell, U = {v | Rch Rᶜ (r.1 + 1, r.2) v} := ⟨_, rfl⟩
  have h0 : ((r.1 + 1, r.2) : Cell) ∈ Rᶜ := fun h => by
    have := hmax _ h
    dsimp only at this
    omega
  have hUR : ∀ p ∈ U, p ∉ R := fun p hp => by
    rw [hU] at hp
    exact Soak.rch_mem h0 hp
  have hcl : ∀ p ∈ U, ∀ q, grid.Adj p q → q ∈ R ∨ q ∈ U := by
    intro p hp q hpq
    by_cases hq : q ∈ R
    · exact Or.inl hq
    · right
      have hpR := hUR p hp
      rw [hU] at hp ⊢
      exact Relation.ReflTransGen.tail hp ⟨hpq, hpR, hq⟩
  have hcn : Soak.Cn U := by
    rw [hU]
    exact Soak.conn_cn (conn_part _)
  have hin : ∀ p : Cell, r.1 + 1 ≤ p.1 → p ∈ U := fun p hp => by
    rw [hU]
    exact right_rch hmax hp
  have hst := target_started hw.rest hr hmax
  obtain ⟨T₂, t2, a2⟩ := Soak.all_reach (N := S.ncard) (30 + (88 + β)) R U (S₁ \ R) (goal r) hRf hw.rest hcn
    hcl hUR (fun p hp => hin p (hright p hp)) (f1.subset Set.sdiff_subset) (by omega) (by rwa [hun])
    (fun p hp => hin p (goal_right hp)) (goal_finite r) (by rw [goal_ncard]; omega) hst.1 (by omega)
  rw [hun] at a2
  refine ⟨T₁ + T₂, _, a1.append a2, hst, ?_⟩
  generalize 2 ^ (30 + (88 + β) + 2) = A at t2 ⊢
  have : (K + A * 8) * S.ncard + (K + A * 8) = (K * S.ncard + K) + A * (8 * S.ncard) + A * 8 := by ring
  omega

/-- The obligation B of the second design with Push, Soak, Walk and Dock proved: only Seed is left. -/
theorem birthStmt_of_seedStmt (hSe : SeedStmt) : BirthStmt :=
  birthStmt_of_four pushStmt hSe walkStmt dockStmt

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Birth
