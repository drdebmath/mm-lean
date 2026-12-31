module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoPlan
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoWalk

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, second design: a dead corner module fills a hole

Hub task #7129, obligation **C** (`CornerStmt`) of the plan in TwoPlan.lean (#7110). **Our own schedule, not
the printed one** of [Michail2019Transformation] Theorem 19 (p. 32). The idea of moving modules as holes
inside a thick body is that of Akitaya, Fekete, Kramer, Molaei, Rieck, Stock, Wallner, *Sliding Squares in
Parallel*, arXiv 2412.05523v2.

| source | Lean name | status |
|---|---|---|
| obligation C as named in TwoPlan.lean (own), with 126 moves | `cornerStmt` | PROVED (no hypothesis; the premises on `S`, `X`, `A`, `B`, `q`, `g` are those inside the statement `CornerStmt`) |
| the hole walks to the cell diagonal to the corner, 124 moves (own) | `corner_walk` | PROVED (premises: `A` thick, body of `B` full, module at the corner) |
| the other modules stay linked near the corner (own) | `corner_link` | PROVED (premises: those of `CornerStmt` on `S`, `X`, `A`, `B`) |

No row of the survey is booked. The other obligations of the plan are not touched, and nothing here uses the
invariant `Ok`.

**Proof.** Let `g` be the corner, and let `sx`, `sy` be the signs that point from `g` into the block `B`.
1. The hole walks from `q` to `z = g + (sx, sy)`: two cells left, two cells down, then along a row and a
   column (`A` and `B` side by side) or a column and a row (one above the other). All nine cells around
   every cell of the path are full, so `row_run` and `col_run` of TwoHop.lean apply.
2. The module at `n = g + (0, sy)` slides into `z`, along `g + (0, 2 sy)`.
3. The module at `g` slides into `n`, along `g + (sx, 0)`. Now `q` is filled and only `g` is empty.

In 2 and 3 a module outside `B` may be adjacent to the module that moves. It stays linked with the centre of
`A` (`corner_link`): follow its path in `(S \ blk B) ∪ X` until it first enters `B`. The cell where it
enters is a border cell of `B` and lies in `X`, so it is not `g`, `n` or `z`, and it is linked with the
centre of `A` through the full body of `B`. This detour can be long, so the window is the whole plane.

The premise `ConnectedShape S` of `CornerStmt` is not used: it follows from the others.

**Test before the proof** (evidence only): 2000 runs with side 40, for all four directions, all four corners
and all 81 spots, with empty spots in `A`, random modules outside `B` and random `X`. Every move was legal,
and the longest run had 118 moves.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Plan

open MobilityMatters.Assemble.Matter.Centralised.Parallel
open MobilityMatters.Problems (unit4 rot90)

/-! ## Links along rows and columns -/

/-- Two cells of a row are linked if all cells between them are in `R`. -/
theorem rch_row {R : Set Cell} (x x' y : ℤ)
    (h : ∀ t, (x ≤ t ∧ t ≤ x') ∨ (x' ≤ t ∧ t ≤ x) → ((t, y) : Cell) ∈ R) : Rch R (x, y) (x', y) := by
  have key : ∀ (n : ℕ) (a : ℤ), (∀ t, a ≤ t → t ≤ a + n → ((t, y) : Cell) ∈ R) →
      Rch R (a, y) (a + n, y) := by
    intro n a
    induction n with
    | zero => intro _; simpa using Relation.ReflTransGen.refl
    | succ n ih =>
      intro h
      refine (ih fun t h1 h2 => h t h1 (by push_cast; omega)).tail
        ⟨Birth.WalkPot.adj_iff.2 (Or.inl ⟨by push_cast; ring, rfl⟩), h _ (by omega) (by push_cast; omega),
          h _ (by push_cast; omega) le_rfl⟩
  rcases le_total x x' with hx | hx
  · have h1 := key (x' - x).toNat x fun t h1 h2 => h t (by omega)
    rwa [show x + ((x' - x).toNat : ℤ) = x' by omega] at h1
  · have h1 := key (x - x').toNat x' fun t h1 h2 => h t (by omega)
    rw [show x' + ((x - x').toNat : ℤ) = x by omega] at h1
    exact Birth.rch_symm h1

/-- Two cells of a column are linked if all cells between them are in `R`. -/
theorem rch_col {R : Set Cell} (x y y' : ℤ)
    (h : ∀ t, (y ≤ t ∧ t ≤ y') ∨ (y' ≤ t ∧ t ≤ y) → ((x, t) : Cell) ∈ R) : Rch R (x, y) (x, y') := by
  have key : ∀ (n : ℕ) (a : ℤ), (∀ t, a ≤ t → t ≤ a + n → ((x, t) : Cell) ∈ R) →
      Rch R (x, a) (x, a + n) := by
    intro n a
    induction n with
    | zero => intro _; simpa using Relation.ReflTransGen.refl
    | succ n ih =>
      intro h
      refine (ih fun t h1 h2 => h t h1 (by push_cast; omega)).tail
        ⟨Birth.WalkPot.adj_iff.2 (Or.inr (Or.inl ⟨rfl, by push_cast; ring⟩)),
          h _ (by omega) (by push_cast; omega), h _ (by push_cast; omega) le_rfl⟩
  rcases le_total y y' with hx | hx
  · have h1 := key (y' - y).toNat y fun t h1 h2 => h t (by omega)
    rwa [show y + ((y' - y).toNat : ℤ) = y' by omega] at h1
  · have h1 := key (y - y').toNat y' fun t h1 h2 => h t (by omega)
    rw [show y' + ((y - y').toNat : ℤ) = y by omega] at h1
    exact Birth.rch_symm h1

/-! ## The corner -/

/-- `(g₁, g₂)` is a corner of the block `B`, and `sx`, `sy` point from it into the block. -/
def IsCorner (B : Cell) (g₁ g₂ sx sy : ℤ) : Prop :=
  ((g₁ = 40 * B.1 ∧ sx = 1) ∨ (g₁ = 40 * B.1 + 39 ∧ sx = -1)) ∧
    ((g₂ = 40 * B.2 ∧ sy = 1) ∨ (g₂ = 40 * B.2 + 39 ∧ sy = -1))

theorem exists_isCorner {B g : Cell} (h : g ∈ blk B) (h' : g ∉ body B) :
    ∃ sx sy, IsCorner B g.1 g.2 sx sy := by
  have h1 : (g.1 = 40 * B.1 ∨ g.1 = 40 * B.1 + 39) ∧ (g.2 = 40 * B.2 ∨ g.2 = 40 * B.2 + 39) := by
    by_contra hn
    exact h' ⟨h, hn⟩
  rcases h1 with ⟨h1 | h1, h2 | h2⟩
  · exact ⟨1, 1, Or.inl ⟨h1, rfl⟩, Or.inl ⟨h2, rfl⟩⟩
  · exact ⟨1, -1, Or.inl ⟨h1, rfl⟩, Or.inr ⟨h2, rfl⟩⟩
  · exact ⟨-1, 1, Or.inr ⟨h1, rfl⟩, Or.inl ⟨h2, rfl⟩⟩
  · exact ⟨-1, -1, Or.inr ⟨h1, rfl⟩, Or.inr ⟨h2, rfl⟩⟩

/-- **The hole walks** from the spot `q` of the thick block `A` to the cell diagonal to the corner of `B`. -/
theorem corner_walk {S : Set Cell} {A B q : Cell} {g₁ g₂ sx sy : ℤ} (hAB : grid.Adj A B)
    (hA : Thick S A) (hB : body B ⊆ S) (hq : q ∈ spots A) (hc : IsCorner B g₁ g₂ sx sy)
    (hg : ((g₁, g₂) : Cell) ∈ S) :
    LocalRun 124 Set.univ (insert q S \ {q}) (insert q S \ {(g₁ + sx, g₂ + sy)}) := by
  obtain ⟨a₁, a₂⟩ := A
  obtain ⟨b₁, b₂⟩ := B
  obtain ⟨i, j, hi, hi', hj, hj', rfl⟩ := hq
  have hab := Birth.WalkPot.adj_iff.1 hAB
  simp only [IsCorner] at hc hab
  generalize hU : insert (40 * (a₁, a₂).1 + 4 * i, 40 * (a₁, a₂).2 + 4 * j) S = U
  simp only at hU ⊢
  have gA : ∀ c : Cell, c ∈ body (a₁, a₂) →
      (¬ (4 ∣ c.1 ∧ 4 ∣ c.2) ∨ (c.1 = 40 * a₁ + 4 * i ∧ c.2 = 40 * a₂ + 4 * j)) →
      c ∈ U ∧ c ∈ Set.univ := by
    intro c h1 h2
    refine ⟨?_, trivial⟩
    rw [← hU]
    rcases h2 with h2 | h2
    · exact Or.inr (mem_of_thick hA h1 h2)
    · exact Or.inl (Prod.ext h2.1 h2.2)
  have gB : ∀ c : Cell, (c ∈ body (b₁, b₂) ∨ (c.1 = g₁ ∧ c.2 = g₂)) → c ∈ U ∧ c ∈ Set.univ := by
    intro c h1
    refine ⟨?_, trivial⟩
    rw [← hU]
    rcases h1 with h1 | h1
    · exact Or.inr (hB h1)
    · have e : c = (g₁, g₂) := Prod.ext h1.1 h1.2
      rw [e]; exact Or.inr hg
  have r1 : LocalRun 2 Set.univ (U \ {(40 * a₁ + 4 * i, 40 * a₂ + 4 * j)})
      (U \ {(40 * a₁ + 4 * i - 2, 40 * a₂ + 4 * j)}) := by
    refine row_run 2 _ _ _ (by omega) (by omega) fun t ht c hc => gA c ?_ ?_
    · simp only [Near, body, blk, Set.mem_ofPred_eq] at hc ⊢
      omega
    · simp only [Near] at hc
      omega
  have r2 : LocalRun 2 Set.univ (U \ {(40 * a₁ + 4 * i - 2, 40 * a₂ + 4 * j)})
      (U \ {(40 * a₁ + 4 * i - 2, 40 * a₂ + 4 * j - 2)}) := by
    refine col_run 2 _ _ _ (by omega) (by omega) fun t ht c hc => gA c ?_ ?_
    · simp only [Near, body, blk, Set.mem_ofPred_eq] at hc ⊢
      omega
    · simp only [Near] at hc
      omega
  have hside : (a₂ = b₂ ∧ (b₁ = a₁ + 1 ∨ b₁ = a₁ - 1)) ∨ (a₁ = b₁ ∧ (b₂ = a₂ + 1 ∨ b₂ = a₂ - 1)) := by
    omega
  rcases hside with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
  · have r3 : LocalRun 80 Set.univ (U \ {(40 * a₁ + 4 * i - 2, 40 * a₂ + 4 * j - 2)})
        (U \ {(g₁ + sx, 40 * a₂ + 4 * j - 2)}) := by
      refine row_run 80 _ _ _ (by omega) (by omega) fun t ht c hc' => ?_
      simp only [Near] at hc'
      by_cases hin : 40 * a₁ ≤ c.1 ∧ c.1 ≤ 40 * a₁ + 39
      · refine gA c ?_ (by omega)
        simp only [body, blk, Set.mem_ofPred_eq]
        omega
      · refine gB c (Or.inl ?_)
        simp only [body, blk, Set.mem_ofPred_eq]
        omega
    have r4 : LocalRun 40 Set.univ (U \ {(g₁ + sx, 40 * a₂ + 4 * j - 2)})
        (U \ {(g₁ + sx, g₂ + sy)}) := by
      refine col_run 40 _ _ _ (by omega) (by omega) fun t ht c hc' => gB c ?_
      simp only [Near] at hc'
      by_cases he : c.1 = g₁ ∧ c.2 = g₂
      · exact Or.inr he
      · left
        simp only [body, blk, Set.mem_ofPred_eq]
        omega
    exact ((r1.append r2).append r3).append r4
  · have r3 : LocalRun 80 Set.univ (U \ {(40 * a₁ + 4 * i - 2, 40 * a₂ + 4 * j - 2)})
        (U \ {(40 * a₁ + 4 * i - 2, g₂ + sy)}) := by
      refine col_run 80 _ _ _ (by omega) (by omega) fun t ht c hc' => ?_
      simp only [Near] at hc'
      by_cases hin : 40 * a₂ ≤ c.2 ∧ c.2 ≤ 40 * a₂ + 39
      · refine gA c ?_ (by omega)
        simp only [body, blk, Set.mem_ofPred_eq]
        omega
      · refine gB c (Or.inl ?_)
        simp only [body, blk, Set.mem_ofPred_eq]
        omega
    have r4 : LocalRun 40 Set.univ (U \ {(40 * a₁ + 4 * i - 2, g₂ + sy)})
        (U \ {(g₁ + sx, g₂ + sy)}) := by
      refine row_run 40 _ _ _ (by omega) (by omega) fun t ht c hc' => gB c ?_
      simp only [Near] at hc'
      by_cases he : c.1 = g₁ ∧ c.2 = g₂
      · exact Or.inr he
      · left
        simp only [body, blk, Set.mem_ofPred_eq]
        omega
    exact ((r1.append r2).append r3).append r4

/-- The body of `B` lies in `R`, except perhaps the cells `n = g + (0, sy)` and `z = g + (sx, sy)`. -/
theorem corner_mem {S R : Set Cell} {B : Cell} {g₁ g₂ sx sy : ℤ} (hB : body B ⊆ S)
    (hc : IsCorner B g₁ g₂ sx sy)
    (hR : ∀ c ∈ S, c ≠ (g₁, g₂) → c ≠ (g₁, g₂ + sy) → c ≠ (g₁ + sx, g₂ + sy) → c ∈ R)
    {s t : ℤ} (hb : ((s, t) : Cell) ∈ body B) (h : (s ≠ g₁ ∧ s ≠ g₁ + sx) ∨ t ≠ g₂ + sy) :
    ((s, t) : Cell) ∈ R := by
  simp only [IsCorner] at hc
  refine hR _ (hB hb) ?_ ?_ ?_ <;> rw [ne_eq, Prod.mk.injEq] <;> rintro ⟨rfl, rfl⟩
  · exact hb.2 (by simp only; omega)
  · omega
  · omega

/-- The centres of `B` and `A` are linked. -/
theorem centre_link {S R : Set Cell} {A B : Cell} {g₁ g₂ sx sy : ℤ} (hAB : grid.Adj A B)
    (hA : Thick S A) (hB : body B ⊆ S) (hc : IsCorner B g₁ g₂ sx sy)
    (hR : ∀ c ∈ S, c ≠ (g₁, g₂) → c ≠ (g₁, g₂ + sy) → c ≠ (g₁ + sx, g₂ + sy) → c ∈ R) :
    Rch R (40 * B.1 + 22, 40 * B.2 + 22) (40 * A.1 + 22, 40 * A.2 + 22) := by
  have hc' := hc
  obtain ⟨a₁, a₂⟩ := A
  obtain ⟨b₁, b₂⟩ := B
  have hab := Birth.WalkPot.adj_iff.1 hAB
  simp only [IsCorner] at hc' hab
  have mA : ∀ s t : ℤ, ((s, t) : Cell) ∈ body (a₁, a₂) → (s = 40 * a₁ + 22 ∨ t = 40 * a₂ + 22) →
      ((s, t) : Cell) ∈ R := by
    intro s t h1 h2
    refine hR _ (mem_of_thick hA h1 (by simp only; omega)) ?_ ?_ ?_ <;>
      rw [ne_eq, Prod.mk.injEq] <;> simp only [body, blk, Set.mem_ofPred_eq] at h1 <;> omega
  have hside : (a₂ = b₂ ∧ (b₁ = a₁ + 1 ∨ b₁ = a₁ - 1)) ∨
      (a₁ = b₁ ∧ (b₂ = a₂ + 1 ∨ b₂ = a₂ - 1)) := by omega
  rcases hside with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
  · refine rch_row _ _ _ fun t ht => ?_
    by_cases hin : 40 * a₁ ≤ t ∧ t ≤ 40 * a₁ + 39
    · exact mA _ _ (by simp only [body, blk, Set.mem_ofPred_eq]; omega) (Or.inr rfl)
    · exact corner_mem hB hc hR (by simp only [body, blk, Set.mem_ofPred_eq]; omega) (by omega)
  · refine rch_col _ _ _ fun t ht => ?_
    by_cases hin : 40 * a₂ ≤ t ∧ t ≤ 40 * a₂ + 39
    · exact mA _ _ (by simp only [body, blk, Set.mem_ofPred_eq]; omega) (Or.inl rfl)
    · exact corner_mem hB hc hR (by simp only [body, blk, Set.mem_ofPred_eq]; omega) (by omega)

/-- A cell of `B` whose column does not meet `n` or `z` on the way to the middle row is linked with the
centre of `B`. -/
theorem col_link {S R : Set Cell} {B : Cell} {g₁ g₂ sx sy : ℤ} (hB : body B ⊆ S)
    (hc : IsCorner B g₁ g₂ sx sy)
    (hR : ∀ c ∈ S, c ≠ (g₁, g₂) → c ≠ (g₁, g₂ + sy) → c ≠ (g₁ + sx, g₂ + sy) → c ∈ R)
    {s t : ℤ} (h0 : ((s, t) : Cell) ∈ R) (hb : ((s, t) : Cell) ∈ blk B)
    (h : (s ≠ g₁ ∧ s ≠ g₁ + sx) ∨ (t ≠ g₂ ∧ t ≠ g₂ + sy)) :
    Rch R (s, t) (40 * B.1 + 22, 40 * B.2 + 22) := by
  have hc' := hc
  simp only [IsCorner] at hc'
  simp only [blk, Set.mem_ofPred_eq] at hb
  refine (rch_col s t (40 * B.2 + 22) fun u hu => ?_).trans (rch_row _ _ _ fun u hu => ?_)
  · by_cases he : u = t
    · rw [he]; exact h0
    · refine corner_mem hB hc hR ?_ ?_
      · simp only [body, blk, Set.mem_ofPred_eq]; omega
      · rcases h with h | h
        · exact Or.inl h
        · right; omega
  · exact corner_mem hB hc hR (by simp only [body, blk, Set.mem_ofPred_eq]; omega) (by omega)

/-- Inside `B`: every cell of `R` in the block `B`, except the two cells `n`, `z` near the corner, is linked
with the centre of `A`. -/
theorem corner_link_blk {S R : Set Cell} {A B : Cell} {g₁ g₂ sx sy : ℤ} (hAB : grid.Adj A B)
    (hA : Thick S A) (hB : body B ⊆ S) (hc : IsCorner B g₁ g₂ sx sy)
    (hR : ∀ c ∈ S, c ≠ (g₁, g₂) → c ≠ (g₁, g₂ + sy) → c ≠ (g₁ + sx, g₂ + sy) → c ∈ R)
    {p : Cell} (hp : p ∈ R) (hpB : p ∈ blk B) (hn : p ≠ (g₁, g₂ + sy)) (hz : p ≠ (g₁ + sx, g₂ + sy)) :
    Rch R p (40 * A.1 + 22, 40 * A.2 + 22) := by
  refine Relation.ReflTransGen.trans ?_ (centre_link hAB hA hB hc hR)
  obtain ⟨x, y⟩ := p
  by_cases hd : (x ≠ g₁ ∧ x ≠ g₁ + sx) ∨ (y ≠ g₂ ∧ y ≠ g₂ + sy)
  · exact col_link hB hc hR hp hpB hd
  have hc' := hc
  simp only [IsCorner] at hc'
  rw [ne_eq, Prod.mk.injEq] at hn hz
  obtain rfl : y = g₂ := by omega
  have b2 : ((g₁ + 2 * sx, y) : Cell) ∈ body B := by
    simp only [body, blk, Set.mem_ofPred_eq]; omega
  refine (rch_row x (g₁ + 2 * sx) y fun u hu => ?_).trans
    (col_link hB hc hR (corner_mem hB hc hR b2 (by omega)) b2.1 (by omega))
  by_cases he : u = x
  · rw [he]; exact hp
  · exact corner_mem hB hc hR (by simp only [body, blk, Set.mem_ofPred_eq]; omega) (by omega)

/-- **The other modules stay linked near the corner**: if `R` holds all modules of `S` except perhaps the
corner `g`, its neighbour `n = g + (0, sy)` and `z = g + (sx, sy)`, then every module in `R` other than `n`
and `z` is linked in `R` with the centre of `A`. -/
theorem corner_link {S X R : Set Cell} {A B : Cell} {g₁ g₂ sx sy : ℤ} (hAB : grid.Adj A B)
    (hA : Thick S A) (hB : body B ⊆ S) (hc : IsCorner B g₁ g₂ sx sy) (hX : X ⊆ S ∩ blk B)
    (hgX : ((g₁, g₂) : Cell) ∉ X) (hnX : ((g₁, g₂ + sy) : Cell) ∉ X)
    (hY : ConnectedShape ((S \ blk B) ∪ X))
    (hR : ∀ c ∈ S, c ≠ (g₁, g₂) → c ≠ (g₁, g₂ + sy) → c ≠ (g₁ + sx, g₂ + sy) → c ∈ R)
    {p : Cell} (hpS : p ∈ S) (hp : p ∈ R) (hn : p ≠ (g₁, g₂ + sy)) (hz : p ≠ (g₁ + sx, g₂ + sy)) :
    Rch R p (40 * A.1 + 22, 40 * A.2 + 22) := by
  by_cases hpB : p ∈ blk B
  · exact corner_link_blk hAB hA hB hc hR hp hpB hn hz
  have hab := Birth.WalkPot.adj_iff.1 hAB
  have hc' := hc
  simp only [IsCorner] at hc'
  have hcA : ((40 * A.1 + 22, 40 * A.2 + 22) : Cell) ∈ S := by
    refine mem_of_thick hA ?_ ?_
    · simp only [body, blk, Set.mem_ofPred_eq]; omega
    · simp only; omega
  have hcB : ((40 * A.1 + 22, 40 * A.2 + 22) : Cell) ∉ blk B := by
    simp only [blk, Set.mem_ofPred_eq]; omega
  have hout : ∀ c ∈ S, c ∉ blk B → c ∈ R := by
    intro c h1 h2
    refine hR c h1 ?_ ?_ ?_ <;> rintro rfl <;> refine h2 ?_ <;>
      simp only [blk, Set.mem_ofPred_eq] <;> omega
  have hYS : ∀ c ∈ (S \ blk B) ∪ X, c ∈ S := by
    rintro c (h | h)
    · exact h.1
    · exact (hX h).1
  have hw := rch_of_conn hY (Or.inl ⟨hpS, hpB⟩) (Or.inl ⟨hcA, hcB⟩)
  clear hpS hp hn hz
  revert hpB
  induction hw using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ => Relation.ReflTransGen.refl
  | @head a c hl _ ih =>
    intro haB
    have haR := hout a (hYS a hl.2.1) haB
    by_cases hcb : c ∈ blk B
    · have hcX : c ∈ X := hl.2.2.resolve_left fun h => h.2 hcb
      have h1 : c ≠ (g₁, g₂) := fun e => hgX (e ▸ hcX)
      have h2 : c ≠ (g₁, g₂ + sy) := fun e => hnX (e ▸ hcX)
      have h3 : c ≠ (g₁ + sx, g₂ + sy) := by
        rintro rfl
        have h4 := Birth.WalkPot.adj_iff.1 hl.1
        refine haB ?_
        simp only [blk, Set.mem_ofPred_eq] at h4 ⊢
        omega
      have hcR := hR c (hX hcX).1 h1 h2 h3
      exact Relation.ReflTransGen.head ⟨hl.1, haR, hcR⟩ (corner_link_blk hAB hA hB hc hR hcR hcb h2 h3)
    · exact Relation.ReflTransGen.head ⟨hl.1, haR, hout c (hYS c hl.2.2) hcb⟩ (ih hcb)

/-- A slide in the whole plane: the target is empty, the two support cells are full, and all neighbours of
the module are linked with one cell without it. -/
theorem slide_univ {V : Set Cell} {a b d u : Cell} (hd : d ∈ unit4)
    (hb : b = a + rot90 d ∨ b = a + -rot90 d) (ha : a ∈ V) (hbV : b ∉ V) (h1 : a + d ∈ V)
    (h2 : b + d ∈ V) (hu : ∀ p ∈ V, grid.Adj p a → Rch (V \ {a}) p u) : LocMv V Set.univ a b d := by
  have cd := mem_unit4_iff.1 hd
  have hr : rot90 d ∈ unit4 := by rw [mem_unit4_iff]; simp only [rot90]; omega
  have hr' : -rot90 d ∈ unit4 := by
    rw [mem_unit4_iff]; simp only [rot90, Prod.fst_neg, Prod.snd_neg]; omega
  have hadj : grid.Adj a b := by
    rcases hb with hb | hb
    · exact ⟨_, hr, hb⟩
    · exact ⟨_, hr', hb⟩
  refine ⟨ha, ⟨hd, ?_, ?_, ?_⟩, Set.subset_univ _, Set.subset_univ _, fun _ _ => trivial, ?_⟩
  · rcases hb with hb | hb
    · exact ⟨_, Or.inl rfl, Or.inl hb⟩
    · exact ⟨_, Or.inr rfl, Or.inl hb⟩
  · rintro c (hc | ⟨-, hc⟩)
    · rw [hc]
      exact ⟨h1, cell_ne (by simp only [Prod.fst_add, Prod.snd_add]; omega)⟩
    · rw [hc]
      refine ⟨h2, cell_ne ?_⟩
      rcases hb with rfl | rfl <;>
        simp only [rot90, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> omega
  · refine Set.disjoint_left.2 ?_
    rintro c (hc | hc | ⟨hn, -⟩) hc'
    · exact hc'.2 hc
    · rw [hc] at hc'; exact hbV hc'.1
    · exact hn hadj
  · intro p q hp hq hpa hqa
    rw [Set.inter_univ]
    exact (hu p hp hpa).trans (Birth.rch_symm (hu q hq hqa))

/-- **Obligation C** of the plan, exactly as named in TwoPlan.lean, with 126 moves. -/
theorem cornerStmt : CornerStmt := by
  refine ⟨126, fun S X A B q g hAB hA hB hq hqS hg hgB hgb hX hgX hnX _ hY => ?_⟩
  obtain ⟨sx, sy, hc⟩ := exists_isCorner hgB hgb
  obtain ⟨g₁, g₂⟩ := g
  simp only at hc
  have hc' := hc
  simp only [IsCorner] at hc'
  have hab := Birth.WalkPot.adj_iff.1 hAB
  have inB : ∀ s t : ℤ, 40 * B.1 ≤ s → s < 40 * B.1 + 40 → 40 * B.2 ≤ t → t < 40 * B.2 + 40 →
      ¬ ((s = 40 * B.1 ∨ s = 40 * B.1 + 39) ∧ (t = 40 * B.2 ∨ t = 40 * B.2 + 39)) →
      ((s, t) : Cell) ∈ S := fun s t h1 h2 h3 h4 h5 => hB ⟨⟨h1, h2, h3, h4⟩, h5⟩
  have hnS : ((g₁, g₂ + sy) : Cell) ∈ S := inB _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have hzS : ((g₁ + sx, g₂ + sy) : Cell) ∈ S :=
    inB _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have hmS : ((g₁ + sx, g₂) : Cell) ∈ S := inB _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have hkS : ((g₁, g₂ + sy + sy) : Cell) ∈ S :=
    inB _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have hlS : ((g₁ + sx, g₂ + sy + sy) : Cell) ∈ S :=
    inB _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have hnX' : ((g₁, g₂ + sy) : Cell) ∉ X := by
    refine hnX _ ⟨?_, ?_, ?_, ?_⟩ (Birth.WalkPot.adj_iff.2 ?_) <;> (try simp only [true_and]) <;> omega
  have ne1 : ((g₁, g₂ + sy) : Cell) ≠ (g₁ + sx, g₂ + sy) := by rw [ne_eq, Prod.mk.injEq]; omega
  have ne2 : ((g₁, g₂ + sy + sy) : Cell) ≠ (g₁ + sx, g₂ + sy) := by rw [ne_eq, Prod.mk.injEq]; omega
  have ne3 : ((g₁ + sx, g₂ + sy + sy) : Cell) ≠ (g₁ + sx, g₂ + sy) := by
    rw [ne_eq, Prod.mk.injEq]; omega
  have ne4 : ((g₁, g₂) : Cell) ≠ (g₁, g₂ + sy) := by rw [ne_eq, Prod.mk.injEq]; omega
  have ne5 : ((g₁ + sx, g₂) : Cell) ≠ (g₁, g₂ + sy) := by rw [ne_eq, Prod.mk.injEq]; omega
  -- a cell of `U` next to a cell of `B` is a module of `S`
  have hqn : ∀ p a : Cell, p ∈ insert q S → a ∈ blk B → grid.Adj p a → p ∈ S := by
    rintro p a (rfl | h) haB hpa
    · exfalso
      obtain ⟨i, j, h1, h2, h3, h4, rfl⟩ := hq
      have h5 := Birth.WalkPot.adj_iff.1 hpa
      simp only [blk, Set.mem_ofPred_eq] at haB h5
      omega
    · exact h
  have w1 := corner_walk hAB hA hB hq hc hg
  have sS : ∀ c ∈ S, c ∈ insert q S := fun c h => Or.inr h
  -- the module at `n` slides into the hole `z`
  have w2 : LocalRun 1 Set.univ (insert q S \ {(g₁ + sx, g₂ + sy)}) (insert q S \ {(g₁, g₂ + sy)}) := by
    refine run_of_loc (d := (0, sy)) (sS _ hzS)
      (slide_univ (u := (40 * A.1 + 22, 40 * A.2 + 22)) ?_ ?_ ⟨sS _ hnS, ?_⟩ (fun h => h.2 rfl) ?_ ?_ ?_)
    · rw [mem_unit4_iff]; simp only [true_and]; omega
    · simp only [rot90, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]; omega
    · exact ne1
    · rw [Prod.mk_add_mk, add_zero]
      exact ⟨sS _ hkS, ne2⟩
    · rw [Prod.mk_add_mk, add_zero]
      exact ⟨sS _ hlS, ne3⟩
    · intro p hp hpa
      refine corner_link (R := (insert q S \ {(g₁ + sx, g₂ + sy)}) \ {(g₁, g₂ + sy)}) hAB hA hB hc hX
        hgX hnX' hY (fun c h1 _ h3 h4 => ⟨⟨sS c h1, h4⟩, h3⟩)
        (hqn p _ hp.1 ?_ hpa) ⟨hp, hpa.ne⟩ hpa.ne hp.2
      simp only [blk, Set.mem_ofPred_eq]; omega
  -- the corner module slides into the hole `n`
  have w3 : LocalRun 1 Set.univ (insert q S \ {(g₁, g₂ + sy)}) (insert q S \ {(g₁, g₂)}) := by
    refine run_of_loc (d := (sx, 0)) (sS _ hnS)
      (slide_univ (u := (40 * A.1 + 22, 40 * A.2 + 22)) ?_ ?_ ⟨sS _ hg, ?_⟩ (fun h => h.2 rfl) ?_ ?_ ?_)
    · rw [mem_unit4_iff]; simp only [and_true]; omega
    · simp only [rot90, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]; omega
    · exact ne4
    · rw [Prod.mk_add_mk, add_zero]
      exact ⟨sS _ hmS, ne5⟩
    · rw [Prod.mk_add_mk, add_zero]
      exact ⟨sS _ hzS, ne1.symm⟩
    · intro p hp hpa
      refine corner_link (R := (insert q S \ {(g₁, g₂ + sy)}) \ {(g₁, g₂)}) hAB hA hB hc hX
        hgX hnX' hY (fun c h1 h2 h3 _ => ⟨⟨sS c h1, h3⟩, h2⟩)
        (hqn p _ hp.1 hgB hpa) ⟨hp, hpa.ne⟩ hp.2 ?_
      rintro rfl
      have h5 := Birth.WalkPot.adj_iff.1 hpa
      simp only at h5
      omega
  have e0 : insert q S \ {q} = S := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd h h'
      · exact h
    · exact fun h => ⟨Or.inr h, fun e => hqS (e ▸ h)⟩
  have e1 : insert q S \ {((g₁, g₂) : Cell)} = insert q (S \ {(g₁, g₂)}) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, h'⟩
    · rintro (h | ⟨h, h'⟩)
      · exact ⟨Or.inl h, fun e => hqS (by rw [← h, e]; exact hg)⟩
      · exact ⟨Or.inr h, h'⟩
  rw [e0] at w1
  rw [e1] at w3
  exact (w1.append w2).append w3

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Plan
