module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesignTwo
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, second design: the birth of the three thick blocks

Hub task #7109 (design of the obligation B, `BirthStmt`, of CompactDesignTwo.lean, #7018). **Our own
schedule, not the printed one** of [Michail2019Transformation] Theorem 19 (p. 32). The idea of moving
modules as holes inside a thick body is that of Akitaya, Fekete, Kramer, Molaei, Rieck, Stock, Wallner,
*Sliding Squares in Parallel*, arXiv 2412.05523v2.

**The rule.** One module moves at a time. The shape is `S = R ∪ E`: a connected *rest* `R` and the *extra*
modules `E = S \ R`. A *worm* with `M` extras (`Worm`) is a connected set `K` of *cores*, cells whose
`3 x 3` square `nb` is full, such that every extra lies in the square of a core or of a neighbour of a core.

1. **Peel** (proved, `peel`): a large shape is `R ∪ H` with `R` and `H` connected and `C ≤ |H| ≤ 3C`.
2. **Soak** (`SoakStmt`): `H` lies in one component `U` of the complement of `R`. Its modules walk one by one
   along the contour of a face, and fill `U` around a cell `k` next to `R`. A walk never leaves its face.
3. **Seed** (`SeedStmt`): on a geodesic of filled cells of `U` a square lacks at most the outer corner of a
   turn. Two bad turns are not two steps apart on three turns in a row, since the wall cell between them would
   be alone in `R`. So there is a full square; the next ones are completed by local moves, and Soak fills the
   hole again. This gives a worm with 30 extras.
4. **Push** (`PushStmt`): next to two adjacent full squares any missing cell of the next square can be
   filled at the cost of a hole at the nearer core, whatever is around. By `ParRun.symm` the same moves
   backwards take any extra next to `K` out. In between the hole slides along `K`.
5. **Walk** (`WalkStmt`): the worm goes along a path inside `R`, starting at a core near `R` (otherwise it can
   lose contact with `R`). A new core needs at most three cells, taken from the farthest extras.
   *Potential*: the sum over the extras of the distance behind the head. A fill of cost `D` lowers it by `D`,
   a step of the head raises it by at most `M`. So a walk has `O(M n)` steps.
6. **Growth** (proved, `Worm.grow`, `exists_grown`): walk to a module `r` of `R` such that `R \ {r}` is
   connected, and count `r` as an extra. No module is carried anywhere.
7. **Dock** (`DockStmt`): from a rightmost module of `R` the worm goes on into the empty half plane and fills
   the three bodies two block columns further right; the other extras stay on the way and join the rest.

| Source | Lean name | Status |
|---|---|---|
| B of #7018 (own), for [Michail2019Transformation] Thm 19 p. 32 | `birthStmt_of_worm` | PROVED (CONDITIONAL: `PushStmt`, `SoakStmt`, `SeedStmt`, `WalkStmt`, `DockStmt`) |
| Soak, a region is filled by its own modules (own) | `SoakStmt` | PROVED (`soakStmt` in TwoSoak.lean) |
| Dock, the worm builds the three bodies (own) | `DockStmt` | PROVED (`dockStmt` in TwoDock.lean) |
| Seed, the first 30 extras (own) | `SeedStmt` | PROVED (`seedStmt` in TwoSeed.lean) |
| Walk, a worm reaches every module of the rest in `O(n)` steps (own) | `WalkStmt` | PROVED (`walkStmt` in TwoWalk.lean) |
| Push, the local step (own) | `PushStmt` | PROVED (`pushStmt` in TwoPush.lean) |
| a run backwards is a run (own) | `ParRun.symm` | PROVED |
| a connected part of size `C` to `3C` with connected complement (own) | `peel` | PROVED |
| a module whose removal keeps the shape connected | `exists_noncut` | PROVED |
| growth of a worm by one extra (own) | `Worm.grow` | PROVED |
| growth of a worm to any fixed number of extras (own) | `exists_grown` | PROVED (CONDITIONAL: `PushStmt`, `WalkStmt`) |

## Proof tasks (flat, hardest first; each uses only the definitions of this file)

1. `SoakStmt` (PROVED, `soakStmt` in TwoSoak.lean). Induct on the sum of the levels (`Lv`) of the extras. A single walk to a lower cell is not
   always possible: the mouth of a corridor may be filled. Then a chain of modules shifts, each into the
   cell the one before has left, and a far module fills the last cell; sometimes a module must first be
   hung elsewhere. This case analysis is the open part. Contour walks: `routeLegal` (DesignRoute.lean).
2. `DockStmt` (PROVED, `dockStmt` in TwoDock.lean; uses `PushStmt`). First walk back along `R` until all extras are near `R`, then return. That
   is what the hypothesis `N ≤ |R|` is for.
3. `SeedStmt` (PROVED, `seedStmt` in TwoSeed.lean; uses `PushStmt`, `SoakStmt`). The geometry of turns above, the repair of the first bad turn
   (at most 6 moves), and the choice of 30 cores of which no two are neighbours, also not diagonally.
4. `WalkStmt` (PROVED, `walkStmt` in TwoWalk.lean; uses `PushStmt`). The potential argument; remove leaves of a spanning tree of `K`.
5. `PushStmt` (PROVED, `pushStmt` in TwoPush.lean). Finite: the straight and the turning case, up to symmetry; at most 10 moves.

## Tests (evidence, not proof; programs and numbers in the notes of hub task #7109)

`PushStmt`: all surroundings, no failure. The repair in `SeedStmt`: all 262144 surroundings, no failure.
`SoakStmt`: all splits of all shapes with at most 9 modules and of one eighth of those with 10, with at most 6
extras (5, except 6 for shapes with 9 or 10 modules), no failure.  These tests had at most 6 extras, whereas
`SoakStmt` asks for `(2 * ρ + 1) ^ 2 ≤ E.ncard` extras, so they fall below the size the statement requires. The whole rule with blocks of side 6, from the shape to `Started`: 93 runs on 19 shapes and
55 random tiles, every step checked by an independent program. Longer runs, checked only by the program
itself: `T / n` stays below 190 on lines, spirals, combs and staircases of up to 4705 modules when the nearest
suitable module is taken in 6; with random modules it was up to 3001 (line of 501 modules). Not run: side 40, and
the search program for bad shapes of hub task #7010.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Birth

open MobilityMatters.Assemble.Matter.Centralised.Parallel
open MobilityMatters.Problems (unit4 rot90)

/-! ## Runs backwards -/

/-- A parallel step from a connected shape can be undone. -/
theorem parStep_symm {S S' : Set Cell} (h : ParStep S S') (hS : ConnectedShape S) : ParStep S' S := by
  rcases h with h | ⟨-, h⟩
  · exact Or.inr ⟨hS, h⟩
  · exact Or.inl h

theorem parStep_conn {S S' : Set Cell} (h : ParStep S S') (hS : ConnectedShape S) :
    ConnectedShape S' := by
  rcases h with h | ⟨h, -⟩
  · exact h.conn hS
  · exact h

/-- **A run from a connected shape can be run backwards.** -/
theorem ParRun.symm {T : ℕ} {S G : Set Cell} (h : ParRun T S G) : ConnectedShape S → ParRun T G S := by
  induction h with
  | nil S => exact fun _ => ParRun.nil S
  | cons h1 _ ih =>
    intro hS
    exact (ih (parStep_conn h1 hS)).append (ParRun.cons (parStep_symm h1 hS) (ParRun.nil _))

/-- A run keeps the number of modules, and the shape stays finite and connected. -/
theorem ParRun.keep {T : ℕ} {S G : Set Cell} (h : ParRun T S G) (hS : ConnectedShape S)
    (hf : S.Finite) : G.ncard = S.ncard ∧ G.Finite ∧ ConnectedShape G := by
  obtain ⟨⟨x, hx⟩, hG⟩ := parRun_good h hS hf
  exact ⟨(goodRun_ncard hx).1, (goodRun_ncard hx).2, hG⟩

/-! ## Connection -/

theorem rch_symm {R : Set Cell} {u v : Cell} (h : Rch R u v) : Rch R v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hl ih => exact Relation.ReflTransGen.head ⟨hl.1.symm, hl.2.2, hl.2.1⟩ ih

/-- The part of `R` that is connected with `b` inside `R` is connected. -/
theorem conn_part {R : Set Cell} (b : Cell) : ConnectedShape {v | Rch R b v} := by
  refine conn_of_rch (u := b) Relation.ReflTransGen.refl fun v hv => ?_
  have hv' : Rch R b v := hv
  clear hv
  induction hv' with
  | refl => exact Relation.ReflTransGen.refl
  | @tail v v' h1 hl ih =>
    exact Relation.ReflTransGen.tail ih ⟨hl.1, h1, Relation.ReflTransGen.tail h1 hl⟩

/-- Some module of a finite connected shape with at least two modules can be taken away without
disconnecting the others. -/
theorem exists_noncut {R : Set Cell} (hR : ConnectedShape R) (hf : R.Finite) (h2 : 2 ≤ R.ncard) :
    ∃ r ∈ R, ConnectedShape (R \ {r}) := by
  have : Finite R := hf
  have : Nontrivial R := by
    obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard (hs := hf)).1 h2
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h)⟩
  obtain ⟨v, hv⟩ := SimpleGraph.Connected.exists_connected_induce_compl_singleton_of_finite_nontrivial
    (show (inducedGrid R).Connected from hR)
  refine ⟨v.1, v.2, ?_⟩
  have hin : ∀ y : ({v}ᶜ : Set R), y.1.1 ∈ R \ {v.1} := fun y =>
    ⟨y.1.2, fun h => y.2 (Subtype.ext h)⟩
  have key : ∀ (y z : ({v}ᶜ : Set R)), ((inducedGrid R).induce {v}ᶜ).Walk y z →
      Rch (R \ {v.1}) y.1.1 z.1.1 := by
    intro y z p
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | @cons y y' z h p ih => exact Relation.ReflTransGen.head ⟨h, hin y, hin y'⟩ ih
  obtain ⟨u⟩ := hv.nonempty
  refine conn_of_rch (hin u) fun w hw => ?_
  obtain ⟨p⟩ := hv.preconnected u ⟨⟨w, hw.1⟩, fun h => hw.2 (congrArg Subtype.val h)⟩
  exact key _ _ p

/-- Every other module of a connected shape hangs from a neighbour of `a`. -/
theorem rch_or {A : Set Cell} {a v : Cell} (h : Rch A a v) :
    v = a ∨ ∃ b ∈ A, grid.Adj a b ∧ Rch (A \ {a}) b v := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail v v' _ hl ih =>
    by_cases hv' : v' = a
    · exact Or.inl hv'
    right
    by_cases hv : v = a
    · subst hv
      exact ⟨v', hl.2.2, hl.1, Relation.ReflTransGen.refl⟩
    · rcases ih with ih | ⟨b, hb, hab, h1⟩
      · exact absurd ih hv
      · exact ⟨b, hb, hab, Relation.ReflTransGen.tail h1 ⟨hl.1, ⟨hl.2.1, hv⟩, ⟨hl.2.2, hv'⟩⟩⟩

/-- **Peel**: a finite connected shape with more than `C ≥ 1` modules has a connected part `H` of at least
`C` and at most `3C` modules whose complement is connected. -/
theorem peel {F : Set Cell} (hF : ConnectedShape F) (hf : F.Finite) {C : ℕ} (hC : 0 < C)
    (hn : C < F.ncard) :
    ∃ H ⊆ F, ConnectedShape H ∧ ConnectedShape (F \ H) ∧ C ≤ H.ncard ∧ H.ncard ≤ 3 * C := by
  classical
  have hex : ∃ m, ∃ H ⊆ F, ConnectedShape H ∧ ConnectedShape (F \ H) ∧ C ≤ H.ncard ∧ H.ncard = m := by
    obtain ⟨r, hr, hrc⟩ := exists_noncut hF hf (by omega)
    refine ⟨_, F \ {r}, Set.sdiff_subset, hrc, ?_, ?_, rfl⟩
    · have : F \ (F \ {r}) = {r} := by
        rw [Set.sdiff_sdiff_right_self]
        exact Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hr)
      rw [this]
      exact connected_single r
    · have := Set.ncard_sdiff_singleton_add_one hr hf
      omega
  obtain ⟨A, hAF, hA, hB, hCA, hAm⟩ := Nat.find_spec hex
  have hmin : ∀ H ⊆ F, ConnectedShape H → ConnectedShape (F \ H) → H.ncard < A.ncard →
      H.ncard < C := by
    intro H h1 h2 h3 h4
    by_contra h5
    exact Nat.find_min hex (hAm ▸ h4) ⟨H, h1, h2, h3, by omega, rfl⟩
  have hAf : A.Finite := hf.subset hAF
  refine ⟨A, hAF, hA, hB, hCA, ?_⟩
  -- a cell `a` of `A` next to a cell `q` outside
  obtain ⟨a, ha, q, hq, haq⟩ : ∃ a ∈ A, ∃ q ∈ F \ A, grid.Adj a q := by
    obtain ⟨⟨u, hu⟩⟩ := (show (inducedGrid A).Connected from hA).nonempty
    obtain ⟨⟨v, hv⟩⟩ := (show (inducedGrid (F \ A)).Connected from hB).nonempty
    have h1 := rch_of_conn hF (hAF hu) hv.1
    by_contra hno
    have : ∀ w, Rch F u w → w ∈ A := by
      intro w hw
      induction hw with
      | refl => exact hu
      | @tail w w' _ hl ih =>
        by_contra h2
        exact hno ⟨w, ih, w', ⟨hl.2.2, h2⟩, hl.1⟩
    exact hv.2 (this v h1)
  -- the parts of `A` without `a`
  have hsmall : ∀ b ∈ A, grid.Adj a b → {v | Rch (A \ {a}) b v}.ncard < C := by
    intro b hb hab
    have hba : b ≠ a := fun h => hab.ne h.symm
    have hsub : {v | Rch (A \ {a}) b v} ⊆ A \ {a} := by
      intro v hv
      rcases Relation.ReflTransGen.cases_tail hv with h | ⟨w, -, hl⟩
      · rw [h]; exact ⟨hb, hba⟩
      · exact hl.2.2
    have haF : a ∈ F \ {v | Rch (A \ {a}) b v} := ⟨hAF ha, fun h => (hsub h).2 rfl⟩
    refine hmin _ (fun v hv => hAF (hsub hv).1) (conn_part b) ?_ ?_
    · refine conn_of_rch haF fun v hv => ?_
      by_cases hvA : v ∈ A
      · rcases rch_or (rch_of_conn hA ha hvA) with h | ⟨b', hb', hab', h1⟩
        · rw [h]
        · have hdis : ∀ w, Rch (A \ {a}) b' w → w ∈ F \ {v | Rch (A \ {a}) b v} := by
            intro w hw
            have hwF : w ∈ F := by
              rcases Relation.ReflTransGen.cases_tail hw with h | ⟨w', -, hl⟩
              · rw [h]; exact hAF hb'
              · exact hAF hl.2.2.1
            refine ⟨hwF, fun h => hv.2 ?_⟩
            exact (Relation.ReflTransGen.trans h (rch_symm hw)).trans h1
          have h2 : Rch (F \ {v | Rch (A \ {a}) b v}) b' v := by
            clear hv hvA
            induction h1 with
            | refl => exact Relation.ReflTransGen.refl
            | @tail w w' h3 hl ih =>
              exact Relation.ReflTransGen.tail ih
                ⟨hl.1, hdis w h3, hdis w' (Relation.ReflTransGen.tail h3 hl)⟩
          exact Relation.ReflTransGen.head ⟨hab', haF, hdis b' Relation.ReflTransGen.refl⟩ h2
      · have hout : F \ A ⊆ F \ {v | Rch (A \ {a}) b v} := fun w hw => ⟨hw.1, fun h => hw.2 (hsub h).1⟩
        exact Relation.ReflTransGen.head ⟨haq, haF, hout hq⟩
          (rch_mono hout (rch_of_conn hB hq ⟨hv.1, hvA⟩))
    · refine Set.ncard_lt_ncard ⟨fun v hv => (hsub hv).1, fun h => ?_⟩ hAf
      exact (hsub (h ha)).2 rfl
  let Y : Cell → Set Cell := fun u => {v | a + u ∈ A ∧ Rch (A \ {a}) (a + u) v}
  have hY : ∀ u ∈ unit4, (Y u).ncard < C := by
    intro u hu
    by_cases h : a + u ∈ A
    · have : Y u = {v | Rch (A \ {a}) (a + u) v} := by
        ext v; exact ⟨fun hv => hv.2, fun hv => ⟨h, hv⟩⟩
      rw [this]
      exact hsmall _ h ⟨u, hu, rfl⟩
    · have : Y u = ∅ := by
        ext v; exact ⟨fun hv => absurd hv.1 h, fun hv => hv.elim⟩
      rw [this, Set.ncard_empty]
      exact hC
  have hsub : A ⊆ insert a ((Y (1, 0) ∪ Y (0, 1)) ∪ (Y (-1, 0) ∪ Y (0, -1))) := by
    intro v hv
    rcases rch_or (rch_of_conn hA ha hv) with h | ⟨b, hb, ⟨u, hu, rfl⟩, h1⟩
    · exact Or.inl h
    · right
      have h2 : v ∈ Y u := ⟨hb, h1⟩
      simp only [unit4, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl h2)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h2)
  have hYf : ∀ u, (Y u).Finite := by
    intro u
    refine hAf.subset fun v hv => ?_
    rcases Relation.ReflTransGen.cases_tail hv.2 with h | ⟨w, -, hl⟩
    · rw [h]; exact hv.1
    · exact hl.2.2.1
  have h0 := Set.ncard_le_ncard hsub
    ((((hYf _).union (hYf _)).union ((hYf _).union (hYf _))).insert a)
  have h1 := Set.ncard_insert_le a ((Y (1, 0) ∪ Y (0, 1)) ∪ (Y (-1, 0) ∪ Y (0, -1)))
  have h2 := Set.ncard_union_le (Y (1, 0) ∪ Y (0, 1)) (Y (-1, 0) ∪ Y (0, -1))
  have h3 := Set.ncard_union_le (Y (1, 0)) (Y (0, 1))
  have h4 := Set.ncard_union_le (Y (-1, 0)) (Y (0, -1))
  have k1 := hY (1, 0) (by simp [unit4])
  have k2 := hY (0, 1) (by simp [unit4])
  have k3 := hY (-1, 0) (by simp [unit4])
  have k4 := hY (0, -1) (by simp [unit4])
  obtain ⟨w, hw, rfl⟩ := haq
  have hw0 : (Y w).ncard = 0 := by
    have : Y w = ∅ := by
      ext v; exact ⟨fun hv => absurd hv.1 hq.2, fun hv => hv.elim⟩
    rw [this, Set.ncard_empty]
  simp only [unit4, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> omega

/-! ## Levels in the complement of the rest -/

/-- The cells that are reached from `k` by at most `d` steps, all of them outside `R`. -/
def Lv (R : Set Cell) (k : Cell) : ℕ → Set Cell
  | 0 => {k}
  | d + 1 => Lv R k d ∪ {x | x ∉ R ∧ ∃ y ∈ Lv R k d, grid.Adj y x}

theorem lv_mono {R : Set Cell} {k : Cell} {d d' : ℕ} (h : d ≤ d') : Lv R k d ⊆ Lv R k d' := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans Set.subset_union_left

/-- A connected set `H` outside `R` lies within `|H|` steps from each of its cells. -/
theorem sub_lv {R H : Set Cell} {k : Cell} (hH : ConnectedShape H) (hf : H.Finite) (hd : Disjoint R H)
    (hk : k ∈ H) : H ⊆ Lv R k H.ncard := by
  have hk0 : ∀ d, k ∈ Lv R k d := fun d => lv_mono (Nat.zero_le d) (rfl : k ∈ Lv R k 0)
  have key : ∀ d, H ⊆ Lv R k d ∨ d + 1 ≤ (H ∩ Lv R k d).ncard := by
    intro d
    induction d with
    | zero =>
      right
      have h1 : ({k} : Set Cell) ⊆ H ∩ Lv R k 0 := Set.singleton_subset_iff.2 ⟨hk, hk0 0⟩
      have h2 := Set.ncard_le_ncard h1 (hf.subset Set.inter_subset_left)
      rwa [Set.ncard_singleton] at h2
    | succ d ih =>
      by_cases hs : H ⊆ Lv R k d
      · exact Or.inl (hs.trans (lv_mono (Nat.le_succ d)))
      right
      have ih' := ih.resolve_left hs
      obtain ⟨v, hv, hvn⟩ := Set.not_subset.1 hs
      obtain ⟨x, hx, hxn, y, hy, hyx⟩ : ∃ x ∈ H, x ∉ Lv R k d ∧ ∃ y ∈ Lv R k d, grid.Adj y x := by
        by_contra hno
        have : ∀ w, Rch H k w → w ∈ Lv R k d := by
          intro w hw
          induction hw with
          | refl => exact hk0 d
          | @tail w w' _ hl ih =>
            by_contra h2
            exact hno ⟨w', hl.2.2, h2, w, ih, hl.1⟩
        exact hvn (this v (rch_of_conn hH hk hv))
      have hlt : (H ∩ Lv R k d).ncard < (H ∩ Lv R k (d + 1)).ncard := by
        refine Set.ncard_lt_ncard ⟨Set.inter_subset_inter_right _ (lv_mono (Nat.le_succ d)),
          fun h => hxn (h ⟨hx, Or.inr ⟨fun hR => Set.disjoint_left.1 hd hR hx, y, hy, hyx⟩⟩).2⟩
          (hf.subset Set.inter_subset_left)
      omega
  rcases key H.ncard with h | h
  · exact h
  · have := Set.ncard_le_ncard (Set.inter_subset_left : H ∩ Lv R k H.ncard ⊆ H) hf
    omega

/-! ## Worms -/

/-- The `3 x 3` square at `k`. -/
def nb (k : Cell) : Set Cell := {p | |p.1 - k.1| ≤ 1 ∧ |p.2 - k.2| ≤ 1}

theorem self_mem_nb (k : Cell) : k ∈ nb k := by simp [nb]

/-- **A worm** with `M` extra modules at `r`: the connected shape `S` is a connected rest `R` and `M` extras,
and there is a connected set `K` of cores with full squares, `r` among them, such that every extra lies in
the square of a core or of a neighbour of a core. -/
structure Worm (M : ℕ) (S R : Set Cell) (r : Cell) : Prop where
  conn : ConnectedShape S
  rest : ConnectedShape R
  sub : R ⊆ S
  card : (S \ R).ncard = M
  cores : ∃ K : Set Cell, ConnectedShape K ∧ r ∈ K ∧ (∀ k ∈ K, nb k ⊆ S) ∧
    ∀ p ∈ S \ R, ∃ k ∈ K, ∃ k', (k' = k ∨ grid.Adj k k') ∧ p ∈ nb k'

/-- **Growth**: a worm at a module `r` of the rest that the rest can spare counts `r` as an extra. -/
theorem Worm.grow {M : ℕ} {S R : Set Cell} {r : Cell} (h : Worm M S R r) (hf : S.Finite) (hr : r ∈ R)
    (hc : ConnectedShape (R \ {r})) : Worm (M + 1) S (R \ {r}) r := by
  have hE : S \ (R \ {r}) = insert r (S \ R) := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hp : p = r
      · exact Or.inl hp
      · exact Or.inr ⟨h1, fun h3 => h2 ⟨h3, hp⟩⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨h.sub hr, fun h3 => h3.2 rfl⟩
      · exact ⟨h1, fun h3 => h2 h3.1⟩
  obtain ⟨K, hK, hrK, hfull, hcov⟩ := h.cores
  refine ⟨h.conn, hc, Set.sdiff_subset.trans h.sub, ?_, K, hK, hrK, hfull, ?_⟩
  · rw [hE, Set.ncard_insert_of_notMem (fun h1 => h1.2 hr) (hf.subset Set.sdiff_subset), h.card]
  · intro p hp
    rw [hE] at hp
    rcases hp with rfl | hp
    · exact ⟨p, hrK, p, Or.inl rfl, self_mem_nb p⟩
    · exact hcov p hp

theorem Worm.rest_ncard {M : ℕ} {S R : Set Cell} {r : Cell} (h : Worm M S R r) (hf : S.Finite) :
    M + R.ncard = S.ncard := by
  rw [← h.card]
  exact Set.ncard_sdiff_add_ncard_of_subset h.sub hf

/-! ## The obligations -/

/-- **Push** with `c` steps: let `k₂`, `k` be adjacent cells with full squares and `k'` another neighbour of
`k`. Then every missing cell `y` of the square of `k'` can be filled so that only `k` is empty instead. -/
def PushAt (c : ℕ) : Prop :=
  ∀ (S : Set Cell) (k₂ k k' y : Cell), ConnectedShape S → S.Finite → grid.Adj k₂ k → grid.Adj k k' →
    k₂ ≠ k' → nb k₂ ⊆ S → nb k ⊆ S → y ∈ nb k' → y ∉ S →
    ∃ T ≤ c, ParRun T S (insert y (S \ {k}))

/-- **Push**: the local step, in boundedly many steps. -/
def PushStmt : Prop := ∃ c, PushAt c

/-- **Soak**: let `E` be a set of modules in the component of `k` in the complement of the connected set `R`,
`k ∈ E` next to `R`. If `E` is large, its modules can fill all cells within `ρ` steps from `k`, in `O(n)`
steps; `R` does not move. -/
def SoakStmt : Prop :=
  ∀ ρ D : ℕ, ∃ K : ℕ, ∀ (R E : Set Cell) (k : Cell), ConnectedShape R → ConnectedShape (R ∪ E) →
    (R ∪ E).Finite → Disjoint R E → k ∈ E → (∃ q ∈ R, grid.Adj q k) → E ⊆ Lv R k D →
    (2 * ρ + 1) ^ 2 ≤ E.ncard →
    ∃ (T : ℕ) (E' : Set Cell), ParRun T (R ∪ E) (R ∪ E') ∧ Disjoint R E' ∧ Lv R k ρ ⊆ E' ∧
      E' ⊆ Lv R k D ∧ T ≤ K * (R ∪ E).ncard + K

/-- **Seed**: from a large set `E` of modules near `k` as in `SoakStmt` to a worm with 30 extras. The rest may
change. -/
def SeedStmt : Prop :=
  PushStmt → SoakStmt → ∃ C : ℕ, 0 < C ∧ ∀ D : ℕ, ∃ K : ℕ, ∀ (R E : Set Cell) (k : Cell),
    ConnectedShape R → ConnectedShape (R ∪ E) → (R ∪ E).Finite → Disjoint R E → k ∈ E →
    (∃ q ∈ R, grid.Adj q k) → E ⊆ Lv R k D → C ≤ E.ncard →
    ∃ (T : ℕ) (S R' : Set Cell) (r : Cell), ParRun T (R ∪ E) S ∧ Worm 30 S R' r ∧
      T ≤ K * (R ∪ E).ncard + K

/-- **Walk**: a worm with `M ≥ 30` extras reaches every module of the rest in `O(n)` steps, and the rest is
the same afterwards. -/
def WalkStmt : Prop :=
  PushStmt → ∀ M ≥ 30, ∃ K : ℕ, ∀ (S R : Set Cell) (r r' : Cell), S.Finite → Worm M S R r → r' ∈ R →
    ∃ (T : ℕ) (S' : Set Cell), ParRun T S S' ∧ Worm M S' R r' ∧ T ≤ K * S.ncard + K

/-- **Dock**: for some number `M` of extras, a worm at a rightmost module of a large rest reaches a start of
the rule in `O(n)` steps. -/
def DockStmt : Prop :=
  PushStmt → ∃ M ≥ 30, ∃ N K : ℕ, ∀ (S R : Set Cell) (r : Cell), S.Finite → Worm M S R r → r ∈ R →
    (∀ p ∈ R, p.1 ≤ r.1) → N ≤ R.ncard →
    ∃ (T : ℕ) (S' : Set Cell), ParRun T S S' ∧ Started S' ∧ T ≤ K * S.ncard + K

/-! ## The assembly -/

/-- **The hatch**: every large connected shape reaches a worm with 30 extras in `O(n)` steps. -/
theorem exists_hatched (hP : PushStmt) (hSo : SoakStmt) (hSe : SeedStmt) :
    ∃ K N : ℕ, ∀ F : Set Cell, ConnectedShape F → F.Finite → N ≤ F.ncard →
      ∃ (T : ℕ) (S R : Set Cell) (r : Cell), ParRun T F S ∧ Worm 30 S R r ∧ T ≤ K * F.ncard + K := by
  obtain ⟨C, hC, hSe⟩ := hSe hP hSo
  obtain ⟨K, hK⟩ := hSe (3 * C)
  refine ⟨K, C + 1, fun F hF hf hn => ?_⟩
  obtain ⟨H, hHF, hH, hR, h1, h2⟩ := peel hF hf hC (by omega)
  have hHf : H.Finite := hf.subset hHF
  have hun : (F \ H) ∪ H = F := Set.sdiff_union_of_subset hHF
  have hdis : Disjoint (F \ H) H := Set.disjoint_sdiff_left
  obtain ⟨q, hq, k, hk, hqk⟩ : ∃ q ∈ F \ H, ∃ k ∈ H, grid.Adj q k := by
    obtain ⟨⟨u, hu⟩⟩ := (show (inducedGrid H).Connected from hH).nonempty
    obtain ⟨⟨v, hv⟩⟩ := (show (inducedGrid (F \ H)).Connected from hR).nonempty
    by_contra hno
    have : ∀ w, Rch F v w → w ∈ F \ H := by
      intro w hw
      induction hw with
      | refl => exact hv
      | @tail w w' _ hl ih =>
        refine ⟨hl.2.2, fun h => hno ⟨w, ih, w', h, hl.1⟩⟩
    exact (this u (rch_of_conn hF hv.1 (hHF hu))).2 hu
  have h3 := hK (F \ H) H k hR (hun.symm ▸ hF) (hun.symm ▸ hf) hdis hk ⟨q, hq, hqk⟩
    ((sub_lv hH hHf hdis hk).trans (lv_mono h2)) h1
  rwa [hun] at h3

/-- **Growth to any fixed number of extras** in `O(n)` steps. -/
theorem exists_grown (hP : PushStmt) (hW : WalkStmt) (j : ℕ) :
    ∃ K : ℕ, ∀ (S R : Set Cell) (r : Cell), S.Finite → Worm 30 S R r → 31 + j ≤ S.ncard →
      ∃ (T : ℕ) (S' R' : Set Cell) (r' : Cell), ParRun T S S' ∧ Worm (30 + j) S' R' r' ∧
        T ≤ K * S.ncard + K := by
  induction j with
  | zero => exact ⟨0, fun S R r _ h _ => ⟨0, S, R, r, ParRun.nil S, h, Nat.zero_le _⟩⟩
  | succ j ih =>
    obtain ⟨K₁, h1⟩ := ih
    obtain ⟨K₂, h2⟩ := hW hP (30 + j) (by omega)
    refine ⟨K₁ + K₂, fun S R r hf hw hn => ?_⟩
    obtain ⟨T₁, S₁, R₁, r₁, hr₁, hw₁, hT₁⟩ := h1 S R r hf hw (by omega)
    obtain ⟨hc₁, hf₁, -⟩ := ParRun.keep hr₁ hw.conn hf
    have h3 := hw₁.rest_ncard hf₁
    obtain ⟨r₂, hr₂, hcut⟩ := exists_noncut hw₁.rest (hf₁.subset hw₁.sub) (by omega)
    obtain ⟨T₂, S₂, hr, hw₂, hT₂⟩ := h2 S₁ R₁ r₁ r₂ hf₁ hw₁ hr₂
    obtain ⟨-, hf₂, -⟩ := ParRun.keep hr hw₁.conn hf₁
    refine ⟨T₁ + T₂, S₂, R₁ \ {r₂}, r₂, hr₁.append hr, hw₂.grow hf₂ hr₂ hcut, ?_⟩
    rw [hc₁] at hT₂
    have : (K₁ + K₂) * S.ncard + (K₁ + K₂) = (K₁ * S.ncard + K₁) + (K₂ * S.ncard + K₂) := by ring
    omega

/-- **The assembly**: Push, Soak, Seed, Walk and Dock give the obligation B of the second design. -/
theorem birthStmt_of_worm (hP : PushStmt) (hSo : SoakStmt) (hSe : SeedStmt) (hW : WalkStmt)
    (hD : DockStmt) : BirthStmt := by
  obtain ⟨K₁, N₁, h1⟩ := exists_hatched hP hSo hSe
  obtain ⟨M, hM, N₂, K₄, h4⟩ := hD hP
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hM
  obtain ⟨K₂, h2⟩ := exists_grown hP hW j
  obtain ⟨K₃, h3⟩ := hW hP (30 + j) hM
  refine ⟨K₁ + K₂ + K₃ + K₄, N₁ + N₂ + 31 + j, fun F hF hf hn => ?_⟩
  obtain ⟨T₁, S₁, R₁, r₁, a1, w1, t1⟩ := h1 F hF hf (by omega)
  obtain ⟨c1, f1, -⟩ := ParRun.keep a1 hF hf
  obtain ⟨T₂, S₂, R₂, r₂, a2, w2, t2⟩ := h2 S₁ R₁ r₁ f1 w1 (by omega)
  obtain ⟨c2, f2, -⟩ := ParRun.keep a2 w1.conn f1
  have hRf : R₂.Finite := f2.subset w2.sub
  have hRne : R₂.Nonempty := by
    obtain ⟨⟨u, hu⟩⟩ := (show (inducedGrid R₂).Connected from w2.rest).nonempty
    exact ⟨u, hu⟩
  obtain ⟨r, hr, hmax⟩ := Set.exists_max_image R₂ (fun p => p.1) hRf hRne
  obtain ⟨T₃, S₃, a3, w3, t3⟩ := h3 S₂ R₂ r₂ r f2 w2 hr
  obtain ⟨c3, f3, -⟩ := ParRun.keep a3 w2.conn f2
  have hcard := w3.rest_ncard f3
  obtain ⟨T₄, S₄, a4, hst, t4⟩ := h4 S₃ R₂ r f3 w3 hr hmax (by omega)
  obtain ⟨⟨x, hx⟩, -⟩ := parRun_good (((a1.append a2).append a3).append a4) hF hf
  refine ⟨x, _, S₄, hx, hst, ?_⟩
  rw [c3, c2, c1] at t4
  rw [c2, c1] at t3
  rw [c1] at t2
  have : (K₁ + K₂ + K₃ + K₄) * F.ncard + (K₁ + K₂ + K₃ + K₄) = (K₁ * F.ncard + K₁) +
      (K₂ * F.ncard + K₂) + (K₃ * F.ncard + K₃) + (K₄ * F.ncard + K₄) := by ring
  omega

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Birth
