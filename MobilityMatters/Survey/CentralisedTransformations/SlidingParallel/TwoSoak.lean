module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoBirth
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoSmall
public import MobilityMatters.Survey.CentralisedTransformations.SlidingFlatten.Walk

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, second design: extra modules fill a corridor

Hub task #7116: the obligation `SoakStmt` of TwoBirth.lean (hub task #7109) is **true**. **Our own
schedule, not the printed one** of [Michail2019Transformation] Theorem 19 (p. 32). The only step taken from
the paper is the walk of one module around a connected shape (Lemma 11, p. 28; `boundary_walk`).

**The argument.** One module moves at a time. `n` is the number of modules.

1. *Walk* (`walk_run`): a module beside a connected set `A` reaches every cell beside `A` in the same
   component of the complement, in at most `8 |A| + 8` moves.
2. *Fill* (`fill_aux`): let `M` be a connected part of the shape `S`, `f` a module of `S \ M`, and `y` a free
   cell beside `M` that is joined to a neighbour of `f` by free cells. Then `y` can be filled while all cells
   of `M` stay occupied. Induction on `m = |S \ M|`. Let `M'` be the part of `S \ {f}` that holds `M`. If it
   is all of `S \ {f}`, then `f` walks to `y`. Otherwise a module `q` beside `f` hangs only on `f`. Either a
   module that hangs on `f` is itself beside the free cells around `y`, and the claim for it and `M' ∪ {f}`
   is enough. Or `f` closes a mouth: a cell `z` beside `q` and `M'` is free. Fill `z` first and keep
   `M' ∪ {f}`; then `M'` has grown by `z`. No geometry of corridors is used, only the cell diagonally
   between two neighbours of a cell.
3. *Port* (`exists_port`): in the region `U` of the complement of `R` some cell `y` beside `R` can be taken
   out without disconnecting `U`.
4. *All fillings are equivalent* (`all_reach`): two sets of `m` modules in `U`, each connected with `R`, are
   joined by a run. Fill the port `y` in both, count it to `R`, and use induction on `m`; one half of the run
   is run backwards.
5. *Soak* (`soakStmt`): choose a set of `|E|` cells between `Lv R k ρ` and `Lv R k D`.

**Termination measure and time.** Step 2 terminates by `m = |S \ M|` and uses at most `2 ^ m` walks, step 4 by
the number `m` of extras and uses at most `2 ^ (m + 2)` walks. Each walk has at most `8 n` moves, and
`m ≤ (2 D + 1) ^ 2`, so `T ≤ 2 ^ ((2 D + 1) ^ 2 + 2) * 8 * n`. The walks may leave the cells within `D`
steps from `k`; the modules are back there at the end.

| Source | Lean name | Status |
|---|---|---|
| Soak of hub task #7109 (own), for [Michail2019Transformation] Thm 19 p. 32 | `soakStmt` : `SoakStmt` | PROVED (no hypothesis beyond those inside `SoakStmt`: `R` and `R ∪ E` connected, `R ∪ E` finite, `R` and `E` disjoint, `k ∈ E` beside `R`, `E ⊆ Lv R k D`, `(2ρ+1)^2 ≤ |E|`) |
| any two fillings of a region with equally many modules are joined by a run (own) | `all_reach` | PROVED (hypotheses: `R` finite and connected, `U` connected, disjoint from `R`, with all its neighbours in `R ∪ U`; both shapes connected) |
| a free cell is filled, a connected part stays (own) | `fill_aux` | PROVED (hypotheses as in step 2, inside a set `W` that is closed under neighbours outside `R`) |
| a cell beside `R` whose removal keeps the region connected (own) | `exists_port` | PROVED (hypotheses on `R`, `U` as above, and some cell of `U` is beside `R`) |
| walk of one module ([Michail2019Transformation] Lemma 11, p. 28), as a parallel run | `walk_run` | PROVED (from `SlidingFlatten.boundary_walk`) |
| `BirthStmt` | `birthStmt_of_four` | PROVED (CONDITIONAL: `PushStmt`, `SeedStmt`, `WalkStmt`, `DockStmt`) |

Test before the proof (evidence only): for 28577 pairs of a random region with 11 to 14 cells, many with
corridors of width one, and a number of 9 to 12 extras, all placements of the extras (10.6 million in total)
were joined by single moves; no failure.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Birth

open MobilityMatters.Assemble.Matter.Centralised.Parallel
open MobilityMatters.Problems (unit4 rot90)

namespace Soak

/-! ## Cells -/

/-- Adjacency in coordinates. -/
theorem adj_iff {x y : Cell} : grid.Adj x y ↔ (y.1 = x.1 + 1 ∧ y.2 = x.2) ∨ (y.1 = x.1 ∧ y.2 = x.2 + 1) ∨
    (y.1 = x.1 - 1 ∧ y.2 = x.2) ∨ (y.1 = x.1 ∧ y.2 = x.2 - 1) := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    have := mem_unit4_iff.1 hu
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  · intro h
    refine ⟨y - x, ?_, by abel⟩
    rw [mem_unit4_iff]
    simp only [Prod.fst_sub, Prod.snd_sub]
    omega

/-- `p` and `q` are opposite neighbours of `f`. -/
def Opp (f p q : Cell) : Prop := p.1 + q.1 = 2 * f.1 ∧ p.2 + q.2 = 2 * f.2

/-- Two neighbours of `f` that are not opposite have a second common neighbour. -/
theorem diag {f p q : Cell} (hp : grid.Adj f p) (hq : grid.Adj f q) (hne : p ≠ q) (ho : ¬ Opp f p q) :
    ∃ z, grid.Adj p z ∧ grid.Adj q z ∧ z ≠ f := by
  rw [adj_iff] at hp hq
  have hne' : ¬ (p.1 = q.1 ∧ p.2 = q.2) := fun h => hne (Prod.ext h.1 h.2)
  unfold Opp at ho
  refine ⟨(p.1 + q.1 - f.1, p.2 + q.2 - f.2), ?_, ?_, ?_⟩
  · rw [adj_iff]; simp only; omega
  · rw [adj_iff]; simp only; omega
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    omega

theorem opp_unique {f p q c : Cell} (h : Opp f p q) (hc : c ≠ p) : ¬ Opp f q c := by
  intro h'
  unfold Opp at h h'
  exact hc (Prod.ext (by omega) (by omega))

/-! ## Connection -/

theorem rch_mem {A : Set Cell} {b v : Cell} (hb : b ∈ A) (h : Rch A b v) : v ∈ A := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨w, -, hl⟩
  · rw [h]; exact hb
  · exact hl.2.2

/-- Any two cells of `U` are connected inside `U`; `U` may be empty. -/
def Cn (U : Set Cell) : Prop := ∀ a ∈ U, ∀ b ∈ U, Rch U a b

theorem conn_cn {S : Set Cell} (h : ConnectedShape S) : Cn S := fun _ ha _ hb => rch_of_conn h ha hb

theorem conn_nonempty {S : Set Cell} (h : ConnectedShape S) : ∃ u, u ∈ S := by
  obtain ⟨⟨u, hu⟩⟩ := (show (inducedGrid S).Connected from h).nonempty
  exact ⟨u, hu⟩

/-- A path that does not meet the part of `v` avoids `v`. -/
theorem rch_avoid {A : Set Cell} {v b w : Cell} (h : Rch A b w) (hv : ¬ Rch A v w) : Rch (A \ {v}) b w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head c c2 hl h2 ih =>
    refine Relation.ReflTransGen.head ⟨hl.1, ⟨hl.2.1, ?_⟩, ⟨hl.2.2, ?_⟩⟩ ih
    · intro h
      rw [Set.mem_singleton_iff] at h
      subst h
      exact hv (Relation.ReflTransGen.head hl h2)
    · intro h
      rw [Set.mem_singleton_iff] at h
      subst h
      exact hv h2

/-- The last cell of `S` on a path that ends outside `S`. -/
theorem last_hit {V S : Set Cell} {x y : Cell} (h : Rch V x y) (hy : y ∉ S) :
    (x ∉ S ∧ Rch Sᶜ x y) ∨ ∃ g ∈ S, g ∈ V ∧ ∃ x', x' ∉ S ∧ grid.Adj g x' ∧ Rch Sᶜ x' y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl ⟨hy, Relation.ReflTransGen.refl⟩
  | @head c c2 hl _ ih =>
    rcases ih with ⟨h1, h2⟩ | h1
    · by_cases hc : c ∈ S
      · exact Or.inr ⟨c, hc, hl.2.1, c2, h1, hl.1, h2⟩
      · exact Or.inl ⟨hc, Relation.ReflTransGen.head ⟨hl.1, hc, h1⟩ h2⟩
    · exact Or.inr h1

/-! ## Walk -/

theorem exists_walk {A : Set Cell} {a b : Cell} (h : Rch Aᶜ a b) (ha : a ∉ A) :
    ∃ w : grid.Walk a b, ∀ x ∈ w.support, x ∉ A := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨SimpleGraph.Walk.nil, fun x hx => ?_⟩
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    rw [hx]; exact ha
  | @head c c2 hl _ ih =>
    obtain ⟨w, hw⟩ := ih hl.2.2
    refine ⟨SimpleGraph.Walk.cons hl.1 w, fun x hx => ?_⟩
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha
    · exact hw x hx

/-- A rotation or sliding of a module beside a connected set is one parallel step. -/
theorem move_run {A : Set Cell} {p p' : Cell} (hA : ConnectedShape A) (hp : p ∉ A)
    (h : Problems.RotationOrSlidingMove (insert p A) p p') :
    p' ∉ A ∧ ParRun 1 (insert p A) (insert p' A) := by
  have hdel : insert p A \ {p} = A := by
    ext c
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
    · exact fun h1 => ⟨Or.inr h1, fun h2 => hp (h2 ▸ h1)⟩
  have hin : ∀ {u : Cell}, u ∈ unit4 → p + u ∈ insert p A → p + u ∈ A := by
    intro u hu h1
    refine h1.resolve_left fun h2 => ?_
    exact (show grid.Adj p (p + u) from ⟨u, hu, rfl⟩).ne h2.symm
  have fin : ∀ d, LegalMv A p p' d → ParRun 1 (insert p A) (insert p' A) := by
    intro d hd
    refine Small.Mv.parRun ⟨p, p', d, Or.inl rfl, ?_, ?_, ?_⟩ <;> rw [hdel] <;> assumption
  rcases h with ⟨-, u, hu, w, hw, h1, h2, rfl, h3⟩ | ⟨-, w, hw, v, hv, h1, h2, rfl, h3⟩
  · have h3' : p + u + w ∉ A := fun h => h3 (Or.inr h)
    exact ⟨h3', fin u (Small.legal_rot hu hw hp (fun h => h2 (Or.inr h)) h3' (hin hu h1))⟩
  · have h3' : p + w ∉ A := fun h => h3 (Or.inr h)
    have hvu := rv_w_unit hw hv
    have hwv : w ∈ ({rot90 v, -rot90 v} : Set Cell) := by
      rw [Small.perp_iff] at hv ⊢
      omega
    have h2' : p + w + v ∈ A := by
      refine h2.resolve_left fun h4 => ?_
      have e1 := congrArg Prod.fst h4
      have e2 := congrArg Prod.snd h4
      have c1 := mem_unit4_iff.1 hw
      have c2 := Small.perp_iff.1 hv
      simp only [Prod.fst_add, Prod.snd_add] at e1 e2
      omega
    exact ⟨h3', fin v (Small.legal_slide hvu hwv hp h3' (hin hvu h1) h2')⟩

/-- **Walk**: a module beside `A` goes to any cell beside `A` in the same component of the complement. -/
theorem walk_run {A : Set Cell} {a b : Cell} (hA : ConnectedShape A) (hf : A.Finite) (ha : a ∉ A)
    (haA : ∃ q ∈ A, grid.Adj a q) (hbA : ∃ q ∈ A, grid.Adj b q) (h : Rch Aᶜ a b) :
    ∃ T ≤ 8 * A.ncard + 8, ParRun T (insert a A) (insert b A) := by
  obtain ⟨w, hw⟩ := exists_walk h ha
  obtain ⟨T, hT, f, h0, h1, hs⟩ := SlidingFlatten.boundary_walk A hA hf a b haA hbA w hw
  have key : ∀ t ≤ T, f t ∉ A ∧ ParRun t (insert a A) (insert (f t) A) := by
    intro t
    induction t with
    | zero => intro _; rw [h0]; exact ⟨ha, ParRun.nil _⟩
    | succ t ih =>
      intro ht
      obtain ⟨h2, h3⟩ := ih (by omega)
      obtain ⟨h4, h5⟩ := move_run hA h2 (hs t (by omega))
      exact ⟨h4, h3.append h5⟩
  have := (key T le_rfl).2
  rw [h1] at this
  exact ⟨T, hT, this⟩

/-! ## Fill -/

/-- **Fill**: a free cell `y` beside a connected part `M` of the shape, joined to a neighbour of a module
`f ∉ M` by free cells, can be filled while `M` stays occupied. -/
theorem fill_aux {W R : Set Cell} {N : ℕ} (hW : ∀ p ∈ W, p ∉ R → ∀ q, grid.Adj p q → q ∈ W) (m : ℕ) :
    ∀ (S M : Set Cell) (f x y : Cell), ConnectedShape S → S.Finite → S.ncard = N → ConnectedShape M →
      R ⊆ M → M ⊆ S → S ⊆ W → N ≤ M.ncard + m → f ∈ S → f ∉ M → x ∉ S → grid.Adj f x → Rch Sᶜ x y →
      y ∉ S → (∃ q ∈ M, grid.Adj q y) →
      ∃ (T : ℕ) (S' : Set Cell), ParRun T S S' ∧ M ⊆ S' ∧ y ∈ S' ∧ S' ⊆ W ∧ T ≤ 2 ^ m * (8 * N) := by
  induction m with
  | zero =>
    intro S M f x y _ hSf hN _ _ hMS _ hm hf hfM
    exact absurd ((Set.eq_of_subset_of_ncard_le hMS (by omega) hSf).symm ▸ hf) hfM
  | succ m ih =>
    intro S M f x y hS hSf hN hM hRM hMS hSW hm hf hfM hx hfx hxy hy hyM
    have hpow : 2 ^ (m + 1) * (8 * N) = 2 ^ m * (8 * N) + 2 ^ m * (8 * N) := by ring
    obtain ⟨b, hb⟩ := conn_nonempty hM
    have hMf : M ⊆ S \ {f} := fun v hv => ⟨hMS hv, fun h => hfM (h ▸ hv)⟩
    obtain ⟨M', hM'⟩ : ∃ M' : Set Cell, M' = {v | Rch (S \ {f}) b v} := ⟨_, rfl⟩
    have hM'c : ConnectedShape M' := by rw [hM']; exact conn_part b
    have hMM' : M ⊆ M' := by
      intro v hv
      rw [hM']
      exact rch_mono hMf (rch_of_conn hM hb hv)
    have hM'S : M' ⊆ S \ {f} := by
      intro v hv
      rw [hM'] at hv
      exact rch_mem (hMf hb) hv
    have hstep : ∀ {u v : Cell}, u ∈ M' → v ∈ S → v ≠ f → grid.Adj u v → v ∈ M' := by
      intro u v hu hv hvf huv
      have hu' := hM'S hu
      rw [hM'] at hu ⊢
      exact Relation.ReflTransGen.tail hu ⟨huv, hu', hv, hvf⟩
    -- a neighbour `c` of `f` in `M'`
    obtain ⟨c, hcM, hfc⟩ : ∃ c ∈ M', grid.Adj f c := by
      rcases rch_or (rch_of_conn hS hf (hMS hb)) with h | ⟨c, hc, hfc, h⟩
      · exact absurd (h ▸ hb) hfM
      · refine ⟨c, ?_, hfc⟩
        rw [hM']
        exact rch_symm h
    by_cases hQ : S \ {f} ⊆ M'
    · -- `f` itself can walk
      have hA : M' = S \ {f} := Set.Subset.antisymm hM'S hQ
      have hAc : ConnectedShape (S \ {f}) := hA ▸ hM'c
      have hAf : (S \ {f}).Finite := hSf.subset Set.sdiff_subset
      have hin : insert f (S \ {f}) = S := Set.insert_sdiff_self_of_mem hf
      obtain ⟨q, hq, hqy⟩ := hyM
      have hsub : Sᶜ ⊆ (S \ {f})ᶜ := fun v hv h => hv h.1
      obtain ⟨T, hT, hr⟩ := walk_run (b := y) hAc hAf (fun h => h.2 rfl) ⟨c, hM'S hcM, hfc⟩
        ⟨q, hMf hq, hqy.symm⟩
        (Relation.ReflTransGen.head ⟨hfx, fun h => h.2 rfl, fun h => hx h.1⟩ (rch_mono hsub hxy))
      rw [hin] at hr
      have hcard := Set.ncard_sdiff_singleton_add_one hf hSf
      have hyW : y ∈ W := by
        have hfW : f ∈ W := hSW hf
        have hxW : x ∈ W := hW f hfW (fun h => hfM (hRM h)) x hfx
        clear hr hT
        have hRS : ∀ v, v ∉ S → v ∉ R := fun v hv h => hv (hMS (hRM h))
        clear hy hqy
        induction hxy with
        | refl => exact hxW
        | tail _ hl ih2 => exact hW _ ih2 (hRS _ hl.2.1) _ hl.1
      refine ⟨T, _, hr, fun v hv => Or.inr (hMf hv), Or.inl rfl, ?_, ?_⟩
      · rintro v (rfl | hv)
        · exact hyW
        · exact hSW hv.1
      · have h1 : 1 * (8 * N) ≤ 2 ^ (m + 1) * (8 * N) := Nat.mul_le_mul_right _ Nat.one_le_two_pow
        omega
    -- a neighbour `q` of `f` that hangs on `f`
    obtain ⟨q, hqS, hqf, hqM, hfq⟩ : ∃ q ∈ S, q ≠ f ∧ q ∉ M' ∧ grid.Adj f q := by
      obtain ⟨v, hv, hvM⟩ := Set.not_subset.1 hQ
      rcases rch_or (rch_of_conn hS hf hv.1) with h | ⟨q, hq, hfq, h⟩
      · exact absurd h hv.2
      · refine ⟨q, hq, hfq.ne', fun hqM => hvM ?_, hfq⟩
        rw [hM'] at hqM ⊢
        exact Relation.ReflTransGen.trans hqM h
    have hM'f : M'.Finite := hSf.subset (hM'S.trans Set.sdiff_subset)
    have hfM' : f ∉ M' := fun h => (hM'S h).2 rfl
    have hle : M.ncard ≤ M'.ncard := Set.ncard_le_ncard hMM' hM'f
    have hM1c : ConnectedShape (insert f M') := Small.conn_insert hM'c ⟨c, hcM, hfc.symm⟩
    have hM1S : insert f M' ⊆ S := by
      rintro v (rfl | hv)
      · exact hf
      · exact (hM'S hv).1
    have hM1n : (insert f M').ncard = M'.ncard + 1 := Set.ncard_insert_of_notMem hfM' hM'f
    have hMM1 : M ⊆ insert f M' := fun v hv => Or.inr (hMM' hv)
    have hyM1 : ∃ q ∈ insert f M', grid.Adj q y := by
      obtain ⟨q, hq, h⟩ := hyM
      exact ⟨q, hMM1 hq, h⟩
    -- a module that hangs on `f` and is beside the free cells around `y`
    have caseB : ∀ g ∈ S, g ≠ f → g ∉ M' → ∀ x', x' ∉ S → grid.Adj g x' → Rch Sᶜ x' y →
        ∃ (T : ℕ) (S' : Set Cell), ParRun T S S' ∧ M ⊆ S' ∧ y ∈ S' ∧ S' ⊆ W ∧
          T ≤ 2 ^ (m + 1) * (8 * N) := by
      intro g hg hgf hgM x' hx' hgx hr
      obtain ⟨T, S', h1, h2, h3, h4, h5⟩ := ih S (insert f M') g x' y hS hSf hN hM1c (hRM.trans hMM1)
        hM1S hSW (by omega) hg (fun h => h.elim hgf hgM) hx' hgx hr hy hyM1
      exact ⟨T, S', h1, hMM1.trans h2, h3, h4, by omega⟩
    have hxq : x ≠ q := fun h => hx (h ▸ hqS)
    by_cases ho : Opp f x q
    swap
    · obtain ⟨z, hxz, hqz, hzf⟩ := diag hfx hfq hxq ho
      by_cases hz : z ∈ S
      · exact caseB z hz hzf (fun h => hqM (hstep h hqS hqf hqz.symm)) x hx hxz.symm hxy
      · exact caseB q hqS hqf hqM z hz hqz (Relation.ReflTransGen.head ⟨hxz.symm, hz, hx⟩ hxy)
    -- `f` closes a mouth
    have hcq : q ≠ c := fun h => hqM (h ▸ hcM)
    have hcx : c ≠ x := fun h => hx (h ▸ (hM'S hcM).1)
    obtain ⟨z, hqz, hcz, hzf⟩ := diag hfq hfc hcq (opp_unique ho hcx)
    have hz : z ∉ S := fun hz => hqM (hstep (hstep hcM hz hzf hcz) hqS hqf hqz.symm)
    obtain ⟨T₁, S₁, r1, a1, a2, a3, t1⟩ := ih S (insert f M') q z z hS hSf hN hM1c (hRM.trans hMM1)
      hM1S hSW (by omega) hqS (fun h => h.elim hqf hqM) hz hqz Relation.ReflTransGen.refl hz
      ⟨c, Or.inr hcM, hcz⟩
    obtain ⟨n1, f1, c1⟩ := ParRun.keep r1 hS hSf
    by_cases hy1 : y ∈ S₁
    · exact ⟨T₁, S₁, r1, hMM1.trans a1, hy1, a3, by omega⟩
    have hgo : ∃ (T : ℕ) (S' : Set Cell), ParRun T S₁ S' ∧ M ⊆ S' ∧ y ∈ S' ∧ S' ⊆ W ∧
        T ≤ 2 ^ m * (8 * N) := by
      have viaF : ∀ x', x' ∉ S₁ → grid.Adj f x' → Rch S₁ᶜ x' y →
          ∃ (T : ℕ) (S' : Set Cell), ParRun T S₁ S' ∧ M ⊆ S' ∧ y ∈ S' ∧ S' ⊆ W ∧
            T ≤ 2 ^ m * (8 * N) := by
        intro x' hx' hfx' hr
        have hzM : z ∉ M' := fun h => hz (hM'S h).1
        have hMz : M ⊆ insert z M' := fun v hv => Or.inr (hMM' hv)
        have hn := Set.ncard_insert_of_notMem hzM hM'f
        obtain ⟨p, hp, hpy⟩ := hyM
        obtain ⟨T, S', h1, h2, h3⟩ := ih S₁ (insert z M') f x' y c1 f1 (n1.trans hN)
          (Small.conn_insert hM'c ⟨c, hcM, hcz⟩) (hRM.trans hMz)
          (by
            rintro v (rfl | hv)
            · exact a2
            · exact a1 (Or.inr hv))
          a3 (by omega) (a1 (Or.inl rfl)) (fun h => h.elim (fun h => hzf h.symm) hfM') hx' hfx' hr hy1
          ⟨p, hMz hp, hpy⟩
        exact ⟨T, S', h1, hMz.trans h2, h3⟩
      rcases last_hit hxy hy1 with ⟨h1, h2⟩ | ⟨g, hg, hgS, x', hx', hgx, h2⟩
      · exact viaF x h1 hfx h2
      · obtain ⟨T, S', h1, h3, h4⟩ := ih S₁ (insert f M') g x' y c1 f1 (n1.trans hN) hM1c
          (hRM.trans hMM1) a1 a3 (by omega) hg (fun h => hgS (hM1S h)) hx' hgx h2 hy1 hyM1
        exact ⟨T, S', h1, hMM1.trans h3, h4⟩
    obtain ⟨T₂, S₂, r2, b1, b2, b3, t2⟩ := hgo
    exact ⟨T₁ + T₂, S₂, r1.append r2, b1, b2, b3, by omega⟩

/-! ## Port -/

/-- A cell whose neighbours in `U` are connected without it can be taken out. -/
theorem cn_of_nbrs {U : Set Cell} (hU : Cn U) {y : Cell} (hy : y ∈ U)
    (h : ∀ a ∈ U, ∀ b ∈ U, grid.Adj y a → grid.Adj y b → Rch (U \ {y}) a b) : Cn (U \ {y}) := by
  intro a ha b hb
  rcases rch_or (hU y hy a ha.1) with h1 | ⟨a', ha', h1, h2⟩
  · exact absurd h1 ha.2
  rcases rch_or (hU y hy b hb.1) with h3 | ⟨b', hb', h3, h4⟩
  · exact absurd h3 hb.2
  exact ((rch_symm h2).trans (h a' ha' b' hb' h1 h3)).trans h4

/-- If `U` reaches beyond an extreme cell `r` of `R` in direction `u`, it has the cell `r + u`. -/
theorem out_reach {R U : Set Cell} (hcl : ∀ p ∈ U, ∀ q, grid.Adj p q → q ∈ R ∨ q ∈ U) {u r : Cell}
    (hu : u ∈ unit4) (hmax : ∀ q ∈ R, q.1 * u.1 + q.2 * u.2 ≤ r.1 * u.1 + r.2 * u.2) (k : ℕ) :
    ∀ p ∈ U, r.1 * u.1 + r.2 * u.2 < p.1 * u.1 + p.2 * u.2 →
      ((p.2 - r.2) * u.1 - (p.1 - r.1) * u.2).natAbs +
        ((p.1 - r.1) * u.1 + (p.2 - r.2) * u.2).natAbs ≤ k + 1 → r + u ∈ U := by
  have go : ∀ p ∈ U, ∀ q, grid.Adj p q → r.1 * u.1 + r.2 * u.2 < q.1 * u.1 + q.2 * u.2 → q ∈ U :=
    fun p hp q hpq h => (hcl p hp q hpq).resolve_left fun h1 => absurd (hmax q h1) (not_le.2 h)
  clear hcl hmax
  simp only [unit4, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  induction k with
  | zero =>
    intro p hp h1 h2
    have : p = r + u := by
      rcases hu with rfl | rfl | rfl | rfl <;> simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at * <;>
        omega
    rwa [← this]
  | succ k ih =>
    intro p hp h1 h2
    by_cases h3 : ((p.2 - r.2) * u.1 - (p.1 - r.1) * u.2).natAbs +
        ((p.1 - r.1) * u.1 + (p.2 - r.2) * u.2).natAbs ≤ k + 1
    · exact ih p hp h1 h3
    obtain ⟨q, hq, h4, h5⟩ : ∃ q, grid.Adj p q ∧ r.1 * u.1 + r.2 * u.2 < q.1 * u.1 + q.2 * u.2 ∧
        ((q.2 - r.2) * u.1 - (q.1 - r.1) * u.2).natAbs +
          ((q.1 - r.1) * u.1 + (q.2 - r.2) * u.2).natAbs ≤ k + 1 := by
      have hsq : u.1 * u.1 + u.2 * u.2 = 1 := by
        rcases hu with rfl | rfl | rfl | rfl <;> norm_num
      have hc : (u.1 = 1 ∧ u.2 = 0) ∨ (u.1 = 0 ∧ u.2 = 1) ∨ (u.1 = -1 ∧ u.2 = 0) ∨
          (u.1 = 0 ∧ u.2 = -1) := by
        rcases hu with rfl | rfl | rfl | rfl <;> simp
      have hH : (p.1 - r.1) * u.1 + (p.2 - r.2) * u.2 =
          (p.1 * u.1 + p.2 * u.2) - (r.1 * u.1 + r.2 * u.2) := by ring
      rcases lt_trichotomy ((p.2 - r.2) * u.1 - (p.1 - r.1) * u.2) 0 with h | h | h
      · refine ⟨(p.1 - u.2, p.2 + u.1), adj_iff.2 (by simp only; omega), ?_, ?_⟩
        · have e : (p.1 - u.2) * u.1 + (p.2 + u.1) * u.2 = p.1 * u.1 + p.2 * u.2 := by ring
          simp only [e]; exact h1
        · have e1 : (p.2 + u.1 - r.2) * u.1 - (p.1 - u.2 - r.1) * u.2 =
            (p.2 - r.2) * u.1 - (p.1 - r.1) * u.2 + 1 := by linear_combination hsq
          have e2 : (p.1 - u.2 - r.1) * u.1 + (p.2 + u.1 - r.2) * u.2 =
            (p.1 - r.1) * u.1 + (p.2 - r.2) * u.2 := by ring
          simp only [e1, e2]; omega
      · have e : (p.1 - u.1) * u.1 + (p.2 - u.2) * u.2 = p.1 * u.1 + p.2 * u.2 - 1 := by
          linear_combination -hsq
        refine ⟨(p.1 - u.1, p.2 - u.2), adj_iff.2 (by simp only; omega), ?_, ?_⟩
        · simp only [e]; omega
        · have e1 : (p.2 - u.2 - r.2) * u.1 - (p.1 - u.1 - r.1) * u.2 =
            (p.2 - r.2) * u.1 - (p.1 - r.1) * u.2 := by ring
          have e2 : (p.1 - u.1 - r.1) * u.1 + (p.2 - u.2 - r.2) * u.2 =
            (p.1 - r.1) * u.1 + (p.2 - r.2) * u.2 - 1 := by linear_combination -hsq
          simp only [e1, e2]; omega
      · refine ⟨(p.1 + u.2, p.2 - u.1), adj_iff.2 (by simp only; omega), ?_, ?_⟩
        · have e : (p.1 + u.2) * u.1 + (p.2 - u.1) * u.2 = p.1 * u.1 + p.2 * u.2 := by ring
          simp only [e]; exact h1
        · have e1 : (p.2 - u.1 - r.2) * u.1 - (p.1 + u.2 - r.1) * u.2 =
            (p.2 - r.2) * u.1 - (p.1 - r.1) * u.2 - 1 := by linear_combination -hsq
          have e2 : (p.1 + u.2 - r.1) * u.1 + (p.2 - u.1 - r.2) * u.2 =
            (p.1 - r.1) * u.1 + (p.2 - r.2) * u.2 := by ring
          simp only [e1, e2]; omega
    exact ih q (go p hp q hq h4) h4 h5

/-- The cell beyond an extreme cell of `R` can be taken out of `U`. -/
theorem port_outer {R U : Set Cell} (hU : Cn U) (hcl : ∀ p ∈ U, ∀ q, grid.Adj p q → q ∈ R ∨ q ∈ U)
    (hd : ∀ p ∈ U, p ∉ R) {u r : Cell} (hu : u ∈ unit4) (hr : r ∈ R)
    (hmax : ∀ q ∈ R, q.1 * u.1 + q.2 * u.2 ≤ r.1 * u.1 + r.2 * u.2) (hy : r + u ∈ U) :
    Cn (U \ {r + u}) := by
  have go : ∀ p ∈ U, ∀ q, grid.Adj p q → r.1 * u.1 + r.2 * u.2 < q.1 * u.1 + q.2 * u.2 → q ∈ U :=
    fun p hp q hpq h => (hcl p hp q hpq).resolve_left fun h1 => absurd (hmax q h1) (not_le.2 h)
  have hrU : r ∉ U := fun h => hd r h hr
  have ht : grid.Adj (r + u) (r + u + u) := ⟨u, hu, rfl⟩
  have hu' := hu
  simp only [unit4, Set.mem_insert_iff, Set.mem_singleton_iff] at hu'
  have htU : r + u + u ∈ U := by
    refine go _ hy _ ht ?_
    rcases hu' with rfl | rfl | rfl | rfl <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
  -- every neighbour is connected with the cell above
  have key : ∀ a ∈ U, grid.Adj (r + u) a → Rch (U \ {r + u}) a (r + u + u) := by
    intro a ha hya
    by_cases hat : a = r + u + u
    · rw [hat]
    have hno : ¬ Opp (r + u) a (r + u + u) := by
      intro h
      have : a = r := by
        unfold Opp at h
        simp only [Prod.fst_add, Prod.snd_add] at h
        exact Prod.ext (by omega) (by omega)
      exact hrU (this ▸ ha)
    have hs : r.1 * u.1 + r.2 * u.2 < a.1 * u.1 + a.2 * u.2 := by
      by_contra h
      have hya' := adj_iff.1 hya
      apply hrU
      have : a = r := by
        rcases hu' with rfl | rfl | rfl | rfl <;>
          simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at * <;> omega
      exact this ▸ ha
    obtain ⟨z, haz, htz, hz⟩ := diag hya ht hat hno
    have hzU : z ∈ U := by
      refine go _ htU _ htz ?_
      have h1 := adj_iff.1 htz
      rcases hu' with rfl | rfl | rfl | rfl <;> simp only [Prod.fst_add, Prod.snd_add] at * <;> omega
    exact Relation.ReflTransGen.head ⟨haz, ⟨ha, hya.ne'⟩, ⟨hzU, hz⟩⟩
      (Relation.ReflTransGen.single ⟨htz.symm, ⟨hzU, hz⟩, ⟨htU, ht.ne'⟩⟩)
  exact cn_of_nbrs hU hy fun a ha b hb h1 h2 => (key a ha h1).trans (rch_symm (key b hb h2))

/-- **Port**: some cell of the region `U` beside `R` can be taken out without disconnecting `U`. -/
theorem exists_port {R U : Set Cell} (hRf : R.Finite) (hU : Cn U)
    (hcl : ∀ p ∈ U, ∀ q, grid.Adj p q → q ∈ R ∨ q ∈ U) (hd : ∀ p ∈ U, p ∉ R)
    (hne : ∃ y ∈ U, ∃ q ∈ R, grid.Adj q y) :
    ∃ y ∈ U, (∃ q ∈ R, grid.Adj q y) ∧ Cn (U \ {y}) := by
  by_contra hno
  have hcut : ∀ y ∈ U, (∃ q ∈ R, grid.Adj q y) → ¬ Cn (U \ {y}) :=
    fun y h1 h2 h3 => hno ⟨y, h1, h2, h3⟩
  obtain ⟨y₀, hy₀, q₀, hq₀, hqy₀⟩ := hne
  -- `U` is bounded in each direction
  have hbd : ∀ u ∈ unit4, ∃ B : ℤ, ∀ p ∈ U, p.1 * u.1 + p.2 * u.2 ≤ B := by
    intro u hu
    obtain ⟨r, hr, hmax⟩ := Set.exists_max_image R (fun p => p.1 * u.1 + p.2 * u.2) hRf ⟨q₀, hq₀⟩
    refine ⟨r.1 * u.1 + r.2 * u.2, fun p hp => ?_⟩
    by_contra h
    have h1 := out_reach hcl hu hmax _ p hp (not_le.1 h) (Nat.le_succ _)
    exact hcut _ h1 ⟨r, hr, u, hu, rfl⟩ (port_outer hU hcl hd hu hr hmax h1)
  obtain ⟨B₁, h1⟩ := hbd (1, 0) (by simp [unit4])
  obtain ⟨B₂, h2⟩ := hbd (0, 1) (by simp [unit4])
  obtain ⟨B₃, h3⟩ := hbd (-1, 0) (by simp [unit4])
  obtain ⟨B₄, h4⟩ := hbd (0, -1) (by simp [unit4])
  have hUf : U.Finite := by
    refine (Set.finite_Icc ((-B₃, -B₄) : Cell) (B₁, B₂)).subset fun p hp => ?_
    have k1 := h1 p hp
    have k2 := h2 p hp
    have k3 := h3 p hp
    have k4 := h4 p hp
    simp only at k1 k2 k3 k4
    exact ⟨⟨by simp only; omega, by simp only; omega⟩, ⟨by simp only; omega, by simp only; omega⟩⟩
  -- a smallest part that a cell beside `R` cuts off
  have main : ∀ n : ℕ, ∀ y ∈ U, (∃ q ∈ R, grid.Adj q y) → ∀ b ∈ U \ {y}, ∀ b' ∈ U \ {y},
      ¬ Rch (U \ {y}) b b' → {v | Rch (U \ {y}) b v}.ncard ≤ n → False := by
    intro n
    induction n with
    | zero =>
      intro y _ _ b hb b' _ _ hn
      have hfin : {v | Rch (U \ {y}) b v}.Finite := hUf.subset fun v hv => (rch_mem hb hv).1
      have h0 := (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hn)
      have : b ∈ {v | Rch (U \ {y}) b v} := Relation.ReflTransGen.refl
      rw [h0] at this
      exact this
    | succ n ih =>
      rintro y hy ⟨r, hr, hry⟩ b hb b' hb' hbb hn
      have hfin : {v | Rch (U \ {y}) b v}.Finite := hUf.subset fun v hv => (rch_mem hb hv).1
      obtain ⟨c, hc, hyc, hcb⟩ := (rch_or (hU y hy b hb.1)).resolve_left hb.2
      obtain ⟨c', hc', hyc', hcb'⟩ := (rch_or (hU y hy b' hb'.1)).resolve_left hb'.2
      have hrU : r ∉ U := fun h => hd r h hr
      have hcr : c ≠ r := fun h => hrU (h ▸ hc)
      -- a cell `v` of the part beside `R`
      obtain ⟨v, hv, hvR⟩ : ∃ v, Rch (U \ {y}) b v ∧ ∃ q ∈ R, grid.Adj q v := by
        by_cases ho : Opp y r c
        · have hcc : c ≠ c' := by
            rintro rfl
            exact hbb ((rch_symm hcb).trans hcb')
          obtain ⟨z, hcz, hcz', hzy⟩ := diag hyc hyc' hcc
            (opp_unique ho fun h => hrU (h ▸ hc'))
          rcases hcl c hc z hcz with hz | hz
          · exact ⟨c, rch_symm hcb, z, hz, hcz.symm⟩
          · exfalso
            apply hbb
            have l1 : Lk (U \ {y}) c z := ⟨hcz, ⟨hc, hyc.ne'⟩, ⟨hz, hzy⟩⟩
            have l2 : Lk (U \ {y}) z c' := ⟨hcz'.symm, ⟨hz, hzy⟩, ⟨hc', hyc'.ne'⟩⟩
            exact (((rch_symm hcb).tail l1).tail l2).trans hcb'
        · obtain ⟨z, hrz, hcz, hzy⟩ := diag hry.symm hyc hcr.symm ho
          rcases hcl c hc z hcz with hz | hz
          · exact ⟨c, rch_symm hcb, z, hz, hcz.symm⟩
          · exact ⟨z, (rch_symm hcb).tail ⟨hcz, ⟨hc, hyc.ne'⟩, ⟨hz, hzy⟩⟩, r, hr, hrz⟩
      have hvU := rch_mem hb hv
      -- a cell `a` that `v` cuts off from `y`
      have hyv : y ∈ U \ {v} := ⟨hy, fun h => hvU.2 h.symm⟩
      obtain ⟨a, ha, hay⟩ : ∃ a ∈ U \ {v}, ¬ Rch (U \ {v}) a y := by
        by_contra hall
        refine hcut v hvU.1 hvR fun a ha a' ha' => ?_
        have e1 : Rch (U \ {v}) a y := by
          by_contra h; exact hall ⟨a, ha, h⟩
        have e2 : Rch (U \ {v}) a' y := by
          by_contra h; exact hall ⟨a', ha', h⟩
        exact e1.trans (rch_symm e2)
      refine ih v hvU.1 hvR a ha y hyv hay ?_
      have hlt : {w | Rch (U \ {v}) a w}.ncard < {w | Rch (U \ {y}) b w}.ncard := by
        refine Set.ncard_lt_ncard ⟨fun w hw => ?_, fun h => ?_⟩ hfin
        · have hwU := rch_mem ha hw
          have hwy : ¬ Rch (U \ {v}) w y := fun h => hay (Relation.ReflTransGen.trans hw h)
          by_contra hwb
          rcases rch_or (hU y hy w hwU.1) with h | ⟨b₁, hb₁, hyb, h⟩
          · subst h; exact hwy Relation.ReflTransGen.refl
          · have h5 := rch_avoid (v := v) h fun h6 => hwb (hv.trans h6)
            have h7 : b₁ ≠ v := by
              rintro rfl
              exact hwb (hv.trans h)
            have hs : (U \ {y}) \ {v} ⊆ U \ {v} := fun p hp => ⟨hp.1.1, hp.2⟩
            have h8 : Rch (U \ {v}) b₁ w := rch_mono hs h5
            have h9 : Lk (U \ {v}) y b₁ := ⟨hyb, hyv, ⟨hb₁, h7⟩⟩
            exact hwy (rch_symm (Relation.ReflTransGen.head h9 h8))
        · exact (rch_mem ha (h hv)).2 rfl
      omega
  have h0 := hcut y₀ hy₀ ⟨q₀, hq₀, hqy₀⟩
  unfold Cn at h0
  push Not at h0
  obtain ⟨b, hb, b', hb', hbb⟩ := h0
  exact main _ y₀ hy₀ ⟨q₀, hq₀, hqy₀⟩ b hb b' hb' hbb le_rfl

/-! ## All fillings are equivalent -/

/-- A nonempty set outside `R` that is connected with `R` touches `R`. -/
theorem exists_touch {R E : Set Cell} (h : ConnectedShape (R ∪ E)) (hR : ∃ r, r ∈ R) (hE : ∃ e, e ∈ E)
    (hd : ∀ p ∈ E, p ∉ R) : ∃ y ∈ E, ∃ q ∈ R, grid.Adj q y := by
  obtain ⟨r, hr⟩ := hR
  obtain ⟨e, he⟩ := hE
  by_contra hno
  have key : ∀ w, Rch (R ∪ E) r w → w ∈ R := by
    intro w hw
    induction hw with
    | refl => exact hr
    | @tail w w' _ hl ih =>
      exact hl.2.2.resolve_right fun h => hno ⟨w', h, w, ih, hl.1⟩
  exact hd e he (key e (rch_of_conn h (Or.inl hr) (Or.inr he)))

/-- The port `y` is filled; the other modules stay in the region. -/
theorem fill_port {R U E : Set Cell} {m N : ℕ} {y : Cell} (hRf : R.Finite) (hR : ConnectedShape R)
    (hU : Cn U) (hcl : ∀ p ∈ U, ∀ q, grid.Adj p q → q ∈ R ∨ q ∈ U) (hd : ∀ p ∈ U, p ∉ R)
    (hy : y ∈ U) (hyR : ∃ q ∈ R, grid.Adj q y) (hE : E ⊆ U) (hEf : E.Finite) (hEm : E.ncard = m + 1)
    (hc : ConnectedShape (R ∪ E)) (hN : R.ncard + (m + 1) = N) :
    ∃ (T : ℕ) (E' : Set Cell), ParRun T (R ∪ E) (insert y R ∪ E') ∧ E' ⊆ U \ {y} ∧ E'.Finite ∧
      E'.ncard = m ∧ ConnectedShape (insert y R ∪ E') ∧ T ≤ 2 ^ (m + 1) * (8 * N) := by
  have hdis : Disjoint R E := Set.disjoint_left.2 fun p h1 h2 => hd p (hE h2) h1
  have hSf : (R ∪ E).Finite := hRf.union hEf
  have hSn : (R ∪ E).ncard = N := by rw [Set.ncard_union_eq hdis hRf hEf, hEm, hN]
  obtain ⟨T, S', hr, h1, h2, h3, h4⟩ : ∃ (T : ℕ) (S' : Set Cell), ParRun T (R ∪ E) S' ∧ R ⊆ S' ∧
      y ∈ S' ∧ S' ⊆ R ∪ U ∧ T ≤ 2 ^ (m + 1) * (8 * N) := by
    by_cases hyE : y ∈ E
    · exact ⟨0, R ∪ E, ParRun.nil _, Set.subset_union_left, Or.inr hyE,
        Set.union_subset_union_right _ hE, Nat.zero_le _⟩
    have hyS : y ∉ R ∪ E := fun h => h.elim (hd y hy) hyE
    obtain ⟨e, he⟩ : E.Nonempty := by
      rw [← Set.ncard_pos hEf]; omega
    rcases last_hit (hU e (hE he) y hy) hyS with ⟨h1, -⟩ | ⟨g, hg, hgU, x, hx, hgx, hxy⟩
    · exact absurd (Or.inr he) h1
    · refine fill_aux (W := R ∪ U) (R := R) ?_ (m + 1) (R ∪ E) R g x y hc hSf hSn hR subset_rfl
        Set.subset_union_left (Set.union_subset_union_right _ hE) (by omega) hg (hd g hgU) hx hgx hxy
        hyS hyR
      exact fun p hp hpR q hpq => hcl p (hp.resolve_left hpR) q hpq
  obtain ⟨n1, f1, c1⟩ := ParRun.keep hr hc hSf
  have hsub : insert y R ⊆ S' := by
    rintro v (rfl | hv)
    · exact h2
    · exact h1 hv
  have hun : insert y R ∪ (S' \ insert y R) = S' := Set.union_sdiff_cancel hsub
  have hcard := Set.ncard_sdiff_add_ncard_of_subset hsub f1
  rw [Set.ncard_insert_of_notMem (hd y hy) hRf] at hcard
  refine ⟨T, S' \ insert y R, by rwa [hun], fun v hv => ?_, f1.subset Set.sdiff_subset, by omega,
    by rwa [hun], h4⟩
  exact ⟨(h3 hv.1).resolve_left fun h => hv.2 (Or.inr h), fun h => hv.2 (Or.inl h)⟩

/-- **All fillings are equivalent**: two sets of `m` modules in the region `U`, each connected with `R`, are
joined by a run. -/
theorem all_reach {N : ℕ} (m : ℕ) : ∀ (R U E₁ E₂ : Set Cell), R.Finite → ConnectedShape R → Cn U →
    (∀ p ∈ U, ∀ q, grid.Adj p q → q ∈ R ∨ q ∈ U) → (∀ p ∈ U, p ∉ R) →
    E₁ ⊆ U → E₁.Finite → E₁.ncard = m → ConnectedShape (R ∪ E₁) →
    E₂ ⊆ U → E₂.Finite → E₂.ncard = m → ConnectedShape (R ∪ E₂) → R.ncard + m = N →
    ∃ T ≤ 2 ^ (m + 2) * (8 * N), ParRun T (R ∪ E₁) (R ∪ E₂) := by
  induction m with
  | zero =>
    intro R U E₁ E₂ _ _ _ _ _ _ f1 n1 _ _ f2 n2 _ _
    rw [(Set.ncard_eq_zero f1).1 n1, (Set.ncard_eq_zero f2).1 n2]
    exact ⟨0, Nat.zero_le _, ParRun.nil _⟩
  | succ m ih =>
    intro R U E₁ E₂ hRf hR hU hcl hd s1 f1 n1 c1 s2 f2 n2 c2 hN
    have hne : ∃ y ∈ U, ∃ q ∈ R, grid.Adj q y := by
      have he : E₁.Nonempty := by
        rw [← Set.ncard_pos f1]; omega
      obtain ⟨y, hy, h⟩ := exists_touch c1 (conn_nonempty hR) he fun p hp => hd p (s1 hp)
      exact ⟨y, s1 hy, h⟩
    obtain ⟨y, hy, hyR, hUy⟩ := exists_port hRf hU hcl hd hne
    obtain ⟨T₁, F₁, r1, a1, b1, d1, e1, t1⟩ := fill_port hRf hR hU hcl hd hy hyR s1 f1 n1 c1 hN
    obtain ⟨T₂, F₂, r2, a2, b2, d2, e2, t2⟩ := fill_port hRf hR hU hcl hd hy hyR s2 f2 n2 c2 hN
    have hn := Set.ncard_insert_of_notMem (hd y hy) hRf
    obtain ⟨T, t, r⟩ := ih (insert y R) (U \ {y}) F₁ F₂ (hRf.insert y) (Small.conn_insert hR hyR) hUy
      (by
        intro p hp q hpq
        rcases hcl p hp.1 q hpq with h | h
        · exact Or.inl (Or.inr h)
        · by_cases hq : q = y
          · exact Or.inl (Or.inl hq)
          · exact Or.inr ⟨h, hq⟩)
      (fun p hp h => h.elim hp.2 (hd p hp.1)) a1 b1 d1 e1 a2 b2 d2 e2 (by omega)
    refine ⟨T₁ + T + T₂, ?_, (r1.append r).append (ParRun.symm r2 c2)⟩
    have : 2 ^ (m + 1 + 2) * (8 * N) = 2 ^ (m + 1) * (8 * N) + 2 ^ (m + 2) * (8 * N) +
      2 ^ (m + 1) * (8 * N) := by ring
    omega

/-! ## Levels -/

theorem lv_box {R : Set Cell} {k : Cell} (d : ℕ) : Lv R k d ⊆
    ((Finset.Icc (k.1 - d) (k.1 + d) ×ˢ Finset.Icc (k.2 - d) (k.2 + d) : Finset Cell) : Set Cell) := by
  induction d with
  | zero =>
    intro p hp
    rw [show p = k from hp]
    simp
  | succ d ih =>
    intro p hp
    simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc] at ih ⊢
    rcases hp with hp | ⟨-, q, hq, hqp⟩
    · have := ih hp
      simp only [Set.mem_prod, Set.mem_Icc] at this
      push_cast
      omega
    · have := ih hq
      simp only [Set.mem_prod, Set.mem_Icc] at this
      have h1 := adj_iff.1 hqp
      push_cast
      omega

theorem lv_finite {R : Set Cell} {k : Cell} (d : ℕ) : (Lv R k d).Finite :=
  (Finset.finite_toSet _).subset (lv_box d)

theorem lv_ncard {R : Set Cell} {k : Cell} (d : ℕ) : (Lv R k d).ncard ≤ (2 * d + 1) ^ 2 := by
  refine (Set.ncard_le_ncard (lv_box d) (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, Finset.card_product, Int.card_Icc, Int.card_Icc,
    show (k.1 + d + 1 - (k.1 - d)).toNat = 2 * d + 1 by omega,
    show (k.2 + d + 1 - (k.2 - d)).toNat = 2 * d + 1 by omega, sq]

theorem self_mem_lv {R : Set Cell} {k : Cell} (d : ℕ) : k ∈ Lv R k d :=
  lv_mono (Nat.zero_le d) (rfl : k ∈ Lv R k 0)

theorem conn_lv {R : Set Cell} {k : Cell} (hR : ConnectedShape R) (hk : ∃ q ∈ R, grid.Adj q k) (d : ℕ) :
    ConnectedShape (R ∪ Lv R k d) := by
  induction d with
  | zero => exact gs_connected_union hR fun c hc => by rw [show c = k from hc]; exact hk
  | succ d ih =>
    rw [show R ∪ Lv R k (d + 1) = (R ∪ Lv R k d) ∪ {x | x ∉ R ∧ ∃ y ∈ Lv R k d, grid.Adj y x} from
      (Set.union_assoc _ _ _).symm]
    refine gs_connected_union ih ?_
    rintro c ⟨-, y, hy, h⟩
    exact ⟨y, Or.inr hy, h⟩

/-- Between two levels there are connected sets of every size. -/
theorem exists_between {R : Set Cell} {k : Cell} {ρ D : ℕ} (hR : ConnectedShape R)
    (hk : ∃ q ∈ R, grid.Adj q k) (h : ρ ≤ D) (i : ℕ) : (Lv R k ρ).ncard + i ≤ (Lv R k D).ncard →
    ∃ G : Set Cell, Lv R k ρ ⊆ G ∧ G ⊆ Lv R k D ∧ G.ncard = (Lv R k ρ).ncard + i ∧
      ConnectedShape (R ∪ G) := by
  induction i with
  | zero => exact fun _ => ⟨_, subset_rfl, lv_mono h, rfl, conn_lv hR hk ρ⟩
  | succ i ih =>
    intro hi
    obtain ⟨G, h1, h2, h3, h4⟩ := ih (by omega)
    have hGf := (lv_finite D).subset h2
    obtain ⟨x, hx, hxG, y, hy, hyx⟩ : ∃ x ∈ Lv R k D, x ∉ G ∧ ∃ y ∈ G, grid.Adj y x := by
      by_contra hno
      have key : ∀ d ≤ D, Lv R k d ⊆ G := by
        intro d
        induction d with
        | zero =>
          intro _ p hp
          rw [show p = k from hp]
          exact h1 (self_mem_lv ρ)
        | succ d ih2 =>
          intro hd p hp
          by_contra hpG
          rcases hp with hp' | ⟨h5, y, hy, hyp⟩
          · exact hpG (ih2 (by omega) hp')
          · exact hno ⟨p, lv_mono hd (Or.inr ⟨h5, y, hy, hyp⟩), hpG, y, ih2 (by omega) hy, hyp⟩
      have := Set.ncard_le_ncard (key D le_rfl) hGf
      omega
    refine ⟨insert x G, fun p hp => Or.inr (h1 hp), ?_, ?_, ?_⟩
    · rintro p (rfl | hp)
      · exact hx
      · exact h2 hp
    · rw [Set.ncard_insert_of_notMem hxG hGf]; omega
    · rw [Set.union_insert]
      exact Small.conn_insert h4 ⟨y, Or.inr hy, hyx⟩

end Soak

/-! ## The obligation -/

/-- **Soak** (`SoakStmt` of TwoBirth.lean): a large set of modules in the region of `k` fills all cells within
`ρ` steps from `k`, in `O(n)` steps. -/
theorem soakStmt : SoakStmt := by
  intro ρ D
  refine ⟨2 ^ ((2 * D + 1) ^ 2 + 2) * 8, fun R E k hR hc hf hdis hk hkR hED hE => ?_⟩
  have hRf : R.Finite := hf.subset Set.subset_union_left
  have hEf : E.Finite := hf.subset Set.subset_union_right
  have hEn := (Set.ncard_le_ncard hED (Soak.lv_finite D)).trans (Soak.lv_ncard D)
  have hρ := (Soak.lv_ncard (R := R) (k := k) ρ).trans hE
  by_cases h : ρ ≤ D
  swap
  · have hs : E ⊆ Lv R k ρ := hED.trans (lv_mono (by omega))
    have he := Set.eq_of_subset_of_ncard_le hs hρ (Soak.lv_finite ρ)
    exact ⟨0, E, ParRun.nil _, hdis, he ▸ subset_rfl, hED, Nat.zero_le _⟩
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hρ
  obtain ⟨G, g1, g2, g3, g4⟩ := Soak.exists_between hR hkR h i
    (hi ▸ Set.ncard_le_ncard hED (Soak.lv_finite D))
  have hkR' : k ∈ Rᶜ := fun h => Set.disjoint_left.1 hdis h hk
  obtain ⟨U, hU⟩ : ∃ U : Set Cell, U = {v | Rch Rᶜ k v} := ⟨_, rfl⟩
  have hUR : ∀ p ∈ U, p ∉ R := fun p hp => by
    rw [hU] at hp
    exact Soak.rch_mem hkR' hp
  have hcl : ∀ p ∈ U, ∀ q, grid.Adj p q → q ∈ R ∨ q ∈ U := by
    intro p hp q hpq
    by_cases hq : q ∈ R
    · exact Or.inl hq
    · right
      have hpR := hUR p hp
      rw [hU] at hp ⊢
      exact Relation.ReflTransGen.tail hp ⟨hpq, hpR, hq⟩
  have hkU : k ∈ U := by rw [hU]; exact Relation.ReflTransGen.refl
  have hLU : ∀ d, Lv R k d ⊆ U := by
    intro d
    induction d with
    | zero => intro p hp; rw [show p = k from hp]; exact hkU
    | succ d ih =>
      rintro p (hp | ⟨hpR, q, hq, hqp⟩)
      · exact ih hp
      · exact (hcl q (ih hq) p hqp).resolve_left hpR
  have hcn : Soak.Cn U := by
    rw [hU]
    exact Soak.conn_cn (conn_part k)
  have hGU := g2.trans (hLU D)
  obtain ⟨T, hT, hr⟩ := Soak.all_reach (N := (R ∪ E).ncard) E.ncard R U E G hRf hR hcn hcl hUR
    (hED.trans (hLU D)) hEf rfl hc hGU ((Soak.lv_finite D).subset g2) (g3.trans hi.symm) g4
    (Set.ncard_union_eq hdis hRf hEf).symm
  refine ⟨T, G, hr, Set.disjoint_left.2 fun p h1 h2 => hUR p (hGU h2) h1, g1, g2, hT.trans ?_⟩
  have h1 : 2 ^ (E.ncard + 2) ≤ 2 ^ ((2 * D + 1) ^ 2 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc 2 ^ (E.ncard + 2) * (8 * (R ∪ E).ncard)
      ≤ 2 ^ ((2 * D + 1) ^ 2 + 2) * (8 * (R ∪ E).ncard) := Nat.mul_le_mul_right _ h1
    _ = 2 ^ ((2 * D + 1) ^ 2 + 2) * 8 * (R ∪ E).ncard := by ring
    _ ≤ _ := Nat.le_add_right _ _

/-- The obligation B of the second design with Soak proved: Push, Seed, Walk and Dock are left. -/
theorem birthStmt_of_four (hP : PushStmt) (hSe : SeedStmt) (hW : WalkStmt) (hD : DockStmt) :
    BirthStmt :=
  birthStmt_of_worm hP soakStmt hSe hW hD

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Birth
