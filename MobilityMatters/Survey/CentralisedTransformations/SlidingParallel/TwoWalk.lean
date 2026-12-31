module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoBirth
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoHop

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, second design: a worm walks in `O(n)` steps

Hub task #7118, obligation **Walk** of the birth of the thick blocks (TwoBirth.lean, #7109). **Our own
schedule, not the printed one** of [Michail2019Transformation] Theorem 19 (p. 32). The idea of moving
modules as holes inside a thick body is that of Akitaya, Fekete, Kramer, Molaei, Rieck, Stock, Wallner,
*Sliding Squares in Parallel*, arXiv 2412.05523v2.

| source | Lean name | status |
|---|---|---|
| Walk as named in TwoBirth.lean (own) | `walkStmt` | PROVED (no hypothesis besides `PushStmt`, which is a premise inside the statement `WalkStmt`) |
| one new cell at the head, paid by the farthest extra (own) | `WalkPot.fill` | PROVED (premises: `PushAt c`, at least 30 extras, contact with the rest) |
| the head goes to a neighbour (own) | `WalkPot.advance` | PROVED (same premises) |

No row of the survey is booked. `SoakStmt`, `SeedStmt` and `DockStmt` are not used and not touched.

**Proof.** The cores `K` carry labels `h`: the head `r` has label 0, and every other core has a neighbour in
`K` with a smaller label. This is a spanning tree of `K` with bounds on the depth. Every extra `p` carries a
number `d p` such that a core of label at most `d p` covers `p` (`Cv`: the square of the core or of a
neighbour of it). The potential is the sum of `d p` over the extras.

* *Trim* (`trim`). The head and its neighbour in `K` cover at most 26 cells, so with 30 extras there is a
  third core. Take one, `l`, of the largest label. Either `l` is not needed and is dropped from `K`, or some
  extra `e` is covered by `l` only, and then `h l ≤ d e`.
* *Fill* (`fill`). A push at the head fills a missing cell and leaves a hole at `r`; the hole slides along
  the tree to `l` in at most `h l` steps; a push backwards takes `e` out. The cost is at most `2 c + d e`, and
  the potential falls by `d e`.
* *Advance* (`advance`). At most 9 fills complete the square of the next head. The labels and the numbers
  `d p` go up by one, so the potential goes up by `M`.
* *Contact*. The shape stays connected as long as a module covered by the head is in or next to the rest,
  since a fill never takes out an extra that the head covers. At first the worm goes to a core with this
  property, for which no module moves, and enters the rest after at most 4 advances. After that it stays in
  the rest and follows a shortest path to `r'`.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Birth

open MobilityMatters.Assemble.Matter.Centralised.Parallel
open MobilityMatters.Problems (unit4 rot90)

namespace WalkPot

/-! ## Cells in coordinates -/

theorem adj_iff {a b : Cell} : grid.Adj a b ↔ (b.1 = a.1 + 1 ∧ b.2 = a.2) ∨ (b.1 = a.1 ∧ b.2 = a.2 + 1) ∨
    (b.1 = a.1 - 1 ∧ b.2 = a.2) ∨ (b.1 = a.1 ∧ b.2 = a.2 - 1) := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    have := mem_unit4_iff.1 hw
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  · intro h
    refine ⟨b - a, mem_unit4_iff.2 ?_, (add_sub_cancel a b).symm⟩
    simp only [Prod.fst_sub, Prod.snd_sub]
    omega

theorem nb_iff {k p : Cell} : p ∈ nb k ↔ k.1 - 1 ≤ p.1 ∧ p.1 ≤ k.1 + 1 ∧ k.2 - 1 ≤ p.2 ∧ p.2 ≤ k.2 + 1 := by
  simp only [nb, Set.mem_ofPred_eq, abs_le]
  omega

/-- The cells that the core `k` covers: the squares of `k` and of its neighbours. -/
def Cv (k : Cell) : Set Cell := {p | ∃ k', (k' = k ∨ grid.Adj k k') ∧ p ∈ nb k'}

theorem cv_iff {k p : Cell} : p ∈ Cv k ↔ k.1 - 2 ≤ p.1 ∧ p.1 ≤ k.1 + 2 ∧ k.2 - 2 ≤ p.2 ∧ p.2 ≤ k.2 + 2 ∧
    ((k.1 - 1 ≤ p.1 ∧ p.1 ≤ k.1 + 1) ∨ (k.2 - 1 ≤ p.2 ∧ p.2 ≤ k.2 + 1)) := by
  constructor
  · rintro ⟨k', h1 | h1, h2⟩
    · subst h1
      have := nb_iff.1 h2
      omega
    · have := nb_iff.1 h2
      have := adj_iff.1 h1
      omega
  · intro h
    by_cases h1 : p.1 = k.1 + 2
    · exact ⟨(k.1 + 1, k.2), Or.inr (adj_iff.2 (by simp)), nb_iff.2 (by dsimp only; omega)⟩
    by_cases h2 : p.1 = k.1 - 2
    · exact ⟨(k.1 - 1, k.2), Or.inr (adj_iff.2 (by simp)), nb_iff.2 (by dsimp only; omega)⟩
    by_cases h3 : p.2 = k.2 + 2
    · exact ⟨(k.1, k.2 + 1), Or.inr (adj_iff.2 (by simp)), nb_iff.2 (by dsimp only; omega)⟩
    by_cases h4 : p.2 = k.2 - 2
    · exact ⟨(k.1, k.2 - 1), Or.inr (adj_iff.2 (by simp)), nb_iff.2 (by dsimp only; omega)⟩
    exact ⟨k, Or.inl rfl, nb_iff.2 (by omega)⟩

theorem nb_sub_cv (k : Cell) : nb k ⊆ Cv k := fun _ h => ⟨k, Or.inl rfl, h⟩

theorem nb_sub_cv_adj {k k' : Cell} (h : grid.Adj k k') : nb k' ⊆ Cv k := fun _ h' => ⟨k', Or.inr h, h'⟩

theorem nb_card (k : Cell) : (nb k).Finite ∧ (nb k).ncard ≤ 9 := by
  classical
  have hs : nb k ⊆ (((Finset.Icc (k.1 - 1) (k.1 + 1)) ×ˢ (Finset.Icc (k.2 - 1) (k.2 + 1)) :
      Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    intro p hp
    have := nb_iff.1 hp
    simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
    omega
  refine ⟨(Finset.finite_toSet _).subset hs, (Set.ncard_le_ncard hs (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset, Finset.card_product, Int.card_Icc, Int.card_Icc]
  have h1 : (k.1 + 1 + 1 - (k.1 - 1)).toNat = 3 := by omega
  have h2 : (k.2 + 1 + 1 - (k.2 - 1)).toNat = 3 := by omega
  rw [h1, h2]

/-- The cells covered by `0` or by `(a, b)`. -/
def two26 (a b : ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-3) 3) ×ˢ (Finset.Icc (-3) 3)).filter fun p =>
    (-2 ≤ p.1 ∧ p.1 ≤ 2 ∧ -2 ≤ p.2 ∧ p.2 ≤ 2 ∧ ((-1 ≤ p.1 ∧ p.1 ≤ 1) ∨ (-1 ≤ p.2 ∧ p.2 ≤ 1))) ∨
    (a - 2 ≤ p.1 ∧ p.1 ≤ a + 2 ∧ b - 2 ≤ p.2 ∧ p.2 ≤ b + 2 ∧
      ((a - 1 ≤ p.1 ∧ p.1 ≤ a + 1) ∨ (b - 1 ≤ p.2 ∧ p.2 ≤ b + 1)))

/-- **Two adjacent cores cover at most 26 cells**, so one of 30 extras is not covered by them. -/
theorem exists_far {E : Finset Cell} (hE : 30 ≤ E.card) {r k : Cell} (h : grid.Adj r k) :
    ∃ p ∈ E, p ∉ Cv r ∧ p ∉ Cv k := by
  classical
  by_contra hno
  push Not at hno
  have hinj : Function.Injective (fun p : Cell => p - r) := fun p q h => sub_left_injective h
  have key : ∀ a b : ℤ, k.1 = r.1 + a → k.2 = r.2 + b → (two26 a b).card ≤ 26 →
      -1 ≤ a → a ≤ 1 → -1 ≤ b → b ≤ 1 → False := by
    intro a b ha hb hc a1 a2 b1 b2
    have hs : E.image (fun p : Cell => p - r) ⊆ two26 a b := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      simp only [two26, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.fst_sub, Prod.snd_sub]
      by_cases h1 : p ∈ Cv r
      · have := cv_iff.1 h1
        omega
      · have := cv_iff.1 (hno p hp h1)
        omega
    have h2 := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ hinj] at h2
    omega
  rcases adj_iff.1 h with h | h | h | h
  · exact key 1 0 h.1 (by omega) (by decide +kernel) (by omega) (by omega) (by omega) (by omega)
  · exact key 0 1 (by omega) h.2 (by decide +kernel) (by omega) (by omega) (by omega) (by omega)
  · exact key (-1) 0 (by omega) (by omega) (by decide +kernel) (by omega) (by omega) (by omega) (by omega)
  · exact key 0 (-1) (by omega) (by omega) (by decide +kernel) (by omega) (by omega) (by omega) (by omega)

/-! ## Labels -/

/-- `h` labels the cells of `K`: the root `r` has label 0, and every other cell has a neighbour in `K` with
a smaller label. -/
structure Lab (K : Set Cell) (h : Cell → ℕ) (r : Cell) : Prop where
  mem : r ∈ K
  zero : h r = 0
  par : ∀ k ∈ K, k ≠ r → ∃ j ∈ K, grid.Adj j k ∧ h j < h k

theorem Lab.rch {K S : Set Cell} {h : Cell → ℕ} {r : Cell} (hL : Lab K h r) (hK : K ⊆ S) :
    ∀ n, ∀ k ∈ K, h k ≤ n → Rch S r k := by
  intro n
  induction n with
  | zero =>
    intro k hk hn
    by_cases hkr : k = r
    · rw [hkr]
    · obtain ⟨j, -, -, h2⟩ := hL.par k hk hkr
      omega
  | succ n ih =>
    intro k hk hn
    by_cases hkr : k = r
    · rw [hkr]
    · obtain ⟨j, hj, h1, h2⟩ := hL.par k hk hkr
      exact Relation.ReflTransGen.tail (ih j hj (by omega)) ⟨h1, hK hj, hK hk⟩

theorem Lab.conn {K : Set Cell} {h : Cell → ℕ} {r : Cell} (hL : Lab K h r) : ConnectedShape K :=
  conn_of_rch hL.mem fun k hk => hL.rch subset_rfl (h k) k hk le_rfl

/-- A finite connected set has labels from each of its cells, at most its size, and 1 next to the root. -/
theorem exists_lab {K : Set Cell} (hK : ConnectedShape K) (hf : K.Finite) {r : Cell} (hr : r ∈ K) :
    ∃ h, Lab K h r ∧ (∀ k ∈ K, h k ≤ K.ncard) ∧ ∀ k ∈ K, grid.Adj r k → h k = 1 := by
  have hsub := sub_lv (R := Kᶜ) hK hf disjoint_compl_left hr
  have hin : ∀ d, Lv Kᶜ r d ⊆ K := by
    intro d
    induction d with
    | zero => exact Set.singleton_subset_iff.2 hr
    | succ d ih => exact Set.union_subset ih fun x hx => not_not.1 hx.1
  have hpar : ∀ k ∈ K, k ≠ r → ∃ j ∈ K, grid.Adj j k ∧
      sInf {d | j ∈ Lv Kᶜ r d} < sInf {d | k ∈ Lv Kᶜ r d} := by
    intro k hk hkr
    have h1 : k ∈ Lv Kᶜ r (sInf {d | k ∈ Lv Kᶜ r d}) := Nat.sInf_mem (s := {d | k ∈ Lv Kᶜ r d}) ⟨_, hsub hk⟩
    have h2 : ∀ m, m < sInf {d | k ∈ Lv Kᶜ r d} → k ∉ Lv Kᶜ r m := fun m hm => Nat.notMem_of_lt_sInf hm
    generalize sInf {d | k ∈ Lv Kᶜ r d} = t at h1 h2 ⊢
    cases t with
    | zero => exact absurd h1 hkr
    | succ t =>
      rcases h1 with h1 | ⟨-, y, hy, hyk⟩
      · exact absurd h1 (h2 t (Nat.lt_succ_self t))
      · exact ⟨y, hin _ hy, hyk, Nat.lt_succ_of_le (Nat.sInf_le hy)⟩
  have h0 : sInf {d | r ∈ Lv Kᶜ r d} = 0 := Nat.le_zero.1 (Nat.sInf_le (show r ∈ Lv Kᶜ r 0 from rfl))
  refine ⟨fun k => sInf {d | k ∈ Lv Kᶜ r d}, ⟨hr, h0, hpar⟩, fun k hk => Nat.sInf_le (hsub hk),
    fun k hk hrk => ?_⟩
  obtain ⟨j, -, -, hj⟩ := hpar k hk hrk.ne.symm
  have h1 : sInf {d | k ∈ Lv Kᶜ r d} ≤ 1 :=
    Nat.sInf_le (show k ∈ Lv Kᶜ r 1 from Or.inr ⟨fun h => h hk, r, rfl, hrk⟩)
  change sInf {d | k ∈ Lv Kᶜ r d} = 1
  omega

/-! ## Connection of a worm -/

theorem step_or {S : Set Cell} {a b : Cell} (h : b = a ∨ grid.Adj a b) (ha : a ∈ S) (hb : b ∈ S) :
    Rch S a b := by
  rcases h with rfl | h
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨h, ha, hb⟩

/-- From `k` to a cell of its square in two steps, first along the row. -/
theorem corner {k p : Cell} (h : p ∈ nb k) : ∃ m : Cell, (m = k ∨ grid.Adj k m) ∧ (p = m ∨ grid.Adj m p) ∧
    m ∈ nb k ∧ p ∈ nb m := by
  have h1 := nb_iff.1 h
  refine ⟨(p.1, k.2), ?_, ?_, nb_iff.2 (by dsimp only; omega), nb_iff.2 (by dsimp only; omega)⟩
  · rw [adj_iff, Prod.ext_iff]
    dsimp only
    omega
  · rw [adj_iff, Prod.ext_iff]
    dsimp only
    omega

theorem nb_rch {S : Set Cell} {k p : Cell} (hk : nb k ⊆ S) (h : p ∈ nb k) : Rch S k p := by
  obtain ⟨m, h1, h2, h3, -⟩ := corner h
  exact (step_or h1 (hk (self_mem_nb k)) (hk h3)).trans (step_or h2 (hk h3) (hk h))

theorem cv_rch {S : Set Cell} {k p : Cell} (hk : nb k ⊆ S) (h : p ∈ Cv k) (hp : p ∈ S) : Rch S k p := by
  have h1 := cv_iff.1 h
  obtain ⟨m, hm, hmp⟩ : ∃ m ∈ nb k, p = m ∨ grid.Adj m p := by
    refine ⟨(max (k.1 - 1) (min p.1 (k.1 + 1)), max (k.2 - 1) (min p.2 (k.2 + 1))),
      nb_iff.2 (by dsimp only; omega), ?_⟩
    rw [adj_iff, Prod.ext_iff]
    dsimp only
    omega
  exact (nb_rch hk hm).trans (step_or hmp (hk hm) hp)

/-- A module covered by `r` lies in the rest or next to it. -/
def Contact (R S : Set Cell) (r : Cell) : Prop := ∃ q ∈ R, ∃ e ∈ S, e ∈ Cv r ∧ (q = e ∨ grid.Adj e q)

theorem worm_conn {R S K : Set Cell} {h : Cell → ℕ} {r : Cell} (hR : ConnectedShape R) (hRS : R ⊆ S)
    (hL : Lab K h r) (hfull : ∀ k ∈ K, nb k ⊆ S) (hcov : ∀ p ∈ S, p ∉ R → ∃ k ∈ K, p ∈ Cv k)
    (hc : Contact R S r) : ConnectedShape S := by
  have hKS : K ⊆ S := fun k hk => hfull k hk (self_mem_nb k)
  refine conn_of_rch (hKS hL.mem) fun p hp => ?_
  by_cases hpR : p ∈ R
  · obtain ⟨q, hq, e, he, her, heq⟩ := hc
    exact ((cv_rch (hfull r hL.mem) her he).trans (step_or heq he (hRS hq))).trans
      (rch_mono hRS (rch_of_conn hR hq hpR))
  · obtain ⟨k, hk, hkp⟩ := hcov p hp hpR
    exact (hL.rch hKS _ k hk le_rfl).trans (cv_rch (hfull k hk) hkp hp)

/-! ## The hole slides along the labels -/

theorem slide {S : Set Cell} {j k : Cell} (hjk : grid.Adj j k) (hj : j ∈ S) (hk : nb k ⊆ S) :
    ParRun 1 (S \ {j}) (S \ {k}) := by
  have hne : j ≠ k := hjk.ne
  obtain ⟨w, hw, rfl⟩ := hjk
  have h := hole_step (U := S) (W := Set.univ) hw fun c hc =>
    ⟨hk (nb_iff.2 (by simp only [Near] at hc; omega)), Set.mem_univ c⟩
  have h1 : ParStep (S \ {j}) (insert j ((S \ {j}) \ {j + w})) := by
    refine Or.inl ⟨{0}, fun _ => j + w, fun _ => j, fun _ => rot90 w, fun _ => Set.univ,
      ⟨fun _ _ => h, ?_⟩, ?_⟩
    · intro i hi i' hi' hii
      exact absurd ((Finset.mem_singleton.1 hi).trans (Finset.mem_singleton.1 hi').symm) hii
    · ext p
      simp only [rest, pts, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union,
        Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, exists_eq_left]
      exact or_comm
  have h2 : insert j ((S \ {j}) \ {j + w}) = S \ {j + w} := by
    ext p
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | h)
      · exact ⟨hj, hne⟩
      · exact ⟨h.1.1, h.2⟩
    · intro h
      by_cases hp : p = j
      · exact Or.inl hp
      · exact Or.inr ⟨⟨h.1, hp⟩, h.2⟩
  rw [h2] at h1
  exact ParRun.cons h1 (ParRun.nil _)

theorem hole_run {S K : Set Cell} {h : Cell → ℕ} {r : Cell} (hL : Lab K h r) (hfull : ∀ k ∈ K, nb k ⊆ S) :
    ∀ n, ∀ k ∈ K, h k ≤ n → ∃ T ≤ h k, ParRun T (S \ {r}) (S \ {k}) := by
  intro n
  induction n with
  | zero =>
    intro k hk hn
    by_cases hkr : k = r
    · subst hkr
      exact ⟨0, Nat.zero_le _, ParRun.nil _⟩
    · obtain ⟨j, -, -, h2⟩ := hL.par k hk hkr
      omega
  | succ n ih =>
    intro k hk hn
    by_cases hkr : k = r
    · subst hkr
      exact ⟨0, Nat.zero_le _, ParRun.nil _⟩
    · obtain ⟨j, hj, h1, h2⟩ := hL.par k hk hkr
      obtain ⟨T, hT, hr⟩ := ih j hj (by omega)
      exact ⟨T + 1, by omega, hr.append (slide h1 (hfull j hj (self_mem_nb j)) (hfull k hk))⟩

/-! ## The state of the walk -/

/-- The state of a walk: the rest `R`, the extras `E`, labelled cores `K` with full squares, a neighbour of
the head in `K`, and numbers `d` such that a core of label at most `d p` covers the extra `p`. -/
structure Wk (R : Set Cell) (E : Finset Cell) (K : Set Cell) (h d : Cell → ℕ) (r : Cell) : Prop where
  conn : ConnectedShape (R ∪ (E : Set Cell))
  fin : R.Finite
  rest : ConnectedShape R
  dis : ∀ p ∈ E, p ∉ R
  lab : Lab K h r
  full : ∀ k ∈ K, nb k ⊆ R ∪ (E : Set Cell)
  two : ∃ k ∈ K, grid.Adj r k ∧ h k = 1
  cov : ∀ p ∈ E, ∃ k ∈ K, h k ≤ d p ∧ p ∈ Cv k

theorem Wk.finS {R K : Set Cell} {E : Finset Cell} {h d : Cell → ℕ} {r : Cell} (w : Wk R E K h d r) :
    (R ∪ (E : Set Cell)).Finite := w.fin.union E.finite_toSet

theorem Wk.finK {R K : Set Cell} {E : Finset Cell} {h d : Cell → ℕ} {r : Cell} (w : Wk R E K h d r) :
    K.Finite := w.finS.subset fun k hk => w.full k hk (self_mem_nb k)

/-- **Trim**: after dropping cores that are not needed, some extra is covered by one core `l` only, and
this core is not the head. -/
theorem trim {R : Set Cell} {E : Finset Cell} {h d : Cell → ℕ} {r : Cell} (hE : 30 ≤ E.card) :
    ∀ (n : ℕ) (K : Set Cell), K.ncard ≤ n → Wk R E K h d r → ∃ K', Wk R E K' h d r ∧
      ∃ l ∈ K', l ≠ r ∧ ∃ e ∈ E, e ∈ Cv l ∧ h l ≤ d e ∧ ∀ k ∈ K', e ∈ Cv k → k = l := by
  intro n
  induction n with
  | zero =>
    intro K hn w
    have h1 := (Set.ncard_pos w.finK).2 ⟨r, w.lab.mem⟩
    omega
  | succ n ih =>
    intro K hn w
    obtain ⟨k₂, hk₂, hrk, hone⟩ := w.two
    obtain ⟨p, hp, hp1, hp2⟩ := exists_far hE hrk
    obtain ⟨k, hk, -, hkp⟩ := w.cov p hp
    have hne : (K \ {r, k₂}).Nonempty := by
      refine ⟨k, hk, ?_⟩
      rintro (rfl | h1)
      · exact hp1 hkp
      · rw [Set.mem_singleton_iff] at h1
        subst h1
        exact hp2 hkp
    obtain ⟨l, ⟨hl, hl2⟩, hmax⟩ := Set.exists_max_image _ h (w.finK.subset Set.sdiff_subset) hne
    have hlr : l ≠ r := fun h1 => hl2 (Or.inl h1)
    have hlk : l ≠ k₂ := fun h1 => hl2 (Or.inr h1)
    have hmax' : ∀ j ∈ K, h j ≤ h l := by
      intro j hj
      obtain ⟨i, -, -, hi⟩ := w.lab.par l hl hlr
      by_cases h1 : j = r
      · rw [h1, w.lab.zero]; exact Nat.zero_le _
      by_cases h2 : j = k₂
      · rw [h2, hone]; omega
      · exact hmax j ⟨hj, fun h3 => h3.elim h1 h2⟩
    by_cases hneed : ∀ p ∈ E, ∃ k ∈ K, k ≠ l ∧ h k ≤ d p ∧ p ∈ Cv k
    · refine ih (K \ {l}) ?_ ⟨w.conn, w.fin, w.rest, w.dis, ⟨⟨w.lab.mem, hlr.symm⟩, w.lab.zero, ?_⟩,
        fun k hk => w.full k hk.1, ⟨k₂, ⟨hk₂, hlk.symm⟩, hrk, hone⟩, ?_⟩
      · have := Set.ncard_sdiff_singleton_add_one hl w.finK
        omega
      · rintro j ⟨hj, -⟩ hjr
        obtain ⟨i, hi, h1, h2⟩ := w.lab.par j hj hjr
        have := hmax' j hj
        exact ⟨i, ⟨hi, fun h3 => by rw [Set.mem_singleton_iff] at h3; subst h3; omega⟩, h1, h2⟩
      · intro p hp
        obtain ⟨k, h1, h2, h3⟩ := hneed p hp
        exact ⟨k, ⟨h1, h2⟩, h3⟩
    · push Not at hneed
      obtain ⟨e, he, hno⟩ := hneed
      obtain ⟨k, hk, h1, h2⟩ := w.cov e he
      have hkl : k = l := by
        by_contra h3
        exact hno k hk h3 h1 h2
      subst hkl
      refine ⟨K, w, k, hk, hlr, e, he, h2, h1, fun j hj hej => ?_⟩
      by_contra h3
      exact hno j hj h3 ((hmax' j hj).trans h1) hej

/-- **Fill**: a missing cell `y` of the square of a neighbour `s` of the head is filled by a far extra. The
number of steps is paid by the potential, and no module covered by the head is lost. -/
theorem fill {c : ℕ} (hP : PushAt c) {R K : Set Cell} {E : Finset Cell} {h d : Cell → ℕ} {r s y : Cell}
    (hE : 30 ≤ E.card) (w : Wk R E K h d r) (hc : Contact R (R ∪ (E : Set Cell)) r) (hrs : grid.Adj r s)
    (hy : y ∈ nb s) (hyS : y ∉ R ∪ (E : Set Cell)) :
    ∃ (T : ℕ) (E' : Finset Cell) (K' : Set Cell) (d' : Cell → ℕ),
      ParRun T (R ∪ (E : Set Cell)) (R ∪ (E' : Set Cell)) ∧ Wk R E' K' h d' r ∧ E'.card = E.card ∧
      T + ∑ p ∈ E', d' p ≤ 2 * c + ∑ p ∈ E, d p ∧ y ∈ R ∪ (E' : Set Cell) ∧
      ∀ p ∈ R ∪ (E : Set Cell), p ∈ Cv r → p ∈ R ∪ (E' : Set Cell) := by
  classical
  obtain ⟨K, w, l, hl, hlr, e, he, hel, hde, honly⟩ := trim hE _ K le_rfl w
  obtain ⟨k₂, hk₂, hrk, -⟩ := w.two
  obtain ⟨j, hj, hjl, hlt⟩ := w.lab.par l hl hlr
  have heS : e ∈ R ∪ (E : Set Cell) := Or.inr he
  have heR : e ∉ R := w.dis e he
  have hyR : y ∉ R := fun h1 => hyS (Or.inl h1)
  have hyE : y ∉ E := fun h1 => hyS (Or.inr h1)
  have hye : y ≠ e := fun h1 => hyS (h1 ▸ heS)
  have hrS : r ∈ R ∪ (E : Set Cell) := w.full r w.lab.mem (self_mem_nb r)
  have hyr : y ≠ r := fun h1 => hyS (h1 ▸ hrS)
  have her : e ∉ Cv r := fun h1 => hlr (honly r w.lab.mem h1).symm
  have hej : e ∉ Cv j := fun h1 => hjl.ne (honly j hj h1)
  have hen : e ∉ nb l := fun h1 => hej (nb_sub_cv_adj hjl h1)
  have hfe : ∀ k ∈ K, e ∉ nb k := by
    intro k hk h1
    have h2 := honly k hk (nb_sub_cv k h1)
    exact hen (h2 ▸ h1)
  have hel' : e ≠ l := fun h1 => hen (h1 ▸ self_mem_nb l)
  -- the push at the head
  obtain ⟨T₁, hT₁, a1⟩ := hP _ k₂ r s y w.conn w.finS hrk.symm hrs
    (fun h1 => hyS (w.full k₂ hk₂ (h1 ▸ hy))) (w.full k₂ hk₂) (w.full r w.lab.mem) hy hyS
  have e1 : insert y ((R ∪ (E : Set Cell)) \ {r}) = insert y (R ∪ (E : Set Cell)) \ {r} := by
    ext p
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | h1)
      · exact ⟨Or.inl rfl, hyr⟩
      · exact ⟨Or.inr h1.1, h1.2⟩
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, h2⟩
  rw [e1] at a1
  -- the hole slides to `l`
  obtain ⟨T₂, hT₂, a2⟩ := hole_run (S := insert y (R ∪ (E : Set Cell))) w.lab
    (fun k hk => (w.full k hk).trans (Set.subset_insert _ _)) _ l hl le_rfl
  -- the new shape
  have hmem : ∀ p, p ∈ R ∪ ((insert y (E.erase e) : Finset Cell) : Set Cell) ↔
      (p = y ∨ p ∈ R ∪ (E : Set Cell)) ∧ p ≠ e := by
    intro p
    simp only [Set.mem_union, Finset.mem_coe, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (h1 | rfl | h1)
      · exact ⟨Or.inr (Or.inl h1), fun h2 => heR (h2 ▸ h1)⟩
      · exact ⟨Or.inl rfl, hye⟩
      · exact ⟨Or.inr (Or.inr h1.2), h1.1⟩
    · rintro ⟨h1 | h1 | h1, h2⟩
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
  have hfull' : ∀ k ∈ K, nb k ⊆ R ∪ ((insert y (E.erase e) : Finset Cell) : Set Cell) := fun k hk p hp =>
    (hmem p).2 ⟨Or.inr (w.full k hk hp), fun h1 => hfe k hk (h1 ▸ hp)⟩
  have hcov' : ∀ p ∈ insert y (E.erase e), ∃ k ∈ K, h k ≤ (if p = y then 0 else d p) ∧ p ∈ Cv k := by
    intro p hp
    by_cases hpy : p = y
    · rw [ite_eq_left hpy]
      exact ⟨r, w.lab.mem, w.lab.zero.le, hpy ▸ nb_sub_cv_adj hrs hy⟩
    · rw [ite_eq_right hpy]
      exact w.cov p (Finset.mem_of_mem_erase ((Finset.mem_insert.1 hp).resolve_left hpy))
  have hkeep : ∀ p ∈ R ∪ (E : Set Cell), p ∈ Cv r →
      p ∈ R ∪ ((insert y (E.erase e) : Finset Cell) : Set Cell) := fun p hp h1 =>
    (hmem p).2 ⟨Or.inr hp, fun h2 => her (h2 ▸ h1)⟩
  have hconn' : ConnectedShape (R ∪ ((insert y (E.erase e) : Finset Cell) : Set Cell)) := by
    refine worm_conn w.rest Set.subset_union_left w.lab hfull' (fun p hp hpR => ?_) ?_
    · obtain ⟨k, hk, -, h1⟩ := hcov' p (Finset.mem_coe.1 (hp.resolve_left hpR))
      exact ⟨k, hk, h1⟩
    · obtain ⟨q, hq, e', he', h1, h2⟩ := hc
      exact ⟨q, hq, e', hkeep e' he' h1, h1, h2⟩
  have hw' : Wk R (insert y (E.erase e)) K h (fun p => if p = y then 0 else d p) r := by
    refine ⟨hconn', w.fin, w.rest, fun p hp => ?_, w.lab, hfull', w.two, hcov'⟩
    rcases Finset.mem_insert.1 hp with rfl | h1
    · exact hyR
    · exact w.dis p (Finset.mem_of_mem_erase h1)
  -- the push backwards at `l`
  obtain ⟨k', hk', hek⟩ := hel
  have hlk' : grid.Adj l k' := hk'.resolve_left fun h1 => hen (h1 ▸ hek)
  obtain ⟨T₃, hT₃, a3⟩ := hP _ j l k' e hconn' hw'.finS hjl hlk'
    (fun h1 => hfe j hj (h1 ▸ hek)) (hfull' j hj) (hfull' l hl) hek (fun h1 => ((hmem e).1 h1).2 rfl)
  have e3 : insert e ((R ∪ ((insert y (E.erase e) : Finset Cell) : Set Cell)) \ {l}) =
      insert y (R ∪ (E : Set Cell)) \ {l} := by
    ext p
    rw [Set.mem_insert_iff, Set.mem_sdiff, hmem, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | h1)
      · exact ⟨Or.inr heS, hel'⟩
      · exact ⟨h1.1.1, h1.2⟩
    · rintro ⟨h1, h2⟩
      by_cases hp : p = e
      · exact Or.inl hp
      · exact Or.inr ⟨⟨h1, hp⟩, h2⟩
  rw [e3] at a3
  have hyE' : y ∉ E.erase e := fun h1 => hyE (Finset.mem_of_mem_erase h1)
  refine ⟨T₁ + T₂ + T₃, insert y (E.erase e), K, _, (a1.append a2).append (ParRun.symm a3 hconn'), hw', ?_,
    ?_, (hmem y).2 ⟨Or.inl rfl, hye⟩, hkeep⟩
  · rw [Finset.card_insert_of_notMem hyE', Finset.card_erase_add_one he]
  · rw [Finset.sum_insert hyE', ite_eq_left rfl]
    have h1 : ∑ p ∈ E.erase e, (if p = y then 0 else d p) = ∑ p ∈ E.erase e, d p :=
      Finset.sum_congr rfl fun p hp => ite_eq_right fun h2 : p = y => hyE' (h2 ▸ hp)
    have h2 := Finset.add_sum_erase E d he
    rw [h1]
    omega

/-- The whole square of a neighbour `s` of the head is filled. -/
theorem fill_all {c : ℕ} (hP : PushAt c) {R : Set Cell} {h : Cell → ℕ} {r s : Cell} (hrs : grid.Adj r s) :
    ∀ (n : ℕ) (E : Finset Cell) (K : Set Cell) (d : Cell → ℕ), 30 ≤ E.card → Wk R E K h d r →
      Contact R (R ∪ (E : Set Cell)) r → (nb s \ (R ∪ (E : Set Cell))).ncard ≤ n →
      ∃ (T : ℕ) (E' : Finset Cell) (K' : Set Cell) (d' : Cell → ℕ),
        ParRun T (R ∪ (E : Set Cell)) (R ∪ (E' : Set Cell)) ∧ Wk R E' K' h d' r ∧ E'.card = E.card ∧
        T + ∑ p ∈ E', d' p ≤ n * (2 * c) + ∑ p ∈ E, d p ∧ nb s ⊆ R ∪ (E' : Set Cell) ∧
        ∀ p ∈ R ∪ (E : Set Cell), p ∈ Cv r → p ∈ R ∪ (E' : Set Cell) := by
  intro n
  induction n with
  | zero =>
    intro E K d _ w _ hn
    have h1 := (Set.ncard_eq_zero ((nb_card s).1.subset Set.sdiff_subset)).1 (Nat.le_zero.1 hn)
    exact ⟨0, E, K, d, ParRun.nil _, w, rfl, by omega, Set.sdiff_eq_empty.1 h1, fun p hp _ => hp⟩
  | succ n ih =>
    intro E K d hE w hc hn
    by_cases hs : nb s ⊆ R ∪ (E : Set Cell)
    · exact ⟨0, E, K, d, ParRun.nil _, w, rfl, by omega, hs, fun p hp _ => hp⟩
    obtain ⟨y, hy, hyS⟩ := Set.not_subset.1 hs
    obtain ⟨T₁, E₁, K₁, d₁, a1, w1, c1, t1, y1, k1⟩ := fill hP hE w hc hrs hy hyS
    have hc1 : Contact R (R ∪ (E₁ : Set Cell)) r := by
      obtain ⟨q, hq, e, he, h1, h2⟩ := hc
      exact ⟨q, hq, e, k1 e he h1, h1, h2⟩
    have hlt : (nb s \ (R ∪ (E₁ : Set Cell))).ncard < (nb s \ (R ∪ (E : Set Cell))).ncard := by
      refine Set.ncard_lt_ncard ⟨fun p hp => ⟨hp.1, fun h1 => hp.2 (k1 p h1 (nb_sub_cv_adj hrs hp.1))⟩,
        fun h1 => (h1 ⟨hy, hyS⟩).2 y1⟩ ((nb_card s).1.subset Set.sdiff_subset)
    obtain ⟨T₂, E₂, K₂, d₂, a2, w2, c2, t2, s2, k2⟩ := ih E₁ K₁ d₁ (by omega) w1 hc1 (by omega)
    refine ⟨T₁ + T₂, E₂, K₂, d₂, a1.append a2, w2, c2.trans c1, ?_, s2, fun p hp h1 =>
      k2 p (k1 p hp h1) h1⟩
    have : (n + 1) * (2 * c) = n * (2 * c) + 2 * c := by ring
    omega

/-- The worm with `M` extras `E` has its head at `r` and potential at most `Φ`. -/
def At (M : ℕ) (R : Set Cell) (E : Finset Cell) (r : Cell) (Φ : ℕ) : Prop :=
  E.card = M ∧ ∃ K h d, Wk R E K h d r ∧ ∑ p ∈ E, d p ≤ Φ

/-- **Advance**: the head goes to a neighbour `s`, or stays. -/
theorem advance {c M : ℕ} (hP : PushAt c) (hM : 30 ≤ M) {R : Set Cell} {E : Finset Cell} {r s : Cell} {Φ : ℕ}
    (ha : At M R E r Φ) (hc : Contact R (R ∪ (E : Set Cell)) r) (hrs : s = r ∨ grid.Adj r s) :
    ∃ (T : ℕ) (E' : Finset Cell) (Φ' : ℕ), ParRun T (R ∪ (E : Set Cell)) (R ∪ (E' : Set Cell)) ∧
      At M R E' s Φ' ∧ T + Φ' ≤ (18 * c + M) + Φ ∧
      ∀ p ∈ R ∪ (E : Set Cell), p ∈ Cv r → p ∈ R ∪ (E' : Set Cell) := by
  classical
  rcases hrs with rfl | hrs
  · exact ⟨0, E, Φ, ParRun.nil _, ha, by omega, fun p hp _ => hp⟩
  obtain ⟨hcard, K, h, d, w, hΦ⟩ := ha
  obtain ⟨T, E', K', d', a, w', hc', ht, hs, hk⟩ := fill_all hP hrs 9 E K d (by omega) w hc
    ((Set.ncard_le_ncard Set.sdiff_subset (nb_card s).1).trans (nb_card s).2)
  have hsum : ∑ p ∈ E', (d' p + 1) = ∑ p ∈ E', d' p + M := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hc', hcard]
  have hh : ∀ k, (if k = s then 0 else h k + 1) ≤ h k + 1 := by
    intro k
    split
    · exact Nat.zero_le _
    · exact le_rfl
  refine ⟨T, E', ∑ p ∈ E', d' p + M, a, ⟨hc'.trans hcard, insert s K',
    fun k => if k = s then 0 else h k + 1, fun p => d' p + 1, ⟨w'.conn, w'.fin, w'.rest, w'.dis,
      ⟨Or.inl rfl, ite_eq_left rfl, ?_⟩, ?_, ?_, ?_⟩, hsum.le⟩, by omega, hk⟩
  · intro k hk hks
    have hkK := hk.resolve_left hks
    rw [ite_eq_right hks]
    by_cases hkr : k = r
    · refine ⟨s, Or.inl rfl, hkr ▸ hrs.symm, ?_⟩
      rw [ite_eq_left rfl]
      exact Nat.succ_pos _
    · obtain ⟨j, hj, h1, h2⟩ := w'.lab.par k hkK hkr
      exact ⟨j, Or.inr hj, h1, (hh j).trans_lt (by omega)⟩
  · rintro k (rfl | hk)
    · exact hs
    · exact w'.full k hk
  · refine ⟨r, Or.inr w'.lab.mem, hrs.symm, ?_⟩
    rw [ite_eq_right hrs.ne, w'.lab.zero]
  · intro p hp
    obtain ⟨k, hk, h1, h2⟩ := w'.cov p hp
    exact ⟨k, Or.inr hk, (hh k).trans (Nat.succ_le_succ h1), h2⟩

theorem contact_self {R S : Set Cell} (h : R ⊆ S) {r : Cell} (hr : r ∈ R) : Contact R S r :=
  ⟨r, hr, r, h hr, nb_sub_cv r (self_mem_nb r), Or.inl rfl⟩

/-- **The walk inside the rest**, along labels `g` of the rest with root `r'`. -/
theorem walk_rest {c M : ℕ} (hP : PushAt c) (hM : 30 ≤ M) {R : Set Cell} {g : Cell → ℕ} {r' : Cell}
    (hg : Lab R g r') : ∀ (n : ℕ) (E : Finset Cell) (r : Cell) (Φ : ℕ), r ∈ R → g r ≤ n → At M R E r Φ →
      ∃ (T : ℕ) (E' : Finset Cell) (Φ' : ℕ), ParRun T (R ∪ (E : Set Cell)) (R ∪ (E' : Set Cell)) ∧
        At M R E' r' Φ' ∧ T + Φ' ≤ n * (18 * c + M) + Φ := by
  intro n
  induction n with
  | zero =>
    intro E r Φ hr hn ha
    by_cases h1 : r = r'
    · subst h1
      exact ⟨0, E, Φ, ParRun.nil _, ha, by omega⟩
    · obtain ⟨j, -, -, h2⟩ := hg.par r hr h1
      omega
  | succ n ih =>
    intro E r Φ hr hn ha
    have hmul : (n + 1) * (18 * c + M) = n * (18 * c + M) + (18 * c + M) := by ring
    by_cases h1 : r = r'
    · subst h1
      exact ⟨0, E, Φ, ParRun.nil _, ha, by omega⟩
    · obtain ⟨j, hj, hjr, h2⟩ := hg.par r hr h1
      obtain ⟨T₁, E₁, Φ₁, a1, w1, t1, -⟩ := advance hP hM ha (contact_self Set.subset_union_left hr)
        (Or.inr hjr.symm)
      obtain ⟨T₂, E₂, Φ₂, a2, w2, t2⟩ := ih E₁ j Φ₁ hj (by omega) w1
      exact ⟨T₁ + T₂, E₂, Φ₂, a1.append a2, w2, by omega⟩

/-- **The worm enters the rest** in four advances. -/
theorem enter {c M : ℕ} (hP : PushAt c) (hM : 30 ≤ M) {R : Set Cell} {E : Finset Cell} {r : Cell} {Φ : ℕ}
    (ha : At M R E r Φ) (hc : Contact R (R ∪ (E : Set Cell)) r) :
    ∃ q ∈ R, ∃ (T : ℕ) (E' : Finset Cell) (Φ' : ℕ), ParRun T (R ∪ (E : Set Cell)) (R ∪ (E' : Set Cell)) ∧
      At M R E' q Φ' ∧ T + Φ' ≤ 4 * (18 * c + M) + Φ := by
  obtain ⟨q, hq, e, he, ⟨k, hk, hek⟩, heq⟩ := hc
  obtain ⟨m, hm1, hm2, -, hem⟩ := corner hek
  obtain ⟨T₁, E₁, Φ₁, a1, w1, t1, k1⟩ := advance hP hM ha ⟨q, hq, e, he, ⟨k, hk, hek⟩, heq⟩ hk
  have e1 := k1 e he ⟨k, hk, hek⟩
  have c1 : e ∈ Cv k := nb_sub_cv k hek
  obtain ⟨T₂, E₂, Φ₂, a2, w2, t2, k2⟩ := advance hP hM w1 ⟨q, hq, e, e1, c1, heq⟩ hm1
  have e2 := k2 e e1 c1
  have c2 : e ∈ Cv m := nb_sub_cv m hem
  obtain ⟨T₃, E₃, Φ₃, a3, w3, t3, k3⟩ := advance hP hM w2 ⟨q, hq, e, e2, c2, heq⟩ hm2
  have e3 := k3 e e2 c2
  obtain ⟨T₄, E₄, Φ₄, a4, w4, t4, -⟩ := advance hP hM w3
    ⟨q, hq, e, e3, nb_sub_cv e (self_mem_nb e), heq⟩ heq
  exact ⟨q, hq, T₁ + T₂ + T₃ + T₄, E₄, Φ₄, ((a1.append a2).append a3).append a4, w4, by omega⟩

/-- **The start**: some core of a worm is in contact with the rest, and the worm has its head there. -/
theorem start {M : ℕ} (hM : 30 ≤ M) {S R : Set Cell} {r : Cell} (hf : S.Finite) (hw : Worm M S R r) :
    ∃ (E : Finset Cell) (k : Cell), S = R ∪ (E : Set Cell) ∧ Contact R S k ∧ At M R E k (M * S.ncard) := by
  obtain ⟨K, hK, hrK, hfull, hcov⟩ := hw.cores
  have hKS : K ⊆ S := fun k hk => hfull k hk (self_mem_nb k)
  obtain ⟨k₀, hk₀, hc⟩ : ∃ k ∈ K, Contact R S k := by
    obtain ⟨⟨q, hq⟩⟩ := (show (inducedGrid R).Connected from hw.rest).nonempty
    by_contra hno
    push Not at hno
    have h1 : ∀ v, Rch S r v → v ∉ R := by
      intro v hv
      induction hv with
      | refl => exact fun h2 => hno r hrK (contact_self hw.sub h2)
      | @tail v v' _ hl ih =>
        intro h2
        obtain ⟨k, hk, h3⟩ := hcov v ⟨hl.2.1, ih⟩
        exact hno k hk ⟨v', h2, v, hl.2.1, h3, Or.inr hl.1⟩
    exact h1 q (rch_of_conn hw.conn (hKS hrK) (hw.sub hq)) hq
  have hEf : (S \ R).Finite := hf.subset Set.sdiff_subset
  have hS : S = R ∪ (hEf.toFinset : Set Cell) := by
    rw [hEf.coe_toFinset, Set.union_sdiff_cancel hw.sub]
  have hcard : hEf.toFinset.card = M := by
    rw [← Set.ncard_eq_toFinset_card _ hEf, hw.card]
  have hcov' : ∀ p ∈ hEf.toFinset, ∃ k ∈ K, p ∈ Cv k := fun p hp => hcov p (hEf.mem_toFinset.1 hp)
  obtain ⟨h, hL, hle, hone⟩ := exists_lab hK (hf.subset hKS) hk₀
  refine ⟨hEf.toFinset, k₀, hS, hc, hcard, K, h, fun _ => K.ncard, ⟨hS ▸ hw.conn, hf.subset hw.sub,
    hw.rest, fun p hp => (hEf.mem_toFinset.1 hp).2, hL, fun k hk => hS ▸ hfull k hk, ?_, ?_⟩, ?_⟩
  · -- one core covers fewer than 30 cells, so there is a second one
    obtain ⟨p, hp, hp1, -⟩ := exists_far (E := hEf.toFinset) (by omega)
      (adj_iff.2 (Or.inl ⟨rfl, rfl⟩) : grid.Adj k₀ (k₀.1 + 1, k₀.2))
    obtain ⟨k, hk, hkp⟩ := hcov' p hp
    rcases Relation.ReflTransGen.cases_head (rch_of_conn hK hk₀ hk) with h1 | ⟨j, h1, -⟩
    · exact absurd (h1 ▸ hkp) hp1
    · exact ⟨j, h1.2.2, h1.1, hone j h1.2.2 h1.1⟩
  · intro p hp
    obtain ⟨k, hk, hkp⟩ := hcov' p hp
    exact ⟨k, hk, hle k hk, hkp⟩
  · rw [Finset.sum_const, smul_eq_mul, hcard]
    exact Nat.mul_le_mul_left _ (Set.ncard_le_ncard hKS hf)

theorem At.worm {M : ℕ} {R : Set Cell} {E : Finset Cell} {r : Cell} {Φ : ℕ} (ha : At M R E r Φ) :
    Worm M (R ∪ (E : Set Cell)) R r := by
  obtain ⟨hcard, K, h, d, w, -⟩ := ha
  have hE : (R ∪ (E : Set Cell)) \ R = (E : Set Cell) := by
    ext p
    exact ⟨fun h1 => h1.1.resolve_left h1.2, fun h1 => ⟨Or.inr h1, w.dis p h1⟩⟩
  refine ⟨w.conn, w.rest, Set.subset_union_left, ?_, K, w.lab.conn, w.lab.mem, w.full, fun p hp => ?_⟩
  · rw [hE, Set.ncard_coe_finset, hcard]
  · rw [hE] at hp
    obtain ⟨k, hk, -, h1⟩ := w.cov p hp
    exact ⟨k, hk, h1⟩

end WalkPot

open WalkPot in
/-- **Walk**, the obligation of TwoBirth.lean as named there: a worm with `M ≥ 30` extras reaches every module
of the rest in `O(n)` steps, and the rest is the same afterwards. -/
theorem walkStmt : WalkStmt := by
  rintro ⟨c, hP⟩ M hM
  refine ⟨4 * (18 * c + M) + (18 * c + M) + M, fun S R r r' hf hw hr' => ?_⟩
  obtain ⟨E, k, hS, hc, ha⟩ := WalkPot.start hM hf hw
  have hRf : R.Finite := hf.subset hw.sub
  obtain ⟨g, hg, hgle, -⟩ := exists_lab hw.rest hRf hr'
  have hn : R.ncard ≤ S.ncard := Set.ncard_le_ncard hw.sub hf
  generalize S.ncard = n at ha hn ⊢
  subst hS
  obtain ⟨q, hq, T₁, E₁, Φ₁, a1, w1, t1⟩ := enter hP hM ha hc
  obtain ⟨T₂, E₂, Φ₂, a2, w2, t2⟩ := walk_rest hP hM hg n E₁ q Φ₁ hq ((hgle q hq).trans hn) w1
  refine ⟨T₁ + T₂, _, a1.append a2, w2.worm, ?_⟩
  generalize 18 * c + M = A at t1 t2 ⊢
  have h1 : (4 * A + A + M) * n + (4 * A + A + M) = 4 * (A * n) + n * A + M * n + 4 * A + A + M := by ring
  omega

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Birth
