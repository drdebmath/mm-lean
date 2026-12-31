module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoBirth
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoHop

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, second design: one push in at most 10 moves

Hub task #7117, obligation **Push** of the birth of the thick blocks (TwoBirth.lean, #7109). **Our own
schedule, not the printed one** of [Michail2019Transformation] Theorem 19 (p. 32). The idea of moving
modules as holes inside a thick body is that of Akitaya, Fekete, Kramer, Molaei, Rieck, Stock, Wallner,
*Sliding Squares in Parallel*, arXiv 2412.05523v2.

| source | Lean name | status |
|---|---|---|
| Push of our second design (own), with 10 moves | `pushAt` | PROVED (no hypothesis) |
| Push as named in TwoBirth.lean (own) | `pushStmt` | PROVED (no hypothesis) |

No row of the survey is booked. The other obligations (`SoakStmt`, `SeedStmt`, `WalkStmt`, `DockStmt`) are
not touched.

**Proof.** Take coordinates with `k = (0, 0)` and `k' = (1, 0)`. Up to a reflection `k₂` is `(-1, 0)` (straight)
or `(0, 1)` (turn), and the missing cell `y` is `(2, 0)`, `(2, 1)` or, for a turn, `(2, -1)`: five cases. In
each case a small tree (`Tree`) asks whether certain cells near `k'` are full, at most four on each branch;
the five trees have 21 leaves in total. A leaf gives moves from `S` and moves from the final shape `G`, at
most 10 together, that end in the same shape. The moves from `G` are then run backwards (`ParRun.symm`;
`G` is connected, `filled_conn`). `Ok` tests one move from the known cells only: support full, swept cells
empty, and all neighbours of the moving module that may be full are linked without it by known full cells.
So a move is legal whatever the unknown cells are (`Ok.locMv`). The trees were found by a search program;
Lean checks every move of every leaf (`Tree.check`), and the program is not part of the proof.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Birth

open MobilityMatters.Assemble.Matter.Centralised.Parallel
open MobilityMatters.Problems (unit4 rot90)

namespace PushTree

/-! ## Coordinates -/

/-- The vector with coordinates `c` in the axes `u`, `v`. -/
def lin (u v c : Cell) : Cell := (c.1 * u.1 + c.2 * v.1, c.1 * u.2 + c.2 * v.2)

/-- The cell with coordinates `c` in the axes `u`, `v` with origin `k`. -/
def chart (k u v c : Cell) : Cell := k + lin u v c

/-- `u` and `v` are perpendicular unit vectors. -/
def Axes (u v : Cell) : Prop := u ∈ unit4 ∧ (v = rot90 u ∨ v = -rot90 u)

theorem Axes.cases {u v : Cell} (h : Axes u v) :
    (u = (1, 0) ∨ u = (-1, 0)) ∧ (v = (0, 1) ∨ v = (0, -1)) ∨
      (u = (0, 1) ∨ u = (0, -1)) ∧ (v = (1, 0) ∨ v = (-1, 0)) := by
  obtain ⟨hu, hv⟩ := h
  simp only [unit4, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl <;> simp [rot90]

theorem Axes.neg {u v : Cell} (h : Axes u v) : Axes u (-v) := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with h | h
  · exact Or.inr (by rw [h])
  · exact Or.inl (by rw [h, neg_neg])

theorem chart_add (k u v a e : Cell) : chart k u v (a + e) = chart k u v a + lin u v e := by
  refine Prod.ext ?_ ?_ <;> simp only [chart, lin, Prod.fst_add, Prod.snd_add] <;> ring

theorem chart_zero (k u v : Cell) : chart k u v (0, 0) = k := by simp [chart, lin]

theorem chart_neg (k u v : Cell) : chart k u v (2, -1) = chart k u (-v) (2, 1) := by
  simp [chart, lin]

theorem chart_inj {k u v : Cell} (h : Axes u v) {c c' : Cell}
    (he : chart k u v c = chart k u v c') : c = c' := by
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  rcases h.cases with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
    simp only [chart, lin, Prod.fst_add, Prod.snd_add] at h1 h2 <;>
    exact Prod.ext (by omega) (by omega)

/-- Every cell has coordinates. -/
theorem chart_surj {k u v : Cell} (h : Axes u v) (p : Cell) : ∃ c, p = chart k u v c := by
  refine ⟨((p.1 - k.1) * u.1 + (p.2 - k.2) * u.2, (p.1 - k.1) * v.1 + (p.2 - k.2) * v.2), ?_⟩
  rcases h.cases with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
    refine Prod.ext ?_ ?_ <;> simp only [chart, lin, Prod.fst_add, Prod.snd_add] <;> omega

/-- The square of a cell in coordinates. -/
theorem mem_nb_chart {k u v : Cell} (h : Axes u v) (c p : Cell) :
    chart k u v c ∈ nb (chart k u v p) ↔
      (p.1 - 1 ≤ c.1 ∧ c.1 ≤ p.1 + 1) ∧ p.2 - 1 ≤ c.2 ∧ c.2 ≤ p.2 + 1 := by
  rcases h.cases with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
    simp only [nb, chart, lin, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, abs_le] <;> omega

/-- The four unit vectors as a list. -/
def units : List Cell := [(1, 0), (0, 1), (-1, 0), (0, -1)]

theorem mem_units {e : Cell} : e ∈ units ↔ e ∈ unit4 := by
  simp [units, unit4]

theorem lin_unit {u v e : Cell} (h : Axes u v) (he : e ∈ unit4) : lin u v e ∈ unit4 := by
  simp only [unit4, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases h.cases with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
    rcases he with rfl | rfl | rfl | rfl <;> simp [lin, unit4]

theorem lin_surj {u v e : Cell} (h : Axes u v) (he : e ∈ unit4) : ∃ e' ∈ unit4, lin u v e' = e := by
  obtain ⟨c, hc⟩ := chart_surj (k := 0) h e
  have hc' : lin u v c = e := by rw [hc, chart, zero_add]
  refine ⟨c, ?_, hc'⟩
  have cw := mem_unit4_iff.1 he
  rw [mem_unit4_iff]
  have h1 := congrArg Prod.fst hc'
  have h2 := congrArg Prod.snd hc'
  rcases h.cases with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
    simp only [lin] at h1 h2 <;> omega

/-- Perpendicular unit vectors stay perpendicular, and their sum is not a unit vector. -/
theorem lin_perp {u v d w : Cell} (h : Axes u v) (hd : d ∈ unit4) (hw : w ∈ unit4)
    (hp : d.1 * w.1 + d.2 * w.2 = 0) :
    lin u v w ∈ ({rot90 (lin u v d), -rot90 (lin u v d)} : Set Cell) ∧
      lin u v d + lin u v w ∉ unit4 := by
  simp only [unit4, Set.mem_insert_iff, Set.mem_singleton_iff] at hd hw
  rcases h.cases with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
    rcases hd with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
    first
      | exact absurd hp (by decide)
      | simp [lin, unit4, rot90]

/-! ## Moves over partly known surroundings -/

/-- A move in coordinates: the module at `a` with support direction `d` goes in direction `w`, by a rotation
(`rot`) or a sliding. `path` lists known full cells, each next to an earlier one, that link all neighbours
of `a`. -/
structure Mv where
  /-- the start -/
  a : Cell
  /-- the support direction -/
  d : Cell
  /-- the direction of the move -/
  w : Cell
  /-- rotation or sliding -/
  rot : Bool
  /-- the cells that link the neighbours of `a` -/
  path : List Cell

/-- The end of a move. -/
def Mv.tgt (m : Mv) : Cell := if m.rot then m.a + m.d + m.w else m.a + m.w

/-- Each cell of the list is in `F`, not `a`, and next to an earlier cell (or to a cell of `acc`). -/
def Grows (F : List Cell) (a : Cell) : List Cell → List Cell → Bool
  | _, [] => true
  | acc, c :: l => decide (c ∈ F ∧ c ≠ a ∧ ∃ x ∈ acc, c - x ∈ units) && Grows F a (c :: acc) l

/-- The cells of the list are linked by known full cells other than `a`. -/
def Linked (F : List Cell) (a : Cell) : List Cell → Bool
  | [] => false
  | c :: l => decide (c ∈ F ∧ c ≠ a) && Grows F a [c] l

/-- The move is legal and keeps the shape connected if the cells `F` are full and the cells `E` empty. -/
def Ok (F E : List Cell) (m : Mv) : Prop :=
  (m.a ∈ F ∧ m.d ∈ units ∧ m.w ∈ units ∧ m.d.1 * m.w.1 + m.d.2 * m.w.2 = 0) ∧
  (m.tgt ∈ E ∧ m.a + m.d ∈ F) ∧
  ((m.rot = true → m.a + m.w ∈ E) ∧ (¬ m.rot = true → m.a + m.w + m.d ∈ F)) ∧
  Linked F m.a m.path = true ∧
  ∀ e ∈ units, m.a + e ∈ E ∨ m.a + e ∈ m.path ∨ ∃ x ∈ m.path, m.a + e - x ∈ units

instance (F E : List Cell) (m : Mv) : Decidable (Ok F E m) := by
  unfold Ok
  exact @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
    (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance inferInstance)))

section Sound

variable {k u v : Cell}

theorem grows_rch (hA : Axes u v) {F : List Cell} {a H : Cell} {R : Set Cell}
    (hR : ∀ c ∈ F, c ≠ a → chart k u v c ∈ R) : ∀ (l acc : List Cell),
    (∀ x ∈ acc, chart k u v x ∈ R ∧ Rch R H (chart k u v x)) → Grows F a acc l = true →
    ∀ x ∈ l, chart k u v x ∈ R ∧ Rch R H (chart k u v x) := by
  intro l
  induction l with
  | nil => intro _ _ _ x hx; exact absurd hx List.not_mem_nil
  | cons c l ih =>
    intro acc hacc hg
    simp only [Grows, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨h1, h2, x, hx, h3⟩, h4⟩ := hg
    have hc : chart k u v c ∈ R := hR c h1 h2
    have hadj : grid.Adj (chart k u v x) (chart k u v c) := by
      refine ⟨lin u v (c - x), lin_unit hA (mem_units.1 h3), ?_⟩
      rw [← chart_add, add_sub_cancel]
    have hc' : chart k u v c ∈ R ∧ Rch R H (chart k u v c) :=
      ⟨hc, (hacc x hx).2.tail ⟨hadj, (hacc x hx).1, hc⟩⟩
    have hacc' : ∀ y ∈ c :: acc, chart k u v y ∈ R ∧ Rch R H (chart k u v y) := by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hc'
      · exact hacc y hy
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hc'
    · exact ih _ hacc' h4 y hy

theorem linked_rch (hA : Axes u v) {F : List Cell} {a : Cell} {R : Set Cell}
    (hR : ∀ c ∈ F, c ≠ a → chart k u v c ∈ R) {l : List Cell} (h : Linked F a l = true) :
    ∃ H ∈ R, ∀ x ∈ l, chart k u v x ∈ R ∧ Rch R H (chart k u v x) := by
  cases l with
  | nil => exact absurd h (by simp [Linked])
  | cons c l =>
    simp only [Linked, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hc := hR c h1 h2
    refine ⟨chart k u v c, hc, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hc, Relation.ReflTransGen.refl⟩
    · refine grows_rch hA hR l [c] (fun y hy => ?_) h3 x hx
      rw [List.mem_singleton.1 hy]
      exact ⟨hc, Relation.ReflTransGen.refl⟩

/-- **A tested move is a legal local move**, whatever the unknown cells are. -/
theorem Ok.locMv (hA : Axes u v) {F E : List Cell} {m : Mv} (h : Ok F E m) {X : Set Cell}
    (hF : ∀ c ∈ F, chart k u v c ∈ X) (hE : ∀ c ∈ E, chart k u v c ∉ X) :
    LocMv X Set.univ (chart k u v m.a) (chart k u v m.tgt) (lin u v m.d) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h7'⟩, h8, h9⟩ := h
  rw [mem_units] at h2 h3
  obtain ⟨p1, p2⟩ := lin_perp hA h2 h3 h4
  have hR : ∀ c ∈ F, c ≠ m.a → chart k u v c ∈ (X ∩ Set.univ) \ {chart k u v m.a} :=
    fun c hc hne => ⟨⟨hF c hc, trivial⟩, fun e => hne (chart_inj hA e)⟩
  have hself : ∀ {e : Cell}, e ∈ unit4 → chart k u v m.a + e ≠ chart k u v m.a := by
    intro e he
    exact (show grid.Adj (chart k u v m.a) (chart k u v m.a + e) from ⟨e, he, rfl⟩).ne'
  have hsup : chart k u v m.a + lin u v m.d ∈ X \ {chart k u v m.a} :=
    ⟨by rw [← chart_add]; exact hF _ h6, hself (lin_unit hA h2)⟩
  refine ⟨hF _ h1, ⟨lin_unit hA h2, ⟨lin u v m.w, p1, ?_⟩, ?_, ?_⟩, Set.subset_univ _,
    Set.subset_univ _, fun _ _ => trivial, ?_⟩
  · unfold Mv.tgt
    split_ifs
    · exact Or.inr (by rw [chart_add, chart_add])
    · exact Or.inl (chart_add _ _ _ _ _)
  · rintro c (rfl | ⟨hadj, rfl⟩)
    · exact hsup
    · by_cases hr : m.rot = true
      · exfalso
        obtain ⟨e, he, h10⟩ := hadj
        rw [Mv.tgt, ite_eq_left hr, chart_add, chart_add, add_assoc] at h10
        exact p2 (add_left_cancel h10 ▸ he)
      · replace h7 := h7' hr
        have h10 : chart k u v m.tgt + lin u v m.d = chart k u v (m.a + m.w + m.d) := by
          rw [Mv.tgt, ite_eq_right hr, chart_add _ _ _ (m.a + m.w)]
        rw [h10]
        refine ⟨hF _ h7, fun e => ?_⟩
        have h11 : m.a + m.w + m.d = m.a := chart_inj hA e
        have h12 := congrArg Prod.fst h11
        have h13 := congrArg Prod.snd h11
        simp only [Prod.fst_add, Prod.snd_add] at h12 h13
        have c2 := mem_unit4_iff.1 h2
        have h14 : m.w.1 = -m.d.1 := by omega
        have h15 : m.w.2 = -m.d.2 := by omega
        rw [h14, h15] at h4
        rcases c2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at h4 <;>
          exact absurd h4 (by decide)
  · refine Set.disjoint_left.2 ?_
    rintro c (rfl | rfl | ⟨hn, rfl⟩) hc
    · exact hc.2 rfl
    · exact hE _ h5 hc.1
    · by_cases hr : m.rot = true
      · replace h7 := h7 hr
        have h10 : chart k u v m.tgt - lin u v m.d = chart k u v (m.a + m.w) := by
          rw [Mv.tgt, ite_eq_left hr, chart_add, chart_add, chart_add]
          abel
        rw [h10] at hc
        exact hE _ h7 hc.1
      · refine hn ⟨lin u v m.w, lin_unit hA h3, ?_⟩
        rw [Mv.tgt, ite_eq_right hr, chart_add]
  · obtain ⟨H, hH, hl⟩ := linked_rch hA hR h8
    have key : ∀ p ∈ X, grid.Adj p (chart k u v m.a) →
        Rch ((X ∩ Set.univ) \ {chart k u v m.a}) H p := by
      intro p hp hpa
      obtain ⟨e', he', rfl⟩ := hpa.symm
      obtain ⟨e, he, rfl⟩ := lin_surj hA he'
      have hpR : chart k u v m.a + lin u v e ∈ (X ∩ Set.univ) \ {chart k u v m.a} :=
        ⟨⟨hp, trivial⟩, hself he'⟩
      rw [← chart_add] at hp hpR ⊢
      rcases h9 e (mem_units.2 he) with h10 | h10 | ⟨x, hx, h10⟩
      · exact absurd hp (hE _ h10)
      · exact (hl _ h10).2
      · refine (hl x hx).2.tail ⟨⟨lin u v (m.a + e - x), lin_unit hA (mem_units.1 h10), ?_⟩,
          (hl x hx).1, hpR⟩
        rw [← chart_add, add_sub_cancel]
    exact fun p q hp hq hpa hqa => (rch_symm (key p hp hpa)).trans (key q hq hqa)

/-- One local move is a parallel step. -/
theorem parStep_of_locMv {S W : Set Cell} {a b d : Cell} (h : LocMv S W a b d) :
    ParStep S (insert b (S \ {a})) := by
  refine Or.inl ⟨{0}, fun _ => a, fun _ => b, fun _ => d, fun _ => W, ⟨fun _ _ => h, ?_⟩, ?_⟩
  · intro i hi j hj hij
    exact absurd ((Finset.mem_singleton.1 hi).trans (Finset.mem_singleton.1 hj).symm) hij
  · ext p
    simp only [rest, pts, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union,
      Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, exists_eq_left]
    exact or_comm

/-! ## Runs over partly known surroundings -/

/-- The known cells after a move. -/
def after (F E : List Cell) (a b : Cell) : List Cell × List Cell :=
  (b :: F.filter (· ≠ a), a :: E.filter (· ≠ b))

/-- Run a list of moves, testing each one. -/
def run : List Mv → List Cell × List Cell → Option (List Cell × List Cell)
  | [], s => some s
  | m :: l, s => if Ok s.1 s.2 m then run l (after s.1 s.2 m.a m.tgt) else none

/-- `X` has the full cells `F` and the empty cells `E` and agrees with `S` elsewhere. -/
structure Knows (k u v : Cell) (S : Set Cell) (s : List Cell × List Cell) (X : Set Cell) : Prop where
  full : ∀ c ∈ s.1, chart k u v c ∈ X
  empty : ∀ c ∈ s.2, chart k u v c ∉ X
  other : ∀ p, (∀ c, c ∈ s.1 ∨ c ∈ s.2 → p ≠ chart k u v c) → (p ∈ X ↔ p ∈ S)

theorem Knows.after (hA : Axes u v) {S X : Set Cell} {s : List Cell × List Cell} {a b : Cell}
    (h : Knows k u v S s X) (ha : a ∈ s.1) (hb : b ∈ s.2) :
    Knows k u v S (after s.1 s.2 a b) (insert (chart k u v b) (X \ {chart k u v a})) := by
  have hab : chart k u v a ≠ chart k u v b := fun e => h.empty b hb (e ▸ h.full a ha)
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun p hp => ?_⟩
  · simp only [PushTree.after, List.mem_cons, List.mem_filter, decide_eq_true_eq] at hc
    rcases hc with rfl | ⟨h1, h2⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h.full c h1, fun e => h2 (chart_inj hA e)⟩
  · simp only [PushTree.after, List.mem_cons, List.mem_filter, decide_eq_true_eq] at hc
    rcases hc with rfl | ⟨h1, h2⟩
    · rintro (e | e)
      · exact hab e
      · exact e.2 rfl
    · rintro (e | e)
      · exact h2 (chart_inj hA e)
      · exact h.empty c h1 e.1
  · simp only [PushTree.after, List.mem_cons, List.mem_filter, decide_eq_true_eq] at hp
    have pa : p ≠ chart k u v a := hp a (Or.inr (Or.inl rfl))
    have pb : p ≠ chart k u v b := hp b (Or.inl (Or.inl rfl))
    have h1 := h.other p fun c hc => by
      by_cases e1 : c = a
      · rw [e1]; exact pa
      by_cases e2 : c = b
      · rw [e2]; exact pb
      rcases hc with hc | hc
      · exact hp c (Or.inl (Or.inr ⟨hc, e1⟩))
      · exact hp c (Or.inr (Or.inr ⟨hc, e2⟩))
    rw [← h1]
    constructor
    · rintro (e | e)
      · exact absurd e pb
      · exact e.1
    · exact fun e => Or.inr ⟨e, pa⟩

theorem run_sound (hA : Axes u v) {S : Set Cell} : ∀ (l : List Mv) (s s' : List Cell × List Cell)
    (X : Set Cell), Knows k u v S s X → run l s = some s' →
    ∃ X', ParRun l.length X X' ∧ Knows k u v S s' X' := by
  intro l
  induction l with
  | nil =>
    intro s s' X hX h
    simp only [run, Option.some.injEq] at h
    exact ⟨X, ParRun.nil X, h ▸ hX⟩
  | cons m l ih =>
    intro s s' X hX h
    simp only [run] at h
    split_ifs at h with hm
    have h1 := parStep_of_locMv (hm.locMv hA hX.full hX.empty)
    obtain ⟨X', h2, h3⟩ := ih _ _ _ (hX.after hA hm.1.1 hm.2.1.1) h
    exact ⟨X', ParRun.cons h1 h2, h3⟩

theorem Knows.unique {S X X' : Set Cell} {s s' : List Cell × List Cell} (h : Knows k u v S s X)
    (h' : Knows k u v S s' X') (h1 : ∀ c ∈ s.1, c ∈ s'.1) (h2 : ∀ c ∈ s'.1, c ∈ s.1)
    (h3 : ∀ c ∈ s.2, c ∈ s'.2) (h4 : ∀ c ∈ s'.2, c ∈ s.2) : X = X' := by
  ext p
  by_cases hp : ∃ c, (c ∈ s.1 ∨ c ∈ s.2) ∧ p = chart k u v c
  · obtain ⟨c, hc | hc, rfl⟩ := hp
    · exact iff_of_true (h.full c hc) (h'.full c (h1 c hc))
    · exact iff_of_false (h.empty c hc) (h'.empty c (h3 c hc))
  · rw [h.other p fun c hc e => hp ⟨c, hc, e⟩,
      h'.other p fun c hc e => hp ⟨c, hc.imp (h2 c) (h4 c), e⟩]

/-! ## Case trees -/

/-- A tree of cases: a leaf has moves from the start and moves from the final shape; a branch asks whether a
cell is full (first subtree) or empty (second subtree). -/
inductive Tree where
  | leaf : List Mv → List Mv → Tree
  | branch : Cell → Tree → Tree → Tree

/-- Both runs of a leaf are legal and end with the same known cells. -/
def meet : Option (List Cell × List Cell) → Option (List Cell × List Cell) → Bool
  | some s, some s' => decide (((∀ c ∈ s.1, c ∈ s'.1) ∧ ∀ c ∈ s'.1, c ∈ s.1) ∧
      (∀ c ∈ s.2, c ∈ s'.2) ∧ ∀ c ∈ s'.2, c ∈ s.2)
  | _, _ => false

/-- The test of a tree: full cells `F`, empty cells `E`, the cell `y` is to be filled from `(0, 0)`. -/
def Tree.check (y : Cell) : Tree → List Cell → List Cell → Bool
  | .leaf l l', F, E => decide (l.length + l'.length ≤ 10) &&
      meet (run l (F, E)) (run l' (after F E (0, 0) y))
  | .branch c t t', F, E => t.check y (c :: F) E && t'.check y F (c :: E)

/-- **A tested tree gives a push.** -/
theorem Tree.push (hA : Axes u v) {S : Set Cell} {y : Cell}
    (hG : ConnectedShape (insert (chart k u v y) (S \ {k}))) : ∀ (t : Tree) (F E : List Cell),
    t.check y F E = true → (0, 0) ∈ F → y ∈ E → (∀ c ∈ F, chart k u v c ∈ S) →
    (∀ c ∈ E, chart k u v c ∉ S) → ∃ T ≤ 10, ParRun T S (insert (chart k u v y) (S \ {k})) := by
  intro t
  induction t with
  | leaf l l' =>
    intro F E h h0 hy hF hE
    simp only [Tree.check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlen, h⟩ := h
    have hK : Knows k u v S (F, E) S := ⟨hF, hE, fun _ _ => Iff.rfl⟩
    have hK' := hK.after hA h0 hy
    rw [chart_zero] at hK'
    rcases h1 : run l (F, E) with _ | s
    · rw [h1] at h; exact absurd h (by simp [meet])
    rcases h2 : run l' (PushTree.after F E (0, 0) y) with _ | s'
    · rw [h1, h2] at h; exact absurd h (by simp [meet])
    rw [h1, h2] at h
    simp only [meet, decide_eq_true_eq] at h
    obtain ⟨X, r1, k1⟩ := run_sound hA l _ _ _ hK h1
    obtain ⟨X', r2, k2⟩ := run_sound hA l' _ _ _ hK' h2
    obtain rfl := k1.unique k2 h.1.1 h.1.2 h.2.1 h.2.2
    exact ⟨_, hlen, r1.append (ParRun.symm r2 hG)⟩
  | branch c t t' ih ih' =>
    intro F E h h0 hy hF hE
    simp only [Tree.check, Bool.and_eq_true] at h
    by_cases hc : chart k u v c ∈ S
    · refine ih _ _ h.1 (List.mem_cons_of_mem _ h0) hy (fun x hx => ?_) hE
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hc
      · exact hF x hx
    · refine ih' _ _ h.2 h0 (List.mem_cons_of_mem _ hy) hF fun x hx => ?_
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hc
      · exact hE x hx

/-- The eight cells around `(0, 0)`, each next to an earlier one. -/
def ring : List Cell := [(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (1, -1), (0, -1), (-1, -1)]

/-- The shape at the end of a push is connected. -/
theorem filled_conn (hA : Axes u v) {S : Set Cell} (hS : ConnectedShape S) {y : Cell}
    (hr : ∀ c ∈ ring, chart k u v c ∈ S) (hk : k ∈ S) (hy : ∃ x ∈ ring, y - x ∈ units) :
    ConnectedShape (insert (chart k u v y) (S \ {k})) := by
  have hR : ∀ c ∈ ring, c ≠ (0, 0) → chart k u v c ∈ S \ {k} := fun c hc hne =>
    ⟨hr c hc, fun e => hne (chart_inj (k := k) hA (by rw [chart_zero]; exact e))⟩
  obtain ⟨H, hH, hl⟩ := linked_rch hA hR (l := ring) (by decide)
  have hsub : S \ {k} ⊆ insert (chart k u v y) (S \ {k}) := Set.subset_insert _ _
  refine conn_of_rch (hsub hH) ?_
  rintro p (rfl | hp)
  · obtain ⟨x, hx, h1⟩ := hy
    refine (rch_mono hsub (hl x hx).2).tail ⟨⟨lin u v (y - x), lin_unit hA (mem_units.1 h1), ?_⟩,
      hsub (hl x hx).1, Set.mem_insert _ _⟩
    rw [← chart_add, add_sub_cancel]
  · rcases rch_or (rch_of_conn hS hk hp.1) with h | ⟨b, -, ⟨e', he', rfl⟩, h1⟩
    · exact absurd h hp.2
    · obtain ⟨e, he, rfl⟩ := lin_surj hA he'
      have h2 : e ∈ ring := by
        simp only [unit4, Set.mem_insert_iff, Set.mem_singleton_iff] at he
        rcases he with rfl | rfl | rfl | rfl <;> decide
      exact rch_mono hsub ((hl e h2).2.trans h1)

end Sound

/-! ## The five trees -/

/-- The nine cells around `(0, 0)` and the three further cells of the square of `(-1, 0)`. -/
def fullA : List Cell := [(0, 0), (1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (1, -1), (0, -1), (-1, -1),
  (-2, -1), (-2, 0), (-2, 1)]

/-- The nine cells around `(0, 0)` and the three further cells of the square of `(0, 1)`. -/
def fullB : List Cell := [(0, 0), (1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (1, -1), (0, -1), (-1, -1),
  (-1, 2), (0, 2), (1, 2)]

/-- The case tree of the straight case for the missing cell `(2, 0)`. -/
def treeA : Tree :=
  (.branch (2, 1)
   (.leaf [⟨(1, 0), (0, 1), (1, 0), false, [(1, 1), (0, 1), (0, 0), (0, -1), (1, -1)]⟩,
       ⟨(0, 0), (0, 1), (1, 0), false, [(0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1)]⟩]
     [])
   (.branch (1, 2)
    (.branch (0, 2)
     (.branch (2, 2)
      (.leaf [⟨(1, 0), (0, 1), (1, 0), true, [(1, 1), (0, 1), (0, 0), (0, -1), (1, -1)]⟩,
          ⟨(1, 1), (1, 0), (0, -1), true, [(2, 1), (2, 2), (1, 2), (0, 2), (0, 1)]⟩,
          ⟨(0, 0), (0, -1), (1, 0), false, [(0, -1), (-1, -1), (-1, 0), (-1, 1), (0, 1)]⟩]
        [⟨(1, 1), (0, 1), (1, 0), false, [(1, 2), (0, 2), (0, 1), (-1, 1), (-1, 0), (-1, -1),
            (0, -1), (1, -1), (1, 0)]⟩])
      (.leaf [⟨(1, 1), (0, 1), (1, 0), true, [(1, 2), (0, 2), (0, 1), (0, 0), (1, 0)]⟩,
          ⟨(1, 0), (-1, 0), (0, 1), false, [(0, 0), (0, -1), (1, -1)]⟩,
          ⟨(0, 0), (0, 1), (1, 0), false, [(0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1)]⟩,
          ⟨(1, 1), (0, -1), (1, 0), true, [(1, 0), (1, -1), (0, -1), (-1, -1), (-1, 0), (-1, 1),
          (0, 1), (0, 2), (1, 2)]⟩]
        [⟨(1, 1), (0, 1), (1, 0), true, [(1, 2), (0, 2), (0, 1), (-1, 1), (-1, 0), (-1, -1),
            (0, -1), (1, -1), (1, 0)]⟩]))
     (.branch (-1, 2)
      (.leaf [⟨(0, 1), (1, 0), (0, 1), false, [(1, 1), (1, 0), (0, 0), (-1, 0), (-1, 1)]⟩,
          ⟨(1, 1), (0, -1), (1, 0), true, [(1, 0), (0, 0), (-1, 0), (-1, 1), (-1, 2), (0, 2),
          (1, 2)]⟩]
        [⟨(0, 1), (1, 0), (0, 1), false, [(1, 1), (1, 0), (1, -1), (0, -1), (-1, -1), (-1, 0),
            (-1, 1)]⟩, ⟨(1, 1), (0, -1), (-1, 0), true, [(1, 0), (1, -1), (0, -1), (-1, -1),
            (-1, 0), (-1, 1), (-1, 2), (0, 2), (1, 2)]⟩])
      (.leaf [⟨(-1, 1), (1, 0), (0, 1), true, [(0, 1), (0, 0), (-1, 0), (-2, 0), (-2, 1)]⟩,
          ⟨(0, 1), (0, 1), (-1, 0), true, [(0, 2), (1, 2), (1, 1), (1, 0), (0, 0)]⟩,
          ⟨(-1, 0), (-1, 0), (0, 1), false, [(-2, 0), (-2, -1), (-1, -1), (0, -1), (0, 0)]⟩,
          ⟨(1, 1), (0, -1), (1, 0), true, [(1, 0), (0, 0), (0, -1), (-1, -1), (-2, -1), (-2, 0),
          (-2, 1), (-1, 1), (-1, 2), (0, 2), (1, 2)]⟩]
        [⟨(-1, 1), (1, 0), (0, 1), true, [(0, 1), (1, 1), (1, 0), (1, -1), (0, -1), (-1, -1),
            (-1, 0), (-2, 0), (-2, 1)]⟩,
            ⟨(0, 1), (0, 1), (-1, 0), true, [(0, 2), (1, 2), (1, 1)]⟩,
            ⟨(-1, 0), (-1, 0), (0, 1), false, [(-2, 0), (-2, -1), (-1, -1)]⟩,
            ⟨(1, 1), (0, -1), (-1, 0), true, [(1, 0), (1, -1), (0, -1), (-1, -1), (-2, -1),
            (-2, 0), (-2, 1), (-1, 1), (-1, 2), (0, 2), (1, 2)]⟩])))
    (.branch (0, 2)
     (.leaf [⟨(1, 1), (-1, 0), (0, 1), false, [(0, 1), (0, 0), (1, 0)]⟩,
         ⟨(1, 0), (-1, 0), (0, 1), false, [(0, 0), (0, -1), (1, -1)]⟩,
         ⟨(0, 0), (0, 1), (1, 0), false, [(0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1)]⟩,
         ⟨(1, 1), (0, -1), (1, 0), true, [(1, 0), (1, -1), (0, -1), (-1, -1), (-1, 0), (-1, 1),
         (0, 1), (0, 2), (1, 2)]⟩]
       [⟨(1, 1), (-1, 0), (0, 1), false, [(0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1),
           (1, 0)]⟩])
     (.leaf [⟨(1, 1), (0, -1), (1, 0), true, [(1, 0), (0, 0), (0, 1)]⟩,
         ⟨(0, 1), (0, -1), (1, 0), false, [(0, 0), (-1, 0), (-1, 1)]⟩]
       [⟨(0, 1), (1, 0), (0, -1), false, [(1, 1), (1, 0), (1, -1), (0, -1), (-1, -1), (-1, 0),
           (-1, 1)]⟩]))))

/-- The case tree of the straight case for the missing cell `(2, 1)`. -/
def treeB : Tree :=
  (.branch (2, 0)
   (.branch (0, 2)
    (.branch (-1, 2)
     (.leaf [⟨(1, 1), (0, -1), (1, 0), false, [(1, 0), (0, 0), (0, 1), (0, 2)]⟩,
         ⟨(0, 1), (0, -1), (1, 0), false, [(0, 0), (-1, 0), (-1, 1), (-1, 2), (0, 2)]⟩,
         ⟨(0, 0), (1, 0), (0, 1), false, [(1, 0), (1, -1), (0, -1), (-1, -1), (-1, 0)]⟩]
       [])
     (.leaf [⟨(-1, 1), (1, 0), (0, 1), false, [(0, 1), (0, 0), (-1, 0), (-2, 0), (-2, 1)]⟩,
         ⟨(-1, 0), (1, 0), (0, 1), false, [(0, 0), (0, -1), (-1, -1), (-2, -1), (-2, 0)]⟩,
         ⟨(1, 1), (0, -1), (1, 0), false, [(1, 0), (0, 0), (0, 1), (0, 2)]⟩,
         ⟨(0, 1), (0, -1), (1, 0), false, [(0, 0), (0, -1), (-1, -1), (-2, -1), (-2, 0), (-2, 1),
         (-1, 1), (-1, 2), (0, 2)]⟩, ⟨(0, 0), (1, 0), (0, 1), false, [(1, 0), (1, -1), (0, -1)]⟩]
       [⟨(-1, 1), (1, 0), (0, 1), false, [(0, 1), (1, 1), (1, 0), (1, -1), (0, -1), (-1, -1),
           (-1, 0), (-2, 0), (-2, 1)]⟩,
           ⟨(-1, 0), (-1, 0), (0, 1), false, [(-2, 0), (-2, -1), (-1, -1)]⟩]))
    (.branch (-1, 2)
     (.leaf [⟨(0, 1), (-1, 0), (0, 1), false, [(-1, 1), (-1, 0), (0, 0), (1, 0), (1, 1)]⟩,
         ⟨(1, 1), (0, -1), (1, 0), false, [(1, 0), (0, 0), (-1, 0), (-1, 1), (-1, 2), (0, 2)]⟩,
         ⟨(0, 0), (1, 0), (0, 1), true, [(1, 0), (1, -1), (0, -1), (-1, -1), (-1, 0)]⟩]
       [⟨(0, 1), (-1, 0), (0, 1), false, [(-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1), (1, 0),
           (1, 1)]⟩])
     (.leaf [⟨(0, 1), (-1, 0), (0, 1), true, [(-1, 1), (-1, 0), (0, 0), (1, 0), (1, 1)]⟩,
         ⟨(0, 0), (1, 0), (0, 1), false, [(1, 0), (1, -1), (0, -1), (-1, -1), (-1, 0)]⟩,
         ⟨(0, 1), (-1, 0), (0, 1), false, [(-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1), (1, 0),
         (1, 1)]⟩, ⟨(1, 1), (0, -1), (1, 0), false, [(1, 0), (1, -1), (0, -1), (-1, -1), (-1, 0),
         (-1, 1), (-1, 2), (0, 2)]⟩]
       [⟨(0, 1), (-1, 0), (0, 1), true, [(-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1), (1, 0),
           (1, 1)]⟩, ⟨(-1, 0), (0, 1), (1, 0), true, [(-1, 1), (-2, 1), (-2, 0), (-2, -1),
           (-1, -1)]⟩, ⟨(0, 1), (-1, 0), (0, 1), false, [(-1, 1), (-2, 1), (-2, 0), (-2, -1),
           (-1, -1), (0, -1), (1, -1), (1, 0), (1, 1)]⟩,
           ⟨(1, 1), (0, -1), (-1, 0), true, [(1, 0), (2, 0), (2, 1), (1, -1), (0, -1), (-1, -1),
           (-2, -1), (-2, 0), (-2, 1), (-1, 1), (-1, 2), (0, 2)]⟩,
           ⟨(0, 0), (0, -1), (-1, 0), false, [(0, -1), (1, -1), (1, 0)]⟩])))
   (.leaf [⟨(1, 0), (0, 1), (1, 0), true, [(1, 1), (0, 1), (0, 0), (0, -1), (1, -1)]⟩,
       ⟨(0, 0), (0, 1), (1, 0), false, [(0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1)]⟩]
     []))

/-- The case tree of the turn case for the missing cell `(2, 0)`. -/
def treeC : Tree :=
  (.branch (2, 1)
   (.leaf [⟨(1, 0), (0, 1), (1, 0), false, [(1, 1), (0, 1), (0, 0), (0, -1), (1, -1)]⟩,
       ⟨(0, 0), (0, 1), (1, 0), false, [(0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1)]⟩]
     [])
   (.leaf [⟨(1, 1), (0, -1), (1, 0), true, [(1, 0), (0, 0), (0, 1), (0, 2), (1, 2)]⟩,
       ⟨(0, 1), (0, 1), (1, 0), false, [(0, 2), (-1, 2), (-1, 1), (-1, 0), (0, 0)]⟩]
     [⟨(0, 1), (1, 0), (0, -1), false, [(1, 1), (1, 2), (0, 2), (-1, 2), (-1, 1)]⟩]))

/-- The case tree of the turn case for the missing cell `(2, 1)`. -/
def treeD : Tree :=
  (.branch (2, 0)
   (.leaf [⟨(1, 1), (0, -1), (1, 0), false, [(1, 0), (0, 0), (0, 1), (0, 2), (1, 2)]⟩,
       ⟨(0, 1), (0, 1), (1, 0), false, [(0, 2), (-1, 2), (-1, 1), (-1, 0), (0, 0)]⟩,
       ⟨(0, 0), (1, 0), (0, 1), false, [(1, 0), (1, -1), (0, -1), (-1, -1), (-1, 0)]⟩]
     [])
   (.leaf [⟨(1, 0), (0, 1), (1, 0), true, [(1, 1), (0, 1), (0, 0), (0, -1), (1, -1)]⟩]
     [⟨(1, 0), (0, 1), (-1, 0), false, [(1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1),
         (1, -1)]⟩]))

/-- The case tree of the turn case for the missing cell `(2, -1)`. -/
def treeE : Tree :=
  (.branch (2, 0)
   (.branch (0, -2)
    (.branch (2, 1)
     (.leaf [⟨(1, -1), (0, 1), (1, 0), false, [(1, 0), (0, 0), (0, -1), (0, -2)]⟩,
         ⟨(1, 0), (1, 0), (0, -1), false, [(2, 0), (2, 1), (1, 1), (0, 1), (0, 0)]⟩,
         ⟨(0, 0), (0, 1), (1, 0), false, [(0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1)]⟩]
       [])
     (.leaf [⟨(1, -1), (0, 1), (1, 0), false, [(1, 0), (0, 0), (0, -1), (0, -2)]⟩,
         ⟨(1, 1), (0, -1), (1, 0), false, [(1, 0), (0, 0), (0, 1), (0, 2), (1, 2)]⟩,
         ⟨(0, 1), (0, 1), (1, 0), false, [(0, 2), (-1, 2), (-1, 1), (-1, 0), (0, 0)]⟩,
         ⟨(1, 0), (1, 0), (0, -1), false, [(2, 0), (2, 1), (1, 1), (1, 2), (0, 2), (-1, 2),
         (-1, 1), (-1, 0), (0, 0)]⟩,
         ⟨(1, 1), (1, 0), (0, -1), false, [(2, 1), (2, 0), (2, -1), (1, -1), (0, -1), (0, 0),
         (-1, 0), (-1, 1), (-1, 2), (0, 2), (1, 2)]⟩]
       [⟨(0, 1), (1, 0), (0, -1), false, [(1, 1), (1, 2), (0, 2), (-1, 2), (-1, 1)]⟩,
           ⟨(1, 1), (0, -1), (1, 0), false, [(1, 0), (0, 0), (-1, 0), (-1, 1), (-1, 2), (0, 2),
           (1, 2)]⟩]))
    (.branch (-1, -2)
     (.leaf [⟨(0, -1), (-1, 0), (0, -1), false, [(-1, -1), (-1, 0), (0, 0), (1, 0), (1, -1)]⟩,
         ⟨(1, -1), (0, 1), (1, 0), false, [(1, 0), (0, 0), (-1, 0), (-1, -1), (-1, -2),
         (0, -2)]⟩, ⟨(0, 0), (1, 0), (0, -1), true, [(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0)]⟩]
       [⟨(0, -1), (-1, 0), (0, -1), false, [(-1, -1), (-1, 0), (-1, 1), (0, 1), (1, 1), (1, 0),
           (1, -1)]⟩])
     (.leaf [⟨(0, -1), (-1, 0), (0, -1), true, [(-1, -1), (-1, 0), (0, 0), (1, 0), (1, -1)]⟩,
         ⟨(0, 0), (1, 0), (0, -1), false, [(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0)]⟩,
         ⟨(0, -1), (-1, 0), (0, -1), false, [(-1, -1), (-1, 0), (-1, 1), (0, 1), (1, 1), (1, 0),
         (1, -1)]⟩, ⟨(0, 1), (1, 0), (0, -1), false, [(1, 1), (1, 2), (0, 2), (-1, 2), (-1, 1)]⟩,
         ⟨(1, -1), (0, 1), (1, 0), false, [(1, 0), (0, 0), (-1, 0), (-1, -1), (-1, -2),
         (0, -2)]⟩, ⟨(0, 0), (1, 0), (0, -1), true, [(1, 0), (1, 1), (1, 2), (0, 2), (-1, 2),
         (-1, 1), (-1, 0)]⟩]
       [⟨(0, -1), (-1, 0), (0, -1), true, [(-1, -1), (-1, 0), (-1, 1), (0, 1), (1, 1), (1, 0),
           (1, -1)]⟩, ⟨(0, 1), (1, 0), (0, -1), false, [(1, 1), (1, 2), (0, 2), (-1, 2),
           (-1, 1)]⟩, ⟨(0, 0), (1, 0), (0, -1), false, [(1, 0), (1, 1), (1, 2), (0, 2), (-1, 2),
           (-1, 1), (-1, 0)]⟩, ⟨(0, -1), (-1, 0), (0, -1), false, [(-1, -1), (-1, 0), (-1, 1),
           (-1, 2), (0, 2), (1, 2), (1, 1), (1, 0), (1, -1)]⟩])))
   (.leaf [⟨(1, 0), (0, -1), (1, 0), true, [(1, -1), (0, -1), (0, 0), (0, 1), (1, 1)]⟩,
       ⟨(0, 0), (0, 1), (1, 0), false, [(0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1)]⟩]
     []))

theorem treeA_check : treeA.check (2, 0) fullA [(2, 0)] = true := by decide +kernel

theorem treeB_check : treeB.check (2, 1) fullA [(2, 1)] = true := by decide +kernel

theorem treeC_check : treeC.check (2, 0) fullB [(2, 0)] = true := by decide +kernel

theorem treeD_check : treeD.check (2, 1) fullB [(2, 1)] = true := by decide +kernel

theorem treeE_check : treeE.check (2, -1) fullB [(2, -1)] = true := by decide +kernel

/-- A push in coordinates, from a tested tree. -/
theorem push_of_check {k u v : Cell} (hA : Axes u v) {S : Set Cell} (hS : ConnectedShape S)
    {F : List Cell} {y : Cell} {t : Tree} (ht : t.check y F [y] = true) (h0 : (0, 0) ∈ F)
    (hr : ∀ c ∈ ring, c ∈ F) (hy : ∃ x ∈ ring, y - x ∈ units) (hF : ∀ c ∈ F, chart k u v c ∈ S)
    (hyS : chart k u v y ∉ S) : ∃ T ≤ 10, ParRun T S (insert (chart k u v y) (S \ {k})) := by
  have hk : k ∈ S := by
    have := hF _ h0
    rwa [chart_zero] at this
  exact t.push hA (filled_conn hA hS (fun c hc => hF c (hr c hc)) hk hy) F [y] ht h0
    (List.mem_singleton.2 rfl) hF fun c hc => by rw [List.mem_singleton.1 hc]; exact hyS

/-- The missing cells of the square of `(1, 0)`. -/
theorem missing {k u v y : Cell} (hA : Axes u v) {S : Set Cell} (hk : nb k ⊆ S)
    (hy : y ∈ nb (chart k u v (1, 0))) (hyS : y ∉ S) :
    y = chart k u v (2, 0) ∨ y = chart k u v (2, 1) ∨ y = chart k u v (2, -1) := by
  obtain ⟨⟨c₁, c₂⟩, rfl⟩ := chart_surj (k := k) hA y
  have h1 := (mem_nb_chart hA _ _).1 hy
  have h2 : ¬ chart k u v (c₁, c₂) ∈ nb (chart k u v (0, 0)) := by
    rw [chart_zero]
    exact fun h => hyS (hk h)
  rw [mem_nb_chart hA] at h2
  simp only at h1 h2
  obtain rfl : c₁ = 2 := by omega
  have h3 : c₂ = 0 ∨ c₂ = 1 ∨ c₂ = -1 := by omega
  rcases h3 with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The known full cells: every cell of the list lies in one of two full squares. -/
theorem full_of {k u v p : Cell} (hA : Axes u v) {S : Set Cell} (hk : nb k ⊆ S)
    (hp : nb (chart k u v p) ⊆ S) {F : List Cell}
    (hF : ∀ c ∈ F, ((-1 ≤ c.1 ∧ c.1 ≤ 1) ∧ -1 ≤ c.2 ∧ c.2 ≤ 1) ∨
      ((p.1 - 1 ≤ c.1 ∧ c.1 ≤ p.1 + 1) ∧ p.2 - 1 ≤ c.2 ∧ c.2 ≤ p.2 + 1)) :
    ∀ c ∈ F, chart k u v c ∈ S := by
  intro c hc
  rcases hF c hc with h | h
  · refine hk ?_
    have h1 := (mem_nb_chart (k := k) hA c (0, 0)).2 (by simpa using h)
    rwa [chart_zero] at h1
  · exact hp ((mem_nb_chart hA c p).2 h)

end PushTree

open PushTree in
/-- **Push with 10 steps.** -/
theorem pushAt : PushAt 10 := by
  intro S k₂ k k' y hS _ h2 h1 hne hk₂ hk hy hyS
  obtain ⟨u, hu, rfl⟩ := h1
  obtain ⟨w, hw, rfl⟩ := h2.symm
  have e1 : ∀ v, k + u = chart k u v (1, 0) := fun v => by simp [chart, lin]
  have hcase : w = -u ∨ Axes u w := by
    have huw : w ≠ u := fun e => hne (by rw [e])
    simp only [Axes, unit4, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hw ⊢
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
      simp [rot90] at huw ⊢
  rcases hcase with rfl | hA
  · -- the straight case
    have e2 : ∀ v, k + -u = chart k u v (-1, 0) := fun v => by
      refine Prod.ext ?_ ?_ <;> simp [chart, lin]
    have hF : ∀ v, Axes u v → ∀ c ∈ fullA, chart k u v c ∈ S := fun v hA =>
      full_of hA hk (e2 v ▸ hk₂) (by decide)
    have hA : Axes u (rot90 u) := ⟨hu, Or.inl rfl⟩
    rw [e1 (rot90 u)] at hy
    rcases missing hA hk hy hyS with rfl | rfl | rfl
    · exact push_of_check hA hS treeA_check (by decide) (by decide) (by decide) (hF _ hA) hyS
    · exact push_of_check hA hS treeB_check (by decide) (by decide) (by decide) (hF _ hA) hyS
    · rw [chart_neg] at hyS ⊢
      exact push_of_check hA.neg hS treeB_check (by decide) (by decide) (by decide)
        (hF _ hA.neg) hyS
  · -- the turn
    have e2 : k + w = chart k u w (0, 1) := by simp [chart, lin]
    have hF : ∀ c ∈ fullB, chart k u w c ∈ S := full_of hA hk (e2 ▸ hk₂) (by decide)
    rw [e1 w] at hy
    rcases missing hA hk hy hyS with rfl | rfl | rfl
    · exact push_of_check hA hS treeC_check (by decide) (by decide) (by decide) hF hyS
    · exact push_of_check hA hS treeD_check (by decide) (by decide) (by decide) hF hyS
    · exact push_of_check hA hS treeE_check (by decide) (by decide) (by decide) hF hyS

/-- **The obligation Push** of the birth, exactly as named in TwoBirth.lean. -/
theorem pushStmt : PushStmt := ⟨10, pushAt⟩

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two.Birth
