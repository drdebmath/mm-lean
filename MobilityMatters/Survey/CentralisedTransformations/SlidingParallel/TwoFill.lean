module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoHop

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, second design: filling and emptying a block

Hub task #7105, obligation **F** of the second design for `compact_skyline` (CompactDesignTwo.lean,
#7018), in the stronger form asked for by the ruling on #7018. **Our own schedule, not the printed one**
of [Michail2019Transformation] Theorem 19 (p. 32). The idea of moving modules as holes inside a thick
body is that of Akitaya, Fekete, Kramer, Molaei, Rieck, Stock, Wallner, *Sliding Squares in Parallel*,
arXiv 2412.05523v2.

| source | Lean name | status |
|---|---|---|
| the next cell to fill depends on `A`, `B` and the content of `B` only (own) | `next_fill` | PROVED (no hypothesis) |
| a filling order fixed by `A`, `B` and the first content of `B` (own) | `fillOrdAt`, `fillOrdStmt` | PROVED (no hypothesis) |
| obligation F as named in CompactDesignTwo.lean (own) | `fillStmt` | PROVED (no hypothesis) |
| the emptying step, for the same order (own) | `IsOrder.empty` | PROVED (no hypothesis) |

No row of the survey is booked. `PlanStmt` and the other obligations of the design are not touched.

## The order

Coordinates `(s, t)` (`fr`): `s` is the distance from the side of `B` next to `A`, so `B` is
`0 ≤ s, t ≤ 39` and `A` lies at `s < 0`. Fill the first missing cell of this list:
1. for `k = 0, ..., 38`: the cells `(k, 2), ..., (k, 37)`, then `(k, 1)` and `(k, 38)`; but if `(k, 1)` is
   missing, `(k + 1, 2)` is there and `(k + 1, 3)` is not, first fill `(k + 1, 3)`, and the same mirrored;
2. `(39, 2), ..., (39, 37)`;
3. `(1, 0), ..., (38, 0)`, then `(39, 1)`, and the same mirrored.

**Why the first move is safe.** The module that enters the missing cell never has a neighbour that hangs on
it alone: in 1 and 2 it comes from the full column before, or from the same column with the diagonal cell
`(k + 1, 3)` full if `(k + 1, 2)` is there; in 3 it comes from the full inside of `B`, so it has no
neighbour outside `B`. The first move is a slide, or a rotation if both side neighbours of the missing cell
are empty. The hole that arises then walks through full cells to the second last column of `A`, from there
between the spots to `q`. Nothing is used about the cells outside the two blocks or about the corners of
`A`.

**Test before the proof** (evidence only; numbers in the notes of the task): blocks of side 6, 8, 12 and
40, with the surroundings and the holes at rest drawn anew at every step.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two

open MobilityMatters.Assemble.Matter.Centralised.Parallel
open MobilityMatters.Problems (unit4 rot90)

/-! ## Two kinds of local moves -/

/-- Three cells in a row, linked both ways. -/
theorem rch_link {R : Set Cell} {p m c : Cell} (h1 : grid.Adj p m) (h2 : grid.Adj c m) (hp : p ∈ R)
    (hm : m ∈ R) (hc : c ∈ R) : Rch R p c ∧ Rch R c p :=
  ⟨(Relation.ReflTransGen.single ⟨h1, hp, hm⟩).tail ⟨h2.symm, hm, hc⟩,
    (Relation.ReflTransGen.single ⟨h2, hc, hm⟩).tail ⟨h1.symm, hm, hp⟩⟩

theorem cell_ne {c c' : Cell} (h : c.1 ≠ c'.1 ∨ c.2 ≠ c'.2) : c ≠ c' := by
  rintro rfl
  simp at h

/-- The module at `h + w` slides into the empty cell `h` along the full line at the side `v`. A neighbour
on the other side is allowed if the cell behind it is full. -/
theorem slide_loc {S W : Set Cell} {h w v : Cell} (hw : w ∈ unit4) (hv : v = rot90 w ∨ v = -rot90 w)
    (hh : h ∉ S) (ha : h + w ∈ S) (h1 : h + w + v ∈ S) (h2 : h + v ∈ S) (h3 : h + w + w ∈ S)
    (h4 : h + w + w + v ∈ S) (h5 : h + w + -v ∈ S → h + w + w + -v ∈ S)
    (hW : ∀ c, Near (h + w) c → c ∈ W) : LocMv S W (h + w) h v := by
  have cw := mem_unit4_iff.1 hw
  have cv : (v.1 = -w.2 ∧ v.2 = w.1) ∨ (v.1 = w.2 ∧ v.2 = -w.1) := by
    rcases hv with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · right
      constructor <;> simp [rot90]
  have hvu : v ∈ unit4 := by rw [mem_unit4_iff]; omega
  have hvn : -v ∈ unit4 := by
    rw [mem_unit4_iff]; simp only [Prod.fst_neg, Prod.snd_neg]; omega
  have hadj : grid.Adj h (h + w) := ⟨w, hw, rfl⟩
  have hR : ∀ c ∈ S, Near (h + w) c → c ≠ h + w → c ∈ (S ∩ W) \ {h + w} :=
    fun c a b e => ⟨⟨a, hW c b⟩, e⟩
  refine ⟨ha, ⟨hvu, ⟨-w, ?_, Or.inl (by abel)⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · change -w = rot90 v ∨ -w = -rot90 v
    simp only [Prod.ext_iff, rot90, Prod.fst_neg, Prod.snd_neg]
    omega
  · rintro c (hc | ⟨-, hc⟩)
    · rw [hc]
      exact ⟨h1, cell_ne (by simp only [Prod.fst_add, Prod.snd_add]; omega)⟩
    · rw [hc]
      exact ⟨h2, cell_ne (by simp only [Prod.fst_add, Prod.snd_add]; omega)⟩
  · refine Set.disjoint_left.2 ?_
    rintro c (hc | hc | ⟨hn, -⟩) hc'
    · exact hc'.2 hc
    · rw [hc] at hc'; exact hh hc'.1
    · exact hn hadj.symm
  · rintro c (hc | hc | ⟨hn, -⟩)
    · rw [hc]; exact hW _ (by simp only [Near]; omega)
    · rw [hc]; exact hW _ (by simp only [Near, Prod.fst_add, Prod.snd_add]; omega)
    · exact absurd hadj.symm hn
  · rintro c (hc | ⟨-, hc⟩) <;> rw [hc] <;> refine hW _ ?_ <;>
      simp only [Near, Prod.fst_add, Prod.snd_add] <;> omega
  · intro q hq
    obtain ⟨u, hu, rfl⟩ := hq.symm
    have cu := mem_unit4_iff.1 hu
    refine hW _ ?_
    simp only [Near, Prod.fst_add, Prod.snd_add]; omega
  · have r0 : h + w + w ∈ (S ∩ W) \ {h + w} := by
      refine hR _ h3 ?_ (cell_ne ?_) <;> simp only [Near, Prod.fst_add, Prod.snd_add] <;> omega
    have key : ∀ p ∈ S, grid.Adj p (h + w) → Rch ((S ∩ W) \ {h + w}) p (h + w + w) ∧
        Rch ((S ∩ W) \ {h + w}) (h + w + w) p := by
      intro p hp hpa
      obtain ⟨u, hu, rfl⟩ := hpa.symm
      have cu := mem_unit4_iff.1 hu
      have hcas : u = w ∨ u = -w ∨ u = v ∨ u = -v := by
        simp only [Prod.ext_iff, Prod.fst_neg, Prod.snd_neg]; omega
      rcases hcas with he | he | he | he <;> rw [he] at hp ⊢
      · exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      · rw [add_neg_cancel_right] at hp
        exact absurd hp hh
      · refine rch_link (m := h + w + w + v) ⟨w, hw, by abel⟩ ⟨v, hvu, rfl⟩ (hR _ hp ?_ (cell_ne ?_))
          (hR _ h4 ?_ (cell_ne ?_)) r0 <;>
          simp only [Near, Prod.fst_add, Prod.snd_add] <;> omega
      · refine rch_link (m := h + w + w + -v) ⟨w, hw, by abel⟩ ⟨-v, hvn, rfl⟩
          (hR _ hp ?_ (cell_ne ?_)) (hR _ (h5 hp) ?_ (cell_ne ?_)) r0 <;>
          simp only [Near, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> omega
    intro p q hp hq hpa hqa
    exact (key p hp hpa).1.trans (key q hq hqa).2

/-- The module at `a` rotates around the pivot `a + d` into the empty cell `a + d + w`; the cell `a + w`
is empty, and the cells behind `a` are full. -/
theorem rot_loc {S W : Set Cell} {a d w : Cell} (hd : d ∈ unit4)
    (hw : w = rot90 d ∨ w = -rot90 d) (ha : a ∈ S) (h1 : a + d ∈ S) (h2 : a + d + -w ∈ S)
    (h3 : a + -w ∈ S) (h4 : a + -w + -d ∈ S) (hc : a + w ∉ S)
    (hb : a + d + w ∉ S) (hW : ∀ c, Near a c → c ∈ W) : LocMv S W a (a + d + w) d := by
  have cd := mem_unit4_iff.1 hd
  have cw : (w.1 = -d.2 ∧ w.2 = d.1) ∨ (w.1 = d.2 ∧ w.2 = -d.1) := by
    rcases hw with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · right
      constructor <;> simp [rot90]
  have hdn : -d ∈ unit4 := by
    rw [mem_unit4_iff]; simp only [Prod.fst_neg, Prod.snd_neg]; omega
  have hwn : -w ∈ unit4 := by
    rw [mem_unit4_iff]; simp only [Prod.fst_neg, Prod.snd_neg]; omega
  have hwm : w ∈ ({rot90 d, -rot90 d} : Set Cell) := hw
  have hna : ¬ grid.Adj a (a + d + w) := not_adj_rot hd hwm
  have hR : ∀ c ∈ S, Near a c → c ≠ a → c ∈ (S ∩ W) \ {a} := fun c a b e => ⟨⟨a, hW c b⟩, e⟩
  have e0 : a + d + w - d = a + w := by abel
  refine ⟨ha, ⟨hd, ⟨w, hwm, Or.inr rfl⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro c (hc' | ⟨h, -⟩)
    · rw [hc']
      exact ⟨h1, cell_ne (by simp only [Prod.fst_add, Prod.snd_add]; omega)⟩
    · exact absurd h hna
  · refine Set.disjoint_left.2 ?_
    rintro c (h | h | ⟨-, h⟩) hc'
    · exact hc'.2 h
    · rw [h] at hc'; exact hb hc'.1
    · rw [h, e0] at hc'; exact hc hc'.1
  · rintro c (h | h | ⟨-, h⟩)
    · rw [h]; exact hW _ (by simp only [Near]; omega)
    · rw [h]; exact hW _ (by simp only [Near, Prod.fst_add, Prod.snd_add]; omega)
    · rw [h, e0]; exact hW _ (by simp only [Near, Prod.fst_add, Prod.snd_add]; omega)
  · rintro c (h | ⟨h, -⟩)
    · rw [h]; exact hW _ (by simp only [Near, Prod.fst_add, Prod.snd_add]; omega)
    · exact absurd h hna
  · intro q hq
    obtain ⟨u, hu, rfl⟩ := hq.symm
    have cu := mem_unit4_iff.1 hu
    refine hW _ ?_
    simp only [Near, Prod.fst_add, Prod.snd_add]; omega
  · have r0 : a + -w ∈ (S ∩ W) \ {a} := by
      refine hR _ h3 ?_ (cell_ne ?_) <;>
        simp only [Near, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> omega
    have key : ∀ p ∈ S, grid.Adj p a → Rch ((S ∩ W) \ {a}) p (a + -w) ∧
        Rch ((S ∩ W) \ {a}) (a + -w) p := by
      intro p hp hpa
      obtain ⟨u, hu, rfl⟩ := hpa.symm
      have cu := mem_unit4_iff.1 hu
      have hcas : u = w ∨ u = -w ∨ u = d ∨ u = -d := by
        simp only [Prod.ext_iff, Prod.fst_neg, Prod.snd_neg]; omega
      rcases hcas with he | he | he | he <;> rw [he] at hp ⊢
      · exact absurd hp hc
      · exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      · refine rch_link (m := a + d + -w) ⟨-w, hwn, rfl⟩ ⟨d, hd, by abel⟩ (hR _ hp ?_ (cell_ne ?_))
          (hR _ h2 ?_ (cell_ne ?_)) r0 <;>
          simp only [Near, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> omega
      · refine rch_link (m := a + -w + -d) ⟨-w, hwn, by abel⟩ ⟨-d, hdn, rfl⟩
          (hR _ hp ?_ (cell_ne ?_)) (hR _ h4 ?_ (cell_ne ?_)) r0 <;>
          simp only [Near, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;> omega
    intro p q hp hq hpa hqa
    exact (key p hp hpa).1.trans (key q hq hqa).2

/-- A local move into the hole `h` of `U` leaves the hole `a`. -/
theorem run_of_loc {U W : Set Cell} {h a d : Cell} (hh : h ∈ U) (hl : LocMv (U \ {h}) W a h d) :
    LocalRun 1 W (U \ {h}) (U \ {a}) := by
  have hne : h ≠ a := fun e => hl.mem.2 e.symm
  refine ⟨fun t => Nat.casesOn t (U \ {h}) fun _ => U \ {a}, rfl, rfl, fun t ht => Or.inr ?_⟩
  obtain rfl : t = 0 := by omega
  refine ⟨a, h, d, hl, ?_⟩
  change U \ {a} = insert h ((U \ {h}) \ {a})
  ext x
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨h2, h3⟩
    by_cases hx : x = h
    · exact Or.inl hx
    · exact Or.inr ⟨⟨h2, hx⟩, h3⟩
  · rintro (h2 | ⟨⟨h2, -⟩, h3⟩)
    · rw [h2]; exact ⟨hh, hne⟩
    · exact ⟨h2, h3⟩

/-! ## Coordinates along a direction -/

/-- The cell with coordinates `(s, t)` in the frame with origin `o` and axes `e`, `f`. -/
def fr (o e f : Cell) (s t : ℤ) : Cell := (o.1 + s * e.1 + t * f.1, o.2 + s * e.2 + t * f.2)

/-- `e` and `f` are perpendicular unit vectors. -/
def IsFr (e f : Cell) : Prop := e ∈ unit4 ∧ (f = rot90 e ∨ f = -rot90 e)

theorem IsFr.cases {e f : Cell} (h : IsFr e f) :
    (e.1 = 1 ∧ e.2 = 0 ∧ f.1 = 0 ∧ f.2 = 1) ∨ (e.1 = 1 ∧ e.2 = 0 ∧ f.1 = 0 ∧ f.2 = -1) ∨
    (e.1 = -1 ∧ e.2 = 0 ∧ f.1 = 0 ∧ f.2 = 1) ∨ (e.1 = -1 ∧ e.2 = 0 ∧ f.1 = 0 ∧ f.2 = -1) ∨
    (e.1 = 0 ∧ e.2 = 1 ∧ f.1 = 1 ∧ f.2 = 0) ∨ (e.1 = 0 ∧ e.2 = 1 ∧ f.1 = -1 ∧ f.2 = 0) ∨
    (e.1 = 0 ∧ e.2 = -1 ∧ f.1 = 1 ∧ f.2 = 0) ∨ (e.1 = 0 ∧ e.2 = -1 ∧ f.1 = -1 ∧ f.2 = 0) := by
  obtain ⟨h1, h2⟩ := h
  have := mem_unit4_iff.1 h1
  rcases h2 with rfl | rfl <;> rcases this with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    simp [rot90, a, b]

theorem IsFr.neg {e f : Cell} (h : IsFr e f) : IsFr e (-f) := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with h2 | h2
  · exact Or.inr (by rw [h2])
  · exact Or.inl (by rw [h2, neg_neg])

section Frame

variable {o e f : Cell}

theorem fr_add (s t i j : ℤ) : fr o e f s t + fr 0 e f i j = fr o e f (s + i) (t + j) := by
  refine Prod.ext ?_ ?_ <;>
    simp only [fr, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] <;> ring

theorem fr_neg (i j : ℤ) : -fr 0 e f i j = fr 0 e f (-i) (-j) := by
  refine Prod.ext ?_ ?_ <;>
    simp only [fr, Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero] <;> ring

theorem fr_inj (hf : IsFr e f) {s t s' t' : ℤ} (h : fr o e f s t = fr o e f s' t') :
    s = s' ∧ t = t' := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [fr] at h1 h2
  rcases hf.cases with c | c | c | c | c | c | c | c <;> obtain ⟨c1, c2, c3, c4⟩ := c <;>
    rw [c1, c3] at h1 <;> rw [c2, c4] at h2 <;> omega

/-- The nine cells around a cell, in coordinates. -/
theorem near_fr (hf : IsFr e f) {s t : ℤ} {x : Cell} (h : Near (fr o e f s t) x) :
    ∃ s' t', s - 1 ≤ s' ∧ s' ≤ s + 1 ∧ t - 1 ≤ t' ∧ t' ≤ t + 1 ∧ x = fr o e f s' t' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨s + ((x.1 - (fr o e f s t).1) * e.1 + (x.2 - (fr o e f s t).2) * e.2),
    t + ((x.1 - (fr o e f s t).1) * f.1 + (x.2 - (fr o e f s t).2) * f.2), ?_⟩
  simp only [fr, Prod.ext_iff] at h1 h2 h3 h4 ⊢
  rcases hf.cases with c | c | c | c | c | c | c | c <;> obtain ⟨c1, c2, c3, c4⟩ := c <;>
    simp only [c1, c2, c3, c4] at h1 h2 h3 h4 ⊢ <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem fr_dir (hf : IsFr e f) {i j i' j' : ℤ}
    (hu : (j = 0 ∧ i' = 0 ∧ (i = 1 ∨ i = -1) ∧ (j' = 1 ∨ j' = -1)) ∨
      (i = 0 ∧ j' = 0 ∧ (j = 1 ∨ j = -1) ∧ (i' = 1 ∨ i' = -1))) :
    fr 0 e f i j ∈ unit4 ∧
      (fr 0 e f i' j' = rot90 (fr 0 e f i j) ∨ fr 0 e f i' j' = -rot90 (fr 0 e f i j)) := by
  rw [mem_unit4_iff]
  simp only [Prod.ext_iff, fr, rot90, Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero]
  rcases hu with ⟨rfl, rfl, rfl | rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl, rfl | rfl⟩ <;>
    rcases hf.cases with c | c | c | c | c | c | c | c <;> obtain ⟨c1, c2, c3, c4⟩ := c <;>
    omega

theorem fr_mem {U : Set Cell} {s t s' t' : ℤ} (h : fr o e f s t ∈ U) (h1 : s' = s) (h2 : t' = t) :
    fr o e f s' t' ∈ U := by
  rw [h1, h2]; exact h

/-- `slide_loc` in coordinates, for a hole: from `(s, t)` to `(s', t') = (s + i, t + j)`. -/
theorem slide_run (hf : IsFr e f) {U W : Set Cell} (s t i j i' j' s' t' : ℤ)
    (hu : (j = 0 ∧ i' = 0 ∧ (i = 1 ∨ i = -1) ∧ (j' = 1 ∨ j' = -1)) ∨
      (i = 0 ∧ j' = 0 ∧ (j = 1 ∨ j = -1) ∧ (i' = 1 ∨ i' = -1)))
    (es : s' = s + i) (et : t' = t + j) (h0 : fr o e f s t ∈ U) (ha : fr o e f (s + i) (t + j) ∈ U)
    (h1 : fr o e f (s + i + i') (t + j + j') ∈ U) (h2 : fr o e f (s + i') (t + j') ∈ U)
    (h3 : fr o e f (s + i + i) (t + j + j) ∈ U) (h4 : fr o e f (s + i + i + i') (t + j + j + j') ∈ U)
    (h5 : fr o e f (s + i + -i') (t + j + -j') ∈ U →
      fr o e f (s + i + i + -i') (t + j + j + -j') ∈ U)
    (hW : ∀ c, Near (fr o e f (s + i) (t + j)) c → c ∈ W) :
    LocalRun 1 W (U \ {fr o e f s t}) (U \ {fr o e f s' t'}) := by
  subst es et
  obtain ⟨hw, hv⟩ := fr_dir hf hu
  have hne : ∀ s₁ t₁, (s₁ ≠ s ∨ t₁ ≠ t) → fr o e f s₁ t₁ ≠ fr o e f s t := by
    intro s₁ t₁ h he
    have := fr_inj hf he
    omega
  have hl : LocMv (U \ {fr o e f s t}) W (fr o e f s t + fr 0 e f i j) (fr o e f s t)
      (fr 0 e f i' j') := by
    refine slide_loc hw hv (fun h => h.2 rfl) ?_ ?_ ?_ ?_ ?_ ?_ (by rw [fr_add]; exact hW) <;>
      simp only [fr_neg, fr_add]
    · exact ⟨ha, hne _ _ (by omega)⟩
    · exact ⟨h1, hne _ _ (by omega)⟩
    · exact ⟨h2, hne _ _ (by omega)⟩
    · exact ⟨h3, hne _ _ (by omega)⟩
    · exact ⟨h4, hne _ _ (by omega)⟩
    · exact fun h => ⟨h5 h.1, hne _ _ (by omega)⟩
  rw [fr_add] at hl
  exact run_of_loc h0 hl

/-- `rot_loc` in coordinates, for a hole: from `(s₁, t₁) = (s + i' + i, t + j' + j)` to `(s, t)`. -/
theorem rot_run (hf : IsFr e f) {U W : Set Cell} (s t i j i' j' s₁ t₁ : ℤ)
    (hu : (j' = 0 ∧ i = 0 ∧ (i' = 1 ∨ i' = -1) ∧ (j = 1 ∨ j = -1)) ∨
      (i' = 0 ∧ j = 0 ∧ (j' = 1 ∨ j' = -1) ∧ (i = 1 ∨ i = -1)))
    (es : s₁ = s + i' + i) (et : t₁ = t + j' + j) (h0 : fr o e f (s + i' + i) (t + j' + j) ∈ U)
    (ha : fr o e f s t ∈ U) (h1 : fr o e f (s + i') (t + j') ∈ U)
    (h2 : fr o e f (s + i' + -i) (t + j' + -j) ∈ U) (h3 : fr o e f (s + -i) (t + -j) ∈ U)
    (h4 : fr o e f (s + -i + -i') (t + -j + -j') ∈ U)
    (hc : fr o e f (s + i) (t + j) ∉ U) (hW : ∀ c, Near (fr o e f s t) c → c ∈ W) :
    LocalRun 1 W (U \ {fr o e f s₁ t₁}) (U \ {fr o e f s t}) := by
  subst es et
  obtain ⟨hw, hv⟩ := fr_dir hf hu
  have hne : ∀ s₂ t₂, (s₂ ≠ s + i' + i ∨ t₂ ≠ t + j' + j) →
      fr o e f s₂ t₂ ≠ fr o e f (s + i' + i) (t + j' + j) := by
    intro s₂ t₂ h he
    have := fr_inj hf he
    omega
  have hl : LocMv (U \ {fr o e f (s + i' + i) (t + j' + j)}) W (fr o e f s t)
      (fr o e f s t + fr 0 e f i' j' + fr 0 e f i j) (fr 0 e f i' j') := by
    refine rot_loc hw hv ?_ ?_ ?_ ?_ ?_ ?_ ?_ hW <;> try simp only [fr_neg, fr_add]
    · exact ⟨ha, hne _ _ (by omega)⟩
    · exact ⟨h1, hne _ _ (by omega)⟩
    · exact ⟨h2, hne _ _ (by omega)⟩
    · exact ⟨h3, hne _ _ (by omega)⟩
    · exact ⟨h4, hne _ _ (by omega)⟩
    · exact fun h => hc h.1
    · exact fun h => h.2 rfl
  rw [fr_add, fr_add] at hl
  exact run_of_loc h0 hl

/-- The window contains the nine cells around each cell of the two blocks. -/
def WinF (o e f : Cell) (W : Set Cell) : Prop :=
  ∀ s t, -40 ≤ s → s ≤ 39 → 0 ≤ t → t ≤ 39 → ∀ c, Near (fr o e f s t) c → c ∈ W

/-- A hole walks along the row `r` to the column `-2`, the second last one of `A`. -/
theorem in_run (hf : IsFr e f) {U W : Set Cell} (hW : WinF o e f W) (k r : ℤ) (hk : -2 ≤ k)
    (hk' : k ≤ 39) (hr : 1 ≤ r) (hr' : r ≤ 38)
    (hU : ∀ s t, -3 ≤ s → s ≤ k → r - 1 ≤ t → t ≤ r + 1 → fr o e f s t ∈ U) :
    LocalRun 41 W (U \ {fr o e f k r}) (U \ {fr o e f (-2) r}) := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k + 2 by omega)
  have h := hole_path (U := U) (W := W) (fun m : ℕ => fr o e f (k - (m : ℤ)) r) n
    (fun m _ => ⟨-e, neg_unit4 hf.1, by
      refine Prod.ext ?_ ?_ <;>
        simp only [fr, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] <;>
        push_cast <;> ring⟩)
    (fun m hm x hx => by
      have hx' := hx
      obtain ⟨s', t', a1, a2, a3, a4, rfl⟩ := near_fr hf hx
      push_cast at a1 a2
      exact ⟨hU s' t' (by omega) (by omega) (by omega) (by omega),
        hW _ _ (by push_cast; omega) (by push_cast; omega) (by omega) (by omega) _ hx'⟩)
  have e0 : k - ((0 : ℕ) : ℤ) = k := by simp
  have e1 : k - (n : ℤ) = -2 := by omega
  simp only [e0, e1] at h
  exact h.mono (by omega)

/-- The cell `(K, r)` is filled from the full columns before it, along a full neighbour `(K, r')`. -/
theorem slide_in (hf : IsFr e f) {U W : Set Cell} (hW : WinF o e f W) (K r r' : ℤ)
    (hr' : r' = r + 1 ∨ r' = r - 1) (hK : 0 ≤ K) (hK' : K ≤ 39) (h1 : 1 ≤ r) (h2 : r ≤ 38)
    (hU : ∀ s t, -3 ≤ s → s < K → r - 1 ≤ t → t ≤ r + 1 → fr o e f s t ∈ U)
    (hy : fr o e f K r ∈ U) (hy' : fr o e f K r' ∈ U) :
    LocalRun 45 W (U \ {fr o e f K r}) (U \ {fr o e f (-2) r}) := by
  have a := slide_run hf (U := U) (W := W) K r (-1) 0 0 (r' - r) (K - 1) r (by omega) (by omega)
    (by omega) hy (hU _ _ (by omega) (by omega) (by omega) (by omega))
    (hU _ _ (by omega) (by omega) (by omega) (by omega)) (fr_mem hy' (by omega) (by omega))
    (hU _ _ (by omega) (by omega) (by omega) (by omega))
    (hU _ _ (by omega) (by omega) (by omega) (by omega))
    (fun _ => hU _ _ (by omega) (by omega) (by omega) (by omega))
    (hW _ _ (by omega) (by omega) (by omega) (by omega))
  exact (a.append (in_run hf hW (K - 1) r (by omega) (by omega) h1 h2
    fun s t b1 b2 b3 b4 => hU s t b1 (by omega) b3 b4)).mono (by omega)

/-- A hole at `(h, 1)` goes to the row `2` and along it to `A`. -/
theorem down_in (hf : IsFr e f) {U W : Set Cell} (hW : WinF o e f W) (h : ℤ) (hh : 0 ≤ h)
    (hh' : h ≤ 38) (hU : ∀ s t, -3 ≤ s → s ≤ h → 1 ≤ t → t ≤ 3 → fr o e f s t ∈ U)
    (hc : fr o e f (h + 1) 2 ∈ U → fr o e f (h + 1) 3 ∈ U) :
    LocalRun 43 W (U \ {fr o e f h 1}) (U \ {fr o e f (-2) 2}) := by
  have a := slide_run hf (U := U) (W := W) h 1 0 1 (-1) 0 h 2 (by omega) (by omega)
    (by omega) (hU _ _ (by omega) (by omega) (by omega) (by omega))
    (hU _ _ (by omega) (by omega) (by omega) (by omega))
    (hU _ _ (by omega) (by omega) (by omega) (by omega))
    (hU _ _ (by omega) (by omega) (by omega) (by omega))
    (hU _ _ (by omega) (by omega) (by omega) (by omega))
    (hU _ _ (by omega) (by omega) (by omega) (by omega))
    (fun h' => fr_mem (hc (fr_mem h' (by omega) (by omega))) (by omega) (by omega))
    (hW _ _ (by omega) (by omega) (by omega) (by omega))
  exact (a.append (in_run hf hW h 2 (by omega) (by omega) (by omega) (by omega)
    fun s t b1 b2 b3 b4 => hU s t b1 b2 (by omega) (by omega))).mono (by omega)

/-! ## The next cell -/

/-- `y` can be filled next if `B` holds `X`: whatever else is there, the hole reaches the column `-2`. -/
def Good (o e f : Cell) (X : Set Cell) (y : Cell) : Prop :=
  ∀ S W : Set Cell, (∀ s t, 0 ≤ s → s ≤ 39 → 0 ≤ t → t ≤ 39 → (fr o e f s t ∈ S ↔ fr o e f s t ∈ X)) →
    (∀ s t, -3 ≤ s → s ≤ -1 → 1 ≤ t → t ≤ 38 → fr o e f s t ∈ S) → WinF o e f W →
    ∃ r, 2 ≤ r ∧ r ≤ 37 ∧ LocalRun 45 W S (insert y S \ {fr o e f (-2) r})

/-- Some missing cell of the body can be filled next. -/
def HasGood (o e f : Cell) (X : Set Cell) : Prop :=
  ∃ s t, 0 ≤ s ∧ s ≤ 39 ∧ 0 ≤ t ∧ t ≤ 39 ∧ ¬ ((s = 0 ∨ s = 39) ∧ (t = 0 ∨ t = 39)) ∧
    fr o e f s t ∉ X ∧ Good o e f X (fr o e f s t)

theorem good_of {X : Set Cell} {a b : ℤ} (h1 : 0 ≤ a) (h2 : a ≤ 39) (h3 : 0 ≤ b) (h4 : b ≤ 39)
    (hf : IsFr e f) (hX : fr o e f a b ∉ X)
    (H : ∀ U W : Set Cell,
      (∀ s t, 0 ≤ s → s ≤ 39 → 0 ≤ t → t ≤ 39 → fr o e f s t ∈ X → fr o e f s t ∈ U) →
      (∀ s t, 0 ≤ s → s ≤ 39 → 0 ≤ t → t ≤ 39 → fr o e f s t ∈ U →
        fr o e f s t ∈ X ∨ (s = a ∧ t = b)) →
      fr o e f a b ∈ U → (∀ s t, -3 ≤ s → s ≤ -1 → 1 ≤ t → t ≤ 38 → fr o e f s t ∈ U) →
      WinF o e f W →
      ∃ r, 2 ≤ r ∧ r ≤ 37 ∧ LocalRun 45 W (U \ {fr o e f a b}) (U \ {fr o e f (-2) r})) :
    Good o e f X (fr o e f a b) := by
  intro S W hag hA hW
  have hyS : fr o e f a b ∉ S := fun h => hX ((hag a b h1 h2 h3 h4).1 h)
  obtain ⟨r, r1, r2, hr⟩ := H (insert (fr o e f a b) S) W
    (fun s t a1 a2 a3 a4 h => Or.inr ((hag s t a1 a2 a3 a4).2 h))
    (fun s t a1 a2 a3 a4 h => by
      rcases h with h | h
      · exact Or.inr (fr_inj hf h)
      · exact Or.inl ((hag s t a1 a2 a3 a4).1 h))
    (Or.inl rfl) (fun s t a1 a2 a3 a4 => Or.inr (hA s t a1 a2 a3 a4)) hW
  refine ⟨r, r1, r2, ?_⟩
  have hS : insert (fr o e f a b) S \ {fr o e f a b} = S := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd h h'
      · exact h
    · exact fun h => ⟨Or.inr h, fun h' => hyS (h' ▸ h)⟩
  rwa [hS] at hr

theorem fr_mir (s t : ℤ) : fr (fr o e f 0 39) e (-f) s t = fr o e f s (39 - t) := by
  refine Prod.ext ?_ ?_ <;> simp only [fr, Prod.fst_neg, Prod.snd_neg] <;> ring

/-- The mirrored case. -/
theorem HasGood.mir {X : Set Cell} (h : HasGood (fr o e f 0 39) e (-f) X) : HasGood o e f X := by
  obtain ⟨s, t, h1, h2, h3, h4, h5, h6, hg⟩ := h
  rw [fr_mir] at h6 hg
  refine ⟨s, 39 - t, h1, h2, by omega, by omega, by omega, h6, fun S W hag hA hW => ?_⟩
  obtain ⟨r, r1, r2, hr⟩ := hg S W
    (fun s t a1 a2 a3 a4 => by rw [fr_mir]; exact hag s _ a1 a2 (by omega) (by omega))
    (fun s t a1 a2 a3 a4 => by rw [fr_mir]; exact hA s _ a1 a2 (by omega) (by omega))
    (fun s t a1 a2 a3 a4 => by rw [fr_mir]; exact hW s _ a1 a2 (by omega) (by omega))
  rw [fr_mir] at hr
  exact ⟨39 - r, by omega, by omega, hr⟩

/-- The rows `2, ..., 37` of the column `k`, if the columns before it are full. -/
theorem col_inner (hf : IsFr e f) {X : Set Cell} (k : ℤ) (hk : 0 ≤ k) (hk' : k ≤ 39)
    (hL : ∀ s t, 0 ≤ s → s < k → 1 ≤ t → t ≤ 38 → fr o e f s t ∈ X) (n : ℕ) (hn : n ≤ 36) :
    HasGood o e f X ∨ ∀ t, 2 ≤ t → t < 2 + (n : ℤ) → fr o e f k t ∈ X := by
  induction n with
  | zero => exact Or.inr fun t h1 h2 => by push_cast at h2; omega
  | succ n ih =>
    rcases ih (by omega) with h | ih
    · exact Or.inl h
    by_cases hx : fr o e f k (2 + (n : ℤ)) ∈ X
    · refine Or.inr fun t h1 h2 => ?_
      push_cast at h2
      by_cases ht : t = 2 + (n : ℤ)
      · rw [ht]; exact hx
      · exact ih t h1 (by omega)
    refine Or.inl ⟨k, 2 + (n : ℤ), hk, hk', by omega, by omega, by omega, hx,
      good_of hk hk' (by omega) (by omega) hf hx ?_⟩
    intro U W up dn hy hA hW
    have hLU : ∀ s t, -3 ≤ s → s < k → 1 ≤ t → t ≤ 38 → fr o e f s t ∈ U := by
      intro s t a1 a2 a3 a4
      by_cases hs : s < 0
      · exact hA s t a1 (by omega) a3 a4
      · exact up s t (by omega) (by omega) (by omega) (by omega) (hL s t (by omega) a2 a3 a4)
    by_cases h0 : n = 0
    · subst h0
      have e2 : (2 : ℤ) + ((0 : ℕ) : ℤ) = 2 := by simp
      rw [e2] at hy ⊢
      by_cases c3 : fr o e f k 3 ∈ U
      · exact ⟨2, by omega, by omega, slide_in hf hW k 2 3 (by omega) hk hk' (by omega) (by omega)
          (fun s t a1 a2 a3 a4 => hLU s t a1 a2 (by omega) (by omega)) hy c3⟩
      by_cases c1 : fr o e f k 1 ∈ U
      · exact ⟨2, by omega, by omega, slide_in hf hW k 2 1 (by omega) hk hk' (by omega) (by omega)
          (fun s t a1 a2 a3 a4 => hLU s t a1 a2 (by omega) (by omega)) hy c1⟩
      refine ⟨3, by omega, by omega, ?_⟩
      have a := rot_run hf (U := U) (W := W) (k - 1) 3 1 0 0 (-1) k 2 (by omega) (by omega) (by omega)
        (fr_mem hy (by omega) (by omega))
        (hLU _ _ (by omega) (by omega) (by omega) (by omega))
        (hLU _ _ (by omega) (by omega) (by omega) (by omega))
        (hLU _ _ (by omega) (by omega) (by omega) (by omega))
        (hLU _ _ (by omega) (by omega) (by omega) (by omega))
        (hLU _ _ (by omega) (by omega) (by omega) (by omega))
        (fun h => c3 (fr_mem h (by omega) (by omega)))
        (hW _ _ (by omega) (by omega) (by omega) (by omega))
      exact (a.append (in_run hf hW (k - 1) 3 (by omega) (by omega) (by omega) (by omega)
        fun s t b1 b2 b3 b4 => hLU s t b1 (by omega) (by omega) (by omega))).mono (by omega)
    · exact ⟨2 + (n : ℤ), by omega, by omega, slide_in hf hW k (2 + (n : ℤ)) (2 + (n : ℤ) - 1)
        (by omega) hk hk' (by omega) (by omega)
        (fun s t a1 a2 a3 a4 => hLU s t a1 a2 (by omega) (by omega)) hy
        (up _ _ hk hk' (by omega) (by omega) (ih _ (by omega) (by omega)))⟩

/-- The cell `(k, 1)`, if the columns before it and the inner rows of its column are full. -/
theorem col_end (hf : IsFr e f) {X : Set Cell} (k : ℤ) (hk : 0 ≤ k) (hk' : k ≤ 38)
    (hL : ∀ s t, 0 ≤ s → s < k → 1 ≤ t → t ≤ 38 → fr o e f s t ∈ X)
    (hI : ∀ t, 2 ≤ t → t ≤ 37 → fr o e f k t ∈ X) :
    HasGood o e f X ∨ fr o e f k 1 ∈ X := by
  by_cases hx : fr o e f k 1 ∈ X
  · exact Or.inr hx
  left
  by_cases hc : fr o e f (k + 1) 2 ∈ X ∧ fr o e f (k + 1) 3 ∉ X
  · refine ⟨k + 1, 3, by omega, by omega, by omega, by omega, by omega, hc.2,
      good_of (by omega) (by omega) (by omega) (by omega) hf hc.2 ?_⟩
    intro U W up dn hy hA hW
    refine ⟨3, by omega, by omega, slide_in hf hW (k + 1) 3 2 (by omega) (by omega) (by omega)
      (by omega) (by omega) (fun s t a1 a2 a3 a4 => ?_) hy
      (up _ _ (by omega) (by omega) (by omega) (by omega) hc.1)⟩
    by_cases hs : s < 0
    · exact hA s t a1 (by omega) (by omega) (by omega)
    refine up s t (by omega) (by omega) (by omega) (by omega) ?_
    by_cases hs' : s = k
    · rw [hs']; exact hI t (by omega) (by omega)
    · exact hL s t (by omega) (by omega) (by omega) (by omega)
  · refine ⟨k, 1, by omega, by omega, by omega, by omega, by omega, hx,
      good_of (by omega) (by omega) (by omega) (by omega) hf hx ?_⟩
    intro U W up dn hy hA hW
    refine ⟨2, by omega, by omega, (down_in hf hW k hk hk' (fun s t a1 a2 a3 a4 => ?_)
      fun h => ?_).mono (by omega)⟩
    · by_cases hs : s < 0
      · exact hA s t a1 (by omega) (by omega) (by omega)
      by_cases hs' : s = k
      · by_cases ht : t = 1
        · rw [hs', ht]; exact hy
        · rw [hs']
          exact up k t (by omega) (by omega) (by omega) (by omega) (hI t (by omega) (by omega))
      · exact up s t (by omega) (by omega) (by omega) (by omega)
          (hL s t (by omega) (by omega) (by omega) (by omega))
    · have h2 : fr o e f (k + 1) 2 ∈ X := by
        rcases dn _ _ (by omega) (by omega) (by omega) (by omega) h with h | h
        · exact h
        · omega
      refine up _ _ (by omega) (by omega) (by omega) (by omega) ?_
      by_contra h3
      exact hc ⟨h2, h3⟩

/-- The rows `1, ..., 38` of the columns `0, ..., 38`. -/
theorem cols_full (hf : IsFr e f) {X : Set Cell} (n : ℕ) (hn : n ≤ 39) :
    HasGood o e f X ∨
      ∀ s t, 0 ≤ s → s < (n : ℤ) → 1 ≤ t → t ≤ 38 → fr o e f s t ∈ X := by
  induction n with
  | zero => exact Or.inr fun s t h1 h2 => by push_cast at h2; omega
  | succ n ih =>
    rcases ih (by omega) with h | hL
    · exact Or.inl h
    rcases col_inner hf (n : ℤ) (by omega) (by omega) hL 36 le_rfl with h | hI
    · exact Or.inl h
    rcases col_end hf (n : ℤ) (by omega) (by omega) hL
      (fun t a1 a2 => hI t a1 (by push_cast; omega)) with h | h1
    · exact Or.inl h
    rcases col_end (o := fr o e f 0 39) hf.neg (X := X) (n : ℤ) (by omega) (by omega)
      (fun s t a1 a2 a3 a4 => by rw [fr_mir]; exact hL s _ a1 a2 (by omega) (by omega))
      (fun t a1 a2 => by rw [fr_mir]; exact hI _ (by omega) (by push_cast; omega)) with h | h2
    · exact Or.inl h.mir
    rw [fr_mir] at h2
    refine Or.inr fun s t a1 a2 a3 a4 => ?_
    push_cast at a2
    by_cases hs : s = (n : ℤ)
    · rw [hs]
      by_cases ht : t = 1
      · rw [ht]; exact h1
      by_cases ht' : t = 38
      · exact fr_mem h2 rfl (by omega)
      · exact hI t (by omega) (by push_cast; omega)
    · exact hL s t a1 (by omega) a3 a4

/-- The row `0` and the cell `(39, 1)`, if the inside of the block is full. -/
theorem row_end (hf : IsFr e f) {X : Set Cell}
    (hF : ∀ s t, 0 ≤ s → s ≤ 38 → 1 ≤ t → t ≤ 38 → fr o e f s t ∈ X)
    (hR : ∀ t, 2 ≤ t → t ≤ 37 → fr o e f 39 t ∈ X) :
    HasGood o e f X ∨ ((∀ s, 1 ≤ s → s ≤ 38 → fr o e f s 0 ∈ X) ∧ fr o e f 39 1 ∈ X) := by
  have down : ∀ U W : Set Cell,
      (∀ s t, 0 ≤ s → s ≤ 39 → 0 ≤ t → t ≤ 39 → fr o e f s t ∈ X → fr o e f s t ∈ U) →
      (∀ s t, -3 ≤ s → s ≤ -1 → 1 ≤ t → t ≤ 38 → fr o e f s t ∈ U) → WinF o e f W →
      (∀ s t, -3 ≤ s → s ≤ 38 → 1 ≤ t → t ≤ 38 → fr o e f s t ∈ U) ∧
      (∀ t, 2 ≤ t → t ≤ 37 → fr o e f 39 t ∈ U) ∧
      ∀ h, 1 ≤ h → h ≤ 38 → LocalRun 43 W (U \ {fr o e f h 1}) (U \ {fr o e f (-2) 2}) := by
    intro U W up hA hW
    have g1 : ∀ s t, -3 ≤ s → s ≤ 38 → 1 ≤ t → t ≤ 38 → fr o e f s t ∈ U := by
      intro s t a1 a2 a3 a4
      by_cases hs : s < 0
      · exact hA s t a1 (by omega) a3 a4
      · exact up s t (by omega) (by omega) (by omega) (by omega) (hF s t (by omega) a2 a3 a4)
    have g2 : ∀ t, 2 ≤ t → t ≤ 37 → fr o e f 39 t ∈ U := fun t a1 a2 =>
      up 39 t (by omega) (by omega) (by omega) (by omega) (hR t a1 a2)
    refine ⟨g1, g2, fun h a1 a2 => down_in hf hW h (by omega) a2
      (fun s t b1 b2 b3 b4 => g1 s t b1 (by omega) b3 (by omega)) fun _ => ?_⟩
    by_cases hh : h = 38
    · exact fr_mem (g2 3 (by omega) (by omega)) (by omega) rfl
    · exact g1 _ _ (by omega) (by omega) (by omega) (by omega)
  have row : ∀ n : ℕ, n ≤ 38 →
      (HasGood o e f X ∨ ∀ s, 1 ≤ s → s < 1 + (n : ℤ) → fr o e f s 0 ∈ X) := by
    intro n hn
    induction n with
    | zero => exact Or.inr fun s h1 h2 => by push_cast at h2; omega
    | succ n ih =>
      rcases ih (by omega) with h | ih
      · exact Or.inl h
      by_cases hx : fr o e f (1 + (n : ℤ)) 0 ∈ X
      · refine Or.inr fun s h1 h2 => ?_
        push_cast at h2
        by_cases hs : s = 1 + (n : ℤ)
        · rw [hs]; exact hx
        · exact ih s h1 (by omega)
      refine Or.inl ⟨1 + (n : ℤ), 0, by omega, by omega, by omega, by omega, by omega, hx,
        good_of (by omega) (by omega) (by omega) (by omega) hf hx ?_⟩
      intro U W up dn hy hA hW
      obtain ⟨g1, g2, gd⟩ := down U W up hA hW
      refine ⟨2, by omega, by omega, ?_⟩
      by_cases cl : fr o e f (1 + (n : ℤ) - 1) 0 ∈ U
      · have a := slide_run hf (U := U) (W := W) (1 + (n : ℤ)) 0 0 1 (-1) 0 (1 + (n : ℤ)) 1
          (by omega) (by omega) (by omega) hy
          (g1 _ _ (by omega) (by omega) (by omega) (by omega))
          (g1 _ _ (by omega) (by omega) (by omega) (by omega))
          (fr_mem cl (by omega) (by omega))
          (g1 _ _ (by omega) (by omega) (by omega) (by omega))
          (g1 _ _ (by omega) (by omega) (by omega) (by omega))
          (fun _ => by
            by_cases hh : n = 37
            · exact fr_mem (g2 2 (by omega) (by omega)) (by omega) (by omega)
            · exact g1 _ _ (by omega) (by omega) (by omega) (by omega))
          (hW _ _ (by omega) (by omega) (by omega) (by omega))
        exact (a.append (gd _ (by omega) (by omega))).mono (by omega)
      have h0 : n = 0 := by
        by_contra h0
        exact cl (up _ _ (by omega) (by omega) (by omega) (by omega) (ih _ (by omega) (by omega)))
      subst h0
      have e1 : (1 : ℤ) + ((0 : ℕ) : ℤ) = 1 := by simp
      rw [e1] at hy ⊢
      by_cases cr : fr o e f 2 0 ∈ U
      · have a := slide_run hf (U := U) (W := W) 1 0 0 1 1 0 1 1 (by omega) (by omega) (by omega) hy
          (g1 _ _ (by omega) (by omega) (by omega) (by omega))
          (g1 _ _ (by omega) (by omega) (by omega) (by omega))
          (fr_mem cr (by omega) (by omega))
          (g1 _ _ (by omega) (by omega) (by omega) (by omega))
          (g1 _ _ (by omega) (by omega) (by omega) (by omega))
          (fun _ => g1 _ _ (by omega) (by omega) (by omega) (by omega))
          (hW _ _ (by omega) (by omega) (by omega) (by omega))
        exact (a.append (gd _ (by omega) (by omega))).mono (by omega)
      · have a := rot_run hf (U := U) (W := W) 2 1 0 (-1) (-1) 0 1 0 (by omega) (by omega) (by omega)
          (fr_mem hy (by omega) (by omega))
          (g1 _ _ (by omega) (by omega) (by omega) (by omega))
          (g1 _ _ (by omega) (by omega) (by omega) (by omega))
          (g1 _ _ (by omega) (by omega) (by omega) (by omega))
          (g1 _ _ (by omega) (by omega) (by omega) (by omega))
          (g1 _ _ (by omega) (by omega) (by omega) (by omega))
          (fun h => cr (fr_mem h (by omega) (by omega)))
          (hW _ _ (by omega) (by omega) (by omega) (by omega))
        exact (a.append (gd 2 (by omega) (by omega))).mono (by omega)
  rcases row 38 le_rfl with h | h0
  · exact Or.inl h
  have h0' : ∀ s, 1 ≤ s → s ≤ 38 → fr o e f s 0 ∈ X := fun s a1 a2 =>
    h0 s a1 (by push_cast; omega)
  by_cases hx : fr o e f 39 1 ∈ X
  · exact Or.inr ⟨h0', hx⟩
  refine Or.inl ⟨39, 1, by omega, by omega, by omega, by omega, by omega, hx,
    good_of (by omega) (by omega) (by omega) (by omega) hf hx ?_⟩
  intro U W up dn hy hA hW
  obtain ⟨g1, g2, gd⟩ := down U W up hA hW
  have a := slide_run hf (U := U) (W := W) 39 1 (-1) 0 0 1 38 1 (by omega) (by omega) (by omega) hy
    (g1 _ _ (by omega) (by omega) (by omega) (by omega))
    (g1 _ _ (by omega) (by omega) (by omega) (by omega))
    (fr_mem (g2 2 (by omega) (by omega)) (by omega) (by omega))
    (g1 _ _ (by omega) (by omega) (by omega) (by omega))
    (g1 _ _ (by omega) (by omega) (by omega) (by omega))
    (fun _ => fr_mem (up 37 0 (by omega) (by omega) (by omega) (by omega)
      (h0' 37 (by omega) (by omega))) (by omega) (by omega))
    (hW _ _ (by omega) (by omega) (by omega) (by omega))
  exact ⟨2, by omega, by omega, (a.append (gd 38 (by omega) (by omega))).mono (by omega)⟩

/-- If a cell of the body is missing, some missing cell can be filled next. -/
theorem hasGood_of_missing (hf : IsFr e f) {X : Set Cell} {s t : ℤ} (h1 : 0 ≤ s) (h2 : s ≤ 39)
    (h3 : 0 ≤ t) (h4 : t ≤ 39) (h5 : ¬ ((s = 0 ∨ s = 39) ∧ (t = 0 ∨ t = 39)))
    (h6 : fr o e f s t ∉ X) : HasGood o e f X := by
  rcases cols_full hf (X := X) (o := o) 39 le_rfl with h | hL
  · exact h
  rcases col_inner hf 39 (by omega) (by omega)
    (fun s t a1 a2 a3 a4 => hL s t a1 (by push_cast; omega) a3 a4) 36 le_rfl with h | hI
  · exact h
  have hF : ∀ s t, 0 ≤ s → s ≤ 38 → 1 ≤ t → t ≤ 38 → fr o e f s t ∈ X := fun s t a1 a2 a3 a4 =>
    hL s t a1 (by push_cast; omega) a3 a4
  have hR : ∀ t, 2 ≤ t → t ≤ 37 → fr o e f 39 t ∈ X := fun t a1 a2 =>
    hI t a1 (by push_cast; omega)
  rcases row_end hf hF hR with h | ⟨h7, h8⟩
  · exact h
  rcases row_end (o := fr o e f 0 39) hf.neg (X := X)
    (fun s t a1 a2 a3 a4 => by rw [fr_mir]; exact hF s _ a1 a2 (by omega) (by omega))
    (fun t a1 a2 => by rw [fr_mir]; exact hR _ (by omega) (by omega)) with h | ⟨h9, h10⟩
  · exact h.mir
  exfalso
  apply h6
  rw [fr_mir] at h10
  by_cases t0 : t = 0
  · rw [t0]; exact h7 s (by omega) (by omega)
  by_cases t9 : t = 39
  · have := h9 s (by omega) (by omega)
    rw [fr_mir] at this
    exact fr_mem this rfl (by omega)
  by_cases s9 : s = 39
  · rw [s9]
    by_cases t1 : t = 1
    · rw [t1]; exact h8
    by_cases t8 : t = 38
    · exact fr_mem h10 rfl (by omega)
    · exact hR t (by omega) (by omega)
  · exact hF s t h1 (by omega) (by omega) (by omega)

end Frame

/-! ## Inside the thick block -/

/-- The cells where the hole enters `A`: on a line one cell away from a side, two cells away from the
sides across. -/
def Deep (A z : Cell) : Prop :=
  ((z.1 = 40 * A.1 + 1 ∨ z.1 = 40 * A.1 + 38) ∧ 40 * A.2 + 2 ≤ z.2 ∧ z.2 ≤ 40 * A.2 + 37) ∨
    ((z.2 = 40 * A.2 + 1 ∨ z.2 = 40 * A.2 + 38) ∧ 40 * A.1 + 2 ≤ z.1 ∧ z.1 ≤ 40 * A.1 + 37)

/-- A hole at such a cell goes to any full spot of `A`. -/
theorem deep_walk {U W : Set Cell} {A z q : Cell} (hz : Deep A z) (hq : q ∈ spots A)
    (hG : ∀ c ∈ body A, (c ∉ spots A ∨ c = q) → c ∈ U ∧ c ∈ W) :
    LocalRun 84 W (U \ {z}) (U \ {q}) := by
  obtain ⟨a₁, a₂⟩ := A
  obtain ⟨x, y⟩ := z
  obtain ⟨i, j, hi, hi', hj, hj', rfl⟩ := hq
  have hG' : ∀ c : Cell, c ∈ body (a₁, a₂) →
      (¬ (4 ∣ c.1 ∧ 4 ∣ c.2 ∧ 40 * a₁ + 4 ≤ c.1 ∧ c.1 ≤ 40 * a₁ + 36 ∧ 40 * a₂ + 4 ≤ c.2 ∧
        c.2 ≤ 40 * a₂ + 36) ∨ (c.1 = 40 * a₁ + 4 * i ∧ c.2 = 40 * a₂ + 4 * j)) →
      c ∈ U ∧ c ∈ W := by
    intro c hc h
    refine hG c hc ?_
    rcases h with h | h
    · left
      rintro ⟨k, l, hk, hk', hl, hl', he⟩
      have h1 : c.1 = 40 * a₁ + 4 * k := congrArg Prod.fst he
      have h2 : c.2 = 40 * a₂ + 4 * l := congrArg Prod.snd he
      omega
    · exact Or.inr (Prod.ext h.1 h.2)
  simp only [Deep] at hz
  have r4 : LocalRun 2 W (U \ {(40 * a₁ + 4 * i - 2, 40 * a₂ + 4 * j - 2)})
      (U \ {(40 * a₁ + 4 * i - 2, 40 * a₂ + 4 * j)}) := by
    refine col_run 2 _ _ _ (by omega) (by omega) fun t ht c hc => hG' c ?_ ?_
    · simp only [Near, body, blk, Set.mem_ofPred_eq] at hc ⊢
      omega
    · simp only [Near] at hc
      omega
  have r5 : LocalRun 2 W (U \ {(40 * a₁ + 4 * i - 2, 40 * a₂ + 4 * j)})
      (U \ {(40 * a₁ + 4 * i, 40 * a₂ + 4 * j)}) := by
    refine row_run 2 _ _ _ (by omega) (by omega) fun t ht c hc => hG' c ?_ ?_
    · simp only [Near, body, blk, Set.mem_ofPred_eq] at hc ⊢
      omega
    · simp only [Near] at hc
      omega
  rcases hz with ⟨hx, hy, hy'⟩ | ⟨hy, hx, hx'⟩
  · have r1 : LocalRun 37 W (U \ {(x, y)}) (U \ {(x, 40 * a₂ + 4 * j - 2)}) := by
      refine col_run 37 _ _ _ (by omega) (by omega) fun t ht c hc => hG' c ?_ ?_
      · simp only [Near, body, blk, Set.mem_ofPred_eq] at hc ⊢
        omega
      · simp only [Near] at hc
        omega
    have r2 : LocalRun 37 W (U \ {(x, 40 * a₂ + 4 * j - 2)})
        (U \ {(40 * a₁ + 4 * i - 2, 40 * a₂ + 4 * j - 2)}) := by
      refine row_run 37 _ _ _ (by omega) (by omega) fun t ht c hc => hG' c ?_ ?_
      · simp only [Near, body, blk, Set.mem_ofPred_eq] at hc ⊢
        omega
      · simp only [Near] at hc
        omega
    exact (((r1.append r2).append r4).append r5).mono (by omega)
  · have r1 : LocalRun 37 W (U \ {(x, y)}) (U \ {(40 * a₁ + 4 * i - 2, y)}) := by
      refine row_run 37 _ _ _ (by omega) (by omega) fun t ht c hc => hG' c ?_ ?_
      · simp only [Near, body, blk, Set.mem_ofPred_eq] at hc ⊢
        omega
      · simp only [Near] at hc
        omega
    have r2 : LocalRun 37 W (U \ {(40 * a₁ + 4 * i - 2, y)})
        (U \ {(40 * a₁ + 4 * i - 2, 40 * a₂ + 4 * j - 2)}) := by
      refine col_run 37 _ _ _ (by omega) (by omega) fun t ht c hc => hG' c ?_ ?_
      · simp only [Near, body, blk, Set.mem_ofPred_eq] at hc ⊢
        omega
      · simp only [Near] at hc
        omega
    exact (((r1.append r2).append r4).append r5).mono (by omega)

/-- The frame of two adjacent blocks. -/
theorem exists_frame {A B : Cell} (h : grid.Adj A B) : ∃ o e f : Cell, IsFr e f ∧
    (∀ c ∈ blk B, ∃ s t, 0 ≤ s ∧ s ≤ 39 ∧ 0 ≤ t ∧ t ≤ 39 ∧ c = fr o e f s t) ∧
    (∀ s t, 0 ≤ s → s ≤ 39 → 0 ≤ t → t ≤ 39 → fr o e f s t ∈ blk B ∧
      (fr o e f s t ∈ body B ↔ ¬ ((s = 0 ∨ s = 39) ∧ (t = 0 ∨ t = 39)))) ∧
    (∀ s t, -3 ≤ s → s ≤ -1 → 1 ≤ t → t ≤ 38 → fr o e f s t ∈ body A ∧ fr o e f s t ∉ spots A) ∧
    (∀ s t, -40 ≤ s → s ≤ 39 → 0 ≤ t → t ≤ 39 → fr o e f s t ∈ blk A ∪ blk B) ∧
    ∀ r, 2 ≤ r → r ≤ 37 → Deep A (fr o e f (-2) r) := by
  obtain ⟨a₁, a₂⟩ := A
  obtain ⟨b₁, b₂⟩ := B
  have H : ∃ o₁ o₂ e₁ e₂ f₁ f₂ : ℤ,
      (e₁ = 1 ∧ e₂ = 0 ∧ f₁ = 0 ∧ f₂ = 1 ∧ b₁ = a₁ + 1 ∧ b₂ = a₂ ∧ o₁ = 40 * b₁ ∧ o₂ = 40 * b₂) ∨
      (e₁ = -1 ∧ e₂ = 0 ∧ f₁ = 0 ∧ f₂ = 1 ∧ b₁ = a₁ - 1 ∧ b₂ = a₂ ∧ o₁ = 40 * b₁ + 39 ∧
        o₂ = 40 * b₂) ∨
      (e₁ = 0 ∧ e₂ = 1 ∧ f₁ = 1 ∧ f₂ = 0 ∧ b₁ = a₁ ∧ b₂ = a₂ + 1 ∧ o₁ = 40 * b₁ ∧ o₂ = 40 * b₂) ∨
      (e₁ = 0 ∧ e₂ = -1 ∧ f₁ = 1 ∧ f₂ = 0 ∧ b₁ = a₁ ∧ b₂ = a₂ - 1 ∧ o₁ = 40 * b₁ ∧
        o₂ = 40 * b₂ + 39) := by
    obtain ⟨u, hu, h⟩ := h
    have cu := mem_unit4_iff.1 hu
    rw [Prod.ext_iff] at h
    simp only [Prod.fst_add, Prod.snd_add] at h
    rcases cu with cu | cu | cu | cu
    · exact ⟨40 * b₁, 40 * b₂, 1, 0, 0, 1, by omega⟩
    · exact ⟨40 * b₁, 40 * b₂, 0, 1, 1, 0, by omega⟩
    · exact ⟨40 * b₁ + 39, 40 * b₂, -1, 0, 0, 1, by omega⟩
    · exact ⟨40 * b₁, 40 * b₂ + 39, 0, -1, 1, 0, by omega⟩
  obtain ⟨o₁, o₂, e₁, e₂, f₁, f₂, H⟩ := H
  refine ⟨(o₁, o₂), (e₁, e₂), (f₁, f₂), ⟨?_, ?_⟩, fun c hc => ?_, fun s t h1 h2 h3 h4 => ⟨?_, ?_⟩,
    fun s t h1 h2 h3 h4 => ⟨?_, ?_⟩, fun s t h1 h2 h3 h4 => ?_, fun r h1 h2 => ?_⟩
  · rw [mem_unit4_iff]
    simp only
    omega
  · simp only [Prod.ext_iff, rot90, Prod.fst_neg, Prod.snd_neg]
    omega
  · refine ⟨(c.1 - o₁) * e₁ + (c.2 - o₂) * e₂, (c.1 - o₁) * f₁ + (c.2 - o₂) * f₂, ?_⟩
    simp only [Prod.ext_iff, fr]
    simp only [blk, Set.mem_ofPred_eq] at hc
    rcases H with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · simp only [blk, fr, Set.mem_ofPred_eq]
    rcases H with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> omega
  · simp only [body, blk, fr, Set.mem_ofPred_eq]
    rcases H with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> omega
  · simp only [body, blk, fr, Set.mem_ofPred_eq]
    rcases H with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> omega
  · rintro ⟨i, j, hi, hi', hj, hj', he⟩
    have g1 := congrArg Prod.fst he
    have g2 := congrArg Prod.snd he
    simp only [fr] at g1 g2
    rcases H with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> omega
  · refine (Set.mem_union _ _ _).2 ?_
    simp only [blk, fr, Set.mem_ofPred_eq]
    rcases H with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> omega
  · simp only [Deep, fr]
    rcases H with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> omega

/-! ## Filling and emptying -/

/-- If `B` holds exactly `X`, the cell `y` can be filled next at the cost of a hole at any full spot `q` of
the thick block `A`, whatever is outside `B` and whatever spots of `A` are empty. -/
def NextFill (c : ℕ) (A B : Cell) (X : Set Cell) (y : Cell) : Prop :=
  ∀ (S : Set Cell) (q : Cell), (∀ p ∈ blk B, (p ∈ S ↔ p ∈ X)) → Thick S A → q ∈ spots A → q ∈ S →
    LocalRun c (win A B) S (insert y (S \ {q}))

/-- **The next cell depends only on `A`, `B` and the content `X` of `B`.** -/
theorem next_fill {A B : Cell} (hAB : grid.Adj A B) {X : Set Cell} (hX : (body B \ X).Nonempty) :
    ∃ y ∈ body B \ X, NextFill 130 A B X y := by
  obtain ⟨o, e, f, hf, h1, h2, h3, h4, h5⟩ := exists_frame hAB
  obtain ⟨y₀, hy₀, hyX₀⟩ := hX
  obtain ⟨s₀, t₀, a1, a2, a3, a4, rfl⟩ := h1 y₀ hy₀.1
  obtain ⟨s, t, b1, b2, b3, b4, b5, b6, hg⟩ :=
    hasGood_of_missing hf a1 a2 a3 a4 ((h2 _ _ a1 a2 a3 a4).2.1 hy₀) hyX₀
  refine ⟨fr o e f s t, ⟨(h2 _ _ b1 b2 b3 b4).2.2 b5, b6⟩, fun S q hag hT hq hqS => ?_⟩
  have hthick : ∀ c ∈ body A, c ∉ spots A → c ∈ S := fun c hc hn => by
    by_contra hs
    exact hn (hT ⟨hc, hs⟩)
  have hwin : ∀ p ∈ blk A ∪ blk B, ∀ c, Near p c → c ∈ win A B := by
    rintro p hp c ⟨c1, c2, c3, c4⟩
    exact ⟨p, hp, abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩
  obtain ⟨r, r1, r2, hr⟩ := hg S (win A B)
    (fun s t c1 c2 c3 c4 => hag _ (h2 s t c1 c2 c3 c4).1)
    (fun s t c1 c2 c3 c4 => hthick _ (h3 s t c1 c2 c3 c4).1 (h3 s t c1 c2 c3 c4).2)
    (fun s t c1 c2 c3 c4 => hwin _ (h4 s t c1 c2 c3 c4))
  have hyS : fr o e f s t ∉ S := fun h => b6 ((hag _ (h2 _ _ b1 b2 b3 b4).1).1 h)
  have hw := deep_walk (U := insert (fr o e f s t) S) (W := win A B) (h5 r r1 r2) hq
    fun c hc h => by
      refine ⟨Or.inr ?_, hwin c (Or.inl hc.1) c (by simp only [Near]; omega)⟩
      rcases h with h | h
      · exact hthick c hc h
      · rw [h]; exact hqS
  have he : insert (fr o e f s t) S \ {q} = insert (fr o e f s t) (S \ {q}) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, h'⟩
    · rintro (h | ⟨h, h'⟩)
      · exact ⟨Or.inl h, fun h' => hyS (by rw [← h, h']; exact hqS)⟩
      · exact ⟨Or.inr h, h'⟩
  rw [he] at hw
  exact (hr.append hw).mono (by omega)

/-- `y 0, ..., y (m - 1)` is a filling order for the block `B` next to `A` with first content `X`: it runs
once through the missing cells of the body, and after the first `j` of them `y j` can be filled next,
whatever has changed in the meantime outside `B` and on the spots of `A`. -/
structure IsOrder (c : ℕ) (A B : Cell) (X : Set Cell) (m : ℕ) (y : ℕ → Cell) : Prop where
  cells : ∀ p, p ∈ body B \ X ↔ ∃ j < m, p = y j
  inj : ∀ i < m, ∀ j < m, y i = y j → i = j
  next : ∀ j < m, NextFill c A B (X ∪ {p | ∃ i < j, p = y i}) (y j)

/-- **F, stronger form**, with `c` moves: every content of a block next to a thick block has a filling
order. The order is chosen before the surroundings and the holes at rest are known. -/
def FillOrdAt (c : ℕ) : Prop :=
  ∀ (A B : Cell) (X : Set Cell), grid.Adj A B → ∃ (m : ℕ) (y : ℕ → Cell), IsOrder c A B X m y

/-- **F, stronger form**. -/
def FillOrdStmt : Prop := ∃ c₀, ∀ c ≥ c₀, FillOrdAt c

theorem NextFill.mono {c c' : ℕ} {A B : Cell} {X : Set Cell} {y : Cell} (h : NextFill c A B X y)
    (hc : c ≤ c') : NextFill c' A B X y :=
  fun S q h1 h2 h3 h4 => (h S q h1 h2 h3 h4).mono hc

theorem NextFill.congr {c : ℕ} {A B : Cell} {X X' : Set Cell} {y : Cell} (h : NextFill c A B X y)
    (he : ∀ p, p ∈ X' ↔ p ∈ X) : NextFill c A B X' y :=
  fun S q h1 h2 h3 h4 => h S q (fun p hp => (h1 p hp).trans (he p)) h2 h3 h4

theorem blk_finite (b : Cell) : (blk b).Finite := by
  refine ((Set.finite_Icc (40 * b.1) (40 * b.1 + 39)).prod
    (Set.finite_Icc (40 * b.2) (40 * b.2 + 39))).subset ?_
  rintro p ⟨h1, h2, h3, h4⟩
  exact ⟨⟨h1, by omega⟩, ⟨h3, by omega⟩⟩

/-- **F, stronger form, with 130 moves.** -/
theorem fillOrdAt : FillOrdAt 130 := by
  intro A B X hAB
  have hfin : ∀ X : Set Cell, (body B \ X).Finite := fun X =>
    (blk_finite B).subset fun p hp => hp.1.1
  have key : ∀ (n : ℕ) (X : Set Cell), (body B \ X).ncard = n →
      ∃ (m : ℕ) (y : ℕ → Cell), IsOrder 130 A B X m y := by
    intro n
    induction n with
    | zero =>
      intro X h
      have h0 : body B \ X = ∅ := (Set.ncard_eq_zero (hfin X)).1 h
      refine ⟨0, fun _ => 0, ⟨fun p => ?_, fun i hi => absurd hi (Nat.not_lt_zero _),
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩⟩
      rw [h0]
      constructor
      · exact fun h => absurd h (Set.notMem_empty p)
      · rintro ⟨j, hj, -⟩
        exact absurd hj (Nat.not_lt_zero _)
    | succ n ih =>
      intro X h
      have hne : (body B \ X).Nonempty := by
        refine Set.nonempty_of_ncard_ne_zero ?_
        omega
      obtain ⟨y₀, hy₀, hn⟩ := next_fill hAB hne
      have hs : body B \ insert y₀ X = (body B \ X) \ {y₀} := by
        ext p
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff, not_or]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
        · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨h1, h2, h3⟩
      have hc : (body B \ insert y₀ X).ncard = n := by
        rw [hs, Set.ncard_sdiff_singleton_of_mem hy₀]
        omega
      obtain ⟨m, y, hy⟩ := ih _ hc
      have hym : ∀ j < m, y j ∈ body B \ insert y₀ X := fun j hj => (hy.cells _).2 ⟨j, hj, rfl⟩
      have hyne : ∀ j < m, y j ≠ y₀ := fun j hj he => (hym j hj).2 (Or.inl he)
      refine ⟨m + 1, fun j => Nat.casesOn j y₀ y, ⟨fun p => ⟨fun hp => ?_, ?_⟩, ?_, ?_⟩⟩
      · by_cases h1 : p = y₀
        · exact ⟨0, Nat.succ_pos _, h1⟩
        · obtain ⟨j, hj, he⟩ := (hy.cells p).1 ⟨hp.1, fun h2 => h2.elim h1 hp.2⟩
          exact ⟨j + 1, Nat.succ_lt_succ hj, he⟩
      · rintro ⟨j, hj, he⟩
        cases j with
        | zero => rw [show p = y₀ from he]; exact hy₀
        | succ j =>
          rw [show p = y j from he]
          have := hym j (Nat.lt_of_succ_lt_succ hj)
          exact ⟨this.1, fun h2 => this.2 (Or.inr h2)⟩
      · intro i hi j hj he
        cases i with
        | zero =>
          cases j with
          | zero => rfl
          | succ j => exact absurd he.symm (hyne j (Nat.lt_of_succ_lt_succ hj))
        | succ i =>
          cases j with
          | zero => exact absurd he (hyne i (Nat.lt_of_succ_lt_succ hi))
          | succ j =>
            exact congrArg Nat.succ
              (hy.inj i (Nat.lt_of_succ_lt_succ hi) j (Nat.lt_of_succ_lt_succ hj) he)
      · intro j hj
        cases j with
        | zero =>
          refine hn.congr fun p => ⟨?_, Or.inl⟩
          rintro (h1 | ⟨i, hi, -⟩)
          · exact h1
          · exact absurd hi (Nat.not_lt_zero _)
        | succ j =>
          refine (hy.next j (Nat.lt_of_succ_lt_succ hj)).congr fun p => ⟨?_, ?_⟩
          · rintro (h1 | ⟨i, hi, he⟩)
            · exact Or.inl (Or.inr h1)
            · cases i with
              | zero => exact Or.inl (Or.inl he)
              | succ i => exact Or.inr ⟨i, Nat.lt_of_succ_lt_succ hi, he⟩
          · rintro ((h1 | h1) | ⟨i, hi, he⟩)
            · exact Or.inr ⟨0, Nat.succ_pos _, h1⟩
            · exact Or.inl h1
            · exact Or.inr ⟨i + 1, Nat.succ_lt_succ hi, he⟩
  exact key _ X rfl

theorem IsOrder.mono {c c' : ℕ} {A B : Cell} {X : Set Cell} {m : ℕ} {y : ℕ → Cell}
    (h : IsOrder c A B X m y) (hc : c ≤ c') : IsOrder c' A B X m y :=
  ⟨h.cells, h.inj, fun j hj => (h.next j hj).mono hc⟩

/-- **F in the stronger form.** -/
theorem fillOrdStmt : FillOrdStmt := by
  refine ⟨130, fun c hc A B X hAB => ?_⟩
  obtain ⟨m, y, h⟩ := fillOrdAt A B X hAB
  exact ⟨m, y, h.mono hc⟩

/-- The stronger form gives the form of CompactDesignTwo.lean. -/
theorem fillAt_of_ord {c : ℕ} (h : FillOrdAt c) : FillAt c := by
  intro S A B q hAB hT hq hqS hne
  obtain ⟨m, y, hy⟩ := h A B S hAB
  obtain ⟨p, hp⟩ := hne
  obtain ⟨j, hj, -⟩ := (hy.cells p).1 hp
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
  refine ⟨y 0, (hy.cells _).2 ⟨0, hm, rfl⟩, hy.next 0 hm S q (fun p _ => ⟨Or.inl, ?_⟩) hT hq hqS⟩
  rintro (h1 | ⟨i, hi, -⟩)
  · exact h1
  · exact absurd hi (Nat.not_lt_zero _)

/-- **Obligation F** of the second design, exactly as named in CompactDesignTwo.lean. -/
theorem fillStmt : FillStmt := by
  obtain ⟨c₀, h⟩ := fillOrdStmt
  exact ⟨c₀, fun c hc => fillAt_of_ord (h c hc)⟩

/-- **The emptying step**, for the same order: let `B` hold `X` and `y 0, ..., y j`, let `A` be thick with a
hole at the spot `q`, and let everything else be arbitrary. Then the present shape `S` arises by a local
run from the shape with `q` filled and `y j` empty; run backwards (second case of `OpStep`), this takes the
module at `y j` out of `B` into the hole `q`. -/
theorem IsOrder.empty {c : ℕ} {A B : Cell} {X : Set Cell} {m : ℕ} {y : ℕ → Cell}
    (h : IsOrder c A B X m y) (hAB : A ≠ B) {j : ℕ} (hj : j < m) {S : Set Cell} {q : Cell}
    (hS : ∀ p ∈ blk B, (p ∈ S ↔ p ∈ X ∪ {p | ∃ i ≤ j, p = y i})) (hT : Thick S A)
    (hq : q ∈ spots A) (hqS : q ∉ S) :
    LocalRun c (win A B) (insert q (S \ {y j})) S := by
  have hyB : y j ∈ body B \ X := (h.cells _).2 ⟨j, hj, rfl⟩
  have hyS : y j ∈ S := (hS _ hyB.1.1).2 (Or.inr ⟨j, le_rfl, rfl⟩)
  have hdis : ∀ p, p ∈ blk A → p ∉ blk B := by
    rintro p ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
    exact hAB (Prod.ext (by omega) (by omega))
  have hqA : q ∈ blk A := by
    obtain ⟨i, k, h1, h2, h3, h4, rfl⟩ := hq
    simp only [blk, Set.mem_ofPred_eq]
    omega
  have g1 : ∀ p ∈ blk B, (p ∈ insert q (S \ {y j}) ↔ p ∈ X ∪ {p | ∃ i < j, p = y i}) := by
    intro p hp
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact absurd hp (hdis p (by rw [show p = q from h1]; exact hqA))
      · rcases (hS p hp).1 h1 with h3 | ⟨i, hi, h3⟩
        · exact Or.inl h3
        · refine Or.inr ⟨i, lt_of_le_of_ne hi fun h4 => h2 ?_, h3⟩
          rw [h4] at h3
          exact h3
    · rintro (h1 | ⟨i, hi, h1⟩)
      · refine Or.inr ⟨(hS p hp).2 (Or.inl h1), fun h2 => hyB.2 ?_⟩
        rw [← show p = y j from h2]
        exact h1
      · refine Or.inr ⟨(hS p hp).2 (Or.inr ⟨i, hi.le, h1⟩), fun h2 => ?_⟩
        have := h.inj i (hi.trans hj) j hj (h1.symm.trans h2)
        omega
  have g2 : Thick (insert q (S \ {y j})) A := by
    rintro p ⟨hp, hpS⟩
    refine hT ⟨hp, fun h1 => hpS (Or.inr ⟨h1, fun h2 => ?_⟩)⟩
    exact hdis p hp.1 (by rw [show p = y j from h2]; exact hyB.1.1)
  have hr := h.next j hj (insert q (S \ {y j})) q g1 g2 hq (Or.inl rfl)
  have he : insert (y j) (insert q (S \ {y j}) \ {q}) = S := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro (h1 | ⟨h1 | h1, h2⟩)
      · rw [h1]; exact hyS
      · exact absurd h1 h2
      · exact h1.1
    · intro h1
      by_cases h2 : x = y j
      · exact Or.inl h2
      · exact Or.inr ⟨Or.inr ⟨h1, h2⟩, fun h3 => hqS (h3 ▸ h1)⟩
  rwa [he] at hr

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two
