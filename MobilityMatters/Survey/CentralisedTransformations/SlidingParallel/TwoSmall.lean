module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoBirth
public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.TwoFinish

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, second design: every connected shape reaches a line

Hub task #7107, obligation **S** of the second design for `compact_skyline` (CompactDesignTwo.lean,
#7018). **Our own schedule, not the printed one** of [Michail2019Transformation] Theorem 19 (p. 32). That
squares can be moved between any two connected shapes by slides and corner rotations, connected all the
time, is known (Dumitrescu, Pach, *Pushing squares around*, Graphs and Combinatorics 22, 2006); the proof
here is another one, without a contour, and was not taken from that paper.

| source | Lean name | status |
|---|---|---|
| every connected shape of `n + 1` modules reaches a row, one module at a time, in at most `K n` moves (own) | `Small.to_row` | PROVED (no hypothesis) |
| an extra module is carried along with a move (own) | `Small.carry` | PROVED (no hypothesis) |
| obligation S as named in CompactDesignTwo.lean (own) | `smallStmt` | PROVED (no hypothesis) |
| obligation E as named in CompactDesignTwo.lean (own), with `finishStmt_of_small` of TwoFinish.lean | `finishStmt` | PROVED (no hypothesis) |
| the assembly with S, F, H and E proved (own) | `compactSkyline_of_birth_plan` | PROVED (CONDITIONAL: `BirthStmt`, `PlanStmt`) |

No row of the survey is booked. The bound is exponential in the number of modules (`2 K + n + 1` for one
more module); it is a constant for shapes of bounded size, which is all that `SmallStmt` asks for.

**Proof.** Induction on the number of modules. Take out a module `m` that leaves a connected rest `R`
(`Birth.exists_noncut`). The rest reaches a row; `m` is carried along. Let `a → b` be a move of the rest,
with support direction `d`, along `w`. Modules have no names, so if `m` stands at `b`, nothing is to be done:
`R` with `b` is the shape after the move with an extra module at `a`. Else:
1. `m` stands on the corner `a + w` of a rotation: it slides to `b`.
2. `m` is out of the way and has a neighbour other than `a`: the move is made.
3. `m` hangs on `a` alone, at `a - w`: it slides to `a - w + d`, next to `a + d`; then case 2.
4. `m` hangs on `a` alone, at `a - d`: it rotates around `a` to `a + w`. This is `b`, or the corner of case 1.
So at most two moves for each move of the rest. At the end `m` stands next to the row, and goes along it to
its end.

**Test before the proof** (evidence only; numbers in the note of the task): all shapes of at most 8 modules
are reached from the line, and `carry` holds with at most 2 moves for all shapes of at most 6 modules.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two

open MobilityMatters.Assemble.Matter.Centralised.Parallel
open MobilityMatters.Problems (unit4 rot90)

namespace Small

/-! ## Single moves -/

theorem perp_iff {d w : Cell} : w ∈ ({rot90 d, -rot90 d} : Set Cell) ↔
    (w.1 = -d.2 ∧ w.2 = d.1) ∨ (w.1 = d.2 ∧ w.2 = -d.1) := by
  change (w = rot90 d ∨ w = -rot90 d) ↔ _
  simp only [Prod.ext_iff, rot90, Prod.fst_neg, Prod.snd_neg]
  omega

/-- One module moves while the others stay connected. -/
def Mv (S S' : Set Cell) : Prop :=
  ∃ a b d, a ∈ S ∧ ConnectedShape (S \ {a}) ∧ LegalMv (S \ {a}) a b d ∧ S' = insert b (S \ {a})

/-- `T` moves, one after the other. -/
inductive MRun : ℕ → Set Cell → Set Cell → Prop
  | nil (S : Set Cell) : MRun 0 S S
  | cons {T : ℕ} {S S' G : Set Cell} : Mv S S' → MRun T S' G → MRun (T + 1) S G

theorem conn_insert {R : Set Cell} {b : Cell} (hR : ConnectedShape R)
    (h : ∃ q ∈ R, grid.Adj q b) : ConnectedShape (insert b R) := by
  rw [← Set.union_singleton]
  refine gs_connected_union hR fun c hc => ?_
  rw [show c = b from hc]
  exact h

theorem Mv.conn {S S' : Set Cell} (h : Mv S S') : ConnectedShape S' := by
  obtain ⟨a, b, d, -, hc, ⟨hd, ⟨w, hw, hb⟩, hs, -⟩, rfl⟩ := h
  refine conn_insert hc ?_
  have hwu := rv_w_unit hd hw
  rcases hb with hb | hb
  · exact ⟨b + d, hs (Or.inr ⟨⟨w, hwu, hb⟩, rfl⟩),
      (show grid.Adj b (b + d) from ⟨d, hd, rfl⟩).symm⟩
  · exact ⟨a + d, hs (Or.inl rfl), ⟨w, hwu, hb⟩⟩

theorem Mv.parRun {S S' : Set Cell} (h : Mv S S') : ParRun 1 S S' := by
  obtain ⟨a, b, d, ha, hc, hl, rfl⟩ := h
  have hloc : LocMv S Set.univ a b d := by
    refine ⟨ha, hl, Set.subset_univ _, Set.subset_univ _, fun _ _ => Set.mem_univ _,
      fun p q hp hq h1 h2 => ?_⟩
    rw [Set.inter_univ]
    exact rch_of_conn hc ⟨hp, h1.ne⟩ ⟨hq, h2.ne⟩
  refine LocalRun.parRun ⟨fun t => Nat.casesOn t S fun _ => insert b (S \ {a}), rfl, rfl,
    fun t ht => Or.inr ?_⟩
  obtain rfl : t = 0 := by omega
  exact ⟨a, b, d, hloc, rfl⟩

theorem MRun.append {T T' : ℕ} {S G H : Set Cell} (h : MRun T S G) :
    MRun T' G H → MRun (T + T') S H := by
  induction h with
  | nil S => intro h'; rwa [Nat.zero_add]
  | cons h1 _ ih =>
    intro h'
    rw [Nat.add_right_comm]
    exact MRun.cons h1 (ih h')

theorem MRun.conn {T : ℕ} {S G : Set Cell} (h : MRun T S G) :
    ConnectedShape S → ConnectedShape G := by
  induction h with
  | nil S => exact id
  | cons h1 _ ih => exact fun _ => ih h1.conn

theorem MRun.parRun {T : ℕ} {S G : Set Cell} (h : MRun T S G) : ParRun T S G := by
  induction h with
  | nil S => exact ParRun.nil S
  | @cons T S S' G h1 _ ih =>
    rw [Nat.add_comm]
    exact h1.parRun.append ih

theorem legal_slide {R : Set Cell} {p v d : Cell} (hd : d ∈ unit4)
    (hv : v ∈ ({rot90 d, -rot90 d} : Set Cell)) (h1 : p ∉ R) (h2 : p + v ∉ R) (h3 : p + d ∈ R)
    (h4 : p + v + d ∈ R) : LegalMv R p (p + v) d := by
  refine ⟨hd, ⟨v, hv, Or.inl rfl⟩, ?_, Set.disjoint_left.2 ?_⟩
  · rintro c (hc | ⟨-, hc⟩)
    · rw [hc]; exact h3
    · rw [hc]; exact h4
  · rintro c (hc | hc | ⟨hn, -⟩) hc'
    · exact h1 (by rw [← hc]; exact hc')
    · exact h2 (by rw [← hc]; exact hc')
    · exact hn ⟨v, rv_w_unit hd hv, rfl⟩

theorem legal_rot {R : Set Cell} {p v d : Cell} (hd : d ∈ unit4)
    (hv : v ∈ ({rot90 d, -rot90 d} : Set Cell)) (h1 : p ∉ R) (h2 : p + v ∉ R)
    (h3 : p + d + v ∉ R) (h4 : p + d ∈ R) : LegalMv R p (p + d + v) d := by
  refine ⟨hd, ⟨v, hv, Or.inr rfl⟩, ?_, Set.disjoint_left.2 ?_⟩
  · rintro c (hc | ⟨hn, -⟩)
    · rw [hc]; exact h4
    · exact absurd hn (not_adj_rot hd hv)
  · rintro c (hc | hc | ⟨-, hc⟩) hc'
    · exact h1 (by rw [← hc]; exact hc')
    · exact h3 (by rw [← hc]; exact hc')
    · refine h2 ?_
      rw [show p + v = p + d + v - d by abel, ← hc]
      exact hc'

/-! ## An extra module is carried along -/

/-- **Carrying.** A move of a connected shape `R` can be made with an extra module `m` attached to `R`, in at
most two moves; the extra module may stand elsewhere afterwards. -/
theorem carry {R R' : Set Cell} (hR : ConnectedShape R) (h : Mv R R') {m : Cell} (hm : m ∉ R)
    (hq : ∃ q ∈ R, grid.Adj q m) :
    ∃ (T : ℕ) (m' : Cell), T ≤ 2 ∧ m' ∉ R' ∧ (∃ q ∈ R', grid.Adj q m') ∧
      MRun T (insert m R) (insert m' R') := by
  obtain ⟨a, b, d, ha, hc, hl, rfl⟩ := h
  have hba : b ≠ a := hl.ne
  obtain ⟨hd, ⟨w, hw, hb⟩, hs, hf⟩ := hl
  have pw := perp_iff.1 hw
  have cd := mem_unit4_iff.1 hd
  have hwu := rv_w_unit hd hw
  have hwn : -w ∈ unit4 := neg_unit4 hwu
  have had : a + d ∈ R \ {a} := hs (Or.inl rfl)
  have hbR : b ∉ R := fun h => Set.disjoint_left.1 hf (Or.inr (Or.inl rfl)) ⟨h, hba⟩
  -- coordinates of an equation between cells
  have co : ∀ {c c' : Cell}, c = c' → c.1 = c'.1 ∧ c.2 = c'.2 := fun h =>
    ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  -- the extra module at `b` is the same as an extra module at `a` after the move
  have s1 : a ∉ insert b (R \ {a}) := by
    rintro (h | h)
    · exact hba h.symm
    · exact h.2 rfl
  have s2 : ∃ q ∈ insert b (R \ {a}), grid.Adj q a :=
    ⟨a + d, Or.inr had, (show grid.Adj a (a + d) from ⟨d, hd, rfl⟩).symm⟩
  have s3 : insert b R = insert a (insert b (R \ {a})) := by
    ext x
    by_cases h : x = a
    · simp [h, ha]
    · simp [h]
  -- the extra module moves
  have walk : ∀ p p' d', p ∉ R → LegalMv R p p' d' → Mv (insert p R) (insert p' R) := by
    intro p p' d' hp hl
    have e := insert_diff_self hp
    exact ⟨p, p', d', Or.inl rfl, by rw [e]; exact hR, by rw [e]; exact hl, by rw [e]⟩
  -- the move itself, if the extra module is out of the way and not only next to `a`
  have direct : ∀ p, p ∉ R → p ∉ mvSwept a b d → (∃ q ∈ R \ {a}, grid.Adj q p) →
      p ∉ insert b (R \ {a}) ∧ (∃ q ∈ insert b (R \ {a}), grid.Adj q p) ∧
        Mv (insert p R) (insert p (insert b (R \ {a}))) := by
    intro p hp hsw hq
    have e : insert p R \ {a} = insert p (R \ {a}) := insert_diff_comm' hp ha
    refine ⟨?_, ?_, a, b, d, Or.inr ha, ?_, ?_, ?_⟩
    · rintro (h | h)
      · exact hsw (Or.inr (Or.inl h))
      · exact hp h.1
    · obtain ⟨q, h1, h2⟩ := hq
      exact ⟨q, Or.inr h1, h2⟩
    · rw [e]; exact conn_insert hc hq
    · rw [e]
      refine ⟨hd, ⟨w, hw, hb⟩, fun c hc => Or.inr (hs hc), Set.disjoint_left.2 ?_⟩
      rintro c h1 (h2 | h2)
      · exact hsw (by rw [← show c = p from h2]; exact h1)
      · exact Set.disjoint_left.1 hf h1 h2
    · rw [e]; exact Set.insert_comm _ _ _
  -- from the corner of a rotation to its end
  have corner : b = a + d + w → a + w ∉ R → Mv (insert (a + w) R) (insert b R) := by
    intro e h
    have e1 : a + w + d = b := by rw [e]; abel
    refine walk _ _ (-w) h ?_
    rw [← e1]
    refine legal_slide hwn (perp_iff.2 ?_) h (by rw [e1]; exact hbR) ?_ ?_
    · simp only [Prod.fst_neg, Prod.snd_neg]; omega
    · rw [show a + w + -w = a by abel]; exact ha
    · rw [show a + w + d + -w = a + d by abel]; exact had.1
  by_cases h1 : m = b
  · exact ⟨0, a, by omega, s1, s2, by rw [h1, s3]; exact MRun.nil _⟩
  by_cases h2 : m ∈ mvSwept a b d
  · rcases h2 with h | h | ⟨hn, h⟩
    · exact absurd (by rw [h]; exact ha) hm
    · exact absurd h h1
    · rcases hb with hb | hb
      · exact absurd ⟨w, hwu, hb⟩ hn
      · have e : m = a + w := by rw [h, hb]; abel
        refine ⟨1, a, by omega, s1, s2, ?_⟩
        rw [← s3, e]
        exact MRun.cons (corner hb (by rw [← e]; exact hm)) (MRun.nil _)
  by_cases h3 : ∃ q ∈ R \ {a}, grid.Adj q m
  · obtain ⟨g1, g2, g3⟩ := direct m hm h2 h3
    exact ⟨1, m, by omega, g1, g2, MRun.cons g3 (MRun.nil _)⟩
  have hno : ∀ q, grid.Adj q m → q ≠ a → q ∉ R := fun q g1 g2 g3 => h3 ⟨q, ⟨g3, g2⟩, g1⟩
  obtain ⟨q, hqR, hqm⟩ := hq
  have hqa : q = a := by
    by_contra h
    exact hno q hqm h hqR
  rw [hqa] at hqm
  obtain ⟨u, hu, hmu⟩ := hqm
  have cu := mem_unit4_iff.1 hu
  have hcas : u = d ∨ u = -w ∨ u = w ∨ u = -d := by
    simp only [Prod.ext_iff, Prod.fst_neg, Prod.snd_neg]; omega
  rcases hcas with e | e | e | e <;> rw [e] at hmu
  · exact absurd (by rw [hmu]; exact had.1) hm
  · -- `m = a - w`
    have hp : m + d ∉ R := by
      refine hno _ (show grid.Adj m (m + d) from ⟨d, hd, rfl⟩).symm fun h => ?_
      have := co h
      rw [hmu] at this
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at this
      omega
    have g : Mv (insert m R) (insert (m + d) R) := by
      refine walk _ _ w hm (legal_slide hwu (perp_iff.2 ?_) hm hp ?_ ?_)
      · omega
      · rw [hmu, show a + -w + w = a by abel]; exact ha
      · rw [hmu, show a + -w + d + w = a + d by abel]; exact had.1
    obtain ⟨g1, g2, g3⟩ := direct (m + d) hp (by
      have hm' := co hmu
      have hb' := hb.imp co co
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at hm' hb'
      rintro (h | h | ⟨-, h⟩) <;> have h' := co h <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at h' <;> omega)
      ⟨a + d, had, ⟨-w, hwn, by rw [hmu]; abel⟩⟩
    exact ⟨2, m + d, by omega, g1, g2, MRun.cons g (MRun.cons g3 (MRun.nil _))⟩
  · -- `m = a + w`: excluded
    rcases hb with hb | hb
    · exact absurd (hmu.trans hb.symm) h1
    · refine absurd (Or.inr (Or.inr ⟨?_, ?_⟩)) h2
      · rw [hb]; exact not_adj_rot hd hw
      · rw [hmu, hb]; abel
  · -- `m = a - d`
    have hcR : a + w ∉ R := by
      rcases hb with hb | hb
      · rw [← hb]; exact hbR
      · intro h
        refine Set.disjoint_left.1 hf (Or.inr (Or.inr ⟨?_, ?_⟩)) ⟨h, fun h' => ?_⟩
        · rw [hb]; exact not_adj_rot hd hw
        · rw [hb]; abel
        · have := co (show a + w = a from h')
          simp only [Prod.fst_add, Prod.snd_add] at this
          omega
    have hp : m + w ∉ R := by
      refine hno _ (show grid.Adj m (m + w) from ⟨w, hwu, rfl⟩).symm fun h => ?_
      have := co h
      rw [hmu] at this
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at this
      omega
    have e2 : m + d = a := by rw [hmu]; abel
    have g : Mv (insert m R) (insert (a + w) R) := by
      have := legal_rot (R := R) hd hw hm hp (by rw [e2]; exact hcR) (by rw [e2]; exact ha)
      rw [e2] at this
      exact walk _ _ d hm this
    rcases hb with hb | hb
    · refine ⟨1, a, by omega, s1, s2, ?_⟩
      rw [← s3, hb]
      exact MRun.cons g (MRun.nil _)
    · refine ⟨2, a, by omega, s1, s2, ?_⟩
      rw [← s3]
      exact MRun.cons g (MRun.cons (corner hb hcR) (MRun.nil _))

/-- An extra module is carried along a whole run. -/
theorem carry_run {T : ℕ} {R G : Set Cell} (h : MRun T R G) : ConnectedShape R → ∀ m : Cell,
    m ∉ R → (∃ q ∈ R, grid.Adj q m) → ∃ (T' : ℕ) (m' : Cell), T' ≤ 2 * T ∧ m' ∉ G ∧
      (∃ q ∈ G, grid.Adj q m') ∧ MRun T' (insert m R) (insert m' G) := by
  induction h with
  | nil S => exact fun _ m h1 h2 => ⟨0, m, by omega, h1, h2, MRun.nil _⟩
  | cons h1 _ ih =>
    intro hR m hm hq
    obtain ⟨T₁, m₁, t1, a1, a2, a3⟩ := carry hR h1 hm hq
    obtain ⟨T₂, m₂, t2, b1, b2, b3⟩ := ih h1.conn m₁ a1 a2
    exact ⟨T₁ + T₂, m₂, by omega, b1, b2, a3.append b3⟩

/-! ## To a row -/

/-- The row of `n + 1` cells from `(x, y)` to the right. -/
def row (x y : ℤ) (n : ℕ) : Set Cell := {p | p.2 = y ∧ x ≤ p.1 ∧ p.1 ≤ x + n}

/-- An extra module above or below a row goes to its right end. -/
theorem walk_end {x y : ℤ} {n : ℕ} (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (hc : ConnectedShape (row x y n))
    (k : ℕ) : ∀ s : ℤ, x ≤ s → s + k = x + n →
      MRun (k + 1) (insert (s, y + σ) (row x y n)) (row x y (n + 1)) := by
  have hnot : ∀ s t : ℤ, t ≠ y → ((s, t) : Cell) ∉ row x y n := fun s t h h' => h h'.1
  have hd : ((0, -σ) : Cell) ∈ unit4 := by
    rw [mem_unit4_iff]
    rcases hσ with h | h <;> simp [h]
  have hv : ((1, 0) : Cell) ∈ ({rot90 (0, -σ), -rot90 (0, -σ)} : Set Cell) := by
    rw [perp_iff]
    rcases hσ with h | h <;> simp [h]
  have e1 : ∀ s : ℤ, ((s, y + σ) : Cell) + (1, 0) = (s + 1, y + σ) := fun s =>
    Prod.ext rfl (by simp)
  have e2 : ∀ s : ℤ, ((s, y + σ) : Cell) + (0, -σ) = (s, y) := fun s =>
    Prod.ext (by simp) (by simp)
  have e3 : ∀ s : ℤ, ((s, y) : Cell) + (1, 0) = (s + 1, y) := fun s => Prod.ext rfl (by simp)
  induction k with
  | zero =>
    intro s h1 h2
    push_cast at h2
    have e := insert_diff_self (hnot s (y + σ) (by omega))
    have hl := legal_rot (R := row x y n) (p := (s, y + σ)) hd hv (hnot _ _ (by omega))
      (by rw [e1]; exact hnot _ _ (by omega))
      (by
        rw [e2, e3]
        rintro ⟨-, -, h⟩
        simp only at h
        omega)
      (by rw [e2]; exact ⟨rfl, h1, by simp only; omega⟩)
    rw [e2, e3] at hl
    refine MRun.cons ⟨(s, y + σ), (s + 1, y), (0, -σ), Or.inl rfl, by rw [e]; exact hc,
      by rw [e]; exact hl, ?_⟩ (MRun.nil _)
    rw [e]
    ext ⟨p, q⟩
    constructor
    · rintro ⟨h3, h4, h5⟩
      simp only at h3 h4 h5
      push_cast at h5
      by_cases h6 : p = s + 1
      · exact Or.inl (by rw [h3, h6])
      · exact Or.inr ⟨h3, h4, by simp only; omega⟩
    · rintro (h3 | ⟨h3, h4, h5⟩)
      · have := Prod.mk.inj h3
        exact ⟨this.2, by simp only; omega, by simp only; push_cast; omega⟩
      · simp only at h3 h4 h5
        exact ⟨h3, h4, by simp only; push_cast; omega⟩
  | succ k ih =>
    intro s h1 h2
    push_cast at h2
    have e := insert_diff_self (hnot s (y + σ) (by omega))
    have hl := legal_slide (R := row x y n) (p := (s, y + σ)) hd hv (hnot _ _ (by omega))
      (by rw [e1]; exact hnot _ _ (by omega))
      (by rw [e2]; exact ⟨rfl, h1, by simp only; omega⟩)
      (by rw [e1, e2]; exact ⟨rfl, by simp only; omega, by simp only; omega⟩)
    rw [e1] at hl
    exact MRun.cons ⟨(s, y + σ), (s + 1, y + σ), (0, -σ), Or.inl rfl, by rw [e]; exact hc,
      by rw [e]; exact hl, by rw [e]⟩ (ih (s + 1) (by omega) (by omega))

/-- **Every connected shape of `n + 1` modules reaches a row**, one module at a time, in a number of moves
that depends on `n` only. -/
theorem to_row (n : ℕ) : ∃ K : ℕ, ∀ S : Set Cell, ConnectedShape S → S.Finite → S.ncard = n + 1 →
    ∃ (T : ℕ) (x y : ℤ), MRun T S (row x y n) ∧ T ≤ K := by
  induction n with
  | zero =>
    refine ⟨0, fun S _ _ hn => ?_⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := Set.ncard_eq_one.1 hn
    refine ⟨0, x, y, ?_, le_rfl⟩
    have e : row x y 0 = {((x, y) : Cell)} := by
      ext ⟨p, q⟩
      constructor
      · rintro ⟨h1, h2, h3⟩
        simp only at h1 h2 h3
        push_cast at h3
        exact Prod.ext (by simp only; omega) h1
      · intro h
        have := Prod.mk.inj h
        exact ⟨this.2, by simp only; omega, by simp only; push_cast; omega⟩
    rw [e]
    exact MRun.nil _
  | succ n ih =>
    obtain ⟨K, ih⟩ := ih
    refine ⟨2 * K + (n + 1), fun S hS hf hn => ?_⟩
    obtain ⟨m, hm, hc⟩ := Birth.exists_noncut hS hf (by omega)
    have hn' : (S \ {m}).ncard = n + 1 := by
      rw [Set.ncard_sdiff_singleton_of_mem hm]
      omega
    have hat : ∃ q ∈ S \ {m}, grid.Adj q m := by
      obtain ⟨⟨v, hv⟩⟩ := (show (inducedGrid (S \ {m})).Connected from hc).nonempty
      rcases Birth.rch_or (rch_of_conn hS hm hv.1) with h | ⟨b, h1, h2, -⟩
      · exact absurd h hv.2
      · exact ⟨b, ⟨h1, h2.ne'⟩, h2.symm⟩
    have hSm : insert m (S \ {m}) = S := by
      ext x
      by_cases h : x = m
      · simp [h, hm]
      · simp [h]
    obtain ⟨T, x, y, hr, hT⟩ := ih _ hc (hf.subset fun p hp => hp.1) hn'
    obtain ⟨T', ⟨p, q⟩, t1, a1, ⟨⟨s, t⟩, ⟨b1, b2, b3⟩, b4⟩, a3⟩ :=
      carry_run hr hc m (fun h => h.2 rfl) hat
    rw [hSm] at a3
    simp only at b1 b2 b3
    subst b1
    have hrow := hr.conn hc
    obtain ⟨⟨u₁, u₂⟩, hu, he⟩ := b4
    have cu := mem_unit4_iff.1 hu
    simp only at cu
    have he1 : p = s + u₁ := congrArg Prod.fst he
    have he2 : q = t + u₂ := congrArg Prod.snd he
    have side : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → u₁ = 0 → u₂ = σ →
        ∃ (T : ℕ) (x y : ℤ), MRun T S (row x y (n + 1)) ∧ T ≤ 2 * K + (n + 1) := by
      intro σ hσ h1 h2
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x + n - s by omega)
      have hw := walk_end σ hσ hrow k s b2 (by omega)
      have e : ((p, q) : Cell) = (s, t + σ) := by rw [he1, he2, h1, h2, add_zero]
      rw [e] at a3
      exact ⟨T' + (k + 1), x, t, a3.append hw, by omega⟩
    rcases cu with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨T', x, t, ?_, by omega⟩
      have hs : s = x + n := by
        by_contra h
        exact a1 ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩
      have e : row x t (n + 1) = insert (p, q) (row x t n) := by
        ext ⟨c, c'⟩
        constructor
        · rintro ⟨g1, g2, g3⟩
          simp only at g1 g2 g3
          push_cast at g3
          by_cases g4 : c = p
          · exact Or.inl (Prod.ext g4 (by simp only; omega))
          · exact Or.inr ⟨g1, g2, by simp only; omega⟩
        · rintro (g | ⟨g1, g2, g3⟩)
          · have := Prod.mk.inj g
            exact ⟨by simp only; omega, by simp only; omega, by simp only; push_cast; omega⟩
          · simp only at g1 g2 g3
            exact ⟨g1, g2, by simp only; push_cast; omega⟩
      rw [e]
      exact a3
    · exact side 1 (Or.inl rfl) h1 h2
    · refine ⟨T', x - 1, t, ?_, by omega⟩
      have hs : s = x := by
        by_contra h
        exact a1 ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩
      have e : row (x - 1) t (n + 1) = insert (p, q) (row x t n) := by
        ext ⟨c, c'⟩
        constructor
        · rintro ⟨g1, g2, g3⟩
          simp only at g1 g2 g3
          push_cast at g3
          by_cases g4 : c = p
          · exact Or.inl (Prod.ext g4 (by simp only; omega))
          · exact Or.inr ⟨g1, by simp only; omega, by simp only; omega⟩
        · rintro (g | ⟨g1, g2, g3⟩)
          · have := Prod.mk.inj g
            exact ⟨by simp only; omega, by simp only; omega, by simp only; push_cast; omega⟩
          · simp only at g1 g2 g3
            exact ⟨g1, by simp only; omega, by simp only; push_cast; omega⟩
      rw [e]
      exact a3
    · exact side (-1) (Or.inr rfl) h1 h2

/-- A row is a skyline. -/
theorem row_skyline (x y : ℤ) (n : ℕ) : Skyline (row x y n) := by
  refine ⟨y, x, n + 1, fun _ => 1, Nat.succ_pos n, fun _ _ _ => Nat.one_pos, ?_⟩
  ext ⟨p, q⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    refine ⟨h2, ?_, ?_, ?_⟩ <;> simp only <;> push_cast <;> omega
  · rintro ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    push_cast at h2 h4
    exact ⟨by simp only; omega, h1, by simp only; omega⟩

end Small

/-! ## The obligations -/

/-- **Obligation S** of the second design, exactly as named in CompactDesignTwo.lean. -/
theorem smallStmt : SmallStmt := by
  intro N
  choose f hf using Small.to_row
  refine ⟨∑ i ∈ Finset.range N, f i, fun F hF hfin hN => ?_⟩
  have h0 : F.ncard ≠ 0 := by
    intro h
    obtain ⟨⟨v, hv⟩⟩ := (show (inducedGrid F).Connected from hF).nonempty
    rw [(Set.ncard_eq_zero hfin).1 h] at hv
    exact hv
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
  obtain ⟨T, x, y, hr, hT⟩ := hf n F hF hfin hn
  obtain ⟨⟨z, hz⟩, -⟩ := parRun_good hr.parRun hF hfin
  refine ⟨z, T, _, hz, Small.row_skyline x y n, hT.trans ?_⟩
  exact Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (by omega))

/-- **Obligation E** of the second design, exactly as named in CompactDesignTwo.lean (hub task #7108). -/
theorem finishStmt : FinishStmt := finishStmt_of_small smallStmt

/-- The assembly of the second design with S, F, H and E proved: birth and plan are left. -/
theorem compactSkyline_of_birth_plan (hB : BirthStmt) (hP : PlanStmt) : CompactSkyline :=
  compactSkyline_of_blocks' hB smallStmt hP

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign.Two
