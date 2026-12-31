module

public import MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTRules

@[expose] public section

/-!
# Infinite grid, round robin: the shrink phase of `A_ST`

Source: [Cicerone2025Gathering] Task 2 p.20 and its time bound p.23 (`O(n + m)` epochs).
Subtask of #1161.  While the occupied set is `Shrinkable`, the only moves of `astT` are inward
steps from an extreme column or row of a shrinkable direction, so `mbr` never grows; within two
epochs (`2k` rounds) a side empties (first epoch: the corners empty, nobody enters a corner;
second epoch: the side empties, nobody enters it), so width + height drops by one.  Width and
height are at most `n` (the largest `L¹` distance), so a table configuration is reached within
`4 n k` rounds.

Proof outline (all for both outcomes of a move: the robot's old node is left empty or keeps a
tower, since the argument follows robots, not nodes):
* `TBox c xl xr yl yr`: `[xl, xr] × [yl, yr]` is the smallest box (`mbr`) of the robots;
  `spanX_iff`, `shr_iff`: spans and `Shrinkable` in terms of the box.
* `rel_char`: on a shrinkable set every move of `Rel` is a `Symz ShrinkBase` move (the end moves
  and the table entries live on sets that are not shrinkable, `endRel_close`, `tab_box`), i.e. an
  inward unit step from an extreme column (row) of a shrinkable direction; `rel_exists`: such a
  robot has a move, so it cannot stay (`move_char`).
* `step_box`: one round keeps the robots in the box and lowers width + height by at most one.
* `corner_free`, `left_col`, `bottom_row`: with a constant box, no robot enters a corner, so after
  one epoch the corners are empty; after a second epoch the left column (bottom row) is empty,
  a contradiction (`shr_drop`).
* `shr_phase`: induction on width + height; the first non-shrinkable box has a span `2`.

| Source | Lean name | Status |
| --- | --- | --- |
| Task 2 p.20, time p.23 | `shrink_reach` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTShrink

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTRun
open MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTEnd
open MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTRules

/-! ## Helpers: the bounding box -/

/-- `[xl, xr] × [yl, yr]` is the smallest box containing the robots. -/
def TBox {k : ℕ} (c : Fin k → ℤ × ℤ) (xl xr yl yr : ℤ) : Prop :=
  (∀ j, xl ≤ (c j).1 ∧ (c j).1 ≤ xr ∧ yl ≤ (c j).2 ∧ (c j).2 ≤ yr) ∧
    (∃ j, (c j).1 = xl) ∧ (∃ j, (c j).1 = xr) ∧ (∃ j, (c j).2 = yl) ∧ (∃ j, (c j).2 = yr)

/-- The width of the box may shrink (`XShr` in terms of the box). -/
def XAr (xl xr yl yr : ℤ) : Prop := xl + 3 ≤ xr ∨ (xl + 2 ≤ xr ∧ yl + 2 ≤ yr)

/-- The height of the box may shrink (`YShr` in terms of the box). -/
def YAr (xl xr yl yr : ℤ) : Prop := yl + 3 ≤ yr ∨ (yl + 2 ≤ yr ∧ xl + 2 ≤ xr)

/-- A corner of the box. -/
def Corner (xl xr yl yr : ℤ) (z : ℤ × ℤ) : Prop := (z.1 = xl ∨ z.1 = xr) ∧ (z.2 = yl ∨ z.2 = yr)

/-- For a nonempty configuration `c`, some box `[xl, xr] × [yl, yr]` is a `TBox` for `c`: every robot lies in it and each side is attained by some robot, namely the robots attaining the minimum and maximum first and second coordinates. -/
theorem tbox_exists {k : ℕ} (hk : 0 < k) (c : Fin k → ℤ × ℤ) :
    ∃ xl xr yl yr, TBox c xl xr yl yr := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ (fun j => (c j).1) hne
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun j => (c j).1) hne
  obtain ⟨d, -, hd⟩ := Finset.exists_min_image Finset.univ (fun j => (c j).2) hne
  obtain ⟨e, -, he⟩ := Finset.exists_max_image Finset.univ (fun j => (c j).2) hne
  exact ⟨(c a).1, (c b).1, (c d).2, (c e).2,
    fun j => ⟨ha j (Finset.mem_univ _), hb j (Finset.mem_univ _), hd j (Finset.mem_univ _),
      he j (Finset.mem_univ _)⟩, ⟨a, rfl⟩, ⟨b, rfl⟩, ⟨d, rfl⟩, ⟨e, rfl⟩⟩

/-- If `h : TBox c xl xr yl yr`, then `xl ≤ xr` and `yl ≤ yr`: the robot attaining the left side `xl` also lies in the box, so its first coordinate is at most `xr` (and likewise for the bottom side). -/
theorem tbox_le {k : ℕ} {c : Fin k → ℤ × ℤ} {xl xr yl yr : ℤ} (h : TBox c xl xr yl yr) :
    xl ≤ xr ∧ yl ≤ yr := by
  obtain ⟨hb, ⟨j, -⟩, -, -, -⟩ := h
  have := hb j
  omega

/-- Given `h : TBox c xl xr yl yr`, the occupied set `occupied c` spans `n` in the first coordinate (`spanX (occupied c) n`) exactly when the box is at least `n` wide, `xl + n ≤ xr`: witnesses are provided by robots attaining the left and right sides. -/
theorem spanX_iff {k : ℕ} {c : Fin k → ℤ × ℤ} {xl xr yl yr : ℤ} (h : TBox c xl xr yl yr)
    (n : ℤ) : spanX (occupied c) n ↔ xl + n ≤ xr := by
  obtain ⟨hbox, ⟨i1, h1⟩, ⟨i2, h2⟩, -, -⟩ := h
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨i, rfl⟩ := mem_occupied.1 ha
    obtain ⟨j, rfl⟩ := mem_occupied.1 hb
    have := hbox i
    have := hbox j
    omega
  · intro hn
    exact ⟨c i1, mem_occupied.2 ⟨i1, rfl⟩, c i2, mem_occupied.2 ⟨i2, rfl⟩, by omega⟩

/-- Given `h : TBox c xl xr yl yr`, the occupied set `occupied c` spans `n` in the second coordinate (`spanY (occupied c) n`) exactly when the box is at least `n` tall, `yl + n ≤ yr`: witnesses are provided by robots attaining the bottom and top sides. -/
theorem spanY_iff {k : ℕ} {c : Fin k → ℤ × ℤ} {xl xr yl yr : ℤ} (h : TBox c xl xr yl yr)
    (n : ℤ) : spanY (occupied c) n ↔ yl + n ≤ yr := by
  obtain ⟨hbox, -, -, ⟨i1, h1⟩, ⟨i2, h2⟩⟩ := h
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨i, rfl⟩ := mem_occupied.1 ha
    obtain ⟨j, rfl⟩ := mem_occupied.1 hb
    have := hbox i
    have := hbox j
    omega
  · intro hn
    exact ⟨c i1, mem_occupied.2 ⟨i1, rfl⟩, c i2, mem_occupied.2 ⟨i2, rfl⟩, by omega⟩

/-- Given `h : TBox c xl xr yl yr`, the occupied set `occupied c` is horizontally shrinkable (`XShr (occupied c)`) exactly when the box satisfies `XAr xl xr yl yr`, i.e. `xl + 3 ≤ xr`, or both `xl + 2 ≤ xr` and `yl + 2 ≤ yr`. -/
theorem xshr_iff {k : ℕ} {c : Fin k → ℤ × ℤ} {xl xr yl yr : ℤ} (h : TBox c xl xr yl yr) :
    XShr (occupied c) ↔ XAr xl xr yl yr := by
  simp only [XShr, XAr, spanX_iff h, spanY_iff h]

/-- Given `h : TBox c xl xr yl yr`, the occupied set `occupied c` is vertically shrinkable (`YShr (occupied c)`) exactly when the box satisfies `YAr xl xr yl yr`, i.e. `yl + 3 ≤ yr`, or both `yl + 2 ≤ yr` and `xl + 2 ≤ xr`. -/
theorem yshr_iff {k : ℕ} {c : Fin k → ℤ × ℤ} {xl xr yl yr : ℤ} (h : TBox c xl xr yl yr) :
    YShr (occupied c) ↔ YAr xl xr yl yr := by
  simp only [YShr, YAr, spanX_iff h, spanY_iff h]

/-- Given `h : TBox c xl xr yl yr`, the occupied set `occupied c` is `Shrinkable` exactly when the box satisfies `XAr xl xr yl yr ∨ YAr xl xr yl yr`, i.e. it is shrinkable horizontally or vertically. -/
theorem shr_iff {k : ℕ} {c : Fin k → ℤ × ℤ} {xl xr yl yr : ℤ} (h : TBox c xl xr yl yr) :
    Shrinkable (occupied c) ↔ XAr xl xr yl yr ∨ YAr xl xr yl yr := by
  simp only [Shrinkable, xshr_iff h, yshr_iff h]

/-- Given `h : TBox c xl xr yl yr`, if the box satisfies neither `XAr xl xr yl yr` nor `YAr xl xr yl yr` (`hS`) and at least one side is at least `2` (`h2 : xl + 2 ≤ xr ∨ yl + 2 ≤ yr`), then `occupied c` is a `TableClass` set: not `Shrinkable`, and with a span of `2` in some direction. -/
theorem tableClass_of {k : ℕ} {c : Fin k → ℤ × ℤ} {xl xr yl yr : ℤ} (h : TBox c xl xr yl yr)
    (hS : ¬ (XAr xl xr yl yr ∨ YAr xl xr yl yr)) (h2 : xl + 2 ≤ xr ∨ yl + 2 ≤ yr) :
    TableClass (occupied c) := by
  refine ⟨fun h' => hS ((shr_iff h).1 h'), ?_⟩
  rw [spanX_iff h, spanY_iff h]
  rcases h2 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr (Or.inl h2)

/-! ## Helpers: spans under the isometries -/

/-- When `g.1 = false`, the isometry `iso g v` does not swap the coordinates, so for every finite set `S` and every `n`, `S.image (iso g v)` has first-coordinate span `n` (`spanX`) exactly when `S` does. -/
theorem spanX_image_ff (g : Bool × Bool × Bool) (hg : g.1 = false) (v : ℤ × ℤ)
    (S : Finset (ℤ × ℤ)) (n : ℤ) : spanX (S.image (iso g v)) n ↔ spanX S n := by
  obtain ⟨s, c, d⟩ := g
  cases s
  swap
  · simp at hg
  constructor
  · rintro ⟨a', ha', b', hb', h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
    cases c <;> cases d <;> simp [iso, gsym] at h <;>
      first
      | exact ⟨a, ha, b, hb, by omega⟩
      | exact ⟨b, hb, a, ha, by omega⟩
  · rintro ⟨a, ha, b, hb, h⟩
    cases c <;> cases d <;>
      first
      | exact ⟨iso _ v a, Finset.mem_image_of_mem _ ha, iso _ v b, Finset.mem_image_of_mem _ hb,
          by simp [iso, gsym]; omega⟩
      | exact ⟨iso _ v b, Finset.mem_image_of_mem _ hb, iso _ v a, Finset.mem_image_of_mem _ ha,
          by simp [iso, gsym]; omega⟩

/-- When `g.1 = false`, the isometry `iso g v` does not swap the coordinates, so for every finite set `S` and every `n`, `S.image (iso g v)` has second-coordinate span `n` (`spanY`) exactly when `S` does. -/
theorem spanY_image_ff (g : Bool × Bool × Bool) (hg : g.1 = false) (v : ℤ × ℤ)
    (S : Finset (ℤ × ℤ)) (n : ℤ) : spanY (S.image (iso g v)) n ↔ spanY S n := by
  obtain ⟨s, c, d⟩ := g
  cases s
  swap
  · simp at hg
  constructor
  · rintro ⟨a', ha', b', hb', h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
    cases c <;> cases d <;> simp [iso, gsym] at h <;>
      first
      | exact ⟨a, ha, b, hb, by omega⟩
      | exact ⟨b, hb, a, ha, by omega⟩
  · rintro ⟨a, ha, b, hb, h⟩
    cases c <;> cases d <;>
      first
      | exact ⟨iso _ v a, Finset.mem_image_of_mem _ ha, iso _ v b, Finset.mem_image_of_mem _ hb,
          by simp [iso, gsym]; omega⟩
      | exact ⟨iso _ v b, Finset.mem_image_of_mem _ hb, iso _ v a, Finset.mem_image_of_mem _ ha,
          by simp [iso, gsym]; omega⟩

/-- When `g.1 = true`, the isometry `iso g v` swaps the coordinates, so for every finite set `S` and every `n`, `S.image (iso g v)` has first-coordinate span `n` (`spanX`) exactly when `S` has second-coordinate span `n` (`spanY S n`). -/
theorem spanX_image_tt (g : Bool × Bool × Bool) (hg : g.1 = true) (v : ℤ × ℤ)
    (S : Finset (ℤ × ℤ)) (n : ℤ) : spanX (S.image (iso g v)) n ↔ spanY S n := by
  obtain ⟨s, c, d⟩ := g
  cases s
  · simp at hg
  constructor
  · rintro ⟨a', ha', b', hb', h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
    cases c <;> cases d <;> simp [iso, gsym] at h <;>
      first
      | exact ⟨a, ha, b, hb, by omega⟩
      | exact ⟨b, hb, a, ha, by omega⟩
  · rintro ⟨a, ha, b, hb, h⟩
    cases c <;> cases d <;>
      first
      | exact ⟨iso _ v a, Finset.mem_image_of_mem _ ha, iso _ v b, Finset.mem_image_of_mem _ hb,
          by simp [iso, gsym]; omega⟩
      | exact ⟨iso _ v b, Finset.mem_image_of_mem _ hb, iso _ v a, Finset.mem_image_of_mem _ ha,
          by simp [iso, gsym]; omega⟩

/-- When `g.1 = true`, the isometry `iso g v` swaps the coordinates, so for every finite set `S` and every `n`, `S.image (iso g v)` has second-coordinate span `n` (`spanY`) exactly when `S` has first-coordinate span `n` (`spanX S n`). -/
theorem spanY_image_tt (g : Bool × Bool × Bool) (hg : g.1 = true) (v : ℤ × ℤ)
    (S : Finset (ℤ × ℤ)) (n : ℤ) : spanY (S.image (iso g v)) n ↔ spanX S n := by
  obtain ⟨s, c, d⟩ := g
  cases s
  · simp at hg
  constructor
  · rintro ⟨a', ha', b', hb', h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
    cases c <;> cases d <;> simp [iso, gsym] at h <;>
      first
      | exact ⟨a, ha, b, hb, by omega⟩
      | exact ⟨b, hb, a, ha, by omega⟩
  · rintro ⟨a, ha, b, hb, h⟩
    cases c <;> cases d <;>
      first
      | exact ⟨iso _ v a, Finset.mem_image_of_mem _ ha, iso _ v b, Finset.mem_image_of_mem _ hb,
          by simp [iso, gsym]; omega⟩
      | exact ⟨iso _ v b, Finset.mem_image_of_mem _ hb, iso _ v a, Finset.mem_image_of_mem _ ha,
          by simp [iso, gsym]; omega⟩

theorem xshr_image_ff (g : Bool × Bool × Bool) (hg : g.1 = false) (v : ℤ × ℤ)
    (S : Finset (ℤ × ℤ)) : XShr (S.image (iso g v)) ↔ XShr S := by
  simp only [XShr, spanX_image_ff g hg, spanY_image_ff g hg]

theorem yshr_image_ff (g : Bool × Bool × Bool) (hg : g.1 = false) (v : ℤ × ℤ)
    (S : Finset (ℤ × ℤ)) : YShr (S.image (iso g v)) ↔ YShr S := by
  simp only [YShr, spanX_image_ff g hg, spanY_image_ff g hg]

theorem xshr_image_tt (g : Bool × Bool × Bool) (hg : g.1 = true) (v : ℤ × ℤ)
    (S : Finset (ℤ × ℤ)) : XShr (S.image (iso g v)) ↔ YShr S := by
  simp only [XShr, YShr, spanX_image_tt g hg, spanY_image_tt g hg]

theorem yshr_image_tt (g : Bool × Bool × Bool) (hg : g.1 = true) (v : ℤ × ℤ)
    (S : Finset (ℤ × ℤ)) : YShr (S.image (iso g v)) ↔ XShr S := by
  simp only [XShr, YShr, spanX_image_tt g hg, spanY_image_tt g hg]

theorem shr_image (g : Bool × Bool × Bool) (v : ℤ × ℤ) (S : Finset (ℤ × ℤ))
    (h : Shrinkable S) : Shrinkable (S.image (iso g v)) := by
  cases hg : g.1
  · unfold Shrinkable
    rw [xshr_image_ff g hg, yshr_image_ff g hg]
    exact h
  · unfold Shrinkable
    rw [xshr_image_tt g hg, yshr_image_tt g hg]
    exact Or.symm h

/-! ## Helpers: on a shrinkable set every move is a shrink move -/

theorem not_shr_box (S : Finset (ℤ × ℤ))
    (h : ∀ z ∈ S, 0 ≤ z.1 ∧ z.1 ≤ 2 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1) : ¬ Shrinkable S := by
  have hx : ∀ n : ℤ, 3 ≤ n → ¬ spanX S n := fun n hn ⟨a, ha, b, hb, hab⟩ => by
    have := h a ha
    have := h b hb
    omega
  have hy : ∀ n : ℤ, 2 ≤ n → ¬ spanY S n := fun n hn ⟨a, ha, b, hb, hab⟩ => by
    have := h a ha
    have := h b hb
    omega
  rintro ((h1 | ⟨-, h1⟩) | (h1 | ⟨h1, -⟩))
  · exact hx 3 le_rfl h1
  · exact hy 2 le_rfl h1
  · exact hy 3 (by norm_num) h1
  · exact hy 2 le_rfl h1

theorem not_shr_close {S : Finset (ℤ × ℤ)}
    (h : ∀ a ∈ S, ∀ b ∈ S, a.1 ≤ b.1 + 1 ∧ a.2 ≤ b.2 + 1) : ¬ Shrinkable S := by
  have hx : ∀ n : ℤ, 2 ≤ n → ¬ spanX S n := fun n hn ⟨a, ha, b, hb, hab⟩ => by
    have := h b hb a ha
    omega
  have hy : ∀ n : ℤ, 2 ≤ n → ¬ spanY S n := fun n hn ⟨a, ha, b, hb, hab⟩ => by
    have := h b hb a ha
    omega
  rintro ((h1 | ⟨h1, -⟩) | (h1 | ⟨h1, -⟩))
  · exact hx 3 (by norm_num) h1
  · exact hx 2 le_rfl h1
  · exact hy 3 (by norm_num) h1
  · exact hy 2 le_rfl h1

theorem tab_box : ∀ e ∈ tabEntries, ∀ z ∈ e.1, 0 ≤ z.1 ∧ z.1 ≤ 2 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 := by
  intro e he
  simp only [tabEntries, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  all_goals
    (simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq];
      norm_num)

theorem endRel_close {S : Finset (ℤ × ℤ)} {p q : ℤ × ℤ} (h : EndRel S p q) :
    ∀ a ∈ S, ∀ b ∈ S, a.1 ≤ b.1 + 1 ∧ a.2 ≤ b.2 + 1 := by
  rcases h with ⟨rfl, hA⟩ | ⟨z, rfl, h1, h2, hD⟩ | ⟨z, rfl, hD, -, -⟩
  · have e : (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1 := hA
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> exact ⟨by omega, by omega⟩
  · have e1 : (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1 := h1
    have e2 : (q.1 - z.1).natAbs + (q.2 - z.2).natAbs = 1 := h2
    obtain ⟨e3, e4⟩ := hD
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      exact ⟨by omega, by omega⟩
  · obtain ⟨e3, e4⟩ := hD
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> exact ⟨by omega, by omega⟩

theorem rel_shrinkBase {S : Finset (ℤ × ℤ)} {p q : ℤ × ℤ} (hS : Shrinkable S) (h : Rel S p q) :
    ∃ g v, ShrinkBase (S.image (iso g v)) (iso g v p) (iso g v q) := by
  rcases h with hE | ⟨g, v, hB | hB⟩
  · exact absurd hS (not_shr_close (endRel_close hE))
  · exact absurd (shr_image g v S hS) (not_shr_box _ (tab_box _ hB))
  · exact ⟨g, v, hB⟩

/-- On a shrinkable set, a move is an inward unit step from an extreme column (row) of a
shrinkable direction. -/
theorem rel_char {k : ℕ} {c : Fin k → ℤ × ℤ} {xl xr yl yr : ℤ} (hB : TBox c xl xr yl yr)
    (hS : Shrinkable (occupied c)) {p q : ℤ × ℤ} (hp : p ∈ occupied c)
    (h : Rel (occupied c) p q) :
    (q.1 = p.1 + 1 ∧ q.2 = p.2 ∧ p.1 = xl ∧ XAr xl xr yl yr) ∨
    (q.1 = p.1 - 1 ∧ q.2 = p.2 ∧ p.1 = xr ∧ XAr xl xr yl yr) ∨
    (q.1 = p.1 ∧ q.2 = p.2 + 1 ∧ p.2 = yl ∧ YAr xl xr yl yr) ∨
    (q.1 = p.1 ∧ q.2 = p.2 - 1 ∧ p.2 = yr ∧ YAr xl xr yl yr) := by
  obtain ⟨g, v, -, hq, hext, hX⟩ := rel_shrinkBase hS h
  have hq1 : (iso g v q).1 = (iso g v p).1 + 1 := by rw [hq]; simp
  have hq2 : (iso g v q).2 = (iso g v p).2 := by rw [hq]; simp
  have hB' := hB
  obtain ⟨hbox, ⟨i1, h1⟩, ⟨i2, h2⟩, ⟨i3, h3⟩, ⟨i4, h4⟩⟩ := hB'
  obtain ⟨j, rfl⟩ := mem_occupied.1 hp
  have e : ∀ i, (iso g v (c j)).1 ≤ (iso g v (c i)).1 := fun i =>
    hext _ (Finset.mem_image_of_mem _ (mem_occupied.2 ⟨i, rfl⟩))
  have e1 := e i1
  have e2 := e i2
  have e3 := e i3
  have e4 := e i4
  have hb := hbox j
  obtain ⟨s, cc, d⟩ := g
  cases s
  · have hXA : XAr xl xr yl yr := (xshr_iff hB).1 ((xshr_image_ff (false, cc, d) rfl v _).1 hX)
    cases cc <;> cases d <;> simp [iso, gsym] at hq1 hq2 e1 e2 e3 e4 <;>
      first
      | exact Or.inl ⟨by omega, by omega, by omega, hXA⟩
      | exact Or.inr (Or.inl ⟨by omega, by omega, by omega, hXA⟩)
  · have hYA : YAr xl xr yl yr := (yshr_iff hB).1 ((xshr_image_tt (true, cc, d) rfl v _).1 hX)
    cases cc <;> cases d <;> simp [iso, gsym] at hq1 hq2 e1 e2 e3 e4 <;>
      first
      | exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, hYA⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, hYA⟩))

theorem rel_of_gsym (S : Finset (ℤ × ℤ)) {p q : ℤ × ℤ} (hp : p ∈ S) (g : Bool × Bool × Bool)
    (hq : gsym g q = gsym g p + (1, 0)) (hext : ∀ z ∈ S, (gsym g p).1 ≤ (gsym g z).1)
    (hX : XShr (S.image (iso g 0))) : Rel S p q := by
  refine Or.inr ⟨g, 0, Or.inr ⟨Finset.mem_image_of_mem _ hp, ?_, ?_, hX⟩⟩
  · simp only [iso, zero_add]
    exact hq
  · intro z hz
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hz
    simp only [iso, zero_add]
    exact hext z' hz'

/-- A robot on an extreme column (row) of a shrinkable direction has a move. -/
theorem rel_exists {k : ℕ} {c : Fin k → ℤ × ℤ} {xl xr yl yr : ℤ} (hB : TBox c xl xr yl yr)
    {p : ℤ × ℤ} (hp : p ∈ occupied c)
    (h : (p.1 = xl ∧ XAr xl xr yl yr) ∨ (p.1 = xr ∧ XAr xl xr yl yr) ∨
      (p.2 = yl ∧ YAr xl xr yl yr) ∨ (p.2 = yr ∧ YAr xl xr yl yr)) :
    ∃ q, Rel (occupied c) p q := by
  have hz : ∀ z ∈ occupied c, xl ≤ z.1 ∧ z.1 ≤ xr ∧ yl ≤ z.2 ∧ z.2 ≤ yr := by
    intro z hz
    obtain ⟨i, rfl⟩ := mem_occupied.1 hz
    exact hB.1 i
  rcases h with ⟨h1, hX⟩ | ⟨h1, hX⟩ | ⟨h1, hY⟩ | ⟨h1, hY⟩
  · refine ⟨(p.1 + 1, p.2), rel_of_gsym _ hp (false, false, false) ?_ ?_
      ((xshr_image_ff (false, false, false) rfl 0 _).2 ((xshr_iff hB).2 hX))⟩
    · ext <;> simp [gsym]
    · intro z hz'
      have := hz z hz'
      simp [gsym]
      omega
  · refine ⟨(p.1 - 1, p.2), rel_of_gsym _ hp (false, true, false) ?_ ?_
      ((xshr_image_ff (false, true, false) rfl 0 _).2 ((xshr_iff hB).2 hX))⟩
    · ext
      · simp [gsym]; omega
      · simp [gsym]
    · intro z hz'
      have := hz z hz'
      simp [gsym]
      omega
  · refine ⟨(p.1, p.2 + 1), rel_of_gsym _ hp (true, false, false) ?_ ?_
      ((xshr_image_tt (true, false, false) rfl 0 _).2 ((yshr_iff hB).2 hY))⟩
    · ext <;> simp [gsym]
    · intro z hz'
      have := hz z hz'
      simp [gsym]
      omega
  · refine ⟨(p.1, p.2 - 1), rel_of_gsym _ hp (true, true, false) ?_ ?_
      ((xshr_image_tt (true, true, false) rfl 0 _).2 ((yshr_iff hB).2 hY))⟩
    · ext
      · simp [gsym]; omega
      · simp [gsym]
    · intro z hz'
      have := hz z hz'
      simp [gsym]
      omega

/-- The possible outcomes of one activation in a shrinkable box. -/
def MoveOK (xl xr yl yr : ℤ) (p q : ℤ × ℤ) : Prop :=
  (q.1 = p.1 ∧ q.2 = p.2 ∧ ¬ (p.1 = xl ∧ XAr xl xr yl yr) ∧ ¬ (p.1 = xr ∧ XAr xl xr yl yr) ∧
      ¬ (p.2 = yl ∧ YAr xl xr yl yr) ∧ ¬ (p.2 = yr ∧ YAr xl xr yl yr)) ∨
    (q.1 = p.1 + 1 ∧ q.2 = p.2 ∧ p.1 = xl ∧ XAr xl xr yl yr) ∨
    (q.1 = p.1 - 1 ∧ q.2 = p.2 ∧ p.1 = xr ∧ XAr xl xr yl yr) ∨
    (q.1 = p.1 ∧ q.2 = p.2 + 1 ∧ p.2 = yl ∧ YAr xl xr yl yr) ∨
    (q.1 = p.1 ∧ q.2 = p.2 - 1 ∧ p.2 = yr ∧ YAr xl xr yl yr)

theorem move_char {k : ℕ} {c : Fin k → ℤ × ℤ} {xl xr yl yr : ℤ} (hB : TBox c xl xr yl yr)
    (hS : XAr xl xr yl yr ∨ YAr xl xr yl yr) {p q : ℤ × ℤ} (hp : p ∈ occupied c)
    (hq : q ∈ astT (occupied c) p) : MoveOK xl xr yl yr p q := by
  rcases (mem_astT _ _ _).1 hq with hr | ⟨hn, rfl⟩
  · exact Or.inr (rel_char hB ((shr_iff hB).2 hS) hp hr)
  · exact Or.inl ⟨rfl, rfl, fun h => hn (rel_exists hB hp (Or.inl h)),
      fun h => hn (rel_exists hB hp (Or.inr (Or.inl h))),
      fun h => hn (rel_exists hB hp (Or.inr (Or.inr (Or.inl h)))),
      fun h => hn (rel_exists hB hp (Or.inr (Or.inr (Or.inr h))))⟩

/-! ## Helpers: runs -/

theorem step_ok {k : ℕ} {π : Equiv.Perm (Fin k)} {hk : 0 < k} {pos : ℕ → Fin k → ℤ × ℤ}
    (hrun : IsTRun astT pos (rrAct π hk)) {s : ℕ} {xl xr yl yr : ℤ}
    (hB : TBox (pos s) xl xr yl yr) (hS : XAr xl xr yl yr ∨ YAr xl xr yl yr) :
    MoveOK xl xr yl yr (pos s (rrAct π hk s)) (pos (s + 1) (rrAct π hk s)) :=
  move_char hB hS (mem_occupied.2 ⟨_, rfl⟩) (hrun.lands s)

/-- One round: the robots stay in the box and width + height drops by at most one. -/
theorem step_box {k : ℕ} {π : Equiv.Perm (Fin k)} {hk : 0 < k} {pos : ℕ → Fin k → ℤ × ℤ}
    (hrun : IsTRun astT pos (rrAct π hk)) {s : ℕ} {xl xr yl yr : ℤ}
    (hB : TBox (pos s) xl xr yl yr) (hS : XAr xl xr yl yr ∨ YAr xl xr yl yr) :
    ∃ a b c d, TBox (pos (s + 1)) a b c d ∧ xl ≤ a ∧ b ≤ xr ∧ yl ≤ c ∧ d ≤ yr ∧
      (xr - xl) + (yr - yl) ≤ (b - a) + (d - c) + 1 := by
  have hm := step_ok hrun hB hS
  obtain ⟨a, b, c, d, hB'⟩ := tbox_exists hk (pos (s + 1))
  obtain ⟨hbox, ⟨i1, h1⟩, ⟨i2, h2⟩, ⟨i3, h3⟩, ⟨i4, h4⟩⟩ := hB
  have hB'' := hB'
  obtain ⟨hbox', ⟨j1, g1⟩, ⟨j2, g2⟩, ⟨j3, g3⟩, ⟨j4, g4⟩⟩ := hB''
  have hin : ∀ j, xl ≤ (pos (s + 1) j).1 ∧ (pos (s + 1) j).1 ≤ xr ∧
      yl ≤ (pos (s + 1) j).2 ∧ (pos (s + 1) j).2 ≤ yr := by
    intro j
    by_cases hj : j = rrAct π hk s
    · subst hj
      have := hbox (rrAct π hk s)
      unfold MoveOK XAr YAr at hm
      omega
    · rw [hrun.stays s j hj]
      exact hbox j
  have o1 : a ≤ xl ∨ ((pos s (rrAct π hk s)).1 = xl ∧ a ≤ (pos (s + 1) (rrAct π hk s)).1) := by
    by_cases hi : i1 = rrAct π hk s
    · subst hi
      exact Or.inr ⟨h1, (hbox' _).1⟩
    · left
      have := (hbox' i1).1
      rw [hrun.stays s i1 hi] at this
      omega
  have o2 : xr ≤ b ∨ ((pos s (rrAct π hk s)).1 = xr ∧ (pos (s + 1) (rrAct π hk s)).1 ≤ b) := by
    by_cases hi : i2 = rrAct π hk s
    · subst hi
      exact Or.inr ⟨h2, (hbox' _).2.1⟩
    · left
      have := (hbox' i2).2.1
      rw [hrun.stays s i2 hi] at this
      omega
  have o3 : c ≤ yl ∨ ((pos s (rrAct π hk s)).2 = yl ∧ c ≤ (pos (s + 1) (rrAct π hk s)).2) := by
    by_cases hi : i3 = rrAct π hk s
    · subst hi
      exact Or.inr ⟨h3, (hbox' _).2.2.1⟩
    · left
      have := (hbox' i3).2.2.1
      rw [hrun.stays s i3 hi] at this
      omega
  have o4 : yr ≤ d ∨ ((pos s (rrAct π hk s)).2 = yr ∧ (pos (s + 1) (rrAct π hk s)).2 ≤ d) := by
    by_cases hi : i4 = rrAct π hk s
    · subst hi
      exact Or.inr ⟨h4, (hbox' _).2.2.2⟩
    · left
      have := (hbox' i4).2.2.2
      rw [hrun.stays s i4 hi] at this
      omega
  refine ⟨a, b, c, d, hB', ?_, ?_, ?_, ?_, ?_⟩
  · have := hin j1
    omega
  · have := hin j2
    omega
  · have := hin j3
    omega
  · have := hin j4
    omega
  · unfold MoveOK at hm
    omega

/-- With a constant box, an activated robot never ends on a corner, so a robot on a corner was
not activated since the start of the window. -/
theorem corner_free {k : ℕ} {π : Equiv.Perm (Fin k)} {hk : 0 < k} {pos : ℕ → Fin k → ℤ × ℤ}
    (hrun : IsTRun astT pos (rrAct π hk)) {t : ℕ} {xl xr yl yr : ℤ}
    (hst : ∀ i ≤ 2 * k, TBox (pos (t + i)) xl xr yl yr)
    (hS : XAr xl xr yl yr ∨ YAr xl xr yl yr) :
    ∀ i ≤ 2 * k, ∀ j, Corner xl xr yl yr (pos (t + i) j) → ∀ u < i, rrAct π hk (t + u) ≠ j := by
  intro i
  induction i with
  | zero =>
    intro _ j _ u hu
    exact absurd hu (Nat.not_lt_zero _)
  | succ i ih =>
    intro hi j hc u hu he
    have hm := step_ok hrun (hst i (by omega)) hS
    rw [show t + (i + 1) = t + i + 1 by omega] at hc
    by_cases hj : j = rrAct π hk (t + i)
    · subst hj
      unfold MoveOK XAr YAr at hm
      unfold Corner at hc
      unfold XAr YAr at hS
      omega
    · rw [hrun.stays _ _ hj] at hc
      by_cases hui : u < i
      · exact ih (by omega) j hc u hui he
      · have hu' : u = i := by omega
        rw [hu'] at he
        exact hj he.symm

/-- After one epoch the corners are empty (while the box is constant). -/
theorem no_corner {k : ℕ} {π : Equiv.Perm (Fin k)} {hk : 0 < k} {pos : ℕ → Fin k → ℤ × ℤ}
    (hrun : IsTRun astT pos (rrAct π hk)) {t : ℕ} {xl xr yl yr : ℤ}
    (hst : ∀ i ≤ 2 * k, TBox (pos (t + i)) xl xr yl yr)
    (hS : XAr xl xr yl yr ∨ YAr xl xr yl yr) (i : ℕ) (hi1 : k ≤ i) (hi2 : i ≤ 2 * k) (j : Fin k) :
    ¬ Corner xl xr yl yr (pos (t + i) j) := by
  intro hc
  obtain ⟨u, hu1, hu2, hu3⟩ := rrAct_cover' π hk t j
  exact corner_free hrun hst hS i hi2 j hc (u - t) (by omega)
    (by rw [show t + (u - t) = u by omega]; exact hu3)

/-- In the second epoch no robot enters the left column, and its robots leave it. -/
theorem left_col {k : ℕ} {π : Equiv.Perm (Fin k)} {hk : 0 < k} {pos : ℕ → Fin k → ℤ × ℤ}
    (hrun : IsTRun astT pos (rrAct π hk)) {t : ℕ} {xl xr yl yr : ℤ}
    (hst : ∀ i ≤ 2 * k, TBox (pos (t + i)) xl xr yl yr) (hX : XAr xl xr yl yr) :
    ∀ i ≤ k, ∀ j, (pos (t + k + i) j).1 = xl → ∀ u < i, rrAct π hk (t + k + u) ≠ j := by
  have hS : XAr xl xr yl yr ∨ YAr xl xr yl yr := Or.inl hX
  intro i
  induction i with
  | zero =>
    intro _ j _ u hu
    exact absurd hu (Nat.not_lt_zero _)
  | succ i ih =>
    intro hi j hc u hu he
    rw [show t + k + (i + 1) = t + k + i + 1 by omega] at hc
    by_cases hj : j = rrAct π hk (t + k + i)
    · subst hj
      have hB := hst (k + i) (by omega)
      rw [show t + (k + i) = t + k + i by omega] at hB
      have hm := step_ok hrun hB hS
      have hnc := no_corner hrun hst hS (k + i) (by omega) (by omega) (rrAct π hk (t + k + i))
      rw [show t + (k + i) = t + k + i by omega] at hnc
      unfold Corner at hnc
      unfold MoveOK XAr YAr at hm
      unfold XAr at hX
      omega
    · rw [hrun.stays _ _ hj] at hc
      by_cases hui : u < i
      · exact ih (by omega) j hc u hui he
      · have hu' : u = i := by omega
        rw [hu'] at he
        exact hj he.symm

/-- In the second epoch no robot enters the bottom row, and its robots leave it. -/
theorem bottom_row {k : ℕ} {π : Equiv.Perm (Fin k)} {hk : 0 < k} {pos : ℕ → Fin k → ℤ × ℤ}
    (hrun : IsTRun astT pos (rrAct π hk)) {t : ℕ} {xl xr yl yr : ℤ}
    (hst : ∀ i ≤ 2 * k, TBox (pos (t + i)) xl xr yl yr) (hY : YAr xl xr yl yr) :
    ∀ i ≤ k, ∀ j, (pos (t + k + i) j).2 = yl → ∀ u < i, rrAct π hk (t + k + u) ≠ j := by
  have hS : XAr xl xr yl yr ∨ YAr xl xr yl yr := Or.inr hY
  intro i
  induction i with
  | zero =>
    intro _ j _ u hu
    exact absurd hu (Nat.not_lt_zero _)
  | succ i ih =>
    intro hi j hc u hu he
    rw [show t + k + (i + 1) = t + k + i + 1 by omega] at hc
    by_cases hj : j = rrAct π hk (t + k + i)
    · subst hj
      have hB := hst (k + i) (by omega)
      rw [show t + (k + i) = t + k + i by omega] at hB
      have hm := step_ok hrun hB hS
      have hnc := no_corner hrun hst hS (k + i) (by omega) (by omega) (rrAct π hk (t + k + i))
      rw [show t + (k + i) = t + k + i by omega] at hnc
      unfold Corner at hnc
      unfold MoveOK XAr YAr at hm
      unfold YAr at hY
      omega
    · rw [hrun.stays _ _ hj] at hc
      by_cases hui : u < i
      · exact ih (by omega) j hc u hui he
      · have hu' : u = i := by omega
        rw [hu'] at he
        exact hj he.symm

/-- **Key lemma**: from a shrinkable configuration, within `2k` rounds a table configuration or a
shrinkable configuration with a smaller width + height. -/
theorem shr_drop {k : ℕ} {π : Equiv.Perm (Fin k)} {hk : 0 < k} {pos : ℕ → Fin k → ℤ × ℤ}
    (hrun : IsTRun astT pos (rrAct π hk)) {t : ℕ} {xl xr yl yr : ℤ}
    (hB : TBox (pos t) xl xr yl yr) (hS : XAr xl xr yl yr ∨ YAr xl xr yl yr) :
    ∃ t', t < t' ∧ t' ≤ t + 2 * k ∧ (TableClass (occupied (pos t')) ∨
      ∃ a b c d, TBox (pos t') a b c d ∧ (XAr a b c d ∨ YAr a b c d) ∧
        (b - a) + (d - c) < (xr - xl) + (yr - yl)) := by
  by_contra hcon
  have hst : ∀ i ≤ 2 * k, TBox (pos (t + i)) xl xr yl yr := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa using hB
    | succ i ih =>
      intro hi
      obtain ⟨a, b, c, d, hB', h1, h2, h3, h4, h5⟩ := step_box hrun (ih (by omega)) hS
      rw [show t + (i + 1) = t + i + 1 by omega]
      by_cases he : a = xl ∧ b = xr ∧ c = yl ∧ d = yr
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        exact hB'
      · exfalso
        apply hcon
        have hle := tbox_le hB'
        refine ⟨t + i + 1, by omega, by omega, ?_⟩
        by_cases hS' : XAr a b c d ∨ YAr a b c d
        · exact Or.inr ⟨a, b, c, d, hB', hS', by omega⟩
        · refine Or.inl (tableClass_of hB' hS' ?_)
          unfold XAr YAr at hS hS'
          omega
  rcases hS with hX | hY
  · obtain ⟨j, hj⟩ := (hst (2 * k) le_rfl).2.1
    rw [show t + 2 * k = t + k + k by omega] at hj
    obtain ⟨u, hu1, hu2, hu3⟩ := rrAct_cover' π hk (t + k) j
    exact left_col hrun hst hX k le_rfl j hj (u - (t + k)) (by omega)
      (by rw [show t + k + (u - (t + k)) = u by omega]; exact hu3)
  · obtain ⟨j, hj⟩ := (hst (2 * k) le_rfl).2.2.2.1
    rw [show t + 2 * k = t + k + k by omega] at hj
    obtain ⟨u, hu1, hu2, hu3⟩ := rrAct_cover' π hk (t + k) j
    exact bottom_row hrun hst hY k le_rfl j hj (u - (t + k)) (by omega)
      (by rw [show t + k + (u - (t + k)) = u by omega]; exact hu3)

/-- Induction on width + height. -/
theorem shr_phase {k : ℕ} {π : Equiv.Perm (Fin k)} {hk : 0 < k} {pos : ℕ → Fin k → ℤ × ℤ}
    (hrun : IsTRun astT pos (rrAct π hk)) :
    ∀ m : ℕ, ∀ t : ℕ, ∀ xl xr yl yr : ℤ, TBox (pos t) xl xr yl yr →
      (XAr xl xr yl yr ∨ YAr xl xr yl yr) → (xr - xl) + (yr - yl) ≤ (m : ℤ) →
      ∃ t', t ≤ t' ∧ t' ≤ t + 2 * k * m ∧ TableClass (occupied (pos t')) := by
  intro m
  induction m with
  | zero =>
    intro t xl xr yl yr hB hS hm
    exfalso
    have := tbox_le hB
    unfold XAr YAr at hS
    omega
  | succ m ih =>
    intro t xl xr yl yr hB hS hm
    have e : 2 * k * (m + 1) = 2 * k * m + 2 * k := by ring
    obtain ⟨t', h1, h2, h3 | ⟨a, b, c, d, hB', hS', hlt⟩⟩ := shr_drop hrun hB hS
    · exact ⟨t', by omega, by rw [e]; omega, h3⟩
    · obtain ⟨t'', g1, g2, g3⟩ := ih t' a b c d hB' hS' (by push_cast at hm; omega)
      exact ⟨t'', by omega, by rw [e]; omega, g3⟩

/-- **The shrink phase**: from a shrinkable configuration of `L¹` diameter `≤ n`, a table
configuration within `4 n k` rounds. -/
theorem shrink_reach {k : ℕ} (π : Equiv.Perm (Fin k)) (hk : 0 < k) (pos : ℕ → Fin k → ℤ × ℤ)
    (hrun : IsTRun astT pos (rrAct π hk)) (t n : ℕ) (hS : Shrinkable (occupied (pos t)))
    (hn : ∀ a ∈ occupied (pos t), ∀ b ∈ occupied (pos t), manhattan a b ≤ n) :
    ∃ t', t ≤ t' ∧ t' ≤ t + 4 * n * k ∧ TableClass (occupied (pos t')) := by
  obtain ⟨xl, xr, yl, yr, hB⟩ := tbox_exists hk (pos t)
  have hS' := (shr_iff hB).1 hS
  have hB' := hB
  obtain ⟨-, ⟨i1, h1⟩, ⟨i2, h2⟩, ⟨i3, h3⟩, ⟨i4, h4⟩⟩ := hB'
  have d1 := hn _ (mem_occupied.2 ⟨i1, rfl⟩) _ (mem_occupied.2 ⟨i2, rfl⟩)
  have d2 := hn _ (mem_occupied.2 ⟨i3, rfl⟩) _ (mem_occupied.2 ⟨i4, rfl⟩)
  unfold manhattan at d1 d2
  obtain ⟨t', g1, g2, g3⟩ := shr_phase hrun (2 * n) t xl xr yl yr hB hS' (by push_cast; omega)
  exact ⟨t', g1, by rw [show 4 * n * k = 2 * k * (2 * n) by ring]; exact g2, g3⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTShrink
