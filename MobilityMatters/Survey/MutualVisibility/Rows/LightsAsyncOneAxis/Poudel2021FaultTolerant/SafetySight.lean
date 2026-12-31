module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant], f = 0): what an opaque robot sees

Stub of hub task #1727 (split), proved in hub task #1747.  Status: PROVED.

| source | Lean name | status |
| --- | --- | --- |
| the view of an opaque robot: own entry and the seen robots' (position, colour) | `gview`, `mem_gview` | PROVED |
| [Poudel2021FaultTolerant] §5 sight fact (brief: Lemma 5.1): a highest robot South is seen | `sees_highest_south`, `exists_seen_south_above` | PROVED |
| [Poudel2021FaultTolerant] §5 sight fact (brief: Lemmas 5.2-5.3): the nearest robot of the line on each side is seen | `exists_seen_line_left`, `exists_seen_line_right` | PROVED |

The three geometry helpers (`openSegment_coord`, `openSegment_coord_lt`,
`openSegment_coord_eq`) read a point of the open segment as a convex combination with
parameter in `(0, 1)`; the sight facts then follow from maximality/minimality of the
chosen robot's height or abscissa.

`gview cf i`: the (global position, colour) pairs robot `i` reads in the configuration `cf` of
opaque points: its own and those of the robots it has in sight (`SeesOpaque`, unlimited
visibility).  The sight facts the safety and progress arguments use: a highest robot strictly
South of `i` is in sight (a robot hiding it would lie strictly between the two heights), and the
nearest robot of `i`'s horizontal line on each side is in sight (a robot hiding it would be on
the line, nearer).  Pure plane geometry on `segment`; no engine.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program

open Classical in
/-- What robot `i` reads in the configuration `cf` (global positions and colours): its own entry
and those of the robots in opaque sight. -/
noncomputable def gview {k : ℕ} (cf : Fin k → P × Fin 3) (i : Fin k) : Finset (P × Fin 3) :=
  (Finset.univ.filter (fun j => j = i ∨ (j ≠ i ∧ SeesOpaque (fun l => (cf l).1) i j))).image cf

/-- Membership in `gview`. -/
theorem mem_gview {k : ℕ} (cf : Fin k → P × Fin 3) (i : Fin k) (x : P × Fin 3) :
    x ∈ gview cf i ↔ ∃ j, (j = i ∨ (j ≠ i ∧ SeesOpaque (fun l => (cf l).1) i j)) ∧ cf j = x := by
  simp [gview]

/-! ## Plane geometry on the open segment -/

/-- A point of the open segment is a convex combination with parameter in `(0, 1)`. -/
theorem openSegment_coord {a b x : P} (h : x ∈ openSegment ℝ a b) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ i : Fin 2, x i = (1 - t) * a i + t * b i := by
  rw [openSegment_eq_image_lineMap] at h
  obtain ⟨t, ht, rfl⟩ := h
  refine ⟨t, ht.1, ht.2, fun i => ?_⟩
  rw [AffineMap.lineMap_apply_module]
  simp

/-- On a coordinate where `b` is strictly below `a`, an open-segment point is strictly
between. -/
theorem openSegment_coord_lt {a b x : P} (h : x ∈ openSegment ℝ a b) {i : Fin 2}
    (hlt : b i < a i) : b i < x i ∧ x i < a i := by
  obtain ⟨t, ht0, ht1, hx⟩ := openSegment_coord h
  have hx' := hx i
  constructor <;> nlinarith

/-- On a coordinate where `a` and `b` agree, the whole open segment agrees. -/
theorem openSegment_coord_eq {a b x : P} (h : x ∈ openSegment ℝ a b) {i : Fin 2}
    (heq : a i = b i) : x i = a i := by
  obtain ⟨t, ht0, ht1, hx⟩ := openSegment_coord h
  have hx' := hx i
  rw [heq] at hx'
  nlinarith

/-- **A highest robot South is in sight.** -/
theorem sees_highest_south {k : ℕ} (c : Config k) (i m : Fin k) (hm : c m 1 < c i 1)
    (hmax : ∀ l, c l 1 < c i 1 → c l 1 ≤ c m 1) : SeesOpaque c i m := by
  intro l hli hlm hmem
  have h := openSegment_coord_lt hmem (i := (1 : Fin 2)) hm
  exact absurd (hmax l h.2) (not_le.2 h.1)

/-- **Some robot South in sight is at least as high as any robot South.** -/
theorem exists_seen_south_above {k : ℕ} (c : Config k) (i j : Fin k) (hj : c j 1 < c i 1) :
    ∃ m, m ≠ i ∧ SeesOpaque c i m ∧ c m 1 < c i 1 ∧ c j 1 ≤ c m 1 := by
  classical
  have hne : (Finset.univ.filter (fun l => c l 1 < c i 1)).Nonempty :=
    ⟨j, by simp [hj]⟩
  obtain ⟨m, hmem, hmax⟩ := Finset.exists_max_image _ (fun l => c l 1) hne
  have hm : c m 1 < c i 1 := (Finset.mem_filter.1 hmem).2
  refine ⟨m, ?_, sees_highest_south c i m hm (fun l hl => hmax l (by simp [hl])), hm,
    hmax j (by simp [hj])⟩
  rintro rfl
  exact absurd hm (lt_irrefl _)

/-- **The nearest robot of the line on the left is in sight.** -/
theorem exists_seen_line_left {k : ℕ} (c : Config k) (i j : Fin k) (hj : c j 1 = c i 1)
    (hx : c j 0 < c i 0) :
    ∃ m, m ≠ i ∧ SeesOpaque c i m ∧ c m 1 = c i 1 ∧ c m 0 < c i 0 := by
  classical
  have hne : (Finset.univ.filter (fun l => c l 1 = c i 1 ∧ c l 0 < c i 0)).Nonempty :=
    ⟨j, by simp [hj, hx]⟩
  obtain ⟨m, hmem, hmax⟩ := Finset.exists_max_image _ (fun l => c l 0) hne
  obtain ⟨-, hm1, hm0⟩ := Finset.mem_filter.1 hmem
  refine ⟨m, ?_, ?_, hm1, hm0⟩
  · rintro rfl
    exact absurd hm0 (lt_irrefl _)
  · intro l hli hlm hseg
    have h0 := openSegment_coord_lt hseg (i := (0 : Fin 2)) hm0
    have h1 := openSegment_coord_eq hseg (i := (1 : Fin 2)) hm1.symm
    exact absurd (hmax l (by simp [h1, h0.2])) (not_le.2 h0.1)

/-- **The nearest robot of the line on the right is in sight.** -/
theorem exists_seen_line_right {k : ℕ} (c : Config k) (i j : Fin k) (hj : c j 1 = c i 1)
    (hx : c i 0 < c j 0) :
    ∃ m, m ≠ i ∧ SeesOpaque c i m ∧ c m 1 = c i 1 ∧ c i 0 < c m 0 := by
  classical
  have hne : (Finset.univ.filter (fun l => c l 1 = c i 1 ∧ c i 0 < c l 0)).Nonempty :=
    ⟨j, by simp [hj, hx]⟩
  obtain ⟨m, hmem, hmin⟩ := Finset.exists_min_image _ (fun l => c l 0) hne
  obtain ⟨-, hm1, hm0⟩ := Finset.mem_filter.1 hmem
  refine ⟨m, ?_, ?_, hm1, hm0⟩
  · rintro rfl
    exact absurd hm0 (lt_irrefl _)
  · intro l hli hlm hseg
    have hsym : c l ∈ openSegment ℝ (c m) (c i) := by rwa [openSegment_symm]
    have h0 := openSegment_coord_lt hsym (i := (0 : Fin 2)) hm0
    have h1 := openSegment_coord_eq hsym (i := (1 : Fin 2)) hm1
    exact absurd (hmin l (by simp [h1, hm1, h0.1])) (not_le.2 h0.2)

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight
