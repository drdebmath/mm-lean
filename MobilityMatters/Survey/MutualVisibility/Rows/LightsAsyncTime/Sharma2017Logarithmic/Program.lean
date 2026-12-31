module

public import MobilityMatters.Survey.MutualVisibility.Models.LightsAsyncTime

@[expose] public section

/-!
# Mutual visibility with lights in ASYNC — Stage 1.4 of Sharma et al.

This file holds the Stage 1.4 counterexample (and the disjoint-path replacement), not the program itself; the program is in `Protocol.lean`.

| Source | Lean name | Status |
| --- | --- | --- |
| Sharma2017Logarithmic, §V.D p.519, perpendicular move after Lemma 5.12 | `perpendicular_collision` | PROVED counterexample to local safety |
| Same move, a robot still waiting after Look | `waiting_collision` | PROVED counterexample |
| Proposed replacement on a single fixed corner line | `oblique_disjoint` | PROVED under the stated coordinate hypotheses |
| Theorem 1.1, 25 colours and logarithmic time | — | NOT STATED here |

The corner A is (0,0) with neighbours B = (96,0), C = (96,96). The corner
triangle ends at x = 12. Its occupied line x = 10 is parallel to BC.
Robots 0 and 1 are transit. Robots 2–5 mark AB and AC at the quarter points,
6–8 are the corners, 9–10 mark BC. All markers have colour side2.
Even granting correct identification of both pairs, the two perpendicular
moves have the same destination. The farther mover also passes through the
nearer's starting point. These are statements about a stage configuration,
not reachability in a particular completion of the omitted synchronization
rules, and do not refute existence of another program for the survey row.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2017Logarithmic.Stage14

open MobilityMatters.Plane MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.MutualVisibility.Models

noncomputable section

/-- Coordinates after placement of the three pairs of markers. -/
def layout : Fin 11 → ℤ × ℤ :=
  ![(10,1), (10,2), (24,0), (72,0), (24,24), (72,72),
    (0,0), (96,0), (96,96), (96,24), (96,72)]

def position (p : ℤ × ℤ) : P := !₂[(p.1 : ℝ), (p.2 : ℝ)]

def scene : Config 11 := position ∘ layout

theorem scene_clear : NoCollisionOn Finset.univ scene := by
  have h : ∀ i j, layout i = layout j → i = j := by decide +kernel
  intro i _ j _ hij e
  apply hij
  apply h
  have ex := congrArg (fun p : P => p 0) e
  have ey := congrArg (fun p : P => p 1) e
  simp [scene, position] at ex ey
  exact Prod.ext ex ey

private theorem collinear_of_block {a b d : ℤ × ℤ}
    (h : position d ∈ openSegment ℝ (position a) (position b)) :
    (b.1 - a.1) * (d.2 - a.2) = (b.2 - a.2) * (d.1 - a.1) := by
  obtain ⟨x, y, _, _, hxy, e⟩ := h
  have ex := congrArg (fun p : P => p 0) e
  have ey := congrArg (fun p : P => p 1) e
  simp only [position, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at ex ey
  have eq : ((b.1 : ℝ) - a.1) * (d.2 - (a.2 : ℝ)) =
      (b.2 - (a.2 : ℝ)) * (d.1 - (a.1 : ℝ)) := by
    linear_combination ((b.2 : ℝ) - a.2) * ex - ((b.1 : ℝ) - a.1) * ey +
      ((b.1 : ℝ) * a.2 - (b.2 : ℝ) * a.1) * hxy
  exact_mod_cast eq

/-- Both transit robots see both markers on each incident side under the
actual opacity predicate of the variant. -/
theorem markers_visible (i j : Fin 11) (hi : i < 2) (hj : 2 ≤ j) (hj' : j ≤ 5) :
    axes_lights_async_time.sight scene i j := by
  have check : ∀ i j : Fin 11, i < 2 → 2 ≤ j → j ≤ 5 → ∀ k : Fin 11, k ≠ i → k ≠ j →
      ((layout j).1 - (layout i).1) * ((layout k).2 - (layout i).2) ≠
      ((layout j).2 - (layout i).2) * ((layout k).1 - (layout i).1) := by decide +kernel
  change SeesOpaque scene i j
  intro k hki hkj hk
  exact check i j hi hj hj' k hki hkj (collinear_of_block hk)

/-- The two remaining points belong to the same parallel section of the
corner triangle. The parameters give the fractions along AB and AC. -/
theorem same_corner_line (i : Fin 11) (hi : i < 2) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t = 10 / 96 ∧ s + t < 1 / 8 ∧
      scene i = scene 6 + s • (scene 7 - scene 6) + t • (scene 8 - scene 6) := by
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl | rfl
  · refine ⟨9/96, 1/96, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    ext k; fin_cases k <;> norm_num [scene, layout, position]
  · refine ⟨8/96, 2/96, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    ext k; fin_cases k <;> norm_num [scene, layout, position]

/-- Perpendicular foot on the line through two distinct markers. -/
def foot (p a b : P) : P :=
  a + (inner ℝ (p - a) (b - a) / inner ℝ (b - a) (b - a)) • (b - a)

/-- Both tie choices are allowed. The example has no tie. -/
def nearer (p u v q : P) : Prop :=
  (q = u ∧ dist p u ≤ dist p v) ∨ (q = v ∧ dist p v ≤ dist p u)

def printedMove (i : Fin 11) (q : P) : Prop :=
  nearer (scene i) (foot (scene i) (scene 2) (scene 3))
    (foot (scene i) (scene 4) (scene 5)) q

private theorem nearer_iff {p u v q : P}
    (h : inner ℝ (p-u) (p-u) < inner ℝ (p-v) (p-v)) : nearer p u v q ↔ q = u := by
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    ← dist_eq_norm, ← dist_eq_norm] at h
  have lt : dist p u < dist p v := by nlinarith [dist_nonneg (x := p) (y := v)]
  simp [nearer, lt.le, lt.not_ge]

/-- The nearer line is AB, strictly, for both Looks. -/
theorem forced_foot (i : Fin 11) (hi : i < 2) (q : P) :
    printedMove i q ↔ q = !₂[(10 : ℝ), 0] := by
  unfold printedMove
  have h : i = 0 ∨ i = 1 := by omega
  rw [nearer_iff]
  · have hf : foot (scene i) (scene 2) (scene 3) = !₂[(10 : ℝ), 0] := by
      rcases h with rfl | rfl <;> ext k <;> fin_cases k <;>
        simp only [foot, PiLp.inner_apply, Fin.sum_univ_two] <;>
        norm_num [scene, layout, position]
    rw [hf]
  · rcases h with rfl | rfl <;>
      simp only [foot, PiLp.inner_apply, Fin.sum_univ_two] <;>
        norm_num [scene, layout, position]

/-- If both robots Look before either leaves, both can arrive at the same
point. Any configuration retaining those arrivals violates the model goal. -/
theorem perpendicular_collision :
    NoCollisionOn Finset.univ scene ∧
    (∀ i j : Fin 11, i < 2 → 2 ≤ j → j ≤ 5 → axes_lights_async_time.sight scene i j) ∧
    (∃ q, printedMove 0 q ∧ printedMove 1 q) ∧
    (∀ c : Config 11, printedMove 0 (c 0) → printedMove 1 (c 1) →
      ¬ NoCollisionOn Finset.univ c) := by
  refine ⟨scene_clear, markers_visible, ⟨_, (forced_foot 0 (by decide) _).2 rfl,
    (forced_foot 1 (by decide) _).2 rfl⟩, ?_⟩
  intro c h₀ h₁ hc
  exact hc 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) (by decide)
    (((forced_foot 0 (by decide) _).1 h₀).trans ((forced_foot 1 (by decide) _).1 h₁).symm)

/-- Even without simultaneous arrivals the farther robot hits the waiting
robot halfway through its rigid move. -/
theorem waiting_collision {q : P} (hq : printedMove 1 q) :
    scene 0 ∈ openSegment ℝ (scene 1) q := by
  rw [(forced_foot 1 (by decide) _).1 hq]
  refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
  ext k; fin_cases k <;> norm_num [scene, layout, position]

/-! ## Alternative local rule for a fixed marker system

Write a point as A + s(B−A) + t(C−A). Choose the smaller coefficient
(either on ties) and decrease it to zero, keeping the other one fixed.
This uses only affine coordinates. The parameter sum is constant on the
occupied line. No motion depends on the current position of another mover.
-/

/-- The positions allowed throughout a move, including waiting and arrival. -/
def travel (s t x y : ℝ) : Prop :=
  (s ≤ t ∧ 0 ≤ x ∧ x ≤ s ∧ y = t) ∨ (t ≤ s ∧ 0 ≤ y ∧ y ≤ t ∧ x = s)

/-- Reversing the order of the two neighbours preserves the allowed paths. -/
theorem travel_swap {s t x y : ℝ} : travel s t x y ↔ travel t s y x := by
  unfold travel
  exact or_comm

/-- Two robots from the same parallel section cannot coincide at any two
progress fractions, even with a stale Look or different tie choices.
`F` maps coefficient pairs to points in the fixed corner frame. -/
theorem oblique_disjoint {F : ℝ × ℝ → P} (hF : Function.Injective F)
    {s t u v x y z w : ℝ} (line : s + t = u + v) (distinct : s ≠ u)
    (h : travel s t x y) (k : travel u v z w) : F (x,y) ≠ F (z,w) := by
  intro e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hF e)
  apply distinct
  rcases h with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
    rcases k with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> linarith


end

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2017Logarithmic.Stage14
