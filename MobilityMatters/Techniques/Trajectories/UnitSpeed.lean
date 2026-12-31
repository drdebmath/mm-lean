module

public import MobilityMatters.Techniques.Trajectories.Polyline

@[expose] public section

/-!
# Unit-speed trajectories

A straight walk to a fixed point and the concatenation of two compatible motions
preserve the unit-speed bound and stay in a convex domain containing the motions.
The declarations live in the `Split` namespace shared by the boundary search
and wireless broadcast.
-/

namespace MobilityMatters.Survey.EvacuationRows.Split

open MobilityMatters.Search
open MobilityMatters.Survey.EvacuationRows.Polyline

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## Unit-speed pieces -/

/-- A motion at speed at most `1` from the time `0` on. -/
def Lip1 (f : ℝ → E) : Prop := ∀ s t, 0 ≤ s → s ≤ t → dist (f s) (f t) ≤ t - s

/-- A motion with `Lip1 f` satisfies `SpeedBounded 1 f`: for `0 ≤ s ≤ t`, `dist (f s) (f t) ≤ 1 * (t - s)`. -/
theorem Lip1.speedBounded {f : ℝ → E} (h : Lip1 f) : SpeedBounded 1 f := by
  intro s t hs hst
  rw [one_mul]
  exact h s t hs hst

/-- The straight walk from `a` to `b` at unit speed, stopping at `b`. -/
noncomputable def go (a b : E) (t : ℝ) : E :=
  AffineMap.lineMap a b (clampUnit (t / dist a b))

/-- The straight walk `go a b` starts at `a`: `go a b 0 = a`. -/
theorem go_zero (a b : E) : go a b 0 = a := by
  simp [go, clampUnit]

/-- Once the time `t` is at least `dist a b`, the walk `go a b` has reached `b`. The case `a = b` is included. -/
theorem go_reach (a b : E) {t : ℝ} (ht : dist a b ≤ t) : go a b t = b := by
  rcases (dist_nonneg : 0 ≤ dist a b).eq_or_lt with h | h
  · have hab : a = b := dist_eq_zero.mp h.symm
    subst hab
    simp [go]
  · have h1 : 1 ≤ t / dist a b := (one_le_div h).mpr ht
    simp [go, clampUnit, min_eq_left h1]

/-- The walk `go a b` moves at speed at most `1` between any two times `s` and `t`: `dist (go a b s) (go a b t) ≤ |t - s|`. -/
theorem go_lip (a b : E) (s t : ℝ) : dist (go a b s) (go a b t) ≤ |t - s| := by
  unfold go
  rw [dist_lineMap_lineMap, Real.dist_eq]
  rcases (dist_nonneg : 0 ≤ dist a b).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact abs_nonneg _
  · have hc := abs_clampUnit_sub (s / dist a b) (t / dist a b)
    have h' : |s / dist a b - t / dist a b| = |t - s| / dist a b := by
      rw [← sub_div, abs_div, abs_of_pos h, abs_sub_comm]
    rw [h'] at hc
    calc |clampUnit (s / dist a b) - clampUnit (t / dist a b)| * dist a b
        ≤ (|t - s| / dist a b) * dist a b := mul_le_mul_of_nonneg_right hc dist_nonneg
      _ = |t - s| := by field_simp

/-- The walk `go a b` is a unit-speed motion, `Lip1 (go a b)`. -/
theorem go_lip1 (a b : E) : Lip1 (go a b) := by
  intro s t _ hst
  have := go_lip a b s t
  rwa [abs_of_nonneg (by linarith)] at this

/-- If the convex set `D` contains `a` and `b`, the walk `go a b` stays in `D` at every time `t`. -/
theorem go_mem {D : Set E} (hD : Convex ℝ D) {a b : E} (ha : a ∈ D) (hb : b ∈ D) (t : ℝ) :
    go a b t ∈ D :=
  hD.lineMap_mem ha hb (clampUnit_mem _)

/-- The motion `f` until the time `τ`, then the motion `g`, started afresh. -/
noncomputable def glue (τ : ℝ) (f g : ℝ → E) (t : ℝ) : E :=
  if t ≤ τ then f t else g (t - τ)

/-- Up to the switching time `τ`, `glue τ f g` agrees with `f`: for `t ≤ τ`, `glue τ f g t = f t`. -/
theorem glue_before {τ t : ℝ} (f g : ℝ → E) (h : t ≤ τ) : glue τ f g t = f t := ite_eq_left h

/-- After the switching time `τ`, `glue τ f g` follows `g` restarted at `τ`: `glue τ f g (τ + s) = g s` for `0 ≤ s`, provided `g 0 = f τ`. -/
theorem glue_after {τ s : ℝ} {f g : ℝ → E} (hj : g 0 = f τ) (hs : 0 ≤ s) :
    glue τ f g (τ + s) = g s := by
  unfold glue
  rcases hs.eq_or_lt with h | h
  · subst h
    rw [add_zero, ite_eq_left le_rfl, hj]
  · rw [ite_eq_right (by linarith), add_sub_cancel_left]

/-- Gluing two unit-speed motions `f` and `g` at a time `τ ≥ 0` is again unit-speed, provided they are compatible at the junction, `g 0 = f τ`. -/
theorem glue_lip {τ : ℝ} {f g : ℝ → E} (_hτ : 0 ≤ τ) (hf : Lip1 f) (hg : Lip1 g)
    (hj : g 0 = f τ) : Lip1 (glue τ f g) := by
  intro s t hs hst
  unfold glue
  by_cases h1 : s ≤ τ <;> by_cases h2 : t ≤ τ
  · rw [ite_eq_left h1, ite_eq_left h2]
    exact hf s t hs hst
  · rw [ite_eq_left h1, ite_eq_right h2]
    have a := hf s τ hs h1
    have b := hg 0 (t - τ) le_rfl (by linarith)
    rw [hj, sub_zero] at b
    calc dist (f s) (g (t - τ)) ≤ dist (f s) (f τ) + dist (f τ) (g (t - τ)) :=
          dist_triangle _ _ _
      _ ≤ (τ - s) + (t - τ) := add_le_add a b
      _ = t - s := by ring
  · exact absurd (hst.trans h2) h1
  · rw [ite_eq_right h1, ite_eq_right h2]
    have := hg (s - τ) (t - τ) (by linarith) (by linarith)
    linarith

/-- If `f` and `g` stay in `D` from the time `0` on, so does `glue τ f g`. -/
theorem glue_mem {τ : ℝ} {f g : ℝ → E} {D : Set E} (hf : ∀ t, 0 ≤ t → f t ∈ D)
    (hg : ∀ t, 0 ≤ t → g t ∈ D) (t : ℝ) (ht : 0 ≤ t) : glue τ f g t ∈ D := by
  unfold glue
  split_ifs with h
  · exact hf t ht
  · exact hg _ (by linarith)

/-- Walking straight to `b` from where `f` is at `τ` reaches `b` at `τ + dist (f τ) b`. -/
theorem glue_go_reach (τ : ℝ) (f : ℝ → E) (b : E) :
    glue τ f (go (f τ) b) (τ + dist (f τ) b) = b := by
  rw [glue_after (go_zero _ _) dist_nonneg]
  exact go_reach _ _ le_rfl

end MobilityMatters.Survey.EvacuationRows.Split
