module

public import MobilityMatters.Search.Domains
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.AddTorsor

@[expose] public section

/-!
# Polylines walked at unit speed

A **polyline** starts at a point `p` and walks a list of legs `(q, d)`: the straight
segment from the current point to `q`, in the time `d`.  When every duration is positive
and at least the length of its leg (`Legal`), the walk is `1`-Lipschitz
(`poly_speed`), it stays in every convex set that contains its waypoints
(`poly_mem`), and it passes through every point of every leg (`poly_hits_head`,
`poly_hits_tail`).  It is the motion of the exit-independent tours of the polygons.
-/

namespace MobilityMatters.Survey.EvacuationRows.Polyline

open MobilityMatters.Search

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The clamp of a real number to `[0, 1]`. -/
noncomputable def clampUnit (x : ℝ) : ℝ := max 0 (min 1 x)

/-- The clamp `clampUnit x` of any real `x` lies in `[0, 1]`. -/
theorem clampUnit_mem (x : ℝ) : clampUnit x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- If `0 ≤ x ≤ 1`, clamping to `[0, 1]` leaves `x` unchanged. -/
theorem clampUnit_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clampUnit x = x := by
  simp [clampUnit, min_eq_right h1, max_eq_right h0]

/-- Clamping to `[0, 1]` is `1`-Lipschitz: `|clampUnit x - clampUnit y| ≤ |x - y|` for all reals `x`, `y`. -/
theorem abs_clampUnit_sub (x y : ℝ) : |clampUnit x - clampUnit y| ≤ |x - y| := by
  unfold clampUnit
  have h1 := abs_max_sub_max_le_abs (min 1 x) (min 1 y) 0
  have h2 := abs_min_sub_min_le_max 1 x 1 y
  rw [sub_self, abs_zero] at h2
  rw [max_comm 0 (min 1 x), max_comm 0 (min 1 y)]
  refine h1.trans (h2.trans ?_)
  exact max_le (abs_nonneg _) le_rfl

/-- One leg: from `p` to `q` in the time `d`, at constant speed. -/
noncomputable def legPos (p q : E) (d t : ℝ) : E :=
  AffineMap.lineMap p q (clampUnit (t / d))

/-- At time `0` a leg from `p` to `q` (any duration `d`) is at its start `p`. -/
theorem legPos_zero (p q : E) {d : ℝ} : legPos p q d 0 = p := by
  simp [legPos, clampUnit]

/-- For a positive duration `d`, the leg from `p` to `q` is at its end `q` at time `d`. -/
theorem legPos_end (p q : E) {d : ℝ} (hd : 0 < d) : legPos p q d d = q := by
  simp [legPos, div_self hd.ne', clampUnit]

/-- A leg of positive duration `d` with `dist p q ≤ d` has speed at most `1`: for all times `s`, `t`, the positions are at distance at most `|t - s|`. -/
theorem legPos_speed (p q : E) {d : ℝ} (hd : 0 < d) (hpq : dist p q ≤ d) (s t : ℝ) :
    dist (legPos p q d s) (legPos p q d t) ≤ |t - s| := by
  unfold legPos
  rw [dist_lineMap_lineMap, Real.dist_eq]
  have h := abs_clampUnit_sub (s / d) (t / d)
  have h' : |s / d - t / d| = |t - s| / d := by
    rw [← sub_div, abs_div, abs_of_pos hd, abs_sub_comm]
  rw [h'] at h
  calc |clampUnit (s / d) - clampUnit (t / d)| * dist p q
      ≤ (|t - s| / d) * d := mul_le_mul h hpq dist_nonneg (by positivity)
    _ = |t - s| := by field_simp

/-- The walk along a list of legs. -/
noncomputable def poly : E → List (E × ℝ) → ℝ → E
  | p, [], _ => p
  | p, (q, d) :: rest, t => if t ≤ d then legPos p q d t else poly q rest (t - d)

/-- Every duration is positive and at least the length of its leg. -/
def Legal : E → List (E × ℝ) → Prop
  | _, [] => True
  | p, (q, d) :: rest => 0 < d ∧ dist p q ≤ d ∧ Legal q rest

/-- The total duration of the legs. -/
def dur (L : List (E × ℝ)) : ℝ := (L.map Prod.snd).sum

/-- A `Legal` polyline starting at `p` is at `p` at time `0`. -/
theorem poly_zero : ∀ (p : E) (L : List (E × ℝ)), Legal p L → poly p L 0 = p
  | p, [], _ => rfl
  | p, (q, d) :: rest, h => by
    simp only [poly, if_pos h.1.le]
    exact legPos_zero p q

/-- A `Legal` polyline is `1`-Lipschitz in time: for `s ≤ t` the positions at `s` and `t` are at distance at most `t - s`. -/
theorem poly_speed : ∀ (p : E) (L : List (E × ℝ)), Legal p L →
    ∀ s t, s ≤ t → dist (poly p L s) (poly p L t) ≤ t - s
  | p, [], _, s, t, hst => by simp [poly, hst]
  | p, (q, d) :: rest, h, s, t, hst => by
    obtain ⟨hd, hpq, hrest⟩ := h
    have ih := poly_speed q rest hrest
    have hq0 := poly_zero q rest hrest
    simp only [poly]
    by_cases hs : s ≤ d <;> by_cases ht : t ≤ d
    · rw [if_pos hs, if_pos ht]
      have := legPos_speed p q hd hpq s t
      rwa [abs_of_nonneg (by linarith)] at this
    · rw [if_pos hs, if_neg ht]
      push Not at ht
      have h1 := legPos_speed p q hd hpq s d
      rw [abs_of_nonneg (by linarith), legPos_end p q hd] at h1
      have h2 := ih 0 (t - d) (by linarith)
      rw [hq0, sub_zero] at h2
      calc dist (legPos p q d s) (poly q rest (t - d))
          ≤ dist (legPos p q d s) q + dist q (poly q rest (t - d)) := dist_triangle _ _ _
        _ ≤ (d - s) + (t - d) := add_le_add h1 h2
        _ = t - s := by ring
    · exact absurd (hst.trans ht) hs
    · rw [if_neg hs, if_neg ht]
      have := ih (s - d) (t - d) (by linarith)
      linarith

/-- If `D` is convex, the start point `p` and every waypoint of the legs lie in `D`, then the polyline stays in `D` at all times. -/
theorem poly_mem {D : Set E} (hD : Convex ℝ D) :
    ∀ (p : E) (L : List (E × ℝ)), p ∈ D → (∀ x ∈ L, x.1 ∈ D) → ∀ t, poly p L t ∈ D
  | p, [], hp, _, _ => hp
  | p, (q, d) :: rest, hp, hL, t => by
    have hq : q ∈ D := hL (q, d) (List.mem_cons_self ..)
    simp only [poly]
    split_ifs
    · exact hD.lineMap_mem hp hq (clampUnit_mem _)
    · exact poly_mem hD q rest hq (fun x hx => hL x (List.mem_cons_of_mem _ hx)) _

/-- For a positive first-leg duration `d`, every point `x` of the segment from `p` to `q` is visited by the polyline `(q, d) :: rest` at some time `t ∈ [0, d]`. -/
theorem poly_hits_head {p q : E} {d : ℝ} {rest : List (E × ℝ)} (hd : 0 < d) {x : E}
    (hx : x ∈ segment ℝ p q) : ∃ t, 0 ≤ t ∧ t ≤ d ∧ poly p ((q, d) :: rest) t = x := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨a, ⟨ha0, ha1⟩, rfl⟩ := hx
  refine ⟨a * d, by positivity, by nlinarith, ?_⟩
  have had : a * d ≤ d := by nlinarith
  simp only [poly, if_pos had, legPos]
  rw [mul_div_assoc, div_self hd.ne', mul_one, clampUnit_of_mem ha0 ha1]

/-- If the tail polyline from `q` (with `Legal q rest`) is at `x` at time `t ≥ 0`, then the polyline `(q, d) :: rest` from `p` with `0 < d` is at `x` at time `d + t`. -/
theorem poly_hits_tail {p q : E} {d : ℝ} {rest : List (E × ℝ)} (hd : 0 < d)
    (hrest : Legal q rest) {x : E} {t : ℝ} (ht : 0 ≤ t) (hx : poly q rest t = x) :
    poly p ((q, d) :: rest) (d + t) = x := by
  simp only [poly]
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    rw [add_zero, if_pos le_rfl, legPos_end p q hd, ← hx, poly_zero q rest hrest]
  · rw [if_neg (by linarith), add_sub_cancel_left]
    exact hx

end MobilityMatters.Survey.EvacuationRows.Polyline
