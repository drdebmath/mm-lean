module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyNC

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant] Lemma 5.1): a segment crossing the start line beyond an outward line-mate

Stub of hub task #1790 (split).  Status: PROVED (hub task #1795).

| source | Lean name | status |
|---|---|---|
| the crossing argument behind [Poudel2021FaultTolerant] Lemma 5.1 (Alg. 4 North cone) | `cross_line` | PROVED |
| helpers: coordinates of `lineMap`; signs of the crossing numerator at the ends of the move | `lineMap_coord`, `cross_signs` | PROVED |

A robot moved from `p` (on the line `y = p 1`) to `P'`, below the line and on the side `σ`; its
line-mate starting at `w` (on the other side) moved to `W`, below the line and outward (away from
`p`).  If `W` lies on the open segment from a point `V` strictly above the line to `P'`, then some
point `q ≠ p` of the move `[p, P']` has `w` on the segment from `q` to `V` (intermediate value of
the crossing point of `[q, V]` with the line, which is linear in the move parameter up to a
positive factor).  Combined with `GeometryNC.destNCσ_sees_all` this rules the configuration out.
Pure plane geometry over `ℝ`.

**Proof.**  With `a = V 1 - p 1`, `b = p 1 - P' 1`, the numerator
`N(μ) = (q 0 - w 0) (V 1 - q 1) + (p 1 - q 1) (V 0 - q 0)` for `q = lineMap p P' μ` is affine in `μ`,
`N(0) = (p 0 - w 0) a` and `N(1) = (P' 0 - w 0) a + (V 0 - w 0) b`; `σ N(0) > 0` by `hw0` and
`σ N(1) < 0` from `W = (1 - t) V + t P'` (`cross_signs`).  Its root `μ ∈ (0, 1)` gives `q`, and
`w = lineMap q V κ` with `κ = (p 1 - q 1) / (V 1 - q 1) ∈ (0, 1)`.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.CrossLineNC

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC

/-- Coordinates of a point of the line through `a` and `b`. -/
theorem lineMap_coord (a b : P) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b t : P) i = a i + t * (b i - a i) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The two signs of the crossing numerator at the ends of the move. -/
theorem cross_signs (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p w V P' W : P)
    (hV : p 1 < V 1) (hP1 : P' 1 < p 1) (hP0 : 0 ≤ σ * (P' 0 - p 0))
    (hw0 : σ * (w 0 - p 0) < 0) (hW1 : W 1 < p 1) (hW0 : σ * (W 0 - w 0) ≤ 0)
    (hW : W ∈ openSegment ℝ V P') :
    0 < σ * ((p 0 - w 0) * (V 1 - p 1)) ∧
      σ * ((P' 0 - w 0) * (V 1 - p 1) + (V 0 - w 0) * (p 1 - P' 1)) < 0 := by
  obtain ⟨t, ht0, ht1, hx⟩ := openSegment_coord hW
  have hx0 := hx 0
  have hx1 := hx 1
  have ha : 0 < V 1 - p 1 := by linarith
  have hb : 0 < p 1 - P' 1 := by linarith
  -- (1 - t) a < t b
  have hab : (1 - t) * (V 1 - p 1) < t * (p 1 - P' 1) := by nlinarith
  rcases hσ with rfl | rfl
  · simp only [one_mul] at *
    have hv : 0 < P' 0 - w 0 := by linarith
    have hu : (1 - t) * (V 0 - w 0) + t * (P' 0 - w 0) ≤ 0 := by nlinarith
    refine ⟨by nlinarith, ?_⟩
    have h1 : (1 - t) * (V 1 - p 1) * (t * (P' 0 - w 0)) < t * (p 1 - P' 1) * (t * (P' 0 - w 0)) :=
      mul_lt_mul_of_pos_right hab (by positivity)
    have h2 : t * (p 1 - P' 1) * ((1 - t) * (V 0 - w 0) + t * (P' 0 - w 0)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hu
    have h3 : 0 < t * (1 - t) := by nlinarith
    by_contra hc
    push Not at hc
    have h4 : 0 ≤ t * (1 - t) * ((P' 0 - w 0) * (V 1 - p 1) + (V 0 - w 0) * (p 1 - P' 1)) :=
      mul_nonneg h3.le hc
    nlinarith
  · simp only [neg_one_mul, neg_sub, neg_pos, neg_lt_zero] at *
    have hv : 0 < w 0 - P' 0 := by linarith
    have hu : 0 ≤ (1 - t) * (V 0 - w 0) + t * (P' 0 - w 0) := by nlinarith
    refine ⟨by nlinarith, ?_⟩
    have h1 : (1 - t) * (V 1 - p 1) * (t * (w 0 - P' 0)) < t * (p 1 - P' 1) * (t * (w 0 - P' 0)) :=
      mul_lt_mul_of_pos_right hab (by positivity)
    have h2 : 0 ≤ t * (p 1 - P' 1) * ((1 - t) * (V 0 - w 0) + t * (P' 0 - w 0)) :=
      mul_nonneg (by positivity) hu
    have h3 : 0 < t * (1 - t) := by nlinarith
    by_contra hc
    push Not at hc
    have h4 : t * (1 - t) * ((P' 0 - w 0) * (V 1 - p 1) + (V 0 - w 0) * (p 1 - P' 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h3.le (by linarith)
    nlinarith

/-- **The crossing point passes `w`.** -/
theorem cross_line (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p w V P' W : P)
    (hw1 : w 1 = p 1) (hV : p 1 < V 1) (hP1 : P' 1 < p 1) (hP0 : 0 ≤ σ * (P' 0 - p 0))
    (hw0 : σ * (w 0 - p 0) < 0) (hW1 : W 1 < p 1) (hW0 : σ * (W 0 - w 0) ≤ 0)
    (hW : W ∈ openSegment ℝ V P') :
    ∃ q ∈ segment ℝ p P', q ≠ p ∧ w ∈ segment ℝ q V := by
  obtain ⟨hn0, hn1⟩ := cross_signs σ hσ p w V P' W hV hP1 hP0 hw0 hW1 hW0 hW
  set a := V 1 - p 1 with ha_def
  set b := p 1 - P' 1 with hb_def
  set n0 := (p 0 - w 0) * a with hn0_def
  set n1 := (P' 0 - w 0) * a + (V 0 - w 0) * b with hn1_def
  have ha : 0 < a := by rw [ha_def]; linarith
  have hb : 0 < b := by rw [hb_def]; linarith
  have hd : 0 < σ * n0 - σ * n1 := by linarith
  set μ := σ * n0 / (σ * n0 - σ * n1) with hμ_def
  have hμ0 : 0 < μ := div_pos hn0 hd
  have hμ1 : μ < 1 := (div_lt_one hd).2 (by linarith)
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  -- μ is the root: n0 + μ (n1 - n0) = 0
  have hroot : n0 + μ * (n1 - n0) = 0 := by
    have h1 : μ * (σ * n0 - σ * n1) = σ * n0 := div_mul_cancel₀ (σ * n0) hd.ne'
    have h2 : σ * (n0 + μ * (n1 - n0)) = 0 := by linear_combination (-1 : ℝ) * h1
    exact (mul_eq_zero.1 h2).resolve_left hσ0
  set q : P := AffineMap.lineMap p P' μ with hq_def
  have hq0 : q 0 = p 0 + μ * (P' 0 - p 0) := lineMap_coord p P' μ 0
  have hq1 : q 1 = p 1 + μ * (P' 1 - p 1) := lineMap_coord p P' μ 1
  have hqV : 0 < V 1 - q 1 := by rw [hq1]; nlinarith
  have hpq : 0 < p 1 - q 1 := by rw [hq1]; nlinarith
  set κ := (p 1 - q 1) / (V 1 - q 1) with hκ_def
  have hκ0 : 0 ≤ κ := (div_pos hpq hqV).le
  have hκ1 : κ ≤ 1 := (div_le_one hqV).2 (by linarith)
  rw [hn0_def, hn1_def, ha_def, hb_def] at hroot
  clear_value κ q μ
  refine ⟨q, ?_, ?_, ?_⟩
  · rw [segment_eq_image_lineMap]
    exact ⟨μ, ⟨hμ0.le, hμ1.le⟩, hq_def.symm⟩
  · intro h
    have := congrArg (fun x : P => x 1) h
    simp only at this
    linarith
  · rw [segment_eq_image_lineMap]
    refine ⟨κ, ⟨hκ0, hκ1⟩, ?_⟩
    ext i
    fin_cases i
    · show (AffineMap.lineMap q V κ : P) 0 = w 0
      rw [lineMap_coord, hκ_def]
      field_simp
      rw [hq0, hq1]
      linear_combination hroot
    · show (AffineMap.lineMap q V κ : P) 1 = w 1
      rw [lineMap_coord, hκ_def, hw1]
      field_simp
      ring

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.CrossLineNC
