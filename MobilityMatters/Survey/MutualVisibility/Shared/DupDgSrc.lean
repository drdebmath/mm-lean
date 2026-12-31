module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Shared.DgExt

@[expose] public section

/-!
# Shared facts (fat robots, [Bhagat2024Fat]): rule cases of the aligning and dodging colours

Status: PROVED.  Replaces two identical copies each of `dg_src`/`al_src`, `dg_al1`/`al_al1`,
`dg_mv1`/`al_mv1`, `dg_mv2`/`al_mv2`, `dg_mv3`/`al_mv3`, `dg_ext`/`al_ext`, `dg_sgn`/`al_sgn`,
`dg_pivX`/`al_pivX` (`PhaseCertArrDodge`, `PrefreeGeo`); the old names stay as thin applications.
New helper, no survey claim.

| source | Lean name | status |
|---|---|---|
| (rule level) sources of the aligning and dodging colours | `dup_src` | PROVED |
| (rule level) the rules of `align1`, `move1`, `move2`, `move3` | `dup_al1`, `dup_mv1`, `dup_mv2`, `dup_mv3` | PROVED |
| (geometry) extensionality of plane points, the side seen in a flipped frame, the pivot distance | `dup_ext`, `dup_sgn`, `dup_pivX` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared.DupDgSrc

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- Sources of the aligning and dodging colours (rule level, every colour). -/
theorem dup_src (p : P) (col : Col) (O : Finset (P × Col)) (h : (bRule p col O).1 ∈ dodgeFam) :
    col = cOff ∨ col = cMid ∨ (col = cAlign1 ∨ col = cAlign1o) ∨ col = cMv1 ∨ col = cMv2 ∨
      col = cMv3 := by
  fin_cases col <;>
    simp (config := {decide := true}) only [bRule, mvRule, ite_true, ite_false] at h ⊢
  all_goals first
    | decide
    | exact absurd h (by decide)
    | (unfold candRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold hmoveRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold pivotRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold prefreeRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold freeRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold expRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold expandedRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))
    | (unfold vertexRule at h; split_ifs at h <;> (try dsimp only at h) <;> exact absurd h (by decide))

open Classical in
/-- The rule of an `align1` robot. -/
theorem dup_al1 (p : P) (c : Col) (hc : c = cAlign1 ∨ c = cAlign1o) (O : Finset (P × Col)) :
    (TwoPiv O ∧ bRule p c O = (cAlign2, !₂[(pivX O (alignTgt p c O) + cx O) / 2, p 1])) ∨
      bRule p c O = (c, p) := by
  have hb : bRule p c O =
      (if TwoPiv O then (cAlign2, !₂[(pivX O (alignTgt p c O) + cx O) / 2, p 1]) else (c, p)) := by
    rcases hc with rfl | rfl <;>
      simp (config := {decide := true}) only [bRule, ite_true, ite_false]
  rw [hb]
  by_cases h : TwoPiv O
  · left; exact ⟨h, by rw [ite_eq_left h]⟩
  · right; rw [ite_eq_right h]

/-- The rule of a `move1` robot. -/
theorem dup_mv1 (p : P) (O : Finset (P × Col)) :
    (TwoPiv O ∧ bRule p cMv1 O = (cMv2, !₂[cx O + 3 * sgn (p 0 - cx O), pY O + 1])) ∨
      bRule p cMv1 O = (cMv1, p) := by
  by_cases h : TwoPiv O
  · left; refine ⟨h, ?_⟩
    simp (config := {decide := true}) only [bRule, mvRule, h, ite_true, ite_false,
      not_true_eq_false]
  · right
    simp (config := {decide := true}) only [bRule, mvRule, h, ite_true, ite_false,
      not_false_eq_true]

/-- The rule of a `move2` robot. -/
theorem dup_mv2 (p : P) (O : Finset (P × Col)) :
    (TwoPiv O ∧ bRule p cMv2 O =
      (cMv3, !₂[(arcX O (sgn (p 0 - cx O)) (h3Y O (sgn (p 0 - cx O))) + cx O) / 2,
        h3Y O (sgn (p 0 - cx O))])) ∨
      bRule p cMv2 O = (cMv2, p) := by
  by_cases h : TwoPiv O
  · left; refine ⟨h, ?_⟩
    simp (config := {decide := true}) only [bRule, mvRule, h, ite_true, ite_false,
      not_true_eq_false]
  · right
    simp (config := {decide := true}) only [bRule, mvRule, h, ite_true, ite_false,
      not_false_eq_true]

/-- The rule of a `move3` robot. -/
theorem dup_mv3 (p : P) (O : Finset (P × Col)) :
    (TwoPiv O ∧ bRule p cMv3 O =
      (cMv4, !₂[arcX O (sgn (p 0 - cx O)) (topY O (sgn (p 0 - cx O)) + 3),
        topY O (sgn (p 0 - cx O)) + 3])) ∨
      bRule p cMv3 O = (cMv3, p) := by
  by_cases h : TwoPiv O
  · left; refine ⟨h, ?_⟩
    simp (config := {decide := true}) only [bRule, mvRule, h, ite_true, ite_false,
      not_true_eq_false]
  · right
    simp (config := {decide := true}) only [bRule, mvRule, h, ite_true, ite_false,
      not_false_eq_true]

/-- Two plane points with equal coordinates are equal. -/
theorem dup_ext {p q : P} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q :=
  MobilityMatters.Survey.MutualVisibility.Shared.DgExt.dg_ext h0 h1

/-- The side seen in a flipped frame. -/
theorem dup_sgn {σ e x c : ℝ} (hσ : σ = 1 ∨ σ = -1) (he : e = 1 ∨ e = -1) (h : 0 < e * (x - c)) :
    sgn (σ * x - σ * c) = σ * e := by
  rcases hσ with rfl | rfl <;> rcases he with rfl | rfl <;> unfold sgn <;> split_ifs <;>
    first
    | (exfalso; linarith)
    | norm_num

/-- The pivot of side `s` is at distance `rad` from the centre. -/
theorem dup_pivX (O : Finset (P × Col)) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    s * (pivX O s - cx O) = rad O := by
  unfold pivX cx rad
  rcases hs with rfl | rfl
  · rw [ite_eq_left (by norm_num)]; ring
  · rw [ite_eq_right (by norm_num)]; ring

end MobilityMatters.Survey.MutualVisibility.Shared.DupDgSrc
