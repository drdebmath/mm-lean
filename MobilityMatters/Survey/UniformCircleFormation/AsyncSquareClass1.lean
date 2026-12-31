module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareVocab
public import MobilityMatters.Survey.UniformCircleFormation.Shared.MemRest
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Square formation in ASYNC: the Orthogonal class of the cautious policy

This is about our own repaired program and invariant (`SquarePolicyTwo`, hub task #6923), not the
printed one of [Mamino2016Square]. The file proves the three proof tasks of class 1 for the
intended vocabulary `squareVocab`. No survey row is proved here.

| Source | Lean name | Status | Hypotheses |
| --- | --- | --- | --- |
| own rule; nominal move of Mamino2016Square §4, Orthogonal, p. 3 | `squareVocab_way_one` : `WayAt squareVocab 1` | PROVED | none beyond those in `WayAt` (distinct positions, class 1) |
| own invariant #6923 | `squareVocab_step_one` : `StepAt squareVocab 1` | PROVED | none beyond those in `StepAt` (distinct positions, class 1, `Held`, a point of the booked segment) |
| own invariant #6923 | `squareVocab_keep_one` : `KeepAt squareVocab 1` | PROVED | none beyond those in `KeepAt` (as `StepAt`, and `Held` for the other robot) |

## Proof

Let `c` be the common point of the two perpendicular diagonals. Robot `i` moves away from `c`,
along the ray through its position, or opposite its partner if it stands at `c` (`oneDir`).

* `partner_unique`, `centre_unique`: with distinct positions, the pairing of the robots into
  diagonals and the point `c` do not depend on the labelling. So the nominal destination of a robot
  is unique (`plan_unique`), and two reservations made with different labellings use one plan.
* `plan_move`: a move of one robot towards its destination keeps the positions distinct, the
  configuration Orthogonal with the same `c`, and every destination.
* `Carried` has three cases, a rest of a Thin escape, a haven move begun at a tie, and a
  `SweepCarry`. The first two need class 2 and the third needs class 4 or 5, so none occurs in
  class 1 (`held_one`), and a held endpoint lies on the way to the nominal destination.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquarePolicyTwo

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry
open MobilityMatters.Survey.UniformCircleFormation.SquareClasses
open MobilityMatters.Survey.UniformCircleFormation.SquarePlans

/-! ## The crossing point and the rays -/

/-- The diagonals of `z` are perpendicular and `c` lies on both, stated for every robot. -/
def OneCross (z : Config 4) (c : P) : Prop :=
  (∀ m, c ∈ segment ℝ (z m) (z (m + 2))) ∧
    ∀ m k, k ≠ m → k ≠ m + 2 → sqDot (z (m + 2) - z m) (z (k + 2) - z k) = 0

private theorem oneCross_of {z : Config 4} {c : P} (hp : DiagPerp z)
    (h0 : c ∈ segment ℝ (z 0) (z 2)) (h1 : c ∈ segment ℝ (z 1) (z 3)) : OneCross z c := by
  have hp' : sqDot (z 2 - z 0) (z 3 - z 1) = 0 := hp
  have e1 : sqDot (z 0 - z 2) (z 3 - z 1) = 0 := by
    rw [← neg_sub, sqDot, inner_neg_left]; simpa using hp'
  have e2 : sqDot (z 2 - z 0) (z 1 - z 3) = 0 := by
    rw [← neg_sub (z 3), sqDot, inner_neg_right]; simpa using hp'
  have e3 : sqDot (z 0 - z 2) (z 1 - z 3) = 0 := by
    rw [← neg_sub (z 3), sqDot, inner_neg_right]; simpa using e1
  have sw : ∀ u v : P, sqDot u v = 0 → sqDot v u = 0 := fun u v h => by
    rw [sqDot, real_inner_comm]; exact h
  have h0' := h0
  have h1' := h1
  rw [segment_symm] at h0' h1'
  refine ⟨fun m => ?_, fun m k h h' => ?_⟩
  · fin_cases m
    exacts [h0, h1, h0', h1']
  · fin_cases m <;> fin_cases k <;> first
      | exact absurd rfl h
      | exact absurd rfl h'
      | exact hp'
      | exact e1
      | exact e2
      | exact e3
      | exact sw _ _ hp'
      | exact sw _ _ e1
      | exact sw _ _ e2
      | exact sw _ _ e3

/-- The direction in which robot `i` of an Orthogonal configuration leaves the crossing point. -/
noncomputable def oneDir (z : Config 4) (c : P) (i : Fin 4) : P :=
  if z i = c then c - z (i + 2) else z i - c

private theorem seg_param {a b p : P} (h : p ∈ segment ℝ a b) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ p = a + s • (b - a) := by
  rw [segment_eq_image'] at h
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s, hs.1, hs.2, rfl⟩

/-- Robot `i` and its partner lie on opposite rays from the crossing point. -/
private theorem ray {z : Config 4} {c : P} (hz : Function.Injective z) (hc : OneCross z c)
    (i : Fin 4) : oneDir z c i ≠ 0 ∧ ∃ a κ : ℝ, 0 ≤ a ∧ 0 ≤ κ ∧ 0 < a + κ ∧
      z i = c + a • oneDir z c i ∧ z (i + 2) = c - κ • oneDir z c i := by
  have hne : z (i + 2) ≠ z i := fun h => (by decide : ∀ j : Fin 4, j + 2 ≠ j) i (hz h)
  unfold oneDir
  by_cases h : z i = c
  · rw [ite_eq_left h]
    refine ⟨fun h0 => hne ?_, 0, 1, le_rfl, zero_le_one, by norm_num, ?_, ?_⟩
    · rw [h]; exact (sub_eq_zero.mp h0).symm
    · rw [h]; module
    · module
  · rw [ite_eq_right h]
    refine ⟨sub_ne_zero.mpr h, ?_⟩
    obtain ⟨s, h0, h1, hs⟩ := seg_param (hc.1 i)
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact h (by rw [hs]; module)
    refine ⟨1, (1 - s) / s, zero_le_one, div_nonneg (by linarith) h0, ?_, by module, ?_⟩
    · have := div_nonneg (sub_nonneg.2 h1) h0
      linarith
    · have key : s • z (i + 2) = s • (c - ((1 - s) / s) • (z i - c)) := by
        have e : s • (c - ((1 - s) / s) • (z i - c)) = s • c - (1 - s) • (z i - c) := by
          rw [smul_sub, smul_smul, mul_div_cancel₀ _ hs0]
        have e2 : s • z (i + 2) = c - (1 - s) • z i := by
          linear_combination (norm := module) (-1 : ℝ) • hs
        rw [e, e2]
        module
      exact smul_right_injective P hs0 key

/-- The rays of the two diagonals are perpendicular. -/
private theorem ray_perp {z : Config 4} {c : P} (hz : Function.Injective z) (hc : OneCross z c)
    {i j : Fin 4} (h : j ≠ i) (h' : j ≠ i + 2) :
    inner ℝ (oneDir z c i) (oneDir z c j) = (0 : ℝ) := by
  obtain ⟨-, a, κ, -, -, hp, e1, e2⟩ := ray hz hc i
  obtain ⟨-, b, μ, -, -, hq, e3, e4⟩ := ray hz hc j
  have hd := hc.2 i j h h'
  have d1 : z (i + 2) - z i = (-(a + κ)) • oneDir z c i := by
    rw [e2]; nth_rewrite 1 [e1]; module
  have d2 : z (j + 2) - z j = (-(b + μ)) • oneDir z c j := by
    rw [e4]; nth_rewrite 1 [e3]; module
  rw [sqDot, d1, d2, inner_smul_left, inner_smul_right] at hd
  rcases mul_eq_zero.1 hd with hd | hd
  · simp at hd; linarith
  · rcases mul_eq_zero.1 hd with hd | hd
    · linarith
    · exact hd

/-- A combination of two perpendicular nonzero vectors vanishes only if both coefficients do. -/
private theorem perp_coef {u v : P} (hu : u ≠ 0) (hv : v ≠ 0) (h : inner ℝ u v = (0 : ℝ))
    {a b : ℝ} (e : a • u + b • v = 0) : a = 0 ∧ b = 0 := by
  have hu' : (0 : ℝ) < inner ℝ u u := real_inner_self_pos.2 hu
  have hv' : (0 : ℝ) < inner ℝ v v := real_inner_self_pos.2 hv
  have h' : inner ℝ v u = (0 : ℝ) := by rw [real_inner_comm]; exact h
  have e1 := congrArg (fun w => (inner ℝ u w : ℝ)) e
  have e2 := congrArg (fun w => (inner ℝ v w : ℝ)) e
  simp only [inner_add_right, inner_smul_right, h, h', inner_zero_right, mul_zero, add_zero,
    zero_add] at e1 e2
  exact ⟨(mul_eq_zero.1 e1).resolve_right hu'.ne', (mul_eq_zero.1 e2).resolve_right hv'.ne'⟩

/-! ## The pairing and the crossing point do not depend on the labelling -/

/-- Robots of different diagonals are not the ends of crossing segments. -/
private theorem no_other {z : Config 4} {c c' : P} (hz : Function.Injective z)
    (hc : OneCross z c) {i j : Fin 4} (h : j ≠ i) (h' : j ≠ i + 2)
    (h1 : c' ∈ segment ℝ (z i) (z j)) (h2 : c' ∈ segment ℝ (z (i + 2)) (z (j + 2))) : False := by
  obtain ⟨hu, a, κ, ha, hκ, hp, e1, e2⟩ := ray hz hc i
  obtain ⟨hv, b, μ, hb, hμ, hq, e3, e4⟩ := ray hz hc j
  have huv := ray_perp hz hc h h'
  obtain ⟨s, s0, s1, hs⟩ := seg_param h1
  obtain ⟨t, t0, t1, ht⟩ := seg_param h2
  rw [e1, e3] at hs
  rw [e2, e4] at ht
  have key : ((1 - s) * a + (1 - t) * κ) • oneDir z c i + (s * b + t * μ) • oneDir z c j = 0 := by
    have := hs.symm.trans ht
    rw [← sub_eq_zero] at this
    rw [← this]
    module
  obtain ⟨k1, k2⟩ := perp_coef hu hv huv key
  have p1 := mul_nonneg (sub_nonneg.2 s1) ha
  have p2 := mul_nonneg (sub_nonneg.2 t1) hκ
  have p3 := mul_nonneg s0 hb
  have p4 := mul_nonneg t0 hμ
  have q1 : (1 - s) * a = 0 := by linarith
  have q2 : (1 - t) * κ = 0 := by linarith
  have q3 : s * b = 0 := by linarith
  have q4 : t * μ = 0 := by linarith
  rcases mul_eq_zero.1 q1 with hs1 | ha0
  · have hb0 : b = 0 := (mul_eq_zero.1 q3).resolve_left (by intro h; linarith)
    have ht0 : t = 0 := (mul_eq_zero.1 q4).resolve_right (by intro h; linarith)
    have hκ0 : κ = 0 := (mul_eq_zero.1 q2).resolve_left (by intro h; linarith)
    refine h' (hz ?_)
    rw [e3, e2, hb0, hκ0]
    module
  · have ht1 : 1 - t = 0 := (mul_eq_zero.1 q2).resolve_right (by intro h; linarith)
    have hμ0 : μ = 0 := (mul_eq_zero.1 q4).resolve_left (by intro h; linarith)
    have : j + 2 = i := by
      refine hz ?_
      rw [e4, e1, hμ0, ha0]
      module
    exact h' ((by decide : ∀ j i : Fin 4, j + 2 = i → j = i + 2) j i this)

private theorem pairing_cases : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    c ≠ d → c = a + 2 ∧ d = b + 2 ∧ a = c + 2 ∧ b = d + 2 ∨
      c ≠ a + 2 ∧ (b = a + 2 ∧ d = c + 2 ∨ d = a + 2 ∧ b = c + 2) := by decide

/-- Two Orthogonal labellings pair the robots in the same way. -/
private theorem partner_unique {z : Config 4} {c c' : P} (hz : Function.Injective z)
    (hc : OneCross z c) (σ : Fin 4 ≃ Fin 4) (hc' : OneCross (z ∘ σ) c') (m : Fin 4) :
    σ (m + 2) = σ m + 2 := by
  have hne : ∀ {i j : Fin 4}, i ≠ j → σ i ≠ σ j := fun h h' => h (σ.injective h')
  have h0 : c' ∈ segment ℝ (z (σ 0)) (z (σ 2)) := hc'.1 0
  have h1 : c' ∈ segment ℝ (z (σ 1)) (z (σ 3)) := hc'.1 1
  rcases pairing_cases (σ 0) (σ 1) (σ 2) (σ 3) (hne (by decide)) (hne (by decide))
    (hne (by decide)) (hne (by decide)) (hne (by decide)) (hne (by decide)) with
    ⟨e1, e2, e3, e4⟩ | ⟨hn, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
  · fin_cases m
    exacts [e1, e2, e3, e4]
  · rw [e1, e2] at h1
    exact (no_other hz hc (hne (by decide)) hn h0 h1).elim
  · rw [e1, e2, segment_symm] at h1
    exact (no_other hz hc (hne (by decide)) hn h0 h1).elim

private theorem centre_unique {z : Config 4} {c c' : P} (hz : Function.Injective z)
    (hc : OneCross z c) (hc' : ∀ m, c' ∈ segment ℝ (z m) (z (m + 2))) : c' = c := by
  obtain ⟨hu, a, κ, -, -, -, e1, e2⟩ := ray hz hc 0
  obtain ⟨hv, b, μ, -, -, -, e3, e4⟩ := ray hz hc 1
  have huv := ray_perp hz hc (i := 0) (j := 1) (by decide) (by decide)
  obtain ⟨s, -, -, hs⟩ := seg_param (hc' 0)
  obtain ⟨t, -, -, ht⟩ := seg_param (hc' 1)
  rw [e1, e2] at hs
  rw [e3, e4] at ht
  have key : ((1 - s) * a - s * κ) • oneDir z c 0 +
      (-((1 - t) * b - t * μ)) • oneDir z c 1 = 0 := by
    have := hs.symm.trans ht
    rw [← sub_eq_zero] at this
    rw [← this]
    module
  obtain ⟨k1, -⟩ := perp_coef hu hv huv key
  have : c' = c + ((1 - s) * a - s * κ) • oneDir z c 0 := by rw [hs]; module
  rw [this, k1]
  module

/-! ## The nominal plan -/

/-- The nominal plan of an Orthogonal configuration with crossing point `c`. -/
structure OnePlan (z : Config 4) (c : P) (ρ : ℝ) (d : Config 4) : Prop where
  cross : OneCross z c
  le : ∀ i, dist (z i) c ≤ ρ
  att : ∃ i, dist (z i) c = ρ
  dir : ∀ i, ∃ t : ℝ, 0 < t ∧ d i = c + t • oneDir z c i ∧ dist (d i) c = ρ

private theorem onePlan_of {z d : Config 4} (h : Orthogonal z) (hd : OrthogonalPlan z d) :
    ∃ c ρ, OnePlan z c ρ d := by
  obtain ⟨c, h0, h1, ρ, hle, hatt, hdir⟩ := hd
  refine ⟨c, ρ, oneCross_of h.1 h0 h1, hle, hatt, fun i => ?_⟩
  obtain ⟨t, ht, h2, h3⟩ := hdir i
  refine ⟨t, ht, ?_, h3⟩
  rw [h2]
  unfold oneDir
  split_ifs <;> rfl

private theorem OnePlan.out {z d : Config 4} {c : P} {ρ : ℝ} (h : OnePlan z c ρ d) :
    Orthogonal z ∧ OrthogonalPlan z d := by
  have h0 : c ∈ segment ℝ (z 0) (z 2) := h.cross.1 0
  have h1 : c ∈ segment ℝ (z 1) (z 3) := h.cross.1 1
  refine ⟨⟨h.cross.2 0 1 (by decide) (by decide), c, h0, h1⟩, c, h0, h1, ρ, h.le, h.att,
    fun i => ?_⟩
  obtain ⟨t, ht, h2, h3⟩ := h.dir i
  refine ⟨t, ht, ?_, h3⟩
  rw [h2]
  unfold oneDir
  split_ifs <;> rfl

/-- Two points of one ray at the same distance from its origin are equal. -/
private theorem ray_eq {c v : P} (hv : v ≠ 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : dist (c + s • v) c = dist (c + t • v) c) : s = t := by
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, add_sub_cancel_left, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos ht] at h
  exact mul_right_cancel₀ (norm_ne_zero_iff.2 hv) h

/-- The nominal destination of a robot does not depend on the labelling. -/
private theorem plan_unique {z d d' : Config 4} {c c' : P} {ρ ρ' : ℝ}
    (hz : Function.Injective z) (σ : Fin 4 ≃ Fin 4) (h : OnePlan z c ρ d)
    (h' : OnePlan (z ∘ σ) c' ρ' d') (m : Fin 4) : d' m = d (σ m) := by
  have hσ := partner_unique hz h.cross σ h'.cross
  have hcc : c' = c := by
    refine centre_unique hz h.cross fun m => ?_
    have := h'.cross.1 (σ.symm m)
    rw [Function.comp_apply, Function.comp_apply, hσ, Equiv.apply_symm_apply] at this
    exact this
  subst hcc
  have hρ : ρ' = ρ := by
    obtain ⟨i, hi⟩ := h.att
    obtain ⟨k, hk⟩ := h'.att
    refine le_antisymm (hk ▸ h.le (σ k)) ?_
    have := h'.le (σ.symm i)
    rw [Function.comp_apply, Equiv.apply_symm_apply] at this
    exact hi ▸ this
  subst hρ
  have hdir : oneDir (z ∘ σ) c' m = oneDir z c' (σ m) := by
    unfold oneDir
    simp only [Function.comp_apply, hσ]
  obtain ⟨t, ht, e1, e2⟩ := h.dir (σ m)
  obtain ⟨t', ht', e3, e4⟩ := h'.dir m
  rw [hdir] at e3
  have hv := (ray hz h.cross (σ m)).1
  have : t' = t := ray_eq hv ht' ht (by rw [← e3, ← e1, e2, e4])
  rw [e3, e1, this]

/-- A move of robot `m` towards its destination keeps the positions distinct and the plan. -/
private theorem plan_move {z d : Config 4} {c : P} {ρ : ℝ} (hz : Function.Injective z)
    (h : OnePlan z c ρ d) (m : Fin 4) {q : P} (hq : q ∈ segment ℝ (z m) (d m)) :
    Function.Injective (Function.update z m q) ∧ OnePlan (Function.update z m q) c ρ d := by
  by_cases hqm : q = z m
  · rw [hqm, Function.update_eq_self]
    exact ⟨hz, h⟩
  obtain ⟨hv, a, κ, ha, hκ, hpos, e1, e2⟩ := ray hz h.cross m
  obtain ⟨t, ht, e3, e4⟩ := h.dir m
  have hperp : ∀ k, k ≠ m → k ≠ m + 2 → inner ℝ (oneDir z c m) (oneDir z c k) = (0 : ℝ) :=
    fun k => ray_perp hz h.cross
  have hdirm : oneDir z c m = if z m = c then c - z (m + 2) else z m - c := rfl
  have hdir2 : oneDir z c (m + 2) = if z (m + 2) = c then c - z (m + 2 + 2) else z (m + 2) - c :=
    rfl
  generalize hvdef : oneDir z c m = v at *
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hd : ∀ {r : ℝ}, 0 ≤ r → dist (c + r • v) c = r * ‖v‖ := fun hr => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  have hρ : t * ‖v‖ = ρ := by rw [← e4, e3, hd ht.le]
  have hat : a ≤ t := by
    have := h.le m
    rw [e1, hd ha, ← hρ] at this
    exact le_of_mul_le_mul_right this hvn
  obtain ⟨θ, h0, h1, hθ⟩ := seg_param hq
  obtain ⟨b, hab, hbt, hqb⟩ : ∃ b, a ≤ b ∧ b ≤ t ∧ q = c + b • v := by
    refine ⟨a + θ * (t - a), ?_, ?_, ?_⟩
    · have := mul_nonneg h0 (sub_nonneg.2 hat); linarith
    · have := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hat); nlinarith
    · rw [hθ, e3, e1]; module
  have hab' : a < b := lt_of_le_of_ne hab fun hh => hqm (by rw [hqb, e1, hh])
  have hb : 0 < b := lt_of_le_of_lt ha hab'
  have hbκ : 0 < b + κ := by linarith
  have hne : ∀ j : Fin 4, j + 2 ≠ j := by decide
  have h22 : ∀ j : Fin 4, j + 2 + 2 = j := by decide
  have hqc : q ≠ c := fun hh => by
    have : b • v = 0 := by
      have := hqb.symm.trans hh
      simpa using this
    exact (smul_ne_zero hb.ne' hv) this
  have um : Function.update z m q m = q := Function.update_self ..
  have uo : ∀ {k}, k ≠ m → Function.update z m q k = z k := fun hk =>
    Function.update_of_ne hk ..
  -- the moved robot meets nobody
  have hoff : ∀ k, k ≠ m → q ≠ z k := by
    intro k hk hh
    by_cases hk2 : k = m + 2
    · rw [hk2, e2, hqb] at hh
      have : (b + κ) • v = 0 := by
        rw [← sub_eq_zero] at hh
        rw [← hh]; module
      exact (smul_ne_zero hbκ.ne' hv) this
    · obtain ⟨hw, r, -, -, -, -, f1, -⟩ := ray hz h.cross k
      rw [hqb, f1] at hh
      have : b • v + (-r) • oneDir z c k = 0 := by
        rw [← sub_eq_zero] at hh
        rw [← hh]; module
      exact hb.ne' (perp_coef hv hw (hperp k hk hk2) this).1
  have hinj : Function.Injective (Function.update z m q) := by
    intro i k hik
    by_cases hi : i = m <;> by_cases hk : k = m
    · rw [hi, hk]
    · rw [hi, um, uo hk] at hik
      exact (hoff k hk hik).elim
    · rw [hk, um, uo hi] at hik
      exact (hoff i hi hik.symm).elim
    · rw [uo hi, uo hk] at hik
      exact hz hik
  have hseg : c ∈ segment ℝ q (z (m + 2)) := by
    rw [segment_eq_image']
    refine ⟨b / (b + κ), ⟨div_nonneg hb.le hbκ.le, (div_le_one hbκ).2 (by linarith)⟩, ?_⟩
    have : z (m + 2) - q = (-(b + κ)) • v := by rw [e2, hqb]; module
    change q + (b / (b + κ)) • (z (m + 2) - q) = c
    rw [this, smul_smul, mul_neg, div_mul_cancel₀ _ hbκ.ne', hqb]
    module
  have hcross : OneCross (Function.update z m q) c := by
    refine ⟨fun k => ?_, fun i k hki hki' => ?_⟩
    · by_cases hk : k = m
      · rw [hk, um, uo (hne m)]
        exact hseg
      · by_cases hk2 : k = m + 2
        · rw [hk2, h22, um, uo (hne m), segment_symm]
          exact hseg
        · have hk3 : k + 2 ≠ m := fun hh => hk2 (by rw [← hh, h22])
          rw [uo hk, uo hk3]
          exact h.cross.1 k
    · have hs : ∀ i, ∃ r : ℝ, Function.update z m q (i + 2) - Function.update z m q i =
          r • (z (i + 2) - z i) := by
        have base : z (m + 2) - q = ((b + κ) / (a + κ)) • (z (m + 2) - z m) := by
          have g1 : z (m + 2) - z m = (-(a + κ)) • v := by
            rw [e2]; nth_rewrite 1 [e1]; module
          rw [g1, smul_smul, mul_neg, div_mul_cancel₀ _ hpos.ne', e2, hqb]
          module
        intro i
        by_cases hi : i = m
        · rw [hi, um, uo (hne m)]
          exact ⟨_, base⟩
        · by_cases hi2 : i = m + 2
          · rw [hi2, h22, um, uo (hne m)]
            refine ⟨(b + κ) / (a + κ), ?_⟩
            rw [← neg_sub, base]
            module
          · have hi3 : i + 2 ≠ m := fun hh => hi2 (by rw [← hh, h22])
            rw [uo hi, uo hi3]
            exact ⟨1, (one_smul ℝ _).symm⟩
      obtain ⟨r, hr⟩ := hs i
      obtain ⟨r', hr'⟩ := hs k
      have := h.cross.2 i k hki hki'
      rw [sqDot] at this ⊢
      rw [hr, hr', inner_smul_left, inner_smul_right, this]
      simp
  refine ⟨hinj, hcross, fun i => ?_, ?_, fun i => ?_⟩
  · by_cases hi : i = m
    · rw [hi, um, hqb, hd hb.le, ← hρ]
      exact mul_le_mul_of_nonneg_right hbt hvn.le
    · rw [uo hi]
      exact h.le i
  · obtain ⟨i, hi⟩ := h.att
    by_cases him : i = m
    · rw [him, e1, hd ha, ← hρ] at hi
      have := mul_right_cancel₀ hvn.ne' hi
      linarith
    · exact ⟨i, by rw [uo him]; exact hi⟩
  · obtain ⟨r, hr, f1, f2⟩ := h.dir i
    by_cases hi : i = m
    · refine ⟨t / b, div_pos ht hb, ?_, f2⟩
      have : oneDir (Function.update z m q) c i = b • v := by
        unfold oneDir
        rw [hi, um, ite_eq_right hqc, hqb]
        module
      rw [this, smul_smul, div_mul_cancel₀ _ hb.ne', hi, e3]
    · by_cases hi2 : i = m + 2
      · subst hi2
        by_cases hzc : z (m + 2) = c
        · have hzm : z m ≠ c := fun hh => hne m (hz (hzc.trans hh.symm))
          have hv' : v = z m - c := by rw [hdirm, ite_eq_right hzm]
          refine ⟨r / b, div_pos hr hb, ?_, f2⟩
          have g : oneDir (Function.update z m q) c (m + 2) = b • (c - z m) := by
            unfold oneDir
            rw [uo (hne m), ite_eq_left hzc, h22, um, hqb, hv']
            module
          rw [g, smul_smul, div_mul_cancel₀ _ hb.ne', f1, hdir2, ite_eq_left hzc, h22]
        · refine ⟨r, hr, ?_, f2⟩
          have g : oneDir (Function.update z m q) c (m + 2) = oneDir z c (m + 2) := by
            unfold oneDir
            rw [uo (hne m), ite_eq_right hzc, ite_eq_right hzc]
          rw [g]
          exact f1
      · have hi3 : i + 2 ≠ m := fun hh => hi2 (by rw [← hh, h22])
        refine ⟨r, hr, ?_, f2⟩
        have g : oneDir (Function.update z m q) c i = oneDir z c i := by
          unfold oneDir
          rw [uo hi, uo hi3]
        rw [g]
        exact f1

/-! ## Waypoints and reservations in class 1 -/

private theorem classOf_one {x : Config 4} (h : FitsClass 1 x) : classOf x = 1 := by
  unfold classOf
  exact ite_eq_left h

private theorem way_one {x : Config 4} {i : Fin 4} {w : P} (h1 : classOf x = 1) :
    Way squareVocab x i w ↔ ∃ (e : Fin 4 ≃ Fin 4) (d : Config 4) (c : P) (ρ : ℝ),
      OnePlan (x ∘ e) c ρ d ∧ w = d (e.symm i) := by
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · change PaperWaypoint x i w at h
      unfold PaperWaypoint at h
      rw [h1] at h
      obtain ⟨e, d, h2, h3, h4⟩ := h
      obtain ⟨c, ρ, hp⟩ := onePlan_of h2 h3
      exact ⟨e, d, c, ρ, hp, by simpa using h4⟩
    · exact absurd h1 h
  · rintro ⟨e, d, c, ρ, hp, hw⟩
    refine Or.inl ⟨h1, ?_⟩
    change PaperWaypoint x i w
    unfold PaperWaypoint
    rw [h1]
    exact ⟨e, d, hp.out.1, hp.out.2, by simpa using hw⟩

/-- In class 1 nothing is carried: a held endpoint is on the way to a nominal destination. -/
private theorem held_one {x : Config 4} {i : Fin 4} {p : P} (h1 : classOf x = 1) :
    Held squareVocab x i p ↔ ∃ (e : Fin 4 ≃ Fin 4) (d : Config 4) (c : P) (ρ : ℝ),
      OnePlan (x ∘ e) c ρ d ∧ p ∈ segment ℝ (x i) (d (e.symm i)) := by
  have hv : squareVocab.cls x = 1 := h1
  constructor
  · rintro (⟨w, hw, hp⟩ | ⟨h, -⟩ | ⟨h | h, -⟩)
    · obtain ⟨e, d, c, ρ, hP, rfl⟩ := (way_one h1).1 hw
      exact ⟨e, d, c, ρ, hP, hp⟩
    all_goals
      rw [hv] at h
      exact absurd h (by decide)
  · rintro ⟨e, d, c, ρ, hP, hp⟩
    exact Or.inl ⟨_, (way_one h1).2 ⟨e, d, c, ρ, hP, rfl⟩, hp⟩

private theorem update_comp (x : Config 4) (e : Fin 4 ≃ Fin 4) (j : Fin 4) (q : P) :
    Function.update x j q ∘ e = Function.update (x ∘ e) (e.symm j) q := by
  funext k
  by_cases hk : e k = j
  · subst hk
    simp
  · have : k ≠ e.symm j := fun h => hk (by rw [h, Equiv.apply_symm_apply])
    rw [Function.comp_apply, Function.update_of_ne hk, Function.update_of_ne this]
    rfl

/-- One held move in class 1: the positions stay distinct and the plan is unchanged. -/
private theorem move_one {x d : Config 4} {e : Fin 4 ≃ Fin 4} {c : P} {ρ : ℝ} {j : Fin 4}
    {p q : P} (hx : Function.Injective x) (hP : OnePlan (x ∘ e) c ρ d)
    (hp : p ∈ segment ℝ (x j) (d (e.symm j))) (hq : q ∈ segment ℝ (x j) p) :
    Function.Injective (Function.update x j q) ∧ OnePlan (Function.update x j q ∘ e) c ρ d ∧
      classOf (Function.update x j q) = 1 := by
  have hq' : q ∈ segment ℝ ((x ∘ e) (e.symm j)) (d (e.symm j)) := by
    rw [Function.comp_apply, Equiv.apply_symm_apply]
    exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hp hq
  obtain ⟨h1, h2⟩ := plan_move (hx.comp e.injective) hP (e.symm j) hq'
  rw [← update_comp] at h1 h2
  refine ⟨?_, h2, classOf_one ⟨e, h2.out.1⟩⟩
  have := h1.comp e.symm.injective
  have he : (Function.update x j q ∘ e) ∘ e.symm = Function.update x j q := by
    funext k; simp
  rwa [he] at this

/-- The rest of a move: if `q` is on the way to `p` and `p` on the way to `w`, then `p` is on the
way from `q` to `w`. -/
private theorem mem_rest {a p q w : P} (hp : p ∈ segment ℝ a w) (hq : q ∈ segment ℝ a p) :
    p ∈ segment ℝ q w :=
  ucf_segment_rest hp hq

/-! ## The three proof tasks of class 1 -/

/-- In the Orthogonal class every robot has a waypoint, and every waypoint is nominal. -/
theorem squareVocab_way_one : WayAt squareVocab 1 := by
  intro x i hx h1
  have h1' : classOf x = 1 := h1
  refine ⟨?_, ?_⟩
  · obtain ⟨e, d, h2, h3⟩ := paper_plan_exists hx
    rw [h1'] at h2 h3
    obtain ⟨c, ρ, hP⟩ := onePlan_of h2 h3
    exact ⟨_, (way_one h1').2 ⟨e, d, c, ρ, hP, rfl⟩⟩
  · rintro w (⟨-, h⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd h1 h

/-- In the Orthogonal class a held move causes no collision, and the class stays Orthogonal. -/
theorem squareVocab_step_one : StepAt squareVocab 1 := by
  intro x j p q hx h1 hp hq
  obtain ⟨e, d, c, ρ, hP, hp'⟩ := (held_one h1).1 hp
  obtain ⟨h2, -, h3⟩ := move_one hx hP hp' hq
  exact ⟨h2, Or.inl (le_of_eq h3)⟩

/-- In the Orthogonal class a held move keeps the reservations of all robots held. -/
theorem squareVocab_keep_one : KeepAt squareVocab 1 := by
  intro x j p q hx h1 hp hq
  obtain ⟨e, d, c, ρ, hP, hp'⟩ := (held_one h1).1 hp
  obtain ⟨-, h2, h3⟩ := move_one hx hP hp' hq
  refine ⟨(held_one h3).2 ⟨e, d, c, ρ, h2, ?_⟩, fun i p' hij hi => ?_⟩
  · rw [Function.update_self]
    exact mem_rest hp' hq
  · obtain ⟨e', d', c', ρ', hP', hi'⟩ := (held_one h1).1 hi
    refine (held_one h3).2 ⟨e, d, c, ρ, h2, ?_⟩
    rw [Function.update_of_ne hij]
    have he : (x ∘ e) ∘ (e'.trans e.symm) = x ∘ e' := by funext k; simp
    have := plan_unique (hx.comp e.injective) (e'.trans e.symm) hP (he.symm ▸ hP') (e'.symm i)
    rw [Equiv.trans_apply, Equiv.apply_symm_apply] at this
    rwa [this] at hi'

end MobilityMatters.Survey.UniformCircleFormation.SquarePolicyTwo
