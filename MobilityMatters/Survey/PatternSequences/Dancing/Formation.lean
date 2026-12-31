module

public import MobilityMatters.Survey.PatternSequences.DancingSequentialModel
public import MobilityMatters.Plane.FrameDist
public import MobilityMatters.Survey.PatternSequences.Goal
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/-!
# The formation step of universal dancing with three leaders (hub task #6860)

Piece 1 of the proof of [Feletti2026Dancing] Theorem 2 (p. 16) by a **variant of the paper's
algorithm** (contract and ruling on #6843). It replaces the paper's Phases 1 and 2 (Sec. 3.3 and 3.4,
pp. 13-15) by one rule without a smallest enclosing circle, because the written proof has a gap there
(Sec. 3.4.2, p. 15, and Lemma 7, p. 22: see `DancingSequentialModel.lean`).

This file has no survey row and does not prove Theorem 2. The counter, the start and the periodic
reset are the next piece (#6862).

**The rule** (`Allowed`). The pattern is a multiset `F` of `n ≥ 3` points; `A`, `B`, `C` are the points of
the three leaders.
* *One-point pattern*: every robot that is not at `A` walks to `A`.
* Otherwise the robots fix three vertices `a ≠ b`, `c` of `F` from `F` alone (`anchor`), such that a
  similarity is known on `F` when it is known on them: `c` is off the line `ab` if `F` has such a vertex.
  `A` never moves.
  1. If `A = B`, the second leader walks to any other point. Nobody else moves.
  2. If no similarity takes `a, b, c` to `A, B, C`, the third leader walks to the nearest image of `c`
     under the similarities with `a ↦ A`, `b ↦ B` (at most two points, one for each reflection). Nobody
     else moves.
  3. Otherwise the other robots fill the images of the other vertices: a robot at an oversaturated
     point walks to the nearest point that lacks a robot. The paper has this rule for patterns with
     two or three points (Sec. 3.4.1, p. 13).

Two points are more precise than plan H of #6843: the third leader takes the *nearest* image, so the
side of `AB` is not mentioned, and the other robots wait until the third leader has arrived.

**Why it ends** (`rk_step`). Each walk lowers a rank in `ℕ ×ₗ ℕ ×ₗ ℕ`: the stage, then the number of
missing robots, then the sum of the rounded distances to the nearest free point. The adversary may
stop a robot anywhere after one unit (p. 5, with the least distance scaled to `1`).

**For the next piece.** `QuietObs` is the end of the formation as a robot tests it in its own frame
(`quietObs_im`); `exists_formed` needs rounds of the rule only until then; `engine_round` reads a round
of the engine for any program, colours included; `stp_of_dest` turns it into a round of the rule when
the computed target is `dest`. The similarity lemmas and the engine step are restated from
`UniversalPatternFormation/Rows/Sequential.lean`, which may not be imported because it is a row file.

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| the rule, in place of Phases 1 and 2, pp. 13-15 | `Allowed` | DEFINED (a variant, not the paper's rule) |
| three vertices of the pattern that fix its copy | `exists_anchor` | PROVED |
| robots without a common frame can follow the rule (model, p. 5) | `allowed_im_iff`, `quietObs_im` | PROVED |
| where the rule lets nobody walk, the pattern is formed | `similar_of_quiet` | PROVED |
| each walk lowers the rank, for all stops | `rk_step` | PROVED |
| from any configuration with three leaders the pattern is formed | `forms`, `exists_formed` | PROVED (for the variant rule) |
| rounds of the rule exist in every configuration | `exists_stp` | PROVED |
| a round of the engine of `model_dancing_sequential` | `engine_round`, `stp_of_dest` | PROVED |
| the paper's Phases 1 and 2, and their epochs (Lemmas 8-11, p. 23) | none | NOT STATED |
| Theorem 2, p. 16 | `DancingSequentialModel.Theorem2` | STATED ONLY |
-/

namespace MobilityMatters.Survey.PatternSequences.Dancing.Formation

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Specs (IsSimilarity SimilarTo)
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.PatternSequences.DancingSequentialModel
open Classical

noncomputable section

/-! ## Similarities (restated from `UniversalPatternFormation/Rows/Sequential.lean`) -/

/-- The composition of two similarities is a similarity. -/
theorem sim_comp {φ σ : P → P} (hφ : IsSimilarity φ) (hσ : IsSimilarity σ) :
    IsSimilarity (φ ∘ σ) := by
  obtain ⟨r, hr, hd⟩ := hφ
  obtain ⟨r', hr', hd'⟩ := hσ
  exact ⟨r * r', mul_pos hr hr', fun x y => by simp only [Function.comp, hd, hd']; ring⟩

/-- A similarity is injective. -/
theorem sim_inj {φ : P → P} (h : IsSimilarity φ) : Function.Injective φ := by
  obtain ⟨r, hr, hd⟩ := h
  intro x y hxy
  have h1 := hd x y
  rw [hxy, dist_self] at h1
  exact dist_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left hr.ne')

/-- A similarity has an inverse, which is a similarity. -/
theorem sim_inverse {φ : P → P} (h : IsSimilarity φ) :
    ∃ ψ, IsSimilarity ψ ∧ (∀ x, ψ (φ x) = x) ∧ ∀ x, φ (ψ x) = x := by
  have hinj := sim_inj h
  obtain ⟨r, hr, hd⟩ := h
  have hs : Function.Surjective φ := by
    have hiso : Isometry (fun x => r⁻¹ • φ x) := by
      refine Isometry.of_dist_eq fun x y => ?_
      rw [dist_smul₀, hd, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), ← mul_assoc,
        inv_mul_cancel₀ hr.ne', one_mul]
    let E := (hiso.affineIsometryOfStrictConvexSpace).toAffineIsometryEquiv rfl
    intro y
    obtain ⟨x, hx⟩ := E.surjective (r⁻¹ • y)
    have h : r⁻¹ • φ x = r⁻¹ • y := hx
    exact ⟨x, smul_right_injective P (inv_ne_zero hr.ne') h⟩
  choose ψ hψ using hs
  refine ⟨ψ, ⟨r⁻¹, inv_pos.2 hr, fun x y => ?_⟩, fun x => hinj (hψ _), hψ⟩
  have h1 := hd (ψ x) (ψ y)
  rw [hψ, hψ] at h1
  rw [h1, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]

/-- Two distinct points can be sent to two distinct points by a similarity. -/
theorem sim_exists {a b p q : P} (hab : a ≠ b) (hpq : p ≠ q) :
    ∃ σ, IsSimilarity σ ∧ σ a = p ∧ σ b = q := by
  let e : ℂ ≃ₗᵢ[ℝ] P := Complex.orthonormalBasisOneI.repr
  let k : ℂ := (e.symm q - e.symm p) / (e.symm b - e.symm a)
  have h1 : e.symm b - e.symm a ≠ 0 := sub_ne_zero.2 (e.symm.injective.ne hab.symm)
  have h2 : e.symm q - e.symm p ≠ 0 := sub_ne_zero.2 (e.symm.injective.ne hpq.symm)
  refine ⟨fun x => e (e.symm p + k * (e.symm x - e.symm a)),
    ⟨‖k‖, norm_pos_iff.2 (div_ne_zero h2 h1), fun x y => ?_⟩, ?_, ?_⟩
  · have h3 : e.symm p + k * (e.symm x - e.symm a) - (e.symm p + k * (e.symm y - e.symm a)) =
        k * (e.symm x - e.symm y) := by ring
    rw [e.dist_map, dist_eq_norm, h3, norm_mul, ← dist_eq_norm, e.symm.dist_map]
  · simp
  · simp only [k]
    rw [div_mul_cancel₀ _ h1]
    simp

/-- `w` lies on the segment from `x` to `y`, said with distances. -/
def Btw (x w y : P) : Prop := dist x w + dist w y = dist x y

/-- Two circles with distinct centres meet in finitely many points. -/
theorem circles_finite {p q : P} (hpq : p ≠ q) (a b : ℝ) :
    {τ : P | dist τ p = a ∧ dist τ q = b}.Finite := by
  by_cases h : ∃ c d : P, c ≠ d ∧ (dist c p = a ∧ dist c q = b) ∧ (dist d p = a ∧ dist d q = b)
  · obtain ⟨c, d, hcd, hc, hd⟩ := h
    refine (Set.toFinite {c, d}).subset fun τ hτ => ?_
    exact EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hpq hcd
      hc.1 hd.1 hτ.1 hc.2 hd.2 hτ.2
  · refine Set.Subsingleton.finite fun c hc d hd => ?_
    by_contra hcd
    exact h ⟨c, d, hcd, hc, hd⟩

/-! ## Three vertices that fix the copy -/

/-- The squared distance in coordinates. -/
theorem sq_dist (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 :=
  MobilityMatters.Survey.PatternSequences.sq_dist_coord x y

/-- Twice the signed area of the triangle `a b c`; it is `0` when the points are on one line. -/
def cr (a b c : P) : ℝ := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- Heron: the squared area is a function of the distances. -/
theorem cr_sq (a b c : P) : 4 * cr a b c ^ 2 = 4 * dist a b ^ 2 * dist a c ^ 2 -
    (dist a b ^ 2 + dist a c ^ 2 - dist b c ^ 2) ^ 2 := by
  simp only [sq_dist, cr]
  ring

/-- A similarity keeps three points on one line, and only those. -/
theorem cr_sim {σ : P → P} (h : IsSimilarity σ) (a b c : P) :
    cr (σ a) (σ b) (σ c) = 0 ↔ cr a b c = 0 := by
  obtain ⟨r, hr, hd⟩ := h
  have h1 : cr (σ a) (σ b) (σ c) ^ 2 = r ^ 4 * cr a b c ^ 2 := by
    have h2 := cr_sq (σ a) (σ b) (σ c)
    have h3 := cr_sq a b c
    rw [hd, hd, hd] at h2
    linear_combination (1 / 4 : ℝ) * h2 - (r ^ 4 / 4) * h3
  constructor
  · intro h
    rw [h] at h1
    have : cr a b c ^ 2 = 0 := by
      have h4 : r ^ 4 * cr a b c ^ 2 = 0 := by rw [← h1]; ring
      exact (mul_eq_zero.1 h4).resolve_left (pow_pos hr 4).ne'
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  · intro h
    rw [h] at h1
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (h1.trans (by ring))

/-- Two points with the same distances to `a` and `b`: their difference is orthogonal to `b - a`. -/
theorem orth {a b p q : P} (h1 : dist p a = dist q a) (h2 : dist p b = dist q b) :
    (b 0 - a 0) * (p 0 - q 0) + (b 1 - a 1) * (p 1 - q 1) = 0 := by
  have h3 := sq_dist p a
  have h4 := sq_dist q a
  have h5 := sq_dist p b
  have h6 := sq_dist q b
  rw [h1] at h3
  rw [h2] at h5
  linear_combination (1 / 2 : ℝ) * (h5 - h6 - h3 + h4)

/-- Two points with equal coordinates are equal. -/
theorem ext_P {p q : P} (h0 : p 0 - q 0 = 0) (h1 : p 1 - q 1 = 0) : p = q := by
  ext i
  fin_cases i
  · exact sub_eq_zero.1 h0
  · exact sub_eq_zero.1 h1

/-- The distances to three points that are not on one line fix a point. -/
theorem eq_of_three {a b c p q : P} (hc : cr a b c ≠ 0) (h1 : dist p a = dist q a)
    (h2 : dist p b = dist q b) (h3 : dist p c = dist q c) : p = q := by
  have h4 := orth h1 h2
  have h5 := orth h1 h3
  refine ext_P ((mul_eq_zero.1 ?_).resolve_left hc) ((mul_eq_zero.1 ?_).resolve_left hc)
  · unfold cr
    linear_combination (c 1 - a 1) * h4 - (b 1 - a 1) * h5
  · unfold cr
    linear_combination (b 0 - a 0) * h5 - (c 0 - a 0) * h4

/-- The distances to two points fix a point of the line through them. -/
theorem eq_of_line {a b p q : P} (hab : a ≠ b) (hp : cr a b p = 0) (hq : cr a b q = 0)
    (h1 : dist p a = dist q a) (h2 : dist p b = dist q b) : p = q := by
  have h4 := orth h1 h2
  have h5 : (b 0 - a 0) * (p 1 - q 1) - (b 1 - a 1) * (p 0 - q 0) = 0 := by
    unfold cr at hp hq
    linear_combination hp - hq
  have hn : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 ≠ 0 := by
    rw [← sq_dist]
    exact pow_ne_zero 2 (dist_ne_zero.2 hab.symm)
  refine ext_P ((mul_eq_zero.1 ?_).resolve_left hn) ((mul_eq_zero.1 ?_).resolve_left hn)
  · linear_combination (b 0 - a 0) * h4 - (b 1 - a 1) * h5
  · linear_combination (b 1 - a 1) * h4 + (b 0 - a 0) * h5

/-- All vertices of `F` coincide. -/
def OnePoint (F : Multiset P) : Prop := ∀ u ∈ F, ∀ v ∈ F, u = v

/-- `v = (a, b, c)` are three vertices of `F` (with multiplicity), `a ≠ b`, and a similarity is known
on all of `F` when it is known on them. -/
def Anchor (F : Multiset P) (v : P × P × P) : Prop :=
  ({v.1, v.2.1, v.2.2} : Multiset P) ≤ F ∧ v.1 ≠ v.2.1 ∧
    ∀ σ τ : P → P, IsSimilarity σ → IsSimilarity τ → σ v.1 = τ v.1 → σ v.2.1 = τ v.2.1 →
      σ v.2.2 = τ v.2.2 → ∀ u ∈ F, σ u = τ u

/-- Similarities that agree on two different points have the same factor. -/
theorem same_dist {σ τ : P → P} (hσ : IsSimilarity σ) (hτ : IsSimilarity τ) {a b : P}
    (hab : a ≠ b) (ha : σ a = τ a) (hb : σ b = τ b) (x y : P) :
    dist (σ x) (σ y) = dist (τ x) (τ y) := by
  obtain ⟨r, hr, hd⟩ := hσ
  obtain ⟨s, hs, he⟩ := hτ
  have h := hd a b
  rw [ha, hb, he] at h
  rw [hd, he, mul_right_cancel₀ (dist_ne_zero.2 hab) h]

/-- **A pattern of three or more vertices, not all equal, has an anchor.** -/
theorem exists_anchor {F : Multiset P} (h3 : 3 ≤ F.card) (h1 : ¬ OnePoint F) :
    ∃ v, Anchor F v := by
  unfold OnePoint at h1
  push Not at h1
  obtain ⟨a, ha, b, hb, hab⟩ := h1
  by_cases h : ∃ c ∈ F, cr a b c ≠ 0
  · obtain ⟨c, hc, hcr⟩ := h
    have hac : a ≠ c := by rintro rfl; exact hcr (by simp [cr])
    have hbc : b ≠ c := by rintro rfl; exact hcr (by simp [cr]; ring)
    refine ⟨(a, b, c), ?_, hab, fun σ τ hσ hτ h1 h2 h3 u _ => ?_⟩
    · refine (Multiset.le_iff_subset (by simp [hab, hac, hbc])).2 fun x hx => ?_
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · have hd := same_dist hσ hτ hab h1 h2
      dsimp only at h1 h2 h3
      refine eq_of_three (a := σ a) (b := σ b) (c := σ c) (fun h => hcr ((cr_sim hσ _ _ _).1 h))
        ?_ ?_ ?_
      · rw [hd, h1]
      · rw [hd, h2]
      · rw [hd, h3]
  · push Not at h
    have hle : ({a, b} : Multiset P) ≤ F := by
      refine (Multiset.le_iff_subset (by simp [hab])).2 fun x hx => ?_
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    obtain ⟨G, rfl⟩ := Multiset.le_iff_exists_add.1 hle
    have hG : 0 < G.card := by
      simp only [Multiset.card_add, Multiset.insert_eq_cons, Multiset.card_cons,
        Multiset.card_singleton] at h3
      omega
    obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.1 hG
    refine ⟨(a, b, c), ?_, hab, fun σ τ hσ hτ h1 h2 _ u hu => ?_⟩
    · show ({a, b, c} : Multiset P) ≤ _
      have : ({a, b, c} : Multiset P) = {a, b} + {c} := rfl
      rw [this]
      exact add_le_add_right (Multiset.singleton_le.2 hc) _
    · have hd := same_dist hσ hτ hab h1 h2
      dsimp only at h1 h2
      refine eq_of_line (a := σ a) (b := σ b) ((sim_inj hσ).ne hab) ((cr_sim hσ _ _ _).2 (h u hu))
        ?_ ?_ ?_
      · rw [h1, h2]
        exact (cr_sim hτ _ _ _).2 (h u hu)
      · rw [hd, h1]
      · rw [hd, h2]

/-- The three vertices of the leaders, chosen from the pattern alone, so all robots agree. -/
def anchor (F : Multiset P) : P × P × P := if h : ∃ v, Anchor F v then choose h else (0, 0, 0)

/-- The chosen vertices are an anchor. -/
theorem anchor_spec {F : Multiset P} (h3 : 3 ≤ F.card) (h1 : ¬ OnePoint F) :
    Anchor F (anchor F) := by
  have h := exists_anchor h3 h1
  unfold anchor
  rw [dite_eq_left h]
  exact choose_spec h

/-- The vertices of the robots that are not leaders. -/
def others (F : Multiset P) : Multiset P := F - {(anchor F).1, (anchor F).2.1, (anchor F).2.2}

/-! ## The rule -/

/-- What the rule reads: the points of the three leaders, and the points of the other robots. -/
structure Obs where
  /-- the point of the first leader -/
  a : P
  /-- the point of the second leader -/
  b : P
  /-- the point of the third leader -/
  c : P
  /-- the points of the robots that are not leaders -/
  rest : Multiset P

/-- The points of all robots. -/
def Obs.all (o : Obs) : Multiset P := o.a ::ₘ o.b ::ₘ o.c ::ₘ o.rest

/-- The observation in other coordinates. -/
def Obs.map (φ : P → P) (o : Obs) : Obs := ⟨φ o.a, φ o.b, φ o.c, o.rest.map φ⟩

/-- The role of a robot. -/
inductive Role
  /-- the first leader -/
  | first
  /-- the second leader -/
  | second
  /-- the third leader -/
  | third
  /-- not a leader -/
  | other

/-- **Filling** the places `M` by robots at `R`: a robot at an oversaturated point `x` may walk to
the nearest point `y` that lacks a robot. -/
def Fill (M R : Multiset P) (x y : P) : Prop :=
  x ∈ R - M ∧ y ∈ M - R ∧ ∀ z ∈ M - R, dist x y ≤ dist x z

/-- `σ` puts the first two vertices of the anchor on the first two leaders. -/
def Copy (F : Multiset P) (o : Obs) (σ : P → P) : Prop :=
  IsSimilarity σ ∧ σ (anchor F).1 = o.a ∧ σ (anchor F).2.1 = o.b

/-- The places for the third leader: the images of the third vertex (at most two points). -/
def Cand (F : Multiset P) (o : Obs) : Set P := {y | ∃ σ, Copy F o σ ∧ σ (anchor F).2.2 = y}

/-- **The formation rule**: `Allowed F o r x y` says that a robot of role `r` at the point `x` may
walk to `y`, when the pattern is `F` and the robots stand as `o` says. -/
def Allowed (F : Multiset P) (o : Obs) (r : Role) (x y : P) : Prop :=
  if OnePoint F then Fill (Multiset.replicate F.card o.a) o.all x y
  else match r with
    | .first => False
    | .second => o.a = o.b ∧ y ≠ x
    | .third => o.a ≠ o.b ∧ o.c ∉ Cand F o ∧ y ∈ Cand F o ∧ ∀ z ∈ Cand F o, dist x y ≤ dist x z
    | .other => ∃ σ, Copy F o σ ∧ σ (anchor F).2.2 = o.c ∧ Fill ((others F).map σ) o.rest x y

/-- **The end of the formation**, as a robot can test it: the rule lets no robot walk. -/
def QuietObs (F : Multiset P) (o : Obs) : Prop :=
  (∀ y, ¬ Allowed F o .first o.a y) ∧ (∀ y, ¬ Allowed F o .second o.b y) ∧
    (∀ y, ¬ Allowed F o .third o.c y) ∧ ∀ x ∈ o.rest, ∀ y, ¬ Allowed F o .other x y

/-- The target of a robot: an allowed point, or its own point if there is none. -/
def dest (F : Multiset P) (o : Obs) (r : Role) (x : P) : P :=
  if h : ∃ y, Allowed F o r x y then choose h else x

/-! ## The rule commutes with similarities -/

/-- An injective map commutes with the difference of multisets. -/
theorem map_sub_inj {φ : P → P} (h : Function.Injective φ) (M R : Multiset P) :
    M.map φ - R.map φ = (M - R).map φ := by
  induction R using Multiset.induction_on generalizing M with
  | empty => simp
  | cons x R ih => rw [Multiset.map_cons, Multiset.sub_cons, Multiset.sub_cons,
      ← Multiset.map_erase _ h, ih]

/-- Filling commutes with similarities. -/
theorem fill_im {φ : P → P} (h : IsSimilarity φ) {M R : Multiset P} {x y : P}
    (H : Fill M R x y) : Fill (M.map φ) (R.map φ) (φ x) (φ y) := by
  obtain ⟨h1, h2, h3⟩ := H
  unfold Fill
  rw [map_sub_inj (sim_inj h), map_sub_inj (sim_inj h)]
  refine ⟨Multiset.mem_map_of_mem _ h1, Multiset.mem_map_of_mem _ h2, fun z hz => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
  obtain ⟨r, hr, hd⟩ := h
  rw [hd, hd]
  exact mul_le_mul_of_nonneg_left (h3 w hw) hr.le

/-- Copies commute with similarities. -/
theorem copy_im {φ : P → P} (h : IsSimilarity φ) {F : Multiset P} {o : Obs} {σ : P → P}
    (H : Copy F o σ) : Copy F (o.map φ) (φ ∘ σ) :=
  ⟨sim_comp h H.1, congrArg φ H.2.1, congrArg φ H.2.2⟩

/-- Back to the old coordinates. -/
theorem obs_inv {φ ψ : P → P} (hl : ∀ x, ψ (φ x) = x) (o : Obs) : (o.map φ).map ψ = o := by
  cases o
  simp [Obs.map, Multiset.map_map, hl]

/-- The places of the third leader commute with similarities. -/
theorem cand_im {φ : P → P} (h : IsSimilarity φ) {F : Multiset P} {o : Obs} {y : P} :
    φ y ∈ Cand F (o.map φ) ↔ y ∈ Cand F o := by
  constructor
  · rintro ⟨σ, hσ, hy⟩
    obtain ⟨ψ, hψ, hl, -⟩ := sim_inverse h
    refine ⟨ψ ∘ σ, ?_, ?_⟩
    · have := copy_im hψ hσ
      rwa [obs_inv hl] at this
    · rw [Function.comp_apply, hy, hl]
  · rintro ⟨σ, hσ, hy⟩
    exact ⟨φ ∘ σ, copy_im h hσ, congrArg φ hy⟩

/-- All points in other coordinates. -/
theorem all_map (φ : P → P) (o : Obs) : (o.map φ).all = o.all.map φ := by
  simp [Obs.all, Obs.map]

/-- **The rule commutes with similarities**, one direction. -/
theorem allowed_im {φ : P → P} (h : IsSimilarity φ) {F : Multiset P} {o : Obs} {r : Role} {x y : P}
    (H : Allowed F o r x y) : Allowed F (o.map φ) r (φ x) (φ y) := by
  unfold Allowed at H ⊢
  split_ifs at H ⊢ with h1
  · have := fill_im h H
    rwa [Multiset.map_replicate, ← all_map] at this
  · cases r with
    | first => exact H
    | second => exact ⟨congrArg φ H.1, (sim_inj h).ne H.2⟩
    | third =>
      obtain ⟨h2, h3, h4, h5⟩ := H
      refine ⟨(sim_inj h).ne h2, fun h => h3 ((cand_im ‹_›).1 h), (cand_im h).2 h4, fun z hz => ?_⟩
      obtain ⟨ψ, -, -, hr⟩ := sim_inverse h
      rw [← hr z] at hz ⊢
      have h6 := h5 _ ((cand_im h).1 hz)
      obtain ⟨r, hr, hd⟩ := h
      rw [hd, hd]
      exact mul_le_mul_of_nonneg_left h6 hr.le
    | other =>
      obtain ⟨σ, h2, h3, h4⟩ := H
      refine ⟨φ ∘ σ, copy_im h h2, congrArg φ h3, ?_⟩
      have := fill_im h h4
      rwa [Multiset.map_map] at this

/-- **The rule commutes with similarities**: a robot may compute it in its own frame. -/
theorem allowed_im_iff {φ : P → P} (h : IsSimilarity φ) {F : Multiset P} {o : Obs} {r : Role}
    {x y : P} : Allowed F (o.map φ) r (φ x) (φ y) ↔ Allowed F o r x y := by
  refine ⟨fun H => ?_, allowed_im h⟩
  obtain ⟨ψ, hψ, hl, -⟩ := sim_inverse h
  have := allowed_im hψ H
  rwa [obs_inv hl, hl, hl] at this

/-- The end of the formation can be tested in every frame. -/
theorem quietObs_im {φ : P → P} (h : IsSimilarity φ) {F : Multiset P} {o : Obs} :
    QuietObs F (o.map φ) ↔ QuietObs F o := by
  have key : ∀ r x, (∀ y, ¬ Allowed F (o.map φ) r (φ x) y) ↔ ∀ y, ¬ Allowed F o r x y := by
    intro r x
    obtain ⟨ψ, -, -, hr⟩ := sim_inverse h
    refine ⟨fun H y hy => H _ (allowed_im h hy), fun H y hy => H (ψ y) ?_⟩
    rw [← hr y] at hy
    exact (allowed_im_iff h).1 hy
  unfold QuietObs
  refine and_congr (key _ _) (and_congr (key _ _) (and_congr (key _ _) ?_))
  constructor
  · exact fun H x hx => (key _ x).1 (H _ (Multiset.mem_map_of_mem _ hx))
  · intro H x hx
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hx
    exact (key _ w).2 (H w hw)

/-! ## Targets exist -/

/-- Different multisets of one size: something is missing. -/
theorem exists_gap {M R : Multiset P} (hc : M.card = R.card) (h : M ≠ R) : ∃ y, y ∈ M - R := by
  by_contra H
  push Not at H
  have h0 : M - R = 0 := Multiset.eq_zero_of_forall_notMem H
  exact h (Multiset.eq_of_le_of_card_le (tsub_eq_zero_iff_le.1 h0) hc.ge)

/-- An oversaturated point has a target. -/
theorem fill_target {M R : Multiset P} (hc : M.card = R.card) {x : P} (hx : x ∈ R - M) :
    ∃ y, Fill M R x y := by
  have hne : M ≠ R := by
    rintro rfl
    simp at hx
  obtain ⟨y, hy, hm⟩ := Set.exists_min_image {y | y ∈ M - R} (dist x)
    ((M - R).toFinset.finite_toSet.subset fun y hy => by simpa using hy) (exists_gap hc hne)
  exact ⟨y, hx, hy, hm⟩

/-- When nothing is allowed, the places are filled. -/
theorem fill_done {M R : Multiset P} (hc : M.card = R.card) (h : ∀ x ∈ R, ∀ y, ¬ Fill M R x y) :
    M = R := by
  by_contra hne
  obtain ⟨x, hx⟩ := exists_gap hc.symm (Ne.symm hne)
  obtain ⟨y, hy⟩ := fill_target hc hx
  exact h x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx) y hy

/-- Two different points for the leaders allow a copy of the pattern. -/
theorem cand_nonempty {F : Multiset P} (hA : Anchor F (anchor F)) {o : Obs} (h : o.a ≠ o.b) :
    (Cand F o).Nonempty := by
  obtain ⟨σ, h1, h2, h3⟩ := sim_exists hA.2.1 h
  exact ⟨_, σ, ⟨h1, h2, h3⟩, rfl⟩

/-- The third leader has finitely many places. -/
theorem cand_finite {F : Multiset P} (hA : Anchor F (anchor F)) {o : Obs} (h : o.a ≠ o.b) :
    (Cand F o).Finite := by
  obtain ⟨σ, h1, h2, h3⟩ := sim_exists hA.2.1 h
  refine (circles_finite h (dist (σ (anchor F).2.2) (σ (anchor F).1))
    (dist (σ (anchor F).2.2) (σ (anchor F).2.1))).subset ?_
  rintro _ ⟨τ, ⟨h4, h5, h6⟩, rfl⟩
  have hd := same_dist h4 h1 hA.2.1 (h5.trans h2.symm) (h6.trans h3.symm)
  exact ⟨by rw [← hd, h5], by rw [← hd, h6]⟩

/-! ## The rank -/

/-- A walk of at least one unit towards a nearest point of `U` lowers the rounded distance to
`U`. -/
theorem near_step {U : Set P} {x x' y : P} (hy : y ∈ U) (hm : ∀ z ∈ U, dist x y ≤ dist x z)
    (hb : Btw x x' y) (h1 : 1 ≤ dist x x') :
    ⌊Metric.infDist x' U⌋₊ < ⌊Metric.infDist x U⌋₊ := by
  have h2 : dist x y ≤ Metric.infDist x U := (Metric.le_infDist ⟨y, hy⟩).2 fun z hz => hm _ hz
  have h3 : Metric.infDist x' U ≤ dist x' y := Metric.infDist_le_dist_of_mem hy
  unfold Btw at hb
  have h4 : Metric.infDist x' U + 1 ≤ Metric.infDist x U := by linarith
  have h5 := Nat.floor_mono h4
  rw [Nat.floor_add_one Metric.infDist_nonneg] at h5
  omega

/-- A sum over the robots falls when the term of the robot that moved falls. -/
theorem sum_step {R : Multiset P} {x x' : P} (hx : x ∈ R) {f : P → ℕ} (h : f x' < f x) :
    ((x' ::ₘ R.erase x).map f).sum < (R.map f).sum := by
  conv_rhs => rw [← Multiset.cons_erase hx]
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
  exact Nat.add_lt_add_right h _

/-- How far the robots at `R` are from filling the places `M`: the number of missing robots, then
the sum of the rounded distances to the points that lack a robot. -/
def fillRank (M R : Multiset P) : ℕ ×ₗ ℕ :=
  toLex ((M - R).card, (R.map fun z => ⌊Metric.infDist z {y | y ∈ M - R}⌋₊).sum)

/-- **A filling move lowers the rank**, wherever the robot is stopped. -/
theorem fillRank_step {M R : Multiset P} {x x' y : P} (h : Fill M R x y) (hb : Btw x x' y)
    (hs : x' = y ∨ 1 ≤ dist x x') : fillRank M (x' ::ₘ R.erase x) < fillRank M R := by
  obtain ⟨hx, hy, hm⟩ := h
  have hxR : x ∈ R := Multiset.mem_of_le (Multiset.sub_le_self _ _) hx
  have hle : M - (x' ::ₘ R.erase x) ≤ M - R := by
    rw [Multiset.le_iff_count]
    intro z
    rw [Multiset.count_sub, Multiset.count_sub, Multiset.count_cons]
    by_cases hz : z = x
    · subst hz
      rw [Multiset.count_erase_self]
      have := Multiset.mem_sub.1 hx
      omega
    · rw [Multiset.count_erase_of_ne hz]
      omega
  unfold fillRank
  rw [Prod.Lex.toLex_lt_toLex]
  by_cases he : M - (x' ::ₘ R.erase x) = M - R
  · right
    refine ⟨congrArg Multiset.card he, ?_⟩
    have hx' : x' ≠ y := by
      rintro rfl
      have h1 := Multiset.mem_sub.1 hy
      have h2 := congrArg (Multiset.count x') he
      have hne : x' ≠ x := by
        rintro rfl
        have := Multiset.mem_sub.1 hx
        omega
      rw [Multiset.count_sub, Multiset.count_sub, Multiset.count_cons_self,
        Multiset.count_erase_of_ne hne] at h2
      omega
    dsimp only
    rw [he]
    exact sum_step hxR (near_step (U := {y | y ∈ M - R}) hy hm hb (hs.resolve_left hx'))
  · exact Or.inl (Multiset.card_lt_card (lt_of_le_of_ne hle he))

/-- The places of the robots that are not leaders, once the copy is fixed. -/
def places (F : Multiset P) (o : Obs) : Multiset P :=
  if h : ∃ σ, Copy F o σ ∧ σ (anchor F).2.2 = o.c then (others F).map (choose h) else 0

/-- The places do not depend on the similarity that gives them. -/
theorem places_eq {F : Multiset P} (hA : Anchor F (anchor F)) {o : Obs} {σ : P → P}
    (h : Copy F o σ) (hc : σ (anchor F).2.2 = o.c) : places F o = (others F).map σ := by
  have hex : ∃ σ, Copy F o σ ∧ σ (anchor F).2.2 = o.c := ⟨σ, h, hc⟩
  unfold places
  rw [dite_eq_left hex]
  obtain ⟨h1, h2⟩ := choose_spec hex
  refine Multiset.map_congr rfl fun u hu => ?_
  exact hA.2.2 _ _ h1.1 h.1 (h1.2.1.trans h.2.1.symm) (h1.2.2.trans h.2.2.symm)
    (h2.trans hc.symm) u (Multiset.mem_of_le (Multiset.sub_le_self _ _) hu)

/-- **The rank of a configuration**: the stage (second leader, third leader, the others), then the
rank inside the stage. -/
def rk (F : Multiset P) (o : Obs) : ℕ ×ₗ ℕ ×ₗ ℕ :=
  if OnePoint F then toLex (0, fillRank (Multiset.replicate F.card o.a) o.all)
  else if o.a = o.b then toLex (2, toLex (0, 0))
  else if o.c ∈ Cand F o then toLex (0, fillRank (places F o) o.rest)
  else toLex (1, toLex (0, ⌊Metric.infDist o.c (Cand F o)⌋₊))

/-! ## The abstract sequential step -/

/-- Three leaders among `n` robots. -/
structure Leaders (n : ℕ) where
  /-- the first leader -/
  a : Fin n
  /-- the second leader -/
  b : Fin n
  /-- the third leader -/
  c : Fin n
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

variable {n : ℕ}

/-- The robots that are not leaders. -/
def Leaders.rest (L : Leaders n) : Finset (Fin n) := ((Finset.univ.erase L.a).erase L.b).erase L.c

/-- The role of robot `i`. -/
def Leaders.role (L : Leaders n) (i : Fin n) : Role :=
  if i = L.a then .first else if i = L.b then .second else if i = L.c then .third else .other

/-- What the rule reads in the configuration `c`. -/
def Leaders.obs (L : Leaders n) (c : Config n) : Obs := ⟨c L.a, c L.b, c L.c, L.rest.val.map c⟩

/-- The points of the robots that are not leaders. -/
theorem mem_obs_rest {L : Leaders n} {c : Config n} {x : P} :
    x ∈ (L.obs c).rest ↔ ∃ i ∈ L.rest, c i = x := by
  simp [Leaders.obs]

/-- Robot `i` may walk to `y`. -/
def May (F : Multiset P) (L : Leaders n) (c : Config n) (i : Fin n) (y : P) : Prop :=
  Allowed F (L.obs c) (L.role i) (c i) y

/-- **One round** of the rule: only robot `i` acts; it walks towards an allowed point and is stopped
there or after at least one unit; it stays when no point is allowed. -/
def Stp (F : Multiset P) (L : Leaders n) (c c' : Config n) (i : Fin n) : Prop :=
  (∀ j ≠ i, c' j = c j) ∧
    ((∃ y, May F L c i y ∧ Btw (c i) (c' i) y ∧ (c' i = y ∨ 1 ≤ dist (c i) (c' i))) ∨
      ((¬ ∃ y, May F L c i y) ∧ c' i = c i))

/-- The role of the first leader. -/
@[simp] theorem role_a (L : Leaders n) : L.role L.a = .first := by simp [Leaders.role]

/-- The role of the second leader. -/
@[simp] theorem role_b (L : Leaders n) : L.role L.b = .second := by simp [Leaders.role, L.ab.symm]

/-- The role of the third leader. -/
@[simp] theorem role_c (L : Leaders n) : L.role L.c = .third := by
  simp [Leaders.role, L.ac.symm, L.bc.symm]

/-- The robots that are not leaders. -/
theorem mem_rest {L : Leaders n} {i : Fin n} : i ∈ L.rest ↔ i ≠ L.c ∧ i ≠ L.b ∧ i ≠ L.a := by
  simp [Leaders.rest]

/-- The role of a robot that is not a leader. -/
theorem role_rest {L : Leaders n} {i : Fin n} (h : i ∈ L.rest) : L.role i = .other := by
  obtain ⟨h1, h2, h3⟩ := mem_rest.1 h
  simp [Leaders.role, h1, h2, h3]

/-- The rule reads all robots. -/
theorem obs_all (L : Leaders n) (c : Config n) : (L.obs c).all = strongSnapshot c := by
  have h1 : L.b ∈ Finset.univ.erase L.a := by simp [L.ab.symm]
  have h2 : L.c ∈ (Finset.univ.erase L.a).erase L.b := by simp [L.ac.symm, L.bc.symm]
  have h : (Finset.univ : Finset (Fin n)).val = L.a ::ₘ L.b ::ₘ L.c ::ₘ L.rest.val := by
    unfold Leaders.rest
    rw [Finset.erase_val, Multiset.cons_erase h2, Finset.erase_val, Multiset.cons_erase h1,
      Finset.erase_val, Multiset.cons_erase (Finset.mem_univ L.a)]
  rw [strongSnapshot, h]
  simp [Obs.all, Leaders.obs]

/-- The number of robots that are not leaders. -/
theorem card_rest (L : Leaders n) (c : Config n) : (L.obs c).rest.card + 3 = n := by
  have h := congrArg Multiset.card (obs_all L c)
  simp only [Obs.all, Multiset.card_cons, strongSnapshot, Multiset.card_map, Finset.card_val,
    Finset.card_univ, Fintype.card_fin] at h
  omega

/-- The end of the formation, robot by robot. -/
theorem quiet_iff {F : Multiset P} {L : Leaders n} {c : Config n} :
    QuietObs F (L.obs c) ↔ ∀ i y, ¬ May F L c i y := by
  unfold May
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ i y
    by_cases ha : i = L.a
    · subst ha; rw [role_a]; exact h1 y
    by_cases hb : i = L.b
    · subst hb; rw [role_b]; exact h2 y
    by_cases hc : i = L.c
    · subst hc; rw [role_c]; exact h3 y
    have hi : i ∈ L.rest := mem_rest.2 ⟨hc, hb, ha⟩
    rw [role_rest hi]
    exact h4 _ (mem_obs_rest.2 ⟨i, hi, rfl⟩) y
  · intro h
    refine ⟨fun y => ?_, fun y => ?_, fun y => ?_, fun x hx y => ?_⟩
    · have := h L.a y
      rwa [role_a] at this
    · have := h L.b y
      rwa [role_b] at this
    · have := h L.c y
      rwa [role_c] at this
    · obtain ⟨i, hi, rfl⟩ := mem_obs_rest.1 hx
      have := h i y
      rwa [role_rest hi] at this

/-- The size of the places of the other robots. -/
theorem card_others {F : Multiset P} (hA : Anchor F (anchor F)) : (others F).card + 3 = F.card := by
  unfold others
  have h1 := Multiset.card_le_card hA.1
  rw [Multiset.card_sub hA.1]
  simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton] at h1 ⊢
  omega

/-- **Where the rule lets nobody walk, the pattern is formed.** -/
theorem similar_of_quiet {F : Multiset P} (hF : F.card = n) {L : Leaders n} {c : Config n}
    (h : QuietObs F (L.obs c)) : SimilarTo c F := by
  have hn := card_rest L c
  unfold SimilarTo
  rw [← obs_all L c]
  by_cases h1 : OnePoint F
  · have hc : (Multiset.replicate F.card (L.obs c).a).card = (L.obs c).all.card := by
      rw [Multiset.card_replicate, hF, obs_all]
      simp [strongSnapshot]
    have h2 := fill_done hc fun x hx y hy => by
      rw [obs_all] at hx
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
      refine quiet_iff.1 h i y ?_
      unfold May Allowed
      rwa [ite_eq_left h1]
    obtain ⟨u, hu⟩ := Multiset.card_pos_iff_exists_mem.1 (show 0 < F.card by omega)
    refine ⟨fun x => x + ((L.obs c).a - u), ⟨1, one_pos, fun x y => by simp⟩, ?_⟩
    have h3 : F = Multiset.replicate F.card u :=
      Multiset.eq_replicate_card.2 fun v hv => h1 v hv u hu
    rw [← h2]
    conv_rhs => rw [h3]
    rw [Multiset.map_replicate, add_sub_cancel]
  · have hA := anchor_spec (by omega) h1
    obtain ⟨-, h2, h3, h4⟩ := h
    unfold Allowed at h2 h3 h4
    simp only [ite_eq_right h1] at h2 h3 h4
    have hab : (L.obs c).a ≠ (L.obs c).b := by
      intro hab
      obtain ⟨y, hy⟩ := exists_ne (L.obs c).b
      exact h2 y ⟨hab, hy⟩
    have hc : (L.obs c).c ∈ Cand F (L.obs c) := by
      by_contra hc
      obtain ⟨y, hy, hm⟩ := Set.exists_min_image _ (dist (L.obs c).c) (cand_finite hA hab)
        (cand_nonempty hA hab)
      exact h3 y ⟨hab, hc, hy, hm⟩
    obtain ⟨σ, hσ, hσc⟩ := hc
    have h5 := fill_done (M := (others F).map σ) (R := (L.obs c).rest) (by
      have := card_others hA
      rw [Multiset.card_map]
      omega) fun x hx y hy => h4 x hx y ⟨σ, hσ, hσc, hy⟩
    refine ⟨σ, hσ.1, ?_⟩
    have h6 : F = {(anchor F).1, (anchor F).2.1, (anchor F).2.2} + others F :=
      (add_tsub_cancel_of_le hA.1).symm
    conv_rhs => rw [h6]
    rw [Multiset.map_add, h5, Obs.all, ← hσ.2.1, ← hσ.2.2, ← hσc]
    simp

/-- The points of a team after one of its robots moved. -/
theorem map_step {c c' : Config n} {i : Fin n} (ho : ∀ j ≠ i, c' j = c j) {S : Finset (Fin n)}
    (hi : i ∈ S) : S.val.map c' = c' i ::ₘ (S.val.map c).erase (c i) := by
  rw [← Multiset.cons_erase (show i ∈ S.val from hi), Multiset.map_cons, Multiset.map_cons,
    Multiset.erase_cons_head]
  congr 1
  refine Multiset.map_congr rfl fun j hj => ho j ?_
  rw [← Finset.erase_val] at hj
  exact Finset.ne_of_mem_erase hj

/-- The points of the other robots when a leader moved. -/
theorem map_stay {c c' : Config n} {i : Fin n} (ho : ∀ j ≠ i, c' j = c j) {S : Finset (Fin n)}
    (hi : i ∉ S) : S.val.map c' = S.val.map c :=
  Multiset.map_congr rfl fun j hj => ho j fun h => hi (h ▸ hj)

/-- **Every walk lowers the rank**, wherever the adversary stops the robot. -/
theorem rk_step {F : Multiset P} (hF : F.card = n) {L : Leaders n} {c c' : Config n} {i : Fin n}
    {y : P} (ho : ∀ j ≠ i, c' j = c j) (hM : May F L c i y) (hb : Btw (c i) (c' i) y)
    (hs : c' i = y ∨ 1 ≤ dist (c i) (c' i)) : rk F (L.obs c') < rk F (L.obs c) := by
  have hn := card_rest L c
  unfold May Allowed at hM
  by_cases h1 : OnePoint F
  · rw [ite_eq_left h1] at hM
    have hia : c' L.a = c L.a := by
      refine ho _ ?_
      rintro rfl
      have h2 := Multiset.mem_sub.1 hM.1
      have h3 := Multiset.count_le_card (c L.a) (L.obs c).all
      have h4 : (Multiset.replicate F.card (L.obs c).a).count (c L.a) = F.card :=
        Multiset.count_replicate_self _ _
      have h5 : (L.obs c).all.card = n := by rw [obs_all]; simp [strongSnapshot]
      omega
    have h2 : (L.obs c').all = c' i ::ₘ (L.obs c).all.erase (c i) := by
      rw [obs_all, obs_all]
      exact map_step ho (Finset.mem_univ i)
    have h3 : (L.obs c').a = (L.obs c).a := hia
    unfold rk
    rw [ite_eq_left h1, ite_eq_left h1, h2, h3, Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨rfl, fillRank_step hM hb hs⟩
  rw [ite_eq_right h1] at hM
  have hA := anchor_spec (by omega) h1
  by_cases ha : i = L.a
  · subst ha
    rw [role_a] at hM
    exact hM.elim
  have ea : (L.obs c').a = (L.obs c).a := ho _ (Ne.symm ha)
  by_cases hib : i = L.b
  · subst hib
    rw [role_b] at hM
    obtain ⟨hab, hy⟩ := hM
    have hab' : (L.obs c').a ≠ (L.obs c').b := by
      intro h
      have h2 : c' L.b = c L.b := h.symm.trans (ea.trans hab)
      rcases hs with h3 | h3
      · exact hy (h3.symm.trans h2)
      · rw [h2, dist_self] at h3
        linarith
    unfold rk
    rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right hab', ite_eq_left hab]
    split_ifs
    · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (by norm_num))
    · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (by norm_num))
  have eb : (L.obs c').b = (L.obs c).b := ho _ (Ne.symm hib)
  have eC : Cand F (L.obs c') = Cand F (L.obs c) := by
    unfold Cand Copy
    rw [ea, eb]
  by_cases hic : i = L.c
  · subst hic
    rw [role_c] at hM
    obtain ⟨hab, hc, hy, hm⟩ := hM
    unfold rk
    rw [ite_eq_right h1, ite_eq_right h1, ea, eb, eC, ite_eq_right hab, ite_eq_right hab,
      ite_eq_right hc]
    split_ifs with h2
    · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (by norm_num))
    · refine Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, ?_⟩)⟩)
      refine near_step hy hm hb (hs.resolve_left fun h => h2 ?_)
      show c' L.c ∈ _
      rw [h]
      exact hy
  have hi : i ∈ L.rest := mem_rest.2 ⟨hic, hib, ha⟩
  have ec : (L.obs c').c = (L.obs c).c := ho _ (Ne.symm hic)
  rw [role_rest hi] at hM
  obtain ⟨σ, hσ, hσc, hf⟩ := hM
  have hσ' : Copy F (L.obs c') σ := ⟨hσ.1, hσ.2.1.trans ea.symm, hσ.2.2.trans eb.symm⟩
  have hab : (L.obs c).a ≠ (L.obs c).b := by
    rw [← hσ.2.1, ← hσ.2.2]
    exact (sim_inj hσ.1).ne hA.2.1
  have hc : (L.obs c).c ∈ Cand F (L.obs c) := ⟨σ, hσ, hσc⟩
  have er : (L.obs c').rest = c' i ::ₘ (L.obs c).rest.erase (c i) := map_step ho hi
  unfold rk
  rw [ite_eq_right h1, ite_eq_right h1, places_eq hA hσ hσc, places_eq hA hσ' (hσc.trans ec.symm),
    ea, eb, eC, ec, ite_eq_right hab, ite_eq_right hab, ite_eq_left hc, ite_eq_left hc, er]
  exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, fillRank_step hf hb hs⟩)

/-! ## The pattern is formed -/

/-- **The formation step.**  `n` robots with three leaders stand anywhere at time `T₀`; one robot
acts in each round, every robot acts again and again, and while the rule lets some robot walk each
round is a round of the rule, with any stops.  Then at some time the rule lets nobody walk, and the
robots form `F`. -/
theorem exists_formed {F : Multiset P} (hF : F.card = n) (L : Leaders n) {c : ℕ → Config n}
    {act : ℕ → Fin n} {T₀ : ℕ} (hf : ∀ i T, ∃ T' ≥ T, act T' = i)
    (hs : ∀ T ≥ T₀, ¬ QuietObs F (L.obs (c T)) → Stp F L (c T) (c (T + 1)) (act T)) :
    ∃ T ≥ T₀, QuietObs F (L.obs (c T)) ∧ SimilarTo (c T) F ∧
      ∀ T', T₀ ≤ T' → T' < T → ¬ QuietObs F (L.obs (c T')) := by
  have key : ∃ T, T₀ ≤ T ∧ QuietObs F (L.obs (c T)) := by
    by_contra H
    push Not at H
    obtain ⟨_, ⟨T, hT, rfl⟩, hmin⟩ := (wellFounded_lt (α := ℕ ×ₗ ℕ ×ₗ ℕ)).has_min
      ((fun T => rk F (L.obs (c T))) '' Set.Ici T₀) ⟨_, T₀, Set.mem_Ici.2 le_rfl, rfl⟩
    have hT' : T₀ ≤ T := hT
    -- nobody walks any more, because the rank is least
    have hstay : ∀ k, c (T + k) = c T := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        obtain ⟨ho, h | h⟩ := hs (T + k) (by omega) (H _ (by omega))
        · obtain ⟨y, h1, h2, h3⟩ := h
          have h4 := rk_step hF ho h1 h2 h3
          rw [ih] at h4
          exact (hmin _ ⟨T + k + 1, Set.mem_Ici.2 (by omega), rfl⟩ h4).elim
        · rw [← ih]
          funext j
          by_cases hj : j = act (T + k)
          · rw [hj]; exact h.2
          · exact ho j hj
    have hq := H T hT'
    rw [quiet_iff] at hq
    push Not at hq
    obtain ⟨i, y, hy⟩ := hq
    obtain ⟨T', h1, rfl⟩ := hf i T
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨ho, h | h⟩ := hs (T + k) (by omega) (H _ (by omega))
    · obtain ⟨z, h2, h3, h4⟩ := h
      have h5 := rk_step hF ho h2 h3 h4
      rw [hstay k] at h5
      exact hmin _ ⟨T + k + 1, Set.mem_Ici.2 (by omega), rfl⟩ h5
    · refine h.1 ⟨y, ?_⟩
      rw [hstay k]
      exact hy
  obtain ⟨h1, h2⟩ := Nat.find_spec key
  exact ⟨Nat.find key, h1, h2, similar_of_quiet hF h2, fun T' h3 h4 h5 =>
    Nat.find_min key h4 ⟨h3, h5⟩⟩

/-- Every robot can make a round of the rule in every configuration, so the hypotheses of the
theorems can be met. -/
theorem exists_stp (F : Multiset P) (L : Leaders n) (c : Config n) (i : Fin n) :
    ∃ c', Stp F L c c' i := by
  by_cases h : ∃ y, May F L c i y
  · obtain ⟨y, hy⟩ := h
    refine ⟨Function.update c i y, fun j hj => Function.update_of_ne hj _ _, Or.inl ⟨y, hy, ?_⟩⟩
    rw [Function.update_self]
    exact ⟨by simp [Btw], Or.inl rfl⟩
  · exact ⟨c, fun _ _ => rfl, Or.inr ⟨h, rfl⟩⟩

/-- When the rule lets nobody walk, a round of the rule changes nothing. -/
theorem stp_quiet {F : Multiset P} {L : Leaders n} {c c' : Config n} {i : Fin n}
    (h : QuietObs F (L.obs c)) (hs : Stp F L c c' i) : c' = c := by
  obtain ⟨ho, ⟨y, hy, -⟩ | h1⟩ := hs
  · exact (quiet_iff.1 h i y hy).elim
  · funext j
    by_cases hj : j = i
    · rw [hj]; exact h1.2
    · exact ho j hj

/-- **From any configuration with three leaders the pattern is formed and kept**, when every round
is a round of the rule, for every fair sequential schedule and all stops. -/
theorem forms {F : Multiset P} (hF : F.card = n) (L : Leaders n) {c : ℕ → Config n}
    {act : ℕ → Fin n} (hf : ∀ i T, ∃ T' ≥ T, act T' = i)
    (hs : ∀ T, Stp F L (c T) (c (T + 1)) (act T)) :
    ∃ T, SimilarTo (c T) F ∧ ∀ T' ≥ T, c T' = c T := by
  obtain ⟨T, -, h1, h2, -⟩ := exists_formed (T₀ := 0) hF L hf fun T _ _ => hs T
  refine ⟨T, h2, fun T' hT' => ?_⟩
  induction T', hT' using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [stp_quiet (by rw [ih]; exact h1) (hs k), ih]

/-! ## From the engine to the abstract step -/

/-- What a robot of colour `x` at `p` sees through the coordinates `φ`: its own point and colour, all
points, and all points with their colours. -/
def viewAt {k : ℕ} (φ : P → P) (c : Config n) (l : Fin n → Fin k) (i : Fin n) :
    LightView .strong (Fin k) 0 where
  own := φ (c i)
  seen := Multiset.toFinsupp ((strongSnapshot c).map φ)
  ownLight := some (l i)
  othersLights := Multiset.toFinsupp (Finset.univ.val.map fun j => (φ (c j), l j))

/-- With unlimited visibility a robot sees the points of all robots, in its frame. -/
theorem visiblePositions_all (Fr : Frame) (c : Config n) (i : Fin n) :
    visiblePositions .unlimited Fr c i = (strongSnapshot c).map Fr.toLocal := by
  have hf : visibleRobots .unlimited c i = Finset.univ.erase i := by
    ext j
    simp [visibleRobots, Visibility.Sees, SeesUnlimited]
  rw [visiblePositions, hf, strongSnapshot, Multiset.map_map, Finset.erase_val,
    ← Multiset.cons_erase (Finset.mem_univ_val i), Multiset.map_cons,
    Multiset.erase_cons_head]
  rfl

/-- With unlimited visibility a robot sees the points and colours of all robots, in its frame. -/
theorem visibleColours_all {C : Type} (Fr : Frame) (c : Config n) (l : Fin n → C) (i : Fin n) :
    (Fr.toLocal (c i), l i) ::ₘ visibleColoredRobots .unlimited Fr c l i =
      Finset.univ.val.map fun j => (Fr.toLocal (c j), l j) := by
  have hf : visibleRobots .unlimited c i = Finset.univ.erase i := by
    ext j
    simp [visibleRobots, Visibility.Sees, SeesUnlimited]
  rw [visibleColoredRobots, hf, Finset.erase_val,
    ← Multiset.map_cons (fun j => (Fr.toLocal (c j), l j)), Multiset.cons_erase
      (Finset.mem_univ_val i)]

/-- The points of the robots at time `t` of a run. -/
def pos {u : DanceProgram} {D : DanceData} (e : PlaneRun axes (u.at D n)) (t : ℕ) : Config n :=
  fun i => (e.conf t i).1.1

/-- The colours of the robots at time `t` of a run. -/
def col {u : DanceProgram} {D : DanceData} (e : PlaneRun axes (u.at D n)) (t : ℕ) :
    Fin n → Fin u.c :=
  fun i => (e.conf t i).1.2

/-- **A round of the engine**, for every program: the robots that do not act keep point and colour;
the robot `i` that acts computes on its view through a similarity `φ`, takes the computed colour, and
walks towards the point `z` whose local name is the computed target, stopped there or after at least
one unit. -/
theorem engine_round (u : DanceProgram) (D : DanceData) (e : PlaneRun axes (u.at D n))
    (he : NoFaults e) {T : ℕ} {i : Fin n} (hi : e.sched T = {i}) :
    (∀ j ≠ i, pos e (T + 1) j = pos e T j ∧ col e (T + 1) j = col e T j) ∧
    ∃ φ, IsSimilarity φ ∧
      col e (T + 1) i = (u.compute D (viewAt φ (pos e T) (col e T) i)).2.1 ∧
      ∃ z, φ z = (u.compute D (viewAt φ (pos e T) (col e T) i)).2.2 ∧
        Btw (pos e T i) (pos e (T + 1) i) z ∧
        (pos e (T + 1) i = z ∨ 1 ≤ dist (pos e T i) (pos e (T + 1) i)) := by
  refine ⟨fun j hj => ?_, ?_⟩
  · have h : e.conf (T + 1) j = e.conf T j := by
      rw [he T j, step_inactive _ _ _ _ _ (by rw [hi]; exact hj)]
    exact ⟨congrArg (fun x => x.1.1) h, congrArg (fun x => x.1.2) h⟩
  let Fr : Frame := (show PlaneAdv n from e.adv T).frames i
  have hv : (⟨Fr.toLocal (pos e T i),
      Multiset.toFinsupp (visiblePositions .unlimited Fr (pos e T) i), some (col e T i),
      Multiset.toFinsupp ((Fr.toLocal (pos e T i), col e T i) ::ₘ
        visibleColoredRobots .unlimited Fr (pos e T) (col e T) i)⟩ :
        LightView .strong (Fin u.c) 0) = viewAt Fr.toLocal (pos e T) (col e T) i := by
    rw [visiblePositions_all, visibleColours_all]
    rfl
  have hpos : pos e (T + 1) i = stopPoint (pos e T i)
      (Fr.toGlobal (u.compute D (viewAt Fr.toLocal (pos e T) (col e T) i)).2.2)
      ((show PlaneAdv n from e.adv T).travel i) 1 := by
    rw [← hv]
    show (e.conf (T + 1) i).1.1 = _
    rw [he T i, step_active_position _ _ _ _ _ (by rw [hi]; rfl)]
    rfl
  have hcol : col e (T + 1) i =
      (u.compute D (viewAt Fr.toLocal (pos e T) (col e T) i)).2.1 := by
    rw [← hv]
    show (e.conf (T + 1) i).1.2 = _
    rw [he T i, step_active_light _ _ _ _ _ (by rw [hi]; rfl)]
    rfl
  refine ⟨Fr.toLocal, ⟨Fr.scale, Fr.scale_pos, PatternFormation.Shared.frame_dist_toLocal Fr⟩, hcol,
    _, Fr.toLocal_toGlobal _, ?_⟩
  rw [hpos]
  exact ⟨dist_add_dist_eq_iff.2 (mem_segment_iff_wbtw.1 (stopPoint_mem_segment _ _ _ _)),
    stopPoint_reaches_or_far _ _ _ _⟩

/-- **A robot that computes `dest` in its own coordinates makes a round of the rule**: the frame
cancels. -/
theorem stp_of_dest {F : Multiset P} {L : Leaders n} {c c' : Config n} {i : Fin n} {φ : P → P}
    (hφ : IsSimilarity φ) (ho : ∀ j ≠ i, c' j = c j) {z : P}
    (hz : φ z = dest F ((L.obs c).map φ) (L.role i) (φ (c i))) (hb : Btw (c i) (c' i) z)
    (hs : c' i = z ∨ 1 ≤ dist (c i) (c' i)) : Stp F L c c' i := by
  refine ⟨ho, ?_⟩
  by_cases h : ∃ y, Allowed F ((L.obs c).map φ) (L.role i) (φ (c i)) y
  · left
    unfold dest at hz
    rw [dite_eq_left h] at hz
    have hM := choose_spec h
    rw [← hz, allowed_im_iff hφ] at hM
    exact ⟨z, hM, hb, hs⟩
  · right
    unfold dest at hz
    rw [dite_eq_right h] at hz
    refine ⟨fun ⟨y, hy⟩ => h ⟨_, allowed_im hφ hy⟩, ?_⟩
    rw [sim_inj hφ hz] at hb
    unfold Btw at hb
    rw [dist_self, dist_comm (c' i)] at hb
    have := dist_nonneg (x := c i) (y := c' i)
    exact (dist_eq_zero.1 (by linarith)).symm

end

end MobilityMatters.Survey.PatternSequences.Dancing.Formation
