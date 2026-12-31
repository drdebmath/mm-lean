module

public import MobilityMatters.Survey.PatternSequences.Das2015.EngineStep
public import MobilityMatters.Survey.PatternSequences.Goal
public import MobilityMatters.Survey.PatternSequences.Shared.DirectsimTrans

@[expose] public section

/-!
# `pattern-sequences/ssync-chirality`, step S2: the case `n = 3` of Theorem 1

Hub task #6850 (plan G of #6841), over the abstract step of S1 (`Das2015/EngineStep.lean`).

**Source.**  [Das2015Sequences] p. 138, in the proof of Theorem 1: "The scenario (q = 1, n = 3) is
easily solved because every transformation from one pattern to another requires only one robot to
move and since the symmetricity is one, the algorithm can select exactly one robot to move in each
configuration."  The source gives no rule; the one below is written for this file.

**The rule.**  Three robots at distinct points that are not an equilateral triangle have exactly
one *mover*: the robot opposite the only longest side or, if two sides are the longest, the robot
that they share (`Mover`).  Two points can be mapped to any two points by a direct similarity, so
the mover alone turns the configuration into any triple, in one move.  It forms the pattern after
the one that is formed now, or the first pattern if none is formed.  The other two robots stay, so
the active set does not matter as long as the mover is active infinitely often.

**The occupied centre** (remark G4 of #6841).  The triple `{-1, 0, 1}` has `ρ = 1`, but the half
turn about `0` keeps it.  Its mover is the robot at `0`, which cannot tell the two sides apart.  So
the rule allows every target that forms the next pattern (a set of points), and the proof holds for
each choice.

| Source | Lean name | Status |
|---|---|---|
| "select exactly one robot to move in each configuration", p. 138 | `exists_mover`, `Mover.unique` | PROVED |
| "requires only one robot to move", p. 138 | `exists_third` | PROVED |
| the rule for `n = 3` (not written in the source) | `rule3`, `rule3_isRule` | DEFINED, PROVED |
| `ρ = 3` with three points is the equilateral triangle; all are similar (p. 138: "for q = n ... there is a single possible pattern") | `equi_iff_symQ`, `Equi.sim` | PROVED (for `n = 3`) |
| in the class with `n = 3` no pattern and no start is equilateral | `not_equi_of_class` | PROVED |
| Theorem 1, "if", for `n = 3`: every fair abstract run forms the series | `three_solvesAbs` | PROVED (`m ≥ 2`, see below) |
| the same at the engine of `model_ssync_chirality` | `three_solves` | PROVED (`m ≥ 2`, see below) |
| Theorem 1, p. 138 (all `n`) | `SsyncChiralityModel.Theorem1If`, `Theorem1OnlyIf` | STATED ONLY (not proved here) |

**Limits.**  A series of one pattern (`m = 1`) is not an instance of the model
(`SeqInstance.consecutive`), so it is NOT FORMALISED, as in `SsyncChiralityModel.lean`.  The source
also says that `(q = 2, n = 3)` is impossible (Property 2); the proof does not need this and it is
NOT STATED here.  No survey row is proved here.  No gap of the source is repaired here.

**For the assembly (S6).**  `three_solvesAbs_of_agree`: any relation that agrees with
`orStay rule3` on the configurations of three robots solves the instances with `n = 3`.
-/

namespace MobilityMatters.Survey.PatternSequences.Das2015.ThreeRobots

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.Sequence
open MobilityMatters.Formalization.Symmetricity
open MobilityMatters.Survey.PatternFormation (IsDirectSimilarity signedArea)
open MobilityMatters.Survey.PatternSequences.SsyncChiralityModel
open MobilityMatters.Survey.PatternSequences.Das2015.EngineStep

noncomputable section

/-! ## Direct similarities of finite sets -/

/-- Two points with equal coordinates are equal. -/
theorem ext2 {x y : P} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The squared distance in coordinates. -/
theorem dist_sq2 (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 :=
  MobilityMatters.Survey.PatternSequences.sq_dist_coord x y

/-- The normal form `dirSim` is a direct similarity. -/
theorem dirSim_isDirect {r : ℝ} (hr : 0 < r) (θ : ℝ) (b : P) :
    IsDirectSimilarity (dirSim r θ b) := by
  rw [← simFrame_toLocal r θ hr b]
  exact toLocal_isDirect _ (simFrame_det r θ hr b)

/-- `DirectSim` through the metric form of a direct similarity. -/
theorem directSim_iff {V W : Finset P} :
    DirectSim V W ↔ ∃ σ, IsDirectSimilarity σ ∧ W = V.image σ := by
  constructor
  · rintro ⟨r, hr, θ, b, h⟩
    exact ⟨_, dirSim_isDirect hr θ b, h⟩
  · rintro ⟨σ, hσ, h⟩
    obtain ⟨r, hr, θ, b, rfl⟩ := eq_dirSim_of_isDirectSimilarity hσ
    exact ⟨r, hr, θ, b, h⟩

/-- `DirectSim` is symmetric. -/
theorem directSim_symm {V W : Finset P} (h : DirectSim V W) : DirectSim W V := by
  obtain ⟨σ, hσ, rfl⟩ := directSim_iff.1 h
  obtain ⟨F, hF, rfl⟩ := exists_frame hσ
  refine directSim_iff.2 ⟨_, toGlobal_isDirect F hF, ?_⟩
  rw [Finset.image_image, show F.toGlobal ∘ F.toLocal = id from
    funext fun x => Frame.toGlobal_toLocal F x, Finset.image_id]

/-- `DirectSim` is transitive (shared lemma `Shared.directSim_trans`, hub task #7049). -/
theorem directSim_trans {U V W : Finset P} (h : DirectSim U V) (h' : DirectSim V W) :
    DirectSim U W :=
  MobilityMatters.Survey.PatternSequences.Shared.directSim_trans h h'

/-- A direct similarity is injective. -/
theorem isDirect_injective {σ : P → P} (h : IsDirectSimilarity σ) : Function.Injective σ := by
  obtain ⟨F, -, rfl⟩ := exists_frame h
  intro x y hxy
  rw [← Frame.toGlobal_toLocal F x, hxy, Frame.toGlobal_toLocal]

/-- Similar sets have the same number of points. -/
theorem directSim_card {V W : Finset P} (h : DirectSim V W) : W.card = V.card := by
  obtain ⟨σ, hσ, rfl⟩ := directSim_iff.1 h
  exact Finset.card_image_of_injective _ (isDirect_injective hσ)

/-- A pair of distinct points goes to any pair of distinct points by a direct similarity. -/
theorem exists_sim {x y u v : P} (hxy : x ≠ y) (huv : u ≠ v) :
    ∃ σ, IsDirectSimilarity σ ∧ σ x = u ∧ σ y = v := by
  have hL : 0 < (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
    rw [← dist_sq2]; exact pow_pos (dist_pos.2 hxy.symm) 2
  have hM : 0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
    rw [← dist_sq2]; exact pow_pos (dist_pos.2 huv.symm) 2
  obtain ⟨L, hLd⟩ : ∃ L, L = (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := ⟨_, rfl⟩
  rw [← hLd] at hL
  obtain ⟨A, hA⟩ : ∃ A, A = ((v 0 - u 0) * (y 0 - x 0) + (v 1 - u 1) * (y 1 - x 1)) / L := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ((v 1 - u 1) * (y 0 - x 0) - (v 0 - u 0) * (y 1 - x 1)) / L := ⟨_, rfl⟩
  have hA' : A * L = (v 0 - u 0) * (y 0 - x 0) + (v 1 - u 1) * (y 1 - x 1) := by
    rw [hA, div_mul_cancel₀ _ hL.ne']
  have hB' : B * L = (v 1 - u 1) * (y 0 - x 0) - (v 0 - u 0) * (y 1 - x 1) := by
    rw [hB, div_mul_cancel₀ _ hL.ne']
  have e0 : A * (y 0 - x 0) - B * (y 1 - x 1) = v 0 - u 0 := by
    apply mul_right_cancel₀ hL.ne'
    linear_combination (y 0 - x 0) * hA' - (y 1 - x 1) * hB' - (v 0 - u 0) * hLd
  have e1 : B * (y 0 - x 0) + A * (y 1 - x 1) = v 1 - u 1 := by
    apply mul_right_cancel₀ hL.ne'
    linear_combination (y 1 - x 1) * hA' + (y 0 - x 0) * hB' - (v 1 - u 1) * hLd
  have hAB : 0 < A ^ 2 + B ^ 2 := by
    by_contra h
    have a0 : A = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    have b0 : B = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    rw [a0, b0] at e0 e1
    rw [← e0, ← e1] at hM
    norm_num at hM
  refine ⟨fun p => !₂[u 0 + (A * (p 0 - x 0) - B * (p 1 - x 1)),
    u 1 + (B * (p 0 - x 0) + A * (p 1 - x 1))],
    ⟨√(A ^ 2 + B ^ 2), Real.sqrt_pos.2 hAB, fun p q => ?_, fun p q s => ?_⟩, ?_, ?_⟩
  · refine (sq_eq_sq₀ dist_nonneg (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt hAB.le, dist_sq2, dist_sq2]
    simp
    ring
  · rw [Real.sq_sqrt hAB.le]
    simp [signedArea]
    ring
  · apply ext2 <;> simp
  · apply ext2
    · simp [e0]
    · simp [e1]

/-! ## Equilateral triangles -/

/-- The third point of the equilateral triangle to the left of the side from `u` to `v`. -/
def apex (u v : P) : P :=
  !₂[(u 0 + v 0 - √3 * (v 1 - u 1)) / 2, (u 1 + v 1 + √3 * (v 0 - u 0)) / 2]

/-- `V` is an equilateral triangle. -/
def Equi (V : Finset P) : Prop := ∃ u v, u ≠ v ∧ V = {u, v, apex u v}

/-- A direct similarity carries the apex to the apex. -/
theorem apex_sim {σ : P → P} (h : IsDirectSimilarity σ) (u v : P) :
    σ (apex u v) = apex (σ u) (σ v) := by
  obtain ⟨r, hr, θ, b, rfl⟩ := eq_dirSim_of_isDirectSimilarity h
  apply ext2 <;> simp [apex, dirSim] <;> ring

/-- A set similar to an equilateral triangle is one. -/
theorem Equi.map {V W : Finset P} (hV : Equi V) (h : DirectSim V W) : Equi W := by
  obtain ⟨u, v, huv, rfl⟩ := hV
  obtain ⟨σ, hσ, rfl⟩ := directSim_iff.1 h
  exact ⟨σ u, σ v, (isDirect_injective hσ).ne huv, by simp [Finset.image_insert, apex_sim hσ]⟩

/-- All equilateral triangles are similar. -/
theorem Equi.sim {V W : Finset P} (hV : Equi V) (hW : Equi W) : DirectSim V W := by
  obtain ⟨u, v, huv, rfl⟩ := hV
  obtain ⟨x, y, hxy, rfl⟩ := hW
  obtain ⟨σ, hσ, h1, h2⟩ := exists_sim huv hxy
  exact directSim_iff.2 ⟨σ, hσ, by simp [Finset.image_insert, apex_sim hσ, h1, h2]⟩

/-- Three points at equal distances are an equilateral triangle. -/
theorem equi_of_dist {u v w : P} (huv : u ≠ v) (h1 : dist u v = dist u w)
    (h2 : dist u v = dist v w) : Equi {u, v, w} := by
  have hs3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hL : 0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
    rw [← dist_sq2]; exact pow_pos (dist_pos.2 huv.symm) 2
  have e1 := congrArg (· ^ 2) h1
  have e2 := congrArg (· ^ 2) h2
  simp only [dist_sq2] at e1 e2
  obtain ⟨a, ha⟩ : ∃ a, a = v 0 - u 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = v 1 - u 1 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = 2 * w 0 - u 0 - v 0 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * w 1 - u 1 - v 1 := ⟨_, rfl⟩
  rw [← ha, ← hb] at hL
  have hv0 : v 0 = u 0 + a := by linarith
  have hv1 : v 1 = u 1 + b := by linarith
  have hw0 : w 0 = u 0 + (a + p) / 2 := by linarith
  have hw1 : w 1 = u 1 + (b + q) / 2 := by linarith
  rw [hv0, hv1, hw0, hw1] at e1 e2
  have o : p * a + q * b = 0 := by linear_combination e2 - e1
  have nn : p ^ 2 + q ^ 2 = 3 * (a ^ 2 + b ^ 2) := by linear_combination (-2) * e1 - 2 * e2
  have hsq : (q * a - p * b - √3 * (a ^ 2 + b ^ 2)) * (q * a - p * b + √3 * (a ^ 2 + b ^ 2)) = 0 := by
    linear_combination (a ^ 2 + b ^ 2) * nn - (p * a + q * b) * o - (a ^ 2 + b ^ 2) ^ 2 * hs3
  rcases mul_eq_zero.1 hsq with h | h
  · have p0 : p = -(√3 * b) := by
      apply mul_right_cancel₀ hL.ne'
      linear_combination a * o - b * h
    have q0 : q = √3 * a := by
      apply mul_right_cancel₀ hL.ne'
      linear_combination b * o + a * h
    have : w = apex u v := by
      apply ext2
      · simp [apex]; rw [hw0, hv0, hv1, p0]; ring
      · simp [apex]; rw [hw1, hv0, hv1, q0]; ring
    exact ⟨u, v, huv, by rw [this]⟩
  · have p0 : p = √3 * b := by
      apply mul_right_cancel₀ hL.ne'
      linear_combination a * o - b * h
    have q0 : q = -(√3 * a) := by
      apply mul_right_cancel₀ hL.ne'
      linear_combination b * o + a * h
    have : w = apex v u := by
      apply ext2
      · simp [apex]; rw [hw0, hv0, hv1, p0]; ring
      · simp [apex]; rw [hw1, hv0, hv1, q0]; ring
    exact ⟨v, u, huv.symm, by rw [this, Finset.insert_comm]⟩

/-- The apex is not the first end of the side. -/
theorem apex_ne_left {u v : P} (h : u ≠ v) : u ≠ apex u v := by
  intro e
  have hs3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e0 : u 0 = (u 0 + v 0 - √3 * (v 1 - u 1)) / 2 := by
    simpa [apex] using congrArg (fun p : P => p 0) e
  have e1 : u 1 = (u 1 + v 1 + √3 * (v 0 - u 0)) / 2 := by
    simpa [apex] using congrArg (fun p : P => p 1) e
  have h0 : 4 * (v 0 - u 0) = 0 := by
    linear_combination (-2) * e0 - 2 * √3 * e1 - (v 0 - u 0) * hs3
  have h1 : 4 * (v 1 - u 1) = 0 := by
    linear_combination (-2) * e1 + 2 * √3 * e0 - (v 1 - u 1) * hs3
  exact h (ext2 (by linarith) (by linarith))

/-- The apex is not the second end of the side. -/
theorem apex_ne_right {u v : P} (h : u ≠ v) : v ≠ apex u v := by
  intro e
  have hs3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e0 : v 0 = (u 0 + v 0 - √3 * (v 1 - u 1)) / 2 := by
    simpa [apex] using congrArg (fun p : P => p 0) e
  have e1 : v 1 = (u 1 + v 1 + √3 * (v 0 - u 0)) / 2 := by
    simpa [apex] using congrArg (fun p : P => p 1) e
  have h0 : 4 * (v 0 - u 0) = 0 := by
    linear_combination 2 * e0 - 2 * √3 * e1 - (v 0 - u 0) * hs3
  have h1 : 4 * (v 1 - u 1) = 0 := by
    linear_combination 2 * e1 + 2 * √3 * e0 - (v 1 - u 1) * hs3
  exact h (ext2 (by linarith) (by linarith))

/-- The centre of an equilateral triangle. -/
theorem centroid_equi {u v : P} (h : u ≠ v) :
    centroid {u, v, apex u v} 0 = (u 0 + v 0 + apex u v 0) / 3 ∧
      centroid {u, v, apex u v} 1 = (u 1 + v 1 + apex u v 1) / 3 := by
  have h1 : u ∉ ({v, apex u v} : Finset P) := by simp [h, apex_ne_left h]
  have h2 : v ∉ ({apex u v} : Finset P) := by simp [apex_ne_right h]
  have hs : ∑ x ∈ ({u, v, apex u v} : Finset P), x = u + (v + apex u v) := by
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  have hc : ({u, v, apex u v} : Finset P).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, h, apex_ne_left h, apex_ne_right h, rfl⟩
  unfold centroid
  rw [hs, hc]
  constructor <;> simp <;> ring

/-- The angle of a third of a turn. -/
theorem third_turn : Real.cos (2 * Real.pi / (3 : ℕ)) = -(1 / 2) ∧
    Real.sin (2 * Real.pi / (3 : ℕ)) = √3 / 2 := by
  have e : 2 * Real.pi / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by push_cast; ring
  rw [e, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  exact ⟨rfl, rfl⟩

/-- Two thirds of a turn about `c` carry `x` to the apex over `x` and its image `y` by one third. -/
theorem rot_rot_apex (c x : P) :
    rotAbout c (2 * Real.pi / (3 : ℕ)) (rotAbout c (2 * Real.pi / (3 : ℕ)) x) =
      apex x (rotAbout c (2 * Real.pi / (3 : ℕ)) x) := by
  obtain ⟨hc, hs⟩ := third_turn
  apply ext2
  · simp only [rotAbout, apex, hc, hs]
    simp
    ring_nf
  · simp only [rotAbout, apex, hc, hs]
    simp
    ring_nf

/-- **For three points, `ρ = 3` is the equilateral triangle.** -/
theorem equi_iff_symQ {V : Finset P} (h3 : V.card = 3) : Equi V ↔ symQ V = 3 := by
  have hs3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hc, hs⟩ := third_turn
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    obtain ⟨c0, c1⟩ := centroid_equi huv
    have hu : rotAbout (centroid {u, v, apex u v}) (2 * Real.pi / (3 : ℕ)) u = v := by
      apply ext2
      · simp only [rotAbout, hc, hs, c0, c1]
        simp [apex]
        linear_combination ((v 0 - u 0) / 12) * hs3
      · simp only [rotAbout, hc, hs, c0, c1]
        simp [apex]
        linear_combination ((v 1 - u 1) / 12) * hs3
    have hv : rotAbout (centroid {u, v, apex u v}) (2 * Real.pi / (3 : ℕ)) v = apex u v := by
      have := rot_rot_apex (centroid {u, v, apex u v}) u
      rwa [hu] at this
    have ha : rotAbout (centroid {u, v, apex u v}) (2 * Real.pi / (3 : ℕ)) (apex u v) = u := by
      apply ext2
      · simp only [rotAbout, hc, hs, c0, c1]
        simp [apex]
        linear_combination (-(v 0 - u 0) / 6) * hs3
      · simp only [rotAbout, hc, hs, c0, c1]
        simp [apex]
        linear_combination (-(v 1 - u 1) / 6) * hs3
    have hcV : centroid {u, v, apex u v} ∉ ({u, v, apex u v} : Finset P) := by
      have fix : rotAbout (centroid {u, v, apex u v}) (2 * Real.pi / (3 : ℕ))
          (centroid {u, v, apex u v}) = centroid {u, v, apex u v} := by
        apply ext2 <;> simp [rotAbout]
      intro hm
      rcases Finset.mem_insert.1 hm with e | hm
      · rw [e] at fix hu; exact huv (fix.symm.trans hu)
      rcases Finset.mem_insert.1 hm with e | hm
      · rw [e] at fix hv; exact apex_ne_right huv (fix.symm.trans hv)
      · rw [Finset.mem_singleton.1 hm] at fix ha
        exact apex_ne_left huv (ha.symm.trans fix)
    refine le_antisymm (h3 ▸ symQ_le_card _) (le_symQ (by norm_num) h3.ge hcV ?_)
    unfold IsRotSym
    rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, hu, hv, ha]
    ext p
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · intro hq
    have hne : V.Nonempty := Finset.card_pos.1 (by omega)
    have hrot : V.image (rotAbout (centroid V) (2 * Real.pi / (3 : ℕ))) = V := by
      have := isRotSym_symQ hne
      rwa [hq] at this
    have hcV : centroid V ∉ V := fun h => by
      rw [symQ_of_centroid_mem h] at hq; omega
    obtain ⟨x, hx⟩ := hne
    have mem : ∀ p ∈ V, rotAbout (centroid V) (2 * Real.pi / (3 : ℕ)) p ∈ V := fun p hp => by
      have := Finset.mem_image_of_mem (rotAbout (centroid V) (2 * Real.pi / (3 : ℕ))) hp
      rwa [hrot] at this
    have hxy : x ≠ rotAbout (centroid V) (2 * Real.pi / (3 : ℕ)) x := by
      intro e
      have e0 := congrArg (fun p : P => p 0) e
      have e1 := congrArg (fun p : P => p 1) e
      simp only [rotAbout, hc, hs] at e0 e1
      simp at e0 e1
      have h0 : 3 * (x 0 - centroid V 0) = 0 := by
        linear_combination (3 / 2) * e0 - (√3 / 2) * e1 - ((x 0 - centroid V 0) / 4) * hs3
      have h1 : 3 * (x 1 - centroid V 1) = 0 := by
        linear_combination (3 / 2) * e1 + (√3 / 2) * e0 - ((x 1 - centroid V 1) / 4) * hs3
      exact hcV (ext2 (x := x) (y := centroid V) (by linarith) (by linarith) ▸ hx)
    refine ⟨x, _, hxy, ?_⟩
    have hy := mem x hx
    have hz := mem _ hy
    rw [rot_rot_apex] at hz
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact hz
    · rw [h3, Finset.card_eq_three.2 ⟨_, _, _, hxy, apex_ne_left hxy, apex_ne_right hxy, rfl⟩]

/-- **In the class of Theorem 1 with three robots, neither the start nor a pattern is
equilateral**: otherwise all patterns are, and two consecutive ones are similar. -/
theorem not_equi_of_class {w : SeqWorld} (hw : Class1 w) (h3 : w.1 = 3) :
    ¬ Equi (startSet w) ∧ ∀ i, ¬ Equi (w.2.2.seq i) := by
  obtain ⟨⟨-, hsize⟩, a, ha, hq⟩ := hw
  have hs : ∀ i, (w.2.2.seq i).card = 3 := fun i => (hsize i).trans h3
  have hst : (startSet w).card = 3 := by
    rw [startSet, Finset.card_image_of_injective _ w.2.2.startDistinct, Finset.card_univ,
      Fintype.card_fin, h3]
  have key : ∀ i, symQ (w.2.2.seq i) = 3 → False := by
    intro i hi
    have all : ∀ j, Equi (w.2.2.seq j) := fun j =>
      (equi_iff_symQ (hs j)).2 (by rw [hq j, ← hq i, hi])
    exact w.2.2.consecutive i ((all _).sim (all _))
  refine ⟨fun h => ?_, fun i h => key i ((equi_iff_symQ (hs i)).1 h)⟩
  rw [equi_iff_symQ hst] at h
  have i0 : Fin w.2.1 := ⟨0, w.2.2.length⟩
  refine key i0 (le_antisymm (hs i0 ▸ symQ_le_card _) ?_)
  rw [hq i0, h]
  omega

/-! ## The mover -/

/-- The robot at `x` is the **mover** of the triple `x, y, z`: the side `yz` opposite to it is the
only longest side, or the two sides at `x` are equal and longer than `yz`. -/
def Mover (x y z : P) : Prop :=
  (dist x y < dist y z ∧ dist x z < dist y z) ∨ (dist x y = dist x z ∧ dist y z < dist x y)

/-- The order of the other two robots does not matter. -/
theorem Mover.swap {x y z : P} (h : Mover x y z) : Mover x z y := by
  unfold Mover at *
  rw [dist_comm z y]
  rcases h with h | h
  · exact Or.inl ⟨h.2, h.1⟩
  · exact Or.inr ⟨h.1.symm, h.1 ▸ h.2⟩

/-- There is at most one mover. -/
theorem Mover.unique {x y z : P} (h : Mover x y z) : ¬ Mover y x z := by
  unfold Mover at *
  rw [dist_comm y x]
  rintro (h' | h') <;> rcases h with h | h <;> linarith [h.1, h.2, h'.1, h'.2]

/-- **A triple that is not equilateral has a mover.** -/
theorem exists_mover {x y z : P} (hxy : x ≠ y) (h : ¬ Equi {x, y, z}) :
    Mover x y z ∨ Mover y x z ∨ Mover z x y := by
  have hne : ¬ (dist x y = dist x z ∧ dist x y = dist y z) := fun e =>
    h (equi_of_dist hxy e.1 e.2)
  unfold Mover
  rw [dist_comm y x, dist_comm z x, dist_comm z y]
  generalize dist x y = c at *
  generalize dist x z = b at *
  generalize dist y z = a at *
  rcases lt_trichotomy a b with h1 | h1 | h1 <;> rcases lt_trichotomy b c with h2 | h2 | h2 <;>
    rcases lt_trichotomy a c with h3 | h3 | h3 <;>
    first
    | exact absurd ⟨by linarith, by linarith⟩ hne
    | exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
    | exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    | exact Or.inr (Or.inl (Or.inl ⟨by linarith, by linarith⟩))
    | exact Or.inr (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))

/-- The mover is kept by a direct similarity. -/
theorem Mover.map {σ : P → P} (hσ : IsDirectSimilarity σ) {x y z : P} (h : Mover x y z) :
    Mover (σ x) (σ y) (σ z) := by
  obtain ⟨r, hr, hd, -⟩ := hσ
  unfold Mover at *
  simp only [hd, mul_lt_mul_iff_right₀ hr, mul_right_inj' hr.ne']
  exact h

/-- **One robot is enough**: every pattern of three points is formed over any two distinct
points. -/
theorem exists_third {Q : Finset P} (hQ : Q.card = 3) {y z : P} (hyz : y ≠ z) :
    ∃ p, DirectSim Q {p, y, z} := by
  obtain ⟨a, b, c, -, -, hbc, rfl⟩ := Finset.card_eq_three.1 hQ
  obtain ⟨σ, hσ, h1, h2⟩ := exists_sim hbc hyz
  exact ⟨σ a, directSim_iff.2 ⟨σ, hσ, by simp [Finset.image_insert, h1, h2]⟩⟩

/-! ## The rule -/

/-- `Q` is the pattern to form when the robots occupy `V`: the one after a pattern that is formed
now, or the first one if none is formed. -/
def NextPat (S : SeqData) (V Q : Finset P) : Prop :=
  (∃ i j : Fin S.1, DirectSim (S.2 i) V ∧ j.1 = (i.1 + 1) % S.1 ∧ Q = S.2 j) ∨
    ((∀ i, ¬ DirectSim (S.2 i) V) ∧ ∃ j : Fin S.1, j.1 = 0 ∧ Q = S.2 j)

/-- The next pattern does not depend on the frame. -/
theorem NextPat.map {S : SeqData} {V Q : Finset P} {σ : P → P} (hσ : IsDirectSimilarity σ)
    (h : NextPat S V Q) : NextPat S (V.image σ) Q := by
  have hV : DirectSim V (V.image σ) := directSim_iff.2 ⟨σ, hσ, rfl⟩
  rcases h with ⟨i, j, h, hj⟩ | ⟨h, hj⟩
  · exact Or.inl ⟨i, j, directSim_trans h hV, hj⟩
  · exact Or.inr ⟨fun i hi => h i (directSim_trans hi (directSim_symm hV)), hj⟩

/-- **The rule for three robots**: the mover goes to a point that forms the next pattern with the
other two robots.  The other robots have no target. -/
def rule3 : Rule := fun S C x =>
  {p | ∃ y z : P, C = {x, y, z} ∧ Mover x y z ∧ ∃ Q, NextPat S {x, y, z} Q ∧ DirectSim Q {p, y, z}}

/-- The rule names targets only for three robots. -/
theorem card_of_mem_rule3 {S : SeqData} {C : Multiset P} {x p : P} (h : p ∈ rule3 S C x) :
    C.card = 3 := by
  obtain ⟨y, z, rfl, -⟩ := h
  rfl

/-- The rule commutes with direct similarities. -/
theorem rule3_equivariant : Equivariant rule3 := by
  rintro r hr θ b S C x p ⟨y, z, rfl, hm, Q, hQ, hp⟩
  have hσ := dirSim_isDirect hr θ b
  refine ⟨dirSim r θ b y, dirSim r θ b z, by simp, hm.map hσ, Q, ?_, ?_⟩
  · simpa [Finset.image_insert] using hQ.map hσ
  · exact directSim_trans hp (directSim_iff.2 ⟨_, hσ, by simp [Finset.image_insert]⟩)

/-- The rule, where a robot without a target stays, is a rule of S1. -/
theorem rule3_isRule : IsRule (orStay rule3) := orStay_isRule rule3_equivariant

/-- Two ways to list the other two robots differ by a swap. -/
theorem others_cases {x y z u v : P} (h : ({x, y, z} : Multiset P) = {x, u, v}) :
    (y = u ∧ z = v) ∨ (y = v ∧ z = u) := by
  have h1 : ({y, z} : Multiset P) = {u, v} := (Multiset.cons_inj_right x).1 h
  have hy : y ∈ ({u, v} : Multiset P) := by rw [← h1]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · exact Or.inl ⟨rfl, Multiset.singleton_inj.1 ((Multiset.cons_inj_right y).1 h1)⟩
  · refine Or.inr ⟨rfl, Multiset.singleton_inj.1 ((Multiset.cons_inj_right y).1 ?_)⟩
    exact h1.trans (Multiset.cons_swap u y 0)

/-- The mover goes to a point that forms the next pattern. -/
theorem mem_rule3_mover {S : SeqData} {x y z p : P} (h : p ∈ rule3 S {x, y, z} x) :
    ∃ Q, NextPat S {x, y, z} Q ∧ DirectSim Q {p, y, z} := by
  obtain ⟨u, v, he, -, h⟩ := h
  rcases others_cases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · rwa [Finset.pair_comm y z]

/-- A robot that is not the mover has no target. -/
theorem rule3_empty {S : SeqData} {x y z : P} (h : ¬ Mover x y z) :
    ¬ (rule3 S {x, y, z} x).Nonempty := by
  rintro ⟨p, u, v, he, hm, -⟩
  rcases others_cases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h hm
  · exact h hm.swap

/-! ## One step of three robots -/

/-- The three robots in any order. -/
theorem snapshot_three (c : Config 3) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    strongSnapshot c = {c i, c j, c k} := by
  have h : (Finset.univ : Finset (Fin 3)).val = {i, j, k} := by
    revert i j k; decide
  rw [strongSnapshot, h]
  rfl

/-- The points of three robots in any order. -/
theorem points_three (c : Config 3) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    points c = {c i, c j, c k} := by
  have h : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
    revert i j k; decide
  rw [points, h]
  simp [Finset.image_insert]

/-- A robot that is not one of two is the third. -/
theorem fin3_cases {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (l : Fin 3) :
    l = i ∨ l = j ∨ l = k := by
  revert i j k l; decide

/-- Three robots that are not on an equilateral triangle have a mover. -/
theorem exists_mover_robot (c : Config 3) (hc : Function.Injective c) (h : ¬ Equi (points c)) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Mover (c i) (c j) (c k) := by
  rw [points_three c (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)] at h
  rcases exists_mover (hc.ne (by decide)) h with h | h | h
  · exact ⟨0, 1, 2, by decide, by decide, by decide, h⟩
  · exact ⟨1, 0, 2, by decide, by decide, by decide, h⟩
  · exact ⟨2, 0, 1, by decide, by decide, by decide, h⟩

/-- **One step**: in a configuration that is not equilateral there is one robot such that, whatever
the active set, nothing changes without it, and the next pattern is formed with it. -/
theorem step_three (S : SeqData) (hS : ∀ i, (S.2 i).card = 3) (hm : 0 < S.1) (c : Config 3)
    (hc : Function.Injective c) (h : ¬ Equi (points c)) :
    ∃ i : Fin 3, ∀ (A : Set (Fin 3)) (c' : Config 3), AbsStep (orStay rule3 S) A c c' →
      (i ∉ A → c' = c) ∧
        (i ∈ A → ∃ Q, NextPat S (points c) Q ∧ DirectSim Q (points c')) := by
  obtain ⟨i, j, k, hij, hik, hjk, hmov⟩ := exists_mover_robot c hc h
  refine ⟨i, fun A c' hs => ?_⟩
  have stay : ∀ l, ¬ (rule3 S (strongSnapshot c) (c l)).Nonempty → c' l = c l := by
    intro l hl
    by_cases hA : l ∈ A
    · have := (hs l).1 hA
      rw [orStay_of_empty hl] at this
      exact this
    · exact (hs l).2 hA
  have hj : c' j = c j := by
    apply stay
    rw [snapshot_three c hij.symm hjk hik]
    exact rule3_empty hmov.unique
  have hk : c' k = c k := by
    apply stay
    rw [snapshot_three c hik.symm hjk.symm hij]
    exact rule3_empty hmov.swap.unique
  constructor
  · intro hi
    funext l
    rcases fin3_cases hij hik hjk l with rfl | rfl | rfl
    · exact (hs l).2 hi
    · exact hj
    · exact hk
  · intro hi
    have hne : (rule3 S (strongSnapshot c) (c i)).Nonempty := by
      obtain ⟨Q, hQ, hQ3⟩ : ∃ Q, NextPat S {c i, c j, c k} Q ∧ Q.card = 3 := by
        by_cases hex : ∃ l, DirectSim (S.2 l) {c i, c j, c k}
        · obtain ⟨l, hl⟩ := hex
          exact ⟨_, Or.inl ⟨l, ⟨(l.1 + 1) % S.1, Nat.mod_lt _ hm⟩, hl, rfl, rfl⟩, hS _⟩
        · exact ⟨_, Or.inr ⟨fun l hl => hex ⟨l, hl⟩, ⟨0, hm⟩, rfl, rfl⟩, hS _⟩
      obtain ⟨p, hp⟩ := exists_third hQ3 (hc.ne hjk)
      exact ⟨p, c j, c k, snapshot_three c hij hik hjk, hmov, Q, hQ, hp⟩
    have := (hs i).1 hi
    rw [orStay_of_nonempty hne, snapshot_three c hij hik hjk] at this
    obtain ⟨Q, hQ, hp⟩ := mem_rule3_mover this
    refine ⟨Q, ?_, ?_⟩
    · rwa [points_three c hij hik hjk]
    · rwa [points_three c' hij hik hjk, hj, hk]

/-! ## Fair runs -/

/-- In a fair run the next pattern is formed at a later round. -/
theorem advance (S : SeqData) (hS : ∀ i, (S.2 i).card = 3) (hm : 0 < S.1)
    {act : ℕ → Set (Fin 3)} {c : ℕ → Config 3} (hf : Fair act)
    (hr : AbsRun (orStay rule3 S) act c) (t : ℕ) (hc : Function.Injective (c t))
    (h : ¬ Equi (points (c t))) :
    ∃ t' > t, ∃ Q, NextPat S (points (c t)) Q ∧ DirectSim Q (points (c t')) := by
  classical
  obtain ⟨i, hi⟩ := step_three S hS hm (c t) hc h
  have hex := hf.2 i t
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have key : ∀ d, t + d ≤ Nat.find hex → c (t + d) = c t := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have e := ih (by omega)
      have hs := hr (t + d)
      rw [e] at hs
      exact (hi _ _ hs).1 fun ha => Nat.find_min hex (m := t + d) (by omega) ⟨by omega, ha⟩
  have hl := key (Nat.find hex - t) (by omega)
  rw [show t + (Nat.find hex - t) = Nat.find hex by omega] at hl
  have hs := hr (Nat.find hex)
  rw [hl] at hs
  exact ⟨Nat.find hex + 1, by omega, (hi _ _ hs).2 h2⟩

/-- A property that is met once and passes from each index to the next at a later round is met
along an increasing sequence of rounds. -/
theorem exists_times {F : ℕ → ℕ → Prop} {t₀ : ℕ} (h0 : F 0 t₀)
    (hs : ∀ k t, F k t → ∃ t' > t, F (k + 1) t') : ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ k, F k (s k) := by
  choose g hg hF using hs
  let s : ∀ k, {t // F k t} := fun k =>
    Nat.rec ⟨t₀, h0⟩ (fun k p => ⟨g k p.1 p.2, hF k p.1 p.2⟩) k
  exact ⟨fun k => (s k).1, strictMono_nat_of_lt_succ fun k => hg k (s k).1 (s k).2,
    fun k => (s k).2⟩

/-- Three robots on three points are at distinct positions. -/
theorem injective_of_points {c : Config 3} (h : (points c).card = 3) : Function.Injective c := by
  have : (Finset.univ.image c).card = (Finset.univ : Finset (Fin 3)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact h
  exact fun x y hxy => Finset.card_image_iff.1 this (Finset.mem_coe.2 (Finset.mem_univ x))
    (Finset.mem_coe.2 (Finset.mem_univ y)) hxy

/-- **The rule forms the series**, from distinct positions that are not equilateral, for patterns
of three points of which no two are similar and none is equilateral. -/
theorem goal_three {m : ℕ} (hm : 0 < m) (seq : Fin m → Finset P)
    (hd : ∀ i j, i ≠ j → ¬ DirectSim (seq i) (seq j)) (h3 : ∀ i, (seq i).card = 3)
    (hE : ∀ i, ¬ Equi (seq i)) {act : ℕ → Set (Fin 3)} {c : ℕ → Config 3} (hf : Fair act)
    (hr : AbsRun (orStay rule3 ⟨m, seq⟩) act c) (hc : Function.Injective (c 0))
    (h : ¬ Equi (points (c 0))) : GoalSetDirect hm c seq := by
  have next : ∀ a k t, DirectSim (seq ⟨(a + k) % m, Nat.mod_lt _ hm⟩) (points (c t)) →
      ∃ t' > t, DirectSim (seq ⟨(a + (k + 1)) % m, Nat.mod_lt _ hm⟩) (points (c t')) := by
    intro a k t ht
    have hinj : Function.Injective (c t) :=
      injective_of_points ((directSim_card ht).trans (h3 _))
    have hne : ¬ Equi (points (c t)) := fun h => hE _ (h.map (directSim_symm ht))
    obtain ⟨t', htt, Q, hQ, hQt⟩ := advance ⟨m, seq⟩ h3 hm hf hr t hinj hne
    refine ⟨t', htt, ?_⟩
    rcases hQ with ⟨i, j, hi, hj, rfl⟩ | ⟨hno, -⟩
    · change Fin m at i j
      change j.1 = (i.1 + 1) % m at hj
      have hii : i = ⟨(a + k) % m, Nat.mod_lt _ hm⟩ := by
        by_contra hne
        exact hd _ _ hne (directSim_trans hi (directSim_symm ht))
      have hjj : j = ⟨(a + (k + 1)) % m, Nat.mod_lt _ hm⟩ := by
        apply Fin.ext
        rw [hj, hii]
        show ((a + k) % m + 1) % m = (a + (k + 1)) % m
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [← hjj]
      exact hQt
    · exact absurd ht (hno _)
  have start : ∃ a < m, ∃ t₀, DirectSim (seq ⟨(a + 0) % m, Nat.mod_lt _ hm⟩) (points (c t₀)) := by
    by_cases hex : ∃ i, DirectSim (seq i) (points (c 0))
    · obtain ⟨i, hi⟩ := hex
      refine ⟨i.1, i.2, 0, ?_⟩
      have : (⟨(i.1 + 0) % m, Nat.mod_lt _ hm⟩ : Fin m) = i :=
        Fin.ext (Nat.mod_eq_of_lt i.2)
      rwa [this]
    · obtain ⟨t', -, Q, hQ, hQt⟩ := advance ⟨m, seq⟩ h3 hm hf hr 0 hc h
      rcases hQ with ⟨i, j, hi, -⟩ | ⟨-, j, hj, rfl⟩
      · exact absurd ⟨i, hi⟩ hex
      · refine ⟨0, hm, t', ?_⟩
        change Fin m at j
        have : (⟨(0 + 0) % m, Nat.mod_lt _ hm⟩ : Fin m) = j :=
          Fin.ext (by rw [hj]; exact Nat.zero_mod m)
        rw [this]
        exact hQt
  obtain ⟨a, ha, t₀, h0⟩ := start
  obtain ⟨s, hs, hF⟩ := exists_times
    (F := fun k t => DirectSim (seq ⟨(a + k) % m, Nat.mod_lt _ hm⟩) (points (c t))) h0 (next a)
  refine ⟨fun i => s (i + (m - a)), fun i j hij => hs (by omega), fun i => ?_⟩
  have e : (⟨i % m, Nat.mod_lt i hm⟩ : Fin m) = ⟨(a + (i + (m - a))) % m, Nat.mod_lt _ hm⟩ := by
    apply Fin.ext
    show i % m = (a + (i + (m - a))) % m
    rw [show a + (i + (m - a)) = i + m by omega, Nat.add_mod_right]
  rw [e]
  exact hF _

/-! ## The case `n = 3` of Theorem 1 -/

/-- **Theorem 1 of [Das2015Sequences], "if", for `n = 3`** (p. 138): the rule solves every instance
of the class with three robots, in every fair abstract run. -/
theorem three_solvesAbs (w : SeqWorld) (hw : Class1 w) (h3 : w.1 = 3) :
    SolvesAbs (orStay rule3 w.2.2.data) w := by
  obtain ⟨hst, hE⟩ := not_equi_of_class hw h3
  obtain ⟨n, m, inst⟩ := w
  obtain rfl : n = 3 := h3
  intro act c hf h0 hr
  refine goal_three inst.length inst.seq hw.1.distinct hw.1.size hE hf hr ?_ ?_
  · rw [h0]; exact inst.startDistinct
  · rw [h0]; exact hst

/-- A relation that agrees with the rule on three robots solves these instances too (for the
assembly in S6, where the other cases use other rules). -/
theorem three_solvesAbs_of_agree (R : Multiset P → P → Set P) (w : SeqWorld) (hw : Class1 w)
    (h3 : w.1 = 3) (hR : ∀ C x, C.card = 3 → R C x ⊆ orStay rule3 w.2.2.data C x) :
    SolvesAbs R w := by
  intro act c hf h0 hr
  refine three_solvesAbs w hw h3 act c hf h0 fun t i => ⟨fun hi => ?_, (hr t i).2⟩
  exact hR _ _ (by simp [strongSnapshot, h3]) ((hr t i).1 hi)

/-- **The case `n = 3` at the engine of `model_ssync_chirality`**: one program for all series and
starts of the class with three robots. -/
theorem three_solves (w : SeqWorld) (hw : Class1 w) (h3 : w.1 = 3) :
    SeqSolves axes goalRecord parts .direct (run (progU (orStay rule3) rule3_isRule).1 w.1) w :=
  solves_of_rule _ rule3_isRule w (three_solvesAbs w hw h3)

end

end MobilityMatters.Survey.PatternSequences.Das2015.ThreeRobots
