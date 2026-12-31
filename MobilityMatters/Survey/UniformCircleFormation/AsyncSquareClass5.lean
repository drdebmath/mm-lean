module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareVocab
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClass2
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClass3
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareThinExit
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Square formation in ASYNC: the Scissors class of the cautious policy

This is about our own repaired program and invariant (`SquarePolicyTwo`, hub task #6923), not the
printed one of [Mamino2016Square]. The file proves the three proof tasks of class 5 for the
intended vocabulary `squareVocab`. No survey row is proved here.

| Source | Lean name | Status | Hypotheses |
| --- | --- | --- | --- |
| own rule; nominal move of Mamino2016Square §4, Scissors, p. 4 | `squareVocab_way_five` : `WayAt squareVocab 5` | PROVED | none beyond those in `WayAt` (distinct positions, class 5) |
| own invariant #6923; the class changes are those of the Scissors case in the proof of Mamino2016Square Theorem 8, p. 6 | `squareVocab_step_five` : `StepAt squareVocab 5` | PROVED | none beyond those in `StepAt` (distinct positions, class 5, `Held`, a point of the booked segment) |
| own invariant #6923 | `squareVocab_keep_five` : `KeepAt squareVocab 5` | PROVED | none beyond those in `KeepAt` (as `StepAt`, and `Held` for the other robot) |

The proof uses `squareVocab_way_two` (#6955) and `squareVocab_way_three` (#6956): after a move into
class 2 or 3 every robot needs some waypoint.

## Proof

* Coordinates (`FiveSc`, `sc_exists`): the targets are `(0,-1)`, `(1,0)`, `(0,1)`, `(-1,0)`, and
  robots `0`, `1`, `2`, `3` are off their targets by `a`, `b`, `c`, `e`. In class 5 all four are
  nonnegative (`sc_nonneg`) and are the values of `excess`. The four turns are the inequalities
  `FiveGood`. The relabellings `fiveS`, `fiveR` keep this form, so the mover is robot `0`
  (`st_pick`), and `Held` does not depend on the labelling (`held_perm`, `held_five_iff`).
* Class numbers: `sc_five`, `sc_four`, `sc_two`, `sc_line`. If the offsets decrease and a thin
  hexagon appears whose main diagonal is a side, there was one before (`up_side`, `mono_thin`).
* `FiveGo a b c e r` lists the booked endpoints of robot `0` in coordinates: its position; anywhere
  when no other robot is external, or when a `SweepCarry` applies; not beyond half of the way to the
  line of `2` and `3` when `1`, `2` are external; not beyond the border of the hexagon when `1`, `3`
  are external. `held_go` and `go_held` prove that these are exactly the held ones.
* A move of robot `0` from `a` to `a' < a` (`move_zero`):
  * the class stays 5, and all four conditions persist (`keep_zero`, …, `keep_three`);
  * the class becomes 4, only when `a' = c = 0`. The other two robots then have a `SweepCarry`
    (`four_int`), or nothing to go and a waypoint (`four_ext`);
  * the class becomes 3, only at the booked endpoint on the line of `2` and `3` (`go_turn`), or 2,
    only at the booked endpoint on the border of the hexagon. Then nobody has anything left to go.
* `Carried`: its first two cases need class 2, so only `SweepCarry` occurs in class 5
  (`held_five_iff`). It is preserved as part of `FiveGo`.
* `rule_nominal`: a robot is `Internal` in the sense of the paper exactly when its excess is below
  `1` (`st_internal`), and the rule moves only robots that the Scissors plan moves.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquarePolicyTwo

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry
open MobilityMatters.Survey.UniformCircleFormation.SquareClasses
open MobilityMatters.Survey.UniformCircleFormation.SquarePlans
open MobilityMatters.Survey.UniformCircleFormation.SquareThinExit (cs_bounds sd_perm perm24)

/-! ## Coordinates along the guidelines -/

/-- The point with coordinates `p`, `q` for the centre `o` and the axes `u`, `v`. -/
noncomputable def fivePt (o u v : P) (p q : ℝ) : P := o + p • u + q • v

/-- `u` and `v` are orthogonal, of the same positive length. -/
def FiveAx (u v : P) : Prop := u ≠ 0 ∧ (v = quarterTurn u ∨ v = -quarterTurn u)

/-- Coordinates of a labelled configuration. The targets are `(0,-1)`, `(1,0)`, `(0,1)`, `(-1,0)`;
the robots are off their targets by `a`, `b`, `c`, `e`, with the signs of the Scissors class. -/
structure FiveSc (z : Config 4) (o u v : P) (a b c e : ℝ) : Prop where
  ax : FiveAx u v
  h0 : z 0 = fivePt o u v a (-1)
  h1 : z 1 = fivePt o u v 1 (-b)
  h2 : z 2 = fivePt o u v (-c) 1
  h3 : z 3 = fivePt o u v (-1) e

/-- The four turns of the quadrilateral are positive. -/
def FiveGood (a b c e : ℝ) : Prop :=
  0 < 2 + e - b - a * (e + b) ∧ 0 < 2 - a + c - b * (a + c) ∧
    0 < 2 + b - e - c * (b + e) ∧ 0 < 2 - c + a - e * (a + c)

/-- All four offsets are nonnegative. -/
def FiveNn (a b c e : ℝ) : Prop := 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ e

/-- The thin hexagon, in coordinates. -/
def FiveThin (p p' q q' r r' : ℝ) : Prop :=
  0 ≤ (q - p) * (r - p) + (q' - p') * (r' - p') ∧
  (q - p) * (r - p) + (q' - p') * (r' - p') ≤ (q - p) * (q - p) + (q' - p') * (q' - p') ∧
  |(q - p) * (r' - p') - (q' - p') * (r - p)| ≤
    thinSin * ((q - p) * (q - p) + (q' - p') * (q' - p')) ∧
  thinCos * |(q - p) * (r' - p') - (q' - p') * (r - p)| ≤
    thinSin * ((q - p) * (r - p) + (q' - p') * (r' - p')) ∧
  thinCos * |(q - p) * (r' - p') - (q' - p') * (r - p)| ≤
    thinSin * ((q - p) * (q - p) + (q' - p') * (q' - p') -
      ((q - p) * (r - p) + (q' - p') * (r' - p')))

theorem ax_form {u v : P} (h : FiveAx u v) : ∃ κ N : ℝ, 0 < N ∧ |κ| = N ∧
    (v = quarterTurn u ∧ κ = N ∨ v = -quarterTurn u ∧ κ = -N) ∧
    (∀ (o : P) (p p' q q' r r' : ℝ),
      orient (fivePt o u v p p') (fivePt o u v q q') (fivePt o u v r r') =
        κ * ((q - p) * (r' - p') - (q' - p') * (r - p))) ∧
    ∀ (o : P) (p p' q q' r r' s s' : ℝ),
      sqDot (fivePt o u v q q' - fivePt o u v p p') (fivePt o u v s s' - fivePt o u v r r') =
        N * ((q - p) * (s - r) + (q' - p') * (s' - r')) := by
  obtain ⟨hu, hv⟩ := h
  have hN := dot_self_pos hu
  rcases hv with rfl | rfl
  · refine ⟨sqDot u u, sqDot u u, hN, abs_of_pos hN, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩ <;> intros <;>
      simp only [cv_orient_eq, dot_eq, fivePt, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, qt0, qt1] <;> ring
  · refine ⟨-sqDot u u, sqDot u u, hN, by rw [abs_neg, abs_of_pos hN],
      Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩ <;>
      intros <;>
      simp only [cv_orient_eq, dot_eq, fivePt, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.neg_apply, smul_eq_mul, qt0, qt1] <;> ring

private theorem thin_pt {u v : P} (h : FiveAx u v) (o : P) (p p' q q' r r' : ℝ) :
    InThin (fivePt o u v p p') (fivePt o u v q q') (fivePt o u v r r') ↔
      FiveThin p p' q q' r r' := by
  obtain ⟨κ, N, hN, hκ, -, ho, hd⟩ := ax_form h
  have hc := ho o p p' q q' r r'
  unfold orient at hc
  unfold InThin FiveThin
  simp only [hc, hd, abs_mul, hκ]
  generalize (q - p) * (r - p) + (q' - p') * (r' - p') = s
  generalize (q - p) * (q - p) + (q' - p') * (q' - p') = w
  generalize |(q - p) * (r' - p') - (q' - p') * (r - p)| = t
  have := cf_thin_real hN s w t thinCos thinSin
  have e1 : ∀ m l : ℝ, m * t ≤ l ↔ m * t ≤ l := fun _ _ => Iff.rfl
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨by nlinarith, by nlinarith, ?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨by nlinarith, by nlinarith, ?_, ?_, ?_⟩ <;> nlinarith

theorem thin_swap (a b z : P) : InThin a b z ↔ InThin b a z := by
  have h1 : sqDot (a - b) (z - b) = sqDot (b - a) (b - a) - sqDot (b - a) (z - a) := by
    simp only [dot_eq, PiLp.sub_apply]; ring
  have h2 : sqDot (a - b) (a - b) = sqDot (b - a) (b - a) := by
    simp only [dot_eq, PiLp.sub_apply]; ring
  have h3 : sqCross (a - b) (z - b) = -sqCross (b - a) (z - a) := by
    simp only [cv_cross_eq, PiLp.sub_apply]; ring
  unfold InThin
  simp only [h1, h2, h3, abs_neg, sub_sub_cancel, sub_nonneg, sub_le_self_iff]
  tauto

/-! ## The symmetries of the sign pattern -/

/-- The relabelling `0 ↔ 1`, `2 ↔ 3`. -/
def fiveS : Fin 4 ≃ Fin 4 := (Equiv.swap 0 1).trans (Equiv.swap 2 3)

/-- The relabelling `0 ↔ 2`, `1 ↔ 3`. -/
def fiveR : Fin 4 ≃ Fin 4 := Equiv.addRight 2

theorem s_vals : fiveS 0 = 1 ∧ fiveS 1 = 0 ∧ fiveS 2 = 3 ∧ fiveS 3 = 2 := by decide
theorem r_vals : fiveR 0 = 2 ∧ fiveR 1 = 3 ∧ fiveR 2 = 0 ∧ fiveR 3 = 1 := by decide

private theorem ax_neg {u v : P} (h : FiveAx u v) : FiveAx (-u) (-v) := by
  have hq : quarterTurn (-u) = -quarterTurn u := by
    rw [← neg_one_smul ℝ u, qt_smul, neg_one_smul]
  refine ⟨neg_ne_zero.2 h.1, ?_⟩
  rw [hq]
  rcases h.2 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem ax_flip {u v : P} (h : FiveAx u v) : FiveAx (-v) (-u) := by
  have hq : ∀ w : P, quarterTurn (-w) = -quarterTurn w := fun w => by
    rw [← neg_one_smul ℝ w, qt_smul, neg_one_smul]
  have := qt_ne h.1
  rcases h.2 with rfl | rfl
  · exact ⟨neg_ne_zero.2 this, Or.inr (by rw [hq, qt_qt, neg_neg])⟩
  · exact ⟨by rwa [neg_neg], Or.inl (by rw [neg_neg, qt_qt])⟩

section Sc

variable {z : Config 4} {o u v : P} {a b c e : ℝ}

theorem sc_s (h : FiveSc z o u v a b c e) : FiveSc (z ∘ fiveS) o (-v) (-u) b a e c := by
  obtain ⟨s0, s1, s2, s3⟩ := s_vals
  refine ⟨ax_flip h.ax, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Function.comp, s0, s1, s2, s3, h.h0, h.h1, h.h2, h.h3, fivePt] <;> module

theorem sc_r (h : FiveSc z o u v a b c e) : FiveSc (z ∘ fiveR) o (-u) (-v) c e a b := by
  obtain ⟨s0, s1, s2, s3⟩ := r_vals
  refine ⟨ax_neg h.ax, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Function.comp, s0, s1, s2, s3, h.h0, h.h1, h.h2, h.h3, fivePt] <;> module

omit z o u v in
theorem good_s : FiveGood a b c e → FiveGood b a e c := by
  rintro ⟨h0, h1, h2, h3⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
omit z o u v in
theorem good_r : FiveGood a b c e → FiveGood c e a b := by
  rintro ⟨h0, h1, h2, h3⟩; refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
omit z o u v in
private theorem nn_s : FiveNn a b c e → FiveNn b a e c := fun ⟨h0, h1, h2, h3⟩ => ⟨h1, h0, h3, h2⟩
omit z o u v in
private theorem nn_r : FiveNn a b c e → FiveNn c e a b := fun ⟨h0, h1, h2, h3⟩ => ⟨h2, h3, h0, h1⟩

/-! ## Turns, targets and distances -/

private theorem sc_turns (h : FiveSc z o u v a b c e) (hg : FiveGood a b c e) :
    (v = quarterTurn u → ∀ i, 0 < orient (z i) (z (i + 1)) (z (i + 2))) ∧
    (v = -quarterTurn u → ∀ i, orient (z i) (z (i + 1)) (z (i + 2)) < 0) := by
  obtain ⟨κ, N, hN, -, hs, ho, -⟩ := ax_form h.ax
  obtain ⟨g0, g1, g2, g3⟩ := hg
  have hne := qt_ne h.ax.1
  have key : ∃ t : Fin 4 → ℝ, (∀ i, 0 < t i) ∧
      ∀ i, orient (z i) (z (i + 1)) (z (i + 2)) = κ * t i := by
    refine ⟨![2 - a + c - b * (a + c), 2 + b - e - c * (b + e), 2 - c + a - e * (a + c),
      2 + e - b - a * (e + b)], ?_, ?_⟩
    · intro i; fin_cases i <;> assumption
    · intro i
      fin_cases i
      · change orient (z 0) (z 1) (z 2) = κ * (2 - a + c - b * (a + c))
        rw [h.h0, h.h1, h.h2, ho]; ring
      · change orient (z 1) (z 2) (z 3) = κ * (2 + b - e - c * (b + e))
        rw [h.h1, h.h2, h.h3, ho]; ring
      · change orient (z 2) (z 3) (z 0) = κ * (2 - c + a - e * (a + c))
        rw [h.h2, h.h3, h.h0, ho]; ring
      · change orient (z 3) (z 0) (z 1) = κ * (2 + e - b - a * (e + b))
        rw [h.h3, h.h0, h.h1, ho]; ring
  obtain ⟨t, ht, hk⟩ := key
  have hvv : v ≠ -v := by
    intro hvv
    have h2 : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rw 2 [hvv]; exact add_neg_cancel v
    have hv0 := (smul_eq_zero.1 h2).resolve_left (by norm_num)
    rcases h.ax.2 with h' | h' <;> rw [h'] at hv0
    · exact hne hv0
    · exact hne (neg_eq_zero.1 hv0)
  constructor <;> intro hv i <;> rw [hk]
  · rcases hs with ⟨-, rfl⟩ | ⟨h', -⟩
    · exact mul_pos hN (ht i)
    · exact absurd (h'.trans (congrArg _ hv.symm)) hvv
  · rcases hs with ⟨h', -⟩ | ⟨-, rfl⟩
    · exact absurd (hv.trans (congrArg _ h'.symm)) hvv
    · nlinarith [mul_pos hN (ht i)]

theorem sc_strict (h : FiveSc z o u v a b c e) (hg : FiveGood a b c e) :
    StrictCycle z := by
  obtain ⟨h1, h2⟩ := sc_turns h hg
  rcases h.ax.2 with hv | hv
  · exact Or.inl (h1 hv)
  · exact Or.inr (h2 hv)

private theorem sc_perp (h : FiveSc z o u v a b c e) (hs : a + b + c + e ≠ 0) : ¬ DiagPerp z := by
  obtain ⟨κ, N, hN, -, -, -, hd⟩ := ax_form h.ax
  unfold DiagPerp
  rw [h.h0, h.h1, h.h2, h.h3, hd]
  intro h0
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact hN.ne' h1
  · exact hs (by linarith)

theorem sc_label (h : FiveSc z o u v a b c e) (hg : FiveGood a b c e)
    (hs : a + b + c + e ≠ 0) : SquareLabelling z := ⟨sc_strict h hg, sc_perp h hs⟩

private theorem sc_W (h : FiveSc z o u v a b c e) (hg : FiveGood a b c e) :
    W z = (a + b + c + e) • u := by
  obtain ⟨h1, h2⟩ := sc_turns h hg
  have hP : Pos z ↔ 0 < orient (z 3) (z 0) (z 1) := by unfold Pos; rw [cross_pos_eq]
  rcases h.ax.2 with hv | hv
  · rw [W_pos (hP.2 (h1 hv 3)), h.h0, h.h1, h.h2, h.h3]
    apply P_ext <;>
      simp only [hv, fivePt, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, qt0,
        qt1] <;> ring
  · rw [W_npos (fun h' => absurd (h2 hv 3) (not_lt.2 (hP.1 h').le)), h.h0, h.h1, h.h2, h.h3]
    apply P_ext <;>
      simp only [hv, fivePt, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
        smul_eq_mul, qt0, qt1] <;> ring

theorem sc_targets (h : FiveSc z o u v a b c e) (hg : FiveGood a b c e)
    (hs : a + b + c + e ≠ 0) : targetCentre z = o ∧ vertexTarget z 0 = fivePt o u v 0 (-1) ∧
      vertexTarget z 1 = fivePt o u v 1 0 ∧ vertexTarget z 2 = fivePt o u v 0 1 ∧
      vertexTarget z 3 = fivePt o u v (-1) 0 := by
  have hW := sc_W h hg
  have hW0 : W z ≠ 0 := by rw [hW]; exact smul_ne_zero hs h.ax.1
  obtain ⟨c0, c1, t0a, t0b, t1a, t1b, t2a, t2b, t3a, t3b⟩ := vt_dots hW0
  have key : ∀ q w : P, sqDot q (W z) = sqDot w (W z) →
      sqDot q (quarterTurn (W z)) = sqDot w (quarterTurn (W z)) → q = w :=
    fun q w => eq_of_dots hW0
  rw [hW] at c0 c1 t0a t0b t1a t1b t2a t2b t3a t3b key
  rcases h.ax.2 with hv | hv <;>
  refine ⟨key _ _ ?_ ?_, key _ _ ?_ ?_, key _ _ ?_ ?_, key _ _ ?_ ?_, key _ _ ?_ ?_⟩ <;>
    simp only [c0, c1, t0a, t0b, t1a, t1b, t2a, t2b, t3a, t3b, h.h0, h.h1, h.h2, h.h3] <;>
    simp only [hv, fivePt, dot_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
      qt0, qt1] <;> ring

private theorem ax_norm (h : FiveAx u v) : ‖v‖ = ‖u‖ := by
  have : ‖quarterTurn u‖ = ‖u‖ := by
    have := dot_qt_qt u u
    simp only [sqDot, real_inner_self_eq_norm_sq] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  rcases h.2 with rfl | rfl
  · exact this
  · rw [norm_neg, this]

theorem dist_x (o u v : P) (r r' q : ℝ) :
    dist (fivePt o u v r q) (fivePt o u v r' q) = |r - r'| * ‖u‖ := by
  rw [dist_eq_norm, show fivePt o u v r q - fivePt o u v r' q = (r - r') • u by
    unfold fivePt; module, norm_smul, Real.norm_eq_abs]

private theorem pt_flip (o u v : P) (p q : ℝ) : fivePt o u v p q = fivePt o v u q p := by
  unfold fivePt; module

theorem dist_y (h : FiveAx u v) (o : P) (p r r' : ℝ) :
    dist (fivePt o u v p r) (fivePt o u v p r') = |r - r'| * ‖u‖ := by
  rw [pt_flip, pt_flip o u v p r', dist_x, ax_norm h]

private theorem sc_excess (h : FiveSc z o u v a b c e) (hg : FiveGood a b c e)
    (hn : FiveNn a b c e) (hs : a + b + c + e ≠ 0) :
    excess z 0 = a ∧ excess z 1 = b ∧ excess z 2 = c ∧ excess z 3 = e := by
  obtain ⟨tc, t0, t1, t2, t3⟩ := sc_targets h hg hs
  obtain ⟨ha, hb, hc, he⟩ := hn
  have hu : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 h.ax.1
  have ho : o = fivePt o u v 0 0 := by unfold fivePt; module
  have d0 : dist (fivePt o u v 0 (-1)) o = ‖u‖ := by
    have := dist_y h.ax o 0 (-1) 0; rw [← ho] at this; simpa using this
  have d1 : dist (fivePt o u v 1 0) o = ‖u‖ := by
    have := dist_x o u v 1 0 0; rw [← ho] at this; simpa using this
  have d2 : dist (fivePt o u v 0 1) o = ‖u‖ := by
    have := dist_y h.ax o 0 1 0; rw [← ho] at this; simpa using this
  have d3 : dist (fivePt o u v (-1) 0) o = ‖u‖ := by
    have := dist_x o u v (-1) 0 0; rw [← ho] at this; simpa using this
  unfold excess
  rw [tc, t0, t1, t2, t3, h.h0, h.h1, h.h2, h.h3, d0, d1, d2, d3]
  simp only [dist_x, dist_y h.ax, mul_div_assoc, div_self hu, mul_one, sub_zero, abs_neg,
    abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc, abs_of_nonneg he, and_self]

theorem sc_at (h : FiveSc z o u v a b c e) (hg : FiveGood a b c e)
    (hs : a + b + c + e ≠ 0) :
    (AtTarget z 0 ↔ a = 0) ∧ (AtTarget z 1 ↔ b = 0) ∧ (AtTarget z 2 ↔ c = 0) ∧
      (AtTarget z 3 ↔ e = 0) := by
  obtain ⟨tc, t0, t1, t2, t3⟩ := sc_targets h hg hs
  have hu : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 h.ax.1
  unfold AtTarget
  rw [t0, t1, t2, t3, h.h0, h.h1, h.h2, h.h3]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← dist_eq_zero] <;> simp only [dist_x, dist_y h.ax] <;> simp [hu]

/-! ## Points of a pathway -/

theorem seg_x {o u v p : P} {r r' q : ℝ} (hr : r' ≤ r) :
    p ∈ segment ℝ (fivePt o u v r q) (fivePt o u v r' q) ↔
      ∃ s, r' ≤ s ∧ s ≤ r ∧ p = fivePt o u v s q := by
  constructor
  · rintro ⟨m, n, hm, hn, hmn, rfl⟩
    have : m = 1 - n := by linarith
    subst this
    refine ⟨(1 - n) * r + n * r', by nlinarith [mul_nonneg hm (sub_nonneg.2 hr)],
      by nlinarith [mul_nonneg hn (sub_nonneg.2 hr)], ?_⟩
    unfold fivePt; module
  · rintro ⟨s, h1, h2, rfl⟩
    rcases hr.eq_or_lt with rfl | hlt
    · have : s = r' := le_antisymm h2 h1
      subst this
      exact left_mem_segment ℝ _ _
    · have hd : 0 < r - r' := by linarith
      refine ⟨(s - r') / (r - r'), (r - s) / (r - r'), by positivity, by
        apply div_nonneg <;> linarith, by field_simp; ring, ?_⟩
      have e1 : (s - r') / (r - r') = 1 - (r - s) / (r - r') := by field_simp; ring
      have e2 : s = r - (r - s) / (r - r') * (r - r') := by field_simp; ring
      generalize (r - s) / (r - r') = t at e1 e2 ⊢
      rw [e1, e2]
      unfold fivePt; module

theorem fivePt_inj {o u v : P} (hu : u ≠ 0) {r r' q : ℝ}
    (h : fivePt o u v r q = fivePt o u v r' q) : r = r' := by
  have := dist_x o u v r r' q
  rw [h, dist_self] at this
  rcases mul_eq_zero.1 this.symm with h1 | h1
  · linarith [abs_eq_zero.1 h1]
  · exact absurd (norm_eq_zero.1 h1) hu

theorem sc_up (h : FiveSc z o u v a b c e) (r : ℝ) :
    FiveSc (Function.update z 0 (fivePt o u v r (-1))) o u v r b c e :=
  ⟨h.ax, by simp, by simp [h.h1], by simp [h.h2], by simp [h.h3]⟩

private theorem sc_inj (h : FiveSc z o u v a b c e) (hn : FiveNn a b c e)
    (h1 : ¬ (a = 1 ∧ b = 1)) (h2 : ¬ (c = 1 ∧ e = 1)) : Function.Injective z := by
  obtain ⟨κ, N, hN, -, -, -, hd⟩ := ax_form h.ax
  obtain ⟨ha, hb, hc, he⟩ := hn
  have key : ∀ p p' q q' : ℝ, fivePt o u v p p' = fivePt o u v q q' → p = q ∧ p' = q' := by
    intro p p' q q' heq
    have := hd o p p' q q' p p' q q'
    rw [heq, sub_self, dot_zero] at this
    have h0 := (mul_eq_zero.1 this.symm).resolve_left hN.ne'
    constructor <;> nlinarith [mul_self_nonneg (q - p), mul_self_nonneg (q' - p')]
  have k01 : z 0 ≠ z 1 := fun h' => by
    rw [h.h0, h.h1] at h'; obtain ⟨h3, h4⟩ := key _ _ _ _ h'; exact h1 ⟨h3, by linarith⟩
  have k02 : z 0 ≠ z 2 := fun h' => by
    rw [h.h0, h.h2] at h'; obtain ⟨h3, h4⟩ := key _ _ _ _ h'; norm_num at h4
  have k03 : z 0 ≠ z 3 := fun h' => by
    rw [h.h0, h.h3] at h'; obtain ⟨h3, h4⟩ := key _ _ _ _ h'; linarith
  have k12 : z 1 ≠ z 2 := fun h' => by
    rw [h.h1, h.h2] at h'; obtain ⟨h3, h4⟩ := key _ _ _ _ h'; linarith
  have k13 : z 1 ≠ z 3 := fun h' => by
    rw [h.h1, h.h3] at h'; obtain ⟨h3, h4⟩ := key _ _ _ _ h'; norm_num at h3
  have k23 : z 2 ≠ z 3 := fun h' => by
    rw [h.h2, h.h3] at h'; obtain ⟨h3, h4⟩ := key _ _ _ _ h'; exact h2 ⟨by linarith, by linarith⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd hij ‹_›
    | exact absurd hij.symm ‹_›

end Sc

/-! ## Strictly convex positions are not in classes 1 and 3 -/

theorem five_orient_mix (p q r s : P) {m n : ℝ} (h : m + n = 1) :
    orient p q (m • r + n • s) = m * orient p q r + n * orient p q s := by
  have : m = 1 - n := by linarith
  subst this
  simp only [cv_orient_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem orient_left (p q : P) : orient p q p = 0 := by
  simp only [cv_orient_eq]; ring

theorem orient_right (p q : P) : orient p q q = 0 := by
  simp only [cv_orient_eq]; ring

private theorem adj_case {z : Config 4} (hz : StrictCycle z) {τ : Fin 4 ≃ Fin 4} {m : Fin 4}
    (h1 : τ 0 = m ∧ τ 2 = m + 1 ∨ τ 0 = m + 1 ∧ τ 2 = m)
    (h2 : τ 1 = m + 2 ∧ τ 3 = m + 3 ∨ τ 1 = m + 3 ∧ τ 3 = m + 2) :
    0 < orient (z (τ 0)) (z (τ 2)) (z (τ 1)) * orient (z (τ 0)) (z (τ 2)) (z (τ 3)) := by
  have := side_pos hz m
  rcases h1 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases h2 with ⟨k, k'⟩ | ⟨k, k'⟩ <;> rw [h, h', k, k'] <;>
    first
    | exact this
    | (rw [mul_comm]; exact this)
    | (rw [orient_swap, orient_swap (z m) _ (z (m + 3)), neg_mul_neg]; exact this)
    | (rw [orient_swap, orient_swap (z m) _ (z (m + 2)), neg_mul_neg, mul_comm]; exact this)

theorem perm_opp {z : Config 4} (hz : StrictCycle z) {τ : Fin 4 ≃ Fin 4}
    (hτ : StrictCycle (z ∘ τ)) (i : Fin 4) : τ (i + 2) = τ i + 2 := by
  rcases perm_cases τ with ⟨k, h⟩ | ⟨k, h⟩ | ⟨m, h1, h2⟩
  · rw [h, h]; omega
  · rw [h, h]; omega
  · exact absurd (adj_case hz h1 h2) (not_lt.2 (diag_neg hτ).le)

private theorem not_fits_one {z : Config 4} (hz : SquareLabelling z) : ¬ FitsClass 1 z := by
  rintro ⟨τ, hp, c, h02, h13⟩
  rcases perm_cases τ with ⟨k, h⟩ | ⟨k, h⟩ | ⟨m, h1, h2⟩
  · have : z ∘ τ = z ∘ fun i => i + k := funext fun i => by simp [h]
    rw [this] at hp
    exact (compat_rotk hz k).2.2 hp
  · have : z ∘ τ = z ∘ fun i => k - i := funext fun i => by simp [h]
    rw [this] at hp
    exact (compat_refl hz k).2.2 hp
  · have hs := adj_case hz.1 h1 h2
    obtain ⟨s, t, hs0, ht0, hst, rfl⟩ := h02
    obtain ⟨s', t', hs', ht', hst', h'⟩ := h13
    have e1 := five_orient_mix (z (τ 0)) (z (τ 2)) (z (τ 0)) (z (τ 2)) hst
    have e2 := five_orient_mix (z (τ 0)) (z (τ 2)) (z (τ 1)) (z (τ 3)) hst'
    simp only [Function.comp] at h'
    rw [h', e1, orient_left, orient_right] at e2
    generalize orient (z (τ 0)) (z (τ 2)) (z (τ 1)) = x at *
    generalize orient (z (τ 0)) (z (τ 2)) (z (τ 3)) = y at *
    have h3 : s' * (x * x) + t' * (x * y) = 0 := by linear_combination -x * e2
    have hx : 0 < x * x := by
      apply mul_self_pos.2; rintro rfl; simp at hs
    rcases hs'.eq_or_lt with rfl | h4
    · have : t' = 1 := by linarith
      subst this; linarith
    · nlinarith [mul_pos h4 hx, mul_nonneg ht' hs.le]

private theorem not_fits_three {z : Config 4} (hz : StrictCycle z) : ¬ FitsClass 3 z := by
  rintro ⟨τ, -, p, ⟨s, t, hs, ht, hst, rfl⟩, ⟨s', t', hs', ht', hst', h'⟩⟩
  simp only [Function.comp] at h'
  obtain ⟨i, hi⟩ : ∃ i, τ 3 = i := ⟨_, rfl⟩
  have hf : orient (z (i + 1)) (z (i + 3)) (z i) *
      orient (z (i + 1)) (z (i + 3)) (z (i + 2)) < 0 := by
    have e1 : orient (z (i + 1)) (z (i + 3)) (z i) = orient (z (i + 3)) (z (i + 3 + 1))
        (z (i + 3 + 2)) := by
      rw [show i + 3 + 1 = i by omega, show i + 3 + 2 = i + 1 by omega, orient_cyc]
    have e2 : orient (z (i + 1)) (z (i + 3)) (z (i + 2)) =
        -orient (z (i + 1)) (z (i + 1 + 1)) (z (i + 1 + 2)) := by
      rw [show i + 1 + 1 = i + 2 by omega, show i + 1 + 2 = i + 3 by omega, orient_swap23]
    rw [e1, e2]
    rcases hz with h | h
    · nlinarith [mul_pos (h (i + 3)) (h (i + 1))]
    · nlinarith [mul_pos_of_neg_of_neg (h (i + 3)) (h (i + 1))]
  have hm : ∀ m, m ≠ i → 0 ≤ orient (z (i + 1)) (z (i + 3)) (z m) *
      orient (z (i + 1)) (z (i + 3)) (z (i + 2)) := by
    intro m hm
    have : m = i + 1 ∨ m = i + 2 ∨ m = i + 3 := by omega
    rcases this with rfl | rfl | rfl
    · rw [orient_left, zero_mul]
    · exact mul_self_nonneg _
    · rw [orient_right, zero_mul]
  have k0 := hm (τ 0) (by rw [← hi]; exact τ.injective.ne (by decide))
  have k1 := hm (τ 1) (by rw [← hi]; exact τ.injective.ne (by decide))
  have k2 := hm (τ 2) (by rw [← hi]; exact τ.injective.ne (by decide))
  rw [hi] at h'
  rw [← h', five_orient_mix _ _ _ _ hst', five_orient_mix _ _ _ _ hst] at hf
  generalize orient (z (i + 1)) (z (i + 3)) (z (i + 2)) = F at *
  nlinarith [mul_nonneg hs' k0, mul_nonneg (mul_nonneg ht' hs) k1,
    mul_nonneg (mul_nonneg ht' ht) k2]

/-! ## Thin hexagons of the sign pattern -/

private theorem thin_tan {p p' q q' r r' : ℝ} (h : FiveThin p p' q q' r r') :
    ∃ s w t : ℝ, s = (q - p) * (r - p) + (q' - p') * (r' - p') ∧
      w = (q - p) * (q - p) + (q' - p') * (q' - p') ∧
      t = |(q - p) * (r' - p') - (q' - p') * (r - p)| ∧ 0 ≤ s ∧ s ≤ w ∧ 45 * t ≤ 22 * s ∧
      45 * t ≤ 22 * (w - s) ∧ 100 * t ≤ 11 * w := by
  obtain ⟨b1, b2, b3, b4⟩ := cs_bounds
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨_, _, _, rfl, rfl, rfl, h1, h2, ?_, ?_, ?_⟩
  all_goals
    have ht := abs_nonneg ((q - p) * (r' - p') - (q' - p') * (r - p))
    generalize (q - p) * (r - p) + (q' - p') * (r' - p') = s at *
    generalize (q - p) * (q - p) + (q' - p') * (q' - p') = w at *
    generalize |(q - p) * (r' - p') - (q' - p') * (r - p)| = t at *
    norm_num at b1 b4
    nlinarith

/-- The conditions on the offsets that hold up to the first collinearity. -/
def FiveWeak (a b c e : ℝ) : Prop :=
  0 ≤ 2 + e - b - a * (e + b) ∧ 0 ≤ 2 - a + c - b * (a + c) ∧
    0 ≤ 2 + b - e - c * (b + e) ∧ 0 ≤ 2 - c + a - e * (a + c) ∧
    ¬ (1 ≤ a ∧ 1 ≤ b) ∧ ¬ (1 ≤ c ∧ 1 ≤ e)

section Thin

variable {z : Config 4} {o u v : P} {a b c e : ℝ}

theorem good_ext (hg : FiveGood a b c e) (hn : FiveNn a b c e) :
    ¬ (1 ≤ a ∧ 1 ≤ b) ∧ ¬ (1 ≤ c ∧ 1 ≤ e) := by
  obtain ⟨g0, g1, g2, g3⟩ := hg
  obtain ⟨ha, hb, hc, he⟩ := hn
  constructor
  · rintro ⟨h1, h2⟩; nlinarith [mul_nonneg (sub_nonneg.2 h1) he, mul_nonneg (sub_nonneg.2 h1) hb]
  · rintro ⟨h1, h2⟩; nlinarith [mul_nonneg (sub_nonneg.2 h1) hb, mul_nonneg (sub_nonneg.2 h1) he]

private theorem good_weak (hg : FiveGood a b c e) (hn : FiveNn a b c e) : FiveWeak a b c e :=
  ⟨hg.1.le, hg.2.1.le, hg.2.2.1.le, hg.2.2.2.le, good_ext hg hn⟩

private theorem weak_s (h : FiveWeak a b c e) : FiveWeak b a e c := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith, fun h => h4 h.symm,
    fun h => h5 h.symm⟩

private theorem weak_r (h : FiveWeak a b c e) : FiveWeak c e a b := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith, h5, h4⟩

/-- Robot `3` in the hexagon of `1`, `2`: robot `2` is external. -/
private theorem thin_side (h : FiveSc z o u v a b c e) (hw : FiveWeak a b c e)
    (hn : FiveNn a b c e) (ht : InThin (z 1) (z 2) (z 3)) : 1 ≤ c := by
  obtain ⟨g0, g1, g2, g3, x1, x2⟩ := hw
  obtain ⟨ha, hb, hc, he⟩ := hn
  rw [h.h1, h.h2, h.h3, thin_pt h.ax] at ht
  obtain ⟨s, w, t, hs, hw, ht, h1, h2, h3, h4, h5⟩ := thin_tan ht
  by_contra hc1
  push Not at hc1
  have ht' : 2 + b - e - c * (b + e) ≤ t := by
    rw [ht]; refine le_trans (le_of_eq ?_) (le_abs_self _); ring
  have hd : w - s = -(1 - c * c) + (1 + b) * (1 - e) := by rw [hs, hw]; ring
  rcases le_or_gt 1 e with he1 | he1
  · nlinarith [mul_nonneg (add_nonneg zero_le_one hb) (sub_nonneg.2 he1)]
  · have hb3 : b ≤ 3 := by
      rcases le_or_gt 1 a with ha1 | ha1
      · have : b < 1 := by by_contra hh; exact x1 ⟨ha1, not_lt.1 hh⟩
        linarith
      · nlinarith [mul_nonneg ha hb, mul_nonneg ha he]
    have f1 : 0 < 2 * (1 - c) * (1 + b) + 2 * (1 + c) * (1 - e) + (1 - c * c) -
        (1 - e) * (1 + b) := by
      have k1 : 0 < 1 - c := by linarith
      have k2 : 0 < 1 - e := by linarith
      have k3 : 0 ≤ 3 - b := by linarith
      nlinarith [mul_nonneg k2.le k3, mul_pos k1 k2, mul_nonneg k1.le hb, mul_nonneg k1.le he,
        mul_nonneg k1.le hc, mul_nonneg (mul_nonneg k1.le hb) he, mul_nonneg k2.le hc]
    nlinarith

/-- Robot `2` in the hexagon of `1`, `3`: robot `3` is external. -/
private theorem thin_diag (h : FiveSc z o u v a b c e) (hw : FiveWeak a b c e)
    (hn : FiveNn a b c e) (hp : 0 < b + e ∨ c ≠ 1) (ht : InThin (z 1) (z 3) (z 2)) : 1 ≤ e := by
  obtain ⟨g0, g1, g2, g3, x1, x2⟩ := hw
  obtain ⟨ha, hb, hc, he⟩ := hn
  rw [h.h1, h.h2, h.h3, thin_pt h.ax] at ht
  obtain ⟨s, w, t, hs, hw, ht, h1, h2, h3, h4, h5⟩ := thin_tan ht
  by_contra he1
  push Not at he1
  have ht' : 2 + b - e - c * (b + e) ≤ t := by
    rw [ht, ← abs_neg]; refine le_trans (le_of_eq ?_) (le_abs_self _); ring
  have hd : w - s = 2 * (1 - c) - (1 - e) * (b + e) := by rw [hs, hw]; ring
  have k2 : 0 < 1 - e := by linarith
  rcases le_or_gt 1 c with hc1 | hc1
  · have h6 : w - s ≤ 0 := by nlinarith [mul_nonneg k2.le (add_nonneg hb he)]
    have h7 : (1 - e) * (b + e) = 0 := by nlinarith [mul_nonneg k2.le (add_nonneg hb he)]
    have h8 : b + e = 0 := (mul_eq_zero.1 h7).resolve_left k2.ne'
    rcases hp with hp | hp
    · linarith
    · apply hp; rw [h8] at hd; linarith
  · have k1 : 0 < 1 - c := by linarith
    nlinarith [mul_pos k1 k2, mul_nonneg k1.le hb, mul_nonneg k1.le he, mul_nonneg k2.le hb,
      mul_nonneg k2.le he, mul_nonneg k2.le hc]

/-- A divergent pair is not the main diagonal of a hexagon that contains the other two robots. -/
private theorem thin_none (h : FiveSc z o u v a b c e) (hw : FiveWeak a b c e)
    (hn : FiveNn a b c e) (h2 : InThin (z 0) (z 1) (z 2)) (h3 : InThin (z 0) (z 1) (z 3)) :
    False := by
  have x1 := hw.2.2.2.2.1
  obtain ⟨ha, hb, hc, he⟩ := hn
  rw [h.h0, h.h1, h.h2, thin_pt h.ax] at h2
  rw [h.h0, h.h1, h.h3, thin_pt h.ax] at h3
  obtain ⟨s, w, t, hs, hw, ht, a1, a2, a3, a4, a5⟩ := thin_tan h2
  obtain ⟨s', w', t', hs', hw', ht', b1, b2, b3, b4, b5⟩ := thin_tan h3
  rcases le_or_gt 1 a with ha1 | ha1
  · have hb1 : b < 1 := by by_contra hh; exact x1 ⟨ha1, not_lt.1 hh⟩
    nlinarith [mul_nonneg (sub_nonneg.2 ha1) hc, mul_nonneg (sub_nonneg.2 ha1) ha]
  · rcases le_or_gt 1 b with hb1 | hb1
    · nlinarith [mul_nonneg (sub_nonneg.2 hb1) he, mul_nonneg (sub_nonneg.2 hb1) hb]
    · have hL : s * s + t * t = w * (4 + (a + c) * (a + c)) := by
        rw [hs, hw, ht, abs_mul_abs_self]; ring
      have hw2 : w ≤ 2 := by rw [hw]; nlinarith
      have hw0 : 0 < w := by
        rw [hw]
        nlinarith [mul_pos (sub_pos.2 ha1) (sub_pos.2 ha1),
          mul_self_nonneg (-b - -1)]
      have ht0 : 0 ≤ t := by rw [ht]; exact abs_nonneg _
      have e1 : s * s ≤ w * w := mul_self_le_mul_self a1 a2
      have e2 : t * t ≤ w * w := mul_self_le_mul_self ht0 (by linarith)
      have e3 : w * w ≤ w * 2 := by nlinarith
      nlinarith [mul_nonneg hw0.le (mul_self_nonneg (a + c)),
          mul_self_le_mul_self ht0 (show t ≤ 11/100 * w by linarith)]

/-- Which hexagons can occur. -/
private theorem thin_cases (h : FiveSc z o u v a b c e) (hw : FiveWeak a b c e)
    (hn : FiveNn a b c e) (hs : a + b + c + e ≠ 0) (hf : FitsClass 2 z) :
    (1 ≤ b ∧ 1 ≤ e ∧ InThin (z 1) (z 3) (z 0) ∧ InThin (z 1) (z 3) (z 2)) ∨
    (1 ≤ a ∧ 1 ≤ c ∧ InThin (z 0) (z 2) (z 1) ∧ InThin (z 0) (z 2) (z 3)) ∨
    (1 ≤ b ∧ 1 ≤ c ∧ InThin (z 1) (z 2) (z 0) ∧ InThin (z 1) (z 2) (z 3)) ∨
    (1 ≤ a ∧ 1 ≤ e ∧ InThin (z 0) (z 3) (z 1) ∧ InThin (z 0) (z 3) (z 2)) := by
  obtain ⟨s0, s1, s2, s3⟩ := s_vals
  obtain ⟨r0, r1, r2, r3⟩ := r_vals
  have hS := sc_s h
  have hR := sc_r h
  have hSR := sc_r hS
  have p01 : ¬ (InThin (z 0) (z 1) (z 2) ∧ InThin (z 0) (z 1) (z 3)) :=
    fun ⟨h1, h2⟩ => thin_none h hw hn h1 h2
  have p23 : ¬ (InThin (z 2) (z 3) (z 0) ∧ InThin (z 2) (z 3) (z 1)) := fun ⟨h1, h2⟩ =>
    thin_none hR (weak_r hw) (nn_r hn) (by simpa [r0, r1, r2] using h1)
      (by simpa [r0, r1, r3] using h2)
  have p12 : InThin (z 1) (z 2) (z 0) ∧ InThin (z 1) (z 2) (z 3) → 1 ≤ b ∧ 1 ≤ c :=
    fun ⟨h1, h2⟩ => ⟨thin_side hSR (weak_r (weak_s hw)) (nn_r (nn_s hn)) (by
      simpa [r1, r2, r3, s0, s1, s3] using (thin_swap _ _ _).1 h1), thin_side h hw hn h2⟩
  have p03 : InThin (z 0) (z 3) (z 1) ∧ InThin (z 0) (z 3) (z 2) → 1 ≤ a ∧ 1 ≤ e :=
    fun ⟨h1, h2⟩ => ⟨thin_side hR (weak_r hw) (nn_r hn) (by
      simpa [r1, r2, r3] using (thin_swap _ _ _).1 h1),
      thin_side hS (weak_s hw) (nn_s hn) (by simpa [s1, s2, s3] using h2)⟩
  obtain ⟨n0, n1, n2, n3⟩ := hn
  have hn : FiveNn a b c e := ⟨n0, n1, n2, n3⟩
  have p13 : InThin (z 1) (z 3) (z 0) ∧ InThin (z 1) (z 3) (z 2) → 1 ≤ b ∧ 1 ≤ e := by
    rintro ⟨h1, h2⟩
    have h1' : InThin ((z ∘ fiveR) 1) ((z ∘ fiveR) 3) ((z ∘ fiveR) 2) := by
      simpa [r1, r2, r3] using (thin_swap _ _ _).1 h1
    by_cases q : 0 < b + e
    · exact ⟨thin_diag hR (weak_r hw) (nn_r hn) (Or.inl (by linarith)) h1',
        thin_diag h hw hn (Or.inl q) h2⟩
    · have b0 : b = 0 := by linarith
      have e0 : e = 0 := by linarith
      by_cases qc : c = 1
      · by_cases qa : a = 1
        · exfalso
          rw [h.h1, h.h2, h.h3, thin_pt h.ax] at h2
          obtain ⟨s, w, t, es, ew, et, a1, a2, a3, a4, a5⟩ := thin_tan h2
          subst b0 e0 qc
          norm_num at es ew et
          rw [es, ew, et] at a4
          norm_num at a4
        · have := thin_diag hR (weak_r hw) (nn_r hn) (Or.inr qa) h1'
          linarith
      · have := thin_diag h hw hn (Or.inr qc) h2
        linarith
  have p02 : InThin (z 0) (z 2) (z 1) ∧ InThin (z 0) (z 2) (z 3) → 1 ≤ a ∧ 1 ≤ c := by
    rintro ⟨h1, h2⟩
    have h1' : InThin ((z ∘ fiveS ∘ fiveR) 1) ((z ∘ fiveS ∘ fiveR) 3) ((z ∘ fiveS ∘ fiveR) 2) := by
      simpa [r1, r2, r3, s0, s1, s2, s3] using (thin_swap _ _ _).1 h1
    have h2' : InThin ((z ∘ fiveS) 1) ((z ∘ fiveS) 3) ((z ∘ fiveS) 2) := by
      simpa [s1, s2, s3] using h2
    by_cases q : 0 < a + c
    · exact ⟨thin_diag hSR (weak_r (weak_s hw)) (nn_r (nn_s hn)) (Or.inl (by linarith)) h1',
        thin_diag hS (weak_s hw) (nn_s hn) (Or.inl q) h2'⟩
    · have a0 : a = 0 := by linarith
      have c0 : c = 0 := by linarith
      by_cases qe : e = 1
      · by_cases qb : b = 1
        · exfalso
          rw [h.h0, h.h2, h.h3, thin_pt h.ax] at h2
          obtain ⟨s, w, t, es, ew, et, a1, a2, a3, a4, a5⟩ := thin_tan h2
          subst a0 c0 qe
          norm_num at es ew et
          rw [es, ew, et] at a4
          norm_num at a4
        · have := thin_diag hSR (weak_r (weak_s hw)) (nn_r (nn_s hn)) (Or.inr qb) h1'
          linarith
      · have := thin_diag hS (weak_s hw) (nn_s hn) (Or.inr qe) h2'
        linarith
  suffices key : (InThin (z 1) (z 3) (z 0) ∧ InThin (z 1) (z 3) (z 2)) ∨
      (InThin (z 0) (z 2) (z 1) ∧ InThin (z 0) (z 2) (z 3)) ∨
      (InThin (z 1) (z 2) (z 0) ∧ InThin (z 1) (z 2) (z 3)) ∨
      (InThin (z 0) (z 3) (z 1) ∧ InThin (z 0) (z 3) (z 2)) by
    rcases key with k | k | k | k
    · exact Or.inl ⟨(p13 k).1, (p13 k).2, k⟩
    · exact Or.inr (Or.inl ⟨(p02 k).1, (p02 k).2, k⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨(p12 k).1, (p12 k).2, k⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨(p03 k).1, (p03 k).2, k⟩))
  obtain ⟨τ, h1, h2, -⟩ := hf
  simp only [Function.comp] at h1 h2
  have sw := fun i j k => thin_swap (z i) (z j) (z k)
  rcases perm24 τ with ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ |
    ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ |
    ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ |
    ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ |
    ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ <;>
    rw [e0, e1, e2] at h1 <;> rw [e0, e1, e3] at h2 <;>
    first
    | exact (p01 (And.intro h1 h2)).elim
    | exact (p23 (And.intro h1 h2)).elim
    | exact Or.inl (And.intro h1 h2)
    | exact Or.inr <| Or.inl <| (And.intro h1 h2)
    | exact Or.inr <| Or.inr <| Or.inl <| (And.intro h1 h2)
    | exact Or.inr <| Or.inr <| Or.inr <| (And.intro h1 h2)
    | exact (p01 (And.intro h2 h1)).elim
    | exact (p23 (And.intro h2 h1)).elim
    | exact Or.inl (And.intro h2 h1)
    | exact Or.inr <| Or.inl <| (And.intro h2 h1)
    | exact Or.inr <| Or.inr <| Or.inl <| (And.intro h2 h1)
    | exact Or.inr <| Or.inr <| Or.inr <| (And.intro h2 h1)
    | exact (p01 (And.intro ((sw _ _ _).1 h1) ((sw _ _ _).1 h2))).elim
    | exact (p23 (And.intro ((sw _ _ _).1 h1) ((sw _ _ _).1 h2))).elim
    | exact Or.inl (And.intro ((sw _ _ _).1 h1) ((sw _ _ _).1 h2))
    | exact Or.inr <| Or.inl <| (And.intro ((sw _ _ _).1 h1) ((sw _ _ _).1 h2))
    | exact Or.inr <| Or.inr <| Or.inl <| (And.intro ((sw _ _ _).1 h1) ((sw _ _ _).1 h2))
    | exact Or.inr <| Or.inr <| Or.inr <| (And.intro ((sw _ _ _).1 h1) ((sw _ _ _).1 h2))
    | exact (p01 (And.intro ((sw _ _ _).1 h2) ((sw _ _ _).1 h1))).elim
    | exact (p23 (And.intro ((sw _ _ _).1 h2) ((sw _ _ _).1 h1))).elim
    | exact Or.inl (And.intro ((sw _ _ _).1 h2) ((sw _ _ _).1 h1))
    | exact Or.inr <| Or.inl <| (And.intro ((sw _ _ _).1 h2) ((sw _ _ _).1 h1))
    | exact Or.inr <| Or.inr <| Or.inl <| (And.intro ((sw _ _ _).1 h2) ((sw _ _ _).1 h1))
    | exact Or.inr <| Or.inr <| Or.inr <| (And.intro ((sw _ _ _).1 h2) ((sw _ _ _).1 h1))

end Thin

/-! ## A hexagon that appears was there before -/

private theorem up_k1 {a b c a' b' c' : ℝ} (ha : 0 ≤ a') (hb : 1 ≤ b') (hbb : b' ≤ b)
    (hc : 1 ≤ c') (hcc : c' ≤ c) :
    2 - a + c - b * (a + c) + (a - a') * (1 + b) ≤ 2 - a' + c' - b' * (a' + c') := by
  have h1 := mul_nonneg (sub_nonneg.2 hbb) (add_nonneg ha (zero_le_one.trans hc))
  have h2 := mul_nonneg (sub_nonneg.2 hcc) (sub_nonneg.2 (hb.trans hbb))
  linarith

private theorem up_sq {b b' : ℝ} (hb : 1 ≤ b') (hbb : b' ≤ b) :
    (1 + b') * (1 + b') ≤ (1 + b) * (1 + b) :=
  mul_self_le_mul_self (by linarith) (by linarith)

private theorem up_k4 {a b c a' b' c' : ℝ} (haa : a' ≤ a) (ha1 : a ≤ 1)
    (hb : 1 ≤ b') (hbb : b' ≤ b) (hcc : c' ≤ c) :
    (1 + c') * (1 - a') + (1 + b') * (b' - 1) ≤
      (1 + c) * (1 - a) + (1 + b) * (b - 1) + (a - a') * (1 + c) := by
  have h1 := mul_nonneg (sub_nonneg.2 hcc) (sub_nonneg.2 (haa.trans ha1))
  have h2 := mul_self_le_mul_self (zero_le_one.trans hb) hbb
  linarith

private theorem up_k5 {a b c a' b' c' : ℝ} (ha : 0 ≤ a') (haa : a' ≤ a) (hbb : b' ≤ b)
    (hc : 1 ≤ c') (hcc : c' ≤ c) :
    (1 + c') * (1 + c') + (1 + b') * (1 + b') - ((1 + c') * (1 - a') + (1 + b') * (b' - 1)) ≤
      (1 + c) * (1 + c) + (1 + b) * (1 + b) - ((1 + c) * (1 - a) + (1 + b) * (b - 1)) := by
  have h1 : (1 + c') * (c' + a') ≤ (1 + c) * (c + a) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

private theorem up_real {a b c a' b' c' : ℝ} (ha : 0 ≤ a') (haa : a' ≤ a) (ha1 : a ≤ 1)
    (hb : 1 ≤ b') (hbb : b' ≤ b) (hc : 1 ≤ c') (hcc : c' ≤ c) (hc3 : c ≤ 3)
    (hK : 0 ≤ 2 - a + c - b * (a + c)) (h : FiveThin 1 (-b') (-c') 1 a' (-1)) :
    FiveThin 1 (-b) (-c) 1 a (-1) ∧
      (2 - a + c - b * (a + c) = thinSin * ((1 + c) * (1 + c) + (1 + b) * (1 + b)) →
        a = a' ∧ b = b' ∧ c = c') := by
  obtain ⟨b1, b2, b3, b4⟩ := cs_bounds
  have e1 : ∀ a b c : ℝ, ((-c) - 1) * (-1 - -b) - (1 - -b) * (a - 1) =
      2 - a + c - b * (a + c) := fun a b c => by ring
  have e2 : ∀ a b c : ℝ, (-c - 1) * (a - 1) + (1 - -b) * (-1 - -b) =
      (1 + c) * (1 - a) + (1 + b) * (b - 1) := fun a b c => by ring
  have e3 : ∀ b c : ℝ, (-c - 1) * (-c - 1) + (1 - -b) * (1 - -b) =
      (1 + c) * (1 + c) + (1 + b) * (1 + b) := fun b c => by ring
  have c0 : 0 < thinCos := by linarith
  have s0 : 0 < thinSin := by linarith
  have k1 := up_k1 (a := a) ha hb hbb hc hcc
  have k2 := add_le_add (up_sq hc hcc) (up_sq hb hbb)
  have k4 := up_k4 haa ha1 hb hbb hcc
  have k5 := up_k5 ha haa hbb hc hcc
  have hd : 0 ≤ a - a' := sub_nonneg.2 haa
  have k6 : (a - a') * (thinSin * (1 + c)) ≤ (a - a') * (thinCos * (1 + b)) := by
    apply mul_le_mul_of_nonneg_left _ hd
    have h1 : thinSin * (1 + c) ≤ 0.11 * 4 :=
      mul_le_mul b4.le (by linarith) (by linarith) (by norm_num)
    have h2 : 0.225 * 2 ≤ thinCos * (1 + b) :=
      mul_le_mul b1.le (by linarith) (by norm_num) c0.le
    linarith
  have k7 : 0 ≤ (a - a') * (1 + b) := mul_nonneg hd (by linarith)
  unfold FiveThin at h ⊢
  rw [e1, e2, e3] at h ⊢
  rw [abs_of_nonneg hK]
  obtain ⟨-, -, h3, h4, h5⟩ := h
  have hle := le_abs_self (2 - a' + c' - b' * (a' + c'))
  have hT := hle.trans h3
  have h4' := (mul_le_mul_of_nonneg_left hle c0.le).trans h4
  have h5' := (mul_le_mul_of_nonneg_left hle c0.le).trans h5
  clear h3 h4 h5 hle e1 e2 e3
  generalize 2 - a + c - b * (a + c) = K at *
  generalize 2 - a' + c' - b' * (a' + c') = K' at *
  generalize hw : (1 + c) * (1 + c) + (1 + b) * (1 + b) = w at *
  generalize hw' : (1 + c') * (1 + c') + (1 + b') * (1 + b') = w' at *
  generalize (1 + c) * (1 - a) + (1 + b) * (b - 1) = S at *
  generalize (1 + c') * (1 - a') + (1 + b') * (b' - 1) = S' at *
  have m1 := mul_le_mul_of_nonneg_left k1 c0.le
  have m2 := mul_le_mul_of_nonneg_left k4 s0.le
  have m3 := mul_le_mul_of_nonneg_left k5 s0.le
  have m4 := mul_nonneg c0.le k7
  have m5 := mul_le_mul_of_nonneg_left k2 s0.le
  constructor
  · have hS : thinCos * K ≤ thinSin * S := by linarith
    have hS' : thinCos * K ≤ thinSin * (w - S) := by linarith
    refine ⟨?_, ?_, by linarith, hS, hS'⟩
    · exact (mul_nonneg_iff_of_pos_left s0).1 ((mul_nonneg c0.le hK).trans hS)
    · exact sub_nonneg.1 ((mul_nonneg_iff_of_pos_left s0).1 ((mul_nonneg c0.le hK).trans hS'))
  · intro heq
    have m6 : w ≤ w' := by
      by_contra hh
      have := mul_lt_mul_of_pos_left (not_le.1 hh) s0
      linarith
    have q1 : c = c' := by
      have := up_sq hb hbb
      by_contra hh
      have h1 : 0 < c - c' := sub_pos.2 (lt_of_le_of_ne hcc (Ne.symm hh))
      have := mul_pos h1 (show 0 < 2 + c + c' by linarith)
      linarith
    have q2 : b = b' := by
      have := up_sq hc hcc
      by_contra hh
      have h1 : 0 < b - b' := sub_pos.2 (lt_of_le_of_ne hbb (Ne.symm hh))
      have := mul_pos h1 (show 0 < 2 + b + b' by linarith)
      linarith
    have m7 : w' = w := le_antisymm k2 m6
    rw [m7] at hT
    have : (a - a') * (1 + b) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact ⟨by linarith, q2, q1⟩
    · linarith

/-- The labelling with main diagonal `1 2`. -/
def fiveT : Fin 4 ≃ Fin 4 := ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩

private theorem beacon_cross (p q : P) (n s : Bool) :
    |sqCross (q - p) (SquareClasses.beacon p q n s - p)| = thinSin * sqDot (q - p) (q - p) := by
  have hs : 0 < thinSin := by linarith [cs_bounds.2.2.1]
  have hq : 0 ≤ sqDot (q - p) (q - p) := by
    rw [dot_eq]; nlinarith [mul_self_nonneg ((q - p) 0), mul_self_nonneg ((q - p) 1)]
  have : sqCross (q - p) (SquareClasses.beacon p q n s - p) =
      (if s then thinSin else -thinSin) * sqDot (q - p) (q - p) := by
    cases n <;> simp only [SquareClasses.beacon, cv_cross_eq, dot_eq, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, qt0, qt1, Bool.false_eq_true, ↓reduceIte] <;>
      ring
  rw [this, abs_mul, abs_of_nonneg hq]
  cases s <;> simp [abs_of_pos hs]

section Up

variable {z z' : Config 4} {o u v : P} {a b c e a' b' c' e' : ℝ}

private theorem up_zero (h : FiveSc z o u v a b c e) (h' : FiveSc z' o u v a' b' c' e')
    (hg : FiveGood a b c e) (hn : FiveNn a b c e) (hn' : FiveNn a' b' c' e') (ha : a' ≤ a)
    (hb : b' ≤ b) (hc : c' ≤ c) (hb1 : 1 ≤ b') (hc1 : 1 ≤ c')
    (ht : InThin (z' 1) (z' 2) (z' 0)) : InThin (z 1) (z 2) (z 0) ∧
      ((∃ n s, z 0 = SquareClasses.beacon (z 1) (z 2) n s) → a = a' ∧ b = b' ∧ c = c') := by
  have hx := good_ext hg hn
  obtain ⟨g0, g1, g2, g3⟩ := hg
  have a1 : a ≤ 1 := by
    by_contra hh; exact hx.1 ⟨(not_le.1 hh).le, hb1.trans hb⟩
  have c3 : c ≤ 3 := by nlinarith [mul_nonneg hn.2.2.2 hn.1, mul_nonneg hn.2.2.2 hn.2.2.1]
  rw [h'.h0, h'.h1, h'.h2, thin_pt h'.ax] at ht
  obtain ⟨r1, r2⟩ := up_real hn'.1 ha a1 hb1 hb hc1 hc c3 g1.le ht
  refine ⟨by rw [h.h0, h.h1, h.h2, thin_pt h.ax]; exact r1, ?_⟩
  rintro ⟨n, s, hbe⟩
  apply r2
  have := beacon_cross (z 1) (z 2) n s
  rw [← hbe] at this
  obtain ⟨κ, N, hN, hκ, -, ho, hd⟩ := ax_form h.ax
  have hc' := ho o 1 (-b) (-c) 1 a (-1)
  unfold orient at hc'
  rw [h.h0, h.h1, h.h2, hc', hd, abs_mul, hκ, show (-c - 1) * (-1 - -b) - (1 - -b) * (a - 1) =
    2 - a + c - b * (a + c) by ring, abs_of_pos g1] at this
  apply mul_left_cancel₀ hN.ne'
  linear_combination this

/-- If the offsets decrease and a hexagon with main diagonal `1 2` appears, it was there before. -/
private theorem up_side (h : FiveSc z o u v a b c e) (h' : FiveSc z' o u v a' b' c' e')
    (hg : FiveGood a b c e) (hn : FiveNn a b c e) (hn' : FiveNn a' b' c' e') (ha : a' ≤ a)
    (hb : b' ≤ b) (hc : c' ≤ c) (he : e' ≤ e) (hb1 : 1 ≤ b') (hc1 : 1 ≤ c')
    (h0 : InThin (z' 1) (z' 2) (z' 0)) (h3 : InThin (z' 1) (z' 2) (z' 3)) :
    FitsClass 2 z ∨ a = a' ∧ b = b' ∧ c = c' ∧ e = e' := by
  obtain ⟨s0, s1, s2, s3⟩ := s_vals
  obtain ⟨r0, r1, r2, r3⟩ := r_vals
  obtain ⟨p1, p2⟩ := up_zero h h' hg hn hn' ha hb hc hb1 hc1 h0
  obtain ⟨q1, q2⟩ := up_zero (sc_r (sc_s h)) (sc_r (sc_s h')) (good_r (good_s hg)) (nn_r (nn_s hn))
    (nn_r (nn_s hn')) he hc hb hc1 hb1 (by
      simpa [r0, r1, r2, s1, s2, s3, s0] using (thin_swap _ _ _).1 h3)
  simp only [Function.comp, r0, r1, r2, s2, s3, s0] at q1 q2
  by_cases hex : ∃ n s : Bool, z 0 = SquareClasses.beacon (z 1) (z 2) n s ∧
      z 3 = SquareClasses.beacon (z 1) (z 2) (!n) s
  · right
    obtain ⟨n, s, e0, e3⟩ := hex
    obtain ⟨x1, x2, x3⟩ := p2 ⟨n, s, e0⟩
    have e3' : z 3 = SquareClasses.beacon (z 2) (z 1) n (!s) := by
      rw [e3]
      cases n <;> cases s <;> apply P_ext <;>
        simp only [SquareClasses.beacon, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, qt0, qt1, Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte] <;>
        ring
    exact ⟨x1, x2, x3, (q2 ⟨n, !s, e3'⟩).1⟩
  · left
    exact ⟨fiveT, p1, (thin_swap _ _ _).1 q1, hex⟩

end Up

/-! ## The class numbers of the sign pattern -/

private theorem class_eq {x : Config 4} {k : ℕ} (h1 : 1 ≤ k) (h7 : k ≤ 7) (h : FitsClass k x)
    (hn : ∀ j, 1 ≤ j → j < k → ¬ FitsClass j x) : classOf x = k := by
  have hs : 1 ≤ classOf x ∧ classOf x ≤ 7 ∧ FitsClass (classOf x) x := by
    apply classOf_spec
    interval_cases k <;> tauto
  rcases lt_trichotomy (classOf x) k with hlt | heq | hgt
  · exact absurd hs.2.2 (hn _ hs.1 hlt)
  · exact heq
  · exact absurd h (not_fits_below x hgt)

theorem class_le {x : Config 4} {k : ℕ} (h : FitsClass k x) : classOf x ≤ k := by
  by_contra hh
  exact not_fits_below x (not_le.1 hh) h

section Class

variable {z : Config 4} {o u v : P} {a b c e : ℝ}

theorem sc_sd (h : FiveSc z o u v a b c e) (hg : FiveGood a b c e)
    (hs : a + b + c + e ≠ 0) : ∃ κ : ℝ, κ ≠ 0 ∧ signedDistance z 0 = -(κ * a) ∧
      signedDistance z 1 = κ * b ∧ signedDistance z 2 = -(κ * c) ∧ signedDistance z 3 = κ * e ∧
      ∀ i, 0 < κ * orient (z i) (z (i + 1)) (z (i + 2)) := by
  obtain ⟨κ, N, hN, hκ, hv, ho, -⟩ := ax_form h.ax
  obtain ⟨tc, t0, t1, t2, t3⟩ := sc_targets h hg hs
  have ho0 : o = fivePt o u v 0 0 := by unfold fivePt; module
  have key : ∀ p p' q q' : ℝ, sqCross (fivePt o u v p p' - o) (fivePt o u v q q' - o) =
      κ * (p * q' - p' * q) := by
    intro p p' q q'
    have := ho o 0 0 p p' q q'
    rw [← ho0] at this
    unfold orient at this
    rw [this]; ring
  have h0 : κ ≠ 0 := by rintro rfl; rw [abs_zero] at hκ; exact hN.ne hκ
  obtain ⟨k1, k2⟩ := sc_turns h hg
  unfold signedDistance
  rw [tc, t0, t1, t2, t3, h.h0, h.h1, h.h2, h.h3]
  simp only [key]
  refine ⟨κ, h0, by ring, by ring, by ring, by ring, fun i => ?_⟩
  rcases hv with ⟨hv, rfl⟩ | ⟨hv, rfl⟩
  · exact mul_pos hN (k1 hv i)
  · nlinarith [mul_pos_of_neg_of_neg (neg_lt_zero.2 hN) (k2 hv i)]

theorem sc_div (h : FiveSc z o u v a b c e) (hg : FiveGood a b c e)
    (hn : FiveNn a b c e) (hs : a + b + c + e ≠ 0) : Divergent z 0 1 ∧ Divergent z 2 3 := by
  obtain ⟨κ, h0, d0, d1, d2, d3, ht⟩ := sc_sd h hg hs
  have hl := sc_label h hg hs
  obtain ⟨ha, hb, hc, he⟩ := hn
  have hk : 0 < κ * κ := mul_self_pos.2 h0
  have aux : ∀ p q T : ℝ, 0 ≤ p → 0 ≤ q → 0 < κ * T → 0 ≤ T * -(κ * p) → T * (κ * q) ≤ 0 →
      p = 0 ∧ q = 0 := by
    intro p q T hp hq hT h1 h2
    constructor <;> nlinarith [mul_nonneg hp hT.le, mul_nonneg hq hT.le]
  constructor
  · refine ⟨by unfold Discordant; rw [d0, d1]; nlinarith [mul_nonneg ha hb], ?_⟩
    by_cases hC : Convergent z 0 1
    · right
      obtain ⟨x1, x2⟩ := cyc_conv_sign hl hC.2
      change 0 ≤ _ * signedDistance z 0 at x1
      change _ * signedDistance z 1 ≤ 0 at x2
      rw [d0] at x1; rw [d1] at x2
      obtain ⟨y1, y2⟩ := aux a b _ ha hb (ht 0) x1 x2
      unfold Finished
      rw [d0, d1, y1, y2]; simp
    · exact Or.inl hC
  · refine ⟨by unfold Discordant; rw [d2, d3]; nlinarith [mul_nonneg hc he], ?_⟩
    by_cases hC : Convergent z 2 3
    · right
      obtain ⟨x1, x2⟩ := cyc_conv_t hl 2 hC.2
      change 0 ≤ _ * signedDistance z 2 at x1
      change _ * signedDistance z 3 ≤ 0 at x2
      rw [d2] at x1; rw [d3] at x2
      obtain ⟨y1, y2⟩ := aux c e _ hc he (ht 2) x1 x2
      unfold Finished
      rw [d2, d3, y1, y2]; simp
    · exact Or.inl hC

private theorem sc_not_four (h : FiveSc z o u v a b c e) (hg : FiveGood a b c e)
    (hn : FiveNn a b c e) (h1 : 0 < a + c) (h2 : 0 < b + e) : ¬ FitsClass 4 z := by
  obtain ⟨ha, hb, hc, he⟩ := hn
  have hs : a + b + c + e ≠ 0 := by linarith
  obtain ⟨κ, h0, d0, d1, d2, d3, -⟩ := sc_sd h hg hs
  have hk : 0 < κ * κ := mul_self_pos.2 h0
  rintro ⟨τ, hl, hc4⟩
  have key : ∀ i j, 0 ≤ signedDistance z i * signedDistance z j := by
    intro i j
    have := hc4 (τ.symm i) (τ.symm j)
    unfold Concordant at this
    rw [sd_perm (sc_label h hg hs) hl, sd_perm (sc_label h hg hs) hl] at this
    simpa using this
  have k01 := key 0 1
  have k03 := key 0 3
  have k21 := key 2 1
  have k23 := key 2 3
  rw [d0, d1] at k01; rw [d0, d3] at k03; rw [d2, d1] at k21; rw [d2, d3] at k23
  have := mul_pos hk (mul_pos h1 h2)
  nlinarith

/-- Class 5 of the sign pattern. -/
private theorem sc_five (h : FiveSc z o u v a b c e) (hg : FiveGood a b c e)
    (hn : FiveNn a b c e) (h1 : 0 < a + c) (h2 : 0 < b + e) (h3 : ¬ FitsClass 2 z) :
    classOf z = 5 ∧ LabelledClass 5 z := by
  have hs : a + b + c + e ≠ 0 := by linarith
  have hl := sc_label h hg hs
  have h5 : LabelledClass 5 z := ⟨hl, sc_div h hg hn hs⟩
  refine ⟨class_eq (by norm_num) (by norm_num) ⟨Equiv.refl _, h5⟩ ?_, h5⟩
  intro j j1 j2
  interval_cases j
  · exact not_fits_one hl
  · exact h3
  · exact not_fits_three hl.1
  · exact sc_not_four h hg hn h1 h2

/-- Class 4 of the sign pattern: one diagonal is finished. -/
theorem sc_four (h : FiveSc z o u v a b c e) (hg : FiveGood a b c e)
    (hn : FiveNn a b c e) (hs : a + b + c + e ≠ 0) (h1 : a = 0 ∧ c = 0 ∨ b = 0 ∧ e = 0)
    (h3 : ¬ FitsClass 2 z) : classOf z = 4 ∧ LabelledClass 4 z := by
  have hl := sc_label h hg hs
  obtain ⟨ha, hb, hc, he⟩ := hn
  obtain ⟨κ, h0, d0, d1, d2, d3, -⟩ := sc_sd h hg hs
  have hk : 0 < κ * κ := mul_self_pos.2 h0
  have h4 : LabelledClass 4 z := by
    refine ⟨hl, fun i j => ?_⟩
    have key : ∃ l : ℝ, ∀ i, ∃ t, 0 ≤ t ∧ signedDistance z i = l * t := by
      rcases h1 with ⟨x, y⟩ | ⟨x, y⟩
      · refine ⟨κ, fun i => ?_⟩
        fin_cases i
        · exact ⟨0, le_rfl, by rw [x] at d0; exact d0.trans (by ring)⟩
        · exact ⟨b, hb, d1⟩
        · exact ⟨0, le_rfl, by rw [y] at d2; exact d2.trans (by ring)⟩
        · exact ⟨e, he, d3⟩
      · refine ⟨-κ, fun i => ?_⟩
        fin_cases i
        · exact ⟨a, ha, d0.trans (by ring)⟩
        · exact ⟨0, le_rfl, by rw [x] at d1; exact d1.trans (by ring)⟩
        · exact ⟨c, hc, d2.trans (by ring)⟩
        · exact ⟨0, le_rfl, by rw [y] at d3; exact d3.trans (by ring)⟩
    obtain ⟨l, hl'⟩ := key
    obtain ⟨t, ht, e1⟩ := hl' i
    obtain ⟨t', ht', e2⟩ := hl' j
    unfold Concordant
    rw [e1, e2, show l * t * (l * t') = l * l * (t * t') by ring]
    exact mul_nonneg (mul_self_nonneg l) (mul_nonneg ht ht')
  refine ⟨class_eq (by norm_num) (by norm_num) ⟨Equiv.refl _, h4⟩ ?_, h4⟩
  intro j j1 j2
  interval_cases j
  · exact not_fits_one hl
  · exact h3
  · exact not_fits_three hl.1

private theorem sc_two (h : FiveSc z o u v a b c e) (hg : FiveGood a b c e)
    (hs : a + b + c + e ≠ 0) (h3 : FitsClass 2 z) : classOf z = 2 := by
  refine class_eq (by norm_num) (by norm_num) h3 ?_
  intro j j1 j2
  interval_cases j
  exact not_fits_one (sc_label h hg hs)

private theorem sc_ge_four (h : FiveSc z o u v a b c e) (hg : FiveGood a b c e)
    (hn : FiveNn a b c e) (hs : a + b + c + e ≠ 0) (h3 : ¬ FitsClass 2 z) : 4 ≤ classOf z := by
  have hn' := hn
  obtain ⟨ha, hb, hc, he⟩ := hn'
  by_cases h1 : 0 < a + c
  · by_cases h2 : 0 < b + e
    · rw [(sc_five h hg hn h1 h2 h3).1]; norm_num
    · rw [(sc_four h hg hn hs (Or.inr ⟨by linarith, by linarith⟩) h3).1]
  · rw [(sc_four h hg hn hs (Or.inl ⟨by linarith, by linarith⟩) h3).1]

/-- Robot `3` on the segment from `2` to `0`: class at most 3. -/
theorem sc_line (h : FiveSc z o u v a b c e) (h1 : 2 - a + c - b * (a + c) ≠ 0)
    (h3 : 2 - c + a - e * (a + c) = 0) (he : 0 ≤ e) (he1 : e ≤ 1) : FitsClass 3 z := by
  obtain ⟨κ, N, hN, hκ, -, ho, -⟩ := ax_form h.ax
  have h0 : κ ≠ 0 := by rintro rfl; rw [abs_zero] at hκ; exact hN.ne hκ
  refine ⟨Equiv.refl _, ?_, z 2, right_mem_segment ℝ _ _, (1 - e) / 2, (1 + e) / 2, by linarith,
    by linarith, by ring, ?_⟩
  · change orient (z 0) (z 1) (z 2) ≠ 0
    rw [h.h0, h.h1, h.h2, ho]
    exact mul_ne_zero h0 (fun h' => h1 (by linarith))
  · change ((1 - e) / 2) • z 0 + ((1 + e) / 2) • z 2 = z 3
    rw [h.h0, h.h2, h.h3]
    have e1 : (1 - e) / 2 * a - (1 + e) / 2 * c = -1 := by linarith
    have : ((1 - e) / 2) • fivePt o u v a (-1) + ((1 + e) / 2) • fivePt o u v (-c) 1 =
        fivePt o u v ((1 - e) / 2 * a - (1 + e) / 2 * c) e := by unfold fivePt; module
    rw [this, e1]

private theorem line_not_one (h : FiveSc z o u v a b c e) (hs : a + b + c + e ≠ 0)
    (h1 : 2 - a + c - b * (a + c) ≠ 0) (h3 : 2 - c + a - e * (a + c) = 0) (he : 0 ≤ e)
    (he1 : e < 1) :
    ¬ FitsClass 1 z := by
  obtain ⟨κ, N, hN, hκ, -, ho, hd⟩ := ax_form h.ax
  have h0 : κ ≠ 0 := by rintro rfl; rw [abs_zero] at hκ; exact hN.ne hκ
  have o1 : orient (z 0) (z 2) (z 1) ≠ 0 := by
    rw [h.h0, h.h1, h.h2, ho]
    exact mul_ne_zero h0 (fun h' => h1 (by linarith))
  have o3 : orient (z 0) (z 2) (z 3) = 0 := by
    rw [h.h0, h.h3, h.h2, ho, mul_eq_zero]; right; linarith
  -- the coordinate across the diagonals
  have hy : ∀ m n p p' q q' : ℝ, m + n = 1 → m • fivePt o u v p p' + n • fivePt o u v q q' =
      fivePt o u v (m * p + n * q) (m * p' + n * q') := by
    intro m n p p' q q' hmn
    have : m = 1 - n := by linarith
    subst this
    unfold fivePt; module
  have inj : ∀ p p' q q' : ℝ, fivePt o u v p p' = fivePt o u v q q' → p' = q' := by
    intro p p' q q' heq
    have := hd o p p' q q' p p' q q'
    rw [heq, sub_self, dot_zero] at this
    have h0 := (mul_eq_zero.1 this.symm).resolve_left hN.ne'
    nlinarith [mul_self_nonneg (q - p), mul_self_nonneg (q' - p')]
  have a01 : ¬ ∃ w ∈ segment ℝ (z 0) (z 1), w ∈ segment ℝ (z 2) (z 3) := by
    rintro ⟨w, ⟨m, n, hm, hn, hmn, rfl⟩, ⟨m', n', hm', hn', hmn', h'⟩⟩
    have e1 := five_orient_mix (z 0) (z 2) (z 0) (z 1) hmn
    have e2 := five_orient_mix (z 0) (z 2) (z 2) (z 3) hmn'
    rw [h', e1, orient_left, orient_right, o3] at e2
    have hn0 : n = 0 := by
      rcases mul_eq_zero.1 (show n * orient (z 0) (z 2) (z 1) = 0 by linarith) with h | h
      · exact h
      · exact absurd h o1
    have hm1 : m = 1 := by linarith
    rw [hn0, hm1, one_smul, zero_smul, add_zero, h.h0, h.h2, h.h3, hy _ _ _ _ _ _ hmn'] at h'
    have := inj _ _ _ _ h'
    nlinarith [mul_nonneg hn' he]
  have a03 : ¬ ∃ w ∈ segment ℝ (z 0) (z 3), w ∈ segment ℝ (z 1) (z 2) := by
    rintro ⟨w, ⟨m, n, hm, hn, hmn, rfl⟩, ⟨m', n', hm', hn', hmn', h'⟩⟩
    have e1 := five_orient_mix (z 0) (z 2) (z 0) (z 3) hmn
    have e2 := five_orient_mix (z 0) (z 2) (z 1) (z 2) hmn'
    rw [h', e1, orient_left, orient_right, o3] at e2
    have hn0 : m' = 0 := by
      rcases mul_eq_zero.1 (show m' * orient (z 0) (z 2) (z 1) = 0 by linarith) with h | h
      · exact h
      · exact absurd h o1
    have hm1 : n' = 1 := by linarith
    rw [hn0, hm1, one_smul, zero_smul, zero_add, h.h0, h.h2, h.h3, hy _ _ _ _ _ _ hmn] at h'
    have := inj _ _ _ _ h'
    nlinarith [mul_nonneg hn (sub_nonneg.2 he1.le)]
  rintro ⟨τ, hp, w, h02, h13⟩
  simp only [Function.comp] at h02 h13
  have hdd : sqDot (z 2 - z 0) (z 3 - z 1) ≠ 0 := sc_perp h hs
  simp only [DiagPerp, Function.comp] at hp
  rcases perm24 τ with h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h <;>
    obtain ⟨t0, t1, t2, t3⟩ := h <;>
    rw [t0, t2] at h02 <;> rw [t1, t3] at h13 <;> rw [t0, t1, t2, t3] at hp <;>
    first
    | exact a01 ⟨w, by first | assumption | (rwa [segment_symm]),
        by first | assumption | (rwa [segment_symm])⟩
    | exact a03 ⟨w, by first | assumption | (rwa [segment_symm]),
        by first | assumption | (rwa [segment_symm])⟩
    | (apply hdd; rw [dot_eq] at hp ⊢; simp only [PiLp.sub_apply] at hp ⊢; linarith)

end Class

/-! ## Relabelling -/

private theorem tc_mid {z : Config 4} (hz : SquareLabelling z) (i : Fin 4) :
    targetCentre z = midpoint ℝ (vertexTarget z i) (vertexTarget z (i + 2)) := by
  have hv := W_ne hz
  obtain ⟨c0, c1, t0a, t0b, t1a, t1b, t2a, t2b, t3a, t3b⟩ := vt_dots hv
  have hm : ∀ p q w : P, sqDot (midpoint ℝ p q) w = (sqDot p w + sqDot q w) / 2 := by
    intro p q w; simp only [dot_eq, mid0, mid1]; ring
  have k02 : targetCentre z = midpoint ℝ (vertexTarget z 0) (vertexTarget z 2) := by
    apply eq_of_dots hv <;> rw [hm] <;> linarith
  have k13 : targetCentre z = midpoint ℝ (vertexTarget z 1) (vertexTarget z 3) := by
    apply eq_of_dots hv <;> rw [hm] <;> linarith
  fin_cases i
  · exact k02
  · exact k13
  · exact k02.trans (midpoint_comm _ _)
  · exact k13.trans (midpoint_comm _ _)

section Relabel

variable {z : Config 4} {τ : Fin 4 ≃ Fin 4}

theorem up_comp (z : Config 4) (τ : Fin 4 ≃ Fin 4) (i : Fin 4) (q : P) :
    Function.update (z ∘ τ) i q = Function.update z (τ i) q ∘ τ := by
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk]

variable (hz : SquareLabelling z) (hτ : SquareLabelling (z ∘ τ))
include hz hτ

theorem re_target (i : Fin 4) : vertexTarget (z ∘ τ) i = vertexTarget z (τ i) :=
  ((guideline_geometry hz).2 τ hτ).1 i

private theorem re_centre : targetCentre (z ∘ τ) = targetCentre z := by
  rw [tc_mid hτ 0, tc_mid hz (τ 0), re_target hz hτ, re_target hz hτ, perm_opp hz.1 hτ.1]

theorem re_excess (i : Fin 4) : excess (z ∘ τ) i = excess z (τ i) := by
  unfold excess
  rw [re_target hz hτ, re_centre hz hτ]; rfl

theorem re_at (i : Fin 4) : AtTarget (z ∘ τ) i ↔ AtTarget z (τ i) := by
  unfold AtTarget
  rw [re_target hz hτ]; rfl

private theorem re_path (i : Fin 4) : pathway (z ∘ τ) i = pathway z (τ i) := by
  unfold pathway
  rw [re_target hz hτ]; rfl

omit hz hτ in
theorem re_change (i : Fin 4) (d w : P) :
    FirstChange squareVocab (z ∘ τ) i d w ↔ FirstChange squareVocab z (τ i) d w := by
  unfold FirstChange
  simp only [up_comp, squareVocab_ok.cls_perm]
  rfl

theorem re_obst (i : Fin 4) (p : P) :
    Obstacle squareVocab (z ∘ τ) i p ↔ Obstacle squareVocab z (τ i) p := by
  change (BlockedAt _ _ _ ∨ HinderedAt _ _ _) ↔ (BlockedAt _ _ _ ∨ HinderedAt _ _ _)
  unfold BlockedAt HinderedAt
  rw [re_path hz hτ]
  have key : ∀ Q : Fin 4 → Fin 4 → Prop,
      (∃ j k, j ≠ k ∧ j ≠ i ∧ k ≠ i ∧ Q (τ j) (τ k)) ↔
        ∃ j k, j ≠ k ∧ j ≠ τ i ∧ k ≠ τ i ∧ Q j k := by
    intro Q
    constructor
    · rintro ⟨j, k, h1, h2, h3, h4⟩
      exact ⟨τ j, τ k, τ.injective.ne h1, τ.injective.ne h2, τ.injective.ne h3, h4⟩
    · rintro ⟨j, k, h1, h2, h3, h4⟩
      obtain ⟨j, rfl⟩ := τ.surjective j
      obtain ⟨k, rfl⟩ := τ.surjective k
      exact ⟨j, k, fun h => h1 (h ▸ rfl), fun h => h2 (h ▸ rfl), fun h => h3 (h ▸ rfl), h4⟩
  exact or_congr (and_congr Iff.rfl (key fun j k => p ∈ segment ℝ (z j) (z k)))
    (and_congr Iff.rfl (key fun j k => Parallel (p - z j) (z k - z j) ∧ p ∉ segment ℝ (z j) (z k)))

private theorem re_hex (i : Fin 4) (w : P)
    (h : HexPair squareVocab (z ∘ τ) i (i + 2) (i + 1) (i + 3) w) :
    HexPair squareVocab z (τ i) (τ i + 2) (τ i + 1) (τ i + 3) w := by
  have hop := perm_opp hz.1 hτ.1
  have h3 : τ (i + 3) = τ (i + 1) + 2 := by rw [← hop]; congr 1; omega
  have h1 : τ (i + 1) = τ i + 1 ∨ τ (i + 1) = τ i + 3 := by
    have n1 : τ (i + 1) ≠ τ i := τ.injective.ne (by omega)
    have n2 : τ (i + 1) ≠ τ i + 2 := by rw [← hop]; exact τ.injective.ne (by omega)
    generalize τ (i + 1) = x at *
    generalize τ i = y at *
    omega
  have hh : ∀ q, InThin (z (τ (i + 1))) (z (τ (i + 3))) q ↔
      InThin (z (τ i + 1)) (z (τ i + 3)) q := by
    intro q
    rcases h1 with h1 | h1
    · rw [h3, h1, show τ i + 1 + 2 = τ i + 3 by omega]
    · rw [h3, h1, show τ i + 3 + 2 = τ i + 1 by omega, thin_swap]
  unfold HexPair FirstIn at h ⊢
  rw [re_at hz hτ, re_target hz hτ, re_change, hop] at h
  change (¬ InThin (z (τ (i + 1))) (z (τ (i + 3))) (z (τ i)) ∧ _ ∧
    (∀ q ∈ segment ℝ (z (τ i)) w, q ≠ w → ¬ InThin (z (τ (i + 1))) (z (τ (i + 3))) q) ∧
      (_ ∨ InThin (z (τ (i + 1))) (z (τ (i + 3))) w)) ∨
    (InThin (z (τ (i + 1))) (z (τ (i + 3))) (z (τ i)) ∧ _) ∨
    (InThin (z (τ (i + 1))) (z (τ (i + 3))) (z (τ i)) ∧ _) at h
  simp only [hh] at h
  exact h

theorem re_rule (i : Fin 4) (w : P) (h : ScissorsRule squareVocab (z ∘ τ) i w) :
    ScissorsRule squareVocab z (τ i) w := by
  have hu : (∃! k, 1 ≤ excess (z ∘ τ) k) ↔ ∃! k, 1 ≤ excess z k := by
    simp only [re_excess hz hτ]
    exact (τ.bijective.existsUnique_iff (p := fun k => 1 ≤ excess z k)).symm
  have ha : (∀ k, excess (z ∘ τ) k < 1 → AtTarget (z ∘ τ) k) ↔
      ∀ k, excess z k < 1 → AtTarget z k := by
    simp only [re_excess hz hτ, re_at hz hτ]
    exact (τ.surjective.forall (p := fun k => excess z k < 1 → AtTarget z k)).symm
  have hl : (∀ k, excess (z ∘ τ) k < 1) ↔ ∀ k, excess z k < 1 := by
    simp only [re_excess hz hτ]
    exact (τ.surjective.forall (p := fun k => excess z k < 1)).symm
  have hop := perm_opp hz.1 hτ.1
  unfold ScissorsRule at h ⊢
  rw [hu, ha, hl] at h
  simp only [re_excess hz hτ, re_at hz hτ, re_target hz hτ, re_obst hz hτ, re_change] at h
  rcases h with h | h | ⟨h1, h2, h | h | ⟨h3, j, h4, h5, h6, h7⟩⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h1, h2, Or.inl h⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, Or.inr (Or.inl h)⟩)
  · refine Or.inr (Or.inr ⟨h1, h2, Or.inr (Or.inr ⟨h3, τ j, τ.injective.ne h4, h5, ?_, ?_⟩)⟩)
    · intro k k1 k2
      obtain ⟨k, rfl⟩ := τ.surjective k
      exact h6 k (fun h => k1 (h ▸ rfl)) (fun h => k2 (h ▸ rfl))
    · rcases h7 with ⟨rfl, h7⟩ | ⟨h7, h8⟩
      · left
        rw [hop]
        exact ⟨rfl, re_hex hz hτ i w h7⟩
      · right
        exact ⟨by rw [← hop]; exact τ.injective.ne h7, h8⟩

private theorem re_sweep (i : Fin 4) (p : P) (h : SweepCarry squareVocab (z ∘ τ) i p) :
    SweepCarry squareVocab z (τ i) p := by
  obtain ⟨h1, j, h2, h3, h4, h5⟩ := h
  have hop := perm_opp hz.1 hτ.1
  rw [re_path hz hτ] at h1
  refine ⟨h1, τ j, τ.injective.ne h2, ?_, ?_, ?_⟩
  · intro k k1 k2
    obtain ⟨k, rfl⟩ := τ.surjective k
    exact (re_at hz hτ k).1 (h3 k (fun h => k1 (h ▸ rfl)) (fun h => k2 (h ▸ rfl)))
  · intro h
    rw [← hop, h4 (by rw [squareVocab_ok.cls_perm]; exact h)]
  · intro q hq r hr
    have := h5 q hq r (by rw [re_path hz hτ]; exact hr)
    rw [up_comp, up_comp, squareVocab_ok.cls_perm, re_target hz hτ, re_target hz hτ] at this
    exact this

end Relabel

/-- Reservations do not depend on the names of the robots. -/
private theorem held_perm (x : Config 4) (σ : Fin 4 ≃ Fin 4) (k : Fin 4) (p : P)
    (h : Held squareVocab (x ∘ σ) k p) : Held squareVocab x (σ k) p := by
  rcases h with ⟨w, h1, h2⟩ | h
  · exact Or.inl ⟨w, way_perm squareVocab_ok x σ k w h1, h2⟩
  · right
    unfold Carried at h ⊢
    rw [squareVocab_ok.cls_perm] at h
    rcases h with ⟨h1, e, h2, h3⟩ | ⟨h1, e, h2, h3⟩
    · refine Or.inl ⟨h1, e.trans σ, h2, ?_⟩
      rcases h3 with ⟨rfl, h3⟩ | ⟨rfl, h3⟩
      · exact Or.inl ⟨rfl, h3⟩
      · exact Or.inr ⟨rfl, h3⟩
    · refine Or.inr ⟨h1, e.trans σ, h2, ?_⟩
      have : (e.trans σ).symm (σ k) = e.symm k := by simp
      rw [this]; exact h3

theorem held_perm' (x : Config 4) (σ : Fin 4 ≃ Fin 4) (k : Fin 4) (p : P)
    (h : Held squareVocab x (σ k) p) : Held squareVocab (x ∘ σ) k p := by
  have h' : Held squareVocab ((x ∘ σ) ∘ σ.symm) (σ k) p := by
    have : (x ∘ σ) ∘ σ.symm = x := by funext j; simp
    rw [this]; exact h
  simpa using held_perm (x ∘ σ) σ.symm (σ k) p h'

/-- In class 5 a reservation is read off in any admissible labelling. -/
theorem held_five_iff {z : Config 4} (hz : LabelledClass 5 z) (hc : classOf z = 5) (i : Fin 4)
    (p : P) : Held squareVocab z i p ↔
      (∃ w, ScissorsRule squareVocab z i w ∧ p ∈ segment ℝ (z i) w) ∨
        SweepCarry squareVocab z i p := by
  constructor
  · rintro (⟨w, ⟨h1, -⟩ | ⟨-, e, h1, h2⟩, h3⟩ | ⟨h1, -⟩ | ⟨-, e, h1, h2⟩)
    · exact absurd (hc.symm.trans h1) (by norm_num)
    · left
      change LabelledClass (classOf z) _ at h1
      change LabelledRule _ (classOf z) _ _ _ at h2
      rw [hc] at h1 h2
      have := re_rule hz.1 h1.1 _ _ h2
      rw [Equiv.apply_symm_apply] at this
      exact ⟨w, this, h3⟩
    · exact absurd (hc.symm.trans h1) (by norm_num)
    · right
      have := re_sweep hz.1 h1 _ _ h2
      rwa [Equiv.apply_symm_apply] at this
  · rintro (⟨w, h1, h2⟩ | h)
    · refine Or.inl ⟨w, Or.inr ⟨fun h => absurd (hc.symm.trans h) (by norm_num), Equiv.refl _, ?_⟩,
        h2⟩
      change LabelledClass (classOf z) _ ∧ LabelledRule _ (classOf z) _ _ _
      rw [hc]
      exact ⟨hz, h1⟩
    · exact Or.inr (Or.inr ⟨Or.inr hc, Equiv.refl _, hz.1, h⟩)

/-! ## Smaller offsets -/

section Mono

variable {z z' : Config 4} {o u v : P} {a b c e a' b' c' e' : ℝ}

private theorem sc_ext (h : FiveSc z o u v a b c e) (h' : FiveSc z' o u v a b c e) : z' = z := by
  funext i
  fin_cases i
  · exact h'.h0.trans h.h0.symm
  · exact h'.h1.trans h.h1.symm
  · exact h'.h2.trans h.h2.symm
  · exact h'.h3.trans h.h3.symm

private theorem mono_thin (h : FiveSc z o u v a b c e) (h' : FiveSc z' o u v a' b' c' e')
    (hg : FiveGood a b c e) (hn : FiveNn a b c e) (hw : FiveWeak a' b' c' e')
    (hn' : FiveNn a' b' c' e') (hs : a' + b' + c' + e' ≠ 0) (ha : a' ≤ a) (hb : b' ≤ b)
    (hc : c' ≤ c) (he : e' ≤ e)
    (h1 : ¬ (1 ≤ b' ∧ 1 ≤ e' ∧ InThin (z' 1) (z' 3) (z' 0) ∧ InThin (z' 1) (z' 3) (z' 2)))
    (h2 : ¬ (1 ≤ a' ∧ 1 ≤ c')) (hf : FitsClass 2 z') : FitsClass 2 z := by
  obtain ⟨s0, s1, s2, s3⟩ := s_vals
  rcases thin_cases h' hw hn' hs hf with k | k | ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩
  · exact absurd k h1
  · exact absurd ⟨k.1, k.2.1⟩ h2
  · rcases up_side h h' hg hn hn' ha hb hc he k1 k2 k3 k4 with k | ⟨rfl, rfl, rfl, rfl⟩
    · exact k
    · rwa [sc_ext h h'] at hf
  · rcases up_side (sc_s h) (sc_s h') (good_s hg) (nn_s hn) (nn_s hn') hb ha he hc k1 k2
      (by simpa only [Function.comp, s0, s1, s2, s3] using k3)
      (by simpa only [Function.comp, s0, s1, s2, s3] using k4) with k | ⟨rfl, rfl, rfl, rfl⟩
    · exact fits_of_comp fiveS k
    · rwa [sc_ext h h'] at hf

/-- The labelling with main diagonal `1 3`. -/
def fiveU : Fin 4 ≃ Fin 4 := ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩

private theorem beacon_or (p q : P) (n s : Bool) : orient p q (SquareClasses.beacon p q n s) =
    (if s then thinSin else -thinSin) * sqDot (q - p) (q - p) := by
  cases n <;> simp only [SquareClasses.beacon, cv_orient_eq, dot_eq, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, qt0, qt1, Bool.false_eq_true, ↓reduceIte] <;>
    ring

/-- Robots on opposite sides of the main diagonal are not on adjacent beacons. -/
theorem fits_diag (h : FiveSc z o u v a b c e) (hg : FiveGood a b c e)
    (h0 : InThin (z 1) (z 3) (z 0)) (h2 : InThin (z 1) (z 3) (z 2)) : FitsClass 2 z := by
  refine ⟨fiveU, h0, h2, ?_⟩
  rintro ⟨n, s, e0, e2⟩
  change z 0 = SquareClasses.beacon (z 1) (z 3) n s at e0
  change z 2 = SquareClasses.beacon (z 1) (z 3) (!n) s at e2
  have k : orient (z 1) (z 3) (z 0) = orient (z 1) (z 3) (z 2) := by
    rw [e0, e2, beacon_or, beacon_or]
  obtain ⟨κ, N, hN, hκ, -, ho, -⟩ := ax_form h.ax
  have hκ0 : κ ≠ 0 := by rintro rfl; rw [abs_zero] at hκ; exact hN.ne hκ
  rw [h.h0, h.h1, h.h2, h.h3, ho, ho] at k
  have := mul_left_cancel₀ hκ0 k
  linarith [hg.1, hg.2.2.1]

end Mono

/-! ## The reachable endpoints -/

/-- Robot `0`, with offset `s`, is in the thin hexagon of `1` and `3`. -/
def FiveHex (b e s : ℝ) : Prop := FiveThin 1 (-b) (-1) e s (-1)

/-- Robot `0` may have the point with offset `r` booked: it is its position, or it is allowed by
one of the four kinds of itinerary. -/
def FiveGo (a b c e r : ℝ) : Prop :=
  r = a ∨ (b < 1 ∧ c < 1 ∧ e < 1) ∨ (c = 0 ∧ (b = 0 ∨ e = 0)) ∨
    (a < 1 ∧ e < 1 ∧ 1 ≤ b ∧ 1 ≤ c ∧ (e = 0 → c - 2 ≤ r) ∧
      (0 < e → c * (1 + e) < 2 ∨ a * (1 - e) + c * (1 + e) - 2 ≤ 2 * r * (1 - e))) ∨
    (a < 1 ∧ c < 1 ∧ 1 ≤ b ∧ 1 ≤ e ∧
      (c = 0 ∧ FiveHex b e a ∨ ∀ s, r < s → s ≤ a → ¬ FiveHex b e s))

section Real

variable {a b c e a' r : ℝ}

private theorem hex_conv {b e x y t : ℝ} (h1 : FiveHex b e x) (h2 : FiveHex b e y) (hx : x ≤ t)
    (hy : t ≤ y) : FiveHex b e t := by
  rcases hx.eq_or_lt with rfl | hx
  · exact h1
  have hxy : 0 < y - x := by linarith
  obtain ⟨m, n, hm, hn, hmn, rfl⟩ : ∃ m n : ℝ, 0 ≤ m ∧ 0 ≤ n ∧ m + n = 1 ∧ t = m * x + n * y :=
    ⟨(y - t) / (y - x), (t - x) / (y - x), div_nonneg (by linarith) hxy.le,
      div_nonneg (by linarith) hxy.le, by field_simp; ring, by field_simp; ring⟩
  obtain ⟨p1, p2, p3, p4, p5⟩ := h1
  obtain ⟨q1, q2, q3, q4, q5⟩ := h2
  have hc : 0 < thinCos := by linarith [cs_bounds.1]
  have key : |(-1 - 1) * (-1 - -b) - (e - -b) * (m * x + n * y - 1)| ≤
      m * |(-1 - 1) * (-1 - -b) - (e - -b) * (x - 1)| +
        n * |(-1 - 1) * (-1 - -b) - (e - -b) * (y - 1)| := by
    have : (-1 - 1) * (-1 - -b) - (e - -b) * (m * x + n * y - 1) =
        m * ((-1 - 1) * (-1 - -b) - (e - -b) * (x - 1)) +
          n * ((-1 - 1) * (-1 - -b) - (e - -b) * (y - 1)) := by
      have : m = 1 - n := by linarith
      subst this; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hm, abs_of_nonneg hn]
  have key' := mul_le_mul_of_nonneg_left key hc.le
  have hS : (-1 - 1) * (m * x + n * y - 1) + (e - -b) * (-1 - -b) =
      m * ((-1 - 1) * (x - 1) + (e - -b) * (-1 - -b)) +
        n * ((-1 - 1) * (y - 1) + (e - -b) * (-1 - -b)) := by
    have : m = 1 - n := by linarith
    subst this; ring
  unfold FiveHex FiveThin
  rw [hS]
  generalize |(-1 - 1) * (-1 - -b) - (e - -b) * (m * x + n * y - 1)| = T at *
  generalize |(-1 - 1) * (-1 - -b) - (e - -b) * (x - 1)| = X at *
  generalize |(-1 - 1) * (-1 - -b) - (e - -b) * (y - 1)| = Y at *
  generalize (-1 - 1) * (x - 1) + (e - -b) * (-1 - -b) = S at *
  generalize (-1 - 1) * (y - 1) + (e - -b) * (-1 - -b) = S' at *
  generalize ((-1 : ℝ) - 1) * (-1 - 1) + (e - -b) * (e - -b) = w at *
  have hw : w = m * w + n * w := by rw [← add_mul, hmn, one_mul]
  have hw' : thinSin * w = m * (thinSin * w) + n * (thinSin * w) := by
    rw [← add_mul, hmn, one_mul]
  refine ⟨by nlinarith [mul_nonneg hm p1, mul_nonneg hn q1], ?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left p2 hm, mul_le_mul_of_nonneg_left q2 hn]
  · linarith [mul_le_mul_of_nonneg_left p3 hm, mul_le_mul_of_nonneg_left q3 hn]
  · linarith [mul_le_mul_of_nonneg_left p4 hm, mul_le_mul_of_nonneg_left q4 hn]
  · linarith [mul_le_mul_of_nonneg_left p5 hm, mul_le_mul_of_nonneg_left q5 hn]

private theorem hex_closed (b e : ℝ) : IsClosed {s | FiveHex b e s} := by
  unfold FiveHex FiveThin
  simp only [Set.ofPred_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))) <;>
    apply isClosed_le <;> fun_prop

/-- The first point of a closed set on the way down from `a` to `r`. -/
private theorem first_down {C : Set ℝ} (hC : IsClosed C) (h : r ≤ a) :
    ∃ t, r ≤ t ∧ t ≤ a ∧ (∀ s, t < s → s ≤ a → s ∉ C) ∧ (t = r ∨ t ∈ C) := by
  by_cases hne : (Set.Icc r a ∩ C).Nonempty
  · have hcomp : IsCompact (Set.Icc r a ∩ C) := isCompact_Icc.inter_right hC
    obtain ⟨t, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := hcomp.exists_isGreatest hne
    exact ⟨t, h1, h2, fun s h5 h6 h7 => absurd (h4 ⟨⟨h1.trans h5.le, h6⟩, h7⟩) (not_le.2 h5),
      Or.inr h3⟩
  · exact ⟨r, le_rfl, h, fun s h5 h6 h7 => hne ⟨s, ⟨h5.le, h6⟩, h7⟩, Or.inl rfl⟩

private theorem go_up {r' : ℝ} (h : FiveGo a b c e r) (h1 : r ≤ r') (h2 : r' ≤ a) :
    FiveGo a b c e r' := by
  rcases h with rfl | h | h | ⟨x1, x2, x3, x4, x5, x6⟩ | ⟨x1, x2, x3, x4, x5⟩
  · exact Or.inl (le_antisymm h2 h1)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨x1, x2, x3, x4, fun h => (x5 h).trans h1, fun h => ?_⟩)))
    refine (x6 h).imp id fun h => h.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x1, x2, x3, x4,
      x5.imp id fun h s h3 h4 => h s (h1.trans_lt h3) h4⟩)))

/-- Turns while robot `0` goes to its target. -/
theorem down_turns (hg : FiveGood a b c e) (hn : FiveNn a b c e) (h2 : a' ≤ a) :
    0 < 2 + e - b - a' * (e + b) ∧ 0 < 2 - a' + c - b * (a' + c) ∧
      0 < 2 + b - e - c * (b + e) := by
  obtain ⟨g0, g1, g2, g3⟩ := hg
  obtain ⟨ha, hb, hc, he⟩ := hn
  have hd := sub_nonneg.2 h2
  exact ⟨by linarith [mul_nonneg hd (add_nonneg he hb)], by linarith [mul_nonneg hd hb], g2⟩

/-- The turn at robot `3` can only vanish at a booked endpoint with `e = 0`. -/
theorem go_turn (hg : FiveGood a b c e) (hn : FiveNn a b c e) (hr : 0 ≤ r)
    (h : FiveGo a b c e r) (h1 : r ≤ a') (h2 : a' < a) :
    0 < 2 - c + a' - e * (a' + c) ∨
      2 - c + a' - e * (a' + c) = 0 ∧ e = 0 ∧ a' = r ∧ 1 ≤ b ∧ 1 ≤ c ∧ a < 1 := by
  obtain ⟨g0, g1, g2, g3⟩ := hg
  obtain ⟨ha, hb, hc, he⟩ := hn
  have hd : 0 < a - a' := sub_pos.2 h2
  have ha' := hr.trans h1
  by_cases he1 : 1 ≤ e
  · left; linarith [mul_nonneg hd.le (sub_nonneg.2 he1)]
  have he1' : 0 < 1 - e := by linarith [not_le.1 he1]
  have hp := mul_nonneg ha' he1'.le
  rcases h with rfl | ⟨-, h, -⟩ | ⟨rfl, -⟩ | ⟨x1, x2, x3, x4, x5, x6⟩ | ⟨-, -, -, h, -⟩
  · exact absurd h2 (not_lt.2 h1)
  · left; nlinarith [mul_nonneg hc he]
  · left; linarith
  · rcases he.eq_or_lt with rfl | he0
    · have := x5 rfl
      rcases (this.trans h1).eq_or_lt with h3 | h3
      · right; exact ⟨by linarith, rfl, by linarith, x3, x4, x1⟩
      · left; linarith
    · left
      rcases x6 he0 with h3 | h3
      · linarith
      · have k1 := mul_le_mul_of_nonneg_right h1 he1'.le
        have k2 := mul_pos hd he1'
        nlinarith
  · exact absurd h he1

section Persist

variable (hg : FiveGood a b c e) (hn : FiveNn a b c e) (hr : 0 ≤ r) (h : FiveGo a b c e r)
  (h1 : r ≤ a') (h2 : a' < a)
include hn h h1 h2

/-- The mover. -/
private theorem keep_zero : FiveGo a' b c e r := by
  obtain ⟨ha, hb, hc, he⟩ := hn
  rcases h with rfl | h | h | ⟨x1, x2, x3, x4, x5, x6⟩ | ⟨x1, x2, x3, x4, x5⟩
  · exact absurd h2 (not_lt.2 h1)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h2.trans x1, x2, x3, x4, x5, fun h => ?_⟩)))
    refine (x6 h).imp id fun h => le_trans ?_ h
    linarith [mul_le_mul_of_nonneg_right h2.le (show 0 ≤ 1 - e by linarith)]
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨h2.trans x1, x2, x3, x4, ?_⟩)))
    rcases x5 with ⟨h3, h4⟩ | h3
    · by_cases h5 : FiveHex b e a'
      · exact Or.inl ⟨h3, h5⟩
      · exact Or.inr fun s h6 h7 h8 => h5 (hex_conv h8 h4 h7 h2.le)
    · exact Or.inr fun s h6 h7 => h3 s h6 (h7.trans h2.le)

/-- A nontrivial move of robot `0` never happens while `a` and `e`, or `a` and `c`, are external,
unless the others are finished. -/
private theorem mover_ext (ha1 : 1 ≤ a) : (b < 1 ∧ c < 1 ∧ e < 1) ∨ (c = 0 ∧ (b = 0 ∨ e = 0)) := by
  rcases h with rfl | h | h | ⟨x1, -⟩ | ⟨x1, -⟩
  · exact absurd h2 (not_lt.2 h1)
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd ha1 (not_le.2 x1)
  · exact absurd ha1 (not_le.2 x1)

include hr

private theorem keep_one {r' : ℝ} (hr0 : 0 ≤ r') (hr1 : r' ≤ b) (h' : FiveGo b a e c r') :
    FiveGo b a' e c r' := by
  have hm := mover_ext hn h h1 h2
  obtain ⟨ha, hb, hc, he⟩ := hn
  rcases h' with h' | ⟨x1, x2, x3⟩ | ⟨x1, x2⟩ | ⟨x1, x2, x3, x4, x5⟩ | ⟨x1, x2, x3, x4, x5⟩
  · exact Or.inl h'
  · exact Or.inr (Or.inl ⟨h2.trans x1, x2, x3⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨x1, x2.imp (fun h => ?_) id⟩))
    linarith
  · left
    rcases hm x3 with h | ⟨-, h | h⟩
    · exact absurd x4 (not_le.2 h.2.2)
    · linarith
    · linarith
  · rcases hm x3 with h | ⟨h, -⟩ <;> linarith

private theorem keep_two {r' : ℝ} (hr0 : 0 ≤ r') (hr1 : r' ≤ c) (h' : FiveGo c e a b r') :
    FiveGo c e a' b r' := by
  have hm := mover_ext hn h h1 h2
  obtain ⟨ha, hb, hc, he⟩ := hn
  rcases h' with h' | ⟨x1, x2, x3⟩ | ⟨x1, x2⟩ | ⟨x1, x2, x3, x4, x5⟩ | ⟨x1, x2, x3, x4, x5⟩
  · exact Or.inl h'
  · exact Or.inr (Or.inl ⟨x1, h2.trans x2, x3⟩)
  · linarith
  · left
    rcases hm x4 with h | ⟨h, -⟩ <;> linarith
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨x1, h2.trans x2, x3, x4, ?_⟩)))
    rcases x5 with ⟨h, -⟩ | h
    · linarith
    · exact Or.inr h

include hg

private theorem keep_three {r' : ℝ} (hr0 : 0 ≤ r') (h' : FiveGo e c b a r') :
    FiveGo e c b a' r' := by
  have hm := mover_ext hn h h1 h2
  obtain ⟨g0, g1, g2, g3⟩ := hg
  obtain ⟨ha, hb, hc, he⟩ := hn
  have ha' := hr.trans h1
  rcases h' with h' | ⟨x1, x2, x3⟩ | ⟨x1, x2⟩ | ⟨x1, x2, x3, x4, x5, x6⟩ | ⟨x1, x2, x3, x4, x5⟩
  · exact Or.inl h'
  · exact Or.inr (Or.inl ⟨x1, x2, h2.trans x3⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨x1, x2.imp id fun h => ?_⟩))
    linarith
  · have hd : 0 < a - a' := sub_pos.2 h2
    have ha1 : 0 < 1 - a := by linarith
    have key : b * (1 + a) < 2 ∨ b * (1 + a) - 2 ≤ (2 * r' - e) * (1 - a) := by
      rcases x6 (by linarith) with h | h
      · exact Or.inl h
      · right; linarith
    have key' : b * (1 + a') < 2 ∨ b * (1 + a') - 2 ≤ (2 * r' - e) * (1 - a') := by
      rcases key with h | h
      · left; linarith [mul_nonneg hb hd.le]
      · right
        have hX : -b ≤ 2 * r' - e := by
          by_contra hh
          push Not at hh
          have := mul_lt_mul_of_pos_right hh ha1
          linarith
        have := mul_nonneg hd.le (show 0 ≤ (2 * r' - e) + b by linarith)
        linarith
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨x1, h2.trans x2, x3, x4, fun h => ?_, fun _ => ?_⟩)))
    · rcases key with h3 | h3
      · nlinarith [mul_nonneg hb ha]
      · by_contra hh
        push Not at hh
        have k1 := mul_lt_mul_of_pos_right hh ha1
        have k2 := mul_nonneg ha (sub_nonneg.2 x4)
        nlinarith
    · rcases key' with h3 | h3
      · exact Or.inl h3
      · right; linarith
  · left
    rcases hm x4 with h | ⟨h, -⟩ <;> linarith

end Persist

end Real

/-! ## Every Scissors labelling has coordinates -/

private theorem pt_dots (o w : P) (k t p q : ℝ) :
    sqDot (fivePt o (k • w) (t • quarterTurn w) p q) w = sqDot o w + p * k * sqDot w w ∧
      sqDot (fivePt o (k • w) (t • quarterTurn w) p q) (quarterTurn w) =
        sqDot o (quarterTurn w) + q * t * sqDot w w := by
  constructor <;> simp only [fivePt, dot_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, qt0,
    qt1] <;> ring

private theorem ne_neg {q : P} (h : q = -q) : q = 0 := by
  have : (2 : ℝ) • q = 0 := by
    calc (2 : ℝ) • q = q + q := two_smul _ _
      _ = q + -q := by rw [← h]
      _ = 0 := add_neg_cancel q
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

theorem sc_exists {z : Config 4} (hz : SquareLabelling z) :
    ∃ o u v a b c e, FiveSc z o u v a b c e ∧ FiveGood a b c e ∧ a + b + c + e ≠ 0 := by
  have hv := W_ne hz
  have hn := dot_self_pos hv
  obtain ⟨c0, c1, -⟩ := vt_dots hv
  have hm0 : sqDot (z 1) (W z) - sqDot (z 3) (W z) ≠ 0 := by rw [a13_eq]; exact hz.2
  obtain ⟨m, hm⟩ : ∃ m, m = (sqDot (z 1) (W z) - sqDot (z 3) (W z)) / 2 := ⟨_, rfl⟩
  have hm1 : m ≠ 0 := by rw [hm]; exact div_ne_zero hm0 two_ne_zero
  have hs := strictCycle_iff.1 hz.1
  have hP : Pos z ↔ 0 < orient (z 3) (z 0) (z 1) := by unfold Pos; rw [cross_pos_eq]
  have hu : (m / sqDot (W z) (W z)) • W z ≠ 0 := smul_ne_zero (div_ne_zero hm1 hn.ne') hv
  obtain ⟨s, hs1, hsv, hq, hsg⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ((s * (m / sqDot (W z) (W z))) • quarterTurn (W z) =
        s • quarterTurn ((m / sqDot (W z) (W z)) • W z)) ∧
      sqDot (z 0) (quarterTurn (W z)) - sqDot (z 2) (quarterTurn (W z)) = -(2 * s * m) ∧
      (0 < s * orient (z 0) (z 1) (z 2) ∧ 0 < s * orient (z 1) (z 2) (z 3) ∧
        0 < s * orient (z 2) (z 3) (z 0) ∧ 0 < s * orient (z 3) (z 0) (z 1)) := by
    by_cases h : Pos z
    · refine ⟨1, Or.inl rfl, by rw [qt_smul, smul_smul], ?_, ?_⟩
      · rw [(rel_pos h).1, hm]; ring
      · rcases hs with hs | hs
        · obtain ⟨h1, h2, h3, h4⟩ := hs
          refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
        · exact absurd (hP.1 h) (not_lt.2 hs.2.2.2.le)
    · refine ⟨-1, Or.inr rfl, by rw [qt_smul, smul_smul], ?_, ?_⟩
      · rw [(rel_npos h).1, hm]; ring
      · rcases hs with hs | hs
        · exact absurd (hP.2 hs.2.2.2) h
        · obtain ⟨h1, h2, h3, h4⟩ := hs
          refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hss : s * s = 1 := by rcases hs1 with rfl | rfl <;> norm_num
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hss
  have hmn : m / sqDot (W z) (W z) * sqDot (W z) (W z) = m := div_mul_cancel₀ _ hn.ne'
  obtain ⟨o, ho⟩ : ∃ o, o = targetCentre z := ⟨_, rfl⟩
  rw [← ho] at c0 c1
  have hsc : FiveSc z o ((m / sqDot (W z) (W z)) • W z)
      ((s * (m / sqDot (W z) (W z))) • quarterTurn (W z))
      ((sqDot (z 0) (W z) - sqDot o (W z)) / m)
      (s * (sqDot o (quarterTurn (W z)) - sqDot (z 1) (quarterTurn (W z))) / m)
      ((sqDot o (W z) - sqDot (z 2) (W z)) / m)
      (s * (sqDot (z 3) (quarterTurn (W z)) - sqDot o (quarterTurn (W z))) / m) := by
    refine ⟨⟨hu, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [hsv]
      rcases hs1 with rfl | rfl
      · left; rw [one_smul]
      · right; rw [neg_one_smul]
    all_goals
      apply eq_of_dots hv
      · rw [(pt_dots _ _ _ _ _ _).1, mul_assoc, hmn]
        field_simp
        linarith
      · rw [(pt_dots _ _ _ _ _ _).2, mul_assoc, mul_assoc s, hmn]
        field_simp
        first
        | linarith
        | linear_combination (sqDot o (quarterTurn (W z)) - sqDot (z 1) (quarterTurn (W z))) * hss
        | linear_combination
            (-1) * (sqDot o (quarterTurn (W z)) - sqDot (z 1) (quarterTurn (W z))) * hss
        | linear_combination (sqDot (z 3) (quarterTurn (W z)) - sqDot o (quarterTurn (W z))) * hss
        | linear_combination
            (-1) * (sqDot (z 3) (quarterTurn (W z)) - sqDot o (quarterTurn (W z))) * hss
  obtain ⟨a, ha⟩ : ∃ a, a = (sqDot (z 0) (W z) - sqDot o (W z)) / m := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b =
      s * (sqDot o (quarterTurn (W z)) - sqDot (z 1) (quarterTurn (W z))) / m :=
    ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (sqDot o (W z) - sqDot (z 2) (W z)) / m := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e =
      s * (sqDot (z 3) (quarterTurn (W z)) - sqDot o (quarterTurn (W z))) / m :=
    ⟨_, rfl⟩
  rw [← ha, ← hb, ← hc, ← he, hsv] at hsc
  obtain ⟨κ, N, hN, -, hκ, hor, -⟩ := ax_form hsc.ax
  have hqu := qt_ne hu
  have hκs : κ = s * N := by
    rcases hκ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hs1 with rfl | rfl
    · linarith
    · exact absurd (ne_neg (h1.symm.trans (neg_one_smul ℝ _))) hqu
    · exact absurd (ne_neg ((one_smul ℝ _).symm.trans h1)) hqu
    · linarith
  have hgood : FiveGood a b c e := by
    obtain ⟨g1, g2, g3, g0⟩ := hsg
    rw [hsc.h0, hsc.h1, hsc.h2, hor, hκs] at g1
    rw [hsc.h3, hsc.h1, hsc.h2, hor, hκs] at g2
    rw [hsc.h3, hsc.h0, hsc.h2, hor, hκs] at g3
    rw [hsc.h3, hsc.h0, hsc.h1, hor, hκs] at g0
    have key : ∀ x : ℝ, 0 < s * (s * N * x) → 0 < x := by
      intro x hx
      have : s * (s * N * x) = N * x := by linear_combination (N * x) * hss
      rw [this] at hx
      exact (mul_pos_iff_of_pos_left hN).1 hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := key _ g0; linarith
    · have := key _ g1; linarith
    · have := key _ g2; linarith
    · have := key _ g3; linarith
  refine ⟨o, _, _, a, b, c, e, hsc, hgood, fun h0 => ?_⟩
  have := sc_W hsc hgood
  rw [h0, zero_smul] at this
  exact hv this

section Signs

variable {z : Config 4} {o u v : P} {a b c e : ℝ}

private theorem par_smul (w : P) (m n : ℝ) : Parallel (m • w) (n • w) := by
  unfold Parallel
  simp only [cv_cross_eq, PiLp.smul_apply, smul_eq_mul]; ring

private theorem guide_x (h : FiveSc z o u v a b c e) (hg : FiveGood a b c e) (m : ℝ) :
    Parallel (m • u) (W z) ∧ Parallel (m • v) (quarterTurn (W z)) := by
  rw [sc_W h hg]
  refine ⟨par_smul _ _ _, ?_⟩
  rw [qt_smul]
  rcases h.ax.2 with hv | hv <;> rw [hv]
  · exact par_smul _ _ _
  · rw [← neg_one_smul ℝ (quarterTurn u), smul_smul]; exact par_smul _ _ _

theorem conv_of_neg (h : FiveSc z o u v a b c e) (hg : FiveGood a b c e)
    (hs : a + b + c + e ≠ 0) :
    (a ≤ 0 → b ≤ 0 → Discordant z 0 1 → Convergent z 0 1) ∧
      (c ≤ 0 → e ≤ 0 → Discordant z 2 3 → Convergent z 2 3) := by
  obtain ⟨tc, t0, t1, t2, t3⟩ := sc_targets h hg hs
  constructor
  · intro ha hb hd
    refine ⟨hd, fivePt o u v 1 (-1), ⟨?_, ?_⟩, ?_, ?_⟩
    · change Parallel _ _
      rw [guideDir_0, h.h0, show fivePt o u v 1 (-1) - fivePt o u v a (-1) = (1 - a) • u by
        unfold fivePt; module]
      exact (guide_x h hg _).1
    · change Parallel _ _
      rw [guideDir_1, h.h1, show fivePt o u v 1 (-1) - fivePt o u v 1 (-b) = (-1 + b) • v by
        unfold fivePt; module]
      exact (guide_x h hg _).2
    · rw [t0, h.h0, segment_symm, seg_x (by linarith)]
      exact ⟨0, ha, by norm_num, rfl⟩
    · rw [t1, h.h1, pt_flip o u v 1 0, pt_flip o u v 1 (-b), pt_flip o u v 1 (-1),
        seg_x (by linarith)]
      exact ⟨0, by norm_num, by linarith, rfl⟩
  · intro ha hb hd
    refine ⟨hd, fivePt o u v (-1) 1, ⟨?_, ?_⟩, ?_, ?_⟩
    · change Parallel _ _
      rw [guideDir_2, h.h2, show fivePt o u v (-1) 1 - fivePt o u v (-c) 1 = (-1 + c) • u by
        unfold fivePt; module]
      exact (guide_x h hg _).1
    · change Parallel _ _
      rw [guideDir_3, h.h3, show fivePt o u v (-1) 1 - fivePt o u v (-1) e = (1 - e) • v by
        unfold fivePt; module]
      exact (guide_x h hg _).2
    · rw [t2, h.h2, seg_x (by linarith)]
      exact ⟨0, by norm_num, by linarith, rfl⟩
    · rw [t3, h.h3, pt_flip o u v (-1) 0, pt_flip o u v (-1) e, pt_flip o u v (-1) 1, segment_symm,
        seg_x (by linarith)]
      exact ⟨0, by linarith, by norm_num, rfl⟩

private theorem sc_nonneg (h : FiveSc z o u v a b c e) (hg : FiveGood a b c e)
    (hs : a + b + c + e ≠ 0) (h1 : Divergent z 0 1) (h2 : Divergent z 2 3) : FiveNn a b c e := by
  obtain ⟨κ, h0, d0, d1, d2, d3, -⟩ := sc_sd h hg hs
  obtain ⟨n1, n2⟩ := conv_of_neg h hg hs
  have hk : 0 < κ * κ := mul_self_pos.2 h0
  have aux : ∀ p q : ℝ, -(κ * p) * (κ * q) ≤ 0 → (p ≤ 0 → q ≤ 0 → p = 0 ∧ q = 0) →
      0 ≤ p ∧ 0 ≤ q := by
    intro p q hpq hi
    have h1 : 0 ≤ p * q := (mul_nonneg_iff_of_pos_left hk).1 (by linarith)
    constructor <;> by_contra hh <;> push Not at hh
    · have : q ≤ 0 := by
        by_contra h'
        nlinarith [mul_pos_of_neg_of_neg hh (neg_lt_zero.2 (not_le.1 h'))]
      linarith [(hi hh.le this).1]
    · have : p ≤ 0 := by
        by_contra h'
        nlinarith [mul_pos_of_neg_of_neg hh (neg_lt_zero.2 (not_le.1 h'))]
      linarith [(hi this hh.le).2]
  have fz : ∀ p : ℝ, κ * p = 0 → p = 0 := fun p hp => (mul_eq_zero.1 hp).resolve_left h0
  obtain ⟨ha, hb⟩ := aux a b (by have := h1.1; unfold Discordant at this; rwa [d0, d1] at this) (by
    intro x y
    rcases h1.2 with h' | ⟨f0, f1⟩
    · exact absurd (n1 x y h1.1) h'
    · unfold Finished at f0 f1
      rw [d0] at f0; rw [d1] at f1
      exact ⟨fz _ (by linarith), fz _ f1⟩)
  obtain ⟨hc, he⟩ := aux c e (by have := h2.1; unfold Discordant at this; rwa [d2, d3] at this) (by
    intro x y
    rcases h2.2 with h' | ⟨f0, f1⟩
    · exact absurd (n2 x y h2.1) h'
    · unfold Finished at f0 f1
      rw [d2] at f0; rw [d3] at f1
      exact ⟨fz _ (by linarith), fz _ f1⟩)
  exact ⟨ha, hb, hc, he⟩

end Signs

/-- A configuration in the Scissors class, in coordinates. -/
def FiveState (z : Config 4) (o u v : P) (a b c e : ℝ) : Prop :=
  FiveSc z o u v a b c e ∧ FiveGood a b c e ∧ FiveNn a b c e ∧ 0 < a + c ∧ 0 < b + e ∧
    ¬ FitsClass 2 z

theorem st_class {z : Config 4} {o u v : P} {a b c e : ℝ} (h : FiveState z o u v a b c e) :
    classOf z = 5 ∧ LabelledClass 5 z :=
  sc_five h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

theorem st_exists {z : Config 4} (hl : LabelledClass 5 z) (hc : classOf z = 5) :
    ∃ o u v a b c e, FiveState z o u v a b c e := by
  obtain ⟨o, u, v, a, b, c, e, h, hg, hs⟩ := sc_exists hl.1
  have hn := sc_nonneg h hg hs hl.2.1 hl.2.2
  have h2 : ¬ FitsClass 2 z := not_fits_below z (by rw [hc]; norm_num)
  have h4 : ¬ (a = 0 ∧ c = 0 ∨ b = 0 ∧ e = 0) := fun h1 => by
    have := (sc_four h hg hn hs h1 h2).1
    omega
  obtain ⟨ha, hb, hc', he⟩ := hn
  refine ⟨o, u, v, a, b, c, e, h, hg, ⟨ha, hb, hc', he⟩, ?_, ?_, h2⟩
  · by_contra hh; exact h4 (Or.inl ⟨by linarith, by linarith⟩)
  · by_contra hh; exact h4 (Or.inr ⟨by linarith, by linarith⟩)

theorem st_s {z : Config 4} {o u v : P} {a b c e : ℝ} (h : FiveState z o u v a b c e) :
    FiveState (z ∘ fiveS) o (-v) (-u) b a e c :=
  ⟨sc_s h.1, good_s h.2.1, nn_s h.2.2.1, h.2.2.2.2.1, h.2.2.2.1,
    fun hf => h.2.2.2.2.2 (fits_of_comp fiveS hf)⟩

theorem st_r {z : Config 4} {o u v : P} {a b c e : ℝ} (h : FiveState z o u v a b c e) :
    FiveState (z ∘ fiveR) o (-u) (-v) c e a b :=
  ⟨sc_r h.1, good_r h.2.1, nn_r h.2.2.1, by linarith [h.2.2.2.1], by linarith [h.2.2.2.2.1],
    fun hf => h.2.2.2.2.2 (fits_of_comp fiveR hf)⟩

/-! ## The Scissors rule in coordinates -/

theorem fin_ne0 {j : Fin 4} (h : j ≠ 0) : j = 1 ∨ j = 2 ∨ j = 3 := by omega

theorem mid_x (o u v : P) (r s q : ℝ) :
    midpoint ℝ (fivePt o u v r q) (fivePt o u v s q) = fivePt o u v ((r + s) / 2) q := by
  apply P_ext <;>
    simp only [mid0, mid1, fivePt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

section Rule

variable {z : Config 4} {o u v : P} {a b c e : ℝ}

theorem st_facts (h : FiveState z o u v a b c e) :
    (excess z 0 = a ∧ excess z 1 = b ∧ excess z 2 = c ∧ excess z 3 = e) ∧
      ((AtTarget z 0 ↔ a = 0) ∧ (AtTarget z 1 ↔ b = 0) ∧ (AtTarget z 2 ↔ c = 0) ∧
        (AtTarget z 3 ↔ e = 0)) ∧
      vertexTarget z 0 = fivePt o u v 0 (-1) ∧ vertexTarget z 1 = fivePt o u v 1 0 ∧
      vertexTarget z 3 = fivePt o u v (-1) 0 := by
  obtain ⟨h1, hg, hn, h2, h3, h4⟩ := h
  have hs : a + b + c + e ≠ 0 := by linarith
  obtain ⟨-, t0, t1, -, t3⟩ := sc_targets h1 hg hs
  exact ⟨sc_excess h1 hg hn hs, sc_at h1 hg hs, t0, t1, t3⟩

theorem path_zero (h : FiveState z o u v a b c e) (p : P) :
    p ∈ pathway z 0 ↔ ∃ s, 0 ≤ s ∧ s ≤ a ∧ p = fivePt o u v s (-1) := by
  unfold pathway
  rw [(st_facts h).2.2.1, h.1.h0]
  exact seg_x h.2.2.1.1

/-- Robot `0` on its pathway stays in class 5 as long as no line or hexagon is met. -/
private theorem st_down {s : ℝ} (h : FiveState z o u v a b c e) (h0 : 0 ≤ s) (h1 : s ≤ a)
    (h2 : 0 < 2 - c + s - e * (s + c)) (h3 : 0 < s + c)
    (h4 : ¬ (1 ≤ b ∧ 1 ≤ e ∧ FiveHex b e s ∧ InThin (z 1) (z 3) (z 2)))
    (h5 : ¬ (1 ≤ s ∧ 1 ≤ c)) :
    FiveState (Function.update z 0 (fivePt o u v s (-1))) o u v s b c e := by
  obtain ⟨hz, hg, hn, k1, k2, k3⟩ := h
  have hu := sc_up hz s
  obtain ⟨t0, t1, t2⟩ := down_turns hg hn h1
  have hg' : FiveGood s b c e := ⟨t0, t1, t2, h2⟩
  have hn' : FiveNn s b c e := ⟨h0, hn.2⟩
  refine ⟨hu, hg', hn', h3, k2, fun hf => k3 ?_⟩
  refine mono_thin hz hu hg hn (good_weak hg' hn') hn' (by linarith) h1 le_rfl le_rfl le_rfl ?_ h5
    hf
  rintro ⟨x1, x2, x3, x4⟩
  refine h4 ⟨x1, x2, ?_, by simpa using x4⟩
  rw [hu.h1, hu.h3, hu.h0, thin_pt hz.ax] at x3
  exact x3

theorem obst_iff {s : ℝ} (h : FiveState z o u v a b c e) (h0 : 0 ≤ s) (h1 : s ≤ a) :
    Obstacle squareVocab z 0 (fivePt o u v s (-1)) ↔ 2 - c + s - e * (s + c) = 0 := by
  have hp : fivePt o u v s (-1) ∈ pathway z 0 := (path_zero h _).2 ⟨s, h0, h1, rfl⟩
  obtain ⟨hz, hg, hn, -⟩ := h
  obtain ⟨t0, t1, -⟩ := down_turns hg hn h1
  obtain ⟨κ, N, hN, hκ, -, ho, -⟩ := ax_form hz.ax
  have hκ0 : κ ≠ 0 := by rintro rfl; rw [abs_zero] at hκ; exact hN.ne hκ
  change BlockedAt _ _ _ ∨ HinderedAt _ _ _ ↔ _
  constructor
  · intro hob
    obtain ⟨j, k, h1, h2, h3, h4⟩ : ∃ j k : Fin 4, j ≠ k ∧ j ≠ 0 ∧ k ≠ 0 ∧
        orient (z j) (fivePt o u v s (-1)) (z k) = 0 := by
      rcases hob with ⟨-, j, k, h1, h2, h3, m, n, -, -, hmn, h4⟩ | ⟨-, j, k, h1, h2, h3, h4, -⟩
      · refine ⟨j, k, h1, h2, h3, ?_⟩
        have := five_orient_mix (z j) (z k) (z j) (z k) hmn
        rw [h4, orient_left, orient_right] at this
        rw [orient_swap23, this]; ring
      · exact ⟨j, k, h1, h2, h3, h4⟩
    rcases fin_ne0 h2 with rfl | rfl | rfl <;> rcases fin_ne0 h3 with rfl | rfl | rfl <;>
      first
      | exact absurd rfl h1
      | (simp only [hz.h1, hz.h2, hz.h3, ho] at h4
         have := (mul_eq_zero.1 h4).resolve_left hκ0
         linarith)
  · intro hK
    have hcol : Parallel (fivePt o u v s (-1) - z 2) (z 3 - z 2) := by
      change orient (z 2) (fivePt o u v s (-1)) (z 3) = 0
      rw [hz.h2, hz.h3, ho, mul_eq_zero]; right; linarith
    by_cases hm : fivePt o u v s (-1) ∈ segment ℝ (z 2) (z 3)
    · exact Or.inl ⟨hp, 2, 3, by decide, by decide, by decide, hm⟩
    · exact Or.inr ⟨hp, 2, 3, by decide, by decide, by decide, hcol, hm⟩

/-- The class at the first line that robot `0` meets when robot `3` is finished. -/
private theorem line_class (h : FiveState z o u v a b c 0) (h1 : c - 2 ≤ a) :
    classOf (Function.update z 0 (fivePt o u v (c - 2) (-1))) ≤ 3 := by
  obtain ⟨hz, hg, hn, -⟩ := h
  exact class_le (sc_line (sc_up hz (c - 2)) (down_turns hg hn h1).2.1.ne' (by ring) le_rfl
    zero_le_one)

/-- Every waypoint of robot `0` is a reachable endpoint. -/
private theorem rule_go (h : FiveState z o u v a b c e) {w : P}
    (hw : ScissorsRule squareVocab z 0 w) :
    ∃ t, 0 ≤ t ∧ t ≤ a ∧ w = fivePt o u v t (-1) ∧ FiveGo a b c e t := by
  obtain ⟨⟨x0, x1, x2, x3⟩, ⟨f0, f1, f2, f3⟩, t0, -, -⟩ := st_facts h
  have hcl := (st_class h).1
  have hz := h.1
  have hg := h.2.1
  obtain ⟨ha, hb, hc, he⟩ := h.2.2.1
  obtain ⟨g1, g2⟩ := good_ext h.2.1 h.2.2.1
  have hbe := h.2.2.2.2.1
  have hu0 := hz.ax.1
  have stay : ∀ w, w = z 0 → ∃ t, 0 ≤ t ∧ t ≤ a ∧ w = fivePt o u v t (-1) ∧ FiveGo a b c e t :=
    fun w hw => ⟨a, ha, le_rfl, hw.trans hz.h0, Or.inl rfl⟩
  have targ : ∀ w, w = vertexTarget z 0 → FiveGo a b c e 0 →
      ∃ t, 0 ≤ t ∧ t ≤ a ∧ w = fivePt o u v t (-1) ∧ FiveGo a b c e t :=
    fun w hw hgo => ⟨0, le_rfl, ha, hw.trans t0, hgo⟩
  rcases hw with ⟨hE, ⟨h1, h2⟩ | ⟨-, h2⟩⟩ | ⟨-, hF, ⟨h1, h2⟩ | ⟨-, h2⟩⟩ |
    ⟨-, -, ⟨h1, h2⟩ | ⟨-, h2⟩ | ⟨h1, j, h3, h4, h5, h6⟩⟩
  · refine targ _ h2 (Or.inr (Or.inl ?_))
    refine ⟨?_, ?_, ?_⟩ <;> by_contra hh <;> push Not at hh
    · exact absurd (hE.unique h1 (show 1 ≤ excess z 1 by rwa [x1])) (by decide)
    · exact absurd (hE.unique h1 (show 1 ≤ excess z 2 by rwa [x2])) (by decide)
    · exact absurd (hE.unique h1 (show 1 ≤ excess z 3 by rwa [x3])) (by decide)
  · exact stay _ h2
  · refine targ _ h2 ?_
    rw [x0] at h1
    have b1 : b < 1 := by by_contra hh; exact g1 ⟨h1, not_lt.1 hh⟩
    have b0 : b = 0 := f1.1 (hF 1 (by rwa [x1]))
    by_cases c1 : c < 1
    · by_cases e1 : e < 1
      · exact Or.inr (Or.inl ⟨b1, c1, e1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨f2.1 (hF 2 (by rwa [x2])), Or.inl b0⟩))
    · have e1 : e < 1 := by by_contra hh; exact g2 ⟨not_lt.1 c1, not_lt.1 hh⟩
      have e0 : e = 0 := f3.1 (hF 3 (by rwa [x3]))
      linarith
  · exact stay _ h2
  · have q1 := h1 1; have q2 := h1 2; have q3 := h1 3
    rw [x1] at q1; rw [x2] at q2; rw [x3] at q3
    exact targ _ h2 (Or.inr (Or.inl ⟨q1, q2, q3⟩))
  · exact stay _ h2
  · rw [x0] at h1
    rcases fin_ne0 h3 with rfl | rfl | rfl
    · have q2 := h5 2 (by decide) (by decide)
      have q3 := h5 3 (by decide) (by decide)
      rw [x2] at q2; rw [x3] at q3
      exact absurd ⟨q2, q3⟩ g2
    · have q1 := h5 1 (by decide) (by decide)
      have q3 := h5 3 (by decide) (by decide)
      rw [x1] at q1; rw [x3] at q3; rw [x2] at h4
      rcases h6 with ⟨-, h6⟩ | ⟨h6, -⟩
      swap; · exact absurd rfl h6
      have hH : ∀ s, squareVocab.hex (z (0 + 1)) (z (0 + 3)) (fivePt o u v s (-1)) ↔
          FiveHex b e s := by
        intro s
        change InThin (z 1) (z 3) _ ↔ _
        rw [hz.h1, hz.h3, thin_pt hz.ax]; rfl
      rcases h6 with ⟨-, hw, h7, -⟩ | ⟨h6, h7, h8⟩ | ⟨-, -, h7⟩
      · obtain ⟨t, k1, k2, rfl⟩ := (path_zero h w).1 hw
        refine ⟨t, k1, k2, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h4, q1, q3, Or.inr ?_⟩)))⟩
        intro s s1 s2 hs
        refine h7 (fivePt o u v s (-1)) ?_ (fun hh => s1.ne' (fivePt_inj hu0 hh)) ((hH s).2 hs)
        rw [hz.h0, seg_x k2]
        exact ⟨s, s1.le, s2, rfl⟩
      · obtain ⟨t, k1, k2, rfl⟩ := (path_zero h w).1 h8.1
        rw [hz.h0, hH] at h6
        exact ⟨t, k1, k2, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h4, q1, q3,
          Or.inl ⟨f2.1 h7, h6⟩⟩)))⟩
      · exact stay _ h7
    · have q1 := h5 1 (by decide) (by decide)
      have q2 := h5 2 (by decide) (by decide)
      rw [x1] at q1; rw [x2] at q2; rw [x3] at h4
      have hK := hg.2.2.2
      have he1 : 0 < 1 - e := by linarith
      -- the meeting point of the pathway with the line of `2` and `3`
      have star : 2 ≤ c * (1 + e) → ∃ s, 0 ≤ s ∧ s ≤ a ∧ s * (1 - e) = c * (1 + e) - 2 := by
        intro hh
        refine ⟨(c * (1 + e) - 2) / (1 - e), div_nonneg (by linarith) he1.le, ?_,
          div_mul_cancel₀ _ he1.ne'⟩
        rw [div_le_iff₀ he1]; linarith
      rcases h6 with ⟨h6, -⟩ | ⟨-, ⟨h7, h8, h9, -⟩ | ⟨h7, h8, h9⟩ | ⟨h7, p, h8, h9, h10⟩⟩
      · exact absurd h6 (by decide)
      · obtain rfl := f3.1 h7
        obtain ⟨t, k1, k2, rfl⟩ := (path_zero h w).1 h8
        refine ⟨t, k1, k2, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h4, q1, q2, fun _ => ?_,
          fun h => absurd h (lt_irrefl _)⟩)))⟩
        by_contra hh
        push Not at hh
        have k3 : c - 2 ≤ a := by linarith
        have := h9 (fivePt o u v (c - 2) (-1)) (by
          rw [hz.h0, seg_x k2]; exact ⟨_, hh.le, k3, rfl⟩) (fun hh' => hh.ne' (fivePt_inj hu0 hh'))
        change classOf _ = classOf z at this
        have k4 := line_class h k3
        omega
      · refine targ _ h9 (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h4, q1, q2,
          fun h => absurd (f3.2 h) h7, fun _ => Or.inl ?_⟩))))
        by_contra hh
        obtain ⟨s, s1, s2, s3⟩ := star (not_lt.1 hh)
        exact h8 _ ((obst_iff h s1 s2).2 (by linarith))
      · have hpp : p ∈ pathway z 0 := by
          rcases h8 with h8 | h8
          · exact h8.1
          · exact h8.1
        obtain ⟨t, k1, k2, rfl⟩ := (path_zero h p).1 hpp
        refine ⟨(a + t) / 2, by linarith, by linarith, ?_, Or.inr (Or.inr (Or.inr (Or.inl
          ⟨h1, h4, q1, q2, fun h => absurd (f3.2 h) h7, fun _ => ?_⟩)))⟩
        · rw [h10, hz.h0, mid_x]
        · by_contra hh
          push Not at hh
          obtain ⟨s, s1, s2, s3⟩ := star hh.1
          have := h9 _ ((obst_iff h s1 s2).2 (by linarith))
          rw [hz.h0, dist_x, dist_x, abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)] at this
          have hst : s ≤ t := by
            have := le_of_mul_le_mul_right this (norm_pos_iff.2 hu0)
            linarith
          have := mul_le_mul_of_nonneg_right hst he1.le
          linarith [hh.2]

theorem held_go (h : FiveState z o u v a b c e) {p : P} (hp : Held squareVocab z 0 p) :
    ∃ r, 0 ≤ r ∧ r ≤ a ∧ p = fivePt o u v r (-1) ∧ FiveGo a b c e r := by
  obtain ⟨hcl, hl⟩ := st_class h
  rcases (held_five_iff hl hcl 0 p).1 hp with ⟨w, h1, h2⟩ | ⟨h1, j, h2, h3, -⟩
  · obtain ⟨t, t1, t2, rfl, t3⟩ := rule_go h h1
    rw [h.1.h0, seg_x t2] at h2
    obtain ⟨r, r1, r2, rfl⟩ := h2
    exact ⟨r, t1.trans r1, r2, rfl, go_up t3 r1 r2⟩
  · obtain ⟨r, r1, r2, rfl⟩ := (path_zero h p).1 h1
    obtain ⟨-, ⟨f0, f1, f2, f3⟩, -⟩ := st_facts h
    have hbe := h.2.2.2.2.1
    refine ⟨r, r1, r2, rfl, Or.inr (Or.inr (Or.inl ?_))⟩
    rcases fin_ne0 h2 with rfl | rfl | rfl
    · exact ⟨f2.1 (h3 2 (by decide) (by decide)), Or.inr (f3.1 (h3 3 (by decide) (by decide)))⟩
    · have := f1.1 (h3 1 (by decide) (by decide))
      have := f3.1 (h3 3 (by decide) (by decide))
      linarith
    · exact ⟨f2.1 (h3 2 (by decide) (by decide)), Or.inl (f1.1 (h3 1 (by decide) (by decide)))⟩

end Rule

/-! ## Every reachable endpoint is held -/

section Back

variable {z z' : Config 4} {o u v : P} {a b c e a' b' c' e' : ℝ}

private theorem box_good (hg : FiveGood a b c e) (hn : FiveNn a b c e)
    (hn' : FiveNn a' b' c' e') (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' = 0) (he : e' ≤ e)
    (hc0 : c = 0) (h1 : b = 0 ∨ e = 0) : FiveGood a' b' c' e' := by
  obtain ⟨g0, g1, g2, g3⟩ := hg
  obtain ⟨n0, n1, n2, n3⟩ := hn
  obtain ⟨m0, m1, m2, m3⟩ := hn'
  subst hc hc0
  rcases h1 with rfl | rfl
  · obtain rfl : b' = 0 := le_antisymm hb m1
    have k1 : a' * e' ≤ a * e := mul_le_mul ha he m3 n0
    have k2 : (a' - 1) * e' < 2 := by
      by_cases h : a' ≤ 1
      · linarith [mul_nonneg (sub_nonneg.2 h) m3]
      · have : (a' - 1) * e' ≤ (a - 1) * e :=
          mul_le_mul (by linarith) he m3 (by linarith [not_le.1 h])
        linarith
    have k3 : a' * (e' - 1) < 2 := by
      by_cases h : e' ≤ 1
      · linarith [mul_nonneg (sub_nonneg.2 h) m0]
      · have : a' * (e' - 1) ≤ a * (e - 1) :=
          mul_le_mul ha (by linarith) (by linarith [not_le.1 h]) n0
        linarith
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · obtain rfl : e' = 0 := le_antisymm he m3
    have k1 : a' * b' ≤ a * b := mul_le_mul ha hb m1 n0
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem box_class (h : FiveState z o u v a b c e) (hz' : FiveSc z' o u v a' b' c' e')
    (hn' : FiveNn a' b' c' e') (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' = 0) (he : e' ≤ e)
    (hc0 : c = 0) (h1 : b = 0 ∨ e = 0) (hs : a' + b' + c' + e' ≠ 0) : 4 ≤ classOf z' := by
  obtain ⟨hz, hg, hn, -, -, h2⟩ := h
  have hg' := box_good hg hn hn' ha hb hc he hc0 h1
  refine sc_ge_four hz' hg' hn' hs fun hf => h2 ?_
  refine mono_thin hz hz' hg hn (good_weak hg' hn') hn' hs ha hb (by rw [hc, hc0]) he ?_ ?_ hf
  · rintro ⟨x1, x2, -⟩
    rcases h1 with h1 | h1 <;> linarith
  · rintro ⟨-, x2⟩; linarith

private theorem sweep_zero (h : FiveState z o u v a b c e) (hc : c = 0) (h1 : b = 0 ∨ e = 0)
    {r : ℝ} (hr : 0 ≤ r) (hra : r ≤ a) : SweepCarry squareVocab z 0 (fivePt o u v r (-1)) := by
  obtain ⟨-, ⟨f0, f1, f2, f3⟩, t0, t1, t3⟩ := st_facts h
  obtain ⟨ha, hb, -, he⟩ := h.2.2.1
  have hz := h.1
  have hcl := (st_class h).1
  have c5 : squareVocab.cls z = 4 → (1 : Fin 4) = 0 + 2 := fun h =>
    absurd (hcl.symm.trans h) (by norm_num)
  have c5' : squareVocab.cls z = 4 → (3 : Fin 4) = 0 + 2 := fun h =>
    absurd (hcl.symm.trans h) (by norm_num)
  refine ⟨(path_zero h _).2 ⟨r, hr, hra, rfl⟩, ?_⟩
  rcases h1 with h1 | h1
  · refine ⟨3, by decide, ?_, c5', ?_⟩
    · intro k k1 k2
      rcases fin_ne0 k1 with rfl | rfl | rfl
      · exact f1.2 h1
      · exact f2.2 hc
      · exact absurd rfl k2
    · intro q hq p hp
      rw [hz.h0, seg_x hra] at hq
      obtain ⟨s, s1, s2, rfl⟩ := hq
      unfold pathway at hp
      rw [t3, hz.h3, pt_flip, pt_flip o u v (-1) 0, seg_x he] at hp
      obtain ⟨t, k1, k2, rfl⟩ := hp
      rw [← pt_flip o u v (-1) t, t0, t3]
      have hz' : FiveSc (Function.update (Function.update z 0 (fivePt o u v s (-1))) 3
          (fivePt o u v (-1) t)) o u v s b c t :=
        ⟨hz.ax, by simp, by simp [hz.h1], by simp [hz.h2], by simp⟩
      by_cases hs : s + b + c + t = 0
      · right
        have : s = 0 := by linarith
        have : t = 0 := by linarith
        subst s t
        exact ⟨rfl, rfl⟩
      · exact Or.inl (box_class h hz' ⟨hr.trans s1, hb, hc.ge, k1⟩ s2 le_rfl hc k2
          hc (Or.inl h1) hs)
  · refine ⟨1, by decide, ?_, c5, ?_⟩
    · intro k k1 k2
      rcases fin_ne0 k1 with rfl | rfl | rfl
      · exact absurd rfl k2
      · exact f2.2 hc
      · exact f3.2 h1
    · intro q hq p hp
      rw [hz.h0, seg_x hra] at hq
      obtain ⟨s, s1, s2, rfl⟩ := hq
      unfold pathway at hp
      rw [t1, hz.h1, pt_flip, pt_flip o u v 1 0, segment_symm, seg_x (by linarith)] at hp
      obtain ⟨t, k1, k2, rfl⟩ := hp
      rw [← pt_flip o u v 1 t, t0, t1]
      have hz' : FiveSc (Function.update (Function.update z 0 (fivePt o u v s (-1))) 1
          (fivePt o u v 1 t)) o u v s (-t) c e :=
        ⟨hz.ax, by simp, by simp, by simp [hz.h2], by simp [hz.h3]⟩
      by_cases hs : s + -t + c + e = 0
      · right
        have : s = 0 := by linarith
        have : t = 0 := by linarith
        subst s t
        exact ⟨rfl, rfl⟩
      · exact Or.inl (box_class h hz' ⟨hr.trans s1, by linarith, hc.ge, he⟩ s2 (by linarith) hc
          le_rfl hc (Or.inr h1) hs)

theorem two_ext {i j : Fin 4} (hij : i ≠ j) (h1 : 1 ≤ excess z i) (h2 : 1 ≤ excess z j) :
    ¬ ∃! k, 1 ≤ excess z k := fun h => hij (h.unique h1 h2)

private theorem way_free (h : FiveState z o u v a b c e) (hb : b < 1) (hc : c < 1) (he : e < 1) :
    ScissorsRule squareVocab z 0 (vertexTarget z 0) := by
  obtain ⟨⟨x0, x1, x2, x3⟩, ⟨f0, f1, f2, f3⟩, -⟩ := st_facts h
  obtain ⟨-, -, -, h1, h2, -⟩ := h
  by_cases ha : 1 ≤ a
  · refine Or.inl ⟨⟨0, by change 1 ≤ excess z 0; rwa [x0], fun k hk => ?_⟩,
      Or.inl ⟨by rwa [x0], rfl⟩⟩
    by_contra k0
    change 1 ≤ excess z k at hk
    rcases fin_ne0 k0 with rfl | rfl | rfl <;> linarith
  · have hl : ∀ k, excess z k < 1 := by
      intro k
      fin_cases k
      · exact x0.trans_lt (not_le.1 ha)
      · exact x1.trans_lt hb
      · exact x2.trans_lt hc
      · exact x3.trans_lt he
    refine Or.inr (Or.inr ⟨fun ⟨k, hk, _⟩ => not_le.2 (hl k) hk, fun hF => ?_, Or.inl ⟨hl, rfl⟩⟩)
    have := f0.1 (hF 0 (hl 0))
    have := f2.1 (hF 2 (hl 2))
    linarith

private theorem way_mid (h : FiveState z o u v a b c e) (ha1 : a < 1) (he1 : e < 1) (hb1 : 1 ≤ b)
    (hc1 : 1 ≤ c) (hne : 0 < a + e) {r : ℝ} (hr : 0 ≤ r) (hra : r ≤ a) (h5 : e = 0 → c - 2 ≤ r)
    (h6 : 0 < e → c * (1 + e) < 2 ∨ a * (1 - e) + c * (1 + e) - 2 ≤ 2 * r * (1 - e)) :
    ∃ w, ScissorsRule squareVocab z 0 w ∧ fivePt o u v r (-1) ∈ segment ℝ (z 0) w := by
  obtain ⟨⟨x0, x1, x2, x3⟩, ⟨f0, f1, f2, f3⟩, t0, -⟩ := st_facts h
  have hz := h.1
  have hu0 := hz.ax.1
  have hcl := (st_class h).1
  obtain ⟨ha, hb, hc, he⟩ := h.2.2.1
  have rule : ∀ w, (AtTarget z 3 ∧ FirstChange squareVocab z 0 (vertexTarget z 0) w ∨
      ¬ AtTarget z 3 ∧ (∀ p, ¬ Obstacle squareVocab z 0 p) ∧ w = vertexTarget z 0 ∨
      ¬ AtTarget z 3 ∧ ∃ p, Obstacle squareVocab z 0 p ∧
        (∀ p', Obstacle squareVocab z 0 p' → dist (z 0) p ≤ dist (z 0) p') ∧
          w = midpoint ℝ (z 0) p) → ScissorsRule squareVocab z 0 w := by
    intro w hw
    refine Or.inr (Or.inr ⟨two_ext (i := 1) (j := 2) (by decide) (by rwa [x1]) (by rwa [x2]),
      fun hF => ?_, Or.inr (Or.inr ⟨by rwa [x0], 3, by decide, by rwa [x3], ?_, Or.inr
        ⟨by decide, hw⟩⟩)⟩)
    · have := f0.1 (hF 0 (by rwa [x0]))
      have := f3.1 (hF 3 (by rwa [x3]))
      linarith
    · intro k k1 k2
      rcases fin_ne0 k1 with rfl | rfl | rfl
      · rwa [x1]
      · rwa [x2]
      · exact absurd rfl k2
  have hob : ∀ p, Obstacle squareVocab z 0 p →
      ∃ s, 0 ≤ s ∧ s ≤ a ∧ p = fivePt o u v s (-1) ∧ 2 - c + s - e * (s + c) = 0 := by
    intro p hp
    have hpp : p ∈ pathway z 0 := by
      rcases hp with hp | hp
      · exact hp.1
      · exact hp.1
    obtain ⟨s, s1, s2, rfl⟩ := (path_zero h p).1 hpp
    exact ⟨s, s1, s2, rfl, (obst_iff h s1 s2).1 hp⟩
  have he1' : 0 < 1 - e := by linarith
  rcases he.eq_or_lt with rfl | he0
  · have hK := h.2.1.2.2.2
    obtain ⟨m, hm0, hmr, hmc, hm⟩ : ∃ m, 0 ≤ m ∧ m ≤ r ∧ c - 2 ≤ m ∧ (m = 0 ∨ m = c - 2) := by
      by_cases hh : c - 2 ≤ 0
      · exact ⟨0, le_rfl, hr, hh, Or.inl rfl⟩
      · exact ⟨c - 2, (not_le.1 hh).le, h5 rfl, le_rfl, Or.inr rfl⟩
    refine ⟨fivePt o u v m (-1), rule _ (Or.inl ⟨f3.2 rfl, ?_, ?_, ?_⟩), ?_⟩
    · rw [t0, hz.h0, seg_x ha]; exact ⟨m, hm0, hmr.trans hra, rfl⟩
    · intro q hq hne
      rw [hz.h0, seg_x (hmr.trans hra)] at hq
      obtain ⟨s, s1, s2, rfl⟩ := hq
      have s3 : m < s := lt_of_le_of_ne s1 fun h => hne (by rw [h])
      refine (st_class (st_down h (hm0.trans s1) s2 (by linarith) (by linarith) ?_ ?_)).1.trans
        hcl.symm
      · rintro ⟨-, hh, -⟩; linarith
      · rintro ⟨hh, -⟩; linarith
    · rcases hm with rfl | rfl
      · exact Or.inl t0.symm
      · right
        have := line_class h (hmr.trans hra)
        change classOf _ ≠ classOf z
        omega
    · rw [hz.h0, seg_x (hmr.trans hra)]; exact ⟨r, hmr, hra, rfl⟩
  · have n3 : ¬ AtTarget z 3 := fun h => he0.ne' (f3.1 h)
    by_cases hh : c * (1 + e) < 2
    · refine ⟨_, rule _ (Or.inr (Or.inl ⟨n3, fun p hp => ?_, rfl⟩)), ?_⟩
      · obtain ⟨s, s1, -, -, s4⟩ := hob p hp
        linarith [mul_nonneg s1 he1'.le]
      · rw [t0, hz.h0, seg_x ha]; exact ⟨r, hr, hra, rfl⟩
    · have h7 := (h6 he0).resolve_left hh
      push Not at hh
      obtain ⟨s, s0, s1, s2⟩ : ∃ s, 0 ≤ s ∧ s ≤ a ∧ s * (1 - e) = c * (1 + e) - 2 := by
        refine ⟨(c * (1 + e) - 2) / (1 - e), div_nonneg (by linarith) he1'.le, ?_,
          div_mul_cancel₀ _ he1'.ne'⟩
        rw [div_le_iff₀ he1']; linarith [h.2.1.2.2.2]
      refine ⟨_, rule _ (Or.inr (Or.inr ⟨n3, fivePt o u v s (-1),
        (obst_iff h s0 s1).2 (by linarith), ?_, rfl⟩)), ?_⟩
      · intro p hp
        obtain ⟨t, -, -, rfl, t4⟩ := hob p hp
        have : t = s := by
          apply mul_right_cancel₀ he1'.ne'
          linarith
        rw [this]
      · have : midpoint ℝ (z 0) (fivePt o u v s (-1)) = fivePt o u v ((a + s) / 2) (-1) := by
          rw [hz.h0, mid_x]
        rw [this, hz.h0, seg_x (by linarith)]
        refine ⟨r, ?_, hra, rfl⟩
        apply le_of_mul_le_mul_right _ he1'
        linarith

private theorem way_hex (h : FiveState z o u v a b c e) (ha1 : a < 1) (hc1 : c < 1) (hb1 : 1 ≤ b)
    (he1 : 1 ≤ e) {r : ℝ} (hr : 0 ≤ r) (hra : r ≤ a)
    (h5 : c = 0 ∧ FiveHex b e a ∨ ∀ s, r < s → s ≤ a → ¬ FiveHex b e s) :
    ∃ w, ScissorsRule squareVocab z 0 w ∧ fivePt o u v r (-1) ∈ segment ℝ (z 0) w := by
  obtain ⟨⟨x0, x1, x2, x3⟩, ⟨f0, f1, f2, f3⟩, t0, -⟩ := st_facts h
  have hz := h.1
  have hu0 := hz.ax.1
  have hcl := (st_class h).1
  obtain ⟨ha, hb, hc, he⟩ := h.2.2.1
  have hac := h.2.2.2.1
  have rule : ∀ w, HexPair squareVocab z 0 2 (0 + 1) (0 + 3) w →
      ScissorsRule squareVocab z 0 w := by
    intro w hw
    refine Or.inr (Or.inr ⟨two_ext (i := 1) (j := 3) (by decide) (by rwa [x1]) (by rwa [x3]),
      fun hF => ?_, Or.inr (Or.inr ⟨by rwa [x0], 2, by decide, by rwa [x2], ?_, Or.inl
        ⟨rfl, hw⟩⟩)⟩)
    · have := f0.1 (hF 0 (by rwa [x0]))
      have := f2.1 (hF 2 (by rwa [x2]))
      linarith
    · intro k k1 k2
      rcases fin_ne0 k1 with rfl | rfl | rfl
      · rwa [x1]
      · exact absurd rfl k2
      · rwa [x3]
  have hH : ∀ s, squareVocab.hex (z (0 + 1)) (z (0 + 3)) (fivePt o u v s (-1)) ↔
      FiveHex b e s := by
    intro s
    change InThin (z 1) (z 3) _ ↔ _
    rw [hz.h1, hz.h3, thin_pt hz.ax]; rfl
  by_cases hHa : FiveHex b e a
  · by_cases hc0 : c = 0
    · refine ⟨vertexTarget z 0, rule _ (Or.inr (Or.inl ⟨by rw [hz.h0, hH]; exact hHa, f2.2 hc0,
        right_mem_segment ℝ _ _, ?_, Or.inl rfl⟩)), ?_⟩
      · intro q hq hne
        rw [t0, hz.h0, seg_x ha] at hq
        obtain ⟨s, s1, s2, rfl⟩ := hq
        have s3 : 0 < s := lt_of_le_of_ne s1 fun h => hne (by rw [← h, t0])
        have hK := h.2.1.2.2.2
        refine (st_class (st_down h s1 s2 ?_ (by linarith) ?_ ?_)).1.trans hcl.symm
        · linarith [mul_nonneg (sub_nonneg.2 s2) (sub_nonneg.2 he1)]
        · rintro ⟨-, -, -, h2⟩
          refine h.2.2.2.2.2 (fits_diag hz h.2.1 ?_ h2)
          rw [hz.h0]; exact (hH a).2 hHa
        · rintro ⟨hh, -⟩; linarith
      · rw [t0, hz.h0, seg_x ha]; exact ⟨r, hr, hra, rfl⟩
    · refine ⟨z 0, rule _ (Or.inr (Or.inr ⟨by rw [hz.h0, hH]; exact hHa, fun h => hc0 (f2.1 h),
        rfl⟩)), ?_⟩
      have hra' : r = a := by
        by_contra hh
        rcases h5 with h5 | h5
        · exact hc0 h5.1
        · exact h5 a (lt_of_le_of_ne hra hh) le_rfl hHa
      rw [hra', ← hz.h0]; exact left_mem_segment ℝ _ _
  · have h5' : ∀ s, r < s → s ≤ a → ¬ FiveHex b e s := h5.resolve_left fun h => hHa h.2
    obtain ⟨t, k1, k2, k3, k4⟩ := first_down (hex_closed b e) ha
    have ktr : t ≤ r := by
      by_contra hh
      rcases k4 with k4 | k4
      · linarith
      · exact h5' t (not_le.1 hh) k2 k4
    refine ⟨fivePt o u v t (-1), rule _ (Or.inl ⟨by rw [hz.h0, hH]; exact hHa, ?_, ?_, ?_⟩), ?_⟩
    · rw [t0, hz.h0, seg_x ha]; exact ⟨t, k1, k2, rfl⟩
    · intro q hq hne
      rw [hz.h0, seg_x k2] at hq
      obtain ⟨s, s1, s2, rfl⟩ := hq
      rw [hH]
      exact k3 s (lt_of_le_of_ne s1 fun h => hne (by rw [h])) s2
    · rw [hH, t0]
      exact k4.imp (fun h => by rw [h]) id
    · rw [hz.h0, seg_x k2]; exact ⟨r, ktr, hra, rfl⟩

/-- Robot `0` has a waypoint in every Scissors configuration. -/
private theorem way_some (h : FiveState z o u v a b c e) : ∃ w, ScissorsRule squareVocab z 0 w := by
  obtain ⟨⟨x0, x1, x2, x3⟩, ⟨f0, f1, f2, f3⟩, t0, -⟩ := st_facts h
  obtain ⟨ha, hb, hc, he⟩ := h.2.2.1
  by_cases hE : ∃! k, 1 ≤ excess z k
  · by_cases h1 : 1 ≤ excess z 0
    · exact ⟨_, Or.inl ⟨hE, Or.inl ⟨h1, rfl⟩⟩⟩
    · exact ⟨_, Or.inl ⟨hE, Or.inr ⟨not_le.1 h1, rfl⟩⟩⟩
  by_cases hF : ∀ k, excess z k < 1 → AtTarget z k
  · by_cases h1 : 1 ≤ excess z 0
    · exact ⟨_, Or.inr (Or.inl ⟨hE, hF, Or.inl ⟨h1, rfl⟩⟩)⟩
    · exact ⟨_, Or.inr (Or.inl ⟨hE, hF, Or.inr ⟨not_le.1 h1, rfl⟩⟩)⟩
  by_cases ha1 : 1 ≤ a
  · exact ⟨_, Or.inr (Or.inr ⟨hE, hF, Or.inr (Or.inl ⟨by rwa [x0], rfl⟩)⟩)⟩
  have ha1' := not_le.1 ha1
  have g2 := (good_ext h.2.1 h.2.2.1).2
  -- a single external robot is impossible here
  have uniq : ∀ j : Fin 4, 1 ≤ excess z j → (∀ k, 1 ≤ excess z k → k = j) → False :=
    fun j h1 h2 => hE ⟨j, h1, h2⟩
  by_cases hb1 : 1 ≤ b
  · by_cases hc1 : 1 ≤ c
    · have he1 : e < 1 := by by_contra hh; exact g2 ⟨hc1, not_lt.1 hh⟩
      have hne : 0 < a + e := by
        by_contra hh
        refine hF fun k hk => ?_
        have : a = 0 := by linarith
        have : e = 0 := by linarith
        fin_cases k
        · exact f0.2 ‹_›
        · exact absurd (x1 ▸ hk) (not_lt.2 hb1)
        · exact absurd (x2 ▸ hk) (not_lt.2 hc1)
        · exact f3.2 ‹_›
      have hK := h.2.1.2.2.2
      obtain ⟨w, hw, -⟩ := way_mid h ha1' he1 hb1 hc1 hne ha le_rfl
        (fun h => by rw [h] at hK; linarith) (fun _ => Or.inr (by linarith))
      exact ⟨w, hw⟩
    · by_cases he1 : 1 ≤ e
      · obtain ⟨w, hw, -⟩ := way_hex h ha1' (not_le.1 hc1) hb1 he1 ha le_rfl
          (Or.inr fun s h1 h2 => absurd h1 (not_lt.2 h2))
        exact ⟨w, hw⟩
      · exfalso
        refine uniq 1 (by rwa [x1]) fun k hk => ?_
        by_contra k0
        have : k = 0 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl | rfl <;> linarith [not_le.1 hc1, not_le.1 he1]
  · by_cases hc1 : 1 ≤ c
    · exfalso
      have he1 : e < 1 := by by_contra hh; exact g2 ⟨hc1, not_lt.1 hh⟩
      refine uniq 2 (by rwa [x2]) fun k hk => ?_
      by_contra k0
      have : k = 0 ∨ k = 1 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl <;> linarith [not_le.1 hb1]
    · by_cases he1 : 1 ≤ e
      · exfalso
        refine uniq 3 (by rwa [x3]) fun k hk => ?_
        by_contra k0
        have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases this with rfl | rfl | rfl <;> linarith [not_le.1 hb1, not_le.1 hc1]
      · exact ⟨_, way_free h (not_le.1 hb1) (not_le.1 hc1) (not_le.1 he1)⟩

private theorem go_held (h : FiveState z o u v a b c e) {r : ℝ} (hr : 0 ≤ r) (hra : r ≤ a)
    (hgo : FiveGo a b c e r) : Held squareVocab z 0 (fivePt o u v r (-1)) := by
  obtain ⟨hcl, hl⟩ := st_class h
  have hz := h.1
  have ha := h.2.2.1.1
  rw [held_five_iff hl hcl]
  have null : r = a → ∃ w, ScissorsRule squareVocab z 0 w ∧
      fivePt o u v r (-1) ∈ segment ℝ (z 0) w := by
    rintro rfl
    obtain ⟨w, hw⟩ := way_some h
    exact ⟨w, hw, by rw [← hz.h0]; exact left_mem_segment ℝ _ _⟩
  rcases hgo with hgo | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨x1, x2, x3, x4, x5, x6⟩ | ⟨x1, x2, x3, x4, x5⟩
  · exact Or.inl (null hgo)
  · refine Or.inl ⟨_, way_free h h1 h2 h3, ?_⟩
    rw [(st_facts h).2.2.1, hz.h0, seg_x ha]; exact ⟨r, hr, hra, rfl⟩
  · exact Or.inr (sweep_zero h h1 h2 hr hra)
  · by_cases hne : 0 < a + e
    · exact Or.inl (way_mid h x1 x2 x3 x4 hne hr hra x5 x6)
    · have := h.2.2.1.2.2.2
      exact Or.inl (null (by linarith))
  · exact Or.inl (way_hex h x1 x2 x3 x4 hr hra x5)

end Back

/-! ## One diagonal finished: class 4 -/

section Four

variable {z : Config 4} {o u v : P} {b e : ℝ}

private theorem seg_y {r r' : ℝ} {p : P} (h : r' ≤ r) :
    p ∈ segment ℝ (fivePt o u v 1 (-r)) (fivePt o u v 1 (-r')) ↔
      ∃ s, r' ≤ s ∧ s ≤ r ∧ p = fivePt o u v 1 (-s) := by
  rw [pt_flip, pt_flip o u v 1 (-r'), segment_symm, seg_x (by linarith)]
  constructor
  · rintro ⟨s, s1, s2, rfl⟩
    exact ⟨-s, by linarith, by linarith, by rw [neg_neg, ← pt_flip]⟩
  · rintro ⟨s, s1, s2, rfl⟩
    exact ⟨-s, by linarith, by linarith, by rw [← pt_flip]⟩

private theorem four_good (h1 : e - b < 2) (h2 : b - e < 2) : FiveGood 0 b 0 e :=
  ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Coordinates in class 4 with robots `0` and `2` finished. -/
def FiveFour (z : Config 4) (o u v : P) (b e : ℝ) : Prop :=
  FiveSc z o u v 0 b 0 e ∧ FiveGood 0 b 0 e ∧ FiveNn 0 b 0 e ∧ 0 < b + e ∧ ¬ FitsClass 2 z

private theorem four_class (h : FiveFour z o u v b e) : classOf z = 4 ∧ LabelledClass 4 z :=
  sc_four h.1 h.2.1 h.2.2.1 (by linarith [h.2.2.2.1]) (Or.inl ⟨rfl, rfl⟩) h.2.2.2.2

private theorem four_dist (h : FiveFour z o u v b e) : dist (z 0) (z 2) < dist (z 1) (z 3) := by
  obtain ⟨hz, -, -, h1, -⟩ := h
  obtain ⟨κ, N, hN, -, -, -, hd⟩ := ax_form hz.ax
  have key : ∀ p q : P, dist p q ^ 2 = sqDot (q - p) (q - p) := by
    intro p q
    rw [dist_comm, dist_eq_norm, sqDot, real_inner_self_eq_norm_sq]
  apply lt_of_pow_lt_pow_left₀ 2 dist_nonneg
  rw [key, key, hz.h0, hz.h1, hz.h2, hz.h3, hd, hd]
  apply mul_lt_mul_of_pos_left _ hN
  nlinarith [mul_pos h1 h1]

private theorem four_way (h : FiveFour z o u v b e) (i : Fin 4) (w : P)
    (hw : PinwheelRule squareVocab z i w) : Way squareVocab z i w := by
  obtain ⟨hcl, hl⟩ := four_class h
  refine Or.inr ⟨fun h => absurd (hcl.symm.trans h) (by norm_num), Equiv.refl _, ?_⟩
  change LabelledClass (classOf z) _ ∧ LabelledRule _ (classOf z) _ _ _
  rw [hcl]
  exact ⟨hl, hw⟩

private theorem four_at (h : FiveFour z o u v b e) : AtTarget z 0 ∧ AtTarget z 2 := by
  obtain ⟨hz, hg, -, h1, -⟩ := h
  obtain ⟨f0, -, f2, -⟩ := sc_at hz hg (by linarith)
  exact ⟨f0.2 rfl, f2.2 rfl⟩

private theorem four_stay (h : FiveFour z o u v b e) {i : Fin 4} (hi : i = 0 ∨ i = 2) :
    Held squareVocab z i (z i) := by
  obtain ⟨h0, h2⟩ := four_at h
  refine Or.inl ⟨z i, four_way h i _ ⟨four_dist h, Or.inl ⟨h0, h2, Or.inl ⟨?_, rfl⟩⟩⟩,
    left_mem_segment ℝ _ _⟩
  exact hi.imp id Or.inl

private theorem four_up (h : FiveFour z o u v b e) (s : ℝ) :
    FiveSc (Function.update z 1 (fivePt o u v 1 (-s))) o u v 0 s 0 e :=
  ⟨h.1.ax, by simp [h.1.h0], by simp, by simp [h.1.h2], by simp [h.1.h3]⟩

/-- Only the main diagonal `1 3` can carry a hexagon. -/
private theorem four_thin {s t : ℝ} (hz : FiveSc z o u v 0 s 0 t) (hg : FiveGood 0 s 0 t)
    (hn : FiveNn 0 s 0 t) (hs : 0 + s + 0 + t ≠ 0) (hf : FitsClass 2 z) :
    1 ≤ s ∧ 1 ≤ t ∧ InThin (z 1) (z 3) (z 0) ∧ InThin (z 1) (z 3) (z 2) := by
  rcases thin_cases hz (good_weak hg hn) hn hs hf with k | ⟨k, -⟩ | ⟨-, k, -⟩ | ⟨k, -⟩
  · exact k
  all_goals exact absurd k (by norm_num)

private theorem four_change (h : FiveFour z o u v b e) (he : 1 ≤ e) {m : ℝ} (hm0 : 0 ≤ m)
    (hmb : m ≤ b) (hme : e - 2 ≤ m) :
    ∃ w, FirstChange squareVocab z 1 (fivePt o u v 1 (-m)) w := by
  have hcl := (four_class h).1
  have hz := h.1
  have hup := four_up h
  obtain ⟨g0, g1, g2, g3⟩ := h.2.1
  have hC : IsClosed {s : ℝ | FiveThin 1 (-s) (-1) e 0 (-1) ∧ FiveThin 1 (-s) (-1) e 0 1} := by
    unfold FiveThin
    simp only [Set.ofPred_and]
    refine IsClosed.inter (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ ?_)))) (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ ?_)))) <;> apply isClosed_le <;> fun_prop
  obtain ⟨t, k1, k2, k3, k4⟩ := first_down hC hmb
  have hin : ∀ s, InThin (Function.update z 1 (fivePt o u v 1 (-s)) 1)
      (Function.update z 1 (fivePt o u v 1 (-s)) 3) (Function.update z 1 (fivePt o u v 1 (-s)) 0) ∧
      InThin (Function.update z 1 (fivePt o u v 1 (-s)) 1)
      (Function.update z 1 (fivePt o u v 1 (-s)) 3) (Function.update z 1 (fivePt o u v 1 (-s)) 2) ↔
      FiveThin 1 (-s) (-1) e 0 (-1) ∧ FiveThin 1 (-s) (-1) e 0 1 := by
    intro s
    rw [(hup s).h0, (hup s).h1, (hup s).h2, (hup s).h3, thin_pt hz.ax, thin_pt hz.ax, neg_zero]
  refine ⟨fivePt o u v 1 (-t), ?_, ?_, ?_⟩
  · rw [hz.h1, seg_y hmb]; exact ⟨t, k1, k2, rfl⟩
  · intro q hq hne
    rw [hz.h1, seg_y k2] at hq
    obtain ⟨s, s1, s2, rfl⟩ := hq
    have s3 : t < s := lt_of_le_of_ne s1 fun h => hne (by rw [h])
    have hg : FiveGood 0 s 0 e := four_good (by linarith) (by linarith)
    have hn : FiveNn 0 s 0 e := ⟨le_rfl, by linarith, le_rfl, by linarith⟩
    refine (four_class (b := s) (e := e) ⟨hup s, hg, hn, by linarith,
      fun hf => ?_⟩).1.trans hcl.symm
    exact k3 s s3 s2 ((hin s).1 (four_thin (hup s) hg hn (by linarith) hf).2.2)
  · rcases k4 with rfl | k4
    · exact Or.inl rfl
    · by_cases htm : t = m
      · exact Or.inl (by rw [htm])
      right
      have hg : FiveGood 0 t 0 e :=
        four_good (by linarith [lt_of_le_of_ne k1 (Ne.symm htm)]) (by linarith)
      have := class_le (fits_diag (hup t) hg ((hin t).2 k4).1 ((hin t).2 k4).2)
      change classOf _ ≠ classOf z
      omega

/-- Both unfinished robots external: robot `1` has a waypoint. -/
private theorem four_ext (h : FiveFour z o u v b e) (hb : 1 ≤ b) (he : 1 ≤ e) :
    Held squareVocab z 1 (z 1) := by
  classical
  obtain ⟨h0, h2⟩ := four_at h
  suffices ∃ w, PinwheelRule squareVocab z 1 w by
    obtain ⟨w, hw⟩ := this
    exact Or.inl ⟨w, four_way h 1 w hw, left_mem_segment ℝ _ _⟩
  by_cases hS : (1 : Fin 4) = 0 ∨ (1 : Fin 4) = 2 ∨ AtTarget z 1 ∨ ∃ m : Fin 4, (m = 0 ∨ m = 2) ∧
      squareVocab.hex (z 1) (z 3) (z m) ∧ dist (z 1) (z (m + 2)) ≤ dist (z 1) (z m)
  · exact ⟨_, four_dist h, Or.inl ⟨h0, h2, Or.inl ⟨hS, rfl⟩⟩⟩
  · suffices ∃ m, 0 ≤ m ∧ m ≤ b ∧ e - 2 ≤ m ∧ halfwayStop z 1 (1 + 2) = fivePt o u v 1 (-m) by
      obtain ⟨m, m1, m2, m3, m4⟩ := this
      obtain ⟨w, hw⟩ := four_change h he m1 m2 m3
      exact ⟨w, four_dist h, Or.inl ⟨h0, h2, Or.inr ⟨hS, by rw [m4]; exact hw⟩⟩⟩
    have hs : 0 + b + 0 + e ≠ 0 := by linarith
    obtain ⟨-, x1, -, x3⟩ := sc_excess h.1 h.2.1 h.2.2.1 hs
    obtain ⟨-, -, t1, -, -⟩ := sc_targets h.1 h.2.1 hs
    obtain ⟨g0, g1, g2, g3⟩ := h.2.1
    unfold halfwayStop
    rw [show (1 : Fin 4) + 2 = 3 from rfl, x1, x3]
    split_ifs with h3
    · refine ⟨(b + e - 2) / 2, by linarith, by linarith, by linarith, ?_⟩
      unfold slide
      rw [x1, t1, h.1.h1, show fivePt o u v 1 (-b) - fivePt o u v 1 0 = (-b) • v by
        unfold fivePt; module, smul_smul, show (b + e - 2) / 2 / b * -b = -((b + e - 2) / 2) by
        field_simp]
      unfold fivePt; module
    · exact ⟨0, le_rfl, by linarith, by linarith, by rw [t1, neg_zero]⟩

/-- Not both unfinished robots external: robot `1` may go anywhere on its pathway. -/
private theorem four_int (h : FiveFour z o u v b e) (hb : b < 2) (he : e < 2)
    (hbe : ¬ (1 ≤ b ∧ 1 ≤ e)) {r : ℝ} (hr : 0 ≤ r) (hrb : r ≤ b) :
    Held squareVocab z 1 (fivePt o u v 1 (-r)) := by
  obtain ⟨h0, h2⟩ := four_at h
  have hz := h.1
  have hs : 0 + b + 0 + e ≠ 0 := by linarith [h.2.2.2.1]
  obtain ⟨-, -, t1, -, t3⟩ := sc_targets hz h.2.1 hs
  have he0 := h.2.2.1.2.2.2
  refine Or.inr (Or.inr ⟨Or.inl (four_class h).1, Equiv.refl _, sc_label hz h.2.1 hs, ?_, 3,
    by decide, ?_, fun _ => rfl, ?_⟩)
  · change _ ∈ segment ℝ (z 1) (vertexTarget z 1)
    rw [hz.h1, t1, show fivePt o u v 1 0 = fivePt o u v 1 (-0) by rw [neg_zero],
      seg_y (hr.trans hrb)]
    exact ⟨r, hr, hrb, rfl⟩
  · intro k k1 k2
    have k1' : k ≠ 1 := k1
    have : k = 0 ∨ k = 2 := by omega
    rcases this with rfl | rfl
    · exact h0
    · exact h2
  · intro q hq p hp
    change q ∈ segment ℝ (z 1) _ at hq
    change p ∈ segment ℝ (z 3) (vertexTarget z 3) at hp
    change 4 ≤ classOf (Function.update (Function.update z 1 q) 3 p) ∨
      q = vertexTarget z 1 ∧ p = vertexTarget z 3
    rw [hz.h1, seg_y hrb] at hq
    obtain ⟨s, s1, s2, rfl⟩ := hq
    rw [t3, hz.h3, pt_flip, pt_flip o u v (-1) 0, seg_x he0] at hp
    obtain ⟨t, k1, k2, rfl⟩ := hp
    rw [← pt_flip o u v (-1) t, t1, t3]
    have hz' : FiveSc (Function.update (Function.update z 1 (fivePt o u v 1 (-s))) 3
        (fivePt o u v (-1) t)) o u v 0 s 0 t :=
      ⟨hz.ax, by simp [hz.h0], by simp, by simp [hz.h2], by simp⟩
    have hs0 := hr.trans s1
    by_cases hst : s + t = 0
    · right
      have : s = 0 := by linarith
      have : t = 0 := by linarith
      subst s t
      exact ⟨by rw [neg_zero], rfl⟩
    · left
      have hg' : FiveGood 0 s 0 t := four_good (by linarith) (by linarith)
      have hn' : FiveNn 0 s 0 t := ⟨le_rfl, hs0, le_rfl, k1⟩
      have hs' : 0 + s + 0 + t ≠ 0 := by simpa using hst
      refine sc_ge_four hz' hg' hn' hs' fun hf => ?_
      obtain ⟨y1, y2, -⟩ := four_thin hz' hg' hn' hs' hf
      exact hbe ⟨y1.trans s2, y2.trans k2⟩

private theorem four_r (h : FiveFour z o u v b e) : FiveFour (z ∘ fiveR) o (-u) (-v) e b :=
  ⟨sc_r h.1, good_r h.2.1, nn_r h.2.2.1, by linarith [h.2.2.2.1],
    fun hf => h.2.2.2.2 (fits_of_comp fiveR hf)⟩

end Four

/-! ## A held move of robot `0` -/

section Move

variable {z : Config 4} {o u v : P} {a b c e : ℝ}

/-- Reservations of the other robots, read in the relabelled coordinates. -/
private theorem others (h : FiveState z o u v a b c e) (p : P) :
    (Held squareVocab z 1 p → ∃ r, 0 ≤ r ∧ r ≤ b ∧ p = fivePt o (-v) (-u) r (-1) ∧
      FiveGo b a e c r) ∧
    (Held squareVocab z 2 p → ∃ r, 0 ≤ r ∧ r ≤ c ∧ p = fivePt o (-u) (-v) r (-1) ∧
      FiveGo c e a b r) ∧
    (Held squareVocab z 3 p → ∃ r, 0 ≤ r ∧ r ≤ e ∧ p = fivePt o (- -v) (- -u) r (-1) ∧
      FiveGo e c b a r) :=
  ⟨fun hp => held_go (st_s h) (held_perm' z fiveS 0 p hp),
    fun hp => held_go (st_r h) (held_perm' z fiveR 0 p hp),
    fun hp => held_go (st_r (st_s h))
      (held_perm' (z ∘ fiveS) fiveR 0 p (held_perm' z fiveS 2 p hp))⟩

private theorem null_held {x : Config 4} (hx : Function.Injective x)
    (h : classOf x = 2 ∨ classOf x = 3) (i : Fin 4) : Held squareVocab x i (x i) := by
  have : ∃ w, Way squareVocab x i w := by
    rcases h with h | h
    · exact (squareVocab_way_two x i hx h).1
    · exact (squareVocab_way_three x i hx h).1
  obtain ⟨w, hw⟩ := this
  exact Or.inl ⟨w, hw, left_mem_segment ℝ _ _⟩

private theorem st_inj (h : FiveState z o u v a b c e) : Function.Injective z := by
  obtain ⟨g1, g2⟩ := good_ext h.2.1 h.2.2.1
  exact sc_inj h.1 h.2.2.1 (fun h => g1 ⟨h.1.ge, h.2.ge⟩) (fun h => g2 ⟨h.1.ge, h.2.ge⟩)

private theorem move_zero (h : FiveState z o u v a b c e) {p q : P}
    (hp : Held squareVocab z 0 p) (hq : q ∈ segment ℝ (z 0) p) :
    Function.Injective (Function.update z 0 q) ∧ classOf (Function.update z 0 q) ≤ 5 ∧
      Held squareVocab (Function.update z 0 q) 0 p ∧
      ∀ i p', i ≠ 0 → Held squareVocab z i p' → Held squareVocab (Function.update z 0 q) i p' := by
  obtain ⟨r, hr, hra, rfl, hgo⟩ := held_go h hp
  have hz := h.1
  rw [hz.h0, seg_x hra] at hq
  obtain ⟨a', h1, h2, rfl⟩ := hq
  rcases h2.eq_or_lt with rfl | h2
  · rw [← hz.h0, Function.update_eq_self]
    exact ⟨st_inj h, (st_class h).1.le, hp, fun _ _ _ hp' => hp'⟩
  have hoth := others h
  obtain ⟨hg, hn, hac, hbe, hthin⟩ := h.2
  obtain ⟨g1, g2⟩ := good_ext hg hn
  have ha' := hr.trans h1
  have hz' := sc_up hz a'
  have hn' : FiveNn a' b c e := ⟨ha', hn.2⟩
  have hs' : a' + b + c + e ≠ 0 := by linarith [hn.2.2.1]
  have hinj : Function.Injective (Function.update z 0 (fivePt o u v a' (-1))) :=
    sc_inj hz' hn' (fun h => g1 ⟨h.1.symm.le.trans h2.le, h.2.ge⟩) (fun h => g2 ⟨h.1.ge, h.2.ge⟩)
  have rest : ∀ i, i ≠ 0 → Function.update z 0 (fivePt o u v a' (-1)) i = z i :=
    fun i hi => Function.update_of_ne hi _ _
  have hself : Function.update z 0 (fivePt o u v a' (-1)) 0 = fivePt o u v a' (-1) := by simp
  -- the null reservations
  have n1 : ∀ p', p' = fivePt o (-v) (-u) b (-1) → p' = z 1 := fun p' h => h.trans (sc_s hz).h0.symm
  have n2 : ∀ p', p' = fivePt o (-u) (-v) c (-1) → p' = z 2 := fun p' h => h.trans (sc_r hz).h0.symm
  have n3 : ∀ p', p' = fivePt o (- -v) (- -u) e (-1) → p' = z 3 :=
    fun p' h => h.trans (sc_r (sc_s hz)).h0.symm
  -- only null reservations are pending when the class becomes 2 or 3
  have low : (classOf (Function.update z 0 (fivePt o u v a' (-1))) = 2 ∨
      classOf (Function.update z 0 (fivePt o u v a' (-1))) = 3) → a' = r →
      (∀ r', FiveGo b a e c r' → r' = b) → (∀ r', 0 ≤ r' → r' ≤ c → FiveGo c e a b r' → r' = c) →
      (∀ r', 0 ≤ r' → r' ≤ e → FiveGo e c b a r' → r' = e) →
      Held squareVocab (Function.update z 0 (fivePt o u v a' (-1))) 0 (fivePt o u v r (-1)) ∧
      ∀ i p', i ≠ 0 → Held squareVocab z i p' →
        Held squareVocab (Function.update z 0 (fivePt o u v a' (-1))) i p' := by
    intro hc har m1 m2 m3
    have nul := null_held hinj hc
    refine ⟨by rw [← har]; have := nul 0; rwa [hself] at this, fun i p' hi hp' => ?_⟩
    have : p' = z i := by
      rcases fin_ne0 hi with rfl | rfl | rfl
      · obtain ⟨r', -, -, r3, r4⟩ := (hoth p').1 hp'
        exact n1 _ (by rw [r3, m1 r' r4])
      · obtain ⟨r', r1, r2, r3, r4⟩ := (hoth p').2.1 hp'
        exact n2 _ (by rw [r3, m2 r' r1 r2 r4])
      · obtain ⟨r', r1, r2, r3, r4⟩ := (hoth p').2.2 hp'
        exact n3 _ (by rw [r3, m3 r' r1 r2 r4])
    rw [this, ← rest i hi]
    exact nul i
  -- robots 1 and 3 when both are external
  have ext1 : 1 ≤ b → 1 ≤ e → ∀ r', FiveGo b a e c r' → r' = b := by
    intro hb he r' hr'
    rcases hr' with h | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    all_goals linarith
  have ext3 : 1 ≤ b → 1 ≤ e → ∀ r', FiveGo e c b a r' → r' = e := by
    intro hb he r' hr'
    rcases hr' with h | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    all_goals linarith
  obtain ⟨k0, k1, k2⟩ := down_turns hg hn h2.le
  rcases go_turn hg hn hr hgo h1 h2 with hK | ⟨hK, he0, har, hb1, hc1, ha1⟩
  swap
  · -- robot 3 on the segment between 2 and 0
    have hw : FiveWeak a' b c e := ⟨k0.le, k1.le, k2.le, hK.ge,
      fun h => g1 ⟨h.1.trans h2.le, h.2⟩, g2⟩
    have hf2 : ¬ FitsClass 2 (Function.update z 0 (fivePt o u v a' (-1))) := fun hf => hthin
      (mono_thin hz hz' hg hn hw hn' hs' h2.le le_rfl le_rfl le_rfl
        (fun h => by linarith [h.2.1]) (fun h => by linarith [h.1]) hf)
    have hc3 : classOf (Function.update z 0 (fivePt o u v a' (-1))) = 3 := by
      refine class_eq (by norm_num) (by norm_num)
        (sc_line hz' k1.ne' hK he0.ge (by linarith)) fun j j1 j2 => ?_
      interval_cases j
      · exact line_not_one hz' hs' k1.ne' hK he0.ge (by linarith)
      · exact hf2
    obtain ⟨x1, x2⟩ := low (Or.inr hc3) har (by
        rintro r' (h | ⟨-, -, h⟩ | ⟨-, h | h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
        · exact h
        all_goals linarith) (by
        rintro r' - - (h | ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
        · exact h
        all_goals linarith) (fun r' r1 r2 _ => by linarith)
    exact ⟨hinj, by omega, x1, x2⟩
  have hg' : FiveGood a' b c e := ⟨k0, k1, k2, hK⟩
  by_cases hf : FitsClass 2 (Function.update z 0 (fivePt o u v a' (-1)))
  · -- a hexagon appears: its main diagonal is `1 3`
    have hc2 := sc_two hz' hg' hs' hf
    obtain ⟨hb1, he1, t0, t2⟩ : 1 ≤ b ∧ 1 ≤ e ∧ FiveHex b e a' ∧ InThin (z 1) (z 3) (z 2) := by
      by_contra hh
      refine hthin (mono_thin hz hz' hg hn (good_weak hg' hn') hn' hs' h2.le le_rfl le_rfl le_rfl
        ?_ ?_ hf)
      · rintro ⟨x1, x2, x3, x4⟩
        refine hh ⟨x1, x2, ?_, ?_⟩
        · rw [hz'.h1, hz'.h3, hz'.h0, thin_pt hz.ax] at x3
          exact x3
        · simpa using x4
      · rintro ⟨x1, x2⟩
        rcases mover_ext hn hgo h1 h2 (x1.trans h2.le) with ⟨-, h, -⟩ | ⟨h, -⟩ <;> linarith
    have har : a' = r := by
      rcases hgo with h | ⟨h, -⟩ | ⟨-, h | h⟩ | ⟨-, h, -⟩ | ⟨-, -, -, -, ⟨-, h⟩ | h⟩
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
      · refine absurd (fits_diag hz hg ?_ t2) hthin
        rw [hz.h0, hz.h1, hz.h3, thin_pt hz.ax]; exact h
      · by_contra hne
        exact h a' (lt_of_le_of_ne h1 (Ne.symm hne)) h2.le t0
    obtain ⟨x1, x2⟩ := low (Or.inl hc2) har (ext1 hb1 he1) (by
        intro r' r1 r2 hr'
        rcases hr' with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, -, -, ⟨h, -⟩ | h⟩
        · exact h
        · linarith
        · linarith
        · linarith
        · linarith
        · by_contra hne
          refine h c (lt_of_le_of_ne r2 hne) le_rfl ?_
          have t2' := (thin_swap _ _ _).1 t2
          have hR := sc_r hz
          have : InThin ((z ∘ fiveR) 1) ((z ∘ fiveR) 3) ((z ∘ fiveR) 0) := t2'
          rw [hR.h1, hR.h3, hR.h0, thin_pt hR.ax] at this
          exact this) (fun r' _ _ => ext3 hb1 he1 r')
    exact ⟨hinj, by omega, x1, x2⟩
  by_cases hac' : 0 < a' + c
  · -- the class stays 5
    have h' : FiveState (Function.update z 0 (fivePt o u v a' (-1))) o u v a' b c e :=
      ⟨hz', hg', hn', hac', hbe, hf⟩
    refine ⟨hinj, (st_class h').1.le, go_held h' hr h1 (keep_zero hn hgo h1 h2), ?_⟩
    intro i p' hi hp'
    rcases fin_ne0 hi with rfl | rfl | rfl
    · obtain ⟨r', r1, r2, rfl, r4⟩ := (hoth p').1 hp'
      exact held_perm _ fiveS 0 _ (go_held (st_s h') r1 r2 (keep_one hn hr hgo h1 h2 r1 r2 r4))
    · obtain ⟨r', r1, r2, rfl, r4⟩ := (hoth p').2.1 hp'
      exact held_perm _ fiveR 0 _ (go_held (st_r h') r1 r2 (keep_two hn hr hgo h1 h2 r1 r2 r4))
    · obtain ⟨r', r1, r2, rfl, r4⟩ := (hoth p').2.2 hp'
      exact held_perm _ fiveS 2 _ (held_perm _ fiveR 0 _
        (go_held (st_r (st_s h')) r1 r2 (keep_three hg hn hr hgo h1 h2 r1 r4)))
  · -- robots 0 and 2 are finished: class 4
    have hc0 : c = 0 := by linarith [hn.2.2.1]
    have ha0 : a' = 0 := by linarith [hn.2.2.1]
    have hr0 : r = 0 := by linarith
    subst hc0 ha0 hr0
    have h4 : FiveFour (Function.update z 0 (fivePt o u v 0 (-1))) o u v b e :=
      ⟨hz', hg', hn', hbe, hf⟩
    have s0 := four_stay h4 (Or.inl rfl)
    have s2 := four_stay h4 (Or.inr rfl)
    rw [hself] at s0
    rw [rest 2 (by decide)] at s2
    refine ⟨hinj, by rw [(four_class h4).1]; norm_num, s0, ?_⟩
    have mode : (1 ≤ b ∧ 1 ≤ e) ∨ (b < 2 ∧ e < 2 ∧ ¬ (1 ≤ b ∧ 1 ≤ e)) := by
      rcases hgo with h | ⟨h, -, h'⟩ | ⟨-, h | h⟩ | ⟨-, -, -, h, -⟩ | ⟨-, -, h, h', -⟩
      · linarith
      · exact Or.inr ⟨by linarith, by linarith, fun h => by linarith [h.1]⟩
      · refine Or.inr ⟨by linarith, ?_, fun h => by linarith [h.1]⟩
        rw [h] at k2; linarith
      · refine Or.inr ⟨?_, by linarith, fun h => by linarith [h.2]⟩
        rw [h] at k0; linarith
      · linarith
      · exact Or.inl ⟨h, h'⟩
    intro i p' hi hp'
    rcases fin_ne0 hi with rfl | rfl | rfl
    · obtain ⟨r', r1, r2, r3, r4⟩ := (hoth p').1 hp'
      rcases mode with ⟨hb, he⟩ | ⟨hb, he, hbe'⟩
      · rw [n1 p' (by rw [r3, ext1 hb he r' r4]), ← rest 1 (by decide)]
        exact four_ext h4 hb he
      · have := four_int h4 hb he hbe' r1 r2
        rwa [r3, show fivePt o (-v) (-u) r' (-1) = fivePt o u v 1 (-r') by unfold fivePt; module]
    · obtain ⟨r', r1, r2, r3, r4⟩ := (hoth p').2.1 hp'
      rw [n2 p' (by rw [r3, le_antisymm r2 r1])]
      exact s2
    · obtain ⟨r', r1, r2, r3, r4⟩ := (hoth p').2.2 hp'
      have h4' := four_r h4
      rcases mode with ⟨hb, he⟩ | ⟨hb, he, hbe'⟩
      · rw [n3 p' (by rw [r3, ext3 hb he r' r4]), ← rest 3 (by decide)]
        exact held_perm _ fiveR 1 _ (four_ext h4' he hb)
      · have := held_perm _ fiveR 1 _ (four_int h4' he hb (fun h => hbe' h.symm) r1 r2)
        rwa [r3, show fivePt o (- -v) (- -u) r' (-1) = fivePt o (-u) (-v) 1 (-r') by
          unfold fivePt; module]

end Move

/-! ## Internal robots and the nominal plan -/

section Nominal

variable {z : Config 4} {o u v : P} {a b c e : ℝ}

private theorem ax_dots (h : FiveAx u v) (o : P) (S : ℝ) : ∃ N : ℝ, 0 < N ∧ ∀ p q : ℝ,
    |sqDot (S • u) (fivePt o u v p q - o)| = |S| * N * |p| ∧
      |sqDot (quarterTurn (S • u)) (fivePt o u v p q - o)| = |S| * N * |q| := by
  have hN := dot_self_pos h.1
  refine ⟨_, hN, fun p q => ?_⟩
  rcases h.2 with hv | hv
  · constructor
    · rw [show sqDot (S • u) (fivePt o u v p q - o) = S * sqDot u u * p by
        rw [hv]; simp only [fivePt, dot_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, qt0, qt1]; ring, abs_mul, abs_mul, abs_of_pos hN]
    · rw [show sqDot (quarterTurn (S • u)) (fivePt o u v p q - o) = S * sqDot u u * q by
        rw [hv]; simp only [fivePt, dot_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, qt0, qt1]; ring, abs_mul, abs_mul, abs_of_pos hN]
  · constructor
    · rw [show sqDot (S • u) (fivePt o u v p q - o) = S * sqDot u u * p by
        rw [hv]; simp only [fivePt, dot_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          PiLp.neg_apply, smul_eq_mul, qt0, qt1]; ring, abs_mul, abs_mul, abs_of_pos hN]
    · rw [show sqDot (quarterTurn (S • u)) (fivePt o u v p q - o) = -(S * sqDot u u * q) by
        rw [hv]; simp only [fivePt, dot_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          PiLp.neg_apply, smul_eq_mul, qt0, qt1]; ring, abs_neg, abs_mul, abs_mul, abs_of_pos hN]

private theorem st_internal (h : FiveState z o u v a b c e) (i : Fin 4) :
    Internal z i ↔ excess z i < 1 := by
  obtain ⟨⟨x0, x1, x2, x3⟩, -⟩ := st_facts h
  obtain ⟨hz, hg, ⟨ha, hb, hc, he⟩, h1, h2, -⟩ := h
  have hs : 0 < a + b + c + e := by linarith
  have tc := (sc_targets hz hg hs.ne').1
  obtain ⟨N, hN, hd⟩ := ax_dots hz.ax o (a + b + c + e)
  have hp : 0 < |a + b + c + e| * N := mul_pos (abs_pos.2 hs.ne') hN
  have hW := sc_W hz hg
  unfold Internal
  rw [tc]
  fin_cases i
  · change |sqDot (guideDir z 0) (z 0 - o)| < |sqDot (guideDir z 0) (z 1 - o)| ↔ excess z 0 < 1
    rw [guideDir_0, hW, hz.h0, hz.h1, (hd _ _).1, (hd _ _).1, x0, mul_lt_mul_iff_right₀ hp,
      abs_of_nonneg ha, abs_one]
  · change |sqDot (guideDir z 1) (z 1 - o)| < |sqDot (guideDir z 1) (z 2 - o)| ↔ excess z 1 < 1
    rw [guideDir_1, hW, hz.h1, hz.h2, (hd _ _).2, (hd _ _).2, x1, mul_lt_mul_iff_right₀ hp,
      abs_neg, abs_of_nonneg hb, abs_one]
  · change |sqDot (guideDir z 2) (z 2 - o)| < |sqDot (guideDir z 2) (z 3 - o)| ↔ excess z 2 < 1
    rw [guideDir_2, hW, hz.h2, hz.h3, (hd _ _).1, (hd _ _).1, x2, mul_lt_mul_iff_right₀ hp,
      abs_neg, abs_neg, abs_of_nonneg hc, abs_one]
  · change |sqDot (guideDir z 3) (z 3 - o)| < |sqDot (guideDir z 3) (z 0 - o)| ↔ excess z 3 < 1
    rw [guideDir_3, hW, hz.h3, hz.h0, (hd _ _).2, (hd _ _).2, x3, mul_lt_mul_iff_right₀ hp,
      abs_neg, abs_of_nonneg he, abs_one]

/-- A waypoint is on the pathway, and is the position unless the robot belongs to the group that
the Scissors plan moves. -/
private theorem rule_shape {i : Fin 4} {w : P} (h : ScissorsRule squareVocab z i w) :
    w = z i ∨ w ∈ pathway z i ∧
      ((∃! k, 1 ≤ excess z k) ∧ 1 ≤ excess z i ∨
        (¬ ∃! k, 1 ≤ excess z k) ∧ (∀ k, excess z k < 1 → AtTarget z k) ∧ 1 ≤ excess z i ∨
        (¬ ∃! k, 1 ≤ excess z k) ∧ (¬ ∀ k, excess z k < 1 → AtTarget z k) ∧ excess z i < 1) := by
  have hr : ∀ w, w = vertexTarget z i → w ∈ pathway z i :=
    fun w h => by rw [h]; exact right_mem_segment ℝ _ _
  rcases h with ⟨hE, ⟨h1, h2⟩ | ⟨-, h2⟩⟩ | ⟨hE, hF, ⟨h1, h2⟩ | ⟨-, h2⟩⟩ |
    ⟨hE, hF, ⟨h1, h2⟩ | ⟨-, h2⟩ | ⟨h1, j, -, -, -, h6⟩⟩
  · exact Or.inr ⟨hr w h2, Or.inl ⟨hE, h1⟩⟩
  · exact Or.inl h2
  · exact Or.inr ⟨hr w h2, Or.inr (Or.inl ⟨hE, hF, h1⟩)⟩
  · exact Or.inl h2
  · exact Or.inr ⟨hr w h2, Or.inr (Or.inr ⟨hE, hF, h1 i⟩)⟩
  · exact Or.inl h2
  · by_cases hwi : w = z i
    · exact Or.inl hwi
    refine Or.inr ⟨?_, Or.inr (Or.inr ⟨hE, hF, h1⟩)⟩
    rcases h6 with ⟨-, ⟨-, h7⟩ | ⟨-, -, h7⟩ | ⟨-, -, h7⟩⟩ |
      ⟨-, ⟨-, h7⟩ | ⟨-, -, h7⟩ | ⟨-, p, h7, -, h8⟩⟩
    · exact h7.1
    · exact h7.1
    · exact absurd h7 hwi
    · exact h7.1
    · exact hr w h7
    · have hp : p ∈ pathway z i := by
        rcases h7 with h7 | h7
        · exact h7.1
        · exact h7.1
      rw [h8]
      exact (convex_segment (z i) (vertexTarget z i)).segment_subset (left_mem_segment ℝ _ _) hp
        (midpoint_mem_segment _ _)

private theorem rule_nominal (h : FiveState z o u v a b c e) {i : Fin 4} {w : P}
    (hw : ScissorsRule squareVocab z i w) :
    ∃ d, ScissorsPlan z d ∧ w ∈ segment ℝ (z i) (d i) := by
  classical
  have hI := st_internal h
  have hfin : ∀ k, Finished z k ↔ AtTarget z k := by
    obtain ⟨-, ⟨f0, f1, f2, f3⟩, -⟩ := st_facts h
    obtain ⟨hz, hg, hn, h1, h2, -⟩ := h
    obtain ⟨κ, h0, d0, d1, d2, d3, -⟩ := sc_sd hz hg (by linarith)
    intro k
    unfold Finished
    fin_cases k
    · exact (by rw [d0, neg_eq_zero, mul_eq_zero, f0]; simp [h0] :
        signedDistance z 0 = 0 ↔ AtTarget z 0)
    · exact (by rw [d1, mul_eq_zero, f1]; simp [h0] : signedDistance z 1 = 0 ↔ AtTarget z 1)
    · exact (by rw [d2, neg_eq_zero, mul_eq_zero, f2]; simp [h0] :
        signedDistance z 2 = 0 ↔ AtTarget z 2)
    · exact (by rw [d3, mul_eq_zero, f3]; simp [h0] : signedDistance z 3 = 0 ↔ AtTarget z 3)
  have hE : (∃! k, ¬ Internal z k) ↔ ∃! k, 1 ≤ excess z k := by simp only [hI, not_lt]
  have hF : (∀ k, Internal z k → Finished z k) ↔ ∀ k, excess z k < 1 → AtTarget z k := by
    simp only [hI, hfin]
  have shape := rule_shape hw
  unfold ScissorsPlan
  by_cases k1 : ∃! k, ¬ Internal z k
  · obtain ⟨m, hm⟩ : ∃ m, m = Classical.choose k1.exists := ⟨_, rfl⟩
    have hm' : ¬ Internal z m := hm ▸ Classical.choose_spec k1.exists
    refine ⟨Function.update z m (vertexTarget z m), ?_, ?_⟩
    · rw [dite_eq_left k1, ← hm]
      exact ⟨by simp, fun j hj => by simp [hj]⟩
    · rcases shape with rfl | ⟨s1, ⟨-, s2⟩ | ⟨s2, -⟩ | ⟨s2, -⟩⟩
      · exact left_mem_segment ℝ _ _
      · have : i = m := k1.unique (by rw [hI, not_lt]; exact s2) hm'
        rw [this, Function.update_self]
        rw [this] at s1; exact s1
      · exact absurd (hE.1 k1) s2
      · exact absurd (hE.1 k1) s2
  · by_cases k2 : ∀ k, Internal z k → Finished z k
    · refine ⟨fun k => if Internal z k then z k else vertexTarget z k, ?_, ?_⟩
      · rw [dite_eq_right k1, ite_eq_left k2]; exact fun _ => rfl
      · rcases shape with rfl | ⟨s1, ⟨s2, -⟩ | ⟨-, -, s2⟩ | ⟨-, s2, -⟩⟩
        · exact left_mem_segment ℝ _ _
        · exact absurd (hE.2 s2) k1
        · simp only [hI, not_lt.2 s2, ite_false]; exact s1
        · exact absurd (hF.1 k2) s2
    · refine ⟨fun k => if Internal z k then vertexTarget z k else z k, ?_, ?_⟩
      · rw [dite_eq_right k1, ite_eq_right k2]; exact fun _ => rfl
      · rcases shape with rfl | ⟨s1, ⟨s2, -⟩ | ⟨-, s2, -⟩ | ⟨-, -, s2⟩⟩
        · exact left_mem_segment ℝ _ _
        · exact absurd (hE.2 s2) k1
        · exact absurd (hF.2 s2) k2
        · simp only [hI, s2, ite_true]; exact s1

end Nominal

/-! ## The three statements -/

/-- Any robot of a Scissors configuration can be called robot `0`. -/
private theorem st_pick {x : Config 4} (hx : Function.Injective x) (hc : classOf x = 5)
    (i : Fin 4) : ∃ (τ : Fin 4 ≃ Fin 4) (o u v : P) (a b c e : ℝ), τ 0 = i ∧
      FiveState (x ∘ τ) o u v a b c e := by
  have hf := (classOf_valid hx).2.2
  rw [hc] at hf
  obtain ⟨σ, hl⟩ := hf
  obtain ⟨o, u, v, a, b, c, e, h⟩ :=
    st_exists hl ((squareVocab_ok.cls_perm x σ).trans hc : classOf (x ∘ σ) = 5)
  obtain ⟨k, rfl⟩ := σ.surjective i
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl | rfl | rfl
  · exact ⟨σ, o, u, v, a, b, c, e, rfl, h⟩
  · exact ⟨fiveS.trans σ, _, _, _, _, _, _, _, rfl, st_s h⟩
  · exact ⟨fiveR.trans σ, _, _, _, _, _, _, _, rfl, st_r h⟩
  · exact ⟨(fiveR.trans fiveS).trans σ, _, _, _, _, _, _, _, rfl, st_r (st_s h)⟩

/-- **Scissors, waypoints.** In class 5 every robot has a waypoint, and every waypoint is on the
way to the nominal destination of the Scissors plan. -/
theorem squareVocab_way_five : WayAt squareVocab 5 := by
  intro x i hx h5
  replace h5 : classOf x = 5 := h5
  constructor
  · obtain ⟨τ, o, u, v, a, b, c, e, rfl, h⟩ := st_pick hx h5 i
    obtain ⟨w, hw⟩ := way_some h
    obtain ⟨hcl, hl⟩ := st_class h
    refine ⟨w, way_perm squareVocab_ok x τ 0 w (Or.inr
      ⟨fun h => absurd (hcl.symm.trans h) (by norm_num), Equiv.refl _, ?_⟩)⟩
    change LabelledClass (classOf _) _ ∧ LabelledRule _ (classOf _) _ _ _
    rw [hcl]
    exact ⟨hl, hw⟩
  · rintro w (⟨h1, -⟩ | ⟨-, σ, hl, hw⟩)
    · exact absurd (h5.symm.trans h1) (by norm_num)
    · change LabelledClass (classOf x) _ at hl
      change LabelledRule _ (classOf x) _ _ _ at hw
      rw [h5] at hl hw
      obtain ⟨o, u, v, a, b, c, e, h⟩ :=
        st_exists hl ((squareVocab_ok.cls_perm x σ).trans h5 : classOf (x ∘ σ) = 5)
      obtain ⟨d, h1, h2⟩ := rule_nominal h hw
      change PaperWaypoint x i w
      unfold PaperWaypoint
      rw [h5]
      refine ⟨σ, d, hl, h1, ?_⟩
      rw [ite_eq_right (by norm_num)]
      simpa using h2

/-- A held move in class 5, for any robot. -/
private theorem move_any {x : Config 4} {j : Fin 4} {p q : P} (hx : Function.Injective x)
    (h5 : classOf x = 5) (hp : Held squareVocab x j p) (hq : q ∈ segment ℝ (x j) p) :
    Function.Injective (Function.update x j q) ∧ classOf (Function.update x j q) ≤ 5 ∧
      Held squareVocab (Function.update x j q) j p ∧
      ∀ i p', i ≠ j → Held squareVocab x i p' → Held squareVocab (Function.update x j q) i p' := by
  obtain ⟨τ, o, u, v, a, b, c, e, rfl, h⟩ := st_pick hx h5 j
  obtain ⟨h1, h2, h3, h4⟩ := move_zero h (held_perm' x τ 0 p hp) hq
  rw [up_comp] at h1 h2 h3 h4
  refine ⟨?_, ?_, held_perm _ τ 0 p h3, ?_⟩
  · have := h1.comp τ.symm.injective
    rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at this
  · exact (squareVocab_ok.cls_perm _ τ).symm.trans_le h2
  · intro i p' hi hp'
    obtain ⟨k, rfl⟩ := τ.surjective i
    exact held_perm _ τ k p' (h4 k p' (fun h => hi (by rw [h])) (held_perm' x τ k p' hp'))

/-- **Scissors, steps.** In class 5 a held move causes no collision, and the class number does not
increase. -/
theorem squareVocab_step_five : StepAt squareVocab 5 := by
  intro x j p q hx h5 hp hq
  obtain ⟨h1, h2, -⟩ := move_any hx h5 hp hq
  exact ⟨h1, Or.inl h2⟩

/-- **Scissors, reservations.** In class 5 a held move of one robot keeps the reservations of all
four robots held, including the carried ones. -/
theorem squareVocab_keep_five : KeepAt squareVocab 5 := by
  intro x j p q hx h5 hp hq
  obtain ⟨-, -, h3, h4⟩ := move_any hx h5 hp hq
  exact ⟨h3, h4⟩

end MobilityMatters.Survey.UniformCircleFormation.SquarePolicyTwo
