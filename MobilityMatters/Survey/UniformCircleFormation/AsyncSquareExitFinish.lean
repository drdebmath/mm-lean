module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClass1
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClass4
public import MobilityMatters.Survey.UniformCircleFormation.AsyncSquareClass5
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Square formation in ASYNC: no return to the Thin Hexagon, and the final square

This is about our own repaired program and invariant (`SquarePolicyTwo`, hub task #6923), not the
printed one of [Mamino2016Square]. The file proves two fields of `Tasks` for the intended
vocabulary `squareVocab`. No survey row is proved here.

| Source | Lean name | Status | Hypotheses |
| --- | --- | --- | --- |
| own statement #6923; the exit from Thin Hexagon to Scissors is the one in the proof of Mamino2016Square Theorem 8, p. 6 | `squareVocab_exitOnce` : `ExitOnce squareVocab` | PROVED | none beyond those in `ExitOnce` (a `GoodRun`: allowed waypoints, distinct positions, held reservations; a step from class 2 to class 5) |
| own statement #6923; nominal move of Mamino2016Square §4, Orthogonal, p. 3 | `squareVocab_finishOne` : `FinishOne squareVocab` | PROVED | none beyond those in `FinishOne` (a `GoodRun`, fair, in class 1 from time `T` on) |

The proof of `squareVocab_exitOnce` uses the accepted statements `WayAt` for the classes 2, 4 and 5
and `StepAt` for the classes 1, 4 and 5 (`AsyncSquareClass2`, `AsyncSquareClass4`,
`AsyncSquareClass5`), so none of them is a hypothesis. `squareVocab_finishOne` uses none of them:
the destinations are constant (`form_run`), `U = T`, and fairness is not needed.

## Proof of `ExitOnce`

* A move held in class 2 ends in the closed thin hexagon of the current main diagonal
  (`held_thin`). So if the class becomes 5, the two inner robots stand on adjacent beacons
  (`exit_beacons`).
* In the frame of the target square this trapezoid is `pinNf A (-B) B (-A)` with `A = exitA`,
  `B = exitB` (`exit_frame`): the excesses are `A`, `B`, `B`, `A`.
* In classes 4 and 5 every held endpoint is on the pathway of its robot (`held_path`), and the
  targets do not depend on the labelling. So in this fixed frame the configuration stays
  `pinNf a (-b) c (-e)` with `0 ≤ a, e ≤ A` and `0 ≤ b, c ≤ B` (`ExitBox`, `box_step`), until the
  class is 1.
* All these positions are strictly convex, so the class is not 3 (`box_not_three`). The only one of
  them with two robots in the closed thin hexagon of the other two is the trapezoid itself
  (`box_not_two`), and its class is 5.

## Proof of `FinishOne`

* `SquareForm`: with crossing point `c` and destinations `c ± w₀`, `c ± w₁`, every robot is on the
  segment from `c` to its destination, and some robot has arrived. A move towards the destination
  keeps `c`, `w₀`, `w₁` (`form_move`).
* `form_unique`: the destinations do not depend on the labelling. The point `c` minimises the sum of
  the distances to the robots, and only `c` does. A robot that is not at `c` determines its
  destination; at most one robot is at `c`, and the four destinations have barycentre `c`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquarePolicyTwo

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.SquareGeometry
open MobilityMatters.Survey.UniformCircleFormation.SquareMotion
open MobilityMatters.Survey.UniformCircleFormation.SquareClasses
open MobilityMatters.Survey.UniformCircleFormation.SquarePlans
open MobilityMatters.Survey.UniformCircleFormation.SquareThinExit (cs_bounds perm24 pt pt0 pt1
  tFrame tf_coord sgn not_tri)

/-! ## The excesses of the exit trapezoid -/

/-- The excess of the two ends of the main diagonal when the inner robots are on adjacent
beacons. -/
noncomputable def exitA : ℝ := 2 / (1 - thinCos + thinSin) - 1

/-- The excess of the two inner robots on adjacent beacons. -/
noncomputable def exitB : ℝ := (1 - 2 * thinCos) * (exitA + 1) - 1

private theorem exit_facts : 0 ≤ exitB ∧ exitB ≤ 0.28 ∧ 0 ≤ exitA ∧ exitA ≤ 1.35 ∧
    exitA + exitB ≤ 1.54 ∧ (exitA + 1) * (1 - thinCos + thinSin) = 2 ∧
    3 - exitB = (exitA + 1) * (1 + 2 * thinSin) := by
  obtain ⟨c1, c2, s1, s2⟩ := cs_bounds
  have hd : 0 < 1 - thinCos + thinSin := by linarith
  have hM : (exitA + 1) * (1 - thinCos + thinSin) = 2 := by
    unfold exitA; rw [sub_add_cancel, div_mul_cancel₀ _ hd.ne']
  have h0 : 0 < exitA + 1 := by
    unfold exitA; rw [sub_add_cancel]; positivity
  have hB : 3 - exitB = (exitA + 1) * (1 + 2 * thinSin) := by
    unfold exitB; linear_combination -2 * hM
  have hB' : exitB = (1 - 2 * thinCos) * (exitA + 1) - 1 := rfl
  have m1 := mul_nonneg h0.le (show 0 ≤ 1 + thinCos - thinSin by linarith)
  have m2 := mul_nonneg h0.le (show 0 ≤ 1 - thinCos + thinSin - 0.8535 by linarith)
  have m3 := mul_nonneg h0.le (show 0 ≤ 1 - 3 * thinCos - thinSin by linarith)
  have m4 := mul_nonneg h0.le
    (show 0 ≤ (1 + 2 * thinSin) - 1.36 * (1 - thinCos + thinSin) by linarith)
  have m5 := mul_nonneg h0.le (show 0 ≤ thinSin - 0.115 * (1 - thinCos + thinSin) by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, hM, hB⟩ <;> linarith

/-- The positions that the robots can reach after the exit, by their excesses. -/
def ExitBox (a b c e : ℝ) : Prop :=
  (0 ≤ a ∧ a ≤ exitA) ∧ (0 ≤ b ∧ b ≤ exitB) ∧ (0 ≤ c ∧ c ≤ exitB) ∧ (0 ≤ e ∧ e ≤ exitA)

private theorem box_turns {a b c e : ℝ} (h : ExitBox a b c e) :
    0 < 2 + e - b - a * (e + b) ∧ 0 < 2 - a + c - b * (a + c) ∧
      0 < 2 + b - e - c * (b + e) ∧ 0 < 2 - c + a - e * (a + c) := by
  obtain ⟨b0, b1, a0, a1, -, -, -⟩ := exit_facts
  obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, ⟨hc, hc'⟩, ⟨he, he'⟩⟩ := h
  have ha' := ha'.trans a1
  have hb' := hb'.trans b1
  have hc' := hc'.trans b1
  have he' := he'.trans a1
  have p1 := mul_le_mul ha' hb' hb (by norm_num)
  have p2 := mul_le_mul he' hc' hc (by norm_num)
  have p3 := mul_le_mul hb' hc' hc (by norm_num)
  have p4 := mul_nonneg (sub_nonneg.2 ha') he
  have p5 := mul_nonneg (sub_nonneg.2 he') ha
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

private theorem nf_vals (a b c e : ℝ) : pinNf a b c e 0 = pt a (-1) ∧ pinNf a b c e 1 = pt 1 b ∧
    pinNf a b c e 2 = pt (-c) 1 ∧ pinNf a b c e 3 = pt (-1) (-e) := ⟨rfl, rfl, rfl, rfl⟩

private theorem or_pt (p p' q q' r r' : ℝ) : orient (pt p p') (pt q q') (pt r r') =
    (q - p) * (r' - p') - (q' - p') * (r - p) := by
  simp only [cv_orient_eq, pt0, pt1]

private theorem box_strict {a b c e : ℝ} (h : ExitBox a b c e) :
    ∀ i : Fin 4, 0 < orient (pinNf a (-b) c (-e) i) (pinNf a (-b) c (-e) (i + 1))
      (pinNf a (-b) c (-e) (i + 2)) := by
  obtain ⟨t0, t1, t2, t3⟩ := box_turns h
  obtain ⟨n0, n1, n2, n3⟩ := nf_vals a (-b) c (-e)
  intro i
  fin_cases i
  · change 0 < orient (pinNf a (-b) c (-e) 0) (pinNf a (-b) c (-e) 1) (pinNf a (-b) c (-e) 2)
    rw [n0, n1, n2, or_pt]; linarith
  · change 0 < orient (pinNf a (-b) c (-e) 1) (pinNf a (-b) c (-e) 2) (pinNf a (-b) c (-e) 3)
    rw [n1, n2, n3, or_pt]; linarith
  · change 0 < orient (pinNf a (-b) c (-e) 2) (pinNf a (-b) c (-e) 3) (pinNf a (-b) c (-e) 0)
    rw [n2, n3, n0, or_pt]; linarith
  · change 0 < orient (pinNf a (-b) c (-e) 3) (pinNf a (-b) c (-e) 0) (pinNf a (-b) c (-e) 1)
    rw [n3, n0, n1, or_pt]; linarith

private theorem box_label {a b c e : ℝ} (h : ExitBox a b c e) (hs : 0 < a + b + c + e) :
    SquareLabelling (pinNf a (-b) c (-e)) := by
  refine ⟨Or.inl (box_strict h), ?_⟩
  obtain ⟨n0, n1, n2, n3⟩ := nf_vals a (-b) c (-e)
  unfold DiagPerp
  rw [n0, n1, n2, n3]
  simp only [dot_eq, PiLp.sub_apply, pt0, pt1]
  intro h0
  linarith

/-- A configuration of the box is strictly convex, so it is not Non-Convex. -/
private theorem box_not_three {a b c e : ℝ} (h : ExitBox a b c e) :
    ¬ FitsClass 3 (pinNf a (-b) c (-e)) := by
  obtain ⟨t0, t1, t2, t3⟩ := box_turns h
  obtain ⟨n0, n1, n2, n3⟩ := nf_vals a (-b) c (-e)
  have key : ∀ k : Fin 4, ∃ k0 k1 : ℝ, ∀ m, m ≠ k → k0 * pinNf a (-b) c (-e) k 0 +
      k1 * pinNf a (-b) c (-e) k 1 < k0 * pinNf a (-b) c (-e) m 0 +
        k1 * pinNf a (-b) c (-e) m 1 := by
    intro k
    fin_cases k
    · refine ⟨e + b, 2, fun m hm => ?_⟩
      fin_cases m <;> first
        | exact absurd rfl hm
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, n0, n1, n2, n3, pt0, pt1]
           nlinarith)
    · refine ⟨-2, -(a + c), fun m hm => ?_⟩
      fin_cases m <;> first
        | exact absurd rfl hm
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, n0, n1, n2, n3, pt0, pt1]
           nlinarith)
    · refine ⟨-(e + b), -2, fun m hm => ?_⟩
      fin_cases m <;> first
        | exact absurd rfl hm
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, n0, n1, n2, n3, pt0, pt1]
           nlinarith)
    · refine ⟨2, a + c, fun m hm => ?_⟩
      fin_cases m <;> first
        | exact absurd rfl hm
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, n0, n1, n2, n3, pt0, pt1]
           nlinarith)
  rintro ⟨σ, -, p, hp, hx⟩
  obtain ⟨k0, k1, hk⟩ := key (σ 3)
  exact not_tri k0 k1 hp hx (hk _ (σ.injective.ne (by decide)))
    (hk _ (σ.injective.ne (by decide))) (hk _ (σ.injective.ne (by decide)))

/-! ## The thin hexagon in the box -/

/-- The height condition of the thin hexagon, in coordinates. -/
private theorem thin_height {p p' q q' r r' : ℝ} (h : InThin (pt p p') (pt q q') (pt r r')) :
    (q - p) * (r' - p') - (q' - p') * (r - p) ≤
        thinSin * ((q - p) * (q - p) + (q' - p') * (q' - p')) ∧
      -((q - p) * (r' - p') - (q' - p') * (r - p)) ≤
        thinSin * ((q - p) * (q - p) + (q' - p') * (q' - p')) := by
  have h3 := h.2.2.1
  simp only [cv_cross_eq, dot_eq, PiLp.sub_apply, pt0, pt1] at h3
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  exact ⟨h5, by linarith⟩

/-- For every pair of robots except the two ends of the main diagonal, some other robot is too far
from their line. -/
private theorem box_far {a b c e : ℝ} (h : ExitBox a b c e) :
    thinSin * ((1 - a) * (1 - a) + (1 - b) * (1 - b)) < 2 - a + c - b * (a + c) ∧
    thinSin * ((1 - c) * (1 - c) + (1 - e) * (1 - e)) < 2 - c + a - e * (a + c) ∧
    2 * (thinSin * ((1 + b) * (1 + b) + (1 + c) * (1 + c))) <
      (2 - a + c - b * (a + c)) + (2 + b - e - c * (b + e)) ∧
    2 * (thinSin * ((a + c) * (a + c) + 4)) <
      (2 - a + c - b * (a + c)) + (2 - c + a - e * (a + c)) ∧
    2 * (thinSin * ((b + e) * (b + e) + 4)) <
      (2 + e - b - a * (e + b)) + (2 + b - e - c * (b + e)) := by
  obtain ⟨-, -, s1, s2⟩ := cs_bounds
  obtain ⟨b0, b1, a0, a1, ab, -, -⟩ := exit_facts
  obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, ⟨hc, hc'⟩, ⟨he, he'⟩⟩ := h
  have ha1 := ha'.trans a1
  have hb1 := hb'.trans b1
  have hc1 := hc'.trans b1
  have he1 := he'.trans a1
  have hac : a + c ≤ 1.54 := by linarith
  have hbe : b + e ≤ 1.54 := by linarith
  have bd : ∀ w t : ℝ, 0 ≤ w → w ≤ t → thinSin * w ≤ 0.11 * t := fun w t w0 wt =>
    mul_le_mul s2.le wt w0 (by norm_num)
  have aa := mul_nonneg ha (sub_nonneg.2 ha1)
  have bb := mul_nonneg hb (sub_nonneg.2 hb1)
  have cc := mul_nonneg hc (sub_nonneg.2 hc1)
  have ee := mul_nonneg he (sub_nonneg.2 he1)
  have ab' := mul_nonneg ha (sub_nonneg.2 hb1)
  have cb' := mul_nonneg hc (sub_nonneg.2 hb1)
  have ec' := mul_nonneg he (sub_nonneg.2 hc1)
  have ae' := mul_nonneg ha (sub_nonneg.2 he1)
  have ce' := mul_nonneg hc (sub_nonneg.2 he1)
  have p6 := mul_le_mul hac hbe (add_nonneg hb he) (by norm_num)
  have qac := mul_le_mul hac hac (add_nonneg ha hc) (by norm_num)
  have qbe := mul_le_mul hbe hbe (add_nonneg hb he) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have w := bd ((1 - a) * (1 - a) + (1 - b) * (1 - b)) 2
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (by linarith only [aa, bb, ha, hb])
    linarith only [w, ab', cb', ha1, hc]
  · have w := bd ((1 - c) * (1 - c) + (1 - e) * (1 - e)) 2
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (by linarith only [cc, ee, hc, he])
    linarith only [w, ae', ce', ha1, hc1]
  · have w := bd ((1 + b) * (1 + b) + (1 + c) * (1 + c)) (2 + 2.28 * (b + c))
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (by linarith only [bb, cc])
    linarith only [w, ab', ec', cb', ha1, he1, hb, hc, hc1]
  · have w := bd ((a + c) * (a + c) + 4) (1.54 * 1.54 + 4)
      (add_nonneg (mul_self_nonneg _) (by norm_num)) (by linarith only [qac])
    linarith only [w, p6]
  · have w := bd ((b + e) * (b + e) + 4) (1.54 * 1.54 + 4)
      (add_nonneg (mul_self_nonneg _) (by norm_num)) (by linarith only [qbe])
    linarith only [w, p6]

private theorem box_corner {a b c e : ℝ} (h : ExitBox a b c e)
    (hh : (2 + e - b - a * (e + b)) + (2 - c + a - e * (a + c)) ≤
      2 * (thinSin * ((1 + a) * (1 + a) + (1 + e) * (1 + e)))) :
    a = exitA ∧ b = exitB ∧ c = exitB ∧ e = exitA := by
  obtain ⟨-, -, s1, s2⟩ := cs_bounds
  obtain ⟨-, -, -, -, -, -, hB⟩ := exit_facts
  obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, ⟨hc, hc'⟩, ⟨he, he'⟩⟩ := h
  have e1 : (1 + a) * (3 - exitB) = (1 + a) * ((exitA + 1) * (1 + 2 * thinSin)) := by rw [hB]
  have e2 : (1 + e) * (3 - exitB) = (1 + e) * ((exitA + 1) * (1 + 2 * thinSin)) := by rw [hB]
  have hid : (1 + a) * (exitA - e) + (1 + e) * (exitA - a) + 2 * thinSin *
      ((1 + a) * (exitA - a) + (1 + e) * (exitA - e)) + (1 + a) * (exitB - b) +
        (1 + e) * (exitB - c) ≤ 0 := by
    linarith only [hh, e1, e2]
  have n1 := mul_nonneg ha (sub_nonneg.2 he')
  have n2 := mul_nonneg he (sub_nonneg.2 ha')
  have n3 : 0 ≤ 2 * thinSin * ((1 + a) * (exitA - a) + (1 + e) * (exitA - e)) :=
    mul_nonneg (by linarith) (add_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (by linarith) (by linarith)))
  have n4 := mul_nonneg ha (sub_nonneg.2 hb')
  have n5 := mul_nonneg he (sub_nonneg.2 hc')
  have hsum : (exitA - e) + (exitA - a) + (exitB - b) + (exitB - c) ≤ 0 := by
    linarith only [hid, n1, n2, n3, n4, n5]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [hsum, ha', hb', hc', he']

/-- The only configuration of the box in which two robots are in the thin hexagon of the other
two is the exit trapezoid. -/
private theorem box_not_two {a b c e : ℝ} (h : ExitBox a b c e)
    (h2 : FitsClass 2 (pinNf a (-b) c (-e))) : a = exitA ∧ b = exitB ∧ c = exitB ∧ e = exitA := by
  obtain ⟨L01, L23, L12, L02, L13⟩ := box_far h
  have corner := box_corner h
  clear h
  obtain ⟨n0, n1, n2, n3⟩ := nf_vals a (-b) c (-e)
  obtain ⟨τ, hz, hu, -⟩ := h2
  change InThin (pinNf a (-b) c (-e) (τ 0)) (pinNf a (-b) c (-e) (τ 1))
    (pinNf a (-b) c (-e) (τ 2)) at hz
  change InThin (pinNf a (-b) c (-e) (τ 0)) (pinNf a (-b) c (-e) (τ 1))
    (pinNf a (-b) c (-e) (τ 3)) at hu
  rcases perm24 τ with
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  all_goals
    rw [h0, h1, h2] at hz
    rw [h0, h1, h3] at hu
    simp only [n0, n1, n2, n3] at hz hu
    obtain ⟨x1, x2⟩ := thin_height hz
    obtain ⟨x3, x4⟩ := thin_height hu
    first
      | (exfalso; linarith only [x1, x2, x3, x4, L01, L23, L12, L02, L13])
      | exact corner (by linarith only [x1, x2, x3, x4])

/-! ## A step inside the box -/

private theorem box_step {a b c e : ℝ} (h : ExitBox a b c e) (hs : 0 < a + b + c + e) (i : Fin 4)
    {q : P} (hq : q ∈ pathway (pinNf a (-b) c (-e)) i) :
    ∃ a' b' c' e', ExitBox a' b' c' e' ∧
      Function.update (pinNf a (-b) c (-e)) i q = pinNf a' (-b') c' (-e') := by
  obtain ⟨t0, -⟩ := box_turns h
  have ht := (pinNf_corners (a := a) (b := -b) (c := c) (e := -e) (by linarith)
    (by intro hh; linarith)).2 i
  obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, ⟨hc, hc'⟩, ⟨he, he'⟩⟩ := h
  unfold pathway at hq
  rw [ht] at hq
  obtain ⟨m, n, hm, hn, hmn, rfl⟩ := hq
  have hm1 : m ≤ 1 := by linarith
  have cut : ∀ {x M : ℝ}, 0 ≤ x → x ≤ M → 0 ≤ m * x ∧ m * x ≤ M := fun h0 h1 =>
    ⟨mul_nonneg hm h0, (mul_le_of_le_one_left h0 hm1).trans h1⟩
  obtain ⟨n0, n1, n2, n3⟩ := nf_vals a (-b) c (-e)
  obtain ⟨z0, z1, z2, z3⟩ := nf_vals 0 0 0 0
  fin_cases i
  · refine ⟨m * a, b, c, e, ⟨cut ha ha', ⟨hb, hb'⟩, ⟨hc, hc'⟩, ⟨he, he'⟩⟩, ?_⟩
    funext k
    fin_cases k
    · change m • pinNf a (-b) c (-e) 0 + n • pinNf 0 0 0 0 0 = pt (m * a) (-1)
      rw [n0, z0]
      apply P_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt0, pt1] <;>
        linarith
    all_goals rfl
  · refine ⟨a, m * b, c, e, ⟨⟨ha, ha'⟩, cut hb hb', ⟨hc, hc'⟩, ⟨he, he'⟩⟩, ?_⟩
    funext k
    fin_cases k
    · rfl
    · change m • pinNf a (-b) c (-e) 1 + n • pinNf 0 0 0 0 1 = pt 1 (-(m * b))
      rw [n1, z1]
      apply P_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt0, pt1] <;>
        linarith
    all_goals rfl
  · refine ⟨a, b, m * c, e, ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, cut hc hc', ⟨he, he'⟩⟩, ?_⟩
    funext k
    fin_cases k
    · rfl
    · rfl
    · change m • pinNf a (-b) c (-e) 2 + n • pinNf 0 0 0 0 2 = pt (-(m * c)) 1
      rw [n2, z2]
      apply P_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt0, pt1] <;>
        linarith
    · rfl
  · refine ⟨a, b, c, m * e, ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, ⟨hc, hc'⟩, cut he he'⟩, ?_⟩
    funext k
    fin_cases k
    · rfl
    · rfl
    · rfl
    · change m • pinNf a (-b) c (-e) 3 + n • pinNf 0 0 0 0 3 = pt (-1) (-(-(m * e)))
      rw [n3, z3]
      apply P_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt0, pt1] <;>
        linarith

private theorem square_fits_one : FitsClass 1 (pinNf 0 (-0) 0 (-0)) := by
  obtain ⟨n0, n1, n2, n3⟩ := nf_vals 0 (-0) 0 (-0)
  refine ⟨Equiv.refl _, ?_, pt 0 0, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩,
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩⟩
  · change sqDot (pinNf 0 (-0) 0 (-0) 2 - pinNf 0 (-0) 0 (-0) 0)
      (pinNf 0 (-0) 0 (-0) 3 - pinNf 0 (-0) 0 (-0) 1) = 0
    rw [n0, n1, n2, n3]
    simp only [dot_eq, PiLp.sub_apply, pt0, pt1]; norm_num
  · change (1 / 2 : ℝ) • pinNf 0 (-0) 0 (-0) 0 + (1 / 2 : ℝ) • pinNf 0 (-0) 0 (-0) 2 = pt 0 0
    rw [n0, n2]
    apply P_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt0, pt1] <;> norm_num
  · change (1 / 2 : ℝ) • pinNf 0 (-0) 0 (-0) 1 + (1 / 2 : ℝ) • pinNf 0 (-0) 0 (-0) 3 = pt 0 0
    rw [n1, n3]
    apply P_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt0, pt1] <;> norm_num

/-! ## Moves held in classes 4 and 5 stay on the pathways -/

private theorem pinwheel_path {y d : Config 4} (h : PinwheelPlan y d) (k : Fin 4) :
    d k ∈ pathway y k := by
  have stay : ∀ k, y k ∈ pathway y k := fun k => left_mem_segment ℝ _ _
  have only : ∀ {i p}, OnlyMoves y d i p → p ∈ pathway y i → d k ∈ pathway y k := by
    intro i p ho hp
    by_cases hk : k = i
    · rw [hk, ho.1]; exact hp
    · rw [ho.2 k hk]; exact stay k
  have pair : ∀ {i j}, PairMoves y d i j (vertexTarget y i) (vertexTarget y j) →
      d k ∈ pathway y k := by
    intro i j ho
    by_cases hk : k = i
    · rw [hk, ho.1]; exact right_mem_segment ℝ _ _
    · by_cases hj : k = j
      · rw [hj, ho.2.1]; exact right_mem_segment ℝ _ _
      · rw [ho.2.2 k hk hj]; exact stay k
  obtain ⟨-, h⟩ := h
  split_ifs at h with hf
  · rcases h with ⟨-, -, -, h⟩ | ⟨-, -, h⟩
    · exact only h (right_mem_segment ℝ _ _)
    · exact pair h
  · rcases h with ⟨p, hp, h⟩ | ⟨-, ⟨p, hp, h⟩ | ⟨-, h⟩⟩
    · exact only h hp.1
    · exact only h hp.1
    · exact pair h

private theorem scissors_path {y d : Config 4} (h : ScissorsPlan y d) (k : Fin 4) :
    d k ∈ pathway y k := by
  have stay : y k ∈ pathway y k := left_mem_segment ℝ _ _
  have go : vertexTarget y k ∈ pathway y k := right_mem_segment ℝ _ _
  unfold ScissorsPlan at h
  split_ifs at h with h1 h2
  · by_cases hk : k = Classical.choose h1.exists
    · have := h.1
      rw [← hk] at this
      rw [this]; exact go
    · rw [h.2 k hk]; exact stay
  · rw [h k]; split_ifs
    · exact stay
    · exact go
  · rw [h k]; split_ifs
    · exact go
    · exact stay

/-- In classes 4 and 5 a held endpoint lies on the pathway of its robot, in every labelling that
defines pathways. -/
private theorem held_path {x : Config 4} (hx : Function.Injective x)
    (hc : classOf x = 4 ∨ classOf x = 5) {j : Fin 4} {p : P} (H : Held squareVocab x j p)
    {σ : Fin 4 ≃ Fin 4} (hσ : SquareLabelling (x ∘ σ)) : p ∈ pathway (x ∘ σ) (σ.symm j) := by
  have key : ∃ e : Fin 4 ≃ Fin 4, SquareLabelling (x ∘ e) ∧ p ∈ pathway (x ∘ e) (e.symm j) := by
    rcases H with ⟨w, hw, hp⟩ | ⟨h2, -⟩ | ⟨-, e, hl, hp⟩
    · have hn : PaperWaypoint x j w := by
        rcases hc with hc | hc
        · exact (squareVocab_way_four x j hx hc).2 w hw
        · exact (squareVocab_way_five x j hx hc).2 w hw
      obtain ⟨e, d, hl, hd, hwd⟩ := hn
      have hne : classOf x ≠ 1 := by omega
      rw [ite_eq_right hne] at hwd
      have hdp : SquareLabelling (x ∘ e) ∧ d (e.symm j) ∈ pathway (x ∘ e) (e.symm j) := by
        rcases hc with hc | hc <;> rw [hc] at hl hd
        · exact ⟨hl.1, pinwheel_path hd _⟩
        · exact ⟨hl.1, scissors_path hd _⟩
      have hj : x j ∈ pathway (x ∘ e) (e.symm j) := by
        have := left_mem_segment ℝ ((x ∘ e) (e.symm j)) (vertexTarget (x ∘ e) (e.symm j))
        simpa [pathway] using this
      have hcv : Convex ℝ (pathway (x ∘ e) (e.symm j)) := convex_segment _ _
      exact ⟨e, hdp.1, hcv.segment_subset hj (hcv.segment_subset hj hdp.2 hwd) hp⟩
    · have h2 : classOf x = 2 := h2
      omega
    · exact ⟨e, hl, hp.1⟩
  obtain ⟨e, he, hp⟩ := key
  have hτ : (x ∘ σ) ∘ (e.trans σ.symm) = x ∘ e := by funext k; simp
  have ht := ((guideline_geometry hσ).2 (e.trans σ.symm) (by rw [hτ]; exact he)).1 (e.symm j)
  rw [hτ] at ht
  unfold pathway at hp ⊢
  rw [ht] at hp
  simpa using hp

/-! ## The exit from the Thin Hexagon class -/

private theorem thin_mix {a b z z' r : P} (h : InThin a b z) (h' : InThin a b z')
    (hr : r ∈ segment ℝ z z') : InThin a b r := by
  obtain ⟨m, n, hm, hn, hmn, rfl⟩ := hr
  have e1 : sqDot (b - a) (m • z + n • z' - a) =
      m * sqDot (b - a) (z - a) + n * sqDot (b - a) (z' - a) := by
    simp only [dot_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination ((b 0 - a 0) * a 0 + (b 1 - a 1) * a 1) * hmn
  have e2 : sqCross (b - a) (m • z + n • z' - a) =
      m * sqCross (b - a) (z - a) + n * sqCross (b - a) (z' - a) := by
    simp only [cv_cross_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination ((b 0 - a 0) * a 1 - (b 1 - a 1) * a 0) * hmn
  have e3 : |m * sqCross (b - a) (z - a) + n * sqCross (b - a) (z' - a)| ≤
      m * |sqCross (b - a) (z - a)| + n * |sqCross (b - a) (z' - a)| := by
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg hm, abs_of_nonneg hn]
  have hC : 0 ≤ thinCos := by have := cs_bounds; linarith [this.1]
  have e4 := mul_le_mul_of_nonneg_left e3 hC
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨k1, k2, k3, k4, k5⟩ := h'
  unfold InThin
  simp only [e1, e2]
  have hn' : n = 1 - m := by linarith
  have j1 := mul_nonneg hm h1
  have j1' := mul_nonneg hn k1
  have j2 := mul_le_mul_of_nonneg_left h2 hm
  have j2' := mul_le_mul_of_nonneg_left k2 hn
  have j3 := mul_le_mul_of_nonneg_left h3 hm
  have j3' := mul_le_mul_of_nonneg_left k3 hn
  have j4 := mul_le_mul_of_nonneg_left h4 hm
  have j4' := mul_le_mul_of_nonneg_left k4 hn
  have j5 := mul_le_mul_of_nonneg_left h5 hm
  have j5' := mul_le_mul_of_nonneg_left k5 hn
  subst hn'
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem thin_beacon (a b : P) (n s : Bool) : InThin a b (SquareClasses.beacon a b n s) := by
  obtain ⟨c1, c2, s1, s2⟩ := cs_bounds
  have hw : 0 ≤ sqDot (b - a) (b - a) := real_inner_self_nonneg
  have e1 : sqDot (b - a) (SquareClasses.beacon a b n s - a) =
      (if n then thinCos else 1 - thinCos) * sqDot (b - a) (b - a) := by
    cases n <;> cases s <;>
      simp only [SquareClasses.beacon, dot_eq, qt0, qt1, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, Bool.false_eq_true, ↓reduceIte] <;> ring
  have e2 : sqCross (b - a) (SquareClasses.beacon a b n s - a) =
      (if s then thinSin else -thinSin) * sqDot (b - a) (b - a) := by
    cases n <;> cases s <;>
      simp only [SquareClasses.beacon, dot_eq, cv_cross_eq, qt0, qt1, PiLp.add_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Bool.false_eq_true, ↓reduceIte] <;> ring
  have e3 : |sqCross (b - a) (SquareClasses.beacon a b n s - a)| =
      thinSin * sqDot (b - a) (b - a) := by
    rw [e2, abs_mul, abs_of_nonneg hw]
    cases s <;> simp [abs_of_pos (show (0 : ℝ) < thinSin by linarith)]
  unfold InThin
  simp only [e1, e3]
  have hS := mul_nonneg (show (0 : ℝ) ≤ thinSin by linarith) hw
  have hCS := mul_nonneg (show (0 : ℝ) ≤ 1 / 4 - thinCos by linarith) hS
  have hCw := mul_nonneg (show (0 : ℝ) ≤ thinCos by linarith) hw
  have hCw' := mul_nonneg (show (0 : ℝ) ≤ 1 / 4 - thinCos by linarith) hw
  cases n <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

private theorem thin_haven (a b : P) (s : Bool) : InThin a b
    (midpoint ℝ (SquareClasses.beacon a b true s) (SquareClasses.beacon a b false s)) :=
  thin_mix (thin_beacon a b true s) (thin_beacon a b false s) (midpoint_mem_segment _ _)

private theorem thin_escape {a b z u w : P} (hab : a ≠ b) (h : EscapeOK squareVocab a b z u w) :
    InThin a b w := by
  have h' : InThin a b (w + (w - (a + foot a b w • (b - a)))) := h.2.2.2.2.1
  have hw := dot_self_pos (sub_ne_zero.2 hab.symm)
  have hf : foot a b w * sqDot (b - a) (b - a) = sqDot (b - a) (w - a) :=
    div_mul_cancel₀ _ hw.ne'
  have e1 : sqDot (b - a) (w + (w - (a + foot a b w • (b - a))) - a) = sqDot (b - a) (w - a) := by
    simp only [dot_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hf ⊢
    linear_combination -hf
  have e2 : sqCross (b - a) (w + (w - (a + foot a b w • (b - a))) - a) =
      2 * sqCross (b - a) (w - a) := by
    simp only [cv_cross_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  obtain ⟨h1, h2, h3, h4, h5⟩ := h'
  rw [e2, abs_mul, abs_two] at h3 h4 h5
  rw [e1] at h1 h2 h4 h5
  have h0 := abs_nonneg (sqCross (b - a) (w - a))
  have hC := mul_nonneg (show (0 : ℝ) ≤ thinCos by have := cs_bounds; linarith [this.1]) h0
  exact ⟨h1, h2, by linarith, by linarith, by linarith⟩

private theorem thin_plan {y d : Config 4} (h2 : InThin (y 0) (y 1) (y 2))
    (h3 : InThin (y 0) (y 1) (y 3)) (h : ThinPlan y d) :
    d 0 = y 0 ∧ d 1 = y 1 ∧ InThin (y 0) (y 1) (d 2) ∧ InThin (y 0) (y 1) (d 3) := by
  unfold ThinPlan at h
  dsimp only at h
  obtain ⟨d0, d1, h⟩ := h
  refine ⟨d0, d1, ?_⟩
  split at h
  · split at h
    · exact ⟨h.1.1, h.2.1⟩
    · exact ⟨h.1.1, by rw [h.2.2]; exact h3⟩
  · split at h
    · exact ⟨by rw [h.2.2]; exact h2, h.1.1⟩
    · split at h
      · obtain ⟨g1, g3⟩ := h
        constructor
        · rw [g1]; split
          · exact thin_haven _ _ _
          · exact h2
        · rw [g3]; split
          · exact thin_haven _ _ _
          · exact h3
      · obtain ⟨n, g1, g3, -⟩ := h
        exact ⟨by rw [g1]; exact thin_beacon _ _ _ _, by rw [g3]; exact thin_beacon _ _ _ _⟩

/-- An endpoint held in class 2 is trivial, or it is in the thin hexagon and belongs to an inner
robot. -/
private theorem held_thin {x : Config 4} (hx : Function.Injective x) (h2 : classOf x = 2)
    {j : Fin 4} {p : P} (H : Held squareVocab x j p) :
    ∃ e : Fin 4 ≃ Fin 4, InThin (x (e 0)) (x (e 1)) (x (e 2)) ∧
      InThin (x (e 0)) (x (e 1)) (x (e 3)) ∧
      (p = x j ∨ (j = e 2 ∨ j = e 3) ∧ InThin (x (e 0)) (x (e 1)) p) := by
  rcases H with ⟨w, hw, hp⟩ | ⟨-, e, hl, h⟩ | ⟨h45, -⟩
  · obtain ⟨e, d, hl, hd, hwd⟩ : PaperWaypoint x j w := (squareVocab_way_two x j hx h2).2 w hw
    rw [ite_eq_right (by omega)] at hwd
    rw [h2] at hl hd
    obtain ⟨l2, l3, -⟩ : ThinHexagon (x ∘ e) := hl
    obtain ⟨d0, d1, d2, d3⟩ := thin_plan l2 l3 hd
    refine ⟨e, l2, l3, ?_⟩
    have hp' : p ∈ segment ℝ (x j) (d (e.symm j)) :=
      (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hwd hp
    obtain ⟨k, rfl⟩ := e.surjective j
    rw [Equiv.symm_apply_apply] at hp'
    fin_cases k
    · left
      change p ∈ segment ℝ (x (e 0)) (d 0) at hp'
      rw [d0, Function.comp_apply, segment_same] at hp'
      exact hp'
    · left
      change p ∈ segment ℝ (x (e 1)) (d 1) at hp'
      rw [d1, Function.comp_apply, segment_same] at hp'
      exact hp'
    · exact Or.inr ⟨Or.inl rfl, thin_mix l2 d2 hp'⟩
    · exact Or.inr ⟨Or.inr rfl, thin_mix l3 d3 hp'⟩
  · obtain ⟨l2, l3, -⟩ : ThinHexagon (x ∘ e) := hl
    have hab : x (e 0) ≠ x (e 1) := fun hh => absurd (e.injective (hx hh)) (by decide)
    have carry : ∀ {z u : P}, InThin (x (e 0)) (x (e 1)) z →
        ThinCarry squareVocab (x (e 0)) (x (e 1)) z u p → InThin (x (e 0)) (x (e 1)) p := by
      rintro z u hz (h | ⟨-, -, h⟩)
      · exact thin_escape hab h
      · exact thin_mix hz (thin_haven _ _ _) h
    refine ⟨e, l2, l3, Or.inr ?_⟩
    rcases h with ⟨hj, h⟩ | ⟨hj, h⟩
    · exact ⟨Or.inl hj, carry l2 h⟩
    · exact ⟨Or.inr hj, carry l3 h⟩
  · have h45 : classOf x = 4 ∨ classOf x = 5 := h45
    omega

/-- After a step from class 2 to class 5 the inner robots stand on adjacent beacons. -/
private theorem exit_beacons {x : Config 4} (hx : Function.Injective x) (h2 : classOf x = 2)
    {j : Fin 4} {p q : P} (H : Held squareVocab x j p) (hq : q ∈ segment ℝ (x j) p)
    (h5 : classOf (Function.update x j q) = 5) :
    ∃ (e : Fin 4 ≃ Fin 4) (n s : Bool), Function.update x j q (e 2) =
        SquareClasses.beacon (Function.update x j q (e 0)) (Function.update x j q (e 1)) n s ∧
      Function.update x j q (e 3) =
        SquareClasses.beacon (Function.update x j q (e 0)) (Function.update x j q (e 1)) (!n) s := by
  obtain ⟨e, l2, l3, hp⟩ := held_thin hx h2 H
  have hthin : InThin (Function.update x j q (e 0)) (Function.update x j q (e 1))
      (Function.update x j q (e 2)) ∧ InThin (Function.update x j q (e 0))
      (Function.update x j q (e 1)) (Function.update x j q (e 3)) := by
    rcases hp with rfl | ⟨hj, hp⟩
    · rw [segment_same] at hq
      obtain rfl : q = x j := hq
      rw [Function.update_eq_self]
      exact ⟨l2, l3⟩
    · have hne : ∀ {i k : Fin 4}, i ≠ k → e i ≠ e k := fun h h' => h (e.injective h')
      rcases hj with rfl | rfl
      · rw [Function.update_of_ne (hne (by decide)), Function.update_of_ne (hne (by decide)),
          Function.update_self, Function.update_of_ne (hne (by decide))]
        exact ⟨thin_mix l2 hp hq, l3⟩
      · rw [Function.update_of_ne (hne (by decide)), Function.update_of_ne (hne (by decide)),
          Function.update_self, Function.update_of_ne (hne (by decide))]
        exact ⟨l2, thin_mix l3 hp hq⟩
  have h : ¬ FitsClass 2 (Function.update x j q) := not_fits_below _ (by rw [h5]; norm_num)
  by_contra hh
  exact h ⟨e, hthin.1, hthin.2, fun ⟨n, s, h1, h3⟩ => hh ⟨e, n, s, h1, h3⟩⟩

/-- The frame of the target square of the exit trapezoid. -/
private theorem exit_frame {a b : P} (hab : a ≠ b) (s : Bool) : ∃ F : Frame,
    F.toLocal b = pt exitA (-1) ∧ F.toLocal (SquareClasses.beacon a b false s) = pt 1 (-exitB) ∧
      F.toLocal (SquareClasses.beacon a b true s) = pt (-exitB) 1 ∧
      F.toLocal a = pt (-1) exitA := by
  obtain ⟨-, -, a0, -, -, hM, hB⟩ := exit_facts
  have hB' : exitB = (1 - 2 * thinCos) * (exitA + 1) - 1 := rfl
  have hM0 : exitA + 1 ≠ 0 := by linarith
  obtain ⟨g, hg, hgg, hs⟩ : ∃ g : ℝ, g = sgn s ∧ g * g = 1 ∧
      (if s then thinSin else -thinSin) = g * thinSin := by
    refine ⟨sgn s, rfl, ?_, ?_⟩ <;> cases s <;> simp [sgn]
  obtain ⟨p, hp⟩ : ∃ p, p = ((b 0 - a 0) - g * (b 1 - a 1)) / (2 * (exitA + 1)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ((b 1 - a 1) + g * (b 0 - a 0)) / (2 * (exitA + 1)) := ⟨_, rfl⟩
  have hp' : p * (2 * (exitA + 1)) = (b 0 - a 0) - g * (b 1 - a 1) := by
    rw [hp]; field_simp
  have hq' : q * (2 * (exitA + 1)) = (b 1 - a 1) + g * (b 0 - a 0) := by
    rw [hq]; field_simp
  -- the main diagonal in the new axes
  have d0 : b 0 - a 0 = (exitA + 1) * (p + g * q) := by
    linear_combination (-1 / 2) * hp' - g / 2 * hq' + (-(b 0 - a 0) / 2) * hgg
  have d1 : b 1 - a 1 = (exitA + 1) * (q - g * p) := by
    linear_combination (-1 / 2) * hq' + g / 2 * hp' + (-(b 1 - a 1) / 2) * hgg
  have hpq : 0 < p ^ 2 + q ^ 2 := by
    by_contra hh
    have p0 : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    have q0 : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    refine hab (P_ext ?_ ?_)
    · rw [p0, q0] at d0; linarith
    · rw [p0, q0] at d1; linarith
  obtain ⟨o, ho0, ho1⟩ : ∃ o : P, o 0 = b 0 - exitA * p - g * q ∧ o 1 = b 1 - exitA * q + g * p :=
    ⟨pt _ _, pt0 _ _, pt1 _ _⟩
  have hr2 : √(p ^ 2 + q ^ 2) ^ 2 = p ^ 2 + q ^ 2 := Real.sq_sqrt hpq.le
  have key : ∀ (z : P) (m n : ℝ), z 0 = o 0 + m * p - n * (g * q) →
      z 1 = o 1 + m * q + n * (g * p) →
      (tFrame o p q _ (Real.sqrt_pos.2 hpq) hr2 s).toLocal z = pt m n := by
    intro z m n h0 h1
    obtain ⟨t0, t1⟩ := tf_coord o p q _ (Real.sqrt_pos.2 hpq) hr2 s z
    apply P_ext
    · rw [t0, pt0, div_eq_iff hpq.ne', h0, h1]; ring
    · rw [t1, pt1, div_eq_iff hpq.ne', h0, h1, ← hg]
      linear_combination (n * (p ^ 2 + q ^ 2)) * hgg
  refine ⟨_, key b _ _ ?_ ?_, key _ _ _ ?_ ?_, key _ _ _ ?_ ?_, key a _ _ ?_ ?_⟩
  · rw [ho0]; ring
  · rw [ho1]; ring
  · rw [ho0]
    simp only [SquareClasses.beacon, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      qt0, Bool.false_eq_true, ↓reduceIte, hs]
    linear_combination -thinCos * d0 - g * thinSin * d1 + thinSin * (exitA + 1) * p * hgg + p * hM -
      g * q * hM - g * q * hB'
  · rw [ho1]
    simp only [SquareClasses.beacon, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      qt1, Bool.false_eq_true, ↓reduceIte, hs]
    linear_combination -thinCos * d1 + g * thinSin * d0 + thinSin * (exitA + 1) * q * hgg + q * hM +
      g * p * hM + g * p * hB'
  · rw [ho0]
    simp only [SquareClasses.beacon, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      qt0, ↓reduceIte, hs]
    linear_combination (thinCos - 1) * d0 - g * thinSin * d1 + thinSin * (exitA + 1) * p * hgg + p * hM +
      p * hB' - g * q * hM
  · rw [ho1]
    simp only [SquareClasses.beacon, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      qt1, ↓reduceIte, hs]
    linear_combination (thinCos - 1) * d1 + g * thinSin * d0 + thinSin * (exitA + 1) * q * hgg + q * hM +
      q * hB' + g * p * hM
  · rw [ho0]; linear_combination -d0
  · rw [ho1]; linear_combination -d1

private theorem frame_cls (F : Frame) (x : Config 4) (σ : Fin 4 ≃ Fin 4) {y : Config 4}
    (hy : ∀ i, y i = F.toLocal (x (σ i)) - 0) : classOf y = classOf x := by
  have : y = fun i => F.toLocal ((x ∘ σ) i) - 0 := funext hy
  rw [this, classOf_frame]
  exact squareVocab_ok.cls_perm x σ

/-- After the exit the robots stay in the box of a fixed frame until the class is 1. -/
private theorem box_run {act : Finset P → P} {r : MotionRun act} (hr : GoodRun squareVocab act r)
    {F : Frame} {σ : Fin 4 ≃ Fin 4} {s : ℕ} (h5 : classOf (r.pos s) = 5)
    (h0 : ∀ i, pinNf exitA (-exitB) exitB (-exitA) i = F.toLocal (r.pos s (σ i)) - 0) :
    ∀ t ≥ s, classOf (r.pos t) = 1 ∨ classOf (r.pos t) ≤ 5 ∧ classOf (r.pos t) ≠ 2 ∧
      ∃ a b c e, ExitBox a b c e ∧ ∀ i, pinNf a (-b) c (-e) i = F.toLocal (r.pos t (σ i)) - 0 := by
  obtain ⟨b0, -, a0, -⟩ := exit_facts
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact Or.inr ⟨h5.le, by omega, exitA, exitB, exitB, exitA,
      ⟨⟨a0, le_rfl⟩, ⟨b0, le_rfl⟩, ⟨b0, le_rfl⟩, ⟨a0, le_rfl⟩⟩, h0⟩
  | succ t _ ih =>
    have hinj : Function.Injective (r.state t).pos := hr.2.1 t
    have hstep := step_held (r.step t) (hr.2.2 t)
    change classOf (r.state t).pos = 1 ∨ classOf (r.state t).pos ≤ 5 ∧
      classOf (r.state t).pos ≠ 2 ∧ ∃ a b c e, ExitBox a b c e ∧
        ∀ i, pinNf a (-b) c (-e) i = F.toLocal ((r.state t).pos (σ i)) - 0 at ih
    change classOf (r.state (t + 1)).pos = 1 ∨ classOf (r.state (t + 1)).pos ≤ 5 ∧
      classOf (r.state (t + 1)).pos ≠ 2 ∧ ∃ a b c e, ExitBox a b c e ∧
        ∀ i, pinNf a (-b) c (-e) i = F.toLocal ((r.state (t + 1)).pos (σ i)) - 0
    rcases hstep with he | ⟨j, p, q, hp, hq, he⟩
    · rw [he]; exact ih
    have hinj' : Function.Injective (r.state (t + 1)).pos := hr.2.1 (t + 1)
    rw [he] at hinj' ⊢
    have hrange := (squareVocab_ok.cls_range _ hinj').1
    change 1 ≤ classOf (Function.update (r.state t).pos j q) at hrange
    generalize (r.state t).pos = x at *
    by_cases h1 : classOf x = 1
    · left
      have := (squareVocab_step_one x j p q hinj h1 hp hq).2
      change classOf (Function.update x j q) ≤ 1 ∨ _ at this
      omega
    obtain ⟨hle, hn2, a, b, c, e, hbox, hy⟩ := ih.resolve_left h1
    have hcy := frame_cls F x σ hy
    have hx1 := (squareVocab_ok.cls_range _ hinj).1
    change 1 ≤ classOf x at hx1
    have hn3 : classOf x ≠ 3 := fun h3 => by
      have := (classOf_valid hinj).2.2
      rw [h3] at this
      obtain ⟨-, -, hv⟩ := classOf_valid (x := pinNf a (-b) c (-e)) (by
        intro i k hik
        rw [hy i, hy k] at hik
        exact σ.injective (hinj (cf_inj F 0 hik)))
      rw [hcy, h3] at hv
      exact box_not_three hbox hv
    have h45 : classOf x = 4 ∨ classOf x = 5 := by omega
    have hs : 0 < a + b + c + e := by
      obtain ⟨⟨ha, -⟩, ⟨hb, -⟩, ⟨hc, -⟩, ⟨he, -⟩⟩ := hbox
      by_contra hh
      have a1 : a = 0 := by linarith
      have b1 : b = 0 := by linarith
      have c1 : c = 0 := by linarith
      have e1 : e = 0 := by linarith
      subst a1 b1 c1 e1
      refine h1 (hcy ▸ ?_)
      by_contra hne
      have := (classOf_spec (Or.inl square_fits_one)).1
      exact not_fits_below _ (j := 1) (by omega) square_fits_one
    have hl := box_label hbox hs
    have hlx : SquareLabelling (x ∘ σ) := (frame_squareLabelling F 0 (x := x ∘ σ) hy).1 hl
    have hpath := held_path hinj h45 hp hlx
    obtain ⟨k, rfl⟩ := σ.surjective j
    rw [Equiv.symm_apply_apply] at hpath
    have hqp : q ∈ pathway (x ∘ σ) k :=
      (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hpath hq
    have hqy : F.toLocal q - 0 ∈ pathway (pinNf a (-b) c (-e)) k := by
      unfold pathway
      rw [cf_vt F 0 (x := x ∘ σ) hy (cf_hX hlx) k, hy k]
      exact (cf_seg F 0 _ _ _).2 hqp
    obtain ⟨a', b', c', e', hbox', hu⟩ := box_step hbox hs k hqy
    have hy' : ∀ i, pinNf a' (-b') c' (-e') i =
        F.toLocal (Function.update x (σ k) q (σ i)) - 0 := by
      intro i
      rw [← hu]
      by_cases hi : i = k
      · subst hi; simp
      · rw [Function.update_of_ne hi, Function.update_of_ne (σ.injective.ne hi)]
        exact hy i
    have hcy' := frame_cls F _ σ hy'
    right
    refine ⟨?_, ?_, a', b', c', e', hbox', hy'⟩
    · rcases h45 with h | h
      · have := (squareVocab_step_four x _ p q hinj h hp hq).2
        change classOf (Function.update x (σ k) q) ≤ 4 ∨ _ at this
        omega
      · have := (squareVocab_step_five x _ p q hinj h hp hq).2
        change classOf (Function.update x (σ k) q) ≤ 5 ∨ _ at this
        omega
    · intro h2
      have hf : FitsClass 2 (pinNf a' (-b') c' (-e')) := by
        have hv := (classOf_spec (x := pinNf a' (-b') c' (-e'))
          (by have := classOf_valid (x := pinNf a' (-b') c' (-e')) (by
                intro i k' hik
                rw [hy' i, hy' k'] at hik
                exact σ.injective (hinj' (cf_inj F 0 hik)))
              rw [hcy', h2] at this
              exact Or.inr (Or.inl this.2.2))).2.2
        rwa [hcy', h2] at hv
      obtain ⟨rfl, rfl, rfl, rfl⟩ := box_not_two hbox' hf
      have := frame_cls F _ σ h0
      omega

/-- **No return to the Thin Hexagon.** In a run of the repaired program, after a step from class 2
(Thin Hexagon) to class 5 (Scissors) the class is never 2 again. -/
theorem squareVocab_exitOnce : ExitOnce squareVocab := by
  intro act r hr s h2 h5 t ht
  change classOf (r.pos s) = 2 at h2
  change classOf (r.pos (s + 1)) = 5 at h5
  change classOf (r.pos t) ≠ 2
  have hinj' := hr.2.1 (s + 1)
  obtain ⟨F, σ, h0⟩ : ∃ (F : Frame) (σ : Fin 4 ≃ Fin 4),
      ∀ i, pinNf exitA (-exitB) exitB (-exitA) i = F.toLocal (r.pos (s + 1) (σ i)) - 0 := by
    rcases step_held (r.step s) (hr.2.2 s) with he | ⟨j, p, q, hp, hq, he⟩
    · have : r.pos (s + 1) = r.pos s := he
      rw [this] at h5; omega
    have he : r.pos (s + 1) = Function.update (r.pos s) j q := he
    rw [he] at h5 hinj' ⊢
    obtain ⟨e, n, side, e2, e3⟩ := exit_beacons (hr.2.1 s) h2 hp hq h5
    have hab : Function.update (r.pos s) j q (e 0) ≠ Function.update (r.pos s) j q (e 1) :=
      fun hh => absurd (e.injective (hinj' hh)) (by decide)
    obtain ⟨F, f0, f1, f2, f3⟩ := exit_frame hab side
    cases n
    · refine ⟨F, (⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩ : Fin 4 ≃ Fin 4).trans e,
        fun i => ?_⟩
      rw [sub_zero]
      fin_cases i
      · exact f0.symm
      · exact f1.symm.trans (congrArg _ e2.symm)
      · exact f2.symm.trans (congrArg _ e3.symm)
      · exact (f3.trans (congrArg (pt (-1)) (neg_neg exitA).symm)).symm
    · refine ⟨F, (⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩ : Fin 4 ≃ Fin 4).trans e,
        fun i => ?_⟩
      rw [sub_zero]
      fin_cases i
      · exact f0.symm
      · exact f1.symm.trans (congrArg _ e3.symm)
      · exact f2.symm.trans (congrArg _ e2.symm)
      · exact (f3.trans (congrArg (pt (-1)) (neg_neg exitA).symm)).symm
  rcases box_run hr h5 h0 t ht with h | h
  · omega
  · exact h.2.1

/-! ## Class 1: destinations in normal form -/

/-- The four destinations relative to the crossing point. -/
noncomputable def squareDir (w₀ w₁ : P) : Fin 4 → P := ![w₀, w₁, -w₀, -w₁]

/-- An Orthogonal configuration in normal form: robot `e i` is at `c + s i • squareDir w₀ w₁ i`,
with `0 ≤ s i ≤ 1` and `s i = 1` for some `i`. Its destination is `c + squareDir w₀ w₁ i`. -/
structure SquareForm (x : Config 4) (e : Fin 4 ≃ Fin 4) (c w₀ w₁ : P) (s : Fin 4 → ℝ) : Prop where
  pos : ∀ i, x (e i) = c + s i • squareDir w₀ w₁ i
  s0 : ∀ i, 0 ≤ s i
  s1 : ∀ i, s i ≤ 1
  att : ∃ i, s i = 1
  ne : w₀ ≠ 0
  norm : ‖w₁‖ = ‖w₀‖
  perp : sqDot w₀ w₁ = 0

private theorem dir_norm {x : Config 4} {e : Fin 4 ≃ Fin 4} {c w₀ w₁ : P} {s : Fin 4 → ℝ}
    (h : SquareForm x e c w₀ w₁ s) (i : Fin 4) : ‖squareDir w₀ w₁ i‖ = ‖w₀‖ := by
  fin_cases i
  · rfl
  · exact h.norm
  · exact norm_neg w₀
  · exact (norm_neg w₁).trans h.norm

private theorem form_dist {x : Config 4} {e : Fin 4 ≃ Fin 4} {c w₀ w₁ : P} {s : Fin 4 → ℝ}
    (h : SquareForm x e c w₀ w₁ s) (i : Fin 4) : dist (x (e i)) c = s i * ‖w₀‖ := by
  rw [h.pos i, dist_eq_norm, add_sub_cancel_left, norm_smul, dir_norm h, Real.norm_eq_abs,
    abs_of_nonneg (h.s0 i)]

/-- A move towards the destination keeps the normal form. -/
private theorem form_move {x : Config 4} {e : Fin 4 ≃ Fin 4} {c w₀ w₁ : P} {s : Fin 4 → ℝ}
    (h : SquareForm x e c w₀ w₁ s) (k : Fin 4) {q : P}
    (hq : q ∈ segment ℝ (x (e k)) (c + squareDir w₀ w₁ k)) :
    ∃ s', SquareForm (Function.update x (e k) q) e c w₀ w₁ s' := by
  obtain ⟨m, n, hm, hn, hmn, rfl⟩ := hq
  have hk0 := h.s0 k
  have hk1 := h.s1 k
  have hms := mul_nonneg hm hk0
  have hms' := mul_le_mul_of_nonneg_left hk1 hm
  refine ⟨Function.update s k (m * s k + n), fun i => ?_, fun i => ?_, fun i => ?_, ?_, h.ne,
    h.norm, h.perp⟩
  · by_cases hi : i = k
    · subst hi
      rw [Function.update_self, Function.update_self, h.pos i]
      have : n = 1 - m := by linarith
      subst this
      module
    · rw [Function.update_of_ne hi, Function.update_of_ne (e.injective.ne hi)]
      exact h.pos i
  · by_cases hi : i = k
    · rw [hi, Function.update_self]; linarith
    · rw [Function.update_of_ne hi]; exact h.s0 i
  · by_cases hi : i = k
    · rw [hi, Function.update_self]; linarith
    · rw [Function.update_of_ne hi]; exact h.s1 i
  · obtain ⟨i, hi⟩ := h.att
    refine ⟨i, ?_⟩
    by_cases hik : i = k
    · subst hik; rw [Function.update_self, hi]; linarith
    · rw [Function.update_of_ne hik]; exact hi

private theorem form_sum {x : Config 4} {e : Fin 4 ≃ Fin 4} {c w₀ w₁ : P} {s : Fin 4 → ℝ}
    (h : SquareForm x e c w₀ w₁ s) (c' : P) : ∑ j, dist (x j) c ≤ ∑ j, dist (x j) c' ∧
      (∑ j, dist (x j) c' ≤ ∑ j, dist (x j) c → c' = c) := by
  have hsum : ∀ d : P, ∑ j, dist (x j) d =
      dist (x (e 0)) d + dist (x (e 1)) d + dist (x (e 2)) d + dist (x (e 3)) d := fun d => by
    rw [← Equiv.sum_comp e, Fin.sum_univ_four]
  have p0 : x (e 0) = c + s 0 • w₀ := h.pos 0
  have p1 : x (e 1) = c + s 1 • w₁ := h.pos 1
  have p2 : x (e 2) = c + s 2 • -w₀ := h.pos 2
  have p3 : x (e 3) = c + s 3 • -w₁ := h.pos 3
  have d02 : dist (x (e 0)) (x (e 2)) = (s 0 + s 2) * ‖w₀‖ := by
    rw [p0, p2, dist_eq_norm, show c + s 0 • w₀ - (c + s 2 • -w₀) = (s 0 + s 2) • w₀ by module,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (h.s0 0) (h.s0 2))]
  have d13 : dist (x (e 1)) (x (e 3)) = (s 1 + s 3) * ‖w₀‖ := by
    rw [p1, p3, dist_eq_norm, show c + s 1 • w₁ - (c + s 3 • -w₁) = (s 1 + s 3) • w₁ by module,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (h.s0 1) (h.s0 3)), h.norm]
  have t02 := dist_triangle_right (x (e 0)) (x (e 2)) c'
  have t13 := dist_triangle_right (x (e 1)) (x (e 3)) c'
  rw [hsum c, hsum c', form_dist h, form_dist h, form_dist h, form_dist h]
  refine ⟨by linarith, fun hle => ?_⟩
  have s02 : c' ∈ segment ℝ (x (e 0)) (x (e 2)) := by
    rw [mem_segment_iff_wbtw, ← dist_add_dist_eq_iff, dist_comm c']
    linarith
  have s13 : c' ∈ segment ℝ (x (e 1)) (x (e 3)) := by
    rw [mem_segment_iff_wbtw, ← dist_add_dist_eq_iff, dist_comm c']
    linarith
  obtain ⟨m, n, -, -, hmn, h02⟩ := s02
  obtain ⟨m', n', -, -, hmn', h13⟩ := s13
  have g1 : c' - c = (m * s 0 - n * s 2) • w₀ := by
    have : n = 1 - m := by linarith
    subst this
    rw [← h02, p0, p2]; module
  have g2 : c' - c = (m' * s 1 - n' * s 3) • w₁ := by
    have : n' = 1 - m' := by linarith
    subst this
    rw [← h13, p1, p3]; module
  have h0 : sqDot (c' - c) (c' - c) = 0 := by
    nth_rewrite 1 [g1]
    have hp : inner ℝ w₀ w₁ = 0 := h.perp
    rw [g2, sqDot, inner_smul_left, inner_smul_right, hp, mul_zero, mul_zero]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

/-- The destinations of an Orthogonal configuration do not depend on the labelling. -/
private theorem form_unique {x : Config 4} (hx : Function.Injective x) {e e' : Fin 4 ≃ Fin 4}
    {c w₀ w₁ c' w₀' w₁' : P} {s s' : Fin 4 → ℝ} (h : SquareForm x e c w₀ w₁ s)
    (h' : SquareForm x e' c' w₀' w₁' s') (j : Fin 4) :
    c' + squareDir w₀' w₁' (e'.symm j) = c + squareDir w₀ w₁ (e.symm j) := by
  obtain rfl : c' = c := (form_sum h c').2 (form_sum h' c).1
  have hw : 0 < ‖w₀‖ := norm_pos_iff.2 h.ne
  have hw' : 0 < ‖w₀'‖ := norm_pos_iff.2 h'.ne
  have hle : ∀ {e : Fin 4 ≃ Fin 4} {w₀ w₁ : P} {s : Fin 4 → ℝ}, SquareForm x e c' w₀ w₁ s →
      ∀ j, dist (x j) c' ≤ ‖w₀‖ := by
    intro e w₀ w₁ s h j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [form_dist h]
    exact mul_le_of_le_one_left (norm_nonneg _) (h.s1 i)
  have hn : ‖w₀'‖ = ‖w₀‖ := by
    obtain ⟨i, hi⟩ := h.att
    obtain ⟨i', hi'⟩ := h'.att
    have a1 := hle h (e' i')
    have a2 := hle h' (e i)
    rw [form_dist h', hi', one_mul] at a1
    rw [form_dist h, hi, one_mul] at a2
    exact le_antisymm a1 a2
  have off : ∀ j, x j ≠ c' → squareDir w₀' w₁' (e'.symm j) = squareDir w₀ w₁ (e.symm j) := by
    intro j hj
    have p1 := h.pos (e.symm j)
    have p2 := h'.pos (e'.symm j)
    have q1 := form_dist h (e.symm j)
    have q2 := form_dist h' (e'.symm j)
    rw [Equiv.apply_symm_apply] at p1 p2 q1 q2
    have hs : s' (e'.symm j) = s (e.symm j) := by
      rw [hn] at q2
      exact mul_right_cancel₀ hw.ne' (q2.symm.trans q1)
    have hs0 : s (e.symm j) ≠ 0 := by
      intro h0
      rw [h0, zero_smul, add_zero] at p1
      exact hj p1
    rw [hs] at p2
    exact smul_right_injective P hs0 (add_left_cancel (p2.symm.trans p1))
  have zero : ∀ (e : Fin 4 ≃ Fin 4) (w₀ w₁ : P), ∑ j, squareDir w₀ w₁ (e.symm j) = 0 := by
    intro e w₀ w₁
    rw [Equiv.sum_comp e.symm (squareDir w₀ w₁), Fin.sum_univ_four]
    change w₀ + w₁ + -w₀ + -w₁ = 0
    abel
  congr 1
  by_cases hj : x j = c'
  · have e1 := zero e w₀ w₁
    have e2 := zero e' w₀' w₁'
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at e1 e2
    have e3 : ∑ k ∈ Finset.univ.erase j, squareDir w₀' w₁' (e'.symm k) =
        ∑ k ∈ Finset.univ.erase j, squareDir w₀ w₁ (e.symm k) :=
      Finset.sum_congr rfl fun k hk => off k fun hh =>
        (Finset.ne_of_mem_erase hk) (hx (hh.trans hj.symm))
    rw [e3] at e2
    exact add_right_cancel (e2.trans e1.symm)
  · exact off j hj

/-- A nominal plan of class 1 in normal form. -/
private theorem form_of_plan {x d : Config 4} {e : Fin 4 ≃ Fin 4} (hx : Function.Injective x)
    (ho : Orthogonal (x ∘ e)) (hd : OrthogonalPlan (x ∘ e) d) :
    ∃ c w₀ w₁ s, SquareForm x e c w₀ w₁ s ∧ ∀ i, d i = c + squareDir w₀ w₁ i := by
  obtain ⟨c, h02, h13, ρ, hle, ⟨m, hm⟩, hdir⟩ := hd
  have hy : Function.Injective (x ∘ e) := hx.comp e.injective
  have hperp : sqDot ((x ∘ e) 2 - (x ∘ e) 0) ((x ∘ e) 3 - (x ∘ e) 1) = 0 := ho.1
  have hpos : ∀ i, x (e i) = (x ∘ e) i := fun _ => rfl
  generalize x ∘ e = y at *
  have hseg : ∀ i : Fin 4, c ∈ segment ℝ (y i) (y (i + 2)) := by
    intro i
    fin_cases i
    exacts [h02, h13, segment_symm ℝ (y 0) (y 2) ▸ h02, segment_symm ℝ (y 1) (y 3) ▸ h13]
  have h22 : ∀ i : Fin 4, i + 2 ≠ i := by decide
  -- every destination leaves `c` in the direction of the diagonal
  have dirn : ∀ i, ∃ l : ℝ, 0 < l ∧ d i - c = l • (y i - y (i + 2)) := by
    intro i
    obtain ⟨t, ht, h1, -⟩ := hdir i
    by_cases hi : y i = c
    · rw [ite_eq_left hi] at h1
      exact ⟨t, ht, by rw [h1, hi]; module⟩
    · rw [ite_eq_right hi] at h1
      obtain ⟨a, b, -, hb, hab, hc⟩ := hseg i
      have hb0 : b ≠ 0 := by
        rintro rfl
        apply hi
        rw [← hc, show a = 1 by linarith]; module
      refine ⟨t * b, mul_pos ht (lt_of_le_of_ne hb hb0.symm), ?_⟩
      have : a = 1 - b := by linarith
      subst this
      rw [h1, ← hc]; module
  have hnorm : ∀ i, ‖d i - c‖ = ρ := fun i => by
    obtain ⟨t, -, -, h2⟩ := hdir i
    rw [← h2, dist_eq_norm]
  have opp : ∀ i, i + 2 + 2 = i → d (i + 2) - c = -(d i - c) := by
    intro i h4
    obtain ⟨l, hl, e1⟩ := dirn i
    obtain ⟨l', hl', e2⟩ := dirn (i + 2)
    rw [h4] at e2
    have hv : 0 < ‖y i - y (i + 2)‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 fun hh => h22 i (hy hh).symm)
    have n1 := hnorm i
    have n2 := hnorm (i + 2)
    rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos hl] at n1
    rw [e2, norm_smul, Real.norm_eq_abs, abs_of_pos hl', norm_sub_rev] at n2
    have : l' = l := mul_right_cancel₀ hv.ne' (n2.trans n1.symm)
    rw [e1, e2, this]; module
  have hdd : ∀ i, d i = c + squareDir (d 0 - c) (d 1 - c) i := by
    intro i
    fin_cases i
    · change d 0 = c + (d 0 - c); abel
    · change d 1 = c + (d 1 - c); abel
    · change d 2 = c + -(d 0 - c)
      rw [← opp 0 (by decide)]; change d 2 = c + (d 2 - c); abel
    · change d 3 = c + -(d 1 - c)
      rw [← opp 1 (by decide)]; change d 3 = c + (d 3 - c); abel
  have hρ : 0 < ρ := by
    obtain ⟨l, hl, e1⟩ := dirn 0
    rw [← hnorm 0, e1]
    exact norm_pos_iff.2 (smul_ne_zero hl.ne' (sub_ne_zero.2 fun hh => h22 0 (hy hh).symm))
  have hs : ∀ i, ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ y i = c + s • (d i - c) := by
    intro i
    obtain ⟨t, ht, h1, h2⟩ := hdir i
    by_cases hi : y i = c
    · exact ⟨0, le_rfl, zero_le_one, by rw [hi]; module⟩
    · rw [ite_eq_right hi] at h1
      have e1 : d i - c = t • (y i - c) := by rw [h1]; module
      refine ⟨t⁻¹, (inv_pos.2 ht).le, inv_le_one_of_one_le₀ ?_, ?_⟩
      · have n1 := hnorm i
        rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at n1
        have n2 := hle i
        rw [dist_eq_norm, ← n1] at n2
        have hv : 0 < ‖y i - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hi)
        exact le_of_mul_le_mul_right (by rw [one_mul]; exact n2) hv
      · rw [e1, smul_smul, inv_mul_cancel₀ ht.ne']; module
  choose s s0 s1 hs using hs
  refine ⟨c, d 0 - c, d 1 - c, s, ⟨fun i => ?_, s0, s1, ⟨m, ?_⟩, ?_, ?_, ?_⟩, hdd⟩
  · rw [hpos, hs i]
    congr 2
    nth_rewrite 1 [hdd i]
    abel
  · have : dist (y m) c = s m * ρ := by
      nth_rewrite 1 [hs m]
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hnorm, Real.norm_eq_abs,
        abs_of_nonneg (s0 m)]
    rw [hm] at this
    exact mul_right_cancel₀ hρ.ne' (by rw [one_mul]; exact this.symm)
  · exact norm_pos_iff.1 (by rw [hnorm]; exact hρ)
  · rw [hnorm, hnorm]
  · obtain ⟨l, -, e1⟩ := dirn 0
    obtain ⟨l', -, e2⟩ := dirn 1
    have : sqDot (y 0 - y (0 + 2)) (y 1 - y (1 + 2)) = 0 := by
      have e3 : sqDot (y 0 - y 2) (y 1 - y 3) = sqDot (y 2 - y 0) (y 3 - y 1) := by
        simp only [dot_eq, PiLp.sub_apply]; ring
      exact e3.trans hperp
    have hp : inner ℝ (y 0 - y (0 + 2)) (y 1 - y (1 + 2)) = 0 := this
    rw [e1, e2, sqDot, inner_smul_left, inner_smul_right, hp, mul_zero, mul_zero]

/-- The destinations of a normal form are the vertices of a square. -/
private theorem form_regular {x : Config 4} {e : Fin 4 ≃ Fin 4} {c w₀ w₁ : P} {s : Fin 4 → ℝ}
    (h : SquareForm x e c w₀ w₁ s) :
    IsRegularPolygon (fun j => c + squareDir w₀ w₁ (e.symm j)) := by
  have hor : w₁ = quarterTurn w₀ ∨ w₁ = -quarterTurn w₀ := by
    have hn := dot_self_pos h.ne
    have h1 : sqDot w₁ w₁ = sqDot w₀ w₀ := by
      simp only [sqDot, real_inner_self_eq_norm_sq, h.norm]
    have h2 := h.perp
    obtain ⟨l, hl⟩ : ∃ l, l = sqDot w₁ (quarterTurn w₀) / sqDot w₀ w₀ := ⟨_, rfl⟩
    have hl' : l * sqDot w₀ w₀ = sqDot w₁ (quarterTurn w₀) := by
      rw [hl, div_mul_cancel₀ _ hn.ne']
    have e1 : w₁ = l • quarterTurn w₀ := by
      refine eq_of_dots h.ne ?_ ?_ <;>
        simp only [dot_eq, PiLp.smul_apply, smul_eq_mul, qt0, qt1] at h2 hl' ⊢
      · linear_combination h2
      · linear_combination -hl'
    have e2 : (l - 1) * (l + 1) = 0 := by
      have : (l * l) * sqDot w₀ w₀ = 1 * sqDot w₀ w₀ := by
        rw [one_mul]
        refine Eq.trans ?_ h1
        rw [e1]
        simp only [dot_eq, PiLp.smul_apply, smul_eq_mul, qt0, qt1]; ring
      have := mul_right_cancel₀ hn.ne' this
      linarith
    rcases mul_eq_zero.1 e2 with h3 | h3
    · left; rw [e1, show l = 1 by linarith, one_smul]
    · right; rw [e1, show l = -1 by linarith, neg_one_smul]
  rcases hor with hv | hv
  · refine reg_of c w₀ h.ne e ?_ ?_ ?_ ?_ <;> rw [Equiv.symm_apply_apply]
    · rfl
    · change c + w₁ = _; rw [hv]
    · change c + -w₀ = _; abel
    · change c + -w₁ = _; rw [hv]; abel
  · refine reg_of c w₀ h.ne ((Equiv.neg (Fin 4)).trans e) ?_ ?_ ?_ ?_ <;>
      rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    · rfl
    · change c + -w₁ = _; rw [hv, neg_neg]
    · change c + -w₀ = _; abel
    · change c + w₁ = _; rw [hv]; abel

/-- In class 1 every waypoint is the destination of a normal form. -/
private theorem way_form {x : Config 4} (hx : Function.Injective x) (h1 : classOf x = 1)
    {i : Fin 4} {w : P} (hw : Way squareVocab x i w) : ∃ e c w₀ w₁ s,
      SquareForm x e c w₀ w₁ s ∧ w = c + squareDir w₀ w₁ (e.symm i) := by
  rcases hw with ⟨-, h⟩ | ⟨h, -⟩
  · obtain ⟨e, d, hl, hd, hwd⟩ : PaperWaypoint x i w := h
    rw [ite_eq_left h1] at hwd
    rw [h1] at hl hd
    obtain ⟨c, w₀, w₁, s, hf, hdd⟩ := form_of_plan hx hl hd
    exact ⟨e, c, w₀, w₁, s, hf, by rw [hwd, hdd]⟩
  · exact absurd h1 h

/-- As long as the class is 1, the destinations do not change. -/
private theorem form_run {act : Finset P → P} {r : MotionRun act}
    (hr : GoodRun squareVocab act r) {T : ℕ} (h1 : ∀ t ≥ T, classOf (r.pos t) = 1)
    {e : Fin 4 ≃ Fin 4} {c w₀ w₁ : P} {s : Fin 4 → ℝ}
    (h : SquareForm (r.pos T) e c w₀ w₁ s) :
    ∀ t ≥ T, ∃ s', SquareForm (r.pos t) e c w₀ w₁ s' := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact ⟨s, h⟩
  | succ t ht ih =>
    obtain ⟨s', hs⟩ := ih
    rcases step_held (r.step t) (hr.2.2 t) with he | ⟨j, p, q, hp, hq, he⟩
    · have : r.pos (t + 1) = r.pos t := he
      rw [this]; exact ⟨s', hs⟩
    have he : r.pos (t + 1) = Function.update (r.pos t) j q := he
    have hc : classOf (r.pos t) = 1 := h1 t ht
    rw [he]
    rcases hp with ⟨w, hw, hp⟩ | ⟨h2, -⟩ | ⟨h45, -⟩
    · obtain ⟨e', c', w₀', w₁', s'', hf, rfl⟩ := way_form (hr.2.1 t) hc hw
      rw [form_unique (hr.2.1 t) hs hf] at hp
      obtain ⟨k, rfl⟩ := e.surjective j
      rw [Equiv.symm_apply_apply] at hp
      exact form_move hs k
        ((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hp hq)
    · exact absurd (hc.symm.trans h2) (by norm_num)
    · have h45 : classOf (r.pos t) = 4 ∨ classOf (r.pos t) = 5 := h45
      omega

/-- **The final square.** In a run of the repaired program that is in class 1 (Orthogonal) from
time `T` on, the waypoints from `T` on are the vertices of one fixed square. -/
theorem squareVocab_finishOne : FinishOne squareVocab := by
  intro act r hr _ T h1
  have h1 : ∀ t ≥ T, classOf (r.pos t) = 1 := h1
  have hT := h1 T le_rfl
  obtain ⟨e, d, hl, hd⟩ := paper_plan_exists (hr.2.1 T)
  rw [hT] at hl hd
  obtain ⟨c, w₀, w₁, s, hf, -⟩ := form_of_plan (hr.2.1 T) hl hd
  refine ⟨T, le_rfl, _, form_regular hf, fun t ht i w hw => ?_⟩
  obtain ⟨s', hs⟩ := form_run hr h1 hf t ht
  obtain ⟨e', c', w₀', w₁', s'', hf', rfl⟩ := way_form (hr.2.1 t) (h1 t ht) hw
  exact form_unique (hr.2.1 t) hs hf' i

end MobilityMatters.Survey.UniformCircleFormation.SquarePolicyTwo
