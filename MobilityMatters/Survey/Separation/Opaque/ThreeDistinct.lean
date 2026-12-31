module

public import MobilityMatters.Survey.Separation.Opaque.RevisedThree
public import MobilityMatters.Survey.Separation.Opaque.StageGrid

@[expose] public section

/-!
# Separation of opaque robots in SSYNC: the third revision never brings two robots to one point

Hub task #6995.  `Stages.KeepsDistinct` for `RevisedThree.revStep3`, the step of the third revision of **the
revised program** (`Opaque/RevisedThree.lean`), is **true**, for every number of robots, every palette, every
set of active robots and every sign of the frames.  Source: [Pyati2026Separation], Theorem 1 with its words
"without collision", p. 23 (arXiv version 2510.22434; the journal version was not read).  This is a result about
our revised program, never about the algorithm as printed.  Theorem 1 is not proved here, no stage lemma is, and
no survey row is booked.

| source | Lean name | status |
|---|---|---|
| "without collision", p. 23, at the ends of the moves, for the third revision | `keepsDistinct_revStep3` | PROVED, no hypothesis besides those inside `KeepsDistinct`: every colour is on two robots (not used), signs `1` or `-1`, distinct robots |
| every target of the rule is of one of five kinds | `Kind3`, `rule_kind`, `dest_kind` | PROVED, hypotheses: the palette is not empty, distinct robots; for `dest_kind` also a sign `1` or `-1` |
| two robots with one target are one robot | `kind3_ne` | PROVED, hypotheses: the palette is not empty, distinct robots, both targets are of a kind |
| short moves: a new column within a third of the gap, and a height between the neighbours of the old column | `Short`, `rise_short`, `lift_short`, `slide_short`, `land_short`, `dive_short`, `mid_kind` | PROVED, hypotheses: the ends are in sight and in order, the observer's place is free, and what the case of the rule says; for `dive_short` and `mid_kind` the palette is not empty |
| the strip of a dive (R18) | `dive_strip` | PROVED, hypotheses: the palette is not empty, the ends are in order, a legal view, the observer has to go inside |
| stages 3 to 5, pp. 10-15: every long move has the properties `Prot` | `Reads.act_prot` | PROVED, hypotheses: the palette is not empty; `Reads`: the observer sees the two ends and, between them, exactly the robots of the lower semicircle; fewer robots than grid points |
| two robots with one pair of ends have different targets | `prot_ne` | PROVED, hypotheses: the palette is not empty; different places on the lower semicircle; fewer robots than grid points; both targets have the properties `Prot` |
| the same in a mirrored frame | `prot_mirror`, `kind3_mirror` | PROVED, hypotheses: for `prot_mirror` the places are on the semicircle; for `kind3_mirror` the palette is not empty |
| a long move ends on the semicircle, below its ends, at a rational multiple of `π` | `go_spec`, `target_bend` | PROVED, hypotheses: the palette is not empty, the ends are in order, the target is a place of the protocol |
| collisions on the way, not at the ends of the moves | none | NOT CLAIMED: `KeepsDistinct` is about the positions after a round |
| Lemmas 1 to 6, pp. 16-22, for `revStep3` | `Lemma1R` to `Lemma6R` | STATED ONLY, in `RevisedThree` |
| no deadlock | `Waiting revStep3` | STATED ONLY, in `RevisedThree` |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

So the field `distinct` of `StageProps3 revStep3 c` holds for every `c`; the other fields, except `oneColour`,
are open.

## The proof

A target is put into one of five kinds, in global terms: stay; a drop of an end to the left or to the right; a
short move; a long move.  Then all pairs of kinds are compared (`kind3_ne`).

* *A robot that stays*: a drop and a short move change the column, a short one by less than a third of the gap,
  and a long move goes to a free place.
* *A drop*: the robot is an end of the whole configuration, goes strictly outwards and not up.
* *Two short moves*: different columns by the thirds, one column by the heights.  A robot behind another one in
  sight is no exception, since the nearer one gives the smaller bound.
* *A short and a long move*: the short one avoids all rational points of semicircles whose ends are in sight, or
  behind robots in sight (`Good`), and every robot is one of these (`behind`).
* *Two long moves, different ends*: `RevisedThree.long_same_ends`.
* *Two long moves, one pair of ends*: both see all robots of the circle, so they read the same numbers, places
  and grid. They may see different **colours** as present, since a second robot of a colour may be off the
  circle and hidden; so `Prot` names neither the number `k` of colours nor the rank of a colour.  What it says
  is enough: a leader stays in its half or shows a code or leaves after a quiet code to the upper half of a
  sector; a told robot goes where only one leader can send it; a robot that reads the leader's number goes to
  the lower half of a sector; and without a leader the robots that signal are ordered by height, by the smaller
  end, and by the command itself.

## Search before the proof (scratch programs, 1500 bits; no proof)

Two targets count as one if they agree to many digits.  27 known bad starts, among them those of #6977 and
#6979, one round, all signs: no coincidence.  6820 random states with 2606 pairs of robots with long moves, 437
of these pairs with different colours in sight: none.  1634 states built after the collisions CE7 and CE10 for
the new chart (not the old states themselves): none.
-/

namespace MobilityMatters.Survey.Separation.Opaque.ThreeDistinct

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (refl refl_refl eq_polar polar_sq side_pm ownSide_pm
  sin_inj flip_fst flip_snd flip_one)
open MobilityMatters.Survey.Separation.Opaque.Codes (side_refl side_polar refl_polar')
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree

noncomputable section

/-! ## Short moves: a new column, and a height between the neighbours of the old one -/

section Short

open Classical

variable {S : Finset P} {z : P}

/-- **A short move**, as the observer sees it: the destination is `Good`, in a new column nearer than a third of
the way to the next one; and it is higher, but below the next robot of the column, or it is lower, and nobody in
sight is below the observer in its column. -/
def Short (S : Finset P) (z q : P) : Prop :=
  RevisedTwo.Good S z q ∧ q 0 ≠ z 0 ∧ |q 0 - z 0| < horiz z S / 3 ∧
    ((z 1 < q 1 ∧ ∀ r ∈ S, r 0 = z 0 → z 1 < r 1 → q 1 < r 1) ∨
      (q 1 < z 1 ∧ ∀ r ∈ S, r 0 = z 0 → z 1 < r 1))

theorem near_column {r : P} (hr : r ∈ S) (h0 : r 0 = z 0) (h1 : z 1 < r 1) : near z S ≤ r 1 - z 1 := by
  have h := Distinct.lowOf_le hr fun q => dist q z
  have e : dist r z = r 1 - z 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, h0, sub_self, abs_zero,
      zero_pow two_ne_zero, zero_add, Real.sqrt_sq (abs_nonneg _), abs_of_pos (by linarith)]
  rw [e] at h; exact h

theorem col3_short {w : ℝ} (h : 0 < horiz z S) (h0 : w ≠ 0) (h1 : |w| < 1) :
    col3 z S w ≠ z 0 ∧ |col3 z S w - z 0| < horiz z S / 3 := by
  have e : col3 z S w - z 0 = w * (horiz z S / 3) := by unfold col3; ring
  constructor
  · intro h'
    rw [h', sub_self] at e
    exact (mul_ne_zero h0 (by positivity)) e.symm
  · rw [e, abs_mul, abs_of_pos (by positivity : 0 < horiz z S / 3)]
    nlinarith

theorem rise_short (h : ∃ q ∈ S, q 0 ≠ z 0) (hz : z ∉ S) : Short S z (RevisedTwo.rise z S) := by
  have hh := horiz_pos h
  have hn := near_pos (z := z) (h.imp fun _ h => h.1) hz
  refine ⟨rise_good h hz, ?_⟩
  obtain ⟨w, ⟨⟨w0, w1⟩, v0, v1⟩, e⟩ := RevisedTwo.aim_eq (S := S) (z := z)
    fun w => !₂[col3 z S w.1, z 1 + w.2 * (near z S / 3)]
  have hc := col3_short (z := z) (S := S) hh w0.ne' (abs_lt.2 ⟨by linarith, w1⟩)
  unfold RevisedTwo.rise; rw [e]
  refine ⟨hc.1, hc.2, Or.inl ⟨?_, fun r hr h0 h1 => ?_⟩⟩
  · show z 1 < z 1 + w.2 * (near z S / 3)
    have : 0 < w.2 * (near z S / 3) := by positivity
    linarith
  · show z 1 + w.2 * (near z S / 3) < r 1
    have := near_column hr h0 h1
    nlinarith

theorem lift_short {a b : P} (h : ∃ q ∈ S, q 0 ≠ z 0) (hab : a 0 < b 0) (hlt : z 1 < a 1)
    (hc : ¬ ∃ q ∈ S, q 0 = z 0 ∧ z 1 < q 1 ∧ q 1 ≤ a 1) : Short S z (lift a b z S) := by
  have hh := horiz_pos h
  have hR := radius_pos' hab
  have hn := room_pos (S := S) (y := a 1) hR
  refine ⟨lift_good h hab hlt.le, ?_⟩
  obtain ⟨w, ⟨⟨w0, w1⟩, v0, v1⟩, e⟩ := RevisedTwo.aim_eq (S := S) (z := z)
    fun w => !₂[col3 z S w.1, a 1 + w.2 * (room S (a 1) (radius a b) / 3)]
  have hc' := col3_short (z := z) (S := S) hh w0.ne' (abs_lt.2 ⟨by linarith, w1⟩)
  unfold lift; rw [e]
  refine ⟨hc'.1, hc'.2, Or.inl ⟨?_, fun r hr h0 h1 => ?_⟩⟩
  · show z 1 < a 1 + w.2 * (room S (a 1) (radius a b) / 3)
    have : 0 < w.2 * (room S (a 1) (radius a b) / 3) := by positivity
    linarith
  · show a 1 + w.2 * (room S (a 1) (radius a b) / 3) < r 1
    have h2 : a 1 < r 1 := by
      by_contra h2; exact hc ⟨r, hr, h0, h1, not_lt.1 h2⟩
    have hm : r ∈ S.filter fun q => a 1 < q 1 := Finset.mem_filter.2 ⟨hr, h2⟩
    have h3 : room S (a 1) (radius a b) ≤ r 1 - a 1 := by
      unfold room; rw [ite_eq_left ⟨r, hm⟩]
      exact (min_le_right _ _).trans (Distinct.lowOf_le hm fun q => q 1 - a 1)
    nlinarith

theorem away_pm (a b z : P) : away a b z = 1 ∨ away a b z = -1 :=
  (away_cases a b z).imp (fun h => h.1) fun h => h.1

theorem slide_short {a b : P} (hab : a 0 < b 0) (ha : a ∈ S) (hb : b ∈ S) (hz : z ∉ S)
    (hC : OnCirc a b z) (hlt : z 1 < a 1) : Short S z (slide a b z S) := by
  obtain ⟨h1, h2⟩ := circ_between hab hC hlt
  have h4 := slideStep_pos hab ha hz h1 hlt
  have h5 : slideStep a b z S ≤ horiz z S / 3 := min_le_left _ _
  obtain ⟨u0, u1⟩ := slide_up hab ha hb hz hC hlt
  refine ⟨slide_good hab ha hb hz hC hlt, ?_⟩
  have key : slide a b z S 0 ≠ z 0 ∧ |slide a b z S 0 - z 0| < horiz z S / 3 := by
    obtain ⟨w, ⟨⟨w0, w1⟩, -⟩, e⟩ := RevisedTwo.aim_eq (S := S) (z := z)
      fun w => lower a b (z 0 + away a b z * w.1 * slideStep a b z S)
    have e' : slide a b z S 0 - z 0 = away a b z * (w.1 * slideStep a b z S) := by
      unfold slide; rw [e]; simp only [lower, Matrix.cons_val_zero]; simp; ring
    have hp : 0 < w.1 * slideStep a b z S := mul_pos w0 h4
    have hs : |away a b z| = 1 := by rcases away_pm a b z with h | h <;> rw [h] <;> norm_num
    have e2 : |slide a b z S 0 - z 0| = w.1 * slideStep a b z S := by
      rw [e', abs_mul, hs, one_mul, abs_of_pos hp]
    refine ⟨fun h => ?_, by rw [e2]; nlinarith⟩
    rw [h, sub_self, abs_zero] at e2; linarith
  refine ⟨key.1, key.2, Or.inl ⟨u0, fun r hr h0 h3 => ?_⟩⟩
  have := near_column hr h0 h3
  linarith [near_pos ⟨a, ha⟩ hz]

theorem land_short {a b : P} (ha : a ∈ S) (hb : b ∈ S) (hz : z ∉ S) (h1 : a 0 < z 0) (h2 : z 0 < b 0)
    (hlt : a 1 < z 1) (hc : ¬ ∃ q ∈ S, q 0 = z 0 ∧ q 1 < z 1) (hf : ¬ Flanked S z) :
    Short S z (shift a b z S) := by
  have hh := horiz_pos ⟨a, ha, h1.ne⟩
  refine ⟨shift_good ha hb h1 h2 fun h => absurd h hf, ?_⟩
  obtain ⟨w, ⟨⟨w0, w1⟩, -⟩, e⟩ := RevisedTwo.aim_eq (S := S) (z := z)
    fun w => lower a b (col3 z S (away a b z * w.1))
  have hc' : col3 z S (away a b z * w.1) ≠ z 0 ∧ |col3 z S (away a b z * w.1) - z 0| < horiz z S / 3 := by
    refine col3_short hh ?_ ?_ <;> rcases away_pm a b z with h | h <;> rw [h]
    · linarith
    · intro h'; linarith
    · rw [one_mul]; exact abs_lt.2 ⟨by linarith, w1⟩
    · exact abs_lt.2 ⟨by linarith, by linarith⟩
  unfold shift; rw [e]
  refine ⟨hc'.1, hc'.2, Or.inr ⟨?_, fun r hr h0 => ?_⟩⟩
  · show a 1 - √_ < z 1
    linarith [Real.sqrt_nonneg (radius a b ^ 2 - (col3 z S (away a b z * w.1) - midX a b) ^ 2)]
  · rcases lt_trichotomy (r 1) (z 1) with h | h | h
    · exact absurd ⟨r, hr, h0, h⟩ hc
    · exact absurd (P_ext h0 h ▸ hr) hz
    · exact h

/-- **Only a legal view gives a dive**, and its radius is the number of the sector over `k`. -/
theorem act3_jump {m : ℕ} {E : View m} {g : Prop} {r : ℝ} (h : act3 E g = .jump r) :
    Legit3 E g ∧ E.MeU ∧ r = (E.sect (E.idx E.me) : ℝ) / E.k := by
  have hp : E.pack ≠ .jump r := by unfold View.pack; split_ifs <;> simp
  have hl : lead3 E ≠ .jump r := by
    unfold lead3 leadTwo3 leadOne3; split_ifs <;> simp
  have hf : follow3 E g ≠ .jump r := by
    unfold follow3; split_ifs <;> simp
  unfold act3 at h
  split_ifs at h with c1 c2 c3 c4 c5 c6
  · exact absurd h hl
  · exact absurd h hf
  · unfold unled3 goIn3 at h
    split_ifs at h with h1 h2
    exact ⟨h1, h2.1, by injection h with h; exact h.symm⟩
  · exact absurd h hp

theorem k_le {m : ℕ} (E : View m) : E.k ≤ m := by
  unfold View.k
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

theorem horiz_insert : horiz z (insert z S) = horiz z S := by
  unfold horiz
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨h | h, h'⟩
    · exact absurd (by rw [h]) h'
    · exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨Or.inr h, h'⟩

/-- **The strip of a dive** (item 6 of #6990): a robot on a grid point of the chart is so near to the middle
column that every inner semicircle covers its strip. -/
theorem dive_strip {m : ℕ} (hm : 0 < m) {a b : P} (hab : a 0 < b 0) (V : Finset (P × Fin m)) {g : Prop}
    (hL : Legit3 (chart (viewAt a b z V)) g) (hU : (chart (viewAt a b z V)).MeU) :
    0 < ((chart (viewAt a b z V)).sect ((chart (viewAt a b z V)).idx (chart (viewAt a b z V)).me) : ℝ) /
        (chart (viewAt a b z V)).k ∧
      ((chart (viewAt a b z V)).sect ((chart (viewAt a b z V)).idx (chart (viewAt a b z V)).me) : ℝ) /
        (chart (viewAt a b z V)).k ≤ 1 ∧
      |z 0 - midX a b| + radius a b / (8 * m) <
        ((chart (viewAt a b z V)).sect ((chart (viewAt a b z V)).idx (chart (viewAt a b z V)).me) : ℝ) /
          (chart (viewAt a b z V)).k * radius a b := by
  set D := viewAt a b z V with hD
  set E := chart D with hE
  have hR := radius_pos' hab
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨⟨hC, hA⟩, hsk⟩ := hU
  have hi : 0 < E.idx E.me := hL.1.1.2.2 hC hA
  obtain ⟨i1, i2⟩ := idx_spec hi
  have hk : 0 < E.k := by omega
  have hkR : (0 : ℝ) < E.k := by exact_mod_cast hk
  have hs1 : 1 ≤ E.sect (E.idx E.me) := by unfold View.sect; exact Nat.le_add_left _ _
  have hs1R : (1 : ℝ) ≤ E.sect (E.idx E.me) := by exact_mod_cast hs1
  have hkm : (E.k : ℝ) ≤ m := by exact_mod_cast k_le E
  have hal : E.alpha = D.alpha := alpha_num (chart_n hm)
  obtain ⟨s, hs, hp⟩ := eq_polar hC i2
  have a0 := alpha_pos (D := E) hm
  have ang := grid_ang (D := E) hm i1.le
  have h1 : D.alpha / 2 ≤ E.idx E.me * E.alpha := by
    have : (1 : ℝ) ≤ E.idx E.me := by exact_mod_cast hi
    rw [← hal]; nlinarith
  have hback : Program.unit a b z = bend (warp D) E.me := (bend_back (D := D) hm _).symm
  have hsin : 0 < Real.sin (E.idx E.me * E.alpha) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [ang.2, Real.pi_pos])
  have hx : |(Program.unit a b z).1| < 4 / 5 / m := by
    obtain ⟨c0, c1⟩ := warp_low (D := D) hm h1 ang.2
    have hside : side E.me = s := by rw [hp]; exact side_polar hs (grid_cos i1)
    have e2 : -E.me.2 = Real.sin (E.idx E.me * E.alpha) := by rw [i2, neg_neg]
    rw [hback]
    unfold bend
    rw [ite_eq_left ⟨hC, by linarith⟩, hside, e2, Real.arcsin_sin (by linarith [ang.1, Real.pi_pos]) ang.2]
    show |s * 1 * Real.cos _| < _
    rw [mul_one, abs_mul, show |s| = 1 by rcases hs with h | h <;> rw [h] <;> norm_num, one_mul, abs_of_nonneg c0]
    exact c1
  have hz : |z 0 - midX a b| = |(Program.unit a b z).1| * radius a b := by
    show _ = |(z 0 - midX a b) / radius a b| * radius a b
    rw [abs_div, abs_of_pos hR, div_mul_cancel₀ _ hR.ne']
  have hr : 1 / (m : ℝ) ≤ (E.sect (E.idx E.me) : ℝ) / E.k := by
    rw [div_le_div_iff₀ hM hkR]; nlinarith
  refine ⟨div_pos (by linarith) hkR, (div_le_one hkR).2 (by exact_mod_cast hsk.le), ?_⟩
  rw [hz]
  have h3 : |(Program.unit a b z).1| * radius a b < 4 / 5 / m * radius a b := mul_lt_mul_of_pos_right hx hR
  have h4 : 1 / (m : ℝ) * radius a b ≤ (E.sect (E.idx E.me) : ℝ) / E.k * radius a b :=
    mul_le_mul_of_nonneg_right hr hR.le
  have h5 : 4 / 5 / m * radius a b + radius a b / (8 * m) < 1 / (m : ℝ) * radius a b := by
    have : 1 / (m : ℝ) * radius a b - (4 / 5 / m * radius a b + radius a b / (8 * m)) =
        3 / 40 * (radius a b / m) := by field_simp; ring
    have h6 : 0 < radius a b / m := by positivity
    linarith
  linarith

theorem dive_up {m : ℕ} (hm : 0 < m) {a b : P} (hab : a 0 < b 0) (ha : a ∈ S) (hb : b ∈ S)
    (hC : OnCirc a b z) (hlt : z 1 < a 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    z 1 < dive m a b z S r 1 := by
  obtain ⟨h1, h2⟩ := circ_between hab hC hlt
  have hR := radius_pos' hab
  have hM : (0 : ℝ) < m := by exact_mod_cast hm
  have hrR : 0 < r * radius a b := by positivity
  have p1 : 0 < horiz z (insert z S) := horiz_pos ⟨a, Finset.mem_insert_of_mem ha, h1.ne⟩
  have p2 : 0 < horiz (mir a b z) (insert z S) := by
    by_cases h : a 0 = mir a b z 0
    · exact horiz_pos ⟨b, Finset.mem_insert_of_mem hb, fun h' => by linarith⟩
    · exact horiz_pos ⟨a, Finset.mem_insert_of_mem ha, h⟩
  have p4 : 0 < diveStep m a b z (insert z S) := by
    have := lt_min p1 p2
    unfold diveStep; exact lt_min (by positivity) (by positivity)
  obtain ⟨⟨w0, -⟩, -⟩ := chooseTwo_unit (DiveOK m a b z (insert z S) r)
  set w := chooseTwo (DiveOK m a b z (insert z S) r) with hw
  have h7 := away_sq (a := a) (b := b) (z := z) (mul_pos w0 p4)
  have e : dive m a b z S r 1 = a 1 - √((r * radius a b) ^ 2 -
      (z 0 + away a b z * (w.1 * diveStep m a b z (insert z S)) - midX a b) ^ 2) := by
    unfold dive diveAt
    rw [← hw]
    simp only [lower, Matrix.cons_val_one, mid_in, radius_in hrR.le, in_level]
    simp only [Matrix.cons_val_zero, mul_assoc]
  have h9 : (r * radius a b) ^ 2 ≤ radius a b ^ 2 := by
    apply pow_le_pow_left₀ hrR.le; nlinarith
  have h8 : √((r * radius a b) ^ 2 -
      (z 0 + away a b z * (w.1 * diveStep m a b z (insert z S)) - midX a b) ^ 2) < a 1 - z 1 := by
    rw [Real.sqrt_lt' (by linarith)]
    unfold OnCirc at hC; nlinarith
  rw [e]; linarith

/-- **A dive is a short move**; and in general position there is nobody else in the column. -/
theorem dive_short {m : ℕ} (hm : 0 < m) {a b : P} (hab : a 0 < b 0) (V : Finset (P × Fin m))
    (ha : a ∈ V.image Prod.fst) (hb : b ∈ V.image Prod.fst)
    (hA : ∀ q, ¬ Above a b (V.image Prod.fst) q) (hC : OnCirc a b z) (hlt : z 1 < a 1) {r : ℝ}
    (h : act3 (chart (viewAt a b z V)) (Apart3 (viewAt a b z V)) = .jump r) :
    Short (V.image Prod.fst) z (dive m a b z (V.image Prod.fst) r) := by
  obtain ⟨hL, hU, hr⟩ := act3_jump h
  obtain ⟨r0, r1, hin⟩ := dive_strip hm hab V hL hU
  rw [← hr] at r0 r1 hin
  obtain ⟨h1, h2⟩ := circ_between hab hC hlt
  have hc := dive_column hm hab ha hb hC hlt r
  rw [horiz_insert] at hc
  have hG := (dive_good hm hab ha hb hC hlt r0 r1 hin).1
  refine ⟨?_, hc.1, hc.2, Or.inl ⟨dive_up hm hab ha hb hC hlt r0 r1, fun q hq h0 h3 => ?_⟩⟩
  · obtain ⟨g1, g2, g3⟩ := hG
    refine ⟨fun v hv w hw => g1 v ?_ w ?_, fun q hq => g2 q (Finset.mem_insert_of_mem hq), fun q hq q' hq' =>
      g3 q (Finset.mem_insert_of_mem hq) q' (Finset.mem_insert_of_mem hq')⟩
    · rw [Finset.insert_idem]; exact hv
    · rw [Finset.insert_idem]; exact hw
  · exfalso
    have hR := radius_pos' hab
    have q1 : q 1 < a 1 := by
      by_contra h'
      exact hA q ⟨hq, fun e => by rw [e] at h0; linarith, fun e => by rw [e] at h0; linarith, not_lt.1 h'⟩
    obtain ⟨o, ho, hoq⟩ := Finset.mem_image.1 hq
    have hmem : Program.unit a b q ∈ insert (viewAt a b z V).me ((viewAt a b z V).seen.image Prod.fst) := by
      refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(Program.unit a b o.1, o.2), ?_, by rw [hoq]⟩)
      exact Finset.mem_image_of_mem (fun o : P × Fin m => (Program.unit a b o.1, o.2)) ho
    have hno : ¬ OnC (Program.unit a b q) := by
      intro h'
      unfold OnC Program.unit at h'
      simp only at h'
      field_simp at h'
      unfold OnCirc at hC
      rw [h0] at h'
      nlinarith
    have h4 := hL.2.2.1 (Program.unit a b q) hmem hno (Program.unit a b z) (Finset.mem_insert_self _ _)
      (fun e => by
        have e2 := congrArg Prod.snd e
        unfold Program.unit at e2
        simp only at e2
        rw [div_left_inj' hR.ne'] at e2
        linarith)
    refine h4.1 ?_
    unfold Program.unit; simp only; rw [h0]

/-- **What a robot between the ends in sight does**: it stays, or it makes a short move, or a long one, and then all
that it sees is on the semicircle. -/
theorem mid_kind {m : ℕ} (hm : 0 < m) {a b : P} (V : Finset (P × Fin m)) (ha : a ∈ V.image Prod.fst)
    (hb : b ∈ V.image Prod.fst) (hz : z ∉ V.image Prod.fst) (h1 : a 0 ≤ z 0) (h2 : z 0 ≤ b 0) :
    midRule3 a b z V (V.image Prod.fst) = z ∨
      Short (V.image Prod.fst) z (midRule3 a b z V (V.image Prod.fst)) ∨
      ((a 1 = b 1 ∧ a 0 < b 0) ∧ OnCirc a b z ∧ z 1 < a 1 ∧ AllCirc a b (V.image Prod.fst) ∧ ∃ u,
        act3 (chart (viewAt a b z V)) (Apart3 (viewAt a b z V)) = .go u ∧
        midRule3 a b z V (V.image Prod.fst) =
          perform3 (viewAt a b z V) a b z (V.image Prod.fst) (.go u)) := by
  unfold midRule3
  by_cases c1 : ¬ (a 1 = b 1 ∧ a 0 < b 0)
  · rw [ite_eq_left c1]
    split_ifs with c2
    · refine Or.inr (Or.inl (rise_short ?_ hz))
      rcases c2 with c2 | c2
      · exact ⟨a, ha, fun e => hz (P_ext e c2.symm ▸ ha)⟩
      · exact ⟨b, hb, fun e => hz (P_ext e c2.symm ▸ hb)⟩
    · exact Or.inl rfl
  rw [ite_eq_right c1]
  obtain ⟨hl, hab⟩ := not_not.1 c1
  have hc : ∃ q ∈ V.image Prod.fst, q 0 ≠ z 0 := by
    by_cases h : a 0 = z 0
    · exact ⟨b, hb, fun h' => by linarith⟩
    · exact ⟨a, ha, h⟩
  have hR := rise_short hc hz
  by_cases c3 : z 1 = a 1
  · rw [ite_eq_left c3]; exact Or.inr (Or.inl hR)
  rw [ite_eq_right c3]
  by_cases c4 : a 1 < z 1
  · rw [ite_eq_left c4]
    unfold aboveRule
    split_ifs with d1 d2
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hR)
    · obtain ⟨d3, d4⟩ := not_or.1 d2
      exact Or.inr (Or.inl (land_short ha hb hz (lt_of_le_of_ne h1 fun h => d3 ⟨a, ha, h, c4⟩)
        (lt_of_le_of_ne h2 fun h => d3 ⟨b, hb, h.symm, by rw [← hl]; exact c4⟩) c4 d3 d4))
  rw [ite_eq_right c4]
  have hlt : z 1 < a 1 := lt_of_le_of_ne (not_lt.1 c4) c3
  by_cases c5 : OnCirc a b z
  · rw [ite_eq_left c5]
    have hS := slide_short hab ha hb hz c5 hlt
    unfold circleRule3
    split_ifs with d1 d2
    · cases h : act3 (chart (viewAt a b z V)) (Apart3 (viewAt a b z V)) with
      | stay => exact Or.inl rfl
      | project => exact Or.inr (Or.inl hS)
      | jump r => exact Or.inr (Or.inl (dive_short hm hab V ha hb d1.1 c5 hlt h))
      | go u => exact Or.inr (Or.inr ⟨⟨hl, hab⟩, c5, hlt, long_circ V hab d1.1 d1.2 h, u, rfl, rfl⟩)
    · exact Or.inr (Or.inl hS)
    · exact Or.inl rfl
  · rw [ite_eq_right c5]
    unfold looseRule3
    split_ifs with d1 d2
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hR)
    · exact Or.inr (Or.inl (lift_short hc hab hlt d2))

end Short

/-! ## The places of the protocol -/

section Places

open Classical

variable {m : ℕ} {E : View m}

/-- A target of the protocol: a point of the lower unit semicircle, at a rational multiple of `π`. -/
def Target (u : ℝ × ℝ) : Prop :=
  ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∃ q : ℚ, 0 < (q : ℝ) * Real.pi ∧ (q : ℝ) * Real.pi ≤ Real.pi / 2 ∧
    u = polar e (q * Real.pi) 1

theorem target_grid (hm : 0 < m) {e : ℝ} (he : e = 1 ∨ e = -1) {f : ℕ} (h1 : 1 ≤ f) (h2 : f ≤ E.I) :
    Target (E.grid e f) := by
  have hI : (0 : ℝ) < E.I := by exact_mod_cast I_pos (D := E) hm
  have e1 : (((f : ℚ) / (2 * E.I) : ℚ) : ℝ) * Real.pi = f * E.alpha := by
    unfold View.alpha; push_cast; ring
  have ha := grid_ang (D := E) hm h2
  have hf : (0 : ℝ) < f := by exact_mod_cast h1
  refine ⟨e, he, (f : ℚ) / (2 * E.I), ?_, ?_, ?_⟩ <;> rw [e1]
  · exact mul_pos hf (alpha_pos hm)
  · exact ha.2
  · rfl

theorem target_heir (hm : 0 < m) {e : ℝ} (he : e = 1 ∨ e = -1) : Target (heirPt E e) := by
  have hI : (0 : ℝ) < E.I := by exact_mod_cast I_pos (D := E) hm
  have e1 : (((1 : ℚ) / (4 * E.I) : ℚ) : ℝ) * Real.pi = E.alpha / 2 := by
    unfold View.alpha; push_cast; field_simp; norm_num
  have ha := RevisedThree.alpha_bounds (D := E) hm
  refine ⟨e, he, (1 : ℚ) / (4 * E.I), ?_, ?_, ?_⟩ <;> rw [e1]
  · exact ha.1
  · exact ha.2.le
  · rfl

theorem target_code (hm : 0 < m) {e : ℝ} (he : e = 1 ∨ e = -1) {g : ℕ} (hg : g < E.G) :
    Target (E.codePt e g) := by
  have hI : (0 : ℝ) < E.I := by exact_mod_cast I_pos (D := E) hm
  have hG : (0 : ℝ) < (E.G : ℝ) + 1 := by positivity
  have e1 : (((1 : ℚ) / 2 - ((g : ℚ) + 1) / (2 * E.I * (E.G + 1)) : ℚ) : ℝ) * Real.pi = codeAng E g := by
    unfold codeAng View.alpha; push_cast; field_simp
  have h1 := codeAng_mem (D := E) hm hg
  have h2 : 0 < codeAng E g := by
    have h3 := codeAng_nonneg (D := E) hm hg
    refine lt_of_le_of_ne h3 fun h4 => ?_
    have h5 : (0 : ℝ) ≤ ((E.I : ℝ) - 1) * E.alpha :=
      mul_nonneg (by have : (1 : ℝ) ≤ E.I := by exact_mod_cast I_pos (D := E) hm
                     linarith) (alpha_pos hm).le
    linarith [h1.1]
  refine ⟨e, he, (1 : ℚ) / 2 - ((g : ℚ) + 1) / (2 * E.I * (E.G + 1)), ?_, ?_, ?_⟩ <;> rw [e1]
  · exact h2
  · exact h1.2.le
  · rfl

theorem target_low (hm : 0 < m) {e : ℝ} (he : e = 1 ∨ e = -1) (t : ℕ) : Target (E.lowPt e t) := by
  have hI1 : (1 : ℝ) ≤ E.I := by exact_mod_cast I_pos (D := E) hm
  have hI : (0 : ℝ) < E.I := by linarith
  have hG : (0 : ℝ) < (E.G : ℝ) + 1 := by positivity
  have hp := Real.pi_pos
  have e1 : (((1 : ℚ) / 2 - 1 / (2 * E.I * ((E.G + 1) * (t + 2))) : ℚ) : ℝ) * Real.pi =
      Real.pi / 2 - E.alpha / ((E.G + 1) * (t + 2)) := by
    unfold View.alpha; push_cast; field_simp
  have ha := alpha_pos (D := E) hm
  have hb := RevisedThree.alpha_bounds (D := E) hm
  have h0 : 2 ≤ ((E.G : ℝ) + 1) * (t + 2) := by
    have h1 : (1 : ℝ) ≤ (E.G : ℝ) + 1 := by linarith [(Nat.cast_nonneg E.G : (0 : ℝ) ≤ E.G)]
    have h2 : (2 : ℝ) ≤ (t : ℝ) + 2 := by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
    nlinarith
  have h1 : E.alpha / ((E.G + 1) * (t + 2)) ≤ E.alpha / 2 :=
    div_le_div_of_nonneg_left ha.le two_pos h0
  have h2 : 0 < E.alpha / ((E.G + 1) * (t + 2)) := by positivity
  refine ⟨e, he, (1 : ℚ) / 2 - 1 / (2 * E.I * ((E.G + 1) * (t + 2))), ?_, ?_, ?_⟩ <;> rw [e1]
  · linarith
  · linarith
  · rfl

theorem Target.onC {u : ℝ × ℝ} (h : Target u) : OnC u := by
  obtain ⟨e, he, q, -, -, rfl⟩ := h
  have := polar_sq he (q * Real.pi) 1; rw [one_pow] at this; exact this

theorem two_le_I (hm : 0 < m) : 2 ≤ E.I := by
  have : 0 < E.n := Nat.succ_pos _
  unfold View.I
  calc 2 = 2 * 1 * 1 := rfl
    _ ≤ 2 * E.n * m := Nat.mul_le_mul (Nat.mul_le_mul_left _ this) hm

/-- The height of a grid point, or of a heir place, does not depend on the half. -/
theorem grid_snd (e : ℝ) (f : ℕ) : (E.grid e f).2 = -Real.sin (f * E.alpha) := by simp [View.grid, polar]

theorem heir_snd (e : ℝ) : (heirPt E e).2 = -Real.sin (E.alpha / 2) := by simp [heirPt, polar]

theorem not_arc_grid {u : ℝ × ℝ} {f : ℕ} (h1 : 1 ≤ f) (h2 : f < E.I) (h : u.2 = (E.grid 1 f).2) :
    ¬ E.Arc u := fun hA => by
  have h3 := idx_eq (D := E) (z := u) h1 h2 (by rw [h, grid_snd])
  rw [idx_of_arc hA] at h3; omega

theorem not_arc_heir (hm : 0 < m) {u : ℝ × ℝ} (h : u.2 = (heirPt E 1).2) : ¬ E.Arc u := fun hA => by
  have h1 := hA.2
  rw [h, heir_snd] at h1
  have hI : (2 : ℝ) ≤ E.I := by exact_mod_cast two_le_I (E := E) hm
  have ha := alpha_pos (D := E) hm
  have h2 := I_alpha (D := E) hm
  have h3 := Real.sin_le_sin_of_le_of_le_pi_div_two (x := E.alpha / 2) (y := ((E.I : ℝ) - 1) * E.alpha)
    (by linarith [Real.pi_pos]) (by nlinarith) (by nlinarith)
  linarith

theorem grid_index_inj {f f' : ℕ} (h : f < E.I) (h' : f' < E.I)
    (e : (E.grid 1 f).2 = (E.grid 1 f').2) : f = f' :=
  grid_height_inj (k_pos_of_I h) h.le h'.le (by rw [grid_snd, grid_snd] at e; exact neg_inj.1 e)

/-- A slot of sector `j`, by its place `t` in the sector. -/
theorem slot_facts {j t : ℕ} (hj : 1 ≤ j) (hj' : j ≤ m) (ht : 1 ≤ t) (ht' : t < 2 * E.n) :
    1 ≤ (j - 1) * (2 * E.n) + t ∧ (j - 1) * (2 * E.n) + t < E.I ∧ E.off ((j - 1) * (2 * E.n) + t) = t := by
  refine ⟨by omega, ?_, ?_⟩
  · have h1 : (j - 1) * (2 * E.n) + 2 * E.n ≤ m * (2 * E.n) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have h2 : E.I = m * (2 * E.n) := by unfold View.I; ring
    omega
  · unfold View.off
    rw [show (j - 1) * (2 * E.n) + t - 1 = (t - 1) + (j - 1) * (2 * E.n) by omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

theorem free_spec (hm : 0 < m) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ m) (s : ℝ) : ∃ t, 1 ≤ t ∧ t ≤ E.n ∧
    E.freeSlot s j = (j - 1) * (2 * E.n) + t ∧ ∀ o ∈ E.rest, o.1 ≠ E.grid s (E.freeSlot s j) := by
  have hn : 0 < E.n := Nat.succ_pos _
  obtain ⟨t, ht1, ht2, hfree⟩ : ∃ t : ℕ, 1 ≤ t ∧ t ≤ E.n ∧
      ∀ o ∈ E.rest, o.1 ≠ E.grid s ((j - 1) * (2 * E.n) + t) := by
    have hinj : Set.InjOn (fun t => (E.grid s ((j - 1) * (2 * E.n) + t)).2) (Finset.Icc 1 E.n) := by
      intro t ht t' ht' e
      have ht := Finset.mem_Icc.1 (Finset.mem_coe.1 ht)
      have ht' := Finset.mem_Icc.1 (Finset.mem_coe.1 ht')
      have f1 := slot_facts (E := E) hj hj' ht.1 (by omega)
      have f2 := slot_facts (E := E) hj hj' ht'.1 (by omega)
      simp only [grid_snd, neg_inj] at e
      have := grid_height_inj hm f1.2.1.le f2.2.1.le e
      omega
    have hr : E.rest.card < E.n := by
      refine Nat.lt_succ_of_le (Finset.card_le_card ?_)
      exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hc : (E.rest.image fun o => o.1.2).card <
        ((Finset.Icc 1 E.n).image fun t => (E.grid s ((j - 1) * (2 * E.n) + t)).2).card := by
      rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
      have := (Finset.card_image_le (s := E.rest) (f := fun o => o.1.2)).trans_lt hr
      omega
    obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    refine ⟨t, (Finset.mem_Icc.1 ht).1, (Finset.mem_Icc.1 ht).2,
      fun o ho e => hz' (Finset.mem_image.2 ⟨o, ho, ?_⟩)⟩
    simp only [e]
  have hex : ∃ t : ℕ, 1 ≤ t ∧ ∀ o ∈ E.rest, o.1 ≠ E.grid s ((j - 1) * (2 * E.n) + t) := ⟨t, ht1, hfree⟩
  have e : E.freeSlot s j = (j - 1) * (2 * E.n) + Nat.find hex := by
    unfold View.freeSlot; rw [dite_eq_left hex]
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_min' hex ⟨ht1, hfree⟩).trans ht2, e, ?_⟩
  rw [e]; exact (Nat.find_spec hex).2

theorem k_lt_n : E.k < E.n := Nat.lt_succ_of_le Finset.card_image_le

theorem rank_bounds {c : Fin m} {z : ℝ × ℝ} (h : (z, c) ∈ E.seen) : 1 ≤ E.rank c ∧ E.rank c ≤ E.k := by
  have hc : c ∈ E.seen.image Prod.snd := Finset.mem_image.2 ⟨_, h, rfl⟩
  have hk : 0 < E.k := Finset.card_pos.2 ⟨_, hc⟩
  unfold View.rank
  split_ifs with h
  · exact ⟨hk, le_rfl⟩
  · refine ⟨Nat.succ_pos _, ?_⟩
    refine Finset.card_lt_card (Finset.filter_ssubset.2 ⟨c, hc, ?_⟩)
    exact fun h' => lt_irrefl _ h'.2

theorem rest_seen {o : (ℝ × ℝ) × Fin m} (h : o ∈ E.rest) : o ∈ E.seen :=
  (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).1

theorem arcs_seen {o : (ℝ × ℝ) × Fin m} (h : o ∈ E.arcs) : o ∈ E.seen :=
  (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).1

theorem sect_bounds {i : ℕ} (h : i < E.I) : 1 ≤ E.sect i ∧ E.sect i ≤ m := by
  have hm := k_pos_of_I h
  have hn : 0 < 2 * E.n := Nat.mul_pos two_pos (Nat.succ_pos _)
  unfold View.sect
  refine ⟨Nat.le_add_left _ _, ?_⟩
  have : (i - 1) / (2 * E.n) < m := by
    rw [Nat.div_lt_iff_lt_mul hn]
    have h2 : E.I = m * (2 * E.n) := by unfold View.I; ring
    have := I_pos (D := E) hm
    omega
  omega

end Places

/-! ## What a robot reads if all that it sees is on the semicircle -/

section Protocol

open Classical

variable {n m : ℕ}

/-- **The view `E` of robot `i`** with the places `w` and the colours `col`: it sees the ends `a`, `b`, and between
them exactly the robots of `B`, all on the lower unit semicircle.  Nothing is said about robots that are hidden;
in particular a colour need not be on two robots in sight. -/
structure Reads (E : View m) (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (B : Finset (Fin n)) (a b i : Fin n) :
    Prop where
  me : E.me = w i
  own : i ∈ B
  mem : ∀ o, o ∈ E.others ↔ ∃ j ∈ B, j ≠ i ∧ o = (w j, col j)
  left : ∀ c, (endL, c) ∈ E.seen ↔ c = col a
  right : ∀ c, (endR, c) ∈ E.seen ↔ c = col b
  onC : ∀ j ∈ B, OnC (w j)
  inj : ∀ j ∈ B, ∀ j' ∈ B, w j = w j' → j = j'

/-- The grid test, without an observer. -/
def GridB (E : View m) (w : Fin n → ℝ × ℝ) (B : Finset (Fin n)) : Prop :=
  (∀ j ∈ B, ∀ j' ∈ B, j ≠ j' → E.Arc (w j) → E.Arc (w j') → side (w j) * side (w j') = -1) ∧
    ∀ j ∈ B, E.Arc (w j) ∨ 0 < E.idx (w j)

/-- Somebody is on a heir place. -/
def HeirB (E : View m) (w : Fin n → ℝ × ℝ) (B : Finset (Fin n)) : Prop :=
  ∃ j ∈ B, (w j).2 = (heirPt E 1).2

variable {E : View m} {w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {B : Finset (Fin n)} {a b i : Fin n}

namespace Reads

variable (H : Reads E w col B a b i)
include H

theorem mem_arcs {o : (ℝ × ℝ) × Fin m} : o ∈ E.arcs ↔ ∃ j ∈ B, j ≠ i ∧ E.Arc (w j) ∧ o = (w j, col j) := by
  unfold View.arcs
  rw [Finset.mem_filter, H.mem]
  constructor
  · rintro ⟨⟨j, h1, h2, rfl⟩, h3⟩; exact ⟨j, h1, h2, h3, rfl⟩
  · rintro ⟨j, h1, h2, h3, rfl⟩; exact ⟨⟨j, h1, h2, rfl⟩, h3⟩

theorem mem_rest {o : (ℝ × ℝ) × Fin m} : o ∈ E.rest ↔ ∃ j ∈ B, j ≠ i ∧ ¬ E.Arc (w j) ∧ o = (w j, col j) := by
  unfold View.rest
  rw [Finset.mem_filter, H.mem]
  constructor
  · rintro ⟨⟨j, h1, h2, rfl⟩, h3⟩; exact ⟨j, h1, h2, h3, rfl⟩
  · rintro ⟨j, h1, h2, h3, rfl⟩; exact ⟨⟨j, h1, h2, rfl⟩, h3⟩

theorem mem_onW {o : (ℝ × ℝ) × Fin m} : o ∈ E.onW ↔ ∃ j ∈ B, j ≠ i ∧ ¬ E.Arc (w j) ∧ o = (w j, col j) := by
  unfold View.onW
  rw [Finset.mem_filter, H.mem_rest]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨j, h1, -, -, rfl⟩ := h
  exact H.onC j h1

theorem sameEnds : E.SameEnds ↔ col a = col b := by
  unfold View.SameEnds
  simp only [H.left, H.right]
  constructor
  · rintro ⟨c, h1, h2⟩; rw [← h1, h2]
  · intro h; exact ⟨_, rfl, h⟩

theorem endAt_seen {e : ℝ} (he : e = 1 ∨ e = -1) (c : Fin m) :
    (endAt e, c) ∈ E.seen ↔ c = col (endI a b e) := by
  rcases he with rfl | rfl
  · rw [show endAt 1 = endR by unfold endAt; rw [ite_eq_left one_pos],
      show endI a b 1 = b by unfold endI; rw [ite_eq_left one_pos], H.right]
  · rw [show endAt (-1) = endL by unfold endAt; rw [ite_eq_right (by norm_num)],
      show endI a b (-1) = a by unfold endI; rw [ite_eq_right (by norm_num)], H.left]

theorem smaller {e : ℝ} (he : e = 1 ∨ e = -1) : E.SmallerEnd e ↔ SmallS col a b e := by
  have he' : -e = 1 ∨ -e = -1 := by rcases he with rfl | rfl <;> norm_num
  unfold View.SmallerEnd SmallS
  simp only [H.endAt_seen he, H.endAt_seen he']
  constructor
  · rintro ⟨c, c', rfl, rfl, h⟩; exact h
  · intro h; exact ⟨_, _, rfl, rfl, h⟩

omit H in
theorem arc_side (hG : GridB E w B) {j j' : Fin n} (h : j ∈ B) (h' : j' ∈ B) (hA : E.Arc (w j))
    (hA' : E.Arc (w j')) (hs : side (w j) = side (w j')) : j = j' := by
  by_contra hne
  have := hG.1 j h j' h' hne hA hA'
  rw [hs] at this
  nlinarith [sq_nonneg (side (w j'))]

/-- The grid test of the view is the one without an observer. -/
theorem gridOK : E.GridOK ↔ GridB E w B := by
  constructor
  · rintro ⟨hA, hW, hM⟩
    constructor
    · intro j h1 j' h3 hne h5 h6
      rcases hA with ⟨h7, h8⟩ | ⟨h7, h8⟩
      · have key : ∀ x ∈ B, x ≠ i → E.Arc (w x) → side (w x) * side (w i) = -1 := by
          intro x hxB hx hxA
          have hmx := H.mem_arcs.2 ⟨x, hxB, hx, hxA, rfl⟩
          rcases h8 with h8 | ⟨o, h8, h9⟩
          · rw [h8] at hmx; exact absurd hmx (Finset.notMem_empty _)
          · rw [h8, Finset.mem_singleton] at hmx; rw [← hmx, H.me] at h9; exact h9
        by_cases e : j = i
        · subst e; rw [mul_comm]; exact key j' h3 hne.symm h6
        by_cases e' : j' = i
        · subst e'; exact key j h1 hne h5
        exfalso
        have hm := H.mem_arcs.2 ⟨j, h1, e, h5, rfl⟩
        have hm' := H.mem_arcs.2 ⟨j', h3, e', h6, rfl⟩
        rcases h8 with h8 | ⟨o, h8, h9⟩
        · rw [h8] at hm; exact absurd hm (Finset.notMem_empty _)
        · rw [h8, Finset.mem_singleton] at hm hm'
          exact hne (H.inj j h1 j' h3 (congrArg Prod.fst (hm.trans hm'.symm)))
      · rw [H.me] at h7
        have hm := H.mem_arcs.2 ⟨j, h1, fun e : j = i => h7 (e ▸ h5), h5, rfl⟩
        have hm' := H.mem_arcs.2 ⟨j', h3, fun e : j' = i => h7 (e ▸ h6), h6, rfl⟩
        have hd : (w j, col j) ≠ (w j', col j') := fun e => hne (H.inj j h1 j' h3 (congrArg Prod.fst e))
        rcases h8 with h8 | ⟨o, o', h8, h9⟩
        · exact absurd (Finset.card_le_one.1 h8 _ hm _ hm') hd
        · rw [h8, Finset.mem_insert, Finset.mem_singleton] at hm hm'
          rcases hm with hm | hm <;> rcases hm' with hm' | hm'
          · exact absurd (hm.trans hm'.symm) hd
          · rw [← hm, ← hm'] at h9; exact h9
          · rw [← hm, ← hm', mul_comm] at h9; exact h9
          · exact absurd (hm.trans hm'.symm) hd
    · intro j h1
      by_contra h
      rw [not_or] at h
      by_cases e : j = i
      · subst e
        rw [H.me] at hM
        exact h.2 (hM (H.onC j h1) h.1)
      · exact h.2 (hW _ (H.mem_onW.2 ⟨j, h1, e, h.1, rfl⟩))
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · by_cases h3 : E.Arc (w i)
      · refine Or.inl ⟨by rw [H.me]; exact h3, ?_⟩
        rcases Finset.eq_empty_or_nonempty E.arcs with h4 | ⟨o, ho⟩
        · exact Or.inl h4
        · obtain ⟨j, hjB, hj, hjA, rfl⟩ := H.mem_arcs.1 ho
          refine Or.inr ⟨_, Finset.eq_singleton_iff_unique_mem.2 ⟨ho, fun o' ho' => ?_⟩, ?_⟩
          · obtain ⟨j', hjB', hj', hjA', rfl⟩ := H.mem_arcs.1 ho'
            by_cases e : j = j'
            · rw [e]
            · exact (no_three (h1 i H.own j hjB hj.symm h3 hjA) (h1 i H.own j' hjB' hj'.symm h3 hjA')
                (h1 j hjB j' hjB' e hjA hjA')).elim
          · rw [H.me]; exact h1 j hjB i H.own hj hjA h3
      · refine Or.inr ⟨by rw [H.me]; exact h3, ?_⟩
        by_cases h4 : E.arcs.card ≤ 1
        · exact Or.inl h4
        · obtain ⟨o, ho, o', ho', hne⟩ := Finset.one_lt_card.1 (not_le.1 h4)
          have ho0 := ho
          have ho0' := ho'
          obtain ⟨j, hjB, hj, hjA, rfl⟩ := H.mem_arcs.1 ho
          obtain ⟨j', hjB', hj', hjA', rfl⟩ := H.mem_arcs.1 ho'
          have hjj : j ≠ j' := fun e => hne (by rw [e])
          have h5 := h1 j hjB j' hjB' hjj hjA hjA'
          refine Or.inr ⟨(w j, col j), (w j', col j'), Finset.Subset.antisymm (fun o'' ho'' => ?_) ?_, h5⟩
          · obtain ⟨x, hxB, hx, hxA, rfl⟩ := H.mem_arcs.1 ho''
            by_cases e : x = j
            · rw [e]; exact Finset.mem_insert_self _ _
            by_cases e' : x = j'
            · rw [e']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            exact (no_three h5 (h1 j hjB x hxB (Ne.symm e) hjA hxA)
              (h1 j' hjB' x hxB (Ne.symm e') hjA' hxA)).elim
          · intro o'' ho''
            rcases Finset.mem_insert.1 ho'' with e | e
            · rw [e]; exact ho0
            · rw [Finset.mem_singleton.1 e]; exact ho0'
    · intro o ho
      obtain ⟨j, hjB, hj, hjA, rfl⟩ := H.mem_onW.1 ho
      exact (h2 j hjB).resolve_left hjA
    · intro _ h
      rw [H.me] at h ⊢
      exact (h2 i H.own).resolve_left h

theorem heir_of (h : HeirB E w B) : HeirIn E := by
  obtain ⟨j, hj, h⟩ := h
  rw [heir_snd] at h
  obtain ⟨s, hs, e⟩ := eq_polar (H.onC j hj) h
  refine ⟨s, hs, ?_⟩
  by_cases hji : j = i
  · left; rw [H.me, ← hji]; exact e
  · exact Or.inr ⟨_, (H.mem _).2 ⟨j, hj, hji, rfl⟩, e⟩

theorem side_ne (hj : i ∈ B) (h : 0 < E.idx (w i)) : side (w i) = 1 ∨ side (w i) = -1 :=
  side_pm (grid_off_axis (H.onC i hj) h)

/-- A place of a robot between the ends with a positive index is that grid point. -/
theorem place {j : Fin n} (hj : j ∈ B) (h : 0 < E.idx (w j)) :
    (side (w j) = 1 ∨ side (w j) = -1) ∧ w j = E.grid (side (w j)) (E.idx (w j)) := by
  obtain ⟨h1, h2⟩ := idx_spec h
  obtain ⟨s, hs, e⟩ := eq_polar (H.onC j hj) h2
  have h3 : side (w j) = s := by rw [e]; exact side_polar hs (grid_cos h1)
  rw [h3]; exact ⟨hs, e⟩

/-! ### The commands -/

theorem colAt_some {z : ℝ × ℝ} {c : Fin m} (h : E.colAt z = some c) :
    ∃ j ∈ B, j ≠ i ∧ ¬ E.Arc (w j) ∧ w j = z ∧ col j = c := by
  unfold View.colAt at h
  split_ifs at h with h1
  have h2 := h1.choose_spec
  rw [Option.some.inj h] at h2
  obtain ⟨j, h3, h4, h5, h6⟩ := H.mem_rest.1 h2
  obtain ⟨h7, h8⟩ := Prod.ext_iff.1 h6
  exact ⟨j, h3, h4, h5, h7.symm, h8.symm⟩

theorem colAt_eq {j : Fin n} (hj : j ∈ B) (hji : j ≠ i) (hA : ¬ E.Arc (w j)) : E.colAt (w j) = some (col j) := by
  have h : ∃ c, (w j, c) ∈ E.rest := ⟨col j, H.mem_rest.2 ⟨j, hj, hji, hA, rfl⟩⟩
  have h2 : E.colAt (w j) = some h.choose := by unfold View.colAt; rw [dite_eq_left h]
  obtain ⟨j', h3, -, -, h4, h5⟩ := H.colAt_some h2
  rw [h2, ← h5, H.inj j' h3 j hj h4]

omit H in
theorem slot_lt_M (hm : 0 < m) {c : Fin m} {z : ℝ × ℝ} (h : (z, c) ∈ E.seen) (s : ℝ) :
    E.freeSlot s (E.rank c) < E.M := by
  obtain ⟨h1, h2⟩ := rank_bounds h
  obtain ⟨t, t1, t2, e, -⟩ := free_spec (E := E) hm h1 (h2.trans (k_le E)) s
  have hn : 0 < E.n := Nat.succ_pos _
  have := (slot_facts (E := E) h1 (h2.trans (k_le E)) t1 (by omega)).2.1
  rw [e]; unfold View.M; omega

/-- **What a command says**: it is for a robot between the ends in sight, at the index it names; and while a robot is
on a wrong slot, only for such a one. -/
theorem task2_spec (hm : 0 < m) {s : ℝ} {k : ℕ} (h : 0 < task2 E s k) :
    ∃ j ∈ B, j ≠ i ∧ ¬ E.Arc (w j) ∧ w j = E.grid s k ∧ (∃ t < E.M, task2 E s k = E.mv k t) ∧
      (E.SameEnds → (∃ o ∈ E.onW, ¬ E.Sorted o) → k = E.idx (w j) → ¬ E.Sorted (w j, col j)) := by
  cases hc : E.colAt (E.grid s k) with
  | none => unfold task2 at h; rw [hc] at h; exact absurd h (lt_irrefl _)
  | some c =>
    obtain ⟨j, h1, h2, h3, h4, rfl⟩ := H.colAt_some hc
    have hseen : (w j, col j) ∈ E.seen := rest_seen (H.mem_rest.2 ⟨j, h1, h2, h3, rfl⟩)
    have hM := slot_lt_M hm hseen s
    have e : task2 E s k = if E.SameEnds ∧ ∀ o ∈ E.onW, E.Sorted o then
        if E.Plain k ∧ E.sect k = E.rank (col j) then 0 else E.mv k (E.freeSlot s (E.rank (col j)))
        else E.task s k := by unfold task2; rw [hc]
    have e' : E.task s k = if E.SameEnds then
        if E.Slot k ∧ E.sect k = E.rank (col j) then 0 else E.mv k (E.freeSlot s (E.rank (col j)))
        else if (endAt (-s), col j) ∈ E.seen then E.mv k (E.I + 1)
        else if (endAt s, col j) ∈ E.seen then E.mv k (E.I + 2) else 0 := by unfold View.task; rw [hc]
    refine ⟨j, h1, h2, h3, h4, ?_, ?_⟩
    · rw [e] at h ⊢
      rw [e'] at h ⊢
      split_ifs at h ⊢ <;> first
        | exact absurd h (lt_irrefl _)
        | exact ⟨_, hM, rfl⟩
        | exact ⟨_, by unfold View.M; omega, rfl⟩
    · rintro hS ⟨o, ho, ho'⟩ hk hs
      rw [e, ite_eq_right fun h' => ho' (h'.2 o ho), e', ite_eq_left hS, ite_eq_left] at h
      · exact lt_irrefl _ h
      · rw [hk]; exact hs

/-- A robot on a wrong slot gets a command, if the ends have one colour. -/
theorem task2_pos {j : Fin n} (hj : j ∈ B) (hji : j ≠ i) (hA : ¬ E.Arc (w j)) (hx : 0 < E.idx (w j))
    (hS : E.SameEnds) (hs : ¬ E.Sorted (w j, col j)) : 0 < task2 E (side (w j)) (E.idx (w j)) := by
  have hp := (H.place hj hx).2
  have hc : E.colAt (E.grid (side (w j)) (E.idx (w j))) = some (col j) := by
    rw [← hp]; exact H.colAt_eq hj hji hA
  have ho : (w j, col j) ∈ E.onW := H.mem_onW.2 ⟨j, hj, hji, hA, rfl⟩
  unfold task2
  rw [hc]
  simp only
  rw [ite_eq_right fun h' => hs (h'.2 _ ho)]
  unfold View.task
  rw [hc]
  simp only
  rw [ite_eq_left hS, ite_eq_right (show ¬ (E.Slot (E.idx (w j)) ∧ E.sect (E.idx (w j)) = E.rank (col j)) from hs)]
  unfold View.mv; omega

/-- The point "nothing". -/
theorem nothing_spec (hm : 0 < m) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    E.nothing s = w i ∨ (E.Arc (E.nothing s) ∧ Target (E.nothing s) ∧ side (E.nothing s) = s ∧
      E.code (E.nothing s) = 0) := by
  have key : ∀ t, E.Arc (E.lowPt s t) ∧ Target (E.lowPt s t) ∧ side (E.lowPt s t) = s ∧
      E.code (E.lowPt s t) = 0 := fun t => by
    obtain ⟨h1, h2, h3⟩ := lowPt_spec (D := E) hm hs t
    exact ⟨h1, target_low hm hs t, h2, h3⟩
  unfold View.nothing
  split_ifs with h1 h2
  · exact Or.inl H.me
  · exact Or.inr (key _)
  · exact Or.inr (key _)

omit H in
theorem codePt_spec (hm : 0 < m) {s : ℝ} (hs : s = 1 ∨ s = -1) {g : ℕ} (hg : g < E.G) :
    E.Arc (E.codePt s g) ∧ Target (E.codePt s g) ∧ side (E.codePt s g) = s ∧ E.code (E.codePt s g) = g :=
  ⟨arc_codePt hm hs hg, target_code hm hs hg, side_codePt hm hs hg, code_codePt hm hs hg⟩

omit H in
theorem small_lt_G {g : ℕ} (h : g < 2 + m) : g < E.G := by unfold View.G; omega

/-- **The signalling procedure**: the observer keeps its place, or goes to the signalling arc; there it shows a command
for some other robot, on the side of that robot, or no command, on its own side.  In the last case every robot
on a wrong
slot (ends of one colour) is on the other side, and the observer commands its own side only. -/
theorem cmd2_spec (hm : 0 < m) (two : Prop) : cmd2 E two = w i ∨
    (E.Arc (cmd2 E two) ∧ Target (cmd2 E two) ∧ (two → side (cmd2 E two) = ownSide (w i)) ∧
      ((∃ j ∈ B, j ≠ i ∧ ¬ E.Arc (w j) ∧ (∃ t < E.M, E.code (cmd2 E two) = E.mv (E.idx (w j)) t) ∧
          side (cmd2 E two) = side (w j) ∧
          (E.SameEnds → (∃ o ∈ E.onW, ¬ E.Sorted o) → ¬ E.Sorted (w j, col j))) ∨
        (E.code (cmd2 E two) < 2 + m ∧ side (cmd2 E two) = ownSide (w i) ∧
          ∀ j ∈ B, j ≠ i → ¬ E.Arc (w j) → 0 < E.idx (w j) → E.SameEnds → ¬ E.Sorted (w j, col j) →
            side (w j) ≠ ownSide (w i)))) := by
  have hown : ownSide E.me = ownSide (w i) := by rw [H.me]
  have ho := ownSide_pm (w i)
  -- a command
  have cmd : ∀ s : ℝ, ∀ k, CanCmd2 E two s k →
      E.Arc (E.codePt s (task2 E s k)) ∧ Target (E.codePt s (task2 E s k)) ∧
      (two → side (E.codePt s (task2 E s k)) = ownSide (w i)) ∧
      (∃ j ∈ B, j ≠ i ∧ ¬ E.Arc (w j) ∧
          (∃ t < E.M, E.code (E.codePt s (task2 E s k)) = E.mv (E.idx (w j)) t) ∧
          side (E.codePt s (task2 E s k)) = side (w j) ∧
          (E.SameEnds → (∃ o ∈ E.onW, ¬ E.Sorted o) → ¬ E.Sorted (w j, col j))) := by
    rintro s k ⟨h1, h2, hs, h3, h4⟩
    obtain ⟨j, j1, j2, j3, j4, ⟨t, t1, t2⟩, j5⟩ := H.task2_spec hm h4
    have hx : E.idx (w j) = k := by rw [j4]; exact idx_grid s h1 h2
    have hg : task2 E s k < E.G := by rw [t2]; exact mv_lt h2 t1
    obtain ⟨c1, c2, c3, c4⟩ := codePt_spec hm hs hg
    refine ⟨c1, c2, fun h => by rw [c3, h3 h, hown], j, j1, j2, j3, ⟨t, t1, by rw [c4, hx, t2]⟩, ?_, ?_⟩
    · rw [c3, j4]; exact (side_grid hs h2).symm
    · exact fun hS ho => j5 hS ho hx.symm
  unfold cmd2
  split_ifs with h1 h2 h3 h4
  · exact Or.inl H.me
  · obtain ⟨c1, c2, c3, c4⟩ := cmd _ _ h3
    exact Or.inr ⟨c1, c2, c3, Or.inl c4⟩
  · obtain ⟨s, hs⟩ := Nat.find_spec h2
    have e : s = -ownSide E.me := by
      have h5 : s ≠ ownSide E.me := fun h => h3 (h ▸ hs)
      rcases hs.2.2.1 with h | h <;> rcases hown ▸ ho with h' | h' <;>
        first | exact absurd (h.trans h'.symm) h5 | (rw [h, h']; norm_num) | rw [h, h']
    rw [e] at hs
    obtain ⟨c1, c2, c3, c4⟩ := cmd _ _ hs
    exact Or.inr ⟨c1, c2, c3, Or.inl c4⟩
  all_goals
    have other : ∀ j ∈ B, j ≠ i → ¬ E.Arc (w j) → 0 < E.idx (w j) → E.SameEnds → ¬ E.Sorted (w j, col j) →
        side (w j) ≠ ownSide (w i) := fun j j1 j2 j3 j4 j5 j6 h => h2
      ⟨E.idx (w j), side (w j), j4, (idx_spec j4).1, (H.place j1 j4).1, fun _ => by rw [h, hown],
        H.task2_pos j1 j2 j3 j4 j5 j6⟩
  · rw [hown]
    rcases H.nothing_spec hm ho with h | ⟨c1, c2, c3, c4⟩
    · exact Or.inl h
    · exact Or.inr ⟨c1, c2, fun _ => c3, Or.inr ⟨by rw [c4]; omega, c3, other⟩⟩
  · rw [hown]
    obtain ⟨c1, c2, c3, c4⟩ := codePt_spec hm ho (small_lt_G (g := 1) (by omega))
    exact Or.inr ⟨c1, c2, fun _ => c3, Or.inr ⟨by rw [c4]; omega, c3, other⟩⟩

end Reads

end Protocol

/-! ## The long targets of the stages 3 to 5, without an observer -/

section Prot

open Classical

variable {n m : ℕ}

/-- **What is known about the target `u` of a long move of robot `i`**, in places, halves, indices and codes only.
The numbers `rank` and `k` do not occur, since two robots that see the same places may see different colours: a
second robot of a colour may be hidden.
* `leave`: an end goes inside, because somebody is on a heir place;
* `pack`: stage 3, the grid point of the own rank;
* `two`: one of two leaders stays in its own half;
* `one`: the only leader shows a code, or leaves after a quiet code, to a plain slot;
* `told`: a robot obeys the leader of its half;
* `marked`: a lowest robot goes to the slot with the number of the only leader;
* `free`: no leader.  The robot shows a command, never one for itself; or no command, in its own half.  For every other
  robot: it is higher; or as high, and the tie is decided; or the command is for it; or it is in the other half
  and there is
  no command. -/
inductive Prot (E : View m) (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (B : Finset (Fin n)) (a b i : Fin n)
    (u : ℝ × ℝ) : Prop
  | leave (h : HeirB E w B) (hs : (i = a ∧ side u = -1) ∨ (i = b ∧ side u = 1))
  | pack (hi : i ∈ B) (h0 : ¬ HeirB E w B) (hG : ¬ GridB E w B) (e : ℝ) (he : e = 1 ∨ e = -1)
      (h1 : side (w i) = e ∨ side (w i) = 0)
      (h2 : u = E.grid e (Rk B (fun j => side (w j)) (fun j => (w j).2) e i))
  | two (hi : i ∈ B) (h0 : ¬ HeirB E w B) (hG : GridB E w B) (hA : E.Arc (w i)) (l : Fin n) (hl : l ∈ B)
      (hli : l ≠ i) (hlA : E.Arc (w l)) (hs : side u = side (w i))
      (hc : col a = col b → 2 + m ≤ E.code (w i) → E.Arc u)
  | one (hi : i ∈ B) (h0 : ¬ HeirB E w B) (hG : GridB E w B) (hA : E.Arc (w i))
      (hn : ∀ l ∈ B, E.Arc (w l) → l = i)
      (h : E.Arc u ∨ (E.code (w i) < 2 + m ∧ ∃ f, 1 ≤ f ∧ f < E.I ∧ u.2 = (E.grid 1 f).2 ∧ E.off f ≤ E.n))
  | told (hi : i ∈ B) (h0 : ¬ HeirB E w B) (hG : GridB E w B) (hA : ¬ E.Arc (w i)) (l : Fin n) (hl : l ∈ B)
      (hlA : E.Arc (w l)) (hs : side (w l) = side (w i)) (t : ℕ) (ht : t < E.M)
      (hc : E.code (w l) = E.mv (E.idx (w i)) t)
      (h : (col a = col b ∧ side u = side (w i) ∧ ∃ f, 1 ≤ f ∧ f < E.I ∧ u.2 = (E.grid 1 f).2) ∨
        ((∀ l' ∈ B, E.Arc (w l') → l' = l) ∧ u.2 = (heirPt E 1).2))
  | marked (hi : i ∈ B) (h0 : ¬ HeirB E w B) (hG : GridB E w B) (hA : ¬ E.Arc (w i)) (l : Fin n) (hl : l ∈ B)
      (hlA : E.Arc (w l)) (hn : ∀ l' ∈ B, E.Arc (w l') → l' = l) (hc : E.code (w l) < 2 + m)
      (hlow : ∀ j ∈ B, ¬ E.Arc (w j) → (w i).2 ≤ (w j).2) (hs : side u = side (w i)) (f : ℕ) (h1 : 1 ≤ f)
      (h2 : f < E.I) (hu : u.2 = (E.grid 1 f).2) (ho : E.n < E.off f)
  | free (hi : i ∈ B) (h0 : ¬ HeirB E w B) (hG : GridB E w B) (hn : ∀ l ∈ B, ¬ E.Arc (w l))
      (k1 : ∀ t < E.M, E.code u = E.mv (E.idx (w i)) t → side u ≠ side (w i))
      (k2 : E.code u < 2 + m → side u = side (w i))
      (k3 : ∀ j ∈ B, j ≠ i → (w i).2 < (w j).2 ∨
        ((w i).2 = (w j).2 ∧ (col a = col b → side u = side (w i)) ∧
          (col a ≠ col b → SmallS col a b (side (w i)))) ∨
        ((∃ t < E.M, E.code u = E.mv (E.idx (w j)) t) ∧ side u = side (w j)) ∨
        (E.code u < 2 + m ∧ side (w i) ≠ side (w j)))

variable {E : View m} {w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {B : Finset (Fin n)} {a b i j : Fin n}
  {u : ℝ × ℝ}

theorem same_place (hC : ∀ j ∈ B, OnC (w j)) (hinj : ∀ j ∈ B, ∀ j' ∈ B, w j = w j' → j = j') (hi : i ∈ B)
    (hj : j ∈ B) (hs : side (w i) = side (w j)) (hy : (w i).2 = (w j).2) : i = j :=
  hinj i hi j hj (place_eq (hC i hi) (hC j hj) hs hy)

theorem same_idx (hC : ∀ j ∈ B, OnC (w j)) (hinj : ∀ j ∈ B, ∀ j' ∈ B, w j = w j' → j = j')
    (hG : GridB E w B) (hi : i ∈ B) (hj : j ∈ B) (hA : ¬ E.Arc (w i)) (hA' : ¬ E.Arc (w j))
    (hs : side (w i) = side (w j)) (hx : E.idx (w i) = E.idx (w j)) : i = j := by
  refine same_place hC hinj hi hj hs ?_
  rw [(idx_spec ((hG.2 i hi).resolve_left hA)).2, (idx_spec ((hG.2 j hj).resolve_left hA')).2, hx]

theorem mv_ge (i t : ℕ) : 2 + m ≤ E.mv i t := by unfold View.mv; omega

/-- The leader of the told robot `j` is not robot `i` with a target of its own on a grid point. -/
theorem lead_told (hm : 0 < m) {l : Fin n} {t : ℕ} (hG : GridB E w B) (hi : i ∈ B) (hl : l ∈ B)
    (hA : E.Arc (w i)) (hlA : E.Arc (w l)) (hc : E.code (w l) = E.mv (E.idx (w j)) t)
    (hs : side (w l) = side (w j))
    (hi' : (∃ l', l' ∈ B ∧ l' ≠ i ∧ E.Arc (w l') ∧ side u = side (w i) ∧
        (col a = col b → 2 + m ≤ E.code (w i) → E.Arc u)) ∨
      ((∀ l ∈ B, E.Arc (w l) → l = i) ∧ (E.Arc u ∨ E.code (w i) < 2 + m)))
    (h : (col a = col b ∧ side u = side (w j) ∧ ∃ f, 1 ≤ f ∧ f < E.I ∧ u.2 = (E.grid 1 f).2) ∨
        ((∀ l' ∈ B, E.Arc (w l') → l' = l) ∧ u.2 = (heirPt E 1).2)) : False := by
  have hu : ¬ E.Arc u := by
    rcases h with ⟨-, -, f, f1, f2, f3⟩ | ⟨-, h⟩
    · exact not_arc_grid f1 f2 f3
    · exact not_arc_heir hm h
  have hli : l = i ∨ ∃ l', l' ∈ B ∧ l' ≠ i ∧ E.Arc (w l') := by
    rcases hi' with ⟨l', h1, h2, h3, -⟩ | ⟨h1, -⟩
    · exact Or.inr ⟨l', h1, h2, h3⟩
    · exact Or.inl (h1 l hl hlA)
  rcases hi' with ⟨l', h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩
  · rcases h with ⟨hab, h6, -⟩ | ⟨h6, -⟩
    · have e : l = i := Reads.arc_side hG hl hi hlA hA (by rw [hs, ← h6, h4])
      subst e
      exact hu (h5 hab (by rw [hc]; exact mv_ge _ _))
    · exact h2 ((h6 l' h1 h3).trans (h6 i hi hA).symm)
  · have e := h1 l hl hlA
    subst e
    rcases h2 with h2 | h2
    · exact hu h2
    · rw [hc] at h2
      exact absurd (mv_ge (E := E) (E.idx (w j)) t) (not_le.2 h2)

theorem pack_pack (hm : 0 < m) (hC : ∀ j ∈ B, OnC (w j)) (hN : ∀ j ∈ B, (w j).2 < 0)
    (hinj : ∀ j ∈ B, ∀ j' ∈ B, w j = w j' → j = j') (hB : B.card < E.I) (hi : i ∈ B) (hj : j ∈ B) {e e' : ℝ}
    (he : e = 1 ∨ e = -1) (he' : e' = 1 ∨ e' = -1) (h1 : side (w i) = e ∨ side (w i) = 0)
    (h1' : side (w j) = e' ∨ side (w j) = 0)
    (h2 : u = E.grid e (Rk B (fun j => side (w j)) (fun j => (w j).2) e i))
    (h2' : u = E.grid e' (Rk B (fun j => side (w j)) (fun j => (w j).2) e' j)) : i = j := by
  have rk : ∀ e, ∀ x ∈ B, Rk B (fun j => side (w j)) (fun j => (w j).2) e x < E.I := by
    intro e x hx
    refine lt_of_le_of_lt ?_ hB
    unfold Rk
    exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨x, hx, fun h => lt_irrefl _ h.2⟩)
  have ee : e = e' := by
    have h := congrArg side (h2.symm.trans h2')
    rwa [side_grid he (rk e i hi), side_grid he' (rk e' j hj)] at h
  subst ee
  have hr : Rk B (fun j => side (w j)) (fun j => (w j).2) e i =
      Rk B (fun j => side (w j)) (fun j => (w j).2) e j := by
    refine grid_height_inj (D := E) hm (rk e i hi).le (rk e j hj).le ?_
    have := congrArg Prod.snd (h2.symm.trans h2')
    rw [grid_snd, grid_snd] at this
    exact neg_inj.1 this
  have low : ∀ x ∈ B, side (w x) = 0 → (w x).2 = -1 := fun x hx h0 => by
    have h3 := hC x hx; have h4 := hN x hx
    unfold OnC at h3; rw [side_zero.1 h0] at h3; nlinarith
  have high : ∀ x ∈ B, side (w x) ≠ 0 → -1 < (w x).2 := fun x hx h0 => by
    have h3 := hC x hx; have h4 := hN x hx
    have h5 : 0 < (w x).1 ^ 2 := by
      have : (w x).1 ≠ 0 := fun h => h0 (side_zero.2 h)
      positivity
    unfold OnC at h3; nlinarith
  have ge : ∀ x ∈ B, -1 ≤ (w x).2 := fun x hx => by
    by_cases h : side (w x) = 0
    · exact (low x hx h).ge
    · exact (high x hx h).le
  rcases lt_trichotomy (w i).2 (w j).2 with h | h | h
  · have h3 : side (w j) = e := h1'.resolve_right fun h0 => by linarith [low j hj h0, ge i hi]
    have := rk_lt (O := B) (S := fun j => side (w j)) (y := fun j => (w j).2) hj h3 h
    omega
  · refine same_place hC hinj hi hj ?_ h
    by_cases h0 : side (w i) = 0
    · by_cases h0' : side (w j) = 0
      · rw [h0, h0']
      · linarith [low i hi h0, high j hj h0']
    · by_cases h0' : side (w j) = 0
      · linarith [low j hj h0', high i hi h0]
      · rw [h1.resolve_right h0, h1'.resolve_right h0']
  · have h3 : side (w i) = e := h1.resolve_right fun h0 => by linarith [low i hi h0, ge j hj]
    have := rk_lt (O := B) (S := fun j => side (w j)) (y := fun j => (w j).2) hi h3 h
    omega

theorem told_told (hC : ∀ j ∈ B, OnC (w j)) (hinj : ∀ j ∈ B, ∀ j' ∈ B, w j = w j' → j = j')
    (hG : GridB E w B) (hi : i ∈ B) (hj : j ∈ B) (hA : ¬ E.Arc (w i)) (hA' : ¬ E.Arc (w j)) {l l' : Fin n}
    (hl : l ∈ B) (hl' : l' ∈ B) (hlA : E.Arc (w l)) (hlA' : E.Arc (w l')) (hs : side (w l) = side (w i))
    (hs' : side (w l') = side (w j)) {t t' : ℕ} (ht : t < E.M) (ht' : t' < E.M)
    (hc : E.code (w l) = E.mv (E.idx (w i)) t) (hc' : E.code (w l') = E.mv (E.idx (w j)) t')
    (h : (col a = col b ∧ side u = side (w i) ∧ ∃ f, 1 ≤ f ∧ f < E.I ∧ u.2 = (E.grid 1 f).2) ∨
        ((∀ l' ∈ B, E.Arc (w l') → l' = l) ∧ u.2 = (heirPt E 1).2))
    (h' : (col a = col b ∧ side u = side (w j) ∧ ∃ f, 1 ≤ f ∧ f < E.I ∧ u.2 = (E.grid 1 f).2) ∨
        ((∀ x ∈ B, E.Arc (w x) → x = l') ∧ u.2 = (heirPt E 1).2)) : i = j := by
  have e : l = l' := by
    rcases h with ⟨-, h, -⟩ | ⟨h, -⟩
    · rcases h' with ⟨-, h', -⟩ | ⟨h', -⟩
      · exact Reads.arc_side hG hl hl' hlA hlA' (by rw [hs, hs', ← h, ← h'])
      · exact h' l hl hlA
    · exact (h l' hl' hlA').symm
  subst e
  exact same_idx hC hinj hG hi hj hA hA' (hs.symm.trans hs') (mv_inj ht ht' (hc.symm.trans hc')).1

theorem free_free (hC : ∀ j ∈ B, OnC (w j)) (hinj : ∀ j ∈ B, ∀ j' ∈ B, w j = w j' → j = j')
    (hG : GridB E w B) (hn : ∀ l ∈ B, ¬ E.Arc (w l)) (hi : i ∈ B) (hj : j ∈ B) (hij : i ≠ j)
    (k1 : ∀ t < E.M, E.code u = E.mv (E.idx (w i)) t → side u ≠ side (w i))
    (k2 : E.code u < 2 + m → side u = side (w i))
    (k3 : (w i).2 < (w j).2 ∨ ((w i).2 = (w j).2 ∧ (col a = col b → side u = side (w i)) ∧
          (col a ≠ col b → SmallS col a b (side (w i)))) ∨
        ((∃ t < E.M, E.code u = E.mv (E.idx (w j)) t) ∧ side u = side (w j)) ∨
        (E.code u < 2 + m ∧ side (w i) ≠ side (w j)))
    (k1' : ∀ t < E.M, E.code u = E.mv (E.idx (w j)) t → side u ≠ side (w j))
    (k2' : E.code u < 2 + m → side u = side (w j))
    (k3' : (w j).2 < (w i).2 ∨ ((w j).2 = (w i).2 ∧ (col a = col b → side u = side (w j)) ∧
          (col a ≠ col b → SmallS col a b (side (w j)))) ∨
        ((∃ t < E.M, E.code u = E.mv (E.idx (w i)) t) ∧ side u = side (w i)) ∨
        (E.code u < 2 + m ∧ side (w j) ≠ side (w i))) : False := by
  have hd : (w i).2 = (w j).2 → side (w i) ≠ side (w j) := fun h hs => hij (same_place hC hinj hi hj hs h)
  rcases k3 with k3 | ⟨k3, k4, k5⟩ | ⟨⟨t, ht, k3⟩, k4⟩ | ⟨k3, k4⟩
  · rcases k3' with h | ⟨h, -, -⟩ | ⟨⟨t, ht, h⟩, h'⟩ | ⟨h, h'⟩
    · linarith
    · linarith
    · exact k1 t ht h h'
    · exact h' ((k2' h).symm.trans (k2 h))
  · rcases k3' with h | ⟨-, k4', k5'⟩ | ⟨⟨t, ht, h⟩, h'⟩ | ⟨h, h'⟩
    · linarith
    · by_cases hab : col a = col b
      · exact hd k3 ((k4 hab).symm.trans (k4' hab))
      · have p1 := side_pm (grid_off_axis (hC i hi) ((hG.2 i hi).resolve_left (hn i hi)))
        have p2 := side_pm (grid_off_axis (hC j hj) ((hG.2 j hj).resolve_left (hn j hj)))
        have s1 := k5 hab
        have s2 := k5' hab
        have h3 := hd k3
        unfold SmallS at s1 s2
        have e : side (w j) = -side (w i) := by
          rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2 <;>
            first | exact absurd (p1.trans p2.symm) h3 | (rw [p1, p2]; norm_num) | rw [p1, p2]
        rw [e, neg_neg] at s2
        exact lt_asymm s1 s2
    · exact k1 t ht h h'
    · exact h' ((k2' h).symm.trans (k2 h))
  · exact k1' t ht k3 k4
  · exact k4 ((k2 k3).symm.trans (k2' k3))

/-- **Two robots with one pair of ends never have one target** (item 2 of #6990). -/
theorem prot_ne (hm : 0 < m) (hC : ∀ j ∈ B, OnC (w j)) (hN : ∀ j ∈ B, (w j).2 < 0)
    (hinj : ∀ j ∈ B, ∀ j' ∈ B, w j = w j' → j = j') (hB : B.card < E.I) (hij : i ≠ j)
    (h : Prot E w col B a b i u) (h' : Prot E w col B a b j u) : False := by
  -- a leader and a robot that is told, or marked
  have LT : ∀ {i j : Fin n}, Prot E w col B a b i u → (i ∈ B ∧ E.Arc (w i)) → Prot E w col B a b j u →
      (j ∈ B ∧ ¬ E.Arc (w j)) → False := by
    rintro i j h ⟨hi, hA⟩ h' ⟨hj, hA'⟩
    rcases h' with ⟨q, hs'⟩ | ⟨-, h0', hG', e', he', h1', h2'⟩ | ⟨-, -, -, q, -⟩ | ⟨-, -, -, q, -⟩ |
      ⟨-, h0', hG', -, l, hl, hlA, hs, t, ht, hc, h'⟩ |
      ⟨-, h0', hG', -, l, hl, hlA, hn, hc, -, hs, f, f1, f2, f3, f4⟩ | ⟨-, h0', hG', hn, -⟩
    · rcases h with ⟨-, h⟩ | ⟨-, h0, -⟩ | ⟨-, h0, -⟩ | ⟨-, h0, -⟩ | ⟨-, h0, -⟩ | ⟨-, h0, -⟩ | ⟨-, h0, -⟩
      · rcases h with ⟨h1, h⟩ | ⟨h1, h⟩ <;> rcases hs' with ⟨h3, h2⟩ | ⟨h3, h2⟩
        · exact hA' (h3.trans h1.symm ▸ hA)
        · rw [h] at h2; norm_num at h2
        · rw [h] at h2; norm_num at h2
        · exact hA' (h3.trans h1.symm ▸ hA)
      all_goals exact h0 q
    · rcases h with ⟨q, -⟩ | ⟨-, -, -, e, he, h1, h2⟩ | ⟨-, -, hG, -⟩ | ⟨-, -, hG, -⟩ | ⟨-, -, hG, -⟩ |
        ⟨-, -, hG, -⟩ | ⟨-, -, hG, -⟩
      · exact h0' q
      · exact hA' (pack_pack hm hC hN hinj hB hi hj he he' h1 h1' h2 h2' ▸ hA)
      all_goals exact hG' hG
    · exact hA' q
    · exact hA' q
    · rcases h with ⟨q, -⟩ | ⟨-, -, hG, -⟩ | ⟨-, -, hG, -, l', hl', hli, hlA', hs', hc'⟩ |
        ⟨-, -, hG, -, hn, h⟩ | ⟨-, -, -, q, -⟩ | ⟨-, -, -, q, -⟩ | ⟨-, -, -, hn, -⟩
      · exact h0' q
      · exact hG hG'
      · exact lead_told hm hG hi hl hA hlA hc hs (Or.inl ⟨l', hl', hli, hlA', hs', hc'⟩) h'
      · exact lead_told hm hG hi hl hA hlA hc hs (Or.inr ⟨hn, h.imp id fun h => h.1⟩) h'
      · exact q hA
      · exact q hA
      · exact hn i hi hA
    · rcases h with ⟨q, -⟩ | ⟨-, -, hG, -⟩ | ⟨-, -, hG, -, l', hl', hli, hlA', -⟩ |
        ⟨-, -, hG, -, -, h⟩ | ⟨-, -, -, q, -⟩ | ⟨-, -, -, q, -⟩ | ⟨-, -, -, hn, -⟩
      · exact h0' q
      · exact hG hG'
      · exact hli ((hn l' hl' hlA').trans (hn i hi hA).symm)
      · rcases h with h | ⟨-, g, g1, g2, g3, g4⟩
        · exact not_arc_grid f1 f2 f3 h
        · have := grid_index_inj f2 g2 (f3.symm.trans g3)
          subst this; omega
      · exact q hA
      · exact q hA
      · exact hn i hi hA
    · exact hn i hi hA
  -- who is a leader?
  have cls : ∀ {i : Fin n}, Prot E w col B a b i u → HeirB E w B ∨ i ∈ B := fun h => by
    rcases h with ⟨q, -⟩ | ⟨q, -⟩ | ⟨q, -⟩ | ⟨q, -⟩ | ⟨q, -⟩ | ⟨q, -⟩ | ⟨q, -⟩ <;>
      first | exact Or.inl q | exact Or.inr q
  by_cases hH : HeirB E w B
  · rcases h with ⟨-, h⟩ | ⟨-, h0, -⟩ | ⟨-, h0, -⟩ | ⟨-, h0, -⟩ | ⟨-, h0, -⟩ | ⟨-, h0, -⟩ | ⟨-, h0, -⟩
    · rcases h' with ⟨-, h'⟩ | ⟨-, h0, -⟩ | ⟨-, h0, -⟩ | ⟨-, h0, -⟩ | ⟨-, h0, -⟩ | ⟨-, h0, -⟩ | ⟨-, h0, -⟩
      · rcases h with ⟨h1, h⟩ | ⟨h1, h⟩ <;> rcases h' with ⟨h3, h2⟩ | ⟨h3, h2⟩
        · exact hij (h1.trans h3.symm)
        · rw [h] at h2; norm_num at h2
        · rw [h] at h2; norm_num at h2
        · exact hij (h1.trans h3.symm)
      all_goals exact h0 hH
    all_goals exact h0 hH
  have hi := (cls h).resolve_left hH
  have hj := (cls h').resolve_left hH
  by_cases hA : E.Arc (w i)
  · by_cases hA' : E.Arc (w j)
    · rcases h with ⟨q, -⟩ | ⟨-, -, hG, e, he, h1, h2⟩ | ⟨-, -, hG, -, -, -, -, -, hs, -⟩ |
        ⟨-, -, hG, -, hn, -⟩ | ⟨-, -, -, q, -⟩ | ⟨-, -, -, q, -⟩ | ⟨-, -, -, hn, -⟩
      · exact hH q
      · rcases h' with ⟨q, -⟩ | ⟨-, -, -, e', he', h1', h2'⟩ | ⟨-, -, hG', -⟩ | ⟨-, -, hG', -⟩ |
          ⟨-, -, hG', -⟩ | ⟨-, -, hG', -⟩ | ⟨-, -, hG', -⟩
        · exact hH q
        · exact hij (pack_pack hm hC hN hinj hB hi hj he he' h1 h1' h2 h2')
        all_goals exact hG hG'
      · rcases h' with ⟨q, -⟩ | ⟨-, -, hG', -⟩ | ⟨-, -, -, -, -, -, -, -, hs', -⟩ |
          ⟨-, -, -, -, hn, -⟩ | ⟨-, -, -, q, -⟩ | ⟨-, -, -, q, -⟩ | ⟨-, -, -, hn, -⟩
        · exact hH q
        · exact hG' hG
        · exact hij (Reads.arc_side hG hi hj hA hA' (hs.symm.trans hs'))
        · exact hij (hn i hi hA)
        · exact q hA'
        · exact q hA'
        · exact hn i hi hA
      · exact hij (hn j hj hA').symm
      · exact q hA
      · exact q hA
      · exact hn i hi hA
    · exact LT h ⟨hi, hA⟩ h' ⟨hj, hA'⟩
  by_cases hA' : E.Arc (w j)
  · exact LT h' ⟨hj, hA'⟩ h ⟨hi, hA⟩
  rcases h with ⟨q, -⟩ | ⟨-, -, hG, e, he, h1, h2⟩ | ⟨-, -, -, q, -⟩ | ⟨-, -, -, q, -⟩ |
    ⟨-, -, hG, -, l, hl, hlA, hs, t, ht, hc, h⟩ |
    ⟨-, -, hG, -, l, hl, hlA, hn, hc, hlow, hs, f, f1, f2, f3, f4⟩ | ⟨-, -, hG, hn, k1, k2, k3⟩
  · exact hH q
  · rcases h' with ⟨q, -⟩ | ⟨-, -, -, e', he', h1', h2'⟩ | ⟨-, -, hG', -⟩ | ⟨-, -, hG', -⟩ |
      ⟨-, -, hG', -⟩ | ⟨-, -, hG', -⟩ | ⟨-, -, hG', -⟩
    · exact hH q
    · exact hij (pack_pack hm hC hN hinj hB hi hj he he' h1 h1' h2 h2')
    all_goals exact hG hG'
  · exact hA q
  · exact hA q
  · rcases h' with ⟨q, -⟩ | ⟨-, -, hG', -⟩ | ⟨-, -, -, q, -⟩ | ⟨-, -, -, q, -⟩ |
      ⟨-, -, -, -, l', hl', hlA', hs', t', ht', hc', h'⟩ |
      ⟨-, -, -, -, l', hl', hlA', hn', hc', -⟩ | ⟨-, -, -, hn', -⟩
    · exact hH q
    · exact hG' hG
    · exact hA' q
    · exact hA' q
    · exact hij (told_told hC hinj hG hi hj hA hA' hl hl' hlA hlA' hs hs' ht ht' hc hc' h h')
    · rw [← hn' l hl hlA, hc] at hc'
      exact absurd (mv_ge (E := E) (E.idx (w i)) t) (not_le.2 hc')
    · exact hn' l hl hlA
  · rcases h' with ⟨q, -⟩ | ⟨-, -, hG', -⟩ | ⟨-, -, -, q, -⟩ | ⟨-, -, -, q, -⟩ |
      ⟨-, -, -, -, l', hl', hlA', hs', t', ht', hc', -⟩ |
      ⟨-, -, -, -, l', hl', hlA', hn', hc', hlow', hs', -⟩ | ⟨-, -, -, hn', -⟩
    · exact hH q
    · exact hG' hG
    · exact hA' q
    · exact hA' q
    · rw [← hn l' hl' hlA', hc'] at hc
      exact absurd (mv_ge (E := E) (E.idx (w j)) t') (not_le.2 hc)
    · exact hij (same_place hC hinj hi hj (hs.symm.trans hs')
        (le_antisymm (hlow j hj hA') (hlow' i hi hA)))
    · exact hn' l hl hlA
  · rcases h' with ⟨q, -⟩ | ⟨-, -, hG', -⟩ | ⟨-, -, -, q, -⟩ | ⟨-, -, -, q, -⟩ |
      ⟨-, -, -, -, l', hl', hlA', -⟩ | ⟨-, -, -, -, l', hl', hlA', -⟩ | ⟨-, -, -, -, k1', k2', k3'⟩
    · exact hH q
    · exact hG' hG
    · exact hA' q
    · exact hA' q
    · exact hn l' hl' hlA'
    · exact hn l' hl' hlA'
    · exact free_free hC hinj hG hn hi hj hij k1 k2 (k3 j hj hij.symm) k1' k2' (k3' i hi hij)

theorem neg_pm : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl

/-- **The facts do not depend on the frame**: they are kept by the mirror image, with the ends exchanged. -/
theorem prot_mirror (hC : ∀ j ∈ B, OnC (w j))
    (h : Prot E (fun j => refl (-1) (w j)) col B b a i (refl (-1) u)) :
    Prot E w col B a b i u := by
  have sd : ∀ z, side (refl (-1) z) = -side z := fun z => by rw [side_refl neg_pm, neg_one_mul]
  have ht : ∀ z : ℝ × ℝ, (refl (-1) z).2 = z.2 := fun _ => rfl
  have gb : GridB E (fun j => refl (-1) (w j)) B ↔ GridB E w B := by
    unfold GridB
    simp only [arc_refl neg_pm, idx_refl, sd, neg_mul_neg]
  have hb : HeirB E (fun j => refl (-1) (w j)) B ↔ HeirB E w B := Iff.rfl
  have sm : ∀ e : ℝ, (e = 1 ∨ e = -1) → SmallS col b a (-e) → SmallS col a b e := by
    rintro e (rfl | rfl) h
    · unfold SmallS endI at h ⊢; norm_num at h ⊢; exact h
    · unfold SmallS endI at h ⊢; norm_num at h ⊢; exact h
  rcases h with ⟨h, h'⟩ | ⟨hi, h0, hG, e, he, h1, h2⟩ | ⟨hi, h0, hG, hA, l, hl, hli, hlA, hs, hc⟩ |
    ⟨hi, h0, hG, hA, hn, h⟩ | ⟨hi, h0, hG, hA, l, hl, hlA, hs, t, ht', hc, h⟩ |
    ⟨hi, h0, hG, hA, l, hl, hlA, hn, hc, hlow, hs, f, f1, f2, f3, f4⟩ | ⟨hi, h0, hG, hn, k1, k2, k3⟩ <;>
    simp only [arc_refl neg_pm, code_refl neg_pm, idx_refl, sd, ht, neg_inj, ne_eq] at *
  · refine .leave (hb.1 h) (h'.symm.imp (fun h => ⟨h.1, by linarith [h.2]⟩) fun h => ⟨h.1, by linarith [h.2]⟩)
  · refine .pack hi (mt hb.2 h0) (mt gb.2 hG) (-e) (by rcases he with rfl | rfl <;> norm_num)
      (h1.imp (fun h => by linarith) fun h => by linarith) ?_
    have e1 : Rk B (fun j => side (w j)) (fun j => (w j).2) (-e) i =
        Rk B (fun j => -side (w j)) (fun j => (w j).2) e i := by
      unfold Rk
      simp only [neg_eq_iff_eq_neg]
    rw [e1, ← refl_refl neg_pm u, h2, refl_grid, neg_one_mul]
  · exact .two hi (mt hb.2 h0) (gb.1 hG) hA l hl hli hlA hs fun h => hc h.symm
  · exact .one hi (mt hb.2 h0) (gb.1 hG) hA hn h
  · exact .told hi (mt hb.2 h0) (gb.1 hG) hA l hl hlA hs t ht' hc (h.imp (fun h => ⟨h.1.symm, h.2⟩) id)
  · exact .marked hi (mt hb.2 h0) (gb.1 hG) hA l hl hlA hn hc hlow hs f f1 f2 f3 f4
  · refine .free hi (mt hb.2 h0) (gb.1 hG) hn k1 k2 fun j hj hji => ?_
    have hx := side_pm (grid_off_axis (hC i hi) (((gb.1 hG).2 i hi).resolve_left (hn i hi)))
    rcases k3 j hj hji with h | ⟨h1, h2, h3⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, fun h' => h2 h'.symm, fun h' => sm _ hx (h3 fun e => h' e.symm)⟩)
    · exact Or.inr (Or.inr h)

end Prot

/-! ## Every long move of the stages 3 to 5 has these properties -/

section Moves

open Classical

variable {n m : ℕ} {E : View m} {w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {B : Finset (Fin n)} {a b i : Fin n}
  {u : ℝ × ℝ}

/-- What a long move is: it changes nothing, or it goes to a free place of the protocol with the properties of
`Prot`. -/
def Out (E : View m) (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (B : Finset (Fin n)) (a b i : Fin n)
    (u : ℝ × ℝ) : Prop :=
  u = w i ∨ (Target u ∧ (∀ j ∈ B, u ≠ w j) ∧ Prot E w col B a b i u)

theorem out_of (hT : Target u) (hf : ∀ j ∈ B, j ≠ i → u ≠ w j) (hP : Prot E w col B a b i u) :
    Out E w col B a b i u := by
  by_cases h : u = w i
  · exact Or.inl h
  · refine Or.inr ⟨hT, fun j hj => ?_, hP⟩
    by_cases e : j = i
    · rw [e]; exact h
    · exact hf j hj e

theorem side_own {z : ℝ × ℝ} (h : side z = 1 ∨ side z = -1) : ownSide z = side z := by
  unfold ownSide; rw [ite_eq_right]; rcases h with h | h <;> rw [h] <;> norm_num

theorem mark_bounds {x : ℕ} (h : 0 < E.mark x) : E.mark x ≤ E.k := by
  unfold View.mark at h ⊢
  split_ifs at h ⊢ with h1
  · omega
  · exact absurd h (lt_irrefl _)

namespace Reads

variable (H : Reads E w col B a b i)
include H

/-- A grid point that is free of all robots without leader is free. -/
theorem grid_free {e : ℝ} {f : ℕ} (h1 : 1 ≤ f) (h2 : f < E.I) (h : ∀ o ∈ E.rest, o.1 ≠ E.grid e f) :
    ∀ j ∈ B, j ≠ i → E.grid e f ≠ w j := fun j hj hji e' => by
  have hA : ¬ E.Arc (w j) := not_arc_grid h1 h2 (by rw [← e', grid_snd, grid_snd])
  exact h _ (H.mem_rest.2 ⟨j, hj, hji, hA, rfl⟩) e'.symm

theorem onW_rest {o : (ℝ × ℝ) × Fin m} (h : o ∈ E.rest) : o ∈ E.onW := H.mem_onW.2 (H.mem_rest.1 h)

/-- The first free slot of a sector is a place to go to. -/
theorem free_target (hm : 0 < m) (e : ℝ) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ m) :
    1 ≤ E.freeSlot e j ∧ E.freeSlot e j < E.I ∧ E.off (E.freeSlot e j) ≤ E.n ∧
      ∀ x ∈ B, x ≠ i → E.grid e (E.freeSlot e j) ≠ w x := by
  obtain ⟨t, t1, t2, t3, t4⟩ := free_spec (E := E) hm hj hj' e
  have hn : 0 < E.n := Nat.succ_pos _
  obtain ⟨s1, s2, s3⟩ := slot_facts (E := E) hj hj' t1 (by omega)
  rw [← t3] at s1 s2 s3
  exact ⟨s1, s2, by rw [s3]; exact t2, H.grid_free s1 s2 t4⟩

/-- **The only leader or one of two.** -/
theorem lead_prot (hm : 0 < m) (h0 : ¬ HeirB E w B) (hG : GridB E w B) (hA : E.Arc (w i))
    (hu : lead3 E = .go u) : Out E w col B a b i u := by
  by_cases hl : ∃ l ∈ B, l ≠ i ∧ E.Arc (w l)
  · obtain ⟨l, hl, hli, hlA⟩ := hl
    have hne : E.arcs.Nonempty := ⟨_, H.mem_arcs.2 ⟨l, hl, hli, hlA, rfl⟩⟩
    have hs : side (w i) = 1 ∨ side (w i) = -1 := by
      have h1 := hG.1 i H.own l hl hli.symm hA hlA
      have h2 := side_pm (z := w i) (fun h => by
        have : side (w i) = 0 := by unfold side; rw [h]; simp
        rw [this, zero_mul] at h1; norm_num at h1)
      exact h2
    have own := side_own hs
    have hme : side E.me = side (w i) := by rw [H.me]
    -- a point of the arc
    have arc : ∀ v, E.Arc v → Target v → side v = side (w i) → Out E w col B a b i v := fun v h1 h2 h3 =>
      out_of h2 (fun j hj hji e => hji (arc_side hG hj H.own (e ▸ h1) hA (e ▸ h3)))
        (.two H.own h0 hG hA l hl hli hlA h3 fun _ _ => h1)
    have cmd : ∀ v, v = cmd2 E E.arcs.Nonempty → Out E w col B a b i v := by
      rintro v rfl
      rcases H.cmd2_spec hm E.arcs.Nonempty with h | ⟨h1, h2, h3, -⟩
      · exact Or.inl h
      · exact arc _ h1 h2 ((h3 hne).trans own)
    unfold lead3 at hu
    split_ifs at hu with c1 c2 c3 c4
    · injection hu with hu; exact cmd _ hu.symm
    · injection hu with hu
      rw [hme] at hu
      rcases H.nothing_spec hm hs with h | ⟨h1, h2, h3, -⟩
      · exact Or.inl (hu ▸ h)
      · rw [hu] at h1 h2 h3; exact arc _ h1 h2 h3
    · injection hu with hu
      rw [hme] at hu
      obtain ⟨f1, f2, -, f4⟩ := H.free_target hm (side (w i)) le_rfl hm
      rw [← hu]
      exact out_of (target_grid hm hs f1 f2.le) f4
        (.two H.own h0 hG hA l hl hli hlA (side_grid hs f2) fun h _ => absurd (H.sameEnds.2 h) c2.2)
    · unfold leadTwo3 at hu
      split_ifs at hu with d1 d2
      · injection hu with hu
        have hr := rank_bounds (E := E) (z := d1.choose.1) (c := d1.choose.2) (arcs_seen d1.choose_spec)
        have hk := k_le E
        have hkn := k_lt_n (E := E)
        have hcode : ¬ 2 + m ≤ E.code (w i) := by
          have := d2.2.2; rw [H.me] at this; rw [this]; omega
        unfold View.leaveTo at hu
        rw [hme] at hu
        split_ifs at hu with d3
        · obtain ⟨f1, f2, -, f4⟩ := H.free_target hm (side (w i)) (j := E.code d1.choose.1 - 1) (by omega) (by omega)
          rw [← hu]
          exact out_of (target_grid hm hs f1 f2.le) f4
            (.two H.own h0 hG hA l hl hli hlA (side_grid hs f2) fun _ h => absurd h hcode)
        · obtain ⟨f1, f2, -⟩ := slot_facts (E := E) (j := E.code d1.choose.1 - 1) (t := E.n + E.rank d1.choose.2)
            (by omega) (by omega) (by omega) (by omega)
          rw [← add_assoc] at f1 f2
          change 1 ≤ E.markSlot _ _ at f1
          change E.markSlot _ _ < _ at f2
          rw [← hu]
          exact out_of (target_grid hm hs f1 f2.le)
            (H.grid_free f1 f2 fun o ho e => d3 ⟨o, H.onW_rest ho, e⟩)
            (.two H.own h0 hG hA l hl hli hlA (side_grid hs f2) fun _ h => absurd h hcode)
      · injection hu with hu
        have hr := rank_bounds (E := E) (z := d1.choose.1) (c := d1.choose.2) (arcs_seen d1.choose_spec)
        have hk := k_le E
        obtain ⟨h1, h2, h3, -⟩ := codePt_spec (E := E) hm hs (small_lt_G (g := 1 + E.rank d1.choose.2) (by omega))
        rw [hme] at hu; rw [hu] at h1 h2 h3
        exact arc _ h1 h2 h3
    · injection hu with hu; exact cmd _ hu.symm
  · have hn : ∀ l ∈ B, E.Arc (w l) → l = i := fun l h1 h2 => by_contra fun h => hl ⟨l, h1, h, h2⟩
    have hne : ¬ E.arcs.Nonempty := fun ⟨o, ho⟩ => by
      obtain ⟨j, h1, h2, h3, -⟩ := H.mem_arcs.1 ho; exact h2 (hn j h1 h3)
    have arc : ∀ v, E.Arc v → Target v → Out E w col B a b i v := fun v h1 h2 =>
      out_of h2 (fun j hj hji e => hji (hn j hj (e ▸ h1))) (.one H.own h0 hG hA hn (Or.inl h1))
    have cmd : ∀ v, v = cmd2 E E.arcs.Nonempty → Out E w col B a b i v := by
      rintro v rfl
      rcases H.cmd2_spec hm E.arcs.Nonempty with h | ⟨h1, h2, -, -⟩
      · exact Or.inl h
      · exact arc _ h1 h2
    unfold lead3 at hu
    split_ifs at hu with c1 c2 c3 c4
    · injection hu with hu; exact cmd _ hu.symm
    · exact absurd c2.1 hne
    · exact absurd c2.1 hne
    · unfold leadOne3 at hu
      split_ifs at hu with d1 d2
      · injection hu with hu
        obtain ⟨v0, o, ho, -, hv⟩ := Nat.find_spec d2
        have hmk := mark_bounds (E := E) (x := E.idx o.1) (by rw [hv]; exact v0)
        have hk := k_le E
        have hq := d1.2
        rw [H.me] at hq
        have hs : side (w i) = 1 ∨ side (w i) = -1 := side_pm (code_spec hq.1).1
        obtain ⟨f1, f2, f3, f4⟩ := H.free_target hm (side (w i)) (j := Nat.find d2) v0 (by omega)
        rw [H.me] at hu
        rw [← hu]
        exact out_of (target_grid hm hs f1 f2.le) f4 (.one H.own h0 hG hA hn
          (Or.inr ⟨by have := hq.2; omega, _, f1, f2, by rw [grid_snd, grid_snd], f3⟩))
      · injection hu with hu
        obtain ⟨h1, h2, -, -⟩ := codePt_spec (E := E) hm (ownSide_pm E.me) (small_lt_G (g := 1) (by omega))
        rw [hu] at h1 h2
        exact arc _ h1 h2
    · injection hu with hu; exact cmd _ hu.symm

/-- **A robot that sees a leader.** -/
theorem follow_prot (hm : 0 < m) {g : Prop} (h0 : ¬ HeirB E w B) (hG : GridB E w B) (hA : ¬ E.Arc (w i))
    (hu : follow3 E g = .go u) : Out E w col B a b i u := by
  have hx := (hG.2 i H.own).resolve_left hA
  have hs := (H.place H.own hx).1
  have hs' : -side (w i) = 1 ∨ -side (w i) = -1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have one : ∀ l ∈ B, E.Arc (w l) → E.arcs.card = 1 → ∀ l' ∈ B, E.Arc (w l') → l' = l := by
    intro l hl hlA hc l' hl' hlA'
    have h1 := H.mem_arcs.2 ⟨l, hl, fun e : l = i => hA (e ▸ hlA), hlA, rfl⟩
    have h2 := H.mem_arcs.2 ⟨l', hl', fun e : l' = i => hA (e ▸ hlA'), hlA', rfl⟩
    exact H.inj l' hl' l hl (congrArg Prod.fst (Finset.card_le_one.1 hc.le _ h2 _ h1))
  unfold follow3 at hu
  simp only [H.me] at hu
  split_ifs at hu with c1 c2 c3 c4 c5 c6
  · injection hu with hu
    obtain ⟨-, ht, ⟨o, ho, o1, o2⟩, h⟩ := Nat.find_spec c1
    obtain ⟨l, hl, hli, hlA, rfl⟩ := H.mem_arcs.1 ho
    rw [H.me] at o1 o2
    rcases h with ⟨-, -, h, -⟩ | ⟨-, -, hc⟩
    · omega
    · rw [← hu]
      refine out_of (target_heir hm hs) (fun j hj _ e => h0 ⟨j, hj, by rw [← e, heir_snd, heir_snd]⟩)
        (.told H.own h0 hG hA l hl hlA o1 _ ht o2 (Or.inr ⟨one l hl hlA hc, by rw [heir_snd, heir_snd]⟩))
  · injection hu with hu
    obtain ⟨-, ht, ⟨o, ho, o1, o2⟩, h⟩ := Nat.find_spec c1
    obtain ⟨l, hl, hli, hlA, rfl⟩ := H.mem_arcs.1 ho
    rw [H.me] at o1 o2
    rcases h with ⟨-, -, h, -⟩ | ⟨-, -, hc⟩
    · omega
    · rw [← hu]
      refine out_of (target_heir hm hs') (fun j hj _ e => h0 ⟨j, hj, by rw [← e, heir_snd, heir_snd]⟩)
        (.told H.own h0 hG hA l hl hlA o1 _ ht o2 (Or.inr ⟨one l hl hlA hc, by rw [heir_snd, heir_snd]⟩))
  · injection hu with hu
    obtain ⟨-, ht, ⟨o, ho, o1, o2⟩, h⟩ := Nat.find_spec c1
    obtain ⟨l, hl, hli, hlA, rfl⟩ := H.mem_arcs.1 ho
    rw [H.me] at o1 o2 h
    rcases h with ⟨hS, t1, t2, t3⟩ | ⟨-, h, -⟩
    · rw [← hu]
      refine out_of (target_grid hm hs t1 t2.le) (H.grid_free t1 t2 fun o ho => t3 o (Finset.mem_filter.1 ho).1)
        (.told H.own h0 hG hA l hl hlA o1 _ ht o2
          (Or.inl ⟨H.sameEnds.1 hS, side_grid hs t2, _, t1, t2, by rw [grid_snd, grid_snd]⟩))
    · exact absurd h c2
  · injection hu with hu
    obtain ⟨o, ho, hv⟩ := Nat.find_spec c5
    obtain ⟨l, hl, hli, hlA, rfl⟩ := H.mem_arcs.1 ho
    obtain ⟨⟨-, -, -, hL⟩, hc, hlow⟩ := c4
    rw [ite_eq_left (Or.inr ⟨_, ho⟩)] at hL
    have hq := (hL.2.2.1 _ ho).2
    have hr := rank_bounds (E := E) (z := w l) (c := col l) (arcs_seen ho)
    have hkn := k_lt_n (E := E)
    obtain ⟨b1, b2⟩ := sect_bounds (idx_spec hx).1
    rw [hv] at hr
    obtain ⟨f1, f2, f3⟩ := slot_facts (E := E) (t := E.n + Nat.find c5) b1 b2 (by omega) (by omega)
    rw [← add_assoc] at f1 f2 f3
    change 1 ≤ E.markSlot _ _ at f1
    change E.markSlot _ _ < _ at f2
    change E.off (E.markSlot _ _) = _ at f3
    rw [← hu]
    refine out_of (target_grid hm hs f1 f2.le)
      (H.grid_free f1 f2 fun o ho e => c6 (Or.inr ⟨o, H.onW_rest ho, e⟩))
      (.marked H.own h0 hG hA l hl hlA (one l hl hlA hc) (by dsimp only at hq; omega) (fun j hj hjA => ?_)
        (side_grid hs f2) _ f1 f2 (by rw [grid_snd, grid_snd]) (by rw [f3]; omega))
    by_cases e : j = i
    · rw [e]
    · exact hlow _ (H.mem_onW.2 ⟨j, hj, e, hjA, rfl⟩)

/-- **A robot that sees no leader.** -/
theorem unled_prot (hm : 0 < m) {g : Prop} (h0 : ¬ HeirB E w B) (hG : GridB E w B) (hA : ¬ E.Arc (w i))
    (hne : ¬ E.arcs.Nonempty) (hu : unled3 E g = .go u) : Out E w col B a b i u := by
  have hx := (hG.2 i H.own).resolve_left hA
  have hs := (H.place H.own hx).1
  have own := side_own hs
  have hn : ∀ l ∈ B, ¬ E.Arc (w l) := fun l hl hlA => by
    by_cases e : l = i
    · exact hA (e ▸ hlA)
    · exact hne ⟨_, H.mem_arcs.2 ⟨l, hl, e, hlA, rfl⟩⟩
  unfold unled3 at hu
  split_ifs at hu with c1 c2 c3
  · unfold goIn3 at hu; split_ifs at hu
  · injection hu with hu
    rcases H.cmd2_spec hm (Tie3 E ∧ E.SameEnds) with h | ⟨h1, h2, h3, h4⟩
    · exact Or.inl (hu ▸ h)
    rw [hu, own] at h3 h4
    rw [hu] at h1 h2
    refine out_of h2 (fun j hj _ e => hn j hj (e ▸ h1)) (.free H.own h0 hG hn ?_ ?_ ?_)
    · intro t ht hc hs'
      rcases h4 with ⟨j, j1, j2, j3, ⟨t', ht', hc'⟩, j5, -⟩ | ⟨h5, -⟩
      · exact j2 (same_idx H.onC H.inj hG j1 H.own j3 hA (j5.symm.trans hs') (mv_inj ht' ht (hc'.symm.trans hc)).1)
      · rw [hc] at h5; exact absurd (mv_ge _ _) (not_le.2 h5)
    · intro hc
      rcases h4 with ⟨j, j1, j2, j3, ⟨t', ht', hc'⟩, -⟩ | ⟨-, h5, -⟩
      · rw [hc'] at hc; exact absurd (mv_ge _ _) (not_le.2 hc)
      · exact h5
    · intro j hj hji
      have ho : (w j, col j) ∈ E.onW := H.mem_onW.2 ⟨j, hj, hji, hn j hj, rfl⟩
      by_cases hsk : Skip3 E (w j, col j)
      · obtain ⟨-, -, hS, hj1, hj2⟩ := hsk
        rcases h4 with ⟨x, j1, j2, j3, hc, j5, j6⟩ | ⟨h5, h6, h7⟩
        · have hx' := hj2 _ (H.mem_onW.2 ⟨x, j1, j2, j3, rfl⟩) (j6 hS ⟨_, ho, hj1⟩)
          have e : x = j := H.inj x j1 j hj (congrArg Prod.fst hx')
          subst e
          exact Or.inr (Or.inr (Or.inl ⟨hc, j5⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h5, fun e =>
            h7 j hj hji (hn j hj) ((hG.2 j hj).resolve_left (hn j hj)) hS hj1 e.symm⟩))
      · rcases lt_trichotomy (w i).2 (w j).2 with h | h | h
        · exact Or.inl h
        · have hT : Tie3 E := ⟨_, ho, hsk, by rw [H.me]; exact h.symm⟩
          refine Or.inr (Or.inl ⟨h, fun h' => h3 ⟨hT, H.sameEnds.2 h'⟩, fun h' => ?_⟩)
          have h5 : E.SmallerEnd (side E.me) := by
            by_contra h6; exact c3 ⟨hT, fun h7 => h' (H.sameEnds.1 h7), h6⟩
          rw [H.me] at h5
          exact (H.smaller hs).1 h5
        · exact absurd ⟨_, ho, hsk, by rw [H.me]; exact h⟩ c2

/-- **Stage 3.** -/
theorem pack_prot (hm : 0 < m) (hN : ∀ j ∈ B, (w j).2 < 0) (hB : B.card < E.I) (h0 : ¬ HeirB E w B)
    (hG : ¬ GridB E w B) (hu : E.pack = .go u) : Out E w col B a b i u := by
  have he := ownSide_pm (w i)
  set e := ownSide (w i) with hedef
  have hs : side (w i) = e ∨ side (w i) = 0 := by
    by_cases h : side (w i) = 0
    · exact Or.inr h
    · left; rw [hedef]; unfold ownSide; rw [ite_eq_right h]
  have hcard : (E.half.filter fun o => E.me.2 < o.1.2).card + 1 =
      Rk B (fun j => side (w j)) (fun j => (w j).2) e i := by
    unfold Rk
    congr 1
    rw [show (E.half.filter fun o => E.me.2 < o.1.2) =
      (B.filter fun j => side (w j) = e ∧ (w i).2 < (w j).2).image fun j => (w j, col j) from ?_]
    · refine Finset.card_image_of_injOn fun j hj j' hj' h => ?_
      exact H.inj j (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).1 j' (Finset.mem_filter.1 (Finset.mem_coe.1 hj')).1
        (congrArg Prod.fst h)
    · ext o
      unfold View.half
      rw [Finset.mem_filter, Finset.mem_filter, H.mem, Finset.mem_image, H.me]
      constructor
      · rintro ⟨⟨⟨j, j1, j2, rfl⟩, h⟩, h'⟩
        refine ⟨j, Finset.mem_filter.2 ⟨j1, ?_, h'⟩, rfl⟩
        rcases h with h | ⟨h, -⟩
        · exact h
        · exfalso
          have hx : (w j).1 = 0 := by
            by_contra hx
            rcases side_pm hx with h2 | h2 <;> rw [h2] at h <;> norm_num at h
          have h1 := H.onC j j1
          have h2 := H.onC i H.own
          have h3 := hN j j1
          have h4 := hN i H.own
          unfold OnC at h1 h2
          dsimp only at h'
          rw [hx] at h1
          nlinarith [sq_nonneg (w i).1]
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨j1, j2, j3⟩ := Finset.mem_filter.1 hj
        exact ⟨⟨⟨j, j1, fun h => lt_irrefl _ (h ▸ j3), rfl⟩, Or.inl j2⟩, j3⟩
  have hp : E.packPt = E.grid e (Rk B (fun j => side (w j)) (fun j => (w j).2) e i) := by
    unfold View.packPt; rw [hcard, H.me]
  have hr : Rk B (fun j => side (w j)) (fun j => (w j).2) e i < E.I := by
    refine lt_of_le_of_lt ?_ hB
    unfold Rk
    exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, H.own, fun h => lt_irrefl _ h.2⟩)
  have hr1 : 1 ≤ Rk B (fun j => side (w j)) (fun j => (w j).2) e i := Nat.succ_pos _
  unfold View.pack at hu
  split_ifs at hu with c
  injection hu with hu
  rw [hp] at hu
  rw [← hu]
  refine out_of (target_grid hm he hr1 hr.le) (fun j hj hji h => c ⟨(w j, col j), ?_, ?_⟩)
    (.pack H.own h0 hG e he hs rfl)
  · unfold View.half
    refine Finset.mem_filter.2 ⟨(H.mem _).2 ⟨j, hj, hji, rfl⟩, Or.inl ?_⟩
    dsimp only
    rw [← h, side_grid he hr, H.me]
  · dsimp only
    rw [hp, h]; exact ⟨min_le_left _ _, le_max_left _ _⟩

/-- **Every long move of a robot between the ends** has the properties of `Prot`, or changes nothing. -/
theorem act_prot (hm : 0 < m) {g : Prop} (hN : ∀ j ∈ B, (w j).2 < 0) (hB : B.card < E.I)
    (hu : act3 E g = .go u) : Out E w col B a b i u := by
  unfold act3 at hu
  split_ifs at hu with c1 c2 c3 c4 c5
  all_goals have h0 : ¬ HeirB E w B := fun h => c2 (H.heir_of h)
  · exact H.lead_prot hm h0 (H.gridOK.1 c3) (H.me ▸ c4) hu
  · exact H.follow_prot hm h0 (H.gridOK.1 c3) (H.me ▸ c4) hu
  · exact H.unled_prot hm h0 (H.gridOK.1 c3) (H.me ▸ c4) c5 hu
  · exact H.pack_prot hm hN hB h0 (fun h => c3 (H.gridOK.2 h)) hu

end Reads

/-! ### An end goes inside -/

/-- **The first free grid point of a side** is not further than the number of robots in sight. -/
theorem freeIdx_spec (hm : 0 < m) (s : ℝ) : 1 ≤ freeIdx E s ∧ freeIdx E s < E.I ∧
    ∀ o ∈ E.others, o.1 ≠ E.grid s (freeIdx E s) := by
  have hn : E.n < E.I := by
    have : 0 < E.n := Nat.succ_pos _
    unfold View.I; nlinarith
  obtain ⟨t, ht1, ht2, hfree⟩ : ∃ t : ℕ, 1 ≤ t ∧ t ≤ E.n ∧ ∀ o ∈ E.others, o.1 ≠ E.grid s t := by
    have hinj : Set.InjOn (fun t => (E.grid s t).2) (Finset.Icc 1 E.n) := by
      intro t ht t' ht' e
      have ht := Finset.mem_Icc.1 (Finset.mem_coe.1 ht)
      have ht' := Finset.mem_Icc.1 (Finset.mem_coe.1 ht')
      simp only [grid_snd, neg_inj] at e
      exact grid_height_inj hm (by omega) (by omega) e
    have hr : E.others.card < E.n := Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))
    have hc : (E.others.image fun o => o.1.2).card < ((Finset.Icc 1 E.n).image fun t => (E.grid s t).2).card := by
      rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
      have := (Finset.card_image_le (s := E.others) (f := fun o => o.1.2)).trans_lt hr
      omega
    obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    refine ⟨t, (Finset.mem_Icc.1 ht).1, (Finset.mem_Icc.1 ht).2,
      fun o ho e => hz' (Finset.mem_image.2 ⟨o, ho, ?_⟩)⟩
    simp only [e]
  have hex : ∃ i : ℕ, 1 ≤ i ∧ ∀ o ∈ E.others, o.1 ≠ E.grid s i := ⟨t, ht1, hfree⟩
  have e : freeIdx E s = Nat.find hex := by unfold freeIdx; rw [dite_eq_left hex]
  rw [e]
  exact ⟨(Nat.find_spec hex).1, ((Nat.find_min' hex ⟨ht1, hfree⟩).trans ht2).trans_lt hn, (Nat.find_spec hex).2⟩

end Moves

/-! ## From the chart to the plane -/

section Glue

open Classical

variable {n m : ℕ}

/-- A place at the angle `θ` below the diameter is bent to the angle `f θ`. -/
theorem bend_polar {f : ℝ → ℝ} (hf : f (Real.pi / 2) = Real.pi / 2) {e θ : ℝ} (he : e = 1 ∨ e = -1) (h0 : 0 < θ)
    (h1 : θ ≤ Real.pi / 2) : bend f (polar e θ 1) = polar e (f θ) 1 := by
  have hp := Real.pi_pos
  have hC : OnC (polar e θ 1) := by have := polar_sq he θ 1; rw [one_pow] at this; exact this
  have h2 : (polar e θ 1).2 = -Real.sin θ := by simp [polar]
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  unfold bend
  rw [ite_eq_left ⟨hC, by rw [h2]; linarith⟩, h2, neg_neg, Real.arcsin_sin (by linarith) h1]
  rcases h1.lt_or_eq with h | h
  · rw [side_polar he (Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩)]
  · rw [h, hf]; simp [polar]

/-- A place of the lower unit semicircle has an angle. -/
theorem onC_polar {z : ℝ × ℝ} (hC : OnC z) (h : z.2 < 0) :
    ∃ e θ : ℝ, (e = 1 ∨ e = -1) ∧ 0 < θ ∧ θ ≤ Real.pi / 2 ∧ z = polar e θ 1 := by
  have h1 : -z.2 ≤ 1 := by unfold OnC at hC; nlinarith [sq_nonneg z.1]
  obtain ⟨e, he, h2⟩ := eq_polar hC (θ := Real.arcsin (-z.2))
    (by rw [Real.sin_arcsin (by linarith) h1, neg_neg])
  exact ⟨e, _, he, Real.arcsin_pos.2 (by linarith), Real.arcsin_le_pi_div_two _, h2⟩

theorem polar_low {e θ : ℝ} (he : e = 1 ∨ e = -1) (h0 : 0 < θ) (h1 : θ ≤ Real.pi / 2) :
    OnC (polar e θ 1) ∧ (polar e θ 1).2 < 0 := by
  constructor
  · have := polar_sq he θ 1; rw [one_pow] at this; exact this
  · have := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
    simp [polar, this]

variable {D : View m}

theorem warp_facts (hm : 0 < m) : ∃ b h : ℚ, 0 < b ∧ 0 < h ∧ b < 1 / 2 ∧ h < 1 / 2 ∧
    brk m = b * Real.pi ∧ D.alpha / 2 = h * Real.pi := by
  have hp := Real.pi_pos
  obtain ⟨b0, b1⟩ := brk_bounds hm
  obtain ⟨a0, a1⟩ := RevisedThree.alpha_bounds (D := D) hm
  have e1 : brk m = (((1 : ℚ) / 2 - 1 / (4 * m) : ℚ) : ℝ) * Real.pi := by unfold brk; push_cast; ring
  have e2 : D.alpha / 2 = (((1 : ℚ) / (4 * D.I) : ℚ) : ℝ) * Real.pi := by
    unfold View.alpha; push_cast; ring
  refine ⟨_, _, ?_, ?_, ?_, ?_, e1, e2⟩
  · rw [e1] at b0
    have : (0 : ℝ) < (((1 : ℚ) / 2 - 1 / (4 * m) : ℚ) : ℝ) := pos_of_mul_pos_left (by linarith) hp.le
    exact_mod_cast this
  · rw [e2] at a0
    have : (0 : ℝ) < (((1 : ℚ) / (4 * D.I) : ℚ) : ℝ) := pos_of_mul_pos_left a0 hp.le
    exact_mod_cast this
  · rw [e1] at b1
    have : (((1 : ℚ) / 2 - 1 / (4 * m) : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) :=
      lt_of_mul_lt_mul_right (by push_cast at b1 ⊢; linarith) hp.le
    exact_mod_cast this
  · rw [e2] at a1
    have : (((1 : ℚ) / (4 * D.I) : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) :=
      lt_of_mul_lt_mul_right (by push_cast at a1 ⊢; linarith) hp.le
    exact_mod_cast this

/-- **The way from the chart to the plane** keeps rational multiples of `π` in the quarter circle, and `unwarp` undoes
it. -/
theorem warp_rat (hm : 0 < m) {q : ℚ} (h0 : 0 < (q : ℝ) * Real.pi) (h1 : (q : ℝ) * Real.pi ≤ Real.pi / 2) :
    ∃ q' : ℚ, warp D (q * Real.pi) = q' * Real.pi ∧ 0 < warp D (q * Real.pi) ∧
      warp D (q * Real.pi) ≤ Real.pi / 2 ∧ unwarp D (warp D (q * Real.pi)) = q * Real.pi := by
  have hp := Real.pi_pos
  obtain ⟨b, h, b0, h0', b1, h1', e1, e2⟩ := warp_facts (D := D) hm
  have b0R : (0 : ℝ) < b := by exact_mod_cast b0
  have h0R : (0 : ℝ) < h := by exact_mod_cast h0'
  have b1R : (b : ℝ) < 1 / 2 := by have : (b : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast b1
                                   push_cast at this; exact this
  have h1R : (h : ℝ) < 1 / 2 := by have : (h : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast h1'
                                   push_cast at this; exact this
  have q0 : (0 : ℝ) < q := pos_of_mul_pos_left h0 hp.le
  have q1 : (q : ℝ) ≤ 1 / 2 := le_of_mul_le_mul_right (by linarith) hp
  by_cases c : (q : ℝ) ≤ h
  · have e : warp D (q * Real.pi) = ((q * (b / h) : ℚ) : ℝ) * Real.pi := by
      unfold warp
      rw [e1, e2, ite_eq_left (mul_le_mul_of_nonneg_right c hp.le), mul_div_mul_right _ _ hp.ne']
      push_cast; ring
    have k1 : ((q * (b / h) : ℚ) : ℝ) ≤ b := by
      push_cast; rw [← mul_div_assoc, div_le_iff₀ h0R]; nlinarith
    have k0 : (0 : ℝ) < ((q * (b / h) : ℚ) : ℝ) := by push_cast; positivity
    refine ⟨_, e, by rw [e]; positivity, by rw [e]; nlinarith, ?_⟩
    rw [e]; unfold unwarp
    rw [e1, e2, ite_eq_left (mul_le_mul_of_nonneg_right k1 hp.le), mul_div_mul_right _ _ hp.ne']
    push_cast; field_simp
  · have c' := not_le.1 c
    have d1 : (0 : ℝ) < 1 / 2 - h := by linarith
    have d2 : (0 : ℝ) < 1 / 2 - b := by linarith
    have e : warp D (q * Real.pi) = ((b + (q - h) * ((1 / 2 - b) / (1 / 2 - h)) : ℚ) : ℝ) * Real.pi := by
      unfold warp
      rw [e1, e2, ite_eq_right (not_le.2 (mul_lt_mul_of_pos_right c' hp)),
        show Real.pi / 2 - b * Real.pi = (1 / 2 - b) * Real.pi by ring,
        show Real.pi / 2 - h * Real.pi = (1 / 2 - h) * Real.pi by ring, mul_div_mul_right _ _ hp.ne']
      push_cast; ring
    have k0 : (0 : ℝ) < (q - h) * ((1 / 2 - b) / (1 / 2 - h)) := mul_pos (by linarith) (div_pos d2 d1)
    have k1 : ((q : ℝ) - h) * ((1 / 2 - b) / (1 / 2 - h)) ≤ 1 / 2 - b := by
      rw [← mul_div_assoc, div_le_iff₀ d1]; nlinarith
    have k2 : (b : ℝ) < ((b + (q - h) * ((1 / 2 - b) / (1 / 2 - h)) : ℚ) : ℝ) := by push_cast; linarith
    have k3 : ((b + (q - h) * ((1 / 2 - b) / (1 / 2 - h)) : ℚ) : ℝ) ≤ 1 / 2 := by push_cast; linarith
    refine ⟨_, e, by rw [e]; exact mul_pos (by linarith) hp, by rw [e]; nlinarith, ?_⟩
    rw [e]; unfold unwarp
    rw [e1, e2, ite_eq_right (not_le.2 (mul_lt_mul_of_pos_right k2 hp)),
      show Real.pi / 2 - b * Real.pi = (1 / 2 - b) * Real.pi by ring,
      show Real.pi / 2 - h * Real.pi = (1 / 2 - h) * Real.pi by ring, mul_div_mul_right _ _ hp.ne']
    push_cast
    have d3 := d1.ne'
    have d4 := d2.ne'
    rw [show ((b : ℝ) + (q - h) * ((1 / 2 - b) / (1 / 2 - h))) * Real.pi - b * Real.pi =
      (q - h) * ((1 / 2 - b) / (1 / 2 - h)) * Real.pi by ring,
      show ((q : ℝ) - h) * ((1 / 2 - b) / (1 / 2 - h)) * Real.pi * ((1 / 2 - h) / (1 / 2 - b)) =
      (q - h) * Real.pi * ((1 / 2 - b) / (1 / 2 - h) * ((1 / 2 - h) / (1 / 2 - b))) by ring,
      div_mul_div_cancel₀ d3, div_self d4]
    ring

theorem warp_half (hm : 0 < m) : warp D (Real.pi / 2) = Real.pi / 2 := by
  have h := warp_unwarp (D := D) hm (Real.pi / 2)
  rwa [unwarp_half hm] at h

/-- **A target of the chart, in the plane**: again at a rational multiple of `π`, and the chart leads back. -/
theorem target_bend (hm : 0 < m) {u : ℝ × ℝ} (h : Target u) :
    Target (bend (warp D) u) ∧ bend (unwarp D) (bend (warp D) u) = u := by
  obtain ⟨e, he, q, h0, h1, rfl⟩ := h
  obtain ⟨q', k1, k2, k3, k4⟩ := warp_rat (D := D) hm h0 h1
  rw [bend_polar (warp_half hm) he h0 h1]
  refine ⟨⟨e, he, q', by rw [← k1]; exact k2, by rw [← k1]; exact k3, by rw [k1]⟩, ?_⟩
  rw [bend_polar (unwarp_half hm) he k2 k3, k4]

/-- The chart keeps the lower unit semicircle. -/
theorem bend_low (hm : 0 < m) {z : ℝ × ℝ} (hC : OnC z) (h : z.2 < 0) :
    OnC (bend (unwarp D) z) ∧ (bend (unwarp D) z).2 < 0 := by
  obtain ⟨e, θ, he, h0, h1, rfl⟩ := onC_polar hC h
  obtain ⟨k1, k2, -⟩ := unwarp_bounds (D := D) hm h0 h1
  rw [bend_polar (unwarp_half hm) he h0 h1]
  exact polar_low he k1 k2

theorem bend_refl (f : ℝ → ℝ) (z : ℝ × ℝ) : bend f (refl (-1) z) = refl (-1) (bend f z) := by
  have h1 : OnC (refl (-1) z) ↔ OnC z := by unfold OnC InnerPoint.refl; simp
  have h2 : (refl (-1) z).2 = z.2 := rfl
  unfold bend
  simp only [h1, h2]
  split_ifs
  · rw [side_refl neg_pm, refl_polar']
  · rfl

/-! ### The places in the chart -/

/-- The place `q` in the chart of the view `R`, for the ends `a`, `b`. -/
def cp (R : View m) (a b q : P) : ℝ × ℝ := bend (unwarp R) (Program.unit a b q)

theorem unit_inj {a b : P} (hab : a 0 < b 0) {q q' : P} (h : Program.unit a b q = Program.unit a b q') :
    q = q' := by
  have hR := (radius_pos' hab).ne'
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  unfold Program.unit at h1 h2
  simp only at h1 h2
  rw [div_left_inj' hR] at h1 h2
  exact P_ext (by linarith) (by linarith)

theorem cp_inj (hm : 0 < m) {a b : P} (hab : a 0 < b 0) {q q' : P} (h : cp D a b q = cp D a b q') : q = q' :=
  unit_inj hab (by have := congrArg (bend (warp D)) h; unfold cp at this; rwa [bend_back hm, bend_back hm] at this)

theorem unit_onC {a b q : P} (hab : a 0 < b 0) : OnC (Program.unit a b q) ↔ OnCirc a b q := by
  have hR := (radius_pos' hab).ne'
  have hR2 : radius a b ^ 2 ≠ 0 := pow_ne_zero 2 hR
  unfold OnC Program.unit OnCirc
  simp only
  rw [div_pow, div_pow, ← add_div, div_eq_iff hR2, one_mul]

theorem unit_neg {a b q : P} (hab : a 0 < b 0) : (Program.unit a b q).2 < 0 ↔ q 1 < a 1 := by
  have hR := radius_pos' hab
  unfold Program.unit
  simp only
  rw [div_lt_iff₀ hR, zero_mul, sub_neg]

theorem cp_low (hm : 0 < m) {a b q : P} (hab : a 0 < b 0) (hC : OnCirc a b q) (h : q 1 < a 1) :
    OnC (cp D a b q) ∧ (cp D a b q).2 < 0 := bend_low hm ((unit_onC hab).2 hC) ((unit_neg hab).2 h)

theorem cp_ends {a b : P} (hl : a 1 = b 1) (hab : a 0 < b 0) : cp D a b a = endL ∧ cp D a b b = endR := by
  have hR := radius_pos' hab
  have hr : radius a b = (b 0 - a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  have h1 : Program.unit a b a = endL := by
    refine Prod.ext ?_ ?_
    · show (a 0 - midX a b) / radius a b = -1
      rw [div_eq_iff hR.ne', hr]; unfold midX; ring
    · show (a 1 - a 1) / radius a b = 0
      rw [sub_self, zero_div]
  have h2 : Program.unit a b b = endR := by
    refine Prod.ext ?_ ?_
    · show (b 0 - midX a b) / radius a b = 1
      rw [div_eq_iff hR.ne', hr]; unfold midX; ring
    · show (b 1 - a 1) / radius a b = 0
      rw [hl, sub_self, zero_div]
  unfold cp bend
  rw [h1, h2]
  constructor <;> rw [ite_eq_right] <;> simp [endL, endR]

theorem unwarp_num {D' : View m} (h : D.n = D'.n) : unwarp D = unwarp D' := by
  funext t; unfold unwarp; rw [alpha_num h]

theorem cp_num {D' : View m} (h : D.n = D'.n) (a b q : P) : cp D a b q = cp D' a b q := by
  unfold cp; rw [unwarp_num h]

theorem pi_sub_rat (q : ℚ) : ((1 - q : ℚ) : ℝ) * Real.pi = Real.pi - q * Real.pi := by push_cast; ring

/-- **The end of a long move**: on the semicircle, below its ends, a rational point, and at `u` in the chart. -/
theorem go_spec (hm : 0 < m) {a b z : P} (S : Finset P) (hab : a 0 < b 0) {u : ℝ × ℝ}
    (hu : Target u) : OnCirc a b (perform3 D a b z S (.go u)) ∧ perform3 D a b z S (.go u) 1 < a 1 ∧
      RatPt a b (perform3 D a b z S (.go u)) ∧ cp D a b (perform3 D a b z S (.go u)) = u := by
  have hR := radius_pos' hab
  have hr : radius a b = (b 0 - a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  obtain ⟨hT, hb⟩ := target_bend (D := D) hm hu
  set v := bend (warp D) u with hv
  set x := perform3 D a b z S (.go u) with hx
  have x0 : x 0 = midX a b + radius a b * v.1 := by rw [hx]; simp [perform3, Program.perform, hv]
  have x1 : x 1 = a 1 + radius a b * v.2 := by rw [hx]; simp [perform3, Program.perform, hv]
  have hU : Program.unit a b x = v := by
    refine Prod.ext ?_ ?_
    · show (x 0 - midX a b) / radius a b = v.1
      rw [x0, add_sub_cancel_left, mul_div_cancel_left₀ _ hR.ne']
    · show (x 1 - a 1) / radius a b = v.2
      rw [x1, add_sub_cancel_left, mul_div_cancel_left₀ _ hR.ne']
  obtain ⟨e, he, q, h0, h1, e1⟩ := hT
  obtain ⟨c1, c2⟩ := polar_low he h0 h1
  rw [← e1] at c1 c2
  have hlt : x 1 < a 1 := (unit_neg hab).1 (by rw [hU]; exact c2)
  refine ⟨(unit_onC hab).1 (by rw [hU]; exact c1), hlt, ⟨⟨?_, ?_, hlt.le⟩, ?_⟩, by unfold cp; rw [hU]; exact hb⟩
  · have : -1 ≤ v.1 := by unfold OnC at c1; nlinarith [sq_nonneg v.2]
    rw [x0, hr]; unfold midX; nlinarith
  · have : v.1 ≤ 1 := by unfold OnC at c1; nlinarith [sq_nonneg v.2]
    rw [x0, hr]; unfold midX; nlinarith
  · rcases he with rfl | rfl
    · refine ⟨q, 1, ?_, ?_⟩
      · rw [x0, e1]; simp [polar]
      · rw [x1, e1]; simp [polar]; ring
    · refine ⟨1 - q, 1, ?_, ?_⟩
      · rw [x0, e1]; rw [pi_sub_rat, Real.cos_pi_sub]; simp [polar]
      · rw [x1, e1]; rw [pi_sub_rat, Real.sin_pi_sub]; simp [polar]; ring

/-! ### The numbers of the view -/

/-- **The facts about a long move depend on the numbers of the view only.** -/
theorem prot_num {E E' : View m} (h : E.n = E'.n) {w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {B : Finset (Fin n)}
    {a b i : Fin n} {u : ℝ × ℝ} (H : Prot E w col B a b i u) : Prot E' w col B a b i u := by
  have hoff : E.off = E'.off := by funext x; unfold View.off; rw [h]
  have hh : heirPt E = heirPt E' := by funext s; unfold heirPt; rw [alpha_num h]
  have gb : GridB E w B = GridB E' w B := by unfold GridB; rw [arc_num h, idx_num h]
  have hb : HeirB E w B = HeirB E' w B := by unfold HeirB; rw [hh]
  rcases H with ⟨h, h'⟩ | ⟨hi, h0, hG, e, he, h1, h2⟩ | ⟨hi, h0, hG, hA, l, hl, hli, hlA, hs, hc⟩ |
    ⟨hi, h0, hG, hA, hn, h'⟩ | ⟨hi, h0, hG, hA, l, hl, hlA, hs, t, ht', hc, h'⟩ |
    ⟨hi, h0, hG, hA, l, hl, hlA, hn, hc, hlow, hs, f, f1, f2, f3, f4⟩ | ⟨hi, h0, hG, hn, k1, k2, k3⟩
  · exact .leave (hb ▸ h) h'
  all_goals
    rw [hb] at h0
    rw [gb] at hG
  · exact .pack hi h0 hG e he h1 (by rw [← grid_num h]; exact h2)
  · rw [arc_num h] at hA hlA hc; rw [code_num h] at hc
    exact .two hi h0 hG hA l hl hli hlA hs hc
  · rw [arc_num h] at hA hn h'; rw [code_num h, I_num h, grid_num h, hoff, h] at h'
    exact .one hi h0 hG hA hn h'
  · rw [arc_num h] at hA hlA h'; rw [code_num h, mv_num h, idx_num h] at hc
    rw [M_num h] at ht'; rw [I_num h, grid_num h, hh] at h'
    exact .told hi h0 hG hA l hl hlA hs t ht' hc h'
  · rw [arc_num h] at hA hlA hn hlow; rw [code_num h] at hc; rw [I_num h] at f2; rw [grid_num h] at f3
    rw [hoff, h] at f4
    exact .marked hi h0 hG hA l hl hlA hn hc hlow hs f f1 f2 f3 f4
  · rw [arc_num h] at hn; rw [M_num h, code_num h, mv_num h, idx_num h] at k1
    rw [code_num h] at k2; rw [M_num h, code_num h, mv_num h, idx_num h] at k3
    exact .free hi h0 hG hn k1 k2 k3

/-! ### What a robot with a long move reads -/

variable {q : Config n} {col : Fin n → Fin m} {a b i : Fin n}

/-- The robots of the semicircle over `a b`, without its ends. -/
def Bod (q : Config n) (a b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => j ≠ a ∧ j ≠ b ∧ OnCirc (q a) (q b) (q j)

theorem mem_bod {j : Fin n} : j ∈ Bod q a b ↔ j ≠ a ∧ j ≠ b ∧ OnCirc (q a) (q b) (q j) := by
  unfold Bod; rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem circ_ends (hl : q a 1 = q b 1) : OnCirc (q a) (q b) (q a) ∧ OnCirc (q a) (q b) (q b) := by
  unfold OnCirc midX radius
  rw [div_pow, sq_abs, hl]; constructor <;> ring

/-- The view of robot `i` in the chart. -/
def cv (q : Config n) (col : Fin n → Fin m) (a b i : Fin n) : View m :=
  chart (viewAt (q a) (q b) (q i) (globalView col q i))

theorem mem_cv {o : (ℝ × ℝ) × Fin m} : o ∈ (cv q col a b i).seen ↔ ∃ j, j ≠ i ∧ SeesOpaque q i j ∧
    o = (cp (viewAt (q a) (q b) (q i) (globalView col q i)) (q a) (q b) (q j), col j) := by
  unfold cv chart viewAt globalView cp
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨_, ⟨j, ⟨h1, h2⟩, rfl⟩, rfl⟩, rfl⟩; exact ⟨j, h1, h2, rfl⟩
  · rintro ⟨j, h1, h2, rfl⟩; exact ⟨_, ⟨_, ⟨j, ⟨h1, h2⟩, rfl⟩, rfl⟩, rfl⟩

/-- **All counted robots are those of the circle**: the number that a robot with a long move reads. -/
theorem cv_n (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0)
    (hi : OnCirc (q a) (q b) (q i))
    (si : ∀ j, j ≠ i → SeesOpaque q i j → OnCirc (q a) (q b) (q j)) :
    (viewAt (q a) (q b) (q i) (globalView col q i)).n = (Bod q a b).card + 2 := by
  have hne : a ≠ b := fun e => by rw [e] at hab; exact lt_irrefl _ hab
  obtain ⟨ca, cb⟩ := circ_ends (q := q) hl
  have e1 : (viewAt (q a) (q b) (q i) (globalView col q i)).seen.card =
      ((insert a (insert b (Bod q a b))).erase i).card := by
    unfold viewAt globalView
    simp only
    rw [Finset.image_image, Finset.card_image_of_injective]
    · congr 1
      ext j
      rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, Finset.mem_insert, mem_bod]
      constructor
      · rintro ⟨-, h1, h2⟩
        refine ⟨h1, ?_⟩
        by_cases ha : j = a
        · exact Or.inl ha
        by_cases hb : j = b
        · exact Or.inr (Or.inl hb)
        exact Or.inr (Or.inr ⟨ha, hb, si j h1 h2⟩)
      · rintro ⟨h1, h⟩
        refine ⟨Finset.mem_univ _, h1, long_sees_circ hq hi si ?_ h1⟩
        rcases h with rfl | rfl | h
        · exact ca
        · exact cb
        · exact h.2.2
    · intro j j' h
      exact hq (unit_inj hab (congrArg Prod.fst h))
  have e2 : (insert a (insert b (Bod q a b))).card = (Bod q a b).card + 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
    · exact fun h => (mem_bod.1 h).2.1 rfl
    · intro h
      rcases Finset.mem_insert.1 h with h | h
      · exact hne h
      · exact (mem_bod.1 h).1 rfl
  have hmem : i ∈ insert a (insert b (Bod q a b)) := by
    rw [Finset.mem_insert, Finset.mem_insert, mem_bod]
    by_cases ha : i = a
    · exact Or.inl ha
    by_cases hb : i = b
    · exact Or.inr (Or.inl hb)
    exact Or.inr (Or.inr ⟨ha, hb, hi⟩)
  have e3 := Finset.card_erase_add_one hmem
  unfold View.n
  rw [e1, e3, e2]

/-- The numbers that all robots with a long move for the ends `a`, `b` have in common. -/
def Num (q : Config n) (m : ℕ) (a b : Fin n) : View m := numV ((Bod q a b).card + 2) m

theorem num_n (hm : 0 < m) : (Num q m a b).n = (Bod q a b).card + 2 := numV_n (by omega) hm

theorem view_num (hm : 0 < m) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0)
    (hi : OnCirc (q a) (q b) (q i))
    (si : ∀ j, j ≠ i → SeesOpaque q i j → OnCirc (q a) (q b) (q j)) :
    (viewAt (q a) (q b) (q i) (globalView col q i)).n = (Num q m a b).n := by
  rw [cv_n hq hl hab hi si, num_n hm]

theorem mem_num (hm : 0 < m) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0)
    (hi : OnCirc (q a) (q b) (q i))
    (si : ∀ j, j ≠ i → SeesOpaque q i j → OnCirc (q a) (q b) (q j)) (o : (ℝ × ℝ) × Fin m) :
    o ∈ (cv q col a b i).seen ↔ ∃ j, j ≠ i ∧ SeesOpaque q i j ∧
      o = (cp (Num q m a b) (q a) (q b) (q j), col j) := by
  rw [mem_cv]; simp only [cp_num (view_num hm hq hl hab hi si)]

theorem cp_index (hm : 0 < m) (hq : Function.Injective q) (hab : q a 0 < q b 0) {R : View m} {j j' : Fin n}
    (h : cp R (q a) (q b) (q j) = cp R (q a) (q b) (q j')) : j = j' := hq (cp_inj hm hab h)

/-- The robots between the ends that a robot with a long move sees: all of the circle. -/
theorem others_cv (hm : 0 < m) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0)
    (hi : OnCirc (q a) (q b) (q i))
    (si : ∀ j, j ≠ i → SeesOpaque q i j → OnCirc (q a) (q b) (q j)) (o : (ℝ × ℝ) × Fin m) :
    o ∈ (cv q col a b i).others ↔ ∃ j ∈ Bod q a b, j ≠ i ∧
      o = (cp (Num q m a b) (q a) (q b) (q j), col j) := by
  obtain ⟨ea, eb⟩ := cp_ends (D := Num q m a b) hl hab
  unfold View.others
  rw [Finset.mem_filter, mem_num hm hq hl hab hi si]
  constructor
  · rintro ⟨⟨j, h1, h2, rfl⟩, h3, h4⟩
    exact ⟨j, mem_bod.2 ⟨fun e => h3 (by rw [e]; exact ea), fun e => h4 (by rw [e]; exact eb), si j h1 h2⟩, h1, rfl⟩
  · rintro ⟨j, hj, h1, rfl⟩
    obtain ⟨j1, j2, j3⟩ := mem_bod.1 hj
    exact ⟨⟨j, h1, long_sees_circ hq hi si j3 h1, rfl⟩, fun h => j1 (cp_index hm hq hab (h.trans ea.symm)),
      fun h => j2 (cp_index hm hq hab (h.trans eb.symm))⟩

/-- **A robot that sees only robots of the semicircle** and is no end reads the protocol. -/
theorem reads_cv (hm : 0 < m) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0)
    (hi : i ∈ Bod q a b) (si : ∀ j, j ≠ i → SeesOpaque q i j → OnCirc (q a) (q b) (q j))
    (hlow : ∀ j ∈ Bod q a b, q j 1 < q a 1) :
    Reads (cv q col a b i) (fun j => cp (Num q m a b) (q a) (q b) (q j)) col (Bod q a b) a b i := by
  obtain ⟨ia, ib, hC⟩ := mem_bod.1 hi
  obtain ⟨ca, cb⟩ := circ_ends (q := q) hl
  obtain ⟨ea, eb⟩ := cp_ends (D := Num q m a b) hl hab
  refine ⟨cp_num (view_num hm hq hl hab hC si) _ _ _, hi, others_cv hm hq hl hab hC si, fun c => ?_, fun c => ?_,
    fun j hj => (cp_low hm hab (mem_bod.1 hj).2.2 (hlow j hj)).1, fun j _ j' _ h => cp_index hm hq hab h⟩
  · rw [mem_num hm hq hl hab hC si]
    constructor
    · rintro ⟨j, -, -, h⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      exact h2.trans (congrArg col (cp_index hm hq hab (h1.symm.trans ea.symm)))
    · rintro rfl
      exact ⟨a, ia.symm, long_sees_circ hq hC si ca ia.symm, by rw [ea]⟩
  · rw [mem_num hm hq hl hab hC si]
    constructor
    · rintro ⟨j, -, -, h⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      exact h2.trans (congrArg col (cp_index hm hq hab (h1.symm.trans eb.symm)))
    · rintro rfl
      exact ⟨b, ib.symm, long_sees_circ hq hC si cb ib.symm, by rw [eb]⟩

end Glue

/-! ## The kinds of targets -/

section Kinds

open Classical

variable {n m : ℕ}

/-- **What a target can be**, in global terms: nothing in it depends on the sign of the frame, on the other
targets, or on who is active.
* `stay`: the own place;
* `left`, `right`: an end of the whole configuration goes outwards, not higher;
* `short`: a new column, nearer than a third of the way to the next one; higher, but below the next robot of the old
  column, or lower, and then nobody is below in the old column; and no rational point of the semicircle over any two
  robots on one level, seen or hidden;
* `long`: a rational point of the semicircle over two robots `a`, `b`, with the properties of `Prot`. -/
inductive Kind3 (m : ℕ) (q : Config n) (col : Fin n → Fin m) (i : Fin n) (x : P) : Prop
  | stay (h : x = q i)
  | left (h : ∀ r, r ≠ i → q i 0 < q r 0 ∨ (q r 0 = q i 0 ∧ q i 1 ≤ q r 1)) (h0 : x 0 < q i 0) (h1 : x 1 ≤ q i 1)
  | right (h : ∀ r, r ≠ i → q r 0 < q i 0 ∨ (q r 0 = q i 0 ∧ q i 1 ≤ q r 1)) (h0 : q i 0 < x 0) (h1 : x 1 ≤ q i 1)
  | short (h0 : x 0 ≠ q i 0) (h1 : ∀ r, q r 0 ≠ q i 0 → |x 0 - q i 0| < |q r 0 - q i 0| / 3)
      (h2 : (q i 1 < x 1 ∧ ∀ r, q r 0 = q i 0 → q i 1 < q r 1 → x 1 < q r 1) ∨
        (x 1 < q i 1 ∧ ∀ r, r ≠ i → q r 0 = q i 0 → q i 1 < q r 1))
      (h3 : ∀ c d, q c 1 = q d 1 → q c 0 < q d 0 → ¬ RatPt (q c) (q d) x)
  | long (a b : Fin n) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (hi : OnCirc (q a) (q b) (q i))
      (si : ∀ j, j ≠ i → SeesOpaque q i j → OnCirc (q a) (q b) (q j)) (hlow : ∀ j ∈ Bod q a b, q j 1 < q a 1)
      (hx : OnCirc (q a) (q b) x) (hx1 : x 1 < q a 1) (hr : RatPt (q a) (q b) x) (hf : ∀ r, x ≠ q r)
      (hP : Prot (Num q m a b) (fun j => cp (Num q m a b) (q a) (q b) (q j)) col (Bod q a b) a b i
        (cp (Num q m a b) (q a) (q b) x))

variable {q : Config n} {col : Fin n → Fin m} {i j : Fin n} {x : P}

/-! ### Two kinds never meet -/

theorem bod_lt (hm : 0 < m) {a b : Fin n} {E : View m} (h : E.n = (Bod q a b).card + 2) :
    (Bod q a b).card < E.I := by
  unfold View.I; rw [h]; nlinarith

theorem stay_ne (hq : Function.Injective q) (hij : i ≠ j) (h : x = q i) (h' : Kind3 m q col j x) : False := by
  rcases h' with h' | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨a, b, -, -, -, -, -, -, -, -, hf, -⟩
  · exact hij (hq (h.symm.trans h'))
  · rw [h] at h2; rcases h1 i hij with h | ⟨h, -⟩ <;> linarith
  · rw [h] at h2; rcases h1 i hij with h | ⟨h, -⟩ <;> linarith
  · by_cases e : q i 0 = q j 0
    · exact h0 (by rw [h, e])
    · have := h1 i e
      rw [h] at this; linarith [abs_nonneg (q i 0 - q j 0)]
  · exact hf i h

theorem left_ne (hq : Function.Injective q) (hij : i ≠ j)
    (h : ∀ r, r ≠ i → q i 0 < q r 0 ∨ (q r 0 = q i 0 ∧ q i 1 ≤ q r 1)) (h0 : x 0 < q i 0) (h1 : x 1 ≤ q i 1)
    (h' : Kind3 m q col j x) (hs : x ≠ q j) : False := by
  have hj := h j hij.symm
  have hle : q i 0 ≤ q j 0 := by rcases hj with h | ⟨h, -⟩ <;> linarith
  rcases h' with h' | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k0, k1, k2, k3⟩ | ⟨a, b, hl, hab, -, -, -, hx, hx1, -⟩
  · exact hs h'
  · rcases k1 i hij with k | ⟨k, k'⟩ <;> rcases hj with h | ⟨h, h''⟩ <;> try linarith
    exact hij (hq (P_ext k (le_antisymm h'' k')))
  · linarith
  · rcases hj with hj | ⟨hj, hj'⟩
    · have := k1 i hj.ne
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at this
      linarith
    · rcases k2 with ⟨k, -⟩ | ⟨-, k⟩
      · linarith
      · linarith [k i hij hj.symm]
  · have h2 := (circ_between hab hx hx1).1
    by_cases e : a = i
    · rw [e] at h2; linarith
    · rcases h a e with h | ⟨h, -⟩ <;> linarith

theorem right_ne (hq : Function.Injective q) (hij : i ≠ j)
    (h : ∀ r, r ≠ i → q r 0 < q i 0 ∨ (q r 0 = q i 0 ∧ q i 1 ≤ q r 1)) (h0 : q i 0 < x 0) (h1 : x 1 ≤ q i 1)
    (h' : Kind3 m q col j x) (hs : x ≠ q j) : False := by
  have hj := h j hij.symm
  have hle : q j 0 ≤ q i 0 := by rcases hj with h | ⟨h, -⟩ <;> linarith
  rcases h' with h' | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k0, k1, k2, k3⟩ | ⟨a, b, hl, hab, -, -, -, hx, hx1, -⟩
  · exact hs h'
  · linarith
  · rcases k1 i hij with k | ⟨k, k'⟩ <;> rcases hj with h | ⟨h, h''⟩ <;> try linarith
    exact hij (hq (P_ext k (le_antisymm h'' k')))
  · rcases hj with hj | ⟨hj, hj'⟩
    · have := k1 i hj.ne'
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at this
      linarith
    · rcases k2 with ⟨k, -⟩ | ⟨-, k⟩
      · linarith
      · linarith [k i hij hj.symm]
  · have h2 := (circ_between hab hx hx1).2
    by_cases e : b = i
    · rw [e] at h2; linarith
    · rcases h b e with h | ⟨h, -⟩ <;> linarith

/-- **Two robots with different places never have one target.** -/
theorem kind3_ne (hm : 0 < m) (hq : Function.Injective q) (hij : i ≠ j) (h : Kind3 m q col i x)
    (h' : Kind3 m q col j x) : False := by
  by_cases s : x = q i
  · exact stay_ne hq hij s h'
  by_cases s' : x = q j
  · exact stay_ne hq hij.symm s' h
  have hc := h
  have hc' := h'
  rcases h with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨a, b, hl, hab, hi, si, hlow, hx, hx1, hr, hf, hP⟩
  · exact s h
  · exact left_ne hq hij h1 h2 h3 hc' s'
  · exact right_ne hq hij h1 h2 h3 hc' s'
  all_goals
    rcases h' with h' | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k0, k1, k2, k3⟩ |
      ⟨a', b', hl', hab', hi', si', hlow', hx', hx1', hr', hf', hP'⟩
  · exact s' h'
  · exact left_ne hq hij.symm k1 k2 k3 hc s
  · exact right_ne hq hij.symm k1 k2 k3 hc s
  · by_cases e : q i 0 = q j 0
    · have hy : q i 1 ≠ q j 1 := fun h => hij (hq (P_ext e h))
      rcases h2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases k2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · rcases lt_or_gt_of_ne hy with h | h
        · linarith [a2 j e.symm h]
        · linarith [b2 i e h]
      · linarith [b2 i hij e]
      · linarith [a2 j hij.symm e.symm]
      · linarith [a2 j hij.symm e.symm, b2 i hij e]
    · have u1 := h1 j (Ne.symm e)
      have u2 := k1 i e
      have u3 := abs_sub_le (q i 0) (x 0) (q j 0)
      rw [abs_sub_comm (q i 0) (x 0)] at u3
      rw [abs_sub_comm (q j 0) (q i 0)] at u1
      linarith [abs_nonneg (q i 0 - q j 0)]
  · exact h3 a' b' hl' hab' hr'
  · exact s' h'
  · exact left_ne hq hij.symm k1 k2 k3 hc s
  · exact right_ne hq hij.symm k1 k2 k3 hc s
  · exact k3 a b hl hab hr
  · obtain ⟨rfl, rfl⟩ := long_same_ends hq hl hab hl' hab' hi hi' si si' hx hx1 hx' hx1'
    exact prot_ne hm (fun j hj => (cp_low hm hab (mem_bod.1 hj).2.2 (hlow j hj)).1)
      (fun j hj => (cp_low hm hab (mem_bod.1 hj).2.2 (hlow j hj)).2) (fun j _ j' _ h => cp_index hm hq hab h)
      (bod_lt hm (num_n hm)) hij hP hP'

/-! ### The kinds do not depend on the sign of the frame -/

theorem sees_flip {s : ℝ} (hs : s = 1 ∨ s = -1) (p : Config n) (i j : Fin n) :
    SeesOpaque (fun j => flip s (p j)) i j ↔ SeesOpaque p i j := by
  have key : ∀ x y z : P, flip s z ∈ openSegment ℝ (flip s x) (flip s y) ↔ z ∈ openSegment ℝ x y := by
    intro x y z
    have e : ∀ a b : ℝ, a • flip s x + b • flip s y = flip s (a • x + b • y) := fun a b => by
      refine P_ext ?_ ?_ <;> simp [Program.flip]
      ring
    constructor
    · rintro ⟨a, b, ha, hb, hab, h⟩
      exact ⟨a, b, ha, hb, hab, Distinct.flip_injective hs ((e a b).symm.trans h)⟩
    · rintro ⟨a, b, ha, hb, hab, h⟩
      exact ⟨a, b, ha, hb, hab, (e a b).trans (by rw [h])⟩
  unfold SeesOpaque
  simp only [key]

theorem view_flip {s : ℝ} (hs : s = 1 ∨ s = -1) (col : Fin n → Fin m) (p : Config n) (i : Fin n) :
    ((globalView col p i).image fun o => (flip s o.1, o.2)) = globalView col (fun j => flip s (p j)) i := by
  unfold globalView
  rw [Finset.image_image]
  simp only [sees_flip hs]
  rfl

theorem circ_flip {a b y : P} (hl : a 1 = b 1) :
    OnCirc (flip (-1) a) (flip (-1) b) (flip (-1) y) ↔ OnCirc b a y := by
  have e : |(-1) * b 0 - (-1) * a 0| = |a 0 - b 0| := by congr 1; ring
  unfold OnCirc midX radius
  rw [flip_fst, flip_fst, flip_fst, flip_snd, flip_snd, e, hl]
  constructor <;> intro h <;> linear_combination h

theorem cp_flip (R : View m) {a b : P} (hl : a 1 = b 1) (y : P) :
    cp R (flip (-1) a) (flip (-1) b) (flip (-1) y) = refl (-1) (cp R b a y) := by
  unfold cp
  rw [← bend_refl]
  congr 1
  have e : |(-1) * b 0 - (-1) * a 0| = |a 0 - b 0| := by congr 1; ring
  refine Prod.ext ?_ ?_
  · simp only [Program.unit, InnerPoint.refl, midX, radius, flip_fst, e]; ring
  · simp only [Program.unit, InnerPoint.refl, radius, flip_fst, flip_snd, e, hl]

theorem rat_flip {a b y : P} (hl : a 1 = b 1) (h : RatPt b a y) :
    RatPt (flip (-1) a) (flip (-1) b) (flip (-1) y) := by
  obtain ⟨⟨h1, h2, h3⟩, u, r, h4, h5⟩ := h
  have e : |(-1) * b 0 - (-1) * a 0| = |a 0 - b 0| := by congr 1; ring
  unfold RatPt
  simp only [midX, radius, flip_fst, flip_snd, e] at h4 h5 ⊢
  refine ⟨⟨by linarith, by linarith, by rw [hl]; exact h3⟩, 1 - u, r, ?_, ?_⟩
  · rw [pi_sub_rat, Real.cos_pi_sub, h4]; ring
  · rw [pi_sub_rat, Real.sin_pi_sub, h5, hl]

theorem flip_neg (y : P) : flip (-1) (flip (-1) y) = y := flip_flip neg_pm y

theorem kind3_mirror (hm : 0 < m) {p : Config n} (h : Kind3 m (fun j => flip (-1) (p j)) col i (flip (-1) x)) :
    Kind3 m p col i x := by
  rcases h with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨a, b, hl, hab, hi, si, hlow, hx, hx1, hr, hf, hP⟩
  · exact .stay (Distinct.flip_injective neg_pm h)
  · simp only [flip_fst, flip_snd] at h1 h2 h3
    refine .right (fun r hr => ?_) (by linarith) h3
    rcases h1 r hr with h | ⟨h, h'⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, h'⟩
  · simp only [flip_fst, flip_snd] at h1 h2 h3
    refine .left (fun r hr => ?_) (by linarith) h3
    rcases h1 r hr with h | ⟨h, h'⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, h'⟩
  · have e : ∀ u v : ℝ, |(-1) * u - (-1) * v| = |u - v| := fun u v => by
      rw [show (-1) * u - (-1) * v = -(u - v) by ring, abs_neg]
    have e2 : ∀ u v : ℝ, (-1) * u = (-1) * v ↔ u = v := fun u v => by constructor <;> intro h <;> linarith
    simp only [flip_fst, flip_snd, e, e2, ne_eq] at h0 h1 h2
    exact .short h0 h1 h2 fun c d k1 k2 k3 => h3 d c (by simp only [flip_snd]; exact k1.symm)
      (by simp only [flip_fst]; linarith) (rat_flip k1.symm k3)
  · simp only [flip_fst, flip_snd] at hl hab hx1
    have hab' : p b 0 < p a 0 := by linarith
    have hB : Bod (fun j => flip (-1) (p j)) a b = Bod p b a := by
      ext j; rw [mem_bod, mem_bod, circ_flip hl]; tauto
    have hN : Num (fun j => flip (-1) (p j)) m a b = Num p m b a := by unfold Num; rw [hB]
    have hlow' : ∀ j ∈ Bod p b a, p j 1 < p b 1 := fun j hj => by
      have := hlow j (hB ▸ hj); simp only [flip_snd] at this; rw [← hl]; exact this
    rw [hN, hB] at hP
    simp only [cp_flip _ hl] at hP
    refine .long b a hl.symm hab' ((circ_flip hl).1 hi)
      (fun j h1 h2 => (circ_flip hl).1 (si j h1 ((sees_flip neg_pm p i j).2 h2)))
      hlow' ((circ_flip hl).1 hx) (by rw [← hl]; exact hx1) ?_ (fun r h => hf r (by rw [h]))
      (prot_mirror (fun j hj => (cp_low hm hab' (mem_bod.1 hj).2.2 (hlow' j hj)).1) hP)
    have := rat_flip (a := flip (-1) (p b)) (b := flip (-1) (p a)) (y := flip (-1) x)
      (by simp only [flip_snd]; exact hl.symm) hr
    rwa [flip_neg, flip_neg, flip_neg] at this

/-! ### Every target of the rule is of one of the kinds -/

section Local

variable (hm : 0 < m) (hq : Function.Injective q)

theorem mem_vis {y : P} : y ∈ (globalView col q i).image Prod.fst ↔ ∃ j, j ≠ i ∧ SeesOpaque q i j ∧ q j = y := by
  simp only [globalView, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨j, ⟨h, h'⟩, rfl⟩, rfl⟩; exact ⟨j, h, h', rfl⟩
  · rintro ⟨j, h, h', rfl⟩; exact ⟨_, ⟨j, ⟨h, h'⟩, rfl⟩, rfl⟩

include hq

theorem own_not : q i ∉ (globalView col q i).image Prod.fst := fun h => by
  obtain ⟨j, h1, -, h2⟩ := mem_vis.1 h; exact h1 (hq h2)

theorem ray_vis {r : Fin n} (hr : r ≠ i) : ∃ y ∈ (globalView col q i).image Prod.fst, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
    y 0 - q i 0 = t * (q r 0 - q i 0) ∧ y 1 - q i 1 = t * (q r 1 - q i 1) := by
  obtain ⟨k, hk, hv, t, h⟩ := Distinct.exists_sees hq hr
  exact ⟨q k, mem_vis.2 ⟨k, hk, hv, rfl⟩, t, h⟩

/-- Every robot is the observer, in sight, or behind one in sight. -/
theorem behind (r : Fin n) : ∃ v ∈ insert (q i) ((globalView col q i).image Prod.fst), ∃ c : ℝ, 1 ≤ c ∧
    out (q i) v c = q r := by
  by_cases h : r = i
  · refine ⟨q i, Finset.mem_insert_self _ _, 1, le_rfl, ?_⟩
    rw [h]; refine P_ext ?_ ?_ <;> simp [out]
  · obtain ⟨y, hy, t, t0, t1, e0, e1⟩ := ray_vis (col := col) hq h
    refine ⟨y, Finset.mem_insert_of_mem hy, 1 / t, (one_le_div t0).2 t1, P_ext ?_ ?_⟩
    · show q i 0 + 1 / t * (y 0 - q i 0) = q r 0
      rw [e0]; field_simp; ring
    · show q i 1 + 1 / t * (y 1 - q i 1) = q r 1
      rw [e1]; field_simp; ring

theorem short_kind (h : Short ((globalView col q i).image Prod.fst) (q i) x) : Kind3 m q col i x := by
  obtain ⟨⟨hF, -⟩, h0, h1, h2⟩ := h
  refine .short h0 (fun r hr => ?_) ?_ fun c d k1 k2 => ?_
  · obtain ⟨y, hy, t, t0, t1, e0, -⟩ := ray_vis (col := col) hq (fun e : r = i => hr (by rw [e]))
    have hy0 : y 0 ≠ q i 0 := fun e => by
      rw [e, sub_self] at e0
      exact (mul_ne_zero t0.ne' (sub_ne_zero.2 hr)) e0.symm
    have h3 : horiz (q i) ((globalView col q i).image Prod.fst) ≤ |y 0 - q i 0| :=
      Distinct.lowOf_le (Finset.mem_filter.2 ⟨hy, hy0⟩) fun y => |y 0 - q i 0|
    rw [e0, abs_mul, abs_of_pos t0] at h3
    have h4 : t * |q r 0 - q i 0| ≤ 1 * |q r 0 - q i 0| := mul_le_mul_of_nonneg_right t1 (abs_nonneg _)
    linarith
  · rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · refine Or.inl ⟨h2, fun r hr hr1 => ?_⟩
      obtain ⟨y, hy, t, t0, t1, e0, e1⟩ := ray_vis (col := col) hq (fun e : r = i => lt_irrefl _ (e ▸ hr1))
      have h4 : 0 < t * (q r 1 - q i 1) := mul_pos t0 (by linarith)
      have h5 : t * (q r 1 - q i 1) ≤ 1 * (q r 1 - q i 1) := mul_le_mul_of_nonneg_right t1 (by linarith)
      rw [hr, sub_self, mul_zero] at e0
      have := h3 y hy (by linarith) (by linarith)
      linarith
    · refine Or.inr ⟨h2, fun r hri hr => ?_⟩
      obtain ⟨y, hy, t, t0, t1, e0, e1⟩ := ray_vis (col := col) hq hri
      rw [hr, sub_self, mul_zero] at e0
      have := h3 y hy (by linarith)
      have h4 : 0 < t * (q r 1 - q i 1) := by linarith
      linarith [(mul_pos_iff_of_pos_left t0).1 h4]
  · obtain ⟨v, hv, c', c1, e1⟩ := behind (col := col) (i := i) hq c
    obtain ⟨w, hw, d', d1, e2⟩ := behind (col := col) (i := i) hq d
    have := hF v hv w hw c' d' c1 d1
    rw [e1, e2] at this
    exact this k1 k2

include hm

/-- **A long move**, by its target `u` in the chart. -/
theorem go_kind {a b : Fin n} (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) (hi : OnCirc (q a) (q b) (q i))
    (si : ∀ j, j ≠ i → SeesOpaque q i j → OnCirc (q a) (q b) (q j)) (hlow : ∀ j ∈ Bod q a b, q j 1 < q a 1)
    {u : ℝ × ℝ} (hT : Target u) (hf : ∀ j ∈ Bod q a b, u ≠ cp (Num q m a b) (q a) (q b) (q j))
    (hP : Prot (Num q m a b) (fun j => cp (Num q m a b) (q a) (q b) (q j)) col (Bod q a b) a b i u) :
    Kind3 m q col i (perform3 (viewAt (q a) (q b) (q i) (globalView col q i)) (q a) (q b) (q i)
      ((globalView col q i).image Prod.fst) (.go u)) := by
  obtain ⟨g1, g2, g3, g4⟩ := go_spec (D := viewAt (q a) (q b) (q i) (globalView col q i)) hm (z := q i)
    ((globalView col q i).image Prod.fst) hab hT
  rw [cp_num (view_num hm hq hl hab hi si)] at g4
  refine .long a b hl hab hi si hlow g1 g2 g3 (fun r h => ?_) (by rw [g4]; exact hP)
  by_cases ha : r = a
  · rw [h, ha] at g2; exact lt_irrefl _ g2
  by_cases hb : r = b
  · rw [h, hb, hl] at g2; exact lt_irrefl _ g2
  · exact hf r (mem_bod.2 ⟨ha, hb, h ▸ g1⟩) (by rw [← g4, h])

/-- **An end goes inside.** -/
theorem leave_kind {a b : Fin n} (hl : q a 1 = q b 1) (hab : q a 0 < q b 0) {s : ℝ}
    (hs : (i = a ∧ s = -1) ∨ (i = b ∧ s = 1))
    (hL : Leaves3 (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst) s) :
    Kind3 m q col i (perform3 (viewAt (q a) (q b) (q i) (globalView col q i)) (q a) (q b) (q i)
      ((globalView col q i).image Prod.fst) (.go ((cv q col a b i).grid s (freeIdx (cv q col a b i) s)))) := by
  obtain ⟨-, hC, -, o, ho, ho'⟩ := hL
  obtain ⟨ca, cb⟩ := circ_ends (q := q) hl
  have hi : OnCirc (q a) (q b) (q i) := by
    rcases hs with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact ca
    · exact cb
  have hs' : s = 1 ∨ s = -1 := hs.symm.imp (fun h => h.2) fun h => h.2
  have si : ∀ j, j ≠ i → SeesOpaque q i j → OnCirc (q a) (q b) (q j) := fun j h1 h2 => by
    by_cases ha : q j = q a
    · rw [ha]; exact ca
    by_cases hb : q j = q b
    · rw [hb]; exact cb
    exact (hC _ (mem_vis.2 ⟨j, h1, h2, rfl⟩) ha hb).2
  have hBi : ∀ j ∈ Bod q a b, j ≠ i := fun j hj e => by
    rcases hs with ⟨h, -⟩ | ⟨h, -⟩
    · exact (mem_bod.1 hj).1 (e.trans h)
    · exact (mem_bod.1 hj).2.1 (e.trans h)
  have hlow : ∀ j ∈ Bod q a b, q j 1 < q a 1 := fun j hj => by
    obtain ⟨h1, h2, h3⟩ := mem_bod.1 hj
    exact (hC _ (mem_vis.2 ⟨j, hBi j hj, long_sees_circ hq hi si h3 (hBi j hj), rfl⟩) (fun e => h1 (hq e))
      fun e => h2 (hq e)).1
  have hN : (cv q col a b i).n = (Num q m a b).n := (chart_n hm).trans (view_num hm hq hl hab hi si)
  obtain ⟨f1, f2, f3⟩ := freeIdx_spec (E := cv q col a b i) hm s
  refine go_kind hm hq hl hab hi si hlow (target_grid hm hs' f1 f2.le) (fun j hj h => ?_) (.leave ?_ ?_)
  · exact f3 _ ((others_cv hm hq hl hab hi si _).2 ⟨j, hj, hBi j hj, rfl⟩) h.symm
  · obtain ⟨j, hj, -, rfl⟩ := (others_cv hm hq hl hab hi si o).1 ho
    refine ⟨j, hj, ?_⟩
    have h1 : heirPt (Num q m a b) = heirPt (cv q col a b i) := by
      funext s; unfold heirPt; rw [alpha_num hN]
    rw [h1, heir_snd, ← heir_snd (E := cv q col a b i) s]
    exact congrArg Prod.snd ho'
  · rw [side_grid hs' f2]; exact hs

omit hm hq in
theorem left_mem {S : Finset P} (hS : S.Nonempty) : leftEnd S ∈ S ∧ ∀ y ∈ S, leftEnd S 0 ≤ y 0 := by
  obtain ⟨y, hy, e⟩ := lowOf_mem hS fun y : P => y 0
  obtain ⟨y', hy', e'⟩ := lowOf_mem (S := S.filter fun q => q 0 = lowOf S fun q => q 0)
    ⟨y, Finset.mem_filter.2 ⟨hy, e⟩⟩ fun y : P => y 1
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy'
  have : leftEnd S = y' := P_ext (by simp only [leftEnd]; exact h2.symm) (by simp only [leftEnd]; exact e'.symm)
  refine ⟨this ▸ h1, fun z hz => ?_⟩
  rw [this, h2]; exact Distinct.lowOf_le hz fun y : P => y 0

omit hm hq in
theorem right_mem {S : Finset P} (hS : S.Nonempty) : rightEnd S ∈ S ∧ ∀ y ∈ S, y 0 ≤ rightEnd S 0 := by
  obtain ⟨y, hy, e⟩ := lowOf_mem hS fun y : P => -y 0
  have e2 : y 0 = highOf S fun y => y 0 := by unfold highOf; rw [← e, neg_neg]
  obtain ⟨y', hy', e'⟩ := lowOf_mem (S := S.filter fun q => q 0 = highOf S fun q => q 0)
    ⟨y, Finset.mem_filter.2 ⟨hy, e2⟩⟩ fun y : P => y 1
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy'
  have : rightEnd S = y' := P_ext (by simp only [rightEnd]; exact h2.symm) (by simp only [rightEnd]; exact e'.symm)
  refine ⟨this ▸ h1, fun z hz => ?_⟩
  rw [this, h2]; exact Distinct.le_highOf hz fun y : P => y 0

omit hm in
theorem sight : Distinct.Sight (q i) ((globalView col q i).image Prod.fst) {r | ∃ j, j ≠ i ∧ q j = r} := by
  refine ⟨fun y hy => ?_, ?_, ?_⟩
  · obtain ⟨j, h1, -, h2⟩ := mem_vis.1 hy; exact ⟨j, h1, h2⟩
  · rintro _ ⟨j, hj, rfl⟩; exact ray_vis hq hj
  · rintro ⟨j, hj, h⟩; exact hj (hq h)

/-- **A terminal robot.** -/
theorem end_kind (hT : LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨
    RightTerm (q i) ((globalView col q i).image Prod.fst)) :
    Kind3 m q col i (endRule3 (q i) (globalView col q i) ((globalView col q i).image Prod.fst)) := by
  have hown := own_not (col := col) (i := i) hq
  have hsi := sight (col := col) (i := i) hq
  have hvis : ∀ y ∈ (globalView col q i).image Prod.fst, ∃ j, q j = y := fun y hy => by
    obtain ⟨j, -, -, h⟩ := mem_vis.1 hy; exact ⟨j, h⟩
  have hLK := fun a b => leave_kind (col := col) (i := i) (a := a) (b := b) hm hq
  set S := (globalView col q i).image Prod.fst with hS
  have hz := Finset.mem_insert_self (q i) S
  have hB : ∀ y ∈ insert (q i) S, bottom (insert (q i) S) ≤ y 1 := fun y hy => Distinct.lowOf_le hy _
  -- a drop is strictly outwards
  have key : ¬ ((∀ y ∈ S, y 0 ≠ q i 0) ∧ ∀ y ∈ S, q i 1 ≤ y 1) →
      bottom (insert (q i) S) < q i 1 ∨ ∃ y ∈ S, y 0 = q i 0 ∧ q i 1 < y 1 := by
    intro h
    rcases (hB _ hz).lt_or_eq with h1 | h1
    · exact Or.inl h1
    · right
      have h2 : ∀ y ∈ S, q i 1 ≤ y 1 := fun y hy => h1 ▸ hB y (Finset.mem_insert_of_mem hy)
      by_contra h3
      exact h ⟨fun y hy h0 => h3 ⟨y, hy, h0, lt_of_le_of_ne (h2 y hy) fun e => hown (P_ext h0 e.symm ▸ hy)⟩, h2⟩
  unfold endRule3
  split_ifs with c1 c2 c3 c4
  · -- the left end on the level of a robot in sight
    unfold endDest3
    split_ifs with d
    · obtain ⟨y, hy, hy1⟩ := c1.2
      obtain ⟨hbS, -⟩ := right_mem ⟨y, hy⟩
      obtain ⟨b, hb⟩ := hvis _ hbS
      have hab : q i 0 < q b 0 := by
        rw [hb]; rcases c2 _ hbS with h | ⟨h, -⟩
        · exact h
        · exact absurd h (c1.1 _ hbS)
      rw [← hb] at d ⊢
      exact hLK i b d.1 hab (Or.inl ⟨rfl, rfl⟩) d
    · exact .stay rfl
  · have c5 := hT.resolve_left c2
    unfold endDest3
    split_ifs with d
    · obtain ⟨y, hy, hy1⟩ := c1.2
      obtain ⟨haS, -⟩ := left_mem ⟨y, hy⟩
      obtain ⟨a, ha⟩ := hvis _ haS
      have hab : q a 0 < q i 0 := by
        rw [ha]; rcases c5 _ haS with h | ⟨h, -⟩
        · exact h
        · exact absurd h (c1.1 _ haS)
      rw [← ha] at d ⊢
      exact hLK a i d.1 hab (Or.inr ⟨rfl, rfl⟩) d
    · exact .stay rfl
  · exact .stay rfl
  · refine .right (fun r hr => Distinct.rightTerm_all hsi c4 _ ⟨r, hr, rfl⟩) ?_ (hB _ hz)
    show q i 0 < highOf (insert (q i) S) (fun y => y 1 + y 0) - bottom (insert (q i) S)
    have h1 := Distinct.le_highOf hz fun y : P => y 1 + y 0
    simp only at h1
    rcases key c3 with h | ⟨y, hy, h2, h3⟩
    · linarith
    · have h4 := Distinct.le_highOf (S := insert (q i) S) (Finset.mem_insert_of_mem hy) fun y : P => y 1 + y 0
      simp only at h4
      linarith [hB _ hz]
  · refine .left (fun r hr => Distinct.leftTerm_all hsi (hT.resolve_right c4) _ ⟨r, hr, rfl⟩) ?_ (hB _ hz)
    show bottom (insert (q i) S) - highOf (insert (q i) S) (fun y => y 1 - y 0) < q i 0
    have h1 := Distinct.le_highOf hz fun y : P => y 1 - y 0
    simp only at h1
    rcases key c3 with h | ⟨y, hy, h2, h3⟩
    · linarith
    · have h4 := Distinct.le_highOf (S := insert (q i) S) (Finset.mem_insert_of_mem hy) fun y : P => y 1 - y 0
      simp only at h4
      linarith [hB _ hz]

/-- **A robot between two robots `a`, `b` in sight.** -/
theorem between_kind {a b : Fin n} (ha : q a ∈ (globalView col q i).image Prod.fst)
    (hb : q b ∈ (globalView col q i).image Prod.fst) (h1 : q a 0 ≤ q i 0) (h2 : q i 0 ≤ q b 0) :
    Kind3 m q col i (midRule3 (q a) (q b) (q i) (globalView col q i) ((globalView col q i).image Prod.fst)) := by
  have hown := own_not (col := col) (i := i) hq
  rcases mid_kind hm (globalView col q i) ha hb hown h1 h2 with h | h | ⟨⟨hl, hab⟩, hC, hlt, hall, u, hu, he⟩
  · exact .stay h
  · exact short_kind hq h
  obtain ⟨ca, cb⟩ := circ_ends (q := q) hl
  have ia : i ≠ a := fun e => hown (by rw [e] at ha ⊢; exact ha)
  have ib : i ≠ b := fun e => hown (by rw [e] at hb ⊢; exact hb)
  have hi : i ∈ Bod q a b := mem_bod.2 ⟨ia, ib, hC⟩
  have si : ∀ j, j ≠ i → SeesOpaque q i j → OnCirc (q a) (q b) (q j) := fun j h1 h2 => by
    rcases hall _ (mem_vis.2 ⟨j, h1, h2, rfl⟩) with h | h | h
    · rw [h]; exact ca
    · rw [h]; exact cb
    · exact h.1
  have hlow : ∀ j ∈ Bod q a b, q j 1 < q a 1 := fun j hj => by
    by_cases e : j = i
    · rw [e]; exact hlt
    obtain ⟨j1, j2, j3⟩ := mem_bod.1 hj
    rcases hall _ (mem_vis.2 ⟨j, e, long_sees_circ hq hC si j3 e, rfl⟩) with h | h | h
    · exact absurd (hq h) j1
    · exact absurd (hq h) j2
    · exact h.2
  have hN : (cv q col a b i).n = (Num q m a b).n := (chart_n hm).trans (view_num hm hq hl hab hC si)
  rw [he]
  rcases (reads_cv (col := col) hm hq hl hab hi si hlow).act_prot hm
    (fun j hj => (cp_low hm hab (mem_bod.1 hj).2.2 (hlow j hj)).2)
    (bod_lt hm (hN.trans (num_n hm))) hu with h | ⟨hT, hf, hP⟩
  · refine .stay ?_
    replace h : u = cp (Num q m a b) (q a) (q b) (q i) := h
    rw [← cp_num (view_num (col := col) hm hq hl hab hC si)] at h
    have hR := (radius_pos' hab).ne'
    have h3 : bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u = Program.unit (q a) (q b) (q i) := by
      rw [h]; exact bend_back hm _
    show Program.perform (q a) (q b) (q i) ((globalView col q i).image Prod.fst)
      (.go (bend (warp (viewAt (q a) (q b) (q i) (globalView col q i))) u)) = q i
    rw [h3]
    refine P_ext ?_ ?_
    · simp only [Program.perform, Program.unit]; simp; field_simp; ring
    · simp only [Program.perform, Program.unit]; simp; field_simp; ring
  · exact go_kind hm hq hl hab hC si hlow hT hf (prot_num hN hP)

/-- **Every target of the rule is of one of the kinds.** -/
theorem rule_kind : Kind3 m q col i (rule3 (q i) (globalView col q i)) := by
  unfold rule3
  simp only
  split_ifs with hT
  · exact end_kind hm hq hT
  · obtain ⟨hL, hR⟩ := not_or.1 hT
    unfold LeftTerm at hL
    unfold RightTerm at hR
    push Not at hL hR
    obtain ⟨y, hy, h1, -⟩ := hL
    obtain ⟨y', hy', h1', -⟩ := hR
    obtain ⟨haS, ha⟩ := left_mem ⟨y, hy⟩
    obtain ⟨hbS, hb⟩ := right_mem ⟨y, hy⟩
    obtain ⟨a, -, -, ea⟩ := mem_vis.1 haS
    obtain ⟨b, -, -, eb⟩ := mem_vis.1 hbS
    have := between_kind (a := a) (b := b) (col := col) (i := i) hm hq (by rw [ea]; exact haS) (by rw [eb]; exact hbS)
      (by rw [ea]; exact (ha y hy).trans h1) (by rw [eb]; exact h1'.trans (hb y' hy'))
    rwa [ea, eb] at this

end Local

/-- **Every target of the third revision is of one of the kinds**, whatever the sign of the frame is. -/
theorem dest_kind (hm : 0 < m) {p : Config n} (hp : Function.Injective p) {s : ℝ} (hs : s = 1 ∨ s = -1) (i : Fin n) :
    Kind3 m p col i (destOf revisedThree col s p i) := by
  have hq : Function.Injective fun j => flip s (p j) := (Distinct.flip_injective hs).comp hp
  have h := rule_kind (col := col) (i := i) hm hq
  have e : destOf revisedThree col s p i =
      flip s (rule3 (flip s (p i)) (globalView col (fun j => flip s (p j)) i)) := by
    unfold destOf; rw [view_flip hs]; rfl
  rw [e]
  rcases hs with rfl | rfl
  · simp only [Distinct.flip_id] at h ⊢; exact h
  · exact kind3_mirror hm (by rw [flip_neg]; exact h)

/-- **Without collision, for the third revision** (Theorem 1, p. 23): in one step, whoever is active and whatever
the signs of the frames are, two robots never come to one point, and nobody goes to the place of a robot that stays. -/
theorem keepsDistinct_revStep3 : KeepsDistinct revStep3 := by
  intro n m col _ σ s p hs hp i j h
  by_contra hij
  have hm : 0 < m := Fin.pos (col i)
  have K : ∀ i, Kind3 m p col i (revStep3 n m col σ s p i) := fun i => by
    show Kind3 m p col i (stepOf revisedThree col σ s p i)
    unfold stepOf
    split_ifs
    · exact dest_kind hm hp (hs i) i
    · exact .stay rfl
  have hi := K i
  rw [h] at hi
  exact kind3_ne hm hp hij hi (K j)

end Kinds

end

end MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
