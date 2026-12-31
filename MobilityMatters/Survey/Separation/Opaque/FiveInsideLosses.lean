module

public import MobilityMatters.Survey.Separation.Opaque.FiveLoudLosses
public import MobilityMatters.Survey.Separation.Opaque.FiveCircleMoves
public import MobilityMatters.Survey.Separation.Opaque.FiveAfterBoth

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: four robots, losses in rounds in which an end goes inside

Hub task #7315 (continues #7279, `Opaque/FiveLoudLosses.lean`), on **our revised program** (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the
algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the widenings and the ends that go inside belong to
Lemma 3, pp. 18-19).  No survey row is booked.

A round is a **loss** (`FiveMixedRoundsLoss`) or **wild** (`FiveMixedRoundsWild`) as in `Opaque/FiveMixedRounds.lean`.  `Pair o p e f`: `e`, `f` are the two ends, level, all
others strictly lower; `e` is the end of the side `o`.  `Departure`: an end goes inside in this round.  The **heir place** of `e` is the place on the semicircle over the ends at the
angle `brk m` (`FivePairRoundsHeir`); an end goes inside only if it sees a robot there.  "Every choice" means every `χ` with `Chooser χ`; this and `Run` are hypotheses.

| source | Lean name | status |
|---|---|---|
| where an end goes inside: onto the semicircle over the ends, in its own half, and all others in its sight are on this semicircle | `fiveInsideLosses_place` | PROVED for every `n`, hypotheses: distinct places, `Pair`, signs `1` or `-1`, this end goes inside |
| a robot on the semicircle in the half of `e` rests or goes towards the column of `e`, while the other robot below is outside the disc | `fiveInsideLosses_out` | PROVED, hypotheses: `Chooser χ`, distinct places, `Pair`, signs, no other robots |
| all four robots on the semicircle and an end goes inside: no loss, unless the round is wild | `fiveInsideLosses_all_rim` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, `Pair` |
| the round described under "The result" | `FiveInsideLossesCross` | DEFINED |
| **item (1): the loss rounds, not wild, in which an end goes inside are exactly these rounds**, for one end or the other | `fiveInsideLosses_iff` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, `Pair` in this round |
| **such a round occurs**, in round `0` of a run with two colours | `fiveInsideLosses_run` | PROVED, hypothesis: `Chooser χ` |
| from an end that goes inside, while the other does not, until the next pair: at most ten losses, wild ones included | `fiveInsideLosses_gap` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, `Pair` |
| **item (2): losses that are not wild `≤ 2 + 13 D`, all losses `≤` wild rounds `+ 2 + 13 D`**, `D` the number of rounds in which an end goes inside | `fiveInsideLosses_count`, `fiveInsideLosses_all` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, `Pair` in round `t`, and `hB`: from a `Pair` never both ends go inside in one round |
| item (3): until the first full semicircle `D ≤ 1` and `hB` holds, so all losses `≤` wild rounds `+ 15` | no name | NOT STATED here: it needs `FiveFourWhole.fiveFourWhole_once` and `fiveFourWhole_both`, and with that import the closure is 91, over the limit 90 of the task; the proof is in the notes of #7315 |
| item (2) without `hB`, that is after a full semicircle from which both ends went inside | no name | OPEN |
| whether 13 is the best number | no name | OPEN; it is a rough count |
| five robots or more | no name | OPEN |
| the bound on the moves of the ends (Lemma 3, pp. 18-19, for our `step5`) | `RevisedFive.Widenings5` | FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.  Not used |
| the all-choices six-robot bound on our `step5`: `Goal3` within `K` epochs from every start (Lemma 3, pp. 18-19; Theorem 1, p. 23) | `∀ χ, Chooser χ → FiveCircleFlagGoal χ 6 K` (for every `K`) | FALSE as a statement for every choice and every `K` (`SixGoalEndsThree.sixGoalEndsThree_goal`, PROVED, no hypothesis): one `χ` with `Chooser χ` has `¬ FiveCircleFlagGoal χ 6 K` for every `K`; it does not refute other individual choices.  Not used |
| the flag back on the semicircle | `FiveWidenings.FlagBack5` | FALSE (`FiveFlagFive.fiveFlagFive_not`, PROVED, no hypothesis; hub task #7346: five robots, two colours), not used |
| the other open statements | `Wides5`, `Leaves5`, `Quiet5`, `Lifts5`, `Relays5`, `Answers5` | OPEN, not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The result

There is one pair of kinds only: **one end goes inside and the other end goes out**.  The two robots below rest; `j` is on the heir place of `e`; `k` is behind `j`, as seen from `e`, outside the disc;
and `k` is on the line through the new places of the ends, between the columns of the new place of `e` and of `j`.  In particular no robot below moves in such a round, so none of the kinds 1 to 5 of
`FiveSideRoundsKind` occurs in it.  Neither end uses the choice `χ`, so the example is one for every choice.  It is also a loss with a moving end in a run of the program; the losses of
`FiveLoudLosses.FiveLoudLossesHit`, in which an end goes out and a robot below moves, are seen in a search only.

## The argument

* **`e` sees `k`.**  Then all four are on the semicircle.  In the end phase no end moves, so nobody dives, and all places after the round are on this semicircle.  Three places of a circle are not in line.
* **`e` does not see `k`.**  Then `k` is behind the heir `j`, so it is outside the disc and rests.  The other end `f` sees `k`, so it does not go inside.
  - *`e` and `j` move.*  `j` slides away from the middle column and `e` lands nearer to it than `j` was.  So the chord between the two new places crosses the chord from the old place of `e` to that of `j`
    inside the disc, and `k`, further out on the second line, is not on the first.
  - *`e` and `f` move.*  `f` goes out on the level of the ends.  The line of the new places is deeper than `j` in the column of `j`, so `j` is not on it, and it meets the ray from `e` through `j` only
    between the two columns.
* **The example.**  The new place of `e` does not depend on the distance of the hidden robot, and that of `f` is an explicit function of it.  The intermediate value theorem gives a distance with `k` on the line.
* **The count.**  Before an end goes inside at most two losses are not wild (`FiveLoudLosses.fiveLoudLosses_count`).  Then one round, and at most ten until the next pair, since the end on top rests and so a loss
  needs a robot that is no end (`FiveCircleMoves.fiveCircleMoves_pair`).  Then the same again.

## The search before the proof

A scratch program with the whole program, about 7 CPU-minutes, in the notes of #7315 (not in the repository); 1500 bits, not exact arithmetic, and `Free5` is tested by a finite list.  3880 starts with a robot planted on
the heir place: an end that goes inside with the heir as second mover (1677 tries) or with the other end inside too (412) gave no loss; with the other end going out (559) it gave 295, all of them from starts with the
fourth robot placed on the line by bisection.  4816 random runs with nothing planted: 3192 rounds in which an end goes inside, no loss.  Control with the same code: 2779 whole runs, all end separated.  This is
evidence, no proof.

## What is left, as a flat list

1. Rounds after a full semicircle from which both ends went inside.
2. The best number for one round in which an end goes inside.
3. The same for five robots or more.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveInsideLosses

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.ThreeInside
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveFar
open MobilityMatters.Survey.Separation.Opaque.FiveBills
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveLonely
open MobilityMatters.Survey.Separation.Opaque.FiveMixedRounds
open MobilityMatters.Survey.Separation.Opaque.FiveSideRounds
open MobilityMatters.Survey.Separation.Opaque.FiveLossKinds
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveAfterBoth
open MobilityMatters.Survey.Separation.Opaque.FiveLoudLosses

noncomputable section

open Classical

/-! ## Numbers: three places of a circle, and lines through a place outside -/

section Numbers

/-- Three different places of a circle are not in line. -/
theorem fiveInsideLosses_circle {A B x y z : P} (hx : Rim A B x) (hy : Rim A B y) (hz : Rim A B z) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    turn x y z ≠ 0 := by
  intro T
  unfold Rim at hx hy hz
  unfold turn at T
  obtain ⟨u, hu⟩ : ∃ u, u = y 0 - x 0 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = y 1 - x 1 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = z 0 - x 0 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = z 1 - x 1 := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = 2 * x 0 - A 0 - B 0 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = 2 * (x 1 - A 1) := ⟨_, rfl⟩
  have T' : u * q - v * p = 0 := by rw [hu, hv, hp, hq]; linarith
  have Ey : u ^ 2 + v ^ 2 + α * u + β * v = 0 := by rw [hu, hv, hα, hβ]; linear_combination hy - hx
  have Ez : p ^ 2 + q ^ 2 + α * p + β * q = 0 := by rw [hp, hq, hα, hβ]; linear_combination hz - hx
  have k1 : (p - u) * (u * p + v * q) = 0 := by linear_combination u * Ez - p * Ey - (q + v + β) * T'
  have k2 : (q - v) * (u * p + v * q) = 0 := by linear_combination v * Ez - q * Ey + (p + α + u) * T'
  by_cases h : u * p + v * q = 0
  · have hD : u ^ 2 + v ^ 2 ≠ 0 := fun h0 => xy (P_ext (by nlinarith [sq_nonneg u, sq_nonneg v]) (by nlinarith [sq_nonneg u, sq_nonneg v]))
    have p0 : p * (u ^ 2 + v ^ 2) = 0 := by linear_combination u * h - v * T'
    have q0 : q * (u ^ 2 + v ^ 2) = 0 := by linear_combination v * h + u * T'
    have p0 := (mul_eq_zero.1 p0).resolve_right hD
    have q0 := (mul_eq_zero.1 q0).resolve_right hD
    exact xz (P_ext (by linarith) (by linarith))
  · have p0 := (mul_eq_zero.1 k1).resolve_right h
    have q0 := (mul_eq_zero.1 k2).resolve_right h
    exact yz (P_ext (by linarith) (by linarith))

/-- A place of the semicircle by its slope, seen from the end. -/
theorem fiveInsideLosses_slope {W a h : ℝ} (a0 : 0 < a) (h0 : 0 < h) (hC : h ^ 2 = a * (W - a)) : ∃ t, 0 < t ∧ h = t * a ∧ a = W / (1 + t ^ 2) := by
  refine ⟨h / a, div_pos h0 a0, by field_simp, ?_⟩
  have : W = a * (1 + (h / a) ^ 2) := by field_simp; linarith
  rw [eq_div_iff (by positivity)]; linarith

/-- **Two chords that cross**: `(a, h)`, `(a', h')`, `(b, g)` are on the semicircle over `0`, `W`, in the order `a' < a < b`.  Then no place on the line through `0`
and `(a, h)`, beyond `(a, h)`, is on the line through the other two. -/
theorem fiveInsideLosses_chord {W a h a' h' b g s : ℝ} (a0 : 0 < a') (aa : a' < a) (ab : a < b) (h0 : 0 < h) (h0' : 0 < h') (g0 : 0 < g)
    (hC : h ^ 2 = a * (W - a)) (hC' : h' ^ 2 = a' * (W - a')) (hG : g ^ 2 = b * (W - b)) (s1 : 1 < s) :
    (b - a') * (s * h - h') ≠ (g - h') * (s * a - a') := by
  obtain ⟨t, t0, e1, e2⟩ := fiveInsideLosses_slope (a0.trans aa) h0 hC
  obtain ⟨t', t0', e1', e2'⟩ := fiveInsideLosses_slope a0 h0' hC'
  obtain ⟨w, w0, e3, e4⟩ := fiveInsideLosses_slope ((a0.trans aa).trans ab) g0 hG
  have W0 : 0 < W := by nlinarith [sq_nonneg h, mul_pos h0 h0]
  have d1 : 0 < 1 + t ^ 2 := by positivity
  have d2 : 0 < 1 + t' ^ 2 := by positivity
  have d3 : 0 < 1 + w ^ 2 := by positivity
  have tt : t < t' := by
    rw [e2, e2', div_lt_div_iff_of_pos_left W0 d2 d1] at aa
    nlinarith
  have tw : w < t := by
    rw [e2, e4, div_lt_div_iff_of_pos_left W0 d1 d3] at ab
    nlinarith
  have k0 : g * a' - b * h' < 0 := by
    rw [e3, e1']
    have := mul_pos (mul_pos ((a0.trans aa).trans ab) a0) (sub_pos.2 (tw.trans tt))
    nlinarith
  have k1 : 0 < (b - a') * (h - h') - (g - h') * (a - a') := by
    have : (b - a') * (h - h') - (g - h') * (a - a') =
        W ^ 2 * ((t' - t) * (t - w) * (t' - w)) / ((1 + t ^ 2) * (1 + t' ^ 2) * (1 + w ^ 2)) := by
      rw [e1, e1', e3, e2, e2', e4]; field_simp; ring
    rw [this]
    exact div_pos (mul_pos (pow_pos W0 2) (mul_pos (mul_pos (sub_pos.2 tt) (sub_pos.2 tw)) (sub_pos.2 (tw.trans tt)))) (mul_pos (mul_pos d1 d2) d3)
  intro he
  nlinarith [mul_pos (show 0 < s by linarith) k1, mul_pos (sub_pos.2 s1) (neg_pos.2 k0)]

/-- **The line of the ends**: `(a, h)` and `(b, g)` are on the semicircle over `0`, `W`, with `a < b` in the half of `0`; the line through `(b, g)` and a place at level `0`
beyond `W` meets the ray from `0` through `(a, h)` only between the columns of both, beyond `(a, h)`. -/
theorem fiveInsideLosses_between {W a h b g s F : ℝ} (a0 : 0 < a) (ab : a < b) (bW : 2 * b ≤ W) (h0 : 0 < h) (g0 : 0 < g) (hC : h ^ 2 = a * (W - a))
    (hG : g ^ 2 = b * (W - b)) (hF : W < F) (s1 : 1 ≤ s) (hl : g * (F - s * a) = s * h * (F - b)) : 1 < s ∧ s * a < b := by
  have hg : h < g := by
    by_contra hno
    nlinarith [mul_pos (sub_pos.2 ab) (show 0 < W - a - b by linarith)]
  have s1' : 1 < s := by
    rcases s1.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at hl
      nlinarith [mul_pos (sub_pos.2 hg) (show 0 < F - b by linarith), mul_pos g0 (sub_pos.2 ab)]
  refine ⟨s1', ?_⟩
  by_contra hno
  have hno := not_lt.1 hno
  have b0 := a0.trans ab
  have sl : g * a < h * b := by
    by_contra hn
    have h1 : (h * b) ^ 2 ≤ (g * a) ^ 2 := pow_le_pow_left₀ (by positivity) (not_lt.1 hn) 2
    have h2 : (h * b) ^ 2 - (g * a) ^ 2 = a * b * (W * (b - a)) := by rw [mul_pow, mul_pow, hC, hG]; ring
    have : 0 < a * b * (W * (b - a)) := mul_pos (mul_pos a0 b0) (mul_pos (by linarith) (sub_pos.2 ab))
    linarith
  have sh : g < s * h := by
    by_contra hn
    nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hn) b0.le, mul_lt_mul_of_pos_left sl (show 0 < s by linarith), mul_le_mul_of_nonneg_left hno g0.le]
  nlinarith [mul_pos (sub_pos.2 sh) (show 0 < F - b by linarith), mul_nonneg g0.le (sub_nonneg.2 hno)]

/-- A place beyond the semicircle on a ray from the end is outside the disc. -/
theorem fiveInsideLosses_beyond {W a h t : ℝ} (W0 : 0 < W) (t0 : 0 < t) (t1 : t < 1) (a0 : 0 < a) (hC : (t * h) ^ 2 = t * a * (W - t * a)) : a * (W - a) < h ^ 2 := by
  have : t * (t * h ^ 2 - a * (W - t * a)) = 0 := by linear_combination hC
  have := (mul_eq_zero.1 this).resolve_left t0.ne'
  have h1 : t * (a * (W - a)) < t * h ^ 2 := by nlinarith [mul_pos (mul_pos a0 W0) (sub_pos.2 t1)]
  exact lt_of_mul_lt_mul_left h1 t0.le

end Numbers

/-! ## Where an end goes inside -/

section Place

variable {n m : ℕ} {q p : Config n} {col : Fin n → Fin m} {o : ℝ} {e f : Fin n} {χ : Choice}

theorem fiveInsideLosses_grid (hm : 0 < m) {D : View m} {a b z : P} (S : Finset P) (ho : o = 1 ∨ o = -1) :
    ∃ t, 0 < t ∧ t ≤ Real.pi / 2 ∧
      perform3 D a b z S (.go ((chart D).grid o (freeIdx (chart D) o))) 0 = midX a b + radius a b * (o * Real.cos t) ∧
      perform3 D a b z S (.go ((chart D).grid o (freeIdx (chart D) o))) 1 = a 1 - radius a b * Real.sin t := by
  obtain ⟨f1, f2, -⟩ := freeIdx_spec (E := chart D) hm o
  have ha := RevisedThree.alpha_bounds (D := chart D) hm
  have f1' : (1 : ℝ) ≤ freeIdx (chart D) o := by exact_mod_cast f1
  have g1 : (freeIdx (chart D) o : ℝ) * (chart D).alpha ≤ Real.pi / 2 := (StageGrid.grid_ang (D := chart D) hm f2.le).2
  have g2 : 0 < (freeIdx (chart D) o : ℝ) * (chart D).alpha := mul_pos (by linarith) (by linarith [ha.1])
  have w := ThreeGrid.warp_bounds (D := D) hm g2 g1
  have eg : (chart D).grid o (freeIdx (chart D) o) = polar o ((freeIdx (chart D) o : ℝ) * (chart D).alpha) 1 := rfl
  refine ⟨_, w.1, w.2, ?_, ?_⟩
  · show Program.perform a b z S (.go (bend (warp D) ((chart D).grid o (freeIdx (chart D) o)))) 0 = _
    rw [eg, bend_polar (warp_half hm) ho g2 g1]
    simp [Program.perform, polar]
  · show Program.perform a b z S (.go (bend (warp D) ((chart D).grid o (freeIdx (chart D) o)))) 1 = _
    rw [eg, bend_polar (warp_half hm) ho g2 g1]
    simp [Program.perform, polar]; ring

/-- **An end with its partner on its level that goes inside**, in its frame: it lands on the semicircle over both, in its own half, and all others in its sight are
on this semicircle. -/
theorem fiveInsideLosses_leave (hm : 0 < m) (H : Pair o q e f)
    (hT : (o = -1 ∧ LeftTerm (q e) ((globalView col q e).image Prod.fst)) ∨
      (o = 1 ∧ RightTerm (q e) ((globalView col q e).image Prod.fst) ∧ ¬ LeftTerm (q e) ((globalView col q e).image Prod.fst)))
    (hS : ((globalView col q e).image Prod.fst).Nonempty)
    (h : o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0 < o * q e 0) :
    Rim (q e) (q f) (endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst)) ∧
      o * q e 0 + o * q f 0 ≤ 2 * (o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0) ∧
      endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 1 < q e 1 ∧
      ∀ l, l ≠ e → l ≠ f → SeesOpaque q e l → Rim (q e) (q f) (q l) := by
  have hz := Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst)
  have hsp := fiveInside_span hz
  have hL0 : farL (insert (q e) ((globalView col q e).image Prod.fst)) 0 ≤ q e 0 := by
    have := Distinct.lowOf_le hz fun y : P => y 0
    show lowOf _ _ - _ * _ ≤ _
    simp only at this; linarith
  have hR0 : q e 0 ≤ farR (insert (q e) ((globalView col q e).image Prod.fst)) 0 := by
    have := Distinct.le_highOf hz fun y : P => y 0
    show _ ≤ highOf _ _ + _ * _
    simp only at this; linarith
  have trig : ∀ t : ℝ, 0 < t → t ≤ Real.pi / 2 → 0 ≤ Real.cos t ∧ 0 < Real.sin t := fun t t0 t1 =>
    ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], t1⟩, Real.sin_pos_of_pos_of_lt_pi t0 (by linarith [Real.pi_pos])⟩
  unfold endRule5 at h ⊢
  rcases hT with ⟨rfl, hT⟩ | ⟨rfl, hT, hT'⟩
  · simp only [ite_eq_left hT] at h ⊢
    split_ifs at h ⊢ with c2 c3
    · linarith
    · unfold endDest3 at h ⊢
      split_ifs at h ⊢ with d
      · obtain ⟨hbS, -⟩ := right_mem hS
        obtain ⟨b, be, -, hb⟩ := mem_vis.1 hbS
        have hab : q e 0 < q b 0 := by
          rw [hb]; rcases hT _ hbS with h | ⟨h, -⟩
          · exact h
          · exact absurd h (c2.1 _ hbS)
        rw [← hb] at d ⊢
        obtain rfl : b = f := by
          by_contra bf
          have := H.low b be bf; rw [d.1] at this; exact lt_irrefl _ this
        obtain ⟨t, t0, t1, e0, e1⟩ := fiveInsideLosses_grid (D := viewAt (q e) (q b) (q e) (globalView col q e)) (a := q e) (b := q b) (z := q e) hm
          ((globalView col q e).image Prod.fst) (Or.inr rfl)
        obtain ⟨u0, u1⟩ := trig t t0 t1
        have hR := radius_pos' hab
        have eR := radius_of hab
        have k0 := mul_nonneg hR.le u0
        have k1 := mul_pos hR u1
        refine ⟨?_, ?_, ?_, fun l l1 l2 l3 => ?_⟩
        · unfold Rim; rw [e0, e1, eR]; unfold midX
          linear_combination ((q b 0 - q e 0) / 2) ^ 2 * Real.sin_sq_add_cos_sq t
        · rw [e0]; unfold midX; linarith
        · rw [e1]; linarith
        · refine (onCirc_iff hab).1 (d.2.1 (q l) (mem_vis.2 ⟨l, l1, l3, rfl⟩) (fun h => ?_) fun h => ?_).2
          · exact c2.1 (q l) (mem_vis.2 ⟨l, l1, l3, rfl⟩) (by rw [h])
          · have := H.low l l1 l2; rw [h, H.lev] at this; exact lt_irrefl _ this
      · exact absurd h (lt_irrefl _)
    · linarith
  · simp only [ite_eq_right hT'] at h ⊢
    split_ifs at h ⊢ with c2 c3
    · linarith
    · unfold endDest3 at h ⊢
      split_ifs at h ⊢ with d
      · obtain ⟨haS, -⟩ := left_mem hS
        obtain ⟨a, ae, -, ha⟩ := mem_vis.1 haS
        have hab : q a 0 < q e 0 := by
          rw [ha]; rcases hT _ haS with h | ⟨h, -⟩
          · exact h
          · exact absurd h (c2.1 _ haS)
        rw [← ha] at d ⊢
        obtain rfl : a = f := by
          by_contra af
          have := H.low a ae af; rw [d.1] at this; exact lt_irrefl _ this
        obtain ⟨t, t0, t1, e0, e1⟩ := fiveInsideLosses_grid (D := viewAt (q a) (q e) (q e) (globalView col q e)) (a := q a) (b := q e) (z := q e) hm
          ((globalView col q e).image Prod.fst) (Or.inl rfl)
        obtain ⟨u0, u1⟩ := trig t t0 t1
        have hR := radius_pos' hab
        have eR := radius_of hab
        have k0 := mul_nonneg hR.le u0
        have k1 := mul_pos hR u1
        refine ⟨?_, ?_, ?_, fun l l1 l2 l3 => ?_⟩
        · unfold Rim; rw [e0, e1, eR, H.lev]; unfold midX
          linear_combination ((q e 0 - q a 0) / 2) ^ 2 * Real.sin_sq_add_cos_sq t
        · rw [e0]; unfold midX; linarith
        · rw [e1, H.lev]; linarith
        · refine fiveLossKinds_rim H.lev ((onCirc_iff hab).1 (d.2.1 (q l) (mem_vis.2 ⟨l, l1, l3, rfl⟩) (fun h => ?_) fun h => ?_).2)
          · have := H.low l l1 l2; rw [h, H.lev] at this; exact lt_irrefl _ this
          · exact c2.1 (q l) (mem_vis.2 ⟨l, l1, l3, rfl⟩) (by rw [h])
      · exact absurd h (lt_irrefl _)
    · linarith

theorem fiveInsideLosses_rim_flip {s : ℝ} (hs : s = 1 ∨ s = -1) {A B x : P} : Rim (Program.flip s A) (Program.flip s B) (Program.flip s x) ↔ Rim A B x := by
  unfold Rim
  simp only [flip_zero', flip_one']
  rcases hs with rfl | rfl
  · simp only [one_mul]
  · rw [show (-1 * x 0 - -1 * A 0) * (-1 * B 0 - -1 * x 0) = (x 0 - A 0) * (B 0 - x 0) by ring]

/-- **Where an end goes inside**, for every choice: onto the semicircle over both ends, into its own half, below their level; and all others in its sight are on this
semicircle. -/
theorem fiveInsideLosses_place (hp : Function.Injective p) (H : Pair o p e f) {τ : Set (Fin n)} {s : Fin n → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : o * step5 χ n m col τ s p e 0 < o * p e 0) :
    Rim (p e) (p f) (step5 χ n m col τ s p e) ∧ o * p e 0 + o * p f 0 ≤ 2 * (o * step5 χ n m col τ s p e 0) ∧ step5 χ n m col τ s p e 1 < p e 1 ∧
      ∀ l, l ≠ e → l ≠ f → SeesOpaque p e l → Rim (p e) (p f) (p l) := by
  have hσ : e ∈ τ := by
    by_contra h'
    rw [show step5 χ n m col τ s p e = p e from ite_eq_right h'] at h; exact lt_irrefl _ h
  obtain ⟨hv, e1⟩ := fiveInside_turn (χ := χ) (m := m) (col := col) hp (fiveInside_broad H) H.ho H.he hs hσ
  have hq := fl_inj (hs e) hp
  have hne : ((globalView col (fl (s e) p) e).image Prod.fst).Nonempty := by
    obtain ⟨y, hy, -⟩ := ray_vis (col := col) hq H.ne
    exact ⟨y, hy⟩
  have e2 : ∀ x : ℝ, o * s e * (s e * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul (hs e) H.ho).2]
  have e3 : ∀ x : P, o * Program.flip (s e) x 0 = o * s e * x 0 := fun x => by rw [flip_zero', mul_assoc]
  rw [e1, e3] at h ⊢
  obtain ⟨j1, j2, j3, j4⟩ := fiveInsideLosses_leave (Fin.pos (col e)) (H.flip (hs e)) hv hne (by rw [flip_zero', e2]; exact h)
  rw [flip_zero', flip_zero', e2, e2] at j2
  refine ⟨?_, j2, by rw [flip_one'] at j3 ⊢; exact j3, fun l l1 l2 l3 => (fiveInsideLosses_rim_flip (hs e)).1 (j4 l l1 l2 ((sees_flip (hs e) p e l).2 l3))⟩
  rw [← fiveInsideLosses_rim_flip (hs e), Program.flip_flip (hs e)]
  exact j1

end Place

/-! ## The heir slides outwards -/

section Slide

variable {n m : ℕ} {q p : Config n} {col : Fin n → Fin m} {o : ℝ} {i j k a b e f : Fin n} {χ : Choice}

/-- A slide goes away from the middle column. -/
theorem fiveInsideLosses_slide (hχ : Chooser χ) {S : Finset P} {A B z : P} (hab : A 0 < B 0) (ha : A ∈ S) (hz : z ∉ S) (hC : OnCirc A B z) (hlt : z 1 < A 1) :
    (midX A B ≤ z 0 → z 0 < slide5By χ A B z S 0) ∧ (z 0 < midX A B → slide5By χ A B z S 0 < z 0) := by
  have h4 := slideStep_pos hab ha hz (circ_between hab hC hlt).1 hlt
  obtain ⟨w, hw, e⟩ : ∃ w : ℝ, (0 < w ∧ w < 1) ∧ slide5By χ A B z S 0 - z 0 = away A B z * (w * slideStep A B z S) := by
    unfold slide5By
    obtain ⟨w, hw, e⟩ := aim5_param (S := S) (z := z) hχ fun w => lower A B (z 0 + away A B z * w.1 * slideStep A B z S)
    refine ⟨w.1, hw.1, ?_⟩
    rw [e]; simp [lower]; ring
  have hp := mul_pos hw.1 h4
  unfold away at e
  constructor <;> intro h
  · rw [ite_eq_right (not_lt.2 h)] at e; linarith
  · rw [ite_eq_left h] at e; linarith

/-- **While the other robot `k` below is outside, a robot on the semicircle rests or goes away from the middle column**, in its frame. -/
theorem fiveInsideLosses_frame (hχ : Chooser χ) (hq : Function.Injective q) (hl : q a 1 = q b 1) (hab : q a 0 < q b 0)
    (hin : ∀ j, j ≠ a → j ≠ b → q j 1 < q a 1 ∧ q a 0 < q j 0 ∧ q j 0 < q b 0) (ia : i ≠ a) (ib : i ≠ b) (ki : k ≠ i) (ka : k ≠ a) (kb : k ≠ b)
    (hall : ∀ r, r = a ∨ r = b ∨ r = i ∨ r = k) (c5 : OnCirc (q a) (q b) (q i)) (hk : ¬ InDisc (q a) (q b) (q k)) :
    rule5By χ (q i) (globalView col q i) = q i ∨ ((midX (q a) (q b) ≤ q i 0 → q i 0 < rule5By χ (q i) (globalView col q i) 0) ∧
      (q i 0 < midX (q a) (q b) → rule5By χ (q i) (globalView col q i) 0 < q i 0)) := by
  obtain ⟨i1, i2, i3⟩ := hin i ia ib
  have hs := fiveLossKinds_sees hl hin ia ib hall
  rcases mid_frame (col := col) hχ hq hl hab hin ia ib hs with M | ⟨sa, sb, hD, -⟩
  · exact Or.inl M
  obtain ⟨ea, eb⟩ := fiveLossKinds_end (col := col) hab hin ia ib
  have ea := ea sa
  have eb := eb sb
  have hown := own_not (col := col) (i := i) hq
  have haS : q a ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨a, ia.symm, sa, rfl⟩
  have hT : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨ RightTerm (q i) ((globalView col q i).image Prod.fst)) := by
    rw [(term_iff hq).1, (term_iff hq).2]
    rintro (h | h)
    · have := h.le a; linarith
    · have := h.le b; linarith
  have hAb : ¬ (q a 1 < q i 1 ∨ ∃ y, Above (q a) (q b) ((globalView col q i).image Prod.fst) y) := by
    rintro (h | ⟨y, hy, h1, h2, h3⟩)
    · linarith
    · obtain ⟨r, -, -, rfl⟩ := mem_vis.1 hy
      have := (hin r (fun e => h1 (by rw [e])) fun e => h2 (by rw [e])).1; linarith
  have hkL : Loose (q a) (q b) ((globalView col q i).image Prod.fst) (q k) :=
    ⟨mem_vis.2 ⟨k, ki, fiveLoudLosses_sees hin hl ia ib ka kb hall, rfl⟩, hq.ne ka, hq.ne kb, (hin k ka kb).1, fun h => hk (le_of_eq h)⟩
  have go := fiveInsideLosses_slide hχ hab haS hown c5 i1
  unfold rule5By
  rw [ite_eq_right hT, ea, eb]
  unfold midRule5By
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right i1.ne, ite_eq_right hAb, ite_eq_left c5]
  unfold circleRule5By
  have d1 : ¬ ((∀ u, ¬ Loose (q a) (q b) ((globalView col q i).image Prod.fst) u) ∨
      (Clean (q a) (q b) ((globalView col q i).image Prod.fst) ∧ LegalAt (q a) (q b) (q i) (globalView col q i))) := by
    rintro (h | h)
    · exact h _ hkL
    · exact hk (h.1.2 _ hkL)
  rw [ite_eq_right d1]
  split_ifs
  exacts [Or.inr go, Or.inl rfl, Or.inr go, Or.inl rfl]

/-- **The same in the plane, for every choice**: `j` is on the semicircle in the half of the end `e`, `k` is outside.  Then `j` rests or goes towards the column of `e`. -/
theorem fiveInsideLosses_out (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (je : j ≠ e) (jf : j ≠ f) (ke : k ≠ e) (kf : k ≠ f)
    (hjk : j ≠ k) (hall : ∀ r, r = e ∨ r = f ∨ r = j ∨ r = k) {τ : Set (Fin n)} {t : Fin n → ℝ} (ht : ∀ i, t i = 1 ∨ t i = -1)
    (hj : Rim (p e) (p f) (p j)) (hk : ¬ Cap (p e) (p f) (p k)) (hm : o * p e 0 + o * p f 0 < 2 * (o * p j 0)) :
    step5 χ n m col τ t p j = p j ∨ o * p j 0 < o * step5 χ n m col τ t p j 0 := by
  by_cases hσ : j ∈ τ
  swap
  · exact Or.inl (ite_eq_right hσ)
  have hs := ht j
  have e1 : step5 χ n m col τ t p j = Program.flip (t j) (rule5By χ (fl (t j) p j) (globalView col (fl (t j) p) j)) := by
    rw [← dest5 hs]; exact ite_eq_left hσ
  rw [e1]
  generalize t j = s at hs
  have hq := fl_inj hs hp
  have k0 : ∀ k, fl s p k 0 = s * p k 0 := fun k => flip_zero' _ _
  have k1 : ∀ k, fl s p k 1 = p k 1 := fun k => flip_one' _ _
  obtain ⟨a, b, hE, hl, hab, hin⟩ := fiveLossKinds_sides H hs
  have Fj := fiveLoudLosses_flip H hs hE hab (k0 j) (k1 j)
  have Fk := fiveLoudLosses_flip H hs hE hab (k0 k) (k1 k)
  have K : rule5By χ (fl s p j) (globalView col (fl s p) j) = fl s p j ∨
      ((midX (fl s p a) (fl s p b) ≤ fl s p j 0 → fl s p j 0 < rule5By χ (fl s p j) (globalView col (fl s p) j) 0) ∧
        (fl s p j 0 < midX (fl s p a) (fl s p b) → rule5By χ (fl s p j) (globalView col (fl s p) j) 0 < fl s p j 0)) := by
    rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fiveInsideLosses_frame hχ hq hl hab hin je jf hjk.symm ke kf hall (Fj.1.2 hj) fun h => hk (Fk.2.1.1 h)
    · refine fiveInsideLosses_frame hχ hq hl hab hin jf je hjk.symm kf ke (fun r => ?_) (Fj.1.2 hj) fun h => hk (Fk.2.1.1 h)
      rcases hall r with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  rcases K with K | ⟨K1, K2⟩
  · left; rw [K]; exact Program.flip_flip hs _
  right
  have em : midX (fl s p a) (fl s p b) = s * (p e 0 + p f 0) / 2 := by
    unfold midX; rw [k0, k0]; rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  rw [em, k0] at K1 K2
  rw [flip_zero']
  rcases H.ho with rfl | rfl <;> rcases hs with rfl | rfl
  · have := K1 (by linarith); linarith
  · have := K2 (by linarith); linarith
  · have := K2 (by linarith); linarith
  · have := K1 (by linarith); linarith

end Slide

/-! ## One round of four robots in which an end goes inside -/

section Round

variable {m : ℕ} {col : Fin 4 → Fin m} {o : ℝ} {e f j k : Fin 4} {χ : Choice} {σ : RoundSchedule (Fin 4)} {c : ℕ → Config 4} {t T r : ℕ}

theorem fiveInsideLosses_fourth : ∀ e f j : Fin 4, f ≠ e → j ≠ e → j ≠ f → ∃ k, k ≠ e ∧ k ≠ f ∧ j ≠ k := by decide

/-- A robot on the heir place is on the semicircle over the ends, in the half of `e`. -/
theorem fiveInsideLosses_heir (hm : 0 < m) {p : Config 4} (H : Pair o p e f) (h : FivePairRoundsHeir m o p e f j) :
    Rim (p e) (p f) (p j) ∧ o * p e 0 + o * p f 0 < 2 * (o * p j 0) := by
  obtain ⟨h1, h2⟩ := h
  have eW : fiveFarWidth o p e f = o * p e 0 - o * p f 0 := rfl
  have := mul_pos (fiveFarWidth_pos H) (fiveNextPair_cos hm).1
  refine ⟨?_, by linarith⟩
  rw [fiveLoudLosses_rim_sign H.ho, h2, h1, eW]
  linear_combination (o * p e 0 - o * p f 0) ^ 2 / 4 * Real.sin_sq_add_cos_sq (brk m)

/-- In the end phase no end moves. -/
theorem fiveInsideLosses_phase (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (hD : FiveLoudLossesDive col (c r)) : c (r + 1) e = c r e := by
  obtain ⟨R, a, b, F, I⟩ := hD
  obtain ⟨hE, -⟩ := fiveLoudLosses_diam H I.diam
  obtain ⟨s, hs, es⟩ := hr.step r
  rw [es, phase_step5 χ F I (σ r) hs, I.step_eq F (σ r) hs]
  refine ite_eq_right fun h => ?_
  obtain ⟨h1, h2⟩ := mem_body.1 h.2.1
  rcases hE with ⟨h, -⟩ | ⟨-, h⟩
  exacts [h1 h.symm, h2 h.symm]

/-- What `fiveInsideLosses_place` says in a run. -/
theorem fiveInsideLosses_lands (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0) :
    Rim (c r e) (c r f) (c (r + 1) e) ∧ o * c r e 0 + o * c r f 0 ≤ 2 * (o * c (r + 1) e 0) ∧ c (r + 1) e 1 < c r e 1 ∧
      ∀ l, l ≠ e → l ≠ f → SeesOpaque (c r) e l → Rim (c r e) (c r f) (c r l) := by
  obtain ⟨s, hs, es⟩ := hr.step r
  rw [es] at he ⊢
  exact fiveInsideLosses_place (hr.inj r) H hs he

/-- **If all four robots are on the semicircle and an end goes inside, the round is no loss that is not wild**: all places after it are on this semicircle. -/
theorem fiveInsideLosses_all_rim (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (hR : ∀ i, i ≠ e → i ≠ f → Rim (c r e) (c r f) (c r i)) (hW : ¬ FiveMixedRoundsWild c r) (hL : FiveMixedRoundsLoss c r) : False := by
  have hD : ¬ FiveLoudLossesDive col (c r) := fun h => by rw [fiveInsideLosses_phase hr H h] at he; exact lt_irrefl _ he
  have rf : Rim (c r e) (c r f) (c r f) := by unfold Rim; rw [H.lev]; ring
  have key : ∀ i, Rim (c r e) (c r f) (c (r + 1) i) := by
    intro i
    by_cases ie : i = e
    · rw [ie]; exact (fiveInsideLosses_lands hr H he).1
    by_cases if' : i = f
    · rw [if']
      by_cases hf : o * c (r + 1) f 0 ≤ o * c r f 0
      · rcases fiveBills_end hχ hr (FiveMirror.Pair.swap H) (by linarith) with h | ⟨-, -, l, l1, l2, l3⟩
        · rw [h]; exact rf
        · exact absurd (le_of_eq (fiveLossKinds_rim H.lev.symm (hR l l2 l1))) l3
      · exact fiveLossKinds_rim H.lev (fiveInsideLosses_lands hr (FiveMirror.Pair.swap H) (by linarith [not_le.1 hf])).1
    · obtain ⟨l, l1, l2, l3⟩ := fiveInsideLosses_fourth e f i H.ne ie if'
      rcases fiveLoudLosses_step hχ hr H ie if' l1 l2 l3 with K | ⟨-, K | K | K⟩
      · rw [K]; exact hR i ie if'
      · exact absurd K hD
      · exact K.2.2
      · rcases K.2.2.2 with K | K
        · exact absurd (hR i ie if') K.1
        · exact K.1
  obtain ⟨a, b, hab, -, -, -, -, ⟨w, wa, wb, hw, hl⟩, -, -⟩ := fiveSideRounds_loss hχ hr H hW hL
  rw [← hw] at hl
  have I := hr.inj (r + 1)
  exact fiveInsideLosses_circle (key a) (key b) (key w) (I.ne hab) (I.ne wa.symm) (I.ne wb.symm) hl

/-- **The only loss, not wild, in a round in which an end goes inside**, with four robots.  The end `e` goes inside, onto the semicircle; `j` is on its heir place; `k` is
behind `j`, as seen from `e`; the other end `f` goes out by at least three times the distance of the ends; `j` and `k` rest, and `k` is on the line through the new places of the ends, between the
columns of the new place of `e` and of `j`. -/
structure FiveInsideLossesCross (m : ℕ) (o : ℝ) (c : ℕ → Config 4) (e f j k : Fin 4) (r : ℕ) : Prop where
  je : j ≠ e
  jf : j ≠ f
  ke : k ≠ e
  kf : k ≠ f
  jk : j ≠ k
  heir : FivePairRoundsHeir m o (c r) e f j
  behind : FiveLonelyMid (c r e) (c r k) (c r j)
  inside : o * c (r + 1) e 0 < o * c r e 0
  rim : Rim (c r e) (c r f) (c (r + 1) e)
  out : 3 * fiveFarWidth o (c r) e f ≤ o * c r f 0 - o * c (r + 1) f 0
  restj : c (r + 1) j = c r j
  restk : c (r + 1) k = c r k
  line : turn (c (r + 1) e) (c (r + 1) f) (c r k) = 0
  left : o * c (r + 1) e 0 < o * c r k 0
  right : o * c r k 0 < o * c r j 0

/-- The state of the round, if an end `e` goes inside and not all are on the semicircle: `j` is on the heir place and hides the robot `k`, which is outside the disc and rests. -/
structure FiveInsideLossesHidden (m : ℕ) (o : ℝ) (c : ℕ → Config 4) (e f j k : Fin 4) (r : ℕ) : Prop where
  je : j ≠ e
  jf : j ≠ f
  ke : k ≠ e
  kf : k ≠ f
  jk : j ≠ k
  heir : FivePairRoundsHeir m o (c r) e f j
  behind : FiveLonelyMid (c r e) (c r k) (c r j)
  deep : o * c (r + 1) e 0 < o * c r j 0
  away : ¬ Cap (c r e) (c r f) (c r k)
  rest : c (r + 1) k = c r k

/-- `k` is on the ray from `e` through `j`, further away. -/
theorem fiveInsideLosses_scale (o : ℝ) {p : Config 4} (h : FiveLonelyMid (p e) (p k) (p j)) : ∃ s, 1 < s ∧
    s * (o * p e 0 - o * p j 0) = o * p e 0 - o * p k 0 ∧ s * (p e 1 - p j 1) = p e 1 - p k 1 := by
  obtain ⟨b, b0, b1, hb0, hb1⟩ := h
  refine ⟨b⁻¹, (one_lt_inv₀ b0).2 b1, ?_, ?_⟩
  · rw [hb0]; field_simp; ring
  · rw [hb1]; field_simp; ring

/-- **If an end goes inside and the round is a loss that is not wild, the fourth robot is hidden behind the heir.** -/
theorem fiveInsideLosses_hidden (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (hW : ¬ FiveMixedRoundsWild c r) (hL : FiveMixedRoundsLoss c r) : ∃ j k, FiveInsideLossesHidden m o c e f j k r := by
  obtain ⟨Re, half, low, vis⟩ := fiveInsideLosses_lands hr H he
  obtain ⟨j, je, jf, sj, hj, ej⟩ : ∃ j, j ≠ e ∧ j ≠ f ∧ SeesOpaque (c r) e j ∧ FivePairRoundsHeir m o (c r) e f j ∧ o * c (r + 1) e 0 < o * c r j 0 := by
    obtain ⟨s, hs, es⟩ := hr.step r
    obtain ⟨j, h⟩ := fivePairRounds_heirs (hr.inj r) H hs (by rw [← es]; exact he)
    rw [← es] at h; exact ⟨j, h⟩
  obtain ⟨k, ke, kf, hjk⟩ := fiveInsideLosses_fourth e f j H.ne je jf
  have all := fiveLossKinds_all H.ne.symm je jf ke kf hjk
  obtain ⟨Rj, mj⟩ := fiveInsideLosses_heir (Fin.pos (col e)) H hj
  -- `k` is hidden, for else all four are on the semicircle
  have nk : ¬ Rim (c r e) (c r f) (c r k) := fun h => fiveInsideLosses_all_rim hχ hr H he (fun i i1 i2 => by
    rcases all i with h' | h' | h' | h'
    exacts [absurd h' i1, absurd h' i2, h' ▸ Rj, h' ▸ h]) hW hL
  have hid : FiveLonelyMid (c r e) (c r k) (c r j) := by
    by_contra hno
    refine nk (vis k ke kf (fiveLonely_sees.2 fun l l1 l2 hl => ?_))
    rcases all l with h | h | h | h
    · exact l1 h
    · rw [h] at hl
      obtain ⟨b, b0, b1, -, hb⟩ := hl
      rw [H.lev] at hb
      nlinarith [H.low k ke kf]
    · rw [h] at hl; exact hno hl
    · exact l2 h
  obtain ⟨b, b0, b1, hb0, hb1⟩ := id hid
  have hWd := fiveFarWidth_pos H
  have eW : fiveFarWidth o (c r) e f = o * c r e 0 - o * c r f 0 := rfl
  have sk := H.strict ke kf
  have sj' := H.strict je jf
  have lk := H.low k ke kf
  have lj := H.low j je jf
  have Rj' := (fiveLoudLosses_rim_sign H.ho _ _ _).1 Rj
  have Re' := (fiveLoudLosses_rim_sign H.ho _ _ _).1 Re
  have ja : o * c r e 0 - o * c r j 0 = b * (o * c r e 0 - o * c r k 0) := by linear_combination (-o) * hb0
  have jh : c r e 1 - c r j 1 = b * (c r e 1 - c r k 1) := by linear_combination (-1) * hb1
  have ck : ¬ Cap (c r e) (c r f) (c r k) := by
    rw [cap_sign H.ho]
    have := fiveInsideLosses_beyond (W := fiveFarWidth o (c r) e f) (a := o * c r e 0 - o * c r k 0) (h := c r e 1 - c r k 1) (t := b) hWd b0 b1
      (by linarith) (by rw [← ja, ← jh, eW]; linarith)
    rw [eW] at this
    intro h; linarith
  have rk : c (r + 1) k = c r k := by
    rcases fiveLoudLosses_step hχ hr H ke kf je jf hjk.symm with h | h
    exacts [h, absurd h.1 ck]
  exact ⟨j, k, je, jf, ke, kf, hjk, hj, hid, ej, ck, rk⟩

/-- The other end does not go inside while `k` is outside: it sees `k`. -/
theorem fiveInsideLosses_other (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (G : FiveInsideLossesHidden m o c e f j k r)
    (my : c (r + 1) f ≠ c r f) : 3 * fiveFarWidth o (c r) e f ≤ o * c r f 0 - o * c (r + 1) f 0 ∧ c (r + 1) f 1 = c r e 1 := by
  obtain ⟨je, jf, ke, kf, hjk, -, hid, -, ck, -⟩ := G
  have all := fiveLossKinds_all H.ne.symm je jf ke kf hjk
  have nk : ¬ Rim (c r e) (c r f) (c r k) := fun h => ck (le_of_eq h)
  have lk := H.low k ke kf
  have hlt := H.lt
  obtain ⟨b, b0, b1, hb0, hb1⟩ := hid
  by_cases hf : o * c (r + 1) f 0 ≤ o * c r f 0
  · rcases fiveBills_end hχ hr (FiveMirror.Pair.swap H) (by linarith) with h | ⟨h1, h2, -⟩
    · exact absurd h my
    · rw [fiveBills_width_swap] at h2
      exact ⟨by linarith, h1.trans H.lev⟩
  · refine absurd (fiveLossKinds_rim H.lev ((fiveInsideLosses_lands hr (FiveMirror.Pair.swap H) (by linarith [not_le.1 hf])).2.2.2 k kf ke ?_)) nk
    refine fiveLonely_sees.2 fun l l1 l2 hl => ?_
    obtain ⟨b', b0', b1', h0', h1'⟩ := hl
    rcases all l with h | h | h | h
    · rw [h, H.lev] at h1'; nlinarith
    · exact l1 h
    · rw [h] at h0' h1'
      rw [H.lev] at h1'
      have e3 : (b - b') * (c r e 1 - c r k 1) = 0 := by linear_combination hb1 - h1'
      rcases mul_eq_zero.1 e3 with h | h
      · have e4 : (1 - b) * (o * c r e 0 - o * c r f 0) = 0 := by
          rw [show b' = b by linarith] at h0'; linear_combination o * h0' - o * hb0
        rcases mul_eq_zero.1 e4 with h | h <;> linarith
      · linarith
    · exact l2 h

/-- **The second mover is the other end**: the round is `FiveInsideLossesCross`. -/
theorem fiveInsideLosses_ends (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (G : FiveInsideLossesHidden m o c e f j k r) (my : c (r + 1) f ≠ c r f) (rj : c (r + 1) j = c r j) {w : Fin 4} (we : w ≠ e) (wy : w ≠ f)
    (hl : turn (c (r + 1) e) (c (r + 1) f) (c r w) = 0) : FiveInsideLossesCross m o c e f j k r := by
  have hf := fiveInsideLosses_other hχ hr H G my
  obtain ⟨je, jf, ke, kf, hjk, hj, hid, ej, ck, rk⟩ := G
  obtain ⟨Re, half, low, -⟩ := fiveInsideLosses_lands hr H he
  have all := fiveLossKinds_all H.ne.symm je jf ke kf hjk
  obtain ⟨Rj, mj⟩ := fiveInsideLosses_heir (Fin.pos (col e)) H hj
  obtain ⟨s, s1, ka, kh⟩ := fiveInsideLosses_scale o hid
  have hWd := fiveFarWidth_pos H
  have eW : fiveFarWidth o (c r) e f = o * c r e 0 - o * c r f 0 := rfl
  have sk := H.strict ke kf
  have sj' := H.strict je jf
  have lk := H.low k ke kf
  have lj := H.low j je jf
  have Rj' := (fiveLoudLosses_rim_sign H.ho _ _ _).1 Rj
  have Re' := (fiveLoudLosses_rim_sign H.ho _ _ _).1 Re
  have T := fiveLoudLosses_turn_sign (o := o) (fiveLoudLosses_turn_swap hl)
  rw [hf.2] at T
  have go : ∀ s, 1 ≤ s → s * (o * c r e 0 - o * c r j 0) = o * c r e 0 - o * c r w 0 → s * (c r e 1 - c r j 1) = c r e 1 - c r w 1 →
      1 < s ∧ o * c (r + 1) e 0 < o * c r w 0 := fun s h1 h2 h3 => by
    have := fiveInsideLosses_between (W := fiveFarWidth o (c r) e f) (a := o * c r e 0 - o * c r j 0) (h := c r e 1 - c r j 1)
      (b := o * c r e 0 - o * c (r + 1) e 0) (g := c r e 1 - c (r + 1) e 1) (F := o * c r e 0 - o * c (r + 1) f 0) (s := s) (by linarith) (by linarith)
      (by rw [eW]; linarith) (by linarith) (by linarith) (by rw [eW]; linarith) (by rw [eW]; linarith) (by linarith [hf.1]) h1
      (by rw [h2, h3]; linarith)
    rw [h2] at this
    exact ⟨this.1, by linarith [this.2]⟩
  rcases all w with h | h | h | h
  · exact absurd h we
  · exact absurd h wy
  · subst h
    exact absurd (go 1 le_rfl (one_mul _) (one_mul _)).1 (lt_irrefl _)
  · subst h
    refine ⟨je, jf, ke, kf, hjk, hj, hid, he, Re, hf.1, rj, rk, hl, (go _ s1.le ka kh).2, ?_⟩
    nlinarith

/-- **The second mover is not the heir**: it slides outwards, and `k` is on no line through its new place and the new place of `e`. -/
theorem fiveInsideLosses_moves (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (G : FiveInsideLossesHidden m o c e f j k r) (my : c (r + 1) j ≠ c r j) (rf : c (r + 1) f = c r f) {w : Fin 4} (we : w ≠ e) (wy : w ≠ j)
    (hl : turn (c (r + 1) e) (c (r + 1) j) (c r w) = 0) : False := by
  obtain ⟨je, jf, ke, kf, hjk, hj, hid, ej, ck, rk⟩ := G
  obtain ⟨Re, half, low, -⟩ := fiveInsideLosses_lands hr H he
  have all := fiveLossKinds_all H.ne.symm je jf ke kf hjk
  obtain ⟨Rj, mj⟩ := fiveInsideLosses_heir (Fin.pos (col e)) H hj
  obtain ⟨s, s1, ka, kh⟩ := fiveInsideLosses_scale o hid
  have hWd := fiveFarWidth_pos H
  have eW : fiveFarWidth o (c r) e f = o * c r e 0 - o * c r f 0 := rfl
  have sk := H.strict ke kf
  have sj' := H.strict je jf
  have lk := H.low k ke kf
  have lj := H.low j je jf
  have Rj' := (fiveLoudLosses_rim_sign H.ho _ _ _).1 Rj
  have Re' := (fiveLoudLosses_rim_sign H.ho _ _ _).1 Re
  have me : c (r + 1) e ≠ c r e := fun h => by rw [h] at he; exact lt_irrefl _ he
  have nk : ¬ Rim (c r e) (c r f) (c r k) := fun h => ck (le_of_eq h)
  have I := hr.inj (r + 1)
  have rfl' : Rim (c r e) (c r f) (c r f) := by unfold Rim; rw [H.lev]; ring
  have out : o * c r j 0 < o * c (r + 1) j 0 := by
    obtain ⟨s, hs, es⟩ := hr.step r
    rw [es] at my ⊢
    exact (fiveInsideLosses_out hχ (hr.inj r) H je jf ke kf hjk all hs Rj ck mj).resolve_left my
  have S : FiveLoudLossesShort χ col (c r) e f j k (c (r + 1) j) := by
    rcases fiveLoudLosses_step hχ hr H je jf ke kf hjk with K | ⟨-, K | K | K⟩
    · exact absurd K my
    · exact absurd (fiveInsideLosses_phase hr H K) me
    · exact absurd K.2.1 nk
    · exact K
  have Ry : Rim (c r e) (c r f) (c (r + 1) j) := by
    rcases S.2.2.2 with K | K
    exacts [absurd Rj K.1, K.1]
  have near := S.1 e (fiveLoudLosses_ne H je jf).1
  have near' : o * c (r + 1) j 0 < o * c r e 0 := by
    have e1 : |c r e 0 - c r j 0| = o * c r e 0 - o * c r j 0 := by
      rcases H.ho with h | h <;> rw [h] at sj' ⊢
      · rw [abs_of_pos (by linarith)]; ring
      · rw [abs_of_neg (by linarith)]; ring
    have e2 : o * c (r + 1) j 0 - o * c r j 0 ≤ |c (r + 1) j 0 - c r j 0| := by
      have a1 := le_abs_self (c (r + 1) j 0 - c r j 0)
      have a2 := neg_abs_le (c (r + 1) j 0 - c r j 0)
      rcases H.ho with h | h <;> rw [h] <;> linarith
    rw [e1] at near; linarith
  have ly : c (r + 1) j 1 < c r e 1 := by
    obtain ⟨s, hs, es⟩ := hr.step r
    rw [es]; exact fiveInside_low hχ (hr.inj r) H hs je jf
  have Ry' := (fiveLoudLosses_rim_sign H.ho _ _ _).1 Ry
  rcases all w with h | h | h | h
  · exact absurd h we
  · subst h
    rw [← rf] at hl
    exact absurd hl (fiveInsideLosses_circle Re Ry (by rw [rf]; exact rfl') (I.ne je.symm) (I.ne we.symm) (I.ne wy.symm))
  · exact absurd h wy
  · subst h
    refine absurd ?_ (fiveInsideLosses_chord (W := fiveFarWidth o (c r) e f) (a := o * c r e 0 - o * c r j 0) (h := c r e 1 - c r j 1)
      (a' := o * c r e 0 - o * c (r + 1) j 0) (h' := c r e 1 - c (r + 1) j 1) (b := o * c r e 0 - o * c (r + 1) e 0) (g := c r e 1 - c (r + 1) e 1)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by rw [eW]; linarith) (by rw [eW]; linarith)
      (by rw [eW]; linarith) s1)
    rw [ka, kh]
    unfold turn at hl
    linear_combination (-o) * hl

/-- **Item (1), for the end `e`.** -/
theorem fiveInsideLosses_half (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (hW : ¬ FiveMixedRoundsWild c r) (hL : FiveMixedRoundsLoss c r) : ∃ j k, FiveInsideLossesCross m o c e f j k r := by
  obtain ⟨j, k, G⟩ := fiveInsideLosses_hidden hχ hr H he hW hL
  have all := fiveLossKinds_all H.ne.symm G.je G.jf G.ke G.kf G.jk
  obtain ⟨x, y, hxy, mx, my, rest, -, ⟨w, wx, wy, hw, hl⟩, -, -⟩ := fiveSideRounds_loss hχ hr H hW hL
  have me : c (r + 1) e ≠ c r e := fun h => by rw [h] at he; exact lt_irrefl _ he
  -- the other mover `y`, and the robot `w` on the line of `e` and `y`
  obtain ⟨y, ye, my, rest, w, we, wy, hw, hl⟩ : ∃ y, y ≠ e ∧ c (r + 1) y ≠ c r y ∧ (∀ i, i ≠ e → i ≠ y → c (r + 1) i = c r i) ∧
      ∃ w, w ≠ e ∧ w ≠ y ∧ c (r + 1) w = c r w ∧ turn (c (r + 1) e) (c (r + 1) y) (c r w) = 0 := by
    by_cases h1 : x = e
    · subst h1; exact ⟨y, hxy.symm, my, rest, w, wx, wy, hw, hl⟩
    · by_cases h2 : y = e
      · subst h2; exact ⟨x, h1, mx, fun i a b => rest i b a, w, wy, wx, hw, fiveLoudLosses_turn_swap hl⟩
      · exact absurd (rest e (Ne.symm h1) (Ne.symm h2)) me
  have yk : y ≠ k := fun h => my (by rw [h]; exact G.rest)
  rcases all y with h | h | h | h
  · exact absurd h ye
  · subst h
    exact ⟨j, k, fiveInsideLosses_ends hχ hr H he G my (rest j G.je G.jf) we wy hl⟩
  · subst h
    exact (fiveInsideLosses_moves hχ hr H he G my (rest f H.ne (Ne.symm G.jf)) we wy hl).elim
  · exact absurd h yk

/-- Which end goes inside. -/
theorem fiveInsideLosses_who {p q : Config 4} (H : Pair o p e f) (h : Departure p q) : o * q e 0 < o * p e 0 ∨ -o * q f 0 < -o * p f 0 := by
  obtain ⟨o', e', ho', he', h⟩ := h
  have h3 : o' = o ∨ o' = -o := by rcases H.ho with rfl | rfl <;> rcases ho' with rfl | rfl <;> norm_num
  rcases h3 with rfl | rfl
  · rw [outer_unique he' H.he] at h; exact Or.inl h
  · rw [outer_unique he' H.hf] at h; exact Or.inr h

/-- **The converse**: such a round is a loss, not wild, in which an end goes inside. -/
theorem fiveInsideLosses_back (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (hχ : Chooser χ) (G : FiveInsideLossesCross m o c e f j k r) :
    Departure (c r) (c (r + 1)) ∧ ¬ FiveMixedRoundsWild c r ∧ FiveMixedRoundsLoss c r := by
  obtain ⟨je, jf, ke, kf, hjk, hj, hid, he, Re, hf, rj, rk, hl, l1, l2⟩ := G
  have all := fiveLossKinds_all H.ne.symm je jf ke kf hjk
  have hWd := fiveFarWidth_pos H
  have Rj := (fiveInsideLosses_heir (Fin.pos (col e)) H hj).1
  have half := (fiveInsideLosses_lands hr H he).2.1
  have hlt := H.lt
  have lk := H.low k ke kf
  have rfl' : Rim (c r e) (c r f) (c r f) := by unfold Rim; rw [H.lev]; ring
  have me : c (r + 1) e ≠ c r e := fun h => by rw [h] at he; exact lt_irrefl _ he
  have mf : c (r + 1) f ≠ c r f := fun h => by rw [h] at hf; linarith
  have lf : c (r + 1) f 1 = c r f 1 := by
    rcases fiveBills_end hχ hr (FiveMirror.Pair.swap H) (by linarith) with h | ⟨h, -⟩
    exacts [absurd h mf, h]
  have rest : ∀ i, i ≠ e → i ≠ f → c (r + 1) i = c r i := fun i i1 i2 => by
    rcases all i with h | h | h | h
    exacts [absurd h i1, absurd h i2, h ▸ rj, h ▸ rk]
  have ne1 : c r f ≠ c (r + 1) e := fun h => by rw [← h] at half; linarith
  have ne2 : c r j ≠ c (r + 1) e := fun h => by rw [h] at l2; linarith
  have E := fiveInsideLosses_circle rfl' Rj Re ((hr.inj r).ne (Ne.symm jf)) ne1 ne2
  refine ⟨⟨o, e, H.ho, H.he, he⟩, fun h => h.2 ⟨e, f, H.ne.symm, rest, me, mf, ?_, ?_⟩, e, f, H.ne.symm, me, mf, ⟨H.sees, Or.inl fun w w1 w2 _ h => ?_⟩,
    k, ke, kf, by rw [rk]; exact hl⟩
  · -- the end `e` sees only `f` and `j`
    intro x hx y hy hxy
    rw [fiveLonely_mem_view] at hx hy
    have V : ∀ x, x ≠ e → SeesOpaque (c r) e x → x = f ∨ x = j := fun x x1 x2 => by
      rcases all x with h | h | h | h
      · exact absurd h x1
      · exact Or.inl h
      · exact Or.inr h
      · rw [h] at x2; exact absurd hid (fiveLonely_sees.1 x2 j je hjk)
    rcases V x hx.1 hx.2 with rfl | rfl <;> rcases V y hy.1 hy.2 with rfl | rfl
    · exact absurd rfl hxy
    · exact E
    · intro h; exact E (fiveLoudLosses_turn_swap h)
    · exact absurd rfl hxy
  · -- all others are on one line, and `f` stays on the level of `e`
    intro x hx y hy hxy
    rw [fiveLonely_mem_view] at hx hy
    obtain ⟨b, b0, b1, h0, h1⟩ := hid
    have P : ∀ x, x ≠ f → ∃ u, c r x 0 = c r e 0 + u * (c r k 0 - c r e 0) ∧ c r x 1 = c r e 1 + u * (c r k 1 - c r e 1) := fun x x1 => by
      rcases all x with h | h | h | h
      · exact ⟨0, by rw [h]; ring, by rw [h]; ring⟩
      · exact absurd h x1
      · exact ⟨b, by rw [h]; exact h0, by rw [h]; exact h1⟩
      · exact ⟨1, by rw [h]; ring, by rw [h]; ring⟩
    obtain ⟨u, u0, u1⟩ := P x hx.1
    obtain ⟨v, v0, v1⟩ := P y hy.1
    have uv : u ≠ v := fun h => hxy (hr.inj r (P_ext (by rw [u0, v0, h]) (by rw [u1, v1, h])))
    intro h
    unfold turn at h
    rw [lf, H.lev, u0, u1, v0, v1] at h
    have : (v - u) * ((c r k 1 - c r e 1) * (c r e 0 - c (r + 1) f 0)) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h | h
    · exact uv (by linarith)
    · rcases mul_eq_zero.1 h with h | h
      · linarith
      · have : o * c r e 0 = o * c (r + 1) f 0 := by rw [show c r e 0 = c (r + 1) f 0 by linarith]
        linarith
  · unfold turn at h
    rw [H.lev, sub_self, zero_mul, sub_zero] at h
    rcases mul_eq_zero.1 h with h | h
    · exact fiveLoudLosses_ends H (by linarith)
    · linarith [H.low w w1 w2]

/-- **Item (1): the loss rounds, not wild, in which an end goes inside**, for four robots with level ends above all others and every choice: exactly the rounds
`FiveInsideLossesCross`, for one end or the other.  So the other mover is always the other end, and it goes out. -/
theorem fiveInsideLosses_iff (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) :
    (Departure (c r) (c (r + 1)) ∧ ¬ FiveMixedRoundsWild c r ∧ FiveMixedRoundsLoss c r) ↔
      ∃ j k, FiveInsideLossesCross m o c e f j k r ∨ FiveInsideLossesCross m (-o) c f e j k r := by
  constructor
  · rintro ⟨hD, hW, hL⟩
    rcases fiveInsideLosses_who H hD with h | h
    · obtain ⟨j, k, G⟩ := fiveInsideLosses_half hχ hr H h hW hL
      exact ⟨j, k, Or.inl G⟩
    · obtain ⟨j, k, G⟩ := fiveInsideLosses_half hχ hr (FiveMirror.Pair.swap H) h hW hL
      exact ⟨j, k, Or.inr G⟩
  · rintro ⟨j, k, G | G⟩
    · exact fiveInsideLosses_back hr H hχ G
    · exact fiveInsideLosses_back hr (FiveMirror.Pair.swap H) hχ G

end Round

/-! ## Series of rounds -/

section Series

variable {m : ℕ} {col : Fin 4 → Fin m} {o : ℝ} {e f j k : Fin 4} {χ : Choice} {σ : RoundSchedule (Fin 4)} {c : ℕ → Config 4} {t T r v : ℕ}

/-- A loss round that is not wild. -/
def FiveInsideLossesCalm (c : ℕ → Config 4) (r : ℕ) : Prop := ¬ FiveMixedRoundsWild c r ∧ FiveMixedRoundsLoss c r

theorem fiveInsideLosses_split (A : ℕ → Prop) (t u T : ℕ) : fiveMixedRoundsCount A t T ≤ fiveMixedRoundsCount A t u + fiveMixedRoundsCount A u T := by
  unfold fiveMixedRoundsCount
  refine (Finset.card_le_card fun r hr => ?_).trans (Finset.card_union_le _ _)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hr
  obtain ⟨h3, h4⟩ := Finset.mem_Ico.1 h1
  rcases Nat.lt_or_ge r u with h | h
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h3, h⟩, h2⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h, h4⟩, h2⟩)

/-- **While `f` is alone on top, a loss needs a robot that is no end**: `f` rests, so the end of the other side is the only end that moves. -/
theorem fiveInsideLosses_busy (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o (c r) f) (hL : FiveMixedRoundsLoss c r) :
    FiveInsideBusy c r := by
  obtain ⟨a, b, hab, ma, mb, -⟩ := hL
  obtain ⟨s, hs, es⟩ := hr.step r
  obtain ⟨j0, hj0, -⟩ := hr.twice f
  have rf : c (r + 1) f = c r f := by rw [es]; exact fivePairRounds_stay (hr.inj r) ho H hs hj0
  by_contra hB
  have E : ∀ x, c (r + 1) x ≠ c r x → Outer o (c r) x := fun x hx => by
    by_contra h1
    have h2 : ¬ Outer (-o) (c r) x := fun h2 => hx (by rw [outer_unique h2 (fivePairRounds_outer H)]; exact rf)
    refine hB ⟨x, ?_, ?_, hx⟩ <;> rcases ho with rfl | rfl
    · exact h1
    · rwa [neg_neg] at h2
    · exact h2
    · exact h1
  exact hab (outer_unique (E a ma) (E b mb))

/-- From an end that went inside until the next pair: at most ten losses, wild ones included. -/
theorem fiveInsideLosses_gap (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (hf : o * c (r + 1) f 0 ≤ o * c r f 0) : ∃ v e', r + 1 < v ∧ Pair o (c v) e' f ∧ ∀ T, T ≤ v → fiveMixedRoundsCount (FiveMixedRoundsLoss c) (r + 1) T ≤ 10 := by
  obtain ⟨A, B, δ, -, hB, hδ, hS⟩ := fiveAfterBoth_some H
  obtain ⟨v, e', h1, h2⟩ := FiveCircleMoves.fiveCircleMoves_pair hχ hr le_rfl H he hf hB hδ hS
  have key : ∀ k, r + 1 ≤ k → k < v → FivePairRoundsTop o (c k) f := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => fivePairRounds_start hχ hr H he hf hB hδ hS
    | succ k hk ih => exact fun h => fivePairRounds_next hχ hr H.ho (ih (by omega)) (h1.alone (k + 1) (by omega) h).2
  refine ⟨v, e', h1.late, h1.pair, fun T hT => le_trans (Finset.card_le_card fun k hk => ?_) h2⟩
  obtain ⟨a, b⟩ := Finset.mem_filter.1 hk
  obtain ⟨a1, a2⟩ := Finset.mem_Ico.1 a
  exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, fiveInsideLosses_busy hr H.ho (key k a1 (by omega)) b⟩

/-- While no end goes inside the pair stays, and at most two losses are not wild. -/
theorem fiveInsideLosses_quiet (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c t) e f) (hD : ∀ r, t ≤ r → r < T → ¬ Departure (c r) (c (r + 1))) :
    (∀ r, t ≤ r → r ≤ T → Pair o (c r) e f) ∧ fiveMixedRoundsCount (FiveInsideLossesCalm c) t T ≤ 2 := by
  have st : ∀ r, Pair o (c r) e f → ¬ Departure (c r) (c (r + 1)) → o * c r e 0 ≤ o * c (r + 1) e 0 ∧ o * c (r + 1) f 0 ≤ o * c r f 0 := fun r K hd =>
    ⟨not_lt.1 fun h => hd ⟨o, e, K.ho, K.he, h⟩, by
      by_contra h; exact hd ⟨-o, f, fiveInside_neg K.ho, K.hf, by linarith [not_le.1 h]⟩⟩
  have P : ∀ r, t ≤ r → r ≤ T → Pair o (c r) e f := fun r h => by
    induction r, h using Nat.le_induction with
    | base => exact fun _ => H
    | succ r h ih =>
      intro h'
      have K := ih (by omega)
      have := st r K (hD r h (by omega))
      exact (fiveInside_pair hχ hr K this.1 this.2).1
  refine ⟨P, (fiveLoudLosses_count hχ hr H (fun r a b => (st r (P r a b.le) (hD r a b)).1) fun r a b => (st r (P r a b.le) (hD r a b)).2).trans ?_⟩
  split_ifs <;> omega

/-- **Item (2): the losses that are not wild, with the number of rounds in which an end goes inside.**  Four robots, every choice, from level ends above all others on; a
hypothesis is that from level ends never both ends go inside in one round. -/
theorem fiveInsideLosses_count (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c t) e f)
    (hB : ∀ r, t ≤ r → r < T → ∀ o e f, Pair o (c r) e f → o * c (r + 1) e 0 < o * c r e 0 → o * c (r + 1) f 0 ≤ o * c r f 0) :
    fiveMixedRoundsCount (FiveInsideLossesCalm c) t T ≤ 2 + 13 * (departures c t T).card := by
  obtain ⟨N, hN⟩ : ∃ N, T - t ≤ N := ⟨_, le_rfl⟩
  induction N using Nat.strong_induction_on generalizing t o e f with
  | _ N ih =>
  by_cases hex : ∃ r, t ≤ r ∧ r < T ∧ Departure (c r) (c (r + 1))
  swap
  · have := (fiveInsideLosses_quiet (T := T) hχ hr H fun r a b h => hex ⟨r, a, b, h⟩).2
    omega
  -- the first round in which an end goes inside
  obtain ⟨r1, r2, r3⟩ := Nat.find_spec hex
  have hmin : ∀ r, t ≤ r → r < Nat.find hex → ¬ Departure (c r) (c (r + 1)) := fun r h1 h2 h3 => Nat.find_min hex h2 ⟨h1, by omega, h3⟩
  generalize Nat.find hex = r at r1 r2 r3 hmin
  obtain ⟨P, C1⟩ := fiveInsideLosses_quiet hχ hr H hmin
  have K := P r r1 le_rfl
  obtain ⟨v, o', e', f', v1, K', C3⟩ : ∃ v o' e' f', r + 1 < v ∧ Pair o' (c v) e' f' ∧
      ∀ T, T ≤ v → fiveMixedRoundsCount (FiveMixedRoundsLoss c) (r + 1) T ≤ 10 := by
    rcases fiveInsideLosses_who K r3 with h | h
    · obtain ⟨v, e', a, b, d⟩ := fiveInsideLosses_gap hχ hr K h (hB r r1 r2 _ _ _ K h)
      exact ⟨v, _, _, _, a, b, d⟩
    · obtain ⟨v, e', a, b, d⟩ := fiveInsideLosses_gap hχ hr (FiveMirror.Pair.swap K) h (hB r r1 r2 _ _ _ (FiveMirror.Pair.swap K) h)
      exact ⟨v, _, _, _, a, b, d⟩
  have C2 : fiveMixedRoundsCount (FiveInsideLossesCalm c) r (r + 1) ≤ 1 := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]; omega
  have C3' : ∀ T, T ≤ v → fiveMixedRoundsCount (FiveInsideLossesCalm c) (r + 1) T ≤ 10 := fun T hT =>
    (Finset.card_le_card fun k hk => by
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hk
      exact Finset.mem_filter.2 ⟨a, b.2⟩).trans (C3 T hT)
  have s1 := fiveInsideLosses_split (FiveInsideLossesCalm c) t r T
  have s2 := fiveInsideLosses_split (FiveInsideLossesCalm c) r (r + 1) T
  have mr : r ∈ departures c t T := Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨r1, r2⟩, r3⟩
  rcases Nat.lt_or_ge v T with h | h
  · have s3 := fiveInsideLosses_split (FiveInsideLossesCalm c) (r + 1) v T
    have C4 := ih (T - v) (by omega) K' (fun r a b => hB r (by omega) b) le_rfl
    have hD : (departures c v T).card + 1 ≤ (departures c t T).card := by
      have hn : r ∉ departures c v T := fun h => by
        have := (Finset.mem_Ico.1 (Finset.mem_filter.1 h).1).1; omega
      rw [← Finset.card_insert_of_notMem hn]
      refine Finset.card_le_card fun x hx => ?_
      rcases Finset.mem_insert.1 hx with h | h
      · rw [h]; exact mr
      · obtain ⟨a, b⟩ := Finset.mem_filter.1 h
        obtain ⟨a1, a2⟩ := Finset.mem_Ico.1 a
        exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, a2⟩, b⟩
    have := C3' v le_rfl
    omega
  · have := C3' T h
    have : 0 < (departures c t T).card := Finset.card_pos.2 ⟨r, mr⟩
    omega

/-- **Item (2) for all losses**: `fiveLoudLosses_all` without the hypothesis that no end goes inside. -/
theorem fiveInsideLosses_all (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c t) e f)
    (hB : ∀ r, t ≤ r → r < T → ∀ o e f, Pair o (c r) e f → o * c (r + 1) e 0 < o * c r e 0 → o * c (r + 1) f 0 ≤ o * c r f 0) :
    fiveMixedRoundsCount (FiveMixedRoundsLoss c) t T ≤ fiveMixedRoundsCount (FiveMixedRoundsWild c) t T + 2 + 13 * (departures c t T).card := by
  rw [Nat.add_assoc]
  refine (fiveMixedRounds_count_or (B := FiveMixedRoundsWild c) (C := FiveInsideLossesCalm c) fun r h => ?_).trans
    (Nat.add_le_add_left (fiveInsideLosses_count hχ hr H hB) _)
  by_cases h' : FiveMixedRoundsWild c r
  exacts [Or.inl h', Or.inr ⟨h', h⟩]

end Series

/-! ## Such a round occurs -/

section Example

open FourRise (brk_two)

variable {χ : Choice}

theorem fiveInsideLosses_cos : 0 < Real.cos (brk 2) ∧ Real.cos (brk 2) < 1 / 2 ∧ 4 / 5 < Real.sin (brk 2) ∧ Real.cos (brk 2) ^ 2 + Real.sin (brk 2) ^ 2 = 1 := by
  obtain ⟨h1, h2, h3⟩ := brk_two
  have hp := Real.pi_pos
  have h4 : Real.cos (brk 2) < 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity) ?_ ?_ <;> unfold brk <;> push_cast <;> linarith
  exact ⟨h1, h4, by nlinarith, h3⟩

/-- **The start of the example**: two level ends, a robot on the heir place of the left end, and one behind it, as seen from this end, at `s` times the distance. -/
def fiveInsideLossesStart (s : ℝ) : Config 4 :=
  ![!₂[-1, 0], !₂[1, 0], !₂[-Real.cos (brk 2), -Real.sin (brk 2)], !₂[-1 + s * (1 - Real.cos (brk 2)), -(s * Real.sin (brk 2))]]

/-- The colours of the example. -/
def fiveInsideLossesCol : Fin 4 → Fin 2 := ![0, 0, 1, 1]

variable {s : ℝ}

theorem fiveInsideLosses_four (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp

theorem fiveInsideLosses_places (s : ℝ) : (fiveInsideLossesStart s 0 0 = -1 ∧ fiveInsideLossesStart s 0 1 = 0) ∧
    (fiveInsideLossesStart s 1 0 = 1 ∧ fiveInsideLossesStart s 1 1 = 0) ∧
    (fiveInsideLossesStart s 2 0 = -Real.cos (brk 2) ∧ fiveInsideLossesStart s 2 1 = -Real.sin (brk 2)) ∧
    (fiveInsideLossesStart s 3 0 = -1 + s * (1 - Real.cos (brk 2)) ∧ fiveInsideLossesStart s 3 1 = -(s * Real.sin (brk 2))) := by
  simp [fiveInsideLossesStart]

theorem fiveInsideLosses_pair (h1 : 1 < s) (h2 : s ≤ 2) : Pair (-1) (fiveInsideLossesStart s) 0 1 := by
  obtain ⟨c0, c1, s1, -⟩ := fiveInsideLosses_cos
  obtain ⟨q0, q1, q2, q3⟩ := fiveInsideLosses_places s
  have k1 : 0 < s * (1 - Real.cos (brk 2)) := mul_pos (by linarith) (by linarith)
  have k2 : s * (1 - Real.cos (brk 2)) < 2 := by nlinarith
  have k3 : 0 < s * Real.sin (brk 2) := mul_pos (by linarith) (by linarith)
  refine ⟨Or.inr rfl, fun j hj => Or.inl ?_, fun j hj => Or.inl ?_, by rw [q0.1, q1.1]; norm_num, by rw [q0.2, q1.2], fun j j0 j1 => ?_⟩
  · rcases fiveInsideLosses_four j with rfl | rfl | rfl | rfl
    · exact absurd rfl hj
    · rw [q0.1, q1.1]; norm_num
    · rw [q2.1, q0.1]; linarith
    · rw [q3.1, q0.1]; linarith
  · rcases fiveInsideLosses_four j with rfl | rfl | rfl | rfl
    · rw [q0.1, q1.1]; norm_num
    · exact absurd rfl hj
    · rw [q2.1, q1.1]; linarith
    · rw [q3.1, q1.1]; linarith
  · rcases fiveInsideLosses_four j with rfl | rfl | rfl | rfl
    · exact absurd rfl j0
    · exact absurd rfl j1
    · rw [q2.2, q0.2]; linarith
    · rw [q3.2, q0.2]; linarith

theorem fiveInsideLosses_inj (h1 : 1 < s) (h2 : s ≤ 2) : Function.Injective (fiveInsideLossesStart s) := by
  have H := fiveInsideLosses_pair h1 h2
  obtain ⟨c0, c1, s1, -⟩ := fiveInsideLosses_cos
  obtain ⟨-, -, q2, q3⟩ := fiveInsideLosses_places s
  have n23 : fiveInsideLossesStart s 2 ≠ fiveInsideLossesStart s 3 := fun h => by
    have := congrArg (fun q : P => q 1) h
    simp only at this
    rw [q2.2, q3.2] at this; nlinarith
  have l : ∀ i j : Fin 4, i ≠ 0 → i ≠ 1 → fiveInsideLossesStart s i ≠ fiveInsideLossesStart s 0 ∧ fiveInsideLossesStart s i ≠ fiveInsideLossesStart s 1 := fun i _ i0 i1 => by
    have := H.low i i0 i1
    exact ⟨fun h => by rw [h] at this; exact lt_irrefl _ this, fun h => by rw [h, H.lev] at this; exact lt_irrefl _ this⟩
  have n01 : fiveInsideLossesStart s 0 ≠ fiveInsideLossesStart s 1 := fun h => by have := H.lt; rw [h] at this; exact lt_irrefl _ this
  intro i j h
  rcases fiveInsideLosses_four i with rfl | rfl | rfl | rfl <;> rcases fiveInsideLosses_four j with rfl | rfl | rfl | rfl <;> first
    | rfl
    | exact absurd h n01
    | exact absurd h.symm n01
    | exact absurd h n23
    | exact absurd h.symm n23
    | exact absurd h (l _ 0 (by decide) (by decide)).1
    | exact absurd h (l _ 0 (by decide) (by decide)).2
    | exact absurd h.symm (l _ 0 (by decide) (by decide)).1
    | exact absurd h.symm (l _ 0 (by decide) (by decide)).2

theorem fiveInsideLosses_start_heir (s : ℝ) : FivePairRoundsHeir 2 (-1) (fiveInsideLossesStart s) 0 1 2 := by
  obtain ⟨q0, q1, q2, -⟩ := fiveInsideLosses_places s
  unfold FivePairRoundsHeir fiveFarWidth
  rw [q0.1, q0.2, q1.1, q2.1, q2.2]; constructor <;> ring

theorem fiveInsideLosses_start_mid (h1 : 1 < s) : FiveLonelyMid (fiveInsideLossesStart s 0) (fiveInsideLossesStart s 3) (fiveInsideLossesStart s 2) := by
  obtain ⟨q0, -, q2, q3⟩ := fiveInsideLosses_places s
  have s0 : s ≠ 0 := by linarith
  refine ⟨s⁻¹, inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ h1, ?_, ?_⟩
  · rw [q0.1, q2.1, q3.1]; field_simp; ring
  · rw [q0.2, q2.2, q3.2]; field_simp; ring

/-- The left end sees the right one and the heir only, for every `s`. -/
theorem fiveInsideLosses_view (h1 : 1 < s) (h2 : s ≤ 2) : SeesOpaque (fiveInsideLossesStart s) 0 2 ∧ ¬ SeesOpaque (fiveInsideLossesStart s) 0 3 ∧
    globalView fiveInsideLossesCol (fiveInsideLossesStart s) 0 = {(!₂[1, 0], 0), (!₂[-Real.cos (brk 2), -Real.sin (brk 2)], 1)} := by
  have H := fiveInsideLosses_pair h1 h2
  obtain ⟨c0, c1, s1, -⟩ := fiveInsideLosses_cos
  obtain ⟨q0, q1, q2, q3⟩ := fiveInsideLosses_places s
  have hid : ¬ SeesOpaque (fiveInsideLossesStart s) 0 3 := fun h => fiveLonely_sees.1 h 2 (by decide) (by decide) (fiveInsideLosses_start_mid h1)
  have s2 : SeesOpaque (fiveInsideLossesStart s) 0 2 := Distinct.sees_of fun l l1 l2 b b0 b1 _ e1 => by
    rw [q0.2, q2.2] at e1
    rcases fiveInsideLosses_four l with rfl | rfl | rfl | rfl
    · exact l1 rfl
    · rw [q1.2] at e1; nlinarith
    · exact l2 rfl
    · rw [q3.2] at e1; nlinarith
  refine ⟨s2, hid, ?_⟩
  have hF : (Finset.univ.filter fun j : Fin 4 => j ≠ 0 ∧ SeesOpaque (fiveInsideLossesStart s) 0 j) = {1, 2} := by
    ext i
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    rcases fiveInsideLosses_four i with rfl | rfl | rfl | rfl
    · simp
    · simpa using H.sees
    · simpa using s2
    · simpa using hid
  unfold globalView
  rw [hF]
  simp [fiveInsideLossesStart, fiveInsideLossesCol]

/-- Where the left end goes, for every `s`. -/
def fiveInsideLossesNew (χ : Choice) : P := rule5By χ !₂[-1, 0] ({(!₂[1, 0], 0), (!₂[-Real.cos (brk 2), -Real.sin (brk 2)], 1)} : Finset (P × Fin 2))

theorem fiveInsideLosses_fl (p : Config 4) : fl 1 p = p := by
  funext i; exact P_ext (by rw [flip_zero', one_mul]) (by rw [flip_one'])

theorem fiveInsideLosses_step_eq (p : Config 4) {i : Fin 4} {τ : Set (Fin 4)} (hi : i ∈ τ) : step5 χ 4 2 fiveInsideLossesCol τ (fun _ => 1) p i =
    rule5By χ (p i) (globalView fiveInsideLossesCol p i) := by
  have : step5 χ 4 2 fiveInsideLossesCol τ (fun _ => 1) p i = Program.flip 1 (rule5By χ (fl 1 p i) (globalView fiveInsideLossesCol (fl 1 p) i)) := by
    rw [← dest5 (Or.inl rfl)]; exact ite_eq_left hi
  rw [this, fiveInsideLosses_fl]
  exact P_ext (by rw [flip_zero', one_mul]) (by rw [flip_one'])

/-- The left end goes to the same place, and this place is on the semicircle, deeper than the heir. -/
theorem fiveInsideLosses_first (h1 : 1 < s) (h2 : s ≤ 2) :
    step5 χ 4 2 fiveInsideLossesCol {0, 1} (fun _ => 1) (fiveInsideLossesStart s) 0 = fiveInsideLossesNew χ ∧
      -Real.cos (brk 2) < fiveInsideLossesNew χ 0 ∧ fiveInsideLossesNew χ 0 ≤ 0 ∧ fiveInsideLossesNew χ 1 < 0 ∧
      fiveInsideLossesNew χ 0 ^ 2 + fiveInsideLossesNew χ 1 ^ 2 = 1 := by
  have H := fiveInsideLosses_pair h1 h2
  obtain ⟨c0, c1, s1, -⟩ := fiveInsideLosses_cos
  obtain ⟨q0, q1, q2, q3⟩ := fiveInsideLosses_places s
  obtain ⟨v1, v2, v3⟩ := fiveInsideLosses_view h1 h2
  have hs : ∀ i : Fin 4, (fun _ => 1 : Fin 4 → ℝ) i = 1 ∨ (fun _ => 1 : Fin 4 → ℝ) i = -1 := fun _ => Or.inl rfl
  have hinj := fiveInsideLosses_inj h1 h2
  have e0 : fiveInsideLossesStart s 0 = !₂[-1, 0] := by simp [fiveInsideLossesStart]
  have E := fiveInsideLosses_step_eq (χ := χ) (fiveInsideLossesStart s) (i := 0) (τ := {0, 1}) (by simp)
  have E' : step5 χ 4 2 fiveInsideLossesCol {0, 1} (fun _ => 1) (fiveInsideLossesStart s) 0 = fiveInsideLossesNew χ := by rw [E, v3, e0]; rfl
  have hR := (fiveInsideLosses_heir (by norm_num) H (fiveInsideLosses_start_heir s)).1
  have G : fiveInsideLossesStart s 0 0 < rule5By χ (fiveInsideLossesStart s 0) (globalView fiveInsideLossesCol (fiveInsideLossesStart s) 0) 0 := by
    have hab : fiveInsideLossesStart s 0 0 < fiveInsideLossesStart s 1 0 := by rw [q0.1, q1.1]; norm_num
    refine fiveNextPair_goes (col := fiveInsideLossesCol) χ (a := 0) (b := 1) (j := 2) (by rw [q0.2, q1.2]) (fun i hi => ?_) (fun i hi => ?_) (by simp) H.sees
      (fun i i0 i1 si => ?_) (by simp) v1 ?_ ⟨1, 2, by simp, by simp, H.sees, v1, by simp [fiveInsideLossesCol]⟩
    · by_cases i1 : i = 1
      · rw [i1]; exact hab
      · linarith [(H.strict hi i1).2]
    · by_cases i0 : i = 0
      · rw [i0]; exact hab
      · linarith [(H.strict i0 hi).1]
    · rcases fiveInsideLosses_four i with rfl | rfl | rfl | rfl
      · exact absurd rfl i0
      · exact absurd rfl i1
      · exact ⟨H.low 2 i0 i1, (onCirc_iff hab).2 hR⟩
      · exact absurd si v2
    · refine Prod.ext ?_ ?_
      · simp only [Program.unit, polar]
        rw [radius_of hab]; unfold midX
        rw [q0.1, q1.1, q2.1]; norm_num
      · simp only [Program.unit, polar]
        rw [radius_of hab, q0.1, q1.1, q0.2, q2.2]; norm_num
  have he : -1 * step5 χ 4 2 fiveInsideLossesCol {0, 1} (fun _ => 1) (fiveInsideLossesStart s) 0 0 < -1 * fiveInsideLossesStart s 0 0 := by rw [E]; linarith
  obtain ⟨p1, p2, p3, -⟩ := fiveInsideLosses_place hinj H hs he
  obtain ⟨j, j0, j1, j2, -, j4⟩ := fivePairRounds_heirs hinj H hs he
  have hj : j = 2 := by
    rcases fiveInsideLosses_four j with h | h | h | h
    · exact absurd h j0
    · exact absurd h j1
    · exact h
    · rw [h] at j2; exact absurd j2 v2
  rw [hj, q2.1] at j4
  unfold Rim at p1
  rw [q0.1, q1.1] at p2
  rw [q0.1, q0.2, q1.1] at p1
  rw [q0.2] at p3
  rw [E'] at p1 p2 p3 j4
  exact ⟨E', by linarith, by linarith, p3, by linear_combination p1⟩

/-- Where the right end goes. -/
theorem fiveInsideLosses_right (h1 : 1 < s) (h2 : s ≤ 2) :
    step5 χ 4 2 fiveInsideLossesCol {0, 1} (fun _ => 1) (fiveInsideLossesStart s) 1 0 = 9 + 4 * (s * Real.sin (brk 2)) ∧
      step5 χ 4 2 fiveInsideLossesCol {0, 1} (fun _ => 1) (fiveInsideLossesStart s) 1 1 = 0 := by
  have H := fiveInsideLosses_pair h1 h2
  obtain ⟨c0, c1, s1, cs⟩ := fiveInsideLosses_cos
  obtain ⟨q0, q1, q2, q3⟩ := fiveInsideLosses_places s
  have hinj := fiveInsideLosses_inj h1 h2
  rw [fiveInsideLosses_step_eq (fiveInsideLossesStart s) (i := 1) (τ := {0, 1}) (by simp)]
  have hab : fiveInsideLossesStart s 0 0 < fiveInsideLossesStart s 1 0 := by rw [q0.1, q1.1]; norm_num
  have k3 : Real.sin (brk 2) < s * Real.sin (brk 2) := by nlinarith
  have s2 : SeesOpaque (fiveInsideLossesStart s) 1 2 := Distinct.sees_of fun l l1 l2 b b0 b1 _ e1 => by
    rw [q1.2, q2.2] at e1
    rcases fiveInsideLosses_four l with rfl | rfl | rfl | rfl
    · rw [q0.2] at e1; nlinarith
    · exact l1 rfl
    · exact l2 rfl
    · rw [q3.2] at e1; nlinarith
  have s3 : SeesOpaque (fiveInsideLossesStart s) 1 3 := Distinct.sees_of fun l l1 l2 b b0 b1 e0 e1 => by
    rw [q1.2, q3.2] at e1
    rw [q1.1, q3.1] at e0
    rcases fiveInsideLosses_four l with rfl | rfl | rfl | rfl
    · rw [q0.2] at e1; nlinarith
    · exact l1 rfl
    · rw [q2.2] at e1
      rw [q2.1] at e0
      have : (b * s - 1) * Real.sin (brk 2) = 0 := by linear_combination -e1
      rcases mul_eq_zero.1 this with h | h
      · have : b * s = 1 := by linarith
        nlinarith
      · linarith
    · exact l2 rfl
  have see : ∀ i, i ≠ 1 → SeesOpaque (fiveInsideLossesStart s) 1 i := fun i hi => by
    rcases fiveInsideLosses_four i with rfl | rfl | rfl | rfl
    exacts [(FiveMirror.Pair.swap H).sees, absurd rfl hi, s2, s3]
  have mS : ∀ i, i ≠ 1 → fiveInsideLossesStart s i ∈ (globalView fiveInsideLossesCol (fiveInsideLossesStart s) 1).image Prod.fst := fun i hi =>
    mem_vis.2 ⟨i, hi, see i hi, rfl⟩
  have hA : insert (fiveInsideLossesStart s 1) ((globalView fiveInsideLossesCol (fiveInsideLossesStart s) 1).image Prod.fst) =
      Finset.univ.image (fiveInsideLossesStart s) := by
    ext y
    constructor
    · intro hy
      rcases Finset.mem_insert.1 hy with h | h
      · rw [h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · obtain ⟨i, -, -, rfl⟩ := mem_vis.1 h
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · intro hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      by_cases hi : i = 1
      · rw [hi]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (mS i hi)
  have right : ∀ i, i ≠ 1 → fiveInsideLossesStart s i 0 < fiveInsideLossesStart s 1 0 := fun i hi => by
    by_cases i0 : i = 0
    · rw [i0]; exact hab
    · linarith [(H.strict i0 hi).1]
  have low : ∀ i, fiveInsideLossesStart s i 1 ≤ 0 ∧ -(s * Real.sin (brk 2)) ≤ fiveInsideLossesStart s i 1 := fun i => by
    rcases fiveInsideLosses_four i with rfl | rfl | rfl | rfl
    · rw [q0.2]; constructor <;> linarith
    · rw [q1.2]; constructor <;> linarith
    · rw [q2.2]; constructor <;> linarith
    · rw [q3.2]; constructor <;> linarith
  have hR : RightTerm (fiveInsideLossesStart s 1) ((globalView fiveInsideLossesCol (fiveInsideLossesStart s) 1).image Prod.fst) := by
    intro x hx; obtain ⟨l, l1, -, rfl⟩ := mem_vis.1 hx; exact Or.inl (right l l1)
  have hL : ¬ LeftTerm (fiveInsideLossesStart s 1) ((globalView fiveInsideLossesCol (fiveInsideLossesStart s) 1).image Prod.fst) := fun h => by
    rcases h _ (mS 0 (by decide)) with h | ⟨h, -⟩ <;> linarith
  have hE : leftEnd ((globalView fiveInsideLossesCol (fiveInsideLossesStart s) 1).image Prod.fst) = fiveInsideLossesStart s 0 :=
    InnerPoint.leftEnd_eq (mS 0 (by decide)) fun x hx hne => by
      obtain ⟨l, l1, -, rfl⟩ := mem_vis.1 hx
      have := (H.strict (j := l) (fun h => hne (by rw [h])) l1).2; linarith
  have hC : (∀ x ∈ (globalView fiveInsideLossesCol (fiveInsideLossesStart s) 1).image Prod.fst, x 0 ≠ fiveInsideLossesStart s 1 0) ∧
      ∀ x ∈ (globalView fiveInsideLossesCol (fiveInsideLossesStart s) 1).image Prod.fst, x 1 ≤ fiveInsideLossesStart s 1 1 := by
    constructor <;> intro x hx <;> obtain ⟨l, l1, -, rfl⟩ := mem_vis.1 hx
    · exact (right l l1).ne
    · rw [q1.2]; exact (low l).1
  have hW : Wide5 (fiveInsideLossesStart s 0) (fiveInsideLossesStart s 1) ((globalView fiveInsideLossesCol (fiveInsideLossesStart s) 1).image Prod.fst) := by
    refine ⟨by rw [q0.2, q1.2], _, mS 3 (by decide), H.low 3 (by decide) (by decide), fun h => ?_⟩
    rw [inDisc_iff hab, q0.1, q0.2, q1.1, q3.1, q3.2] at h
    have : 0 < 2 * s * (s - 1) * (1 - Real.cos (brk 2)) := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have e : (s * Real.sin (brk 2)) ^ 2 - s * (1 - Real.cos (brk 2)) * (2 - s * (1 - Real.cos (brk 2))) = 2 * s * (s - 1) * (1 - Real.cos (brk 2)) := by
      linear_combination s ^ 2 * cs
    linarith
  have hrule : rule5By χ (fiveInsideLossesStart s 1) (globalView fiveInsideLossesCol (fiveInsideLossesStart s) 1) =
      farR (Finset.univ.image (fiveInsideLossesStart s)) := by
    unfold rule5By endRule5
    rw [ite_eq_left (Or.inr hR), ite_eq_left hC, ite_eq_right hL, hE, ite_eq_left hW, hA]
  have mU : ∀ i, fiveInsideLossesStart s i ∈ Finset.univ.image (fiveInsideLossesStart s) := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have m0 : lowOf (Finset.univ.image (fiveInsideLossesStart s)) (fun q => q 0) = -1 := by
    rw [InnerPoint.lowOf_eq (mU 0), q0.1]
    intro x hx; obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
    by_cases l1 : l = 0
    · rw [l1]
    · by_cases l2 : l = 1
      · rw [l2]; exact hab.le
      · have := (H.strict l1 l2).2; simp only; linarith
  have m1 : highOf (Finset.univ.image (fiveInsideLossesStart s)) (fun q => q 0) = 1 := by
    unfold highOf
    rw [InnerPoint.lowOf_eq (mU 1)]
    · simp only; rw [q1.1]; ring
    intro x hx; obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
    by_cases l1 : l = 1
    · rw [l1]
    · have := right l l1; simp only; linarith
  have m2 : lowOf (Finset.univ.image (fiveInsideLossesStart s)) (fun q => q 1) = -(s * Real.sin (brk 2)) := by
    rw [InnerPoint.lowOf_eq (mU 3), q3.2]
    intro x hx; obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
    simp only; rw [q3.2]; exact (low l).2
  have m3 : highOf (Finset.univ.image (fiveInsideLossesStart s)) (fun q => q 1) = 0 := by
    unfold highOf
    rw [InnerPoint.lowOf_eq (mU 1)]
    · simp only; rw [q1.2]; ring
    intro x hx; obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
    simp only; rw [q1.2]; linarith [(low l).1]
  have mc : (Finset.univ.image (fiveInsideLossesStart s)).card = 4 := by rw [Finset.card_image_of_injective _ hinj]; rfl
  rw [hrule]
  constructor
  · show highOf _ _ + _ * span _ = _
    unfold span; rw [m0, m1, m2, m3, mc]; push_cast; ring
  · exact m3

/-- **A run with a loss, not wild, in which an end goes inside**, for every `Chooser χ`: two colours, four robots, round `0`; so the rounds of `fiveInsideLosses_iff` occur. -/
theorem fiveInsideLosses_run (hχ : Chooser χ) : ∃ (col : Fin 4 → Fin 2) (σ : RoundSchedule (Fin 4)) (c : ℕ → Config 4),
    Run (step5 χ) col σ c ∧ Pair (-1) (c 0) 0 1 ∧ ¬ Circle (c 0) ∧ FiveInsideLossesCross 2 (-1) c 0 1 2 3 0 ∧
      Departure (c 0) (c 1) ∧ ¬ FiveMixedRoundsWild c 0 ∧ FiveMixedRoundsLoss c 0 := by
  obtain ⟨c0, c1, s1, cs⟩ := fiveInsideLosses_cos
  obtain ⟨-, n1, n2, n3, n4⟩ := fiveInsideLosses_first (χ := χ) (s := 2) (by norm_num) le_rfl
  -- the place of the fourth robot
  obtain ⟨s, ⟨h1, h2⟩, h3⟩ : ∃ s ∈ Set.Ioo (1 : ℝ) 2, (9 + 4 * (s * Real.sin (brk 2)) - fiveInsideLossesNew χ 0) * (-(s * Real.sin (brk 2)) - fiveInsideLossesNew χ 1) +
      fiveInsideLossesNew χ 1 * (-1 + s * (1 - Real.cos (brk 2)) - fiveInsideLossesNew χ 0) = 0 := by
    generalize fiveInsideLossesNew χ 0 = x at n1 n2 n4
    generalize fiveInsideLossesNew χ 1 = y at n3 n4
    generalize Real.cos (brk 2) = C at c0 c1 cs n1
    generalize Real.sin (brk 2) = S at s1 cs
    have dS : S < -y := by
      by_contra h
      nlinarith [not_lt.1 h]
    have d1 : -y ≤ 1 := by nlinarith [sq_nonneg x]
    have hc : ContinuousOn (fun s : ℝ => (9 + 4 * (s * S) - x) * (-(s * S) - y) + y * (-1 + s * (1 - C) - x)) (Set.Icc 1 2) := by fun_prop
    refine intermediate_value_Ioo' (by norm_num) hc ⟨?_, ?_⟩
    · show (9 + 4 * (2 * S) - x) * (-(2 * S) - y) + y * (-1 + 2 * (1 - C) - x) < 0
      nlinarith [mul_pos (show 0 < 9 + 4 * (2 * S) - x by linarith) (show 0 < 2 * S + y by linarith), mul_nonneg (show 0 ≤ -y by linarith) (show 0 ≤ 1 - 2 * C - x by linarith)]
    · show 0 < (9 + 4 * (1 * S) - x) * (-(1 * S) - y) + y * (-1 + 1 * (1 - C) - x)
      nlinarith [mul_pos (show 0 < 9 + 4 * S by linarith) (show 0 < -y - S by linarith), mul_pos (show 0 < S by linarith) (show 0 < x + C by linarith),
        mul_pos c0 (show 0 < -y - S by linarith)]
  have H := fiveInsideLosses_pair h1 h2.le
  have hinj := fiveInsideLosses_inj h1 h2.le
  obtain ⟨q0, q1, q2, q3⟩ := fiveInsideLosses_places s
  obtain ⟨f1, -⟩ := fiveInsideLosses_first (χ := χ) h1 h2.le
  obtain ⟨g1, g2⟩ := fiveInsideLosses_right (χ := χ) h1 h2.le
  have hs : ∀ i : Fin 4, (fun _ => 1 : Fin 4 → ℝ) i = 1 ∨ (fun _ => 1 : Fin 4 → ℝ) i = -1 := fun _ => Or.inl rfl
  have tw : Twice fiveInsideLossesCol := by
    intro i
    rcases fiveInsideLosses_four i with rfl | rfl | rfl | rfl
    · exact ⟨1, by simp, rfl⟩
    · exact ⟨0, by simp, rfl⟩
    · exact ⟨3, by simp, rfl⟩
    · exact ⟨2, by simp, rfl⟩
  have hr := fiveNextPair_isRun (col := fiveInsideLossesCol) hχ tw (fiveNextPair_sched (A := {0, 1}) ⟨0, by simp⟩) (s := fun _ _ => 1) (fun _ => hs) hinj
  have e1 : fiveNextPairRun χ fiveInsideLossesCol (fiveNextPairSched {0, 1}) (fun _ _ => 1) (fiveInsideLossesStart s) (0 + 1) =
      step5 χ 4 2 fiveInsideLossesCol {0, 1} (fun _ => 1) (fiveInsideLossesStart s) := rfl
  have e0 : fiveNextPairRun χ fiveInsideLossesCol (fiveNextPairSched {0, 1}) (fun _ _ => 1) (fiveInsideLossesStart s) 0 = fiveInsideLossesStart s := rfl
  have i2 : step5 χ 4 2 fiveInsideLossesCol {0, 1} (fun _ => 1) (fiveInsideLossesStart s) 2 = fiveInsideLossesStart s 2 := ite_eq_right (by simp)
  have i3 : step5 χ 4 2 fiveInsideLossesCol {0, 1} (fun _ => 1) (fiveInsideLossesStart s) 3 = fiveInsideLossesStart s 3 := ite_eq_right (by simp)
  generalize step5 χ 4 2 fiveInsideLossesCol {0, 1} (fun _ => 1) (fiveInsideLossesStart s) = q at f1 g1 g2 e1 i2 i3
  refine ⟨_, _, _, hr, H, fun hC => (fiveInsideLosses_view h1 h2.le).2.1 (hC.sees hinj (by simp)), ?_⟩
  generalize fiveNextPairRun χ fiveInsideLossesCol (fiveNextPairSched {0, 1}) (fun _ _ => 1) (fiveInsideLossesStart s) = c at hr e0 e1
  have K : Pair (-1) (c 0) 0 1 := by rw [e0]; exact H
  have G : FiveInsideLossesHidden 2 (-1) c 0 1 2 3 0 := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by rw [e0]; exact fiveInsideLosses_start_heir s, by rw [e0]; exact fiveInsideLosses_start_mid h1, ?_, ?_, ?_⟩
    · rw [e0, e1, f1, q2.1]; linarith
    · rw [e0]; unfold Cap; rw [q0.1, q0.2, q1.1, q3.1, q3.2]
      intro h
      have : 0 < 2 * s * (s - 1) * (1 - Real.cos (brk 2)) := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      have e : (s * Real.sin (brk 2)) ^ 2 - s * (1 - Real.cos (brk 2)) * (2 - s * (1 - Real.cos (brk 2))) = 2 * s * (s - 1) * (1 - Real.cos (brk 2)) := by
        linear_combination s ^ 2 * cs
      linarith
    · rw [e0, e1, i3]
  have X : FiveInsideLossesCross 2 (-1) c 0 1 2 3 0 := by
    refine fiveInsideLosses_ends (w := 3) hχ hr K ?_ G ?_ (by rw [e0, e1, i2]) (by decide) (by decide) ?_
    · rw [e0, e1, f1, q0.1]; linarith
    · rw [e0, e1]; intro h; rw [h, q1.1] at g1; nlinarith
    · rw [e0, e1, f1]; unfold turn; rw [g1, g2, q3.1, q3.2]; linear_combination h3
  exact ⟨X, fiveInsideLosses_back hr K hχ X⟩

end Example

end

end MobilityMatters.Survey.Separation.Opaque.FiveInsideLosses
