module

public import MobilityMatters.Survey.Separation.Opaque.FiveMirror

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: the widenings of a later series, whoever lands outside and whenever

Hub task #7167, on **our revised program** (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for
[Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the widenings belong to Lemma 3, pp. 18-19).  The task is to
prove or refute `∃ c, Widenings5 c`.  **`Widenings5` is FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.**  Proved is item (2) of the task: the
count of `FiveMirror.later_count_all` without its hypothesis `hq` that nobody lands outside the disc until the end of the first
epoch (`series_count`).  Item (1), a bound on the landings outside in the sum over all series, is OPEN.  No survey row is booked.

| source | Lean name | status |
|---|---|---|
| a circle over a pair, reached by a short move from below the pair; a long move | `series_short_arith`, `series_long_arith` | PROVED, arithmetic; the hypotheses are in the statements |
| all robots are between the two ends and not above them | `series_bd` | PROVED, hypothesis: `Pair` (the two are the ends, level, all others lower) |
| one round with near robots and robots in a wide disc | `series_round` | PROVED, hypotheses: `Chooser χ`, distinct robots, signs `1` or `-1`, `Pair`; `L` is at least the distance of the ends; each robot below is at most `N` from the column of `e` or in the disc over `e` with the width `L` |
| the same over many rounds | `series_split` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair` in all rounds from `t` to `T`, `e` keeps its place, `f` never goes inside, at `t` all robots below are at most `N` from the column of `e` |
| what a blind end knows of one robot | `series_blind` | PROVED, hypotheses: `Run`, `Pair`, `e` is active and stays, the robot is at most `4 ^ k` times further from the column of `e` than every robot below |
| the landings outside of two intervals add up | `series_strays_add` | PROVED, hypotheses: the order of the three rounds |
| Lemma 3, pp. 18-19, one later series: the widenings of `f` after one epoch | `series_count` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair` in round `u` and from `u + 1` to `T`, `e` went out in round `u` and then keeps its place, `f` never goes inside from `u` to `T`, `[t, s)` is an epoch, `u + 1 ≤ t`, `s ≤ T` |
| a bound on `strays` and `shifts` in the sum over all series | no name | OPEN |
| the bound on the moves of the ends (Lemma 3, pp. 18-19, for our `step5`) | `RevisedFive.Widenings5` | FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.  Not used |
| the all-choices six-robot bound on our `step5`: `Goal3` within `K` epochs from every start (Lemma 3, pp. 18-19; Theorem 1, p. 23) | `∀ χ, Chooser χ → FiveCircleFlagGoal χ 6 K` (for every `K`) | FALSE as an all-choices statement for every `K` (`SixGoalEndsThree.sixGoalEndsThree_goal`, PROVED, no hypothesis): one `χ` with `Chooser χ` has `¬ FiveCircleFlagGoal χ 6 K` for every `K`; it does not refute other individual choices.  Not used |
| the flag back on the semicircle | `FiveWidenings.FlagBack5` | FALSE (`FiveFlagFive.fiveFlagFive_not`, PROVED, no hypothesis; hub task #7346: five robots, two colours), not used |
| what it was reduced to, and the other open statements | `Wides5`, `Leaves5`, `Quiet5`, `Lifts5`, `Relays5`, `Answers5` | OPEN, not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The count

Let `e` go out in round `u`, and let `[t, s)` be an epoch after it.  From `s` on the other end `f` goes out at most
`shifts + 2 + 2 * strays before s + strays from s on` times, and once less if somebody is still outside.  Without a landing
outside before `s` this is `later_count_all`.

**Why.**  Let `X` be the distance of a robot to the column of `e`, `V` the distance from `e` to the old column of `f`, `D` the distance
of the ends now, and `S` the number of rounds with a landing outside so far.  `f` may go out many times while `e` sleeps, so `D` may be
much longer than `V`, and there is no bound in `V` for all robots.  But there are only two kinds of robots (`series_split`):
`X ≤ (4 / 3) ^ S * 13 / 12 V`, or the robot is in the disc over `e` with the width `16 ^ S D`.  Right after round `u` all are of
the first kind.  A round without a landing outside brings everybody that moves into the true disc.  In a round with one
(`series_round`):
* A short move changes `X` by less than a third.  If it ends on a circle over a pair, the robot was below this pair, so its own
  disc bounds the level of the pair, whatever kind the two robots of the pair are.
* A long move goes down by at least `2 / 3` of the radius, so it ends at least a ninth of the way to the far robot of the pair.  So it is
  the kind of the far robot that counts, also if the near one is on a steep ray far outside.

When `e` is active and blind for the first time in the epoch, a robot of the first kind is not much further from the column of `e` than any
other (`columns_far_all`), so the way from `e` to it bounds its disc (`series_blind`), and one of the second kind has its disc already.
Then `out_le_strays` counts.

## What is left, as a flat list

1. A bound on `strays`, linear in `n`, in the sum over all series, or a family where the sum is not linear.
2. The same for `shifts` (rounds with a short move of a robot on the circle, or of one that sees neither end).
3. The first series, before any end went out: there the columns are arbitrary.
4. Robots on the level of the ends: `Pair` asks that all others are lower.
5. Ends that go inside (`Leaves5`).
6. From rounds and series to the epochs that `Widenings5` would count (`Wides5`), and `Quiet5` for Lemma 3.  (`Widenings5` itself is FALSE for every `k`, `SixGoalEndsThree.sixGoalEndsThree_widenings`, hub task #7859; `FlagBack5` is also FALSE, `FiveFlagFive.fiveFlagFive_not`, hub task #7346.)

## The search (scratch programs, 1500 bits, equality to 250 digits, **not exact arithmetic**; weak evidence, no proof)

`ownscratch/lane2/t7167`, about 25 CPU-minutes.
* `chain.py`: **one blind robot outside the disc lands outside again and again.**  Planted starts, one colour: `K` such landings of one robot in `K`
  rounds with `K ^ 2 + 3 K + 3` robots, run for `K = 2, ..., 6` and `8` (13 to 91 robots), only this robot active.  The ends are
  `(-93, 0)`, `(1, 0)`, the robot starts at `(0, -10)`; there are `K` level pairs, each wider than the one before, and near each place of
  the robot two others hide the ends and some hide the later pairs.  So the second blind move
  that #7151 did not find exists, and no constant bounds the landings of one robot.  The start is computed for one choice, not for every `Chooser`.  In this family the
  sum is less than linear in `n`, and no end was active in it.
* `sched.py`: 1574 starts of the kind of #7151 with 7 to 10 robots, several schedules for each start and again from states after a landing
  outside, 10186 runs.  Never a second round with a landing outside, at most 2 epochs with a widening.  It does not find the family above by itself, so
  it says little.
* CONTROL: the first turn is found in all 73568 starts of #7147 (runs with one turn).

No family was found in which the sum is not linear; none is excluded.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveSeries

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (Kind5 dest5_kind)
open MobilityMatters.Survey.Separation.Opaque.FiveMirror

noncomputable section

open Classical

/-! ## One round -/

section Round

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o : ℝ} {e f j : Fin n} {χ : Choice}

/-- A place on a circle over a level pair in the depth `d`, if the depth is at most that of the disc at a column that is at
most half as far again as the new one. -/
theorem series_short_arith {d k X Xl Xh L : ℝ} (h : k ^ 2 = (X - Xl) * (Xh - X)) (l0 : 0 ≤ Xl) (hl : Xl ≤ X) (hh : X ≤ Xh)
    (hL : Xh ≤ L) (hd : 2 * d ^ 2 ≤ 3 * (X * L)) : (d + k) ^ 2 ≤ X * (16 * L - X) := by
  have h1 : (X - Xl) * (Xh - X) ≤ X * (L - X) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h2 : 0 ≤ X * L := mul_nonneg (by linarith) (by linarith)
  nlinarith [sq_nonneg (d - k), sq_nonneg X]

/-- A long move ends at least a ninth of the way to the far robot of its pair, so the disc of that robot bounds the new place. -/
theorem series_long_arith {d k X Xl Xh L : ℝ} (h : k ^ 2 = (X - Xl) * (Xh - X)) (l0 : 0 ≤ Xl) (hlt : Xl < Xh) (hl : Xl ≤ X)
    (hL : Xh ≤ L) (hk : ((Xh - Xl) / 3) ^ 2 ≤ k ^ 2) (hd : d ^ 2 ≤ Xh * (L - Xh)) : (d + k) ^ 2 ≤ X * (16 * L - X) := by
  have h1 : (Xh - Xl) * (Xh - Xl) ≤ 9 * (X - Xl) * (Xh - Xl) := by
    have : (X - Xl) * (Xh - X) ≤ (X - Xl) * (Xh - Xl) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have h2 := le_of_mul_le_mul_right h1 (by linarith)
  have h3 : Xh ≤ 9 * X := by linarith
  have h4 : Xh * (L - Xh) ≤ 9 * X * L - Xh * Xh := by nlinarith
  have h5 : k ^ 2 ≤ X * (Xh - X) := by
    rw [h]
    by_cases h6 : X ≤ Xh
    · exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    · nlinarith
  have h7 : 0 ≤ X * L := mul_nonneg (by linarith) (by linarith)
  nlinarith [sq_nonneg (d - 3 * k), sq_nonneg (2 * Xh - 3 * X)]

/-- The columns and levels of all robots, the ends among them. -/
theorem series_bd (H : Pair o p e f) (i : Fin n) :
    0 ≤ o * p e 0 - o * p i 0 ∧ o * p e 0 - o * p i 0 ≤ o * p e 0 - o * p f 0 ∧ p i 1 ≤ p e 1 := by
  have hlt := H.lt
  by_cases ie : i = e
  · rw [ie]; exact ⟨by linarith, by linarith, le_rfl⟩
  by_cases jf : i = f
  · rw [jf]; exact ⟨by linarith, le_rfl, H.lev.le⟩
  obtain ⟨s1, s2⟩ := H.strict ie jf
  exact ⟨by linarith, by linarith, (H.low i ie jf).le⟩

/-- **One round, with robots of two kinds.**  Let each robot below be at most `N` from the column of `e`, or in the disc over `e` with the
width `L`, at least the distance of the ends.  Then after one round, for every choice, each of them is at most `4 / 3 N` from this column,
or in the disc with the width `16 L`. -/
theorem series_round (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) {L N : ℝ} (hL : o * p e 0 - o * p f 0 ≤ L)
    (hall : ∀ i, i ≠ e → i ≠ f → o * p e 0 - o * p i 0 ≤ N ∨ InD o (p e) L (p i)) (je : j ≠ e) (jf : j ≠ f) :
    o * p e 0 - o * step5 χ n m col τ s p j 0 ≤ 4 / 3 * N ∨ InD o (p e) (16 * L) (step5 χ n m col τ s p j) := by
  obtain ⟨n1, n2⟩ := mid_not_outer H je jf
  obtain ⟨s1, s2⟩ := H.strict je jf
  have hlt := H.lt
  have hlow : step5 χ n m col τ s p j 1 ≤ p e 1 := by
    cases (round5 (col := col) hχ hp (σ := τ) hs).mid j n1 n2 with
    | stay h => rw [h]; exact (series_bd H j).2.2
    | short _ h2 _ =>
      rcases h2 with h2 | h2
      · exact h2.trans (series_bd H j).2.2
      · obtain ⟨c, -, h3⟩ := h2 1 (Or.inl rfl)
        exact h3.trans (series_bd H c).2.2
    | long a b _ _ _ _ _ h _ => exact h.le.trans (series_bd H a).2.2
  have K := kind_step (m := m) (col := col) hχ hp (τ := τ) hs j
  generalize step5 χ n m col τ s p j = x at K hlow
  have L0 : 0 < L := by linarith
  cases K with
  | stay h =>
    rw [h]
    exact (hall j je jf).imp (fun h => by linarith) fun h => h.mono (by linarith) (by linarith)
  | left h h0 =>
    exfalso
    have a : p j 0 ≤ p e 0 := (h e je.symm).elim le_of_lt fun h => h.1.ge
    have b : p j 0 ≤ p f 0 := (h f jf.symm).elim le_of_lt fun h => h.1.ge
    rcases H.ho with ho | ho <;> rw [ho] at s1 s2 <;> linarith
  | right h h0 =>
    exfalso
    have a : p e 0 ≤ p j 0 := (h e je.symm).elim le_of_lt fun h => h.1.le
    have b : p f 0 ≤ p j 0 := (h f jf.symm).elim le_of_lt fun h => h.1.le
    rcases H.ho with ho | ho <;> rw [ho] at s1 s2 <;> linarith
  | short _ h1 _ _ _ _ h4 =>
    obtain ⟨c1, c2, c3⟩ := short_cols H je jf h1
    have c4 : o * p e 0 - o * x 0 ≤ 4 / 3 * (o * p e 0 - o * p j 0) := by
      have a := h1 e fun h => by rw [h] at s2; exact lt_irrefl _ s2
      rw [c3] at a
      obtain ⟨a1, a2⟩ := abs_lt.1 a
      rcases H.ho with ho | ho <;> rw [ho] at a1 a2 ⊢ <;> linarith
    rcases hall j je jf with h5 | h5
    · exact Or.inl (by linarith)
    right
    unfold InD at h5 ⊢
    obtain ⟨X, hX⟩ : ∃ X, X = o * p e 0 - o * p j 0 := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = o * p e 0 - o * x 0 := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D, D = p e 1 - p j 1 := ⟨_, rfl⟩
    have hD0 : 0 ≤ D := by rw [hD]; linarith [(series_bd H j).2.2]
    rw [← hX, show (p j 1 - p e 1) ^ 2 = D ^ 2 by rw [hD]; ring] at h5
    rw [← hX, ← hY] at c1
    rw [← hY] at c2 ⊢
    have hX0 : 0 < X := by rw [hX]; linarith
    have hY0 : 0 < Y := by linarith
    have e3 : 2 * (X * L) ≤ 3 * (Y * L) := by nlinarith
    have e4 : Y * Y ≤ Y * L := mul_le_mul_of_nonneg_left (by linarith) hY0.le
    have key : ∀ δ : ℝ, 0 ≤ δ → 3 * δ ≤ X → p j 1 - δ ≤ x 1 → (x 1 - p e 1) ^ 2 ≤ Y * (16 * L - Y) := by
      intro δ d0 d1 d2
      have e1 : (x 1 - p e 1) ^ 2 ≤ (D + δ) ^ 2 := by
        rw [show (x 1 - p e 1) ^ 2 = (p e 1 - x 1) ^ 2 by ring]
        exact pow_le_pow_left₀ (by linarith) (by rw [hD]; linarith) 2
      have e2 : δ ^ 2 ≤ X * X := by nlinarith
      nlinarith [sq_nonneg (D - δ)]
    rcases h4 with h4 | h4 | ⟨A, B, q1, q0, q2, q3, q4⟩
    · exact key 0 le_rfl (by linarith) (by linarith)
    · have h6 := h4 e fun h => by rw [h] at s2; exact lt_irrefl _ s2
      rw [c3, ← hX] at h6
      exact key (X / 3) (by linarith) (by linarith) (by linarith)
    · have h7 := circ_dist (y := p e) H.ho (q2.trans q3) q4
      rw [← hY] at h7
      obtain ⟨a1, a2, a3⟩ := series_bd H A
      obtain ⟨b1, b2, b3⟩ := series_bd H B
      have dA : 2 * (p A 1 - p e 1) ^ 2 ≤ 3 * (Y * L) := by
        have : (p A 1 - p e 1) ^ 2 ≤ D ^ 2 := by
          rw [show (p A 1 - p e 1) ^ 2 = (p e 1 - p A 1) ^ 2 by ring]
          exact pow_le_pow_left₀ (by linarith) (by rw [hD]; linarith) 2
        nlinarith [mul_pos hX0 hX0]
      rw [show x 1 - p e 1 = p A 1 - p e 1 + (x 1 - p A 1) by ring]
      rcases le_total (o * p e 0 - o * p A 0) (o * p e 0 - o * p B 0) with g | g
      · obtain ⟨g1, g2⟩ := arc_between h7 g
        exact series_short_arith (by rw [h7]; ring) a1 g1 g2 (b2.trans hL) dA
      · obtain ⟨g1, g2⟩ := arc_between (arc_swap h7) g
        exact series_short_arith (by rw [h7]; ring) b1 g1 g2 (a2.trans hL) dA
  | long a b hl hab _ _ _ hx _ _ hd _ =>
    have h7 := circ_dist (y := p e) H.ho hab hx
    rw [radius_of hab] at hd
    obtain ⟨a1, a2, a3⟩ := series_bd H a
    obtain ⟨b1, b2, b3⟩ := series_bd H b
    have hw : ((p b 0 - p a 0) / 3) ^ 2 ≤ (x 1 - p a 1) ^ 2 := by
      rw [show (x 1 - p a 1) ^ 2 = (p a 1 - x 1) ^ 2 by ring]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have N0 : o * p e 0 - o * p j 0 ≤ N → 0 ≤ N := fun h => by linarith
    -- the far robot of the pair is near, or in the disc
    have far : ∀ i, 0 < o * p e 0 - o * p i 0 → o * p e 0 - o * p i 0 ≤ N ∨
        (p i 1 - p e 1) ^ 2 ≤ (o * p e 0 - o * p i 0) * (L - (o * p e 0 - o * p i 0)) := fun i hi => by
      by_cases ie : i = e
      · rw [ie] at hi; exact absurd hi (by linarith)
      by_cases jf : i = f
      · right; rw [jf, H.lev, sub_self]
        have := mul_nonneg (show 0 ≤ o * p e 0 - o * p f 0 by linarith)
          (show 0 ≤ L - (o * p e 0 - o * p f 0) by linarith)
        linarith
      exact hall i ie jf
    unfold InD
    have hne : o * p a 0 ≠ o * p b 0 := fun h => by
      rcases H.ho with ho | ho <;> rw [ho] at h <;> linarith
    have go : ∀ l h : Fin n, p l 1 = p a 1 → p h 1 = p a 1 → o * p e 0 - o * p l 0 < o * p e 0 - o * p h 0 →
        (x 1 - p a 1) ^ 2 = ((o * p e 0 - o * p l 0) - (o * p e 0 - o * x 0)) * ((o * p e 0 - o * x 0) - (o * p e 0 - o * p h 0)) →
        ((o * p e 0 - o * p h 0 - (o * p e 0 - o * p l 0)) / 3) ^ 2 ≤ (x 1 - p a 1) ^ 2 →
        o * p e 0 - o * x 0 ≤ 4 / 3 * N ∨ (x 1 - p e 1) ^ 2 ≤ (o * p e 0 - o * x 0) * (16 * L - (o * p e 0 - o * x 0)) := by
      intro l h e1 e2 hlh e3 e4
      obtain ⟨l1, -, -⟩ := series_bd H l
      obtain ⟨-, h2, -⟩ := series_bd H h
      obtain ⟨g1, g2⟩ := arc_between e3 hlh.le
      rcases far h (by linarith) with h5 | h5
      · left; linarith
      · right
        rw [show x 1 - p e 1 = p h 1 - p e 1 + (x 1 - p a 1) by rw [e2]; ring]
        exact series_long_arith (by rw [e3]; ring) l1 hlh g1 (h2.trans hL) e4 h5
    have sq : ∀ u v : ℝ, ((o * p e 0 - o * u - (o * p e 0 - o * v)) / 3) ^ 2 = ((u - v) / 3) ^ 2 := fun u v => by
      rcases H.ho with ho | ho <;> rw [ho] <;> ring
    rcases lt_or_gt_of_ne hne with g | g
    · exact go b a hl.symm rfl (by linarith) (arc_swap h7) (by
        rw [sq, show ((p a 0 - p b 0) / 3) ^ 2 = ((p b 0 - p a 0) / 3) ^ 2 by ring]; exact hw)
    · exact go a b rfl hl.symm (by linarith) h7 (by rw [sq]; exact hw)

end Round

/-! ## A later series -/

section Series

variable {n m : ℕ} {col : Fin n → Fin m} {o : ℝ} {e f : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n}
  {t T u k : ℕ}

/-- **Where the robots are after some landings outside.**  From `t` to `T` the ends stay level and above all others, `e` keeps its place and
`f` never goes inside.  If at `t` all robots below are at most `N` from the column of `e`, then at `T`, after `S` rounds with a
landing outside, each is at most `(4 / 3) ^ S N` from it, or in the disc over `e` with `16 ^ S` times the distance of the ends. -/
theorem series_split (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (htT : t ≤ T) (H : ∀ r, t ≤ r → r ≤ T → Pair o (c r) e f)
    (hf : ∀ r, t ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0) (he : ∀ r, t ≤ r → r ≤ T → c r e = c t e) {N : ℝ}
    (h0 : ∀ j, j ≠ e → j ≠ f → o * c t e 0 - o * c t j 0 ≤ N) : ∀ j, j ≠ e → j ≠ f →
      o * c T e 0 - o * c T j 0 ≤ (4 / 3) ^ strays c e f t T * N ∨
        InD o (c T e) (16 ^ strays c e f t T * (o * c T e 0 - o * c T f 0)) (c T j) := by
  induction T, htT using Nat.le_induction with
  | base => exact fun j a b => Or.inl (by simpa [strays] using h0 j a b)
  | succ T h ih =>
    intro j je jf
    have ih := ih (fun r a b => H r a (by omega)) (fun r a b => hf r a (by omega)) fun r a b => he r a (by omega)
    have hP := H T h (by omega)
    have hP' := H (T + 1) (by omega) le_rfl
    have ee : c (T + 1) e = c T e := (he (T + 1) (by omega) le_rfl).trans (he T h (by omega)).symm
    have hfT := hf T h (by omega)
    have pos : 0 ≤ o * c T e 0 - o * c (T + 1) j 0 := by
      have := (hP'.strict je jf).2; rw [ee] at this; linarith
    have hlt := hP.lt
    obtain ⟨S, hS⟩ : ∃ S, S = strays c e f t T := ⟨_, rfl⟩
    have p1 : (1 : ℝ) ≤ 16 ^ S := one_le_pow₀ (by norm_num)
    rw [strays_succ c e f h, ee]
    rw [← hS] at ih ⊢
    by_cases hSt : Stray c e f T
    · obtain ⟨s, hs, es⟩ := hr.step T
      rw [ite_eq_left hSt]
      have h1 := series_round (col := col) (τ := σ T) hχ (hr.inj T) hP hs
        (L := 16 ^ S * (o * c T e 0 - o * c T f 0)) (by nlinarith) ih je jf
      rw [← es] at h1
      refine h1.imp (fun h1 => ?_) fun h1 => h1.mono pos ?_
      · rw [pow_succ]; linarith
      · rw [pow_succ]; nlinarith
    · rw [ite_eq_right hSt, add_zero]
      by_cases hj : c (T + 1) j = c T j
      · rw [hj] at pos ⊢
        exact (ih j je jf).imp id fun h1 => h1.mono pos (by nlinarith)
      · right
        have h1 : Cap (c T e) (c T f) (c (T + 1) j) := by
          by_contra hno; exact hSt ⟨j, je, jf, hj, hno⟩
        rw [inD_iff hP.ho] at h1
        exact h1.mono pos (by nlinarith)

/-- **What a blind end knows of one robot.**  In round `t` the end `e` is active and stays.  If robot `i` is at most `4 ^ k` times
further from the column of `e` than every other robot below, then it is in the disc over `e` with `4 ^ k` times the width. -/
theorem series_blind (hr : Run (step5 χ) col σ c) (H : Pair o (c t) e f) (ha : e ∈ σ t) (hstay : c (t + 1) e = c t e)
    {i : Fin n} (ie : i ≠ e) (jf : i ≠ f)
    (hk : ∀ j, j ≠ e → j ≠ f → o * c t e 0 - o * c t i 0 ≤ 4 ^ k * (o * c t e 0 - o * c t j 0)) :
    InD o (c t e) (4 ^ k * (o * c t e 0 - o * c t f 0)) (c t i) := by
  obtain ⟨s, hs, es⟩ := hr.step t
  have h1 := (pair_round (χ := χ) (col := col) (hr.inj t) H hs ha).1 (by rw [← es]; exact hstay)
  have hlt := H.lt
  have hp : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  obtain ⟨W, hW⟩ : ∃ W, W = o * c t e 0 - o * c t f 0 := ⟨_, rfl⟩
  have hW0 : 0 < W := by linarith
  rw [← hW]
  by_contra hno
  have oo : o * o = 1 := by rcases H.ho with h | h <;> rw [h] <;> norm_num
  obtain ⟨y, y0⟩ : ∃ y : P, o * y 0 = o * c t e 0 - 4 ^ k * W := by
    refine ⟨!₂[o * (o * c t e 0 - 4 ^ k * W), 0], ?_⟩
    show o * (o * (o * c t e 0 - 4 ^ k * W)) = _
    rw [← mul_assoc, oo, one_mul]
  obtain ⟨w, w1, w2, w3, w4⟩ := blind_hider (hr.inj t) H h1 ie jf (y := y) (by rw [y0]; nlinarith) (by
    rw [inD_iff H.ho, y0, sub_sub_cancel]; exact hno)
  rw [y0, sub_sub_cancel, ← hW] at w4
  have := mul_le_mul_of_nonneg_right (hk w w1 w2) hW0.le
  linarith

theorem series_strays_add (c : ℕ → Config n) (e f : Fin n) {a b d : ℕ} (h : a ≤ b) (h' : b ≤ d) :
    strays c e f a b + strays c e f b d = strays c e f a d := by
  unfold strays
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.sum_Ico_consecutive _ h h']

/-- **How often the other end goes out in a later series, whoever lands outside and whenever** (`later_count_all` without `hq`).  The end
`e` went out in round `u` and then keeps its place, the ends stay level and above all others, `f` never goes inside, and `[t, s)` is
an epoch after round `u`.  Then from `s` to `T` the end `f` goes out at most `2` times, once more for each round before `s` with a
short risky move, twice more for each round before `s` with a landing outside, and once more for each such round from `s` on.  If somebody is
outside at `T`, it is one less. -/
theorem series_count (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hu : Pair o (c u) e f) (hw : o * c u e 0 < o * c (u + 1) e 0)
    (H : ∀ r, u + 1 ≤ r → r ≤ T → Pair o (c r) e f) (hf : ∀ r, u ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0)
    (he : ∀ r, u + 1 ≤ r → r ≤ T → c r e = c (u + 1) e) {s : ℕ} (hE : RoundEpoch σ t s) (hut : u + 1 ≤ t) (hsT : s ≤ T) :
    outs c f s T ≤ shifts c e f (u + 1) s + 2 + 2 * strays c e f (u + 1) s + strays c e f s T ∧
      ((∃ d, d ≠ e ∧ d ≠ f ∧ ¬ Cap (c T e) (c T f) (c T d)) →
        outs c f s T ≤ shifts c e f (u + 1) s + 1 + 2 * strays c e f (u + 1) s + strays c e f s T) := by
  obtain ⟨r, r1, r2, r3⟩ := hE.2 e
  have h4 := wide_four hr hu hw
  have h5 := hu.lt
  have hPr := H r (by omega) (by omega)
  have far := columns_far_all (T := r) hχ hr hu hw (fun r' a b => H r' a (by omega)) (fun r' a b => hf r' a (by omega))
    (fun r' a b => he r' a (by omega)) r (by omega) le_rfl
  have er := he r (by omega) (by omega)
  obtain ⟨V, hV⟩ : ∃ V, V = o * c (u + 1) e 0 - o * c u f 0 := ⟨_, rfl⟩
  have hV0 : 0 < V := by linarith
  have split := series_split (N := 13 / 12 * V) hχ hr (show u + 1 ≤ r by omega) (fun r' a b => H r' a (by omega))
    (fun r' a b => hf r' (by omega) (by omega)) (fun r' a b => he r' a (by omega)) fun j je jf => by
      have := (first_columns (run_rounds hχ hr u) hu je jf).2
      linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = shifts c e f (u + 1) r := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = strays c e f (u + 1) r := ⟨_, rfl⟩
  have hQs : Q ≤ shifts c e f (u + 1) s := by
    rw [hQ]; unfold shifts
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico le_rfl (by omega)))
  have hS1 := series_strays_add c e f (show u + 1 ≤ r by omega) (show r ≤ s by omega)
  have hS2 := series_strays_add c e f (show r ≤ s by omega) hsT
  rw [← hQ, ← hV] at far
  rw [← hS] at split hS1
  have hlt := hPr.lt
  have start : ∀ i, i ≠ e → i ≠ f → InD o (c r e) (4 ^ (Q + 2 + 2 * S) * (o * c r e 0 - o * c r f 0)) (c r i) := by
    intro i ie jf
    have e4 : (4 : ℝ) ^ (Q + 2 + 2 * S) = 4 ^ Q * 16 * 16 ^ S := by
      rw [pow_add, pow_add, pow_mul]; norm_num
    have a1 : (1 : ℝ) ≤ 4 ^ Q := one_le_pow₀ (by norm_num)
    have a2 : (0 : ℝ) < 16 ^ S := by positivity
    rcases split i ie jf with h1 | h1
    · refine series_blind hr hPr r3 ((he (r + 1) (by omega) (by omega)).trans er.symm) ie jf fun j j1 j2 => h1.trans ?_
      have h7 := far j j1 j2
      rw [← er] at h7
      have a3 : ((4 : ℝ) / 3) ^ S ≤ 16 ^ S := pow_le_pow_left₀ (by norm_num) (by norm_num) S
      have a4 : (1 : ℝ) ≤ 4 ^ Q * (2 / 3) ^ Q := by rw [← mul_pow]; exact one_le_pow₀ (by norm_num)
      have b1 : V ≤ 4 ^ Q * (9 * (o * c r e 0 - o * c r j 0)) := by
        have b2 := mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ 4 ^ Q by positivity)
        have b3 := mul_le_mul_of_nonneg_left a4 hV0.le
        linarith
      rw [e4]
      calc (4 / 3) ^ S * (13 / 12 * V) ≤ 16 ^ S * (13 / 12 * V) := mul_le_mul_of_nonneg_right a3 (by linarith)
        _ ≤ 16 ^ S * (16 / 9 * (4 ^ Q * (9 * (o * c r e 0 - o * c r j 0)))) :=
          mul_le_mul_of_nonneg_left (by linarith) a2.le
        _ = _ := by ring
    · refine h1.mono (by have := (hPr.strict ie jf).2; linarith) (mul_le_mul_of_nonneg_right ?_ (by linarith))
      rw [e4]; nlinarith
  obtain ⟨J, hJ, hD⟩ := out_le_strays (T := T) hχ hr (show r ≤ T by omega) (fun r' a b => H r' (by omega) b)
    (fun r' a b => hf r' (by omega) b) (fun r' a b => (he r' (by omega) b).trans er.symm) start
  have mono : outs c f s T ≤ outs c f r T := by
    unfold outs
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico (by omega) le_rfl))
  refine ⟨by omega, fun ⟨d, d1, d2, d3⟩ => ?_⟩
  have : J ≠ 0 := fun h => d3 (by
    have := hD d d1 d2
    rwa [h, pow_zero, one_mul, ← inD_iff (H T (by omega) le_rfl).ho] at this)
  omega

end Series

end

end MobilityMatters.Survey.Separation.Opaque.FiveSeries
