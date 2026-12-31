module

public import MobilityMatters.Survey.Separation.Opaque.FiveWidenings
public import MobilityMatters.Survey.Separation.Opaque.FiveDistinct

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: a robot that sees neither end can move, and what it costs

Hub task #7151, on **our** revised program (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the algorithm as printed,
for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the widenings belong to Lemma 3, pp. 18-19).  The
question is hypothesis `hdm` of `FiveWidenings.later_count`: a robot `d` outside the disc that sees neither end stays.
**It is false in runs (`blind_moves`).  A round in which somebody lands outside the disc, blind or not, costs at most one widening
(`out_le_strays`).**  So `later_count_all` does without `hdm`, but it assumes instead that nobody lands outside the disc
until the end `s` of the first epoch; `blind_moves` does not satisfy this for `u = 0`, and only `out_le_strays` covers such a run.  `Wides5`, `Leaves5`, `Quiet5`, `Lifts5`, `Relays5`, `Answers5` stay OPEN and are
not used.  `Widenings5` is FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.  `FlagBack5` is FALSE (`FiveFlagFive.fiveFlagFive_not`, PROVED, no hypothesis; hub task #7346: five robots, two colours).  No survey row is booked.

| source | Lean name | status |
|---|---|---|
| question 1: a blind robot outside the disc moves in a run | `blind_moves` | PROVED, hypothesis: `Chooser χ` (every one); 7 robots, one colour, the start is round `0` |
| its two rounds | `ex0_far`, `ex1_blind`, `ex1_down` | PROVED, hypothesis for the last: `Chooser χ` |
| where one round can bring a robot below level ends | `landing` | PROVED, hypotheses: `Chooser χ`, distinct robots, signs `1` or `-1`, `Pair` (the two are the ends, level, all others lower), all robots below in the disc over `e` with a width `L` at least the distance of the ends; then in the one with `4 L` |
| an end goes out only if a robot is outside the disc | `out_outside` | PROVED for every choice, hypotheses: distinct robots, signs `1` or `-1`, `Pair` |
| the widenings against the landings outside | `out_le_strays` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair` in all rounds from `t` to `T`, `e` keeps its place, `f` never goes inside, at `t` all robots below are in the disc with `4 ^ k` times the width |
| the same from a state with all robots in the disc | `settled_out` | PROVED, the same hypotheses with `k = 0` |
| what a blind end knows of all robots | `blind_inD` | PROVED, hypotheses: `Run`, `Pair`, `e` is active and stays, no robot outside is more than `4 ^ k` times further from the column of `e` than another robot below |
| question 3: no long move ends near an end | `dist_step` | PROVED, hypotheses: those of `landing` without the disc; all columns at least `μ` from that of `e`, and `9 μ` at most the distance of the ends |
| after its own widening an end stays far from all columns, also with long moves | `columns_far_all` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair` in round `u` and from `u + 1` to `T`, `e` went out in round `u` and then keeps its place, `f` never goes inside |
| the count of a later series without `hdm` and without the hypothesis on long moves | `later_count_all` | PROVED, hypotheses: those of `columns_far_all`; `[t, s)` is an epoch after round `u`, `s ≤ T`; until `s` nobody lands outside the disc (`Stray`) |
| question 2: that such moves come again and again | no name | NOT DECIDED: not found by the search, not excluded here |
| the bound on the moves of the ends (Lemma 3, pp. 18-19, for our `step5`) | `RevisedFive.Widenings5` | FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.  Not used |
| the all-choices six-robot bound on our `step5`: `Goal3` within `K` epochs from every start (Lemma 3, pp. 18-19; Theorem 1, p. 23) | `∀ χ, Chooser χ → FiveCircleFlagGoal χ 6 K` (for every `K`) | FALSE as a statement for every choice and every `K` (`SixGoalEndsThree.sixGoalEndsThree_goal`, PROVED, no hypothesis): one `χ` with `Chooser χ` has `¬ FiveCircleFlagGoal χ 6 K` for every `K`; it does not refute other individual choices.  Not used |
| the flag back on the semicircle | `FiveWidenings.FlagBack5` | FALSE (`FiveFlagFive.fiveFlagFive_not`, PROVED, no hypothesis; hub task #7346: five robots, two colours), not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## Question 1: yes

The start has the ends `(-2, 0)`, `(1, 0)`, the level pair `(-1, -19/2)`, `(1/2, -19/2)`, the robots `(-93/100, -99/10)`,
`(1/40, -39/4)` and `d = (0, -10)`.  In round `0` only the left end is active.  It sees all others and goes out to `(-93, 0)`.  Now the
fifth and the sixth robot are exactly on the ways from `d` to the two ends.  So `d` sees only these two and the level pair; it is outside
the disc over the ends and inside the one over the pair, and in round `1` it goes down onto the circle over the pair.  It is still
outside the disc over the ends.  All hypotheses of `later_count` on the ends and on `d` hold for `u = 0`, `T = 2`, except `hdm`.
The level pair is there at the start.  No claim is made that a run brings two robots to one level later.

## Why it costs at most one widening

Let all robots below be in the disc over `e` with the width `L`.  By `FiveDistinct.Kind5` a robot that moves ends on a circle over two
level robots, or goes up, or goes down by less than a third of the way to any other column.  In each case it is in the disc with the
width `4 L`, whether it saw an end or not (`landing`).  A widening makes the distance of the ends at least four times as long.  So count
by `J`: all robots below are in the disc with `4 ^ J` times the distance of the ends.  A round with a landing outside raises `J` by at
most one, a widening lowers it by one, and with `J = 0` nobody goes out.  Several robots that land outside in the same round
cost together only one widening, and the level pair may itself be outside.

## Question 3: long moves do not come near an end

A long move ends at least `2 / 3` of the radius below the level of its pair (`Kind5.long`; the chart of the stages 3 to 5 is bent,
`RevisedThree.warp`).  Over the two true ends such a place is at least a ninth of their distance away from both columns; over another
pair it is strictly between two robots.  So the fear in the docstring of `FiveWidenings`, a grid place nearer to the column of the
blind end by a factor of the order of `(n m) ^ 2`, does not apply to this program, and long moves cost nothing in `later_count_all`.

## What is left for a later series

(1) A bound on the number of rounds with a landing outside (`strays`), and on those with a short risky move (`shifts`: on
the circle, or without an end in sight), in the sum over all series.  (2) The hypothesis that nobody lands outside until `s`.
Not covered as before: the first series, robots on the level of the ends, and ends that go inside.

## The search (scratch program, 1500 bits, equality to 250 digits, **not exact arithmetic**; weak evidence)

`ownscratch/lane6/t7151/mirror.py`, about 20 CPU-minutes, 9021 starts with 7 to 10 robots and 1 to 4 colours (a run has every
colour on two robots, so one colour for each robot is not admitted).  All starts are states of round `0`, 1058 of them one widening
before the planted picture (in 360 more the end did not go to the planned place, and no run was made); ways and levels are solved for, not hit by chance.
* A blind robot outside the disc moves at once in 3366 starts.  **In no run did a second blind move follow**, of the same or another robot, though
  some starts had a second level pair behind the first.  At most 2 epochs had a widening.
* No long move over the two true ends came nearer to a column of them than a ninth of their distance.
* CONTROL: with the starts of #7147 the same program finds the first turn of an end in all 23239 starts.
* CHOICES: four ways (aimed at ways and levels, random, the half first, aimed at global targets), drawn anew in each round, so no fixed
  `Chooser`; `chooseTwo` itself was not run.
* CUT OFF: one schedule for each start; a run ends when a robot below reaches the level of the ends or an end leaves it; states before
  the planted picture were searched only one round back.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveMirror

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
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (Kind5 dest5_kind keepsDistinct_step5)

noncomputable section

open Classical

/-! ## The disc over an end and a width -/

section Landing

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o : ℝ} {e f j : Fin n} {χ : Choice}

/-- `z` is in the disc over the end `a` of the side `o` and the place on its level at the distance `L` further in. -/
def InD (o : ℝ) (a : P) (L : ℝ) (z : P) : Prop :=
  (z 1 - a 1) ^ 2 ≤ (o * a 0 - o * z 0) * (L - (o * a 0 - o * z 0))

theorem inD_iff (ho : o = 1 ∨ o = -1) (x y z : P) : Cap x y z ↔ InD o x (o * x 0 - o * y 0) z := by
  rw [cap_sign ho]; unfold InD
  rw [show o * x 0 - o * y 0 - (o * x 0 - o * z 0) = o * z 0 - o * y 0 by ring]

theorem InD.mono {a z : P} {L L' : ℝ} (h : InD o a L z) (hx : 0 ≤ o * a 0 - o * z 0) (hL : L ≤ L') : InD o a L' z := by
  unfold InD at *
  have := mul_le_mul_of_nonneg_left hL hx
  linarith

theorem arc_between {m X Xa Xb : ℝ} (h : m ^ 2 = (Xa - X) * (X - Xb)) (hab : Xa ≤ Xb) : Xa ≤ X ∧ X ≤ Xb := by
  constructor <;> by_contra hno
  · have := mul_neg_of_pos_of_neg (show 0 < Xa - X by linarith) (show X - Xb < 0 by linarith)
    nlinarith [sq_nonneg m]
  · have := mul_neg_of_neg_of_pos (show Xa - X < 0 by linarith) (show 0 < X - Xb by linarith)
    nlinarith [sq_nonneg m]

theorem arc_swap {m X Xa Xb : ℝ} (h : m ^ 2 = (Xa - X) * (X - Xb)) : m ^ 2 = (Xb - X) * (X - Xa) := by rw [h]; ring

theorem arc_deep {da m X Xa Xb L : ℝ} (h : m ^ 2 = (Xa - X) * (X - Xb)) (hab : Xa ≤ Xb) (a0 : 0 ≤ Xa) (hb : Xb ≤ L)
    (ha : da ^ 2 ≤ Xa * L) : (da + m) ^ 2 ≤ X * (4 * L - X) := by
  obtain ⟨h1, h2⟩ := arc_between h hab
  have h3 : m ^ 2 ≤ (X - Xa) * L := by
    rw [h]; nlinarith [mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ L - (Xb - X) by linarith)]
  have h4 : X * X ≤ X * L := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h5 : 0 ≤ X * L := mul_nonneg (by linarith) (by linarith)
  nlinarith [sq_nonneg (da - m)]

/-- What every robot, also an end, satisfies if all others are in the disc of the width `L`. -/
theorem robot_bd (H : Pair o p e f) {L : ℝ} (hL : o * p e 0 - o * p f 0 ≤ L)
    (hall : ∀ i, i ≠ e → i ≠ f → InD o (p e) L (p i)) (i : Fin n) :
    0 ≤ o * p e 0 - o * p i 0 ∧ o * p e 0 - o * p i 0 ≤ L ∧ (p i 1 - p e 1) ^ 2 ≤ (o * p e 0 - o * p i 0) * L ∧
      p i 1 ≤ p e 1 := by
  have hlt := H.lt
  by_cases ie : i = e
  · rw [ie]; refine ⟨by linarith, by linarith, by simp, le_rfl⟩
  by_cases jf : i = f
  · rw [jf]
    refine ⟨by linarith, hL, ?_, H.lev.le⟩
    rw [H.lev, sub_self]
    have := mul_nonneg (show 0 ≤ o * p e 0 - o * p f 0 by linarith) (show 0 ≤ L by linarith)
    linarith
  obtain ⟨s1, s2⟩ := H.strict ie jf
  have h := hall i ie jf
  unfold InD at h
  exact ⟨by linarith, by linarith, by nlinarith [sq_nonneg (o * p e 0 - o * p i 0)], (H.low i ie jf).le⟩

theorem mid_not_outer (H : Pair o p e f) (je : j ≠ e) (jf : j ≠ f) : ¬ Outer 1 p j ∧ ¬ Outer (-1) p j := by
  obtain ⟨s1, s2⟩ := H.strict je jf
  constructor <;> intro h <;> have a := h.le e <;> have b := h.le f <;> rcases H.ho with ho | ho <;> rw [ho] at s1 s2 <;> linarith

/-- The kind of the round of one robot. -/
theorem kind_step (hχ : Chooser χ) (hp : Function.Injective p) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (j : Fin n) : Kind5 m p col j (step5 χ n m col τ s p j) := by
  show Kind5 m p col j (stepOf (revisedFive χ) col τ s p j)
  unfold stepOf
  split_ifs
  · exact dest5_kind (Fin.pos (col j)) hχ hp (hs j) j
  · exact .stay rfl

/-- The columns of a short move of a robot between the ends. -/
theorem short_cols (H : Pair o p e f) (je : j ≠ e) (jf : j ≠ f) {x : P}
    (h1 : ∀ r, p r 0 ≠ p j 0 → |x 0 - p j 0| < |p r 0 - p j 0| / 3) :
    2 * (o * p e 0 - o * p j 0) ≤ 3 * (o * p e 0 - o * x 0) ∧ o * p e 0 - o * x 0 ≤ o * p e 0 - o * p f 0 ∧
      |p e 0 - p j 0| = o * p e 0 - o * p j 0 := by
  obtain ⟨s1, s2⟩ := H.strict je jf
  have a := h1 e fun h => by rw [h] at s2; exact lt_irrefl _ s2
  have b := h1 f fun h => by rw [h] at s1; exact lt_irrefl _ s1
  rcases H.ho with ho | ho <;> rw [ho] at s1 s2 ⊢
  · rw [abs_of_pos (show 0 < p e 0 - p j 0 by linarith)] at a ⊢
    rw [abs_of_neg (show p f 0 - p j 0 < 0 by linarith)] at b
    obtain ⟨a1, a2⟩ := abs_lt.1 a
    obtain ⟨b1, b2⟩ := abs_lt.1 b
    refine ⟨by linarith, by linarith, by ring⟩
  · rw [abs_of_neg (show p e 0 - p j 0 < 0 by linarith)] at a ⊢
    rw [abs_of_pos (show 0 < p f 0 - p j 0 by linarith)] at b
    obtain ⟨a1, a2⟩ := abs_lt.1 a
    obtain ⟨b1, b2⟩ := abs_lt.1 b
    refine ⟨by linarith, by linarith, by ring⟩

/-- A circle over two level robots, in distances to the column of `e`. -/
theorem circ_dist (ho : o = 1 ∨ o = -1) {a b x y : P} (hab : a 0 < b 0) (h : OnCirc a b x) :
    (x 1 - a 1) ^ 2 = ((o * y 0 - o * a 0) - (o * y 0 - o * x 0)) * ((o * y 0 - o * x 0) - (o * y 0 - o * b 0)) := by
  rw [(onCirc_iff hab).1 h]
  rcases ho with rfl | rfl <;> ring

theorem circ_lands (H : Pair o p e f) {L : ℝ} (hL : o * p e 0 - o * p f 0 ≤ L)
    (hall : ∀ i, i ≠ e → i ≠ f → InD o (p e) L (p i)) {a b : Fin n} (hl : p a 1 = p b 1) (hab : p a 0 < p b 0) {x : P}
    (hx : OnCirc (p a) (p b) x) : InD o (p e) (4 * L) x := by
  obtain ⟨a1, a2, a3, -⟩ := robot_bd H hL hall a
  obtain ⟨b1, b2, b3, -⟩ := robot_bd H hL hall b
  have h := circ_dist (y := p e) H.ho hab hx
  unfold InD
  rcases le_total (o * p e 0 - o * p a 0) (o * p e 0 - o * p b 0) with h1 | h1
  · have := arc_deep h h1 a1 b2 a3
    rwa [show p a 1 - p e 1 + (x 1 - p a 1) = x 1 - p e 1 by ring] at this
  · rw [← hl] at b3
    have := arc_deep (arc_swap h) h1 b1 a2 b3
    rwa [show p a 1 - p e 1 + (x 1 - p a 1) = x 1 - p e 1 by ring] at this

/-- **A landing costs at most one widening**: if all robots below level ends `e`, `f` are in the disc over `e` with the width
`L`, at least the distance of the ends, then after one round, for every choice, they are in the one with the width `4 L`. -/
theorem landing (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) {L : ℝ} (hL : o * p e 0 - o * p f 0 ≤ L)
    (hall : ∀ i, i ≠ e → i ≠ f → InD o (p e) L (p i)) (je : j ≠ e) (jf : j ≠ f) :
    InD o (p e) (4 * L) (step5 χ n m col τ s p j) := by
  obtain ⟨n1, n2⟩ := mid_not_outer H je jf
  obtain ⟨s1, s2⟩ := H.strict je jf
  obtain ⟨-, -, d3, d4⟩ := robot_bd H hL hall j
  have hlow : step5 χ n m col τ s p j 1 ≤ p e 1 := by
    cases (round5 (col := col) hχ hp (σ := τ) hs).mid j n1 n2 with
    | stay h => rw [h]; exact d4
    | short _ h2 _ =>
      rcases h2 with h2 | h2
      · exact h2.trans d4
      · obtain ⟨c, -, h3⟩ := h2 1 (Or.inl rfl)
        exact h3.trans (robot_bd H hL hall c).2.2.2
    | long a b _ _ _ _ _ h _ => exact h.le.trans (robot_bd H hL hall a).2.2.2
  have K := kind_step (m := m) (col := col) hχ hp (τ := τ) hs j
  generalize step5 χ n m col τ s p j = x at K hlow
  cases K with
  | stay h => rw [h]; exact (hall j je jf).mono (by linarith) (by linarith)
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
    have key : ∀ δ : ℝ, 0 ≤ δ → 3 * δ ≤ o * p e 0 - o * p j 0 → p j 1 - δ ≤ x 1 → InD o (p e) (4 * L) x := by
      intro δ d0 d1 d2
      unfold InD
      obtain ⟨X, hX⟩ : ∃ X, X = o * p e 0 - o * p j 0 := ⟨_, rfl⟩
      obtain ⟨Y, hY⟩ : ∃ Y, Y = o * p e 0 - o * x 0 := ⟨_, rfl⟩
      obtain ⟨D, hD⟩ : ∃ D, D = p e 1 - p j 1 := ⟨_, rfl⟩
      have h5 := hall j je jf
      unfold InD at h5
      rw [← hX, show (p j 1 - p e 1) ^ 2 = D ^ 2 by rw [hD]; ring] at h5
      rw [← hX] at c1 d1
      rw [← hY] at c1 c2 ⊢
      have hX0 : 0 < X := by rw [hX]; linarith
      have e1 : (x 1 - p e 1) ^ 2 ≤ (D + δ) ^ 2 := by
        rw [show (x 1 - p e 1) ^ 2 = (p e 1 - x 1) ^ 2 by ring]
        exact pow_le_pow_left₀ (by linarith) (by rw [hD]; linarith) 2
      have hL0 : 0 < L := by linarith
      have e2 : δ ^ 2 ≤ X * X := by nlinarith
      have e3 : 2 * (X * L) ≤ 3 * (Y * L) := by nlinarith
      have e4 : Y * Y ≤ Y * L := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith [sq_nonneg (D - δ)]
    rcases h4 with h4 | h4 | ⟨A, B, q1, -, q2, q3, q4⟩
    · exact key 0 le_rfl (by linarith) (by linarith)
    · have h5 := h4 e fun h => by rw [h] at s2; exact lt_irrefl _ s2
      rw [c3] at h5
      exact key ((o * p e 0 - o * p j 0) / 3) (by linarith) (by linarith) (by linarith)
    · exact circ_lands H hL hall q1 (q2.trans q3) q4
  | long a b hl hab _ _ _ hx _ _ _ _ => exact circ_lands H hL hall hl hab hx

/-- **No long move ends near an end, and a short one keeps two thirds of the distance.**  If the columns of all robots below are at
least `μ` from that of `e`, and `9 μ` is at most the distance of the ends, then after a round the column of `j` is at least
`μ` away, or the move was short and two thirds of the distance are left. -/
theorem dist_step (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) {μ : ℝ} (hμ : 9 * μ ≤ o * p e 0 - o * p f 0)
    (hall : ∀ i, i ≠ e → i ≠ f → μ ≤ o * p e 0 - o * p i 0) (je : j ≠ e) (jf : j ≠ f) :
    μ ≤ o * p e 0 - o * step5 χ n m col τ s p j 0 ∨ (j ∉ longs p (step5 χ n m col τ s p) ∧
      2 * (o * p e 0 - o * p j 0) ≤ 3 * (o * p e 0 - o * step5 χ n m col τ s p j 0)) := by
  obtain ⟨s1, s2⟩ := H.strict je jf
  have K := kind_step (m := m) (col := col) hχ hp (τ := τ) hs j
  have hlt := H.lt
  have lng : (∀ r, p r 0 ≠ p j 0 → |step5 χ n m col τ s p j 0 - p j 0| < |p r 0 - p j 0| / 3) →
      j ∉ longs p (step5 χ n m col τ s p) := fun h1 h => by
    obtain ⟨-, -, -, r, r1, r2⟩ := Finset.mem_filter.1 h
    exact absurd (h1 r r1) (not_lt.2 r2)
  generalize step5 χ n m col τ s p j = x at K lng ⊢
  cases K with
  | stay h => left; rw [h]; exact hall j je jf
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
  | short _ h1 _ _ _ _ _ => exact Or.inr ⟨lng h1, (short_cols H je jf h1).1⟩
  | long a b hl hab _ _ _ hx _ _ hd _ =>
    left
    have h := circ_dist (y := p e) H.ho hab hx
    rw [radius_of hab] at hd
    have hw : ((p b 0 - p a 0) / 3) ^ 2 ≤ (x 1 - p a 1) ^ 2 := by
      rw [show (x 1 - p a 1) ^ 2 = (p a 1 - x 1) ^ 2 by ring]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hba : p a 0 ≠ p b 0 := hab.ne
    -- who is level with an end is the other end
    have two : ∀ {c d : Fin n}, p c 1 = p d 1 → p c 0 ≠ p d 0 → (c = e → d = f) ∧ (c = f → d = e) := by
      intro c d h1 h2
      constructor <;> rintro rfl <;> by_contra hne
      · by_cases h3 : d = c
        · rw [h3] at h2; exact h2 rfl
        · have := H.low d h3 hne; linarith
      · by_cases h3 : d = c
        · rw [h3] at h2; exact h2 rfl
        · have := H.low d hne h3; have := H.lev; linarith
    have wide : ∀ X W : ℝ, 0 < W → 9 * μ ≤ W → (W / 3) ^ 2 ≤ X * (W - X) → μ ≤ X := by
      intro X W w0 w1 w2
      have : W * W ≤ 9 * X * W := by nlinarith [sq_nonneg X]
      have := le_of_mul_le_mul_right this w0
      linarith
    have hW : 0 < o * p e 0 - o * p f 0 := by linarith
    have sq : ((p b 0 - p a 0) / 3) ^ 2 = ((o * p b 0 - o * p a 0) / 3) ^ 2 := by
      rcases H.ho with ho | ho <;> rw [ho] <;> ring
    rw [sq, h] at hw
    by_cases ae : a = e
    · have bf := (two hl hba).1 ae
      rw [ae, bf] at hw
      exact wide _ _ hW hμ (by nlinarith [hw])
    by_cases af : a = f
    · have be := (two hl hba).2 af
      rw [af, be] at hw
      exact wide _ _ hW hμ (by nlinarith [hw])
    have be : b ≠ e := fun h => af ((two hl.symm hba.symm).1 h)
    have bf : b ≠ f := fun h => ae ((two hl.symm hba.symm).2 h)
    have m1 := hall a ae af
    have m2 := hall b be bf
    rcases le_total (o * p e 0 - o * p a 0) (o * p e 0 - o * p b 0) with h1 | h1
    · exact m1.trans (arc_between h h1).1
    · exact m2.trans (arc_between (arc_swap h) h1).1

/-- **An end that goes out has a robot outside the disc**, in its frame. -/
theorem out_rule {q : Config n} (hm : 0 < m) (H : Pair o q e f)
    (hT : (o = -1 ∧ LeftTerm (q e) ((globalView col q e).image Prod.fst)) ∨
      (o = 1 ∧ RightTerm (q e) ((globalView col q e).image Prod.fst) ∧ ¬ LeftTerm (q e) ((globalView col q e).image Prod.fst)))
    (hout : o * q e 0 < o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0) :
    ∃ j, j ≠ e ∧ j ≠ f ∧ ¬ Cap (q e) (q f) (q j) := by
  have hfS : q f ∈ (globalView col q e).image Prod.fst := mem_vis.2 ⟨f, H.ne, H.sees, rfl⟩
  have hS : ((globalView col q e).image Prod.fst).Nonempty := ⟨_, hfS⟩
  have hc : (∀ y ∈ (globalView col q e).image Prod.fst, y 0 ≠ q e 0) ∧
      ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1 := by
    have hle : ∀ y ∈ (globalView col q e).image Prod.fst, y 1 ≤ q e 1 := fun y hy => by
      obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
      by_cases h : j = f
      · rw [h, H.lev]
      · exact (H.low j hj h).le
    refine ⟨fun y hy h => ?_, hle⟩
    have h2 := hle y hy
    obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
    rcases H.he j hj with h' | ⟨-, h'⟩
    · rw [h] at h'; exact lt_irrefl _ h'
    · linarith
  have hend : ∀ y ∈ (globalView col q e).image Prod.fst, -o * q f 0 ≤ -o * y 0 → y = q f := fun y hy h => by
    obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
    by_contra hne
    have hjf : j ≠ f := fun h => hne (by rw [h])
    rcases H.hf j hjf with h' | ⟨-, h'⟩
    · linarith
    · have := H.low j hj hjf; rw [H.lev] at h'; linarith
  have hlt := H.lt
  have pack : ∀ y ∈ (globalView col q e).image Prod.fst, y 1 < q e 1 → ¬ Cap (q e) (q f) y →
      ∃ j, j ≠ e ∧ j ≠ f ∧ ¬ Cap (q e) (q f) (q j) := fun y hy h1 h2 => by
    obtain ⟨j, hj, -, rfl⟩ := mem_vis.1 hy
    exact ⟨j, hj, fun h => by rw [h, H.lev] at h1; exact lt_irrefl _ h1, h2⟩
  unfold endRule5 at hout
  rw [ite_eq_left hc] at hout
  rcases hT with ⟨rfl, h⟩ | ⟨rfl, -, h⟩
  · obtain ⟨r1, r2⟩ := right_mem hS
    have hr : rightEnd ((globalView col q e).image Prod.fst) = q f := hend _ r1 (by linarith [r2 _ hfS])
    have hab : q e 0 < q f 0 := by linarith
    rw [ite_eq_left h, hr] at hout
    by_cases hW : Wide5 (q e) (q f) ((globalView col q e).image Prod.fst)
    · obtain ⟨-, y, hy, hy1, hy2⟩ := hW
      exact pack y hy hy1 fun h' => hy2 ((inDisc_iff hab).2 h')
    · rw [ite_eq_right hW] at hout
      unfold endDest3 at hout
      split_ifs at hout with hL
      · exact absurd hout (not_lt.2 (end_go hm (Or.inl ⟨rfl, rfl, rfl⟩) hab hL).1.le)
      · exact absurd hout (lt_irrefl _)
  · obtain ⟨r1, r2⟩ := left_mem hS
    have hr : leftEnd ((globalView col q e).image Prod.fst) = q f := hend _ r1 (by linarith [r2 _ hfS])
    have hab : q f 0 < q e 0 := by linarith
    rw [ite_eq_right h, hr] at hout
    by_cases hW : Wide5 (q f) (q e) ((globalView col q e).image Prod.fst)
    · obtain ⟨-, y, hy, hy1, hy2⟩ := hW
      rw [H.lev] at hy1
      refine pack y hy hy1 fun h' => hy2 ((inDisc_iff hab).2 ?_)
      unfold Cap at h'
      rw [H.lev]; linarith
    · rw [ite_eq_right hW] at hout
      unfold endDest3 at hout
      split_ifs at hout with hL
      · exact absurd hout (not_lt.2 (end_go hm (Or.inr ⟨rfl, rfl, rfl⟩) hab hL).1.le)
      · exact absurd hout (lt_irrefl _)

/-- **An end goes out only if a robot is outside the disc over the two ends**, for every choice. -/
theorem out_outside (hp : Function.Injective p) (H : Pair o p e f) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (h : o * p e 0 < o * step5 χ n m col τ s p e 0) :
    ∃ j, j ≠ e ∧ j ≠ f ∧ ¬ Cap (p e) (p f) (p j) := by
  by_cases hσ : e ∈ τ
  swap
  · rw [show step5 χ n m col τ s p e = p e from ite_eq_right hσ] at h; exact absurd h (lt_irrefl _)
  have hq := fl_inj (hs e) hp
  have G := H.flip (hs e)
  have hT : (o * s e = -1 ∧ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst)) ∨
      (o * s e = 1 ∧ RightTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst) ∧
        ¬ LeftTerm (fl (s e) p e) ((globalView col (fl (s e) p) e).image Prod.fst)) := by
    have h := G.he
    have hl := G.lt
    rcases G.ho with h1 | h1
    · rw [h1] at h hl
      refine Or.inr ⟨h1, (term_iff hq).2.2 h, fun h' => ?_⟩
      have := ((term_iff hq).1.1 h').le f
      linarith
    · rw [h1] at h
      exact Or.inl ⟨h1, (term_iff hq).1.2 h⟩
  have e1 : step5 χ n m col τ s p e = Program.flip (s e) (endRule5 (fl (s e) p e) (globalView col (fl (s e) p) e)
      ((globalView col (fl (s e) p) e).image Prod.fst)) := by
    have : step5 χ n m col τ s p e = Program.flip (s e) (rule5By χ (fl (s e) p e) (globalView col (fl (s e) p) e)) := by
      rw [← dest5 (hs e)]; exact ite_eq_left hσ
    rw [this]; unfold rule5By
    rw [ite_eq_left (hT.imp (fun h => h.2) fun h => h.2.1)]
  have e2 : ∀ x : ℝ, o * s e * (s e * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul (hs e) H.ho).2]
  rw [e1, flip_zero', ← mul_assoc] at h
  obtain ⟨j, j1, j2, j3⟩ := out_rule (col := col) (col e).pos G hT (by
    rw [show fl (s e) p e 0 = s e * p e 0 from flip_zero' _ _, e2]; exact h)
  refine ⟨j, j1, j2, fun h' => j3 ?_⟩
  have hss : s e * s e = 1 := by rcases hs e with h | h <;> rw [h] <;> norm_num
  unfold Cap at h' ⊢
  simp only [flip_zero', flip_one']
  calc _ ≤ _ := h'
    _ = s e * s e * ((p j 0 - p e 0) * (p f 0 - p j 0)) := by rw [hss, one_mul]
    _ = _ := by ring

end Landing

/-! ## The count -/

section Series

variable {n m : ℕ} {col : Fin n → Fin m} {o : ℝ} {e f d : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n}
  {t T u k : ℕ}

/-- In round `r` some robot below the ends moves and lands outside the disc over the places where the two ends are then. -/
def Stray (c : ℕ → Config n) (e f : Fin n) (r : ℕ) : Prop :=
  ∃ j, j ≠ e ∧ j ≠ f ∧ c (r + 1) j ≠ c r j ∧ ¬ Cap (c r e) (c r f) (c (r + 1) j)

/-- How many such rounds there are from `t` to `T - 1`. -/
def strays (c : ℕ → Config n) (e f : Fin n) (t T : ℕ) : ℕ := ((Finset.Ico t T).filter fun r => Stray c e f r).card

theorem strays_succ (c : ℕ → Config n) (e f : Fin n) (h : t ≤ T) :
    strays c e f t (T + 1) = strays c e f t T + if Stray c e f T then 1 else 0 := by
  unfold strays; rw [Finset.card_filter, Finset.card_filter, Finset.sum_Ico_succ_top h]

/-- In round `r` some robot below the ends makes a risky move that is not a long one. -/
def Shift (c : ℕ → Config n) (e f : Fin n) (r : ℕ) : Prop :=
  ∃ j, j ≠ e ∧ j ≠ f ∧ Risky c e f j r ∧ j ∉ longs (c r) (c (r + 1))

/-- How many such rounds there are from `t` to `T - 1`. -/
def shifts (c : ℕ → Config n) (e f : Fin n) (t T : ℕ) : ℕ := ((Finset.Ico t T).filter fun r => Shift c e f r).card

theorem shifts_succ (c : ℕ → Config n) (e f : Fin n) (h : t ≤ T) :
    shifts c e f t (T + 1) = shifts c e f t T + if Shift c e f T then 1 else 0 := by
  unfold shifts; rw [Finset.card_filter, Finset.card_filter, Finset.sum_Ico_succ_top h]

theorem Pair.swap {p : Config n} (H : Pair o p e f) : Pair (-o) p f e :=
  ⟨H.ho.symm.imp (fun h => by rw [h, neg_neg]) fun h => by rw [h], H.hf, by rw [neg_neg]; exact H.he, by linarith [H.lt],
    H.lev.symm, fun j a b => by rw [H.lev]; exact H.low j b a⟩

/-- **The widenings of `f` against the landings outside.**  From `t` to `T` the ends stay level and above all others, `e` keeps its
place and `f` never goes inside.  If at `t` all robots below are in the disc over `e` with `4 ^ k` times the distance of the ends,
then `f` goes out in at most `k` rounds more than there are rounds with a landing outside.  `J` is what is left. -/
theorem out_le_strays (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (htT : t ≤ T) (H : ∀ r, t ≤ r → r ≤ T → Pair o (c r) e f)
    (hf : ∀ r, t ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0) (he : ∀ r, t ≤ r → r ≤ T → c r e = c t e)
    (h0 : ∀ j, j ≠ e → j ≠ f → InD o (c t e) (4 ^ k * (o * c t e 0 - o * c t f 0)) (c t j)) :
    ∃ J, outs c f t T + J ≤ k + strays c e f t T ∧
      ∀ j, j ≠ e → j ≠ f → InD o (c T e) (4 ^ J * (o * c T e 0 - o * c T f 0)) (c T j) := by
  induction T, htT using Nat.le_induction with
  | base => exact ⟨k, by simp [outs, strays], h0⟩
  | succ T h ih =>
    obtain ⟨J, hJ, hD⟩ := ih (fun r a b => H r a (by omega)) (fun r a b => hf r a (by omega)) fun r a b => he r a (by omega)
    have hP := H T h (by omega)
    have hP' := H (T + 1) (by omega) le_rfl
    have ee : c (T + 1) e = c T e := (he (T + 1) (by omega) le_rfl).trans (he T h (by omega)).symm
    have hfT := hf T h (by omega)
    obtain ⟨s, hs, es⟩ := hr.step T
    obtain ⟨W, hW⟩ : ∃ W, W = o * c T e 0 - o * c T f 0 := ⟨_, rfl⟩
    obtain ⟨W', hW'⟩ : ∃ W', W' = o * c (T + 1) e 0 - o * c (T + 1) f 0 := ⟨_, rfl⟩
    have hW0 : 0 < W := by have := hP.lt; linarith
    have hWW : W ≤ W' := by rw [hW, hW', ee]; linarith
    have p1 : ∀ i : ℕ, (1 : ℝ) ≤ 4 ^ i := fun i => one_le_pow₀ (by norm_num)
    have pos : ∀ j, j ≠ e → j ≠ f → 0 ≤ o * c T e 0 - o * c (T + 1) j 0 := fun j a b => by
      have := (hP'.strict a b).2; rw [ee] at this; linarith
    -- where the robots land
    have land : ∀ j, j ≠ e → j ≠ f → InD o (c T e) (4 * (4 ^ J * W)) (c (T + 1) j) := fun j a b => by
      rw [es]
      refine landing (col := col) hχ (hr.inj T) hP hs ?_ (fun i i1 i2 => by rw [hW]; exact hD i i1 i2) a b
      rw [← hW]; nlinarith [p1 J]
    have calm : ¬ Stray c e f T → ∀ j, j ≠ e → j ≠ f → InD o (c T e) (4 ^ J * W) (c (T + 1) j) := fun hn j a b => by
      by_cases hj : c (T + 1) j = c T j
      · rw [hj, hW]; exact hD j a b
      · have : Cap (c T e) (c T f) (c (T + 1) j) := by
          by_contra hno; exact hn ⟨j, a, b, hj, hno⟩
        rw [inD_iff hP.ho, ← hW] at this
        exact this.mono (pos j a b) (by nlinarith [p1 J])
    rw [outs_succ c f h, strays_succ c e f h, ee, ← ee, ← hW', ee]
    by_cases hne : c (T + 1) f 0 = c T f 0
    · rw [ite_eq_right (not_not.2 hne)]
      by_cases hS : Stray c e f T
      · rw [ite_eq_left hS]
        exact ⟨J + 1, by omega, fun j a b => (land j a b).mono (pos j a b) (by rw [pow_succ]; nlinarith [p1 J])⟩
      · rw [ite_eq_right hS]
        exact ⟨J, by omega, fun j a b => (calm hS j a b).mono (pos j a b) (by nlinarith [p1 J])⟩
    · rw [ite_eq_left hne]
      have hlt : o * c (T + 1) f 0 < o * c T f 0 := lt_of_le_of_ne hfT fun h => hne (by
        rcases hP.ho with h' | h' <;> rw [h'] at h <;> linarith)
      have hσ : f ∈ σ T := by
        by_contra hno
        exact hne (by rw [(run_rounds_idle hr T) f hno])
      have h4 : 4 * W ≤ W' := by
        have h2 := (pair_round (χ := χ) (col := col) (hr.inj T) (Pair.swap hP) hs hσ).2
        rw [← es] at h2
        have := h2 (by linarith)
        rw [hW, hW', ee]; linarith
      have hJ1 : 1 ≤ J := by
        by_contra hno
        have hJ0 : J = 0 := by omega
        have h3 : -o * c T f 0 < -o * step5 χ n m col (σ T) s (c T) f 0 := by rw [← es]; linarith
        obtain ⟨j, j1, j2, j3⟩ := out_outside (hr.inj T) (Pair.swap hP) hs h3
        refine j3 ?_
        have := hD j j2 j1
        rw [hJ0, pow_zero, one_mul, ← inD_iff hP.ho] at this
        unfold Cap at this ⊢
        rw [hP.lev]; linarith
      by_cases hS : Stray c e f T
      · rw [ite_eq_left hS]
        exact ⟨J, by omega, fun j a b => (land j a b).mono (pos j a b) (by nlinarith [p1 J])⟩
      · rw [ite_eq_right hS]
        obtain ⟨i, rfl⟩ : ∃ i, J = i + 1 := ⟨J - 1, by omega⟩
        exact ⟨i, by omega, fun j a b => (calm hS j a b).mono (pos j a b) (by rw [pow_succ]; nlinarith [p1 i])⟩

/-- **After all robots are in the disc, each further widening is paid by a landing outside**: `f` goes out in at most as many rounds
as there are rounds with such a landing. -/
theorem settled_out (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (htT : t ≤ T) (H : ∀ r, t ≤ r → r ≤ T → Pair o (c r) e f)
    (hf : ∀ r, t ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0) (he : ∀ r, t ≤ r → r ≤ T → c r e = c t e)
    (h0 : ∀ j, j ≠ e → j ≠ f → Cap (c t e) (c t f) (c t j)) : outs c f t T ≤ strays c e f t T := by
  obtain ⟨J, h, -⟩ := out_le_strays (k := 0) hχ hr htT H hf he fun j a b => by
    rw [pow_zero, one_mul, ← inD_iff (H t le_rfl htT).ho]; exact h0 j a b
  omega

/-- **What a blind end knows.**  In round `t` the end `e` is active and stays.  If no robot outside is more than `4 ^ k` times further from
the column of `e` than another robot below, then all robots below are in the disc with `4 ^ k` times the width. -/
theorem blind_inD (hr : Run (step5 χ) col σ c) (H : Pair o (c t) e f) (ha : e ∈ σ t) (hstay : c (t + 1) e = c t e)
    (hk : ∀ i j, i ≠ e → i ≠ f → j ≠ e → j ≠ f → ¬ Cap (c t e) (c t f) (c t i) →
      o * c t e 0 - o * c t i 0 ≤ 4 ^ k * (o * c t e 0 - o * c t j 0)) :
    ∀ i, i ≠ e → i ≠ f → InD o (c t e) (4 ^ k * (o * c t e 0 - o * c t f 0)) (c t i) := by
  intro i ie jf
  obtain ⟨s, hs, es⟩ := hr.step t
  have h1 := (pair_round (χ := χ) (col := col) (hr.inj t) H hs ha).1 (by rw [← es]; exact hstay)
  have hlt := H.lt
  obtain ⟨s1, s2⟩ := H.strict ie jf
  have hp : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  obtain ⟨W, hW⟩ : ∃ W, W = o * c t e 0 - o * c t f 0 := ⟨_, rfl⟩
  have hW0 : 0 < W := by linarith
  have hWk : W ≤ 4 ^ k * W := by nlinarith
  rw [← hW]
  by_cases hc : Cap (c t e) (c t f) (c t i)
  · rw [inD_iff H.ho, ← hW] at hc; exact hc.mono (by linarith) hWk
  by_contra hno
  obtain ⟨y, hy⟩ : ∃ y : P, y = !₂[o * (o * c t e 0 - 4 ^ k * W), c t e 1] := ⟨_, rfl⟩
  have oo : o * o = 1 := by rcases H.ho with h | h <;> rw [h] <;> norm_num
  have y0 : o * y 0 = o * c t e 0 - 4 ^ k * W := by
    rw [hy]; show o * (o * (o * c t e 0 - 4 ^ k * W)) = _
    rw [← mul_assoc, oo, one_mul]
  obtain ⟨w, w1, w2, w3, w4⟩ := blind_hider (hr.inj t) H h1 ie jf (y := y) (by rw [y0]; linarith) (by
    rw [inD_iff H.ho, y0, sub_sub_cancel]; exact hno)
  have h5 := hk i w ie jf w1 w2 hc
  rw [y0, sub_sub_cancel, ← hW] at w4
  have := mul_le_mul_of_nonneg_right h5 hW0.le
  linarith

/-- **After its own widening an end stays far from all columns, whatever long moves there are**: the distance from its column to
each robot below is at least a ninth of the distance to the old column of `f`, times `2 / 3` for each round with a short risky move. -/
theorem columns_far_all (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hu : Pair o (c u) e f) (hw : o * c u e 0 < o * c (u + 1) e 0)
    (H : ∀ r, u + 1 ≤ r → r ≤ T → Pair o (c r) e f) (hf : ∀ r, u ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0)
    (he : ∀ r, u + 1 ≤ r → r ≤ T → c r e = c (u + 1) e) :
    ∀ r, u + 1 ≤ r → r ≤ T → ∀ j, j ≠ e → j ≠ f →
      (o * c (u + 1) e 0 - o * c u f 0) * (2 / 3) ^ shifts c e f (u + 1) r ≤ 9 * (o * c (u + 1) e 0 - o * c r j 0) := by
  have h4 := wide_four hr hu hw
  have h5 := hu.lt
  obtain ⟨V, hV⟩ : ∃ V, V = o * c (u + 1) e 0 - o * c u f 0 := ⟨_, rfl⟩
  have hV0 : 0 < V := by linarith
  rw [← hV] at h4 ⊢
  intro r h
  induction r, h using Nat.le_induction with
  | base =>
    intro _ j je jf
    have := (first_columns (run_rounds hχ hr u) hu je jf).1
    have h0 : shifts c e f (u + 1) (u + 1) = 0 := by simp [shifts]
    rw [h0, pow_zero]
    linarith
  | succ r h ih =>
    intro h' j je jf
    have ih := ih (by omega)
    have hP := H r h (by omega)
    have er := he r h (by omega)
    have h7 := f_out hf r (by omega) (by omega)
    have q0 : (0 : ℝ) < (2 / 3) ^ shifts c e f (u + 1) r := by positivity
    have q1 : ((2 : ℝ) / 3) ^ shifts c e f (u + 1) r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨μ, hμ⟩ : ∃ μ, μ = V * (2 / 3) ^ shifts c e f (u + 1) r := ⟨_, rfl⟩
    have m0 : 0 < μ := by rw [hμ]; positivity
    have m1 : μ ≤ V := by rw [hμ]; nlinarith
    rw [← hμ] at ih
    have hle : V * (2 / 3) ^ shifts c e f (u + 1) (r + 1) ≤ μ := by
      rw [shifts_succ c e f h, hμ]
      split_ifs
      · rw [pow_succ]; nlinarith [mul_pos hV0 q0]
      · rw [add_zero]
    obtain ⟨s, hs, es⟩ := hr.step r
    have h6 := dist_step (μ := μ / 9) (col := col) hχ (hr.inj r) hP (τ := σ r) hs (by rw [er]; linarith)
      (fun i a b => by rw [er]; linarith [ih i a b]) je jf
    rw [← es, er] at h6
    rcases h6 with h6 | ⟨h6, h8⟩
    · linarith
    by_cases hj : c (r + 1) j = c r j
    · rw [hj]; linarith [ih j je jf]
    by_cases hR : Risky c e f j r
    · rw [shifts_succ c e f h, ite_eq_left ⟨j, je, jf, hR, h6⟩, pow_succ, ← mul_assoc, ← hμ]
      linarith [ih j je jf]
    · have h1 : SeesOpaque (c r) j e ∨ SeesOpaque (c r) j f := by
        by_contra hno; exact hR ⟨hj, Or.inr hno⟩
      have h2 : ¬ Rim (c r e) (c r f) (c r j) := fun h => hR ⟨hj, Or.inl h⟩
      have h9 := pair_mid (χ := χ) (col := col) hχ (hr.inj r) hP (τ := σ r) hs je jf h1
      rw [← es] at h9
      rcases h9 with h9 | ⟨-, -, -, h9 | h9 | h9⟩
      · exact absurd h9 hj
      · exact absurd h9 h2
      · rw [er] at h9; linarith [ih j je jf]
      · rw [er] at h9; linarith

/-- **How often the other end goes out in a later series, without `hdm`.**  As `later_count`, but no robot `d` is singled out, blind robots
may move, and long moves are allowed.  The end `e` went out in round `u` and then keeps its place, the ends stay level and above
all others, `f` never goes inside, `[t, s)` is an epoch after round `u`, and until `s` nobody lands outside the disc.  Then from
`s` to `T` the end `f` goes out at most `2` times, and once more for each round before `s` with a short risky move, and once
more for each round from `s` on in which somebody lands outside.  If somebody is outside at `T`, it is one less. -/
theorem later_count_all (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hu : Pair o (c u) e f) (hw : o * c u e 0 < o * c (u + 1) e 0)
    (H : ∀ r, u + 1 ≤ r → r ≤ T → Pair o (c r) e f) (hf : ∀ r, u ≤ r → r < T → o * c (r + 1) f 0 ≤ o * c r f 0)
    (he : ∀ r, u + 1 ≤ r → r ≤ T → c r e = c (u + 1) e) {s : ℕ} (hE : RoundEpoch σ t s) (hut : u + 1 ≤ t) (hsT : s ≤ T)
    (hq : ∀ r, u + 1 ≤ r → r < s → ¬ Stray c e f r) :
    outs c f s T ≤ shifts c e f (u + 1) s + 2 + strays c e f s T ∧
      ((∃ d, d ≠ e ∧ d ≠ f ∧ ¬ Cap (c T e) (c T f) (c T d)) →
        outs c f s T ≤ shifts c e f (u + 1) s + 1 + strays c e f s T) := by
  obtain ⟨r, r1, r2, r3⟩ := hE.2 e
  have h4 := wide_four hr hu hw
  have h5 := hu.lt
  have hPr := H r (by omega) (by omega)
  -- until `s` a robot outside has not moved
  have fix : ∀ r', u + 1 ≤ r' → r' ≤ r → ∀ j, j ≠ e → j ≠ f →
      Cap (c r' e) (c r' f) (c r' j) ∨ c r' j = c (u + 1) j := by
    intro r' h
    induction r', h using Nat.le_induction with
    | base => exact fun _ j _ _ => Or.inr rfl
    | succ r' h ih =>
      intro h' j je jf
      have hP := H r' h (by omega)
      have hP' := H (r' + 1) (by omega) (by omega)
      have ee : c (r' + 1) e = c r' e := (he (r' + 1) (by omega) (by omega)).trans (he r' h (by omega)).symm
      have grow : Cap (c r' e) (c r' f) (c (r' + 1) j) → Cap (c (r' + 1) e) (c (r' + 1) f) (c (r' + 1) j) := fun h1 => by
        have := (hP'.strict je jf).2
        rw [inD_iff hP.ho] at h1 ⊢
        rw [ee] at this ⊢
        exact h1.mono (by linarith) (by linarith [hf r' (by omega) (by omega)])
      by_cases hj : c (r' + 1) j = c r' j
      · rcases ih (by omega) j je jf with h1 | h1
        · exact Or.inl (grow (by rw [hj]; exact h1))
        · exact Or.inr (hj.trans h1)
      · refine Or.inl (grow ?_)
        by_contra hno
        exact hq r' h (by omega) ⟨j, je, jf, hj, hno⟩
  have far := columns_far_all (T := r) hχ hr hu hw (fun r' a b => H r' a (by omega)) (fun r' a b => hf r' a (by omega))
    (fun r' a b => he r' a (by omega)) r (by omega) le_rfl
  have er := he r (by omega) (by omega)
  obtain ⟨S, hS⟩ : ∃ S, S = shifts c e f (u + 1) r := ⟨_, rfl⟩
  have hSs : S ≤ shifts c e f (u + 1) s := by
    rw [hS]; unfold shifts
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico le_rfl (by omega)))
  rw [← hS] at far
  have start := blind_inD (k := S + 2) hr hPr r3 ((he (r + 1) (by omega) (by omega)).trans er.symm)
    (fun i j ie jf j1 j2 hout => by
      have hi := (fix r (by omega) le_rfl i ie jf).resolve_left hout
      have h6 := (first_columns (run_rounds hχ hr u) hu ie jf).2
      have h7 := far j j1 j2
      rw [er, hi]
      obtain ⟨V, hV⟩ : ∃ V, V = o * c (u + 1) e 0 - o * c u f 0 := ⟨_, rfl⟩
      have hV0 : 0 < V := by linarith
      rw [← hV] at h7
      have h8 : (1 : ℝ) ≤ 4 ^ S * (2 / 3) ^ S := by rw [← mul_pow]; exact one_le_pow₀ (by norm_num)
      have h9 : 16 * V ≤ 9 * (4 ^ (S + 2) * (o * c (u + 1) e 0 - o * c r j 0)) := by
        have a1 := mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ 16 * 4 ^ S by positivity)
        have a2 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 16 * V by linarith)
        rw [pow_add]
        calc 16 * V ≤ 16 * V * (4 ^ S * (2 / 3) ^ S) := by linarith
          _ = 16 * 4 ^ S * (V * (2 / 3) ^ S) := by ring
          _ ≤ _ := a1
          _ = _ := by ring
      linarith)
  obtain ⟨J, hJ, hD⟩ := out_le_strays (T := T) hχ hr (by omega) (fun r' a b => H r' (by omega) b)
    (fun r' a b => hf r' (by omega) b) (fun r' a b => (he r' (by omega) b).trans er.symm) start
  have mono : outs c f s T ≤ outs c f r T := by
    unfold outs
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico (by omega) le_rfl))
  have hst : strays c e f r T ≤ strays c e f s T := by
    unfold strays
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hx
    obtain ⟨x3, x4⟩ := Finset.mem_Ico.1 x1
    refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨?_, x4⟩, x2⟩
    by_contra hno
    exact hq x (by omega) (by omega) x2
  refine ⟨by omega, fun ⟨d, d1, d2, d3⟩ => ?_⟩
  have : J ≠ 0 := fun h => d3 (by
    have := hD d d1 d2
    rwa [h, pow_zero, one_mul, ← inD_iff (H T (by omega) le_rfl).ho] at this)
  omega

end Series

/-! ## A blind robot moves -/

section Example

/-- **The start**: the ends `0`, `1`, a level pair `2`, `3`, two robots `4`, `5` and the low robot `6`. -/
def ex0 : Config 7 := ![!₂[-2, 0], !₂[1, 0], !₂[-1, -19 / 2], !₂[1 / 2, -19 / 2], !₂[-93 / 100, -99 / 10], !₂[1 / 40, -39 / 4],
  !₂[0, -10]]

/-- **After the first round**: the left end went out, and `4` and `5` now hide the two ends from `6`. -/
def ex1 : Config 7 := ![!₂[-93, 0], !₂[1, 0], !₂[-1, -19 / 2], !₂[1 / 2, -19 / 2], !₂[-93 / 100, -99 / 10], !₂[1 / 40, -39 / 4],
  !₂[0, -10]]

theorem ex1_eq {j : Fin 7} (h : j ≠ 0) : ex1 j = ex0 j := by
  fin_cases j <;> first | exact absurd rfl h | rfl

theorem ex0_inj : Function.Injective ex0 := by
  intro i j h
  have h0 := congrArg (fun x : P => x 0) h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [ex0] at h0)

theorem ex1_inj : Function.Injective ex1 := by
  intro i j h
  have h0 := congrArg (fun x : P => x 0) h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [ex1] at h0)

theorem ex0_sees (j : Fin 7) (hj : j ≠ 0) : SeesOpaque ex0 0 j := by
  refine Distinct.sees_of fun l hl hl' b b0 b1 e0 e1 => ?_
  fin_cases j <;> fin_cases l <;> first
    | exact hj rfl
    | exact hl rfl
    | exact hl' rfl
    | (exfalso; norm_num [ex0] at e0 e1 <;> linarith)

theorem low_eq {A : Finset P} {f : P → ℝ} {v : ℝ} (h1 : ∀ y ∈ A, v ≤ f y) (h2 : ∃ y ∈ A, f y = v) : lowOf A f = v := by
  obtain ⟨y, hy, e⟩ := h2
  obtain ⟨z, hz, e'⟩ := lowOf_mem ⟨y, hy⟩ f
  have := Distinct.lowOf_le hy f
  exact le_antisymm (by rw [← e]; exact this) (by rw [← e']; exact h1 z hz)

/-- With the sign `1` the step of an active robot is the rule on its view. -/
theorem step_one {n m : ℕ} {χ : Choice} {col : Fin n → Fin m} {τ : Set (Fin n)} {p : Config n} {i : Fin n} (hi : i ∈ τ) :
    step5 χ n m col τ (fun _ => 1) p i = rule5By χ (p i) (globalView col p i) := by
  have h : step5 χ n m col τ (fun _ => 1) p i =
      Program.flip 1 (rule5By χ (fl 1 p i) (globalView col (fl 1 p) i)) := by
    rw [← dest5 (Or.inl rfl)]; exact ite_eq_left hi
  have e : fl 1 p = p := funext fun j => Distinct.flip_id _
  rw [h, e]; exact Distinct.flip_id _

variable {χ : Choice} (col : Fin 7 → Fin 1)

theorem ex0_far : step5 χ 7 1 col {0} (fun _ => 1) ex0 = ex1 := by
  funext j
  by_cases hj : j = 0
  swap
  · rw [ex1_eq hj]; exact ite_eq_right (by simpa using hj)
  rw [hj, step_one (Set.mem_singleton _)]
  have hS : ∀ y, y ∈ (globalView col ex0 0).image Prod.fst ↔ ∃ j, j ≠ 0 ∧ ex0 j = y := fun y => by
    rw [mem_vis]
    exact ⟨fun ⟨j, h1, _, h2⟩ => ⟨j, h1, h2⟩, fun ⟨j, h1, h2⟩ => ⟨j, h1, ex0_sees j h1, h2⟩⟩
  generalize globalView col ex0 0 = V at hS ⊢
  have hA : insert (ex0 0) (V.image Prod.fst) = Finset.univ.image ex0 := by
    ext y
    rw [Finset.mem_insert, hS, Finset.mem_image]
    constructor
    · rintro (h | ⟨j, -, h⟩)
      · exact ⟨0, Finset.mem_univ _, h.symm⟩
      · exact ⟨j, Finset.mem_univ _, h⟩
    · rintro ⟨j, -, h⟩
      by_cases h0 : j = 0
      · left; rw [← h, h0]
      · exact Or.inr ⟨j, h0, h⟩
  have hL : LeftTerm (ex0 0) (V.image Prod.fst) := fun y hy => by
    obtain ⟨j, h0, rfl⟩ := (hS y).1 hy
    left
    fin_cases j <;> first | exact absurd rfl h0 | norm_num [ex0]
  have hc : (∀ y ∈ V.image Prod.fst, y 0 ≠ ex0 0 0) ∧ ∀ y ∈ V.image Prod.fst, y 1 ≤ ex0 0 1 := by
    constructor <;> intro y hy <;> obtain ⟨j, h0, rfl⟩ := (hS y).1 hy <;>
      fin_cases j <;> first | exact absurd rfl h0 | norm_num [ex0]
  have hR : rightEnd (V.image Prod.fst) = ex0 1 := by
    have h1 : ex0 1 ∈ V.image Prod.fst := (hS _).2 ⟨1, by decide, rfl⟩
    obtain ⟨r1, r2⟩ := right_mem ⟨_, h1⟩
    obtain ⟨j, h0, h2⟩ := (hS _).1 r1
    have h3 := r2 _ h1
    rw [← h2] at h3 ⊢
    fin_cases j <;> first | rfl | exact absurd rfl h0 | (exfalso; norm_num [ex0] at h3)
  have hW : Wide5 (ex0 0) (ex0 1) (V.image Prod.fst) := by
    refine ⟨by norm_num [ex0], ex0 6, (hS _).2 ⟨6, by decide, rfl⟩, by norm_num [ex0], fun h => ?_⟩
    have := (inDisc_iff (by norm_num [ex0])).1 h
    norm_num [ex0] at this
  unfold rule5By endRule5
  rw [ite_eq_left (Or.inl hL), ite_eq_left hc, ite_eq_left hL, hR, ite_eq_left hW, hA]
  have all : ∀ {f : P → ℝ} {v : ℝ}, (∀ j, v ≤ f (ex0 j)) → (∃ j, f (ex0 j) = v) → lowOf (Finset.univ.image ex0) f = v :=
    fun h1 ⟨j, h2⟩ => low_eq (fun y hy => by obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy; exact h1 j)
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), h2⟩
  have l0 : lowOf (Finset.univ.image ex0) (fun q => q 0) = -2 :=
    all (fun j => by fin_cases j <;> norm_num [ex0]) ⟨0, by norm_num [ex0]⟩
  have l1 : lowOf (Finset.univ.image ex0) (fun q => q 1) = -10 :=
    all (fun j => by fin_cases j <;> norm_num [ex0]) ⟨6, by norm_num [ex0]⟩
  have h0 : highOf (Finset.univ.image ex0) (fun q => q 0) = 1 := by
    unfold highOf
    rw [all (v := -1) (fun j => by fin_cases j <;> norm_num [ex0]) ⟨1, by norm_num [ex0]⟩]; norm_num
  have h1 : highOf (Finset.univ.image ex0) (fun q => q 1) = 0 := by
    unfold highOf
    rw [all (v := 0) (fun j => by fin_cases j <;> norm_num [ex0]) ⟨1, by norm_num [ex0]⟩]; norm_num
  have hcard : (Finset.univ.image ex0).card = 7 := by
    rw [Finset.card_image_of_injective _ ex0_inj]; rfl
  unfold farL span
  rw [l0, l1, h0, h1, hcard]
  refine P_ext ?_ ?_ <;> norm_num [ex1]

theorem ex1_blind : ¬ SeesOpaque ex1 6 0 ∧ ¬ SeesOpaque ex1 6 1 := by
  constructor
  · intro h
    refine h 4 (by decide) (by decide) ⟨99 / 100, 1 / 100, by norm_num, by norm_num, by norm_num, P_ext ?_ ?_⟩ <;> norm_num [ex1]
  · intro h
    refine h 5 (by decide) (by decide) ⟨39 / 40, 1 / 40, by norm_num, by norm_num, by norm_num, P_ext ?_ ?_⟩ <;> norm_num [ex1]

/-- The blind robot `6` goes down onto the circle over `2` and `3`, for every choice. -/
theorem ex1_down (hχ : Chooser χ) : step5 χ 7 1 col {6} (fun _ => 1) ex1 6 1 < -10 ∧
    |step5 χ 7 1 col {6} (fun _ => 1) ex1 6 0| < 1 / 120 := by
  rw [step_one (Set.mem_singleton _)]
  have hz := own_not (col := col) (i := 6) ex1_inj
  have hh := horiz_all (col := col) (i := 6) ex1_inj 5 (by norm_num [ex1])
  have hS : ∀ y ∈ (globalView col ex1 6).image Prod.fst, y = ex1 2 ∨ y = ex1 3 ∨ y = ex1 4 ∨ y = ex1 5 := fun y hy => by
    obtain ⟨j, h1, h2, rfl⟩ := mem_vis.1 hy
    fin_cases j
    · exact absurd h2 ex1_blind.1
    · exact absurd h2 ex1_blind.2
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact absurd rfl h1
  have h2 : ex1 2 ∈ (globalView col ex1 6).image Prod.fst := mem_vis.2 ⟨2, by decide, by
    refine Distinct.sees_of fun l hl hl' b b0 b1 e0 e1 => ?_
    fin_cases l <;> first
      | exact hl rfl
      | exact hl' rfl
      | (exfalso; norm_num [ex1] at e0 e1; linarith), rfl⟩
  have h3 : ex1 3 ∈ (globalView col ex1 6).image Prod.fst := mem_vis.2 ⟨3, by decide, by
    refine Distinct.sees_of fun l hl hl' b b0 b1 e0 e1 => ?_
    fin_cases l <;> first
      | exact hl rfl
      | exact hl' rfl
      | (exfalso; norm_num [ex1] at e0 e1; linarith), rfl⟩
  generalize globalView col ex1 6 = V at hS h2 h3 hz hh ⊢
  have hL : leftEnd (V.image Prod.fst) = ex1 2 := by
    obtain ⟨r1, r2⟩ := left_mem ⟨_, h2⟩
    have h := r2 _ h2
    rcases hS _ r1 with e | e | e | e
    · exact e
    all_goals (exfalso; rw [e] at h; norm_num [ex1] at h)
  have hR : rightEnd (V.image Prod.fst) = ex1 3 := by
    obtain ⟨r1, r2⟩ := right_mem ⟨_, h2⟩
    have h := r2 _ h3
    rcases hS _ r1 with e | e | e | e
    · exfalso; rw [e] at h; norm_num [ex1] at h
    · exact e
    all_goals (exfalso; rw [e] at h; norm_num [ex1] at h)
  have hT : ¬ (LeftTerm (ex1 6) (V.image Prod.fst) ∨ RightTerm (ex1 6) (V.image Prod.fst)) := by
    rintro (h | h)
    · have := h _ h2; norm_num [ex1] at this
    · have := h _ h3; norm_num [ex1] at this
  have hab : ex1 2 0 < ex1 3 0 := by norm_num [ex1]
  have hD : InDisc (ex1 2) (ex1 3) (ex1 6) := (inDisc_iff hab).2 (by norm_num [ex1])
  have hC : ¬ OnCirc (ex1 2) (ex1 3) (ex1 6) := fun h => by
    have := (onCirc_iff hab).1 h; norm_num [ex1] at this
  have hlt : ex1 6 1 < ex1 2 1 := by norm_num [ex1]
  have hk : ¬ 1 < (viewAt (ex1 2) (ex1 3) (ex1 6) V).k :=
    not_lt.2 ((Finset.card_le_univ _).trans (by simp))
  have e : rule5By χ (ex1 6) V = downBy χ (ex1 2) (ex1 3) (ex1 6) (V.image Prod.fst) := by
    unfold rule5By
    rw [ite_eq_right hT, hL, hR]
    unfold midRule5By
    rw [ite_eq_right (not_not.2 ⟨by norm_num [ex1], hab⟩), ite_eq_right hlt.ne, ite_eq_right, ite_eq_right hC]
    · unfold looseRule5By
      rw [ite_eq_right (not_not.2 hD), ite_eq_right fun h => hk h.2.1, ite_eq_right]
      rintro (⟨y, hy, h, -⟩ | ⟨⟨y, hy, h, -⟩, -⟩) <;>
        rcases hS y hy with rfl | rfl | rfl | rfl <;> norm_num [ex1] at h
    · rintro (h | ⟨y, hy, h1, h4, h⟩)
      · exact lt_asymm h hlt
      · rcases hS y hy with rfl | rfl | rfl | rfl
        · exact h1 rfl
        · exact h4 rfl
        all_goals norm_num [ex1] at h
  have ho : ∃ y ∈ V.image Prod.fst, y 0 ≠ ex1 6 0 := ⟨_, h2, by norm_num [ex1]⟩
  have a1 := (down_low hχ ho hab hD hC hlt).2
  have a2 := down5_near hχ ho hab hD hC
  rw [e]
  have z0 : ex1 6 0 = 0 := by norm_num [ex1]
  have z1 : ex1 6 1 = -10 := by norm_num [ex1]
  have z5 : |ex1 5 0 - ex1 6 0| = 1 / 40 := by
    rw [z0, sub_zero, show ex1 5 0 = 1 / 40 by norm_num [ex1]]; norm_num
  rw [z5] at hh
  rw [z1] at a1
  rw [z0, sub_zero] at a2
  exact ⟨a1, by linarith⟩

/-- The ends of the states used here. -/
theorem ex_pair {q : Config 7} (h0 : q 0 0 < -1) (h0' : q 0 1 = 0) (h : ∀ j, j ≠ 0 → j ≠ 6 → q j = ex0 j) (h6 : |q 6 0| < 1 / 120)
    (h6' : q 6 1 < 0) : Pair (-1) q 0 1 := by
  obtain ⟨a1, a2⟩ := abs_lt.1 h6
  have x1 : q 1 0 = 1 := by rw [h 1 (by decide) (by decide)]; norm_num [ex0]
  have y1 : q 1 1 = 0 := by rw [h 1 (by decide) (by decide)]; norm_num [ex0]
  have mid : ∀ j, j ≠ 0 → j ≠ 1 → -1 ≤ q j 0 ∧ q j 0 < 1 ∧ q j 1 < 0 := fun j j0 j1 => by
    by_cases j6 : j = 6
    · rw [j6]; exact ⟨by linarith, by linarith, h6'⟩
    · rw [h j j0 j6]
      fin_cases j <;> first
        | exact absurd rfl j0
        | exact absurd rfl j1
        | exact absurd rfl j6
        | norm_num [ex0]
  refine ⟨Or.inr rfl, fun j j0 => Or.inl ?_, fun j j1 => Or.inl ?_, by linarith, by rw [y1, h0'], fun j j0 j1 => ?_⟩
  · by_cases j1 : j = 1
    · rw [j1]; linarith
    · linarith [(mid j j0 j1).1]
  · by_cases j0 : j = 0
    · rw [j0]; linarith
    · linarith [(mid j j0 j1).2.1]
  · rw [h0']; exact (mid j j0 j1).2.2

/-- **A robot that sees neither end moves, outside the disc, and lands outside it again**: hypothesis `hdm` of `later_count` fails in a
run of the fifth revision, for every `Chooser χ`, with all its other hypotheses on the ends and on `d` for `u = 0` and `T = 2`.  Seven
robots of one colour; in round `0` only the end `0` is active and goes out, in round `1` only robot `6`, later all. -/
theorem blind_moves (hχ : Chooser χ) : ∃ (col : Fin 7 → Fin 1) (σ : RoundSchedule (Fin 7)) (c : ℕ → Config 7),
    Run (step5 χ) col σ c ∧ Pair (-1) (c 0) 0 1 ∧ -1 * c 0 0 0 < -1 * c 1 0 0 ∧
    (∀ r, 1 ≤ r → r ≤ 2 → Pair (-1) (c r) 0 1 ∧ c r 0 = c 1 0 ∧ c r 1 = c 0 1 ∧ ¬ Cap (c r 0) (c r 1) (c r 6)) ∧
    ¬ SeesOpaque (c 1) 6 0 ∧ ¬ SeesOpaque (c 1) 6 1 ∧ c 2 6 ≠ c 1 6 ∧ Stray c 0 1 1 := by
  let col : Fin 7 → Fin 1 := fun _ => 0
  let σ : RoundSchedule (Fin 7) := fun t => if t = 0 then {0} else if t = 1 then {6} else Set.univ
  let c : ℕ → Config 7 := fun t => Nat.rec ex0 (fun t p => step5 χ 7 1 col (σ t) (fun _ => 1) p) t
  have cs : ∀ t, c (t + 1) = step5 χ 7 1 col (σ t) (fun _ => 1) (c t) := fun t => rfl
  have tw : Twice col := fun i => ⟨i + 1, by fin_cases i <;> decide, rfl⟩
  have c0 : c 0 = ex0 := rfl
  have c1 : c 1 = ex1 := (cs 0).trans (ex0_far col)
  have c2 : c 2 = step5 χ 7 1 col {6} (fun _ => 1) ex1 :=
    (cs 1).trans (by rw [c1]; rfl)
  have c2' : ∀ j, j ≠ 6 → c 2 j = ex1 j := fun j hj => by
    rw [c2]; exact ite_eq_right (by simpa using hj)
  obtain ⟨y6, x6⟩ := ex1_down col hχ
  rw [← c2] at y6 x6
  have r6 : ex1 6 0 = 0 ∧ ex1 6 1 = -10 := by constructor <;> norm_num [ex1]
  have r0 : ex1 0 0 = -93 ∧ ex1 0 1 = 0 := by constructor <;> norm_num [ex1]
  have r1 : ex1 1 0 = 1 ∧ ex1 1 1 = 0 := by constructor <;> norm_num [ex1]
  have P1 : Pair (-1) ex1 0 1 := ex_pair (by rw [r0.1]; norm_num) r0.2 (fun j h _ => ex1_eq h)
    (by rw [r6.1]; norm_num) (by rw [r6.2]; norm_num)
  have P2 : Pair (-1) (c 2) 0 1 := ex_pair (by rw [c2' 0 (by decide), r0.1]; norm_num) (by rw [c2' 0 (by decide), r0.2])
    (fun j h h' => (c2' j h').trans (ex1_eq h)) x6 (by linarith)
  have O2 : ¬ Cap (ex1 0) (ex1 1) (c 2 6) := fun h => by
    unfold Cap at h
    rw [r0.1, r0.2, r1.1] at h
    obtain ⟨a1, a2⟩ := abs_lt.1 x6
    nlinarith
  have O1 : ¬ Cap (ex1 0) (ex1 1) (ex1 6) := fun h => by
    unfold Cap at h
    rw [r0.1, r0.2, r1.1, r6.1, r6.2] at h
    norm_num at h
  have ne : c 2 6 ≠ c 1 6 := fun h => by rw [h, c1, r6.2] at y6; exact lt_irrefl _ y6
  refine ⟨col, σ, c, ⟨tw, ⟨fun t => ?_, fun a t => ⟨t + 2, by omega, ?_⟩⟩, fun t => ?_, fun t => ⟨fun _ => 1, fun _ => Or.inl rfl, cs t⟩⟩,
    ?_, ?_, fun r h1 h2 => ?_, ?_, ?_, ne, 6, by decide, by decide, ne, ?_⟩
  · show (if t = 0 then {0} else if t = 1 then {6} else Set.univ : Set (Fin 7)).Nonempty
    split_ifs
    · exact ⟨0, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨0, trivial⟩
  · show a ∈ (if t + 2 = 0 then {0} else if t + 2 = 1 then {6} else Set.univ : Set (Fin 7))
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]; trivial
  · induction t with
    | zero => exact ex0_inj
    | succ t ih => rw [cs t]; exact keepsDistinct_step5 hχ 7 1 col tw _ _ _ (fun _ => Or.inl rfl) ih
  · exact ex_pair (by norm_num [c0, ex0]) (by norm_num [c0, ex0]) (fun j _ _ => rfl) (by norm_num [c0, ex0]) (by norm_num [c0, ex0])
  · rw [c0, c1, r0.1]; norm_num [ex0]
  · obtain rfl | rfl : r = 1 ∨ r = 2 := by omega
    · rw [c1]; exact ⟨P1, rfl, ex1_eq (by decide), O1⟩
    · rw [c2' 0 (by decide), c2' 1 (by decide), c1]
      exact ⟨P2, rfl, ex1_eq (by decide), O2⟩
  · rw [c1]; exact ex1_blind.1
  · rw [c1]; exact ex1_blind.2
  · show ¬ Cap (c 1 0) (c 1 1) (c 2 6)
    rw [c1]; exact O2

end Example

end

end MobilityMatters.Survey.Separation.Opaque.FiveMirror
