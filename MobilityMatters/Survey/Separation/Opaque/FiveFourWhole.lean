module

public import MobilityMatters.Survey.Separation.Opaque.FiveCircleMoves
public import MobilityMatters.Survey.Separation.Opaque.FiveAfterBoth

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: four robots, how often an end goes inside before the first full semicircle

Hub task #7280 (continues #7269, `Opaque/FiveCircleMoves.lean`, and #7259, `Opaque/FiveAfterBoth.lean`), on **our revised program** (fifth revision,
`Opaque/RevisedFive.lean`, #7046), never the algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the widenings and
the ends that go inside belong to Lemma 3, pp. 18-19).  **For four robots, from a round with level ends above all others (`Pair`) until the first full semicircle, there is at most one
round in which an end goes inside.**  This is a partial result: it is not shown that every run comes to a `Pair`, nor that a full semicircle comes, and **it is not proved that four robots
separate**.  No survey row is booked.  `Leaves5` stays OPEN.  `Widenings5` is FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not results.
`Pair o p e f`: `e`, `f` are the two ends, level, all others strictly lower; `e` is the end of the side `o`.  `Departure`: an end goes inside in this round.  `Circle`: all robots are on one
semicircle (the goal of Lemma 3 is `Goal3`, that is `Circle` or a legal last stage).  `FivePairRoundsTop o p f` (short: `f` is on top): all others are strictly lower than `f` and strictly
further on the side `o`.

| source | Lean name | status |
|---|---|---|
| a robot on a heir place, of either end | `FiveFourWholeHeir` | DEFINED |
| it is far from both columns and deep | `fiveFourWhole_far` | PROVED, hypotheses: two colours in the palette or more, `Pair` |
| a heir place is a rational point of the semicircle | `fiveFourWhole_rat` | PROVED, hypotheses: at least one colour, the ends in order |
| every other robot is in sight of an end | `fiveFourWhole_seen` | PROVED, hypotheses: `n = 4`, `Pair` |
| an end stays, or goes inside, or goes out by at least three times the way to each robot in sight, if it sees two | `fiveFourWhole_turn` | PROVED for every choice and every `n`, hypotheses: distinct robots, signs `1` or `-1`, not all in one column, it is an end, a second robot |
| a robot below level ends makes only short moves | `fiveFourWhole_mid` | PROVED, hypotheses: `Chooser χ`, distinct robots, `n = 4`, `Pair`, signs, not `Circle` |
| nobody comes to a heir place while the pair stays | `fiveFourWhole_keep` | PROVED, hypotheses: those of `fiveFourWhole_mid`, two colours in the palette or more, nobody on a heir place before, no end goes inside, `Pair` afterwards on the same level |
| `f` on top: then `f` on top again, or a pair | `fiveFourWhole_next` | PROVED for every `n`, hypotheses: `Chooser χ`, `Run`, `o = 1` or `-1`, `f` on top |
| nobody is on a heir place when the next pair comes | `fiveFourWhole_climb` | PROVED for every `n`, hypotheses: those of `fiveFourWhole_next`, two colours in the palette or more, `Pair` after the round |
| `f` on top, or a pair with nobody on a heir place | `FiveFourWholeCalm` | DEFINED |
| from a calm state no end goes inside, and the next state is calm | `fiveFourWhole_calm` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, two colours in the palette or more, calm, not `Circle` |
| both ends go inside in one round only from a full semicircle | `fiveFourWhole_both` | PROVED, hypotheses: `Run`, `n = 4`, `Pair`, both go inside |
| **(1): the hypotheses of `fiveCircleMoves_pair` hold whenever exactly one end goes inside from a `Pair`**; the only other case is that both do | `fiveFourWhole_fulfils` | PROVED for every `n`, hypotheses: `Pair`, `Departure`; no bound on the numbers of the state |
| after an end went inside the state is calm | `fiveFourWhole_after` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, `Pair`, not `Circle`, `Departure` |
| **(1), (2): then the next pair comes, `N ≤ 10`, and no end goes inside until the first full semicircle** | `fiveFourWhole_pair` | PROVED, the same hypotheses; the absence of a full semicircle in the later rounds is a hypothesis inside the statement |
| **(2): at most one round in which an end goes inside** | `fiveFourWhole_once` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, `Pair` in round `t`, no `Circle` from `t` to `T - 1` |
| (2): the cost in `Leaves5` is at most `3 n` | `fiveFourWhole_leaves` | PROVED, the same hypotheses with `Goal3` for `Circle` |
| an example run for the hypotheses of `fiveFourWhole_pair` | `fiveFourWhole_run` | PROVED, hypothesis: `Chooser χ` |
| the same for a start with level ends where `Pair` fails, or with ends that are not level | no name | OPEN |
| how often an end goes inside after the first full semicircle | no name | OPEN here |
| `Leaves5`, also for four robots, since it starts at any level ends | `FiveWidenings.Leaves5` | OPEN, not used |
| the bound on the moves of the ends (Lemma 3, pp. 18-19, for our `step5`) | `RevisedFive.Widenings5` | FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.  Not used |
| the all-choices six-robot bound on our `step5`: `Goal3` within `K` epochs from every start (Lemma 3, pp. 18-19; Theorem 1, p. 23) | `∀ χ, Chooser χ → FiveCircleFlagGoal χ 6 K` (for every `K`) | FALSE as a statement for every choice and every `K` (`SixGoalEndsThree.sixGoalEndsThree_goal`, PROVED, no hypothesis): one `χ` with `Chooser χ` has `¬ FiveCircleFlagGoal χ 6 K` for every `K`; it does not refute other individual choices.  Not used |
| the flag back on the semicircle | `FiveWidenings.FlagBack5` | FALSE (`FiveFlagFive.fiveFlagFive_not`, PROVED, no hypothesis; hub task #7346: five robots, two colours), not used |
| the other open statements | `Wides5`, `Quiet5`, `Lifts5`, `Relays5`, `Answers5` | OPEN, not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## The argument

An end goes inside from a `Pair` only if a robot is on the heir place of its side: on the semicircle over the ends, at the angle `brk m`.  So it is enough to see how a robot comes there.
* **An end moves.**  It goes out by at least three times the way, to the side and down together, to each robot that it sees.  If one end moves, all others are within a quarter of the new
  distance from the column of the other end, and a heir place is further away.  If both move, one of them sees the robot in question, and this robot is not deep enough.
* **A robot below moves.**  A short move never ends at a rational point over two level robots (`Good5`).  In a long move the robot sees only robots of one semicircle, and with four robots all
  four are then on it.
* **Both ends go inside.**  Then there is a heir on each side, and again all four are on one semicircle.

So before the first full semicircle a robot is on a heir place only if it was there from the start.  If an end goes inside, the other one is alone on top, no end goes inside while this
lasts (`FiveNextPair.fiveNextPair_quiet`), and the climb that makes the next pair leaves nobody on a heir place.

For five robots or more two steps fail: a robot can see only a part of the others, so a long move does not need a full semicircle, and a robot can be hidden from both ends.

## The search before the proof

Scratch programs, about 9 CPU-minutes, in the notes of #7280 (not in the repository): the literal rule with 1500 bits; free places are samples, equality is up to a tolerance.  Four robots, two colours on
two robots each, most starts with a robot on a heir place.  41 whole runs, two of them cut by the clock: at most two rounds in which an end goes inside, at most one of them before the first full semicircle.
121 runs up to the first full semicircle: 95 with none, 26 with one.  Control: the 39 whole runs that the clock did not cut all end separated.  This is evidence, no proof.

## What is missing between (2) and separation of four robots, as a flat list

1. (DONE later, but for the last sentence: `FiveFirstPair.fiveFirstPair_comes`, hub task 7316.)  The way from any start to the first `Pair`: ends that are not level (`Lifts5` for four robots); three or four robots on the highest level; a robot above both ends; level ends with a lower robot
   further out.  How often an end goes inside before that.
2. From the `Pair` to the first full semicircle: a bound on the epochs in which an end goes further out (`Wides5` for four robots).
3. The same way: a bound on the epochs in which no end moves (`Quiet5` for four robots).
4. The flag at the first full semicircle (`FlagBack5` for four robots).
5. The assembly for a fixed number of robots: `FiveWidenings.lemma3R_of` and `FiveShallow.theorem1_of_rest5` ask for statements for every `n`; the first asks for `FlagBack5` and the second for `Widenings5`, which are false.
6. How often an end goes inside after the first full semicircle.  In the search at most twice in a whole run.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveFourWhole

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
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveMirror
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (Kind5)
open MobilityMatters.Survey.Separation.Opaque.FiveFar
open MobilityMatters.Survey.Separation.Opaque.FiveBills
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveSeries (series_bd)
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds

open MobilityMatters.Survey.Separation.Opaque.FiveAfterBoth
open MobilityMatters.Survey.Separation.Opaque.FiveCircleMoves (fiveCircleMoves_pair)

noncomputable section

/-- With four robots there is exactly one more besides three different ones. -/
theorem fiveFourWhole_four {n : ℕ} {e f j : Fin n} (hn : n = 4) (h1 : f ≠ e) (h2 : j ≠ e) (h3 : j ≠ f) :
    ∃ k, k ≠ e ∧ k ≠ f ∧ k ≠ j ∧ ∀ i, i = e ∨ i = f ∨ i = j ∨ i = k := by
  subst hn
  have l1 := e.isLt
  have l2 := f.isLt
  have l3 := j.isLt
  simp only [ne_eq, Fin.ext_iff] at h1 h2 h3 ⊢
  refine ⟨⟨6 - e.val - f.val - j.val, by omega⟩, ?_, ?_, ?_, fun i => ?_⟩
  · show ¬ 6 - e.val - f.val - j.val = _; omega
  · show ¬ 6 - e.val - f.val - j.val = _; omega
  · show ¬ 6 - e.val - f.val - j.val = _; omega
  · have := i.isLt
    show _ ∨ _ ∨ _ ∨ i.val = 6 - e.val - f.val - j.val
    omega

/-- With four robots there is somebody besides two robots. -/
theorem fiveFourWhole_third {n : ℕ} {e f : Fin n} (hn : n = 4) : ∃ j, j ≠ e ∧ j ≠ f := by
  subst hn
  have key : ∀ e f : Fin 4, ∃ j, j ≠ e ∧ j ≠ f := by decide
  exact key e f

open Classical

/-! ## Four robots, and numbers -/

section Numbers

variable {n m : ℕ} {p : Config n} {o : ℝ} {e f j : Fin n}

/-- With two colours or more the heir place is well below the ends and not near their columns. -/
theorem fiveFourWhole_cos (hm : 1 < m) : 0 < Real.cos (brk m) ∧ Real.cos (brk m) < 1 / 2 ∧ 4 / 5 < Real.sin (brk m) := by
  obtain ⟨h1, h2, -⟩ := fiveNextPair_cos (m := m) (by omega)
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp := Real.pi_pos
  have h3 : Real.cos (brk m) < 1 / 2 := by
    rw [← Real.sin_pi_div_two_sub, show Real.pi / 2 - brk m = Real.pi / (4 * m) by unfold brk; ring]
    have h4 : 0 < Real.pi / (4 * m) := by positivity
    have h5 : Real.pi / (4 * m) ≤ Real.pi / 8 := div_le_div_of_nonneg_left hp.le (by norm_num) (by linarith)
    have := Real.sin_lt h4
    linarith [Real.pi_lt_d2]
  refine ⟨h1, h3, ?_⟩
  nlinarith [Real.sin_sq_add_cos_sq (brk m)]

/-- **A robot below level ends is on a heir place**, of either end. -/
def FiveFourWholeHeir (m : ℕ) (o : ℝ) (p : Config n) (e f : Fin n) : Prop :=
  ∃ j, j ≠ e ∧ j ≠ f ∧ (FivePairRoundsHeir m o p e f j ∨ FivePairRoundsHeir m (-o) p f e j)

theorem fiveFourWhole_heir_swap (H : FiveFourWholeHeir m (-o) p f e) : FiveFourWholeHeir m o p e f := by
  obtain ⟨j, h1, h2, h⟩ := H
  rw [neg_neg] at h
  exact ⟨j, h2, h1, h.symm⟩

/-- A robot on a heir place, in numbers: more than a quarter of the distance of the ends away from both columns, and deeper than two fifths of it. -/
theorem fiveFourWhole_far (hm : 1 < m) (H : Pair o p e f) (h : FivePairRoundsHeir m o p e f j ∨ FivePairRoundsHeir m (-o) p f e j) :
    fiveFarWidth o p e f / 4 < o * p j 0 - o * p f 0 ∧ fiveFarWidth o p e f / 4 < o * p e 0 - o * p j 0 ∧
      2 / 5 * fiveFarWidth o p e f < p e 1 - p j 1 := by
  obtain ⟨c0, c1, s1⟩ := fiveFourWhole_cos hm
  have hW := fiveFarWidth_pos H
  have k1 := mul_pos hW c0
  have k2 := mul_lt_mul_of_pos_left c1 hW
  have k3 := mul_lt_mul_of_pos_left s1 hW
  have eW : fiveFarWidth o p e f = o * p e 0 - o * p f 0 := rfl
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by linarith, by linarith, by linarith⟩
  · rw [fiveBills_width_swap] at h1 h2
    rw [H.lev] at h2
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The heir places are rational points of the semicircle: no short move ends there. -/
theorem fiveFourWhole_rat (hm : 0 < m) {a b x : P} (hab : a 0 < b 0) {t : ℝ} (ht : t = 1 ∨ t = -1)
    (h0 : x 0 = (a 0 + b 0) / 2 + t * ((b 0 - a 0) / 2 * Real.cos (brk m))) (h1 : x 1 = a 1 - (b 0 - a 0) / 2 * Real.sin (brk m)) :
    RatPt a b x := by
  obtain ⟨c0, s0, c1⟩ := fiveNextPair_cos hm
  have hM : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hw : 0 < (b 0 - a 0) / 2 := by linarith
  have k1 := mul_pos hw c0
  have k2 := mul_lt_mul_of_pos_left c1 hw
  have k3 := mul_pos hw s0
  have er : radius a b = (b 0 - a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  have eq1 : (((1 / 2 - 1 / (4 * m) : ℚ)) : ℝ) * Real.pi = brk m := by unfold brk; push_cast; ring
  have eq2 : (((1 / 2 + 1 / (4 * m) : ℚ)) : ℝ) * Real.pi = Real.pi - brk m := by unfold brk; push_cast; ring
  refine ⟨⟨?_, ?_, by linarith⟩, ?_⟩
  · rcases ht with rfl | rfl <;> linarith
  · rcases ht with rfl | rfl <;> linarith
  · rcases ht with rfl | rfl
    · refine ⟨1 / 2 - 1 / (4 * m), 1, ?_, ?_⟩
      · rw [eq1, h0, er]; unfold midX; push_cast; ring
      · rw [eq1, h1, er]; push_cast; ring
    · refine ⟨1 / 2 + 1 / (4 * m), 1, ?_, ?_⟩
      · rw [eq2, Real.cos_pi_sub, h0, er]; unfold midX; push_cast; ring
      · rw [eq2, Real.sin_pi_sub, h1, er]; push_cast; ring

/-- If all others are on the semicircle over the level ends, this is the full semicircle. -/
theorem fiveFourWhole_circle (H : Pair o p e f)
    (h : ∀ j, j ≠ e → j ≠ f → (p j 1 - p e 1) ^ 2 = (o * p e 0 - o * p j 0) * (o * p j 0 - o * p f 0)) : Circle p := by
  have key : ∀ a b, p a 1 = p b 1 → p a 0 < p b 0 → (∀ j, j ≠ a → j ≠ b → p j 1 < p a 1) →
      (∀ j, j ≠ a → j ≠ b → (p j 1 - p a 1) ^ 2 = (p b 0 - p j 0) * (p j 0 - p a 0)) → Circle p := fun a b hl hab low hall => by
    have hC : ∀ j, OnCirc (p a) (p b) (p j) := fun j => by
      unfold OnCirc midX; rw [radius_of hab]
      by_cases ja : j = a
      · rw [ja]; ring
      by_cases jb : j = b
      · rw [jb, hl]; ring
      linear_combination hall j ja jb
    exact ⟨a, b, ⟨hl, hab, fun i ia ib => ⟨low i ia ib, le_of_eq (hC i)⟩⟩, fun i => (unit_onC hab).2 (hC i)⟩
  have hlt := H.lt
  rcases H.ho with rfl | rfl
  · refine key f e H.lev (by linarith) (fun j a b => by rw [H.lev]; exact H.low j b a) fun j a b => ?_
    rw [H.lev]; linear_combination h j b a
  · refine key e f H.lev.symm (by linarith) H.low fun j a b => ?_
    linear_combination h j a b

/-- A robot on a heir place is on the semicircle over the ends. -/
theorem fiveFourWhole_on (h : FivePairRoundsHeir m o p e f j) :
    (p j 1 - p e 1) ^ 2 = (o * p e 0 - o * p j 0) * (o * p j 0 - o * p f 0) := by
  obtain ⟨h1, h2⟩ := h
  have eW : fiveFarWidth o p e f = o * p e 0 - o * p f 0 := rfl
  rw [h2, h1, eW]
  linear_combination (o * p e 0 - o * p f 0) ^ 2 / 4 * Real.sin_sq_add_cos_sq (brk m)

end Numbers

/-! ## Who sees whom -/

section Sight

variable {n : ℕ} {p : Config n} {o : ℝ} {e f j : Fin n}

/-- An end sees somebody besides the robot `f`, if `f` is strictly further on the other side than everybody else. -/
theorem fiveFourWhole_other (hp : Function.Injective p) (hf : ∀ i, i ≠ f → o * p f 0 < o * p i 0) (ef : e ≠ f) (je : j ≠ e) (jf : j ≠ f) :
    ∃ l, l ≠ e ∧ l ≠ f ∧ SeesOpaque p e l := by
  obtain ⟨y, hy, t, t0, t1, e0, -⟩ := ray_vis (col := fun _ : Fin n => (0 : Fin 1)) hp je
  obtain ⟨l, l1, l2, rfl⟩ := mem_vis.1 hy
  refine ⟨l, l1, fun h => ?_, l2⟩
  rw [h] at e0
  have h1 := hf e ef
  have h2 := hf j jf
  have h3 : o * p f 0 - o * p e 0 = t * (o * p j 0 - o * p e 0) := by linear_combination o * e0
  nlinarith

/-- **With four robots and level ends every other robot is in sight of an end.** -/
theorem fiveFourWhole_seen (hn : n = 4) (H : Pair o p e f) (je : j ≠ e) (jf : j ≠ f) : SeesOpaque p e j ∨ SeesOpaque p f j := by
  obtain ⟨k, k1, k2, k3, all⟩ := fiveFourWhole_four hn H.ne je jf
  have hj := H.low j je jf
  have hlt := H.lt
  by_contra hno
  obtain ⟨n1, n2⟩ := not_or.1 hno
  refine n1 (Distinct.sees_of fun l l1 l2 b b0 b1 e0 e1 => ?_)
  refine n2 (Distinct.sees_of fun l' l1' l2' b' b0' b1' e0' e1' => ?_)
  rw [H.lev] at e1'
  have h1 := mul_pos b0 (sub_pos.2 hj)
  have h1' := mul_pos b0' (sub_pos.2 hj)
  have hl : l = k := by
    rcases all l with h | h | h | h
    · exact absurd h l1
    · rw [h, H.lev] at e1; linarith
    · exact absurd h l2
    · exact h
  have hl' : l' = k := by
    rcases all l' with h | h | h | h
    · rw [h] at e1'; linarith
    · exact absurd h l1'
    · exact absurd h l2'
    · exact h
  rw [hl] at e0 e1
  rw [hl'] at e0' e1'
  have hb : b = b' := by
    have h2 : (b - b') * (p e 1 - p j 1) = 0 := by linear_combination e1' - e1
    rcases mul_eq_zero.1 h2 with h | h <;> linarith
  rw [← hb] at e0'
  have h3 : (1 - b) * (o * p e 0 - o * p f 0) = 0 := by linear_combination o * (e0 - e0')
  rcases mul_eq_zero.1 h3 with h | h <;> linarith

end Sight

/-! ## How far an end goes out -/

section Out

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {e : Fin n} {χ : Choice}

/-- Three places of a set: its number times its span is at least three times the way between two of them. -/
theorem fiveFourWhole_span {A : Finset P} {z y w : P} (hz : z ∈ A) (hy : y ∈ A) (hw : w ∈ A) (h1 : z ≠ y) (h2 : z ≠ w) (h3 : y ≠ w) :
    3 * (|z 0 - y 0| + |z 1 - y 1|) ≤ (A.card : ℝ) * span A := by
  have hc : (3 : ℝ) ≤ A.card := by exact_mod_cast Finset.two_lt_card.2 ⟨z, hz, y, hy, w, hw, h1, h2, h3⟩
  have l1 := Distinct.lowOf_le hz fun y : P => y 0
  have l2 := Distinct.le_highOf hz fun y : P => y 0
  have l3 := Distinct.lowOf_le hy fun y : P => y 0
  have l4 := Distinct.le_highOf hy fun y : P => y 0
  have l5 := Distinct.lowOf_le hz fun y : P => y 1
  have l6 := Distinct.le_highOf hz fun y : P => y 1
  have l7 := Distinct.lowOf_le hy fun y : P => y 1
  have l8 := Distinct.le_highOf hy fun y : P => y 1
  simp only at l1 l2 l3 l4 l5 l6 l7 l8
  have h4 : |z 0 - y 0| + |z 1 - y 1| ≤ span A := by
    unfold span
    exact add_le_add (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  exact mul_le_mul hc h4 (by positivity) (by linarith)

/-- **What an end does**, in its frame: it stays; or it goes inside, and then there are two colours; or it goes out to the level of a robot in sight or to its own, by at least three times the way
to each robot in sight, if it sees two. -/
theorem fiveFourWhole_rule (hq : Function.Injective q) (hm : 0 < m)
    (hT : (o = -1 ∧ LeftTerm (q e) ((globalView col q e).image Prod.fst)) ∨
      (o = 1 ∧ RightTerm (q e) ((globalView col q e).image Prod.fst) ∧ ¬ LeftTerm (q e) ((globalView col q e).image Prod.fst)))
    (hS : ((globalView col q e).image Prod.fst).Nonempty) {x : P}
    (hx : x = endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst)) :
    x = q e ∨ (1 < m ∧ o * x 0 < o * q e 0) ∨ ((∃ y, (y = e ∨ y ≠ e ∧ SeesOpaque q e y) ∧ x 1 = q y 1) ∧
      ∀ j l, j ≠ e → l ≠ e → j ≠ l → SeesOpaque q e j → SeesOpaque q e l →
        3 * (|q e 0 - q j 0| + |q e 1 - q j 1|) ≤ o * x 0 - o * q e 0) := by
  have hz := Finset.mem_insert_self (q e) ((globalView col q e).image Prod.fst)
  have l1 := Distinct.lowOf_le hz fun y : P => y 0
  have l2 := Distinct.le_highOf hz fun y : P => y 0
  simp only at l1 l2
  have hk : ∀ D : View m, D.k ≤ m := fun D => (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  have hy : ∃ y, (y = e ∨ y ≠ e ∧ SeesOpaque q e y) ∧ (highOf (insert (q e) ((globalView col q e).image Prod.fst)) fun y => y 1) = q y 1 := by
    obtain ⟨y, h1, h2⟩ := highOf_mem ⟨_, hz⟩ fun y : P => y 1
    rcases Finset.mem_insert.1 h1 with h | h
    · exact ⟨e, Or.inl rfl, by rw [← h2, h]⟩
    · obtain ⟨j, a1, a2, rfl⟩ := mem_vis.1 h
      exact ⟨j, Or.inr ⟨a1, a2⟩, h2.symm⟩
  have hs : ∀ j l, j ≠ e → l ≠ e → j ≠ l → SeesOpaque q e j → SeesOpaque q e l → 3 * (|q e 0 - q j 0| + |q e 1 - q j 1|) ≤
      ((insert (q e) ((globalView col q e).image Prod.fst)).card : ℝ) * span (insert (q e) ((globalView col q e).image Prod.fst)) :=
    fun j l je le jl sj sl => fiveFourWhole_span hz (Finset.mem_insert_of_mem (mem_vis.2 ⟨j, je, sj, rfl⟩))
      (Finset.mem_insert_of_mem (mem_vis.2 ⟨l, le, sl, rfl⟩)) (fun h => je (hq h).symm) (fun h => le (hq h).symm) fun h => jl (hq h)
  unfold endRule5 at hx
  rcases hT with ⟨rfl, hT⟩ | ⟨rfl, hT, hT'⟩
  · have out : x = farL (insert (q e) ((globalView col q e).image Prod.fst)) → (∃ y, (y = e ∨ y ≠ e ∧ SeesOpaque q e y) ∧ x 1 = q y 1) ∧
        ∀ j l, j ≠ e → l ≠ e → j ≠ l → SeesOpaque q e j → SeesOpaque q e l →
          3 * (|q e 0 - q j 0| + |q e 1 - q j 1|) ≤ -1 * x 0 - -1 * q e 0 := fun h => by
      have h0 : x 0 = lowOf (insert (q e) ((globalView col q e).image Prod.fst)) (fun q => q 0) -
        ((insert (q e) ((globalView col q e).image Prod.fst)).card : ℝ) * span (insert (q e) ((globalView col q e).image Prod.fst)) := by rw [h]; rfl
      have h1 : x 1 = highOf (insert (q e) ((globalView col q e).image Prod.fst)) fun y => y 1 := by rw [h]; rfl
      refine ⟨by rw [h1]; exact hy, fun j l a b c d d' => ?_⟩
      have := hs j l a b c d d'
      linarith
    simp only [ite_eq_left hT] at hx
    split_ifs at hx with c2 c3
    · exact Or.inr (Or.inr (out hx))
    · unfold endDest3 at hx
      split_ifs at hx with d
      · obtain ⟨hbS, -⟩ := right_mem hS
        obtain ⟨b, be, -, hb⟩ := mem_vis.1 hbS
        have hab : q e 0 < q b 0 := by
          rw [hb]; rcases hT _ hbS with h | ⟨h, -⟩
          · exact h
          · exact absurd h (c2.1 _ hbS)
        rw [← hb] at d hx
        refine Or.inr (Or.inl ⟨d.2.2.1.trans_le (hk _), ?_⟩)
        rw [hx]; exact (end_go hm (Or.inl ⟨rfl, rfl, rfl⟩) hab d).1
      · exact Or.inl hx
    · exact Or.inr (Or.inr (out hx))
  · have out : x = farR (insert (q e) ((globalView col q e).image Prod.fst)) → (∃ y, (y = e ∨ y ≠ e ∧ SeesOpaque q e y) ∧ x 1 = q y 1) ∧
        ∀ j l, j ≠ e → l ≠ e → j ≠ l → SeesOpaque q e j → SeesOpaque q e l →
          3 * (|q e 0 - q j 0| + |q e 1 - q j 1|) ≤ 1 * x 0 - 1 * q e 0 := fun h => by
      have h0 : x 0 = highOf (insert (q e) ((globalView col q e).image Prod.fst)) (fun q => q 0) +
        ((insert (q e) ((globalView col q e).image Prod.fst)).card : ℝ) * span (insert (q e) ((globalView col q e).image Prod.fst)) := by rw [h]; rfl
      have h1 : x 1 = highOf (insert (q e) ((globalView col q e).image Prod.fst)) fun y => y 1 := by rw [h]; rfl
      refine ⟨by rw [h1]; exact hy, fun j l a b c d d' => ?_⟩
      have := hs j l a b c d d'
      linarith
    simp only [ite_eq_right hT'] at hx
    split_ifs at hx with c2 c3
    · exact Or.inr (Or.inr (out hx))
    · unfold endDest3 at hx
      split_ifs at hx with d
      · obtain ⟨haS, -⟩ := left_mem hS
        obtain ⟨a, ae, -, ha⟩ := mem_vis.1 haS
        have hab : q a 0 < q e 0 := by
          rw [ha]; rcases hT _ haS with h | ⟨h, -⟩
          · exact h
          · exact absurd h (c2.1 _ haS)
        rw [← ha] at d hx
        refine Or.inr (Or.inl ⟨d.2.2.1.trans_le (hk _), ?_⟩)
        rw [hx]; exact (end_go hm (Or.inr ⟨rfl, rfl, rfl⟩) hab d).1
      · exact Or.inl hx
    · exact Or.inr (Or.inr (out hx))

/-- **The same for a round**, for every choice. -/
theorem fiveFourWhole_turn (hp : Function.Injective p) (hb : Broad p) (ho : o = 1 ∨ o = -1) (he : Outer o p e) {i : Fin n} (hi : i ≠ e) {τ : Set (Fin n)}
    {s : Fin n → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    step5 χ n m col τ s p e = p e ∨ (1 < m ∧ o * step5 χ n m col τ s p e 0 < o * p e 0) ∨
      ((∃ y, (y = e ∨ y ≠ e ∧ SeesOpaque p e y) ∧ step5 χ n m col τ s p e 1 = p y 1) ∧
        ∀ j l, j ≠ e → l ≠ e → j ≠ l → SeesOpaque p e j → SeesOpaque p e l →
          3 * (|p e 0 - p j 0| + |p e 1 - p j 1|) ≤ o * step5 χ n m col τ s p e 0 - o * p e 0) := by
  by_cases hσ : e ∈ τ
  swap
  · exact Or.inl (ite_eq_right hσ)
  obtain ⟨hv, e1⟩ := fiveInside_turn (χ := χ) (m := m) (col := col) hp hb ho he hs hσ
  have hq := fl_inj (hs e) hp
  have hne : ((globalView col (fl (s e) p) e).image Prod.fst).Nonempty := by
    obtain ⟨y, hy, -⟩ := ray_vis (col := col) hq hi
    exact ⟨y, hy⟩
  have e2 : ∀ x : ℝ, o * s e * (s e * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul (hs e) ho).2]
  have e3 : ∀ x : P, o * Program.flip (s e) x 0 = o * s e * x 0 := fun x => by rw [flip_zero', mul_assoc]
  have e4 : ∀ a b : ℝ, |s e * a - s e * b| = |a - b| := fun a b => by
    rw [← mul_sub, abs_mul]; rcases hs e with h | h <;> rw [h] <;> norm_num
  have se : ∀ j, SeesOpaque (fl (s e) p) e j ↔ SeesOpaque p e j := fun j => sees_flip (hs e) p e j
  rw [e1, e3, flip_one']
  rcases fiveFourWhole_rule hq (Fin.pos (col e)) hv hne rfl with h | ⟨h1, h2⟩ | ⟨⟨y, h1, h2⟩, h3⟩
  · left; rw [h]; exact Program.flip_flip (hs e) _
  · right; left
    rw [flip_zero', e2] at h2
    exact ⟨h1, h2⟩
  · right; right
    refine ⟨⟨y, h1.imp_right fun h => ⟨h.1, (se y).1 h.2⟩, by rw [h2, flip_one']⟩, fun j l a b c d d' => ?_⟩
    have := h3 j l a b c ((se j).2 d) ((se l).2 d')
    simpa only [flip_zero', flip_one', e2, e4] using this

end Out

/-! ## The robots below level ends -/

section Mid

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o : ℝ} {e f j : Fin n} {χ : Choice}

/-- **With four robots, level ends and not all on one semicircle, a robot below makes only short moves**, for every choice: it stays; or it ends at no rational point of a
semicircle over two level robots above it, strictly between the columns of the ends, and deeper by at most half their distance. -/
theorem fiveFourWhole_mid (hχ : Chooser χ) (hp : Function.Injective p) (hn : n = 4) (H : Pair o p e f) (hC : ¬ Circle p) {τ : Set (Fin n)} {s : Fin n → ℝ}
    (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f) :
    step5 χ n m col τ s p j = p j ∨
      ((∀ a b, p a 1 = p b 1 → p a 0 < p b 0 → p j 1 < p a 1 → ¬ RatPt (p a) (p b) (step5 χ n m col τ s p j)) ∧
        o * p f 0 < o * step5 χ n m col τ s p j 0 ∧ o * step5 χ n m col τ s p j 0 < o * p e 0 ∧
        p e 1 - step5 χ n m col τ s p j 1 ≤ p e 1 - p j 1 + fiveFarWidth o p e f / 2) := by
  obtain ⟨s1, s2⟩ := H.strict je jf
  have hj := H.low j je jf
  have hlt := H.lt
  have hW : fiveFarWidth o p e f = o * p e 0 - o * p f 0 := rfl
  obtain ⟨k, k1, k2, k3, all⟩ := fiveFourWhole_four hn H.ne je jf
  have hk := H.low k k1 k2
  have top : ∀ a, p a 1 = p e 1 → a = e ∨ a = f := fun a h => by
    by_contra hno
    obtain ⟨h1, h2⟩ := not_or.1 hno
    exact (H.low a h1 h2).ne h
  have ab : ∀ y z : ℝ, |y - z| = |o * y - o * z| := fun y z => by
    rw [← mul_sub, abs_mul]; rcases H.ho with h | h <;> rw [h] <;> norm_num
  have ne : ∀ r, o * p r 0 ≠ o * p j 0 → p r 0 ≠ p j 0 := fun r h h' => h (by rw [h'])
  have h : Kind5 m p col j (step5 χ n m col τ s p j) := kind_step hχ hp hs j
  generalize step5 χ n m col τ s p j = x at h ⊢
  rcases h with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h1, -, -, -, h3, h4⟩ | ⟨a, b, hl, hab, hi, si, -, -, -, -, -, -⟩
  · exact Or.inl h
  · exfalso
    rcases H.ho with rfl | rfl
    · rcases h f jf.symm with h | ⟨h, -⟩ <;> linarith
    · rcases h e je.symm with h | ⟨h, -⟩ <;> linarith
  · exfalso
    rcases H.ho with rfl | rfl
    · rcases h e je.symm with h | ⟨h, -⟩ <;> linarith
    · rcases h f jf.symm with h | ⟨h, -⟩ <;> linarith
  · right
    have b1 := h1 e (ne e s2.ne')
    have b2 := h1 f (ne f s1.ne)
    have b3 := b1
    rw [ab, ab (p e 0), abs_of_pos (by linarith : 0 < o * p e 0 - o * p j 0)] at b1
    rw [ab, ab (p f 0), abs_of_neg (by linarith : o * p f 0 - o * p j 0 < 0)] at b2
    have c1 := (abs_lt.1 b1).2
    have c2 := (abs_lt.1 b2).1
    refine ⟨fun a b hl hab h => h3 a b hl hab (Or.inl h.ne'), by linarith, by linarith, ?_⟩
    rcases h4 with h4 | h4 | ⟨A, B, h5, h6, h7, h8, h9⟩
    · linarith
    · have := h4 e (ne e s2.ne')
      rw [ab, abs_of_pos (by linarith : 0 < o * p e 0 - o * p j 0)] at this
      linarith
    · have tA : p A 1 = p e 1 := by
        rcases all A with h | h | h | h
        · rw [h]
        · rw [h, H.lev]
        · rw [h] at h6; exact absurd h6 (lt_irrefl _)
        · rcases all B with h' | h' | h' | h'
          · rw [h5, h']
          · rw [h5, h', H.lev]
          · rw [h'] at h8; exact absurd h8 (lt_irrefl _)
          · rw [h] at h7; rw [h'] at h8; linarith
      have eAB : p B 0 - p A 0 = fiveFarWidth o p e f := by
        rw [hW]
        rcases top A tA with rfl | rfl <;> rcases top B (h5 ▸ tA) with rfl | rfl <;> rcases H.ho with rfl | rfl <;> linarith
      unfold OnCirc at h9
      rw [radius_of (h7.trans h8), eAB, tA] at h9
      have hw := fiveFarWidth_pos H
      have := abs_le_of_sq_le_sq' (show (x 1 - p e 1) ^ 2 ≤ (fiveFarWidth o p e f / 2) ^ 2 by
        nlinarith [sq_nonneg (x 0 - midX (p A) (p B))]) (by linarith)
      linarith [this.1]
  · exfalso
    unfold OnCirc midX at hi si
    rw [radius_of hab] at hi si
    by_cases ht : p a 1 = p e 1
    · refine hC (fiveFourWhole_circle H fun i ie jf' => ?_)
      have hb := top b (hl ▸ ht)
      have ha := top a ht
      have hO : ((p i 0 - (p a 0 + p b 0) / 2) ^ 2 + (p i 1 - p a 1) ^ 2) = ((p b 0 - p a 0) / 2) ^ 2 := by
        rcases all i with h | h | h | h
        · exact absurd h ie
        · exact absurd h jf'
        · rw [h]; exact hi
        · rw [h]
          refine si k k3 (Distinct.sees_of fun l l1 l2 u u0 u1 _ e1 => ?_)
          have hu := mul_pos u0 (sub_pos.2 hk)
          have hu' := mul_pos (sub_pos.2 u1) (sub_pos.2 hj)
          have : p l 1 < p e 1 := by rw [← e1]; linarith
          rcases all l with h | h | h | h
          · rw [h] at this; exact lt_irrefl _ this
          · rw [h, H.lev] at this; exact lt_irrefl _ this
          · exact l1 h
          · exact l2 h
      rw [ht] at hO
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases H.ho with rfl | rfl <;>
        first | exact absurd hab (lt_irrefl _) | (exfalso; linarith) | linear_combination hO
    · have na : ∀ i, p i 1 = p a 1 → i = j ∨ i = k := fun i h => by
        rcases all i with h' | h' | h' | h'
        · exact absurd (by rw [← h, h']) ht
        · exact absurd (by rw [← h, h', H.lev]) ht
        · exact Or.inl h'
        · exact Or.inr h'
      have ha := na a rfl
      have hb := na b hl.symm
      have lk : p k 1 = p j 1 ∧ p a 1 = p j 1 := by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd hab (lt_irrefl _)
        · exact ⟨hl.symm, rfl⟩
        · exact ⟨hl, hl⟩
        · exact absurd hab (lt_irrefl _)
      have hO := si e je.symm (Distinct.sees_of fun l l1 l2 u u0 u1 _ e1 => by
        have h1 := mul_pos u0 (sub_pos.2 hj)
        have h2 := mul_pos (sub_pos.2 u1) (sub_pos.2 hj)
        rcases all l with h | h | h | h
        · exact l2 h
        · rw [h, H.lev] at e1; linarith
        · exact l1 h
        · rw [h, lk.1] at e1; linarith)
      obtain ⟨t1, t2⟩ := H.strict k1 k2
      have h1 : o * p a 0 < o * p e 0 := by rcases ha with rfl | rfl <;> assumption
      have h2 : o * p b 0 < o * p e 0 := by rcases hb with rfl | rfl <;> assumption
      have h3 : 0 < (o * p e 0 - o * p a 0) * (o * p e 0 - o * p b 0) := mul_pos (by linarith) (by linarith)
      have h4 : (o * p e 0 - o * p a 0) * (o * p e 0 - o * p b 0) = (p e 0 - p a 0) * (p e 0 - p b 0) := by
        rcases H.ho with rfl | rfl <;> ring
      nlinarith [sq_nonneg (p e 1 - p a 1)]

end Mid

/-! ## No heir place is taken without a full semicircle -/

section Keep

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {e f : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- One of the two sides of the next theorem: `e` goes out and `f` rests. -/
theorem fiveFourWhole_side (hχ : Chooser χ) (hp : Function.Injective p) (hn : n = 4) (hm : 1 < m) (H : Pair o p e f) (hC : ¬ Circle p)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (H' : Pair o (step5 χ n m col τ s p) e f)
    (h1 : 3 * fiveFarWidth o p e f ≤ o * step5 χ n m col τ s p e 0 - o * p e 0) (h2 : step5 χ n m col τ s p f = p f) :
    ¬ FiveFourWholeHeir m o (step5 χ n m col τ s p) e f := by
  rintro ⟨j, je, jf, h⟩
  obtain ⟨a1, a2, a3⟩ := fiveFourWhole_far hm H' h
  have eW : fiveFarWidth o p e f = o * p e 0 - o * p f 0 := rfl
  have eW' : fiveFarWidth o (step5 χ n m col τ s p) e f = o * step5 χ n m col τ s p e 0 - o * step5 χ n m col τ s p f 0 := rfl
  rw [eW'] at a1
  rw [h2] at a1
  have hw := fiveFarWidth_pos H
  have h3 := (H.strict je jf).2
  rcases fiveFourWhole_mid (m := m) (col := col) (τ := τ) hχ hp hn H hC hs je jf with h | ⟨-, -, h, -⟩
  · rw [h] at a1; linarith
  · linarith

/-- **With four robots, level ends, nobody on a heir place and not all on one semicircle: if no end goes inside in a round, nobody is on a heir place after it**, for every
choice. -/
theorem fiveFourWhole_keep (hχ : Chooser χ) (hp : Function.Injective p) (hn : n = 4) (hm : 1 < m) (H : Pair o p e f) (hC : ¬ Circle p)
    (hN : ¬ FiveFourWholeHeir m o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (H' : Pair o (step5 χ n m col τ s p) e f)
    (he : o * p e 0 ≤ o * step5 χ n m col τ s p e 0) (hf : o * step5 χ n m col τ s p f 0 ≤ o * p f 0)
    (le1 : step5 χ n m col τ s p e 1 = p e 1) : ¬ FiveFourWholeHeir m o (step5 χ n m col τ s p) e f := by
  have hb := fiveInside_broad H
  have eW : fiveFarWidth o p e f = o * p e 0 - o * p f 0 := rfl
  have hw := fiveFarWidth_pos H
  have ab : ∀ y z : ℝ, |y - z| = |o * y - o * z| := fun y z => by
    rw [← mul_sub, abs_mul]; rcases H.ho with h | h <;> rw [h] <;> norm_num
  obtain ⟨j0, j1, j2⟩ := fiveFourWhole_third (e := e) (f := f) hn
  -- the ways out
  have oute : step5 χ n m col τ s p e = p e ∨ (3 * fiveFarWidth o p e f ≤ o * step5 χ n m col τ s p e 0 - o * p e 0 ∧
      ∀ j, j ≠ e → j ≠ f → SeesOpaque p e j → 3 * (p e 1 - p j 1) ≤ o * step5 χ n m col τ s p e 0 - o * p e 0) := by
    rcases fiveFourWhole_turn (χ := χ) (m := m) (col := col) (τ := τ) hp hb H.ho H.he H.ne hs with h | ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact absurd h (not_lt.2 he)
    · right
      obtain ⟨l, l1, l2, l3⟩ := fiveFourWhole_other (o := o) hp (fun i hi => by
        by_cases ie : i = e
        · rw [ie]; exact H.lt
        · exact (H.strict ie hi).1) H.ne.symm j1 j2
      refine ⟨?_, fun j a b c => ?_⟩
      · have := h f l H.ne l1 l2.symm H.sees l3
        rw [ab, ← eW, abs_of_pos hw] at this
        linarith [abs_nonneg (p e 1 - p f 1)]
      · have := h j f a H.ne b c H.sees
        linarith [abs_nonneg (p e 0 - p j 0), le_abs_self (p e 1 - p j 1)]
  have outf : step5 χ n m col τ s p f = p f ∨ (3 * fiveFarWidth o p e f ≤ o * p f 0 - o * step5 χ n m col τ s p f 0 ∧
      ∀ j, j ≠ e → j ≠ f → SeesOpaque p f j → 3 * (p e 1 - p j 1) ≤ o * p f 0 - o * step5 χ n m col τ s p f 0) := by
    have S := Pair.swap H
    rcases fiveFourWhole_turn (χ := χ) (m := m) (col := col) (τ := τ) hp hb S.ho S.he S.ne hs with h | ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact absurd h (not_lt.2 (by linarith))
    · right
      obtain ⟨l, l1, l2, l3⟩ := fiveFourWhole_other (o := -o) hp (fun i hi => by
        by_cases ie : i = f
        · rw [ie]; exact S.lt
        · exact (S.strict ie hi).1) S.ne.symm j2 j1
      refine ⟨?_, fun j a b c => ?_⟩
      · have := h e l S.ne l1 l2.symm S.sees l3
        rw [abs_sub_comm, ab, ← eW, abs_of_pos hw] at this
        linarith [abs_nonneg (p f 1 - p e 1)]
      · have := h j e b S.ne a c S.sees
        rw [H.lev] at this
        linarith [abs_nonneg (p f 0 - p j 0), le_abs_self (p e 1 - p j 1)]
  rcases oute with e0 | ⟨e1, e2⟩ <;> rcases outf with f0 | ⟨f1, f2⟩
  · -- both rest
    rintro ⟨j, je, jf, h⟩
    have eW2 : fiveFarWidth o (step5 χ n m col τ s p) e f = fiveFarWidth o p e f := by unfold fiveFarWidth; rw [e0, f0]
    have eW3 : fiveFarWidth (-o) (step5 χ n m col τ s p) f e = fiveFarWidth o p e f := by rw [fiveBills_width_swap, eW2]
    rcases fiveFourWhole_mid (m := m) (col := col) (τ := τ) hχ hp hn H hC hs je jf with h' | ⟨h', -⟩
    · refine hN ⟨j, je, jf, ?_⟩
      unfold FivePairRoundsHeir at h ⊢
      rw [eW2, eW3, e0, f0, h'] at h
      rw [fiveBills_width_swap]
      exact h
    · have hj := H.low j je jf
      have hlt := H.lt
      unfold FivePairRoundsHeir at h
      rw [eW2, eW3, e0, f0, eW] at h
      have hm0 : 0 < m := by omega
      rcases H.ho with rfl | rfl
      · refine h' f e H.lev (by linarith) (by rw [H.lev]; exact hj) ?_
        rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact fiveFourWhole_rat hm0 (by linarith) (Or.inl rfl) (by linarith) (by rw [h4, H.lev]; ring)
        · exact fiveFourWhole_rat hm0 (by linarith) (Or.inr rfl) (by linarith) (by rw [h4]; ring)
      · refine h' e f H.lev.symm (by linarith) hj ?_
        rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact fiveFourWhole_rat hm0 (by linarith) (Or.inr rfl) (by linarith) (by rw [h4]; ring)
        · exact fiveFourWhole_rat hm0 (by linarith) (Or.inl rfl) (by linarith) (by rw [h4, H.lev]; ring)
  · exact fun h => fiveFourWhole_side hχ hp hn hm (Pair.swap H) hC hs (Pair.swap H') (by rw [fiveBills_width_swap]; linarith) e0
      (fiveFourWhole_heir_swap (by rw [neg_neg]; exact h))
  · exact fiveFourWhole_side hχ hp hn hm H hC hs H' e1 f0
  · -- both go out
    rintro ⟨j, je, jf, h⟩
    obtain ⟨-, -, a3⟩ := fiveFourWhole_far hm H' h
    have eW' : fiveFarWidth o (step5 χ n m col τ s p) e f = o * step5 χ n m col τ s p e 0 - o * step5 χ n m col τ s p f 0 := rfl
    have hj := H.low j je jf
    have deep : p e 1 - step5 χ n m col τ s p j 1 ≤ p e 1 - p j 1 + fiveFarWidth o p e f / 2 := by
      rcases fiveFourWhole_mid (m := m) (col := col) (τ := τ) hχ hp hn H hC hs je jf with h | ⟨-, -, -, h⟩
      · rw [h]; linarith
      · exact h
    rw [le1, eW'] at a3
    rcases fiveFourWhole_seen hn H je jf with h | h
    · have := e2 j je jf h; linarith
    · have := f2 j je jf h; linarith

end Keep

/-! ## Whole runs -/

section Rounds

variable {n m : ℕ} {col : Fin n → Fin m} {o : ℝ} {e f : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {k r t T : ℕ}

/-- **Which end goes inside** in a round from level ends: the one of the side `o`, or the other. -/
theorem fiveFourWhole_who {p q : Config n} (H : Pair o p e f) (h : Departure p q) : o * q e 0 < o * p e 0 ∨ -o * q f 0 < -o * p f 0 := by
  obtain ⟨o', e', ho', he', h⟩ := h
  have h3 : o' = o ∨ o' = -o := by rcases H.ho with rfl | rfl <;> rcases ho' with rfl | rfl <;> norm_num
  rcases h3 with rfl | rfl
  · rw [outer_unique he' H.he] at h; exact Or.inl h
  · rw [outer_unique he' H.hf] at h; exact Or.inr h

/-- An end that goes inside sees two colours, so there are two. -/
theorem fiveFourWhole_two (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0) : 1 < m := by
  obtain ⟨s, hs, es⟩ := hr.step r
  obtain ⟨i, hi, -⟩ := hr.twice e
  rcases fiveFourWhole_turn (χ := χ) (m := m) (col := col) (τ := σ r) (hr.inj r) (fiveInside_broad H) H.ho H.he H.ne hs with h | ⟨h, -⟩ | ⟨-, h⟩
  · rw [es, h] at he; exact absurd he (lt_irrefl _)
  · exact h
  · by_contra hm
    obtain ⟨j, j1, j2, j3, -⟩ := fivePairRounds_heirs (hr.inj r) H hs (by rw [← es]; exact he)
    have := h f j H.ne j1 j2.symm H.sees j3
    rw [← es] at this
    linarith [abs_nonneg (c r e 0 - c r f 0), abs_nonneg (c r e 1 - c r f 1)]

/-- **While `f` is alone on top the next state is of the same kind, or `f` and the other end are level and above all others.** -/
theorem fiveFourWhole_next (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o (c k) f) :
    FivePairRoundsTop o (c (k + 1)) f ∨ ∃ e, Outer o (c k) e ∧ Pair o (c (k + 1)) e f := by
  obtain ⟨j0, hj0, -⟩ := hr.twice f
  have hb := fivePairRounds_broad ho H hj0
  have hO := fivePairRounds_outer H
  have hd := fiveNextPair_quiet hχ hr hb ho hO H.low
  have R := run_rounds hχ hr k
  obtain ⟨s, hs, es⟩ := hr.step k
  have hf : c (k + 1) f = c k f := by rw [es]; exact fivePairRounds_stay (hr.inj k) ho H hs hj0
  obtain ⟨e, he⟩ := exists_outer (hr.inj k) f ho
  have ef : e ≠ f := fun h => by rw [h] at he; exact lt_irrefl _ (outer_opp hb ho he hO)
  have top : ∀ i, c k i 1 ≤ c k f 1 := fun i => by
    by_cases h : i = f
    · rw [h]
    · exact (H.low i h).le
  have mid : ∀ j, j ≠ e → j ≠ f → c (k + 1) j 1 < c (k + 1) f 1 := fun j je jf => by
    have n1 : ¬ Outer o (c k) j := fun h => je (outer_unique h he)
    have n2 : ¬ Outer (-o) (c k) j := fun h => jf (outer_unique h hO)
    have k3 : ¬ Outer 1 (c k) j ∧ ¬ Outer (-1) (c k) j := by
      rcases ho with rfl | rfl
      · exact ⟨n1, n2⟩
      · exact ⟨by simpa using n2, n1⟩
    rw [hf, es]
    rcases fiveInside_step (m := m) (col := col) hχ (hr.inj k) (τ := σ k) hs k3.1 k3.2 ⟨f, H.low j jf⟩ with h | ⟨-, -, a, h⟩
    · rw [h]; exact H.low j jf
    · exact h.trans_le (top a)
  by_cases hl : c (k + 1) e 1 < c (k + 1) f 1
  · left
    refine fivePairRounds_next hχ hr ho H fun j hj => ?_
    by_cases je : j = e
    · rw [je]; exact hl
    · exact mid j je hj
  · right
    have hσ : e ∈ σ k := by
      by_contra h
      exact hl (by rw [R.idle e h, hf]; exact H.low e ef)
    obtain ⟨h1, ⟨j, -, h2⟩, -⟩ := R.climb o e ho hb he hσ ⟨f, H.low e ef⟩
    have h3 : c (k + 1) f 1 = c (k + 1) e 1 := le_antisymm (not_lt.1 hl) (by rw [h2, hf]; exact top j)
    refine ⟨e, he, ho, R.outer hb hd ho he, R.outer hb hd (fiveInside_neg ho) hO, ?_, h3, fun j je jf => h3 ▸ mid j je jf⟩
    have := H.out e ef
    rw [hf]; linarith

/-- **After the climb that makes the next pair nobody is on a heir place**, for every number of robots. -/
theorem fiveFourWhole_climb (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hm : 1 < m) (ho : o = 1 ∨ o = -1)
    (H : FivePairRoundsTop o (c k) f) (he : Outer o (c k) e) (H' : Pair o (c (k + 1)) e f) : ¬ FiveFourWholeHeir m o (c (k + 1)) e f := by
  rintro ⟨j, je, jf, h⟩
  obtain ⟨a1, -, -⟩ := fiveFourWhole_far hm H' h
  have ef := H'.ne.symm
  have hb := fivePairRounds_broad ho H ef
  have hO := fivePairRounds_outer H
  have R := run_rounds hχ hr k
  obtain ⟨s, hs, es⟩ := hr.step k
  have hf : c (k + 1) f = c k f := by rw [es]; exact fivePairRounds_stay (hr.inj k) ho H hs ef
  have eW : fiveFarWidth o (c (k + 1)) e f = o * c (k + 1) e 0 - o * c (k + 1) f 0 := rfl
  rw [eW, hf] at a1
  have w0 := H.out e ef
  have hl := H'.lev
  rw [hf] at hl
  -- the end goes out far
  have far : 3 * (o * c k e 0 - o * c k f 0) ≤ o * c (k + 1) e 0 - o * c k e 0 := by
    rcases fiveFourWhole_turn (χ := χ) (m := m) (col := col) (τ := σ k) (hr.inj k) hb ho he H'.ne hs with h | ⟨-, h⟩ | ⟨⟨y, h1, h2⟩, h3⟩
    · rw [← es] at h; rw [h] at hl; exact absurd hl (H.low e ef).ne'
    · rw [← es] at h; exact absurd h (not_lt.2 (fiveNextPair_out hχ hr hb ho hO H.low he))
    · rw [← es] at h2 h3
      have yf : y = f := by
        by_contra hno
        exact absurd (hl.trans h2) (H.low y hno).ne'
      rw [yf] at h1
      have sf := (h1.resolve_left ef.symm).2
      obtain ⟨l, l1, l2, l3⟩ := fiveFourWhole_other (hr.inj k) H.out ef je jf
      have h4 := h3 f l ef.symm l1 l2.symm sf l3
      have h5 : |c k e 0 - c k f 0| = o * c k e 0 - o * c k f 0 := by
        rcases ho with rfl | rfl
        · rw [abs_of_pos (by linarith)]; ring
        · rw [abs_of_neg (by linarith)]; ring
      rw [h5] at h4
      linarith [abs_nonneg (c k e 1 - c k f 1)]
  -- the others stay between the old columns
  have mid : o * c (k + 1) j 0 ≤ o * c k e 0 := by
    have n1 : ¬ Outer o (c k) j := fun h => je (outer_unique h he)
    have n2 : ¬ Outer (-o) (c k) j := fun h => jf (outer_unique h hO)
    have k3 : ¬ Outer 1 (c k) j ∧ ¬ Outer (-1) (c k) j := by
      rcases ho with rfl | rfl
      · exact ⟨n1, n2⟩
      · exact ⟨by simpa using n2, n1⟩
    rcases R.mid j k3.1 k3.2 with h | ⟨h1, -, h3⟩ | ⟨a, b, -, -, -, xa, xb, -, -⟩
    · rw [h]; exact he.le j
    · by_cases hc : c k e 0 = c k j 0
      · have := h3 o ho fun i => by rw [← hc]; exact he.le i
        rw [hc]; exact this.le
      · have h4 := h1 e hc
        have h5 := he.le j
        have h6 := abs_lt.1 h4
        rcases ho with rfl | rfl
        · rw [abs_of_nonneg (by linarith)] at h6; linarith [h6.2]
        · rw [abs_of_nonpos (by linarith)] at h6; linarith [h6.1]
    · have ha := he.le a
      have hb := he.le b
      rcases ho with rfl | rfl <;> linarith
  linarith

/-- **A calm state**: one robot is alone on top, further on its side than all others; or there are level ends above all others, and nobody is on a heir place. -/
def FiveFourWholeCalm (m : ℕ) (p : Config n) : Prop :=
  (∃ o f, (o = 1 ∨ o = -1) ∧ FivePairRoundsTop o p f) ∨ ∃ o e f, Pair o p e f ∧ ¬ FiveFourWholeHeir m o p e f

/-- **From a calm state no end goes inside, and the next state is calm**, for every choice, with four robots that are not all on one semicircle. -/
theorem fiveFourWhole_calm (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 4) (hm : 1 < m) (hC : ¬ Circle (c k)) (H : FiveFourWholeCalm m (c k)) :
    ¬ Departure (c k) (c (k + 1)) ∧ FiveFourWholeCalm m (c (k + 1)) := by
  rcases H with ⟨o, f, ho, H⟩ | ⟨o, e, f, H, hN⟩
  · obtain ⟨j0, hj0, -⟩ := hr.twice f
    refine ⟨fiveNextPair_quiet hχ hr (fivePairRounds_broad ho H hj0) ho (fivePairRounds_outer H) H.low, ?_⟩
    rcases fiveFourWhole_next hχ hr ho H with h | ⟨e, he, h⟩
    · exact Or.inl ⟨o, f, ho, h⟩
    · exact Or.inr ⟨o, e, f, h, fiveFourWhole_climb hχ hr hm ho H he h⟩
  · obtain ⟨s, hs, es⟩ := hr.step k
    have he : o * c k e 0 ≤ o * c (k + 1) e 0 := by
      by_contra hno
      obtain ⟨j, j1, j2, -, j3, -⟩ := fivePairRounds_heirs (hr.inj k) H hs (by rw [← es]; exact not_le.1 hno)
      exact hN ⟨j, j1, j2, Or.inl j3⟩
    have hf : o * c (k + 1) f 0 ≤ o * c k f 0 := by
      by_contra hno
      obtain ⟨j, j1, j2, -, j3, -⟩ := fivePairRounds_heirs (hr.inj k) (Pair.swap H) hs (by rw [← es]; linarith [not_le.1 hno])
      exact hN ⟨j, j2, j1, Or.inr j3⟩
    obtain ⟨H', le1⟩ := fiveInside_pair hχ hr H he hf
    refine ⟨fun h => ?_, Or.inr ⟨o, e, f, H', ?_⟩⟩
    · rcases fiveFourWhole_who H h with h | h <;> linarith
    · rw [es] at H' he hf le1 ⊢
      exact fiveFourWhole_keep hχ (hr.inj k) hn hm H hC hN hs H' he hf le1

/-- **With four robots both ends go inside in one round only from a full semicircle.** -/
theorem fiveFourWhole_both (hr : Run (step5 χ) col σ c) (hn : n = 4) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (hf : o * c r f 0 < o * c (r + 1) f 0) : Circle (c r) := by
  obtain ⟨s, hs, es⟩ := hr.step r
  have hm := fiveFourWhole_two hr H he
  obtain ⟨j, j1, j2, -, j3, -⟩ := fivePairRounds_heirs (hr.inj r) H hs (by rw [← es]; exact he)
  obtain ⟨l, l1, l2, -, l3, -⟩ := fivePairRounds_heirs (hr.inj r) (Pair.swap H) hs (by rw [← es]; linarith)
  have jl : l ≠ j := fun h => by
    rw [h] at l3
    have h1 := j3.1
    have h2 := l3.1
    rw [fiveBills_width_swap] at h2
    have := mul_pos (fiveFarWidth_pos H) (fiveFourWhole_cos hm).1
    linarith
  obtain ⟨k, k1, k2, k3, all⟩ := fiveFourWhole_four hn H.ne j1 j2
  have kl : k = l := by
    rcases all l with h | h | h | h
    · exact absurd h l2
    · exact absurd h l1
    · exact absurd h jl
    · exact h.symm
  refine fiveFourWhole_circle H fun i i1 i2 => ?_
  rcases all i with h | h | h | h
  · exact absurd h i1
  · exact absurd h i2
  · rw [h]; exact fiveFourWhole_on j3
  · rw [h, kl]
    have := fiveFourWhole_on l3
    rw [H.lev] at this
    linear_combination this

/-- **(1) A round of a run in which an end goes inside, from level ends above all others**: either exactly one goes inside, and then all hypotheses of
`FiveNextPair.fiveNextPair_comes` and `FiveCircleMoves.fiveCircleMoves_pair` hold, for the one that goes inside as the first, but for `n ≤ 4`, `Chooser` and `Run`; or both do.  For every number of robots and every choice. -/
theorem fiveFourWhole_fulfils (H : Pair o (c r) e f) (h : Departure (c r) (c (r + 1))) :
    (∃ o' e' f' A B δ, (o' = o ∧ e' = e ∧ f' = f ∨ o' = -o ∧ e' = f ∧ f' = e) ∧ Pair o' (c r) e' f' ∧ o' * c (r + 1) e' 0 < o' * c r e' 0 ∧
      o' * c (r + 1) f' 0 ≤ o' * c r f' 0 ∧ 0 ≤ B ∧ 1 / 2 ≤ δ ∧ FiveBillsState o' (c r) e' f' A B δ) ∨
    (o * c (r + 1) e 0 < o * c r e 0 ∧ o * c r f 0 < o * c (r + 1) f 0) := by
  by_cases h1 : o * c (r + 1) e 0 < o * c r e 0
  · by_cases h2 : o * c r f 0 < o * c (r + 1) f 0
    · exact Or.inr ⟨h1, h2⟩
    · obtain ⟨A, B, δ, -, hB, hδ, hS⟩ := fiveAfterBoth_some H
      exact Or.inl ⟨o, e, f, A, B, δ, Or.inl ⟨rfl, rfl, rfl⟩, H, h1, not_lt.1 h2, hB, hδ, hS⟩
  · have h2 := (fiveFourWhole_who H h).resolve_left h1
    obtain ⟨A, B, δ, -, hB, hδ, hS⟩ := fiveAfterBoth_some (Pair.swap H)
    exact Or.inl ⟨-o, f, e, A, B, δ, Or.inr ⟨rfl, rfl, rfl⟩, Pair.swap H, h2, by linarith, hB, hδ, hS⟩

/-- **After an end went inside the state is calm**, with four robots that were not all on one semicircle; and exactly one end went inside. -/
theorem fiveFourWhole_after (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 4) (H : Pair o (c r) e f) (hC : ¬ Circle (c r))
    (h : Departure (c r) (c (r + 1))) : 1 < m ∧ FiveFourWholeCalm m (c (r + 1)) := by
  rcases fiveFourWhole_fulfils H h with ⟨o', e', f', A, B, δ, -, H', h1, h2, hB, hδ, hS⟩ | ⟨h1, h2⟩
  · exact ⟨fiveFourWhole_two hr H' h1, Or.inl ⟨o', f', H'.ho, fivePairRounds_start hχ hr H' h1 h2 hB hδ hS⟩⟩
  · exact absurd (fiveFourWhole_both hr hn H h1 h2) hC

/-- From a calm state on no end goes inside before the first full semicircle. -/
theorem fiveFourWhole_quiet (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 4) (hm : 1 < m) (H : FiveFourWholeCalm m (c t))
    (hC : ∀ k, t ≤ k → k < T → ¬ Circle (c k)) : ∀ k, t ≤ k → k ≤ T → FiveFourWholeCalm m (c k) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact fun _ => H
  | succ k hk ih => exact fun h => (fiveFourWhole_calm hχ hr hn hm (hC k hk (by omega)) (ih (by omega))).2

/-- **(2) With four robots, from level ends above all others until the first full semicircle, there is at most one round in which an end goes inside**, for every choice and every
fair schedule. -/
theorem fiveFourWhole_once (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 4) (H : Pair o (c t) e f) (hC : ∀ k, t ≤ k → k < T → ¬ Circle (c k)) :
    (departures c t T).card ≤ 1 := by
  rcases Nat.lt_or_ge T t with h | htT
  · unfold departures; rw [Finset.Ico_eq_empty (by omega)]; simp
  refine Finset.card_le_one.2 ?_
  have key : ∀ a ∈ departures c t T, ∀ b ∈ departures c t T, ¬ a < b := by
    intro a ha b hb hlt
    unfold departures at ha hb
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
    obtain ⟨⟨a1, a2⟩, a3⟩ := ha
    obtain ⟨⟨b1, b2⟩, b3⟩ := hb
    -- the first round in which an end goes inside
    have hex : ∃ r, t ≤ r ∧ Departure (c r) (c (r + 1)) := ⟨a, a1, a3⟩
    obtain ⟨r1, r2⟩ := Nat.find_spec hex
    have hmin : ∀ r, t ≤ r → r < Nat.find hex → ¬ Departure (c r) (c (r + 1)) := fun r h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩
    have hle : Nat.find hex ≤ a := Nat.find_min' hex ⟨a1, a3⟩
    generalize Nat.find hex = r at r1 r2 hmin hle
    have stay : ∀ k, t ≤ k → k ≤ r → Pair o (c k) e f := fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => exact fun _ => H
      | succ k hk ih =>
        intro h
        have K := ih (by omega)
        have hd := hmin k hk (by omega)
        exact (fiveInside_pair hχ hr K (not_lt.1 fun h => hd ⟨o, e, K.ho, K.he, h⟩)
          (by by_contra h; exact hd ⟨-o, f, fiveInside_neg K.ho, K.hf, by linarith [not_le.1 h]⟩)).1
    obtain ⟨hm, K⟩ := fiveFourWhole_after hχ hr hn (stay r r1 le_rfl) (hC r r1 (by omega)) r2
    have K' := fiveFourWhole_quiet (T := T) hχ hr hn hm K (fun k h1 h2 => hC k (by omega) h2) b (by omega) b2.le
    exact (fiveFourWhole_calm hχ hr hn hm (hC b b1 b2) K').1 b3
  intro a ha b hb
  exact le_antisymm (not_lt.1 (key b hb a ha)) (not_lt.1 (key a ha b hb))

/-- **The inequality of `Leaves5` with `k = 3` for four robots, from a round with level ends above all others**, for every choice: until the goal of Lemma 3 the ends that go inside
cost at most `3 n`. -/
theorem fiveFourWhole_leaves (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 4) (H : Pair o (c t) e f)
    (hG : ∀ k, t ≤ k → k < T → ¬ Goal3 n m col (c k)) : leaveCost σ c t T ≤ 3 * n := by
  have h1 := fiveFourWhole_once hχ hr hn H fun k a b h => hG k a b (Or.inl h)
  have h2 : leaveCost σ c t T ≤ (departures c t T).card * (2 * n + 2) := by
    unfold leaveCost
    refine Finset.sum_le_card_nsmul _ _ _ fun r _ => ?_
    have := loss_le_all (σ r) (c r) (c (r + 1))
    omega
  have h3 := Nat.mul_le_mul_right (2 * n + 2) h1
  subst hn; omega

/-- **(1), (2) together: four robots, an end goes inside in round `r`, from level ends above all others that are not all on one semicircle.**  Then exactly one end goes inside; the next pair
comes, at `v`, with at most ten rounds before it in which robots that are no ends move; and from round `r + 1` until the first full semicircle no end goes inside, also not over the next pair. -/
theorem fiveFourWhole_pair (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 4) (H : Pair o (c r) e f) (hC : ¬ Circle (c r))
    (h : Departure (c r) (c (r + 1))) :
    ∃ o' e' f' B δ v g, (o' = o ∧ e' = e ∧ f' = f ∨ o' = -o ∧ e' = f ∧ f' = e) ∧ FiveNextPairAt o' c e' f' B δ r v g ∧ fiveInsideMoves c r v ≤ 10 ∧
      ∀ T, (∀ k, r + 1 ≤ k → k ≤ T → ¬ Circle (c k)) → ∀ k, r + 1 ≤ k → k ≤ T → ¬ Departure (c k) (c (k + 1)) := by
  obtain ⟨hm, K⟩ := fiveFourWhole_after hχ hr hn H hC h
  rcases fiveFourWhole_fulfils H h with ⟨o', e', f', A, B, δ, h0, H', h1, h2, hB, hδ, hS⟩ | ⟨h1, h2⟩
  · obtain ⟨v, g, h3, h4⟩ := fiveCircleMoves_pair hχ hr hn.le H' h1 h2 hB hδ hS
    refine ⟨o', e', f', B, δ, v, g, h0, h3, h4, fun T hT k k1 k2 => ?_⟩
    exact (fiveFourWhole_calm hχ hr hn hm (hT k k1 k2) (fiveFourWhole_quiet hχ hr hn hm K (fun i a b => hT i a (by omega)) k k1 k2)).1
  · exact absurd (fiveFourWhole_both hr hn H h1 h2) hC

end Rounds

/-! ## An example run -/

section Example

open FourRise (brk_two)

variable {χ : Choice}

/-- **The start of the example**: two level ends, a robot on the heir place of the left end, and one behind it as seen from this end, outside the disc. -/
def fiveFourWholeStart : Config 4 :=
  ![!₂[-1, 0], !₂[1, 0], !₂[-Real.cos (brk 2), -Real.sin (brk 2)], !₂[1 - 2 * Real.cos (brk 2), -2 * Real.sin (brk 2)]]

/-- **An example run for the hypotheses of `fiveFourWhole_pair` and `fiveFourWhole_once`**, for every `Chooser χ`: four robots, two colours, level ends above the others, not all on one semicircle, and
the left end goes inside in round `0`. -/
theorem fiveFourWhole_run (hχ : Chooser χ) : ∃ (col : Fin 4 → Fin 2) (σ : RoundSchedule (Fin 4)) (c : ℕ → Config 4),
    Run (step5 χ) col σ c ∧ Pair (-1) (c 0) 0 1 ∧ ¬ Circle (c 0) ∧ Departure (c 0) (c 1) := by
  obtain ⟨h1, h2, h3⟩ := brk_two
  obtain ⟨c0, c1, s1⟩ := fiveFourWhole_cos (m := 2) (by norm_num)
  have four : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    intro i; fin_cases i <;> simp
  have q0 : fiveFourWholeStart 0 0 = -1 ∧ fiveFourWholeStart 0 1 = 0 := by simp [fiveFourWholeStart]
  have q1 : fiveFourWholeStart 1 0 = 1 ∧ fiveFourWholeStart 1 1 = 0 := by simp [fiveFourWholeStart]
  have q2 : fiveFourWholeStart 2 0 = -Real.cos (brk 2) ∧ fiveFourWholeStart 2 1 = -Real.sin (brk 2) := by simp [fiveFourWholeStart]
  have q3 : fiveFourWholeStart 3 0 = 1 - 2 * Real.cos (brk 2) ∧ fiveFourWholeStart 3 1 = -2 * Real.sin (brk 2) := by simp [fiveFourWholeStart]
  have hinj : Function.Injective fiveFourWholeStart := by
    intro i j h
    have g0 := congrArg (fun q : P => q 0) h
    have g1 := congrArg (fun q : P => q 1) h
    simp only at g0 g1
    rcases four i with rfl | rfl | rfl | rfl <;> rcases four j with rfl | rfl | rfl | rfl <;> first
      | rfl
      | (exfalso; simp only [q0.1, q0.2, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2] at g0 g1; linarith)
  let col : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  have hs : ∀ i : Fin 4, (fun _ => 1 : Fin 4 → ℝ) i = 1 ∨ (fun _ => 1 : Fin 4 → ℝ) i = -1 := fun _ => Or.inl rfl
  have tw : Twice col := by
    intro i
    rcases four i with rfl | rfl | rfl | rfl
    · exact ⟨1, by simp, rfl⟩
    · exact ⟨0, by simp, rfl⟩
    · exact ⟨3, by simp, rfl⟩
    · exact ⟨2, by simp, rfl⟩
  have hr := fiveNextPair_isRun (col := col) hχ tw (fiveNextPair_sched (A := {0}) ⟨0, by simp⟩) (s := fun _ _ => 1) (fun _ => hs) hinj
  have H : Pair (-1) fiveFourWholeStart 0 1 := by
    refine ⟨Or.inr rfl, fun j hj => Or.inl ?_, fun j hj => Or.inl ?_, by rw [q0.1, q1.1]; norm_num, by rw [q0.2, q1.2], fun j j0 j1 => ?_⟩
    · rcases four j with rfl | rfl | rfl | rfl
      · exact absurd rfl hj
      · rw [q0.1, q1.1]; norm_num
      · rw [q2.1, q0.1]; linarith
      · rw [q3.1, q0.1]; linarith
    · rcases four j with rfl | rfl | rfl | rfl
      · rw [q0.1, q1.1]; norm_num
      · exact absurd rfl hj
      · rw [q2.1, q1.1]; linarith
      · rw [q3.1, q1.1]; linarith
    · rcases four j with rfl | rfl | rfl | rfl
      · exact absurd rfl j0
      · exact absurd rfl j1
      · rw [q2.2, q0.2]; linarith
      · rw [q3.2, q0.2]; linarith
  have hid : ¬ SeesOpaque fiveFourWholeStart 0 3 := fun h => by
    refine h 2 (by simp) (by simp) ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    refine P_ext ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q0.1, q3.1, q2.1]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q0.2, q3.2, q2.2]; ring
  have s2 : SeesOpaque fiveFourWholeStart 0 2 := Distinct.sees_of fun l l1 l2 b b0 b1 _ e1 => by
    rw [q0.2, q2.2] at e1
    rcases four l with rfl | rfl | rfl | rfl
    · exact l1 rfl
    · rw [q1.2] at e1; nlinarith
    · exact l2 rfl
    · rw [q3.2] at e1; nlinarith
  have efl : fl 1 fiveFourWholeStart = fiveFourWholeStart := by
    funext i; exact P_ext (by rw [flip_zero', one_mul]) (by rw [flip_one'])
  have G : fiveFourWholeStart 0 0 < rule5By χ (fiveFourWholeStart 0) (globalView col fiveFourWholeStart 0) 0 := by
    have K := fiveFourWhole_on (m := 2) (o := -1) (p := fiveFourWholeStart) (e := 0) (f := 1) (j := 2) (by
      unfold FivePairRoundsHeir fiveFarWidth
      rw [q0.1, q0.2, q1.1, q2.1, q2.2]; constructor <;> ring)
    refine fiveNextPair_goes (col := col) χ (a := 0) (b := 1) (j := 2) (by rw [q0.2, q1.2]) (fun i hi => ?_) (fun i hi => ?_) (by simp) H.sees
      (fun i i0 i1 si => ?_) (by simp) s2 ?_ ⟨1, 2, by simp, by simp, H.sees, s2, by simp [col]⟩
    · rcases H.he i hi with h | ⟨-, h⟩
      · linarith
      · exact absurd h (not_lt.2 (series_bd H i).2.2)
    · rcases H.hf i hi with h | ⟨-, h⟩
      · linarith
      · rw [H.lev] at h; exact absurd h (not_lt.2 (series_bd H i).2.2)
    · rcases four i with rfl | rfl | rfl | rfl
      · exact absurd rfl i0
      · exact absurd rfl i1
      · refine ⟨H.low 2 i0 i1, ?_⟩
        unfold OnCirc midX
        rw [radius_of (by rw [q0.1, q1.1]; norm_num)]
        linear_combination K
      · exact absurd si hid
    · refine Prod.ext ?_ ?_
      · simp only [Program.unit, polar]
        rw [radius_of (by rw [q0.1, q1.1]; norm_num)]; unfold midX
        rw [q0.1, q1.1, q2.1]; norm_num
      · simp only [Program.unit, polar]
        rw [radius_of (by rw [q0.1, q1.1]; norm_num), q0.1, q1.1, q0.2, q2.2]; norm_num
  refine ⟨col, _, _, hr, H, fun hC => hid (hC.sees hinj (by simp)), -1, 0, Or.inr rfl, H.he, ?_⟩
  have e1 : fiveNextPairRun χ col (fiveNextPairSched {0}) (fun _ _ => 1) fiveFourWholeStart 1 0 = Program.flip 1 (rule5By χ (fl 1 fiveFourWholeStart 0)
      (globalView col (fl 1 fiveFourWholeStart) 0)) := by
    rw [← dest5 (Or.inl rfl)]; exact ite_eq_left (by simp [fiveNextPairSched])
  show -1 * fiveNextPairRun χ col (fiveNextPairSched {0}) (fun _ _ => 1) fiveFourWholeStart 1 0 0 < -1 * fiveFourWholeStart 0 0
  rw [e1, flip_zero', one_mul, efl]
  linarith

end Example

end

end MobilityMatters.Survey.Separation.Opaque.FiveFourWhole

