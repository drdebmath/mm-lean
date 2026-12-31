module

public import MobilityMatters.Survey.Separation.Opaque.FiveToSemicircle
public import MobilityMatters.Survey.Separation.Opaque.FiveShallow
public import MobilityMatters.Survey.Separation.Opaque.FiveLemma5
public import MobilityMatters.Survey.Separation.Opaque.FiveDistinct

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: four robots, from the first full semicircle to the separated final state

Hub task #7335 (continues #7331, `Opaque/FiveToSemicircle.lean`), on **our revised program** (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the
algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23: Lemma 1, p. 16, Lemma 3, pp. 18-19, Lemma 4, p. 20, the return
G9, Lemma 5, p. 21, Lemma 6, p. 22).  **Four robots of any colours separate within 829 epochs from every admitted start**, without any open statement as a
hypothesis.  This is a statement for four robots only.  **It is not Theorem 1**, which is for every number of robots, and no survey row is booked.

"Every choice" means every `χ` with `Chooser χ` (there is one, `FourLevel.chooser_chooseTwo`); `Run` is a fair SSYNC run with distinct positions and every colour on two
robots.  `Level`: the two ends are level.  `Circle`: all robots are on one full semicircle.  `Done`: the final state, separated, and nobody ever moves again.  `Last3`: the end phase.
`SameExt3`: the ends have one colour and nobody is on a heir place (`NoHeir3`).  `Goal3`: `Circle`, or two colours and `Last3`.  `Departure`: an end goes inside in this round.
`m` is the number of colours in the palette.

| source | Lean name | status |
|---|---|---|
| nobody is on a heir place over two level robots one of which is an end | `FiveFourAfterClear` | DEFINED |
| an end that goes out above a robot in its sight: how far, and to which level | `fiveFourAfter_out` | PROVED, hypotheses: distinct robots, not all in one column, signs `1` or `-1`, the end moves and not inwards, a third robot above the lower one |
| one round with somebody between the ends on the highest level | `fiveFourAfter_high` | PROVED, hypotheses: `Chooser χ`, distinct robots, `n = 4`, `1 < m`, not all in one column, signs, no `Departure` |
| a calm state of #7280 is clear | `fiveFourAfter_calm` | PROVED, hypothesis: `FiveFourWholeCalm` |
| **(1) one round**: clear stays clear, and no end goes inside | `fiveFourAfter_round` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, `1 < m`, not all in one column, no `Circle`, clear before |
| (1) until the first full semicircle | `fiveFourAfter_quiet` | PROVED, the same hypotheses, no `Circle` before |
| `NoHeir3` with level ends gives clear, and back on a full semicircle | `fiveFourAfter_clear`, `fiveFourAfter_noHeir`; helpers `fiveFourAfter_ends`, `fiveFourAfter_place`, `fiveFourAfter_width` | PROVED, hypotheses: `Level` and `NoHeir3`; the half disc `Diam` and clear |
| **(1) `FlagBack5` for four robots** | `fiveFourAfter_flagBack` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, `1 < m`, `Level` and `SameExt3` in round `t`, no `Circle` from `t` to `u - 1`, `Circle` in round `u`; the palette of one colour (`m = 1`) is not covered |
| **(2) a final state that is not on one semicircle has two colours and is `Last3`**, for every number of robots | `fiveFourAfter_last` | PROVED, hypotheses: `Chooser χ`, distinct robots, every colour on two robots, two robots or more, `Done`, not `Circle` |
| within `k` epochs from `A` to `B`, for four robots; from `LeadsTo`, a weaker goal, one after the other | `FiveFourAfterLeads`, `fiveFourAfter_of`, `fiveFourAfter_imp`, `fiveFourAfter_trans` | DEFINED, PROVED |
| (2) `Goal3` within 108 epochs from every start | `fiveFourAfter_goal` | PROVED, hypotheses: `Chooser χ`; inside `FiveFourAfterLeads`: `Run`, `n = 4` |
| a `Pair` has level ends | `fiveFourAfter_level` | PROVED, hypothesis: `Pair` |
| **(3) Lemma 1 for four robots**, 39 epochs, with the flag | `fiveFourAfter_lemma1` | PROVED, the same hypotheses; with the flag also two colours, and `SameExt3` with all robots on one circle at the start |
| **(3) Lemma 3 for four robots**, 108 epochs, with the flag | `fiveFourAfter_lemma3` | PROVED, the same hypotheses; level ends at the start; with the flag also two colours |
| the flag from all robots on one circle to the first full semicircle, 108 epochs | `fiveFourAfter_flagged` | PROVED, the same hypotheses, two colours |
| after an opening because of a heir: a full semicircle without heirs and codes, 108 epochs | `fiveFourAfter_rebuild` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4`, two colours, the opening |
| **(3) Lemma 4 for four robots**, 117 epochs, with the flag | `fiveFourAfter_lemma4` | PROVED, `Chooser χ`, `Run`, `n = 4`, two colours, `Circle` |
| (3) the return G9 for four robots, 124 epochs | `fiveFourAfter_return` | PROVED, `Chooser χ`, `Run`, `n = 4`, two colours, `Grid3` |
| (3) from grid points to the final state, 604 epochs | `fiveFourAfter_grid` | PROVED, the same hypotheses |
| **(3) the final state within 829 epochs from every start** | `fiveFourAfter_done` | PROVED, hypotheses: `Chooser χ`, `Run`, `n = 4` |
| **(3) four robots separate within 829 epochs, in the model of Theorem 1** | `fiveFourAfter_separate`, `fiveFourAfter_exists` | PROVED, hypotheses: `Chooser χ` (first one only), an admitted world with `n = 4` |
| `FlagBack5` for every `n` | `FiveWidenings.FlagBack5` | FALSE for `n = 5` (`FiveFlagFive.lean`, hub task 7346), not used |
| the bound on the moves of the ends (Lemma 3, pp. 18-19, for our `step5`) | `RevisedFive.Widenings5` | FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.  Not used |
| the all-choices six-robot bound on our `step5`: `Goal3` within `K` epochs from every start (Lemma 3, pp. 18-19; Theorem 1, p. 23) | `∀ χ, Chooser χ → FiveCircleFlagGoal χ 6 K` (for every `K`) | FALSE as a statement for every choice and every `K` (`SixGoalEndsThree.sixGoalEndsThree_goal`, PROVED, no hypothesis): one `χ` with `Chooser χ` has `¬ FiveCircleFlagGoal χ 6 K` for every `K`; it does not refute other individual choices.  Not used |
| the other open statements, for every `n` | `Wides5`, `Leaves5`, `Quiet5`, `Lifts5`, `Relays5`, `Answers5` | OPEN, not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

Used from other files: Lemma 5 (`FiveLemma5.lemma5R_step5`, 90 epochs per robot), Lemma 6 (`RevisedFive.lemma6R_step5`), `FiveFresh.fresh5`, `FiveDistinct.distinct5`,
`FiveShallow.flagKept5_two`, `FiveToSemicircle.fiveToSemicircle_start`, `FiveFourWhole.fiveFourWhole_calm`, `FiveFirstPair.fiveFirstPair_round`.  All are proved.

## The argument

**(1)** While nobody is on a heir place no end goes inside (#7280, #7316).  So the ends stay the same robots, and it is to be shown that nobody comes to a heir place.  With one or two
robots on the highest level and no third one between the ends this is the calm state of #7280.  Let `u` be on the highest level between the ends, and let
the ends be level after the round, `W` apart, with `j` on a heir place: `j` is more than `2/5 W` deep and more than `W/4` away from both columns.
* `j` sinks.  Its way down is less than a third of its way to the nearer column, so less than `W/6`; the ends climb by less than `W/3` in all to a level in sight, at most `W/6` each.
  Too little.
* `j` rests.  Then it is below `u` and sees both ends.  If no end moves, it was on the heir place before.  An end that moves goes out by three times its way to every robot in sight.  If one
  end moves, it sees the other one or a robot in the same column or at the same height, and `j` is too near to the other column, or not deep enough.  If both move, `j` is at most `W/3` deep.

**(2)** In a final state everybody sees everybody (`FiveWaiting.quiet_all`), and the rule of the fifth revision is that of the third one.  A robot between the ends that rests has a legal
view; the one inside gives two colours and ends of one colour, and no robot is in an arc of a leader.  This is `Last3`.

**(3)** The epochs: `108` to `Goal3`; with one colour this is the final state.  Else `1 + 108 + 8` to the grid points (Lemma 4; a robot on a heir place opens the semicircle once), `4 + 108 + 8 + 4` to
ends of one colour with all robots on one circle (the return G9), `108` to a full semicircle, now with the flag by (1), `8` to the grid points, `360` for Lemma 5 and `4` for Lemma 6.
Together `829`.  The number is not sharp.

For five robots or more (1) fails at the start: that no end goes inside without a heir, and that `j` is in sight of both ends, is known for four robots only.

## The search before the proof

Scratch program in the notes of #7335 (not in the repository); exact arithmetic; the free places of the moves are samples.  25165 starts with level ends and nobody on a heir place, 13731 random and 11434
planted (a robot near a heir place 4643, on a ray to it 2151, on the highest level 4640): no robot comes to a heir place, no end goes inside, and all reach a full semicircle in at most 4
epochs.  Controls: with ends that go out eight times less far there is no heir either, so this control does not discriminate; with aimed landings of the ends 110 of 3130 runs get a heir; from a planted heir
880 of 4544 starts show it.  Whole runs to the final state were not repeated.  This is evidence, no proof.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FiveFourAfter

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Revised
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (Diam unitOf)
open MobilityMatters.Survey.Separation.Opaque.Counting (epochsBetween_split holdsFrom_monotone)
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo
open MobilityMatters.Survey.Separation.Opaque.RevisedThree
open MobilityMatters.Survey.Separation.Opaque.RevisedFour
open MobilityMatters.Survey.Separation.Opaque.ThreeGrid
open MobilityMatters.Survey.Separation.Opaque.TwoGrid (NoH diam_ends ends_unique)
open MobilityMatters.Survey.Separation.Opaque.FourLevel (Choice Chooser)
open MobilityMatters.Survey.Separation.Opaque.RevisedFive
open MobilityMatters.Survey.Separation.Opaque.FiveLifts
open MobilityMatters.Survey.Separation.Opaque.FiveWidenings
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveFar
open MobilityMatters.Survey.Separation.Opaque.FivePairRounds
open MobilityMatters.Survey.Separation.Opaque.FiveFourWhole
open MobilityMatters.Survey.Separation.Opaque.FiveFirstPair
open MobilityMatters.Survey.Separation.Opaque.FiveToSemicircle
open MobilityMatters.Survey.Separation.Opaque.FiveShallow (flagKept5_two two_le_of_twoColours)
open MobilityMatters.Survey.Separation.Opaque.FiveLemma5 (lemma5R_step5)
open MobilityMatters.Survey.Separation.Opaque.FiveDistinct (distinct5)
open MobilityMatters.Survey.Separation.Opaque.FiveFresh (fresh5)

noncomputable section

open Classical

/-! ## (1) Nobody on a heir place: one round -/

section Clear

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {o : ℝ} {e f g j w : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- **Nobody is on a heir place** over two level robots one of which is an end: neither over an end and a robot between the ends on the highest level, nor over the two ends if they are level. -/
def FiveFourAfterClear (m : ℕ) (p : Config n) : Prop :=
  ¬ FiveFirstPairHeir m p ∧ ∀ o e f, (o = 1 ∨ o = -1) → Outer o p e → Outer (-o) p f → p f 1 = p e 1 → ∀ j, j ≠ e → j ≠ f → ¬ FivePairRoundsHeir m o p e f j

theorem fiveFourAfter_width {x z : ℝ} (ho : o = 1 ∨ o = -1) (h : o * z ≤ o * x) : |z - x| = o * x - o * z := by
  rw [abs_sub_comm, fiveFirstPair_dist ho h]

/-- **An end `g` that goes out, to a level above a robot `j` in its sight**: it goes out by at least three times its way to `j` and to every other robot in sight, and its new level is that of
one of them or its own.  `w` is any robot higher than `j`. -/
theorem fiveFourAfter_out (hp : Function.Injective p) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (ho : o = 1 ∨ o = -1) (hg : Outer o p g) (jg : j ≠ g)
    (sj : SeesOpaque p g j) (hd : o * p g 0 ≤ o * step5 χ n m col τ s p g 0) (hm : step5 χ n m col τ s p g ≠ p g) (hj : p j 1 < step5 χ n m col τ s p g 1)
    (hw : p j 1 < p w 1) (wg : w ≠ g) :
    3 * (|p g 0 - p j 0| + |p g 1 - p j 1|) ≤ o * step5 χ n m col τ s p g 0 - o * p g 0 ∧
      (∀ l, l ≠ g → l ≠ j → SeesOpaque p g l → 3 * (|p g 0 - p l 0| + |p g 1 - p l 1|) ≤ o * step5 χ n m col τ s p g 0 - o * p g 0) ∧
      ∃ y, (y = g ∨ y ≠ g ∧ SeesOpaque p g y) ∧ y ≠ j ∧ step5 χ n m col τ s p g 1 = p y 1 := by
  rcases fiveFourWhole_turn (χ := χ) (m := m) (col := col) (τ := τ) hp hb ho hg jg hs with h | ⟨-, h⟩ | ⟨⟨y, hy, ly⟩, far⟩
  · exact absurd h hm
  · exact absurd h (not_lt.2 hd)
  generalize step5 χ n m col τ s p g = x at *
  have yj : y ≠ j := fun h => by rw [ly, h] at hj; exact lt_irrefl _ hj
  refine ⟨?_, fun l lg lj sl => far l j lg jg lj sl sj, y, hy, yj, ly⟩
  rcases hy with h | ⟨yg, sy⟩
  · rw [ly, h] at hj
    obtain ⟨k, k1, k2, t, t0, t1, -, k4⟩ := Distinct.exists_sees hp wg
    refine far j k jg k1 (fun h => ?_) sj k2
    rw [← h] at k4
    nlinarith [mul_pos t0 (sub_pos.2 hw), mul_nonneg (sub_nonneg.2 t1) (sub_pos.2 hj).le]
  · exact far j y jg yg yj.symm sj sy

/-- **Four robots, somebody between the ends on the highest level, no end goes inside: if afterwards the ends are level with a robot on a heir place over them, this was so before**, for every
choice. -/
theorem fiveFourAfter_high (hχ : Chooser χ) (hp : Function.Injective p) (hn : n = 4) (hb : Broad p) (hs : ∀ i, s i = 1 ∨ s i = -1) (hm : 1 < m)
    (H : FiveFirstPairHigh p w) (hd : ¬ Departure p (step5 χ n m col τ s p)) (ho : o = 1 ∨ o = -1) (he' : Outer o (step5 χ n m col τ s p) e)
    (hf' : Outer (-o) (step5 χ n m col τ s p) f) (hl : step5 χ n m col τ s p f 1 = step5 χ n m col τ s p e 1) (je : j ≠ e) (jf : j ≠ f)
    (h : FivePairRoundsHeir m o (step5 χ n m col τ s p) e f j) :
    Outer o p e ∧ Outer (-o) p f ∧ p f 1 = p e 1 ∧ FivePairRoundsHeir m o p e f j := by
  have R := round5 (col := col) hχ hp (σ := τ) hs
  have ho' := fiveInside_neg ho
  have mv := fiveFirstPair_moves (m := m) (col := col) (τ := τ) (j := j) hχ hp hn hb hs H
  have tn := fun (o : ℝ) (g : Fin n) (ho : o = 1 ∨ o = -1) (hg : Outer o p g) (jg : j ≠ g) (sj : SeesOpaque p g j) (hd : o * p g 0 ≤ o * step5 χ n m col τ s p g 0)
    (hm' : step5 χ n m col τ s p g ≠ p g) (hj : p j 1 < step5 χ n m col τ s p g 1) (hw : p j 1 < p w 1) (wg : w ≠ g) =>
    fiveFourAfter_out (χ := χ) (m := m) (col := col) (τ := τ) hp hb hs ho hg jg sj hd hm' hj hw wg
  obtain ⟨e0, he⟩ := exists_outer hp w ho
  obtain rfl := outer_unique (R.outer hb hd ho he) he'
  obtain ⟨f0, hf⟩ := exists_outer hp w ho'
  obtain rfl := outer_unique (R.outer hb hd ho' hf) hf'
  have dE := not_departs hd ho he
  have dF := not_departs hd ho' hf
  have tE := (R.end_up hb hd ho he).2.2
  have nj := fiveFirstPair_sides ho (fun h => je (outer_unique h he)) fun h => jf (outer_unique h hf)
  have mv := mv nj.1 nj.2
  have we : w ≠ e0 := fun h => fiveFirstPair_not H ho (h ▸ he)
  have wf : w ≠ f0 := fun h => fiveFirstPair_not H ho' (h ▸ hf)
  have W0 := outer_opp hb ho he hf
  have b1 := he.le j
  have b2 := hf.le j
  have low : p j 1 < p w 1 → SeesOpaque p e0 j ∧ SeesOpaque p f0 j := fun hlt => by
    have := (fiveFirstPair_sight hn hp hb H nj.1 nj.2 hlt).2
    exact ⟨StageInside.sees_symm (this o e0 ho he), StageInside.sees_symm (this (-o) f0 ho' hf)⟩
  have four := fun i => fiveFourWhole_four (j := i) hn (e := e0) (f := f0) fun h => by rw [h] at W0; exact lt_irrefl _ W0
  generalize step5 χ n m col τ s p = q at *
  obtain ⟨c0, c1, s1⟩ := fiveFourWhole_cos hm
  obtain ⟨h1, h2⟩ := id h
  have eW : fiveFarWidth o q e0 f0 = o * q e0 0 - o * q f0 0 := rfl
  rw [eW] at h1 h2
  have hW : 0 < o * q e0 0 - o * q f0 0 := by linarith
  have k0 := mul_pos hW c0
  have k1 := mul_lt_mul_of_pos_left s1 hW
  have k2 := mul_lt_mul_of_pos_left c1 hW
  have top : q e0 1 ≤ p w 1 := by
    rcases tE with h | ⟨i, h⟩
    · exact h.trans (H.top _)
    · exact h.trans (H.top _)
  -- how far `j` can go down
  have drop : FiveFirstPairSunk p j (q j) → p j 1 - q j 1 < (o * p e0 0 - o * p f0 0) / 3 := fun S => by
    by_cases hc : p e0 0 = p j 0
    · have hf0 : p f0 0 ≠ p j 0 := fun h => by rw [h, ← hc] at W0; exact lt_irrefl _ W0
      have := (S.2 f0 hf0).2
      rw [fiveFirstPair_dist ho' (by linarith)] at this
      linarith
    · have := (S.2 e0 hc).2
      rw [fiveFirstPair_dist ho b1] at this
      linarith
  rcases mv with hj | ⟨S, ⟨h3, -⟩ | ⟨h3, h4⟩⟩
  · -- `j` rests
    rw [hj] at h1 h2
    have hlt : p j 1 < p w 1 := lt_of_lt_of_le (by linarith) top
    obtain ⟨se, sf⟩ := low hlt
    have a1 := neg_abs_le (p e0 1 - p j 1)
    have a2 := le_abs_self (p e0 1 - p j 1)
    have a3 := le_abs_self (p f0 1 - p j 1)
    have a4 := abs_nonneg (p e0 0 - p j 0)
    have a5 := abs_nonneg (p f0 0 - p j 0)
    -- an end that goes out, while the other one rests, goes out by three times the old distance
    have one : ∀ (g g' : Fin n) (o' : ℝ), (o' = 1 ∨ o' = -1) → Outer o' p g → Outer (-o') p g' → j ≠ g → j ≠ g' → SeesOpaque p g j →
        q g 1 = q e0 1 → q g' = p g' → q g' 1 = q e0 1 → (∀ i, i = g ∨ i = g' ∨ i = j ∨ ∀ x, x ≠ g → x ≠ g' → x ≠ j → x = i) →
        3 * (|p g 0 - p j 0| + |p g 1 - p j 1|) ≤ o' * q g 0 - o' * p g 0 →
        (∀ l, l ≠ g → l ≠ j → SeesOpaque p g l → 3 * (|p g 0 - p l 0| + |p g 1 - p l 1|) ≤ o' * q g 0 - o' * p g 0) →
        (∃ y, (y = g ∨ y ≠ g ∧ SeesOpaque p g y) ∧ y ≠ j ∧ q g 1 = p y 1) → o' * q g 0 - o' * p g 0 ≤ o * q e0 0 - o * q f0 0 →
        3 * |p g 0 - p g' 0| ≤ o' * q g 0 - o' * p g 0 := by
      intro g g' o' ho1 hg hg' jg jg' sj lg eg' lg' all far1 far ⟨y, hy, yj, ly⟩ hM
      have x1 := le_abs_self (p g 1 - p j 1)
      have x2 := abs_nonneg (p g 0 - p j 0)
      have x3 := abs_nonneg (p g 1 - p g' 1)
      rw [eg'] at lg'
      have hgl : p g 1 < q e0 1 := by
        by_contra hno
        linarith
      have yg : y ≠ g := fun h => by rw [h, lg] at ly; linarith
      have sy := (hy.resolve_left yg).2
      have fy := far y yg yj sy
      have x4 := abs_nonneg (p g 1 - p y 1)
      by_cases yg' : y = g'
      · rw [yg'] at fy; rw [yg'] at x4; linarith
      have gg : g' ≠ g := fun h => by rw [h] at lg'; linarith
      obtain ⟨k, k1, k2, t, t0, t1, k3, k4⟩ := Distinct.exists_sees hp gg
      rw [lg'] at k4
      by_cases kj : k = j
      · exfalso
        rw [kj] at k4
        have := mul_nonneg t0.le (sub_pos.2 hgl).le
        have x5 := neg_abs_le (p g 1 - p y 1)
        have x6 := abs_nonneg (p g 0 - p y 0)
        rw [← ly, lg] at fy x5
        linarith
      have fk := far k k1 kj k2
      have x7 := abs_nonneg (p g 1 - p k 1)
      by_cases kg' : k = g'
      · rw [kg'] at fk; rw [kg'] at x7; linarith
      have ky : k = y := by
        rcases all y with h | h | h | h
        · exact absurd h yg
        · exact absurd h yg'
        · exact absurd h yj
        · exact h k k1 kg' kj
      rw [ky, ← ly, lg] at k4
      have t2 : t = 1 := by
        have : (1 - t) * (q e0 1 - p g 1) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · linarith
      rw [ky, t2, one_mul] at k3
      have : p y 0 = p g' 0 := by linarith
      rw [this] at fy; linarith
    obtain ⟨k, -, -, -, all⟩ := four j (by intro h; exact je h) (by intro h; exact jf h)
    have all1 : ∀ i, i = e0 ∨ i = f0 ∨ i = j ∨ ∀ x, x ≠ e0 → x ≠ f0 → x ≠ j → x = i := fun i => by
      rcases all i with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · refine Or.inr (Or.inr (Or.inr fun x x1 x2 x3 => ?_))
        rcases all x with h' | h' | h' | h'
        · exact absurd h' x1
        · exact absurd h' x2
        · exact absurd h' x3
        · exact h'.trans h.symm
    have all2 : ∀ i, i = f0 ∨ i = e0 ∨ i = j ∨ ∀ x, x ≠ f0 → x ≠ e0 → x ≠ j → x = i := fun i => by
      rcases all1 i with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr fun x x1 x2 x3 => h x x2 x1 x3))
    by_cases me : q e0 = p e0 <;> by_cases mf : q f0 = p f0
    · refine ⟨he, hf, by rw [← me, ← mf]; exact hl, ?_, ?_⟩
      · show o * p j 0 = _ + (o * p e0 0 - o * p f0 0) / 2 * _
        rw [← me, ← mf]; exact h1
      · show p j 1 = _ - (o * p e0 0 - o * p f0 0) / 2 * _
        rw [← me, ← mf]; exact h2
    · exfalso
      obtain ⟨f1, f2, f3⟩ := tn (-o) f0 ho' hf jf sf dF mf (by linarith) hlt wf
      have := one f0 e0 (-o) ho' hf (by rw [neg_neg]; exact he) jf je sf hl me rfl all2 f1 f2 f3 (by linarith)
      rw [fiveFourAfter_width ho W0.le] at this
      rw [me] at h1 k2 k0
      linarith
    · exfalso
      obtain ⟨f1, f2, f3⟩ := tn o e0 ho he je se dE me (by linarith) hlt we
      have := one e0 f0 o ho he hf je jf se rfl mf hl all1 f1 f2 f3 (by linarith)
      rw [abs_sub_comm, fiveFourAfter_width ho W0.le] at this
      rw [mf] at h1 k2 k0
      linarith
    · exfalso
      -- both go out: twice the depth of `j` is at most two thirds of the two ways
      have two : ∀ (g : Fin n) (M : ℝ), 3 * (|p g 0 - p j 0| + |p g 1 - p j 1|) ≤ M →
          (∀ l, l ≠ g → l ≠ j → SeesOpaque p g l → 3 * (|p g 0 - p l 0| + |p g 1 - p l 1|) ≤ M) →
          (∃ y, (y = g ∨ y ≠ g ∧ SeesOpaque p g y) ∧ y ≠ j ∧ q g 1 = p y 1) → 3 * (q g 1 - p j 1) ≤ 2 * M := by
        intro g M far1 far ⟨y, hy, yj, ly⟩
        have x1 := le_abs_self (p g 1 - p j 1)
        have x2 := abs_nonneg (p g 0 - p j 0)
        have x3 := abs_nonneg (p g 1 - p j 1)
        rcases hy with h | ⟨yg, sy⟩
        · rw [ly, h]; linarith
        · have := far y yg yj sy
          have x4 := neg_abs_le (p g 1 - p y 1)
          have x5 := abs_nonneg (p g 0 - p y 0)
          rw [ly]; linarith
      obtain ⟨f1, f2, f3⟩ := tn (-o) f0 ho' hf jf sf dF mf (by linarith) hlt wf
      obtain ⟨g1, g2, g3⟩ := tn o e0 ho he je se dE me (by linarith) hlt we
      have r1 := two f0 _ f1 f2 f3
      have r2 := two e0 _ g1 g2 g3
      rw [hl] at r1
      linarith
  · -- `j` sinks from the highest level
    exfalso
    have := drop S
    linarith
  · -- `j` sinks from the level of both ends
    exfalso
    have d := drop S
    obtain ⟨se, sf⟩ := low h3
    have le := h4 o e0 ho he
    have lf := h4 (-o) f0 ho' hf
    have climb : p j 1 < q e0 1 := by
      by_contra hno
      linarith
    have me : q e0 ≠ p e0 := fun h => by rw [h, le] at climb; exact lt_irrefl _ climb
    have mf : q f0 ≠ p f0 := fun h => by rw [← hl, h, lf] at climb; exact lt_irrefl _ climb
    have two : ∀ (g : Fin n) (M : ℝ), p g 1 = p j 1 → p j 1 < q g 1 →
        (∀ l, l ≠ g → l ≠ j → SeesOpaque p g l → 3 * (|p g 0 - p l 0| + |p g 1 - p l 1|) ≤ M) →
        (∃ y, (y = g ∨ y ≠ g ∧ SeesOpaque p g y) ∧ y ≠ j ∧ q g 1 = p y 1) → 3 * (q g 1 - p j 1) ≤ M := by
      intro g M lg hlt far ⟨y, hy, yj, ly⟩
      have yg : y ≠ g := fun h => by rw [ly, h, lg] at hlt; exact lt_irrefl _ hlt
      have := far y yg yj (hy.resolve_left yg).2
      have x4 := neg_abs_le (p g 1 - p y 1)
      have x5 := abs_nonneg (p g 0 - p y 0)
      rw [ly]; linarith
    obtain ⟨-, f2, f3⟩ := tn (-o) f0 ho' hf jf sf dF mf (by linarith) h3 wf
    obtain ⟨-, g2, g3⟩ := tn o e0 ho he je se dE me climb h3 we
    have r1 := two f0 _ lf (by linarith) f2 f3
    have r2 := two e0 _ le climb g2 g3
    rw [hl] at r1
    linarith

/-- A calm state (#7280) has nobody on a heir place. -/
theorem fiveFourAfter_calm (H : FiveFourWholeCalm m p) : FiveFourAfterClear m p := by
  rcases H with ⟨o, f, ho, H⟩ | ⟨o, e, f, H, hN⟩
  · have hO := fivePairRounds_outer H
    refine ⟨fun ⟨_, _, u, _, _, _, hu, _⟩ => ?_, fun o' e' f' ho' he' hf' hl j _ _ _ => ?_⟩
    · have uf : u ≠ f := fun h => fiveFirstPair_not hu (fiveInside_neg ho) (h ▸ hO)
      exact absurd (hu.top f) (not_le.2 (H.low u uf))
    · have hb : Broad p := by
        by_cases h : j = f
        · exact fivePairRounds_broad ho H (j := e') fun h' => ‹j ≠ e'› (h.trans h'.symm)
        · exact fivePairRounds_broad ho H h
      have ne : e' ≠ f' := fun h => by
        have := outer_opp hb ho' he' hf'
        rw [h] at this; exact lt_irrefl _ this
      have hf : f = e' ∨ f = f' := by
        rcases ho with rfl | rfl <;> rcases ho' with rfl | rfl
        · exact Or.inr (outer_unique hO hf')
        · exact Or.inl (outer_unique hO he')
        · exact Or.inl (outer_unique (by rwa [neg_neg] at hO) he')
        · exact Or.inr (outer_unique hO hf')
      rcases hf with h | h
      · have := H.low f' (by rw [h]; exact ne.symm); rw [h] at this; linarith
      · have := H.low e' (by rw [h]; exact ne); rw [h] at this; linarith
  · refine ⟨fun ⟨_, _, u, _, _, _, hu, _⟩ => ?_, fun o' e' f' ho' he' hf' _ j je jf h => hN ?_⟩
    · have ue : u ≠ e := fun h => fiveFirstPair_not hu H.ho (h ▸ H.he)
      have uf : u ≠ f := fun h => fiveFirstPair_not hu (fiveInside_neg H.ho) (h ▸ H.hf)
      exact absurd (hu.top e) (not_le.2 (H.low u ue uf))
    · have : o' = o ∨ o' = -o := by rcases H.ho with rfl | rfl <;> rcases ho' with rfl | rfl <;> norm_num
      rcases this with rfl | rfl
      · obtain rfl := outer_unique he' H.he
        obtain rfl := outer_unique hf' H.hf
        exact ⟨j, je, jf, Or.inl h⟩
      · obtain rfl := outer_unique he' H.hf
        obtain rfl := outer_unique (by rwa [neg_neg] at hf') H.he
        exact ⟨j, jf, je, Or.inr h⟩

variable {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {k t u : ℕ}

/-- **(1) One round**: with four robots not all on one semicircle and nobody on a heir place no end goes inside, and afterwards nobody is on a heir place, for every choice. -/
theorem fiveFourAfter_round (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 4) (hm : 1 < m) (hb : Broad (c k)) (hC : ¬ Circle (c k))
    (K : FiveFourAfterClear m (c k)) : ¬ Departure (c k) (c (k + 1)) ∧ FiveFourAfterClear m (c (k + 1)) := by
  rcases fiveFirstPair_cases (hr.inj k) hb with ⟨w, H⟩ | ⟨o, f, ho, H⟩ | ⟨o, e, f, H⟩
  · have hN : ∀ o e f, ¬ Pair o (c k) e f := fun o e f P => by
      have we : w ≠ e := fun h => fiveFirstPair_not H P.ho (h ▸ P.he)
      have wf : w ≠ f := fun h => fiveFirstPair_not H (fiveInside_neg P.ho) (h ▸ P.hf)
      exact absurd (H.top e) (not_le.2 (P.low w we wf))
    have Q := fiveFirstPair_round hχ hr hn hb hN
    have nd : ¬ Departure (c k) (c (k + 1)) := fun h => K.1 (Q.1 h).2.1
    refine ⟨nd, fun h => K.1 (Q.2 hm nd h), fun o e f ho he hf hl j je jf h => ?_⟩
    obtain ⟨s, hs, es⟩ := hr.step k
    rw [es] at nd he hf hl h
    obtain ⟨h1, h2, h3, h4⟩ := fiveFourAfter_high hχ (hr.inj k) hn hb hs hm H nd ho he hf hl je jf h
    exact K.2 o e f ho h1 h2 h3 j je jf h4
  · obtain ⟨h1, h2⟩ := fiveFourWhole_calm hχ hr hn hm hC (Or.inl ⟨o, f, ho, H⟩)
    exact ⟨h1, fiveFourAfter_calm h2⟩
  · obtain ⟨h1, h2⟩ := fiveFourWhole_calm hχ hr hn hm hC (Or.inr ⟨o, e, f, H, fun ⟨j, je, jf, h⟩ => h.elim (K.2 o e f H.ho H.he H.hf H.lev j je jf)
      (K.2 (-o) f e (fiveInside_neg H.ho) H.hf (by rw [neg_neg]; exact H.he) H.lev.symm j jf je)⟩)
    exact ⟨h1, fiveFourAfter_calm h2⟩

/-- **(1) Until the first full semicircle**: no end goes inside, nobody comes to a heir place, and the ends stay the same robots. -/
theorem fiveFourAfter_quiet (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 4) (hm : 1 < m) (hb : Broad (c t)) (K : FiveFourAfterClear m (c t))
    (hC : ∀ r, t ≤ r → r < u → ¬ Circle (c r)) : ∀ r, t ≤ r → r ≤ u → FiveFourAfterClear m (c r) ∧ (∀ o e, (o = 1 ∨ o = -1) → Outer o (c t) e → Outer o (c r) e) ∧
      (r < u → ¬ Departure (c r) (c (r + 1))) := by
  intro r h
  induction r, h using Nat.le_induction with
  | base => exact fun _ => ⟨K, fun _ _ _ h => h, fun h => (fiveFourAfter_round hχ hr hn hm hb (hC t le_rfl h) K).1⟩
  | succ r h ih =>
    intro h'
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have hb' := run_broad hχ hr hb r h
    have h4 := (fiveFourAfter_round hχ hr hn hm hb' (hC r h (by omega)) h1).2
    exact ⟨h4, fun o e ho he => (run_rounds hχ hr r).outer hb' (h3 (by omega)) ho (h2 o e ho he), fun h5 =>
      (fiveFourAfter_round hχ hr hn hm (run_broad hχ hr hb (r + 1) (by omega)) (hC (r + 1) (by omega) h5) h4).1⟩

end Clear

/-! ## (1) The flag of Lemma 3 -/

section Flag

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {a b i : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {t u : ℕ}

theorem fiveFourAfter_ends (H : Ends p a b) : Outer 1 p b ∧ Outer (-1) p a := by
  constructor
  · intro j hj
    by_cases h : j = a
    · rw [h]; exact Or.inl (by linarith [H.1])
    · exact Or.inl (by linarith [(H.2 j h hj).2])
  · intro j hj
    by_cases h : j = b
    · rw [h]; exact Or.inl (by linarith [H.1])
    · exact Or.inl (by linarith [(H.2 j hj h).1])

/-- The heir places in the coordinates of the semicircle and in the plane: that of the right end `b`, and that of the left end `a`. -/
theorem fiveFourAfter_place (hab : p a 0 < p b 0) (hl : p a 1 = p b 1) :
    (unitOf p a b i = polar 1 (brk m) 1 ↔ FivePairRoundsHeir m 1 p b a i) ∧ (unitOf p a b i = polar (-1) (brk m) 1 ↔ FivePairRoundsHeir m (-1) p a b i) := by
  have hr : radius (p a) (p b) = (p b 0 - p a 0) / 2 := by unfold radius; rw [abs_of_pos (by linarith)]
  have h0 : (p b 0 - p a 0) / 2 ≠ 0 := by linarith
  unfold unitOf Program.unit polar FivePairRoundsHeir fiveFarWidth
  rw [hr]
  unfold midX
  simp only [Prod.mk.injEq, div_eq_iff h0]
  constructor <;> constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The flag with level ends: nobody is on a heir place. -/
theorem fiveFourAfter_clear (hL : Level p) (hN : NoHeir3 m p) : Broad p ∧ FiveFourAfterClear m p := by
  obtain ⟨a, b, hE, hl⟩ := hL
  obtain ⟨hB, hA⟩ := fiveFourAfter_ends hE
  -- a heir over an end and any robot on its level
  have key : ∀ o e v j, (o = 1 ∨ o = -1) → Outer o p e → p v 1 = p e 1 → o * p v 0 < o * p e 0 → j ≠ e → j ≠ v → ¬ FivePairRoundsHeir m o p e v j := by
    intro o e v j ho he hv hlt je jv h
    have ve : v ≠ e := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    rcases ho with rfl | rfl
    · obtain rfl := outer_unique he hB
      exact hN a e hE hl v e (Or.inr ⟨rfl, ve⟩) hv j jv je 1 (Or.inl rfl) ((fiveFourAfter_place (by linarith) hv).1.2 h)
    · obtain rfl := outer_unique he hA
      exact hN e b hE hl e v (Or.inl ⟨rfl, ve⟩) hv.symm j je jv (-1) (Or.inr rfl) ((fiveFourAfter_place (by linarith) hv.symm).2.2 h)
  have hb : Broad p := ⟨a, b, hE.1⟩
  exact ⟨hb, fun ⟨o, e, v, j, ho, he, _, h1, h2, h3, h4, h5⟩ => key o e v j ho he h1 h2 h3 h4 h5,
    fun o e f ho he hf hl' j je jf => key o e f j ho he hl' (outer_opp hb ho he hf) je jf⟩

/-- On a full semicircle: if nobody is on a heir place, `NoHeir3` holds. -/
theorem fiveFourAfter_noHeir (H : Diam p a b) (K : FiveFourAfterClear m p) : NoHeir3 m p := by
  intro a' b' hE _ e e' he hl j j1 j2 s hs h
  obtain ⟨rfl, rfl⟩ := ends_unique (diam_ends H) hE
  have h2 : e = a' ∧ e' = b' := by
    rcases he with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · refine ⟨rfl, by_contra fun h3 => ?_⟩
      exact (H.below e' h2 h3).1.ne hl.symm
    · refine ⟨by_contra fun h3 => ?_, rfl⟩
      exact (H.below e h3 h2).1.ne (hl.trans H.level.symm)
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨hB, hA⟩ := fiveFourAfter_ends hE
  rcases hs with rfl | rfl
  · exact K.2 1 e' e (Or.inl rfl) hB hA hl j j2 j1 ((fiveFourAfter_place H.left hl).1.1 h)
  · exact K.2 (-1) e e' (Or.inr rfl) hA (by rw [neg_neg]; exact hB) hl.symm j j1 j2 ((fiveFourAfter_place H.left hl).2.1 h)

/-- **(1) `FlagBack5` for four robots** and two colours in the palette or more: from level ends with the flag, the flag holds again at the first full semicircle, for every choice and every fair
schedule.  The other case of `FlagBack5`, `Last3` at this time, is not needed. -/
theorem fiveFourAfter_flagBack (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (hn : n = 4) (hm : 1 < m) (htu : t ≤ u) (hL : Level (c t)) (hF : SameExt3 col (c t))
    (hC : ∀ r, t ≤ r → r < u → ¬ Circle (c r)) (hu : Circle (c u)) : SameExt3 col (c u) := by
  obtain ⟨hb, K⟩ := fiveFourAfter_clear hL hF.2
  obtain ⟨K1, K2, -⟩ := fiveFourAfter_quiet hχ hr hn hm hb K hC u htu le_rfl
  obtain ⟨a, b, H, -⟩ := hu
  refine ⟨?_, fiveFourAfter_noHeir H K1⟩
  obtain ⟨a', b', h1, h2, h3⟩ := hF.1
  obtain ⟨hB, hA⟩ := fiveFourAfter_ends ⟨h1, h3⟩
  obtain ⟨hB', hA'⟩ := fiveFourAfter_ends (diam_ends H)
  obtain rfl := outer_unique (K2 _ _ (Or.inl rfl) hB) hB'
  obtain rfl := outer_unique (K2 _ _ (Or.inr rfl) hA) hA'
  exact (sameExt_iff H).2 h2

end Flag

/-! ## (2) A final state with somebody inside is one of the end phase -/

section Final

open MobilityMatters.Survey.Separation.Opaque.ThreeWaiting (pl pl_world frame apart_iff bend_onC view_all loose_all circ_all world_k other_mid legit_good w_others)
open MobilityMatters.Survey.Separation.Opaque.FourRise (Rest4 Still4 rest4_cases still4_all still4_not_holds)
open MobilityMatters.Survey.Separation.Opaque.FiveWaiting (Still5 rest5_iff still5_base still5_quiet quiet_all rest_iff_rest4)

open MobilityMatters.Survey.Separation.Opaque.ThreeDistinct (unit_onC unit_neg)

variable {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {χ : Choice}

/-- **(2) A final state that is not on one semicircle has two colours and is in the end phase**, for every number of robots and every choice. -/
theorem fiveFourAfter_last (hχ : Chooser χ) (hp : Function.Injective p) (htw : Twice col) (h2 : ∃ i j : Fin n, i ≠ j) (hD : Done (step5 χ) n m col p)
    (hC : ¬ Circle p) : TwoColours col ∧ Last3 col p := by
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have A : Still5 χ col p := fun i => ⟨1, h1, (rest5_iff h1).1 (by
    have h : step5 χ n m col Set.univ (fun _ => 1) p i = p i := congrFun (hD.2 Set.univ (fun _ => 1) fun _ => h1) i
    unfold step5 stepOf at h
    rwa [ite_eq_left (Set.mem_univ i)] at h)⟩
  obtain ⟨x, -, -⟩ := id h2
  have hm : 0 < m := (col x).pos
  obtain ⟨a, b, B, low⟩ := still5_base hχ hp A h2
  obtain ⟨H, hsee⟩ := quiet_all hp B (still5_quiet hχ hp A B low) low
  have r5 : ∀ i, rule5By χ (p i) (globalView col p i) = p i := fun i => by
    have h := (rest5_iff h1).1 (show destOf (revisedFive χ) col 1 p i = p i by
      have h : step5 χ n m col Set.univ (fun _ => 1) p i = p i := congrFun (hD.2 Set.univ (fun _ => 1) fun _ => h1) i
      unfold step5 stepOf at h
      rwa [ite_eq_left (Set.mem_univ i)] at h)
    unfold FiveWaiting.Rest5 at h
    simpa only [Distinct.flip_id] using h
  have r4 : ∀ i, rule4 (p i) (globalView col p i) = p i := fun i =>
    (rest_iff_rest4 B hp low hχ (fun j ja jb => (H.below j ja jb).2) hsee i).1 (r5 i)
  have A4 : Still4 col p := fun i => ⟨1, h1, by unfold Rest4; simpa only [Distinct.flip_id] using r4 i⟩
  have r3 : ∀ i, rule3 (p i) (InnerPoint.allOthers p col i) = p i := fun i => by
    have h := (rest4_cases (r4 i)).resolve_left fun h => still4_not_holds hm hp htw h2 A4 h1 i (by simpa only [Distinct.flip_id] using h)
    have hv := view_all (col := col) hsee h1 i
    simp only [Distinct.flip_id] at hv
    rwa [hv] at h
  -- somebody is inside
  obtain ⟨u, huC⟩ : ∃ u, ¬ OnC (unitOf p a b u) := by
    by_contra h; push Not at h; exact hC ⟨a, b, H, h⟩
  have hu : u ∈ body a b := mem_body.2 ⟨fun h => huC (by rw [h]; exact (unit_onC H.left).2 (ThreeWaiting.on_ends B).1),
    fun h => huC (by rw [h]; exact (unit_onC H.left).2 (ThreeWaiting.on_ends B).2)⟩
  have hrat : ∀ i ∈ body a b, OnC (unitOf p a b i) → ∃ r : ℚ, (unitOf p a b i).2 = -Real.sin (r * Real.pi) := by
    obtain ⟨a', b', H', -, h⟩ := still4_all hp A4 hm h2
    obtain ⟨rfl, rfl⟩ := diam_unique H H'
    exact h u huC
  have U := pl_world hm H hp htw
  obtain ⟨a', b', hf, -, hun, hch⟩ := frame (col := col) hm H hp h1
  obtain ⟨rfl, rfl⟩ : a' = a ∧ b' = b := by
    rcases hf with ⟨-, h, h'⟩ | ⟨h, -⟩
    · exact ⟨h, h'⟩
    · norm_num at h
  have hap := fun i => apart_iff (col := col) h1 H hp hun i
  simp only [Distinct.flip_id] at hch hun hap
  have circ : ∀ i, OnC (unitOf p a' b' i) ↔ OnCirc (p a') (p b') (p i) := fun i => unit_onC H.left
  -- everybody between the ends has a legal view
  have legal : ∀ i ∈ body a' b', LegalAt (p a') (p b') (p i) (InnerPoint.allOthers p col i) := fun i hi => by
    obtain ⟨ia, ib⟩ := mem_body.1 hi
    by_cases hi' : OnC (unitOf p a' b' i)
    · exact (circ_all H hp ia ib ((circ i).1 hi') (mem_body.1 hu).1 (mem_body.1 hu).2 (fun h => huC ((circ u).2 h)) (hrat i hi hi') (r3 i)).1
    · exact (loose_all H hp ia ib (fun h => hi' ((circ i).2 h)) (r3 i)).2
  have L : ∀ i ∈ body a' b', Legit3 (rv (pl m p a' b') col 1 i) (ThreeWaiting.Ap p a' b') := fun i hi => by
    have h := legal i hi
    unfold LegalAt at h
    rwa [viewAt_all p a' b' i, hch i, propext (hap i)] at h
  have h2' : TwoColours col := by
    have h := (loose_all (col := col) H hp (mem_body.1 hu).1 (mem_body.1 hu).2 (fun h => huC ((circ u).2 h)) (r3 u)).1
    rw [← chart_k, hch u, world_k U] at h
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨x, y, hxy⟩
  have hin : ∃ u ∈ body a' b', ¬ OnC (pl m p a' b' u) :=
    ⟨u, hu, fun h => huC ((bend_onC hm ((unit_neg H.left).2 (H.below u (mem_body.1 hu).1 (mem_body.1 hu).2).1)).1 h)⟩
  have hn : ∀ i, (rv (pl m p a' b') col 1 i).n = n := fun i => InnerPoint.viewIn_n U h1 i
  have good := fun i hi => legit_good U (hn u) (world_k U 1 u) h1 (i := i) hi hin (L i hi)
  have hab := (good u hu).1
  have G : ∀ j ∈ body a' b', ThreeWaiting.Good (rv (pl m p a' b') col 1 u) (pl m p a' b') col a' j := fun j hj => by
    obtain ⟨i, hi, hij, -⟩ := other_mid htw h2' hab j
    exact (good i hi).2 j hj hij.symm
  have hA : ∀ i, ∀ j ∈ body a' b', ¬ (rv (pl m p a' b') col 1 i).Arc (InnerPoint.refl 1 (pl m p a' b' j)) := fun i j hj h => by
    rw [arc_refl h1, arc_num ((hn i).trans (hn u).symm)] at h
    rcases G j hj with h' | h'
    · exact h'.2.1 h
    · exact h'.1 h.1
  refine ⟨h2', a', b', H, hab, fun i ia ib => ?_⟩
  have hi := mem_body.2 ⟨ia, ib⟩
  unfold chartOf
  rw [StageInside.viewOf_all H hsee ia ib, hch i, propext (hap i)]
  refine ⟨L i hi, hA i i hi, Finset.eq_empty_of_forall_notMem fun y hy => ?_⟩
  obtain ⟨hy, h⟩ := Finset.mem_filter.1 hy
  obtain ⟨j, hj, -, rfl⟩ := (w_others U h1).1 hy
  exact hA i j hj h

end Final

/-! ## (3) Lemmas 1, 3 and 4 for four robots, and the epochs -/

section Four

variable {χ : Choice} {A B C D : Stage} {j k : ℕ}

/-- **Within `k` epochs from `A` to `B`, for four robots** and the choice `χ`.  As `Stages.LeadsTo`, with an absolute number of epochs. -/
def FiveFourAfterLeads (χ : Choice) (k : ℕ) (A B : Stage) : Prop :=
  ∀ (n m : ℕ) (col : Fin n → Fin m) (σ : RoundSchedule (Fin n)) (c : ℕ → Config n), Run (step5 χ) col σ c → n = 4 → ∀ t T, A n m col (c t) → EpochsBetween σ k t T →
    ∃ u, t ≤ u ∧ u ≤ T ∧ B n m col (c u)

theorem fiveFourAfter_of (h : LeadsTo (step5 χ) k A B) : FiveFourAfterLeads χ (k * 4) A B := fun n m col σ c hr hn t T hA hT =>
  h n m col σ c hr t T hA (by subst hn; exact hT)

theorem fiveFourAfter_imp (h : FiveFourAfterLeads χ k A B) (h' : ∀ n m col p, B n m col p → C n m col p) : FiveFourAfterLeads χ k A C :=
  fun n m col σ c hr hn t T hA hT => by
    obtain ⟨u, h1, h2, h3⟩ := h n m col σ c hr hn t T hA hT
    exact ⟨u, h1, h2, h' _ _ _ _ h3⟩

/-- Two parts one after the other; the goal `D` may be reached in the first part already. -/
theorem fiveFourAfter_trans (h : FiveFourAfterLeads χ j A fun n m col p => D n m col p ∨ B n m col p) (h' : FiveFourAfterLeads χ k B D) :
    FiveFourAfterLeads χ (j + k) A D := fun n m col σ c hr hn t T hA hT => by
  obtain ⟨v, hT1, hT2⟩ := epochsBetween_split hT
  obtain ⟨u, h1, h2, h3 | h3⟩ := h n m col σ c hr hn t v hA hT1
  · exact ⟨u, h1, h2.trans hT2.le, h3⟩
  · obtain ⟨w, h4, h5, h6⟩ := h' n m col σ c hr hn u T h3 (epochsBetween_start h2 hT2)
    exact ⟨w, h1.trans h4, h5, h6⟩

/-- **From every state of four robots to one full semicircle or the end phase**, within 108 epochs: `Goal3`, the goal of Lemma 3. -/
theorem fiveFourAfter_goal (hχ : Chooser χ) : FiveFourAfterLeads χ 108 (fun _ _ _ _ => True) Goal3 := by
  intro n m col σ c hr hn t T _ hT
  subst hn
  obtain ⟨r, h1, h2, h3⟩ := fiveToSemicircle_start hχ hr hT
  refine ⟨r, h1, h2, ?_⟩
  by_cases hC : Circle (c r)
  · exact Or.inl hC
  · exact Or.inr (fiveFourAfter_last hχ (hr.inj r) hr.twice ⟨0, 1, by decide⟩ (h3.resolve_left hC) hC)

theorem fiveFourAfter_level {n : ℕ} {p : Config n} {o : ℝ} {e f : Fin n} (H : Pair o p e f) : Level p := by
  have s1 := fun j je jf => H.strict (j := j) je jf
  have lt := H.lt
  have lev := H.lev
  rcases H.ho with rfl | rfl
  · exact ⟨f, e, ⟨by linarith, fun j jf je => ⟨by linarith [(s1 j je jf).1, (s1 j je jf).2], by linarith [(s1 j je jf).1, (s1 j je jf).2]⟩⟩, lev⟩
  · exact ⟨e, f, ⟨by linarith, fun j je jf => ⟨by linarith [(s1 j je jf).1, (s1 j je jf).2], by linarith [(s1 j je jf).1, (s1 j je jf).2]⟩⟩, lev.symm⟩

/-- **(3) Lemma 1 for four robots** (`Lemma1Two`): level ends within 39 epochs, with the flag. -/
theorem fiveFourAfter_lemma1 (hχ : Chooser χ) (f : Bool) : FiveFourAfterLeads χ 39 (fun _ _ col p => (f = true → TwoColours col) ∧ Start3 f col p)
    fun _ _ col p => Level p ∧ Flag3 f col p := by
  intro n m col σ c hr hn t T hA hT
  obtain ⟨v, h1, ⟨o, e, g, h2⟩, -, h3⟩ := fiveFirstPair_comes hχ hr hn t
  have hex : ∃ u, t ≤ u ∧ Level (c u) := ⟨v, h1, fiveFourAfter_level h2⟩
  obtain ⟨h4, h5⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, h4, (Nat.find_min' hex ⟨h1, fiveFourAfter_level h2⟩).trans (h3 T hT), h5, fun hf => ?_⟩
  obtain ⟨h7, h8⟩ := hA.2 hf
  exact flagKept5_two χ hχ n m col σ c (two_le_of_twoColours (hA.1 hf)) hr t _ h4 h7 h8 (fun r h9 h10 h11 => Nat.find_min hex h10 ⟨h9, h11⟩) h5

/-- **(3) Lemma 3 for four robots**: from level ends to one full semicircle with the flag, or to the end phase, within 108 epochs. -/
theorem fiveFourAfter_lemma3 (hχ : Chooser χ) (f : Bool) : FiveFourAfterLeads χ 108 (fun _ _ col p => (f = true → TwoColours col) ∧ Level p ∧ Flag3 f col p)
    fun _ _ col p => (Circle p ∧ Flag3 f col p) ∨ (TwoColours col ∧ Last3 col p) := by
  intro n m col σ c hr hn t T ⟨h2, hL, hF⟩ hT
  obtain ⟨u, h3, h4, h5 | h5⟩ := fiveFourAfter_goal hχ n m col σ c hr hn t T trivial hT
  · have hex : ∃ u, t ≤ u ∧ Circle (c u) := ⟨u, h3, h5⟩
    obtain ⟨h6, h7⟩ := Nat.find_spec hex
    exact ⟨Nat.find hex, h6, (Nat.find_min' hex ⟨h3, h5⟩).trans h4, Or.inl ⟨h7, fun hf =>
      fiveFourAfter_flagBack hχ hr hn (two_le_of_twoColours (h2 hf)) h6 hL (hF hf) (fun r h8 h9 h10 => Nat.find_min hex h9 ⟨h8, h10⟩) h7⟩⟩
  · exact ⟨u, h3, h4, Or.inr h5⟩

/-- **The flag from all robots on one circle to the first full semicircle**, in one piece of 108 epochs (Lemmas 1 and 3 one after the other would take 147). -/
theorem fiveFourAfter_flagged (hχ : Chooser χ) : FiveFourAfterLeads χ 108 (fun _ _ col p => TwoColours col ∧ SameExt3 col p ∧ OneCircle p)
    fun _ _ col p => (TwoColours col ∧ Last3 col p) ∨ (TwoColours col ∧ Circle p ∧ SameExt3 col p) := by
  intro n m col σ c hr hn t T ⟨h2, hF, hO⟩ hT
  obtain ⟨u, h3, h4, h5 | h5⟩ := fiveFourAfter_goal hχ n m col σ c hr hn t T trivial hT
  · have hex : ∃ u, t ≤ u ∧ Circle (c u) := ⟨u, h3, h5⟩
    obtain ⟨h6, h7⟩ := Nat.find_spec hex
    have hlev : ∀ r, Circle (c r) → Level (c r) := fun r ⟨a, b, H, _⟩ => ⟨a, b, diam_ends H, H.level⟩
    have hex' : ∃ u, t ≤ u ∧ Level (c u) := ⟨_, h6, hlev _ h7⟩
    obtain ⟨h8, h9⟩ := Nat.find_spec hex'
    have h10 := Nat.find_min' hex' ⟨h6, hlev _ h7⟩
    have hm := two_le_of_twoColours h2
    have h11 := flagKept5_two χ hχ n m col σ c hm hr t _ h8 hF hO (fun r h12 h13 h14 => Nat.find_min hex' h13 ⟨h12, h14⟩) h9
    exact ⟨Nat.find hex, h6, (Nat.find_min' hex ⟨h3, h5⟩).trans h4, Or.inr ⟨h2, h7,
      fiveFourAfter_flagBack hχ hr hn hm h10 h9 h11 (fun r h12 h13 h14 => Nat.find_min hex h13 ⟨h8.trans h12, h14⟩) h7⟩⟩
  · exact ⟨u, h3, h4, Or.inl h5⟩

/-- **After an opening because of a robot on a heir place**: within 108 epochs a full semicircle, with nobody on a heir place and without codes. -/
theorem fiveFourAfter_rebuild (hχ : Chooser χ) {n m : ℕ} {col : Fin n → Fin m} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} (hr : Run (step5 χ) col σ c) (hn : n = 4)
    (h2 : TwoColours col) {t v T : ℕ} (hC : Circle (c t)) (hN : ¬ NoHeir3 m (c t)) (hO : ¬ Circle (c (t + 1))) (hv : t + 1 ≤ v) (hT : EpochsBetween σ 108 v T) :
    ∃ u, t + 1 ≤ u ∧ u ≤ T ∧ Circle (c u) ∧ NoHeir3 m (c u) ∧ Silent3 m (c u) := by
  obtain ⟨u, h5, h6, h7⟩ := fiveFourAfter_goal hχ n m col σ c hr hn (t + 1) T trivial (epochsBetween_start hv hT)
  have hex : ∃ u, t < u ∧ u ≤ T ∧ (Circle (c u) ∨ Last3 col (c u)) := ⟨u, h5, h6, h7.imp_right fun h => h.2⟩
  obtain ⟨h8, h9, h10⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, h8, h9, fresh5 χ hχ n m col σ c hr h2 t _ h8 hC hN hO (fun w h11 h12 => ?_) h10⟩
  exact not_or.1 fun h => Nat.find_min hex h12 ⟨h11, h12.le.trans h9, h⟩

/-- **(3) Lemma 4 for four robots**: from one full semicircle to the grid points within 117 epochs, with the flag. -/
theorem fiveFourAfter_lemma4 (hχ : Chooser χ) (f : Bool) : FiveFourAfterLeads χ (109 + 8) (fun _ _ col p => TwoColours col ∧ Circle p ∧ Flag3 f col p)
    fun _ _ col p => TwoColours col ∧ Grid3 col p ∧ Flag3 f col p := by
  have hS := onCircle_step5 χ
  intro n m col σ c hr hn t T ⟨h2, hC, hF⟩ hT
  cases f with
  | true =>
    obtain ⟨u, h3, h4, h5⟩ := fiveFourAfter_of (lemma4_flag_of hS) n m col σ c hr hn t T ⟨h2, hC, hF⟩ (hT.mono (by norm_num))
    exact ⟨u, h3, h4, h2, h5⟩
  | false =>
    have e0 := fiveFourAfter_of (to_grid_noHeir_of hS)
    by_cases hN : NoHeir3 m (c t)
    · obtain ⟨u, h3, h4, h5⟩ := e0 n m col σ c hr hn t T ⟨h2, hC, hN⟩ (hT.mono (by norm_num))
      exact ⟨u, h3, h4, h2, h5.1, fun h => by cases h⟩
    obtain ⟨a, b, hD, hC⟩ := hC
    have hm : 0 < m := (col a).pos
    have h : Ring (c t) a b := ⟨hD, hC⟩
    have hN' := hN
    rw [noHeir3_iff hm h] at hN'
    unfold TwoGrid.NoH at hN'
    push Not at hN'
    obtain ⟨j, hja, hjb, e, he, hj⟩ := hN'
    obtain ⟨v', hT, hT3⟩ := epochsBetween_split hT
    obtain ⟨v, ⟨u, hu, hu'⟩, hT2⟩ := epochsBetween_split (a := 1) (b := 108) hT
    have hu' : u ≤ v := hu'
    obtain ⟨r, h5, h6, h7, h8, -⟩ := leave_run_of hS hr h2 h he hja hjb hj hu
    obtain ⟨w, h9, h10, h11, h12, -⟩ := fiveFourAfter_rebuild hχ hr hn h2 (by rw [h7]; exact h.circle) (by rw [h7]; exact hN) h8.2 (h6.trans hu') hT2
    obtain ⟨x, h13, h14, h15⟩ := e0 n m col σ c hr hn w T ⟨h2, h11, h12⟩ (epochsBetween_start h10 hT3)
    exact ⟨x, by omega, h14, h2, h15.1, fun h => by cases h⟩

/-- **(3) The return G9 for four robots**: from grid points, whatever the colours of the ends are, to all robots on one circle with the flag, within 124 epochs. -/
theorem fiveFourAfter_return (hχ : Chooser χ) : FiveFourAfterLeads χ (112 + (8 + 4)) (fun _ _ col p => TwoColours col ∧ Grid3 col p)
    fun _ _ col p => TwoColours col ∧ SameExt3 col p ∧ OneCircle p := by
  have hS := onCircle_step5 χ
  refine fiveFourAfter_trans (B := fun _ m col p => TwoColours col ∧ Circle p ∧ NoHeir3 m p ∧ Silent3 m p) ?_
    (fiveFourAfter_trans (B := fun _ m col p => TwoColours col ∧ Grid3 col p ∧ Silent3 m p)
      (fiveFourAfter_imp (fiveFourAfter_of (to_grid_silent_of hS)) fun _ _ _ _ h => Or.inr h) ?_)
  · rintro n m col σ c hr hn t T ⟨h2, hG⟩ hT
    obtain ⟨a, b, hD, hC, -⟩ := id hG
    have hm : 0 < m := (col a).pos
    have h : Ring (c t) a b := ⟨hD, hC⟩
    have hgw := (grid3_iff h (hr.inj t) hr.twice).1 hG
    by_cases hab : col a = col b
    · exact ⟨t, le_rfl, hT.le, Or.inl ⟨h2, gw_sameExt3 h hgw hab⟩⟩
    obtain ⟨v, hT1, hT2⟩ := epochsBetween_split (a := 4) (b := 108) hT
    obtain ⟨r, h4, h5, h6, h7, h8, -⟩ := grid_run_of (X := False) hS hr h hab hgw (fun h => h.elim) hT1
    obtain ⟨w, h9, h10, h11⟩ := fiveFourAfter_rebuild hχ hr hn h2 h6.circle (fun h' => h7 ((noHeir3_iff hm h6).1 h')) h8.2 h5 hT2
    exact ⟨w, by omega, h10, Or.inr ⟨h2, h11⟩⟩
  · rintro n m col σ c hr hn t T ⟨h2, hG, hs⟩ hT
    obtain ⟨a, b, hD, hC, -⟩ := id hG
    have h : Ring (c t) a b := ⟨hD, hC⟩
    have hgw := (grid3_iff h (hr.inj t) hr.twice).1 hG
    by_cases hab : col a = col b
    · exact ⟨t, le_rfl, hT.le, h2, gw_sameExt3 h hgw hab⟩
    obtain ⟨r, h4, h5, -, -, -, h6⟩ := grid_run_of (X := True) hS hr h hab hgw (fun _ => hs.honest h.circle a b hD) hT
    exact ⟨r + 1, by omega, h5, h2, h6 trivial⟩

/-- **(3) Four robots of two colours or more, from grid points to the final state**, within 604 epochs. -/
theorem fiveFourAfter_grid (hχ : Chooser χ) : FiveFourAfterLeads χ (124 + (108 + (8 + (360 + 4)))) (fun _ _ col p => TwoColours col ∧ Grid3 col p) (Done (step5 χ)) := by
  have e6 : FiveFourAfterLeads χ 4 (fun _ _ col p => TwoColours col ∧ Last3 col p) (Done (step5 χ)) := fiveFourAfter_of (lemma6R_step5 χ)
  have e5 : FiveFourAfterLeads χ (360 + 4) (fun _ _ col p => TwoColours col ∧ Grid3 col p ∧ SameExt3 col p) (Done (step5 χ)) :=
    fiveFourAfter_trans (fiveFourAfter_of (lemma5R_step5 hχ)) e6
  refine fiveFourAfter_trans (fiveFourAfter_imp (fiveFourAfter_return hχ) fun _ _ _ _ h => Or.inr h) ?_
  -- the end phase may come before the semicircle
  intro n m col σ c hr hn t T hA hT
  obtain ⟨v, hT1, hT2⟩ := epochsBetween_split hT
  obtain ⟨u, h1, h2, h3 | ⟨h3, h4, h5⟩⟩ := fiveFourAfter_flagged hχ n m col σ c hr hn t v hA hT1
  · obtain ⟨w, h6, h7, h8⟩ := e6 n m col σ c hr hn u T h3 (epochsBetween_start h2 (hT2.mono (by norm_num)))
    exact ⟨w, h1.trans h6, h7, h8⟩
  · have e4 : FiveFourAfterLeads χ 8 (fun _ _ col p => TwoColours col ∧ Circle p ∧ Flag3 true col p) fun _ _ col p => Grid3 col p ∧ Flag3 true col p :=
      fiveFourAfter_of (lemma4_flag_of (onCircle_step5 χ))
    obtain ⟨v', hT3, hT4⟩ := epochsBetween_split hT2
    obtain ⟨w, h6, h7, h8, h9⟩ := e4 n m col σ c hr hn u v' ⟨h3, h4, fun _ => h5⟩ (epochsBetween_start h2 hT3)
    obtain ⟨x, h10, h11, h12⟩ := e5 n m col σ c hr hn w T ⟨h3, h8, h9 rfl⟩ (epochsBetween_start h7 hT4)
    exact ⟨x, by omega, h11, h12⟩

/-- **(3) Four robots reach the final state within 829 epochs**, from every start, for every choice and every fair schedule of the runs of `step5 χ`. -/
theorem fiveFourAfter_done (hχ : Chooser χ) : FiveFourAfterLeads χ 829 (fun _ _ _ _ => True) (Done (step5 χ)) := by
  intro n m col σ c hr hn t T _ hT
  obtain ⟨v, hT1, hT2⟩ := epochsBetween_split (a := 108) (b := 109 + 8 + (124 + (108 + (8 + (360 + 4))))) (hT.mono (by norm_num))
  obtain ⟨u, h1, h2, h3⟩ := fiveFourAfter_goal hχ n m col σ c hr hn t v trivial hT1
  have hT2 := epochsBetween_start h2 hT2
  by_cases hc : TwoColours col
  · rcases h3 with h3 | h3
    · obtain ⟨w, h4, h5, h6⟩ := fiveFourAfter_trans (fiveFourAfter_imp (fiveFourAfter_lemma4 hχ false) fun _ _ _ _ h => Or.inr ⟨h.1, h.2.1⟩) (fiveFourAfter_grid hχ)
        n m col σ c hr hn u T ⟨hc, h3, fun h => by cases h⟩ hT2
      exact ⟨w, h1.trans h4, h5, h6⟩
    · obtain ⟨w, h4, h5, h6⟩ := fiveFourAfter_of (lemma6R_step5 χ) n m col σ c hr hn u T h3 (hT2.mono (by norm_num))
      exact ⟨w, h1.trans h4, h5, h6⟩
  · exact ⟨u, h1, hT2.le, oneColour_step5 χ n m col (c u) hr.twice hc (hr.inj u) (h3.resolve_right fun h => hc h.1)⟩

/-- **(3) Four robots separate within 829 epochs**, in the model of Theorem 1 (p. 23): for every choice `χ`, every admitted start with four robots, every fair semi-synchronous schedule and
every admitted frames, the colours are on concentric semicircles from round `T` on, if 829 epochs are over at round `T`.  Not `Theorem1`: the number of robots is four. -/
theorem fiveFourAfter_separate (hχ : Chooser χ) (w : model_v_opaque.World) (hw : w.1.n = 4) : TimeBound axes_v_opaque opaqueGoal (program5 χ) w.1 w.junk 829 := by
  intro e he T hT
  obtain ⟨s, hs, h0, hp⟩ := run_eq_step5 χ w.1 _ e he
  obtain ⟨-, hinj, htw⟩ := w.2
  have hr : Run (step5 χ) w.1.col e.sched e.pos := by
    refine ⟨htw, he.2.1, fun t => ?_, fun t => ⟨s t, hs t, hp t⟩⟩
    induction t with
    | zero => rw [h0]; exact hinj
    | succ t ih => rw [hp t]; exact distinct5 χ hχ _ _ _ htw _ _ _ (hs t) ih
  obtain ⟨u, -, huT, hsep, hfix⟩ := fiveFourAfter_done hχ _ _ _ _ _ hr hw 0 T trivial hT
  refine holdsFrom_monotone w.1.col e.pos huT ⟨fun t ht => ?_, hsep⟩
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih => rw [hp t, ih]; exact hfix _ _ (hs t)

/-- There is a choice, so there is one program that separates every four robots within 829 epochs. -/
theorem fiveFourAfter_exists : ∃ π : ColouredProgram axes_v_opaque.multiplicity.level, ∀ w : model_v_opaque.World, w.1.n = 4 →
    TimeBound axes_v_opaque opaqueGoal π w.1 w.junk 829 :=
  ⟨program5 chooseTwo, fiveFourAfter_separate FourLevel.chooser_chooseTwo⟩

end Four

end

end MobilityMatters.Survey.Separation.Opaque.FiveFourAfter
