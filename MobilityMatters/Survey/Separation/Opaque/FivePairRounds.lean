module

public import MobilityMatters.Survey.Separation.Opaque.FiveNextPair

@[expose] public section

/-!
# Separation of opaque robots in SSYNC, fifth revision: the rounds until the next pair, and both ends inside with moving heirs

Hub task #7242 (continues #7228, items 1 and 2 of its list), on **our revised program** (fifth revision, `Opaque/RevisedFive.lean`, #7046), never the
algorithm as printed, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434, pp. 17-23; the widenings and the ends that go inside belong to Lemma 3,
pp. 18-19).  **(1) is neither proved nor refuted: it is reduced to one question, whether an endless run exists.  (2) is proved: neither old end is an end
afterwards, also if the heirs move.  (3) is proved in part.**  No survey row is booked.  `Leaves5` stays OPEN.  `Widenings5` is FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.

"Every choice" means every `χ` with `Chooser χ`; this and `Run` (a fair SSYNC run with distinct positions, every colour on two robots) are hypotheses, not results.
`Pair o p e f`: `e`, `f` are the two ends, level, all others strictly lower; `e` is the end of the side `o`.  `N` is `fiveInsideMoves c r v`, the number of
rounds from `r` to `v - 1` in which a robot that is no end moves.  `FivePairRoundsTop o p f` (short: **`f` is on top**): all others are strictly lower than `f` and
strictly further on the side `o`.

| source | Lean name | status |
|---|---|---|
| a robot that is no end and moves does not see `f` | `fivePairRounds_blind` | PROVED for every choice, hypotheses: distinct robots, `o = 1` or `-1`, signs `1` or `-1`, `f` on top |
| `f` stays | `fivePairRounds_stay` | PROVED, the same hypotheses and a second robot |
| on every line through `f` with a robot some robot rests, so no such line is given up | `fivePairRounds_rest`, `fivePairRounds_lines` | PROVED, the same hypotheses, and the end of the side `o` does not move |
| new lines through `f` come in at most `n - 1` rounds, less the lines at the start | `fivePairRounds_new` | PROVED, hypotheses: `Run`, `o = 1` or `-1`, `f` on top and the end of the side `o` does not move in all these rounds |
| `N ≤ n - 2 +` the number of returns | `fivePairRounds_moves` | PROVED, the same hypotheses; **the returns are NOT bounded** |
| in a return every robot that moves ends on a line through `f` and a robot at rest | `fivePairRounds_behind` | PROVED, hypotheses: those of `fivePairRounds_rest`, no new line |
| `N = 0` with at most three robots | `fivePairRounds_three`, `fivePairRounds_four` | PROVED, hypotheses: `Run`, `o = 1` or `-1`, `f` on top |
| the ends alone move in at most `2 n` rounds | `fivePairRounds_changes` | PROVED, hypotheses: `Chooser χ`, `Run`, `o = 1` or `-1`, `f` on top in all these rounds |
| an endless run: `f` on top for ever, a robot moves in every round, not fair | `FivePairRoundsEndless` | DEFINED |
| **(1): `N` has a bound that depends on the state (and on `n`, `χ`, the colours) if and only if the state has no endless run** | `fivePairRounds_bound_iff` | PROVED, hypotheses: `Chooser χ`, every colour on two robots, `o = 1` or `-1`, distinct robots |
| an endless run gives, for every `K`, a fair run with `N ≥ K` | `fivePairRounds_family` | PROVED (the implication only), the same hypotheses and an endless run |
| (1) for the next pair of `FiveNextPair.fiveNextPair_comes` | `fivePairRounds_pair` | PROVED (CONDITIONAL: no endless run from the state after round `r`), further hypotheses: `Chooser χ`, and those of `fiveNextPair_comes` |
| no endless run with at most three robots | `fivePairRounds_three_endless` | PROVED, hypotheses: those of `fivePairRounds_bound_iff`, `n ≤ 3` |
| an endless run, or that there is none, for four robots or more | no name | OPEN |
| an end that goes inside sees a robot exactly on the heir place | `fivePairRounds_heirs` | PROVED for every choice, hypotheses: distinct robots, `Pair`, signs `1` or `-1`, the end goes inwards |
| **this robot goes only outwards** | `fivePairRounds_out` | PROVED, hypotheses: `Chooser χ`, distinct robots, `Pair`, signs, it is on the heir place and sees the end |
| **(2): the ends after both went inside** | `fivePairRounds_both` | PROVED, hypotheses: `Chooser χ`, `Run`, `Pair`, both ends go inwards |
| (3): the depth in the state | `fivePairRounds_depth` | PROVED, the same hypotheses and `FiveBillsState` with `B ≥ 0`, `δ ≥ 1 / 2` |
| (3): the two discs in the state (`A` and `B` of `FiveBillsState`) | no name | OPEN |
| (3): within `2 n + 2` epochs level ends, or an end goes inside again | `fivePairRounds_level` | PROVED, hypotheses: `Chooser χ`, `Run` |
| (3): when the next pair comes, without the second case | no name | OPEN |
| the bound on the moves of the ends (Lemma 3, pp. 18-19, for our `step5`) | `RevisedFive.Widenings5` | FALSE for every `k` (`SixGoalEndsThree.sixGoalEndsThree_widenings`, PROVED, no hypothesis; six robots, about our `step5`): one constructed choice `χ` with `Chooser χ` has, for every `K`, a fair run from level ends with `K` epochs in which an end moves and `Goal3` fails, the start depending on `K`; other choices are not refuted.  Not used |
| the all-choices six-robot bound on our `step5`: `Goal3` within `K` epochs from every start (Lemma 3, pp. 18-19; Theorem 1, p. 23) | `∀ χ, Chooser χ → FiveCircleFlagGoal χ 6 K` (for every `K`) | FALSE as an all-choices statement for every `K` (`SixGoalEndsThree.sixGoalEndsThree_goal`, PROVED, no hypothesis): one `χ` with `Chooser χ` has `¬ FiveCircleFlagGoal χ 6 K` for every `K`; it does not refute other individual choices.  Not used |
| the flag back on the semicircle | `FiveWidenings.FlagBack5` | FALSE (`FiveFlagFive.fiveFlagFive_not`, PROVED, no hypothesis; hub task #7346: five robots, two colours), not used |
| the other open statements | `Wides5`, `Leaves5`, `Quiet5`, `Lifts5`, `Relays5`, `Answers5` | OPEN, not used |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

## (1)

A robot between the ends that sees `f` stays, since `f` is higher than the other end that it sees.  So on each line through `f` the first robot rests, and a line
is never empty again while the end of the side `o` sleeps.  A robot that moves either comes to a new line, at most `n - 2` times, or it returns to a line with a
robot at rest.  A linear bound needs a bound on these returns, and none is given.

A round has finitely many outcomes from one state: the active robots and the signs of the frames.  So if `N` has no bound, König's argument gives one endless
run.  Conversely the first `K + 2 n` rounds of an endless run, followed by rounds in which all are active, are a fair run with `N ≥ K`.  **So the
question is whether an endless run exists from the state.**  That the states with an endless run arise after a departure is a further question: for the `N` of
`fiveNextPair_comes` only one direction is proved (`fivePairRounds_pair`).  The bound of `fivePairRounds_bound_iff` is not computed, and it depends on `χ` and on the state, not on `n` alone.

`fivePairRounds_pair` is not shown to have an instance: with three robots there is no endless run, but every colour is on two robots, so there is one colour and
no end goes inside (by hand).

## (2)

An end `e` goes inside only if a robot is on the heir place of its side.  This robot sees `e`.  If it does not see `f`, its two ends in sight are not level, and it
stays.  If it sees both, it stays in a complete or legal view (`HeirIn`), and otherwise it stays or makes the small shift, which goes away from the middle.  So
afterwards it is still further out than the new place of `e`.  This removes the hypothesis of `FiveNextPair.fiveNextPair_both` that the heir does not move.
The new ends are two other robots, lower than the old level, at least `cos (brk m)` times as far apart as `e` and `f`.  In the place of the factor `3 / 2` there is this one,
which is less than `1`.  Which of the other robots they are is not said: a robot hidden from `e` can be further out than the heir.

## (3)

With the new ends as a pair at once, `δ` becomes at most `(δ + 1 / 2) / cos (brk m)`.  The other two numbers have no such bound here: a robot can be deep
below a new end and near its column.  Before the next level ends an end can go inside again, over a false pair, so `fivePairRounds_level` has two cases.

## What is left, as a flat list

1. An endless run, or a proof that there is none; it is enough to look at rounds in which the end of the side `o` sleeps and no new line through `f` comes (by hand,
   from `fivePairRounds_changes` and `fivePairRounds_new`).
2. After both ends went inside: how often an end goes inside again before the next pair, and `A`, `B` of the state.
3. `Leaves5`: how often an end goes inside, over all pairs.

No search was run for this task.
-/

namespace MobilityMatters.Survey.Separation.Opaque.FivePairRounds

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
open MobilityMatters.Survey.Separation.Opaque.FiveFar
open MobilityMatters.Survey.Separation.Opaque.FiveBills
open MobilityMatters.Survey.Separation.Opaque.FiveInside
open MobilityMatters.Survey.Separation.Opaque.FiveNextPair

noncomputable section

open Classical

/-! ## (1) Who moves while `f` is alone on top -/

section Top

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {f i j : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}

/-- **`f` is alone on the highest level and alone in the outermost column of the side `-o`.** -/
structure FivePairRoundsTop (o : ℝ) (p : Config n) (f : Fin n) : Prop where
  out : ∀ j, j ≠ f → o * p f 0 < o * p j 0
  low : ∀ j, j ≠ f → p j 1 < p f 1

theorem fivePairRounds_outer (H : FivePairRoundsTop o p f) : Outer (-o) p f := fun j hj =>
  Or.inl (by have := H.out j hj; linarith)

theorem fivePairRounds_broad (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o p f) (hj : j ≠ f) : Broad p := by
  have := H.out j hj
  rcases ho with rfl | rfl
  · exact ⟨f, j, by linarith⟩
  · exact ⟨j, f, by linarith⟩

theorem fivePairRounds_flip {t : ℝ} (ht : t = 1 ∨ t = -1) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o p f) :
    FivePairRoundsTop (o * t) (fl t p) f := by
  have e2 : ∀ x : ℝ, o * t * (t * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul ht ho).2]
  exact ⟨fun j hj => by simp only [flip_zero', e2]; exact H.out j hj, fun j hj => by simp only [flip_one']; exact H.low j hj⟩

/-- A robot that is no end is no end in its own frame. -/
theorem fivePairRounds_mid {t : ℝ} (ht : t = 1 ∨ t = -1) (hp : Function.Injective p) (n1 : ¬ Outer 1 p j) (n2 : ¬ Outer (-1) p j) :
    ¬ (LeftTerm (fl t p j) ((globalView col (fl t p) j).image Prod.fst) ∨
      RightTerm (fl t p j) ((globalView col (fl t p) j).image Prod.fst)) := by
  have hq := fl_inj ht hp
  have back : ∀ {o}, Outer o (fl t p) j → Outer (o * t) p j := fun {o} h => by
    have := outer_fl ht h
    have e : fl t (fl t p) = p := by funext k; exact Program.flip_flip ht _
    rwa [e] at this
  rw [(term_iff hq).1, (term_iff hq).2]
  rintro (h | h) <;> have := back h <;> rcases ht with e | e <;> rw [e] at this
  · exact n2 (by simpa using this)
  · exact n1 (by simpa using this)
  · exact n1 (by simpa using this)
  · exact n2 (by simpa using this)

/-- A robot between the ends that sees `f` stays, in its frame. -/
theorem fivePairRounds_rule (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o q f) (fi : i ≠ f) (sf : SeesOpaque q i f)
    (hT : ¬ (LeftTerm (q i) ((globalView col q i).image Prod.fst) ∨ RightTerm (q i) ((globalView col q i).image Prod.fst))) :
    rule5By χ (q i) (globalView col q i) = q i := by
  have hf : q f ∈ (globalView col q i).image Prod.fst := mem_vis.2 ⟨f, fi.symm, sf, rfl⟩
  unfold rule5By
  rw [ite_eq_right hT]
  obtain ⟨haS, haL⟩ := left_mem ⟨_, hf⟩
  obtain ⟨hbS, hbL⟩ := right_mem ⟨_, hf⟩
  obtain ⟨a, -, -, ha⟩ := mem_vis.1 haS
  obtain ⟨b, -, -, hb⟩ := mem_vis.1 hbS
  rw [← ha] at haL ⊢
  rw [← hb] at hbL ⊢
  have c1 : ¬ (q a 1 = q b 1 ∧ q a 0 < q b 0) := by
    rintro ⟨hl, hab⟩
    have h1 : q a 0 ≤ q f 0 := haL _ hf
    have h2 : q f 0 ≤ q b 0 := hbL _ hf
    by_cases af : a = f
    · by_cases bf : b = f
      · rw [af, bf] at hab; exact lt_irrefl _ hab
      · have := H.low b bf; rw [← hl, af] at this; exact lt_irrefl _ this
    · by_cases bf : b = f
      · have := H.low a af; rw [hl, bf] at this; exact lt_irrefl _ this
      · have h3 := H.out a af
        have h4 := H.out b bf
        rcases ho with rfl | rfl <;> linarith
  unfold midRule5By
  rw [ite_eq_left c1]
  exact ite_eq_right fun h => absurd (h.2 _ hf) (not_le.2 (H.low i fi))

/-- **A robot that is no end and moves does not see `f`**, for every choice. -/
theorem fivePairRounds_blind (hp : Function.Injective p) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o p f)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (n1 : ¬ Outer 1 p j) (n2 : ¬ Outer (-1) p j) (jf : j ≠ f) (h : step5 χ n m col τ s p j ≠ p j) :
    ¬ SeesOpaque p j f := fun sf => h (by
  by_cases hσ : j ∈ τ
  swap
  · exact ite_eq_right hσ
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 (hs j)]; exact ite_eq_left hσ
  rw [e1, fivePairRounds_rule (sg_mul (hs j) ho).1 (fivePairRounds_flip (hs j) ho H) jf ((sees_flip (hs j) p j f).2 sf)
    (fivePairRounds_mid (hs j) hp n1 n2)]
  exact Program.flip_flip (hs j) _)

/-- **`f` stays**, for every choice. -/
theorem fivePairRounds_stay (hp : Function.Injective p) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o p f)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hj : j ≠ f) : step5 χ n m col τ s p f = p f := by
  by_cases hσ : f ∈ τ
  swap
  · exact ite_eq_right hσ
  obtain ⟨-, e1⟩ := fiveInside_turn (χ := χ) (m := m) (col := col) hp (fivePairRounds_broad ho H hj) (fiveInside_neg ho)
    (fivePairRounds_outer H) hs hσ
  have hq := fl_inj (hs f) hp
  have K := fivePairRounds_flip (hs f) ho H
  have hne : ((globalView col (fl (s f) p) f).image Prod.fst).Nonempty := by
    obtain ⟨y, hy, -⟩ := ray_vis (col := col) hq hj; exact ⟨y, hy⟩
  have hlow : ∀ y ∈ (globalView col (fl (s f) p) f).image Prod.fst, y 0 ≠ fl (s f) p f 0 ∧ y 1 < fl (s f) p f 1 := fun y hy => by
    obtain ⟨l, h1, -, rfl⟩ := mem_vis.1 hy
    exact ⟨fun h => by have := K.out l h1; rw [h] at this; exact lt_irrefl _ this, K.low l h1⟩
  have e2 : endRule5 (fl (s f) p f) (globalView col (fl (s f) p) f) ((globalView col (fl (s f) p) f).image Prod.fst) = fl (s f) p f := by
    have hL := (hlow _ (left_mem hne).1).2
    have hR := (hlow _ (right_mem hne).1).2
    unfold endRule5
    rw [ite_eq_left ⟨fun y hy => (hlow y hy).1, fun y hy => (hlow y hy).2.le⟩]
    split_ifs with c1 c2 c2
    · exact absurd c2.1 hR.ne'
    · unfold endDest3
      exact ite_eq_right fun h => hR.ne' h.1
    · exact absurd c2.1 hL.ne
    · unfold endDest3
      exact ite_eq_right fun h => hL.ne h.1
  rw [e1, e2]; exact Program.flip_flip (hs f) _

/-! ### The lines through `f` -/

/-- The line through `f` and `j`, as the way to the side for each unit down. -/
def fivePairRoundsLine (p : Config n) (f j : Fin n) : ℝ := (p j 0 - p f 0) / (p f 1 - p j 1)

/-- **The lines through `f` on which there are other robots.** -/
def fivePairRoundsLines (p : Config n) (f : Fin n) : Finset ℝ := (Finset.univ.erase f).image (fivePairRoundsLine p f)

theorem fivePairRounds_lines_card (p : Config n) (f : Fin n) : (fivePairRoundsLines p f).card ≤ n - 1 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- The first robot on the line from `f` to `i` sees `f`; if `f` and `i` do not see each other, it is strictly between them. -/
theorem fivePairRounds_front (hp : Function.Injective p) (H : FivePairRoundsTop o p f) (fi : i ≠ f) :
    ∃ d, d ≠ f ∧ SeesOpaque p f d ∧ fivePairRoundsLine p f d = fivePairRoundsLine p f i ∧
      (¬ SeesOpaque p f i → o * p d 0 < o * p i 0) := by
  by_cases h : SeesOpaque p f i
  · exact ⟨i, fi, h, rfl, fun h' => absurd h h'⟩
  obtain ⟨d, d1, -, ⟨t, t0, t1, e0, e1⟩, d2⟩ := StageInside.nearest hp h
  have h1 := H.out i fi
  have h2 := H.low i fi
  refine ⟨d, d1, d2, ?_, fun _ => ?_⟩
  · unfold fivePairRoundsLine
    rw [show p d 0 - p f 0 = t * (p i 0 - p f 0) by linarith, show p f 1 - p d 1 = t * (p f 1 - p i 1) by linarith,
      mul_div_mul_left _ _ t0.ne']
  · have h3 : o * p d 0 = o * p f 0 + t * (o * p i 0 - o * p f 0) := by
      rw [show p d 0 = p f 0 + t * (p i 0 - p f 0) by linarith]; ring
    nlinarith

/-- **On every line through `f` some robot rests**, if the end of the side `o` does not move: the first one from `f`. -/
theorem fivePairRounds_rest (hp : Function.Injective p) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o p f)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (he : ∀ e, Outer o p e → step5 χ n m col τ s p e = p e) (fi : i ≠ f) :
    ∃ d, d ≠ f ∧ step5 χ n m col τ s p d = p d ∧ fivePairRoundsLine p f d = fivePairRoundsLine p f i := by
  obtain ⟨d, d1, d2, d3, -⟩ := fivePairRounds_front hp H fi
  refine ⟨d, d1, ?_, d3⟩
  by_contra hno
  have k1 : ¬ Outer o p d := fun h => hno (he d h)
  have k2 : ¬ Outer (-o) p d := fun h => d1 (outer_unique h (fivePairRounds_outer H))
  have k3 : ¬ Outer 1 p d ∧ ¬ Outer (-1) p d := by
    rcases ho with rfl | rfl
    · exact ⟨k1, k2⟩
    · exact ⟨by simpa using k2, k1⟩
  exact fivePairRounds_blind hp ho H hs k3.1 k3.2 d1 hno (StageInside.sees_symm d2)

/-- **No line through `f` is given up** while the end of the side `o` does not move. -/
theorem fivePairRounds_lines (hp : Function.Injective p) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o p f)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (he : ∀ e, Outer o p e → step5 χ n m col τ s p e = p e) :
    fivePairRoundsLines p f ⊆ fivePairRoundsLines (step5 χ n m col τ s p) f := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
  have fi := (Finset.mem_erase.1 hi).1
  obtain ⟨d, d1, d2, d3⟩ := fivePairRounds_rest (χ := χ) (m := m) (col := col) (τ := τ) hp ho H hs he fi
  refine Finset.mem_image.2 ⟨d, Finset.mem_erase.2 ⟨d1, Finset.mem_univ _⟩, ?_⟩
  rw [← d3]; unfold fivePairRoundsLine
  rw [d2, fivePairRounds_stay hp ho H hs fi]

/-- **If no new line comes, every robot that moves ends on a line through `f` and a robot that rests.** -/
theorem fivePairRounds_behind (hp : Function.Injective p) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o p f)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (he : ∀ e, Outer o p e → step5 χ n m col τ s p e = p e)
    (hl : fivePairRoundsLines (step5 χ n m col τ s p) f = fivePairRoundsLines p f) (hj : step5 χ n m col τ s p j ≠ p j) :
    ∃ d, d ≠ f ∧ d ≠ j ∧ step5 χ n m col τ s p d = p d ∧
      fivePairRoundsLine (step5 χ n m col τ s p) f j = fivePairRoundsLine p f d := by
  have jf : j ≠ f := fun h => by
    subst h
    by_cases h' : ∃ l, l ≠ j
    · obtain ⟨l, hl⟩ := h'; exact hj (fivePairRounds_stay hp ho H hs hl)
    · exact hj (he j fun l hl => absurd ⟨l, hl⟩ h')
  have h1 : fivePairRoundsLine (step5 χ n m col τ s p) f j ∈ fivePairRoundsLines p f := by
    rw [← hl]; exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨jf, Finset.mem_univ _⟩)
  obtain ⟨i, hi, e⟩ := Finset.mem_image.1 h1
  obtain ⟨d, d1, d2, d3⟩ := fivePairRounds_rest (χ := χ) (m := m) (col := col) (τ := τ) hp ho H hs he (Finset.mem_erase.1 hi).1
  exact ⟨d, d1, fun h => hj (h ▸ d2), d2, by rw [d3, e]⟩

/-- **A robot that is no end moves only if there are four robots.** -/
theorem fivePairRounds_four (hp : Function.Injective p) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o p f)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (n1 : ¬ Outer 1 p j) (n2 : ¬ Outer (-1) p j) (h : step5 χ n m col τ s p j ≠ p j) : 4 ≤ n := by
  have jf : j ≠ f := fun h' => by
    have := fivePairRounds_outer H
    rw [← h'] at this
    rcases ho with rfl | rfl
    · exact n2 this
    · exact n1 (by simpa using this)
  have hb := fivePairRounds_blind hp ho H hs n1 n2 jf h
  have hb' : ¬ SeesOpaque p f j := fun h => hb (StageInside.sees_symm h)
  obtain ⟨d, d1, d2, -, d3⟩ := fivePairRounds_front hp H jf
  have d3 := d3 hb'
  obtain ⟨e, he⟩ := exists_outer hp j ho
  have h1 := he.le j
  have h2 := H.out j jf
  have ej : j ≠ e := fun h' => by
    rw [← h'] at he
    rcases ho with rfl | rfl
    · exact n1 he
    · exact n2 he
  have ed : d ≠ e := fun h' => by rw [h'] at d3; linarith
  have ef : f ≠ e := fun h' => by rw [← h'] at h1; linarith
  have dj : d ≠ j := fun h' => by rw [h'] at d3; exact lt_irrefl _ d3
  have hc : ({f, j, d, e} : Finset (Fin n)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [jf.symm, d1.symm, ef]), Finset.card_insert_of_notMem (by simp [dj.symm, ej]),
      Finset.card_insert_of_notMem (by simp [ed]), Finset.card_singleton]
  have := Finset.card_le_univ ({f, j, d, e} : Finset (Fin n))
  rw [hc, Fintype.card_fin] at this; exact this

end Top

/-! ## (1) How many rounds -/

section Rounds

variable {n m : ℕ} {col : Fin n → Fin m} {o : ℝ} {f : Fin n} {χ : Choice} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {k r t T : ℕ}

theorem fivePairRounds_next (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1) (H : FivePairRoundsTop o (c k) f)
    (low : ∀ j, j ≠ f → c (k + 1) j 1 < c (k + 1) f 1) : FivePairRoundsTop o (c (k + 1)) f := by
  obtain ⟨j0, hj0, -⟩ := hr.twice f
  have hb := fivePairRounds_broad ho H hj0
  have hO := fivePairRounds_outer H
  refine ⟨fun j hj => ?_, low⟩
  rcases (run_rounds hχ hr k).inner hb (fiveNextPair_quiet hχ hr hb ho hO H.low) (fiveInside_neg ho) hO hj with h | ⟨h, -, -⟩
  · linarith
  · have := H.out j hj; rw [h] at this; exact absurd this (lt_irrefl _)

/-- In round `k` some robot stands on a new line through `f` afterwards. -/
def FivePairRoundsNew (c : ℕ → Config n) (f : Fin n) (k : ℕ) : Prop := fivePairRoundsLines (c (k + 1)) f ≠ fivePairRoundsLines (c k) f

/-- **While the end of the side `o` does not move, new lines through `f` come in at most `n - 1` rounds**, less the lines at the start; for every choice and
every schedule. -/
theorem fivePairRounds_new (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1) (htT : t ≤ T)
    (H : ∀ k, t ≤ k → k < T → FivePairRoundsTop o (c k) f) (he : ∀ k, t ≤ k → k < T → ∀ e, Outer o (c k) e → c (k + 1) e = c k e) :
    ((Finset.Ico t T).filter fun k => FivePairRoundsNew c f k).card + (fivePairRoundsLines (c t) f).card ≤ (fivePairRoundsLines (c T) f).card := by
  rw [Finset.card_filter]
  induction T, htT using Nat.le_induction with
  | base => simp
  | succ T hT ih =>
    rw [Finset.sum_Ico_succ_top hT]
    have ih := ih (fun k a b => H k a (by omega)) fun k a b => he k a (by omega)
    obtain ⟨s, hs, es⟩ := hr.step T
    have hsub : fivePairRoundsLines (c T) f ⊆ fivePairRoundsLines (c (T + 1)) f := by
      have h1 := he T hT (by omega)
      rw [es] at h1 ⊢
      exact fivePairRounds_lines (hr.inj T) ho (H T hT (by omega)) hs h1
    split_ifs with h
    · have := Finset.card_lt_card (hsub.ssubset_of_ne fun e => h e.symm)
      omega
    · have := Finset.card_le_card hsub
      omega

/-- The rounds from `t` to `T - 1` in which a robot that is no end moves and no new line through `f` comes.  By `fivePairRounds_behind` each robot that
moves then ends on a line through `f` and a robot at rest. -/
def fivePairRoundsReturns (c : ℕ → Config n) (f : Fin n) (t T : ℕ) : ℕ :=
  ((Finset.Ico t T).filter fun k => FiveInsideBusy c k ∧ ¬ FivePairRoundsNew c f k).card

/-- **While the end of the side `o` does not move, `N` is at most `n - 2` and the number of returns.** -/
theorem fivePairRounds_moves (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1) (htT : t ≤ T)
    (H : ∀ k, t ≤ k → k < T → FivePairRoundsTop o (c k) f) (he : ∀ k, t ≤ k → k < T → ∀ e, Outer o (c k) e → c (k + 1) e = c k e) :
    fiveInsideMoves c t T ≤ (n - 2) + fivePairRoundsReturns c f t T := by
  have h1 := fivePairRounds_new hr ho htT H he
  have h2 := fivePairRounds_lines_card (c T) f
  have h3 : 0 < (fivePairRoundsLines (c t) f).card := by
    obtain ⟨j, hj, -⟩ := hr.twice f
    exact Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)⟩
  have h4 : fiveInsideMoves c t T ≤ ((Finset.Ico t T).filter fun k => FivePairRoundsNew c f k).card + fivePairRoundsReturns c f t T := by
    unfold fiveInsideMoves fivePairRoundsReturns
    refine (Finset.card_le_card fun k hk => ?_).trans (Finset.card_union_le _ _)
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hk
    by_cases h : FivePairRoundsNew c f k
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨a, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨a, b, h⟩)
  omega

/-- **With at most three robots `N = 0`.** -/
theorem fivePairRounds_three (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1) (hn : n ≤ 3)
    (H : ∀ k, t ≤ k → k < T → FivePairRoundsTop o (c k) f) : fiveInsideMoves c t T = 0 := by
  refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun k hk => ?_)
  obtain ⟨a, b⟩ := Finset.mem_Ico.1 hk
  rintro ⟨j, n1, n2, h⟩
  obtain ⟨s, hs, es⟩ := hr.step k
  rw [es] at h
  have := fivePairRounds_four (hr.inj k) ho (H k a b) hs n1 n2 h
  omega

/-- The rounds before `T` in which some robot moves. -/
def fivePairRoundsChanges (c : ℕ → Config n) (T : ℕ) : ℕ := ((Finset.range T).filter fun k => c (k + 1) ≠ c k).card

theorem fivePairRounds_moves_le (c : ℕ → Config n) (T : ℕ) : fiveInsideMoves c 0 T ≤ fivePairRoundsChanges c T := by
  unfold fiveInsideMoves fivePairRoundsChanges
  refine Finset.card_le_card fun k hk => ?_
  obtain ⟨a, j, -, -, h⟩ := Finset.mem_filter.1 hk
  exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Finset.mem_Ico.1 a).2, fun e => h (by rw [e])⟩

/-- **The ends alone move in at most `2 n` rounds** while `f` is alone on top, for every choice and every schedule. -/
theorem fivePairRounds_changes (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (ho : o = 1 ∨ o = -1)
    (H : ∀ k, k < T → FivePairRoundsTop o (c k) f) : fivePairRoundsChanges c T ≤ fiveInsideMoves c 0 T + 2 * n := by
  obtain ⟨j0, hj0, -⟩ := hr.twice f
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [fivePairRoundsChanges]
  have hb0 := fivePairRounds_broad ho (H 0 hT) hj0
  have hd : departures c 0 T = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun k hk => ?_
    have hk := H k (Finset.mem_Ico.1 hk).2
    exact fiveNextPair_quiet hχ hr (fivePairRounds_broad ho hk hj0) ho (fivePairRounds_outer hk) hk.low
  have h1 := losses5_eq (T := T) hχ hr hb0
  have h2 : leaveCost σ c 0 T = 0 := by unfold leaveCost; rw [hd]; exact Finset.sum_empty
  have h3 := climbs_le (σ := σ) (p := c) (Nat.zero_le T)
  have h4 := pot_le (c T)
  have h5 : fivePairRoundsChanges c T ≤ fiveInsideMoves c 0 T + ((Finset.Ico 0 T).filter fun r => ClimbRound (σ r) (c r)).card := by
    unfold fivePairRoundsChanges fiveInsideMoves
    refine (Finset.card_le_card fun k hk => ?_).trans (Finset.card_union_le _ _)
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hk
    have a := Finset.mem_range.1 a
    have hk := H k a
    have a' : k ∈ Finset.Ico 0 T := Finset.mem_Ico.2 ⟨Nat.zero_le _, a⟩
    by_cases hB : FiveInsideBusy c k
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨a', hB⟩)
    refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨a', ?_⟩)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 b
    obtain ⟨s, hs, es⟩ := hr.step k
    have fi : i ≠ f := fun h => hi (by rw [h, es]; exact fivePairRounds_stay (hr.inj k) ho hk hs hj0)
    have h6 : Outer o (c k) i := by
      by_contra hno
      have k2 : ¬ Outer (-o) (c k) i := fun h => fi (outer_unique h (fivePairRounds_outer hk))
      refine hB ⟨i, ?_, ?_, hi⟩ <;> rcases ho with rfl | rfl
      · exact hno
      · simpa using k2
      · exact k2
      · exact hno
    exact ⟨o, i, ho, h6, by_contra fun h => hi (run_rounds_idle hr k i h), f, hk.low i fi⟩
  omega

/-! ### A bound exists if and only if there is no endless run -/

/-- A sequence of rounds, with any set of active robots in each round (also none), not necessarily fair. -/
def FivePairRoundsPath (χ : Choice) (col : Fin n → Fin m) (c : ℕ → Config n) : Prop :=
  ∀ t, ∃ (τ : Set (Fin n)) (s : Fin n → ℝ), (∀ i, s i = 1 ∨ s i = -1) ∧ c (t + 1) = step5 χ n m col τ s (c t)

/-- **An endless run from `p`**: `f` is alone on top for ever, and some robot moves in every round.  Such a run is not fair. -/
def FivePairRoundsEndless (χ : Choice) (col : Fin n → Fin m) (o : ℝ) (f : Fin n) (p : Config n) : Prop :=
  ∃ c, FivePairRoundsPath χ col c ∧ c 0 = p ∧ ∀ t, FivePairRoundsTop o (c t) f ∧ c (t + 1) ≠ c t

/-- From `q` there is a path on which `f` stays alone on top until some robot has moved in more than `B` rounds. -/
def FivePairRoundsLong (χ : Choice) (col : Fin n → Fin m) (o : ℝ) (f : Fin n) (B : ℕ) (q : Config n) : Prop :=
  ∃ c T, FivePairRoundsPath χ col c ∧ c 0 = q ∧ (∀ k, k < T → FivePairRoundsTop o (c k) f) ∧ B < fivePairRoundsChanges c T

theorem fivePairRounds_finite (χ : Choice) (col : Fin n → Fin m) (p : Config n) :
    {q | ∃ (τ : Set (Fin n)) (s : Fin n → ℝ), (∀ i, s i = 1 ∨ s i = -1) ∧ q = step5 χ n m col τ s p}.Finite := by
  have h1 : {s : Fin n → ℝ | ∀ i, s i ∈ ({1, -1} : Set ℝ)}.Finite := Set.Finite.pi' fun _ => Set.toFinite _
  refine (((Set.finite_univ (α := Set (Fin n))).prod h1).image fun x => step5 χ n m col x.1 x.2 p).subset ?_
  rintro q ⟨τ, s, hs, rfl⟩
  exact ⟨(τ, s), ⟨trivial, fun i => by simpa using hs i⟩, rfl⟩

/-- A long path has a first round in which a robot moves. -/
theorem fivePairRounds_first {p : Config n} {B : ℕ} (h : FivePairRoundsLong χ col o f (B + 1) p) :
    ∃ q, (∃ (τ : Set (Fin n)) (s : Fin n → ℝ), (∀ i, s i = 1 ∨ s i = -1) ∧ q = step5 χ n m col τ s p) ∧ q ≠ p ∧
      FivePairRoundsLong χ col o f B q := by
  obtain ⟨c, T, hc, rfl, hT, hB⟩ := h
  have hex : ∃ k, c (k + 1) ≠ c k := by
    obtain ⟨k, hk⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hB)
    exact ⟨k, (Finset.mem_filter.1 hk).2⟩
  obtain ⟨t, ht, hmin⟩ : ∃ t, c (t + 1) ≠ c t ∧ ∀ k, k < t → c (k + 1) = c k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_not.1 (Nat.find_min hex hk)⟩
  have hconst : ∀ k, k ≤ t → c k = c 0 := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => exact fun h => (hmin k h).trans (ih (by omega))
  refine ⟨c (t + 1), ?_, by rw [← hconst t le_rfl]; exact ht, fun k => c (t + 1 + k), T - (t + 1), fun k => hc (t + 1 + k), rfl,
    fun k hk => hT _ (by omega), ?_⟩
  · rw [← hconst t le_rfl]; exact hc t
  have h2 : fivePairRoundsChanges c T ≤ 1 + fivePairRoundsChanges (fun k => c (t + 1 + k)) (T - (t + 1)) := by
    have e1 := Finset.card_image_of_injective
      ((Finset.range (T - (t + 1))).filter fun k => c (t + 1 + (k + 1)) ≠ c (t + 1 + k)) (add_right_injective (t + 1))
    show ((Finset.range T).filter fun k => c (k + 1) ≠ c k).card ≤
      ({t} : Finset ℕ).card + ((Finset.range (T - (t + 1))).filter fun k => c (t + 1 + (k + 1)) ≠ c (t + 1 + k)).card
    rw [← e1]
    refine (Finset.card_le_card fun k hk => ?_).trans (Finset.card_union_le _ _)
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hk
    have a := Finset.mem_range.1 a
    rcases lt_trichotomy k t with h | h | h
    · exact absurd (hmin k h) b
    · exact Finset.mem_union_left _ (Finset.mem_singleton.2 h)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨k - (t + 1), Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩, by omega⟩)
      rw [show t + 1 + (k - (t + 1) + 1) = k + 1 by omega, show t + 1 + (k - (t + 1)) = k by omega]; exact b
  omega

theorem fivePairRounds_long_mono {q : Config n} {B B' : ℕ} (h : B ≤ B') (H : FivePairRoundsLong χ col o f B' q) :
    FivePairRoundsLong χ col o f B q := by
  obtain ⟨c, T, h1, h2, h3, h4⟩ := H; exact ⟨c, T, h1, h2, h3, h.trans_lt h4⟩

/-- **König's argument**: a round has finitely many outcomes, so paths of every length give an endless run. -/
theorem fivePairRounds_konig {p : Config n} (h : ∀ B, FivePairRoundsLong χ col o f B p) : FivePairRoundsEndless χ col o f p := by
  have key : ∀ x : {q // ∀ B, FivePairRoundsLong χ col o f B q}, ∃ y : {q // ∀ B, FivePairRoundsLong χ col o f B q},
      (∃ (τ : Set (Fin n)) (s : Fin n → ℝ), (∀ i, s i = 1 ∨ s i = -1) ∧ y.1 = step5 χ n m col τ s x.1) ∧ y.1 ≠ x.1 := by
    rintro ⟨x, hx⟩
    by_contra hno
    have h1 : ∀ q, ∃ B, (∃ (τ : Set (Fin n)) (s : Fin n → ℝ), (∀ i, s i = 1 ∨ s i = -1) ∧ q = step5 χ n m col τ s x) → q ≠ x →
        ¬ FivePairRoundsLong χ col o f B q := fun q => by
      by_contra h2
      push Not at h2
      exact hno ⟨⟨q, fun B => (h2 B).2.2⟩, (h2 0).1, (h2 0).2.1⟩
    choose g hg using h1
    obtain ⟨B, hB⟩ := ((fivePairRounds_finite χ col x).image g).bddAbove
    obtain ⟨q, q1, q2, q3⟩ := fivePairRounds_first (hx (B + 1))
    exact hg q q1 q2 (fivePairRounds_long_mono (hB (Set.mem_image_of_mem g q1)) q3)
  choose F hF using key
  refine ⟨fun t => (F^[t] ⟨p, h⟩).1, fun t => ?_, rfl, fun t => ⟨?_, ?_⟩⟩
  · simp only [Function.iterate_succ_apply']; exact (hF _).1
  · obtain ⟨c, T, -, h2, h3, h4⟩ := (F^[t] ⟨p, h⟩).2 0
    have hT : 0 < T := Nat.pos_of_ne_zero fun h => by rw [h] at h4; simp [fivePairRoundsChanges] at h4
    show FivePairRoundsTop o (F^[t] ⟨p, h⟩).1 f
    rw [← h2]; exact h3 0 hT
  · simp only [Function.iterate_succ_apply']; exact (hF _).2

/-- **An endless run gives fair runs with every number of rounds**: from `p`, for every `K`, a fair run on which `f` stays alone on top until robots that
are no ends have moved in at least `K` rounds. -/
theorem fivePairRounds_family (hχ : Chooser χ) (tw : Twice col) (ho : o = 1 ∨ o = -1) {p : Config n} (hp : Function.Injective p)
    (h : FivePairRoundsEndless χ col o f p) (K : ℕ) : ∃ σ c T, Run (step5 χ) col σ c ∧ c 0 = p ∧
      (∀ k, k < T → FivePairRoundsTop o (c k) f) ∧ K ≤ fiveInsideMoves c 0 T := by
  obtain ⟨c, hc, h0, hT⟩ := h
  choose τ s hs es using hc
  let T := K + 2 * n
  let σ : RoundSchedule (Fin n) := fun t => if t < T then τ t else Set.univ
  have hσ : IsSSync σ := by
    refine ⟨fun t => ?_, fun a t => ⟨t + T, by omega, ?_⟩⟩
    · show (if t < T then τ t else Set.univ).Nonempty
      split_ifs
      · by_contra hno
        rw [Set.not_nonempty_iff_eq_empty] at hno
        refine (hT t).2 ?_
        rw [es t, hno]
        exact funext fun i => ite_eq_right (Set.notMem_empty i)
      · exact ⟨f, trivial⟩
    · show a ∈ (if t + T < T then τ (t + T) else Set.univ)
      rw [ite_eq_right (by omega)]; trivial
  have hr := fiveNextPair_isRun hχ tw hσ hs hp
  have e : ∀ t, t ≤ T → fiveNextPairRun χ col σ s p t = c t := fun t => by
    induction t with
    | zero => exact fun _ => h0.symm
    | succ t ih =>
      intro ht
      show step5 χ n m col (σ t) (s t) (fiveNextPairRun χ col σ s p t) = _
      rw [ih (by omega), es t, show σ t = τ t from ite_eq_left (by omega)]
  have hTop : ∀ k, k < T → FivePairRoundsTop o (fiveNextPairRun χ col σ s p k) f := fun k hk => by rw [e k hk.le]; exact (hT k).1
  refine ⟨σ, _, T, hr, rfl, hTop, ?_⟩
  have h1 := fivePairRounds_changes hχ hr ho hTop
  have h2 : fivePairRoundsChanges (fiveNextPairRun χ col σ s p) T = T := by
    unfold fivePairRoundsChanges
    rw [Finset.filter_true_of_mem fun k hk => ?_, Finset.card_range]
    have := Finset.mem_range.1 hk
    rw [e k this.le, e (k + 1) this]; exact (hT k).2
  have h3 : T = K + 2 * n := rfl
  omega

/-- **`N` has a bound that depends on the state alone if and only if there is no endless run from this state**, for every choice. -/
theorem fivePairRounds_bound_iff (hχ : Chooser χ) (tw : Twice col) (ho : o = 1 ∨ o = -1) {p : Config n} (hp : Function.Injective p) :
    (∃ B, ∀ σ c, Run (step5 χ) col σ c → c 0 = p → ∀ T, (∀ k, k < T → FivePairRoundsTop o (c k) f) → fiveInsideMoves c 0 T ≤ B) ↔
      ¬ FivePairRoundsEndless χ col o f p := by
  constructor
  · rintro ⟨B, hB⟩ h
    obtain ⟨σ, c, T, h1, h2, h3, h4⟩ := fivePairRounds_family hχ tw ho hp h (B + 1)
    have := hB σ c h1 h2 T h3
    omega
  · intro h
    by_contra hno
    push Not at hno
    refine h (fivePairRounds_konig fun B => ?_)
    obtain ⟨σ, c, h1, h2, T, h3, h4⟩ := hno B
    exact ⟨c, T, fun t => ⟨σ t, h1.step t⟩, h2, h3, h4.trans_le (fivePairRounds_moves_le c T)⟩

/-- **With at most three robots there is no endless run.** -/
theorem fivePairRounds_three_endless (hχ : Chooser χ) (tw : Twice col) (ho : o = 1 ∨ o = -1) (hn : n ≤ 3) {p : Config n}
    (hp : Function.Injective p) : ¬ FivePairRoundsEndless χ col o f p :=
  (fivePairRounds_bound_iff hχ tw ho hp).1 ⟨0, fun _ _ hr _ _ hT => (fivePairRounds_three hr ho hn fun k _ h => hT k h).le⟩

/-! ### The rounds until the next pair -/

theorem fivePairRounds_shift (hr : Run (step5 χ) col σ c) (r : ℕ) : Run (step5 χ) col (fun t => σ (t + r)) fun t => c (t + r) :=
  ⟨hr.twice, ⟨fun t => hr.ssync.1 _, fun a t => by
    obtain ⟨u, h1, h2⟩ := hr.ssync.2 a (t + r)
    exact ⟨u - r, by omega, by show a ∈ σ (u - r + r); rw [show u - r + r = u by omega]; exact h2⟩⟩, fun t => hr.inj _, fun t => by
    obtain ⟨s, h1, h2⟩ := hr.step (t + r)
    exact ⟨s, h1, by rw [show t + 1 + r = t + r + 1 by omega]; exact h2⟩⟩

theorem fivePairRounds_moves_shift (c : ℕ → Config n) {r v : ℕ} (h : r < v) :
    fiveInsideMoves c r v ≤ fiveInsideMoves (fun t => c (t + (r + 1))) 0 (v - (r + 1)) + 1 := by
  have e1 := Finset.card_image_of_injective
    ((Finset.Ico 0 (v - (r + 1))).filter fun k => FiveInsideBusy (fun t => c (t + (r + 1))) k) (add_left_injective (r + 1))
  rw [add_comm]
  show ((Finset.Ico r v).filter fun k => FiveInsideBusy c k).card ≤ ({r} : Finset ℕ).card +
    ((Finset.Ico 0 (v - (r + 1))).filter fun k => FiveInsideBusy (fun t => c (t + (r + 1))) k).card
  rw [← e1]
  refine (Finset.card_le_card fun k hk => ?_).trans (Finset.card_union_le _ _)
  obtain ⟨a, j, b⟩ := Finset.mem_filter.1 hk
  obtain ⟨a1, a2⟩ := Finset.mem_Ico.1 a
  rcases a1.eq_or_lt with h | h
  · exact Finset.mem_union_left _ (Finset.mem_singleton.2 h.symm)
  · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨k - (r + 1), Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩, j, ?_⟩, by
      show k - (r + 1) + (r + 1) = k; omega⟩)
    simp only
    rw [show k - (r + 1) + 1 + (r + 1) = k + 1 by omega, show k - (r + 1) + (r + 1) = k by omega]; exact b

variable {e : Fin n} {A B δ : ℝ}

/-- **After `e` went inside and `f` did not, `f` is alone on top** in the sense of `FivePairRoundsTop`, until the next pair. -/
theorem fivePairRounds_start (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (hf : o * c (r + 1) f 0 ≤ o * c r f 0) (B0 : 0 ≤ B) (δ0 : 1 / 2 ≤ δ) (hS : FiveBillsState o (c r) e f A B δ) :
    FivePairRoundsTop o (c (r + 1)) f := by
  rcases fiveNextPair_next hχ hr H he hf B0 δ0 hS (r + 1) le_rfl with ⟨-, W, -, h⟩ | ⟨v, e', h1, h2⟩
  · refine ⟨fun j hj => ?_, h.low⟩
    have h1 := h.out.le j
    have h2 := (h.state j).2.1
    have h3 := h.low j hj
    by_contra hno
    have h4 : o * c (r + 1) j 0 - o * c (r + 1) f 0 = 0 := by linarith
    rw [h4, mul_zero] at h2
    nlinarith
  · have := h2.late; omega

/-- **(1) If the state after the round has no endless run, the next pair comes, and `N` is at most a number that depends on this state alone**: for every
choice and every fair schedule. -/
theorem fivePairRounds_pair (hχ : Chooser χ) {p : Config n} (hno : ¬ FivePairRoundsEndless χ col o f p) :
    ∃ N0, ∀ (σ : RoundSchedule (Fin n)) (c : ℕ → Config n) (r : ℕ) (e : Fin n) (A B δ : ℝ), Run (step5 χ) col σ c → c (r + 1) = p →
      Pair o (c r) e f → o * c (r + 1) e 0 < o * c r e 0 → o * c (r + 1) f 0 ≤ o * c r f 0 → 0 ≤ B → 1 / 2 ≤ δ →
      FiveBillsState o (c r) e f A B δ → ∃ v e', FiveNextPairAt o c e f B δ r v e' ∧ fiveInsideMoves c r v ≤ N0 := by
  by_cases hex : (Twice col ∧ Function.Injective p) ∧ (o = 1 ∨ o = -1)
  swap
  · exact ⟨0, fun σ c r e A B δ hr hp H _ _ _ _ _ => absurd ⟨⟨hr.twice, hp ▸ hr.inj _⟩, H.ho⟩ hex⟩
  obtain ⟨⟨tw, hp⟩, ho⟩ := hex
  obtain ⟨N0, h0⟩ := (fivePairRounds_bound_iff hχ tw ho hp).2 hno
  refine ⟨N0 + 1, fun σ c r e A B δ hr hp' H he hf B0 δ0 hS => ?_⟩
  obtain ⟨v, e', h1, -⟩ := fiveNextPair_comes hχ hr H he hf B0 δ0 hS
  refine ⟨v, e', h1, (fivePairRounds_moves_shift c (by have := h1.late; omega)).trans (Nat.add_le_add_right ?_ 1)⟩
  refine h0 _ _ (fivePairRounds_shift hr (r + 1)) (by simpa using hp') _ fun k hk => ?_
  have key : ∀ k, r + 1 ≤ k → k < v → FivePairRoundsTop o (c k) f := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => fivePairRounds_start hχ hr H he hf B0 δ0 hS
    | succ k hk ih => exact fun h => fivePairRounds_next hχ hr ho (ih (by omega)) (h1.alone (k + 1) (by omega) h).2
  exact key _ (by omega) (by omega)

end Rounds

/-! ## (2) Both ends go inside in one round -/

section Heirs

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {o : ℝ} {e f i j a b : Fin n} {χ : Choice} {τ : Set (Fin n)} {s : Fin n → ℝ}
  {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {r : ℕ}

/-- **Robot `j` is on the heir place of the side `o`** over the ends `e`, `f`: on their circle, at the angle `brk m` from `e`. -/
def FivePairRoundsHeir (m : ℕ) (o : ℝ) (p : Config n) (e f j : Fin n) : Prop :=
  o * p j 0 = (o * p e 0 + o * p f 0) / 2 + fiveFarWidth o p e f / 2 * Real.cos (brk m) ∧
    p j 1 = p e 1 - fiveFarWidth o p e f / 2 * Real.sin (brk m)

theorem fivePairRounds_heir (hm : 0 < m) (ho : o = 1 ∨ o = -1) (hab : q a 0 < q b 0)
    (hL : Leaves3 (q a) (q b) (q e) (globalView col q e) ((globalView col q e).image Prod.fst) o) :
    ∃ h, h ≠ e ∧ SeesOpaque q e h ∧ q h 0 = midX (q a) (q b) + radius (q a) (q b) * (o * Real.cos (brk m)) ∧
      q h 1 = q a 1 - radius (q a) (q b) * Real.sin (brk m) := by
  obtain ⟨-, -, -, y, hy, hy'⟩ := hL
  obtain ⟨hy, -, -⟩ := Finset.mem_filter.1 hy
  obtain ⟨_, hz, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨_, hw, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
  obtain ⟨-, je, sj⟩ := Finset.mem_filter.1 hj
  simp only at hy'
  have h1 := congrArg (bend (warp (viewAt (q a) (q b) (q e) (globalView col q e))))
    (hy'.trans (FourRise.heir_plane hm (viewAt (q a) (q b) (q e) (globalView col q e)) ho).symm)
  rw [bend_back hm, bend_back hm] at h1
  have hR := radius_pos' hab
  have e1 := congrArg Prod.fst h1
  have e2 := congrArg Prod.snd h1
  simp only [Program.unit, Program.polar] at e1 e2
  rw [div_eq_iff hR.ne'] at e1 e2
  exact ⟨j, je, sj, by linarith, by linarith⟩

/-- **An end with its partner on its level that goes inside sees a robot on the heir place**, in its frame. -/
theorem fivePairRounds_leave (hm : 0 < m) (H : Pair o q e f)
    (hT : (o = -1 ∧ LeftTerm (q e) ((globalView col q e).image Prod.fst)) ∨
      (o = 1 ∧ RightTerm (q e) ((globalView col q e).image Prod.fst) ∧ ¬ LeftTerm (q e) ((globalView col q e).image Prod.fst)))
    (hS : ((globalView col q e).image Prod.fst).Nonempty)
    (h : o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0 < o * q e 0) :
    ∃ j, j ≠ e ∧ SeesOpaque q e j ∧ FivePairRoundsHeir m o q e f j ∧
      o * endRule5 (q e) (globalView col q e) ((globalView col q e).image Prod.fst) 0 < o * q j 0 := by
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
        obtain ⟨j, j1, j2, j3, j4⟩ := fivePairRounds_heir hm (Or.inr rfl) hab d
        have hj : FivePairRoundsHeir m (-1) q e b j := by
          unfold FivePairRoundsHeir fiveFarWidth
          rw [j3, j4, radius_of hab]; unfold midX
          constructor <;> ring
        refine ⟨j, j1, j2, hj, ?_⟩
        have := fiveNextPair_deep (D := viewAt (q e) (q b) (q e) (globalView col q e)) (z := q e) hm
          ((globalView col q e).image Prod.fst) hab (Or.inr rfl)
        refine this.trans_eq ?_
        rw [j3]; ring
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
        obtain ⟨j, j1, j2, j3, j4⟩ := fivePairRounds_heir hm (Or.inl rfl) hab d
        have hj : FivePairRoundsHeir m 1 q e a j := by
          unfold FivePairRoundsHeir fiveFarWidth
          rw [j3, j4, radius_of hab, d.1]; unfold midX
          constructor <;> ring
        refine ⟨j, j1, j2, hj, ?_⟩
        have := fiveNextPair_deep (D := viewAt (q a) (q e) (q e) (globalView col q e)) (z := q e) hm
          ((globalView col q e).image Prod.fst) hab (Or.inl rfl)
        refine this.trans_eq ?_
        rw [j3]; ring
      · exact absurd h (lt_irrefl _)
    · linarith

theorem fivePairRounds_heir_flip {t : ℝ} (ht : t = 1 ∨ t = -1) (ho : o = 1 ∨ o = -1) :
    FivePairRoundsHeir m (o * t) (fl t p) e f j ↔ FivePairRoundsHeir m o p e f j := by
  have e2 : ∀ x : ℝ, o * t * (t * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul ht ho).2]
  unfold FivePairRoundsHeir fiveFarWidth
  simp only [flip_zero', flip_one', e2]

/-- **An end that goes inside sees a robot on the heir place, further out than its new place**, for every choice. -/
theorem fivePairRounds_heirs (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : o * step5 χ n m col τ s p e 0 < o * p e 0) :
    ∃ j, j ≠ e ∧ j ≠ f ∧ SeesOpaque p e j ∧ FivePairRoundsHeir m o p e f j ∧ o * step5 χ n m col τ s p e 0 < o * p j 0 := by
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
  obtain ⟨j, j1, j2, j3, j4⟩ := fivePairRounds_leave (Fin.pos (col e)) (H.flip (hs e)) hv hne (by rw [flip_zero', e2]; exact h)
  rw [flip_zero', e2] at j4
  have j3 := (fivePairRounds_heir_flip (hs e) H.ho).1 j3
  refine ⟨j, j1, fun h' => ?_, (sees_flip (hs e) p e j).1 j2, j3, j4⟩
  have h5 := j3.1
  rw [h'] at h5
  have h6 := H.lt
  obtain ⟨h7, -, -⟩ := fiveNextPair_cos (Fin.pos (col e))
  have h8 : 0 < fiveFarWidth o p e f := fiveFarWidth_pos H
  have h9 := mul_pos h8 h7
  linarith

/-- **A robot on a heir place goes only outwards**: it stays by `HeirIn` in a complete or legal view, and otherwise it stays or makes a small shift. -/
theorem fivePairRounds_core (hχ : Chooser χ) (hm : 0 < m) {A B z : P} {V : Finset (P × Fin m)} (hl : A 1 = B 1) (hab : A 0 < B 0)
    (hA : A ∈ V.image Prod.fst) (hz : z ∉ V.image Prod.fst) (ho : o = 1 ∨ o = -1)
    (hx : z 0 = midX A B + radius A B * (o * Real.cos (brk m))) (hy : z 1 = A 1 - radius A B * Real.sin (brk m)) :
    o * z 0 ≤ o * midRule5By χ A B z V (V.image Prod.fst) 0 := by
  obtain ⟨c0, s0, -⟩ := fiveNextPair_cos hm
  have hR := radius_pos' hab
  have hlt : z 1 < A 1 := by have := mul_pos hR s0; linarith
  have o2 : o ^ 2 = 1 := by rcases ho with rfl | rfl <;> norm_num
  have hC : OnCirc A B z := by
    unfold OnCirc
    rw [hx, hy]
    have := Real.sin_sq_add_cos_sq (brk m)
    calc _ = radius A B ^ 2 * (o ^ 2 * Real.cos (brk m) ^ 2 + Real.sin (brk m) ^ 2) := by ring
      _ = _ := by rw [o2, one_mul, add_comm, this, mul_one]
  have hu : Program.unit A B z = polar o (brk m) 1 := by
    refine Prod.ext ?_ ?_ <;> simp only [Program.unit, Program.polar] <;> rw [div_eq_iff hR.ne']
    · rw [hx]; ring
    · rw [hy]; ring
  have hH : HeirIn (chart (viewAt A B z V)) := by
    refine ⟨o, ho, Or.inl ?_⟩
    show bend (unwarp (viewAt A B z V)) (Program.unit A B z) = _
    rw [hu]; exact FourRise.heir_plane hm _ ho
  have hact : ∀ g, act3 (chart (viewAt A B z V)) g = .stay := fun g => by
    unfold act3
    by_cases hk : (chart (viewAt A B z V)).k ≤ 1
    · rw [ite_eq_left hk]
    · rw [ite_eq_right hk, ite_eq_left hH]
  have hslide : o * z 0 ≤ o * slide5By χ A B z (V.image Prod.fst) 0 := by
    have h4 := slideStep_pos hab hA hz (RevisedThree.circ_between hab hC hlt).1 hlt
    unfold slide5By
    obtain ⟨w, hw, ew⟩ := aim5_param (S := V.image Prod.fst) (z := z) hχ
      fun w => lower A B (z 0 + away A B z * w.1 * slideStep A B z (V.image Prod.fst))
    rw [ew]
    show _ ≤ o * (z 0 + away A B z * w.1 * slideStep A B z (V.image Prod.fst))
    have h5 := mul_pos hw.1.1 h4
    have h6 := mul_pos hR c0
    have h7 : o * away A B z = 1 := by
      unfold away
      rcases ho with rfl | rfl
      · rw [ite_eq_right (by linarith)]; norm_num
      · rw [ite_eq_left (by linarith)]; norm_num
    have h8 : o * (z 0 + away A B z * w.1 * slideStep A B z (V.image Prod.fst)) =
        o * z 0 + o * away A B z * (w.1 * slideStep A B z (V.image Prod.fst)) := by ring
    rw [h8, h7]; linarith
  unfold midRule5By
  rw [ite_eq_right (not_not.2 ⟨hl, hab⟩), ite_eq_right hlt.ne]
  split_ifs
  · exact le_rfl
  · unfold circleRule5By
    split_ifs
    · rw [hact]; exact le_rfl
    · exact hslide
    · exact le_rfl
    · exact hslide
    · exact le_rfl

/-- **A robot on the heir place that sees the end goes only outwards**, for every choice and whoever else moves. -/
theorem fivePairRounds_out (hχ : Chooser χ) (hp : Function.Injective p) (H : Pair o p e f) (hs : ∀ i, s i = 1 ∨ s i = -1) (je : j ≠ e) (jf : j ≠ f)
    (hj : FivePairRoundsHeir m o p e f j) (sj : SeesOpaque p e j) : o * p j 0 ≤ o * step5 χ n m col τ s p j 0 := by
  by_cases hσ : j ∈ τ
  swap
  · rw [show step5 χ n m col τ s p j = p j from ite_eq_right hσ]
  have e1 : step5 χ n m col τ s p j = Program.flip (s j) (rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j)) := by
    rw [← dest5 (hs j)]; exact ite_eq_left hσ
  obtain ⟨n1, n2⟩ := mid_not_outer H je jf
  have hT := fivePairRounds_mid (col := col) (hs j) hp n1 n2
  have hq := fl_inj (hs j) hp
  have K := H.flip (hs j)
  have hj' := (fivePairRounds_heir_flip (hs j) H.ho).2 hj
  have se : SeesOpaque (fl (s j) p) j e := (sees_flip (hs j) p j e).2 (StageInside.sees_symm sj)
  have e2 : ∀ x : ℝ, o * s j * (s j * x) = o * x := fun x => by rw [← mul_assoc, (sg_mul (hs j) H.ho).2]
  suffices h : o * s j * fl (s j) p j 0 ≤ o * s j * rule5By χ (fl (s j) p j) (globalView col (fl (s j) p) j) 0 by
    rw [flip_zero', e2] at h
    rw [e1, flip_zero', ← mul_assoc]; exact h
  have hm := Fin.pos (col j)
  generalize o * s j = o at K hj' ⊢
  generalize fl (s j) p = q at K hj' hT hq se ⊢
  have he : q e ∈ (globalView col q j).image Prod.fst := mem_vis.2 ⟨e, je.symm, se, rfl⟩
  have hown := own_not (col := col) (i := j) hq
  unfold rule5By
  rw [ite_eq_right hT]
  obtain ⟨haS, haL⟩ := left_mem ⟨_, he⟩
  obtain ⟨hbS, hbL⟩ := right_mem ⟨_, he⟩
  obtain ⟨a, -, -, ha⟩ := mem_vis.1 haS
  obtain ⟨b, -, -, hb⟩ := mem_vis.1 hbS
  rw [← ha] at haS haL ⊢
  rw [← hb] at hbS hbL ⊢
  have h1 : q a 0 ≤ q e 0 := haL _ he
  have h2 : q e 0 ≤ q b 0 := hbL _ he
  by_cases c1 : ¬ (q a 1 = q b 1 ∧ q a 0 < q b 0)
  · unfold midRule5By
    rw [ite_eq_left c1, ite_eq_right fun h => absurd (h.2 _ he) (not_le.2 (K.low j je jf))]
  obtain ⟨hl, hab⟩ := not_not.1 c1
  have h3 : ∀ l, l ≠ e → o * q l 0 < o * q e 0 := fun l le => by
    by_cases lf : l = f
    · rw [lf]; exact K.lt
    · exact (K.strict le lf).2
  have h4 : ∀ l, l ≠ e → q l 1 = q e 1 → l = f := fun l le h => by
    by_contra lf; have := K.low l le lf; rw [h] at this; exact lt_irrefl _ this
  obtain ⟨j3, j4⟩ := hj'
  unfold fiveFarWidth at j3 j4
  by_cases ae : a = e
  · have be : b ≠ e := fun h => by rw [ae, h] at hab; exact lt_irrefl _ hab
    obtain rfl := h4 b be (by rw [← hl, ae])
    subst ae
    have o1 : o = -1 := by
      rcases K.ho with h | h
      · have := K.lt; rw [h] at this; linarith
      · exact h
    refine fivePairRounds_core hχ hm hl hab haS hown K.ho ?_ ?_
    · rw [radius_of hab]; unfold midX; rw [o1] at j3 ⊢; linarith
    · rw [radius_of hab, j4, o1]; ring
  · have be : b = e := by
      by_contra be
      have a1 := h3 a ae
      have a2 := h3 b be
      rcases K.ho with h | h <;> rw [h] at a1 a2 <;> linarith
    subst be
    obtain rfl := h4 a ae hl
    have o1 : o = 1 := by
      rcases K.ho with h | h
      · exact h
      · have := K.lt; rw [h] at this; linarith
    refine fivePairRounds_core hχ hm hl hab haS hown K.ho ?_ ?_
    · rw [radius_of hab]; unfold midX; rw [o1] at j3 ⊢; linarith
    · rw [radius_of hab, hl, j4, o1]; ring

/-- **An end that goes inside is no end of its side afterwards**, for every choice, also if the heir moves in the same round: some other robot is at the heir place or
further out. -/
theorem fivePairRounds_heir_after (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0) :
    ∃ j, j ≠ e ∧ j ≠ f ∧ o * c (r + 1) e 0 < o * c (r + 1) j 0 ∧
      (o * c r e 0 + o * c r f 0) / 2 + fiveFarWidth o (c r) e f / 2 * Real.cos (brk m) ≤ o * c (r + 1) j 0 := by
  obtain ⟨s, hs, es⟩ := hr.step r
  rw [es] at he ⊢
  obtain ⟨j, j1, j2, j3, j4, j5⟩ := fivePairRounds_heirs (hr.inj r) H hs he
  have h := fivePairRounds_out (τ := σ r) hχ (hr.inj r) H hs j1 j2 j4 j3 (col := col)
  exact ⟨j, j1, j2, j5.trans_le h, by rw [← j4.1]; exact h⟩

/-- **(2) Both ends go inside in one round**, for every choice, whoever else moves: afterwards neither `e` nor `f` is an end of any side; the two new ends are two
other robots, below the old level, and at least `cos (brk m)` times as far apart as the old ones. -/
theorem fivePairRounds_both (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (hf : o * c r f 0 < o * c (r + 1) f 0) {e' f' : Fin n} (he' : Outer o (c (r + 1)) e') (hf' : Outer (-o) (c (r + 1)) f') :
    (e' ≠ e ∧ e' ≠ f) ∧ (f' ≠ e ∧ f' ≠ f) ∧ e' ≠ f' ∧ (∀ j, c (r + 1) j 1 < c r e 1) ∧
      Real.cos (brk m) * fiveFarWidth o (c r) e f ≤ fiveFarWidth o (c (r + 1)) e' f' := by
  obtain ⟨-, n1, n2, -, -⟩ := fiveNextPair_both hχ hr H he hf
  obtain ⟨j, -, -, j3, j4⟩ := fivePairRounds_heir_after hχ hr H he
  obtain ⟨i, -, -, i3, i4⟩ := fivePairRounds_heir_after hχ hr (Pair.swap H) (by linarith)
  have hW : fiveFarWidth (-o) (c r) f e = fiveFarWidth o (c r) e f := by unfold fiveFarWidth; ring
  rw [hW] at i4
  have a1 := he'.le j
  have a2 := hf'.le i
  have hcos := (fiveNextPair_cos (Fin.pos (col e))).1
  have hpos := mul_pos (fiveFarWidth_pos H) hcos
  have hw : Real.cos (brk m) * fiveFarWidth o (c r) e f ≤ fiveFarWidth o (c (r + 1)) e' f' := by
    show _ ≤ o * c (r + 1) e' 0 - o * c (r + 1) f' 0
    linarith
  refine ⟨⟨fun h => ?_, fun h => n2 (h ▸ he')⟩, ⟨fun h => n1 (h ▸ hf'), fun h => ?_⟩, fun h => ?_, fiveInside_both hχ hr H he hf, hw⟩
  · rw [h] at a1; linarith
  · rw [h] at a2; linarith
  · rw [h] at hw; unfold fiveFarWidth at hw hpos; linarith

/-- **What stays of the state**, when both ends go inside: nobody is deeper below the old level than `δ + 1 / 2` times the old distance of the ends; so if the new ends
are a pair, nobody is deeper below them than `(δ + 1 / 2) / cos (brk m)` times their distance. -/
theorem fivePairRounds_depth (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (H : Pair o (c r) e f) (he : o * c (r + 1) e 0 < o * c r e 0)
    (hf : o * c r f 0 < o * c (r + 1) f 0) {A B δ : ℝ} (B0 : 0 ≤ B) (δ0 : 1 / 2 ≤ δ) (hS : FiveBillsState o (c r) e f A B δ) :
    (∀ j, c r e 1 - c (r + 1) j 1 ≤ (δ + 1 / 2) * fiveFarWidth o (c r) e f) ∧
      ∀ e' f', Pair o (c (r + 1)) e' f' → ∀ j, c (r + 1) e' 1 - c (r + 1) j 1 ≤ (δ + 1 / 2) / Real.cos (brk m) * fiveFarWidth o (c (r + 1)) e' f' := by
  have hW := fiveFarWidth_pos H
  have hcos := (fiveNextPair_cos (Fin.pos (col e))).1
  have half : ∀ {D u v : ℝ}, D ^ 2 = u * v → u + v = fiveFarWidth o (c r) e f → -D ≤ (δ + 1 / 2) * fiveFarWidth o (c r) e f := fun {D u v} h1 h2 => by
    have h3 : (-D) ^ 2 ≤ (fiveFarWidth o (c r) e f / 2) ^ 2 := by rw [← h2]; nlinarith [sq_nonneg (u - v)]
    have h4 := abs_le_of_sq_le_sq h3 (by linarith)
    have h5 := mul_le_mul_of_nonneg_right δ0 hW.le
    linarith [neg_abs_le D, le_abs_self (-D), h4]
  have h1 : ∀ j, c r e 1 - c (r + 1) j 1 ≤ (δ + 1 / 2) * fiveFarWidth o (c r) e f := by
    obtain ⟨s, hs, es⟩ := hr.step r
    intro j
    have hf2 : -o * c (r + 1) f 0 < -o * c r f 0 := by linarith
    rw [es] at he hf2 ⊢
    by_cases je : j = e
    · subst je
      obtain ⟨-, -, L⟩ := fiveInside_lands (hr.inj r) H hs he
      have := half L (by unfold fiveFarWidth; ring)
      linarith
    by_cases jf : j = f
    · subst jf
      obtain ⟨-, -, L⟩ := fiveInside_lands (hr.inj r) (Pair.swap H) hs hf2
      have := half L (by unfold fiveFarWidth; ring)
      rw [H.lev] at this; linarith
    obtain ⟨n1, n2⟩ := mid_not_outer H je jf
    have low : c r j 1 < c r f 1 := by rw [H.lev]; exact H.low j je jf
    have top : ∀ k, c r k 1 ≤ c r f 1 := fun k => by
      by_cases ke : k = e
      · rw [ke, H.lev]
      by_cases kf : k = f
      · rw [kf]
      rw [H.lev]; exact (H.low k ke kf).le
    have hst := fiveInside_state H B0 δ0 hS
    rcases (fiveInside_move (m := m) (col := col) (τ := σ r) hχ (hr.inj r) hs hW.le (zero_le_one.trans (le_max_right B 1)) H.ho H.hf top hst n1 n2 low).2.2.2
      with h | ⟨h, -⟩
    · rw [h, ← H.lev]
      have := (hst j).1
      linarith
    · rw [← H.lev]; exact h
  refine ⟨h1, fun e' f' H' j => ?_⟩
  obtain ⟨-, -, -, h2, h3⟩ := fivePairRounds_both hχ hr H he hf H'.he H'.hf
  have h4 := h1 j
  have h5 := h2 e'
  have h6 : (δ + 1 / 2) * fiveFarWidth o (c r) e f ≤ (δ + 1 / 2) / Real.cos (brk m) * fiveFarWidth o (c (r + 1)) e' f' := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hcos, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [mul_comm]; exact h3
  linarith

/-- **(3) Within `2 n + 2` epochs after any round the ends are level, or an end goes inside (again)**, for every choice. -/
theorem fivePairRounds_level (hχ : Chooser χ) (hr : Run (step5 χ) col σ c) (e : Fin n) {t T : ℕ} (hE : EpochsBetween σ (2 * n + 2) t T) :
    ∃ k, t ≤ k ∧ k < T ∧ (Level (c k) ∨ Departure (c k) (c (k + 1))) := by
  obtain ⟨u, h0, h1, hE⟩ := epochs_of_between hE
  by_contra hno
  push Not at hno
  have h3 := epochs_before_level hχ hr e (by omega) hE fun k a b => (hno k (by omega) (by omega)).1
  have h4 : leaveCost σ c (u 1) (u (2 * n + 2)) = 0 := by
    unfold leaveCost departures
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hk
    obtain ⟨s3, s4⟩ := Finset.mem_Ico.1 s1
    have h5 := Epochs.mono hE (Nat.zero_le 1) (by omega)
    exact absurd s2 (hno k (by omega) (by omega)).2
  omega

end Heirs

end

end MobilityMatters.Survey.Separation.Opaque.FivePairRounds
